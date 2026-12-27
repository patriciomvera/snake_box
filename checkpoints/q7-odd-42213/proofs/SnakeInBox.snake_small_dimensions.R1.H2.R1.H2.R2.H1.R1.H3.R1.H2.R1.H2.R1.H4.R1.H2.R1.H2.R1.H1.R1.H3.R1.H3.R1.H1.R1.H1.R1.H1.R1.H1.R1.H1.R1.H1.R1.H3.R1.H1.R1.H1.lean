import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326271) (lf 57349) (lf 57349)) (lf 125905692598437) (lf 125908377247941) (lf 1876069)) (node (node (lf 7379454313395251101828) (lf 3506533) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1433773) (lf 6241755149) (lf 7449927727)) (node (node (lf 10182981059645083369476) (lf 116558702215196) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 3557187603) (lf 14698602707) (lf 2056315)) (node (node (lf 981886983952621714) (lf 136354475212896) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064504349) (lf 68725718556749) (lf 3293463))) (node (node (node (lf 10000343173) (lf 3424585) (lf 10000343173) (lf 10000343173)) (lf 30239321546759) (lf 12027736546106405347334) (lf 9003056068993060733092)) (node (node (lf 87420906365063) (lf 3342703) (lf 87420906365063) (lf 87420906365063)) (lf 11879686285) (lf 6375989319) (lf 811091)) (node (node (lf 117110136283269) (lf 138549069316126) (lf 117110136283269) (lf 117110136283269)) (lf 11363464596172608782356) (lf 990909030104334484) (lf 1711436585126035516)) (node (lf 103914386186381) (lf 16980091061) (lf 123709890863261) (lf 3227941))) (node (node (node (lf 4765048839) (lf 3473749) (lf 4765048839) (lf 4765048839)) (lf 819750800968704134) (lf 44535120453641) (lf 136904835916005)) (node (node (lf 82209907429028706310520840) (lf 3539321) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 7449468967) (lf 8781650092566125265038) (lf 1859795)) (node (node (lf 12282224791) (lf 138550545711156) (lf 12282224791) (lf 12282224791)) (lf 11437260579666835947558) (lf 1108007568553951430) (lf 3187075)) (node (lf 52231030431771) (lf 12819325087) (lf 52232909938719) (lf 3244331))) (node (node (node (lf 40134926016521) (lf 3375457) (lf 40134926016521) (lf 40134926016521)) (lf 97318121824421) (lf 647245) (lf 8389501029)) (node (node (lf 10134659219) (lf 86871082516496) (lf 10134659219) (lf 10134659219)) (lf 26941189333009) (lf 123709085556937) (lf 16712130743)) (node (node (lf 1228936) (lf 136352864600136) (lf 1228936) (lf 1228936)) (lf 4228358203) (lf 14967070875) (lf 3211529)) (node (lf 1297054836638056464) (lf 55530505183301) (lf 53332690051105) (lf 3359031)))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (lf 99517413499013) (lf 1026932878649892996) (lf 59930162274341)) (node (node (lf 86321394720901) (lf 3457383) (lf 86321394720901) (lf 86321394720901)) (lf 1417261) (lf 14027432077) (lf 16040706222)) (node (node (lf 99516339626131) (lf 126454307012636) (lf 99516339626131) (lf 99516339626131)) (lf 11289668611578937106450) (lf 51132995624981) (lf 1702428837122097210)) (node (node (lf 51129237069845) (lf 136354743648356) (lf 51129237069845) (lf 51129237069845)) (lf 68723570810925) (lf 105181121531399715726917660) (lf 3375389))) (node (node (node (lf 11074117765) (lf 3162443) (lf 11074117765) (lf 11074117765)) (lf 56628540137479) (lf 113812943986823) (lf 61029808365639)) (node (node (lf 113811198713999) (lf 3482023) (lf 113811198713999) (lf 113811198713999)) (lf 15906218149) (lf 6375989263) (lf 2023669)) (node (node (lf 47830836371475) (lf 117659019165736) (lf 47830836371475) (lf 47830836371475)) (lf 103915996995749) (lf 1098999269653250196) (lf 9445872513900345131228)) (node (lf 990878240020267148) (lf 139100905971885) (lf 139103053717661) (lf 3211559))) (node (node (node (lf 13355786375) (lf 3408215) (lf 13355786375) (lf 13355786375)) (lf 26940786663461) (lf 1477220814650114056) (lf 136904835915945)) (node (node (lf 936828446616682632) (lf 3277179) (lf 936828446616682632) (lf 936828446616682632)) (lf 91277957943850287122137102) (lf 6510223439) (lf 16980582645)) (node (node (lf 14429905047) (lf 117659958689846) (lf 14429905047) (lf 14429905047)) (lf 11437260579116744491030) (lf 1108007568553853078) (lf 3260675)) (node (lf 86440483642843358226989070) (lf 105015642808479) (lf 123710025195735) (lf 3522861))) (node (node (node (lf 9731907719) (lf 3490145) (lf 9731907719) (lf 9731907719)) (lf 97318121808009) (lf 1695949) (lf 8389500973)) (node (node (lf 14161240211) (lf 116557896908816) (lf 14161240211) (lf 14161240211)) (lf 3288703017) (lf 1008921229322191048) (lf 2039929)) (node (node (lf 50029859676187) (lf 125358553464916) (lf 50029859676187) (lf 50029859676187)) (lf 4228341811) (lf 53332555817045) (lf 3211535)) (node (lf 29140078370853) (lf 55530236715013) (lf 1585320401457348640) (lf 3359035)))) (node (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (lf 1026919682631073957) (lf 56630151028807) (lf 1603340847750348836)) (node (node (lf 95118293049477) (lf 3244397) (lf 95118293049477) (lf 95118293049477)) (lf 4094009381) (lf 15906611405) (lf 202317522370640)) (node (node (lf 12147990677) (lf 98966650126366) (lf 12147990677) (lf 12147990677)) (lf 12550856883) (lf 1531270608053633044) (lf 68727732019293)) (node (node (lf 51131384602653) (lf 138553901154406) (lf 51131384602653) (lf 51131384602653)) (lf 11658900734477227884572) (lf 123709890977949) (lf 3178785))) (node (node (node (lf 13221798021) (lf 3293515) (lf 13221798021) (lf 13221798021)) (lf 100617059377319) (lf 127008023109831) (lf 1612349146651181094)) (node (node (lf 927837191354310790) (lf 3539315) (lf 927837191354310790) (lf 927837191354310790)) (lf 8707709976289488437388) (lf 16040730831) (lf 2007219)) (node (node (lf 47832447049751) (lf 1376296) (lf 47832447049751) (lf 47832447049751)) (lf 1098981675319574692) (lf 52232641372183) (lf 9335178535360133824700)) (node (lf 1302559) (lf 1564735) (lf 9298154428528259072156) (lf 3326247))) (node (node (node (lf 11208417415) (lf 3391835) (lf 11208417415) (lf 11208417415)) (lf 31339370061861) (lf 128107132035271) (lf 128108474212521)) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 6510223433) (lf 16980549861)) (node (node (lf 118209782210711) (lf 136351656640566) (lf 118209782210711) (lf 118209782210711)) (lf 1107989974220161174) (lf 6241869851) (lf 3350935)) (node (lf 999886538786652302) (lf 12752224432) (lf 123710025097375) (lf 3277107))) (node (node (node (lf 13490004103) (lf 3195235) (lf 13490004103) (lf 13490004103)) (lf 1044931881915957412) (lf 1679437) (lf 139104127590605)) (node (node (lf 46731190509587) (lf 136349106503696) (lf 46731190509587) (lf 46731190509587)) (lf 11879686313) (lf 5839167571) (lf 25233924152)) (node (node (lf 10404369013426366930962) (lf 1736788) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 8254873627) (lf 51133398294557) (lf 3490067)) (node (lf 55528088969221) (lf 11953940561512800755716) (lf 123709958095056) (lf 3195197)))) (node (node (node (node (lf 2483200005) (lf 3293511) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 56629748359175) (lf 130307497435301)) (node (node (lf 25840603766799) (lf 3211631) (lf 25840603766799) (lf 25840603766799)) (lf 7315365933) (lf 1695823) (lf 202317387923504)) (node (node (lf 14295670933) (lf 117658348077086) (lf 14295670933) (lf 14295670933)) (lf 29140480991253) (lf 121510330785941) (lf 1711436586065690716)) (node (lf 85837127663781805736280084) (lf 139100906021045) (lf 123709890928845) (lf 3293473))) (node (node (node (lf 4764803079) (lf 3342673) (lf 4764803079) (lf 4764803079)) (lf 127005875314855) (lf 1035945575865442438) (lf 9076870068535266394310)) (node (node (lf 44533509398543) (lf 3424633) (lf 44533509398543) (lf 44533509398543)) (lf 3288719375) (lf 13893165199) (lf 2023603)) (node (node (lf 10671546515) (lf 117659824472116) (lf 10671546515) (lf 10671546515)) (lf 1499191) (lf 1540282755446259734) (lf 17249050849)) (node (lf 34636831121431) (lf 1432179320012849182) (lf 53332690034719) (lf 3506473))) (node (node (node (lf 1122313) (lf 3211615) (lf 1122313) (lf 1122313)) (lf 10920688686960707141640) (lf 936859236700815496) (lf 1049465172316979368)) (node (node (lf 5570207763) (lf 3506557) (lf 5570207763) (lf 5570207763)) (lf 16040583343) (lf 101553310987325458780586000) (lf 16443547829)) (node (node (lf 10067542152) (lf 117661166649416) (lf 10067542152) (lf 10067542152)) (lf 66524279136309) (lf 104576584825608357357961242) (lf 3514795)) (node (lf 18144022470673) (lf 17181425840) (lf 1008928926708908190) (lf 3424565))) (node (node (node (lf 13490004101) (lf 3375461) (lf 13490004101) (lf 13490004101)) (lf 385069) (lf 6241755205) (lf 130307430383788)) (node (node (lf 46732801187861) (lf 92369446043676) (lf 46732801187861) (lf 46732801187861)) (lf 797232803100295312) (lf 5839151123) (lf 140754200477940)) (node (node (lf 837756402579759250) (lf 138552827412566) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819325083) (lf 53332555767837) (lf 3293461)) (node (lf 10773348923201055662084) (lf 112713432342661) (lf 1859683) (lf 3326269))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (lf 99517145063557) (lf 117111747289221) (lf 59930162520133)) (node (node (lf 24740957921293) (lf 3539301) (lf 24740957921293) (lf 24740957921293)) (lf 1532077) (lf 14027432133) (lf 7449731119)) (node (node (lf 10537312403) (lf 117658213859356) (lf 10537312403) (lf 10537312403)) (lf 3959873587) (lf 14430134419) (lf 8389615707)) (node (node (lf 1286173) (lf 138553498501216) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 51132995575837) (lf 3326231))) (node (node (node (lf 11074084997) (lf 3457353) (lf 11074084997) (lf 11074084997)) (lf 56628540153895) (lf 12027736550504854511622) (lf 9003074083391570215076)) (node (node (lf 96216999387271) (lf 3408241) (lf 96216999387271) (lf 96216999387271)) (lf 15906250925) (lf 7449731143) (lf 811059)) (node (node (lf 7822230220957683957892) (lf 1294366) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363446580124630417428) (lf 1098999269653364884) (lf 141304224768221)) (node (lf 121506572181645) (lf 12684992669) (lf 139103322218653) (lf 3260709))) (node (node (node (lf 9597689991) (lf 3490133) (lf 9597689991) (lf 9597689991)) (lf 1035923583082487942) (lf 44535120437257) (lf 128108608659657)) (node (node (lf 82209907429036952849072140) (lf 3162491) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4228243471) (lf 1712209) (lf 1859763)) (node (node (lf 14429708439) (lf 1474612) (lf 14429708439) (lf 14429708439)) (lf 11437260579666835947542) (lf 999917328870719638) (lf 3195139)) (node (lf 52228882882575) (lf 12819292335) (lf 52232641437727) (lf 3260715))) (node (node (node (lf 9740061023700435124228) (lf 3408225) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 92919941079177) (lf 745549) (lf 7315693645)) (node (node (lf 10403094675) (lf 98965710602256) (lf 10403094675) (lf 10403094675)) (lf 3288719401) (lf 114912724066449) (lf 16577781975)) (node (node (lf 1212552) (lf 138551887888456) (lf 1212552) (lf 1212552)) (lf 4094124083) (lf 14698569883) (lf 3227913)) (node (lf 1297089471455674396) (lf 42336097181701) (lf 53332689952801) (lf 3473719)))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (lf 125906229502117) (lf 1026937276964839556) (lf 1603340847750594628)) (node (node (lf 95118293082253) (lf 3506535) (lf 95118293082253) (lf 95118293082253)) (lf 3288703013) (lf 14832738501) (lf 7449976913)) (node (node (lf 117108525670547) (lf 136349911810076) (lf 117108525670547) (lf 117108525670547)) (lf 12282405043) (lf 51132995510293) (lf 16980599003)) (node (node (lf 51131384569883) (lf 138553766936676) (lf 51131384569883) (lf 51131384569883)) (lf 68723570810909) (lf 105181121517887267174711324) (lf 3440925))) (node (node (node (lf 13221601413) (lf 3195211) (lf 13221601413) (lf 13221601413)) (lf 10846928735012546469894) (lf 127008023060679) (lf 56631493189671)) (node (node (lf 113810124955783) (lf 3539313) (lf 113810124955783) (lf 113810124955783)) (lf 12684992653) (lf 100949364644900102929432590) (lf 2056437)) (node (node (lf 47832446984211) (lf 123156577386536) (lf 47832446984211) (lf 47832446984211)) (lf 103915996881045) (lf 1761367) (lf 9445872513900345131196)) (node (lf 990895282651873428) (lf 139100905971869) (lf 139103053652125) (lf 3227943))) (node (node (node (lf 10134610055) (lf 3473751) (lf 10134610055) (lf 10134610055)) (lf 22542605918217) (lf 1477224663142154248) (lf 128108608430249)) (node (node (lf 936845489248256140) (lf 3309947) (lf 936845489248256140) (lf 936845489248256140)) (lf 11879702695) (lf 53331750395977) (lf 16712114405)) (node (node (lf 118209782145171) (lf 123157516910646) (lf 118209782145171) (lf 118209782145171)) (lf 135801968320663) (lf 9076798001593970114710) (lf 3293443)) (node (lf 86441664369572614550798350) (lf 860289795624386718) (lf 123710025195679) (lf 3440943))) (node (node (node (lf 92918464454791) (lf 3514795) (lf 92918464454791) (lf 92918464454791)) (lf 128104984289445) (lf 1794253) (lf 68726792429645)) (node (node (lf 7748434236364146507923) (lf 117657408552976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288670225) (lf 941365585509941392) (lf 3080313)) (node (node (lf 32437539397651) (lf 126458065109076) (lf 32437539397651) (lf 32437539397651)) (lf 4228341787) (lf 68725987057755) (lf 3244303)) (node (lf 55528357437477) (lf 55531042086981) (lf 12986944728738600452128) (lf 3391803)))) (node (node (node (node (lf 1409359877) (lf 3211591) (lf 1409359877) (lf 1409359877)) (lf 1026915284316102788) (lf 43435608825863) (lf 130307766132933)) (node (node (lf 112711552966797) (lf 3260781) (lf 112711552966797) (lf 112711552966797)) (lf 3020201997) (lf 14832738445) (lf 202317522370608)) (node (node (lf 14295474325) (lf 100066161770526) (lf 14295474325) (lf 14295474325)) (lf 12282388627) (lf 12544200348022960848916) (lf 68727732019261)) (node (node (lf 33537050976269) (lf 1884262) (lf 33537050976269) (lf 33537050976269)) (lf 12685107381) (lf 139103053766869) (lf 3211553))) (node (node (node (lf 1105927) (lf 3342667) (lf 1105927) (lf 1105927)) (lf 96218610196615) (lf 127008023044231) (lf 1612345298024710182)) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 14027448463) (lf 2056439)) (node (node (lf 47832446984199) (lf 100067638165556) (lf 47832446984199) (lf 47832446984199)) (lf 1098981675319574676) (lf 1540282755446358086) (lf 9445872510601273245884)) (node (lf 34636831121435) (lf 34638576148511) (lf 9298167940976408625308) (lf 3375401))) (node (node (node (lf 13355901063) (lf 3178845) (lf 13355901063) (lf 13355901063)) (lf 26940786647049) (lf 128106595147913) (lf 136904835670185)) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (lf 11745419407) (lf 53331750363153) (lf 16980549845)) (node (node (lf 118209782145159) (lf 138550679928886) (lf 118209782145159) (lf 118209782145159)) (lf 1107986125593821334) (lf 6376087635) (lf 3416479)) (node (lf 999903581552459926) (lf 140750240579760) (lf 122610245099679) (lf 3309875))) (node (node (node (lf 110512261111943) (lf 3228003) (lf 110512261111943) (lf 110512261111943)) (lf 1044928033423917192) (lf 5436448837) (lf 139104127590573)) (node (node (lf 46732801122323) (lf 138548129792016) (lf 46732801122323) (lf 46732801122323)) (lf 97318390276241) (lf 6107603027) (lf 25233924152)) (node (node (lf 87421711769747) (lf 123159664394326) (lf 87421711769747) (lf 87421711769747)) (lf 94905178124558541550665754) (lf 68725718605853) (lf 3178773)) (node (lf 29140078338053) (lf 11953940565911115702276) (lf 140752589668572) (lf 3244349)))) (node (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (lf 30239724216359) (lf 56630687948871) (lf 9003074085041039229124)) (node (node (lf 25840603750407) (lf 3244399) (lf 25840603750407) (lf 25840603750407)) (lf 90673421238059478307602444) (lf 5436465223) (lf 1007715)) (node (node (lf 99516339626117) (lf 125354929586206) (lf 99516339626117) (lf 99516339626117)) (lf 33538930286613) (lf 134705007206597) (lf 1711436586065690684)) (node (lf 85837127663781805736280076) (lf 139100906021021) (lf 139103322218709) (lf 3326241))) (node (node (node (lf 4764852231) (lf 3375445) (lf 4764852231) (lf 4764852231)) (lf 127004935774343) (lf 1646665) (lf 9076870068535266394278)) (node (node (lf 26940249612297) (lf 3449251) (lf 26940249612297) (lf 26940249612297)) (lf 7449485359) (lf 16040845519) (lf 2056419)) (node (node (lf 12282159251) (lf 123157382692916) (lf 12282159251) (lf 12282159251)) (lf 34638307680279) (lf 12617996332616565440534) (lf 17249018081)) (node (lf 52229017165847) (lf 1432179320012783646) (lf 53332690001999) (lf 3522857))) (node (node (node (lf 40133315338247) (lf 3277151) (lf 40133315338247) (lf 40133315338247)) (lf 10920724715757726105608) (lf 1044945627757707400) (lf 1117020816129196200)) (node (node (lf 1812127763) (lf 3539325) (lf 1812127763) (lf 1812127763)) (lf 16040452239) (lf 123709085573321) (lf 16443416757)) (node (node (lf 10067542152) (lf 123158724870216) (lf 10067542152) (lf 10067542152)) (lf 66524279136297) (lf 14967087323) (lf 3547567)) (node (lf 53328528793629) (lf 17181409456) (lf 1004422578034032798) (lf 3473717))) (node (node (node (lf 11342585993) (lf 3391845) (lf 11342585993) (lf 11342585993)) (lf 483373) (lf 7315497029) (lf 138554371571884)) (node (node (lf 46732801122309) (lf 98966515908636) (lf 46732801122309) (lf 46732801122309)) (lf 1466419) (lf 14430150867) (lf 136905708437736)) (node (node (lf 981871590655615122) (lf 1753174) (lf 981871590655615122) (lf 981871590655615122)) (lf 16845889723) (lf 68725987057741) (lf 3326229)) (node (lf 10773348927599370608644) (lf 125908377215173) (lf 6913040483) (lf 3211583))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (lf 125906229469349) (lf 125908377182341) (lf 59930162520101)) (node (node (lf 42333143965709) (lf 3359079) (lf 42333143965709) (lf 42333143965709)) (lf 1532079) (lf 14832771277) (lf 1648378493358686254)) (node (node (lf 12147925139) (lf 123155772080156) (lf 12147925139) (lf 12147925139)) (lf 3691405331) (lf 1744981) (lf 8389615675)) (node (node (lf 33537319477275) (lf 1835104) (lf 33537319477275) (lf 33537319477275)) (lf 68723570860061) (lf 68725718556701) (lf 3244315))) (node (node (node (lf 13221568645) (lf 3490121) (lf 13221568645) (lf 13221568645)) (lf 56627600613383) (lf 118211393167559) (lf 9003074085041038983332)) (node (node (lf 96217938927759) (lf 3441009) (lf 96217938927759) (lf 96217938927759)) (lf 12684992677) (lf 5302181903) (lf 679987)) (node (node (lf 1237015) (lf 100066832859176) (lf 1237015) (lf 1237015)) (lf 11363464594523139899412) (lf 1098995421161226388) (lf 141304224768189)) (node (lf 121508719730837) (lf 16980091053) (lf 139103053717709) (lf 3309861))) (node (node (node (lf 10134560903) (lf 3539285) (lf 10134560903) (lf 10134560903)) (lf 1035927981531652230) (lf 1477224663142154308) (lf 128108608659625)) (node (node (lf 114910844559497) (lf 3187075) (lf 114910844559497) (lf 114910844559497)) (lf 7449600047) (lf 53331750412361) (lf 1728691)) (node (node (lf 12282159239) (lf 109963377180726) (lf 12282159239) (lf 12282159239)) (lf 11437233557518980268054) (lf 1108007568553951382) (lf 3227907)) (node (lf 52231030431767) (lf 12819292319) (lf 12913153249393756454942) (lf 3309867))) (node (node (node (lf 9740205138888510980100) (lf 3440993) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 97318121824393) (lf 745551) (lf 7315693613)) (node (node (lf 10403111059) (lf 100065222246416) (lf 10403111059) (lf 10403111059)) (lf 3288719377) (lf 123709085556881) (lf 16577781943)) (node (node (lf 17044376608787) (lf 1638472) (lf 17044376608787) (lf 17044376608787)) (lf 4094124059) (lf 9224371956933029675162) (lf 3178765)) (node (lf 1297089471455658000) (lf 55531042054213) (lf 1585320401457348688) (lf 3506487)))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1204359) (lf 1204359)) (lf 125906229436549) (lf 1630279) (lf 1603340847750594596)) (node (node (lf 112710479126669) (lf 3539303) (lf 112710479126669) (lf 112710479126669)) (lf 4094042157) (lf 15906480325) (lf 7449976881)) (node (node (lf 117110136283283) (lf 138548935098396) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 1531274456545771588) (lf 16980598971)) (node (node (lf 33537319477269) (lf 1867876) (lf 33537319477269) (lf 33537319477269)) (lf 68723570745373) (lf 123709890978005) (lf 3522845))) (node (node (node (lf 11074183301) (lf 3244363) (lf 11074183301) (lf 11074183301)) (lf 10847144907794660253702) (lf 118210990497927) (lf 61029808136231)) (node (node (lf 927828394321764486) (lf 3359091) (lf 927828394321764486) (lf 927828394321764486)) (lf 15906349229) (lf 14027448519) (lf 2007267)) (node (node (lf 30238650327047) (lf 125355600674856) (lf 30238650327047) (lf 30238650327047)) (lf 134702859460757) (lf 52232641470535) (lf 9445872513900345000124)) (node (lf 990895282651873420) (lf 139100905906333) (lf 9298167940976811344028) (lf 3260711))) (node (node (node (lf 11208351879) (lf 3490135) (lf 11208351879) (lf 11208351879)) (lf 31339370061863) (lf 1477224663142137864) (lf 136904835899593)) (node (node (lf 936845489248256136) (lf 3342715) (lf 936845489248256136) (lf 936845489248256136)) (lf 12819243183) (lf 5436448841) (lf 16712114389)) (node (node (lf 100615985488007) (lf 125356540198966) (lf 100615985488007) (lf 100615985488007)) (lf 855784546461073558) (lf 6376104027) (lf 3318163)) (node (lf 105014032031895) (lf 17248542897) (lf 123710025162959) (lf 3457327))) (node (node (node (lf 110510650499207) (lf 3539297) (lf 110510650499207) (lf 110510650499207)) (lf 128104447385737) (lf 1794255) (lf 68726792429613)) (node (node (lf 1220629) (lf 125353990062096) (lf 1220629) (lf 1220629)) (lf 11879702697) (lf 1008921229322190992) (lf 25233924152)) (node (node (lf 10404368998033204142098) (lf 136353669906516) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8254906427) (lf 53332555816989) (lf 3326223)) (node (lf 29139809902597) (lf 55531042021381) (lf 1585320401457250336) (lf 3522875)))) (node (node (node (node (lf 2483101701) (lf 3227975) (lf 2483101701) (lf 2483101701)) (lf 1026919682362613892) (lf 56630687899719) (lf 130307766132901)) (node (node (lf 918828891648401540) (lf 3309933) (lf 918828891648401540) (lf 918828891648401540)) (lf 7315234853) (lf 15906480269) (lf 1657385143260282928)) (node (node (lf 12147925125) (lf 109961766567966) (lf 12147925125) (lf 12147925125)) (lf 1482805) (lf 1531274456545656852) (lf 68727731888189)) (node (node (lf 51129237020685) (lf 2031736) (lf 51129237020685) (lf 51129237020685)) (lf 12685107357) (lf 121510733455517) (lf 3244321))) (node (node (node (lf 1543577607) (lf 3359055) (lf 1543577607) (lf 1543577607)) (lf 127005338443943) (lf 963883583378350214) (lf 1612349146650951718)) (node (node (lf 26939175854089) (lf 3375481) (lf 26939175854089) (lf 26939175854089)) (lf 3288719399) (lf 14966972615) (lf 2023651)) (node (node (lf 10256632915856606773254) (lf 109963242962996) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1098977826827436180) (lf 1540282755446358038) (lf 141304224751841)) (node (lf 52229017165851) (lf 34638307647519) (lf 1826911) (lf 3408169))) (node (node (node (lf 13356032135) (lf 3277149) (lf 13356032135) (lf 13356032135)) (lf 31339370061833) (lf 128106595131529) (lf 1117020816129425608)) (node (node (lf 1812111379) (lf 3441021) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 5436416017) (lf 16980549813)) (node (node (lf 7896026205551422750854) (lf 1490998) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1107989974220062870) (lf 8255168603) (lf 3449251)) (node (lf 999903581552459918) (lf 17181425852) (lf 122609976598687) (lf 3375413))) (node (node (node (lf 9731907717) (lf 3309923) (lf 9731907717) (lf 9731907717)) (lf 1044931881915957384) (lf 6241787981) (lf 139104127393965)) (node (node (lf 29139004465157) (lf 1179664) (lf 29139004465157) (lf 29139004465157)) (lf 11879686289) (lf 5704933395) (lf 141303956300009)) (node (node (lf 102815008792731) (lf 125358687682646) (lf 102815008792731) (lf 102815008792731)) (lf 12819341499) (lf 53332555767885) (lf 3227925)) (node (lf 55528894341157) (lf 117111747322053) (lf 140752589668560) (lf 3277117)))) (node (node (node (node (lf 4630814725) (lf 3375433) (lf 4630814725) (lf 4630814725)) (lf 25841275035655) (lf 56630151012359) (lf 9003074085041039229092)) (node (node (lf 9961593105863934074886) (lf 3285391) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879686309) (lf 6376005711) (lf 1007699)) (node (node (lf 117108525670533) (lf 126454441230366) (lf 117108525670533) (lf 117108525670533)) (lf 33538661720085) (lf 121510330671253) (lf 1711436586065559612)) (node (lf 85837127663780156267462668) (lf 12685058221) (lf 123709890928797) (lf 3178789))) (node (node (node (lf 2617434119) (lf 3391829) (lf 2617434119) (lf 2617434119)) (lf 127005875364007) (lf 44535120453701) (lf 9076843046387410583718)) (node (node (lf 44532435656713) (lf 3473785) (lf 44532435656713) (lf 44532435656713)) (lf 4228243495) (lf 14966972559) (lf 2056403)) (node (node (lf 14429642899) (lf 125356405981236) (lf 14429642899) (lf 14429642899)) (lf 30239992635415) (lf 135804653068487) (lf 141304157634784)) (node (lf 52231030448159) (lf 1432179319744348190) (lf 53332690001951) (lf 3162411))) (node (node (node (lf 40134925950983) (lf 3318163) (lf 40134925950983) (lf 40134925950983)) (lf 10920724719606218145800) (lf 1044949476249747592) (lf 1117020815994978472)) (node (node (lf 3422740499) (lf 3383707) (lf 3422740499) (lf 3422740499)) (lf 8781505959783715618958) (lf 114912858284177) (lf 16712130791)) (node (node (lf 1228948) (lf 125357748158536) (lf 1228948) (lf 1228948)) (lf 66524279119913) (lf 14832853147) (lf 3383707)) (node (lf 53328528793617) (lf 1613893) (lf 1843297) (lf 3506485))) (node (node (node (lf 13490069641) (lf 3424613) (lf 13490069641) (lf 13490069641)) (lf 483375) (lf 5167947789) (lf 1957999)) (node (node (lf 10182836931262867980292) (lf 100066027552796) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 3691421747) (lf 14698586323) (lf 140754200477928)) (node (node (lf 981886983952629915) (lf 125359358771296) (lf 981886983952629915) (lf 981886983952629915)) (lf 9224227824150620029082) (lf 53332555702301) (lf 3211543)) (node (lf 99517413531813) (lf 117111478853765) (lf 194620404039779) (lf 3244351))))) (node (node (node (node (node (lf 141838207991812) (lf 3178821) (lf 141838207991812) (lf 141838207991812)) (lf 125905424130181) (lf 954875284611965060) (lf 55531981545509)) (node (node (lf 9887797121271134789636) (lf 3408231) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12483674284) (lf 15906513101) (lf 16040902862)) (node (node (lf 14295408787) (lf 125354795368476) (lf 14295408787) (lf 14295408787)) (lf 3959840787) (lf 51132995625029) (lf 8255135803)) (node (node (lf 33537051025429) (lf 126459138850916) (lf 33537051025429) (lf 33537051025429)) (lf 33538661785629) (lf 68725718491165) (lf 3326235))) (node (node (node (lf 10000375941) (lf 3539273) (lf 10000375941) (lf 10000375941)) (lf 56628540203047) (lf 127007486189767) (lf 1892455)) (node (node (lf 113810124972175) (lf 3457393) (lf 113810124972175) (lf 113810124972175)) (lf 11611185293) (lf 7449862223) (lf 1666398938913718322)) (node (node (lf 30238650327059) (lf 116559507521576) (lf 30238650327059) (lf 30238650327059)) (lf 11363464596172608667668) (lf 9003002017000365523092) (lf 139104127525053)) (node (lf 846763051944411276) (lf 16980091037) (lf 121510330736797) (lf 3326245))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (lf 1384489) (lf 12101424440460528091144) (lf 136904835915977)) (node (node (lf 792713258540826760) (lf 3219847) (lf 792713258540826760) (lf 792713258540826760)) (lf 7449468943) (lf 5436465225) (lf 9224480056518695862450)) (node (node (lf 14429642887) (lf 116560447045686) (lf 14429642887) (lf 14429642887)) (lf 11437260579666835849238) (lf 1108003719927611542) (lf 3252619)) (node (lf 52231030431759) (lf 12819226783) (lf 12913148743045081579550) (lf 3326251))) (node (node (node (lf 9740205152082650513412) (lf 3473761) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 128104984289447) (lf 181425459019852) (lf 8389501005)) (node (node (lf 14161207443) (lf 109960827043856) (lf 14161207443) (lf 14161207443)) (lf 26941055115281) (lf 123709085524113) (lf 16577650871)) (node (node (lf 32437673631771) (lf 117661971955796) (lf 32437673631771) (lf 32437673631771)) (lf 8254890043) (lf 1810525) (lf 3244301)) (node (lf 1351717) (lf 46734143692805) (lf 12986944728738600452128) (lf 3522871)))) (node (node (node (node (lf 9798992004) (lf 3342661) (lf 9798992004) (lf 9798992004)) (lf 810742502202318980) (lf 47834058006599) (lf 1603336999258325028)) (node (node (lf 112711552868493) (lf 3178861) (lf 112711552868493) (lf 112711552868493)) (lf 7315267629) (lf 13758931085) (lf 7315529777)) (node (node (lf 10537312389) (lf 1277980) (lf 10537312389) (lf 10537312389)) (lf 12148170899) (lf 1531274456545771540) (lf 2072701)) (node (node (lf 51129505521685) (lf 136354877866086) (lf 51129505521685) (lf 51129505521685)) (lf 11658617006051033448476) (lf 139103322218715) (lf 3522847))) (node (node (node (lf 13221666949) (lf 3260747) (lf 13221666949) (lf 13221666949)) (lf 10847144912193109417990) (lf 127007083520135) (lf 1612349146651181126)) (node (node (lf 927837190414786694) (lf 3391859) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906218125) (lf 14966989007) (lf 2007251)) (node (node (lf 47830836371463) (lf 136350717116456) (lf 47830836371463) (lf 47830836371463)) (lf 846776247694688404) (lf 47834326425623) (lf 9445872513899808129212)) (node (lf 990895282651824268) (lf 9298010295745849426076) (lf 9298167940976811278492) (lf 3309863))) (node (node (node (lf 13355835527) (lf 3359067) (lf 13355835527) (lf 13355835527)) (lf 26940786663433) (lf 128106595147973) (lf 136904835899561)) (node (node (lf 936845489248239752) (lf 3375485) (lf 936845489248239752) (lf 936845489248239752)) (lf 11879702671) (lf 6510223437) (lf 16712114357)) (node (node (lf 118208171532423) (lf 126456051843126) (lf 118208171532423) (lf 118208171532423)) (lf 1107989974220161190) (lf 8255152219) (lf 3326211)) (node (lf 855771350710796430) (lf 17248526513) (lf 123710025162911) (lf 3522863))) (node (node (node (lf 11342520455) (lf 3162467) (lf 11342520455) (lf 11342520455)) (lf 792726454291169416) (lf 14631420108) (lf 13429788191944442740780)) (node (node (lf 29139004465171) (lf 126453501706256) (lf 29139004465171) (lf 29139004465171)) (lf 11879702673) (lf 1728595) (lf 25233924152)) (node (node (lf 10404369013426501156891) (lf 138552693194836) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3959840795) (lf 68725718605909) (lf 3522833)) (node (lf 55528894308389) (lf 11953868503918762827780) (lf 1585320401323032608) (lf 3178813)))) (node (node (node (node (lf 4630585349) (lf 3260743) (lf 4630585349) (lf 4630585349)) (lf 1026919682631049348) (lf 47833655336967) (lf 128108474179749)) (node (node (lf 918828892453707908) (lf 3342701) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094009357) (lf 8707854109071898083468) (lf 202317522141232)) (node (node (lf 14295408773) (lf 116558836432926) (lf 14295408773) (lf 14295408773)) (lf 33538661834773) (lf 121510330785989) (lf 68726792364093)) (node (node (lf 51131384569877) (lf 2064508) (lf 51131384569877) (lf 51131384569877)) (lf 16980091067) (lf 139103053766813) (lf 3277089))) (node (node (node (lf 2617319431) (lf 3178833) (lf 2617319431) (lf 2617319431)) (lf 100616656707719) (lf 1035941177416278150) (lf 128108608413863)) (node (node (lf 44531361898505) (lf 3408249) (lf 44531361898505) (lf 44531361898505)) (lf 4228259887) (lf 16040714439) (lf 2023635)) (node (node (lf 10256777031044682629126) (lf 116560312827956) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1098981675319459988) (lf 1540278906820018198) (lf 17249050873)) (node (lf 18144022421519) (lf 1432179320012849198) (lf 53332690034775) (lf 3457321))) (node (node (node (lf 7305658333200028598407) (lf 3342685) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10920724719606218145828) (lf 1044949476249747652) (lf 1117020816129425576)) (node (node (lf 3422724115) (lf 3473789) (lf 3422724115) (lf 3422724115)) (lf 12819226767) (lf 6510223377) (lf 16443547861)) (node (node (lf 10134659209) (lf 116561655005256) (lf 10134659209) (lf 10134659209)) (lf 31339772813353) (lf 8255135771) (lf 3482023)) (node (lf 999903581552427150) (lf 140750240579760) (lf 1008928926708973774) (lf 3391797))) (node (node (node (lf 11342520453) (lf 3342691) (lf 11342520453) (lf 11342520453)) (lf 1044931881915941000) (lf 7315529805) (lf 138554371768492)) (node (node (lf 46731190509573) (lf 86871887822876) (lf 46731190509573) (lf 46731190509573)) (lf 11879653521) (lf 6107619411) (lf 1153058410315284712)) (node (node (lf 120407194837147) (lf 136353804124246) (lf 120407194837147) (lf 120407194837147)) (lf 12685107355) (lf 68725987057749) (lf 3277077)) (node (lf 55528894275589) (lf 125907840344261) (lf 140752589652176) (lf 3309885)))) (node (node (node (node (lf 9463472261) (lf 3408201) (lf 9463472261) (lf 9463472261)) (lf 56628003282983) (lf 56630687883271) (lf 8707908163813707907236)) (node (node (lf 9961593105864873598982) (lf 3309935) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12685025453) (lf 7449747535) (lf 1007667)) (node (node (lf 117110136348821) (lf 136350046027806) (lf 117110136348821) (lf 117110136348821)) (lf 11363464596172608782372) (lf 1098999269653364932) (lf 14020088513050138345532)) (node (lf 85837127663781805736230924) (lf 12685058205) (lf 139103322218701) (lf 3195173))) (node (node (node (lf 4764917767) (lf 3424597) (lf 4764917767) (lf 4764917767)) (lf 127005875298439) (lf 40136939708425) (lf 9076870067985174806694)) (node (node (lf 44533509529617) (lf 3506553) (lf 44533509529617) (lf 44533509529617)) (lf 3154436111) (lf 16040714383) (lf 2056371)) (node (node (lf 10671546503) (lf 136351522422836) (lf 10671546503) (lf 10671546503)) (lf 34638307581975) (lf 122609976533143) (lf 3162371)) (node (lf 17044242358287) (lf 12819325111) (lf 53332689936415) (lf 3195179))) (node (node (node (lf 40134925950981) (lf 3342687) (lf 40134925950981) (lf 40134925950981)) (lf 10920724719606218129416) (lf 1044949476249731208) (lf 1941613)) (node (node (lf 82814444134824463330082835) (lf 85771570872336) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450033) (lf 123709085573265) (lf 16712130775)) (node (node (lf 10067542152) (lf 126457259802696) (lf 10067542152) (lf 10067542152)) (lf 1531963) (lf 14967070931) (lf 3178761)) (node (lf 53328528777233) (lf 46734412161093) (lf 53332690051153) (lf 3522869))) (node (node (node (lf 13490266249) (lf 3457381) (lf 13490266249) (lf 13490266249)) (lf 163831125229612) (lf 7315628109) (lf 7449927759)) (node (node (lf 10182981046450943836164) (lf 109961632350236) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 3959857203) (lf 14295916691) (lf 140754200461544)) (node (node (lf 981886983818403986) (lf 126458870415456) (lf 981886983818403986) (lf 981886983818403986)) (lf 1548349) (lf 68725987057693) (lf 3277079)) (node (lf 95119098552453) (lf 125907571875973) (lf 15504023779) (lf 3277119))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14ca4ccc4150a65 0x3a4cdc41b0b76 0x267e034899d80ea 0xd361a686b906a9) (w 0xcbe19786b1066d 0xcba1aac30b06a1 0x14d24d0c11b0406 0xa9c0d349a389e2)) (q (w 0x1a7428649a5854a 0x235442089a78e32 0x21f443f87550eae 0x26a633083e50c22) (w 0x26ae0388079001d 0x1cba4d6c8d310f5 0xcca397c7330d56 0x23744234733873e))) (q (q (w 0x18cc3518344935f 0x1d5c3ac88890fca 0x88c29c884b109a 0x23743f04757882a) (w 0x26ce46988d09363 0x26de38c89b590c6 0x187e30f86ad0c49 0x2ba312c26507a1)) (q (w 0x1b0c31d42db85b6 0x1a9429a49b98d72 0x14a435785209377 0x1ca435e85228a43) (w 0xbf41a145298da6 0x143a4dfc131137b 0x45400749c189e2 0x4fc00749c3820a)))) (q (q (q (w 0x14da4e3c139138b 0x15224e4c4f10262 0x10942a1c5430d6e 0x1aa419945498b9a) (w 0x4841fe85249397 0x273e4d988a2939b 0x1ca23d6c89d0f59 0xf1c14349d18d66)) (q (w 0x17ec31743c18782 0x275608c852293a7 0x275e42388dd1075 0x1be4359872b132d) (w 0x276e39b899693b3 0x1bfe37f86a90df9 0x224a4eec8c71055 0x23744304893913a))) (q (q (w 0x27864eb851093bf 0x278e3ae88ad0d4d 0x26524f2c8bb0fb1 0x194c37f49e793b6) (w 0x183a4f5c94513d3 0x234c41e49ed8d42 0x186a4f8c86313df 0x277c42349f38ca2)) (q (w 0x27d61ac832293bf 0x21a24fbc42b0c79 0x1b9c1a849f990d6 0x27f6215854693f7) (w 0x20fa4ffc6c90df1 0xfd428f4a019176 0x275636d89d49407 0x281647d81191201))))) (q (q (q (q (w 0xd02503c2f1050d 0x1482504c2c3057e 0x12543984a0b87ea 0x1f863f08340941b) (w 0x25ea4fac2fd13e9 0x4644a34a0f8dbe 0x1b8437d4a119266 0x1e0250ac6531427)) (q (w 0x1b4c4b6474d8e9a 0x1b4c49b47818d92 0x250c08c8970942f 0x285e36a8a169433) (w 0x21a43778759117d 0x1f1442e883090d3 0x1be250dc27f08ce 0x1b8437c4a1d8dbe))) (q (q (w 0x28861878332943f 0x3a511c6530df5 0x1a7c1924a25885a 0x28a61d0872c944f) (w 0x1f1e13f87510f8d 0x28ae3eb88d3116d 0x28be4fa8a2d8dde 0xd32518c4fb0a45)) (q (w 0x28ba519c3c5046e 0x1a8c3074a3586b2 0x28e63868286946f 0x28140888113126d) (w 0x28ee1858332940b 0x28f622d848308b9 0xa1a3c1c7510f05 0x234c3eb4a3f853a)))) (q (q (q (w 0x210c43587dc9483 0x291628883231487 0x291e43f88a91081 0xcca524c60f0a22) (w 0x8c41a64a4b8756 0xc943528512949b 0x29463628526949f 0x1cba529c86b1085)) (q (w 0x22ec45c4a558cbe 0x29664f788b694af 0x221252dc5cf0a85 0x297e43c8a5d91ba) (w 0x298635b86c506a5 0xd4a071c0e3039d 0x1a942884a6385f6 0x299e3e2827e94cb))) (q (q (w 0x9da534ca590dd5 0x3a535c2f103fa 0x29be0a38a6d827a 0xd4a538c11102c5) (w 0x1b545254a738dce 0x4ec0074a4b8616 0x255453bc14514eb 0x29ee1d383da94f3)) (q (w 0x23524f2c9e511a9 0x279438e4a7d9176 0x29fe03e815a93cb 0x582540c05902c5) (w 0x1b3437d4a8380fa 0x1b1e39186c6950b 0x43c391c103001d 0x1ed2544c15d150f)))))) (q (q (q (q (q (w 0x58a545c7d711a6 0x29dc4d58a8d821e 0x40c4d54a8f8276 0x2a46547816102ba) (w 0x175a549c48d0cf5 0xfec31045618ac2 0x2a5635283208baf 0x219454bc8bb1041)) (q (w 0x2a6e2f6844b1533 0x1f0454ec8b30e89 0xaa433d4a9f800e 0xa1a550c61b0c42) (w 0x20b2551c3990752 0x2a762338007153a 0x1c724dbc9b70bc9 0x2a962f789b5936a))) (q (q (w 0x20b2553c2fd063d 0x1a6c3064aa99166 0x2ab618583349557 0x2abe41e88d3103d) (w 0x165c2b24ab1888a 0x19c430d4ab382ee 0x2ade17e8340956b 0xe6e1cd83ad050d)) (q (w 0x1d3a1d6c1ef0c1d 0xa8c549474f8ea2 0x1d4630e82770c42 0x1a843054ab9840a) (w 0x20f443d850d1577 0x21ac4264abd8ea6 0x42451047e58fca 0x28860f782568213)))) (q (q (q (w 0x143a55fc311050d 0x2532560c57901f2 0x13c42994ac38cc2 0x2b1e3f28344958b) (w 0x1ee4564c86b1049 0x2b3612e844b1597 0xf64567c3a30781 0x135c2f64ad187b6)) (q (w 0x2b561f2850c95a7 0x143a500ca0111a9 0x2354421871d0d3a 0x1f643ee87550eb2) (w 0x1d1c3a280068eab 0x1d1e3ae87e08e8b 0x143a3acc6cb0c35 0x25723aec3230d4a))) (q (q (w 0xf9449e47d98cc2 0xf944a247e1926a 0x11ec38c4ad7929a 0x8f455f835095b3) (w 0x2b6e1858330957f 0x9743ddc75b0f75 0x1f9e3ad87e695bb 0x112a496c6611259)) (q (w 0x1d6c3ef4adf89a2 0x1f7e54f827e8eb7 0xc8254fc20b15b5 0x2ac428a4ae18eaa) (w 0x25944c684d107ca 0x2b96268844495c7 0xd023e0c7c104fd 0x28042874ae78d46))))) (q (q (q (q (w 0x1a7438c4ae98e32 0x20ec4678aeb8a1e 0x1a7c3528ae895db 0x2bc634d860a95df) (w 0xa1a416c82d08cd 0x1a7438e4af38726 0x1d4c41e88d10a1a 0x229e45488a695eb)) (q (w 0xf942f78a990889 0xf942224a9989a2 0x2be64d6881e95ef 0x1f5c41e8a650645) (w 0x2bf64d687b495f7 0x2bea57fc02d0665 0xa941994afb91a6 0x208e45488229603))) (q (q (w 0x2c0e26884d711cd 0x33a582c089035d 0x19cc30e4b0789d2 0x2c2e2ba850c9613) (w 0x1cfe3a0873f000d 0x17a23a0c8a90f6d 0x2b1c29b4b0d8af2 0x2c3e2da85e8958f)) (q (w 0xd12588c57911f9 0x940074b1385fa 0x2c5e2028620962b 0xd4258cc031001d) (w 0x7bc12d4b1b8d62 0x2c7e0b981aa963b 0xc84590c69f0e39 0x1d4c3eb88d11647)))) (q (q (q (w 0x1f5e26889648ea7 0x234629c89df0bd9 0x1bea592c4050a41 0x1bfa593c6370dba) (w 0x22043084b2993b6 0x18dc5944b2b90d6 0x2cb609281589653 0x148a597c6c90df5)) (q (w 0x1b7437e4b318b52 0x1fc4b246fd8c6e 0xc6c1f28721125a 0x233c41d850f0a1a) (w 0x2b8c076815c925b 0x14dc092893100fe 0x1b2c49688dd108e 0x24b61ab84f10aee))) (q (q (w 0x14dc599c12502c1 0x19843904b3589e2 0x20ec287831b166f 0x2cd442388dd119e) (w 0x24b62788577125a 0x2b861c580f915c1 0x4945708a89121d 0x1542068219158e)) (q (w 0x2cd6278857705fa 0x103459a892d1319 0x25c4594897b0d96 0x164225492d8d9a) (w 0x2ce63668970966b 0x2a2448780f915c5 0x1b2c02a840d0286 0x24c2544cb390aee))))))) (q (q (q (q (q (q (w 0x58c47a8b3b80f6 0x26a40ee81ef167b 0x259457180ed1532 0x15dc365898d1246) (w 0x2ce4544840d1533 0x2554594892d0856 0x5041e28b1a925b 0x1d541924a898dba)) (q (w 0x3b44878aef0716 0x2a640ae8a910cc2 0x15dc365898d081a 0x26340f786cd12e2) (w 0x2a444b247558d96 0x2b04286890f07ca 0x14e442388dd1076 0x5244bd84f10b7a))) (q (q (w 0x24c42bb8755024a 0x10344c689711246 0x1c623aac6cd0d96 0x2a243aa4a998cc2) (w 0x2c9c594892d0472 0x24b627d85448eab 0x1c6a544c6dd1509 0x1792571c6690712)) (q (w 0x1640ac4aef93be 0x2162593c1251637 0x171e2e3846713ba 0x58a057c2d3015d) (w 0x5cc0e849dd80fe 0x2ce642485369653 0x1f961a487e50a6d 0x250c59fc6cf0df5)))) (q (q (q (w 0x1d563aa86370dba 0x2bca5a0c8d91531 0xf742904af3873a 0x2d1639d89849687) (w 0x95a37ec6fd0eaa 0x13ec2924b478f76 0x2b862c28ae09693 0xd425a5c8dd10f1)) (q (w 0x1a8c3064b4d8282 0x2c25a8c323169f 0xa7410940b185a6 0xcc41ed811b16a7) (w 0xf6a08dc39f0666 0xccc0168213053a 0x2d5e350862e96ab 0xf641ea82ef15e5))) (q (q (w 0x2d6e2c289c096b3 0x1ae439586150661 0x1b3c37f86f90d66 0x1afc14e833096bb) (w 0xf025afc2a30e56 0xcc41ea8b550416 0x2d8e2c2850e96c3 0x2d960b381691435)) (q (w 0x1be25b3c65708b5 0x2dae39d8b698d9a 0x1b7432085ff0c79 0x1b3c39d8a1c96db) (w 0x2dc653e887c96df 0x2bfe1858aff15b5 0x2dce28085c90a81 0x52c5bac5030a8d))))) (q (q (q (q (w 0x27b42884b778dce 0x13fc0074b7987ca 0x268c4eb850e96f7 0xe541d1828696fb) (w 0x2e061ee862296ff 0x69c0d785910301 0xcc25c1c3db0542 0x2e16141830d0426)) (q (w 0xd4a5aacb550661 0xcba5c3c05300aa 0x16144d44b8983ce 0x2e3625b86889717) (w 0x6ba5c7caf90891 0x1a843194b91854e 0x2e5632386fa9727 0x90a452c8bb1149))) (q (q (w 0x11c0b04b9785a2 0xd445c38b969733 0x2e5e0a4854706a6 0x10544e089d70a6d) (w 0x289c38f4b9b89e2 0x22ec45488d50fb6 0x58c0118334944f 0x2e7e4e38b9d822a)) (q (w 0x1a8c435888b0c65 0x1cec37f484d909a 0xe2c2c28a4e9117 0xf0c5bf4a4f81f2) (w 0x2e6a5d0c3d907b6 0x21343f24ba3824a 0xe745b047e58a6e 0x172c0bf484d8782)))) (q (q (q (w 0x41416781d7039e 0x13842fb4ba587b2 0x5a42ac4ba78b3e 0x2eae500871e9753) (w 0x18325d6c8bb10f9 0x19b40f5871f16e2 0x2ebe220869696e3 0x2ec61d08b5d16a9)) (q (w 0xc0c18283ed0fbd 0x22b441f86a70a26 0x233c46a88dd1176 0x286a456cb710e3e) (w 0x144c30683eb03d6 0x9fa41fc83f10fa 0x7643e2819f0106 0x139c41888f510ba))) (q (q (w 0xf741f5845908ce 0x291c30547c5881a 0x1e2c3e28513148f 0x1c0c382883f1176) (w 0x5845cf8923115a 0x28644d584f10b0a 0x198419a80ed020a 0x243c4cb82130566)) (q (w 0xdfc1d0839d15e6 0x26345aa811b0bf6 0x107c5ce89650c9a 0x25ec4a1841b082a) (w 0x222c39d824706ae 0x46e36f86b90d52 0x25523e2c65f0e55 0x1e2208dc6e10236)))))) (q (q (q (q (q (w 0x2ea40cc884f11ba 0x255241fc4f702d2 0x2ec44cb48bb8dc2 0x22225b8c73b1286) (w 0x1aa45b84ba99152 0x2e945794b718d72 0x21340ae839f0726 0x25c2426cb9f16c2)) (q (w 0x22a4292884b1392 0x96410987b70c2e 0xccc02c81e7054a 0x2e741238163066a) (w 0x6f40e081988f6f 0x1f8c42583490a76 0x1a7c46e88a90f12 0x18cc45688851112))) (q (q (w 0x2bcc2fd86610566 0x19345aa898d06fe 0x16140198b9b12ca 0x28644e1890f09e2) (w 0x4c43db80ed0222 0x91c4bd884d1246 0x1ae435b86a90e76 0x2dc44a182230dbe)) (q (w 0x91c08d88bb06ae 0x14fc21c411b9116 0x11a41fc800908b2 0x3840d285b10246) (w 0x17dc0b081630ab6 0x696273807d0bea 0x250a1a4c0791519 0x1b3c1fcc95506ae)))) (q (q (q (w 0x289a29dc73b0df2 0x21fc1c5858501f2 0x2a44306890f10fa 0x17ec330894303de) (w 0x1b2429d8997131a 0x1cec37c86cf0d96 0x1b2c366865912e2 0x91c445811b0df2)) (q (w 0x198438d411b8e76 0x46e08d89928b63 0x86433e840d0c7d 0x135412c8695088e) (w 0x1b7429d478980c2 0x1ede36789428a77 0x161445488411381 0x58c487887f01da))) (q (q (w 0x19844cf8b7f0c22 0x26344bd81ef07ca 0x2782426c97112ca 0x13c4486853501f2) (w 0x258c4bc8b7f07ca 0x2136426896f1316 0xf943308b2b1085 0x26344bd89c103de)) (q (w 0x3b44cb897112ca 0x17cc062856702c6 0x1edc42685b50bea 0x49409d814905f2) (w 0xd3c1a8829f047a 0x190412383d907aa 0x14ec36686c90c8e 0x1cec37f86f90d62))))) (q (q (q (q (w 0xbd45d040c58dba 0x1e2452788f5121e 0x207c45188410fb6 0x21fc46988a90f6a) (w 0x1984143861110f6 0x25944c681ef07ca 0x1f6c527429f92e2 0x18dc1a947899082)) (q (w 0x20231bc1490a8e 0x5741a980470042 0xefc14f484d82c2 0x191c32089970786) (w 0x31436686c90d5a 0x1cec37f86f90a76 0x1be436789430dba 0x21fa062c6dd0e76))) (q (q (w 0x840ae429f9152 0x1b2c37d453b82c2 0x21f636e864110f7 0x46a442c111065d) (w 0x229441040c5818a 0x18426a844d0d32 0x208616583d88237 0x22261ce8af30782)) (q (w 0xf541ed82f50781 0xbbc05282dc915b 0xe7457988890782 0xa8c1ed42dd915a) (w 0x1a8c3ee83249113 0x21fc42183ad10d6 0x161407c88a90a1a 0x1e260f783e50f12)))) (q (q (q (w 0x22e243fc23d069d 0x278638e88bb94fa 0x2e4c29b4a278dd6 0x29f64d788b4949f) (w 0x39c58c4a918a72 0x14d2073c5230a42 0x13c4595c6eb14fa 0x2d861df828696ab)) (q (w 0xcba5b8cb87001d 0x6aa5c3c0210046 0x29642874b9f82ea 0x2ec62788ba58dd6) (w 0x2e640074bb38b0a 0x270a5ccc105022a 0x243a5cccb9900a2 0x2e7453b4b8b9716))) (q (q (w 0x14925dac15d0616 0x2c56362830f162a 0x26541ad8bb512a9 0x1441204b999732) (w 0x2ede45b86ea976b 0x2bcc56d8a3f07b5 0x25c4278897a9773 0x183c5a588469777)) (q (w 0x17ec20a83e50a6e 0x28fe1668a3e908f 0x28fa5a5c0490c79 0xf6c1998337061a) (w 0x2ef62da81d6866f 0x209443588bf0dd5 0xd4c373897a904b 0x2ee25dfc30b14ee)))))))) (q (q (q (q (q (q (q (w 0x2ee61e183bf0e72 0x265c4878a6916c5 0x44408c89711776 0x2efc295815d01da) (w 0x29dc5dc830b173a 0x1baa5dcc30b173a 0x4642924bbb94fa 0x2ee453c834c977f)) (q (w 0x2ee61ad830b173a 0x273e38c89cf0d31 0xf425e0c63f0cb5 0x3144ca4bc38796) (w 0x2f1e1ad8954978b 0x28f42054bc9978a 0xcc232bc65716ce 0x11325b3c6ad0d86))) (q (q (w 0x1b0c19a4bcb89aa 0x13ec5df4bcd8d5a 0x121c2fb4bcf8db6 0x1d3e3a7800697a3) (w 0x6640cf808316c9 0x17242a1408383b2 0x2d96030844c8333 0xf525e9c8bb0dd5)) (q (w 0xd3a5eac37f0762 0x2ee25ebc3c31042 0xd2e5e486a90696 0xf6c19783bf147d) (w 0xd2c5eb8af307aa 0xd2e5e4830b02ba 0x2f240628b991771 0x5844d5884c9733)))) (q (q (q (w 0xefc14382f514ee 0x45408283d507b6 0x2f5c123834b15e6 0xc2c5e28b990d52) (w 0xf9408d434b9792 0x267c330896511ea 0x25c409d898d1356 0x270a426c15d02c6)) (q (w 0x29dc0b08353008e 0x21345dcc30b022a 0x2e6435486d90db6 0xd4a426cbc51792) (w 0x1ce44cb4b99847e 0xa1a1a5c84d0696 0xbac47a484d8786 0x58c53b8075178b))) (q (q (w 0x2ee63548bb902ba 0x2f125e4c2eb11d5 0xbac474499f933e 0x584082899e97af) (w 0x2e7453b899f82ba 0x2ee61a5830b1772 0x23c25ecc6cf1329 0x2874007807505d6)) (q (w 0x1f925edc045027a 0x259427887e5882a 0x2f764aa897112f6 0xcd44c982130c9a) (w 0x1be435c86dd173a 0x4941d889950dfe 0xf6c1ce8bd917b6 0xb7c1268bb907b2))))) (q (q (q (q (w 0x2f6e1a58163048e 0x25c23784df0195 0x23c407385990b1a 0xbac16b8b9d066a) (w 0xe7c1ec8af3162a 0x11416f83db073a 0x185c10940e782c6 0x14945ce8335162b)) (q (w 0x1bfc37c86b70d72 0xf6c1ce824701ce 0xd2c5ec8bdb05be 0x2f7427380cc81cf) (w 0x2bcc4c982d7178a 0x265450e86f90dba 0x39c08c8157065a 0xf6c5dc824d024a))) (q (q (w 0xd2c16f83d90762 0x2652073c34b133e 0x2f1c073824d8e76 0x161438e40e79772) (w 0x1b641068334865b 0x267e2fd86308697 0xd5243fc6e510fd 0x10bc22e4bb98dca)) (q (w 0x2c065808334978f 0x552452c8a51171 0x2e2245cc00b0012 0xb4c0eb4b8986fe) (w 0xd32169c3c9069a 0x17ec31943c98596 0x84a5edc41517b3 0x2f7619a852507f6)))) (q (q (q (w 0x2f7e367873b143d 0x31a5f0c2eb11e5 0x239a5f1c047009a 0xbac4764be585d6) (w 0x2fa61e083d897cf 0x148a5f5c051069d 0x39c4a14bed8b36 0xa1a5f8c35d17df)) (q (w 0x2d8a5f9c3a5072e 0x2fc44ca4bf581f2 0xf0c1e483d897e3 0x2df62788b7c8793) (w 0x58c5fbc0250a49 0x1adc354811717f3 0x2ff61e2834c97f7 0x39c32381a51789))) (q (q (w 0x1bfc37c86cd0d92 0x69606282df07b6 0x2204226868f0c21 0x210c469886b103e) (w 0x243407c8511107a 0x262c4b18ba107ca 0x263241ec4f105be 0x2e8448747898f12)) (q (w 0x69441e89650f12 0x1be436586c909e2 0xdfc12882550dc2 0x2fc406282df07b6) (w 0x20143c740c597de 0x1b340628970834b 0x3165f886e10df2 0x3123c4c14102b9)))))) (q (q (q (q (q (w 0x2e5a062cbf10e76 0x1bfc35786b10c6e 0x1cec4bd86e1143a 0x3161238bf1018a) (w 0x1e3e49f835b1265 0x1e3c1ae835712a1 0x20f616b8bf28f1f 0x31607380c507f1)) (q (w 0x2022073c6130e51 0x210e1f884671552 0x254a554c6610cce 0x188a5f7c9210262) (w 0x2ffe3948bf18d76 0xcde1d0833707a9 0x300648e8131129d 0x300e4b183e51315))) (q (q (w 0x3016185830f02a9 0x301e01482a70425 0x2c216dc4bf05b5 0x13405740b1809a) (w 0x12fe3678ada815f 0x2ab2604c6e106a9 0x1b7c5424aad8d9e 0x1cce08887329817)) (q (w 0x28ca4e5c6b91395 0x1b5c2eb414d829a 0x28ce3688b088baf 0x2c5a584c6e11699) (w 0x1b745ca4b178dae 0x2e5636d8bbe969b 0x2d7a5dfc6d117fd 0x1b9455f43a98752)))) (q (q (q (w 0x18de3718636957f 0x20fa08dc2eb0235 0x1b3c55c483f8b82 0x2d7e1418b829573) (w 0x1a3a5c74b000d 0x1d2400347438e86 0x37e3b880de800f 0x9fa3a4c7bd04fd)) (q (w 0x1f0c13f47718f7e 0xa6e3e4829a84ff 0xb223dec7cd0591 0x1f3c16447bf8f96) (w 0x1f0e3e883088593 0xdca184c7d30611 0x1fac1b947c98fd2 0xdce3f683728f97))) (q (q (w 0x119a3e6c82908cd 0x20bc23347cf9056 0x1f4e41884668fa3 0x12aa233c83308cd) (w 0x213c2ac44ab906a 0x156642885588fd3 0x17f23f5c8730bf9 0x21c42fe47ed90ee)) (q (w 0x20ae43a85fc9053 0x1a9a2fec86f0bf9 0x22c4353482f915e 0x20c646487088d4f) (w 0x1c22419c8cd0e11 0x230c38448359196 0x1f2646e87c88e13 0x1fa2255c8dd0955))))) (q (q (q (q (w 0x234c3e547e991ba 0x156646985588f97 0x1ef2417c8d3105d 0x21ac06f47bd9152) (w 0x1e36402878c81bf 0xa6a3b7c8050edd 0x2014164429b900a 0xdce40283728593)) (q (w 0x1d22402c8c51021 0x23143e64749918a 0x17f646285fc8f9b 0x1e7a384c8c50e11) (w 0x231c3f8479f918e 0x1d0e46387428fe3 0x1f3a3b8c8c70ee1 0x231c41447cf918e))) (q (q (w 0x1d8e45987629023 0x1e823bac8b30ee9 0x22cc3d547a19166 0x202645988088f57) (w 0x1faa40ac8b31029 0x22743d147eb9166 0x202e44e880a8f47 0x1a40bc89d102d)) (q (w 0x227413f4007913a 0x1f4644e87d084ff 0x1e623bcc85d0ef1 0x2174406479990ba) (w 0x206642e8818901b 0x1f4a3a5c85d0e95 0x200c40047d390ba 0x1db6401876c9003)))) (q (q (q (w 0x1e1a3d3c8030f4d 0x200c3d847879006 0x1dee401877a8f63 0x1e6a3fcc8030ff1) (w 0x1b3c57f479b9006 0xea636a83a89007 0x2ae2414cabf0699 0xe8c5af484f8c9e)) (q (w 0x21463738b968747 0x188a42ec1ef16a1 0x1b04435c7210cbe 0x1b5c29085250ace) (w 0x21c60f7861090df 0x21ce0f78a37063d 0x21d618082ff0fbd 0x21de193832103da))) (q (q (w 0xcd458080230425 0x29044d68872913b 0x2eb45a7831e90e7 0x1c6c46d88d50eb6) (w 0x18f2454c1ef0cc2 0x1cb2457c2390dca 0x1af4458c679055a 0x1b4c2918521091a)) (q (w 0xc82294c59b0a52 0xd6417e86ed1456 0x41c08b800e9167 0x13e420b87449187) (w 0x1f4a462c5350a72 0x2592463c5c30b82 0xcd2464c98d07ca 0x1b54465c30b0406))))))) (q (q (q (q (q (q (w 0x298411b800e919b 0x22c6458872891a7 0x22c246ecb7b13a9 0x1a62515c51f091a) (w 0x135437588a5914a 0x2afe14f860c9573 0x22a418f869b0fb6 0x2d8257fc66103de)) (q (w 0xf6c1ea82ef05ea 0x2d861e183d896bf 0x2e0e5af8bf305de 0x2bfa5cbc3dd0a4d) (w 0xd4a454c8a90d3e 0x2bfe373815317c6 0x2eb616682d7018d 0xc345ffc02d0661))) (q (q (w 0xb341438b85970a 0xcdc1ed83d50752 0xcbc60381ae981b 0x183434d8718981f) (w 0x2a72608c9ad1366 0x1132609c4f509e6 0x79c3074c1589a2 0x143407686a1065e)) (q (w 0xaa433c4c178a2a 0x27bc4d68c169833 0xcc42488c18982f 0x1acc35c872b0e5a) (w 0x306e2da854a9833 0x29044f78a650641 0x1cb41518a3894cb 0x1b7c5b44a398e5e)))) (q (q (q (w 0x87c11287de983b 0xe8436a8c0c983f 0xb41548212981b 0x1cb435f83310666) (w 0x2e141994c218e5e 0xbbc1434b85861a 0x133c2334c2385ea 0x36c0b64c258992)) (q (w 0x309e35e854681b7 0x17a2614c223133d 0x14045594c2b8b72 0x19ba559c70b0ba6) (w 0xd0a616c7d3112a 0xf141a84c2f860a 0x30c6373830b02a2 0x1432619c7411179))) (q (q (w 0x8bc12b4c358ad2 0xee413e83bc986f 0x25541e289228773 0x30ae2b48c2a877b) (w 0x124639584910cf1 0x97a61cc60313c5 0x88c3194c3b80b2 0x30fe2148458987b)) (q (w 0x148a620c5a51405 0x2240674c438242 0x311e1108344988b 0x182a624c4cf0bdd) (w 0x1fbc1c74c4b8cc2 0xf6a626c3670e92 0x15dc6084c4f8e7a 0x9fc3ff4c518cc2))))) (q (q (q (q (w 0x31561b08c538776 0x31363908c4d0e31 0x315e247802b0811 0x1c7262cc5d50a85) (w 0x31761c28c5b8e0a 0x14324e6c6db1399 0xf041eb4c5f9192 0x318e00d861098c3)) (q (w 0x3196371842b0a81 0x6c1f7874f101d 0xadc15a834698cf 0x31ae15b834098d3) (w 0x2af2636c28d0e41 0x1c62637c66b07d6 0xfc3194c7195e2 0xaec15a899e98e7))) (q (q (w 0x183414f88bc98eb 0x243263bc5fb0de2 0x28ea63cc3a1073e 0x31ca63dc6d50742) (w 0x11cc1f74c73807a 0x3186630892298fb 0x182a63fc36d0775 0x5c40e54c818bf6)) (q (w 0x318e0f88c629907 0x321636a83a115b5 0x321e23c847f0c21 0x18e2644c50b18cd) (w 0x197c3944c8b8856 0x323e3368610991b 0x112a578caf10e35 0x17ec4f14c91898a)))) (q (q (q (w 0x320e15c8c829927 0x31b264ac01904b5 0x13ec4fe4c6d851e 0xd563738354992f) (w 0x32662268ac9117d 0x269a64dcba91179 0x1c7264ec47308ee 0x2c045ee4c9f8e06)) (q (w 0x273436d830f021a 0x10b40a9854697bb 0x13cc2864ca18dce 0x183c57e825a9947) (w 0x3192652c5fb0446 0x10ac22e4c6589f6 0x14942458408994f 0x2c0868ca98a46))) (q (q (w 0x22363f3888c821b 0x1eca61ac4f31869 0x1a1434947478e8e 0x32b633086989957) (w 0xb745ac82d915e5 0x15dc4a942dd915a 0x305c1bf8af4995f 0x15dc3308abc9963)) (q (w 0x32ce1cf832e957b 0x32d648b82dd11d1 0x1c6265bc42508dd 0x102c22d4cb98e06) (w 0xb541204cbb947a 0x13b265ec63d0c72 0x115a65fc45d147a 0x115a660c45d004a)))))) (q (q (q (q (q (w 0xdfc3904cc38816 0x17a44f8850e998b 0x2ffe5ff8332998f 0x1162664c2a90e61) (w 0xdfc3e24ccb808a 0x3336281800e8f8b 0x26a2667c4b10d11 0x12842f649a98aee)) (q (w 0x182a668c4c5088a 0xd12669c3e10cd6 0x16fc2f64cd58452 0x3366118834e99af) (w 0x289a66dc65f0e41 0x295c3754a278d3a 0x17a466fc86519bb 0x1bf637e863a99c3))) (q (q (w 0x1792671c0e50301 0x11ac2d64ce589a2 0x27e445f45ad8b66 0x339e08c83328b67) (w 0x4d2674c3a10665 0x25a675c0070efe 0x7e06580cd003e 0x11ba676c4db0be9)) (q (w 0x1cd44ff4cef8b1e 0x124c0d1809693ff 0x32406682a1004e 0x3263668524804f) (w 0x3a0d1c54908dd 0x58408282a180e2 0x4540b14cf182ba 0x33c66788cf380f2)))) (q (q (q (w 0x1ce419bc6d5066d 0x33de37089fe99eb 0x20267cc59b0a41 0x5740b08123001a) (w 0x184c4584cfb8a76 0x33f644e81628c27 0x1c7a5ccc6e51731 0x294c46b85130d3a)) (q (w 0x33fe3058881053e 0x1122680c14902b9 0x12421b4d0387ca 0x15142a385cd1a0b) (w 0x2d2e0238b4a9a0f 0x2a1254dc4151535 0x277c29a4d098dc2 0x1cdc37c4d0b8bd2))) (q (q (w 0x343e66f85ec9a1b 0x17b2688c57f19c1 0x13446874d138b66 0x345e03a81629a2b) (w 0x2940e74d19821e 0x34363648d0c9a37 0x151a68ec40f1059 0x1a6268fc14914c2)) (q (w 0x193443d4d2189ae 0x349620a88d09a47 0x151c2a284b5086d 0x582693c6df0a06) (w 0x34ae0348d29827e 0x34b633f84110c5d 0x2c32697c105001d 0x51c0b04d3199be))))) (q (q (q (q (w 0x268a69ac0691a67 0x4c44d14d378b7a 0x336e1bf8cda9a73 0x3a69dc10502b9) (w 0x1240b04d3d8a76 0x46435c8ce89a7f 0x350666f85ee99d3 0x57a58ac0311629)) (q (w 0x51c0af4d438092 0x57402281629a8b 0x58a6a4c00f1a8f 0x50c0ae4d4b804a) (w 0x1cfc40383f09a9b 0x354658082129a9f 0x135c2f74d53866a 0x19cc3984d5583be))) (q (q (w 0x356666f85e49aaf 0x26626adc6db0665 0x1b7437b4b939726 0x357e0768b1a9abb) (w 0x358631c87550c75 0x2ea438e869b0c65 0x2664424884b1366 0x358e20a857709e2)) (q (w 0x3596087807502b1 0x1d6632085ff0eb1 0x13ec2a34d678cbe 0x1b845f58c089ad3) (w 0x308c5684beb8616 0x17fc6b04395872a 0x312a6b0c6dd0c82 0xe544564c4b8bf6)))) (q (q (q (w 0x35ae1f28a48872b 0x147a6b6cc2307a1 0x28e41ed4d6f87f6 0x35ce52385109ae3) (w 0x35a26bac9af0a6d 0x17ec3064d7782a6 0x35ee27b8d0a9af3 0x154e2a685530a1d)) (q (w 0x1bba53eca7d0ddd 0xde451f4a5994b2 0x22d26bec3db07aa 0xbc2914d7f9362) (w 0x360e3668d818a3e 0x2c626c2c0771519 0x2c661978333061e 0x2b4a6c3ca430641))) (q (q (w 0x76c6854ad383ba 0x362e0988d898b7a 0x36362a286a90a45 0xc826c7c205065d) (w 0x22dc3774d9181f2 0x36561ac86ee9b27 0xdde1bb839f02fd 0x83a6cbc6e30a8d)) (q (w 0xfec4374d998552 0x3676092815c9b37 0x1fc0af4d9f8a6e 0x27f637189fc9b43) (w 0x149a6becd7d065d 0xfec2924da38c32 0x1b4c2d487309b4b 0x330e6608cc29b4f))))))))) (q (q (q (q (q (q (q (q (w 0x220a5f6c6d317d9 0x137c2fa4da9968e 0x36b63ad88829b57 0x36be2a284b50a8d) (w 0x28726d8c6df0a89 0x36d639b8db38d92 0x14926dbc07b02b1 0x58a6dcc5230916)) (q (w 0x1b3c1994dbb80ee 0x36fe2cc85209b7b 0x37062a080530a89 0x37026e1c48d0cf1) (w 0x151a6e2c6df09f6 0x1bc0b14dc780a2 0x372e03781609b93 0x21ba694c0711a51))) (q (q (w 0xc7c19081e701da 0x3736037827490df 0x31026d2c6d71b49 0x35fc3774c418da6) (w 0x44c5984dcf8686 0x374627d8b318da6 0xf426e9c07102c1 0xe2c1904dd58782)) (q (w 0x376603781589baf 0x116a6edc119066d 0x1ce42f9442f885e 0x1bb464d862e9bbb) (w 0x377e5e8872e9937 0xc826f0c2fd105d 0xd646eb4de385fa 0x13842f84dd785fa)))) (q (q (q (w 0x37961fd85208be3 0x140c0754de78232 0x37a609e8105061e 0x148a6f5c35b0de1) (w 0xb441ec4ded89fe 0x1441394def84e2 0x13fc6d24df182c2 0x28a639c8a289be7)) (q (w 0x11726fac05902c1 0x1af43944df780fe 0x1b4c24184870a3e 0x37ee03c84589bf3) (w 0x24c46fec6531115 0x1b3c37c4dff818a 0x380e32486fa9c03 0x572702c50313f9))) (q (q (w 0x12bc22c4e078222 0x38260a3854300e2 0x6aa705ca690a19 0x15dc7054e0d8222) (w 0xcd436289d49c17 0x383e092834493ab 0x582708c1191461 0x14042a24e138292)) (q (w 0x18846cc861a9c2b 0x37ca6ccc6af0d82 0x5146e94df3820e 0x38660768d9c9c2f) (w 0x323630585671919 0x58270dc319105d 0x1b4c28f4e1d80fe 0x1b6c19a4e1f8b36))))) (q (q (q (q (w 0xbc0af4e218232 0x12468f4e23804a 0x1762712c6e7008e 0x38940b04e2788d6) (w 0x38ae323888a9c53 0x38b6012802f02c5 0x2da2717c6e71259 0x1b846914e318dc2)) (q (w 0x81408283349c67 0x1eac1174e358db2 0x38e6153820e9c6f 0x333271dc9bb0689) (w 0x1b8c2a185450866 0x8141868330999b 0x281e1768a069c7b 0x2cba71fc6e5069d))) (q (q (w 0x14742054b2f8dba 0x92c2244e41805e 0x119a721cbdb082a 0x325a722c47f0a9a) (w 0xc41074c978dc6 0x18cc160822a9c8f 0x17fc4574e498c5e 0x3cc07d874e9c97)) (q (w 0x2bd62bb8af49c9b 0x11ba727c37902fd 0xa1a728c4db09c2 0x504056437586ea) (w 0x12e057834d0096 0x2b6016802104dd 0x56a057c8750641 0x393c0e84875827e)))) (q (q (q (w 0x1aa408385249c9f 0x1cdc19b4e538d6e 0x395e1c4871c9cab 0x396626981dd0bd9) (w 0xbf4180801d19d5 0x396e2858321064e 0x280a725c6451c95 0x311c0fc4a038b32)) (q (w 0x1f043a587a10266 0xa543904e5d94ce 0x26cc5208389063e 0xd1402085369cbf) (w 0x230445a87e7135e 0x126c2104e618266 0x211e27888469cc7 0x3362732c1150695))) (q (q (w 0x19843064e678786 0x18de31b88509cd3 0x1bb2735c3e50c1d 0x2332736c741117a) (w 0x304445b48cd822a 0x8f41e1834e9cdf 0x1b1419a423d8dca 0x167c33c872a9ce3)) (q (w 0x39d627d8da49ce7 0x322a73bc7831849 0x1b3c50e4c8b8bfe 0x39ee24684069cf3) (w 0x2eda4e0c5771381 0x33925dbc3e51962 0x39bc3764cb18aee 0x4644ee4ce58cc2)))))) (q (q (q (q (q (w 0x2f7627f8bdc9cdf 0x39f636c83931c79 0x179273fc07f04ed 0x12dc21a4e81887a) (w 0x29561bf8a54896f 0x125624a82af0cf1 0x3122741c1e10bd9 0x3b45a14c498aea)) (q (w 0x3a1625785f69687 0x377a702c13d1c09 0x1b5c62b4ddf8b3e 0x315e29181af0a42) (w 0x1132743c37f07b5 0x122c7204e8980b2 0x28c63668a309c83 0x38426d8c4fb1b61))) (q (q (w 0x1b5c6b74e118db6 0x37e62428df89adf 0x35da745c6cf17fd 0x1b545144d778dce) (w 0x310e36d8c429453 0x2cba706c39f1c19 0x1b6471e4b2f8c8e 0x43636d810c9c7b)) (q (w 0x347a637c58118dd 0x346934d1f8dce 0x30663548c189a4f 0x37ba610c6d51841) (w 0x1ce45c14def85da 0x38d61878e349707 0x3272086c4ff0219 0xbc65d4c9d8b02)))) (q (q (q (w 0x3845ba4e8d88b6 0x3a3e0f78a3496eb 0x2ddc37388d30a8d 0x15a42ba846691a7) (w 0xeb62fd83ac9d23 0x6ba70dce1b0a21 0x31cc3ef4495892a 0xc7c15b836101a6)) (q (w 0x2adc1a282570646 0xbf43f387bb0eb6 0xa3418f4e938446 0x1eec3ad8e9304ae) (w 0x95a749c22305fa 0x88c63a82c50e8e 0x34c3a547479852 0x183c1a2801b18e6))) (q (q (w 0x29044d689b10646 0x17ec17e87b50f66 0xc8a74ac22303de 0xbf43ad8e930026) (w 0x220c346860c9d27 0x96c12b868d9d26 0x17ec1118a671d2a 0x30a40f782fd0e8e)) (q (w 0x95c3468c288e8f 0x1a362fd822304b6 0x1ae448787331285 0x3a560fb83229853) (w 0xc9a74bc6e10ded 0x159c1bf850f1486 0x183a521c7290e56 0x2974411829f1c86))))) (q (q (q (q (w 0x13c456a883b1082 0x26bc71d4e438bf6 0x36b43074e3b9362 0x28045b14e998646) (w 0x3a6e34f86a50e3a 0x3a761b083630681 0xaec15b8ae70c61 0xc430b840895cf)) (q (w 0x1bc0074e9f9b72 0x3a8e20a862e9d43 0x13bc5cb4ea58bf6 0x22d44d78533088a) (w 0x2e92753c8bf1592 0xdc1154ba58d42 0x3aae42c85c49d53 0x105429b4ead8f9e))) (q (q (w 0x119c2b7850c9d5f 0x3ace3a78d4f1d63 0x3ad609583050689 0x27bc2c08ad90a19) (w 0xb043424ad99366 0x1cfc3b980fc9d6f 0x2b1424e844a9d73 0xa2c0fd4ebb881e)) (q (w 0x345e08a8d169d7b 0x268a69dc13d1a75 0x35447104a7d94fa 0x36ea6a8c1190db6) (w 0x77c6a04ebf8232 0x3b0e2bf84d31d83 0x3b1649185bd12f5 0x338264ccc990dd5)))) (q (q (q (w 0x8cc1374ce19d8a 0x198455585b09d8f 0x432555c9ad1366 0x27742044ec99c6a) (w 0xccc3628db90a4a 0x3b2e08c86db1b1e 0x464766c26d02c5 0x3afc6e6800e9d9f)) (q (w 0x3b4613481629b9b 0x9d46e6807f0219 0x373608c8ed1040a 0x3b3c6e6826302c5) (w 0x3b1c14342638232 0xc3c007806f140e 0xe741c98263066a 0x3afc08c86db1d96))) (q (q (w 0x23840ef88f684c7 0x76c0ee88de91c3 0x3a142f948e191c2 0x17944ef89a29b9b) (w 0x4cc75c49a38aee 0xb0434b49df8256 0x26b442e4e85856a 0x1a5c1478c2c9d7f)) (q (w 0x27843774ec78d22 0xb5c155837493c3 0x74c0e881a90356 0xd0401e813685af) (w 0x1242a143758686 0x199450d4ecb808a 0x3b3e307860d08f6 0x2dce371842b16e5))))))) (q (q (q (q (q (q (w 0x143a768c81b0841 0x137c2374a5994b2 0x19cc3944ed389ca 0x11d42f44ed59162) (w 0x131450d4ed78bda 0x3b6e3278a129db3 0x261e324864f130d 0x3b763a587af0459)) (q (w 0x176276fc7d110a9 0x190c6454ee18ab6 0x1d2c3d7822a9917 0x72a115c0d318e6) (w 0x7bc4944ee3813a 0x194c73f4ee592ea 0x3b9e72684669cff 0x1e92774c73f0ebd))) (q (q (w 0x320a775c1f90e96 0x1d2c3a28a670f0a 0x3bb674b89549907 0x278a777c4d10d2d) (w 0x372c0074ef19062 0x35ae2fd8d6a9de7 0x111277ac6dd1325 0x1bc277bc4c5081e)) (q (w 0x13444214ef986ba 0xd1435186309df7 0x151277ec7e714ba 0x3bfe28186e70296) (w 0x6ba780c1ef0645 0x182a157c2af055a 0x158c0bf4b8f971e 0x52471740e981d2)))) (q (q (q (w 0xc8400c8eea8ac7 0xc844a14e2f863e 0x1842781c71d0d3e 0x27bc4d68511063a) (w 0x3c161f286eb116e 0x105420b8e4d0fd9 0x3c260698eb89e0f 0x3c2e2dd85b71059)) (q (w 0x29042c280f91645 0xf7c54e4b239366 0x3c3e71684069e1b 0x3c461fe81170a41) (w 0x1d72789c1ef1351 0x230445b875b13de 0x2d5278ac6f10ebb 0x97a70ccbb11c32))) (q (q (w 0x191430e4f1783de 0x2c643628b949e33 0x1b6c08c8d470666 0x3c7602981609e37) (w 0x3c7e41688150841 0x37ac1ad8b471181 0x3c860a48352968f 0x30ce3788c3304b9)) (q (w 0x373e1ac82fd1b9d 0x3c8e0b080e102c5 0xe2c2c2866119fd 0x3c961118ab699ff) (w 0x97a5c0c1e71701 0x1b7c6914f279cda 0x3cae3348a1a9e53 0x58a796c64d0dfd))))) (q (q (q (q (w 0x972797ce4108aa 0xd32798c35b0446 0x36a43064f338292 0x3cd64e68d509b53) (w 0x111279bc11702c5 0x2a2c18f4f39882a 0x7bc17e8a8b84be 0x3cf63a78ed09e77)) (q (w 0x391e30e8e470c35 0x14d279fc10f02b1 0x13c0eb4f418256 0x1340eb4f4380a6) (w 0x3144984f4580a2 0x3d26083815c9e8f 0x2daa544c6471511 0x41c0af4b6b8dba))) (q (q (w 0xc2c6a84f4b827a 0x3d3627d8e1e9aa3 0xd327a7c14102c1 0x14c21c4f518282) (w 0xa4414c860c9ea7 0x3d5e0a181589eab 0xeb21a7c6b1069d 0x7b412f4f5987ca)) (q (w 0x2e4e20a8b929eb7 0x293a774cee900c9 0x1f02527c41f0266 0x1ae41984f5d8f42) (w 0x9941214f5f8d52 0x1546e34265808e 0x26bc52e8b929b8f 0x3d863e388a09727)))) (q (q (q (w 0x286a7b1c055086d 0x297c3a34f658d02 0xe241c181ef1af2 0x3aba3a3c6611152) (w 0x2af44314a5f935e 0x3da614f860a9ecf 0x3d9e1f28f670bc9 0x2be63058af90889)) (q (w 0x97a7b5c11302b9 0x14ec6664f6d83ce 0x1a40b04f6f8286 0x3dce0f7831e9ee3) (w 0x39a27bac04f086d 0xc7a734c5fb03de 0x15bc6514f7785fe 0xfb43074f7987ca))) (q (q (w 0x107c5ec4f7b83e2 0x11e42f74bd9844a 0x1cc27bec4cb089a 0x8843a24f7f874e) (w 0x153438c4f818f82 0xe0c38d4f838e06 0xa3c3484f858e0a 0x11fc3484f878d2e)) (q (w 0x5b60b687c89f13 0x5ba3e4c2ff0f95 0x1dc43d4416f86d6 0x3e2e23a86908f97) (w 0x22dc4d986670e32 0x8b27c6c8bd114e 0x3e3450d47cb8f96 0x2b662788ad89f1b)))))) (q (q (q (q (q (w 0x21d27c7c0250a41 0xf944394f9180d2 0x3e5603b8f3e9f27 0x1d127cbc2c50d2d) (w 0x8a45274f998266 0x2adc124831e9f37 0xdd4003877e9f3b 0x3e8614c86989f3f)) (q (w 0x7bc2fd8e9304b5 0x27b61f289ec9d27 0x1d127d1c0490a95 0x128c34b4fa581f6) (w 0xe4020825c9f4f 0x127434b4fa98842 0xfc7844fab894e 0x13c453e85331f5b))) (q (q (w 0x3ebe37888b5135e 0x206c7d48e631f4d 0x29f4299803f0e9e 0x26bc46087bb09e2) (w 0x1bc445e88a7116a 0x3ec625085369f4f 0x14327d9c1330e9d 0x199c34c4fb59a9e)) (q (w 0x15346514c9d993a 0x328e407846707e2 0x3ac21b7c36f0fd1 0x278a758c80f07e2) (w 0x21542c44fb78a9e 0x11942c44fb98fa2 0x15bc38189e09f77 0x119c7bc84209f7b)))) (q (q (q (w 0xfac2864fbf9036 0x88c75a8a9c9f83 0x1a7c1b783089f87 0x264c5dc895486df) (w 0xda41844bb9877a 0x97c15a822e86d3 0x12843e64fc584b6 0x14dc0928bb89f8f)) (q (w 0x26bc7e4c4a10b86 0x96a7e5c4f1116a 0x1ce46104fcd8082 0x9ec1844c218742) (w 0x1c1438d4fcf83f6 0x97413c822e9fa3 0x3f4e7e28ebd03f6 0x278a7eac7b11f89))) (q (q (w 0x20d44f14fd786c6 0x1ea43d28fd2906b 0x96a7ecc7430e96 0x1e941118f311d7a) (w 0x9727edc74b1e7a 0x31327eec25b1d7a 0x313634c82e318da 0x3f7e00b843f1a9d)) (q (w 0x9fe1c8827f0fe9 0x3f127f0c74b0611 0x1dc425387a90c5e 0x96c12f82b51436) (w 0x3f96703890e9fc7 0x26146108cf11805 0x250c3008a7d024a 0x4441cf8c0e9807))))) (q (q (q (q (w 0x2412678c90f181f 0x33c44a14fe7981e 0x159c6018b5b1fd3 0x27bc28886010a1e) (w 0x300e27886f1116e 0x20b43ce87ab1fa5 0x4445254feb8f9a 0x278c19e8fdc9497)) (q (w 0x1e743d88fd29fdb 0x3f727f7c5fd0fda 0x153c4f1862b1bea 0x1e9c278841b1086) (w 0x3fc623c83f1101e 0x3fbc4f1854f1fd5 0x3fb27f5cfd901ba 0x3fb63f687a50a9e))) (q (q (w 0x96c3158fd50fd9 0x278c40c882a9fab 0x2066232854f0842 0x88c6a7801d04b5) (w 0x2a727f9cfdf082a 0x13627fac3e7081e 0x1d2c7f644d985d6 0x13c41f38ff50e9e)) (q (w 0xfc0958ff31fbe 0x1acc5144fed88f2 0xc2c1a98985132e 0x2ee2514c94312aa) (w 0x4a41f88943082a 0x1e743d2873f101a 0x97412d801d1d7a 0x2ee27fbc03f024a)))) (q (q (q (w 0x37409489431fe2 0x3fdc00b843f1fbe 0x159c0928a290432 0xf6a5dcc03f08f2) (w 0x265c7f8c3a10e72 0x97c16f8943130a 0x3fb47ef8d4f003a 0x23043dd8bb90256)) (q (w 0x26bc299803f08f2 0x29f427886f1116a 0x1b6451d89549773 0x243c4c68111073e) (w 0x3f944a14ff79286 0x2ee45ad8a7d024a 0x22dc4f7850f0a22 0x2ee660184f10de2))) (q (q (w 0x300e20d821f1435 0x255271bce370f81 0x278a525c90f1496 0xc09a4ff986ce) (w 0x1e0e74888430f06 0x103c21f8fed1fd5 0x26bc278899907ce 0x1e0a7f5c03f08f2)) (q (w 0x1a423c1c56908f2 0x3fa27f6c49b0946 0x3fee2bc85670c02 0x243c4aa830b0e65) (w 0x19bc44987969ffb 0xba43cbc69103c2 0x128c12f85ed05d6 0x353c78f801d0936)))))))) (q (q (q (q (q (q (q (w 0x34e40958ff31fbe 0x1eec67886d91ffa 0x229c45f89f91182 0xfc23c8567117a) (w 0x1bc445a89af0a66 0x15dc2b48a7d09e2 0x3fec7f589430af2 0x14cc46087bb14fa)) (q (w 0x13c437888b5135e 0x27bc28785111772 0x224e27886f1116e 0x159c5dcc5791fd1) (w 0x3fa60a2800e9a73 0x159c67886d91ff9 0x3141ad89850af2 0xefc42648939126))) (q (q (w 0x250a678c351109b 0x2a72449cbb11126 0x160e07b85710b06 0x97a64ac0131929) (w 0x28ea7f5c0130032 0x24344a98c0f0db2 0x197c7f64c7998f2 0x3b46ce8a7c9ff7)) (q (w 0xf7c2334ffd9126 0x400617087c09fff 0xc9a801cb1b04bd 0x97a802c1e9051a) (w 0xa641c85007851e 0x40264d6861110e6 0x3f62805c68f04bd 0x3f12806c01b07ca)))) (q (q (q (w 0x3ba2807c43f082a 0x404e12f90118186 0x97280ac28d052e 0xd3416f82191bea) (w 0x254c49083c507a2 0x3dc0ed8cea9beb 0x3f12586c0d3161a 0x96c3e08c030f56)) (q (w 0x266c4cc8842a02f 0x406e1468256a033 0x1a5263ccc791281 0x1a56171825d0582) (w 0x278c33782ff0f82 0x10f4415854f0ade 0x353c44b84151fea 0x1d3c3a2874b1fbe))) (q (q (w 0x13c40f681ef03d2 0x300c7d3501d88f2 0xe44171857104ae 0x21747aa87170f82) (w 0x1fcc3d4900f1a9e 0x26b43dd87450e86 0x27bc287851108f2 0x26bc299803f116e)) (q (w 0xc9c53e84f1116a 0x1d6c19182ff0d46 0x3e9e1ae86f11182 0x1fbc2b8856f0721) (w 0x401415a8749202e 0x3e9c00b825b04be 0x4074191832705fe 0x229c460875b0f76))))) (q (q (q (q (w 0x143c2888479117a 0x14cc01f88b713de 0x13c437888b5135e 0xfc27d3c35d14fa) (w 0x21543e6880b081e 0x215623c858910a6 0x17f4405841507e1 0x278c1c887ef0fea)) (q (w 0x11e4278854f0ade 0x202e3e9882a8feb 0x17f280ec40f082a 0xfc442188070836) (w 0x215438a89e3203a 0x1a14348501f88f2 0x1fac448889b0cde 0x2fa2448c415087a))) (q (q (w 0x19cc4c289230e72 0x37d44c686d10c46 0x2254337869305be 0x20641f88629101a) (w 0x278c13e85f91122 0x11942a7856f0fea 0x11e41ee84f1203e 0x1f4c41a47f586fe)) (q (w 0x278a40cc40f203a 0x203420d87091056 0x20641f88843100e 0x1fd45fa85710702) (w 0xc840f381ef03d2 0xc18081290646 0x1d6c3dd81251f4e 0x11e445e88a71182)))) (q (q (q (w 0x22dc4f7850f0a22 0x22d44d78533007e 0xd7453e84f10de2 0xe9c47e45719126) (w 0xba417187c08e13 0x20d623f866e8feb 0x22462c0856f1059 0x3b8a173c2e72001)) (q (w 0x3ba412d489583ca 0x1d143e082e7056a 0x3dde1c18f769beb 0x9f41b38c93045d) (w 0x3e9e7748fc49927 0x6242c184a50395 0x10fc8064189831e 0xe1438f5001882a))) (q (q (w 0x864514500d8e0a 0x3eee2308fbaa043 0x11d422680611129 0xdc42c4827d06da) (w 0x408e42b854f1066 0x409615e82bf0395 0x95c15c82b70395 0x409e0d287bb204a)) (q (w 0x69481383b71dc5 0x3b8c2a881709dc7 0xc647e2806103ca 0x224481189e305fe) (w 0x1eec20784151e0e 0x13c44d78533034a 0x1e143b587fd1c9a 0x1d0c3d487450f2a)))))) (q (q (q (q (q (w 0x408e28580f901f6 0xae415b81e50395 0x136434842b985ce 0x18a4815c6932053) (w 0x1624337854f13c6 0x40b601f8fbb1e7a 0x26416481b90185 0x1dbc3dd825d1dd2)) (q (w 0x278c31482b90133 0x20cc60f87c102e2 0x1d143ca8785034a 0x404412e502f807e) (w 0x7940db80c0a023 0xdb41758894a063 0x40ce13e89e306e2 0x40cc81ac6290d21))) (q (q (w 0x11d4817d02f0d32 0x40b4231848108fe 0x20e40d281e90632 0x1d143ca876b112e) (w 0xfc42b8fbb1e7a 0x37d412b502d81a6 0x2f434b5033983e 0x72c05b8696817b)) (q (w 0x95c774862d017a 0x79477140b784be 0xedc05b80bd85ce 0x1eec17f903304f2) (w 0x1e543b587fd034a 0x72a05bcf3d0e8a 0x2ec05a82e706c2 0x3f543158ee904ae)))) (q (q (q (w 0x154405b831f13c6 0x6943dd85890a9e 0x3eec79e87450eb6 0x40cc05e829a816f) (w 0x1eec17f831702e2 0x1e543c2876b0ffa 0x18ac12b40bd8e8a 0xe44419828d13c6)) (q (w 0x2ec05a81ca8537 0x18ac77482571dc7 0xd841b289e31faa 0xc7c14d903786ce) (w 0x118c240847f017a 0x3eec79e902d016e 0x33ac3ad81a50f76 0x34c3a287f310ae))) (q (q (w 0x40c481240b7807e 0x69404c824b0903 0x2663a287950ede 0xb9c15b81e51905) (w 0x1c140b887c10132 0x7a418c808713c6 0x1e543c28767034a 0x3f1204cc0d30e8a)) (q (w 0x1eec3a187a9164e 0x26bc299803f1182 0x2d5427886eb116a 0x128c20d882b0132) (w 0x16042b788910936 0x23040769023016e 0x22f445388bf1592 0x1d146758e4d06ba))))) (q (q (q (q (w 0xfc06980fb0e96 0x1bac45a89af0a66 0x26607c8b5509e2 0x1f0415c848104b9) (w 0x21c4f185570e0e 0x403c7fa81e90632 0x10fc21e8f0707be 0x1d9c67580f909e2)) (q (w 0x1d0c3d487450f2a 0x2de069803f01f6 0xc6418e8721205d 0x1e543b581a503d2) (w 0x34c01f8f3d0e8a 0x40cc1c4829a8573 0x40dc14dc7450fe6 0x3cf415c80bd063e))) (q (q (w 0x118c239847b08fa 0x143405b8d4f08c2 0x1d6c0d287bb0132 0x26cc4f788c10ede) (w 0xd7445e88a7116e 0xfc07d8ceb1c9a 0x22d44d7853301a6 0x3e45aa84f10dd6)) (q (w 0x9f41b088948133 0x162480480610aa2 0x3e4c4488fc5190e 0x103c20a83e515aa) (w 0x1dac4d689ef09e2 0x2de0f787f30f2a 0x21cc79e87171f75 0x26b42858871075a)))) (q (q (q (w 0x393442b80fb01f2 0x7bc58d8fc4817b 0x1d0c3d480ed024a 0x26446087bb01f6) (w 0x26bc299803f06ba 0x15c45aa80d3116a 0x400a15cc4f10dd6 0x7bc63b9033051e)) (q (w 0x1ea405b80ed024a 0x1d1472688570e86 0x69407c80fb19d6 0xd7404c88c10f76) (w 0x22d44d78533007e 0x22dc2b88b5501a6 0xa3e15c84f10dd6 0x288412d8ee31dd1))) (q (q (w 0xc7c649836106ca 0x7bc05b828f05fe 0x1d0c42b87a90132 0x3ec7268ceb0e8a) (w 0x34c45b835d01f2 0x1d6c0d287bb0ae2 0x26bc299803f1182 0x2d5427886eb116a)) (q (w 0x40042c1850c8133 0x1a4205bc4f1081e 0xbac774428f8c0a 0x20ac14782b99f8a) (w 0xadc1db836d13c6 0xda451482192022 0x126c25184a50836 0x6540c785830312))))))) (q (q (q (q (q (q (w 0x69409285670b0a 0x33ac45e88a70ede 0x1ea43a287fd0e96 0xfc7d780b70e86) (w 0x13c445a89af0a66 0x23043dd88b713de 0x6265aa80d30dd6 0x76406181bf0335)) (q (w 0x278c315825d1dd2 0xc243908f3d1066 0xa4c230846308e6 0x353c13d8291052a) (w 0x1e943a78ceb03f6 0x72a0cac03f0e96 0x3ba416282c703b2 0x3cf460f825d133e))) (q (q (w 0x1d143e0846502d2 0x6fe24d869882d3 0x5a4149c70713c5 0x18240df846706de) (w 0x6540f5860707d6 0x1d2c3a78ceb14ba 0x49480184f1007e 0xdbc14987c082d3)) (q (w 0x297479e846718ea 0x6563a587450e9e 0x181c1f586091fda 0x1e94278828b1d7a) (w 0x3f544f141bf8e96 0xb9c6368ee91066 0x1d143a783091bea 0x18b434842938e96)))) (q (q (q (w 0x1d2c3d28ee91fba 0x278c05a8fd4858f 0xd841b183670396 0x59c16381d90336) (w 0x11ec23e8f3d0526 0x353c230846308e6 0x59e3a287f4816b 0xa4e3a187a90571)) (q (w 0xa4c20d85fb0329 0x2d41f5816704f6 0x6242868169037e 0x3b47d78ceb016e) (w 0x1e340d287bb01a6 0x26cc4f788c10ede 0xfc45e88a7116e 0x1bac45a89af0a66))) (q (q (w 0x8ba05acb5509e2 0x103c20a84670f62 0x3fdc3308c62816f 0x143410c85671452) (w 0x4c00d801904b6 0x4942b880b501ee 0x26b44f788c10f76 0x2d5427886eb116e)) (q (w 0x3144c240998132 0x3eda04cc099016b 0x7bc23c8ff51056 0xbf44fa850f0a22) (w 0x11320b3c41509e2 0x62655b81698496 0x353a0cac21b0f81 0x6fe287851108f2))))) (q (q (q (q (w 0xa4e2308fbb1f69 0x153c15cc3671065 0xc261d3890e858f 0xd9674e87f504ad) (w 0x27d21b4c21b04ad 0x6fa1b7c0fb03da 0x1d2c2788e8f02ce 0xdb40c443b786de)) (q (w 0x153c2c4883308ea 0x62607c88570a16 0x86c55b82b704b9 0xf7c23387071cba) (w 0x7a40c4850d087e 0x62620782fd09e2 0x1434146843f04bd 0xc7c1b382c70722))) (q (q (w 0x3e417e84f10312 0x1c0c7ff850c8313 0x3c1c4f181891122 0x103c3f984f105fa) (w 0x12065d7825e8313 0x1204127868f0899 0x402413e8e9d0d0a 0x2b547c988711122)) (q (w 0x10540c481ef07ca 0x26b43dd87e7081e 0x22f445388bf1592 0x1fcc3a788a109e2) (w 0xedc07c836f0e8a 0x23043ad88b713de 0x1bc445a812b0266 0x215c149448186b6)))) (q (q (q (w 0xb1434942938e9e 0x278c31486928aa3 0x3cf42a88e5d06da 0x18a47c590288aa3) (w 0x2b9c72e836d13c6 0x20e452e88350aa2 0x3cf4111874f112e 0xb0e161809e8aa3)) (q (w 0x39741b6903513c5 0x11ec23e901115ce 0x15442868d4f08e6 0xbf452e81e903c6) (w 0x3c9416182230f2a 0x13c407c82931e7a 0x37d22a8c7450ed6 0xc7c2abc28d1d3a))) (q (q (w 0x3cf4111855104ae 0x3e427882fd0526 0x278c30186908aa3 0x15c680a839106ce) (w 0x398c0f184a3094a 0x1a3418f850d1e7a 0x27bc2a881ef017a 0x206c27882fd14ba)) (q (w 0x1d143f987950e9e 0x654808455181f2 0x12944f180870e0a 0x3cf4731882b08c2) (w 0x1d9c3a7881b0e96 0x11ec39041958e8a 0x2244759850d0b07 0xadc3e046058e8a)))))) (q (q (q (q (q (w 0x9243828ab70c53 0x106c415819513c6 0xbf40f4831d0c0a 0x3e43a5874509e2) (w 0x37d481981948c57 0x18ac18f83830712 0x1e5427882fd03c6 0x404a0cac0f90e8a)) (q (w 0xe0c0f184a51bea 0x397c79e8e63010e 0x2f43468c6f063e 0x12042a8819503de) (w 0x1d9c3ca83b701f2 0xdbc3a787451036 0x4cc098812b05fa 0x1dbc3ad87bb0fce))) (q (q (w 0x22dc4d989ef1182 0x22f445388b514ba 0x1f0205ec35b0de2 0xc0c19d833d0592) (w 0xcee1b689e2832b 0x26bc29980bd1ff9 0x29f427886f1116a 0x66a04cc09906b6)) (q (w 0xc0c74e834106d6 0x88c77480bb05ce 0x118423e8f3d1fb6 0x1d141ad850b1a9e) (w 0x66e34f8718817b 0x3a0428643b78682 0x20647fc83208903 0x13c480e8ff50602)))) (q (q (q (w 0x3a4472685110aa3 0x103c27885690aea 0x27e4460875b0902 0xfc45b89ef117e) (w 0x22d44d78a7d0a66 0x18ae278835d0de2 0x27bc31585770901 0x14cc45f89f9116e)) (q (w 0xd7437888b5135e 0x3f7c7ad448189e2 0x4064415462b9a9e 0x1fe41c8836713c6) (w 0xc8c407880d03d2 0xc18083f10642 0xad480b4367935e 0x4014191825b05fe))) (q (q (w 0x3f7c31581ed06de 0x1eec28583671a9e 0x27bc56088c10eb6 0x26bc299803f116e) (w 0x29f427886f1116a 0x15d42b4848106ba 0x95c813822e86cf 0x1eec17f831902e2)) (q (w 0xdc41b681ca8c57 0x69431589e31066 0xc6413e8ef08397 0x3ba412e825f045e) (w 0x1eec67581cb03ba 0x1ea43a28785000e 0x3a0a0e5c0d30e86 0x2adc043824b0182))))) (q (q (q (q (w 0xb1c1b6827b063e 0xbf409889e31066 0x126c252882b0396 0x1d6c3f3835d1336) (w 0x1e543b3874b0ede 0x14cc01f80d30e8a 0xb9c7d341cb935e 0x1ea43a282ff0632)) (q (w 0x20d434843718e86 0xdc44f1883304f6 0x34c3a5882b112e 0xb1c1b68f9c84f7) (w 0x9ec17e89e31066 0x126c25181cb1056 0x39343a58e911336 0xd9c28880d301f6))) (q (q (w 0x1eec3f385690aea 0x22fc4fc88c10eb6 0x27bc56088bd114e 0x26bc299803f116e) (w 0x29f427886f1116a 0x17920e5c48106ba 0x34c07d8d4f08e6 0x27e40e5850f0a1a)) (q (w 0xfc45b89ef117e 0x1bc445a89af0a66 0x12041ae8a7d09e2 0x11cc75841cb8132) (w 0x179407d8e4d0936 0x72c2bb850f0a1a 0x27e4299803f0902 0x22d445f89ef135e)))) (q (q (q (w 0xd743788a7d116e 0x250a0e5c09909e2 0xb1e63c827b9496 0x126c25187970bd9) (w 0xba41758c151e3e 0x14cc16381310446 0x27e4453825f04b6 0x643dd89af1592)) (q (w 0x22fc45e80010026 0x29f47d788c1116a 0x15a407684f10de2 0x72c449850b0aea) (w 0x2642bc85770ace 0xd9c1ad82c686cf 0x2642b385770af2 0xb1e0e5889301da))) (q (q (w 0x353c0ed84730bcd 0x6c069900119d6 0x77c7744367807e 0x11842398fdb0bce) (w 0x3ebc1b38e811a9e 0x1434299801b007e 0x1eec4f789af13f2 0x22dc45a88bf01a6)) (q (w 0x13c43788a7d1182 0xb1c0e588930132 0x14cc00d8fac86cf 0x22d44f789af0a1a) (w 0x13c43758b55116e 0x250c63d895486e3 0x14cc01f8b0c8903 0x22d445f89af13f2)))))))))) (q (q (q (q (w 0xdc427886eb16aa 0xb1c1b3835b06e3 0x72e04c81cb1126 0xbfc3a287f30721) (w 0x15dc1f682990602 0x144442e8323064e 0x7bc560835d0a1e 0x7840988fc4858f)) (q (w 0x17b434b82eb1dd2 0xeb424d84a3081e 0x22fc4fc850b1d22 0x1d143ca8e4d1582) (w 0x3ec07987430f52 0x14cc53e803f058e 0x22f445388b5135e 0x23043dd875b13de))) (q (q (w 0x1bc445b89ad09e2 0x31da1b3c1ef06ba 0x135c7318ee92016 0x7bc1b38ad50bca) (w 0x3cc07d88bf13f2 0x26b41638e4d1036 0x1eec3ad88b713de 0xfc04c81cb1182)) (q (w 0x1bc445a89af0a66 0xb1e1ae8a7d09e2 0x12044cb43679ffa 0x26469c8370875b) (w 0xb1c44981cb0c02 0x154204cc36706b6 0x13412141cb882e 0xf7c20b8ff4809b)))) (q (q (q (w 0x14dc0978e4c858f 0x13c41ef82c708ce 0xd9e2e185c101e6 0x14dc252c0391f99) (w 0x17042338e4d025e 0x96a2a8c4f10b86 0x129429b803d006a 0x18ae02581d6894b)) (q (w 0x38e2383c47b0d31 0x1c1c233476b8052 0x4bc29b4707984a 0xc04421874f0396) (w 0x13c4193832103da 0x35c23cbc467135e 0xacc4cb898d0da2 0xdfc1c083871436))) (w 0x159c2e18fb90f2e 0x79788f2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(15,62871669684270893469147278),(19,8154397711225463095432),(37,927845989125062799),(38,1035923583082487951),(65,47189460025189667374672626098035130385),(76,6198650996004206845993),(86,792726454291046533),(87,6247130727656345772875136406437892),(88,113260906135695),(90,6442917929),(91,1825632288867770111421064421892102),(94,1044819714951646006767432949697907580826491979189064573998150795182084),(98,15099961385),(100,1121513419298078868),(109,10404368998033204142103),(111,129660319644891343849947155),(113,7010478902823754031246),(115,633901773896676369315980345541),(116,116010960257179),(132,1098981675319402643),(134,1026937826452086931),(141,486428896494166033),(166,100616656642183),(179,2531984973261471289368197280818641957864678011047925399558),(180,99134869016251544799338533),(182,562193327914918579519153949902667639914514),(183,10404369016175280226331),(196,765246408434808551698734969452678530632405028252133601627476600674189455344680964),(202,8783263840139776725707262496268302),(204,1013430327111630998),(205,1711436585126035507),(209,8302016736099256836246),(210,3547423),(223,6896266878942124277306173086023684),(229,309071425512744357564100543769084241526130167398178836),(277,59485042142216731330278984096908746756),(286,127005875388591),(294,17248821368),(305,14295670953),(306,1035925232752582793),(317,139091845218332),(319,4575067281746162974748),(327,13577299089741222379557),(329,3791295480421495988646941484540379647260540932),(333,11403060043950546184830711420679021367611577943074969192383305110893150212),(335,3481957),(336,110510717608068),(343,1067474069576982676),(348,1837536825943212093),(353,9961593115210722435078),(355,27204041057644087159070738),(356,130870278536229392593764366),(361,999899734335545494),(363,67103500272163014149587092),(365,131401304367238),(366,140749636362385),(371,1783457341564592145),(388,16980090908),(406,14020088513048594579485),(407,103366241058964),(411,140754468380820),(413,15237452002731777024050),(420,13490167941),(421,1031423832416747653),(422,104465886920854),(423,1108020211259728038),(426,968378385771700374),(434,8032601815333179830144918914121764),(435,6936819319353608359153615453282325),(436,89462576934543185336934436),(439,93091752605228492617228293),(440,2454411750822624838784196448518165),(441,130870721258093759498174490),(442,6288235297788053273067978110517266),(443,981888634763567250),(458,140748159950993),(461,139100905914525),(465,77379554269379043970416786),(468,1153060604975915181),(470,81372182396980),(475,7708083209994908470912730255515686),(476,174826577117214),(478,12818235422),(480,12819202207),(484,140749770711190),(508,100067638190121),(535,8560329692229227577479),(563,224306412503116),(576,139098153467956),(584,633901773896676366566664143020),(586,8744783632612264747156),(594,846840450591954385373912924167),(597,124825649582289029129879566),(603,1076477972109123718),(607,1121499673590669476),(620,831924723608170158330560782377),(656,120960574849172),(660,9445872501804441968788),(669,1228933),(673,122060220711062),(676,1013428127551529110),(680,3813830339057518178397520481579035548071485461),(681,1531276106215890964),(683,28319894831587084745070604400834143953635267100676),(684,126035018123768025208995866),(688,1008928926440472731),(689,122060220833975),(696,51354209917887372768601067799117484436460307105879537312578791254700707447985778288803844),(705,14020088496555383365692),(726,1135030266232471708),(728,1711436586065633340),(729,3088737),(739,3505286745255513260062),(747,8560320698775009566884),(760,1013431976714674377),(766,213861857525859),(770,4237604392511046758776364878266790222263009284),(777,5192923331761572835453108523466949),(783,1062977070777794724),(786,855787294636171401),(788,1783460090947706924),(789,67102983902954832717332624),(795,8597151127729539006632),(811,5030607103040279582918875752235140),(838,7261835529744121306507266079662116),(842,911213333409548403565616504840),(851,1945622115810689074),(867,636377653827673173427274530994),(894,75264709141079201391853767),(895,17181909224),(899,123324010841229073163264048),(900,1139514621787815964),(913,86321663099012),(919,1153060608667254972),(921,134152566751389),(927,213856219611140),(928,3481897),(929,216055242866692),(930,218254266122244),(931,37782732347130698258620457),(932,213858904293420),(933,222652312633348),(934,3318039),(935,224851335888900),(936,623995532835148849700872159368),(937,126035128795207673676472340),(938,1121523314164293729),(939,255044061059611542803102113814),(940,1121526065091354820),(941,3547445),(942,113944653082425120482689044),(945,3252489),(949,98967322140813),(950,3350799),(951,3547409),(952,216057927548972),(954,3252501),(956,3318037),(957,3350805),(960,139104663568468),(961,136129065544298844013302790117086602649606),(963,3350811),(964,12282224788),(966,3547421),(967,1116992775226073129),(971,169913813891458747431979513218029734397824119496700679428512145428),(972,3318049),(973,3350817),(975,3219749),(976,3252517),(977,3285285),(979,3350821),(981,3252519),(982,3285287),(984,3350823),(987,16712114228),(989,3547433),(990,128452426897000134244352014),(991,126941269622481847775969294),(992,217707194990636),(993,14757656497436332810258),(994,9445872513900344090685),(995,224854020571180),(996,126035017979635242799374362),(997,30829748429675369062522886),(998,213861052039244),(999,216060075294796),(1000,220458121805900),(1001,222657145061452),(1003,13422567505),(1004,1026930674592751688),(1007,2140029502323630850052),(1008,8412616116498780954676),(1010,255041945254959779763485720598),(1011,3547447),(1012,124826092304153396034289690),(1013,218259904036963),(1014,224307217989731),(1016,3219773),(1018,217707195015209),(1020,3350845),(1024,3350847),(1025,1121499673590669445),(1026,3187015),(1028,3252549),(1029,3763586205431351590988),(1030,3318085),(1032,216060880781411),(1034,3252551),(1035,3285319),(1036,562167075215788823706925456290903937728562),(1040,140750240473255),(1041,3481929),(1042,2695289),(1044,1040435979809554582),(1045,222108194734179),(1046,217709342736460),(1047,1878068121400131634),(1048,1801508028924248122),(1049,1837536825943212090),(1054,139101040255119),(1055,2474681780119004701627357191184404),(1057,30226466255621554296102916),(1059,31133566489239492302766102),(1062,12819292332),(1063,76171514145718916993065096),(1064,8486470663287281696936),(1066,20605062413339159585956242541011763204),(1070,881506399244252696448139075604),(1076,23690420280),(1077,7707919833346148010728638538022972),(1079,63144577348982349201706715860737368114),(1080,13134568224770857803817),(1081,126034243243405744561102889),(1082,87421107634311),(1083,6247130727656345772875137815838726),(1085,136905708339429),(1086,16711999717),(1087,1040435979809603759),(1090,103366241058973),(1092,140753394696365),(1093,16712007905),(1094,2941239),(1096,1783494178157273166),(1102,73752887527039391577047177),(1106,207265190248496),(1107,3481969),(1108,4612140914978859687977),(1110,140750106124433),(1111,8560329705973257527465),(1112,77380587633871626778149068),(1113,544968543952085012),(1116,963870386419851397),(1117,3121529),(1121,14295408774),(1122,119998505593084561550655492),(1123,1824010081726464031),(1124,125357748035653),(1125,9002835366219214913669),(1126,1139511323186765957),(1128,29319919505397767626555414),(1129,7932991765037983121540),(1134,990909028157669508),(1136,711654512695975969),(1174,1108007568553975958),(1219,1121524411662123108),(1228,12618036868861838114889),(1229,12618036870511105556559),(1230,80274080735366),(1231,1612349146651205670),(1232,846776247090651269),(1233,37782510954693660796125206),(1234,779213455781740692),(1235,114860497212369227316109380),(1236,4612140935321771122724),(1237,13490077833),(1238,3416421),(1239,3383639),(1240,3383607),(1241,3416445),(1242,1589839396126556220),(1243,37783433354953239219109968),(1244,1071984270166614182),(1245,1540282755446104086),(1246,11437260579666835972118),(1247,93694961032856553415680031),(1248,12544348973408069525524),(1249,12147925126),(1250,87421309042820),(1251,10671546500),(1252,12617964806318856790047),(1253,135802303979668),(1254,959382182841196677),(1255,4612235516961729675312),(1256,9445872512251077689564),(1257,1612349146651205702),(1258,9003002016998419103892),(1259,2810197),(1260,9445854496202763501692),(1261,17249017980),(1262,13490266260),(1263,26296165952668867930267652),(1264,4612235524108555092024),(1265,1860053722890649650),(1266,1391681012522254396),(1267,17247993976),(1268,140754200109225),(1269,9445854462113405796406),(1270,13134536690778379984932),(1271,3416405),(1272,2892117),(1273,73753182891143743537709225),(1274,11363739315200122454036),(1275,74357498236005668642955430),(1276,3514721),(1277,968378385771675798),(1278,1040449725517078678),(1279,139104933036257),(1280,3121493),(1281,9003024534998502449353),(1282,81919253839900),(1283,12483698857),(1284,11437233557518980341775),(1285,990909029768831124),(1286,76473782561661419192287373),(1287,16712130646),(1288,819737051435286580),(1289,136905574121655),(1290,1121530461124223145),(1291,139104663273524),(1292,9999908916),(1293,3320765255823988736044),(1294,140754200461527),(1295,140754200461495),(1296,89464237146016167670128678),(1297,1121531563521679529),(1298,968384434159108228),(1299,563016480049487932),(1300,66497045073445196449366068),(1301,5192923331761572835450359744471250),(1302,20737630264),(1303,4464364297656971067412),(1304,1121517267924459668),(1305,9335097462319832473764),(1306,544965795038658580),(1307,1603336997244919844),(1308,77380587606836832189685934),(1309,1098981675453816980),(1310,1044947826982305928),(1311,105015844151461),(1312,3416373),(1313,348491185633614271532824725550986867015700),(1314,210474592166826171374978236436),(1315,1535786853340037188),(1316,30528992889958886600376340),(1317,139100368060444),(1318,855784546259771542),(1319,108211478892374322535776263),(1320,9003002016999425859732),(1321,3514709),(1322,1153060607592603709),(1323,3449209),(1324,4464526443738177142804),(1325,1013428126947205270),(1326,3383655),(1327,15237474523479968129046),(1328,116010759012502),(1329,1107986124788383795),(1330,126033652947595385855451156),(1331,222105241501740),(1332,2793593),(1333,1044934630963486856),(1334,118207634522244),(1335,14429642884),(1336,12147990664),(1337,968374537145335958),(1338,100615448477828),(1339,12282159236),(1340,10134519862),(1341,140754468339869),(1343,110510986133649),(1344,1212425),(1345,13490110609),(1346,136905708339413),(1347,10537312390),(1348,136904701550793),(1349,148569731631300315981952614408),(1350,10537205893),(1351,110513200799895),(1352,1697908742404227094),(1353,138554371514540),(1354,11363568181163262910484),(1355,3449161),(1356,1711436586065633372),(1357,255044968012293734397047472136),(1358,3320765255821304053764),(1359,9003042535651304448173),(1360,76171329691790631067287748),(1361,139100905971886),(1362,37783433305410893599178784),(1363,11363464596172743024676),(1364,37782953658532082641051652),(1365,1878069770868719652),(1366,1121496924677243028),(1367,2793801),(1368,1535771458297970756),(1369,1139531116677685405),(1370,76473561146694288360972484),(1371,11437260579666835972134),(1372,544994933439070225),(1373,1603340847750471748),(1374,15385147562959034818628),(1375,1914089222039158820),(1376,12544222866021097578525),(1377,1026920778988101686),(1378,1540282755446382662),(1379,215426352397754669868924583958),(1380,3514697),(1381,2695465),(1382,198092471764665209255799078920),(1383,105016045330589),(1384,140749300818077),(1385,1585320401456848913),(1386,12544240884268099321929),(1387,8412616117598292582454),(1388,15385147574503235821645),(1389,1098981675453816996),(1390,15975132595802635288584),(1391,1477234008990990344),(1392,4612068855185597153309),(1393,1711436586065240109),(1394,1477234008990990404),(1395,886458763679633921591971536934),(1396,37783433354950489835978772),(1397,114860497212369227316109332),(1398,15200680126069894455316),(1399,1544788004811014224),(1400,114861087508179586625601596),(1401,12685058222),(1402,15385147560759206117436),(1403,12101519022650443767878),(1404,32644723813294625893433412),(1405,126033652947593186630729748),(1406,2924841),(1407,64986515114354796263473287),(1408,1098977826827509908),(1409,109960827248721),(1410,8117414155483744444549),(1411,554659404806732915323031355528),(1412,1121500773102272671),(1413,12544222866021097775172),(1415,1585389670891225120),(1416,6715317457704702353462),(1417,11437233557519181594646),(1418,1049447026616762533),(1419,8560320698775009263749),(1420,9002898420463094104198),(1421,10067542025),(1422,89464237146016167200342024),(1423,8117414156583860076691),(1424,1711436584052031539),(1425,126035128763682476284878877),(1426,1031445275242299525),(1428,8191070527389523140750),(1429,544987237797478422),(1430,9933226007),(1431,139104932913353),(1432,139102516822173),(1433,1114135),(1434,1477255999693332550),(1435,1711436584656273468),(1436,1873545279245434902),(1437,9731907624),(1438,9932439568),(1439,136905708339381),(1440,1927609368179417180),(1441,120960573808661),(1442,17249017952),(1443,4464359790208247709732),(1444,1098996520874180756),(1445,9076843046387410083975),(1446,136905574113481),(1447,1603340847750209572),(1448,881506399244252696448139034644),(1449,1026918033095172228),(1450,544987237797502998),(1451,1612349146651058246),(1452,140750240522385),(1453,12544348967910376710164),(1454,9445872513349582291125),(1455,140750106321041),(1456,140749770719407),(1457,12544348966810663755796),(1458,12101424440460393652241),(1459,124807187701924),(1460,140754200477909),(1461,136904701649109),(1462,1121523316177813670),(1463,136904298913973),(1464,9076694401208206639236),(1465,1040455223679312073),(1466,1108003719121903763),(1467,118210789040275),(1468,107606942186582415551791124),(1469,117112149426308),(1470,3468402264857574031380),(1471,12685000861),(1472,9003074083391569174565),(1473,139103321907345),(1474,9003038032051945513128),(1475,103366240837765),(1476,99515734925349),(1477,5755947156481843470372),(1478,16040648878),(1479,32644723813290777401393160),(1480,8117414164280978415764),(1481,15237474527328594370598),(1482,117112082825397),(1483,9003002017000365129797),(1484,1040432131183132807),(1485,31133234447846165530722324),(1486,134152566751365),(1487,8117414171977157157012),(1488,140749770719389),(1489,45640750134110435691536404),(1490,544989986912116756),(1491,1153060607928934601),(1492,3481959),(1493,12581242475300793319484),(1494,860283745827127432),(1496,544986138285875220),(1497,4612231001816760033300),(1498,819750800968704151),(1499,54708505568571483967103049),(1500,68916889042084365114974260),(1501,2809977),(1502,855771350442295391),(1503,77380587570812985120686244),(1504,5030646720144626139966433471561894),(1505,6936813541312853033118),(1506,9664077865),(1507,8560329696077853819015),(1508,963849490866249769),(1509,1477220814515478536),(1510,124806717800596),(1511,118211795779765),(1512,1153051811836035277),(1513,3121273),(1514,17180385341),(1515,954842291477291049),(1516,13208332683068834127879),(1517,13208332683068834390054),(1518,959377233696587923),(1519,136904298651829),(1520,1134986279256465449),(1521,792725353370058887),(1522,900799095143538729),(1523,1026899886588960809),(1524,140749300924575),(1525,1121500773102297223),(1526,1139534415078768788),(1527,9297978755151536250903),(1528,9261364533069014925476),(1529,16980091054),(1530,12544348966810663952413),(1531,9002970490149545255045),(1532,1098995421160833157),(1533,16577634437),(1534,100616455315606),(1535,1098981675319574661),(1536,8486322015906839584791),(1537,2089311044680134223620899460161575),(1538,7896021713497137275014),(1539,125355601207437),(1540,1121500773102297238),(1541,136904768676053),(1542,1153060608130064552),(1543,1026941673467609245),(1544,15385147566807594008612),(1545,3136320334185749331972),(1546,1477234008990973960),(1547,126037453485803870320500804),(1548,9445872512250003554485),(1549,9076766473646993752159),(1550,140754200223957),(1551,31131979875570177766735876),(1552,9335079445721897148584),(1553,12483698833),(1554,224306882363473),(1555,1130538760830238870),(1556,135806061019164),(1557,12986944727088862855199),(1558,37480722248671019093557292),(1559,11437260579666835718163),(1560,118209782390943),(1561,4464364293807875080200),(1562,1531277205727518788),(1563,49187399125022055856702240644382621702),(1564,124826092371712337643085874),(1565,10921089515574551453732),(1566,13208332681418425950249),(1567,7674777890300112208007),(1568,1139527817807634633),(1569,990909030104211589),(1570,7674638254518985359493),(1571,93693817303195486557224967),(1572,1585320400853245984),(1573,1603350193733673028),(1574,7708226811039465575034513890025500),(1575,1135043460573135024),(1576,15385147562959034818596),(1577,283758665448914974),(1578,283760314716356638),(1579,66498779337645890406162580),(1580,968387732626989206),(1581,1711436584052031547),(1582,1711436584052023325),(1583,12544812900794873061458),(1584,1153024870512427038),(1585,13134568224769045602309),(1586,1040453574143418569),(1587,25390246441303524251942918),(1588,11437233557518913232918),(1589,93693817303195487094300710),(1590,1711436584051941421),(1591,1878069770868924493),(1592,114861087508179586625798212),(1593,1612345298024325127),(1594,1612345298225864751),(1595,4464598511229094789156),(1597,139100503318676),(1598,11953868506667541897220),(1599,1432212305697161246),(1600,1603340847884836932),(1602,139100503318692),(1603,1603336998922854436),(1604,28110329535436439895031814),(1605,9076870067985376272585),(1606,7221171720673891347221960878432324),(1607,13134644785964523036708),(1608,12101501004952929615880),(1609,68627358560908428695481114467305316358),(1610,10920724715757725982725),(1611,1040449725718405270),(1612,544979540276445192),(1613,4464607518428148318264),(1614,114861531198320620314665008),(1615,1711436584052285500),(1616,968389382095954055),(1617,8276064947743246346145998492467204),(1618,255046175978743031858834210824),(1619,8560329699926614810760),(1620,73752887671172173986431108),(1621,111234678907652679548665902),(1622,1657393389127729200),(1623,9297978721614351212598),(1624,12987070831177568526409),(1625,99516809453716),(1626,9445687828371732676624),(1627,981902929958609095),(1628,1711436585126035547),(1629,70126110207819738898301060),(1630,609136625549358428175966994566),(1631,70125962606845551457730696),(1632,1044949476249747589),(1633,70126110207823587592184006),(1634,1711471770639106140),(1635,29319919527918515347783700),(1636,76473782561661418051313829),(1637,7674750867053080666247),(1638,1040453574142902404),(1639,16040730798),(1640,106397573627092320303743008),(1641,13134644785966536564809),(1642,93695551301644764265496583),(1643,12986944721041146249247),(1644,9076653868811560542377),(1645,1711498163213279324),(1646,3448953),(1647,2891897),(1648,7895918098815776423968),(1649,981886983952621719),(1650,4612231009513811410980),(1651,1098995419684708530),(1652,1139546511787073717),(1653,1992383480595044417540),(1654,1153045214564835529),(1655,1139534415615606988),(1656,1107986125593870486),(1657,13490364549),(1658,139103321890964),(1659,139104932864183),(1660,1139534415078654100),(1661,64080447947945132453707920),(1662,9003038028203050729620),(1663,309515538814235019913793347604),(1664,14429905044),(1665,12101519022649973981192),(1666,1035941177416278153),(1667,609136020865038158979241525385),(1668,136904768659639),(1669,29319919527919614859411478),(1670,16980582646),(1671,544988887534665760),(1672,4612231007314922176541),(1673,1697910392141512736),(1674,544988887534608416),(1675,12147892357),(1676,10537279621),(1677,7010550965365929853073),(1678,14610226678178284904519),(1679,118210789040294),(1680,1657384043010195473),(1681,136905708314825),(1682,255044968012293734397047472150),(1683,9187514494832574906515),(1684,13490184327),(1685,10671497351),(1686,1612345298024783945),(1687,99515802632324),(1688,4464548966684317450269),(1689,14429520007),(1690,14429593735),(1691,12618009843415648559126),(1693,14429888659),(1694,10067525766),(1695,13355892871),(1696,544988887400448032),(1697,109411474505863),(1698,118207433212039),(1699,1212551),(1700,9933308036),(1701,13221658757),(1702,14429708436),(1703,30225949719762040749342724),(1704,8412674664949647474820),(1705,73752887527039391577047172),(1706,1585320401322614801),(1707,76473782561666368001245357),(1708,544988887534764112),(1709,959370086871089300),(1710,1153058410180968679),(1711,10066501641),(1712,1121527164602982497),(1713,2535556245424471096730552237522982),(1714,86321730297989),(1715,1121523316177797229),(1716,1108003720128938134),(1717,31133566480230643780583444),(1718,104466222629009),(1719,1031445275242807497),(1721,32644723813297375276466196),(1722,1860034480363323414),(1723,968391031162069127),(1724,1603340847884836900),(1725,29319919527921814218211350),(1726,1153024870847832212),(1727,3088695),(1728,1098999269653364869),(1729,1121517267790217349),(1730,11342684293),(1731,12580949705037439189012),(1732,29319845718422569682706454),(1733,29319845718422571293335581),(1734,67103500524395383366008980),(1735,1031427680908943508),(1736,93090424327065744601137181),(1737,27918278712),(1738,206716306645045),(1739,1040449725517054102),(1740,70126147096801536703266948),(1741,940903648719280235538843410492),(1742,1212439),(1743,1540312442260308038),(1744,110512261218452),(1745,604186376475677435718452682900),(1746,1031441426750709908),(1747,9335178530960543547549),(1748,267425577478401475182107869220),(1749,1153045214564835473),(1750,2924853),(1751,1108003719927685270),(1752,1121518367436087446),(1753,140754468937943),(1754,16980582615),(1755,92918800089233),(1756,1098995421161300116),(1757,11342610565),(1758,1121499673456427156),(1759,1013427027905642644),(1760,1108007568553951367),(1761,130307430326444),(1762,1121518367436087431),(1763,1108003719927357575),(1764,11342610567),(1765,11342626951),(1766,140752589652175),(1767,544969643463712790),(1768,139102651064477),(1769,13490110599),(1770,103365905580191),(1771,93091900341310668878880788),(1772,92918800089223),(1773,140754468642997),(1774,139103322226908),(1775,1153060607928934588),(1776,15385134050509878386741),(1777,11363464596172743024660),(1778,1031445275242733716),(1779,1031445275242733749),(1780,118209647952019),(1781,206716306645033),(1782,1098999269652856979),(1783,1153049059701104804),(1784,1044928033289470087),(1785,125908377215123),(1786,402906286662871626090653305067556332158980),(1787,1044949476249747625),(1788,1153060607123661005),(1789,936859236700815493),(1790,136904298799273),(1791,136904298799161),(1792,140754200477877),(1793,1121531563521925289),(1794,127008023060627),(1795,12147990678),(1796,7933032307332180639879),(1797,4612231007314318606404),(1798,120958427046042),(1799,11437661400033671921702),(1800,120960709206197),(1801,14429905032),(1802,1108007568822427798),(1803,13490380935),(1804,544987238133063765),(1805,8458606640825314068308624958464037),(1806,13490266262),(1807,1139534415078768836),(1808,117110136520868),(1809,13221675141),(1810,118209782030471),(1811,1008928925903593630),(1812,118209782136967),(1813,136904701649097),(1814,1613957),(1815,51177306227249357905139280328783970310),(1816,140754200207543),(1817,136904567234743),(1818,125906229469331),(1819,30829748465705265861550086),(1821,124825059254940277282226198),(1822,1031427681311695017),(1823,1040435979809603750),(1824,125359158239381),(1825,255046176864326375480163336233),(1826,1837528577726980174),(1827,604186074354943536044875022504),(1828,886453927976544622506294968326),(1829,1040457421293019305),(1830,1842018980395655174),(1831,549711270947250233615007760526),(1832,123709689569481),(1833,135803981824147),(1834,139104932503700),(1835,14020088513049064284205),(1836,12986944728737324982289),(1837,51177164312283063574910517564628197382),(1838,3456751633175545934907302571680848547242196996),(1839,126035128795205474451865645),(1840,113944468601473584639393799),(1842,125906229543045),(1843,1107986125593895081),(1844,13134644787066249322537),(1845,13134536697925339783204),(1846,19932323896),(1847,117111478722729),(1848,1098994319703179412),(1849,5192923331761572794916313897599148),(1850,1031442526463664276),(1851,153388382371921),(1852,140754200223925),(1853,1067469673342738564),(1854,125906632220841),(1855,1121506819946389668),(1858,202315508604967),(1859,17181311037),(1860,1477255999693332548),(1861,1121499673456427141),(1862,70126110207819738898407560),(1863,4464566959640202780692),(1864,1837521980522930254),(1865,71951727107388315742225064403753312294),(1866,93091014604860055328292869),(1867,1153058410180968631),(1868,250093509127236798688449036308),(1869,37782326446705681365180436),(1870,11437256077716543168550),(1871,604185166959516967586600624276),(1872,92918531563652),(1873,13208364209366475923529),(1874,13208364209366677250121),(1875,62644818754065449564296782821318008902),(1876,10846928735012546469897),(1877,14462679751585358790686),(1878,3542202753600092471326),(1879,12618036865013211799574),(1881,462804790228361884578406481622531705978884),(1882,11437373169657520111635),(1883,1648378493358686247),(1884,1918587496001439842308),(1885,103375259033023050030850056),(1886,10773348927599706152964),(1887,1032535084037069089985832230932),(1888,4464548965584470253585),(1889,4612231007313512865809),(1890,117658348167263),(1891,911161349673182041492402323532),(1892,959376683940782227),(1893,122060220211335),(1894,128104447385748),(1895,881443836964103230413219414052),(1896,15053002574194771812358),(1897,123709689569425),(1898,77380587633871626241147053),(1899,1585320401457225760),(1900,240187571441019956135555612716),(1901,1121530463003271337),(1902,30829305680793252013326340),(1903,191870819483724),(1904,1008928926910234782),(1906,8412679160296561352741),(1907,27203967239144242988359686),(1908,2656412220204165152772),(1909,30224768984008543076139012),(1910,1153058410180968502),(1911,1657385142522028080),(1913,92918800072836),(1914,16712130662),(1915,12101501009351378804804),(1916,206716306628649),(1917,247617327628980477460902092804),(1918,1072180899670762126292667383830),(1919,122060220588179),(1920,93091014604860055328464916),(1921,940927523786390202440208547860),(1922,299614134230816775455837233205),(1923,247617931981227831982626873365),(1924,1918587497101152796676),(1925,1783478785128718412),(1926,222854899623056136557652131844),(1927,116561924391109),(1928,120960574890117),(1929,37782658542155949037494313),(1930,36573400627088853301493780),(1931,89464237146016167670128648),(1932,73753182900152593737392292),(1933,14295728309),(1934,13355778183),(1935,30830929165428868883472390),(1936,1108003718115508390),(1937,1204360),(1938,93695551328666912121331753),(1939,4464364293807875063816),(1940,136904567349449),(1941,37782953658532082909397038),(1942,140754200338633),(1943,1049464072335597765),(1944,89464975227449398050234376),(1945,118210252169382),(1946,68916630976875698041798824),(1947,14295302277),(1948,12101528030949210136644),(1949,250082023889224098342498541576),(1950,30830486416546749686530052),(1951,86321730224261),(1952,12617996332616565317651),(1953,999908531435200647),(1954,999903582089371783),(1955,15100870713),(1956,14295416979),(1957,118211795378312),(1958,1139534415213011140),(1959,12282224776),(1960,104465886920863),(1961,1035945575865442455),(1962,1603336999258267693),(1963,118208171507848),(1964,107598198429891477224464425),(1966,161082346160172),(1967,135802303979684),(1968,201764276387884),(1969,1035941177416278183),(1970,33551491928951996283306028),(1971,309515538777382077359308013641),(1972,1914089222039158852),(1973,14295474326),(1974,10921215616364117827592),(1975,127008492937375),(1976,10067517575),(1977,93091014622876103306788905),(1978,1035941177416278159),(1979,11363757331797856657444),(1980,12544348975607361216585),(1981,13134536697925339521029),(1982,106397573627091220791820296),(1983,9335178535360133824669),(1984,143617668984422448746939432964),(1985,1711436585126060123),(1986,1711436585125765173),(1987,202317522141229),(1988,1657385142253649997),(1990,7646777942462797282206095755296812),(1991,990909025943101573),(1992,87421107708039),(1994,92919269867653),(1995,1657368647565705263),(1996,14647106637931078631428),(1997,13209409044479287418887),(1999,51509329277412895980907786528712867844),(2000,1657368647431487533),(2001,74357129229057799958372487),(2002,14647097629632178044934),(2004,6612798422124187919876296437792809),(2005,202316515500080),(2008,12618000836216192884758),(2009,15089828495700107870212),(2012,37480242601799905253621788),(2013,12839492374438441771036),(2014,4612231004015783542840),(2015,67797524113811792242408695652181139462),(2016,12544240884268099321933),(2017,421967250618041714958791783870669967638532),(2018,6004321182253668927816248772853766),(2019,1751952487889862727),(2020,846805694528101350836764532790),(2021,933461497278077970079904555062),(2023,8194816467083355486296141260275716),(2024,1711436585125773371),(2025,3300910509964922148114255875295727052216385540),(2027,15237560097920202022971),(2028,402911272119717024389999274563386482933764),(2030,6004316229889048867480635468480516),(2031,30225949715258441121996806),(2032,17531416866987303042596868),(2033,2194755116968850554731204303729896890806813387819986255878),(2034,12147933212),(2035,68917036850270319936274460),(2036,100615448576132),(2037,10920724719606218006533),(2038,202317387915335),(2039,402911272119823487837914563602877517971460),(2040,139103321890992),(2041,3300650502334818356729546271893566498644574214),(2042,1825632291587963895034968969199622),(2043,54979205693468),(2044,15237452002731642806322),(2045,202326044958791),(2048,27038750488745975467677375655527649586268531212294),(2051,89464532293916948506640392),(2054,14020088505352482938909),(2055,402943173327986632623374943585333466660870),(2056,221518342560735442977682090026836071666318466093203460),(2059,221501718057668859162220792458445528759645026830581766),(2061,89462761406485872389701668),(2062,30226798351064124178899015),(2063,37726126181547741106013351828446088737181460037636),(2064,66496454660525851450703911),(2069,7464758663099659460067994534215721),(2073,402911437705313980966561519101877088731140)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50424c8b830c55 0xef44aa89231d5a 0x1e5c4cb85b5130a 0x1ce44c2462b88f2) (w 0x154c31589970f2f 0x18ae278850f0a22 0x261448785a30be5 0x261241ac0f90b6a)) (q (w 0x1e5c41a48939bba 0x30b2315c62b132e 0xb7c12b869903d2 0xe9c1a683d10432) (w 0x3b1448783bd0282 0x15d42ef899712aa 0x225602c825c906b 0x56416f8a7d8432))) (q (q (w 0x5041d383d1069a 0x2554762890f077a 0x254c3c48920961b 0x20d428780ed161a) (w 0x16f42dd85b71582 0x264278852b0c56 0x23043ad87bb116a 0x22f445388b713de)) (q (w 0x112a315c35d0de2 0xe1c193483580ba 0xc043a74b0d83d2 0x217419183ed1c8a) (w 0x2c9e0f7850f0a22 0x2ebe2e18ceb0a6d 0x2c9c1f683010942 0x7bc27885110646)))) (q (q (q (w 0x31e617f9032964f 0x31dc2aa89e30cca 0x128479e84670bf6 0xfac2a88ceb0a6e) (w 0x393407980fb07ca 0x22dc4f789ad164e 0x26bc0f784a50eb6 0x1bc446087bb116a)) (q (w 0x1622641c4f106ba 0x1434643854d1e16 0x39343a288571906 0x2c9c07c80fb01e6) (w 0x13c431581ef094a 0x23043ad87bb0132 0x26bc45b89ad13de 0x18ae1ae86f1116a))) (q (q (w 0x214c29b812b0e7d 0x214e23c858910aa 0x20aa42ac12b01bd 0x86c4f184a70c6a) (w 0x3974418816708ce 0x1c3a581bf0e9e 0x22fc1c0818b10aa 0x22d41b78a5d0fce)) (q (w 0xbf419085531cc2 0x13c4287851108f2 0x27d40f488b713de 0xd7437888c10eb6) (w 0x62e095853682cf 0x3c2c42187450396 0x11e40b388530b76 0x27bc28785110aa6))))) (q (q (q (q (w 0x1d6c1b789af116e 0xbf473088b51182 0x59e1ae84f10de2 0xd140dfc2231e79) (w 0x4c42e183670a6e 0x72e07982fd09e2 0x1fb44f1836d1065 0xbf452e8ab70c6a)) (q (w 0xc7c15c89e286db 0xdb4111824b0fda 0x127425382930896 0x217c17e85c50942) (w 0x263436886208527 0x3a7418f81e7132e 0x196c31a86810776 0x20ac31382231e4a))) (q (q (w 0x278c21d8f070bf2 0x119423185551946 0x393407c8a5d0526 0x3cc00387ff0e96) (w 0x13c417e81cb07ba 0x6240df42b9935e 0xa4c0988537068a 0x3e417e89af09e2)) (q (w 0x3eec07987451c9a 0x1ba415c850d0a9a 0x22dc4f787bb0fce 0x3e445a88bf1592) (w 0x2640b38e4d10ae 0x3984460875b06de 0xd7427886f105fa 0xbac0f041898c56)))) (q (q (q (w 0x11cc23d8c490d32 0x16ec7858e910a1a 0x1d143c881890b7a 0x3e40798e4d0e7e) (w 0x22dc4f7809902ce 0x22f445388bf13f2 0x3984460875b06de 0xd7427886f105fa)) (q (w 0x3adc81541678c56 0xfac52e81ef0d1a 0x155c510418987ca 0x180c0c441bf83de) (w 0x20e4233855513c6 0xf940df83eb1142 0x15c20c4c4f105fa 0x62424e84a9094e))) (q (q (w 0x26bc1f281cb03c6 0x3e40f784f105fa 0x1cfc3f787911c9a 0x15342c4418981e6) (w 0x62428641bf990e 0x3e40f784f1037e 0x3f020c4ce4d10ae 0x6242dd8f0b1d22)) (q (w 0xc7c0798e4d0e8a 0x39840b381ef13ea 0x13c431582fd06de 0x1eec3f388b50132) (w 0x27bc460876f0eb6 0x22f445388b7135a 0x119a0b3c35d0de2 0x353c3a78ff5175e)))))) (q (q (q (q (q (w 0x17120c4c4f10602 0x1f3c3a788590252 0x92c22541bf88ce 0x203c3f683f10c6a) (w 0x22fc56488b514ba 0x94c12582c88527 0x17f410f86348573 0xae422583f1100e)) (q (w 0xa4c40087c70772 0x127425484a70b86 0x407c4f18537037e 0xc840f483830e2a) (w 0x2b2452e81890646 0x16042bb8bf5117e 0x27bc28885530a1e 0x1d6c45b88b5135e))) (q (q (w 0x13c41ae86f11182 0x874171825c8313 0xae64218a1b00ba 0x9741f888090fe9) (w 0x14dc01a803d0896 0xbfc15c84a1093a 0xb261ae84a503d2 0x18d41f8880d1055)) (q (w 0x129c01a803d0896 0xae44f18537093a 0xc841c18715203e 0x62425281e90592) (w 0x2fd445f8ac914ba 0x154c28785810aee 0x22d44d789ef0a22 0x23043dd875b116e)))) (q (q (q (w 0x626278835d0de2 0xe2415a90171fc5 0x96c12f86a305fe 0x7b400b8323064e) (w 0x154c2c081890002 0x1d6c3dd850f0a22 0x27bc45a8a5d1182 0x13c41ae86f1116e)) (q (w 0x33ac80785368313 0x1c7c23d85511a9e 0x1ea418b869f0a16 0x13c418c84a50e86) (w 0x3ec215ac0f301f6 0x1d142a8889119d6 0x3cc07d84f1094a 0xad428682b98b02))) (q (q (w 0x26cc46087bb0632 0x22dc4f788b5135e 0x624278835d0de2 0x3c1c2aa89e2856b) (w 0xd9c6758537058e 0x13c407980fb135e 0xc5e18e87208593 0x14dc15f81bb0185)) (q (w 0x3f14210825700ca 0xe2453390331bea 0x171418b831f0706 0x1cfc3af874b06ba) (w 0x3cf2032c7430f52 0x14dc18e83830536 0x1942de8ceb0c0a 0x118c239847b08fa))))) (q (q (q (q (w 0x217c16483f108c2 0x1eec726880f1036 0x26cc460876f0eb6 0x22dc4f78bf5135e) (w 0x22d415a80f301f6 0x142c278835d0de2 0xd9c75540658312 0xa6e07d88430f9e)) (q (w 0x17f44f187050fe9 0x18d41f888071012 0xd401e844b04ba 0x128424e84a70a6e) (w 0x26bc07d8a5d0536 0x26cc7de858309e2 0xc7445b88bf1592 0x23043dd89af094a))) (q (q (w 0x22d415a850b00ca 0x59c0c484f10de2 0x2b7a14dc09906ba 0x210c20b82bf80ba) (w 0x16ec2db872108f6 0x194252831d0536 0x26cc46087bb0a16 0x22fc56489af116e)) (q (w 0x2640b3818901f6 0x13c41ae86f1116a 0xa6e09a853680cb 0x119c3bf84a10b86) (w 0x3ec2788e4d000e 0x17422442c981e6 0x7940e44317882e 0x286c0b882e1056e)))) (q (q (q (w 0x9743f589e30e0a 0xe4020841f0076 0x1e1c4d7812f0a6e 0x21642e284670f36) (w 0x6943dd88910f9e 0x13c437888b51182 0x5c62c0854d0aee 0x1e143e083b902d9)) (q (w 0x1c444f187eb0ffa 0x97431a869105c6 0x170c29b8035007a 0x5c4250849d094e) (w 0xae40f4831d0592 0x194286854d0b02 0x2640c480f3056a 0x29744d788c10f76))) (q (q (w 0x2fd445e88a7116a 0x1bc445b89ef02ce 0x31e2032c4f106ba 0x17ec63b89e30cda) (w 0x11942aa85371e7a 0xae41648ceb15aa 0x2c9c07d80f30aa2 0x1940f78c6f094a)) (q (w 0x1d6c3dd809909e2 0x22dc4d689ef1182 0xd7437888b5135e 0x1d3c149406582ce) (w 0x6fc095849d094e 0x1c5480f89e30a6e 0x154c19085770b02 0x26bc287851113ea))))))) (q (q (q (q (q (q (w 0xdbc45b89ef17ea 0x398445a88c10eb6 0xd7427886f105fa 0x5c6111863482db) (w 0x86c55b82b72021 0xbf40f480871cba 0xc7a0c4c73f0eca 0x278c38281890e2a)) (q (w 0x11140f181710fda 0x127425484a70b86 0x142c2c088910942 0x1dbc3dd87e70aee) (w 0x2fd445f8ac914ba 0x393445a88b713de 0x3cc39f87910e8a 0x13c417e8e6102da))) (q (q (w 0x1bc4460875b06de 0xc741b2418986ba 0x278c3f68fbd0446 0x1d143dd87e70aaa) (w 0x23043ad836f01e6 0xbf4730816d1c9a 0xd7437884f1116a 0xb9c1b48a66837f)) (q (w 0x1c840f0831d0706 0x11cc23d85ef1cbe 0x26cc1ae84670b8a 0x3eaa149c85f05fa) (w 0x1d6c1ae831f04a6 0xadc12b42b585fa 0xe24533821b156e 0x278c38282b5063a)))) (q (q (q (w 0xfc422581710fda 0x1184250849d094e 0x14340e581bf0526 0x1d1440787910312) (w 0x3cc726873f0e96 0x1eec3f3809902da 0x27e45648a5d135e 0x2fd445e88a7117e)) (q (w 0xdbc45b89ef02ce 0x398445a88c10eb6 0xd7427886f105fa 0xadc55b416d80ca) (w 0x1d2c533821b1442 0xc7c07983830712 0x39840b681ef13ea 0x59c03282fd06de))) (q (q (w 0x23043f387bb0eb6 0x196278835d0de2 0x14dc757843f1fa5 0xfc43a780dd02cf) (w 0x62653c8a2882db 0x6fe12d82190ace 0x177c29b862d1d8d 0x3f140df85bd0f06)) (q (w 0x741f3801704b6 0x1ebc403816d0022 0x1f4c3e684670f4a 0x229c46087bb135e) (w 0x144423c8553117a 0x1bc445b89ef0a1e 0x1eb47e2416d89e2 0x33ac3bf801d002e))))) (q (q (q (q (w 0x14dc31780dd026a 0x5b425084a70b86 0x1eec52e89af0d46 0x22dc4f785111182) (w 0x3f3a0b6c4f10de2 0x127441a41bf8f4a 0x20343e983f10942 0x1400084a5037e)) (q (w 0x14442a9847902da 0x1eec4f78ac90a1e 0x1bc446088b7117e 0x265a0b6c9af09e2) (w 0x6fe032857904f6 0x72e5d880c5130a 0x5b20dfc1bf1761 0x5b603280990396))) (q (q (w 0x5b445a81cb0de1 0x59409480de82db 0xfc440687a481bf 0xd401e844b1fba) (w 0x4250849d0a6e 0x3f7401e853682cb 0x210c3d2841700ba 0x9ee00081650fa6)) (q (w 0x5c12d82190311 0x37c3a78011003a 0x3ee43e788590b8a 0x2b2423c827b08ce) (w 0x143c2b388b5135e 0x22dc4f785110aa6 0x1bc445f88c10f76 0x264032816d09e2)))) (q (q (q (w 0x3f24810863481bf 0x129c29b8943024a 0x143c2b380df0942 0x22d44f789af14ba) (w 0x26427886f1116e 0x37e0df81cb00ca 0x17042e1827b1539 0x1e943d7816682db)) (q (w 0x9ec421816781a6 0x170c00d816d118e 0x400429b41898b82 0x6fe00d84f119d6) (w 0x59c0df41cb9a9e 0x6c1ef827b0fa6 0x6c421816789e2 0x24cc3c489108527))) (q (q (w 0x265c0768480856b 0x37e03280df0573 0x224a170c12b185d 0x5c12d43658b6a) (w 0xda675a874f003a 0x13c4287856706c9 0xd6c37888b713de 0xb1c79e4365932e)) (q (w 0xe9c47d436d8036 0x250c3cb833686df 0x12061b280ed08cb 0xe47ee4551932e) (w 0x14da2b8c2210aaf 0x1d0c09982210aae 0x88c21045578f3e 0x201c2b88369100a)))))) (q (q (q (q (q (w 0x118c65183f10f4e 0x162658d8eba8b07 0x3ea418187a10fe9 0xb1c4098e610ae2) (w 0x1eec278855706da 0x6c45a89af1182 0x1c3c24080de8ae3 0x1206123809900ca)) (q (w 0x1a12302c30313c5 0x11ec34886990576 0x229c3a7846708e6 0x12042db85bb117a) (w 0x6c2ab88990132 0x23043dd88b5135e 0x1c3c06f835b0de2 0xaee278824700ca))) (q (q (w 0xaec09985710a6d 0x22d44d7806509e2 0x1c3c06f835b0de2 0x26424085b70b76) (w 0x31fc4f142bb848e 0x206c40888010c57 0xcec40c47659026 0x1d9421083df203a)) (q (w 0x3ad417085370436 0xaec002812b01ae 0x26bc46087e709e2 0x37c1ad86f1116a) (w 0x16dc2dd85bd0e1e 0xaee12380990902 0xf7c77481df0bdd 0x22fc4fc846708e6)))) (q (q (q (w 0x26424085b70b76 0x3f741b48eb90a16 0x2974527873f0f3a 0x1f9c75a88b5135e) (w 0x1eec00d822300ca 0x37c1ad86f11182 0xaee15d82470e1e 0x3f219dc70f1d8d)) (q (w 0xcea3b2ceb5192a 0x1d9419dc2231d6e 0x1f4c3e6889f0ee6 0x14342bc85df0aea) (w 0x1f9c03284f10576 0x22dc4f788c10f76 0xd6c37888bd114e 0x16dc2dd870f01be))) (q (q (w 0xaee12380990902 0x3a4444f833b06d1 0x177c2ba87d304f6 0x13c415d850f0a22) (w 0x23043dd87e700ca 0x22d44d788b713de 0x22f445388bf1592 0x1c3c06f835b0de2)) (q (w 0x26424085b70b76 0xc0c7fc42bb848e 0x258c3218aa08677 0x1b641ee847107be) (w 0x18ac17044818bfe 0xda43a7821b01ae 0x9ec315c8010036 0x16f42338f0b0fd6))))) (q (q (q (q (w 0x1e0e4d785b70b76 0x25044c584811321 0x18ac76885368903 0x1a6c0c68e6113be) (w 0x2b6439085ef0d3e 0x11cc1ef847b0902 0x16f415d806509e2 0x142c12380990b76)) (q (w 0x23043dd87e70036 0x22d44d788b71366 0x1e0c37888bf13f2 0x91c032809909e2) (w 0x23043dd87e7116a 0x120637888bf1592 0x9e46368291186d 0x206c3f887b1071e))) (q (q (w 0x3c2429b84211026 0x1ddc3d181fa8f07 0x1425280fd0522 0x17bc382818d0f06) (w 0x11cc23d8ad90e42 0x120406f81670526 0x26cc4d78ac913f2 0x22dc45a88bf0f76)) (q (w 0x19427886f11182 0x2642db85bb0b7a 0x59e00d850b048e 0x2554762814102b1) (w 0x1c840c68c4c8903 0x194239847b0bde 0x22dc4d9850b048e 0x22f445388bf13f2)))) (q (q (q (w 0x27c06047858dd6 0xe3c13c8c6d052e 0xa5e14a81fa813f 0xbac12c8e85045d) (w 0x78404f8721052e 0x10f421f87050bde 0x3c406b853713c6 0x194278874f01a6)) (q (w 0x23043b787bb0b7a 0x22fc4fc88b5135e 0x6c42188bd114e 0x1fe43d887a70eda) (w 0x3c2c3f584670f36 0x1bac45b89b30f0a 0x142c0b3835b01be 0x91c04c85bb0b6e))) (q (q (w 0x27c20b8d9e813f 0x22d44d787851086 0x59c1ad80df0dd6 0x16ec07684f10036) (w 0x27e12380990b6e 0x1d940b3ceb71d8d 0x3a443e9877b113e 0x14342bc85df0aea)) (q (w 0x1f9c3dd89ef114e 0x1bc446088b7117a 0x27c70580df06b6 0x19427885bb0b6e) (w 0x33c204fc2470132 0x3994580822f94ee 0x25fc18586d90dca 0x3144a5897d1276)))))))) (q (q (q (q (q (q (q (w 0x278c1b187c28dcb 0xa5c3ce87a30bfa 0xa4c2aa8f831f7a 0x6c45b89b301be) (w 0x2b240b284a5000a 0x1eec45a89af117e 0x26403286f11182 0x3fba3c2c4f1048e)) (q (w 0x35c29b89e3087e 0x19427881bf01a6 0x26bc46087bb048e 0x6fe00d86f1116a) (w 0x35c40385fd13c5 0x15540df8eb307e2 0x19404c84f10526 0x23043dd824701be))) (q (q (w 0x22d44d788b713de 0x6c37888bf1592 0x34c67541bf8f0a 0x1e140df8fb10527) (w 0x22d400d89af0132 0x6fe27882470de2 0xf41f8c0351fb9 0x3af47d4843f8a6e)) (q (w 0x108429b45fd894a 0x205c2fe82930f0b 0x171442c885b0f3e 0x6fc230846307be) (w 0x91c032809909e2 0x22d44d788c10f76 0x7220dfc01b0de2 0x1c840c3c187031a)))) (q (q (q (w 0x3f48068749056e 0x1e743d2828b0ef2 0xec0208fdd04ba 0x129409785370072) (w 0xee07686e5000a 0x403477482e70185 0x70c7848fd90e8a 0x1c82061c0d30376)) (q (w 0x20444f187050f06 0x108407880d71026 0xec061853706da 0x11cc1ef847b08fa) (w 0x6fc2e185c10312 0x264278850b0036 0x1dbc0d287bb01be 0x26bc45b89b31182))) (q (q (w 0x1bc445f8ac9116a 0x194076809f0dca 0x128421f403b848e 0x1dcc3bb87cd0f46) (w 0x26bc002800101fa 0x14dc2508eac8003 0xa6a061c9af0526 0x1ebc3e7874d0942)) (q (w 0x4c00c8fc50f52 0x44d780c30006 0x1a62001c0ed0dca 0x30e348868505c6) (w 0x278c78f87110882 0x3c247e980d70a6e 0x26bc07686e51d72 0x3f120dfc7d3113e))))) (q (q (q (q (w 0x1fac0df80130032 0x170c44887a10f56 0x15342c080010006 0x229c01d850d0b0a) (w 0x22d445e87bb13de 0x1b9437888c1116e 0x26403284f101be 0x604f80ed048e)) (q (w 0x9ec29b84170b05 0x19404c84f10266 0x23043dd87e7048e 0x22d44d788b713de) (w 0xd6c37888bf1592 0x30c14b82568007 0xcf47ee84430fea 0x229c46087bb00ca))) (q (q (w 0x91c1ad86f1117a 0xa54803403b8606 0x86c533838d0e3e 0xec29b8fdf1fba) (w 0x1e742aa89e30606 0x1d2c6a787ed08ce 0xc3a787450e7e 0x226445b89b30132)) (q (w 0x1eec45a89af0aae 0x1941ad86f11182 0x162201dc4f1048e 0x59429b8d4f024a) (w 0x13c4078803b0942 0x3b4123809900ca 0x22d44d788c10f76 0xd6c37888bf1592)))) (q (q (q (w 0xee00d850b0002 0x20041dd836113c1 0x3ab42aa89e30fda 0x35c75a82e10436) (w 0x14dc25080031d72 0x264278803b13be 0x1f9c04f824700ca 0x1bc445a89af1182)) (q (w 0x6c285800106b6 0x18aa001c2bb132e 0x1e7c40888170bfa 0x171442c885b10be) (w 0x3a01dc01b135e 0xf7c01d41bf8272 0x13c4001846108c6 0x27c12380650132))) (q (q (w 0x23043dd87e7116a 0xe000835b0de2 0xecc53382e90d2d 0xb8421e8eb70436) (w 0x5b4421889f1d6a 0x23043dd87e7118e 0x22f445388bf1592 0x1942e085c30036)) (q (w 0x4c429b82470132 0x1bc445a89af0006 0xee278800106b6 0x26cc62680f10ae1) (w 0x170c45e88a7116e 0x26bc09885370b82 0xec23d8473116a 0x26404f80030aa2)))))) (q (q (q (q (q (w 0x41ad86f10a16 0xe278824700ca 0x15347568581132d 0x27c15d82470132) (w 0x22dc4f780030a1a 0x13c4000835b0de2 0x1f1c06d83728077 0x1c5c4f187ed0f0e)) (q (w 0xcfc17486910e22 0x3fac64a821b067a 0x1eec032858513be 0x153445e88a71182) (w 0x129c45b89ef0a1a 0x128429b849d0006 0x26bc12380990076 0x41ad86f1116a))) (q (q (w 0xee15d899709e2 0x1c4453382e90d25 0x35c17089e30766 0x70e382860481b7) (w 0x36a14dc2e91fd5 0x299c14d80fd06b6 0x1d9475b821b0386 0x231c3ba87eb113e)) (q (w 0x15442c285811122 0x27c032803b0b86 0x22d446087bb0fce 0xc28688bd114e) (w 0xd6c37888b713de 0x91c04c84f10002 0x1d3c20a82be8003 0x1c82001c4671086)))) (q (q (q (w 0x11cc23d85ef031a 0x16dc2dd80f10006 0x6c2bb82470132 0x22dc4d984f11c16) (w 0x1bac45f89f91592 0x3abc06980fc8007 0x6c23388430ef6 0x11cc23d8c4c8077)) (q (w 0x229c001c0030076 0x22d445e89b3135e 0x15dc70586eb116e 0x194278835b01be) (w 0x2642db85bb0002 0xb7c12b403b848e 0x27e19783d103ce 0x13c42bb80031c15))) (q (q (w 0x16dc2dd800100ca 0x22dc4d982470132 0x22f445388b5135e 0xaec4cb803b0de2) (w 0x3ef201dc0b50007 0x23043dd809f06fe 0x72a04fc3bd0de2 0x264756809f044a)) (q (w 0x1eec076824700ca 0x3c445a89af1182 0x27bc2c2850d01ee 0x27e27886f1116e) (w 0x107c11283f10a6d 0x27a05ac79f0e86 0x216404c85c508c6 0x26bc07880f7016a))))) (q (q (q (q (w 0x1bc446087bb116a 0x27e278824700ca 0x12840b282930a6d 0x27c00040b588c2) (w 0x161428680b50006 0x2b2407b88b713de 0x1eec45a89af117e 0x19401d86f11182)) (q (w 0x250c27882470132 0x129204fc24700ca 0x1fd43d0874503f6 0x1942788c9d18da) (w 0x27bc46087bb048e 0x22d44d788b71366 0x403437888bd114e 0x19404f818908f6))) (q (q (w 0x23043dd82470132 0x2b2445a89af1366 0x143407b80f1117e 0x1bc445b89ef0b0a) (w 0x28ea04fc4f10076 0x2d64aa890f073e 0x27c4a1898d0db2 0x27e076824700ca)) (q (w 0x31741a086810775 0x88c0b886330d46 0x10542c185c481b7 0x26cc00180db0942) (w 0x2642ab88590ff6 0x325475c85850a1a 0x293c12380650f76 0x3ad445a89af14ba)))) (q (q (q (w 0x23043f380010446 0x1bc445b89ef013e 0x4042001c4f10076 0x11f40de81c7017a) (w 0xd1c757853708e6 0x264278813102da 0x22fc564876f0f1a 0x1943dd8c951d72)) (q (w 0x26bc52e8a4f048e 0x1f9c1118eb5116a 0x143400186f11182 0x293c64a8eb90b0a) (w 0x13c404f82231d6a 0x1f9c000824700ca 0x22dc4f788c10f76 0x1bc445a8a5d135e))) (q (q (w 0x2a047ee40038076 0x3254527873f0f3a 0x1eec4d78a5d1d6a 0x1bc446088b50fce) (w 0xc06f835b0446 0x91c03280ed0002 0xe2bb8bb08003 0xc2c5d987331209)) (q (w 0x25f449d894b0db2 0x4001824700ca 0x27bc5ad8ff68077 0xec7a386f1116e) (w 0xee000824700ca 0x128429b81251fc9 0x154c45a89af1d5a 0x143c00185810132))))))) (q (q (q (q (q (q (w 0x27bc5ad824709e2 0xec1ad86f1116e 0x70417040038002 0x3c7a04fc30510aa) (w 0x13c413d82c71fe6 0x1eec12380650132 0x2b2445a89af1182 0x27c1ad86f1117e)) (q (w 0xc09885c30a6e 0x26bc46087e7117e 0x2642a98511116a 0x27bc2878581048e) (w 0xec1ad86f1116e 0x1944a1800109e2 0x88c0b34003848e 0x9ec3e98369113e))) (q (q (w 0x14442ef85751d22 0x26bc56488a70a1e 0x22f43f387bb13de 0x230445b88b5117e) (w 0xd9437885bb0b6e 0x13c400180df06b6 0x412380650132 0xe36c87328003)) (q (w 0xad201dc12f1e11 0xe412c81e7065e 0x8741718d9d0a6e 0x3b41bf838d1436) (w 0x1d1462e8b370f76 0x16f42dd85b71e16 0x26cc45a89af1182 0x1c8204fc6eb116e)))) (q (q (q (w 0x198405ecc111712 0x3164d980c51276 0x61c29b82b71f51 0x1d1404d8bd9025e) (w 0x20b47568a1b102a 0x12947f089e28137 0x15547c186090c06 0x26c39040db935e)) (q (w 0x1d1425281eb0c12 0x23040d287bb105a 0x317445a8a5d135e 0x26e37588b71366) (w 0xa4c25286090d21 0x127425385c30a6e 0x31406d809b0942 0x91c04c8065013e))) (q (q (w 0x1eec07b80f101da 0x22d44d78c6f1182 0x456a88bd114e 0x317427889ef0a1a) (w 0x26e37588b71366 0x2cdc04fcf55071d 0x3c7c2fd89e30e0a 0x1406980d70a6e)) (q (w 0x26bc3ba87f901fa 0x3c2c23389ad1366 0xf941f588b7116a 0x16dc70586eb07da) (w 0x26403284f10b76 0x36e04d8001048e 0x37e6018c7504ad 0x14dc2508f1f1436))))) (q (q (q (q (w 0x182433684a51e12 0x3ef438e87210e0a 0x1eec12380650132 0x26bc63789b31182) (w 0xfb456a88b514ba 0x1bac45b89ef0a1a 0x27a0b2c00109e2 0x17ec4f181678e0a)) (q (w 0x3f400280d71e3e 0xec3ba87f90a6e 0x26bc756882d08ce 0x278c06b8eb88077) (w 0x3e0c3048603094a 0x1c6206bc9af0aaa 0x181c30487f702ce 0xa4c07e84a50ef2))) (q (q (w 0x12842e1853701a6 0x3140b280d70076 0x3b4123809900ca 0x23043dd80db0136) (w 0x26bc63789b3135a 0x14341f68ad5116a 0x13c437588b713de 0x24ea01dcbb10002)) (q (w 0x1984578409b9fce 0x1bc445b89b3135a 0x15dc2c2809b1e8e 0x19400086010ace) (w 0x31601d850b048e 0x2760f2809d0391 0x97405c80bf0391 0x324c04e8b6500c2)))) (q (q (q (w 0x1e6c1c7827d06c2 0x3ab43b687b10ff2 0x14dc2508fbf1e3e 0x13c400280d301aa) (w 0x1eec2c080990a9a 0x26bc4f788c1034a 0x1a8c45f8ac9116a 0x18440f5860b0bf6)) (q (w 0x22dc4d6850b0e2e 0x161404d8f470de2 0x180401d85670aee 0x276000824700ca) (w 0x1f3424e84a7051d 0x184404e80fd0ee6 0x31438b8c630c16 0x26b42c080990a9a))) (q (q (w 0x1bc445e88a7116e 0x15dc2c2809b1e8e 0x19400086010ace 0x27601d850b048e) (w 0x278c18380df14cd 0x297430687110cda 0x1a044cf40b98bf6 0x3f5c7e840c5843e)) (q (w 0x18240628a1b0e0a 0x3c7c2fd80b903d6 0x3ab43e981290a6e 0x159c04d8f470a9a) (w 0x29744d782470c02 0x1c4461c40b9800a 0x14dc06e8691018b 0x2e4250849d094e)))))) (q (q (q (q (q (w 0x23043dd85810132 0x22d44d789b3135a 0x14441f288bd114e 0x22dc4f784f1013a) (w 0x161404d8f470de2 0x180401d85670aee 0x2e6000824700ca 0x14dc7d484d90185)) (q (w 0x2f64252812f0c12 0x20543a2889f106e 0x3ab441687d30f9a 0x23043dd809909e2) (w 0x229c45a8a5d135e 0x26c7a386f1117a 0xfb412380650c02 0x250a06ac00107ca))) (q (q (w 0x14dc6758bd91f96 0x2e406a84a10b86 0x26bc2c080990a9a 0x14441f688b514ba) (w 0x22dc4f784f1013a 0x161404d8f470de2 0x180401d85670aee 0xee000824700ca)) (q (w 0xeec30183610e3d 0x17042aa88010c56 0x86c1118f1f1f7e 0xd6c0028eb505c2) (w 0x23043dd87e7116a 0x2b542878c6f1366 0x37ac45b89ef0a1a 0x128427880010076)))) (q (q (q (w 0x97204dc2470132 0xc0c1a381eb0c52 0x398411084a50072 0x26c07e8eb90eea) (w 0x14341f689df0a6e 0x91c03284f10a1e 0x23043dd87e706b6 0x22d44d788b713de)) (q (w 0x26e000803b1bd6 0x27650d83b31d59 0xf9404e81eb191d 0x86c11184a11e3e) (w 0x4ac75a82e10a6e 0x1f9c1ad84f1000a 0x22dc63789ad1182 0xec6f588b5135e))) (q (q (w 0x2642a685770002 0x37d40ca40b9848e 0x180c33680c50386 0x14dc34887450f76) (w 0x128424e84a9094e 0x13c425287451122 0x23043dd835b0132 0x22f445388b5135e)) (q (w 0x2e4123803b1bd6 0x41f283ed0136 0xd0434f871a818b 0x86c0f19011056e) (w 0x27c24e84a90b86 0x1fcc44887c1010e 0x2643a287670f2a 0x1dbc3dd87e706b6))))) (q (q (q (q (w 0x31bc4d989ad1182 0x91c0328577116e 0xf941f6809b0172 0x181c0e1860903d6) (w 0x46f588b5018a 0x3ab2043c4f10076 0xd1c250809d076a 0x21c09982210a6e)) (q (w 0xd6c27880c503d6 0x22dc63788c10fce 0xec6f588b5135e 0x26c2a685770002) (w 0x1842043c2470132 0x3164d6809f8cc2 0xec6f588b7010e 0x3f1c3b940d58002))) (q (q (w 0x644ef80fd0a6e 0x2e4043851101aa 0x264278809b0a9a 0x31bc4f7824700ca) (w 0x37ac45a89af116e 0x2d1a043c0010076 0x26e6fa87c10436 0xd6c301866d0386)) (q (w 0x37ac46087bb116a 0xd6c04d40b98e8a 0x1d146f588c10f76 0x1a6c1c6871e8137) (w 0x2e4806860d0136 0x23043dd835b094a 0x26bc45b89b3135a 0x20b204dcdeb116a)))) (q (q (q (w 0x31bc4d986091f06 0x3dc04d87450132 0x2b542868b6301e2 0x16146f588b713de) (w 0x42788247010e 0x161439040b98076 0x404415b83b681ab 0x12a406a818d0326)) (q (w 0x1f0410d80b9093a 0x1f9c1ad80990e8a 0x7ac460876f0f76 0x182445a86070386) (w 0x2d8c07880f70136 0x27bc286824715aa 0x26cc043858509e2 0x401d8deb116e))) (q (q (w 0x2e40cd8e608173 0x3c407b809b0c12 0x16145b18ad50a1a 0x27bc1ad84f1010e) (w 0xec6f588b71366 0xae45d8403b8002 0x21e01d824700ca 0x1e1204dc0ed1761)) (q (w 0x2e6002812b1f86 0x7ac7d482b714cd 0x2f6429b8303068e 0x4cc7308221094a) (w 0x1f4c40a80b90e8a 0xd6c2dd85b71e16 0x26bc46087bb0fce 0x2e66f588b514ba))))))))) (q (q (q (q (q (q (q (w 0x250c4cb87971819 0xfb405c8601048e 0x27bc56a850d07d6 0x46f584f1116e) (w 0x264032803b010e 0x1945dc4087848e 0x91c04385670c02 0x30844cb40b98002)) (q (w 0x2e44c280010c02 0x91c01d80870ace 0x46ee89408003 0x2e44c280990b6a) (w 0x19401d80870ace 0x192c22b4001848e 0x22dc4d980bc8077 0x3982032c6610dd6))) (q (q (w 0x1112043c2fd06b2 0x393204cc4a1093a 0x29a456a40b9810e 0x13c407689dd12ca) (w 0x2ec405ec0011262 0x35e4eb8eae81ab 0x27e46a08c491df5 0x112a06dc6eb117e)) (q (w 0xb1c0f0805b80b6 0x1c1c421879b1c9a 0x3cc07c801b193a 0x3c6000893081bf) (w 0x26fa07bc2e503c1 0xf6207ec8c10fce 0x363c5798a07078e 0xb7c56841659cfa)))) (q (q (q (w 0x250c07c80df121e 0x1cf406d85e302ca 0x16f42dd85b71d8a 0x3b4374852b0bba) (w 0x22fc56489b3131a 0x143400d88bd114e 0x265c37588b713de 0x36e27880d501e2)) (q (w 0x363c5e6837f10d5 0x264a06fc2050db2 0x9c43e08645044e 0x1d1471782190706) (w 0xd6417e8087156e 0xec41de82890402 0x1f9c4c683d11baa 0x59649188c10eb6))) (q (q (w 0x69c2d08d850129 0xbc450381750356 0x596491816505ee 0x127429b80350895) (w 0x1f0475682c70e8a 0xacc2aa87050cd2 0xdfc5bf871d0e42 0x3cc1b3890f02ca)) (q (w 0xf7c06f894301f2 0x36c4c289dd12ca 0x2b2428683dd0036 0x22fc4f789b3135e) (w 0x263437588b7116a 0x427880ed132e 0x3565d880f101aa 0x36e3ca80f70f81))))) (q (q (q (q (w 0xf0406fca0707a1 0x4fc101800e81e3 0xccc0ae832f061e 0x1b541d0809b01ef) (w 0x1d1204dc0011262 0x1fc7858481010e 0x2b54286896507d6 0x13c429588b713de)) (q (w 0x59607980fb01da 0xef424086251ea1 0x9da0b3cec512aa 0x3020b6cdd50402) (w 0xbdc1a188f50586 0x5b4239812505be 0x259403f865102b2 0x1da41ef847d00ce))) (q (q (w 0x1cfc3a184670ebe 0xd6417e80871c9a 0x27bc4c6850d02ce 0x22dc0b287e70ede) (w 0x243c1d386eb1182 0x3b407c80fb01e6 0x16f4000893109e2 0x26c4a185b70b76)) (q (w 0x19e5d8852b1d8a 0xf540d58379140d 0x243c1d385a314f6 0x1e5c076846501f2) (w 0x1c3473940c1930a 0xea45038a391cfa 0x1b541d08ff105da 0xf541df8a0682cb)))) (q (q (q (w 0x281c5b0416787b6 0x5c60b3839717e6 0x5944a18d9512aa 0x30428789ef116e) (w 0x24c40338797130a 0x19e06a800109e2 0x4fc0558e4f03ad 0x2e627880b88157)) (q (w 0xc7a06acc731c91 0x62638e81878d3e 0x19e20c9c4170a6d 0x6bc398808b011a) (w 0xa1c048800e811b 0x6bc0d5817502e6 0x65609981928123 0x22cc1da83890139))) (q (q (w 0x1f9c1ac80b9137e 0x27623386eb1182 0x1d14170816f10a9 0x2e41918511003a) (w 0x13c41ac808705fa 0x23043ad87e7117e 0x2e63c388b713de 0xa1a048c39b0121)) (q (w 0x6bc0d5808b02ea 0x31d450d416f8736 0x217c72685108337 0x153475685c508f2) (w 0x7063ce81f8834b 0x113422280390349 0x2b2445b89ef0132 0x4bc0c941a5917e)))))) (q (q (q (q (q (w 0x1cfc1c481c08327 0xf941f38e5b13ea 0x1d6c1ac81a50a16 0x3ab424e8d951182) (w 0x2720d2c5810a9a 0x2762c0854d0b86 0xcbc4e581fd19e1 0xe7c4d0811114f2)) (q (w 0x161448780011262 0x25544a1830b00ce 0x5d45bf8d6c8383 0x75c0e982310096) (w 0xef40a08f510932 0x25542da89231d5a 0x72653c8160838f 0x72e4b28d8500fe))) (q (q (w 0x10340f1ce4b1325 0x1d1409485371d5e 0x64c21d83e71192 0xb2428841e589e2) (w 0x27bc4d781e50326 0x72c37588b7116a 0x13c40e385c31122 0x160400089310a9a)) (q (w 0x19c2c2890f0aee 0x22da0c9c1c112aa 0x23240f386eb018a 0x27746c7832f131a) (w 0x2592062c111073e 0x4ac0d281c19c3a 0x26bc2508537024a 0x21c04e88b51d5a)))) (q (q (q (w 0x13c406289431b2a 0x160400089310a9a 0x19c2c2890f0aee 0x5d406f409d8326) (w 0x50448781d3074e 0x16f47628579077a 0x3164aa85b50a56 0x2554062879702e1)) (q (w 0x265c000893100ce 0x81404640c5813a 0xeac199832f0d7e 0x44407b408d8daa) (w 0x2e44a186d50756 0x3a44375890f1e16 0x16ec76285790aea 0x19c2a6852b0b7a))) (q (q (w 0x2744cb80011262 0x1e5c0b240b9818a 0x2e444940c5930a 0x19c2b3809d132e) (w 0xdc45d840678b6a 0x2e6081815c813b 0x254a06fc17305ad 0x2eec29940f79fd2)) (q (w 0x3c1c381882e8327 0xb1c448850c834b 0x18820e3c4f1081e 0x2d520e5c26704c2) (w 0x15dc70c41e580ce 0x292c2bc809c83d7 0x15e4487409d9286 0x248c04d8e0703f7))))) (q (q (q (q (w 0x7ac4cb809d0262 0x19c4c281e5024a 0x38d4464409b9286 0x1bc26a844d001e) (w 0x56447a805900ee 0x243a04ec43b1b6e 0x27407681111766 0x70437588bf1592)) (q (w 0x3144cb8b55024a 0x19c4a1809b0bba 0x3bca04dc0011262 0x15e4487810f0206) (w 0x4940ae80ed1762 0x24c4033898516aa 0x26b4578409d8002 0x337445b8f0511aa))) (q (q (w 0x263446486eb0cc2 0x103420a89931c96 0x10ec000893109e2 0x31627889550326) (w 0x22440e380bd0349 0x21c17e80fb0e8a 0x103c45b89ef0256 0x365445a89af0a66)) (q (w 0x4940e084f1018a 0x24c4033809b16aa 0x15bc16340bd8002 0x14cc05e85110a1e) (w 0x22dc45a89ef135e 0x13c40628d950256 0x26c5aa81250382 0x2f6000893100ce)))) (q (q (q (w 0x3160b383c917e5 0x7414883e51dd5 0x27bc4fa83210a22 0x4ac46088b70eb6) (w 0xd6417e8d95010e 0x1e5c06080c512aa 0x4940e080bd132e 0x26c04e85dd16aa)) (q (w 0x4498806709e2 0x19e34086968003 0x26e1cd8b9f050d 0x3ad417082bd0459) (w 0x25435f8a0c813b 0x6bc199808d03fa 0x2364d086d5065e 0x6ac05ec17501e1))) (q (q (w 0x3161e882f10183 0xf4424982f70129 0x2f41e080c1034e 0x3c639c81648183) (w 0x37a0b2c06f10e9 0x8e413240df8272 0x3d441e881590462 0xf020bac3c50282)) (q (w 0x64e1ea83db05e2 0xe941cb8a0717d1 0x70639c81a58326 0x281c119806f04dd) (w 0x7961f38f0c838f 0x105c29b80350891 0x22fc56488b5135e 0x172c2e8846e806b))))))) (q (q (q (q (q (q (w 0x87614a831e83d7 0x3cc07d87451121 0x20b2119c5110a1a 0x11d422242598f56) (w 0x9961768b7e84c3 0x2eaa0b3c1671742 0x99e5fa85850716 0x305213dcb8d0c75)) (q (w 0x2e3213ec0130036 0x280454c428f85b2 0x399c579429b95aa 0xade2fc863c856b) (w 0x336215cc0011329 0x36f45808af3109a 0xaee36786e10616 0x3a15ac30b0569))) (q (q (w 0x3840a282b51006 0xaee15c86e10576 0xad467881fd097d 0xc2c15c86e10576) (w 0x26e414788ae856b 0xd4c361834d0c92 0xad44a142bb8dc2 0xb0e3248d5c856b)) (q (w 0x34da163c2011465 0x35c56a42c98262 0xeac44240d789e2 0x2d9c519828685af) (w 0x9dc1658aa31c7a 0x4ac0f242e584e6 0xc1e0888cb285cf 0xa6c420869b1ed1)))) (q (q (q (w 0x243c2c2866115aa 0x265c4b284f107ca 0x30a437d429b860e 0x60c088816304da) (w 0xf041ea43078d9e 0x265c5c58964867b 0xae414d81e7060e 0xc1e03b8ea08537)) (q (w 0x2a4a19fc2051319 0x2f34310861d055a 0x81432786cf1b1e 0x39ec30e42ad931a) (w 0x193c59f86b50c42 0x4543678505131a 0xcfc15c829b055a 0x1d14785429b8536))) (q (q (w 0xcfe205845e855b 0xb2c74680550489 0x194c73f8273066a 0x288c36e86b900fe) (w 0x12b419f43658d9e 0x10e219fccbb08d2 0x32ec19f83679e3a 0x213c19fc3650406)) (q (w 0x288c03f86b50dba 0x14ac282829b0ca6 0xa6e15c86cf056a 0xd964588bd10e51) (w 0x3a94305868b0889 0x259446485fb082a 0x2974411829f1dea 0x159c287883b1082))))) (q (q (q (q (w 0x1cd468686b306ca 0x281c1ed436d89e2 0xe8439b8331061a 0x16dc17343718d9e) (w 0x26644cd8eaf088a 0x6562788195082a 0xb9e15c8e550535 0x362c48a87370679)) (q (w 0xcf647f895b0af2 0xdce2788d6b1de9 0x34341b9833d1289 0x3b4088832b06da) (w 0x79c36784f105ce 0xae414d837103fa 0xb92173c98d056a 0x38d418382e5840a))) (q (q (w 0xa6c15c82e70c9e 0x2cbc172833e85cf 0xa6c173865300fe 0xae415a852b0a0a) (w 0x13443308af88537 0xb9636e8e02856b 0x188430e802f1cf5 0x1a041138630805f)) (q (w 0xc1e3338f2a85cf 0xf6a195c6491115 0x193c445433d854a 0xa6e14d8942867f) (w 0x2d021b6ca470a19 0x14341b68a530d36 0x1cdc16143718cc2 0xde6646850c86e7)))) (q (q (q (w 0x2a821c7ce851db9 0x22e4711439b880e 0xdb61f2836c876f 0xf021f5c42908dd) (w 0xfb639583d50ce6 0x211c42489ef1c35 0x17ec1f284f11d5e 0x144418c860e87e3)) (q (w 0xc664f789ad105e 0x10e221ec40d0a65 0x10e622d845f095a 0x29d215dc2390575) (w 0x241c6c2815d1a8e 0x2a7221fc0ed01f2 0x2ef42994443882e 0x118e00e8a6488af))) (q (q (w 0x119635486b50c41 0x91223ac81f15ed 0xb2e13b82730596 0x3b44118b3502b1) (w 0x13c47578b9b1096 0x208c0ca4493882a 0x65641d8841135e 0x6aa24ecb450571)) (q (w 0x1d42062c0c5039a 0x193c43d41cd8bfe 0x13661f28370897f 0xd142a8c2bd18a9) (w 0x81c0e682ca8aab 0x2bbc4cc41cd8d96 0x2ac4119455789a2 0x16ec2db853103ca)))))) (q (q (q (q (q (w 0xbdc622423389e2 0x23fc00788e700ee 0x135c0a2813b13ba 0x3b407c84c309a2) (w 0x5047628b7d1346 0x15c62bb852b024a 0x5341a883131a79 0x14ac2de8ec5077a)) (q (w 0x264a2c1c6e10672 0x15dc27885570576 0x16264ee89648577 0x194c6fb45c581da) (w 0x179420684c312ca 0x27bc4d788630a66 0xaec2e2850f1076 0x12742bb82b909e2))) (q (q (w 0xae414d85710b06 0x193c0e642bb893a 0x10346ba8aec839b 0x194c4ee8e8d01da) (w 0x263433083711192 0x4e40078077039a 0x14ac2828ec5027e 0x736092857709e2)) (q (w 0x268c07684d10b11 0x4942bb81cd16fa 0x7843cc8a66839b 0xae415d81cc86e3) (w 0x2ca40074571893a 0x594487807705b6 0x3b407c81591b6e 0x278c389832485b7)))) (q (q (q (w 0x199c30e901d03ce 0x229c29b86910cbe 0x20ec420875b135e 0x19f416d850f108a) (w 0x261c3658d610bfe 0x1364249898d1326 0x15dc14d84f109a2 0x8ce099823285b7)) (q (w 0x259426882db0256 0x3b144aa82fd1c3a 0xa6c29585b50b6e 0x1a441ee8d6685b7) (w 0x27bc453867d0a1a 0x264c43188671ac2 0x13642ab85e5131a 0xb6c70e896509a2))) (q (q (w 0x12742bb82b909e2 0x44f382bb0ae2 0x35c388860a8577 0x26b42fd83e507e2) (w 0x35e2788eaf1092 0xb6e28789f10bc9 0xc9632786cb1d2d 0x12766b98d5f171d)) (q (w 0x25922b8c0f919fd 0x994568458393d2 0xcac4c241938326 0x12722c4c99304cb) (w 0x35c092866107ca 0x16242fd84f1082a 0xae415d858281af 0x35e15c829b01ae))))) (q (q (q (q (w 0x35c24ec57709b1 0x1eac78540d789e2 0xaec06b858289b3 0x222c4c240d78572) (w 0x17164f4895c8b13 0x17142e8c64f0dfd 0x1624327898c8b8b 0x26322fcc0d70572)) (q (w 0x8cc24945fd81ae 0x155c0ca850f01e6 0x3bb477a84d1039a 0x193c36583250dee) (w 0xaec14d84f10bfa 0x17142fc85770572 0x265c06b82b90576 0x107c20d8a9c81af))) (q (q (w 0x73611487de832b 0x35c114c70f13cd 0x3d740fc40d78002 0x163c2cf846e8467) (w 0xe9c1768a388577 0xa4413f441f94f6 0x253c67b897e8927 0x17e62668fb88b8b)) (q (w 0x171636482c30b89 0xde22feca1f13d5 0x212438089ef135a 0xf942788eaf07e2) (w 0x1c041bc43f18bf6 0xc664f789ad0632 0x2f6c4e986810455 0x17ec1f88319110e)))) (q (q (q (w 0x3ec20a84f107ca 0xc96192843e8457 0x221c57b868b13a5 0x17ec6b98319103e) (w 0x3e4487437987ca 0xd941bc85a3087f 0x25943278415131a 0x34344f486b30dfe)) (q (w 0x180e36484f1130a 0xcfe4a6833f1295 0x1b24123822b064a 0x3434370833e8457) (w 0x1054278822b06f2 0x8ae36485fd0b8a 0xc662fd83e50631 0x266406a84cb09b1))) (q (w 0x207c4248887088a 0x17ec1f883e50632 0x35c14d824709e2 0x193c4c9898d082a) (w 0x8ac36482c31dda 0x27aa06ac29b01ae 0x35606b80d502e2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(1,125906229543069),(3,220453289377796),(15,62871669684270893469147278),(19,8154397711225463095432),(23,604184865318429938479321612437),(26,13909236889829459394567),(29,8523332621290513662121),(37,927845989125062799),(38,1035923583082487951),(45,12101424440460527673351),(50,6678387956155306254428),(51,1657381293090275375),(65,47189460025189667374672626098035130385),(67,113945723002602888676941831),(70,76472675504793974593527956),(72,76472675441731484377055366),(76,1477232909882040388),(77,76472675441738631336927380),(78,6288274916705936020898976387719174),(79,1603350193599184932),(85,67103426701360601070977159),(86,792726454291046533),(87,6247130727656345772875136406437892),(88,113260906135695),(90,1098977824813269020),(91,1825632288867770111421064421892102),(92,10537320595),(94,6936750483770103275675),(96,56825859963044686034272388),(97,111234678907652679683129385),(98,66497856815772078137598100),(100,1121513419298078868),(106,9335173990518820085814),(107,141298586280021),(109,119685796184861411815702556),(111,8191345248066774139027),(113,7010478902823754031246),(115,633901773896676369315980345541),(116,116010960257179),(120,139103321890985),(123,9297839136966555172918),(126,113944468511401592092008479),(132,1098981675319402643),(134,1026937826452086931),(141,486428896494166033),(166,100616656642183),(178,92919404068999),(179,140749770662045),(180,99134869016251544799338533),(182,70126146993207749419196552),(183,76472675441731484377055377),(184,140754468397225),(186,846777346602295444),(195,11363748325148357730340),(196,940927521757099717952000139300),(197,12617964804669589348371),(201,140748831056029),(202,31133160660864922755940356),(204,1013430327111630998),(205,7261357684284088510634955830075436),(209,8302016736099256836246),(210,140754468282527),(223,87421308944516),(224,139103321792671),(225,15237573608719084118071),(227,837765749301084295),(228,9127886902),(229,73752924623199418436624551),(230,255033179546521786635035754500),(241,1031433178601300070),(242,27203967239142594794635270),(245,123710025072799),(253,85768417288277),(270,93091309770781282659614765),(276,17249050744),(279,1107986125593870468),(281,30225285519868054475153412),(286,127005875388591),(294,17248821368),(300,162184005533772),(304,12101482989454908506180),(305,14295670953),(306,136904701190240),(307,37783433354946641343717405),(317,74357498236005667568992422),(318,1477234008990588933),(319,4575067281746162974748),(327,16040648895),(329,1992383480595245744132),(331,10773389486384832880644),(333,92914571714612),(335,3481957),(336,110510717608068),(342,29319956398883712532529156),(343,1067474069576982676),(346,37782658546666145734770756),(347,9076843046385531273315),(348,16643711061),(349,139103322218702),(351,12101501001654193168391),(353,1153058410180960425),(355,9335097462319832473769),(356,12618009843415648755743),(357,70126183859670450447646854),(361,999899734335545494),(363,139100368961693),(365,29319919527918515348176916),(366,140749636362385),(368,11437373172956122243091),(370,136905574113449),(371,1612345298024587311),(387,4612176960270029504558),(388,16980090908),(395,12101455965657785245703),(405,136904701649065),(406,14020088513048594579485),(407,103366241058964),(411,140754468380820),(413,15237452002731642806327),(414,140749300932773),(420,13490167941),(421,1031423832416747653),(422,104465886920854),(423,1108020211259728038),(426,968378385771700374),(434,77380587633871626778190044),(435,1035945575865442440),(436,67963069564367755959463214519935090694),(438,32644723813301223768604745),(439,1139514621653581852),(440,17531121683043431871643664),(441,1139547611298848937),(442,6288235297788053273067978110517266),(443,981888634763567250),(455,911154699474099272590018265092),(458,140748159950993),(461,5111771404985539376773186914418820),(465,77379554269379043970416786),(468,1153060604975915181),(470,81372182396980),(475,963878634367729797),(476,174826577117214),(478,12818235422),(480,12819202207),(484,140749770711190),(501,981896882443313287),(502,77380587633871626844995743),(508,100067638190121),(527,9445872510600199086237),(535,8560329692229227577479),(540,70126184003803232857030790),(542,1540340480276619346),(543,85767611654165),(545,222855504085979456873701720068),(555,846808416714372036371707215942),(561,1032467684651535479699652378629),(562,1112516666678870180),(563,224306412503116),(570,15348145979623324852294),(576,7895873071065839951926),(584,633901773896676366566664143020),(585,4575067281746162917404),(586,8744783632612264747156),(590,4612140935321771196489),(594,846840450591954385373912924167),(597,124825649582289029129879566),(603,1076477972109123718),(607,136905708314793),(656,120960574849172),(660,9445872501804441968788),(669,1228933),(673,122060220711062),(676,1013428127551529110),(680,283760314582097950),(681,1531276106215890964),(682,6287702976015152821523105821474838),(683,31133418946815949248544841),(684,126035018123768025208995866),(688,1008928926440472731),(689,122060220833975),(696,37782658546659548329320477),(705,140754199846984),(708,16712007776),(726,1135030266232471708),(728,1711436586065633340),(729,3088737),(739,3505286745255513260062),(744,140754200338601),(747,8560320698775009566884),(760,1013431976714674377),(764,307038147393944825487071715356),(769,5192923331456573765380719256444981),(777,5192923331761572835453108523466949),(783,1062977070777794724),(795,8597151127729539006632),(811,5030607103040279582918875752235140),(838,7261835529744121306507266079662116),(842,911213333409548403565616504840),(851,1945622115810689074),(867,636377653827673173427274530994),(894,75264709141079201391853767),(895,17181909224),(900,1139514621787815964),(913,86321663099012),(919,1153060608667254972),(927,213856219611140),(928,3481897),(929,216055242866692),(930,218254266122244),(931,37782732347130698258620457),(933,222652312633348),(935,224851335888900),(937,126035128795207673676472340),(938,1121523314164293729),(939,255044061059611542803102113814),(940,1121526065091354820),(941,3547445),(942,113944653082425120482689044),(945,3252489),(949,98967322140813),(952,216057927548972),(954,3252501),(960,139104663568468),(964,12282224788),(966,3547421),(967,1116992775226073129),(971,17249050720),(979,3350821),(981,3252519),(984,3350823),(987,16712114228),(989,3547433),(990,128452426897000134244352014),(991,126941269622481847775969294),(992,217707194990636),(994,9445872513900344090685),(995,224854020571180),(996,126035017979635242799374362),(997,30829748429675369062522886),(998,213861052039244),(999,216060075294796),(1000,220458121805900),(1001,222657145061452),(1003,13422567505),(1004,1026930674592751688),(1008,8412616116498780954676),(1010,255041945254959779763485720598),(1011,3547447),(1012,124826092304153396034289690),(1013,218259904036963),(1014,224307217989731),(1018,217707195015209),(1020,3350845),(1025,1121499673590669445),(1028,3252549),(1029,3763586205431351590988),(1032,216060880781411),(1034,3252551),(1040,140750240473255),(1041,3481929),(1042,2695289),(1044,1040435979809554582),(1045,222108194734179),(1046,217709342736460),(1047,1878068121400131634),(1054,139101040255119),(1055,2474681780119004701627357191184404),(1062,12819292332),(1064,8486470663287281696936),(1066,1062178850868946647605405974547),(1070,881506399244252696448139075604),(1076,23690420280),(1079,63144577348982349201706715860737368114),(1080,13134568224770857803817),(1081,126034243243405744561102889),(1083,6247130727656345772875137815838726),(1086,16711999717),(1087,1040435979809603759),(1092,140753394696365),(1093,16712007905),(1094,2941239),(1096,1783494178157273166),(1098,10921089515574551453734),(1102,73752887527039391577047177),(1106,207265190248496),(1107,3481969),(1108,4612140914978859687977),(1110,140750106124433),(1111,8560329705973257527465),(1112,77380587633871626778149068),(1113,544968543952085012),(1116,963870386419851397),(1117,3121529),(1121,14295408774),(1122,119998505593084561550655492),(1124,125357748035653),(1125,9002835366219214913669),(1126,1139511323186765957),(1128,29319919505397767626555414),(1129,7932991765037983121540),(1134,990909028157669508),(1136,711654512695975969),(1174,1108007568553975958),(1228,12618036868861838114889),(1229,12618036870511105556559),(1230,80274080735366),(1234,779213455781740692),(1235,114860497212369227316109380),(1236,4612140935321771122724),(1237,13490077833),(1238,3416421),(1239,3383639),(1240,3383607),(1241,3416445),(1242,1589839396126556220),(1243,37783433354953239219109968),(1245,1540282755446104086),(1246,11437260579666835972118),(1247,93694961032856553415680031),(1248,12544348973408069525524),(1249,12147925126),(1250,87421309042820),(1251,10671546500),(1252,12617964806318856790047),(1253,135802303979668),(1254,959382182841196677),(1255,4612235516961729675312),(1256,9445872512251077689564),(1257,1612349146651205702),(1258,9003002016998419103892),(1260,9445854496202763501692),(1261,17249017980),(1262,13490266260),(1264,4612235524108555092024),(1265,1860053722890649650),(1266,1391681012522254396),(1267,17247993976),(1268,140754200109225),(1270,13134536690778379984932),(1271,3416405),(1273,73753182891143743537709225),(1274,11363739315200122454036),(1275,74357498236005668642955430),(1276,3514721),(1277,968378385771675798),(1278,1040449725517078678),(1279,139104933036257),(1281,9003024534998502449353),(1282,81919253839900),(1283,12483698857),(1284,11437233557518980341775),(1285,990909029768831124),(1287,16712130646),(1288,819737051435286580),(1289,136905574121655),(1290,1121530461124223145),(1291,139104663273524),(1292,9999908916),(1293,3320765255823988736044),(1294,140754200461527),(1295,140754200461495),(1296,89464237146016167670128678),(1297,1121531563521679529),(1298,968384434159108228),(1299,563016480049487932),(1301,5192923331761572835450359744471250),(1302,20737630264),(1303,4464364297656971067412),(1304,1121517267924459668),(1305,9335097462319832473764),(1306,544965795038658580),(1307,1603336997244919844),(1308,77380587606836832189685934),(1309,1098981675453816980),(1310,1044947826982305928),(1311,105015844151461),(1312,3416373),(1313,348491185633614271532824725550986867015700),(1314,210474592166826171374978236436),(1316,30528992889958886600376340),(1318,855784546259771542),(1320,9003002016999425859732),(1321,3514709),(1322,1153060607592603709),(1323,3449209),(1324,4464526443738177142804),(1325,1013428126947205270),(1326,3383655),(1327,15237474523479968129046),(1328,116010759012502),(1329,1107986124788383795),(1331,222105241501740),(1332,2793593),(1333,1044934630963486856),(1334,118207634522244),(1335,14429642884),(1336,12147990664),(1337,968374537145335958),(1338,100615448477828),(1339,12282159236),(1340,10134519862),(1341,140754468339869),(1342,10921224668094130421801),(1343,110510986133649),(1344,1212425),(1345,13490110609),(1346,136905708339413),(1347,10537312390),(1348,136904701550793),(1349,148569731631300315981952614408),(1350,10537205893),(1351,110513200799895),(1352,1697908742404227094),(1354,11363568181163262910484),(1355,3449161),(1356,1711436586065633372),(1357,255044968012293734397047472136),(1358,3320765255821304053764),(1359,9003042535651304448173),(1360,76171329691790631067287748),(1362,37783433305410893599178784),(1363,11363464596172743024676),(1364,37782953658532082641051652),(1365,1878069770868719652),(1366,1121496924677243028),(1367,2793801),(1369,1139531116677685405),(1370,76473561146694288360972484),(1371,11437260579666835972134),(1372,544994933439070225),(1373,1603340847750471748),(1374,15385147562959034818628),(1375,1914089222039158820),(1376,12544222866021097578525),(1377,1026920778988101686),(1378,1540282755446382662),(1379,215426352397754669868924583958),(1380,3514697),(1381,2695465),(1382,198092471764665209255799078920),(1383,105016045330589),(1384,140749300818077),(1385,1585320401456848913),(1386,12544240884268099321929),(1387,8412616117598292582454),(1389,1098981675453816996),(1390,15975132595802635288584),(1391,1477234008990990344),(1392,4612068855185597153309),(1393,1711436586065240109),(1394,1477234008990990404),(1395,886458763679633921591971536934),(1396,37783433354950489835978772),(1397,114860497212369227316109332),(1400,114861087508179586625601596),(1401,12685058222),(1402,15385147560759206117436),(1403,12101519022650443767878),(1405,126033652947593186630729748),(1406,2924841),(1407,64986515114354796263473287),(1409,109960827248721),(1410,8117414155483744444549),(1411,554659404806732915323031355528),(1412,1121500773102272671),(1413,12544222866021097775172),(1414,93089354384378223936118804),(1415,1585389670891225120),(1416,6715317457704702353462),(1417,11437233557519181594646),(1418,1049447026616762533),(1419,8560320698775009263749),(1420,9002898420463094104198),(1421,10067542025),(1422,89464237146016167200342024),(1423,8117414156583860076691),(1424,1711436584052031539),(1425,126035128763682476284878877),(1426,1031445275242299525),(1429,544987237797478422),(1430,9933226007),(1431,139104932913353),(1432,139102516822173),(1433,1114135),(1436,1873545279245434902),(1437,9731907624),(1438,9932439568),(1439,136905708339381),(1441,120960573808661),(1442,17249017952),(1444,1098996520874180756),(1445,9076843046387410083975),(1446,136905574113481),(1447,1603340847750209572),(1448,881506399244252696448139034644),(1449,1026918033095172228),(1451,1612349146651058246),(1452,140750240522385),(1453,12544348967910376710164),(1454,9445872513349582291125),(1455,140750106321041),(1458,12101424440460393652241),(1459,124807187701924),(1460,140754200477909),(1461,136904701649109),(1462,1121523316177813670),(1463,136904298913973),(1464,9076694401208206639236),(1465,1040455223679312073),(1466,1108003719121903763),(1467,118210789040275),(1468,107606942186582415551791124),(1469,117112149426308),(1470,3468402264857574031380),(1471,12685000861),(1472,9003074083391569174565),(1473,139103321907345),(1474,9003038032051945513128),(1475,103366240837765),(1478,16040648878),(1480,8117414164280978415764),(1481,15237474527328594370598),(1482,117112082825397),(1483,9003002017000365129797),(1484,1040432131183132807),(1485,31133234447846165530722324),(1486,134152566751365),(1488,140749770719389),(1489,45640750134110435691536404),(1490,544989986912116756),(1491,1153060607928934601),(1492,3481959),(1494,860283745827127432),(1498,819750800968704151),(1499,54708505568571483967103049),(1503,77380587570812985120686244),(1504,5030646720144626139966433471561894),(1505,6936813541312853033118),(1506,9664077865),(1507,8560329696077853819015),(1508,963849490866249769),(1509,1477220814515478536),(1510,124806717800596),(1511,118211795779765),(1513,3121273),(1514,17180385341),(1515,954842291477291049),(1517,13208332683068834390054),(1518,959377233696587923),(1519,136904298651829),(1520,1134986279256465449),(1521,792725353370058887),(1522,900799095143538729),(1523,1026899886588960809),(1524,140749300924575),(1525,1121500773102297223),(1526,1139534415078768788),(1527,9297978755151536250903),(1528,9261364533069014925476),(1529,16980091054),(1530,12544348966810663952413),(1531,9002970490149545255045),(1532,1098995421160833157),(1533,16577634437),(1534,100616455315606),(1535,1098981675319574661),(1536,8486322015906839584791),(1537,2089311044680134223620899460161575),(1538,7896021713497137275014),(1539,125355601207437),(1540,1121500773102297238),(1541,136904768676053),(1542,1153060608130064552),(1543,1026941673467609245),(1544,15385147566807594008612),(1545,3136320334185749331972),(1546,1477234008990973960),(1547,126037453485803870320500804),(1548,9445872512250003554485),(1549,9076766473646993752159),(1550,140754200223957),(1551,31131979875570177766735876),(1553,12483698833),(1554,224306882363473),(1555,1130538760830238870),(1557,12986944727088862855199),(1558,37480722248671019093557292),(1560,118209782390943),(1561,4464364293807875080200),(1562,1531277205727518788),(1565,10921089515574551453732),(1566,13208332681418425950249),(1567,7674777890300112208007),(1568,1139527817807634633),(1569,990909030104211589),(1571,93693817303195486557224967),(1572,1585320400853245984),(1573,1603350193733673028),(1575,1135043460573135024),(1576,15385147562959034818596),(1577,283758665448914974),(1578,283760314716356638),(1579,66498779337645890406162580),(1580,968387732626989206),(1581,1711436584052031547),(1582,1711436584052023325),(1583,12544812900794873061458),(1584,1153024870512427038),(1585,13134568224769045602309),(1586,1040453574143418569),(1587,25390246441303524251942918),(1588,11437233557518913232918),(1589,93693817303195487094300710),(1592,114861087508179586625798212),(1593,1612345298024325127),(1595,4464598511229094789156),(1597,139100503318676),(1598,11953868506667541897220),(1600,1603340847884836932),(1602,139100503318692),(1604,28110329535436439895031814),(1605,9076870067985376272585),(1608,12101501004952929615880),(1610,10920724715757725982725),(1611,1040449725718405270),(1612,544979540276445192),(1613,4464607518428148318264),(1615,1711436584052285500),(1616,968389382095954055),(1618,255046175978743031858834210824),(1619,8560329699926614810760),(1620,73752887671172173986431108),(1621,111234678907652679548665902),(1622,1657393389127729200),(1623,9297978721614351212598),(1624,12987070831177568526409),(1626,9445687828371732676624),(1627,981902929958609095),(1628,1711436585126035547),(1630,609136625549358428175966994566),(1631,70125962606845551457730696),(1632,1044949476249747589),(1633,70126110207823587592184006),(1634,1711471770639106140),(1635,29319919527918515347783700),(1636,76473782561661418051313829),(1637,7674750867053080666247),(1638,1040453574142902404),(1639,16040730798),(1640,106397573627092320303743008),(1641,13134644785966536564809),(1642,93695551301644764265496583),(1643,12986944721041146249247),(1645,1711498163213279324),(1647,2891897),(1648,7895918098815776423968),(1649,981886983952621719),(1650,4612231009513811410980),(1651,1098995419684708530),(1652,1139546511787073717),(1653,1992383480595044417540),(1654,1153045214564835529),(1655,1139534415615606988),(1656,1107986125593870486),(1657,13490364549),(1658,139103321890964),(1659,139104932864183),(1660,1139534415078654100),(1661,64080447947945132453707920),(1662,9003038028203050729620),(1664,14429905044),(1665,12101519022649973981192),(1666,1035941177416278153),(1667,609136020865038158979241525385),(1668,136904768659639),(1669,29319919527919614859411478),(1670,16980582646),(1671,544988887534665760),(1672,4612231007314922176541),(1673,1697910392141512736),(1674,544988887534608416),(1675,12147892357),(1676,10537279621),(1677,7010550965365929853073),(1678,14610226678178284904519),(1679,118210789040294),(1680,1657384043010195473),(1681,136905708314825),(1682,255044968012293734397047472150),(1683,9187514494832574906515),(1684,13490184327),(1685,10671497351),(1686,1612345298024783945),(1687,99515802632324),(1688,4464548966684317450269),(1689,14429520007),(1690,14429593735),(1693,14429888659),(1694,10067525766),(1695,13355892871),(1696,544988887400448032),(1697,109411474505863),(1698,118207433212039),(1699,1212551),(1700,9933308036),(1701,13221658757),(1702,14429708436),(1703,30225949719762040749342724),(1704,8412674664949647474820),(1705,73752887527039391577047172),(1706,1585320401322614801),(1707,76473782561666368001245357),(1708,544988887534764112),(1709,959370086871089300),(1713,2535556245424471096730552237522982),(1714,86321730297989),(1716,1108003720128938134),(1717,31133566480230643780583444),(1718,104466222629009),(1719,1031445275242807497),(1723,968391031162069127),(1724,1603340847884836900),(1725,29319919527921814218211350),(1726,1153024870847832212),(1727,3088695),(1728,1098999269653364869),(1729,1121517267790217349),(1730,11342684293),(1731,12580949705037439189012),(1732,29319845718422569682706454),(1733,29319845718422571293335581),(1734,67103500524395383366008980),(1735,1031427680908943508),(1736,93090424327065744601137181),(1737,27918278712),(1738,206716306645045),(1739,1040449725517054102),(1740,70126147096801536703266948),(1741,940903648719280235538843410492),(1744,110512261218452),(1745,604186376475677435718452682900),(1746,1031441426750709908),(1747,9335178530960543547549),(1748,267425577478401475182107869220),(1749,1153045214564835473),(1750,2924853),(1751,1108003719927685270),(1752,1121518367436087446),(1753,140754468937943),(1754,16980582615),(1755,92918800089233),(1756,1098995421161300116),(1757,11342610565),(1758,1121499673456427156),(1759,1013427027905642644),(1760,1108007568553951367),(1761,130307430326444),(1762,1121518367436087431),(1763,1108003719927357575),(1764,11342610567),(1765,11342626951),(1766,140752589652175),(1767,544969643463712790),(1768,139102651064477),(1769,13490110599),(1770,103365905580191),(1771,93091900341310668878880788),(1772,92918800089223),(1773,140754468642997),(1774,139103322226908),(1775,1153060607928934588),(1776,15385134050509878386741),(1777,11363464596172743024660),(1778,1031445275242733716),(1779,1031445275242733749),(1780,118209647952019),(1782,1098999269652856979),(1783,1153049059701104804),(1784,1044928033289470087),(1785,125908377215123),(1788,1153060607123661005),(1789,936859236700815493),(1790,136904298799273),(1791,136904298799161),(1792,140754200477877),(1794,127008023060627),(1796,7933032307332180639879),(1798,120958427046042),(1799,11437661400033671921702),(1800,120960709206197),(1801,14429905032),(1802,1108007568822427798),(1803,13490380935),(1806,13490266262),(1807,1139534415078768836),(1808,117110136520868),(1810,118209782030471),(1811,1008928925903593630),(1812,118209782136967),(1813,136904701649097),(1814,1613957),(1815,51177306227249357905139280328783970310),(1816,140754200207543),(1817,136904567234743),(1819,30829748465705265861550086),(1821,124825059254940277282226198),(1823,1040435979809603750),(1824,125359158239381),(1825,255046176864326375480163336233),(1827,604186074354943536044875022504),(1829,1040457421293019305),(1830,1842018980395655174),(1832,123709689569481),(1833,135803981824147),(1835,14020088513049064284205),(1836,12986944728737324982289),(1838,3456751633175545934907302571680848547242196996),(1839,126035128795205474451865645),(1840,113944468601473584639393799),(1842,125906229543045),(1843,1107986125593895081),(1844,13134644787066249322537),(1845,13134536697925339783204),(1846,19932323896),(1847,117111478722729),(1848,1098994319703179412),(1850,1031442526463664276),(1851,153388382371921),(1852,140754200223925),(1854,125906632220841),(1858,202315508604967),(1859,17181311037),(1860,1477255999693332548),(1861,1121499673456427141),(1862,70126110207819738898407560),(1863,4464566959640202780692),(1864,1837521980522930254),(1865,71951727107388315742225064403753312294),(1866,93091014604860055328292869),(1868,250093509127236798688449036308),(1869,37782326446705681365180436),(1870,11437256077716543168550),(1871,604185166959516967586600624276),(1872,92918531563652),(1873,13208364209366475923529),(1875,62644818754065449564296782821318008902),(1876,10846928735012546469897),(1879,12618036865013211799574),(1882,11437373169657520111635),(1883,1648378493358686247),(1887,1032535084037069089985832230932),(1888,4464548965584470253585),(1889,4612231007313512865809),(1890,117658348167263),(1891,911161349673182041492402323532),(1892,959376683940782227),(1893,122060220211335),(1894,128104447385748),(1895,881443836964103230413219414052),(1897,123709689569425),(1898,77380587633871626241147053),(1899,1585320401457225760),(1900,240187571441019956135555612716),(1901,1121530463003271337),(1902,30829305680793252013326340),(1903,191870819483724),(1904,1008928926910234782),(1906,8412679160296561352741),(1907,27203967239144242988359686),(1908,2656412220204165152772),(1911,1657385142522028080),(1914,16712130662),(1915,12101501009351378804804),(1916,206716306628649),(1918,1072180899670762126292667383830),(1919,122060220588179),(1920,93091014604860055328464916),(1921,940927523786390202440208547860),(1925,1783478785128718412),(1927,116561924391109),(1928,120960574890117),(1929,37782658542155949037494313),(1930,36573400627088853301493780),(1931,89464237146016167670128648),(1932,73753182900152593737392292),(1933,14295728309),(1936,1108003718115508390),(1937,1204360),(1938,93695551328666912121331753),(1939,4464364293807875063816),(1940,136904567349449),(1942,140754200338633),(1943,1049464072335597765),(1944,89464975227449398050234376),(1945,118210252169382),(1946,68916630976875698041798824),(1947,14295302277),(1948,12101528030949210136644),(1949,250082023889224098342498541576),(1951,86321730224261),(1952,12617996332616565317651),(1953,999908531435200647),(1954,999903582089371783),(1955,15100870713),(1956,14295416979),(1957,118211795378312),(1958,1139534415213011140),(1959,12282224776),(1960,104465886920863),(1961,1035945575865442455),(1963,118208171507848),(1964,107598198429891477224464425),(1966,161082346160172),(1967,135802303979684),(1968,201764276387884),(1969,1035941177416278183),(1970,33551491928951996283306028),(1971,309515538777382077359308013641),(1973,14295474326),(1974,10921215616364117827592),(1975,127008492937375),(1976,10067517575),(1977,93091014622876103306788905),(1978,1035941177416278159),(1979,11363757331797856657444),(1980,12544348975607361216585),(1981,13134536697925339521029),(1982,106397573627091220791820296),(1983,9335178535360133824669),(1984,143617668984422448746939432964),(1986,1711436585125765173),(1987,202317522141229),(1988,1657385142253649997),(1990,7646777942462797282206095755296812),(1991,990909025943101573),(1992,87421107708039),(1994,92919269867653),(1995,1657368647565705263),(1996,14647106637931078631428),(1997,13209409044479287418887),(1999,51509329277412895980907786528712867844),(2000,1657368647431487533),(2001,74357129229057799958372487),(2002,14647097629632178044934),(2005,202316515500080),(2009,15089828495700107870212),(2037,10920724719606218006533),(2038,202317387915335),(2040,139103321890992),(2045,202326044958791),(2061,89462761406485872389701668),(2062,30226798351064124178899015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134447a81dd0bcd 0x29ec20f82f70ace 0x27bc4308ac1121e 0x3b144e48849135e) (w 0x13c429581a51246 0xa6c06b84150d92 0x2b4c477422b81aa 0x2b044848a7b05ee)) (q (w 0x21244d789ef10c2 0x300448e85bd0a6a 0xa6c278822b034a 0xce436480d70586) (w 0x35606b858301aa 0xb0c06a86031325 0x35606b829b0d92 0x28e2115ca5d0d19))) (q (q (w 0x1b7468642c3859a 0x88420b8ac68633 0xcfe0f78d6a864b 0x8aa1bcc4d316c9) (w 0x183444188790f76 0x19e2115c5fb03de 0x1cb4151864d0b56 0xe9c53d89d90dfe)) (q (w 0x34343598965121e 0x2b7a1f8c6c90e1e 0x4c4491441f80c2 0xa8c1ea8ac70782) (w 0x29ec17e82230e56 0x25541fc8415074e 0x1b8477a8931121e 0x3e41f88d0d0d66)))) (q (q (q (w 0xc5406a86c909e2 0x290c32f822a8547 0x1bfc326898d03de 0x24c44b2895507f2) (w 0x343435986e11dea 0xfc618a86c909e2 0x115a26cc8ad11e9 0x1f541ec89af059e)) (q (w 0xe945f983210782 0x4c449183ed06fe 0x88c4c68ac7024a 0xfe420a833f05fa) (w 0x1b8477a893112aa 0xa8c1f88d0d0d66 0xc5406a86c909e2 0xa8e444867881ab))) (q (q (w 0x3062167c3a11285 0x34344a1833f96ba 0x32f206ac0d5059e 0x1cdc06a43f1896e) (w 0x1c342488a3881ab 0xf5c61182ef05ea 0x12463518a4888af 0x217225bc3a51051)) (q (w 0x2114420875b053e 0x171658688768b07 0x179e1938a5510b9 0xae22fec2a5041d) (w 0x49429a40d581aa 0x181603c8f3e8c07 0x9d2303c35d1261 0x2ea4346460b940e))))) (q (q (q (q (w 0x18960f787e30e82 0x18a6105884d07a9 0x20a315c1410791 0x18f2041c19f010a) (w 0xacc2e2408584f6 0x17161ac8de2833f 0x3c92345c3f71569 0x165c39846e58c4a)) (q (w 0x29e405c46f78e16 0x25541a48e17001e 0x1c4653f88ec8e0f 0x351c38fc1bf02b9) (w 0x5823a4c3490e67 0xbfc50d474d94ee 0x1ca424388b08ea3 0x1d965658c148ebf))) (q (q (w 0xc7a3b3c67f1ec9 0x43c582476983d2 0xc9609983248edb 0x322a3b7c6df13fd) (w 0xc2c73247778dc6 0x1dee23c8c888ef3 0x3a6a3c1c30510a9 0xd5c3a347858b0a)) (q (w 0x1e1e2e78f6e8e8f 0x1892055c00d0155 0x89c573462586ae 0x2361d5808c8f23) (w 0x1a32002c0050139 0x105c05b409d83de 0xfb636883ec816f 0x42636a83ab0211)))) (q (q (q (w 0x149c30c82a91b85 0xccc35f87310d8a 0x47c19786d50b52 0x184c37f411f8756) (w 0x1ca435b851f091a 0x1b245b486b30b36 0xd5c79246138e6a 0x1cd627c87828d1b)) (q (w 0x2c8a3c1c3e51c85 0x11b405547998716 0x37e08180de8157 0x144204ec3570139) (w 0x4444e5479b87ca 0x17c54e479d8756 0x26323d0c4cd0f3f 0xd923d1c9650c9a))) (q (q (w 0x2721b2c70b0b1e 0x1caa04eca5d0e82 0x1c422e42a38546 0x1ea614c869288bb) (w 0x11223d6c88d0c65 0x1a123d0c4450f42 0x390422c47af9ec2 0xffc3a647c382c6)) (q (w 0x1aec519862308aa 0x213451f86730e56 0x1b441ed83d5077e 0x1b541cc8b8488ab) (w 0x1d963b2825e8733 0x23f23efc2230fc9 0x250a3f2c93301f2 0x3e448347ef887e)))))) (q (q (q (q (q (w 0x1b0c1a847f1927a 0x1fde0a087f38d6a 0x1fee19c88cd14f1 0x7bc52089ad0bcd) (w 0x20065208ebe8bcf 0x11ba402c70b1161 0x1482406c5930b4a 0xbbc51c4813805a)) (q (w 0x67c5f9481787ae 0x33aa0cfc37f0e12 0x4740d744a5894a 0x29c0eb47098112) (w 0x17fc32185d69033 0x75c25780cc9037 0x10043114831814e 0x1a62419c6d30ce2))) (q (q (w 0xf6a41ac2950516 0x3c62161c3d50586 0x81c58b48378bfe 0xe1c53348398bfe) (w 0xfa451b48438702 0x10220fbc1f71d2a 0xbfc19048478906 0x214e0858b1e909f)) (q (w 0x14e242ace850f7d 0x215e09983450082 0x11ba42ccf891d8d 0xf84221485b8802) (w 0x344a221c44d0896 0x397242fc6f309a2 0xb0a435c1ef03d2 0xbf443548758e72)))) (q (q (q (w 0x16e26a805a90d7 0x3fa43dc4f70a69 0x2312442c73f0ee6 0xc7a097c745025e) (w 0x3d02444c8850032 0x13e429a488d89f2 0xb0a449c8850526 0x1b4c39c83c917e6)) (q (w 0x22c608b8a770b36 0x574463cd4b14ed 0x22c64c288b119f2 0x31a466c9bf12a9) (w 0xdfc43a48d58146 0x1bbc460875b0b8a 0x24940cf88749267 0x1d6c0b0806f1266))) (q (q (w 0x3c01986ef1182 0x3b42cd88b10da6 0x67e4ca8117020e 0x1ce42948dcd10b5) (w 0x2fb427e8cf90b36 0xf620cfc943033e 0x13ac5d6852985de 0x35bc5f9809702ae)) (q (w 0x1cb476a8bed1662 0x1c2c27e83651172 0x37346fc846f03d6 0x67c39c8ddd0bee) (w 0x22c4369852b0b36 0x7ae0998c46833f 0x37ba0cfc19f1309 0x1ca470f86450c32))))) (q (q (q (q (w 0x24ce38584fd06ca 0x21d46e68bf30bb6 0x24cc237493d9bba 0x21d46e68df917e6) (w 0x1b4c2cd87390bee 0x252a499c78f1262 0x24ce499898106b2 0x166c39c81c11279)) (q (w 0x1e3c49889331276 0x1b4c29588b1033e 0x7bc5a78f72833f 0x22c60768b968f1f) (w 0x24ce36985e710e6 0x24ee4398b43064d 0x1d2a49ec84d1051 0x387a4a0c0ef01ea))) (q (q (w 0xc640cf494f8812 0x25064a08842833f 0x2fca4adc2fd1ee5 0x25f61ec83db05a2) (w 0x261e35b86b91e69 0x6544cfc0f51d29 0xc9c1808c669343 0x164c27e851e9347)) (q (w 0x2a446ca49b98da6 0xe1e1c38c5493af 0x36523e5c3b50f95 0x275a07ec35901fa) (w 0x22c443849d78262 0x73c2b081d69163 0xf2a2b0c0a51062 0x24c2418c2810506)))) (q (q (q (w 0x1f147b949d986ae 0x1eb23e2c2fd0456 0x1eb656383450d42 0x21c24efcec50a71) (w 0x1af428f49eb87ba 0x27fe6d6832693e3 0x166c3698d81129d 0xd946fc846e929f)) (q (w 0xd962cd86d30bee 0x2356007806911a9 0xd92500c59b1b99 0x253a1b2c59b1b9a) (w 0x1b4c3af8df90d7a 0x39c4dc494f8b36 0x3a4a073c6d30e16 0x17ba506c7bb0446))) (q (q (w 0x28ce2658a298afa 0x148c0ad84ff0541 0x3c444e382a19e22 0x17a251cc113146f) (w 0xaac00f4a3f90d2 0x1e3c4c64a438196 0x26b4460875b06fe 0x250c32f86f3116e)) (q (w 0x24cc4a14a479262 0x1ca435e898d1262 0x22dc1bf86d3148e 0x7a499c3a10de6) (w 0xacc767401f8152 0x3dcc5f986a305fe 0xdfc4c6894303de 0x23043ad85bb0b6e))))))) (q (q (q (q (q (q (w 0x2a637988b7135a 0xc044dd80f50949 0x76c19386a505fa 0x250c48781ef1ee6) (w 0x1d6c3dd837f131a 0x1bcc45a89af1182 0x22fc4fc80a90bd2 0x16a449883a10de6)) (q (w 0xb3a054c9330ace 0x179a054c0a90c0e 0x26b436986071162 0xbfc673894285ff) (w 0x1af435f86eb116e 0x1cbc396898d0cbe 0x22b449142ff8da6 0x135c252c1db11ea))) (q (q (w 0x22b62f485e5121e 0x3c2c40484d118f9 0x20044388c6308e6 0x135c26c48b1935a) (w 0x3dca26cc52b1d8a 0xef417e8e8f031a 0x250c0ef88f508ae 0x13646a0898d121e)) (q (w 0x16f437588c10eb6 0x115c303894288af 0x1bac45f89f9115a 0xbfc2d485670da6) (w 0x17ba17fcc0d1262 0x20040c685e91162 0x23043ad86070f1e 0x22fc4fc88b7135a)))) (q (q (q (w 0x2a417f44578dd6 0x13bc21e84588153 0x1d3a17fcc4100fa 0xbf445981eb01ea) (w 0x26bc46087e7111a 0x10f661286f3116a 0x3c4426cce17001d 0x10f44aa88ad9be6)) (q (w 0xe8448789430ada 0x17b442f8965074e 0x22fc4fc837f0bd2 0x308c521443d8de6) (w 0x259451984669163 0x3d40778a370e9e 0xbf445981eb01da 0x22fc4fc88c10fce))) (q (q (w 0x18ac4aa49338de6 0xe845f989431266 0xdfc369852b1d8a 0xdba51bc5b70b76) (w 0x28dc184436f8742 0x28641d64309887a 0x10f6303835b075b 0x24c406a870f0612)) (q (w 0x29c45843098152 0x3b1423788f5072e 0x17a42f784c309ae 0x14ac37988bf13f2) (w 0x16a42c985a5087a 0x1c3c49883090ace 0x2234442430981aa 0x248c6118be8887b))))) (q (q (q (q (w 0x243c0ef81db11ea 0xc241d38397074a 0xfec4f8872c8613 0x217c2f489650ace) (w 0x23d2458c6d30b7a 0x205c4f8cbc51a42 0x1cbc32f86730782 0x18cc1128744946f)) (q (w 0x264c00886a109f2 0x109c214800f0a6e 0x1a4c33e84c1081a 0x394386872b0cbe) (w 0x75416f8c23024a 0x29c1e08c6103ae 0x188a0eac92311ea 0x1cac06586bb054e))) (q (q (w 0x29c0ea867305ea 0x3c2c4b288f507f6 0x133c26884d70b6a 0x35042f4846f0986) (w 0x28dc2b385930b4a 0x27e445388b11246 0x22fc45e89af14ba 0x1b4c30386ef116a)) (q (w 0x7566ed8942814f 0x2332053c931014e 0x27c440b83b1109a 0x28dc32f86731246) (w 0x77c25244c18e5e 0x1b4c26085a9121e 0x22f445388c10fce 0x29c0ea86070dde)))) (q (q (q (w 0x29e05483091262 0x2a648988ad1229 0x2ff20eac84d0a51 0x13bc30143098282) (w 0x29e0538984894b 0x2cc2260c3a11e35 0x44c24a8da70d7a 0x28a224ac3a70b52)) (q (w 0x4a40974529899e 0x3d463e4129918a 0x162e76f858a825f 0x7bc439812f064d) (w 0x28646a388dc825f 0x3a3c0e446039286 0x2024301812f032e 0x23d44168f1100fa))) (q (q (w 0x23043ad88b712ca 0xa82097c5670de6 0x4ba0cbc523094a 0x132426b898d01aa) (w 0x15b476b893110be 0x22fc4fc85ed0bd2 0x63c193412f8de6 0x268c43942a18322)) (q (w 0x39da301c1ef1ee6 0xc044dd81350fd2 0x3c04747869f0d4a 0xdc301818d030a) (w 0x13443478a2104be 0xa842f28457099e 0x23043ad87bb03de 0x27e445a89af116e)))))) (q (q (q (q (q (w 0x6160ed86f3117e 0x250a0c6cd2b001d 0x3540c282a18982 0x35b2097c12f1262) (w 0x4bc4c641858506 0xacc3328750825f 0xdfc5f9878f1ee6 0x86416f8a208983)) (q (w 0xef40a0834d07a2 0x7ac3a2460392aa 0x3a3c17e80ef01ea 0x3b1426086028d1f) (w 0x1f9c295882d0d1e 0x26b4460875b0f76 0x16dc2dd86f3116e 0x14a415084c18b7a))) (q (q (w 0x180e37988bf13f2 0x354260866308ad 0x56222bc6030bc2 0x824092800f00d2) (w 0x35b41d883c10686 0xe6419782fb061e 0xeb447a83a119ce 0x1c3c7628a191286)) (q (w 0x115c36980d50a56 0x1f9c498860303be 0x263409786f31182 0x115e24a890e825f) (w 0x22347d9412f825e 0x12544dd8856892b 0x223446087e70e9e 0x179224ac8b5135e)))) (q (q (q (w 0x274a260c4cf0afa 0x14da2bec67f0836 0xfac22c460389f2 0xbfc4dc800f07d7) (w 0xfec7888df300fa 0x135c17fc96511ea 0x17b42b384c310be 0x27e445a89af0bd2)) (q (w 0xfca331c6f3117e 0x134456f844500be 0x1a1413c8c2c8d1f 0x1a3c20a82798186) (w 0x1f343e788071132 0x2552347c4d11d8e 0x37cc499800f1c2e 0x3b144b288431e22))) (q (q (w 0x16ec369852b0542 0x3b1c2b386810b6e 0x229c34789f90bde 0x1bcc45f8ac9117a) (w 0x1f4c38780d50c02 0xa8633185bb0b6e 0x34ac386cf37001d 0x259447a8df300fa)) (q (w 0x1d4626b872f9d8a 0x229c347852b0542 0x1bcc45f8ac9117a 0x16dc38780d50c02) (w 0x3b1a150c6630b76 0x2264150875104f2 0x16dc347852b0f9e 0x22f445386630b76))))) (q (q (q (q (w 0x180437988bf1592 0x1a3a13cc70f01aa 0x22f445388bf1592 0x198c09742a18de6) (w 0x162c3a885ee8cc7 0x16dc2dd80d50a56 0x16ec2db82a10e1e 0x35438782790cc6)) (q (w 0x27e4498812f0c02 0x35b213cc6f3117e 0x243c4f883bd074e 0x1dc43a1835f1d6a) (w 0x93c20a80c31132 0x3df4222831700be 0x11e429485bd08c2 0x11fc34c82e905c6))) (q (q (w 0xc5e76b84cf0bde 0x243c7628a3912c9 0x162e089852088c3 0xc5c369852b08c1) (w 0x133c29485ef0ace 0x27e445382791dae 0x22fc45e87e71592 0x9e649886f31182)) (q (w 0x6161e281851051 0x3a9c35283211431 0x63c150840f0a66 0x1d6c260856d0322) (w 0x159c45a89af1182 0x22fc4fc84d10bca 0x231444d43178de6 0x11fc60a80c300be)))) (q (q (q (w 0x14bc29382a107ba 0x22d44d784ef09ee 0x103c45e88a71592 0x17942b38ea7082a) (w 0x1bcc45f89f909a2 0x20bc408879288c3 0x133e09882fd03c2 0x22c267893d12a9)) (q (w 0x4944c9890f0166 0x197c5c0825e899f 0x23d44f8806116ca 0x12541494527978a) (w 0x94c02f83230252 0x1a6460a88a11136 0xa8432f84790186 0x1a7c380854f0e62))) (q (q (w 0x118429a8527099e 0x105c20a89930bfe 0x6bc7538943081e 0x243c1d38113023e) (w 0x1b4c06a870f062e 0x1d6c3dd88b70c02 0x2b2445a89af1182 0x17942b388bd114e)) (q (w 0x1bcc45f89f909a2 0x187c2ff865a823f 0xf7432f81e70c46 0x1845b2869904be) (w 0x4ba094c43b05d6 0x47e4988279023e 0x226412786330185 0x17423d87430d32)))))))) (q (q (q (q (q (q (q (w 0x14b456f844500be 0xc5e2dd86a109f2 0x3bc31f8ce91285 0xda40b587350432) (w 0x226445087710e86 0x30c34a82e90cfa 0x11ec1f186990d22 0x264c56486d3182a)) (q (w 0x92c1c3831e82d7 0xbf41a183450436 0x35b21b4c75b0fce 0xbec18683430762) (w 0xda44a183a119ce 0x1f9c45f86d302d6 0x22f445388c10f76 0x12dc0c2416b8de6))) (q (q (w 0x5ac4aa83bd0282 0x264c20684170bfe 0x22d44d78eaf0a6e 0x4040ce416b8de6) (w 0x3a741a0836b063e 0x1d143b987f50606 0x40634c812b0e7e 0xa4c67580dd0645)) (q (w 0x94c1278101075a 0x17423e847b0d32 0x14c456f844500be 0x1e343ad87e702d6) (w 0x14ac76285bd1182 0x16ec2db82a1062e 0x229c38780d50c02 0x297445f8ac9117a)))) (q (q (q (w 0x15a06ec6f3116a 0x1a409f8f431e8a 0x5bc00783c7014a 0xe9c089870901be) (w 0x23d406e890f0b52 0x178c2f08ec50252 0x1b4c295811f0b6a 0x1eec13c812f0dd2)) (q (w 0x229c45f8ac91182 0x15e49886f3117a 0x11ba06ec113032d 0x40627180df89ba) (w 0x3c29c81171659 0x40422c8d2b081a 0xfec6f9807d1372 0x15c4b288f51246))) (q (q (w 0x4bc37988b5135e 0x1cbc13c81db03be 0x9e4097852b03be 0x16a42c5410180ae) (w 0x47e4b2890f07f6 0x15e02b812f0202 0xeb2080c07516f5 0x24c41ad86070e1e)) (q (w 0x248a02bc0d500ae 0x22ca097c90f03b6 0x17940b5c191031e 0x22fc4fc885f09a2) (w 0x15b461241978de6 0x27120cec5ed0bd2 0x3c8c491824f822e 0x6740ed89dd02c2))))) (q (q (q (q (w 0x259403f899f092a 0x26344a182fd032e 0x27e4460875b08ae 0x15c13186f3117e) (w 0x7de07a81f6833b 0x259403f8f110391 0x17a42b3885f0393 0x2fcc1e8425380ae)) (q (w 0x3d4417b823104f3 0x77c1de892311ea 0x94c22b895503b6 0x20f41ec425380ae) (w 0xbdc03d80cd07b6 0x1ec2b082788527 0x5041e2827985ee 0x14cc01f81348543))) (q (q (w 0x1a9418089bb0efe 0x63c2b683210fa2 0xfe26081db0322 0x4d60b08117138d) (w 0x76c03f89dd1226 0x94a180c8fd128a 0x1bcc45f89f9033a 0x94e00c8884833b)) (q (w 0x3a18bc8891165 0x1fec6db4369820e 0x255447a89431432 0x245406e88f686d7) (w 0x148c252815e81bb 0x36dc47343ad80fe 0x24540a08db6878f 0xeb61d6894511ce)))) (q (q (q (w 0x2fca13ec27d1109 0x5b60b68275046a 0x15c13181971285 0x134442c85e4832f) (w 0x8b43d888a10d0a 0xaf427b8415081e 0x26ec29c83430082 0x1c3c0988e3b0a6a)) (q (w 0x8b630089af048e 0x59411acf95001d 0x44c1f1c0c510a6 0x159c1bf8923121e) (w 0x134413e85e50b8a 0x2234564875b01aa 0x229c0ce8197045a 0x15c45f89f9117a))) (q (q (w 0x22d44d782fd10ae 0x9f637988c10fce 0x16a406288530469 0x363c47d891102ca) (w 0x35413e8a0506de 0x229c0ce8197045a 0x1f9c45f89f9117a 0x15c37988b51182)) (q (w 0x14cc207803e832f 0x23043ad83210d4a 0x6440c788b5135e 0x22fc4fc84d10bca) (w 0x3541b5403f8de6 0x217c0ef803f00ae 0x78c4aa403f832e 0x6460728154831f)))))) (q (q (q (q (q (w 0x5d672581751239 0x63e2068415031d 0x243c0f1c1131d4e 0x1b4c26885e50ace) (w 0x27e40cb803f033a 0xfe02b86f3117e 0xbfa0cbc65108bd 0x17a42b388b5135e)) (q (w 0x22fc4fc85ed0986 0x8b601f819d0de6 0x65e1fd807f032d 0x27e42f684d70459) (w 0x632116c6f3117e 0x24444718df31e22 0x5ae2b3816b126a 0x1794261819712c9))) (q (q (w 0x76c0ef826302d6 0x22fc4fc8057045a 0x5ae01f819d0de6 0x1fc78889c502c1) (w 0xf8a0c6c8ff1be6 0x3740c68113074e 0x130c0cb40dd8da6 0x159c2d485e511fe)) (q (w 0x138c4dc80de831b 0x23fc46f83fb032e 0x6740b5811e846b 0x534461411f807e) (w 0x2a636980a9075a 0x65c48a82a111cd 0x2a42b385e50986 0x60c0ed81df0602)))) (q (q (q (w 0x29da054c5dd0a56 0x6bc4a288e70112 0x44c1d38de5078e 0x63406e81dd046a) (w 0xfc08f822d0152 0x22fc4d789f9033a 0xfe02b86f3116a 0xd64044c2631285)) (q (w 0x37601f80a980ae 0x47e68a81db08ad 0x8e413c8b9311dd 0xf140a08f510432) (w 0x255449185dd0a56 0x1bac45a80dd029b 0x34540ef811f00ae 0xbdc0b6411f88ae))) (q (q (w 0x78a0b5c64500f6 0x1bac268890f0b52 0x2a402b86d303b6 0x5b601f811f1a2a) (w 0x2420a6c1df0299 0x244c05e81650502 0x6ac206841502ea 0x243c08983a71d4e)) (q (w 0x13442f28567029a 0x1bac45a88bf13f2 0x345405480570da6 0x2460b6803f023e) (w 0x15a054c2631269 0x159c06e80910392 0x1bac45f89f90bd2 0x76c09f8910817b))))) (q (q (q (q (w 0x46408b8a05001e 0x1fc4ee81611e46 0xc02054c3590152 0x3c8c08b811309b2) (w 0x2a44b2807f13ba 0x35401f8091017a 0x4ac7cc403f80ae 0x110c01b87448123)) (q (w 0xaf41c388b301de 0x3c2c04883450686 0x16f42db85bb1466 0x1d6c3f381f705fa) (w 0x2b2445b89ad1182 0x263437588bf13f2 0xfc268845706b2 0xfca054c0570112))) (q (q (w 0x2f62258445002e 0x14c420a8eb70689 0x202444c8ec7017a 0x16dc2dd8f0b0f9e) (w 0x3140ac40dd89a2 0x243c2b38113074e 0x3df451985ef00b2 0x1c3c76280dd09a2)) (q (w 0x229c30080d50a56 0x22f43f38ac913f2 0xbf41ac88c1117e 0x2a401f80571b2a) (w 0x264a054c0570112 0x3d4410c823917b6 0x3b144aa898d077a 0x14ac37588b514ba)))) (q (q (q (w 0x31601f85bd00ae 0x2024785411f8152 0x35042228479017a 0x134437588bf1592) (w 0x47c0c7860101aa 0x2a601f80570152 0x3c2c3a280910c05 0x3e6c22283e907c2)) (q (w 0x22d452e89af082a 0x62a05ec8bf1592 0x18c3b0874309f2 0x3e6c222844b002e) (w 0x3bc4594017882a 0xd0c15e8edd070e 0xbf42988417068a 0xdc1a2411f86b2))) (q (q (w 0x3c2c3b1809100c6 0x47c222844b07c2 0x91c22b81df03ee 0xd6417e85bd00ae) (w 0x26b4460875b0fce 0x2f445f8ac9116e 0x2a42f18d95131a 0x11ec55c4037807e)) (q (w 0x5c222844b0176 0x22d452e89af082a 0x5e6ca88bf1592 0x243c08983a70181) (w 0xb1c41c88f503be 0x264c2ff864502d6 0x35438780dd002e 0x2a42f18057048e))))))) (q (q (q (q (q (q (w 0xbf401f852b1d8a 0x2b2446087e706b2 0x365445e88a7117e 0x15c04480370c02) (w 0xf441ee81ca802f 0x2ff45f984450fee 0x1b4c062818f077a 0x22fc56485e30b7a)) (q (w 0x16d40a082d30dd6 0xfc4aa852b1d8a 0x5e0548057002e 0x277201bc6c10d15) (w 0x1fc0b08f23049e 0xfc00b8ec512ca 0xc5a00bc0570a56 0x284007403f85fa))) (q (q (w 0x18e32885d680af 0x12b423780371881 0x1fc0cb89b908b6 0x29a01bc3fb0da6) (w 0x387a053c0170f2e 0x11144cc83dd09de 0x17dc2f984c30b6a 0x26bc56484150b36)) (q (w 0x3d1c37988b5117e 0x1ce4053899312ca 0x45c6cc40a9814e 0x30639c8364817b) (w 0x373423740c5814e 0x1b4c394867101bb 0x35bc35e83fb1372 0x29c06287390b36)))) (q (q (q (w 0x5c4c240a78152 0x3a82060c0c10153 0x14ec0b080c5820e 0x37bc30c8728823f) (w 0x2fcc38580e71372 0x37346ee88750bb6 0x1e5c4c2859b0382 0x30400b86d30a56)) (q (w 0x34c44240a7814e 0x1b146d1873081a7 0x1b4c673832f0d7e 0x5c0cf414d8742) (w 0x4640a64017814e 0x30405480170b36 0x1014528834a802f 0x2a600b8994814f))) (q (q (w 0x5c11486ff1329 0xc6405440c18cb2 0xf9455e40a98182 0x5360a489fc8183) (w 0xf9474c86a51491 0x13ec2a0416b83de 0x5d6357854082db 0x152a0c5c3e50ae1)) (q (w 0x2a54287418d89de 0x6763238638831f 0x22120cfc21b1f01 0x1d1441688910ae6) (w 0x1d6c435831e8383 0x147a0e4c2fd0fce 0x1a4a05ec521017a 0x15412041cb8cc2))))) (q (q (q (q (w 0x2fd202ac63b0c72 0x20820f1c0f91b0e 0x11b427541f785a2 0x35bc3af422988d6) (w 0x13f42c7870b0452 0x3772114c96d0f02 0x24e2116c5c90b1e 0xd3a11ac93701aa)) (q (w 0x3543c0424f8d52 0x8b44bd427992ee 0x8a40ea8bf284fb 0x1cb41d28a1f0bee) (w 0x1ce413e80d50f02 0x25c20eac70b0b1e 0x9f40ea80d5002e 0x32141d0862883ab))) (q (q (w 0x9f621285408453 0x9f2150c3e51901 0x19f45e0427d8b9a 0xacc04142c7881a) (w 0x33b217fc37f17e6 0x3e417f43018b9a 0x23ac48c849903b2 0x52423789031272)) (q (w 0x11545f9862b0792 0x1ce45d381d51706 0xbfe06a85a30ace 0x25da18bc59b12e1) (w 0x2fcc1e481490dda 0x35467b873908aa 0xc5c17f878b14ae 0xbfe39c82291e8e)))) (q (q (q (w 0x23043e187bb1875 0xc5e2fa86ed096a 0x23ac26d8ee505d6 0x24a44bb846f1272) (w 0xc0423743199e8e 0x2e9c06a8318869f 0x136c0f783168633 0x11bc493896917ae)) (q (w 0x33dc5c1831912da 0x2e9c1a782351e8e 0xbfc606859b03aa 0x37439c81710e72) (w 0x8d60ea8739174e 0x18ac1e481490bb5 0x17dc2758ddf17e6 0x75439c85f31b9a))) (q (q (w 0x4a20eacb83046a 0xf944ba82ff8da2 0x1eec56488a71796 0x1bc446088bf117a) (w 0x23ac4ac84d500c2 0x33dc06a892912ee 0x5c47a38b83046a 0x8a460643178e72)) (q (w 0x25c2114c73902e2 0xc5c4b3431981aa 0xc5e0ea859b0632 0x8a418b814919f5) (w 0x166c2d181711706 0x5c639c823503aa 0x756091808102c5 0x18fa114c1f71769)))))) (q (q (q (q (q (w 0x8d637185410d82 0xc5e2778a591329 0x145435283210fc1 0x22dc3ad89ef0a1e) (w 0x26541bf86f11182 0x1aa435984650546 0xa8e32d83170a82 0x25c218bcd7f156d)) (q (w 0xc66076802d0546 0x8c4b887ef0545 0x8a411a831902c6 0x17342fa84ad0962) (w 0x51c09e81d508de 0x1ce43b78f0f19f6 0x167c2b38f4702e2 0x2a2a0eac58f0b46))) (q (q (w 0x3cec4b48bbf03ce 0x18417e837f17ae 0x251c6ef84870906 0x11bc49388e9126e) (w 0x17dc7a3817112ae 0x1ce42f985c91b9a 0x120c5df87f08453 0x23e42378f73090e)) (q (w 0x171418f80f903ce 0x8d61bf83a705fa 0x1d6c11a8ddf09d5 0x37347a386ed1182) (w 0x1d047b642358e72 0xc844c487db177e 0x242c17580f91e76 0x120c030837f074e)))) (q (q (q (w 0x23c44b08ddf090e 0xbf411a892f08de 0x37342fb8db31e8e 0x8a439c85f30b92) (w 0x229c17f894c846b 0x22f42f387bb1592 0x1f9446088b7117e 0x23946ef83a70de2)) (q (w 0x11bc4a88945124a 0x36cc7a38171046a 0x17242fb84c31b9a 0x250c11487390be6) (w 0x11bc272823583aa 0x17cc2e48dcd0bee 0x139423742a38e72 0xa8e28282a285ff))) (q (q (w 0x11ba18cc4df0575 0x167c39c85f50b9a 0xc640ea434f8b1e 0xa8c1a782a30a0a) (w 0x17346d5823483ab 0x8d639c859b0576 0xbfc1148df909d5 0x17dc2f98dcd0b92)) (q (w 0x75639c81d5046a 0xbe415d85cd1b55 0xea41ea82c3059a 0x75436a8ff10742) (w 0x2b404b41d58e72 0xa4c4be8bad09ca 0x29ec0b183a517e6 0xbdc03d83db07b2))))) (q (q (q (q (w 0x33bc2fb42298e72 0x1ce40ea822909d6 0xa4e35489d0846b 0x111a151c8b31329) (w 0x251c56b82c3904a 0xb0a166c951128a 0x24d449b82c38fc2 0x191416682a3127e)) (q (w 0x3c40b886bb0c76 0xb641ed837f03ee 0x130c39c82ed07b2 0x24fc161893485ff) (w 0xa8c36880f1142e 0xbfc39486d1059a 0xa4c2a38d07081a 0x4f4791850300b2))) (q (q (w 0x130c6fc84870246 0x3b411a859f0bee 0x29ec0788db302e2 0x1ce417683db06fe) (w 0x351c536412383aa 0x48e091823582ba 0x7dc09180ad1b75 0x2b60ea873905da)) (q (w 0x1ce42378bf31bbd 0x2b5a056c22d015a 0x27bc39585150da2 0x1bac55c88b70cbe) (w 0x48e6e7894511ca 0x4940918dcf128d 0x5d2091c3b10a86 0x48c4ca41758d52)))) (q (q (q (w 0x24d455c88e28247 0x36cc0b88123127e 0x166c2b3822901e2 0xf6c16f83d51b9a) (w 0x5d4395865f03aa 0x2b42e685f5095a 0x281c076837b0e72 0x3c1ed83d51b76)) (q (w 0x4f40a381d517e6 0x1ce42fa84ad0a86 0x9ba078c0ad0b9a 0x36ec01682ed03ee) (w 0x4f400780f100ee 0x17d42568543028e 0x1ce40ea80ad0b9a 0xc04116846e815b))) (q (q (w 0x2b639c80ad174e 0x1762078c6b3184d 0x48e2a185470abe 0x5c61fd86510c3d) (w 0x2dd4496855b196d 0x17fc320863883ab 0xf144fd41f78dba 0xa0c14282f88453)) (q (w 0xa161c48768845b 0x224a149c1df1a21 0x159c66d42a3887a 0x29c5e6832f0c46) (w 0x29e36d820d080a 0xb0e35c86c50a81 0x1882166c4d50251 0x1c0c18342ff8c82))))))))) (q (q (q (q (q (q (q (q (w 0x15fc62e871d0603 0xc0638283008633 0x23421a7cb7f07a9 0x9821b2c41509a2) (w 0x159c390426188f2 0xdae1ee86090a42 0x3e7a1b7c5a10be1 0xdee17e80f301f6)) (q (w 0x143a1d4c0f31f49 0x35021d6c0f309ea 0x289a1e3c5e5037a 0x289c28743e386fe) (w 0x110e2df85e487d3 0x111e26885771ecd 0x269a22ac3591379 0x32e222bc3df0cce))) (q (q (w 0x26cc57544618ad6 0x11f637788b713de 0x1f6a241c69b157d 0x148204ec7d5013a) (w 0x9ec5b644958b3a 0x296a13dc6dd0c82 0x15bc38e44a58286 0x13063338718896f)) (q (w 0x1a2222bc58108ad 0x133e31e863905aa 0x143c57484831081 0xe240fa81868907) (w 0x264562418795c6 0xa945c844d9881e 0x11d2157c2af0c46 0x2bc2060c4d10182)))) (q (q (q (w 0x26cc3cd8611063a 0xc761f289ef135a 0x179223ac6491509 0x17346e044db8b6e) (w 0x138e2e48dc089bf 0x3ce2272c69d0a6d 0x149e278850d155e 0xdb634e869b06d9)) (q (w 0x356a294c1170a49 0x109c661452d8232 0xbf474c44278c8e 0x2c847b9453192aa) (w 0x6222a7ca411366 0x78a0c4ca411366 0x13c44cb81e38716 0x1e244aa455f81aa))) (q (q (w 0x11dc7858745010e 0x1a7445f89f90bde 0x3bc07a87210e3a 0x23043ad838b1e06) (w 0xc5437788b71366 0x225449845618afe 0xd346db84810432 0x21c4aa83bd0282)) (q (w 0x1eec2958f0b0e8a 0x1a7433381b11182 0x3bc07a87210e3a 0x23043ad838b1e06) (w 0xc5437788b71366 0x15840ef88f50afe 0x25946398eae810f 0x1d6c30081711c5e))))) (q (q (q (q (w 0x22d452e89af1182 0x66a0b8c993048e 0x266c0b8898d0cd6 0x22d452e89af1326) (w 0x1a7c3cc897118ba 0x1c74381869d0d36 0x197c0c4829503ce 0xe2c78180ef0e42)) (q (w 0x22dc4d988c10eb6 0x66e2bf83150dde 0x199c2f280350559 0x259431184d107ba) (w 0x22fc4fc881b0bfe 0x259201ac6d70cbe 0x307c31984151b36 0x7bc4c680351326))) (q (q (w 0x1a6c45a8a5d1262 0xa540f3871d0d3a 0xd645b89b30e42 0x65429980871d89) (w 0x5c40cd898d0cd6 0x22d44d7852b1326 0x1c0c34e869b0d3e 0x197c14a81e70e3a)) (q (w 0x3d407780350e42 0x23043ad8f0301da 0x1e644b88189062a 0xe2c45b89b318ba) (w 0x20da043c6ef0afe 0x21c330898d0dae 0x3b407a80ef006a 0x1c8478181e70cbe)))) (q (q (q (w 0xe2c62e89710312 0x1d6c18a857f0f32 0x1bbc45b89b31182 0x21e2bb8996806b) (w 0x1c94199417181aa 0x14320cac6d50d7e 0x66e4f789ad13da 0x3c6c19486cd19f9)) (q (w 0x158627f8d48855b 0x20744e38ec51725 0x2614268844502ba 0x1bec507888b082a) (w 0x3b143ab456f8446 0x25522b8c125138e 0x25946058d090ade 0x2e546d283dd162a))) (q (q (w 0x21f410689930ac2 0xa9449886cd055a 0x39bc20442ad9e36 0x1bec35b8b951b72) (w 0x8141018ecd0d9a 0x250c4b88a19055a 0x15be20787d2855b 0x132e265857b0bdd)) (q (w 0x15ce11185fb1b51 0x26522c7ce9f0a49 0x185c10a42ad855a 0x88c589459f8062) (w 0x168e01888128b43 0x31a2ebc3fb1b31 0x2dfa067c0cf0966 0xa9439544b385de)))))) (q (q (q (q (q (w 0x45c10a820f0c2a 0x1adc37f859f0a4a 0x1b3468687370d66 0x83c14e833c8b3f) (w 0x255468f897a867b 0x103410c82231806 0x199c3b3862f0c62 0x1c8462e869b0e06)) (q (w 0x221c3ad88db0e3a 0x15fc1c58189064e 0x44c107890f0512 0xc540f380ed022e) (w 0x163c60542899262 0x176e36684fb1cea 0x15c43dd8b1b04b5 0x11144aa88270446))) (q (q (w 0xf7420a84d11a12 0x369429289650b1e 0x21f44c986cd03ce 0x24c42b085db12f6) (w 0x1586011816284b7 0x21f44c9828904b6 0x96e18a859f132e 0x1cec5b48bfb0679)) (q (w 0x25ec7628a9a8513 0x16400781db1c4a 0x58408383c5077a 0x3dac487815d07a2) (w 0x34243d184d114f2 0xa944c989d907f2 0x180443e825b053a 0x26144988215041e)))) (q (q (q (w 0x158212dc3150512 0x96e12d8289822e 0x15a19ec5d71b49 0x15e0ad80c7020e) (w 0x1eb22b8c5d31c29 0x26522c7c223082a 0xa9410b425b84b6 0x9ac5b483db17f6)) (q (w 0x167e445873b0c9e 0x271c0b080c502b9 0x167a144c289018b 0x16f41b2459f862a) (w 0x29e408b8dba86cb 0x2f0a2ebc33902c2 0x176e1408283054a 0x9ac0b18117042e))) (q (q (w 0x32fa135c5d70c9e 0x5ec029896508da 0x774089800f06ca 0xdf447a81631e46) (w 0x182c17b83cf079a 0x494491898504ea 0xdf6791800e82f7 0x283c45c817b00a2)) (q (w 0x2a1460586b30d72 0xb944c9826b0dfe 0xc540b085d70d9a 0x1464ca825b0b3e) (w 0x77426981311a49 0x25944aa8a0f1d8a 0x34245428c0b11ea 0x144136807b00fe))))) (q (q (q (q (w 0x1b3417289931246 0x265412d859f130a 0x4d609a816280a3 0x14612d828900a1) (w 0x235c18f869f0b61 0x35e4441829f0eb6 0x13ec064417b8cc2 0x9ae40483ee84b7)) (q (w 0x1464b880510559 0x168c2b381891b25 0x1bbc028426d83ce 0x16941c58996855b) (w 0x38408581d5121e 0x25543738ca1001e 0x3b427d832713ea 0xf3e69f8d7683ab))) (q (q (w 0x27d452088b70559 0x3c1e7895506b2 0xb40838a6f1432 0x1440f3897101da) (w 0x14940188234855b 0x25c436b82ad09f6 0x18e425d8540855b 0x33c23743cf8dc6)) (q (w 0x11ba1f7c5a70b2a 0x69a2cfc5a70b2a 0xe2c487859519c6 0x265c37688b70312) (w 0x8443698283054a 0x159c5e785251286 0x29bc2d18031005a 0x301c27d81e70286)))) (q (q (q (w 0xd6c0a489548423 0x3292108c9310422 0x27f41ad89931636 0x354465483dd12aa) (w 0xc5436d8a19179e 0x263427d81e7042a 0x14415682111262 0x8c0ad459592e2)) (q (w 0xab41088595005a 0x3632108c97100a2 0x165627d85c90b1a 0x3c07581af02f9) (w 0xa0c15282a71a86 0x151c2a282170b9e 0x1aa435886db0a36 0x3ae2ca84fb0062))) (q (q (w 0x3ac6dc81a31951 0x3ae01884fb0b2a 0xa4c47a807b00ad 0xa7415281af121e) (w 0x85c4cb85b50bb2 0x11a4235848f0a8a 0x1aa436d86d30a36 0x26146d08ca90812)) (q (w 0x29bc01884fb01d6 0x10cc1b440578062 0x3ae27d86e30a8e 0x86450c8a631d31) (w 0x1b9c2a3840d0c66 0x84402b80ed09f6 0x183c43c8a5d12e2 0xf740f389930bf6))))))) (q (q (q (q (q (q (w 0x68e02882ad131a 0xab41088a1900ad 0x14c2149c97100a2 0x79c4c981a30bf6) (w 0x15c07683dd131a 0x25c402882ad0422 0x15c01880eb0526 0x25c402882ad0422)) (q (w 0x41c69f800e81d7 0xa4c1ac895511a6 0xab410880570062 0x29bc075897100a2) (w 0x33944cb40318062 0x14942b386d300af 0x79c01685a301d7 0x2dd429241a389f6))) (q (q (w 0x1cc267800f0d5a 0x192c01d845b095e 0x13ec371842b18ca 0x1ce07585208077) (w 0x3ae4cb866118ed 0x23043ad81d51431 0x3ac369851f0dda 0x68c01d899300e6)) (q (w 0xc44c684fb03ce 0x25c402882ad0422 0x76c06289228077 0x16a4268890f1a82) (w 0x3d3428f89850ace 0x1cc075802d0da6 0x31627d81e71326 0x10c4075ca6f0a8d)))) (q (q (q (w 0x13ec4dc85a508de 0xb42b380570dc6 0x13ec0f385250a3e 0x26b45a84057818a) (w 0x3b446088b70eb6 0x265c33080730dda 0x15c36d86d31286 0xec4b284fb03ce)) (q (w 0xab44c682110062 0x250a01dc97100a2 0x1ce1ac8057979e 0x524062c11f02b9) (w 0xc401d807312aa 0xc602889710422 0x67a01dc55d0301 0x19a439040738706))) (q (q (w 0xc9c50c411f871a 0x36ea0d1c1e701da 0x29e406241d5805a 0x351c0868154818b) (w 0x2864737820502ba 0x31419c83591286 0x1444b8828903aa 0x28b4553410d8062)) (q (w 0x1674487838b0423 0x176c10b86d70a46 0x55427f8ec91286 0x58c4ee8d4704d2) (w 0x25ec00b899703ce 0x75406283390512 0x28bc50c415582ba 0x754062815501da))))) (q (q (q (q (w 0x144018897103ce 0x396447a40c5821a 0x271c03d89231d8a 0x25947b58d8502c6) (w 0xd0a03dc11313ba 0x1ec48741558aaa 0x27e41318943006a 0x5c4cb86ef117e)) (q (w 0x434062898512f6 0x1ee02889710062 0x6042f28df30fad 0x26940d7855d0ace) (w 0x83c4878283054a 0xc5401a876b042a 0x265c37788bf13f2 0x76c2f440c5802e))) (q (q (w 0x243a086c90f0afe 0x2864089835d006a 0xc44bd8017132e 0x1ec498805112e2) (w 0x271c76280c4806b 0xc44bd803500f6 0xd42b0805112e2 0x15fc1f18534818b)) (q (w 0x255405a84811476 0x15fc03241d592f6 0xe7c39e83d480cb 0xf04032890f042b) (w 0x26340ea83391172 0x1ba40118209014e 0x25ec4c28017132e 0x432032c6db024a)))) (q (q (q (w 0x26ec1a183b1042a 0x271c53c89231d8a 0x27e4062894300ca 0x22fc3f389b3135e) (w 0x1bbc46088b7116a 0x25c400b89970dd2 0x494018897b00a2 0x1964c2803502ba)) (q (w 0xdfc2bf8a271b11 0x50451d80b51246 0xd6c4a189550db6 0x57409280650c0e) (w 0x5c4cb807b1262 0xc44bd805112e2 0x7a01ac985006a 0x2042378ed305de))) (q (q (w 0x84c6f985990b1a 0xe7c011800f11ba 0x58c6a382a515e6 0x1ec4a18a191e36) (w 0xf2a00fc03512e2 0xf444e38a790672 0xa0c14e82a502ba 0x19618a820f0502)) (q (w 0x1674487838b04d9 0x5c4cb80650b46 0x68a032cf4712f6 0x44c487838b145a) (w 0xd47a3801f00ca 0x25ec00b899700f6 0x7e4b880510062 0xc641681c1193d)))))) (q (q (q (q (q (w 0x1641258e0f02b5 0x14623983f2806b 0x3852032c4c70bf1 0x17fc17f407b8b92) (w 0x174c42d40a78d96 0x9cc6e382ca816b 0x4361fe8528818b 0x12520d1c113121d)) (q (w 0x1bf40fb41d58226 0x265a0fbc5ff1dea 0x945bd42158c26 0x7546a381630a46) (w 0x21a42f742638b3a 0x9b609e854684d3 0xa0e234846d0b5d 0x109a144c4af09d9))) (q (q (w 0x67426784690962 0xa4e2008dbe833b 0x26a41b68251139d 0x94633084d10aee) (w 0x1bfa152c0911e15 0x26d42f242a78c8e 0x236c77e88ce855b 0xc0e181819e85ff)) (q (w 0x2d7a1f1c2e90d31 0x5821f9cba10966 0x10cc075442794de 0x3a075c6e3001e) (w 0x1b5c20444819e92 0x13d40cf8344892b 0x1b8c0b644b38d4a 0x74605081d082db)))) (q (q (q (w 0x13fe07683df0a29 0x146e29084950a45 0x33521f4ca6907d1 0x50c0b0452998e6) (w 0x190c16a863c8a63 0x1a24371842b0bfe 0x1c422c42d58d0e 0x15862348e268aab)) (q (w 0x108a2cac3df1615 0x108e222844d0072 0x365a155c2ab012d 0x52c1a944338866) (w 0x2fda2d3c6e70626 0x45c7c745a9822e 0x175e2dc8a1a8b63 0x3a2a2c6e30a89))) (q (q (w 0x28c46e28db101c2 0x335a070c4fb1b06 0x26cc57845d9898a 0x123c20345db935a) (w 0x2aec3cd448f8056 0x26b44f783e50cc2 0x151c2298d048bcf 0x169439844539b5e)) (q (w 0x21345798a9e8a8f 0x5145cc45f18db2 0x17e624786228be7 0x180e57080f90f09) (w 0x3b620fbc64103ed 0x3b5c2f485ed0ad6 0x9e636482788c17 0x2cfa1b9c6c906e5))))) (q (q (q (q (w 0x189c0fb460f8dbe 0x18461e18a4c83ef 0x8aa309c6d10d15 0x544114422b86ae) (w 0x138e28084e28453 0x151a136c50304d9 0xf0c2f845478da6 0x39e2c980e68be3)) (q (w 0x38a21e7c431079d 0xe2c3014615828a 0x6160a081848c07 0x66a13dc5ff04f5) (w 0x1b5c05e419b87ca 0x18661ab87c4817b 0x21aa041c1d90105 0x1b740ce462986ae))) (q (q (w 0x7261ab81c8833b 0x20ba166c2470599 0x15dc4f0462b9016 0x1c0c2a6871c8c67) (w 0x18f663582568c73 0x3a31fc1151b75 0xd841a14663828e 0x190c4fb436186c6)) (q (w 0xcba1b1c6e30bfe 0x42c6f6467d822a 0x11e623c84c08d0f 0x135c0ee85bd1a1d) (w 0xaf416286348983 0x112c02884488c6b 0xd0c5ea83208d17 0x13c43cd468f85fa)))) (q (q (q (w 0x14fc25a8f528d2b 0x17d42fb81610f86 0xa9c79684e700fa 0x27bc4d68b78854f) (w 0x10d621a84ce89cf 0x32da248c4911489 0x16442b2436f86de 0x16346b7417782ee)) (q (w 0xc4c584459189fa 0xe6e004839a8beb 0x17fc2678cbd08d2 0x3de1a480f6899f) (w 0x1b262d486c51739 0x27d237ec1df04d1 0x1c061ac8aa71282 0x2dc2364c6db0d91))) (q (q (w 0x1c261858115020a 0x792392c6af1ce1 0x145428784f309ea 0x1cd60a38dd28e5f) (w 0x304a3a8c30b14e5 0xf9428a879b08fe 0x334c7bd8c1288ff 0x1a8456a47578d42)) (q (w 0x160666985810ebf 0x17ba3b0c11302c5 0x1da626b876383ba 0x1c0c33387671d45) (w 0x1d9e38e87210d36 0x3a3b5cf230e19 0x5841a48f2300a6 0x1a0410f86308edf)))))))) (q (q (q (q (q (q (w 0x18c62078c90843f 0x3b6a201c4030a41 0xb410b47718d96 0x1d5413a8273053a) (w 0x355a016c6531d1a 0x161c390429d8da2 0x179423b87188b0f 0x19a41f144778af6)) (q (w 0x1e6c206818c87c7 0x2b2445b89ef15ee 0x11c122418d917e 0x3dd2122c27104ee) (w 0x12bc05542718972 0x334063848909d2 0x25a055c0a100d2 0xbbc5d680cd0912))) (q (q (w 0x1eec31e40978502 0x375a066c21b0fce 0x2bcc4a1427781f2 0xc5e18b8d9485df) (w 0x9a2244ce7d1285 0x137c23744b989a2 0x15e44b744df89c6 0x68468d8b7e89c7)) (q (w 0x13a6219800e8343 0x10ca31ec66110e1 0xc141814719828e 0xc161858e208607) (w 0xe2c560869d1549 0x15dc2f7886313de 0x2a2401681628ee7 0x1e0669481be805b)))) (q (q (q (w 0x34341d08737067d 0xe866978d52867f 0x1a9a3c2c5770a1d 0x3dcc62a8713019a) (w 0x19b41a2809d0262 0x17ec11586250dca 0xbf427881ef0446 0x172c0bb409d93b2)) (q (w 0xe0c38289e082ef 0xd8415e84928457 0x14822e5c3450686 0x18962b3871713d6) (w 0x7430480331a9d 0x145400784f508f6 0x43c51a878508fa 0x27bc2bb80ed0206))) (q (q (w 0x43e1ac86ef116e 0x38142158555001d 0xd1415e81cc88f7 0x73617e835908aa) (w 0x9dc1c5858513c9 0x15562cc8a0a84ef 0x33cc69d8735001d 0x1a9e2bc8a3e8c13)) (q (w 0xc4c702850310a1 0x1cd470e853b001e 0x12f40e746e58292 0x52c00744bd83a6) (w 0x44b8478b82a6 0xd323c9c97b0f1f 0xfa2022c047008a 0x82433e47978716))))) (q (q (q (q (w 0x15dc2bf89008413 0x86010800e8f37 0x29c30e84010cf5 0x1eb632085ff0d96) (w 0x333c120845d099d 0x1b7402a827b171a 0x15632085ff0d96 0x10d2120c67b1c8d)) (q (w 0xaa410784690012 0x1b743ac80a71542 0x9ee32085ff0d96 0x906723848d0481) (w 0x93c457828f0c75 0x8e432486dd0d5a 0x93c3248a12849f 0x13bc2a0424f92aa))) (q (q (w 0x1892147c40d0b6a 0x26b4608880101da 0x1843b2443583de 0x133e5b7894288bb) (w 0x111c060828f0939 0xa3e5fc8ca88183 0x3a0a7c14f0865 0x4540828a771732)) (q (w 0x160c49844478616 0x19847a389650d2a 0x2e841d182f88a83 0x237c1f2811a85f3) (w 0x21fa08dc8ff11f2 0x1be417c884d0d62 0x46c36e873b0746 0x57409d800f00ea)))) (q (q (q (w 0x3e43c481631a8e 0x2f7c4a1854101da 0x2dac12789710cc2 0x3c5a08dce2b12aa) (w 0x18dc4bd42f980c2 0x1be437f86af0d62 0x255436e811b0e76 0x46e43e898d049e)) (q (w 0x255408d8cf7132d 0x7bc520893a8237 0xe8c2b3854e8747 0x15dc3af8e6a8747) (w 0x1f7452987db053e 0x13a63c584e88a83 0x1ab4323842b0339 0x1d542d3454f969a))) (q (q (w 0x2982136c6dd04da 0x14ec274800f047e 0x25540a4895504da 0x2594060899684db) (w 0x200c11e8af289d3 0x2a44b845838616 0x4ec4ce462581aa 0x18de0ae81631a8e)) (q (w 0x117447546958226 0x117653d83f305be 0x5ae0b586a10921 0x1cdc22e890301f2) (w 0x3c4c1f2899701aa 0x2f2434c445d83de 0x10d448188a30d2a 0x25e433088a90716)))))) (q (q (q (q (q (w 0x243a248c9711a1a 0x218c72c88f50d2a 0x22a41c58661086a 0x117424885bd12e2) (w 0x38c2248c6dd09a2 0x25c4374849113ce 0x8fc007445d88ba 0x5042fa853b069a)) (q (w 0x117449183c5047f 0x18944cb445d92ca 0x286a248c87d049e 0x1a6417182550c62) (w 0x11847c2857b07c6 0x26cc6088a97114e 0x1344431886510ce 0x2f1212ac66103de))) (q (q (w 0x198434c890f0d2a 0x134412a85e50afe 0xf740d1852088c3 0x118445189ad013e) (w 0x13442f285670afe 0x8fa12ac25503de 0x9542de8ec5077a 0x1174248825112e2)) (q (w 0x25ec4aa826d12ca 0x8fe43e898d04da 0x25ea128cb2f132d 0x1c1c487425584da) (w 0x15dc24180f904db 0x198412a81ef09e2 0x25c443e823f131a 0x8fc128823f1512)))) (q (q (q (w 0xe8211fc24f1262 0xc2c36785f30b06 0x93c43e823f1286 0x46c4c2423f92aa) (w 0x7bc0b5411b847e 0x12744c6416b87ca 0x13c406a899710fa 0xb211fc26512ca)) (q (w 0xcac4c2807f10fa 0x192459f897b047e 0x12745a2402d8dba 0x1be44c6864712ca) (w 0x265c36e887d0df6 0x1b3c4bd84f101aa 0x93e43e898c847f 0x94608d82fd1e02))) (q (q (w 0x95606a89c1132d 0x9443ee8a530b12 0xfe44a1897b0c8e 0xce40168931047e) (w 0x90413d42518236 0x46c19c80550502 0x15632085ff0d96 0x9444b2816b131a)) (q (w 0xfe44bd80d50a0a 0x250c19c802d1262 0x1f02120c11b047e 0x3ddc4228285019a) (w 0xbf40f78ad50a82 0x2b143818d1c84a3 0x265c27889af13c6 0xf7413d426581aa))))) (q (q (q (w 0x3c2c132883b0a1a 0x393431387ed08e2 0xc941d48251131a 0x5c44b2824105fa) (w 0x8fc4a1833907f2 0x265c278802d1262 0x99608d897b01aa 0x994320839b07e1)) (q (w 0x26342ff81f70d96 0x259419283a904a2 0x3544cb85050dba 0xb449883f909e2) (w 0x8fc4a182fd0672 0x25ec0b882410236 0x4942068b3884a3 0x265c0ae819d18a2))) (w 0x26340f7864709e2 0x904076825110fa 0x24c4282897b01aa 0x67611f8943005a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8120885333),(1,125906229543069),(2,767611684168205080676144578579),(3,220453289377796),(11,139102516093015),(15,1351764),(16,81923415285894),(19,8154397711225463095432),(22,1121523315170943061),(23,604184865318429938479321612437),(24,65804493416511310022502430160627744772),(26,767567556678544573442438766601),(27,9335097462318960287913),(29,995397782834733202),(31,51177732217273365512439038432784826374),(34,104465886683271),(37,927845989125062799),(38,1035923583082487951),(40,11953940565911451246596),(42,5111783784083700721629082814939304),(43,118211795779636),(45,1477220814649696263),(49,8449626716386238996644),(50,37480242601799905454923804),(51,1657381293090275375),(57,2535452245765937192140834678652932),(61,1108009218089869462),(65,5760432131980570209328342092644369),(66,9076843046387410387110),(67,138544975421525),(68,14295572532),(70,9335043392732199624852),(72,1787976884513071108),(75,57732664949665607428669572),(76,1477232909882040388),(77,76472675441738631336927380),(78,3407754329556868465531354092052521),(79,1603350193599184932),(83,1121523316177797284),(84,9335079439123485098071),(85,67707225388769673665978503),(86,16980386007),(87,6247130727656345772875136406437892),(88,113260906135695),(90,69219231389185426411004063),(91,222855504012178968679329153063),(92,10537320595),(94,70126147137343280272277672),(96,74356870569256874620395593),(97,111234678907652679683129385),(98,4990047236197707014387438311473288),(100,1121513419298078868),(102,130868286256345334082248740),(103,932341889620869256),(105,3099179117818564100100),(106,16979255381),(107,141298586280021),(109,119685796184861411815702556),(110,1153045214430707916),(111,981899631423725713),(112,1121518367771648213),(113,7010478902823754031246),(115,9445872504553489522901),(116,116010960257179),(117,1040449725516628100),(120,138003139313814),(123,76169742933987433670213686),(126,4464503913093844607007),(128,959382728838553734),(132,139100368904339),(134,1098995421161267333),(135,3184707251688415711800535743389749),(141,16711999542),(143,1711436584051908637),(145,74357203016031898994720918),(148,4103783616181501415114185394263097689241886737),(151,86871888371745),(154,14295490696),(166,1040449725517078711),(167,1040449725516734599),(170,767541262541967955258090176534),(178,92919404068999),(179,140749770662045),(180,99134869016251544799338533),(181,30528513220555479965835284),(182,1040453574143418566),(183,76472675441731484377055377),(184,53332555784277),(186,134705074331846),(187,9224385467181551575197),(189,37782732347132897348984868),(194,1040434880297820305),(195,114859316620744659197927469),(196,126035128795207673676472356),(197,37782658546659548664864797),(198,62644859323837021561507459522722603028),(199,841892317396752661897848201236),(200,7896026205551691227270),(201,140748831056029),(202,1157564209300938900),(203,1031441426616492201),(204,1013430327111630998),(205,15385039471619370197028),(206,9187519004480455319637),(207,17531453724441157293981700),(208,57430950017113410491261069),(209,14295408668),(210,140754468282527),(223,87421308944516),(224,309513120224685469469543284740),(225,15237573608719084118071),(227,837765749301084295),(228,71946229990064425484256049839284043780),(229,1657393389731881008),(230,51510039263260711473697133034555457540),(232,8191070525740255682695),(234,123709353918621),(241,37782068178775651660480541),(242,27203967239142594794635270),(245,93694961005834405560000519),(251,136905171460325),(253,85768417288277),(260,103366241132677),(264,4464382312605370720292),(266,136904298897532),(270,93091309770781282659614765),(271,1612345298024521769),(276,118209782366367),(277,4612231004563794493493),(278,102816216842384),(279,1107986125593870468),(281,30225285519868054475153412),(282,14429618308),(286,127005875388591),(287,1121523315171041365),(288,1121523315170254868),(290,70126183859674299409703076),(294,17248821368),(295,16711999588),(296,9187518997882446028885),(297,3099219652963989602310),(298,1531277205459083284),(300,162184005533772),(301,1121514519011033236),(304,1477231810236194886),(305,1099002018432000148),(307,37783433354946641343717405),(308,4464548965584470474784),(309,14647093138680357363716),(310,13489324060),(312,126457260597391),(315,37783433413493434687594525),(316,139104664338552),(318,9076811512392852299977),(319,4575067281746162974748),(321,1135030266232430748),(322,93091900048575593386975273),(324,1008928926104912016),(327,9003038045797384519828),(329,1031448024021835924),(331,10773389486384832880644),(333,92914571714612),(334,9335178527112722612397),(335,3481957),(336,13134568225872584286281),(337,6936816843473492701227592122941444),(338,29319956398883715015696388),(339,1153058408905646225),(341,918838238302544004),(342,37783433305411993916276796),(343,604183958513357732669514031252),(346,37782658546666145734770756),(347,9076843046385531273315),(348,16643711061),(349,139103322218702),(351,12101501001654193168391),(353,122060220711091),(355,5030646718633210493919930423828551),(356,12618009843415648755743),(357,70126183859670450447646854),(358,61151141169391593562277881641292865553),(359,16980090932),(361,999899734335545494),(362,1076486219453022409),(363,139100368961693),(365,29319919527918515348176916),(366,140749636362385),(368,11437373172956122243091),(370,136905574113449),(371,1612345298024587311),(375,12685000756),(380,732891031327367257607949852689),(383,115154243065891196628156438),(384,563017580701925422),(385,2029371555881054167044),(386,117110270763172),(387,4612176960270029504558),(388,12282282143),(395,4464391319804625461286),(396,940872212810579066202561560605),(398,1032479775680821736645954445365),(402,215426352508435134311181918215),(405,136904701649065),(406,14020088513048594579485),(407,103366241058964),(411,140754468380820),(413,15237452002731642806327),(414,574473397090807682966138028164),(415,16980582581),(420,13490167941),(421,1031423832416747653),(422,104465886920854),(423,140750240465053),(426,968378385771700374),(432,11437256077716543168534),(433,1040457422434017446),(434,31133418915280302805082134),(435,1035945575865442440),(436,117107988676740),(437,940898810617582739228304310309),(438,4538385486423817625673),(439,68010268689594547875405981),(440,17531121683043431871643664),(441,139104932913321),(442,6288235297788053273067978110517266),(443,981888634763567250),(444,12101501001654058950673),(445,51509329334359951213680719908579745798),(446,9127903364),(451,2324564502004818493469),(455,911154699474099272590018265092),(458,140748159950993),(460,1139536062601142440),(464,73752887527039391576932484),(465,1032506372676042543248282394665),(468,1787975784867209222),(470,1531274456545533971),(475,963878634367729797),(476,174826577117214),(478,12818235422),(480,12819202207),(483,106389936675052951844675615),(484,140749770711190),(487,8560329705974398599375),(497,1657393387718156329),(500,4612231004565539356692),(501,65894131933376791251583111),(502,9445872513899338104991),(503,66801010639403517983424648),(505,140749770563729),(508,100067638190121),(513,990909029768396933),(527,12101501001654193168401),(529,812187196989031197201966637124),(531,14429520004),(535,8560329692229227577479),(537,1040449725516660871),(538,8458292204962398953357295013503017),(540,70126184003803232857030790),(542,6936816843473492813817582807203844),(543,85767611654165),(545,12986944727638283509791),(547,127005875413141),(553,74357535124984168784773257),(554,11437526295343385714710),(555,14021056788617746817097),(561,1032467684651535479699652378629),(562,1112516666678870180),(563,224306412503116),(570,1121531562649362601),(571,114860939934234693262360653),(572,1711436586065436741),(573,8523364150336397279364),(574,37783396461462342416662548),(575,6896289166698645400124815182970884),(576,117108055785604),(580,125906632122420),(583,116561655931021),(585,4575067281746162917404),(586,9039863975001919627396),(594,123709488152735),(597,124825649582289029129879566),(601,51509309046997378479049155285493137412),(603,14020088513048997437500),(604,4464548965584000712736),(606,932349587141902486),(607,136905708314793),(608,544988887064502289),(613,12987070831176427577376),(615,136904298913844),(620,103375259033023050030850116),(621,12986944727639021772880),(623,9076811512392852275335),(625,9298113844446847803421),(626,1540298698364862486),(627,15385039467770273890324),(628,76171403402189780932108373),(639,12544457057050213064777),(653,66498779337648090234650756),(656,120960574849172),(659,31133234447846166000902212),(660,886458763679823073326479589383),(662,117110606307506),(664,14429708424),(669,1228933),(673,122060220711062),(674,1040453574143393942),(675,9335178530960543686844),(676,1013428127551529110),(679,9187519005580034998473),(680,283760314582097950),(681,1531276106215890964),(682,1013427027905683604),(683,31133418946815949248544841),(684,126035018123768025208995866),(687,3210116305583671230493),(688,123160269267102),(689,122060220833975),(695,14942268071505056833607),(696,1108005919286091926),(697,267426182051991750787713015844),(702,1612345298226176079),(704,107606942294677603507347529),(707,14020088505351476314141),(709,120960574849181),(711,255041944922841821394422276118),(712,1031448024424554697),(714,12544222866021097775177),(719,121510330744989),(720,93695551301644764466978838),(721,120960574595205),(723,118209782268051),(724,1098995421160743045),(726,1135030266232471708),(728,120960574365829),(729,3088737),(738,11363739317949035880468),(739,3505286745255513260062),(741,6287854004699945637916643044851734),(744,140754200338601),(747,240189082487614001732624154655),(748,12986944720490987782175),(749,15385147566807593812028),(755,15385147562958229413908),(760,125906900672693),(761,127005875388551),(762,1121500773102117011),(764,604186074244249553108496318605),(766,851279296895164548),(769,562996686424023069),(770,110511455912069),(771,92367097372725),(772,14430052533),(773,7139717694815128776633433838682144),(775,136904768676021),(776,100617059377302),(777,9335097462319832735945),(778,14429905031),(780,51180470761051022679028470000407453737),(783,1062977070777794724),(788,51509349549918677013035279974718914564),(789,8458066892923630353929916713107506),(793,37783433413500033770684472),(794,1612345296145604655),(795,12282134673),(796,1711436584253612092),(798,13134644785964523102249),(799,12148088965),(811,5030607103040279582918875752235140),(817,118207634620548),(830,103366241058949),(835,1098999269652930707),(837,812186592452325402544458235908),(838,11437445230550093045801),(839,767615921090031294442459283476),(842,117110270566545),(851,36573585135077930163240989),(867,636377653827673173427274530994),(868,117110136184965),(882,14430052535),(891,9335151509363181977757),(894,36573585126067982129405969),(895,17181909224),(896,762607636235218156049880293382),(899,13490167862),(900,1107994922022510741),(902,117107787366534),(904,8412620603609962020880),(908,127008023134343),(911,87421107617924),(913,86321663099012),(914,116010624778388),(919,102762089251001896586608646),(921,10671521924),(922,14430052487),(927,213856219611140),(928,3481897),(929,216055242866692),(930,218254266122244),(931,4612149944718035689513),(932,110511590187156),(933,222652312633348),(934,12282036356),(935,224851335888900),(936,968374537346662550),(937,126035128795207673676472340),(939,7220847334438329281597518448500742),(941,3547445),(942,113944653082425120482689044),(944,14295474312),(945,12986944727638283116561),(947,63145591211937754316735516771646652460),(948,1585320401322631185),(949,14295302278),(950,990895282651799685),(951,110514274541704),(952,136904567087273),(953,37782510914157413711216669),(954,3252501),(955,1071983720276877513),(956,125906363785349),(957,3431418694817707868166),(960,110511590137988),(961,31133566511758590756855849),(962,12544348973407935283220),(963,127008694263967),(966,3547421),(967,14228070487),(968,108210298300736562694332463),(969,14363033721),(971,37783396389400897940332564),(972,15385147554160190070813),(973,954848891298914397),(974,139104798285981),(975,222852783929084819268595425286),(976,6652853202781566289913570828369926),(977,136904834842696),(979,3350821),(980,1657385140105904173),(981,3252519),(982,76171514154727767662756004),(983,4095636594410358423596),(987,16712114228),(989,3547433),(990,128452426897000134244352014),(991,126941269622481847775969294),(992,217707194990636),(995,224854020571180),(996,126035017979635242799374362),(997,2068961777548874065597864459100166),(1001,222657145061452),(1003,13422567505),(1004,1026930674592751688),(1007,255041945254959779763485745174),(1011,3547447),(1013,218259904036963),(1014,224307217989731),(1017,124807321936022),(1020,3350845),(1026,77380587606841232384024780),(1030,139103053717710),(1034,3252551),(1036,8191286718314182787217),(1041,3481929),(1045,222108194734179),(1046,217709342736460),(1047,1878068121400131634),(1048,105015575683230),(1049,9335083949870810767524),(1050,202315508588581),(1055,2474681780119004701627357191184404),(1059,1026935627428962436),(1062,12819292332),(1063,11363464597822077575188),(1065,8117526762517597233299),(1066,1039980858233767995073710383118),(1067,846844682090599971607034609671),(1069,1031444175731146949),(1070,881506399244252696448139075604),(1071,4464548966683512340512),(1079,63144577348982349201706715860737368114),(1080,13134568224770857803817),(1083,6247130727656345772875137815838726),(1085,1540282755714834454),(1086,16711999717),(1090,3099179116718851145732),(1093,16712007905),(1094,1540282755446136851),(1102,73752887527039391577047177),(1106,207265190248496),(1107,3481969),(1108,4612140914978859687977),(1113,544968543952085012),(1117,3121529),(1121,14295408774),(1122,119998505593084561550655492),(1123,108314177495188),(1124,125357748035653),(1125,9002835366219214913669),(1130,6494042124154632765572),(1136,711654512695975969),(1182,127005875339414),(1191,77380587534781988608811208),(1197,93091014622876103441031209),(1219,9113718510239037694120),(1228,12618036868861838114889),(1229,12618036870511105556559),(1232,3434454973692216469516878115993563922149122066),(1237,13490077833),(1238,3416421),(1239,3383639),(1240,3383607),(1241,3416445),(1243,37783433354953239219109968),(1247,93694961032856553415680031),(1248,12544348973408069525524),(1249,12147925126),(1251,10671546500),(1252,12617964806318856790047),(1253,135802303979668),(1254,959382182841196677),(1258,9003002016998419103892),(1259,36573474423080044110192671),(1260,92362802389045),(1261,17249017980),(1262,13490266260),(1263,103371053495136415402999830),(1264,4612235524108555092024),(1267,17247993976),(1268,140754200109225),(1271,3416405),(1273,73753182891143743537709225),(1274,11363739315200122454036),(1276,3514721),(1278,1040449725517078678),(1279,13171245515396144726036),(1280,1153060607929000143),(1281,9003024534998502449353),(1282,81919253839900),(1283,12483698857),(1284,11437233557518980341775),(1286,1072164276682479000910326833193),(1287,16712130646),(1288,819737051435286580),(1290,1121530461124223145),(1292,9999908916),(1293,3320765255823988736044),(1294,140754200461527),(1295,140754200461495),(1296,89464237146016167670128678),(1297,1121531563521679529),(1298,968384434159108228),(1299,563016480049487932),(1301,5192923331761572835450359744471250),(1304,1121517267924459668),(1306,544965795038658580),(1309,1098981675453816980),(1310,1044947826982305928),(1311,4464548966684787408928),(1312,3416373),(1321,3514709),(1323,3449209),(1326,3383655),(1327,15237474523479968129046),(1328,116010759012502),(1331,222105241501740),(1333,1044934630963486856),(1335,14429642884),(1336,12147990664),(1338,100615448477828),(1339,12282159236),(1342,10921224668094130421801),(1344,1212425),(1345,13490110609),(1346,136905708339413),(1347,10537312390),(1348,136904701550793),(1350,10537205893),(1351,110513200799895),(1356,1711436586065633372),(1360,76171329691790631067287748),(1363,11363464596172743024676),(1364,37782953658532082641051652),(1365,1878069770868719652),(1366,1121496924677243028),(1369,1139531116677685405),(1371,11437260579666835972134),(1372,544994933439070225),(1376,12544222866021097578525),(1377,1026920778988101686),(1380,3514697),(1382,198092471764665209255799078920),(1383,105016045330589),(1384,140749300818077),(1385,1585320401456848913),(1386,12544240884268099321929),(1389,1098981675453816996),(1390,15975132595802635288584),(1391,1477234008990990344),(1393,1711436586065240109),(1394,1477234008990990404),(1402,15385147560759206117436),(1403,12101519022650443767878),(1405,126033652947593186630729748),(1406,2924841),(1407,64986515114354796263473287),(1409,109960827248721),(1411,554659404806732915323031355528),(1414,93089354384378223936118804),(1415,1585389670891225120),(1416,6715317457704702353462),(1419,8560320698775009263749),(1420,9002898420463094104198),(1421,10067542025),(1422,89464237146016167200342024),(1426,1031445275242299525),(1429,544987237797478422),(1432,139102516822173),(1433,1114135),(1437,9731907624),(1438,9932439568),(1439,136905708339381),(1442,17249017952),(1444,1098996520874180756),(1445,9076843046387410083975),(1446,136905574113481),(1449,1026918033095172228),(1451,1612349146651058246),(1452,140750240522385),(1453,12544348967910376710164),(1455,140750106321041),(1459,124807187701924),(1460,140754200477909),(1461,136904701649109),(1463,136904298913973),(1465,1040455223679312073),(1467,118210789040275),(1470,3468402264857574031380),(1471,12685000861),(1475,103366240837765),(1481,15237474527328594370598),(1482,117112082825397),(1485,31133234447846165530722324),(1486,134152566751365),(1488,140749770719389),(1489,45640750134110435691536404),(1490,544989986912116756),(1491,1153060607928934601),(1492,3481959),(1494,860283745827127432),(1499,54708505568571483967103049),(1506,9664077865),(1507,8560329696077853819015),(1509,1477220814515478536),(1510,124806717800596),(1513,3121273),(1514,17180385341),(1517,13208332683068834390054),(1518,959377233696587923),(1519,136904298651829),(1520,1134986279256465449),(1521,792725353370058887),(1522,900799095143538729),(1523,1026899886588960809),(1525,1121500773102297223),(1526,1139534415078768788),(1527,9297978755151536250903),(1528,9261364533069014925476),(1529,16980091054),(1533,16577634437),(1535,1098981675319574661),(1538,7896021713497137275014),(1539,125355601207437),(1540,1121500773102297238),(1541,136904768676053),(1543,1026941673467609245),(1545,3136320334185749331972),(1546,1477234008990973960),(1547,126037453485803870320500804),(1549,9076766473646993752159),(1550,140754200223957),(1553,12483698833),(1554,224306882363473),(1557,12986944727088862855199),(1558,37480722248671019093557292),(1560,118209782390943),(1561,4464364293807875080200),(1562,1531277205727518788),(1566,13208332681418425950249),(1567,7674777890300112208007),(1568,1139527817807634633),(1569,990909030104211589),(1572,1585320400853245984),(1573,1603350193733673028),(1575,1135043460573135024),(1577,283758665448914974),(1578,283760314716356638),(1579,66498779337645890406162580),(1580,968387732626989206),(1581,1711436584052031547),(1582,1711436584052023325),(1583,12544812900794873061458),(1585,13134568224769045602309),(1586,1040453574143418569),(1588,11437233557518913232918),(1592,114861087508179586625798212),(1597,139100503318676),(1610,10920724715757725982725),(1611,1040449725718405270),(1612,544979540276445192),(1613,4464607518428148318264),(1619,8560329699926614810760),(1620,73752887671172173986431108),(1621,111234678907652679548665902),(1622,1657393389127729200),(1623,9297978721614351212598),(1624,12987070831177568526409),(1626,9445687828371732676624),(1627,981902929958609095),(1632,1044949476249747589),(1634,1711471770639106140),(1635,29319919527918515347783700),(1636,76473782561661418051313829),(1637,7674750867053080666247),(1638,1040453574142902404),(1640,106397573627092320303743008),(1641,13134644785966536564809),(1647,2891897),(1648,7895918098815776423968),(1650,4612231009513811410980),(1656,1107986125593870486),(1657,13490364549),(1658,139103321890964),(1664,14429905044),(1665,12101519022649973981192),(1669,29319919527919614859411478),(1670,16980582646),(1674,544988887534608416),(1675,12147892357),(1676,10537279621),(1680,1657384043010195473),(1681,136905708314825),(1683,9187514494832574906515),(1684,13490184327),(1685,10671497351),(1686,1612345298024783945),(1688,4464548966684317450269),(1689,14429520007),(1690,14429593735),(1693,14429888659),(1694,10067525766),(1696,544988887400448032),(1698,118207433212039),(1699,1212551),(1700,9933308036),(1702,14429708436),(1703,30225949719762040749342724),(1705,73752887527039391577047172),(1706,1585320401322614801),(1708,544988887534764112),(1713,2535556245424471096730552237522982),(1714,86321730297989),(1716,1108003720128938134),(1719,1031445275242807497),(1724,1603340847884836900),(1725,29319919527921814218211350),(1726,1153024870847832212),(1729,1121517267790217349),(1730,11342684293),(1732,29319845718422569682706454),(1733,29319845718422571293335581),(1736,93090424327065744601137181),(1738,206716306645045),(1746,1031441426750709908),(1751,1108003719927685270),(1754,16980582615),(1756,1098995421161300116),(1757,11342610565),(1758,1121499673456427156),(1764,11342610567),(1765,11342626951),(1766,140752589652175),(1767,544969643463712790),(1768,139102651064477),(1770,103365905580191),(1771,93091900341310668878880788),(1772,92918800089223),(1775,1153060607928934588),(1776,15385134050509878386741),(1777,11363464596172743024660),(1778,1031445275242733716),(1779,1031445275242733749),(1780,118209647952019),(1784,1044928033289470087),(1785,125908377215123),(1788,1153060607123661005),(1789,936859236700815493),(1790,136904298799273),(1791,136904298799161),(1792,140754200477877),(1794,127008023060627),(1796,7933032307332180639879),(1798,120958427046042),(1800,120960709206197),(1801,14429905032),(1802,1108007568822427798),(1803,13490380935),(1808,117110136520868),(1810,118209782030471),(1813,136904701649097),(1814,1613957),(1815,51177306227249357905139280328783970310),(1816,140754200207543),(1817,136904567234743),(1819,30829748465705265861550086),(1821,124825059254940277282226198),(1823,1040435979809603750),(1830,1842018980395655174),(1832,123709689569481),(1833,135803981824147),(1835,14020088513049064284205),(1838,3456751633175545934907302571680848547242196996),(1839,126035128795205474451865645),(1840,113944468601473584639393799),(1843,1107986125593895081),(1844,13134644787066249322537),(1845,13134536697925339783204),(1846,19932323896),(1847,117111478722729),(1848,1098994319703179412),(1852,140754200223925),(1858,202315508604967),(1859,17181311037),(1860,1477255999693332548),(1861,1121499673456427141),(1862,70126110207819738898407560),(1863,4464566959640202780692),(1864,1837521980522930254),(1870,11437256077716543168550),(1872,92918531563652),(1873,13208364209366475923529),(1876,10846928735012546469897),(1879,12618036865013211799574),(1882,11437373169657520111635),(1888,4464548965584470253585),(1889,4612231007313512865809),(1890,117658348167263),(1892,959376683940782227),(1893,122060220211335),(1897,123709689569425),(1899,1585320401457225760),(1902,30829305680793252013326340),(1904,1008928926910234782),(1907,27203967239144242988359686),(1908,2656412220204165152772),(1911,1657385142522028080),(1915,12101501009351378804804),(1916,206716306628649),(1919,122060220588179),(1920,93091014604860055328464916),(1925,1783478785128718412),(1928,120960574890117),(1930,36573400627088853301493780),(1936,1108003718115508390),(1937,1204360),(1939,4464364293807875063816),(1940,136904567349449),(1943,1049464072335597765),(1944,89464975227449398050234376),(1945,118210252169382),(1947,14295302277),(1955,15100870713),(1956,14295416979),(1957,118211795378312),(1959,12282224776),(1963,118208171507848),(1964,107598198429891477224464425),(1966,161082346160172),(1967,135802303979684),(1969,1035941177416278183),(1973,14295474326),(1976,10067517575),(1979,11363757331797856657444),(1980,12544348975607361216585),(1983,9335178535360133824669),(1986,1711436585125765173),(1987,202317522141229),(1990,7646777942462797282206095755296812),(1992,87421107708039),(1995,1657368647565705263),(1997,13209409044479287418887),(2000,1657368647431487533),(2001,74357129229057799958372487),(2005,202316515500080),(2037,10920724719606218006533),(2038,202317387915335),(2045,202326044958791),(2061,89462761406485872389701668),(2062,30226798351064124178899015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67412886ad1699 0x334441809e833b 0xbf41428f770f82 0x20b2128c1ef0236) (w 0x294c2c08f7909b2 0x1f744d78823053e 0xea412887d50fb6 0x154192898d1192)) (q (w 0x6744c28e2b12ca 0x250c1fc82fd0482 0x13c40168931047e 0xce44bd80d5132e) (w 0x27a016c5050236 0x1561f287db053e 0x16404f8afd1639 0x3cc07d819f02c6))) (q (q (w 0x3c041428f7701da 0x25941f281ef00aa 0x93c08d835705fa 0x6766da899680ab) (w 0x93a02ac02d00aa 0x261401686dd09d2 0x15449883730656 0x250c5b7802c80ab)) (q (w 0x3044ed423f80aa 0x1b7473c887d131a 0x261402a8943005a 0x153a02ac965047e) (w 0x348c01680550a0a 0x25c2016c6dd00aa 0x275202ac02d1512 0x16dc43d423f8d9a)))) (q (q (q (w 0xb45b589708483 0x1f1c45080c284a3 0x207c45180cd1dee 0x10d41c483831106) (w 0x7bc33088a9013e 0x93c1ab82fd09a2 0x25c408d8627132e 0x343402a8965005a)) (q (w 0x93e12889850dba 0x93c4a18a19047d 0xf74016801f12e2 0x8fc23a8930847f) (w 0x8fe01689710dba 0x93e0168c1d12e1 0x1eb41e782810d11 0x7c2ff864103ee))) (q (q (w 0x1cdc016897109f6 0x15840a7836883ef 0x93c39d81f70812 0x13ec51880e11b06) (w 0xb44b8823f12f6 0x26cc63840e180aa 0x2c1a0fbc661135a 0xb7c5e283ef0506)) (q (w 0x198426888a30d32 0x279c498898503ee 0xac17287370e76 0x1ba44c68ca9004a) (w 0xf7402a89650d9a 0x25c428e85170ace 0x21f4070848b005a 0x25c436686dd0df2))))) (q (q (q (q (w 0x45c07540e1805a 0x38412d84fb020e 0x58a075c02d12e2 0x2f140648d470202) (w 0x228c48786990226 0x276445484350716 0x4064cb86611262 0x250c50c87251729)) (q (w 0x7c4b884d10202 0x9444c282e50152 0x25944b886cd0236 0x384053898d00aa) (w 0x3ac4bd802d003e 0x11bc2cf8402805b 0x29e1c5872080ab 0x38609984170a71))) (q (q (w 0xab2075c00501fd 0x99a080c56b0e06 0x46e330858506da 0xd0c1a0803d06f5) (w 0x142418e423f85fa 0x7de33081f70bce 0xd1a127ce011285 0x17da128c3430606)) (q (w 0x3a12dc59b129e 0x198c66642659a6a 0x1ce1c4807284cf 0x99e133813d1999) (w 0xddc0078043039d 0x50c29d85311a76 0xab60a18c5884f7 0x53c172c53b0901)))) (q (q (q (w 0x35220a7c4fb0286 0x4441cf8d3b170e 0xdac555430394e2 0xc764d986610bb6) (w 0x250a192cb4b178d 0x345c38f432b9b7a 0x168c73843439a56 0x26da090cc430242)) (q (w 0xdae2db856b0e06 0xdb62db856d1af5 0xdce2cb85ab08dd 0x8761c4821d0e35) (w 0x1a1a1bbcdfd12c9 0x15dc286437b8b3a 0x1b2c32c439b89e2 0xf3e01686ff0df2))) (q (q (w 0x2cfc21c80090679 0xb406486b71356 0x3266f983fb0c9a 0xcf606a8b5b132d) (w 0x147a1cfc39f1285 0x11ac40243ef90b6 0x82c1ce833087e3 0xfc62c983f08807)) (q (w 0x1c8221ccd2d0e5d 0x20b222ec6ed1176 0x39843a28e2f0cd6 0x1a7438180ef01ea) (w 0x397c4f085c50e42 0x23043ad82fd0716 0x58a230c8b71366 0x16ec2f2446b9356)))))) (q (q (q (q (q (w 0x118623084758992 0x15fc0ed85bd147d 0x120e2948c128903 0x12aa245c4d30ec5) (w 0x3b9c39744918822 0xf1c0dd8454893b 0x13266348f968957 0xab226ccbff1285)) (q (w 0xcdc4a144e9884a 0x10962128e08866f 0x250a05ec3fb0179 0x30244a141118222) (w 0xc3e18789428a2f 0x1c9437d86171aa5 0x1b1435b85210242 0xa92090c6cd0a46))) (q (q (w 0x27042ca8eaf0036 0x21844f789af0736 0x2fc2152c4f110c6 0x1334226439b8d56) (w 0x51c64b44cd88f2 0x150650487bc8a73 0x250a0fec1fd1285 0xcd44a143318662)) (q (w 0xcce1998942866b 0x250a1c9c3931285 0x4644a1439d873a 0xcbe19789428233) (w 0x250a082c1051285 0x1b544a14115822a 0x15ae36d89428a9f 0x250a2b6c6d91285)))) (q (q (q (w 0xc2c4a142038406 0xebe18a83ae8617 0x250a194c3291285 0x8144a1430d861a) (w 0x82e1058942840b 0x83a106c20d1285 0xc5410b420f862a 0xeae1d58942842f)) (q (w 0x250a2c0ca711285 0x2b6c4a1458394d6 0x164e55689428b13 0x250a1fcc31507f1) (w 0x2e544a14595970e 0x168e5ce89428b2f 0x250a1a5c34b1285 0x2d9c4a145ab96b2))) (q (q (w 0x179e5e689428bb7 0x250a30bcc171285 0x22744a14625980a 0xd561aa89428c63) (w 0x250a320cc7b1285 0x2f744a146479476 0x1a1e61889428c93 0x250a344c9cd1285)) (q (w 0xb744a146cf996a 0x1b565f5894285bb 0x250a36cccf31285 0x3a2c4a146db9bce) (w 0x1c6e58c89428dbb 0x250a38fcd7d1285 0x270c4a147259bd2 0x1d6671089428eab))))) (q (q (q (q (w 0x250a3afce0d1285 0x34ec4a147639c22 0x1e2668b89428ecb 0x250a3c5cbb71285) (w 0x39bc4a147ad9d92 0x1ef67af89428f63 0x250a3bcc7791285 0xc4a147c3981e)) (q (w 0x1f1667a89428007 0x250a046c08d1285 0xb5c4a147cd9396 0x1e763ce894285af) (w 0x250a084c1091285 0x14b44a143998732 0x1f3e4c389428a5b 0x17f2307c60f1285))) (q (q (w 0x354c4a145fd862a 0x6560ca89428fa3 0x250a2f8c5f11285 0x18fc4a147d597be) (w 0x1d463a889428c7f 0x250a33ec67d1285 0x1c244a147dd9196 0x1b2636489428e13)) (q (w 0x250a182c3051285 0x18244a14447888e 0x82610489428c13 0x250a1d0c3a11285) (w 0x9ec4a1433f867e 0xc0e181894284f7 0x250a1a1c3431285 0xc5405e44038806)))) (q (q (q (w 0x4860908942817b 0x3c9a18ac2fd1b21 0x16143cb47e185d6 0x1c7e38f875e8f2f) (w 0x299a3afc58507d1 0x1dfc09b83b3076a 0x28d23f2c0070e96 0xd3a3f4c0fb03da)) (q (w 0x118c19343c98792 0x23043ad88b701f6 0x864163861e88c7 0x197c34b844b0d5a) (w 0xb3412e83dd03ce 0x2f2c3f08ab909aa 0x10ec37482eb00c2 0x22fc56488c10f76))) (q (q (w 0x91c37988bd114e 0x1ce46ef80dc858f 0x22fc4fc846081bb 0x11861ac857f0dde) (w 0xfba0bec55d02f9 0x11ea30fc4fb0dae 0xa5a23dc42b1bf6 0xa5e33086691eba)) (q (w 0x1b0408b85fd0c45 0x2c922fec51f0a42 0x332c6b446ad822e 0x3c441b447ef885a) (w 0x155450186a90fde 0xfd627d84e107ea 0x10b42a4819908dd 0x3c44083800f028e))))))) (q (q (q (q (q (q (w 0xff4007419987ea 0x148c35484df0a42 0x137e1fa84fb0332 0x172470a80e50ac9) (w 0x1aac13e84df08de 0xfd40cc85230d52 0x4f42a440e589f6 0x3942cc858d08de)) (q (w 0x116476580208333 0xff433140218a3a 0x17340ba80210a4a 0x11bc7288cb70a92) (w 0x3942cc858d09f6 0x1d540ae40218332 0x39636c8d290f02 0x5d617e83590689))) (q (q (w 0xcd20ccc0d5132d 0xcb213ec6a90d72 0x14a43f2432d8716 0x1a9427a83450682) (w 0x29044f7818e8683 0x8840968344831f 0x2941b9816e8443 0x1841ad87e0814b)) (q (w 0xfd608c8d4682df 0x62a13ec27d049d 0x119437d418b8bf6 0xcca232c6cb0c9e) (w 0x2021d5c3ab0222 0x9f431880230c9a 0x1bfc3db81631a8e 0xd02127c24f0d72)))) (q (q (q (w 0x1340eb43418d42 0x1360a0834d05a6 0xd6416082c5062d 0xb4e1718697058b) (w 0x1daa26fc1131b49 0x37cc4d584590852 0x1164321836707f6 0x26ac27d83fb08be)) (q (w 0x19344ca43679be6 0x14a624285ae89c3 0x394429484e10179 0x19ea2a4c4fd06ce) (w 0x18c4f98201090e 0xd9c36083fb0dae 0x26ac3b0854880c7 0x11ba031c0631be6))) (q (q (w 0x14642354549895a 0x1a8c10f446b9be6 0x2974586832110ee 0xe2c46088b50eb6) (w 0x24ac4bf89050dda 0x87c05745198c0e 0xc840f481ed0d46 0xb8c033421f864e)) (q (w 0x1c5c26d830680cf 0x237c23880de864f 0x1a641b582eb1436 0x240c4cd8067064e) (w 0x87c1c583830712 0x23043ad84c309de 0x27e445a8a5d135e 0x1bb445e88a7117e))))) (q (q (q (q (w 0xe2c2bf875281bf 0x242406f88f8843f 0x146437688b7043e 0x190c01989970c0e) (w 0x2f42c5800f01da 0xfec2358f111bca 0x13f41b38e5109f6 0x1522031c0631be6)) (q (w 0x19444f9845b090e 0x13f436083fb0dae 0x2f61b38df31356 0x1b0422d86130a91) (w 0x121c2fe854681bf 0x1af436b846f101a 0x141400f446b89fa 0x1b0436b862309b7))) (q (q (w 0x1bb417588a48a8f 0x5c303892911d6 0x13742a3865f132a 0x18c06f864d08d6) (w 0x130c4d584fb07f6 0x2f46f984fd06ce 0x5c001852880c7 0x464064899512f6)) (q (w 0x394405e80630db6 0x1b1427e84fb06ce 0x2f600b897a80c7 0x32624284ed0506) (w 0x25cc481821f12f1 0x19c193869881bf 0x237c23a84d705d6 0x87c1c1890911f2)))) (q (q (q (w 0x135c76043278ea6 0x22dc19388f3121a 0x22f445388bf13f2 0x260a193c6070dda) (w 0x37c19383678a32 0x32422c8429101a 0x1bb445b80330ace 0x39441f540c98c0e)) (q (w 0x35bc1fd85910b32 0x4346f9800f00e2 0x30fa193c6d700c6 0x13c01343eb89ba) (w 0x19c1b8402788b2 0xe0c1c4890911f2 0x742027c753043e 0x16f40278921027e))) (q (q (w 0x35042f2855b0aba 0xd9c01384c30a52 0x229c1f5880d01be 0x22dc45f88bd13f2) (w 0x3b406486ed0166 0x181c03880330ace 0x13e321842e804f 0x1164406855b0a51)) (q (w 0x51c21684250a86 0x13b2013c02700e2 0x1214029c0531506 0xdc0cb845b0506) (w 0x36942cb80270ca2 0x3c1938071009e 0x35bc36b810d1be6 0x9e1fd806309be)))))) (q (q (q (q (q (w 0x3c19384ad00a5 0x121436b810d1be6 0x116a01bc0631ade 0x9c038803709c2) (w 0x1b5c0868df3001e 0x117a01bc3fb00c6 0x1c4013803709c2 0x4341fd8df3001e)) (q (w 0x11ba013c0630dae 0x1b41f5403789fa 0x29745ab8532809f 0x16ec33f841b135e) (w 0xe601c874e80a7 0x19f2031c0691a89 0x125c65b406d841a 0xcc39740b388a2))) (q (q (w 0x140c0a5854a8193 0xf422a40df8dce 0x1a7c72f413f956e 0x7461d4872e832f) (w 0x340a032c4d100c9 0x11ba141c44d0936 0x1b4c0138dcd07e2 0x2e9c06a89710b36)) (q (w 0xc9e39c80ad12f6 0xf4a06ac0d512f5 0x1ce450043679062 0x2b406a897086e3) (w 0x3721b8c37107a7 0x1ce4369872d0e16 0x2b406a82bb12e2 0x41c46a40d586e2)))) (q (q (q (w 0xaac01b8c2317da 0x17dc3568df909d6 0xe9c5f983d304b6 0xdc415d80d5072e) (w 0xcba01bc3270e72 0x13e475740d58406 0x80e1d989be81bb 0x6b406380a10301)) (q (w 0x15dc2de82da818f 0x1aa4163418189e2 0x4a612386e90252 0x175a0d6c703096d) (w 0xe212dc60b0bb2 0xe622684450026 0x251a155c57708f9 0x138c48642bb995e))) (q (q (w 0x2c444a342db8f36 0x29bc2168d68864f 0x1f3c3248689001e 0xdc627d87b1004e) (w 0x13ec08c856b051d 0x1c92147c97b06e2 0x3c1cf839302fa 0x15c3b1856b0e36)) (q (w 0xa3a0bec1191a9a 0x15c1fa817d080a 0xd2c62f428f92f6 0x1d5a1a5c2fb0d4a) (w 0x23244c6850d0506 0xa0c2b686228507 0x117432f834b0442 0x1f9c2f389551246))))) (q (q (q (q (w 0x22dc4d689ef1182 0xa0e37888bf1592 0xa0e1418585121d 0x24c47a384cf132a) (w 0xe7c1bf802500b2 0x25c44b280230b2a 0x34040b189971a9a 0x26146dd87c50db2)) (q (w 0xd2e147897b022a 0xcba1b8c765001d 0xb3c1994393873e 0xd2c1b843d38a9e) (w 0x121c22c434b92f6 0x79c19843eb891a 0xd6c12f86af0d8a 0x16403789310866))) (q (q (w 0x1d7c4b8425f828e 0xdfc4ca80ed121e 0x133c4ca43fb899e 0x3cc412f8992885f) (w 0x1bc49880591cda 0xfec2178955178a 0x1a403789311e8e 0x351c0b086150222)) (q (w 0x51c4c280ad132e 0x97e4bd828f0696 0x28fc2f280bf11e9 0x1a46a381110f36) (w 0x1bb445f89f907ea 0x3c03a88f4851f 0x27e451f85e5017e 0x25c205fc6ed117e)))) (q (q (q (w 0x2fe05f834b8aee 0x2fc1fdc6c902f9 0x259205fc765051e 0xdfc1cf89710506) (w 0x8c2ca80251a9a 0x3b2c1fd800f022a 0x1643b280bf0b6a 0x243a05fc35b0672)) (q (w 0xa0e4b288f51d86 0x1d62ca8075073e 0x25ec30480bf1261 0xfa44b440bf84be) (w 0xa540cf8feb03e2 0x1e6c38e87210e0a 0xcd41bf839f0ada 0x414187817d065e))) (q (q (w 0x23043dd800b01a2 0xd6c37688b71366 0x1c1414b41f183ce 0x15c3cd871d0e42) (w 0x1654012837f073e 0x1bb445b89b30022 0x7c4007402586b6 0x97410d802503e3)) (q (w 0x3c9c37688c10f76 0x96498805906b6 0xa3e2f485b51d95 0xa3a14ac1110725) (w 0xfd4034879b11c2 0x1bb445f89f9004a 0xd6c79381e7052a 0x1792012c0591262)))))))) (q (q (q (q (q (q (q (w 0x1e6c2a185b51606 0x27e404083f50092 0x50c14a86ed117e 0xa3e498835b00ea) (w 0x1d4147806903e1 0x9740f38609004a 0x23043dd80bf1e4e 0x16412f897b0dda)) (q (w 0x2d7a012c93106b6 0xe742ca80810e7a 0x25540a48355109a 0x1d638786e90bba) (w 0x2fe4a2878b1299 0x17943e686c51835 0x23f44fc81110006 0x134c3758ec3117e))) (q (q (w 0x3b0c1cf88fc8007 0x251c47280bf0006 0x1243a889450576 0x51c1fa8069008e) (w 0xdc2001c70f00ea 0x94001807100f2 0x195a001c25f12f6 0x45408c8709088e)) (q (w 0x5241aa815f0be2 0x964bd86e90dce 0x10b42a185b51a61 0x4540828a11001e) (w 0xe74104404782be 0x51c36c800e80eb 0x76c02380bf827a 0x14c42c088fd1226)))) (q (q (q (w 0x2fe05f897a808f 0x28942a185b5147d 0x45408c81050f36 0x2fc541815f11c2) (w 0x14c4012804706b6 0x24c412f897b0b02 0x32c44b240258006 0x13444ab40478b6a)) (q (w 0x9466f85e5008e 0x97c08881190f36 0x27bc3c240478b6a 0x152c37584ef116e) (w 0x51c07686e70e12 0xee41718854817f 0x299c0ed84a9094e 0x1d2c6a085e50ffe))) (q (q (w 0xf9c27a84c5000e 0x229c28a850f0e5e 0x22dc45e8a5713de 0x1bac1f4838d070a) (w 0x25ec01980bf11fa 0x44408c879b01da 0x1d5405f894504be 0x2fe12f8cdf12f6)) (q (w 0x1dfc09b83610965 0x32c439780070b7e 0x1454019896507ce 0x3c14c850f09ea) (w 0x1c7446087e719be 0x26cc4f7850f0d3a 0xd6c23e86ef116e 0x45407680bf04be))))) (q (q (q (q (w 0x44408c879b020a 0xf340eb400784be 0x1b3c050c0a10156 0x13446a081db122e) (w 0x3b0c47489570bba 0x1d5450281110f36 0x1d540a3811912ae 0x97c4bd8047000e)) (q (w 0x562003c0251262 0x1c0b140258292 0x139c48340038006 0x350445b857911fe) (w 0x3b40f38b030dd6 0xb3c2a786470b12 0x97c4708003132e 0xde42bc88de800f))) (q (q (w 0x2b2445b83e50c2e 0x1bc44c68965117e 0x1c023c95506b6 0xc4cb82cf1262) (w 0x15e437e400784be 0x251447f88e706b6 0x1c3438046817f 0x265c167893112f6)) (q (w 0x202003c25f0006 0x3d5c2ea85951f46 0xdcc0d3803b0286 0x1e743e186c5180e) (w 0x44408483ab05ae 0x153c4bd8399000e 0x1e0018997059e 0x1cc40d786710129)))) (q (q (q (w 0x152c2da85e50ace 0x22fc0ac89f90092 0x2c0c00786eb028e 0x654362820d0416) (w 0xeac16b879d066e 0xb3c2a781110212 0xd6c16388de8077 0x16d42f283270af2)) (q (w 0x27e40ac80490a96 0x1bac00788bf028e 0x2fc362830f041a 0x19041e9832f0f9a) (w 0x2c0c01d8505059e 0x1264268354808f 0x25646f816f11f9 0x15e46a081df11e9))) (q (q (w 0x82c02480bf012a 0x196a024cb0303ce 0xcc401786c50866 0x3c0a380490bb6) (w 0x153c4988115020a 0x1c01d8505059e 0x1ba44bd8003132e 0x1c498804704be)) (q (w 0x25ec12f8003132e 0x41418783d2800f 0xb3c0368264805f 0x25ec0018997005e) (w 0x2bfc1d0403b800e 0xc2c2c484d9180e 0xf2c0518096808f 0x12600480690156)))))) (q (q (q (q (q (w 0xa404acbad050d 0x3c2ca80750cfa 0x308c1e880470092 0x17744bd803b0732) (w 0xbc167854f04be 0xee0018997000e 0x1d4014809507a1 0xc340078c230b2a)) (q (w 0x4441d582d700c6 0x153c4bd80070076 0xc4cb802f059e 0x1c1fa8970800f) (w 0x1d5400f832e8077 0xc4cb82cf0076 0xe4bd8609000e 0x26344b88ad512c9))) (q (q (w 0xe7c38f4007944e 0x177439e82db0222 0x444046403b8ace 0x3c0a38dd8808f) (w 0x12601782cf01aa 0x1952046c1fb12e1 0x7f42c1826f0476 0x23204ac06f1baa)) (q (w 0x22401d8567008e 0x4bc2f7403b8dd2 0x1bac45f89f90fae 0x17e415840478222) (w 0x2540fe86730bb6 0x256167854f1baa 0x27bc4b888c90a29 0x281c24486eb116e)))) (q (q (q (w 0x4540078047012a 0xbc304804901da 0xbe01d86e90112 0x25944b8878b1319) (w 0x265c01d8a070912 0x1a023c089005e 0x1bac45b89ef1d0e 0x4bc12d40078112)) (q (w 0x19a416e89651246 0x1c8414187050cce 0x22fc4d989f90e3a 0x177439e86eb116e) (w 0xdfc17782b30dd2 0x1c102829507b6 0x177439e803b008e 0x182401789970dd2))) (q (q (w 0xe12f897b0006 0x1b7c4b880c11319 0x18244b289950112 0x1e4bd825f0006) (w 0x2654017c6df097d 0x1e4bd8003000e 0x1c4cb8db51329 0xb72003c97b0006)) (q (w 0xfd40be403b8142 0xe0018994808f 0x1263b2878904c9 0xb6c4708cc712e1) (w 0x375411680e88113 0x2241e0827b039e 0x13bc28085b50806 0x10c2298ecb0d8a))))) (q (q (q (q (w 0x51c6a3816101da 0x18243b28659001e 0x114a021c0470606 0xb4195815f0d8a) (w 0x10a023c60f0dbe 0x1edc3078db50dbe 0x1162021c049005a 0x22629f85610512)) (q (w 0x22416185650165 0x196433b8c0702f2 0x11c35f86c5061a 0x1b74036867d0b2a) (w 0x2c024802d0c1e 0x16b408a8d4d00ea 0xc0c6da8e2d00ae 0x158421b82c2808f))) (q (q (w 0xca4311867b08d2 0x18242d186590d86 0x1d47168d4d008e 0x1edc0218009022a) (w 0xc0168db50c1e 0x97c2ee897b000e 0x247c01d88f08007 0x17bc2da81db03be)) (q (w 0x242c26885dd1962 0x1ccc2ca8162800f 0x10e3c789948077 0x20c41e840478006) (w 0x4ec2b68b530426 0x8c312800f0666 0x14ac6a3816302ba 0x11a024c32f0006)))) (q (q (q (w 0x3a02bc32b0a5a 0x35402b830f1b92 0x3a01dc03b0092 0x8e6a381630046) (w 0x4c427887df1325 0x1264aa801f1246 0x1b640078649008d 0x93a02bc9dd1a8e)) (q (w 0x58c03e80570e76 0xb4024405793ba 0x93c16e85ab0762 0xc4b2873b04fa) (w 0x25c2024c93100ae 0x189415c801f0eb2 0x351c02480030a56 0x25b2036c34302ba))) (q (q (w 0x1d600180490f1e 0x58c3648d470101 0x12415c80748113 0x15c03680890006) (w 0x1eb43648ea08093 0xa6c4b8406d82c6 0x12402b800300da 0x1c8423a83188093)) (q (w 0x1244c240578afe 0x243c6c5892280db 0x7c3ac407592aa 0x14146a3815d0c4a) (w 0x1d204ac0030a56 0x1d63cd897109e2 0xb3c4cb839f012a 0x1b6001806d0076))))))) (q (q (q (q (q (q (w 0x2562b381210f35 0x1b407283430111 0x57431f81be8113 0x15a04bc06d02ca) (w 0x22dc45f89b313f2 0x28617782b30dd6 0xec1bf82cf132e 0xec1cf890f0006)) (q (w 0x1b643c040a3932a 0x24452f40bf82ba 0xf9c02b8f0b119e 0x358c29382a507be) (w 0xacc05f896509a2 0x25c4177822309e2 0x2244c98955121e 0x24c4051802d012a))) (q (q (w 0xe7c1bf8003012e 0x1b401d82cf132e 0x164a024c049130a 0x247a011c0490046) (w 0x56409281411b12 0x242c001804909e2 0x258403c803b073e 0x8c4c789890f06)) (q (w 0x26143cd80030016 0x8f41cf82cf132e 0x124185803b05de 0x1aa4117400b9262) (w 0xec1ce800b0fa2 0x29d2005c0490616 0x1de44ca85170daa 0xec1ce884d0016)))) (q (q (q (w 0x1f7453b400b8092 0x2c73386110d52 0xc2c01d82ef12e2 0x284480400b8092) (w 0xb3c4cb800306fe 0x2c000803b073e 0xc12005c003130a 0x124005802389b6)) (q (w 0x8e01180488017 0x12400587d51329 0x401189708017 0x2862005c0030016) (w 0x8e00580030002 0x19fc1a38bd50105 0xbfc3f3878d0d02 0x2b74422403b91b6))) (q (q (w 0x3312024c33d00c2 0x79c09287bd0076 0x19842b981611246 0x25943d180711a52) (w 0x3c07682eb0092 0x1edc37c8115020a 0x44448785850e76 0x24c41118f470332)) (q (w 0x2554001888b0536 0x8c50c89950faa 0x2e8c4b2403b8016 0xec47a82a71ee2) (w 0x2654487873b0b0a 0x44408a80ed001e 0x8c50c8199020a 0x2612011c0030016))))) (q (q (q (q (w 0x265c70b8d2900ea 0x4640888003067e 0x454082800f0046 0x2c08c80430016) (w 0x2864005403b8006 0x1b542d588e48093 0x24449883bd083e 0xf7c1f3882d0536)) (q (w 0x60402988230b6e 0x21042ab85271736 0x9543cd84d11076 0x261420a819909e2) (w 0x12408c811101da 0x41400780230006 0xec4b2800b022a 0x19c62e87c680db))) (q (q (w 0xf7c233893107c6 0x16ec06b88a711b2 0x210452985270b6e 0x259412a84d10aae) (w 0x13c44c2890f02e2 0x444076806d0332 0x12401d80230016 0x44b0406d8006)) (q (w 0x1b4024803b0006 0x4003800e80eb 0x27bc4318b9b024a 0x45407682550f36) (w 0x2c08281190222 0xc01d80490332 0x2602003c07500da 0x12403680070002)))) (q (q (q (w 0x24c2001c0030046 0x464023400780de 0xb44c9400b8016 0x163a001c0030016) (w 0x2e17e893113b2 0xf3a011c3e51895 0x243c4aa86e102ce 0xef4026403b84da)) (q (w 0x16d42de8ec501ae 0x255438389650aae 0xec278852b1326 0x26142bb890f005a) (w 0x27fa01dc03b0e76 0x37fc4988e6903de 0x26340c5896506ee 0x255439d8a1f0d96))) (q (q (w 0xe2c01689851326 0x11e001803b01f2 0x2634719876712c9 0x47c3908c5d0cc2) (w 0x297446c899312aa 0x11c560883b14a6 0xb401d838b0b0a 0x10fa01dc4f10006)) (q (w 0x2c5cd80d70326 0xf7c1f3882d0122 0x16dc2dd8ec50a4e 0x14ac001855709a2) (w 0x1d2421f404789e2 0x271c05c404981da 0xb9a026c349001e 0xe2c19680570d36)))))) (q (q (q (q (q (w 0x218c46c804d121e 0x20ec4f78a5314ba 0xc694804904aa 0x58c03e88f48093) (w 0x2df468580ed03ba 0x14ac76289230262 0x11c4b2804909e2 0xb44c985770076)) (q (w 0x174408d898c808f 0x78c6ff89d912ca 0xc01d82fd09e2 0x12602389850e76) (w 0xddc3d1809d1261 0x2b32026c02d1326 0x276426a80610446 0x64c16f88f51262))) (q (q (w 0x2632036cad1072a 0x21242e889ad0046 0x248c09889c90016 0x1054024890f00da) (w 0x264c445873b009a 0xec0168003130a 0x1dbc22d4023808e 0xc6c289890f07ba)) (q (w 0x2a64390869d0716 0x220414f8a5311ae 0x15dc33081e71af2 0x1abc4c2898d018a) (w 0x194c03f8a231326 0xbc36f8003005a 0xddc4b2802312f6 0xee19c800313b2)))) (q (q (q (w 0x243c1a4873506f9 0x3140f3817b0716 0x288c4c986af131a 0xbc4b2865300fe) (w 0x25ec36f802d0006 0xee01d83390046 0x3ca44c987471319 0x8c4bd802d0006)) (q (w 0xee01d893112ca 0x11e09e84531e45 0xec4b286e512a9 0x34f201dc02312f6) (w 0x1260a486151a4e 0x315420886390b8d 0x107c658876900ce 0x27e445584570d1a))) (q (q (w 0x26cc72f89b11592 0x1ecc3dc87bb13de 0xbf4111825d0f6a 0x13442bb895507f2) (w 0xb4024404d80c2 0x24c45e2804c8093 0x1b7c060898d005e 0x12447a899312f6)) (q (w 0x8c4bd802d0006 0x3a024c03b0876 0xb4693853b1ee2 0x13468c8a6e809b) (w 0x10ec011897b121e 0x2762036c0490076 0x76c489891b005e 0x30426887730c06))))) (q (q (q (q (w 0x1340a481430dbe 0x124036803b0876 0xbe001802312f6 0x36140078a6f1b95) (w 0x26340c58047121e 0x1bfc01680031326 0xf3c50e86cb0d5e 0x25ec0178b450dbe)) (q (w 0x8e01d843b0046 0x8c0cc819d12f5 0xf040bf84bc8047 0x5741d28397020e) (w 0x494098892307da 0x2594419846f0016 0x1acc0118003003e 0x343435b8b310d6a))) (q (q (w 0x6744bd80a901ce 0x264c4cb87370dfe 0x28ac394402f805a 0x11e1db84088077) (w 0x1c9c33c82f106cd 0x2fcc10b81c68093 0x12439583a5072e 0x11c29281171186)) (q (w 0x6942e8803b0b4a 0x67437482790006 0x1adc35987371c62 0x2552023c9971a1a) (w 0x1cdc7188047005e 0x38c44aa402f932e 0x1e8a023c9970e6e 0x17ac436875b0c32)))) (q (q (q (w 0x3b1422c88e10986 0x1c46948429009e 0x2cc40018e53001e 0x11bc21d810d0dfe) (w 0xec2b383f11882 0x343435986b7004e 0x11c0ce86e904f2 0x1cdc01789e91262)) (q (w 0xec37f8f2f132e 0x343435986b7004e 0xbc0ce86e904f2 0x8544c289970e6e) (w 0x25c2017c02d1326 0xbe017803b8046 0x3daa023c0ed1bc5 0x13601d8049951e))) (q (q (w 0x572027c11304c5 0x3dac487838b008e 0x27641118345024a 0x264c017800305fa) (w 0x1f6c3f1803b005a 0x11400740479262 0x3d3c2fa853b008b 0x255449183bd0282)) (q (w 0x23d434a812e80db 0x6c42de8ad30bda 0x38c45a284d100da 0x91203ac03b12aa) (w 0x187433d828105e2 0x12fc23286b50802 0x1d419c80470c9e 0x1c3c016802712ca))))))))) (q (q (q (q (q (q (q (q (w 0xec366801f005e 0x243a03ec8670046 0x147c0898567014e 0xad41ee80838a4a) (w 0x222c54289850d6e 0x19842fd88d70006 0x105403e898d005e 0xec366802d1326)) (q (w 0x235c04180028113 0x1f44c6802f0cc2 0x20e35b803b0d9a 0x32a4423851d0bed) (w 0x1adc01d86cd17f6 0x25415a8984812b 0xbc37a808307ba 0x10ec03e898d0bf6))) (q (q (w 0x2240168993082a 0xe2c2bf87208107 0x4944e389de8113 0x2244878f6b1b0a) (w 0x10540418b69168a 0x14ac01689930006 0x2634330884b11ae 0x20e017803b00fa)) (q (w 0x194c03f8df10595 0xce4041809592ca 0x20e011801f005a 0x255403a8a1512c9) (w 0x219c01d86cd0106 0x134044890e8107 0x1d47188965168a 0x1984041804712aa)))) (q (q (q (w 0x235c433807d131a 0x11e01d802f0006 0x13dc11284790f3d 0x14c56f869d09f2) (w 0x13444cc8b93088a 0x2d1476289b3135e 0x38c40d8886310c2 0x14ac4aa806d00ea)) (q (w 0x9c4b284151046 0xc0178e69131a 0xb44c98047053e 0x3dc45e2404d8076) (w 0x164083825d001e 0x1d040b0853b02ba 0x88c00189d9008e 0xec0168993009a))) (q (q (w 0x494005406d9262 0x2634013896500da 0xbc01689931cd2 0xec023829f0006) (w 0x20fa005c931009a 0xd7c0ec8a1b0e06 0x9bc17b8a0711ea 0x243c007838b00de)) (q (w 0x3b408981170ace 0x7d472985250a3e 0xb9c30683dd0432 0x312c5ed857d19a6) (w 0x1adc4c685fb0cc2 0xc0178b690ba2 0x2ea414f8023003e 0xb44c9800b008e))))) (q (q (q (q (w 0x2a02026c03b0d9a 0x1344097844b0226 0x10540268b4506ca 0x11c411802d1326) (w 0x25401d89230262 0x8c00f802d0672 0x96475440238016 0x1054225836b1d0a)) (q (w 0x312c5ed857d07c2 0x26344b284d10cc2 0x38c43b88a15168a 0xb44c9802f12aa) (w 0xa7c411803b0d9a 0x91c02388a71752 0x4d401d402f8016 0x3c4e38f48808f))) (q (q (w 0x8c023806f00ee 0x2e01d800b005e 0x13ec22985a914dd 0x283c6058f370047) (w 0xec366800b12f6 0x302c0118427005a 0x1b34005897b141e 0x24c2005c02d0076)) (q (w 0x1d6c4fa402384e6 0x3d2c699800e805b 0xee702800e805f 0x131c028852f0f41) (w 0x1cc169880702ea 0x7b40f786290e7e 0x22f445388bf1592 0x3be446087e703d6)))) (q (q (q (w 0x13dc27c835905fa 0x15bc22440478706 0x299c02f801b099a 0x11c4fa80cd110a) (w 0x13e427b803f0706 0x2b2445b89b30d3a 0xa143f381eb117e 0xbf477c88c10eb6)) (q (w 0xc04655403f86b2 0x1fac4508249105e 0x18a43e087c71d6a 0x11e0f781ed05fa) (w 0xa8c333854d2039 0x3e140e185c513c2 0x1d6c1c187050406 0x22d44d788b71366))) (q (q (w 0x3be446087e703d6 0x30ca026c35905fa 0xb4c10d82e30882 0x22dc20a804d008e) (w 0xa1445e88a70fce 0xbf477c88c10eb6 0x7bc0f6803f06b2 0x1360988e3a808f)) (q (w 0x1cc2028c01901a5 0x4fc397406d8736 0x11fc150406f847e 0x15608e805480e7) (w 0x68203ac35712b5 0x76c353407d959e 0x25622780b28107 0x44204bc1ed0c51)))))) (q (q (q (q (q (w 0x10d41d1409d821e 0x28e17889308143 0x24c2053c2f31261 0xbb449840a983fe) (w 0x2e617b89308167 0x24c205fc6451261 0x1fc49840c18c96 0x1de03b893080ff)) (q (w 0x24c2035c06b1261 0x8ec49840c58462 0x35611c893081a7 0x24c206bc2011261) (w 0x8dc49840e5840e 0x3a6137893081cf 0x90a082c2751261 0x91c1074109848e))) (q (q (w 0x446123865c821f 0x20208ac2470cb5 0x340634081848e 0x186c154810e801b) (w 0x1fc22d40c78c42 0xf440628b7e8233 0x46e0a883c5069a 0x1a5c7f682e90cdd)) (q (w 0x169c007411d8946 0x2a4426411f80ee 0x3c82054c0231c7e 0x104403941218dce) (w 0xa6014810e80e7 0x2cf209ac3590005 0x397414586691572 0x23043f388b7063a)))) (q (q (q (w 0x2a9c0e480430dda 0x3d407783b3076a 0x22cc07e875b01da 0x248c376838b1182) (w 0x1cec4bd899712ca 0x1ce409a800305fa 0x1b5c0274043849a 0x1ce44cb831d131a)) (q (w 0x4de37688b70226 0xdfc62b86af009d 0x243c2ce8113026e 0x10c12681350f26) (w 0x1dc79b404392aa 0x4d60038160809f 0x3d2209bc00f028a 0x1143a6413b8276))) (q (q (w 0x44c4638f6a808b 0x4ec09b414583aa 0xb647994137809e 0x3542ff80850c76) (w 0x14ec30a8722810b 0x2820b2c1491a02 0x1c69941678cc2 0x39c0a9834c82df)) (q (w 0xc94660800e82a7 0x190c2ff82d50962 0x5c621586e30eee 0x22da0bcc37f0355) (w 0x5ee1ae86ed02ce 0x1bb4076831d116d 0x2c5a0bec3591166 0x39605f85ff01ca))))) (q (q (q (q (w 0x12520bfc4051691 0x3b8429185210b62 0x9c40eb41818ac2 0xc44054418b8a86) (w 0x28c0598217050e 0x30406a81050046 0x53406a8a608153 0x38140b841058292)) (q (w 0x5c679b874c829b 0x47a0c9c4b51ec5 0xb44084419581aa 0xc4c0a585a706a2) (w 0x67609d800e8333 0xb8c0e582c11441 0x7400d89f48343 0x61c7c28c528037))) (q (q (w 0xe0c04b401d8cc2 0x1d6c3f38a351bc6 0x213a0c3cd951182 0x128429a41a58706) (w 0x7d430641a78a6e 0x15e478a41ab8cda 0x6fe0f7835d01f2 0x8420e3c0271315)) (q (w 0x64c77f41c986b2 0x434017419396ee 0x243a017c4fb00fe 0x4361bf83a7062a) (w 0xac20e5c21902e9 0x29e06b808b014e 0x1e0038077001d 0x1ae073806b01d1)))) (q (q (q (w 0xe6079850b0071 0x1d3c0f280151829 0x172c096812700ef 0x3a4401c88b3146a) (w 0x350461585d90af2 0x23043f382fd06b2 0x365445f89f91592 0x19fc23340d789a2)) (q (w 0x15a42ba80391f0e 0x6e41d983c7039a 0x22fc4fc8ac90fce 0x118c26888bd114e) (w 0x1d6c2e280f306b2 0x1242079cd951182 0x1794748812d8cfe 0x4fc0db81bb1c9a))) (q (q (w 0xd642e280f308aa 0x23043ad87e7116a 0x13446ca88bf13f2 0x73e1468fa081e7) (w 0x7661d983b504fd 0x1de2b480771d21 0x79403b803915f5 0x17942b4812d1d22)) (q (w 0x4fc0db81bb024e 0x3cc0e781d908aa 0x22dc1ac80d703b6 0x2b2446087e7116a) (w 0x22f445388bf13f2 0x12aa03bc4d11b2a 0x22fc4fc88c10fce 0x1132079cd411b2a))))))) (q (q (q (q (q (q (w 0x144400a84f300ca 0x3ec00d8a350a2a 0x22dc4f788c10eb6 0x1966ca88bf1592) (w 0x1792096c4c50885 0x107431741b781e6 0x76607c87968377 0x305400a80131469)) (q (w 0x13d46f040158036 0x29e33980a683c7 0x1a6c6a7867f0375 0x1c8438e86671552) (w 0x26cc2bb8af5035a 0x6ee05c83d0835b 0x7961ec80b3069d 0x28d40d283890465))) (q (q (w 0x2220f8c3591166 0x2fc04241f58cc2 0x4641ff803a810b 0xd8c069842b0182) (w 0x54268838e83f7 0x22fc56488c10eb6 0x7f66ca88bd114e 0xd1418b81b901ad)) (q (w 0x23043f382fd06b2 0xf940fb41ff9b2a 0x58c09c800683ef 0x3844468edc8273) (w 0x26fc2de804d076a 0x105c02d40e1935e 0x132c785885e80b7 0x7e406d8cac8403)))) (q (q (q (w 0x22cc0d287a50522 0x2234151874b146a 0x26bc460875b06b2 0x365445e88a7116a) (w 0x740f841a588c2 0x1422a80ff0992 0xd643ba87ab0122 0x26cc460875b0fce)) (q (w 0x365445e88a7116e 0x3fe20c82be800b 0x3fc09685b90939 0x7c62bb8cb108ae) (w 0xc1c18083830f91 0x2b7c020825d05c6 0x227c0e880c300ba 0x16e40da87d3105a))) (q (q (w 0x23043dd812d078e 0x115c45e88a71592 0x32c445b89b313de 0x9a437988bf13f2) (w 0x95a020c35d09a2 0x30e2a88c5505c6 0x2ba020c5770081 0x104c22540af8752)) (q (w 0x5a202ec4c700ba 0x1d6c2e2831f0a16 0x1bcc45f8ac91182 0x353a0b4c2fd06ba) (w 0x6dc62481ed09a2 0x6fc51a8515075a 0x27bc07c857903b6 0x88445f89f9116e))))) (q (q (q (q (w 0xd7437988c10fce 0xe1c18b41b585fa 0x229c268819f05a6 0xe041ae86f3117a) (w 0xe0c3828632837f 0x1f043f681c2840b 0x17140578e4d0a12 0x1fac0f18744815f)) (q (w 0x2bc1c187150f82 0xb8c1da8540815f 0x1f9c45e821b058a 0xbf41ae86f31182) (w 0x1d1411587c08387 0x142c04f41e3875a 0x78c0578e8f03de 0x1f9c45a82210386))) (q (q (w 0x1fa445b89ef135a 0x1bcc460875b050a 0x1112057c2fd06ba 0x20ac08e833b0a0e) (w 0x39ac20682b6823b 0x18040f78af70222 0x1d2c447882d023a 0xd84093873f0e8a)) (q (w 0x5a42b481cf04fe 0x13440ff81b70432 0x22d431386e90876 0x22fc4fc8ac9135a) (w 0x1fa445b88bd114e 0x1bcc46087e70442 0x70c0da82fd06ba 0x19fc2508c9a8223)))) (q (q (q (w 0x154c33386a10b8e 0x22dc4f782ab0f0a 0xb7c627411d8de6 0xecc1da87c082d3) (w 0x132c12d420784a2 0xbf406687008413 0xd6c37688c10eb6 0x7b464a89f48417)) (q (w 0x168411181270fca 0x8843ad87bb0d1a 0x8363f382fd06b6 0x402022c53b0089) (w 0x38dc05b83830b6e 0x105c20a84d11d0a 0x6dc38b8fec816f 0x205461281c90842))) (q (q (w 0x1f043e38097007e 0x16844eb888d0a6a 0x70c10184810482 0x22d44d781310b7a) (w 0x22f445388bf13f2 0x1d6c14287e703d6 0xbf41ae86ef1182 0x7ac4428186812f)) (q (w 0x1bbc46087e705fa 0x7b4774410186ba 0x8467f58186841f 0xf5c124837f0391) (w 0x3f409883b102ea 0xc1c349421385be 0x67a10ac5c10f5e 0xd6c18b8205075a)))))) (q (q (q (q (q (w 0x1bac45b857713de 0x85e17e8284840b 0x5fa10cc38318b5 0x1743a5417f8dae) (w 0x317418c80ef14ce 0xe2c2bf821f0112 0x3d2c386405d9366 0x83210fc8e11676)) (q (w 0xa744264225842e 0x3d8c0c68f33131a 0x524748854b0072 0x248c4aa85d90dce) (w 0x2b24280846d12e2 0x27e426885ef0ace 0xe9c559870b117e 0x1bac68a89970b6a))) (q (q (w 0x264c03b89228457 0x2acc4cb422d92e2 0x17ba115c22b045a 0x22fc4fc84d10696) (w 0x8ae115822f8dd6 0x1ac40038cc901d1 0x24f409085a70146 0x35c4aa814901aa)) (q (w 0xdcc1d38ab31246 0x11b44cb89710e16 0x15dc6a0422b8456 0x8bc115423192e2) (w 0x13440468d408457 0x37a115c22b045f 0x164003844b081a 0x1dc0b2895481bf)))) (q (q (q (w 0x264c2bb85750b8e 0x153424c852b12e2 0x5962688d151a82 0x35c464808512a9) (w 0x20b42e388150846 0x22fc2a685751592 0x14ac3758d151a82 0x8c4371862709a2)) (q (w 0x12640b284d112e2 0x2594115846f045e 0x1cc435f8120810b 0x2a1c368867101ce) (w 0x37c0c68159131a 0xe9c4aa86e70292 0x176474880d70072 0x17bc2bb89970ace))) (q (q (w 0x35e45f8ac909a2 0x7e451a811b12a9 0x3e1c33788970f4e 0xf9c1f2850b0d22) (w 0x3eac66884a705be 0x229c06b89230b8e 0x1bac45f88bd1592 0x15a42da84710a56)) (q (w 0x16cc26885ef0aee 0x2144b88d150dd6 0x35e1e28152810b 0x2594117808512c9) (w 0xcc5438158810b 0x54e2dc882d03a2 0x59651a84931165 0x37c01284ff02a5))))) (q (q (q (q (w 0x16d407989550292 0x22fc56488b713de 0x9406b8a8681e7 0x324543402581be) (w 0x5cc0038f5701da 0xd6403783b103a6 0x248c0a1802512aa 0x1f9c2da852b01e6)) (q (w 0x2b2445b89ef1182 0x3752012c6eb117e 0x1cf447a83a7014e 0x112c4648ad10176) (w 0x128404c82df1246 0x229c0128fab025a 0x22fc45e8ac913f2 0x17842ee86e90dd6))) (q (q (w 0x1ac437b40258bc6 0x22c1548121001a 0x21341df80e700d6 0xe9c0dd80b91676) (w 0x373c09381fc801b 0x344aa81ff00ee 0xec40ac8a870066 0x2cec3b681bb14de)) (q (w 0xe9c2b381dd11ea 0x26a006c577132e 0x35c05180b3150e 0x1cc21140338236) (w 0x3a741f28af7007a 0x73c1c885cb03f2 0x205401c88b3146a 0x3a4441687a70ff2)))) (q (q (q (w 0xd642ba856909a2 0x1f9c2bb806505fa 0x22dc4d689ef1182 0x22f445388bf1592) (w 0x19d4158403d8dd6 0x1961d38dd50126 0xa1c341835f04fd 0xb7c05180b31dde)) (q (w 0x28d40e781e700ca 0x19626881831166 0x3b42858e891ead 0xf424c846f00ca) (w 0x22fc45e8ac9114e 0x2acc01989550dd6 0x15dc4cb800d1246 0x13440c1852b0ace))) (q (q (w 0x21401284d11ab2 0x145400d8742801b 0x4fc1ba823f0efa 0x961d682fd06b2) (w 0x364b8800d12c9 0x3ccc1e880c517e5 0x265c47a83bd0172 0x25540ec81db03be)) (q (w 0xce042800d121e 0x23d41bf83b10375 0x76c0ef8315004a 0xd64295890f011a) (w 0x27bc460875b0fce 0x340198d95116e 0x1442006c971010a 0x304c233850d0072)))))))) (q (q (q (q (q (q (w 0x1134238841100be 0xf742038c35088a 0x22c5f18108804b 0x33c41a983c3079a) (w 0x9406386c30fe6 0x1b9c0a483f31aca 0x1ba408a88b713de 0x2b244c980ff09a2)) (q (w 0xb1c47a86f3117e 0x25544b286e706ba 0x3ec08e4025801a 0x7c465883e303c6) (w 0x9436889970aee 0x264c26880ff00ce 0x22dc4d989ef12ca 0x229c45f89f91592))) (q (q (w 0x341ae86f3117a 0x3d644c640258a56 0x2c6a019c9651326 0x5ac60a80ed0292) (w 0x26b40128032807b 0x341ae86f3116e 0x2e9407f8438804b 0x2594046843f1326)) (q (w 0x22d452e88b713de 0xd7437988bf1592 0x2a1a012c00d004a 0x159c17d81af0be6) (w 0xac40f3875d0646 0x24f417a86730116 0x23d40a4875b074e 0x22f445386d1059a)))) (q (q (q (w 0x1ba44b288bf1592 0xd7437988c10f76 0x140c18986c68067 0x18c045800f035e) (w 0xe9c49e83f31aca 0x1b8c0a4803301da 0x1b4416688f50bfe 0x22fc56488bd114e)) (q (w 0x23043dd86e912ca 0xce4aa835d0de6 0x248c0a883bd0791 0x1ba44cb873d0082) (w 0x94313800d0bba 0xf2020c96512aa 0x104019898d1192 0x22fc564896512aa))) (q (q (w 0x94006835d0de6 0x4bc1bf81848067 0x35542f7818f11ea 0x243c046843f12aa) (w 0x134445f89f9116e 0x94006835d0de6 0x1b2012c9650066 0x1aec24782af0052)) (q (w 0xa63688731035e 0x442019c1ef0335 0x940d8822d0dc6 0x128c616403d801a) (w 0x92456f8eef0d32 0x5940e78e9d0496 0x23043f388b3146a 0x134416988bf1592))))) (q (q (q (q (w 0xd7437988bd114e 0x2b947fd8e908083 0x3b428580390052 0x22fc564898d0082) (w 0x159c0c188bd114e 0x43426885750ad2 0xd7437988c10eb6 0x30a014c577132e)) (q (w 0x21c403a823f0cca 0x1f9c0f783e51d1e 0x26b4460875b0f76 0xa41ae86f3116e) (w 0x15dc012852b007a 0x102014c00d0aea 0x27bc28a855307be 0x13442f288b70066))) (q (q (w 0xd7437988bf13f2 0x75c40c80a48073 0x3b411f83b10286 0x1f9c29589970072) (w 0x263409488f50306 0x22f445388b70066 0x248c56488c10f76 0x13442f285b5036e)) (q (w 0xd7437988bf13f2 0x85c62982048067 0x6dc16980330432 0x26cc460875b09a2) (w 0x229c45f89f9116e 0x1fa41ae86f3117a 0x2594012800d0052 0x6fa019c08d0053)))) (q (q (q (w 0x10fc5868315036a 0x1bcc460875b121e 0xcc1d687e906ba 0xd7437988b713de) (w 0x2594014800d004a 0xa605f861c804b 0x5da019c5d50169 0xe6280807b0d66)) (q (w 0x6a201ec08712e1 0x42c0b9885300fa 0x17242e6861e8083 0x2e84051884c80bf) (w 0x5bc027836880c7 0xe0c1c487c080cb 0x1ae2b8846e80cf 0x36bc2b8880d07dd))) (q (q (w 0xcc28f406f89f6 0x13ec1568543101a 0x41c00340338286 0x1ce0a181611a9a) (w 0x3c0203bc11702fd 0x1a03ec2fd06ae 0x2160b0815d0206 0x173402f859908dd)) (q (w 0x17fc36b802880bf 0x1e4038819c8053 0x73c13f407182e2 0x1cf403183d4810f) (w 0x22e09a82e480c7 0x57402580e30089 0x2652025c141078a 0x1a4461400b8016)))))) (q (q (w 0x26609c808480d3 0x9c4c6409b81da 0x44c04c40a592ca 0xc841298aa68133) (w 0xa343d440a785fa 0x2c0128970816b 0x199c06d86988177 0x178478582191cbe)) (q (w 0x1e540f0805b034a 0x5423080e1000a 0x1f9c45a84d105fa 0x22dc4d988c10eb6) (w 0x22f445388bf1592 0x2dc00b0dd6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8120885333),(1,52),(2,36264903337561551833333383512658690107859294978052),(3,9799016488),(5,120),(6,64987585124560023427915816),(10,812181757523868741917710131205),(11,139102516093015),(13,11363739322896838205445),(14,7708078258234492944366910795268126),(15,1351764),(16,123709488275657),(17,1044926384022028328),(18,64987585124560023428177973),(19,15369674953),(20,8707903660213207859240),(22,15975425333627510358036),(23,1098996520874221608),(24,65804493416511310022502430160627744772),(25,76473561133175792024993951),(26,767567556678544573442438766601),(27,2072801),(28,8302021239695863947414),(29,1040449724912550020),(30,138552692973661),(31,20771641821128309706599667228112920604),(32,66498779107938667360051345),(33,9482639881464035328158),(34,104465886789778),(35,1393961286030812050270677167907708372368269340),(36,117111478739101),(37,113261979885712),(38,124825059254940277282226207),(39,14295277608),(40,3099219652964123844614),(41,1860043277463117903),(42,981901830580838533),(43,940940819941138011714734112797),(45,170158133085024647920250203320412025454625),(46,4650151845130190204901298586187428585942523908),(47,8449622218285310992597),(49,76171477229691880850300968),(50,118211795394600),(51,1783494176009527342),(52,117107988766857),(53,9076766471448373223574),(54,626471413061293559543624073380),(55,626472017819351269289925795990),(56,14295834807),(57,118211795476520),(58,11363649245956488470569),(59,125908511531141),(61,1108009218089869462),(62,11363649243207575085076),(63,13490004008),(64,7379346223155702169641),(65,36573585135077930163232797),(66,10537320488),(67,111225750557397673228746780),(68,14020088505352818434077),(69,14295416872),(70,116558702321757),(72,1787976884513071108),(74,584378126589241337263773245580),(75,2535600811265627102476123773411359),(76,117108659953704),(77,87421710827541),(78,388758209434621058569401335863),(79,1603350193599184932),(80,1032506372676074090985662357545),(81,11879686184),(82,14295007304),(83,6247190149987268011744747982045190),(84,69823878703366585937469480),(85,67707225388769673665978503),(86,16980386007),(87,309521583590907038502517809183),(88,113260906135695),(89,11879702568),(90,202317521985581),(91,500916415262664713621933348513575338344487),(92,11879456808),(93,968390481539768373),(94,139102583955577),(95,128108608659496),(96,128108608430120),(97,732879546089359055913488777246),(102,130868286256345334082248740),(103,932341889620869256),(105,127004801294376),(106,127005875298344),(110,12618036865012607402003),(112,4605525850581180197834683797516963135120203780),(114,1040457422299242536),(116,792724804889280552),(117,3457015723696180486357195690514553264350076932),(120,138003139313814),(123,76169742933987433670213686),(126,4464503913093844607007),(128,170161289798683104653245826328353851981828),(130,1040449724912951336),(135,774709854475821097),(140,1044945627757707304),(143,7932924201695576113192),(145,74357203016031898994720918),(150,12986944727638216351775),(151,86871888371745),(155,14295687208),(157,14295687315),(159,93696215411453565665189895),(162,123709353812125),(166,127008962699465),(167,127008023158943),(170,767541262541967955258090176534),(179,126038375570805974249152553),(180,1135043460573134897),(182,1040453574143418566),(183,14429511720),(184,14295687304),(186,11437526291494960676886),(188,990878240020267069),(189,7858875991880922210345),(190,64379912125488515217023029),(192,4543811936858543909408235867766921),(195,20771641821119846192754619754999873554),(196,126035128795207673676472356),(197,69521425950593788385943702),(200,7896026205551691227270),(201,8486470657789723467923),(202,8523364136588206456872),(203,126035128934836854311002157),(204,74357424376948135702872105),(207,17531453724441157293981700),(208,911213334036832277664318742569),(209,14295408668),(211,1540278906820091926),(213,13134644785966536368173),(214,567650473512492978373497423453756344909828),(218,299610809094381900933013692445),(224,309513120224685469469543284740),(225,4464359792957429456927),(227,1135024217575620708),(228,544968543952085028),(229,11437733493361837776918),(230,51510039263260711473697133034555457540),(234,123709353918621),(242,140750240325672),(245,93694961005834405560000519),(250,14020088501504527736861),(251,15385147562958229413941),(253,1040457422434017320),(256,8032705750617114807516637423927328),(257,93694961019345754533568543),(259,8032601742797409238287391136071684),(260,7139717694814353945821746422874143),(261,36572035423903963240701958),(262,8782582971003693298380184203108383),(263,178279385437004310549113151494),(264,3300680450672330838727297350206000411292352517),(265,6288180839005347970662874099294239),(266,500916415364096572005550679548583146258463),(267,93091900048576693099929641),(268,1711436584052023349),(270,940927521757234823741596647469),(271,532378598022481759718053576737),(272,93693817303195486557298695),(274,589420237320503951058650428952773885501471),(276,118209782366367),(282,14429618308),(288,1540284404982276118),(298,1531277205459083284),(304,1477231810236194886),(307,127008492937348),(308,4464548965584470474784),(309,14647093138680357363716),(315,37783433413493434687594525),(321,7379400270198917242977),(322,93091900048575593386975273),(329,1031448024021835924),(342,118211393142943),(349,9298113876332685008950),(354,544996581498593327),(356,12618009843415648755743),(358,61151141169391593562277881641292865553),(361,111225639876929932101017641),(368,11437373172956122243091),(380,732891031327367257607949852689),(388,12282282143),(416,487335859104921685725242677998651877670916),(432,11437256077716543168534),(438,3579078225696647258134),(439,68010268689594547875405981),(441,139103053660317),(445,1099002018432000147),(465,1032506372676042543248282394665),(468,1787975784867209222),(470,1531274456545533971),(471,9298010295745312423989),(497,1657393387718156329),(501,1067465825119158408),(527,12101501001654193168401),(530,968387732828618887),(542,6936816843473492813817582807203844),(543,85767611654165),(554,11437526295343385714710),(560,309521583406448604964677025821),(571,114860939934234693262360653),(573,1040449725382860996),(577,3992255357787761838376432649961364982501621764),(581,12986944727637813354513),(594,123709488152735),(604,4464548965584000712736),(608,544988887064502289),(626,1540298698364862486),(628,118211393167519),(653,66498779337648090234650756),(664,14429708424),(668,1040449725718405255),(669,1228933),(674,1040453574143393942),(684,126035018123768025208995866),(687,3210116305583671230493),(688,123160269267102),(689,122060220833975),(696,1108005919286091926),(707,14020088505351476314141),(719,121510330744989),(720,93695551301644764466978838),(723,118209782268051),(728,120960574365829),(769,562996686424023069),(770,110511455912069),(777,9335097462319832735945),(778,14429905031),(789,8458066892923630353929916713107506),(794,1612345296145604655),(795,12282134673),(798,13134644785964523102249),(837,812186592452325402544458235908),(838,11437445230550093045801),(839,767615921090031294442459283476),(882,14430052535),(904,8412620603609962020880),(908,127008023134343),(930,218254266122244),(935,224851335888900),(941,3547445),(944,14295474312),(949,14295302278),(954,3252501),(955,1071983720276877513),(957,3431418694817707868166),(963,127008694263967),(967,14228070487),(968,108210298300736562694332463),(969,14363033721),(972,15385147554160190070813),(981,3252519),(989,3547433),(991,126941269622481847775969294),(992,217707194990636),(997,2068961777548874065597864459100166),(1004,1026930674592751688),(1008,4464364289959248666632),(1011,3547447),(1012,4464494902046164852741),(1030,139103053717710),(1050,202315508588581),(1067,846844682090599971607034609671),(1069,1031444175731146949),(1070,881506399244252696448139075604),(1071,4464548966683512340512),(1079,63144577348982349201706715860737368114),(1094,1540282755446136851),(1107,3481969),(1108,4612140914978859687977),(1113,544968543952085012),(1121,14295408774),(1122,119998505593084561550655492),(1228,12618036868861838114889),(1232,3434454973692216469516878115993563922149122066),(1237,13490077833),(1238,3416421),(1239,3383639),(1241,3416445),(1247,93694961032856553415680031),(1251,10671546500),(1259,36573474423080044110192671),(1271,3416405),(1276,3514721),(1278,1040449725517078678),(1284,11437233557518980341775),(1286,1072164276682479000910326833193),(1293,3320765255823988736044),(1310,1044947826982305928),(1323,3449209),(1326,3383655),(1335,14429642884),(1342,10921224668094130421801),(1345,13490110609),(1350,10537205893),(1360,76171329691790631067287748),(1363,11363464596172743024676),(1369,1139531116677685405),(1376,12544222866021097578525),(1377,1026920778988101686),(1380,3514697),(1393,1711436586065240109),(1415,1585389670891225120),(1429,544987237797478422),(1433,1114135),(1437,9731907624),(1444,1098996520874180756),(1465,1040455223679312073),(1467,118210789040275),(1471,12685000861),(1488,140749770719389),(1513,3121273),(1520,1134986279256465449),(1522,900799095143538729),(1523,1026899886588960809),(1527,9297978755151536250903),(1561,4464364293807875080200),(1566,13208332681418425950249),(1577,283758665448914974),(1585,13134568224769045602309),(1586,1040453574143418569),(1611,1040449725718405270),(1612,544979540276445192),(1619,8560329699926614810760),(1622,1657393389127729200),(1638,1040453574142902404),(1648,7895918098815776423968),(1650,4612231009513811410980),(1656,1107986125593870486),(1680,1657384043010195473),(1684,13490184327),(1696,544988887400448032),(1699,1212551),(1738,206716306645045),(1751,1108003719927685270),(1756,1098995421161300116),(1768,139102651064477),(1771,93091900341310668878880788),(1794,127008023060627),(1801,14429905032),(1810,118209782030471),(1832,123709689569481),(1835,14020088513049064284205),(1839,126035128795205474451865645),(1862,70126110207819738898407560),(1873,13208364209366475923529),(1882,11437373169657520111635),(1889,4612231007313512865809),(1897,123709689569425),(1899,1585320401457225760),(1904,1008928926910234782),(1925,1783478785128718412),(1928,120960574890117),(1944,89464975227449398050234376),(1973,14295474326),(1983,9335178535360133824669),(1990,7646777942462797282206095755296812),(1992,87421107708039),(1997,13209409044479287418887),(2061,89462761406485872389701668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x14dc0aa8047154d 0x40401f812b034e 0x25c00a82d300ba 0x1d6c3f388b705fa) (w 0x2b2445a89af1182 0x13441f1835d117e 0x2c37588bd114e 0x11e00b8996807f)) (q (w 0x25ea02ec52b0f26 0x2c4b88985004a 0x3cc43c88c52804b 0xb2062c00b0d1a) (w 0x1bb445988c10522 0xc4c678402d8016 0x2662063c6e70296 0x1a740e08ea3094e))) (q (q (w 0x8740f982610d36 0xb40e4812b1cbe 0x105417e83591f36 0x22dc4d988c10eb6) (w 0x2b2445a8a5d135e 0xe2400586eb117e 0x324272821c8193 0x23043ad841505fa)) (q (w 0x22d44d788b71366 0x2612064c00b0dd6 0x329a01bc997006e 0x844b840d79ca2) (w 0x395a06dc965130a 0x25ea06fc9b3032e 0xe41b740db81b6 0x252401089468073)))) (q (q (q (w 0xa1434f8ae281c7 0x18b434e8f8c81cf 0x99c2e4805e81e7 0x2a3400740fb81ca) (w 0x21409e8147000e 0x3fe0568952810b 0x35e03f80c101ad 0x40630a81951c25)) (q (w 0x8d206bcb7301ad 0x25c2032c065009e 0x22dc01b806503ee 0x25944aa83590dda) (w 0x264c4c680d70202 0x35e4c2800b12f6 0xdc3018085121d 0x3ec4aa897106b2))) (q (q (w 0x2c4bd89930202 0x25c206bc98501ae 0x35c0058001026e 0x6440bc40fb92aa) (w 0x167404c8f6b1a8e 0x5f41c5890f0346 0xce4295898d00ba 0x2614005800112e2)) (q (w 0x3ee06b80fb00bb 0x55c069801f0045 0x135464c40239186 0x2cec1ee896511ea) (w 0xa4c0b18aa100b2 0x9c36b808b0046 0x35c4c28001002e 0x3ec2ff80bf0016))))) (q (q (q (q (w 0x2c06b800112e2 0xff401d40239326 0x30421585390232 0xc7c028832080b3) (w 0x2fe27d854480a3 0x33a069c14f12f5 0x29bc59d80b90056 0x20342458daf11ea)) (q (w 0x230c5a485230ace 0x25ec27d816f0dc6 0x27e436980d31246 0x189c0118d95117e) (w 0x19844c6402b8016 0x62432f81e70052 0xd642bf838b0112 0x8c6ca88b71366))) (q (q (w 0x259401589970c4e 0x2144bd40298016 0xa402c897a8057 0x72a014c02b121e) (w 0x2e40ac80e9024a 0xa202cc00b1676 0x802023c00b008e 0x27e4268805b000a)) (q (w 0xd640708461117e 0x365446087e7116a 0x3aa002c00b0046 0x14202dc7750f56) (w 0xbf400583590266 0x1f9c42b843c819f 0xc7c00c88b5135e 0x1d6c1ac82fd0642)))) (q (q (q (w 0x34e0058d951182 0x3c2c1dd857b0431 0x5d415e80d30b7a 0x16c3fe80cf08aa) (w 0xd6418f83210032 0x23043ad87e705fa 0x11846ca88b71366 0x1202dc0230016)) (q (w 0x2b24460875b002a 0x2c0118d95117e 0x26fc3e58174800b 0x23043f383590262) (w 0x16f442b800b1b2a 0x23043f382fd06b2 0x8c6ca88b5135e 0x49404540d78016))) (q (q (w 0xbf41ac80d702aa 0xe246ca88c10fce 0xa4005805b0706 0xa602386270a0a) (w 0xd6406b8b3302a9 0x365446087e705fa 0x16c1c483830016 0x2552023c07f0a0a)) (q (w 0xa42ee86e900c6 0x2c00b86270046 0x255439e8ba080b7 0x1ba402d8b7f0166) (w 0xa431380230bba 0x56202dc00b002e 0x2b0c46180e5138e 0x2e448980890156)))))) (q (q (q (q (q (w 0x23940ed89b31676 0x1bac7618d41116e 0x2c2ee894509a2 0x18e31380230afe) (w 0x354184812f19c1 0x16c487857f00c6 0x189c011852b0052 0x2f4c044405b8016)) (q (w 0x2a43b088fd1586 0xa402d802700fe 0x265c00586270046 0x25ea02dc00b002e) (w 0xa402d89550202 0x16e694876a8053 0x954487809b1245 0x25c44bd855f0592))) (q (q (w 0x22dc4f782fd06b2 0x2c6ca88b5135e 0x18e01486270046 0x3042158e8d02c5) (w 0x18c00681fb00fe 0x2c01486270046 0x2c014879280c7 0x50c274806a8113)) (q (w 0x34082895480d7 0x8c01480630112 0x1efa014c00b0c4e 0x28243c882c50c6a) (w 0x295c17e8359044e 0x22d452e88c10fce 0x257a031c00b1b2a 0x160148991000a)))) (q (q (q (w 0xd6406780dd014d 0x29747cd88c10eb6 0x2c6ca88b5135e 0x55400a80908113) (w 0x1d6c3f382fd06b2 0x365445f8ac91182 0x275a00ac0670016 0x5404dc00b0b7a)) (q (w 0x105403180c90112 0x141400b800506b2 0x245200ac00b08c2 0x3ca031c8ff0132) (w 0x2cac0268241076a 0x16f409889bf0136 0x1f9c1ac80630406 0x118402989af1182))) (q (q (w 0x146ca88b5002a 0x16282800b002e 0x34c55385df1069 0x11840028e5f0712) (w 0x22dc17e83590a0a 0x22f445388c10eb6 0x5c4cb800b1b2a 0x3244b240058016)) (q (w 0xd7c0688019039a 0xdfc1d78007154e 0xf641ea81630146 0x1a3c1d880ed03ca) (w 0x23043f3875b08aa 0x494005801706b2 0x10c37689970116 0x2614027808b138e))))) (q (q (q (q (w 0xce400b80050046 0x164bd800b06b2 0x5c01480471321 0x11dc50d40158016) (w 0xecc20d81ab0d3a 0x26bc4fc8b2b0482 0x26c1da89ad1366 0x17ec2de813101fa)) (q (w 0x23dc45b88b5117e 0xd6423086ef120e 0x9c02e40198016 0x3b5c4d04023800a) (w 0x26bc4fc888d06da 0x16f404d81db0eb6 0x243446088b5117e 0x36540e3892117de))) (q (q (w 0x1d8400a80230032 0xd6419c801700b6 0x1fc01382fd0016 0x4dc4aa897b000a) (w 0x164bd800b0f1e 0x5600286d3005d 0x120a00cc0850009 0x1454350801b08e6)) (q (w 0x3e456082690b7e 0xbf44b8808d0106 0x23043ad87e71326 0x22d452e88b713de) (w 0x243c01483590dda 0x7d44cb401b8016 0x6c0138015131a 0x14c4487812f1246)))) (q (q (q (w 0x22dc4d9807f0032 0x2c00283590dda 0x148c2b384b8802b 0x230c00584fb0da6) (w 0xa0a00dc00502de 0x87c00d899700b2 0xac039801f1186 0x344b2850502de)) (q (w 0x1bb446087e7002a 0x2c1ac80050a56 0x25c4301890e801b 0x3401b80650032) (w 0x2554005800506b2 0x5603f8e12801b 0x660068e130009 0x38940038193023d))) (q (q (w 0x3401480150032 0x12bc7704005800a 0x31941fe8f1108b2 0x1e401d40078856) (w 0x7a480d8aa6801b 0x248c4aa820d0446 0x23043ad87bb0a56 0x2c002835d0dda)) (q (w 0x1ddc20540159326 0x48c2b084bb084a 0x240a38539199a 0x1a12004c42b0dc6) (w 0x81c04380b5093e 0x181444d812506c2 0x243c03a807d0752 0x70c0da80af131a))))))) (q (q (q (q (q (q (w 0x255417e8221029a 0x1c4b889851246 0x24006800f0022 0x1f9c00a86271c0a) (w 0x22f445388c10eb6 0x2c002835d0dda 0x264c1128954800f 0x1d6c29589971246)) (q (w 0x141ae86ed1182 0x2600380ad0016 0x11ec4c683dd0c79 0x2dcc7288037029a) (w 0x26b400385dd0012 0x141ae86ed116e 0x252003c6e50016 0x3c408786130126))) (q (q (w 0xfdc398806d0d76 0x2acc1b9846f0ce2 0x50c00283a70c0a 0x26368800709d2) (w 0x23401683410a1d 0x23043f3852b087e 0x22d452e88b713de 0x1fa4111835d0dda)) (q (w 0x36005800512e2 0x27406280350185 0xeb406f8219035a 0x34004803d132e) (w 0x263401389710fd2 0x25543468a0d05fa 0x6c421d89851326 0x23043dd87e7000e)))) (q (q (q (w 0x297445b89b313de 0x141ae86ed116a 0x1f44c640098016 0x3b4460875b000a) (w 0x26ac51e864302b6 0x1ac2158e050286 0xaea006c0070dc6 0x143c47e85671efe)) (q (w 0x344a589471582 0x26ac0ad83eb01da 0x1ac07886af09de 0x381421589fd192e) (w 0x1c0a180090dc6 0xd7437688b713de 0xe2004c00b000a 0x1e64484400d8b9e))) (q (q (w 0x141ae899112d6 0x9dc48740158016 0x30f434d803701b6 0x22d452e843b0a56) (w 0x2c002835d0dda 0x3fc3cc80e28033 0x3400a801911fa 0x1294010840d0856)) (q (w 0x22dc00485dd015a 0x14ac002835d0dda 0x2600580070286 0x13a40048a830095) (w 0x68a003c0070286 0x1b5c4378b490716 0x17542e9802510b6 0x141ae818b0b9e))))) (q (q (q (q (w 0x1d6c003800b0a56 0x2645b89b31182 0x6e410b885f006d 0x14ac1ae820d038a) (w 0x1c00589650eb6 0x3600287e70d1a 0xcc0c5853d00dd 0xdc4cb80bb0da2)) (q (w 0x344918009000e 0x283409283b1131a 0xbf44c985a10d1a 0x22d452e88c10fce) (w 0x2c002835d0dda 0x6040ad400992aa 0x230c3718daf017e 0x2c3a006c4fb0e32))) (q (q (w 0x10c4156816d025e 0x1b4c2918567101a 0x22fc4fc89971ba2 0x2c002835d0dda) (w 0x2427d87191186 0x15640968a1a802b 0x36438987170cd6 0x1f405081bd0366)) (q (w 0x67c4c6820900ea 0x4403b83b50766 0x494537845502ea 0x1c4b28923001a) (w 0x22fc4fc88b70fce 0x5410b85dd0012 0xd7437688c10eb6 0x202006c00b000a)))) (q (q (q (w 0x1542cf800f0082 0x26341c580748023 0x36e436b8011121e 0x15c46d7815b08de) (w 0x1c00a800d0286 0xd7437688c10eb6 0x230c371800b000a 0x3600484fb0e32)) (q (w 0x5ec4c64011806e 0x2fc03d805f002b 0x66371800b000a 0x6453780770029) (w 0x2c0028011130a 0x2ea006c00d0012 0xdc008c00d000e 0x360068970802b))) (q (q (w 0x1400680af1245 0x5400486270016 0x1e1c0088984801b 0x264aa8009001a) (w 0x230c28d85b102bd 0x18546d785611dc2 0x52437384fb0ac6 0x2400385dd0176)) (q (w 0x8a41898044801b 0x344c24011878a 0x11bc04780ca801b 0x169c21882f50162) (w 0x3b4c5bb8199018e 0x58430a8081001e 0x14006807b0a76 0x240a486e7000e)))))) (q (q (q (q (q (w 0x1e00481490022 0x2c00380bd132d 0x36003897a8013 0xd7422a813f00a1) (w 0x1d6c3f3800b000a 0x25c002401185fa 0x9c48d40158016 0x9c3884019922a)) (q (w 0x3b400987e112ca 0x49409581ed030e 0x1f9c03381550122 0x23043ad821705fa) (w 0x1401f835d0dda 0x141400680150016 0x8642bd862a8027 0x314c27c85bb0e0a))) (q (q (w 0x29c06985a10482 0x26cc00980cf0022 0x85c45a89af116e 0x1f9c17e81eb0eb6) (w 0x141ae86ed1182 0x141400680150016 0x135c75a820e8023 0xb4c10d80cd1866)) (q (w 0x7ac45e88a705c6 0x1bb446087e705fa 0x4e005800506ba 0x22dc4d9838b00ad) (w 0x1dea00dc8bf13f2 0x27c672801d05c2 0x6c00881ef00fa 0x1d6c00a803f0026)))) (q (q (q (w 0x7ac45b89b3135a 0x1bb446087e705fa 0x34005800506ba 0x84446240118a0a) (w 0x22d44d787bb111a 0xed410187c10262 0x1d6c10b87e7137e 0x141ae86ed1182)) (q (w 0x170c10a40138016 0x10ec02182130026 0x80c1da85a1014a 0x1f9c0d889bf0262) (w 0x1d6c10b88bd114e 0x22dc0b3800d1182 0x2614002835d0dda 0x24003800b0022))) (q (q (w 0x10147c8800e800f 0xb340ea837b11ea 0x243c0d189230dae 0x141ae86e9131a) (w 0x2b2446087bb0016 0x29445e88a7117e 0x4e3a28030801f 0x103c00986670b0d)) (q (w 0xd43a7880f0d16 0x82c07680ef01ea 0x2940078dd70716 0x2b244d9875b000e) (w 0x340f58505117e 0x59c46087e705fa 0x141ae86ed116e 0x240058011130a))))) (q (q (q (q (w 0x1e3c006400792aa 0x562003c00b000e 0x640a0830914fa 0x1c4738be50982) (w 0x3437688c10f76 0x44c005800506ba 0x3c16688f4801f 0x2b2446087bb0dd2)) (q (w 0x229c36b8601117e 0x141ae86ed117a 0x1a007c0270016 0x261400781130c6e) (w 0x57409d80f6801f 0x46089833912c6 0x318c033857b04d5 0x68404f8ce510ba))) (q (q (w 0x25743ec81ef1152 0x400380110092 0x229c460875b0f76 0x22dc4d68017117a) (w 0x2c1ae800d0dda 0xbe44c54011800a 0x141ae8be111e6 0x2dc12e40138016)) (q (w 0x348420f80610cce 0x1c19c88ed17ce 0x229c45f8ac90f76 0x23043ad80e7117a) (w 0x3437688b71366 0x56005800506ba 0x22a4656837f02d1 0x1eec3748013002a)))) (q (q (q (w 0x1bb445e88a71182 0x1344005800506ba 0x3c0088637130a 0x261400b80070226) (w 0x3e487800b001a 0x243c0078145000d 0x1c0388962801f 0x46005800d002e)) (q (w 0x441c583a30149 0x141ae86ed116e 0x5c2008c00f0016 0xb3447a863700d2) (w 0x1eec00386e90dae 0x229c45f8ac91182 0x141ae86ed117a 0xe8c4c6800b0022))) (q (w 0x22dc00780090716 0x2c002835d0dda 0x2c006800112e2 0x6) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h52 h56 h58 h59 h63 h64 h76 h80 h92 h96 h108 h120 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3612,(R u1 Z3 1),(R u1 Z3 1)⟩,Z922,Z1755,Z2541⟩,⟨⟨Z190,Z3782,Z190,Z190⟩,(R u85 Z1060 85),(R u37 Z1914 37),(R u56 Z2813 56)⟩,⟨⟨(R Z483 u12 12),Z3950,(R Z483 u12 12),(R Z483 u12 12)⟩,(R u57 Z1245 57),(R u121 Z2102 121),Z3105⟩,⟨⟨(R Z670 u69 69),Z4138,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1506,Z2346,Z3428⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R u65 Z63 65),(R u65 Z63 65)⟩,Z944,(R Z1788 u33 33),Z2591⟩,⟨⟨Z331,Z3825,Z331,Z331⟩,(R u85 Z1105 85),(R u37 Z1969 37),(R u57 Z2926 57)⟩,⟨⟨Z505,Z3979,Z505,Z505⟩,(R Z1311 u58 58),(R Z2165 u108 108),(R (R Z3184 u58 58) u64 64)⟩,⟨Z705,(R u96 Z1539 96),Z2370,Z3491⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3712,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z983 u81 81),Z1825,Z2675⟩,⟨⟨Z376,Z3864,Z376,Z376⟩,(R u21 Z1142 21),Z2009,(R u121 Z2942 121)⟩,⟨⟨(R u76 Z544 76),Z4048,(R u76 Z544 76),(R u76 Z544 76)⟩,(R Z1363 u59 59),(R Z2217 u108 108),Z3318⟩,⟨Z740,(R u96 Z1582 96),Z2395,Z3521⟩⟩,⟨⟨⟨Z160,Z3758,Z160,Z160⟩,Z1016,(R u37 Z1873 37),(R u56 Z2764 56)⟩,⟨⟨(R u65 Z434 65),Z3897,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1188,Z2048,(R u121 Z3029 121)⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z4111,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,(R u21 Z1449 21),(R u101 Z2317 101),Z3352⟩,⟨(R (R Z798 u12 12) u32 32),Z1724,Z2439,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,Z926,(R Z1761 u97 97),Z2560⟩,⟨⟨Z284,Z3789,Z284,Z284⟩,Z1076,(R u101 Z1935 101),(R (R (R Z2856 u117 117) u120 120) u127 127)⟩,⟨⟨Z491,Z3954,Z491,Z491⟩,(R Z1256 u17 17),Z2124,(R (R Z3129 u53 53) u63 63)⟩,⟨⟨Z678,Z4145,Z678,Z678⟩,Z1518,Z2353,Z3451⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R u65 Z67 65),(R u65 Z67 65)⟩,Z956,Z1798,Z2606⟩,⟨⟨Z336,Z3830,Z336,Z336⟩,(R u85 Z1109 85),(R u37 Z1973 37),(R u121 Z2930 121)⟩,⟨⟨Z525,Z4024,Z525,Z525⟩,Z1319,(R Z2169 u108 108),Z3205⟩,⟨(R Z719 u80 80),Z1544,Z2374,Z3500⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,(R u65 Z118 65),(R u65 Z118 65)⟩,Z990,(R (R Z1842 u44 44) u52 52),Z2682⟩,⟨⟨(R Z401 u80 80),Z3870,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1154,(R u56 Z2019 56),(R u121 Z2973 121)⟩,⟨⟨(R u76 Z548 76),Z4055,(R u76 Z548 76),(R u76 Z548 76)⟩,(R Z1367 u59 59),(R Z2221 u108 108),Z3323⟩,⟨Z745,Z1596,Z2409,Z3534⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3762,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1027,(R u101 Z1889 101),(R u56 Z2768 56)⟩,⟨⟨(R u65 Z450 65),Z3907,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u56 Z1195 56),(R Z2058 u120 120),Z3052⟩,⟨⟨Z622,Z4116,Z622,Z622⟩,(R u21 Z1458 21),Z2330,Z3384⟩,⟨Z894,Z1728,(R (R Z2458 u44 44) u64 64),Z3589⟩⟩⟩,⟨⟨⟨⟨Z35,Z3642,Z35,Z35⟩,(R Z931 u81 81),Z1771,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z290,Z3813,Z290,Z290⟩,(R u21 Z1081 21),(R u101 Z1939 101),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u76 Z497 76),Z3964,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u121 Z1274 121),(R (R Z2141 u44 44) u58 58),Z3166⟩,⟨⟨Z687,Z4152,Z687,Z687⟩,(R Z1524 u32 32),Z2359,Z3469⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3668,(R u65 Z71 65),(R u65 Z71 65)⟩,Z967,Z1808,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z352 u69 69),Z3841,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1128,(R u101 Z1987 101),(R u121 Z2934 121)⟩,⟨⟨Z531,(R (R Z4033 u63 63) u127 127),Z531,Z531⟩,(R Z1336 u92 92),Z2188,Z3209⟩,⟨Z724,Z1553,Z2380,Z3506⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1000,Z1850,Z2689⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,(R u85 Z1166 85),(R u56 Z2028 56),(R u121 Z2977 121)⟩,⟨⟨Z557,Z4062,Z557,Z557⟩,(R Z1390 u92 92),(R u37 Z2285 37),Z3328⟩,⟨(R Z772 u80 80),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2417,Z3559⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3767,(R u76 Z176 76),(R u76 Z176 76)⟩,(R Z1037 u92 92),Z1905,Z2796⟩,⟨⟨Z466,Z3915,Z466,Z466⟩,(R u96 Z1219 96),(R u57 Z2067 57),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z643 u5 5),(R (R Z4123 u63 63) u127 127),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1467 21),Z2336,Z3408⟩,⟨Z899,(R Z1735 u33 33),(R (R Z2483 u80 80) u108 108),Z3599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3649,(R u1 Z43 1),(R u1 Z43 1)⟩,Z936,Z1775,Z2586⟩,⟨⟨Z308,Z3820,Z308,Z308⟩,(R u21 Z1085 21),Z1958,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u76 Z501 76),Z3971,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1296,Z2150,(R (R Z3179 u58 58) u64 64)⟩,⟨Z694,Z1533,Z2366,Z3473⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3696,(R u1 Z92 1),(R u1 Z92 1)⟩,Z971,(R Z1817 u97 97),Z2641⟩,⟨⟨Z363,Z3860,Z363,Z363⟩,(R u21 Z1132 21),(R u101 Z1997 101),(R u121 Z2938 121)⟩,⟨⟨(R u76 Z539 76),Z4040,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1341,(R (R Z2195 u44 44) u59 59),(R u96 Z3306 96)⟩,⟨Z730,(R (R Z1576 u32 32) u63 63),Z2386,Z3514⟩⟩,⟨⟨⟨Z141,Z3752,Z141,Z141⟩,(R Z1012 u52 52),(R Z1866 u108 108),(R Z2696 u120 120)⟩,⟨⟨(R u1 Z415 1),Z3878,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1170 85),Z2033,(R u121 Z2981 121)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4104,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1398,Z2299,Z3337⟩,⟨Z779,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R Z2432 u127 127),Z3566⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3775,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u21 Z1044 21),(R u37 Z1910 37),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z478,Z3943,Z478,Z478⟩,(R Z1231 u120 120),(R u57 Z2080 57),(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R Z665 u69 69),Z4131,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1487 85),Z2342,Z3418⟩,⟨(R Z906 u17 17),Z1751,Z2488,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,Z923,Z1756,Z2547⟩,⟨⟨Z261,Z3783,Z261,Z261⟩,(R u85 Z1062 85),(R u101 Z1932 101),(R u56 Z2816 56)⟩,⟨⟨(R u76 Z486 76),Z3951,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u57 Z1248 57),(R u121 Z2106 121),(R u57 Z3111 57)⟩,⟨⟨Z671,Z4139,Z671,Z671⟩,Z1507,Z2347,Z3430⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R u65 Z64 65),(R u65 Z64 65)⟩,Z945,(R Z1791 u33 33),Z2592⟩,⟨⟨Z332,Z3827,Z332,Z332⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R u57 Z2927 57)⟩,⟨⟨Z510,(R (R Z3980 u63 63) u127 127),Z510,Z510⟩,(R Z1312 u58 58),(R Z2166 u108 108),Z3187⟩,⟨Z715,(R u96 Z1540 96),Z2371,Z3493⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3713,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z985 u81 81),Z1831,Z2676⟩,⟨⟨Z377,Z3865,Z377,Z377⟩,(R u21 Z1143 21),Z2011,(R u121 Z2943 121)⟩,⟨⟨(R u76 Z545 76),(R (R Z4049 u63 63) u127 127),(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1364 u59 59),(R Z2218 u108 108),Z3319⟩,⟨Z742,(R u96 Z1584 96),Z2400,Z3522⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3759,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1018,(R u37 Z1875 37),(R u56 Z2765 56)⟩,⟨⟨(R u65 Z437 65),Z3901,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u56 Z1189 56),Z2050,(R u121 Z3039 121)⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z4112,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,(R u21 Z1452 21),(R u101 Z2320 101),Z3353⟩,⟨(R (R Z800 u12 12) u32 32),Z1725,Z2444,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,Z927,(R Z1763 u97 97),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z287,Z3791,Z287,Z287⟩,(R u21 Z1077 21),(R u101 Z1936 101),(R u56 Z2862 56)⟩,⟨⟨Z492,Z3958,Z492,Z492⟩,(R u121 Z1265 121),Z2135,(R u121 Z3137 121)⟩,⟨⟨Z681,Z4146,Z681,Z681⟩,Z1519,Z2354,Z3454⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z957 u17 17),Z1799,Z2610⟩,⟨⟨Z344,Z3832,Z344,Z344⟩,(R u85 Z1110 85),Z1983,(R u121 Z2931 121)⟩,⟨⟨Z528,Z4025,Z528,Z528⟩,Z1331,Z2170,Z3206⟩,⟨(R Z720 u80 80),Z1545,Z2375,Z3501⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3721,(R u65 Z125 65),(R u65 Z125 65)⟩,Z992,(R (R Z1843 u44 44) u52 52),Z2683⟩,⟨⟨(R Z403 u80 80),Z3871,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u85 Z1156 85),Z2022,(R u121 Z2974 121)⟩,⟨⟨Z554,Z4056,Z554,Z554⟩,Z1387,Z2222,Z3325⟩,⟨Z748,(R Z1605 u127 127),Z2412,Z3539⟩⟩,⟨⟨⟨Z173,Z3763,Z173,Z173⟩,Z1028,(R u101 Z1891 101),Z2770⟩,⟨⟨Z455,Z3908,Z455,Z455⟩,(R u56 Z1201 56),(R Z2060 u120 120),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z624,Z4117,Z624,Z624⟩,(R u21 Z1461 21),Z2332,Z3385⟩,⟨Z896,Z1729,(R Z2459 u64 64),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3644,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z932 u81 81),Z1772,Z2579⟩,⟨⟨Z293,Z3814,Z293,Z293⟩,(R u21 Z1082 21),(R u101 Z1940 101),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u76 Z498 76),Z3965,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u121 Z1277 121),(R Z2142 u58 58),Z3167⟩,⟨⟨Z688,(R (R Z4153 u63 63) u127 127),Z688,Z688⟩,(R u96 Z1527 96),Z2361,Z3470⟩⟩,⟨⟨⟨Z88,Z3670,Z88,Z88⟩,Z968,Z1811,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z353,Z3854,Z353,Z353⟩,Z1129,(R u101 Z1988 101),(R u121 Z2935 121)⟩,⟨⟨Z532,Z4034,Z532,Z532⟩,(R Z1337 u92 92),(R (R Z2191 u44 44) u59 59),Z3210⟩,⟨Z727,Z1565,Z2381,Z3508⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3742,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1001,Z1854,Z2693⟩,⟨⟨(R u1 Z408 1),Z3875,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1167 85),Z2029,(R u121 Z2978 121)⟩,⟨⟨Z558,Z4063,Z558,Z558⟩,(R Z1391 u92 92),(R u37 Z2287 37),Z3331⟩,⟨(R Z773 u80 80),(R u96 (R Z1654 u92 92) 96),Z2421,Z3560⟩⟩,⟨⟨⟨Z177,Z3769,Z177,Z177⟩,(R Z1039 u92 92),(R u37 Z1906 37),Z2797⟩,⟨⟨Z469,Z3916,Z469,Z469⟩,Z1220,(R u57 Z2070 57),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z645,Z4124,Z645,Z645⟩,Z1470,Z2339,Z3412⟩,⟨Z900,(R Z1737 u33 33),(R (R Z2484 u80 80) u108 108),Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,Z941,Z1782,Z2588⟩,⟨⟨Z317,Z3821,Z317,Z317⟩,Z1102,(R u37 Z1959 37),(R u57 Z2923 57)⟩,⟨⟨Z502,Z3973,Z502,Z502⟩,Z1300,Z2160,(R (R Z3180 u58 58) u64 64)⟩,⟨Z695,Z1536,Z2367,Z3475⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3707,(R u1 Z101 1),(R u1 Z101 1)⟩,Z972,Z1818,Z2642⟩,⟨⟨Z370,Z3861,Z370,Z370⟩,(R u21 Z1133 21),(R u101 Z1998 101),(R u121 Z2939 121)⟩,⟨⟨(R u76 Z541 76),Z4041,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1353,(R Z2196 u59 59),(R u96 Z3309 96)⟩,⟨Z731,(R (R Z1577 u32 32) u63 63),Z2387,Z3515⟩⟩,⟨⟨⟨Z148,Z3754,Z148,Z148⟩,(R Z1013 u52 52),(R Z1868 u108 108),(R Z2698 u120 120)⟩,⟨⟨(R u1 Z417 1),Z3879,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1171 85),Z2042,(R u121 Z2982 121)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4105,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,Z1403,(R u101 Z2304 101),Z3339⟩,⟨Z781,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R Z2434 u127 127),Z3568⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3776,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1046 21),(R u37 Z1911 37),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z479,Z3944,Z479,Z479⟩,Z1235,(R u121 Z2093 121),(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R Z666 u69 69),(R (R Z4132 u63 63) u127 127),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1488 85),Z2343,Z3420⟩,⟨(R Z908 u17 17),Z1752,(R u57 Z2490 57),Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R u1 Z9 1),(R u1 Z9 1)⟩,Z924,Z1758,Z2548⟩,⟨⟨Z262,Z3784,Z262,Z262⟩,(R u85 Z1066 85),(R u101 Z1933 101),(R (R Z2832 u53 53) u63 63)⟩,⟨⟨(R u76 Z488 76),Z3952,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u57 Z1251 57),Z2117,(R u57 Z3112 57)⟩,⟨⟨Z674,(R (R Z4140 u63 63) u127 127),Z674,Z674⟩,Z1510,Z2348,Z3445⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3658,(R u65 Z65 65),(R u65 Z65 65)⟩,Z946,Z1796,Z2593⟩,⟨⟨Z334,Z3828,Z334,Z334⟩,(R u85 Z1107 85),(R u37 Z1971 37),(R u57 Z2928 57)⟩,⟨⟨Z512,Z4018,Z512,Z512⟩,(R Z1313 u58 58),(R Z2167 u108 108),Z3188⟩,⟨Z716,(R u96 Z1541 96),Z2372,Z3495⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z988 u81 81),(R (R Z1839 u44 44) u52 52),Z2677⟩,⟨⟨Z398,Z3866,Z398,Z398⟩,(R u21 Z1144 21),Z2016,(R u121 Z2944 121)⟩,⟨⟨(R u76 Z546 76),Z4053,(R u76 Z546 76),(R u76 Z546 76)⟩,(R Z1365 u59 59),(R Z2219 u108 108),Z3321⟩,⟨Z743,(R u96 Z1585 96),(R Z2406 u63 63),Z3524⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3760,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1021,(R u37 Z1879 37),(R u56 Z2766 56)⟩,⟨⟨(R u65 Z443 65),Z3902,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u56 Z1192 56),Z2052,(R u121 Z3040 121)⟩,⟨⟨Z619,(R (R Z4113 u63 63) u127 127),Z619,Z619⟩,(R u21 Z1455 21),Z2325,Z3372⟩,⟨(R (R Z803 u12 12) u32 32),Z1726,(R (R Z2456 u44 44) u64 64),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R u65 Z25 65),(R u65 Z25 65)⟩,Z929,Z1765,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z288,Z3792,Z288,Z288⟩,(R u21 Z1078 21),(R u101 Z1937 101),(R u56 Z2863 56)⟩,⟨⟨Z495,Z3959,Z495,Z495⟩,(R u121 Z1268 121),(R (R Z2138 u44 44) u58 58),(R u121 Z3138 121)⟩,⟨⟨Z683,(R (R Z4147 u63 63) u127 127),Z683,Z683⟩,Z1520,Z2356,Z3458⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3665,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z959 u17 17),Z1800,Z2613⟩,⟨⟨(R Z348 u69 69),Z3833,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1111 85),(R u101 Z1985 101),(R u121 Z2932 121)⟩,⟨⟨Z529,Z4026,Z529,Z529⟩,Z1333,Z2181,Z3207⟩,⟨(R Z721 u80 80),Z1546,Z2378,Z3503⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R u65 Z126 65),(R u65 Z126 65)⟩,Z994,(R (R Z1844 u44 44) u52 52),Z2687⟩,⟨⟨(R Z404 u80 80),Z3872,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u85 Z1157 85),(R u56 Z2023 56),(R u121 Z2975 121)⟩,⟨⟨Z555,Z4057,Z555,Z555⟩,(R Z1388 u92 92),(R u37 Z2278 37),Z3326⟩,⟨Z762,(R u96 Z1641 96),Z2413,Z3540⟩⟩,⟨⟨⟨Z174,Z3764,Z174,Z174⟩,Z1031,(R u101 Z1895 101),Z2771⟩,⟨⟨Z459,Z3910,Z459,Z459⟩,(R u96 Z1213 96),(R Z2061 u120 120),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z640 u5 5),Z4121,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u21 Z1462 21),Z2333,Z3390⟩,⟨Z897,Z1732,(R (R Z2460 u44 44) u64 64),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3645,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z933 u81 81),Z1773,Z2580⟩,⟨⟨(R Z296 u69 69),Z3816,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1083 21),(R u101 Z1941 101),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u76 Z499 76),Z3969,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1288,(R (R Z2143 u44 44) u58 58),Z3168⟩,⟨⟨Z689,(R (R Z4166 u63 63) u127 127),Z689,Z689⟩,(R u96 Z1529 96),Z2362,Z3471⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3680,(R u1 Z90 1),(R u1 Z90 1)⟩,Z969,(R Z1813 u97 97),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z359,Z3858,Z359,Z359⟩,(R u21 Z1130 21),(R u101 Z1995 101),(R u121 Z2936 121)⟩,⟨⟨(R Z533 u12 12),Z4038,(R Z533 u12 12),(R Z533 u12 12)⟩,(R Z1338 u92 92),(R (R Z2193 u44 44) u59 59),Z3302⟩,⟨Z728,Z1570,Z2382,Z3509⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3746,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1006,Z1860,(R Z2694 u120 120)⟩,⟨⟨(R u1 Z411 1),Z3876,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1168 85),(R u56 Z2030 56),(R u121 Z2979 121)⟩,⟨⟨Z564,(R (R Z4064 u63 63) u127 127),Z564,Z564⟩,(R Z1392 u92 92),(R u37 Z2290 37),Z3333⟩,⟨(R Z774 u80 80),(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2426,Z3563⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3773,(R u76 Z178 76),(R u76 Z178 76)⟩,(R Z1040 u92 92),(R u37 Z1907 37),Z2799⟩,⟨⟨Z476,(R (R Z3917 u63 63) u127 127),Z476,Z476⟩,(R u96 Z1222 96),(R u57 Z2074 57),Z3083⟩,⟨⟨Z647,Z4125,Z647,Z647⟩,(R u85 Z1475 85),Z2340,Z3415⟩,⟨Z901,Z1749,(R (R Z2486 u80 80) u108 108),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3652,(R u1 Z45 1),(R u1 Z45 1)⟩,Z942,Z1784,Z2589⟩,⟨⟨(R Z323 u5 5),Z3823,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1103 85),(R u37 Z1960 37),(R u57 Z2924 57)⟩,⟨⟨Z503,Z3974,Z503,Z503⟩,Z1305,Z2161,(R (R Z3181 u58 58) u64 64)⟩,⟨Z696,(R u96 Z1537 96),Z2368,Z3488⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3708,(R u1 Z102 1),(R u1 Z102 1)⟩,Z980,Z1819,Z2644⟩,⟨⟨Z371,Z3862,Z371,Z371⟩,(R u21 Z1140 21),(R u101 Z1999 101),(R u121 Z2940 121)⟩,⟨⟨(R u76 Z542 76),Z4042,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1355,Z2213,(R (R Z3311 u120 120) u127 127)⟩,⟨Z734,(R (R Z1578 u32 32) u63 63),Z2389,Z3517⟩⟩,⟨⟨⟨Z151,Z3756,Z151,Z151⟩,(R Z1014 u52 52),(R Z1869 u108 108),(R Z2699 u120 120)⟩,⟨⟨(R u1 Z420 1),Z3881,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1180,Z2044,(R u121 Z3027 121)⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z4106,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,Z1409,(R u101 Z2311 101),Z3341⟩,⟨Z786,Z1712,Z2435,Z3569⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3778,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u21 Z1050 21),(R u37 Z1912 37),Z2806⟩,⟨⟨(R Z480 u12 12),Z3945,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u57 Z1239 57),(R u121 Z2096 121),(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R Z668 u69 69),Z4133,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1496,Z2344,Z3424⟩,⟨Z920,Z1753,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3632,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z925,(R Z1760 u97 97),Z2551⟩,⟨⟨(R Z272 u5 5),Z3786,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1934 101),(R (R (R Z2853 u117 117) u120 120) u127 127)⟩,⟨⟨(R u76 Z489 76),Z3953,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u57 Z1254 57),Z2122,(R u57 Z3124 57)⟩,⟨⟨Z677,Z4141,Z677,Z677⟩,Z1517,Z2349,Z3449⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3660,(R u65 Z66 65),(R u65 Z66 65)⟩,Z954,Z1797,Z2594⟩,⟨⟨Z335,Z3829,Z335,Z335⟩,(R u85 Z1108 85),(R u37 Z1972 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z524,Z4023,Z524,Z524⟩,(R Z1314 u58 58),Z2168,Z3204⟩,⟨(R Z718 u80 80),(R u96 Z1542 96),Z2373,Z3496⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,Z989,(R Z1841 u52 52),Z2681⟩,⟨⟨(R Z400 u80 80),Z3868,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u21 Z1145 21),(R u56 Z2017 56),(R u121 Z2945 121)⟩,⟨⟨(R u76 Z547 76),Z4054,(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1366 u59 59),(R Z2220 u108 108),Z3322⟩,⟨Z744,(R u96 Z1587 96),(R Z2408 u63 63),Z3525⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3761,(R Z165 u12 12),(R Z165 u12 12)⟩,Z1022,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u56 Z2767 56)⟩,⟨⟨(R u65 Z447 65),Z3906,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1194,Z2055,(R u121 Z3041 121)⟩,⟨⟨Z621,Z4114,Z621,Z621⟩,(R u21 Z1456 21),Z2329,Z3375⟩,⟨Z883,Z1727,(R Z2457 u44 44),Z3579⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3641,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z930 u81 81),Z1770,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z289,Z3810,Z289,Z289⟩,(R u21 Z1080 21),(R u101 Z1938 101),(R u56 Z2875 56)⟩,⟨⟨(R u76 Z496 76),(R (R Z3960 u63 63) u127 127),(R u76 Z496 76),(R u76 Z496 76)⟩,(R u121 Z1271 121),(R (R Z2140 u44 44) u58 58),Z3158⟩,⟨⟨Z684,Z4151,Z684,Z684⟩,(R Z1521 u32 32),Z2358,Z3467⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3666,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z962 u17 17),Z1801,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z349 u69 69),Z3835,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1112 85),(R u101 Z1986 101),(R u121 Z2933 121)⟩,⟨⟨Z530,Z4031,Z530,Z530⟩,(R Z1335 u92 92),Z2185,Z3208⟩,⟨(R Z723 u80 80),Z1551,Z2379,Z3505⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R u65 Z127 65),(R u65 Z127 65)⟩,Z995,Z1847,Z2688⟩,⟨⟨(R Z405 u80 80),Z3873,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u85 Z1158 85),(R u56 Z2025 56),(R u121 Z2976 121)⟩,⟨⟨Z556,Z4058,Z556,Z556⟩,(R Z1389 u92 92),(R u37 Z2284 37),Z3327⟩,⟨(R Z771 u80 80),(R u96 Z1647 96),Z2415,Z3543⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3765,(R u76 Z175 76),(R u76 Z175 76)⟩,(R Z1036 u92 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2778 u53 53)⟩,⟨⟨Z465,Z3911,Z465,Z465⟩,(R u96 Z1216 96),Z2064,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z642 u5 5),Z4122,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u21 Z1464 21),Z2335,Z3399⟩,⟨Z898,(R Z1734 u33 33),(R (R Z2461 u44 44) u64 64),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3647,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z934 u81 81),Z1774,Z2583⟩,⟨⟨(R Z298 u69 69),Z3817,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1084 21),Z1957,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u76 Z500 76),Z3970,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1294,Z2148,Z3178⟩,⟨⟨Z690,(R (R Z4167 u63 63) u127 127),Z690,Z690⟩,(R u96 Z1530 96),Z2365,Z3472⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3689,(R u1 Z91 1),(R u1 Z91 1)⟩,Z970,(R Z1814 u97 97),Z2630⟩,⟨⟨Z360,Z3859,Z360,Z360⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R u121 Z2937 121)⟩,⟨⟨(R Z534 u12 12),Z4039,(R Z534 u12 12),(R Z534 u12 12)⟩,(R Z1340 u92 92),(R (R Z2194 u44 44) u59 59),(R u96 Z3303 96)⟩,⟨Z729,(R (R Z1575 u32 32) u63 63),Z2383,Z3512⟩⟩,⟨⟨⟨Z139,Z3749,Z139,Z139⟩,(R Z1011 u52 52),(R Z1865 u108 108),(R Z2695 u120 120)⟩,⟨⟨(R u1 Z414 1),Z3877,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1169 85),(R u56 Z2031 56),(R u121 Z2980 121)⟩,⟨⟨(R u76 Z593 76),Z4103,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1396,(R u37 Z2296 37),Z3335⟩,⟨(R Z775 u80 80),(R u96 (R Z1656 u80 80) 96),(R Z2429 u127 127),Z3564⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3774,(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1041 u92 92),(R u37 Z1908 37),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z477,Z3940,Z477,Z477⟩,(R u96 Z1225 96),(R u57 Z2076 57),(R Z3100 u92 92)⟩,⟨⟨Z648,Z4130,Z648,Z648⟩,(R u85 Z1481 85),Z2341,Z3417⟩,⟨Z903,Z1750,(R (R Z2487 u80 80) u108 108),Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3653,(R u65 Z62 65),(R u65 Z62 65)⟩,Z943,Z1785,Z2590⟩,⟨⟨(R Z326 u5 5),Z3824,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1104 85),(R u37 Z1961 37),(R u57 Z2925 57)⟩,⟨⟨Z504,Z3978,Z504,Z504⟩,(R Z1310 u58 58),(R Z2164 u108 108),(R Z3183 u58 58)⟩,⟨Z697,(R u96 Z1538 96),Z2369,Z3489⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3710,(R u1 Z103 1),(R u1 Z103 1)⟩,Z982,Z1822,Z2646⟩,⟨⟨Z373,Z3863,Z373,Z373⟩,(R u21 Z1141 21),(R u101 Z2000 101),(R u121 Z2941 121)⟩,⟨⟨(R u76 Z543 76),Z4047,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1358,Z2214,Z3317⟩,⟨Z735,(R u96 Z1580 96),Z2391,Z3519⟩⟩,⟨⟨⟨Z157,Z3757,Z157,Z157⟩,(R Z1015 u52 52),(R Z1870 u108 108),Z2753⟩,⟨⟨Z429,Z3896,Z429,Z429⟩,Z1182,Z2046,(R u121 Z3028 121)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4107,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,Z1447,(R u101 Z2313 101),Z3351⟩,⟨Z792,Z1723,Z2437,Z3570⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3780,(R u76 Z187 76),(R u76 Z187 76)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1913 37),(R u56 Z2812 56)⟩,⟨⟨(R Z481 u12 12),Z3949,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u57 Z1242 57),(R u121 Z2100 121),(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R Z669 u69 69),Z4134,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1500,Z2345,Z3427⟩,⟨Z921,Z1754,(R u121 Z2516 121),Z3610⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
