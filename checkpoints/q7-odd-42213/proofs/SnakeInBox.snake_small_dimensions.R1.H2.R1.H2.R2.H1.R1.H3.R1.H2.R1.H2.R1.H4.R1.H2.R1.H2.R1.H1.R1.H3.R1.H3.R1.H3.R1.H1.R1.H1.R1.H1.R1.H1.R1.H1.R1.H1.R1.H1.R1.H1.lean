import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2720998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126458199326806) (lf 57349) (lf 57349)) (lf 11745419407) (lf 5839151123) (lf 3277079)) (node (lf 9887797121270329483268) (lf 855784546461073558) (lf 193520556818512) (lf 3342663)) (node (lf 100615582834835) (lf 140200686117047) (lf 139104127393965) (lf 3408241)) (node (lf 99517413499013) (lf 57729796874249) (lf 16980599003) (lf 123155772080156))) (node (node (node (lf 4630814725) (lf 138554572243056) (lf 4630814725) (lf 4630814725)) (lf 11879686289) (lf 1761367) (lf 3293473)) (node (lf 1543675923) (lf 1548349) (lf 13134568226422340206660) (lf 3375445)) (node (lf 1261025489527668744) (lf 12953575585) (lf 140203907735783) (lf 3416479)) (node (lf 15503515783) (lf 7315529805) (lf 16980484285) (lf 2064508))) (node (node (lf 4765048839) (lf 12550824083) (lf 1761433) (lf 3211569)) (node (lf 46732801122323) (lf 68723570745373) (lf 13208364209916567371814) (lf 3318163)) (node (lf 10478020867438799912972) (lf 125907840311429) (lf 62129722695761) (lf 100065222246416)) (node (lf 1433773) (lf 5302181903) (lf 2089153) (lf 123157516910646))) (node (node (lf 9739988966106397196292) (lf 1499191) (lf 139103053717661) (lf 3178813)) (node (lf 99516339658901) (lf 139100905971869) (lf 1941613) (lf 3539301)) (node (lf 10625612834976674545680) (lf 127007486189767) (lf 811059) (lf 109961363914776)) (node (lf 12684992677) (lf 62128917192781) (lf 3318163) (lf 117661166649416)))) (node (node (node (node (lf 1106053) (lf 125359358771296) (lf 1106053) (lf 1106053)) (lf 8781505959783715618958) (lf 14430134419) (lf 3424537)) (node (lf 113261375774854) (lf 4228341811) (lf 1843361) (lf 3457353)) (node (lf 118209782145159) (lf 1144019871287689390) (lf 1957999) (lf 3539313)) (node (lf 1026919682631049348) (lf 12101532530700077023240) (lf 1144052860663316666) (lf 138548935098396))) (node (node (lf 13221568645) (lf 16174686353) (lf 1540282755446358038) (lf 3326245)) (node (lf 10134659219) (lf 33539064504349) (lf 13134568226422339960868) (lf 3490133)) (node (lf 10268876937) (lf 46734412161093) (lf 140203773452463) (lf 3539325)) (node (lf 11879637157) (lf 14027432133) (lf 1720444884832075870) (lf 109963242962996))) (node (node (lf 10134610055) (lf 33538661720085) (lf 1843401) (lf 3375413)) (node (lf 29138736029701) (lf 106115557187765) (lf 131407143526567) (lf 3473761)) (node (lf 8117414155484147122316) (lf 1026937276964839556) (lf 13577312605488510795824) (lf 117657408552976)) (node (lf 1417261) (lf 16040730831) (lf 1974497) (lf 138550679928886))) (node (node (lf 13490004103) (lf 34638307581975) (lf 9298167940976811278492) (lf 3375425)) (node (lf 117110136283269) (lf 9298023808194401632412) (lf 68727060930637) (lf 3457383)) (node (lf 1008911880453062808) (lf 127008023044231) (lf 2056371) (lf 125354526933016)) (node (lf 8707709976289488437388) (lf 62127843385361) (lf 3449251) (lf 131954818023496)))) (node (node (node (node (lf 1089541) (lf 139653010145376) (lf 1089541) (lf 1089541)) (lf 62126769446957) (lf 186922681647124) (lf 3244315)) (node (lf 97317584773257) (lf 12819341499) (lf 15504023779) (lf 3244363)) (node (lf 18143619768341) (lf 35738356260897) (lf 69826572574799) (lf 3506547)) (node (lf 56628540137479) (lf 13490495625) (lf 1711436586065690684) (lf 1572928))) (node (node (lf 13221666949) (lf 3959873587) (lf 14967038151) (lf 3326247)) (node (lf 14161207443) (lf 35738221977629) (lf 125909249589412) (lf 3424599)) (node (lf 1270064576834265106) (lf 55530236715013) (lf 1144045712428351662) (lf 3441023)) (node (lf 11812520100) (lf 15906611405) (lf 17114816751) (lf 125356405981236))) (node (node (lf 13355901063) (lf 11363464594523139899412) (lf 1008923978503880856) (lf 3522869)) (node (lf 46732801187861) (lf 139100906021021) (lf 130857387704486) (lf 3228003)) (node (lf 35736342732825) (lf 56630687899719) (lf 16175194289) (lf 131951059927056)) (node (lf 4094009381) (lf 16040845519) (lf 3162371) (lf 117660629778496))) (node (node (lf 13490004101) (lf 1396149973036613654) (lf 53332690001999) (lf 3506497)) (node (lf 47830433718291) (lf 35738356211759) (lf 13429734148748914294828) (lf 3178861)) (node (lf 1315079681447600132) (lf 44535120453701) (lf 137454121795762) (lf 139648178307096)) (node (lf 7449485359) (lf 114912858284177) (lf 3383707) (lf 123159530176596)))) (node (node (node (node (lf 4630585349) (lf 139653278580836) (lf 4630585349) (lf 4630585349)) (lf 12953460911) (lf 117112149942421) (lf 3440925)) (node (lf 7674638256168252850316) (lf 12819325083) (lf 59930162520101) (lf 3359055)) (node (lf 10330320810210796666888) (lf 11806208975238779502624) (lf 69826438094895) (lf 3187075)) (node (lf 11745419399) (lf 1794253) (lf 16980599021) (lf 1835104))) (node (node (lf 2617319431) (lf 12550840499) (lf 999917328870719638) (lf 3260715)) (node (lf 15944596496403) (lf 68723839311901) (lf 57731273252903) (lf 3391835)) (node (lf 33537051025429) (lf 11953940561512800755716) (lf 62129856946225) (lf 83572547584016)) (node (lf 11812503688) (lf 6376005711) (lf 1148555359906676926) (lf 105565330604086))) (node (node (lf 13745036271623) (lf 103366241173652) (lf 12765696389844703002650) (lf 3473719)) (node (lf 99516071190675) (lf 106115557073053) (lf 57731273498697) (lf 3391845)) (node (lf 35736342700049) (lf 56630687883271) (lf 1007715) (lf 1245208)) (node (lf 7315234829) (lf 62127843434569) (lf 3227907) (lf 131954281152576))) (node (node (lf 7379382255801213173892) (lf 104465887019174) (lf 69825364418639) (lf 3227973)) (node (lf 47832446984211) (lf 69823216672815) (lf 132507057823917) (lf 3211631)) (node (lf 15369347237) (lf 57729259986953) (lf 8389615675) (lf 105563585773596)) (node (lf 11879702695) (lf 5839167571) (lf 3244301) (lf 138552693194836))))) (node (node (node (node (node (lf 155653) (lf 131955757547606) (lf 155653) (lf 155653)) (lf 16040452263) (lf 14698586323) (lf 3293463)) (node (lf 86321394720901) (lf 1531963) (lf 193520556818464) (lf 3375433)) (node (lf 100615582834823) (lf 140200551866551) (lf 1080994217999302828) (lf 3441009)) (node (lf 125906229502117) (lf 12101532530700077023300) (lf 16980598971) (lf 125354795368476))) (node (node (node (lf 9463472261) (lf 139654083887216) (lf 9463472261) (lf 9463472261)) (lf 16174686381) (lf 52232641470535) (lf 3178789)) (node (lf 1812111379) (lf 35738222026805) (lf 13134568226422340206628) (lf 3391829)) (node (lf 10805780631) (lf 12953559217) (lf 132507192058063) (lf 3441021)) (node (lf 127005875364007) (lf 5436448781) (lf 16980353213) (lf 2080894))) (node (node (lf 10134560903) (lf 837769598330101906) (lf 1843413) (lf 3326257)) (node (lf 15944596496389) (lf 95507501207548606221221916) (lf 13208337187768711561254) (lf 3375457)) (node (lf 121508719730829) (lf 125908377182341) (lf 62129722695729) (lf 105562780467216)) (node (lf 1532077) (lf 7449731087) (lf 2072817) (lf 125356540198966))) (node (node (lf 9740205138888510980100) (lf 34638307680295) (lf 139103053652125) (lf 3277117)) (node (lf 99516071190661) (lf 139100905906333) (lf 68727060930661) (lf 3359079)) (node (lf 88521223381137) (lf 127008023060679) (lf 679987) (lf 116558433779736)) (node (lf 11611185293) (lf 53331750395921) (lf 3326211) (lf 123158724870216)))) (node (node (node (node (lf 1204357) (lf 126458870415456) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 981902380739747986) (lf 3473689)) (node (lf 44533509398537) (lf 4228341787) (lf 1859683) (lf 3490121)) (node (lf 819738705199775878) (lf 1144019871287656622) (lf 69826572574823) (lf 3359091)) (node (lf 1368103) (lf 12101532530700077006856) (lf 2072701) (lf 139648446742556))) (node (node (lf 11074117765) (lf 8855301943827497320592) (lf 1540278906820018198) (lf 3211559)) (node (lf 12013707411) (lf 68723570860085) (lf 130307497435301) (lf 3539285)) (node (lf 720660063086346376) (lf 55530505183301) (lf 131407143362735) (lf 3359103)) (node (lf 11879637129) (lf 15906513101) (lf 1720444884832075838) (lf 116560312827956))) (node (node (lf 11208351879) (lf 1387141674136125476) (lf 15101141145) (lf 3391797)) (node (lf 46730922074117) (lf 106115557187741) (lf 127008828350631) (lf 3490145)) (node (lf 8117414157133615890572) (lf 1630279) (lf 13577312605488242360368) (lf 123154966773776)) (node (lf 3288703013) (lf 14966972615) (lf 1974465) (lf 139650191573046))) (node (node (lf 84122371432581) (lf 1396149973036711974) (lf 1826911) (lf 3408193)) (node (lf 7822122132367603810436) (lf 1564735) (lf 68727060930605) (lf 3506535)) (node (lf 1351717) (lf 963883583378350214) (lf 1859795) (lf 126454038577176)) (node (lf 1433647) (lf 62128917192721) (lf 3482023) (lf 138551887888456)))) (node (node (node (node (lf 872488965) (lf 126459138850916) (lf 872488965) (lf 872488965)) (lf 62126769446929) (lf 1531270608053633044) (lf 3277083)) (node (lf 6493974569610265067656) (lf 12685107379) (lf 15436906723) (lf 3260747)) (node (lf 13745439023113) (lf 35738221944865) (lf 69826572574767) (lf 3539315)) (node (lf 1324087980348203014) (lf 936859236700815496) (lf 208915598884924) (lf 1638472))) (node (node (lf 13221798021) (lf 3691405331) (lf 14967038103) (lf 3162411)) (node (lf 12013756563) (lf 68723839311925) (lf 1062975421309026468) (lf 3473751)) (node (lf 102814874558611) (lf 55531042086981) (lf 1974385) (lf 3473791)) (node (lf 96768164659336) (lf 15906480269) (lf 17114718399) (lf 131953475846196))) (node (node (lf 13356032135) (lf 1387141674136010772) (lf 6376087635) (lf 3359031)) (node (lf 46732801122309) (lf 106115557138605) (lf 127008761233574) (lf 3309923)) (node (lf 53328528777241) (lf 47833655336967) (lf 16175177905) (lf 138548129792016)) (node (lf 3020201997) (lf 16040714383) (lf 3187075) (lf 123158187999296))) (node (node (lf 10268844169) (lf 11437260579116744491030) (lf 69825498701911) (lf 3522881)) (node (lf 30238247673863) (lf 69823350956087) (lf 13429788193594314162220) (lf 3309933)) (node (lf 1315106069726666756) (lf 57729259987013) (lf 2056315) (lf 1277980)) (node (lf 4228243495) (lf 123709085524113) (lf 3178761) (lf 125358553464916)))) (node (node (node (node (lf 2483134469) (lf 131956831289446) (lf 2483134469) (lf 2483134469)) (lf 11879702673) (lf 14832803989) (lf 3490077)) (node (lf 7674638256168252850312) (lf 16845889723) (lf 59930430971973) (lf 3178833)) (node (lf 1261025489527685140) (lf 1441187619047604256) (lf 13503521126143398363182) (lf 3219847)) (node (lf 15503581351) (lf 1794255) (lf 16980598973) (lf 1867876))) (node (node (lf 4764803079) (lf 12148170899) (lf 1761493) (lf 3309867)) (node (lf 29138736029715) (lf 33538661785629) (lf 61029808365639) (lf 3440987)) (node (lf 33537319477269) (lf 11953940565911115702276) (lf 62129856913489) (lf 85771570872336)) (node (lf 385069) (lf 7449747535) (lf 2089213) (lf 109963377180726))) (node (node (lf 40133852209159) (lf 99517749035156) (lf 9224371956933029675162) (lf 3506487)) (node (lf 99516339626131) (lf 139101174472861) (lf 62129454243913) (lf 3424613)) (node (lf 53328528744465) (lf 12027664488512367419398) (lf 1007699) (lf 98966247473176)) (node (lf 11879686309) (lf 62128917192783) (lf 3252619) (lf 138551351017536))) (node (node (lf 1155085) (lf 104465887019158) (lf 12913288357382577635406) (lf 3211591)) (node (lf 47832446984199) (lf 11732696719620923932718) (lf 139104127590605) (lf 3285391)) (node (lf 12148056197) (lf 57729796874309) (lf 8523833435) (lf 109961632350236)) (node (lf 12819243183) (lf 6107603027) (lf 3326221) (lf 139652204838996))))) (node (node (node (node (node (lf 155655) (lf 138552827412566) (lf 155655) (lf 155655)) (lf 16040583343) (lf 14295916691) (lf 3375385)) (node (lf 95118293082253) (lf 4228358203) (lf 1585320401457250336) (lf 3408201)) (node (lf 118209782161559) (lf 140200551833775) (lf 1135039063399170220) (lf 3457393)) (node (lf 125905692565637) (lf 12101424440460528091144) (lf 17114816699) (lf 126454307012636))) (node (node (node (lf 10000343173) (lf 139654889193596) (lf 10000343173) (lf 10000343173)) (lf 12953460881) (lf 52232641372183) (lf 3227941)) (node (lf 1812127763) (lf 35738222026781) (lf 13134550210374361710628) (lf 3424597)) (node (lf 10268893321) (lf 869299194305052832) (lf 132507192058031) (lf 3473789)) (node (lf 127005875298439) (lf 7315497029) (lf 1139548160517701820) (lf 100067638165556))) (node (node (lf 11208302727) (lf 1482805) (lf 1745097) (lf 3227955)) (node (lf 29139004497941) (lf 95509714830349899919622172) (lf 13208364209916567142438) (lf 3408225)) (node (lf 6936696433977169445004) (lf 954875284611965060) (lf 13577312605488510992464) (lf 109960827043856)) (node (lf 1532079) (lf 100949364644900102929432590) (lf 2072801) (lf 126456051843126))) (node (node (lf 9731907719) (lf 34638307680279) (lf 9298167940976811344076) (lf 3277119)) (node (lf 99516339626117) (lf 7084401006900703232156) (lf 62129722662989) (lf 3408231)) (node (lf 123705863938201) (lf 127007083520135) (lf 1666398938913718322) (lf 117657945423896)) (node (lf 15906218149) (lf 62128917192777) (lf 3350935) (lf 125357748158536)))) (node (node (node (node (lf 1204359) (lf 131956428636256) (lf 1204359) (lf 1204359)) (lf 35737416622097) (lf 1744981) (lf 3490073)) (node (lf 114908697059465) (lf 8254873627) (lf 6913040483) (lf 3162443)) (node (lf 963853893275631750) (lf 1581121) (lf 62129856897103) (lf 3391859)) (node (lf 30239724199943) (lf 110514274869385) (lf 68727732019261) (lf 1474612))) (node (node (lf 13221601413) (lf 1466419) (lf 1540282755446259734) (lf 3227943)) (node (lf 14161191059) (lf 68723570860061) (lf 129757741859012) (lf 3359063)) (node (lf 1270046982634954770) (lf 55531042054213) (lf 1080995317645164718) (lf 3383707)) (node (lf 11879620745) (lf 15906480325) (lf 1720444884831944766) (lf 117659824472116))) (node (node (lf 13355835527) (lf 1387141674136125460) (lf 1843353) (lf 3424565)) (node (lf 46732801155093) (lf 103916399665309) (lf 131407143297191) (lf 3514795)) (node (lf 1318945) (lf 47834058006599) (lf 13577312604388730732592) (lf 125353990062096)) (node (lf 4094042157) (lf 16040714439) (lf 1843393) (lf 109964048269376))) (node (node (lf 9731907717) (lf 1396149973036711958) (lf 53332690034775) (lf 3440961)) (node (lf 1237015) (lf 35738356244535) (lf 68726792429645) (lf 3539303)) (node (lf 55528894341157) (lf 1035941177416278150) (lf 1859763) (lf 131951596797976)) (node (lf 3288719399) (lf 101553310987325458780586000) (lf 3514795) (lf 139651399532616)))) (node (node (node (node (lf 1409359877) (lf 131956697071716) (lf 1409359877) (lf 1409359877)) (lf 11215908654132681342992) (lf 1531270608053633044) (lf 3293467)) (node (lf 7674566190327676371080) (lf 12685107355) (lf 1876069) (lf 3293515)) (node (lf 18143619768329) (lf 1441187619047702576) (lf 69826438291535) (lf 3252619)) (node (lf 1324114368627269638) (lf 181425459019852) (lf 1711436586065690684) (lf 1736788))) (node (node (lf 1105927) (lf 11289668611578937106450) (lf 14430036119) (lf 3195179)) (node (lf 7748434236364146507923) (lf 35738221912093) (lf 129757741613220) (lf 3490135)) (node (lf 119859250946194) (lf 55531042021381) (lf 62129856946281) (lf 3506559)) (node (lf 11141415048) (lf 1695823) (lf 17114587327) (lf 138550545711156))) (node (node (lf 7305658333200028598407) (lf 103915996881045) (lf 6107586587) (lf 3408183)) (node (lf 83417800140907063963435012) (lf 106115557138589) (lf 130857387475110) (lf 3342691)) (node (lf 53328528777233) (lf 56629748359175) (lf 16174948529) (lf 139647641436176)) (node (lf 7315234853) (lf 1712209) (lf 3195139) (lf 125357211287616))) (node (node (lf 13490069641) (lf 105015642841255) (lf 69825498701903) (lf 3547567)) (node (lf 47830433718279) (lf 69823350956079) (lf 13429788191944442740780) (lf 3342701)) (node (lf 12148121765) (lf 57729796874311) (lf 8523849851) (lf 98966515908636)) (node (lf 7449468967) (lf 132506252353681) (lf 3211529) (lf 126458065109076)))) (node (node (node (node (lf 2483200005) (lf 138553901154406) (lf 2483200005) (lf 2483200005)) (lf 16174686383) (lf 14295802005) (lf 3522845)) (node (lf 7674638256168252833928) (lf 12550824091) (lf 57731139018789) (lf 3211601)) (node (lf 1261021641035644936) (lf 1441187618913386528) (lf 13503584177088541343790) (lf 3375485)) (node (lf 12282290311) (lf 14631420108) (lf 139105067180221) (lf 1884262))) (node (node (lf 2617434119) (lf 12550856883) (lf 1843415) (lf 3326251)) (node (lf 46730922074131) (lf 68723570810925) (lf 61029808136231) (lf 3490139)) (node (lf 10478020867438799962132) (lf 125907571875973) (lf 62129856913457) (lf 1179664)) (node (lf 483375) (lf 6375989319) (lf 2089201) (lf 116560447045686))) (node (node (lf 40133852209157) (lf 846776247694688404) (lf 139103053766813) (lf 3522871)) (node (lf 117110136283283) (lf 103915996946589) (lf 62129454227529) (lf 3457381)) (node (lf 53330676293657) (lf 12027736546106405347334) (lf 1007667) (lf 100065759117336)) (node (lf 12685025453) (lf 53331750395977) (lf 3260675) (lf 139650862661696))) (node (node (lf 15944059559941) (lf 100617260679318) (lf 1843297) (lf 3227975)) (node (lf 10256632912558071889926) (lf 106115691405495) (lf 139104127590573) (lf 3342703)) (node (lf 15369412773) (lf 44535120437257) (lf 8523833403) (lf 116558702215196)) (node (lf 16040468655) (lf 5704933395) (lf 3178773) (lf 123159664394326))))) (node (node (node (node (node (lf 141838207991812) (lf 139652339056726) (lf 141838207991812) (lf 141838207991812)) (lf 16040452239) (lf 14698602707) (lf 3408153)) (node (lf 918828892453707908) (lf 4094124083) (lf 193520556703776) (lf 3424585)) (node (lf 118209782145171) (lf 1144019871287689398) (lf 1135037413527748780) (lf 3482023)) (node (lf 125906229436549) (lf 12101532526851584983048) (lf 16846119099) (lf 131951865233436))) (node (node (lf 11074084997) (lf 16174817457) (lf 1540282755446358086) (lf 3309861)) (node (lf 5570224147) (lf 68723839311931) (lf 13134568224772871192612) (lf 3473749)) (node (lf 10805780629) (lf 1613893) (lf 140203773452495) (lf 3506557)) (node (lf 1035927981531652230) (lf 7315496973) (lf 2089087) (lf 105565196386356))) (node (node (lf 13355786375) (lf 33538661834773) (lf 1745049) (lf 3309875)) (node (lf 46731190542357) (lf 95509714816837451367415836) (lf 131407143526599) (lf 3440993)) (node (lf 8117288054694580748428) (lf 1026932878649892996) (lf 13577312605488510992432) (lf 116557896908816)) (node (lf 12483674284) (lf 14027448519) (lf 2072769) (lf 131953610063926))) (node (node (lf 10268778631) (lf 30239992635415) (lf 8265136760400524181660) (lf 3350935)) (node (lf 117110136348821) (lf 9298023808194401697964) (lf 62129722662957) (lf 3424615)) (node (lf 106113677893777) (lf 127008023109831) (lf 2056419) (lf 123155503644696)) (node (lf 15906349229) (lf 53331750363153) (lf 3416479) (lf 126457259802696)))) (node (node (node (node (lf 9798992004) (lf 138553498501216) (lf 9798992004) (lf 9798992004)) (lf 62126769446959) (lf 186922681647172) (lf 3522841)) (node (lf 97316510998665) (lf 94905178124558541550665754) (lf 194620404039779) (lf 3195211)) (node (lf 1253401) (lf 35738356260913) (lf 62129856897071) (lf 3424627)) (node (lf 56628540203047) (lf 13490512009) (lf 208915598884972) (lf 1490998))) (node (node (lf 11074183301) (lf 3691421747) (lf 14430134471) (lf 3309863)) (node (lf 10403111059) (lf 35738221977645) (lf 129757741858980) (lf 3408215)) (node (lf 1270064574820999186) (lf 46734143692805) (lf 1144046262788145326) (lf 3408255)) (node (lf 96768164659336) (lf 13758931085) (lf 1720444884026638398) (lf 123157382692916))) (node (node (lf 11208417415) (lf 1387137825643986964) (lf 1646745) (lf 3506485)) (node (lf 46731190509573) (lf 139100906021045) (lf 130857387704518) (lf 3539297)) (node (lf 18143888220177) (lf 56630151028807) (lf 16175194349) (lf 126453501706256)) (node (lf 7315267629) (lf 13893165199) (lf 1144052859925168320) (lf 116561118134336))) (node (node (lf 10268778629) (lf 1396146124410372118) (lf 69825498701915) (lf 3473729)) (node (lf 30238247673875) (lf 69823350956091) (lf 68726792429613) (lf 3228009)) (node (lf 55528894275589) (lf 1646665) (lf 1728691) (lf 138548666662936)) (node (lf 4228259887) (lf 101553901283135817486237712) (lf 3547567) (lf 117661971955796)))) (node (node (node (node (lf 2483101701) (lf 138553766936676) (lf 2483101701) (lf 2483101701)) (lf 11216124826914795126800) (lf 186922681532436) (lf 3326235)) (node (lf 7674638247921714299016) (lf 16845873339) (lf 59930162520133) (lf 3342667)) (node (lf 18143619751945) (lf 1441187619047702560) (lf 69826438291503) (lf 3449251)) (node (lf 12282355879) (lf 1695949) (lf 208915598770236) (lf 1753174))) (node (node (lf 1543577607) (lf 12282405043) (lf 122609976533143) (lf 3244331)) (node (lf 1220629) (lf 68723839311917) (lf 1892455) (lf 3539287)) (node (lf 1286173) (lf 11953868503918762827780) (lf 62129856946257) (lf 3539327)) (node (lf 11812520072) (lf 5436465223) (lf 140204578824383) (lf 139650057355316))) (node (node (lf 1122313) (lf 103366241173668) (lf 8255135771) (lf 3424567)) (node (lf 86321931657363) (lf 139101174472885) (lf 62129454243941) (lf 3375461)) (node (lf 53330676293661) (lf 56630687948871) (lf 1085498367919390896) (lf 85772107743256)) (node (lf 7315365933) (lf 53331750412361) (lf 3219847) (lf 126456722931776))) (node (node (lf 13490135177) (lf 105015642742935) (lf 69825364451415) (lf 3178821)) (node (lf 47832447000599) (lf 69823216705591) (lf 132507057823949) (lf 3162479)) (node (lf 11611185285) (lf 44535120453641) (lf 8389615707) (lf 100066027552796)) (node (lf 7449600047) (lf 1728595) (lf 3293449) (lf 131955623329876)))) (node (node (node (node (lf 4630683653) (lf 139653412798566) (lf 4630683653) (lf 4630683653)) (lf 12953460909) (lf 990909030104334484) (lf 3211553)) (node (lf 1204243) (lf 16845856923) (lf 59930162274341) (lf 3244369)) (node (lf 1261025489527685128) (lf 12953575601) (lf 13503584176538181550126) (lf 3391869)) (node (lf 15503646887) (lf 5436448837) (lf 16980484317) (lf 1966192))) (node (node (lf 4764917767) (lf 12282388627) (lf 1761481) (lf 3178801)) (node (lf 46731190509587) (lf 68723570810909) (lf 13208364209916567371846) (lf 3211615)) (node (lf 10478020865789331144716) (lf 125908377247941) (lf 62129856716849) (lf 98965710602256)) (node (lf 163831125229612) (lf 7449731143) (lf 2089185) (lf 117659958689846))) (node (node (lf 40133852274697) (lf 103366241058964) (lf 139103322218653) (lf 3391803)) (node (lf 86321931657349) (lf 139100905971885) (lf 1621353597059760200) (lf 3506533)) (node (lf 53330676293649) (lf 12027736550504854511622) (lf 811091) (lf 105563317338136)) (node (lf 15906250925) (lf 62127843418185) (lf 3293443) (lf 116561655005256))) (node (node (lf 42333143965709) (lf 104465886920854) (lf 53332689952801) (lf 3293511)) (node (lf 10256777044238822162438) (lf 106115691372719) (lf 130307497500845) (lf 3375473)) (node (lf 15369281669) (lf 57729259970569) (lf 17114833147) (lf 117658213859356)) (node (lf 12819226791) (lf 6107619411) (lf 3227925) (lf 125358687682646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109a413c351084d 0xe52414c35708e2 0x121c24183e108da 0x182438b86c69057) (w 0x60416e825e905b 0x8dc13d418181ca 0x3940bd825e905f 0x20ce2ba85ac9063)) (q (w 0x51241ac3f90851 0x103a41bc1e103c6 0x1a9c41cc58f0ab6 0x1b742f485eb0e46) (w 0xcb426e84a90db6 0x156c2d6483b89c6 0x20fe39086d8907b 0x33412648418e02))) (q (q (w 0x1cb43564843845e 0x194a423c683108b 0x212e30288498e5a 0x8bc08d884d84da) (w 0x1c8438f484f819a 0x163c429c6c510a3 0x13b442bc48310ab 0x216e311817290b3)) (q (w 0x217600385d10ba6 0x46a42fc56d09a1 0x142c2d5486181ee 0x2196422860490c7) (w 0x219e2d6855d04d9 0x17a42f687310cb6 0x10a2434c6b10d6a 0x8bc136486b8ac6)))) (q (q (q (w 0x21be1fc841090db 0x21c606c80e3001d 0x1c74439c72d0e55 0x163c428870090eb) (w 0x31412648778a8a 0x21ee2b182b110f3 0x21f62e385c50fa5 0x21f440785cd0fb5)) (q (w 0x220624684be90ff 0x1eae3d484450f55 0x220e3e684450f9d 0x2216223844f0fbd) (w 0x22143b084450ec5 0x113c22687e2910b 0x1d842248766910f 0x1cb43504887910e))) (q (q (w 0x1c2c2b248898d5a 0x1c84335470b8be2 0x17042dd87da9117 0x20942e387dc911b) (w 0x1c6c347488f911a 0x224e39686c29123 0x225e24288958e56 0x121244cc7170c99)) (q (w 0x1b2c242489b8d86 0x1aca44ec6710bda 0x192244fc6e90e0e 0x157c25248a19092) (w 0x229639086a29147 0x224c35648a78d8a 0x22a636284869127 0x194c13548ab8bce))))) (q (q (q (q (w 0x17c43618486915b 0x22ae45586a2915f 0x16ba458c893084d 0x1b0c459c5f10e56) (w 0x22de36686ca916b 0x222c32548b98ce2 0x115c14681309177 0x115e2ba85a8851b)) (q (w 0x186445ec7170d49 0x93a30cc141082a 0x22fe35485ed0c9e 0x109c460c55b0b51) (w 0x231638c86609187 0x16aa456c5f11159 0xbcc2d648c78aea 0x19a2465c5751193))) (q (q (w 0x19a418d48cd8e5a 0x2346396871c919f 0x71a469c8490cd1 0x87c0e348d582ea) (w 0x2366117824e91af 0x180a46dc72d0dfd 0x234c18d46038bc2 0x186e2f6861a91bb)) (q (w 0xe5431d86c10d29 0x67413e48df837e 0x238e11d825891c3 0x37400748e581ba) (w 0xf041e188c291cf 0x6fc2f2863c8783 0x18f641e84268787 0x962461c50b0b5d)))) (q (q (q (w 0x76c0e348e9846e 0x23b6390864a91d7 0x1aa4477c6cd0c9d 0x22fe45f841291e3) (w 0x11043f048f3845e 0x1c1c35348f5889e 0x23e620988f78dba 0x67c26a48fb894a)) (q (w 0x23fe170825891fb 0x1caa480c303038d 0x22ac20b48cd919a 0x241636686a89207) (w 0x1b8a0b2c1650f31 0x15ec2d649078e5a 0x242e2c0845a9213 0x104a22ec45d0739))) (q (q (w 0x18ec0df490d8ac6 0x236e46d872a921f 0x6840db49118b56 0x87c0ba81b89227) (w 0x245641e8428843f 0x23fa48bc5e70ca9 0x40400748ff846e 0x246e3e589198206)) (q (w 0x24761b383610fc1 0x1c8a48fc8d3062d 0x164c12688999132 0x1c8a490c0c5057e) (w 0x3a447349238e2e 0x2496271859691cf 0x138c40185bd100d 0x249e2c985970aea)))))) (q (q (q (q (q (w 0x1c72494c19f0f7d 0x164c135892b9092 0x9aa496c57505e6 0x19a418b492f85e6) (w 0x37c06b800e9263 0x1f3c2e087fa81af 0xbcc48f826a81bf 0x222e445871e9267)) (q (w 0x16f43fd4935862e 0x24e61d68504926f 0x1ca22c3c5870ae1 0x158c126493b8bde) (w 0xe5444886f8927b 0x1ad431e493f8a36 0x196c2f485ed0e62 0xbcc239826b0cae))) (q (q (w 0x250638b86b08c7b 0x251621389438e62 0x18f42ae85631192 0x1c5c343463d88e6) (w 0xe244a4c6c7128f 0x16424a6c4851297 0x195a49dc65d1276 0x253e39886578e2e)) (q (w 0x17624a8c5ad04d6 0x79428249538e2a 0x6e24aac4ad0962 0x14144abc1df03ca) (w 0x4ce099814892b3 0x12c42d0841d04bd 0x71a0a4c17d095e 0x256e16782df85be)))) (q (q (q (w 0xe5400389530d21 0x2576270859092a7 0x257e2f8871d0b1d 0x15c413d829b0b11) (w 0x21542404589847e 0x179c38f859290ab 0x258e429859292c3 0x235412d4965890e)) (q (w 0x25a638a869092cf 0x96a4b5c5590945 0x11cc213496d846e 0x1a8c390868492df) (w 0x71a4b9c38312e3 0xbcc18d49758472 0x25e627d84ae92ef 0x9044bdc5830ae1))) (q (q (w 0x5e400781c712fb 0x13ec25684af0682 0x2606150825892ff 0x9aa4c1c56104d5) (w 0xb8c0e34985845e 0x118c22e42d185a2 0x11760be84ae85c7 0x1a0a231c8950b59)) (q (w 0x17942f149879092 0x77c2a989388bc7 0x5f425781b90962 0x2dc0a689028bcb) (w 0xa5c2e780b5064a 0x15c42c2829b053e 0x3c21784350482 0x71c25881a902fe))))) (q (q (q (q (w 0x11f44ac84ff075a 0xa5c12b40b580a6 0x88c0e382390ae2 0x158c13544ff8372) (w 0x157c2504989881e 0x179c35186d9081e 0x263606d800e9317 0x22dc240498f81ca)) (q (w 0x211438e49918e6a 0x265636686b49327 0x36c47149978cb6 0x20c44ccc00f11c7) (w 0x267611e81c69337 0x20ca4cfc0e511fd 0x1cc424185930622 0x17c42f486c30e3a))) (q (q (w 0xfe421386ad0d62 0x15d42c743118aea 0x268e17989849343 0x10422c0c5810ae1) (w 0x15d42c949a581a2 0x26a60b5824e934f 0x163c4d5c853090d 0x26be45c8316935b)) (q (w 0x1f32458c8b10905 0x1f1a4d8c7d5065a 0x109a4d9c7c309c6 0x24d42c949b587f2) (w 0x26de45d8316926b 0x194c4c249b9849a 0x121a4ddc71d0be2 0xacc3ea49bd87ca)))) (q (q (q (w 0x138427184ad0f62 0x120a4dfc58f0b26 0x224c24149c192c6 0x27162c281c69387) (w 0x9ba4e3c88b0b21 0x8bc21689c9932e 0x273623989cb81ee 0xc724e7c4eb0b21)) (q (w 0x14e42c849d18416 0x1ee44e587a693a7 0x183e2f7860e93ab 0x1eea4ebc3eb0909) (w 0xfe419687bf06c6 0x103a4ecc411082e 0x31c3ba49db865a 0x1b141ea848693bb))) (q (q (w 0x278645e872293bf 0x1384193858f082e 0x10424f1c4af0962 0x1aa44f2c5930ab6) (w 0x193c2f485ed0e46 0x27643e149e78c9a 0x27a631b81be93b3 0x1c2ec89eb8bb6)) (q (w 0x9bc17c80f313db 0xaac01089d91376 0xff4126824f057a 0x1a9420b84110ac6) (w 0x17c42f486530c9a 0x26ee066871d0e46 0x27be2ed85d9000d 0x3bc079816f13d9))))))) (q (q (q (q (q (q (w 0x1a9420849f185f2 0x1c8c2b189f38bd2 0x27d64f38593049a 0x27de20b89710709) (w 0xfe4208888912dd 0x93c2b1841093f3 0x164a4fdc64b0d46 0x138c3f449fd8542)) (q (w 0x11cc3cb49ff8fca 0x194c35289889403 0x1c7439185f10bd2 0xcc1d483449313) (w 0x161a501c4af0aae 0x71c1ce8587880e 0x1ec2502c4f909ee 0x27d2503c7a9065a))) (q (q (w 0x1bf2504c0cd0566 0x13842ab4a0b8786 0x121c2c783d5141b 0x17a43628723141f) (w 0x284635186a50bce 0x283e361871d141d 0x1c37c871b0ba9 0x16ac07984750a36)) (q (w 0x1eea509c2711192 0x163a50ac7c3065a 0xe5438f8a17874a 0x176c33586910bce) (w 0x14642ec846f0636 0x1c2d585ad03e2 0x17c4065872b1426 0x15d45088a0f0822)))) (q (q (q (w 0x3bc079853302ba 0x284e135856304e2 0x10442c980b71301 0x12d4351871f140e) (w 0xc6c33581a90bce 0x158c509820b0aa6 0x5740c5826b045a 0x169c2c5830d0b9e)) (q (w 0x15d4504832708fa 0x283c105831a9427 0x67c50a4a198cd2 0x28760cf87a49437) (w 0x284c50d84b102fa 0x12dc50c85f10ca6 0x162c18685cf02ba 0x2824193847d0b4e))) (q (q (w 0x267413d4a138aea 0x5f43d24a1f8346 0x13e42588435143e 0x288619384cb095a) (w 0x281c50a8435105d 0x284c17582f31442 0x15d426584cd1412 0x162c18685cf06c6)) (q (w 0x2812509c47d0b4e 0x13e40d18a1f04ea 0x287e06687a484eb 0x28440e384170472) (w 0x28162a984f9140a 0x12b425781a91405 0x10340cd8a051407 0xd8c2ba84cb099a))))) (q (q (q (q (w 0x13845014a0586ce 0x281417989890b1e 0x15d426584cd0316 0x173c0ae840d06c6) (w 0x11f42d3858b061a 0xd141cc85889407 0x12b42578033001e 0x10d42178a0304ea)) (q (w 0xd9c1b184cb00a6 0x162c18685cf081a 0x9d6509847d0b4e 0x19722c4c23704ad) (w 0x19ac18d465d8bde 0x1a8c50885e70416 0x194c1358563081e 0x1e941798a190be2))) (q (q (w 0x574266818b033e 0x169c2c5830d0b9e 0x15d45048a1308fa 0x6a40d584fe9407) (w 0x13fe11d800e8357 0xa84502c2591062 0x1b142f3871f0b26 0x2dc06384870eee)) (q (w 0x28442ab841707aa 0x6a450841ab8356 0x8b42b18257081e 0x164c32982a104d6) (w 0xbcc50c89890be2 0x15d40c5819b0356 0x280c217819f02ba 0x173c26584cd00a6)))) (q (q (q (w 0x11f42d3858b061a 0x66c0e341ab9426 0x286616e82cd1407 0x1ddc253816b04be) (w 0xa6c1844a218f86 0x68c11b882f0ae2 0x287426584351442 0x31c32986db125e)) (q (w 0xfdc2af8563016e 0x103c20b85f10bd2 0x163c5088a0f0e46 0x28240d584e10aa6) (w 0x5742e78a1304ea 0x13340c5847d061a 0x15d42d3858b0eb2 0x138c2e587b28357))) (q (q (w 0x236213ac7b10f4e 0x1e3c3c688d9819a 0x163c39185e90c9a 0x12b425884e102d6) (w 0x44c137464d8aea 0x1942507c3850ac6 0x1aac46c85ef8bde 0x3344f1841702d6)) (q (w 0x193419385750f1a 0x1d04112809c8ca3 0x56c02b83a9075e 0x240c4fb8345029a) (w 0x1f1c4f183e50066 0x1e943dd85cb019a 0x193419386510f72 0x193620685750696)))))) (q (q (q (q (q (w 0x26cc2f487230b1d 0x1ee44ec85cb0d4a 0x841f289f68ca3 0x5c0b788150fca) (w 0x18dc2ed85d9000e 0xbe407980ef037e 0x193c135826f11b2 0x1aa42f885ed0ca6)) (q (w 0xaac15e822f0d42 0x2766066857513ea 0x284e19a832f0fc9 0x1fa427189bb0b1d) (w 0x26ee2ba818b0fca 0x26ec510c32d0f35 0xd2c2e589d9082e 0x23624ddc0cd0316))) (q (q (w 0x193c135826f13e2 0x1aa42f885ed0ca6 0x1f544d884170d42 0x27d415e82ab1376) (w 0x62c0668651045e 0x1a141c146518aea 0x13741f285e71377 0x172c2c787b30e3e)) (q (w 0x1ec43d38275140e 0x67c32686510f52 0xd8c2ba84cb0696 0xd1213ac1ab0eb2) (w 0x1946014864d875a 0x5f42f284af0962 0xd8c20684cb13b3 0x121a4f8c2750b16)))) (q (q (q (w 0x162c4ec4a239292 0x289e19384b0944b 0x1574514c9e70499 0x282415980cd1457) (w 0xacc1178a289413 0x28b606687cd0f76 0xc9c4fb80570169 0x2d61a584af0962)) (q (w 0x10242c282410ae1 0x5fc0bc800f038e 0x173c3ec83e5016a 0x1f724fbc05308fa) (w 0x28244fb8a2f8b7a 0x27de2c580cd145a 0x1044193855b137d 0x179c38f86a31206))) (q (q (w 0x4ca516c4870d8a 0x165c0e3800f0542 0x7940bf83b10766 0x12b4258895509c2) (w 0x283c20741338b16 0x31c3ba8133064e 0x1c7c3438a2d016e 0x179c2f486530d46)) (q (w 0x1b0c36286c70be2 0x16f43d983e5090e 0x1e9c3db87a502ba 0x62c02989f70f52) (w 0x53419241338696 0x1b142b884870536 0x3c0e385e70482 0x6a40bc82a113f6))))) (q (q (q (q (w 0x2d4514816b02fe 0x33411783e5085e 0x1fb43db87cb1046 0x66c09985c10b96) (w 0x14c4f88a25033e 0xd8c20687590996 0x25cc20b40b58b16 0x206426e83e5065a)) (q (w 0xe0a099c7ed1046 0x1a243e684dd07ca 0x1f6420b86a70bd6 0x4cc2e087d51362) (w 0x6a42e58a2e8353 0x33450482750353 0xd8c3ac834b048a 0xbc44f543b1816a))) (q (q (w 0x286c003826b0bb2 0x484509818b00b6 0x163c2c981d7054e 0x10442ad856307fa) (w 0x194c351871f0c12 0x1b1c2f885e70bd2 0x240c24386c30d8a 0x260a4b9c15d07ca)) (q (w 0x5c40df84a505e2 0x163c2c981d7054e 0x1afc31b847b0aee 0x174c2eb85db0c46) (w 0x1c2e885d50bb2 0xe040cf87c701de 0x48408d805d00b6 0x1b1439186dd0906)))) (q (q (q (w 0x17a42f586530c0e 0x1a9c1eb85f10bce 0x240c35086a30d4a 0x25cc40a832d082e) (w 0x16e22ebc15d0316 0x15742b9826b05d6 0x17a432987230b1e 0x176635086a50be2)) (q (w 0x163c2edc9e10821 0x10442ad858e8c6f 0x1eea4b9c6a10e3a 0x11ac2ec89eb833e) (w 0x1a8c2f386c50906 0x254a2ecc15d0316 0x46c243803707b6 0x179c30386c50242))) (q (q (w 0xfec1fe858f0e3e 0x104450983330ab6 0x138c0ae85d9082e 0x4cc2eb87e90fca) (w 0xd8c21084cd0696 0x175e0cf87ca8267 0x13842ecc5590941 0xe0411485571422)) (q (w 0x1d5430386dd0242 0xf541f385e70bd6 0x105c48186a30d4e 0x16f43f68819065a) (w 0xd2c0d4815d0266 0x1e42099c363099a 0x1a441ca41a98b96 0x1a4616a899a8703)))))))) (q (q (q (q (q (q (q (w 0x1e4a4f8c2c9038d 0x54c3c149f79442 0x1e7c1f284e31206 0x17a4391858f13fe) (w 0x1a444fb84170d4a 0x6ac13a81a90b9e 0x11f409985a70aea 0x162c1b1875900a6)) (q (w 0x1a12099c3b1016a 0xcb41c1858f10a2 0x1dec26e83e509c6 0x173c34887830f0e) (w 0x162c029847d0696 0x71a4fbc5750b4e 0x2814507c2dd059a 0x1de4508c19b140b))) (q (q (w 0x6ac13a89f70b96 0x2dc05a836300a6 0x6ae3ac8133018e 0x97c12c817b09fd) (w 0x27de507877884eb 0x165a510c88b0b2d 0x1e1c17584e31312 0x1ddc2de85b9065a)) (q (w 0x283c3c587830ef6 0xa5c4b349898542 0x9d44c489678ad2 0x62c0cf819b0862) (w 0x26261b184cd00a6 0x164a512c3e70ea9 0x1a8c38f840f0ab6 0x1c1c3824a2d8bce)))) (q (q (q (w 0x1534517c6c90e0b 0x5743c84a31890e 0x121c4a483829467 0xcb451bc4dd146b) (w 0x2dc4c44a3987ca 0xf9451b4989818e 0x16f43d387b302ba 0x1edc3d88a070b82)) (q (w 0x4cc0d589890f52 0x1d641a580b50762 0x13741c140b586c6 0x16f44104133865a) (w 0x170c41141ab8b76 0x1a0a1d8c1ab104a 0x8840e348ad915a 0x28de2dd87a29313))) (q (q (w 0xa44ac4a3b8f42 0x71c204897c947b 0x25f60bf8179001e 0x181a51fc3e51205) (w 0x1a12520c64b0e42 0x24341274a43907e 0x179c522c64b0d46 0x2926063877a948f)) (q (w 0x962525c0c70f0d 0x291c3424a4d805e 0x962523c133019a 0x25ec0e34a4f83c2) (w 0x29124bdc1750476 0x245e0668985122e 0x2054196897b0f66 0x1f643e3897d05e6))))) (q (q (q (q (w 0x67c0b5818b0fd2 0x24bc50f4a458336 0x12942af85610826 0x179c32986a30db2) (w 0x4cc34186850be2 0xbcc48b46d989ba 0x1b6636c87c30f62 0x8bc46c88a1125d)) (q (w 0x1b645038a1b122f 0x291c3ea46d98316 0xf9436c87a71362 0x1eec48b87a88db3) (w 0x1b660c586d90f9a 0x3c522897d12f6 0xd8c26580530696 0x25ee0cd819f02d6))) (q (q (w 0x1f643e389170f65 0x25ec0bd817f0db2 0x171c2e1842f033e 0xd8c0c5834b02d6) (w 0x1b663ac80b51476 0x6e248bc0cd049d 0x48418d80570416 0x194c2f886050cd2)) (q (w 0x334179822f125e 0x170c3e3497b82ba 0x1b640c5879112f6 0x1d6405a8a3b033e) (w 0x25f62e187b292f7 0xa8412b497b92f6 0x19b44978317045a 0x18242f885e90ca6)))) (q (q (q (w 0x1e1a503c2f30c0a 0x2dc063827505c2 0x160c11c85709437 0x6e43a88221038e) (w 0x286c090805700be 0x1f1c217815d140e 0x25ec2e187e90fb2 0xd8c26580530316)) (q (w 0x1b643ac80b51476 0x1d462e3819b033e 0x95c4bdc59b0ae1 0x1eec51c87c2940f) (w 0x237646e892e9437 0x12c450d8a1f85e6 0xd2c16f82750062 0x1d0a522c0530316))) (q (q (w 0x1f3402f81c70442 0x15c0dc820b148a 0xe1451387d48e87 0x289e3e683e50266) (w 0x82c523c0250371 0x289c16f8a4504ea 0x48430585eb0d12 0x17ae029834b0e86)) (q (w 0xb7c2f580b704e9 0x6040e342df80a6 0xb7c0ae81530ef2 0x8b411d8239001e) (w 0x1a220c0c053140e 0x17ae30582df8e0e 0x18242f486c71379 0x1eec4d187a88d13)))))) (q (q (q (q (q (w 0x18142f886530d12 0x1d0e06689dc8d13 0x1a263a186890241 0x22b2059c0b30485) (w 0xf94099822f05e6 0x1d143a6873f0e82 0xb4404281e88e7f 0x8840dc80570d12)) (q (w 0xbcc10588dc85a3 0x1b450d86898372 0x15c41168241001e 0xd2c16881c70b06) (w 0x82c50f878e85a3 0xecc1d5806d012e 0x70c1208503001e 0x8b4299819f0316))) (q (q (w 0x140422d839c812f 0x15c404b81c70166 0x62c168859f0b32 0x66c044819f0996) (w 0xa740e3408980a6 0x166427e845b0ae2 0x25fc257839d0b3e 0x25c044873e812f)) (q (w 0x14c51987910316 0x132c0cf819b0302 0x1a1c09940898696 0x19b43d487b10bd2) (w 0xbcc50f831b045e 0x4cc2f5812085a3 0x1e943e1805f019a 0xfac04b82d10f76)))) (q (q (q (w 0x28cc3c880890426 0xd2c218842f0302 0xd8c26580530316 0x171c0cd819f06ce) (w 0x25e4b884128113 0x24bc0c0c55d1191 0x1b0c2f886530e56 0x222168c15d090a)) (q (w 0x2d451d87510db2 0x19b418d40898eb2 0x140641684868757 0x13f425745998242) (w 0x1b6619384128b3f 0x3344c2884b0241 0x5740a987788e7f 0x1ea62ae85ac8ea3))) (q (q (w 0x1a3d8c8a50c0d 0x1f222e8c5d30ba2 0x2243d0484b833e 0x1a8c2084089816a) (w 0x1a443c440b58bce 0x1a460ae81530fb6 0x31c12c8a190f11 0x8b4348811b016e)) (q (w 0x17b4302865b04de 0x10ac35686b50be2 0x62c1a587c901ee 0x2632348c3f900a6) (w 0x283c2c48259005e 0x2c42b848ad846e 0x1d640cf86909193 0x1922348c089100a))))) (q (q (q (q (w 0x219421548dd908a 0x21961fc80f710c2 0x212a4bfc15d1096 0x62c44784731396) (w 0x1a443da80cd12fe 0x22440287590696 0x212e0a984828d23 0x8bc4bfc9c90855)) (q (w 0x11cc188498d81ee 0x2776076842c8623 0x27e43dc85c10f95 0xfe40668a09131a) (w 0x164c0eb88de940f 0x157411882f10b1e 0x9c4238846d073e 0x103c241848704de))) (q (q (w 0x1a84361871d0cb6 0x1ab435a85f10bda 0x5741fc80f70856 0x138422e89b29433) (w 0x31c508877688bb 0x17a43528411016e 0x1dda352c3f90e46 0x165c15082b91336)) (q (w 0x14c3d2845d0d4a 0xd2c0c58a190996 0xbac417445d8b7a 0x46c18b86a581da) (w 0x1a8c2f386070cd6 0x67c22e4a118822 0x31c15c8a1088bb 0x1f2c0d188ad0f16)))) (q (q (q (w 0x57450c845d0f6e 0xfe4029818b0696 0x10443d8811a88bb 0x28663d884109423) (w 0x1e8c50dc5c10f21 0x1bda22ec45d144f 0x14dc28d82c3118a 0x75c14281f70776)) (q (w 0x164c2c788330b52 0x1b0c38e87310902 0x1ab435885f10bd2 0x27e4188896f018e) (w 0xd2c22e857508e6 0x281a22ec3f9096e 0x62c1a5845d033e 0x1d6404486910f2e))) (q (q (w 0x17a60d188ac88bb 0x156c2568327081d 0x165c2c987ff09c2 0x1a4638f86a3124e) (w 0x2dc0638a050ef1 0x1ab42f886a10822 0xd2c3dc80f70856 0x10aa37bc3f900a6)) (q (w 0x104435085f10d5a 0x27540cd86f6915b 0x1bde1a584730316 0x1d62462c2e11335) (w 0x1f442c5888f0dee 0x67c22e85c70112 0x249e2f980628def 0x121c00b85d307ca))))))) (q (q (q (q (q (q (w 0x6fc36189fb0c66 0x84c10785f10bce 0x195407982a3055e 0x213c4998a1f0ca6) (w 0xbcc117892f0e7e 0x27e4401819f0f7e 0x5742e1818b0696 0x21942eb473f819a)) (q (w 0x16ec1a5873f100e 0x182239fc0cd02ba 0x24ce33686098e2e 0x27e618d89d58236) (w 0x1eb43db863d1439 0x1e2a4fdc18b0696 0x67c46287770c7a 0x27ec029818b0696))) (q (q (w 0x11742dd86f70e7e 0x25ba503c7590112 0x175c50ec4731386 0xfe450380c710ca) (w 0x16ec37b815d0696 0x121a2ebc75908ba 0x19ac362831b0a7e 0x10442d586a30bce)) (q (w 0x1efc179892f0aba 0x1bdc0ae818b033e 0x175c40185bb100e 0x31c22e85c30112) (w 0x1a8e39586530eb2 0x1a8c2b1892f1251 0x16ec40386f70316 0x194c22e80890bae)))) (q (q (q (w 0x1a342e989268d47 0x11bc1f083eb072a 0xdc00c837d08ea 0x48420b8483090e) (w 0x181435086c30236 0x57406386a30be2 0x16ec40387590dee 0x170c04485d71006)) (q (w 0x23143bf437d88ba 0x1cfc4fd85d706fa 0x117402985bb0dee 0x25ba044c7590112) (w 0xbbc505437d87f2 0x16a42d681f70a36 0x174e02e812088bb 0x175e1b184450fdd))) (q (q (w 0x25bc21686a51079 0x1a8e23986ad0e56 0x2802352c0890f29 0x14fc24246f78876) (w 0x1cfe1f288028e57 0x1e3c31e82d10fc2 0x27343e842d18696 0x111416887b90f4e)) (q (w 0xd2c37b819f0876 0x170c2e387590316 0x9d2168ca370d4a 0x14c473819b12b6) (w 0x3a168c6a505a2 0x15bc11d841f0052 0x5d40ee825b0372 0x3a37bc8e704ea))))) (q (q (q (q (w 0x96c2b8817b080a 0x11a437b897511ce 0xdac1cb839b140a 0x9d44b3843b088a) (w 0x14c47384cb0336 0x231636184828def 0x1bde168847d0ded 0x249e215856304dd)) (q (w 0x10aa1a1c3430961 0x1ab449349298ac6 0x249e07b86538ca6 0x27ee2ba82f31269) (w 0xf943ef89270bad 0x17c42f686cb090e 0x62c1a586690ce2 0x20aa500c0890eb2))) (q (q (w 0x1b0c24384830772 0x20ae07b86530be2 0x25922f6c5ed0e4d 0x1f7c2dc83e50ae6) (w 0x20ac3f785d70862 0x6fc31d85e10d2a 0x84410782eb05da 0x1fdc500831d062e)) (q (w 0x1ef44fd87fb0b7a 0x62c1a582b9033e 0x22437b87f9099a 0x17863ac815d05a2) (w 0x18ee0cd8a0f1335 0x1bdc02985e10efa 0x54c46245e18112 0x1a8c3be85f11057)))) (q (q (q (w 0x1d64029834b0bd2 0x1bdc2f080df08e6 0x54c4d645e98112 0x18ec3f9877d09c6) (w 0x1f7c1f287f913b2 0x1d6426580530bae 0x172c3fb80df0aea 0xb443fc85e10f9e)) (q (w 0x257a2ebc0890dee 0x10b43f986ad09c6 0x1ef41c780f70bca 0x108423985e908a2) (w 0x172c2ba87f70bae 0x1fe42f087cf01be 0x132c23e834b0dee 0x22616880890eb2))) (q (q (w 0x261206fc0c90241 0x10ec35245d7923e 0x17844e687968bc3 0x17861a5818b0eb2) (w 0x17a6029844506d5 0x164a2f0c5e10f1d 0x1c7c31dc24d0aba 0x17a2325c5e70c96)) (q (w 0xacc2eb45e98876 0xd9c39f891c8baf 0x179c3628487124e 0x164c38e871f0be2) (w 0xbac2dc85730696 0x13340c585bd0bae 0xf2c159875902ba 0x16441058a0c8baf)))))) (q (q (q (q (q (w 0x17c4334871d063a 0x263407b855b0ca6 0xd9c2eb88070b9e 0x11f41a585e9078e) (w 0x1a9416884cd0316 0x1d640ae878f0bc2 0x23bc12645d78566 0x1e822f3c11b0c1a)) (q (w 0x12ba2ebc2d10bae 0xe143ea81171352 0x163c19384e109c6 0x1f341f28487137e) (w 0x1b0c38e85e906c2 0x194c2f886490d06 0xd2c4c680f70ab6 0x2243ac84cb0316))) (q (q (w 0xb443ed822f0d4a 0x1a8c21d87d08d47 0x175c3ee85bd0fb2 0x175e3c785e10d4a) (w 0x3dc1f288af0ca5 0xd9c1b088070fda 0x1d640c5834b0bd2 0x45c12746a38d4a)) (q (w 0x12bc193816b070a 0x1384271881912aa 0x1924341871d0b1e 0xf942ad86530be2) (w 0x201c3f6898d01ee 0x17a41cb836706c2 0x172c44788230d46 0x8bc2eb830d0b82)))) (q (q (q (w 0x62c1a585e10f1e 0x1a9416887590996 0x10b44498484822f 0x175e2f5811e85a3) (w 0x1786202823f0ae1 0x1b3415b873508b9 0x15d424186cb1382 0x45c3c645e988e6)) (q (w 0x18ea044c089033e 0x121a08bc7270c9e 0xf9416845f19172 0x1ae03580948c77) (w 0x1e3a329c4410111 0x18f61a5818b0c7a 0x1e5a351c0730135 0x18f6329819f0c7a))) (q (q (w 0x1cb4352c6c30901 0xf941be86f78d5a 0x1f343ec87cf08e6 0x111c2e185c70fa2) (w 0x194c044834b0c7a 0x1e84044844f146e 0xfe445589a48c7b 0x1f742e588228e3f)) (q (w 0xafc0688a288e7f 0x22e64db824a915f 0x1e5a477c4e30b1d 0x224239891d8882) (w 0x257e505851a924f 0x14dc15583bb03ee 0x12042d4883303ae 0x1b0c398858f0b26))))) (q (q (q (q (w 0x1ac439687170e3a 0x24742ba837d0d5a 0x2241a584b7124e 0x111c3ca46b18c7a) (w 0x1ac44c6c089124f 0xa7c14e85708d63 0x13ac15e8590853f 0x1ac635887a29337)) (q (w 0x11ec1ca88910d7d 0x121c1f288f488f7 0x24e10080928d7f 0xd14100c08300d5) (w 0xf1c1e787ff12aa 0xf941b58133072e 0x1dfc3a488f506de 0x1afc0a6815702be))) (q (q (w 0x1a4439086850d8a 0xd2c40187d10566 0x1a46206858b00a6 0x51c0ee829505cd) (w 0x23220a5c0990296 0x71c4e2812b0482 0x21435181f9011e 0x35c100800f0296)) (q (w 0x35e2e082450b16 0x52e0ab814d0ee6 0x1cf2100c06f001d 0xf1c1e784650296) (w 0xdbc1b583970736 0x10342c5847d00a6 0x1b3408b414b82be 0x113c04441178d52)))) (q (q (q (w 0x1ac40a58793052b 0x52e31e84cb0112 0x45e4d280d1022d 0x1e4c3b983e50e3d) (w 0x45a173c1630f3e 0x35a351c2b307f2 0x1dcc1e783c700a6 0xe6c23282e70d46)) (q (w 0x14c14a836b072e 0x1a44206858b08fa 0x22435885bd0b82 0x35e0a5863d0996) (w 0x1b2c36686710639 0xfac39e4295890e 0x1cf2173c6cb090e 0x16e417583190426))) (q (q (w 0x164c2b988b108d6 0xb9c36686710e4e 0xacc0a580d70f3e 0x1a441fc84cd0696) (w 0x18f435885bd0b82 0x10aa06bc4cb0112 0x9ce139814b932e 0x1ac42e080d70f21)) (q (w 0x1cb435689b481af 0x110406b898c85cf 0x1c9c47740d78112 0x35e06b878c8633) (w 0x25543f689ff1341 0x103c240832707ca 0x162c38e86a10d86 0xb9e1fc82e70a66))))))))) (q (q (q (q (q (q (q (q (w 0xb9c232c4730f45 0x113c1b583970696 0xa8413a42e780a6 0x1ab4396871d0b26) (w 0xb9c39f857512de 0x14c438834b07f2 0xb4e16989f085cf 0x35c26582e70f2d)) (q (w 0xb9e31e86530112 0x802348c1e105d1 0x1a8e12d81b90476 0x111c3ca8a1b05cd) (w 0x24943f942e78112 0x1b2c36689d90e4e 0xa8426583e5090e 0x66c507877d02ae))) (q (q (w 0x113c31e858b0fbe 0xb9c044844701ae 0x1fdc2f489368997 0x283c3be81570996) (w 0xed431e84b70336 0x1fbc173805306d6 0x35c22784470ca6 0xc443d144cb8112)) (q (w 0x1a8a2f4c5bd0f2e 0xa440e381e103ba 0x259c2f485cf0b72 0xc3413a84cb0336) (w 0x113c1b583cb05ce 0xd2c32980d710e2 0x22423e84cd00a6 0x151a044c63d0b16)))) (q (q (q (w 0x93206bc5a911b6 0x234c13842e79142 0xeb425744cb8636 0x18f64f0840e8bd3) (w 0x1a8e19686538b2e 0x1e62358c9d50639 0x1b2e3d186bf8b7e 0x1cb436b473f8112)) (q (w 0x21bc4f085929123 0xd9c1b0845091a7 0x24464888546924b 0x24de215855f097d) (w 0x21ba4c6c0c70eed 0x142c2d449a1818e 0x26b646d854a9353 0xc224dbc7170e61))) (q (q (w 0x134a0e1c1c10386 0x2408649bf8922 0x14a40e3400b8016 0x27364b8838a938b) (w 0x1644491c9230db5 0x29342c449d98952 0x228c20949f1846e 0x41c00748a3865a)) (q (w 0x20d444484109403 0x281e36686ea940b 0xb2e16582d9038d 0x1b8a16cca190231) (w 0x13042c886e391a2 0x164a468c48d09c6 0x282e2ba85db8bb6 0x2836262889f0855))))) (q (q (q (q (w 0x282a345ca070d15 0x14c13e4a07818e 0xf34297405380a2 0x28a652183869433) (w 0x28ee28a851711bd 0xe1a522c55f0985 0x12442684847908e 0x294638b8702949b)) (q (w 0x23462ba850b11a1 0x22b61fc83511159 0x130a529c8410a8d 0x1ad42b086cd0dd6) (w 0x29562ac84be8d6b 0x9ce21586b504e5 0x105620a89e10b29 0x128235ac7170db5))) (q (q (w 0x26dc37346db91ee 0x1ba638386e891ef 0x103a4dbc4e30b21 0xbac4194a579112) (w 0xcb427189d894b3 0x1b7638386dc93b3 0x96c12c82910d21 0x1c1e070825e8d23)) (q (w 0x134a343ca510d0d 0x10aa528c18b0696 0xc9c2524a45948a 0x94013825e94b7) (w 0x1fdc28587f494bb 0x1fd41fc880094bf 0x200c1a887e894c3 0x129444886ac94c7)))) (q (q (q (w 0x12341a8832d0856 0x22460fd88ea8d5b 0x95a475c04709a5 0x15b412d4a658ada) (w 0x178e2f1800694cf 0x1302534c1a504f9 0xd442624a6b8dca 0x29be148830894db)) (q (w 0xba2480c3051201 0x61c12d4a71838a 0x29d6101827894e7 0x8dc41781ff04f9) (w 0x29e624684c094ef 0x29be4178a7714dd 0x9fa527ca4f04b5 0x19ca53dc18b05d6))) (q (q (w 0xfa42a646738cea 0x29fe480882e94fb 0x2a061a8848d0985 0x29be11b8a6f04b1) (w 0x283628583511419 0x15c2541c3f9140d 0x240754a85815a 0x13c13c400d801a)) (q (w 0x2a1e47b85ae809f 0x2812373c7170dcd 0x17b42cb4a0587f2 0x15d44ec45ed8d52) (w 0x1f2415c87768d53 0x207415c878493b3 0x1fac15c877a9513 0xe544b486789517)))))) (q (q (q (q (q (w 0x205a4b4c3390cf3 0x2ca546c7eb065a 0x1a448940b3853a 0x2a0626c8a80853b) (w 0x1aa2468c4d711a1 0x11e41e046a989ba 0x283626d8a0c8783 0x1a2efc5df000d)) (q (w 0x177400345d58baa 0x177631981be800f 0x6fa319c635037d 0x191411a41bf8c72) (w 0x8d632382348c6b 0xe52147c65f051d 0x1a3c1ca46398d1a 0x191e34983948c8b))) (q (q (w 0xe5232fc6950729 0x1a641e243958d2e 0x1a3635c8458878b 0x1162347c6bd08b1) (w 0x1b4424744598d76 0x1a5636a848e8d27 0x1592247c6d3091d 0x1c3c2b246978e1a)) (q (w 0x1ae638985648d33 0xf122b2c7110ac9 0x1c8414743c58e5a 0x1a36390868c851f) (w 0x1a6234bc7210d2d 0x1b3430646998e2e 0x1a3e366868e8c1b 0x177230ec6750c39)))) (q (q (q (w 0x1c6431c45dd8e32 0x175638d85d48c73 0x1912319c71b0c65 0x1c542ff46458e36) (w 0x189638a86248bff 0x19f2316c7150c59 0x1c5437746758e2a 0x18d638a86348cfb)) (q (w 0x1a349c7150d25 0x1bec0df40078df6 0x191e37d8646837f 0x18522fbc6c10bed) (w 0x1b0431046158d82 0x19fe360867e8c43 0x197a2efc6c10bbd 0x199c314465f8d82))) (q (q (w 0x185e33386168c53 0x17ea318c6670c61 0x199c32145fb8cce 0x199e26c86ac8c87) (w 0x9b2356c19f09a5 0x1af639b86bb8cba 0x8aa360c69104f1 0xba412c46cd83f6)) (q (w 0x16162b48585149e 0x1b460be823b04b5 0x29f2369c90104f5 0x27ba36ac21309c6) (w 0x10a4216840106a6 0x206419687ec8ddf 0x8dc0bd825a8df7 0x1c3e0ce800e8e1b))))) (q (q (q (q (w 0x128a388c8691069 0x5744de47138dba 0x1c5e01782568e2b 0x163a19bc677066d) (w 0x20fc42884a30ab2 0xff41fd89528e33 0x1c8606384168e37 0x240a396c3e50715)) (q (w 0x1ec420b4a7d818e 0xe2a548c121151f 0x5ac2524a239446 0x103c05b855f04be) (w 0x229441f8a93882e 0x2294486824c952b 0x28ac4fa490d91da 0x28ae07789ee93eb))) (q (q (w 0xe52484c46f1211 0x4ba54bc3db07c2 0xc407540a5814a 0x2a6611889ec825f) (w 0x2a6e07f80070c01 0x13d632f86f309e9 0x242454ec8950905 0x8cc1364a9f88de)) (q (w 0x120a551c0ef1543 0xc043d14aa588de 0x20f420843018f1e 0x1b1436188a510e6) (w 0x158c1364aa78906 0x198e0df86629553 0xebc04342c7858e 0x2ab6343838a9557)))) (q (q (q (w 0x12fa05cc0b90bbd 0x272557c48d0a16 0xf84243409d8106 0x28ae0798a2a9563) (w 0x1812559c1670e79 0x21cc4334ab590e6 0x219e36786c30cba 0x1fcc55bc575136d)) (q (w 0x19841614ab98ff2 0x138c38c42c38bba 0xbec0df86648cc3 0x15e42c941bf850a) (w 0x19960848a0085f7 0x2aee0f781f10b55 0x13ce31c86f109e5 0x1a6e1f786390d35))) (q (q (w 0xa26144863513d1 0x165a31ac20312b5 0xa9c17d4abd839a 0x2b0601f84c2957f) (w 0x2b0e0f881ed14f1 0x2b1616b82d50f11 0x2b02563c2d711d1 0x12342504ac1807a)) (q (w 0x2b2e1e186f49593 0x2b02566c5610941 0xeec2d44acf891a 0xc5a568c475090a) (w 0x17642c84ad385de 0x2b5e019800e95ab 0x29e05e80a70821 0x3a55ec1cf1579))))))) (q (q (q (q (q (q (w 0x1a7c1f74ad981d2 0x1a7e2be85aa87df 0x2b6e32f86f309e1 0x2b4a56ec2b713d9) (w 0x68c2684ad3854e 0x25241c54adf8a4a 0x252c2434949890a 0x2b861fd840e9297)) (q (w 0x2b8e304866d062d 0x9b2499c9330241 0x60642488730302 0x23a2572c331070d) (w 0x1282573c2d501ce 0x13b41cf858f1246 0x2bae17c890e95d3 0x130a576c5090b51))) (q (q (w 0x126c2c74aef8dca 0x2a74419449b881e 0x2bc629284d4953b 0x1bb2579c5751381) (w 0x2bde1358af58cba 0xc5a49ac2b91269 0x11bc32f49c7938e 0x11bc1c04af988ea)) (q (w 0x1cdc2d74afb88ea 0xf8e1f1848695fb 0x2bfe090882d0909 0x2c0621c856b09a5) (w 0x2c0e54a82a11459 0x97a582c4e31315 0x21241364b0785aa 0x15dc2c74b098cd2)))) (q (q (q (w 0x13ac510831c9617 0x602586c2b71443 0x18241d5418185e6 0x2c3e45384168757) (w 0x6061798181119d 0x1042467c2a10b2d 0x2c4e2418b11914e 0x16a238bc71704b1)) (q (w 0x96258ac483112a 0x14ba58bc0e7141e 0x16c08f43c98792 0x2b0e561831a9633) (w 0x2c6e19584ed0941 0xd7a58ec62502e1 0xd7e1c5838300b6 0x103a1adc04106b5))) (q (q (w 0x156c58fc6df120a 0xe7c2768ae90942 0x13b419988389643 0x9aa591c851114a) (w 0x9ba592c2f1031e 0x27a42ef8a2b0322 0xedc25f4b27921e 0x1be428e43bb8776)) (q (w 0x2ca60b5825a8df3 0x5c2595c19704f1 0x32c20b4b2d83aa 0x1cfc2684b2f866a) (w 0x1642598c5a7099e 0x10dc1b54b338566 0x4d21e5c0510796 0x54c42b4135815e))))) (q (q (q (q (w 0x1c30080fc886f 0x26c011808681fb 0x55c24140238132 0x2cd6076827e8c03) (w 0x21da59bc0e104b1 0x1cba59cc50b0aea 0x15d406b4b3b8d2e 0x21444db40d78a16)) (q (w 0x7141854b3d8e5e 0x15d44884307860e 0x1cd42d7430b89c6 0xfa455686d49223) (w 0x15642af841487d3 0x12842ad88f8882b 0x12d220ac4150b2a 0x11447546d589c2))) (q (q (w 0x1b0c422842891d7 0x2ab62ad842891f3 0x20d247cc8f90905 0xfac2a64b3f908a) (w 0x17ee2fd80809683 0x2d0e10983eb1461 0x2d16286834f097d 0x121a5a3c6250bf1)) (q (w 0x240a5a4c54b145e 0x248c2cb4b4b865a 0x2d3e2ad88f8969b 0xce25a8ca670961) (w 0x165a19cc5d10cee 0x295c41346779356 0x60c25749ab865a 0x55c38f4b5389f2)))) (q (q (q (w 0x133c04484d096ab 0x142c4ca89108113 0xdec2614911904e 0x1b0c2c984810ab2) (w 0x21144288a2d0dd2 0xfe441386af0d66 0x1244256437b86a2 0x29d61028a7496af)) (q (w 0x13e11b804f105d 0x120a5acc32d0e41 0x1244044446388c6 0x2d7628885a896b7) (w 0x178a279c1d509e5 0xf125afc0f101ea 0x2114288834d0782 0x227c25f43c190e6))) (q (q (w 0x130a5b0c42d078b 0x236c2a24b63913e 0x2d9628589a911b7 0x24da5b3c32d11f5) (w 0x181249bc845120e 0x1cd44194b3f967e 0x2dae341838896d3 0x104a5b6c8f70b55)) (q (w 0x3945394b6f8db6 0x2dce196841696e3 0x2dd624684d70945 0x2dde23683ff11f1) (w 0x13a44de88530b2d 0xadc55e831c90a7 0x2de62298410957b 0x15c25bdc0f70855)))))) (q (q (q (q (q (w 0x8bc1264b7d8922 0x2a3e547811a96ff 0x121a5c0c15113f5 0x8ec56b4b8382a6) (w 0x46a56bc25f04b2 0x2b5c20f4b8582ba 0x2196063886495af 0x2e1e23982f310d1)) (q (w 0x274e18a89d30b55 0x9325c4c4730c01 0x5f412f48f191e2 0x2e3623085a49717) (w 0x1ada5c7c62502e5 0x17bc3704b918d76 0x2e5645387209727 0x1c825cbc0730255))) (q (q (w 0xc5a5ccc66b114a 0x142425f4b9b9612 0x12844208544973b 0x2e7e23988ca9083) (w 0x275a5d0c067036d 0x6842684ba382b6 0x2e9e24884b0974b 0x273a5d4c8f10825)) (q (w 0xbcc13649cf856e 0x3dc5d6c22f1757 0x2ec60f38504975f 0x97a57ec65d15f9) (w 0x25e41a285a10062 0x5f421d84b1095e 0x2ed644b85ae9767 0x4725dbc41d04b5)))) (q (q (q (w 0x5ac25a4bb98f62 0x2ef60ab83169777 0x6d25dfc1a10369 0x67c13e4bc1833e) (w 0x5f406c825a9787 0x2f1e0be896c978b 0x9ba5e4c41d0961 0x7f42974bcb90d6)) (q (w 0x5f411c8256979b 0x235e10c88d6979f 0x2f460cd821d036d 0x2f4e17b82f911bd) (w 0x64a5eac2e10ef1 0x2f5e25f84c303ea 0x1f425ecc4910d59 0xdbc21f888307f2))) (q (q (w 0x8dc073825a97b7 0x2f7e2ba8b1497bb 0x1cf25a2c4db1689 0x5743ac4be182be) (w 0x30406985e297c7 0x3dc435826c97cb 0x1aaa5f3c8451092 0xafc2c94be98cba)) (q (w 0xaf42c94beb8aea 0x2e3e5c789e897db 0x14b25f7c1d50b2d 0x92a103c20707a6) (w 0x214447682bd17de 0x2fc61db835c97df 0x10b2333c3f90ccd 0x227e1a88a81113e))))) (q (q (q (q (w 0x10b25f9c2b91381 0x38c5394bf58696 0x2a1614d8a8497ef 0x252a571cae30235) (w 0xbfc5954bf987ca 0x2ff61a884c297f7 0x6d25ffc10911c1 0x2932600c17b004a)) (q (w 0x23042144a4d8346 0x300e2b7825a9183 0x13024e4c9c90851 0x253c2d54a87950e) (w 0x2dc4f14c0585e6 0x1a5c3578b7a980f 0x15d423989a89813 0x15d423985a89817))) (q (q (w 0x303e1f38486981b 0x2f3a578c19b15e1 0x53c0904c118592 0x13441e6836a9827) (w 0x14862908b30982b 0x26da60bc23d04f1 0x30662ba870b0e3a 0xd1260dc57b0d2d)) (q (w 0x23dc4d440338066 0x2abe26b8aae983b 0x24d22c2c57f0b09 0xafc08b493582ae) (w 0x29f60a98a7c822f 0xfa2586c2111619 0x11e41e043e989ba 0x2f1611d8bc48783)))) (q (q (q (w 0xf02488c4731221 0x1a400743c187b2 0x2e606180b8983f 0xa144f48a3b0d25) (w 0x20cc2d481d703ee 0x1a5c34687350b1e 0x20d4357899510a2 0xfe411980f90146)) (q (w 0x7dc14289e88147 0x163c41985a903ae 0x1abc4ca88510e6a 0x17441a980fb0856) (w 0x2baa061c5fd0bfe 0x163c41981d7050a 0x1abc4ca88510e6a 0x163c0eb89e88bff))) (q (q (w 0xa1417c870b0e3a 0x4e4347468d84ca 0x1a5c123839501aa 0x1a342d6872f0e6a) (w 0x109c1a683510d2a 0x27bc2ef85e30bfe 0x30e06180fb01ee 0x197c22c81390259)) (q (w 0x177437884f10a22 0x16a40eb828505f2 0x1cd430a858f1066 0x26544a085ff10a2) (w 0x28c06188350d5e 0xca4197832d07f2 0x178c34a870a8147 0xd4c1a880f904ca)))))))) (q (q (q (q (q (q (q (w 0x21cc21384291066 0x28c20840c3908a 0x30c38e86a10b26 0x28e1fc832d065e) (w 0x1bf434a84e30a35 0xbe40eb85650786 0xd341a88265050a 0x20cc2d4858f0b26)) (q (w 0x21cc39384270852 0x103c3508905108a 0x103a051c3f90146 0x30e1fc832d139a) (w 0x4b642488451795 0xd4420080f10855 0x93c5c984a48273 0x116659f811a84cb))) (q (q (w 0x176a2ffc0e31231 0x262230ac55d0ac6 0x2f3c0da81b903f2 0xa1c135468d82fa) (w 0x260c260426b850a 0xf9427186768d1f 0x1bc6033800e8d27 0x12344c1c351097d)) (q (w 0x273607884289313 0x2bae033819d0369 0x138c4de87190d89 0x2e4e1a8842a967f) (w 0x157c19584e50941 0x308619c840e9797 0x8ce07c823304dd 0x21444528a17081d)))) (q (q (q (w 0x164c00f8adc942f 0x21444528411081e 0x308e0fa851e95bb 0x3562e885fd01a9) (w 0x1e5a2fec0ed113d 0x14a426a4c2588ca 0x16c62d88570984f 0x26da614c17d1011)) (q (w 0x2d345ba496b92d6 0x1cf40aa8772969b 0xfac1f387e89857 0x8bc159892c985b) (w 0x12044498834925b 0x3e407d80d49127 0x7d42a54c2f81ee 0x156c5ae4c3183da))) (q (q (w 0x152c0e784f496bb 0x225c4d444f58a8a 0x8bc58483149867 0x26b42d74b0985e6) (w 0x15ec23b85a8935b 0x30de340835c986b 0x30e623b847911bd 0x1ca461dc6730629)) (q (w 0x30fe2b5841e987b 0x310621d84470ec9 0x622253c32d094d 0xcac2504c438386) (w 0x1cc3a74c4591be 0x11043b14c478ed6 0x170c3fb4c498fde 0x111c3fb4c4b8ff2))))) (q (q (q (q (w 0x18bc0ca4c4d8eda 0x18bc0c94c4f8bbe 0x314e2e1876e98a3 0x9f2620cc411891) (w 0x3344dc4c4990be 0x12440cf84d098ab 0x14c6298855698af 0x316639b8673062d)) (q (w 0x123428584d7150d 0x18c2e885f2950f 0x317600b885c98b7 0x64e4f4862d0325) (w 0x2a9a62fc3e50a95 0x11b45894c6188e6 0x2d9e2468b6698c7 0x35222cc0f708b1))) (q (q (w 0x28401f8697048e 0x20d400f813b092e 0x103c2c9858f084e 0x229442889410822) (w 0x2f7c606872f0e62 0x125e23983f90aea 0x28401f83b712a5 0x20d4240801f0666)) (q (w 0x22dc208840f084e 0x1cc439a88a51282 0xede23983f90e5e 0x31961eb834d0705) (w 0x297612b8a5d09fd 0x3a633c4ed11bd 0x9c0d84c6980e2 0x3143be4027836e)))) (q (q (q (w 0x1352636c0cd18d7 0x28a42504c6f9406 0x93400e885c9453 0x61425a485d8496) (w 0x6841b484d2830b 0x11c4236838098e3 0x26760cb899c98e7 0x16e263ac27f0da6)) (q (w 0xca44a94c779202 0x8bc07b826c98f3 0xce01984ae98f7 0xd7263ec04706d5) (w 0x65263fc3810cea 0x11cc0514c8183ea 0x15d443140a38aea 0x3216285830a9907))) (q (q (w 0x321e25a8327082d 0x260a644c4eb11bd 0xd441c14c8b8ac2 0x323e07b812c991b) (w 0x30da648c0f70859 0xd2c4ee4c378bc6 0x158c5bd49dd8502 0x3e42144c9384de)) (q (w 0x103c00f8c2e992b 0x57407b8180985f 0x2e1c216418188e6 0xcd40b84c9788e6) (w 0x75c2514c998946 0x8ec12b4c9b83a2 0x21cc41e8826993b 0x32863348c9f908a)))))) (q (q (q (q (q (w 0x321245dc8bb0629 0xadc46f4c8589ae 0x3ec5224ca3854e 0x57418d4a4586b2) (w 0x329e31289e8994b 0x237a59ac2eb1669 0x247c63d4ca98a1e 0x15644838982923f)) (q (w 0x136c2428c330d86 0x32ae239850b07ca 0x2e1c43586bd0b5d 0x32b623980f705e6) (w 0x93413680a110b9 0x273c4db8191045e 0x19742ba82b31346 0x1cbc42887370bde))) (q (q (w 0x268a657c2f31906 0x177c3174cb18316 0x12f44a84cb397ae 0x11cc5c38c9710d6) (w 0x254607b82f3195a 0x94a44dc3e51135 0x157c4c14c9782d6 0x1cc44a086e7104e)) (q (w 0x16aa65ac473181a 0x2cf62858575167a 0xf9465bc4730901 0x151c18788629973) (w 0x214437f8733136e 0x138c37289070dd2 0x243237fc5750a16 0x139446f4cbb819a)))) (q (q (q (w 0x24cc18e4cbd89ce 0x21a443586bc9267 0xbcc07b88cb0d7b 0x32fe4f089da90d3) (w 0x25144d44cc18b1e 0x331637f8aae9987 0x1cc42af86e71305 0xd4428589a91986)) (q (w 0x30f661e89b6998f 0x233664188cd0629 0x104a026c04d06d9 0x11cc6484cc9865a) (w 0x332e077811a9923 0x2cb62528b2d0941 0x333623a85150b51 0x2436066832d1219))) (q (q (w 0x2b82667c62702e1 0x11dc2134cd1865a 0x1292669c35107fe 0xbbc34f4cd5803a) (w 0x2a6e0538a9a99af 0x27ba66cc3c3152d 0x15d44d44cdb8802 0xadc108831499bb)) (q (w 0x152c0e7854499bf 0x338e10788de99c3 0x3dc01d80391925 0x324e319862a8077) (w 0xe0a672c1950462 0x652673c3b9077a 0xbbc4874c939926 0xfe450b4ce985ea))))) (q (q (q (q (w 0x2ff60c58bfc99d7 0x13021c6c38d0969 0x142c4d48ced8ab2 0x33c623688de99df) (w 0x27ba679c46d0729 0x6445224cf581f6 0x7cc0fb84c0948b 0x33e6014834499ef)) (q (w 0x2a5267dc1d70a99 0x34c4f74cfd865a 0x340615c859299ff 0x2d7c2f183590855) (w 0x3416199840e9a07 0x2f52683c4ef0b21 0x15e42c84bd585ae 0x342e17985aa9a13))) (q (q (w 0x8d2162c6630589 0x33ac1ca42358bbe 0x198e23b84790aea 0x341a686c34d0729) (w 0x38447f4d07856e 0x34261538d089a1f 0x34463c58d0f0f95 0x29ee6778a7b1185)) (q (w 0x71a689c1a509a5 0x9ec17fc2fd05fe 0x344668887709a2b 0xefc68bc57b0729) (w 0x1d7268cc5af0b5a 0x1e0a563c75b158e 0x163a22fc80908be 0x3e45504d1b8aba)))) (q (q (q (w 0x3476118870a9543 0x13c268fc0a101f9 0x15e468e4d2183ae 0x348e178890e9a3b) (w 0x96463b8a7512b5 0x15fe11b857f149e 0x276a692c0cd0f19 0x34943ac4d27914a)) (q (w 0x5e427c84ae9a4b 0x34ae5f7885c9a53 0x1d72696c1790371 0x2f5a3d2c7a5019a) (w 0xacc2cb4ac19582 0x2d460be8b509a5f 0x1d12698c55d0495 0x72c18a4d3380e6))) (q (q (w 0x243a42ec24b10ba 0x1eba69ac2a3055e 0x164a69bc767019a 0xd4c2154d319a62) (w 0x34ee24684a49a73 0x34f63b680cd0f65 0x1d0c3ab80d10eb5 0xfc41b083928eb7)) (q (w 0xfc607d8d3886c3 0x1cf20b2c1650ee5 0x6da69cc77302c6 0x138c2544d3f8452) (w 0x350e0be8ba69a83 0xb744fb89011655 0x16408f4d45846e 0x87411181c680b3))))))) (q (q (q (q (q (q (w 0x35261228d249a8f 0x283a6a5c17d0b11 0x5ec41881af03f6 0x2f0c13c891b00de) (w 0x35363e58237033e 0x31d268fc0d31a3d 0x6544c24c759202 0x275e0af89d69a9f)) (q (w 0x1d5a4c6c98d0eb9 0x8dc4704d51931e 0x1e4c4ed879a91c3 0xabc0b6824a9aa7) (w 0x355e02181ae9aab 0x356601f80cd1a3d 0x26126adc23f1785 0x147e28f8c2305e2))) (q (q (w 0x2dc06388ff0f15 0x357611b8bc29847 0x357e5e1856d0d59 0x2a846b0c1f30329) (w 0x2b1c3b742338466 0x4442414ac78ebe 0x67c13c4d6388e6 0x12bc150895c9acb)) (q (w 0x359e6a381b692bb 0x6e26b4c057035d 0x30460be8c1111ae 0x35ae0cc8067035d) (w 0x178a63cc32f18f1 0x25726b6c0bd0196 0x16aa4aec25f14ce 0x112c3c94d6f8a26)))) (q (q (q (w 0x306e34a8c1a8897 0x315a6b8c8a51a09 0x4aa6b9cbd91432 0x59605b80d102ca) (w 0x2f0c1c7823d1acd 0x92a6b3c19f1abe 0x14e418a41d583aa 0x16444cd8ce90b56)) (q (w 0x1e724cdc5750566 0x10ac5c9834b17b2 0x35de28985469aeb 0x16ba6bcc1d102e5) (w 0x306a640c9851902 0xcbc1968c790bc6 0x1b0611b86c09837 0x134260acc1509a5))) (q (q (w 0x134c2e48d7b9432 0x1aa42e4879e9afb 0x5ac3cd82a10f26 0x8dc5e382590892) (w 0x2dc6bfc78d12da 0x1e826c0c4730f32 0x1d626c1c78d11fe 0x1e643b9844d018e)) (q (w 0x11cc6c08d831b0b 0x138c5144d81816e 0x208c245834b00ae 0x17242688c6f036e) (w 0x20643f68667103e 0x3b418281fb0df6 0x65c53b8a7504f2 0x11240b58a0f059a))))) (q (q (q (q (w 0x2f1c4b68259149e 0x14c2694a29846e 0x3626514878c9b0f 0x362e47f85bf1049) (w 0x362c3db85bb0f69 0x309440847b59b12 0x283c0cb8279060a 0x14b26c4c23704b2)) (q (w 0x15c42dc840b0736 0x14b6517854a8817 0x10843da8d890f19 0x15c4058800e8f6b) (w 0x31c3b84d898926 0x29bc48d8d8b8f16 0x102a6c6c0b704c2 0x29d40cf84931192))) (q (q (w 0x240463b86c10b7a 0x36342c2857f14fe 0x2f1c4b68a4f02f6 0x2dc210840d046e) (w 0x1ed43c6846b061a 0x360a205c0b71b02 0x65c13c82eb1066 0x2dc11b8259141e)) (q (w 0x205c54684a48aff 0x1d6406387728d83 0x15fc4b6817b1232 0x3b441a89950e6a) (w 0xc3405b85a714de 0x1dcc5c487988aff 0x1e0406387669193 0x15fe205857e9b03)))) (q (q (q (w 0x217c13f82051431 0x67c6af8d8f9786 0x22dc6b188349abf 0x15fc3c64d63932a) (w 0x20440ae88f88aff 0x209448d8a290ee2 0x29dc13c80ed060a 0x9640bd8a0f032e)) (q (w 0x9841fc88ff12da 0x67c6c4491b846e 0x29fc480804f04f2 0x293c0bd8d8d0b0a) (w 0x8dc5e3891b12da 0x15fc3c6830d016e 0xb543c8440b8816 0x36142bfc23704b2))) (q (q (w 0x16b2514c0b708e6 0x20d417589950e6a 0x65c2ba80ed04f2 0xb5450787db14de) (w 0x8dc12c85a711fe 0x293c68a8a6e9b0b 0x5ec48c4d91846e 0xa844d34d9392da)) (q (w 0x31c56287789b2b 0x21446c98d95158e 0x364407688350d5e 0x8dc51482591b0a) (w 0x28a62d380b704c2 0x7dc0ebc1d70585 0x115c2c9858f050a 0x1e32563c5751066)))))) (q (q (q (q (q (w 0x35143ee4a299452 0x1d7a6a2c13705aa 0x1de453f80c71232 0x2fec1694a7f8fba) (w 0x5ec6a28a7f17f7 0x8dc4b68259149e 0x102c514878d016e 0xfe45888b888817)) (q (w 0x15d415c85da9453 0xcb402f83e88bb7 0x20fc64c841287d3 0x2c0754a7f914a) (w 0x5ec48c8a769623 0x38459b896d141e 0x5746304c99846e 0x35fc3ac879918c3))) (q (q (w 0x65c13c82eb1b06 0x326411b8259141e 0x7ec6ab810c9a8b 0x8dc507819704f2) (w 0x36c2108d5784aa 0x23ec24584d29aff 0x1e4c5b3832d0f3a 0xbac63087990892)) (q (w 0x1e6c027819d00a6 0xfe42108759021a 0xd82630c16b046e 0x1b345e683970692) (w 0x6dc26a85c508a2 0x16246a58c609b07 0x102c6a280db1afe 0x263c6c84c619932)))) (q (q (q (w 0x169c630827d033a 0x1ed448d4c61846e 0x246e06d8d568f6b 0xe4c0db85550b9d) (w 0x23ec3f683270892 0x1bea2aac48d16ce 0x122c2e788fb0892 0x6dc26a84d30aa2)) (q (w 0x155640c8555103e 0x11244088c251409 0xfe42108b670fda 0x360c40f4d4582d6) (w 0x20642aa85c31a8a 0x67402980431202 0x5ac0ba810d009e 0x103448d85891a96))) (q (q (w 0x36c11b83f90842 0x9f22aac0ed01ca 0x3942aa8d458e1e 0x326463087b501b6) (w 0x155618682370816 0x9645e3849312f5 0xe3c1b547b5846e 0x6dc26a85c5124a)) (q (w 0x103408680b10f6a 0x10c0db47b58842 0x256c4488a750f6a 0xc3413b86910522) (w 0x364c4b6823704b2 0x259c6c447b58aaa 0x13c13c8197033e 0x25b412c817b0f6a))))) (q (q (q (q (w 0x2c423dac237178e 0x10343da80a90bfe 0x13122ffc5550842 0x1ed62858c8311ee) (w 0x3aa47bc9f1001d 0x259e05480090206 0x25ee12c895b0d21 0x1142588c30d0385)) (q (w 0x16fc25a81b90722 0x15cc46987a098c3 0x2c4463084930ae2 0x108420680d9015a) (w 0x291c6a248d3846e 0x71c0ee81e711a6 0xa8412a829112b6 0x20bc53b897b1aba))) (q (q (w 0x3a12ac237061a 0x5d424981c7150a 0x9544f885891a96 0x29dc13e819d12f6) (w 0x15542ff8d5d105e 0x95611b840b061a 0x1e4417f804f0219 0x246c2c481750842)) (q (w 0x351406d80e10842 0x8dc2bf80db01ca 0xbfc595440b84aa 0x8dc12c8a4f05a6) (w 0x15fe11b8bfa8aab 0x1554054896711ee 0x16222aac40d0f22 0x1e442bf8d1502ea)))) (q (q (q (w 0x8dc12a840b0aaa 0x87401342558f1a 0x359c63e81b68817 0x28641e681c70446) (w 0x9fc42f86ad040a 0x155613e823d0ada 0x17fe2ac848b13c5 0x5e42cf48d38986)) (q (w 0x246e65f89a691ef 0xfc46b649678572 0x229433189950826 0x25ee1fc86550cb6) (w 0x164c465813b158d 0x1abc4ca88510e6a 0x11cc502883511f2 0x1342523c57507f2))) (q (w 0x2ee42094a778a4a 0x97c0da80b700ae 0x104c3d88860950b 0x57c60747b187f2) (w 0x2ee610e81b89623 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,117657945956485),(6,954848893111279751),(17,515044718053547161499015979150),(19,11812520069),(25,71335072983978957992427717),(29,103374594950219900188172295),(38,1035941177416278159),(39,104465887043719),(41,109413689344135),(44,10330320810210796642311),(53,62870046267194771252543621),(68,130857387704417),(73,53199193175658590463164552),(75,1481731012152557588),(78,62870636594536924620849285),(81,38388006895679902000422967),(82,1270064574820999191),(83,1531270604228059155),(89,100067639189659),(90,229253879316500),(92,1823973793681547270),(97,31435797944143150066507784),(106,15717068780756244143063044),(107,314474553079800153585719427120),(111,10330415389651463372805),(126,1992356458997280194564),(139,562996688168853533),(150,15237433991081509568534),(151,7822306782151550607506),(153,99136086627470547662479430),(154,119859250946199),(156,12618036865012607426579),(164,1139536614974464181),(165,1400667318371532822),(178,46246947236024010383204373),(192,38386973832963681350451225),(194,1062975419295572101),(201,2140065532221906542598),(212,1974336),(213,17113776240),(223,4648867771589669011500),(225,139650863194285),(234,11363685274753373192237),(235,32945590042491546430193692),(256,84122438541446),(259,131957436235919),(271,106115020202120),(281,93702598165064096694820870),(282,17531416866987303042596868),(298,824215912252612660),(306,257522057164172478927826354196),(309,1396149423549374502),(313,2109625640725028670359478737354774),(314,103366240927878),(324,19042574141505591390339090),(326,155039394127890),(327,126035017979635242799349786),(330,3579028674007997480992),(334,127007083331719),(335,124258908332187),(353,19345063877848428137775132),(354,37479061866046405432672284),(355,37478951172067865758367772),(357,106115557081245),(360,29319919505397767626555414),(361,106115557138606),(364,25692699076967891776733192),(367,3481929),(369,139103053660317),(371,1400652473018236948),(381,208915598377019),(383,106115691372716),(384,106115690905654),(387,139650863194294),(389,314474553079809160784839688240),(392,38388006895679902000398401),(396,1927609368179515493),(411,14315051745353585434628),(412,30225949719762040749342724),(417,1031448573777313925),(429,12027664488512367419431),(431,54504960150234700186573878032471719961),(432,8523328117690751656072),(445,2535556245424471096730552237522982),(446,12618144956902162473030),(448,217709342736460),(454,8707894637619850805385),(458,224306412503116),(469,1265547233580154912),(472,8456732784),(475,115759333156012360423104597),(477,13208337187768711651407),(480,15237582624165011775561),(481,224854020571180),(482,12654961887705280823366),(484,1144046262788169902),(485,122608969900183),(497,1585320400316006417),(500,309519165702374330993159118865),(503,119687788577355255106830352),(504,12617964804669790674951),(517,132502896558213),(522,7707625167042290613441295746039828),(539,37783433354953239218593817),(549,15100747848),(555,1720444885033402462),(556,28412966877248818111520788),(558,7748194942241286616875219410231340),(559,9335079443514820132892),(561,4686022487209387999264),(562,139644487065687),(573,4649007398023202455628),(583,222108194734179),(587,314474552969088160096706011160),(589,940937193163791767716250689618),(595,107598382897339361951031332),(613,19647332212727234408218646),(633,37480832969667857997201445),(634,61147003104704681136616215439278194764),(639,99517815898244),(640,154487893917728),(655,7424129475846127265390361259204661),(656,140203907670242),(662,13023910283276955811888),(664,628946386445504106124769886382),(682,9371986438618401259670),(690,1927607717301207090),(703,106115557154997),(704,1139534965237235890),(706,9408969986663605567636),(707,1017933926738911410),(708,103366375415972),(716,3579028655863706583048),(719,1139536614974136484),(728,1148549311787319474),(744,213856219611140),(745,10330505461644010881029),(746,216055242866692),(747,1481701871268839432),(748,13134635782615975370820),(749,38388006841633956350369812),(750,213858904293420),(751,222652312633348),(752,1126024165952250003),(753,224851335888900),(754,1135033015346831496),(755,18135842874288826065534996),(756,1031448573240713380),(757,2695449),(758,187475122028604),(759,3547445),(760,176478126473248),(763,3318025),(765,15089778950056423038980),(766,45640750174646680762785830),(767,8449347444823984611348),(768,1585320401457127453),(769,3318039),(772,3449113),(774,3514649),(775,3547417),(778,562996686692442132),(779,3350811),(780,210474592166844174227206209548),(781,3514653),(782,3547421),(784,3318049),(786,3252517),(788,3350821),(790,3252519),(792,3350823),(793,216057927548972),(794,1139542110049312935),(795,4612235516961259929620),(796,213861052039244),(797,279803768798001336046537932822),(798,209462670016580),(801,3350833),(802,216060075294796),(803,220458121805900),(805,1878069768117198868),(806,1067469673342738564),(808,1067469673342738569),(809,4612172453921891582012),(811,3449143),(814,3547447),(815,222657145061452),(816,15385147569556574478372),(817,126045569810015116986081365),(818,118209782145156),(819,31133566489239492302766102),(825,3547457),(826,3252551),(827,4612172460518827065376),(828,178676679950412),(830,3252585),(831,3318087),(835,3023177),(836,406085441049237386496783466528),(837,2941257),(838,1031427680908746888),(839,886458763938104537795170590758),(840,76169411045732989051043988),(841,37783101282034713646039072),(842,224307217989731),(843,1878068121400131634),(844,1896082519909613618),(845,33853243727977340482420752),(847,1720444884026376251),(849,37782916814587380084842556),(850,226505905651792),(852,314474553079768617940953825316),(854,127008761233591),(856,19647258394216945212899348),(858,3449189),(860,1945622115810689074),(861,1950092727203282966),(862,115759333124481663594061846),(863,2089056),(864,7221161809595945476750652371279908),(869,1032288),(870,8855301951524280041616),(872,125906229297299),(873,1148518522240204950),(874,125907236061293),(876,1531332180906229780),(877,12581165904211053658180),(878,3481957),(881,3121511),(883,3449191),(884,3481959),(887,119998505593084561550655492),(888,84122438541444),(891,188572754493520),(892,14462814868921438027822),(893,9371972920119111884869),(895,888879336213870784220666568769),(898,3481969),(899,846776246755106969),(901,1860053722890649650),(902,100617461858437),(903,100616522317956),(904,38386863152510234679238678),(905,15680218908594258329636),(906,12987016787980630630425),(907,103366241173637),(908,15385147566807795408932),(909,3136320334185749331972),(911,29319661241973535297241117),(912,1531270607113789465),(917,106389641590200916993515552),(918,99136086640987943144554504),(927,127006949040254),(929,810733700538114069),(936,864776896871931929),(941,810733705034899477),(978,6715425574331791884309),(980,1720444882952634419),(981,98961684234292),(984,26297272829385728552280084),(986,314474553079782138635239276582),(1043,12618036868861838114889),(1044,12618036870511105556559),(1045,1855536379099062297),(1046,2892057),(1047,104465887043734),(1048,103366241001605),(1049,1720444885033271358),(1050,1540282755446382614),(1051,6383316631413488566420),(1052,14021056788619290386500),(1053,4612194980716322824228),(1054,1720444882952806462),(1055,3416421),(1056,279807698323500494243930701892),(1057,11363577188362450542617),(1058,3383639),(1059,12654934849062871531528),(1060,3383607),(1061,1585320401456832537),(1062,1265545583842967574),(1063,25691961310803128658108438),(1064,3416445),(1065,37783101264009320020279328),(1066,4612235516962065334352),(1067,4612235516962065334304),(1068,37783433323428041827393568),(1069,1747451633954234372),(1070,53175367061162214819954161126564052998),(1071,130857387319462),(1072,10330568524683647590420),(1073,14093884496544566927422),(1074,26297272838392927807053849),(1075,13023973324872827199510),(1076,38388006882169101775986713),(1077,1540282755446104086),(1078,1396149973036736534),(1079,186922815889428),(1080,99516071190662),(1081,3383679),(1082,3137917),(1083,37783433377478385121165392),(1084,11363464594523139842073),(1085,11363568183911840456729),(1086,16979329088),(1087,8322285632),(1088,13208364209916567396422),(1089,105558754000960),(1090,5637734424),(1091,6443040792),(1092,2810197),(1093,3121473),(1094,17113776192),(1095,8456732736),(1096,105015844151461),(1097,3579091736499086557206),(1098,3137889),(1099,1724931989905735712),(1100,3121461),(1101,15200626076827186176032),(1102,1445708813008764960),(1103,31133566520765789206003734),(1104,2548021),(1105,881516070503235676836121051156),(1106,3416405),(1107,2892117),(1108,228704928792608),(1109,187473242751008),(1110,3800421139085892173844),(1111,562996686222671901),(1112,3579091736498885148704),(1113,1860056472475123774),(1114,1589840494832894014),(1115,3514721),(1116,19647332235247982129479712),(1117,1391648023146627120),(1118,3449173),(1119,25692699239112873404039188),(1120,115465033918161135642271766),(1121,14093884491596093440062),(1122,226505905651744),(1123,1720444885033402430),(1124,12987516719978485833793),(1125,14093884498192558989367),(1126,314474553079777614144354091056),(1127,208919893876844),(1128,38388006967746293205008422),(1129,59487597889256337199826822023860240404),(1130,102266729513125),(1131,12953534641),(1132,11363577185613537116185),(1133,14130714927699797540944),(1134,2810165),(1135,3320765255823988736044),(1136,100617461874823),(1137,103366241001619),(1138,117110606307475),(1139,117110136283270),(1140,103366375415956),(1141,127008760733831),(1142,3416373),(1143,1711436586065731685),(1144,1535760461839351828),(1145,25692699239113973116993556),(1146,10268360776),(1147,139103590695085),(1148,3579091736498884837398),(1149,257522057164249056065618214932),(1150,130857387475127),(1151,1139511323186667668),(1152,140200551833772),(1153,3579051200253008281620),(1154,3514709),(1155,3383655),(1156,1720444883154198590),(1157,9335052421375286984858),(1158,126034243319974085320417305),(1159,222105241501740),(1160,314470925933356879280844906558),(1161,127005405282439),(1162,115465033918152339079282710),(1163,11363577184513824161817),(1164,100615582834820),(1165,38388006913693200796950588),(1166,1253462),(1167,215421214167891416914290016281),(1168,4612235486722340921369),(1169,3121509),(1170,8523404684932469547160),(1171,1253460),(1172,1540278906014556182),(1173,3121463),(1174,4686035980413466746918),(1175,11437553318590417354790),(1176,1855518784765788192),(1177,19647258394216945212882952),(1178,4612235510912603635741),(1179,124825649627337670324174870),(1180,1135039063399112876),(1181,1400688211777126460),(1182,1387154318989631508),(1183,33854018585810625662386222),(1184,3449175),(1185,3137879),(1186,1724930340168548422),(1187,3449161),(1188,257520848090832965900827885576),(1189,31435650338658765257310216),(1190,257520848090832965900962103304),(1191,3137847),(1192,314473646016451012195346997273),(1193,3320765255821304053764),(1194,9298240002969432588484),(1195,15906218120),(1196,1135039063399170184),(1197,139100905971886),(1198,114856402287417233012400250),(1199,33854018585804027250196524),(1200,229256563998780),(1201,194072191909948),(1202,4612235510913610252320),(1203,314474552636974700928619257885),(1204,30226466255621554296102916),(1205,7708197100478707265419444872511524),(1206,100617461989524),(1207,12618144956902162448454),(1208,2793801),(1209,1855551773201834004),(1210,99517816225964),(1211,11806488200064608370720),(1212,1139536614974398628),(1213,51676314511671993340956571867518787609),(1214,139100301426740),(1215,26297162157928486757777430),(1216,99517748903997),(1217,108202919607636519910301769),(1218,1396149973036736550),(1219,2695479),(1220,108202919607636520111628361),(1221,15385071003414905397316),(1222,6715317487940734992405),(1223,99516339626118),(1224,210562987049040),(1225,3121495),(1226,3514711),(1227,2810167),(1228,846776246285156484),(1229,8195039380925048233427537897201717),(1230,100617327837351),(1231,1139511323186667653),(1232,1531271707766267929),(1233,11437553318590417379366),(1234,1531270608053510173),(1235,208915733127228),(1236,14093884496544566927454),(1237,31133566520765790011670601),(1238,314470926191642825358326612016),(1239,1589806406750928928),(1240,8412616123095850721344),(1241,8855464076159572877366),(1242,1540282755446382662),(1243,14020088513050473963580),(1244,19647332235247982129446932),(1245,15348159487672958107716),(1246,1585329197751541792),(1247,127008962560166),(1248,4612235510914549776416),(1249,188572754493472),(1250,1148549312122667180),(1251,37783433354935644885319712),(1252,28412966863738020437475350),(1253,28412966809694825110355993),(1254,12617996332616565071891),(1255,14020088513050473668653),(1256,1441249191900184608),(1257,63478344906699133715569547204308222012),(1258,1445673074249875476),(1259,12987016787982039916561),(1260,9297978754048064987190),(1261,1531279404348096585),(1262,846811137941312940441556729943),(1263,228712445124640),(1264,3121493),(1265,69219341839917903522734100),(1266,14021056788617746677780),(1267,1391681010038964244),(1268,217707194990636),(1269,1040441476293132342),(1270,2140029502323630850052),(1271,218254266122244),(1272,103366375415941),(1273,231452902572052),(1274,562996686692458516),(1275,7084401004151520624668),(1276,19647332181193240051105812),(1277,4686035980413802307616),(1278,208919893876858),(1279,8855464086055177527368),(1280,968374535333134468),(1281,127006076666023),(1282,423386199433068564),(1283,38388006841633956014825497),(1284,562996687028002841),(1285,4686035991410395021332),(1286,314470925933311840535187865622),(1287,103915996954781),(1288,3136315805293932101652),(1289,1026930671908069381),(1290,8412616117598292582454),(1291,15385147574503101579341),(1292,1144046262788087982),(1293,2089024),(1294,4685909891720340357152),(1295,38385793097219529056239648),(1296,37783101119884784417742880),(1297,31435650338658765123092488),(1298,9371594577066536345673),(1299,1032256),(1300,38386973832974677137661972),(1301,1787959290313760772),(1302,1878069769795043388),(1303,3023201),(1304,34156139369260888378179616),(1305,105559626096665),(1306,31435650338658765257605152),(1307,2072702),(1308,34155881083312061513515040),(1309,38387490413869084560539692),(1310,9298240007366002647173),(1311,34155733455309678903033876),(1312,2531609),(1313,2924873),(1314,108211478896886720403791879),(1315,314474552489409757186256961558),(1316,7379400237759766667285),(1317,8855139778500810186773),(1318,1071983720276615343),(1319,99517749108884),(1320,127008760193063),(1321,13171484235866900856880),(1322,13208422760010325221446),(1323,188571949088836),(1324,1720480069539831902),(1325,13134969046789176180772),(1326,846776246754943110),(1327,8855473099851636269140),(1328,1035945576267300947),(1329,8855401035659521876039),(1330,124807187701924),(1331,124806717800596),(1332,1040432131183132807),(1333,15348186522466875359270),(1334,108202919607636519171989542),(1335,9371810781190369230996),(1336,9298023808193663434908),(1337,1031423832416747653),(1338,131403921899695),(1339,1085494518957334694),(1340,13208364209916567396390),(1341,7748766888976957276835357435682910),(1342,3579051200253008257049),(1343,567639507036729265737814488996257292714004),(1344,13208332683068834390054),(1345,38388006850642804537008153),(1346,3813541189957207776275937074814998),(1347,38387564200851427920691238),(1348,9298194926832661831741),(1349,9298059818841827450941),(1350,9298185943824139460677),(1351,3136252754899148914708),(1352,3136252754899148898312),(1353,881516073602648979636755275844),(1354,126037453485805520191922244),(1355,1837530776884428881),(1356,16624611794786442849337348),(1357,841825221755370002114601336836),(1358,4686035998008270110752),(1359,572010485097414688),(1360,1396163717401862163),(1361,1396149973036507155),(1362,1585336894333083680),(1363,38386973864499874327953428),(1364,1396161518378606614),(1365,887303695062114436),(1366,1540298698834763798),(1367,13208440776058035019846),(1368,1585329197751574560),(1369,106113677893648),(1370,3137817),(1371,14020097521898996146236),(1372,940910600596194861120471334972),(1373,1720444884831576111),(1374,14020966716623856967712),(1375,208915598417979),(1376,886453928013460644046087569431),(1377,7261894951168312449307894763348000),(1378,869298644079050780),(1379,945901042652929916151517315100),(1380,13134568226422474448964),(1381,200664764760108),(1382,13134568226422339960883),(1383,13208337187768912502791),(1384,115465402853049207104331808),(1385,11806488233050628382752),(1386,940942028867007175288410374204),(1387,66498779337639292866560134),(1388,959366236432646278),(1389,33853944789827131569438764),(1390,69288544883572258618772328321942437894),(1391,1085494518957400239),(1392,186923084324932),(1393,19647332235236435579551764),(1394,99135754586070623149162501),(1395,959372835784401053),(1396,37783433336941040001228877),(1397,100616321048711),(1398,1720506457818873950),(1399,15348159500319019548710),(1400,132506654916783),(1401,4686035998008270094368),(1402,2941239),(1403,1616826354777866278),(1404,1824027674583752780),(1405,1783495277937418316),(1406,1400689310483333182),(1407,29319919473846178935898120),(1408,8523395679381877997718),(1409,126037194979186909125451844),(1410,126035128889807458127224900),(1411,869294244891959444),(1412,38385793119740276307787798),(1413,208915598770267),(1414,563012080190726176),(1415,194069507112980),(1416,1585320400047841297),(1417,3579091735399373209620),(1418,4686022494356415168544),(1419,959366238379032733),(1420,10330505461644010897415),(1421,107599010100150317097787465),(1422,1787957642321502212),(1423,196268530483268),(1424,37782769240641937435402317),(1425,1878069770868924493),(1426,11437445232199360462895),(1427,51509674068472335329081600336944316420),(1428,99517748903973),(1429,104465887019183),(1430,881501563393400308432514744324),(1431,1531279404347629573),(1432,140203706343650),(1433,14020088513050138124341),(1434,100616454529047),(1435,846776247694631065),(1436,38388006967749042185756752),(1437,1724945734069534770),(1438,38388006967746293205024828),(1439,309519165813126866224130850848),(1440,111225344855152483302244369),(1441,34156139369260887371415569),(1442,13208377720165357969481),(1443,2400525),(1444,34156213156237183216386080),(1445,30528955996469640005156884),(1446,37783101313563211451564068),(1447,4538335942979289874454),(1448,125907236200596),(1449,1085493419445756077),(1450,29319661241973536102719517),(1451,129757876101316),(1452,12544240880419002884121),(1453,130857387728993),(1454,14093884491595489370191),(1455,1842020078028251140),(1456,272378244514564324466885181462),(1457,12654934865557425012774),(1458,314473646385435442613838397520),(1459,257522661737839327822798422036),(1460,1927610467892314174),(1461,15200585535083281694728),(1462,1616862093402554430),(1463,267426484283635822124312592404),(1464,1031423832416821381),(1465,1531279404348022804),(1466,13134590746619634556964),(1467,436899197472735254),(1468,1531276106215890964),(1469,12617964804669589348377),(1470,1126026915805282482),(1471,1387141674270367764),(1472,38388006751549868503965721),(1473,1585320400517308441),(1474,10330613566177009647636),(1475,103670074941846170930438166),(1476,12987079838376353341469),(1477,125906699329684),(1478,9335178530960543547549),(1479,3689610048812018343940),(1480,1544768760739938326),(1481,12618036865013211799574),(1482,1589817402269605913),(1483,720660063086346385),(1484,1445702214193750041),(1485,19647332235249081641074710),(1486,13208945174268498165830),(1487,115457101809195093984813111),(1488,96768164569223),(1489,12987016787982039588881),(1490,130857387704455),(1491,127008962543780),(1492,25692699239116721896177684),(1493,11437553318590417354774),(1494,11437553318590417379350),(1495,93696436884977388666396697),(1496,1135039063399170237),(1497,9335083949870944944309),(1498,38387453493361538668937248),(1499,959375034673414308),(1500,132502896541832),(1501,129757741613093),(1502,11806353092076257116189),(1503,127004599976071),(1504,127005875273864),(1505,127005875388566),(1506,125906229338259),(1507,125906363785364),(1508,1031448573777313941),(1509,107598567378292547061915721),(1510,1144046262788145329),(1511,125906699378869),(1512,132506654728328),(1513,38386715538020300621275180),(1514,1139514621720789020),(1515,886453928013460644046087569414),(1516,127008962560183),(1517,110513804173376),(1518,959367338091905181),(1519,4686036005155297280032),(1520,79171347292193),(1521,83569393803297),(1522,1842018980395655174),(1523,15237433991081979469849),(1524,2793783),(1525,1711437685778194461),(1526,1711436586065240109),(1527,1878069767647412269),(1528,12027736547755672788998),(1529,37783433305411992103944221),(1530,1540340480276619286),(1531,1031423832416788613),(1532,34155991763769906499420168),(1534,108205022536460922799185993),(1535,118209782366343),(1536,99516943605893),(1537,116010624778388),(1538,11474446838077608960055),(1539,69219341839931097863897173),(1540,302086991478316147971671343129),(1541,115457101809203891151839319),(1542,14093884498193632993367),(1544,125907034873992),(1545,10330307299411780313096),(1546,8523413693230765883526),(1547,104466155495590),(1548,314474553079768625088383385650),(1549,567612091587574696761397413998729885794310),(1550,13245334269153927553118),(1551,110510717608068),(1552,6896266878942124295349158897827844),(1553,628950011267387356729242230805),(1554,139652338819167),(1555,1148544911861473446),(1556,1008905833407086688),(1557,85771571437601),(1558,1080973868241920017),(1559,6896234692501102780875424900767765),(1560,13577312602188096593959),(1561,314473646385412920766806753312),(1562,1720444884026613847),(1563,30830486416546749686530052),(1564,38386900045993434027507756),(1565,1950094376940568624),(1566,309521886228262374873621823536),(1567,1022438075987951764),(1568,5772050456),(1569,76775202125622708045914244),(1570,484580037182980160625842359096784976199724),(1571,1035903237687017488),(1572,1071983717189468310),(1573,116556554960980),(1574,131948912214040),(1575,3763342978061292322820),(1576,1819483939358957574),(1577,132501352710168),(1578,210469454010749894714980565017),(1579,130857387729079),(1580,1724914395572043808),(1581,2656412220204165152772),(1582,3689546993467687772166),(1583,111225344864159682557190192),(1585,29319808824936074953621524),(1586,99135754568063921825587268),(1587,309517956776577237110430744620),(1588,110510717608070),(1589,7822122094977765023765),(1590,954848886466486293),(1591,1071983718196265132),(1592,127008761372807),(1593,1783478785128718412),(1594,140200014872726),(1595,9408965508355497320620),(1596,27203967239142594794635270),(1597,11437373172956055117849),(1598,963883583378350217),(1599,30830929165428868883472390),(1600,63476925073653995207123740383540322310),(1601,14093884498193834369086),(1602,38388006967746293205024816),(1603,12544848945539642466324),(1604,309519165997544756920166334510),(1605,108202919607636519171989555),(1606,99135754595085519656919108),(1607,15237433991081509568537),(1608,103367843486942513972305945),(1609,3763397025106856566790),(1610,12617996332616565317651),(1611,1387199398966370324),(1613,13134550210374361653293),(1614,103366241058963),(1615,124826276812127629019258942),(1616,97020982960991158001016894),(1617,37782252628212986168188974),(1618,11806353092076257017881),(1619,161082346160172),(1620,279808000370424894123485380652),(1621,38387564200849228427763744),(1622,38387453493357689371549721),(1623,38388006967746290789048373),(1624,11437733496661043765301),(1625,7261360160768925103067105236926468),(1626,314474552969101674194794111049),(1627,1585336894333050960),(1628,12987079847173117632585),(1629,15384967400829514850329),(1630,34156176249234388490338350),(1631,1715926989070286921),(1632,37783433354955437638303817),(1633,314473646385412919117069566022),(1634,314474553079782138637319716929),(1635,314473646385417427664969064521),(1636,12544240880419607224340),(1637,10330424396850718212115),(1638,14093884496543895789647),(1639,1819482839713095684),(1640,1531279404750774345),(1641,12618144960200965808201),(1642,107598235323386771133341701),(1643,1720444884026400827),(1644,34155733477832074415423532),(1645,1787976886391980036),(1646,14093884498193834369118),(1647,11806479219254303899693),(1648,13577312605488242360365),(1649,279801652587471656092023791660),(1650,30829637771730024722128902),(1651,12101532538946816909380),(1652,1819524072808636460),(1653,15385147574503235821645),(1654,13208422760010325221414),(1655,945894393560867997995703713830),(1656,240189082819664412155060797484),(1657,15052980065543490486348),(1658,14647106637931078631428),(1659,13208337187768711503919),(1660,954875284611965065),(1661,111225344837124888237309997),(1662,126037453485805520191922249),(1663,14647097629632178044934),(1664,1711436586065338397),(1665,1012738319093439253095324467204),(1666,1531279404348096589),(1667,14020088513049668362285),(1668,1711436585125814331),(1669,14093884496544365289527),(1670,15052948535947314143303),(1671,1139511323186667673),(1672,76776124413251055037677592),(1673,1040455772025577607),(1675,1837538475210555468),(1676,123324527485173324740878398),(1677,208915598770227),(1678,15237573608719084118071),(1679,25691666153874806527926278),(1680,13429734148748914294845),(1681,14905261980171605827628),(1682,98966247743509),(1683,1878056575655624777),(1684,132506520928429),(1685,8458527413569567843052363322638342),(1686,125905893957768),(1687,1711436585125814325),(1688,14020912673427993042980),(1689,900804047308128272),(1690,1819489987679658030),(1691,8264952076524132671509),(1692,88520953921552),(1693,13134550211474074664996),(1694,8855247886883912065045),(1695,132502292406408),(1696,107599010140684363212816420),(1697,127008962543797),(1699,16174760113),(1700,83568588398613),(1701,125906699346101),(1702,76775312756528860892217398),(1703,767611684168092490135570333702),(1704,6678405983748827086872),(1705,1531349231054004306),(1706,11363649248705133297709),(1708,3136266277794537988117),(1709,127005875159187),(1711,1144046262251085974),(1712,1324114369768120326),(1713,1062190940680720776838831611925),(1714,127006345191602),(1716,96768164659209),(1717,792729752691744903),(1718,1842018978516606982),(1719,14093884496544566591535),(1720,1878056575655624781),(1721,9372026980363983577262),(1722,103371607010043119480152086),(1723,111225861386506744799559727),(1724,1315106070867517444),(1725,76775645023140105271230630),(1726,9371986445218289664166),(1728,8264843990133075779605),(1731,8523413676186859257991),(1733,9371648634557662142485),(1734,5152207463617644545066248784486421),(1735,76775645023125260790448278),(1736,1144014922813980820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720998,get4 s2720998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6da5b1cb6316f5 0x303e10e8bfb8332 0x22aa630c1511421 0x3462455c9db07ca) (w 0x1b142f188a51a0a 0x11cc1db8a1d019e 0xbcc5148b89153e 0x20d264cc15707f2)) (q (w 0x21ba682c473170e 0x2daa68ac655114a 0x4ba5b5c3c1069a 0x299412b84b30476) (w 0x164c27082a104be 0x2952097c40d0c6e 0x8b412b44b38a16 0x1c1e170870694ab))) (q (q (w 0x2f3c532859f038d 0x6d40dc81f912b6 0x2f3e0be80770b3f 0x2b8a68cc0f918f1) (w 0xc926a2c15105e6 0x32fc2c9416782ce 0x2abc69386e4997f 0x13bc6334d5786a2)) (q (w 0x1a8c0f585770af2 0x97c1508a0f197e 0x89c1924c6781c2 0x1ee415082eb029a) (w 0x32fc41984830f8e 0x15d42398cb912ce 0x17644774d5d87f2 0x12543e389b30bb3)))) (q (q (q (w 0x11cc22e8ac69acf 0x13bc3e285bd1a9a 0x12942548559091a 0x1cbc09b8c6702d6) (w 0x14cc581868518ca 0x1b7448287271ace 0x9541fc89db0d4e 0x35742de87ca958f)) (q (w 0x1c9c6b38ac70eee 0x2414362872f0dba 0x1f044ed8b030d4e 0xfe43e487bb142a) (w 0x2b1e226849504aa 0x1e626a6c8751195 0x11346aec7930146 0x14a45984d67958e))) (q (q (w 0x203427186a29aff 0x360e1fc88110b7a 0x28b4633868518c9 0xa841fc832d1b06) (w 0x319e3c980e104be 0x20326c1c21b036d 0x361640885bd1076 0x208c40f85250111)) (q (w 0x16f46bf881a9b13 0x96411c81c71b12 0x122c2468cbf0542 0x1a9c36e84a50ab2) (w 0xcb46c2883b13b6 0x5d43c980e107f2 0x11346b38c6702d6 0x1b7439385d898cf))))) (q (q (q (q (w 0x276c27186a7120a 0xcb440885bd101a 0x359e37881b88bb3 0x71c0b881dd0022) (w 0x237c1ca81eb0c52 0x15e427784ed094a 0x32fc35185590aee 0x96c15082390476)) (q (w 0x276c35386dd04be 0x2c0c3428c6507f2 0x351c6b34011865a 0x206c0338bbe9a8f) (w 0x1c2c2468d47001e 0xa8412b822d0472 0x1c9c3508cbf11de 0x1d526b3c9db120a))) (q (q (w 0x206a6c2c5bd0452 0x6d46c2800f0342 0xf9c1a881290372 0x5c400b80c3070e) (w 0xe5427184ef0c52 0x15dc2508b1b094a 0x3640718d670ab2 0x276c35386dd0022)) (q (w 0x2c0c3428c6507f2 0xae43ee4011865a 0x30e2de878b0b96 0x1e1c15c85c10fb1) (w 0x156465f80c31046 0x440b5883b094a 0x17644ed86a70dba 0x6e2008c3f9065a)))) (q (q (q (w 0x21dc0ee83eb1a66 0x2246bf8509038e 0x1c74385848d0fce 0x178a061c2a10b2e) (w 0x17664148395148a 0x151c0e483db19c5 0x14240e387cd0a8a 0x1f9c0448d7f0b82)) (q (w 0x30c2bb85790bb2 0x103c06780bf0666 0x241c45e87050822 0x1c743918725108a) (w 0xa8411682390b2e 0xfe412f8a6704b6 0x12542de89ff0fd2 0x2a2c2e087cc8187))) (q (q (w 0x24143938ce38b2e 0x33c26b3c0b70822 0x18041ed8211041e 0x1f3443b85470506) (w 0x35fc2e08509038e 0xccc3f3848b0112 0x1ad42078b750946 0xfe44778723117a)) (q (w 0xa0e33087010d8a 0x128c36e872519c5 0x5ac0ba82830ab2 0x1fa44ff8d670186) (w 0x1fb43bd87e30b7a 0xfe46338d5d0022 0x46563844d092a 0x283a061c06f0de1)))))) (q (q (q (q (q (w 0xa0e12f8a671afe 0x283c0e38239166d 0x4600887a08c03 0x12bc19384e10ca5) (w 0x2e2c53382a10962 0x3841fc87c302fa 0x1bc605187928ca7 0x24e62588939095d)) (q (w 0x2b1e40488110b7a 0x2ee66a3806f1771 0x22c24ddca2d1375 0x16e43a6846b02be) (w 0x1d360fe81fb0436 0x319e007806f0371 0x204c1a8874d1ad6 0xfe440c87d50506))) (q (q (w 0x96c11d856905aa 0x24e4070825f141e 0xb7411d8ac71772 0x299c12d8a0f059a) (w 0x1e6a3a6c0e104be 0x1d363a68ac782fa 0x16f453382dd1271 0x1f943f6817d1716)) (q (w 0x194c2268d5d0e9a 0xb76008825501c2 0xeb417485cb0a09 0x12c4257823903ce) (w 0x5f45c58a6704b6 0x62c1a888d28ca7 0x241c5df81b50f8a 0x104400786a100ce)))) (q (q (q (w 0x2f1432980b701c6 0xfe43dd87c302fa 0x234e329879a8e9b 0x299249cc64d095d) (w 0x278c3e981b90646 0x1e0400785db00ce 0xc8e1fc86f10aea 0x2efc0da8bfd103d)) (q (w 0x252378c00f00ce 0x12d41a28aab0752 0x7742cb822b09c2 0x3c0cc804b0542) (w 0x17940dc81b514ca 0x16f42e08129024e 0x1fb25dcc0e301b2 0x1c9c2ff8bb90de2))) (q (q (w 0x10443508905120e 0x38c226879b0646 0x103446980b701b2 0x4416e874d07f2) (w 0xb760088ac704aa 0xc8e0708a0f04bd 0x241c261848b0bc9 0x20741a884110d42)) (q (w 0x2dc071800f177e 0x62c0fc83230ca6 0x2f1406181b9036a 0xb743f5881702fa) (w 0x4622783f90022 0x1ee43e381571955 0x1eec3bb87c50f82 0x202c6ab880c85bb))))) (q (q (q (q (w 0x22aa329c3f90fc6 0x1e143eb86f182ae 0x2abc279474d9036 0x2b8425284a118ca) (w 0x20fc6b882df0dd2 0x209c35786b3114a 0xcb43a6848d06a2 0x230a455c47307f2)) (q (w 0x55c1798a9f076e 0x1dec3e687e90fce 0xb7432984731156 0x1ee437887c685bb) (w 0xede3dd87770f82 0x11b429b83dd09e5 0x26241c184a50942 0xb7c36e89b51052))) (q (q (w 0x1a843538845120e 0x1d34246835113b6 0x194e2c583f9065a 0x66c0da80671829) (w 0x1e6432987ec9157 0x170c2dd88ab05ba 0x299c4ad82d7089a 0x1c1c2c5842104be)) (q (w 0x234e0d0800e8ca7 0xb74563c129036a 0x1c1c2c585c30b8e 0x202a16ec0e301b2) (w 0x16ec411474d8e9a 0x262425083830a6e 0x1b743a6848d06a2 0x1a84353890705be)))) (q (q (q (w 0x1e4c1fc832d0826 0x170c2e38ac7016e 0xb7407180d90e0e 0x346216ec653089a) (w 0x20a45c9838308da 0xfe41f88351104e 0x194c45588128ca7 0x1b0c3638845128e)) (q (w 0x20540ab83e5090e 0x1f5422685c31012 0x97c53382d712b6 0x1c1c3c187e50842) (w 0x1c2633987088e9b 0x194a455cbbf1025 0x1b0c3638845128e 0x1f541f28157090e))) (q (q (w 0x20242e185c7102a 0x22ac38387830b8a 0x364071800f00ce 0xb743f287c30e9a) (w 0x1294521813285bb 0x2e82099c48d06a2 0x134460a874d83fa 0x180459b819b0ada)) (q (w 0x171c1db860185c2 0x1f1c1f281330f8a 0x10843dd8a150f82 0x4ce2e1844d07f2) (w 0x129436f890513b5 0x1e7419683f9091a 0x2c7c25243b782d6 0xb741db87928dbf))))))) (q (q (q (q (q (q (w 0x18021dbc2550022 0x1424268460182ea 0x122c4398a438b56 0x276c36f86a10ab2) (w 0x5ac1fc82cf1406 0x2044179832d02ea 0x11342e387d30b76 0x3c3a6885e859f)) (q (w 0x8e411d81c71406 0x5ec0ba82cf04b2 0x1d3645389da859f 0xfe43c387d91712) (w 0x276c4538cb8958f 0x1e2a453c3f9158e 0x2c7e44783b10de2 0x162c1fc82cf114e))) (q (q (w 0x18042dd85c70b86 0x3ec64c42cf8842 0x28a423988f9017e 0x1f8c3e687ed02ae) (w 0x16ec30082cf0ef6 0x113409983b70b8e 0x5d40b583f90842 0xb3e12a801105ba)) (q (w 0x207c4058cb91035 0xbcc0d08a42876f 0x229e40887d3001e 0x2c7c044847315d9) (w 0x1b141db85c7114e 0x122c35088a510e6 0x2d9c47d84130ab2 0x170c2c583f9065a)))) (q (q (q (w 0x113409985bb0f26 0xb3c05b80e101b2 0xb740bd817502d6 0x4ce3cd82550022) (w 0x97c53385a1095d 0xb760be859e859f 0x4cc061cbc50186 0x1f1a008c44f0022)) (q (w 0x1f243e287b9198a 0x4ce3dd87c506a2 0xbcc07b86bb0e51 0x1dac1dbc575136e) (w 0x167e40e881b0fae 0x20843b685751811 0x15d45bd876e914f 0x1b943758697132a))) (q (q (w 0x229e24688a7155e 0xd445318c190fd5 0x8b42cf848d114e 0x108412f825b0542) (w 0x1b74566826c8b3f 0x104c43486a712f6 0xcb427182f301ee 0x207440d87d70ed6)) (q (w 0x1db2453c3f90fce 0x21144838b7b155e 0xcb41a884130d42 0x18a453f4a4387f2) (w 0x21a439782110cc6 0x142c17985ab0616 0x1fa43e689ff0aea 0x123452187610fd6))))) (q (q (q (q (w 0x4cc2cf80b7114e 0x9541fc85c90b9a 0x6c2099c79b0022 0x35f22cfc19b0436) (w 0x299441880db11a6 0x1ddc2cf8a0f04be 0x1ee41f489670e82 0x1f243dd87c70eba)) (q (w 0xfa62e685c90b4e 0x3dc434897b04d9 0x20843ec876d05e6 0x259e1fc891a914f) (w 0xbcc1368d270ca9 0x259c3b7887f01ee 0xedc3e6496787f2 0x259c3b087eb0fd2))) (q (q (w 0x97c12d82a1045a 0x15c0c581b4876f 0x3dc08e827112cf 0x1f643b6897b85e6) (w 0x23ba521c60f0cba 0x25ec43f4a7f8aea 0x1c9c5218a7f0ede 0x1aac482865d0c1e)) (q (w 0x441fc832d0826 0x27fc2ba863692f7 0xedc05b897b0fd6 0x4412a83f907d2) (w 0x4cc2e685c908fa 0x9b44b08654876f 0x97c12d82a1045a 0x13521f4c0f70aea)))) (q (q (q (w 0x6c40238a0f03fa 0x8b40c588ab04ae 0x1e0c1368271131e 0xfa405b85db1a2a) (w 0x1da43ea80f705e6 0x17341db87c3102e 0x9541fc8133096e 0x16fc3e541338022)) (q (w 0xfa615086a2876f 0x62c2098be904dd 0x95c54280b7045a 0x3dc27183e904be) (w 0x1fb441286fb1046 0xfe41db85bf0ee2 0x954099879b0b92 0x142c65a41338022))) (q (q (w 0x1eec3e087c70f8a 0x4cc22843b78f92 0x4ce0088421081a 0xfa63e4883b0f8d) (w 0xfe445385610dbd 0x35b41ca48a7865a 0x173441d88a69157 0x20ec41148a78022)) (q (w 0x652453c8a70b7e 0x197438082711862 0xf7c25486e1107e 0x11dc317839509ca) (w 0x20d46b685df069a 0xcb41fc83f116f6 0x32c05e80f70cce 0x9b42b086c08953)))))) (q (q (q (q (q (w 0x1adc357865d107e 0x1aac2b086ba8d83 0x1b04254841311f6 0x16fc43f882505e6) (w 0x229c3b7882101ee 0x9541fc832d07d2 0x11f4099816b0022 0x130413185aa87d3)) (q (w 0x1b5c48388730e16 0x12a6246850b16ea 0x9c45bd8041186d 0x1b8436b865d108a) (w 0x195413646bb81ee 0x1aec25185610e32 0x3dc1fc80bd0196 0x21a423c86370d77))) (q (q (w 0x12a42e687cd05e6 0x1b7a254c3f90aea 0x35b41ca86c18666 0x12a42df87ec8dbf) (w 0x1d843f587e913fe 0x4412a83e90f76 0x218a099c13302d6 0x1e6a1f4cb931286)) (q (w 0x103422885c90266 0x1142099c0110842 0x108420684a98b8a 0x31c0a887b08dc3) (w 0x4cc00886e08e33 0x179432884ae8267 0x19460be84911a86 0x79c1d685c90a09)))) (q (q (q (w 0x299c12f84b1095e 0xc432647b182fa 0x320a326c4b1095e 0x260c17986e90e66) (w 0x1dac3b6850b0ebe 0x229e3ae876f0ee2 0xfe440e8a0b103d 0x282c3e5497b816e)) (q (w 0x282e05b83f90f92 0x62c0da80570239 0x1acc30786e90986 0x282c07b8b7b0d6e) (w 0xfe4453897b06a2 0x6c2453c0b702fa 0x23344bdc18b0416 0xbcc07b8d1504e2))) (q (q (w 0x1eec3b087eb0fda 0x229c3f387e90f9a 0x29942e482a10b9a 0x1ec405b864d0916) (w 0x1034328817d0b7e 0x103409984510b8a 0x4ce00882550842 0x138c05b8b290d75)) (q (w 0x1aee36b8b748ca3 0x9ca3d8c4490265 0x1a7a139c3590322 0x229e2be82311676) (w 0x6c2505c0110eb1 0x2244ad863503fa 0xe4a31aca6704be 0xe4e1e483970692))))) (q (q (q (q (w 0xd9426a81fd179a 0x290e03481a1053a 0x23bc31b8d630e4d 0x1f0c1fc87c71366) (w 0x20ca542c4730aea 0xa9c4398add05ea 0x1b1436180f501e2 0x57424188f91382)) (q (w 0x2b36239857507f2 0x2a1456685cb0f71 0x2bc2542c7c90f82 0x235256ecbd1071e) (w 0x235612c825f0472 0x154426a4aed941e 0x2c7e0d0829d06ca 0x2ca607b8d050f31))) (q (q (w 0x864007806917f5 0x9644188aed0476 0x2dc0638ac50f12 0x11cc52387db140a) (w 0x2a1407b8b290f32 0x282c3d8813304aa 0x120c5588cf2950b 0x1abc36288291a06)) (q (w 0x5ac0cd86610f8a 0x2bb410d81b9036e 0x2dc4c680bd0196 0xadc58e466187f2) (w 0x2ac42cb833518e6 0x1c9c5b784a30906 0x24142ac86dd0d8a 0x104431b86a7114a)))) (q (q (q (w 0x2d0c3a080750cc2 0x1f1c4d987b902ba 0x1f0c3e585bd0b82 0x2a143cc83f90f92) (w 0x4409987b11416 0xbb4139466184aa 0x13b463988df13de 0x176258ec47109de)) (q (w 0x1c745908845120e 0x12341fc85970cee 0x237c0b586c08bb3 0xa8415382b704be) (w 0x11c45bb8b1d0bb2 0x176624683f911f2 0x9cc2ef8ccf0dbd 0x12342ec81bb05e2))) (q (q (w 0x2ddc06580bd016e 0x5741fc88f908e2 0xbac328427381ee 0x1e7c2b3856d0b72) (w 0x2b742e78d7f0a52 0x47a2ecc30d06de 0x21146b686518076 0x1c7454b865d0c1e)) (q (w 0x2ddc2cb86770e52 0x2352360c0f702ba 0x1e1c27186c10542 0x1764576878b0b7a) (w 0x2dc06382730f3a 0xfe447c847108d6 0x1e6433080f702ba 0x4cc3d88a0b150a)))))))) (q (q (q (q (q (q (q (w 0xd5c16842738f36 0x1e822ecc47107b6 0xfe40ae8a1104e6 0x198407b87b10f32) (w 0x170440f42739416 0x290c00746618fae 0x289a360c83111c6 0xe52139ca8504e6)) (q (w 0x9b46b686551ae2 0x11e423b822d006a 0x238c3888259001e 0x3dc17982e11062) (w 0xfe43e088091b02 0x314467746df816e 0x290c3e385df0f8a 0x3c0f585c3006a))) (q (q (w 0xb8441888e315da 0x2dc2d3840d131a 0x2a1607b8d04944f 0x358c39a86eb144e) (w 0x2f406586df08e6 0x1b0617086c08dbf 0x16ac52184bd1015 0x62c2ae800f1a7e)) (q (w 0xb8441888e300ea 0x1d2c138826d16f6 0x197442288730f02 0x1aac350815102b2) (w 0x3dc17984111422 0x169c1fc840d0f82 0x2c762e18a4295bb 0x11cc590c3f91625)))) (q (q (q (w 0x2b7459dc15d1653 0x139463946df8dbe 0x86c3aa8b4311f2 0x1a40db83b113de) (w 0x2bb40078199006a 0x1e2c170883111c6 0x2dc06380bd0196 0x16ec40c858b07f2)) (q (w 0x3dc0ae8a1102ba 0xfe436f87cb1022 0xd5c1ca46df8b76 0x142c5578d71186a) (w 0xd458e8d6d0fae 0x20d43ea82750d5e 0x170c07b85c70fb2 0x1bac12f8a2702f6))) (q (q (w 0x32c6b18bd50e6a 0x103405b80c7017a 0x9d623985bb07f2 0x2812513c5c70f71) (w 0x11cc13a8a2701ee 0x16ec36f887d0f46 0x9543d88a0b04e6 0x2572139c1330022)) (q (w 0x22944288411016e 0x15d423988330e5e 0x179213ac3f905e6 0x2d4453386df8722) (w 0x1b7c6a147b182fa 0x63c260487d8922 0x13a4644495d8a1e 0x354403485e49417))))) (q (q (q (q (w 0x5f415082b914ca 0x15dc5054a278ede 0x20a42cb859315bb 0x21f43b5895d144e) (w 0x21144838d1d0e4e 0x17fc20886a1120a 0x16f43b687b1016e 0x1dbc3b382750ee2)) (q (w 0x11240be83f90eba 0x9bc5078a5484eb 0x1a40da818b0332 0x1e0406d80e5001e) (w 0x1f0407b8d1518c2 0x1302513c0b707f2 0xa840c585970a6e 0x1d0403a868d036a))) (q (q (w 0x21f424387c507d6 0x1f1c48386c50e4e 0x16f435088a5120a 0x2b343e585ff0822) (w 0x57405b83f90f92 0x5f422487b1144e 0x1d4e03a87528d1b 0x57434680f71421)) (q (w 0x5f41fc8275144e 0x9d63d880b70892 0x15d439380db025d 0x1c43b88905001e) (w 0x30442e0841100d2 0x2dc0be876f0ebe 0x53c16c412f8f62 0x3c3a580db0f02)))) (q (q (q (w 0x15c034807100ea 0x1f043e980f71822 0x120a0a7c0b707f2 0x1d0423986c502b6) (w 0x104403a87cb114a 0xfe43dc8c110b82 0x11243d8814f016e 0x30440ad87528d1b)) (q (w 0x291c23987db11f2 0x1d523a9c0f707f2 0x15c03a82d902b6 0x12c2513c7dd1822) (w 0x165c1508a650dbe 0x3474393895d1416 0x2414238846d120e 0x1f5c2088a050d42))) (q (q (w 0x1f643ed887d0bfe 0x1d4c51385bd0b82 0x4bc0a7868d01ee 0x11243d880b704ea) (w 0x4cc008825507f2 0x1d9a097c27302fa 0x2dc6a8875f1452 0x3c52e86d105ae)) (q (w 0x1f4a0a7c17d0ee2 0xa8416b87811a8a 0x1b4412b80b701b6 0x204400780f70476) (w 0x3a13ac17d0f82 0x36c3bb45ff8da2 0x36c3c5468d801e 0x1a3407b8d05001e)))))) (q (q (q (q (q (w 0x1fc03e83388d1b 0x18744528141082e 0x23e436786c501ea 0x1f2c3a084731712) (w 0x1e8a03fc15d07f2 0xa8403f80f71a0a 0x3ac04f823b04ae 0x2dc206868d026e)) (q (w 0x3c16b8c9c80ff 0x1cea19cc7b905af 0x54c0ad8bd51332 0x11cc16b87dc8d1b) (w 0xce407b868d11f2 0x53c13a85ff00fe 0x1a403880750b8a 0x5f409782dd0b76))) (q (q (w 0x4cc1b78273092a 0x1e34008825507f2 0x1fe36d840e8023 0x1fc48285590631) (w 0xc6a097c4e3081e 0xb6c3d341338e12 0x7d42d542558eea 0xb6e6188c4e85af)) (q (w 0xfe44ed888907e1 0x1564393858e8633 0xccc207807f120a 0x104138433989da) (w 0x84c1d5811e8bff 0x83c18d468d80be 0x1c264238b7a8db7 0x255239dc039189d)))) (q (q (q (w 0x5643464753868a 0x1fe196807e8d1b 0x1dd60e38a0314ed 0x19743748c8b04d9) (w 0x1ec65c986b70d66 0x211e32a88a5081d 0xd3446589431369 0xfe4351487d88f2)) (q (w 0x1c9c697488989c6 0x22242254943920a 0x35da225c0110566 0x112c3cf4955841e) (w 0x266602d811c8897 0x442e48a090ed9 0x18dc6a48010944f 0x1dc2523c4e307f2))) (q (q (w 0x289c52385751412 0x442e485bf0896 0x210c4508c7a8897 0x208c3b687c705e6) (w 0x112e22587a09143 0x1552513c50909a9 0xd445574a47833e 0x11e41ab8b6094ab)) (q (w 0x2b365af839494bb 0x11e44288a0b1665 0x331c35782f505de 0xbbe2ba8b9307d2) (w 0x1e6a1f4cd1518f5 0xc9c36a444b8896 0x214465d8b330dab 0x1abc2f78c970566))))) (q (q (q (q (w 0x2d7e06682b30d6e 0x154e0dc85530969 0x1abc42882b30b25 0x31e25b0c3f91726) (w 0x295c5c94b67968a 0x1ba45b34a5787f2 0x1acc2ac85770322 0x2e4c5b08a5712fe)) (q (w 0x30411783f906a2 0x2d864768d2a94af 0x92c55f82f1171d 0x17bc4288bef04da) (w 0xacc35b86af0cba 0x17bc42e4b67845e 0x17bc695485d8ce6 0x2f925b7c6b70d5e))) (q (q (w 0x197c126848f148a 0x1a5c67586e9132a 0x11e423b88ed0cc6 0x1c4432a86590cb6) (w 0xfe42ba82f304da 0x21ba331c22f0566 0x2e3e3278a45920a 0x67c60a4ba19086)) (q (w 0xbba5dfc4911773 0xbbe3b58cc708ee 0x3b42ba8b5f1ae9 0x1d64008879307f2) (w 0x198c3c74b5f889a 0x3b424a801116be 0x2f16226877096bf 0xacc5af89f5019a)))) (q (q (q (w 0x28243ae4b5f8022 0x2d7e2248b5e97f7 0x10843b68a4705dd 0x441fc8a090aea) (w 0x197c4cd42ef8f26 0x19cc4288ceb0e66 0x131437686e50dd2 0x11e423b8d1f007a)) (q (w 0x1dac2858351198e 0x10840668d3d148e 0x15d41308011048a 0x266e15989f48ddb) (w 0xbbc3c980110dda 0x16fc224844d0f46 0x198c5fd42ef8b92 0x1a5435c4663892a))) (q (q (w 0x32bc07d885d17ca 0x3043d2822f05e6 0x15d4159824507f2 0x1cdc33589d28d2b) (w 0x93442e88ed0e52 0x8bc17980fb01f2 0x1a543c785750566 0x125422688a10cc6)) (q (w 0x2e82331c0110566 0x1f2c2268771019a 0xacc5af82ef0cc6 0x17242df844b0022) (w 0x31941ca42ef8f42 0x28b42bb8be50d0a 0xce41968cbf0632 0x264c41a431987f2))))))) (q (q (q (q (q (q (w 0x30943d1844b934e 0x1f2a331c4210f32 0x206234ac7c31236 0x1a5405189f50632) (w 0x112a18cc2b307f2 0x16f4331444b88e6 0x1a5607680110566 0x222435cc44f0f25)) (q (w 0x44159879b0f3e 0x1a5617786950ddb 0x1042331c2b30cc5 0x1f8c45e807702ca) (w 0x15d44d38cbf0e46 0xacc1fc88091022 0x7d454041658022 0x319440f88df1306))) (q (q (w 0x13bc34286e5148e 0x15d42bb8579145a 0x32fc19686a30ab2 0xce61fc83390842) (w 0xfc3918d1f13e5 0xacc1fc8311134e 0x228622787ec9113 0x59444488190672)) (q (w 0x4415982610cc6 0x12642c84165821e 0x23b442886970496 0x1dc65f87e28673) (w 0x24bc105818b036e 0xce43358655062a 0x2044117857505e6 0xacc1fc87c11012)))) (q (q (q (w 0x269c6a6888880ef 0xc6445084730896 0x1dc08780110566 0x1a54177801102ca) (w 0x9fc2d9885e80ef 0x2d0a0b2c19f1786 0x16f4376431982be 0x2db453c407780ee)) (q (w 0xbbe17787988673 0x4424cca090eb1 0xacc444844a8cc7 0x1a560b58b748897) (w 0x3a03bc0770cc5 0x344514466380a6 0x22261fc89aa8ddb 0x34ba03bc0770f41))) (q (q (w 0x5fc4288a2d0daa 0x1e4c6ba800f0d5e 0x3b422781030202 0x28243ac83f90566) (w 0x40c5df879c8dab 0x1bc4ac48a1889e 0x12c4257800f075a 0x246e575856d047e)) (q (w 0x138426186e31a5d 0xc9c25884b50916 0x1e4c1f283511376 0x5e4159879d0f3e) (w 0x246c13e818b18ea 0x16f463a816502f2 0x1dc36a844f0f46 0xbbc50482610896))))) (q (q (q (q (w 0x4450487590022 0x6d40fc81a68dab 0x112c3e546e38372 0xf442e87368897) (w 0x24b468282f3173e 0xacc4fa80c1045e 0x112e504844b0f46 0x2d845b786850ca5)) (q (w 0x1e741f28a5701f6 0x304117879f0f26 0x194e00882b313ea 0x195442ec18b04dd) (w 0xfc41a58b61137e 0xacc24a8b670856 0x13a4639491b845e 0x1b1438084810a8a))) (q (q (w 0x246c07d8b6113de 0x14243cf879307ca 0x304069865316b6 0x113c3c7822f13ea) (w 0x12541fc844b0b7a 0x28243ac80110566 0x1dc00886d505de 0x17343c840778f42)) (q (w 0x112e03b879905df 0x6fa097c32d025d 0x13c20dfc26f03e6 0x1dc3c846539596) (w 0xf9437b88268dab 0x276112809c8def 0x27248dc5cb0f3d 0x1dec007874500de)))) (q (q (q (w 0x2760818101089e 0x15d460685370b1d 0x214439a809d0ee2 0x5341ea83e507d6) (w 0x224c06886af132a 0x3094502883511f2 0x2761fc842101da 0x34ca3a2c5c108c9)) (q (w 0x1daa496c12b089e 0x1dc452385751352 0xf941f58735125a 0x224c05b8995029a) (w 0x1d14502883511f2 0x25662e083f90842 0x1bdc4c9ca470f39 0x18da4d5c3f90842))) (q (q (w 0xfe42ba8c0d0a6e 0x17044d586b89377 0x30824d5c44b0daa 0x33ac20880c101a6) (w 0x125c397803f114a 0x142c4d48cc71986 0x1dc452385750ed6 0x2744ac87451356)) (q (w 0x441fc84211236 0x27622586d50b82 0x2fbc0b08621121d 0xbe417b86af07d6) (w 0x1c4441a88f91126 0x21cc2848c0c892f 0xedc3e186c316b6 0xdbc051812f1972)))))) (q (q (q (q (q (w 0x3082097c47d07f2 0x1b1427484e3114a 0x12021dbc48110aa 0x229443986c51376) (w 0x18861fc84110d42 0x17043d1812f0d71 0x4be22586d50b96 0x22bc23983f9092d)) (q (w 0x142c5f84497845e 0xfac0b08a1d17be 0x187c1db847307f2 0x3ec5f285d50d02) (w 0x22bc06080d3092e 0x28c2ba84730c42 0x4bc3ae8771045e 0x441fc809d0f3e))) (q (q (w 0x172c2e0844b00ee 0xf1203bc7a10daa 0x331c1a888270ab2 0x4be2858473013b) (w 0x121a0b0c4730c41 0x1e8a1dbc15b07d6 0x1e84066879f02c2 0x1b542e085cb00ee)) (q (w 0x305a03bc44b0022 0x2e7a18fc8d7063e 0x24ca1e2c9a710ea 0x112e0ac805f0426) (w 0x20d224bc44d0eb1 0xe3c0db461f81da 0x1e62310c19f0d5a 0xd2c5134497892e)))) (q (q (q (w 0x25e04b872c8dab 0x32021c3c017070d 0x175442488730c56 0x23cc127832f0c92) (w 0x2812388c2f3045e 0x271442f474588e6 0xc6a449c279047a 0x30c2499c15f0426)) (q (w 0x320462787330e0a 0x175431582f31346 0x93c15781728e67 0x2d432a4959849a) (w 0x88410d81c6816b 0x211e1fc88469357 0x24ca4ddcb911069 0x22761f5815f113a))) (q (q (w 0xdf42d784bd1901 0x268c315884510e6 0x1a840b7865d0baa 0xfe420988f30d56) (w 0x341407c80fb05e6 0x5740668b20938b 0x6441ac897e93a7 0x28161098b4093e7)) (q (w 0xb12513c2ed1a45 0x1d40dc42c583a2 0x2b2e2e2879894af 0x16ec2324b4180ee) (w 0x1e7a232c0771682 0x2d7e03b8b438b86 0x2d8624a83f91aa5 0x4bc3cd88a10255))))) (q (q (q (q (w 0x1e4c5b0807302c6 0x108422787730e7a 0x4406880b707f2 0x1b0c4eb86af114a) (w 0x119441a8b5f108a 0x2d863ac878f1682 0x1f642278cb90f99 0x21143618b610ebe)) (q (w 0x1dc2e185c7106a 0x264a5b0c4651682 0x264e2108793025e 0x3b45b3c3f9089e) (w 0x291c3d24b6d8f1e 0x1cd46778b6d0ed6 0x109c35989950dd2 0x1e7c68f803f007a))) (q (q (w 0x16ec12283f90842 0x11945a080770b86 0x1e965b080ed0022 0x4bc19688a10f35) (w 0x264c1fc84210f26 0x1e3c3ac83f9089e 0x2d0403b85bb16be 0x20d435788a50826)) (q (w 0x1e963d283f908ca 0x2d0403b85bb16cd 0x170c3cf878f0eb2 0x1e8c3d280ed00ee) (w 0x1e423d2c0770b76 0x20d435b865d175a 0x1e9423280770b8e 0x306c42348a18022)))) (q (q (q (w 0x4bc5b587330caa 0x18411783f907ca 0x3ec07c85d10be6 0x2d04232889d1142) (w 0x4406987a505e6 0x34e407680b7125a 0xbcc2328b5f113a 0x22840088b410dda)) (q (w 0xabc62e45f38f4a 0x8bc4e28ba9012e 0x2d7c5a0812f0e22 0x3ec2f9846501f2) (w 0xfe400887a51142 0xcbc05a8732812f 0xfe41f2812f012e 0x3e407d84651682))) (q (q (w 0x2d7c00887a51142 0x1d6422787930be6 0x197465881b4812f 0x104c47986ab02d6) (w 0x171c04b8790816b 0x1b14240409780ee 0x16ec04b87a2825f 0xbac553409780ee)) (q (w 0x11944e980968be7 0x1e4204bc0111682 0x1dc04b84658b8e 0x25e285809c80ef) (w 0x276239832d1389 0x1bb62a28a2f0909 0x1e62399c06918d1 0x11243c947a5889a))))))))) (q (q (q (q (q (q (q (q (w 0x22862dd8810908f 0x25fa496c0fb13e5 0x1344267818b0696 0x10a40768a7a9327) (w 0x2716422890710e6 0x9f23a6c74d0901 0x62c4df49f38152 0x14240444a2f8696)) (q (w 0x2d0626d879e94f7 0x2d7e19e81870961 0x1cd4240853b0b51 0x2d8642289950d86) (w 0x134246bc8d7036d 0x5fc5d34b678a52 0x21cc6774b6b867a 0x35ec2694b6d920e))) (q (q (w 0x2e4628185a496df 0x2e8646c8d791085 0x2d9a5d4ca4104a5 0x3a5b3c1c71406) (w 0x5443c04b1f963e 0x1b560c586d497e3 0x24bc284818b09a9 0x25bc3d485af0696)) (q (w 0x1a8432e884510e6 0x1ea617984730d56 0x1192529ca5316e9 0x1f124e9c47313a6) (w 0x2fee284850b16b6 0x32a25fec20f1a69 0x22ec1264c098a1a 0x2aaa45dc22f05e6)))) (q (q (q (w 0x8dc5fb402d805a 0x2f2e26e8bca9557 0x1bfa1b0c07506c1 0xffc63146ff89ae) (w 0x304626d8cc697ef 0x25a002c0050465 0xbdc453409789b6 0x229e26b8a528467)) (q (w 0x3082529c4dd167d 0xb844714b3f8e36 0xe446078502982b 0x8e40e383ad068e) (w 0x12ac56b800903ca 0x15a42d2856f083e 0x39c12f846104b2 0x13644c444ab85c2))) (q (q (w 0x2b5e1758ca49313 0x31fa607ca290ef5 0x181423b88490bfe 0x218422c83bd0666) (w 0xbcc0a888650e32 0x2294664445981ee 0x2054563880c8bff 0x218622787708e33)) (q (w 0x274c3cc48658fda 0x1d624e9c5c50f1a 0x274c3c98ac7889e 0x290c08649d3946e) (w 0x267e6af899f182a 0x20440ae8c251625 0x17142dd83f90842 0x14ec0084c1988ca))))) (q (q (q (q (w 0x1b0c39a84850b5e 0xbac41a8845132a 0x67c6af827901da 0x14ee2398245046e) (w 0x3c03482dd1485 0x306e1708c151062 0x12d259dcb3b08c9 0x5f42d08c218722)) (q (w 0x1e6261acd4b05ba 0x2cee2e28c191676 0x28a43b5899f0ead 0x4461a876909ae) (w 0x162c3ae8c530eda 0x16ec1228421081a 0x306626b8010933f 0x16ec432844f133d))) (q (q (w 0x1d846878c0e933f 0x221c432899f0f76 0x274c23285bb1676 0x3dc0ae8a1090cb) (w 0x1714408886507f2 0x1fb443084650b76 0x1b043c0499f8b76 0x202426b880b08b2)) (q (w 0x20341228011081a 0x116607b84651a0a 0xb74034807104e9 0x16ec2e285c308b2) (w 0x3dc2328d0504c2 0x9d42e287e284eb 0x9d623280f71a0a 0x170c22cc44f0ed9)))) (q (q (q (w 0x1a4038814e9677 0x1d5a038c2dd179e 0x135c514876b0d82 0x91420687690022) (w 0x1c42dd844f0a66 0x119423e85bb1676 0x1f9c26b87e880e3 0x1f9438386010b86)) (q (w 0x9140088421181e 0x119403887610186 0x21944cf8275110e 0xde403b407193a6) (w 0x53e26e80768187 0x40c5df42759046 0x17c0904379948e 0xdbc370486582b2))) (q (q (w 0x11cc30f46e1821e 0x206c3e3880d148e 0x1a8442285c30b8a 0x108466484d909ba) (w 0x1e7230fc5a707f2 0x10841b785a706f2 0x11443cd8b4309b6 0x10341b7861f0842)) (q (w 0x187e03b85c50f1e 0x2744cfc5c31019 0x119430f84dd12fa 0x1b645d3409d80ee) (w 0x256236cc3f90f52 0x2d419785d10c46 0x5ac36c8c47171e 0x227407d80f90e22)))))) (q (q (q (q (q (w 0xbcc1fc822f1376 0x1b663cd878d08e6 0xc9c1a280290169 0x12442068ba712f2) (w 0x26d423b8c78816b 0x21141e08aa107e2 0x93c1b986491092 0x8bc05a816b11e6)) (q (w 0x1b6440487af1016 0xdbc1fc8b4309b6 0x119430f82f30dc2 0x1dc0388a37013a) (w 0x170c13a409d8b8a 0xb3c09484a8816b 0x2062094c2dd02fa 0xdd424040b5816a))) (q (q (w 0x2294362847312de 0xfe466486a1108a 0x4a405a84dd133e 0x16ec206842106de) (w 0xdbc094879b00ee 0x2742e2840d0842 0x142c61b407180e2 0x1374008409d8a22)) (q (w 0xb3e57a84c284eb 0x1d5a1a2c1510235 0x25fa1e0c15702ba 0x12a607b8b630ac2) (w 0x36343788aab1031 0x43c3f688231a22 0x187e687830d04c2 0x10a442286c31191)))) (q (q (q (w 0x108461285c30c3e 0x29bc0768d0f07f2 0x187e05b8465061a 0x57c1f585f11265) (w 0x12442938b308be3 0x1b6652487608a4f 0x212442286090ca1 0x2c92328c6690cda)) (q (w 0x1b86179851715fa 0x26aa07ec35901f9 0x1c4613c81b7047a 0x113c3d4cd2500e1) (w 0x23ce2dd87ec9193 0x1ea421083790f1d 0x1e7451b85a71192 0x170c3cf84dd0f36))) (q (q (w 0x274c2e18b4113a6 0x1cc39e437980ee 0x22740768d390256 0x1e6417984731a0a) (w 0x11942e1879f01a2 0x28dc1bc8071016e 0x4ae2e2878d0f52 0xde63b88c230f95)) (q (w 0x1f1c3b688ff1495 0x1d43a747a9816e 0x6dc4eb88c30a76 0x7ec361873517c6) (w 0x9e4422899505d6 0x3b40cb84730852 0x23fc537895b1b02 0x2dc1fc88e9046e))))) (q (q (q (q (w 0x16ec232830d00e2 0x30643e1453b8256 0x306c12f87c502fa 0x1ea429d898d05c2) (w 0x108422883790b86 0x91403880b7081a 0x207a1bcc12b0b76 0x5f4521881909ae)) (q (w 0x44418825f001e 0x362c41182e1182a 0x91403880b7081a 0x203229dc12b0b76) (w 0x16ba3a7c76d150a 0x287443980fb013a 0x2e240ab86c311f2 0x30543ab80cf01f7))) (q (q (w 0x11cc17983f9013e 0x3a04fc465150a 0x5ec04f817d163a 0x1034542876b0c6a) (w 0x11942dd8071016e 0x2e2c360409f8256 0x27c6c0880b05c2 0x1d3c03880b7081a)) (q (w 0x170c09585bb0a76 0x1da204fc46506f2 0x307a360c809150a 0x2d4436882dd067a) (w 0x1b0426b8272867b 0x14ec3a7809f067a 0x1c405b82450b86 0x27e1bc812b08ca)))) (q (q (q (w 0x1d843f18a8511e5 0x27e2328379013e 0x103404f836f08a1 0x2fc07d409f8842) (w 0x18d4300877b019e 0x170c3f484d70fce 0x11cc3f287bb05e6 0x23cc094861f0022)) (q (w 0x10842dd844f0fc6 0x2dc12283f9081a 0x27c232812b00e2 0x1f1c30f880c817f) (w 0x1e6c2e1807709ba 0xdbc094809f00e2 0x16ec05f840d0842 0x136400840718256))) (q (q (w 0x206c30087068023 0x2d42e1830d0e32 0x1034210836f0252 0x9ca07dc4650b76) (w 0x9143cd80fb09ba 0x1034210836f0252 0x27e095809f017e 0x27c48880111029)) (q (w 0x1c4179824507f2 0xdbc09480b50b86 0x119405f840d0842 0x2022008c12b0b76) (w 0x170c008880d04ea 0x91420684210252 0x171405f836f0256 0x84410783c28023))))))) (q (q (q (q (q (q (w 0x27e4ad88d480e3 0x16ba05ac4731ac5 0x15b4284828105d6 0xd2c07684d309aa) (w 0x2114439896f0852 0x38457640bf88e6 0x2f4463e8c6e81f7 0x224a094c1c50a4a)) (q (w 0x35ca095c19f1202 0x1b3c2414273840a 0xcf6568845c84eb 0x12121bcc5c51011) (w 0x20b408d452d8a5a 0xc6a300c4850a77 0x187e674831717fa 0x3b408d860f04e9))) (q (q (w 0x16ec3fd8d5f08e6 0x1fc43e785c302ba 0x5942aa46358022 0x108407686c1833e) (w 0x111438a87ec8da3 0x223c2c585bb0762 0x183c367848308e6 0x11843a886d10236)) (q (w 0x14435646d18b16 0x7940c447079772 0x1e420f2c1b1004e 0x46c3068671194a) (w 0x1c645f187908e33 0x9e417581e50416 0x159c2b684910b4a 0x1b0422280ed0e0e)))) (q (q (q (w 0x18d4368819f0842 0x1b460fd81c683cb 0x7742b682790522 0x1b0422281b10e0e) (w 0x94c0b5874f833e 0x18d421081e50542 0x11cc41e80be83cb 0x57413c888f05d6)) (q (w 0x3b4383811b0ada 0x67c21086c1088a 0x1924327860d10e6 0x1e6431a858b03ca) (w 0xf94239860083cb 0x15543d587b701da 0x170c0ae85bb0f66 0x10840f287a70f5e))) (q (q (w 0x23020f2c19f0022 0x135442288730a12 0xb44242834b0d86 0x11cc13a455588e6) (w 0x7960f2878e84eb 0x792300c36b09a9 0x33a20f2c5c70b8a 0x217c4ee46358422)) (q (w 0x16a4175850909aa 0x11cc05f855b107a 0x315a05fc873108a 0xad4487427384e6) (w 0x18d418e42b5854a 0x2f2c1c04635862e 0x1ea621486ef07fe 0x187c31a81bb1a69))))) (q (q (q (q (w 0x1d6230fc5df0377 0x100462741e583ca 0x4b436a88c08c6b 0x2e143cc46d59922) (w 0xbe431a47ab81ee 0x21145f3812d0852 0xf74243463581ee 0x94c0e5831c8f67)) (q (w 0x17143d54253855e 0x32f42a447ab83ca 0x256454b851f061e 0x10b41ff8471049a) (w 0x654000804116f6 0xec437e86250c5a 0x9bc2c583c313d2 0xbb407b8bad045e))) (q (q (w 0x5741298c7b05e2 0x1c1433885c50f32 0x18344768849108a 0x1eac30386050c16) (w 0x1b52000c1e5096e 0x11cc07b884510e6 0x171c000879084a7 0x94c2dd87b68003)) (q (w 0x1e9c3d78b850c0a 0x3dc00085c70b8a 0x84445d400183ca 0x43ac41e5855e) (w 0xec6020842c8003 0x27a42ef862d0009 0x147e19f839c800b 0x1ea22a4c19f017d)))) (q (q (q (w 0x19a43358845107e 0x18d40208c908c17 0x11cc07b8845025a 0x4b41d886348dab) (w 0x1e021d8c84501ee 0x187a31ac7770a92 0x11144f5860b06a6 0xefc0ae84d50f86)) (q (w 0x1f1c1a5850917f6 0x152421688c10f72 0x21142e38acb08e6 0x1b043c743bf90e6) (w 0x32421083bf01da 0x1d3c5c643bf8176 0x128425284e102d6 0x30fc1bc832709ba))) (q (q (w 0x1c1c2b3848b0922 0x203436084450fc6 0x182e2e287c10f02 0x9e45e0800b1885) (w 0x47c2b6849100ae 0x1b04222815d0e0e 0x169c2108791033e 0x11143dd461f8b8e)) (q (w 0x57424283e50e9f 0x187a3d3c7b90f8e 0x11cc3d386c101da 0x181436186d70c16) (w 0x31405b8421077e 0x23121dfc5c70002 0x1d4431a860b88e6 0xefa230c4610f02)))))) (q (q (q (q (q (w 0x3142e284610b86 0x2b5a1dfc5c70002 0x1d1c0db87110416 0x1b0c08f89d700ae) (w 0x11cc0ae86690c0a 0x312c3f880bf01da 0x1f3c2e2819f0d82 0x162c21083bf0f7a)) (q (w 0x121205fc5c70022 0x1b0c2e383e51466 0xefe23984b70daa 0x2eb40ae865d04e9) (w 0x3dc06483bf0fb2 0x253c48a42758b8e 0x11cc1798bad170e 0x171c13a8882877f))) (q (q (w 0x2b2c07b83bf0022 0x1e342e180bf0002 0x1d64000c5bb0f46 0x9d62008c94817f) (w 0x1b321dfc1011ab5 0x3142f344618386 0x179e11780f702a6 0x9e413d818b0bf9)) (q (w 0x187e5d481208bfb 0xe2231ac607023d 0x157c16745d78bae 0x134a167c97f04de) (w 0x158c16746cd90ba 0x254a167c0f70952 0xb9c63d44a987fe 0x1b561a8880a85cf)))) (q (q (q (w 0x1f643e684db0fad 0x1e140a9876a8e23 0x1ea60a987728f4f 0x1dca3d5c20b0135) (w 0x2f5412a47af82ae 0x26a42ad89c484ab 0x30442ad80968f6f 0x20b60d28278812f)) (q (w 0xc7418b8211144d 0x21761578632907b 0x146e2d481f70a35 0x20f415a82f10db5) (w 0x3e467a48938cbe 0x227601c89ee81f3 0x2a0432281f50df1 0xad441e46f99312))) (q (q (w 0xe0c00c833a9187 0x1094366433b8712 0x2ec2f144258696 0x19fc31746cd8192) (w 0x157c21184be8cff 0x1ede43987b68847 0xbf646b82fd182d 0x2732464c05d15c9)) (q (w 0x2e446148d78802 0x32ca47fc151068a 0x131209cc3510272 0x9a6483893704d2) (w 0x177a488c17d0f19 0x1ac205cc0b90ba6 0x25c3ec45d38416 0x245623987d70f9a))))) (q (q (q (q (w 0x1b0c42289070271 0x18fa09cc05b00ba 0x9b2499c2170bba 0x253e2b1842315ea) (w 0x3dc4a88b871559 0xcb4582495188e6 0x24c0d7495989ba 0x20c0bd83230436)) (q (w 0x1042039c07302c6 0x33408d4083927a 0x58e50585908127 0x13c21d3c3a70101) (w 0x57c24243a5874a 0x10d4029836a89e3 0x1344269827d0a46 0xbe40c7833880a7))) (q (q (w 0x93444c85948673 0x2692126c2bf01a2 0x1e5a2cac0d111e2 0x56439e48998022) (w 0x9c03c81b691e3 0x25e61968ac892df 0x25f623a85110b5d 0x32c0908019082d)) (q (w 0x1b1445286cf0c1e 0x26ae26d8c8c933f 0x46a2f3c2bf0bcd 0xb3a00ac11f002a) (w 0x30e24ddc19106b2 0x178a4e2c2b7054e 0x21243048aa3002a 0x12124e6c6690cda)))) (q (q (q (w 0x1814361811f0116 0x47a045c0f717ce 0x2a8c1388015113a 0xf8c367865d0c1e) (w 0xf0c0458471072a 0xadc153820d13d2 0x3dc5bb83170636 0xf8c01c89528117)) (q (w 0x9c42388015023e 0x2f9c30488b71546 0x19a433686711092 0x22e07b8b770116) (w 0x83655e8abf13d1 0xd0a1f1c491099d 0x1c6a44ec18714ce 0x105c20880370032))) (q (q (w 0x30f24a9c11b0242 0x1ef24e9c2f30aea 0x25a4ebc7bf0022 0x15e456e49dd88e6) (w 0x18ee1a8863a93d7 0x14c2514c0a90219 0xb9a1d4c3970752 0x2bac10042e7845e)) (q (w 0x8061df819f036a 0x23b4422887b1725 0x3141a286070c0a 0x21ee16988d48a63) (w 0xc52521c5070aad 0xd3c1c143158566 0x33fa1ddc3bb148f 0xd542624a498182)))))))) (q (q (q (q (q (q (w 0xff420844c58322 0xdb61e3836c9497 0x142c6418b35126d 0x4cc62f493790e6) (w 0x18cc32082148267 0x2b2e5878480955b 0x1a7a321c6430429 0x1c1427a4ad185ee)) (q (w 0x2b7617c8a0a95af 0x2b9619484e91071 0x12fa085c10b0871 0x1c4a1adc4c106b6) (w 0x23745bd47138ab2 0x20f415b8a2691bb 0xdc61b884a0907b 0x2a8c136805b1531))) (q (q (w 0x182432b811f002a 0x85602f82148caf 0x2a6605e80cb0bbd 0x134c26782030a5d) (w 0x18dc38986a695d7 0xc3c32b47138822 0x2bd62ad842a861f 0xfe420789711355)) (q (w 0x156c2ac807e95fb 0x2382582c58f00ff 0xd5438d48e18206 0x2c7605d85d4961f) (w 0x2b0e2468cf71585 0x23761fc88dd1085 0x9464f3861504a1 0x279e47688511a61)))) (q (q (q (w 0x9622cac2bf0b29 0x230a2cdc5690b36 0x27c2e748c38172 0x244e0328912964b) (w 0xb4227bc4f70959 0x47a168c47107ae 0x51259ac05b007a 0x85a057c0a9015e)) (q (w 0x177c32080f500b2 0xc5c0f7890f0c66 0x10042544059863a 0x54406289b88953) (w 0xecc25a4641845e 0x11a2016c087005a 0x2bca043c3970736 0x2d3c58a446988e6))) (q (q (w 0x323c528842c95e7 0x2332528c0f7108a 0x1ad44bc48cd85e6 0x1fc6604b3b8e46) (w 0x271c2ae8b9a80ff 0x2d0637f8aae938f 0x191457d857b1351 0x103a322c67b0cea)) (q (w 0x156c46f8b4f8652 0x229443988630d3e 0x84410786c50d86 0x2a7c26d8b49090e) (w 0xf942858bb508ea 0xf9c28088648d3f 0x2d4621a8d8e8a03 0x1a3e32e86e70d1d))))) (q (q (q (q (w 0x22025b1c9e116b1 0x1c8c48386b506e2 0x28f21b8c48d0e3a 0x5fc25784b1075a) (w 0x138c26b8ac89103 0x258e4b18480947b 0x25645c4c6c51379 0x215c2ad8b129717)) (q (w 0x1cdc3478730971b 0x19141ad468f8b56 0x2c121adc90710e6 0x1af441946459676) (w 0x2cee23980f70d7b 0x27ba29dc53b090d 0x22a5c7c05d00b6 0x76c095408b82ba))) (q (q (w 0x2dae5b5800e9753 0x16b25dcc0410325 0xf5c240451b8a36 0x124463845ad88ea) (w 0x2f3e56888de977f 0x2f5611f810704f9 0x14544138cdb0701 0x24f44d24be788e6)) (q (w 0x229436785ef01a2 0x10c42dc493d8d8a 0x20fc4288ad497f7 0x2ff6102852e95ab) (w 0x2c7247bc49111ed 0x7743684b1d8192 0x6be0d786d18522 0x5ec0cf8c0112d9)))) (q (q (q (w 0x1d94062877e9803 0x55c5f947ad8f5a 0xe5c1e38a4297e7 0x2c5c10e8af10252) (w 0x111421d80890ada 0xffc5678be69487 0x1294413842d0662 0x20fc4a086e71636)) (q (w 0x1234239872f0e62 0x2b3e26c8cb506a2 0xffc5f38331070d 0x26242168b1b007a) (w 0x2b3c26c8a81104e 0x1cbc41f847306a2 0x1cc437389471282 0xdf4442403d891a))) (q (q (w 0x26264a084bd070f 0x28414382670469 0x1a642c98249003a 0xfe441a83590822) (w 0x11cc2ba8885097e 0x25043978851114a 0x92639889890dce 0x8d21c3c4b9070d)) (q (w 0x2841438267048e 0x104434c8593066a 0xfe441a8359094a 0xe1c44284bf0492) (w 0x229423985751312 0x25043978851107e 0x8d624687310dce 0x91c19a813b01a9)))))) (q (q (q (q (w 0x1a6420785930142 0x120c41a83590822 0x229444284c307f2 0x1b9c4a0872f10a2) (w 0x123439a88b70e62 0x22141fc849a8143 0x11cc2ba82350142 0xf43978851114a)) (q (w 0x109c2af8ac0807b 0x2864838845085a 0x344a06ac55f04c9 0x814140413b86ca) (w 0x23a211ac1a3149a 0x2c441742478522 0x20ba056c0ad048e 0xa5c14d88e90152))) (q (q (w 0x8dc24880ad0ae2 0x1f3c15c877c815b 0x12bc0f385888163 0x12440d181c70306) (w 0x8dc4f94247815a 0x79c12e4249848e 0x71a132c183095e 0x1344124826514ea)) (q (w 0x8dc24880ad048e 0x2d7c3268a72815b 0x4ec0074247830e 0x99425880310c9a) (w 0x2b411b84910306 0x12440d28d868493 0x91c056800f046e 0xe72123c2370922)))) (q (q (w 0x15c4201851f09ee 0xdac02882810536 0x2d4c0e38237099a 0x148c123849115be) (w 0xa5e1a1800e84cf 0xa5a133c26717b1 0x69414bc00f030e 0x91c056849109a2)) (q (w 0x99420c84b08537 0x16dc48085710306 0x14411a82811432 0x124414b81a509a6) (w 0xa6c12380ad046e 0x307 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9335092931777203462169),(2,67298455086154562374450886160095952900),(3,220453289377796),(5,117657945956485),(6,954848893111279751),(8,16979255381),(10,1261025489527685125),(17,515044718053547161499015979150),(19,11812520069),(22,8449383495065305981060),(25,71335072983978957992427717),(29,103374594950219900188172295),(30,948300458099523999769880616984),(38,1035941177416278159),(39,104465887043719),(41,72846304045466940819783846),(44,3568500366626807825299474953578387378423349252),(53,62870046267194771252543621),(56,1842034374364053553),(57,815237854485684357),(59,6980034645),(63,37782916828106975261376585),(65,12545173125540996358164),(67,1135030266232430748),(68,130857387704417),(69,309514329482496960372060397585),(73,10330559516384881221654),(75,4685981958111276752969),(78,314470926228392185669124931588),(79,139100369043604),(80,1022627332334852472087108960310),(81,38388006895679902000422967),(82,1270064574820999191),(83,1531270604228059155),(86,1040457420286369939),(87,6936696433976968110220),(88,7822284264151601283133),(89,100067639189659),(90,129661980063560699528552469),(92,1002816059321899812604786917382),(95,1139537711398584407),(97,391859901724942345),(106,257522056610770156716539805716),(107,314474553079800153585719427120),(111,10330415389651463372805),(124,1787976884513071108),(125,99517480542361),(126,255041944849045820856086970372),(133,549710364954037452123342520454),(139,562996688168853533),(148,72846303991427044967047340),(149,140203236188332),(150,15237433991081509568534),(151,228704928907344),(153,2292184663456931848695686485114912),(154,119859250946199),(156,7159948112750666827519010422333449),(157,1040455772226904199),(164,1139536614974464181),(165,1400667318371532822),(167,508962289069236297),(176,38388006967742993730805780),(177,7707625171273862973942379900780590),(178,140203236188310),(179,7121298999746992775313),(192,38386973832963681350451225),(193,1080990919531356341),(194,1062975419295572101),(201,2140065532221906542598),(212,1974336),(213,17113776240),(215,860291443818004616),(221,122113314269304000203890720),(223,6287858957367055425590093871939606),(225,139650863194285),(234,11363685274753373192237),(235,32945590042491546430193692),(242,38387564029689350561570836),(256,127005875273881),(259,131957436235919),(262,119697677108564912152887328),(266,752689609143123117229390110729),(271,106115020202120),(281,4685968444562810036279),(292,8523427202928995639469),(294,37783433354946639397535773),(296,4612068857384620294164),(297,124830113842983000930181145),(298,1139514613868953628),(307,596759340776702470624214704309),(308,1022571721747150195295640870967),(309,1396149423549374502),(313,9372026980363983642807),(314,1540282755446136851),(321,9408879908622603362452),(324,19042574141505591390339090),(326,155039394127890),(327,126035017979635242799349786),(330,3579028674007997480992),(331,8449626716384896630918),(333,1071983720276615349),(334,127007083331719),(335,124258908332187),(346,1819489987679600669),(353,19345063877848428137775132),(354,37479061866046405432614940),(355,37478951172067865758367772),(357,106115557081245),(359,31435871731111196889497625),(360,29319661214948090383171606),(361,106115557138606),(363,14093884496541143916583),(364,25692699076967891776733192),(365,7464206540028528018035522840608772),(366,139103590326408),(367,3481929),(369,139103053660317),(371,26296424243129542303227924),(375,1843264),(381,208915598377019),(382,106115154362504),(383,106115691372716),(384,106115690905654),(387,139650863194294),(389,314474553079809160784839688240),(391,573047636418829579376352487914780703793174),(392,38388006895679902000398401),(394,11806479192865823432752),(396,4169450606599229415441),(399,106115154452646),(401,815247201072816281),(411,14315051745353585434628),(412,314473646274736963223181254703),(413,6653432566578965862614287772098630),(414,520009945263176619357478466196269366083616),(418,10330469431197724491796),(429,4605276765716546278507565233328279688766390344),(431,54504960150234700186573878032471719961),(432,1040445326866546833),(438,1035942826683719814),(440,943343559380464322689574248521),(444,139103522553952),(445,2535556245424471096730552237522982),(446,12618144956902162473030),(448,217709342736460),(454,8707894637619850805385),(457,345766766479607486366345377045482415652996),(458,224306412503116),(466,13429734148748914237484),(467,9887945740058032709636),(468,628946386445504104474898464942),(469,1265547233580154912),(472,1022576859608056048777141886980),(475,1585329197751148561),(477,886464203882927368394676707396),(479,127005875183763),(480,702645111263600673),(481,224854020571180),(482,38388006895679900658139191),(484,1144046262788169902),(485,122608969900183),(497,130857387729094),(500,26297272802364132197343252),(503,119687788577355255106830352),(504,12617964804669790674951),(517,132502896558213),(522,7707625167042290613441295746039828),(529,108202919607636519708975187),(530,767592648161374726387134816306),(539,37783433354953239218593817),(549,34154847921514998585786385),(555,1720444885033402462),(556,131954885132312),(558,7748194942241286616875219410231340),(559,9335079443514820132892),(560,9372026958920956649616),(561,4686022487209387999264),(562,2072640),(564,4686035998007800332320),(573,4649007398023202455628),(583,222108194734179),(587,786456),(588,684615868541837365),(595,107598382897339361951031332),(596,3210107310480587538436),(597,139102516584605),(601,108203546882508916916019270),(610,108202919607636518232317959),(613,19647332212727234408218646),(632,12986944728737795022865),(633,37480832969667857997201445),(634,61147003104704681136616215439278194764),(639,99517815898244),(640,29319144643041088724172817),(653,945896811412547764048678862926),(656,140203907670242),(659,140203236565199),(662,279807698175895012607363776544),(664,255041944922882352690147565590),(669,3579028655863706599444),(676,15238051037011849781335),(681,1085493417432350856),(682,571978473257269585834351525910),(690,1927607717301207090),(703,106115557154997),(704,1139534965237235890),(706,9408969986663605567636),(707,1017933926738911410),(708,103366375415972),(714,4612068869479248314397),(716,3579028655863706583048),(717,139105066721428),(719,127005338402961),(726,1585336894332985417),(728,1148549311787319474),(744,213856219611140),(745,53497365864910494728634388),(746,216055242866692),(747,257515709381291294091886379016),(748,34155954870289456265691158),(749,38388006841633956350369812),(750,213858904293420),(751,222652312633348),(752,1126024165952250003),(753,224851335888900),(754,1135033015346831496),(755,37782510923150869070585881),(756,1031448573240713380),(757,2695449),(758,187475122028604),(759,3547445),(760,508960088569397265),(761,57730893796494111924289556),(763,3318025),(765,15089778950056423038980),(766,470472529852196690280275697737),(767,15385039467770878173204),(768,71939609626716073085943942),(769,3318039),(772,3449113),(773,1855552871975280672),(774,3514649),(775,3547417),(778,562996686692442132),(779,3350811),(780,210474592166844174227206209548),(781,3514653),(782,3547421),(783,18135842811238431282331656),(784,1040455772226904240),(786,3252517),(788,3350821),(790,3252519),(792,3350823),(793,216057927548972),(794,1873515038850072584),(795,4612235516961259929620),(796,213861052039244),(797,279805582297442755326731616278),(798,209462670016580),(800,19647332235249081842376729),(801,15089724909611687182352),(802,37782916828108075846770761),(803,220458121805900),(805,1878069768117198868),(806,8449626715836416032917),(808,97019507005258390101475335),(809,33853944789819433645621292),(811,8539075201123468467066562584715286),(814,3547447),(815,222657145061452),(816,126452293746752),(817,896316943107244164),(818,118209782145156),(819,31133566489239492302766102),(825,3547457),(826,3252551),(827,4612172460518827065376),(828,178676679950412),(830,3252585),(831,2679079),(835,3023177),(836,406085441049237386496783466528),(837,2941257),(838,34154847921516098097430545),(839,314473646274736963220564008998),(840,76169411045732989051043988),(841,37783101282034713646039072),(842,13134824936549372452965),(843,1878068121400131634),(844,1896082519909613618),(845,33853243727977340482420752),(847,2576145825246059546056533880586272),(849,37782916814587380084842556),(850,226505905651792),(852,314474553079768617940953825316),(854,127008761233591),(856,19647258394216945212899348),(858,3449189),(860,1253448),(861,15200626082875104337956),(862,38388006882169101574660118),(863,2089056),(864,127007955804310),(869,1032288),(870,1842001386330562566),(872,12819341489),(873,1148518522240204950),(874,8486511133005321936967),(876,7379400274594278998037),(877,11806425149670294937632),(878,3481957),(879,9298190461722586292405),(880,38387195225417763256680495),(881,1035927980860309638),(883,3449191),(884,3481959),(886,279807698323500492044639010848),(887,119998505593084561550655492),(888,279804977834492412866719129629),(891,34155954870293305093668937),(892,59485508672314747789346716269643661385),(893,9371972920119111884869),(895,108505778346419773397311553),(898,3481969),(899,8523413693230766022807),(900,2109586025132282222282367259844616),(901,1860053722890649650),(902,100617461858437),(903,100616522317956),(904,8855473093258928529472),(905,309517654655852341341196681236),(906,12987016787980630630425),(907,103366241173637),(908,475398293824324135834712457236),(909,3136320334185749331972),(911,29319661241973535297241117),(912,1531270607113789465),(917,106389641590200916993515552),(918,99136086640987943144554504),(921,13490077833),(925,3763342978061292347396),(927,127006949040254),(929,810733700538114069),(930,4685909891720541290516),(934,30528956037004786034933833),(935,117110202761270),(936,864776896871931929),(937,623994323798635252136325742724),(941,810733705034899477),(954,1085494518957424812),(978,1253472),(979,8486204919017993150497),(980,85768416796697),(981,7674566190327676338225),(982,7896017197252722999317),(983,85768417058849),(984,2231322579062905063612209149960214),(985,1585320400316342304),(986,314474553079782138635239276582),(987,1022593785491953435013056020567),(1043,12618036868861838114889),(1044,12618036870511105556559),(1045,1855536379099062297),(1046,1040435979809603719),(1047,104465887043734),(1048,103366241001605),(1049,1720444885033271358),(1050,1540282755446382614),(1051,6383316631413488566420),(1052,14021056788619290386500),(1053,4612194980716322824228),(1054,1000352270420351393376105848864),(1055,3416421),(1056,279807698323500494243930701892),(1057,11363577188362450542617),(1058,3383639),(1059,1843272),(1060,3383607),(1061,1585320401456832537),(1062,1265545583842967574),(1063,25691961310803128658108438),(1064,3416445),(1065,37783101264009320020279328),(1066,4612235516962065334352),(1067,4612235516962065334304),(1068,37783433323428041827393568),(1069,1747451633954234372),(1070,14499433609450484047918),(1071,130857387319462),(1072,139651466641432),(1073,14093884496544566927422),(1074,10330505479785952739345),(1075,13023973324872827199510),(1076,38388006882169101775986713),(1077,1540282755446104086),(1078,1396149973036736534),(1079,186922815889428),(1080,99516071190662),(1081,3383679),(1082,3137917),(1083,37783433377478385121165392),(1084,11363464594523139842073),(1085,106115020210324),(1086,314474552120465865215484370999),(1087,8322285632),(1088,1135039062862479493),(1089,105558754000960),(1090,5637734424),(1091,6443040792),(1092,3800484194429417726025),(1093,3121473),(1094,17113776192),(1095,8456732736),(1096,105015844151461),(1097,6490650874821122007319212233850909),(1098,3137889),(1099,1724931989905735712),(1100,16980295765),(1101,15200626076827186176032),(1102,1031441424804118661),(1103,31133566520765789206003734),(1104,139103254331488),(1105,881516070503235676836121051156),(1106,3416405),(1107,34156213174254881670037540),(1108,228704928792608),(1109,27203967239144241109311494),(1110,3800421139085892173844),(1111,562996686222671901),(1112,3579091736498885148704),(1113,1860056472475123774),(1114,1589840494832894014),(1115,3514721),(1116,19647332235247982129479712),(1117,38385793119740276307787796),(1118,3449173),(1119,25692699239112873404039188),(1120,115465033918161135642271766),(1121,3568500366792677371036626714255007099146878982),(1122,226505905651744),(1123,1720444885033402430),(1124,99135754586070623149301765),(1125,14093884498192558989367),(1126,314474553079777614144219832368),(1127,208919893876844),(1128,38388006967746293205008422),(1129,127004801384580),(1130,103366241140884),(1131,1540282755445891091),(1132,11363577185613537116185),(1133,14130714927699797540944),(1134,26297272838395678129823769),(1135,3320765255823988736044),(1136,100617461899399),(1137,103366241001619),(1138,117110606307475),(1139,117110136283270),(1140,103366375415956),(1141,127008760733831),(1142,3416373),(1143,1711436586065731685),(1144,79169199546393),(1145,139101643718728),(1146,10268360776),(1147,139103724937389),(1148,3579091736498884837398),(1149,257522057164249056065618214932),(1150,130857387475127),(1151,53174799185879753336284697128371142662),(1152,140200551833772),(1153,3579051200253008281620),(1154,3514709),(1155,3383655),(1156,1720444883154198590),(1157,9335052421375286984858),(1158,126034243319974085320417305),(1159,222105241501740),(1160,15369281588),(1161,127005405356167),(1162,594280739471172763566899650624),(1163,11363577184513824161817),(1164,100615582834820),(1165,1581168),(1166,1253462),(1167,215421214167891416914290016281),(1168,4612235486722340921369),(1169,3121509),(1170,8523404684932469547160),(1171,1253460),(1172,1540278906014556182),(1173,3121463),(1174,3800421137435417001991),(1175,11437553318590417354790),(1176,1855518784765788192),(1177,4132331908230449299472),(1178,4612235510912603635741),(1179,68625107374388231244060619943562633286),(1180,69219342056131922356371588),(1181,1400688211777126460),(1182,1589817401732931613),(1183,33854018585810625662386222),(1184,3449175),(1185,1535796199658364981),(1186,1724930340168548422),(1187,3449161),(1188,257520848090832965900827885576),(1189,31435650338658765257310216),(1190,257520848090832965900962103304),(1191,2231322579063200234040884197777430),(1192,38387195238940657437827097),(1193,841883854657729426058782122004),(1194,111225861386506744799698991),(1195,15906218120),(1196,15385147569556373020745),(1197,139100905971886),(1198,108203030288100962167349295),(1199,33854018585804027250196524),(1200,229256563998780),(1201,4612235510914549940284),(1202,4612235510913610252320),(1203,11006173193),(1204,30226466255621554296102916),(1205,7708197100478707265419444872511524),(1206,100617461989524),(1207,7379490354287904686214),(1208,2793801),(1209,1855551773201834004),(1210,99517816225964),(1211,11806488200064608370720),(1212,107598382910852910686052425),(1213,11006255143),(1214,14093884491595690663998),(1215,26297162157928486757777430),(1216,99517748903997),(1217,108202919607636519910301769),(1218,1396149973036736550),(1219,2695479),(1221,15385071003414905397316),(1222,6715317487940734992405),(1223,99516339626118),(1224,210562987049040),(1225,589329282504243935254789111830),(1226,3514711),(1227,2810167),(1228,10330505457795518857223),(1229,562996687028002836),(1230,100617327837351),(1231,1589817399853654021),(1232,1531271707766267929),(1233,11437553318590417379366),(1234,1531270608053510173),(1235,208915733127228),(1236,14093884496544566927454),(1237,99136086636478846428848196),(1238,314470926191642825358326612016),(1239,1589806406750928928),(1240,8412616123095850721344),(1241,8855464076159572877366),(1242,1540282755446382662),(1243,14020088513050473963580),(1244,19647332235247982129446932),(1245,3837386685925652897799),(1246,1585329197751541792),(1247,127008962560166),(1248,4612235510914549776416),(1249,188572754493472),(1250,314474552415622775944287592494),(1251,309517653216830649460676886550),(1252,28412966863738020437475350),(1253,28412966809694825110355993),(1254,1012731970720109119572107509766),(1255,14020088513050473668653),(1256,1441249191900184608),(1257,314474553079768606944965091376),(1258,1445673074249875476),(1259,1139528367697477686),(1260,9297978754048064987190),(1261,1531279404348096585),(1262,4685981958111478079561),(1263,228712445124640),(1264,3121493),(1265,69219341839917903522734100),(1266,14021056788617746677780),(1267,1878069768117198884),(1268,217707194990636),(1269,4612240023311276949550),(1270,2140029502323630850052),(1271,218254266122244),(1272,103366375415941),(1274,562996686692458516),(1275,7084401004151520624668),(1276,19647332181193240051105812),(1277,4686035980413802307616),(1278,208919893876858),(1279,8855464086055177527368),(1280,968374535333134468),(1281,127006076666023),(1282,111225344855152483302383633),(1283,38388006841633956014825497),(1284,562996687028002841),(1285,37783101318059662709833774),(1286,314470925933311840535187865622),(1287,103915996954781),(1288,3136315805293932101652),(1289,1026930671908069381),(1290,8412616117598292582454),(1291,15385147574503101579341),(1292,1144046262788087982),(1293,2089024),(1294,4685909891720340357152),(1295,38385793097219529056239648),(1296,37783101119884784417742880),(1297,31435650338658765123092488),(1298,9371594577066536345673),(1299,1819489987813892140),(1300,963853893275656326),(1301,1787959290313760772),(1302,1878069769795043388),(1303,127008961519655),(1304,34156139369260888378179616),(1305,105559626096665),(1306,31435650338658765257605152),(1307,2072702),(1308,34155881083312061513515040),(1309,38387490413869084560539692),(1310,13134644792563942072388),(1311,34155733455309678903033876),(1312,2531609),(1313,41875570517268612627640513222744973409),(1314,235851083325460),(1315,99135754595081671299113028),(1316,1787975784867209222),(1317,186922681139219),(1319,99517749108884),(1320,124830114288837714772418585),(1321,37783101282034713645842464),(1322,108203546837467422882717769),(1323,110512731095185),(1324,1720480069539831902),(1325,13134969046789176180772),(1326,314470019275912684101796749334),(1327,8855473099851636269140),(1328,1035945576267300947),(1329,8855401035659521876039),(1330,124807187701924),(1331,124806717800596),(1332,1040432131183132807),(1333,15348186522466875359270),(1334,108202919607636519171989542),(1335,9371810781190369230996),(1336,9298023808193663434908),(1338,131403921899695),(1339,1085494518957334694),(1340,13208364209916567396390),(1341,127008760520801),(1342,3579051200253008257049),(1343,1711437685778686053),(1345,38388006850642804537008153),(1346,38386973832974677137874969),(1347,38387564200851427920691238),(1348,9298194926832661831741),(1349,9298059818841827450941),(1350,9298185943824139460677),(1351,3136252754899148914708),(1352,3136252754899148898312),(1353,881516073602648979636755275844),(1354,126037453485805520191922244),(1355,1837530776884428881),(1356,1824004580007124998),(1357,841825221755370002114601336836),(1358,4686035998008270110752),(1359,572010485097414688),(1360,1396163717401862163),(1361,1396149973036507155),(1362,1585336894333083680),(1363,38386973864499874327953428),(1364,1396161518378606614),(1365,1031424932129742981),(1366,2361444477154332344336),(1367,13208440776058035019846),(1368,1585329197751574560),(1369,106113677893648),(1370,3137817),(1371,14020097521898996146236),(1372,940910600596194861120471334972),(1373,1720444884831576111),(1374,14020966716623856967712),(1375,208915598417979),(1376,886453928013460644046087569431),(1377,886461786031288140784654999584),(1378,869298644079050780),(1379,1646616),(1380,13134568226422474448964),(1381,3579091735399239286804),(1382,27204041026120535947534340),(1384,1720444884026351671),(1385,11806488233050628382752),(1386,126035128867289459990233148),(1387,70617752574672206731055840743775649868),(1388,959366236432646278),(1389,33853944789827131569438764),(1390,2576175538829759688598220207243319),(1391,1085494518957400239),(1392,186923084324932),(1393,19647332235236435579551764),(1394,114860497212371975625351241),(1395,959372835784401053),(1396,37783433336941040001228877),(1397,9372026980363782439110),(1398,99517480542356),(1399,15348159500319019548710),(1400,132506654916783),(1401,38387453493361539138453526),(1402,1540298698364862486),(1403,1616826354777866278),(1404,1824027674583752780),(1405,1783495277937418316),(1406,34155954825252360547803204),(1407,29319919473846178935898120),(1408,8523395679381877997718),(1409,126037194979186909125451844),(1410,114852565035854140124340297),(1411,869294244891959444),(1412,38385793119740276307787798),(1413,208915598770267),(1414,563012080190726176),(1415,255041340828965986292243947524),(1416,1585320400047841297),(1417,3579091735399373209620),(1418,4686022494356415168544),(1419,959366238379032733),(1420,10330505461644010897415),(1421,107599010100150317097787465),(1422,1769943792292634630),(1423,1085494517279375492),(1424,3579091736499086163988),(1425,1878069770868924493),(1426,76775644991596214974005396),(1427,51509674068472335329081600336944316420),(1428,4685909891720541372436),(1429,104465887019183),(1430,881501563393400308432514744324),(1431,1531279404347629573),(1432,140203706343650),(1433,14020088513050138124341),(1434,10330505465492771381255),(1435,846776247694631065),(1436,38388006967749042185756752),(1437,38388006895679900456771609),(1438,38388006967746293205024828),(1439,6896266878941976721396569221414916),(1440,38388006967746293205090369),(1441,2072688),(1442,13208377720165357969481),(1443,2400525),(1444,34156213156237183216386080),(1445,30528955996469640005156884),(1446,37783101313563211451564068),(1447,1531270608053706825),(1448,76775645023134057957351590),(1449,1085493419445756077),(1450,29319661241973536102719517),(1451,129757876101316),(1452,12544240880419002884121),(1453,130857387728993),(1454,14093884491595489370191),(1455,1031448572972146821),(1456,103670075054450457950560350),(1457,14056873894463186116633),(1458,314473646385435442613838397520),(1459,1148544913740611756),(1460,1927610467892314174),(1461,1040457421494042758),(1462,124826276857169123925016614),(1463,9372026980363782176934),(1464,1031423832416821381),(1465,1531279404348022804),(1466,13134590746619634556964),(1467,436899197472735254),(1468,1531276106215890964),(1469,12617964804669589348377),(1470,1126026915805282482),(1471,1387141674270367764),(1472,38388006751549868503965721),(1473,1585320400517308441),(1474,10330613566177009647636),(1475,103670074941846170930438166),(1476,1873559573903253536),(1477,37783101282034714451451936),(1478,37782916796577929578676244),(1479,1787969185918369801),(1480,626473226597592430477972045996),(1481,12618036865013211799574),(1482,1589817402269605913),(1483,720660063086346385),(1484,1445702214193750041),(1485,19647332235249081641074710),(1486,13208945174268498165830),(1487,115457101809195093984813111),(1488,762659319474357768217977626628),(1489,12987016787982039588881),(1490,130857387704455),(1491,127008962543780),(1492,1148544910854856869),(1493,11437553318590417354774),(1494,11437553318590417379350),(1495,93696436884977388666396697),(1496,1135039063399170237),(1497,9335083949870944944309),(1498,38387453493361538668937248),(1499,959375034673414308),(1500,2619698896935045136423),(1501,129757741613093),(1502,11806353092076257116189),(1503,127008962699399),(1504,127005875273864),(1505,127005875388566),(1506,139653077254168),(1507,125906363785364),(1508,1031448573777313941),(1509,13134590742770001485897),(1510,1144046262788145329),(1511,7748194938613697393195800460640300),(1512,132506654728328),(1513,38386715538020300621275180),(1514,118209782268051),(1515,886453928013460644046087569414),(1516,127008962560183),(1517,110513804173376),(1518,959367338091905181),(1519,4686036005155297280032),(1520,79171347292193),(1521,83569393803297),(1522,1842018980395655174),(1524,2793783),(1525,1711437685778194461),(1526,1711436586065240109),(1527,1878069767647412269),(1528,8264843959344669401113),(1529,4612235510914549817373),(1530,1540340480276619286),(1531,3579078225700204052500),(1532,34155991763769906499420168),(1533,9408965508355027689662),(1534,1144046262788145343),(1535,118209782366343),(1536,127005875413125),(1537,116010624778388),(1538,11474446838077608960055),(1539,69219341839931097863897173),(1540,34156250045217882449068076),(1541,115457101809203891151839319),(1542,14093884498193632993367),(1545,10330307299411780313096),(1546,139100368904339),(1550,13245334269153927553118),(1552,1062975419631042697),(1554,139652338819167),(1555,1148544911861473446),(1556,1008905833407086688),(1557,85771571437601),(1558,1080973868241920017),(1559,6896234692501102780875424900767765),(1560,13577312602188096593959),(1561,314473646385412920766806753312),(1565,1950094376940568624),(1567,1022438075987951764),(1568,5772050456),(1570,484580037182980160625842359096784976199724),(1572,1071983717189468310),(1573,116556554960980),(1574,131948912214040),(1575,3763342978061292322820),(1578,210469454010749894714980565017),(1579,130857387729079),(1580,1724914395572043808),(1581,2656412220204165152772),(1583,111225344864159682557190192),(1587,792723704639537286),(1589,7822122094977765023765),(1590,954848886466486293),(1591,1071983718196265132),(1592,127008761372807),(1593,1783478785128718412),(1594,140200014872726),(1595,9408965508355497320620),(1596,27203967239142594794635270),(1597,11437373172956055117849),(1598,963883583378350217),(1599,30830929165428868883472390),(1601,14093884498193834369086),(1602,38388006967746293205024816),(1603,12544848945539642466324),(1607,15237433991081509568537),(1608,103367843486942513972305945),(1609,3763397025106856566790),(1613,13134550210374361653293),(1615,124826276812127629019258942),(1616,97020982960991158001016894),(1617,37782252628212986168188974),(1618,11806353092076257017881),(1619,161082346160172),(1621,38387564200849228427763744),(1622,38387453493357689371549721),(1623,38388006967746290789048373),(1626,314474552969101674194794111049),(1627,1585336894333050960),(1631,37783433323421443952287804),(1632,37783433354955437638303817),(1633,314473646385412919117069566022),(1636,12544240880419607224340),(1637,10330424396850718212115),(1638,14093884496543895789647),(1640,1531279404750774345),(1641,12618144960200965808201),(1642,107598235323386771133341701),(1643,1720444884026400827),(1644,34155733477832074415423532),(1646,14093884498193834369118),(1647,11806479219254303899693),(1648,13577312605488242360365),(1650,30829637771730024722128902),(1651,12101532538946816909380),(1652,1819524072808636460),(1653,15385147574503235821645),(1654,13208422760010325221414),(1660,954875284611965065),(1661,111225344837124888237309997),(1662,126037453485805520191922249),(1664,1711436586065338397),(1666,38386973832974677137874966),(1667,14020088513049668362285),(1668,1711436585125814331),(1669,14093884496544365289527),(1670,15052948535947314143303),(1673,1040455772025577607),(1674,170979897286676),(1675,1837538475210555468),(1677,208915598770227),(1680,13429734148748914294845),(1684,132506520928429),(1686,125905893957768),(1687,1711436585125814325),(1690,1819489987679658030),(1691,8264952076524132671509),(1693,13134550211474074664996),(1696,107599010140684363212816420),(1697,127008962543797),(1701,125906699346101),(1703,767611684168092490135570333702),(1704,6678405983748827086872),(1706,11363649248705133297709),(1708,3136266277794537988117),(1712,1324114369768120326),(1714,127006345191602),(1716,96768164659209),(1718,1842018978516606982),(1719,14093884496544566591535),(1727,140203236540591),(1729,96218408689800),(1733,9371648634557662142485),(1736,1144014922813980820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720998 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99c09d8b5f001d 0x2b4248829b0306 0x124405682968307 0x8d61b48d12834b) (w 0x68c53b859d0a09 0x161c20381c70ae2 0x19341a0825d073a 0x3c0c384b1095e)) (q (w 0x69405682370492 0xd9c1b18491046a 0x1602056c18317b2 0x4245344183880e) (w 0x293c3698a6e8347 0x34430a41a5846e 0xebc5ab4235915e 0x2c2c46f42478766))) (q (q (w 0xa140eb424992aa 0xd7433f8d6083af 0x99e0628c1284cb 0x97c0c384ff04b1) (w 0x9b46b0826e830f 0x2a641fe8cc88503 0x17431186270ba2 0x2e742dc429780b6)) (q (w 0x115a14dc5730ab2 0x9c21a0c83303ee 0x52e1fc80f70296 0x22721a1c1d9074d) (w 0xafc11a436381d2 0x9960208264846b 0xea21b3c51514b9 0xd341684387875a)))) (q (q (q (w 0x4a60e0812885a3 0x14021a6c4d906e1 0x13845dd437182b6 0x21441938d2f13ce) (w 0x443d043a78566 0x8fe11f8b6a8753 0x1e821d6c2ff1ac9 0x45e1fc8011022e)) (q (w 0x12446a1817d1271 0xe5423b851a875f 0x29c21d9cd170dfa 0x15dc2c944038382) (w 0x4444a084288833 0x142c4d48b150e62 0x3cc6b6411188e6 0x332a22bc121023e))) (q (q (w 0x17402d85e31ada 0x3dc47c445788ae 0xafc43c449b82ba 0xa1c142826c894b) (w 0xbcc62c8d0a850f 0x34a40e344b982a2 0x295a11ec56d047a 0xa144af44c3844a)) (q (w 0x13362f5811c850b 0x1da27bc3f91991 0x253c3d844ff89b6 0x20fc451450185e6) (w 0x12f44604505914a 0x6dc10f8a028a37 0x67c3108052843f 0x59e112816680a7))))) (q (q (q (q (w 0x10441fd83fd18f1 0x5ac5a6451f882e 0x138c12c825b0542 0xbf60cf82fc8a47) (w 0x120c2368a97090d 0x161e23983408b03 0xcda2cecc091305 0x57424343378c72)) (q (w 0x17465858c7e8b6f 0x178e2718b0b152d 0x2e6a2f5c47310d1 0x160230ac2a70462) (w 0x634311c8b7139a 0x83c65284cb0ce2 0x19c20c6c15d01ee 0x1942265c0f70c46))) (q (q (w 0x24a4136462381ee 0x243a31cc849108a 0x20f436d46519532 0x16c5c785df041a) (w 0x21445c2811f017a 0x1b3c36286730c1e 0xae4349420d937a 0xae414a467f82ae)) (q (w 0x156c4b0429582ae 0xdcc4da46d38d8a 0x1b0c4528845081e 0xdce1fc84810d8a) (w 0xe5236dc6c50f65 0x10d45ec483d88ae 0xbc4652487982ca 0x83451589e9041e)))) (q (q (q (w 0x1b3c3398b0d133e 0x26f43628851157e 0x2c8c36d420d82ba 0xf5c1a78a348db7) (w 0x11b41ff88b0869f 0xa9c15b8a3a87ff 0x75e0eb8592913b 0x612451c1790401)) (q (w 0x77c1c680790052 0x228c0d88bc10442 0x2f64028812b02f2 0xf945c14185833e) (w 0x12041d0858e83bf 0x228e17885dc871b 0x6c40dc8045034d 0x22be02e838a834f))) (q (q (w 0x5c2494c0f31331 0x73c5564297852e 0x27a249cc5450a96 0x2a8c5c78113050e) (w 0x1361e7804c8227 0x253e3c380c70ed9 0x2b624afc2d30f19 0x260e169887b11ca)) (q (w 0x260a4c4c3310941 0x2d4a4c1c1a10336 0xbdc14749b58922 0x97a147c57d0462) (w 0xd1a4e6ca651792 0x2e6a4f9c41f088a 0x5745c3847310d6 0x237c1078ada90d7)))))) (q (q (q (q (q (w 0x5744d78714946b 0x229429b812e949b 0xeaa097c4110c6e 0x9ca1a2c34502a2) (w 0x67c13c8bc3030a 0x9ce25989a8830b 0x25921d5c5850f19 0x229415f89a50ab6)) (q (w 0x3242259c4870d8a 0x3344fa44bd897a 0xaf43a281be8a6f 0x8bc5bf80f718f6) (w 0x21bc35585ef0cba 0x290413341bf819a 0xfc4f64267894a 0x118c15e82ab03ee))) (q (q (w 0x2f7c47c80c101a6 0x2ca450e857508d2 0x118a0fbc3f908e6 0x161623988f90ab6) (w 0x31aa4d2c65d1551 0x9fa3a1c78d0e86 0x1e324f6c0450086 0x17042974a1d95ce)) (q (w 0x222c5994a418b96 0x1b7c1d7488b862a 0x105a36fc4911a86 0x8f4029497192e2) (w 0x14e2488adf0aa2 0x2d4211ec7070d81 0x67c5ec823d10f2 0x33443747078922)))) (q (q (q (w 0x295e4398c0c90f3 0x29763fe80bf0b9d 0x8fa537c0110ff9 0x14c38381850276) (w 0x14e248878f18ae 0xe3c5e68ba91781 0x1ab42688621079a 0x70c6b2413b833e)) (q (w 0xd241b041858ada 0xc7c0c2822b0016 0x16cc2978397033e 0x6162b68a751aca) (w 0x8fe1d68b250311 0x16bc3b887430231 0x1b3c361860f10e6 0x1e646128c2b0906))) (q (q (w 0x7840ba8321015e 0x2a411f81c303c6 0xa7402b8075001e 0x61401381b1036e) (w 0x67c2848a750b66 0x3b4224844f088a 0x3594175843f0d82 0x8fa0c2c13b0ada)) (q (w 0x2a40ed81fb0256 0x2c0078bc1036e 0x61447e8365071e 0x1b0409d856d1aca) (w 0x67c2278449087e 0x1ab421a823c8257 0x16cc13c813b8ada 0x9fa0b2c19f02ca))))) (q (q (q (q (w 0x4ee0cf82790276 0x1f8c69b832d151d 0x61622f87670fe2 0x1c6211ec9d51949) (w 0x1d643ca80ed019a 0x4dc0a2814d030a 0x2f04233802b005e 0x1b414c85030b4a)) (q (w 0x118418481c30b9e 0x1e34105831f0da2 0x10f43328c01004e 0xbac0cf84410876) (w 0x159c5fe839b072e 0x1ab42b68bc301da 0x59409d82051432 0x4ca017c0530256))) (q (q (w 0x1d943f0815d09ba 0x2fc3ff87d11006 0x2e42036c5cf14ba 0x27c12b841b03b6) (w 0x82c22885cf00da 0x23ec26e879e80db 0x1f520a2c32d07f2 0x1f643e687d1029e)) (q (w 0x1e5c0a28792829f 0x95c05b816b0f36 0x110c245879511aa 0x67c18f86d100da) (w 0x1ab42b3856d005e 0x8145fe83971432 0x4ec175850902ca 0x1aaa0a2c0530256)))) (q (q (q (w 0x1d6c3c984f71876 0x10c047800f015e 0x11840e181891782 0xc7c10582eb0016) (w 0x122409d86d1033e 0x17143d0878d0566 0x1e542b68bc30256 0x15d444541858886)) (q (w 0x614401880709c6 0x1e84105813b05d6 0x1e6c3c6812b0b8a 0x6140a787ce830b) (w 0x1b440368443028a 0x1424175819f063e 0x15b42b38bfd072e 0x4ec1028a190d5a))) (q (q (w 0xbc029812b02ca 0x78c1908098805f 0xa4446a406d8386 0x2a403681c70312) (w 0x6dc0218079001e 0x67c01780270362 0x2f0c5fe83d30792 0x81450c86ad0ada)) (q (w 0x14c09581650276 0x1184015806a805f 0x40c17e81b7001e 0x8041df8123024a) (w 0x1ab42b68bc3005e 0x2ff450c83c907a6 0x4ec0cf8165040a 0x1182017c0530256))))))) (q (q (q (q (q (q (w 0xbf40db802b012a 0xefc09181250cc6 0x8f2015c19f0402 0x2fc5f187650f5a) (w 0xbac0c285cf14ba 0x4ac18f820b0276 0x110c2e7406b833e 0x53c3e887cf017e)) (q (w 0x24404780af00d6 0x2a447481891782 0x2c08684610386 0x1b440cf831f01da) (w 0xf3c015812b0276 0x14421a836b078e 0x1e52035c12b0276 0x1e6c3d187930d52))) (q (q (w 0x50c3d089f30f3e 0xa840118099182a 0x5a460a85ce8047 0x62412c80230912) (w 0x5ac054806d075a 0x9c0d8896f001e 0x4ec0cf802b00d6 0xf3c1e383970ad6)) (q (w 0x144095843506d6 0x7740f081b08047 0x6c411080788057 0x2fe2035c19f1782) (w 0x1f543e9806d89ba 0x181a047c7d90f9a 0x1e84159811f13ce 0x1b43cd40918ece)))) (q (q (q (w 0x242036c79f0f26 0x15c047806d02d6 0x76c41b81b7029a 0x114420f808700d6) (w 0x67c0078347077e 0x4ac1b583970696 0x2c0bb820080d7 0x293c035878c8017)) (q (w 0x4d4005800f0152 0x31dc2dd85bf0606 0xdac1cd80230b82 0x10d42b3856b01da) (w 0x312442f83cb00a2 0x4ec01788fd09a2 0x1e3c029819f0256 0x8e0cd8c268017))) (q (q (w 0x15d403b8b611069 0x2784582402f88e6 0x138c26e807e80a3 0x6ea036c3f900d7) (w 0x11b442b407f95f2 0x236c60640878aee 0x24615b83c2811f 0x146271805116b1)) (q (w 0x272057cd6d1a19 0xdf46068835007e 0x4bc52b403f88e6 0xfe443c80cd0d42) (w 0x25aa04ec57508e6 0x2fe271883f10a2 0x2a086c83f14b5 0x1d32091c7990b92))))) (q (q (q (q (w 0x120a092c3f908e6 0x4ae39388b708e6 0x1dda097c5251485 0x1cbc19e413597e6) (w 0x11f4228413b8d8a 0x6a400541438246 0xd041428592828b 0x21cc3938833181a)) (q (w 0x276c27786a1120a 0x4941fc83d71982 0x50a092c57508e6 0x68c0074143881a) (w 0x67c5ea82371802 0x12643c641658f1e 0x24740a1814502ca 0x59621d87948287))) (q (q (w 0x170c3d081430f2e 0x170c3d041438016 0x269a0c2c00b02ef 0x1e3c2a481898e3a) (w 0x50c0a281850566 0x5d4097419f8246 0x14c2288bdd162e 0x8dc2e1812308fa)) (q (w 0x1e6a0d1c00b0f1e 0x12dc2238795024a 0x48c0a1853300a6 0x4963c9800b030a) (w 0x8dc0d28a6911cd 0xdd466a81188387 0x12145c7855f0662 0x235c214842d0dde)))) (q (q (q (w 0x1cd43078941116e 0xe0422e87370e62 0x70c07682d116ee 0x4ac683813b107e) (w 0x12dc3ab878310b2 0x2fcc1e0857508e6 0x1e4c09284510346 0x6142ba819f0f1a)) (q (w 0x14c0a1842108e6 0x1e3c091847d0a66 0x14e0a2800b0b96 0x16f40918c2517e5) (w 0x170c3d08575028a 0x10fc36041198016 0x1dfa092c0530f1e 0x2a43a2800f01ca))) (q (q (w 0x120a054c0ed016e 0x1c9c45b8c2517c6 0x8dc12c82a1134e 0x30945f185f28257) (w 0x4ac05b80a9105a 0x4640928795046e 0x10fc222844f0f42 0x16f42e1878f0246)) (q (w 0x2a602981450016 0xc442088d590851 0x23d43b2411987f2 0x4942398118824b) (w 0x1c743918845117a 0xacc3ca8a090b26 0x14a08cc7a10aea 0x170c0918119087e)))))) (q (q (q (q (q (w 0x14c1b781450016 0x14c22280a90f1a 0x2e00585bd0f46 0x1e84029ca09037d) (w 0x66c53b40a98022 0x2ecc01485e48233 0x48e24883af1a86 0x6c2092c1e70a0d)) (q (w 0x12ba095c19b0432 0x39c583413b8a9e 0x39c14141438f1a 0xcfc5d889cc828b) (w 0x61624884af174e 0x72c1e1858100b1 0x22dc334824b063a 0x196c42488ed0c1a))) (q (q (w 0x32405d815d0caa 0x2bd42c940598566 0x181c3028851108a 0x313c01c8041023e) (w 0xbc4176805904de 0x57407b82b3123e 0x1e8406480bb045e 0x43c1228001096e)) (q (w 0x1e8202cc7910016 0x67e08782450002 0x23b40cf82b316fd 0x3dc02c8b850c0e) (w 0x85a02cc7910016 0x121c31f8581185a 0x183c36785dd0786 0x19c418b82ed05e2)))) (q (q (q (w 0x5f40c2419f8c1a 0x2c222819e8347 0x1fdc1e18580833f 0x1ac417882ed033e) (w 0x1834338815d062e 0x2294437860f0d9e 0x2c07b8b850c0e 0xf0c178818c833f)) (q (w 0x35fa0dfc15d0b02 0x2bb412c81c38ada 0x6fc3c341cb81ce 0xae415387950396) (w 0x1b3c2de819f0542 0x181c452886f0c1e 0x67e00580f7170a 0xadc35882110f3d))) (q (q (w 0x57400580f7033e 0x16f43cf419f8b7a 0x76c1088a2083b7 0x6fa0f0c15d056e) (w 0x188c26588b705da 0x18520f1c15d0ce2 0x44c62d420185da 0x63404583171542)) (q (w 0x47c01d801503c6 0x2114367865d0c1e 0x57410081bf0d86 0x14513408b81ee) (w 0x5401d808b05e2 0x19743078845023e 0x8040df86cf0d86 0x2c25b80f702ba))))) (q (q (q (q (w 0x15b412c400583c2 0xee2dd8d7f0806 0x16f40cf80050f3d 0x1642dd87a10f1a) (w 0x1cea002c7a30f22 0x1704002405983e6 0x220436f40058f46 0x7c01f408b8922)) (q (w 0x21cc45e8275081e 0x7e38e8723108a 0x1d6201fc17d1399 0x2fd44df4113924e) (w 0x5841fc801e831b 0x303200fc0a308e6 0x150429a8cb7112a 0x15d400f858f00ee))) (q (q (w 0x44c00585c10f46 0x246c2e387a10f2e 0x31cc1b9419f892e 0xe9c0b987e50c4a) (w 0x27d40698a2d13ce 0x11c450541bf8566 0x1b1418a848105e2 0x150c2a081bf0cd6)) (q (w 0x15dc27584e309d2 0x164c55f859700ee 0x292463941bf8566 0xf945a783f106e6) (w 0x12741938ba70fca 0x92c03b840f02d6 0x1c8c2f78845117a 0x76c0df87290e3a)))) (q (q (q (w 0xacc4fa83c50f46 0x44c1fc800b045e 0x1e4c035879a837f 0x16f40ed808b07f2) (w 0x162c20683c50f46 0x6fc3c681130016 0x2cda0f0c497089e 0x1ac3c180fb0386)) (q (w 0x1e8c2de81db0116 0x162c206800b0146 0xae43c9811307f2 0x6fc3c681e10542) (w 0x67c3c88497089e 0x137467e40fb8f2e 0x6fe44c87a0833f 0x21ba07dc11301f6))) (q (q (w 0xacc4528d05185e 0xfe45cf83c50e5e 0x3ee07d87588227 0x70e2c1824116f9) (w 0x3ec0f0c4410eb1 0x78e4918a7e81f7 0x2b52102ca6f0fe1 0x311210bc4e3065a)) (q (w 0x157c03542219936 0x1ae39186b50942 0x29fa11eca930f19 0x122c53d401f803e) (w 0x14a44ba85b0847f 0x92e2f48ba68483 0x240a13ac2590f19 0x219c395428582ae)))))))) (q (q (q (q (q (q (q (w 0x163c42581d68533 0x1af438e86c305f2 0x15d42f5847304a6 0x31c31b42fd81ee) (w 0xc2615c8a828607 0x1f4c3c082b91701 0xbcc2c243158f42 0xc86129860a863f)) (q (w 0x135219ec5090971 0xae43bf434186d2 0xc5400543478fa2 0x57418f431581f6) (w 0x1ac53f431f81ee 0x28bc5bd406b89c6 0x1cc432e894104e2 0x3dc1798d0b0e6e))) (q (q (w 0x1cda1a4c00b01f6 0xbcc6858349134a 0xd2600580fb01ee 0x3ec08785c908a1) (w 0x92e248824a86c3 0xdae3e780110fa1 0x11441b085c50115 0xd863c680fb021e)) (q (w 0x1e321a4c5750691 0x62c0a543738116 0x14241f184d10696 0x14843d182f30692) (w 0x1ff410287a106e6 0xd8422487f10fa6 0x81624880fb0016 0x1e34102843f0245)))) (q (q (q (w 0xd2621e8798840b 0xd86199863d11dd 0x13dc5bd83f1015d 0x2294591884519a2) (w 0x2be1fc86070c0a 0x32fa1b9c3f913b5 0xa04116855d1302 0x12dc05b8a990c5e)) (q (w 0xd4c1fc80f70f1a 0x3ec1b986ab0cba 0x30c08e43738016 0x3dc42380af06e6) (w 0xa5a057c00b01f6 0x350410b870903a2 0x32c196883f09ba 0x10ac35788a509ee))) (q (q (w 0x342a061c3f901ee 0x15d44348479127e 0x2bb42df81eb0f46 0x43c00584b7129e) (w 0x172405b878d01f6 0x1cd466884f70186 0x1abc4ca88a51646 0xfe407b80af0856)) (q (w 0x2be00580fb108e 0x2bc22485c9029d 0x1ae26e806a815f 0x17242df88030f46) (w 0x112405787e1065a 0x30e2e287a0815f 0x35bc67240af815e 0x337c138826d07e2))))) (q (q (q (q (w 0x19ac32a86af0e5e 0x29120a7c2f30aea 0x35bc5768735016e 0x1a5c11883c303d6) (w 0x273c32f8395091e 0x1e0c0a78851142e 0x21a4184887d08ee 0x20543d1857505e6)) (q (w 0x1e3425b85c90b7e 0x3ec07b84490fca 0xfe400887a10016 0x1e6405787d50ffe) (w 0x5c2057c349040a 0xe544288629139e 0x158c58d84a3029e 0x138c2ba84dd0ac2))) (q (q (w 0x158427184dd1312 0x53e2b1814f107e 0x14245e5848b1325 0x255468582490442) (w 0x1cdc55c89cf1a12 0x197441f88510e0a 0x53c13686550cb2 0x21a4271847908ee)) (q (w 0x1e8426e857505e6 0x16fc2e287f70f46 0x112407b87df0b92 0x1f3c3f887ef0fe6) (w 0x12dc1028349015e 0x1f42057c0fb0016 0x2eda0a7c7d3087a 0x350c0be87750526)))) (q (q (q (w 0xfe24889b5007e 0x162c3c68a0f0629 0xcf2102c0af0886 0x3c3c08ba50572) (w 0x239446a80e901ce 0x2c3e98119040a 0x16f43d1857501f6 0x85e3c680af0886)) (q (w 0x1e040a882b915c5 0x155a110c0b701ce 0x4a41cb83c7024a 0x814578821d0a4a) (w 0x85c2b6822104b2 0x16f43d182f3007e 0x1f4c222878d0b16 0x3ec21d87fd01ee))) (q (q (w 0x2bc221880d0016 0x2bc221880d02ee 0x4a62488148824b 0x299400781a116dd) (w 0x27c4ad80e901ba 0x2dc04f41498b3e 0x27e105821b068a 0x30fc245810d0cd5)) (q (w 0xa842d18571062e 0x101406e88e50b36 0x27c489800f0476 0x13740a4816b02f6) (w 0x1a343a5812906f2 0x5442dd87a305e6 0x1f8c3c684ab0f02 0x1ff407b87d3088a)))))) (q (q (q (q (q (w 0x3ec05784430876 0x27e09285330016 0x2e6c335855d12c1 0x3dc0a882b9062e) (w 0x137405f8634821b 0x6dc404816b00ae 0x52607d89bf0362 0x157412d89b71851)) (q (w 0x2144424826f045a 0x2fa102c6070c0a 0x86e404821789ba 0x23fc0b5817d0cd6) (w 0x47c02b805b0372 0x1e340a4818b040a 0x1ff407b84450fc6 0x544092800b0876))) (q (q (w 0x110c3e982b901f6 0x52604f87a1015e 0xa8415c81cb0f01 0x2bd439289b68397) (w 0x2fc25186af0dba 0x122c1a584dd09c6 0x5f46bf80231012 0x1f8c0a28aed02d6)) (q (w 0x10ec3fe80f7088a 0x173c0e5800b01f6 0x27c3d081250a66 0x1e3405784430fa6) (w 0x181c58c88fe8047 0x86a0a2c1510cd6 0x522102c16b02fa 0x90401581dd0e7e)))) (q (q (q (w 0x8145338c031662 0x43446a82f1028a 0x1f8c01187810076 0x10ec3fe80f7088a) (w 0x72c2d3800b01f6 0x1e8409285330b9e 0x2bc22187d3013e 0x5442e940238f1a)) (q (w 0x3c3c0874b1226 0x3a406e80e70896 0x173c0e58023016e 0x1f4c22287e30f1a) (w 0x110c21d87fd01ee 0x14cc00580fb015e 0x8e04f87a1024a 0xae3c685cb0345))) (q (q (w 0x2dbc07480dd11a5 0x4ac1698a6510f6 0x27e2e687988077 0xcb403540238046) (w 0x1e7c057c7a100d7 0x4961f28a7c821b 0x22c3ca810d0f35 0x17043d185c70b96)) (q (w 0x23ac10f412b8f1a 0x3c0e282190ada 0x39c471887b04b2 0x170401d817b05aa) (w 0x54c52941458b96 0x1ffc0b581450efe 0xac01d8803100a 0x17042e3812b0876))))) (q (q (q (q (w 0x1e342e5802301f6 0x128c12986d68257 0x23c28480890916 0x3ec1f284dd09c6) (w 0x24fa047c0230016 0x21642c28b1505f2 0x1e1c0a98b7705a2 0x3dc25b8575011e)) (q (w 0x1423981450016 0x11442e0803b02d6 0x3ec087812b0842 0x172c1b7802308fa) (w 0x54c2aa403b8f1a 0x20844c1878907ca 0xbdc5058854811f 0x2ddc168858505f2))) (q (q (w 0x20543c183e502a6 0x11cc04785750076 0x171c002802b028a 0x2c07b878d0b96) (w 0x43c095842108a2 0xdbc011847d01f6 0x173c01f812e8057 0x1457685a70382)) (q (w 0x114425580e70056 0x11f407d810f0842 0xee3c6836f0046 0x84429e8ad1058d) (w 0x251c4bb835f041e 0x1b3c36383290ce6 0x26f45268681072a 0xf940ae8a9f08ae)))) (q (q (q (w 0x65201fc2f312fa 0x18c4143826b01e6 0x83c108839511be 0x1b3c4bb83170f66) (w 0xfc306860f0ce2 0x2a7c424887312fa 0x1e4201fc15d05e6 0x129c3cd408f8056)) (q (w 0x1384335883f0f2a 0x2341508557062e 0x5ac007896f11c6 0x6c45218209008e) (w 0x14945e8840b0916 0x66c5788119043a 0x170c1b7810f0382 0xbcc07d815d0f1a))) (q (q (w 0x16f43d1800b011e 0x6841a040478046 0x11ac459408d801e 0x10c0908b010c0a) (w 0x6841b481b700ae 0x14242a8800f0233 0x39406d8451011a 0x11c57680b701ce)) (q (w 0x1e341b7847d021e 0x23c17980fb02ba 0x8c2de87a30016 0x5f409d8b5a808f) (w 0x23e3c680230922 0x31c42284047808e 0x173a095c0e7131e 0xa0c12f812f85c2))))))) (q (q (q (q (q (q (w 0x4ee011847d0f1a 0x173c1b48c15001d 0x9c26981b718fa 0x66c0fe852b0a52) (w 0x4ba013c12b15da 0x4ae57682590a52 0x1e543d0820d0f3d 0xf4c0768054825f)) (q (w 0x82c0d68bcd13f2 0x1e8c12b82f30232 0x114409785bb05c2 0x4ac05b80e7131e) (w 0x9c2b684c9098e 0x11f4087800b0a12 0x11c3c6802b06de 0x15607d802302ba))) (q (q (w 0x39406d808d08a1 0x1e3407d810f01ce 0x1b12046c02308fa 0xf9426e8485017e) (w 0x200c40287ff08d6 0xb842e78bfb0b72 0x7140b58c6f0542 0x2bb45338a4f04b2)) (q (w 0x2242b3856d011a 0x11f407d815d00aa 0xec015836f0046 0xac3c880470f1a) (w 0x12440138b5a80ab 0x8c23e80fb021e 0x11c3c6802b06de 0x16cc183404780aa)))) (q (q (q (w 0x95441d87da80ab 0x23409d825902d6 0x2c130856d00aa 0x1f543e78047026e) (w 0xdbc3c6843b0246 0xac3ec803b0fa2 0xec01380888077 0x8c23e80fb021e)) (q (w 0x9e3c6802b06de 0x9c01dc5bd060d 0x11c015800b04c2 0xac130803a804f) (w 0x1e7a01dc00b008e 0x19ac3d0879b042e 0x5ac15082e1062e 0x2342b68a6704b2))) (q (q (w 0xec02a8b5b0112 0x2c130802702ba 0xdbc011878d01f6 0x9e02382eb0056) (w 0x1b145c78afb0905 0x240c45280ef07ba 0xcb45b98a8f1522 0x23540f5890e8077)) (q (w 0xa9c15b846315f2 0x27ec2ba86db0542 0x31c3bc878905e6 0x11e3a8803b016e) (w 0x15617985751269 0x11c3ea8783102e 0x1f3c02a877c808f 0x1543e840899896))))) (q (q (q (q (w 0xc8402ac8050efe 0x1e8c02380890876 0x14cc04785bd0b86 0xac01387510016) (w 0x11e3c6802301f6 0x22612984731135 0x224a046c7d10fb2 0x2ac42428aa508ea)) (q (w 0x288a047c6690d86 0xa9419589e9171e 0x2ef44498211041e 0x212455184dd12ee) (w 0x23c439890912fa 0x28aa05fc2f307ca 0x2e3c1af811f0662 0x22dc55883810cea))) (q (q (w 0x19b433889470c12 0x2a8c4be8909017e 0xf94047884910e6 0xc843ff880309ba) (w 0x1e1a05fc2f3096e 0x23405f877f0112 0x1b0c38a40898ea2 0xfe3be8787007e)) (q (w 0x2e2046c3e5011d 0x83c32b82b501e6 0x183c4bb8bbd0422 0x1c5436786c70ce6) (w 0xbcc04688491546 0x312c4a7803a811b 0x12dc01f808d102a 0x173c2c58751021e)))) (q (q (q (w 0x22421d842108fa 0xac01380470f46 0xfe00580fb0046 0x1f3c4d881250fb1) (w 0x22421d803f0ef2 0xdbc01180fb0016 0x1e8c02380270056 0x4a45d98450807f)) (q (w 0x43c2e7803f0922 0xdbc011847d01f6 0xfe023878d0056 0x1e340be81850115) (w 0x200c33f87fe8113 0x22e402877f0fa2 0x19fc3fc8a8d14f9 0x1fca046c3e506de))) (q (q (w 0x2360468817041a 0x1c9c55e80810c31 0xf5c335871b0bf2 0x3cc02e8b8f120a) (w 0x2dcc1428a2d01de 0x1b6c5478a9106e2 0x6ac4a7832d0572 0x2c04688150fee)) (q (w 0x22c21d8751021e 0x3ec2d380050112 0x9c023803f0b76 0x1e1a046c0230056) (w 0x2343be8789041a 0x224045843b0016 0x16ec07d85a7000a 0xac0138047007e)))))) (q (q (q (q (q (w 0x1374028408d8046 0x1f3c44687d900a3 0x10ec04687790faa 0x16ec00280890116) (w 0x3ec023803f0b4e 0x9e013802b0046 0xae3f484450fed 0x10ec3f585eb0fc1)) (q (w 0x8c07d800b088a 0x17ac3f7403f804e 0xfc3ef87f9087e 0x2c2de85c30f46) (w 0xac013802301f6 0xae013891b1106 0xfe3f4843f1005 0xac01380110b86))) (q (q (w 0x20c44718b1e808f 0x1e8c4fd80550542 0x246c3c6803f0b7a 0x2c01380470f42) (w 0x10fc07d802302ba 0x2c5428004807f 0xae011802b01f6 0x9c015803f0f25)) (q (w 0x1e8417e80048057 0x10fc3e88023008e 0x9c48d802b0f9a 0x1df2015c00b01f6) (w 0xbe3bd8445005e 0x135410c83931481 0x68414e806906ca 0x5144188451001e)))) (q (q (q (w 0x3ec08782d511c6 0xac299802308fa 0x1444505403f8f1a 0x215c58a82f705f2) (w 0xbc0a98b770b0a 0x11cc2ba85cf007e 0x3dc00280890b4e 0x11f407d800b0842)) (q (w 0xac2c58533004e 0x10fc3cb402f8046 0xbe0138793005e 0xfe222843b0fc1) (w 0x1e4a023c43f0f25 0x2b742d54055804e 0x15d439387350b1e 0x1a84439890515a2))) (q (q (w 0x2f40658b3e8113 0x1f7c21f87ee8117 0x14fc5e7403f807e 0x25dc4be8211041e) (w 0xbcc5528ab1090e 0x1cbc362866b02ba 0x23e45a8482811b 0x360a02ac43f00a9)) (q (w 0x28ac42640b98336 0x10442b18afb12a6 0x105c553833308ea 0x2e44ad88d5016e) (w 0x1d416e87ff165e 0xbcc45285f10e92 0x1f842dd87a3011a 0x1f440ae800b0056))))) (q (q (q (q (w 0x1e84008878d0b8e 0x8c02a8027005e 0x11143f5402b81f6 0x1407d40558ff2) (w 0x9c015803f0046 0xc7c2e388828173 0xac01f80550172 0x9c01180fb0016)) (q (w 0x43cb4023805e 0x3ec08780470003 0x1902013c023048a 0x1c1416d402b8562) (w 0xc5c45c866f02de 0x7b40fa8132805f 0x43c1228000807f 0x2d5a000c02301f6))) (q (q (w 0x26fa019c4910066 0xcc21884fd1406 0x9c1b783991216 0x2cc2b780010876) (w 0x2c1308023048a 0x2e6066879480ab 0x51c02b814d0c3e 0x280c15082e5036e)) (q (w 0x5ac5e685c711ee 0x92c12385bb0b4a 0x2ac02a839d09f6 0x9842b480b30486) (w 0x3ec0058023048a 0x1565ad80010876 0x21cc48b8d0b0f9d 0x8bc303860511da)))) (q (q (q (w 0xa8c59a8c928157 0x25dc18b892f039a 0x342c39b86730cba 0x28cc3c8822f05e6) (w 0x10bc5be85730156 0x14bc57585c703d6 0x92c2dd816b0f46 0x12dc02a8183073a)) (q (w 0x10ec01180fb0016 0x9c2488b5b0a12 0xaa465340558002 0x24f42f78ba10576) (w 0x1d444de86cf133e 0xb8c3e787d90ef2 0x2ce452851e8157 0xac0798787011a))) (q (q (w 0x236179815d109e 0x1fdc3be82b11499 0xbcc0478475011a 0x1e8c0f580ab02ba) (w 0x171c47b8b67038e 0x124424a80270016 0xb8c3a18b5b0a12 0x8c12280fb00aa)) (q (w 0x170c3cc80010876 0x1e0202ac001087a 0x1f4c17182f30056 0x14bc2188b5b08b6) (w 0x16ec14f87a315d6 0x8c07d800b080e 0x160c0e28491087a 0x42e180550b8e))))))))) (q (q (q (q (q (q (q (q (w 0x3c20481c28057 0xac1ce824b02fe 0xae0008055177e 0x3344d18be90825) (w 0x1a2202ac7f10fa6 0x154014822f02ba 0x3c0bf8ba7064e 0x62c1fb8bbf0812)) (q (w 0x171c00587a3137e 0x3ec087843d124a 0x149c01180010876 0xa62e387910056) (w 0x2efc01481c30215 0x13f410183d1038e 0x249401989bf099e 0x984248802b072e))) (q (q (w 0xdbc07d800b021e 0x421d843d004e 0x196c45b89bc8053 0x324a015c15d1346) (w 0x355459a83170546 0x2124476860d0cd2 0x2172019c6550cb6 0x654017862b0546)) (q (w 0xcc5d68aa301e6 0x574179802b007e 0x8bc25b85c70f9e 0xf9400580fb0046) (w 0xa43f9802709ba 0x421e843b0fe2 0x170c000843b0fee 0xbe066803a8057)))) (q (q (q (w 0xa041fe85ff0ca9 0xce3168a2b13de 0x266201dc0d5117d 0x243451580330c0e) (w 0xbdc17c82c513d2 0xfe0b680cd045e 0x16c43689870715 0x2f2c38d405581e6)) (q (w 0x20fc39b8cc912fa 0x23632a865d114a 0x313c1c586871861 0x2a8c1368985022a) (w 0x29f401f8055011a 0x137401d802f07ca 0xec0b7822f019a 0x1f544d887d909ba))) (q (q (w 0xfe066836f045e 0x27a41eb85191769 0xba02acafb0702 0x19c403f402f82ba) (w 0x2e3c06f8aff0c1a 0xbcc0ae80551456 0x240a02ac3e501de 0x20541f280550652)) (q (w 0x2a7c15182af005e 0x57417989b9109e 0x171c01f80cd045e 0x9c014802b0b86) (w 0x2c07d80230b16 0x229420b402f896e 0x3cc2ef81bb0cd6 0xbcc066884f01de))))) (q (q (q (q (w 0x15ec1ef8380807f 0x35bc6738c311456 0xb7c382892f175a 0x1a84353865d10e6) (w 0xec0b78b730d56 0x8bc06684dd065a 0x183408e405585e6 0xcc5d6805b0cb6)) (q (w 0xce066822f1456 0xe0445283fb1991 0x16bc1ef83d90e5e 0x27a42898055135a) (w 0xfc17982a30626 0x33401d816f02da 0xfe19684dd045e 0x2eb455180f3189d))) (q (q (w 0x22ec32a820f125e 0xbcc019803f121a 0xec2e3816f0fa6 0x2024406832d09ba) (w 0xac06685c3005e 0x2c011822f096e 0x421e802701f6 0x324a000ca370052)) (q (w 0x21b408e81f30072 0xaac35b865d0c1e 0x2374215897f057a 0x1fc407b80cd07f2) (w 0x1e82013c22f0ffa 0x30145d640298002 0x1094528402b8aea 0x237442186491092)))) (q (q (q (w 0x1704441402f845e 0x163415987a312e6 0x2c7434b82e70aea 0x9b433d86551092) (w 0x134c132835d0916 0x10ac214834b077a 0x43d0822f096e 0x3dc0c5802306de)) (q (w 0x324a019c00b01f6 0x93c5bf816d0556 0xa040f9862b163a 0x1adc32e85ef18f6) (w 0x1e8411784b70066 0x3ec07b80230002 0x8fc34b40338016 0x1cd40028575181a))) (q (q (w 0x9c5bd86af132a 0x112407d822f096e 0x43d0843f088a 0xca013c00b0046) (w 0x1d22013c0270082 0x23641db816b0986 0x246c2f786c50067 0x10443e886ab114a)) (q (w 0x1ff43f78a09019a 0x111422480fb0016 0x8c00087a1087e 0x229406684108073) (w 0x1fc423980048077 0x9bc4e486550076 0x8bc01c80f7004e 0x112407d800b0046)))))) (q (q (q (q (q (w 0x22dc0194027888a 0x23bc39487270bde 0x1fbc50487d11236 0x8c07d800b0ffa) (w 0x1e8421f84450892 0xce013855b0002 0x9c01983f90f29 0x62c0c64027888a)) (q (w 0x1cc432e894104de 0x14242398c0d0e6e 0x1fc43f98b5b000a 0x11142248023045e) (w 0x3dc01380010f42 0x1da019c00b01f6 0xaac4f4867d09be 0x9bc0f9802f057a))) (q (q (w 0x202468a83e90922 0x3dc01980cd00a6 0x3ec005822f096e 0xdbc00087a10892) (w 0x10fc3cb80270046 0xbe48d87cc804f 0x1c309828d1241 0x4f407780f30026)) (q (w 0x186c090811b0282 0x129415f864f0c1a 0x8c062800b045e 0x353a003c0fb02a6) (w 0x4fc09881bd0516 0x17e4308862b0686 0x2d5c5098a2b0baa 0xfec193824d09c2)))) (q (q (q (w 0x1e542ca84170ab6 0x99c08e80ef01e6 0xafc0628027096e 0x186c30686491092) (w 0x1e84252864f120a 0x2c011822f0002 0x313c4c2401381f6 0x184409881bd0516)) (q (w 0x3cc08a8a2b027a 0x192442482bf018a 0x8bc252864f0c36 0x9bc02c886c8067) (w 0xfec1fe80190066 0x31425b8595082e 0x193c48286491092 0x2c011822f094a))) (q (q (w 0x1e84009879501f6 0x10ec3fe40138002 0x2012019c0130886 0x10ec0198001000e) (w 0x28243c840078026 0x594014802301f6 0x1e6c08687928027 0x9c21d87a30f2a)) (q (w 0x1dca019c5cb0002 0x534090805f1566 0xce2e080328073 0x2f3430680390649) (w 0x93c1cb864f17fa 0x22040b582a10ea6 0x1e8c2ba89e30a6e 0x2c11780cd0b82))))) (q (q (q (q (w 0x10ec01180290002 0x2d6c24880fb004e 0x172c21d87950066 0xcc01387928067) (w 0x1e5c1a480070026 0x94c23986a4800f 0x1c005800507ca 0x14e449d401381f6)) (q (w 0xacc5848baf0056 0x1e44365857501ee 0x8c0058013013e 0x9c3c980fb000e) (w 0x12000c0010f42 0x265c14040058b4e 0x3dc02e805b0dde 0x14241da86008027))) (q (q (w 0x272c60683b30316 0x265401a83530e6a 0xf0c4f486ef13de 0xbdc07b8421096e) (w 0x1c741c68b3b05f2 0x94c36184730aea 0x1642015c0c90176 0x472019c2bd03aa)) (q (w 0x3dc25b802b0026 0x18ac4f4860508e6 0x1c7432480330c66 0xbe4117857504a6) (w 0x8c3cc8b3b05ee 0x2c003802701f6 0x172401487a30002 0x1f8c2f587cc8027)))) (q (q (q (w 0x2c2e480131236 0x4003802701f6 0x43cf87a30052 0x1c07d80050017) (w 0x1e2de800a800b 0x1400385bf1019 0xcda000c00b0002 0x21d455b40058042)) (q (w 0x214453f400799ba 0x43ce400b8e5e 0x1c741f0835a8027 0x138c26b88ef10ee) (w 0x33342ba848d0a16 0x4440b040238aea 0x2ed2013c57507f2 0xbcc28586e119b2))) (q (q (w 0xae1fc840e8053 0x1e32019c2ed1145 0x264466e403985aa 0x138c274833a8077) (w 0x2e0058022807f 0x2bca011c55b1629 0x14e23980f702a6 0x194202ac7170f19)) (q (w 0x254a02cc18f0322 0xd44050405d819a 0x236073878c80ef 0x181a047c5230f19) (w 0x292204fc2b30c96 0x3843c640a1925a 0x2ee417878c8157 0x2fe1f084e90ced))))))) (q (q (q (q (q (q (w 0x482064c23b0f19 0x270206ac15d013e 0x27c43c640df8aee 0x1aac39489e481c3) (w 0x39c30e814081cf 0x42e0ba878c81f7 0x1e32086c2570f19 0xb243c6411184b6)) (q (w 0x46612e878c822b 0x1e3208ec25f0f19 0x36c3c640e581ca 0x36606c878c81b7) (w 0x1e3206ec0dd0f19 0x3a43c640e381c6 0x48e0bd878c81d3 0x1e32092c2370f19))) (q (q (w 0xb343c641298472 0x4be170878c8257 0x1e3209dc5890f19 0x283c3c6413f93ee) (w 0x51e4b6878c828b 0x1e320a4c6910f19 0x29943c6416d92b6 0x5d6533878c82df)) (q (w 0x1e320bdc70d0f19 0x23a43c6417d952a 0x616562878c8307 0x1e320c6cb170f19) (w 0x13c3c6419591ce 0x66e5b8878c809f 0x1e320d0c8710f19 0x2aac3c641a3978e)))) (q (q (q (w 0x6b66c8878c8357 0x1d6a0dec57f0f19 0x35443c641c3848a 0x7566a5878c8397) (w 0x1e320fac3230f19 0x12ac3c641fd91c6 0x81660a878c8407 0x1e32039c0730f19)) (q (w 0x23843c6420986c6 0x6960d2878c842f 0x1e3210dc98f0f19 0x2b43c64187830e) (w 0x87e4e6878c815b 0x1e320cfc19f0f19 0x158c48b42219606 0x5e00c80170826))) (q (q (w 0x287a116c0010fe9 0x2ac211bc18f041e 0x177c0148af9133e 0x3cc0f28d350546) (w 0x2a7c0668c5501de 0x22643ca4029909e 0x4a4095811883cb 0x8e60ba84b08233)) (q (w 0x1052048c2a70121 0x2fca11dcac91246 0x78c51e423f8ab6 0x1f2c3e187c70f92) (w 0x23b4452808283c7 0x136c27186448107 0xce019885a8483 0x2a121c6dd1a75))))) (q (q (q (q (w 0xe9c51642458482 0xafc3e442478566 0xafc32542498eee 0x324428d83b08497) (w 0x211423980f7191e 0x374088424d90e6 0x211443988c081bb 0x211423988c0849f)) (q (w 0x142c127425390e6 0xf9c278424f88e6 0xca41ee838284ab 0x2aec0f68cec84af) (w 0x2e641798bbc83db 0xe7c065896884b3 0xea212dc40f0822 0x127c4f341138226))) (q (q (w 0x21441598d2f145a 0x97e05b890284bb 0x2b42132c157147d 0x70c3b1426790e6) (w 0x140404b41c398da 0x2aba135c0f70a16 0x90c353426d983a 0x90e5b9832d09b2)) (q (w 0x212443982d71309 0x28c1d4426f85f2 0xa060d782788147 0x2a1a0f4c17903d1) (w 0x13644bc42838316 0x1fec0088806850b 0xfac0aa84868023 0x2294428883882ab)))) (q (q (q (w 0x8e0118b12850f 0x16aa145c9110361 0x28a405d428d91b6 0xbcc0144293809e) (w 0xa60ae822f046e 0x36411bc0c90221 0xa7600587e6852f 0x8f214fc5c70f41)) (q (w 0x2d1211ec8bd0d6a 0x156436189eb120e 0xa8e4b284870cee 0x4a152c56904e9) (w 0x1e6435c891d13ba 0x17342e0879f0f46 0xa8423442a98b96 0x5563628154855f))) (q (q (w 0x1e4a15ac44f0fcd 0x92c36242bb93ba 0xb160a989648497 0x2002164c4e91671) (w 0x65c14042cd8002 0x5ec02a802502da 0x51202ac123024a 0xa060928279032e)) (q (w 0x1ce3b98073001d 0x692071c0e302f5 0x38c007810101b2 0x3663ac8217061a) (w 0x36606c815d0d7d 0x38e3b981510eb1 0x1d9a0bdcbe30f31 0x176a10bc3c117e2)))))) (q (q (q (q (q (w 0x2f843cc42d387f2 0x1e640ab807285ab 0x1134081810105aa 0x40605587ae80e7) (w 0x1e940808b9705a9 0x1ce039844d029a 0x1d2a080c12517fd 0x1d9a081c73902ba)) (q (w 0x5ea0acc15902be 0x199c3cd42d580e6 0x4243cb81d5108e 0x1e740fe816b001e) (w 0xb543ca80010276 0x514092818d01da 0x1e7c27f879285af 0x1e5c04d83f507e6))) (q (q (w 0x10c02787951122 0x2340e281090092 0x9d40fe82d7001e 0x1e7409280e10276) (w 0x1260a682d50002 0x1e7c59e828b0f35 0x7ec000879d0b92 0x3643d182eb03fe)) (q (w 0x51409787a10502 0x12616a80490542 0x12447880730eb1 0x36c072870e8093) (w 0x36409281ad04fa 0x12603980e30092 0x10ec175869f0f29 0x10fc33287930176)))) (q (q (q (w 0x16ec3ce87a300aa 0x10f43cc80490002 0x11143c940558f42 0x1e8c3cc8cab00e7) (w 0x42dd85c50f3a 0x12402a879703ca 0x1563d08b430f42 0x40a04dc0010cc1)) (q (w 0xc441d440d982b2 0x38e54183a881c3 0xea2072cceb0751 0x7c1d4409d813a) (w 0x40e18483a8803f 0x21aa084c5170671 0x7c40f6414d85e6 0x7161bd83a882b3))) (q (q (w 0x28d20f6c1f70751 0x32c00b41cf839e 0x7c648884b0802f 0xb2a0fbc2570df1) (w 0x2aec49941fb832e 0x2a6452585de84af 0x4c622a81308503 0x43b582a90fad)) (q (w 0x1cd437582728517 0x8bc229870a84e7 0x1040c983bd1416 0x26a426084bf03e6) (w 0x21cc483850b1906 0x1062c682ab057a 0x10a20c9c4db0f69 0x13a0f9c42b077a))))) (q (q (q (q (w 0x48c085800f1202 0xb2e1698780857b 0xb5613c86d10361 0xb5e17a8517118d) (w 0xa1469d83bb09e5 0x42c0dc42db891a 0x6c40cc8045038e 0x1c6038839485bb)) (q (w 0xca170c1cd19f5 0x1243ae401d803a 0xb74633403382ba 0x2ac0fa8119043a) (w 0x2d12055c911052e 0x62c53641198abe 0x229442889e485cb 0x6be13b81ae85cf))) (q (q (w 0x1d40b381fb036d 0x4a408641fb844a 0x1384193828685e3 0x1e82143c4af03e2) (w 0x5bc32642fd83ca 0xe410d8186860f 0x1ee4154875c830f 0x28b41d285968613)) (q (w 0xf5c059431190a2 0xbee15582fa8167 0x35a20d9c9110365 0x1a4c3b443138416) (w 0x1d9c3b0876d0ede 0xc863d78790862b 0x2672191c9bd1045 0x72613d827f0392)))) (q (q (q (w 0x2ed2082c1050eb1 0x9ee23a83d70a2a 0x1d8213fc5690b49 0x33a2192c76b09b6) (w 0xa320e4c2eb0392 0xbac141428d8a16 0x1d411281fb036e 0x2db45dc8272836f)) (q (w 0x22dc2be84e703de 0x1bb42968bb50d86 0x135c28584851866 0xf5c44b8ccc83df) (w 0x2e3c515811e84e7 0xcae19788ae8507 0x3bc339860f1185 0x2be424140ef81e6))) (q (q (w 0x19c436781bb1562 0xeda079c60d0c1e 0x29c03188a50d8a 0x17dc30180ff0006) (w 0x5c54d4003806e 0x6ec33588ed114a 0x48404980370006 0xe066815d01e6)) (q (w 0x5e19789710655 0x243c20b832f0501 0x1924327826f120a 0x157c0204063819a) (w 0x229442884110b1e 0x39c2ba86070c0a 0x2140f440418c1e 0x24e1eb8a46810b)))))))) (q (q (q (q (q (q (w 0x29e66688950b59 0x214417d8ae511bd 0x62c18940f3914a 0x29e4396854b02d6) (w 0xb7c382850b0486 0x1a8435387a7120e 0xf941968b731206 0x11d42378ad681ff)) (q (w 0x8c19683290d92 0x7a656889388377 0x10444a9807f16b9 0x142c5a284f480ff) (w 0xfec03f876b064a 0x21cc38284110abe 0x19cc30788a5120e 0x1b3c36286c30d92))) (q (q (w 0xf9448184870652 0xf94066815d1696 0x335c61883c280ff 0x21cc382839514f2) (w 0x1a9c23a846f120e 0xf945b98acb0d42 0x1d62137c32d0a16 0x1fe2c5800100fe)) (q (w 0x1d843f380290005 0x1e7c000842100fe 0x172001c34902ca 0x241c19484110232) (w 0x1b0c481860f114a 0x5741f286cf0d8a 0x1fb43fd8715019a 0x1dc440f88111046)))) (q (q (q (w 0x10ec00084650006 0xafc1624003887a 0x1e14259881c8053 0x3cc27a405d8f4e) (w 0x21cc382815919c2 0x11bc1968329120e 0x1b1436186c908ea 0x26f401189031692)) (q (w 0x8e26d850b07ca 0x41f2805d0f52 0x5ac45e8c8680ff 0x1da412884e10e46) (w 0x3fc15f8b3917d6 0x136c03f87570ede 0x17600083e500ba 0x22f400d89690e41))) (q (q (w 0x3ec1dc846f07c2 0x2c54014872304a2 0x15d45f58153057e 0x1fac3bd850b0016) (w 0x108402e87610fce 0x1e540e1879f0002 0x24a4031400b8876 0xbfa02ec0cd1742)) (q (w 0x1cf41128167010a 0x1743c8879b0f1e 0x5cc12882a10556 0x13842758af90c4e) (w 0xec1648b390082 0x56c3d082410aea 0x4c26d8023002e 0x1e543ac83e5019a))))) (q (q (q (q (w 0x2c3cf87930876 0x2c18685ce8017 0x10f43cc8003087a 0x6ec48140038f46) (w 0x245a005c3e5090e 0xb842b1862702e6 0x20c38284110502 0x16c1bf85ef114a)) (q (w 0xcbc36786c50d92 0x240c4de8599065a 0x57450d401787ca 0x10ec0018795002e) (w 0x1d6421d80b90f3e 0x28240a740178f26 0x1fc42dd880f0b82 0x10ec21080170ece))) (q (q (w 0x204a001c003087a 0xc5a00bc4db09ba 0x19cc32589e7003a 0x2c3424386cf0d8a) (w 0xd3459c401d8566 0x8e28584e314fe 0x207c409806b0fe9 0x17615487908083)) (q (w 0x1b12001c4410005 0x28243ca406385ce 0xa041c7a100ff 0xe1c67c4003887e) (w 0x13e40bc81b9096a 0xa042c1c10446 0x170c04140b98352 0x2e400187590876)))) (q (q (q (w 0xb9449b40038882 0x20e1a8850b120e 0x2e61ab84791985 0x15d41ab847904d9) (w 0x1b3404f811a819b 0xb442eb839500b6 0x16e1a8815d07fe 0xe545c786cd01a9)) (q (w 0x5741ff847118e6 0x143433c409f86a2 0xfe2a6854b007e 0xf9424086d30ded) (w 0x3ce4a285a881ab 0x3fe0af89af04a9 0x4662398ca11779 0x55c1f2867f0039))) (q (q (w 0x55c11f88b0803b 0x2adc4958baa82cb 0x5e615f896482cf 0x1e143c589dd0ef5) (w 0xaec3cf41bb8f0e 0x1e5c3cc87a30026 0x136c13541c18006 0x2fe42ac81388387)) (q (w 0x8fe2dd81c08447 0x207212ac0030f2d 0x1f6a136c76b0bce 0xa062f380f70a62) (w 0xa043b7801d0ebd 0x9b6000826d0b82 0x1c7c15484470f9d 0x743d0428187ca)))))) (q (q (q (q (w 0xc8200ec26d0502 0x9b60a987590552 0x8fc12a81c1003a 0x88c014401d8f3e) (w 0xd441f281531706 0x30242a5402989b6 0x13ac27481cf0e0a 0x5e433b86c90af2)) (q (w 0x1ee40ab867f090e 0x11c4014875d0552 0xf9426d80d508da 0x1f1c3e287c90492) (w 0x8fc0008255003a 0x31412589bc803b 0x316000876b103a 0xa613080290f41))) (q (q (w 0x241c3828c310981 0x1b242388a0b1812 0x15e427584e90d86 0x19dc24380d50ab2) (w 0x1dbc15f817907fe 0x3141a884db0052 0x17043af402987ca 0xa6014815302ae)) (q (w 0x54c4a581391705 0x704014879e818b 0x7611f8255003a 0x43c1458b55124d) (w 0x8fc3d0402987ca 0x251c382803e81ab 0x1b1c36484e9039e 0x121c33b857908e2)))) (q (w 0x1a4c0bc83ff02ca 0xa0438f82b101aa 0xa426d835107ca 0xaa41908255003a) (w 0x1e4c3b9879f003a 0x1d8f32 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,1761333),(2,27203930345656096844718117),(3,38388006967746293205286972),(5,21104009731684090465375514200201494548),(6,954848893111279751),(8,1144053407936053374),(9,102),(10,1261025489527685125),(11,1035953266204942409),(14,1080987069294280757),(15,38387564191842029173121079),(17,38388006967746843095375945),(19,314474553079777631738218061849),(21,186922815889476),(22,8449383495065305981060),(23,109958679560256),(25,5608247083309310836769),(28,106115556941876),(29,38388006967746292936851536),(30,948300458099523999769880616984),(32,628943061604271150285919666249),(35,1761352),(36,100609676443681),(38,126457260597391),(39,104465886666804),(40,37783101282028116576018457),(41,38387453493357688700248089),(42,100613635973172),(44,255041339906525182220868722709),(45,1393938149488581111634877387827211124460429334),(46,1253440),(49,1589839393643266068),(53,4686036006804833083465),(54,4612194980716457140297),(56,34155475169369098644045873),(57,1744968),(59,1022627332334852472087108984886),(63,954831844841791513),(65,8377088290750525302017670955851849),(66,76775681912126303203033261),(67,4612172460519565484064),(68,844313494799597097621960376375),(69,6896266878941976721396569691299846),(70,117108525670452),(71,53802659772108899043024948),(72,1842040971433844782),(73,99135754595091017147949124),(75,4685981958111276752969),(77,8456552512),(78,38387564173822132971020313),(79,1393936787362151866221920289773963740274900998),(80,8052371654595078839079812725096469),(81,4685909891720541708343),(82,1270064574820999191),(83,4686022490508124348489),(84,3579060210200169848857),(85,1085493414815014964),(86,127008962437172),(87,9297731032431475728457),(88,7822284264151601283133),(89,126034095746025894562660358),(90,129661980063560699528552469),(92,38387896287281850008354895),(93,104465886789684),(95,4612194978516762591264),(97,1843324),(98,141574580437472459415200922998915148783641),(100,12013690932),(102,38388006967746293205229647),(107,314474553079800153585719427120),(108,1008889889078911009),(109,86321663205428),(110,959364588171845684),(111,4612122919274396745760),(112,4685909891720541683777),(113,4685864854623078293529),(114,1878068120661958733),(115,1945623764205535252),(116,117107988668468),(119,71946757364902677069259752321472208919),(121,38387896273766103323918406),(124,1787976884513071108),(125,37782068079683264107937804),(126,255041944849045820856086970372),(127,29319919442339125969518609),(128,118209782014004),(129,4685864854623413837849),(130,118209782145048),(132,38387896246749454301323311),(133,11611185204),(134,103366039732276),(136,97867541938228),(137,38386973832974677137874972),(138,106115557187636),(139,47834460495901),(140,2576121064631516120100024168710173),(142,103365100077108),(145,11074052148),(146,12282388532),(148,12550823988),(149,103916399468596),(150,15237433991081509568534),(151,139100905775156),(152,1270060728543567890),(153,2292184663456931848695686485114912),(154,450657327019078901515644575798),(157,103366375276596),(159,7084401000295847854108),(161,959372834509135924),(162,103915527053364),(163,100616321007668),(164,76169411045731338307141684),(165,26297272838396777641328665),(166,314466089639638480372145266710),(167,105559559422016),(170,1873559573902893073),(172,115465624213968196416708655),(176,38388006967742993730805780),(177,7707625171273862973942379900780590),(178,37782510954693659789369373),(179,2576175538829464428093154028568598),(182,139100905914420),(183,124807187562548),(186,124805576818740),(187,1974396),(189,123155503390753),(190,126037453139026698543071284),(192,38386973832963681350451225),(193,103366375145524),(194,869298640253255708),(195,1031430428077113396),(196,226507919171644),(198,959364588843016244),(201,314474553079777618542937489446),(202,117107988676660),(205,1031422181739896884),(207,126037453179559095189446708),(208,84122639843380),(209,125906363514932),(210,864791743836618804),(211,1035927981665927332),(212,1974336),(213,1031424930250530868),(214,1144014920733589556),(215,7047507517102942773384),(217,1031421082832273460),(219,33400768352283026146096829674994573406),(221,628946083992553136999522557980),(222,106115557154868),(223,14362312789),(225,314470925933311835586848808985),(226,255044968012293737145826770982),(228,14905793452761021947967),(229,5608481308422950846488),(234,125906699345972),(235,7707625171273715282887953038557212),(237,2089072),(239,12987016787980630335513),(240,1761304),(241,628949711139072977444857741366),(242,16980295892),(244,520012603719145905664127937556734982602768),(246,4685909891720541544480),(247,2576145825246207174063864964104224),(248,125909249589300),(249,1540278906820091926),(250,783716505653289012),(251,267917366304869876094748912471306516555154772466409542),(253,7416460416825209102481),(254,103364630306868),(256,4611978784842451255318),(257,139102516387892),(258,139098758209588),(259,131957436235919),(260,125908376657972),(262,309519165554800378403482951705),(266,752689609143123117229390110729),(267,1008892088639037473),(269,86321663098932),(271,1031441425274011700),(272,126035128849273411139567668),(278,14227914836),(281,4685968444562810036279),(282,68725181423645),(283,90169886793780),(284,1031432077814431796),(285,2535568626940816239302623504072724),(286,127246378958641327717777460),(288,4612194981816908292169),(289,3800484189480675475476),(290,314474553079777633937912414293),(291,15385615950513615413301),(294,124826276785102180816461828),(295,124826276857168573766492182),(296,4612068857384620294164),(297,15237582622516415488022),(298,704565),(299,945824577910313283531749818384),(300,2576106205723566224386490624090137),(301,6896266880453392277358437217140761),(302,15385147562958229348405),(303,5497566629863914766368),(306,279803768465896889575868178452),(307,1860056472474837047),(308,1022571721747150195295640870967),(309,2576145825548512370896274943565849),(310,85768416796701),(311,1416251145018596117159293548500164991338774548),(313,314473646016451016044577366048),(314,103366039601204),(317,38387195238936259928244256),(319,1139540462862303411),(321,983009018693437312647097892868),(322,13134568225872584286281),(323,126038966321514534566273076),(324,19042574141505591390339090),(325,6845628440),(326,314473646385435442613838282814),(327,15385156547615750807578),(329,7896062248092404195380),(330,4612122911576070422557),(331,90170222338100),(332,21103786620222760761853058180589027350),(333,886442145340542829720847048774),(334,4665449423243605317363020870631496),(335,1581180),(337,2535581006038756182690640905486368),(338,138001326964788),(340,1581209),(343,6973441285740873572384),(346,126454105686088),(349,7379269648765816676439),(350,1148518521367576628),(353,19345063877848428137775132),(354,37783433305404295186980889),(355,37478951172067865758367772),(356,38388006967746843095203917),(357,4543646026898238104786255187812372),(358,14362132566),(359,31435871731111196889497625),(361,38388006850642804872552468),(362,851280946833703076),(363,14093884498193162969135),(364,25692699076967891776733192),(365,32705069114395361951819970020581807262626342314052),(366,837766298721116212),(367,3481929),(369,139103053660317),(371,1878069769794977812),(375,1843264),(376,103366643712052),(381,208915598368821),(382,14363033724),(383,106115691372716),(384,106115690905654),(385,37783433354946641343520793),(387,69218825493248063675998260),(388,100059853537304),(389,314474553079809160784839688240),(391,573047636418829579376352487914780703793174),(392,1032552009625782557087707398188),(394,5111761500256114689549036125683736),(396,4169450606599229415441),(399,4685909891719199383577),(400,105563586043937),(401,106394844153009998137991200),(402,8486403077402335715352),(419,7896071240446439505981),(423,31435871776152142173732896),(432,37783433377473435775156301),(435,38387232159456451411697686),(437,1139528367697559616),(438,1035942826683719814),(446,12618144956902162473030),(448,217709342736460),(454,114860939934234693262360653),(458,224306412503116),(468,8322211925),(469,9408969986661927780404),(475,1585329197751148561),(480,702645111263600673),(481,224854020571180),(503,119687788577355255106830352),(511,436899197473046560),(513,1135012671898640540),(524,208915598630972),(529,108202919607636519708975187),(539,37783433354953239218593817),(555,123622995615123214654767129),(556,131954885132312),(561,4686022487209387999264),(564,4686035998007800332320),(573,4649007398023202455628),(587,786456),(589,29319919505398866802827289),(596,3210107310480587538436),(606,6936898554770341732061924385153049),(609,110513871945873),(610,108202919607636518232317959),(614,1481698022776799240),(642,126034354072502719557697556),(655,12544168818976674185222),(662,279807698175895012607363776544),(669,3579028655863706599444),(681,1085493417432350856),(690,1927607717301207090),(706,4685909891718997868566),(707,14093884498192760496175),(716,3579028655863706583048),(718,487303126885849985666127102890798314111020),(726,1585336894332985417),(731,1585320400517603353),(744,7707625167042216722877261944512518),(746,216055242866692),(747,257515709381291294091886379016),(748,34155954870289456265691158),(749,38388006841633956350369812),(750,213858904293420),(752,1126024165952250003),(753,123324453689200277686329425),(757,38388006895679900658098201),(758,187475122028604),(765,15089778950056423038980),(766,470472529852196690280275697737),(772,3449113),(774,3514649),(775,3547417),(779,3350811),(782,3547421),(785,11843201538727830822919),(786,3252517),(790,3252519),(795,4612235516961259929620),(796,15237402456538739040278),(797,279805582297442755326731616278),(801,15089724909611687182352),(803,220458121805900),(806,8449626715836416032917),(809,33853944789819433645621292),(814,3547447),(815,222657145061452),(818,118209782145156),(825,3547457),(827,4612172460518827065376),(837,2941257),(839,314473646274736963220564008998),(841,37783101282034713646039072),(842,13134824936549372452965),(843,1878068121400131634),(844,1896082519909613618),(845,33853243727977340482420752),(849,37782916814587380084842556),(858,3449189),(861,15200626082875104337956),(862,38388006882169101574660118),(863,2089056),(872,12819341489),(874,8486511133005321936967),(876,7379400274594278998037),(877,37782658542155949306093600),(878,3481957),(881,1035927980860309638),(883,3449191),(884,3481959),(888,279804977834492412866719129629),(891,34155954870293305093668937),(892,59485508672314747789346716269643661385),(893,9371972920119111884869),(895,108505778346419773397311553),(898,3481969),(904,8855473093258928529472),(905,309517654655852341341196681236),(906,12987016787980630630425),(909,3136320334185749331972),(911,29319661241973535297241117),(912,1531270607113789465),(921,13490077833),(935,117110202761270),(936,864776896871931929),(981,7674566190327676338225),(984,2231322579062905063612209149960214),(985,1585320400316342304),(987,1022593785491953435013056020567),(1043,12618036868861838114889),(1044,12618036870511105556559),(1045,1855536379099062297),(1049,1720444885033271358),(1050,1540282755446382614),(1054,5679297543922090788354788400824345),(1055,3416421),(1056,279807698323500494243930701892),(1058,3383639),(1059,1843272),(1064,3416445),(1065,37783101264009320020279328),(1068,37783433323428041827393568),(1072,139651466641432),(1073,14093884496544566927422),(1074,10330505479785952739345),(1076,38388006882169101775986713),(1079,186922815889428),(1081,3383679),(1082,3137917),(1084,1531271707766464537),(1087,8322285632),(1090,5637734424),(1091,6443040792),(1092,3800484194429417726025),(1095,8456732736),(1102,314474553005990651594350796861),(1103,31133566520765789206003734),(1104,139103254331488),(1106,3416405),(1107,34156213174254881670037540),(1108,228704928792608),(1109,27203967239144241109311494),(1110,3800421139085892173844),(1112,3579091736498885148704),(1115,3514721),(1118,3449173),(1122,226505905651744),(1124,99135754586070623149301765),(1125,14093884498192558989367),(1126,314474553079777614144219832368),(1127,208919893876844),(1128,38388006967746293205008422),(1135,3320765255823988736044),(1145,139101643718728),(1148,3579091736498884837398),(1152,140200551833772),(1154,3514709),(1155,3383655),(1156,1720444883154198590),(1159,222105241501740),(1160,15369281588),(1162,594280739471172763566899650624),(1164,100615582834820),(1165,1581168),(1166,1253462),(1169,3121509),(1171,1253460),(1174,3800421137435417001991),(1176,1855518784765788192),(1178,4612235510912603635741),(1184,3449175),(1185,1535796199658364981),(1187,3449161),(1188,257520848090832965900827885576),(1190,257520848090832965900962103304),(1192,38387195238940657437827097),(1195,15906218120),(1196,15385147569556373020745),(1198,108203030288100962167349295),(1199,106115557081140),(1201,4612235510914549940284),(1202,4612235510913610252320),(1203,11006173193),(1204,30226466255621554296102916),(1211,11806488200064608370720),(1213,11006255143),(1214,14093884491595690663998),(1221,15385071003414905397316),(1222,6715317487940734992405),(1226,3514711),(1229,562996687028002836),(1231,1589817399853654021),(1232,1531271707766267929),(1235,208915733127228),(1236,14093884496544566927454),(1237,99136086636478846428848196),(1240,8412616123095850721344),(1241,8855464076159572877366),(1245,3837386685925652897799),(1246,1585329197751541792),(1248,4612235510914549776416),(1249,188572754493472),(1250,314474552415622775944287592494),(1251,309517653216830649460676886550),(1252,28412966863738020437475350),(1256,1441249191900184608),(1257,314474553079768606944965091376),(1259,1139528367697477686),(1260,9297978754048064987190),(1261,1531279404348096585),(1262,4685981958111478079561),(1263,228712445124640),(1268,217707194990636),(1270,104465886683271),(1277,4686035980413802307616),(1278,208919893876858),(1279,8855464086055177527368),(1280,968374535333134468),(1282,111225344855152483302383633),(1283,38388006841633956014825497),(1284,562996687028002841),(1285,37783101318059662709833774),(1286,314470925933311840535187865622),(1288,3136315805293932101652),(1290,8412616117598292582454),(1291,15385147574503101579341),(1294,959372835784204340),(1298,9371594577066536345673),(1299,1819489987813892140),(1302,1878069769795043388),(1304,34156139369260888378179616),(1305,105559626096665),(1307,2072702),(1308,34155881083312061513515040),(1309,38387490413869084560539692),(1310,13134644792563942072388),(1316,1787975784867209222),(1318,34155733401262084925653017),(1322,108203546837467422882717769),(1324,1720480069539831902),(1327,8855473099851636269140),(1328,1035945576267300947),(1329,8855401035659521876039),(1333,15348186522466875359270),(1340,13208364209916567396390),(1342,3579051200253008257049),(1343,1711437685778686053),(1346,38386973832974677137874969),(1348,9298194926832661831741),(1349,9298059818841827450941),(1350,9298185943824139460677),(1355,1837530776884428881),(1358,4686035998008270110752),(1359,572010485097414688),(1360,1396163717401862163),(1361,1396149973036507155),(1362,1585336894333083680),(1368,1585329197751574560),(1370,3137817),(1371,14020097521898996146236),(1373,1720444884831576111),(1376,886453928013460644046087569431),(1377,886461786031288140784654999584),(1379,1646616),(1382,27204041026120535947534340),(1384,1720444884026351671),(1385,11806488233050628382752),(1389,33853944789827131569438764),(1392,186923084324932),(1396,37783433336941040001228877),(1399,15348159500319019548710),(1403,1616826354777866278),(1404,1824027674583752780),(1405,1783495277937418316),(1406,34155954825252360547803204),(1414,563012080190726176),(1415,255041340828965986292243947524),(1416,1585320400047841297),(1421,107599010100150317097787465),(1424,3579091736499086163988),(1425,1878069770868924493),(1427,51509674068472335329081600336944316420),(1428,4685909891720541372436),(1429,104465887019183),(1430,881501563393400308432514744324),(1431,1531279404347629573),(1436,38388006967749042185756752),(1437,38388006895679900456771609),(1438,38388006967746293205024828),(1440,38388006967746293205090369),(1442,13208377720165357969481),(1443,2400525),(1444,34156213156237183216386080),(1447,1531270608053706825),(1452,12544240880419002884121),(1457,14056873894463186116633),(1458,314473646385435442613838397520),(1460,1927610467892314174),(1466,13134590746619634556964),(1467,436899197472735254),(1468,1531276106215890964),(1469,12617964804669589348377),(1476,1873559573903253536),(1477,37783101282034714451451936),(1478,37782916796577929578676244),(1481,12618036865013211799574),(1482,1589817402269605913),(1489,12987016787982039588881),(1496,1135039063399170237),(1506,139653077254168),(1509,13134590742770001485897),(1513,38386715538020300621275180),(1515,886453928013460644046087569414),(1517,110513804173376),(1519,4686036005155297280032),(1522,1842018980395655174),(1526,1711436586065240109),(1527,1878069767647412269),(1529,4612235510914549817373),(1531,3579078225700204052500),(1539,69219341839931097863897173),(1541,115457101809203891151839319),(1552,1062975419631042697),(1554,139652338819167),(1568,5772050456),(1574,131948912214040),(1583,111225344864159682557190192),(1593,1783478785128718412),(1594,140200014872726),(1596,27203967239142594794635270),(1599,30830929165428868883472390),(1601,14093884498193834369086),(1602,38388006967746293205024816),(1608,103367843486942513972305945),(1615,124826276812127629019258942),(1617,37782252628212986168188974),(1622,38387453493357689371549721),(1623,38388006967746290789048373),(1626,314474552969101674194794111049),(1641,12618144960200965808201),(1643,1720444884026400827),(1646,14093884498193834369118),(1654,13208422760010325221414),(1664,1711436586065338397),(1667,14020088513049668362285),(1669,14093884496544365289527),(1674,170979897286676),(1677,208915598770227),(1680,13429734148748914294845),(1686,125905893957768),(1687,1711436585125814325),(1718,1842018978516606982),(1719,14093884496544566591535),(1729,96218408689800),(1733,9371648634557662142485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720998 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa63ee82a90ee1 0x1e8201fc36f1109 0x16ec3e440d58b76 0x1da415487d48273) (w 0x1f3c2e387f882f3 0x7943fc41c1888a 0x73e1d48003088a 0x720f2c4450f29)) (q (w 0x17ea0e7c255039e 0xf8454b801b03a6 0x2fdc07d825107d6 0x6e15f80d10e3e) (w 0x3463b182a90f9d 0x792111c58b0b9d 0x95400e879f0036 0x1e643b9826d039e))) (q (q (w 0x7622187948037 0x142c43982691905 0x1f64154876c839f 0x95408b801c83cb) (w 0x40c40f401b8036 0x6c3b9401d8fea 0x4c15d87988037 0xc3cb8a37022f)) (q (w 0x175211fc4450f42 0x18ac4d584010032 0x211403b8947104e 0x121401b86c30d8e) (w 0xf9426d8351129a 0x1de1d487948033 0x1e7c11f800305f9 0x45c12a423f8186)))) (q (q (q (w 0x6431d4117888a 0x9262e087a28033 0x27a08bc791022e 0x214c02d80f101ea) (w 0x8fc15984db07ca 0x954009879302ba 0x3dc00c405b822e 0x16c00987930c76)) (q (w 0x111408b815d04aa 0x1d6200cc79f0f32 0x111c3ac405b80ba 0x1f3200cc01900bb) (w 0x6204fc7610552 0x43c22840198886 0x1f7a078c0190006 0x22b207ac7e3004e))) (q (q (w 0xfe411780f90142 0x3c6078805a8143 0x5cc39384eb1a5d 0xacc4378251120a) (w 0x13ac2ac859c81f3 0x1ba4697859305f6 0xacc35786b310a2 0xf9457e832909b6)) (q (w 0x45e1fc86f708da 0x241c2c985591581 0xe24342868310a2 0x2f9408b8b93006e) (w 0x189431680a101f2 0x11b42388c73072a 0x2bf437b8329065e 0xd441f2879507f2))))) (q (q (q (q (w 0x643c982b309b6 0x1e5c3cc823f01e2 0x1e5201bc0130006 0x1e4c11f80190482) (w 0x1fca01bc013006e 0x7ec0db82ff1a5a 0x2e8c3a3822500ea 0x11cc4d48735116e)) (q (w 0x7ec3aa40a18aea 0x1e4418085c10f96 0x21e445286c5076e 0x6c3ca80a9013a) (w 0x1e6412a80370032 0x6403f401b80b6 0x1d6411f801b0033 0x109a00dc037089e))) (q (q (w 0x1e7a01bc42901fa 0xf741c2401b8036 0x11b46398c7900c2 0x1b1441388291622) (w 0x17d41fc86850d5e 0x2fbc18840618baa 0x292437a806104ba 0xfe4117892d17ca)) (q (w 0x34c0608a090566 0x1fe177801a80c3 0x1fa04ec4cd0711 0x62200cc23f0032) (w 0xacc26d878f0106 0x9540098847195e 0x1fe11f801b00fe 0x6c00c85bf1789)))) (q (q (q (w 0x9ca00cc79f00fe 0x172c3ed401b88ea 0x12f4096407f8b86 0x20e239884504a6) (w 0x62054c1a90031 0xacc23440f182ee 0x1e6412a80a901e2 0x43c0bd80190b92)) (q (w 0x1e8c00c85c90152 0x1fb2078c0190b7a 0x3f62de80f9888a 0x11e428a835701e5) (w 0x37e23680de81e7 0x1763ca80f100b9 0x1be208bc0f10eb1 0x1d82096c46d08e2))) (q (q (w 0x1844cd4173888a 0x4014881f06a2 0x28c1d480190a66 0x17400180f10f2e) (w 0x241c16f81f680c3 0x1a9c0c4c46d08e2 0x13644ed88890d42 0xfe4145817906a2)) (q (w 0x642de8060836f 0x163c2c3865280c3 0x285c39a82fb17da 0x15d4357899510a2) (w 0x14cc2de802906fa 0x1e5c1d483f90032 0x7de02e800301e2 0x12544448473036d)))))) (q (q (q (q (q (w 0x14cc145835103ee 0xc07887970032 0x30940e241b780ba 0x15b448c827d0316) (w 0x138425a84ad02fe 0x21445168d2f064e 0x3843e583a90566 0xc3cb801306a2)) (q (w 0x186030805d036e 0x1843578c25104d 0xd4407083f91032 0x11440db87970026) (w 0x174206847d06de 0x18600c85bd0006 0x11c427686e50df1 0x22243518a2d08da))) (q (q (w 0xd440708061065a 0x14cc0db82b30026 0x1e5c1d483f90032 0x3c424b805d0006) (w 0x13b44a1802a80c3 0xad2015c3a90666 0x5fe08b80610002 0x44c23986af006d)) (q (w 0xfe43f287ed048e 0x30411a817f00c2 0x1e5c1d4899b01a6 0x113c02e800301e2) (w 0x2a400c85bd022e 0x113c04f40378f32 0x57c52483ee8183 0x7b41ac89631336)))) (q (q (q (w 0x15d4070847301e6 0xacc03083f90a66 0x1e64054802b0752 0x1e5c02e80370032) (w 0x16f400987a30006 0xe08b844d0032 0x4e28884750b51 0x15142a383d50f55)) (q (w 0x65411b800e8033 0x8240d881b9008a 0xae0018911044e 0x6ca01bc219038d) (w 0xc10e819900ca 0xb540ce8194808b 0x244409281d50346 0x259c2eb405d8006))) (q (q (w 0x27744424061859e 0x1dc42e1876d00cb 0x10342e285bb0f32 0x1e5c22380010ed6) (w 0xb52054c7a10876 0x68c149816d03fe 0xc488812503aa 0x142c02987ba81a7)) (q (w 0x1fa43f387e30ef6 0x270c64840f18002 0x54c04b83510f8e 0x54126411788e6) (w 0x121436786c30c1e 0x1f1440d80f707ca 0x11cc0dd8153022e 0x9ac43f40158b4e))))) (q (q (q (q (w 0x203440587c109b6 0x111406980f1002a 0x422385c30406 0x171421d87970152) (w 0x1eea078c0030f42 0x45e3f387e312a2 0x1820afc44511e5 0x208c0a984db07ca)) (q (w 0x244410185bb0f16 0xc1a885c301ee 0x16ec06987ca80c3 0x3c40af844700c2) (w 0x10ec3cb87a10152 0x1e8407885c51142 0x1842dd881e80c3 0x18600087a101e2))) (q (q (w 0x12ba054c9150fa5 0x32406e40d382de 0x3c6001814281bb 0x242418b87b31945) (w 0x21cc33886cf05ae 0x6c302860d0c1e 0xc06e401b8aea 0x57e31c893081bb)) (q (w 0x6c40da86d113d9 0x10ec3cb417f833a 0xcfc5d884ae8363 0x1842c5823902ea) (w 0x82c0d341b38006 0xb720dbc403052a 0x45608a895f0432 0x1d5c39c80450289)))) (q (q (q (w 0x11cc08c80ff189a 0x3c20682f313ba 0x87c150820901ba 0x1d84000876b1222) (w 0x110c3cc8447088a 0x6dc3ab40ff8006 0x1db40d983e5011a 0x1e6407f87710b7a)) (q (w 0x1842c5875d0ec2 0x111422381b10002 0xc342218911043e 0x1140d940ff8006) (w 0x85c06c808d028a 0x244406e800f088e 0x57a022c0030412 0xbcc0a681170daa))) (q (q (w 0x87416e40d981ee 0x45e00181450256 0x82c1148a250529 0x45c3c58403034e) (w 0x162c2de80fd1022 0x110c10f800100c2 0x244406e800f061a 0x274207ec0030412)) (q (w 0x100c30681a70ce2 0x6cc05b808d0236 0x162c07b80d901fa 0x11140d8800100c2) (w 0x110c02280ff0542 0xc1868911043e 0x59408b8776808b 0xd444ee84730f8e))))))) (q (q (q (q (q (q (w 0x7c424580c481b3 0x107426d83e50eee 0x3f40d987c7011a 0x1eec3e0835101b2) (w 0x3c07f80450f8a 0x37410f82090886 0x6c40308911088a 0x1d7a022c0030002)) (q (w 0x18602284470056 0x1d842e089dd0051 0xa2c22384450ebe 0x1140d8806103ca) (w 0x20c41587788053 0x3c10f8473022e 0x37410487d70fba 0x4488802b0b7a))) (q (q (w 0x6c401480f7008a 0x11cc415402b8006 0x50c3f6877b0106 0x3dc02287cd0b82) (w 0x111448881b10052 0x170441140618006 0x259c04e40c58fb2 0x31426d83e5059e)) (q (w 0x40308351002a 0x6c401480f7008a 0x6cc04680b7088a 0xc488802b043e) (w 0x26c00a87e680c3 0x87c0d9808d00c2 0x1140008911088a 0xc01581b10052)))) (q (q (q (w 0x3c08a87d2802b 0x37410f82090886 0x11400a80031222 0x1b8a00ac05d0f1e) (w 0x2a72014c00f00de 0x11cc179811302ae 0x255c069402b8752 0xc48881b903ba)) (q (w 0x17600a8794808b 0xda030caa51079 0x1a409481b9008a 0x244401c8187021a) (w 0x5bc60340378006 0x164a037c003023a 0x181c428858f1a42 0x1ecc57c80610de6))) (q (q (w 0x2762d685750906 0xa1a062cd6d0a3d 0x11040df40d38006 0x542e1876d0fee) (w 0xac3ae40d98f42 0x1e5c227875f0ee2 0x16a06ec43f0b7a 0x246c06e40fd8056)) (q (w 0x1df201fc459007e 0xd4423980ab02ca 0x8b406887df0ff6 0x16f42208797002a) (w 0xac04f40ab8006 0x16f43d180a38146 0x1e5c06c803f0156 0xd4407040d18882))))) (q (q (q (q (w 0xc243e287bb0f96 0x1e5c2de80ab01a2 0xfc06c80010882 0xbc201fc79f0eb2) (w 0x472055c0030256 0x75c68d40d1860e 0x20c4e482f90e3a 0x3dc2ba84731676)) (q (w 0xa8403740838006 0xbd4144856481b3 0x2f405a82b70976 0x11a40708a9d17be) (w 0x5742ba84731652 0x27ea05ac00307f2 0x16f43d1857501b2 0xc02e815d1222))) (q (q (w 0x1e3c01f81770352 0x1863d98060807f 0x19b43388609116e 0x2cc30340bd82ba) (w 0x1e7a059c1210b32 0x2444037403f807e 0x54068406f8006 0xc9c12f40d18006)) (q (w 0x168425784b502ea 0x11043b083e501a2 0xea43cb87a11222 0x1e5c01f843f0006) (w 0x8e206cc05d0752 0x244403483910436 0x255c17440698006 0x8e409484af0722)))) (q (q (q (w 0x2444088811d02ea 0x277c04a40dd8006 0x44405b812705ce 0x71c115802d0252) (w 0x6d40fc804b03ea 0x2403381b9008a 0x14cc00082970052 0xc488803f061a)) (q (w 0xb9c05b81748013 0xf9424386c501a6 0xa840048761005b 0xc01f891101a2) (w 0x2602e80d9158e 0x12e001891101a1 0x6d40fc81f50641 0xa5c01480670372))) (q (q (w 0x25600180011222 0x240bd8009061a 0x241c14d400988fa 0x1b44361896508d6) (w 0xd440dc84871162 0x19c2e783a907f2 0xa43cb836b0542 0x2444220804b052e)) (q (w 0xaa4388828b002a 0x27c1f2805d0002 0x2423e8533089e 0xaa404a8003007e) (w 0x2a143cb40098eb2 0x4600885ce8053 0x19e186847d002a 0x1140da81f9038d)))))) (q (q (q (q (q (w 0x244405580690372 0xa8417340698006 0x4840648607021a 0x3437180570e66) (w 0x1e8403480dd016e 0x17401480670b76 0x14cc00080151222 0x10fc0ae830d021e)) (q (w 0xa6001803f0012 0x25f412c80bd0ef5 0x19a425a8873064e 0x173c18b85a1025e) (w 0x14cc23e85a705e6 0xc150815d061a 0x12c09787a080cf 0x8343c940958006))) (q (q (w 0xa4004803f012a 0x7ac077409580ba 0xc8c0b6853b0d9e 0x173c6c5878b07ca) (w 0x43c299847d0fda 0x27e001815d061a 0x1c5405b80e70fd5 0x19cc09488b70222)) (q (w 0x77418e82e90ce2 0x16ec20181a70416 0x1740338095013e 0x4488804b0542) (w 0xa401f815d061a 0x1d02014c0030012 0x1b1437183b700ea 0x276406e82e7001a)))) (q (q (q (w 0x275c0df8069131a 0xc340878911087e 0xa43de8001007e 0x19e0018009002a) (w 0x12d44de83271729 0x4bc2d08777012b 0x1ef4004815d007e 0x244402580290f76)) (q (w 0x27e001801500ce 0xa8404f802d0f91 0xfc0ae89110096 0x1eec00480150f7a) (w 0xa6001802900ce 0xdc3f780530ef9 0x17043fd8a5f087e 0xb60008533002a))) (q (q (w 0xa8401c82c50ef9 0xb43ef804b07ca 0x171c3fd87f90aea 0x1f3c00180150b82) (w 0xfac162402d802a 0x130c150877f0e92 0x15d43e8806f006e 0x10fc0df8911004e)) (q (w 0x22940aa40378006 0x1e2c26189a10eaa 0x1b8a033c7dd100e 0x31c00682d900ae) (w 0x1de406e8bdb01ee 0x19c2e087d10ea2 0x43c000801500d2 0x10fc0df858b1222))))) (q (q (q (q (w 0xfc0048029005a 0x281c3c2400d8006 0x1f5c53082a10072 0x342ba803700de) (w 0x400a843f037e 0x2401f8029005a 0x4bc2e7400d8006 0x25202bc0030072)) (q (w 0x1de42e787cd0b42 0x14cc2d380570ea2 0x136c005406788fa 0x6143f580c702a6) (w 0x4c204ac0030a16 0x96c09e861307fa 0x25943bd86d90c8e 0x187408789bd017e))) (q (q (w 0x22dc39188bd0e52 0x27e2ba85930e4e 0x11fc3bd84db1671 0x11bc505809f02a6) (w 0x21cc66e8ad10026 0x2542ba85930e3a 0x19c2e3895f03d6 0x12542d3850b00ae)) (q (w 0xa84016853308fa 0x4e00189110096 0x1e4202bc3e50545 0x19e001804b0072) (w 0x1f344de80c700c5 0x15a031c7510ef2 0x1fb43c581eb02a6 0x19c03185c112be)))) (q (q (q (w 0xa840168013111e 0xb12009c0030096 0xf9440e87850aea 0x1f5c3f385c70072) (w 0x12c15080130136 0xfc0148001001a 0x1dda006c0030012 0x19c15083e5058a)) (q (w 0xdc2ba806f0f76 0x17042e387cb0f92 0x1ef400087c5007e 0x343dc8009002a) (w 0xc08640098052 0x4e0018110801b 0x472014c00304e9 0xc046402d8006))) (q (q (w 0xfe00180e8806f 0x5c202bc0030191 0xc09240638006 0x1be001812880cf) (w 0x4ea046c003025d 0xc05d40958006 0x27e001813e8137 0x51a055c0030289)) (q (w 0xc0a440bb8006 0x346001816c8193 0xeaa069c00302f9 0xc0c140d98006) (w 0x38600182c681bb 0x13a074c0030319 0xc0cd404f8006 0x3fe00181aa81df)))))))) (q (q (q (q (q (q (q (w 0x72a086c0030359 0xc16141118006 0x45600181fc8227 0x80a08bc0030409) (w 0xc0d241198006 0x4760018b2c8237 0x2b2090c0030329 0xc04740ad8006)) (q (w 0x49600181a0811f 0x36a093c0031439 0xc0cf40db8006 0x4ae00182208253) (w 0x86a01cc0030071 0xc488412f8006 0x4ee001823c8263 0x15209ec0030525))) (q (q (w 0xc15240558006 0x48e0018122827f 0x42a024c0030091 0xc14b410b8006) (w 0x51600181d48287 0xaf20a3c0030345 0xc08041498006 0x53600181bc8203)) (q (w 0x1e62001c0030065 0x39404540338012 0xd6432a8d15114a 0x22e07b814b04e2) (w 0x1f5a072c5c90065 0x3943cf414b8002 0x55600a845081cb 0x33b20abc43d0065)))) (q (q (q (w 0x57e347855d15ee 0x5b600a84490fbd 0x22a0b7c009110d 0x1f3417988cd12f6) (w 0xfe415080f30b9a 0x11243f0804b0fce 0x5bc0df85750002 0x39424a813102da)) (q (w 0x57a045c1570066 0x3ce46682f312f6 0xc943b5875f0a16 0x142c26d80f282db) (w 0x1f3a079c2cd029e 0x1e720a7c22d0386 0x1c740b1416f8386 0x7ac23b81cf05ee))) (q (q (w 0x25c1a880b90f62 0x52c388809f0a16 0x53c1fc80e302de 0x15d40b680f301ee) (w 0x11342e285cd0f42 0x4c4000804b0542 0x3942998009002a 0x22c1b781570066)) (q (w 0xcc2df87a28013 0x492004c78f0012 0x4c400a876302fe 0xce0048147028a) (w 0x3a025c0550011 0x2409880ff0286 0x2408087590117 0x176c4308450812f))))) (q (q (q (q (w 0x1db408885c90b7a 0x1e5c1fc817f0116 0x4c400a8033012e 0x240a380b7028a) (w 0x942a940338096 0x26c08380eb0062 0x16f404281c70522 0xb540cb80ab087e)) (q (w 0x4c40568067002a 0xcc0878147028a 0x25a2042c79f0012 0x22f434d872100fa) (w 0x11bc07d87230746 0x27043bf89a70772 0xa8424a8b2912ca 0x1240a380b7028a))) (q (q (w 0x21402e80330012 0x1ff203ec04b0aea 0x51c05b807d0596 0x2ac087815506de) (w 0x17404282d5032e 0x19c098804b0066 0x2b6a03ec009028a 0xe8c2cb809783b2)) (q (w 0x241423885b70e4e 0x37c59080fb0d8a 0x201c3c582e710de 0x65c055807d1022) (w 0x19c24a85bd05aa 0x2dc0a282a10262 0x12c0048049028e 0x1f6019805d010a)))) (q (q (q (w 0x165c07d83a1012d 0x11c42db87270f0e 0x2c84362890500d2 0xb9c43780df02aa) (w 0x125403e880d1006 0x51c05b81450542 0xcc08780090092 0xce042804b00ba)) (q (w 0x19c07780db001d 0x1e1a034c009028e 0x208c09783f90bb6 0x17242df817f1006) (w 0x12c02e80850066 0x51c05b81450262 0x5343c840338012 0xcc004814500fb))) (q (q (w 0x65c06887a08067 0x514033813105aa 0xb9c5c440858012 0x1e4a04bc7670ec2) (w 0x27e17386c5137a 0x2144208855b1a01 0xdb404c40b9914a 0x10e40128079009a)) (q (w 0x31d436885b5008a 0x22c0a280ad0136 0x10fc326856b0202 0x4c400a8009028e) (w 0x1d2c2708018809b 0x17c25a8509040e 0x47c01880250b72 0x3b433282770866)))))) (q (q (q (q (q (w 0x183c05c8701009a 0x3ec26d80e700f6 0x27c3c0880b0fc6 0x173c0b48085012e) (w 0x19340cb856701a2 0x5402e843f05aa 0xa8409880ad00ce 0x14cc0a380b7028a)) (q (w 0x22c024830d0066 0x10f4004810100d2 0x1140f38c208033 0x9600481450262) (w 0x55401289010279 0xcc29981470b9e 0x12c2c58019061a 0x514098817f0116))) (q (q (w 0xb4c3b840258012 0x51c05b87970222 0x22c025805d0032 0x16fc098814502fe) (w 0x29aa018c009004a 0x1f8428580b909b6 0x26a022c8070efe 0x28340c980ed05d6)) (q (w 0xfe4081877b06a2 0x136c1a88aee809b 0x1343c587ed0172 0x743c24045808a) (w 0x122c0188045059a 0x9422485bf0c9a 0x5fc16a80690316 0x5400c805d0096)))) (q (q (q (w 0x51409880ad00ce 0xcc0048147016e 0x26004814500fa 0x4e01f81230025) (w 0x237c22b8ab51575 0x15d436d8ad3072a 0x2f418b831b039a 0xb200ac15d05e6)) (q (w 0x66097800f0246 0x7605b80ed0219 0x262a012cbcb169d 0xf0a018c33309ca) (w 0xb6a019c2c1055a 0x243cd403f89b2 0x2a7c13d8014808b 0x1e843c9815d05e6))) (q (q (w 0x1143c887950f3a 0xbcc54e404b8002 0x243ea881702ba 0x120c09586c4809b) (w 0x10ec025405d89b2 0x2802025c1e1087e 0x4bc05d810d0246 0x57402e405f8202)) (q (w 0x1ef43e287bb142a 0x12c02287b90f92 0x78421f843b0002 0x17600485a700be) (w 0x2a8c16b8563164d 0x73432e8873142e 0x1b14361899f072a 0x25dc56983170d9e))))) (q (q (q (q (w 0x15d400d809d08ae 0x204c0ae82f3017a 0x243ea87e5102e 0x181c36280608037) (w 0xc5c150806181a6 0xcb403f82f3017a 0x1a400a879080d3 0x14cc21f801b008e)) (q (w 0x10ec0f087950002 0x1f5c00a881c80d3 0x6c023806909b2 0x11bc23a843b0f2a) (w 0x14cc21f81e100ba 0x17c519878f0002 0xa200ac5a703c2 0xbac150804f025e))) (q (q (w 0x19c2ba84631382 0x5600a87968037 0x1b743628aa5007d 0x22941ee890705be) (w 0x24d201fc6a10d4e 0x2fcc0828af90392 0x1d843ab875d0db6 0x15d421f8c410ed2)) (q (w 0x4aa027c0090006 0x1e14362832d09b2 0x2fcc241877d0ef6 0x1ad4597811c80bb) (w 0x2444d38723117a 0x11bc57d83950c4a 0x1cbc16b406988ea 0x123426c812b00d2)))) (q (q (q (w 0x2d8c4d34069865a 0x1a4544878500f3 0x1743ca87930db6 0x4001804f008a) (w 0x252001c575087e 0x24140b5872713fa 0x1de40638b590486 0x1f3c3af802f0f72)) (q (w 0x15d400187d50fae 0x110421f804b0f42 0x5429980010876 0x1db2001c7970012) (w 0x31043b4876b048a 0x205200ac0090002 0x243f987e5041a 0x12e50a81e2805f))) (q (q (w 0xe2d380030b9d 0x95c14180cb10c9 0x181c39789771546 0x34c4f4866b0caa) (w 0x27ec15082a7056e 0x5ec179832d0aea 0x169c02f87c10212 0x11043b385330aea)) (q (w 0x1f8c26c843b0fe2 0x202c40487fd087e 0x1e2027c0090002 0x1f8c02787810572) (w 0x11043f88767087e 0x243fe88090876 0xc3e987a10b9e 0x141439740038b4e))))))) (q (q (q (q (q (q (w 0x3443180b702d6 0x169413f8573027e 0x2424038400d89ba 0x1c0c3988c5f19ae) (w 0x34171813b076a 0xbcc42084e109ca 0x137419683e50a16 0x1d8c3b0876d0eba)) (q (w 0x182006c48d011a 0x1fdc19684d904f6 0x13e179815d0fd2 0x1b0a030c0470f2d) (w 0x29344de80e104ce 0x63c03081330422 0x13c26b850b02be 0x57409b858b05e6))) (q (q (w 0x17c0468441001a 0x10fc2d381b1008a 0x13e00187970b86 0x139c1ca8d6d04dd) (w 0x2104237847509ca 0x142c1f2832d03de 0x1f1c3dd87bd09ae 0x1234006815d009e)) (q (w 0xd42d3805f008a 0x45c2e180190882 0xc3cb843f011a 0x36000879d0362) (w 0x2a7c1ca8d6d0015 0x2e285858b04f6 0x2be429682151291 0xbe42ee890f0c7e)))) (q (q (q (w 0x139c272800b05ee 0x12341f2850b1082 0x1cbc4ae81e88017 0x56c09486e50e02) (w 0x12341f2850b0016 0x1c444d887b90fb2 0x1f5c3e7875f0f9a 0x6401a8441001a)) (q (w 0x408b805f011a 0x1142e185a7087e 0x2400187970362 0x33c2728b0e8017) (w 0x9944208a39069e 0x1d8c3ab832d0de2 0x1841f284410782 0x12343cf84d70a16))) (q (q (w 0x1e5c0d880450b86 0x43ce800b0006 0x2d6401f8a7c801b 0x206c3fb8787065a) (w 0x29f43b9403f8fd2 0x11c1f28795065a 0x170c022815d007e 0x43cb843f0b16)) (q (w 0x2c00181b1001a 0x1faa001c7990f22 0x4005c7e5053a 0x543d0400d8012) (w 0xe5404480c4802b 0xb2401d80a708de 0x142c1f288170aea 0x169c02580af0012))))) (q (q (q (q (w 0x1ac40e403f8012 0x1e5400a803f1026 0xd400680170876 0xe402f81150032) (w 0x10fc15480010b4e 0x24001891b0b96 0x2e004800a801b 0x1e2200ac2a90029)) (q (w 0x243fc8a8d14fa 0x241c43981588073 0xb143618b490066 0xe543c181df02a6) (w 0x29c01182c908de 0x15d41f2850b0076 0x5401c80410012 0x10ec005801707ca))) (q (q (w 0x10fc00085a7001a 0x24001891b0b96 0x1f8c26c80228017 0x2c404880b0f42) (w 0xc21f80011236 0x1e5c00185c70012 0x2e09189188007 0x6fc3d085c31899)) (q (w 0x2072006c0030842 0x1e4200ac7db12a2 0x360068003063e 0x170c3ed80550f91) (w 0x1daa006c00d0f3e 0x232c2238769007a 0x24000800308e6 0x8c223875e8047)))) (q (q (q (w 0x14545e94023801a 0x11a402985850582 0x1d443bc8b7710b2 0x1f5407b857508e6) (w 0x1592019c0090bd6 0x232441982630952 0x20fc16f87351636 0x64435786b3132a)) (q (w 0xd4444f83671922 0x123422287cd09b2 0x3dc2f587d50fae 0x400184730046) (w 0x8e004800d0aea 0x292015c02b0ec5 0xe54153828f0c2e 0x341c28a8a3b085a))) (q (q (w 0x136465a835119a6 0x28c3ef822d0fe6 0x22dc1c6802b089e 0x1cc439a88511282) (w 0x11cc4658bf30e5e 0x1f3a015c0090aea 0xae001802b01fa 0x1a5c35e82630105)) (q (w 0xfe441a81370d5e 0x1f5c3e7848d0066 0x11cc07b85eb009a 0xac2ba858b0006) (w 0x8e00680010046 0x19c2fe803d14b1 0x1da43b5875d02e6 0x111c004800108e6)))))) (q (q (q (q (q (w 0x26541758b688057 0x3b40cb842d04f2 0x19c086835101d2 0x169c40987c30fca) (w 0xa2019c009006e 0x2272014c037055e 0xd442348cb507fe 0x19c3e287bb09b2)) (q (w 0x401988590052 0x11cc2ba844502ba 0x1f941a881648053 0xce00488130f06) (w 0x1cc401a86e717ad 0x197c41981210c5e 0x12341ff82eb0192 0x13641a885fd04e6))) (q (q (w 0x21645f9877b0f0a 0xa409a80670066 0x4239815d088a 0xa601585750b16) (w 0x23242168cd31599 0x1a0c3618941071a 0x20cc64f87310e3a 0x17f465a82eb0a2a)) (q (w 0x11143e684d906a2 0x1f543dc87d700ce 0xc239802b0052 0x3400485750002) (w 0x113c3ab40298046 0x2fcc3c780490036 0x22243dd402b8aea 0xde00487c30f8a)))) (q (q (q (w 0x12400d805d0065 0x4239802b006e 0x30200dc7950aea 0x1f543af828b1112) (w 0x2423987950036 0x1ef405a87c48037 0x2ca400e88f88057 0x1e5423985a707f2)) (q (w 0x6c000815d0056 0x8c01487910006 0x32b2006c91b001a 0x57407b81810532) (w 0xbcc006800308e6 0x103403280028037 0x111c3b5401d801a 0x1de200ec001003a))) (q (q (w 0x1f5c08c850b00a6 0xc00e801b002a 0x1f9200ac001001a 0x4409844513ba) (w 0x1543dd401d8012 0xc0e080a88047 0x1543e240298002 0x1114011402b8002)) (q (w 0x1034014802b13ba 0xc00680150a66 0x3429985a70446 0x1f3c00d8884802b) (w 0x340df822d13ba 0x6e00a80030842 0x1ef402487b71189 0x135c3e784730036))))) (q (q (q (q (w 0x340df822d0fe6 0x2400a80030842 0x169c00685330446 0xa2a00dc29f002b) (w 0x190a011c40d00ca 0x1c741f585e3039a 0x4241278b6501ae 0x1e14014c00709ae)) (q (w 0xae271857508e6 0x5ac3ce824f0d75 0x138c21b802b01e2 0x42ba8473003a) (w 0xae186802301ee 0x49c3e289dd0e9d 0x11140dd40338002 0x7427184370066))) (q (q (w 0x15d429984730b4e 0xac18680230002 0x5400680030036 0x21cc605828a803b) (w 0xc340bc8a7f0e3a 0x9c40940238012 0x1fd2015c0090fe6 0x11cc07b801f0052)) (q (w 0x7e01584e30aea 0x3d43de80a10ef9 0x138c21b89dd004e 0x7c23985750056) (w 0x7400d80230002 0xc0068015061a 0x53405b80dc804f 0x9c11687c502c2)))) (q (q (q (w 0x6c0118001003e 0x3400a830d003a 0xa12001c7990006 0xa006c58f1246) (w 0xa00ac797087a 0x340200dc79f0b92 0x204c1798c8310ea 0x15d400d87c30f06)) (q (w 0x842ea401d8012 0x2a8451e84a30d3a 0x2ba432e883f07da 0xa3439b872f0426) (w 0x11f41798d0b190a 0x33427185750006 0x1bfc52a848d0a16 0x5400d8b4106b2))) (q (q (w 0x862218002803f 0x1e145448151138d 0x7e26b801e8047 0x5417980f70046) (w 0x8e00d87a109c6 0xa013c0770029 0x7c3b54029889a 0x9c00d80450052)) (q (w 0xa43ae40278002 0x6a013c021004e 0x30c001401f803e 0x250463f8b7a8053) (w 0xd4185873109ba 0x6403885131ade 0xa8415389c5022a 0x7c17985750036))))))))) (q (q (q (q (q (q (w 0x54434847708f2 0x59c11880708033 0x11e423b801913a6 0x1fd4530886906c2) (w 0x108407b8045003e 0x15d4000801b002a 0x8401480270f1e 0x1ef408187768033)) (q (w 0x162c00c801d0046 0x5401380010052 0x108c34c40198042 0x1c743918263120e) (w 0x2adc59e800711a2 0x135c2858575002a 0x229a003c48d0036 0xc0c08981cd03a2))) (q (q (w 0xfe428581090466 0x138c26b848d000e 0x543ea87cf0296 0x1734004801b0aea) (w 0x1e3c014800300b6 0x252003c0190042 0x1cbc150883f0d2a 0x9e41758c83167a)) (q (w 0x135c37f8a790316 0x138c00380670a16 0x1143ce80290036 0xbbc00140078002) (w 0xc438d4003800e 0x121c06783550d8a 0x1bc41328a39069e 0x1e1f2832d09ae)))) (q (q (q (w 0x115c0128ae10729 0x1b1430788a5107e 0x57419687150d9e 0x2d143458092802b) (w 0x662468015802a 0x6e15382ed062d 0x76238835702c9 0x48400780d90bc1)) (q (w 0x19c1828b2a803f 0x8e00187a28043 0x240408581af0129 0x67413e82790086) (w 0x19c00980e9003e 0x2c8c36240138042 0x83c187401f9562 0x138c3498b0d1462))) (q (q (w 0x5744de86c707ca 0x2c8c0f985d0804b 0x188c422863910a2 0xfe418d86690cd6) (w 0x2e4454402781ee 0x2054404878307ca 0x21ba014c0090fca 0x165c05b8723117a)) (q (w 0x13640c488888057 0x206c53186a10d4e 0x1143c9806d13b6 0x10843cc83a907f2) (w 0x16f40008927123a 0xc011844f089a 0x1f9c04787e88063 0x1d62019c0090fca))))) (q (q (q (q (w 0x6646c140318062 0x42c09181c7001e 0x71a007c06f00ae 0x6d40dc819903ba) (w 0x1bc007802d0dc6 0x8a007c001011e 0x1cc3ca402d81aa 0x400b8024806b)) (q (w 0xc4016803501ee 0x16f43cf80450012 0x963c781b10046 0x1e5401284430f31) (w 0x9402381be804b 0x170c00a8822805b 0x1bec412848d09b2 0x43e5881f1032))) (q (q (w 0x940df843f0062 0x560048003005a 0x2a3400c403583b6 0x2400b881d102e) (w 0xc400080350b76 0xb401281bf087e 0x5600a8139002a 0xddc27780590165)) (q (w 0x131425f84c1001a 0x1bf41ca851d0aee 0x6c22b85b71586 0x19ac30386c50dca) (w 0x76c011400d8256 0x28442ec88aa802f 0xfe407b80871376 0x7c27184d700c2)))) (q (q (q (w 0x5c018815d008a 0x9a00cc025002a 0x804038865f144e 0x126c07b808708e2) (w 0x400c8a61059a 0x7c2718b0d081a 0xc40ae8047008a 0x660128015002e)) (q (w 0x165c2a3850f0121 0x1c143938071072a 0x1a9c48284710af2 0x2dc4378b8d0c6e) (w 0xfe40438075001e 0x10fc18c87bf0e82 0x1eec4d9801f09ae 0x643e187c50f8e))) (q (q (w 0x94018815d0002 0x2401185bd002a 0x13641a7800c801f 0x1b6c196881b091a) (w 0x574206802f1716 0x1f1a006c00306de 0x3c00687c31716 0x57400a80230b7a)) (q (w 0x2401280310002 0x3435f8022801b 0xc07c87fa801b 0x25408a8148801f) (w 0x5600680210156 0x1ad451e80050945 0x7405f85970e46 0x21c00a877d0162)))))) (q (q (q (q (q (w 0x135c271843f0fde 0x1fd43f987df091a 0x3c2dd80130ff2 0x1240008493061a) (w 0x160048017001a 0xc343f6843f0021 0x138c015400f8006 0x1dac3b482b9011e)) (q (w 0x4600487970eae 0xe040e9862500c5 0x22f435a8b790946 0x8ec1ed8723066a) (w 0x19dc2cb8b8d01f6 0x7c24684d7018e 0x20043bf834709c6 0x44024830d0ffe))) (q (q (w 0x5421f844f037e 0x11f4299840d001e 0x340338017000a 0x25200cc0090002) (w 0x24140b58727119e 0x23c05b886f0e26 0x138c1fc806709ae 0x2a242f689a08037)) (q (w 0x114271801b0f0a 0x113c0df80110032 0x540338001087e 0x5c299800f0b76) (w 0x14206800d08fa 0x18c5a380808023 0x5045ba8a0503a6 0xcd430e86b50e0a)))) (q (q (q (w 0x1ca439187250666 0x135c05b85970476 0xcc4ff877b1516 0x443f587e50fce) (w 0x103400785bb002a 0x400b8533000a 0x11f4006804900ce 0x2c434940058012)) (q (w 0x543fc87f70fe6 0x8c2dd85bd0026 0x1240008493061a 0x3e0048005001a) (w 0x2414393841908f5 0x1e2c3b882b916b2 0x4b4403805f0882 0xd3c36286e50906))) (q (q (w 0x170c41286db0256 0x1bec00680491046 0x207c26c800f06de 0xc00288190002) (w 0x17c0df40118012 0x4400382410f16 0x124000881f1032 0xc0078005001a)) (q (w 0x460ed80078012 0x2ec08d800b0629 0x1e0c05b80c70572 0x121c36289590052) (w 0x543d0801107ca 0x3c00385bb0b7a 0xc3423e800506de 0x16004800d0092))))) (q (q (q (w 0xc3401180130f29 0x2400680010926 0x1c21e81be800f 0x1fb42e488230482) (w 0x207c40c88110892 0xc00380050002 0x11243cc400b8012 0x2022006c793000a)) (q (w 0x3e004880b0482 0x243b482410ed5 0x14412087848013 0x3c2268009008a) (w 0x543d0800d002e 0x14003800b0b76 0xc12487910002 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h20 h28 h44 h46 h58 h59 h64 h79 h92 h116 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u124 := (R (R (R Z3978 u15 15) u60 60) u79 79)
  have u128 := (R u124 (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) 124)
  have u108 := (R u124 (R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123) 124)
  have good : Claims4 f s2720998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4126,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1167 85),(R u57 Z2080 57),Z3427⟩,⟨(R Z270 u5 5),(R Z1393 u123 123),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3651⟩,⟨Z541,Z1586,Z2799,Z3827⟩,⟨Z926,Z1837,(R u121 Z3137 121),Z3952⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4163,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1220 84),Z2170,Z3473⟩,⟨(R u1 Z408 1),Z1500,(R Z2562 u58 58),Z3707⟩,⟨(R (R Z591 u28 28) u44 44),(R u128 Z1642 128),Z2837,Z3875⟩,⟨(R u84 Z972 84),(R u37 Z1908 37),(R u128 Z3199 128),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1280 121),(R u124 (R u108 Z2259 108) 124),Z3546⟩,⟨Z469,Z1520,(R Z2616 u59 59),Z3756⟩,⟨(R Z697 u46 46),Z1757,Z2871,Z3902⟩,⟨(R u85 Z1060 85),(R u37 Z1971 37),(R u128 (R u124 Z3297 124) 128),Z4056⟩⟩,⟨⟨(R Z162 u20 20),Z1341,Z2374,Z3598⟩,⟨Z497,Z1545,Z2753,Z3783⟩,⟨(R Z798 u15 15),Z1797,(R u57 Z2927 57),Z3928⟩,⟨(R u85 Z1107 85),Z2025,Z3326,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4133,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1180,(R u121 Z2106 121),Z3434⟩,⟨(R (R Z352 u69 69) u79 79),(R u21 Z1458 21),(R u128 (R u108 Z2480 108) 128),Z3656⟩,⟨Z558,(R Z1603 u79 79),Z2806,Z3832⟩,⟨(R Z934 u81 81),(R Z1843 u44 44),(R Z3155 u117 117),Z3959⟩⟩,⟨⟨(R u65 Z65 65),(R u84 Z1227 84),(R (R Z2193 u44 44) u59 59),Z3496⟩,⟨(R u65 Z434 65),Z1506,(R Z2567 u58 58),Z3713⟩,⟨(R u108 Z606 108),Z1723,Z2850,Z3879⟩,⟨(R u84 Z1016 84),(R u101 Z1932 101),(R (R Z3232 u59 59) u64 64),Z4038⟩⟩,⟨⟨(R u65 Z125 65),Z1305,(R u124 (R u108 Z2266 108) 124),Z3563⟩,⟨Z473,Z1527,Z2633,Z3761⟩,⟨Z722,(R Z1763 u97 97),(R Z2883 u64 64),Z3908⟩,⟨Z1076,(R u101 Z1987 101),(R u128 (R u124 Z3307 124) 128),Z4063⟩⟩,⟨⟨(R u84 Z177 84),Z1358,Z2379,Z3614⟩,⟨Z505,Z1550,Z2767,Z3789⟩,⟨(R Z826 u79 79),Z1811,(R u121 Z2941 121),Z3932⟩,⟨Z1128,Z2030,Z3333,Z4110⟩⟩⟩,⟨⟨⟨⟨Z35,Z4140,Z35,Z35⟩,Z1197,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3445⟩,⟨Z396,(R u85 Z1475 85),(R u121 Z2516 121),Z3665⟩,⟨Z566,Z1609,Z2814,Z3840⟩,⟨Z956,(R u108 Z1859 108),(R (R Z3180 u58 58) u64 64),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1248 57),(R u108 Z2201 108),Z3506⟩,⟨(R u65 Z447 65),Z1512,(R (R Z2591 u116 116) u122 122),Z3719⟩,⟨(R (R Z644 u5 5) u15 15),Z1728,(R Z2858 u117 117),Z3883⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R u101 Z1939 101),(R u128 Z3239 128),Z4042⟩⟩,⟨⟨(R u65 Z129 65),(R Z1313 u58 58),(R u108 Z2271 108),Z3570⟩,⟨Z478,Z1536,(R (R Z2642 u116 116) u123 123),Z3769⟩,⟨Z789,Z1773,(R u128 Z2894 128),Z3914⟩,⟨(R u21 Z1081 21),(R u101 Z1998 101),Z3317,Z4069⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z1366 u28 28) u59 59),Z2387,Z3618⟩,⟨Z516,Z1558,(R Z2776 u53 53),Z3810⟩,⟨(R (R Z904 u17 17) u20 20),Z1819,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3939⟩,⟨(R u21 Z1133 21),Z2044,Z3341,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4147,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1213 84),Z2152,Z3454⟩,⟨Z403,(R u85 Z1487 85),Z2548,Z3680⟩,⟨(R Z587 u44 44),(R Z1630 u64 64),Z2826,Z3866⟩,⟨(R u84 Z968 84),(R u101 Z1891 101),(R u128 Z3186 128),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1268 121),(R Z2222 u123 123),Z3522⟩,⟨Z460,Z1516,Z2604,Z3735⟩,⟨Z677,(R Z1735 u33 33),Z2863,Z3895⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R u37 Z1960 37),(R Z3263 u123 123),Z4050⟩⟩,⟨⟨Z146,(R (R Z1337 u92 92) u122 122),(R Z2299 u46 46),Z3577⟩,⟨Z488,Z1540,Z2650,Z3776⟩,⟨Z794,Z1785,(R u57 Z2923 57),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u21 Z1086 21),Z2017,Z3321,Z4075⟩⟩,⟨⟨Z189,(R (R Z1389 u92 92) u123 123),Z2399,Z3635⟩,⟨Z528,Z1571,Z2792,Z3820⟩,⟨(R u84 Z922 84),Z1828,(R u57 Z3112 57),Z3946⟩,⟨(R u85 Z1156 85),(R u57 Z2067 57),Z3375,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4129,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1168 85),(R u121 Z2096 121),Z3428⟩,⟨Z284,Z1447,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3652⟩,⟨Z546,Z1592,(R Z2802 u117 117),Z3828⟩,⟨Z927,(R Z1839 u44 44),(R u121 Z3138 121),Z3953⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4164,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z1221 84),Z2181,Z3488⟩,⟨(R u1 Z411 1),Z1501,(R Z2563 u58 58),Z3708⟩,⟨(R u108 Z598 108),(R u128 Z1647 128),Z2838,Z3876⟩,⟨Z980,(R u37 Z1909 37),(R u128 Z3200 128),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1282 u81 81),(R u124 (R u108 Z2261 108) 124),Z3551⟩,⟨Z470,Z1521,(R Z2618 u59 59),Z3758⟩,⟨Z717,Z1758,Z2872,Z3903⟩,⟨(R u85 Z1062 85),(R u37 Z1974 37),(R u128 (R u124 Z3301 124) 128),Z4057⟩⟩,⟨⟨(R Z164 u20 20),Z1352,Z2375,Z3602⟩,⟨Z499,Z1546,Z2764,Z3784⟩,⟨Z814,Z1799,(R u57 Z2928 57),Z3929⟩,⟨(R u85 Z1108 85),Z2026,Z3327,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4134,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,(R Z2112 u97 97),Z3436⟩,⟨Z372,(R u21 Z1461 21),Z2488,Z3658⟩,⟨(R Z559 u79 79),(R Z1604 u79 79),Z2811,Z3833⟩,⟨Z936,(R Z1844 u44 44),Z3158,Z3960⟩⟩,⟨⟨(R u65 Z67 65),Z1232,(R (R Z2194 u44 44) u59 59),Z3500⟩,⟨(R u65 Z440 65),Z1507,Z2586,Z3715⟩,⟨(R Z612 u92 92),Z1724,Z2851,Z3880⟩,⟨(R u84 Z1021 84),(R u101 Z1934 101),(R (R Z3233 u59 59) u64 64),Z4039⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1310 u28 28) u58 58),(R u108 Z2267 108),Z3564⟩,⟨Z474,Z1529,Z2636,Z3762⟩,⟨Z723,Z1765,(R Z2884 u64 64),Z3909⟩,⟨(R u21 Z1077 21),(R u101 Z1995 101),(R u128 (R u124 Z3308 124) 128),Z4064⟩⟩,⟨⟨Z178,(R (R Z1363 u28 28) u59 59),Z2382,Z3615⟩,⟨Z507,Z1553,Z2768,Z3791⟩,⟨Z883,(R Z1813 u97 97),(R u121 Z2942 121),Z3933⟩,⟨Z1129,Z2031,Z3335,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4141,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1202,(R (R Z2141 u44 44) u58 58),Z3446⟩,⟨Z400,(R u85 Z1478 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3666⟩,⟨Z567,Z1620,Z2815,Z3841⟩,⟨(R (R Z957 u17 17) u20 20),(R Z1867 u116 116),(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1251 57),(R u108 Z2203 108),Z3517⟩,⟨(R u65 Z449 65),Z1513,(R Z2592 u122 122),Z3721⟩,⟨Z650,Z1729,Z2859,Z3884⟩,⟨(R (R u84 Z1038 84) u116 116),(R u101 Z1941 101),(R u128 Z3246 128),Z4046⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1314 u28 28) u58 58),(R u37 Z2287 37),Z3572⟩,⟨Z479,Z1537,(R (R Z2644 u116 116) u123 123),Z3773⟩,⟨Z790,Z1774,(R u128 Z2900 128),Z3916⟩,⟨(R u21 Z1082 21),(R u101 Z2000 101),Z3318,Z4070⟩⟩,⟨⟨(R u84 Z184 84),(R Z1367 u59 59),Z2388,Z3619⟩,⟨Z520,Z1560,(R Z2777 u53 53),Z3816⟩,⟨(R (R Z906 u17 17) u20 20),Z1821,Z3105,(R (R Z3940 u15 15) u79 79)⟩,⟨(R u21 Z1140 21),Z2055,Z3351,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4150,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z1214 84),(R u108 Z2156 108),Z3456⟩,⟨Z404,(R u85 Z1488 85),Z2553,Z3689⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1631 u28 28) u64 64),(R Z2829 u53 53),Z3868⟩,⟨(R u84 Z969 84),(R u101 Z1895 101),(R u128 Z3188 128),(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1271 121),(R u124 (R u108 Z2252 108) 124),Z3524⟩,⟨Z462,Z1517,Z2606,Z3737⟩,⟨Z683,(R Z1737 u33 33),Z2865,Z3896⟩,⟨(R u21 Z1044 21),(R u37 Z1961 37),(R u128 (R u124 Z3291 124) 128),Z4053⟩⟩,⟨⟨Z150,(R (R Z1338 u92 92) u122 122),Z2325,Z3578⟩,⟨Z491,Z1542,Z2653,Z3778⟩,⟨Z795,(R Z1787 u33 33),(R u57 Z2924 57),Z3923⟩,⟨(R u85 Z1103 85),Z2019,Z3322,Z4077⟩⟩,⟨⟨Z247,(R (R Z1390 u92 92) u123 123),(R Z2408 u15 15),Z3644⟩,⟨Z532,(R Z1577 u15 15),Z2796,Z3823⟩,⟨(R u84 Z923 84),Z1830,(R u57 Z3117 57),Z3949⟩,⟨(R u85 Z1157 85),(R u57 Z2070 57),Z3380,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4131,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1170 85),(R u121 Z2100 121),Z3432⟩,⟨Z287,(R u21 Z1449 21),(R (R Z2460 u44 44) u64 64),Z3653⟩,⟨Z548,Z1597,(R Z2803 u117 117),Z3829⟩,⟨Z928,(R Z1840 u44 44),(R u121 Z3144 121),Z3954⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4167,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z1225 84),Z2188,Z3491⟩,⟨(R u1 Z417 1),Z1503,(R Z2565 u58 58),Z3710⟩,⟨(R u108 Z600 108),(R Z1653 u92 92),Z2839,Z3877⟩,⟨Z982,(R u37 Z1911 37),(R Z3209 u122 122),Z4034⟩⟩,⟨⟨(R u65 Z117 65),Z1288,(R u124 (R u108 Z2263 108) 124),Z3557⟩,⟨Z471,Z1524,(R Z2619 u59 59),Z3759⟩,⟨Z718,(R Z1760 u97 97),(R Z2880 u64 64),Z3906⟩,⟨(R u85 Z1066 85),Z1983,(R u128 (R u124 Z3302 124) 128),Z4058⟩⟩,⟨⟨(R u84 Z173 84),Z1353,Z2376,Z3610⟩,⟨Z502,Z1547,Z2765,Z3786⟩,⟨Z816,Z1801,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3930⟩,⟨(R u85 Z1109 85),Z2028,Z3328,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4137,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1190,Z2117,Z3437⟩,⟨Z386,(R u21 Z1467 21),(R u57 Z2490 57),Z3661⟩,⟨(R Z560 u79 79),Z1606,Z2812,Z3835⟩,⟨Z953,Z1848,Z3167,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z68 65),Z1235,(R (R Z2195 u44 44) u59 59),Z3501⟩,⟨(R u65 Z441 65),Z1510,(R (R Z2588 u116 116) u122 122),Z3716⟩,⟨(R (R Z639 u5 5) u15 15),Z1726,(R Z2855 u117 117),Z3881⟩,⟨(R u84 Z1027 84),(R u101 Z1937 101),(R (R Z3234 u59 59) u64 64),Z4040⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1311 u28 28) u58 58),(R u124 (R u108 Z2268 108) 124),Z3566⟩,⟨Z475,Z1532,Z2639,Z3763⟩,⟨Z777,Z1770,(R Z2885 u64 64),Z3910⟩,⟨(R u21 Z1078 21),(R u101 Z1996 101),(R u128 (R u124 Z3309 124) 128),Z4067⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z1364 u28 28) u59 59),Z2383,Z3616⟩,⟨Z512,Z1554,Z2770,Z3792⟩,⟨Z901,(R Z1814 u97 97),(R u121 Z2943 121),Z3936⟩,⟨(R u21 Z1130 21),Z2033,Z3337,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4144,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1203 u20 20),(R (R Z2142 u46 46) u58 58),Z3447⟩,⟨Z401,(R u85 Z1481 85),Z2541,Z3668⟩,⟨Z570,(R (R Z1628 u28 28) u64 64),Z2823,Z3854⟩,⟨(R (R Z959 u17 17) u20 20),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3183 u46 46) u58 58),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨Z88,(R Z1256 u17 17),(R u108 Z2205 108),Z3519⟩,⟨Z455,Z1514,(R (R Z2593 u116 116) u122 122),Z3722⟩,⟨(R (R Z670 u69 69) u79 79),Z1732,Z2860,Z3885⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),Z1958,(R u128 Z3247 128),Z4048⟩⟩,⟨⟨Z139,Z1331,(R u37 Z2294 37),Z3574⟩,⟨Z480,Z1538,(R (R Z2645 u116 116) u123 123),Z3774⟩,⟨Z792,Z1775,(R u128 Z2905 128),Z3917⟩,⟨(R u21 Z1083 21),Z2011,Z3319,Z4071⟩⟩,⟨⟨(R u84 Z186 84),Z1378,Z2390,Z3620⟩,⟨Z521,Z1562,(R Z2778 u53 53),Z3817⟩,⟨(R u84 Z920 84),Z1824,(R u57 Z3106 57),Z3944⟩,⟨(R u21 Z1142 21),Z2057,Z3352,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4152,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z1215 84),(R u108 Z2158 108),Z3458⟩,⟨Z405,(R u85 Z1490 85),Z2557,Z3690⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1632 u28 28) u64 64),(R Z2830 u53 53),Z3873⟩,⟨(R u84 Z970 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3193,(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1274 121),(R u124 (R u108 Z2255 108) 124),Z3525⟩,⟨Z463,Z1518,Z2613,Z3739⟩,⟨(R Z694 u46 46),Z1754,Z2866,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u21 Z1050 21),(R u37 Z1969 37),(R u128 (R u124 Z3295 124) 128),Z4054⟩⟩,⟨⟨Z156,(R Z1339 u122 122),Z2365,Z3579⟩,⟨Z495,Z1543,Z2659,Z3780⟩,⟨Z796,(R Z1788 u33 33),(R u57 Z2925 57),Z3924⟩,⟨(R u85 Z1104 85),Z2022,Z3323,Z4078⟩⟩,⟨⟨Z258,(R (R Z1391 u92 92) u123 123),Z2435,Z3645⟩,⟨(R Z533 u15 15),Z1580,Z2797,Z3825⟩,⟨(R u84 Z924 84),Z1831,(R u57 Z3118 57),Z3950⟩,⟨(R u85 Z1159 85),(R u57 Z2074 57),Z3412,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4132,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1171 85),(R u121 Z2102 121),Z3433⟩,⟨(R Z298 u69 69),(R u21 Z1452 21),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3654⟩,⟨Z554,(R Z1602 u79 79),(R Z2804 u117 117),Z3830⟩,⟨Z929,(R Z1842 u44 44),(R u121 Z3150 121),Z3957⟩⟩,⟨⟨(R u65 Z64 65),(R u84 Z1226 84),(R (R Z2191 u44 44) u59 59),Z3495⟩,⟨(R u1 Z421 1),Z1504,(R Z2566 u58 58),Z3712⟩,⟨(R u108 Z604 108),Z1712,Z2849,Z3878⟩,⟨(R Z988 u81 81),(R u37 Z1915 37),Z3211,Z4035⟩⟩,⟨⟨(R u65 Z118 65),Z1294,(R u124 (R u108 Z2265 108) 124),Z3560⟩,⟨Z472,Z1525,Z2632,Z3760⟩,⟨Z719,(R Z1761 u97 97),(R Z2881 u64 64),Z3907⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1985 101),(R u128 (R u124 Z3303 124) 128),Z4061⟩⟩,⟨⟨(R u84 Z175 84),Z1355,Z2377,Z3613⟩,⟨Z504,Z1548,Z2766,Z3787⟩,⟨Z817,Z1808,(R u121 Z2939 121),Z3931⟩,⟨(R u85 Z1111 85),Z2029,Z3331,Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4139,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1191,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3439⟩,⟨Z391,Z1470,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3663⟩,⟨Z565,Z1608,Z2813,Z3837⟩,⟨Z954,(R u108 Z1853 108),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1239 57),(R u108 Z2198 108),Z3505⟩,⟨(R u65 Z443 65),Z1511,(R (R Z2589 u116 116) u122 122),Z3718⟩,⟨(R (R Z640 u5 5) u15 15),Z1727,(R Z2856 u117 117),Z3882⟩,⟨(R (R u84 Z1036 84) u92 92),(R u101 Z1938 101),(R (R Z3236 u59 59) u64 64),Z4041⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1312 u28 28) u58 58),(R u124 (R u108 Z2269 108) 124),Z3569⟩,⟨Z477,Z1533,(R (R Z2641 u116 116) u123 123),Z3764⟩,⟨Z788,Z1771,(R u128 Z2887 128),Z3911⟩,⟨(R u21 Z1080 21),(R u101 Z1997 101),(R u128 Z3314 128),Z4068⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z1365 u28 28) u59 59),Z2385,Z3617⟩,⟨Z515,Z1557,Z2771,Z3795⟩,⟨Z903,Z1818,(R u121 Z2944 121),Z3938⟩,⟨(R u21 Z1131 21),Z2034,Z3339,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4146,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1205 u20 20),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3449⟩,⟨Z402,(R u85 Z1482 85),Z2547,Z3670⟩,⟨Z576,(R (R Z1629 u28 28) u64 64),Z2824,Z3861⟩,⟨(R u84 Z967 84),(R u101 Z1889 101),(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1265 121),Z2214,Z3521⟩,⟨Z459,Z1515,Z2594,Z3724⟩,⟨Z671,(R Z1734 u33 33),Z2862,Z3886⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R u37 Z1959 37),Z3252,Z4049⟩⟩,⟨⟨Z141,(R (R Z1336 u92 92) u122 122),(R u37 Z2296 37),Z3575⟩,⟨Z486,Z1539,Z2648,Z3775⟩,⟨Z793,Z1782,(R Z2908 u116 116),Z3918⟩,⟨(R u21 Z1085 21),Z2016,Z3320,Z4072⟩⟩,⟨⟨(R u84 Z187 84),Z1384,Z2394,Z3632⟩,⟨Z522,Z1566,Z2791,Z3818⟩,⟨(R u84 Z921 84),Z1825,(R u57 Z3111 57),Z3945⟩,⟨(R u21 Z1144 21),Z2064,Z3357,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4153,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1219 84),(R Z2168 u122 122),Z3470⟩,⟨Z406,(R u85 Z1493 85),Z2560,Z3691⟩,⟨(R (R Z590 u28 28) u44 44),(R u128 Z1641 128),(R Z2832 u53 53),Z3874⟩,⟨(R u84 Z971 84),(R u37 Z1906 37),(R u128 Z3198 128),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1277 121),(R u124 (R u108 Z2257 108) 124),Z3545⟩,⟨Z466,Z1519,(R Z2615 u59 59),Z3752⟩,⟨(R Z696 u46 46),Z1755,Z2869,Z3901⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1970 37),(R u128 (R u124 Z3296 124) 128),Z4055⟩⟩,⟨⟨Z159,(R (R Z1340 u92 92) u122 122),Z2371,Z3591⟩,⟨Z496,Z1544,(R (R Z2671 u20 20) u60 60),Z3782⟩,⟨Z797,(R Z1791 u33 33),(R u57 Z2926 57),Z3925⟩,⟨(R u85 Z1106 85),Z2023,Z3325,Z4103⟩⟩,⟨⟨Z262,(R (R Z1392 u92 92) u123 123),Z2444,Z3649⟩,⟨(R Z538 u15 15),Z1584,Z2798,Z3826⟩,⟨(R u84 Z925 84),Z1834,(R u121 Z3132 121),Z3951⟩,⟨(R u85 Z1166 85),(R u57 Z2076 57),Z3415,Z4125⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
