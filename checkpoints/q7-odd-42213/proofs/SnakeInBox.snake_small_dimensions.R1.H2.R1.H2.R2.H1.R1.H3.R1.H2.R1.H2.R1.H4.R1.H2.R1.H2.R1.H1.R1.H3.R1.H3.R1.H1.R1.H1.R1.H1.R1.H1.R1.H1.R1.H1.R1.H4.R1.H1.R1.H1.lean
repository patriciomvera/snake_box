import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15301640259) (lf 57349) (lf 57349)) (lf 1532079) (lf 14430134419) (lf 9445872510601273245884)) (node (lf 95117487743109) (lf 31339638464533) (lf 69825364418639) (lf 3424565)) (node (lf 10671546503) (lf 16980091037) (lf 128108608659657) (lf 3539313)) (node (lf 88255274378863047984037892) (lf 127007486189767) (lf 2007267) (lf 139648580960286))) (node (node (node (lf 4630814725) (lf 15302459492) (lf 4630814725) (lf 4630814725)) (lf 15906218125) (lf 14430036119) (lf 141304359002361)) (node (lf 927837191354310790) (lf 34638307581975) (lf 6913040483) (lf 3178821)) (node (lf 87421711769747) (lf 17114325175) (lf 1007723) (lf 3408255)) (node (lf 30239724216359) (lf 745551) (lf 16980549861) (lf 100066832859176))) (node (node (node (lf 9597689991) (lf 126458199326806) (lf 9597689991) (lf 9597689991)) (lf 16040583343) (lf 14967087323) (lf 3416479)) (node (lf 12013756563) (lf 1405189058262908968) (lf 9003056068993060733092) (lf 3359063)) (node (lf 103914386186389) (lf 12752224432) (lf 1957999) (lf 139647641436176)) (node (lf 127005875364007) (lf 14832738501) (lf 991336) (lf 13087703092))) (node (node (node (lf 13490004103) (lf 139653278580836) (lf 13490004103) (lf 13490004103)) (lf 797232803100295312) (lf 139103053717709) (lf 3178789)) (node (lf 12147925125) (lf 68723570810925) (lf 8781695141208057757862) (lf 3375461)) (node (lf 18144022470673) (lf 55531042021381) (lf 7449944113) (lf 138548935098396)) (node (lf 97318121824421) (lf 13893165199) (lf 17114816731) (lf 117659958689846)))) (node (node (node (node (lf 9518817198302440767492) (lf 1925187) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417261) (lf 1531274456545771540) (lf 1720444884026638398)) (node (lf 112711552966797) (lf 11363446580124630417428) (lf 9371954918371161194702) (lf 3359031)) (node (lf 14429642887) (lf 139100905906333) (lf 128108608430249) (lf 3449251)) (node (lf 99517145063557) (lf 127007486173319) (lf 2023651) (lf 1597475))) (node (node (node (lf 13221568645) (lf 16644636792) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 1843415) (lf 17249050873)) (node (lf 936828446616682632) (lf 11437260579116744491030) (lf 59930162520133) (lf 3211591)) (node (lf 120409073885339) (lf 105015911309471) (lf 2056427) (lf 3539327)) (node (lf 56627600613383) (lf 1794253) (lf 16443547829) (lf 116559507521576))) (node (node (node (lf 10134610055) (lf 125359358771296) (lf 10134610055) (lf 10134610055)) (lf 26941189333009) (lf 1810525) (lf 3383707)) (node (lf 46732801122323) (lf 12685107379) (lf 61029942616135) (lf 3490135)) (node (lf 990895282651824268) (lf 17181409456) (lf 8523735119) (lf 98966515908636)) (node (lf 1035927981531660455) (lf 14832738445) (lf 17249018101) (lf 123157382692916))) (node (node (node (lf 110510650499205) (lf 138553901154406) (lf 110510650499205) (lf 110510650499205)) (lf 3691405331) (lf 8265136760400524181660) (lf 3375401)) (node (lf 117110136283269) (lf 11658900734477227884572) (lf 1908841) (lf 3506533)) (node (lf 1297054836638056464) (lf 117111747289221) (lf 1657385143260282928) (lf 98966650126366)) (node (lf 97318121808009) (lf 1712209) (lf 2072701) (lf 15772074038)))) (node (node (node (node (lf 1204359) (lf 16644595832) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 9003002017000365523092) (lf 141304358756543)) (node (lf 87420906365063) (lf 1098981675319574692) (lf 1585320401457348688) (lf 3506487)) (node (lf 100615985488007) (lf 69823216672815) (lf 136904835670185) (lf 3391869)) (node (lf 125906229502117) (lf 13490512009) (lf 2056371) (lf 15033172003))) (node (node (node (lf 13221666949) (lf 125358553464916) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 1745097) (lf 3162371)) (node (lf 1204243) (lf 1107989974220161174) (lf 13134550210374361710628) (lf 3293515)) (node (lf 981871590655615122) (lf 140200551833775) (lf 7315693613) (lf 98965710602256)) (node (lf 88859811084653856798556166) (lf 1925327) (lf 16712130791) (lf 126455112319016))) (node (node (node (lf 13355901063) (lf 136354475212896) (lf 13355901063) (lf 13355901063)) (lf 3288670225) (lf 68725987057749) (lf 3211543)) (node (lf 10182836931262867980292) (lf 12819325083) (lf 13208364209916567142438) (lf 3318163)) (node (lf 87421577519247) (lf 680003) (lf 131407143362735) (lf 13423050780)) (node (lf 26940786663461) (lf 5436465223) (lf 8523849851) (lf 15772057652))) (node (node (node (lf 11342585993) (lf 17046683755) (lf 11342585993) (lf 11342585993)) (lf 12550856883) (lf 1826911) (lf 3522857)) (node (lf 47832446984211) (lf 103916399665309) (lf 8121032807) (lf 3424615)) (node (lf 811043) (lf 8412634141899923931268) (lf 1007699) (lf 116558836432926)) (node (lf 1044928033423917192) (lf 114912724066449) (lf 1711436586065559612) (lf 1638467)))) (node (node (node (node (lf 1089541) (lf 17047249022) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 1540282755446358038) (lf 9445881521099733975230)) (node (lf 96217938911367) (lf 1098981675319459988) (lf 1585320401323032608) (lf 3277117)) (node (lf 1220745) (lf 12819325087) (lf 1117020815994978472) (lf 3506557)) (node (lf 1026915284316102788) (lf 14027399305) (lf 9224480056518695862450) (lf 16643981347))) (node (node (node (lf 2617368583) (lf 138552693194836) (lf 2617368583) (lf 2617368583)) (lf 12819226791) (lf 2040009) (lf 3252619)) (node (lf 12013707411) (lf 31339772813353) (lf 130307497435301) (lf 3424597)) (node (lf 1286173) (lf 12819341489) (lf 68726792429613) (lf 123154966773776)) (node (lf 100616656707719) (lf 1679437) (lf 16577781975) (lf 138549740404776))) (node (node (node (lf 1188959098322862084) (lf 15301697636) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11879686313) (lf 68725718556701) (lf 3522847)) (node (lf 117110136283283) (lf 9224227824150620029082) (lf 127008828350631) (lf 3473761)) (node (lf 999886538786652302) (lf 1728707) (lf 7449976937) (lf 126454307012636)) (node (lf 89464347790445215167578120) (lf 16040730831) (lf 8523833403) (lf 12214362166))) (node (node (node (lf 7379454313395251101828) (lf 139654889193596) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1482805) (lf 69825498701911) (lf 3309867)) (node (lf 10256632915856606773254) (lf 12685058205) (lf 7047258153) (lf 3375473)) (node (lf 55528894308389) (lf 47834057990151) (lf 679987) (lf 126454441230366)) (node (lf 483363) (lf 5839167571) (lf 9445872513900345131196) (lf 14362001475))))) (node (node (node (node (node (lf 155653) (lf 15302418532) (lf 155653) (lf 155653)) (lf 1925295) (lf 8043744303020015894674) (lf 2089087)) (node (lf 95118293082253) (lf 33538661720085) (lf 69825364418591) (lf 3473717)) (node (lf 12282224791) (lf 103915996946589) (lf 128108608659625) (lf 3359091)) (node (lf 99517413531813) (lf 127008023060679) (lf 2007251) (lf 11274616867))) (node (node (node (lf 9463472261) (lf 15436677222) (lf 9463472261) (lf 9463472261)) (lf 8707709976289488437388) (lf 122609976533143) (lf 17249067261)) (node (lf 1187857) (lf 11437260579666835947558) (lf 106993846205060452603936802) (lf 3227973)) (node (lf 102815008792731) (lf 12819226783) (lf 1941739) (lf 3441023)) (node (lf 56628003282983) (lf 12175328519692063703106) (lf 16980549845) (lf 11274838056))) (node (node (node (lf 10134560903) (lf 15772336214) (lf 10134560903) (lf 10134560903)) (lf 16040452239) (lf 14832853147) (lf 3449251)) (node (lf 14161240211) (lf 4228358203) (lf 9003074083391570215076) (lf 3408215)) (node (lf 846763051944411276) (lf 140750240579760) (lf 8523735143) (lf 86871887822876)) (node (lf 127005338427527) (lf 15906480325) (lf 8121024568) (lf 13423247412))) (node (node (node (lf 110512261111943) (lf 15435915366) (lf 110512261111943) (lf 110512261111943)) (lf 1466419) (lf 139103053717661) (lf 3227941)) (node (lf 14295670933) (lf 68723570810909) (lf 9076843046387410583718) (lf 3391845)) (node (lf 53328528793629) (lf 11953940561512599404548) (lf 7315726417) (lf 139648446742556)) (node (lf 92919941079177) (lf 16040845519) (lf 17114816699) (lf 123157516910646)))) (node (node (node (node (lf 1106053) (lf 1597547) (lf 1106053) (lf 1106053)) (lf 4094042157) (lf 1531270608053633044) (lf 14093884496544365527102)) (node (lf 774704907479523460) (lf 11363464594523139899412) (lf 8265145767599913156766) (lf 3408183)) (node (lf 14429905047) (lf 1564735) (lf 136904835899593) (lf 3187075)) (node (lf 125906229469349) (lf 127008023044231) (lf 2023635) (lf 1638435))) (node (node (node (lf 11074117765) (lf 16913072252) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 1761481) (lf 17249050849)) (node (lf 936845489248256140) (lf 100617327796375) (lf 59930430971973) (lf 3227975)) (node (lf 102815008776339) (lf 140200551866551) (lf 1941613) (lf 85771570872336)) (node (lf 56628540203047) (lf 1925325) (lf 16443416757) (lf 117659019165736))) (node (node (node (lf 11208351879) (lf 126458870415456) (lf 11208351879) (lf 11208351879)) (lf 3288719401) (lf 53332555817045) (lf 3178761)) (node (lf 46731190509573) (lf 12685107355) (lf 13208364209916567371846) (lf 3539287)) (node (lf 1302559) (lf 1597507) (lf 8523735087) (lf 100066027552796)) (node (lf 1035923583082487942) (lf 15906480269) (lf 17249018089) (lf 125356405981236))) (node (node (node (lf 11342520453) (lf 139653412798566) (lf 11342520453) (lf 11342520453)) (lf 12282405043) (lf 9298167940976811344028) (lf 3408169)) (node (lf 7822230220957683957892) (lf 12685107381) (lf 7047274597) (lf 3539301)) (node (lf 303139) (lf 125907840311429) (lf 1657385142991847472) (lf 100066161770526)) (node (lf 128104447385737) (lf 6510223439) (lf 68727732019261) (lf 136351656640566)))) (node (node (node (node (lf 1597575) (lf 16912449603) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 1761367) (lf 140204578824383)) (node (lf 96216999387271) (lf 1098981675319574676) (lf 1585320401457348640) (lf 3522871)) (node (lf 7896026205551422750854) (lf 69823216672799) (lf 1117020816129425608) (lf 3416479)) (node (lf 125906229436549) (lf 14027399365) (lf 1859795) (lf 15301640227))) (node (node (node (lf 13221798021) (lf 126458065109076) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 2040021) (lf 3187075)) (node (lf 1543675923) (lf 1107986125593821334) (lf 13134568226422339960868) (lf 3342667)) (node (lf 981886983952629915) (lf 140200551833759) (lf 8389501005) (lf 100065222246416)) (node (lf 100617059377319) (lf 1794243) (lf 16712130743) (lf 11275165736))) (node (node (node (lf 13356032135) (lf 138553498501216) (lf 13356032135) (lf 13356032135)) (lf 11879702697) (lf 53332555767837) (lf 3326231)) (node (lf 10537312403) (lf 16845889723) (lf 128108608643239) (lf 3375457)) (node (lf 105014032031895) (lf 811075) (lf 140203773255855) (lf 116558702215196)) (node (lf 57727112241189) (lf 6375989319) (lf 8389615707) (lf 136351522422836))) (node (node (node (lf 13490069641) (lf 17047576702) (lf 13490069641) (lf 13490069641)) (lf 12282388627) (lf 53332690034775) (lf 3162411)) (node (lf 47830836371463) (lf 139100906021045) (lf 7047274537) (lf 3457383)) (node (lf 1351717) (lf 8412670172895966150788) (lf 1007667) (lf 117658348077086)) (node (lf 1044931881915957384) (lf 1008921229322191048) (lf 1711436585126035516) (lf 1638595)))) (node (node (node (node (lf 1409359877) (lf 14228717652) (lf 1409359877) (lf 1409359877)) (lf 11611185293) (lf 1540278906820018198) (lf 9445881521099197104318)) (node (lf 113811198828687) (lf 1499191) (lf 17248821469) (lf 3277119)) (node (lf 10067542152) (lf 17114325179) (lf 893035) (lf 3539325)) (node (lf 1026919682362613892) (lf 15638012041) (lf 16980582645) (lf 16912449571))) (node (node (node (lf 2617434119) (lf 139652204838996) (lf 2617434119) (lf 2617434119)) (lf 11745419407) (lf 1117015867253227720) (lf 3293443)) (node (lf 14161191059) (lf 66524279136309) (lf 9003074085041039229124) (lf 3473749)) (node (lf 33537319477275) (lf 17248542909) (lf 139104127590573) (lf 125353990062096)) (node (lf 127005875314855) (lf 6241755205) (lf 16577781943) (lf 139649252048936))) (node (node (node (lf 9731907719) (lf 15772450916) (lf 9731907719) (lf 9731907719)) (lf 97318390276241) (lf 139103053766869) (lf 3211553)) (node (lf 10537312389) (lf 1548349) (lf 131407143297191) (lf 3490145)) (node (lf 999903581552459926) (lf 1859779) (lf 7449976913) (lf 10469859356)) (node (lf 89464347826474012186542088) (lf 14027448463) (lf 17114833147) (lf 13087719478))) (node (node (lf 1155085) (lf 33538661834773) (lf 53332690001951) (lf 3506477)) (node (lf 10671546515) (lf 16980091061) (lf 66527500738601) (lf 3408241)) (node (lf 55528088969221) (lf 56630151012359) (lf 1666398938913718322) (lf 10604077086)) (node (lf 10994736881380318609442) (lf 5839151123) (lf 9445872513900345000124) (lf 14362894422))))) (node (node (node (node (node (lf 286725) (lf 15435874371) (lf 286725) (lf 286725)) (lf 1925307) (lf 1744981) (lf 1720444884832075870)) (node (lf 112710479126669) (lf 11363464596172608782372) (lf 140202699612319) (lf 3506485)) (node (lf 14429708439) (lf 139100905971885) (lf 136904835915977) (lf 3391859)) (node (lf 95119098552453) (lf 127007083520135) (lf 2007219) (lf 12080021539))) (node (node (node (lf 10000343173) (lf 1638507) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 9076798001593970114710) (lf 17249067257)) (node (lf 97316511015053) (lf 11437260579666835947542) (lf 15504023779) (lf 3260741)) (node (lf 120407194837147) (lf 17114325167) (lf 1958123) (lf 3473791)) (node (lf 30239321546759) (lf 1695949) (lf 16980549813) (lf 13087604776))) (node (node (node (lf 11208302727) (lf 136353804124246) (lf 11208302727) (lf 11208302727)) (lf 8781505959783715618958) (lf 14967070875) (lf 3514795)) (node (lf 7748434236364146507923) (lf 8254890043) (lf 9003074085041038983332) (lf 3424599)) (node (lf 990895282651873428) (lf 17181425852) (lf 7449927759) (lf 10469269532)) (node (lf 127005875298439) (lf 13758931085) (lf 991288) (lf 116560312827956))) (node (node (node (lf 9731907717) (lf 15772467302) (lf 9731907717) (lf 9731907717)) (lf 3691421747) (lf 139103053652125) (lf 3227943)) (node (lf 99516339626117) (lf 68723570745373) (lf 9076870068535266164902) (lf 3424613)) (node (lf 53328528793617) (lf 125907840344261) (lf 1657385143260479568) (lf 10603487262)) (node (lf 97318121824393) (lf 14966972559) (lf 16846119099) (lf 125356540198966)))) (node (node (node (node (lf 1204357) (lf 1925315) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 1531274456545656852) (lf 141304358953183)) (node (lf 918828891648401540) (lf 103915996881045) (lf 1843297) (lf 3424567)) (node (lf 100615985488019) (lf 69823216705591) (lf 136904835899561) (lf 3219847)) (node (lf 125905424130181) (lf 7896134315035445444742) (lf 2023603) (lf 14227767331))) (node (node (node (lf 13221601413) (lf 17047289982) (lf 13221601413) (lf 13221601413)) (lf 4228243495) (lf 2040023) (lf 17249018081)) (node (lf 936845489248256136) (lf 855784546461073558) (lf 13134568226422340206660) (lf 3342663)) (node (lf 120407194820755) (lf 140200551866527) (lf 8389501029) (lf 86871082516496)) (node (lf 56628540137479) (lf 1695939) (lf 9298276040562678857908) (lf 123156577386536))) (node (node (node (lf 13355835527) (lf 15033262176) (lf 13355835527) (lf 13355835527)) (lf 26941055115281) (lf 68725718605909) (lf 3326221)) (node (lf 46732801187861) (lf 16845873339) (lf 13208364209916567371814) (lf 3391835)) (node (lf 18144022454295) (lf 565315) (lf 140203773452495) (lf 10469531676)) (node (lf 1035927981531652230) (lf 8707854109071898083468) (lf 1153058410315284712) (lf 126455917625396))) (node (node (node (lf 13490004101) (lf 16643981419) (lf 13490004101) (lf 13490004101)) (lf 12550840499) (lf 9298167940976811278492) (lf 3424553)) (node (lf 1237015) (lf 12685107357) (lf 66527500755045) (lf 3359079)) (node (lf 319523) (lf 125908377182341) (lf 1657384043480219696) (lf 13087522846)) (node (lf 792726454291169416) (lf 6510223437) (lf 1711436586065690716) (lf 138550679928886)))) (node (node (node (node (lf 1597587) (lf 16913031292) (lf 1597587) (lf 1597587)) (lf 11879686285) (lf 52232641372183) (lf 9445881521099734106334)) (node (lf 96217938927759) (lf 1098977826827436180) (lf 12986944728738600452128) (lf 3326265)) (node (lf 1237141) (lf 11732696719070832476190) (lf 1117020816129425576) (lf 3441021)) (node (lf 810742502202318980) (lf 13490495625) (lf 1859763) (lf 15435874339))) (node (node (node (lf 7231862348606289805445) (lf 15772319828) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702671) (lf 1843401) (lf 3195139)) (node (lf 10134659219) (lf 1107989974220062870) (lf 130307766132901) (lf 3375445)) (node (lf 981886983818403986) (lf 140200551768223) (lf 8389500973) (lf 13422952464)) (node (lf 96218610196615) (lf 1925339) (lf 17114783975) (lf 15771959336))) (node (node (node (lf 7305658333200028598407) (lf 139653010145376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524493969) (lf 68725987057693) (lf 3326235)) (node (lf 12147925139) (lf 12550824091) (lf 131407277777063) (lf 3408225)) (node (lf 122606218076303) (lf 1614019) (lf 1076488969238724782) (lf 123155772080156)) (node (lf 26940786663433) (lf 7449731143) (lf 8389615675) (lf 138550545711156))) (node (node (node (lf 110512261177481) (lf 138555109113976) (lf 110512261177481) (lf 110512261177481)) (lf 12550824083) (lf 69825498701915) (lf 3244331)) (node (lf 47832447049751) (lf 139100906021021) (lf 66527500754985) (lf 3506535)) (node (lf 29140078370853) (lf 1630279) (lf 811091) (lf 123155906297886)) (node (lf 1044931881915941000) (lf 1008921229322158224) (lf 139105067180221) (lf 14227767363)))) (node (node (node (node (lf 4630585349) (lf 14362935382) (lf 4630585349) (lf 4630585349)) (lf 15906218149) (lf 1540282755446259734) (lf 9445881518900173848766)) (node (lf 927828394321764486) (lf 34638441930775) (lf 17248821457) (lf 3350935)) (node (lf 1269787) (lf 12819292335) (lf 909419) (lf 3359103)) (node (lf 1026919682631049348) (lf 8560226109437932765320) (lf 16712114405) (lf 17046683683))) (node (node (node (lf 4764917767) (lf 123159664394326) (lf 4764917767) (lf 4764917767)) (lf 16040452263) (lf 1794139) (lf 3326211)) (node (lf 10403111059) (lf 66524279136297) (lf 9003074085041039229092) (lf 3490133)) (node (lf 33537319477269) (lf 17248542897) (lf 1067481769849749676) (lf 126453501706256)) (node (lf 127004935774343) (lf 7315497029) (lf 16577650871) (lf 100067638165556))) (node (node (node (lf 110510650499207) (lf 136354743648356) (lf 110510650499207) (lf 110510650499207)) (lf 11879686289) (lf 139103053766813) (lf 3244321)) (node (lf 12147990677) (lf 68723570860085) (lf 9076870068535266394310) (lf 3514795)) (node (lf 999903581552459918) (lf 1613893) (lf 7449976881) (lf 15771861020)) (node (lf 89464347826477860678582280) (lf 14966972615) (lf 16980599003) (lf 13423263798))) (node (node (lf 9887797121270329483268) (lf 33538930286629) (lf 69825498701855) (lf 3375413)) (node (lf 12282159251) (lf 12684992669) (lf 8121032745) (lf 3457393)) (node (lf 55528894341157) (lf 56630687883271) (lf 2023669) (lf 15771877406)) (node (lf 1433773) (lf 14295916691) (lf 9445872513899808129212) (lf 15033172035))))) (node (node (node (node (node (lf 155655) (lf 15436636262) (lf 155655) (lf 155655)) (lf 128655344124076) (lf 1531274456545771588) (lf 1720444884831944766)) (node (lf 112710479093893) (lf 11363464596172608782356) (lf 140202699514015) (lf 3522869)) (node (lf 12282159239) (lf 139100905971869) (lf 136904835915945) (lf 3252619)) (node (lf 125905692598437) (lf 127008023109831) (lf 2056439) (lf 12214255651))) (node (node (node (lf 11074084997) (lf 1925320) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 1761493) (lf 17249067233)) (node (lf 792713258540826760) (lf 11437233557518980268054) (lf 1876069) (lf 3342661)) (node (lf 102814874558611) (lf 17114325151) (lf 1925347) (lf 3506559)) (node (lf 56628540153895) (lf 1679555) (lf 16443547861) (lf 13423149096))) (node (node (node (lf 13355786375) (lf 139652339056726) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 14698569883) (lf 3547567)) (node (lf 1220629) (lf 12819341499) (lf 1892455) (lf 3473751)) (node (lf 990895282651873420) (lf 17181425840) (lf 7449927727) (lf 92369446043676)) (node (lf 819750800968704134) (lf 15906611405) (lf 8121024568) (lf 117659824472116))) (node (node (node (lf 92918464454789) (lf 136354877866086) (lf 92918464454789) (lf 92918464454789)) (lf 3959873587) (lf 9298167940976811344076) (lf 3326247)) (node (lf 117110136348821) (lf 11658617006051033448476) (lf 9076870067985174806694) (lf 3457381)) (node (lf 53328528777233) (lf 125907571875973) (lf 1657385143260479536) (lf 92369580261406)) (node (lf 128104984289447) (lf 16040714383) (lf 9372081034554964132026) (lf 126456051843126)))) (node (node (node (node (lf 1597573) (lf 16643981379) (lf 1597573) (lf 1597573)) (lf 90673421238059478307602444) (lf 117112149942421) (lf 141304358887615)) (node (lf 918828892453707908) (lf 846776247694688404) (lf 53332689952801) (lf 3473719)) (node (lf 118209782145171) (lf 69823216705567) (lf 128108474212521) (lf 3375485)) (node (lf 99517413499013) (lf 13490512069) (lf 2056419) (lf 14362001443))) (node (node (node (lf 11074183301) (lf 123159530176596) (lf 11074183301) (lf 11074183301)) (lf 7449600047) (lf 1843413) (lf 1157564759124410592)) (node (lf 936845489248239752) (lf 1107989974220161190) (lf 13134568226422340206628) (lf 3244363)) (node (lf 120409073901723) (lf 105015642808479) (lf 7315693645) (lf 92368640737296)) (node (lf 88858040197222780681601030) (lf 1794255) (lf 17114800375) (lf 125355600674856))) (node (node (node (lf 11208417415) (lf 15772418144) (lf 11208417415) (lf 11208417415)) (lf 3288703017) (lf 53332555767885) (lf 3178773)) (node (lf 46732801122309) (lf 12819325107) (lf 13208337187768711561254) (lf 3440987)) (node (lf 86441664369572064459407374) (lf 581699) (lf 140203773452463) (lf 13087506460)) (node (lf 1384489) (lf 1695823) (lf 2056315) (lf 12080472116))) (node (node (node (lf 110512261111941) (lf 16644923512) (lf 110512261111941) (lf 110512261111941)) (lf 12148170899) (lf 9298167940976408625308) (lf 3457321)) (node (lf 47830836371475) (lf 16980091067) (lf 57731273498665) (lf 3408231)) (node (lf 417827) (lf 7822338331541218279556) (lf 1007715) (lf 13423067166)) (node (lf 1044931881915957412) (lf 6510223377) (lf 1711436586065690684) (lf 139650191573046)))) (node (node (node (node (lf 106662426886276) (lf 17046683715) (lf 106662426886276) (lf 106662426886276)) (lf 15906250925) (lf 1540282755446358086) (lf 9445881521099734106302)) (node (lf 113810124972175) (lf 9002857884217955877012) (lf 1585320401457250336) (lf 3178813)) (node (lf 1237129) (lf 12819325111) (lf 1049465172316979368) (lf 3473789)) (node (lf 1026919682631073957) (lf 15638077641) (lf 1728691) (lf 1925155))) (node (node (node (lf 1105927) (lf 136353669906516) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 2040033) (lf 3227907)) (node (lf 10403094675) (lf 9076653868811560468630) (lf 128108474179749) (lf 3391829)) (node (lf 981886983952621714) (lf 9371806279240076607646) (lf 68726792429645) (lf 116557896908816)) (node (lf 127005338443943) (lf 1053962173398220994) (lf 17114783927) (lf 136350717116456))) (node (node (node (lf 1122313) (lf 126459138850916) (lf 1122313) (lf 1122313)) (lf 11879702673) (lf 68725718556749) (lf 3522845)) (node (lf 99516339626131) (lf 16845856923) (lf 128108608413863) (lf 3440993)) (node (lf 855771350710796430) (lf 1630403) (lf 1144045712696787118) (lf 125354795368476)) (node (lf 89464347826477860678582308) (lf 14966989007) (lf 8523833435) (lf 139650057355316))) (node (node (node (lf 13490266249) (lf 139654620758136) (lf 13490266249) (lf 13490266249)) (lf 837769598330101906) (lf 53332690001999) (lf 3260715)) (node (lf 47832446984199) (lf 12685058221) (lf 8121032805) (lf 3285391)) (node (lf 29139809902597) (lf 56630687948871) (lf 811059) (lf 125354929586206)) (node (lf 368675) (lf 1008921229187940496) (lf 141304224653533) (lf 14228676692)))) (node (node (node (node (lf 4630683653) (lf 15034024032) (lf 4630683653) (lf 4630683653)) (lf 15906349229) (lf 14967038151) (lf 9408965512754617893054)) (node (lf 927837190414786694) (lf 31339772698647) (lf 1859683) (lf 3547567)) (node (lf 10404369013426366930962) (lf 12819292319) (lf 876643) (lf 3383707)) (node (lf 1368103) (lf 647245) (lf 16712114357) (lf 98967321215016))) (node (node (node (lf 4765048839) (lf 125358687682646) (lf 4765048839) (lf 4765048839)) (lf 12819226767) (lf 104576584825608357357961242) (lf 3350935)) (node (lf 14161207443) (lf 66524279119913) (lf 8707908163813707907236) (lf 3539285)) (node (lf 85837127537679366701088780) (lf 17248526513) (lf 1135037413930401964) (lf 136349106503696)) (node (lf 100617059360903) (lf 7315628109) (lf 2039929) (lf 12080144436))) (node (node (node (lf 11342520455) (lf 138553766936676) (lf 11342520455) (lf 11342520455)) (lf 11879653521) (lf 139103322218701) (lf 3326241)) (node (lf 14295474325) (lf 68723570860061) (lf 9076870068535266394278) (lf 3342691)) (node (lf 999903581552427150) (lf 55531042086981) (lf 7449944145) (lf 136349911810076)) (node (lf 89464347826477860678565896) (lf 16040714439) (lf 16980598971) (lf 116560447045686))) (node (node (lf 86321394720901) (lf 33538930286613) (lf 69825364451415) (lf 3391797)) (node (lf 14429642899) (lf 16980091053) (lf 136904835916005) (lf 3482023)) (node (lf 55528894275589) (lf 12027736546106338197510) (lf 2056437) (lf 136350046027806)) (node (lf 1532077) (lf 14698602707) (lf 9335178535360133824700) (lf 15033983072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x105a1f9c39707e5 0xad243dc37708ee 0x1b5a156c2ad0b1a 0x161414c42b58e12) (w 0x63c181828f851e 0x9ac158487d81ca 0x3940c4828e90ff 0x22062e8860681cb)) (q (w 0xfe420c48838626 0x86410d8142910b 0xc6c1928206910f 0x22262b886068637) (w 0x1b8a445c5090739 0x15fc2fe46e38e26 0xbe414945fd8c02 0x223638f86c08c03))) (q (q (w 0x1c42447c71f0d11 0x224e36a88918e26 0x225e24988958bda 0x12fe25f85810989) (w 0x7ec18881a10545 0x18e433086750302 0x2431886370c66 0x1986121809e898b)) (q (w 0x22662c6859509bd 0x1a4430385730549 0x1b2432186450e46 0x15e420c489b8d8a) (w 0x3d413282a4913b 0x22861fc8408913f 0x228e06a80e1002d 0x1c3c452c71f0e39)))) (q (q (q (w 0x22a62f88607114f 0x5a455c5d10906 0x1062456c0fb0202 0xfe407a84831136) (w 0x22c62be8292915f 0x15942f688910df5 0x167c2d288749167 0xc641918206916b)) (q (w 0x22e62e7860a916f 0x22ee21984391035 0x22f64148431106d 0x10dc40f48bf9176) (w 0x10d441448c18872 0x2304462c8511187 0x232621887c4918f 0x188c2fd48cb8f86))) (q (q (w 0x1c7c35a48cd8bb6 0x21e2468c6c1119f 0x55a469c6250c52 0x169446648d5864e) (w 0x1c7c36948d785f6 0x125c46dc71d11b3 0x1924381857a91bb 0x207c218882e8e07)) (q (w 0x207c215883c91bf 0x238621a881c907b 0x20f641e84298852 0x234c43a862310ed) (w 0x1bcc37f86c691a7 0x239619982ac91c7 0x239e2db83330561 0x1b54474c7130d6d))))) (q (q (q (q (w 0x236646c86c091d7 0x105a476c2bb0511 0x1b7436d48ef91b2 0x23c638486b88db7) (w 0x2152479c5710c09 0x1dd247ac82d086a 0x17e247bc76f086a 0x216c10348f98bb6)) (q (w 0x1f7a47dc1830316 0x212247ec7dd0862 0x194407c48ff89da 0x1d2407187528ca3) (w 0x240e12c82069203 0x24163e184390fa5 0xa8a483c3cb0bfd 0x99447649098d12))) (q (q (w 0x206c07187c291db 0x243638f86f89217 0x243e2cf859b0fa9 0x24463de80e30fbd) (w 0x244e3e980e3106d 0x24563eb80e31075 0x1ac248bc6d3092d 0x7ec1d186790da2)) (q (w 0x16942cd87d29233 0x247613782929237 0x60c147491f81b2 0x248e19383469243) (w 0xab2492c5b70561 0x24a618f89278372 0x81a495c2bb0b89 0x236c441492d8bbe)))) (q (q (q (w 0x37c3e2492f892a 0xa4a480c90101ba 0x18fc329493184d6 0x24ce10882068ca7) (w 0x5a33fc7130cfd 0x1b7434248119022 0x24de14489358d7a 0x24e621584391089)) (q (w 0x24e4414842d1039 0x1b9c37f86ba9273 0x24f6258840b1277 0xa4a49fc8eb0931) (w 0x6cc1564941860e 0xcae19582069287 0x17324a2c6dd0d79 0x1bb24a3c5af0c42))) (q (q (w 0x252637086ed8e3e 0xaca4a5c5d70c0d 0x7ea4a6c58b0b2e 0x243438e46798cf2) (w 0x14240de81f2921b 0x9640c181f4929f 0x254e444841892a3 0x1b4c32486c10e3a)) (q (w 0x1db400b4955892e 0x1fdc45687708edb 0x9ac2d28940915b 0x41c07e80169283) (w 0x255623c895492af 0x255e40c89570fdd 0x20724acc3010691 0x1c524adc3870702)))))) (q (q (q (q (q (w 0x59c24a495d8e12 0x22a62e888a892bf 0x258611c82310681 0x12224b1c3c30a7d) (w 0x57c0ab83dd088a 0x259e38486c492cb 0x25ae20b89698e46 0x1a324b6c5db0c29)) (q (w 0xa8c346c7230e12 0x1c1c31b496f8c0e 0x14fa4b8c0090cea 0x25ce25d84c1043a) (w 0x14fc10b821d03e9 0x25de2f3859892eb 0x25e61798305040d 0x17c244ac8950921))) (q (q (w 0x17c24bdc6410e22 0x25fe24c897d9126 0x12ba4c0c7070d5d 0x9ac14a49838ade) (w 0x261e23c8416930b 0xa8a033c06703e9 0xc24103498984ca 0x5e425842f585ea)) (q (w 0x262e46d86068613 0x31231ec63f0c79 0x85c4b1463f84de 0x62c25e81f50982) (w 0x2636138859892c7 0x263e39386db0921 0x101c4c8c35d0975 0x17b42ad86049327)))) (q (q (q (w 0x1b4c38787230922 0x1b0436286490c86 0x1b224cbc417132b 0x1b7634886c98dba) (w 0x81a48ec0d71239 0x17442f6499984e2 0x114c06684089337 0x224e4498498933b)) (q (w 0x124a4cfc3170689 0x23ac24948ef91de 0x268e1fc84169343 0x124a4d2c97d0925) (w 0x107c30a49a791b2 0x81a20fc5cd0afe 0x1b7415349a98bc6 0xd1c17e88b68dbb))) (q (q (w 0xfbc24b49ab8692 0x26be2cf85cc935b 0x10344d8c8f10e29 0x1304295835d0bda) (w 0x15c420449b3897a 0x191438a86bd0be2 0x1a0634086850c86 0x18de31c86370011)) (q (w 0x102231cc6491211 0x1c542bc86430d72 0x190e34085f1050e 0x261a324c59d0975) (w 0x1ae61fc840911a2 0x2082484c12302b5 0xef42f649b58a5a 0x7044cc82b0936f))))) (q (q (q (q (w 0x26ee13582909373 0x166215ac2b50cd9 0x191c338466d85a6 0x26f632386928ce3) (w 0x3944dfc26f002d 0x6dc10349c18526 0x271629687ca9387 0xd02323c6470d0d)) (q (w 0x25c40fd468784be 0x271e0c889ba92e3 0x7ea4e4c681050d 0x26c420446758cea) (w 0x17b24e6c5ed1397 0x1ad438784090ae2 0x1e9c0dd87dc939f 0x1abe35783a293a3))) (q (q (w 0x81a4e9c2eb040d 0x2704178c30305e2 0xa4c0c489be8607 0x15c42f849bf8532) (w 0x1adc38884071383 0x1bfc37e46418c82 0x15b437ec6d90d6f 0xbc14947118932)) (q (w 0x275e10c829293ab 0x1cd2060c0c104ed 0x1fc0a449d987de 0x277629d84bc93b7) (w 0x181a4efc35d0815 0x18c400449e18ae6 0x4840ad46318c66 0x278e22984088c67)))) (q (q (q (w 0xd02337c6ff0cdd 0x106a4f2c24705b6 0xc8430b49e78dba 0x26a629489a893d3) (w 0xb62181c303038d 0x269c4c349eb84e2 0x176c30b49a788f2 0x27be1fc898693db)) (q (w 0x13024f8c265054d 0xc4c45549f386da 0x191632287189157 0x25924fac3330c3d) (w 0x11e43dd49f7863e 0x48406249f98f56 0x27f6314882a93f7 0x17324ffc0c30805))) (q (q (w 0x114c35c4a018c52 0x27f64fe85cc9407 0x27f64fe859b1055 0x27f2502c0650151) (w 0x280a4fec5b109ae 0x3b408d4a03819a 0x27f621c89fc940f 0x1a26344871f0cd1)) (q (w 0x20aa457c313115d 0x24fc4ce4a098872 0x17ca49fc3f908a6 0x3344e44a0b8a5a) (w 0x58c4d24a0d85c6 0x14b42f64a0f85c6 0xe341f089f69423 0x10b421c877313ef))))))) (q (q (q (q (q (q (w 0x284e246805306ae 0x3042f389ff0b31 0xd5c4b2815905a2 0x3061c683af07c2) (w 0xd5c21684391086 0x9e42f4848d00a6 0x10b43b94159880a 0x11c423c8a1302b2)) (q (w 0x27f42e484d90b62 0x27fe21c838c92cb 0x1dcc0ac8a1587ba 0x5660298357085a) (w 0x11442e8899513dd 0x26545098158932b 0x13641ba85b112ca 0x27da0acc9fd0b92))) (q (q (w 0x10cc3b8842d0872 0x2596246805306ae 0x1dc421684390181 0x14c1ab8433106a) (w 0x27fa060c279091a 0xf740298357085a 0x13642d889650182 0x5644fe85c90bd2)) (q (w 0x56613b89768183 0x9de16b82d50b31 0x9dc0ae82cf0cd9 0x56607d840302b2) (w 0x562167c4791329 0xf8416787730206 0x10b421c838d075e 0xdd42d884331176)))) (q (q (q (w 0x17a426c805306ae 0x3042e4827913fa 0xd5c2118a1482b3 0x4144ff42d580a6) (w 0xb540ac83b10efa 0x30602983570182 0x27f41ba89951035 0x10e421980c108fa)) (q (w 0x3062168439103a 0x304082c4391059 0x27e11d809e8183 0x2842060c6250181) (w 0x11e44cb41598e32 0xfe431287d70ba2 0xdd43e387c508a2 0x10cc21680c113fa))) (q (q (w 0x20b44da899a8183 0x1ad4203835d12e6 0xb5622885e90e1e 0xb5438f86c11345) (w 0x26fc0e342d587f2 0xd5c11c831f0676 0x258418142d780a6 0x100c13b813505f2)) (q (w 0x5740af80fb0206 0x11e423d878105ae 0x228c219837505aa 0xebc1d283b10b3e) (w 0x10e41c683e107ba 0x274a16ac05306ae 0xb544ad42d785ee 0x30421c838d09b2))))) (q (q (q (q (w 0x10b41ab85b109ae 0x206c31289fd00a6 0x2692060c4390866 0x174422a82d582ce) (w 0x20ec3a9873708f2 0x16fc16789388607 0xec621c882d06ea 0x108e302890d0acd)) (q (w 0xf7430a83b11035 0x15fc2168439071a 0xd5c2d884330b9a 0x27f426d84d700a6) (w 0x10dc42a40c18182 0x18541ee838c8763 0x173420f857f0872 0x16c402983b106ae))) (q (q (w 0xec606084db09ae 0xec4060862d10a9 0x17cc4d88406883f 0x172622c8a0c89b3) (w 0xec61d88625083d 0x12ba20fc1030561 0x1b06144866d8aee 0x66238fc23b0141)) (q (w 0x15d4265477d8422 0x95c16b48a38836 0xc6a4adc347068a 0xbec2fc83450a76) (w 0x97418d49658bb6 0xa424bbc3450692 0x85c2fc85910422 0x265e04a80ac932b)))) (q (q (q (w 0x10224dfc5430c09 0x24342b549d388b2 0x27de3848722921b 0x9824fec54f040d) (w 0xd1411b89ff8426 0x25743724a0d868e 0x9ac4ea89ba92bb 0xd24108828e93ab)) (q (w 0x285624188769427 0x234644288d10811 0x285e17682fd040d 0x11644e5c9cb0be1) (w 0x6641484a198ba2 0xaca50dc1ff04da 0xa3a50ec05100a6 0xf7c2ab4a1f82e6))) (q (q (w 0x288e2ba84ce9443 0x220a512c4a509bd 0x15cc15448838906 0x1bfc391868f0c16) (w 0x182e37886f30e12 0xd1c1a4831d142d 0x15dc34982a8944f 0x182c39484cd0d3e)) (q (w 0xc4c07a84831106 0x182e38486e48aef 0x1bc2349c93b0959 0x233c38e46e593ee) (w 0x1bce37f86f28e3b 0xac411881070395 0x1b1420c48cf855e 0x14b42f746c58e12)))))) (q (q (q (q (q (w 0x1b1636287229277 0x27de2a0837509cd 0xc8430b84d5055d 0x1b9e37f86e689ab) (w 0x139a37fc0dd051d 0x8c41a34a2980a2 0xbdc16b88b71457 0xd2412e88b6945b)) (q (w 0x2541224a2f868a 0xb5c51688b704ae 0xa4a516ca2f05ee 0xd22518c5fb0b22) (w 0x7041574a33842e 0x288e511841a946b 0xb6251bc317040d 0x25a44424a398246))) (q (q (w 0x16dc19082ae92d3 0x94013828e9477 0x28f627e85c0804b 0x13d44114a3f9022) (w 0x290e24688c69483 0x29162468a3d118d 0x24ca523c4350fb9 0x25a444149338466)) (q (w 0x1d7a4b4c0f50906 0x292606380dd13a6 0x24ca525c04709c5 0xd24149829904da) (w 0x293619f89968533 0x293e2c085950521 0xa52528c5b509c5 0xd1a529c5810b2a)))) (q (q (q (w 0x8dc30b4a55846e 0xc6c52cc34714af 0x18f631e800894b7 0xd1252ec4fb0b81) (w 0x28ac1574a5f8616 0x15f44f44a2b863a 0x71415949e98afe 0x15de2a1857694c3)) (q (w 0x2b2531c9690efd 0xcc41954a658122 0x299e22c85f08657 0x29a62d481930529) (w 0xaca535c23d055d 0x29b6135887f0472 0x28d2537c4a10999 0x16ec43f4a358b76))) (q (q (w 0x275e4eb829494e3 0x29ce006800b0225 0x29d60cf830b0559 0x187a50fc2db143d) (w 0x8c41564a778a82 0x16dc195887e94f3 0xc842db887e94f7 0x29fe45b834694fb)) (q (w 0x1822540c04f055d 0x1c2437846e58dca 0x1c2621a87c28de3 0x2a0e17f82ef040d) (w 0x1022542c0cd13a5 0x8dc4f64a878d6a 0x164430b4a899506 0xd1c51582371517))))) (q (q (q (q (w 0x27fc1a34a8d8642 0x27fe1908a8d068a 0x29e618e8a79068d 0xab2468c3f911a1) (w 0x19142f94a8d863e 0x1a7c32c46458d7a 0x1f4c15e87bc8cb3 0xafc15c87ea8d7b)) (q (w 0x1a8a35ec6bd151f 0x1a8e1b183a31302 0x17e24c0c52d0a66 0xa4c14c85910a46) (w 0x187214cc2fb068a 0x44a30dc61b0b0e 0x220230ec26b04de 0x86c0cc4a918906))) (q (q (w 0xf9c3304a938056 0x1c7e025871e8cc3 0x179a04fc04b013d 0x14942aa45298a52) (w 0xe361ab838c8aab 0xdca201c3590805 0xd541b7437386aa 0xdc61aa837086df)) (q (w 0x14f22abc5250aad 0x148c29f453d8a46 0x179e2cf89ba8a7f 0x261254ac5b310fd) (w 0x149451049858b3e 0x2a5e06e86009443 0x6ba458c58d1161 0x5b40d841af82da)))) (q (q (q (w 0xd8e1a683628363 0x128a1bfc34f06fd 0x5ac0c044a38a3e 0x24a608889288303) (w 0x27724a7c063129d 0x16cc20f49dd8b42 0x27ce2d389f2883f 0x26e2182c3051329)) (q (w 0x148c4ba49958b76 0x26e622a8a0e92eb 0x1352507c33f1511 0x146c4c044d58b6e) (w 0x258e2cf89629303 0x13124b2c5a112c9 0x18ec00444c582d6 0x2631a80088c77))) (q (q (w 0x7ea31ac67303f5 0x19ec10741fb8cee 0x19ce35883a2841f 0x10fa1d1c6b30745) (w 0x1b3c21f46778d9a 0x128e36f84a2887f 0x19da2bdc7050af5 0x1c4c2bd46778e26)) (q (w 0x195e34f86568af7 0x2231ac70b0c69 0x1c1c33140098e1a 0x199638386648cc7) (w 0x1a9233dc7070d55 0x1bdc0fd469f8dee 0x18ee368863a83f7 0x1952339c6d10ce5)))))))) (q (q (q (q (q (q (q (w 0x1a7433346558d3a 0x193634e864c8ccf 0x1a5232fc69d0cbd 0x203400b46958d3a) (w 0xeb61d680168d3b 0x5a1acc359002d 0x1e2400b435586aa 0x1aae40580168d4b)) (q (w 0x5a1a5c34b002d 0xd6c00b435786ae 0xe9e1d3801686b7 0x5a1d9c3b3002d) (w 0x200c00b46b18f4a 0x1b363f980168d67 0x5a367c7f7002d 0x206400b46d1902a))) (q (q (w 0x1bde3fd80168dbf 0x5a382c7db002d 0x1ffc00b4707900e 0x1c363e080168e17) (w 0xeda00bc74f002d 0x3c1db4015802a 0x4e00983b6801f 0x128a1dbc59f13a9)) (q (w 0x169418244a382e2 0x1c4e4ca82ac860b 0x26023a7c339141d 0x14344b14789869a) (w 0x1f0631189648f4b 0x2082360c1790d81 0x9c0cc47db89f6 0x20423f9c29513ae)))) (q (q (q (w 0x21bc0078013002a 0x41c07e83548fef 0x41c07e88108ff7 0x182c33682848fff) (w 0x17bc38d87150c8e 0x17be0bc84f90a5a 0x6ec336c5bb09c5 0x201e4de82a49007)) (q (w 0x8440ce480b8e52 0x14244a7880d83e2 0xaec2e14815837a 0x62c13782949033) (w 0x2596195892492c7 0xa524c0c5430f99 0x275613589958312 0x2182507c4f70f95))) (q (q (w 0x13dc3f24a8989ee 0x2a6e27b88209533 0x20c254ec4f710bd 0x3f43584a9f89ee) (w 0x226c4424aa1820e 0x41c07e870c9547 0x2a9e0dd84de954b 0x1a0c554c6e7095d)) (q (w 0x13e42f782850ade 0xd1a555c52d02f2 0x1d3e541874f064a 0xd1412b825d146d) (w 0xc741a34aad8692 0x1d3e3a78344955f 0x17be2f785731555 0x29a555c3e9015d))))) (q (q (q (q (w 0xa42558c233047e 0x286c136802f805e 0xc1411982071437 0x2ace14c8349068a) (w 0x2ad61478a930291 0x2244257856f0bd9 0x5cc2584ab78dc6 0x101c0638575051e)) (q (w 0x87429e440d881a 0x23a4371840c8aeb 0x15d61e38574881b 0x16342fc85fb0522) (w 0x85c4964ab98b0e 0x2722496c5fd0bf6 0x1862321c6430ae6 0x169455949c98bb6))) (q (q (w 0x286c1494ab385f6 0x95c1034a1b84da 0x69c2664abb84ba 0x252a55ec4a10a86) (w 0xfb41d1494b88ea 0x69c5374abf87d6 0x2b0e1368a389583 0x2b164378abb0e7d)) (q (w 0x2b1e39987e91575 0x11d44a588db0925 0x31c20544758896 0x13f427c885c9593) (w 0x1fbc193876a9597 0xc7c1908780959b 0x22242044acd959a 0x1b5436988e9114a)))) (q (q (q (w 0x2440af48898926 0xf1412e808e959f 0x2b462a18a6e878b 0x2b4e189847d0c11) (w 0x2ba56ac3c70bf5 0x6941534ad780fe 0x1fc03480ae95b3 0x2b6e31189c880d3)) (q (w 0x132a56ec05d14c9 0x29a56fc4a10a86 0xc7c1a04ae18106 0xc3e187860695c7) (w 0xb9a572c5d11275 0xc8431742e78d2e 0x2ada34bc3490682 0x1a6a573c52d08a2))) (q (q (w 0x7ee161831503f6 0x17c218ac5210bd9 0x204216fc2df0baa 0x101a34dc06915ba) (w 0x23e256ec351069a 0xc341514ae98c46 0xccc4e44aeb84ce 0xa8e11482a295db)) (q (w 0x133a18ac51b0629 0x89c53744cf807a 0xbec49842278456 0xec267422b8b4a) (w 0x169417d89ba8077 0x148428e8604899f 0xefe1df84ac95df 0xd52578c38309b9)))))) (q (q (q (q (q (w 0x4c3594af38066 0x1bda57ac00f002a 0x210c00a800f0026 0x2bde2c7861e8def) (w 0x286a57cc5df0bfd 0x12ac2f64afb859a 0x2bf64748891080e 0x11f457fc5d11349)) (q (w 0x18e631c86689603 0x15b2581c62111f1 0xf7c30f4b058a5a 0x256c12082d6960f) (w 0xa52516ca2f145a 0x11443f64b098b22 0x2c3617c828e9617 0x209c3b78a2d0e69))) (q (q (w 0x1dc45168736961f 0x1bf424a4b11906a 0x8f40e34b138ada 0x17ca58ac4e309ba) (w 0x23ac2044b1785b6 0xbc1494b198926 0x2c6e1208554805f 0x159a56acad51605)) (q (w 0x236c302456783a2 0x17443024b1d8926 0xf661ec8556963f 0x2aa590cadd0fe9) (w 0xaba011c0ad0046 0x158c2484b238366 0x1b5e38a86d70be6 0x180c26e83b109bd)))) (q (q (q (w 0xea423543b18b5e 0x10c43d3446b88de 0x2c9623d876688df 0x108a593c0e30525) (w 0x284a211c5430ba2 0x284e313831b05ee 0x1d3a14cc5a50531 0x1e9a3a7c3210b6e)) (q (w 0x16ec5304b29886a 0x292e0228a4a94c3 0x2cae24988d90831 0x26e2596c4f70f5d) (w 0x26924dcc47d0ba2 0x2a141718b2f8ae2 0x114424986d511d2 0x2c9659287aa9663))) (q (q (w 0x72a3a7c6230e9d 0x136e029823d09b6 0x2342599c62313d9 0x2cde0768b3588a6) (w 0x181a505c8911415 0x22344528419053a 0x17c413f8408853b 0x174414e870f0d6a)) (q (w 0x15b259cc3f908a2 0x296c50b4b3b87de 0x150c3044a5b85fa 0x15ac37e8498967b) (w 0x2d0623d8884967f 0x22125a1c7670f56 0x4245a14b4581ea 0x2c925a1c0ed0202))))) (q (q (q (q (w 0x662592c0fb01fe 0x2caa25bc033096e 0x17024d2c9a50ae2 0x10e43db8b47965a) (w 0x130c1e5853e9693 0x64c1b38a53006a 0xbdc0368b490b52 0x13dc2e04b4985f6)) (q (w 0xa3c0c98b469697 0x2d2621c87b71692 0x138c5a6c4f10f61 0x13c02884b50b82) (w 0x1ac4030811b156a 0x16442ca826f0bfe 0xc1c149828f0b1a 0x114c3dc87470b4a))) (q (q (w 0x10c43d4844908a2 0x2ca43d684390f6e 0xfa41ce4b4f9692 0x1244274835d16a3) (w 0x23a436985c1080e 0x1d9c361888d08f6 0x46c08080511686 0x1b5a5a1c3f900c2)) (q (w 0xfe420c85c112ce 0x1b5e17d87b905b6 0x1a8631886a106c5 0x10242f980cb077a) (w 0x1b5447488910c82 0x1cc39781670926 0x1b5c07680f70236 0xb6c1fc87a30f06)))) (q (q (q (w 0x17ca065c2fb0f72 0x224e1f786d79126 0x540b383cd0a56 0x26c096872f0116) (w 0x56c1ca839900e6 0xc6c3b3811b02be 0x11c44fc847b164a 0x1d1c3dc846b0196)) (q (w 0x275c16d82fb05ae 0x129c2d48293152e 0x1ac413780b10f6a 0x1edc21587ab1686) (w 0x1eb421887a90872 0x32e27685c08137 0x2d243d0809b168d 0x2ca421c87b7169e))) (q (q (w 0xa544eb81988137 0xb6c16a87468333 0x8ac3dc8931152e 0x170457e8720964b) (w 0x21fc3d7830b1102 0x1cbc592857d0b52 0x1eec4fc80730ba2 0x8ac53e811b0f72)) (q (w 0x1ac4137809b01fa 0x10c43d483f91686 0x10e43db842b0f56 0x2d3c5a48b290f5a) (w 0x2bf61cf837e8137 0x24405683c50151 0xfa43978767073a 0x12441ba816702c6))))))) (q (q (q (q (q (q (w 0xf163a384170926 0x12660b383ef0931 0xc9c0af80910e5e 0x11c44fc847b0ece) (w 0x23a444686d5078a 0x170420484e90d6a 0x3543a386b108a6 0x45408c80e101ba)) (q (w 0x2ca43d6809b018e 0x1eac21887a907f2 0x26e21c87b70856 0x8641c984c3168d) (w 0x1b434b80af043e 0x1984311825d0102 0x187c30c82070d62 0x9c4139804b0476))) (q (q (w 0x57c2c885850b2a 0x1d9c08188e711ca 0x27e423d8acd0b6e 0x1eb43da847108f2) (w 0x10e43db842b0f56 0x16ec0e543938f42 0xab40ab82b10476 0x1d1c0b18767063e)) (q (w 0x1ac406980b70172 0x2c960e28b4c8173 0x1525a4c31f055a 0x20c0574b25964a) (w 0xc5c1038abb169b 0x2c940258093055a 0x2d243b381650e5e 0xe7401880b9078a)))) (q (q (q (w 0x124c248837507d2 0x23a444686d5082e 0x170420484e90d6a 0x1ed406381150232) (w 0x1eac21887a907f2 0x24e21c87b70856 0x182435483d506fd 0x1b4c06788a50012)) (q (w 0x2cac2498889007a 0x1d9c3dd8165134e 0xac4185831f0642 0x1e8c3c184c70b76) (w 0x32c3d740b987f2 0xac42be85890982 0x72c0fe831d032a 0x32e3d886b104e6))) (q (q (w 0x229430484c90b81 0x59424988ef0da6 0xc2c18f87bb0ece 0x1ec406582ad1476) (w 0xe54039872f0172 0x46c05882730736 0x1e7c1fc8aa10d62 0x10ac3d580931686)) (q (w 0x10c43d484390f6e 0x95c1f080a08163 0xfa405480af073a 0x101c248807f06ba) (w 0x23a436987470e5e 0x223406684e902ca 0x2cac2e087670d86 0x3b4081841911a2))))) (q (q (q (q (w 0x2d0c058806d0236 0x10c43d483f90126 0x10e43db842b0f56 0x23a44ce40938f3e) (w 0x1eb41c980928163 0x14ec2ff40938f42 0x1ec43d785910e26 0x3b427884f70562)) (q (w 0x1b4c44688850b82 0x276c55040b98f6a 0x2aec13882b1022a 0x17fa065c3410f6a) (w 0x25842c88261042e 0x1d9c08182ad0562 0xd0405c849702ca 0x2d1a05cc72f07de))) (q (q (w 0x32c05c83938b42 0x13c42e040b98602 0x2e42dd87b10197 0x1eac1a2862313f2) (w 0x176448c40b98602 0x182430383d50a96 0xf1644688a5082e 0x86c1ae8ac90291)) (q (w 0x14ec25289dd0976 0x13c427b87b10f5e 0xf1435a85c109d2 0xfe43d987a30f06) (w 0x1eec4fc83930412 0xc7418b8321040e 0x1d1c18080b90616 0x113c229844b0f72)))) (q (q (q (w 0x1e84049844908a2 0x1eac04d879f0576 0x10e421587a90f6e 0x2ca43d687b50862) (w 0x26e2d582928127 0x173205cc2fd0681 0xfa405643938b62 0x24c3d344c9812a)) (q (w 0x137406084de8127 0x13fc25286488183 0x1aa61208a6a8c93 0x9ac2d98a811529) (w 0x27e61f185548e5f 0x7042a78a8b1475 0x2a0602781ca94d7 0x2a2e1768abb1355))) (q (q (w 0x3024c5c98b0925 0x2a862d884ff094a 0x2b262d884ff0b99 0xd0a592c5490c09) (w 0x238c2654b29842e 0x28ba5a1c41d11c7 0x2aec1a04a8b9516 0x2d263128618968f)) (q (w 0x228a5a7c173156d 0x24ca451c88d0dda 0x12ba5a9c9bb062e 0x20025aac4a109d6) (w 0x2d2c4004b5789ee 0xd14168893296b3 0x114456e42d18692 0xa4c1378af295bb)))))) (q (q (q (q (q (w 0x24d41434b5b851e 0x2d7e0b289ac96bb 0x2caa5b0c92b0f7d 0x3d45b1c47b02c6) (w 0x15341c084dc96cb 0x62c14743818b6a 0x2bc62dc8af096cf 0x4d25b4c5a912c5)) (q (w 0x652165c2cb05f2 0xc042fe4b6b843a 0xb46168828e96db 0x17e25b7c4b90821) (w 0x14ec2d085db05fe 0x201e40386ca96e3 0xa4a5b9c0710235 0x191c1444b758b3e))) (q (q (w 0x2de61e1853c96ef 0x18625bdc4390fe1 0x16bc30ac6151636 0x2df602f81f29637) (w 0xd025bfc42b0fe1 0x38c08d4b81916e 0x2e1602f811a9707 0x29425c3c0e30531)) (q (w 0x29461c284a5037a 0x2d9a5c4c2650af5 0x10d43f84b8b85f2 0x8e611c8346971b) (w 0x13a42e04b8f83de 0x886110853e9723 0xd225c9c4a50981 0x2d742054b9584be)))) (q (q (q (w 0x2e5e10889dc96bb 0x2e6602f806b0695 0x5125cdcb7f0ff1 0x2d9c5ab4b9d81ba) (w 0x7c25cfcb7b101e 0x62c4028ba1837a 0x2e641a58b5909e2 0x2dec40780d501c2)) (q (w 0x2e7e5cf8b5989d2 0x16a40fa89631731 0x94c5ac8b570316 0x203c4048b9f05ae) (w 0x17124b1c4e916f6 0x258c3d18b57857a 0x258e3ec8b7b101e 0x2d665bd85c1101d))) (q (q (w 0x203c3ec8b6112c6 0x9cc15947d996f6 0x13045b584ba92c7 0x20122c9c5830b26) (w 0x6340f881bb09e2 0x2dae0dd81f096c3 0x1efc15f8b610f45 0x114c409874d1282)) (q (w 0x1ff43fa8b2115ba 0x4543f884350862 0x106c36188e9022e 0xd3c08587f906a2) (w 0x41c07e834b01da 0x2e442e085c50fb2 0x1d365bd880e8697 0xcac389434b8696))))) (q (q (q (q (w 0x1efa56ec7d91012 0x1fc23dfc2bf14fa 0x16142604b218a02 0x6ec56e81870566) (w 0x12943ec85bb0696 0x1e8c3df85c496c3 0xd2c3ec8b2116c2 0x2b7410e84c08f7f)) (q (w 0x203c2ce84ff0c92 0x1efe252834b0f7e 0x17040dd84fd0f45 0x1c9c304854109be) (w 0xd3c4c384790d92 0x12943ec85bb06a2 0x203c3df88171736 0x2e343fe435196f6))) (q (q (w 0x1c4c18583510ffb 0x8743ec834b1012 0xd2e25284bb0982 0x2dfc3fc82cf0ff9) (w 0x16842d388130fea 0x1efc40b834f0696 0xb3e5bd880f1722 0x1d3416780cb1009)) (q (w 0x2dec5a5880e859f 0xb3e167834b9002 0x170a1a8c3210559 0x6ec15945a7857e) (w 0x1efe071822a8e9b 0x81a3facb2911f1 0xacc15682710482 0x1f6440481bb030e)))) (q (q (q (w 0x1ff622485fe8ff3 0x203a2d3c4fd0b4d 0x7c2400cb7b147a 0xacc3fc82731732) (w 0x20043d181bb09be 0x1f642dd82cf0ff6 0xd9c3f847a3894a 0xa52167c2cf0f46)) (q (w 0xa523d1c26b0b52 0x1fc62d4818b01aa 0x20145bd80cb101d 0x13a45ac42cf859e) (w 0x27d2167c34b059e 0x4ac16c434b8b6e 0x1e8e0c587a28ff3 0xa9a093c12705b1))) (q (q (w 0x543674801913a 0x201641a8013001e 0x155a404c32d1585 0x9b41484813846e) (w 0xddc4f748178316 0x240e129890293eb 0x2682561c5bb055d 0x2686229899d02c6)) (q (w 0x263256ec5b509b9 0x174444b498d8b76 0xcc0ca489788a2 0x2c8625288028067) (w 0x114458ec5d11639 0x81c17a8af89653 0x324067863c85eb 0x2d66228864095f3))))))))) (q (q (q (q (q (q (q (q (w 0x3661fe80d90c7d 0xab402481030139 0x18a414c409d813e 0x46c039843a8c7f) (w 0x2c862818b2096c3 0x198c07b8ad90301 0x60633c86750c76 0x90e12183e70aa9)) (q (w 0x285c52d85911455 0x16dc1908627068a 0x1a4436488848cc7 0x1e2a52dc89f01ea) (w 0x1e8c3c94b7b8872 0x2dfe27a84ed0f06 0x1a945c6c0e114d1 0x2e66135810701fa))) (q (q (w 0x2c8a5cdc5430f29 0x2e443cc4b9f863a 0x3a44ca4ba396f6 0x3f435240e98b56) (w 0xa345a94ba5820e 0x17c15681f303e2 0x35407086a50372 0x2e9e2be8ba30f2e)) (q (w 0x2e9c5bfcb7f0b81 0x16ec3ca8b7b0f32 0x2e940708994974f 0x2656135857d174e) (w 0xa3c0f881b305ad 0x2e94070818900d6 0xa3a5d1cba30f2e 0x2e8c536879705ae)))) (q (q (q (w 0x160c0624ba7932a 0x2e9c0c18a369753 0x2e8c43f8a6d0f2e 0x3843524a37932a) (w 0x6e451b8ba781aa 0x9ac4ca8ba30566 0x16ec5bf8794932b 0x1e4a51bcb7b0f32)) (q (w 0x1e0c5368b9914ba 0x28dc5bd8799132a 0x28960e08a24946f 0x16ec0e0831d055d) (w 0xc745d282ac96ff 0x2e9a5d1ca3701c2 0x28de51b8ba3037e 0x2e9a5d1c47b0ec9))) (q (q (w 0xb5c49882b3038a 0x1e4c2dd85a91732 0x1e5c27a84fb0f2a 0x1e0c5bd879904d6) (w 0x1e642e08a37132a 0x23cc20c499596f6 0x117c29e85f891e7 0x25e45d38b5a88bf)) (q (w 0x7c426081b7037a 0x10d43c54a37894a 0x2e660c889dc96b7 0x28da5d3c5c50f31) (w 0x1e543c980770316 0x13c427b878b0f06 0x16943cb84e909fa 0x1e642e08b7b0f32))))) (q (q (q (q (w 0x60c0f74a3796f6 0x1b9637284cc9757 0x18125d6c3c306dd 0x26ba5d7c5d108f2) (w 0x22825d8c5af0c4a 0x2dec5d34bb388a2 0x13041e18974974f 0x2d2c3c94975897a)) (q (w 0x25d25dacb7b0f32 0x2ed42d484a50316 0x1e0c3c5850900ee 0x26543c38ba7057a) (w 0x25d65bd8799146e 0x26562d482eb102d 0x1e545bd80cb0f31 0xaf42e3497592ea))) (q (q (w 0x1e34218878a946f 0x2e9e1ef838c8f1b 0x41c5c24bb589be 0x1ac13986a4976f) (w 0x6ec5db811b0566 0x180c3174bb98b76 0x2ef65da88029777 0x2efe0de838509c5)) (q (w 0x81c035818503e9 0x6e40d989030d4a 0x2494156827304e2 0x170a5e0c3210f2e) (w 0x2a443b24bc389fa 0xc2c190831f0f3a 0x2dec4958798978b 0x1e625e3c9750f0a)))) (q (q (q (w 0x9c41574bc996f6 0x18642f189029797 0x11ec3c88627068e 0x40c442876508e2) (w 0x17042748bc101da 0x1e0c3c687970d86 0x171419085b7057e 0x2f1c3c389750f0a)) (q (w 0x2e940c684be979b 0x13a42558bc10f26 0x17cc2e0852b06ba 0x1144204840704fe) (w 0x2a143a286630f22 0x1e5c5e688e91122 0xafc3c1878d07f2 0x2f1c3c389750f0a))) (q (q (w 0x13c43ca46638b8a 0x120c3b24a858376 0xab40768103110a 0x1c842e08bc5150a) (w 0x1e742e8857b0d86 0xfe40b8816f0cc6 0x1e1415f87830f1a 0x17145e3878712ea)) (q (w 0x267c48141719792 0x1d963cb89590cc7 0xb6c331c6630691 0xc041a2499f8f2e) (w 0x1e1c1808764950b 0x1e1415f82bb0f06 0x2c843c9476592ea 0x2e8c4424bc18f2a)))))) (q (q (q (q (q (w 0x1dc08d80ed0206 0x1dc21d4ba38f16 0xa9c0768bc58236 0x5b45d187870576) (w 0x104c4ba878502de 0x5b63c88799080a 0x1e140b685a70f05 0x2234447879912ea)) (q (w 0x253c5cd416d96b6 0xc2c19e843b0c12 0x6e43ce82ad08f2 0xafc3b287830c46) (w 0x1a943c381070b8a 0x5b406d80d31256 0x2d6c3c8899d0e8a 0x5c43cd8413114a))) (q (q (w 0x25d43c283f9080a 0x1a7c34c416d8f32 0x267427b82e906c6 0xeec4cf862b0f22) (w 0x5bc204840b0516 0x7e40fb816b000a 0x1e1c15f87830f36 0x164ba87850576)) (q (w 0x2ee45b5818d1749 0x1e2c3ca879300ee 0x1406384f109ee 0xaec27487830f0e) (w 0x5c42e285c1057e 0x19f44ba878507f2 0x198a002c79902da 0x1e1c15f87830f2e)))) (q (q (q (w 0x5b64ba87850576 0x13c427b83751781 0x188c3c8879d13de 0x33414541f78c56) (w 0x1d940b6874505b6 0xaec3c1878703ee 0x22342e285c1057e 0x1435f86b50c8e)) (q (w 0x1e6c0b5816f0f32 0x2dec4ba878502e2 0x5ae12a8996800b 0x28e20b6c5bb1449) (w 0x143c6416f84e2 0x10744fb88f2800b 0xab415780ed0b2a 0x10220b8c4790b76))) (q (q (w 0x10ac3c541f7926a 0x2492002c0050f1e 0xd4c25141f98642 0x8861e5822084ab) (w 0x2dc2174c59b1605 0x16c406043538c46 0xf2e2d78b488183 0x205a20ec2f91739)) (q (w 0x13cc55e44a38b52 0x1a662758ade8cc7 0x205234fc5db15a9 0x15f455c46a58016) (w 0x1d9623c8b388e8b 0x29aa3c1c253171d 0xe941fa47858b76 0x162427243f587ee))))) (q (q (q (q (w 0x9bc3f843f789c2 0x13962778ac089c3 0x1a92310c6210d3d 0xcc43c2469f80c6) (w 0x13d427d88568d4b 0x1edc03a873e89f7 0x1cec276873c8f0b 0x112c22783a28f0f)) (q (w 0xc2625083088f17 0x25c23c6ca410f4d 0x8a416180b30076 0xa9c0eb8289050a) (w 0x26f433886471312 0x8a600281a704ca 0x8a40eb820b0509 0x69c13286710c8e))) (q (q (w 0x8bc31c81d68417 0x13940d384ef044e 0xec059863a844f 0xa2425882a7003e) (w 0x19a433f86e3111e 0xa6c3ec82650cd6 0x69c27781790942 0x6c144403b800a)) (q (w 0x1f6413286470416 0x1574257401b8536 0x75c00dc01b0dd6 0x13bc33c803b03b6) (w 0x99411384a1034e 0x14272851d02f2 0x139428e801a8077 0x69c27781db03ae)))) (q (q (q (w 0x5fc144401b8942 0x82e00286a082ff 0x2002113c5b30b99 0x2bb2114c88f111a) (w 0x26c44e944e58b6e 0x15762b985790be2 0x9c3f9805f06b1 0x216c57a46398b2e)) (q (w 0x176c2db85988d43 0x1e3e3118b6c8dd7 0x1e4602f81b903e1 0x1e4e008800b01d5) (w 0xa9a256c52f0959 0x101a134c0f104d2 0x22444748457136e 0x18c432780d08a5f))) (q (q (w 0x2d2c43740d1800a 0x193e1a3890310b6 0x121c2428827001d 0xbec327862f0c3e) (w 0x2e44437479594e6 0xce619c88b703ea 0xb5c481823d03d9 0xda43ca47978a4a)) (q (w 0x1e5c2c8858d006a 0x9ac539833904da 0x62414782f701d2 0xb5c11d815c86d3) (w 0x11b41da84410886 0xda401684110792 0x16ac327833f03da 0x29cc19c826d0b2e))))))) (q (q (q (q (q (q (w 0xbec17c80e904d6 0xb60c4828f05ee 0x130c074c2210069 0xb408d422186da) (w 0x10c421384330442 0x6241478a5305f6 0xb607185ab00d6 0xd54110c46d0821)) (q (w 0x104219cc3a70766 0x11ec423436986e2 0x11e43c0436d88fa 0x240a1b6c36d0ee6) (w 0x2a6c2e0464f904e 0x1dce2188405117e 0xce4027864f03d9 0x13840c582950b2e))) (q (q (w 0x38c2d581170ee6 0xbac17d8431005a 0x2e1419c464f85f2 0x62c14a85970ee7) (w 0xb407185ab09c2 0x1e5632782f905f6 0xa542cb826f0ee5 0xbec01680e30b56)) (q (w 0x18e408d477385f2 0xdc4236841107fa 0x38c2d583ab076a 0xeae17c82fb0862) (w 0x4cc1d4844306d1 0x2e0a1b4c3fd01b2 0x16ac1b443b58c9e 0x16ac31c833886d3)))) (q (q (q (w 0xdc4110433981c6 0xdc62a783f68443 0x20ac4da88930e69 0x18e617c875088db) (w 0x18e40b387870b81 0x1e5e0b3873e8f0f 0xdc423687870ebe 0xbe417d82db0c5e)) (q (w 0x21d454e85c086e3 0xe341b8863908aa 0x22dc1a38221074a 0xff406c8369025a) (w 0x78c038805f0672 0xb5c48183b503d6 0x193c3ca87730756 0xbdc17d82eb05f2))) (q (q (w 0x10c401680e30b56 0x1b3206cc433084e 0xa4c137843116fa 0x4b612980e30b56) (w 0x28a20f1c0f51655 0x46c1a081130482 0x4b40f585131702 0xb4101825312c2)) (q (w 0x2d9c21984270862 0x9bc2ca858d1262 0xa3c0c185ab0526 0x81a016c0e301b2) (w 0x9b4218802d104e 0x36414781830526 0x7b2016c5ab01c6 0x260c49d40d9836a))))) (q (q (q (q (w 0x4b637188910a5a 0xb60168431103d 0x1d0a0f5c0fb0e15 0x1caa110c72d02ce) (w 0x886110816302ca 0x16d4273852513f9 0xda646c88848673 0x3421b8c4510922)) (q (w 0x2c921d5c0f101ee 0x6ec51d43b58ae2 0x11b646e89be87fb 0x2462289c90d0c11) (w 0x12c425783bd0a62 0x11fc3024639800a 0x1ab41bf447f8bae 0x18c600286308c9f))) (q (q (w 0x18f2004c0050011 0x1431b463d800a 0x18ee002863a8c6f 0x19d233cc0050cf1) (w 0x1431a4675800a 0x1cae00289188c6b 0xf120fdc00503f5 0x1457c43c5800a)) (q (w 0x1600281808e5b 0x7ca0c0c0d31021 0x20423a1c05f0372 0x19e23b9c0d301b6) (w 0x3cc20c47878c76 0x1e6644c82b28f2b 0x12940dd850309bd 0x7b40cf8ad08f37)))) (q (q (q (w 0x13a4284807710ce 0x150c27586e48f3b 0x18c432546e58942 0x192e24086088c63) (w 0x1c2a3f8c4791111 0x213c00a800f0026 0x15ec13d80d09003 0x4f425480b3007a)) (q (w 0x17b420b8885003e 0x259c20484070be2 0x1c8439188e91122 0xb3c2e88b29175e) (w 0xe8a13dc47907f2 0xf41e884a98c7a 0x124400f835f0166 0x10242038417110a))) (q (q (w 0x1c9c47489670db6 0x11e41fc87210e46 0x17f42ee8468902b 0x9c0f748178bf2) (w 0x142426f488983e6 0x29a449c5950b1a 0x23660328abb0102 0x138a328c0090ca1)) (q (w 0x23762dc81bd0716 0x1aba068c0b301a1 0x2662479c47708e6 0xab4158890d8366) (w 0x24344b249198b66 0xcac30f490d855a 0x1d362dd874c926b 0x14940608505104d)))))) (q (q (q (q (q (w 0x10dc42745058a4e 0x170443745058a0a 0x25c62dd879a9277 0x12fa4bac0470719) (w 0x137c26e81e1071e 0x260e29385230a4a 0x12ec0f0838f07ed 0x14944c1857d097a)) (q (w 0x1ed21c7c5270a46 0x216c413838f09fa 0x213a1c7c4e909ee 0xe3c2e0484f886a) (w 0x2a9a1c7c50510de 0x14c26e45058b76 0x19ec1bf498389be 0x10e4413437f8d5e))) (q (q (w 0x265e08582b28cf7 0x266607e81070d39 0x21ba4cfc1a71311 0xe3c432867b0196) (w 0x26c60638b60871f 0x185a4dbc5350e55 0x2d424fbc6250b5e 0x83401d49fd86ea)) (q (w 0x9944cf8285061a 0x19a4376888f0cfe 0x5e433586e3095e 0xac2512c4ef0942) (w 0xab2514c2af1502 0x19ec49d4a418216 0x29ae2da86169277 0x209a327c63d0c9d)))) (q (q (q (w 0xcc25d4a8195e2 0x10c441a4033897a 0x2a9e06d811a906b 0x2cca55cc0f10831) (w 0x38434e4abd8b6a 0x1340af4ac181aa 0x12c0af404d80a2 0x29140494ad1809e)) (q (w 0x21ce23c8872948b 0x80c42d88fb0979 0x8162938523040a 0x141629385250a09) (w 0x2a2291c5b50c3d 0x40c15648fb811e 0x2b7e13582ae95ab 0x81642d85a90409))) (q (q (w 0x162576c585055d 0x3dc51140598c62 0x34c34e463186fa 0x174c22685ec9447) (w 0x15f42c6829095e3 0x1140f281ca95eb 0x2be62a3872a83cb 0x124a581c8f30921)) (q (w 0x252401d4b2588a2 0xb8416e817916aa 0x198a01dc52d0bde 0x74426649498dda) (w 0x74637186f116aa 0x202a59cc4790921 0x25ac4df489d913a 0x5ec1b084b092d7))))) (q (q (q (q (w 0xf441da841682f7 0x12c62a4856a876b 0x2d2633a81a50c6d 0xd1a5adc5d1137d) (w 0xfe42974b6d863e 0xa9411682a68a5f 0x213e427882696e3 0x13325bdc0dd1789)) (q (w 0x150c4df8b838ade 0x2e3e0358aa6970b 0x18da5cdc0730159 0x9a41148b9d81ee) (w 0x2e8e1f780588453 0x288a318c1ad0c61 0x33c31b4a2381b6 0x21bc27e893a974b))) (q (q (w 0x19ec5bd4bb98cf6 0x1fa25e0c84f091a 0xe3c51187431256 0x24ec274867b10de) (w 0x12345e087d1178a 0x1ed4427867b080a 0x2b045e24a239772 0x209c2768865129e)) (q (w 0x19ec437838f040a 0x24ec274884f091a 0x2b065dc87b5080a 0x1fa428284f110c9) (w 0x24ec274817311da 0x191c0668bb90f6a 0x21bc3e8899d0d7e 0x213c1fc875d0cf6)))) (q (q (q (w 0x1d7408c81f48ebb 0x1ed449d84e9071e 0x288c560811b1772 0x1dc41341199086) (w 0x2ee43da81190ebb 0x13d454088648233 0x19ec43785270a4a 0x209a476c93b09d2)) (q (w 0x1ed208cc1190856 0x13dc1024a239772 0x13a4511867b10de 0x13b442d42059276) (w 0x14144cc8865031a 0x24ec274867b10de 0x2b7443984188a0b 0x279c34883750d92))) (q (q (w 0x73415d8265054e 0x8143e885050fd2 0x7cc0fa819f009e 0xe3c29382030a4a) (w 0x3b4427893b09d2 0xfe433d886f0232 0x816511875d1446 0x1a744448a810399)) (q (w 0x42c08480ff0f6a 0x464102884311da 0xe3c29382030a4a 0x209c41a893b09d2) (w 0x426105840681ff 0x4661af83bf080d 0x217a0e6c35f080d 0x82a101c7e50456)))))))) (q (q (q (q (q (q (q (w 0x48c0ab4205803a 0x37417c8ab4871f 0x141606e8940877f 0x69c105802103b5) (w 0x18ac1a44525840a 0x68c395452785f6 0xb1438141a386ee 0x194c00180f8858b)) (q (w 0xeec167878b0d46 0xc8415840f98896 0xf441ea85648ca7 0x2e1453a8b3c87a3) (w 0x1a4637688a50cf7 0x138a34ec63d0f15 0xc74103475d838a 0x1ed607f82b1062e))) (q (q (w 0xc3a124c2490ce9 0x175c1d1430f8bb2 0x1f46304860707aa 0x13123f4c31f0689) (w 0x13160bc826502ea 0x19d2413c09100a9 0x1aba41ac24f0496 0x92222bc457089a)) (q (w 0xeec1054249849a 0x214a126c4090816 0xeee42a87c911ae 0x82a421c0c7140d) (w 0x8ac3f7484f873e 0x187a42dc8790fae 0x15b2432c15f07ce 0xef655f83a3077a)))) (q (q (q (w 0x21be2db832115b5 0x21ce311862b10a9 0x1f8a476c05703b9 0xc8430c493b948e) (w 0x41c36849418b6e 0x281e18087489333 0x284e07f8a130689 0xc6a511c53b0329)) (q (w 0x3fc103431b81fe 0x22de07f88b6840f 0x26aa389c0ff0e25 0x3fc3d249ab81fe) (w 0xbc607f82f08f4b 0xb5a4b9c0ff12e5 0x3fc50b42d781fe 0x1f0607f87c0942f))) (q (q (w 0x24ca513c0ff144d 0x3fc195493381fe 0x28be07f8a2e8657 0x2a0a523c0ff14fd) (w 0x3fc4bc4a7581fe 0x29ee07f8a7a92f3 0x25924adc0ff12b5 0x3fc007496581fe)) (q (w 0x29fe07f8ab2801f 0x25da540c0ff1559 0x3fc496497781fe 0x2a0e07f8aba925b) (w 0x52009c0ff0025 0x3fc516401581fe 0x1d3e07f874e945b 0xb42556c0ff168d))))) (q (q (q (q (w 0x3fc54542d181fe 0x2ace07f8b529517 0xbd2481c0ff1205 0x3fc5c042f581fe) (w 0x246607f89189577 0x236249ac0ff1269 0x3fc4e148d981fe 0x3fe07f890c9387)) (q (w 0x922486c2670e05 0x18dc02c81d515d6 0x99c1624059859e 0xb3c059865083ab) (w 0x99e16b828e8493 0x57a162c5d51219 0x28ac51446518486 0x243613585b70642))) (q (q (w 0x2a5a514c2f91261 0x287c2f94ac18b52 0xb9e31a82e6943f 0x99a259c52d0965) (w 0xbdc18d42678312 0x2b6e1a383490c6b 0xb5c575c31b0689 0x2b6e56d825304b2)) (q (w 0x5ba5a3c1b305ad 0x94c12c89031352 0xc6a0b7c3270d2e 0x2d4e1a2834904b2) (w 0x1e0e0c5878305ad 0xccc47385910c31 0xd0230cc5b70206 0x2e0645b88e79206)))) (q (q (q (w 0xc6c5dcc903068d 0x2d4c17f82ef1783 0xbec5a94bc78c46 0x61c0fa4bc98c46) (w 0x177c22f4bcd9576 0xc14481892d132a 0x169417d852704a6 0xd1418b890288bf)) (q (w 0x240c5574bcf8692 0x2abe5e782ef14ea 0xd25e8c18d03e1 0x15cc1424bd380fe) (w 0x2f5e038873497ab 0x17c25c9c5031725 0x21429e4bd597aa 0x2f660a485ff0106))) (q (q (w 0x24825edc62715b5 0x2f76198832b05e2 0x2f025efc0bd0289 0x2f065a982ed05fa) (w 0x26ea493c107124d 0x1ed25f0c5a90316 0x2f8e14788b10306 0xcbe1978329040d)) (q (w 0x2f62473c12311cd 0xa4c14785910316 0x2e25ecc5a5060e 0x33c12440b984b2) (w 0x2f961f784908493 0x2f125f3c5851471 0xf8c2454be9818e 0x3fa5f5c9c913da)))))) (q (q (q (q (q (w 0xfbc0b440ff8656 0x2fbe1f7873297db 0x6d45f8c09900a9 0x26664cc87ec97e7) (w 0x81a5fac2730e99 0x29e453a4bf7862e 0x151c2b54bf9979e 0x2ff6135874c97f7)) (q (w 0x14243a685951005 0x1014246843a97ff 0x16444834c018826 0xa4c5ec8183011a) (w 0x3942d2828f0292 0x1c1c2848802920f 0x300e0dd8ac297b3 0x30160ae804902b5))) (q (q (w 0x30125c0c1231701 0xaba602cb81116e 0x2e040a24c078b2a 0x302e1a082591813) (w 0xd041e4825f0119 0x2e0445b8c090286 0x117e315845e9813 0x214e3f1822b10a5)) (q (w 0x2e12606c0b702b5 0xbec5184c0f833e 0xb641034a318b4a 0x40c07e876c9823) (w 0x22c40c181890f6a 0xaa2609c26b051e 0x240c0fa4c15833e 0x305e0c589950a1e)))) (q (q (q (w 0x17c60cc1010235 0xd2412c88b69837 0x240c5234c1d868a 0x307e60e82ff05de) (w 0xc745fb4c218c56 0xa3c0f4834097ef 0x6d402f81ec83d3 0x6c633381b0836b)) (q (w 0x43608681110e15 0x4461ad8bd90d99 0x462333c06b0d99 0x2f6637188e90942) (w 0x16ec5908a210f35 0x239e50b88e68f37 0x24ca611ca750689 0x249c3c887430652))) (q (q (w 0x6bc33286ae8653 0x19960768be8835f 0x289c612c253142d 0x2ed42714c27979e) (w 0x288426f4bb58a0e 0x30ae05e82d89853 0x15aa616c0e9097d 0x90451046fd8dfa)) (q (w 0x1d3444982ad185f 0x29ea5ffc1bb17fe 0x2d1c6094a7b8ffe 0x1dfc18f892915aa) (w 0x167c3004ad5818e 0x4343da460184d6 0x275c0c484370eea 0x2b542d9859f130a))))) (q (q (q (q (w 0x9ac06384790906 0x2b563ff87b4821b 0xa3c45880e50306 0x1dfa609c26b05f2) (w 0x3b40818b2b02c6 0x11644618851178a 0x8ac43a8c130ebe 0x31c1fc8413080a)) (q (w 0x58c580410d821a 0x1db4368801708a6 0x41c07e822b0e16 0x275c3da476d8206) (w 0x10dc3b64c1384d6 0xa4c16d89850312 0x28a4609826b0b3e 0x31c08685b30b3e))) (q (q (w 0xd1c6128bce821b 0x1f243b4862d063e 0x1f0a3b6c4790906 0x18b46134a298872) (w 0x8bc10682e69827 0x2c7c2f885ed0586 0x8362e884511102 0x1da2161c4370f91)) (q (w 0x3b40818b2b02c6 0xb5616d82d485cf 0x99a086c10d1209 0x29f451d87ff0366) (w 0x99e13580c710ee 0xa4c612cb9f05ad 0x9ac13385b30b3e 0x18946134267818e)))) (q (q (q (w 0x18643b44c318fae 0x194a30cc47108f6 0x9c45dc42e785ce 0x1f24229861905ce) (w 0x18946188749086e 0x1f4c3eb85b30642 0x17041fc810d04ce 0xbe407287fe821b)) (q (w 0x9ac5f142678b82 0x2bd40c18bf685cf 0x20440dc82b3055a 0x39413382e701ae) (w 0x99e13585c105f2 0x99e13380dd0c01 0x6cc2e88a3b10ed 0x9ac16d82d70be2))) (q (q (w 0xb6405e82e68c03 0x6cc0dc82071022 0x60c0c48bf7055e 0x24c414788b10afe) (w 0x274c4a287190c02 0x9ac115887508b2 0x41c070881085cf 0x17043af82e7016a)) (q (w 0x2fdc4a1460187f2 0x2a4230cc2f705ae 0xc7c35a877f114a 0x22d443f89d30616) (w 0x29f443b83f90afa 0xb6405b88109523 0x250c15682070372 0x60c3da8bf70b0e))))))) (q (q (q (q (q (q (w 0x1864548802f1376 0xfe43af82e70c02 0x2c8a173c26b0b82 0x2dd44eb82d717ee) (w 0x18062cf85b304d6 0x180230cc26b1849 0x179a300c2e7022a 0x180430c87b50306)) (q (w 0x9ac13382e70b66 0x11441614267821a 0x2e12161c90f11a2 0x1b1c36486f30e4e) (w 0x2264617880285cf 0xacc2ca82ad0a0e 0x1c6410645e78b66 0x102435a8945114a))) (q (q (w 0x18a4613460188a2 0x1db43e486010faa 0xfe409c8c311826 0x1db629689cc8c03) (w 0x243c3e584590ba2 0x14344e2490f8b3a 0x2eba4e2c62d044e 0x22944e287c91302)) (q (w 0x274c2e886b5139a 0x1f0a4e2c3f908b2 0x18a4548c2270a22 0x17043e989c50faa) (w 0x1f2423c8b34938b 0x179c11380ed0c5a 0x243c4e285070376 0x17043e983f90c06)))) (q (q (q (w 0x11c407682c2921f 0x15fc2c283cb124a 0x1f5c3128a910642 0x1f4c3008749121e) (w 0x4362e0810d04ce 0x2772133c5070725 0x40440842c3830e 0x4f4106460181f6)) (q (w 0x1b2444887270be2 0x23444428b2b0d86 0x17441fc847908a2 0x3944908c08827b) (w 0x394300420d85f2 0x3b409e88c4921f 0x37410648c58b82 0x1fac4b4877f041b))) (q (q (w 0x1db2490c5c1021a 0x11644618bc5018e 0x174446289210ebe 0x104c2e083f9080a) (w 0x81c4d488088edb 0x1db45ed88769013 0x97c39f48c58b82 0x271607a8b409243)) (q (w 0xd0412c82531011 0x1b0a548c2f9064e 0xa3c442817315ce 0x2a443bf80dd08f6) (w 0x170442880ed05f2 0x4845d4829295eb 0x234206bc26f01ae 0x3d4591c47b17d2))))) (q (q (q (q (w 0x114457a8a910efe 0x1fac20288c510a2 0x1db443b810d0826 0x101421d4a918b82) (w 0xe5c0fa4af58826 0x2b41f8808f0312 0xb5c17b8095014e 0x1cfc3c2825f0682)) (q (w 0xc9c3af81cf02ce 0x2b404a82d6811f 0xfbc39f825f0682 0x2794388478587d2) (w 0x14b403b87850dae 0x1d7c22c8af5011e 0x23e19385c110a2 0x23c4f2cb650efd))) (q (q (w 0x1d7c22c88c510a2 0xfe43b688771522 0x23e08685c10fd6 0x1db614781890c01) (w 0x38414680d91021 0x2dea06cc11b01aa 0x2f12462c307121e 0x17c408476d8eda)) (q (w 0x2f1406c80d501c2 0x243e24287f681b3 0x214209ac4850269 0x3744834a9188be) (w 0x6c43c5490785f6 0x2cf42a4854b0552 0x1d7a0d8c60913c2 0x241e2248453120e)))) (q (q (q (w 0x1244f0c0ad0e7d 0xfa41f7890300be 0x2f14248826d0c3a 0x31c36982930eda) (w 0x101444288d1111a 0x21da57ac48d0826 0xbec57a84791792 0x2a4445a8907166b)) (q (w 0xcf453248b590ea 0x59c1f487850e7e 0x17c36a84930922 0x11e4204881111d2) (w 0x31c06a80e108a6 0x1db460e875f10ee 0x3d43bf88c5178e 0xbec548848d116a))) (q (q (w 0xfe4202808f10ea 0x43420985c10fd6 0x8f411b81ec811f 0xcd4408861f00d6) (w 0x1ac408476d9836 0x2e2a462cc1b0236 0x1e141b8490781ba 0x1db4300847100d6)) (q (w 0x21442098405178a 0x29a42c68591064a 0xb5c06c860101c2 0x2d8c3bf83270682) (w 0x4f443b89070ebe 0x1384461885108a2 0x62c1fc8413080a 0x23c42e89951206)))))) (q (q (q (q (q (w 0x305c41440d98b82 0x2314070881100be 0x3b407a877f09c2 0x217408687eb01b2) (w 0x1bfa06cc5c1011e 0x240c2934325860e 0x170443a885d132a 0x1d7c2298b348a4f)) (q (w 0x21440c585a9064a 0x170443a885d0a4e 0x1bfe4ee82068a4f 0x17fc26183c106dd) (w 0x16444ee853b0a1e 0x293c1488abb01c2 0xbec4ca8903051e 0x21d429380f50efe))) (q (q (w 0x21742d4818b01b2 0x17043f58405011e 0x14245d0408f821a 0x128c52786fe81b3) (w 0x7c40fa823112f2 0xf060c580770a1e 0x199a251c0dd1619 0x22dc1a244c384de)) (q (w 0x199e21b808e8a4f 0x1dba37fc10d0fb9 0x83637f8969041a 0xec6283854f0761) (w 0xbc4404847b0edd 0x127c1d583b1110a 0x2d5425783611046 0x1c54478860b080e)))) (q (q (q (w 0x4e41fc8a11139a 0x1db657386c308a2 0x11ec3668c1b0edd 0xeac149888504de) (w 0x101c2f9836105b6 0x1b9c4a287170812 0x1db42b784af0dd2 0x11444da8ae70d86)) (q (w 0x60c0c4882d103e 0x37410684a302e6 0x4343ec83f90272 0x199c253808f0b3e) (w 0x130c08d420d8dfe 0x27321d5c2951836 0xeac261c0c7136a 0x1744253859f07f2))) (q (q (w 0x1cd416a81e88dd3 0x22dc2618b730236 0x4f407686e90306 0x207c3b7845308f2) (w 0xfe42e889690ea2 0x18f20f4c4a7011e 0xb5643d83a30c62 0x20b4261c62515b5)) (q (w 0x199c047820d03d2 0x13620f4c82b0dfe 0x12f4228835d0a56 0x294c16d87e30982) (w 0x14340c58b67086e 0x3742cf83f90fca 0x1c2c03587a4841b 0x62c2708c1b14a6))))) (q (q (q (q (w 0x136606e88490eea 0x1dbc076818b0755 0x25a426c813d1042 0x14fa1d5c0dd0b3e) (w 0x172c0fa43c38786 0x62c261886089b3 0x83421b83ab0946 0x8360f4808f021a)) (q (w 0x130425e821f0785 0x14342cf8b6714a6 0x1e0a1d5c8210316 0x26cc0fa8a4f067e) (w 0x1d54385845900be 0x2fcc16b44a38ba2 0x3b41ba8a4f00be 0x1ae44d986cd0ede))) (q (q (w 0x25a42518451027a 0x14345d8413d8ba2 0x2084286813d105a 0x31c06a80e1086e) (w 0x8343ee859f0756 0x4f6086808f03d2 0x7a409e818b1041 0x4f604784391056)) (q (w 0xa4413689030691 0x7a62cf82fb0c52 0x836310853d05d1 0xa46047863f0279) (w 0x2d943b786290a4d 0x1f743a8881f08a6 0x374146843707f2 0x4f40f481830522)))) (q (q (q (w 0x23c21c810d011e 0xfe01f864e811f 0x130425e80311759 0x16242c68295021b) (w 0xe941b9888a827b 0xfdc11b881307b2 0x18c0de894f070a 0x9b40c1820680c7)) (q (w 0x7c20f4c293051e 0x1bb416a428d82e6 0x6ac2664291911a 0x14cc4db41ab8a8e) (w 0xdce07d870c85d3 0x7ca1d5c693080d 0x15bc0ac44a3901a 0x56620383ab128a))) (q (q (w 0x170448243ab8a5a 0x99a047c08f0987 0x15bc31c44e18c52 0x18fe2cd89468c63) (w 0x56629b835f02b1 0x187a29bc01d0815 0xdbc4b945538aa6 0x62c09e89ae8ccf)) (q (w 0x121c487413d8a1a 0x1ba622084688d27 0x1bfe5b38a4f0219 0x22da09ec59f0279) (w 0x1db62fc83450a76 0x120624083771685 0x187a3c1c54d0719 0x12fa121c15f0486)))))))))) (q (q (q (q (w 0x1e16287818d06ce 0x3a60c6836701d2 0x24623d2c1bb1769 0xf4c01f432f865e) (w 0xfe420d8885054e 0x141c2888822807f 0x144621c87dc87a7 0x1d34156860f1131)) (q (w 0x2afc58148098376 0x230e50e8356901b 0x512483c5071011 0x30120a9cc0b02a6) (w 0x231a487c259067e 0x140c5b549478b82 0xcfc5c08146935f 0x2e419749b384b2))) (q (q (w 0x12345dd40b9863e 0x20a412f8068936f 0x1d7c0b283e90e7e 0x11ec5b18b2b06e2) (w 0xfe408187ff0efe 0x1d7a034c0ed08a2 0x21d416d82e302de 0x1704034887482df)) (q (w 0xfa42a088b280d3 0x219c284888b15ba 0x106c24f84a106ea 0x2844387888d0e06) (w 0xa04257449f8a5a 0x26f4446860b007e 0x99438d870f0e2a 0x1b0c01f47038192)))) (w 0x9fc1418ae70d16 0x99422887030be6 0x1fc0c90a5a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,231979223440663917566649083371293077455485437705601028),(4,1769950938648330244),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,7261835529744121306507266079662116),(17,936845489248256133),(18,103366240837765),(22,123159597981865),(23,1098981675319574661),(25,604186074354943536044875022504),(29,37782732347130698258620457),(31,93545605687295933120312550126848203987759239394402308),(38,999908531435200647),(44,421971238626470864130081873959527490043908),(49,5152306513329631457046234678747268),(51,8560081976655388745861),(52,5111781293694298422417980708806741),(71,6235476935654773530676),(73,11274756136),(77,959370086871089300),(78,927845989125062799),(79,113260906021007),(88,15385021453372368527389),(92,9187302800358569648278),(96,9187550532977523703905),(101,991335),(104,19949194611138482535448580),(107,6936791010669057196179),(108,8523301078498653831303),(114,846776247090651269),(116,76170776149823840748372101),(124,144296340892049234050952912657769606340614),(127,1148518521837527190),(130,17047691390),(132,56494218289625949693239314183582957572),(134,604184865318429938479321612437),(136,59848580340443732211957862),(140,881516070503235683983752314957),(147,75564874335441879278264467),(150,15385147564608570490916),(154,77077249086046436683112594),(158,77380439965325850861543593),(169,66497856815772078137598100),(172,37782769240638638900527181),(181,7674633757517367353480),(182,8781695141208258961583),(183,42374254146950279753472247071458697269),(184,7748727289404285971798725258649687),(189,107598235323386772274356229),(191,93091014604860055328292869),(192,9150292207624044707960),(204,73752887527039391577047172),(209,144296839210555928168030771995941166981159),(213,13208337187768711438383),(215,17614096554156082120619037040904036358),(216,285874654246192218547054963789029589222138564061609990),(218,792729753027379335),(230,12544240884268099321933),(232,69959081315365374035429581641683968041),(234,15237452002731642806327),(241,240188780772717484929842413599),(242,1035925232752582793),(244,9002857884217687482516),(245,8264857500384752599136),(251,1391662868097286164),(252,140200014921878),(253,38085074311364760144543774),(257,8412530530516292370486),(258,30225949706249592599814150),(259,12483674284),(261,30225949706249592599789572),(262,77078356174464369856839852),(263,129359047465727611898200076),(272,711654512695975969),(275,1153058410180968631),(276,68629448166560168975544797959681261572),(277,139100503318676),(284,140749300949159),(289,631424986976103888759909769366),(292,25691666153878105062809606),(294,6896266878942124250284575321800708),(298,224307217989731),(307,1153058410180960425),(308,11437373169657520111635),(315,9076897086833086128283),(317,314474552969088160097041571925),(326,1044928033423687717),(327,103366241058964),(328,37726193094674034116331834788630563544042649567236),(332,140754468380820),(334,1022576860345925811727336153143),(337,93693817303195487094300710),(342,104465886920854),(346,2892073),(353,9335097462319832473769),(354,15237573608719084118071),(357,981888634763567250),(359,67),(360,1153024870847832212),(362,267918644895784199447479418080907264428498130846236676),(363,12685058222),(367,1711436584052023325),(371,12655038448898946088998),(372,309517956961044677848063229998),(376,103915996954781),(378,76473561164703735578198173),(385,5152256973057601479186210794143804),(386,1153060604975915181),(388,107598235332395619655786537),(391,1720444882952609823),(394,208915598762076),(397,17114325164),(402,139100368961693),(404,1044935730206597255),(405,140200551833772),(407,9187302802008508194966),(412,77077544414117043620905126),(421,9408965508355497320607),(424,140200014823574),(425,140204712960173),(426,108311694327940),(427,109411205955716),(428,116008275722372),(429,124804368744580),(433,1459221259950268420),(436,1589822351347458070),(438,1144031963700273247),(439,954875284611965060),(440,37782510954693660796125206),(441,6641544021898312056884),(447,262474119257666047147430658054),(448,9408884439714182586569),(454,963883583378350214),(455,7010605008561659625614),(457,1153058410180968679),(465,15053020595190753755202),(467,112709740839044),(469,37782769240638638900527172),(470,113809252466820),(472,9408961000907847622825),(473,120406322233476),(474,115465033918152339079438415),(475,1121499673590669445),(477,8265132206217455468596),(478,67798091974239577311694488451628417072),(479,1026941673467609245),(480,1139536613296480425),(481,138554371514540),(482,562167573797991605099480959979389916266540),(485,1148555360644874430),(488,1657384043480211527),(489,136904835407974),(492,139654017458350),(505,1049461872507076812),(506,123159329702032),(507,1071984270166769830),(510,1148544910854865065),(513,981902380739747986),(518,1032498818955718821412696924228),(526,120958427046042),(527,1121500773102272671),(529,38388006945228844958466096),(532,1843286),(543,126941712488478997090025498),(555,119688268305299409180672066),(559,139103321890985),(565,1135030266232471708),(566,38387896242242555669512224),(567,14295564328),(570,4685909893919564873760),(575,1720444884026613847),(576,314470019275912684101796749334),(588,1585320401322614801),(591,12806807926189329500625790237625012471151361678602485914550294),(593,70126110063686956488917124),(596,262470492037476332790507159556),(598,13134550210374361784388),(600,13577375652582880043056),(601,13134644787616005259300),(603,1049447026616762533),(607,1062977070777794724),(609,12080447540),(610,28318010464897041616727438137292993056726893772804),(612,6494042131301458313297),(615,139100503318692),(618,77380661420841874503426226),(620,9482747946962290770056),(621,131404995559591),(624,1139547611298848937),(626,9445881522747390484639),(637,1035953266741813289),(642,139100503318685),(648,16711598134),(649,38387453524886736060530736),(657,9408965508356101619902),(658,3300651863963010210226986475856163430744604678),(659,140750106230943),(660,1144052860663316666),(663,15385147574503235821645),(667,12544168821172140580869),(670,130307430383788),(671,138554371571884),(681,77078245480477032680243375),(682,131407076245678),(683,139654017433774),(686,37782326446705681365180436),(691,111225234174688037286764581),(698,130307430523045),(699,314474552747736232911740125215),(701,1878068121400131634),(713,70126147096801536703266948),(723,8120606761),(740,4612068855185597153309),(755,76775977064509790529831062),(759,4612140914978859687977),(766,1153060608667254972),(768,1116980128896811128),(773,3449189),(778,77380661420849021262217422),(780,1107989424464371881),(781,1153061708313116862),(782,7896021713497137275014),(784,9408979025203169960124),(792,484582529526044505097337471571690489495588),(793,8191210140077953040531),(794,140200551882933),(795,1787965337157812228),(796,484579704875981214396874133141171615416356),(797,1823994134176776196),(798,1842008532686258180),(799,140204713124072),(800,15385147558010427047996),(801,37782326446705681700921364),(802,1535796199658586172),(803,3547445),(804,1121526065091354820),(805,14093884489945752133694),(806,3350797),(807,30830486412040401280090116),(808,8818579617206003556502),(809,1148553157192073366),(810,3350811),(811,3547421),(812,3547423),(815,3350817),(816,131401304367238),(817,13208440770560342286377),(818,74961665921338910542323733),(819,5111771404985539376773186914418820),(822,8560329705973257527462),(823,3481897),(824,3547433),(825,14942340130748496445506),(826,1783483730447679532),(827,126035018123768025208995866),(828,1819512527466643500),(829,945894395627069980081837105246),(831,3416373),(832,11400650838089163833364),(835,104466222489745),(836,2548009),(838,3137847),(840,124828343059151210058408030),(841,9408956492908697215096),(842,3350841),(843,9298276029015122174128),(844,1612358492500041798),(845,5030552625516973389041000359534712),(846,2150175606465360032561454028734468),(847,8523422693281852891271),(848,1026940575633997924),(849,262473514794756239832709087236),(850,1153061707843035311),(852,1108016912255041711),(853,80273342496875),(855,14610298737421724516418),(856,756685010740740136),(857,1026900988382969956),(859,3481969),(860,38386973855493776128655380),(862,1116992775226073129),(864,7221300422609028972431230869250068),(866,1724930340168548374),(868,3514711),(870,109960961769604),(871,954843394345042004),(872,1134987379439861884),(875,37782916796576829731733536),(877,3514721),(878,12654718666383810674710),(879,1143994578694602878),(881,3416421),(882,4685936921015491215398),(883,3481957),(884,8265145769249046364316),(885,77078356151936474907336882),(886,3383655),(888,3449191),(889,3481959),(891,981902380337037398),(894,1589831148581290032),(895,4949482416688061493138747324440740),(898,819735405523927094),(899,1035908187637710950),(900,15100969012),(901,1008886589873487968),(902,810728206269186100),(904,32644834489262066062721056),(905,1040435979809554582),(910,3137877),(911,113260906135695),(917,262470492037476332793191841836),(918,15089819494550180372486),(919,1121500773102297223),(929,1044935730676441223),(930,9445872512250003554485),(934,1040432131183288470),(935,17114833079),(942,74357498236005667501957255),(946,314474552489409757186391203893),(950,77380587633871626844995743),(953,1116979029250982008),(958,1026918033095172228),(961,77077839584549018143350918),(962,1062975419631083653),(963,262463237744553761983627837444),(964,4612176960270029594628),(965,123314344747336099095494722),(966,1035937876733272169),(967,1148557009039884445),(968,1044935730206638215),(969,954862087519248519),(970,12617996332616565121031),(971,9150233644883486449693),(972,74357719601440899416244374),(973,9371986446864738533545),(974,59487983425897504250148460536150294629),(977,1031424932129874068),(978,5050929127632399317604551198318726),(986,1107986125593870486),(991,139102516601013),(992,140204712960181),(1000,8276168942867201469388755357417534),(1004,1491011),(1005,1026930674324283433),(1012,140750106321055),(1016,314466089824205014045408100372),(1017,73752887527039391577047177),(1018,77380661434358717948068013),(1019,1117012568181407864),(1020,75564874335441879278280851),(1021,108314177495172),(1022,9335178535360133562461),(1023,1116993323036344440),(1024,1008926177124515936),(1025,8560329705973257527465),(1026,981901280825409620),(1027,12654745688531666354198),(1028,77682892794679635771465878),(1029,14130485214428430483478),(1030,67798660490775583349792275337153445954),(1032,1116972980930379896),(1033,139654017433777),(1034,63639366426696328461942222926344003650),(1035,5192923329947888899567644306800796),(1036,66527433252917),(1043,59847953106111429574983815),(1050,1783483730447704105),(1054,786518),(1057,9126993941),(1063,30226060386714034857099268),(1065,8264956577926615924790),(1069,9371612591466857545780),(1074,631424986976067851716553597078),(1079,140204712902839),(1081,141304223744096),(1085,12618036870511105556559),(1086,99517413433477),(1087,1107989974220185750),(1088,1720444885033271358),(1089,14093884498192089145375),(1090,1540282755446382614),(1091,779213455781740692),(1092,1044931881915957381),(1094,3383639),(1095,3383607),(1096,3416445),(1097,8781690621112601616550),(1098,37783433354953239219109968),(1099,38388006945224996063715360),(1100,1071984270166614182),(1101,103670074928321627548999702),(1102,948365436718558074480762478614),(1103,93694961032856553415680031),(1104,1531274456680013844),(1105,124825649627337670324174870),(1106,3383679),(1107,3137917),(1108,4686035996358868451388),(1109,38388006873161902185701407),(1110,954846142989500446),(1111,4685864854622810071071),(1112,135802303979668),(1114,614072969614444187564280291350),(1115,12819202207),(1116,14094442945646938538046),(1117,2039892),(1118,16643981396),(1119,983124),(1120,2039904),(1121,9076694401208206639236),(1122,74959636531758736717529208),(1123,983136),(1124,110512998875188),(1125,12080283700),(1126,1148557009576755388),(1127,74357424264358147099336872),(1128,3468402264857574031380),(1129,141295700902008),(1130,1148505326489878670),(1131,140204712886453),(1132,837764648178663557),(1133,3137889),(1134,8560329705974398263431),(1135,15033172052),(1136,15101247574),(1137,12654961887705280823366),(1138,1148518521434792086),(1139,7010546467264196223131),(1140,3416405),(1141,2892117),(1142,89465565527763906139070502),(1143,29319919527919614859722784),(1144,3449173),(1145,119687567288493311217205314),(1146,17046683744),(1147,10603986974),(1148,9445881522748867313852),(1149,515044717905901143068024832132),(1150,12214501430),(1151,8412724170455587283040),(1152,81919253839900),(1153,12483698857),(1154,12080578612),(1155,77682892871240829436764310),(1156,8191210155471250104470),(1157,109961162686516),(1158,9445881510100389503144),(1159,77681675061838704964509831),(1160,819737051435286580),(1161,1116974629257904180),(1162,1143996227424780340),(1163,1855536379099480096),(1164,9187334333253415149718),(1165,139104663568436),(1166,1098981675319402643),(1167,1098995419684708499),(1168,1116990025709322256),(1169,140754602557599),(1170,1148522370866495638),(1171,104465886945415),(1172,100616656642183),(1173,8120623157),(1174,77380587606836832189685934),(1175,2576175533993503016825790451154975),(1176,1098981675453816980),(1177,105015844151461),(1178,77078245480485829779841196),(1179,12580931688989460824084),(1180,983126),(1181,12214599734),(1182,257522057164249056065618214932),(1183,29319661241973535297241117),(1184,1153061709118423223),(1185,855784546259771542),(1186,3514709),(1187,852064),(1188,15237582618668392964137),(1189,1720444883154198590),(1190,116010759012502),(1191,1040442026653720711),(1192,1044934630963486856),(1193,115465033918152339079282710),(1194,38386973832971928157290518),(1195,1143997327339405366),(1196,140754468339869),(1197,140750240522385),(1198,3121509),(1199,106389051217826614903808017),(1200,12617900199),(1201,1107986124788383891),(1202,1148518522240204950),(1203,3449175),(1204,4686035992510107934751),(1205,38387896242240905932324934),(1206,9445881522749001547998),(1207,314473645684251975838515740710),(1208,1071983720276615337),(1209,76171329691790631067287748),(1210,963883583378350217),(1211,140754602655889),(1212,139100905971886),(1213,1878069772278267964),(1214,1589839396126556220),(1215,37783433305410893599178784),(1216,1035926878865449012),(1217,9076870068535266394247),(1218,1121496924677243028),(1219,12618144956902162448454),(1220,11437260579666835972134),(1221,38387896215219308503482400),(1222,75566866777478066511241399),(1223,1724931989905834064),(1224,9003074085041039228997),(1225,6896623451315922887678104405975122),(1226,125906632220841),(1227,1108003718115508390),(1228,9297839136966555172918),(1229,1711437685778645084),(1230,12544222866021097578525),(1231,93695551328666912121331753),(1232,29319919496391666742583325),(1233,1540282755446382662),(1234,309514329740872988338164072470),(1235,38386973855493775927328800),(1236,140204578291884),(1237,140749300818077),(1238,1585320401456857105),(1239,8523427186985137373320),(1240,74961665921338909268254741),(1241,77681601274862410126303372),(1242,125357748363373),(1243,1157563659343356001),(1244,4686035998005518393373),(1245,1098981675453816996),(1246,3547447),(1247,1720444884832018526),(1248,1711436584052219964),(1249,1040433780048076967),(1250,12618009843415648755743),(1251,9003042535651304448173),(1252,9445881522749001416894),(1253,37783433282889047305846804),(1254,37783433354950489835978772),(1255,15200680126069894455316),(1256,1040441476292984872),(1257,12544348966810663755796),(1258,9002835366219214913669),(1259,1098977826827509908),(1260,109960827248721),(1261,8117414155483744444549),(1262,9335097462319832473764),(1263,1531332180906229780),(1264,74961075454353280875823120),(1265,12544222866021097381908),(1266,5030428807029382116473961313656861),(1267,215426352397754669868924583958),(1268,1153061708783009975),(1269,9224227824150620070042),(1270,9445881522749001547966),(1271,12618144956902162473030),(1272,11437233557519181594646),(1273,8560320698775009263749),(1274,103367843513969610435764303),(1275,1148555360645005502),(1276,131407076384942),(1277,63475173286816934754680979),(1278,8560194581487600410695),(1279,9445881518896482418832),(1280,1139547611433173224),(1281,38386973832974677473402909),(1282,936828446616682629),(1283,1139514621653581852),(1284,16913473660),(1285,1878069770868981820),(1286,1153052908998426768),(1287,1026919679208005684),(1288,1711436586065633372),(1289,9445881507351945978004),(1290,9372062948129113825311),(1291,12685000861),(1292,38388006841633956014825492),(1293,9003038032051945513128),(1294,1107994922022486151),(1295,114854631251345926030852133),(1296,139654017376430),(1297,76473302878739515617616004),(1298,735374770530772821302925762601),(1299,140749770719389),(1300,16711581748),(1301,1153056756819443887),(1302,140749636362385),(1303,140750106124433),(1304,1153060607593193620),(1305,140753394696365),(1306,1040435979809603759),(1307,66527433252905),(1308,75564874335441879278280861),(1309,140200014921894),(1310,991273),(1311,1116972980930379817),(1312,118210252169382),(1313,1843320),(1314,15100870713),(1315,140749300924575),(1316,841874186793267153695102640210),(1317,9076843046387410083975),(1318,77681158607051135160295560),(1320,77077581330140232613699719),(1321,124806717800596),(1322,140753528930479),(1323,77380661420849018577494191),(1324,9445881521099733713071),(1325,232759024658453856363122958367),(1326,8120999977),(1327,17181409343),(1328,1040432131183132807),(1329,614066016741459404854550765623),(1331,14020088513048594579485),(1332,1031423832416747653),(1333,9445881521099197178046),(1334,1107986125795221654),(1335,13208364209916567396390),(1336,1040435979809628310),(1337,963870386419851397),(1338,16980091054),(1339,9408965512753543889007),(1340,140749770711190),(1341,77078171409751418980040824),(1342,140200014946454),(1343,1153060608130064552),(1344,140750106321041),(1345,12483698833),(1346,140754468454557),(1347,1855533629716447252),(1348,1144039658134380649),(1349,140748159950993),(1350,100616455315606),(1351,1116992766971650089),(1353,125355601207437),(1354,1121500773102297238),(1355,134152566751389),(1356,1026920778719633462),(1357,125357748330601),(1358,1135032458745421929),(1359,1026937271394050132),(1360,1121527164602982497),(1361,314465182945363842492390629398),(1362,824257697989820468),(1363,86321730224261),(1364,15680218908594258329636),(1365,792713258406576209),(1366,104466222629009),(1367,140754468397225),(1368,860283745827127432),(1369,9002871398865464369329),(1370,68916889132202542184505492),(1371,126035128867289459990429732),(1372,12617996332616565317651),(1373,103365905580191),(1374,1148557009174192318),(1375,15053020599039849799746),(1376,125906229543069),(1377,1040435979809603750),(1378,1116994974048518160),(1379,837769598127751184),(1380,1153058410180960485),(1381,136354743525417),(1382,105011816611870),(1383,8191210140077483237511),(1384,999903582089371783),(1385,14093884489946423025695),(1386,74962477438447873818656888),(1387,7674638254518985359493),(1388,93693817303195486557224967),(1389,140754602598569),(1391,1107989974220185766),(1392,6494033123002691993736),(1393,103366375375007),(1394,1711437685778587708),(1395,126035128849273411945013284),(1396,1148557009576886460),(1397,140754602655916),(1398,1108020211259728038),(1399,210015244607582),(1400,1711436585126027349),(1401,108312969494662),(1402,2765624551448441541034557917150161640731877398),(1403,9408947493957323702462),(1404,2251609940426824538008949281472556),(1405,9261364528668149719208),(1406,1468229558783762438),(1407,38388006895683750760775712),(1408,38388006895682649101434911),(1410,13577366645385034596400),(1411,77078245480477032680317118),(1412,1130537659036631188),(1413,9297978721614351212598),(1415,1153031467916574736),(1416,9445687828371732676624),(1417,267426484136043858984283013152),(1418,609136625549358428175966994566),(1419,1711471770639106140),(1420,29319919527918515347783700),(1421,77380661420850670529659086),(1422,38388006954232195318513696),(1423,1720444885033402462),(1424,1040457421293019305),(1425,2765597333179707606965237579540182180617773078),(1426,12987070831177568526368),(1427,1098995419684708530),(1428,38388006954232195318456352),(1429,29319919527919614859411478),(1430,1026913082138239016),(1431,37782510954696409440813088),(1432,37782510954692559136620573),(1433,1148557009711120574),(1435,45640528782188750431297556),(1436,12987079838376689066064),(1437,13577290084191100600337),(1438,1720444883556876350),(1439,33249297399069380650074144),(1441,272378244514564324466885181462),(1442,12617996332616766644255),(1443,851280947035054247),(1444,17613609726801645310645872814238875652),(1445,991333),(1446,7674638263315883761800),(1447,126036604683378749644513372),(1448,8560194582591139020881),(1449,140754602655913),(1450,1603340847884836900),(1451,8120623145),(1452,15385147560759206117436),(1453,1720444885033345118),(1454,210474592166844187422956601364),(1455,1585320401456848913),(1456,74961665921338909268279441),(1457,29319845718422569682706454),(1458,29319845718422571293335581),(1459,1031427680908943508),(1460,1031423831812767891),(1462,140749770719391),(1463,604186376475677435718452682900),(1464,11437233557518980341782),(1466,1121499673456427156),(1467,15975132598552018321428),(1468,130307430326444),(1470,1044931881915957383),(1471,127005875388591),(1472,6936750483770103275675),(1473,13208422760010325221414),(1474,115465624213968196417077286),(1475,140754468642997),(1476,15385134050509878386741),(1478,125906229543045),(1479,92919269867653),(1480,1908857),(1481,9003051565391419875492),(1482,140750106206353),(1483,9335097462319832506541),(1484,9335097462319832539309),(1485,936859235224002702),(1486,119989097627488584571437060),(1487,1107986125593895081),(1489,29319439795442170049118212),(1490,119989023840511190087385094),(1491,1076477972109123718),(1493,8560104498502420471974),(1495,14093884498193632993367),(1496,140204444549301),(1497,12544348973408069525524),(1499,100616656552071),(1502,40878466961410820634091620507504132230),(1503,74357498236005667703169159),(1504,140754602500253),(1505,8120631337),(1506,74961665921338910543364244),(1507,17114833065),(1508,140204712566953),(1509,1107989974488637606),(1510,70126146993207749419196552),(1511,140750106321065),(1512,8560320667435773526149),(1513,59243416400319521383055493),(1514,940927521757099717952000139300),(1515,109962505297936),(1516,126034354081518715711144013),(1517,140202833518761),(1518,77076068480927015890034836),(1519,8117414155483945795731),(1520,1031427681043259561),(1522,1585320401457348625),(1523,75566903486297736943493277),(1524,74961665921338910543364117),(1525,5192928284428498070106432943407262),(1526,10625761480152992432156),(1527,819734303528853558),(1528,59848285179034901876375687),(1530,1040432130579153043),(1531,12819292332),(1532,1153060605110067350),(1533,13577272069241694453807),(1534,1040432131384615062),(1535,9371986431471575703702),(1536,1117002665260933205),(1537,1040435979809603753),(1539,1108010315655078054),(1542,8191210140077483270291),(1543,115465624394124825962799198),(1544,75564874335436931207626906),(1546,11437733460926244732950),(1547,1031434827734524040),(1548,87421107634311),(1549,92919404068999),(1550,140750106206367),(1551,140754468282527),(1552,139103321792671),(1553,140754468454574),(1555,140749770662045),(1556,628947897455209185316324098214),(1557,75564874335441879278215315),(1558,623991905946860888497117528197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b842f98283095d 0x32401f82910e1e 0xfe422881590a5a 0x9f45b8872a807f) (w 0x1c6425785f302fa 0x251423b888f0dce 0x102446889cf0d76 0x15bc2e985d5007e)) (q (w 0xeac0ac835d093e 0x114440783f90a5a 0x1704414808f04ca 0x217408a80e8807f) (w 0x3b443a8019007e 0x9f62e0882900ee 0x10f41ce83e10fed 0xd74351850f010a))) (q (q (w 0x2b4203885d015e 0x1cfc474803f04be 0xfb41f586c3019e 0x23443af816507d2) (w 0x2d945958371110a 0x9f4300877f08f6 0x203c1fc882900ee 0x1a43f5887508a2)) (q (w 0x251c07689b710ee 0x7ea034c5c1011e 0x10ea13ec2a7045a 0x10143ff88890a12) (w 0xa460dd848d0826 0x11cc34a81590745 0x2344160885d08ee 0x10ec06386430a1e)))) (q (q (q (w 0x104c20288c502de 0x1144407848d07f2 0x6140fa829b10ea 0xc84493881100d6) (w 0x9642db865304e6 0x26dc43b81cf01fe 0x1704034808f128e 0x2d8c5c7875e87c3)) (q (w 0x9cc40883e10efe 0x16dc1908653124e 0x1a443a845107f2 0x17044a389b710ee) (w 0xeac1b0803e87c3 0xd5201fc45107f2 0x7c425f87850096 0xa2c2f981730a56))) (q (q (w 0x94c473443d8a1e 0xb6c17183410ebe 0xfc42e843d887a 0x56c05b882900ee) (w 0x11c4323871902be 0x102446886bf128a 0x10141938bc5018e 0x170424683f90826)) (q (w 0xfe047826508a2 0x1fac01f8b230efd 0x10144db887707c2 0x21d4228848d0826) (w 0xfe2e08069128e 0xe8a1f0c48d0c5d 0x174c299887b0d2a 0x17c42f988670582))))) (q (q (q (q (w 0x23940b781bb0c86 0x1ad4446880f0536 0x31c20489450e32 0x104c24681cf178a) (w 0xfe443a8451080a 0x18dc31e880c82df 0x56450883610ba6 0x56622883f90756)) (q (w 0x57c0ad80b70879 0xd944fe42c1818e 0x11c434984170922 0x56442e850f0582) (w 0x3c407b882900ee 0x1c640b787eb04ca 0x2514323888d0daa 0x102435f86b511d2))) (q (q (w 0x10141938bc5018e 0x203c24683f90826 0xf8401f887508a2 0x1704047894700d2) (w 0x2e3c139881082b3 0x16dc1908653124e 0x3d44d087eb0ebe 0xf840ac877f08f6)) (q (w 0x251c04783f9007e 0x2b5a01fc0690b82 0x1b3439a806b04be 0x41c07e84390ea2) (w 0x2ebc2ad85ec80d3 0xfbc03441598ba2 0x23441b880cd07d2 0x104c076810306da)))) (q (q (q (w 0x11e4082406988a2 0x2f5a1d5c6250583 0xfbc1f0c11b0872 0x10f64688371018e) (w 0x136224fc4510756 0xd0436f821900d6 0xcbc158825904e6 0x11e41b68acd1252)) (q (w 0xa6c312841308f6 0x33450c42198b66 0xd0416d882d0ea2 0x246405c843904b2) (w 0x2e631283f9063e 0x11b4197c5490c9d 0x59407989a71652 0x10e41f0876f07de))) (q (q (w 0x20b42e8845107f2 0x31c06480cf0872 0x156c4e6446d8c4a 0x11441fc85d1175e) (w 0x1b54248810509b3 0x102435a88e9114a 0x23c1fc80b908da 0x251c228803f0c4a)) (q (w 0x23c034849f0432 0x251c167803f0c4a 0x1c9c0ac882c80d3 0x1b0c36484391122) (w 0x1144160888506e2 0xfc31280b981da 0x114421e4159928e 0x14b447481088433)))))) (q (q (q (q (q (w 0x124444a86d50a66 0x31c06783e107de 0x1364248410988a2 0x1ad447488a50daa) (w 0xb0622883f90812 0xfe428880f70211 0x8642e882c10192 0x23c1d581050213)) (q (w 0x5644a3803f0c4a 0x2cf2034c2cf00d2 0x282401f41598626 0x11e4160403f80d2) (w 0x1bcc393867a80d3 0x2f2a10cc6c70d92 0x2422160c903067a 0xf7c4ba432d865a))) (q (q (w 0xf8653187ea8757 0x26e421ecc270ebd 0x1d7a236cb6d0efe 0x25a42e4877f1356) (w 0x11b43f582650eca 0x5be081816e88db 0x1dfc23d89a10879 0x12420b7c3f902de)) (q (w 0xdc221ec40911d6 0x1cfc1f78bc501da 0x1a423680c704be 0x104c202887708f2) (w 0x21d40b7846d891a 0x127e0b3893e82df 0xbb439f875f07de 0x248c60e890304be)))) (q (q (q (w 0x285c11f834685db 0x1cfc5a9825f015a 0xdc43af83e907de 0x1dfc23d80f516ca) (w 0x11b40b787eb05da 0x20a403b88c708a2 0x21d401f808f07f2 0x16cc3d240ad8b82)) (q (w 0x14342ce822682df 0xbb607e82b2847f 0xdc6286859d0b99 0x10e4133859d1041) (w 0x136650b8b5288db 0x9ea2adc0ed1109 0xb8c322427b88a2 0x194e228899d0c8b))) (q (q (w 0x26d432984d90ea1 0x150413d882d0762 0x208c13385810182 0xf4c25383f90872) (w 0x9ee2a1827a8763 0x1d4413d8bc11059 0xfe421c89b50ca6 0x27e213dc3b1094e)) (q (w 0x28ec4a089e90366 0x251a1d8c5850afe 0x2b401f808f04f6 0x200c1c881f284f7) (w 0xff41d843d38376 0x20821d8c2270b0a 0x2e408443fd8872 0xff411f84790c06))))) (q (q (q (q (w 0x9ec056803f011e 0x41205cc947059e 0x16742e681098b5e 0xfc05c83fd0a1a) (w 0x2b201fc27b015a 0x12a201fc03f1412 0x2142056c37d06ee 0x30042e0803f0c56)) (q (w 0x2c6058875e8173 0x204211fc62b007d 0x2f145c780d30652 0x1bbc058827b8206) (w 0x150c1a084cd03ce 0x219c0cf8a750942 0xc7c5ff8a8d1286 0xfe420984050206))) (q (q (w 0x2c62e088510c06 0x11fc1be822d035d 0x1a6459e8b850902 0xfe4250854317b2) (w 0x1b1c37986c3039e 0x6be44286c90e4e 0x16ec0dd82c10521 0x203c07681af10ce)) (q (w 0x8b614d85c108f2 0x24f420483610d39 0x7b4390817311d2 0x6e4185833d167a) (w 0x1e5443d80ef124e 0x128410c81af1022 0x2f1443380c701a6 0x1d7c1168bff171e)))) (q (q (q (w 0xa6c058877f1342 0x23c1fc8413080a 0x11e43018077101e 0x170401f823f10a2) (w 0x1cfc12f869a8163 0x112424883e907de 0x180407d80db02a6 0x18e4284828c82a7)) (q (w 0x152c433856f033e 0x181c4a582a90a92 0xc4c569830f167a 0x1d7c18081530efe) (w 0x1b8c3698727133a 0x223436489bd11d2 0x3b444286cb0d86 0x1704407803f07f2))) (q (q (w 0x23c132847900ee 0x19e40be8638835f 0x1bcc33985d90356 0x113c22586e30af6) (w 0x234424086c30d8e 0x99423c83f9110a 0xb52116c5430942 0x259c378817f0bae)) (q (w 0xa7c3238bd90af6 0x1b9439487210e46 0x99423c83f9167a 0xa3611680f10942) (w 0x1be4148c3ef0ad5 0x91c12f86ed0e7e 0xc2c150834114de 0x219c2a1822d051a))))))) (q (q (q (q (q (q (w 0x2e3c06988110d3e 0xfc04782790602 0x6bc25385c1101e 0x1e740fa422d818e) (w 0x5ac53a8abb0436 0xfa439f825f015e 0x1b54249849102ce 0x114c35a88e90dda)) (q (w 0x2f14116875f133a 0x23c1fc8413080a 0x6bc23c8077007e 0x2f12146c5c110a2) (w 0x1dfc4d0875f045a 0x2c43f581af051a 0x101411f885108f2 0x23c2e083f90826))) (q (q (w 0x7c460788668163 0x6be3ff818d135e 0xd5c19e8c2b1205 0x224c1fb81f300a2) (w 0x15040cf88670b9e 0x2b4c1548b3d0c0e 0x1fac53982650626 0xc040a9877f035e)) (q (w 0x1b4c393899d0ebe 0x1b244de88e90de6 0x1b2c36186c7111a 0xfe420980ed110a) (w 0x214423c850f00ee 0x102a0d7c5c10c56 0x23a4144824d0042 0xcf43a1422d8cfe)))) (q (q (q (w 0x2e3c0c0423f924e 0x1a4435a428d978a 0x8fc146875f133a 0x104c2028bff10ce) (w 0x214423c860307f2 0x2344d9429f8b82 0xf9424483a908ba 0xcf44878b8102ae)) (q (w 0xc045e6825904be 0x1c9c0d842d5971e 0x234436586c9137a 0x1dfc07a8313110a) (w 0x2f1401b80c705aa 0x73c2098405051a 0x214423c8603101e 0x5ac53a8bcc8653))) (q (q (w 0x59c1f4873f04be 0x1dfc36a84930922 0x267422989a111d2 0xa7c3f583290ebe) (w 0x18ac4288479035e 0xfe4058885d0a1e 0x1dc2e0803f011e 0x5ae2878a508163)) (q (w 0x1024001844f0d45 0x6be474822d0816 0x17a405c80b111a5 0x2212058c5c1007e) (w 0x11e442840b9900e 0xa7e2f488d30c56 0x1dfa160c2c103e5 0x21446108bc7142a))))) (q (q (q (q (w 0x279a1bbc5c1007e 0x21da0d6c1ad06fa 0xfc1bb8479178e 0x2d7c3bf43778b82) (w 0xc0412f8c1d0e7e 0x1b4c4ce875f12b2 0x2214361888d11d2 0xfc04783e587f2)) (q (w 0x251c1bb85c10162 0x1514471887a86ef 0x113c225878b015a 0x1a7c0c044a987f2) (w 0x2fa20c0cbc5171e 0x2fe43f544cd880a 0x307c3bf44d98b82 0xddc07684d901ea))) (q (q (w 0x2c62e080b1007e 0x252c24883ed0789 0x1dfc07a83e486ef 0x11e4272887689b3) (w 0x21bc43b44e588e2 0x1dfa286c4710906 0x53a272c47b09ca 0x1c01c8655023e)) (q (w 0x152415481b10f16 0x112c5698313061e 0xe61168720800f 0xfe01f86290161) (w 0x208a08fc63d04a9 0x20543e8414f8872 0xaa655787e68363 0x176601f8aaf0a21)))) (q (q (q (w 0x1d445e081591059 0x1b244748727133a 0x3d423d84190d86 0xfe421c8c1f0ede) (w 0x3d43628ad282b3 0x5640a7463988f2 0x166c01f8267011e 0x1e9a2ecc8c10bb2)) (q (w 0x1bb400d46538872 0x5e451282890cfa 0x102232ac2b904ca 0x1a142928945089e) (w 0x9941fc828716ba 0x5dc26245258572 0xd0c12381d7098b 0xc2c186852505b6))) (q (q (w 0x8b4345866b133e 0x9941fc80f101ee 0x149632a82b9034e 0x1d42339c6dd0831) (w 0x1a244cf46918872 0xd1402b830b03ba 0xc044ac811b048e 0x149406380cd0d22)) (q (w 0x69c15c867301da 0xb3c1fc84790ca6 0x3dc0d641dd84ca 0x16fc0ee88c6835b) (w 0x8cc49641dd8bb2 0x1a261a48525868a 0x1ad44de81d50989 0x1d5a0eac2b90d7e)))))) (q (q (q (q (q (w 0x267234ac7591592 0x1a543428699928a 0x166c16d8301050e 0x5dc08f81d48d2b) (w 0x1afc32382870512 0x77a08fc2b904ca 0x740108349048e 0x1a5408f824d0816)) (q (w 0xae4132822d0cd6 0x17ec18588b88043 0xf543488301068a 0x1124225844f06fe) (w 0x25144c3899d0812 0x19f4342888d114a 0xfe401081790512 0xae423c82650b36))) (q (q (w 0x1a42010c0f701e2 0x2e4229830b150a 0x11e4132802111a2 0xad40ef40218572) (w 0x20841f781790922 0x28bc22484ff0e6a 0x208c3b7892d0726 0x3d408d843900ae)) (q (w 0xc2c11980b901da 0xc044ac8345048e 0x8406380cd0d22 0x230423c86530572) (w 0xb3c2ec859b03ba 0x251429b402184ca 0x75c0ed868500b2 0x267c18684c50512)))) (q (q (q (w 0xb3c116868b0cd6 0x15e32a81a704ca 0x229420c80ed0cf5 0xcba02cc88d0dda) (w 0x2cac28981d5807a 0x1cd41f7816511de 0x1dbc4968a810892 0x8cc288831f0872)) (q (w 0x256412383450616 0x11e42cd86910602 0x33401082cf07f2 0x207a0edc0c9019e) (w 0x10dc0ed81dd8872 0x5942248b1883b7 0xc7c39a892d0ede 0x25641a28a810466))) (q (q (w 0x29e461142338602 0x23443b780ed063e 0x8cc3a884531342 0x166c1fc85110872) (w 0x2b1c1a4423388f2 0x76c11988c0856b 0x16cc3ee41db8042 0x145a119c5cd0872)) (q (w 0x166c119832f8872 0x1be44ec856a8727 0x256402c82471502 0x1f743a885430602) (w 0x166c11983930a16 0xe4e1fc8479098e 0x131c2ec84a7065d 0x1f92197c59b0466))))) (q (q (q (q (w 0x164262c7dd0a16 0xcbc1c9899d0d6a 0x17642cd83f90466 0x23040ed802108f2) (w 0x76e1a9831a8043 0x20b418d821711f1 0xc044ac8439068a 0x185a119c59b0d22)) (q (w 0xcbe53a831b0a9e 0x145c1c9c35315d5 0x296229bc59b0b9a 0x195617f8a750636) (w 0x144233dc0cd0465 0x1b0422082b91282 0x1884466852b08d2 0x1a462ed859b11f2))) (q (q (w 0x208434882ff065d 0x166c2e6882309fe 0xcbe2ed8439086e 0x11a41d784411635) (w 0x176c2cd8621119a 0x1b9c19784c70caa 0x176c35f86bb0c8e 0x231c3d3882d133a)) (q (w 0xfe420284370872 0x42411981390b7e 0x8601085d90cf6 0x176c30b83e31391) (w 0x16fc14c89048213 0x261c23f80ac8467 0xcbe17d8904815b 0x8ce01080c70465)))) (q (q (q (w 0x150c310c6390edd 0x2acc41188b7098a 0xd2425384ff060a 0x20b417d8a7f068a) (w 0x173421c8905118e 0x13162cd85bf07f2 0x1f3420489490d69 0x1d143e5879f0f7a)) (q (w 0x17ec22485b30b62 0x18822fdc5870b36 0x1f742a188c70eda 0xfe42fd814f0872) (w 0x16c42c3859b0b7e 0xcbc26281050b66 0x842ec85bf0466 0x13fc519820c8043))) (q (q (w 0x10e42cd88f90a6e 0x16bc32a863f0b5e 0x862ec80210bb6 0x11e405680f11109) (w 0x2672106c54307f2 0x2c52119c0cd126e 0x5ec106432f974e 0x1b8c5ec86c90e4a)) (q (w 0x198c37786f50de6 0x82106c4a107f2 0xc4c05c40218c52 0x8f415644c58906) (w 0x1b8c29586c08a6f 0x1b2c36185fd0c8e 0xfe446884190892 0x8421c88248bb3)))))))) (q (q (q (q (q (q (q (w 0x17ee11e85548043 0x84274859b1401 0x18fe2d8814e8c43 0x13bc32981590a21) (w 0x16cc31480210c7e 0xbec3a246558c42 0x18842df8655120a 0x16fc46384a70c52)) (q (w 0x14440ac89048cab 0x10e41fe813d0b7e 0x101431f84f30ca6 0x18a431085b30042) (w 0x862df88c70caa 0x25b418584710171 0x2e643b854d0212 0x22340b486d317c9))) (q (q (w 0x244d188ef0cb6 0x11e416783f90c9e 0x33c0fb817e8013 0x3240d28008827b) (w 0x176433988af02b3 0xf3c224813d08f2 0x1d7c22e84650fee 0xfe40bc82650466)) (q (w 0x219c05c85c10042 0x1d7c22e84650fee 0xfe40bc82650466 0x234205cc5c10042) (w 0x9941fc867302b2 0x3dc078800882b3 0x1fdc1e7800982b2 0x112422e8465027a)))) (q (q (q (w 0x5e413282330ebe 0x77a09ec02107f2 0x20d4298856d1746 0x32431d86370cf2) (w 0x191c35b8289019e 0x1b2c36381a50ce2 0x1064339830d0622 0x99416783f91546)) (q (w 0x1e2c004415982f2 0xb3c067872d059e 0x102c1b0864e82ff 0x1a144468945130e) (w 0xb3c0bf82890cfa 0xfe40bc82650466 0x26604c820683ef 0x22404383a702be))) (q (q (w 0x48409287f70912 0x21e0a281490246 0x93c1b082290ce9 0x102c150830d0622) (w 0x1adc4a2864b0ad6 0x1a0c342888f114a 0x21c06382890cfa 0x7dc1e7854907d6)) (q (w 0x56407680f701e2 0x1dfc1678413027a 0x2144119875f115e 0x2c43db817904ca) (w 0x22601085c107f2 0x5fc092c11f0811 0x117423287f7079e 0x1edc16783f90892))))) (q (q (q (q (w 0x1d7c45784790162 0x47a114c0210b82 0x280c468803d01e2 0x93e066899d08a6) (w 0x23341e384410fed 0x4242a78a7511f2 0xd4c18d89c9157a 0x17dc0a4430d8b42)) (q (w 0xd4e26084bb0056 0x31c0bf83cf010d 0x2c43db80878826 0x17043af877f091a) (w 0x93e1fc824e87fb 0x8a2262c0f50989 0x131400480030002 0x1edc23c824f04ca))) (q (q (w 0xb3c01085c10162 0xf3c3fb40018892 0x84232845d0002 0x69433940018b82) (w 0x15242b3400381ee 0x191c35b81af0512 0x1b2c36186c70896 0xc442867311a2)) (q (w 0x17f2004c3f904ca 0x1dfc45b8217027a 0xd144ac84c508f2 0x994119875f0602) (w 0x841fc82b902f2 0x1e3c07a80b8827b 0xc6c19382170efe 0xd1409e88770b6a)))) (q (q (q (w 0x8cc3af830112b2 0x219c1fc82650572 0x2e60bc80210b82 0x112447481cd0789) (w 0x125c2fe86d50da6 0xfbc104821708ea 0x1cfc1858bf702ca 0xfe44ac8a81068a)) (q (w 0x6963f4877f09ca 0x6943bf89a10ebd 0x69627283f90fd2 0x1d7c38980cd166d) (w 0xbfc1808bf7035f 0x139443381a5039b 0x6943a78876834b 0x1edc16780b90fd6))) (q (q (w 0x2e601085c10162 0x1f4a0d2c1c51021 0x170405880b914fe 0x2e64a384a70042) (w 0x11e4000824f0ebd 0x2c43db82b9059e 0xc32000c0210b82 0x14944ac42178b6a)) (q (w 0x93c3af82298602 0x16843db82cf0002 0x217410b887708f2 0x170405888670172) (w 0x2e5c5fb430d8042 0x1d7c4ac8345079f 0x7343f4877f1342 0x12941fc830d0fd6)))))) (q (q (q (q (q (w 0x140410b887708f2 0x219c05c885d1052 0xa620e6c0210b82 0x22dc4f2430d81ba) (w 0xbec1a28349060a 0x12ec1b28816860b 0xc143af445d8b42 0x2e3456a4465861a)) (q (w 0x11943f5826b0b76 0x1d7c229845d0a76 0x7343e982fb061a 0xfe420288290a02) (w 0x219c05c885d094a 0x2e624685c10042 0x1d7c22983f90609 0x99426241cd861a))) (q (q (w 0xd141e78348860b 0x2fdc52a816c879f 0x12941e782ff14ea 0x170405c88c6879f) (w 0x1cfc4d882888173 0x144c39482510c8e 0xc04044830b0c96 0x7dc3af854907d6)) (q (w 0x5e407680f10466 0x188c209840502b2 0x994001862b10a2 0xae418283f9053e) (w 0x2e446980b10f6e 0x22601085c10bd2 0x1adc2a483eb0ad5 0x221446886c702fe)))) (q (q (q (w 0xae41328003060a 0xff4092415987f2 0xc140ac80ed01e2 0xfe415c82650006) (w 0x170405887b7049e 0x2afc2584125859e 0xc14167872d02fe 0xfe415c82650006)) (q (w 0x102c295899082b3 0x23a435b81590012 0xfe444286c30d8e 0x26167824f0572) (w 0x19ac0bb801d03bd 0x47c116840b049a 0x2407680f107fa 0xd0412381250896))) (q (q (w 0xc141fc82650006 0x2c43db824f0572 0x217428084a5059e 0x262e088671052) (w 0x52430380c70071 0x3c42ff821b0b9e 0x22dc551853b13ba 0x1d7c18080090616)) (q (w 0x93c2d084a50a02 0xc044885d0002 0xae418282650efe 0x1edc43382cf07f2) (w 0x214414f86230162 0x17a405c88d30c56 0x62e080211052 0x2044004c06d154d))))) (q (q (q (q (w 0xab415881c504e6 0x152c395401d8b76 0x252c304835f07d6 0x1c9c2038491061e) (w 0x223436488e90da6 0x152431840398d86 0xc3c30486070a96 0x114c0b38b188113)) (q (w 0x7fc3af8ac5019a 0x40c1a08713003a 0x65c01a4125863e 0xd7439f825d00fe) (w 0x9e4595840702ca 0x23a41fc89a10ebe 0x1cfa01ac8850d86 0x52403f815996be))) (q (q (w 0x223436980350892 0x1ffc442806d01b6 0x1d7c1a0801d01da 0xfe4092877f1342) (w 0xe7c1d081b0806b 0x6c6067872d0c9e 0x2294373894b0111 0x6c20efc6b50d76)) (q (w 0x10243ca89870192 0x88a0d8c3f90072 0x2d8404180db0336 0x144c29582510e7e) (w 0x3b42a483eb07a2 0x1e544c3841906fe 0x1be4044872312ce 0x113c22583c50dc2)))) (q (q (q (w 0x2fdc10481df0362 0x1d7c01a830b067a 0x1014092877f1342 0x214443383f90826) (w 0x5e425382791052 0xd62e080b10f6e 0xcec17f8301035d 0xd4a041c62b10a2)) (q (w 0x2262d0836701b6 0x23a445286d506ed 0x66e1fc84070d6a 0x51c2ee80d3026d) (w 0x66c22485ff0292 0x277425d821b06ba 0x2fdc18b82090a76 0x2243ff801d0616))) (q (q (w 0x129428089a10ebe 0x49442e877f0b42 0x43f58083006a 0xa7c43382cf07f2) (w 0x2e4469862b10a2 0x170401088290bd2 0x15ac05981d48003 0x10241b089870832)) (q (w 0x23a4206888d0d6e 0x124436a86d30db2 0xefc3af403587f2 0xd2041c44908a6) (w 0x91c562803587de 0x18408d40b38b82 0x21f44088601024b 0x2aaa0a3c0dd123a))))))) (q (q (q (q (q (q (w 0xa3c24880731526 0x59c06386d30e7e 0x221459588d1111a 0x94401a41af87f2) (w 0x102438e87d0806b 0x2d8431e80c70d72 0x6bc07680f701e2 0x66c3af835f06c2)) (q (w 0x2aec3f58209028e 0xfe42098405063e 0xc2c42884a70106 0x2a4c19241af8682) (w 0xcdc5b28ab10ebe 0x10220d8c77f0fd6 0x133c063817303be 0x6bc3bf81b10456))) (q (q (w 0x286c1fc83410616 0x2144253808305f6 0x1cfc03985c10162 0x286c04180b3006a) (w 0x214405887b7094e 0xd617d85c11052 0xe1403081c317e1 0x9b440882070c02)) (q (w 0x2b0448e81470112 0x20e28084a505f6 0x1504130823107ed 0x1adc25e856b0322) (w 0x1c4436c83750a56 0xfbc0b38491134e 0x2ce12384a50146 0x12241eb83a511f5)))) (q (q (q (w 0x1804408809102be 0x4bc0178293016e 0x9742ef826d05b2 0x2cc39f8ac500e6) (w 0x188c20980830ebe 0x140417d862b10a2 0x59459540b3867a 0x9b43f58ac501ea)) (q (w 0x29c205bcac10a0a 0x2d945b187eb01da 0x2cc3bf80b70ebe 0x2ce3158851067a) (w 0x26f41318c151131 0x15043af86cb1582 0x3d431c8b65110a 0x2fdc45b87eb0efe))) (q (q (w 0xd020a3c3f90616 0xfe40a382fb0166 0x2e642e0862b10a2 0x138a059c4a50a02) (w 0x204410383850386 0x2474044858d04da 0x2cc229875f1582 0x217425285011732)) (q (w 0x246c3e982fb006a 0x2c416788290002 0x188c2f488d310ce 0x2e43158851053e) (w 0x1242000c5c10042 0x22340bf86d307d6 0xc182888511a2 0xd61fc847904ca))))) (q (q (q (q (w 0x101c067884f02fd 0xc18288e9045a 0xd407883f904ca 0xd61678479049e) (w 0xed42af847f06fd 0x261c059c49107da 0xd436186d50e42 0x11e41328003059e)) (q (w 0x21a01ac4f907f2 0x994001848d0c06 0xc143bf83f908f2 0x74c5bb40878ebe) (w 0xfe444286730d96 0x288c26040b984ca 0x307c26c417f8976 0x8409e81af8f6e))) (q (q (w 0x2abc3f5413d88f2 0x13e409e87b70363 0x1124114413d8042 0x1af412780350ebe) (w 0x1fac2d08279059e 0x11e409e885d079e 0x84433800109d2 0x21741e787eb035e)) (q (w 0x219c00084e9027a 0x54a09ec4790042 0x10140c080ed06d2 0x2ca0a9c48d0826) (w 0x2ce44688a50daa 0x234435a88e9007a 0xfe4066899d1406 0x1ec107418188f2)))) (q (q (q (w 0xa0413f85590ac2 0xc1431c80390286 0x1dfc06980bd0626 0x1fac1fc81530226) (w 0x3b444286c911a2 0x129c34f848d051a 0x104c27c87b704f2 0x1d7c1808479080a)) (q (w 0xe641488670302 0x54c08980d317bd 0x114c3af8301051a 0x104c20280390892) (w 0x1edc34f8479091a 0x9e4253882909f2 0x6ec160403990ce 0x1dc01c81538b76))) (q (q (w 0x219c27484f90f6e 0xc2c04340399052 0x112423c80b91546 0x16840bf4035806a) (w 0x2e61ca811a810f 0x2e4063811f0815 0xd4078808706ba 0x1dfc18080890c02)) (q (w 0x93c18280030ebe 0x9e427487b70d7a 0x12941fc84791052 0x409e803910ba) (w 0x1fac1328867059e 0x1c24840358042 0x196436987270abe 0x22343648639137a)))))) (q (q (q (q (q (w 0x1804442877f0d96 0x4e4194808901da 0x11e424684e907f2 0x602003c077039e) (w 0x1c01a411f88a6 0x129441487eb04ca 0xc04433803910ba 0x409e811f0ebe)) (q (w 0x1ad2003c021059e 0x102c227844b078a 0x2e410480c70336 0x21c1858bf706ba) (w 0x1c3ff8bff003a 0x47c3af83010112 0x4f401c885d094a 0x13a416783f908f2))) (q (q (w 0x20a413c88670002 0x1e46386030042 0x85c5658bc70f6d 0x17a400388d310ee) (w 0x1e01088670002 0x1faa00ecb650fd5 0x114c1fc8465079e 0x7201ac30d0ebe)) (q (w 0x307c076877f17fa 0xd456587b715ea 0x13a41fc847908a6 0x231c186875f05f6) (w 0x14f403b8950803b 0x23e456583c70f6e 0x7443b88d7042e 0x7641482fb09d2)))) (q (q (q (w 0x214404180b70efd 0x2d8439f40358c56 0x2cac4688167018e 0x21441fc8413080a) (w 0x20e03088108073 0xa4c08d819304de 0x23a405940b7851e 0x31c35c84090d6a)) (q (w 0xfe401c80f7016e 0x130201cc8511052 0xe2059c3670326 0xfe45b2877f0c02) (w 0x219c25280b310a2 0xe627488291596 0xe43f587ff14e1 0x51c1a080350ebe))) (q (q (w 0x18ac42882fb07f2 0x219c25280b31732 0xd627488291596 0x20441c2804f09c5) (w 0x37448e858d016e 0xd4229875f152e 0x2cc315885105f6 0x20a45658867094a)) (q (w 0x18c408403589d2 0x22d201cc0e101aa 0xf0401c8bc501da 0x188c14f80350f6e) (w 0x20a400e862b11a6 0xb3c2f48413080a 0x246c433800109d2 0x1e01080070fa6))))) (q (q (q (q (w 0x24a00ec2bb0609 0x13f45964035857e 0x4f601a85c48073 0x13f43a34147800e) (w 0x255433287f082ff 0x24b41f781650892 0x97c12985a10e66 0xd2454c876b0616)) (q (w 0x104c2028bcf068a 0x2b0a0c0cc1f091a 0xaec0c0419b84e2 0x307c47b41af8b8a) (w 0x74c00e893a83a7 0x840d781d3979e 0x6be0008007028e 0x1f720eac90303e5))) (q (q (w 0x307c3b7801d079e 0x270c0ea80771536 0x51c0d782ff05de 0x51e003800109d2) (w 0xaa20d7c4fd0f61 0x6bc60f8779003a 0x51e0038001028e 0x21a0efc4fd0f75)) (q (w 0x4c00a800f06aa 0x76c4e481090882 0x16d446688f9078e 0xe42d084a503be) (w 0x153c55e41f789d2 0xe40ef81db14ea 0x13dc42441f783ee 0x83e5e38a888413)))) (q (q (q (w 0x1fbc18582bb14b5 0x26843b18c27068a 0xfe4209878106da 0x27242208bea842f) (w 0x16842da81db119a 0x307c209848d042e 0x85c5e388f4842f 0x153c26f420f841e)) (q (w 0x129441685b5042f 0x7bc0f9819d00ee 0x29d448189c31112 0x7dc10782ff05de) (w 0x1ec2107c27909d2 0x83c43584fd178e 0x51e0038001028e 0x1e82107c4fd0f3d))) (q (q (w 0x149c1e78767115e 0x13a45cc84fd0126 0x41078039094a 0x83a111c147000e) (w 0x1c000822305f6 0x2d943de4223828e 0x11240f1422988a6 0x1e6c49681650f7a)) (q (w 0x168412f82530e62 0x1d245fb822883c7 0xfe40f189590686 0x1f220f1cc1f0ed2) (w 0xb0c24181e3086a 0x283c60f84a50ed2 0x78e30184e90f86 0xb0c48189c303dd))))))))) (q (q (q (q (q (q (q (q (w 0x8a625289950316 0x2d9458c80c70405 0x1ddc3ab845302c6 0x17a41fc847909ee) (w 0x307c18682090407 0x13a40f1822908be 0x41118147000e 0x1f0c03b81d483c7)) (q (w 0xbfc17782fb1386 0x4274822303c6 0x80c42541e3828e 0x1ec422f8c1f0782) (w 0x208c3e6830d09fa 0x51c003800103c6 0xe43e081de83c7 0x1f5a0efc1af03ee))) (q (q (w 0x2f2454441f7978e 0x7de27481f70452 0x1f341e084f710ad 0x78c0ef81f71046) (w 0x51e0038001028e 0x77e5fb80fd0e25 0x13f40f1c0930b89 0x2e4a0fbc0070002)) (q (w 0x2a62101c367031a 0x2a6c03b892b02a6 0x40416a415389d2 0x3b43fe8b2a8447) (w 0xe7402a81650972 0x155c1f385870e66 0x97c129876b07b2 0x253c11183f709c6)))) (q (q (q (w 0x104c06c8385037a 0x12942d086230c56 0x23a44c9405580ee 0x51436184490bee) (w 0x2f1407680bd110a 0xfe4209840501a6 0x15438240d98b42 0x2c8202ac5a10406)) (q (w 0x36402a823f06ae 0x129431583f908f2 0x1c2a02ac5a10406 0x8b63f1823f03be) (w 0x1d2c11f81df002d 0x24ac116811f00aa 0xb0c2d0862b0406 0x54c21d84e9094a))) (q (q (w 0x18ac0108413080a 0x1da42a08638802f 0xe140de822307ee 0x104c02a80d90e1a) (w 0x129403b862307f2 0x80c31587c908f2 0x199458c40d98b42 0x97c39881671656)) (q (w 0xfe42098405179a 0x2ffa0a9c7c908a6 0x2d945b187bd01da 0x1d2422981530ed2) (w 0x1f2403b847901b2 0xfe400b87c3141e 0x188c31584e90042 0x1fbc4ab8bfe802f))))) (q (q (q (q (w 0x168410185c50576 0x5c41687d71512 0x13dc35940178c46 0xbc149806301aa) (w 0x752031ca9b09d2 0x18c13680d99386 0x8a454d807712a2 0xb3c20280170b4a)) (q (w 0x7dc0a38623000e 0x2f1200bc00109d2 0x245a031c0d301fa 0x1cf444683ef02ca) (w 0x40c12f88850ef2 0x6345c781f501da 0x1f9c11f80630e0e 0x1f3408f87591256))) (q (q (w 0x1dc42b8479182e 0x208c27b884b10d6 0x13a41678413080a 0x1f0c08f875080c7) (w 0x7cc03b881f105a 0xbbc18082fb1386 0x18c00b82ff067e 0x13a4167802103ee)) (q (w 0x188c31580070002 0x740c04001828e 0x8a443887cf03a6 0x1dec27b8859178e) (w 0x218c27e87b3183e 0x8443685c109d2 0x1543ad40078002 0x15ec3e7899d04ca)))) (q (q (q (w 0x2164390822911d2 0x13dc23c8aef0f66 0x188c426887109fa 0x14841fc80070c56) (w 0x170427488630a3e 0x4412802110da 0x5e03b80d8800f 0xbbc00b84fd0f65)) (q (w 0x218c412800705fe 0x443685c109d2 0x1bcc00d40018042 0x1e0bc868f0cde) (w 0xae40038a5f133d 0xc2c2e7896e800f 0x231c1a2876d08f2 0x168413283050efe))) (q (q (w 0x6c1c988768037 0x69c00382b910ba 0x1e43680b10f6e 0x1be412382910e7d) (w 0xfe402c83491502 0x10d4428401b8a86 0x1434414801b003b 0x1c3f587e90efe)) (q (w 0x2ccc11b85548037 0xc842db83430212 0x1c3f5801b10ee 0x7344634007898e) (w 0xd1200dc0070fa6 0x133c53f819117ee 0x15400d87ea80ab 0x21b405880070fa6)))))) (q (q (q (q (q (w 0x120c1f288c6800f 0x307c3bf80f50fa6 0x6c5a988768037 0x13ac42e83c10362) (w 0x400384f30f6e 0x27ea003c0211052 0x21c2c988110b2a 0x1d7c1cd806d00c2)) (q (w 0x31c066811b0172 0x217407680f100ae 0x83400186730efe 0x69c13282b9060a) (w 0x1edc41482cf07f2 0x6e13c886d0162 0x7941ba8b510ad5 0xd044b08987048e))) (q (q (w 0x40c18f82ad0432 0x16437c8543098e 0x11fc18781a280ab 0x1b24379872714de) (w 0x12844428b430d8e 0x175c0a6867680c7 0x12a41d187210926 0x86431e80ad13ea)) (q (w 0x18c07680f301de 0xd7429880550efe 0xc240bd8119095e 0x145442e84a102f2) (w 0x2c43db8543098e 0x1b8436986b510da 0x102a02ac3f900b2 0xdf4124840901f2)))) (q (q (q (w 0x8644fa89870832 0x1ad4436877f0206 0x18e1fc87eb00b2 0x67c1858589180d) (w 0x1ffc5c28b3d0112 0x1b2410c86f30e4e 0x31c4ef40898d8e 0x7941f4811b073a)) (q (w 0xab412389610ad6 0x163c04340ad8682 0x102c224835d0bfe 0x168406380db0812) (w 0x2b45b08bf70a76 0x261c20c837501da 0x131c20984050112 0x2c42a1862b10a2))) (q (q (w 0x16437c86b510da 0x1cb41de408787f2 0x112412388d1080e 0x15bc0a483410902) (w 0x36c03f81a90616 0x2e1459e847f0c0a 0x86437987270ffe 0x150c44286c70d92)) (q (w 0x1be443680b10f6e 0x16435a899d0ebe 0x67c0ec408987f2 0x2b61a082ad048e) (w 0x2b419e8b4d17ed 0x934227820502ee 0x31c1cb84090816 0x3b407980ef16c2))))) (q (q (q (q (w 0x1cfc03980870112 0x154253806316be 0x1ad4369899d0ebe 0x6c3f580590cd2) (w 0xfe4209840504f2 0x18ac4288829059e 0x6e43680b10f6e 0x2a1c37688a51709)) (q (w 0x31c06e875f08a6 0xb9c20c80ed016e 0xfe40d3820d10ba 0x15643680b10f6e) (w 0x31c3af86b513c5 0x1fac115850500b2 0x6c48d87d300aa 0x214441482cf07f2))) (q (q (w 0x112417a401b8c56 0x15a4248875f0a56 0x23a435b86d3133a 0x15636186c7111a) (w 0x3b4194849f0ebd 0x1cfc1f780550832 0x91c12f825304b2 0xfe431c877f179a)) (q (w 0x1684315885110da 0x1dfc12f815880ab 0x1d7c185827b0682 0x1b4c393899d167a) (w 0x1b0c44686c911d2 0xfe44288413080a 0x59c4908bcc80b3 0x114c4d08b190efe)))) (q (q (q (w 0x3b4266828d0ebe 0x1fac11f80590832 0x1dc1e087d300aa 0x13cc27587b710ba) (w 0x21442a1801b09d2 0x1c31588d3053e 0xfe420984051052 0x32c00080210bd2)) (q (w 0x223c13440078002 0x6b414380570cfa 0xfe40d382b904ca 0x1560818a788037) (w 0x1dfc24189a1118d 0xfe400d87eb00aa 0x21b405887b7019a 0x1a1434c88c68037))) (q (q (w 0xfe415c8265050e 0x1d3c3f54057819a 0x1edc00d887700ae 0x21b416d80010162) (w 0x1f4c180875f14ea 0x6e010800705f6 0x240c03b823903a9 0x13a441484f30f6e)) (q (w 0x29d417780010036 0x132200dc021000e 0x1b5439f849100e6 0x1dfc58c88e902ce) (w 0x21444d08453133a 0x6c315829f067e 0x1d7c3e98a75019a 0xc0401083f91052))))))) (q (q (q (q (q (q (w 0x4065800705f6 0x1e11b816c8003 0x1b3200dcc2909c5 0x8600a800f0026) (w 0x1bfa02bc4f110ad 0x270c10b40598316 0x1e62031c5b5040e 0x1b404140878b76)) (q (w 0x4242aa89ec8107 0x2b62a7816c8113 0xd2a05bc54515f1 0x36619981030ca2) (w 0x4da077c0db13b5 0x111c20140f3888a 0x9ac5c640c38186 0x2ce2d480b281f3))) (q (q (w 0x24d208cc34d0415 0xb3c068411f8b6e 0x51e1a7864e81a3 0xec2074c06f01d1) (w 0x142400b414d8c4a 0x54e22c855c802f 0xea0acc34d0d45 0xd3c1bf403b8572)) (q (w 0x5ee3138a1282ef 0xba20c0c50907a5 0x140c114419f8a36 0x1662d480588347) (w 0x2de205bc51d016d 0x165c20884b9043a 0x118c14985910bfe 0xc1c073828f0b4a)))) (q (q (q (w 0x6a615c899e81cf 0x164415b41b18616 0x150c0a341cd8b0e 0x4bc16c41478a92) (w 0x121c19a8552825f 0x3e44eb8a7a83a7 0x3343a541d984d6 0x1d4406687c283bf)) (q (w 0x7de3ed87a683cb 0x13ec3d784ed0f61 0x1eb427a884a8407 0x82e27e87ac840b) (w 0x212a106c4fd0f4d 0x13dc02b421791fe 0x86627b875680af 0x2b0c2ca827100c5))) (q (q (w 0x1e6a111c1bb0656 0x13c43e642298482 0x8ce0808372845b 0x125a11cc4f11045) (w 0xc84084423f8dfa 0x93e0e08206849b 0x179a04bc09702bd 0x200a131c1bb120e)) (q (w 0x5be283816f00a2 0x9a60dd85bb1779 0x9ee252818d13e5 0xa1e1ad83571005) (w 0x12114c22912e1 0x89a002c17902ea 0x20820bac50704c6 0x994002426389f2))))) (q (q (q (q (w 0x227a002c29b0fb2 0xea424542898616 0xfec55c428d874a 0xc440d089888523) (w 0xaa607e8bf4853f 0xb0621785c510a1 0x207a16ac42f0f91 0x9ec10442e797fe)) (q (w 0x41c38585c109d2 0x214401a82a905ce 0x9ee16a82c1085e 0xd1a173c0910151) (w 0x3dc56c42e984ae 0x214415d87e285df 0x9ec16082d5085e 0xb065fb871284f7))) (q (q (w 0x1f7a16ac43304f5 0x1a4c0ad42f59256 0x9362db824c8603 0xc162c58597055d) (w 0x2002183c2b90125 0x171a184c45b08c2 0x17a418483bb006a 0x1f2417d8b26861b)) (q (w 0x163410585a31032 0xc3412687e30212 0x42642a81db0416 0x424126cbc710a9) (w 0x70c1c484e68213 0x91c476430d8aa2 0xc462798822861f 0x254a192c7bf0fc5)))) (q (q (q (w 0xc4c07a889b113a 0xaf419287c88653 0xe42e04325806a 0xcde21887dc866b) (w 0x1af219ec2fb140d 0x216a1a5c2fb0e9e 0xd415e834b122a 0x16fc00085e91786)) (q (w 0xcd619a839303c6 0xcd409e8b870fad 0x26040e08170827b 0x1b4c11f888d114a) (w 0x1cc44d683ef04a2 0x83c5fb8a7505d2 0x16fc2e280350d7a 0xbec17f846f08f2))) (q (q (w 0x29d4174873082e3 0x1af419e8bf702ce 0xbec0b885c5006a 0x4f423785bf05fe) (w 0x8fe5e1846e82e3 0x232a174c52b0975 0x94458943358002 0x17e415a852b07de)) (q (w 0x28c42c8826d0892 0xcd407187bf164e 0xaf427e84790b46 0xcd60e28ac2856b) (w 0x8fc01a82b50125 0x88209ec171027a 0x1a2454087e908c6 0x244414c42b58b46)))))) (q (q (q (q (q (w 0x24c15e82b50d7a 0x409e85c5006a 0x170a09ec1710b7e 0x1eb4192813d0416) (w 0x16c08d413d827a 0x106401e817680b7 0xd44654171882e 0x23f201ac001047e)) (q (w 0xaf400080350f7e 0x1f0a01ac23f0126 0x3c45ce4177805a 0xa662188238847f) (w 0x5da15ac4311535 0xd424684311256 0xa642e04177866e 0xad615a85c08533))) (q (q (w 0x66e0ea83170335 0xe34493832b0451 0x12941ef82c30862 0xa6415a89711642) (w 0xd42e084e902ee 0x21cc08440358826 0x1342084c42f006a 0x5de37688a30542)) (q (w 0xa642df827904f5 0x28dc3d642a1806a 0xa843e480e310a6 0x4f431180350bd2) (w 0x93601a824d0543 0x9ea15ac31713d5 0x16fc016824d0c06 0x82415080350532)))) (q (q (q (w 0x2b7a126c42f006a 0xb5213dc1bb0b76 0xd409e82990c46 0x165c5b785fe827b) (w 0x168c593828f0b22 0xc3438542a185f6 0x9b40c88193040e 0x2c9c458828f04de)) (q (w 0x168c1508309094a 0x4f417d824d0532 0x4f609e80e3006a 0x68c16a86030211) (w 0xd601a824d0532 0x4f2084c05f0e15 0x20a401ac42f006a 0x120c194413d8866))) (q (q (w 0x93629688968347 0xa1214cc1a11691 0x9944de8647000a 0xa862bf8be6800b) (w 0x137c26e8053038d 0x161c2c68a3880a7 0x41f08874838f 0x1f1400087c68587)) (q (w 0xc262be8aec85ab 0xc3601a80010d9d 0x93e252824f09cd 0x10dc41b84fd0f51) (w 0x1bdc0008804864b 0x20dc19285c08653 0x23c4804325886e 0x240a19bc7cf0f8e))))) (q (q (q (q (w 0x1c8a19ec2b304e2 0x150c211872103a2 0x74629684a116b6 0xd2e0ff820104c1) (w 0x1004139810f0189 0x1f8400087de869b 0xd4e27f84c0869f 0x81c4d482c909a9)) (q (w 0x1a941a383450426 0x90404342138642 0xb260fe81c10e26 0x17c41b0c5d3033d) (w 0xd821b4c45505be 0xf8c2fd43618baa 0xab42c883cb13ee 0x2a0a1b9c32103f2))) (q (q (w 0x1ac143437784e2 0xaa40dd81f10f22 0x4260358108850f 0xdfe3e3803505a9) (w 0x7421c4c0c91749 0x10c436741d189de 0xe562b78aa88727 0x1baa1cbc44d0be1)) (q (w 0x1b321d0c26b0b4a 0x8e42e043b18856 0x137411e8556876b 0x24cc1a443bb89c6) (w 0x25cc35043bd868a 0x1a821e0c4e909ee 0xf1627b83c10b52 0xf2e285859d12e5)))) (q (q (q (w 0x10244e683950d75 0x8421c8a3e872b 0xf3e1d383ad0766 0xeb41d984310041) (w 0x24ac38243d1874e 0x204405884f10222 0x1aac1ad86a10796 0x1ac4010835706aa)) (q (w 0xca437b86cf079e 0xe9c1d983b107a2 0x16b41e04111875a 0x1aac1ad88110162) (w 0xca436786f706aa 0xeb41d383b30762 0xca619386868163 0x44425384390161))) (q (q (w 0xf3c35882790042 0xeb41d383b307a2 0xecc21c80208163 0xe4a088c3a7075a) (w 0x1c341e286ab011e 0xc341ad83550162 0x44440883b10dee 0xe9c1d683b30042)) (q (w 0x170408887f6861b 0x4461d383ad0766 0x16c458a83a10775 0x1fdc35087070796) (w 0x13a427e84f909e6 0x1c3418686b10222 0xecc1ad80210162 0xe9c1d6835706aa)))))))) (q (q (q (q (q (w 0x6ec28c402186b2 0xd02058c4e709ba 0xfc41ce4111864e 0x29f40278a3a861b) (w 0x38c04d435984d6 0x17602e82e68137 0xa2c2b985791395 0x22445ea428b8d02)) (q (w 0x114443c42e78cfe 0x69c4f8435b8002 0x2bc1ed80a68727 0xe9e12b8a168743) (w 0xece3da8271040d 0x4ba1e0c4a50cd9 0x9c4601412f8bca 0x4da1e2c1bb03aa))) (q (q (w 0xb7414c43cb8886 0xb9429a85f28533 0x20ec218882c85cb 0x9f613e82a4879f) (w 0xd4a152c62f0689 0x2bfa1a9c59d094a 0x283430b43d188f2 0x10cc21682d487a7)) (q (w 0x288404342d58faa 0x19a1ebc4210592 0x11443e2406784be 0xfe458c43d98922) (w 0x25f424843e188a2 0xb6c1e843e588a2 0xfee2ce8ac887cf 0xe9e51383a71501)))) (q (q (q (w 0x221400f803d01a1 0x22342048407082e 0x124436a86d311d2 0x24ba068c3f908f2) (w 0xfbc4af43fd88fa 0x102e00f81588803 0x10362cb82ab0849 0xb543e9842b06fd)) (q (w 0x10c43e142d58bd2 0x2c008813901d6 0x105e027805f0236 0x2414215822d066d) (w 0x13c02f811b0f86 0x1f1a19bc417037a 0x232404784178856 0x24143e787c3045a))) (q (q (w 0x1f1c1f780d08847 0x237422887310fae 0x1f5412f84a502d6 0xb544a7869f0a02) (w 0x140c46e40d18846 0x3443e14423894a 0x1c243e440d19196 0x18e43b440d181a2)) (q (w 0x306c2a087bd0f92 0x200c3eb83f9086a 0x5ac3e280eb07ee 0x1f0c3e38431070a) (w 0x128c11684a50846 0x2c008890509d2 0x34409c833700be 0x43c15940d18986))))) (q (q (q (w 0x2f42087c5bd04e6 0xcf40f9413980de 0x12945908a4b00a2 0xca4317416b8b76) (w 0x9042ab4329983a 0x1f0c06e8750866f 0xfde1f8805c867b 0xc665418319071d)) (q (w 0xe3e1c683dd160d 0xf762dd83850eb9 0x64425e821f1375 0x5b412082b68847) (w 0x24c2220c5bb0382 0x2fc53842c7858e 0x2ee2d480bb058e 0xb4c49880b514e1))) (q (q (w 0x16ec05d8599059a 0x2ee2d4826b094a 0x12940e08423040d 0xaca05fc0bb0b52) (w 0x16ec05f826b016a 0x12f410f8296858f 0x81a10fc5a90322 0x137c163821f0d52)) (w 0x12942dd80bb017e 0xbb84d6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,232759024547746369773009969159),(2,4828255629662025930406142242875540827956985860),(3,8560329707621518287023),(4,110511455912069),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,1040442027324833961),(13,76775866388575340004229286),(14,136352931709024),(16,9798992004),(17,936845489248256133),(18,103366240837765),(22,123159597981865),(23,1098981675319574661),(25,604186074354943536044875022504),(26,139102516093015),(28,125355600846953),(29,4612149944718035689513),(31,9482387620504831451221),(38,999908531435200647),(41,609138438975003871658447847592),(42,140749770711199),(43,126459139006569),(44,70126147101307335890870441),(45,82473305383047),(46,7674750845609181282439),(49,77077581330138582339649705),(51,1044928033289543813),(52,4686035998007800537108),(65,1117003218305491064),(67,8781695141205171814550),(68,77380661434359820144066734),(71,6235476935654773530676),(73,11274756136),(75,8191286718314182787217),(76,837764099362381959),(77,117110606307506),(78,927845989125062799),(79,113260906021007),(86,9408884439714383716527),(88,5030646720144552362011631673721015),(89,8560320698774204096645),(91,33551491928950896100589612),(92,110514140266644),(93,8560329707621518319763),(96,9187550532977523703905),(97,117661972979867),(101,991335),(104,98967389003828),(107,6936791010669057196179),(108,9408965503957450809503),(114,846776247090651269),(115,139102516584605),(116,9298190447976543060101),(119,990895282651799685),(121,1004404982089474194),(124,125906363785349),(127,1148518521837527190),(130,17047691390),(132,1008899235062554720),(134,604184865318429938479321612437),(135,118209782268051),(136,140200350449823),(140,3689691126247949647876),(143,9408965508355497320620),(146,110510986133639),(147,75564874335441879278264467),(150,15385147564608570490916),(151,8080529691580627828895),(154,77077249086046436683112594),(156,8560320685028161142917),(158,139102516740183),(163,4685972933314735030276),(166,1148554809747890345),(167,16711991398),(169,4612068857384486019092),(172,32040223973969267557703684),(181,70126220964835477270347911),(182,8781695141208258961583),(183,616563963369094323335022846103),(184,6936846558568276579038940627583052),(186,9187577554022310420630),(187,1022571721747150195295640870967),(189,1148541612655550612),(191,756690507426242588),(192,8523413686082799534249),(204,73752887527039391577047172),(205,8560329682331811233928),(207,37782953658532082238308398),(209,572004985190408223),(210,74961924036119613473325176),(212,11437445230550093045801),(213,13208337187768711438383),(214,31133049957871486172020743),(215,1035920281392980070),(216,11437841569857290018857),(218,792729753027379335),(227,9113547359708362563741),(230,1130507972356915350),(232,4686036001307275018281),(233,9408965512752537133215),(234,1044937379474096264),(236,631424382439402580109776027768),(237,140204712960191),(238,16711942240),(239,6715317451105015078933),(241,11275280424),(242,900818891990278165),(244,9002857884217687482516),(245,8264857500384752599136),(251,1026930677478531177),(252,140200014921878),(253,38085074311364760144543774),(257,1035953269896061033),(258,8486511172590022500448),(259,12483674284),(260,1026943868463816800),(261,1008898683628757088),(262,109962438058089),(263,810740300024455220),(265,1153061707977646263),(267,8486529217774857560160),(268,1026906485068472348),(271,70126147164347284642439316),(272,711654512695975969),(273,9408884439711296618665),(275,1153058410180968631),(276,9371986446865275478185),(277,139100503318676),(278,1035926878462746676),(281,810735354235617332),(284,126457259958377),(287,14647106643980540108804),(289,631424986976103888759909769366),(292,25691666153878105062809606),(294,38388006913699798672121888),(295,609138438938101360918879723692),(298,224307217989731),(305,125357748199465),(307,1153058410180960425),(308,574474002033391393988452622470),(315,9076897086833086128283),(317,1040435979809628329),(318,51510140682737276699028744038772883478),(323,1044962119425269924),(324,93698798068213875686678559),(325,37782326446705681499455508),(326,1008928926440464542),(327,103366241058964),(328,1540282755446136851),(332,170158797070203461017491916287379673071620),(334,1022576860345925811727336153143),(335,93696436745360302525505577),(336,9039760383413524357277),(337,93693817303195487094300710),(338,9372081032905025372348),(340,127005875314835),(342,104465886920854),(346,1126003273486491802),(352,127005875339414),(353,74960116142588407275249749),(354,15237573608719084118071),(356,1044962119425319062),(357,981888634763567250),(359,67),(360,1153024870847832212),(362,139101711269940),(363,12685058222),(367,1711436584052023325),(370,1711436584051908637),(371,126035128795207673676472356),(372,9003056068993060733037),(374,1107986125593821331),(375,93694961005834405560000519),(376,103915996954781),(378,954863184681533493),(384,631424380963487400631592992888),(385,5152256973057601479186210794143804),(386,116011228913830),(387,92362802389045),(388,134702926586022),(390,70125261608051102956265608),(391,89467041415934979422363686),(392,126457259827241),(394,208915598762076),(396,6530863560755663478926),(397,17114325164),(402,123709286580308),(404,76171477229691879910793361),(405,140200551833772),(406,9408839379524156366998),(407,40878608940755437874414784485063458950),(410,1040435979809603719),(411,139654017433791),(412,77077544414117043620905126),(414,109961162424348),(421,102816216842384),(422,968374535534575763),(423,1139528367697477686),(424,140200014823574),(425,1121523316177797284),(426,108311694327940),(427,109411205955716),(428,140200014946439),(429,9371513496330056687701),(432,4612240021110173220910),(433,1459221259950268420),(436,7707625167344263710334683779022877),(438,1144031963700273247),(439,954875284611965060),(440,1153058410315161769),(441,1148554809613672598),(443,100617327878289),(447,1139528365549494324),(448,9408884439714182586569),(452,14647097636781151133702),(454,963883583378350214),(455,631424986976031819071848169606),(457,93695551301644764466978838),(458,2535568626940742411793932958859284),(459,14020088513048997437500),(464,932341889620869256),(465,15053020595190753755202),(467,140749770563729),(469,1076477972109123721),(470,113809252466820),(472,118207298977924),(473,1107986125325435030),(474,15436677241),(475,1121499673590669445),(477,76775866388575340004491462),(478,140750106345637),(479,1026941673467609245),(480,8560329707622524969126),(481,138554371514540),(482,8560329686181041479816),(485,995397782834733202),(487,17046683732),(488,38388006895682650913603616),(489,77380661420849018577420432),(491,76775349875228878604525734),(492,871573867366738158696725610548),(494,8560329705973458854023),(496,37782510954693660795731988),(498,37783433305411993446514748),(499,57126431012789236640964640),(505,1049461872507076812),(506,123159329702032),(507,7564070381166923972743),(509,140754200355045),(510,314474552489432272435614580767),(512,12986944728738600034321),(513,981902380739747986),(517,32040223973969267557703701),(518,74357129229051205103542439),(523,110512998891572),(526,120958427046042),(527,1121500773102272671),(532,1843286),(542,29319919527918515348176916),(543,126941712488478997090025498),(544,70126220964835477874401430),(555,119688268305299409180672066),(565,1135030266232471708),(566,1153058409308037220),(588,1585320401322614801),(598,13134550210374361784388),(601,13134644787616005259300),(603,1049447026616762533),(607,1062977070777794724),(609,12080447540),(621,131404995559591),(624,1139547611298848937),(648,16711598134),(657,9408965508356101619902),(659,140750106230943),(660,1144052860663316666),(663,15385147574503235821645),(667,1076464776828543126),(671,138554371571884),(683,139654017433774),(685,1540314091997552725),(698,130307430523045),(699,314474552747736232911740125215),(723,8120606761),(740,4612068855185597153309),(759,4612140914978859687977),(768,1116980128896811128),(773,3449189),(778,77380661420849021262217422),(780,1107989424464371881),(781,1153061708313116862),(782,7896021713497137275014),(793,8191210140077953040531),(794,140200551882933),(800,15385147558010427047996),(801,37782326446705681700921364),(802,12581242467603137863709),(803,3547445),(804,1121526065091354820),(806,3350797),(809,16711483432),(811,3547421),(815,3350817),(816,131401304367238),(819,5111771404985539376773186914418820),(822,8560329705973257527462),(823,3481897),(824,3547433),(825,232759024547746369773009944598),(826,1783483730447679532),(835,104466222489745),(838,3137847),(841,9408956492908697215096),(843,9298276029015122174128),(844,15827743311141397766173),(850,1153061707843035311),(852,1108016912255041711),(855,14610298737421724516418),(857,1026900988382969956),(859,3481969),(872,1134987379439861884),(875,37782916796576829731733536),(877,3514721),(881,3416421),(884,8265145769249046364316),(885,77078356151936474907336882),(886,3383655),(889,3481959),(899,1035908187637710950),(900,15100969012),(901,1008886589873487968),(902,810728206269186100),(904,32644834489262066062721056),(905,1040435979809554582),(911,113260906135695),(917,262470492037476332793191841836),(918,15089819494550180372486),(919,1121500773102297223),(929,1044935730676441223),(930,9445872512250003554485),(934,1040432131183288470),(942,74357498236005667501957255),(953,1116979029250982008),(958,1026918033095172228),(961,77077839584549018143350918),(963,262463237744553761983627837444),(964,4612176960270029594628),(966,1035937876733272169),(968,1044935730206638215),(969,954862087519248519),(971,9150233644883486449693),(977,1031424932129874068),(986,1107986125593870486),(992,140204712960181),(1004,1491011),(1012,140750106321055),(1017,73752887527039391577047177),(1018,77380661434358717948068013),(1019,1117012568181407864),(1020,75564874335441879278280851),(1021,108314177495172),(1023,1116993323036344440),(1025,8560329705973257527465),(1028,77682892794679635771465878),(1029,14130485214428430483478),(1032,1116972980930379896),(1033,139654017433777),(1036,66527433252917),(1043,59847953106111429574983815),(1054,786518),(1057,9126993941),(1074,631424986976067851716553597078),(1085,12618036870511105556559),(1087,1107989974220185750),(1088,1720444885033271358),(1089,14093884498192089145375),(1090,1540282755446382614),(1091,779213455781740692),(1094,3383639),(1096,3416445),(1100,1071984270166614182),(1104,1531274456680013844),(1106,3383679),(1107,3137917),(1108,4686035996358868451388),(1109,38388006873161902185701407),(1110,954846142989500446),(1112,135802303979668),(1115,12819202207),(1117,2039892),(1118,16643981396),(1119,983124),(1120,2039904),(1121,9076694401208206639236),(1123,983136),(1125,12080283700),(1127,74357424264358147099336872),(1128,3468402264857574031380),(1129,141295700902008),(1130,1148505326489878670),(1131,140204712886453),(1132,837764648178663557),(1133,3137889),(1135,15033172052),(1136,15101247574),(1140,3416405),(1143,29319919527919614859722784),(1144,3449173),(1145,119687567288493311217205314),(1153,12483698857),(1157,109961162686516),(1158,9445881510100389503144),(1161,1116974629257904180),(1167,1098995419684708499),(1169,140754602557599),(1170,1148522370866495638),(1173,8120623157),(1176,1098981675453816980),(1177,105015844151461),(1180,983126),(1185,855784546259771542),(1186,3514709),(1190,116010759012502),(1191,1040442026653720711),(1192,1044934630963486856),(1197,140750240522385),(1198,3121509),(1200,12617900199),(1201,1107986124788383891),(1202,1148518522240204950),(1204,4686035992510107934751),(1205,38387896242240905932324934),(1209,76171329691790631067287748),(1210,963883583378350217),(1211,140754602655889),(1212,139100905971886),(1213,1878069772278267964),(1215,37783433305410893599178784),(1217,9076870068535266394247),(1218,1121496924677243028),(1221,38387896215219308503482400),(1222,75566866777478066511241399),(1223,1724931989905834064),(1226,125906632220841),(1227,1108003718115508390),(1228,9297839136966555172918),(1229,1711437685778645084),(1230,12544222866021097578525),(1232,29319919496391666742583325),(1233,1540282755446382662),(1234,309514329740872988338164072470),(1235,38386973855493775927328800),(1236,140204578291884),(1237,140749300818077),(1242,125357748363373),(1245,1098981675453816996),(1246,3547447),(1247,1720444884832018526),(1248,1711436584052219964),(1249,1040433780048076967),(1250,12618009843415648755743),(1251,9003042535651304448173),(1254,37783433354950489835978772),(1255,15200680126069894455316),(1256,1040441476292984872),(1257,12544348966810663755796),(1258,9002835366219214913669),(1259,1098977826827509908),(1260,109960827248721),(1264,74961075454353280875823120),(1271,12618144956902162473030),(1273,8560320698775009263749),(1279,9445881518896482418832),(1282,936828446616682629),(1284,16913473660),(1285,1878069770868981820),(1287,1026919679208005684),(1288,1711436586065633372),(1291,12685000861),(1293,9003038032051945513128),(1294,1107994922022486151),(1295,114854631251345926030852133),(1296,139654017376430),(1299,140749770719389),(1300,16711581748),(1301,1153056756819443887),(1302,140749636362385),(1303,140750106124433),(1306,1040435979809603759),(1307,66527433252905),(1308,75564874335441879278280861),(1309,140200014921894),(1310,991273),(1312,118210252169382),(1313,1843320),(1314,15100870713),(1315,140749300924575),(1316,841874186793267153695102640210),(1318,77681158607051135160295560),(1321,124806717800596),(1323,77380661420849018577494191),(1326,8120999977),(1328,1040432131183132807),(1331,14020088513048594579485),(1332,1031423832416747653),(1333,9445881521099197178046),(1334,1107986125795221654),(1336,1040435979809628310),(1339,9408965512753543889007),(1342,140200014946454),(1345,12483698833),(1349,140748159950993),(1351,1116992766971650089),(1353,125355601207437),(1354,1121500773102297238),(1356,1026920778719633462),(1357,125357748330601),(1358,1135032458745421929),(1359,1026937271394050132),(1360,1121527164602982497),(1362,824257697989820468),(1366,104466222629009),(1370,68916889132202542184505492),(1371,126035128867289459990429732),(1373,103365905580191),(1375,15053020599039849799746),(1376,125906229543069),(1377,1040435979809603750),(1378,1116994974048518160),(1381,136354743525417),(1382,105011816611870),(1383,8191210140077483237511),(1384,999903582089371783),(1386,74962477438447873818656888),(1389,140754602598569),(1392,6494033123002691993736),(1393,103366375375007),(1394,1711437685778587708),(1395,126035128849273411945013284),(1396,1148557009576886460),(1400,1711436585126027349),(1401,108312969494662),(1403,9408947493957323702462),(1405,9261364528668149719208),(1406,1468229558783762438),(1408,38388006895682649101434911),(1410,13577366645385034596400),(1412,1130537659036631188),(1413,9297978721614351212598),(1415,1153031467916574736),(1416,9445687828371732676624),(1418,609136625549358428175966994566),(1419,1711471770639106140),(1420,29319919527918515347783700),(1422,38388006954232195318513696),(1423,1720444885033402462),(1426,12987070831177568526368),(1428,38388006954232195318456352),(1429,29319919527919614859411478),(1431,37782510954696409440813088),(1432,37782510954692559136620573),(1433,1148557009711120574),(1436,12987079838376689066064),(1437,13577290084191100600337),(1439,33249297399069380650074144),(1442,12617996332616766644255),(1443,851280947035054247),(1445,991333),(1447,126036604683378749644513372),(1450,1603340847884836900),(1451,8120623145),(1452,15385147560759206117436),(1453,1720444885033345118),(1456,74961665921338909268279441),(1457,29319845718422569682706454),(1458,29319845718422571293335581),(1459,1031427680908943508),(1460,1031423831812767891),(1466,1121499673456427156),(1470,1044931881915957383),(1471,127005875388591),(1473,13208422760010325221414),(1476,15385134050509878386741),(1480,1908857),(1482,140750106206353),(1484,9335097462319832539309),(1485,936859235224002702),(1487,1107986125593895081),(1493,8560104498502420471974),(1495,14093884498193632993367),(1496,140204444549301),(1497,12544348973408069525524),(1499,100616656552071),(1503,74357498236005667703169159),(1504,140754602500253),(1505,8120631337),(1506,74961665921338910543364244),(1513,59243416400319521383055493),(1517,140202833518761),(1518,77076068480927015890034836),(1520,1031427681043259561),(1526,10625761480152992432156),(1527,819734303528853558),(1531,12819292332),(1533,13577272069241694453807),(1542,8191210140077483270291),(1544,75564874335436931207626906),(1547,1031434827734524040),(1548,87421107634311),(1549,92919404068999),(1553,140754468454574),(1558,623991905946860888497117528197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64c059810d14d1 0x7141d640bf8b52 0x2fc46184e30776 0x2ec13584a50b76) (w 0x14fc1798206817f 0x4341b5821f052e 0x64c05984c1097a 0x13740b681c506ae)) (q (w 0x9ac25285bb09be 0x3042163c0bb0b52 0x153c19580c312f2 0x2e6405f86eb0bb6) (w 0xb1c2d4826b094a 0x2bcc1ee836e817f 0x14fc4b984bd0326 0x26a42cc84030752))) (q (q (w 0x16a413584a50b76 0xd5205fc0bf0176 0x1304018810d07ba 0x9ac2528191043e) (w 0x19b2061c0bb0b52 0x12942dd81c5143a 0xeb41dd42cd84d6 0x12942dd82cd06ae)) (q (w 0x3e406180bf0176 0xd5c059838c817f 0x1544220866d00a2 0x9ac25280bf0382) (w 0xd5205fc2c70176 0x64c163c4c113e6 0x137c26e81c506ae 0x2fc05d85a9094a)))) (q (q (q (w 0x64c01042cd8b76 0x1302163c5a9058e 0x16640c8821f081e 0xadc51086130656) (w 0x71433680510882 0x16a413584a5058e 0xb342dd80bf0176 0x1d7210fc427017f)) (q (w 0x14fa15bc5bb0716 0xdac14b84bd05e6 0x12941aa803115e6 0x64c1d842c78b52) (w 0x30c10382c70982 0x9ac2dd84e30382 0xadc10f80bb0b52 0x14fa163c4a5017e))) (q (q (w 0x3c1ff85990bea 0x12f4086836b052e 0x30c1ab81930982 0x2ec2d4826b0b76) (w 0xe0c25282b7043e 0x2ee05f82c7070e 0x9ac07c82ed1185 0x2ee2dd80bb09ae)) (q (w 0xb5c05fc6a9049d 0x16ec49889d705d6 0x30e05d85a904d6 0x43629483af0aad) (w 0x16a45fb82d7138d 0x93e0838a60843f 0x9ac19a86a9043d 0x12942dd81c509ce))))) (q (q (q (q (w 0x29b410f42978176 0x2fa10fc5bb14e2 0xbc17582d705ee 0xa5c10f80b50042) (w 0x16a413585bb0186 0xc841a0402f8176 0x17240668152816b 0x2fe10688288177)) (q (w 0x1f4c43a85c90ebd 0x17043e940c3906e 0x20dc000884482a7 0x87e1388932841b) (w 0x1dc3a682ad03e6 0xa5e0dd8509050e 0xb1e1d283a90911 0xb362c785e300c5))) (q (q (w 0x8202dc10100b5 0x16a40c9829304de 0x8bc58f42d3851e 0x48c0ae42ed9102) (w 0x6be27881ae85e7 0x247a19ac59b09c1 0xc744a143558b56 0xe0e0ff88d886af)) (q (w 0xa7a1d6c57f15f5 0xb8c05d429f8572 0x7662d481d88177 0x12058c5bb0161) (w 0x8d405040058572 0x217a1d8c0af0152 0x2eaa1ffc86909da 0x9ec18b8bf71206)))) (q (q (q (w 0x10d454d43178376 0x6ec0b58268881f 0x12943e182bb0fba 0x103c52284e90472) (w 0x7bc0db823882d7 0x265402c890305ae 0x2914274816b0316 0x10142098435081e)) (q (w 0x13f43dc416b8b82 0x103e278886884d3 0x179450b81290569 0x102418a840a8253) (w 0x8c426f42b5880e 0x8c62da858f1352 0x820b5c16b0b89 0x2fdc157400f801e))) (q (q (w 0x108e2e88a108817 0x1302151c2a303ad 0xa3a220c50106ce 0x2141fb444381c2) (w 0x401a883287ef 0x95e12b8340888b 0x84c51581cb1475 0xe341dd4213820e)) (q (w 0x265448181ee888f 0xf5c4ba41ef8316 0x240c0ea83df0302 0x165413888991006) (w 0xf120a6c1bb029a 0x24ac3f641818452 0x13a460b87d50302 0x20ac03b840f153a)))))) (q (q (q (q (q (w 0x60643a85c104d2 0x3fa0eac92b0fa9 0x26643c887430422 0x103a07fc29b0da2) (w 0x9cc0fc43c5850e 0x13a41e2444b81fa 0x3fc15483fe878b 0x13a41e28185030e)) (q (w 0x3fc111840e81ff 0x305c0ea40ff89d2 0x3fc3f6882b00ee 0x2a7443a85c10302) (w 0x170413488750b82 0x199a07fca0910ea 0xeec58a83a50016 0xd941864181894a))) (q (q (w 0x9a618f841e83ab 0x2c22154c2c702bd 0xddc109430d8afe 0x17341b9834713fe) (w 0x16dc2ce837107f6 0x84a18fc6250642 0x16dc2e6834703ce 0x7e451d86250642)) (q (w 0x84e17f87f483cf 0xd8a0cdc1bb0335 0x11e417642ff9422 0xd8e11685c085db) (w 0x5141b9c3c90285 0xe941d78466828b 0x83e10784c286ef 0xf1651487d3039e)))) (q (q (q (w 0x83e514820f0fa5 0x13a4552806b0335 0xffe1e2879f0986 0x1e7c1ff82970f85) (w 0x61c1434297878a 0x61e28182230a06 0x2632111c54f0489 0x1f4a122c2071352)) (q (w 0xa1e14b8a2906c6 0xad214bc3a713fd 0xd8e57885ed0ae2 0x1b4c4cd85631671) (w 0x1f142e084510e1e 0x1f2416a87d50862 0x17121e2ca290fa6 0xfe423c83c5053a))) (q (q (w 0x28a43e982870f7a 0x1f2421887c50ba2 0x1f0c20b82d50faa 0xfac21883d8853b) (w 0x1f543e486d30f86 0x28a43e9841306fe 0x46216ac7c908ee 0x10242038379003e)) (q (w 0x10c43e283f91346 0x1b545a588e90f86 0x2234148839f0922 0x1ef451487d305aa) (w 0x1f241f58477050e 0xde622888ca85ab 0x104c1bf87d505aa 0xb563e48a290fa6))))) (q (q (q (q (w 0xdfc3ea83790f91 0xde651487d30826 0x46c3e280c71141 0x83c03b83790862) (w 0x283c06380e8873f 0x1f140a983f90812 0x1f4c209837f041e 0x8cc21883791452)) (q (w 0x303408d439f873e 0x57a119c2330e1a 0x4e4033809f022a 0xe04119818d01d2) (w 0xc9c2e08a0f094a 0x1f5c238847b0ed2 0x1f4c209837f053a 0x1dc06887c91452))) (q (q (w 0x19e10787c30a12 0x1cc42f982db0651 0x12442e083ef0ac6 0x23a44a286d50e32) (w 0x104c1bf87d5073e 0xde43e48a290fa6 0xd8a068c7c3041e 0x1b4c24883ed0ac6)) (q (w 0x1b0c44688e91122 0x13dc21887c5168a 0xdfc3ea82870f7a 0x1f2451487d30826) (w 0x1da43e1837905aa 0x28a40a9806701a2 0x19c116815280cf 0x1f0c20b8a290fa6)))) (q (q (q (w 0x2d5c3d540678e12 0x4e652682d681a3 0x4be556826d025d 0x54e0a181231559) (w 0x83e13780d516e9 0xa8a116ca451785 0x8ce0d089bd0ce2 0x19a143c2d700cd)) (q (w 0xbec033429d932a 0xb5c0c8828e8547 0x20e216ac323116e 0x9d451c432388a6) (w 0x97445b82f28653 0x61c11443639506 0x820c3c1bb1586 0x354010422981f6))) (q (q (w 0x114420443798332 0xe7e23c83e086ff 0xb74117803d0f0d 0x324067898b05c2) (w 0x17441e88b291656 0xfe423c839f134e 0x306c114422f88a2 0xa3c0c48229978a)) (q (w 0x235c2ba828e873f 0x305a1e2c2fb15d2 0x2d1c0f743d980ee 0x103e139802087ff) (w 0x13a401c831700ad 0x6be0d785c0862f 0xab220bc0fd0041 0x20ca021c0450086))))))) (q (q (q (q (q (q (w 0x2f8220fc84102d6 0x63c22143ff87fe 0x114422a8752831f 0x2d8c0b18b2e889b) (w 0x11162228840889f 0xca22dc6250aad 0x14fc1b784bd0326 0x70c1c683a512e6)) (q (w 0x14c26f84dd03fa 0x5bc0ba4053894a 0xce29f803282eb 0x61a0e1c4db07ad) (w 0x199a0a6c4ff029a 0x10b4201800d0872 0xcc0ff810d0b32 0x1aa422d83a5075e))) (q (q (w 0x10cc312802f0b62 0x18a425280c1029a 0x4362ce84ff07f6 0x6541d2800b088d) (w 0x19241a98973043a 0x13fc252859d0b62 0x138c155811a830f 0xa401981fd1442)) (q (w 0x16742d8836b0062 0x13fc25280c1005e 0x5341fd86250c52 0xe9416485568063) (w 0x61c01886670ff6 0x10cc312802f0872 0x18a425280c1029a 0x4342ce84ff07f6)))) (q (q (q (w 0xeec1f1840c8063 0x43401881c309c6 0x3041fd8625029a 0x144427f84a50b62) (w 0x8413989248063 0xc446040338ff6 0x1d34210816e8063 0x141c2c085851006)) (q (w 0x200c21081748183 0x183c157810d8b2a 0x89c0dd85b11012 0x434156414d8a0e) (w 0x141c0dd85b1055e 0x5be08b819a821b 0x288440185950e9a 0x434283814d0482))) (q (q (w 0x5ba060c4390182 0x6ec06080870a0e 0x189413340878a0e 0x21e04385108183) (w 0xb6c17d8b0101fd 0x5361908212821b 0x9ac1db8b7f05ad 0x221401e814682df)) (q (w 0xf623c89ef175e 0x20b40a3c625052d 0x32406781e5007a 0x2b9c1ca86c30e42) (w 0x407f852d08a2 0x9e42d888bb07f2 0x98c4108179103a 0x10b428880870062))))) (q (q (q (q (w 0x5d604386530872 0x167c127816f06f1 0xc40ba806704d6 0xc64608511010e) (w 0x1b0a043c3cb0285 0x2ecc07f416f92f6 0x26d42f941758002 0xb8c4ce89450e32)) (q (w 0x2ec403380c10b3a 0x1d4422883f90a0e 0x22fc31284391782 0x7c01e40c18b7e) (w 0x22944788291080e 0x11443878715111a 0xf623c806907f2 0x156459c88db175d))) (q (q (w 0x17b4236803f0ac6 0x174401e83151422 0x114401880c1020a 0x16fc49c403f9176) (w 0x230419a80ff007e 0x1f641708298807f 0x61e14280c18536 0x11f418981631315)) (q (w 0x3fc0008938832b 0x70e2df88bb0337 0x84e4bb863512b5 0xb1c3b783370099) (w 0x604333896907be 0xcbc312800b020a 0x129427f8aa107f6 0xc414d85b10b3a)))) (q (q (q (w 0x17a4216848d007e 0xf4211404d9182 0x28bc1e9418188a2 0x25dc39a421d864e) (w 0x11ec07a8b2b02ca 0x173c16d821d0ede 0x79210eca110be6 0x2cec4ec8b0f1516)) (q (w 0x1dbc49182470ada 0x23c435b8bb3138a 0x1c3c38a8717111a 0x6040828625043a) (w 0x13441089b504c6 0x194c49c845107f2 0x16fc21c84331176 0x230401f80310b62))) (q (q (w 0x33c06040318386 0x2dd4033403f8192 0x224450f8ae6809b 0x3a060c4510a5a) (w 0xa9a007c0150026 0x9944de8647030e 0x2d6c4538ae48027 0xfe42288406802b)) (q (w 0x61e17c80668303 0x12420e1c98f16b5 0x1eda10ec3eb08ee 0xad20f1c65303c6) (w 0x23a429785ed0956 0x2192113c3f91122 0x121c04b424f890e 0x84e1098066812f)))))) (q (q (q (q (q (w 0x19a06ec0dd00cd 0x9bc0334263952a 0x9be5a5883084cf 0x19a0c1c18300cd) (w 0x21fc0334285852a 0xa4e14980668523 0x19a14ac2eb00cd 0x38c033429785ee)) (q (w 0xa3e147806681c7 0x3aa072c0e500cd 0x35403340eb84f2 0x386070806681ab) (w 0x19a14cc59f00cd 0x16ac033429b8b4a 0xb1e2d480668557 0x19a0c4c18900cd))) (q (q (w 0x9b4033426b84d6 0x62e0c5806684db 0x19a0c8c19100cd 0x9e40ce41938326) (w 0x65e13c8196833b 0x19a164c95100cd 0xbc403342d79376 0xbc64c2806685d7)) (q (w 0x19a17bc7c100cd 0x9403342f994fa 0xbee5248066804b 0x19a18aca6900cd) (w 0x294c033432f92b6 0xd4e50d8066866b 0x19a1b5c74500cd 0x2da4033436f8c3a)))) (q (q (q (w 0xe563f9806686f3 0x19a115c22b00cd 0x235c03343b79262 0xf5e58880668777) (w 0x19a1fdca2d00cd 0x2ad4033440d8e5e 0x108e5b380668843 0x19a165c2cb00cd)) (q (w 0x107403342d185a2 0x111e3d18066883b 0x19a016c02d00cd 0x9e43c9445b9762) (w 0x117e536806688bb 0x19a07cc0f900cd 0xefc033417b82f6 0x11864868066877f))) (q (q (w 0x19a231c61900cd 0x35c03344659582 0x11b65ed806681af 0x19a237cadb00cd) (w 0x22c4033447597ba 0x39e073806688fb 0x19a0f4c1e900cd 0x764033405980b2)) (q (w 0x79613c81e483b3 0x19a059c0b300cd 0x9ec033409b8136 0x6660cc806684f7) (w 0x19a1aac35500cd 0xeb4033435986b2 0x30e13c80c2875b 0x19a13cc2d300cd))))) (q (q (q (q (w 0x7bc033402f805e 0xb4e186806683df 0x19a186c44300cd 0xe7c033444393aa) (w 0xffe1ff8066873f 0x19a18bc31700cd 0x4e4033412f825e 0xb5616a80668273)) (q (w 0x19a0c7c18f00cd 0xf64033420f841e 0x436086806687b3 0x19a1e2c3c500cd) (w 0xc441940678182 0xb0c43b40c1906e 0x129422042c3908a 0x11fe18b85c08883))) (q (q (w 0xc3e1a3830f0235 0x10841478449169d 0x120416d812c8903 0x13c010412d8a5a) (w 0xa4415780e5017a 0x2f62db847504d6 0x394422834d1021 0x13ac175808f017a)) (q (w 0xabc43381b3009e 0x11d4135827b0522 0x1302027c86d0b6e 0xfbc4f040bd866a) (w 0xc6439f40e587d2 0x217213dc3ef01ca 0x3743db8acb025a 0xabe1ec826e8523)))) (q (q (q (w 0x20c415e83d90125 0x24e45f8b4b0b8a 0xa12175c00101fd 0x299a142c57d0b1a) (w 0x58c086431985c6 0x11941db88770ebe 0x43613582c703b2 0x2b8219ac7730235)) (q (w 0xd360ff873f158a 0x7fc17e80870291 0x536311814c810f 0x207217ec02b0119) (w 0x16cc0a344758862 0x12062e08938828f 0x207441f892b07b1 0x34449c848109ee))) (q (q (w 0x3b418740d19272 0xb4c14283d2861f 0x122613382928903 0x1f82245ca3d1271) (w 0x122c3d540d181a2 0x23842df843b07b2 0x1fb223ac93908ea 0x2fea245c74b05c6)) (q (w 0x1b5424c424b8496 0x127e2c48af6892f 0x128e23c85431639 0xc32254c4310f19) (w 0x22dc152430d8326 0x224429782b4854b 0xad617583f911d2 0x78a255c189051d)))))))) (q (q (q (q (q (q (q (w 0x174c1cb422d845a 0xb3413a8126872f 0x7ba031c31b00c6 0x49e281829d1386) (w 0x1d820f7cb0b0fbd 0x138a14ec44d0646 0x1f82166c4df0f06 0xc8e3f187df02d6)) (q (w 0xe961d283af08d1 0x11d441f8b4b1271 0x11d60fa81e288d3 0xa4a258c187051d) (w 0x2ba225cc29b0546 0xa6c15183bb078e 0x16042ca82928537 0x12ee2e08850878f))) (q (q (w 0x78a258c0dd0961 0x13060f184fd146e 0x63a261ca3d03c5 0xc6c1a0418f852e) (w 0x13a402c8a9a898b 0x49c54d40598b82 0x16414b85c10472 0x206c229875080b3)) (q (w 0x123401680588993 0x20f423484c30856 0x10ac216882880b3 0x1662348059085b) (w 0xd241a2826d1265 0x11a625884650693 0xb62244c0d50911 0xeec07f44cd84da)))) (q (q (q (w 0xbaa267c44908a2 0x31c0ec44d18302 0x11ec5b28b190fd6 0x13560b1805907f2) (w 0xfb438c82e5016d 0x1bb42e985d51706 0x273c4e6843d128a 0x219a05bc3f902ea)) (q (w 0x15a427985410a46 0x6440844d78ada 0x20a403d807d00ba 0x2afc247864d027e) (w 0x4ac26b83e907da 0x1a1c26681e3023a 0xb6c1a08247158a 0x21b44e685f30b9e))) (q (q (w 0x11cc23883f9101e 0x195c23d877f064e 0xb9435d86b70d7e 0x126439f89450e32) (w 0x1640ba88e90daa 0x20443008ace80bb 0xb1c1438489061a 0x14b40cf885d044a)) (q (w 0xb7c24c873f00ba 0x23a44a286d50e32 0x11cc238880f02ea 0x11ec3bf832708ee) (w 0x22342ad405d80b2 0x124403086d30236 0x104c20284cf0876 0x187c23888bf00b2))))) (q (q (q (q (w 0x2b1411b862f07de 0x37410388510682 0x1f6218882880f7 0x11a4317831b00f5) (w 0xc3424488110bd2 0xb1c149859108fa 0x2d9460c877e80f7 0xedc3f5807b0ebe)) (q (w 0x1224408848d00b2 0x21da08ec30d058e 0x10f4034875f00ba 0xfe422880c701ba) (w 0x9b408e412b80b2 0x72208ec2c70526 0x18340ea827709a6 0x57c3fb8403104e))) (q (q (w 0x2441ba826d05b2 0x26a4080812f012e 0x95c3bf89a3040e 0xd6426a805d0426) (w 0x21dc446873f0636 0x1a43af86b507de 0x31c06e82fb0256 0x11441ec8413023a)) (q (w 0x164218883707f2 0xb1c244881100c2 0x4443bf4091861a 0xfbc5b28877158a) (w 0x31c09587eb00d2 0x12c414782d70ebe 0xfe404881ff0322 0xb1c218883708a2)))) (q (q (q (w 0x11e4126409180b2 0xa8c317832e812f 0x59c22a83e68223 0x21d40c380590ebe) (w 0x1cfa08ec8770546 0xa5c45b811d0222 0xd544084111891a 0x476300805b16c2)) (q (w 0x18bc10684310279 0x164209848d07f6 0x16400088be825f 0x9b431783bc827b) (w 0x4f4246828f0136 0x46c030843a827f 0x21443008811027e 0x4920cfc0590826))) (q (q (w 0x297435941258202 0x724092843a8393 0x7dc2e041c98826 0x99c0cf81c90862) (w 0x78c0c8818f00b2 0x26c1478abb0306 0x1640f1877d0392 0xb41cf41c9851e)) (q (w 0x10ea0eac0590826 0xd140fbc62f006a 0x16420981c905aa 0xd5421d41c983aa) (w 0x724092802084ef 0x2c5410185c08393 0x1df41c8839b15c6 0x3ec13b82c70236)))))) (q (q (q (q (q (w 0x104c0e480110912 0xf1c23e828f00b2 0x24c1a741c983aa 0x104c218862f0002) (w 0x40c0fb834500b2 0x9445b811b068a 0x16420981c9031e 0x4f40c782a48393)) (q (w 0x59c04b41f78392 0x35c163875f10ba 0x7dc0cf86010912 0x4fc39f80ff106e) (w 0x21dc428812f027a 0x57a04bc0590392 0x1ec24488d5026a 0xd2c16382790082))) (q (q (w 0x180408e877d0236 0x8440ea80590826 0xd1431180ff0682 0x1ee1478097064e) (w 0xeb416c81511409 0x1cfc56283e904da 0x1b5437d84990ada 0xd041238455156e)) (q (w 0x217429681e31596 0x2cec39f40d7861a 0x1d7c09681530df6 0x2b2c08d852d01ae) (w 0xc34012802b10ba 0x78c0b9885100f6 0xd04123828f03aa 0xc9c1a2862301fe)))) (q (q (q (w 0x1644149407b812e 0x2d2c3bb40d78afe 0x86454c829d16ca 0xfe42e083170412) (w 0x2efc359411d84de 0xe40c184ab00c6 0x170427480571536 0xa3c1e3847d1696)) (q (w 0xe2031c293058e 0x18c08e85c103aa 0x26c026817b00b2 0xe614982c70972) (w 0x1fac17c80ed16c5 0xbac22883f916ca 0xa44361888480c7 0xbac17c804f01da))) (q (q (w 0x1312027c85d00b2 0xa4439f818304be 0x271459586c302ca 0x5cc02787eb01ea) (w 0x1d7c23d845107f2 0xbac14982c700c6 0x5ec428807b0efe 0x13e0268059051e)) (q (w 0xfa41b780491735 0x2b142488b611052 0x22340b286d30e7e 0x3d44e2847b1656) (w 0x1ec3f584510efe 0x104c1de862510a2 0xbac202828f02f6 0x9ac136805907f2))))) (q (q (q (q (w 0x11445b2404f809e 0x21443f5875f0efe 0xd0a031c3f905d6 0x4b618d820714ae) (w 0x4b40c881830a2d 0xc422d86250872 0xd24147412d84da 0x2adc36a8492825f)) (q (w 0x16423d816308aa 0xb40f18acb10a2 0xefa09ac85d0a5a 0x1d7c09ec1430796) (w 0xa3c0b98a93026a 0x1ee016807b0efe 0x234c03d80911051 0x4b44288837025e))) (q (q (w 0x35c23e826d04ce 0x13c147817b0c06 0x13404d883680f7 0x1f92027c04f00f6) (w 0x60c0f18b4b16ae 0x108c08e407b8322 0x1640bd85e9005a 0x2d5c3ef412d809e)) (q (w 0x78c51e804e825f 0x2a0c17e412d825a 0x3cc1a08143110e 0x3ce1de8611051a) (w 0x187c18d821b010d 0x11f402c841301e6 0x9b4147817b01ae 0x21e027803904ce)))) (q (q (q (w 0x3ce1e281db1665 0x4b203dc07b0635 0x161407980ff010e 0x21e23e804f0072) (w 0x16fc0bd81d50985 0x1dc2043c087009e 0xd02079c82f08f6 0xe41368207046e)) (q (w 0xd02043c087009e 0x1ec14780870422 0xa3c027803904d6 0x1f7c049881a8073) (w 0x8ac45f8059006a 0xd607f805905d6 0x15da027c031029d 0x1154251407b834e))) (q (q (w 0x10e43b7875102c6 0x22f2043c059009e 0x231c02c808700c6 0xd6c1fc8b64810f) (w 0xf3c42a87810ec6 0xe402c80870fde 0x58c1264087806a 0x21dc41b885d08f2)) (q (w 0xb1c428877f0ebe 0x9ac1db804d0136 0xd401c8059010e 0xb41a983bc810f) (w 0x18bc147811d0556 0xd42f480870b7e 0xa4a096c0590072 0x18bc09682c70692))))))) (q (q (q (q (q (q (w 0xd42f480870b7e 0x23201ac039051e 0xac54983c9172a 0xb440ff841d0286) (w 0x21e1478469077a 0x844b085cb16f9 0x21c25581e91206 0x134136820f0532)) (q (w 0xa3c549813c811b 0x4dc1b9841c825b 0x10cc2e586670752 0x234096830d0872) (w 0xa64026820f04da 0x21c01c83c70c5e 0x24c21d408d806a 0x411580e70fbe))) (q (q (w 0xd4043808d0c52 0x206a000c0590826 0xb0c41b403582d6 0xd62098035011b) (w 0x105c3da409380b2 0x24c073c26b176e 0x10d40c184ab085e 0x18b4147803908fa)) (q (w 0x1192096c001010e 0x10d4210809304d6 0x18b401c849b085e 0x21e000812d010e) (w 0xb641d883af0261 0x258424e820704c2 0x2fdc20583450682 0x45c07e8021031e)))) (q (q (q (w 0x282096c26b020e 0x12740558133075e 0x841de8079018a 0x9c0ff8211008a) (w 0x46c3da845f0566 0x160c1638a93025a 0x10dc049826b076e 0x35c23e842f086a)) (q (w 0x21c000828f0072 0x13404d8092804f 0x10bc04940458072 0x11413683bd0c5a) (w 0x60c255843501ce 0xa3c23e8001004e 0x99c3fc40018072 0x22dc55d80211206))) (q (q (w 0x35c0c184ab1836 0x20a2013c001051e 0x10d405f80458b86 0xe40268097148a) (w 0x112026c0270002 0x18b401380bf148a 0xa3c026826d077a 0x2d544254045886a)) (q (w 0x2084371852d15ce 0x20b2043c8850d86 0x21c40f809388f2 0xc34012811b01da) (w 0xef431480ff02e6 0x78c018831104da 0x13421c88bb004e 0xe40228001012e))))) (q (q (q (q (w 0x199a012c059051e 0x1b52043c2d50552 0x2084049849115ce 0x207c4ec8451010e) (w 0x40402d811b0082 0x172c45d80250042 0x3fc21c83110866 0x11404b80310c52)) (q (w 0x16141368267077a 0x401381e3009a 0x5cc1e380590826 0x68a000c039051e) (w 0x1f8c4288025857a 0x11540ca40278eea 0x17443f5877f0ebe 0xdb414e898a8073))) (q (q (w 0xb441740418ba2 0x1f8c013896903c6 0x9e02c88550eea 0x20dc3b880250fbd) (w 0x1160b58828804b 0x10bc02c8437064a 0x11440d404d886a 0x96012883a808b)) (q (w 0x164316842f0089 0x291c01a4045886a 0xa5c02c842f1206 0x10dc21a8001052a) (w 0x134236804d008a 0x164209843b006b 0x13245b24045880a 0x207c3ee87510ede)))) (q (q (q (w 0x3c24383f9080a 0x178425a808b079a 0x145c30d8193096e 0x8dc24083d307ea) (w 0x101423582951506 0x16bc01881870546 0xa5c18d828708b6 0xc6c01a8059068e)) (q (w 0x1360008297008a 0x13a40268825011d 0x11602c804508b6 0x248c03180570b81) (w 0x1641ec80171206 0x10e414a8297030e 0x153c1188a6a802f 0x13cc03188671246))) (q (q (w 0x61c02c84e909fa 0x13614b831b050e 0x25fc1b083d511dd 0x11c402dc711167e) (w 0x8dc1f781670c36 0xfec491873f048e 0x21443af8063089a 0x5c0f1804d0b82)) (q (w 0xb3c143831b044a 0x101414b818705b6 0x10e415180ff07f2 0xd4000804500b2) (w 0x11607a89a4802f 0x1f7c0798771089a 0x61c16d8059105e 0xd1a026c2a301fe)))))) (q (q (q (q (q (w 0x21e00082970636 0x1dfc11084550089 0xb6c42887eb0ebe 0x16415180ff030e) (w 0x1d540b08738808b 0x112049c2210eea 0x24c0268433147a 0x2a0c0f18035030e)) (q (w 0x186c23882951206 0xc6c1438087046e 0x1160008297002e 0x11542f9821d06d1) (w 0x10cc51e807c809b 0x21c14a890303c6 0xe641e640978002 0xb2c008807906ca))) (q (q (w 0x22c456811b02ae 0x14ac29688310326 0x100436a88910be6 0x1d4c2358737089a) (w 0x121c0078097105e 0x11c4022814b090a 0x8dc11a84810c36 0xc6c04389031506)) (q (w 0x61c16d8017050e 0xa8c07f8295052e 0x1dfa007c0350002 0x1fac43b811107fa) (w 0x11541f78167147a 0x1cca008c2a301fe 0x46008873f16ae 0x443af817f0b81)))) (q (q (q (w 0xc0c016843303c6 0x3fc0c382db00b2 0x2d5c42840118546 0x20bc016843303c6) (w 0x2142008c0110fc6 0x240c0f18a3d1182 0x22ac3ba88b7068e 0x21543f1875508b2)) (q (w 0xa5c0c382db00b2 0xd40078011052a 0x5e00082a301fe 0x17c41f2803d17dd) (w 0x11622885d108f2 0x19d423b823f1655 0xd8429a8175003e 0x1b5c4748b590baa))) (q (q (w 0xfbc0b386d512fe 0x1fbc3b187410932 0x5c228804510e2 0x164167801107f2) (w 0xa8c07f818705b6 0xa1c112800f006a 0x2d943c040118002 0x22a400bc7ef0ec6)) (q (w 0xfe4209845106da 0x1dd422c88aa803f 0x7c42a87e30eaa 0x20bc2198026803f) (w 0xf5c279807a804f 0x10cc41987df1076 0x1160f180590062 0x21da01cc5c10071))))) (q (q (q (q (w 0x10c405f80390b82 0x61c0f18045004a 0xfec05182a301fe 0x58c020402580b2) (w 0xb43a9883b07ae 0xc2c00f8027004a 0x4405183fb065e 0x61c16d80590826)) (q (w 0xd400082a301fe 0x444428400f801e 0xb6c00f88de8023 0x180c15180ff030e) (w 0x1643ba87e30626 0x130200fc0350002 0x9642887e3005a 0x3c00f88550c4a))) (q (q (w 0x49c4254027806a 0x4742e084f10416 0x21543128851004e 0xa5c0c38059003e) (w 0x3c01a80010546 0xde40da8112803f 0xb45e2811d0316 0xa8c0c380590826)) (q (w 0xa1c312833f006a 0x9e2618001001e 0x11ec07a8455089d 0x9c3bf87eb0ebe) (w 0x61c16d80590c4a 0x400782a301fe 0x10cc3174027803e 0xa8c013800f006a)))) (q (q (q (w 0x17440ca40398002 0x20ec3a987df0ee2 0x26fc3f34041889a 0x17c4387803d114a) (w 0x1041fc80170ba2 0x18bc0188039089a 0xa8c07f818705b6 0xdb4000800f006a)) (q (w 0x164209801f004e 0xa8c2df862e802f 0x180c000800f006a 0x9e219844c803f) (w 0x206c2f8803d0fb9 0x1642e882db0872 0x61c15180ff004e 0x5c00f80110866))) (q (q (w 0x7e00080350c06 0x84013c18903e9 0x41201cc0fb022e 0x21b4047403d8c4a) (w 0x9bc41b40418b82 0xe407484e90082 0xcfc15182290876 0x2f1460d8001001e)) (q (w 0x164209802d002e 0xe6007803d006a 0x78c3f78b570021 0x18041c8811a808b) (w 0x129403ccb150166 0x13cc56588670b6a 0x11405f812509fa 0x5c000803509d2))))))))) (q (q (q (q (q (q (q (q (w 0x11600f803903c6 0x12944c1807900a5 0x14e16385b50a9e 0x59c05c82e90dad) (w 0x2d8439f843b07de 0x12f41e180bc80f3 0x3fc03c86010326 0x94402d4079858e)) (q (w 0x1cfc23883ef02ce 0xc543008b610486 0x1e42c4858f0b2a 0x78c07f82cf00a6) (w 0x29da029c2250826 0x1594349828505a6 0x29c07283f10056 0x2d8403981390c02))) (q (q (w 0x1bec24c873f012a 0x14b403388290daa 0x1d7c19d833f0826 0xd400b8011050e) (w 0x113402285c1001e 0x40c382a301fe 0xfc41f9402b80b2 0x8e04a80230876)) (q (w 0xfbc4bf83610dad 0x1cfc0b38b2b08ee 0xa1416981d30046 0xb3c07686010326) (w 0x10ea011c2250826 0x14c011811b0736 0x1d7c143802b10ba 0xfe402285c10022)))) (q (q (q (w 0xcfc01a829705b6 0xe400b800f0676 0x113402c8413003e 0x40c382a301fe) (w 0x8c09788368047 0x8e00f803903c6 0xae00f80390985 0x8c01cc405117d)) (q (w 0x3c00f803d0056 0x8e01a81dd003f 0x9601a801f004a 0x341058109004d) (w 0x2f12006c4e9067e 0x341058c1b03d6 0x8c42880250b82 0xd40078017003e))) (q (q (w 0x3600080590826 0x13a410283ff042d 0x744424400f8b82 0x120c0f1870b01f2) (w 0x21543ba846301fa 0x9a42d98263081a 0x3c428829903ce 0xa1c5fb8b7f1096)) (q (w 0xa8c07f829700b2 0x3e006826b0002 0xf4436b852d10c1 0x29c21c809313b2) (w 0x102c4678a930476 0x9a42d982f1072a 0x113416d829903ce 0x2dfc14b8bf7030e))))) (q (q (q (q (w 0x3fc006826b050e 0x3c02c80010546 0x40c5b1877e802f 0x341fc811b01da) (w 0x40c3875f00b2 0x113400b882900da 0x61c15180ff001e 0xa6456a40178002)) (q (w 0xa5c00b81990afa 0x5e006826b0002 0x76408680110efd 0x3fc007844d001a) (w 0x3e00081870546 0x3c131840d082d 0xa5c5fb801701f2 0x20da007c00d0002))) (q (q (w 0x110c3ff40119176 0x2e7c1ab857d0b66 0x41438011001e 0x11fa007c00d04d6) (w 0x3c261800d088e 0xb425485c0801f 0x4007828716fe 0x3a008c00d04d6)) (q (w 0x1182007c0110072 0x3a008c62708de 0x10bc00740179486 0x1dc42418014803f) (w 0xb6c081801f1062 0x3400082a301fe 0x164007801702d6 0x46c2be8394802b)))) (q (q (q (w 0x9ac00a87b51286 0x414b8bf7050e 0x111c1164015801a 0x5c007800d002a) (w 0x4400f88331076 0x5c0b5828716fe 0x4006826b001e 0x32c521400180b2)) (q (w 0x3e2e08062801b 0x242008c1af10ed 0x14b4109885d0272 0xfa41f780b70e7e) (w 0x113409581a700ba 0x3c428875f0fd6 0x31c02c82cf0b82 0x13cc00680e301ba))) (q (q (w 0x841ac843900c2 0x3e00080e101aa 0x3c00ac5c11225 0x3e000843909e6) (w 0x1ba430a82f706d5 0xeec2ed829b074a 0x3c07f82a30c46 0x3426380e301ba)) (q (w 0x2142007c1e30002 0x5e17585c100d2 0x10e40078011002a 0x131c00080c709e6) (w 0x3e0f1800d00b2 0x4602c84390081 0x44275843910b9 0x4600783d90196)))))) (q (q (q (q (q (w 0x20c421c8b4b1225 0x38c00783d90022 0x242c000400f8002 0x125c39a4011801e) (w 0x13244e9821311d2 0x31c19e882d103e 0xbac00080e301ba 0x164007801107f2)) (q (w 0x1a440f4015801a 0x40638015003f 0x164007801105d6 0x7c1754015801a) (w 0x31c00a8625105a 0x44007800d0002 0xed4414400d80b2 0x36006800f098e))) (q (q (w 0x97c47484970e75 0x21245be845313a6 0x31c09381bd0eae 0x5ac1fc800101ba) (w 0x78c02f82c905d6 0x215a007c059147a 0x78c007823907b2 0x3840108a3d09ee)) (q (w 0x13a4006800101aa 0x4602f81e2801f 0x231c39f83ef0255 0x164175894f04be) (w 0x406a80e11022 0x24200ac00d10ce 0x4ac5658563162e 0xbac06e875f08b2)))) (q (q (q (w 0x1c64007801503c6 0x31c02c8175128a 0x20a400788c70002 0x1704414400f801e) (w 0x7e21a8015801e 0x174c1cb813b087d 0xfb41f583e102e2 0x4ac02e888d0e32)) (q (w 0x5d435a894511e2 0xfe4063801f10a2 0x3743af845910da 0x3c2e0800d05d6) (w 0x5a00fc0590002 0x5400f8877086a 0x31c02c800f0b82 0x28f4060400f8002))) (q (q (w 0x400780e3001a 0x5415781e2802b 0x38c007800d0182 0x4007890b0002) (w 0x3441184390003 0x1022000c0010062 0x7943a889b50c8a 0x41b884391782)) (q (w 0x2082006c5af0c4a 0xc1c0bc87dd063e 0x1d4417180bb0516 0x3e0f1800103ca) (w 0xb6c4de81b10689 0x5620486430d7e 0x276411987010495 0xb7414189770cea))))) (q (q (q (q (w 0x99427982db05c2 0x17cc1cb8788802f 0x1b2c38d818110f6 0x7e22883f90d7e) (w 0x6a4153830b061d 0x5c00f89bd0ce2 0x540638389019e 0x99418381a7035a)) (q (w 0x209400781470fba 0x13cc3128001059e 0x2304228800d03c6 0x3621c804f07f2) (w 0x224435382ff0301 0x1c841f6872d11d2 0x25ac4df81c306fa 0x11e42e8845107f2))) (q (q (w 0xb3c0278069019e 0x23040068001020a 0x2bc1ed80a0801b 0x1940fe825d0706) (w 0x16fc0068938801f 0x3645d85bf0336 0x5617184550be5 0xbaa00bc1f103c5)) (q (w 0x13cc125401f964a 0x2e005800e8047 0xb32007c0310161 0x8bc17540258b6a) (w 0x4e15c8012804f 0xc6438c83f90d31 0x78a015c2eb0ba2 0x96c0f1402d84b2)))) (q (q (q (w 0xd60c281e28063 0x78a01cc25303c5 0x140c0f1403d84be 0x11628781e28083) (w 0x78a027c50903c5 0x1c40f1405383c2 0x16e03a81e280b3 0x78a02ec07703c5)) (q (w 0x6cc0f1405f80d6 0x1960db81e280c7 0x78a033c1bd03c5 0x6340f1406b8376) (w 0x1be03781e280e3 0x78a03ac1b903c5 0x7cc0f1407783da 0x1ee0e781ca80f3))) (q (q (w 0xbaa043c1cf032d 0x1ac271408b844e 0x43c010408f8b76 0x17403c409180be) (w 0x2b0c01a8bf68127 0x16f44cb4095802e 0x26e03a8020812f 0x28603883671859)) (q (w 0x1c4a055c06b1475 0x23c5fb838d00a2 0x2be15d8000811f 0x1c0b683ab00f1) (w 0x13a427e8a9b0782 0x129400d40078382 0x16ec2748a9b000e 0x180c3ee89d10b82))))))) (q (q (q (q (q (q (w 0x171415f82bb0826 0x9045204007876a 0x1ac252801b09be 0x2ce01a80768163) (w 0x1d6083807506a1 0x67410382710129 0x1e400b802d0072 0x24204ac04f00d6)) (q (w 0x87c03c409180d6 0x81a05bc2ad0566 0xcac13882ad00c6 0x264010406392ca) (w 0x56c0af81210246 0x13c400684ba8133 0x5a05cc00d10a2 0x1704274820900e2))) (q (q (w 0x214408380fd0e16 0x2e4425806b001a 0xb45c88078817b 0x212c03580bd0582) (w 0x2f600688510172 0x17c01080fd12c5 0x16ec03580bd0022 0xba05ec0b91096)) (q (w 0x29742e28849057e 0x214405c884b017a 0x2bc2e2402f801a 0x34428802f0fc6) (w 0x2e040800a805f 0x84016805f0165 0x16542cb8273048a 0x2ac03a806b0b0a)))) (q (q (q (w 0x137c027838e8103 0x153c2c885950672 0x1d403581fd0402 0xc842da80810156) (w 0x1ac02083c08103 0x2ce05b8016815f 0x2de29c817d095d 0x8205cc02d040d)) (q (w 0x29a008c01100be 0x1e410d83a10e3e 0xc602c803108ea 0x198202cc37b0995) (w 0x34c04d405f8202 0x40c08d82ad0012 0x5d204dc05d0666 0x11405040a784fe))) (q (q (w 0x2fe1af84ac817b 0xe5c35785330be5 0x27041bf40c188ae 0x31622888e91122) (w 0x1e2069c4f10889 0x22430b8039047a 0x22631185db03b6 0x1f9a06ac42b0769)) (q (w 0x10a206bc0cb1256 0x151402c40dd82d6 0x14cc3c4856f0232 0x2d641cb85f30be2) (w 0xd0202cc89108a2 0xb403140e1807a 0x1c40508475022a 0x112c03a870700c7))))) (q (q (q (q (w 0x13c402b80d300ba 0x35c1da85c109d2 0x16c23a405781aa 0x15c000405b807a) (w 0x224031802080af 0x11402e844b00ea 0x24405940638b6e 0x129415b806b0216)) (q (w 0x1ac52040898082 0x24ac02b87dd0642 0x53412240918856 0x1a9418483050b2a) (w 0x188c190806b0156 0x15c17580ff01a2 0x59447740a18122 0x138c01e83750e66))) (q (q (w 0x2caa055c47b00f2 0xfbc0b2843d1086 0xc6a068c47b07f2 0x34439980e10062) (w 0x52c0558065142e 0x82018c3f90b6a 0x26a41038a170652 0xb401c8071070a)) (q (w 0x16d403c801709c6 0x11040104017894a 0x81c51c82a104ea 0xd0401680531352) (w 0x5c0338065142e 0x180c0188acd0ed6 0x1cca00bc4a500ba 0x1b540b9849900b6)))) (q (q (q (w 0x122c3a580c50516 0x13a454c801703be 0x1f842e087dd08a2 0x24402b8081005e) (w 0x37449580a10bd2 0x290404040178002 0xbd4018c32100d6 0x2ca00bc01700ae)) (q (w 0xf04012804700a2 0x1ac2da84a50082 0x5e00b8000804b 0x7f41988537023d) (w 0x5e2d38016808f 0x1ea028c3f10761 0x5c00040538476 0x2a0c50b80b4802f))) (q (q (w 0x7e42c88271008e 0x7340258052808f 0x14e081815f01b2 0x11d2033c1550285) (w 0x1c6037804500e2 0x139a03cc427002d 0x25342ca842507c6 0x16e4085806b012e)) (q (w 0x22454d4091870e 0x17043ee85bd0472 0xe2432e40899256 0x21a422888328143) (w 0x2ce09487f68157 0x2c602085bd0161 0x34e513802d17ed 0x35616e82e10ce9)))))) (q (q (q (q (q (w 0x149a037c06f0179 0x26ac01c802d142e 0x2640168340817b 0x257425940998282) (w 0x7f42a8808e81af 0x16ec035801b09be 0x103a047c4a50082 0xc7401c8a3500e2)) (q (w 0x13c25283dd0036 0x137a00dc5bb00d6 0x1c6252806b0082 0x308a06cca170681) (w 0x188c49183270072 0x21d403e820c81bb 0x10c410640e3885a 0x39e21680e590ea))) (q (q (w 0x19601c80650445 0x48c03280b901b1 0x2172032c32702a2 0x1cfc296805b008a) (w 0x5cc38c8499002a 0x31414589450daa 0x21141fc80cd133a 0x10c441b8451085a)) (q (w 0x56c0048098802b 0x1caa02dc05d0236 0xb140d580bf016e 0x26637684eb0942) (w 0x28c330849f09b9 0x5741f486d702d2 0x16d4032865f073a 0xd7c43383a3009e)))) (q (q (q (w 0x101c1ba809906ba 0x2234478860b0836 0x14b42f9870f0e2a 0x40406d806f10ba) (w 0x11cc23b805b0c02 0xfe4436880f08e2 0xc9c0a58451108a 0x2f4317809b0fd6)) (q (w 0x543af85e9091a 0x20a402e8431106e 0x1e22027c42d01c6 0x1b4c1cb85f3043a) (w 0x1b0c44688910c82 0x23444428065819e 0x11442168845009e 0x38c4148431106e))) (q (q (w 0x3441d3873e809f 0x20dc246862f011a 0x2342037c77f108a 0x11443f589c500ca) (w 0x196216884508f6 0x221442e8a0b0d85 0x1bc032808100c6 0x1d7c027877f08f6)) (q (w 0x10c441b8451002a 0x10b4422882900ba 0x2212027c0e30bd2 0x15450b406382de) (w 0x110403d40558fd2 0x89422e80eb0b0a 0x217408d82ad0562 0x112c2db8103009a))))) (q (q (q (q (w 0x1b5438c817302f2 0x25141458a8f064e 0x33405d887711d2 0x1d7c22a802b133a) (w 0x22fc1fc8405101e 0x18a015c42d108a 0x114443b84790ba2 0x1663798058809b)) (q (w 0x13cc1c9868b0d1e 0x190c06780c90bde 0x1a2c177406388a2 0x23cc0ac838916b2) (w 0x9942288643019e 0x4a037c47708e6 0x1c6c1b38c2d02e6 0x14cc08d85f30c02))) (q (q (w 0x31c06480cf0a02 0x190c433885d00de 0x203c15c80630bde 0x10b442285e910da) (w 0x2b443b9401388a2 0x1fac081811b055a 0x2e22009c4710026 0x1b0c12a80050baa)) (q (w 0x68406480cf0d96 0x18c44285ef0e5a 0xae4001867311a2 0x1622883f904ca) (w 0x18e21e804b04f5 0x46c15680c70ee6 0x4c00287eb0206 0xac228804d064e)))) (q (q (q (w 0x21b440788bf07f2 0x18ca009c42d108a 0x13445f406f88e2 0x1203dc42d108a) (w 0x10c441b80c300de 0x112c3f58a8f04ca 0x21b4407807b064e 0x8421688450bd2)) (q (w 0x4c03680610c02 0x2d8406388d0800b 0x1062009c837108a 0x2f4c0b982e70d86) (w 0x21142f7885d06ce 0x162037c0db085a 0x1b1c064828115ce 0x221427988d10d86))) (q (q (w 0x1144216884510ce 0x81c1f880b280b3 0x14041c080ad0762 0xd7406b407b894a) (w 0x14b40bc8bd30be6 0x1ec42e8acb010e 0x1fc005806f00b2 0x1ffc083801901b6)) (q (w 0x1d7c0b2873f0026 0x19402689a1134a 0x10c441b83f908a2 0x10b4422847b091a) (w 0x114445f400b8efe 0x59423d89a50027 0x1dfc00580730e7e 0x10b44228829000a)))))))) (q (q (q (q (q (q (w 0x1a4a002c04f01c6 0x11402d84bf06ca 0x14b43bf885d064e 0x1fac2f980f50a56) (w 0x25140b980750e32 0x1a40ba828b10ee 0x114408d80c70ee6 0x10c400a88370ebe)) (q (w 0x174076842d108a 0x2e002882901ce 0x17440138bed07c9 0x874060401588f2) (w 0x2d644a286d50e32 0xca00cc45109a2 0x46c20880430052 0x115441b875f01be))) (q (q (w 0x1614190844908a2 0x52013c1f90b2e 0x114405d86430142 0xae407b8431106e) (w 0x14436880f01ea 0x10b442288290016 0x1d7c1fc899c802b 0x1b42188335106e)) (q (w 0x71415882730042 0xc2c43382ad0b76 0x22944788881137e 0x4c2f8870f0e2a) (w 0x39c2e880150fd6 0x11e4414800501da 0x56216884510ee 0x46409083b90601)))) (q (q (q (w 0x2409280191022 0x30c0638389019e 0xc9c21888370c86 0x3c407b877f0bde) (w 0x203c13280f50572 0x17a4216884510da 0xaa00cc0ed0026 0x93c04e8073008e)) (q (w 0x11c423d877f02be 0xc842db842d108a 0x1e5a014c1f90b22 0x1d7c0158b3100e6) (w 0x18412480628057 0xac0048021006e 0x20dc1fc80130efe 0x10b442280ed0862))) (q (q (w 0xecc068834c8057 0x84030804b037e 0xac4d0875f0012 0x10c441b83f90052) (w 0x1fac22583510b6e 0x211407280130032 0x2c00280ed085a 0xa7a002c0151052)) (q (w 0xbca005c2ed0d1a 0x4e196861f00be 0x124052877302a5 0xd045568363065a) (w 0x71c0094015864e 0xb8c4d482070ebe 0x21d401e8039005a 0xc9c16d80dd0682))))) (q (q (q (q (w 0x1adc2f5856c8027 0x66345868f056a 0x8c2a381770df1 0xe4c0d4841503f6) (w 0x10c441b84510032 0x20a443684f30076 0xae4170847708e6 0x11ec3bf801304a2)) (q (w 0x10b4422847910ee 0x661f7800508e2 0x173c2f58a770ad1 0xa404581d68053) (w 0x5d4203803f0506 0x1a3c474866f0d6e 0xa61fc82b90d16 0x137c27183850cc1))) (q (q (w 0x14042528381013e 0x2b9c37d402b8b6a 0x21740bc8acb160a 0x57c076827c8067) (w 0x219c2da802b0052 0x20dc01984510032 0x1cfc12883ef0862 0x11dc239882910da)) (q (w 0xae413282e1064e 0x21dc23d877f0026 0x11c4216884508f2 0x240d24019800a) (w 0x112c0298103055a 0x1d7c00a80190fd6 0xc9c00980e505c6 0x11e423d88770efe)))) (q (q (q (w 0xb6c216884508e2 0xe2200cc829000a 0x9941fc80690006 0x2c5478675117e) (w 0x18bc02a87eb017a 0x1234436880f10ee 0x17a400c842d108a 0xb8c3af82e105ba)) (q (w 0x512005c00501c6 0xfbc21e8123018e 0x1cfc1fc8451040e 0x22fc3498039005a) (w 0xb6c009834101c2 0x1d7c00c842d108a 0xc9c00280e305c6 0x2bf408c40138016))) (q (q (w 0x1adc20389a30046 0x35435688e9111a 0x1cb436a86d30db2 0x129c06480cf0712) (w 0xcc21e80030922 0x10c441b83f908a2 0x21b440782650572 0x10b44228829000a)) (q (w 0x4c12880e30032 0x31c21e400387de 0x8445f812507f2 0x112c0818009004e) (w 0x20a41f780030fd6 0x1d7c00c842d108a 0x2c00280e305c6 0x2a43b980668007)))))) (q (q (q (w 0x1a4c04283f107ee 0xc39f8073002a 0x38c171875f0016 0xe414800505b6) (w 0xd1421880d30119 0xc4c15c880a8013 0x2e13280f51106 0x20dc22480df0291)) (q (w 0x1c9c36d801f092a 0xfbc0b28881042a 0xd1439f830b17ee 0x2c3f58697074e) (w 0x123443b862f0012 0x10b4422882905b6 0x17a4001877f0032 0x1407182e30ebe))) (q (w 0x26f414480e08013 0x2344365873f04fe 0xb6c07a89c501a2 0x2114001877f0032) (w 0x10c441b8451085a 0x38c002882900ba 0x17 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,52),(1,1116980126816149557),(2,1116958684795600949),(3,900789752583348277),(4,1144050652847808565),(5,9150125545845227429928),(6,249),(7,71939609689777462985670839),(8,9799016488),(11,17114497145),(12,1116958684795887669),(13,9371986446865946566696),(14,136352931709024),(16,9798992004),(18,77077544427636639535652904),(22,11879686184),(23,1835104),(24,140203236188200),(26,95118829854760),(31,2535563669436711720926666868187157),(32,128108608659496),(40,510093261050134689099996528774),(43,140203168571432),(46,13490004008),(53,127005875298344),(56,9076870067985376010280),(59,792724804889280552),(60,17114521721),(62,16644743288),(64,1148544912935280680),(65,1117003218305491064),(68,968383879168041000),(71,76775312972732982241976360),(72,1040449725315604520),(73,1044945626281066536),(74,69823878703366585937469480),(75,118209782366374),(83,102762273727453680422559797),(85,9298194957618987671645),(87,1040457421293019176),(88,9371986446866886090792),(90,140200350507184),(101,991335),(104,41107056949626691771424785),(112,104466222293032),(113,16644014200),(119,990895282651799685),(127,2064508),(135,118209782268051),(148,986391135013683357),(181,123703179010133),(247,9298113876332685008950),(284,126457259958377),(299,104466222538897),(352,127005875339414),(401,7896161326732369723446),(411,139654017433791),(423,1139528367697477686),(443,1135030266232471759),(473,1107986125325435030),(527,8486515701484524347494),(534,1761400),(546,1139537163924217958),(549,17114259603),(723,8120606761),(825,232759024547746369773009944598),(1023,1116993323036344440),(1033,139654017433777),(1036,66527433252917),(1054,786518),(1096,3416445),(1119,983124),(1128,3468402264857574031380),(1140,3416405),(1173,8120623157),(1312,118210252169382),(1345,12483698833),(1359,1026937271394050132),(1436,12987079838376689066064),(1495,14093884498193632993367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x384009c0d10e7d 0x114400587eb0642 0xb6c02e8431106e 0x1dfc21688451052) (w 0x2400280e30006 0x234401f86728017 0x1f441b83f908a2 0x21b413280f50572)) (q (w 0x64002842d108a 0x2c07180030efe 0x10b400988448017 0x144233401388a2) (w 0x41c077807f06ee 0x2a0c1d981290ffe 0x20c009825704ba 0xc8405a8431117e))) (q (q (w 0x2c3f5844b0b6e 0x17a4171875f0012 0x1234001877f01c6 0x74414800505b6) (w 0x1c2001c00d1052 0x111443440058b76 0x1f8403c87ee8013 0x20c405787de8017)) (q (w 0x4e00b883a801b 0x1dc1c580350041 0xcdc008802d001e 0x290408782c10b2a) (w 0x42c2158091012e 0x3e001807900d6 0xba008c5c10005 0x17404a4015885e)))) (q (q (q (w 0xc8a00cc003000e 0x5454f80191032 0x20f4017816b0826 0x10bc00940198006) (w 0x20f4017816b0032 0x9404740138006 0x6440980928033 0x34035800507be)) (q (w 0x5c02084a70646 0x4c00a892b0006 0x20f4017816b0826 0x10bc20f40058006) (w 0x20f4209802f000a 0x24ac00140058006 0x1f74040882c801b 0x4e2188413001a))) (q (q (w 0xc442380b1001d 0xc00680130016 0x1e00380028017 0x109c40e84310016) (w 0x10ac044400b8862 0x4e05385f0801f 0x17400ac01b0129 0x2c00b87ef105a)) (q (w 0xa00cc00d0006 0x1c00c401b8b8a 0x23a44488012800f 0x5c00a401388a2) (w 0x5602e80030016 0x1c8459c855f175d 0x4e00d80130daa 0x170407f85d103de))))) (q (q (q (w 0x541a787df0006 0x2c2638005000e 0x10ea003c019001a 0x16fc00387e1002a) (w 0x2c2638005091a 0xc007800d0006 0xc11c8010800f 0x22005c431000e)) (q (w 0x32c43540098196 0x36001800700ae 0x20cc05580130b81 0x2c0018007000a) (w 0x1600685d10bd2 0x14005c0cb0005 0x1600180070012 0x1c002800b1081))) (w 0xc2d38003001e 0x2 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h44 h56 h58 h59 h64 h76 h80 h81 h92 h96 h108 h120 h188
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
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
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4087,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1066 85),(R u121 Z2106 121),Z3210⟩,⟨Z285,Z1302,Z2399,Z3566⟩,⟨(R u76 Z543 76),(R u96 Z1542 96),Z2676,Z3832⟩,⟨Z906,Z1797,(R u121 Z2932 121),Z3980⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4106 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1112 85),(R u108 Z2205 108),Z3291⟩,⟨(R Z352 u69 69),Z1358,(R u57 Z2490 57),Z3632⟩,⟨Z645,(R u96 Z1586 96),(R u37 (R u21 Z2720 21) 37),Z3882⟩,⟨Z941,(R u37 Z1879 37),(R u121 Z2977 121),Z4018⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4126,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1170 85),(R u101 Z2304 101),Z3331⟩,⟨(R u65 Z449 65),(R (R Z1419 u12 12) u32 32),Z2591,Z3716⟩,⟨Z703,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2806,Z3917⟩,⟨Z980,(R u101 Z1936 101),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),Z4037⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4147,(R u76 Z176 76),(R u76 Z176 76)⟩,(R Z1231 u120 120),Z2372,Z3488⟩,⟨(R u76 Z499 76),Z1518,Z2643,Z3775⟩,⟨Z779,Z1732,(R u56 Z2866 56),Z3959⟩,⟨Z1016,(R u101 Z1997 101),(R u121 Z3143 121),Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4092,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1076,(R (R Z2140 u44 44) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨Z293,(R Z1312 u58 58),Z2429,Z3572⟩,⟨(R u76 Z547 76),Z1546,Z2683,Z3861⟩,⟨Z923,Z1810,(R u121 Z2936 121),Z3990⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4111 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1131 21),(R u108 (R u76 Z2256 76) 108),(R u96 Z3303 96)⟩,⟨(R Z401 u80 80),(R Z1367 u59 59),Z2547,Z3644⟩,⟨Z654,Z1591,(R u101 (R u85 Z2746 85) 101),Z3886⟩,⟨Z946,(R u101 Z1891 101),(R u121 Z2981 121),Z4023⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4133,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1188,Z2329,Z3341⟩,⟨Z469,(R u85 Z1478 85),Z2600,Z3722⟩,⟨(R Z723 u80 80),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u56 Z2814 56),Z3944⟩,⟨(R Z984 u81 81),(R u101 Z1940 101),(R u108 Z3090 108),Z4041⟩⟩,⟨⟨⟨Z180,Z4152,Z180,Z180⟩,(R u57 Z1251 57),Z2377,Z3508⟩,⟨Z505,(R Z1524 u32 32),Z2647,Z3782⟩,⟨(R (R Z798 u12 12) u32 32),Z1756,(R (R u56 Z2883 56) u64 64),Z3964⟩,⟨Z1027,Z2011,Z3158,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),Z2168,Z3247⟩,⟨Z331,(R Z1336 u92 92),(R (R Z2456 u44 44) u64 64),Z3578⟩,⟨Z555,Z1571,Z2693,Z3874⟩,⟨Z927,(R u108 Z1853 108),(R u121 Z2941 121),Z3999⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),(R u108 (R u76 Z2264 76) 108),Z3317⟩,⟨Z406,(R Z1390 u92 92),(R Z2565 u58 58),Z3668⟩,⟨(R Z666 u69 69),Z1597,(R u56 Z2766 56),Z3901⟩,⟨Z959,(R u101 Z1896 101),(R u121 Z3027 121),Z4027⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4138,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u56 Z1201 56),Z2341,Z3424⟩,⟨(R Z480 u12 12),(R u85 Z1487 85),(R Z2619 u59 59),Z3756⟩,⟨Z761,(R u37 (R u1 Z1677 1) 37),Z2851,(R Z3949 u36 36)⟩,⟨Z990,(R u37 Z1959 37),(R u57 Z3106 57),Z4045⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4160,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u121 Z1274 121),Z2382,Z3515⟩,⟨Z528,Z1532,(R u56 Z2652 56),Z3787⟩,⟨(R u21 (R u1 Z849 1) 21),Z1761,(R u57 Z2924 57),Z3970⟩,⟨(R Z1039 u92 92),Z2050,(R (R Z3181 u58 58) u64 64),(R Z4079 u36 36)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4102,Z35,Z35⟩,(R u85 Z1107 85),(R (R Z2193 u44 44) u59 59),Z3260⟩,⟨Z343,(R Z1340 u92 92),(R (R Z2461 u44 44) u64 64),Z3602⟩,⟨(R u108 (R u76 Z606 76) 108),(R u96 Z1582 96),(R Z2699 u120 120),Z3878⟩,⟨(R Z932 u81 81),(R u108 Z1862 108),(R u121 Z2945 121),Z4011⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4122,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1166 85),(R u108 (R u76 Z2269 76) 108),Z3322⟩,⟨(R u65 Z440 65),Z1396,Z2586,Z3710⟩,⟨Z671,(R u96 Z1634 96),Z2771,Z3909⟩,⟨Z970,Z1905,(R u121 Z3039 121),Z4032⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4142,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u96 Z1219 96),Z2348,Z3467⟩,⟨Z495,Z1496,Z2636,Z3761⟩,⟨(R Z772 u80 80),(R u101 (R u65 Z1703 65) 101),(R u56 Z2860 56),Z3954⟩,⟨Z1012,(R u101 Z1987 101),(R u57 Z3118 57),Z4051⟩⟩,⟨⟨⟨Z190,Z4167,Z190,Z190⟩,Z1288,Z2388,Z3524⟩,⟨(R Z533 u12 12),(R u96 Z1538 96),(R u56 Z2660 56),Z3826⟩,⟨Z898,Z1783,(R u57 Z2928 57),Z3974⟩,⟨(R u21 Z1053 21),(R u57 Z2067 57),Z3206,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4088,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1068 85),Z2112,Z3211⟩,⟨Z287,Z1305,Z2401,Z3568⟩,⟨(R u76 Z544 76),Z1543,Z2677,Z3833⟩,⟨Z920,Z1799,(R u121 Z2933 121),Z3981⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4107 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1128,Z2214,(R u96 Z3294 96)⟩,⟨Z353,(R Z1363 u59 59),Z2511,Z3635⟩,⟨Z647,(R u96 Z1587 96),(R u101 (R u85 Z2736 85) 101),Z3883⟩,⟨Z943,(R u37 (R Z1888 u5 5) 37),(R u121 Z2978 121),Z4020⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4128,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1171 85),(R u101 Z2311 101),Z3333⟩,⟨(R u65 Z450 65),(R u21 Z1449 21),Z2592,Z3718⟩,⟨(R Z718 u80 80),(R u96 (R Z1654 u92 92) 96),(R u56 Z2811 56),Z3940⟩,⟨Z981,(R u101 Z1937 101),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R Z4038 u36 36)⟩⟩,⟨⟨⟨Z177,Z4148,Z177,Z177⟩,Z1235,Z2374,Z3491⟩,⟨(R u76 Z501 76),Z1519,Z2644,Z3776⟩,⟨Z781,(R Z1735 u36 36),(R u56 Z2871 56),Z3960⟩,⟨Z1018,(R u101 Z1998 101),(R u121 Z3144 121),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4093,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1078 21),(R (R Z2141 u44 44) u58 58),(R Z3237 u59 59)⟩,⟨(R Z294 u69 69),(R Z1313 u58 58),Z2430,Z3574⟩,⟨(R u76 Z548 76),Z1553,Z2687,Z3866⟩,⟨Z924,Z1811,(R u121 Z2937 121),(R Z3993 u36 36)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4112 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1133 21),(R u108 (R u76 Z2258 76) 108),(R u96 Z3306 96)⟩,⟨(R Z403 u80 80),Z1381,Z2553,Z3645⟩,⟨Z656,Z1592,Z2753,Z3896⟩,⟨Z954,(R u101 Z1892 101),(R u121 Z2982 121),Z4024⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4134,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u56 Z1189 56),Z2330,Z3351⟩,⟨Z477,(R u85 Z1481 85),(R Z2615 u59 59),Z3724⟩,⟨Z724,Z1659,(R u56 Z2815 56),Z3945⟩,⟨(R Z985 u81 81),(R u101 Z1941 101),(R u108 Z3095 108),Z4042⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4153,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u121 Z1265 121),Z2378,Z3509⟩,⟨Z510,(R u96 Z1527 96),(R u56 Z2648 56),Z3783⟩,⟨(R u21 (R u1 Z836 1) 21),Z1757,(R (R u56 Z2884 56) u64 64),Z3965⟩,⟨Z1031,(R u56 Z2019 56),Z3167,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4099,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1104 85),Z2170,Z3252⟩,⟨Z332,(R Z1337 u92 92),(R (R Z2458 u44 44) u64 64),Z3579⟩,⟨Z564,Z1572,(R Z2694 u120 120),Z3875⟩,⟨Z929,(R u108 Z1855 108),(R u121 Z2942 121),Z4001⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4117,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),(R u108 (R u76 Z2265 76) 108),Z3318⟩,⟨(R u1 Z408 1),(R Z1391 u92 92),(R Z2567 u58 58),Z3670⟩,⟨(R Z668 u69 69),Z1598,(R u56 Z2767 56),Z3902⟩,⟨Z967,(R u101 Z1898 101),(R u121 Z3029 121),Z4028⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4139,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1213 96),Z2342,Z3430⟩,⟨(R u76 Z486 76),(R u85 Z1488 85),Z2624,Z3758⟩,⟨Z762,(R u37 (R u1 Z1678 1) 37),Z2852,Z3950⟩,⟨Z993,(R u37 Z1969 37),(R u57 Z3111 57),Z4047⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4161,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u121 Z1277 121),Z2383,Z3517⟩,⟨Z530,Z1533,(R u56 Z2654 56),Z3789⟩,⟨Z883,Z1763,(R u57 Z2925 57),Z3971⟩,⟨(R Z1040 u92 92),(R Z2058 u120 120),(R (R Z3184 u58 58) u64 64),(R Z4080 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4103 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1108 85),(R (R Z2194 u44 44) u59 59),Z3261⟩,⟨Z346,Z1341,(R u108 Z2473 108),Z3610⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u96 Z1583 96),(R u37 (R u21 Z2710 21) 37),Z3879⟩,⟨(R Z933 u81 81),(R u108 Z1864 108),(R u121 Z2973 121),Z4013⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4123,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1167 85),(R u108 Z2270 108),Z3325⟩,⟨(R u65 Z441 65),Z1398,Z2588,Z3712⟩,⟨Z674,(R u96 Z1636 96),Z2797,Z3910⟩,⟨Z971,(R u37 Z1910 37),(R u121 Z3040 121),Z4033⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4143,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1220,Z2361,Z3470⟩,⟨(R u76 Z496 76),Z1500,Z2639,Z3762⟩,⟨(R Z773 u80 80),(R u101 (R u65 Z1704 65) 101),(R u56 Z2862 56),Z3955⟩,⟨Z1013,(R u101 Z1988 101),(R u121 Z3132 121),Z4052⟩⟩,⟨⟨Z247,Z1294,Z2389,Z3533⟩,⟨(R u76 Z539 76),(R u96 Z1539 96),Z2662,Z3827⟩,⟨Z899,Z1784,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3975⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2080 57),Z3207,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4089,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1073 85),Z2117,(R (R Z3232 u59 59) u64 64)⟩,⟨Z288,(R Z1310 u58 58),Z2424,Z3569⟩,⟨(R u76 Z545 76),Z1544,Z2681,Z3835⟩,⟨Z921,Z1801,(R u121 Z2934 121),Z3983⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4108 u36 36),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,Z2222,(R u96 Z3297 96)⟩,⟨Z382,(R Z1364 u59 59),(R u121 Z2516 121),Z3637⟩,⟨Z648,(R u96 Z1588 96),(R u101 (R u85 Z2742 85) 101),Z3884⟩,⟨Z944,(R u101 Z1889 101),(R u121 Z2979 121),Z4021⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4130,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1180,(R u101 Z2317 101),Z3337⟩,⟨Z455,(R u21 Z1456 21),Z2593,Z3719⟩,⟨(R Z720 u80 80),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u56 Z2812 56),Z3941⟩,⟨Z982,(R u101 Z1938 101),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),Z4039⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4149,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u57 Z1239 57),Z2375,Z3501⟩,⟨Z502,Z1520,Z2645,Z3778⟩,⟨Z786,Z1750,(R (R u56 Z2880 56) u64 64),Z3961⟩,⟨Z1021,(R u101 Z1999 101),(R u121 Z3150 121),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4094,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1085 21),(R (R Z2143 u44 44) u58 58),Z3243⟩,⟨(R Z296 u69 69),Z1331,Z2435,Z3575⟩,⟨Z550,Z1566,Z2688,Z3868⟩,⟨Z925,Z1813,(R u121 Z2938 121),Z3995⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4113 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1140 21),(R u108 (R u76 Z2259 76) 108),(R u96 Z3309 96)⟩,⟨(R Z404 u80 80),(R Z1388 u92 92),(R Z2562 u58 58),Z3651⟩,⟨Z657,Z1595,(R u56 Z2764 56),Z3897⟩,⟨Z956,(R u101 Z1894 101),Z2998,Z4025⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4135,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1194,Z2335,Z3380⟩,⟨Z478,(R u85 Z1482 85),(R Z2616 u59 59),Z3735⟩,⟨Z725,(R u37 (R u1 Z1666 1) 37),Z2849,Z3947⟩,⟨(R Z988 u81 81),Z1957,(R Z3100 u92 92),Z4043⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4156,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u121 Z1268 121),Z2379,Z3510⟩,⟨Z512,(R u96 Z1529 96),Z2649,Z3784⟩,⟨(R u21 (R u1 Z842 1) 21),Z1758,(R (R u56 Z2885 56) u64 64),Z3968⟩,⟨(R Z1036 u92 92),(R u56 Z2025 56),(R (R Z3179 u58 58) u64 64),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1105 85),Z2188,Z3258⟩,⟨Z334,(R Z1338 u92 92),(R Z2459 u64 64),Z3587⟩,⟨(R u108 (R u76 Z595 76) 108),(R Z1577 u32 32),(R Z2695 u120 120),Z3876⟩,⟨(R Z930 u81 81),(R u108 Z1859 108),(R u121 Z2943 121),Z4003⟩⟩,⟨⟨⟨Z87,Z4119,Z87,Z87⟩,(R u85 Z1158 85),(R u108 (R u76 Z2267 76) 108),Z3319⟩,⟨(R u65 Z434 65),(R Z1392 u92 92),Z2580,Z3707⟩,⟨(R Z669 u69 69),Z1599,(R u56 Z2768 56),(R Z3906 u36 36)⟩,⟨Z968,(R u101 Z1901 101),(R u121 Z3036 121),Z4029⟩⟩,⟨⟨⟨Z139,Z4140,Z139,Z139⟩,Z1214,Z2345,Z3449⟩,⟨(R u76 Z488 76),(R u85 Z1490 85),Z2627,Z3759⟩,⟨Z765,(R u101 (R u65 Z1692 65) 101),(R Z2855 u120 120),Z3952⟩,⟨Z995,(R u37 Z1970 37),(R u57 Z3112 57),Z4048⟩⟩,⟨⟨⟨Z186,Z4165,Z186,Z186⟩,(R u121 Z1280 121),Z2385,Z3521⟩,⟨Z531,Z1536,Z2656,Z3791⟩,⟨Z894,Z1765,(R u57 Z2926 57),Z3972⟩,⟨(R Z1041 u92 92),(R Z2062 u120 120),Z3193,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4104 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1109 85),(R (R Z2195 u44 44) u59 59),Z3262⟩,⟨(R Z348 u69 69),Z1347,(R u108 Z2478 108),Z3613⟩,⟨Z618,(R u96 Z1584 96),(R u37 (R u21 Z2716 21) 37),Z3880⟩,⟨(R Z934 u81 81),Z1867,(R u121 Z2974 121),Z4015⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4124,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1168 85),Z2276,Z3327⟩,⟨(R u65 Z443 65),Z1403,Z2589,Z3713⟩,⟨Z683,(R u96 Z1641 96),(R Z2802 u120 120),Z3911⟩,⟨Z972,(R u37 Z1911 37),(R u121 Z3041 121),Z4034⟩⟩,⟨⟨⟨Z174,Z4145,Z174,Z174⟩,(R u96 Z1222 96),Z2365,Z3471⟩,⟨(R u76 Z497 76),Z1507,Z2641,Z3763⟩,⟨(R Z774 u80 80),Z1712,(R u56 Z2863 56),Z3956⟩,⟨Z1014,(R u101 Z1995 101),(R u121 Z3137 121),(R Z4053 u36 36)⟩⟩,⟨⟨(R Z270 u5 5),Z1299,Z2392,Z3563⟩,⟨(R u76 Z541 76),(R u96 Z1540 96),(R u56 Z2665 56),Z3829⟩,⟨Z901,Z1785,(R u121 Z2930 121),Z3976⟩,⟨(R u85 Z1060 85),(R u121 Z2100 121),Z3208,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4090,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2138 u44 44) u58 58),(R (R Z3234 u59 59) u64 64)⟩,⟨Z291,(R Z1311 u58 58),Z2428,Z3570⟩,⟨(R u76 Z546 76),Z1545,Z2682,Z3854⟩,⟨Z922,Z1808,(R u121 Z2935 121),Z3985⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4109 u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1130 21),(R u108 (R u76 Z2253 76) 108),(R u96 Z3300 96)⟩,⟨(R Z400 u80 80),(R Z1365 u59 59),Z2541,Z3641⟩,⟨Z650,(R u96 Z1589 96),(R u101 (R u85 Z2745 85) 101),Z3885⟩,⟨Z945,(R u101 Z1890 101),(R u121 Z2980 121),(R Z4022 u36 36)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4132,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,(R u101 Z2320 101),Z3339⟩,⟨Z459,(R u85 Z1475 85),Z2594,Z3721⟩,⟨(R Z721 u80 80),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u56 Z2813 56),Z3943⟩,⟨(R Z983 u81 81),(R u101 Z1939 101),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),Z4040⟩⟩,⟨⟨⟨Z179,Z4151,Z179,Z179⟩,(R u57 Z1248 57),Z2376,Z3506⟩,⟨Z504,(R Z1521 u32 32),Z2646,Z3780⟩,⟨Z792,Z1754,(R (R u56 Z2881 56) u64 64),Z3963⟩,⟨Z1022,(R u101 Z2000 101),Z3155,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4097,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1102,Z2152,Z3246⟩,⟨(R Z298 u69 69),(R Z1335 u92 92),Z2444,Z3577⟩,⟨Z554,Z1569,Z2689,Z3873⟩,⟨Z926,(R u108 Z1846 108),(R u121 Z2939 121),Z3997⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4115,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1144 21),(R u108 (R u76 Z2262 76) 108),(R Z3311 u120 120)⟩,⟨(R Z405 u80 80),(R Z1389 u92 92),(R Z2563 u58 58),Z3665⟩,⟨Z660,Z1596,(R u56 Z2765 56),Z3900⟩,⟨Z957,(R u101 Z1895 101),(R u121 Z3026 121),Z4026⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4136,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u56 Z1195 56),Z2340,Z3412⟩,⟨Z479,(R u85 Z1484 85),(R Z2618 u59 59),Z3737⟩,⟨Z750,(R u37 (R u1 Z1672 1) 37),Z2850,Z3948⟩,⟨Z989,Z1958,Z3105,Z4044⟩⟩,⟨⟨⟨Z183,Z4157,Z183,Z183⟩,(R u121 Z1271 121),Z2381,Z3512⟩,⟨Z525,(R u96 Z1530 96),Z2651,Z3786⟩,⟨(R u21 (R u1 Z847 1) 21),Z1760,(R u57 Z2923 57),(R Z3969 u36 36)⟩,⟨(R Z1037 u92 92),(R u56 Z2031 56),(R (R Z3180 u58 58) u64 64),Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4101,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1106 85),(R (R Z2191 u44 44) u59 59),Z3259⟩,⟨Z335,Z1339,(R (R Z2460 u44 44) u64 64),Z3598⟩,⟨(R u108 (R u76 Z600 76) 108),(R u96 Z1580 96),(R Z2696 u120 120),Z3877⟩,⟨(R Z931 u81 81),(R u108 Z1861 108),(R u121 Z2944 121),Z4006⟩⟩,⟨⟨⟨Z88,Z4121,Z88,Z88⟩,(R u85 Z1159 85),(R u108 (R u76 Z2268 76) 108),Z3321⟩,⟨(R u65 Z437 65),Z1393,Z2583,Z3708⟩,⟨(R Z670 u69 69),Z1605,Z2770,Z3907⟩,⟨Z969,(R u101 (R Z1904 u69 69) 101),(R u121 Z3038 121),Z4031⟩⟩,⟨⟨⟨Z141,Z4141,Z141,Z141⟩,(R u96 Z1216 96),Z2346,Z3458⟩,⟨Z491,(R u85 Z1493 85),Z2630,Z3760⟩,⟨(R Z771 u80 80),(R u101 (R u65 Z1698 65) 101),(R Z2856 u120 120),Z3953⟩,⟨Z1011,(R u101 Z1986 101),(R u57 Z3117 57),Z4049⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4166,(R u76 Z187 76),(R u76 Z187 76)⟩,(R Z1282 u81 81),Z2387,Z3522⟩,⟨Z532,(R u96 Z1537 96),(R u56 Z2658 56),Z3823⟩,⟨Z897,Z1782,(R u57 Z2927 57),Z3973⟩,⟨(R u21 Z1045 21),(R Z2063 u120 120),Z3198,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4105 u36 36),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1111 85),(R u108 Z2201 108),Z3263⟩,⟨(R Z349 u69 69),Z1349,Z2488,Z3620⟩,⟨(R Z643 u5 5),(R u96 Z1585 96),(R u37 (R u21 Z2719 21) 37),Z3881⟩,⟨Z936,(R u37 Z1873 37),(R u121 Z2976 121),Z4017⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4125,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1169 85),Z2299,Z3328⟩,⟨(R u65 Z447 65),Z1409,Z2590,Z3715⟩,⟨Z693,(R u96 Z1647 96),(R Z2803 u120 120),Z3915⟩,⟨Z979,(R u37 Z1913 37),Z3052,Z4036⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4146,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u96 Z1225 96),Z2369,Z3475⟩,⟨(R u76 Z498 76),Z1510,Z2642,Z3774⟩,⟨(R Z775 u80 80),Z1729,(R u56 Z2865 56),Z3958⟩,⟨Z1015,(R u101 Z1996 101),(R u121 Z3138 121),Z4054⟩⟩,⟨⟨Z284,Z1300,Z2394,Z3564⟩,⟨(R u76 Z542 76),(R u96 Z1541 96),Z2675,Z3830⟩,⟨Z903,(R Z1788 u36 36),(R u121 Z2931 121),Z3978⟩,⟨(R u85 Z1062 85),(R u121 Z2102 121),Z3209,Z4086⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
