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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 86871082516496) (lf 155655) (lf 155655)) (lf 89464347826477860678565896) (lf 14027448463) (lf 1007699)) (node (node (lf 95118293049477) (lf 116559507521576) (lf 95118293049477) (lf 95118293049477)) (lf 3959857203) (lf 136354475983060) (lf 208915598884972)) (node (node (lf 1237015) (lf 125358687682646) (lf 1237015) (lf 1237015)) (lf 16845856923) (lf 9371954918371161194702) (lf 3211553)) (node (lf 999903581552427150) (lf 117111747289221) (lf 7047274537) (lf 3408215))) (node (node (node (lf 78582687194285503361908741) (lf 10469269532) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1417261) (lf 6510223377) (lf 2056403)) (node (node (lf 927828394321764486) (lf 125356405981236) (lf 927828394321764486) (lf 927828394321764486)) (lf 11363446580124630417428) (lf 68725718605853) (lf 141304358953199)) (node (node (lf 12282159239) (lf 15772450916) (lf 12282159239) (lf 12282159239)) (lf 1564735) (lf 15504023779) (lf 3244331)) (node (lf 55528357404677) (lf 127007486173319) (lf 128108541542568) (lf 3228003))) (node (node (node (lf 4765048839) (lf 92369580261406) (lf 4765048839) (lf 4765048839)) (lf 4228259887) (lf 8043744303020015894674) (lf 17114800375)) (node (node (lf 1543675923) (lf 136351656640566) (lf 1543675923) (lf 1543675923)) (lf 11437233557518980268054) (lf 121510330736797) (lf 17249018081)) (node (node (lf 10404369013426501156891) (lf 139654620758136) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 17114325167) (lf 9003074083391570215076) (lf 3506487)) (node (lf 30239724216359) (lf 1925325) (lf 8389500973) (lf 3309933))) (node (node (node (lf 2751602697) (lf 12080021539) (lf 2751602697) (lf 2751602697)) (lf 1450033) (lf 1540282755446358038) (lf 17249018101)) (node (node (lf 46732801122309) (lf 16643981379) (lf 46732801122309) (lf 46732801122309)) (lf 66524279136309) (lf 52232909938719) (lf 3547567)) (node (lf 10537361557) (lf 581699) (lf 9076870068535266394310) (lf 3424585)) (node (lf 819750800968704134) (lf 13758931085) (lf 110621361574202983892762670) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 100065222246416) (lf 1597573) (lf 1597573)) (lf 128104447385737) (lf 16040845519) (lf 679987)) (node (node (lf 918828892453732493) (lf 126455112319016) (lf 918828892453732493) (lf 918828892453732493)) (lf 12282405043) (lf 104576584825608357357961242) (lf 16980599021)) (node (node (lf 30238650327047) (lf 136353804124246) (lf 30238650327047) (lf 30238650327047)) (lf 12550840477) (lf 12986944728738600452128) (lf 3227941)) (node (lf 53328528777233) (lf 1026932878448541828) (lf 8121032805) (lf 3539287))) (node (node (node (lf 11074117765) (lf 13087506460) (lf 11074117765) (lf 11074117765)) (lf 7315234853) (lf 123159329751184) (lf 1728691)) (node (node (lf 26940249612297) (lf 136351522422836) (lf 26940249612297) (lf 26940249612297)) (lf 12148170901) (lf 68725987057741) (lf 9445881521099734106302)) (node (node (lf 100615985488007) (lf 15435915366) (lf 100615985488007) (lf 100615985488007)) (lf 34638307647519) (lf 59930430971973) (lf 3178801)) (node (lf 95119098552453) (lf 5436399685) (lf 909419) (lf 3391845))) (node (node (node (lf 13355786375) (lf 13087522846) (lf 13355786375) (lf 13355786375)) (lf 7449600047) (lf 12544200348022960848916) (lf 17114783975)) (node (node (lf 10403111059) (lf 14228676692) (lf 10403111059) (lf 10403111059)) (lf 105015642841239) (lf 9298167940976408625308) (lf 3195139)) (node (lf 102814874558611) (lf 140200551866527) (lf 61029808365607) (lf 3359035)) (node (lf 56628540137479) (lf 1794243) (lf 139104127590605) (lf 3375473))) (node (node (node (lf 11342520455) (lf 14362001443) (lf 11342520455) (lf 11342520455)) (lf 3288703017) (lf 14967038103) (lf 8523849851)) (node (node (lf 12147925139) (lf 17046683715) (lf 12147925139) (lf 12147925139)) (lf 1405189058262908968) (lf 105785658223678075989245982) (lf 3408145)) (node (lf 34636831121431) (lf 1630403) (lf 9076870068535266164902) (lf 3195211)) (node (lf 26940786663461) (lf 8707854109071898083468) (lf 140203773255855) (lf 3441021)))) (node (node (node (node (lf 106662426886276) (lf 123154966773776) (lf 106662426886276) (lf 106662426886276)) (lf 1044931881915957384) (lf 663631) (lf 2007267)) (node (node (lf 87420906365063) (lf 138549740404776) (lf 87420906365063) (lf 87420906365063)) (lf 12282388627) (lf 14698569883) (lf 69826438225983)) (node (node (lf 10256632915856606773254) (lf 126458870415456) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 2072757) (lf 1585320401323032608) (lf 3375401)) (node (lf 417827) (lf 6912860231) (lf 8121032745) (lf 3318163))) (node (node (node (lf 13221798021) (lf 125354795368476) (lf 13221798021) (lf 13221798021)) (lf 1417381) (lf 6107603027) (lf 16712114389)) (node (node (lf 97316511015049) (lf 13087719478) (lf 97316511015049) (lf 97316511015049)) (lf 1499191) (lf 51132995575837) (lf 9408965512754617893054)) (node (node (lf 1237141) (lf 139653412798566) (lf 1237141) (lf 1237141)) (lf 11732696719070832476190) (lf 13134550210374361710628) (lf 3424565)) (node (lf 125905424130181) (lf 1477237857751449668) (lf 1958123) (lf 3539301))) (node (node (node (lf 11208417415) (lf 125354929586206) (lf 11208417415) (lf 11208417415)) (lf 16040468655) (lf 1531274456545656852) (lf 16577781943)) (node (node (lf 14161240211) (lf 15033983072) (lf 14161240211) (lf 14161240211)) (lf 135801968320663) (lf 53332690034719) (lf 3293443)) (node (lf 981886983818403986) (lf 140200551768223) (lf 13208337187768711561254) (lf 3350935)) (node (lf 127005338443943) (lf 7315529805) (lf 1957999) (lf 3482023))) (node (node (node (lf 11342585993) (lf 1925155) (lf 11342585993) (lf 11342585993)) (lf 97318524493969) (lf 16711868629) (lf 8523833403)) (node (node (lf 12147990677) (lf 125358553464916) (lf 12147990677) (lf 12147990677)) (lf 1564859) (lf 123710025097375) (lf 3178773)) (node (lf 34636696838159) (lf 5704884293) (lf 66527500755045) (lf 3359055)) (node (lf 26940786647049) (lf 7449747535) (lf 7449976881) (lf 3359103)))) (node (node (node (node (lf 4630585349) (lf 136349106503696) (lf 4630585349) (lf 4630585349)) (lf 1532077) (lf 6510223437) (lf 2023651)) (node (node (lf 113811198713999) (lf 13087703092) (lf 113811198713999) (lf 113811198713999)) (lf 29140480991253) (lf 68725987057755) (lf 1720444884026638398)) (node (node (lf 14429642899) (lf 138553498501216) (lf 14429642899) (lf 14429642899)) (lf 12148121757) (lf 17248821457) (lf 3506473)) (node (lf 29139809902597) (lf 56630687948871) (lf 128108608659625) (lf 3473761))) (node (node (node (lf 2617319431) (lf 136349911810076) (lf 2617319431) (lf 2617319431)) (lf 1941677) (lf 14698586323) (lf 16980549813)) (node (node (lf 936845489248256140) (lf 125356540198966) (lf 936845489248256140) (lf 936845489248256140)) (lf 34638307680279) (lf 121510733455517) (lf 17249067257)) (node (node (lf 1269787) (lf 16913358972) (lf 1269787) (lf 1269787)) (lf 12819292335) (lf 9003074085041039229124) (lf 3359031)) (node (lf 810742502202318980) (lf 12175328519692063703106) (lf 8389501029) (lf 3457383))) (node (node (node (lf 1122313) (lf 136350046027806) (lf 1122313) (lf 1122313)) (lf 12819226767) (lf 9003002017000365523092) (lf 8121024568)) (node (node (lf 46732801122323) (lf 15436636262) (lf 46732801122323) (lf 46732801122323)) (lf 1107986125593821334) (lf 69825498701903) (lf 3416479)) (node (lf 18143888187405) (lf 2105521) (lf 135805324288167) (lf 3211591)) (node (lf 100617059360903) (lf 14027432133) (lf 8523735119) (lf 3391859))) (node (node (node (lf 86321394720901) (lf 98967321215016) (lf 86321394720901) (lf 86321394720901)) (lf 11879653521) (lf 2040023) (lf 9372081034554964132026)) (node (node (lf 14295670933) (lf 136353669906516) (lf 14295670933) (lf 14295670933)) (lf 12819325107) (lf 140202699612319) (lf 3277083)) (node (lf 855771350710796430) (lf 6778560517) (lf 860263) (lf 3473749)) (node (lf 89464347826477860678582308) (lf 7449862223) (lf 13577299093589848621104) (lf 3473791))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9663963152) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 92919941079177) (lf 14966972615) (lf 1007667)) (node (node (lf 112710479093893) (lf 117659019165736) (lf 112710479093893) (lf 112710479093893)) (lf 3557187603) (lf 6376104027) (lf 208915598884956)) (node (node (lf 30238650327059) (lf 126458199326806) (lf 30238650327059) (lf 30238650327059)) (lf 1532085) (lf 8265145767599913156766) (lf 3293473)) (node (lf 18144022470673) (lf 125907840311429) (lf 8121032805) (lf 3424599))) (node (node (node (lf 10000343173) (lf 92369446043676) (lf 10000343173) (lf 10000343173)) (lf 3288703013) (lf 123709085573265) (lf 2056371)) (node (node (lf 927837190414786694) (lf 126455917625396) (lf 927837190414786694) (lf 927837190414786694)) (lf 1387137825643986964) (lf 53332555767885) (lf 141304358887647)) (node (node (lf 14429642887) (lf 136354743648356) (lf 14429642887) (lf 14429642887)) (lf 34638576148511) (lf 1053968771944571074) (lf 3260715)) (node (lf 55528894275589) (lf 127008023044231) (lf 136355080093864) (lf 3309923))) (node (node (node (lf 9597689991) (lf 98966650126366) (lf 9597689991) (lf 9597689991)) (lf 7449485359) (lf 1744981) (lf 16712130791)) (node (node (lf 1812127763) (lf 138550679928886) (lf 1812127763) (lf 1812127763)) (lf 11437260579666835849238) (lf 8265136760400524181660) (lf 1157564759124410592)) (node (node (lf 87421711769747) (lf 139654889193596) (lf 87421711769747) (lf 87421711769747)) (lf 17114325151) (lf 9003074085041038983332) (lf 3522871)) (node (lf 30239321546759) (lf 1695939) (lf 7315497005) (lf 3285391))) (node (node (node (lf 9740061023700435124228) (lf 12214255651) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 26941189333009) (lf 1540278906820018198) (lf 17249018089)) (node (node (lf 10182836931262867980292) (lf 16644595832) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 66524279136297) (lf 69825364418639) (lf 3383707)) (node (lf 14832345229) (lf 680003) (lf 9076870068535266394278) (lf 3457353)) (node (lf 1035923583082487942) (lf 15906611405) (lf 140203773452495) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 13087408144) (lf 1204359) (lf 1204359)) (lf 792726454291169416) (lf 14966972559) (lf 1666398938913718322)) (node (node (lf 918828892453707908) (lf 11275165736) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550840499) (lf 14967087323) (lf 17249050861)) (node (node (lf 47830836371463) (lf 138552827412566) (lf 47830836371463) (lf 47830836371463)) (lf 16980074677) (lf 1585320401457348640) (lf 3211559)) (node (lf 1297054836638056464) (lf 1026937276495052932) (lf 66527500738601) (lf 3391835))) (node (node (node (lf 13221601413) (lf 116558702215196) (lf 13221601413) (lf 13221601413)) (lf 11879686309) (lf 123159329734800) (lf 9224480056518695862450)) (node (node (lf 82209907429028706310520840) (lf 138550545711156) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 12148056213) (lf 53332555702301) (lf 9445881521099733975230)) (node (node (lf 118209782210711) (lf 15772467302) (lf 118209782210711) (lf 118209782210711)) (lf 69823216672815) (lf 59930162274341) (lf 3326257)) (node (lf 125905692598437) (lf 7047012421) (lf 876643) (lf 3424613))) (node (node (node (lf 10134610055) (lf 116558836432926) (lf 10134610055) (lf 10134610055)) (lf 11879702695) (lf 1531274456545771540) (lf 17114783959)) (node (node (lf 12013723795) (lf 14362001475) (lf 12013723795) (lf 12013723795)) (lf 100617327796375) (lf 1826911) (lf 3227907)) (node (lf 120407194820755) (lf 105015642808479) (lf 61029808136231) (lf 3391803)) (node (lf 88858040197222780681601030) (lf 1925339) (lf 139104127590573) (lf 3408241))) (node (node (node (lf 9731907717) (lf 15033172003) (lf 9731907717) (lf 9731907717)) (lf 3288670225) (lf 14430036119) (lf 8389615707)) (node (node (lf 14295408787) (lf 17047249022) (lf 14295408787) (lf 14295408787)) (lf 1531963) (lf 140202833862875) (lf 3522833)) (node (lf 52229017165847) (lf 1728707) (lf 9076870067985174806694) (lf 3244363)) (node (lf 22542605918217) (lf 1695823) (lf 1076488969238724782) (lf 3473789)))) (node (node (node (node (lf 1089541) (lf 125353990062096) (lf 1089541) (lf 1089541)) (lf 1044931881915941000) (lf 6510223439) (lf 2007251)) (node (node (lf 113809185431687) (lf 139649252048936) (lf 113809185431687) (lf 113809185431687)) (lf 12550824083) (lf 9224371956933029675162) (lf 1720444884832075870)) (node (node (lf 10256777031044682629126) (lf 15033262176) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1417373) (lf 15101321425) (lf 3408169)) (node (lf 811043) (lf 6912925767) (lf 860201) (lf 3375457))) (node (node (node (lf 7231862348606289805445) (lf 126454307012636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611185293) (lf 5704933395) (lf 16712114357)) (node (node (lf 792713258540826760) (lf 116560447045686) (lf 792713258540826760) (lf 792713258540826760)) (lf 31339772796967) (lf 68725718556701) (lf 141304359002361)) (node (node (lf 1237129) (lf 16643981419) (lf 1237129) (lf 1237129)) (lf 12819325111) (lf 13134568226422339960868) (lf 3473717)) (node (lf 125906229502117) (lf 1477237857080344584) (lf 1925347) (lf 3359079))) (node (node (node (lf 13355901063) (lf 126454441230366) (lf 13355901063) (lf 13355901063)) (lf 12819226791) (lf 14295916693) (lf 16577650871)) (node (node (lf 7748434236364146507923) (lf 15301640259) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 855784546461073558) (lf 53332690001999) (lf 3326211)) (node (lf 981886983952621714) (lf 1564849) (lf 13208364209916567142438) (lf 3547567)) (node (lf 100616656707719) (lf 6241755205) (lf 8523735143) (lf 3506545))) (node (node (node (lf 756683911430455428) (lf 16643981347) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879702673) (lf 1761493) (lf 17114833147)) (node (node (lf 14295474325) (lf 126458065109076) (lf 14295474325) (lf 14295474325)) (lf 1532083) (lf 140202833862815) (lf 3227925)) (node (lf 52231030431767) (lf 6778626117) (lf 7047274597) (lf 3375445)) (node (lf 31338833158153) (lf 6375989319) (lf 7449944145) (lf 3383707)))) (node (node (node (node (lf 2483200005) (lf 138548129792016) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 794705) (lf 2023635)) (node (node (lf 96217938911367) (lf 116560312827956) (lf 96217938911367) (lf 96217938911367)) (lf 31339638464533) (lf 53332555816989) (lf 14093884496544365527102)) (node (node (lf 10671546503) (lf 139653010145376) (lf 10671546503) (lf 10671546503)) (lf 16980025517) (lf 1859683) (lf 3522857)) (node (lf 55528894308389) (lf 56630687883271) (lf 136904835915945) (lf 3490145))) (node (node (node (lf 4764803079) (lf 138548935098396) (lf 4764803079) (lf 4764803079)) (lf 15906218125) (lf 14295916691) (lf 16443547861)) (node (node (lf 936845489248256136) (lf 126456051843126) (lf 936845489248256136) (lf 936845489248256136)) (lf 34638307581975) (lf 139103322218709) (lf 17249067233)) (node (node (lf 17044376608787) (lf 17046683755) (lf 17044376608787) (lf 17044376608787)) (lf 12819292319) (lf 9003074085041039229092) (lf 3408183)) (node (lf 1026915284316102788) (lf 1695949) (lf 7315693645) (lf 3506535))) (node (node (node (lf 2751537159) (lf 138549069316126) (lf 2751537159) (lf 2751537159)) (lf 16040583343) (lf 1761367) (lf 991288)) (node (node (lf 29139004465157) (lf 1925187) (lf 29139004465157) (lf 29139004465157)) (lf 1107989974220062870) (lf 53332689936415) (lf 3449251)) (node (lf 51129505521685) (lf 17181425840) (lf 128108608413863) (lf 3342663)) (node (lf 127005875364007) (lf 15906513101) (lf 8523735087) (lf 3252619))) (node (node (node (lf 112709673787525) (lf 100066832859176) (lf 112709673787525) (lf 112709673787525)) (lf 797232803100295312) (lf 1843413) (lf 2072701)) (node (node (lf 117108525670533) (lf 138552693194836) (lf 117108525670533) (lf 117108525670533)) (lf 12819325083) (lf 140202699579599) (lf 3326235)) (node (lf 999886538786652302) (lf 55531042021381) (lf 7047274537) (lf 3490133)) (node (lf 89464347790445215167578120) (lf 7449731087) (lf 1657385142991847472) (lf 3506559))))) (node (node (node (node (node (lf 1106053) (lf 92368640737296) (lf 1106053) (lf 1106053)) (lf 128104984289447) (lf 16040714439) (lf 811091)) (node (node (lf 774704907479523460) (lf 123156577386536) (lf 774704907479523460) (lf 774704907479523460)) (lf 3959873587) (lf 6241869851) (lf 1711436586065690716)) (node (node (lf 47830836371475) (lf 14362173526) (lf 47830836371475) (lf 47830836371475)) (lf 1532061) (lf 1843297) (lf 3326241)) (node (lf 53328528793629) (lf 125908377182341) (lf 860261) (lf 3473751))) (node (node (node (lf 11074084997) (lf 98966515908636) (lf 11074084997) (lf 11074084997)) (lf 7315267629) (lf 123709085556881) (lf 1859795)) (node (node (lf 927837191354310790) (lf 12080472116) (lf 927837191354310790) (lf 927837191354310790)) (lf 1387139475112755220) (lf 68725987057749) (lf 141304358887615)) (node (node (lf 14429905047) (lf 138553766936676) (lf 14429905047) (lf 14429905047)) (lf 69823216705591) (lf 1876069) (lf 3309867)) (node (lf 88255274378863047984037892) (lf 963883583311200390) (lf 136355080077480) (lf 3342691))) (node (node (node (lf 10134560903) (lf 100066161770526) (lf 10134560903) (lf 10134560903)) (lf 4228243495) (lf 51132995510293) (lf 16712130775)) (node (node (lf 82814444134824463330082835) (lf 139650191573046) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11437260579116744491030) (lf 9298167940976811344028) (lf 3162371)) (node (lf 102815008792731) (lf 105015911309471) (lf 1892455) (lf 3211577)) (node (lf 56628540153895) (lf 1794255) (lf 68726792429645) (lf 3309935))) (node (node (node (lf 9731907719) (lf 1597475) (lf 9731907719) (lf 9731907719)) (lf 3288719401) (lf 1540282755446259734) (lf 1153058410315284712)) (node (node (lf 10182981046450943836164) (lf 16912449603) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 66524279119913) (lf 69825364418591) (lf 3178761)) (node (lf 990878240020267148) (lf 811075) (lf 8781695141208057757862) (lf 3490121)) (node (lf 1035927981531652230) (lf 14832738445) (lf 140203773452463) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 116557896908816) (lf 1597575) (lf 1597575)) (lf 1044931881915957412) (lf 16040714383) (lf 2023669)) (node (node (lf 1171471) (lf 15771959336) (lf 1171471) (lf 1171471)) (lf 12148170899) (lf 14832853147) (lf 9445872513900345131228)) (node (node (lf 47832447049751) (lf 139652339056726) (lf 47832447049751) (lf 47832447049751)) (lf 1482925) (lf 12986944728738600452128) (lf 3227943)) (node (lf 303139) (lf 1630279) (lf 7047258153) (lf 3440987))) (node (node (node (lf 11074183301) (lf 117658213859356) (lf 11074183301) (lf 11074183301)) (lf 1450157) (lf 1728595) (lf 16980582645)) (node (node (lf 82209907429036952849072136) (lf 139650057355316) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16443154581) (lf 68725987057693) (lf 9445881521099197104318)) (node (node (lf 118209782145159) (lf 136354877866086) (lf 118209782145159) (lf 118209782145159)) (lf 69823216672799) (lf 13134568226422340206660) (lf 3375413)) (node (lf 99517145063557) (lf 4765294601) (lf 1007723) (lf 3457381))) (node (node (node (lf 11208351879) (lf 117658348077086) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 1531270608053633044) (lf 17114783927)) (node (node (lf 14161207443) (lf 14362894422) (lf 14161207443) (lf 14161207443)) (lf 105015642742935) (lf 53332690034775) (lf 3252619)) (node (lf 837756402579759250) (lf 140200551833775) (lf 13208364209916567371846) (lf 3211583)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 1067481769849749676) (lf 3441009))) (node (node (node (lf 92918464454789) (lf 15301640227) (lf 92918464454789) (lf 92918464454789)) (lf 11215841098488869093392) (lf 122609976533143) (lf 8389615675)) (node (node (lf 117110136283283) (lf 117661971955796) (lf 117110136283283) (lf 117110136283283)) (lf 8254906427) (lf 123710025195679) (lf 3391763)) (node (lf 52231030448159) (lf 1859779) (lf 1908841) (lf 3293515)) (node (lf 31339370061863) (lf 5436465223) (lf 1144045712696787118) (lf 3506557)))) (node (node (node (node (lf 1409359877) (lf 126453501706256) (lf 1409359877) (lf 1409359877)) (lf 10994736881380318609442) (lf 6510223437) (lf 2007219)) (node (node (lf 96217938927759) (lf 100067638165556) (lf 96217938927759) (lf 96217938927759)) (lf 837769598330101906) (lf 1810525) (lf 1720444884832075838)) (node (node (lf 10671546515) (lf 15772418144) (lf 10671546515) (lf 10671546515)) (lf 2072749) (lf 17248821471) (lf 3424553)) (node (lf 1351717) (lf 5839052807) (lf 8121032745) (lf 3408225))) (node (node (node (lf 1105927) (lf 10469859356) (lf 1105927) (lf 1105927)) (lf 15906218149) (lf 6107619411) (lf 16980549861)) (node (node (lf 936828446616682632) (lf 117659958689846) (lf 936828446616682632) (lf 936828446616682632)) (lf 34638441930775) (lf 123709890977949) (lf 17249067261)) (node (node (lf 1220745) (lf 16644923512) (lf 1220745) (lf 1220745)) (lf 12819325087) (lf 130307766132901) (lf 3506485)) (node (lf 125905692565637) (lf 1477237857751449608) (lf 2056427) (lf 3408231))) (node (node (node (lf 13356032135) (lf 10604077086) (lf 13356032135) (lf 13356032135)) (lf 11745419407) (lf 14295802005) (lf 2039929)) (node (node (lf 1220629) (lf 15302418532) (lf 1220629) (lf 1220629)) (lf 1107989974220161190) (lf 69825498701911) (lf 3350935)) (node (lf 1286173) (lf 2105535) (lf 131407277777123) (lf 3227973)) (node (lf 127005875314855) (lf 7315497029) (lf 7449927759) (lf 3539313))) (node (node (node (lf 1155085) (lf 16912449571) (lf 1155085) (lf 1155085)) (lf 11879686313) (lf 16711950551) (lf 17114816731)) (node (node (lf 12147925125) (lf 14227955796) (lf 12147925125) (lf 12147925125)) (lf 1532059) (lf 140202699612375) (lf 3211543)) (node (lf 87421577519247) (lf 6778691653) (lf 57731273498665) (lf 3391829)) (node (lf 31339370061833) (lf 7449731143) (lf 1657385143260479568) (lf 3408255)))) (node (node (node (node (lf 4630683653) (lf 139647641436176) (lf 4630683653) (lf 4630683653)) (lf 1925295) (lf 6510223377) (lf 2023603)) (node (node (lf 113810124955783) (lf 117659824472116) (lf 113810124955783) (lf 113810124955783)) (lf 1387139475112869924) (lf 68725718605909) (lf 141304358985967)) (node (node (lf 12282224791) (lf 126459138850916) (lf 12282224791) (lf 12282224791)) (lf 16980025501) (lf 6913040483) (lf 3162411)) (node (lf 55528088969221) (lf 98531217821735768159698950) (lf 136904835899561) (lf 3514795))) (node (node (node (lf 2617434119) (lf 139648446742556) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 14698602707) (lf 16443547829)) (node (node (lf 936845489248239752) (lf 12214689846) (lf 936845489248239752) (lf 936845489248239752)) (lf 11437260579666835947558) (lf 123709890863261) (lf 17249050873)) (node (node (lf 32437673631771) (lf 17047576702) (lf 32437673631771) (lf 32437673631771)) (lf 17114325175) (lf 8707908163813707907236) (lf 3424567)) (node (lf 1026919682631049348) (lf 1679555) (lf 7315693613) (lf 3539303))) (node (node (node (lf 1140924421) (lf 139648580960286) (lf 1140924421) (lf 1140924421)) (lf 16040452239) (lf 52232641372183) (lf 8121024568)) (node (node (lf 46731190509573) (lf 1597547) (lf 46731190509573) (lf 46731190509573)) (lf 9076653868811560468630) (lf 69825498701855) (lf 3482023)) (node (lf 10478164982626875818004) (lf 1597507) (lf 127008828350631) (lf 3375433)) (node (lf 127005338427527) (lf 14027432077) (lf 69826438291535) (lf 3449251))) (node (node (node (lf 95118293082253) (lf 11274838056) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 2040021) (lf 68727732019293)) (node (node (lf 117110136283269) (lf 139652204838996) (lf 117110136283269) (lf 117110136283269)) (lf 16845889723) (lf 140202699579551) (lf 3391773)) (node (lf 999903581552459926) (lf 97926681115943859833552900) (lf 8121032807) (lf 3539285)) (node (lf 89464347826474012186542088) (lf 100949364644900102929432590) (lf 1657384043480219696) (lf 3539327))))) (node (node (node (node (node (lf 1204357) (lf 98965710602256) (lf 1204357) (lf 1204357)) (lf 128104984289445) (lf 13893165199) (lf 811059)) (node (node (lf 918828891648401540) (lf 125355600674856) (lf 918828891648401540) (lf 918828891648401540)) (lf 3691405331) (lf 6376087635) (lf 208915598770268)) (node (node (lf 47832446984211) (lf 15772336214) (lf 47832446984211) (lf 47832446984211)) (lf 2072763) (lf 1585320401457348688) (lf 3178789)) (node (lf 53328528793617) (lf 954875284410613892) (lf 7047258153) (lf 3490135))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (lf 3020201997) (lf 123159329751244) (lf 1859763)) (node (node (lf 1187857) (lf 15772057652) (lf 1187857) (lf 1187857)) (lf 12148170917) (lf 53332555767837) (lf 9445881521099734106334)) (node (node (lf 118208171532435) (lf 139653278580836) (lf 118208171532435) (lf 118208171532435)) (lf 69823216705567) (lf 55531981545509) (lf 3326251)) (node (lf 99517413531813) (lf 1035941177349128326) (lf 893035) (lf 3375461))) (node (node (node (lf 11208302727) (lf 10603749406) (lf 11208302727) (lf 11208302727)) (lf 7449468967) (lf 1531274456545771588) (lf 16712130743)) (node (node (lf 10403094675) (lf 14227767363) (lf 10403094675) (lf 10403094675)) (lf 105015642841255) (lf 9298167940976811278492) (lf 3187075)) (node (lf 120407194837147) (lf 140200551866551) (lf 57731273482279) (lf 3326265)) (node (lf 56628540203047) (lf 1925327) (lf 110016824868412175078228012) (lf 3342703))) (node (node (node (lf 92918464454791) (lf 14227767331) (lf 92918464454791) (lf 92918464454791)) (lf 26941055115281) (lf 14967038151) (lf 2056315)) (node (node (lf 10537312403) (lf 16913031292) (lf 10537312403) (lf 10537312403)) (lf 1405189058262908980) (lf 105785658228184424664121374) (lf 3375377)) (node (lf 1302559) (lf 1614019) (lf 9076843046387410583718) (lf 3539273)) (node (lf 1384489) (lf 15906480269) (lf 131407143362735) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 117657408552976) (lf 1597587) (lf 1597587)) (lf 1044928033423917192) (lf 6510223439) (lf 2056437)) (node (node (lf 43432789811215) (lf 136350717116456) (lf 43432789811215) (lf 43432789811215)) (lf 12550856883) (lf 14967070875) (lf 2089087)) (node (node (lf 47832446984199) (lf 125359358771296) (lf 47832446984199) (lf 47832446984199)) (lf 1482909) (lf 1585320401457250336) (lf 3309863)) (node (lf 319523) (lf 5839118407) (lf 991337) (lf 3211615))) (node (node (node (lf 13221666949) (lf 123155772080156) (lf 13221666949) (lf 13221666949)) (lf 15906250925) (lf 5839167571) (lf 16712114405)) (node (node (lf 82209907429036952849055752) (lf 12214362166) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1098977826827436180) (lf 68725718556749) (lf 9445881518900173848766)) (node (node (lf 7896026205551422750854) (lf 138553901154406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 69823216607263) (lf 13134568226422340206628) (lf 3391797)) (node (lf 125906229469349) (lf 7047094341) (lf 1941739) (lf 3506533))) (node (node (node (lf 13355835527) (lf 123155906297886) (lf 13355835527) (lf 13355835527)) (lf 11879702671) (lf 12544200348022960848916) (lf 16577781975)) (node (node (lf 12013756563) (lf 15033172035) (lf 12013756563) (lf 12013756563)) (lf 135802505322647) (lf 69825498701915) (lf 3260675)) (node (lf 981886983952629915) (lf 140200551833759) (lf 13208364209916567371814) (lf 3309887)) (node (lf 100617059377319) (lf 1679437) (lf 1135037413930401964) (lf 3457393))) (node (node (node (lf 11342520453) (lf 15435874339) (lf 11342520453) (lf 11342520453)) (lf 11879702697) (lf 9076798001593970114710) (lf 8523833435)) (node (node (lf 10537312389) (lf 123159530176596) (lf 10537312389) (lf 10537312389)) (lf 11585104751532957909018) (lf 140202833862863) (lf 3522835)) (node (lf 34636696870935) (lf 1613893) (lf 7047274597) (lf 3342667)) (node (lf 31339370061861) (lf 6376005711) (lf 7449976913) (lf 3539325)))) (node (node (node (node (lf 2483101701) (lf 15771762704) (lf 2483101701) (lf 2483101701)) (lf 1433773) (lf 663629) (lf 2056439)) (node (node (lf 113810124972175) (lf 12080144436) (lf 113810124972175) (lf 113810124972175)) (lf 1482805) (lf 53332555817045) (lf 1720444884831944766)) (node (node (lf 12282159251) (lf 136354475212896) (lf 12282159251) (lf 12282159251)) (lf 2072733) (lf 17248821469) (lf 3457321)) (node (lf 29140078370853) (lf 6912794631) (lf 136904835916005) (lf 3440993))) (node (node (node (lf 1543577607) (lf 15771861020) (lf 1543577607) (lf 1543577607)) (lf 1417357) (lf 5839151123) (lf 16980549845)) (node (node (lf 7674638247921714299016) (lf 123157516910646) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 31339772698647) (lf 139103053766869) (lf 141304358969569)) (node (node (lf 10067542152) (lf 16912449643) (lf 10067542152) (lf 10067542152)) (lf 17114325179) (lf 128108474179749) (lf 3522869)) (node (lf 125906229436549) (lf 1477237857751433224) (lf 1941613) (lf 3424615))) (node (node (node (lf 7305658333200028598407) (lf 15771877406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452263) (lf 16443416725) (lf 991336)) (node (node (lf 46731190509587) (lf 15435874371) (lf 46731190509587) (lf 46731190509587)) (lf 1107989974220161174) (lf 53332690001951) (lf 3391749)) (node (lf 51129505521691) (lf 17248542897) (lf 131407277777063) (lf 3162439)) (node (lf 127004935774343) (lf 7315628109) (lf 7449927727) (lf 3359091))) (node (node (node (lf 15944059559941) (lf 17046683683) (lf 15944059559941) (lf 15944059559941)) (lf 11879686289) (lf 1843415) (lf 17114816699)) (node (node (lf 14295408773) (lf 15772319828) (lf 14295408773) (lf 14295408773)) (lf 2056379) (lf 122610245099679) (lf 3277079)) (node (lf 122606218076311) (lf 5704818693) (lf 8121032807) (lf 3424597)) (node (lf 57728186064937) (lf 5302181903) (lf 1657385143260479536) (lf 3441023)))) (node (node (node (node (lf 4630814725) (lf 86871887822876) (lf 4630814725) (lf 4630814725)) (lf 128655344124076) (lf 663569) (lf 2056419)) (node (node (lf 113811198828687) (lf 123157382692916) (lf 113811198828687) (lf 113811198828687)) (lf 1387139475112869908) (lf 51133398294557) (lf 141304358985951)) (node (node (lf 14429708439) (lf 15301697636) (lf 14429708439) (lf 14429708439)) (lf 1135009372759752860) (lf 106993846205060452603936802) (lf 3195179)) (node (lf 55528894341157) (lf 127008023109831) (lf 136355080093924) (lf 3539297))) (node (node (node (lf 4764917767) (lf 10603487262) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 14430134419) (lf 16443416757)) (node (node (lf 1204243) (lf 15772074038) (lf 1204243) (lf 1204243)) (lf 11437260579666835947542) (lf 139103053717709) (lf 17249050849)) (node (node (lf 10404368998033204142098) (lf 138555109113976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819226783) (lf 9003056068993060733092) (lf 3473719)) (node (lf 1368103) (lf 1794253) (lf 8389501005) (lf 3178861))) (node (node (node (lf 2751537157) (lf 11274616867) (lf 2751537157) (lf 2751537157)) (lf 8781505959783715618958) (lf 1540282755446358086) (lf 17249018103)) (node (node (lf 46732801187861) (lf 1925315) (lf 46732801187861) (lf 46732801187861)) (lf 31339772813353) (lf 69825364451415) (lf 3514795)) (node (lf 10478164982626875768844) (lf 565315) (lf 131407143297191) (lf 3408201)) (node (lf 127005875298439) (lf 15906480325) (lf 69826438291503) (lf 3187075))) (node (node (node (lf 112710479126669) (lf 13087604776) (lf 112710479126669) (lf 112710479126669)) (lf 3691421747) (lf 2040033) (lf 1711436586065690716)) (node (node (lf 7822230220957683957892) (lf 123159664394326) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550824091) (lf 140202699514015) (lf 3522845)) (node (lf 999903581552459918) (lf 125908377247941) (lf 66527500754985) (lf 3359063)) (node (lf 89464347826477860678582280) (lf 14966989007) (lf 1007715) (lf 85771570872336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117a4a2c39308bd 0xa4a3c39909a6 0x424a4c107021e 0xb6a4a5c06500d6) (w 0x1e5a169c2d30c3a 0xa2416b42db8fba 0x253e3348696929b 0x10bc2304951865a)) (q (w 0x19fc300844692a7 0x1b743f4877912ab 0x14cc3d587ad0db6 0x1b762dc83750b0a) (w 0xcde19b8341043d 0x1ea24abc6010d2d 0xf8404349598fce 0x256e3f9877e810f))) (q (q (w 0x257e232895d8eba 0x25424b0c7f30e71 0x1f9c3f2496389ba 0x19fc4b3c79512cb) (w 0x14f4308854292d3 0xcac0e082bc8a7b 0x1c1c39081a5042a 0x1b1436586c70d9a)) (q (w 0x97405145438006 0x187431385628e0f 0x25b62e9869492d7 0x25be0b282f502a5) (w 0x25c634b8603057d 0x1b6c36f87f70e82 0x11824b9c7830f0e 0x13ac1e649758c12)))) (q (q (q (w 0x9fc15f44eb89de 0x19cc3464977821a 0x112a4bdc63712f3 0x3d4008497d885e) (w 0x1fcc3f8497f81d2 0x1a5c4c1c7e31303 0x19a427289858d06 0x45408d8010930f)) (q (w 0x10bc08684629313 0x13944b984609317 0x1f2a4c6c42f021a 0x17d433f898f92ca) (w 0xa4414781509323 0x25e635989789327 0x26563198639127d 0x265e35e86c11231))) (q (q (w 0xcd619a833f043d 0x1bf24ccc51d0a99 0x1dca37ec7950fce 0x26763bf899b8fe6) (w 0x267e35c86bd1285 0x5e24d0c7e10ed1 0x1fcc3c949a38686 0x143c4d3c7f1134b)) (q (w 0x1b8c3eb860a9353 0x26b63ee87309357 0x25024d7c3430d55 0x26c64cf893f0d6a) (w 0x26ce3dc87d10f09 0xb4a4dac9610e59 0x181429849b7869e 0x19341a782d69373))))) (q (q (q (q (w 0x26f63f387749377 0x142422489bf8f2a 0x26943bf4449885e 0x1e6a4e1c45f1383) (w 0x1f743bb49c58f3a 0x27263008692938f 0x15c448749cb88be 0x273e3f987e2939b)) (q (w 0x87a088c6f50221 0x3e441546f5834e 0x9d410f49d1904a 0x1904322890c93a7) (w 0x27563f987c88c8b 0x275e319862d1155 0x276645480f911f1 0x276e316863711f1))) (q (q (w 0x1db24eec7930a1d 0xee44efc7250f22 0xfec4e549e1842a 0xd0c1ad43f787ee) (w 0x85436a872687f7 0x272e32682d68e4f 0x278e19d81d305a5 0x25424f2c2e10cb5)) (q (w 0x226a4f3c50d134e 0x27464e880f101e6 0x87a4f4c61505b1 0x1f9c39749eb8456) (w 0x27be471801093db 0x27c63bd879d0e69 0x1de24f9c44d0542 0x27de3d689f58fa2)))) (q (q (q (w 0x14424fcc531089a 0x73c16949fb937e 0xd1e1a3821e93fb 0x1dea4ffc9fb08a1) (w 0x1acc3324a018f3a 0x1fcc3d94a038c82 0x1a5a503c7a7140b 0x1c9410a4a098cde)) (q (w 0x27564ea87f09417 0x1a32506c1d70421 0x255c2304a0f8c2a 0x284e13782109423) (w 0x464424c8490021 0x212a50ac11f0246 0x4250bc8c91312 0x231450cc121022e))) (q (q (w 0x26b43f44a1b91d6 0x28763ee87e8935b 0x143250fc4ad0d05 0x260c3404a218312) (w 0x261633489849447 0x289607780e70021 0x1c4a513c6b911f9 0x289a514c72f0fce)) (q (w 0xf7c2e74a2b8d1e 0x28be2478500945b 0x28c60c081790806 0x1e0a519c609053d) (w 0x28de3fb8a358fba 0x1f743b04a3988be 0xed451ec7971477 0x290633986a6947f)))))) (q (q (q (q (q (w 0x1cf63fb87dd0e79 0x852521c697057a 0x1b2a522c327065e 0x8d42e74a478fb6) (w 0x84a524c5390a7e 0x292e2e7822f046a 0x87a526c6790c55 0x1f7438a431b8636)) (q (w 0xc2c18d4a4f8f9a 0xc523876a8637 0xbf433c4a478772 0x2946148862b05ae) (w 0x1ac24b4c9690a0d 0x1f943414a538c46 0x259c3414a558db2 0x1ce252cc51114af))) (q (q (w 0x1bd41574739934a 0x269613f829c8deb 0x14ba52dc7db0ed5 0xa241574a5d8bfe) (w 0x298626a845e94bf 0x298e3ba87e70ebd 0x9fc15e4a658762 0x29a64d3869694cf)) (q (w 0x34a369c6d50da5 0x8bc51646d5851a 0x6bc29d82130a7e 0x28b633a862a845f) (w 0x1ea422386050a59 0x18aa535c6d90eea 0x27142834a6d851e 0x1374538c7fb14df)))) (q (q (q (w 0x17bc3494a7392c6 0x1f8c3fb85070cfe 0x1e0c37186db0f26 0x29d622f86e38efe) (w 0x1d0453bc79d0f0d 0x29ee0cd81f894f3 0x19fa53ec28f043d 0x37c2254a7f8cd2)) (q (w 0x19a43414a81894e 0x13741968a429507 0x259c2884a438cd2 0x66c2c68530950b) (w 0x270e4e1850a950f 0x117a544c9bf0a15 0x106c2884a8b885e 0x2a3e52b850a951b))) (q (q (w 0x199430784670d4d 0x119e23386ae9523 0xb02549c677043d 0x1e743b24a9594f2) (w 0xd6c1898334952f 0x9d4182821e9533 0x2a76210850e9537 0x199254fc375088d)) (q (w 0x271c3f44aa18c66 0xdbc33f84511547 0x2a9629d853f0b6e 0x2a9e34186010895) (w 0x1b6c36f87e90ef6 0xa36fc7310e6a 0x112a366c6cd0d96 0x1fa430486db0eee))))) (q (q (q (q (w 0x1b6e36f8683053e 0x2404398c62f0a71 0x2982554c5b70b72 0x2aae217844b133a) (w 0x19fa556c3751141 0x29f416b4aaf87aa 0xc41c54ab183b6 0x2ad620e88069567)) (q (w 0x144416dc2db0e29 0xbf4315471583fe 0x1c6e370871a85fb 0x1b843a14ab783fe) (w 0x2aee0e8821e9573 0xed255ec5b91141 0x1cda55fc41b0b26 0x28f428846e18dc2))) (q (q (w 0x2b0636f829e8e6f 0x106c1ba8a6508a1 0xec2561c9270b0a 0x1c8410a4ac58836) (w 0x2b1e30382bc8e43 0x19fc564caa30895 0x2b362ff852c9597 0x87a567c76b0771)) (q (w 0xc2410f4ad18606 0xbdc37a43098632 0x1a0a18cc5b50c46 0x1f9422386f58c02) (w 0x1f3a569c6d90eea 0x2b563cc87cf8fa2 0xec256bc5110bfa 0x124a56cc3750b0a)))) (q (q (q (w 0x2b6e33a84f9028e 0x1d7a56ec031070d 0x1f443b14adf92b2 0x33e067829495c3) (w 0x14ea571c4270179 0x128c2234ae58b96 0x1b1c362800295cf 0x1b1e0a1817c8d8b)) (q (w 0x18bc4eb819b1249 0x20ec253844a95d3 0x1c5e3e8871695d7 0x1aa2576ca9508c5) (w 0x4042324aef867a 0x2a4e2da8a9295e3 0x2bce33a84f90d61 0x1aa2554c36f1551))) (q (q (w 0x10bc5304af58ce6 0x2be613f82c095ef 0x261a57dc3850a7d 0xd3c3584afd865a) (w 0x2c0630a82d695ff 0x2c0e0cd858d03f9 0x1f9414f86030d05 0x28c236cc6d90e5e)) (q (w 0x2704287472f8676 0x13544494b0588ca 0xd243584b079106 0x2ec03f84269613) (w 0x1af44554b0b8166 0x129c187883a961b 0x1fcc3c98507161f 0x267c26a8af70efe))))))) (q (q (q (q (q (q (w 0x242c1c6841b11f6 0x11f423c8b0d0d7a 0x275c2ad86430cca 0x2c460688440961b) (w 0x1992589c95d157d 0x129c5554b158d7a 0x24941b78a489557 0x164c3ae8ad90762)) (q (w 0x2bdc3bf87f30836 0x23ec4858891133e 0x2b1258bc6650d7a 0x2c663bf87f30eba) (w 0x250c1ba858d15ee 0x23ec4858891124a 0x1984316862f0d4e 0xeec2018b170c1e))) (q (q (w 0x1541b4838d074a 0x1ebc2994b1788f2 0x1ac05a4b1b8f3a 0x15742af8b16963b) (w 0x2c5e0ea86430ab6 0xe92555c0df1555 0x2c5c1e38b1f88f2 0x2c5e02a836908fa)) (q (w 0x2ec05983dd084d 0x2c8e3f987109643 0x2c524c6c32d1319 0x2c9e2ad8b258c86) (w 0xc429d82390b9d 0x2b644928a49070e 0x106c3bf87f30eba 0xe9448583bb15ee)))) (q (q (q (w 0xe3423e88fb08f2 0x2ca602a893906d2 0x10bc25389fb1501 0x156c594899e9657) (w 0x190c3328b270aba 0x28c442d4b278ab6 0x1aa45768101021a 0x224412a825305be)) (q (w 0x1541c681bf03c2 0x2ca648588c304fe 0xb141908a9b06b5 0x1dac3ed86cb1292) (w 0x125c25180e10772 0x2a04223844d1076 0x1fcc3ce87730e82 0x250c57b877f0f0e))) (q (q (w 0xdd41f584030d4e 0x6fc59481d1074a 0x1541b4838d0c86 0x21d430785050abe) (w 0x249449c893711ca 0x230c586827f0c5e 0x23ec485842f162e 0x11e4593862d0c62)) (q (w 0x1a1a54dcb270cc2 0x37c5604b0d8b72 0x2c9e02c83b4962f 0x1192594c6df0545) (w 0x2cb626e86690dc6 0x19fa597c185151d 0x101c3974b318b72 0x11e44268b33874a))))) (q (q (q (q (w 0x2cd6282805506d2 0x33c33c8b110c55 0xda4518817b05f6 0xe941e284071623) (w 0xda423c8907166f 0xa5c33d850500aa 0x11e44264b398886 0x132c26a8b351672)) (q (w 0x2a6c330855d0c86 0x2cf620183a49677 0xda423c884d1672 0x1b8c57b4b3980aa) (w 0x2ce2371c4a50cd2 0x190c59d86e3166a 0x2a6c330855d071a 0x212c23c8b32966b))) (q (q (w 0x141402a836908fa 0x212c23c8b369667 0x1541b4847d11ee 0x2c7a59bc2970a0a) (w 0x2cdc201805506d2 0x19ec2ae86431666 0x2c7e59a8a9b0cc2 0x51414ac2951499)) (q (w 0x12b4220817f1056 0xe9428383c5080e 0x1fdc4a783210836 0x1e0c3f987dd0f26) (w 0x23b426a84650efe 0x212c08e811f022a 0x19ec02a8369071a 0x18aa526c101052e)))) (q (q (q (w 0xbf2180c30105fe 0xa54180817f05f2 0x1b8a14ac1150882 0x47414a42f989aa) (w 0xf1420382f9109a 0x11f45268479074a 0x1541b4838d0c86 0xa5c54d867b0aba)) (q (w 0x2cf217ecb1f0cc2 0x11b602a836908da 0xf1c42b811f0749 0xda458f846d05fa) (w 0xf1c1d242fd80aa 0x9fc521446d86d2 0x22d437188b290af 0x293620d8a729487))) (q (q (w 0xb1408688ed094a 0xcb43fe87530e86 0x11f4521827f12a2 0x137454d838d037e) (w 0x16455f4a4385fa 0x1f7409b8761163f 0x4044158797144a 0x19a45968b2f0a0e)) (q (w 0x289620d84dd0dc6 0x291408082211561 0x1dfc4a784650642 0x1e4c3ce87f30ff6) (w 0x17043404b338f36 0xc9c3928215166b 0x1db44a78791065e 0x1f741dc87e30fee)))))) (q (q (q (q (q (w 0x1e0c25484990fe6 0x19a42328b2d0efe 0x1b8c43388c711ea 0x106c2874b2d89ba) (w 0x141a59bc4dd02d2 0x1dac1dc84a9082a 0x4c00186cb0fb6 0x10b421a8a510022)) (q (w 0x1fdc3ee878314c2 0x19a433d8b370d2e 0x219c46388f509ba 0x294608581050202) (w 0x10d41dc84a91449 0x1dfc3c88a610eda 0x1e4c59987f30e4a 0x219c4408b2d14a2))) (q (q (w 0xe3437188f5118e 0xbf426e8a9b0aba 0xf1423e81d508da 0x190c52183a507d6) (w 0x11b602a83690cc2 0x1d8433f8aa90761 0x1e5c3ce87dd0fda 0x106c2c985070f36)) (q (w 0x11b44768883094a 0xe3452181d508fa 0x2a6c334855d0ab6 0xbf623c82fd09ba) (w 0xa561b482951621 0x262c236c9c10a0d 0xa5442e46e389ae 0xe34462841b0dc6)))) (q (q (q (w 0x24f414b867b0a0a 0xa5648688fd094a 0x1b8e282811d0e5d 0x404392c059026d) (w 0x25f42328abf01aa 0x1f743ba877f0ec2 0x1e4c3cb87e70fe6 0x135c20d85070f2a)) (q (w 0x75444986e310ba 0xf142018407052a 0x11e4252890d074a 0x198417e847d11fa) (w 0x1541b4838d0c86 0x1e3a14aca9b0aba 0xbf627483b91342 0x28a274c6771611))) (q (q (w 0x50c0bd40a384aa 0xb1453c84628dc7 0xa5635c82948e5f 0x5423cdc47d1135) (w 0x26860c0817f022a 0x22b433484d514e9 0x226c252842f0d72 0xa5454d838d113a)) (q (w 0x141a14ac47d08f2 0x12943c98a258836 0x1fcc3bf8a8a9487 0xc3c0a84a439486) (w 0x454220830114a3 0x29d61aa817f0302 0x290c26a84d710ba 0xf14319847d071a))))) (q (q (q (q (w 0xda41d284070806 0x29d44264a4380aa 0x18cc1b488b514e6 0x29e61868ad094eb) (w 0x243420d8a7503b6 0xf1c23e855d1486 0xe942038403078a 0x11e41b48643052a)) (q (w 0x1ae454d84a500aa 0x29cc4d0884a9487 0x20ac0ed84ad1166 0xc3c1818355043e) (w 0x290c513841b061a 0xf141e3847d1536 0xa541d284070806 0xa5602a847906d2))) (q (q (w 0x212a521c0cd0881 0x19a42568b2f02fe 0x23b447e882b09aa 0x106c56c890094eb) (w 0x1f9c3af878115ee 0xe3433486830fca 0x37c5614aa9894a 0x129455488ad107a)) (q (w 0xbc417a8a751587 0x101c201838d060a 0x2b0e1c68ac294eb 0x12b4568c189151d) (w 0x2034584c4d50cd2 0x23b4588c8fd1056 0x8b410980711586 0x29d410f83130462)))) (q (q (q (w 0x12b44b44a75878e 0x135420d85b90cd2 0x23b447888fd1056 0x100c3538a749587) (w 0x183c3178479074a 0x784550847d0cca 0x156c02a83690c86 0x29d614a8a9b0abe)) (q (w 0x1b72554c4791551 0x22b449388930336 0x17da554c4a51552 0x2982599c69313aa) (w 0x1e9c3c1852f0c0a 0x1fc43fb87f30fba 0x474596884a966f 0x1a5c19082d70202))) (q (q (w 0x16340cd8669166e 0x23f444084d50b72 0x2aa444d88ed11e2 0xe941f584030d4e) (w 0x1854317863308f2 0x75423e86650c1e 0x1541b4838d0c86 0xa5454d855f0ab6)) (q (w 0x258c54c884a965b 0x1e0c4a4846492c7 0x1fdc59b87dd033a 0x1dac3ed86cb12c6) (w 0x219c4598ac30772 0x149434788f5118e 0x12a424c84d508b6 0x135433485b912d2)))))))) (q (q (q (q (q (q (q (w 0x14ea365c41b0b26 0x23c43178a4915ba 0xeec1f585cf0d96 0x19ec1b4838d074a) (w 0x1b2e23e805508b6 0x1b2c3b5c47911d9 0x2cf435746cb88fa 0x23f2233c36908ce)) (q (w 0x1b2e23e88810d96 0x199431786331551 0x94c23386cb0c86 0x87412581d100aa) (w 0xa545968a75042e 0x190c2ad855d0abe 0x11fc48d42959536 0x183c59e86a688cf))) (q (q (w 0x119c1b486651522 0x26d414f455d80aa 0x156c321855c8d97 0x246a2aec2950abe) (w 0x25262ae82950d82 0xdd43438aa3088d 0x26d652781fe92c7 0x1e9a527c4b3162d)) (q (w 0x1ae44a44a758fe6 0x47416b455d8aba 0x2a46303852e9293 0x25f454dcaa30d05) (w 0x1cba554c0df0966 0x29256ec32d021a 0x17fc34d4b1784aa 0x290c3154b2d8a9a)))) (q (q (q (w 0x16d41e585b311be 0x2cde302854c9487 0x9cc53c4b3988c6 0x12cc4be4b3b86b6) (w 0x2cfe20f83b4967b 0x2ea5a0c09f02fd 0x174c3494b43812a 0x2d1e259844a968b)) (q (w 0x1a4c5a4c9d50bf5 0xee44ef8a449697 0x29163ee87f693bf 0x190c2cb85210acd) (w 0x2d3e2f2821e969b 0x9445a8c22d04f5 0x298c1db4b5386b6 0x287650e87aa96ab))) (q (q (w 0x25025abc5330d02 0x2d6635d86830cd2 0x1dfa5adc4e51281 0x2d7e0fd8b5d9646) (w 0x2d864a9899d0895 0x2d8e188893914f1 0x2d961828313043d 0x1eca5b3c4f30d55)) (q (w 0x16e42a78681139e 0x2b2434149cf8a3a 0x2da633484b31593 0x2dae2a989b308c5) (w 0xb625b6c7e70f69 0x17b25b7c05300aa 0x2b7c1d94b71880a 0x2dd6302855096e7))))) (q (q (q (q (w 0x158a5bbc95d0765 0x1f743e64b798a42 0x2df63db85f716f7 0xc9419584df13c1) (w 0x1a4c1f783d10b82 0x1fdc2fd85f70d2a 0x1edc3f987dd0f92 0x19a40e285530f66)) (q (w 0x1f242fd43d18ba6 0x2df65be854e96ff 0x273e33485d3139d 0xe4c4be899d08c5) (w 0x16e45be4b81885e 0x25425bec51d0ba6 0x180c1624b8389ca 0x1f443fb873f0d36))) (q (q (w 0x2e163db87b90fba 0x1542503ca070a5d 0x1e1c303879d0f76 0xd6c19c8b648f0f) (w 0x118c3c3872e970f 0x1e1e18683348e5f 0x1d4c30387430589 0x2e0c5c287fd0a9e)) (q (w 0x1d0e196810d09ca 0x113c5c2caa30d09 0x1eae3ee87aa9713 0x14b25c5ca1d0a5d) (w 0x29143db4b8d93ee 0x1fc64cd87f0948b 0x117a4cdc6691695 0x1f443dc4b4b8f0a)))) (q (q (q (w 0x2db65b687748f73 0x10bc5c7caad0899 0x1ece59187b29723 0xb5c125812103c5) (w 0xb7c4564b2385aa 0x1e0c2304b93918a 0x12cc4c34b958fba 0x2e663fd8698972f)) (q (w 0x1fda5cdc5b90d01 0xe342b54b95972a 0xb525cfc5d1173b 0x2e8619e86a90aae) (w 0x2d5e1ba85b916ad 0x1dee2dc8b1b0ef5 0x2c6e10f8277170d 0x2e8e0df810105b1))) (q (q (w 0x1d823d6c7d10f59 0xedc2fe8b7b96f6 0xeda5d2c061083e 0x1ea43b0853303e6) (w 0x1f2c3e687e70fba 0x92c1ad41f38bfa 0xc3453c83350ec3 0x9cc04a825e974f)) (q (w 0xc3453c8ba7066a 0x2cec1a08a789753 0x2eb60ed82d49757 0xb5251bca3712a5) (w 0x2e925d7c64d067a 0x164432b4bb18b72 0x2e0c3f8844a9767 0x242442c84b3085e)))))) (q (q (q (q (q (w 0x25044ec88391182 0x6043f8c0d5127e 0x1340ec84770a2a 0x2ecc49a89ef14f2) (w 0xc3c18882970d76 0x195a5dac0e901ea 0x22fc0ef892b0afe 0x237c49a897f05c6)) (q (w 0x2ed41ad824b14f2 0x18ac35d8678976b 0x22c412582d106b6 0xdb41e482e314f2) (w 0x25fc4f788df06d6 0x3a41548bb500a2 0xaa6181831101ea 0x1a44157827d0589))) (q (q (w 0x7ec4a985fb032a 0x1cec38987810f96 0x18420f87e50fce 0x2ec259881916b2) (w 0x146447c89090b26 0x40423d84770266 0x20e4188893f037e 0x29e412a824b061e)) (q (w 0xb4635d8941126a 0x6042598afd10b1 0x11dc28a88f91212 0xc4449f82d108f6) (w 0x250412a830f1072 0x29e4125835b0d76 0x1ecc2a942d1926a 0x164484839303f6)))) (q (q (q (w 0x6dc50c813708ee 0x15ec4e785d31246 0x76c157892d032a 0x250416888c10512) (w 0x29e4125835b0d76 0x2ecc49a88e3127e 0xaa60df83110552 0x94c168c93514f1)) (q (w 0x237e2e988f28f67 0xaa61548bb30f65 0x11dc3d9cbb31211 0x10bc5d988f8976b) (w 0xb425dac47b176a 0x1dfa168cbb30672 0xdd4231853114ea 0x248c53ac51d0726))) (q (q (w 0x24b44f78581036e 0xabc0ca8bb311f2 0x4040908131022e 0x2ed423d82d105a6) (w 0x29e2168c2a90512 0xb5416c83391486 0xaa414482d10ca2 0x24fa168c47708f6)) (q (w 0x250442c8839172e 0xcdc19a8bb311f2 0xb8c45f4a438642 0x9344f54b97926a) (w 0x139451b8b8293d7 0x2d1c41c4a37821a 0x159a5dbc0d501e2 0xc4449f4bb98092))))) (q (q (q (q (w 0xc441878a429777 0x2e5c23d8a43861a 0x1240298136977b 0x187c277856b074a) (w 0x11dc32486a90d5e 0x147c159860a977f 0x1e440ca87a303f6 0xc29086d10a82)) (q (w 0xdd41ca85b71246 0xedc1da85fd06de 0x1c4c3af87cb0fae 0x1f943f187e70fe6) (w 0x2da434180d701ba 0x107c5df89410cd2 0x24fc41c84b30b26 0xc3c53c825100c2))) (q (q (w 0x2cec1ad88190622 0x238c4998545176a 0x11ec47c887311c2 0x2b40ac80aa8567) (w 0x25440c8061083e 0xea423140ab811a 0x6042e881010bf6 0x1ddc22380ab04be)) (q (w 0x1f7437487810f96 0x2d643f287e90fce 0x29e441c84b316d2 0x28dc42c8359061e) (w 0x145449f89410b26 0x2ed415986bf0d76 0x602055c47b11f2 0x1aec28a87f10136)))) (q (q (q (w 0xa5c1ad831114f2 0x25fc09880f108ee 0x132c0c0415991c6 0x262c54588590567) (w 0xed43b187d10f0a 0x18420f838d0b26 0x9cc127881900ae 0x4d44bf815914f2)) (q (w 0x23e446080ab0262 0x2ef45cb847b11c6 0x2ae5d982a905a2 0x14741b7853f1245) (w 0x154422381950a36 0x1c643dd877903f6 0x1d943b1879d0fa2 0x168c030841f076a))) (q (q (w 0x20e413984b31032 0xc441878a79127e 0x566496858103ce 0x1aec49f83d11281) (w 0x21cc47089330d7e 0x5660ac835a83f7 0x1cbc086878710b1 0x7140fd81590642)) (q (w 0x24b446083930b02 0x2e5c0558bb311f2 0x1ecc5da847b05a2 0x56623f80ab88ee) (w 0x7ee33f898f0bf9 0x29e4154c3591685 0x2b2c259883885a3 0x111a374c0d501e2))))))) (q (q (q (q (q (q (w 0x20e42598765970a 0x4cc4a580d30286 0x2e9440c86e905a2 0x248c42c85b906ea) (w 0x185431e842f146e 0x146447c89090c26 0x2e5c23d84770156 0x250433488c111c6)) (q (w 0x2ecc2c986bb08fe 0x1ba620f83b68c27 0x1dde5d385a50acd 0x24b44a085e50d4d) (w 0x254c1c984cb09ca 0x1dd43f387811316 0x29e441c84b3088e 0x21643bac42f061e))) (q (q (w 0x248c1ba88e31312 0x2ec440c47878202 0x4bc18683351676 0x23043c38007000a) (w 0xdd42c684771212 0x1e1e23d88f91246 0x4da3cec0610dd1 0x183c31e8787055a)) (q (w 0x184c5cb80ab0c1a 0x189c15742ad88fe 0x94435447878c22 0x1f4619b87b386b6) (w 0x7ea369c6d30005 0x2da44a047d78cd2 0x216408687748fcb 0xe3449183750eee)))) (q (q (q (w 0x111a3bac393125a 0x12cc3b1c76313ea 0xc3c3ba88390766 0x16344918375085e) (w 0x183c308863d1246 0x2ac47c89090c1a 0xab402c847b08ee 0x11fc5cb81e71182)) (q (w 0x1841db42ad8c26 0x1dd62c586568c27 0x230a156cbb30559 0x56431c899505c6) (w 0x1d8416a4159855a 0xa2453c82ad8672 0x12743b24639926a 0x7cc20884170772))) (q (q (w 0x1aec4a085b90cd2 0x248c2c683750c72 0x2424306863d085e 0x11ec23b80ab11f2) (w 0xb9c3a287e10ed2 0x11fc14b893311c2 0x2bba055c1590562 0x2aa0acc60f0c1a)) (q (w 0x77c16c40ab9766 0x2ac5d98bba83e7 0xce453c40ab88fe 0x1f2c2fa463986b6) (w 0xee43f385d90822 0x14cc257849d0f52 0x1dde1ba85b90dba 0x286415780290179))))) (q (q (q (q (w 0x1ea614481310266 0xe4c42c810b16d5 0x24b40c080030ba6 0x76c12a80bf01ba) (w 0x29e44a58b6905a6 0xc3c09b883906aa 0x21cc47088e3126a 0x2da441c47f1885e)) (q (w 0x1ea43f880d501e2 0x24cc3bb89230c7a 0x18e421788e111c6 0x9ac40c8bbb126a) (w 0x1aec28c85151282 0x24d447c89090c72 0x1b2423f847b08ee 0xb9c3a287e10ed2))) (q (q (w 0x7dc0f78261052e 0x7b615880ab03da 0x7b2173c26b1019 0x7b605581f70cae) (w 0x1cba31cc5d30e85 0x28dc42c47438726 0x24d4521835a8e8b 0xb4609982d08eef)) (q (w 0x29e43d4c0950301 0x216440c82d106aa 0x24fc4a08a3704d6 0x1afc35d85190a2a) (w 0x230447c89090eee 0x11fc23d8477126a 0x195c0f680ab04c2 0xd1a055c0ab03ee)))) (q (q (q (w 0x12cc34141ed869a 0x18f40db82ae83ef 0xd1e12b82d485a3 0x1934339834d0d52) (w 0x253412982d88eef 0x2dec1da47f18512 0x252e20f85d30bf6 0x25324bfc51d0a9d)) (q (w 0x8c415749898ca2 0x1c002812e93eb 0x290e12a8180825f 0xb4a577c34b05a6) (w 0x7b44a64b438496 0xe4c28e855096f7 0x1ec58b8b1c970b 0xb5435584eb09de))) (q (q (w 0x19345bd4b1d8c9a 0xcf4326894c96f7 0x174c1c98b6a972f 0xa243bb831a974b) (w 0x2e9e54986a88eef 0xb525d8c33506b5 0x291434c4bb580a2 0x29161c985d30aa6)) (q (w 0x1eda3bdc77b0899 0x10bc5b447b78fba 0x2efe1288a92977b 0x2f0618a8307043d) (w 0xe4c5e1c56b1259 0x1fcc3ae83b5071a 0x1644a9841f0efe 0x6541b78032978b)))))) (q (q (q (q (q (w 0x2bc15183b700ea 0x1fcc373872d0eba 0x254c030841f0efe 0x20640c18bc50262) (w 0xb2c130825104e6 0x37c1ad827d0c4e 0x2f0441c8339055a 0x40449a893f062e)) (q (w 0x2ac45488e31432 0x2ecc08e885909ca 0x2be06f8b4680eb 0x1b9e10b821b063d) (w 0x10bc4a9899d015d 0x174c1c68bc2978b 0x107c0308693076a 0x9cc15688190c4e))) (q (q (w 0x1d743fb82510496 0x1fcc3ee8b8716ca 0x2f143bf87831072 0x24d403a866912a6) (w 0x139408080ab1152 0x1d65d9811d10b2 0x9442b1857b1259 0xab41ad86270596)) (q (w 0x24fa5e1c56d0672 0x2d945e08839178a 0x22a449a80751786 0x216427281010156) (w 0x2bd203acbb3023a 0x1aa25e1cbc104a2 0xab41288bc58c46 0x13aa5e3c33d06b6)))) (q (q (q (w 0xa3c58e86ab084a 0x2f1c10f8a9304f6 0x250419e835b045a 0x47449a81e700ea) (w 0x2ecc4718a190242 0x17042ec89de80eb 0x253c34984af093a 0x1f8c3fb8b590d02)) (q (w 0x1dfc3c187f30fba 0x19a443988e11266 0x1aec4a086bf127e 0x10bc080846109d7) (w 0x216435d894109ca 0x1d65d98075023a 0xcf45e38b5106b5 0x277e23d88f891c7))) (q (q (w 0xd6a03acbb300ea 0xc7a50cc3391686 0x23e258ec22d051e 0x24fc334847b1552) (w 0x24d45b28bc11072 0x2ac45480751432 0x10bc5b04b439766 0x2d86290892296a3)) (q (w 0xb5c5b28bc11639 0x2d0c4a0833d06b6 0x2ecc05589351432 0xe4c4964b1d80ea) (w 0x13ac16981db08be 0x10bc49a835516ca 0x13ae35d894109ca 0x2d925a1c47b11f2))))) (q (q (q (q (w 0xcec0c082d304aa 0x2aa441c8b4310b2 0x19a423d851511f2 0x1afc35d893f1282) (w 0x22a449a8075163a 0x2cfa03acbb30156 0x9cc40c8b1d80c2 0x20e4057893e967f)) (q (w 0x1dcc59f8b651782 0xd6c3bf87f30eba 0x24d408082cf08c6 0x194449683930b02) (w 0xcec16942cf885e 0x2cfe3348aa88eff 0x2d945e08839127e 0x25041678a19126a))) (q (q (w 0x1fdc34942cf8c9a 0x21643c184e50fba 0x1e0e080811d08c6 0x2d941698a4310b1) (w 0x1e0c49a835509d6 0x19a42e98aa91072 0xb3c35f8515127e 0x11ec47c8393085e)) (q (w 0x19343288941125a 0x2ecc05588a900ea 0x1d423b890880eb 0x288c4a740759766) (w 0x13ae33485b9059f 0x225203ac47f00e9 0x23023c1c8a905c6 0x1e0c3eec2e505be)))) (q (q (q (w 0x2ac03a847f0f07 0xee452d875480eb 0xa2408e89ba8157 0x216c08688c29447) (w 0x296e30f85409487 0x2a4c10f83490d55 0x1ab430b86ae9687 0x214c08688ba8d5b)) (q (w 0x2f1e1ba89248d5f 0x6ea5e4c4e5129d 0x1c1a5e5c0290466 0xac0434707881a) (w 0x2c5e0268b16810f 0x19e2051c04d0145 0x16c42f546798b6a 0xe9e1b483a68bd7))) (q (q (w 0xe92291c36d0a45 0xdac22043a586d2 0xe1e1b383868883 0xe2a1c4c3670711) (w 0x16c42f6438b86ce 0x17362d785cc8bdb 0x25322e7c5af0b9d 0xd9c5594bcd8c8e)) (q (w 0x2ba63168ae89567 0x33a52fc63314bd 0x191c55040cf85fe 0x2dc62d88b7085ff) (w 0x72a2e3c5a70b8d 0x63c0e641cb831e 0xdf61af837c839b 0x17821cec3610739))))))))) (q (q (q (q (q (q (q (q (w 0x16ac28f45e18b52 0x6960c681a48a3f 0x2b92094c12913c5 0x191c4a449e38c6a) (w 0x2b9631d8afa9293 0x2e1257dc6471601 0x19445584b018ae6 0xc6630783189563)) (q (w 0x2df2525c5af1495 0x15bc4e74b7d8ade 0xfde27183f6939f 0x2d62597c4ad165d) (w 0x16145ab4b598d82 0x2e161ac8bc296af 0x29125d0c64d1741 0x15e45d24a458af2))) (q (q (w 0x8be319822e974b 0xf424a5c5791295 0x6342a143d18af6 0x1b4636880028a87) (w 0xa364c6c90005 0x1b5c01040038d9e 0x1b3e37680c48043 0x852062c6ef0189)) (q (w 0x1c7c10a46d78e3a 0x85639182148ddb 0xbba377c74905dd 0x1da41dc42ef8e96) (w 0x1c7e3b683b88e3b 0xff21dcc76f0771 0x1e2c24443fd8ee2 0x12263c684888e47)))) (q (q (q (w 0x147a3a4c7a10a3d 0x1e8c28f474b8f4a 0x182e3ec860a8a3f 0xff2377c7f30ddd) (w 0x1f9c01043fd8fe6 0x1b3e3f386ce8043 0x1c8a177c7e705dd 0x1f9c30547238fce)) (q (w 0x1bfe3a986fe8c17 0x312375c7530dd5 0x1f7c3ab40c58ea6 0x1b5e3ef86d68ea7) (w 0x1bb2364c7e10d91 0x1f8438e46ed8fc2 0x1bce3ed86f28e3b 0x1c32384c7db0e11))) (q (q (w 0x1f6c3aa470d8fb6 0x1d263ed87488eab 0x852001c7c30005 0x1e4438142158f86) (w 0x1b463c886d08e07 0x1bea38fc7910e3d 0x1d4438246fb8ea2 0x1cae3a8872a8e0b)) (q (w 0x423a3c7510e8d 0xdac00843c38786 0xd9e1b3801086d7 0x423a8c8650021) (w 0xd74008475791ba 0xda61b4801086bb 0x421b6c36d0021 0xf2400843bd877a))))) (q (q (q (q (w 0x1da643f80108793 0x423b6c8d50021 0x239c008476f9192 0x1e2e47580108ee3) (w 0x423c6c8cd0021 0x236400847919162 0x1e8e46880108f43 0x423d2c8990021)) (q (w 0x20a400847c39016 0x3e00783cc8023 0xf32004c0090799 0x64c3a5400d801a) (w 0x147e0c9851e879b 0xb4a3a4c1930e91 0x15f432b474b9562 0x1f6e1a98b848fb3))) (q (q (w 0x29d2117c59d045d 0x66c29947df8ae6 0x27d401281ba8fc3 0x3c4f747e7855e) (w 0x1fce49a8009001a 0x202e090811706cd 0x20a6090811713dd 0x1b843d58a910539)) (q (w 0x16e434087ef0fd2 0x159a432c19b0b0e 0x22660ea887f8ca2 0x1ff4458cab9057d) (w 0x173611c85cc9193 0x2e0c3fa89651735 0x8ac0de48cd8cd2 0xb8432c48d1841e)))) (q (q (q (w 0x6bc14682ae8cb3 0x23660f689ca91ab 0x1b3246ec3931145 0x11842328437072a) (w 0x23ae2e988a291cf 0xaba53ac375124d 0x2e161448ab1835a 0x249a5e1c5831171)) (q (w 0x160c4924bcf8b12 0x17362e6868c97a3 0x2f4e13f86cb12ed 0x2f5609081170ed1) (w 0x2f5e09081170f49 0x2efa5ecc58f0cad 0x2f6e3568bbf845a 0x1eb42974bdd8d56))) (q (q (w 0x219414e85ff0e66 0x2f7e2dc819b0b0e 0x2f043ed834106b5 0x2f8619c835a8fb7) (w 0x12542864be384e6 0x21943018bde97cb 0x14bc2ff867e90cb 0x291a5efc95912ca)) (q (w 0xeda523c4330862 0x1cdc1db4be78836 0x1b6c3018ac08e6f 0x2b0633986aa8db7) (w 0x9de13b8273043d 0xee25f4c4cf1411 0x4fa5f5c4130832 0x7144bf40c38186)))))) (q (q (q (q (q (w 0x174426586a6827f 0x17ec348850e92ff 0x63c0c681f897db 0x24d413b881897df) (w 0x1e7c3ea8bec97e3 0x1c7c3e085c697db 0x128c26c83b88f83 0x2fae5f585110a1e)) (q (w 0xb5a5f9c287057d 0x3542264bf58676 0x161c4914bf7937a 0x133c2854bf98b22) (w 0x192c5604bfb892e 0x23141a1884497fb 0xcec19e885c97ff 0x255c2254bff97fe))) (q (q (w 0x1e543c989bd1302 0x13d43f94c018a16 0x2fae5fd8bea9807 0x2fee4f780910301) (w 0x1ad427e834317f9 0x30160e2855097fb 0x301e19684dd0d31 0x2b02604c1c30581)) (q (w 0x16dc2fa4c0b8d6a 0x303e2e9854c981b 0x144203ec07d0165 0xc9c34b4c118832) (w 0x169c2d485f49827 0x64c297886c982b 0x26044b84c17831a 0x25c63cf87931572)))) (q (q (q (w 0x239460cc5b90a59 0x306e1af836511a6 0x23c460ec6691735 0x19b43414c1f91f6) (w 0x308e32586b09843 0x30961b1835f088d 0x309e12082430d31 0x14ba614c34f1581)) (q (w 0x8fc1614c2b8b56 0x90415e423f8482 0xf401f85508483 0x250c27e885a985b) (w 0x30c628e852c985f 0x30ce2d685a90d25 0x1a3261ac34f10b5 0x169c6154c378b6e))) (q (q (w 0x2b3656686809857 0xd9a61cc40f0769 0x6c0fe4c3b8062 0x3c006876c987b) (w 0x194c4a64c3f8012 0x310e38b81fe9883 0x1e32622c6710d29 0x241c0078009001a)) (q (w 0x143c51e83b6988f 0x312630f86b0947b 0x111a51fca3f0a21 0x260434c4c4b8862) (w 0x313e50e852c989b 0x2a3a628c43f08dd 0x315626e8c538cd2 0x1c7a62bcab90f79))))) (q (q (q (q (w 0x2b3a62cc4d9099e 0x1e4a62dc4d9099e 0x16e42fe4c4d989a 0x317e20286b098bb) (w 0x2ea459d825b14f1 0x16d4353893c9753 0x188c1574c618b62 0x31961c6846e98c7)) (q (w 0x319e23786250acd 0x29ae25285b914d5 0x14b2634c66912d1 0x2ea44064c6b92b2) (w 0x204a636c8f71096 0x782637c9211752 0x31c62b3856104ae 0x7fa291c5b30a45))) (q (q (w 0x1a7c31542db85b6 0x142c4d386928d3f 0x31d6334869298e7 0x253a5c5cb8b0d0d) (w 0x129436e4c77934e 0xdcc2e2852c98f3 0x31ee0e482c08b8b 0xfc61f883ed0a99)) (q (w 0x31f61b0835f0761 0x158a63fc1cf05a9 0x1a3c2b0855d8aba 0x3240a94c818c82) (w 0x13241df84c48193 0x6fc08082d2898b 0x174c33489908993 0x174c3348b329907)))) (q (q (q (w 0x321632687da9667 0x11fc643cbd9111d 0x322e32881f29913 0x2e262ff86051711) (w 0x1fac22786010d09 0x14b43d787ad1402 0x1a162598b89089f 0x252a646c657111d)) (q (w 0x11c5dc494b8726 0x323e2c7888e9773 0x1182286c9670a19 0x27042304c918c02) (w 0x160c4434c938a16 0x13743348b2e992b 0x326652a87f4992f 0x321264dc4ad1309))) (q (q (w 0x157c0f14c858d6a 0x2bd264ec05504ae 0x129c5a84c9f8d6a 0x328e1c78ace9943) (w 0x2c32652c95b1289 0x2c36285879512ca 0x260423082b50d2d 0x1f8c3414ca792b6)) (q (w 0x12943348ca71953 0x1f445b24cab885e 0xb445ea47d18626 0xe442a64bd58512) (w 0x174c34c4cad8baa 0x17ec56a8510995f 0x32ce26b89529963 0x222265ac10d12a5))))))) (q (q (q (q (q (q (w 0x2a0c4484cb78afa 0x295c5f54a838622 0x6ea5f5c669094e 0x1a1a29bc0310a6e) (w 0x18046494cb9943a 0x25fc2a64cbb951e 0x195a4bfc393128a 0x2a143434cbd8b06)) (q (w 0x135c5118840950b 0x144265fc883160e 0x78a660c1890842 0x208a661c2550ca2) (w 0x19c434b4cc5862e 0x2a045b18878998f 0x1e544de83390cf6 0x143c3c9898112ae))) (q (q (w 0x210426e841b030a 0xcf444983210676 0x332e23e8c869993 0x2c1a664ccc91102) (w 0x1e5428384cb1582 0xc4443c8a81137a 0x1af43238883085e 0x129c5ec888f08f2)) (q (w 0x208c6648ccb1102 0x3224442841b062e 0x332e26586aa9993 0x1e5444985070d72) (w 0x2aa44de86670cd2 0x333621784ad015e 0x210444381851619 0x25344a4813117aa)))) (q (q (q (w 0x333443c8289197e 0x11e44418647095a 0x2faa4a6c47d1102 0xcf44208893030a) (w 0x22043a3894d0676 0x21f432a847d05d2 0x224420d82b11116 0x321c64488851992)) (q (w 0x16dc53f889285d3 0x148433285390d72 0x2224443862f0b2e 0x111c4a2836f06ea) (w 0x1e4c4de896512b6 0x10bc25285070f2a 0x26dc1258b648e8f 0x1ae44208b87023a))) (q (q (w 0x22043a38b0709ae 0x11e4323847d1106 0x22441748823190e 0x2214446841b1992) (w 0x2dd44a242e99912 0x22243ec888e9117 0xfea4a6c6490c82 0x2f6444786b917ba)) (q (w 0x135c4208343129a 0x132c64488851106 0x29fe23c8c86929b 0x29fc583494d929a) (w 0x25366448885129a 0xffc003808b0171 0x123c28081510776 0xcd404a818102f2))))) (q (q (q (q (w 0x1ae4647408b84e6 0x29fe32186648a03 0x15e444788890c66 0x14062b685010b1e) (w 0x10bc65387e31505 0x11e423e88831102 0x12b44a682e910f6 0x3224442830f1046)) (q (w 0x2a0e18888910cd2 0x14062808893191e 0x1d1a541ca831919 0x220459d8805083a) (w 0x190423e86b91106 0xcdc646888d08f2 0x22442808a831126 0x22144468311061a))) (q (q (w 0x2d42280c94d1912 0x106c3a34a83821a 0x1f6c44847478c82 0x223432086b90e8e) (w 0x1f6e20e8a208e8f 0x1e54420808b100a 0x2d444de8101021a 0x208c25380df1502)) (q (w 0xc545e08307062e 0x1d1c4498cab1122 0x11f44418881085e 0x21e4170888f08f2) (w 0x3224442888d0a02 0x22e4a682e910f6 0x254a174c4791105 0x1e4c283450192b6)))) (q (q (q (w 0x1c9606a87248e8f 0x20162b082950ac5 0x25142e98a771731 0x17fc1d7855090f7) (w 0x1ee43c986830a0e 0x1e144ad896515a6 0x129421789450f02 0x1ac09b43af8726)) (q (w 0x1484398494d81de 0x2c1e2db8a218b2e 0x2d321a3c25b068d 0x2ed45e64b0d83be) (w 0x17aa5bac2890c8e 0xe4c2324b998812 0x17945e28bae976b 0x1440f14bc583b6))) (q (q (w 0xc1413b8a9897ab 0x29a6534850a97bb 0x190c2cb85211009 0x190c2cb866497d7) (w 0x32362ec86929913 0x17641c783f707f9 0x15321fbc98112b6 0x147460c4c8f9366)) (q (w 0x27564ea85f4994f 0xd0c356825116c9 0xdd44fc4cab9532 0x332635c86aa997f) (w 0x2ce64ad8a051671 0xed2666c2510d59 0x2e342264ccf8eba 0x334e1ba845099a3)))))) (q (q (q (q (q (w 0x335628e856f0a5d 0x112a0bbc17702c9 0xaf2243c483090e 0x234a66bc18f0322) (w 0x32f44694cd98b06 0x3376290862a99b7 0x2b12612c4a51849 0x2b841af83610ada)) (q (w 0x23a44d7884699bf 0x33862e88bea935f 0x235c56c869911a6 0x338e43d8ae10ff6) (w 0xa7a672c6bd11c9 0x339e54089f193e2 0xd04356825d0301 0x33ae0c38a9c99d3))) (q (q (w 0x324a676c9e5112d 0x434677c4d7030a 0x33ce06f829e99e3 0x294267ac63d11a9) (w 0xd846024a5185ea 0x13cc3564cf786ca 0x22c6458878899f3 0xa7a67dc6e10f61)) (q (w 0x33fe4d58cfd8e5a 0x232a680c47f119d 0x1c409b4d0388f2 0x33de2c08cf69a0b) (w 0x1532683c47911c1 0x11fc4704d098ba2 0xd7c1b08ac49a17 0xd8466f8b4a9a1b)))) (q (q (q (w 0x26746124b4b86c6 0x18b446388e51516 0x306a66fc3610c62 0x234c2c283b115be) (w 0x231a687c35f06c2 0x19a46724d1188fa 0x842672c4d5168a 0x2f644704d1380d2)) (q (w 0x345e07c81369a2b 0x4da68cc5950cb9 0x9fc3054d1b80d2 0x347e13f829e9a3b) (w 0x34a690c2e31a31 0x464074828d087e 0x834129835a9a47 0x349e2b686569a4b))) (q (q (w 0x14fa694c23b0b9d 0x27c42264d2b8a42 0x34be11c85ce9a5b 0x1eec698ca9718f9) (w 0x235c2bc8c0e9a67 0xd84320864311d2 0x2f646854c0f86ca 0x34d668688ce9a17)) (q (w 0x34de570856d1a16 0x306c52085e50635 0x29844ac84cb11d2 0x31f4465875f1696) (w 0xd842d0864308f2 0x1e142b6836311b6 0x342c467841b1a6e 0x34cc67b4b4b83ce))))) (q (q (q (q (w 0x2d2c2cb88d719ef 0x233c20d856d115e 0x15b467b4b4b9a16 0x22bc68588cf0836) (w 0x2a1c69887ae99ef 0x33dc46b859711a6 0xd941af8b4b112e 0x342c467841b0ada)) (q (w 0x306c339897e912f 0x1d743208959140a 0x298463e88e90ebe 0x167446b84791196) (w 0x106c44b887d0b36 0xd842b68d370f0a 0x342c467836506c6 0x28146078664912f))) (q (q (w 0x29fc46b4a87912e 0x2a1c3ae8c7d0af2 0x225c68588cf0836 0x135426b89ae912f) (w 0x11e44658cdf0996 0x233c44b860d0c1e 0x161460d48979a16 0x235c2e88beb11a6)) (q (w 0x25643fd8ce50d26 0xd8422f878114ee 0x342c46784d506c6 0x239435c88e90cd2) (w 0x338a44bc8970d7a 0x231c3c28a770836 0xd8c1b0847d08be 0x257463e49af89aa)))) (q (q (q (w 0xd8c20d89450af2 0x225e44b8d0292bb 0xd724d4c9a90d31 0x83a543c06900de) (w 0x15dc0d788d703ae 0x3d4543835d19b6 0x15b444b88e101d2 0x84c46a8a869697)) (q (w 0x2d2c66c81af0c7a 0x238446d8a7904de 0x21f246ac56d112e 0x225c47088d51a42) (w 0x195c47048d5915e 0x22bc67688d5112e 0x27aa44bc89711c2 0x84416c82d3051e))) (q (q (w 0x235c43e81d5041e 0x225c46d857d0b2a 0x2a1c14882d8915f 0x165446b887d03aa) (w 0x235a46ac8970afa 0x75410749eb8ca2 0x21f446b81b1150f 0x4cc44b85950afa)) (q (w 0x225c090811706ba 0x14fa5a5cd270cae 0x235c43e85210362 0x34344ae856d0b26) (w 0x18bc23f88cf09ae 0x1e145708b4b11c2 0x4041b1836108c6 0x45c1ae81251196)))))))) (q (q (q (q (q (q (q (w 0x225c08e88470242 0x306e35c8664981f 0x225c46d81ed0e95 0x31f411a853e98fb) (w 0x238431785971442 0x31f62908c0f17b2 0x8d43a58321135d 0x288429f88cf1196)) (q (w 0x18bc23f84790b2e 0x148444b8c0f11b6 0x26be68a8c7d11d2 0x22ba63ec0d5026d) (w 0x194c16e48af91aa 0x26bc3ec88d691ab 0x26dc0df855099b3 0x1d744748847140a))) (q (q (w 0x257468684d509ae 0x11e446788cb0af2 0x235c66c88e108fe 0xd941b08c0f135e) (w 0x25e44744847912e 0x14b453084950b6e 0x25644ad862d153e 0x1d7c3ae8d0f137a)) (q (w 0xd842c28d0d0836 0x234c1b2835f06c6 0x25e6423895d9a22 0x25e44d7ccbd11c1) (w 0x30da4bcc84711a6 0x182a4dbc52d092a 0xcf41694c0f8532 0x341c4238cda986f)))) (q (q (q (w 0x26bc68089791196 0xb62423c84711a6 0x18fc157497983aa 0x11f468a4cd981f2) (w 0x337e4ad845e99b7 0x15b42be89eb115d 0x11fc69a48af912e 0x235a671ca9713d7)) (q (w 0x19cc332859712fe 0x26f461288e50d66 0x25743178d0d0ebe 0xd8c1b08a6111d2) (w 0x191c66d88c706ca 0x340467187bb112e 0x1e1457089ea91d3 0x21f2474cd0311d2))) (q (q (w 0x1634013895d950e 0x225c469838b1566 0x15e446b856d108e 0x25721c5ccdb11d2) (w 0x225c01380310b26 0x96c10f495d8ada 0x6ac16c82d3051e 0x236e44b88db03aa)) (q (w 0x14ec46d859310f9 0x2574405838707be 0xe2c3178beb0a42 0x11fc467857911ae) (w 0x225c32388e90ada 0x195a1c5ccdb108e 0x2d2c1c588e1115e 0xaba423c38b11c2))))) (q (q (q (q (w 0xaba43ec2890c7a 0x22be31e81af01d2 0x211c469838b135d 0x211e3268afe8717) (w 0xb0243ec1af10f9 0x3c3b748d392ea 0x235e47b800d0012 0x236e07480f50edd)) (q (w 0x23a607380ef0edd 0x257625e807f02c9 0x274a4bfc2510bd9 0x194416a49af84de) (w 0x2a040c28a8893a7 0x19242b049eb894e 0xe4c0f583b29513 0x120c1dc4ab39602))) (q (q (w 0x194453643d787ae 0xc9419589e08907 0x2bfe01881b894db 0x2d2e109824b041d) (w 0x15342a882470395 0x336e2908898984b 0x1b4a656c5791959 0x2b4a671c0d901c2)) (q (w 0x3b436a4ad3894a 0xbec0a840ed8876 0x1b56178821e85f7 0x1a0400d86d307ad) (w 0xf5e14e8683053e 0xb4c025811d0141 0xbec0bd40a18146 0x287e3348a1e85f7)))) (q (q (q (w 0x69266dc59919b5 0x1b44384810f1812 0x1a1a604ca0b0e42 0x10342f542298452) (w 0x8a414e4ce584ba 0xab2114c96513da 0x1aec5b287d10c46 0x29dc4a94ced8c9a)) (q (w 0x25de4bb810d0e82 0x135425289ab0e8d 0x21a4433841b085e 0x64c0c8847908fa) (w 0x21b23a3c8750cd2 0x15fc2b8885f10fa 0x1f7e21787de99ef 0xe4c58089b308c9))) (q (q (w 0x340e1c684649a03 0x1d44683c0f505a1 0x342e1448121022e 0x31fa686c41b147d) (w 0x13742854c7f8672 0x1e4c652886e9a1f 0x106c43685070b2e 0x129421784d70dba)) (q (w 0x11f423c886710d2 0xc4443a818d05fe 0x1542652ca23107e 0x64c0c78d118726) (w 0x21b42dc852e9a2b 0x34c668a886f0b2e 0x3292699c959140a 0x11fc4354ca58d72)))))) (q (q (q (q (q (w 0x1d1a652cca51a6b 0x329443b87478622 0x19fa652c47f10d6 0x21b42dc8c17143a) (w 0x21b42dc8c169a6f 0x32946938872982f 0x18fc07e8ab09a73 0x2ac61ba853081fb)) (q (w 0x1d4269dc65710e5 0x83a69ec121022e 0x1d440e980690556 0x34fe69c80e901ea) (w 0x34fc67bccf70cad 0x19444378ca510e6 0x83c0e78a789a7f 0x21c469e81ad00de))) (q (q (w 0x21c453c4d399a72 0x34fc69c87f11a83 0x3a407a87509a73 0x350e02c82129a7f) (w 0x21cc3288cf710dd 0x1dd44364cf7994a 0x34e442f87f11a16 0x1dd667b8ca510e6)) (q (w 0xb525bcc1db16f1 0x329632881db0672 0x3d419c8d3d05a5 0x76469f4cf78eea) (w 0x1dd66a0877519ee 0x300625381851801 0x219a4e4c9c908c1 0x11e44344cf788fa)))) (q (q (q (w 0x34e632d88729a17 0x83254ec1891539 0x1cf434a41a7834e 0x35063898bee9a7f) (w 0x11ba6a2c3df070d 0x21b26a3c6b10c42 0x6342ce86dd8dba 0x1adc3324d49894a)) (q (w 0x10bc30546b78c82 0xd6a6a5c1930322 0x335c1908d4d8cc6 0x25643dc8d3099af) (w 0x64c0c6873b0e7e 0x26f44be4d318ada 0x219c5f784a50e26 0x335c23e80d504c2))) (q (q (w 0x21ac1888875026e 0xb04080856d08fe 0x1dd44318191031e 0x1c423bac47910d2) (w 0x1640fe87131a66 0x6340c78d310eea 0x21a418888750326 0x2afa3bac56d08f2)) (q (w 0x34541c987bb152e 0xedc1ba8cf69a63 0x2a5c3e585fd03ea 0x16e429787af12b2) (w 0x21d42b68193031a 0x21ac3ba841b0622 0x1ae45d54d3388fe 0x200c2fd85d310ee))))) (q (q (q (q (w 0x281403081f50f92 0x165c4378d151a62 0x1dd420d8d3310da 0x21ac23c886910e2) (w 0x34520fac56d08fe 0x21b443785b9140e 0x7d442f859d0b36 0x21d40c9818d0ada)) (q (w 0x7d623c88690622 0x21bc33484d51689 0x1dd6320864310ee 0x1a4c5a28ce110dd) (w 0x19a426a869290d3 0x2eae35c8aa0940f 0x1d1e23f874710d5 0x21dc5d5c6411755))) (q (q (w 0x25f20fac1f50e8e 0x12945124747894a 0x163c0fa8d3a9a63 0x292a0fac1f510e6) (w 0x34ce29d853f07be 0x21ca69dccbd10d9 0x2f644394d4f8fb2 0x219e433847d1aa3)) (q (w 0x158c6a9c4050749 0x355e0908d1a9aab 0xb6403782910ea1 0x19440ea8d57026e) (w 0x15b42ce8c169ab3 0x2fbe1308bee9ab7 0x21aa6aecd551131 0x6a410947758eea)))) (q (q (q (w 0x26bc3a8821f00de 0xa4414781d3039e 0xcf443889cb05a6 0x357e0eb83a48ea3) (w 0xcec43b8bc9107d 0x1dd26b0c321067a 0x19a430587f508fe 0x64c0c8864110ee)) (q (w 0x34da3bac867085e 0x281c43485070be6 0x1fd43ca866909aa 0x1b722f9c867094a) (w 0x21dc35c86650c5e 0x21ac25285f30dbb 0x21a6433818d08fe 0x352c25286690db9))) (q (q (w 0x63423f886910d6 0x1dd63ba86dd90ce 0x1ef438d8bef19ad 0x165c16f886f1a2a) (w 0x31e46a4886d10be 0x1dd42b6847f10d6 0x219c0fa8861031a 0x2fbe4f2887290d3)) (q (w 0x21a60fa886110d2 0x21840c681910539 0x335e39d89ed03ea 0x1ae4332862f182d) (w 0x335c16f885f1ab6 0x218432c88730c82 0x19a443b895903ea 0x219c434873b1a96))))))) (q (q (q (q (q (q (w 0x19642b687748cb3 0x19660fa886117de 0xd6c3558677135d 0x132c26b886b0d76) (w 0x40408e8953107e 0x1e0432b856d0ea2 0xb9442f886710e2 0x218432d833d0c9a)) (q (w 0x1dd632c886303ea 0x21b469e81b10a79 0xdbc2b685290ea2 0x111c34386570b6e) (w 0x2084676886b094a 0x1dd44de8965015e 0x217c433842f10e2 0x218c0fa886105ca))) (q (q (w 0x21ba294c65b0cb2 0x20fa3bac1d50aee 0x40408e895309ca 0x195c6b0877505a6) (w 0x19a430587810fea 0x64c0c8852910ee 0xb9442f8867085e 0x196443181f510c2)) (q (w 0x12cc59445298cb6 0x21840c6819101be 0x644594477583ea 0x21a60fa8861031a) (w 0x200c0ea82790421 0x324c1d7818710de 0x11fc4358d4909ae 0x34f408e806f107e)))) (q (q (q (w 0x218c217818f0202 0x14a443988670cb2 0x13543a888769007 0x21bc43583af1a92) (w 0x3544018d5908fe 0x14a4439818f10d2 0x63e433865910c6 0x21cc0c784a51a69)) (q (w 0x1b720c7c8670a52 0x218c29488730c8e 0x1f4443b46dd8cb2 0x1d4643886670cd2) (w 0x6443a889ab1951 0x1f463ba88210326 0x21dc334860b0be5 0x64425287d10d72))) (q (q (w 0x218c323842f0326 0x219c29488730cb2 0x9843058d408be7 0x1b0403a8b870ea2) (w 0x1dd441085f310d6 0x10bc0c988710322 0x14a4439864710ce 0x63c42f865910c6)) (q (w 0x12020c7c6dd0ada 0x128c608419388b6 0x28045408d348a53 0x208406f82a30e6a) (w 0x10bc0c68191062e 0x21d46a881f510c2 0x11620c6ccf7031e 0x63469c418f8c42))))) (q (q (q (q (w 0x17ce337860a8323 0x353a32cc65116f1 0xa3c4d746dd831a 0x10141d28b6f1a26) (w 0x14840ea85990ac6 0x1d46438865119b6 0x116c3a886dd10dd 0xb8443182e510be)) (q (w 0x21840c688730322 0xcf464f419183ea 0x64469d41f58c9a 0x636685818d10e6) (w 0xe1a0c8c33905a5 0x6346a840318062 0x51c33c862a831b 0x272a36ec301019e))) (q (q (w 0xd9428f4751867a 0x1d261b287488a3f 0x34a21b2c3650799 0x3e446d43cd87ce) (w 0x1f4632188048eeb 0x1f02401c6411991 0x9bc69247c18b4e 0x20863288bc4900b)) (q (w 0x10a21fbc4e307ed 0x15a2214c42b0776 0x22ba215c5650c32 0x15d409f4565851a) (w 0x15a61a68820827f 0xfda410c4d510f5 0x15c440a43f78822 0x128c1dc45719026)))) (q (q (q (w 0x165465b483f892e 0x2186607844c90bf 0x9fc431c6e10539 0x1ec42f8852e90cf) (w 0x15d40fc813f10ce 0x26aa09fc51d038a 0x41c15c86d306ca 0x11844a783950726)) (q (w 0x225c4ad898108be 0xddc654818d0562 0x111a15cc42f06ea 0xae621782b91536) (w 0xdd4434cb55088d 0x149c3b2486b885e 0x1992293c5ff0c0a 0x2db458047658c8e))) (q (q (w 0x1eb4559853090db 0x1dcc3bc8a0515c2 0x21be28e842f153e 0x21c64b0895b11a5) (w 0x2a7c2268ce3107d 0x33ec2984873831a 0x193461448758542 0x1a0c5518b4690ef)) (q (w 0x153a43dc6030c12 0x16e454248af958e 0x1a41b548d38836 0x236e31480250fce) (w 0x147454dc3930a99 0x2b1e4908c3e9567 0x2ca603481d3041d 0x139a2c5c58b1125)))))) (q (q (q (q (w 0x118a273c71d0f1e 0x16ec296471d8726 0xb023c7c60506e6 0x111a5aac107050e) (w 0x25944de84af155e 0x91e12385e0955f 0x63436286f101c5 0x2a2c1f783b481c7)) (q (w 0x32f449a4b79871e 0x2f161ad89af1242 0x13fc27c8bd90fe5 0xc445e286c30d62) (w 0x349c49a4bef825e 0x303e1a983350426 0x26bc608c2570415 0x2fba60bc5b114f2))) (q (q (w 0x188c30e80330702 0x4bc607828b182e 0x6b418680fd0512 0x29e412a817e8703) (w 0x131c1e5848b091a 0xe04015845907ca 0x18fc5e283590416 0x4bc607828b0c52)) (q (w 0xc4418780fd0512 0xca015c1ad061a 0x3f61c28541079a 0x11f407e802b026d) (w 0x6b43c3831108e6 0xae07c863f00de 0xd9c07ec4c708b1 0x83a145c3bd0792)))) (q (q (q (w 0x144029856b0b3e 0x18a41468c170516 0x18fc15787870c3a 0xe0618783030622) (w 0x24325e2c38908b1 0x21725f7c4dd09ae 0x2fbe5f7884d09aa 0x250446088cd1211)) (q (w 0x195c42c893f1246 0x1b0c1ad48cd8c92 0x15ac18c825b0bca 0x81c2cf88cd0c56) (w 0xa9c188863f0ada 0xc665ec8934840f 0x2bf2466c303135e 0x25044608909095a))) (q (w 0x195c42c893f1072 0x29e42aa825f066e 0x15b410385b30a46 0x12c02988cd1a26) (w 0x11cc08d812100a2 0xe041878311061a 0x3e4015847d0266 0x40f))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(4,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(16,126033025614159698469126149),(21,1008923426667438213),(24,116561924366501),(58,15099961385),(62,6494033123002691993736),(67,108313439240333),(69,11274756136),(80,927845989125062799),(81,113260906021007),(85,11990861078954968186946),(87,12544348966810663952413),(97,10404368998033204142103),(98,130869245464505973024653331),(100,981886983952621719),(103,100067639189659),(113,19949194611137382822494212),(118,959366236768223379),(126,41875631329831172920331569458331222164),(136,14462490564662384541702),(148,100616656642183),(151,963870386419851397),(159,7261835529744121306507266079662116),(172,1153061708783009975),(187,67405731727066671241920652),(198,35),(199,9261364524271848161428),(200,100617059352726),(201,136354475966551),(210,10773348923201055662084),(211,8560104498502420471974),(229,10846928735012546469894),(230,10847144907794660253702),(246,1148546560659218604),(249,9076838516396282527879),(250,140204713033911),(251,1711436586065502237),(253,37783433354957087375491120),(259,4624944051153229049257541086797921),(266,14794766160564486242338),(276,126035128795205474451865645),(279,623997044066210344282984095880),(287,11437233557518913232918),(288,93693817303195487094300710),(291,13503584176538181550119),(315,128655344148625),(325,41875631329829661652133361560046321796),(330,1121523314164293729),(340,9482563298827141521544),(342,1153056756819443887),(345,855771350442295391),(348,314474553411778489919564587063),(359,4686036011753105244222),(360,1031423832416747653),(361,104465886920854),(365,106691540755986326418145288),(371,954842291477291049),(372,136900472651816),(375,15385134030717125541914),(380,4686035998007800537158),(381,549711270947250233615007760526),(382,2555846082063747991168796903096350),(383,1153058409375260853),(384,9076897086833086128283),(388,128655008579741),(396,2031851),(397,139103925870766),(410,128655679651999),(411,140203437580460),(419,1108016912255041711),(430,80273342496835),(434,224307217989731),(435,108311694327940),(436,109411205955716),(437,116008275722372),(438,124804368744580),(446,11953940565911115702276),(451,116561924366468),(452,125358017388676),(453,67),(462,12027736550504854511622),(466,117661570228358),(467,126457663250566),(471,37782732329137192617812006),(476,15053020595190753755202),(478,112709740839044),(481,113809252466820),(484,120406322233476),(486,16913375373),(488,172884213733461338681797693892012072575010),(491,284377893859581741964303672503540027084073238299557894),(504,13208337187768711651407),(507,227057674674255),(509,140754602557599),(510,124825649582289029129879566),(532,15034097808),(533,1071984270166769830),(544,981902380739747986),(548,1967626492090101650069814245589012),(551,2535568626940742438819379215368212),(563,139654687866976),(566,1544788004811014224),(577,75566866777478066511241399),(579,1531276106215890964),(580,126941712488478997090025498),(610,1135030266232471708),(612,104465885880343),(627,2555846082366163931527589801771038),(628,9408947493956987871391),(629,572025878931554366),(640,1860038328989687830),(646,14056855885013754445856),(655,222108194734179),(659,37782916814595077337423909),(660,1585320400853245984),(667,1049447026616762533),(670,1062977070777794724),(673,231981141728482844655400983932343267865469223761395716),(686,616568497283720817802066059390),(690,125906229469331),(692,1153061707843035311),(696,8486529173794392449040),(709,9371702663459204046949),(738,13134644787616005505101),(739,13429788191944442740780),(742,77380587633871626778149068),(743,138554371571884),(752,13503584176538181550126),(757,131407076245678),(758,139654017433774),(761,15385156568508619440178),(773,1878068121400131634),(777,12101532530699741241361),(796,314474552747736232911740125215),(802,136905774579798),(812,8781695141208258961583),(828,1144052860663316666),(834,309517654655852341340257099796),(847,636378258290582980741996101810),(854,1153061708313116862),(855,8486322015906839584791),(859,1148554810553598177),(866,14351864145614343290884),(867,8191210140077953040531),(868,14499438098204019703812),(869,1400650273994981396),(870,14647012050793696116740),(871,126033542186047456325828627),(872,14942159955973048942596),(873,15089733908562725355524),(874,128655679668396),(875,14352044302795457003554),(876,15385147558008480768020),(877,4612100396326108700692),(878,345768760463617649278324521429855204778139),(879,1391681010508931092),(880,3547445),(881,8191070527389523140750),(883,138550546129052),(884,1477237856945709064),(885,3547409),(886,14499618255385133416482),(887,15237560078127449128986),(889,3252501),(890,208915598639187),(893,3350811),(894,2892061),(895,3547421),(897,3318049),(898,3350817),(899,131401304367238),(900,3252517),(902,3252519),(906,17281931566740608370934409412074536968),(907,3481897),(909,3547433),(910,1540287703248683030),(911,14942340130748496445506),(912,14610298719827390726178),(913,126035018123768025208995866),(914,10066501641),(915,15089914065743839068194),(917,3350833),(919,2109625640725028670359478737354774),(920,9187541525778134745284),(923,31435650392705808942235656),(924,2892087),(926,3137847),(929,257522661221316971963724644374),(930,614066016741459404854550765623),(931,12544348973408069525524),(932,218259904036963),(933,8634116662475879710870),(936,140200014921878),(937,3187015),(938,3252549),(939,80273342496875),(944,140750240473255),(945,1481734860644696132),(946,1153058410180968631),(948,756685010740740136),(949,136903425441876),(950,1026900988382969956),(951,954843394345042004),(952,1134987379439861884),(954,99515802632276),(955,9445881522748195791029),(957,309516445619280203025519771668),(959,100616455315606),(961,1116992775226073129),(963,124806717800596),(965,1143994578694602878),(966,963850593599782998),(967,1603338648727216205),(968,819735405523927094),(973,136901277941812),(974,1477237856945905681),(976,1035908187637710950),(977,1008886589873487968),(978,810728206269186100),(980,8191210148874180280465),(981,3449189),(982,3481957),(985,9445881521099733713071),(987,3449191),(988,3481959),(992,307042076661112988414421516332),(993,657604719426961424),(999,3481969),(1000,9187550532977523703905),(1003,38388006945228844220153904),(1004,991335),(1005,12986944728738600034321),(1006,1116992766971650089),(1007,3800484190580992409622),(1008,107598382910851808959569961),(1010,628948497970015783775006597140),(1011,73752887527039391577047177),(1016,1107986125795221654),(1017,1117012568181407864),(1025,1148555360644874430),(1026,1153049059701104804),(1029,108314177495172),(1040,4685936918815998361662),(1044,1116993323036344440),(1055,123314344747336099095494722),(1059,9408965508355497320607),(1060,711649014467035166),(1067,314474552489270129104999727135),(1071,126455112474729),(1072,8458606640825314068308624958464037),(1073,1950089428534181924),(1074,563005482517045289),(1075,1950089428668424228),(1076,31435465893740974772355080),(1077,31435797966662248050589704),(1078,1535784104560877606),(1079,257522661737870855769774653481),(1080,124825059254940277282226198),(1081,462801633332184016474644802299873380966406),(1082,2109620692288900960889202582781972),(1083,9445881522747390484639),(1085,4612100396325772959764),(1086,1031424932129874068),(1087,8560329705973257527462),(1093,886468435123296017398301769766),(1099,1491011),(1100,8560329705973257527465),(1111,7261870194180952373618037546737702),(1112,12654745688531666354198),(1124,14130485214428430483478),(1128,574473093641759578005508784260),(1129,563005485268828192),(1130,7932955736241568268438),(1131,981901280825409620),(1132,9408893420521936748694),(1133,604183655728324849371358314633),(1134,1035926876180766772),(1135,1035944471051493460),(1137,9445881518896482418832),(1139,983027757818548724375484547076),(1140,954849442665644116),(1141,1035926878865449012),(1186,1540287703718486098),(1187,12618036870511105556559),(1188,1121500773102272671),(1189,4685936913315822444552),(1190,86321730297989),(1191,1720444885033271358),(1192,14093884498192558907423),(1193,1540282755446382614),(1194,114860497212369227316109380),(1195,1720444882952806462),(1196,3416421),(1197,3383639),(1198,8301958157414907936913),(1199,1481735960290443286),(1200,3383607),(1201,4612172462718655832146),(1202,3416445),(1203,3121505),(1204,37783433354953239219109968),(1205,1071984270166614182),(1206,1720444884832018494),(1207,66498963570875804693971084),(1208,106692389477358200485765142),(1209,103670074928321627548999702),(1210,1540282755446104086),(1211,232759024658453856363122958367),(1212,9076838516396282683542),(1213,9445881522748330311893),(1214,1531274456680013844),(1215,139654017433777),(1216,3383679),(1217,3137917),(1218,572025878461775934),(1219,4686035995259021279263),(1220,1040435979809628310),(1221,12617964806318856790047),(1222,4685864854622810071071),(1223,3121521),(1224,37783433363966486458892368),(1225,981885336094474395),(1226,134702322122872),(1227,141303955292256),(1228,13208364209916567396422),(1229,38388006954236043609112624),(1230,2810197),(1231,141303955308668),(1232,67103426624814251014062222),(1233,1148505326489878670),(1234,1387139475247112228),(1235,3137889),(1236,38387453493361538668937248),(1237,1860053722890649650),(1238,3121461),(1239,128655344148649),(1240,141295700902008),(1241,2941271),(1242,111527244034444843116969992),(1243,59155838735760517916455815964602900548),(1244,13134550210373355077668),(1245,1148518522240098454),(1246,3416405),(1247,2892117),(1248,2892119),(1249,29319919527919614859722784),(1250,3514721),(1251,3449173),(1252,115465033918161135642271766),(1253,1148522370866495638),(1254,8412724170455587283040),(1255,572025879065829414),(1256,81919253839900),(1257,1040435979809603750),(1258,1724939137671037008),(1259,136905640345652),(1260,1116974629257904180),(1261,139104663568468),(1262,1855536379099480096),(1263,136354542321748),(1264,2150158270771006118241827568320546),(1265,9335097462319832473764),(1266,8120623157),(1267,2576175533993503016825790451154975),(1268,1108020210789826710),(1269,29319919496391666742583325),(1270,3416373),(1271,1116972980930379896),(1272,1535758262816096276),(1273,210474592166826171374978236436),(1274,1098977826827509908),(1275,2924885),(1276,257522057164249056065618214932),(1277,1535780805421957152),(1278,855784546259771542),(1279,29319845709414273399390228),(1280,3514709),(1281,1148557009912496360),(1282,3383655),(1283,14093884498193632993367),(1284,1720444882952871998),(1285,14905446625006743552034),(1286,8560329678483520290951),(1287,9445872513899808129203),(1288,115465033918152339079282710),(1289,1044931332160143496),(1290,118207634505758),(1291,954846142989500446),(1292,140749770711190),(1293,1143997327339405366),(1294,3121509),(1295,1711437685778554909),(1296,1121526065091354820),(1297,140200014946463),(1298,193520556818524),(1299,1157562007659987028),(1300,2531625),(1301,1157565308678602836),(1302,77078097897519443577815218),(1303,9371954918370892693659),(1304,628941247698974383220349649038),(1305,1387154318721196052),(1306,3449175),(1307,4686035992510107934751),(1308,1724930340168548422),(1309,3449161),(1310,31435650401713008196976648),(1311,31435650392705809076453384),(1312,9445881522749001547998),(1313,9297978755151536250903),(1314,4685936917166730756134),(1315,2150145892881844370974053398265860),(1316,623995532908949338447685451972),(1317,9298226493818341236872),(1318,4686035998008135835679),(1319,4612068855185597153309),(1320,119858915401874),(1321,9408947493956987895987),(1322,229256563998812),(1323,194072191909980),(1324,4612235510914415722528),(1325,9261364533069014925476),(1326,13134635782615975370788),(1327,1121496924677243028),(1328,12618144956902162448454),(1329,2793801),(1330,1535784652907266116),(1331,11437260579666835972134),(1332,38387896215219308503482400),(1333,126035128849273411945013316),(1334,21103644591356310488466181658901839906),(1335,1932097572764876880),(1336,1724931989905834064),(1337,38388006895682650443800607),(1338,1144039658134085701),(1339,3514711),(1340,15704957102),(1341,732891939054749636707565772838),(1342,1053942930132549804),(1343,1153058410180968679),(1344,12544222866021097578525),(1345,28413151353713248679747604),(1346,4612172460519632535584),(1347,8560329682331811217544),(1348,9408911461862038323398),(1349,1540282755446382662),(1350,193520556802080),(1351,4612235510914550038560),(1352,13134568226422339821604),(1353,140204578291884),(1354,12654718666383810674710),(1355,3514697),(1356,1153050159279759517),(1357,13208364209916567371863),(1358,1585320401456832529),(1359,1531279404817883218),(1360,1153058410315186357),(1361,3121493),(1362,40546159957512829663711936759556907028),(1363,14021056788618216644628),(1364,4612235505416387600413),(1365,38386973832974677473402909),(1366,1026919676791791668),(1367,15385147574503101579341),(1368,13134550210374361849892),(1369,13208364209916567396439),(1370,810727104274112564),(1371,130870057148278909912268808),(1372,3547447),(1373,8634116660276118233255),(1374,1026919679476473908),(1375,1477234008789426184),(1376,9445881522749001416894),(1377,628942456624852525950700363860),(1378,1477237858892300356),(1379,1026940575633997924),(1380,4612235508165166907412),(1381,37783433354950489835978772),(1382,114861087508179586827198532),(1383,14610298737421724516418),(1384,37783433305411993915858961),(1385,1878069770600489028),(1386,3023201),(1387,32644834489262066062721056),(1388,1477236208819634246),(1389,9408830389920510238877),(1390,314463067140644518311135330335),(1391,2924873),(1392,3481929),(1393,67707446875808692857569416),(1394,8560320698775009263749),(1395,12544222866021097775172),(1396,1121531005711491109),(1397,841875394796636959252603879444),(1398,215426352397754669868924583958),(1399,999899734335545494),(1400,1540314091997552710),(1401,9408947493956786569375),(1402,9445881522749001547966),(1403,12618144956902162473030),(1404,11437233557519181594646),(1405,1121531010141839510),(1406,4686035995259021221919),(1407,887308094182588581),(1408,1612345298226176038),(1409,89464237146016167200342024),(1410,29319919505397767626555414),(1411,1121523316177797229),(1412,4686035998007800078353),(1413,67707446749697457930748040),(1414,9187519006128649724039),(1415,9297974232858399318101),(1416,628937618781445493064722997332),(1417,1544788003199983624),(1418,1139547611433173224),(1419,113260906135695),(1420,1544791853302857796),(1421,77379886369332910934433937),(1422,1477237857080123409),(1423,1477256000834158633),(1424,8265069183311872639112),(1425,74357424264358147099336872),(1426,1139547611298857191),(1427,1477256001304002630),(1428,1044935730206638215),(1429,29319661241973535297241117),(1430,7748766872050519959116362566647870),(1431,4612235510914549538845),(1432,1711436586065633372),(1433,38388006945228844958466096),(1434,208915598884909),(1435,13208364209916567248966),(1436,124825649627337670324174870),(1437,1153050160219463825),(1438,12544348967910376710164),(1439,4686035992510107918365),(1440,8191286718315256602778),(1441,633902378211967181993612247199),(1442,1720444884832018526),(1443,12544348966810663755796),(1444,1724939137402404912),(1445,1044931332160127112),(1446,1121523316177813670),(1447,9408915966561176993964),(1448,3468402264857574031380),(1449,1153052908998426768),(1450,11437373169657520111635),(1451,563017030409297956),(1452,14020683044826941161564),(1453,9372062948129113825311),(1454,2810153),(1455,103669226170917107970375688),(1456,1117019716415586404),(1457,12148129916),(1458,15704899741),(1459,77380661420849020926410911),(1460,4686035991410394767380),(1461,272378244514514778272773226518),(1462,2941269),(1463,1107994922022486151),(1464,139654017376430),(1465,1607842246274088968),(1466,1121500773102297223),(1467,1544791851490902024),(1468,103375259109585343610478600),(1469,9408893420522138075286),(1470,4686036001307274641446),(1471,1855543526596149296),(1472,3800443658184345960468),(1473,14093884498192089145375),(1474,9002835366219214913669),(1475,1153050159749660829),(1476,37782916805584029322084372),(1477,37782916828106976133873700),(1478,12581165904211053658180),(1479,102767107193235759079784468),(1480,102767107193236858792738836),(1481,9371765743541136334889),(1482,1724930340168548374),(1483,140200014946454),(1484,131407076384942),(1485,208915598884965),(1486,9076870067985174544455),(1487,9076838540034976899143),(1488,77380661420841874503426226),(1489,1107986125592780823),(1490,4685936913318104317974),(1491,77380661402830222021476524),(1492,1153050159615303825),(1493,140204444549301),(1494,9076838520244908998831),(1495,140200014921894),(1496,1153050159279866015),(1497,991273),(1498,1540287703718486038),(1499,841874186793267153695102640210),(1500,9076843046387410083975),(1501,136351589564536),(1502,4686035992510107721748),(1503,140204578824369),(1504,16980459694),(1505,1026920778719633462),(1506,604183656060510382628975837316),(1507,1135032458745126981),(1508,14093884498192089202719),(1509,125355601207437),(1510,1121500773102297238),(1511,1144039658134380649),(1512,1135032458745421929),(1513,26296424225115143793795092),(1514,1035923583082487959),(1515,824257697989820468),(1516,121),(1517,9445881521647878914225),(1518,1153050158138892433),(1519,126035128867289459990429732),(1520,140749770719407),(1521,140749770711185),(1522,12987503176741796053024),(1523,1477237858892283912),(1524,1720444883154198590),(1525,1121527164602982497),(1526,1069618581174700982469275287584),(1527,1144031963700273247),(1528,1116994974048518160),(1529,11437260579666835718163),(1530,1107986125593763990),(1531,1878082963934691396),(1532,136354743525417),(1533,5030587284512900145911517152313464),(1534,140204712845471),(1535,105011816611870),(1536,314466089897982970494527447060),(1537,77078171589914098054824056),(1538,108202698242201285109932073),(1539,14093884489946423025695),(1540,1900373798425918812705989290977632890515336705685357477892),(1541,1148557009710989502),(1542,1657454962383061072),(1544,8818336396986193051784),(1545,14093884496543291498527),(1546,202317321011280),(1547,8818381436281001640072),(1548,13134644787616005505092),(1549,1148554810687914216),(1550,208915733127269),(1551,14020660528483910279252),(1552,208915598639163),(1553,9408965508355497582782),(1554,7261830578286269596025549368918022),(1555,1720444882952527919),(1557,1603340298196131876),(1558,13208337187768711176199),(1559,9298163434072474353694),(1560,13134568226422474448964),(1561,210015244607582),(1562,9408974489713611079710),(1563,140200014823574),(1564,12101532540046328512520),(1565,108312969494662),(1566,732891937394475107831146151941),(1568,968378385771700374),(1569,128452205509049651562856456),(1570,1720444884026376251),(1571,981902380337037398),(1572,9408947493957323702462),(1573,1531274456948449348),(1574,1589840494832894014),(1575,14056905430107817787460),(1576,9076798001593164415123),(1577,4686035998008270356512),(1578,4686035998008135647263),(1579,2941239),(1580,122408425186410819356295234),(1581,119688342092277903713206338),(1582,13577366645385034596400),(1583,77078245480477032680317118),(1584,1153056760309465214),(1585,1130537659036631188),(1586,9076798001593969721415),(1587,609136625549340423124380074134),(1588,38388006945224996063772752),(1589,15385071003414905503812),(1590,9445687828371732676624),(1591,9445759885970804342800),(1592,609136625549358428175966994566),(1593,38387896273767753061204000),(1594,1720444885033402462),(1595,1589840495839526974),(1596,563005485268770852),(1597,93695551301644764265496583),(1598,10067443733),(1599,1107986125593895081),(1600,9408961004756541432034),(1601,38388006945228844958449744),(1602,140204713001143),(1603,16644374568),(1604,1153058410180960485),(1605,1040432131183132807),(1606,1720444884831944783),(1607,12654961887705280823366),(1608,1540298698834763798),(1609,29319919527919614859411478),(1610,1026913082138239016),(1611,572025878662602781),(1612,210564866326620),(1613,4686035998008270110749),(1614,131404995559591),(1615,1148557009711120574),(1616,29319919505400513654079508),(1617,119687567256963715040862274),(1618,127005875388591),(1619,13134644787616139747396),(1621,9445881512302029824157),(1622,196819494387791),(1623,1720444883556876350),(1624,33249297399069380650074144),(1625,12618009843415648559126),(1626,12617996332616766644255),(1628,196271215050844),(1629,37782510954696409709019158),(1630,991333),(1631,31435797993682746101497876),(1632,1585320401322614801),(1633,9113515823514512384134),(1634,139099495530524),(1635,1720444882952634427),(1637,9445881521099733712991),(1638,9445881505702812721327),(1639,1855540226450571272),(1640,267426484283635822124312592404),(1641,1531279404817883156),(1642,1603340847884836900),(1644,117110136520868),(1645,1040457421293019305),(1646,75566940623003906559590578),(1647,1860038328989663302),(1648,1121523316177100897),(1649,123615801299355078483943430),(1650,16040902799),(1651,240186060320548843008305635348),(1652,9445881505701805940886),(1653,1585320401456848913),(1654,1148546562940919965),(1655,29319845718422569682706454),(1656,29319845718422571293335581),(1657,11363577186163293044765),(1658,1031423831812767891),(1660,9445881514501254660255),(1661,2924853),(1662,1855513836359401492),(1663,36875853429410596227792916),(1664,3800484194429417340950),(1665,1540340480276619286),(1666,92918800089233),(1667,125906229543045),(1668,13208945174268498165830),(1670,3837359667077674434568),(1671,12987079838376688615455),(1672,13208337187768711700518),(1673,1044931881915957383),(1675,117110136291464),(1676,8120631337),(1677,92918800089223),(1678,15385134050509878386741),(1679,1387139475247112212),(1680,8120623145),(1681,118209647952019),(1683,1908857),(1685,9003056070092773687460),(1686,25692699239114522872922132),(1687,16913375436),(1688,1585335794821480533),(1689,623995532835148849700872159368),(1695,1400689311288770622),(1697,1044931881915940873),(1698,130306356584580),(1699,631423777755100336306609701014),(1702,136904835580080),(1705,131406002446470),(1706,609136625549358436973200851078),(1707,100616656552071),(1710,4990047236500344315675665480597638),(1711,8523359645637123842215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e40c284ad1509 0x24fc41c89230836 0x4541c0cbd910b2 0xc4431f82070516) (w 0x3e4015847d061e 0xdac08d8380840f 0x11f401582070876 0x24aa103c30f0622)) (q (w 0x15ac4d789350fb2 0xa2c02880530416 0x1e1c30e8629182e 0x81c2b281af055e) (w 0xac07c863f0266 0xc3c181831108fa 0xe0668d828a840f 0x15940d782af0c52))) (q (q (w 0xc4401580f90c7e 0xe02291c207061e 0x18fc1578629051a 0xc3c188802b01f2) (w 0x10ec46d8136851b 0xf2c1c484c708b2 0xc4407c863f0782 0x12345e24381861e)) (q (w 0x10ec076814f077e 0x23361038d168aab 0xa2a2aac63f0aa9 0xa2e07c863f11b6) (w 0x10aa07ec38901f9 0x1a7431543898bca 0x234c491469d8d42 0x20c2350cbd9127e)))) (q (q (q (w 0x195a46dc30f197a 0x15c646d81890ae2 0x20e45e2c1891031 0x1b0c1c486a10ae2) (w 0x20e21c4c30f0622 0x195a2b8c30f11b6 0x15c4256893f17a2 0x3f41dd83a50712)) (q (w 0x15540a5833506b6 0x1a4145843b01da 0x2334104820300e2 0xa341c08a79135e) (w 0xc0c18782070a46 0x3e431f830d0622 0x3b623e84730056 0x1ac207ecbd913dd))) (q (q (w 0xcb450842078bca 0x2e6a104c10d09ca 0x25644b285b914ba 0xa3669382108517) (w 0x1a43d185650aa9 0x24421c0c0f90266 0xa340e883898fb2 0x29e4187802b0702)) (q (w 0x245c48a8303135e 0x243a146c47d01da 0x1a43d18565197a 0xac076847d122e) (w 0x46c08a87a28703 0x3b41468381026e 0x3352015c02b01f2 0x62440f40ed9972))))) (q (q (q (q (w 0x61c3ff428d9002 0x2d3a146c28d030a 0xe06324856b0b62 0x34004800f0f85) (w 0x1acc5204523902e 0x141c4e089528aab 0x38a350c4a50ae3 0x32323e1c107021e)) (q (w 0xd0c5b347ff8c02 0x205e0ea8bae9003 0x17d42fd82250f81 0x207e1a88b408f83) (w 0x59412c82370da9 0x44a11bc17d02f6 0x96615f82bd007a 0x278236acb490d31))) (q (q (w 0x14c429783d50b7a 0x137c34943d5831a 0x108c00448cd8cde 0x189422c4423884a) (w 0x6341e844258c22 0x18960c686c487a3 0x1b22001c18d0005 0x63452346c5831a)) (q (w 0x1b4e0c686d28d93 0x1b42366c18d0d99 0x63450546d1831a 0x1c9e0c6872691b7) (w 0x1b5a390c18d0e41 0x63437646d7831a 0x8560c682148ddb 0x2782473c18d11cd)))) (q (q (q (w 0x63453649c1831a 0xf5e0c683d693c3 0x3022505c18d19c5 0x11cc484418d831a) (w 0x39c4f74a4188fa 0x166c2ce891c948f 0x39c07789ee94bb 0x1b4438781cc94db)) (q (w 0x1b4438781ca9683 0x11820e5c0c1185a 0x29043b5470f8216 0x25ac16c476b8caa) (w 0x7542cc85629693 0x282c1dc4b4f8a42 0x199432088c496cf 0x106c36a4bd18eca))) (q (q (w 0x303e20d85fa9813 0x32fa60bc4d50d31 0x190c4984c298a3a 0x343d14c3f8c82) (w 0x323648a800f0012 0x32a63348c99140d 0xec265bc6d30771 0x32fe2078cb9871e)) (q (w 0x177c1958d3f14cd 0x66c15045df838e 0x844012820c9993 0x283e3118a0e99af) (w 0x338e5548603149d 0x5425b9cb730a59 0xb5a67bc0d10922 0x342e314861b024a)))))) (q (q (q (q (q (w 0xe4c1ca8a0b06c9 0x44636281109a2b 0x345e26984cd159d 0xb4c16b81cf14f9) (w 0x7b43584a7d8c8e 0x34961b88cb69a37 0x31e24bcc65112f1 0x6fc5ce4d278336)) (q (w 0x34a623f8914973b 0x24d269ac47d11ed 0xc429d4d378cae 0x16cc2d783c10a72) (w 0x34e63288b4e8063 0x23da69dc0490749 0xae269ec47d0fbe 0x140a69fc66909aa))) (q (q (w 0xf1c49e8c610686 0x16e42274c618796 0x714533444f8966 0x24f43208c609a83) (w 0x3234483842f1042 0x11f423f847911ee 0xc841e583c70782 0x35263ec893498c3)) (q (w 0xc24b6c66912d9 0x34da018c62f08e2 0x266a6a5c88d0af6 0x353e13084d50836) (w 0x311a6a8c5c11381 0xf046a78d5988f2 0x22342bd83cb078e 0x352c69485d31a96)))) (q (q (q (w 0xa7c3038a9a9a9f 0x1df43b986e1140a 0x23dc21780df0896 0x16bc34684950976) (w 0x1f4a25dc62f0b6a 0x1354607841b14de 0xf2c1e383c1191a 0x1d425d47d3892a)) (q (w 0x1a342e9857b0fa6 0x20dc31785b50b5e 0x11d423884c28977 0x1a3445384bb188e) (w 0x353c49c83170622 0xf1c1e085b504c2 0xd6444685af0796 0x11c64908d4b0c5e))) (q (q (w 0x24f423ac6410d51 0x16d41ac8d4b08e2 0x11d2238c3530b62 0x78c16a44758d72) (w 0x1f4e2ba86568977 0x16c41a98475126a 0x20de44684710b6a 0x1f4e23887d31119)) (q (w 0x66c38989ed1349 0xb545ea82d69a97 0x353e09282d297ab 0x2df635e8b7d1271) (w 0xf041e383cb1ab1 0x356e3e989351ab3 0x191c5ba82890975 0x7144e78b628977))))) (q (q (q (q (w 0xd4c2a284bb117e 0x20dc49e888d043a 0x1f4c49a44bb88e2 0x40469e44bb8976) (w 0xc5c2614d3d8336 0x2df42d086649ac3 0x185469e82d3037e 0x1f4c49a864717aa)) (q (w 0x15141a9821d04c2 0x356c41b893d0a4a 0x11c444684bb114e 0xb7c6a581f8843b) (w 0x66c10e88bf038a 0x15d413084bb114e 0x352210ec88d08e2 0x16d42d8835308ea))) (q (q (w 0x12ee079813688e3 0xf04261c47f0985 0x16d42d7868d0796 0x24d431686bd062e) (w 0x24d423e89390fb2 0xe4c1d847d38fb2 0xc41b78907106f 0x16cc2d7859d0e62)) (q (w 0xc460e8ac68063 0x1f2c3e689651476 0xf042bc841f0bf6 0x148c2e983cb078e) (w 0x34dc1e083cb078e 0x9e41308579127a 0xc63e98471043a 0xa7210eca290401)))) (q (q (q (w 0x66c13f82011452 0xb741c68af088e3 0x11fc3e88c8c8a47 0x16d4316868c8fa7) (w 0x129469a488d8b5e 0x2b1c2dc866912d2 0x229e1e383c10796 0x1af4446847d1ac1)) (q (w 0x106c26a88a71272 0x165c49e847f191a 0x2f6449a84750fa6 0xf1c1e085b10b6a) (w 0x24ac1a985b30796 0x356418c40318062 0x2bfc29c40318062 0x3bc09b43198a76))) (q (q (w 0x22fe0838460914f 0x22a578c649193d 0x12c45674aff80ea 0x38e36680e3093e) (w 0x4da5bec28905a9 0x223449c4d3d823e 0x1d6e369875a911b 0x2232445c3931115)) (q (w 0x3412446c495094a 0x222a6a4c0e7022a 0x2702445c95b140a 0x16044374d4b8bae) (w 0x3186630835a90df 0xf1c1e087d31256 0x16c401885b30796 0x24ac2e98ca8878f))))))) (q (q (q (q (q (q (w 0x24f42d985b10fa2 0x1b0448a84a50d72 0x34d41e386bd1272 0x1c721e3c479120e) (w 0x11f426145b192b6 0x16bc34683cb0782 0x1af418b862d0b6a 0xf2e53787ba8783)) (q (w 0x2e32261c7ad0a59 0x31e41ba8a9f0a4e 0x241c47b888d085e 0x16e42b6847908fa) (w 0x198c1e08939078e 0x7a42a743c1878e 0x149e4ac87b719aa 0x31821e0c3c11a51))) (q (q (w 0x24842cb892b0062 0x2a6a018c3c70782 0x28d43db89450c0a 0xf0626a8a070fee) (w 0xc61e386630061 0x106c1e3c4d50a0d 0x14b456f83b08b5f 0x16f42dd89c08b67)) (q (w 0x1eee4ba88c88b6b 0x2a8c54f47d392e6 0xe4c1e8488d8cfe 0x241e51c8b4491ef) (w 0x1fdc30287b71535 0xe4c2e98b45120e 0x24560cd829c920f 0x34da490c04f074d)))) (q (q (q (w 0xa0414e492b8062 0x13642ee86929273 0xdd424e8c4a927b 0x1efe36b87be9473) (w 0x6760ce837b0a61 0xdee39081c30d99 0x29be4e0866d0d01 0x2d1256fc5db0e41)) (q (w 0x1bb43854c4b8cd2 0xd6a630c1cd0e17 0x10bc5574ca98676 0x34460df8d10955f) (w 0x2d14694c5ff0a9d 0x7144454d358ba6 0x356603788a69a6f 0x1b326adc2490bf5))) (q (q (w 0xc37b4d61821e 0xdd44dc425984b2 0x358e07086cc9373 0x24ac018858f1269) (w 0xfe41f785fa8063 0x24d608786d29257 0x138c22f83f518e9 0x1b4c51c83b89acb)) (q (w 0x10602081fc9acf 0x159a3a6c74d0661 0xe3c1dc4d69837e 0x35b6187882e9ad7) (w 0x35be1bb838f196d 0x17d26b8c33d05ad 0x159a1f6c3ed07ea 0xce410f4d7383be))))) (q (q (q (q (w 0x35d601882d70666 0x37424f84b1196d 0x30f600a8c3c8963 0x1c826bbc3710771) (w 0x19c4609426384c6 0x345433789aa9827 0x10bc1ba83711ade 0xc946634d1581b2)) (q (w 0x9fc0cb8542998f 0x359c1b245438336 0x9943904d798da6 0x12745674d7b84d2) (w 0x99c1314d7d895e 0x99e6bd81f884c7 0x26aa6bbcd77088d 0x78a176c2bd05da))) (q (q (w 0xe546b74d7f809a 0x10343584d8186e2 0xec0204d838302 0xf401b81fc8083) (w 0x302a01bc04108c6 0x22e4020c64d067a 0x361e02c81fe9b0b 0x154a6c4c1970549)) (q (w 0x362e0e28d410d22 0x3636326833d0d55 0xeca6c7c05b157d 0x154a6c8c39500b6) (w 0x1346614d93838a 0x365609087709987 0x2fca258c0d70961 0xc419b4bf3820e)))) (q (q (q (w 0x87e018821e866f 0x1d2a19ac0310669 0xc454c474b8062 0x8be018822e9533) (w 0x2922184c0310611 0xc453c4a498062 0x2d960188b6494f3 0x2c6a5c3c031170d)) (q (w 0xc40f64b1b8062 0x2ec60188bb083db 0xc6a5e0c0311781 0xc45a1431b8062) (w 0x1dde01887769687 0x2cea5bdc03116f5 0xc446c4b3b8062 0x26018800891b3))) (q (q (w 0x3213bc03104ed 0xc4007400d8062 0x2ea60188ba8801f 0x2f72642c0311909) (w 0xc46554bdd8062 0x33b60188cec9957 0x108a4d7c031135d 0xc411b44238062)) (q (w 0x29f60188a7c846f 0x2aea68dc0311a35 0xa1417640318062 0x2aee0c4851085db) (w 0x29e26cbc1150ee1 0x366635d835b04a2 0x1ab46cdcce50301 0xcf41568bd49b3b)))))) (q (q (q (q (q (w 0x6025eac2890c9a 0xcec16982d71986 0x227a661c289023a 0xc8c2734d6d9ada) (w 0x14ca273c9e11382 0x4ec0624d9f8b72 0x4ee4de8a9e818b 0xfbe1f983ef0761)) (q (w 0xd6c6d0c30d066d 0x36961378a789b47 0xc4c19b4da39b46 0x1c726d4c35b1b4f) (w 0x73c53c4dab933a 0x6bc4028a789b5b 0x26bc19f835a900b 0x1aaa6d7c30314f2))) (q (q (w 0x4741a789bb0c46 0x32ac41849bb8c9a 0x26bc1ad4db190a2 0xc1c6dac3371b67) (w 0x84a6dbc6b5062a 0x26bc5f04db98356 0x14ba5f0c3071782 0xbec0c04dbb8a3a)) (q (w 0x309204ec11b013a 0x1e401942fb985a 0x36f6301829c984b 0x1a0a695c5991a55) (w 0xe542314dbd9b7a 0x370628e85309b7f 0x87c32483491b39 0xd4410343499686)))) (q (q (q (w 0x33a41a442078c92 0x33a60878dbe8693 0x368a5b6cb6d1565 0x6bc6954d9d8d76) (w 0xc4c6da4dbf8c7a 0x370e35d8db5860a 0x1e8a6e2c0950165 0x87a6e3c0e701de)) (q (w 0x11321a2c34b068a 0x1024281434b94ca 0x20226e4cac115ea 0x340084dcb8842) (w 0x14ba6e6c009001e 0x50c11b4dcf832a 0x1c8e3358722846f 0x3126cacd951185))) (q (q (w 0xa444bc40c58506 0xcf413a835a8507 0x172c0444dd18d76 0x87a044c0330b92) (w 0x28645e04dd38666 0x375e2eb85fa9bab 0x110c6ecc5050901 0x9140e64ddb88b6)) (q (w 0x274a122cb5517e6 0x1b4c6bb4b5583aa 0xea43e044b18962 0x1a408d81368753) (w 0x8de08a823697e7 0x37606e80d70961 0xc5418389af1761 0x374a6bbc6bf0963))))) (q (q (q (q (w 0xddc6924dd38672 0x75c2cc820e9a4b 0x17ce1b285f29bbb 0x194466d8b71169d) (w 0x3843668d7c969f 0x11342238ddf81b2 0xe4c5bb845e9bc3 0x349436985f29bc7)) (q (w 0x2d922f9c37706ea 0x379e5c38de584de 0x37a638e89b31601 0x35562cd8d550acd) (w 0x1c726f5cb710ac5 0x228c46e89991366 0x167431786b69367 0x2b5656a85fa8d6f))) (q (q (w 0x2dc26f6c01d17cd 0x20a45bd4def84b6 0x2a7c5518b3096f7 0x24fc43e89231547) (w 0x61442c4df18622 0x20e42598df09be7 0xc4449f8669061e 0x31526f8c0d5085e)) (q (w 0x1dc400884a7030a 0x45c18887a31092 0x35d2008c11d0242 0x426fac28913ea) (w 0x37d452f81ad08fe 0x37c43238633061e 0x37941ad401181aa 0x227c42186c10676)))) (q (q (q (w 0x335a6f8c4d509ca 0x2f42008663162e 0x9e403c80b3170e 0x256c3c98ceb100e) (w 0x4744a9806f1086 0x20825ebc10117ae 0x25e416b88a30642 0x4dc03787a50522)) (q (w 0x355c23f889f17ae 0x2f5e6f88647085e 0x1a0a6f8c6c11bcd 0x2f5a6fbc669094a) (w 0x11fc44f4bd781aa 0x210a6fdc4d51bf3 0x40408e8c93030a 0x341456888069bfb))) (q (q (w 0x129c6fe80d50cd2 0x1af46ea4ad1885e 0x129c6fe8ad11156 0x20946fd847f113e) (w 0x10bc00888a917ae 0x25046d68bae8023 0x31fc53c4ad18512 0xa24568864717af)) (q (w 0x22b435c8de695a3 0x135c4dd88429bf7 0x37f46b849bb8996 0x35c41478db29ae3) (w 0x11fc44f84a71376 0xcf435c8dfb104a 0x2b4445488ad0c8e 0x4632b842f0022)))))))) (q (q (q (q (q (q (q (w 0x25024ddcd250899 0x1a0c0e78669175e 0x28043f6828914f2 0xc4449f84b3168e) (w 0x2b4621786571072 0x191c5ebc28917ad 0x2b46008830f15a2 0x227c22686b71559)) (q (w 0x33940bf46b7937a 0x1e044de8b8e9ae3 0x2e3e317842f12a6 0x166c4b58def1131) (w 0x191c16c862705a6 0x26ee4de89ba9b67 0x21b6450886d1721 0x2a962ff851b1549))) (q (q (w 0x1adc3c04b918aa2 0x10bc5c0871d094e 0x28043f68df68d6f 0x379a6fbc4a50896) (w 0x227c6fb88ab0d7a 0x37de2178dfb1be2 0x12cc33485b91595 0x37ee31789d71142)) (q (w 0x1b043b2859d1579 0x227c4758a06957b 0x1dcc5658981157a 0x10bc2598b470cd2) (w 0x2ab45b6844c957b 0x1d94475859d1142 0x228c55e88ab0d7a 0x2af632b88a9085e)))) (q (q (q (w 0x1b0444f84d51941 0x7546d987650202 0x1a3c6fd8abd0b36 0x2af632b88a9085e) (w 0x272c2658101171d 0xcf430786151006 0x1adc264886c96db 0x1d942cd859d1146)) (q (w 0x22b419e86b916da 0x22a46fb8825157a 0x4632b801115a2 0x228a264c59b14fd) (w 0x1ade5a2869319c2 0x27ba436c98f1735 0x2a8a55ec1150236 0x1641d94ad18966))) (q (q (w 0x2ce43e44b6d95c2 0x2e3e0868cb28f93 0x27ea278c4f10fe5 0x27ba4fdca9f0836) (w 0x13e43f94ca180d2 0x10bc6d58a9e9967 0x4dc03789ee9b57 0x33a406e4df797e6)) (q (w 0x1fa44ad89c71bf7 0x36bc5ac8b690fc6 0x138c26f84b3085e 0xc3c41c84b30572) (w 0x25043348a3710b2 0x116c22184811b3a 0xfdc1c78cce9b5f 0x230444b8dae9bfb))))) (q (q (q (q (w 0x2eea6d7c6570022 0x34925ddcdaf0cae 0x17fc2614daf820e 0x16e454f8aa30ef2) (w 0x2eea6ffc4b30987 0x129469f4e0188fe 0x166c2f28c809a7f 0x34fc568882e9c07)) (q (w 0x20ba568c669085e 0x130a6ffc3751bfe 0x37fc1ba84a5085e 0x37fe700830f085e) (w 0x381603780690ee1 0x14c438e801b0f85 0x26f44ac895b089a 0xe4c1d8875f0eba))) (q (q (w 0x16ba3e1c42f0a3a 0x2ea442d4e07894e 0x6240c2899f1036 0x26f43ca8e0713f6) (w 0xc3c41d84a7153e 0x10bc7008dff1232 0xf7c2e7499f9776 0x37fe331821293f7)) (q (w 0x27ee29d823913f5 0x167431987870a7e 0xe4c5c84e01835e 0x377410788bb037e) (w 0x1e443b98069140a 0x380406a80f5168e 0x16740d785650966 0x18cc21788b9104e)))) (q (q (q (w 0x256c6fd8b46904f 0x1e4c26684d3137a 0x10bc28889c30f2a 0x1ae463749c38966) (w 0x2e460c4818510a2 0x2d1c341866b01b9 0xe3c1ca89bd12ca 0x2e4428889c30f2a)) (q (w 0x243c69f89270836 0x380441884b308fe 0x351429d40dd885e 0x1e545c88a8c98df) (w 0x2d1c69f89bd124e 0x10bc418890f0966 0x84c1ac8804951b 0x201669f87a300d2))) (q (q (w 0x8bc1c9851b0aa1 0x83c5028911037e 0x2d1c03487731bba 0x1674217882f0f46) (w 0x83c68889309bf7 0x34463c580691bba 0x2a94688859d1755 0x12942258773140a)) (q (w 0x2a342ce88051bf6 0x35407480f508fe 0x18cc44b842f01ba 0x2eec4cf830f104e) (w 0x29745d540dd8022 0x2e4420d89c30726 0x11fc4878d3f124e 0x209c06e81af1062)))))) (q (q (q (q (q (w 0x2eec0088897061e 0x146c11740dd933e 0x112c3b98a050aa2 0xe4c23f8919094e) (w 0x3d43b88ddd125e 0xc2441d8e0101aa 0x84c10781bf0496 0x16740d785651c0a)) (q (w 0x10bc4cf80dd124a 0x337c3d340dd9776 0x14b42f783b0845f 0xec42668dae8613) (w 0xe4c4a289470e3a 0x38a402c42f19d2 0xecc54f83ef002a 0x256c54b8a011516))) (q (q (w 0x41c08787a70f5e 0xe4c61487df0a62 0x38e1ba842f0a3a 0x2a7a06ec31101b9) (w 0x26fc2d743ef937e 0xf024a3ca9f104f 0x230c45b88bb0ba6 0x270e2dc85b2933f)) (q (w 0x14fc29d802f1a89 0x186430e82af151b 0xe6c0e4872e954b 0x2e4635c89308e5f) (w 0x22a25ddc5bf1aa1 0x227c32b8cdf88fe 0x228c20d88049a23 0x351632b88a90b36)))) (q (q (q (w 0x7943e885d1181d 0x83c10982610496 0x75c58088a29aa3 0x35461078d51037e) (w 0x1640388ab510d5 0x31e40ca8d50956b 0x1f3c50286571152 0x256c3bc8ae11a8a)) (q (w 0x22542178a9f0ee6 0x129455a8011112e 0x146c60c4ab581ba 0x2a7c3bc87ad156a) (w 0x22842178d11094a 0x6f255ac0dd155a 0x8441158d55000a 0x8ae308860d041e))) (q (q (w 0x306625a84bd001d 0x2ad606e8ab51155 0x34fc45686411835 0x4444a847f113e) (w 0x2ad4317859d1156 0x2ad632b80dd1152 0xe940e885ed0ac1 0x111a60dc6431aaa)) (q (w 0x23441084b8d971a 0x34461a1880291a3 0xc244d94d459086 0x10bc4508aad0a3a) (w 0x337a184c8dd1146 0x13224d9c65701ba 0x2b841848d518d7a 0x254c3c0878512b2))))) (q (q (q (q (w 0x195c4548ab50c5a 0x3744d9889f09aa 0x2a7c65f883e8613 0x1e1436989bd15c2) (w 0x25146f180170f02 0xf52071c42f01c6 0x1d7465f4daf8bfe 0x35444514cbf87ee)) (q (w 0xc24083810f01c6 0x4444a889709aa 0x195c4548ab50c5a 0x2ab445089b3113e) (w 0x129c09d40e381ba 0x106c56c87c30ebe 0x1acc26488a311ba 0x10bc55680e3115a))) (q (q (w 0x18b40088895112e 0x227c32b88a9156a 0x38e06e88a11366 0x125c5f585d10f81) (w 0xec42d788dd0946 0x256c57087cf0f26 0x149432b88a90f0a 0x237209dccbf0836)) (q (w 0x22a43168af71aa2 0x2a6a184c8ad0cae 0x3032359c8a311d6 0x1acc5f58a210ba2) (w 0x1fec1b786b70bfe 0x29dc09d87b90f9e 0x22b426a83090f0a 0x22a420d867b112e)))) (q (q (q (w 0x18b4501413b8cae 0x38c2ce813b0613 0x2ad400886571152 0x4606e89b3113e) (w 0x1ac206ec9b7088d 0xe545bb40e38bd2 0xe1c524413b99d2 0x1ee43fd8b2c8d67)) (q (w 0x177422f878514ee 0x2a822eec39909c6 0x1f0e2ce81af154a 0x32ca44acd5f0ac5) (w 0x18cc3e148dd89fe 0x23ae1ba8b8c8f87 0x26ce26584d71a89 0x1f7c3c089bd10c1))) (q (q (w 0x14741ba842f0e3a 0x113414c85308fbf 0xa664de89590c16 0xee40ca8a0b1851) (w 0x1641f881bf041e 0xecc1d88b01185a 0xe4c14c875f0f6a 0x44217851d0fbe)) (q (w 0x3646bc43f186ea 0x113429683ed072a 0x271c3d587cf08c6 0x1f8c3f487eb12b6) (w 0x2d5c5cd87df0346 0x16e44b184af06ea 0xe546b34531885e 0x28043e5846307da))))))) (q (q (q (q (q (q (w 0x1e9c3d7895912b6 0x334429680d901c2 0x258c25785310bfe 0x14c62dc842f06ea) (w 0x10aa430c11b1b2d 0x7546d949b78ba2 0x294e6728a529407 0x1ac2552c5e30749)) (q (w 0x60255ac18119ca 0x145411b4a5394a6 0x32da57bcdf70a2e 0x35457b4b57872a) (w 0x30360ea8d5496ef 0x117a659c34514f9 0x1eac6e742b38566 0xb4c352896a9a8b))) (q (q (w 0xda26afc1d512f2 0x26744a24d6796de 0x35e62cd8d5e933b 0xdd420d83930695) (w 0x1bc525434b885e 0x14ec1b38a4b87be 0x2ca431382910a7e 0x92e12581e49653)) (q (w 0x4da6cbc213041e 0x1e1406a8ae1164e 0xe4c217871d1702 0x373e0df82c0964f) (w 0x20126eec83f088d 0x1dcc3bc895b15c2 0x270451c8922900b 0xcbc2e885d91a72)))) (q (q (q (w 0x2f2463a8c13125a 0x2abc3fd8b35168a 0x1e0453b89bd12ca 0x47442c84e512a6) (w 0x378e334838b0202 0x248c496859f07e1 0x2fdc3fa43f18cae 0xc844f78bc91aae)) (q (w 0x1dfc169829110b2 0x12741f881d512f2 0x248c1ba84c3095e 0x20e46ac838b085e) (w 0x195c00886691552 0x4a45238af687e3 0x6445a74a479ab2 0x1394483892d03aa))) (q (q (w 0x20e41f88a4710b2 0x25043348de31552 0x195c00889170d76 0x7544b589d28323) (w 0x244419085d10b36 0x1fec5a28bc918ea 0x19a4272895314ee 0x1b0442786b91236)) (q (w 0x20ba1f8c101023a 0x27f45b28a479552 0x1ae448d86690676 0x213c272890697ef) (w 0x280c334891117ee 0xfc436086b91236 0x1a520c8c0110322 0x2abc3fd8b3513c2))))) (q (q (q (q (w 0x29dc27184df0fc6 0x241c1c98b390f02 0x19a421785d30e3a 0x248c0d8820a87e3) (w 0xd645b2853103a2 0x2aa441c83f1125a 0x404334838b0022 0x28dc42c8abd00de)) (q (w 0x245c32b86bb1282 0xaec34a4bf78cae 0x1dcc50289810aa6 0x137c0838d25089a) (w 0x241c1c983f109c6 0x378e334842f0ba6 0x166449183750ef5 0xd641058d13032a))) (q (q (w 0x1a46f1892d03ae 0x2bdc07389ef006a 0x2aa441c8d5916ee 0x19a451b885917ee) (w 0x245c46086bb1282 0xe2c32b8011085e 0x14c4008477b8322 0x148469945318202)) (q (w 0x14c448781b115ef 0xfc448886610cc6 0x1e8c03781010716 0x28dc427811b022a) (w 0x1b0445b86b91236 0x1de2298c1910ef6 0x378c6f08c7d16da 0x137c083810f1a4a)))) (q (q (q (w 0x241c1c983f109c6 0x2db6334838b085e 0x4ec3748a631bc1 0xeec60d413b885e) (w 0xdd448785211492 0x107c6fe813b06de 0x34145f980591022 0x213c1c5845b026e)) (q (w 0x246c5b68911146e 0xd64108413b8022 0x4ec6e3813503ae 0x2aa441786610cc6) (w 0x246c5b689110cd2 0x14c436088b70d72 0x4ee00881910ef6 0x333a0c8c2610bf5))) (q (q (w 0x14c62e983931672 0x27023bdc5d91381 0x335a5bbc4af093a 0x2fde1ac8b65039e) (w 0x195c09d8997127d 0x1a8620d86a08277 0x4ea60dc3750985 0x5a44c34ccf9bb6)) (q (w 0x2bdc6cb498798aa 0x251257bc62f0362 0x3782236c41b08da 0x133422e8d2514ca) (w 0x1a82532c42f09a6 0x116c080811d17de 0x2e4420d8b2699af 0x1a8435c84d51406)))))) (q (q (q (q (q (w 0x1bc6ff4d33894a 0x9d4148878b0462 0x2ffc0948cb305ae 0x116c26b84d517de) (w 0x4a632382b10d72 0x11b452e8b291239 0x8c4252842f1836 0x75457d8a7d05ae)) (q (w 0x29f6323877f0676 0x280c42989871721 0x261e252842f08da 0x19a450385ef1595) (w 0x261a57dc4a5085e 0x4ec66786b914fa 0x1ae466b8d330252 0x2bda094c13b199e))) (q (q (w 0x29d426149878b3a 0x1e2c0378987124e 0x13545f7811b022a 0x1a84252842f08b6) (w 0x1ae409484c38202 0x1e2a53ec13b199e 0x20f403787070dc6 0x37c09b8d0517e6)) (q (w 0x65415146e381aa 0x17d42db8af78a76 0x1df43bc86e10f9e 0x14842e886e30896) (w 0x2e4452e862f17d6 0x106c60d8b27124e 0x1b8e2528011085e 0x41c532c10f14c9)))) (q (q (q (w 0x231413f841b0dc6 0x116c26584d517de 0x281a371c6b90022 0x1e4c5f589810ba2) (w 0x306c2d7899f1172 0x1294282842f1a7e 0x1e5457d85069653 0x112c3b989bd1302)) (q (w 0x2c1a57dc4a5085e 0x111c583c5f506de 0x2fac4de87cf0ba2 0x249c5c887950f32) (w 0x106c60d846d0a0e 0x1ae421786e31652 0x29f409d84a5199e 0x2fda094c38b0252))) (q (q (w 0xac408b8d950cc6 0xec401d88728dc7 0x2f1c4928cbf17ce 0x2b843c089bd085e) (w 0x1dc253ec41b0f0a 0x46c08a8e05130e 0x17445f5892e930f 0x216c1968c071042)) (q (w 0x442178a7d130e 0x1b8c4618a770ff6 0x1e044de8a811076 0x44217810112a6) (w 0x26c426a8ccf0716 0x1b8e09d86570252 0xe4c4a285ff191d 0x174c26a8821920e))))) (q (q (q (q (w 0x1ae4501892f130f 0x171c33887be9407 0x17d43498225184e 0x16bc2e884a3181e) (w 0x1e4c3fd852517d6 0x256c53b8a7d0f9e 0x24bc20d84d50f0a 0x62a2e3c42f130e)) (q (w 0x1e545f3850f00ba 0x11343bc89bd15c2 0x35bc3828a0b0da6 0x129c2518497107e) (w 0xe3c20d838b085e 0x26f42f98446892f 0xe3c24b85070f2a 0x117c6748107021a))) (q (q (w 0x106c4c385c712a6 0x9fc26a838b085e 0x1b8c50184a39186 0x195c21781291362) (w 0x4a6667813b0022 0x14b209dc4d515f5 0xdd43ef8dab0cfa 0x1c743c089590a3a)) (q (w 0x1d1446045c7885e 0x20e46f38a990be7 0x17aa33ec6691552 0x3634354881709de) (w 0x374418f8a93051e 0x2da44a0864d067a 0x379c41c86e701be 0x20e2277c93f052e)))) (q (q (q (w 0x19f455489af060a 0x19246b8467d8cd2 0x26bc5a186ad05ea 0xfec1a184f304ea) (w 0xd4c54986aa8dc7 0x1ba440c470584ea 0x6fc105805900e2 0x1c141ad8321058a)) (q (w 0x132c27086491b02 0x2e040628b51125a 0x1b8c42c810d1316 0x256c57082a3032a) (w 0x1dcc3bc8ab90dc2 0x37c05784b30efa 0x25046e188390dce 0x13bc460827f0cfa))) (q (q (w 0x24fc4708297085e 0x138632b80110252 0x13be22589bf0a0d 0x116c22184e10901) (w 0x19f60c48b2a89c3 0x1d92371c6471819 0xb623a2c59d0c5e 0x1c945b947bf822e)) (q (w 0x2ee4115472599a2 0x184432381d50dc6 0x1d142cd84c9137f 0x29f61a789489407) (w 0x2bee2ce862f0cc9 0x2e32594c62f0991 0x16e406f84b31712 0x37c44198b7386ea))))))))) (q (q (q (q (q (q (q (q (w 0x379c4174b899222 0x113e06f844e971b 0x14741ba847f171a 0x2e345018b88971b) (w 0x2e2614b842f08b6 0x24425c6cde51531 0x2e344274bf788fe 0x1a12568ca3715a2)) (q (w 0x16e45b2882f01be 0x22dc568891b1c06 0x18441ba8b8908fe 0x1c92342cbf70992) (w 0x171c08085b906ea 0x1a1428e842f0726 0x171e27081290022 0x10bc2e384a51835))) (q (q (w 0x1a163868d168b8f 0x36340ac81cf1731 0x1c9630a860f175e 0xcdc23a8b991005) (w 0x3552568c27504de 0x205c3924b898c86 0x20c2392c7650c2a 0x26f40578b999bce)) (q (w 0x247426b89450f02 0x1d146548a0310a2 0x303614b842f08b6 0x1d14647c47f121d) (w 0xfc40808b6c9953 0x132423f899f1222 0x32a41c58c8f0c5e 0x4409484e10b8e)))) (q (q (q (w 0x2db62ce8c8e87e3 0x18bc332864108cd 0xfc45b6cb6d191e 0xfc62e384e10252) (w 0x267a5cccb991171 0x2e6431787450992 0x19a42828d3f1552 0x171c27081290022)) (q (w 0x2a4c568499f87e2 0x280c606827504de 0x36c2568c29708b6 0x201426584d7015e) (w 0x106c252842f08da 0x1f3c0c883fa981b 0x2a04678877910a2 0x380c2e88b651062))) (q (q (w 0x247433286110fa2 0x2b4445c8c0d14ba 0x10bc493841b0c82 0x267c252838b0022) (w 0x4a427083f10b8e 0x3645328b268323 0x130c23688050896 0x2f443208c3f0836)) (q (w 0x167431787450cca 0x4a4008842f0322 0xfc4252838b09c2 0x379c41d4191933e) (w 0x280c49783931556 0x2464251829708b6 0x1384094801108fe 0x37c1a543f18322))))) (q (q (q (q (w 0x280c4978de71076 0x11fc48c829708b6 0x132c0c484488947 0x84c13c87051036) (w 0x129c06f82a3032a 0x166c264822b03a2 0xd2c5f3892f00b2 0x128c461827f0836)) (q (w 0xa5c22d852506ea 0x1df437080df0c82 0x20ec540877915c2 0x10bc23f89191b6a) (w 0x250c3208afb124a 0x4a4008819107e2 0xe6465b412989c2 0xe344db41918736))) (q (q (w 0x4a435f89168457 0x12021a5cddb0cae 0x22c44a943f18d7e 0x1afc26a89168893) (w 0x1a5a251c67b1362 0x47442c44c38fea 0x27e430382a289c3 0x36dc5ad88588b8f)) (q (w 0x4a448b87059aee 0xe6c57648b18cae 0x36dc4a041c98392 0x195c09488b109aa) (w 0x22c61d2856a8737 0x37c4cfc3171071 0x29761ba844c936f 0x254c3c089bd136e)))) (q (q (q (w 0xe6c0948011085e 0x282c41f439b8cae 0x195c6ea88c094cb 0x434258885895a3) (w 0x4a41cd810115a2 0x2cb21cdc6570696 0x34ac49685d30322 0xdbc1518195003e)) (q (w 0x2d4422683d3093e 0xc5c41c80df018a 0x248c31a88e1085e 0xcb4008827f0736) (w 0x26f43c486e11282 0x1fec3c287b90f02 0x2304086895314ee 0x35dc42c834b17c2))) (q (q (w 0x4a448b87051b6e 0x135c541401f8cae 0x129c25888590323 0x230418b883901be) (w 0x4a4008801f17c2 0x250200fc34b0cae 0xd2e26584d510ee 0x21621cdc0411281)) (q (w 0xec21a5c4d70696 0x29942234877872a 0x2a2c24b85ae9507 0x1dcc4de895b0f2a) (w 0x4a435e801e892f 0x2b462648bf68253 0x2b42410c5d31041 0x21dc4394b278c5a)))))) (q (q (q (q (q (w 0x1e043c289bd15c2 0xd9243bc375085e 0x33fc1bb83750da6 0x256406e4b519a5a) (w 0x1f7c3c08667137a 0x14741ba842f0e3a 0xa6433380dc8fbf 0x72a06ec9bd12b2)) (q (w 0x1ed458089990bae 0xdd428e87df01ba 0x72e0708393085e 0x1ed456c85ef1331) (w 0x147466880dd0ebe 0x37c41e429986ea 0x132c2e885548bdf 0x1e043da8a8b1566))) (q (q (w 0x10bc28e837501ba 0x15561c986410c5a 0x32a44ccc47f116d 0x18b40f381cb1567) (w 0x72c14c8ab28397 0x2c9c1c9838b085e 0xdd406e41cb8c5a 0x10bc4c340dd8a3a)) (q (w 0xa645f088ba8533 0x1a12559c62d0992 0xec44a282fb082a 0x3743af87810f6a) (w 0x10bc28e87df06ea 0xe4c094801103ce 0x2a04265899c81bb 0x3744938b991b0a)))) (q (q (q (w 0x3760948011085e 0x37445d8c851261 0xe2c5598bd10b3a 0x4a40e5862d0992) (w 0xc5c41e40dd8022 0x1e044de8a810397 0x1904258885d1316 0x249a17dc42f15f6)) (q (w 0x12c442e46859b6a 0x18b43ef8555021a 0x129c06f81908aab 0x1a14258883110a2) (w 0xe4c14c82fb0aaa 0x64606e80110252 0x2a0417dc3171065 0x135c2308781137a))) (q (q (w 0x64425886af10a6 0x4a42648011085e 0x64606e82b10c5a 0x13540868b95180d) (w 0x127c06289ba8d0b 0x1cbc2ee87890f02 0x434196898b1702 0x20bc25880df109e)) (q (w 0x44094842f08fe 0x3740c883930716 0x18b40948ad1062e 0x15545b640c58322) (w 0x3740c880c515a2 0x31609480110c5a 0x150a06eca05027d 0x2a54230413f8332))))) (q (q (q (q (w 0x72608781c88323 0x117a2a1c47f1109 0x25844ad8a051b16 0xc5c417455585be) (w 0x37c357c47f0bbb 0x1554396829f0fbf 0xe4c14c854305be 0x267613f80c5085e)) (q (w 0x26ee0cd837513e5 0x2a564888c89121d 0x18b421789bb08fe 0x1f7c2a182df04fe) (w 0x21cc08384968fbf 0x32fc43b8ce908c2 0x221c1ba841b131a 0x22240458a7f0b2e))) (q (q (w 0x125e26a838b085e 0x19bc4ad8d8114c1 0xa7c6968b510e5a 0xb7c083810f085e) (w 0x1b8414f498d84fe 0x26344a987891567 0x263616f84d504fe 0x29845bc8d151bb9)) (q (w 0x1cd44ad8ae11402 0x9fc217872d0e66 0x32244184ad19416 0x18b4593c3171066) (w 0xa725adc0df16a3 0x9fc09b805915a2 0x2d6c0cd80d505be 0x2b461c58101021e)))) (q (q (q (w 0x2ae4370813f0539 0x64419287890386 0x364568844912a6 0x135424b82df131a) (w 0x314316842f0fbe 0x125e4ce827f0716 0x1f7e0e1839515d9 0x30a24c6c04f0749)) (q (w 0x191c45d499d8336 0x141a568c66514fe 0x1e542d743ef87de 0x21cc50589bd107e) (w 0x32fc43b8a61072a 0x2c9c1ba842f0836 0x17741c580df0c5a 0x171a439c0df08fe))) (q (q (w 0x11343be86e10336 0x331243bc3750b8f 0x1e5443b85af094e 0x10bc1ba844d137a) (w 0x10bc413844a964f 0x2c9c5a88b5b894e 0x2d4637082a2964f 0x165c23f8877121d)) (q (w 0x21cc593854317ee 0x125c316842f15a2 0xa6614c8543818a 0x222357c0df0d5e) (w 0x1e8c1ad82770a6a 0x45c098828f141e 0xb4c16a81330242 0x12541b781bf0642))))))) (q (q (q (q (q (q (w 0x112c2268553165a 0x29dc4de87b90ff6 0x10bc22f87810f0a 0x4745778bc08113) (w 0x22426584e5109e 0x243c2e985dd02aa 0x191c4428665133a 0xa641c9899908fe)) (q (w 0x18b421785430d5e 0x372044c497018a 0x14bc3d887a70e36 0xcda06ec51d0336) (w 0x125e3558299862a 0x2afa2a1c0df0395 0xcdc3d9455380c2 0x19cc2eec3151782))) (q (q (w 0x72a2a1c5430d5f 0x72e06f85430c82 0x165c4938a750b8d 0x23140808a188a87) (w 0x2a0425388051702 0x106c18b8bc1107a 0x224c48d85431262 0x11fc3168665085e)) (q (w 0x150e06281cb0d5e 0xd6c4ad824f0565 0x2f0414f83350e5a 0x404086885d062a) (w 0xe4c13f81c515da 0x30fc44988c51726 0x72c2a186410c8e 0xa5c1c580c5085e)))) (q (q (q (w 0x258417640898112 0x72e4fb87e0818b 0x19cc35484091581 0x228421789468567) (w 0x261c45142ed913e 0x227c25382ed0b2e 0xc5c1888825115a 0x18b4217866508fe)) (q (w 0x228c4c38df885db 0xbb43218311115a 0x1772044c089085e 0x22604486730c82) (w 0x2d6a176cd5318e1 0x1af4044454381be 0x171e30389f88113 0x67c38545dd9376))) (q (q (w 0x17442fc41cd839a 0x66c1ba85dc8bf3 0xd6c18382768bbb 0x3492385c33b0c0f) (w 0xcb4224435f86be 0x95c169444989ca 0x1f862e887d08f67 0x2292357c6bd0d5d)) (q (w 0x1abc49d48058622 0x37c18b88348d5f 0x165c4c38928906b 0x247c1ba8cd090e7) (w 0x10bc332883510e6 0x1af42d585a70c5a 0x20d604488050112 0x1aba439c2570bd5))))) (q (q (q (q (w 0x244a357c089106a 0x224357883588fe 0x153c15d869a8d5f 0x1e043da87f508c2) (w 0x22f468e88048a9f 0x10bc2d685ab0c8e 0x16b421784d50a9e 0x190449d85ab0b52)) (q (w 0x191c45e86431252 0x22604486af106a 0x2242b6862d1629 0x16ae2c280888a9f) (w 0x1f0c451854305f5 0x30fc48e85931112 0x15e435e86430886 0xbee2d5854f0112))) (q (q (w 0x22417d857917ed 0x87a044c54f0c86 0x17945e042fb8136 0x150e18a833715e2) (w 0xea2224c10d0891 0x254c231869109c6 0xea61b8842f057e 0x153e08781c30321)) (q (w 0x17722d5c0891bb5 0x1d418888a9136e 0x223c21785ab122e 0x16b60448657003e) (w 0x3602224c27f0891 0x25f424f83a9020e 0x2b843e78a01076a 0x1ccc39a896112b6)))) (q (q (q (w 0x37c14f8d2d0e5a 0x2fc441c8061083e 0xc5418383171762 0x10bc224827f10b2) (w 0x7c44780750cf6 0x139428043a98cae 0x9f414f88590e5a 0xab406f8101023a)) (q (w 0xc5c5e088391432 0x25041d488c10ca2 0x7c44780750a86 0xc4445443a98cae) (w 0x16ac48b83a9093f 0x195c496838b0b5a 0x17646d743a98112 0x304c34c86970bb6))) (q (q (w 0x110c1f883a88a03 0x34aa1d4c08908b6 0x11341b782a3032a 0x26f418b883901be) (w 0x254c3c487810dc2 0x2164460810d04fe 0x12c45f087050c6a 0x164c2c2888f1246)) (q (w 0x2242178ddb122e 0x22422d844307e2 0x16ae2c2892287e3 0xea22d6c5431281) (w 0x127c044892d07e2 0xb9404543f18112 0x127e2c88c9485cb 0x274a2eec5911045)))))) (q (q (q (q (q (w 0x26bc108469b851e 0x162e2c589268d5f 0x158a382c583121d 0x1e5428348058bca) (w 0xea42c783f09047 0xea45ec89328753 0x260469a43a98112 0x47450c43f1940a)) (q (w 0x23042728976906b 0xc8419a8dd310b2 0x223c2bc801e90ef 0x251e2bc8010917b) (w 0x1d7450c85551181 0x107c29883b50202 0x21dc1ad8bf100c2 0x10bc555891715fe))) (q (q (w 0x14c62c081e70726 0x1840ff8a29053d 0x9845f881c504fe 0x32141ad88c10f06) (w 0x160429889410532 0x20e445e88a901be 0xc1c18b83111782 0x22449983a9062a)) (q (w 0x245c2bc89868a63 0x10bc29886bf1362 0x1f641d480890cf6 0x37ac2b340898752) (w 0x14c631a89228753 0x20122aac5771239 0x2016324821f0062 0x36ea43bc6511691)))) (q (q (q (w 0x6fc11548bd8aea 0x24762f58af48457 0xda1a2c3450e95 0x32ba01bc7130f02) (w 0x247239ecd410e7a 0x77c1d2491d8566 0x25de2f685630ac2 0x10441fb85d916fd)) (q (w 0x26de2ea8d4a933b 0xd3c08e8d9b108d 0x27de0cb829c9377 0x11020a9c48f02a5) (w 0x27ba068c0d10922 0x43c3ef449180ca 0x26c12e88b08fbf 0x3cc474409f813e))) (q (q (w 0x23a61448d069163 0x1e3a40fc4ff103d 0x1aec400478f8b0a 0x1b261b186c89003) (w 0x319a507c64d1a35 0xe2c0884a298c9e 0x1e762c9879c8223 0x33aa392c6b90e49)) (q (w 0x12cc43d4a7589ba 0x2aae1b08d8090f7 0x2eea04ec00b0139 0x169c2da4ac18b4e) (w 0x16d6087872e8b4f 0x27a2d4c5a9136d 0x19a415c409f84aa 0x1cbe2bc89068573))))) (q (q (q (q (w 0x372000c0010489 0x15e441040dd8aea 0x20862088dfc848b 0x4fa483c59b137d) (w 0x30ac1ea413f85be 0x26de16f8d4087ab 0x272437c37510dd 0x39c11b409d878a)) (q (w 0x8de317890681cf 0x32da39ec2df0e79 0x364a483c41700be 0x188c16e49bf940a) (w 0x13b42784ad18c2e 0x13c6272885889db 0x7fa2a8cc570aa1 0x241c1d94af1875a))) (q (q (w 0x248a1d9c5930762 0x5f2483c92d0ae6 0xd440714af5828e 0x27d45bd40e389fe) (w 0x320258ac28911d2 0x2c9e29085970bc6 0x1d0e0e285810e85 0x2c725a4c7cf0e7d)) (q (w 0x179c1d24b1d95c2 0x22142bf891096b7 0x2de62c8888496db 0x15fe449857f1261) (w 0x2dee30c862705ad 0x1a624e6c9cd1221 0x189c2e882dd0642 0xe3408085670856)))) (q (q (q (w 0x256c4c08a6108c2 0x15525bfc4d50ca2 0x160c41845558b06 0x189c14788048b07) (w 0x20160ea81ed13a6 0x27025cac25b169d 0x2b5428748cd919a 0xace19e82b295ab)) (q (w 0x2d25ccc1db043d 0x51e0a381750846 0x2ea211c0970301 0x25c0c08bbb87fe) (w 0x7546bc8db2981b 0x1b8c02988989853 0x12fc3f946e38b36 0x93410f44bf896e))) (q (q (w 0x26042e889c8849b 0xe343c9842b12b6 0x30ae26a8b050a1e 0x315e0ea86511ab9) (w 0x1744215896b0a45 0x18044ab86930642 0x256c32884d516fe 0x6a454345239302)) (q (w 0x2a1e5ca8d388d27 0x12220a3c079028d 0x122626f84350cde 0x239c21a878f159d) (w 0x13541fb866f88c2 0x189c4e9478f92b6 0xe342e883210ad6 0x118423289c912ae)))))))) (q (q (q (q (q (q (q (w 0x274e328895b1302 0xd9a115c22b1391 0xe141bf800d001e 0xed41b98b5696ff) (w 0xd8c22f4b57876e 0x14c169436186c2 0x2d6e5ad8566972b 0x6360cd81970319)) (q (w 0x30a62cd8c290ec9 0xac444b827f0319 0xeec1df8502831b 0x137c21a846098cf) (w 0x189437880e4886b 0x170c56f46258716 0x35ec20b85fd0bf6 0x42c4734417959e))) (q (q (w 0x10dc45f45c38d9a 0x22fe0cf87208de3 0x2b7e19581c114cd 0xa0a64acb9f08bd) (w 0x103402b4283822e 0x1a6202bc3a10ad6 0x7fa64ac957192a 0x1bc6504ca980c2)) (q (w 0x32ce139835a9943 0x2a460cd8a911229 0xaca65bcdd30e95 0x12dc2e642b38c9a) (w 0x10419e8c671b92 0x12de33986370c9a 0x237425f85c912f5 0x2e8c23245c989fe)))) (q (q (q (w 0x107440a45cd9116 0x5e451781808c6f 0x22a517c095181a 0x18245304ba385be) (w 0xb043028550998b 0x373c2b3455195da 0x333e0e28b0095db 0x179c0ee83a10ad5)) (q (w 0x33461308d868743 0x4344b987bb1421 0x5a408847bb865a 0x5a641a8bc08223) (w 0x1dfa66bc3431081 0x1804122477f823a 0x7141f842458e5e 0x17c414088cc8e5f))) (q (q (w 0x99454889150b76 0x4142e1428184d2 0x56c15245bb91ce 0x17c603281368b87) (w 0x233602f837917cd 0x24d61b086f11269 0x12ac24d83b90f1e 0xd842d783f7119a)) (q (w 0x2a464c08c3312b6 0x150429e85210b45 0xdbc2db81951867 0x18430985fd0402) (w 0xc541a2461384d6 0xe3c3374cff823a 0x34160838d608cdf 0xed41d8801906f9))))) (q (q (q (q (w 0xe3422e8aec8033 0xf6c1ec853895db 0x15f449843d9884e 0x1abc199869a87b7) (w 0x2b6e21c8ada8d37 0x1b52337c66f08c9 0x19445be4d078ba2 0x3043124b7d83aa)) (q (w 0x345637089148183 0x22a4667827f0f7a 0x2f64491888f125a 0x128c12247bd88fa) (w 0x1af433d89b1125a 0x251430489148947 0x1ec43d386e112b6 0x23040cd88bd0696))) (q (q (w 0x248c447892d1152 0x16dc5ec84a3122e 0x25ec15984be917b 0x22f41a582451282) (w 0x11f448b892d1182 0x12fe5ec84a30f7a 0x22c158847d0f05 0x12dc41a891c8f7b)) (q (w 0x9144a0864d067a 0x245c49688c10696 0x128c25f87bd08fa 0x1ca21a5cbd908b6) (w 0x11ec1a544a38dae 0xa34615434b8622 0x76c41a81011966 0xc545e08cb71ba6)))) (q (q (q (w 0xc5c3c185431282 0x1694447834b0622 0x12de5ec89170836 0x106c2d785c30a1d) (w 0x255c53044bf89aa 0x12fc3c9895b1302 0x29ec0df842b071a 0x17440cd871b0dc2)) (q (w 0x170e2c684d51812 0x2fa42ff867107a9 0x170c3d887fd0d2e 0x267426a8c090bb6) (w 0x20622e1c19b0b1a 0x2f645f681890c0e 0x181e190841b0b1a 0x256446082bb0f1d))) (q (q (w 0x17c3ca87930a46 0x29ec10084bf037e 0x170c303871b0dc2 0x24cc47088a90336) (w 0xa022e1c58d17b2 0x1b844ac898107ee 0x23843cf87950f26 0x2302140c58d1266)) (q (w 0x2b843d68a9102d2 0x614396873310b2 0x66c140850f097e 0x135418888a90b86) (w 0x20e420d89230b1a 0x16b45ec888f062e 0x245c1a585a5096e 0x76c5e0416997b2)))))) (q (q (q (q (q (w 0x12de3c985230503 0x143c0c28cff10b1 0x12de26a841b096e 0x2b843d689c51521) (w 0x163439687330e6a 0x1e0c13f891509aa 0xc5c41c84b71182 0x2f6449188a9122e)) (q (w 0x19ec2d283111362 0x5a45ec888f0696 0xd2e504850082d3 0x5a623d847d02d1) (w 0x8225bc4e50f75 0xde406d807700ba 0xdcc4e040218346 0x169c1ea852d033e))) (q (q (w 0x2fa434b85db0bfe 0x17aa02ec5850d32 0xdd45354077880a 0x106c60a43798b0a) (w 0x35e44f48bd0897f 0x27e2280c1d50b36 0x16341ba88750c12 0xdd422745238336)) (q (w 0x170e519844a889f 0x18921bdc1c106f5 0x1b345678d7d0942 0x164c60744a18716) (w 0x1b5e6a682108c0f 0x158c2b0805503c1 0x1ca62728cb480ab 0x17ce04485f3127d)))) (q (q (q (w 0x1e0e06f89f1015d 0x27ca3c7c4f31955 0x1d823ddc19906ee 0x161c299476184a6) (w 0x1ef6030880c8a67 0x21d644d80891139 0x22f6484808913b5 0x30c24bdc47f1211)) (q (w 0x2e642b549e986ea 0x164444049f98a42 0x235a2c8c47f11f2 0x242246bcc470112) (w 0x195a504c08917b2 0x164623f88f90b22 0x1afc5f084771412 0x82a35fc47b08fe))) (q (q (w 0x176434c4a0984de 0x12e456d469989b2 0x20de2bc883694c3 0x15820d0c1a10a5d) (w 0x29ae32185210b2e 0x2ccc3fa85270fed 0x16e428e8c4b0ba6 0x86410d827a8a4f)) (q (w 0x22d404488b29523 0xe4c2bc85cc95b7 0x4c44fa45cd92b6 0xa2416a82d903da) (w 0x2e665f588f09667 0x1dd44fa81ed174d 0xa240ef81db0aae 0x2f46187882a974f))))) (q (q (q (q (w 0x17343c98507095a 0x23cc26b82890836 0x1d943bb88fb174e 0x29f44258b331456) (w 0x23bc31982890c8e 0x9122e6c76b08fe 0x23f4479877789aa 0x17343b5847f11de)) (q (w 0x374c5d68a788b9b 0x18cc2e6828913ea 0x7cc3ba4a2b8c8e 0xa242e68a2b0262) (w 0x1745cc41f38c8e 0xfdc60b8c130ba2 0x1e543c989591302 0x23d4463841b0a1e))) (q (q (w 0x23f202ec18509ae 0x7cc44d805d0ea2 0x1dac32382d70642 0x212a2e6c47f11de) (w 0x173632385cd17ea 0x20aa3bac64717e9 0xb640ef88b10b9a 0x1af438545cd8c8e)) (q (w 0x6240c2880d1096 0x226c0cd82a28e17 0x1e7c370888103e6 0x106c26a870b0a1e) (w 0x28ae2cb853e8e17 0x23ea53ec6270c2a 0x29f44788ac30e16 0x11fc3b58c2911de)))) (q (q (q (w 0x3fc017802d08f2 0x9f406a81f302aa 0x1a3c2e682910c2a 0x9f45a887fc805b) (w 0x8ba13ec8810336 0x19c42b583d5071a 0x255c2e885db0bfe 0x1a6460b869717d2)) (q (w 0x231c3b584d504fa 0x66c2b6862701aa 0x1734323859b1102 0x22c40ef82d30642) (w 0x7cc44d802d1056 0x15aa117c47f11de 0x19402482e71a0e 0x9f623f88ee8093))) (q (q (w 0x8bc43b8def0acd 0x1a3c2e686270c8e 0x20ac45881df05a6 0x96c4bb422f805a) (w 0x2c3443b8479080a 0xb4c11788f10b2e 0xb441588b103be 0x173431386470d1e)) (q (w 0x8be5138664805b 0xb432385cd0c2a 0xb1c2ab86a88d33 0x198c61b870b8c46) (w 0x173401688fd0d32 0x1dba016c1310c8e 0x201409081330d26 0x166c11b8c290506))))))) (q (q (q (q (w 0x8de23c88fd03e6 0x20aa117c647045d 0x1f2c5ef84ad16ca 0xd1c0cd85b90bea) (w 0x18bc64088f10ba2 0x23ec11786110c2a 0x7cc44d86470612 0x164c23f88ef0836)) (q (w 0x8be47e82371102 0x87c54982f31741 0xcf42b4835b045a 0x23f41178663046f) (w 0x4dc035880c845f 0xcbc3904283830e 0x26042dd8c130696 0x1e543c9895912b6))) (q (q (w 0x23d446382830a1e 0xa0e009841b09aa 0xc2665b822d06b5 0xa0c3b78049026d) (w 0xc84163833b1096 0x191c31382910612 0x23c40cd856d005a 0x22040f9889b0b2e)) (q (w 0x1dac11784d50b36 0x88423f88ef0836 0x1cc09b4049996e 0xa0c02e882b1636) (w 0x2fd419081df1096 0x88402482d705b2 0x191c65b82170432 0x66c2b6822f005a)))) (q (q (q (w 0x7cc44d859711e2 0x23bc3b5859b1102 0x29d4406402d88fe 0x20ac3c98b1b0093) (w 0xccc19c805d13a6 0x7cc44d8321059a 0x8bc23f88ef09aa 0x47442581010ed6)) (q (w 0x9dc024405d805a 0xb544e9828f0f26 0x2b0c47d404989aa 0x1240ed8bc116ca) (w 0x474425805d06b6 0x1dac477802d0202 0x1a3c323847908fe 0xb63318597045e))) (q (q (w 0x25aa024c62d1649 0x76c16a862716b6 0x325c415835516ca 0x47442586470cca) (w 0x23ec090822f024a 0x307a02ec02d0092 0x174450387f512ca 0x174308862f0fa2)) (w 0x494476804911f6 0x2ec22f005a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,767611684168205080676144578579),(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,6235476935654773530676),(12,812186592599971418776158175302),(15,9150346227178059522133),(16,15385039450175134900229),(21,123159597981865),(22,9187528014428355616852),(24,1040433780048076967),(27,1029997547966849163858597412871),(32,140204712902839),(36,139104932921575),(42,609138438975003871658447847592),(43,609136323133350497794323972231),(46,75264155621636456389025876),(58,15099961385),(59,131407076188334),(62,6494033123002691993736),(67,108313439240333),(68,16979255381),(69,11274756136),(78,999912927401312391),(79,74357461319992923332534415),(80,927845989125062799),(81,113260906021007),(85,11990861078954968186946),(87,12544348966810663952413),(96,3099179117818564100100),(97,10404368998033204142103),(98,124825206806376518156476454),(100,981886983952621719),(103,100067639189659),(104,117661972979867),(110,32644797613768524266119209),(113,9408965512752537133215),(115,999920074226901139),(118,4612172463818771496996),(126,136349240836228),(136,19042574055921803428151300),(148,9482387620504831451221),(151,963870386419851397),(157,4686035998007800537108),(159,421971238626495623837783361260723659489286),(163,557121078272726585324201902213),(169,1004404982089474194),(172,1153061708783009975),(180,1139536064345866327),(187,67405731727066671241920652),(198,3456759799952352037430425803351889702669139972),(199,9261364524271848161428),(200,232759024547746369773009944598),(201,136354475966551),(206,107598235323386772274356229),(208,107598382910851810972770309),(210,10773348923201055662084),(211,8560104498502420471974),(228,31133049957871486172020743),(229,103064911087296949554421801),(230,17614340000011127101951973209923690502),(246,140200551833772),(250,140204713033911),(251,1711436586065502237),(253,37783433354957087375491120),(259,9408965504507206557855),(260,14094852773211485429791),(266,1806001728584532012),(270,93393356740225405496360968),(271,12483674284),(276,126035128795205474451865645),(277,63477573957288180182837350397078986774),(279,9187518996781793787988),(283,1153061707977646263),(287,11437233557518913232918),(288,93693817303195487094300710),(290,69825901346903),(291,13503584176538181550119),(293,1035927981732978822),(294,105015844151468),(300,421964425521710937873090705925288419704836),(305,14610298719827592028177),(307,8032567095589689836800423972093988),(315,12483698833),(318,136903425523796),(320,139103724560551),(325,1878069771070382116),(326,711654512695975969),(330,1121523314164293729),(332,17114833087),(340,9482563298827141521544),(342,1153056756819443887),(345,1153061709319626935),(348,38388006882171852031696951),(359,4686036011753105244222),(360,1031423832416747653),(361,104465886920854),(365,106691540755986326418145288),(370,92367097372725),(371,954842291477291049),(372,136900472651816),(374,4990064567963310287404147288637574),(375,15385134030717125541914),(380,4686035998007800537158),(381,837764099362381959),(382,2555846082063747991168796903096350),(383,1153058409375260853),(384,9076897086833086128283),(396,604186074354943536044875022504),(397,16980025518),(410,12819202207),(411,17114325164),(418,1040432130780553366),(419,1108016912255041711),(420,9445881505701604614294),(430,80273342496835),(431,32039855016569794759639046),(432,188022797295683),(434,224307217989731),(435,108311694327940),(436,109411205955716),(437,116008275722372),(438,124804368744580),(444,1878069770869022805),(445,2150098843603716459575852614696964),(446,11953940565911115702276),(448,77077544414117043620905126),(451,116561924366468),(452,126458870571104),(453,67),(461,9335169516062693638264),(462,12027736550504854511622),(464,9076838540037728886919),(466,117661570228358),(467,126457663250566),(468,76775866388575340004229286),(471,37782732329137192617812006),(473,54500497985452321573822414011513323526),(476,15053020595190753755202),(478,112709740839044),(480,38388006954236044213231703),(481,113809252466820),(483,12987079838376689066064),(484,120406322233476),(485,1616845598848942160),(486,16913375373),(488,21104029996760417319555382555177254953),(490,59152755433121046056936128967443071012),(491,34714098371530974360876913147404788462411283841030),(492,73753035317191155404906702),(493,1144040757646008425),(502,1657384043480211527),(503,30528956037008634526974032),(504,15237582619218283315238),(507,227057674674255),(509,140754602557599),(510,124825649582289029129879566),(523,65804250032556289873488973753290801193),(529,8191286718314182787217),(530,1022438075987951764),(532,15034097808),(533,1071984270166769830),(538,1540300897656692758),(544,981902380739747986),(548,38386604889070060102393887),(551,37782769240641937435172893),(563,139654687866976),(566,3800466180031243804754),(568,257522055614587429940934025224),(570,1148555360645005502),(577,75566866777478066511241399),(579,1531276106215890964),(580,15495837029652341907482),(584,9150242665829321703544),(587,9445881522749270048990),(591,125355600846953),(592,2535563671855190644012429787316228),(593,1373656164356964396),(600,140754468282527),(603,572004985190408223),(605,117108525678728),(607,202317321011297),(609,1873567272162541630),(610,1135030266232471708),(612,1153058410180960425),(624,1116993323036246046),(627,144295676237479092629783422816950273032236),(628,9408947493956987871391),(629,572025878931554366),(630,9150598493085333971064),(631,29319919527918515348176916),(632,9150296699128104345687),(640,5172631017428201203796847507783734),(646,14056855885013754445856),(655,222108194734179),(657,30528992889944591942623252),(659,38388006927213896558952489),(660,1585320400853245984),(664,1139547061609234532),(665,13134568224770857705508),(667,1049447026616762533),(670,1062977070777794724),(673,17114833127),(679,232759024547746369773009969159),(680,2109625640724585885447466298687510),(681,1477234008789426193),(682,126459139006569),(686,616568497283720817802066059390),(690,125906229469331),(692,1153061707843035311),(696,29319919527919615061131286),(703,9371981909726180876393),(705,1026906485068472348),(709,9371972902526926135401),(712,123709286580308),(723,32946955232168386186657838),(724,33551491928950896100589612),(725,136354743648361),(726,1139547060669759608),(727,1585336894333091927),(728,1860043276791988246),(729,32644834507279763107266628),(730,31435871731117794429165575),(733,119998505593084561080967172),(737,102770058275970783654617108),(738,13134644787616005505101),(739,257522056684620191652565516308),(740,5192928284428571879603474630172792),(743,138554371571884),(750,756690507426242588),(751,38387896242220013063675951),(752,13503584176538181550126),(757,131407076245678),(758,139654017433774),(759,9371648620261259255829),(760,82473305383047),(761,74960116142588407275249749),(764,13577880057941779415088),(771,1657385142521823273),(773,1878068121400131634),(777,4103783616181501415114185394371187928589475857),(786,3099179116718851145732),(795,1035907085978312785),(796,314474552747736232911740125215),(802,136905774579798),(812,8781695141208258961583),(823,7221384601927126756510013075931140),(828,1144052860663316666),(830,29319661241973535297216529),(834,38387453493357690512400415),(845,8560329682331811233928),(846,77682892848727232232439986),(847,636378258290582980741996101810),(848,4612122919274128515094),(854,1153061708313116862),(855,1044937379474096264),(857,623995532835148849703758168196),(859,7748497031952146794153034841309236),(863,16980385975),(866,1769950938648330244),(867,8191210140077953040531),(868,32039670540121858879045636),(869,1400650273994981396),(870,1787965337157812228),(871,126033542186047456325828627),(872,1823994134176776196),(873,1842008532686258180),(874,38387453524886736060530736),(875,9187334329404923101320),(876,15385147558008480768020),(877,4612100396326108700692),(878,345768760463617649278324521429855204778139),(879,1391681010508931092),(880,3547445),(881,75264155684703895750516887),(883,138550546129052),(884,1477237856945709064),(885,3547409),(886,1769972931565568044),(887,15237560078127449128986),(888,1540282755446136851),(889,3252501),(890,208915598639187),(893,3350811),(894,2892061),(895,3547421),(897,3318049),(898,1026943868463816800),(899,131401304367238),(900,3252517),(901,633902378211962683342391238823),(902,3252519),(903,12617996332616565121031),(906,17281931566740608370934409412074536968),(907,3481897),(909,3547433),(910,1540287703248683030),(911,14942340130748496445506),(912,1783483730447679532),(913,126035128804232467466305562),(914,1148554809747890345),(915,1842030525603495980),(916,12618144951404469870623),(917,3350833),(919,124826276816636176918569001),(920,9187541525778134745284),(923,31435650392705808942235656),(924,2892087),(926,38387195225416113989263401),(929,31133049957874784706830358),(930,1153058409173934249),(931,12544348973408069525524),(932,218259904036963),(933,1040435979809554582),(934,14462814841979846115358),(936,140200014921878),(937,3187015),(938,3252549),(939,80273342496875),(941,1472713363241877508),(944,17181302951),(945,1481734860644696132),(946,1153058410180968631),(948,756685010740740136),(949,16710811732),(950,1026900988382969956),(951,954843394345042004),(952,1134987379439861884),(954,1121496924475875478),(955,69825901371479),(957,2576140874392338474293128824471596),(959,12282282143),(961,37782068178775651660480541),(963,124806717800596),(965,1143994578694602878),(966,963850593599782998),(967,1153061707440185501),(968,819735405523927094),(973,136901277941812),(974,180324470693905),(976,1035908187637710950),(977,1008886589873487968),(978,810728206269186100),(980,8191210148874180280465),(981,3449189),(982,3481957),(985,1076464776828543126),(987,3449191),(988,3481959),(989,210474591724090801157195333637),(990,954842291477225481),(991,1107986125593821331),(992,61147003097275227364555517762478899266),(993,9445854487954815623337),(996,111527465611576749402406934),(999,3481969),(1000,9187550532977523703905),(1001,948300456955753788162622021654),(1003,38388006945228844220153904),(1004,991335),(1005,12986944728738600034321),(1006,1116992766971650089),(1007,26297162094878091974615047),(1008,9187523510829667180641),(1010,628948497970015783775006597140),(1011,73752887527039391577047177),(1016,1107986125795221654),(1017,1117012568181407864),(1023,1720444882952806479),(1024,1148555360443572383),(1025,1148555360644874430),(1029,108314177495172),(1035,1148544910854865065),(1039,1148531716178305178),(1040,572014333119815688),(1041,1873550777609060432),(1043,1535797298432016471),(1044,1116993323036344440),(1050,140749770711199),(1051,1477237308465479748),(1055,123314344747336099095494722),(1059,9408965508355497320607),(1060,711649014467035166),(1067,314474552489270129104999727135),(1071,126455112474729),(1072,1134994527406293116),(1073,1950089428534181924),(1074,563005482517045289),(1075,1950089428668424228),(1076,31435465893740974772355080),(1077,31435797966662248050589704),(1078,202868284932197),(1079,3800484193329906098217),(1080,124825059254940277282226198),(1081,131407076245671),(1082,1139528367697461300),(1083,8781695141205171814550),(1085,562996686088282132),(1086,1031424932129874068),(1087,8560329705973257527462),(1093,15237479035876493942822),(1094,37783433354955438108090450),(1098,4990062092083231716643599101255849),(1099,1491011),(1100,8560329705973257527465),(1107,86321730224261),(1111,7261870194180952373618037546737702),(1118,1139547061610004600),(1119,119687567306487366479626277),(1124,14130485214428430483478),(1126,12101532542246559490053),(1128,70126110063686956488917124),(1129,563005485268828192),(1130,7932955736241568268438),(1131,9335034403677772824780),(1132,1148518522240204950),(1133,1819512527466643500),(1134,9408956492908697215096),(1135,1035944471051493460),(1137,9445881518896482418832),(1139,119998505593084561080893444),(1140,125906363785349),(1141,32644834507279763912695890),(1147,2576175536713918129826338148057129),(1155,1117019166726881385),(1162,11363649243757330972713),(1166,77380661434359820144066734),(1168,126457663250575),(1173,1657381843852976176),(1178,123625283051928447866822660),(1180,1387141124581662756),(1182,14093884496543895789647),(1186,1540287703718486098),(1187,6235476935105017716788),(1188,1121500773102272671),(1189,4685936913315822444552),(1190,86321730297989),(1191,1720444885033271358),(1192,14093884498192558907423),(1193,1540282755446382614),(1194,114860497212369227316109380),(1195,1720444882952806462),(1196,3416421),(1197,3383639),(1198,8301958157414907936913),(1199,1481735960290443286),(1200,3383607),(1201,4612172462718655832146),(1202,3416445),(1203,3121505),(1204,37783433354953239219109968),(1205,1071984270166614182),(1206,1720444885033345086),(1207,66498963570875804693971084),(1208,106692389477358200485765142),(1209,103670074928321627548999702),(1210,1540282755446104086),(1212,1040432131183288470),(1213,123709420404822),(1214,1531274456680013844),(1215,139654017433777),(1216,3383679),(1217,3137917),(1218,572025878461775934),(1219,4685941425714831745106),(1220,1040435979809628310),(1221,12617964806318856790047),(1222,117661570228367),(1223,3121521),(1224,37783433363966486458892368),(1225,981885336094474395),(1226,134702322122872),(1227,141303955292256),(1228,136901412257846),(1229,38388006954236043609112624),(1230,572014333119815728),(1231,139104864895004),(1232,67103426624814251014062222),(1233,1148505326489878670),(1234,1387139475247112228),(1235,3137889),(1236,38387453493361538668937248),(1237,1860053722890649650),(1238,3121461),(1239,12483698857),(1240,141295700902008),(1241,631424987086559104494945886260),(1242,111527244034444843116969992),(1243,11437445230550093045801),(1244,13134550210373489418276),(1245,9408965503957450809503),(1246,3416405),(1247,124825649627337669183201321),(1248,262470492037476332793191841836),(1249,37782769240641937099767876),(1250,3514721),(1251,3449173),(1252,115465033918161135642271766),(1253,1148522370866495638),(1254,8486529217774857560160),(1255,572025879065829414),(1256,81919253839900),(1257,1022608294668062850242652594198),(1258,1724939137671037008),(1259,136905640345652),(1260,1116974629257904180),(1261,139104663568468),(1262,1855536379099480096),(1263,136354542321748),(1264,2576128490155799620174094440783916),(1265,9335097462319832473764),(1266,8120623157),(1267,2576175533993503016825790451154975),(1268,13134568226422474448981),(1269,29319919496391666742583325),(1270,3416373),(1271,1116972980930379896),(1272,1535758262816096276),(1273,210474592166826171374978236436),(1274,1098977826827509908),(1275,11363446580124630491177),(1276,609138438938101360918879723692),(1277,76171329691790631067230372),(1278,855784546259771542),(1279,29319845709414273399390228),(1280,3514709),(1281,77380439974334148487053481),(1282,3383655),(1283,14093884498193632993367),(1284,788222854663798920),(1285,15089819494550180372486),(1286,8560329678483520290951),(1287,9408965508355497320620),(1288,115465033918152339079282710),(1289,1044931332160143496),(1290,118207634505758),(1291,954846142989500446),(1292,140749770711190),(1293,1143997327339405366),(1294,3121509),(1295,1711437685778554909),(1296,1121526065091354820),(1297,140200014946463),(1298,193520556818524),(1299,1157562007659987028),(1300,70126220933327874010955926),(1301,75264635322576059558822052),(1302,77078097897519443577815218),(1303,42207532655818064223487422192606650504),(1304,628941247698974383220349649038),(1305,1387154318721196052),(1306,3449175),(1307,4686035992510107934751),(1308,1531292599561445461),(1309,3449161),(1310,31435650401713008196976648),(1311,31435650392705809076453384),(1312,14295171158),(1313,9297978755151536250903),(1314,4685936917166730756134),(1315,554644290319050844056945598517),(1316,76171329691790631067287748),(1317,9298226493817871474821),(1318,4686035998008135835679),(1319,4612068855185597153309),(1320,119858915401874),(1321,631423777459952417382086205590),(1322,229256563998812),(1323,194072191909980),(1324,4612235510914415722528),(1325,9261364533069014925476),(1326,1531279404348096532),(1327,1121496924677243028),(1328,1148538315798208669),(1329,2793801),(1330,2150175606465360032561456377667590),(1331,11437260579666835972134),(1332,38387896215219308503482400),(1333,1121527164602982598),(1334,1116979029250982008),(1335,63140865368411048762361011645593272364),(1336,1724931989905834064),(1337,38388006895682650443800607),(1338,1585336894332592145),(1339,3514711),(1340,1482926),(1341,732891939054749636707565772838),(1343,1153058410180968679),(1344,12544222866021097578525),(1345,462801633251024666592253287776828581388294),(1346,4612172460519632535584),(1347,9371986446865275478185),(1348,9408911461862038323398),(1349,1540282755446382662),(1350,73753035317191154599231637),(1351,4612235510914550038560),(1352,102816216842384),(1353,140204578291884),(1354,77380440032886435764535392),(1355,3514697),(1356,140749300818077),(1357,13208364209916567371863),(1358,1585320401456832529),(1359,1531279404817883218),(1360,1153058410315186357),(1361,4612235513113439019090),(1362,9408915964910768808070),(1363,14021056788618216644628),(1364,4612235505416387600413),(1365,32039855025580842439712786),(1366,1026919676791791668),(1367,15385147574503235821645),(1368,13134550210374361849892),(1369,1950089428534181908),(1370,631424986976103888759909769366),(1371,130870057148278909912268808),(1372,3547447),(1373,12986944727638283100177),(1374,1116980128896811128),(1375,1477234008789426184),(1376,37782953658532082238308398),(1377,628942456624852525950700363860),(1378,1477237858892300356),(1379,1026940575633997924),(1380,4612235508165166907412),(1381,37783433354950489835978772),(1382,114861087508179586827198532),(1383,14610298737421724516418),(1384,1130507972356915350),(1385,1878069770600489028),(1386,33249297399070480161701920),(1387,32644834489262066062721056),(1388,1477236208819634246),(1389,1139528367697477686),(1390,314463067140644518311135330335),(1391,93696436745360302525505577),(1392,3481929),(1393,67707446875808692857569416),(1394,8560320698775009263749),(1395,12544222866021097775172),(1396,1121531005711491109),(1397,841875394796636959252603879444),(1398,421991013448925105510827770778019084820530),(1399,999899734335545494),(1400,732891937948003540729415933990),(1401,9408947493956786569375),(1402,8191340761509711290518),(1403,6247586343999069434111789747290132),(1404,11437233557519181594646),(1405,1153058410315161769),(1406,4686035995259021221919),(1407,15100870713),(1408,1612345298226176038),(1409,89464237146016167200342024),(1410,29319919505397767626555414),(1411,911199133069738039840481083461),(1412,4686035998007800078353),(1413,67707446749697457930748040),(1414,9187519006128649724039),(1415,9297974232858399318101),(1416,628937618781445493064722997332),(1417,1544788003199983624),(1418,631424382439402580109776027768),(1419,113260906135695),(1420,1544791853302857796),(1422,1914087020935061521),(1423,1477256000834158633),(1424,8265069183311872639112),(1425,74357424264358147099336872),(1427,1148554809681158351),(1428,1153058409308528809),(1429,29319661241973535297241117),(1430,7748766872050519959116362566647870),(1431,4612235510914549538845),(1432,1711436586065633372),(1434,208915598884909),(1435,13208364209916567248966),(1436,124825649627337670324174870),(1437,140750240522385),(1438,12544348967910376710164),(1439,4686035992510107918365),(1440,252559716987521837668862312452),(1441,77380661402821424854696095),(1442,1720444884832018526),(1443,12544348966810663755796),(1444,3023159),(1445,1044931332160127112),(1446,1121523316177813670),(1447,9371986446864738533545),(1449,1153052908998426768),(1450,1040435979809603753),(1451,3657466509564609364549745593785629328673931268),(1452,14020683044826941161564),(1454,2810153),(1455,103669226170917107970375688),(1456,1117019716415586404),(1457,12148129916),(1458,1425565),(1459,2150158272886700134584118252052486),(1460,4686035991410394767380),(1461,272378244514514778272773226518),(1462,8486511172590022500448),(1463,1107994922022486151),(1464,139654017376430),(1465,37782769240634790408265757),(1466,1121500773102297223),(1467,2535563671855448907461402672087084),(1468,1008898683628757088),(1469,124807321936022),(1470,1040435979809628329),(1471,1031444175731146949),(1472,3800443658184345960468),(1473,14093884498192089145375),(1474,9002835366219214913669),(1475,140749770719389),(1476,75264155684703894810968198),(1477,37782916828106976133873700),(1478,140748831056029),(1479,12618009843415648755743),(1480,1157562008867946598),(1481,9371765743541136334889),(1482,896320791733649543),(1483,140200014946454),(1485,208915598884965),(1486,9076870067985173766183),(1487,9076838540034976899143),(1489,92362802389045),(1490,4685936913318104317974),(1492,140749636362385),(1493,140204444549301),(1495,140200014921894),(1496,140749300924575),(1497,991273),(1498,1540287703718486038),(1499,841874186793267153695102640210),(1500,9076843046387410083975),(1501,8228180198764080906376),(1502,4686035992510107721748),(1503,140204578824369),(1504,2072750),(1505,1026920778719633462),(1506,9150233644883486449693),(1507,1135032458745126981),(1508,14093884498192089202719),(1509,125355601207437),(1510,1121500773102297238),(1511,1144039658134380649),(1512,116560379936796),(1513,26296424225115143793795092),(1514,9445881510100389503144),(1515,135252212621481),(1516,121),(1517,9445881521647878914225),(1518,140748159950993),(1520,140754468397225),(1521,140749770711185),(1522,12987503176741796053024),(1523,1477237858892283912),(1524,1720444883154198590),(1525,1121527164602982497),(1527,1144031963700273247),(1528,1116994974048518160),(1529,92919404068999),(1531,136904633532512),(1532,136354743525417),(1533,5030587284512900145911517152313464),(1534,140204712845471),(1535,105011816611870),(1536,314466089897982970494527447060),(1537,77078171589914098054824056),(1538,108202698242201285109932073),(1539,14093884489946423025695),(1541,1148557009710989502),(1542,62568921720526025079791752),(1543,1657385142991986736),(1544,8818336396986193051784),(1545,1720444882952609823),(1548,1013431426018943123),(1549,4612154448320146350162),(1550,208915733127269),(1552,208915598639163),(1553,9408965508355497582782),(1554,59243416400319521383055493),(1555,1720444882952527919),(1556,9187577554022310420630),(1558,13208337187768711176199),(1559,9298163434072474353694),(1561,74962403890190398388502692),(1562,9408974489713611079710),(1563,140200014823574),(1564,12101532540046328512520),(1565,108312969494662),(1566,89464347826474012186419205),(1567,136905774579814),(1568,968378385771700374),(1569,128452205509049651562856456),(1570,1720444884026376251),(1571,981902380337037398),(1572,9408947493957323702462),(1573,1720444885033345118),(1574,1589840494832894014),(1575,14056905430107817787460),(1576,9076798001593164415123),(1577,4686035998008270356512),(1578,4686035998008135647263),(1579,70126220951341721758015622),(1580,122408425186410819356295234),(1581,119688342092277903713206338),(1582,13577366645385034596400),(1583,77078245480477032680317118),(1584,262474118076930293647676858374),(1585,1130537659036631188),(1586,9076798001593969721415),(1587,1008928926440464542),(1588,38388006945224996063772752),(1589,15385071003414905503812),(1590,9445687828371732676624),(1591,604184865318429938479120285828),(1592,609136625549358428175966994566),(1593,38387896273767753061204000),(1594,1720444885033402462),(1595,1589840495839526974),(1596,563005485268770852),(1597,93695551301644764265496583),(1598,10067443733),(1599,1107986125593895081),(1600,9408961004756541432034),(1601,38388006945228844958449744),(1602,17114833079),(1603,16644374568),(1604,1153058410180960485),(1605,1040432131183132807),(1606,1008926177124515936),(1607,136904499298400),(1608,1540298698834763798),(1609,29319919527919614859411478),(1610,63477573991950504935607605853692813374),(1612,210564866326620),(1613,4686035998008270110749),(1614,131404995559591),(1615,1148557009711120574),(1616,1116985626119446648),(1617,119687567256963715040862274),(1618,127005875388591),(1619,13134644787616139747396),(1620,89464347826477860678582289),(1621,1153061707238858909),(1622,196819494387791),(1623,1720444883556876350),(1624,33249297399069380650074144),(1627,127005875339414),(1628,12101532534548837556292),(1629,37782510954696409709019158),(1630,991333),(1631,4685941422415625707588),(1632,1585320401322614801),(1633,999899734738272415),(1634,12618144956902162350131),(1635,1720444882952609847),(1636,93091014604860055328464916),(1637,9445881521099733712991),(1638,9445881505702812721327),(1639,13208332683068834242601),(1640,89467041415934979422363686),(1641,1531279404817883156),(1642,1603340847884836900),(1643,1148522919614545950),(1644,117110136520868),(1645,1040457421293019305),(1646,75566940623003906559590578),(1647,123707138703412),(1648,1121523316177100897),(1649,4612077878327971848221),(1650,16040902799),(1651,240186060320548843008305635348),(1652,1540278906819895303),(1653,1585320401456848913),(1654,140202833535133),(1655,29319845718422569682706454),(1656,29319845718422571293335581),(1657,11363577186163293044765),(1658,1031423831812767891),(1659,116010960257179),(1660,9445881514501254660255),(1661,2924853),(1662,1855513836359401492),(1664,3800484194429417340950),(1665,1540340480276619286),(1666,14647106643980540108804),(1668,13208945174268498165830),(1669,118211661512887),(1670,3837359667077674434568),(1671,12987079838376688615455),(1672,1148555360644874399),(1673,1044931881915957383),(1674,15975335262184718876713),(1675,119687567288493311217205314),(1676,8120631337),(1678,15385134050509878386741),(1679,1387139475247112212),(1680,8120623145),(1681,118209647952019),(1683,4612140935321770958889),(1684,13208422760010325221414),(1687,16913375436),(1688,1585335794821480533),(1691,124825428261900238379737129),(1693,117661570228361),(1694,118208171507848),(1695,4686035998007800537143),(1697,1044931881915940873),(1698,15532901663382566641762),(1699,631423777755100336306609701014),(1700,761195758737318033),(1703,118210252169382),(1704,1139547611298848937),(1707,100616656552071),(1708,92919269867653),(1709,13577272056596169883695),(1711,77682892794679635771465878),(1713,119989023840511190087385094),(1714,115465033918169381509677135),(1715,9076694401208206639236),(1716,9076843046387410583591),(1717,123314344715807602564980802),(1718,123151745187868),(1721,74357498236005667501957255),(1722,1107986125593870486),(1725,1783483730447704105),(1726,119688268305299409180672066),(1727,1035923583082487951),(1729,631424986976067851716553597078),(1732,11363446580124294914068),(1734,1153061709118423223),(1735,1477234008789426183),(1736,12101532534548031938567),(1737,108202919607636518030991401),(1738,9297839136966555172918),(1740,1148549311720046773),(1742,140202833518761),(1743,13134644787616005259300),(1744,17114325173),(1745,140754602598569),(1746,12148154537),(1747,17114325149),(1748,140754602557597),(1750,100617462030503),(1754,140754602500253),(1755,17114833065),(1756,8560320671284534255752),(1758,114859316620739711395602468),(1759,1040457421158785193),(1760,13134550211474074664996),(1762,6494042131301458346120),(1765,819734303528853558),(1766,981897982155915292),(1769,12819292332),(1771,13577272069241694453807),(1772,136353804877921),(1773,136345952116821),(1775,2535563671855448907461402336337926),(1779,140749770662045),(1780,3800484190580791099414),(1782,12101532540042435690501),(1785,9150296695278269636637),(1786,9076897063191639670932),(1788,136901278040116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76c3a5825b10ed 0x1745b281f3842e 0x1f8463a4283805a 0x1f8c190898116f6) (w 0xa0c4158a1f1936 0x8bc26a805d005a 0x17402488fa80bb 0xb613e876b005a)) (q (w 0x1a0c024c66b1581 0x12202ec4ad1842 0x102443940498cda 0xb4c311880308ea) (w 0x23f4117c33d0ea2 0x11fc3b588ef0eee 0x78a141c02d11e6 0x23c451387450ec2))) (q (q (w 0xb44798d010eee 0x135c0df81210202 0x474425812511da 0x9da163c27d0506) (w 0x20341ad82cd851e 0x23f40c3833d175e 0xe4c20d8777160a 0x47442584d70202)) (q (w 0xb4479812511da 0x11fc47782c70506 0xc263bb8a26858f 0x23cc23f88ef058e) (w 0xa0c09288ed005a 0x166c17f8a02805b 0xb1e6d2820a8507 0xcbe291860514b9)))) (q (q (q (w 0x2c121a5c01b1681 0x9622e6c3930836 0x96613f80d901c2 0x192c203840d1a8d) (w 0x3646b146938302 0x1d1623e876e8d33 0x141a293c5750a4d 0x2814656457589b6)) (q (w 0x12941bc88228fc3 0x128e251826c900b 0x9b2402c41b1009 0xc94622426d8e56) (w 0x22c61958ac08e57 0x231e1b885bf12a9 0x17da39ec32d0e79 0x15bc2e9866910da))) (q (q (w 0x16dc340486d8b72 0x25de27e846e92ab 0x231a501c49d0d05 0x11e407e48c7895e) (w 0x2c6e560867e94fb 0x17b23a9c7530739 0x2c962b3856104ae 0xb5a397c57b0e5d)) (q (w 0x190419e8d8d0c46 0x1ab45df835a9667 0x2b1c6df876896a3 0x15e42c285930f42) (w 0xef41e183670792 0x1d5c008874496b7 0x29f46238b5b052e 0x2e661e483bd0786))))) (q (q (q (q (w 0x1e2c26b8a231091 0x2d6c252898708da 0xf0c53e8c47085e 0x32325d0c3c9077a) (w 0x1e845d08ba788fe 0x11f446b87710ede 0xf0c1de83c914fa 0x16e45108ac69743)) (q (w 0x2fac0dd4bad8b6e 0x3542e88a5f13ea 0x129420d8acb1322 0x2eb45d382890c66) (w 0xa2431586671742 0xdac1b3836d0c8e 0x10bc5cc8b5b0c66 0x235c3b88c470ede))) (q (q (w 0xef41e48a7d08fa 0xc3c6e641bb8786 0x10bc44689f58966 0x190c63885970eda) (w 0x2e640dd836906da 0xd9c46b8771175a 0x29f4623847d0ede 0x2e861e483bd0786)) (q (w 0x1ebc50089f5088d 0xdd45d085ff0a5a 0x2eb463885970eda 0xda41b3836d0c86) (w 0x311c2178b9916b6 0xf2453e88d70ee2 0x11f43b783c3077a 0x12945d349f58376)))) (q (q (q (w 0x11f43b788d70ee2 0xf241e183bd14fa 0xd7c3b183b291af 0xece217810f020e) (w 0xc842e886b90d59 0x13341d9874316d6 0x11b43c584cb09a6 0x10bc1ae8757130e)) (q (w 0x6ec3c88393038a 0x27d43d08b990ed2 0x311c23e876f16b6 0xf241e183bd14fa) (w 0xef41e18ba711ae 0xf0c5d341bb8792 0x15023b1c3c9077a 0x211a3b7c1b90b9e))) (q (q (w 0x17ac0f1834f15a2 0x1dbc1d982170f22 0x18bc524859d0ed2 0xd9c1ae875706da) (w 0xe4c2a281010376 0x132c2bc89870f16 0x135c42484cd09a6 0x2243b884a508da)) (q (w 0xf0c53e8c47085e 0xd3e3b183c9077a 0x1db41ba851d1385 0x15e43b1841b069e) (w 0x311c04487710726 0xf241de83c314fa 0x25644b28acc869f 0x2e9a1d9c37506bb)))))) (q (q (q (q (q (w 0x9841fd47639a4e 0x4342e888490bee 0x166c3c88561164a 0x1d8c3b481290506) (w 0xdb42c283b30f96 0x6ec3d283690eae 0xd3c3d08bad0c86 0x29f462380890ee2)) (q (w 0xf241b383c3077a 0x211e2cb8a488f17 0x1e843c58ac70c5e 0x2241b3836d069e) (w 0xef41e18a7d188e 0xc4c6e6434f8792 0x1c743c089bd015e 0x165c2ce87a10ede))) (q (q (w 0xd9c1b6862f1492 0x1dc40dd87a5085e 0xf0c53e8c470112 0x1dbe1a783c9077a) (w 0x1dc43b787630ed9 0xf0c53e8c470112 0x6ec3d283c9077a 0x11841908cca8ec7)) (q (w 0x2c94307827f058a 0x166c2648791037e 0x1da409482831712 0x1c743d086430ec6) (w 0x16e41d9873b0f02 0xd3c3b7876d0b0a 0xdb4044842f0ee2 0x29f462383690eae)))) (q (q (q (w 0x1e941e483bd0786 0x3f607e87450376 0x10bc2238a63106d 0xa0e2ec8c748377) (w 0xd3e30085ff11d5 0xa245cb8051175d 0xdb61a7867e80a3 0xef608b81210f19)) (q (w 0xf26034806f0f19 0xa8c30186091591 0x25946de46df8dbe 0x17fc341474593da) (w 0x22425289428eaf 0x25644dc84468ec7 0x11f447e4769937a 0x19e0338a0c8edb))) (q (q (w 0x2be23b7c76d1281 0x1004059478b838a 0x9cc5b24401817a 0x7141c985508f1b) (w 0x1e8626b85cc8f23 0x1e96269840f1609 0x9e41ad82310669 0x235e04a8b649093)) (q (w 0x9e401280290166 0x180e3018b9a804b 0x23ae6ba828f043d 0x261e26084b90011) (w 0x2d524dcc0b71039 0x270e0ea86af051e 0x15fc2c581b3196d 0x27d62e086868aff))))) (q (q (q (q (w 0x195a506cbcf0cad 0x28340d58cb707b6 0x28321edc8c51436 0x22b417083db0362) (w 0x1dbc47e847b0056 0x195a170c76f0cb6 0xb8c45688c50afe 0xb8432d889305ca)) (q (w 0x196c3b743db8ede 0x23a42c586568aff 0xb8c45688c51436 0x224c1ed857f05ca) (w 0x28aa170c76f05c2 0xa8a172c62f0a42 0x1eb437087eb0c06 0xf6e2dc8cd50f62))) (q (q (w 0x14c22bfc3111a5d 0x157453545318c5a 0x236a2aec521187e 0xf14263458b98b2) (w 0x135462944c78776 0xa5469d8a128c07 0x190c3518b250bda 0x260c4b642958812)) (q (w 0x9841ad83210d02 0x196e33485b910da 0x1eac29686051119 0x1a063348b310fd2) (w 0x31aa351cb530d51 0x17d44c887cb0bfe 0x11e443a46a98b72 0x22723b7c8ab08fa)))) (q (q (q (w 0x2dc443b486d88f2 0x316a43ac46b03e6 0x1edc45747098e12 0x2ca445147b79572) (w 0x22be2c285791142 0x6c429d8a4b0a7d 0x227c26a886c941b 0x1ada436c8a908fe)) (q (w 0x141c45087931302 0x1dbc33484a5100a 0x1ade436879b0836 0x2012436c5d10d51) (w 0x1a9c450889b0996 0x1904307862f0c62 0x7bc0fd46a78ede 0x164c2528c79069e))) (q (q (w 0x345a0fdc5b90836 0x132c547434f9a0a 0x61c3338a8e9427 0x129413b88070d46) (w 0x11f46da889b06b6 0x190435c876f09ae 0x2d941a083051152 0x141a50dccdf113e)) (q (w 0x292e2528a2b94ae 0x1a8c21086670f36 0x32ac403826f0996 0x286c4218bdd1532) (w 0x2d941a08cdf113e 0x22a435c86410ede 0xa141bd479b913a 0x22a423c879a900f))))))) (q (q (q (q (q (q (w 0x286e23c88a88f37 0x1a9c4508aad10d9 0x1a9e20d876f0c5e 0x21b645288af0021) (w 0x135c421834316a1 0x228c23684cb1366 0x1a9c60d88a11912 0x227c43688790b26)) (q (w 0x1dbc25986b908fe 0x10bc3cd88251152 0x11f450d889d1136 0xaec34b46a79152) (w 0x1edc3fb42bb83fa 0x17d23cdc6950ffa 0x1f4c4a747b78836 0x164c13485fc8fa7))) (q (q (w 0x210e3028c4e904b 0x1a9c45686b71151 0x1ade3178c888d4f 0x1b72436c78d170d) (w 0x1a9c6fc40d181a2 0xa4c06946a79152 0x4ac329846e8527 0x10cc1bd82c08dbb)) (q (w 0x13744f348798c12 0x227e6168c7a9137 0x125e35a864b092d 0x228631482cb08dd) (w 0xe72451c37115cd 0xe761d883b70076 0x229626c840f0a0d 0x1a72456c3f10f25)))) (q (q (q (w 0x28cc54040cb8196 0x26f43cf86e101be 0xd743e548af8f2a 0xd762dc85850bea) (w 0x9324d9c25b0bd9 0x2342126c2f1045a 0x18445c4800500d2 0x11e43218a7f1542)) (q (w 0x100c62f48d18b36 0x8e429d4403874a 0x96c16e41b38366 0x279e32881db0cb2) (w 0x33617880cd1311 0x194406682f70c55 0x33631e82890a42 0x14840ed81b3043d))) (q (q (w 0x6ca17bc0cd0c7a 0xd1c10f41b38c7a 0x33417b85630366 0x33614485210ca2) (w 0x18f40db8a8d05a1 0x2c940ef83c285ef 0x194417b8d670ace 0xbde06682890a42)) (q (w 0x6cc2e7830b043d 0x6dc29f853b0706 0x158432c81df06d2 0x18f429086510ac6) (w 0x179418d4989819a 0xe1a17bc98905ee 0x173c524853b036e 0x2a4c3158441077e))))) (q (q (q (q (w 0x18f414485210ca2 0x6ca17bc2f7019a 0x2dbc43f431b8a42 0xa24290865103be) (w 0xda41e18b249437 0x33429086511436 0xbde474831b05ee 0x279c43f80530749)) (q (w 0x148417b81db0bce 0xd9a17bc9890512 0x6dc1e1c53f15ca 0x158c2b081df06d2) (w 0xbdc066863d0a42 0x6dc07e49898ca2 0x7b21e1c63d0786 0x279c16e8b710366))) (q (q (w 0xf0c0ef887f00a6 0xbdc06682890a42 0x35ca0d9c9890ca2 0x173a16ec6510746) (w 0x30ec1c1853b0616 0xbde31e852106ce 0xbdc29f81b714f9 0x159c0ed831b043e)) (q (w 0xb74066863d0ca2 0x173a0edc5210366 0x2421e862b0d12 0x6dc29f853b0706) (w 0xa24328831b06d2 0x148416e80cd0c7a 0x3360d981db073e 0x18f40db83830a81)))) (q (q (q (w 0x23a43df8d668367 0x1944066855b0512 0x76e1a389f8819b 0xb7633c83c50bd9) (w 0x76a17bc1211915 0x19441818a79061a 0x220a066c0cd0512 0x21ea0edc8810112)) (q (w 0x14e2185ca4f01be 0x293c416431b96fe 0xd9e476889d1216 0x30da1b4c42f0f05) (w 0x223a1cfc1df00a6 0x20e21e1c58f0b26 0x23e4454893f149e 0xc6e31d831a887b))) (q (q (w 0x156e47c80891211 0xf861f383e11441 0xf9e218849d0e45 0x19e607580f713dd) (w 0x2a4413d824f1341 0x15762cb855c84f7 0x33722f8c11b0be1 0x342435846898c76)) (q (w 0x31d2391c6670bfe 0x2f2124c94f0492 0x18b445e47bf8f1a 0x22763168d5090ff) (w 0xef2159c6b50565 0x15142ae43bd824a 0x22f619c89fc8abb 0x2cca06ec2df01b9)))))) (q (q (q (q (q (w 0xb7c56f49898d72 0x15662ac870a9343 0x2c52349c4ff0d25 0xb7c238470b8c7a) (w 0x23362c688cc88e3 0x1e92280c6430a01 0xdd43b447a5871e 0x239e1b088e68ed3)) (q (w 0x1e422ddc3610b75 0x3843dd47918b02 0x63616f818c8f77 0x105a1b0c3610cdd) (w 0xe2c12c44178b26 0x19be1b1887884b3 0x292309c5930c25 0x29605e80b5049e))) (q (q (w 0xccc6e989af034d 0x5fa05ac1d516fa 0xe7c62b41a785ea 0x3f2199c52119b6) (w 0x6bc637439f8012 0x21e6290863d1b7e 0x1eac2fe82230a5d 0x18143f587cf0fd2)) (q (w 0x14be6e982d48447 0x7e24f3c6691661 0x179453c42418482 0x13e457a49f98d5a) (w 0x286e2178a5c93fb 0x8dc15681e3175d 0xe9459242ad8242 0x171e2e389f29467)))) (q (q (q (w 0x6bc18189af0419 0x101443a8d3a841b 0xa3c4b588990d5e 0x1abe0ea87250c4e) (w 0x31fc5a785851249 0x1c942bc892f0d5e 0x1aaa357c6470ada 0x1c9626584d7186a)) (q (w 0x11fc4b5cbd9127d 0x270e54389c2949f 0x295e08b82910ea1 0x224252ec6b71249) (w 0x14c5184a638b26 0x101404f825b074a 0x143594a6b96e2 0x2c9463883bb14fb))) (q (q (w 0x2a365358a878a42 0x18bc2cb8beb0a42 0x190c158844308b6 0x112442d868f12d6) (w 0x112652789191746 0x282c1f78cbf107d 0x24dc5e3841b13e6 0x246426a842f11ca)) (q (w 0x24940cd8925149e 0x153c4978a630892 0x10bc527891909aa 0x22ac5d1827f1122) (w 0x14844fd82e48893 0x2ba40cd89250b2e 0x153e448896b032a 0x2e8c13f88630f11))))) (q (q (q (q (w 0x11c241fc92f0a9e 0x36a409b826100b2 0x20ec08089430d72 0x27ca431c0d501be) (w 0x9fc2928863178e 0x31438b826690c7 0xa82062c72d0e66 0x34141b280c518fa)) (q (w 0x6fc3dd8047126a 0x165c2908b4d18e2 0xe340808863124a 0x153c41f8a8b12a6) (w 0x224421788e5126e 0x9fc5d182b114c6 0x3164b5892f0c86 0x2bb4451834f08c5))) (q (q (w 0x1cd44b0895b1402 0x31c2133c42f0e5a 0xe1c002854f874a 0x654172853b07be) (w 0x14843dd8267053a 0x24dc3178b270b2e 0x10bc221845b11ca 0x9fc5d182b11122)) (q (w 0x293c48c896b0c86 0x9fc5d1891484cf 0x250c0628267124a 0xcba1efc891125e) (w 0x280401b8a9f14ca 0x66c1ef873513da 0x3142698267124a 0x24dc49784491286)))) (q (q (q (w 0x293c48c842f11ca 0x22ac5d18a631122 0x222c4518d16806f 0x10bc3898711137a) (w 0x9844d883fa818b 0x1b3406281f904cf 0x1eec4a181071486 0x239449b87770f22)) (q (w 0xac4531896b0caa 0xdc0e48891038a 0x2464455827f1746 0x99a0e4c42f149e) (w 0x20ea133c9430caa 0x4dc5ee80d519ce 0x164030881b0d72 0x3414062826703fe))) (q (q (w 0x1e444a181011486 0x25ac47289370eee 0x22440e282b114c6 0x293c48c827f1746) (w 0x7244488199085e 0x2d8a01bc8ab006e 0x16bc4a18b3b0682 0x26f403087951036)) (q (w 0x106c5878a9f10d6 0x246421786b7124a 0xdc5318891149e 0xfba062c96b125e) (w 0x249421781c98836 0x25ac32a89b109aa 0x2c3c5278919018a 0x99e01b8a4f1232)))))))) (q (q (q (q (q (q (q (w 0x1a145438a6b10b5 0x110c22d89b10d72 0xdc4ca82b1085e 0x165c06286430caa) (w 0x99c5f585d10a42 0x293c48c892f12d6 0x3540788aea818b 0x99c58f813684cf)) (q (w 0xe4c445875d0ee6 0x293c48c842f0202 0x224406281c514c6 0x2cec40d432f806e) (w 0x1ddc32a89b10aa6 0x10bc1c987430642 0x2b8401b896b1122 0x31419789530f0a))) (q (q (w 0x9ea062ca4f1232 0xfec6558675045a 0x26c41a188031752 0x135c26a885b1286) (w 0x246401b80c50996 0xde4b58655149e 0xbfc14482ad172d 0x1c944ba40c58c8e)) (q (w 0x256c3328ae90546 0x1dcc08082ad0dc2 0x2a0406f87510efa 0x9dc549883b051e) (w 0x8b44718be310da 0x10bc06288ab06b6 0x191c4488a4f1232 0xdc461833d12d6)))) (q (q (q (w 0x1dc2062c96b0d72 0x9ee0ec8a2f00d6 0x20ec25388271501 0xcec169827b16ca) (w 0x293c48c842f08b6 0xa3c13b82911286 0x1f4213dc0371186 0x7cc0ef80570bda)) (q (w 0x1943318777125e 0x20ec436894d0ee2 0xa4413d885b13d6 0x25ac323842f0c4e) (w 0x250c26a80371186 0x20ea02bca4f1232 0x35d442d89eb0626 0x191c21780570eea))) (q (q (w 0x135401b88c312d6 0x15e52789191286 0x24bc13dc313196d 0x230c52789190eee) (w 0x19f441d42ff806e 0x15c40d842105fe 0x15e52789191286 0xd641e283bf15c5)) (q (w 0x21b42d7849512de 0x3bc40d806b00f2 0x27ac3c9883b14ea 0x36544a9885b12b6) (w 0x15c080811d022e 0x135401b88c3085e 0x15e52789191286 0x99a17fc33b1291))))) (q (q (q (q (w 0x4043ca8df5137a 0x216c0c28cef0a16 0xc3c41d84a705fe 0x10bc3b789d70512) (w 0x250c26a896b0c8e 0x31402b8a4f1232 0x250a01bc0371186 0x2cac26a883b1b6a)) (q (w 0x24dc094841b15aa 0x17445278919006e 0x166c26486110fa2 0xdc4b589370252) (w 0x6ea02bca4f1232 0x2bec41d8bc7094e 0x1ddc4a186411b6a 0x25ac49b81290836))) (q (q (w 0x3165278919006e 0x129c1188d4310d1 0x2d94178883b0062 0x2f1c13081d106b6) (w 0x166c35b805711a2 0x4a420d80c5125e 0x293c48c842f126e 0x24ba02bc96b006e)) (q (w 0x8c62bc858514ba 0xfdc1d58a830899 0x256c5458953021e 0x143c3ca8793137a) (w 0x1abc46189b109aa 0x246421788e5126e 0xdc4b58655149e 0x106c4b580570462)))) (q (q (q (w 0x20da02bca4f1232 0x16744978bc70836 0x25ac52789190b36 0x16bc4d84231806e) (w 0x9e411882131092 0x206c570879500e2 0x6243bc89bd10b6 0x10bc2538a81030a)) (q (w 0x25ac01b80570caa 0x24ba118ca4f1232 0x4a43b8857900ce 0x24dc5ee8d49004a) (w 0x1a12012c03704f2 0x230c497892519c2 0x26c435785790b0a 0x246421789370252))) (q (q (w 0xdc4b58655149e 0x19c3b08b6480cf 0x844109802510b6 0x5ea012c03704f2) (w 0x2c940688861081a 0x18bc506829514d6 0x24943218beb0a42 0x1abc2bc8585125e)) (q (w 0x24dc5c681290d72 0x293c48c844308b6 0x92033c03712d6 0x216c0c3881b00e2) (w 0x293c48c803700ce 0x8c441d8057052e 0x166c062892e804b 0xdc4b580250ada)))))) (q (q (q (q (q (w 0x14845068878804b 0x15e42c2892f124a 0x1dbc4eb84430ada 0xdc012801112d6) (w 0x11f449f4025926e 0x239c390403797b2 0x19e3078c6280af 0x242c5ec8479127d)) (q (w 0xde01b88fb004a 0x112c218843306bd 0x65407640c588a2 0xab2068c5b9055e) (w 0x8bc1ad88e3059a 0x18bc57d86b70cca 0x3b635c833d0c9a 0x11fc265880511fd))) (q (q (w 0x240435c86231b1a 0x814156423181da 0xcf4326866506b6 0x8163a88baf0d72) (w 0x22c57f81fb11fd 0xd1c20485eb102e 0x18b40ac8d8d1216 0x3b448082050c1e)) (q (w 0x193435c847d11da 0x8c4642890a8117 0x22e23e88ed0116 0x18142e2819d0d91) (w 0x181454f41598b1a 0x8c60ea869a833b 0x99e21081870a21 0x19ac2df85a91535)))) (q (q (q (w 0xa5634186870bfe 0x30e2156c6550d4d 0x28744f442cd871e 0x180452a42f186da) (w 0x111c1d58a8a865f 0x1e543c989bd12b6 0x336a1d5c42f0a0e 0x1a3c158850108d6)) (q (w 0x270c5dc8c5687bf 0xfbe32885210b32 0x97a206c5db1581 0x2a4c24144498bca) (w 0x157c3584483843e 0x1744303450188de 0x16a643688e28abf 0x14e42a081b10b45))) (q (q (w 0x17162e088248a73 0x195c156858f1151 0x1a4a156c2ad1152 0x31422f5c11f0686) (w 0x894251462d871a 0x2482112c5f50bf6 0xaa453c4665880e 0x109c1ff809c8553)) (q (w 0x19405d80b307ba 0x1c6c120409d8122 0xab2120c1c11572 0xc0c15643dd94f2) (w 0x19f618882ac8607 0xbba342c4a90fad 0xa163388285064a 0x3712177c4a711f5))))) (q (q (q (q (w 0x2d92349cb650f1a 0x1ffc4f0469b867e 0x13ec60146a792ae 0xa1e14388068d5f) (w 0x33ba364c28919b1 0x12b4597810d0c02 0x20ac26b88b30e4b 0x29623a1c84b005a)) (q (w 0x1e544de8a810c02 0x23ea3b7c4a50a22 0x112a3b8c90b004a 0x19a41674775894a) (w 0x1ffe4578508859f 0x201e4fb89ad0d05 0x180a0f2c25303c9 0x36b41064817894a))) (q (q (w 0x127c05a85549037 0x45c07e449f8ada 0x11c02282d28aab 0x1294256882a904b) (w 0x13bc2178900904f 0x20fe252841b100a 0x16e41ba85850395 0x23fc48788851436)) (q (w 0x212635c85ec8397 0x216e23e847915b5 0xe1c29d81b70631 0xe941dd8a490b9e) (w 0x158c2b0821703ba 0x21e202ac52100aa 0x331414e43878b2e 0x1ff43fb86e1146a)))) (q (q (q (w 0x1ae435b4561940e 0x218e23e88b290c3 0x19a43418869894a 0x174450387f512ca) (w 0x23142cb85210fa2 0x266442d88c310c2 0x218623c88b490b7 0x2c1c5f3485b90b6)) (q (w 0x1f442e8841b0b26 0x2c32445c5970a42 0x30a2454c1df172a 0x173c18c48ab8dc6) (w 0x22ac1ef88748633 0x148431781d519b6 0x327443a43df8b2e 0x28ec3e7888a8b9f))) (q (q (w 0xe9243ac7f70ff2 0x1c35948a99152 0xb7431584790882 0xeec1e283190432) (w 0x33432183471092 0x1f441ef847d0d72 0x165c35b86bd0a42 0x1451942dd8c5e)) (q (w 0x292411a81b90776 0x18bc3218a2105ca 0x4da11ac5970a42 0x85c5b885670596) (w 0xe0c01780270632 0x1f44066862f0c86 0x1ae435e85970a42 0x17b2017c3df0d6e))))))) (q (q (q (q (q (q (w 0x1acc40583bb03e6 0x1ae40668235005e 0x14843e883df08fa 0x18bc2cb86b70d7a) (w 0x1024450402f85ba 0xbc2e78567164a 0x1adc35c83df05ba 0x165c29086430fa2)) (q (w 0x179c5b2402f90b6 0x26cc4548b2483e7 0x165c290864303e6 0x2d920f9c6b70d72) (w 0x2aa441781f30cb2 0x11f423c802d11fe 0x19a406682ad0b2e 0x265c35c86c11236))) (q (q (w 0xe0c00441f38d6e 0xb9623f891885bb 0x202c07e82911395 0xd1e04488fe8633) (w 0xbe01781f310b5 0x22644bc846b0dc5 0x7ce2cd86110c2a 0x189c44c846b1155)) (q (w 0x357c35282d50707 0x166c3b281d50c86 0xb541c182d287bf 0xb562cd81d50c86) (w 0x25e4118c1330461 0x96c5b888990c4e 0x7cc16a859b07be 0x21dc2cd823083e7)))) (q (q (q (w 0x7ce2cd81d503e6 0x10bc118c5b912c5 0x132216ac479116a 0xb5443143838d72) (w 0x230c434802f1172 0x34420f9c1f3116e 0x7ca16ac3830c1e 0x8c20f9c47f113a)) (q (w 0x102621783df894a 0xbc45c8089004a 0x110643188611332 0x135c4628d111089) (w 0x281a264c4cb09aa 0x22441645cf93aa 0x315401b45ed9056 0x67455846598622))) (q (q (w 0x280439987ad094a 0x156453f419d8e6a 0xcf44e582d30c2a 0x329453c45598d72) (w 0x1ae42d446a58512 0x2240b4802c8b53 0x148c30285c68dc7 0xc5c41680df0a47)) (q (w 0x349c1ba87710112 0xb22e3c19b0886 0x164c2e3876588fa 0x11e423e87708b8f) (w 0x7cc22086e31017 0x7ec3b24849805e 0x110423c85c71092 0x212632a8a4083f7))))) (q (q (q (q (w 0xb469383151215 0x208a424ccb71092 0xc5c41647698ed2 0x242c3b48823894e) (w 0x1dac0cd841b1a4e 0x22c424811d17de 0x11e42c985c703f6 0x106c525408b8882)) (q (w 0x19a448084d503f7 0x20c23b2c7650b8f 0x10bc26b886d13d6 0x474016885111c6) (w 0x249c35c855908fa 0x240437189250eca 0x7cc01786430116 0x76a045c4790882))) (q (q (w 0x1024440455988fa 0x220c2ac889108fa 0x7cc017808b110e 0x1a94156408b88f2) (w 0x32e2045c4410116 0x282c25783b90822 0x10bc6c884471472 0x280423c88ff0396)) (q (w 0xdd46cf87af152e 0x66c2c38913119e 0x1a94156890f110a 0x22423c88fe8397) (w 0x23ba0e5c1cb1232 0x11040e5855988fa 0x22c23f802f03e6 0xedc02d8158805f)))) (q (q (q (w 0xdd42c68ae10f5a 0x16340cd85228117 0xf7c493415986ea 0x224012842f0d6e) (w 0x2c920e5c47f1236 0x283435983bb14d6 0x14842ae8bef03e7 0xf7c20d89270756)) (q (w 0x1d8c0e586610252 0x24ec321847f1236 0x224012842f0886 0x211a0e5c59b121a) (w 0x111c493836f0a42 0xeae044842f153e 0x14842cb8a8d0ab9 0xf7c283892717de))) (q (q (w 0xbc15886430836 0x10bc04480250886 0x246c3b186330396 0x26e2220c90d08fe) (w 0xf841ec897f04ba 0x10145b88d3b00c2 0x1574543888b0756 0x28ec3e785210b2e)) (q (w 0x1e5c3cc8927137a 0x1d8c22083df0f2a 0xac4321847f1236 0x2240128443005e) (w 0x72c449890d085e 0x1d1c01243ab8c66 0x27c43ba44418112 0x94217847f1236)))))) (q (q (q (q (q (w 0x224c5c9890d0112 0xab413f82b10396 0x1c82291c02f0756 0x24e43be89f70482) (w 0x16340cd8a9f033a 0x19ac651419d84fe 0x225c4ad89ab1516 0x224012842f0562)) (q (w 0x111c1b782348483 0xf3c68b82410ee6 0x249c505854506ca 0x9fc3ef8699033a) (w 0x2e4c3b188970a46 0x224c1d582ad0562 0x224012842f0396 0x8d6017893b121a))) (q (q (w 0x8d42cb8a7d05d9 0x249c290855d0c5e 0x190c3ef8699033a 0x94221893b112e) (w 0x224c5c9842f0112 0xab413f82b10396 0x1d8c291802f0756 0x367a0cec467121a)) (q (w 0x6720e5c7330f5a 0x72c664419d88f2 0x6743b641cb8336 0x16e42c287b6833b) (w 0x8c4418423591e2 0xb5626582d48483 0x1f2c41389650d0d 0x23c411a8db50b72)))) (q (q (q (w 0x20fc16a8850846b 0x28043f686870b72 0xbc06f8a8119e2 0xab41c1862f08b6) (w 0x1294217859b1756 0xe0c3178db50482 0x8d4252842f0d72 0x174435c862f0c62)) (q (w 0x166c1c186110fa2 0x14845068386846b 0x1192120c6610b36 0x28aa16ac10f072a) (w 0x2faa1c3c4990cd6 0x190c317852103e6 0x2cd453741f38b36 0x26ac11186a68757))) (q (q (w 0x146c1d587e31302 0x17442ed85d90fa2 0x25a424c84a90b9e 0xac444b841b0b0a) (w 0x1354334802f04fe 0x7cc47882238b72 0x8d40ce82ad11ea 0x166c23f88ef11da)) (q (w 0x88a1d5c89d11f6 0x23bc44e88fb11ea 0x674156859b08fe 0x12666818b4c8447) (w 0x1264111c22311e1 0x2ae451a82c5037e 0x43419687fd0fee 0x13541d5884b12a2))))) (q (q (q (q (w 0x23ec4768235033a 0x9fc23f88ef113a 0x11e4187802f055a 0x2a841208ac28757) (w 0x23bc44e88fb0c86 0x88a120c59b08fe 0x260450385d117d6 0x6741208a1f0fc6)) (q (w 0xeac41588ed046a 0x11fc477889d11f6 0x672111c47d08f2 0x88c01782351a7e) (w 0x279c2c28842846b 0x24041ef83750b72 0x106c539884d03e6 0x1294282802f033a))) (q (q (w 0x7ce221889d0ee2 0x17441ba841b06b9 0x18443178c811202 0x1dc411a81f30706) (w 0x166c1118443113a 0x8d623f88fe83e7 0x4a42598b8d105d 0x28dc2c2888d109e)) (q (w 0x16e44898669085e 0x11fc0178223191e 0x29ac44a4241833a 0x28dc1dd884f164a) (w 0x18bc2908a0d0d66 0x190c0ce847f0482 0x110c44e8771005e 0x166c0f982350446)))) (q (q (q (w 0xd762c28b728483 0x1ae423f8db5105d 0x18bc1568c8f06ba 0x10bc12083831756) (w 0x22743b881f3046a 0x7ce11184430b36 0xafc15e803d04b1 0x11e40f9403d84fe)) (q (w 0x16c34c8d7a83e7 0x24e41bd8b0314f6 0x1ec438d86e113ee 0x72c29980d901c2) (w 0x9fc15888970b72 0x72e2c6819b06ea 0x12cc6b642239746 0x244c01782230462))) (q (q (w 0x23fc21781f3110a 0x29ac427422388f2 0x1ae40ce8a87146e 0x14842cb86b700aa) (w 0x190c111890f0c5e 0x19ec0f9802f0562 0x11fc23c88ff0886 0x179419b847480ab)) (q (w 0x282c6be80c48447 0x26f468e83650e92 0x253a11ac2b1112e 0x1562120c3b508ba) (w 0x23ba02ac05508fe 0x11f423f8479068e 0x15602a82e504b3 0x225c15f82870585))))))))) (q (q (q (q (q (q (q (q (w 0x5a442542878562 0x16e41d941698112 0xd1e13f8d1485cb 0x29a21c1c30f104d) (w 0xeae26e832d030a 0x1b3420b8d7b1339 0x233416a86f1198e 0x1d9c3c487d50ffa)) (q (w 0x11d626a82b1112e 0x19f41a3cba3068d 0x126c2a1819d08ea 0x164c02a81f3005e) (w 0x19cc688816888eb 0x141c0ce84cb09ae 0xab41a3879f078e 0x23c420d84750622))) (q (q (w 0x220441586bd0d6e 0x11f43b588fb11ea 0x5a602a81f3005e 0x5a423e831711f5) (w 0x2e8c06f815882d3 0x240418b85ed0cfa 0x1af404481db0d6e 0xbc0b484430ee2)) (q (w 0x1faa0b4c47903e6 0x1aa41b683f90116 0x16e41ba880507be 0x22e20d8593094a) (w 0x2a1c5398a6b1099 0x2fac5d581db833a 0x22c48085210b2e 0xac432186330836)))) (q (q (q (w 0x220c33d8505005e 0x23b4252890503e6 0xc4602a847d08f2 0x1adc35c841b03b5) (w 0x18bc290859717d6 0x19ec28282b10c86 0x11f423c88ed094a 0x76e01781f300aa)) (q (w 0x2e8c0ed81cb1201 0x24144768311055a 0x11e40f9802f1106 0x368459d41db88fa) (w 0x199c0c48a128623 0xd04111883113f2 0x204c53c830d061e 0xf7c02a86b90622))) (q (q (w 0xbc69f842f033a 0x6245e8422380aa 0x11f440682e715ae 0x289c18842e78b72) (w 0x13546344347833a 0x164c2dc82e7068e 0xe0c111888111e2 0x106c23e81db03e6)) (q (w 0x2202111c05502d2 0xbc0f98ba310ca 0x76c02a840902d2 0x88c156816908fa) (w 0x135c086857085cf 0x132c3338a4a868f 0xd0c6558bdd0d46 0x20c435c834710a2))))) (q (q (q (q (w 0x171c252830b033a 0xab45d182e711e2 0xbc321841b0446 0x11f423c805503e6) (w 0x1ef2111c16903b6 0x21d44bf83d9016e 0x101402783e11102 0x2a1c3598d3f140e)) (q (w 0x1ae40028bb9033a 0x2fac35b85d105da 0x88c31785210b2e 0xbc158864303b6) (w 0x11e402a850503e6 0xbe23e81690cf6 0x220c482808b1201 0x26004836a809f))) (q (q (w 0x12d402ac00d073d 0x152045c4bd1832 0x16e4340400f801e 0x10441f683b080ab) (w 0x1fa205bc7cb0ebe 0x161402a41699a8a 0x676252805586ea 0x134c1c7895f0599)) (q (w 0x7ce2df8c5883b7 0x1a52004c00d0011 0x1fb43fd867f1162 0x3633482b1112e) (w 0x1dcc4c08a010e56 0xb36626850a8447 0x3072173c5d913c1 0x1aca176cc4b1306)))) (q (q (q (w 0x12942234347941a 0x2cf40124383885e 0x4744a6439f8112 0xc3e18782ac87b3) (w 0x312a1f0c77705d1 0xf8444443ed94e2 0xf8623f8885005e 0xfe62dc85bf0031)) (q (w 0x132c26b8cd70d59 0x104623e8880880b 0x11d635c8bbf07f5 0x135c20288411a22) (w 0x1ae423f88850996 0x129423683e11126 0x2224044842f1122 0x104423f8885005e))) (q (q (w 0x271429442e985d2 0x136426789c1001a 0x174c3348c730bbe 0x15bc653400d894a) (w 0x104c269850687c3 0xba61748c86880b 0x3121c8c39107f9 0x49c36343fd96ce)) (q (w 0xafa093c34309fa 0x8fc6ad441182d6 0x104e27f8d82847f 0xab2211c4ff0845) (w 0x183c0c743118622 0x4f609e86ee831f 0xab2068c0d10559 0x2f3415640f181e2)))))) (q (q (q (q (q (w 0x1c7400e834e8933 0x256c1c187471146 0x10bc3ca8793137a 0x12d63078a5a869f) (w 0x2a9a25eccbd11e1 0xab2285c77d0fde 0xc3415642af855e 0x3e607c82ac861b)) (q (w 0xab207fc29701fd 0x3d415640e981d2 0x148e31982ac81eb 0xab2294c63f0559) (w 0x6b415645338c7a 0xa2614482ac835b 0xab218fc297063d 0x6bc15642a7854e))) (q (q (w 0x6de0db82ac835f 0x6f20dcc2970371 0xaac15641bd852e 0x157652f82ac8557) (w 0xab2067c297019d 0x288c1564571972e 0x165e5db82ac8b0f 0xab2168c2d10559)) (q (w 0x1e1c156459b9676 0x173e14b86e68b8f 0xab22f6ccf50559 0x310415646118fce) (w 0x18f663682ac8c67 0xab231fcba90559 0x2944156464396ea 0x1a5669182ac8d03)))) (q (q (q (w 0xab2352ccd90559 0x159415646a990fa 0xae01582ac8acb 0xab2359cbab0559) (w 0x23a415646b78fe2 0x1b8e6cc82ac8d8f 0xab2373ccc30559 0x2f5c15646ef97aa)) (q (w 0x1d266ce82ac8e8f 0xab23b2cda30559 0x1f0c156431d863a 0x1c2e38582ac8ed3) (w 0xab2163c2c70559 0x144156457f8afe 0x10f614b843c80a3 0xab20d9c1b30559))) (q (q (w 0x21e415640b5816a 0xa5e14b83668edb 0xab2066c0cd0559 0x19c156420d841a) (w 0xd9e5c282ac80cf 0xab2364c6c90559 0x127c15647719036 0xaa615482ac893f)) (q (w 0x23ca156c6590559 0x250232cc8f9005e 0x33ca2f9c9090be6 0x127c32b478784fe) (w 0xd6c66881368f63 0xc8c19488da8f6f 0xc36886f70226 0x44e50c8b648007))))) (q (q (q (q (w 0x1bde0ff8b9d0769 0x3a3dec0ef1849 0x4fa25cc4b90982 0x1cac2c5413f864a) (w 0x2132260c5d31896 0x240a2c5c84b0112 0x15023e1c6590112 0x18a4153845907c6)) (q (w 0x1b1c41443e386fe 0x1cbc3c947d19246 0x12b42868a1e8e5f 0x21c411584648a1b) (w 0x92115c98112b6 0x187415740258112 0x2abc27342af8c1a 0x1ed413482650f36))) (q (q (w 0x19a46c983d1038a 0xf4626f84e30ba6 0xb0415e889f0005 0x20e2001c6090866) (w 0x61415644e797b2 0x1c2c18789411072 0x254c080827a855b 0x19a42728a550f02)) (q (w 0x304c20b47e7804a 0x1f2c3fa85bb1aca 0x12822ddc4e50f02 0x1fc6387845f071e) (w 0x364463a85d90941 0x1e1453b8ae10ff6 0x1f9c25784450fe2 0x9421780e101b2)))) (q (q (q (w 0x9243bd444589ca 0x12862728c751826 0x117c082838f06bd 0x1fdc51a89530e1e) (w 0x16ec4b28b350942 0x1134257849d06ee 0x1394217844512fa 0x2c6a222c0250cd2)) (q (w 0x2cd40b78b770912 0x254c5e48c130492 0x256c4c083f70fda 0x11143b98a01138e) (w 0x24b41f7888f0786 0x250427282450cd2 0x24cc012845b19da 0x9266ed891711c2))) (q (q (w 0x9421780df0fc9 0x4044ba878287df 0x8b419988eb15fe 0xcf411b856906b6) (w 0x2514496865107de 0x2d643b9895b08b6 0x10bc0578a010fda 0x20e46ed89170966)) (q (w 0x3632116c0250492 0x13944a0833d16a2 0x1fb45ac822d0996 0x20e425980af1402) (w 0x245c012842f0492 0x139412240af9bb6 0x24b441487511282 0x2bc14480cd0d8e))))))) (q (q (q (q (q (q (w 0x12cc1878838815f 0x942178231019b 0xd7441c422d9246 0x364434c423799da) (w 0x2bfc3af8d7d02b2 0xecc44680b7111e 0x19a42c285b9003e 0xdd411682371282)) (q (w 0x9421780af1246 0x376c48b88e11266 0x1dc405a8906815f 0x7e499801f0ada) (w 0x2d65ec80af1181 0xf72116c1851a1d 0x8de32981250d6e 0x92646080b51212))) (q (q (w 0xcce26e80df1801 0x20e21d9ca6d026d 0x1d444a083330626 0x11dc48b82d70642) (w 0x194c4f782911aea 0xc9c09e4333824a 0x23c36680ad04c6 0x1824300843306ee)) (q (w 0x26f45408451018a 0x1e7c3ca87930dd6 0x37c20e84dd0a12 0x20644a08061094e) (w 0x223c0238065186e 0x61407f8d57026e 0x2c470844302aa 0xc4c6e940ad806a)))) (q (q (q (w 0x1f207fc12505a6 0x1f610c881917e2 0x160403e88ad19d5 0x11c0ec892d11d6) (w 0x3fc0df804d03be 0x2b441c865309ba 0x4941998477122e 0x7645b24047911e)) (q (w 0x20e40238941186e 0xccc23b8917015a 0x22f45b24047824a 0x245c0568839008e) (w 0x11e092833308ee 0xdd42db85391245 0x24fc2528737150a 0x24b430a8581062e))) (q (q (w 0x374c65b8d7516f6 0x9c20e81870626 0x223c09b881900b2 0x146ac8a6d129a) (w 0x106c1f889dc815b 0x160433d89b109ba 0x28640df888f0b9e 0x23ac169892d117a)) (q (w 0x20e40c28dd3196e 0x24fc20d876e81ff 0x20e407f8185062a 0x194c23b8917015a) (w 0x170a023c047024a 0x2422056c9ed137a 0x24cc05a88c1008e 0x2d60b78a66808f))))) (q (q (q (q (w 0x3fe0e181090581 0x2d613f80b50581 0xc04237811f0191 0x15e428e844e8193) (w 0x1e6c3dc8d28827b 0x1294178416f8e7e 0x2bec480876b0b72 0x76601789030af2)) (q (w 0x8662bc85b905e1 0x109c0524263894a 0x1e44b783c5077e 0x1c00280ef07b2) (w 0xb5c14883c8814b 0x242c0ec8355026e 0x25ec47f88bd1782 0x26bc36b42f19212))) (q (q (w 0x1bc14782c90596 0x20b40c2850c8593 0x2d944868bef1216 0xb2463f82051782) (w 0xbc41de811d109a 0x24244bd88ff0836 0xbc09e89028593 0x1eb46e0413d9212)) (q (w 0x20b43308de68597 0x23b44858901027a 0xb24318887f0c5e 0x2f8209ec9090e8e) (w 0x9d46dc42c98d7a 0x67445e88eb1202 0x1dac09a81310cc6 0x242c0ec86b9121a)))) (q (q (q (w 0x25ec47f813d0592 0x32644b641359212 0x16fc26784d913c2 0x19a464183ed0b82) (w 0x243420d8579094a 0x241457d86b90ed6 0x22d44bd88ff1196 0x24240178903026a)) (q (w 0x23fc131876a827b 0xbc481890112f6 0x301a09ec13d1212 0x174c0ecc507134e) (w 0x208c6db890d17de 0x1dac258841b109a 0x22d409e890b0d7a 0x23fc0178903026a))) (q (q (w 0x1a3209ac90912f6 0x20b42db818517ca 0x1f3c4e283170bea 0x106c65787f90ff6) (w 0xbc48185790ba6 0x19045f786170c1a 0x2134196897b11fe 0x191c45a86bd0962)) (q (w 0x4f648481350c8a 0xdbc4b68ad30fe9 0x133c26c873113c2 0x26441f685b70b82) (w 0x1dac1a384a5079e 0x15e420d859d08fa 0x232c482865b1202 0x191c45a86190c1a)))))) (q (q (q (q (q (w 0x23fc09e890b0cd2 0xbc48185d312f6 0x4f648481350c8a 0x4f2131c1890edd) (w 0x4d648481350cbe 0x175c2ea896500b9 0x14446588ad70f2a 0x4f613584210af6)) (q (w 0x25ec47f84a50ed5 0x1dac48442c99212 0x213452688b485e3 0xd0419a8339121a) (w 0x62409e43279216 0x232c193859b101e 0x25ec47f802f1206 0xb2448481351106))) (q (q (w 0xc341ee867d1216 0x106413484c0827b 0x1cac5608c830bee 0x2fbc26786e7116a) (w 0x1f3c625893d0996 0x1a0c3f187eb1302 0x25ec47f88cb120a 0x19f448586690592)) (q (w 0x220c2bd890d0ba6 0x24240178903026a 0xf7411e813d0d72 0x5bc4db413d9212) (w 0x2b43e5416f838a 0x1af41ad82610c0e 0x240c2e98443052e 0x23fc2538155005e)))) (q (q (q (w 0x37c5d1827f12f6 0xbc409a8883027a 0x181400142c99212 0x7e42258017032e) (w 0x1c4c3da8a0103fe 0xa7c05687350e76 0x243435c835b04c2 0x129c46589050592)) (q (w 0x7142bd897b11fe 0x4f406f8ba304fe 0x240c17881351106 0x26da001c909005e) (w 0x2e8c00183210d96 0x4f417880df04fe 0xbc48181351106 0x174c16640039212))) (q (q (w 0x21345f7890d030a 0x240c190833b067a 0xa3456a4017805e 0x9841398bef0836) (w 0x1af41ad8bc1106a 0x1a3c09a88830af6 0x240c2e9897b11fe 0x1b7a0fcc909005e)) (q (w 0x181c43d829703de 0x242c50f87eb0f9e 0xbc48185d303f2 0x110c0aa81351106) (w 0xc45a801701be 0x23fc09e82f1094e 0x242a00bc90912f6 0x243464280ed009e))))) (q (q (q (q (w 0x23fc00188b5002e 0xbc4484813512f6 0x243442b884c8007 0xc5c6d48a991216) (w 0xc416897b11fe 0xbc4818883038a 0x5e09a8ba31212 0x203c3ea8061156d)) (q (w 0xcb44268bdd181e 0x25ec47f85d302de 0x7142bd8003105a 0x242401789031106) (w 0x5c13081351746 0x199c525890a809f 0x203c35183170842 0xd0c6558bdd0996))) (q (q (w 0x1294030871481db 0x240c44181c50af6 0x5c1308ba3005e 0x3b442681870842) (w 0x2434322847d11da 0x4d4001882d009e 0x13e4bd88ff1212 0x242c027878d101d)) (q (w 0xc4168017062e 0x29c0c5800c802f 0x1c0c0e288570006 0xbc4252880711b6) (w 0x9fc4bd88ff1196 0x15ec2e9816f064a 0x242c33485df1106 0x2e8c01789030d7a)))) (q (q (q (w 0x5c35c890d026a 0x1f5a006c9051212 0x9ac210899b03e6 0x201c46d800d101e) (w 0x177c19282f1094a 0x242c2e9866902de 0x5c35c86bd121a 0x232c482827f1746)) (q (w 0x220c2bd897b11fe 0x24240178903026a 0x2bbc6bf8180801b 0xcec00bc11d05a6) (w 0xfb42658bef009f 0xbc481868f0836 0x23fc2528909026a 0x191c2d440ed92f6))) (q (q (w 0x2434076876a827b 0x4d4001882d027a 0xc5c48540ed9212 0x3b6001882d01da) (w 0x3b445a800d061d 0x195c001c003105a 0x1a8a006c0030b1e 0xca076c067055e)) (q (w 0x4d60da85410476 0x1b620dac2651bad 0x10e400441ef895a 0x186462440098876) (w 0x256c4c089c883e7 0x281459b845e83f3 0x134c2ea839912b6 0x57637e815c8477)))))))) (q (q (q (q (q (q (w 0x26044ad84d51391 0xb2601d86d2852f 0x236a166c11d0225 0x304a178c6d1198e) (w 0x10541d8432789ba 0x338c012433386e2 0xd1e01a80c48673 0x10cc01d80e10eb5)) (q (w 0xccc2288be7073a 0xcce20d83711146 0x24221ccc6990189 0x9642ad43bd976a) (w 0x11ec28289e508ee 0xefe3e485f484b3 0x230212cc2590cf9 0xb2c3bc43c58d7e))) (q (q (w 0xb2e66983750ae6 0x10bc25284d709dd 0xf663358a028793 0xedc1d880150591) (w 0xc0c018820c802b 0xbbc41d40318b32 0x2a942b3420d904e 0x62454242c98ac6)) (q (w 0xede10982e885df 0x15b40db806f1695 0x2ecc32b890f05d2 0x11e448b83dd197a) (w 0xfb60068477001a 0x162417485ed121d 0x1e8c07486570b2a 0xfb600683ed08ee)))) (q (q (q (w 0x11dc1f68479122d 0x2ecc48b43ed801a 0x348417443ef85d2 0x245c09b806907e3) (w 0xfbc0348a08882b 0x10541ee82ab03ba 0x48c31988b708f2 0x77623c89170712)) (q (w 0x2ecc2b68d1305d1 0xf741a982530cae 0x3423c891703ba 0x776006847707da) (w 0x602129cbb305d1 0xaae048809d06ae 0x1ac21a9c5b71865 0x11a41ee83591822))) (q (q (w 0x6b4037833700ce 0x46409180fd061a 0xe9a1abc7650c96 0x1ac423785e50bd2) (w 0xc3c10643898c96 0x250402a8922874f 0x1414015847911f2 0xfb600681dd17b2)) (q (w 0x3284163876107b9 0x15940d784790d86 0x2f64282867b07da 0xda0d7c00d03ba) (w 0x20e20d7c1af0cfa 0x11e447c84a7063a 0x6bc1d385050056 0x14140158bd9001a))))) (q (q (q (q (w 0xeac12441af83ba 0xaac31f4249894e 0x1cc361863e8557 0x19f44f780e9026e) (w 0x5e427b8150858f 0xb1c005809b0302 0x92442c8a15066a 0xc34282847311f2)) (q (w 0x20e433483dd0606 0x250433e8037061e 0x62420e8a588493 0x12b469e806b1032) (w 0xb1c1d58858858f 0x92407a8669095a 0x19f418780371072 0x77400682371182))) (q (q (w 0x6be5ec8941035e 0x46608c812313dd 0x48e0068479035d 0x12b452c82c71be5) (w 0xd5c1a941af8836 0x6142498a8505ba 0xe2408f8859029a 0x14cc16881b70c52)) (q (w 0x1ac411885e91246 0x3d40d786670c02 0x12b43258007000a 0x53623c841b1072) (w 0x17fc3c987e10091 0x61452c8511150a 0x17944968ab510b2 0x106c256823d0d62)))) (q (q (q (w 0x21643d48818835f 0x199c52c81850312 0x106c0a68119035e 0xf74181864b0716) (w 0x20e4256830d066e 0x23e4282830f098a 0x19f401b847908e6 0xddc06b86cc829b)) (q (w 0x170456984ef0e42 0x2a143ca86010cda 0xd420d8d31151e 0x12b411e89330716) (w 0x6ca01ac1850996 0x248c2db82d10c4e 0x3d420d8805150a 0x61434a803513de))) (q (q (w 0x13d43578859029e 0x23e40a684cb09fa 0xdc41c84ad08e6 0x19f4187830307ba) (w 0x34091847903ba 0xaac40c400d97b2 0x132c0c2818910b2 0x106c2828d310a22)) (q (w 0x1b0c2cd40359072 0x2c2441c40d78cfa 0x19f449f830f001a 0x35c40c41239282) (w 0x141418683350246 0x116c015848081af 0x32f44284123801a 0x160c5e1820d19e2)))))) (q (q (q (q (w 0x10bc32b849f0e0a 0x135c425414d897a 0x1ddc477414f91de 0x209c23e88388367) (w 0x71431c41dd895a 0x9262f988f8846f 0x2a8a155c45b17b2 0x248c334842f019a)) (q (w 0x336006894111f2 0x245c163c2e3096d 0xeaa16ec84f116e 0x230442c8839095a) (w 0x83453442e38cd2 0x23ba18ec66917de 0xb7451b82e90056 0x3448d884f116e))) (q (q (w 0x212c16388b285bb 0x2f642f942c791f2 0x2f6418885f286a7 0x23e21abc00d08b6) (w 0x18fc1ab838997b2 0x254a1abc47f08f6 0x984265820116ba 0xd6c35683c3032a)) (q (w 0xd0437180ed00c2 0x17cc40c83dd021a 0x16445ec88591182 0x116c23f8aff05d2) (w 0xd061ab847b001a 0x1c6c51d87cf0c25 0xe9e3f787e90fd6 0x33e44a086690d06)))) (q (q (w 0x107c43589230a66 0x2ec403083c304a2 0x12cc40c83dd066a 0x2bfc174830d17b2) (w 0xfb468c88f887db 0xd5c23d84e70682 0xba433e8037061e 0xd06006847f15fe)) (q (w 0xe9a1abc65d11f1 0x3345ac841f0a66 0xd5c5ec84b31032 0xdc187847b09ce) (w 0x1aec57f82e90cfa 0x33623f83410786 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,767611684168205080676144578579),(1,14362280022),(4,117112150016204),(6,704564),(7,14631420108),(8,6235476935654773530676),(10,1012734087889932557149410598930),(11,8486502177489556930719),(12,812186592599971418776158175302),(15,74960153085612300090122292),(16,15385039450175134900229),(18,8322211925),(21,123159597883444),(22,136903426236500),(23,2040039),(24,1040457419548074036),(26,479158781856978009935796303998489077653556),(27,2064508),(30,6287759928510736232138759754465301),(32,140204712902839),(35,9150125539248090554399),(36,4612240021110173220910),(39,1035949972368195743),(40,140200014569524),(42,572025878931538005),(43,6936846556150166541254919729627140),(46,940872212810579066202964213789),(51,137999716352052),(58,15099961385),(59,131407076188334),(62,74959784096699728287170576),(67,108313439240333),(68,16979255381),(69,123709890871453),(78,8264934065977940910215),(79,74357461319992923332534415),(80,927845989125062799),(81,113260906021007),(82,67707963290056719189737605),(85,11990861078954968186946),(86,15384998935372486844436),(87,9150409285268283236383),(90,93693817303197135623413787),(91,1873556825593995332),(96,3099179117818564100100),(97,10404368998033204142103),(98,102762605791365006471888902),(100,4990076945549982334363380362035355),(101,636378258216773486448148144275),(102,8301854580670389682228),(103,100067571884085),(104,604168541831037677552123215924),(107,9372062969571268370484),(110,3984960646211910934569),(113,9408965512752537133215),(115,999920074226901139),(116,10000425012),(118,633902376145634576275153748020),(120,10537312308),(122,10000310324),(124,14295408692),(126,9798992004),(127,93693817303195486557298695),(136,19042574055921803428151300),(137,140749770563734),(140,1117010915222388856),(145,136354475614260),(147,1148536113151058067),(148,9482387620504831451221),(151,963870386419851397),(154,604183958513249633632395526277),(157,4686035998007800537108),(158,1148554806459433117),(159,421971238626495625348940635779010127872006),(163,557121078272726585324201902213),(166,5111731788485803109801059110543412),(167,8265096195010676318292),(169,1004404982089474194),(172,3726625139647538602004),(174,13023815664798793941012),(180,14057162137485802512482),(183,2576138397908276546015288344617001),(187,67405731727066671241920652),(198,421967749017621098016838501415330152333316),(199,1130524467044843668),(200,232759024547746369773009944598),(201,136354475966551),(206,572025878931578965),(208,107598382910851810972770309),(210,10773348923201055662084),(211,999903583431549070),(214,92919806599220),(215,23295470275712067836370663026597717309193699475485),(217,8265096177968782958676),(218,13577272069241694445609),(219,125905155432500),(220,774711505958502453),(221,3800443658184346435652),(222,1026915284114505781),(228,3726679203736405581906),(229,309517050082189996045583687721),(230,17614340000011127101951973209923690502),(236,314470019017617731374211850271),(237,3837359664329499262984),(238,702630269400391773),(242,1035932929870848134),(246,140200551833772),(247,126035128817723472588546068),(249,1148548762098712766),(250,140204713033911),(251,1711436586065502237),(252,15237582622516214161430),(253,563017030140936277),(258,1148554810553196722),(259,9408965504507206557855),(260,14094852773211485429791),(262,1135023664799686749),(266,1806001728584532012),(268,563006585048891477),(270,93393356740225405496360968),(271,12483674284),(273,844313494799583576927473614903),(274,7464199112992829002547930111213584),(276,126035128795205474451865645),(277,8377209640306520280663522527338518),(278,12987079838376688607261),(279,1148554809613672598),(280,563005484933226578),(282,4649875535349972517949877382022667729516273670),(283,314474552747736232911740149791),(285,15237479035876695269455),(287,7464694288403194724572744542183446),(288,63477289743554283426720013296689405960),(290,69825901346903),(291,13503584176538181550119),(292,76775940094476393236381816),(293,1035927981732978822),(294,1564849),(297,1376377),(300,16980385847),(305,37782510914157413711192081),(307,1585320401322631185),(310,15089657353967874932752),(315,12483698833),(317,127005875216534),(318,136903425523796),(320,139103724560551),(321,1720444885033271375),(322,1878070867561734170),(323,6287809439160762819127105703559172),(324,12282388532),(325,1878069771070382116),(326,711654512695975969),(329,7748474768760792842387),(330,63145591211938056954041315745671364652),(331,15237582622516415488022),(332,17114833087),(339,12013838388),(340,9482563290030108901428),(341,9372062998712487755863),(342,5030604613557423993405212660760607),(343,135800693096500),(345,140204712779959),(348,38388006882171852031696951),(349,4259845248345752555751187806153792649815056392),(355,614082339269314673092453892137),(356,631423777533779945867128914054),(357,3800484193329771479060),(358,140749770580125),(359,572025879401316414),(360,1031422181135917108),(361,104465886920854),(362,1540282755446136839),(365,106691540755986326418145288),(366,628948501622750373681455431732),(368,139649050722388),(369,614073271440214840638880809057),(370,1878069771070382165),(371,2576140874392338474293129160089644),(372,1376296),(374,572025879065829470),(375,37782916796576829731479569),(376,519972560299795228375286837202176205438980),(379,127005875388551),(380,4686035998007800537158),(381,837764099362381959),(382,2555846082063747991168796903096350),(383,136901480038559),(384,9076897086833086128283),(385,1531956),(388,77682671343608384193224788),(389,562996686424023069),(390,1417268),(391,1286196),(392,140754602303540),(396,9408726791184349970564),(397,71335183677961896652873934),(398,345768759814501293245225373989072781426720),(399,1135009372222750773),(403,1720444883153936415),(407,229256563753043),(409,3791573151497639196496790960405645673124872245),(410,12819202207),(411,17114325164),(412,391859900583944221),(416,9445746375722282418228),(418,1040432130780553366),(419,102763675765575525170003988),(420,9445881505701604614294),(421,2068969201561778894193766430818310),(423,58654720877684291098135415019857788983),(425,9372062999811999383637),(430,4612140928724499865629),(431,32039855016569794759639046),(432,881516675039932465394288345092),(434,224307217989731),(435,9002835359620735737908),(436,37782141979262745380798493),(437,116008275722372),(438,114852565035854140124397653),(444,1878069770869022805),(445,2150098843603716459575852614696964),(446,11953940565911115702276),(448,77077544414117043620905126),(449,12544348973408069525572),(451,563003286044237904),(452,16644735060),(453,67),(456,124825649622829122424791054),(460,8052958443916356020440079561826310),(461,9335169516062693638264),(462,812187197062890234389511913540),(463,1531271707766267924),(464,9076838540037728886919),(466,117661570228358),(468,76775866388575340004229286),(469,38387896215218206508572701),(471,37782732329137192617812006),(473,9150292208173934755960),(475,1044931881580167208),(476,15053020595190753755202),(478,103372308125947652242915350),(479,272379453477299941392855384086),(480,38388006954236044213231703),(481,16644374633),(482,1139547060267057206),(483,12987079838376689066064),(484,37782510923167363556958228),(485,1616845598848942160),(486,16913375373),(488,95044101629427349134844798040140176376119239838720041),(490,59152755433121046056936128967443071012),(491,34714098371530974360876913147404788462411283841030),(492,208915598630997),(493,4612149944717901332500),(494,1425460),(495,563005485268770898),(496,1603350193733673028),(497,604183958513326212420327342132),(499,15385147559110341468186),(504,11275280439),(507,227057674674255),(508,812186593374775213263990423622),(509,140754602557599),(510,56494339984085082871225853295850856454),(512,932341889620869256),(513,77078245480472634096861318),(514,1585320401323089999),(516,563005485268787285),(518,314474553006017673192249245754),(520,767551538632800114839398916127),(521,77078245480468785201930390),(523,8032745365302281415640391833042985),(529,9408771827179013193873),(530,1022438075987951764),(532,15034097808),(533,1071984270166769830),(538,1540300897656692758),(542,623996741022769880327166271538),(544,1531277205459083284),(548,77077544251975361669415054),(563,139654687866976),(566,3800466180031243804754),(568,31435797800010367656861704),(570,1148555910400827551),(577,631423173033954123608812273836),(579,1531276106215890964),(584,9150242665829321703544),(587,1148557009979424983),(588,1121500773102043188),(593,32038674262801896899411984),(602,1130533264211607716),(604,121510330744989),(605,117108525678728),(607,202317321011297),(609,1873567272162541630),(610,1135030266232471708),(611,1135030266232430748),(612,75567051024171495647273014),(624,1116993323036246046),(627,16644276252),(628,9408947493956987871391),(629,572025878931554366),(630,9150598493085333971064),(631,29319919527918515348176916),(632,9150296699128104345687),(640,42374213577181429352227435052864430230),(645,1945623764675502100),(646,38388006895683749955239965),(655,222108194734179),(657,16712114228),(659,4686036001307275018281),(660,16443416628),(663,1107986125593870502),(664,139104663568484),(665,16443547700),(667,1049447026616762533),(668,614092012668444265344075858053),(670,1062977070777794724),(673,17114833127),(679,4990047236500344315688310736748678),(680,2109625640724585885447466298687510),(681,1477234008789426193),(682,100615448477828),(684,136904230830164),(685,1139547059529613432),(686,1121496923536261172),(687,1657456061021814825),(688,2576175537922622588514281898549284),(690,125905423982644),(696,140200014692404),(698,12986944727638283509791),(703,15906471988),(707,140200014766132),(709,1139528367697281054),(715,841874185612567443835506540596),(717,140750240227380),(723,32946955232168386186657838),(725,136354743648361),(726,1139547060669759608),(727,1585336894333091927),(728,1860043276791988246),(729,32644834507279763107266628),(730,31435871731117794429165575),(738,1657393387718156329),(739,124805576818740),(740,5192928284428571879603474630172792),(742,3800466180030907809814),(750,756690507426242588),(752,13503584176538181550126),(757,140202162643103),(759,9371648620261259255829),(760,87421107708039),(764,13577880057941779415088),(769,4686035998008136097824),(771,1657385142521823273),(773,1878068121400131634),(776,73752887513523093794529332),(786,3099179116718851145732),(790,9076798001589943164999),(795,1035907085978312785),(798,9445687775043271245840),(799,140748159852596),(801,1121500773101920308),(812,116556286443604),(813,1152991331984662629),(818,15436669071),(823,421967748977118176718304515290640926556164),(828,1117009815576559736),(830,2072628),(832,119857170497588),(834,314474552895314694600280088624),(836,75566940564456010818404530),(841,716158662146621576),(844,14647097636781151133702),(845,12819095709),(846,77682892848727232232439986),(847,636378258290582980741996101810),(848,4612122919274128515094),(849,77380661420849018577420432),(850,117109935079476),(851,63473212927221098099349964316182241324),(852,1031424931324395572),(854,1153061708313116862),(857,140204444549172),(866,1769950938648330244),(867,125906363392052),(868,117110270623796),(870,1787965337157812228),(871,126033542186047456325828627),(872,1823994134176776196),(873,1842008532686258180),(874,38387453524886736060530736),(876,15385147558008480768020),(877,4612100396326108700692),(878,8191322758108935544991),(879,4612100396325907234836),(880,3547445),(883,999899733865783348),(884,1477237856945709064),(886,1769972931565568044),(887,9445881510100389396532),(888,1540282755446136851),(889,3252501),(890,208915598639187),(891,3657725147760045242221036917539496693059624968),(893,3350811),(895,3547421),(899,131401304367238),(900,88558502237201202464522306),(901,77078171616918099740000308),(902,3252519),(907,3481897),(909,3547433),(910,1540287703248683030),(911,14942340130748496445506),(912,1783483730447679532),(913,7261734061884462672133291944763462),(914,37782510954693658782457885),(915,1842030525603495980),(916,12618144951404469870623),(919,13023973329822777008169),(924,2892087),(926,38387195225412265564250143),(929,616558218462432709806098407508),(930,15385147558008480768036),(931,135252212523060),(932,140202833420340),(933,1040435979809554582),(934,14462814841979846115358),(936,140200014921878),(937,14352026303792258015238),(938,3252549),(939,208915598696540),(945,9371513496330056687701),(946,140754602500148),(948,9445854487954815524916),(949,16710811732),(950,70126220964851420188672052),(951,37782510914157413711216669),(952,1044961019913642036),(954,12544348973407935283220),(955,69825901371479),(959,12282282143),(963,11363577186163427287069),(965,93695551301644764466978838),(966,11879555217),(967,1153061707440185501),(968,31133049840777345768955926),(974,180324470693905),(976,3800466176178926116886),(977,1008886589873487968),(978,436896997912608790),(981,3449189),(982,3481957),(984,125356607479860),(985,1076464776828543126),(987,6004227125410519681696056610201638),(988,3481959),(989,25692699185069677875634181),(990,7231862353554427674757),(991,936835043887775880),(992,61147003097275227364555517762478899266),(993,9335088446873300566118),(999,3481969),(1000,9150409302312928182324),(1001,314474552378729280099683065878),(1004,991335),(1005,12986944728738600034321),(1006,1116992766971650089),(1007,26297162094878091974615047),(1017,1117012568181407864),(1023,1967626492090027840562326124363805),(1024,1148555360443572383),(1025,1148555360644874430),(1026,563005485268844629),(1027,309521885453296455196713787433),(1029,16913473660),(1035,4686035998007800537120),(1039,1148531716178305178),(1040,572014333119815688),(1042,104465886683271),(1043,954848891298914397),(1044,1116993323036344440),(1051,1477237308465479748),(1057,14056905430107817664580),(1071,126455112474729),(1074,563005482517045289),(1075,1950089428668424228),(1078,140749770563729),(1079,3800484193329906098217),(1080,124825059254940277282226198),(1081,131407076245671),(1101,314474552489432272435614580767),(1104,74357129229051205103542439),(1106,1585336894333091919),(1107,86321730224261),(1110,13023973330373137121318),(1111,13023838211935801090077),(1118,100617059377302),(1119,119687567306487366479626277),(1123,1711554783766814797),(1124,14130485214428430483478),(1129,563005485268828192),(1130,7932955736241568268438),(1131,87421711687823),(1132,1148518522240204950),(1133,1819512527466643500),(1134,9408956492908697215096),(1135,1035944471051493460),(1139,14648255077280829849604),(1147,2576175536713918129826338148057129),(1166,77380661434359820144066734),(1173,1657381843852976176),(1186,1540287703718486098),(1187,6235476935105017716788),(1189,4685936913315822444552),(1191,1720444885033271358),(1192,14093884498192558907423),(1193,1540282755446382614),(1194,208923115102330),(1195,1720444882952806462),(1196,3416421),(1197,3383639),(1198,8301958157414907936913),(1200,3383607),(1202,3416445),(1203,3121505),(1208,106692389477358200485765142),(1209,103670074928321627548999702),(1210,1540282755446104086),(1211,77078097766906256881344662),(1214,1531274456680013844),(1216,3383679),(1218,572025878461775934),(1219,995412629462950021),(1220,1148554809076801686),(1221,12617964806318856790047),(1222,117661570228367),(1223,3121521),(1225,981885336094474395),(1228,136901412257846),(1229,38388006954236043609112624),(1230,572014333119815728),(1231,139104864895004),(1232,11437553313092724973609),(1233,1148505326489878670),(1234,1387139475247112228),(1235,3137889),(1236,38387453493361538668937248),(1239,12483698857),(1240,141295700902008),(1242,111527244034444843116969992),(1243,11437445230550093045801),(1245,9408965503957450809503),(1246,3416405),(1247,124825649627337669183201321),(1248,262470492037476332793191841836),(1250,3514721),(1251,3449173),(1253,1148522370866495638),(1254,8486529217774857560160),(1255,572025879065829414),(1256,81919253839900),(1257,1022608294668062850242652594198),(1260,1116974629257904180),(1261,139104663568468),(1263,136354542321748),(1264,2576128490155799620174094440783916),(1265,9335097462319832473764),(1270,3416373),(1271,1116972980930379896),(1274,208915598639149),(1278,9408825870374541697174),(1279,29319845709414273399390228),(1280,3514709),(1282,3383655),(1285,15089819494550180372486),(1287,9408965508355497320620),(1288,115465033918152339079282710),(1291,954846142989500446),(1292,140749770711190),(1295,1711437685778554909),(1298,193520556818524),(1299,1157562007659987028),(1300,70126220933327874010955926),(1302,77078097897519443577815218),(1303,42207532655818064223487422192606650504),(1304,628941247698974383220349649038),(1309,3449161),(1310,31435650401713008196976648),(1311,31435650392705809076453384),(1312,14295171158),(1314,4685936917166730756134),(1315,554644290319050844056945598517),(1317,4612235510914549981264),(1321,631423777459952417382086205590),(1323,17114259603),(1324,4612235510914415722528),(1328,1148538315798208669),(1331,11437260579666835972134),(1334,1116979029250982008),(1337,38388006895682650443800607),(1338,1585336894332592145),(1339,3514711),(1344,12544222866021097578525),(1346,4612172460519632535584),(1348,9408911461862038323398),(1349,1540282755446382662),(1353,140204578291884),(1354,77380440032886435764535392),(1355,3514697),(1356,140749300818077),(1358,1585320401456832529),(1359,1531279404817883218),(1364,4612235505416387600413),(1365,32039855025580842439712786),(1369,1950089428534181908),(1370,631424986976103888759909769366),(1371,130870057148278909912268808),(1372,3547447),(1373,12986944727638283100177),(1374,1116980128896811128),(1375,1477234008789426184),(1376,37782953658532082238308398),(1377,628942456624852525950700363860),(1378,1477237858892300356),(1381,37783433354950489835978772),(1383,14610298737421724516418),(1384,1130507972356915350),(1385,1878069770600489028),(1386,33249297399070480161701920),(1388,1477236208819634246),(1390,314463067140644518311135330335),(1392,3481929),(1394,8560320698775009263749),(1399,999899734335545494),(1400,732891937948003540729415933990),(1401,9408947493956786569375),(1402,8191340761509711290518),(1403,6247586343999069434111789747290132),(1405,1153058410315161769),(1406,4686035995259021221919),(1407,15100870713),(1408,1612345298226176038),(1410,29319919505397767626555414),(1413,67707446749697457930748040),(1416,628937618781445493064722997332),(1417,1544788003199983624),(1419,113260906135695),(1420,1544791853302857796),(1422,1914087020935061521),(1424,8265069183311872639112),(1425,74357424264358147099336872),(1430,7748766872050519959116362566647870),(1434,208915598884909),(1436,124825649627337670324174870),(1439,4686035992510107918365),(1440,252559716987521837668862312452),(1441,77380661402821424854696095),(1442,1720444884832018526),(1443,12544348966810663755796),(1444,3023159),(1448,1153061709185532094),(1451,3657466509564609364549745593785629328673931268),(1455,103669226170917107970375688),(1456,1117019716415586404),(1458,1425565),(1460,4686035991410394767380),(1462,8486511172590022500448),(1468,1008898683628757088),(1471,1031444175731146949),(1472,3800443658184345960468),(1473,14093884498192089145375),(1475,140749770719389),(1477,37782916828106976133873700),(1478,140748831056029),(1479,12618009843415648755743),(1480,1157562008867946598),(1485,208915598884965),(1487,9076838540034976899143),(1489,92362802389045),(1490,4685936913318104317974),(1495,140200014921894),(1496,140749300924575),(1497,991273),(1501,8228180198764080906376),(1502,4686035992510107721748),(1504,2072750),(1506,9150233644883486449693),(1509,125355601207437),(1513,26296424225115143793795092),(1516,121),(1517,9445881521647878914225),(1518,140748159950993),(1523,1477237858892283912),(1524,1720444883154198590),(1527,1144031963700273247),(1528,1116994974048518160),(1529,92919404068999),(1531,136904633532512),(1532,136354743525417),(1533,5030587284512900145911517152313464),(1534,140204712845471),(1535,105011816611870),(1538,108202698242201285109932073),(1541,1148557009710989502),(1542,62568921720526025079791752),(1550,208915733127269),(1552,208915598639163),(1553,9408965508355497582782),(1555,1720444882952527919),(1559,9298163434072474353694),(1561,74962403890190398388502692),(1563,140200014823574),(1566,89464347826474012186419205),(1569,128452205509049651562856456),(1580,122408425186410819356295234),(1582,13577366645385034596400),(1584,262474118076930293647676858374),(1586,9076798001593969721415),(1587,1008928926440464542),(1594,1720444885033402462),(1595,1589840495839526974),(1599,1107986125593895081),(1602,17114833079),(1608,1540298698834763798),(1609,29319919527919614859411478),(1610,63477573991950504935607605853692813374),(1615,1148557009711120574),(1618,127005875388591),(1620,89464347826477860678582289),(1621,1153061707238858909),(1622,196819494387791),(1624,33249297399069380650074144),(1627,127005875339414),(1629,37782510954696409709019158),(1632,1585320401322614801),(1635,1720444882952609847),(1638,9445881505702812721327),(1639,13208332683068834242601),(1641,1531279404817883156),(1650,16040902799),(1652,1540278906819895303),(1653,1585320401456848913),(1656,29319845718422571293335581),(1659,116010960257179),(1661,2924853),(1662,1855513836359401492),(1666,14647106643980540108804),(1669,118211661512887),(1670,3837359667077674434568),(1672,1148555360644874399),(1675,119687567288493311217205314),(1678,15385134050509878386741),(1679,1387139475247112212),(1680,8120623145),(1683,4612140935321770958889),(1688,1585335794821480533),(1691,124825428261900238379737129),(1694,118208171507848),(1695,4686035998007800537143),(1703,118210252169382),(1714,115465033918169381509677135),(1716,9076843046387410583591),(1717,123314344715807602564980802),(1732,11363446580124294914068),(1735,1477234008789426183),(1747,17114325149),(1748,140754602557597),(1754,140754602500253),(1755,17114833065),(1765,819734303528853558),(1769,12819292332),(1772,136353804877921),(1775,2535563671855448907461402336337926),(1779,140749770662045),(1780,3800484190580791099414),(1782,12101532540042435690501),(1785,9150296695278269636637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14540c081330551 0xf741aa80950a32 0xd4e22d83528553 0xd4c23d82c711f9) (w 0xd0435d80cd0552 0x33600682e908fe 0x16ac2bc80311259 0xe245ec89330022)) (q (w 0xc3400686c108f6 0x2ec415542a9819a 0xc34006847b135e 0x334154847f0606) (w 0x1204066c0cd0e92 0x110c154c00d08b6 0x7145af8952858f 0x204454a810d00c2))) (q (q (w 0x13fc0fd884f116e 0x132c04283e9001e 0x199c33a85250a6a 0x1ab40ca81b70a6e) (w 0x3b435184290b42 0xc0c130827704a2 0xc3c33e8443098a 0x15b43208523005e)) (q (w 0xc3419b83dd0d66 0xdc006835b05d2 0xb1c19b80cd0cfa 0x102448f4085861a) (w 0x2143b480111226 0x3416386b30ada 0x110c066867d006e 0xb1e0868cba810b)))) (q (q (q (w 0x22cc0a7884b104e 0xdc187800d11de 0xcdc1ad414f8cfa 0x12b41634341861a) (w 0x230441c8859051a 0x19f401b830f122e 0x60c40842c7801a 0x60e146884f105e)) (q (w 0x53c23e8bb3058d 0xba4066830f0306 0x132c18189af04ee 0xf741a082510d5a) (w 0x53e1868085066e 0x12b4343840500b9 0x154c1fa805c851b 0x28ec34383c31962))) (q (q (w 0x1f6c3ca879712ca 0x206425684210312 0x11f45d989171072 0x19f401b830f0716) (w 0xba4130823d019a 0x132c18189af04ee 0xf741a082510d5a 0x1ca02ec30d066e)) (q (w 0x4dc0bc86810016 0x16e447881b7142e 0x1f6c3ca89650d0e 0x23bc415880d104e) (w 0x53c0b384f900ba 0x93c07686ad0996 0xd044d7827704a2 0xc3c04283dd066e))))) (q (q (q (q (w 0x19f401b8303061a 0x226c42c400b819a 0x2ecc460894101ae 0xdc25684210312) (w 0x3484404405d8cfa 0x195a02ec05d1032 0xba402e88390bba 0x34588802b08fa)) (q (w 0x17633e8037061e 0x11f41748d21122d 0x17445b88ef0056 0xbc47b891080bb) (w 0x26bc1748bb3122e 0x213c19a835b04c2 0x22dc41784b315fa 0x341c5891b1226))) (q (q (w 0x174181830d061e 0x19f401b80cd0016 0x292c69f8dca80e7 0x324a042c66909aa) (w 0x7439084d31a0a 0x19b402485c10882 0x296454289bd15a6 0x330421081890f2a)) (q (w 0x24ec462883d103a 0x10bc03984a5010a 0xc3c006838b00ba 0x2c066867d006e) (w 0x217200ec3dd047a 0x176462883d19e2 0x116c2528bef130a 0x12cc57e4073885e)))) (q (q (q (w 0x246c45b882f109e 0x11f416e407380e6 0x15ec11b408591de 0x23cc45988fd0c7a) (w 0xba4006802f08fa 0x53e32b82e281db 0xf0c0a786571281 0x19f401b830f01da)) (q (w 0xc72076c63f014e 0x20ac47e863d030a 0x1cc04280ed0056 0x29c31f859b0642) (w 0xc3c006845b003a 0x2c066867d006e 0x7606b89168017 0xac17481c51489))) (q (q (w 0xbc488807311de 0x1a3c33e8037061e 0x213c27288b7065a 0xdc34782dd001a) (w 0xfc2039c0cd0cfa 0x21648b88b70056 0x2c039891b0d72 0xc448840d7819a)) (q (w 0x53432b857716f2 0x246c35c891701ae 0xc34187800d00e6 0xc600580cd0cfa) (w 0x1ae4039c0cd0245 0x1c9206bc2530016 0x2164460883909ae 0xc3c00686b901ae)))))) (q (q (q (q (q (w 0xc4005867d006e 0x33423e86c281af 0x3b633e80d70016 0x22cc42586690755) (w 0x48e41388fd1056 0x34fc4c08b451175 0x17433486830fc6 0x3b44138123085e)) (q (w 0xdc18786c3005e 0x2fbc00580cd0cfa 0x3422d803101ae 0x19f432a86c28063) (w 0x176347800b019a 0x196206bc47d104d 0x7ec076c8df0782 0x3426a86690b26))) (q (q (w 0x19f401b82e9005e 0xc402e801d08fa 0x84a091c0cd0d1e 0x45409980fd035a) (w 0x292c2b28ac2829b 0x4dc037841b01fa 0xac5f98663029a 0x135402e801d0246)) (q (w 0x3422d868f0cd2 0x33433e8037061e 0x176018800b06b2 0x289c5c8893b128d) (w 0x48e006802f0d72 0x53632b89330021 0x334015812300e5 0x17412980738016)))) (q (q (q (w 0x248c2dc8b8a8247 0x132c1e5414f8786 0x2af41c981af180a 0x53c29082d1125a) (w 0x171c0ca83c30836 0x186430f86270a36 0xba41aa800d0716 0x23041ee805d00e6)) (q (w 0xdc1878839095a 0x334018801d0cfa 0x1a7a0a7c1230016 0x27c0bc818119ee) (w 0x1e6414641ad8c92 0x2afc3af8ae112ca 0x1640d6892d0726 0xe2c1688abd026e))) (q (q (w 0x20e411e852908b6 0x27c0598818835b 0x1e544968cc10c92 0x2f2c308828b01a2) (w 0xa9c0d68bf91246 0x14a4174845b032a 0x24b2068c839095a 0x27466785a50a9e)) (q (w 0x28144e28cc11032 0x16e434387e30fda 0x2304174845b1246 0x19c0718839095a) (w 0x1cc0a780d1055e 0x2c1ac835500ba 0xc3c181867d006e 0x7415483dd001a))))) (q (q (q (q (w 0x38e01880cd0246 0x237429d82070b45 0x1a9407183e30afe 0x340a780d100ce) (w 0x19f401b8303061e 0x174039835506b2 0x7415483dd0a52 0x48c00580cd0062)) (q (w 0x1f8c68285b08063 0xdc41bb828d1a2e 0x106c1d781bb069e 0xf740e2842f047a) (w 0x24ec462883d11fa 0x1ae406b847d1722 0x1cc1748031005e 0xc3c006838b00ba))) (q (q (w 0xc6005867d006e 0x1a0c17489bf0fc5 0xe4c2ac84b30022 0x246c2e986690af2) (w 0x3401786b91222 0x244c005867d006e 0xc3c018882f116e 0xc4042800b819a)) (q (w 0x3340058481019a 0x2732005c00d08b6 0x195c2b68b6d0ee2 0x1b1c293890e8063) (w 0x45c27282e90f46 0x190c48d884f0e8e 0x81417f86470932 0x244401889170a46)))) (q (q (q (w 0x341ee8dd3194a 0xa2433e8037061a 0x16e449340318016 0x60c20d8603150a) (w 0x2c8c5e582550166 0x191c2ae86110a5e 0x209c291820505fe 0x32941868dd3061e)) (q (w 0xdc005828907ba 0x176018800d0cfa 0x174496886f1245 0xdc0188827001a) (w 0xf74652830f0cfa 0x176174800b0512 0x1c2c156801d10b1 0xdc01888270016))) (q (q (w 0x1552018c30f0cfa 0x1b1c01884990c86 0x2c1868dd300ba 0x17601688f88063) (w 0x183432383671051 0x1740188c7f117a 0xc6005828907ba 0x94c00586a90f61)) (q (w 0x217c32b40318062 0xc41ee8ca50056 0x1192015c00b0512 0x161c080885909ae) (w 0xa2400682050ae2 0x6fc6f4892280bb 0x15c45d7870b0202 0x3430086691282))))))) (q (q (q (q (q (q (w 0x2c144867d006e 0x74116885880cf 0x256c4e2805d05c2 0x19c34187e30fda) (w 0x1b2429484431072 0xc401581dd0016 0xe4c187867d006e 0x11f4018401d801a)) (q (w 0xc400e892c8063 0x2c14483dd194a 0xac01889170056 0x1aec3b286ee803b) (w 0x196c3e88a188057 0x2504496867d006e 0xa241ee8ca50056 0xc6005801d08fe))) (q (q (w 0x145412286e709e1 0x2504496800d0d52 0xa241ee8ca50056 0xc4005801d08fe) (w 0x139427082d28063 0x248c4e782ed037e 0x24b401589410062 0x341ee8dd3194a)) (q (w 0xa2433e8037061a 0x2f64005801d08fe 0x7623f89d88017 0x1df40e2826b156d) (w 0x165c460881900c2 0xba457f857b08fe 0x1aec02887650622 0x3421780250fb2)))) (q (q (q (w 0x2c07a80e901fa 0xac23f89408057 0x7600587d9003a 0x165c26f84e30445) (w 0x10bc2e988c1048a 0x276407884e70966 0x3e43ec855b006e 0x74006845b0016)) (q (w 0x132c37388588057 0xac12280af003e 0x743ec800d13b2 0x64c00ec47f0016) (w 0x7e00580f9001a 0x6ca015c77711f9 0x2c07c800d003a 0x19f41068d0c8063))) (q (q (w 0x2034174818900c2 0x1acc2b683110eca 0x7c01888fd144e 0x344e888ef0726) (w 0x7400580f901e2 0x190c2cd8808803f 0x34141748bff0aa6 0xddc25f8acf0022)) (q (w 0x2b843e784cd06e2 0x6ec5c083c90476 0x106c3b9877908da 0x942178441104e) (w 0x2042018c5790726 0xc441748779163a 0x20bc48d8011073e 0xe4c2bc80311226))))) (q (q (q (q (w 0x3e407880d50716 0x3f400e800d003e 0x4600580f501d2 0xc609d8b69105d) (w 0x2c07880d50022 0x3400f8025085e 0x10bc0184011803a 0x30843934031804a)) (q (w 0xee417485c5036a 0x4a43e787ed06e2 0x28040dd84cd09a6 0x106c23685790ef2) (w 0x246c49d87630882 0x9421786b90062 0x3c406a838b0022 0x3400f801d0016))) (q (q (w 0xc601a89ee8023 0x4407480f50afa 0x40422089bd0f2a 0x9407c88271702) (w 0x2c06a80f1003e 0x195c018405d801a 0x1e545c0810100ba 0x3542208827137a)) (q (w 0x3a407c80f101ea 0x3400f80250016 0x1f6448b401f8022 0x4600e8011003e) (w 0xf0a00ec06905d1 0x24b42b685ab0eda 0x2c07c80f50b1e 0x2af401a401f8022)))) (q (q (q (w 0x1444608b8f10b2 0x12cc07480f513de 0x26f43ca877312b6 0x20e401280d5073e) (w 0x2c078801f0cae 0x16bc4a04031801a 0x26f43ca84b30062 0x20e401280d5073e)) (q (w 0x2c078801f0cae 0xa2417b4031801a 0x137c2068222806b 0x30846b28acb0572) (w 0x26044ad84b3085e 0xe7c50087ed0ee6 0xe2c4a080250cd2 0x2304078883901aa))) (q (q (w 0x27bc008892d006a 0x195c00580e901ea 0x17e201ac00d003e 0x148461986f70b6e) (w 0x80449181950a66 0x1e74030836f06ea 0xc4440c826b083e 0x2bfc01a86bb0c92)) (q (w 0x2b843e78031122e 0xe7c3be87790e36 0x20e40a682e901aa 0x195c496800b01e2) (w 0x7e008800d003e 0x7c0088bd90cb1 0x11fc00fc00b01f2 0x214c14482fe8063)))))) (q (q (q (q (q (w 0x12cc69f822d1176 0x3541cf89bd0f2a 0x3e43e1803711e6 0x3c4419865508b6) (w 0xc4488800d0016 0xd600f802f0022 0xc4431b8abb1029 0x244401a8b911262)) (q (w 0xe7c4de87950062 0x23cc41980370966 0x7c01786550f86 0x35407880f90022) (w 0x2e006845b0016 0x199c2658d1110a5 0x106c3418d310792 0x26f43ca84b3005e))) (q (q (w 0x10bc5a38a010fda 0xbc5fb800b01be 0x135c6558852801b 0x19ac55540118996) (w 0xd941c18a8b1a3a 0x36450589bd12b6 0x34c427787950f26 0x22ec13f8ba30fbe)) (q (w 0xe2c09e83df0836 0xba4494842f0016 0x11fc4888011094a 0x1ae400688331b6a) (w 0x11d4356400d805e 0x3414264884517fe 0x1f3c11784bf159e 0x112c5c087790202)))) (q (q (q (w 0x1a3c217802f0716 0x133426b84cb0d72 0x2d44401401189a6 0x21541af401f8d72) (w 0xc841a18bff0b6a 0xddc00880d9003e 0x135c26684d306e2 0x106c23681bb0996)) (q (w 0x1a3c217800b0af2 0x7a008c4a5001a 0x1dcc4ad89450996 0x3421780df168e) (w 0x2e8c3c840318016 0x20c201ac27f05d2 0x190435c8afb1b6a 0x2bec5808850806f))) (q (q (w 0xc45d182b70686 0x26244cc810d0f0e 0x256c50289450996 0x1df43b981010dc2) (w 0x37c2598b471702 0x190435c842f0016 0xd2018c011001a 0x213c417810d1b6a)) (q (w 0xd0c23f80518016 0xf8202ec6b9003e 0x26dc174803706ea 0x1e2455c800b0642) (w 0x132c4a2878112b2 0x34008803100ba 0x7146544037885e 0xba45d188110b26))))) (q (q (q (q (w 0x20bc0288db517ba 0xdc1ad826108fe 0x132c4a287890e36 0x1ae4217800b00ba) (w 0x360088031001a 0x22dc4178de70279 0xc4006847f0d72 0x1844a5400d8022)) (q (w 0x2e1c174881104c2 0x20bc48d8de710da 0xbc23f8911116e 0xb345f74011801a) (w 0x292a018c45b08da 0xc4498866909aa 0x1294006842f005e 0x1ddc46240318836))) (q (q (w 0x3401780311176 0x1ddc41e40318022 0x34018802f1066 0xfc08840118022) (w 0x256c4c084610d2e 0x205c20d83c70f26 0x4ec06c80e105f2 0x1294217866909aa)) (q (w 0x4a45ff80168063 0x15e426584d717de 0x2e4449d88c508da 0x10bc22d800b0062) (w 0x1294017800d0022 0x1394027884e802f 0x15e412281290996 0x1b04489802f1222)))) (q (q (q (w 0x1b0400b88b71236 0x2cfc008c00d0022 0x5e00684670016 0x27d461085790529) (w 0x28143f68a1f1262 0x5c54087731402 0xbc1c580110966 0x46006842f0016)) (q (w 0x2e040948b8d0bdd 0xddc5678d05006a 0x134c5f781bb06e2 0x11b42bc841b099a) (w 0x10bc22d800b0716 0x4400687771276 0x34fc4984017894a 0x44006802f002e))) (q (q (w 0x5c0068466802f 0x15242a38b2c801b 0x29dc68e87b90ff6 0xcb456e87810f0a) (w 0x9fc217872909ca 0x15e409440318726 0x244c0178911171a 0x2444018884f148e)) (q (w 0x2c008802f08fe 0xc60068669002e 0x15ec1c983d10489 0xbc1c589111226) (w 0x2e8c00682e9002e 0x11fc00580110062 0x4633481f6801b 0xa00bc4dd0a19)))))))) (q (q (q (q (q (q (q (w 0x1954006803188f2 0x340128030801b 0x1ddc001400d8caa 0x23bc32a865908f2) (w 0x202c01688b304b2 0x23f201bc00d08fa 0x11f440580371b6e 0x9441fd403f801a)) (q (w 0xa642c58c9f123a 0x190401f8035021a 0xbc005803711fa 0x202c35e84790006) (w 0xb445986550cb2 0xaa01bc47d001a 0xc32c8afb0c82 0x11fc477865508f2))) (q (q (w 0x11fc4778309001a 0x3432c84790006 0x1ddc3b5402b8caa 0x19643608a2711de) (w 0x347a01fc00d0caa 0x1c4439687b701aa 0xd0c00f84cb1a6e 0xd4080810d1096)) (q (w 0x2c5d1877711fa 0xac17481c50af6 0x3401688b30cb2 0x195401f84790006) (w 0x9f2001c00d04fa 0x624406401f801a 0x1d0c1fd88d304f2 0x23f46da820d1056)))) (q (q (q (w 0xba433d801f0eee 0x22cc01b85b901ba 0xc478800b005a 0x1dac00686550cb2) (w 0x3b4018401f801a 0xc478856f005e 0x1b0447786550cb2 0xdc006801f144e)) (q (w 0x3626a8a408007 0xa00fc4ad0d0d 0x83c174400388fa 0xb600d80c08057) (w 0xbe2bc858f1259 0xc6325811f12ed 0x1ef201ac61d1141 0x2aa4012403780d6))) (q (q (w 0x13e35d878e807f 0x6d2028c673092d 0xae4012405d8af6 0x1a62c282e480cf) (w 0x1402039c6490591 0xb7c0e540858c92 0x30616f816e815f 0x1a9a066c1990319)) (q (w 0x9d417440d186c6 0x3760d482e881af 0xba2071c26f05d1 0x166417440e984f2) (w 0x3c613882e881db 0xba2038c07105d1 0x1b4174406f80de 0x3d60e782e880db))))) (q (q (q (q (w 0xba207cc1d105d1 0x754174411183ae 0x48e0d582e8822f 0xba2094c1b105d1) (w 0x74c174413b8406 0x53610582e8827b 0x7820a7c21105d1 0x79c0f1416f83ce)) (q (w 0x6360f381b88307 0x159a0c9c1e70b45 0x12b417741a9822e 0x6b60de83b68357) (w 0xb4a0d4c6510351 0x3d45b241af822e 0x4ae095833b05a6 0x30dc3a886230109))) (q (q (w 0x2540bf40859a16 0x18413584708363 0x6244cf41b38b1a 0x188433280c8836b) (w 0x6040be860f0c3e 0x192c27e89fd156a 0x45c5d740c9823e 0xe94029874a836f)) (q (w 0x2e2029c1a91ba6 0x632021c0bd0086 0x15041f482330052 0x242423d82aa8053) (w 0x2e65ec86c10d76 0xb6419086271929 0x45c4e9810105a6 0x2f64c0895b0ca2)))) (q (q (q (w 0xea42b1825b1a9d 0x5320c6c1170a42 0x4b416940dd81ba 0x524149412d827a) (w 0x1fbc3ab8c048293 0x6a639686e1140a 0x486090813d186d 0x3b4290812915c9)) (q (w 0xedc125802a827b 0xb4c07a821e8057 0x6e646c81ed051e 0x50c0a282fb01f9) (w 0x3720a2c17d0302 0x120c07e80d700de 0x185431386290522 0x3760db8121022e))) (q (q (w 0x11820e5c6ed0e99 0xe020e7c46307e6 0x86c31186270806 0x6dc0908117042e) (w 0x37619e864901ba 0x14ea090c33d0259 0x4b631a85cb0246 0x1be00e806f01f9)) (q (w 0x2ce2008b170165 0x2b4a0dbc5d50721 0x103c2ba41d186de 0x75626883e683a7) (w 0x2ec03f8093001d 0x188401840438086 0x229a018cab50cca 0x295c09280fd00de)))))) (q (q (q (q (q (w 0xd0c06440938242 0x32606b83368177 0x26f44b286f50ee9 0x2640074121894a) (w 0x2d92007c6751526 0x75e1ad809981c6 0xcf408b8d4f01b9 0x1c3400086cc83bb)) (q (w 0x20045ed83fa8003 0x1aec32484f30686 0x254078825e83c3 0x3c62f280f906a2) (w 0x85c1a687b3141d 0x308c03b803483c7 0xd60f182d31396 0x1de0fa8873186d))) (q (q (w 0xff20f1c3971b1d 0x231c0f181d309a2 0x79e252838b1a62 0x7b62658d31185d) (w 0x2120c1c2550305 0x13f4042c125067a 0xcf4042803483eb 0xd609287510c46)) (q (w 0x47c0c0864b0061 0xd0c46b81808063 0x1340c14085823e 0x6044dd8ad1009b) (w 0x25c0454183823a 0x16e02d835e8117 0x11602580451641 0xcec6a780f51781)))) (q (q (q (w 0x25e1c686dc8097 0x16e1d8805b0769 0x7de2ed82650c0d 0x137419382831381) (w 0x31d4173894e83f7 0x1e4c4b28981166a 0x1a4a101c6690f2a 0x592036c07900da)) (q (w 0x1c03c830502a6 0x102c5dd400781f6 0xdbc0c786b081f7 0x9641e241538ba2) (w 0x3b4329818c840b 0x1c5c57086f6831b 0x83652088f88417 0x129c4cf420f88b6))) (q (q (w 0x84648b893f041e 0x1cf2109c317127d 0x1294106421b89ba 0x11dc48b821108b6) (w 0x2acc3cf420d8006 0x312108c27f0a0e 0x271c2a68cad072e 0x1f8c3f485d3140a)) (q (w 0x44496802f0c0a 0x8344a0818d16d2 0x13446a40119266 0x13633286dd0c52) (w 0x89c06887090349 0x10c413f82a302be 0x1bfc4de89810896 0x1e7c3ca87930dc2))))) (q (q (q (q (w 0x27fc288837706e2 0x792068c0df0836 0x3034590415f81da 0x47c5e0833f012a) (w 0x206442c807101d2 0x23040688189030a 0x20e44708933041a 0x216204ac525122e)) (q (w 0x12e15880470096 0x2474068c0e306b5 0x26c432582990a86 0x12c33d80951282) (w 0x15143a94095841e 0xedc031859f0dca 0xec02c81950346 0x229440c80e90546))) (q (q (w 0x1b8413f845b1982 0x2b644de87950efa 0x1de45708be70836 0x16ac06f820d19a6) (w 0x302a01dc92306ea 0x61428484cb0532 0x25043258bfd10b2 0x334c4de87950076)) (q (w 0x12c46080951246 0x20e4106820f01be 0x181a01dc9170836 0x164c2e981c5136a) (w 0x28040f180c48097 0x2b439a88a50ebe 0xb7c06f8787115e 0x256397850680c7)))) (q (q (q (w 0x24cc10680631259 0x70c3488a6680c7 0x133c19980c50f82 0x1cec3af87cb1402) (w 0x2b439a8507114a 0x164c20d8787115e 0x7da056c2df01be 0x18a062c9a11692)) (q (w 0x83422d80ad0a8a 0x149433d88e11266 0x2b618a8cb680c7 0x141a026c04d0301) (w 0x1340c6c4cb115a 0x353c0df80ad125a 0x11c09288590676 0x106c10680631182))) (q (q (w 0x49405640638b26 0x56416587dd125a 0x37c03189230336 0x18e48b820d041e) (w 0x1ffa0acc45b1481 0x11c16f80510996 0x21640c2815911f2 0xec031894117fa)) (q (w 0x245c20d8839041a 0xd6c008815e8077 0x1a3c02a86c31246 0x1b7c0ca814d076e) (w 0x3a403880df041a 0x24fc20d82631032 0x2bcc0a84011922e 0x5f42ab80c705ea))))))) (q (q (q (q (q (q (w 0x250432583430062 0x27408f84cb0022 0x34c41db814d1a7a 0x65403880e910b2) (w 0x1b7c40c81850f2a 0x37c131876f0242 0x106c106815911f2 0x245c01d893f1072)) (q (w 0x5e0c280168023 0x10cc3ee809700b5 0x229426584cf085a 0x37c6988b690616) (w 0x5c42c815911f2 0x1fa43f68a3b138a 0x106c499820d143e 0x164c48b893f1072))) (q (q (w 0x1f740f68034802f 0x48418581850f2a 0x11cc47c80df0ede 0x24fc00880171282) (w 0x245c41c841b0076 0x230410d88588023 0x4200bc125023e 0x11c42c401188ee)) (q (w 0xd618b80108063 0x2a6201dc4dd03b1 0xd436180518132 0x83401d885900ab) (w 0x25042e989170836 0x23e2031c011125a 0x23040ac812b0062 0x12a018c01100c6)))) (q (q (q (w 0x2062025c06104d6 0x132c0c0804b11ae 0x1f7406080950642 0x106c2bc820d1182) (w 0x250400b80110ba6 0x6fc0c6404b922e 0x12c19d82d3009a 0x5c20d8579041a)) (q (w 0x245c4a0892d0062 0x86c023820e802f 0x24b4018801710b2 0x29b200bc941122e) (w 0xc649980d5068e 0x164037862d0769 0xfac27d8031026e 0x23e43258011041a))) (q (q (w 0x28ec3ca89bd08e6 0x23c0db404b8f2e 0xd7a026c41b09b6 0xed405f839707b2) (w 0x4dc02c806f0dd2 0x259451d804d0062 0x1e543c98797137a 0x106c2bc893304ce)) (q (w 0x19fc19b8722809b 0x534560854b0246 0x30840df81c7044a 0x28143e787ed058a) (w 0x1dcc3bc8a011572 0x13440b580310efa 0x34c428881d30996 0x106c2bc893311c2))))) (q (q (q (q (w 0x3a410c892304fe 0x13440c8071026e 0x23426d81b680c7 0x12c4de8b0b0062) (w 0x4410687950f26 0x23e448b841b0af2 0x12e038813708e6 0x34c4288816d00c5)) (q (w 0x13440c80e90096 0x245c325841b041a 0x4404988c10426 0x532025c47311f2) (w 0x1ac41ac8b6504ae 0x20425a83370d56 0x1e540e88033079a 0x136094867b0c96))) (q (q (w 0x3a403c80b30299 0x4a402682671032 0x4c4099811908d2 0x23e410c89230096) (w 0x84c42c820d08e6 0x99a025c9170022 0x136030826b05b6 0x79a031c2130021)) (q (w 0x1cfc4de896515c2 0x14440b689b70e76 0x270203cc41b1a62 0x5c40b981d5036e) (w 0x2d44638c2100ba 0x8a43e789b70f16 0x1e6455c89bd12ca 0x1e43cf87950f26)))) (q (q (q (w 0xb7c13f81c50836 0x11cc47c804700c6 0x24b449988e1041a 0x4405d88590096) (w 0x5e00b892d122e 0x1b32025c07f0f7d 0x5a02ec1090206 0x154008401788ee)) (q (w 0x14fc09d856280ab 0x14c41b7852101da 0x4dc0e484471246 0x26f44c0803112ae) (w 0x1e4c2e885d9127e 0xcb401d8a730f2a 0x216426e80470a0e 0x5c327820d00aa))) (q (q (w 0x11cc47c80110836 0x15aa018c9171282 0x255c0df81c916c2 0x1e4c55c8981058a) (w 0xec28385d10f3e 0x230426e827f065a 0x47c092846b10b2 0x8344a080310202)) (q (w 0x245c20d80170c9e 0x34f2018c47311f2 0x49c0be806f02c2 0x15600884fd0686) (w 0x10b407683df1245 0xe8c327846f1452 0x3b42b340638222 0x132c40289230a42)))))) (q (q (q (q (q (w 0x193c1d1811100c6 0x87c11c853c80c7 0x1e607680f90276 0x158c03fc5e516c9) (w 0x248c076852100f2 0x99c3ca837903a2 0x1c421f81491032 0x18c536813700de)) (q (w 0x193c106805510b2 0x84c23988f9002e 0x15648b80110062 0x1484076807f1511) (w 0x8c4421836c80c7 0x248c2d583750b72 0x84c02a846b00c6 0x83423988f90062))) (q (q (w 0x34c2018c0170022 0x231c4e0405598ee 0x18e4de89651842 0x18c39d803d0db5) (w 0x116c02a84d9099e 0xb7c3348807018a 0x80c698405584fe 0x182c463843118b2)) (q (w 0x19a413f89bd12ca 0xe741b88c5880c7 0x1d7c3ca88a51a62 0x1c9c3ac836500c6) (w 0x15419286ed11b6 0x24fc334819d100e 0x9fc16f80c5006a 0x24cc470820d08b6)))) (q (q (q (w 0x164c20d80170a8a 0x59c4a0847311f2 0x23041898344806b 0x4448b8017006a) (w 0xc9c5f48416806b 0x4244c087cf0d32 0x25c410887930f32 0x137416f85d90a0e)) (q (w 0x2384023832d0076 0xd201dc41b1266 0x250401d8859023e 0x11cc47c8917041a) (w 0x24ac5a482bc806b 0x66421982fd06f6 0x9fc150844b090e 0x1cfc1bd8c428077))) (q (q (w 0xf601e80e101b2 0x10cc698837b05b5 0xa84225803b0332 0x26f44f68593007a) (w 0x2594610827f0452 0x154c5cf86068077 0x1c6438d8a970faa 0x157c37b403d84d6)) (q (w 0x164c20d875f0f96 0xec61081ca80ab 0x7040cb805512ca 0x9ac01e81ff0402) (w 0x21440c80a300c2 0x1f741e789230a42 0x6043f98d271182 0xd0c49f81f515ea))))) (q (q (q (q (w 0x47c5fe84fd0bd6 0x2384106845b02ce 0x245c00b864f1266 0x11cc47c80110b26) (w 0xee01880350d1e 0x16a01ec543002d 0x34c40e984cb18ca 0x1cfc3a08ae1138a)) (q (w 0x10c4219837b057a 0xa842258199085a 0x26f44f685930836 0x308413f82df0452) (w 0x2bc400a405592ca 0x27041dc805b04ca 0x271469881d309a2 0x1cfc3a0871715c2))) (q (q (w 0x299c00ac5930836 0x15407080d906f6 0x25941148c21118e 0x15616f827f137a) (w 0x1e5469884110a21 0xb7c13f841b0e76 0xdc026881880b7 0xa84219819506f6)) (q (w 0x164c49988e10896 0xde00982df04fe 0x3641bd80150585 0x40408c8013006e) (w 0x74402a8c21118e 0x27b44de89650452 0x24cc470820d00b6 0x245c00b864f0022)))) (q (q (q (w 0xc416f827f11f2 0x1ce40e94011927e 0x6644e0805d0cde 0x9fc22582a10862) (w 0x3fa00bc72105be 0x36434c837b002a 0x231c390801701c2 0x27b44de89650452)) (q (w 0x144200ac2df04fe 0x543ca8d3102da 0x83400883230652 0x106c018893311c2) (w 0xf449f88f9122e 0xd401d8859008e 0x46018847311f2 0x563cc85d10415))) (q (q (w 0x11dc00840179962 0x2f0419a80d08023 0xc0084031862a 0x85c2f380528023) (w 0x194408b83a90ac6 0xb5201ac52101da 0xd8201bc3951632 0x1f8c3f4895b0f56)) (q (w 0xf6074814e8077 0x21c2026c627013d 0xa7c14e84370696 0x25d423088c10bb6) (w 0x1b844ad80bd03f2 0x143c1ca879f0f26 0x1ddc26a892d160a 0x4448488e11282))))))))) (q (q (q (q (q (q (q (w 0x38c5e040538836 0x16e35a83fb00ab 0x1e8402ec5431259 0x14c031c05b10b2) (w 0x14e0088909127e 0x230403cc28113a5 0x284414e8437027e 0x256c4c0897508c2)) (q (w 0x1e7c3c98ab90dc2 0x24b4582850f072a 0x23844a0877709aa 0x44484893f1266) (w 0x1924496407f8836 0xd0c13f8c0b0f22 0x135c02088591182 0x10600889090996))) (q (q (w 0x1fc02085cd00b9 0x44484893f00a6 0x3e4183821e8083 0x3b4290842b13c6) (w 0x248c0d1836080a7 0x2424499819500a6 0x4ec09b405d8022 0x4f4029842b157a)) (q (w 0x16ac1ea405381da 0xa8c06a80531246 0xc94104885900ba 0x17442ed88c10c0a) (w 0x25d421a84611422 0x256c4c081f9017a 0x1e543c986e112b2 0x2c14287838d0f3e)))) (q (q (q (w 0x25043bb84d5125a 0x1e9420d855b11c2 0x24fc03180111212 0xe6a031c0111212) (w 0x2502006c4cb001a 0x1e4c2a1893f00f2 0x342e6850f125a 0x156c02080630fba)) (q (w 0x106c0088909127e 0x250402d8858801b 0x33f2020c4d509ae 0x18e13f80ed0456) (w 0x176c302805d07a9 0x10d42308cc70ba2 0x256c4c081f90f5a 0x16ac14f872d0e66))) (q (q (w 0x24b447080631246 0xe3413f89410eee 0x1760088909071e 0x4dc03881b51031) (w 0x24fc2ad813d157a 0x444848777125a 0x33ec4d2406381aa 0x2d0463081a30342)) (q (w 0x331c2ed85a70c0a 0x21c421a84610de2 0x1e64ad898103f2 0xcac1928c610321) (w 0xd843128973086e 0x16bc00d819f02b6 0x1cb43c987a7053a 0x18c49185ab00f2))))) (q (q (q (q (w 0x23841c7839500ba 0x24fc02080251266 0x4448489410eee 0xe40e6401b84fe) (w 0x248c2d583b5053a 0xc94160829f00c6 0x2ae43708ae10656 0x11943c4878512e6)) (q (w 0x106c499827f0036 0x25043bb893f0082 0x1dfa00dc0111212 0x6c01cc8c1022e) (w 0x24244a08777125a 0x6144cf401b8022 0x24fc00d805d90b2 0x16c6f988388037))) (q (q (w 0x44407e4063862e 0x3b4029842b01d6 0x1a2c57b4053827a 0x174414b872d0062) (w 0x156c076852100a6 0x24b449f802513b6 0xc600889090eee 0x15e0cf81a300ad)) (q (w 0x15c1518cfb07a9 0x118466385db0c0a 0x256c4c081f9086a 0x12140a0405784fe) (w 0x1b4421b86cf02ae 0x1e610a88db0df2 0x176c1958c270da9 0x29dc3fd8cc700f2)))) (q (q (q (w 0x67c0d183610f02 0x1e4c3d382a30b5e 0x248c2d580570e5a 0x106c49988e10062) (w 0x24fc03189410082 0xe3c1c6827f02ce 0x15e0088909072a 0x5e40c481431071)) (q (w 0x7403887071032 0x4b409b833500de 0x4f42908053157a 0x1e6008855b01da) (w 0x16bc03fc15b133d 0xf543d789c50103 0x118466385db0c0a 0x256c4c081f9086a))) (q (q (w 0x1e4c040408591c2 0x248c2d580850103 0x15c06a829b00f2 0x6c020838d071e) (w 0x18c4a08777125a 0x6e0088909127e 0x15e51884071319 0x15c01880d500f1)) (q (w 0x148455e812d066a 0x24b428280ed027a 0x156c03189410eee 0xc60088909127e) (w 0x17f42ed80a90945 0x1e60cf852b0bea 0x2b1403c807f0545 0xc449185ab076a)))))) (q (q (q (q (q (w 0x1e4c3fd85af198e 0x29dc3708ae10f9e 0x11943c4878512b6 0x106c499827f0036) (w 0x18c4a089090082 0xe449f8011001a 0x18c4a08777125a 0x44484893f001a)) (q (w 0x6e006893f00ba 0x21c43788cc706f5 0x66467e895b1302 0xc626a827f032e) (w 0x2f9c13483d313c1 0x105c473805f0402 0xafc21a8cc70b5e 0x1c5c57087cf138a))) (q (q (w 0x1cd44b0895b1302 0xc4152872d0e66 0x135413f8593071e 0x1b8401882a48073) (w 0x135401c84650f12 0x239c02f8dec8063 0x1ccc57087cf082e 0x1bc4663813f134a)) (q (w 0x256c4c082bf086a 0xe3c1ca808112c2 0xc426a827f0b26 0x44484893f05be) (w 0x20201cc8e11266 0x135401c846512b6 0x242449f82df0062 0x16b447089330022)))) (q (q (q (w 0x9fc16f8791125a 0x340088909127e 0x2b4496401b8036 0x474018c9410eee) (w 0x242400d88c1190a 0x3402e8011127e 0x7142a8400d927e 0x307200dc27f05be)) (q (w 0x4c09e89230076 0x259c51240399266 0xf201dc4ad143e 0x248c40c81bf01da) (w 0x2ae42dc8a75058a 0x12a43fe82cf0406 0x21645398951065a 0x24cc4708137157a))) (q (q (w 0x1ddc4968039070e 0x23e401d883901e6 0x135420d86691496 0xf6008890904fe) (w 0x20644a889a719d5 0x242426a803d00e2 0x20a4089403d8022 0x14442c803d1182)) (q (w 0x23e401c803b1072 0x1ddc3618a4b125a 0x19ec34784d50cd2 0x106c28280111212) (w 0x35c0d3831e8073 0x1ab41fd805119ca 0x12340bf403d8686 0x131c1f28ce50fe6))))) (q (q (q (q (w 0xf3429c842503e6 0x17609483850066 0x14740158169003d 0x174491859f0b72) (w 0x19ec282800501ee 0x1641c802f125a 0x20640c4815d1981 0x3ac09c80fd0122)) (q (w 0x4dc0be818101aa 0x20e42568005157a 0x14e40b18424800b 0x4a41c28033079a) (w 0x1c7421b80e480bb 0xf6c68b87810de6 0x16cc0ca83730516 0x167c2dc851d0056))) (q (q (w 0x46c009805d1246 0x5540798137157a 0x19ec49988e1000a 0x135c42c84cb0836) (w 0x24b41c9802f0886 0x20e2015c0111212 0x1e640a185d7051a 0x2b840be89651672)) (q (w 0xed408a875f0eba 0x106c470805900de 0x17600889090726 0x248c2e885b9077d) (w 0x1834307863b0d62 0xbc1c9805d0056 0x2164265841b125a 0xae008890909ae)))) (q (q (q (w 0x87c3e3822104d9 0x174412184e90bc2 0x3c43e785f518ba 0x6ac00f88190fd6) (w 0x106c49185ab0b72 0x135c42c84d30996 0x19242a280111212 0x48c10f401f9282)) (q (w 0x1154180809f0a7e 0x4dc0be818108a6 0x3b409e8521157a 0x38c07c844880bb) (w 0x18e1a1817516ca 0x1924103861f013d 0x18c0bf807996ca 0x7c41c80f3026e))) (q (q (w 0x21641a184cb00ba 0x1924008890909ae 0x199c52c405d9282 0x20e435884ad0312) (w 0x5f40c081430e0e 0x7403881151032 0x2d9441c407f80de 0x18ec103801f0103)) (q (w 0x192403f805d0c1e 0xd0c265841b0056 0x4448484d710b2 0x7e00680391282) (w 0x26ea015c0111bb1 0x37408e82d70c46 0xd0c015801f0c9a 0x242426584d710b2))))))) (q (q (q (q (q (q (w 0x3401c89410022 0xfe42ea80aa803f 0x2af2015c5fd0bf6 0x17a4022406d80da) (w 0x186c21d836b0d62 0x1c8c5cd8922808b 0x11422c860d0c76 0xffc0214085831e)) (q (w 0x10e421d836b0012 0x18ec2cf81ac8087 0x214633804308b2 0xe4c0178b650626) (w 0x1b40088909125a 0x4ba042c0f3026e 0x1b41aa8085014a 0x9840548da91032))) (q (q (w 0x20e407981370056 0x16424a84a9095a 0x20dc1da850706de 0x2b843dc87cf0f26) (w 0x1e043c2895b12ca 0xbc2e68393077a 0x250449988e1125a 0x106c28283870072)) (q (w 0xae22180111212 0x25944ad8c910d05 0x1b651287950f26 0x2d94041881f0fe5) (w 0x18e0318abd02ca 0x2d944d1804d01a5 0x4dc037843b0286 0x19240088a6100c6)))) (q (q (q (w 0x32c07e404d81e6 0x14842b38a890222 0x2e6c491863b01da 0xe342308601085a) (w 0x1e4c582896512b6 0x106c67581870f2a 0x3b40de40638c92 0xc4c07c814d029e)) (q (w 0x75a042c0e916ca 0x4dc042881900c6 0x1b4256883901e6 0x4bc6d380111212) (w 0x12b441c80f3026e 0x4448481dd00da 0x4ec29d406390b2 0x18ec076852100e6))) (q (q (w 0x18045cd89551246 0x1e4c4b2895b08c2 0x1c440c8ceb0f2a 0x13442c8063003a) (w 0x1b424a84ad1072 0x250400889090056 0x1a8447c401d8072 0x2424006801f003a)) (q (w 0xc4c043401d8022 0x50c21d845902ca 0x2cd44c785c4803f 0x26740f885608057) (w 0x27842ec838f1042 0x1b41c384a90056 0x106c26a86690fa6 0x5c66040398b26))))) (q (q (q (q (w 0x106c030826b0312 0x7ac10540178b26 0x1b8416089a503d2 0x1a0c3f787eb1572) (w 0x192413f86b10cce 0x33ac00a8ad4809b 0x106c030826b030e 0xbcc1c040158b26)) (q (w 0x2c5c4c686890626 0x3ec2818b210cea 0x319c32485210086 0x1f7401c4043800e) (w 0x250449988e11182 0x7ea01cc0111212 0x29d42ed87931302 0x216413088191336))) (q (q (w 0xe41668b8710da 0xe1c01588390952 0x1354334803b00da 0x24cc47089410d86) (w 0x141400889090cf6 0x230201cc5930836 0x24b40c183930036 0x18e2c980111212)) (q (w 0x3ac07b813117f5 0xafc11f833080e7 0x6543a2873b0f96 0x1ec38f80330e9e) (w 0x1a72019c27f079e 0xbac019800905e6 0xe1409a8b430702 0x17c455e816f074a)))) (q (q (q (w 0x178c40c8073026e 0x18ec02680170bca 0x10f443289230a42 0x2384158827f05be) (w 0x164c20d867b1266 0x134c26681670d1e 0xd0c26580630c92 0x7401c80111212)) (q (w 0xce0068839095a 0x188c03984130141 0x1d4409b81810902 0x192401988c1023a) (w 0x441a184cb00c6 0x3400e80390a0a 0x33c34e83fa8067 0x6040be843b0162))) (q (q (w 0x1940358abd13de 0x18ec02680171032 0x10f443289230a42 0x19ec158827f05be) (w 0x19241a185930836 0x1162039c839095a 0x18a42408993091a 0x5f401180270c2a)) (q (w 0x47441280fd0ea2 0xcc03988c114ae 0xe41a184cb00c6 0x742828011001a) (w 0x63c1038b648047 0x12e42f1804c8067 0x2af41c28033092a 0x14842c980f3026e)))))) (q (q (q (q (q (w 0x18c16f88651246 0xe420d84810686 0x1202019c5050022 0x230408e813701e6) (w 0xce28280110066 0xd0c09980790301 0x18c0118033009b 0xe41a180110996)) (q (w 0x2af2011c00d003a 0x4dc46e81770106 0x18a019c0390066 0xe41a18011009a) (w 0xe4c58983bc80c7 0x1242fa40739212 0x704123860b0f9e 0x11840c887810f0a))) (q (q (w 0x18ec1bf8459085a 0xb7c43289230a3e 0x4448488e104fe 0x47413d40498f8a) (w 0x1cc49680491182 0x76c38f806311ba 0x20e4079803300b2 0x12a425284ad11f2)) (q (w 0x8c1c3806d092a 0x44484893311c2 0xe434785930836 0x20a2011c00d003a) (w 0x6c40c88c1014a 0x14142e68393030e 0x4448484d70b26 0x1b343888c3c8037)))) (q (q (q (w 0xc8c05f887117a6 0x97c4e080fd037e 0x2d94007823d0742 0x2fc41b78313006e) (w 0x199c33b818f0056 0xfac2f18acf0d62 0x164c49988e10776 0x12a424a841b070e)) (q (w 0x20e425288f901e6 0xac4097806d095a 0x248c29080151032 0x216432484d710ca) (w 0x3e008890905be 0x19d424980cf0c55 0x112019c7f30012 0x2d9422c818f04e6))) (q (q (w 0x4bc007803306fe 0x5440c863b0562 0x192443289230a42 0x4dc00d892d0072) (w 0x20e425288f901e6 0x135c0368495095a 0x242428282df10b2 0x12b441c8da70022)) (q (w 0x4448484d700da 0x2b52007c03910b2 0x9ac0c38a3d02a6 0x20a4052881900c2) (w 0x106c00788c1067a 0x6c49686490b26 0x129447c80f3026e 0x1b424a84ad1072))))) (q (q (q (q (w 0x44484850509ae 0x10a007c03910b2 0x148400a88190f1a 0x135c16f88651246) (w 0x44324890910b2 0x31741be40338a0a 0x1e6456787cf0eaa 0x61c67581db147a)) (q (w 0x1c40c806104d6 0xcc46088290026 0x4dc00d892d001e 0xe42c9893311c2) (w 0x12a424a841b070e 0x20e425288f901e6 0x216426b806d095a 0x219a003c0111212))) (q (q (w 0x2f9c36687670332 0x10ec22c836f006e 0x19403580fd017e 0x148431d80151032) (w 0x238416f88651246 0x4448484d70b26 0x4cc65b400f80b2 0x192400788c10626)) (q (w 0x76c0398acf125a 0x20e4079800700b2 0x12a425284ad11f2 0x135c1c3806d092a) (w 0x164c01c802310b2 0x3449988e10836 0x1e0088909003a 0x43446083150371)))) (q (q (q (w 0x24fc080805b10b2 0x3e02a835a801b 0x6040bc848f0635 0x2f04345825d0bce) (w 0x15c029800f0a42 0x1484076812d066a 0x331c45f400f8ab6 0x844c089a50002)) (q (w 0x1e543c98ab90dc2 0x63bb8a9d0f3e 0x14b200ac071145d 0x17fc2d38b57075a) (w 0x1a5c5f48cc708be 0x26041fb8a3b12ae 0xad44ac802112b6 0x43ca87930f2e))) (q (q (w 0x8f400a8819153a 0x40449988e11782 0x250449f80410a0a 0x43c083841b001a) (w 0x44484810d10b2 0x17f42de88da8003 0x843e785db0da2 0xbac3ca879915aa)) (w 0x206410f8a9d0312 0x98407480e301ae 0x5620d893311c2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,22655394189002247421777579769911692358063923372055),(1,249),(2,1563331049605573221454692698335716525835788970859099332648),(3,1116958684795543574),(4,117112150016204),(5,52),(6,77078171144005500155527191),(7,345768926657649756066301573015163213119528),(8,14429388853),(10,22655249167462448117699345983286097025333758935046),(11,4990044759104348660916830031028241),(12,812186592599971418776158175302),(15,604181237950373512817998454928),(16,15385039450175134900229),(18,8322211925),(20,40546241087151246336802813209815195689),(21,563017028999684137),(22,3099219652964123844614),(23,16644882537),(24,628950013665473106707227615319),(26,9371986446866818981928),(29,572025878663118877),(30,633902378433310096478609776680),(31,549486988999696413),(32,76473708216171143212228648),(35,9150125539248090554399),(37,936861432972189832),(38,77077544396111439392383113),(39,140202833338525),(40,140748159950888),(46,2765624558593690973783569416490779169561944104),(51,4685896383670572982327),(52,229256563826773),(55,9799016488),(56,9731907624),(58,15099961385),(59,9408979014755259179158),(62,74959784096699728287170576),(63,2843682613798904057285008294744499897892470824),(64,136351119769628),(68,16979255381),(69,8302030216108658794639),(78,8264934065977940910215),(81,113260906021007),(86,139103724560534),(87,37782843027611083434532905),(91,1873556825593995332),(92,1157548813655130270),(97,10404368998033204142103),(98,4685909874126207967273),(100,140200551784488),(102,51509734987502575441508606129801043986),(103,100067571884085),(115,999920074226901139),(118,128108608659496),(122,100617059360808),(126,9798992004),(136,127004801294376),(137,140749770563734),(148,125905155432488),(162,67102393526066486445260932),(163,557121078272726585324201902213),(166,792724804889280552),(201,136355080093737),(212,765084727047614655724807184425),(215,1040435979809374248),(216,8191210148874180313233),(217,454893802491289617),(221,3800443658184346435652),(231,1540278906820091926),(235,140750240325672),(238,140203236188200),(240,140203236532383),(247,126035128817723472588546068),(249,1148548762098712766),(257,7160005064641861142331840312918071),(258,139104865755256),(261,578520902354251256326222122600198475948040),(265,136349978951800),(270,93393356740225405496360968),(282,4649875535349972517949877382022667729516273670),(288,63477289743554283426720013296689405960),(290,69825901346903),(292,76775940094476393236381816),(294,1564849),(322,1878070867561734170),(323,6287809439160762819127105703559172),(345,140204712779959),(349,4259845248345752555751187806153792649815056392),(358,140749770580125),(361,104465886920854),(376,519972560299795228375286837202176205438980),(396,9408726791184349970564),(397,71335183677961896652873934),(407,229256563753043),(410,12819202207),(412,391859900583944221),(420,9445881505701604614294),(430,4612140928724499865629),(431,32039855016569794759639046),(436,37782141979262745380798493),(437,116008275722372),(451,563003286044237904),(460,8052958443916356020440079561826310),(473,9150292208173934755960),(475,1044931881580167208),(476,15053020595190753755202),(483,12987079838376689066064),(491,34714098371530974360876913147404788462411283841030),(507,227057674674255),(509,140754602557599),(521,77078245480468785201930390),(529,9408771827179013193873),(532,15034097808),(542,623996741022769880327166271538),(566,3800466180031243804754),(584,9150242665829321703544),(605,117108525678728),(609,1873567272162541630),(629,572025878931554366),(630,9150598493085333971064),(645,1945623764675502100),(681,1477234008789426193),(685,1139547059529613432),(725,136354743648361),(740,5192928284428571879603474630172792),(828,1117009815576559736),(834,314474552895314694600280088624),(845,12819095709),(866,1769950938648330244),(873,1842008532686258180),(876,15385147558008480768020),(880,3547445),(888,1540282755446136851),(891,3657725147760045242221036917539496693059624968),(893,3350811),(907,3481897),(909,3547433),(911,14942340130748496445506),(930,15385147558008480768036),(936,140200014921878),(938,3252549),(955,69825901371479),(968,31133049840777345768955926),(989,25692699185069677875634181),(1007,26297162094878091974615047),(1017,1117012568181407864),(1040,572014333119815688),(1042,104465886683271),(1074,563005482517045289),(1124,14130485214428430483478),(1133,1819512527466643500),(1134,9408956492908697215096),(1189,4685936913315822444552),(1191,1720444885033271358),(1193,1540282755446382614),(1197,3383639),(1198,8301958157414907936913),(1202,3416445),(1214,1531274456680013844),(1216,3383679),(1219,995412629462950021),(1221,12617964806318856790047),(1225,981885336094474395),(1230,572014333119815728),(1233,1148505326489878670),(1234,1387139475247112228),(1236,38387453493361538668937248),(1240,141295700902008),(1245,9408965503957450809503),(1246,3416405),(1248,262470492037476332793191841836),(1251,3449173),(1263,136354542321748),(1264,2576128490155799620174094440783916),(1280,3514709),(1298,193520556818524),(1302,77078097897519443577815218),(1309,3449161),(1311,31435650392705809076453384),(1321,631423777459952417382086205590),(1323,17114259603),(1334,1116979029250982008),(1358,1585320401456832529),(1359,1531279404817883218),(1372,3547447),(1374,1116980128896811128),(1376,37782953658532082238308398),(1383,14610298737421724516418),(1394,8560320698775009263749),(1399,999899734335545494),(1458,1425565),(1471,1031444175731146949),(1472,3800443658184345960468),(1473,14093884498192089145375),(1490,4685936913318104317974),(1502,4686035992510107721748),(1506,9150233644883486449693),(1516,121),(1528,1116994974048518160),(1550,208915733127269),(1563,140200014823574),(1627,127005875339414),(1635,1720444882952609847),(1638,9445881505702812721327),(1650,16040902799),(1652,1540278906819895303),(1666,14647106643980540108804),(1675,119687567288493311217205314),(1679,1387139475247112212),(1716,9076843046387410583591),(1717,123314344715807602564980802),(1732,11363446580124294914068),(1748,140754602557597),(1775,2535563671855448907461402336337926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1c404e8679026d 0x26042ed82f08037 0x1e543c989a90042 0x6c40c8a9d0312) (w 0x419083350442 0x24cc4708839002a 0x41c20d80410ab6 0x3c2d58923021e)) (q (w 0x1ddc496810d10b2 0x24fc484800d1282 0xc5c00885050202 0x2b44604001927e) (w 0x4043bb892d0002 0x24240068941127e 0x20e2000c0070022 0x1b0c26a803b00a2))) (q (q (w 0x242433d85051282 0xd7c0dd400d8022 0x1c45e28a3e801f 0x115c002401580b2) (w 0x3c47c8015026e 0x106c4998839095a 0xe4c017800d0686 0x134c26684cb125a)) (q (w 0x12ea002c0111212 0x50c240800f80de 0xd0c265817d000a 0x162828011001a) (w 0x141c236832f0f29 0x185400f40158836 0x1c421d814301a6 0x20e4079813700de)))) (q (q (q (w 0x125425284ad11f2 0x24b400280148037 0x1600889090036 0x4dc240845700b9) (w 0x1c08084cb00fe 0x19241a1868f0836 0x14140088001001a 0x13e40a5817c803b)) (q (w 0x23e4009831b01fa 0x159c1cc8d050222 0xe3c29080ed159e 0x104c22f8923071a) (w 0x18042db85b90b7e 0x256c34186870cce 0x1e543c989bd12ca 0x192400e83870a0e))) (q (q (w 0x106c0068343000a 0x400d893311c2 0x43c08382b10202 0x160088909000e) (w 0x19343a884cb14a5 0x44484800d002a 0xcec0d7892d0036 0x1c08080051182)) (q (w 0x295c00740058002 0x1ddc25689411072 0x360088909002a 0x250419084eb1245) (w 0x24b40ee81af006a 0x11c47c8011001a 0x216426b810d1182 0x444848001000a))))) (q (q (q (q (w 0xdaa000c0070202 0xd22002c06500d6 0x3635a83150b92 0x253c06182850fe9) (w 0xee44f089c10df6 0x16fc342400f821a 0x1841358821001e 0x106c26a83870b26)) (q (w 0x1b1402f88208037 0x62c2548701001e 0x41c086850f078e 0x13542c9841b021e) (w 0x25942548682801f 0x6c00787950406 0x31401d83870056 0x3e20d84d50cd2))) (q (q (w 0xf5c0e0866d0199 0x1b844b281ff0402 0x1d9c3af8ab90e36 0x9fc269845d0aa6) (w 0x1842c9810f020e 0x52c5bf401b84d6 0x654572853f01fa 0x33940d481f3134a)) (q (w 0x18ec2c9892d0326 0x117a00ec8651246 0x18042df86d31ad6 0x1a0c34380db003f) (w 0x1e4c4b281ef12b6 0xe1c2568a250f2a 0x1c5c15d40218836 0xa9439687331302)))) (q (q (q (w 0x341402f819901b6 0xb7c255849b159e 0x7c44d2402389aa 0xfdc410899d0e5a) (w 0x3622017c2df0b26 0x66406d8269043a 0x19c468288db00be 0xbc0118acf0e3e)) (q (w 0x84c41c84ab0936 0x2424003893311c2 0x31416f80110b26 0x3344d240238002) (w 0x2ae43708981198e 0x8c512879f0f26 0xb7c49984d5018a 0x242400381070002))) (q (q (w 0x6cc5f840238022 0x341fd8923060e 0x216401189411362 0x1c0808909021a) (w 0x4449f855b0002 0x440188908801b 0x32dc03b40238202 0x230401183150566)) (q (w 0x1c080893f001a 0x7f40168d1e801b 0xed43b3871b0dc2 0x43c16f8393038a) (w 0x28ec2f286f68047 0x1f543e68b650e36 0x9ac01485b70bfa 0x10ec00288190852)))))) (q (q (q (q (q (w 0x13446e837f08b2 0x8c49686490a42 0x18ec079813700b2 0x129425688f91072) (w 0x106c2828101092a 0x248c08688590b26 0x4448482df10ca 0x244211801c800b)) (q (w 0x6c0be81811032 0x24b41c980150996 0xb7c080893311c2 0x44484810d10b2) (w 0x6643a2875e8037 0x345c3aa8d050032 0x1fca00cc45d05be 0x641e78009145a))) (q (q (w 0x20640be8423019e 0x238401080170996 0x164c20d81011266 0x216408781070562) (w 0x192431d8443021a 0xb7c43289230a42 0x1d12004c0111212 0x28943ca86d9005a)) (q (w 0x3cc09b804d0996 0x110c00d80091072 0xd0c08782df0202 0x44484810d10b2) (w 0x3c4a08481000a 0x4003893311c2 0x3400889090a0a 0xec08988388003)))) (q (q (q (w 0x14144a086c309aa 0x1633d80111212 0x116441280270631 0x23e441c80f3026e) (w 0xcf424a84a5095a 0x263a886290c2a 0x24b44dd84cb0029 0x122c4c38992801f)) (q (w 0x28c22c89a30302 0x3dc09b806b004e 0x104c00781df01fa 0xcf43268c3714ae) (w 0x1d4431486150c46 0x4c00f400f8012 0x256c07e86830d0e 0x1e543c981df12ca))) (q (q (w 0xe1c00a8a25125a 0x238426b81050216 0x1202009c41b1266 0x240098859001e) (w 0x23040028a57186e 0x44484800d0002 0x600381010a0a 0xb12002c3350289)) (q (w 0xca407685211ad2 0x7fc0e080cc800f 0x164c030826b0402 0xcb416f88c88013) (w 0x3613f810d1706 0x245a007c06b0921 0x56000801388f6 0x37c0088bbd1211))))) (q (q (q (q (w 0x448b8205127e 0x784279803c802f 0x192400340198d76 0x73c1c6892d1582) (w 0x1fb4343898b1702 0x1dcc5008ab912b6 0x142c491866b0cda 0x23841ae803f12fa)) (q (w 0x12cc06f842f04fe 0x4448488c1021a 0x5c4a0801910b2 0x24fc41c801511f2) (w 0x1e0008917040a 0x2d9200bc69b0301 0x29b409880170136 0x6fc5d2892c802f))) (q (q (w 0xd641db814d01da 0x4dc0808abd0252 0x377c54f4017802e 0x1e044e38ce9089a) (w 0x307403480b70fd2 0x248c2d583750b72 0x2424217893311c2 0x1bc00b401b8022)) (q (w 0x242428a851701ce 0x13c4a080510022 0x230400d8001122e 0x242400988f9085e) (w 0x24fc02789410022 0x1c0008917040a 0x36a406481d6802f 0x4c00b82490172)))) (q (q (q (w 0x448b8011000e 0x44ef8916800f 0x19a401f80808027 0x64169894101ea) (w 0x11c42c833b023a 0x1c1588001122e 0x242400980250112 0x8d426140078022)) (q (w 0x107c410802b13c2 0x10bc334859300c2 0x19c24e8245015e 0x5c0258818802f) (w 0x132c2768513079e 0x3442c893311c2 0x10bc3ef8205127e 0x245c03a88c104fe))) (q (q (w 0x1c00889090002 0x1fd41208286802f 0x252c11a873b0ebe 0x184135841f1042) (w 0x1f7c05786690b26 0x6613f842f0f76 0x17ec00486910de1 0x1c4c3c087cb064a)) (q (w 0xac11a80190e76 0x19a4135841f1296 0x9fc21787df015e 0x39a004c5931042) (w 0x2574276817b0116 0x2440c800f0286 0x245c03a893300b2 0x1c00688590002))))))) (q (q (q (q (w 0x3e00889091182 0x1f2004c0610011 0x5c07780050122 0x9fc21e81370766) (w 0x5447c80091032 0x81449f800d10b2 0x448b80751182 0x24cc0088909000e)) (q (w 0x194536800e800b 0x10f40048819000a 0x81449f801511f2 0x1c03a89091266) (w 0x9fc0088001122e 0x2d92002c9411182 0x3e12686bb199a 0x1e145b282510415))) (q (q (w 0x107c00784cb12a6 0x9842c9807500c2 0x2fc2007c649021a 0x14840078017860a) (w 0x21640868791125a 0x1435d804f1b52 0x20e449980af1246 0x9fc003807506d2)) (q (w 0x5447c80251182 0x448b80111212 0x1a6c0d88b64800b 0x1ac0a3895d09da) (w 0x2421e881901de 0x216455e801511f2 0x1d44848933001a 0x230413f8011000e)))) (q (q (q (w 0x448b8205127e 0x20640078da88013 0x1e4449685210d76 0x216449980af1246) (w 0x1d41b48839009e 0x44484827f000e 0x2304080801511f2 0x244a08205127e)) (q (w 0x360008917000a 0x3405380171b51 0x5447c83691072 0x24fc00489410d76) (w 0x1d40088909040a 0x9fc0008917000e 0x2d92002c0051182 0x474166851515de))) (q (w 0x1d419c8839000a 0x444848013000e 0x11a000c001122e 0x2162002c0050562) (w 0xc00980050002 0xb17b2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h44 h56 h58 h59 h64 h76 h80 h81 h92 h94 h96 h108 h120 h188
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3897,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1015,(R u101 Z1988 101),(R u57 Z2924 57)⟩,⟨⟨Z290,Z4023,Z290,Z290⟩,(R u57 Z1242 57),(R u108 (R Z2270 u100 100) 108),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z512,Z4125,Z512,Z512⟩,(R u85 Z1493 85),Z2429,Z3470⟩,⟨(R Z775 u80 80),Z1756,(R u36 Z2657 36),Z3718⟩⟩,⟨⟨⟨Z61,Z3941,Z61,Z61⟩,Z1076,(R u56 Z2031 56),(R u121 Z2940 121)⟩,⟨⟨(R Z348 u69 69),Z4042,(R Z348 u69 69),(R Z348 u69 69)⟩,(R Z1312 u58 58),Z2339,Z3242⟩,⟨⟨(R u76 Z546 76),Z4143,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1553,(R u121 Z2516 121),Z3521⟩,⟨Z902,Z1810,(R (R Z2696 u100 100) u120 120),Z3769⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3963,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1131 21),Z2112,(R u121 Z3026 121)⟩,⟨⟨(R u1 Z408 1),Z4062,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1365 u59 59),Z2373,(R u96 Z3309 96)⟩,⟨⟨(R Z642 u5 5),Z4166,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u96 Z1588 96),Z2592,Z3578⟩,⟨Z941,(R u101 Z1892 101),(R u56 Z2768 56),Z3816⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3983,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1182,(R (R Z2193 u44 44) u59 59),(R u108 Z3090 108)⟩,⟨⟨Z479,Z4097,Z479,Z479⟩,Z1398,Z2395,Z3339⟩,⟨(R u94 Z703 94),(R u37 (R u1 Z1672 1) 37),Z2641,Z3654⟩,⟨(R Z983 u81 81),(R u101 Z1938 101),Z2832,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3902,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1031,(R u101 Z1998 101),(R u57 Z2928 57)⟩,⟨⟨(R Z297 u69 69),Z4027,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u121 Z1265 121),Z2299,(R u94 Z3193 94)⟩,⟨⟨Z529,Z4130,Z529,Z529⟩,(R u94 Z1532 94),(R Z2457 u44 44),Z3491⟩,⟨Z792,(R Z1761 u100 100),(R u36 Z2661 36),Z3724⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3948,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1083 21),(R (R Z2062 u100 100) u120 120),(R u121 Z2944 121)⟩,⟨⟨Z370,Z4047,Z370,Z370⟩,(R u94 Z1320 94),Z2343,Z3259⟩,⟨⟨Z555,Z4148,Z555,Z555⟩,Z1570,Z2553,Z3545⟩,⟨Z921,(R u36 Z1819 36),(R u37 (R u21 Z2716 21) 37),Z3776⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3968,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1144 21),(R Z2139 u44 44),(R u121 Z3036 121)⟩,⟨⟨(R u65 Z443 65),Z4082,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1379,Z2381,Z3319⟩,⟨Z650,Z1595,Z2607,Z3589⟩,⟨Z956,(R u101 Z1898 101),Z2796,Z3826⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3997,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u56 Z1195 56),(R u108 Z2203 108),(R u57 Z3106 57)⟩,⟨⟨(R u76 Z488 76),Z4101,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R Z1419 u12 12) u32 32),Z2408,Z3393⟩,⟨Z730,(R u101 (R u65 Z1698 65) 101),Z2645,Z3663⟩,⟨Z990,Z1957,Z2852,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3909,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1040 u92 92),(R u56 (R u36 Z2017 36) 56),(R u121 Z2932 121)⟩,⟨⟨Z331,Z4032,Z331,Z331⟩,(R u121 Z1277 121),(R u101 Z2320 101),Z3231⟩,⟨⟨(R Z533 u12 12),Z4134,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u96 (R u94 Z1539 94) 96),(R (R Z2461 u44 44) u64 64),Z3508⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1771 36),(R u56 Z2665 56),Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3953,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u94 (R u85 Z1107 85) 94),(R u57 Z2070 57),(R u121 Z2975 121)⟩,⟨⟨Z385,Z4052,Z385,Z385⟩,Z1341,Z2347,Z3263⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4153,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,(R Z1577 u32 32),(R Z2565 u58 58),Z3566⟩,⟨Z925,(R (R u36 Z1839 36) u44 44),(R u101 (R u85 Z2742 85) 101),Z3783⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3973,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1159 85),(R (R Z2143 u44 44) u58 58),(R u121 Z3040 121)⟩,⟨⟨(R u65 Z450 65),Z4086,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1387,Z2386,Z3325⟩,⟨(R Z669 u69 69),Z1599,(R Z2618 u59 59),Z3613⟩,⟨Z969,(R u37 Z1908 37),Z2806,Z3830⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4006,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1214,(R u108 Z2252 108),(R u57 Z3118 57)⟩,⟨⟨(R u76 Z497 76),Z4116,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u94 (R u85 Z1475 85) 94),Z2417,Z3412⟩,⟨Z741,(R u36 Z1723 36),Z2649,Z3680⟩,⟨Z1001,(R u37 Z1961 37),(R u56 Z2863 56),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3915,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1062 85),(R u56 Z2025 56),(R u121 Z2936 121)⟩,⟨⟨Z336,Z4037,Z336,Z336⟩,Z1296,Z2332,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u76 Z542 76),Z4139,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u94 Z1543 94),(R u108 Z2478 108),Z3514⟩,⟨Z897,Z1782,Z2677,Z3761⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3958,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u94 (R u85 Z1111 85) 94),(R u121 Z2096 121),(R u121 Z2979 121)⟩,⟨⟨(R Z403 u80 80),Z4057,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1353,Z2362,(R u96 Z3297 96)⟩,⟨⟨Z618,Z4159,Z618,Z618⟩,(R u96 Z1584 96),Z2588,Z3572⟩,⟨(R Z930 u81 81),(R u37 (R Z1888 u5 5) 37),(R u56 Z2764 56),Z3789⟩⟩,⟨⟨⟨Z141,Z3978,Z141,Z141⟩,(R u85 Z1169 85),Z2168,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z469,Z4090,Z469,Z469⟩,(R Z1391 u92 92),Z2390,Z3331⟩,⟨Z682,(R u96 (R u94 Z1647 94) 96),Z2629,Z3644⟩,⟨Z979,(R u101 Z1932 101),(R u56 Z2814 56),Z3835⟩⟩,⟨⟨⟨Z284,Z4017,Z284,Z284⟩,(R u96 Z1225 96),(R u108 (R u76 Z2259 76) 108),Z3155⟩,⟨⟨(R u76 Z501 76),Z4121,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u85 Z1484 85),Z2424,Z3446⟩,⟨(R Z771 u80 80),(R u36 Z1728 36),(R u56 (R u36 Z2653 36) 56),Z3712⟩,⟨Z1011,(R u37 Z1972 37),(R u56 Z2882 56),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3898,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1018,(R u101 Z1995 101),(R u57 Z2925 57)⟩,⟨⟨Z291,Z4024,Z291,Z291⟩,(R u57 Z1245 57),(R u37 Z2278 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z524,Z4126,Z524,Z524⟩,(R u96 (R u94 Z1527 94) 96),Z2430,Z3473⟩,⟨Z779,Z1757,(R u56 Z2658 56),Z3719⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3943,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1077 21),Z2046,(R u121 Z2941 121)⟩,⟨⟨(R Z349 u69 69),Z4043,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1313 u30 30) u58 58),Z2340,Z3245⟩,⟨⟨(R u76 Z547 76),Z4145,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1565,(R Z2537 u81 81),Z3522⟩,⟨Z903,Z1811,(R (R Z2698 u100 100) u120 120),Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3964,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1133 21),Z2117,(R u121 Z3027 121)⟩,⟨⟨(R u1 Z417 1),Z4063,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1366 u59 59),Z2377,(R Z3311 u120 120)⟩,⟨⟨Z645,Z4167,Z645,Z645⟩,(R u96 Z1589 96),Z2593,Z3579⟩,⟨Z944,(R u101 Z1894 101),(R u56 Z2769 56),Z3823⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3985,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1188,(R (R Z2194 u44 44) u59 59),(R u108 Z3095 108)⟩,⟨⟨(R Z480 u12 12),Z4098,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1403,Z2399,Z3341⟩,⟨(R u94 Z717 94),(R u37 (R u1 Z1677 1) 37),Z2642,Z3656⟩,⟨(R Z985 u81 81),(R u101 Z1939 101),Z2849,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3905,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1036 u92 92),(R u101 Z1999 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z298 u69 69),Z4028,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1268 121),(R u101 Z2304 101),(R u94 Z3199 94)⟩,⟨⟨Z530,Z4131,Z530,Z530⟩,(R u94 Z1533 94),(R (R Z2458 u44 44) u64 64),Z3500⟩,⟨(R (R Z798 u12 12) u32 32),(R Z1762 u100 100),Z2662,Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3950,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1103 85),(R (R Z2063 u100 100) u120 120),(R u121 Z2945 121)⟩,⟨⟨Z376,Z4048,Z376,Z376⟩,(R u94 Z1331 94),Z2344,Z3260⟩,⟨⟨Z557,Z4149,Z557,Z557⟩,Z1571,Z2560,Z3551⟩,⟨Z922,(R u36 Z1821 36),(R u37 (R u21 Z2719 21) 37),Z3778⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3970,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1156 85),(R (R Z2140 u44 44) u58 58),(R u121 Z3037 121)⟩,⟨⟨(R u65 Z446 65),Z4083,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1381,Z2382,Z3321⟩,⟨Z657,Z1596,Z2613,Z3591⟩,⟨Z957,(R u101 Z1901 101),Z2797,Z3827⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3999,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u56 Z1201 56),(R u108 Z2205 108),(R u57 Z3111 57)⟩,⟨⟨(R u76 Z489 76),Z4102,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1447,Z2411,Z3399⟩,⟨Z731,(R u101 (R u65 Z1703 65) 101),Z2646,Z3665⟩,⟨Z992,Z1958,(R Z2855 u120 120),Z3877⟩⟩⟩,⟨⟨⟨⟨Z35,Z3910,Z35,Z35⟩,(R Z1041 u92 92),(R u56 Z2019 56),(R u121 Z2933 121)⟩,⟨⟨Z333,Z4033,Z333,Z333⟩,(R u121 Z1280 121),Z2325,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z534 u12 12),Z4135,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u96 (R u94 Z1540 94) 96),(R u108 Z2466 108),Z3509⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1773 36),(R u56 (R u36 Z2666 36) 56),Z3758⟩⟩,⟨⟨⟨Z87,Z3954,Z87,Z87⟩,(R u85 Z1108 85),(R u57 Z2074 57),(R u121 Z2976 121)⟩,⟨⟨(R Z400 u80 80),Z4054,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1343,Z2348,Z3291⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4156,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,(R u96 Z1580 96),(R Z2567 u58 58),Z3568⟩,⟨Z927,(R (R u36 Z1842 36) u44 44),(R u101 (R u85 Z2745 85) 101),Z3784⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3974,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1166 85),(R u108 Z2147 108),(R u121 Z3041 121)⟩,⟨⟨Z455,Z4087,Z455,Z455⟩,(R Z1388 u92 92),Z2387,Z3327⟩,⟨(R Z670 u69 69),(R u96 (R u94 Z1634 94) 96),(R Z2619 u59 59),Z3620⟩,⟨Z970,(R u37 Z1910 37),(R u56 Z2811 56),Z3831⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4011,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u96 Z1216 96),(R u108 (R u76 Z2253 76) 108),(R u121 Z3132 121)⟩,⟨⟨(R u76 Z498 76),Z4117,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u94 (R u85 Z1478 85) 94),Z2418,Z3415⟩,⟨Z743,(R u36 Z1724 36),(R u36 Z2650 36),Z3707⟩,⟨Z1003,(R u37 Z1969 37),(R u56 Z2865 56),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3916,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),(R u56 (R u36 Z2028 36) 56),(R u121 Z2937 121)⟩,⟨⟨Z343,Z4039,Z343,Z343⟩,Z1302,Z2333,(R Z3237 u59 59)⟩,⟨⟨(R u76 Z543 76),Z4140,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u94 Z1544 94),Z2488,Z3515⟩,⟨Z898,Z1785,Z2682,Z3762⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3959,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1112 85),(R u121 Z2100 121),(R u121 Z2980 121)⟩,⟨⟨(R Z404 u80 80),Z4058,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1358,Z2367,(R u96 Z3300 96)⟩,⟨⟨Z619,Z4160,Z619,Z619⟩,(R u96 Z1585 96),Z2589,Z3574⟩,⟨(R Z932 u81 81),(R u101 Z1889 101),(R u56 Z2765 56),Z3791⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3979,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1170 85),Z2170,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z476,Z4092,Z476,Z476⟩,(R Z1392 u92 92),Z2391,Z3333⟩,⟨Z684,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2630,Z3651⟩,⟨Z980,(R u101 Z1934 101),(R u56 Z2815 56),Z3854⟩⟩,⟨⟨⟨Z286,Z4018,Z286,Z286⟩,(R Z1231 u120 120),(R u108 (R u76 Z2262 76) 108),Z3158⟩,⟨⟨Z503,Z4122,Z503,Z503⟩,(R u85 Z1487 85),Z2425,Z3449⟩,⟨(R Z772 u80 80),Z1732,(R u56 Z2654 56),Z3713⟩,⟨Z1012,(R u37 Z1974 37),(R (R u56 Z2884 56) u64 64),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3900,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1022,(R u101 Z1996 101),(R u57 Z2926 57)⟩,⟨⟨(R Z294 u69 69),Z4025,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u57 Z1248 57),(R u37 Z2285 37),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z525,Z4127,Z525,Z525⟩,(R u96 (R u94 Z1529 94) 96),Z2435,Z3475⟩,⟨Z781,Z1758,(R u56 (R u36 Z2659 36) 56),Z3721⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3944,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1080 21),Z2052,(R u121 Z2942 121)⟩,⟨⟨(R Z352 u69 69),Z4044,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1314 u30 30) u58 58),Z2341,Z3246⟩,⟨⟨(R u76 Z548 76),Z4146,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1566,Z2541,Z3524⟩,⟨Z906,(R Z1813 u100 100),(R (R Z2699 u100 100) u120 120),Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3965,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1140 21),Z2135,(R u121 Z3028 121)⟩,⟨⟨Z429,Z4064,Z429,Z429⟩,(R Z1367 u59 59),Z2378,Z3317⟩,⟨Z647,Z1591,Z2594,Z3582⟩,⟨Z945,(R u101 Z1895 101),Z2770,Z3824⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3990,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u56 Z1189 56),(R (R Z2195 u44 44) u59 59),(R Z3100 u92 92)⟩,⟨⟨(R Z481 u12 12),Z4099,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1409,Z2401,Z3351⟩,⟨(R Z719 u80 80),(R u37 (R u1 Z1678 1) 37),Z2643,Z3658⟩,⟨(R Z988 u81 81),(R u101 Z1940 101),Z2850,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3907,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1037 u92 92),(R u101 Z2000 101),(R u121 Z2930 121)⟩,⟨⟨Z300,Z4029,Z300,Z300⟩,(R u121 Z1271 121),(R u101 Z2311 101),Z3205⟩,⟨⟨Z531,Z4132,Z531,Z531⟩,(R u96 (R u94 Z1537 94) 96),(R Z2459 u64 64),Z3501⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,(R u36 Z2663 36),Z3737⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3951,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u94 (R u85 Z1104 85) 94),Z2064,(R u121 Z2973 121)⟩,⟨⟨Z378,Z4049,Z378,Z378⟩,(R u94 Z1333 94),Z2345,Z3261⟩,⟨⟨Z558,Z4151,Z558,Z558⟩,Z1572,(R Z2562 u58 58),Z3563⟩,⟨Z923,(R u36 Z1822 36),(R u37 (R u21 Z2720 21) 37),Z3780⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3971,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),(R (R Z2141 u44 44) u58 58),(R u121 Z3038 121)⟩,⟨⟨(R u65 Z447 65),Z4084,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1384,Z2383,Z3322⟩,⟨(R Z665 u69 69),Z1597,(R Z2615 u59 59),Z3608⟩,⟨Z959,(R u101 (R Z1904 u69 69) 101),(R Z2802 u120 120),Z3828⟩⟩,⟨⟨⟨Z179,Z4001,Z179,Z179⟩,(R Z1203 u32 32),Z2214,(R u57 Z3112 57)⟩,⟨⟨Z495,Z4114,Z495,Z495⟩,(R u21 Z1462 21),Z2412,Z3403⟩,⟨Z734,(R u101 (R u65 Z1704 65) 101),Z2647,Z3668⟩,⟨Z994,(R u37 Z1959 37),(R Z2856 u120 120),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3911,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2022 36),(R u121 Z2934 121)⟩,⟨⟨Z334,Z4034,Z334,Z334⟩,(R Z1282 u81 81),Z2329,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u76 Z539 76),Z4136,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u96 (R u94 Z1541 94) 96),(R u108 Z2467 108),Z3510⟩,⟨Z883,(R u36 Z1774 36),(R u36 Z2667 36),Z3759⟩⟩,⟨⟨⟨Z88,Z3955,Z88,Z88⟩,(R u85 Z1109 85),(R u57 Z2076 57),(R u121 Z2977 121)⟩,⟨⟨(R Z401 u80 80),Z4055,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1347,Z2359,(R u96 Z3294 96)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4157,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,(R u96 Z1582 96),Z2580,Z3569⟩,⟨Z928,(R (R u36 Z1843 36) u44 44),(R u101 (R u85 Z2746 85) 101),Z3786⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3975,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1167 85),(R u108 Z2158 108),Z3052⟩,⟨⟨Z459,Z4088,Z459,Z459⟩,(R Z1389 u92 92),Z2388,Z3328⟩,⟨Z671,(R u96 (R u94 Z1636 94) 96),Z2621,Z3635⟩,⟨Z971,(R u37 Z1911 37),(R u56 Z2812 56),Z3832⟩⟩,⟨⟨⟨Z247,Z4013,Z247,Z247⟩,(R u96 Z1219 96),(R u108 Z2255 108),(R u121 Z3143 121)⟩,⟨⟨(R u76 Z499 76),Z4118,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u94 (R u85 Z1481 85) 94),Z2420,Z3424⟩,⟨Z761,(R u36 Z1726 36),Z2651,Z3708⟩,⟨Z1006,(R u37 Z1970 37),(R (R u56 Z2880 56) u64 64),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3917,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1068 85),(R u36 Z2029 36),(R u121 Z2938 121)⟩,⟨⟨Z344,Z4040,Z344,Z344⟩,(R (R Z1310 u30 30) u58 58),Z2335,Z3239⟩,⟨⟨(R u76 Z544 76),Z4141,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u94 Z1545 94),(R u57 Z2490 57),Z3517⟩,⟨Z899,Z1791,Z2688,Z3763⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3960,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R u121 Z2102 121),(R u121 Z2981 121)⟩,⟨⟨(R Z405 u80 80),Z4059,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1363 u59 59),Z2370,(R u96 Z3303 96)⟩,⟨⟨Z621,Z4161,Z621,Z621⟩,(R u96 Z1586 96),Z2590,Z3575⟩,⟨(R Z934 u81 81),(R u101 Z1890 101),(R u56 Z2766 56),Z3792⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3980,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1171 85),Z2188,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨Z477,Z4093,Z477,Z477⟩,Z1393,Z2392,Z3335⟩,⟨(R Z694 u30 30),Z1659,Z2636,Z3652⟩,⟨Z981,(R u101 Z1935 101),Z2823,Z3861⟩⟩,⟨⟨⟨Z287,Z4020,Z287,Z287⟩,Z1235,(R u108 (R u76 Z2265 76) 108),Z3166⟩,⟨⟨Z505,Z4123,Z505,Z505⟩,(R u85 Z1488 85),Z2427,Z3452⟩,⟨(R Z773 u80 80),Z1737,(R u36 Z2655 36),Z3715⟩,⟨Z1013,Z1983,(R (R u56 Z2885 56) u64 64),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3901,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1028,(R u101 Z1997 101),(R u57 Z2927 57)⟩,⟨⟨(R Z296 u69 69),Z4026,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1251 57),(R u37 Z2287 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z528,Z4128,Z528,Z528⟩,(R u96 (R u94 Z1530 94) 96),(R (R Z2456 u44 44) u64 64),Z3488⟩,⟨Z786,(R Z1760 u100 100),(R u56 Z2660 56),Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3945,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1082 21),(R (R Z2058 u100 100) u120 120),(R u121 Z2943 121)⟩,⟨⟨Z353,Z4045,Z353,Z353⟩,(R u94 Z1319 94),Z2342,Z3258⟩,⟨⟨Z551,Z4147,Z551,Z551⟩,Z1569,Z2551,Z3525⟩,⟨Z920,(R Z1814 u100 100),(R u37 (R u21 Z2710 21) 37),Z3775⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3967,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1142 21),(R (R Z2138 u44 44) u58 58),(R u121 Z3029 121)⟩,⟨⟨(R u65 Z437 65),Z4081,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1378,Z2379,Z3318⟩,⟨Z648,Z1592,Z2598,Z3587⟩,⟨Z954,(R u101 Z1896 101),Z2778,Z3825⟩⟩,⟨⟨⟨Z173,Z3995,Z173,Z173⟩,Z1194,(R u108 Z2201 108),Z3105⟩,⟨⟨(R u76 Z486 76),Z4100,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R Z1417 u12 12) u32 32),Z2406,Z3392⟩,⟨Z724,(R u101 (R u65 Z1692 65) 101),Z2644,Z3660⟩,⟨Z989,(R u101 Z1941 101),Z2851,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3908,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1039 u92 92),(R u36 Z2016 36),(R u121 Z2931 121)⟩,⟨⟨Z309,Z4031,Z309,Z309⟩,(R u121 Z1274 121),(R u101 Z2317 101),Z3211⟩,⟨⟨Z532,Z4133,Z532,Z532⟩,(R u96 (R u94 Z1538 94) 96),(R (R Z2460 u44 44) u64 64),Z3505⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1770 36),(R u56 (R u36 Z2664 36) 56),Z3752⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3952,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1106 85),(R u57 Z2067 57),(R u121 Z2974 121)⟩,⟨⟨Z379,Z4051,Z379,Z379⟩,(R Z1338 u92 92),Z2346,Z3262⟩,⟨⟨Z564,Z4152,Z564,Z564⟩,Z1573,(R Z2563 u58 58),Z3564⟩,⟨Z924,(R u36 Z1830 36),(R u101 (R u85 Z2736 85) 101),Z3782⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3972,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1158 85),(R Z2142 u58 58),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z449 65),Z4085,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1386,Z2385,Z3323⟩,⟨(R Z668 u69 69),Z1598,(R Z2616 u59 59),Z3611⟩,⟨Z967,Z1905,(R Z2803 u120 120),Z3829⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4003,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u96 Z1213 96),Z2222,(R u57 Z3117 57)⟩,⟨⟨(R u76 Z496 76),Z4115,(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1470 u30 30),Z2416,Z3410⟩,⟨Z736,Z1712,(R u56 Z2648 56),Z3670⟩,⟨Z1000,(R u37 Z1960 37),(R u56 Z2862 56),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3913,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1060 85),(R u56 (R u36 Z2023 36) 56),(R u121 Z2935 121)⟩,⟨⟨Z335,Z4036,Z335,Z335⟩,Z1288,Z2330,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u76 Z541 76),Z4138,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u96 (R u94 Z1542 94) 96),(R u108 Z2473 108),Z3512⟩,⟨Z894,(R u36 Z1775 36),Z2675,Z3760⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3956,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u94 (R u85 Z1110 85) 94),(R u57 Z2080 57),(R u121 Z2978 121)⟩,⟨⟨Z402,Z4056,Z402,Z402⟩,Z1349,Z2361,Z3296⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4158,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R u96 Z1583 96),Z2583,Z3570⟩,⟨Z929,(R (R u36 Z1844 36) u44 44),Z2753,Z3787⟩⟩,⟨⟨⟨Z139,Z3976,Z139,Z139⟩,(R u85 Z1168 85),(R u108 Z2159 108),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z466,Z4089,Z466,Z466⟩,(R Z1390 u92 92),Z2389,Z3330⟩,⟨Z675,(R u96 Z1641 96),Z2627,Z3642⟩,⟨Z972,(R u37 Z1913 37),(R u56 Z2813 56),Z3833⟩⟩,⟨⟨⟨Z258,Z4015,Z258,Z258⟩,(R u96 Z1222 96),(R u108 (R u76 Z2256 76) 108),(R u121 Z3144 121)⟩,⟨⟨(R u76 Z500 76),Z4119,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u94 (R u85 Z1482 85) 94),Z2421,Z3427⟩,⟨Z763,(R u36 Z1727 36),(R u56 Z2652 56),Z3710⟩,⟨Z1007,(R u37 Z1971 37),(R (R u56 Z2881 56) u64 64),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3940,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u56 (R u36 Z2030 36) 56),(R u121 Z2939 121)⟩,⟨⟨Z346,Z4041,Z346,Z346⟩,(R (R Z1311 u30 30) u58 58),Z2336,Z3240⟩,⟨⟨(R u76 Z545 76),Z4142,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u94 Z1551 94),Z2511,Z3519⟩,⟨Z901,Z1808,(R (R Z2694 u100 100) u120 120),Z3764⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3961,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),(R u121 Z2106 121),(R u121 Z2982 121)⟩,⟨⟨Z406,Z4060,Z406,Z406⟩,(R Z1364 u59 59),Z2372,(R u96 Z3306 96)⟩,⟨⟨(R Z640 u5 5),Z4165,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u96 Z1587 96),Z2591,Z3577⟩,⟨Z936,(R u101 Z1891 101),(R u56 Z2767 56),Z3810⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3981,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1180,(R (R Z2191 u44 44) u59 59),(R u108 Z3084 108)⟩,⟨⟨Z478,Z4094,Z478,Z478⟩,Z1396,Z2394,Z3337⟩,⟨(R Z697 u30 30),(R u37 (R u1 Z1666 1) 37),Z2639,Z3653⟩,⟨Z982,(R u101 Z1937 101),Z2824,Z3866⟩⟩,⟨⟨⟨Z288,Z4021,Z288,Z288⟩,(R u57 Z1239 57),(R u108 (R u76 Z2268 76) 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z510,Z4124,Z510,Z510⟩,(R u85 Z1490 85),Z2428,Z3458⟩,⟨(R Z774 u80 80),Z1755,Z2656,Z3716⟩,⟨Z1014,(R u101 Z1986 101),(R u57 Z2923 57),Z3896⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
