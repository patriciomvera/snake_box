import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2742548 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315267629) (lf 62128917192777) (lf 1711436586065690716)) (node (lf 110511187435657) (lf 1482805) (lf 68725987057693) (lf 3375401)) (node (lf 3691192343) (lf 69823350956087) (lf 1603340847750348836) (lf 3473761)) (node (lf 4362280977) (lf 963883583378350214) (lf 132507192058063) (lf 1572928))) (node (node (lf 11074084997) (lf 4228259887) (lf 132505178546321) (lf 14093884496544365527102)) (node (lf 96216999387271) (lf 1396149973036613654) (lf 16980353181) (lf 3506485)) (node (lf 118209782145171) (lf 1144019871287689390) (lf 8781695141208057757862) (lf 3539303)) (node (lf 125906229502117) (lf 1044949476249747592) (lf 13577312605488510795824) (lf 125906229502117))) (node (node (lf 11208302727) (lf 35737416622121) (lf 14765670596) (lf 141303419248833)) (node (lf 12013707411) (lf 1548349) (lf 140202833862875) (lf 3293509)) (node (lf 1946378259) (lf 55530236715013) (lf 1941613) (lf 3187075)) (node (lf 10847144912193109417990) (lf 14027432133) (lf 1666398938913718322) (lf 10847144912193109417990))) (node (node (lf 40133852274697) (lf 132504104607917) (lf 1108007568553853078) (lf 3514795)) (node (lf 10537312403) (lf 139100906021021) (lf 141302345474257) (lf 3359055)) (node (lf 237593) (lf 56630687899719) (lf 139104127590605) (lf 85771570872336)) (node (lf 1333091880732491784) (lf 14966989007) (lf 16577781943) (lf 1333091880732491784)))) (node (node (node (lf 1204359) (lf 12685025453) (lf 132505178595529) (lf 1711436585126035516)) (node (lf 7379454313395251101828) (lf 1387137825643986964) (lf 139103322218715) (lf 3162411)) (node (lf 47832447000599) (lf 69823216705591) (lf 1062977070778040484) (lf 3228003)) (node (lf 1351717) (lf 44535120453701) (lf 132507191861423) (lf 1753174))) (node (node (lf 11074183301) (lf 7449600047) (lf 1728595) (lf 9445881521099197104318)) (node (lf 113261375774854) (lf 1107989974220161190) (lf 53332690034775) (lf 3424567)) (node (lf 963870385950048390) (lf 141300197744829) (lf 132506789404901) (lf 3342703)) (node (lf 1026915284316102788) (lf 181425459019852) (lf 141303419314385) (lf 1026915284316102788))) (node (node (lf 13355901063) (lf 35737416572945) (lf 14765555860) (lf 3162371)) (node (lf 12013756563) (lf 35738221977629) (lf 140202699612375) (lf 3342663)) (node (lf 119859250946194) (lf 125907840344261) (lf 68727060930637) (lf 3416479)) (node (lf 127005875314855) (lf 14832738501) (lf 2023603) (lf 127005875314855))) (node (node (lf 92918464454791) (lf 8855234388183685070992) (lf 104576584825608357357961242) (lf 3490067)) (node (lf 10537345173) (lf 106115557073053) (lf 1153045214564942032) (lf 3424599)) (node (lf 204817) (lf 12027664488512367419398) (lf 1135039063399170220) (lf 117657945423896)) (node (lf 1044931881915957412) (lf 16040714439) (lf 8389615707) (lf 1044931881915957412)))) (node (node (node (lf 2483101701) (lf 11611185293) (lf 132505178595473) (lf 1153060609606779068)) (node (lf 95118293082253) (lf 103366241173652) (lf 15101305037) (lf 3309867)) (node (lf 5838659591) (lf 8523341879) (lf 1892455) (lf 3457381)) (node (lf 55528088969221) (lf 1477220814650114056) (lf 140203773255855) (lf 1884262))) (node (node (lf 1105927) (lf 11879702671) (lf 1761491) (lf 141304359002337)) (node (lf 936828446616682632) (lf 1531963) (lf 69825498701903) (lf 3277117)) (node (lf 1261021641035644936) (lf 1153027620231151792) (lf 132506789404841) (lf 3457393)) (node (lf 30239724216359) (lf 14631420108) (lf 9445818464107209818288) (lf 30239724216359))) (node (node (lf 22541666164743) (lf 91880723694654925561987088) (lf 1540278906820018198) (lf 3252619)) (node (lf 29139004465171) (lf 33538661785629) (lf 1144037465621479630) (lf 3457353)) (node (lf 121508719730843) (lf 125907571875973) (lf 68726792429613) (lf 3539325)) (node (lf 819750800968704134) (lf 15906480269) (lf 1859795) (lf 819750800968704134))) (node (node (lf 110512261111943) (lf 3557187603) (lf 14967070931) (lf 3473689)) (node (lf 99516339626117) (lf 139100905971869) (lf 6913040483) (lf 3391835)) (node (lf 794641) (lf 113812943986823) (lf 62129856897103) (lf 1277980)) (node (lf 163831125229612) (lf 8781650092566125265038) (lf 8255135803) (lf 163831125229612)))) (node (node (node (lf 4630814725) (lf 15906218125) (lf 132506252353741) (lf 1720444884832075870)) (node (lf 918828891648401540) (lf 1499191) (lf 123709890863261) (lf 3375413)) (node (lf 118207768879251) (lf 140200686117047) (lf 1612349146650951718) (lf 3408231)) (node (lf 95119098552453) (lf 1044949476249747652) (lf 1974385) (lf 2064508))) (node (node (lf 4764917767) (lf 12819226767) (lf 14430134419) (lf 141304358772929)) (node (lf 1204243) (lf 12685107379) (lf 69825364418639) (lf 3522881)) (node (lf 84122707067016) (lf 140750441906352) (lf 128108474212521) (lf 3391859)) (node (lf 56627600613383) (lf 7315529805) (lf 1007667) (lf 56627600613383))) (node (node (lf 22541666164741) (lf 106114751783057) (lf 1108007568553951430) (lf 3391749)) (node (lf 10182728842672787832836) (lf 95509714830349899919622172) (lf 6510338141) (lf 3195211)) (node (lf 990895282651873428) (lf 1026932878649892996) (lf 132507057823917) (lf 3441023)) (node (lf 26940786647049) (lf 5302181903) (lf 17114783975) (lf 26940786647049))) (node (node (lf 92919001325701) (lf 12148170899) (lf 1810525) (lf 3309861)) (node (lf 6641530511650192507012) (lf 9298010295745849426076) (lf 59930162274341) (lf 3342685)) (node (lf 6509797401) (lf 127008023109831) (lf 69826438291535) (lf 131953610063926)) (node (lf 12483674284) (lf 62128917192783) (lf 17114816731) (lf 12483674284))))) (node (node (node (node (lf 141838207991812) (lf 4094009381) (lf 53331750363153) (lf 1711436586065690684)) (node (lf 110512261177481) (lf 33538661834789) (lf 68725718491165) (lf 3408169)) (node (lf 5838675991) (lf 69823350956079) (lf 128108474179749) (lf 3490145)) (node (lf 6509764625) (lf 1035941177416278150) (lf 132507192058031) (lf 138551351017536))) (node (node (lf 13221568645) (lf 7449485359) (lf 132506252353681) (lf 9445881521099734106334)) (node (lf 113809185431687) (lf 11437260579116744491030) (lf 139103053652125) (lf 3522869)) (node (lf 118209782145159) (lf 1144019321196298414) (lf 9076843046387410583718) (lf 3309933)) (node (lf 125905692565637) (lf 1044949476249731208) (lf 1657386792661942320) (lf 125905692565637))) (node (node (lf 13355786375) (lf 62125695688745) (lf 14765670548) (lf 1157564759124345056)) (node (lf 10403111059) (lf 33539064504349) (lf 123710025162959) (lf 3342661)) (node (lf 120407060603027) (lf 1459208065542299652) (lf 68727060930661) (lf 3219847)) (node (lf 100617059377319) (lf 14832771277) (lf 2056439) (lf 100617059377319))) (node (node (lf 40134926016521) (lf 106114751733905) (lf 6376104027) (lf 3547567)) (node (lf 12147925139) (lf 106115557138605) (lf 1153045214564942032) (lf 3457359)) (node (lf 237585) (lf 47833655336967) (lf 139104127590573) (lf 117657408552976)) (node (lf 97318121808009) (lf 16040730831) (lf 16577650871) (lf 97318121808009)))) (node (node (node (lf 9798992004) (lf 11879686285) (lf 114912858284177) (lf 139104127525053)) (node (lf 15944059559941) (lf 11363464594523139899412) (lf 123709890977949) (lf 3195179)) (node (lf 5838659603) (lf 8523341883) (lf 1044961022799544484) (lf 3375461)) (node (lf 29140078370853) (lf 40136939708425) (lf 140203773452495) (lf 1835104))) (node (node (lf 13221666949) (lf 91277957943850287122137102) (lf 6107619411) (lf 9445881518900173848766)) (node (lf 1187857) (lf 1107989974220161174) (lf 53332690001999) (lf 3473719)) (node (lf 1253401) (lf 141300197744817) (lf 128108608659657) (lf 3375473)) (node (lf 1026919682362613892) (lf 1695949) (lf 9445818464107210014928) (lf 1026919682362613892))) (node (node (lf 13356032135) (lf 62126769446953) (lf 1761367) (lf 3187075)) (node (lf 7748434236364146507923) (lf 68723839311925) (lf 140202699579599) (lf 3375433)) (node (lf 1286173) (lf 112713432342661) (lf 68727060930605) (lf 3441021)) (node (lf 127004935774343) (lf 15906480325) (lf 2056419) (lf 127004935774343))) (node (node (lf 110510650499207) (lf 1466419) (lf 14967087323) (lf 3178773)) (node (lf 99516071190661) (lf 139101174472877) (lf 140752589668560) (lf 3473751)) (node (lf 532505) (lf 12027736546106405347334) (lf 1135037413527748780) (lf 1245208)) (node (lf 1044928033423917192) (lf 16040845519) (lf 8389615675) (lf 1044928033423917192)))) (node (node (node (lf 4630585349) (lf 15906218149) (lf 123709085556937) (lf 1139548160517701820)) (node (lf 112710479126669) (lf 99517749035156) (lf 16980386013) (lf 3326251)) (node (lf 5838921751) (lf 106115691405495) (lf 1612349146651181126) (lf 3506533)) (node (lf 55528894341157) (lf 1477224663142154248) (lf 1144046262788341966) (lf 1966192))) (node (node (lf 1543577607) (lf 16040468655) (lf 1794259) (lf 141304359002305)) (node (lf 936845489248256140) (lf 4228358203) (lf 8523620447) (lf 3375425)) (node (lf 84122707067016) (lf 140750441922748) (lf 128108608430249) (lf 3482023)) (node (lf 56628003282983) (lf 1679437) (lf 9445818464106941382832) (lf 56628003282983))) (node (node (lf 40133852209159) (lf 91882494649641645491191824) (lf 1540282755446259734) (lf 3293443)) (node (lf 29139004497941) (lf 68723570810925) (lf 1144037465621446862) (lf 3490121)) (node (lf 121508719730829) (lf 15369609413) (lf 13429734148748914294828) (lf 3359103)) (node (lf 1035923583082487942) (lf 1695823) (lf 1859763) (lf 1035923583082487942))) (node (node (lf 84122371432581) (lf 3959873587) (lf 16846151899) (lf 3490073)) (node (lf 10537312389) (lf 139100905906333) (lf 194620404039779) (lf 3490139)) (node (lf 794689) (lf 127008023060679) (lf 62129856897071) (lf 1376296)) (node (lf 1433773) (lf 1712209) (lf 17114833147) (lf 1433773)))) (node (node (node (lf 78582687194285503361908741) (lf 8707709976289488437388) (lf 123709085556881) (lf 1720444884832075838)) (node (lf 918828892453707908) (lf 1396149973036711974) (lf 139103322218653) (lf 3391797)) (node (lf 100615582834823) (lf 140200686117039) (lf 131407277777063) (lf 3424615)) (node (lf 99517145063557) (lf 936859236700815496) (lf 62129722499121) (lf 2080894))) (node (node (lf 4765048839) (lf 16040583343) (lf 14698569875) (lf 141304224686305)) (node (lf 1543675923) (lf 12685107355) (lf 6376054863) (lf 3547567)) (node (lf 10268885128) (lf 1613893) (lf 132506789159081) (lf 3539315)) (node (lf 56628540203047) (lf 6241755205) (lf 811091) (lf 56628540203047))) (node (node (lf 40133852209157) (lf 132504104607919) (lf 999917328870719638) (lf 3416479)) (node (lf 86321931657363) (lf 106115557187765) (lf 6510321745) (lf 3244363)) (node (lf 990895282651873420) (lf 1630279) (lf 139104396091597) (lf 3473791)) (node (lf 1333091880732508196) (lf 7449731087) (lf 17114783959) (lf 1333091880732508196))) (node (node (lf 110511187370117) (lf 12550856883) (lf 68725987057755) (lf 3211559)) (node (lf 1237015) (lf 1564735) (lf 1603340847750594628) (lf 3318163)) (node (lf 4362313745) (lf 118211393151111) (lf 13503521126143398363182) (lf 1490998)) (node (lf 1417261) (lf 53331750395977) (lf 17114816699) (lf 1417261))))) (node (node (node (node (lf 1106053) (lf 7315365933) (lf 62127843385361) (lf 1711436586065559612)) (node (lf 110512261243017) (lf 1387141674136125476) (lf 12839366271999406604316) (lf 3457321)) (node (lf 30238247673863) (lf 8523358271) (lf 130307497435301) (lf 3514795)) (node (lf 6510092313) (lf 1035945575865442438) (lf 140203907735759) (lf 139650862661696))) (node (node (lf 11074117765) (lf 4228243495) (lf 8855446076609906966728) (lf 9445881521099734106302)) (node (lf 113811198713999) (lf 105015642742935) (lf 9298167940976811278492) (lf 3359031)) (node (lf 819738705199775878) (lf 1581121) (lf 9076870068535266164902) (lf 3211631)) (node (lf 125906229436549) (lf 647245) (lf 1657386792527724592) (lf 125906229436549))) (node (node (lf 10134610055) (lf 62125695688721) (lf 14094467220) (lf 1157564759124345024)) (node (lf 12013723795) (lf 68723570860085) (lf 140202833862871) (lf 3211591)) (node (lf 120409073885339) (lf 1459221259950268420) (lf 62129722662989) (lf 3375485)) (node (lf 127005338443943) (lf 15906513101) (lf 2023651) (lf 127005338443943))) (node (node (lf 40134926082057) (lf 132504104607913) (lf 6241869907) (lf 3383707)) (node (lf 86321931657349) (lf 106115557138589) (lf 123709958095056) (lf 3359063)) (node (lf 532509) (lf 56630687948871) (lf 1135039063399366860) (lf 1179664)) (node (lf 128104984289445) (lf 14027448463) (lf 2056315) (lf 128104984289445)))) (node (node (node (lf 1089541) (lf 15906250925) (lf 132506252353743) (lf 1153060609606910172)) (node (lf 86321394720901) (lf 1387141674136010772) (lf 16980353243) (lf 3244331)) (node (lf 47832446984211) (lf 4228309039) (lf 1062975421309026468) (lf 3391845)) (node (lf 29139809902597) (lf 44535120437257) (lf 140203773452463) (lf 1867876))) (node (node (lf 13221798021) (lf 11879702695) (lf 5839151123) (lf 9408965512754617893054)) (node (lf 3288473609) (lf 1107986125593821334) (lf 69825498701911) (lf 3506487)) (node (lf 1677910037) (lf 141300197728433) (lf 128108608659625) (lf 3408241)) (node (lf 1026919682631049348) (lf 1794253) (lf 9445818464107210014896) (lf 1026919682631049348))) (node (node (lf 7305658333200028598407) (lf 62125695639569) (lf 1540282755446358086) (lf 3195139)) (node (lf 1220629) (lf 68723839311917) (lf 1008928926708973774) (lf 3408201)) (node (lf 6241361941) (lf 15369576645) (lf 62129722466349) (lf 3473789)) (node (lf 127005875364007) (lf 13758931085) (lf 2056403) (lf 127005875364007))) (node (node (lf 92919001325703) (lf 3691421747) (lf 16846135515) (lf 3375385)) (node (lf 10268876933) (lf 139101174472861) (lf 140752589652176) (lf 3490135)) (node (lf 794649) (lf 118211393167559) (lf 1957999) (lf 98966515908636)) (node (lf 1044931881915957384) (lf 14966972559) (lf 8523833435) (lf 1044931881915957384)))) (node (node (node (lf 2483200005) (lf 12684992653) (lf 132505178579145) (lf 1153060608667254972)) (node (lf 95118293049477) (lf 846776247694688404) (lf 15101304989) (lf 3440943)) (node (lf 47832446984199) (lf 140200686117051) (lf 1612349146651181094) (lf 3539301)) (node (lf 55528894275589) (lf 1477224663142137864) (lf 1080995317645164718) (lf 138554572243056))) (node (node (lf 4764803079) (lf 12819226791) (lf 1728659) (lf 141304358904033)) (node (lf 936845489248256136) (lf 4228341787) (lf 69825364451415) (lf 3408193)) (node (lf 84122707067016) (lf 1153027620231151792) (lf 132506789388489) (lf 3506545)) (node (lf 30239321546759) (lf 5436448837) (lf 1007715) (lf 30239321546759))) (node (node (lf 40134925950983) (lf 106114751783081) (lf 12617996332616565440534) (lf 3326211)) (node (lf 29138736029701) (lf 68723570810909) (lf 1144036915530088654) (lf 3539273)) (node (lf 846763051944411276) (lf 13758931077) (lf 139104396091621) (lf 3383707)) (node (lf 1384489) (lf 5436465223) (lf 1728691) (lf 1384489))) (node (node (lf 92918464454789) (lf 12282405043) (lf 14967070875) (lf 3522841)) (node (lf 12147990677) (lf 9298023808194401697964) (lf 15504023779) (lf 3178845)) (node (lf 1946361873) (lf 118210990497927) (lf 69826572574799) (lf 139649252048936)) (node (lf 1532077) (lf 53331750412361) (lf 16980599003) (lf 1532077)))) (node (node (node (lf 9463472261) (lf 1433647) (lf 132506252353737) (lf 1720444884831944766)) (node (lf 3154255887) (lf 1396149973036711958) (lf 16980353229) (lf 3424565)) (node (lf 118207768879239) (lf 140200551866551) (lf 9076870068535266394310) (lf 3457383)) (node (lf 125906229469349) (lf 8560226109437932765320) (lf 1657386792662171728) (lf 139654889193596))) (node (node (lf 9597689991) (lf 16040452239) (lf 14161584277) (lf 141304224686273)) (node (lf 82814444134824463330082835) (lf 12819325083) (lf 8523604055) (lf 3178821)) (node (lf 10268868744) (lf 55530505183301) (lf 1080992019110232232) (lf 3252619)) (node (lf 56628540137479) (lf 7315497029) (lf 811059) (lf 56628540137479))) (node (node (lf 40134925950981) (lf 106114751766697) (lf 1108007568553951382) (lf 3449251)) (node (lf 99516071190675) (lf 106115557187741) (lf 1585320401457348688) (lf 3293515)) (node (lf 990895282651824268) (lf 47834058006599) (lf 139104396091565) (lf 3506559)) (node (lf 1333088032240467976) (lf 100949364644900102929432590) (lf 17114783927) (lf 1333088032240467976))) (node (node (lf 110512261111941) (lf 12282388627) (lf 68725718605853) (lf 3227943)) (node (lf 30238247673875) (lf 69823350956091) (lf 1603340847750594596) (lf 3375457)) (node (lf 6509797393) (lf 127007486173319) (lf 13503584176538181550126) (lf 139650191573046)) (node (lf 3288703013) (lf 62127843418185) (lf 2072701) (lf 3288703013))))) (node (node (node (node (lf 1204357) (lf 11879686309) (lf 123709085573321) (lf 14020088513050138345532)) (node (lf 6198790635083801870468) (lf 1387141674136125460) (lf 15101305051) (lf 3522857)) (node (lf 47830433718279) (lf 4228341815) (lf 1062977070778040516) (lf 3539297)) (node (lf 6510092305) (lf 1646665) (lf 140203907735727) (lf 1638472))) (node (node (lf 13221601413) (lf 7449468967) (lf 8855378520966094717072) (lf 9445881521099733975230)) (node (lf 113811198697607) (lf 855784546461073558) (lf 1826911) (lf 3408183)) (node (lf 963853893275631750) (lf 1441187619047702576) (lf 9076870067985174806694) (lf 3285391)) (node (lf 810742502202318980) (lf 745551) (lf 132507192107185) (lf 810742502202318980))) (node (node (lf 11208417415) (lf 62125695672361) (lf 120960373522580) (lf 1157564759124213952)) (node (lf 14161207443) (lf 68723570860061) (lf 140202833862863) (lf 3227975)) (node (lf 119859250954395) (lf 13758963909) (lf 62129722662957) (lf 3391869)) (node (lf 100616656707719) (lf 14027432077) (lf 2023635) (lf 100616656707719))) (node (node (lf 84122371432583) (lf 132504104607889) (lf 8255152219) (lf 3358995)) (node (lf 99516339658901) (lf 139101174472885) (lf 140752589668572) (lf 3408215)) (node (lf 794653) (lf 56630687883271) (lf 1080994217999302828) (lf 85772107743256)) (node (lf 792726454291169416) (lf 14966972615) (lf 8523849851) (lf 792726454291169416)))) (node (node (node (lf 1409359877) (lf 12684992677) (lf 123709085573265) (lf 1153060609606910140)) (node (lf 95117487743109) (lf 103366241173668) (lf 14832853149) (lf 3260715)) (node (lf 3691175943) (lf 69823216672815) (lf 1062977070777794724) (lf 3424613)) (node (lf 55528894308389) (lf 1477224663142154308) (lf 131407143362735) (lf 139653278580836))) (node (node (lf 7231862348606289805445) (lf 12819243183) (lf 6107586579) (lf 141304359002353)) (node (lf 792713258540826760) (lf 1107989974220062870) (lf 6510338135) (lf 3522871)) (node (lf 1677893641) (lf 106115624304816) (lf 132506789404873) (lf 3441009)) (node (lf 1368103) (lf 1794255) (lf 8892402629997261095088) (lf 1368103))) (node (node (lf 1122313) (lf 62126769446929) (lf 1540282755446358038) (lf 3227907)) (node (lf 29138736029715) (lf 68723839311901) (lf 1144037465621479638) (lf 3424585)) (node (lf 6241624093) (lf 13490495621) (lf 68726792429645) (lf 3506557)) (node (lf 127005875298439) (lf 15906611405) (lf 2056371) (lf 127005875298439))) (node (node (lf 110511187370119) (lf 3959857203) (lf 14832853147) (lf 3408153)) (node (lf 12147957909) (lf 139100905971885) (lf 1859683) (lf 3539287)) (node (lf 532497) (lf 127007486189767) (lf 69826572574823) (lf 117658213859356)) (node (lf 1044931881915941000) (lf 16040714383) (lf 8523833403) (lf 1044931881915941000)))) (node (node (node (lf 4630683653) (lf 15906349229) (lf 114912724066449) (lf 2089087)) (node (lf 112710479093893) (lf 103366241058964) (lf 139103322218701) (lf 3178801)) (node (lf 100615582834835) (lf 106115691372719) (lf 1612345298024710182) (lf 3359079)) (node (lf 10773348923201055662084) (lf 114912455614601) (lf 1144046262788145326) (lf 139654083887216))) (node (node (lf 2617434119) (lf 16040452263) (lf 14698602707) (lf 141304358904001)) (node (lf 936845489248239752) (lf 12819341499) (lf 6376087639) (lf 3473729)) (node (lf 10268885140) (lf 140750441922736) (lf 132506789388457) (lf 3539313)) (node (lf 56628540153895) (lf 6241787981) (lf 1007699) (lf 56628540153895))) (node (node (lf 40133315338245) (lf 132503030849705) (lf 135804653068439) (lf 3350935)) (node (lf 29139004465157) (lf 68723570745373) (lf 1843297) (lf 3162443)) (node (lf 990878240020267148) (lf 15369543813) (lf 132507057823949) (lf 3408255)) (node (lf 26940786663461) (lf 7449731143) (lf 1126035161941164210) (lf 26940786663461))) (node (node (lf 110510650499205) (lf 12550840499) (lf 9224371956933029675162) (lf 3227941)) (node (lf 12147925125) (lf 9298023808194401632412) (lf 1876069) (lf 3277149)) (node (lf 4362313753) (lf 127007083520135) (lf 69826572574767) (lf 1474612)) (node (lf 1532079) (lf 62127843434569) (lf 16980598971) (lf 1532079)))) (node (node (node (lf 10000343173) (lf 3288719399) (lf 123709085524113) (lf 1720444884026638398)) (node (lf 5301739535) (lf 1396146124410372118) (lf 14832738461) (lf 3473717)) (node (lf 118209782161559) (lf 140200551833775) (lf 9076870068535266394278) (lf 3506535)) (node (lf 125905424130181) (lf 1044945627757707400) (lf 1657386792662171696) (lf 125905424130181))) (node (node (lf 10134560903) (lf 1450033) (lf 14832672917) (lf 141304224555201)) (node (lf 10134659219) (lf 12550824091) (lf 123710025195735) (lf 3227973)) (node (lf 1269787) (lf 42336097181701) (lf 1080992018976014504) (lf 3449251)) (node (lf 10847144907794660253702) (lf 7315628109) (lf 679987) (lf 10847144907794660253702))) (node (node (lf 22541666230281) (lf 106114751766673) (lf 1108003719927611542) (lf 3482023)) (node (lf 10268876947) (lf 139101174472891) (lf 123710025212113) (lf 3342667)) (node (lf 6375858203) (lf 56630151028807) (lf 132507057627309) (lf 3539327)) (node (lf 1333091880732508168) (lf 14027448519) (lf 16577781975) (lf 1333091880732508168))) (node (node (lf 92919001391241) (lf 837769598330101906) (lf 68725987057741) (lf 3309863)) (node (lf 47830433718291) (lf 4362592311) (lf 1603336999258325028) (lf 3408225)) (node (lf 6510092317) (lf 127008023044231) (lf 140203907735783) (lf 131954281152576)) (node (lf 4094042157) (lf 62128917192781) (lf 68726792364093) (lf 4094042157))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaba3cfc3610899 0xaaa153c2a70b92 0x179c30e42af84ea 0x5523d1c3110f43) (w 0x7e23d2c20f0422 0x187218ac3150636 0x18e427647a78b6e 0x1c363a4870c8f53)) (q (w 0xf3404c47ab8e5a 0x176c26584588f5b 0x1ec63aa86e48f5f 0x1ed622987b38d96) (w 0xa7a3dbc3610722 0x1c7435685170b7a 0x1bac376865f0cc2 0x197e1b081b708a6))) (q (q (w 0x1e8a3dcc7550d49 0x1d243a347bb8966 0x147a3dfc6ff0f7b 0x186a3e0c5c90ba6) (w 0x173431147c38ade 0xac1ac47c58b8e 0x183422084430aaa 0x5223e3c4330bea)) (q (w 0x1f260ab815d0576 0x1ab430e85b90539 0x1bb432e86610eb2 0x9243b947cb8dd2) (w 0x926033806d0eca 0x110a3e6c5bf089d 0x1f4630687cf8b9a 0x44c3e9c26d0539)))) (q (q (q (w 0x1f5e2f9860c8fab 0x1d4a3ecc5db08b9 0x1f763a287db8eaa 0x179c25e86050c3a) (w 0x116c2e384608fbf 0x1186261836d08b7 0x3dc3f0c34f0889 0x1f963de872c8fc7)) (q (w 0xa1a3f3c59d0c02 0x170c30647e981a6 0x1fb627885128fd7 0x1fbe2f986330c21) (w 0x1ad23f8c0ef0885 0x1d0c36c47f38e92 0x1fd63aa86fc8db3 0x1a723fbc63909cd))) (q (q (w 0x18cc3c0469d8e7e 0x1baa3fcc7990f36 0x1a623fdc71d0e66 0x1fd437247fd8f72) (w 0x1c0e38287028dcb 0x117a3f9c7f30d35 0x16dc30c47f586e6 0x1102400c44d0fff)) (q (w 0x17cc3074803868e 0x201e180861c900b 0x1db2404c7550e89 0x9740fc476d81de) (w 0x20361a384489017 0x13b2407c6a50535 0x1d543954811883a 0x20562aa86149027))))) (q (q (q (q (w 0x1b7240bc7490e59 0x7c41d486910df6 0x38c13c82909033 0xf641ed88009037) (w 0xf6e1ba800a87b3 0x1a4e0f886570d25 0xaaa400c4310885 0x1e9c226481d8bba)) (q (w 0x20862de84fe903f 0x7e2411c2f10c21 0x3a43b648258bee 0x209e25084428edb) (w 0xe82414c2750521 0x7e2415c39f0782 0x1d2434d482d840e 0x128c2ad8614905f))) (q (q (w 0x20c617882908947 0x185218ec31d03f1 0x1d5438b48338a82 0x187241bc70b106b) (w 0x175415648398bda 0x1a440f8483b8b8e 0x1d4e40987528d23 0x11da409c61f0b46)) (q (w 0x113a0a1c43b0286 0x9d4418443b8f4e 0x20c6176833888ef 0x1d2a34ec69d0e95) (w 0x1a74302483d8e7e 0x21062408604907f 0x4ea406c49f1019 0x11e430248438102)))) (q (q (q (w 0x211e218845c908b 0xa6a424c7dd0c05 0x1d24341484b8602 0x39409e484d8d36) (w 0x21461a6850a909f 0x15ec1d486d90e49 0x1d64376881e8db3 0x1aa4356865d0cc2)) (q (w 0x197618084ad0536 0x1d64330c73f0dd1 0x201c40fc44d0dd3 0x12b432e85b90b7e) (w 0x201e39f86ce8cbb 0x1aa2429c5f30c45 0xa6c354c7590e7e 0x1cf432748558c3a))) (q (q (w 0x15a242bc0030d1a 0x2166283850b0426 0x216e32d87470c09 0xa1242ec7bf0c09) (w 0x1cf436d485f84da 0x218e2da84fc90c3 0xa6a432c4ad0899 0xbcc0fc486784da)) (q (w 0x63c27f42e185c2 0x195632b865485e7 0x137232bc27b0bad 0x1eec259875d0e06) (w 0x21ae38286ec90d3 0x63c0ed486d8d5a 0x21c613d81f890df 0x2152439c5e70c09)))))) (q (q (q (q (q (w 0x21562f384b30622 0xec243ac3130665 0x16cc2d683df0abe 0x16cc10685aa8abf) (w 0x21e62fd81f890ef 0x180a43dc86d053d 0x1c14369487d8a96 0x19d633186748da7)) (q (w 0x193e328864f0005 0xcc2328c665101d 0x15aa332c235045a 0x203e2d685b3078a) (w 0x21fe0e688710555 0x1a1a440c275051d 0x198c35746878cc6 0x198e33186a28d5f))) (q (q (w 0xe3a42bc85703e1 0x1a340f848838802 0xa6e2de829a8d1b 0x7e236dc6db0751) (w 0x1ccc398488585b6 0x1a6c3a4866e8e63 0x22261078290910f 0x9fa368c7330da1)) (q (w 0x2340ae40c98192 0x222e08082a084ff 0x192632586490005 0x1142325c7330d09) (w 0xbfc150468590f6 0x223e2f98624911b 0xa7a448c8870511 0x11e4221489384da)))) (q (q (q (w 0xd5c2854895819a 0x226618887de912f 0x77244dc5bf08a1 0x16e4302489d831e) (w 0x1a6c3a38287113f 0xd5c224465b8cb6 0x2286032889c8d37 0x2d405783c70849)) (q (w 0x22963aa86809147 0x10d441346a58d4a 0x22a62a18600914f 0x22ae2a582d30c05) (w 0x1372456c3fb09b9 0xaec17a46e58dca 0xbd6042813c8577 0x21b6151886d08a1))) (q (q (w 0x167a442c2e31109 0x90c457c6190ea6 0x1ff414348b18aee 0x22ce19d84488ffb) (w 0x187245ac4310889 0x13f245bc4bd060a 0x22ee14488b98b7a 0x1aec39f86a30e1e)) (q (w 0x16b2351c7510e96 0x77a45ec5b3078a 0x16ec28948bf80ca 0x96444248c188a2) (w 0xc52461c3370666 0x2316199833904be 0x183c2e78207051d 0x10141c948c7841a))))) (q (q (q (q (w 0x232e2b786189193 0x572466c73f0eb1 0x16340fc48cf8122 0x8cc104826891a3) (w 0x1c3a469c3370666 0x130c22c483d907a 0x10dc25f845891ab 0x48421c845e91af)) (q (w 0x10c422f48d98bc6 0x2376090800a91b7 0x237e16e82e903f1 0x145430188090e2d) (w 0xa3a404c4f10a86 0x23860fa82770352 0x572471c3e90b2d 0x16ec28b48e58422))) (q (q (w 0x1cbe39f872e91cf 0x4ea474c72b0b45 0x15bc40448eb8082 0x8414948098bce) (w 0x1e8a476c0eb027a 0x1eac2cf48ef897a 0x1c1438f851691e3 0x237a376c6ed0b7a)) (q (w 0x23ce19b8339062e 0x96c0fc88df10e9 0x21b243ac8f304c2 0xa4a376c4510dda) (w 0x104c276486d81de 0x1c3a24bc49711eb 0x233438d470f8e7e 0x1c76399871c919b)))) (q (q (q (w 0x13aa47bc40d09d5 0x139a47cc40d0986 0x1c5a47dc4bf0916 0x1ec4274717914a) (w 0x23f62a18602914b 0xaa247fc35b0a4d 0x146e18c86250a36 0x4da388c7330e21)) (q (w 0x1112480c13b003e 0x3b409e89038046 0x241e0118448920b 0x1b3a484c0e7052d) (w 0x8b419b46cf8e5e 0xc5c13081f88e5f 0x242e19983390626 0x1842486c1cd0551))) (q (q (w 0x7e2487c63f0926 0x124c30a49118626 0x177418c82a89227 0x23ae02388ea922b) (w 0x8d4152804703a1 0x20b6117882c854b 0x20b248bc0430a45 0xce4148829704ee)) (q (w 0x24660778444905b 0x246e30087e50b49 0x176429385cb0c49 0x247e2028394923b) (w 0x2462490c5d30525 0x195400149238862 0x249625f845a8cab 0xe5248dc5e71235))))))) (q (q (q (q (q (q (w 0x96c442492780c6 0xc5c39782a89253 0x24ae0e782ac8e5f 0xce419b83171109) (w 0x1bb61b086ec925b 0xc82497c3610a31 0xc143ef4321856e 0xc7618f831c9263)) (q (w 0x9d415782350559 0x168c36783929267 0x145249ac4050ade 0x1784486493789e2) (w 0xabc4998320921b 0xc861bb83a0855f 0x4a2444c8890525 0xa9a499c007000a))) (q (q (w 0x167a49cc1af05f6 0x1ae23a3c747102e 0x8b415346b98d76 0x1aee012815c845b) (w 0x205e1b084f10a2d 0x113a49dc5e50c25 0xabc14846e98dd2 0x21e431242af84ea)) (q (w 0x11141a681a8927b 0x14bc1d0493f8526 0x1cfc38d4941883a 0x1cfe24984428e37) (w 0x250e17582df03f1 0x25160f981f705f1 0x14724a3c5cf0c49 0x8b419b494989ea)))) (q (q (q (w 0x1ecc1c9422d862e 0x24162e389049297 0x2502424c8490f41 0x179c45b494186ee) (w 0x189c2c38878916f 0xbec313494d8c56 0x253e2dc85e5053a 0x21861d488610d7d)) (q (w 0x24a649689291215 0x20b6173882d0665 0x18a631485c30c55 0x18ae13a82790251) (w 0x1eb2496c4bd0f41 0xafc06447ad804e 0xafe089888c8193 0x21fa177c2ef118d))) (q (q (w 0x12e41ec487f8bc2 0x146e2ee851a87b3 0xa329c6530005 0x196400d40038c9a) (w 0x193633380bc8037 0x7c205ec6690179 0x1a2c0f846598d12 0x7c634781f08ccf)) (q (w 0xea2115c6950455 0x1b741d446698dae 0xea636f83a88d13 0xf72345c6e107b9) (w 0x1bc423443dd8dc6 0x11a637984688d1f 0x1702279c70909e5 0x1cec2e046958e72))))) (q (q (q (q (w 0x19363aa864c8b83 0x6a345c7550d15 0x1d24347401b8e92 0x1a563a486948d1f) (w 0x19ca1eec73307b9 0x1c1405e46738e0a 0x11a63828468817b 0x19a232cc7410cb1)) (q (w 0x1d0c00146698e82 0x199e3a186668007 0x19f233bc73d0ced 0x1cf435f467d8e7a) (w 0x1b1e39e86c68d7f 0x7c2279c73d09e5 0x1bec36041f18e4e 0x194e37d86528d83))) (q (q (w 0xa9a344c6fb0d11 0xeb43e346d790fe 0x1b7e0c788ba8dbb 0x1402370c5410a19) (w 0x208414246e3831e 0x131c1d846f1831e 0x1bee03789408de7 0x112421a834f0015)) (q (w 0x215a382c4930886 0xa1c0c6827104de 0xd341d14709851a 0x1bc2393c41d0a6a) (w 0x2a378c82f0e1a 0xa12399c11b022e 0x1d2c331870f1172 0x63c2a186030ea2)))) (q (q (q (w 0xbfc089829c8e73 0x1d7c357829c8e77 0x9b418888ef0e7b 0x130437947418226) (w 0x159c10b86108de7 0x11241e585cd0e87 0x1d2624987d10886 0x6743aac2790525)) (q (w 0x1f4618e881c8f8f 0x14ee20e853b0741 0x114c21683630c9d 0x12dc3444821889e) (w 0x9b439d487f8976 0x1d0e3a1860c911b 0x1fc445cc4350015 0x11041e587429177))) (q (q (w 0x9b43fe87d4918f 0x1a7c38884fc9283 0x63c39c82850b6a 0xc6c19b49518a86) (w 0x96412f891092a7 0xcda488c3390666 0x250c12c8955862e 0x16e44a849579222)) (q (w 0xa414747398e72 0x7e4470827712a3 0xce419982ef045e 0x16d430042ef905a) (w 0x20b638687bd09fa 0x2092470c4010729 0x209630a8611041a 0xbba4acc5f30c4d)))))) (q (q (q (q (q (w 0x84c0d442ef85ce 0x173c14782910052 0x7e24adc6150c22 0x193a4aec25f04b2) (w 0xffc1d440fd81fa 0x173c30943f987f2 0x257e0db893687ff 0x159a4b0c95d0ec9)) (q (w 0x13241d843cf879e 0xf361e6809a92c7 0x187a4b2c0f50885 0xe6a4b3c3110966) (w 0xdb43d7496986e2 0x25b624e880292d7 0x25be278856f0a25 0x2da4b8c1b5053d))) (q (q (w 0x25624b9c08d00ee 0xc2c30e49758c66 0x3f608280fc8617 0x13ea082c1010539) (w 0x179c47e49778a86 0x25ee218896492f3 0xb1c4bec5eb0c09 0x237609188dc92ff)) (q (w 0x260611082230c35 0x1a5a4c1c6331009 0x94e12989858cb2 0x1b0e1a186550d85) (w 0x261e110821f0541 0x24da01cc0390a2d 0xe24c4c223043e 0x15fc2d94039806e)))) (q (q (q (w 0x263617388809317 0x1dfe31786330efd 0x1dfc3c2863d0f2d 0x1e0c31b879c8eff) (w 0x14723bfc77f0f2a 0x10c4223478386e6 0x1e7603283928f2b 0x263e2a881ff0c05)) (q (w 0x2a4c8c3f50725 0x218c4c74993805a 0x540ee45518aa2 0x265621887f4931f) (w 0x154a4cbc5ef0c35 0x147a2a9c6890e46 0x1172391c583039a 0x24fa4ccc5e311ba))) (q (q (w 0x1f8c13c80e31112 0xdd4091845e927f 0xd1c1cd499b8bc6 0x132401f83b1082a) (w 0x176c4b5845908be 0x25324cec3750862 0x24f24a6c637062a 0x18dc130825b062a)) (q (w 0xb9407a8828927b 0x267e24e83b09053 0xed4300883d09f5 0xf5c28b454f8a9e) (w 0x26860db84f112be 0x268e20484150761 0xd624d2c6a90f75 0x269e22184450792))))) (q (q (q (q (w 0x183a4d4c00701c6 0xf241d849ab8bee 0x1c824d6c443088a 0x194434049af8d5e) (w 0x26c61f4862c8ca3 0x96e130825b03f1 0xec2130c2e5052d 0x8c1cc49b386da)) (q (w 0x38c22249b58742 0x25464a88290936f 0xe6a11dc23b0b29 0x75c2cf4417882e) (w 0x26e639884fd126e 0x18624ddc4390015 0x24c0ae49bd8bce 0x156c24e87d6937f))) (q (q (w 0x27061f185968ab7 0xda24e1c3cb06b1 0x132422c43698076 0x15fc297851c938b) (w 0x27260618148938f 0x2cc05a801d0135 0x26e07d82a6803b 0x13aa4e5c0ed0279)) (q (w 0x179c3f349cd880e 0x179c45749cf8ade 0xf9c1c248af8ade 0x274e21f839a93a3) (w 0x18324eac4930891 0x96c4aa49d78aaa 0x276648582df1286 0x1f7a495c5e11255)))) (q (q (q (w 0x175448c49db88f2 0x4da476c8ed0046 0x15fc49e49dd823e 0xd8449a493d8bb2) (w 0x277e0218382926b 0x113a48bc041122d 0x169c4c149e18b6e 0x223c2c389430662)) (q (w 0x278e319888e8b4f 0x4f24ecc63d13b1 0x20ec22f49e580e6 0x1bc005483b823e) (w 0x27a61f3838293cf 0x144a4f5c45f08ba 0x187a1afc57106be 0x47409d49ed8ade))) (q (q (w 0x4dc01f813c93df 0x27ce011813c93e3 0x27d614988890351 0x1422473c8e70f3d) (w 0x14224fbc5590342 0x1cc09949f989ea 0xd8422949fb81ca 0x16344a3891493fb)) (q (w 0x11c0e94947839a 0xbb425087ee93ff 0x280e11f859e9403 0x281607f81070ca9) (w 0x281e36d83a91042 0x1a2a504c20d0661 0x1ec42ba835d07b2 0x1fec28943d98fb6)))))))) (q (q (q (q (q (q (q (w 0x25de27889768d17 0x16723fdc7fb0a2d 0x15bc46587538ea6 0x283621884409417) (w 0x24d2507c34d0881 0x18448f493580c2 0x1ec441a88c09423 0x284e36583929183)) (q (w 0x236a50ac8cd0c35 0x13c427e41238246 0x285e20e84ea91b7 0x175a50cc10908a1) (w 0xb2c39c4a1b89ea 0x11040158442943b 0x213e03c884e943f 0xa5c14882791325))) (q (q (w 0x28862c386289327 0x288e079834f0891 0x1472512c42309d1 0x17642c58a2786de) (w 0x17642bf86229453 0x25e04b87c89457 0x28b6261840709c9 0x1614517c4c70c51)) (q (w 0x28ce2ef845e9463 0x185251ac213034d 0x162c2934a3785da 0x1fd62ef87f49473) (w 0x111251dc2ed0c21 0xbac3074a3d869a 0xa1a51fc5630be6 0xf9c22f4a418cc6)))) (q (q (q (w 0x9b40824a4388ba 0x110c1e48444820b 0x1a7c38884fe8793 0x291e1bc87ae948b) (w 0x412524c49509cd 0x124422441058622 0x293621884589497 0x293e22c804908b9)) (q (w 0x117a1bdc37b08b5 0x1eac2ce4a51808e 0x8ec31347ab89f6 0x1abc425423b8c46) (w 0x9b4143484b8e42 0x2956074882694a7 0x10241d14a578862 0x296e31f84e694b3))) (q (q (w 0x13a252ec4950885 0xb940ac4a5f892a 0x298e1a6844894c3 0x37413c84390195) (w 0x10d42214a658232 0x26ae2aa89aa94cf 0x15a21bdc11d06f5 0x10d451e4a698432)) (q (w 0x29b6027813494d7 0x29be1f083e30c51 0x1104538c5cd0c19 0xe6a539c3c1078a) (w 0xb3443e4a7580f6 0x29de180829c90fb 0x293a53cc2170ad1 0xf0c5394a7b886e))))) (q (q (q (q (w 0x29f612585a294e7 0x29fe37586d1071d 0xa72540c4390fe9 0x3a44004a8381f6) (w 0x19760db865c950b 0xe62543c4090b65 0xdb42048535069a 0x200607788009513)) (q (w 0x4e2545c43708b9 0x47c4234a8d81da 0x174428348478bc6 0x142c51a8506951f) (w 0x37c5354a358ba2 0x2a46037813a94d7 0xa9a549c63b1029 0x124c2204a958632))) (q (q (w 0x124c31887d6952f 0x104021883a9533 0x201241dc13b0bc6 0x1dc1cd4a099412) (w 0x2a6e3e6829e80ef 0x116c22e837f1375 0x95440549bb8bbe 0x2a762f082a89017)) (q (w 0x265254fc5d90a39 0x178432b49958bbe 0x15fc2ec85248caf 0xc2418788189543) (w 0x83c01681a69547 0x18f430a4aa58a0e 0x104c1d84aa785da 0xa72203c4070827)))) (q (q (q (w 0x1ec43dc81090f9a 0x176c21b89c49553 0x179c16a8840938b 0x200e24888029083) (w 0x19dc08a8971032d 0x19de348868d0ca6 0xdaa4b8c5cf0e5d 0x150c27e43d587aa)) (q (w 0x1ffe3ff844e9557 0xa4a556c4931001 0x17644474aaf8baa 0x13d43c14ab18afe) (w 0x179c25686188f07 0x24fe21a893e9567 0x203e31b857f101d 0x141a543c585150d))) (q (q (w 0x9ec1544ab5878a 0x20ce1608832956f 0x22ca55cc5cd088d 0x161c4a148b3819a) (w 0x2aee1f084ec8b0f 0x2af62ee831913c5 0x2a0255fc20d0acd 0x108c2754a818232)) (q (w 0x128e17684a29583 0x29a2466c8cd1195 0x18cc51f4a6987a2 0x2ac63178ab0947f) (w 0x48a251c63d0945 0x123436e41238bc6 0x153e1db854e8dbb 0x251a561c02b13e5)))))) (q (q (q (q (q (w 0x18fc4ab49478bc2 0x15460fe855092af 0x169a1ecc4b907b1 0xebc26945a78c66) (w 0x171429244cf899e 0x10d44d444d38a42 0xc7e18f89468a43 0x1d921ecc3f707b1)) (q (w 0x2a041c7730106 0xbca292c77300e2 0x1f3c41142f389e2 0x215a411c4a101ea) (w 0x88415980bb0072 0xa7c0ed8289050a 0x1abc343866310ce 0xa1242bc1b704da))) (q (q (w 0x198c42b81db03fe 0x215e0db826d0d0e 0x2624114865103b5 0x194a328c95f036e) (w 0xa7c00b80390176 0x1c343dc828909fe 0x9b43418681105e 0xe60db818f09e2)) (q (w 0x198c42b800f0511 0xef41a140bb84da 0x13fc27e80130716 0xe40ee80bb0e2a) (w 0x6dc28b86910d82 0x63c136865109e2 0x17c421785c08073 0x1b6c35f8342885f)))) (q (q (q (w 0x1b0a2f8c3bd0b83 0x80401c85f1085e 0x13fc27e838b077a 0x76c4d080bb0e2a) (w 0x6dc28b81dd006a 0x18c442940bb89e2 0x1ee43d88a9a8717 0x17c65228288885f)) (q (w 0xd6214dc29b0a29 0x144a281c02d0a06 0x424098465186c2 0x8ce11989c08d87) (w 0x13ea42bc0ff089d 0x251e2dd833d0a8a 0x10ea075c0eb13c9 0x262608984bd0622))) (q (q (w 0x273a431c86311f9 0x5c43b049a18a86 0x234429349a982ce 0x2aec27349c18bb2) (w 0x291638686de93cb 0x1f1e07187c70a41 0x2a6e01f804308b5 0x13f41de85471031)) (q (w 0xdcc46b43bd89fe 0xd3c03b48d78bbe 0x17b425a861880ef 0x40c25b844e8bdb) (w 0x12d425c88188c33 0x106c20783b09577 0x1d0c2b1860c958b 0x206419e84fa958f))))) (q (q (q (q (w 0x36c072800a9593 0x2b3639982ac9597 0x6fe329867f037d 0x1e0a33fc46b09a1) (w 0x81c2d747838a56 0x194c33c42078426 0x10042d14197832e 0x2c036813a8427)) (q (w 0xce233cc84f0e66 0x63c144484f91be 0x278a568c26d159f 0x85c0ae45878b0e) (w 0x47c1554ad38432 0x121256ac5d50b8e 0x65a334c6690dea 0x561428287002a))) (q (q (w 0x1cc4ae808f015d 0x2b5e18e862c832f 0x2b661a780ed0891 0x2b6e13681090539) (w 0x2b7625e8103089d 0x78256fc5290a3d 0x2fc09e4ae1831e 0x6dc4334ae38276)) (q (w 0x222e0db888a95cb 0x20623e1c5e70f85 0x81401c4ae78a96 0x9b457282850612) (w 0x1a0441a87b9105e 0x63c341870d09fa 0x27fc1554ae989e2 0xd841c749ff8552)))) (q (q (q (w 0x784426828495d7 0x1892576c18f04da 0x4242174aef8bb2 0x2bce2a1859e95e3) (w 0x1a5257ac1890a11 0xd5c2864af789e6 0x436086844e95f3 0x2a4f1c5d913c5)) (q (w 0x2b2c09a40db81b6 0x2bf613a886c95f7 0x287a57fc431152d 0x2c0e2498b018862) (w 0x80e101820509f9 0x1ec43ed87a70f3d 0x1fce3f98326960b 0xa9a473c36111cd))) (q (q (w 0x17241474b07823e 0x117c4ef81349613 0x26e17d809a93bf 0x239a528c04b14a1) (w 0x1ca2473c7b1106a 0x15cc40c4b0b8d26 0x236c41b80388ae7 0x1ce416982c5031e)) (q (w 0x17542214b0d8a86 0x75c28a4b0f8522 0x75e386871b11b6 0x1d3441a870f1371) (w 0x26e627887450e96 0x1004588c4ad09b9 0x2c5607481369627 0x1f2c39ec7cd0e79))))))) (q (q (q (q (q (q (w 0x207e40f88ca962f 0x194258cc3fd0b49 0x207c3ac85bb0e36 0x19461b0856f1196) (w 0x1f0a40fc18f0509 0x63c5554b1b8d52 0x9bc1424aab89e2 0x2c7e06a8342963b)) (q (w 0xd8421584b50899 0x2c8e03283949643 0x193a592c41f09c9 0xc9a593c68d036a) (w 0xb143014b298496 0x2cae40c85eb8bd6 0x232a596c5770d19 0xbf43484b2f8bce))) (q (q (w 0x3cc34d42fd8606 0x2cc621185b08607 0x232c599c5b50a29 0x18c1c94b358ade) (w 0x2ce604080b4966f 0x36259dc2290b45 0x169206cc6490cd6 0x100426e4205840a)) (q (w 0x14408381308c93 0x78410f81c08cd7 0x17c0f041c183ba 0x2cf601d81dc80bf) (w 0x256e173863f12b5 0x1ac259fc1af0a45 0xea216cc2d903e2 0x39c23b46b186ba)))) (q (q (q (w 0x11de18c82aa81cf 0x24e659a893913d9 0x2d06189831703f1 0x3c4c74b438556) (w 0x2a862978aa0931f 0x1872185c5ef0615 0x1682159c5ef0566 0x168612181df044e)) (q (w 0x14a42bf84f5153d 0x11de2ee8476953f 0x2d1612382430d19 0x2d1e2aa85350a1d) (w 0x2cf258ec2c51639 0xcc0ee4035806a 0xce01a8451006e 0xd62ee831912e9))) (q (q (w 0xde0c582d10519 0x2b7a4bac57f15dd 0x2b7e2ec84f50afe 0x2d262ee83190c4d) (w 0x2d2e1b180550721 0x2f228cc1b70a31 0x141a05ec1410216 0x16920a0c4f50a52)) (q (w 0x2d362ce857d0486 0x1692494c6411251 0x2b4c2b34b4f8496 0xf460ae861307a2) (w 0xc52309c5cb0c45 0x2d46199833904ba 0x2d4e18a880b066d 0xce419983131015))))) (q (q (q (q (w 0x250c40589548627 0x182216fc31305be 0x16e4142480b8596 0x2d562b6862892ab) (w 0x562280c5430a01 0xba45a94b578186 0xb7631c8b5105ba 0x1332189c2ed0625)) (q (w 0x223e4ac888f07d6 0xc4a347c5e90d1d 0x15dc30d43138c7e 0x2d4e320887496a3) (w 0xe3a5acc5770b3d 0x238c28f4b5b876e 0x3c00b88e091c7 0x22245a182ae802f))) (q (q (w 0x1d7459a4b5d84ea 0x2d7e375886b0e3a 0xec25b0c7e511f9 0x1fec50c4b638836) (w 0x286621184ec8ff7 0x284a5b2c0410015 0x24225b3c3d906ba 0x158c0fc490985e2)) (q (w 0xf1426a84e296d3 0x1d0c30683ab075a 0x26064c08b5889c7 0x2b9a5acc1fd0b3d) (w 0x201c48f4ae78a92 0x122c24c83b0923f 0xef62da83bc8917 0x252a5b5c2270c35)))) (q (q (q (w 0x17641c5405380a6 0xf7c1c2438b8b16 0x134a1cfc39f0746 0xd844b74b6d8ada) (w 0x24de50a893696df 0x1e7a50ac18911b5 0x1a2a372c4010dca 0x19441b0879f0b6a)) (q (w 0x2dc620c84ec8d17 0xec25b9c1690ec9 0xd6c5b64b758982 0x2dde367859c96db) (w 0x13be2b684ef0a3d 0x1fe431f84ad0f15 0x214a5bcc5fd0f02 0xd43cd48538b16))) (q (q (w 0x1a2e2b7868a96f7 0x12b408986e912cd 0x259e41a80ba8dd3 0x209243dc87b089d) (w 0xd8c342422f845e 0x1a1c4b34b7d836a 0x63c27e87150e16 0xc524b3c26d09e2)) (q (w 0x2dfe3138a3f947e 0x25622b3c4970acd 0x25662f9862507d6 0x7040f0867d1689) (w 0xaa433289fe9703 0x198c01b870893ff 0xa3441986de806f 0x165611b85949067)))))) (q (q (q (q (q (w 0xc525c1c58109a5 0x221c0984b858aba 0x2ac45c28804910f 0x15dc2ba83bc900b) (w 0xef6185861f0c3a 0xd461a881a50a15 0x2cd24f1c58d13c5 0x148a558c8350fb6)) (q (w 0xc544f148e391c6 0x96a4f1c94305d6 0xdbc5c149ab9356 0x2e0e2ae81f8966b) (w 0x279a5c2c52f0f0d 0x160451349e780f6 0x2e1e0d78b6c944f 0x236a4fcc52913f1))) (q (q (w 0x1b9c01948f191e2 0x17dc5b440338d06 0x2b9435489ec96d3 0x2e261e2874293db) (w 0xb843088b690c29 0x2e265c4860c96d3 0xfdc1ec857511d1 0x15ce2b8857291d3)) (q (w 0x9fa5c5c18b0509 0x1fcc143427f81ca 0x2a3f9c26d0602 0x4545be4b8d80ce) (w 0xf3601383cc96fb 0x2cd23c1c5df0f05 0x17843914b358a5e 0x289e2978a268e47)))) (q (q (q (w 0x2b5a30cc42b0c31 0x10b405e4ad78bba 0x2d9e1fb8b66817b 0x2c3a05dc18f0175) (w 0xbc617880f50942 0x2e0a361c0650d85 0x17de30886150bee 0x122427142e185c2)) (q (w 0x192c05d44e38bea 0x2afc19c4b0f906a 0x1aa43ea4abf8c1e 0x145e4d785169707) (w 0x15f2429c5d910a5 0x274c09e457d9616 0x1fec2de868493a7 0x6dc37647fb8212))) (q (q (w 0x13d455289f88ddb 0x2c2e2498810954b 0x63c417870d1065 0x2e3e0b5876a9067) (w 0x1d0a522c82f1489 0x2a945494b918bea 0x229a552c5290aaa 0xc644ac48a781c2)) (q (w 0x28de2508a369727 0x1b5a3f7c9e30fdd 0xa42244b959682 0x2e661ab8897172f) (w 0x2c2a5cdc16d0ed5 0x20cc3c64b0b8c7e 0xcd412c8824973b 0x19bc0818130904b))))) (q (q (q (q (w 0x1e343c380651066 0x1dcc3bb8aa51616 0x1d92419c63f0926 0x124c2768169083e) (w 0x1e043c58aa58c7e 0xe542cd86e29617 0xc34f83410e22 0x3fc137867b0512)) (q (w 0x4c40f08b810382 0x19bc34186cd0cd6 0x1943c68b9d031e 0x2da418b88248007) (w 0x5843b2877105da 0x1dec288800302d2 0x1e043c5863f0926 0x20cc3c98b0b0f0e))) (q (q (w 0x1dcc3c08b9b0f16 0xe5c787770ed6 0x70207fc1cd03f1 0x3cc0ae459b831a) (w 0x14ac428466b811a 0x8bc19c467b89ea 0x12344cf422f8666 0x20ce0b587808e23)) (q (w 0x17342fa896d0761 0x267e1fe859c92db 0x1dc25b4c16d0f15 0x2da41898b8182c2) (w 0xe00188330ef6 0x17b41d48545133d 0xb0c16886908627 0x10ac4a386da8587)))) (q (q (q (w 0xd62168c44f1042 0x9bc14343598782 0x149c2e98a9c84df 0x1e9c1ad856d05f6) (w 0x1f6c22784530ffe 0x11324cfc5e10f62 0x187c3d3856d11fe 0xe001876a91ff)) (q (w 0x2a5c3cb870ffd 0x1d7c30e4b9d81c2 0x2b6c25e8b9f8d5e 0x209430882fb0bca) (w 0x2e025d0c4930c7e 0x1843b28ba105da 0x26225d0c1090262 0x19b45d1c7b10fb6))) (q (q (w 0x2c2c3c34ba19742 0x2da419284d71742 0x2e960bc878a9743 0x28043f787710926) (w 0xc4198ba10f36 0x256438840038eee 0xe001876a9743 0xec25d3c43309a9)) (q (w 0x17344134ba986a6 0x1dc417684a10c22 0x20cc00180d3019a 0xc31f8b688007) (w 0x209e3bb80039066 0x62e0c7818b0ced 0x19de176863f045d 0x62a5d5c4331751))))))))) (q (q (q (q (q (q (q (q (w 0x5cc3c0418b84da 0xeac1d684cc975b 0x2ec6215844e975f 0x15345964bb3896a) (w 0x2d141fe85a50b46 0x444410454d8db6 0x10b40864b2d8c9e 0x209e413876a821b)) (q (w 0x3a45dac1650ee1 0x13925dcc827176f 0x149c1f98ba907d6 0x245c02183950a7e) (w 0x46c0e78135009e 0x112419d83870bc2 0x2ef601387c89777 0x10142b6873514f9))) (q (q (w 0x2eec3b285270da6 0x4d40e780670086 0x1784399800b0ee6 0x1dc45de86790ba2) (w 0x112422184350866 0x1e2c0b287930926 0x13233ccbb9104e 0x73c29383b107de)) (q (w 0xddc1a3806f0236 0x174421987870e0a 0x2ee42f0873f13aa 0x1363c588270cf2) (w 0x18fc1168943045d 0x3b439984930f02 0x1e12026c827009a 0x8be2538a5b097a)))) (q (q (q (w 0x275409b89f30e65 0x1363c58827009a 0x26221a3c26d1481 0xb241a386ef0ebe) (w 0x3a43cd877b0ee2 0x209c0268137019a 0x28605080ae868f 0xc4430882c11281)) (q (w 0x279453983b10bea 0x1e043bd863f09da 0x13433cc0cd0f36 0x209c09b83470926) (w 0x21ac22743478eee 0x1dec44686ad097a 0x2edc39f84290f36 0xd1c07d8827009a))) (q (q (w 0x19e624986788f0b 0x1e6c3bd83110f95 0x1cfc214822f089e 0x124c02687850cf2) (w 0x1e2c3bb834701f6 0x1b7420c83b0809b 0x124c40884ed13ca 0x136026822f8c76)) (q (w 0xd1e37888b30519 0x34606880d70ca5 0xa32026c04d0f15 0x13c06681e1109a) (w 0x4d220cc13b026e 0xc43844679808e 0x34606882c28de3 0x169a161c26d103d))))) (q (q (q (q (w 0x2e4a2d3c5dd0632 0x2a3c51e47858bba 0x22ce2aa834d0a6a 0x2ebc447848d0e85) (w 0x17cc2ee80350632 0x1d0e0b38770806b 0x10cc220488f9402 0x5e43b84989891a)) (q (w 0x27ce0db842e82f3 0x1c7456780d70175 0x1a9c355882f0c96 0x278c4024a4184da) (w 0x278e1328330900b 0x1d0a547c1610ed5 0x268c1f84b9385da 0x270c2c480a706e2))) (q (q (w 0x110450f83b10016 0x184440a85cd0bea 0x128c55388a705c2 0x252c22940a78942) (w 0x2e4c053874285c3 0x29e26b844b099e 0x1d0a251c11313e5 0x1843c344cf9046)) (q (w 0x7d419145898eca 0xc542c3432383e6 0x15841d8458785d6 0x198c4c78ace902b) (w 0x259c46d87150d0e 0x208e0db826d031e 0x94a432c5bf10c9 0x1c5c44e4253843e)))) (q (q (q (w 0x128451d4717902e 0xa7c2dd8516914f 0x1fec2df85178d0a 0x1fee4d7895e8d0b) (w 0x28aa4a5c33b0dc5 0x6dc40b495f8982 0x6441a084fe902f 0x13fe4a185f68323)) (q (w 0x296a2fbc1090d09 0x2a642b0849316ea 0x6dc1b085f68ac3 0x138c53983b08d0b) (w 0x282271c49309da 0x2e22050c00b00ce 0x17cc24987a90ac2 0x259e05f80f88ac3))) (q (q (w 0x138e24989e509c5 0x2823fec7fd15b5 0x250c1e680df04b2 0x2b1c4538443143e) (w 0x17d421989890c22 0x13b453984270762 0xf3624989e50143 0x1b0a4c7ca8f0ee1)) (q (w 0x29c454b48919122 0x27ce2498ba9102a 0xe2a50ac70d1429 0x1cf421d438b898e) (w 0x10ee18881130f96 0x1cf605982150039 0x1f2e5a08259066d 0x194632885b70d15)))))) (q (q (q (q (q (w 0x10ea345c1cf1539 0x42c596443b897a 0x12841e84a2b9042 0x143c27a853c87a3) (w 0xcec2a081890a1a 0x18c49385a503c2 0x17b2287c387049a 0xd43cb4a3b8ade)) (q (w 0xd7416847798ef2 0x5e00b80d885a3 0x1de62fe877f0ef1 0xe4c1c780130689) (w 0x35406786548eff 0x14e41a6839c8f2f 0xa0e14188da873b 0x13b23a4c0ef0e91))) (q (q (w 0x124c2f986311712 0xe8c021839894b7 0x27942b084e28087 0x215a271c4930c7e) (w 0xff443f4561885a 0x17e126805e90af 0x2be2168c2d108a5 0x208c3bb4a71834a)) (q (w 0x1e0254bc78d0f22 0x2a5c3b94a998c7a 0x207c11080d0952f 0x154572886f159e) (w 0x1dc435786870cc6 0x9b451b87210e2e 0x1ddc3c08817036e 0x1e1c3c687730f22)))) (q (q (q (w 0x1e4c5bc865080ab 0x17f43fc87870f22 0x150402a42219532 0x1de202ac221152e) (w 0x2d0400b8b050aba 0x207c15380d105f6 0x16fc21680fb159e 0x114c0d781b90366)) (q (w 0x1ec447386d30f3e 0x1c5438587130cc6 0x63c1b088db095e 0x1e443bb87810ef6) (w 0x112c3c5878d0ee6 0x29a00bc5410256 0x1e1438840a78b4e 0x1e4c328879b0fae))) (q (q (w 0x1dec00b84af014e 0x1543c587910f02 0x1dc200bc2210f0e 0x5cc3c5405582fe) (w 0x194200bc017014f 0x5c5cd40d1895a 0xe3453e40178f16 0x1c3439581e105e6)) (q (w 0x1c8438c88350d0e 0x63c2b7824b16de 0x1dcc3c0879b0f26 0x112c2718a5b0f1a) (w 0x1e1c3c88017045e 0x133c3c540178eee 0x5e43c541b3802e 0x2e6c073805482f3))))) (q (q (q (q (w 0x1e6c32e877b01cf 0x5c317878b0ee6 0x6e60d9822106c2 0x76c1c784f9169d) (w 0x20d434386d30e56 0x6dc40b87210e3e 0x39c3bd824b06c2 0x1e343b987930802)) (q (w 0x6cc11080170f16 0x39e3c387910372 0x256c41941b3845e 0x124c0d987490ed6) (w 0x24ea00bc01701ce 0xbf4193861b0582 0xfdc2a085470d12 0x29f42cf85ed07fa))) (q (q (w 0x1c7435c872b0eb6 0x15bc5b78721106a 0x1e043c9879b0496 0x1e1c3c687730f22) (w 0x5c31f863b0c62 0x1e6a00bc0e70926 0x20e41de40e7911e 0x6e60bb87808367)) (q (w 0x1dea0edc8330ed5 0x1dc2110c79b0876 0x15c00d417782ee 0x6541a080d70116) (w 0x17bc184861c8037 0x22e08f87f480af 0x1c8c28e855f03f1 0x2bbc2e585f90bf6)))) (q (q (q (w 0xc6431b857f127a 0x65603d8a8c81af 0x2a125c5811291 0x6c459342fd936a) (w 0xd0407e829e8683 0x3f613680cf01aa 0xe3618781bb126d 0xeb41d786dd084d)) (q (w 0x10745078b88871f 0x10cc24485f5071e 0xef624484e6871f 0x133e2ae82eb0c29) (w 0x2d22271c4bf0779 0x1f2c4a144f98982 0x184417584ed071e 0xe3e2fa84890c7e))) (q (q (w 0x18fc3b5822f0799 0xbbe16f82ee879b 0x183440882eb0acd 0x18fc24980170c22) (w 0x18fc16f82ef104e 0x6845a083328913 0x20522aec98d05ce 0x1224249860d13ca)) (q (w 0x250a244c63f071e 0x18fc2e785c30e5e 0x1d9411f89348abf 0x1e4c5a08825066a) (w 0x1dac3c8879b0f0e 0x157c30a8a930ac6 0x17cc2e68493141e 0x122431f855d104e))))))) (q (q (q (q (q (q (w 0x5c4f2896c8abb 0x157417788270926 0x5e31f82df0912 0x199415485c3121d) (w 0x2d0419889ab04d2 0x9d4173863f0342 0x256a0d0c957131a 0x270a0d0c1a10926)) (q (w 0x74c57f8913132a 0x2d0c15681f305d6 0x1c31f85e30242 0x1dba173c27d0012) (w 0x124c33b82ef82ea 0x5c17387690ec6 0xdb422c42e792ae 0x2c0c07c873e8913))) (q (q (w 0xbbc3b1455d8862 0x124c33b855d0ed2 0x68400b895705ce 0x266426189f28343) (w 0xe3c3c484311606 0x5e00b81a10c7e 0x5e00b863f05bd 0x149a0d0c4c30911)) (q (w 0x273207fc4f501fe 0x27941d842df8986 0xe3c31f84970926 0x5c09583cc85cf) (w 0x1744293401785ce 0xec2173c5df08b2 0x29cc21342ef87be 0x279425f8b63045e)))) (q (q (q (w 0x18fc24984ed09ce 0x138c24b83b0871f 0xe3e31f838f05be 0x116c22f847109a1) (w 0x152c2a18014879b 0x6f41b385f6802b 0x1d5c0eb8758837b 0x13c4597856f115e)) (q (w 0x12c56f41d78a86 0x1244220404b953e 0xb4c5c543679752 0x694490889688e3) (w 0x1346202850e8913 0x7e443c82b90a35 0xc7c19b83330412 0x9ec12d42b98632))) (q (q (w 0x138e46f8332863f 0x1ff2287c0bf024d 0x294417e451b84da 0x15761b985df1502) (w 0xc9a2afc6c70d19 0xeec5ad45638596 0x211c4f4845e8acf 0x169e21885e3023e)) (q (w 0x23022e1c49111e9 0x1f6c2b787c30136 0x18e426284ea8137 0x17b61ae84528b97) (w 0x9422f7c2d50e71 0xc244cb4615930a 0x14541b485128c3b 0x1a64587869e86d3))))) (q (q (q (q (w 0x1254224451384da 0x197618889ec8c77 0x15bc2f38b610b3d 0x121c27346658a86) (w 0x12544bd4689897e 0x4fe09f81588d8f 0x25521c4c38909f5 0x13ee45582d30326)) (q (w 0x2b4c286820f11c9 0x1c4e4c088188dbb 0x149c28e81c90a7d 0x1c5e2618a4e8a3b) (w 0x114238fc4bf149d 0x18c41de47218b6e 0xe6455a8858877b 0x1cbe3208a188e47))) (q (q (w 0x1a4a3a4c0ed0889 0xb1e16382d71302 0x8ae28a871b0455 0xb5e1e485030889) (w 0x20bc3de889f103d 0x14561bc824a8a07 0x22423b1c1b71125 0xb45cb476984da)) (q (w 0x1dbe1a68a34805b 0x2be05b83e5015d 0x28f23bcc25911bd 0xd8428b476f8ede) (w 0x1c84300479f836e 0x1f2e27885f08e43 0x2d0a3fac66310bd 0x124417747fd90e2)))) (q (q (q (w 0xbbe27384eb090e 0x117c23583e71751 0x20462ef84311376 0x127c24780af0761) (w 0x127c24783b0902f 0x177c1bc88d4904b 0x21662488b709073 0x21c606982d50519)) (q (w 0x5260ae846f0291 0xd02448c435136d 0xaec0ae4341858a 0xed41a2415782ae) (w 0x1f2e0c787ca8577 0x1d22449c4bf1515 0x123c221434f869e 0x18ee074863a8e93))) (q (q (w 0xa3244fc49509c9 0x22e20fec1ff03fa 0x27c409e84430046 0x169a457c4950c76) (w 0x117a2d3c11f1076 0xebc25248b98232 0xd4c52548d58756 0x23d61ef845a91cb)) (q (w 0x25e1d68499012d 0x22a211ec23d0151 0x243e2f387a30fba 0x4da312c8d30c49) (w 0x22ba469c14b0eda 0x184c29348af81d2 0x244e00280f88c27 0xa6e357871b0535)))))) (q (q (q (q (q (w 0x1fb23fdc7fb1115 0x1d2c41a870f0712 0x48a1c4c4f10e8a 0x217426e412386fe) (w 0x217653784ea8fdb 0x213a18fc31f0661 0xa6c3ac433192a6 0x1e8214dc61b0ebe)) (q (w 0x91c2d2461b962e 0x23cc3bc8910848f 0x1db60a5876c8ef3 0x30422e84730bad) (w 0x3142eb40bf817e 0x110c222846d1022 0x13d42ef8431017e 0x3062ef8514817f))) (q (q (w 0x3165d485570281 0xe0a05fc007017d 0x8f20a0c9c514f6 0x12c1c0423d87de) (w 0x1f143d74383953e 0x256222ec3e307be 0x2dfa236c5db147e 0x11b2239c6330bb6)) (q (w 0x26cc22d446d8c66 0x14ac11b85228a2b 0x165c2ef837309ea 0x1bc1cd42378b26) (w 0x30629480c08b27 0x13722adc62f0ab5 0x25321fac4b107ea 0xdfc51944b18bb6)))) (q (q (q (w 0x9f409082ac86ff 0x18f427f45978bc6 0x1c41b8839c89ff 0x99c3208b30873b) (w 0x18be07689028baf 0x2da3d7c0ed120d 0x190442c481184ce 0x260048912909f)) (q (w 0x1e5211dc5f90475 0x39404b479586ae 0xf9c4d84097800e 0x225c005488b8702) (w 0x24aa481c00b034a 0x1f4415749078236 0xcba157c2751112 0x1ef442247d18632))) (q (q (w 0x22265d48506908b 0x73c2f0837d1471 0x1104247800886fb 0x2a489c433088a) (w 0x180a490c0df01da 0xb3616683270402 0x8a63d082291379 0x24ae24384910761)) (q (w 0xef23c2c6330f09 0x7d40cb43bd8982 0x122607b8488832f 0x92a27cc5f909f1) (w 0x10dc38f424b8a52 0x10e621c88b8886f 0x201222ec4cb08b9 0x126c33b471f8c66))))) (q (q (q (q (w 0x35e2ee80d68cef 0x20ea07fc5e101fd 0x9b405d48058236 0x14762f0851c8177) (w 0x2ef241dca4313bd 0x754268402b8056 0x2c411880a889a3 0x2b4c0ab40b1816e)) (q (w 0x1eb40ab423194d2 0x18d42fc895e8f5b 0x24d618e8ab69173 0x13a21f8c40d07e1) (w 0x2d0415449378c72 0x25262f388a89277 0x56a3f4c2d50fd1 0x3c2f8415b8122))) (q (q (w 0x217c0ee85130026 0x13c413681b715d2 0x384533400f831e 0xe4c15d83908027) (w 0x22fc35282a08577 0x2b3c06a80ba8543 0x1c7432586a7105e 0x288a05dc29f0d56)) (q (w 0x121c5074391892a 0x25c413445138866 0xcdc19982090c4a 0x18dc4c546258632) (w 0x47408c800a8d4b 0x10cc24387f0917f 0x255608e8a9092a7 0x4f24abc2eb1411)))) (q (q (q (w 0x16ec0c8495981d2 0x256e1ae89908323 0x1ee43d8889b0539 0xd561aa84489137) (w 0x257e1ba808115f5 0x174451a802110a1 0x1bfc2db885a90a3 0x25c623a862c90b7)) (q (w 0x195a27cc63909f1 0x2cda32bc1f910f2 0xee4300497b8806 0x114a1dcc47f09ba) (w 0x1de431249858206 0x91a16ec63905ba 0xebc11d42478a96 0x168c10086148477))) (q (q (w 0x131c47b42018b3a 0x23de26087f68c4b 0xec2442c8850eed 0x27da21bc4370e2e) (w 0x189a38bc4f50a52 0xb424c5c5d90bf2 0xaba4c6c70d0f62 0x132c4b142af8b8e)) (q (w 0x26461bf800a92c7 0xdfa4cac49106a9 0x3cc5ce437f823a 0xbce19d82f2932f) (w 0x2ea424c5e71091 0x269408240bb836e 0x2ee13680ba934b 0x17e4264814307b5)))))))) (q (q (q (q (q (q (q (w 0x41435487a28287 0x17fc4a5844887b7 0x164c00546a988f2 0x2a2a2c9ca8106e6) (w 0x1fda4a5c5db0992 0xdc41cc49ab890e 0x26de24a80129363 0x200a18fc31f13fd)) (q (w 0xfc15349c38862 0x224c4d940418082 0x4862f1812111b2 0x254174814902a9) (w 0xae406b414983ea 0x556414877681af 0xa1215cc01f0015 0x1d64331866110ca))) (q (q (w 0x262a414cab30ebe 0x9f440e44c18982 0x1aa240ec7330016 0x1c344168a45019a) (w 0x22c440c46a9831e 0x288c009800a90cb 0x273620d84ec91b3 0xd1e0c7882f068d)) (q (w 0x140e1a384790a05 0x264218bc3171219 0xc644ab490d91ba 0x45c039800a92af) (w 0x264609b813d13e2 0x150c38687bd10c5 0x15ae10b856a90c7 0x17c6136818f0be1)))) (q (q (q (w 0x277e09a89fb1719 0x26b2254c4a91761 0x3d413049ad9072 0x263439542618eee) (w 0x17b4503498d8e5a 0xec441283548bdb 0x4541b1845286ab 0x11ec2f487ec822b)) (q (w 0x27a64558b2a8fdb 0x28ba4f6c11d0015 0x80c56449f38b16 0x162c1ef86128407) (w 0x27b64f689ba8c27 0xa141a0c2d30681 0x27b408c89ba850b 0x1d26219874893db))) (q (q (w 0x1dda190c9170641 0x3bc3bb42918522 0x26d620389b481df 0x27d24fbc2cf1651) (w 0x24724d3c9a70baa 0x1ed44ad491d86b6 0x1dda255c4ab06ba 0x15d457340f581ea)) (q (w 0x2b3c096829e8f6b 0x1a0c340882f0f72 0x4b6032826d113a 0x252244ec887159d) (w 0x16444e46a38d46 0xed42d2405981aa 0xa1414f43b58dc6 0xa1613686af0cc6))))) (q (q (q (q (w 0x294a44ec0651139 0x2d4234ec6030d3a 0x1d4e18785770ea6 0x2084216815f0c99) (w 0x3f43b4818d0316 0x6c456d87b10d1a 0x9b408487b9053e 0xaee1b182ba82bf)) (q (w 0x10b606988870fd1 0x193606982d50d39 0x118c30383410259 0x1144327835d0db6) (w 0xcf42da85bb16fa 0x1d4416886e309fa 0x33c14286ef0e2a 0x150c44e8059031e))) (q (q (w 0x57a02cc10904da 0x1a32096c26d08e2 0x9b42388a5301fa 0x57e3ee897881fb) (w 0x5341434285965e 0x536167826d10e6 0x2c6a143c0e30ea9 0x2732167c1050622)) (q (w 0x176c11d43418932 0xb96172877688a3 0x2e421acc3590881 0x15243bf4471875a) (w 0x123423844998a86 0x12365d48a0c88e3 0xf22303c0e91019 0x261c59d469d81d2)))) (q (q (q (w 0x1d564a887768e2b 0x16e02d80d50261 0x151e2a38b5909f9 0x502363c6c70eed) (w 0x1dda0a0c3af0992 0x3b44ca427984f2 0x133e31e84ce8ed3 0x11762e5863908b9)) (q (w 0x1dda147c28f0eed 0xb6c3bb42938526 0xb8e171877685b7 0x1dda14ac2950eed) (w 0xa0407c4297852e 0x3c6078877681f3 0x1dda06ec0dd0eed 0x3dc3bb40e381c6))) (q (q (w 0x66e0cd877681ef 0xbe213ac2750eed 0x9dc3bb42f98502 0x6760ce877684ef) (w 0x69a0d2c1a50eed 0xa040d541a78502 0x6b614081ac8357 0x1dda3bfc7f10eed)) (q (w 0xa0406447dd9102 0x1fc648c87768193 0x1dda410c9230eed 0xa044a248739186) (w 0x227645d87769103 0x1dda315c62b0eed 0x24fc3bb45218a42 0x1f8e3f187769177)))))) (q (q (q (q (q (w 0x1dda461ca610eed 0x29943bb49199326 0x24fe55687769247 0x28d2436c86d0eed) (w 0x20043bb49458502 0x3ae07587769003 0x1dda3e3c7c70eed 0x2d743bb49519612)) (q (w 0x24a6494877692b7 0x1dda484c9090eed 0xd443bb42f185e2 0xe140800286a3) (w 0x1dda026c2810099 0x12243bb498794e2 0x209e14088268913 0x55a4b3c28112cd))) (q (q (w 0x27d43bb41578502 0x224644887769327 0x1dda40dc81b0eed 0xa043d649039206) (w 0x244e14089128f5b 0x8c2004c2810011 0x254c3bb42318502 0x2146140885092a7)) (q (w 0x1dda4cacaaf0eed 0x2bf43bb48ed91da 0xabe1578776939b 0x1dda140c2810edd) (w 0x269c3bb47178e2e 0x25964b287768edf 0xda2143c2870eed 0x138a1b4c4f10ade)))) (q (q (q (w 0x127c1d8422d845a 0x229e3e788a68eef 0x131c18c863910b9 0x1ac03b800a90bb) (w 0x269e069851a80ef 0x11420a3c46f028d 0x13ac50b840711ae 0x104c2764451898a)) (q (w 0xb7e16f848b11f6 0x104e1b98a750b25 0x14cc17382a50c59 0x173422d8a290b16) (w 0xdcc2ef84590ba2 0x11ac1e183b0854b 0x11665118b9c85cf 0x1a6a237c43112d5))) (q (q (w 0x270c090448b81da 0x266c580800a8243 0x1e42090c1210862 0x20e43c8459391ae) (w 0x164c1d8469b8862 0x164e21888030d36 0x117a401c41d09c9 0x10dc09288931366)) (q (w 0x118449283b0886f 0x2c08e837586ea 0x224e4e18ad901be 0x1e641c781810f01) (w 0x1e4c3cd8765059e 0x1dac22b8b250ef6 0x1b1c2ed89c306ea 0x4842c98893131e))))) (q (q (q (q (w 0x270c1ba84571006 0x263c0708a230016 0x263c07084371126 0x270c09084311126) (w 0x2e02070c4310886 0x118408c876b092a 0x38424884870762 0x18742a3855e8243)) (q (w 0x1f6c387873106d2 0x1d143a5874d106a 0x15bc2788949071a 0x248404341818bce) (w 0x14e454d801f00ee 0xd3451e87230736 0x1e6c3cc81810f1a 0xe1c225877b0f26))) (q (q (w 0x1de23783d30862 0x10fc1cd8a9b0571 0x178c03b8790810f 0x130c41c81a10b8a) (w 0x10c41d884071366 0x1244243849308f2 0x264a03bc12101c2 0x1df43c787750176)) (q (w 0x1dcc18887fa8177 0x1dac05d877b0f1a 0x1401f80870a76 0x107409080e1024a) (w 0x3ec03b8a8908de 0x17241b684c308c2 0x1a6c21881a10bc6 0x21c3f0800a8177)))) (q (q (q (w 0x492043c36d0862 0x2ec2b683f1008a 0xdb426184610242 0x10c40d085e300ee) (w 0x2ec1bd80868177 0x107409080e10986 0x1de070892b00ee 0x1ec42178b8708a5)) (q (w 0x132431140878fb6 0xa4a05dc5db0bf2 0x18cc4ab40e18b92 0x6d4087829e8243) (w 0x172c1e187f6821f 0x14d42834125898a 0xcba0c0c3490aae 0x3bc4f841a184b2))) (q (q (w 0x14d44d183a2836b 0x16e44258b3284b3 0xa6a14fc3010536 0x2c215cc1b70602) (w 0x1f241d783ad084a 0x1c00280e5011a 0x39649989008163 0xc7a1b4c60b0ad1)) (q (w 0x3a451e431f93c6 0x4e6499813886db 0x68c2868219005d 0x4e656b8138805f) (w 0x6520d1cb5f08a9 0xe6c1b8800b1266 0x10c453589e7069a 0xdd616589308433))))))) (q (q (q (q (q (q (w 0x29a1bdc4790f32 0x1e043cd837b0e0a 0xbc09c8a630f12 0xf9c490800b0ba2) (w 0xd341cd83e906e2 0x17342188a6b13ce 0x1e6c25e81a286f7 0xaa407d81af0f22)) (q (w 0x1e4c5a08789032a 0x171c09c821906f6 0x10c421485d50b9a 0xd6c1d1852b0a6a) (w 0x2c01783e707d2 0x279c1cd83711242 0x4e61a685d114d6 0x6944c383690529))) (q (q (w 0x2c531802f0272 0x17541d583711242 0xe8c29a839b0ba2 0xbe1a68a6b13ce) (w 0xbc1c280490275 0xd341d1839b0a56 0xbe53589e70862 0x101c09cc7430f15)) (q (w 0x279c4ac8433005e 0x25a41d8402f94d6 0xd342898491080e 0x29ac005806f141e) (w 0x25a20cac02f069e 0x65409c41a38816 0x1daa017c02f06da 0x107410cc02f02f2)))) (q (q (q (w 0xd3e29a834d0732 0x190420e89d109d5 0x7c4288a3c86d3 0x69a00fc34d00fa) (w 0x1dc10c436d83c6 0x1d442a0880a86e3 0x21c40f186630b5e 0xda41038781034e)) (q (w 0xe5c00f88d507d2 0x14d41a6839f070a 0x1dac1b8834f08f2 0x1e640c48771005e) (w 0xdbc4958ba4834f 0xbc3b5834f034e 0xdb42d741a78ee2 0xa41f4839f040e))) (q (q (w 0x155438880031346 0xd340d389891166 0xbc3b5834f0a6a 0x6e2001c3710f12) (w 0x2d1c1c288d506d2 0x1dac3b880030cf6 0xdc41a7802f069a 0x60439384a48007)) (q (w 0x22cc14085d100e2 0x140048913147a 0x14d4017834d0006 0x10d45cc80f88007) (w 0xc22084490ba2 0xe29a802f069a 0x6040388a590761 0x174421989450016))))) (q (q (q (q (w 0xd3422083030026 0xe72004c0030a6a 0xec44a2800b0812 0x4e29a834d086a) (w 0xa61d884091361 0xa40098b9d1479 0xc004849f091e 0x962009c34d0a6a)) (q (w 0x242478013003e 0xe29a834d0006 0x174401483510015 0x3d44068a3d0e92) (w 0xd3400188910a6a 0xc448800a8013 0x10540214013869a 0x17443f1401f8052))) (q (q (w 0x7c009402986a2 0x14d40018029069a 0x144c00482188007 0x10cc1d840038006) (w 0x4e25787888013 0x76a00fc43b0f35 0x68c26a4029805e 0x1b842cf406b80d6)) (q (w 0x1d9402f824d0312 0x1d6c343873100d6 0x1dcc2b788cb0ebe 0x14ac29c85e70f22) (w 0x1ea402185d10f36 0x26dc253800b0882 0xd3444f8391092a 0x144c20380770f26)))) (q (q (q (w 0x2c2c3cc80030f16 0xbc3b58029064a 0x5b4017876b1702 0x13aa014c02f0ed6) (w 0x1e2a021c6f30c72 0x12b43ff406b895e 0x28c207cc7db0f62 0x11c41d841818c6a)) (q (w 0x124c01789e5045e 0x2a943b5863f092e 0x124c31f89e48347 0x6e600f8788834f) (w 0x76e3c389fd0f11 0x28820f1c6771701 0x18fc18a855b0de6 0x124c26784ff003e))) (q (q (w 0x12fc1d8401f8f12 0x7e1c7801e840f 0x2820f1c1e30ed5 0x69c00f81e30926) (w 0x7e200fc1a30c7e 0x2861d5801d014a 0x1dfc0168733055d 0x25ba016c9cd01de)) (q (w 0xf3c30840a5919a 0x2dac43341a38c1e 0x69e18787b90fb6 0x1dcc03a80690015) (w 0x1e6c328879080d3 0x51c49141e38f12 0x246400582e505b6 0x86607788211002)))))) (q (q (q (q (q (w 0x8ea0f7c1ef0ee5 0x8ee2ed84b11316 0xa4a0cec19d0ee5 0x86206ec0dd04f2) (w 0x2b0c41041b5836a 0xa420dac789036a 0x112c4f881370c56 0x22ec0944219836a)) (q (w 0x27c409b81b50896 0x103c39e425985ea 0x6a422283c91752 0x8e4075895310da) (w 0x31c442895d10e6 0x6d422581290c56 0x86416d82e305ca 0x222063c13713e2))) (q (q (w 0x3ae09e88ed13e2 0x3aa063c259018e 0x2841d840eb84b2 0x1dbc44e88e509c2) (w 0x4f44a9807300ce 0xb94063832d01d6 0x96410c82db05c6 0x112c3e381288143)) (q (w 0x2844f88137036a 0xb9409c40a184b2 0x4f2050c0a10432 0x45c08d800b11da) (w 0x1dca050c1370142 0x3bc050406d80da 0x2dc1f280a88143 0x1cc0f9825f032e)))) (q (q (q (w 0x31e463860c8153 0x3ae30288950515 0x1e220cbc3571169 0x6d625384ad108e) (w 0x16c210cc3670761 0x7ac3b942598ab2 0x24f41ef85b283d7 0x18dc54f857f0706)) (q (w 0x44c21742818a52 0x1c444b686108523 0xb6e5cf87d2855f 0x1cca17ac11b0015) (w 0x5ac3b3432591da 0x1cc3b0432d82ca 0x45c0b2816f0016 0x3bc09b89f1027a))) (q (q (w 0x4f419288d3069b 0xc965c7834d0eda 0x1e643c881d70f19 0xc8a1a6c79b0f26) (w 0xb9a1a7c48711ee 0x3cc1aa42e787c2 0x3161d580c486a3 0x2c920a0c5db0281)) (q (w 0x132c1524355892a 0xd9e2f98472854b 0x184a1b4c2751275 0x14054436d87c2) (w 0xdbe04688168153 0xb21b8c5770f69 0xc5411d402d8142 0x1e003802a8477))))) (q (q (q (q (w 0xed2015c18d0315 0x1aa4281418b8a8a 0x97612e877286f7 0x1dca0ccc1990ee5) (w 0x98c3b9425584aa 0x996132877284c7 0x1dca1c2c5370ee5 0x14c43b9438d8a5a)) (q (w 0xe5e29987728723 0x1dca12bc2570ee5 0x1fc3b941e583ca 0x216042877280ff) (w 0x1dca03cc0790ee5 0x1c43b9407580ea 0x66e0cd877280e3 0x1dca0e1c1c30ee5))) (q (q (w 0x72c3b941c5838a 0x7260e487728397 0x1dca0cfc19f0ee5 0x71c3b9407d80fa) (w 0x7a60f48772838f 0x1dca0f3c1e70ee5 0x7540e841ed83da 0x74e0ea81d283a3)) (q (w 0x6aa0d4c1d50351 0x75413441ab83aa 0xe660ea853e84d3 0x2221cec1d50a79) (w 0x1664268408983aa 0xe7e0ce850a83ab 0x148a1d1c26503d9 0x17644e343ad8392)))) (q (q (q (w 0xc7e18c831e876b 0x742115c1bb0455 0x17841d641d1846a 0x7742a88252846b) (w 0x2b8413241dd83c2 0x16c0df4253847e 0xa2201dc03b06c2 0x4606a81310022)) (q (w 0x7ac54e81991681 0xeac28a8786875b 0xd844c243ab875e 0x81a1e1c7870f12) (w 0x72448a42078986 0xe0402486d6879f 0x194211ac2351682 0x16244644381897a))) (q (q (w 0x2ca1efc7870eca 0x2c6201ec0b7007a 0x1a5c24282510a92 0x94634986590df2) (w 0x18e4110c2210f11 0xe3457a80ea87cb 0x180c3c6854109ea 0x2b9a075c5e712f2)) (q (w 0x37c09b43e988fa 0x102603c89ca87e3 0xbd657182f50275 0x2a1f8c11707e1) (w 0x23fa205c2f50082 0xa9c15682fb0ba6 0x17840e4899f01f6 0x2a207c7db0f62)))))))))) (q (q (q (q (q (q (q (w 0x166a20ac2f500da 0x19f4515800100ba 0x240440280da8003 0x27aa02ec11f13ba) (w 0x178c1538ad514a2 0x6640f340db823e 0xdee2a1837a8333 0x2a20ec06d13dd)) (q (w 0xc8417e442581be 0x14ac27a823707c6 0x8de1b985df0f06 0xbf606782710511) (w 0x288a190c319066d 0x123c0a14437904a 0x50e2378437138a 0xd4e24f83530891))) (q (q (w 0x110c11885d10a11 0x74e0e982a8886f 0x10fe1bb81cb09a5 0x46e08d81c71529) (w 0xe3427a819f112d 0x115e50f8966833f 0x6b40fc827b0759 0x7b40f5825d04aa)) (q (w 0x8da1d6c3970392 0xd5c41042379502 0xbd64e582f488c3 0x148413c819d0525) (w 0x11c61c881ec84f3 0x6240f544738392 0x2bcc113886e83d7 0x23c05442278486)))) (q (q (q (w 0x2a613e8476811f 0x2c12e80790331 0x174c2ea827d0cae 0x6661e7811b0392) (w 0x1672137c2c504dd 0x222a247c2470afa 0x174c4e0851f072e 0x7cc0fb858d0b9e)) (q (w 0x6641e7811b0392 0x2a208dc3190bb2 0x177449a40a9822e 0x7de443828c8333) (w 0xda2146c2651061 0xb8e17188850386 0x1c4426488150fad 0x7e21b3c46d06ce))) (q (q (w 0xcd42fd858d04ba 0x8ea1b4c6270c52 0x27b41d88427011e 0x131422e85cb024a) (w 0x176c1778a4c8477 0x1da41d842ef898a 0xc64054885d0816 0xec22943cf89f2)) (q (w 0x13041d8403b8ac2 0x5041d8446d93e6 0xec2092c12508ba 0xadc17c834f0c4a) (w 0xcc419c833710b2 0xec20a0c2650142 0x99435288bd081a 0xd3e2bf88b90722))))) (q (q (q (q (w 0xec222ec8590761 0x2164273840d090e 0x9ec0e9449789d6 0x99412d8005120a) (w 0x161f883370816 0x74e1f884090829 0x96e47c868908b9 0x9ee2738487080d)) (q (w 0x105627c885d0761 0x170c379827b09d5 0x1b403c800a84f7 0x7fe0ff820488bb) (w 0x2d404980a30761 0x2d656280a3807a 0xcba102c1af125d 0x954271449f84c6))) (q (q (w 0x20ac1d84255866e 0xe5c04289c5054a 0x18e41a7823b06e6 0x95c0e281ec869f) (w 0x2c1c08d42578722 0x6fa08dc3190392 0x6fe1868115021a 0x2a52252c3cb14f1)) (q (w 0x8ea258cabd0b2a 0xa5211dc63908a2 0xec2078c0f10d76 0x104c4f689c50696) (w 0x2a152c373054a 0x2404205434b839e 0x18e41a0841488a3 0x2b7c02581d08683)))) (q (q (q (w 0x746162897c8097 0x228a177c63905dd 0x79a01fc045007e 0x3cc3ca4045835a) (w 0x13264128442882b 0x26fa267c6391491 0x165c48644d181d2 0x10c407783c889a7)) (q (w 0xa3631e828c8793 0x84e2bb82430425 0x2a270c9990ef5 0x138e21880df06fe) (w 0xec227fca1f1331 0x25ac0a18459101a 0x142222cc431133a 0x3141d84503871a))) (q (q (w 0x1d5c49c40c18182 0x265c22140c58e32 0x2d4046800a8a0f 0xec205ac069015e) (w 0x2b1405a80b70126 0x2a145c7409380d2 0x115c22140b588f2 0x2d605a8bb488af)) (q (w 0x152c45581fd0e8d 0x186030820083fb 0x412100cb690ed5 0x641a245138d5e) (w 0x7245588790868b 0x16a41d14515835e 0x1d446f80b70386 0x9943bc866b011a)))))) (q (q (q (q (q (w 0x2de174815a80eb 0x1dea0adc1830ec9 0x1e4200bc01f002e 0x26ec3bd801f859e) (w 0x11e450f84571332 0x5c3cc84310ed6 0x70e10080b50f02 0xe8e25f84c30919)) (q (w 0x1dec52785df003d 0x10542218999132e 0x7c200fc4310f26 0x198c3de84fb0bd6) (w 0x1bdc2ce87370e5a 0x150c33484850aea 0x105621884fe83e3 0x13ec2f580ab04a1))) (q (q (w 0x1ef439883b3084e 0x1aac0f88839105e 0x41423187910d4e 0x1dec3a983db059e) (w 0x7c3c68543082a 0x135c23c84e507e6 0x5c3cc87930bce 0x10c405a87810296)) (q (w 0x134a055c0770f0e 0xd6c05287910392 0x1dec2f188dd08be 0xe8c1a8878d07b6) (w 0x2ac25384c3097e 0x1e4c2f384790862 0x2d43c080170f32 0x8043cd876b131e)))) (q (q (q (w 0x11e41d181c28157 0x13143fb414b8402 0x1e0423c80ab0387 0x1e32055c201016a) (w 0x52c16a81f18e72 0x1e643c980ab0ee2 0x80405a8781002e 0x1dac23c801e8297)) (q (w 0x1e6c0a580170f32 0xe8c10080b50f02 0x1382167c20108f2 0x110c35380f3020a) (w 0x1e4c23c843106f6 0x2d43c080170f32 0x10c4091850681e7 0x1e641ed877b08f2))) (q (q (w 0x1e4405a8781002e 0x1e3407984a703ae 0x1dac3cd814b059e 0x2d43c080170f32) (w 0x70c05587930402 0x80405a878108f2 0x3ce320825a8157 0x2ac05a87810402)) (q (w 0x23cc12e8b408157 0x287c20e84248247 0x22fa0a5c4310886 0x11e40a5407980f2) (w 0x19720e1c0ab0297 0x1fe41b3425b8966 0x1f2c3c6825b0f36 0x1e44402877b04da))))) (q (q (q (q (w 0x37c271833b0016 0x110c50f8441019a 0x1e0405584790862 0x70c3c98799016a) (w 0x22fc52142cf8f16 0x17d450f84411752 0x15544eb87eb0b9a 0x1dea1b3ca9908f2)) (q (w 0x1e4440284f10be2 0x37c271800b0676 0x110c50f8441019a 0x1e3405584790862) (w 0x1e64167814b06ce 0x1dc20a5c0b50156 0x1e2c0a58481150a 0x14620a5c0ab08f2))) (q (q (w 0xc24301879306e2 0x116c572864106b6 0x1ee441a875109ce 0x1e3434c86630746) (w 0x1dec2f3800f14a6 0x4943c885a70f36 0x33407684e3117e 0x11f416a81c308f2)) (q (w 0x2ac1c7879900ee 0x110c0a580b50f02 0x2a12007c4790862 0x2ac007877108f2) (w 0x2ae41f8a52801f 0x2d616282d30d19 0x116423781430eed 0x7e1d1801e8287)))) (q (q (q (w 0x1e344a485130ea1 0x80424a876b003e 0x1e420a5c00f0f26 0x2cbc1a88597121a) (w 0x129c26184bf0a2a 0x1e4c00b8799082a 0x70e3ed84950862 0x1d140e1814b0ef5)) (q (w 0x3c00f878d1292 0x1e4c00b87990ed6 0x52e4c78201092a 0x52c3cd84c5099d) (w 0x52e3c0898f0402 0x1e340c785430d45 0x2a3c3b88495003e 0x5c3cc876b001e))) (q (q (w 0x1dc200fc7930402 0x7c06680d314ba 0x7e10084310ed6 0x18e40e1ca491701) (w 0x1dac00f879b098a 0x3cc3c0814b0402 0x175a00fc2010f02 0x85c01e80b3047a)) (q (w 0x244419b8b41042a 0x7a01ec6410846 0x2fc005401f971e 0x3b60768196817f) (w 0x1dea0a5c4cb0755 0x1f0c17d80db0622 0x179c30287450fb6 0x3c3c881250f36))))))) (q (w 0x36e00f838f0f32 0x1e8c253840913d9 0x179c30287450fb6 0xb54007834f0f36) (w 0x49600f838f0f32 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,65969876607802233397861450271364128809),(1,16175112393),(2,633898146381118055256490885273),(3,990911778010669189),(4,14161658060),(7,14429167669),(8,93097618525725993520513029),(9,14362091615),(10,51177813418727111886528013115288862726),(11,16980385985),(13,126034243265919892595023877),(14,62871669684270893469147278),(15,14429650997),(20,1876169),(21,6287762396230307252567783200038930),(22,120958561230900),(23,15369576601),(25,15348082927576656674823),(26,5192928284428276727195245473177783),(27,1072074209863995597438268375046),(28,886396201694690895436865437737),(29,465552802834458216448392542259014153740310),(30,8892344059559316684945),(31,594278926303840326246330409095),(32,104465886683271),(33,1148541613997916353),(34,564553856996624082707566469160),(37,77077913371533558714646569),(38,9372085527150213128245),(41,12654826762671814287367),(42,10469777473),(43,1720444882952609847),(44,2535581005433924306466758661054489),(45,10330505473188882989061),(46,118209782194329),(47,10920981420936351916049),(48,500914421684325029028019248334957868949513),(52,80274080735272),(53,15033163863),(54,84121834545192),(56,110510113611816),(58,596753596976899554611077095464),(59,15101255881),(60,968358042658742312),(62,110510113595432),(63,84122371432488),(65,110510112833552),(66,110511187370024),(67,1022608598670229526448183894038),(68,7379346223155702169641),(69,8523364151435908800665),(71,869289846107152517),(73,68010120926458884320796712),(75,1013422626637553797),(77,8377088302537625884284743578214470),(80,12953264180),(81,65894131807251809006846087),(82,38387896287281850947977286),(83,1835073),(84,1148524020133732499),(85,37783433282875301598502932),(87,932341889620869256),(88,4868332968512300235693847414374533),(90,1783494176009527342),(91,8117436682278578372753),(93,1153061708313092311),(94,15827698255900113534995),(95,8523427206779433435268),(96,1085494519159013591),(98,125735037423862182543417438),(99,77380587633869427754893522),(100,100067571884085),(104,4685981958111478079561),(107,9445881516150924779703),(108,1033125766064871882756),(109,569520428081629027075711533109),(110,90170222338100),(112,135800693096500),(113,10000425012),(114,117659959238789),(115,139101173956705),(117,517280377683420775373478895238031637626920),(118,125908511039621),(119,10268876852),(120,8117414167029220417588),(121,132506252402881),(122,10537312308),(123,10000310324),(124,15237582622516415488022),(126,51513832128326560638222427171619938329),(127,71939609694265668510605484),(130,1396185707164639257),(134,1540282755446136851),(135,1396146124410396679),(138,12617996332615961337863),(141,9408879915220948164648),(144,1148557006153900205),(145,9445602265483015594024),(146,571996308160168186557789175837),(150,68627642574065513304557175929808691225),(156,1835164),(159,990895282651824155),(160,5192928284126082152251892138450984),(161,1148550410560675997),(163,121508518396059),(164,7121222421509018108037),(165,1148536116372226120),(166,940927521831035315783253532701),(170,106115154288692),(171,623988277804234892915739033653),(173,9664471065),(175,14130777986341253455932),(187,10469515289),(188,15033663513),(192,1148550411231813822),(197,911231467481404650877782196265),(200,13134536689678197006341),(202,125909182521497),(203,125908510998661),(204,1148520721599004838),(205,90718635196456),(206,125905154768936),(207,127008962027560),(208,869299194305044625),(209,77380587633869427754631340),(210,125905155432500),(211,15237582629110666403887),(212,1026915284114505769),(213,1026911433608568873),(214,1026915284114505781),(217,945893789097958189031244677156),(218,824242852971946079),(220,17047404599),(222,463918594066161671),(223,56826565858343750252757496089574432772),(224,732949363068065805943653335046),(225,140752589668377),(226,127005338427432),(227,100616522227752),(228,127005875298344),(229,127004801294376),(232,1711436584052023349),(233,12282175528),(234,911223011752752159996109987857),(235,38388006967746293205286953),(237,12618536826695666352150),(238,4237626198995285235835198611802949880532566024),(241,9371981935014075678793),(242,128104984256552),(243,792724804889280552),(244,1044931881714614312),(245,1044926382142193701),(246,1044931881714384936),(247,1044931881580167208),(248,8412278309691410784297),(251,18135842811234582790307848),(254,762608847633171727719290216468),(255,1657386790648520749),(256,1835160),(257,59152836562759460663617828604940337198),(258,13208620918393862283337),(259,123710025162956),(265,111225861386500695405223977),(268,1031448024357421262),(272,17047404726),(275,911213334036886345598858813481),(276,1720444885033271343),(277,272377942098479829042816475150),(278,9445602264933259780246),(279,16980517089),(280,623994324093756124719643525173),(281,1144046262788169905),(282,38552297673994586739378987887391768616),(283,76775645023141755612635289),(285,77077876478043213882990745),(291,13577366650331427348521),(292,689126068594417713),(293,9076883578784258318534),(296,275381711741003839515292844218131157300238327621058576),(297,89469402851418128572129288),(298,1153027620230897704),(299,1085494515534463016),(300,77380144857962414540718253),(301,38387564200849226280116265),(302,106114751766568),(304,106113879220276),(305,106114751537192),(306,132504104607784),(308,8855234388183684874281),(311,1387177408666705940),(314,12282388532),(315,12550823988),(316,900801299199983656),(317,140754602959049),(319,8117414155484079988869),(320,77077913371533560258298049),(321,107598382906348208862437427),(322,38388006967746293205286972),(323,11007057972),(326,1139543209829179432),(327,103366039732276),(328,1860038328989442086),(329,97867541938228),(330,846774597487591476),(331,103365100077108),(333,38387896273771049448300582),(335,4685968447310448222246),(336,180757986115227590320183255062),(338,77077544396111992436891801),(339,104465886920854),(343,1153060606653833404),(345,1720444882952626235),(348,38387896273771049649627177),(349,812186592452338913339179589636),(351,1396163717603188774),(353,11363649245956488470569),(355,67964530076134675861357250320458555421),(358,114859759342613973703311405),(360,7221384604042746940835614601428996),(363,1049454175321366676),(364,37479061866046405432672284),(365,38387896201690914952224790),(366,77078097879504493567467677),(367,1153045214095024285),(368,28412966854740718129430536),(369,9076667382909312073768),(370,106115556941876),(371,14967087313),(375,140202833797313),(376,16979828788),(377,13134969046239419998249),(378,12282175624),(380,9298010295745312423989),(382,1387137824704372755),(385,125908846616709),(389,210015244501051),(393,67798376576661560934468366874886914121),(394,140200686117036),(395,1040437629077045423),(398,140200551833772),(399,633902378211998711590325551287),(400,1153061705292898480),(401,139650796011693),(402,12281454644),(406,10470228033),(408,1153061705292841117),(416,9408852893623183974545),(418,1459221259950268453),(419,15385575404921151725609),(421,1040432130444902532),(422,76776087785532471915561001),(425,125907839983764),(426,1013431975439212689),(428,8412706204992325353604),(431,13208377720165357969481),(436,5192928282312324474437675840405544),(438,77380661402826375006118054),(439,8154253600435433701509),(440,38388006967750691788636218),(442,4686035995259021303861),(445,15385147569556372758569),(446,9408879933364500881543),(447,1040449725516685447),(448,572019281995948105),(449,77077913371533560258347208),(450,132506789388328),(452,115154243088435036375621705),(453,1148557008704381135),(454,128108608659496),(455,139103322169537),(456,132506789404712),(459,128108608430120),(460,1080992018976014377),(462,1080992019110232105),(463,8560320698773867495464),(468,224306412503116),(470,571997214338024133840117080104),(474,9408924972110828871878),(476,114860939934234693262360653),(478,140204712927451),(481,12618536826695666352153),(484,118211258556468),(486,76775866352537745550262422),(487,1148541612991111321),(488,76473782543651417588211860),(490,12027736547755672788998),(492,15237582624165011775561),(493,4686035996356385349657),(494,128452427041132916653998094),(495,12101964911451361034265),(498,1157548813655220406),(500,309519165997558267717840388125),(504,12282175635),(506,12987079838376689000521),(508,1837530776884428881),(511,1139540462862303411),(515,123709689569481),(517,855784544783188100),(519,124830114095201073207369768),(521,8523364150336397279385),(523,7564070402610823307400),(524,46246946893726796719923236),(534,37780887443024900887068680),(535,15237433991081509568534),(539,41875550220003123746393228543733694517),(540,1108003719121936531),(541,8523538487),(543,8781695141206379520040),(552,855784544783220882),(558,84122438541352),(560,1031442522436575284),(564,129661795582611912733114394),(566,9445881510652964077758),(568,8892371071810090893352),(569,8892371075659052679208),(571,1148524020133937302),(580,127558717841460),(581,125908846583941),(583,500916581984136038193183581753175336927273),(587,140753663434974),(588,812186593374793230411010482246),(591,869299194304798760),(593,15237474527328594223145),(594,1135039063399112893),(596,1540284404982276118),(597,3579060206902842671112),(600,631425893449107662051384680598),(608,9445881510652964200638),(612,115462546628756),(616,8117490733720444018833),(625,1040449721691447428),(631,9076843046383383339107),(633,218259904036963),(636,1148541614736023735),(640,13134644792563807584292),(641,8707903660214080274472),(647,963853893275656326),(651,31133049903827740552118294),(653,26296424243129542303227924),(654,594283158466672309414565298359),(658,905303798645293096),(678,8032745365302539670057424236527657),(679,4612235513113841639501),(681,33853944789827131569438764),(686,574474001627545014367587459225),(688,1540282755445891091),(689,11806479192865823432752),(691,1477231810236194886),(693,1135037413527748797),(697,34156250045217882449068076),(702,38085258954455229361668140),(707,9408979023553701093565),(708,109960826658825),(720,911213333594141958286417928200),(723,1035946125218472089),(736,3320765255824928448516),(757,1711436585125765173),(758,6936816844380297953593328400515076),(759,4612194980714175078429),(763,3800421130838347137049),(771,112713432015001),(778,19344953156848290564997136),(780,188022595969049),(781,38388006882169101574660118),(788,1153061708313116862),(791,115458989695109),(797,123708212748441),(804,12987016787982040137801),(805,3481897),(806,37783433354930146722947097),(807,218254266122244),(808,4685981958111276752969),(809,222652312633348),(810,224851335888900),(812,213858904293420),(813,15385147558008749203476),(815,31133308234815862091358230),(816,3449175),(817,3547445),(818,38388006967746293205008432),(819,216057927548972),(820,3542193746400837730332),(821,990895282651799685),(825,3514649),(826,3547417),(828,752185260343623815),(830,3252519),(831,1144037465621504206),(834,3800421132487614603289),(835,3547433),(837,1040435979809603719),(838,217707194990636),(839,126035128804232467466305562),(840,222105241501740),(841,224854020571180),(842,1878068121400131634),(846,115462479519897),(850,77077913376038258994585776),(855,3547447),(856,15052948535947314143303),(860,3547457),(863,3252549),(864,3318085),(865,84628017435285879810891796),(867,123709487816756),(871,3023177),(872,3481929),(873,3514697),(876,33854018585810625662386222),(877,217709342736460),(878,69219342092158518741409940),(879,107605761626495690282967060),(880,1031448572636463213),(881,13134568224770857803817),(882,279805582297442758076450619465),(884,4685968444013389955127),(886,255041945254959779763485745174),(888,762611867660054247989624250388),(889,140202833862860),(893,8892371098750474723463),(897,3514721),(900,762589200042650530363560067078),(902,3416421),(903,3449189),(904,16980353230),(905,520012603719168189491677058108938988765228),(906,911217564834384499353651109910),(907,1085494519158644788),(909,3449191),(910,3481959),(911,1148557009375518913),(912,940937797626638517488289628182),(919,1085491220019945617),(920,3481969),(921,100615582834820),(924,4612194980714644938793),(925,1396163717603188786),(927,139103322128532),(928,572025877991710773),(929,1278049),(932,14698127508),(938,103366039478324),(945,11437445226701668032534),(956,1153027619761135761),(959,120960373170228),(962,1148557007093506231),(971,1842001386330562566),(974,12101424440460527869977),(975,31133049917338539434254358),(976,1720444885033271358),(977,1720444885033271351),(978,779213455781740692),(979,1720444882952806462),(980,1148541614803255489),(981,34156213174253781957345348),(982,5111711973284187454605911764631605),(983,120956547833989),(984,3383639),(985,2810185),(987,31133308234815862963617800),(988,3383607),(989,1720444885033295927),(990,3416445),(991,3121505),(992,1071984270166614182),(993,14093884498193834369086),(994,1153061708313116883),(996,8117549263472565567628),(998,1540282755446104086),(999,16846127252),(1000,1148524020469522608),(1002,1396163717401862197),(1004,1148539965200285846),(1005,3383679),(1006,103366375276596),(1007,4686035995259021279292),(1010,3121521),(1011,37783433377478385121067088),(1012,11363757328498918924313),(1014,4612122919274396909628),(1015,1148557008704340161),(1016,115461875507252),(1017,38385793119740276307787796),(1018,1950091627691679780),(1019,1148541614937571521),(1020,141295700901952),(1022,9076667379610174193814),(1024,120960708714548),(1027,3449161),(1028,38388006967746293205008422),(1031,5172638443557316751253578446143660),(1032,8892267498363100954760),(1033,38387564232372776082063408),(1036,3320765255823988736044),(1037,12617670708),(1038,9408695262136654413956),(1039,11363649245956354228265),(1040,118210654576692),(1041,3984960646211910934569),(1042,14832746653),(1043,1139537709519003701),(1044,2576175537922622588514282166984740),(1046,15385147566807594008612),(1047,3416373),(1049,1572889),(1050,3383655),(1051,2941285),(1053,609136020496080754006201385108),(1054,3121509),(1056,14020097521897922011165),(1057,110511187476625),(1058,1878122549037973564),(1060,4686036004055584063548),(1062,2531625),(1063,132506252320961),(1065,9445881522747994783951),(1066,4686035998005652766758),(1067,14942371658695271129161),(1068,140753663434957),(1069,1589839394113216572),(1071,1387141674270367780),(1072,178676679950412),(1073,15385147569556372815908),(1074,172883715414952168080658009878034727141417),(1076,4686035998008136040503),(1077,3514711),(1080,11363757328497979400217),(1082,1153054008711504029),(1083,9445818464106941382829),(1084,140204578291884),(1085,28412966863738020437475350),(1086,14020088513050473668653),(1087,222657480679500),(1088,1135011021691519029),(1089,12101573072442572193860),(1090,106115557081140),(1092,8707908163813708087502),(1094,1396163717603188789),(1095,140204712665185),(1099,1044961022799282309),(1100,4686035995259021262903),(1101,15237402456538739040278),(1103,123709957996701),(1104,89464237222577360865640473),(1105,594278926303840326245927731336),(1106,110511455936645),(1107,9445872497404247515284),(1108,14020088513050473963612),(1109,14020088513050473570349),(1110,12986944728738600427593),(1111,15100780697),(1112,38387896287284599256899625),(1115,1720444885033214017),(1119,118207768879236),(1120,15237506057473788264470),(1121,8117436673482283974708),(1122,1153061705292939409),(1125,14093884496544566927454),(1127,8117414164280441471121),(1128,1148549312122667180),(1131,1040455223679312073),(1132,120959769223302),(1133,1603340847884836900),(1135,106115557081245),(1136,12101573072442572177416),(1137,628947897750361596845895303334),(1138,125909182554260),(1139,15237474527328594370598),(1140,4685981949314176983088),(1141,11208433799),(1143,1720444885033214007),(1144,34156213174254881670037540),(1145,1153027619761291421),(1146,999917328803684502),(1147,1148541614803345601),(1150,14020088513050473963580),(1152,10268885125),(1153,8560320698770512724020),(1155,1040432131183157383),(1156,1139500876215558196),(1157,1153054008711545015),(1159,38388006967745193223880759),(1163,9076843046387410083975),(1165,38388006967749041380261936),(1166,77380661366797576711749703),(1167,15532667456958073282568),(1168,10268876934),(1171,12101424440460393652241),(1172,1085491218207924276),(1173,15101305038),(1174,1720444885033214014),(1176,4686035995259021303868),(1177,117659959222405),(1179,9408852909568586023105),(1182,1148550411634352305),(1183,1139534415212519476),(1184,3210012724991399206932),(1185,139101174472878),(1187,13134590742770001485897),(1188,14020097521898996146268),(1189,140202431144086),(1190,9408947495606255362220),(1191,767600205018338591858888204310),(1192,135802303840308),(1193,123709756219444),(1194,118210990121095),(1196,10537345160),(1197,9372053975568166846516),(1199,64987179291706597158600849),(1200,106115355779088),(1201,140202699579596),(1202,120960373202996),(1208,77078245480485829578571931),(1209,7674750854955835465861),(1210,9445881521099398504638),(1211,13134644792563942072388),(1212,14020097521898996146236),(1213,12101501001654193168401),(1215,1711436584052023325),(1216,115465993148859566883962927),(1217,1148557009039663292),(1218,1540282755446259737),(1222,913633904873680445237696315396),(1224,100615582810257),(1226,116009483796532),(1227,10537312390),(1232,38388006967746293205270608),(1233,132505782591689),(1234,4686035998005652791321),(1235,26296424243129542303260697),(1236,10470162529),(1237,1148541614937563329),(1238,8523409191831168762004),(1239,2941239),(1242,8560302679977648242821),(1243,15100780691),(1244,115154353777909426801123369),(1246,1720444885033402462),(1250,140202431144134),(1252,119859250946199),(1255,38388006967749042118557776),(1257,8154397739816322277512),(1258,139103322013844),(1260,139104395731127),(1261,8154032906457613582396),(1262,118209782161556),(1263,5792966772361092284561),(1264,1540298698834763798),(1266,140752589652175),(1267,110511187443849),(1268,63140865403075486146672815893079564334),(1270,1040453574142926980),(1272,10268868743),(1273,9445881510652964102334),(1275,96718677764131257546252317),(1276,1085497268072390820),(1280,140204712665245),(1281,1657421977235603564),(1282,1842020078028251140),(1283,6936816844380297962602180143947780),(1285,38387896287284599861264464),(1288,12101573059248096747537),(1289,1855527031841275912),(1290,1878091761571389541),(1292,1153054010859290769),(1293,9224480049372071608498),(1294,4612194980714980483113),(1298,9445818456959444811921),(1299,9076883578784056991945),(1302,1013430876867518665),(1309,14093884491596093415511),(1312,93997782959210404992327709),(1313,1108003719927685270),(1314,15385071001762416369684),(1315,1148544913002610895),(1316,140752589668509),(1321,1387141674270367764),(1322,139102315061401),(1323,139102650605721),(1327,1153045214564843677),(1334,84122707066889),(1335,1153061706366836926),(1337,140754468610253),(1339,11437553318590417354774),(1340,1135039063399170237),(1341,1108007568822427783),(1342,13577312605486631624745),(1343,1544778657552711748),(1344,1040449724912705683),(1345,1396198901773951026),(1346,120960708747417),(1347,77380661380308926490812592),(1354,1148524020133838998),(1356,141304224686144),(1358,1040435979809603750),(1360,9408924972109151125670),(1361,38386715538020300621275180),(1364,15237433991081979469849),(1365,107599010140683813456879657),(1372,138003474841748),(1373,38386900045993434027507756),(1375,633901773896658352167013851324),(1376,1153054010859307153),(1378,123709689569425),(1381,86321931657350),(1382,9076622340864584392836),(1384,11363649243207575085076),(1385,1067474069576982676),(1389,11437373172956055117849),(1390,1540300897388216345),(1393,10268860552),(1395,37783101318059662709833774),(1397,12101528030949210136644),(1398,30527590802285351592599560),(1400,15237433991081509568537),(1403,126045163959114853190877234),(1414,37783101291044110716018729),(1416,12987079838376689066064),(1417,106390158108042179981795401),(1418,10537345174),(1422,1387177408666705956),(1423,97925795618181276881854485),(1424,12618144960200965808201),(1425,12101424440460393652249),(1431,14093884498193834369118),(1434,1085494517682479270),(1436,7674750854955567030414),(1438,10920792269752002215943),(1439,9076843046387410583591),(1440,106115691372716),(1442,1783487578738401321),(1445,12101455965657785245703),(1446,7464832944337904382840132212473897),(1449,1085491218207924381),(1450,1153061707239112815),(1451,8117414155483945795731),(1458,91819019935876),(1459,4685981949314176983048),(1460,1835033),(1462,1044962118283944007),(1463,108203546837467422882717769),(1465,1179673),(1467,1481746407194722384),(1469,1139532764468928638),(1472,1277977),(1473,1724926490199908405),(1474,132506789404744),(1476,77380587633869427754893521),(1478,689131017068421252),(1479,1245249),(1482,1040437629076996246),(1485,1245281),(1488,9445881522749001408702),(1489,227057674674231),(1491,1144036915261628622),(1493,125908243038405),(1494,1572961),(1495,123160269340877),(1497,1540300897656692758),(1498,1278017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742548,get4 s2742548 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742548 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c09281d30ef5 0xe3c3cc82d50f26 0x27b2092c01f0f02 0x33407688e5040e) (w 0x81e16a801f14a6 0x47c4ee890109c5 0x1d4433182070ef6 0x179c39c86050f1a)) (q (w 0x49406d823b0f36 0x1e041c7879905aa 0x59400f8793001e 0x4e403b87710272) (w 0x30407680be80ef 0x4e205fc43106fe 0x2ed403b878101e6 0x3062d3877a80ef))) (q (q (w 0x289a06dc0030f19 0x47c04583cd0ba2 0x1572045c3730bbe 0x2a844e285d11346) (w 0x1e409e40ed876a 0x1dc03cc0e9162a 0x295c03b4125803e 0x96c0604139803e)) (q (w 0x1e2c3c8801f024a 0x1e32060c79b0f26 0x20ec58688bf032e 0x280407484310f32) (w 0x1743bd85db0f22 0x1e04092801f00ee 0x1e2c0b980c10f26 0x65e31b83308183)))) (q (q (q (w 0x6dc52b88550f31 0x9b43c8805d0ef6 0x1dc00f805d0ef6 0x5244a64207824a) (w 0x20ec4b18119117e 0x176c07484310d3a 0x7c3c082070f36 0x1e2c060817300ee)) (q (w 0x1dec12d81248183 0x1e6c00f807700ba 0x295c3cc41198f26 0x46608c878a8293) (w 0x81e03b8149003d 0x105a10ac1710f15 0x8543b2808112be 0x52c4a583b10692))) (q (q (w 0x46400f838700ee 0x22fa08cc7910182 0x2c343c68119114a 0x1743bd82070f26) (w 0x304092801f00ee 0x215410341198f22 0x6dc136878b0f36 0x49403b805d0ef6)) (q (w 0x1dc0a18791003e 0x2a12060c1190182 0x1dc0608119892a 0x291c26440c1803e) (w 0x290c1d841438f36 0xa741a980fb0e92 0x1d7c48786af0f1a 0x10c43dd83110966))))) (q (q (q (q (w 0x3a421887990286 0x1743bd826d14ae 0x177c03b801f001e 0x50e3c9878b0182) (w 0x2c7407d8a6d03b9 0x198c38687bd053a 0x1d7c3ab86af0d0e 0x21a43dd83110806)) (q (w 0xec20a5c26d031e 0x18dc523869d0176 0x1e6a05dc4310afe 0x1e343bd80bb0296) (w 0x3c07480bf00ba 0x7c03b85990182 0x50c3c081390f32 0x29c3c3878b024a))) (q (q (w 0x7c08c807680bb 0x1d7c0d9405d80ba 0xa7435386af0e1a 0x63c41e85008177) (w 0x8dc2f3878d1152 0xe3c11d87990f36 0xcec0928793001e 0x50c46b84070826)) (q (w 0x3e02e801f0182 0xec404b89550015 0x2a04322849b145a 0x50c46b807705be) (w 0x3c02e801f0182 0x3c26282a4801f 0x7c0a188d7080e 0xf32007c05d0182)))) (q (q (q (w 0x1d7c59a86af1506 0x177c42a87bb035e 0x9b40a4831106e6 0x1dc3cd808b0ef6) (w 0x7c02e80c1001e 0xdcc07640778f16 0x26d4005408b8a5e 0x22c03b88d70df6)) (q (w 0x2a041b9800f0a5e 0x3e00f80c100ba 0x150c4a48389139d 0x48c12a401f8ade) (w 0x2c08e8a4280bb 0x1dec3bc815a80ef 0x190c2408771134a 0x3443c888270f32))) (q (q (w 0x1e243cd879309ae 0x22e3b5800f0f0e 0x1a642a583d91545 0x120c3f4864d0a36) (w 0x9b42f380d308fa 0x3c0dc409785aa 0x3c21d87888183 0x20d4102809a81db)) (q (w 0x8d204dc3610ade 0x238c28f81f30b1e 0x13d41c685e10392 0x4761c087908233) (w 0x3c3c387890232 0x80a092c7930f36 0x1d6c47e85eb1302 0x1c743a2870b0e56)))))) (q (q (q (q (q (w 0x13c404d84630972 0x150c2f3865116de 0x49c024851c8137 0xaa415385d304fa) (w 0x1e844de82fb0ada 0x16c168886b0eba 0x12f4207866d0e16 0x3c3c387890206)) (q (w 0x1e6c00b87990ed6 0x7242f0878d0f26 0x4e60ba8764824f 0x1e3404d81270f21) (w 0x1e64060877b024a 0x1e4c045878b002e 0x1e1c3c087890f36 0x3443c5408b801e))) (q (q (w 0x1e2441380170f22 0x2ddc2b3409b801e 0x1e22092c3bf076e 0x4763c3800f023a) (w 0x198c3de85eb0259 0x2c8c36a86cd0d96 0x49e1df83bb076e 0x1a5407e84f30169)) (q (w 0xc3c18486af0cc6 0x2ecc30d86ef0dce 0x49c33484b508ca 0x179c1368109012e) (w 0x2d2a04bc06516ce 0x6341a2864f0da2 0x4c40fb82710ce2 0xb540698065085a)))) (q (q (q (w 0x21340e040fd8d7e 0x41c502818d10e2 0x1b6c1d4867d01fa 0x3f6032847d0906) (w 0x17ac34684bd0001 0x1ec439a85a11156 0x1b2c36986870f7a 0xedc1ca86d50d9a)) (q (w 0x3c3c483bf0776 0x194a083c79b0bce 0x33c34886c10576 0x16c455830b0452) (w 0x1ef4368875d0262 0x1b9c375886b0cea 0x11940818add0dde 0x3f40838669096a))) (q (q (w 0x25c0328b670bce 0x3c3c484f70a22 0x4745cd87930f36 0x1e6c3c0809b0f32) (w 0x1dac3c3808b0f26 0x2dbc41b8aaa812f 0x11ec23f886481fb 0x13ba08ec5e7095a)) (q (w 0x228427e8313035e 0x1a1c38687310eba 0x1bbc37386eb10d6 0x1194458869315ba) (w 0x4740838669096a 0xb4c07e87910bc2 0x1ce42f7877b058a 0xe640c780590a86))))) (q (q (q (q (w 0x179c5b380970f1a 0x22c032809b0f32 0x1e6c3c9876b0f0e 0x1663c0800f0f12) (w 0x1e64045c01716d1 0x282a04bc7810ed6 0x12b42f3879109b6 0x150c00787890f36)) (q (w 0xeb40c180828137 0x26943bd40fd8052 0xa43c6809b01fa 0x206204dc7930f36) (w 0x1d44331826f03fa 0x87c33240fd93d2 0x34c16a80fd1012 0x150c2b785e70cd2))) (q (q (w 0xeec1db87aa81fb 0x150c27880fd020f 0x29207ec79b0ade 0x2962f383650972) (w 0x1d5c38682830d29 0x12d42328a3b050a 0x150c27880a501fa 0x3c3c480290f1a)) (q (w 0x20a07ec79b0bce 0x19343bd83ad02ea 0x20e3c685430bce 0x23620a1c4bd0f35) (w 0xf6c3bd83ad00e2 0x11e400787890286 0x7a20a4c7710f36 0xcac28780c30f4a)))) (q (q (q (w 0x1c454e82ad1682 0xeb403e852504fa 0x3c0e4805d0bc2 0x20c0a4405d872e) (w 0x3f43c8879b0052 0x16404b87810136 0x27a203ec76b0f26 0x26e408388f10486)) (q (w 0x13c4052818f08c6 0xa43c6834d0a86 0x3c3c487910ade 0x1e6c2f387930bfa) (w 0xdac0288b3c8137 0x3c4c2878880a3 0xd5436284a700a2 0x17c11387650cce))) (q (q (w 0xdec34186e70e5a 0x17bc3b8818f070e 0xb14169811d0f16 0x1e243cd85430e72) (w 0x2c7c3714051801e 0x1d5c35e870d148a 0x12e445889bd0cb2 0xb4c02883a50aea)) (q (w 0x1e342a18739058a 0x1f404d85110052 0x1641c380970bce 0x1e243cd87930ed6) (w 0xefc0834051801e 0x1b74012815680b3 0x2c11883570a1a 0x2e3c0284025932e))))))) (q (q (q (q (q (q (w 0x17e5c7809680a3 0x12f4503810300b5 0xf643d887510cea 0x179c02886050e8a) (w 0x3c3c4876b0f36 0x1f602f87930f0e 0x25e00781430f11 0x4643bd8109010d)) (q (w 0x21e3cd8789071a 0xac402b80ff0ef5 0x1dc434884950dba 0xcfc06680d30ca6) (w 0xd6c1b187090676 0x21c3ce82471646 0x167404b856d0ac2 0x1d4433187811302))) (q (q (w 0x201c3a287db0f62 0x1e2c3a687310e96 0x18143a787031626 0x3c3c4879b0bce) (w 0x1e1c3c983fd0a92 0x2b7202bc78d09ea 0x1e4403e8057128e 0x1c3c3a287b10ed6)) (q (w 0x17c2f386050e96 0x1e1c3c980510f36 0xa8202bc00f0f12 0x90c084830f0362) (w 0xfdc0308b6680fb 0x1804551830f06e2 0x1d14395810905b6 0x1e2408c80870ef6)))) (q (q (q (w 0x1e043cd85e70f26 0x2030c00f0f0e 0x1d7c3ac86870cc2 0x206436d822900fa) (w 0x25c030806516ce 0x1e443c9879b0f12 0xb143c6800f0f0e 0x17c028876b05a6)) (q (w 0x1cc4389400180ae 0x1d143a687db07b2 0x1e2400085431152 0x1e6c2f3879300a2) (w 0xb4c162800f0f0e 0x21a000c05f00ae 0x1e6c0078789097a 0x2e41a540618f22))) (q (q (w 0x1784327866b0a4e 0xd8c19f87650ada 0x7543f3877b06b6 0x4b42a6879d1646) (w 0xe9416282c100c2 0x198c343874507fa 0x1cc43a588070ea2 0x2c4c3c584950e9a)) (q (w 0x1524300874f0e06 0x1e1c3c9879b0bce 0xb543b8800f0f12 0x1443b5879109ea) (w 0x1b8c30a406180be 0xcf448d89811422 0x1c3c39880610f1a 0x1d2c3a687db100e))))) (q (q (q (q (w 0x15241fe86010e8a 0x179c3c980510002 0x1dac3c387810f36 0x17c02b82d3058a) (w 0x64c55d83da8003 0x69c56d885f0612 0x1e342f3800f0f12 0x1743bd40578052)) (q (w 0x1dac041877100ae 0x1d4433186af0e8a 0x179c014878d1152 0xa43c687390f36) (w 0xd0c35f80b480af 0x1b7c371822701aa 0x1dc4082877b00ba 0x1c3c398805705aa))) (q (q (w 0x1d3435786870cc6 0x150c45487510e96 0x179c3b580290f1a 0x1e4c02883870f36) (w 0xf6a02bc79100be 0x1dc402e877b0286 0x1dac00787890106 0x17c01487930f36)) (q (w 0x1e343c9873900bb 0x193a030c05f0052 0x2d1406a85bb0066 0x62c36f84fd05fa) (w 0x184162805d031e 0x1e243b580290f1a 0x198c3de8791001e 0x1cc43a5870f0ea2)))) (q (q (q (w 0x15c2a486010e9a 0x179c3c987810002 0x6028805f0f36 0x1d14019c7b10c31) (w 0x2d202bc00f0f12 0x2ecc18786e715ee 0x179c136810905b6 0x1a3a02ec42b096a)) (q (w 0x4c437380cd027e 0x10ac24a81030c32 0x1bf4589878b00ca 0x1dec08c80330cda) (w 0xb0416a877100ba 0x15c4a486050f1a 0x1e4c028876b0f0e 0x1e443c0805f0bce))) (q (q (w 0x1e24000879b096a 0x15c4544033801e 0xcc2f380290f1a 0x17c028876b0002) (w 0x1e22000c7930f36 0xce3c3800f0702 0x236c2a780190b81 0x150c27889a112ee)) (q (w 0xe1c2f380290f1a 0x1f6c3878b2f0972 0x3c3c487450e96 0x2524014878c8033) (w 0x4019801900af 0x1e4c3cd805100be 0x1d5c3de80568033 0x401980191476)))))) (q (q (q (q (q (w 0x17c028800f0f12 0x17c1ba87930f36 0x3c3c4879b00a2 0x280400b81788003) (w 0x1dac3c080010f32 0x18a42c688de8033 0xce2ec863906d2 0x150c39c864d0ee2)) (q (w 0x253c2e682190f1a 0x18e44f984c10c4e 0x2b6c17d84d90f16 0x4243c885d90f26) (w 0x129c00787890ef6 0x15e25d866880a3 0x1a9c41787e909b2 0x1e243bd826d00a2))) (q (q (w 0x2445b94051801e 0xba4066815d00bb 0x17e17d83150a36 0x49c3c587710066) (w 0x129c028847f0906 0x1dec23c87910f0e 0xea028c00f0f12 0x2bc439886730e2a)) (q (w 0x1a7c35087b90f62 0x424529851b0d32 0x4543d988828077 0x4bc255406186c6) (w 0xcec03087970752 0x42401d80cd0892 0x11e43c387930802 0x3c3c4876b0ef6)))) (q (q (q (w 0xec029879680fb 0xd741fb86f908a6 0x4240b08669090a 0xee00787890ef6) (w 0x1dac3c3879300fa 0xd741fb82e080a7 0x194216816d0cd2 0x643c3879300a6)) (q (w 0x1dac3bd810904da 0x2782029c00f0f12 0x1d14356860310d6 0x11b417d8aa915b6) (w 0xefc23f878b0c72 0x402880530766 0x4243c880190f02 0x3c3c4876b0ef6))) (q (q (w 0x1694111825080a3 0x1cc4029c1690b3a 0xda417d8adb0d56 0x3c3c485d90f26) (w 0x1e2c31c8a5f07e6 0x19625387710f02 0x1364032812700ad 0x1dac3c380010f12)) (q (w 0xb04007877b0f22 0xb542ff82d3058a 0x17b202bc01900a2 0x20bc339886b0022) (w 0x1962008c6a70d5a 0x4437a8adb061a 0x46084826d090a 0xbec554872b00a5))))) (q (q (q (q (w 0xecc1db812708da 0x5b43c586390022 0xb1416985ff00ae 0x1e243bd805105aa) (w 0x1e1c3c080010f26 0x1e4400c876b001e 0x4e00780128023 0x13e43d48ac516e5)) (q (w 0x11e43b58b9b0f16 0x4600887810002 0x23f406683530f19 0x15f4501405194a6) (w 0xb0416285ff066a 0xbec112846d00a2 0x1ef43988adb1156 0x1b9c37586af0cc6))) (q (q (w 0x42443d844f0dde 0x3c3c4877b04da 0x18e43c886170f26 0x11943c5877105ba) (w 0x11ec23e85e908c6 0x1dac3c08011074e 0x43c885d90032 0x13a42608ac48023)) (q (w 0x10b428d858905f6 0x1e24084826d01a6 0x17c3c44051801e 0x29243b84057801e) (w 0xd043b2405180a2 0xbec4d3405f82d2 0x24ac24a89f30ee2 0x2782032c00f0f12)))) (q (q (q (w 0x42432d80ab0dce 0x1ec438782d080fb 0x1824041c7450e96 0x354472878d0a86) (w 0x129c379807d019a 0x80431c806500a2 0x1e1c3c080010f26 0x42400887910032)) (q (w 0x3c3c4876b0ef6 0x3c035878880a3 0x86c50d856480cb 0x6242fc84330192) (w 0x2b1420d8091016e 0x5a441787650512 0xc5456d825d0d4e 0x9b42ec803305f6))) (q (q (w 0x24dc00787890ef6 0x20bc0964033892a 0xcc361866f0cda 0x1dec2fe800f0f12) (w 0x11b402e83148067 0xcc066815d078e 0x19431c8495126e 0x1e1c3c08001094e)) (q (w 0x1dc416282c10ed6 0x6fa019c01905aa 0x2aa4578805b025a 0x1bf433a86630f62) (w 0x16e16281090e0e 0x18e43b588c516e5 0x16c324878b0002 0x1e1c3c087930066)))))))) (q (q (q (q (q (q (q (w 0x1dac3bd80110f22 0x144160800f0f12 0x17c3b840118032 0x1dac5cd878b02c2) (w 0x463c080110002 0x492019c86b0e41 0x1dc4334805716aa 0x1e2c31c878702c2)) (q (w 0x1b3c029405188f2 0x17fc33483b70ace 0x14416a82c505a6 0xd843c084630976) (w 0x3c3c487870d0a 0x443bd8013094e 0x1dac3c980010032 0x744573860880a3))) (q (q (w 0x18a42b688c10e8a 0x5843b8849500ae 0x6ec08484b70976 0x3c3c483610bee) (w 0x1e2c31c84a70f0e 0x64008877b0026 0x1e04000876b0f26 0x98c213405380a2)) (q (w 0xca02bca6f066a 0x2b6c44d86ad0e8a 0x2b9c1d9805705f6 0x297c25b84bb10fe) (w 0xb1416987710d22 0x14402982c105aa 0x129c009878b0c72 0x42400c87810002)))) (q (q (q (w 0xd842fb81bb0d0a 0x1e4c3b5800f0f12 0xce3bd80110f0e 0x180c2b384670075) (w 0x294c06780150c12 0x1e2c31c83350582 0xf7c17d826302da 0x198c3de86d115b6)) (q (w 0x1bbc37386eb0d5e 0x1e04000803303b6 0x42413683610032 0x3c3c481bd0d0a) (w 0x1e4c008876b0ef6 0x70c3b540158f0e 0x1e0400082010c72 0xf7c56284ec8033))) (q (q (w 0x24ac1e186eb0da2 0x13e400c84a7098e 0xd843b582010c72 0x1e4c008800f0f12) (w 0x1e0400080150f0e 0x5631c827a8023 0x43b5816d0f16 0x7b2000c0110f02)) (q (w 0x1cb4113401184c6 0x13d428140198d06 0x65c780008067 0x2394012837d0761) (w 0x1d92012c49509ea 0x1e4c11f824f0126 0xf6133803c8077 0x160c0e687c1062d))))) (q (q (q (q (w 0x1254397405191be 0x1d943c081610ee2 0x2e6c3c5876b02d2 0x4e43b840018002) (w 0x15e1f6892a80a7 0x207a000cb8f0001 0x16e41787b10f9a 0x17625381b516f5)) (q (w 0x2e5202fc7330265 0x1e4421d877b0e66 0x1e6c0ae80d10122 0x280417684a104fe) (w 0x5c43b8876501d2 0x1e04000878702ce 0x1e4c00787990f12 0x6bc5b6845480cb))) (q (q (w 0x1f6c15187a70c3e 0xa2a035c7b90f62 0x2c06681cb03d6 0x1a64571813d01ca) (w 0x1e24257839700d6 0x214188826d0532 0x1ae000800f00ca 0x59c2148a550ee1)) (q (w 0x1e442b787990dd2 0x3c3c4879300d6 0x10f41cd406b8002 0x250a03ec0c71712) (w 0x274c55f8a6f0636 0x12403e8711093a 0x2b8c09e80e50016 0x1e642f980290276)))) (q (q (q (w 0x1e6403580e68093 0xbd43bd406b8f02 0x1f2043c08500fb 0x194000808500d6) (w 0x1fbc2ec8ba080d7 0xbec188879b0ff2 0x1ee43b1829d0f22 0x1e0413682c30d32)) (q (w 0x1e6403280290f1a 0xbcc222407d80d6 0x31406f84350e1a 0x1ec03787330016) (w 0xa43c6879105ea 0x43cc805d0f26 0x7d40a3844280bb 0x37c13e84350196))) (q (q (w 0x1ccc0058b15172a 0x17417a807b00de 0x1fe401a405d8002 0x1f43bd805d0f36) (w 0x135c032802900d6 0xd600787990f02 0x1963c0828d0e85 0x1ae07689d90ef5)) (q (w 0x1be13681b70a2d 0x1ee2ee8587063d 0x1e34001801303b5 0x1d8c3568a4110d6) (w 0x1dc43c8807b0ef6 0x1ac3cd8a010e3e 0x1e6401a8a9900ca 0x25e2001c781001e)))))) (q (q (q (q (q (w 0x340cf878d0106 0x21043df8648806b 0xe34008406b8902 0xa8c3c68765035e) (w 0x2124357854302e2 0x1e443d183110ebe 0x9b4256878701a2 0x1d92008c00f0f12)) (q (w 0x1f603f807b82e2 0x8b2008c0010022 0x443bd87330246 0x1e4401a806b0ee2) (w 0x185c25680d10c86 0x3c3c485fd0002 0x463c9878709ae 0x168c24c857110c1))) (q (q (w 0x164401f40358b4a 0x171c21a800b0c5a 0x28a01fcab9088e 0x10d4005800907c2) (w 0xfc5d784470866 0x4cc007832f11be 0xc5201fc00101d2 0xfa041c329119e)) (q (w 0xcc43b280830162 0x3a401a823f015a 0x11e423f84810ee2 0xe4c26e833b009e) (w 0x1b4439886fd15d6 0xd840ed86eb0f62 0x443cd80010f22 0x1e1c20084d70fda)))) (q (q (q (w 0xd600787890f26 0x1ef43d889e10c09 0xfe32486ff0dfa 0x79c0f6838d0359) (w 0x127c46f82e9038a 0x12043b8807b04c6 0x3c3c48793007e 0x574048807a8127)) (q (w 0x24c18d831511be 0x3a423c81331266 0x46c01f84810ee2 0x400787890f26) (w 0x1e1c000803500fa 0x1e0400980110f36 0x3a43a140118006 0x2140008035827a))) (q (q (w 0x1b62008c0010022 0x2ecc11483d7115a 0x3e438181db08a6 0x1d143a787b10fb6) (w 0x12b43c384811082 0x24e00787890f36 0x1d943bd80750e65 0x21ac3ae81710f76)) (q (w 0x72c5ab800a80eb 0x95c0f6893311be 0x76c3c8839108e6 0x4cc257826500ea) (w 0x2ba03ac78901d2 0xbec3b2832f02a6 0x11e441287df02e2 0x1d63c4826500ea))))) (q (q (q (q (w 0x1d204bc265032d 0x1e6c0b8876500fe 0x3c0b38771012e 0x21401a40758002) (w 0x1e04008800100ea 0x1f9412340118006 0x76441440359156 0x15d41ae8b6711d2)) (q (w 0x1fb423f80351546 0x12b42f3861b007e 0x1e6c3c3877b0802 0x1ea01ac00f0f12) (w 0x1dc401a80758ef2 0x1e6c32184ad00d6 0x135c00787890bfa 0x1dc201ac7930f0e))) (q (q (w 0x12bc01f848112b2 0x3c3c487930f0e 0x6343fa409b8002 0x184470864f0daa) (w 0x2e421a84470676 0x1d9403380730016 0x12bc3c9800102e2 0x186027800f0f12)) (q (w 0x104051c7af0015 0x1843bd80a90632 0x26c02784ab0db6 0x11fc240877101d2) (w 0x12bc3f6803f08f2 0x43c38401006a 0x1e4c00880030f02 0x7c201ac00f0f12)))) (q (q (q (w 0x2c543b8403f8052 0x1e4c01f803480c3 0x247201ac0110006 0x1f5422981af05f6) (w 0x1a643dc87b1085e 0xa042bf878d103e 0x9b43cf87910c6e 0xfe3c3800f0f12)) (q (w 0xd840ed833b14fd 0x10cc0288791088e 0x1f240ae83f30b52 0x45c046836f1022) (w 0x21d413381330e66 0x1dc43bd876501d2 0x1e6c049843b02e2 0x12bc3c385990002))) (q (q (w 0xc82028c00f0f12 0x5c43b2808d84ce 0xd84037809b8ef6 0x18dc00787890f0e) (w 0x24f419887428157 0x14431b80ab0f22 0x2344bd876480a3 0x1bc375877b0da2)) (q (w 0x1e243c3836103b6 0x239c509406f801e 0x211422340ad86c2 0x76c3db86e70676) (w 0x2c63c387890f22 0xbec05ac9db02b9 0x2e5415582e90122 0x10d413e80b10bc2))))))) (q (q (q (q (q (q (w 0x19c03987330016 0x1dc43bd876501d2 0x24c2f3843b02e2 0x12bc02780010f36) (w 0x1dea033c00f0f12 0x2ac01f879101ae 0x166425780670c6e 0xfe028800f0f12)) (q (w 0x2c52028c2c301b5 0x1dec3b888a50e66 0x1e243cd843b02ce 0x142033c001001e) (w 0x3c3c484a30d32 0xcc421089a880a3 0xe1c5c2893d0d4a 0x14404d40938c6e))) (q (q (w 0x19c31b80930f22 0x4401a8013007e 0x1e22001c7810006 0xd600780118226) (w 0x100426e885b0dc9 0x3a403e8132807f 0x407d81670ee2 0x1ac422640518006)) (q (w 0x19e2db85490caa 0x4600780110005 0x59c3b880e9119d 0x417581710eca) (w 0x1e6c0688791172a 0x1e1c3c9800f0f12 0x12843a1407d81f6 0x2e54258407d80fa)))) (q (q (q (w 0x1dec03e81210f0a 0x3ec3c087990022 0x82c05a407d8006 0x8b417488f305f6) (w 0x1e443b88b9501d2 0x190c25680d100d6 0x1e2426b80010f36 0x17f43c38793001e)) (q (w 0x104011881c80d7 0x1dc40748133088e 0x175418c84790902 0x34033402388ee) (w 0x1ec400586050c12 0x1bfc37e81cf0f7a 0x1fb401f86490f22 0x1004257810b0222))) (q (q (w 0x2a5401187870f26 0x443bd806b0152 0x4007878900fa 0x3600180fb0f02) (w 0x463c089d90f31 0x182011c4030159 0xd43bd80110902 0x400180fb001a)) (q (w 0x7ec15a8666807f 0x2e5421584690e4a 0x239c3c886d90af6 0xbec1fd82a7035e) (w 0x26f41148b1107ea 0x1d3c3ed87030f42 0x179c01f86050e8a 0x3ec3cd84ad0022))))) (q (q (q (q (w 0x166400787890f0e 0xc00680350ef6 0x18c011403f8f02 0x25d43b284a70f22) (w 0x2342e781af0c4e 0x11dc54a85dd0632 0xd43bd803f0c6e 0x3c3c48787001a)) (q (w 0x14400180fb0f02 0x210c58a89a8801b 0x3400180fb0002 0x9c55c83d08007) (w 0x228a006c15d033e 0x7e44e48239075e 0x127c0488133057a 0x56403d807f04c6))) (q (q (w 0x1dc4011c0e902ba 0x1e040008479029e 0xd626b80030582 0xd45898ba30df9) (w 0x1e6c00787890f26 0x1fc23840358f0e 0x76c3b281af0f22 0x198408981710546)) (q (w 0x1e843af87590d5e 0x1943cc832f05f6 0x4136803504ca 0x12b400182c10f02) (w 0xd600787890f36 0xf4400685cf1599 0x362f081c901d2 0x3432181230665)))) (q (q (q (w 0x2c4c23c814f0ee2 0x1e4408c840f0dfa 0x1e1c160879301a2 0x1e243cd84ad09ae) (w 0x1fc047805e801b 0x2d040b880e90eca 0x4416a8771065e 0xd43bd800d04ca)) (q (w 0xc16087810002 0xffc483400d801e 0x2b4c04a80910112 0xd60ae8b950266) (w 0xcbc2ea831704d1 0x2540138b41088e 0x57401a873304fe 0x11e40a7877101d2))) (q (q (w 0xc16087810002 0x1e44060877b001a 0x1e1c3cd879301a2 0x9e00787890f32) (w 0x84c0ff816705b1 0x1c043ed87310566 0xc0138b130dfa 0x1e4c0068401095a)) (q (w 0x1e1c3cd800f0f12 0x190c03a8770804f 0x1e0401385fd05aa 0x3043bd84d70006) (w 0x2445a0832e804f 0x57403d803584ce 0x10623c803f81d2 0x4416a803f0ee1)))))) (q (q (q (q (q (w 0xb04060877b004e 0xfe00087810006 0x14a42a98b210f21 0x86c2d781ab09ee) (w 0x1c0c1dc86010a82 0x1d643ae87bd0cc2 0x1cc1f787a10eae 0x2bc05982fb1682)) (q (w 0x99c01a8411065e 0x20941e981710eca 0xb4c3b88041007e 0x166400885e705aa) (w 0x34060877b004e 0x1e04000879b095a 0x1e243c380030582 0x223c3cc400d801e))) (q (q (w 0x8a008c00d0f02 0xa8a011c4d708f2 0xc341c684f5167e 0x18044548ae70f1a) (w 0x16dc1ad835d0bb2 0x12a422784530f22 0x1abc3de87b103b6 0x192438386ff0dfa)) (q (w 0x1dec13681130046 0x343c382c10f02 0x4416a8771058a 0x1e4c25780010006) (w 0x1ea011c00f0f12 0x1e040118319093e 0x8e001800d0582 0x7840ef81b10055)))) (q (q (q (w 0x21e2013c063049a 0x162c40c862d043a 0x18b2015c5d907a6 0xec42fc814511a2) (w 0x123a015c5d90056 0x114c0d8835d15ce 0x1ec414887310952 0xd632486fd0e02)) (q (w 0x1cac40c81b10521 0x11d426685a507a6 0x244197802b047e 0x13440ac815d0106) (w 0x11ec23f85ff01d2 0x23143c484d708f2 0x5c43b280350582 0x4089865f0f22))) (q (q (w 0xb1400686170f02 0x4416a877105a6 0x100400787890006 0x4c3c987870046) (w 0x11c56589908047 0x68412f81990ffa 0x1f440b8876512c2 0x8c3bd85dd0632)) (q (w 0xb543b8800d0582 0x43c080030022 0x113c0c880d88047 0x21ac568810d022a) (w 0x1a9c356882f0e1a 0xcd43c682fb053a 0x1bc3c8893d0502 0x1dec13684af0226))))) (q (q (q (q (w 0x8c31b809710ea 0x3400882d50ee2 0x4ac00787890f0e 0xc16087810002) (w 0x340438000801b 0xc8c02380448023 0x394571832f0252 0xa6403d82631086)) (q (w 0xb043c080850022 0x3c01480010006 0x1743c04011801a 0x8e008879b001a) (w 0x9b408983110175 0x440c780230ef6 0x4c3c487930f36 0x3400780290f1a))) (q (q (w 0x1e1404280488023 0x1e043cc8633055e 0xfb459c87648047 0x1e44429817d07c2) (w 0x8343bd80231046 0xabc0d185410f0a 0x17cc31989830ee2 0xa43c680111402)) (q (w 0xb043c080010f32 0x46007800d0006 0x1dea011c08512b1 0x1e6c321874100ea) (w 0x17f4007878909ae 0xc00882d50ee2 0x8c006402b8f02 0xc00882d50ee2)))) (q (q (q (w 0x1f3c4b840238002 0xf4c41283b102b2 0x185c2ce8b4d0ada 0x115201ac7910bb2) (w 0xd41fc83d50856 0x1a4c17d86c90e52 0x1cb400c810f0faa 0x2c341bd86a70dce)) (q (w 0x3a4303878d0a86 0x341c382c10052 0xb4c16280130f26 0xc00882d50ee2) (w 0x44c136802b0002 0x4e011800f0f12 0x2a418c88a50815 0x1dc401580130ef6))) (q (q (w 0x1e04000801105aa 0x229a008c00d0006 0x2a643a184a101d2 0x43c087990022) (w 0xe44d787628027 0xc445c187ba8033 0x1e6c009800f0f12 0xfc44f382f48047)) (q (w 0x400680230ef6 0x2a1c4128ad28047 0x15fc49e880f0b5a 0x44c00c8791170a) (w 0x1e2401480e90f1a 0x21d43bd8097070e 0x8c00780010c6e 0xb5416282d30ee2))))))))) (q (q (q (q (q (q (q (w 0x3400880130bfa 0xe0b987810006 0x3aa006c0731719 0x1ef427389e5174e) (w 0x1d7c3ab84790cc6 0x12f4477889903c6 0x9b400787890f36 0xc3c580170f32)) (q (w 0x117447581e68023 0x8aa009c0df1242 0x9142ec87910ae6 0x15245738623013a) (w 0x181430485e50b6a 0x247c3a5401992fe 0x1114027833b0032 0xce41078013027a))) (q (q (w 0xbec18a81fb04ba 0x2b1453787c50eca 0x11e4243892b07c6 0x12dc25d87f709d6) (w 0xf940088789094e 0xb540008787001e 0xc3c580170f32 0x222200cc77b0f02)) (q (w 0x11042e8850d03ca 0x4c10783148047 0x2632009c3370672 0x150c2d2872d0036) (w 0x4c11f80230f1a 0xf041e287650892 0x27941f986f3158a 0x1e2427684e711ee)))) (q (q (q (w 0x5c3cc8793001e 0x4001878b0f02 0x6e0b187648027 0x121c2488043158a) (w 0xf9400880190026 0x1e6416a87930f0e 0x44c3c58781002e 0x3c3c4877b0006)) (q (w 0x4e0af88ee8023 0x1e3400980150f35 0x3c3c48011032a 0xb543c980010ef6) (w 0x1e2c3c080170f32 0x1e2a008c7710006 0x97418a4013915e 0xe8411981ec802b))) (q (q (w 0xc00980108033 0xc8c17c40118002 0xce400b8337056e 0x1e2c008864104ca) (w 0x5c0a087810006 0x1e2c00080110c82 0x400987810006 0x2b1421340118006)) (q (w 0x124c27689e514e6 0x8e5da80108027 0x1bca015c00f0441 0xd627384ed0782) (w 0x158c4db87490075 0x1acc01a86310f32 0xac44682ff0f72 0x1e2424a863b01d2))))) (q (q (q (q (w 0x8c00780110ef6 0x8e00080030f16 0xd2015c1650021 0x1d7c45b879b0c6a) (w 0x8bc3cc888d0d5e 0xac3b884950c76 0x1e2c000800f0f12 0x8c008877b0006)) (q (w 0x1e62008c00103a6 0x1e2c3c480170e82 0x8e3bd800f0006 0x24aa015c41b0f51) (w 0x1fdc275862907c6 0x124401540398c72 0x125401a863a8057 0xac3b240358ee2))) (q (q (w 0x2f401c80270de6 0xbec18387b90c96 0x250434c869f0d42 0x44007878914a6) (w 0x5c3cc82d504da 0x249a013c0030f16 0x1f5419d86ab0da2 0xe43e282fb088a)) (q (w 0x10c379842707c6 0x1014576878d11ca 0x1e243b28063049a 0xb5431c8011001e) (w 0x9c06680170f32 0x1e1c3c980030f16 0x1bcc4d58ac4804f 0xd2015c02b0086)))) (q (q (q (w 0x18e4000802b004e 0x8c3cd80030f16 0x5943c040238ef6 0x1dc2011c023004f) (w 0x1e2c0008023115e 0x15c00e40238006 0x99c211872f04b2 0x18843c687650ada)) (q (w 0x20bc3af82c302c6 0xc443ea86a70d5e 0x125c2f382d5094e 0x5c320884f0f32) (w 0x1e2c008800f0f12 0x1fca00ec7710006 0x4dc06689210492 0x743c082c90276))) (q (q (w 0x2c54000877b0ee2 0x1ef40a640398002 0x8bc3538799105e 0x1dc400e878114ee) (w 0x7613680030f16 0x1dec01c80fb115e 0x4001878b0046 0x213c37984968073)) (q (w 0x1e2c013803b8c6a 0x1e6c31a80350006 0xc3c580010072 0x15dc01b40238046) (w 0x12f449688130ebe 0x22406682fb0062 0x1e24480813708a2 0x1e6416a8023001e)))))) (q (q (q (q (q (w 0x934001878b002e 0x343b284050022 0x246a018c7870002 0x18bc23c85d10dc2) (w 0x1ccc1ab848b0042 0x934202878d0062 0x1e6400687650bde 0x8c00b83f105ea)) (q (w 0xc3c587870022 0x1e6c3c980270002 0x4f44f880a28043 0x1dc4074849507e2) (w 0xc3c580010042 0xef400940218046 0x2ed43c040138c62 0x401083cf0063))) (q (q (w 0xd601180030f16 0x1eb43e48211086d 0x1ccc01289df073a 0x1e3418189b70e92) (w 0x3a40098799143a 0x1e0401a84950c76 0x1e2c0008021079e 0x1e4c01180110006)) (q (w 0x27c2bc83dc8027 0x13b430183f30aa6 0x11f424187bd068e 0x7ec3ab875b08f2) (w 0xbec5a087a10fbe 0x242c2538881000a 0x16640118641092e 0x1e642f382d506c2)))) (q (q (q (w 0x3c3c48011045e 0x1e1c3b887910026 0x1e6c00080030f16 0x860bd8780800b) (w 0x163b28771000a 0x4c002803d0061 0x16001878b0046 0x83c10b89f906b1)) (q (w 0x1ebc0048733172a 0xbd442789e509da 0x401186411216 0x26001878b0026) (w 0x1a0c34080fb00b5 0x16c411f82530832 0x92c3c6856b031e 0x129c26f83eb07ce))) (q (q (w 0x1e2424b884f1256 0x242c2f08011001e 0x401180130c82 0xb5400480030f16) (w 0x1e24001804d0f32 0x443b28063001e 0x263b280210f0e 0x24012c03d004d)) (q (w 0x8c001878b000a 0x4a002c7710026 0x84001878b0076 0x2b02004c771000a) (w 0x8631a88590de6 0xc3c580090eca 0x1e02002c013000a 0x4c0028b5302de))))) (q (q (q (q (w 0x2601180030f16 0x1c39989b713bd 0x1e074863b075e 0x3a4003874909a9) (w 0x40028023113e 0xc3c58423001e 0x1e00487650026 0x1e2400384791261)) (q (w 0x3c11787990596 0x4c0028b530f02 0x1e6c01180030f16 0x2450c8764800f) (w 0x1e2c00980070c6a 0x1e2c00284950006 0x6543c640058006 0x5c3c040078bde))) (q (q (w 0x6c3b840098f32 0x1e2c45780008027 0x4e009801b8006 0xc3c58017004d) (w 0x1c3cc40178ee2 0x1e2c0088771002e 0x1e4c00280010006 0x44c00e40078036)) (q (w 0x3c3c4879b0ef6 0x1c3b88025000e 0x5e001878b0026 0x4d406686f11595) (w 0x8fc12089730e66 0x198c3de8327059a 0xc143af87570d72 0x2d4c3c082cb116e)))) (q (q (q (w 0x179c00b80c10ef6 0x204003822f0f32 0x1e243cd8013083e 0x40028011001e) (w 0x9ea000c0030f16 0x1400080070c6a 0x15a2000c0030f16 0xe0f7850904ba)) (q (w 0x6042c288770639 0x14a420689f30096 0x1cfa002c6350706 0x1da003c9d51756) (w 0x3bc0ce827901c2 0x42308431005e 0xde421c800a801f 0x256a008c5df06fe))) (q (q (w 0x295c02a4013823e 0x24fc3c580a10f02 0x15200bc7990002 0x6e000819d1212) (w 0x6c3c584930efd 0x4077819d132a 0x1bb41c587908037 0x10ec08982ff0f36)) (q (w 0xb43c384290ef6 0x1e2c24980070e7e 0xbc077801b02e6 0x5c3c080010f12) (w 0x1e00080a10f32 0xc40d89170015 0x67c1cf83cb14f2 0x177c27a838d0066))))))) (q (q (q (q (q (q (w 0xc9200bc001033a 0xbc4196401b8002 0x43c080070f32 0x1c3b587990116) (w 0x2c2358a7a800f 0x118407080dd0762 0x674077800f1002 0x1dac00083c90002)) (q (w 0x19e40f3400f8f12 0xd5c104800b00da 0x3743f8827705ee 0xa5c4ca8293115e) (w 0x67400385fd01de 0x10ec007401d8002 0x61c0068764801f 0xa540a881350196))) (q (q (w 0x3bc4128a430b92 0x3600084311002 0x14142d582e711e9 0x1dc4412800d05ae) (w 0x6dc14d856d02fe 0x179c45f80bf0f22 0x2004180802f01de 0x1c21884611042)) (q (w 0x15bc15c400d8002 0x27b4008867e8047 0x343c980230f22 0x185c218880108c2) (w 0x400384d70bce 0x135c323800f0f12 0x1e0400385fd0c2e 0x3e3638bb4801b)))) (q (q (q (w 0x343c480010f16 0x363b5843b0f02 0x400680a10ed5 0xcc252850a801b) (w 0x67400385fd071a 0x2eb43c540118002 0x4050801d0047 0x258c45f87d8803b)) (q (w 0x1e2421883c908c2 0x27dc3b840258002 0x84562889f0f26 0x2843c0816f0eca) (w 0x29f2010c00112a6 0x15f4348845510ae 0x1e4c293887d06b6 0x13d400285d90b16))) (q (q (w 0x6bc0db81b10f22 0xafc2dc85bf04e6 0x1ec43de87310e76 0x1acc35a86b70f72) (w 0xbfc089844b0042 0xec41e9879b0de6 0x1e0405388e512a6 0x1c01787870142)) (q (w 0x225a002c00101de 0x92010c001034a 0x3400e879b000a 0x413040058ed6) (w 0x1e2c0c28004801b 0x1e040068742803b 0x40ce878b003a 0x1e040bb8004803b))))) (q (q (q (q (w 0x1e4c00e86c701e6 0x72012c0010f12 0x3e0008789001e 0xb0430283e90c05) (w 0x16f4139828f06be 0x1ef438d829d04d6 0x1d5c3ac81bb0d5e 0xc443e1829b0ebe)) (q (w 0x1e6c2f3856f0202 0x1e0400b879105de 0x1dc40128599001e 0x17f43c4801d0d8e) (w 0x1e1c0ce8005000e 0xa1a007c0010052 0x2d940f440178002 0xe14132848903de))) (q (q (w 0x76000819d002e 0xa012c16b0009 0x240c1e58951122e 0xe340198011073e) (w 0x5c00385fd09ea 0x79a001c001033a 0x1d940d7826300d2 0x1e441b081750bee)) (q (w 0x7400b87710006 0x3c0128781001a 0x140ce80290f0e 0x1b1c5b440038002) (w 0x1e00280010ee2 0x1e2400381610009 0x360b68004800f 0x16cc23a85810761)))) (q (q (q (w 0x2641338423144a 0x190417288c302ba 0x14a401080250f02 0x1a143c884f50e2e) (w 0x1e1c0018005000e 0x1e2c47284950052 0x3e00080f5001a 0xa82008c43b000d)) (q (w 0xdb417d824d035e 0x24dc2368765084e 0x176437986390056 0x5ac3c080110f36) (w 0x1254472800f0f26 0x42407a800d0f16 0x1400386850f22 0x401487870006))) (q (q (w 0x4a001c0051702 0x1600085e301de 0x1dec05083250f01 0x1e000876b0006) (w 0x400183250ef5 0x3e0008928801b 0x343c081551701 0x400380030ef6)) (q (w 0x424a89648007 0x360008292800f 0xa5a008c0010529 0x407a40138002) (w 0x7600080e2802f 0x9d2010c00101ed 0x43ee40258002 0xa60008884804f)))))) (q (q (q (q (q (w 0x256a016c0010ea9 0x4363402f8002 0xce000881a8063 0x254a01ac00102a9) (w 0x407740378002 0xee00082e48073 0x66a01ec0010141 0x4171403f8002)) (q (w 0x600080f08083 0xec12a80150671 0xb400540158c72 0x84005402d8066) (w 0xfc006401d803a 0xfc009400d8042 0x2e019800b0042 0x8c3c5803d1735))) (q (q (w 0xab40e3801c8027 0x860db829e803b 0x76012801d005d 0x10c401c80371359) (w 0xbe03c8bb48047 0x1e2400980311769 0x1dac01e87808067 0xc60188012806f)) (q (w 0xcc3c080f30025 0xc60188b808067 0xce3c980330f11 0x1e0400988af1769) (w 0xf63b58039807a 0xce3bd843b0065 0x6a201fc16b0079 0x57400080110422)))) (q (q (q (w 0x62ea8003002e 0xf4009800f1065 0x82007c7930066 0x1e42008c00f0ade) (w 0x4c01780110046 0x463bd876b0f12 0x1e243b586170009 0xc401b816b0022)) (q (w 0x6421f40058f12 0x185c1cb81cb06ee 0x46038800f0b32 0x5e3bd843b0009) (w 0xec24a8001000d 0x22000c7811702 0x1e00980170036 0xb043ab8a15004d))) (q (q (w 0x179c00b82851196 0x1e3400780070a86 0x10400540098006 0x2e00b85e10022) (w 0x2c3c884bd0011 0x2e002803f0f02 0xea433482c712f1 0x12d43de872b0eb6)) (q (w 0x1c6441a871d00b2 0x13c45b7801f0012 0x4c26b856f014a 0x1c2a185e7000a) (w 0x26001800f0f1a 0x53c1ae89470cd1 0x25244c28add0c32 0x1c343de866112f2))))) (q (q (q (w 0x24b425e87570eb2 0xaa439982fb0ed6 0x1e442f081c9003a 0x3400587870012) (w 0x1400984d70c2e 0x3c003878d004a 0x75a004c003002e 0x1e340038005097a)) (q (w 0x26001800f0012 0x1d5c416814f10c5 0x62434582fb125a 0x1dc40148027005a) (w 0x5ac3c08035062e 0x3c3c68543004a 0x1c00b80390ed6 0xc0048791000a))) (q (w 0x5b401b40038f36 0x540294005807e 0xdc3c0878b0056 0xe001803f000a) (w 0xf4009803f0001 0x6 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h52 h58 h59 h64 h79 h92 h106 h108 h122 h124 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3978 u60 60) u79 79) u124 124)
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2742548 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1080 21),Z2028,(R (R Z3179 u58 58) u64 64)⟩,⟨Z185,Z1288,Z2345,Z3508⟩,⟨(R u15 Z518 15),Z1560,(R (R Z2567 u52 52) u58 58),Z3761⟩,⟨(R u16 Z794 16),(R Z1813 u97 97),Z2838,(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1131 21),Z2056,(R Z3237 u59 59)⟩,⟨Z332,(R (R Z1366 u28 28) u59 59),(R u106 Z2374 106),Z3569⟩,⟨Z554,(R Z1603 u79 79),Z2643,Z3792⟩,⟨Z927,(R Z1869 u108 108),(R Z2882 u52 52),Z927⟩⟩,⟨⟨(R u65 Z117 65),Z1187,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3310⟩,⟨(R u65 Z440 65),Z1500,Z2411,Z3639⟩,⟨(R u15 Z619 15),Z1728,Z2753,Z3866⟩,⟨(R Z962 u17 17),(R u101 Z1932 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z962 u17 17)⟩⟩,⟨⟨Z159,Z1223,(R Z2221 u108 108),Z3337⟩,⟨(R u106 Z492 106),Z1536,Z2475,Z3680⟩,⟨(R u16 (R u15 Z778 15) 16),Z1773,Z2796,Z3896⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1986 101),(R u121 Z3040 121),(R (R Z1015 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1104 85),Z2043,(R (R Z3184 u58 58) u64 64)⟩,⟨Z190,(R (R Z1312 u28 28) u58 58),Z2358,Z3517⟩,⟨Z522,Z1566,(R Z2589 u122 122),Z3769⟩,⟨Z883,Z1819,Z2842,(R (R Z4130 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1144 21),Z2064,Z3261⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1389 u92 92),Z2383,Z3575⟩,⟨(R Z564 u79 79),Z1636,Z2674,Z3825⟩,⟨(R Z932 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2902,(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),Z1199,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3317⟩,⟨(R u65 Z449 65),Z1512,Z2420,Z3651⟩,⟨(R (R Z670 u69 69) u79 79),Z1750,Z2767,Z3875⟩,⟨Z971,(R u101 Z1936 101),(R u121 Z2938 121),Z971⟩⟩,⟨⟨Z173,Z1231,Z2299,Z3408⟩,⟨(R u106 Z498 106),Z1540,(R Z2485 u80 80),Z3719⟩,⟨(R u16 (R u15 Z782 15) 16),(R Z1787 u33 33),(R Z2803 u117 117),Z3930⟩,⟨(R Z1037 u92 92),(R u101 Z1996 101),(R u57 Z3111 57),(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1108 85),Z2047,(R Z3207 u122 122)⟩,⟨Z287,(R (R Z1337 u92 92) u122 122),(R u106 Z2366 106),Z3524⟩,⟨(R u15 Z530 15),(R u15 Z1572 15),Z2594,Z3780⟩,⟨Z899,(R (R Z1842 u44 44) u52 52),Z2852,(R (R Z4151 u60 60) u124 124)⟩⟩,⟨⟨Z88,(R u85 Z1158 85),(R u121 (R u106 Z2093 106) 121),Z3293⟩,⟨(R Z401 u80 80),Z1447,Z2390,Z3602⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1654 u92 92),Z2680,Z3829⟩,⟨Z941,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2909,Z941⟩⟩,⟨⟨Z149,Z1203,(R (R Z2194 u44 44) u59 59),Z3322⟩,⟨Z465,Z1517,(R Z2432 u79 79),Z3656⟩,⟨Z707,Z1754,Z2771,Z3879⟩,⟨(R Z983 u81 81),(R u101 Z1941 101),(R u121 Z2942 121),(R Z983 u81 81)⟩⟩,⟨⟨Z177,(R u57 Z1245 57),(R u101 Z2313 101),Z3436⟩,⟨Z502,Z1545,(R u57 Z2490 57),Z3735⟩,⟨(R u16 (R u15 Z786 15) 16),Z1798,Z2812,(R (R Z3958 u60 60) u124 124)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2009,(R u57 Z3124 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1112 85),Z2051,(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z296 u69 69),Z1341,Z2370,Z3563⟩,⟨Z542,Z1586,(R (R Z2619 u52 52) u59 59),Z3786⟩,⟨Z921,(R Z1865 u108 108),Z2859,(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1169 85),(R u121 Z2106 121),Z3300⟩,⟨Z406,(R u85 Z1478 85),Z2399,Z3619⟩,⟨(R (R Z615 u92 92) u108 108),(R (R Z1658 u80 80) u92 92),Z2689,Z3835⟩,⟨Z946,(R u37 Z1908 37),(R u57 Z2925 57),Z946⟩⟩,⟨⟨Z155,Z1216,(R Z2217 u108 108),Z3330⟩,⟨(R Z481 u42 42),Z1524,(R u16 Z2439 16),Z3663⟩,⟨(R Z720 u80 80),(R Z1761 u97 97),Z2792,Z3883⟩,⟨Z1001,(R u37 Z1971 37),(R u121 Z3036 121),Z1001⟩⟩,⟨⟨Z181,(R u121 Z1271 121),Z2329,Z3495⟩,⟨Z506,Z1551,Z2560,Z3749⟩,⟨(R u16 Z790 16),Z1808,Z2823,Z4061⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2019,(R u121 Z3143 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1081 21),Z2029,(R (R Z3180 u58 58) u64 64)⟩,⟨Z186,Z1293,Z2349,Z3509⟩,⟨(R u15 Z519 15),Z1562,Z2583,Z3762⟩,⟨(R u16 Z795 16),(R Z1814 u97 97),Z2839,Z4077⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1133 21),Z2057,Z3258⟩,⟨Z333,(R Z1367 u59 59),Z2375,Z3570⟩,⟨Z558,(R Z1605 u79 79),Z2644,Z3816⟩,⟨Z928,(R Z1870 u108 108),(R (R Z2884 u52 52) u64 64),Z928⟩⟩,⟨⟨(R u65 Z118 65),Z1189,(R (R (R u106 Z2166 106) u108 108) u122 122),(R Z3311 u124 124)⟩,⟨(R u65 Z443 65),Z1506,Z2413,Z3641⟩,⟨Z651,(R (R Z1734 u33 33) u42 42),Z2764,Z3868⟩,⟨Z967,(R u101 Z1933 101),(R u121 Z2935 121),Z967⟩⟩,⟨⟨Z160,Z1225,(R u37 Z2278 37),Z3339⟩,⟨(R u106 Z495 106),Z1537,(R Z2482 u108 108),Z3684⟩,⟨(R u16 (R u15 Z779 15) 16),Z1774,Z2797,Z3908⟩,⟨Z1027,(R u101 Z1987 101),(R u121 Z3041 121),Z1027⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1105 85),Z2044,Z3204⟩,⟨Z258,(R Z1313 u58 58),Z2359,Z3519⟩,⟨(R u15 Z525 15),(R u15 Z1569 15),(R Z2591 u122 122),Z3775⟩,⟨Z894,Z1822,Z2849,(R (R Z4138 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z70 65),Z1154,(R u57 Z2076 57),Z3262⟩,⟨Z353,(R Z1390 u92 92),Z2387,Z3577⟩,⟨Z565,Z1641,Z2676,Z3826⟩,⟨(R Z933 u81 81),(R u101 Z1889 101),Z2906,(R Z933 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),Z1200,Z2170,Z3318⟩,⟨Z455,Z1513,Z2425,Z3652⟩,⟨Z671,Z1751,Z2768,Z3876⟩,⟨Z972,(R u101 Z1937 101),(R u121 Z2939 121),Z972⟩⟩,⟨⟨Z174,Z1235,(R u101 Z2304 101),Z3412⟩,⟨Z499,Z1541,(R (R Z2486 u80 80) u108 108),Z3721⟩,⟨(R u16 (R u15 Z783 15) 16),(R Z1788 u33 33),(R Z2804 u117 117),(R (R Z3937 u60 60) u124 124)⟩,⟨(R Z1039 u92 92),(R u101 Z1998 101),(R u57 Z3112 57),(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1109 85),Z2048,(R Z3209 u122 122)⟩,⟨Z288,(R (R Z1338 u92 92) u122 122),(R u106 Z2367 106),Z3525⟩,⟨(R u15 Z531 15),Z1580,(R (R Z2615 u52 52) u59 59),Z3782⟩,⟨Z901,(R (R Z1843 u44 44) u52 52),(R Z2853 u117 117),(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1159 85),(R u121 (R u106 Z2096 106) 121),Z3294⟩,⟨(R Z403 u80 80),(R u21 Z1449 21),(R u15 Z2392 15),Z3614⟩,⟨(R (R Z612 u80 80) u92 92),(R (R Z1655 u80 80) u92 92),Z2683,Z3830⟩,⟨Z943,Z1905,Z2910,Z943⟩⟩,⟨⟨Z150,Z1206,(R (R Z2195 u44 44) u59 59),Z3325⟩,⟨Z471,Z1518,(R Z2433 u79 79),Z3658⟩,⟨Z717,(R u106 Z1755 106),(R Z2776 u53 53),Z3880⟩,⟨(R Z985 u81 81),Z1958,(R u121 Z2943 121),(R Z985 u81 81)⟩⟩,⟨⟨Z178,(R u57 Z1248 57),(R u101 Z2316 101),Z3437⟩,⟨(R u106 Z503 106),Z1546,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3739⟩,⟨(R u16 (R u15 Z787 15) 16),Z1799,Z2813,(R (R Z4031 u60 60) u124 124)⟩,⟨(R u85 Z1060 85),Z2011,(R u121 Z3132 121),(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨Z61,Z1128,Z2052,(R (R Z3233 u59 59) u64 64)⟩,⟨(R Z298 u69 69),(R (R Z1363 u28 28) u59 59),Z2371,Z3564⟩,⟨Z546,Z1588,Z2627,Z3787⟩,⟨Z923,(R Z1866 u108 108),Z2875,(R (R Z4166 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1170 85),(R u121 Z2109 121),Z3304⟩,⟨(R u1 Z408 1),(R u85 Z1481 85),(R u15 Z2400 15),Z3620⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z1712,Z2692,Z3841⟩,⟨Z954,(R u37 Z1910 37),(R u57 Z2926 57),Z954⟩⟩,⟨⟨Z156,Z1217,(R Z2218 u108 108),Z3331⟩,⟨Z486,Z1527,(R u16 Z2450 16),Z3665⟩,⟨(R Z721 u80 80),Z1765,Z2793,Z3884⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1974 37),(R u121 Z3037 121),(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z182,(R u121 Z1274 121),Z2332,Z3500⟩,⟨Z512,Z1553,(R (R Z2562 u52 52) u58 58),Z3756⟩,⟨(R u16 Z791 16),Z1809,(R Z2829 u53 53),(R (R Z4062 u60 60) u124 124)⟩,⟨Z1076,Z2022,(R u121 Z3144 121),Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1085 21),Z2030,(R (R Z3181 u58 58) u64 64)⟩,⟨Z187,(R (R Z1310 u28 28) u58 58),(R Z2351 u42 42),Z3512⟩,⟨Z520,(R u15 Z1563 15),Z2586,Z3763⟩,⟨(R u16 Z796 16),(R Z1817 u97 97),Z2840,Z4078⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1140 21),Z2058,Z3259⟩,⟨Z336,Z1384,Z2379,Z3572⟩,⟨(R Z559 u79 79),Z1606,Z2645,Z3820⟩,⟨Z929,(R u37 Z1873 37),(R (R Z2885 u52 52) u64 64),Z929⟩⟩,⟨⟨(R u65 Z125 65),Z1192,(R (R (R u106 Z2167 106) u108 108) u122 122),(R Z3312 u124 124)⟩,⟨(R u65 Z446 65),Z1507,Z2414,Z3644⟩,⟨Z654,(R (R Z1737 u33 33) u42 42),Z2765,Z3873⟩,⟨Z969,(R u101 Z1934 101),(R u121 Z2936 121),Z969⟩⟩,⟨⟨Z161,Z1226,(R u37 Z2281 37),Z3341⟩,⟨Z496,Z1538,(R (R Z2483 u80 80) u108 108),Z3716⟩,⟨(R u16 (R u15 Z780 15) 16),Z1782,(R Z2800 u117 117),(R (R Z3915 u60 60) u124 124)⟩,⟨Z1028,(R u101 Z1988 101),Z3105,Z1028⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1106 85),Z2045,(R Z3205 u122 122)⟩,⟨Z284,(R (R Z1314 u28 28) u58 58),(R u106 Z2361 106),Z3521⟩,⟨Z528,(R u15 Z1570 15),(R Z2592 u122 122),Z3776⟩,⟨Z897,Z1831,Z2850,(R (R Z4145 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1156 85),(R u57 Z2080 57),Z3263⟩,⟨(R u16 Z370 16),(R Z1391 u92 92),Z2388,Z3578⟩,⟨(R u16 Z566 16),Z1647,Z2677,Z3827⟩,⟨(R Z934 u81 81),(R u101 Z1891 101),Z2907,(R Z934 u81 81)⟩⟩,⟨⟨Z139,Z1201,(R (R Z2191 u44 44) u59 59),Z3319⟩,⟨Z459,Z1515,(R Z2430 u79 79),Z3653⟩,⟨(R u16 Z684 16),(R u106 Z1752 106),Z2769,Z3877⟩,⟨Z980,(R u101 Z1938 101),(R u121 Z2940 121),Z980⟩⟩,⟨⟨Z175,(R u57 Z1239 57),(R u101 Z2310 101),Z3432⟩,⟨(R u106 Z500 106),Z1542,(R (R Z2487 u80 80) u108 108),Z3722⟩,⟨(R u16 (R u15 Z784 15) 16),Z1796,Z2806,Z3944⟩,⟨(R Z1040 u92 92),(R u101 Z1999 101),(R u57 Z3117 57),(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1110 85),Z2049,(R Z3210 u122 122)⟩,⟨Z290,(R Z1339 u122 122),(R u106 Z2368 106),Z3539⟩,⟨Z532,Z1583,(R (R Z2616 u52 52) u59 59),Z3783⟩,⟨Z903,(R (R Z1844 u44 44) u52 52),(R Z2855 u117 117),Z4163⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1166 85),(R u121 (R u106 Z2100 106) 121),Z3298⟩,⟨(R Z404 u80 80),(R u21 Z1461 21),Z2394,Z3615⟩,⟨(R (R Z613 u80 80) u108 108),(R Z1656 u80 80),Z2685,Z3831⟩,⟨Z944,(R u37 Z1906 37),(R u57 Z2923 57),Z944⟩⟩,⟨⟨Z151,Z1213,(R Z2196 u59 59),Z3327⟩,⟨Z473,Z1519,(R Z2434 u79 79),Z3660⟩,⟨(R Z718 u80 80),(R u106 Z1756 106),Z2790,Z3881⟩,⟨Z989,(R u37 Z1959 37),(R u121 Z2944 121),Z989⟩⟩,⟨⟨Z179,(R u121 Z1265 121),(R u101 Z2317 101),Z3439⟩,⟨(R u106 Z504 106),Z1548,(R u121 Z2516 121),Z3742⟩,⟨(R u16 Z788 16),Z1800,Z2814,Z4033⟩,⟨(R u85 Z1062 85),Z2016,(R u121 Z3137 121),(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1129,Z2054,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u15 Z308 15),(R (R Z1364 u28 28) u59 59),(R u106 Z2372 106),Z3566⟩,⟨Z547,Z1592,Z2641,Z3789⟩,⟨Z924,Z1867,(R (R Z2880 u52 52) u64 64),Z4167⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1171 85),(R u106 Z2152 106),Z3305⟩,⟨Z429,(R u85 Z1487 85),(R u15 Z2401 15),Z3632⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z1724,(R Z2698 u124 124),Z3854⟩,⟨Z956,(R u37 Z1911 37),(R u57 Z2927 57),Z956⟩⟩,⟨⟨Z157,Z1219,(R Z2219 u108 108),Z3333⟩,⟨Z488,Z1529,(R (R Z2456 u44 44) u64 64),Z3668⟩,⟨(R Z723 u80 80),Z1770,Z2794,Z3885⟩,⟨(R (R Z1013 u28 28) u52 52),Z1983,(R u121 Z3038 121),(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z183,(R u121 Z1277 121),Z2339,Z3501⟩,⟨Z515,Z1557,(R (R Z2563 u52 52) u58 58),Z3758⟩,⟨(R u16 Z792 16),Z1810,(R Z2832 u53 53),Z4064⟩,⟨(R u21 Z1077 21),Z2023,Z3158,(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1103 85),Z2042,(R Z3183 u58 58)⟩,⟨Z188,(R (R Z1311 u28 28) u58 58),(R u106 Z2356 106),Z3515⟩,⟨Z521,(R u15 Z1565 15),(R Z2588 u122 122),Z3764⟩,⟨(R u16 Z797 16),Z1818,Z2841,(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1142 21),Z2060,Z3260⟩,⟨Z345,(R Z1388 u92 92),Z2382,Z3574⟩,⟨(R Z560 u79 79),(R (R Z1628 u28 28) u64 64),Z2646,Z3823⟩,⟨(R Z930 u81 81),(R u37 Z1879 37),Z2889,(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),Z1195,(R (R u106 Z2168 106) u122 122),(R Z3313 u124 124)⟩,⟨(R u65 Z447 65),Z1510,Z2416,Z3645⟩,⟨(R (R Z668 u69 69) u79 79),(R u106 Z1749 106),Z2766,Z3874⟩,⟨Z970,(R u101 Z1935 101),(R u121 Z2937 121),Z970⟩⟩,⟨⟨Z172,Z1228,(R u37 Z2284 37),Z3401⟩,⟨Z497,Z1539,(R (R Z2484 u80 80) u108 108),Z3718⟩,⟨(R u16 (R u15 Z781 15) 16),Z1785,(R Z2802 u117 117),Z3918⟩,⟨(R Z1036 u92 92),(R u101 Z1995 101),(R u57 Z3106 57),(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1107 85),Z2046,(R Z3206 u122 122)⟩,⟨Z285,(R (R Z1336 u92 92) u122 122),(R u106 Z2362 106),Z3522⟩,⟨(R u15 Z529 15),Z1571,(R Z2593 u122 122),Z3778⟩,⟨Z898,(R (R Z1839 u44 44) u52 52),Z2851,Z4147⟩⟩,⟨⟨Z87,(R u85 Z1157 85),(R u57 Z2083 57),Z3292⟩,⟨(R Z400 u80 80),(R Z1392 u92 92),(R u15 Z2389 15),Z3579⟩,⟨(R u16 Z576 16),(R (R Z1653 u80 80) u92 92),Z2679,Z3828⟩,⟨Z936,(R u101 Z1895 101),Z2908,Z936⟩⟩,⟨⟨Z141,Z1202,(R (R Z2193 u44 44) u59 59),Z3321⟩,⟨Z462,Z1516,(R Z2431 u79 79),Z3654⟩,⟨(R u16 Z687 16),(R u106 Z1753 106),Z2770,Z3878⟩,⟨Z982,(R u101 Z1939 101),(R u121 Z2941 121),Z982⟩⟩,⟨⟨Z176,(R u57 Z1242 57),(R u101 Z2311 101),Z3433⟩,⟨(R u106 Z501 106),Z1544,Z2488,Z3724⟩,⟨(R u16 (R u15 Z785 15) 16),Z1797,Z2811,Z3951⟩,⟨(R Z1041 u92 92),(R u101 Z2000 101),(R u57 Z3118 57),(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1111 85),Z2050,Z3211⟩,⟨Z291,(R (R Z1340 u92 92) u122 122),Z2369,Z3545⟩,⟨Z541,Z1584,(R (R Z2618 u52 52) u59 59),Z3784⟩,⟨(R Z906 u17 17),Z1851,(R Z2856 u117 117),Z4164⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1168 85),(R u121 Z2102 121),Z3299⟩,⟨(R Z405 u80 80),(R u85 Z1475 85),(R u15 Z2395 15),Z3617⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z1657 u80 80) u92 92),Z2686,Z3832⟩,⟨Z945,(R u37 Z1907 37),(R u57 Z2924 57),Z945⟩⟩,⟨⟨Z154,Z1215,Z2215,Z3328⟩,⟨Z476,Z1520,Z2435,Z3661⟩,⟨(R Z719 u80 80),(R u106 Z1758 106),Z2791,Z3882⟩,⟨Z990,(R u37 Z1970 37),(R (R u121 Z2945 121) u122 122),Z990⟩⟩,⟨⟨Z180,(R u121 Z1268 121),Z2325,Z3491⟩,⟨(R u106 Z505 106),Z1550,Z2541,Z3746⟩,⟨(R u16 Z789 16),Z1801,Z2815,(R (R Z4047 u60 60) u124 124)⟩,⟨(R u85 Z1066 85),Z2017,(R u121 Z3138 121),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1130 21),Z2055,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u15 Z309 15),(R (R Z1365 u28 28) u59 59),(R u106 Z2373 106),Z3568⟩,⟨Z548,Z1597,Z2642,Z3791⟩,⟨Z925,(R Z1868 u108 108),(R (R Z2881 u52 52) u64 64),Z925⟩⟩,⟨⟨(R u65 Z116 65),Z1182,(R u106 Z2161 106),Z3306⟩,⟨(R u65 Z434 65),(R u85 Z1490 85),Z2409,Z3635⟩,⟨Z618,Z1725,(R Z2699 u124 124),Z3861⟩,⟨(R Z959 u17 17),(R u37 Z1913 37),(R u57 Z2928 57),(R Z959 u17 17)⟩⟩,⟨⟨Z158,Z1222,(R Z2220 u108 108),Z3335⟩,⟨(R u106 Z489 106),Z1530,Z2463,Z3670⟩,⟨(R u15 Z740 15),Z1771,Z2795,Z3886⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1985 101),(R u121 Z3039 121),(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z184,(R Z1282 u81 81),Z2343,Z3505⟩,⟨Z516,(R u15 Z1559 15),(R (R Z2565 u52 52) u58 58),Z3759⟩,⟨(R u16 Z793 16),Z1811,Z2837,Z4075⟩,⟨(R u21 Z1078 21),Z2025,Z3178,(R u21 Z1078 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
