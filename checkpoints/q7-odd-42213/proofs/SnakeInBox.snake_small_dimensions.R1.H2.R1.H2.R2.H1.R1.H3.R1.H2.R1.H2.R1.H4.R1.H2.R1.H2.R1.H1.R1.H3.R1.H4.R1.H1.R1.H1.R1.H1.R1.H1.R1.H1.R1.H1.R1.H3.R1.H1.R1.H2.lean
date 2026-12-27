import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2743369 : Store4 := (node (node (node (node (node (lf 155655) (lf 11879686289) (lf 14564384921) (lf 3211631)) (node (lf 7674638247921714299016) (lf 68723839311917) (lf 12913288357932669026382) (lf 138552827412566)) (node (lf 972865490711134356) (lf 106115624304800) (lf 2007251) (lf 972865490711134356)) (node (lf 319495) (lf 14966972559) (lf 3260675) (lf 319495))) (node (node (lf 13221666949) (lf 1482805) (lf 14967070875) (lf 1245208)) (node (lf 117108525670547) (lf 106115557138589) (lf 53332622934096) (lf 117108525670547)) (node (lf 414348759850500108) (lf 1468220762757849094) (lf 2056315) (lf 414348759850500108)) (node (lf 163831125229612) (lf 15101206673) (lf 3244331) (lf 163831125229612))) (node (node (lf 13355901063) (lf 34088551858198) (lf 51132995575837) (lf 138548935098396)) (node (lf 47830433718291) (lf 69823350956087) (lf 7248314404) (lf 47830433718291)) (node (lf 53330676293649) (lf 14631420108) (lf 68727731888189) (lf 53330676293649)) (node (lf 15906349229) (lf 1744981) (lf 3326269) (lf 15906349229))) (node (node (lf 9887797121270329483268) (lf 4501284810151336230938) (lf 139103053717709) (lf 105565330604086)) (node (lf 963853893275631750) (lf 1144019871287689390) (lf 8523735087) (lf 963853893275631750)) (node (lf 1008911880453062800) (lf 1695823) (lf 69827176546366) (lf 1008911880453062800)) (node (lf 11745419407) (lf 51682885648406) (lf 3342667) (lf 11745419407)))) (node (node (node (lf 1204359) (lf 3959857203) (lf 15101272217) (lf 3187075)) (node (lf 1204243) (lf 68723570745373) (lf 123710025162959) (lf 139654889193596)) (node (lf 1270064574820999186) (lf 1613893) (lf 2023603) (lf 1270064574820999186)) (node (lf 12215238823) (lf 53331750395921) (lf 3178761) (lf 12215238823))) (node (node (lf 1543577607) (lf 4026966052) (lf 53332555817045) (lf 116558433779736)) (node (lf 117108525703317) (lf 139101174472861) (lf 53332488618016) (lf 117108525703317)) (node (lf 8117288054694580748428) (lf 117661570228358) (lf 8523833435) (lf 8117288054694580748428)) (node (lf 12483674284) (lf 5839167571) (lf 3178801) (lf 12483674284))) (node (node (lf 1677795335) (lf 855784546461073558) (lf 123709890978005) (lf 1572928)) (node (lf 47832446984211) (lf 11732417495893935570990) (lf 573478) (lf 47832446984211)) (node (lf 88521223381137) (lf 7315529805) (lf 68727664771132) (lf 88521223381137)) (node (lf 3288719399) (lf 6174711876) (lf 3350935) (lf 3288719399))) (node (node (lf 95118293082253) (lf 12819325083) (lf 8265136760400524181660) (lf 138550679928886)) (node (lf 2147688470) (lf 35738221944865) (lf 16040714415) (lf 2147688470)) (node (lf 3557072901) (lf 6375989319) (lf 1148555360443678942) (lf 3557072901)) (node (lf 1450033) (lf 135804653068439) (lf 3293521) (lf 1450033)))) (node (node (node (lf 4630814725) (lf 3959840787) (lf 6376087635) (lf 1179664)) (node (lf 10403094675) (lf 95509714830349899516968988) (lf 140202699579599) (lf 10403094675)) (node (lf 120409073885339) (lf 14295867589) (lf 1126035163149123762) (lf 120409073885339)) (node (lf 3288653833) (lf 15101206735) (lf 3326221) (lf 3288653833))) (node (node (lf 4764917767) (lf 1098977826827436180) (lf 51133398294557) (lf 139648178307096)) (node (lf 99516339626117) (lf 139100905906333) (lf 1013431976714764448) (lf 99516339626117)) (node (lf 35736342732825) (lf 1777873) (lf 16980599003) (lf 35736342732825)) (node (lf 7315267629) (lf 5839151123) (lf 3227955) (lf 7315267629))) (node (node (lf 84122371432583) (lf 1107989974220062870) (lf 121510733455517) (lf 2064508)) (node (lf 100615582834835) (lf 106115691405495) (lf 68726792233005) (lf 100615582834835)) (node (lf 123705863938193) (lf 7315628109) (lf 1139548161054703836) (lf 123705863938193)) (node (lf 7449468967) (lf 8117540287063797563540) (lf 3162439) (lf 7449468967))) (node (node (lf 95667176464518) (lf 35738222026781) (lf 53332690034775) (lf 123158187999296)) (node (lf 88520954929301) (lf 35738289045536) (lf 1941681) (lf 88520954929301)) (node (lf 3557072901) (lf 6375989263) (lf 1148553160883421374) (lf 3557072901)) (node (lf 3288702993) (lf 9076770979996205891734) (lf 3277149) (lf 3288702993)))) (node (node (node (lf 13221568645) (lf 12148170899) (lf 16846135515) (lf 117657408552976)) (node (lf 86321931657363) (lf 103916399665309) (lf 1843297) (lf 86321931657363)) (node (lf 119859250946194) (lf 116561924366468) (lf 138554908508340) (lf 119859250946194)) (node (lf 3221536776) (lf 14027432081) (lf 3244321) (lf 3221536776))) (node (node (lf 13355786375) (lf 34638307680279) (lf 68725987057741) (lf 105563585773596)) (node (lf 6641530511650192507012) (lf 1564735) (lf 7315431461) (lf 6641530511650192507012)) (node (lf 53330676293661) (lf 181425459019852) (lf 16846119099) (lf 53330676293661)) (node (lf 15906250925) (lf 14295916691) (lf 3195197) (lf 15906250925))) (node (node (lf 9731907717) (lf 4094124083) (lf 123709890928797) (lf 116560312827956)) (node (lf 118209782161559) (lf 140200686117039) (lf 15906480301) (lf 118209782161559)) (node (lf 123708011454617) (lf 15906611405) (lf 1139544861982818492) (lf 123708011454617)) (node (lf 12819243183) (lf 9003002018649834291348) (lf 3195211) (lf 12819243183))) (node (node (lf 2951695242168969052172) (lf 35738221977645) (lf 69825498701903) (lf 123159530176596)) (node (lf 88520954912905) (lf 106115691323553) (lf 679987) (lf 88520954912905)) (node (lf 3691372583) (lf 16040730831) (lf 3195139) (lf 3691372583)) (node (lf 12953460911) (lf 14564384981) (lf 3318163) (lf 12953460911))))) (node (node (node (node (lf 141838207991812) (lf 12953460881) (lf 15101272277) (lf 3285391)) (node (lf 7674638256168252850316) (lf 68723839311901) (lf 12913288357382577635406) (lf 139652339056726)) (node (lf 972861642219094152) (lf 869299194305052832) (lf 2007219) (lf 972861642219094152)) (node (lf 3691372583) (lf 8781650092566125265038) (lf 3293443) (lf 3691372583))) (node (node (lf 13221798021) (lf 32988906012708) (lf 16846119067) (lf 98966247473176)) (node (lf 117110136283283) (lf 139101174472885) (lf 436900847076114464) (lf 117110136283283)) (node (lf 121506840682645) (lf 14430101703) (lf 8523849851) (lf 121506840682645)) (node (lf 1433773) (lf 1712273) (lf 3260715) (lf 1433773))) (node (node (lf 13356032135) (lf 30239925518358) (lf 68725718556701) (lf 139648446742556)) (node (lf 30238247673863) (lf 69823350956079) (lf 7449665575) (lf 30238247673863)) (node (lf 10625612834976674545680) (lf 1679437) (lf 68726792364093) (lf 10625612834976674545680)) (node (lf 15906218125) (lf 50583239802948) (lf 3211583) (lf 15906218125))) (node (node (lf 9887797121271134789636) (lf 12819341499) (lf 121510330736797) (lf 116560447045686)) (node (lf 963870385950048390) (lf 1144019321196298414) (lf 1648386740299874350) (lf 963870385950048390)) (node (lf 1351717) (lf 5436465223) (lf 69827176415294) (lf 1351717)) (node (lf 16040452263) (lf 47834259308566) (lf 3178833) (lf 16040452263)))) (node (node (node (lf 9798992004) (lf 3557187603) (lf 1794139) (lf 3219847)) (node (lf 1812127763) (lf 95507501207548606221221916) (lf 140202833862871) (lf 1812127763)) (node (lf 1270064576834265106) (lf 5704884293) (lf 2056403) (lf 1270064576834265106)) (node (lf 11678310534) (lf 1513254010252525584) (lf 3326217) (lf 11678310534))) (node (node (lf 2617319431) (lf 846776247694688404) (lf 68725987057755) (lf 117657945423896)) (node (lf 99516071190661) (lf 103915996946589) (lf 123710025212065) (lf 99516071190661)) (node (lf 8117414157133615939724) (lf 14564253893) (lf 8523833403) (lf 8117414157133615939724)) (node (lf 1417261) (lf 6107603027) (lf 3211569) (lf 1417261))) (node (node (lf 1677795333) (lf 1107989974220161190) (lf 139103322218715) (lf 1736788)) (node (lf 47832446984199) (lf 96114251527134608856891438) (lf 1941613) (lf 47832446984199)) (node (lf 106113677893785) (lf 5436448781) (lf 68726725247036) (lf 106113677893785)) (node (lf 4228259887) (lf 121510599237781) (lf 3178821) (lf 4228259887))) (node (node (lf 112710479126669) (lf 9224227824150620029082) (lf 9298167940976811278492) (lf 139650191573046)) (node (lf 1677901832) (lf 292768064666468384) (lf 139654017433774) (lf 1677901832)) (node (lf 434213) (lf 7449731143) (lf 1148555360443678910) (lf 434213)) (node (lf 4362477615) (lf 9076798002144061571270) (lf 3342673) (lf 4362477615)))) (node (node (node (lf 9463472261) (lf 11289668611578937106450) (lf 6376087579) (lf 98965710602256)) (node (lf 10403111059) (lf 106115557187765) (lf 1008928926708973774) (lf 10403111059)) (node (lf 102265051635858) (lf 13758931077) (lf 16980549845) (lf 102265051635858)) (node (lf 3288637449) (lf 123709085573265) (lf 3211543) (lf 3288637449))) (node (node (lf 4765048839) (lf 9002857884217955877012) (lf 53332555767885) (lf 1277980)) (node (lf 117108525670533) (lf 7084401006900703232156) (lf 1013431976714698912) (lf 117108525670533)) (node (lf 53328528777241) (lf 972891882010476680) (lf 16980598971) (lf 53328528777241)) (node (lf 7315234853) (lf 12470404365078758055954) (lf 3309875) (lf 7315234853))) (node (node (lf 9731907719) (lf 9076653868811560468630) (lf 139103053766813) (lf 2080894)) (node (lf 118207768879251) (lf 140200686117051) (lf 1639378441399271468) (lf 118207768879251)) (node (lf 123708011454621) (lf 14832771277) (lf 1139548161054703804) (lf 123708011454621)) (node (lf 7449600047) (lf 9003002018649834406036) (lf 3211591) (lf 7449600047))) (node (node (lf 113261375774854) (lf 68723839311931) (lf 69825498701915) (lf 138551351017536)) (node (lf 88520954929289) (lf 35738154827808) (lf 130857723101360) (lf 88520954929289)) (node (lf 99517413499013) (lf 7449731087) (lf 9408965512754617893054) (lf 99517413499013)) (node (lf 4362477585) (lf 9076798002144061472918) (lf 3342685) (lf 4362477585)))) (node (node (node (lf 10000375941) (lf 12550856883) (lf 14832853147) (lf 138548129792016)) (node (lf 99516071190675) (lf 139100906021045) (lf 53332690051105) (lf 99516071190675)) (node (lf 1286173) (lf 1630279) (lf 17114783959) (lf 1286173)) (node (lf 3221520392) (lf 15101206733) (lf 3326241) (lf 3221520392))) (node (node (lf 10134610055) (lf 30239992635415) (lf 53332555702301) (lf 116558702215196)) (node (lf 7822122132367603810436) (lf 35738356244535) (lf 884804) (lf 7822122132367603810436)) (node (lf 35736342700049) (lf 1695949) (lf 1144052860663316666) (lf 35736342700049)) (node (lf 12684992677) (lf 14698602707) (lf 3244349) (lf 12684992677))) (node (node (lf 10268778629) (lf 8254890043) (lf 139103322218701) (lf 117659824472116)) (node (lf 118209782145171) (lf 140200551866551) (lf 138554371571884) (lf 118209782145171)) (node (lf 123708011454609) (lf 14832738445) (lf 2089087) (lf 123708011454609)) (node (lf 11879702671) (lf 1761367) (lf 3244363) (lf 11879702671))) (node (node (lf 114910844559501) (lf 35738221977629) (lf 69825364451415) (lf 138552693194836)) (node (lf 119307817394325) (lf 106115557105825) (lf 8187953202) (lf 119307817394325)) (node (lf 385063) (lf 14966972615) (lf 3219847) (lf 385063)) (node (lf 11879702673) (lf 119311441764505) (lf 3178861) (lf 11879702673))))) (node (node (node (node (lf 1106053) (lf 864788446912544912) (lf 123709622493337) (lf 3342703)) (node (lf 7674638256168252850312) (lf 68723570810925) (lf 123710025195735) (lf 138553498501216)) (node (lf 972865490711134344) (lf 106115624206496) (lf 2056439) (lf 972865490711134344)) (node (lf 3691307015) (lf 1712209) (lf 3326211) (lf 3691307015))) (node (node (lf 7231862348606289805445) (lf 4026966066) (lf 9224371956933029675162) (lf 100065759117336)) (node (lf 86321931657349) (lf 106115557073053) (lf 53332622934048) (lf 86321931657349)) (node (lf 121508719763613) (lf 14430036103) (lf 8389615707) (lf 121508719763613)) (node (lf 1532077) (lf 15101206673) (lf 3309867) (lf 1532077))) (node (node (lf 7305658333200028598407) (lf 34088551759894) (lf 105181121531399715726917660) (lf 1474612)) (node (lf 47830433718279) (lf 69823216705591) (lf 901190) (lf 47830433718279)) (node (lf 10625756967207516209176) (lf 5436448837) (lf 68727664902236) (lf 10625756967207516209176)) (node (lf 8707709976289488437388) (lf 6174711890) (lf 3277119) (lf 8707709976289488437388))) (node (node (lf 86321394720901) (lf 12685107379) (lf 139103053717661) (lf 117659958689846)) (node (lf 1253401) (lf 1581121) (lf 17114718415) (lf 1253401)) (node (lf 3557138469) (lf 6376005711) (lf 69826371108926) (lf 3557138469)) (node (lf 12819226767) (lf 51682885550102) (lf 3211601) (lf 12819226767)))) (node (node (node (lf 2483101701) (lf 3959873587) (lf 6376104027) (lf 3309947)) (node (lf 3422740499) (lf 95509714830349899919622172) (lf 140202833862863) (lf 3422740499)) (node (lf 102814874558611) (lf 5704818693) (lf 2056371) (lf 102814874558611)) (node (lf 3288653861) (lf 15101206735) (lf 3195149) (lf 3288653861))) (node (node (lf 4764803079) (lf 1098981675319574692) (lf 53332555816989) (lf 123155503644696)) (node (lf 117108257235077) (lf 139100905971885) (lf 123709890961569) (lf 117108257235077)) (node (lf 8117414157133615890572) (lf 1630405) (lf 13946306041455445753914) (lf 8117414157133615890572)) (node (lf 3288703013) (lf 5704933395) (lf 3309873) (lf 3288703013))) (node (node (lf 1677860873) (lf 1107989974220161174) (lf 123709890977949) (lf 1753174)) (node (lf 10256632912558071889926) (lf 11732696719620923932718) (lf 8389501005) (lf 10256632912558071889926)) (node (lf 123705863938201) (lf 6241755205) (lf 139105067049149) (lf 123705863938201)) (node (lf 7449485359) (lf 121510330671253) (lf 3195205) (lf 7449485359))) (node (node (lf 918828892453707908) (lf 1548349) (lf 9298154428528259072156) (lf 116561118134336)) (node (lf 17593863946248) (lf 35738289143856) (lf 1958125) (lf 17593863946248)) (node (lf 303109) (lf 5302181903) (lf 1148555360443547838) (lf 303109)) (node (lf 3288719377) (lf 8191327264458147414166) (lf 3162451) (lf 3288719377)))) (node (node (node (lf 10000343173) (lf 12282405043) (lf 4501428942933745877018) (lf 100065222246416)) (node (lf 14161207443) (lf 106115557187741) (lf 1144037465621479630) (lf 14161207443)) (node (lf 119857237680274) (lf 14295801989) (lf 16980549813) (lf 119857237680274)) (node (lf 3221536804) (lf 15101206733) (lf 3326231) (lf 3221536804))) (node (node (lf 10134560903) (lf 1098981675319459988) (lf 68725987057749) (lf 98966515908636)) (node (lf 117110136348821) (lf 9298023808194401632412) (lf 1013431976446263456) (lf 117110136348821)) (node (lf 35736342732817) (lf 745549) (lf 17114816731) (lf 35736342732817)) (node (lf 7315365933) (lf 14430150867) (lf 3326259) (lf 7315365933))) (node (node (lf 10268778631) (lf 1531963) (lf 123709890928845) (lf 100067638165556)) (node (lf 100615582834823) (lf 106115691372719) (lf 16980484301) (lf 100615582834823)) (node (lf 106113677861009) (lf 15906513101) (lf 1139548161054572732) (lf 106113677861009)) (node (lf 4058562945784431820814) (lf 9002984002601856041108) (lf 3342663) (lf 4058562945784431820814))) (node (node (lf 1187857) (lf 68723570860085) (lf 53332690001999) (lf 139650862661696)) (node (lf 119307817394327) (lf 106115691421873) (lf 1007699) (lf 119307817394327)) (node (lf 11544076420) (lf 4058707078566841466894) (lf 3162371) (lf 11544076420)) (node (lf 11215908654132681342992) (lf 9076798001593970114710) (lf 3162463) (lf 11215908654132681342992)))) (node (node (node (lf 11074117765) (lf 12282388627) (lf 14967070931) (lf 139647641436176)) (node (lf 117108257235091) (lf 139100906021021) (lf 53332689952801) (lf 117108257235091)) (node (lf 33537319477275) (lf 5839118407) (lf 17114783927) (lf 33537319477275)) (node (lf 483373) (lf 123709085556881) (lf 3162411) (lf 483373))) (node (node (lf 11208351879) (lf 34638307581975) (lf 68725987057693) (lf 117658213859356)) (node (lf 1237015) (lf 69823350956091) (lf 884772) (lf 1237015)) (node (lf 53328528744465) (lf 1794253) (lf 2072701) (lf 53328528744465)) (node (lf 11611185293) (lf 14430134419) (lf 3277117) (lf 11611185293))) (node (node (lf 10268844169) (lf 4228341811) (lf 123709890863261) (lf 123157382692916)) (node (lf 118209782145159) (lf 140200551833775) (lf 1957999) (lf 118209782145159)) (node (lf 864779649611399312) (lf 15906480269) (lf 69826438225983) (lf 864779649611399312)) (node (lf 16040468655) (lf 52232641372183) (lf 3260747) (lf 16040468655))) (node (node (lf 6493974569610265067656) (lf 68723839311925) (lf 69825364418639) (lf 139652204838996)) (node (lf 720660063086346376) (lf 869299194305052832) (lf 2023669) (lf 720660063086346376)) (node (lf 3691307015) (lf 16040714439) (lf 3227907) (lf 3691307015)) (node (lf 106114751766673) (lf 15101272279) (lf 3195245) (lf 106114751766673))))) (node (node (node (node (lf 1204357) (lf 3691421747) (lf 14564368537) (lf 3252619)) (node (lf 7674638256168252833928) (lf 68723570810909) (lf 140202833862875) (lf 139653010145376)) (node (lf 972865490711117960) (lf 106115489988768) (lf 2023635) (lf 972865490711117960)) (node (lf 100617059360903) (lf 53331750412305) (lf 3350935) (lf 100617059360903))) (node (node (lf 1105927) (lf 3557179428) (lf 1810525) (lf 105563317338136)) (node (lf 99516339658901) (lf 139101174472877) (lf 53332622835744) (lf 99516339658901)) (node (lf 6936696433977169445004) (lf 118211393151111) (lf 8389615675) (lf 6936696433977169445004)) (node (lf 1532079) (lf 1728595) (lf 3326251) (lf 1532079))) (node (node (lf 1122313) (lf 135801968320663) (lf 105181121517887267174711324) (lf 1490998)) (node (lf 47832447000599) (lf 69823216672815) (lf 901158) (lf 47832447000599)) (node (lf 10625756967207516209168) (lf 6241787981) (lf 68727664902204) (lf 10625756967207516209168)) (node (lf 1433647) (lf 5704925252) (lf 3326271) (lf 1433647))) (node (node (lf 95117487743109) (lf 12685107355) (lf 139103053652125) (lf 123157516910646)) (node (lf 18143619768329) (lf 35738356162593) (lf 17114718383) (lf 18143619768329)) (node (lf 368677) (lf 7449747535) (lf 140203773386943) (lf 368677)) (node (lf 16040583343) (lf 122609976533143) (lf 3260753) (lf 16040583343)))) (node (node (node (lf 4630585349) (lf 3691405331) (lf 8255152219) (lf 85771570872336)) (node (lf 10134659219) (lf 95509714816837451367415836) (lf 140202699612375) (lf 10134659219)) (node (lf 120407060603027) (lf 1459212463857246212) (lf 1728691) (lf 120407060603027)) (node (lf 2617548809) (lf 1712335) (lf 3244301) (lf 2617548809))) (node (node (lf 2617434119) (lf 1098981675319574676) (lf 68725718605909) (lf 138548666662936)) (node (lf 117110136316053) (lf 139100905971869) (lf 1013431976714764496) (lf 117110136316053)) (node (lf 1318945) (lf 1630345) (lf 17114833147) (lf 1318945)) (node (lf 4094042157) (lf 6107619411) (lf 3326257) (lf 4094042157))) (node (node (lf 9739988966106397196292) (lf 1107986125593821334) (lf 139103053766869) (lf 1835104)) (node (lf 10256777027746147745798) (lf 11732696719070832541742) (lf 8389500973) (lf 10256777027746147745798)) (node (lf 106113677893777) (lf 7315497029) (lf 139104127525053) (lf 106113677893777)) (node (lf 4228243495) (lf 9003002018649834406084) (lf 3342661) (lf 4228243495))) (node (node (lf 113809185431687) (lf 35738222026805) (lf 1826911) (lf 117660629778496)) (node (lf 2147688456) (lf 35738289143840) (lf 16040960177) (lf 2147688456)) (node (lf 3557138469) (lf 7449862223) (lf 1148555359906676926) (lf 3557138469)) (node (lf 4362477613) (lf 9076798002144061571222) (lf 3178845) (lf 4362477613)))) (node (node (node (lf 11074084997) (lf 12550840499) (lf 14967087323) (lf 105562780467216)) (node (lf 7748434236364146507923) (lf 139101174472891) (lf 1144036915530088654) (lf 7748434236364146507923)) (node (lf 119859250954395) (lf 117111747289221) (lf 16443416757) (lf 119859250954395)) (node (lf 2550431752) (lf 1712333) (lf 3277083) (lf 2550431752))) (node (node (lf 11208302727) (lf 1499191) (lf 53332555767837) (lf 100066027552796)) (node (lf 117110136283269) (lf 9298010295745849426076) (lf 1013430876934635680) (lf 117110136283269)) (node (lf 53328528777233) (lf 745551) (lf 17114816699) (lf 53328528777233)) (node (lf 11879686309) (lf 14698586323) (lf 3178813) (lf 11879686309))) (node (node (lf 84122371432581) (lf 4228358203) (lf 139103322218709) (lf 105565196386356)) (node (lf 118207768879239) (lf 140200686117047) (lf 16980484269) (lf 118207768879239)) (node (lf 123705863905425) (lf 14832738501) (lf 1139548160517701820) (lf 123705863905425)) (node (lf 11879702695) (lf 9003002017000365523092) (lf 3162443) (lf 11879702695))) (node (node (lf 26940249612297) (lf 68723570860061) (lf 69825498701911) (lf 117661971955796)) (node (lf 119307280507017) (lf 106115691421857) (lf 1007667) (lf 119307280507017)) (node (lf 1368103) (lf 14966989007) (lf 3187075) (lf 1368103)) (node (lf 106114751783057) (lf 123709622509781) (lf 3211615) (lf 106114751783057)))) (node (node (node (lf 11074183301) (lf 12550824083) (lf 16846151899) (lf 85772107743256)) (node (lf 99516339626131) (lf 106115557138605) (lf 53332555735073) (lf 99516339626131)) (node (lf 51131384602653) (lf 5839052807) (lf 16577650871) (lf 51131384602653)) (node (lf 483375) (lf 1843409) (lf 3195179) (lf 483375))) (node (node (lf 11208417415) (lf 34088551858214) (lf 68725718556749) (lf 123155772080156)) (node (lf 30238247673875) (lf 35738356211759) (lf 557092) (lf 30238247673875)) (node (lf 53330676293657) (lf 1794255) (lf 68727732019293) (lf 53330676293657)) (node (lf 15906218149) (lf 14698569875) (lf 3309885) (lf 15906218149))) (node (node (lf 684626317392527492) (lf 8254906427) (lf 139103322218653) (lf 138550545711156)) (node (lf 819738705199775878) (lf 864796144299327662) (lf 8523735119) (lf 819738705199775878)) (node (lf 1008894837687255184) (lf 8707854109071898083468) (lf 69827176546398) (lf 1008894837687255184)) (node (lf 12819226791) (lf 51682885648454) (lf 3293515) (lf 12819226791))) (node (node (lf 7674566190327676371080) (lf 35738221912093) (lf 12913153249393756520526) (lf 123159664394326)) (node (lf 7969714099905612644488) (lf 106115624304816) (lf 2056437) (lf 7969714099905612644488)) (node (lf 450599) (lf 16040845519) (lf 3252619) (lf 450599)) (node (lf 12953460909) (lf 123709622509721) (lf 3342701) (lf 12953460909))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a2e18e847507bd 0x926124850904a1 0x8ae11585030469 0x94605881730556) (w 0x158a346c2150499 0xea41f0468f8a46 0x151427a83c28d23 0xb4c16c81a88d27)) (q (w 0x1a5627a856285a7 0x1a5e02a805b0015 0x155e2ac84ff0aad 0xfaa2acc2070449) (w 0x3a234cc51b0922 0x1bc040469b818e 0x15a2036c34100da 0x46234ec5070a16))) (q (q (w 0x1a7e094812d04ce 0xf82350c4f70481 0x28400546a389f2 0xf6428083d08d4b) (w 0x154428583d287a3 0x81c12043d98a26 0x144c29785508d4f 0x1aae1d483c48d53)) (q (w 0x1ab604d80ab0015 0xfb61f6850707e5 0x8ba1f9c4890646 0xc541ea46af89fa) (w 0x13fc359c0b70d63 0x9ec11246b58a16 0x1ae628285508d6f 0xf4a35dc52f0aa9)))) (q (q (q (w 0x182c2ec46bd815e 0x1b060ac864e8d7f 0x1aea361c39f095d 0x1b1e15186c58a2a) (w 0x1b2629782ad0aa9 0x1b2e20484070cf1 0x19b2022c3250089 0x13d42af46cd880e)) (q (w 0xf3a368c3df0d9f 0x102433846d38622 0x1b5e204864e8dab 0x1af236cc52f0aa5) (w 0xc941f646bd8a2e 0x1b7616085628db7 0x192436fc14b0c65 0x3362c980cc8dc3))) (q (q (w 0x164e31a80af0c75 0xf42371c0a70c89 0xe7c25b46e58622 0x1ba610382268dcf) (w 0xce42d285f90bbd 0x86411746eb8342 0x2a377c0a30ddb 0xdcc36846f18146)) (q (w 0xc94005436d86da 0x1454151855486e7 0x6842c385a68da3 0x1bce28083f08b4f) (w 0x93237ac3b507a5 0x14542aa46f78a3a 0x14cc0d446f9855e 0x29c05486588df7))))) (q (q (q (q (w 0x144c1e945938b26 0x118c1a0465988ca 0x165237fc4510dfb 0x6dc0d445958b0e) (w 0x1c0e26a85568e03 0x2841e8470588ce 0x1be2383c31108c6 0xabc11747098a5e)) (q (w 0x1c3616d81a88e17 0x1c3e32e81590cad 0x1c460a6814b0ce1 0x158a389c4cb0aad) (w 0x143c12747158a52 0x14c421247178a0e 0x1c6e22d84ae8e33 0xd0238ec51d049d))) (q (q (w 0x13e41e3471f88a6 0x16962d281a08e43 0x13aa391c45f0df1 0x140c2a8472586fa) (w 0xefc08784248a07 0x35c069800a821f 0x52c05381068e4f 0x1cae28f824e8e53)) (q (w 0x1c2e10a85150e15 0x1cb606a80d10015 0x1cbe21e82870a91 0x8a2398c0b70de1) (w 0x1064288473382d6 0x1cd623186e48833 0x27400547378682 0x17407f4739815a)))) (q (q (q (w 0x1cf602e81048e77 0x8fa39fc5230a91 0x26400547418582 0x1d1605281068e87) (w 0x15a229cc5390a21 0x181c2be47478a5e 0x1d2e15681a88e93 0x1d2a3a6c16b0329)) (q (w 0x1d242ed474b8536 0x3323a4c3390006 0x33600185790af6 0x8fa2bdc47707bd) (w 0x1ac03f474f840e 0xa7415881a88ea3 0x119e233871e853b 0x161238fc16b097d))) (q (q (w 0x27c37645858b0e 0x27e04f870a8b0f 0x1c2a376c21b0351 0x14c428847538162) (w 0x1d5e21b83c48eab 0xc023acc4d50681 0x13e411f475b85a2 0x14dc0d4475d878a)) (q (w 0x11dc06383e48a6f 0x1d8629185448ebf 0xf123b1c4cb0a89 0x9f42a4476589ea) (w 0x16862d081a08ecf 0x1da6001857d0afe 0x15f62bf857d0005 0xbfa2bfc4f90789)))))) (q (q (q (q (q (w 0x6a23b5c1df03ae 0x15fc113476d83fe 0x1dbe02680ec8aff 0x3a229cc3bb0a71) (w 0xd3c2a24771817a 0x1dd610a822c8ee7 0x8923bbc2b90ac1 0x1d9e3b3827d09ee)) (q (w 0x1de61e284f50a89 0x6a22edc5db0671 0xa640d4477b8526 0x13d42a442998556) (w 0xb7a3bfc3c30efb 0x1c841134781834a 0x1e0e0dd822e8e43 0xa3c2c4f70ac5))) (q (q (w 0x12922bac5770aea 0x31c1f14577886e 0x1e2616b856a8f0f 0x12923c5c4350d55) (w 0x30c076478d88de 0x1e46297856a8f1f 0x15223c9c3b90015 0x1e5e112879589ee)) (q (w 0x12923ccc2010105 0x17ec269479b88ee 0x1e7e23283d28f3b 0xfba3d0c73f0ca5) (w 0x1afc2fb47a3876a 0x1e9624186bf8672 0x1dea3d3c1f305e5 0x6ec15a477b853e)))) (q (q (q (w 0x109c09784b28377 0x1eae1da83d48f53 0x1dea3d6c4430d55 0x1ebe182830103ee) (w 0x154c28681b70459 0x7e418247b18372 0x1ed622183c48f67 0x7121d0c3a10665)) (q (w 0x6a20e2c1ff09da 0x382276c2d105aa 0xfc23dbc007000a 0x1ee628f80db077a) (w 0x8aa3ddc0db0015 0x15b20dbc307036e 0x1ef628f82d70916 0xa5614a82a50351))) (q (q (w 0x1732152c1ff060d 0x1efe2f285cd8c16 0x69410b81750459 0x1f0e0a983068f83) (w 0x1f160208043049d 0x1f1e26f84e10dd5 0x8c23e4c0370209 0x1f2e0558107002e)) (q (w 0xc1418382d50529 0x6a414a875a8f9b 0x1d6e3e681ff03f2 0xa923e6c1f90ef5) (w 0xe5425b42a5853e 0x12d23e8c45b0f9f 0x62a3e9c3910912 0x92c12681d701aa))))) (q (q (q (q (w 0x1d1602d87448fab 0x93a3ebc2b90d1d 0x4023ecc177017a 0x6ea3edc105002a) (w 0x6ee118822f04c6 0x1db23eec50d045d 0xc0418382d105aa 0x147416b824a8edb)) (q (w 0x5400b822a8fbf 0x1c060ec87008fc3 0xc1c1178235042e 0x1f8e05783d4846b) (w 0x1f8a3f2c2d30f65 0x12da3f3c517076a 0x1614001435586aa 0x1fa624283ec8b0b))) (q (q (w 0x1e2627f84fd0f11 0xc1c18282d50ef5 0x1fb613182e08fd7 0x15ac12584e70315) (w 0xb7438647ef8a3a 0xad60d382b48e1b 0x15ac3f8c1e30495 0x1fce28e852f05ba)) (q (w 0x85434681df049d 0x1fb634687ed0feb 0x1a323c1c7830461 0x1fb411747f78e1a) (w 0x14743fb47ed842a 0x1fe60df85568fef 0x1fee16b851d0d19 0x1fce10a87f30e95)))) (q (q (q (w 0x8c23fec5370ad5 0xf403e47ff82ea 0x1405d4801806e 0x115c1e948038012) (w 0x6a416a87b2900b 0x6a23d9c2a7052e 0xada403c2a7052e 0xf520d3c1a3034e)) (q (w 0x148c2b048098032 0x19a414186369017 0x15b42738536901b 0x1f343b645378ae2) (w 0x8d418047cd8fd6 0x14142b842358546 0x6f40ba456f8ade 0xff41f9401d803a))) (q (q (w 0xfce1fd87e6837b 0x1b222b8c5090d5d 0x145c3f146af8a2a 0x1ec615687b08d93) (w 0xa1b6c47d06d9 0x15e400145838b06 0xe2c080028af3 0x6822c0c59d0341)) (q (w 0x168c0d0459d8b3e 0x167e2d882128343 0x84a2d1c5b30425 0x175c19c42138b6a) (w 0x16ce2ec83388b63 0xce22dac5dd0671 0x178419c45d78bbe 0xece2f683b28673))))))) (q (q (q (q (q (q (w 0x1742296c60d0a59 0x18242fa45d18c12 0x160630485808bb3 0xeca2d8c6090b61) (w 0x182c2c643b38c12 0x16e630585b88b1b 0x15e22eec60b0bf9 0x182c2ce45798c16)) (q (w 0x16ce30585b28b3b 0x179a2cfc6070b3d 0x180c00145df8c06 0x68630181a08007) (w 0x17a22dac6030b69 0x17e42c145e18bf2 0x175e2fc85d68b07 0x162a2e3c5c90b8d))) (q (q (w 0x17242e0458b8b92 0x16462e485908b83 0x16ba2cdc5c90b35 0x172410945af8b92) (w 0x172628a87b08427 0x12f2036c00500d9 0x13941a045e782d6 0x12341a045e98d3a)) (q (w 0xedc26a85e90bdb 0x144c22b83d307b2 0x17a618a800a87b3 0x17d610582090ed1) (w 0x17e6114822502d2 0x15522fec4870bd9 0x1c3437b46038382 0x18261a786ea8c0f)))) (q (q (q (w 0x182e25e84bf0362 0x1d1c2b681e705bd 0x35400542df8a5e 0x1bde1c884ae8c1b) (w 0xc241eb47b1891a 0x374400824e8fc7 0x7c11647e78a3e 0x1f063e082170fd7)) (q (w 0xc042e481d90352 0x4b22e4c235060e 0x1d22400c22b003a 0x1bea407c3ad0756) (w 0x6e62ab85550372 0x1bee0bd81810ed1 0x17223b4c52f0ad9 0x5d22e4c2a30a2a))) (q (q (w 0x8b4117801f037e 0x20462ab85550a1a 0x58c409c1770329 0x205610a87750496) (w 0x1f0610b87c1045d 0x7de0fe81f70351 0xbf240bc0bf0af9 0x59c2d248198572)) (q (w 0xb1c11e82c5032a 0x1c5623987149037 0x20760cc823d01d5 0x91240fc50b07e1) (w 0x131a410c0eb0322 0x8f40cc482382fe 0x14842aa482581da 0x12842b18427104f))))) (q (q (q (q (w 0x7de0fb86149053 0x12405f85831035 0x206e41280e90096 0x209630a814f0c6d) (w 0xf1240ac51f1029 0x424214882b8756 0x165c148852b04c2 0x160c00185bf0b4a)) (q (w 0x5e407580bf0476 0x6640b3816d02fa 0x4cc29e82210336 0x98605f80e88213) (w 0xa4605f820f0481 0xf0a416c1790b41 0x4bc180482f8852 0x20ce23984a49063))) (q (q (w 0x1f6407448358852 0x146c3b447d9832a 0x191c16b8652906f 0x20ee24783409073) (w 0x155241ec4f90481 0x6842de483f8a66 0x20ca421c28f1083 0xc943784833885a)) (q (w 0x12f40b6830e8de3 0x58c3ec48458976 0x1f6628f82150eea 0x2d4423c3f907a5) (w 0xed428a84651093 0x213605b800a9097 0x1322427c1b51085 0x2d41e9485182fe)))) (q (q (q (w 0x1a66191869890a7 0x1b4a42ac44f0681 0x2dc1e9485788c2 0x216e27b823e90b3) (w 0x2a42ec1330c65 0x1d4c04f801d0fce 0x191c30882150eea 0x205a04fc5150c66)) (q (w 0x205e12187e78186 0x5b440b823901d5 0x10d42544817832e 0x16042db828a90bf) (w 0x2182431c25b10c3 0x20843b2854904ae 0x168440b823e8ecb 0x149c25e8193031a))) (q (q (w 0x6842e2481789ee 0x95c166c2cd1043 0x152c431854490cb 0x145c424863890c7) (w 0x14943d24867876a 0x1522434c73f0a92 0x21b613b886b8a4e 0x1aca437c51b0ae5)) (q (w 0x3743dd46b38a2e 0x72c0e6856090e3 0x20c615c883090e7 0x16ac2d9830b0791) (w 0x4fc0d8887303ea 0x14842a94875827a 0x21d243bc2af0a2a 0x128443b847908e6)))))) (q (q (q (q (q (w 0x7342b248758996 0x16bc0fa88778396 0xd2424e84d30bfe 0x4f409f81b110ea) (w 0x127436c8652893b 0x217415785150996 0x17ec41585b0893b 0x12941a4836509a6)) (q (w 0x127432848758952 0x1d7224ec1b110ea 0x27c18182b902fe 0x4f409982af025e) (w 0x1d7626b86d8813f 0x217409f809f0c91 0x135c1698836813f 0x13407748758db2))) (q (q (w 0x21ee2d985e490f3 0x20ac43d88790715 0xd9424e84bb0616 0x7a404f84a9094a) (w 0x20ae26b82d2893b 0x194243dc87b0715 0x17742d5449d893a 0xd2443ec1f509a6)) (q (w 0x16c43ce487f8362 0x2206425864a8f3b 0x2204319488390ba 0x220e44186509103) (w 0x21ca3cec1b10f39 0x216e0e581c910b6 0x22160fa85810b51 0x12ea441c49d1105)))) (q (q (q (w 0x6c42694887868a 0x17342ee88451113 0x222e1b2838b0bca 0x1304446c19301dd) (w 0x222e44583450692 0x173a447c3230681 0x8ba448c30f0b0a 0x21e44454893842a)) (q (w 0xfba445c4a9094a 0x12ea44ac3b507f2 0x22661a288978692 0x222a44dc04b01dd) (w 0x19aa24ec883093a 0x16142ea488390ea 0x9742cf85a09117 0xbfc14f8536913b))) (q (q (w 0x1acc438489f85ae 0x22861da83f9112a 0x13340fa85af0671 0x11e42a28873035e) (w 0x16be291873f08e6 0x192441c82a105f9 0x228e09f812f10ba 0x1d940e581c90489)) (q (w 0x16ac0e481f48ecb 0xc3425c8579032e 0x39c05f80c30792 0x228c3bc81b10eca) (w 0x7a411085af0ecb 0x229609e813f0266 0x6c4442825909f5 0xc0b68196914f))))) (q (q (q (q (w 0x9142de80e70186 0x72c0e4828b0522 0x149420888a7033e 0x6c426687a510d2) (w 0x22ae0e5823e9153 0x6bc27b8817031a 0x205e2a58545097a 0x229c43282910765)) (q (w 0x22142d485270a92 0x16ea1d9c1b103ea 0x15240b6828b0afa 0x39c06184f7032e) (w 0x7241488245047e 0xecc148c19f0396 0x205c0d888a9066e 0x4f445285af1146))) (q (q (w 0x7a41108133027e 0x16bc13986ea8b53 0xd9439f81af10e6 0x151426684730952) (w 0xe2a2d7c8790a46 0x149c2f08545099a 0x205e0fa88850b5a 0x229626781af0a95)) (q (w 0x229e266830b0975 0x22a62d285e10715 0x205a435c27310d5 0x205e2548365114a) (w 0xa2a456c8950cc5 0x16342dc80610242 0x3bc025838b0bca 0x8843d288690826)))) (q (q (q (w 0x221a2c6c4a906ca 0x67c2c645b9899a 0x12a42dc88a5102e 0xd94454458d8b52) (w 0x205e43584a90b72 0x205a3dfc7bf0715 0x16a4452858d03d6 0x12742d485af10f2)) (q (w 0x21dc12b88848b1b 0x1d922d4c73f0d1e 0x4fc09981e90442 0xcdc1d945af827a) (w 0x218c2d685e10716 0xa421d9c8a503ea 0x4fc09983b3114a 0x16bc45185b9027a))) (q (q (w 0x128409f813d0b52 0x1274452858d094a 0x1322148c1e90442 0x72426343b38062) (w 0xc2c407449d839a 0x8aa2c6c3c50792 0xa8c43a45a98ef6 0xdbc26245ad8a2a)) (q (w 0x19023b2c3690b5f 0x224a40bc2a30542 0xeca434c5150546 0x220432843b3805e) (w 0x22061a2830e90eb 0x221e28a82a30ee9 0xcd619b83350715 0x105c1ac84910681)))))))) (q (q (q (q (q (q (q (w 0x1aec36c8883066f 0x198433585150546 0xd4426048838cd2 0x1e7425e48a9869a) (w 0x126c44688a9115f 0x6a2458c479081a 0x2f434648b380d2 0x14ac2b182b901d6)) (q (w 0x147c0d68193110a 0x6c443e48b590ee 0x85428f824a90fb 0x22a443e84bc916f) (w 0x21dc09e88b510fb 0x21fc44684bc916b 0x211a43fc4a710ee 0x2fc2bc4847876a))) (q (q (w 0x64c07540c38186 0x5b40fa85ab0186 0x216c09e887d035a 0xa8c41888288187) (w 0x22d433486610a2a 0xa4424d849f0186 0x8cc28685548187 0x22c443c887e83eb)) (q (w 0x1e72061c0c30522 0x4fc446449f86a2 0x11e424f84bd0b57 0x1e760618291081a) (w 0x20a644485a70bfd 0x20a424f82bd0e29 0x20a425e449f897a 0x127c1b38565057a)))) (q (q (q (w 0x1e7425385ab068e 0x7bc0f5813f0522 0x14ac2b140c38186 0x10343d2449f857a) (w 0x20c6433866c8f3b 0x7d242dc3510975 0x145c33d41f58a2a 0x21f628b884690cf)) (q (w 0x1aec329487f8cf6 0x109c32885150546 0x223614880c30c92 0x2232458c3b507ad) (w 0x22a43ce45ab8b56 0x220421485b28f3b 0x17342ee88890982 0x129c454838b0bca))) (q (q (w 0xda426445cd8f3a 0x129c1b184c88bbb 0x3bc0c885cd0bba 0x16ac44d813f03e6) (w 0x223409f80c30522 0x6460c880ee8187 0x11e425383670abd 0x173615e82ee8b57)) (q (w 0x177628b83b51091 0x18ca3cec0230015 0x10f42eec64b0bba 0x223621384351093) (w 0x30a43ec87d0cc5 0x12f2061c291111a 0x1bc41e94291899e 0x5d2378c3f10d66))))) (q (q (q (q (w 0x7c2ab888d89ae 0x1e3a454c88710d2 0x14842d5478f8092 0x22e60258582916b) (w 0x12f2424c4271091 0x211245dc167036a 0x17ec147843b09a6 0x95c2c085b70b96)) (q (w 0xbcc45d82f105e6 0x5b4025819a8b03 0x147c450867a908b 0x22f60e784c69143) (w 0x160417888bf83a6 0x210a2c0c2211092 0x10dc21a82571176 0xbcc17888bf0442))) (q (q (w 0x219a2c0c0c30b02 0x147c37848678a2a 0x19b433083b507f2 0x230628f868c8de3) (w 0x2c26b853100d9 0x28c42b85570aaa 0xed41fc82a3016e 0x19a443e82030746)) (q (w 0x1bc446086150cc6 0xc5445848c390ce 0x36c434800b0cda 0x219c43e887f01ba) (w 0x2136426866c90fb 0x11c02687711185 0x36c426887c8ee3 0x219c33086f101ba)))) (q (q (q (w 0x20c440b87d88de3 0x212c334483190ce 0x20c641886370cc6 0x1bc642484270de1) (w 0x1dc416a877b0fb1 0x109c37880ef10ce 0x20c408d86471092 0x160421380c31092)) (q (w 0x176c41385aa8de3 0x22541bd83408ee3 0xed4282853107e2 0xf3c188855507f2) (w 0x219c32883b507f2 0x1942413c0e9017a 0x19f2413c8270546 0xa8c35d8555116a))) (q (q (w 0x209c433867b0bb6 0x984324878f0afa 0x21242ee842d0876 0x109c06186f1108a) (w 0x1c2433a442d8b02 0x7940d4443b8ce6 0x14cc26b80850606 0x1be42ab83a30406)) (q (w 0x19a431b8615104a 0xb4445946f1902e 0x80c17e808705aa 0x190430d814f0746) (w 0x21c28a87d8810f 0x205c023804d0de2 0x30c324842701de 0x10b421b84350b02)))))) (q (q (q (q (q (w 0xd9c40d8564810f 0x10ec2ed8479094e 0x1e3c21386390afa 0x194c2d585da8877) (w 0x20960fc81a89037 0x1aec37c85211035 0x9843c7857d0ca2 0x190a40dc8171136)) (q (w 0x194435d881b0ee2 0x9843c7857d102e 0x145432847719136 0x226c130843b0ee2) (w 0x10cc21b8429010e 0x30c2c0842d086a 0x4cc2ee4087884e 0x192a216c42704c3))) (q (q (w 0x10b4043443b8a2e 0x160609f8648885b 0x194c18182b90ac5 0x14cc41285dd902e) (w 0x155c37c84d70a42 0x1772299c12f102e 0x183c10185550a42 0x205c32886bb0a66)) (q (w 0x1454097813d0266 0x10b421a85810ca2 0x21e21380870936 0x2f400583f90db5) (w 0x211c05b80a301d2 0x21c32584a508de 0x19ac28d88ac885b 0x16cc2bc8473017e)))) (q (q (q (w 0x1302299c0bd08de 0x10ec216457982c6 0x3bc024858c885b 0x12a425283651136) (w 0x10b436dc0870bbb 0x22dc1018614885b 0x98421647719072 0x158e23c856284c3)) (q (w 0x228c41c88b703ed 0x95412b82410ac6 0x16ec0ca828b02ee 0x15242be81b50972) (w 0x13e427a83ad0a8a 0x39c2c683c50792 0x4fc09982210092 0x191a0fbc845027a))) (q (q (w 0x158e42e82a10eea 0x218c3c7c4b90791 0x66c0b3819902f2 0x4f43b888a29037) (w 0x148c3c785448ee3 0x6640bb881b0ee2 0x4cc11081f70336 0x1f043804827827e)) (q (w 0x90a380c775102a 0x13e4378881582fe 0x4cc02380e7078a 0x80c30e40e7827a) (w 0x1bc440e81088de3 0x39c0cd81630ac6 0x145404f86bb0e02 0x4cc41388170ca2))))) (q (q (q (q (w 0x9842c0813d027e 0x39e04380c3085a 0x21ac14088bf0b39 0x30c32482f305e2) (w 0xd942dc838b0bca 0x13404384a9094a 0xd143df410981de 0x73c42742619102)) (q (w 0x10b612b81950982 0xcd424182c31085 0x16dc2de85d90bbe 0xd942168167051e) (w 0x16442f5433584ae 0x1861a580610716 0x104c08580030b2d 0x3a403081210116))) (q (q (w 0x134130833504fe 0xbc412b80ef0092 0xd94422822105e6 0x30c32484a9094a) (w 0x1f62001c109010e 0x63c26440618876 0x174419084bf0117 0x134130838b0bc6)) (q (w 0x12941b288450092 0x42607784a90b72 0xe2c2f2853301d1 0x984024889706ca) (w 0x42e4228365009a 0x2284085406180c2 0x3bc23780610546 0xc25484a50212)))) (q (q (q (w 0x18ca001c0870186 0x1a641a0406188ca 0xf541ab846a8213 0x48627287468217) (w 0x98628a82ad0eb9 0x1b62001c6db0005 0xa8c28a85ad066e 0xcde2c08002866b)) (q (w 0x194c1da83f90211 0x192c319845108c6 0x5dc3b841098266 0x4240fb881b0332) (w 0x4cc07380870442 0x30c19b8003027e 0x194419a86528213 0x39e19b80e70212))) (q (q (w 0x13cc18184dd0eed 0x132c30883a30406 0x4bc43a85230a8a 0x4261e0813d0266) (w 0xcd6136873f102d 0x192c0fb878f0335 0x27a0fbc5230a8a 0x192c32886110406)) (q (w 0xcd408481f7027a 0xc19b80e70266 0x1a4a001c0c3010e 0x1baa043c3450692) (w 0x9cc2e6409f8692 0x7ac0f785a48187 0x42616182f081cf 0x14da001c0030c99))))))) (q (q (q (q (q (q (w 0x147416b889f03fe 0x1ce039808083ef 0x1ffa19ac5c5059d 0x145c10c80a30f06) (w 0x3741f843378d66 0xcca1a2c51f064a 0xd41a083970622 0x1a641f583f1091e)) (q (w 0xd2e19283b50a36 0x984209c70d0ad9 0x9fc2d2442d8a5e 0x120e15e82c30877) (w 0x14da260c49f0dd5 0xb4c3fe453385a6 0x224a2b1c1ff03f2 0x160628b82a1016a))) (q (q (w 0x13222c8c20d0481 0x165e0bf882306d6 0x16b605e831b07d9 0x16de1c783970681) (w 0x175a2dcc2c10d1d 0x20ba2dec47908e6 0x13dc3a045c58756 0x174621a84a48b9b)) (q (w 0x12921c4c3890951 0x7fc41245d9887a 0x178e13082d28bbf 0xfd22f2c50d0461) (w 0x20a2f5c0bd0636 0xed435941fb83f6 0x1b6e05183d48d27 0xcca378c7eb045d)))) (q (q (q (w 0x3741f64701806a 0x148c2af475d864a 0x1dde273856a8ee3 0x1efe26a84610d51) (w 0x8b23ecc2190465 0x14242a986f1111a 0x127417847eb8a0a 0x1ffe3b284a68ffb)) (q (w 0x8fa40dc0330641 0x90a40ec2bf0306 0x16842c187e7030a 0xd8c26241858b4a) (w 0xfaa3ffc7ff06ce 0xc341e44825891e 0x20be13e8546904f 0x20c622a84490681))) (q (q (w 0xbba2bbc1390aed 0xdec19448478582 0x26c02a800a9093 0x41a425c101020a) (w 0x6da426c05b0156 0x8d20dbc2d3053e 0x14743c842358a2a 0x1ece3d9876c909f)) (q (w 0xd02431c0d90201 0xdc08148678736 0x132c25d4875849e 0x21fe06c83ee90fb) (w 0x201c17f84ef0db1 0x41a277c79109ce 0x1c5c1f8488d80ae 0xb4c180471781b2))))) (q (q (q (q (w 0xd40834897854a 0xc540ba489f8202 0x228e3c181749143 0x1fc2456c517045d) (w 0xed41f847f183ce 0x228645083d09163 0x62a277c5e309dd 0x119435d48b3807e)) (q (w 0x3142c248b58552 0xdb41ba48b78182 0x8c420188a086db 0x22860eb818a86eb) (w 0x229417948c38492 0x122437b48a58502 0x23161cf84b48def 0x10441e248c787fa))) (q (q (w 0x841e948c9881a 0x8643ce48cb879e 0x3a2466c22b045e 0x4fc07448cf8266) (w 0x234e273856e91a3 0x12ba46ac4050d79 0xf4246bc39f07fa 0x12ca46cc0b3062a)) (q (w 0x12342b748db874a 0x14bc39148dd89ca 0x2386289880491bf 0x294096801301fd) (w 0x23961c984b491c7 0x239e1f7837b07e1 0x23a61e9835707a9 0xbc2085c10b07a5)))) (q (q (q (w 0x1041f748eb83e6 0xc9c1f648ed87d6 0x16e623b85b8864f 0xed41fc851310ad) (w 0x144c054879e90af 0x23be14382248f3f 0x23c6213812f0949 0x155a479c50b0aa9)) (q (w 0x122c463435586aa 0x8641de8096918f 0x13ca47ac0d30136 0x35c19348f783b2) (w 0x1c6247cc489064f 0x144c45a4719890a 0x121c29a8424916b 0xddc1bc856e91f7))) (q (q (w 0x23f61db88fa86f3 0x49a47fc0a70201 0x4e4177490180ca 0x1541bb83329207) (w 0x13ca482c0d707da 0xfec37a490786f2 0xeec1f746f5815e 0x242e02a81049213)) (q (w 0x35443a490d81aa 0x243e0a082f290eb 0x8c2488c51f04a5 0x1c5a489c0af0a2e) (w 0x1c5e28f80370072 0x1e8a48ac33d0929 0x2bc43447a38a3e 0x4862468120922f)))))) (q (q (q (q (q (w 0x90a48cc0590665 0x1ac09446a38d46 0xf3418c491b88ba 0x103419c491d8042) (w 0xb1c375435186a2 0xabc31c491f858a 0x248e0a086109243 0x1dfa492c13f0c41)) (q (w 0xeec38c477f886a 0xe3443347198896 0x213e386884e924f 0x15440e082630351) (w 0x17d411242638aaa 0x146c1dd88248beb 0x1cbe291872e904b 0x3f2494c407020d))) (q (q (w 0xffc1f6492b80ba 0x1154369492d81b2 0x14b62eb852c8da7 0xf5c497c4270e7d) (w 0x145c057822f04da 0x1a4e1fc86929263 0x1aca499c48b1259 0x1b3c1f04935880e)) (q (w 0x1c5e38b81048d9f 0x8c249bc4d50db1 0x142c1fa49398a1e 0xee419b493b8ae6) (w 0x24f6097878c866f 0x225c15287e50ef5 0x11640a984b6854b 0xc0a3f2c39f0806)))) (q (q (q (w 0x1024373414f829e 0x1c4e13687128dcf 0x201244bc4e7100d 0x144c202845711e6) (w 0xdde1bb84b6900b 0x12da223c347088d 0x15ea479c39f0806 0x13d62d5836309ea)) (q (w 0x12d21aac45b06a9 0x247249fc157074a 0x145c37a491d86ae 0x216628b88588deb) (w 0x1bda48dc1511235 0x1474216494187fa 0xd2e1fc834a885b 0x20423f5c4fd0fd5))) (q (q (w 0x1e0c1ba48118a2a 0x21e21f808686eb 0xdd2277c51509dd 0x5ac37443758a2e) (w 0x10a421983389287 0xabc3ee86f8928b 0x1f762898465016a 0x65a4a3c49d0329)) (q (w 0x21524a4c1810092 0x734263446188c2 0x215606380ea839b 0xab626b82ad0aad) (w 0x112c4a5c45b0681 0xe7c20184ae929b 0x254606083e0929f 0x3044a9c31d0e91))))) (q (q (q (q (w 0x12024aac69107be 0xf4a240c5b30bee 0xcae39883d70656 0xf5e28d83bb07e9) (w 0x17de064820f0485 0x255e21f87730785 0x402446c0ab1119 0x1a8a4acc0d30136)) (q (w 0x228c489495b818e 0x194a451c0af0a2e 0x18ca4aec64d08ee 0x12c209bc611026e) (w 0x122c1fa437786ee 0x1174259495f8a36 0x10c1f649618736 0xe41f64963807e))) (q (q (w 0xc5448c4965806a 0x11ec23e86ea9233 0x25a6104822492cf 0xd1e25383470949) (w 0x17c24b5c4170925 0x111e22385b58b6a 0x134a2f8c4170929 0x5ac38f84bd069e)) (q (w 0x16262ba858892db 0x14b24b7c47d0ac9 0x14b627d858d081e 0x1f0a2ecc1390bb1) (w 0x22042514295852a 0x11bc25585cb0c5a 0xc7c2b785750b1a 0x208c2cb84c909ba)))) (q (q (q (w 0x109c28d862b0bee 0xc0a251c17f025e 0x5b425d84a309e2 0x13bc28e8625097a) (w 0x1b6426586c70bc6 0xfba251c2a30a2a 0xfbe1de851f01b6 0x154c2ab853108d1)) (q (w 0x15d60b5822689e3 0x140a2c6c8970f21 0xffc25b45038a1a 0x259402245cb82b2) (w 0x9322f1c0d712c6 0x1f0e287850701b2 0xcd23d1c0d90f45 0x100439d41a18342))) (q (q (w 0x11d423885da866b 0x225e22187969103 0xf422b9c70d0ae5 0x25c618a80ad080e) (w 0xc541e880150665 0x81c063824092e7 0x25de4ae868e92eb 0x1d3a4bcc50f0d91)) (q (w 0x5fc0cc497b82fe 0x92c459824c92fb 0x25fe2ae82449167 0x1e1a4c0c9351145) (w 0x1f224c1c24309f2 0x24400547c9807e 0x85445140218042 0x228e06683e28123))))))))) (q (q (q (q (q (q (q (q (w 0x1e1a4c2c785047d 0x232a41ec0c7107a 0x261e22b8513076a 0x13244c4c3dd0489) (w 0x1d9e21a87669317 0xc824c6c13f05e1 0xa04375488b9116 0x1624027498f84e6)) (q (w 0x149421785448b13 0x264e06c82489323 0x26124cac46f1309 0x5fc16088511312) (w 0x26262918546930b 0x4024cbc42b0f8d 0x5ac11149998152 0x26761d383c49337))) (q (q (w 0x88a4cfc7e70b41 0x137c2af49a18412 0x7bc0cd49a388f2 0x30407549a582ce) (w 0x5b418684be934f 0x60418f84c89353 0x22e645c80ee8303 0x26ae2d0817d0af9)) (q (w 0x260a4d6c2b90add 0x260e063802d0056 0x26be16182bd0b49 0xe224abc3a912ad) (w 0x32c2be43898872 0x26660a589989363 0x1d5a475c14111d5 0xbca35bc6b709f2)))) (q (q (q (w 0x440cd44838906 0x161418f83e28eaf 0x964176431f916e 0xf0a12ec5a304ba) (w 0x138a42dc30b10b6 0x26ce26384c906d6 0x181444484bd031a 0x127a4dac49d0bfe)) (q (w 0x137c2d2833908f6 0x222425e818d098e 0xc7c2c185ff136a 0x22260c081eb03de) (w 0x974222840f09f5 0x26de18f85830be6 0xda42dac5b50889 0x30434883e31192))) (q (q (w 0xf141a68221136e 0x6041d483c7061a 0x255418e85ae936f 0xea418f89b98672) (w 0x63c14886ea863f 0x59c3e349bb82f6 0x26ec4dec4c7032a 0x120429184fb0422)) (q (w 0x269c34883e306d2 0xea4217831f0182 0x22dc4dc49bb8302 0x26dc098843101d2) (w 0xf141a681811376 0x26de1d483c7061a 0x64c4648369115d 0x3044d3869107c6))))) (q (q (q (q (w 0xc341e2834d1112 0x13ea444c3a9078e 0x12f4305853f0422 0x1a441f1819306d2) (w 0x10bc18f80c1134e 0xf141a681811112 0x7ac1d483c7061a 0xa3a444c9b70327)) (q (w 0x263417982571176 0x10dc21a8193027e 0x3042c185bf078a 0xc3409f80e9018a) (w 0x88444483a9078e 0xd8c21485da8327 0x129c1ef8347094a 0x133c2a348898752))) (q (q (w 0x5fc2fb8748915f 0xd3418689830e93 0xf141e388551192 0x1a441d4878706d2) (w 0x64e0c98787818e 0x18dc31c88171151 0x2154157881090ab 0x109c218842f0ca2)) (q (w 0x21561d48193078a 0x18e2454c2a31241 0x248632186370ff6 0x26a442d8855063d) (w 0x1a4406280c10752 0x260e362867490ab 0x26de226845d0681 0x185e30b88db0ce1)))) (q (q (q (w 0x21a4443801f0175 0x185446d86669373 0x185c222811b1372 0x185e21383c10a7a) (w 0x1a120a3c49b028d 0x51c3da861b11b6 0x16c42cd85ef0c2e 0xda4097849b0672)) (q (w 0x269c1f180e9009a 0x109c18f80890182 0x64c07283c51192 0x26a40c0885508de) (w 0x25120a3c3a910b6 0x126c23a80e9116e 0x3aa0c9c3a9078a 0xc7e45b85850092))) (q (q (w 0x51a019c033032d 0xa8c40841478f0e 0x185e2f784448b37 0x158230dc1530c9d) (w 0x3c07747878582 0xf1c1e281930936 0x22ec14641938752 0x195c0b582290412)) (q (w 0x8a413c896c8937 0x13ec24d864502d6 0x160c2df8445081e 0x5ac2a182288937) (w 0x215632285438bce 0xf1c1a680c50936 0xc7c2ff85f3078a 0x46c34880c10752)))))) (q (q (q (q (q (w 0x120e24182f092db 0x26ee24f89a781ce 0x26fe0b5827b0451 0xd3424d86490c8a) (w 0x17fc2f980c5078a 0xf1c34880c1063e 0x150c31a449b8752 0xea41e2849b0f5a)) (q (w 0x2104146449b92da 0x8a43224543835e 0x226c0cd864905d2 0xf1c24d800f0022) (w 0x134a24dc1470752 0x179c0b58229036a 0x1a4445b85ff0c8a 0xea41e283c7069a))) (q (q (w 0x17ce1d483c510aa 0x8a4104811f0a85 0x150e1728645044e 0x21063b8836b0dd5) (w 0xa14420883905f9 0x89c114820904da 0x7242a1842f0c8a 0x440cb819b03d2)) (q (w 0xf141e3812f069a 0x126c2f9804b1136 0xea434883df018e 0x17fc269449b828e) (w 0x8a410588bb063e 0x19142f3816b044e 0xea41e283c7069a 0x51c1d483c510aa)))) (q (q (q (w 0x150e2c185a2863f 0x11f429189570671 0x51c32245a388f6 0x7242d786ea828f) (w 0x8240d781970336 0x66c0a382270452 0x3ac1a6801107ba 0x12c1e283c71192)) (q (w 0x461d4849b063e 0x1a44062830d12a9 0xf142198429078e 0x4600881930752) (w 0x15400e87d90015 0x22a447180ff025a 0x1b540a680a70a2a 0x7633886390ce6))) (q (q (w 0x3340a3c08d09f5 0x64e1ef80310dba 0x18840c9801d0cad 0xea42078431085e) (w 0x109c34880bd0022 0x26944d74193861a 0x4d408f804f05da 0x175c2c580e71376)) (q (w 0x22ba08fc49f0672 0x47c30b419b8502 0x59c0ca411f8b62 0x192418e811e863f) (w 0xf7c018834d0022 0x47e18686910752 0xdac19c81470b09 0x47c01887710a46))))) (q (q (q (q (w 0xf7c1e2834d0326 0xea41e3830d0d22 0x187c46f862e823f 0x51e311862d0c62) (w 0x160c2c289b504b9 0xbb20c9c4fb011a 0xc40c9425d851e 0x9720c9c34d07be)) (q (w 0x834073819502ce 0x16fc0bf84fb0472 0x740c980c90b06 0xf7c0188427017a) (w 0x1f441a0401d828e 0x18d4204814d06ee 0x51c00e865d0cbe 0x102c2078431085e))) (q (q (w 0x109c34880110752 0x44310401d861a 0x4bc0c682ea828f 0x134c37384c7097a) (w 0x9c412f864f09c6 0x13ec296819d033e 0x180404684450c92 0x16cc2c285ef0bf6)) (q (w 0xd3421383390b62 0xf1c1868031078a 0x1fdc31b41938752 0x51c18e8192833b) (w 0x47c1e283c7003a 0x64e1d483df0d22 0x39c17688bf059d 0x13ec32485270a82)))) (q (q (q (w 0x175c2e38585011a 0xea4018831d0672 0x254a0cfc30d069a 0xc41a6819f0192) (w 0xc3434883a907be 0xf1408f8193003a 0x18ba00ec3a9078e 0x212a08fc6230b36)) (q (w 0x64e0ac8409109a 0x2f40c9859b0d09 0x1c3c37341938d22 0x4408f81930cba) (w 0xa84400411f85ca 0x18cc0cfc0a70327 0x1c440cf425d82b2 0x1914172825d0c7e))) (q (q (w 0x7408f87ad0c42 0xea41e284270022 0x47e053870a803b 0x10dc30f84270df1) (w 0x26f212ec4350c5e 0xdac2eb80e70986 0x127c12e85210abe 0x18c212ec6270852)) (q (w 0x187c157825d0d8a 0x109c00886230c5e 0x10dc21a83a907be 0x18e408f866084bb) (w 0xb9c4b7428f8ce6 0x1bac1b1836b094e 0x1baa167c49f03d6 0x664175c31d02f6))))))) (q (q (q (q (q (q (w 0x127c4d282cf081f 0x59c0cb4431851e 0xb1c162823d0b4a 0x160c4a2836b12de) (w 0xc421880c90b0a 0x10a434883a907be 0xb3a218c437086a 0x243c02742cf83de)) (q (w 0x2514175858b1176 0x13e214831d137a 0xc4147849f059e 0x10a434883a907be) (w 0xa3e2188437086a 0xb1411e831f0b41 0x129c4b78077058e 0x15f44a2836306d6))) (q (q (w 0xa3c06485890b0a 0xea41ef80310862 0x269420740778d22 0x13c24f83df069a) (w 0x1dc32b849f059e 0xea41ef8031069a 0x13e18684290d22 0x1de321811f0cd5)) (q (w 0x1dc13086f90339 0x2f432880770a5e 0x19cc4548982833b 0x8fc0c684bc851f) (w 0xb3e07382e7041a 0x1694176825b09f5 0x6640bc823d0476 0x16244d284d3059e)))) (q (q (q (w 0x17fc14788890282 0x3242c2857d0b06 0xc41a68427033a 0x10d434883a907be) (w 0x1914027830d086e 0x13e1a6801104ba 0x182a0cec00f0ead 0x13843e389bd02ce)) (q (w 0x5ec164425b8986 0x14ac12d84c70aca 0x171c2c2808d09f6 0x10a401883a9128a) (w 0xb941d483df0d16 0x59c0f8819484b7 0xb14163823d0b42 0xdac253896f0286))) (q (q (w 0x15f44a2859906c6 0x4412d80c90b0a 0x1a441d483df0062 0x18c20a1c2e5086e) (w 0x96e311862f0946 0x9320cfc14b033d 0x1b1c321425d85ae 0x96c322819f0c82)) (q (w 0x109c008830d0286 0x13c21b8435069a 0xea41e283c7003a 0x13e276824c803b) (w 0x155c0fa84cb0af1 0x199c39186368287 0x85438e41f58a5e 0xb3e0a686e6851f))))) (q (q (q (q (w 0x1842173c7090c65 0x1dc318431f82ae 0xf7c01880cc86c7 0x1682066c6910752) (w 0x9e411441ed83da 0x82c2ba43df82ca 0xf1c1868943019a 0x76008801d0752)) (q (w 0x97203cc0790b11 0x147412940cd8a3a 0x10fc21785da84bb 0x7b60f881ec881f) (w 0x7b40e48589032d 0x26820e4c57d0b42 0x1e40cc41ed84ea 0x7c6416819480f3))) (q (q (w 0x10a6328845f0c65 0x1682218c1690dd1 0x83411c823b03aa 0x8ee36886448473) (w 0x97e11f825f09f5 0x18d2222c4350789 0x16a4322449b9242 0x14ae20488c48947)) (q (w 0xca167c45f059d 0xa40cb4033805a 0xbe01983e3005e 0x1612019c6fb098d) (w 0x89c18683510416 0x5ac1e283c70bce 0x82c1b488a286a3 0xf1c1138351061a)))) (q (q (q (w 0x15b21a8c16b0752 0xd42296c51d05ae 0x441d4816b005e 0x120a1a8c943003a) (w 0xd02241c1f3026a 0x1506225845b0242 0x14aa2afc20d09f5 0x97a2bcc6230e1e)) (q (w 0x149c2af425f841a 0x162636086208abf 0x162e1f183690901 0xa2a2d4c2bf0b49) (w 0xbac4a345af9176 0x19c40cf863e85d7 0x12022d8c62d0cba 0x73c40545bf881a))) (q (q (w 0x21cc0ca85c783a2 0xbac2d245ef8a46 0x14fc26784fb0422 0x14fc27d42eb897a) (w 0x162415083008a7f 0x126c2bc86491072 0x16fc1b483e3017a 0xea421f801d08de)) (q (w 0x109c21a84430b62 0x126e00883510d56 0xf8c2a384b905d5 0x13ec108808d0b5e) (w 0x84a2bcc5d70a46 0x12e427d854704b2 0x17042bc8585005e 0x126c23e85230b46)))))) (q (q (q (q (q (w 0x110c21f83c7061a 0x741d486ab081a 0x1d942df421386a2 0x1aac3c588a7003a) (w 0xbae2eb82ea84b3 0x23429f898f0a8d 0x148c2f782eb07c6 0x158410887c685d7)) (q (w 0xbac0b389af09f6 0x11f42eb85230752 0x1aac00e840d114e 0x167a108c21304b2) (w 0x12e427d854704e6 0xf1c186857d005e 0x11f429185db0422 0xea4355840d04b2))) (q (q (w 0x84c4538351003a 0x84e48f84808423 0x966108817f0bed 0x14fc2af81c90471) (w 0xf8c25e857d099e 0x103c1b4837106de 0x741d4802f0afa 0x1aac12c80110422)) (q (w 0x13dc2a34239861a 0x51403c81cb047e 0x16bc1b2837102f2 0x16ec20785a100c6) (w 0x742be858f0b32 0x441a88435114e 0x59c18686ab04b2 0x84411c855f0972)))) (q (q (q (w 0xda410940638752 0x32c0be83e3048a 0xea411c816700c6 0x103421a8211114e) (w 0xea41e3801d0d56 0x157c0e481f080c7 0x18a03cc57d099e 0x1e2031c3a90f6a)) (q (w 0x752017c4b9005e 0xdc41b78179057e 0x160c20785a101ce 0x26142c540798afa) (w 0x59c2af80790196 0xea4186802f097a 0x18c10888a70022 0x96400e840d086a))) (q (q (w 0xbe1d483c70d56 0x15f2000c0010e91 0x11c444080010302 0x166c328400188ea) (w 0xbc1a886490c8a 0x1942031c6ab084e 0x10b43124079805e 0x1da065c46f0c62)) (q (w 0x10dc32280cb05ce 0x4432886ab084e 0x7423b802f06a2 0xc34185800080ef) (w 0x1dc00e83a90786 0x7418680008197 0xf1c065843300ee 0x47c0fa40018752))))) (q (q (q (q (w 0x104a03bc3630c66 0x189429786af0a3a 0x32e31186310c5e 0x103403b84410901) (w 0x109c06580790eca 0x11bc01780010d56 0x19140088351003a 0x216c2da401186a2)) (q (w 0x120c18f86e680ef 0x193c03b84410bae 0x401783a9028e 0x11f4355840d084e) (w 0x60318011003a 0x5fc26e89ad1315 0x194c008c46f1046 0x18c4c28001003a))) (q (q (w 0x186c31940018002 0x14743868536803b 0x18e11a8644805f 0x1de284821705bd) (w 0x169203cc4f70445 0x1522065c26f04f2 0x524308407980f2 0x96c31341458c66)) (q (w 0xdec1be8568828f 0xdfc249417d8652 0x19a20e4c7690f22 0x102448641d58c1a) (w 0x7d63ad864883e3 0x1d6a108c87305d9 0xc4c199421382a6 0x13c3f64217872a)))) (q (q (q (w 0x2182111c2150f06 0x8e60e98235836a 0x23c00280d50175 0x96627484f28177) (w 0x1a6a12dc13101d1 0x11dc34742e7827e 0x7460e8856085d7 0x11a20a8c15111b5)) (q (w 0xc7e1ac830d882e 0x1a9a108c2c30421 0x5041c543518582 0xdc63e2800a86c7) (w 0xdee21f842f0dd5 0x21921bfc26d1031 0x25d412183a9839e 0xf1e15d85a88787))) (q (q (w 0x8a21f1c70d0391 0xa742aa440f801a 0xc040ec81b88827 0x12b440841b9860e) (w 0x1dba183c2a30b92 0x4f443c4433827a 0x120613682288883 0x120e125876b1165)) (q (w 0x191224dc2a30c89 0x139c42744ad89de 0x179a158c29d0562 0x1b62274c2290e26) (w 0x31c323431f863e 0x13fc088842489df 0xb044bd41118a02 0x15e61c384a68a7f)))))))) (q (q (q (q (q (q (q (w 0x462024c04901d9 0x123c1eb457d8842 0x16161fd87a287af 0x1b822c5c3f7130d) (w 0x10042f1458f8236 0x168e0d888288b33 0xcaa2b9c51d0ae5 0x85403b432b8a2e)) (q (w 0x7360c181cc80ef 0x161e28a82af0b0d 0x20422d4c287112d 0x211a2d7c2af08be) (w 0xa6c3e045b18272 0x5642e4429b8a2a 0x1d2c41f81a88b6b 0x5ac27445bf8a2a))) (q (q (w 0x82e105822689d3 0x1962060c0c101d1 0xf422edc0a10772 0x432545e3803e) (w 0x14bc30186a88bdf 0x13430845f38a26 0x168c25e45fb81de 0x180e289864a8b47)) (q (w 0x105221dc2710875 0x105623d83af0a52 0xbca306c00f097d 0x6b613c8229035a) (w 0x104e28984650825 0x1220dcc1530371 0xebc43d40c5818a 0x10cc1f086cf06d6)))) (q (q (q (w 0x6e21f2c47707ca 0xc2443e41b98552 0xbbc15e80e68553 0xac4382443385e6) (w 0xcec19e84928c2f 0x18b61d783e08c37 0x5e43a7465988f6 0x25c4005465f858e)) (q (w 0x115c373467181aa 0x1a460ac87b28d17 0x201c2a782fb04b1 0x141c28489808d5f) (w 0x1b5610388148d8f 0xbfa36ec44f0d75 0x1b72370c6d91056 0x191c28e81c90b1a))) (q (q (w 0x126428983db1072 0x241c24946dd8ab6 0x153e2b7844f0a9e 0x1b7632489430db9) (w 0x45400381750945 0x177c0e4850904d6 0xf6c37082d303f2 0x126436c84d70a5e)) (q (w 0x126c35d844f0796 0xf3a08ac513116a 0x153c28386a90552 0x6a416984e70b1a) (w 0x144c15382970bbe 0x7243f5864484d7 0x135c35d844f05a6 0xf6c24c826b0db2))))) (q (q (q (q (w 0x163208ac1150a26 0x1442135c2a705a6 0x99428842a7876e 0x113c1db85f30566) (w 0xaa629785130392 0xace330827b0c6d 0x139c2aa84130551 0x144c0e48791089e)) (q (w 0x68c3c042a98a5e 0x128e0ac868a8827 0x9622a7c45709d1 0x96614b88070bbe) (w 0xa5e28e870d0551 0xaa622b84030f61 0x85444386f102e9 0x2bc11745558546))) (q (q (w 0x16d62da86208b1b 0x115c479812f01d1 0x144c3f181428dc3 0x50e368850b0546) (w 0x191c368c0c70dc1 0xab42aa85b50dc3 0x194a2dac4570a26 0x1be6057840507b2)) (q (w 0xaa41a08487129d 0x115c37c86310f7e 0x1c2620183d88df3 0xaa408988fd0681) (w 0x28c3df84570fba 0x190a089c29b0e12 0x31c089867504b6 0x44c329425b8fba)))) (q (q (q (w 0x238428783748227 0x23c05c42a988ae 0x100c1ca84ae8e13 0x1c4627584f28e17) (w 0x1b62389c2ad0b7d 0x5ac25e84cb0902 0x50c47885c88903 0x175c4d34143815e)) (q (w 0x4e4319471d9066 0x10ee21d82f28e47 0x1aa43a4c4cb0979 0x109c27446a982d6) (w 0x4bc3d94757894a 0x1b7433a866b0eae 0x1b74240895c8dbb 0x120628983db1286))) (q (q (w 0x120432981150cad 0x88408a86488903 0x191a08ac4810ca6 0x11dc3ab812f0f66) (w 0xf92240c9430c92 0x50c31043e5818e 0x129c1f281438c8a 0x21721f2c477068e)) (q (w 0x50e32281430fba 0x1204324847707ca 0xab42aa864687cb 0x129421385130c8a) (w 0x120423b814308ee 0x25c4048414387ca 0x4540a186488123 0x119435441158c9e)))))) (q (q (q (q (q (w 0x4544df86530c66 0x208c2cb84e28287 0x7bc1f2c59d0c02 0x71c17782f30576) (w 0x194c362871304da 0x109c00884a48903 0x1f7431981390902 0x722008c6450ca6)) (q (w 0xa5c32a41c9854e 0x147410a81c8852f 0x191c386852f0a26 0xb941ed85f3052e) (w 0x147413083e28393 0x72422786470c8a 0x50c008865307b6 0x6342634011822a))) (q (q (w 0x8fc261857a8287 0xb0434a85650f0a 0x19c407f418d88ee 0x17405484650bb6) (w 0x24943238633080e 0x26fc3ab812f1246 0x26920e4c18d08ee 0x22742a181670c1a)) (q (w 0xb0c01884fb011a 0x14a438a857b07c2 0x13d438e8447075e 0x14f425384a5068e) (w 0x72423b849f0002 0x24430f4297831a 0x1912153c6350c6e 0x18415383e38fba)))) (q (q (q (w 0x72414b813f0272 0x193c08a8011031a 0x18606088b88023 0x182060c0e70875) (w 0x18624f80c10302 0xaf42ae81430c15 0x22a060c2f305de 0x3a407784bd07ba)) (q (w 0x30413685570996 0x22e030847b08fa 0x25e2060c2c30ff9 0x22da08ac58d080e) (w 0x7bc179404b8096 0x1264008414384fe 0x32606489b0831b 0xd020e4c42d0c89))) (q (q (w 0x103c077427f876e 0x1a2c2a7870e852f 0xa9c2a78622854f 0xf762518648854f) (w 0x1972207c5b50c4d 0xa9a216c6671286 0xa9e0c680110dc2 0x10b421dc54f0c89)) (q (w 0xf74008418d831a 0x1b442da866087bb 0x4415383dd081e 0xf7642386f8854f) (w 0x2bc402826d0c8e 0x96a207c12f01ca 0x96e17283dd108e 0x189431b80610225))))) (q (q (q (q (w 0x103c408826d04b6 0x23cc0978713038e 0x1f7422b894f08de 0x18600882a7031a) (w 0x63605784050551 0x4212dc5550c91 0xab412d42a78876 0x115c0308513054e)) (q (w 0x22c31940618022 0x63431081130182 0x4bc030843b0fba 0x46008845711e6) (w 0xbb2030c3b112a1 0x1fe42df408b8586 0xff41f541138e96 0x10d42a4418d8916))) (q (q (w 0xed41fb83ea84b7 0xbec3f884f2854f 0x13542ab8503100e 0xab628083ea8553) (w 0x26aa161c00d0329 0x60c26343b182f2 0xf7622586c28307 0x1842207c0110c95)) (q (w 0x10c129413b8276 0x12141fe83dc885b 0x186443c862a8877 0x10ec0ac815b025e) (w 0x111e000840e8877 0x121c296443b8876 0x10ee21d87b28897 0x26e223dc4cb0bcd)))) (q (q (q (w 0x115c255867707de 0x17242d7859b060e 0x68c0c54307881e 0x147c06d804f049e) (w 0x19da240c21d0012 0x103c240865b0a9e 0xc8c1f54481860e 0x162c05c88e089eb)) (q (w 0x196a1fbc3b507ee 0x115c0dc83f709d2 0x103c24086030c96 0x432641b9860e) (w 0x13d21fbc1b9060f 0xd02240c48907fa 0x109c4ce44f58e0a 0xd041fe86f70902))) (q (q (w 0x21e427486128a07 0x56c281845b0b36 0xfdc28f843b025e 0xff43e944e98372) (w 0x14a63e883410a07 0xfdc1fe843b09d2 0x1f441ca82a889d3 0xfdc1fe851f08b6)) (q (w 0x1abc23d85528553 0x142c28089b90c46 0x120428183ef08be 0xd0424486f7071a) (w 0x147c1fe84e90552 0x10ec0dc83c107ee 0x146c3a341b98d22 0x5643e9894c8553))))))) (q (q (q (q (q (q (w 0x219c2e543f787fe 0xfdc258848506ee 0x23921fbc3ff02b2 0x1fa41a0443b8912) (w 0x12c627e86b888bf 0xab21eec48507b9 0x146c0c642ad89fa 0x13a618c8332831b)) (q (w 0x1bdc244845712ca 0x223c00589270682 0x18822a1c3fd07ba 0xfdc05e812f01d2) (w 0x207a1fbc3fd0fa2 0x1bcc2a8454f8a0a 0xfdc26a854f0962 0x2c1fe845b064a))) (q (q (w 0x1406f43f78a86 0xfc420e84948963 0xa04179454387da 0x122c3b441ef83de) (w 0x17430845558a36 0x1222b2c1070abb 0x36c04b40498766 0xfaa2bdc3bd043a)) (q (w 0x198a2c5c5090a1e 0x19ba2c6c6650002 0x86c2ef45af8002 0x16d645983050437) (w 0x19e22dfc08f01c1 0x16722e5c0010022 0xc8440785d304be 0x12f40d8819484bf)))) (q (q (q (w 0x8342ce45db82ce 0x138c1d986010486 0x222a12fc00104be 0x91411f802d011a) (w 0x5fc0e688bf12fa 0x1a740c6408d84be 0x1afc23f45f38916 0x180e24582a888ff)) (q (w 0xf121b4c3690dd5 0x11543e743ad875a 0x184e136892e8c1b 0x13121e2c77d0789) (w 0xf42311c4c71036 0xac075463588b2 0x195628b83ce8057 0x23b231ac4050c69))) (q (q (w 0x121447646578912 0x1fec01f87de8cb7 0x2bc456403f842a 0x19c645f87fc8cbb) (w 0x190a345c1410f4d 0x8c2f14691887a 0x13e376804e8bc7 0x1b6a34ac1bd0681)) (q (w 0x6c417946a98a2e 0x24c09346af836a 0xa1c11446b9811e 0x46620d81188d7f) (w 0xe2a354c3b90d51 0xe2e25484a506ca 0x2422368c7c10bbd 0x11441e946db890a))))) (q (q (q (q (w 0x18d605486348dbb 0x145c1dc80a307a5 0xf4c00c87928dc3 0x116431a889f020e) (w 0x21c2544019829a 0xcfc2354087886a 0x29407f46358676 0x1bce00280b88ddb)) (q (w 0xbfa1d8c20d0761 0xb1c430421b8436 0xe1c25046f7858a 0x25e10f8096870f) (w 0x1bda10fc51f10fd 0x1a843c346f78582 0x1be619d89148d43 0xaa20a7c203029d))) (q (q (w 0x1dc2387c4e50922 0x1cfc12b85450472 0x93a11cc5230d1e 0x1c7628f821d01b6) (w 0x8e2056c0ad1011 0x1d5e252813f0266 0x1092379c0090de5 0x1d1a010c3cf0042)) (q (w 0x14bc2b6826303ce 0x1ba2131c51303cf 0xc3a006c0ef001a 0xefc20c400f801e) (w 0xefe1dd8754861f 0x8543c186070fd9 0x18a4000862a879f 0x152c0e5809e8833)))) (q (q (q (w 0x229443582f305de 0x8d612b8234813f 0x54221dc15b0875 0x6c42a346078916) (w 0x1dc22a3c28105da 0x1bba3a3c68f03a6 0x115438546ef8a2e 0x1b4e20186d28e17)) (q (w 0x196a225c5350895 0x145c08a43bb8776 0x196e06a8716822b 0x1b9a295c1590a55) (w 0x1b9e0ac852b082e 0xe0a38bc4430c65 0x68c15a43918722 0x14942068548856b))) (q (q (w 0x1d564558194881b 0x8aa3adc7c70ee1 0xe940fd47658156 0xd9c1b2877083f7) (w 0x17405789288ed3 0x1bb602d86ec8edf 0x23623bec8030315 0x69c3b5478188b2)) (q (w 0x75606881d48ed7 0x1e16056850f0f95 0x23520eac1d50cd1 0xcca3c3c3b70892) (w 0x5c49c478b8b6e 0x2b628b80af015a 0x854055809b06e1 0x179627f85e48f23)))))) (q (q (q (q (q (w 0x1e4e06b84011215 0x3ba395c2150e55 0x136a025c0e90096 0x26220e1c1c306ba) (w 0x8e21aec4cf1176 0x1054252873f023a 0x1d1a08ec4770856 0x55439e441588ee)) (q (w 0x1cf609f885e899f 0x22ca18bc31707a1 0x1abc4c447478fe2 0x1d8411a85488d5f) (w 0x122449642358a46 0x27e04f84a88f47 0x98e131870f08c1 0x10e425083490a89))) (q (q (w 0x20e03580828693 0xe9c12185eb0991 0x146c13144f989f2 0x21442d6824484c7) (w 0x256a2d6c2c102fe 0x1b422f5c0c712fe 0x19fa368c2a30a2a 0x1e9e291867704b6)) (q (w 0x154a0bcc1790ea9 0xa94322425984b2 0x1eb63bd86448eab 0x15821a6c34d0ee5) (w 0x1736160817f0b9a 0x6123b9c0110ca1 0x195c1a040bf817e 0x7f418141858776)))) (q (q (q (w 0x10d440b41fd853e 0x10dc33d46578c76 0x195e32b843d0cf7 0x14062808507079d) (w 0x1ece15085710d19 0x1e12042c3a50109 0x3ce28b80f701e6 0x244a07bc20f0761)) (q (w 0x130c3af43b1842a 0x1e1605986b08ebf 0x1e6a3e0c5350681 0xdca32bc2a10cae) (w 0x43e29a848f021e 0x1a9c12181cf1355 0x115437246a7840e 0x1f3e20480af0dcb))) (q (q (w 0x1eae28b88cd0f55 0x23bc143843d0f29 0x10c01b83328f2b 0x1f4e245802e8fa3) (w 0x2304124876b009d 0x22ca124c4ed0a3e 0x69e0d382b704ca 0x18c210dc21b0905)) (q (w 0x132c076862f1312 0x1f3409784ab06be 0x4c10d826d034e 0xd041898217008e) (w 0xe7c244848507ce 0x1f4c27683fd0a3e 0x84c12480d9017a 0xd6426d40138372))))) (q (q (q (q (w 0x1d1c10a81a684cb 0xe7c0dc82fb09e6 0x2504153846c834f 0xcec19f82a78912) (w 0xe0a15bc4eb0e4a 0x18a2189c3230912 0x1124074862f0ef2 0x1b6c25780bd084e)) (q (w 0x13641898341090a 0x1c415b84f30996 0xbe427682d705aa 0x86c097815902b6) (w 0x84c28f80050eda 0x1c61fe839f0372 0xbd40e082b709e5 0xe7c0dc84ed05aa))) (q (q (w 0xbec2da42f58a3e 0x68c15b41f983f2 0xe7c0dc84f3034e 0x235a0d3c3050a3e) (w 0x6e40e082650026 0xbd40fc81a68027 0x1d1a0d3c2130a3e 0x122c3de856f0a1a)) (q (w 0x69a0fcc51f05ae 0x7e428f821b0026 0x4c17a80708027 0xa9a009c21303f2) (w 0x1c619d833f0646 0x1cca0d3c2870c65 0x431d82a7850e 0x19dc2d4863c856f)))) (q (q (q (w 0x4c3288213056e 0xca410b42b78372 0xcec002840900b6 0xbd62f7864c842f) (w 0x56c2f788790c31 0xadc32287cd025e 0x85e00982170832 0x115415bc32912e5)) (q (w 0xe7c19d82170806 0xd0210bc013000a 0xc4e16b844b11ba 0xe7c1a08449056d) (w 0x230a15bc403000a 0x179c32242f985f2 0x136c0df8025016e 0x13cc19784cb0386))) (q (q (w 0x14ac25a87b705f2 0x141cf884906fa 0x100c18a82b70372 0xade3f08644804b) (w 0x194439f826d050e 0x109c0dc86330ca6 0xc5401289730666 0xc4c1cf84030f02)) (q (w 0xbe60b5857e804b 0x9417a432f8cee 0x18ea009c013042e 0x1e82012c63d0002) (w 0x1f343224217850e 0x1944319821706b3 0x23cc21387e50372 0x56c09785fa842f)))))))))) (q (q (q (q (w 0x85e17a8313042e 0xc021bec4990b11 0x1a3c15c854904da 0x1ce408043018a46) (w 0xc0431781d503e2 0x23cc25a842708de 0x6e411b865306fa 0xc4c10b8403073e)) (q (w 0x223a0eac01305ea 0xff406d87b90db6 0xeec34a41f18a3e 0x85e28f83fd01ba) (w 0x75410b81f10015 0x136438841d58026 0xb4427682d50bbe 0x7e427542178676))) (q (q (w 0x68c0ff84d909e6 0xe7c0dc82130492 0x1b920dcc8710676 0xfc07041f98806) (w 0x5640478709092e 0x1f94385860d03f2 0x38619e833b0806 0xbd2109c1f70c89)) (q (w 0x78c3c440e181c2 0xee412e86d30316 0x1fec05c86f3043a 0x7e40ac849705ae) (w 0x100c3f2870b0c1a 0xcf40dc80e105ea 0x4e00981d50676 0x2e609381190259)))) (q (q (q (w 0x8a2070c5c30591 0x46614289890366 0x19143ab84770005 0x18cc2c0864a824f) (w 0x19140938435087a 0xd243ad41278ca2 0x1cfc1448277023a 0xc6208ec43d0a46)) (q (w 0x62c3ae87d10df2 0x36412787f50802 0x1d920d9c2150a3e 0xe3c2a141b982e6) (w 0x10040c581b3064a 0x147c06c824f0fea 0x23fc09b41b3842a 0x6e40d941d5825e))) (q (q (w 0x1fd4027877b0cba 0x156c10a851f01b2 0x52c048863a809f 0x10d421e85930202) (w 0x133c0ea84a5084e 0x1914310804f12ba 0x52c0c941b38ab6 0x10d421e85930c76)) (w 0xc9c645084e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,712789),(1,99512312578073),(6,247727118711201797),(7,1459212463857246217),(8,16980287575),(9,15101075639),(12,73752777004220176993034388),(14,106113677393948),(16,41543324325933788479261859339272626310),(18,117661972529180),(21,21442154643463),(23,140202632208556),(25,495427847800897540),(31,1148524020133961863),(34,7932847631706153353351),(36,2147688455),(37,224855966613529),(39,67707778867666274435145855),(48,51682885181459),(49,1139516819335446580),(54,4422080338314117699579800034803847),(56,9298267022367435382940),(57,515045322516465967765447049350),(59,9408979010356273127603),(60,563000534983155748),(65,62871706577752443885592718),(66,8301827554674377605256),(67,563003285440143392),(69,571992890830880815),(70,171520757711092200590857220945054854856708),(72,990909028292272281),(75,7748474768760792842387),(79,309514329667076999896604573728),(86,7969952806079227306117),(92,56826376431345253139759244),(93,7822243731756700311687),(95,143617669132005410184198545412),(96,69823350824992),(97,572025876515348512),(98,47830903496711),(100,1787976884513071108),(101,1819489987679658030),(102,1148524020133937302),(112,14462535618802949210158),(115,222105711362097),(121,7859128211055597133957),(123,247726020004995076),(132,571992890025566240),(133,5111771402567281864138860839272596),(135,77077138554231571340304516),(136,9039904516195933970589),(137,1139531664151920805),(138,959374485387387033),(140,69827377405997),(142,314474552489441283483764162589),(143,1139511323186667673),(144,1148557009711014095),(147,76169447903162647200563225),(155,85771571437601),(157,79169199546393),(161,35737148063773),(162,88520953921552),(163,5608377720134768689176),(167,869299194304897169),(168,1013431976714281105),(188,30239925592100),(190,9408965512753007091846),(192,712711),(193,7382425647),(194,74357239914028594649202823),(198,1148541614467727558),(200,26940652388377),(201,64080189571907267121094708),(205,68727664549933),(206,4630904837),(207,990898033041580185),(208,4648863265240792809516),(211,85770296074293),(214,35737685041184),(217,37222765360352202257117573681460445208),(219,9408708777335462297748),(221,623995531359238162279860240532),(222,123709488226454),(225,16913375373),(226,8818412965326952366220),(228,1148557008100057140),(230,3691388975),(232,572024227046481959),(243,9408979023553902657756),(246,68723436593188),(247,68723839180832),(248,1013428127350055059),(250,100616052645952),(251,1148539963723669685),(252,123709353992340),(253,8301823051074750234764),(254,7121298995898500776081),(261,3557064723),(264,572024227247915055),(265,1148539963723669556),(267,9371882850879840706743),(269,1107991623957446839),(271,8191327264458147291289),(273,76775866442592144233513108),(277,103366241058964),(282,314474552304838721562902642716),(284,38388006882171850487922716),(285,1139548159443738676),(296,99517413433477),(300,76473782561670215486791873),(301,563017030140862524),(302,9408695262138332397718),(303,171520757690792459222008105886665492709380),(304,140204712566957),(305,1148557008100319445),(306,138554371711148),(309,1148557009710751933),(319,117112150016204),(327,1148518522441482390),(328,8388976676),(330,1013416030843027613),(331,270245116848054277),(332,103915996954781),(333,16980074677),(334,139100905914525),(338,140200686035104),(339,8389042205),(340,1148557009174118615),(342,1103503968993730758),(344,1148557005885464733),(345,7084369465202650300469),(346,1135012671898640540),(347,103363288014900),(353,26390829277189),(358,4648867771589467684908),(359,139103321694361),(361,140200686117036),(367,77078356160941473930887350),(371,436896996973273113),(373,572025878663061566),(378,1753300),(380,6174711861),(387,1753173),(390,8265145769249046364316),(391,9076897084084910964883),(395,8117540287063461625989),(399,5172640920343794502787276738101404),(403,8191327264457945718919),(405,8117526774614909689990),(407,963886874664550453),(410,7932820611758193541265),(411,118761551470739),(412,224306412503116),(418,972895731106373767),(419,53332622811168),(420,563017030140936269),(421,140202162692231),(422,68727664648261),(424,571992890495377430),(426,9335065929974206136480),(428,106115154313268),(430,8523849773),(433,101553347880813606199631905),(436,28715308972093318854197292),(438,38387453479846891496267846),(440,9076694401208206639236),(441,118210855846020),(442,8302025742197456257172),(443,1013430876934627488),(444,140201759989950),(445,37782363340203724858834988),(447,869291495843684413),(451,436900847076106257),(452,563003284902903825),(453,12396648917279309037584),(456,8781663611061588770958),(464,8302007719553615929480),(468,4648867771589668995111),(470,6174711827),(472,959367338091905177),(473,188423),(479,9335160520960483451058),(481,20937105661722705870220209271324483606),(482,68725651447868),(483,1819489987813892140),(487,74357940782199410422628500),(488,990910679573102740),(491,1148538315932745878),(492,9408979012007151444116),(494,1139534415481471191),(495,4362510381),(497,139102516387892),(498,567485442577252396),(502,999917878962077846),(503,999917878961954963),(505,968391031027835033),(507,9335065929423644672132),(518,68725852823612),(519,16979255380),(521,105565935550637),(522,572025878663061551),(524,117661972496408),(532,123709890199580),(534,74356280566225577106915463),(536,3691421701),(537,1819524072808611872),(541,8302007728900203356305),(544,6509764625),(546,68725986992210),(547,2072663),(559,68010047315149916877668502),(560,139103053717710),(563,139103053660317),(573,1941557),(575,3542202753600629358668),(576,1108009217821393103),(589,139101174472756),(590,401455),(591,69825297129531),(593,1139534415078629529),(598,1148557009710751796),(600,819738705199775877),(608,314465183056012789434441646124),(615,972883632652992657),(628,65289816615538114251784324),(630,106115691372716),(631,100061396803607),(632,626471413061271037147977580700),(634,1139530566318129309),(636,9076798001585446117414),(640,7785390790851347792020),(641,123709488226464),(660,9335065931074456182944),(661,123709957873817),(662,1148555358832697527),(665,1148553159809441964),(667,1148553159809417388),(668,9076897082985130975410),(671,69823350890549),(672,1148557009711014109),(673,628947897159993720095716720790),(675,563017027993190445),(679,1130522268155822230),(682,1148557008301646014),(683,139104060407996),(684,4026982453),(686,10268778512),(687,68724980146231),(689,1148553160883183793),(690,972865490711117840),(695,140203706269886),(696,135802303979668),(697,9408965508355497320620),(698,434226),(699,436900846606229533),(700,436900846203306001),(701,968374535534575763),(702,122608030015634),(703,50583239565348),(705,222652312633348),(706,999917329071923353),(707,139100368904339),(708,106113677393944),(709,999917878962077875),(710,117661972742198),(711,88521223381056),(712,34088820334614),(714,3350807),(715,647223),(716,999917325045055623),(717,139102986444981),(718,216057927548972),(719,14646976032994075500562),(720,217707194990636),(721,4575134835740774875172),(722,222105241501740),(723,224854020571180),(724,68725181423645),(725,572024229395554336),(726,8191327264452576288823),(727,117660629770304),(728,4685909879624235933725),(729,216060075294796),(731,1786065),(732,4686035998007800373303),(734,1824027674583752780),(735,963853893275656326),(736,3350845),(738,53332421550148),(739,69827377356839),(740,139101174407328),(741,139103254085719),(742,69826370871351),(744,563003286044188704),(747,222657145061452),(748,563003286044024861),(749,368678),(750,436899747094331417),(751,12953534641),(752,3318097),(753,990910679572848773),(754,138000857333908),(755,884789),(756,117111210000518),(757,4685972942113311342617),(758,1148541615004664012),(759,1736791),(760,1144037465621504206),(761,1148548761964437702),(762,2213848004917117108228),(763,47832447107091),(764,270245117787734022),(766,140202833862860),(769,1148557009174143191),(771,9408852908468738433169),(772,32946549349750620708782124),(773,3320765245927780106276),(774,1013428677710028960),(777,121508719485053),(779,1148557006959206557),(781,123160269340877),(785,179227778007118),(790,51683154124822),(794,1135030266232430748),(810,8117540287063797563573),(811,5111692165034522428958342495526944),(812,69825095983126),(813,7969961814378463568007),(814,959370086871089305),(815,69822679785519),(824,4362461216),(829,9298113844446847803421),(837,53330676514833),(838,1107989974220185750),(839,69827377741886),(840,9371648620263943970909),(841,118211795656837),(843,10268852361),(844,1148536666665402575),(845,47832447057945),(846,140203706269907),(847,66498963579883003948712076),(848,4685968426419525967894),(849,423386197419933718),(850,959353042293014660),(851,17531453764975202066907140),(852,972894630655205523),(853,6174728277),(854,99516071190662),(855,4686035980413802225696),(856,9002984002601855647877),(857,972894631594729605),(858,1130522268021465221),(859,436895897461628957),(860,6936696433976968110220),(861,1148557009576755388),(862,8117540287063797440665),(863,68723033800733),(864,106113677860960),(865,123709958095064),(866,1148557007965880501),(867,135803981701273),(868,7969952822025031950489),(869,119307280056404),(870,977386682524008512),(871,572017632124526614),(872,139101174407345),(873,1099002018432434381),(874,3691421718),(875,14563876960),(876,1148557009576886460),(877,9076811514592278274198),(878,73752555643291296035217556),(879,106113677860892),(880,990910679572979859),(881,86321931657268),(883,123709756547225),(884,3691421732),(885,3320765255823988736044),(886,7969714102104837243013),(887,117110606307475),(888,1098981675319574661),(890,990910129817165977),(891,38385719337267581029810204),(892,139653010940109),(893,261232970260692996),(894,995415378712182941),(895,121510330744989),(896,7969930297429825085575),(897,139102986543292),(898,139101979771037),(899,972894631258988691),(900,6641530511650326749316),(902,140200551833772),(903,140204712845519),(905,139102986346670),(906,69825498669118),(907,85770296336469),(908,1139534415481462938),(909,9335065933273479381197),(910,118209782268051),(911,557109),(912,46733808017444),(913,85768417058849),(915,118207768879236),(916,7969862734086948462728),(917,968374537346662550),(918,100615582834820),(919,572025878662783005),(920,117110136283270),(921,491573),(922,972894631258988692),(923,8043753310768690602132),(924,117108257235078),(925,7969714099905612644497),(926,4612122914325856264217),(927,69827377725500),(928,571992890495352870),(929,707149264137011332),(930,972865490979594373),(932,1941540),(933,139100905971886),(934,3557163046),(935,34088551882790),(936,62871706505693199774892168),(937,1139511323186667653),(938,140200685862964),(940,139104127500494),(942,999917878961954951),(943,38387490386845836119433241),(944,69827377856604),(945,130300517498972),(946,846776246755074181),(947,563003285440045109),(948,69827377635407),(951,959366237170901137),(952,69827377872990),(953,14295203927),(954,1098981675453816996),(955,1148555360443285679),(956,68726725247061),(957,106115557138606),(958,7822203205407703498901),(959,563003285440069692),(960,1013428677709635717),(961,1098977826827509908),(962,9002984002601855721605),(963,1013430326977274009),(964,1148552611127369911),(965,981903479311728776),(966,122602056810528),(967,59929558425637),(968,9076694401208408023189),(969,118208238657671),(970,68725986730013),(971,68725651243061),(972,7674624745369370738828),(973,572010485164728352),(974,108312969494662),(975,9335025395928627650713),(976,139646366089276),(977,8302003220901925413017),(978,4649007398023202455628),(979,67707742059715729851859004),(980,1013431975908450337),(981,65289927318511757412171910),(982,106115557081140),(983,869299193835159697),(984,1148541614803321039),(985,58337681383412115457622164),(986,68725181661213),(987,117657945956485),(989,968374535333134468),(991,140204712829133),(992,140204578554060),(993,968389931113570457),(994,1107994922022486151),(995,4685972943763988234284),(996,972869339471618183),(997,73752444805181622010978437),(999,1013427027905519769),(1001,1148541614467506348),(1002,9076653868811560558745),(1003,105011884302430),(1005,972865490711134341),(1007,1148524020133937318),(1010,123709353894045),(1011,1787959290313760772),(1013,139104798343349),(1014,628947897897755379059177734292),(1015,9408965481964600967302),(1016,1108016912255041711),(1017,1148557005885464757),(1018,1107986125795221654),(1019,1148518522441531542),(1021,1148524020133961878),(1023,6510207008),(1027,139101174472878),(1029,69827377872958),(1030,9297978754048064987190),(1032,139102986404021),(1033,11207573540),(1038,35737819299887),(1040,175375997321260),(1041,901175),(1042,1148538315999994054),(1043,6174711813),(1047,563017030878896181),(1048,123709890928846),(1050,572010485097603104),(1051,1148557008100319422),(1052,106115690905654),(1053,1148540514956067020),(1054,391851654649405465),(1057,37478951172067865758367772),(1058,3221430277),(1062,972877036053012613),(1064,573495),(1065,73752592536779443454517405),(1067,139102651064525),(1068,8117540287063797440645),(1069,5704925261),(1073,7969961814378463568020),(1076,1139516820879220884),(1077,68725651284027),(1078,68725651234845),(1079,9408965508355497582782),(1081,69827176046639),(1082,74356907723996135383269511),(1083,69825296998447),(1084,2147688465),(1085,405368501919383568),(1089,64986478234349958525878326),(1090,2361444477154332344336),(1091,1139516820879220900),(1094,7969808679346279424133),(1095,119861197504711),(1096,3099395315889243996164),(1097,1098981675453816980),(1098,1108007568553975958),(1100,663629),(1101,2147688453),(1103,972865490711117959),(1104,11879637126),(1106,563000535318634528),(1107,8389304397),(1112,9076770979996407218326),(1117,499757),(1118,7382491183),(1119,516143),(1120,968378385771700374),(1123,140202833797280),(1125,9003002018649834406021),(1126,9002898420463094104198),(1127,53328260309014),(1128,53330676228118),(1129,140202632265903),(1130,8302025742199402438809),(1131,123709958095063),(1132,990910679572783237),(1134,140202833731774),(1139,9076770979996205965462),(1140,9002984002601856114836),(1141,53330676531217),(1142,9076798002144061571207),(1146,968373436022988947),(1147,1071986467646464175),(1148,8302007728900203028615),(1149,9408852908469007302810),(1152,56825417187140972093513861),(1153,436884902144081949),(1154,65289927291495658212761735),(1156,9076798003793396162710),(1160,7932955736241568268438),(1163,9335011874132817518745),(1164,7969952820925654245509),(1165,8301958157414907936913),(1166,14832672917),(1167,38386715538020300621275180),(1169,79171347292193),(1170,83569393803297),(1171,15101280465),(1173,720660063086346385),(1176,527425932573040691432200855677),(1177,9408852905718818726041),(1178,959382181498790021),(1179,1148557009576632508),(1180,1098994319703179412),(1181,631423777755100336306609701014),(1182,122606351818844),(1183,1013431976445812881),(1184,123709823836367),(1185,450613),(1188,2416123911),(1189,1139534415615705294),(1190,139103322218702),(1191,123709958095061),(1196,7969961813278951940243),(1198,139652338819167),(1199,9408852905719624155286),(1200,1013431975707672733),(1201,999917878961823879),(1202,999917878961578119),(1203,38386900045993434027507756),(1204,4027015221),(1205,1008928926910300366),(1208,120960574496901),(1211,9371909829592087273534),(1213,4161200181),(1214,3691380744),(1222,436884902143983641),(1224,68726725238869),(1225,968378385771577497),(1226,1004372540053184550),(1227,314474553005963631645853958188),(1228,7969952812676565639318),(1229,4026966066),(1230,14160724053),(1231,17531453733450004876681220),(1233,69827176439887),(1236,696325),(1239,1819524072808636460),(1241,201219083976742),(1243,123709890871453),(1247,4362510365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743369,get4 s2743369 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743369 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ac09b87d70f65 0x6e6097855b12ba 0x80c347837f0e7d 0x4bc0dc80a7026e) (w 0x6cc2038193094a 0x1884027855b12ba 0x18ea053c0130c8a 0x12940c9c435087a)) (q (w 0x257410a865d0367 0x16dc27941b98ab6 0x24449a8265076e 0x2420eac00b0f4e) (w 0x2463cd8657084e 0x85412387f103a9 0x92c3bd80d101aa 0xbec17b87a70d8e))) (q (q (w 0x6e4136829f0122 0x13c10a812f0296 0x1dbc0c9854883ab 0xa843268091026e) (w 0x4da048c52304da 0x13b40dc82fd0406 0x5ce396876502e6 0x46c0cf84270471)) (q (w 0x25740ea809102e6 0x1944310804f014e 0x191400982e5024e 0x13e009864f0ab6) (w 0x1eea048c8a105fd 0x136c040861b00b2 0x2061d184f30386 0x42c33f80010cf1)))) (q (q (q (w 0x57c07880f501b2 0x1e24285841f0102 0xbec27381e10fde 0x244150829f0ef6) (w 0x7dc3fd803f0fbe 0x85434382d7054a 0x3d408581b2814f 0x3c6097865101e2)) (q (w 0x107c078808102bd 0x1fbc3c4846f0a16 0x85415281f70ff6 0x177c14f84ed0542) (w 0x78c0f081870526 0x13442ce40818ef6 0xdac27186010b66 0x21b429284c70992))) (q (q (w 0x190c21e854b0a92 0x1dec0e380810d12 0xa8413680a702ee 0x2043ef86528103) (w 0x2443ef4081842a 0x20432982d7007e 0x191410a8013009e 0xb5c1cb8216807f)) (q (w 0xccc029800a809f 0xf2c0af83710746 0x13c27889170dde 0x24743f5817509ae) (w 0x166c37882ff0246 0x221c43485c90da2 0x85401f85150546 0x20e201fc0130c8a))))) (q (q (q (q (w 0x16dc27984dd0ac2 0x8dc2a985210a62 0x135c16885df0572 0x17bc197404f89da) (w 0x109c17c864a8103 0x155c0278513007e 0xb5440384ed09ae 0x109c23d8556809f)) (q (w 0x5600a800a8123 0x13e027851f0435 0x204053c0110c99 0x172c33f40818122) (w 0xfc02780808123 0x13c1368732809f 0x10e44cb404f807e 0x3862ce80e08103))) (q (q (w 0x10ca078c26f12d1 0x20ba07ac0c10196 0xa5431b412389ee 0x57e14085a6824f) (w 0x1912091c1230449 0xa6409640038006 0x864051823282e7 0x61e238862c8147)) (q (w 0x67e1a086ff062d 0x3de12080f70489 0x1b720d9c7ab0c89 0x9c437541b9876e) (w 0x71e063864c8387 0x216405b85e31271 0x7561b7847e816f 0x7de09984370bb9)))) (q (q (q (w 0x12c2101c2a10c89 0x14843b14007800e 0x1cd210bc56909e6 0x1bc432242258152) (w 0x13fc28583d48473 0x12dc24688308483 0xf741a04247896a 0x99619189048493)) (q (w 0x1a82138c6af135d 0x2d432242778582 0x139c47b856a8513 0x86610c8644852b) (w 0x5ca150c42b0949 0x4c40d640b5816a 0xa8e155864482e7 0x1912116c22d0c89))) (q (q (w 0x94432242318462 0xa96346864484a3 0x1912117c22f0c89 0xa7c32242938526) (w 0x2be0578644853f 0x1912119c2330c89 0x2c4322422b8456 0x26e04d86448163)) (q (w 0x1912055c0ab0c89 0x88428c42ab8a2a 0xb4628b86448593 0x191210ac2150c89) (w 0xabc32242fb8d6a 0xbf635e8644855f 0x1912180c7290c89 0x1d4c32243138eea)))))) (q (q (q (q (q (w 0xa6614c8644862f 0x1912197c6c90c89 0x1e0c322433d87e6 0x6ee0dd864486d7) (w 0x19121b8c74b0c89 0x1fcc322437d8fda 0xee63fb864486ff 0x19121ddc7f50c89)) (q (w 0x1ebc32243cb8f96 0xf9e441864487ab 0x19121f9c8c10c89 0x1b14322426184c2) (w 0x10ce4498644883f 0x191219bc3370c89 0x1cc4322444b8d66 0x6de0db864488e3))) (q (q (w 0x19121bac3750c89 0x2354322447b919a 0x120e47a864488ff 0x1912258c6ad0c89) (w 0x1a4c32244d19262 0x13b649a864489d7 0x1912278c6f50c89 0x2564322432b8656)) (q (w 0x145e44686448a2b 0x191228cc84d0c89 0xa3c322411f823e 0x88e1118644851f) (w 0x191203bc0770c89 0x161c32245258ae2 0xa6e14d86448a63 0x19122b8c65d0c89)))) (q (q (q (w 0x44c32245818d8e 0x45608a86448227 0x1c222c3c7130c89 0x1b8432242218442) (w 0x166e32a86448b27 0x19122d9c6a90c89 0x1e1c32243cf879e 0x16de39586448b6b)) (q (w 0x19122e1c5e50c89 0x1e4432245cb8eca 0x2b605686448bbb 0x19121d8c3b10c89) (w 0x7f432245c98b92 0x1406280864483fb 0x1912051c0a30c89 0x1b4432240f381e6))) (q (q (w 0x17ee40886448bcb 0x1912314c7cf0c89 0x214c32240b7816e 0x2d605a86448c5b) (w 0x148c2b081d50d1d 0x18ee3f380ea83ab 0xf12322c1650451 0x197c4cf43c58886)) (q (w 0x1d3c16282070486 0x45a162c16902ca 0x101400c41178836 0x57e139815e8033) (w 0x54220dc8d90d49 0x1a6232ac487089a 0x26ba32bc3b507f2 0x4e42eb89030286))))) (q (q (q (q (w 0x19fe13e87328cbb 0x7c442b86490ca2 0x1a3600983fd0b26 0x48a349c8570ca1) (w 0x2c00d835f0996 0xed4188859b04fa 0x7e400986490d26 0xed41a2868d072a)) (q (w 0x1214361401b87fa 0x147c24083fd0682 0x22c200dc01b076a 0xd7e19281238e02) (w 0x191c32881a70ab1 0xd7c20d81f8834f 0xc441da86d309fa 0x69a1afc3fd072a))) (q (q (w 0xed42cd88570036 0xd7e1af83fd0622 0x8840de80210681 0xff427e85051196) (w 0xfc2010c35f076a 0x61406f86db111e 0x6f422f422187fa 0x253a1cac32507fa)) (q (w 0x2c1f4c39507d2 0xff411084fd1196 0xfc61af801b076a 0xd0424280211211) (w 0x242c9808f037a 0x861f8835f07fa 0x27400580d70729 0xfa204ec35f12e2)))) (q (q (q (w 0xff446c800b06be 0x88404e80210142 0xed404e80210142 0xf4200dc35f0036) (w 0xf4c27e81850bd2 0xff41af83b50036 0x242404984248043 0x12040108341090a)) (q (w 0x6c1e984fd09fe 0x6e1da83fd06be 0x5c42ac82750d4d 0x1944103822702de) (w 0x19a414387968043 0x1942010c0210c6e 0x8bc13686530e7e 0x2f415680210b16))) (q (q (w 0x22444786570912 0x23c1fe842708b2 0x7c42248341037a 0x8600d845708aa) (w 0xf3419989650029 0x2264118646802b 0x23e1da84810a3e 0xed400a86b10015)) (q (w 0x37a00ac323055a 0x23c26e83910076 0xc8c24481bd0042 0x23e1da84810a3e) (w 0x122404783270029 0xe7c010801b07fa 0x19da00ac01b1062 0x247c405401b8bde))))))) (q (q (q (q (q (q (w 0x1d8423981b50f8e 0x5543aa40218e7e 0x14d42478568811f 0x162c118409d8a36) (w 0x36428040a1855a 0x142411840df843e 0x11b41bb416f89fa 0x3fa0b8c33b067e)) (q (w 0x61602a840101ae 0x134c14685c10bfd 0x8862d586ea83e3 0x11aa113c2e90329) (w 0x1e5431b428d86a6 0xd7e22b809085d3 0x71e27781c70cc9 0x194a020c0410859))) (q (q (w 0x11dc367437792ee 0x47623b811c8723 0x882138c27105dd 0x10e421581b10186) (w 0x20bc09f821105e6 0x6c6291827d0e7e 0x4b2110c4730541 0xa72096c0650162)) (q (w 0xe5c26a8705052a 0x138c311429d8682 0x252a150c5d30c02 0x1dc16f81e70a72) (w 0x146c09081c90556 0x116c38141218916 0xff41ee8528872b 0x1c3c38d8340872f)))) (q (q (q (w 0xff424583dd073e 0xc1c251801a879b 0x18ac00884188037 0x12ac1f5401b8036) (w 0x154c2ab85050a16 0x6c2c4839687bb 0xff4124401b8932 0x2402f83328493)) (q (w 0xc8c21d83f70632 0x541fe8249071a 0x135412481bd000e 0x1e00d80e5046e) (w 0xab41ee854d04b1 0xe3424485031282 0x6e00383fd0646 0x155c13685590935))) (q (q (w 0x1c00d824908b6 0x29a00dc2f5000f 0x8ba003c01b000e 0x6e10c82ab0936) (w 0x11fc2f1872d0a01 0x1d3a02fc3b1015e 0x3d2053c2c703a2 0xdb207ac89b0b06)) (q (w 0x6f63b484df08fa 0x19020e8c4350ef1 0x1a0a117c1930cf6 0x3d211bc67d0002) (w 0xcfc23440f59292 0x21cc08442498676 0x175c19c827102be 0x148c0a083890442))))) (q (q (q (q (w 0x96623c83868213 0x2c39383251161 0xfec2c083370896 0x120a138c64d076a) (w 0x2c1018293022e 0xcf427882d108f6 0x126c23542ad815e 0x259445884170a4a)) (q (w 0x40c4cc81590072 0xfec05780d7113e 0xe6278833d06ae 0x6de24581b70ad9) (w 0x80c13687170f41 0x170c0b781b7056e 0x41c328864b002e 0x193c0ac806307fe))) (q (q (w 0x5e138864d0156 0xffc0ac85150015 0x5e32680170c9e 0x8ea031c31904c9) (w 0xfb42a786f9061a 0x6de17b877682df 0x1e4a116c1630459 0x5e32680170d82)) (q (w 0x1eb2056c0ad0559 0x58c11585c3036e 0x1d5428d817f032e 0x3e6023875501f2) (w 0x21c252886d0041 0x145412c812f0dbe 0x194c325800b086a 0x2b407c84010c22)))) (q (q (q (w 0x16c200805500ba 0x62a010c0170c9a 0x3642db83f305aa 0x193401080550c8e) (w 0x2843ce83328043 0xe1406b80d30802 0x5fc264831b0952 0x64c0558519025e)) (q (w 0x191c200830109d6 0x5c3268021007e 0x14640c9812f0f1a 0x84200830109d6) (w 0x1934393864d002e 0xdcc3c683ec8143 0x2ac057809b0326 0x2842678103026e))) (q (q (w 0x5c32684010602 0x3ec0b740218042 0x126c21985dd01b2 0x6a050c51f0556) (w 0xe40d9401b8136 0x154a01cc0af07f6 0x8e40b1850d0e92 0x7942cc800b0b96)) (q (w 0xa6c12482e30be2 0xaac2f285fb05fe 0xe40a580a10036 0x5c2e484990936) (w 0x5e32680210ca2 0x194400b851b0959 0x129200bc64d0042 0x3641dd401b826e)))))) (q (q (q (q (q (w 0xe62f780168043 0x58c25f83090229 0x6a04dc22b0072 0x6e29e8679045e) (w 0xcdc3aa8171092d 0x126c00b83db01c6 0x14ac20481590406 0x227c04d81010dce)) (q (w 0x5a050c40902b2 0xbf400d40ab8002 0x25ac249841d0662 0x13ca00dc46f06f2) (w 0x234c30d801b09b6 0x1eb4169808f09ce 0xa7c101801707b6 0x28404d849b0ca2))) (q (q (w 0x26c14985df0156 0x23e09b864e8037 0xf5432782b906ed 0x126c328801707b6) (w 0x55400d80a10136 0xbac34884a48157 0x5c32783db12ba 0x23c00d849b0ca2)) (q (w 0x26c10180a10156 0xa4c2ef83050572 0x10f436f40ad8136 0x5c24d86510f36) (w 0x6c056864f0ca6 0x80c05080ab011e 0xe200bc03f0136 0x6200bc017015e)))) (q (q (q (w 0x3641dc40198152 0x5cc0e585f48037 0x3a4179802905de 0x752014c27b01de) (w 0x439f842f087e 0x1f201cc6530ca2 0x784005806500ae 0x1f5412580d501a2)) (q (w 0xa8c14c870d0772 0x1592047c51d042a 0x192c000864d0802 0x184410a808f0ae2) (w 0x50449286330dc6 0x1e02047c12f0272 0xe74041409b8806 0xe943a883408107))) (q (q (w 0x108c2b940a191ba 0x1a7c2fe81a303ba 0x1ec1ce80b50252 0x1ee14484590012) (w 0x1fc03585fd02a1 0x1ae22c808500f6 0xa8c03486b90171 0x4d4308407b834a)) (q (w 0x24cc20282f480ff 0xa3c0c580430f92 0x17ba021c51d0776 0x19340058517080a) (w 0x10c06c80d501a2 0x4bc09a864f0c22 0x662042c621011e 0x41c308804703e6))))) (q (q (q (q (w 0x92c0bb86d70a2e 0x34400582510e1a 0x18cc02186e301aa 0x21428e82150c9e) (w 0x10e097808f0c42 0x21602181310c65 0x121c24680830681 0xb740f081e30ade)) (q (w 0x257a041c18b1142 0x20c127408f8d3a 0x21409d851d025e 0x1e62041c043042a) (w 0x11741a0839300de 0x542037c069089a 0x1a4037812b0afa 0x2438682db0546))) (q (q (w 0x19341eb80a08013 0xf4035864b0002 0x241298041006e 0x4bc10a813b0106) (w 0x193c04280430a3a 0x12ca004c043027e 0x23ec1a0848d0726 0x16fc04980951236)) (q (w 0x17ba01bc7b70016 0xdc01d803500d6 0x1aac32540358c9a 0x193401a842708b2) (w 0x181c46e89b6806b 0x2c058807b0e1a 0x4ec01a80db01ba 0x39409f80090c9e)))) (q (q (q (w 0x4c4319812f0086 0x4c431040098086 0x249432740358c66 0xee491864e806f) (w 0xf620283ff05e9 0x2c09a80570c21 0x227c08380d10c66 0x92020c12f0202)) (q (w 0x4142db805100fe 0x2bc25880bb0f92 0x96097803d0082 0x1b8c097803d0201) (w 0x3cc17a403d804a 0xf601e80d90e5a 0x101407e80d905e9 0x1b8c097803d020e))) (q (q (w 0x1e742684025804a 0xf8432583a70762 0x257422386510002 0x344329864f0c9a) (w 0x85405e80d901aa 0x193a01ec0250012 0x1b8c3914041804a 0x10c495803a8087)) (q (w 0xf4012812f0082 0xf60f081fa804b 0x37428f83bb0225 0xabc189800b05ea) (w 0xaac298831707c6 0x10608d86510852 0x13841fa837b1339 0x151c12a846f06de)))))))) (q (q (q (q (q (q (q (w 0xae4170868f1016 0x3743e282a50776 0x194c29182e5042a 0x19340c585b68087) (w 0x2c448040518002 0x9a402880db0016 0x4ec09782e505c2 0xe413680010c9a)) (q (w 0x10415c853d0932 0x14600480250c42 0x2c03282b700f9 0xeec0f281d901b6) (w 0xae401c826d00a2 0x14f409d8499025e 0x104000864d0086 0xe600480250c42))) (q (q (w 0x109c0b182270e7d 0xf414c812d0456 0x5dc00580b100ca 0xe4152824b01b6) (w 0x854000864d0086 0x1884020813b025e 0x260048653004a 0xa2410a845906e9)) (q (w 0xf4a004c0090c96 0x192c22c82890806 0x141c28f864d0002 0x9401b800909fa) (w 0x12ea004c025006a 0x192a012c4cd069a 0x6fc1894035802a 0x1554386837f0db2)))) (q (q (q (w 0x1df41be40398556 0x3a405e85b70776 0xb940208039002a 0x147c15580e50012) (w 0xe632884470c9a 0xe432784470005 0x123c3ac40398ca2 0x1c3c38688370db2)) (q (w 0x163201ec2ab04c2 0x1302020c6650022 0x28a021c5ab0442 0x2cc0cf405185a2) (w 0x196201860c80af 0x2da034c2d10c59 0xb643bb406b85a2 0x1ee00b80de80df))) (q (q (w 0x7c203ec4e10305 0x5c02f407f836a 0x20e291821080bf 0x86a042c31d0379) (w 0x8542b8409385ae 0xd94206809e812b 0x100c1d0409f8952 0xae1d9802a8143)) (q (w 0x4c413d82970051 0x28e1d685828053 0x1d0a055c27512d1 0x52c43187db0cb6) (w 0x211444840ad81b2 0xd1435283d08163 0x3aa059c3b507f2 0x2362016c02d0062))))) (q (q (q (q (w 0x114408740318dfe 0x2d632b8031104a 0x62a04bc10d012d 0x1d740c540b792c6) (w 0xad40c5824a8173 0x85404a88750376 0xb4405780170a3a 0x3464ca85ac8177)) (q (w 0x62a069c2d10445 0x36c38e824d03be 0x22fc1b440db843a 0x1f1c2b084c50ee2) (w 0xd4c14a40dd8a46 0x135449b855106e2 0x79a06fc2ab0a5e 0x123c22982df0222))) (q (q (w 0x139c04e40e38a36 0x146c06f83710682 0x10dc2bf40eb8e1e 0x2741a040ef82d6) (w 0x1434037818a813b 0xb5c4c980d9019a 0x7cc4be406f8a36 0x1ee2ee807a819b)) (q (w 0xd0444784e50be5 0x122c46b845d089a 0x3ee0ed820481f3 0x258207ec15b03f9) (w 0x1f042b6410782a6 0x43628d848b11ba 0xc6c26e80bd011d 0x5fc4288823048a)))) (q (q (q (w 0x121c259408f8916 0x1364279410f8892 0x43c2f684b48223 0x1962018065073e) (w 0x43e31288790c29 0x71429a835b0681 0x15aa089c56f0ada 0xd0436985070a16)) (q (w 0x45646e856f090e 0x2fa094c5af0cd9 0x208416540bf835a 0x4b62a081e68257) (w 0x1c3c26b894d0aad 0x6a413487188263 0xe5409884e70682 0x4c62aa86030e1e))) (q (q (w 0x1942090c1210cd1 0x20341e241378392 0x139410b413b8c6e 0x4b20a5c341084e) (w 0x21ba096c51b0916 0x38c14e415389ba 0x38e28d852f0e1e 0x155c24784d7005d)) (q (w 0xac438784670682 0x3e432041558c2e 0x58e14183c482b3 0x24ca03bc077077d) (w 0x1ee245851b00f6 0x4ee330813b0241 0x27638780df0139 0xc6c428416f8ca2)))))) (q (q (q (q (q (w 0x1b5405e817187da 0x9d4293825a82e7 0x208c15c81528307 0x191a0a9c17f048a) (w 0x142c0c6418b8012 0x122c42881530636 0x54e2458171017a 0x54a03dc3ff00f5)) (q (w 0x834166415387fa 0x6620b8c2450486 0x32611e80c90586 0x5a60b4819d0e41) (w 0x6360e488370081 0x55632381550c65 0xbca0c9c64d0ca2 0x64c13d864f0272))) (q (q (w 0xc7c20f41998002 0xaac0c682f304da 0x64c32881390236 0xae40cc80010c9e) (w 0x51c130801a831b 0x1934001855b0ca2 0x3ac01e401b8002 0x19341f3801b0d0a)) (q (w 0x55200dc55b0002 0x6c327865101de 0x63401ec64d0037 0xcd401d40eb8002) (w 0x1d9c075403b825e 0x12e44c841478c9e 0x73c3d281950b8a 0x21c25281a106ca)))) (q (q (q (w 0x191c00484a9114a 0xf6c21a855b10d6 0x193c18380eb028e 0x55645f812a828f) (w 0x5520c6c07902ca 0x10d40c1818d050a 0x198400b862482ab 0x84c49e8358831b)) (q (w 0x67e06c82a48333 0x3ac2ad814702a9 0x6a60cc864882ab 0x51c0aa81ad8c8e) (w 0x3ae32780eb086a 0x20dc38780df1075 0x55632881478a36 0x13242ed89a904bd))) (q (q (w 0x6ce0bf88230b2e 0x176c15f82bb07c9 0x6de075855b02fe 0x19340aa894301d5) (w 0xf220ddc2b90002 0x5e4166419d833a 0x152c27b85270972 0x5e621a85490efe)) (q (w 0x65421a878f03a1 0xa420bcc1790752 0x3ac2ad817902ce 0x3ae32781bb036e) (w 0x3ac15c85550ca1 0x15220bcc0010c9a 0x6520dbc2f30f52 0x9cc0d081cf045a))))) (q (q (q (q (w 0x156c0db826d04fa 0x148428684ff02f2 0x15b429a83410736 0xae446e848b0a36) (w 0x19ca0bcc30701d6 0x235a0cac6690026 0x22f409541a1884e 0x156c0d0854904ae)) (q (w 0x6542b6852109ba 0x155428d848b0ade 0x5e4000864d0572 0x1374411412b81d6) (w 0x1934245856f02f3 0xae4075812b0002 0x146c24585368257 0x4ac0d5864d0343))) (q (q (w 0x3ae15c80eb0002 0x193c17881390325 0x4ac13e818a8257 0x407582f105da) (w 0x192413580928257 0x24e28d86510c8e 0x5a40c186fb0e99 0x19220b4c435075a)) (q (w 0x66432341838256 0x60c327843502d2 0x51a049c12b0126 0x1112095c65112f6) (w 0x24ea0b4c17f09f2 0x91426e831b017a 0x146c0bf882310a2 0x3dc05e803a8307)))) (q (q (q (w 0x10d4391819d0dc6 0xbc401b82ed04fa 0x3ac0c18092806f 0x21441b3808c8077) (w 0x1284000817f1046 0x11bc2ad8435033a 0x123c24883410686 0x24c095803b0c9e)) (q (w 0xb5c339403b81d6 0x5e4154408d8cd2 0x123c27a872282f3 0x19420c1c70f02f2) (w 0x9b41788183006e 0x193c04980eb05da 0x5e60bc8650806f 0x5e42b3897b02dd))) (q (q (w 0x146c0b4416f8a36 0x4420b4c0eb02de 0xd041698563070a 0x123c2b386490942) (w 0x10d40b4846f0922 0xec28d80eb02de 0x193432780370126 0x60c32340378002)) (q (w 0x193c00486510c9a 0xbb4136828104f2 0xdc00080eb05e2 0xf6000803c8077) (w 0xf421a828500f1 0x10d40d6407982ca 0xec327803d00f2 0x5bc095403b806e))))))) (q (q (q (q (q (q (w 0x151201ec0010c9a 0x8fa03cc549036a 0x10d403c84f702fe 0xec01b80eb007a) (w 0x4bc46340378c9e 0xc1c075803705e2 0x122c41b81948077 0x18e2046c3cd011a)) (q (w 0x4c31b409381f2 0x2342d48093020e 0x632083c48b021a 0xca03dc0e500f6) (w 0x110c436819d075a 0x6ac04680f90c72 0x122c2b784dd0342 0xdc01d80010c9a))) (q (q (w 0xc0c097810e8067 0x84c0ff829f01fa 0x684083807b0066 0x401d864d0916) (w 0x7fc0934033806e 0x24c16b82d305b2 0x192203dc08d0b52 0xcc2ad88390076)) (q (w 0x401b864d011e 0x40c9403381d6 0x38c31b40378d6e 0xc2c2d1403b8cd2) (w 0x5ac4cd871f0412 0xd042b38076811f 0x51c15580df013a 0x193c01b86510e1e)))) (q (q (q (w 0xe2a01bc2e50a36 0x229c07385e10316 0x7cc21a886b0ece 0xde01980370c9e) (w 0x6a203bc43505f1 0x1dc001818d086a 0xdc00d864f0002 0x250c00dc0010c9a)) (q (w 0x6c01e82b902aa 0x6ca01bc0010c9a 0xcc2ad81cd114e 0x168200dc01b006e) (w 0x26fc01d40378c76 0x56201dc2e50242 0x23c136827b0262 0xcc01d813703d6))) (q (q (w 0x4326801b0916 0x4046864c8077 0xaaa01dc03b0036 0xec00d812d1286) (w 0xee000864d0ca2 0x54432a845d0295 0x14f430a83a50276 0x183a01ec48b0a36)) (q (w 0x164039407782c6 0x1dc1f7800b00ce 0xe7c1fe875d00e2 0xf43e981a301f2) (w 0xec29e81e90cfe 0x146c01981f305ca 0x6c0a9801b0916 0x1ec0834033860e))))) (q (q (q (q (w 0x191c10986488077 0x4326803b0916 0x19340a9801b0066 0x6e325801b0002) (w 0x61c2eb84750af1 0xafc1e385a10192 0x1a2c475838904e6 0xce0a081ef03e6)) (q (w 0xb5c03787c30689 0x207405f88d08077 0x27a01ec13f040e 0x16614185d9087a) (w 0x342ac826f0079 0x98c00d400d827e 0xba4333403d8ca2 0x1904467862e80cf))) (q (q (w 0x16609c805880df 0x2d41b98707111d 0xc632b83f90062 0xcac10c830f0215) (w 0xfac1b984710062 0x1a12038c4eb11da 0x5cc334406f80de 0x1cc0b9806680e7)) (q (w 0xfac018801b04c6 0x6c1da851b07f2 0x1e5433f863880cf 0x44c136879680e7) (w 0x904465801f084e 0x14cc16b852d09fe 0xc418a806f00e6 0xfac1f780bd0016)))) (q (q (q (w 0xfe432b889511da 0xed428d80670b0a 0x7e327801b04c6 0x1c2033c0170c41) (w 0xb441da851b07f2 0x7c00d803d0a7a 0x6a00fc01b002a 0x123c1a086510f7e)) (q (w 0x23a201ec01f0922 0xb441da83fb015e 0x1c642b862e80df 0x18e2039c67f0079) (w 0xfec11280730f2a 0x7c248848f0682 0x1c2039c03d0036 0x124424783410cfe))) (q (q (w 0x1cc313801b003e 0x89401d81a680e7 0xd0403983fb0f7e 0x6c00f8491091e) (w 0x118c02b80b28077 0x1ccc31282870c3e 0xc441fc80711286 0x124424783410076)) (q (w 0x48a01dc01b003e 0xa242388373051a 0xc4447485b30b36 0xb441fc84eb10ae) (w 0x6c1da851b0076 0x124424783410916 0x1ffc43d403b803e 0x129c220803d0856)))))) (q (q (q (q (q (w 0xec1a1846f094a 0x7c248848f0682 0x106c1cc8122807b 0xc4423180310e6a) (w 0x4f4319861107f2 0x123c1a0851b0266 0x6c01d803d0922 0x7c245864f003e)) (q (w 0x18ca018c653003f 0x2a01dc6510e5e 0x1adc319403d81b6 0x1c606c862080af) (w 0x1a6405a841b0e6d 0x1ce1da83f90696 0x191a03bc1d70311 0xa14322407b8a7e))) (q (q (w 0x195c05a86fc811b 0x23e2039c3f900e6 0x9ec2d8408f87fe 0x31c10383c28127) (w 0x119415886ba813b 0x246431a8328813f 0x2ce1d1840712e2 0x101430685fd127d)) (q (w 0x1d7c35140b582ae 0x3d205fc4770722 0x20c2fc40c98416 0x12941b184a08107) (w 0x1904008863c81b7 0xde055803681bf 0x19aa055c0310c99 0x1a02071c665003e)))) (q (q (q (w 0x19ba073c689003e 0x19a2075c675003e 0x171c3a640418082 0x192207ac52310e6) (w 0x15e207cc647009e 0x32e06586eb0b7a 0x3f6336804f0cc5 0x15d424e82091109)) (q (w 0x1ccc05888bb0882 0x252410584bd069e 0x2c61e0816b0e3e 0x8a4185820900fd) (w 0x5ac38f85750bce 0x2c44a180fd03ee 0x37c04f868280ff 0x3402080110a26))) (q (q (w 0x6c11b400d8052 0x322006c00d0083 0x27e03f813f02d6 0x1fc04f80310019) (w 0xb401584c8801b 0xb64a180f88057 0x1fe270817b098d 0xd1431f87850079)) (q (w 0xfe428983b50a3e 0xd433c86670052 0x160a014c02d0a7e 0x5ac4d4802b0416) (w 0xa407883df0b4a 0x1932014c02d00fe 0xa41838029081e 0x5433e4029801a))))) (q (q (q (q (w 0x17f2015c01f0d0e 0x1a0c1cf84af0f7e 0x244008835f0806 0x2aa015c02b0082) (w 0xa4015802d8002 0x18f2006c651001a 0x19f2014c643003e 0x4c323401b8036)) (q (w 0x4c3f286368057 0x1062fe894e807b 0x192203fc0150c99 0x19fc32380918026) (w 0x63c162409f801a 0x29c01bc6e9006e 0x148c046809f0862 0x197c01b409f801a))) (q (q (w 0x182201bc08d0862 0x268c38f84bd0e2a 0x3d408c81ed01c2 0x193c0d8852302d6) (w 0x3401b809f001a 0x20e13e8082806f 0x1922046c0370155 0x400d809d007a)) (q (w 0x19fc39986bf050a 0x3401b808d02d6 0x27e33f800c807b 0x110430840a78c92) (w 0x29c41c814f0c9e 0x9b4142809d0c66 0x340b586bf0e66 0x27c01e808d006e)))) (q (q (q (w 0x111c328400d8c42 0xf61648510806f 0x23631b853f0c71 0x2a439989430565) (w 0xe14274409d801a 0xfb423786f9094e 0x7c04c80a506e6 0x34082812f0206)) (q (w 0x198c049866c813f 0x27404f808d01de 0xf6c055800d0206 0x24e1a88646811b) (w 0x23405e80ab0c92 0x1ec324408d87b6 0x3ac066861c80f7 0x11c02e807b01c6))) (q (q (w 0x7c1ed800d011a 0x11e00684010c9e 0x10844b8857b06e5 0x1ce42c284950be2) (w 0x239c458801f068a 0x147c00680d9076a 0x18c2a1405d808e 0x1d7419280638df2)) (q (w 0x36428f801f000a 0x9e40654005801a 0x1844345834700f7 0x1adc0a2408d8182) (w 0x23403ac0750c96 0x2c02d80ff025e 0x127c20584210af6 0x87c473846f092a))))))))) (q (q (q (q (q (q (q (w 0x3406c851f003e 0x16023805d000a 0x1a2c15e885b00f5 0x192c308883511d6) (w 0x3fc09780750182 0x141d383bd0d2e 0x174023800d01b2 0x2c03183ec800b)) (q (w 0x3404c80a506e6 0x15c325405b803e 0x36428f800500b6 0x192402e8047001a) (w 0x7ac04540058c9e 0x10040028030808f 0x11c2fc4005801a 0x24c055403187be))) (q (q (w 0xffc1ed8101017a 0x11e0068005029a 0x25c167853b0079 0x1bb4005821d077a) (w 0x3fc36d801f00aa 0x36400a814d07fe 0x14023851f001a 0xd041aa8650807b)) (q (w 0xffc0828965090a 0x9b406b808f029a 0x2c01380830062 0x3404c80a507be) (w 0xf6c0558005007a 0x144df8632800b 0x250c32340058c92 0x13c01d864e804f)))) (q (q (q (w 0x340028401015a 0x4c0024031804e 0x1e5402780e68027 0xf6c01886870052) (w 0x1420080ad003e 0x160138013001a 0x4e00287730c99 0x1932014c5b90c91)) (q (w 0x19fc0094005800a 0x342c781f48063 0x363198031004e 0x192c00682a70025) (w 0x16b2002c0050002 0x5fc068400d88de 0x36406940138582 0xc60028066804f))) (q (q (w 0x9a01dc0c7017d 0x1884002851f015e 0x1422c8068804f 0xb04006868e807b) (w 0x33c2ca85d4801b 0x137c10783b30642 0x17344288741048a 0x1922023c2c102fe)) (q (w 0x8c2027c005002e 0x141194057800a 0x176002828880b7 0xaaa031c0050515) (w 0x141684067800a 0x1d6002821480d3 0xcba03dc00505f5 0x141b54083800a))))) (q (q (q (q (w 0x23600283ca8117 0x210a047c0050b3d 0x140014093800a 0x25e00284828007) (w 0x13b204cc00509d5 0x14278409d800a 0x296002811e813f 0x161a053c0050445)) (q (w 0x1437b40a9800a 0x2c600283ce815b 0x16da05fc00508e1 0x1411a40c9800a) (w 0x33600285dc8197 0xfa067c0050761 0x14028403f800a 0x34600280f280a3))) (q (q (w 0x472069c0050c51 0x142da40df800a 0x2be00280ae81c3 0x5a035c00500d5) (w 0x1401c4017800a 0x2600280088073 0x8202fc00500bd 0x1404a4021800a)) (q (w 0x2ee00280ba812b 0x67a037c00500dd 0x1c3244005800a 0x7425b40078ca2) (w 0x1b200ec4270886 0x5840c480770346 0x1160c28055008a 0x694133817500a1)))) (q (q (q (w 0x14604f8097022e 0x35c19383810089 0x2641c780510016 0x113c230806f015e) (w 0x34323400b813e 0x11632883fb0c92 0xfec022879f0015 0x192c3268621076a)) (q (w 0x9a005c64f0006 0x2c32580030ab6 0x191a005c64f0c9a 0x70c32e4027808e) (w 0xc32740459132 0x6bc0494027804e 0x9e013864880a3 0x15dc347887700a1))) (q (q (w 0xae417882ef093e 0x147c03a8071049a 0x59c40940518012 0x1a2c15c80931222) (w 0xaf403a81f311d6 0x15600480c111d6 0x10d432880a50c41 0x148c0af854880db)) (q (w 0x1bc02a887a80df 0x1b425488990672 0x1c408d805108f2 0x15600488350182) (w 0x8420080b90191 0x114254406d8a3e 0x1b430f84370286 0x154028846f08f2)))))) (q (q (q (q (q (w 0x2441a80c100e2 0x242e88038808b 0x21c084887a80a3 0x14423c80390e7a) (w 0x2c0228009106a 0x1934324864f004e 0x9e00180308017 0x18a022c03f0c8d)) (q (w 0x10443f385bb0abe 0x2b434781d501ee 0x148c39f882700f2 0x9c3274051914e) (w 0x364053400b8016 0xa6014800a804f 0x26bc04085e101b5 0xaf426f835d0692))) (q (q (w 0x148c23b868f0ee2 0x192c3b9800a80ab 0x1aa031c00b0002 0x10a035c745024a) (w 0x148c1a4841503de 0x154005404388ee 0xa6014806280ab 0x33c045897102e9)) (q (w 0x109c014866100ea 0x37c3b881d30196 0x15431380af0d1e 0x1a4031800b08ee) (w 0x10e021800a8053 0x18c0148649027e 0x10c004858c8053 0x4a400583db0b72)))) (q (q (q (w 0x2c1ed80630052 0x10e04581748053 0x2c01d80310051 0x2e3278029008a) (w 0x211427d83af0c15 0xa62c1808f02da 0x2a406687a31299 0x19c2ad8021004e)) (q (w 0x1884323851f0016 0x9e328864d008e 0x11bc05b400d801a 0x8412782b90d1e) (w 0x1d428f80d9000a 0x34323800b07fe 0x1934013800b07fe 0x16310804f0c42))) (q (q (w 0x3600583fd0025 0x1400680390c8d 0x8601a800a8027 0x12406e842f0145) (w 0x30444d85a5114e 0x8432380090186 0x3400285230336 0x2c003800d8026)) (q (w 0x21b41d580dc800f 0x7402880790f6a 0xe7c1fe84990c92 0x8445385230016) (w 0x160068005000e 0x2a003c00d0c91 0x193400280070056 0x192c0348018800b))))) (q (q (q (q (w 0x1e002800b0002 0xbbc09781350ac9 0x194420280af0506 0xb04223864b0c66) (w 0x36002800b0002 0x17c04a86130ca1 0x192c0058011080a 0x14000800d0c8e)) (q (w 0x1882000c621000e 0x130c41e4007809e 0x3613b82c10bd6 0x192400284ef0c8e) (w 0x14063800c8027 0x1bac48f8590801b 0x2141ae864700fa 0x1432c8523004a))) (q (q (w 0x2e048800a8033 0xa200ec0370009 0x94042896700c2 0x16942d080050a46) (w 0x3040618005018a 0x34291819b0012 0x7400082e50026 0x65c00784be8003)) (q (w 0x16942e7858302da 0x400340098b4e 0x142778018800f 0x400e80070016) (w 0x1602180568003 0x1e315801f0c61 0x2aa005c0011365 0x3632880110002)))) (q (q (q (w 0xa82003c001000d 0x1ec413f400f8002 0x116402e803d03f2 0x167400740138806) (w 0x660008652801f 0x3a00dc0010035 0x1cea007c2bf0576 0x23ac05e86190292)) (q (w 0x5fc2ed800f048a 0x6e4112834106c2 0x17403480eb080e 0x5c2007c00100e6) (w 0x40bf8245117e 0x1742ae80fe803b 0x7e08d8145080e 0xaec27b80250011))) (q (q (w 0x2f41228243057e 0x176c3248033003e 0x3c0c0817f0bee 0x18ca004c6210036) (w 0x24327864900b2 0x193c00c801b001a 0x1e2a004c6470062 0x27403d83b702fa)) (q (w 0x35406c80d1080e 0x33c05880050046 0x1d40348017015e 0x1aa003c0070a3a) (w 0x1a4002800d880e 0x25402c8633015e 0x2cc0b0400f80ea 0x3c366808d001a))))))) (q (q (q (q (w 0xf6c32780110ca2 0x1406a8095000e 0x2bc03480170162 0x1d400c851d0036) (w 0x91a003c6210012 0x26070814d124e 0xcb427980fb0705 0x1a74209808309b6)) (q (w 0x5c05a88dd09ca 0x34c1a0848d073e 0x2ec05783d901c2 0x2bc365800907b2) (w 0x1e00c80070932 0xf404d850f0009 0x16201806900ba 0x1e00d80070c41))) (q (q (w 0x72004c2e70005 0xc063817f0bb6 0x193c00386470012 0xae40c8898c8013) (w 0x4fc03a817704ba 0x12c302400d817a 0x4fc338800d0016 0x3a400380190006)) (q (w 0x19240048007027e 0xe3278009007e 0x18da004c69b0cd1 0x1374044400b8d36) (w 0xa0c17782b9022a 0x1a400880090016 0x14032812f00fe 0x160018019000e)))) (q (q (w 0x134324815b0c21 0x19409781c701da 0x640038005002a 0x70402d40058006) (w 0x80427284f3037e 0x17f44a7802f1062 0xe7c03a806903f2 0xc4448e80408013)) (q (w 0x2c3e280a08017 0x57400480bf00a6 0x1c07280650026 0x64002851d00ea) (w 0x1404882e50006 0xb2001c64b0006 0x30002 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h28 h36 h44 h58 h59 h64 h79 h92 h116 h120 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u100 := (R (R (R Z3969 u15 15) u36 36) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u115 := (R u120 (R u116 (R u100 Z2679 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2685 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2690 100) 116) 120)
  have u84 := (R u120 (R u116 (R u100 Z2692 100) 116) 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u20 := (R (R (R Z3963 u15 15) u79 79) u84 84)
  have u50 := (R (R (R Z3973 u15 15) u79 79) u114 114)
  have u51 := (R (R (R Z3974 u15 15) u79 79) u115 115)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s2743369 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z1224 120),(R u100 Z2258 100),Z3820⟩,⟨Z402,Z1515,(R Z2406 u15 15),Z4131⟩,⟨(R Z614 u92 92),(R (R Z1655 u92 92) u128 128),(R u121 Z2933 121),(R Z614 u92 92)⟩,⟨(R u51 (R u20 Z946 20) 51),(R u101 Z1999 101),Z3323,(R u51 (R u20 Z946 20) 51)⟩⟩,⟨⟨(R u65 Z70 65),Z1288,(R u101 Z2317 101),(R (R Z3919 u15 15) u79 79)⟩,⟨Z492,Z1538,(R (R (R Z2456 u44 44) u64 64) u176 176),Z492⟩,⟨(R (R Z693 u10 10) u142 142),(R (R Z1787 u33 33) u36 36),Z3105,(R (R Z693 u10 10) u142 142)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u100 Z2055 100),Z3521,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2347,Z3959⟩,⟨Z516,Z1560,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z516⟩,⟨Z797,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3168,Z797⟩,⟨(R u85 Z1111 85),Z2117,Z3604,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1470 u157 157),Z2372,Z4050⟩,⟨(R Z560 u79 79),(R Z1603 u79 79),(R u51 Z2824 51),(R Z560 u79 79)⟩,⟨(R Z827 u79 79),Z1958,(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z827 u79 79)⟩,⟨(R u85 Z1167 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3670,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1242 57),(R u100 Z2267 100),Z3866⟩,⟨Z406,Z1520,Z2413,Z4167⟩,⟨(R (R Z640 u5 5) u15 15),Z1712,(R u121 Z2938 121),(R (R Z640 u5 5) u15 15)⟩,⟨(R (R (R Z984 u81 81) u84 84) u115 115),Z2026,Z3351,(R (R (R Z984 u81 81) u84 84) u115 115)⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2330,Z3929⟩,⟨Z498,Z1542,(R (R (R Z2461 u44 44) u64 64) u176 176),Z498⟩,⟨Z719,(R (R Z1817 u97 97) u115 115),(R u57 Z3117 57),Z719⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2067 57),Z3545,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u20 Z149 20),(R Z1388 u92 92),Z2356,(R (R Z3966 u15 15) u79 79)⟩,⟨Z528,(R Z1574 u15 15),(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179),Z528⟩,⟨Z814,(R u37 Z1908 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z814⟩,⟨(R u21 Z1130 21),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3613,(R u21 Z1130 21)⟩⟩,⟨⟨Z287,(R u85 Z1487 85),Z2377,Z4063⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1620,(R u120 Z2842 120),(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R u20 Z897 20),(R u37 Z1969 37),(R Z3258 u128 128),(R u20 Z897 20)⟩,⟨Z1182,Z2215,Z3694,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1254 57),(R u37 Z2287 37),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u65 Z437 65),Z1526,Z2425,(R u65 Z437 65)⟩,⟨Z654,(R u100 Z1749 100),(R u121 (R Z2945 u113 113) 121),Z654⟩,⟨(R u20 Z995 20),(R u120 Z2045 120),Z3380,(R u20 Z995 20)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1338 u92 92),Z2336,Z3939⟩,⟨Z502,Z1546,(R Z2484 u128 128),Z502⟩,⟨Z789,(R u116 (R u100 Z1861 100) 116),(R u121 Z3137 121),Z789⟩,⟨(R u21 Z1080 21),(R u57 Z2080 57),Z3557,(R u21 Z1080 21)⟩⟩,⟨⟨Z172,(R Z1392 u92 92),Z2362,(R (R Z3979 u15 15) u79 79)⟩,⟨Z541,Z1580,Z2773,Z541⟩,⟨Z818,(R u37 Z1913 37),(R Z3205 u128 128),Z818⟩,⟨(R u21 Z1142 21),Z2165,Z3642,(R u21 Z1142 21)⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z1503,Z2383,Z4070⟩,⟨Z592,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 (R u116 Z2898 116) 120),Z592⟩,⟨(R u50 Z903 50),(R u37 Z1973 37),(R Z3262 u128 128),(R u50 Z903 50)⟩,⟨(R u20 Z1194 20),Z2220,Z3746,(R u20 Z1194 20)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1271 121),(R u101 Z2310 101),Z3908⟩,⟨Z486,Z1532,Z2435,Z486⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1763 u97 97) u114 114),(R (R Z2998 u114 114) u124 124),(R (R Z670 u69 69) u79 79)⟩,⟨(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148),(R u100 Z2050 100),Z3471,(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),Z1353,Z2343,Z3946⟩,⟨Z506,Z1553,(R u50 Z2560 50),Z506⟩,⟨Z793,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3150 121),Z793⟩,⟨(R u85 Z1106 85),(R u121 Z2100 121),Z3599,(R u85 Z1106 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u21 Z1452 21),Z2368,Z4039⟩,⟨Z548,Z1588,(R u120 Z2795 120),Z548⟩,⟨Z822,(R u101 Z1939 101),(R Z3210 u128 128),Z822⟩,⟨(R u85 Z1157 85),Z2169,Z3663,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z377 u136 136),Z1511,Z2390,Z4115⟩,⟨Z602,Z1640,(R u57 Z2928 57),Z602⟩,⟨(R u20 Z941 20),(R u101 Z1987 101),Z3319,(R u20 Z941 20)⟩,⟨(R u120 Z1217 120),(R u100 Z2251 100),Z3756,(R u120 Z1217 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u120 Z1228 120),(R u100 Z2260 100),Z3823⟩,⟨Z403,Z1516,(R Z2408 u15 15),Z4132⟩,⟨(R Z615 u92 92),(R Z1656 u128 128),(R u121 Z2934 121),(R Z615 u92 92)⟩,⟨(R u51 Z954 51),Z2009,Z3325,(R u51 Z954 51)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3923⟩,⟨Z495,Z1539,(R (R Z2457 u44 44) u176 176),Z495⟩,⟨Z710,(R u100 Z1796 100),(R u57 Z3106 57),Z710⟩,⟨(R u85 Z1060 85),(R u120 (R u100 Z2056 100) 120),Z3522,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2348,Z3960⟩,⟨Z520,Z1562,(R u51 Z2613 51),Z520⟩,⟨(R Z798 u15 15),Z1905,Z3178,(R Z798 u15 15)⟩,⟨(R u85 Z1112 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3608,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z272 u5 5),(R u85 Z1475 85),Z2373,Z4054⟩,⟨(R Z564 u79 79),(R Z1605 u79 79),(R (R Z2830 u53 53) u56 56),(R Z564 u79 79)⟩,⟨Z883,(R u37 Z1959 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z883⟩,⟨(R u85 Z1168 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3689,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 Z1245 57),Z2276,Z3868⟩,⟨(R u1 Z417 1),Z1521,Z2414,(R u1 Z417 1)⟩,⟨(R (R Z644 u5 5) u15 15),(R u50 Z1729 50),(R u121 Z2940 121),(R (R Z644 u5 5) u15 15)⟩,⟨(R (R (R Z985 u81 81) u84 84) u115 115),(R (R Z2034 u36 36) u56 56),Z3359,(R (R (R Z985 u81 81) u84 84) u115 115)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1335 u92 92),Z2332,Z3930⟩,⟨Z499,Z1543,Z2465,Z499⟩,⟨Z721,(R u100 Z1846 100),(R u57 Z3118 57),Z721⟩,⟨Z1076,(R u57 Z2070 57),Z3546,Z1076⟩⟩,⟨⟨(R u20 Z155 20),(R Z1389 u92 92),Z2358,(R (R Z3970 u15 15) u79 79)⟩,⟨Z532,Z1575,Z2753,Z532⟩,⟨Z815,(R u37 Z1909 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z815⟩,⟨(R u21 Z1131 21),Z2156,Z3632,(R u21 Z1131 21)⟩⟩,⟨⟨Z288,Z1496,Z2379,Z4064⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R (R Z1627 u28 28) u160 160),(R (R Z2858 u115 115) u117 117),(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R u50 (R u20 Z898 20) 50),(R u37 Z1970 37),(R Z3259 u128 128),(R u50 (R u20 Z898 20) 50)⟩,⟨(R u20 Z1187 20),Z2217,Z3696,(R u20 Z1187 20)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1256 u17 17),(R u37 Z2291 37),Z3901⟩,⟨(R u65 Z443 65),Z1527,(R Z2430 u79 79),(R u65 Z443 65)⟩,⟨(R (R Z665 u69 69) u79 79),(R u100 Z1751 100),(R u121 Z2978 121),(R (R Z665 u69 69) u79 79)⟩,⟨(R u20 Z1001 20),Z2046,Z3424,(R u20 Z1001 20)⟩⟩,⟨⟨(R u1 Z104 1),Z1339,Z2340,(R (R Z3940 u15 15) u79 79)⟩,⟨Z503,Z1547,(R Z2485 u128 128),Z503⟩,⟨Z790,(R u100 Z1866 100),(R u121 Z3138 121),Z790⟩,⟨(R u21 Z1083 21),(R Z2086 u33 33),Z3560,(R u21 Z1083 21)⟩⟩,⟨⟨(R u100 Z174 100),Z1393,Z2365,(R (R Z3980 u15 15) u79 79)⟩,⟨Z542,Z1583,(R (R Z2777 u53 53) u56 56),Z542⟩,⟨Z819,(R u101 Z1933 101),(R Z3206 u128 128),Z819⟩,⟨(R u21 Z1144 21),Z2166,Z3644,(R u21 Z1144 21)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1504,Z2385,Z4077⟩,⟨Z596,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R u120 Z2909 120) u128 128),Z596⟩,⟨Z926,(R u37 Z1974 37),Z3263,Z926⟩,⟨(R u20 Z1199 20),Z2221,Z3749,(R u20 Z1199 20)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u121 Z1274 121),(R u101 Z2311 101),Z3916⟩,⟨Z488,Z1533,Z2439,Z488⟩,⟨Z671,Z1765,(R u121 Z3037 121),Z671⟩,⟨(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148),(R u120 Z2051 120),Z3475,(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z125 65),Z1355,Z2344,Z3950⟩,⟨Z507,Z1554,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z507⟩,⟨Z794,(R u101 Z1889 101),(R Z3155 u117 117),Z794⟩,⟨(R u85 Z1107 85),(R u121 Z2102 121),Z3601,(R u85 Z1107 85)⟩⟩,⟨⟨(R u100 Z182 100),(R u21 Z1456 21),Z2369,Z4040⟩,⟨Z554,Z1592,(R (R Z2804 u114 114) u117 117),Z554⟩,⟨Z823,(R u101 Z1940 101),Z3211,Z823⟩,⟨(R u85 Z1158 85),Z2170,Z3665,(R u85 Z1158 85)⟩⟩,⟨⟨Z395,Z1512,Z2394,Z4122⟩,⟨Z604,Z1646,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z604⟩,⟨(R u51 (R u20 Z943 20) 51),(R u101 Z1995 101),Z3320,(R u51 (R u20 Z943 20) 51)⟩,⟨(R u120 Z1218 120),Z2253,Z3810,(R u120 Z1218 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1229 u84 84),Z2262,Z3825⟩,⟨Z404,Z1518,Z2409,Z4139⟩,⟨(R Z616 u92 92),(R (R Z1657 u92 92) u128 128),(R u121 Z2935 121),(R Z616 u92 92)⟩,⟨(R u51 Z956 51),Z2011,Z3327,(R u51 Z956 51)⟩⟩,⟨⟨Z87,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2325,Z3924⟩,⟨Z496,Z1540,(R (R (R Z2458 u44 44) u64 64) u176 176),Z496⟩,⟨Z713,(R u100 Z1800 100),(R u57 Z3111 57),Z713⟩,⟨(R u85 Z1062 85),(R u120 Z2057 120),Z3524,(R u85 Z1062 85)⟩⟩,⟨⟨Z139,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2353,(R (R Z3964 u15 15) u79 79)⟩,⟨Z521,Z1566,(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179),Z521⟩,⟨(R Z800 u15 15),(R u37 Z1906 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z800 u15 15)⟩,⟨Z1128,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3610,Z1128⟩⟩,⟨⟨Z284,(R u85 Z1478 85),Z2374,Z4055⟩,⟨Z565,Z1606,(R u120 Z2840 120),Z565⟩,⟨(R u20 Z894 20),(R u37 Z1960 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u20 Z894 20)⟩,⟨(R u85 Z1169 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3690,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1248 57),(R u37 Z2278 37),Z3871⟩,⟨(R u1 Z420 1),Z1524,Z2416,(R u1 Z420 1)⟩,⟨Z650,(R u50 Z1732 50),(R u121 Z2941 121),Z650⟩,⟨(R u20 Z990 20),(R u100 Z2042 100),Z3373,(R u20 Z990 20)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1336 u92 92),Z2333,Z3931⟩,⟨Z500,Z1544,Z2474,Z500⟩,⟨Z723,(R u116 (R u100 Z1847 100) 116),(R Z3129 u53 53),Z723⟩,⟨(R u21 Z1077 21),(R u57 Z2074 57),Z3550,(R u21 Z1077 21)⟩⟩,⟨⟨(R u20 Z158 20),(R Z1390 u92 92),Z2359,(R (R Z3971 u15 15) u79 79)⟩,⟨(R Z533 u15 15),(R Z1577 u15 15),(R u50 Z2770 50),(R Z533 u15 15)⟩,⟨Z816,(R u37 Z1910 37),Z3194,Z816⟩,⟨(R u21 Z1133 21),Z2161,Z3633,(R u21 Z1133 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1500,Z2380,Z4068⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 (R u116 Z2886 116) 120),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u50 (R u20 Z899 20) 50),(R u37 Z1971 37),(R Z3260 u128 128),(R u50 (R u20 Z899 20) 50)⟩,⟨(R u20 Z1188 20),Z2218,Z3697,(R u20 Z1188 20)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1265 121),(R Z2299 u173 173),Z3902⟩,⟨(R u65 Z447 65),Z1529,(R Z2432 u79 79),(R u65 Z447 65)⟩,⟨(R (R Z666 u69 69) u79 79),(R u100 Z1753 100),(R u121 Z2979 121),(R (R Z666 u69 69) u79 79)⟩,⟨(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148),(R u100 Z2048 100),Z3430,(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1340 u92 92),Z2341,Z3944⟩,⟨Z504,Z1550,(R Z2486 u128 128),Z504⟩,⟨Z791,(R u37 Z1875 37),(R u121 Z3143 121),Z791⟩,⟨(R u21 Z1085 21),(R u121 Z2093 121),Z3561,(R u21 Z1085 21)⟩⟩,⟨⟨(R u100 Z176 100),Z1447,Z2366,Z4034⟩,⟨Z546,Z1584,(R u120 Z2793 120),Z546⟩,⟨Z820,(R u101 Z1934 101),(R Z3207 u128 128),Z820⟩,⟨(R Z1154 u151 151),Z2167,Z3651,(R Z1154 u151 151)⟩⟩,⟨⟨Z353,Z1507,Z2387,Z4078⟩,⟨Z598,Z1634,(R u57 Z2924 57),Z598⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R Z1983 u167 167),Z3317,(R (R (R Z932 u81 81) u84 84) u114 114)⟩,⟨(R Z1206 u56 56),Z2222,Z3750,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z1277 121),(R u101 Z2313 101),Z3917⟩,⟨Z489,Z1536,Z2444,Z489⟩,⟨Z674,(R u51 Z1782 51),(R u121 Z3038 121),Z674⟩,⟨(R u21 Z1046 21),Z2052,Z3517,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1358,Z2345,Z3951⟩,⟨Z512,Z1557,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z512⟩,⟨Z795,(R u101 Z1891 101),Z3158,Z795⟩,⟨(R u85 Z1108 85),(R u121 Z2106 121),Z3602,(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 Z185 100),(R u21 Z1458 21),Z2370,Z4041⟩,⟨Z558,Z1597,Z2806,Z558⟩,⟨(R Z824 u79 79),(R u101 Z1941 101),Z3231,(R Z824 u79 79)⟩,⟨(R u85 Z1159 85),Z2188,Z3666,(R u85 Z1159 85)⟩⟩,⟨⟨Z400,Z1513,Z2399,Z4123⟩,⟨(R Z612 u92 92),(R Z1653 u92 92),(R u121 Z2930 121),(R Z612 u92 92)⟩,⟨(R u20 Z944 20),(R u101 Z1996 101),Z3321,(R u20 Z944 20)⟩,⟨Z1222,(R u100 Z2254 100),Z3811,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z1239 57),(R u100 Z2264 100),Z3854⟩,⟨Z405,Z1519,Z2411,Z4140⟩,⟨(R Z617 u92 92),(R (R Z1658 u92 92) u128 128),(R u121 Z2937 121),(R Z617 u92 92)⟩,⟨Z979,Z2020,Z3328,Z979⟩⟩,⟨⟨Z88,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2329,Z3925⟩,⟨Z497,Z1541,(R (R (R Z2460 u44 44) u64 64) u176 176),Z497⟩,⟨Z718,Z1809,(R u57 Z3112 57),Z718⟩,⟨(R u85 Z1066 85),Z2064,Z3525,(R u85 Z1066 85)⟩⟩,⟨⟨Z141,Z1387,Z2354,(R (R Z3965 u15 15) u79 79)⟩,⟨Z522,Z1571,(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179),Z522⟩,⟨(R Z801 u15 15),(R u37 Z1907 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z801 u15 15)⟩,⟨Z1129,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3612,Z1129⟩⟩,⟨⟨Z285,(R u85 Z1481 85),Z2375,Z4056⟩,⟨Z570,Z1614,(R u120 Z2841 120),Z570⟩,⟨(R u50 (R u20 Z896 20) 50),(R u37 Z1961 37),Z3257,(R u50 (R u20 Z896 20) 50)⟩,⟨(R u85 Z1170 85),Z2214,Z3692,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1251 57),(R u37 Z2284 37),Z3896⟩,⟨(R u65 Z434 65),Z1525,Z2420,(R u65 Z434 65)⟩,⟨Z651,(R (R Z1734 u33 33) u36 36),(R u121 Z2944 121),Z651⟩,⟨(R u20 Z992 20),(R u120 (R u100 Z2043 100) 120),Z3375,(R u20 Z992 20)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1337 u92 92),Z2335,Z3938⟩,⟨Z501,Z1545,(R Z2482 u128 128),Z501⟩,⟨Z777,(R u116 (R u100 Z1854 100) 116),(R u121 Z3132 121),Z777⟩,⟨(R u21 Z1078 21),(R u57 Z2076 57),Z3551,(R u21 Z1078 21)⟩⟩,⟨⟨(R Z163 u36 36),(R Z1391 u92 92),Z2361,(R (R Z3972 u15 15) u79 79)⟩,⟨(R Z534 u15 15),(R Z1579 u15 15),(R u50 Z2771 50),(R Z534 u15 15)⟩,⟨Z817,(R u37 Z1911 37),Z3204,Z817⟩,⟨(R u21 Z1140 21),Z2164,Z3641,(R u21 Z1140 21)⟩⟩,⟨⟨Z333,Z1501,Z2382,Z4069⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2889 120),(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R u50 Z901 50),(R u37 Z1972 37),(R Z3261 u128 128),(R u50 Z901 50)⟩,⟨(R u20 Z1193 20),Z2219,Z3742,(R u20 Z1193 20)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1268 121),(R u101 Z2304 101),Z3903⟩,⟨Z455,Z1530,(R Z2434 u79 79),Z455⟩,⟨(R (R Z668 u69 69) u79 79),Z1756,(R u121 Z2982 121),(R (R Z668 u69 69) u79 79)⟩,⟨(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148),(R u120 (R u100 Z2049 100) 120),Z3446,(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z117 65),Z1341,Z2342,Z3945⟩,⟨Z505,Z1551,(R Z2487 u128 128),Z505⟩,⟨Z792,(R u37 Z1879 37),(R u121 Z3144 121),Z792⟩,⟨(R u85 Z1103 85),(R u121 Z2096 121),Z3598,(R u85 Z1103 85)⟩⟩,⟨⟨Z178,(R u21 Z1449 21),Z2367,Z4035⟩,⟨Z547,Z1586,(R u120 Z2794 120),Z547⟩,⟨Z821,(R u101 Z1936 101),(R Z3208 u128 128),Z821⟩,⟨(R u85 Z1156 85),Z2168,Z3661,(R u85 Z1156 85)⟩⟩,⟨⟨Z370,Z1510,Z2388,Z4114⟩,⟨Z600,Z1635,(R u57 Z2925 57),Z600⟩,⟨Z936,(R u101 Z1986 101),Z3318,Z936⟩,⟨Z1216,Z2250,Z3752,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 Z1280 121),(R u101 Z2316 101),Z3918⟩,⟨Z491,Z1537,Z2450,Z491⟩,⟨Z687,(R u51 Z1785 51),(R u121 Z3041 121),Z687⟩,⟨(R u21 Z1050 21),(R u120 (R u100 Z2054 100) 120),Z3519,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2346,Z3952⟩,⟨Z515,Z1558,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z515⟩,⟨Z796,(R u101 Z1895 101),Z3166,Z796⟩,⟨(R u85 Z1109 85),(R u121 Z2109 121),Z3603,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z188 u84 84),(R u21 Z1462 21),Z2371,Z4048⟩,⟨(R Z559 u79 79),(R Z1600 u79 79),(R u51 Z2823 51),(R Z559 u79 79)⟩,⟨(R Z825 u79 79),Z1957,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z825 u79 79)⟩,⟨(R u85 Z1166 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3668,(R u85 Z1166 85)⟩⟩,⟨⟨Z401,Z1514,(R Z2404 u15 15),Z4124⟩,⟨Z613,(R (R Z1654 u92 92) u128 128),(R u121 Z2931 121),Z613⟩,⟨(R u51 (R u20 Z945 20) 51),(R u101 Z1998 101),Z3322,(R u51 (R u20 Z945 20) 51)⟩,⟨(R u120 Z1223 120),Z2256,Z3817,(R u120 Z1223 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
