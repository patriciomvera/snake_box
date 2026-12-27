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
private def s2753631 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 57349) (lf 57349)) (lf 128104447402149) (lf 5436448837) (lf 1621353597059760168)) (node (node (lf 9887797121271134789636) (lf 126454038577176) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 106114751783081) (lf 14698602707) (lf 2007219)) (node (node (lf 963853893275631750) (lf 139652339056726) (lf 963853893275631750) (lf 963853893275631750)) (lf 16845873339) (lf 1810525) (lf 1139548161054703836)) (node (lf 123705863905425) (lf 35738289045536) (lf 53332689952801) (lf 3211553))) (node (node (node (lf 11074084997) (lf 3162463) (lf 11074084997) (lf 11074084997)) (lf 12483674284) (lf 8707854109071898083468) (lf 1941613)) (node (node (lf 1771031555610981269512) (lf 1376296) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 7084346957107568115856) (lf 52232641372183) (lf 16980549861)) (node (lf 118757994471560) (lf 139101174472891) (lf 105181121531399715726917660) (lf 1148555360443678942)) (node (lf 125905692598437) (lf 1459221259950268420) (lf 6913040483) (lf 3326247))) (node (node (node (lf 9597689991) (lf 3309933) (lf 9597689991) (lf 9597689991)) (lf 15906218149) (lf 16040714439) (lf 69826438291535)) (node (node (lf 3422740499) (lf 126455112319016) (lf 3422740499) (lf 3422740499)) (lf 134153036513444) (lf 136904298930391) (lf 2039929)) (node (lf 4093878285) (lf 35738356244535) (lf 139103053717661) (lf 3350935)) (node (lf 56628540203047) (lf 13893165191) (lf 130307766132901) (lf 3277107))) (node (node (node (lf 9739988966106397196292) (lf 1179664) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16040468655) (lf 15101206733) (lf 130857723297968)) (node (node (lf 30238247673863) (lf 126456722931776) (lf 30238247673863) (lf 30238247673863)) (lf 1107986125593821334) (lf 6376104027) (lf 16980598971)) (node (lf 53330676293661) (lf 140200686117047) (lf 12913288357382577635406) (lf 3227925)) (node (lf 1035923583082487942) (lf 14564335753) (lf 468430992672604198) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (lf 1044931881915957412) (lf 7315497029) (lf 1908967)) (node (node (lf 112710479126669) (lf 1277980) (lf 112710479126669) (lf 112710479126669)) (lf 12953460911) (lf 6241820755) (lf 2023603)) (node (node (lf 1677910025) (lf 138553498501216) (lf 1677910025) (lf 1677910025)) (lf 35738222026781) (lf 68725718605909) (lf 9335178535360133824700)) (node (lf 1008894837687255184) (lf 106115691323553) (lf 53332622934048) (lf 3326241))) (node (node (node (lf 13221798021) (lf 3293535) (lf 13221798021) (lf 13221798021)) (lf 7315267629) (lf 7449747535) (lf 1639370194458083372)) (node (node (lf 114910844559501) (lf 1753174) (lf 114910844559501) (lf 114910844559501)) (lf 3959840787) (lf 51682885550102) (lf 2007269)) (node (lf 120407060603027) (lf 12953559213) (lf 123709890977949) (lf 1148553160883421374)) (node (lf 11611185285) (lf 15369674949) (lf 1876069) (lf 3260715))) (node (node (node (lf 10134610055) (lf 3244399) (lf 10134610055) (lf 10134610055)) (lf 3288719399) (lf 1712209) (lf 1648386740299874350)) (node (node (lf 1946361875) (lf 116560447045686) (lf 1946361875) (lf 1946361875)) (lf 34638307680279) (lf 136903762043033) (lf 1121531563521933528)) (node (lf 121508719763613) (lf 69823350956079) (lf 9298167940976811278492) (lf 3293449)) (node (lf 10847144912193109417990) (lf 127008023109831) (lf 9003056068993060733092) (lf 3195197))) (node (node (node (lf 10268778631) (lf 126453501706256) (lf 10268778631) (lf 10268778631)) (lf 12819226767) (lf 1712273) (lf 129757943038128)) (node (node (lf 47832446984199) (lf 117661971955796) (lf 47832446984199) (lf 47832446984199)) (lf 4228358203) (lf 8255168603) (lf 2072701)) (node (lf 53330676293649) (lf 864796144299327662) (lf 140202833862871) (lf 3162391)) (node (lf 22542605918217) (lf 1044953874094915720) (lf 131407143297191) (lf 3293509)))) (node (node (node (node (lf 73733) (lf 3162451) (lf 73733) (lf 73733)) (lf 1044931881915941000) (lf 14027432133) (lf 1908965)) (node (node (lf 1216014781417381894) (lf 116558702215196) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 11879686313) (lf 134705007206597) (lf 1859795)) (node (node (lf 88520954929289) (lf 138553766936676) (lf 88520954929289) (lf 88520954929289)) (lf 68723839311917) (lf 53332555767837) (lf 69827243663423)) (node (lf 55528357437477) (lf 106115624304800) (lf 123709890896033) (lf 3260709))) (node (node (node (lf 2617319431) (lf 3195235) (lf 2617319431) (lf 2617319431)) (lf 7315365933) (lf 7449862223) (lf 15906676909)) (node (node (lf 7674638256168252850316) (lf 2031736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466515) (lf 9076798002144061571222) (lf 16712130775)) (node (lf 1286173) (lf 139101174472877) (lf 123709890928845) (lf 3195139)) (node (lf 1368103) (lf 1026937276964839556) (lf 59930430971973) (lf 3211569))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (lf 7449468967) (lf 1513254010252525584) (lf 17114718415)) (node (node (lf 5704491033) (lf 126456051843126) (lf 5704491033) (lf 5704491033)) (lf 34088551858198) (lf 14564368537) (lf 8523849851)) (node (lf 8117414157133615939724) (lf 96114251527134608856891438) (lf 69825498701915) (lf 3260685)) (node (lf 100616656707719) (lf 14027382981) (lf 61029942616135) (lf 3326269))) (node (node (node (lf 92919001325701) (lf 1245208) (lf 92919001325701) (lf 92919001325701)) (lf 26941189333009) (lf 6107603027) (lf 811091)) (node (node (lf 100615582834835) (lf 136353669906516) (lf 100615582834835) (lf 100615582834835)) (lf 4228341787) (lf 14967087323) (lf 68726792364093)) (node (lf 10625756967207516176400) (lf 35738356260913) (lf 1008928926708973774) (lf 3293463)) (node (lf 57727112224777) (lf 745549) (lf 9076843046387410583718) (lf 3227975)))) (node (node (node (node (lf 303109) (lf 3244381) (lf 303109) (lf 303109)) (lf 163831125229612) (lf 15906480325) (lf 2040041)) (node (node (lf 113261375774854) (lf 126454307012636) (lf 113261375774854) (lf 113261375774854)) (lf 106114751733905) (lf 1098997070630109380) (lf 16980582645)) (node (node (lf 972865490711134344) (lf 139653412798566) (lf 972865490711134344) (lf 972865490711134344)) (lf 11658900734477227884572) (lf 68725718556749) (lf 69827176546366)) (node (lf 10773348923201055662084) (lf 1613893) (lf 1013431976714698912) (lf 3211559))) (node (node (node (lf 2617434119) (lf 3228009) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 14027448519) (lf 139104127590605)) (node (node (lf 188435) (lf 105564391079976) (lf 188435) (lf 188435)) (lf 12617924772) (lf 123709622509781) (lf 17114783927)) (node (lf 4093878299) (lf 16980091037) (lf 123709890863261) (lf 3260675)) (node (lf 30239321546759) (lf 1468220762757849094) (lf 468429893160960036) (lf 3326257))) (node (node (node (lf 22541666164743) (lf 3309947) (lf 22541666164743) (lf 22541666164743)) (lf 4058562945784431820814) (lf 123709085573265) (lf 140203773452463)) (node (node (lf 1243039678521819140) (lf 116561118134336) (lf 1243039678521819140) (lf 1243039678521819140)) (lf 135801968320663) (lf 136904298930329) (lf 8523833403)) (node (lf 35736342732825) (lf 11732696719070832541742) (lf 69825364451415) (lf 3244303)) (node (lf 127005875364007) (lf 14564253833) (lf 56631493189671) (lf 3277119))) (node (node (node (lf 10268844169) (lf 116558433779736) (lf 10268844169) (lf 10268844169)) (lf 35737416605713) (lf 12470404365078758055954) (lf 2023669)) (node (node (lf 118209782161559) (lf 125358687682646) (lf 118209782161559) (lf 118209782161559)) (lf 4501284810151336230938) (lf 16846151899) (lf 563017030879117372)) (node (lf 106113677893777) (lf 292768064666468384) (lf 1144036915530088654) (lf 3244315)) (node (lf 468400752277372936) (lf 1794253) (lf 66527500755045) (lf 3162443))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 155653) (lf 155653)) (lf 97318121808009) (lf 6241787981) (lf 15638257893)) (node (node (lf 86321394720901) (lf 136349643374616) (lf 86321394720901) (lf 86321394720901)) (lf 97318524493969) (lf 14430134419) (lf 2056439)) (node (node (lf 963870385950048390) (lf 125359358771296) (lf 963870385950048390) (lf 963870385950048390)) (lf 12819325083) (lf 53332555817045) (lf 1139548161054703804)) (node (lf 123708011454617) (lf 35738154827808) (lf 53332555735073) (lf 3244321))) (node (node (node (lf 13221568645) (lf 3211615) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 1695823) (lf 68726792429645)) (node (node (lf 2951623176328392572936) (lf 1490998) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1466419) (lf 51682885648454) (lf 16980549845)) (node (lf 1270064574820999186) (lf 12685107357) (lf 105181121517887267174711324) (lf 1148555360443678910)) (node (lf 11342749829) (lf 14295867589) (lf 194620404039779) (lf 3162411))) (node (node (node (lf 10134560903) (lf 3342701) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 16040845519) (lf 69826438291503)) (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 16376103076) (lf 123709622509721) (lf 1121531563521933528)) (node (lf 6241361933) (lf 69823350956091) (lf 139103053652125) (lf 3178761)) (node (lf 56628540137479) (lf 15503909063) (lf 9003074085041039229124) (lf 3309875))) (node (node (node (lf 9740061023700435124228) (lf 100065222246416) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819226791) (lf 123709085556881) (lf 1071986469257216176)) (node (node (lf 47830433718279) (lf 136352327729216) (lf 47830433718279) (lf 47830433718279)) (lf 1107989974220062870) (lf 6241869907) (lf 17114816731)) (node (lf 35736342700049) (lf 140200686117039) (lf 123710025195735) (lf 3277077)) (node (lf 1035927981531652230) (lf 1044953874766020804) (lf 495453140528185382) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 5167947789) (lf 15638257833)) (node (node (lf 918828891648401540) (lf 92369446043676) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702673) (lf 6241820741) (lf 2056419)) (node (node (lf 18143619768329) (lf 139653010145376) (lf 18143619768329) (lf 18143619768329)) (lf 68723839311931) (lf 51133398294557) (lf 1139544861982818492)) (node (lf 1008911880453062800) (lf 106115557105825) (lf 53332622835744) (lf 3178789))) (node (node (node (lf 882795696314450053) (lf 3318163) (lf 882795696314450053) (lf 882795696314450053)) (lf 4094009381) (lf 6375989319) (lf 1639378441399271468)) (node (node (lf 6493974569610265067656) (lf 1835104) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1378133375436873746) (lf 122609976533143) (lf 2007253)) (node (lf 119857237680274) (lf 12953559197) (lf 139103053766869) (lf 9408965512754617893054)) (node (lf 15369347237) (lf 14295801989) (lf 59930162520133) (lf 3309867))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (lf 4228259887) (lf 53331750412305) (lf 17114718439)) (node (node (lf 5704458259) (lf 117659958689846) (lf 5704458259) (lf 5704458259)) (lf 30239992635415) (lf 15101272277) (lf 136905708339416)) (node (lf 846764701413228684) (lf 69823216705591) (lf 9298154428528259072156) (lf 3326217)) (node (lf 100617059377319) (lf 118211393151111) (lf 9003074083391570215076) (lf 3244349))) (node (node (node (lf 11342520455) (lf 138548129792016) (lf 11342520455) (lf 11342520455)) (lf 16040583343) (lf 15101206673) (lf 1007715)) (node (node (lf 10256632912558071889926) (lf 123159530176596) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 4094124083) (lf 6376087579) (lf 68727732019293)) (node (lf 10625756950164750401552) (lf 1144019871287689390) (lf 140202833862863) (lf 3211543)) (node (lf 26940786663433) (lf 1044953874766020744) (lf 9076870068535266394310) (lf 3342661)))) (node (node (node (node (lf 2483101701) (lf 3277139) (lf 2483101701) (lf 2483101701)) (lf 385069) (lf 14832771277) (lf 15638241449)) (node (node (lf 1216014783430647814) (lf 117658213859356) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 106114751766673) (lf 9003002018649834406084) (lf 1859763)) (node (node (lf 119307817394327) (lf 139653278580836) (lf 119307817394327) (lf 119307817394327)) (lf 68723839311901) (lf 68725987057741) (lf 69827243532351)) (node (lf 55528088969221) (lf 869299194305052832) (lf 1013431976714764496) (lf 3309861))) (node (node (node (lf 4764803079) (lf 3228003) (lf 4764803079) (lf 4764803079)) (lf 7315234829) (lf 6375989263) (lf 16980484301)) (node (node (lf 7674638256168252850312) (lf 2064508) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550856883) (lf 9076770979996205891734) (lf 16712130743)) (node (lf 2214830107) (lf 139101174472861) (lf 139103322218709) (lf 3219847)) (node (lf 30239724216359) (lf 1630279) (lf 59930162274341) (lf 3244337))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228243471) (lf 15101206735) (lf 17114718383)) (node (node (lf 5704458245) (lf 136351656640566) (lf 5704458245) (lf 5704458245)) (lf 30239925518358) (lf 136903762026649) (lf 8389615707)) (node (lf 990895282651873420) (lf 11732696719620923932726) (lf 53332690001999) (lf 3293453)) (node (lf 127005875314855) (lf 14564253893) (lf 57731273252903) (lf 3162431))) (node (node (node (lf 10268778629) (lf 92369177608216) (lf 10268778629) (lf 10268778629)) (lf 35737416622097) (lf 5704933395) (lf 811059)) (node (node (lf 118207768879251) (lf 138552693194836) (lf 118207768879251) (lf 118207768879251)) (lf 8254906427) (lf 16846135515) (lf 68727664902236)) (node (lf 88521223381137) (lf 35738356260897) (lf 1144037465621479638) (lf 3326231)) (node (lf 216195324652584968) (lf 745551) (lf 9076870068535266164902) (lf 3260743)))) (node (node (node (node (lf 565253) (lf 3277149) (lf 565253) (lf 565253)) (lf 1433773) (lf 13758931085) (lf 16712016041)) (node (node (lf 44533509398541) (lf 136349911810076) (lf 44533509398541) (lf 44533509398541)) (lf 12953460905) (lf 1098999269653364932) (lf 16712114405)) (node (node (lf 118757994471574) (lf 138555109113976) (lf 118757994471574) (lf 118757994471574)) (lf 11658900736126696652828) (lf 51132995575837) (lf 69827176415294)) (node (lf 1315106069726666756) (lf 55531042086981) (lf 1013431976446263456) (lf 3227943))) (node (node (node (lf 4764917767) (lf 3178861) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 14966989007) (lf 139104127590573)) (node (node (lf 417811) (lf 117659019165736) (lf 417811) (lf 417811)) (lf 134153036513444) (lf 14564384981) (lf 16577781975)) (node (lf 6241361947) (lf 139100905906333) (lf 139103322218653) (lf 3293443)) (node (lf 56628540153895) (lf 1468229558850871302) (lf 486445941139210276) (lf 3162419))) (node (node (node (lf 13745036271621) (lf 3342715) (lf 13745036271621) (lf 13745036271621)) (lf 11879702695) (lf 15101206733) (lf 1144045712428351662)) (node (node (lf 1237015) (lf 117660629778496) (lf 1237015) (lf 1237015)) (lf 855784546461073558) (lf 16711884953) (lf 13946306041455445753914)) (node (lf 53328528777241) (lf 106115691405495) (lf 69825364418639) (lf 3326223)) (node (lf 127005875298439) (lf 15637995657) (lf 61029808136231) (lf 3309887))) (node (node (node (lf 11342585993) (lf 117657945423896) (lf 11342585993) (lf 11342585993)) (lf 35737416572945) (lf 14430150867) (lf 2056437)) (node (node (lf 118209782145171) (lf 126458199326806) (lf 118209782145171) (lf 118209782145171)) (lf 12819341499) (lf 14967070875) (lf 68726725247036)) (node (lf 123705863938193) (lf 35738289143856) (lf 1843297) (lf 3277083)) (node (lf 468400752277356552) (lf 1794255) (lf 57731273498665) (lf 3195211))))) (node (node (node (node (node (lf 155655) (lf 3178833) (lf 155655) (lf 155655)) (lf 128104447385737) (lf 7315529805) (lf 15638257893)) (node (node (lf 95117487743109) (lf 138548666662936) (lf 95117487743109) (lf 95117487743109)) (lf 11879702697) (lf 14698569875) (lf 2023651)) (node (node (lf 1253401) (lf 126458870415456) (lf 1253401) (lf 1253401)) (lf 9224227824150620029082) (lf 68725987057755) (lf 1139548161054572732)) (node (lf 123708011454609) (lf 106115691421873) (lf 53332622934096) (lf 3277089))) (node (node (node (lf 11074117765) (lf 3244383) (lf 11074117765) (lf 11074117765)) (lf 3288703013) (lf 5436465223) (lf 68726792429613)) (node (node (lf 2951695233922430500872) (lf 1572928) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 3959873587) (lf 51682885648406) (lf 2072821)) (node (lf 1270064576834265106) (lf 16980091067) (lf 123709890978005) (lf 1148555360443547838)) (node (lf 15369314469) (lf 15369609413) (lf 15504023779) (lf 3195179))) (node (node (node (lf 11208302727) (lf 3162479) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 14966972559) (lf 1648386740300070990)) (node (node (lf 14161207443) (lf 139649252048936) (lf 14161207443) (lf 14161207443)) (lf 1499191) (lf 16711885015) (lf 136905708437736)) (node (lf 6241624093) (lf 35738356211759) (lf 9298167940976811344076) (lf 3211529)) (node (lf 10846928735012546469894) (lf 14430036103) (lf 9003074085041039229092) (lf 3326259))) (node (node (node (lf 9731907719) (lf 117657408552976) (lf 9731907719) (lf 9731907719)) (lf 11745419407) (lf 1843409) (lf 130857723101360)) (node (node (lf 47832447000599) (lf 138551351017536) (lf 47832447000599) (lf 47832447000599)) (lf 9076653868811560468630) (lf 8255152219) (lf 17114816699)) (node (lf 53328528744465) (lf 140200551866551) (lf 140202833862875) (lf 3293461)) (node (lf 1384489) (lf 972891882010476680) (lf 131407277777063) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3293521) (lf 1204359) (lf 1204359)) (lf 1044928033423917192) (lf 7315628109) (lf 15638257833)) (node (node (lf 918828892453732493) (lf 100066027552796) (lf 918828892453732493) (lf 918828892453732493)) (lf 106114751766697) (lf 50583239802948) (lf 2056403)) (node (node (lf 2214797321) (lf 126459138850916) (lf 2214797321) (lf 2214797321)) (lf 68723570860061) (lf 53332555767885) (lf 2089087)) (node (lf 1008911880453030032) (lf 869299194305052832) (lf 53332488618016) (lf 3195173))) (node (node (node (lf 1105927) (lf 3342687) (lf 1105927) (lf 1105927)) (lf 7315234853) (lf 7449731143) (lf 16980484325)) (node (node (lf 7674566190327676371080) (lf 1867876) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1499315) (lf 9076798002144061571270) (lf 17114800375)) (node (lf 119859250954395) (lf 16980123837) (lf 121510733455517) (lf 3162371)) (node (lf 15369281669) (lf 15369543813) (lf 59930162520101) (lf 3326251))) (node (node (node (lf 11208417415) (lf 3309935) (lf 11208417415) (lf 11208417415)) (lf 7449485359) (lf 53331750395921) (lf 16040911055)) (node (node (lf 5704491027) (lf 123157516910646) (lf 5704491027) (lf 5704491027)) (lf 34638307581975) (lf 123709622493337) (lf 136905574121688)) (node (lf 990879889489084556) (lf 69823216672815) (lf 1826911) (lf 3178765)) (node (lf 96218610196615) (lf 127008023044231) (lf 9003074085041038983332) (lf 3277117))) (node (node (node (lf 84122371432581) (lf 139647641436176) (lf 84122371432581) (lf 84122371432581)) (lf 1450033) (lf 1728595) (lf 1007699)) (node (node (lf 10256777027746147745798) (lf 125358553464916) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 8254890043) (lf 8255135771) (lf 68727732019261)) (node (lf 10625756967207516209176) (lf 1144019321196298414) (lf 140202699612375) (lf 3227927)) (node (lf 57727649128487) (lf 1044953874766004360) (lf 9076870068535266394278) (lf 3162439)))) (node (node (node (node (lf 4630585349) (lf 3178845) (lf 4630585349) (lf 4630585349)) (lf 483373) (lf 15906513101) (lf 16712016101)) (node (node (lf 113809185431687) (lf 123155772080156) (lf 113809185431687) (lf 113809185431687)) (lf 12953460909) (lf 990910679573217476) (lf 1728691)) (node (node (lf 119307280507017) (lf 136354877866086) (lf 119307280507017) (lf 119307280507017)) (lf 68723570745373) (lf 53332555702301) (lf 69826438225983)) (node (lf 55528357404677) (lf 106115624206496) (lf 8302034753247350751392) (lf 3326245))) (node (node (node (lf 1543626759) (lf 3309923) (lf 1543626759) (lf 1543626759)) (lf 3984766962290204639244) (lf 7449731087) (lf 16980484269)) (node (node (lf 7674638256168252833928) (lf 2080894) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282388627) (lf 9076798002144061472918) (lf 17114783975)) (node (lf 33537319477275) (lf 12684992669) (lf 123709890928797) (lf 3227907)) (node (lf 25841275035655) (lf 56630687948871) (lf 486445941139456068) (lf 3260721))) (node (node (node (lf 1122313) (lf 3195259) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 1712335) (lf 16040714415)) (node (node (lf 5704491013) (lf 138550679928886) (lf 5704491013) (lf 5704491013)) (lf 34088551759894) (lf 16711950553) (lf 8389615675)) (node (lf 990895282853224588) (lf 11732696719620923932718) (lf 69825498701911) (lf 3162383)) (node (lf 127004935774343) (lf 15637995717) (lf 61029808365639) (lf 3211583))) (node (node (node (lf 11342520453) (lf 100065759117336) (lf 11342520453) (lf 11342520453)) (lf 35737416605737) (lf 6107619411) (lf 679987)) (node (node (lf 100615582834823) (lf 139652204838996) (lf 100615582834823) (lf 100615582834823)) (lf 3959840795) (lf 14832853147) (lf 68727664902204)) (node (lf 106113677893785) (lf 35738356162593) (lf 1144037465621479630) (lf 3162395)) (node (lf 468400752277372964) (lf 181425459019852) (lf 9076870067985174806694) (lf 3293511)))) (node (node (node (node (lf 4630814725) (lf 3293533) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 15906611405) (lf 1908905)) (node (node (lf 26940249612297) (lf 138548935098396) (lf 26940249612297) (lf 26940249612297)) (lf 11879653521) (lf 1098999269854716100) (lf 16712114389)) (node (node (lf 118757524684936) (lf 139654620758136) (lf 118757524684936) (lf 118757524684936)) (lf 12953559227) (lf 68725718556701) (lf 69826371108926)) (node (lf 11611218085) (lf 55531042021381) (lf 1013430876934635680) (lf 3260711))) (node (node (node (lf 4765048839) (lf 3195245) (lf 4765048839) (lf 4765048839)) (lf 12684992677) (lf 16040730831) (lf 1135037413527748780)) (node (node (lf 679955) (lf 123156577386536) (lf 679955) (lf 679955)) (lf 16376103090) (lf 119311441764505) (lf 16577781943)) (node (lf 4093911069) (lf 9298023808194401632412) (lf 139103053717709) (lf 3318163)) (node (lf 56627600613383) (lf 14430101703) (lf 130307497681061) (lf 3195187))) (node (node (node (lf 22541666164741) (lf 83572547584016) (lf 22541666164741) (lf 22541666164741)) (lf 12819243183) (lf 1712333) (lf 16040960177)) (node (node (lf 30238247673875) (lf 123158187999296) (lf 30238247673875) (lf 30238247673875)) (lf 1107989974220161190) (lf 9150593986187843240088) (lf 17114833147)) (node (lf 35736342732817) (lf 140200686117051) (lf 12913153249393756520526) (lf 3178773)) (node (lf 819750800968704134) (lf 15638077637) (lf 495453140528414790) (lf 3326271))) (node (node (node (lf 11342651529) (lf 123155503644696) (lf 11342651529) (lf 11342651529)) (lf 11215841098488869093392) (lf 14698586323) (lf 2007267)) (node (node (lf 118209782145159) (lf 136353804124246) (lf 118209782145159) (lf 118209782145159)) (lf 12685107379) (lf 16846119067) (lf 139105067049149)) (node (lf 123708011454621) (lf 35738289143840) (lf 53332690051153) (lf 3326235)) (node (lf 97318121824421) (lf 14631420108) (lf 66527500754985) (lf 3244363))))) (node (node (node (node (node (lf 141838207991812) (lf 3211601) (lf 141838207991812) (lf 141838207991812)) (lf 792726454291169416) (lf 6241755205) (lf 16712016103)) (node (node (lf 95118293082253) (lf 139648178307096) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783057) (lf 1744981) (lf 2023635)) (node (node (lf 2214797335) (lf 136354475212896) (lf 2214797335) (lf 2214797335)) (lf 1548349) (lf 53332555816989) (lf 1139548160517701820)) (node (lf 864779649611399312) (lf 106115691421857) (lf 436900847076114464) (lf 3293473))) (node (node (node (lf 13221601413) (lf 3277151) (lf 13221601413) (lf 13221601413)) (lf 4094042157) (lf 6376005711) (lf 68726792233005)) (node (node (lf 2951695242168969052172) (lf 1736788) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 3691405331) (lf 47834259308566) (lf 16443547861)) (node (lf 102814874558611) (lf 139100906021021) (lf 139103322218715) (lf 1148555359906676926)) (node (lf 125905424130181) (lf 13758931077) (lf 15436906723) (lf 3244331))) (node (node (node (lf 13355786375) (lf 3211631) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 8781650092566125265038) (lf 1648378493358686254)) (node (node (lf 945853788618670227) (lf 105565330604086) (lf 945853788618670227) (lf 945853788618670227)) (lf 34638307680295) (lf 14564384921) (lf 136905708437720)) (node (lf 3394471143134332141580) (lf 69823350956087) (lf 8265136760400524181660) (lf 3227913)) (node (lf 10847144907794660253702) (lf 15503777927) (lf 8707908163813707907236) (lf 3178813))) (node (node (node (lf 92919001325703) (lf 125353990062096) (lf 92919001325703) (lf 92919001325703)) (lf 16040452263) (lf 15101206673) (lf 130857454665904)) (node (node (lf 47832446984211) (lf 139650862661696) (lf 47832446984211) (lf 47832446984211)) (lf 1531963) (lf 6376087635) (lf 16846119099)) (node (lf 53330676293657) (lf 140200551833775) (lf 123710025162959) (lf 3326229)) (node (lf 26940786663461) (lf 1044949476048404616) (lf 128108608413863) (lf 3260741)))) (node (node (node (node (lf 9798992004) (lf 3342673) (lf 9798992004) (lf 9798992004)) (lf 1044931881915957384) (lf 6241755149) (lf 16712016101)) (node (node (lf 918828892453707908) (lf 105563585773596) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318390276241) (lf 121510599237843) (lf 2056371)) (node (node (lf 17593863946248) (lf 136354743648356) (lf 17593863946248) (lf 17593863946248)) (lf 35738221912093) (lf 68725987057749) (lf 69827243663455)) (node (lf 1351717) (lf 106115624304816) (lf 123710025212065) (lf 3227941))) (node (node (node (lf 1543577607) (lf 3162467) (lf 1543577607) (lf 1543577607)) (lf 4094009357) (lf 5302181903) (lf 15906676941)) (node (node (lf 7674638247921714299016) (lf 1884262) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1532083) (lf 8191327264458147414166) (lf 16712130791)) (node (lf 119859250946194) (lf 106115557073053) (lf 139103053766813) (lf 3187075)) (node (lf 1026915284316102788) (lf 125907840311429) (lf 55531981545509) (lf 3178801))) (node (node (node (lf 13355901063) (lf 3342703) (lf 13355901063) (lf 13355901063)) (lf 4228243495) (lf 1513262256791076940) (lf 16040911023)) (node (node (lf 1946361861) (lf 125356540198966) (lf 1946361861) (lf 1946361861)) (lf 34088551858214) (lf 16711885013) (lf 2056315)) (node (lf 990895282853224602) (lf 11732417495893935570990) (lf 53332690034775) (lf 3244301)) (node (lf 127005338443943) (lf 1035945575865442438) (lf 1892455) (lf 3309885))) (node (node (node (lf 9731907717) (lf 85772107743256) (lf 9731907717) (lf 9731907717)) (lf 35737416622121) (lf 5839167571) (lf 1007667)) (node (node (lf 10256777044238822162438) (lf 126458065109076) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 4228341811) (lf 4501428942933745877018) (lf 68727731888189)) (node (lf 10625756967207516209168) (lf 1581121) (lf 140202699579599) (lf 3277079)) (node (lf 26940786647049) (lf 647245) (lf 8781695141208057757862) (lf 3211591)))) (node (node (node (node (lf 106501) (lf 3195229) (lf 106501) (lf 106501)) (lf 483375) (lf 14832738501) (lf 15638241449)) (node (node (lf 95667176464518) (lf 125354795368476) (lf 95667176464518) (lf 95667176464518)) (lf 11879686289) (lf 1098999269854716114) (lf 9224480056518695862450)) (node (node (lf 87971199107208) (lf 138553901154406) (lf 87971199107208) (lf 87971199107208)) (lf 11658630518499585654812) (lf 68725987057693) (lf 69827176546398)) (node (lf 1315075283132653572) (lf 106115489988768) (lf 1013431976714764448) (lf 3162407))) (node (node (node (lf 4764852231) (lf 3342691) (lf 4764852231) (lf 4764852231)) (lf 11879686309) (lf 4058707078566841466894) (lf 15906480301)) (node (node (lf 1204243) (lf 100066832859176) (lf 1204243) (lf 1204243)) (lf 12550824083) (lf 9076798001593970114710) (lf 17114783959)) (node (lf 1946378253) (lf 16980091053) (lf 139103322218701) (lf 3252619)) (node (lf 56628003282983) (lf 56630687883271) (lf 486445941139456036) (lf 3309873))) (node (node (node (lf 22541129293831) (lf 3219847) (lf 22541129293831) (lf 22541129293831)) (lf 7449468943) (lf 15101206735) (lf 140203773452495)) (node (node (lf 1243008891927805956) (lf 139650191573046) (lf 1243008891927805956) (lf 1243008891927805956)) (lf 105015642742935) (lf 15101272217) (lf 8523833435)) (node (lf 1318945) (lf 11732696719620923899950) (lf 69825498701903) (lf 3211535)) (node (lf 100617059360903) (lf 13356277897) (lf 61029808365607) (lf 3244351))) (node (node (node (lf 92919001391241) (lf 105563317338136) (lf 92919001391241) (lf 92919001391241)) (lf 26941055115281) (lf 5839151123) (lf 67076786634802)) (node (node (lf 118207768879239) (lf 123159664394326) (lf 118207768879239) (lf 118207768879239)) (lf 8254873627) (lf 14967070931) (lf 68727664771132)) (node (lf 123705863938201) (lf 35738221944865) (lf 1144037465621446862) (lf 3195163)) (node (lf 468396903785332744) (lf 1695949) (lf 1908841) (lf 3342663)))) (node (node (node (node (lf 9463472261) (lf 3342685) (lf 9463472261) (lf 9463472261)) (lf 1532079) (lf 15906480269) (lf 16712016041)) (node (node (lf 44533509398537) (lf 139648446742556) (lf 44533509398537) (lf 44533509398537)) (lf 12953460881) (lf 1761367) (lf 2040053)) (node (node (lf 972865490711134344) (lf 139654889193596) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115557187741) (lf 105180088500219139439820828) (lf 140203773386943)) (node (lf 95119098552453) (lf 1459212463857246212) (lf 1859683) (lf 3309863))) (node (node (node (lf 2582715319200744800263) (lf 3244397) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 11611185293) (lf 14966972615) (lf 1957999)) (node (node (lf 1812127763) (lf 125355600674856) (lf 1812127763) (lf 1812127763)) (lf 16376021156) (lf 15101272279) (lf 16577650871)) (node (lf 6241394717) (lf 1564735) (lf 121510330736797) (lf 3326211)) (node (lf 30239724199943) (lf 15503843527) (lf 130307766132933) (lf 3227955))) (node (node (node (lf 22541666230281) (lf 85771570872336) (lf 22541666230281) (lf 22541666230281)) (lf 11879702671) (lf 14027432081) (lf 130857723298000)) (node (node (lf 47830433718291) (lf 125357211287616) (lf 47830433718291) (lf 47830433718291)) (lf 1107989974220161174) (lf 1794139) (lf 16980599003)) (node (lf 53328528777233) (lf 106115691372719) (lf 12913288357932669026382) (lf 3195157)) (node (lf 1035927981531660455) (lf 15638143185) (lf 495453140528414758) (lf 3350935))) (node (node (node (lf 6198790635083801870468) (lf 125354526933016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11215908654132681342992) (lf 14295916691) (lf 2007251)) (node (node (lf 819738705199775878) (lf 138552827412566) (lf 819738705199775878) (lf 819738705199775878)) (lf 12685107355) (lf 9224371956933029675162) (lf 139104127525053)) (node (lf 106113677861009) (lf 292768064666468384) (lf 53332690051105) (lf 3178785)) (node (lf 92919941079177) (lf 1679437) (lf 66527500738601) (lf 3260747))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24861da85530945 0xb6e16d868905c5 0xae615c86810585 0xb7a171c1a9066a) (w 0x68c15c4681855a 0x2496368871a9247 0x52a493c46f0949 0x1232494c23d047e)) (q (w 0x882495c6f30cda 0x1c6a1aec35d06c6 0x1cc007492d8cda 0x19ec383492f80d2) (w 0xcac15e47078e16 0x1adc2b784ac8e17 0x178433982d29263 0x16402e80069267))) (q (q (w 0x171c33e85cc926b 0xd340d982ce8b8f 0x1e2c3d381990432 0x1cb439a872f0e6e) (w 0x1a4c2f64199800e 0x25405745cd8d12 0x1c82047c3fd011e 0x4ba49bc6870d1a)) (q (w 0x24e60a6815505fe 0x129249dc66f05a1 0x19fc24a493d8cea 0x1a3424b4495893a) (w 0x1c0224ec6a30e02 0x12c249fc6a30dba 0x1a1c25a49418d6e 0x159c1de84af895e)))) (q (q (q (w 0x250e33c82bc896b 0x19ec4a2c3ab0931 0x212c3ce49478d1a 0x252634187008f3b) (w 0x23c24a5c5a10bb9 0x21e24a6c4db09a2 0x25364a68883099e 0x253e26d84d7120d)) (q (w 0x253c44184d510f9 0x254636e8704929f 0x1b2e36686790d95 0x22aa366c8570ff5) (w 0x11942c949538306 0x255e352895092ab 0x1a743614959865a 0x1b7419b870492b7))) (q (q (w 0x135c26888ea92bb 0x14e1e2805292bf 0x23624b0c61f0d95 0xbdc092496389a2) (w 0xf0c25942f789da 0x259634c86c689db 0x128c4b3c66d0e2d 0x25ae1d1849292d3)) (q (w 0x242a4b6c4d711b9 0x135c455496f89ae 0x25ce36e870292e3 0x12ba4bac6ab092d) (w 0x13444644977878a 0x25ee1a3871a92f3 0x1dda4bec5f91205 0x5d4444477790ae))))) (q (q (q (q (w 0x26063b580ea92ff 0x8824c1c6190d95 0x1dac0764985833a 0x26261468220930f) (w 0xe5a4c5c3a30929 0x11942ce498d8536 0x264626b8894931f 0x1c1a4c9c6b30d91)) (q (w 0x1cf43b849958c5a 0x1eac41588008e7b 0x8823b8c21907ea 0x1ac436349978ca6) (w 0x266e0e882e09333 0xaf24cec6b30d8d 0x10d44b4499f8562 0xa6c1c74969885e))) (q (q (w 0x268e1e2800e9343 0x19824d2c19d0571 0xcb438249a78ca6 0x1d043d649a98d4a) (w 0x19fc25947ad8432 0x26b623d84969357 0x8324d7c6b905bd 0xd741c749b180a2)) (q (w 0x1c124d9c32d033a 0x8824dac3390d4a 0xcfc1c049b78dc2 0x1db6428876c9373) (w 0x26ee2a086a3092d 0x26f6296853f07f9 0x26fe1f4841107d5 0x8823b9c7410ee5)))) (q (q (q (w 0x18cc38349c1846e 0x12524e2c5431387 0x26d24e3c3a30a7e 0x272e2a089c98dba) (w 0xb6a4e6c3390579 0xd9411049cf8396 0xb0434a849a93a3 0x274e35581a50752)) (q (w 0x22124eac6ad0d89 0xa6c10849d78a1e 0x5dc0ba88dc93b3 0x27760bb88aa93b7) (w 0x1c6a4bbc56312ed 0x18b432f49df8dae 0x278e29b859293c3 0xff24f2c6b905c1))) (q (q (w 0x1eac10c49e78a5e 0x27a635686c68f57 0x196a4f5c53b1369 0x4a427f49ed8882) (w 0xa441084129890a 0xa340ce821093df 0x27c614d8394851b 0x27ce31a82910cd1)) (q (w 0x3a4fac92d0949 0x4824fbc0f701e6 0x1afc17049f982ea 0xab435289cc93f7) (w 0x3d4078800e939b 0x187414d820e93fb 0x28064fe88d693ff 0x280e0ba8333072d)))))) (q (q (q (q (q (w 0xff2279c4f30d2d 0x1e408c4a05938e 0x282636886f6940f 0xb3a505c3470701) (w 0xea42e44a0d868e 0x1b9e3738696941f 0x28461d1845d07d9 0x284e1fa86cd108d)) (q (w 0x19bc4bd4a158c8e 0x286636e8720942f 0x88250dc8510e69 0x1ff250ec325066e) (w 0x286e1fa80071436 0x260250fc3490c8d 0x1cce00387310e66 0xafa4c0c8510ff9))) (q (q (w 0x15542514a21855a 0x18e631c85c29447 0x289615b86e10d2d 0x882513c0890159) (w 0x279a193c3270676 0x1d0439f45438a86 0x1d0615880c68e7f 0xfd43a688530ff1)) (q (w 0x19c42da49e78102 0xacc34b4a29891a 0x28b632387189457 0x28be24683990b85) (w 0x1a5a518c2b30441 0x18cc1fe4a338dbe 0x28de1ad8390946b 0xff251cc1670b11)))) (q (q (q (w 0x199c33084390c6e 0x199c11d865e8873 0x28f632f863d1477 0x88221cc4390441) (w 0x3942544a3f8dca 0x9b43334a418aaa 0x2916224858c9487 0x1b12523c6d10de5)) (q (w 0x18843794a498d3e 0x1e9e3d382189497 0x293600387350e6e 0x293e39b8735000d) (w 0x2946131825b071d 0x18f2529c2950441 0x29563308667082a 0x43a52bc3070ded))) (q (q (w 0x12043734a5980be 0x29763d6884e94b7 0xaea52fc4090de5 0xac40074a61855a) (w 0x29960e7822094c7 0x2982533c33f0e31 0x1b3c3794a698356 0x29b633982ce94d7)) (q (w 0xfd2537c66b0b69 0xc7411047fd8ffa 0xcd4191822094e3 0x123433686f694e7) (w 0x29de34c86c494eb 0x171253cc21d06d1 0x8f415e4a7b8c5a 0x29fe15182c094fb))))) (q (q (q (q (w 0x1cd639b87351269 0x223a31dc63b0b89 0x1c6a39bc16702b6 0x1cb400349358cde) (w 0x1cbe070872d8e5e 0x1622540c5110b11 0x3942534a8382b6 0x2a1e1b08722950b)) (q (w 0x2a12544c0db0951 0x15342c44a8b88de 0x2a3e070810e951b 0x2232548c6dd0e45) (w 0xd0c52e4a938a22 0x1c5c38d82550c8e 0x2a5e02a810e952b 0x3a54cc4cf0d91))) (q (q (w 0x19d41694a9b88fe 0x21c0584a9d894e 0x1dd64298774953f 0x2c254ec0e51539) (w 0xad434b4aa1852e 0x15542c44aa388fe 0x2a9e41d862a954b 0x22d24adc4d312b5)) (q (w 0x29743234aa99412 0x2ab621482551557 0x1b361fa86cd1045 0x9940554aaf8ac2) (w 0x2ace03e81209563 0xe0a55ac0db094d 0xca45384ab784f6 0x2ae611e833c94e3)))) (q (q (q (w 0x2aee28081570b31 0xe0a55ec47b0931 0x2a6255fc31302b2 0x10543304ac18d3a) (w 0x99404c44158cce 0x2b1630c86c89587 0x2b1e25386710bb9 0xe541c8828714e1)) (q (w 0x2b2e068888c9593 0x2662566c60f0d89 0x8dc15d49998982 0x2b3e11d87030d1e) (w 0x882568c2890729 0x402569c35b06be 0x266256ac00b0012 0x158c25649998d3e))) (q (q (w 0x120c2594ad78902 0x3a56cc6bf01f6 0x15a43924adb81f6 0x88256ec6bf06c2) (w 0xe5a18fc31f065e 0x215c3f14adf852a 0xe5a570c8070fc7 0x1441704ae382fa)) (q (w 0x190c3b84ae5809e 0x19c42f04ae78c82 0x2bae23283ec95d3 0x17b2576c4d51305) (w 0x11408f4aef8b4a 0x48401082be95e3 0xe5c1af831e95e7 0xc7c51b4af5872a))))))) (q (q (q (q (q (q (w 0x2bd414a82890442 0x2bd61448a70946f 0x167256fc32915bd 0x2be629b8af788b6) (w 0x2bee22b85670b35 0xb7c12d80f503c1 0x1cc0904afd85ba 0x18fc1d985f495ff)) (q (w 0x2c0e19f89249603 0xd8439185e505b9 0xaf417d8ab88bcb 0x96c1ca4ab9857e) (w 0x2c1e34782bc960b 0x12342808b098e0a 0xd6c1af8a529617 0xb72529c391072e))) (q (q (w 0x2ba42534b0d83b2 0x2c3e28e8a0895d3 0x2c4635c836105b9 0xfaa589c0210571) (w 0x1340ee4b1580fe 0x1c0a58bc26305ae 0x130c08f4b198c5a 0x270612e89c09637)) (q (w 0x270258ec0470be1 0xe5c15e82c3055e 0x2c7e1ae8ad08587 0x19f4590c6930575) (w 0x2c9632587209647 0x2c9e33e8693057d 0x1c8a594c6ab1579 0xd741ca8b2b84c2)))) (q (q (q (w 0x18442328666965b 0x1cfe39f8006965f 0x180c598c6bb0be1 0x2c1416e4b338b4a) (w 0x19e45434b0586be 0x76c1704a878cf6 0xe541af8a70966b 0xbec1b54b37872e)) (q (w 0x194c32581e09673 0x2cee35c872305ba 0xcf24e8c36713a1 0x6b415f4b3d843e) (w 0x99c16e4b3f8d52 0x1b741b387231683 0x98c1704b438d72 0x8845a2c2ad0d02))) (q (q (w 0x177a5a3c6830dc2 0x1af45864b498b42 0x2d2e35e8680961b 0x2d363408b451671) (w 0x250253eca7d057d 0x240814b4f8ad2 0x27443404b518016 0x2d562d085e096a7)) (q (w 0x2d361568b4d0579 0x1a025a9c6b916a5 0x28725abc3610d72 0x1c8a5a1c2ad1686) (w 0xea40d74b59947e 0x2d7615f849916b7 0x125a5afc04d05b9 0xd7c5684b618a66))))) (q (q (q (q (w 0x2b4619883210442 0x2d8e19883210441 0x17aa5b2c68f0e45 0x8c24c4b678b4a) (w 0x2dae368871896d3 0x1ca43928653147d 0x245c189889896db 0xfd44c087e496df)) (q (w 0x2bd452949818742 0xb0c1c84b37966e 0x1a0c39442c3865a 0xac408147278e4e) (w 0x8fc0d74729855a 0x12c5614025804a 0x12d625f84b4847f 0x1a02561c69f14c1))) (q (q (w 0x1a7c5104b718d66 0x2dd63598a4896e7 0x250a594c4bd1651 0x1a944ae49438d12) (w 0x283e3538a0e92bb 0x126231dc6a10c75 0xcdc5674b778d56 0x25a62ad8968959f)) (q (w 0x2c2a2f2c6b90bc9 0x1cec0034b0b8d4a 0x1cc639880068e77 0x862003c739000d) (w 0x1e9410c47398f46 0x8663d482188f47 0xaaa3d2c7bf0555 0x1ef415547a98f82)))) (q (q (q (w 0x1efe3e182aa8f7b 0xaaa3ddc7bb0555 0x1fe41fa42ab8f8a 0x1f0e3fd83f48f83) (w 0xfd23e2c7ff07e9 0x200c1fa47f99002 0x1fee409847887eb 0x168a23cc81108f1)) (q (w 0x20dc2d147ff9066 0x200e41885a29003 0x168a408c8350b45 0x216c36d45a3905e) (w 0x20be42a86da9027 0x1f4a36dc8590db5 0x214c3aa47d390a6 0x1da642987688eab))) (q (q (w 0x1fb23cbc8530f2d 0x214c41047ed90a6 0x20c642988449043 0x1eea39cc8530e71) (w 0x214c3e047bb90a6 0x11e642984788f83 0x1d7a2d1c8530b45 0x215c3c6475f90ae)) (q (w 0x1f2642b87c88f1b 0x20f240bc857102d 0x215c398483390ae 0x1e8e42b87a28e63) (w 0x1f0a3dec8570f79 0x215c40147c390ae 0x20be42b882e9007 0x1d823a3c8510e8d)))))) (q (q (q (q (q (w 0x21443c7476190a2 0x1e6e428879a8f1f 0x1fc23f2c8510fc9 0x214441c47f190a2) (w 0x1e9642887a4906b 0x1e423ffc8510ffd 0x212c3f347919096 0x1d4642587508fcf)) (q (w 0x1fca3dac84b0f69 0x212c40547f39096 0x1e42580069017 0x1f1210cc84b0431) (w 0x20ac3a447c59096 0x1d4e41587528e93 0x1e1a3b2c82b0ec9 0x20ac3f447879056))) (q (q (w 0x1fd641587f48fd3 0x2072406c82b1019 0x20ac414481d9056 0x1cee415873a9053) (w 0x1f723fcc82b0ff1 0x1f7c3ad47dd8fbe 0x1e563ef87948eb7 0x1e823bec7df0ef9)) (q (w 0x1f7c3a547a18fbe 0x1d9e3ef87668e97 0x1e223e8c7df0fa1 0x1f7c3dc47898fbe) (w 0xaae3ef82aa8f73 0x23a3efc6a5159d 0x19441fe408f8012 0x172a41bc9371057)))) (q (q (q (w 0xff241cc6fb0c42 0x18cc41b883d8ad6 0x14cc24b849d08fa 0xea41f6449d8d46) (w 0x211623288378c22 0xafc53e8021035d 0x11941d683ec9097 0x1af42f848518c22)) (q (w 0xcf242ac1d310a7 0xafc2e282af0c62 0x6943548b270572 0x159441e48578c26) (w 0x216e121870490b3 0x1b9453e833d0579 0x27444d7433d8d1e 0x119430e83ea959f))) (q (q (w 0x8a4204877096f3 0xda25bdc5b70b72 0x1b7450c872504d6 0x2df60d182be86d3) (w 0x2e063528b7f855a 0x164a19ec67b0679 0x2e162b58b8388ae 0x27025c3ca9b12e9)) (q (w 0x83c10682dd06ca 0x1ae4325860b0b9a 0x74c2f64b8983a6 0xe6424d4b8b8c96) (w 0x2e3e15182d0971b 0x2e4615c802502a9 0x2e4e2db866b0de5 0x2e5623984711435))))) (q (q (q (q (w 0x19c415c818f0b71 0x8ec4db4b97891a 0x29324dbc7070e0a 0x1c925ccc1b7037a) (w 0x1a941614b9b8dba 0x2e760d881f48587 0x8825cfc2af0579 0x293a143c293050e)) (q (w 0x15444ef429381ba 0x2fe05f812293bf 0x2d225d0c68d0965 0xb340fc4ba38376) (w 0x37450d4ba5821e 0x2ea63678704974f 0x2eae2c2871b0a02 0x29325d6c2a51499))) (q (q (w 0x6440c981b90196 0x218a5d7c1fb03f2 0x1c3b74287850e 0x32c01c8bb181de) (w 0x2ece08781f901a6 0x2ed643181791119 0xb025dbc10705a1 0x63c5c7c107171e)) (q (w 0x1cfa5dcc6a503f6 0x34c0658bbb81c2 0x16439f4bbd821e 0x2efe0658bbd00ba) (w 0x3745e0c2a705a1 0x2f160d987a69787 0xe425e3c5030919 0x15442c44bc982ae)))) (q (q (q (w 0x7d25e6c5031797 0x1adc5cd4bcf8392 0xd4c10b835697a3 0x228c1b088b486a7) (w 0x2f4e2b683fc86af 0x19da5eac67505a1 0x63c1604bd78b56 0x2f6e370870497b3)) (q (w 0x2f7618c82190f99 0x2f2a5efc0070ec5 0x8dc0d74bcb8a0e 0x16dc0c9839e97c3) (w 0xab415e4be38b6a 0x2f9e25d849697cb 0x2fa623d86a50a82 0xd145d287350f4d))) (q (q (w 0xe0c18783810682 0x8c45ee47358192 0x2fb60dd85e097d7 0xff2498c3bd1261) (w 0x14f44b54bef8a56 0x2fce064873a97e3 0xb4a5fac66f059d 0x6e45d64bf78372)) (q (w 0x2f0c16a82d101a6 0x20c03780b497f3 0x2ff61c988a497f7 0x228a5ffc15b1111) (w 0x2182600c889139a 0x3841494c0382f2 0x362602c2d30527 0x7dc0c98c05054e)))))))) (q (q (q (q (q (q (q (w 0xac434b4c058ec2 0x246407f86dd0b4e 0x12b425883c3078a 0x301e23d86a50976) (w 0x32408780cf1775 0x3026287858c9777 0x1ce4605c7c7062d 0x293a607c2ed181b)) (q (w 0x1e9c0dc80d30196 0x304633786d505a6 0x304437b82e91819 0x30143d34c1197f2) (w 0x1b542db81ef03ce 0x8643ec4c138cd6 0xba460bc355182b 0x1bec60786f29833))) (q (q (w 0x11ec3558be6981f 0x1bdc3698aae97cf 0xba438c4c1b9412 0x30763fc8aaf0f56) (w 0xc3460fc6d50ded 0x308e35b872a9843 0x2b6a612c6ab1289 0xd2c3d14c2781fa)) (q (w 0x8a413f8bf90f62 0x92c126871897f3 0x2f2619f8bc89853 0x32c33a812305f2) (w 0x1f0c18d839b091a 0x1ec43bb87c90f46 0x56c1148c2904fe 0x1c0a615c16502ce)))) (q (q (q (w 0x30b619c86a50d9e 0x30b42ab85511855 0x30ae19c86210b0a 0x30b6125824d0e39) (w 0x18ac42187b904fe 0x8a461584050b02 0x22d22c0c16502ce 0x18842c08c2b92e6)) (q (w 0x59c45283390d4a 0xe4396458197fe 0x32c2d9810f03ee 0x1144246805f01a6) (w 0x21043e0880d08e2 0x1014213862b1076 0x22ca617c58d0b12 0x16061148c2f0b02))) (q (q (w 0x2e3a617c66f176d 0x18fc3328635035e 0xe4c19f8c2f0e32 0x3004430846917f6) (w 0xce40ab86a503ca 0x25ca5c7c16502b6 0x22d41ae8bfb8c6a 0x55c3528b8f17fa)) (q (w 0x59c452833902ce 0x1c6431f8664971f 0x2e3e5c78bfe97fb 0x2f344518bbf07e9) (w 0x18d41ae8bd09803 0x300445a8c3192e6 0x1534352839b139a 0x201a600c339084e))))) (q (q (q (q (w 0xab45ec4c338f86 0x2efc01c88c703ee 0x43c06583f50e7e 0x30cc228805f04f6) (w 0x43c01c81f6986b 0xb3417c4c3780b2 0x7dc18d87ab01de 0x9ec13b8271021e)) (q (w 0x1f34407845100be 0x1c39f873b0ede 0x63c2db8673186e 0x13ac27480cb0572) (w 0x4c419c8c01186a 0x1604514839d0736 0x16342c484270d4a 0xd722c0c26d171e))) (q (q (w 0x3444444c018c6a 0x30ce6198450986b 0x30d261cc0d1111d 0x1ec22c0c8b30b02) (w 0x30ee13f862b1066 0x2a9a61ec229080a 0x8a42028aa78f82 0x310602e81f6987f)) (q (w 0x2ffc5f4cbe9114d 0x2fa65f488889887 0x2a9a621cc431165 0x2fd46144c458452) (w 0x1c5a5fac24b0492 0x311e33585a10c8e 0x9fc10a822516f6 0x31263e187b1108e)))) (q (q (q (w 0x9fc625c7390f5d 0x313e00d85ba989b 0xb3a621c5811885 0x79c1674c518696) (w 0x314e2da85bb0ce6 0x12b262ac34b1899 0x22bc62bc6bb0786 0x30cc20085b50b42)) (q (w 0x229c23d84bb187e 0x30fe213854d0aa2 0x301a62cc2290c55 0x168445388b50d6e) (w 0x1f8c4198c5917c6 0x109c2a68451100e 0xcb4352810517ca 0xab460388a698b7))) (q (q (w 0x16840c782c10d12 0x100420285b50b76 0x15340828c3f18b6 0xff2603c32d0d4a) (w 0x12bc2958c3f877a 0x11ec25d8bf1092e 0x31425f8c6a51192 0x1cfc3f54c51854a)) (q (w 0x317600d8c5b873e 0x31742dd81931435 0x154405c80e1154e 0x12ec4dd889e98bf) (w 0x210c47a8bbb08f6 0x1a94310862b12e6 0x51c06c4c61865a 0x2abc39684eb0eba)))))) (q (q (q (q (q (w 0x16ec62981931832 0x38462f8c6118ba 0x36c05c8be517e2 0x9dc138844d021e) (w 0xcb4603805f0136 0x1624213854d06de 0x12c204dc6a50b1a 0x229c275c47b0976)) (q (w 0x314a630c6bf180f 0x31845f88a0d18aa 0x79c614810f01b6 0x19cc335822503de) (w 0x100420285b50b76 0x1afc5f84c539866 0x236406d8c5f09d6 0x9ec13b844d021e))) (q (q (w 0x15342a88c5300be 0x192c50c4bf1884e 0x234446b86bb18a7 0x22d462988ae98ab) (w 0x2f8c2d08c550d7e 0x201c3f1883318b2 0x314e213854d08a2 0x43c35f80db180d)) (q (w 0x16ec2d081ef18aa 0x314c20084050b6a 0x7ac1694c078a9a 0x64c6274c53821e) (w 0x3740708731189f 0x31645f1867318a6 0x114440387e31066 0x1cc4411856098bf)))) (q (q (q (w 0x64c62980dd01c2 0x10142da85bb0ce6 0x301c62f83f10802 0x1adc2754c07884e) (w 0x236447380db18c3 0x301c02f827b021e 0x16342c0809b17e2 0x26e62185890a9a)) (q (w 0x29fa2c0cc3111ad 0x1cfc3fb4a7f831e 0x3bc3b983f497e3 0x76450e4c07986e) (w 0xbbc3d287a69887 0x310e621891898c7 0x28b2632c2671439 0xca45b64c678db2))) (q (q (w 0x1782634c361071e 0x30946134c6b8ce6 0x31b623d84bb09d6 0xfd204dc09b1165) (w 0x89c311827f0f72 0x15442ab86f31852 0xe32637c6d11412 0x2294638c3570656)) (q (w 0x31ce0b3815717fe 0x31d6125824905a9 0x304611481071822 0x89c617824b181d) (w 0x31cc60886fb0de6 0x59c0ad826d18de 0xbac33b4c1182ca 0x31341758bb6985f))))) (q (q (q (q (w 0xb3a63bc2291832 0x304c0f38c798496 0x1bcc5c982270cde 0x31dc37b4c138df6) (w 0x31de1148c4d0daa 0x64c18b8a4f0f95 0x38433781f70dee 0x2f0c16a82cf0216)) (q (w 0x42e10b824b0492 0x31cc609822918ee 0x59c0b28c1118de 0x1dc2608c26d02b6) (w 0x89c6148c6f0616 0x15442c684271412 0x304e36886f30c46 0x30742d685e10c8d))) (q (q (w 0x3bc61b80390076 0x304c02f810f0196 0x1dbc50482271852 0x15443fc884d0f8a) (w 0x109c36886f30c46 0x109c1fa8bbf0b1a 0x1bcc31185510b1a 0xc3406c4c7b8da2)) (q (w 0x1dbc07780010ee2 0x2e43e087c50eba 0x109c609805f021e 0x89c61485510b1a) (w 0x1b4437986231412 0xdc45fe4c1398f6 0x19da5fec6d104da 0x31fe3238c7d8b42)))) (q (q (q (w 0x21343b88c1d054a 0x2e43e287fb0ff2 0x2ff4637805f021e 0x18843118c7b1826) (w 0x15443798c29044e 0x109c22486d11412 0x188c22847fb8b1a 0x1edc36a880d0de6)) (q (w 0x109c5fec27f189a 0x307611386fa9827 0x202c2284c6f8c4a 0x306c06883170f9a) (w 0x28a263dc58d084e 0x31ea640c6230736 0x16346378c13042e 0x20342284c139902))) (q (q (w 0x306c1858c7b8f56 0xc2c60f4c83884e 0x9bc641858c983f 0x304e6408c6f1826) (w 0x7dc5d882cb0ced 0x12342d985ab186e 0x2abc60786d308e2 0x43c06980d10196)) (q (w 0x304c02f827b04e2 0x16342138c6f1902 0x109c6378bfc9827 0x13ac4644bfd8b1a) (w 0x201c3de86769907 0x7dc05c85ad08a2 0x32418b4c85821e 0x114440387c90e62))))))) (q (q (q (q (q (q (w 0x1142643c05d00b2 0x64c0708a4f1012 0x43c0fb8c8501ba 0x1b4c27386f3190e) (w 0x16342138aaf1836 0x100453786f2990b 0x9246424c878c46 0x321c6378bfd042e)) (q (w 0x31ea5fecc110b1a 0x307c2c68c87084e 0x2b86570845098f7 0x31bc5fe826f18f5) (w 0x16b433b4bfd9822 0x2f7e5ef80d898f7 0x321648c86bb09d5 0x2aba630c8a718c2))) (q (q (w 0x31842d0867709ce 0x153436a86f705d6 0x1ea463d4c6181b6 0x33c52780e1186e) (w 0x139c60d86f3062e 0x20a43e385610da6 0x1eac39c82190f4e 0x9c408780b918c2)) (q (w 0x321c5fe805f04f6 0x163421387fb1826 0x1fee04d8c6f1822 0x249461682e91899) (w 0x63c15c4bfd9412 0x31bc63b8c0e9823 0x304c637810a9827 0x31cc0b2816702b6)))) (q (q (q (w 0x16240b3816517fa 0x9b404d8c6f0ff6 0x42e62a88d48137 0x2d223fdc03b0bc1) (w 0x245a5fec24d0492 0xb02609c7270c96 0x16842db4c55865a 0x31be53882b898c3)) (q (w 0x30c6352832d1861 0x10ac63bc4310bb9 0x43c05c873e9913 0x2272645c1ef0326) (w 0x2f92646c32d0656 0x23d2647c6a5065a 0xe43fd4c85990a 0x2fa65f488b28ff7))) (q (q (w 0x7bc3398c3d0b6d 0x32460878c5318ea 0x3162649c401073d 0x324c2dd8c95880a) (w 0x293c39f883f0fd6 0x326619f82ce992f 0x246430483c31661 0x326e17983549663)) (q (w 0x16d264ec64b0ccd 0x322c6204c9f8b42 0x310641d88430e5a 0x23943528a1d0581) (w 0x328e1568ca198de 0x3296352832d14c1 0x329e1f983f108a1 0x13c420e856f07f9))))) (q (q (q (q (w 0x25444b985811953 0x231c46b86a5065a 0x145406c458191aa 0x1ec43af87c30a1a) (w 0x43c12380b904fe 0x8940f781931946 0x10342dd4cab831e 0x3242914cad880e)) (q (w 0x293c40d8caf8196 0x1c62658c7fd0f8a 0x9fc3238215069e 0x1f643dc884d1852) (w 0x1f141fa87f90cd6 0x32b46228c610b6e 0x155c270857f1956 0x103c0a189e68f73))) (q (q (w 0x64c5d880350146 0x32b460340358172 0x9dc08780b9006a 0x13842ab87b900be) (w 0x11e201ac57f0afa 0x2f624484e3017a 0xfc23cc0cb0e59 0xfcc21a842d0a46)) (q (w 0x19dc2d0864707de 0x88201fc831017a 0x36c3404435810e 0x1c5c19f82ef007e) (w 0x1ebc36c88170e36 0x64c13f8c4d0f62 0x1afc11281ef03ce 0x8a461d403f985a)))) (q (q (q (w 0xab435f82dc8913 0x6c408681f68f73 0x19ac38d833f0f72 0xfc65684890b6e) (w 0xfe616815b02ca 0x1c5c631842918fd 0x2e441880bd0e36 0x313408787af0db2)) (q (w 0x30b411281ef04fe 0x140c3f18c92817b 0x10a43238c49108e 0x16ec335801b0e2e) (w 0x30f405e8c610b6e 0x2f62c58403185a 0x36c35f8b451945 0x1cc23d7c05f021e))) (q (q (w 0x1ec440bc0e101ba 0x7bc0c9827f021e 0x2e9c62949e7844a 0x16dc2dd86730036) (w 0x2e9e61b8cad188a 0x28c20781430101 0x1cb43ab874d0126 0x43c07080dd0e62)) (q (w 0x8940f7819313ce 0x15f42708557174e 0x2fe42da440f8afe 0xb4c60286730916) (w 0x9fc3d981e703de 0x9fc3d88817044a 0xe7a40bc2250326 0x2fe632388470fc6)))))) (q (q (q (q (q (w 0x148c40d87e7073d 0x313c2458bf907e6 0x16dc2dd866b0e2e 0x205c656848918c2) (w 0x12265fa815b02ca 0x1c5c42484290c8d 0x374335801b149e 0x31842db85bb186e)) (q (w 0x2fd461e89e71922 0x2f8c24585b48fcf 0x213c64a8c47102f 0x79c6458c410fd6) (w 0xb344ef49e78806 0x279e4f381f7174e 0x1a941968bc91755 0x122401f88d5118e))) (q (q (w 0xfe04d857f0b06 0x103a01ac0351145 0x2f201ac03517ea 0x1c1205ec58b0fce) (w 0xcb4207c2c10d1e 0x1ebc46a88c70d4a 0x16ec2458c968913 0x1da40774583989e)) (q (w 0x30dc2c18c951076 0x2e42808489031e 0x279a244c05f021e 0x43c05c848901c2) (w 0x162c05e805f0896 0xfc04d8035185a 0xfe2068c44806b 0x143428a876301b1)))) (q (q (q (w 0xdf41a187710432 0x43c05c82b9060e 0x59c0c781ef0326 0x155c270827504de) (w 0xd0c4238a2c817b 0x318433587710f86 0xfc05e8cad0b6e 0x9bc04d84e10aae)) (q (w 0x210a05ec03504ea 0x362244cc590f5a 0x1c5a06cc5030a0e 0x1dc421488170cd6) (w 0x1eb43b187eb01b2 0xdf41a184890432 0x43c05c82b9060e 0x9bc0c781ef0326))) (q (q (w 0x59c2c5840304ea 0xfc1a189de8b07 0x19ac54a47698912 0x1da63b485b718c2) (w 0xd0c33584890b6d 0x1da4214871d0e2e 0x2f42c585830806 0x9d413781670136)) (q (w 0x1b6438d4035806a 0x138455740bd8686 0x1da62458c5c8b07 0x16d23d7cc8d0571) (w 0x1a9420747e7881a 0x279e3258726881f 0x148a516c6ab11e5 0xe7c06487e51032))))) (q (q (q (q (w 0x22d23b4c48b0ed2 0x22cc352832d12a2 0x26c01a88a50a02 0x20661e185ea8fcb) (w 0x1fea5d3c64b0c12 0x3643e14bab8b42 0x36622888070ebe 0xb946218c651521)) (q (w 0x103c183837d067e 0x228c35f88b3055a 0x140406d8bb11756 0x64c0c780350136) (w 0x59c0f7810f0172 0x32b42c1475f8fca 0xe7c62c85ba8b07 0x32c40387e31066))) (q (q (w 0x160c2c580d908a2 0x366087805d195a 0x2104620881d195d 0xfcc3b485bb18b2) (w 0x43c02e81eb01b2 0x1f0a06cccad186e 0x31642dd8c930a06 0x114440387e31066)) (q (w 0x31840e44769995a 0x210c3cc8c591763 0x7dc05c873f0e62 0x160c3b4858a9793) (w 0x1da623483e68b07 0x246443686090786 0x1b746218b3097c7 0x1a9438387010d16)))) (q (q (q (w 0x3016183837c97f3 0x1b745e88705067e 0x18842dd839917c6 0x42c45986a517f2) (w 0x14042a6842b16aa 0x2a4463282e48217 0x1c14183837d067e 0x16ec1cc8be30dba)) (q (w 0x22cc3528bf90c42 0x2d5445186bf055a 0x160c085858b084a 0x14045e4805503d6) (w 0x36406d8cad186e 0x42e0b3827b04de 0x168441d87970391 0x7dc2dd85b918b2))) (q (q (w 0x32b4085805d0036 0xd404d875f186e 0x42e3f2826f02ce 0xc1c1be83410f4d) (w 0x3740708a4f0572 0x63c0f78193021e 0x316a2c1c27504de 0x210c62c85bb0916)) (q (w 0x162a3afccad0e7e 0x148c1f984e118be 0x33c62c8841103a 0x1d7c069801b0b76) (w 0x30dc65680d901ba 0xd404d810b0b06 0xd63f2827b02ce 0x155c2c584290e2d))))))))) (q (q (q (q (q (q (q (q (w 0x42e1a1837c81b3 0x1bd22c1c6eb18f5 0x2e45ef475f94de 0x2076014800e8fcb) (w 0x143c537cbe7114d 0xd604d80350a02 0x22b204dc059151d 0x640fb4035806a)) (q (w 0x2f261148c1c951f 0x1caa5f1c0d906b1 0x14045374bf98c96 0x7d461b8bb0980f) (w 0x1e8c3ce81910462 0x7ea5d8c7d50fb2 0x23ca02ec19300ba 0x13b260ec6bf18da))) (q (q (w 0x1f0a61dc47b0976 0x30dc0e4879917c6 0x7d463085b70cd6 0x2ec45ee81910462) (w 0x1444286850f05d2 0x16423c4bb18a06 0x84c18c8bb30f8e 0xe0c1c082e91762)) (q (w 0x301c288850f00ba 0x122c2dd4479806a 0x1f3418c81910462 0x11e4065809b000e) (w 0x174603850f0a22 0xd41c1838105d2 0x43c01c87e488f3 0x1a9451647e583f2)))) (q (q (q (w 0x2ec635f8680945b 0xae45f1c18f03f5 0x1adc32585f2986f 0x31062a68924987b) (w 0x2ea63fe8ba901b1 0x310e47289c911cd 0x2cc1c982690441 0x11a414f86e10c6a)) (q (w 0x218c5da89b50e0e 0x311e64688d5111a 0x2d41af835b0869 0x5e4234829f071a) (w 0x2f9205ac89d10d6 0x17c62380b50d4a 0x1eba05acc8d00aa 0x229428080b517c6))) (q (q (w 0x14442878479006a 0x188440b40b5980e 0x364367866b0e12 0xce462187fd0fc2) (w 0x223c3528a4f0e5a 0x5e604d850111ca 0x6bc0a9800b025d 0x3643fe4153804a)) (q (w 0xa241104435916a 0x26d43678434902f 0x26c52788b312a2 0x10d664680d30196) (w 0x254421a8ba9113d 0x26c5278c8d1166 0x22ca21ac0d30196 0x1e9a21ac4350d4a))))) (q (q (q (q (w 0x2ea62da866b05f2 0x34c065843502f1 0x14342888503016a 0x140423c8c070a1e) (w 0x5e635588a6816b 0x1c6a21ac1671149 0x2f8e1c98479867e 0x205c621cc8d116a)) (q (w 0x26d431a86cf0dc2 0x311e0ab8c8d0e0e 0xa7c38286cf1885 0x22cc4a88c4710be) (w 0x55c0b2815b191a 0x143c21a88b30d4a 0x140405a857f180e 0x301e2a684ae816b))) (q (q (w 0x37446b86b71905 0x15343e187310aa2 0x63c2dd4c4381b6 0x7e418a8bc4988f) (w 0x2024228805f1836 0x109c04d80c9149e 0x3126610858d0b12 0x11440658a4f1011)) (q (w 0x306a629c05900be 0x314c62dcc37060e 0x317621380d31902 0x28a620084051451) (w 0xe0c447833911c9 0x34c6298c37060e 0x109c62e8a2901a2 0x301a62ec58d0b12)))) (q (q (q (w 0x3172603c0db0766 0x317653780b5006a 0x123427485b30de5 0xe45278b950ffa) (w 0x43c0fd81f90196 0x317e21380d318a6 0x1eba632c0930141 0x314c0fd818f01a2)) (q (w 0x1624514842718be 0x2d401a80d30b1a 0x218a62ecc5d14de 0x1ee61ab87b9053e) (w 0x1c6a62fc5b30df5 0xba45d74c6d8aae 0xcac53088a298f7 0x31ec1684c7f97fe))) (q (q (w 0x123453a8675020e 0x7e40d98c0f0b66 0x31ca607c1fb0322 0x2e5a3dcc1650f72) (w 0x1b443798b978b66 0x303c5ff832b0f72 0x4340fd81f90362 0x21b25ffc16702b6)) (q (w 0xd2c5d74c73853e 0x31fc0d98c731772 0x4340fd81f9031e 0x22cc3528b8f12a2) (w 0x5940ad8bff191a 0xd462e8a6f086a 0x30440fa4a6f816a 0xc1c18887a3049e)))))) (q (q (q (q (q (w 0x22941c18381183e 0x321c2288807006a 0x2d42c68589084e 0x109c62d4baf80be) (w 0x2ebc2c68c870b12 0x2b825d7c0b5006a 0x2faa570cc930802 0xba40fa85bb049e)) (q (w 0x15841a48bdc9773 0x1f34410880b194e 0x2ee40c883190f8e 0x722405c2e9084e) (w 0x1e9c2d0879b0e6a 0xe040fa85b9049e 0x2b84405830f1822 0xba461b805900be))) (q (q (w 0x1741c18381060e 0x22942c68589084e 0x1cd65d780b5006a 0x282437b86d30ac1) (w 0xba45e181c89017 0x168418b8731042e 0x7d45c985b90c4a 0x31c25d7c7c900ba)) (q (w 0xb544468287176a 0x2ed63e18c430aa2 0x2ed20bcc17917c9 0x7a418b82e705d2) (w 0xdbc02e8baf0322 0x2ebe3e4805f00b2 0x2ed630483c31879 0x167c46887191662)))) (q (q (q (w 0x6dc12881b30dda 0x2e4c2dc81b1049e 0x2f2c3e14bb983ea 0x16342138c4906a6) (w 0x2f2c3e04beb8b12 0x2d545f582590c8a 0xc543d18bb903d2 0xc1c0bc8baf1842)) (q (w 0x20c404883b91016 0x1d543cb87ed1042 0x114440388050fa6 0x17402c805f15c2) (w 0x321c1b78589084e 0x6cc63240918b1a 0x1dac40380ef08a2 0x306c0a087310eae))) (q (q (w 0x7e401c80b90fca 0x109c02e8091021e 0x2462c68c870b12 0x6c45988bd11165) (w 0xb4c19f859f0b42 0x2ec2c082d10cee 0x310c2a884e709d2 0x201c2a687310f86)) (q (w 0xb4a077c42708a2 0x16ec33981e90212 0x16407784050b6a 0x174213805f15c2) (w 0x5e41b788a301df 0x307407788d48eab 0xdbc2a68755065a 0x1d5636c871881df))))) (q (q (q (q (w 0x1f4e6428c311165 0x293c4278c670f4d 0x1f4c08780b91776 0x320c5d281bb0366) (w 0x28b40bc82c10d12 0xe406d805d0fca 0x6440c781f9021e 0x1aec48b417983f6)) (q (w 0x307446a84eb0376 0x36c0bc832d11e6 0x1534077810f03f2 0x16342c48091084e) (w 0x24605a80350e6a 0xff2077c5411111 0x105c2a441799262 0x194450c44eb8932))) (q (q (w 0x1a9419b8bfa8e6b 0x1f9615182bc8fa7 0x6cc04980810141 0x7ec0fc80d10322) (w 0x11443ab874d00be 0x32c40787310e5a 0x1d360698bbf0136 0x109c3a68c531765)) (q (w 0x34c2c685891452 0x24604880b5006a 0x1a946188ca912e5 0xa2c110474d865a) (w 0x10d621a80909017 0x22d423d84bb02f1 0x229c444852d0a7e 0x6c43dc417982b6)))) (q (q (q (w 0x5e40868c0f03f2 0x59c0ad8a6f016a 0x5e601a84350122 0x5e4459874d1169) (w 0x299a0bcc43514de 0x19941c9874d8c7e 0x18844308469053e 0x55c5f486d10de6)) (q (w 0x1ee6243816502b6 0x20861838a091919 0x229c0868b9703f5 0x56c41086d10de6) (w 0x218414f8b8e9063 0x1ee441881651166 0x10d40bc815b1042 0x22b401a80b50122))) (q (q (w 0x1004202892a806b 0x1fe442086288123 0x191a0bcc405016b 0x1fc43fe4435909e) (w 0x208631086688f73 0x2932418c5ff1159 0x10143b84a2d8622 0xd6418803494cf)) (q (w 0x29be304864b0bd9 0x1eaa085c30b0215 0xe02570c26f04ea 0x7642f64b318692) (w 0xd44544b8f8c9e 0x31a414a8b6c806b 0x2ba5cbc6b906c2 0xd445840998132))))))) (q (q (q (q (q (q (w 0x2e961ac837c806b 0x17aa5d7c7d906b1 0xf0c32584b70d22 0xc1c5044bb38c12) (w 0x2eee1a283809773 0x1caa5f4c6230de5 0x17ac58b8beb8d16 0x1aec3258c3d1766)) (q (w 0x29f45ae4b178786 0x2d7661286ab0562 0x1f4c5fdc9d10e49 0xc3c3d54bff8dba) (w 0x306e1a18349181f 0x13ba60ec0bd0ee1 0x11c42464c318272 0x285e50b82d0987b))) (q (q (w 0x2d62621c35d16d9 0x2d6614a828906ba 0x2f92624c5a10b71 0x191a629c6ab0656) (w 0x182458b4c5b909a 0x317615282d0962f 0x17ec5d1842d0bc1 0x1052632c1bb0b42)) (q (w 0x2d64633c6090c96 0x11ec62b4c698c96 0xecc2574c578976 0xf0c1f54c7381b6) (w 0x115422e83fc98f7 0x320e370870298ff 0x17ca642c3471249 0x18d43814c8b8c9e)))) (q (q (q (w 0x1622648c221143a 0x15443fc4c938a02 0x9bc5dd4c958aae 0x155c2a887fc9777) (w 0x328e1138770992f 0x2f1a654c63f1691 0xa941674bc788e2 0x32be3378a0c9957)) (q (w 0xff2659c339081d 0xce44e24cb58dbe 0x32e62878588996f 0x143465dc44d0b19) (w 0x32fe28b8588997b 0xd7240bc295102d 0x1a3c15f4cc18fa6 0x36c1d984b69987))) (q (q (w 0x331e28788d4998b 0x332616080250295 0x3092145c28b0161 0xe9c1f64ccb88f6) (w 0x333e36986f2999b 0xfa2668c3c3095d 0x285a4dfc9bf0762 0x99c0ee4a17868e)) (q (w 0xfaa669c5f10bd6 0xf8a66ac06508d2 0xf8a66bc3eb0046 0x6ec0fa4cd98762) (w 0x2b1634f8ac499b7 0xd466ec4c50d62 0xf1407e84ae806b 0x3386241800e99bf))))) (q (q (q (q (w 0x28f2671c6d10e2d 0x194c3914ce58ca2 0x18cc29e893e99cf 0xd601a88a899d3) (w 0xff2675ca730579 0x1b3c52b4ced8846 0x33be2d8848c94af 0x162a678cbfd0701)) (q (w 0xf41dc4c899912 0xe843f4884099e7 0x8c400d8cf58c52 0x188c1cd892a99ef) (w 0xd140e082ce99f3 0x10a421285dc99f7 0x2d22644cc8919fb 0x63c15f4cff8c92))) (q (q (w 0x9e613c83829a03 0x1bea681c1cb05b9 0x15b42564d058c42 0x342611681969a0f) (w 0x2e2a5d3c6b7174d 0x14941fe4b8b8c16 0x30c0974d0b8a62 0x1ac426486c69a1b)) (q (w 0x1ce441d86288993 0x344626789829a1f 0xdf2689c1611501 0x10fc1e74d15868e) (w 0x346656f835c9a2f 0x6ba68dc6b91521 0x347638182410c5a 0x347e26c86b312c9)))) (q (q (q (w 0x1a84690c62d0e01 0x2b465688a529a47 0x1b1a59ac6bd1669 0x192c5ac46c789b2) (w 0x11841fe4d258d6a 0x2c760228b1c9a4f 0x472694c62f0cd1 0x12c2695c2e1008a)) (q (w 0x19744b94d2d81f2 0x2a443298b63071e 0x99c2f481e08cbb 0x1b409045e980a2) (w 0xcbc596831e9a5f 0x2cb630786ca865f 0xe42698c6b112c9 0x482699cadf06ba))) (q (q (w 0x2d6a69ac11b0086 0x2c9c2e44b5b8756 0x1cb43f083a09a6f 0x34ee53e81ae9a73) (w 0xaf269ec47d0935 0x6ac2e24d3f8d56 0x16942e24d418c62 0x2d061358b409a87)) (q (w 0x12526a2c47b0965 0x2d7c5b84b5b96b6 0x1c225afc2ad0d66 0x330432e4d478c5a) (w 0x19645b28b108cbb 0x1340f04b6583b2 0x2b3634d8acc9a93 0xccc6a5c54112a1)))))) (q (q (q (q (q (w 0x37c071873e9a9b 0x10de4b484369a9f 0x1b224b4c6190d89 0x28fa364c615098a) (w 0x274439387251682 0x354e144838e9aa3 0x124e26583a90925 0x26b25adc4cb16b5)) (q (w 0x2d6c15f4d558972 0x355e12d81e096b7 0x11943344d5985b6 0x357619a8a689ab7) (w 0x357e282854f0b11 0x35861888bc90705 0xb445e181c11759 0x159c5c14bad85aa))) (q (q (w 0x358e232859a9707 0xc0c4e04d65897e 0x165a6b3c3970722 0x56c2c64d698306) (w 0xaf4158881c9ad7 0x15546894d6d8572 0x35c632987269adf 0x164a6b9c4cd12e9)) (q (w 0x12526bac465097e 0x11ac2cc4d778756 0x35ee03988509af3 0x17aa5fcc6b517f1) (w 0x1ad432b8d7d877e 0x36060d282b89aff 0x2062592c6b51649 0x115c1fe4d838d76)))) (q (q (q (w 0x19442b587269b0b 0x2c663508b189b0f 0x4726c4c6bb0965 0x1aec2764d8b80fa) (w 0x359e6b382b889db 0x335a6c6c3a90931 0x33626c7c3c308ca 0x1b744f54cd999ae)) (q (w 0x364e3518b609b23 0x12626cac4590b35 0x125a6cbc497082e 0x9ec1c044eb89d6) (w 0x366e34f82bc9b33 0x28226cec63f0bb9 0x5f42cc4d9f8626 0x12b402784b09b43))) (q (q (w 0xf2e1e584ae9b47 0x130635884c10d85 0x199a361c04d0965 0x15546424da5853a) (w 0x36363538d8c9b4f 0x14046d4c1570b11 0x116c1d283e49b57 0x35962b48d649b5b)) (q (w 0x26326d7c32b1b01 0x69415f4db1865a 0x98432f4db38d52 0x36de1d484949b6b) (w 0x36e61588483018d 0xa140f14dbb81e6 0xff26dec211041a 0x125a4bbc4b512ee))))) (q (q (q (q (w 0x18b46414dbf88fe 0x370612e86649907 0x25da1e5c0f70795 0x1a407b83c51b5a) (w 0x36b623f8d8c92ef 0x35326e1c34706f5 0x1b8c27f4d4d8d46 0x10f439344ff8aca)) (q (w 0xf0c2f94dc58876 0xd1c1684dc78d76 0x372e24184ec9b93 0x26526e6c07d1095) (w 0xce458c4dcf8672 0x11543334dd18dba 0x19a421e86609ba7 0x37563b087ca887b))) (q (q (w 0x19826ebc0830295 0xefc1f54dd98caa 0x37760b0837c9bb7 0x12bc034843b07c9) (w 0x5d40a74ddf81ee 0x36de2688db69bc3 0x26b26f1c50f0919 0x120425849ad897a)) (q (w 0x379e034811e9bcb 0x171a695c0f51a55 0x1afc1724de98c62 0x1a8436e8d209bd7) (w 0x37b612886489a43 0xafa6f7c1d305c1 0x8c08e4df18d56 0x37d61fc85749be7)))) (q (q (q (w 0xafa208c4110cc5 0x47a6fbc2ad0d52 0x373408e4df980fa 0x1cd62b587349b9b) (w 0x7226fdc2f306f5 0xbcc1be4dfd8f36 0x37de0d28df69bff 0xec2700c06f07c9)) (q (w 0x380e1f18cd70832 0x33961fb845719c9 0x3382702c93d05a5 0x1aec25784b1079a) (w 0x14e4044814c99c3 0xd0405c8a4c9c0f 0x33ee1678cfb05a6 0x38260d282af0575))) (q (q (w 0x83a140c2811311 0xb724c4c1cf050a 0x11bc2534e0b8d7a 0x110402383ce9c1b) (w 0x17aa707c3e307da 0x13841fa4e118d6a 0x1aec61d4e13881a 0x192c35a85f29877)) (q (w 0xd2c1a687709c2b 0x386619c888e9c2f 0x17742f082510389 0x38760b488609c37) (w 0x29d270fc16710e1 0x11fc3a04e218a1e 0x388e2298d268e83 0xb4268dc9d11a35)))))))) (q (q (q (q (q (q (q (w 0x88249ec0e5127a 0x1c14380824305f6 0x1adc2408d069c4b 0x389e26881209a0f) (w 0x12ba714c079022d 0x25aa715c0f90986 0x8b4687496b8a62 0x1bdc37a840d0b06)) (q (w 0x38be11686fa9c5b 0xc7c197868f1609 0xcbe35c83610722 0x3a4169803d094d) (w 0x38ce21283ba9c63 0x27d61a3855513e9 0x340a71ac4d513d1 0x1a7c3634e3786be))) (q (q (w 0x140450446c78d66 0xaf4183849b1c73 0x1aac5be4e3b8d56 0x266e07e899a96fb) (w 0x332a71eca7d16a5 0x15a47154ccb8976 0x564189837c9c7f 0x40606181009c83)) (q (w 0x2bba721c4d11849 0xf0c5994aef83b2 0x259e4b384a49667 0x25ca722c5a5174d) (w 0x1a5415f4e478c66 0x392e0d5863a9c93 0x393632586b51521 0x82240cc5a51031)))) (q (q (q (w 0x1a7c2644e4f833a 0x394630d86c48993 0x394e395868d096d 0x1c5a72ac32906b9) (w 0x1bd272bc6d10aaa 0x73c6454e598c52 0x2d7623f8b5c9917 0x382272dc64b14a9)) (q (w 0x2a3272ec6a9063a 0x2c7c5384e5f82ae 0x45a56fcd3315be 0x126a58fc0f500ce) (w 0x1672730c6a70752 0x1194265853502fa 0x374e3288dd29cc7 0x2ad20cfc19f0421))) (q (q (w 0xacc16e4ab58766 0x399e26a86ca9ccb 0x2aca4c7c4d7131d 0x1f408b4ab389ae) (w 0xec43508d469cd3 0x14040aa80270836 0x9e2438399091a 0x2d8a6a3c53b0e09)) (q (w 0x10ec2ce4e6b8ca6 0x39be36b86769cdb 0x28e2291c4030a45 0x132c2ce4a398aaa) (w 0x19b45114e7188ca 0x2bba739c0d9084a 0x3cc6e54aef8d7a 0x39d63258d1a9b97))))) (q (q (q (q (w 0x39de31984610cd1 0x166a73cc4c709d9 0x2d8273dc18108d6 0x2d8623d86a30972) (w 0x2592199c3331389 0x13446d64e7d8d5a 0x26b635589ac9cff 0x372a740c6ad1491)) (q (w 0x132c4224dcb898e 0x2d562fc8b54908b 0x2eaa741c5f91691 0x1ad45c54bab8bf2) (w 0x35763548d5c9717 0x320a249c6a70925 0x135c6bd4c838d42 0x266e35f899a9af7))) (q (q (w 0x37824c4c60b1311 0x5ec7034de18656 0x38263548e089c0f 0xcf2645c60b1915) (w 0x1adc5d9433d8dba 0x3a162fc8c609767 0x25da67cc51919f1 0x12fc5c14977898e)) (q (w 0x2ffe35c8bfe9d0f 0x2fa2634c6b518d1 0x1aac6754be98806 0x2c263528b0899d7) (w 0xcba5b2c6bd16c9 0x1a94648432f82ea 0x354635c8d509923 0x15da5adca7d16b5)))) (q (q (q (w 0x17ca2b9c57307f6 0x2e8a2bbc5ef0d0a 0x146464045ef8bf6 0x28a62018a288be7) (w 0x321a5b2c36716c9 0x14640484ba38806 0x1976352865c8123 0x24325adc6ab16b5)) (q (w 0x21a2486c5fd0bfe 0x3292640c8670bf2 0x14341fa4c87833a 0x33c5f94ca58a06) (w 0x373e29d8dce97e7 0x150419c8b071369 0x15ac3904e898d46 0x3a2e33d86790cae))) (q (q (w 0x1922746cbfd03e9 0x1640fb4e8f9092 0x1acc3624e91837a 0x3a4e07289268d8b) (w 0x3a5636f852f1369 0x210253bc61b14ed 0x10643834e97901a 0x3a6629e8bee8833)) (q (w 0x129a233c4670b39 0x1b1274dc47701be 0x11942cc46c58c36 0xba417582ce9d3b) (w 0x29b653685de9d3f 0x1a5a750c24d0496 0x3a9636e8ea38d72 0x3a9e31a83370e0d)))))) (q (q (q (q (q (w 0x3aa6293853707f9 0x3aae23284cb0b25 0x3ab62b484c31cf5 0x2312757c0df0949) (w 0xed450d4eb18bfe 0x249c25180df1d67 0x1f0c411855e9d6b 0x126c1e984969d6f)) (q (w 0x1adc24084b687a7 0xfd4284848c9d73 0xb4a75dc73f1a72 0x123275ec0e7054e) (w 0x28b275fc51914be 0x28b624686f70036 0x3b06396875d01ad 0x66a761c2250335))) (q (q (w 0x3cc08d4ec58f16 0x3b260728e049d8f 0x34ee3558d3b1be1 0x3b2e5be86951c85) (w 0x22a4766c5551169 0x3b4649288b29d9f 0x482769c1cd040d 0x83a101c38b0406)) (q (w 0x13441018ed580fa 0x8841338a548407 0xa0476982209daf 0xc74158800f00ce) (w 0x1aac15c82bf0652 0xc7476b4ed39d96 0x7f40ce81a5065a 0x1ca2100ced30402)))) (q (q (q (w 0x80415e8d6d1652 0x1aac0ff811d009a 0x27fa100ced309a2 0xaf4158800f00ce) (w 0x1ca61008ecb0d56 0x1ca4101820513fd 0x2222100ced30402 0x165a101c86102be)) (q (w 0x3a476042059cda 0x12da2cbc0e501ce 0x1662394c6b70ad2 0x2c42736c4610a72) (w 0xc4437b4ecb83a6 0x3b5e0b182789da7 0x3b660268051095d 0x3b6e0218047095d))) (q (q (w 0x3b7635d83c315ad 0x1c5a700c3ab1c01 0x1c6276fc6d70ab2 0x1fdc1dd4ee19276) (w 0x15642ad87709dc7 0x19f4348849a9dcb 0x162c20185889dcf 0x3ba627885708807)) (q (w 0x3bae46785f911a1 0x148c40dc7c51035 0x206630288188a47 0x1c72776c72d0e85) (w 0x117432f4eef8aaa 0x109450d4ef18c66 0xe0c1a08ae09de7 0x58465f4ef586fa))))) (q (q (q (q (w 0xaec5898a62997f 0xc7e18f8ae29def 0x1ab44418bd91d09 0x3934440865d0d12) (w 0x1a944b986211982 0x1b7458c887f065a 0x19cc2ef4ae3865a 0x12c277cc2d31983)) (q (w 0x3bee24186bf01f6 0x106277ec62d0cd1 0x1b7c2a34419882e 0x2a4277fc7030e0e) (w 0x90c0aa4e6b9cd6 0x29942bb4f01848a 0x1f0440a851e9e07 0x90c11d83928a3f))) (q (q (w 0x2ebe10c8bae8477 0x3b02503c4c7140d 0x153c3fe4f058172 0x9343234f078aa6) (w 0x2b3c0e58a30849b 0x27443954f0985b6 0x3c36122808c9e17 0x12526f7c6bd1bdd)) (q (w 0x2492787c3ab09a2 0x180c2f64f119d9e 0x3c5634a8b769e27 0x1aac69a82bd1ada) (w 0x1ff43f883ba9e2f 0x3c6e0748a1a9e33 0x1ac6358869b0d91 0x3b2230ac6151ccd)))) (q (q (q (w 0x6ec0fc46c98376 0xb746a482de9ccf 0x3c7638a82d49a93 0x167278fce431a75) (w 0x1ad43914f21830a 0x3c961d985769e47 0x2a22793c73f1dc5 0x2a12544c2e50766)) (q (w 0x19da794c2d30cea 0x1345784f2b8ffe 0x3cb6079811c95e3 0x3cbe2aa80e5142d) (w 0x34ea798c1730231 0x146c3fe4d3b855a 0x3cce5278ec10a16 0x2a1279ac935059d))) (q (q (w 0x12325eac0e517aa 0xab416e4f378a02 0x3cee25082d49e73 0x8c42db4f3d96aa) (w 0x1e41f54f3f8456 0x3d0e0b383809e83 0x3d160dd8c6b1419 0x1dc27a3cbf10771)) (q (w 0x3d027a4c30b0622 0x1cc44c34f41898e 0x1827a5c2a7130f 0x3a45744eed9dda) (w 0x8ac1c14ae9876e 0x1b4c28486f29e9b 0x6ec63582ce9e9f 0x6ec79e86c898d7))))))) (q (q (q (q (q (q (w 0x249c06d81188d93 0x19e434482ba9ea3 0x3d562a68f349ea7 0xd1c7a28f3b1e69) (w 0x1443614f3b8376 0x3d5e36886f48d87 0x2b9a7acc3470e39 0x11bc2464f5b8a0a)) (q (w 0x16e468485b49ebb 0x3d862848c3c9ebf 0x3d8e0c8827503f5 0x2eac25080e51c35) (w 0xe742dc4f658b42 0xedc5aa4f678326 0x19da7b5c1bd1ed3 0x6e45274f6d8f4a))) (q (q (w 0x13843794f6f8f4e 0x41c4934f718da6 0x3dd619f87269ee7 0xbe27bbc5171505) (w 0xc47944f798246 0x1eaa7bdc0e50066 0x9327bec3490686 0x11bc75f4f7f9426)) (q (w 0x3e0e0d882d49f03 0x177a7c2c07d16f1 0x6ec75e4f878cd6 0x3e2e2a787709f13) (w 0x293a65dc5131975 0x9542ef4f8d81d2 0x131c6c54f8f849e 0x36660b48d989b17)))) (q (q (q (w 0x7e27c8c6a10b89 0xeec0198f93807a 0x306e60d83829f2b 0x128c7cbc03b1e09) (w 0x38327ccc46f124e 0x1fc406b8f950172 0x3e6e1fa87fd0ece 0x3e76008819303f5)) (q (w 0x7ea7cfcf19094d 0x4f41bd4fa1803a 0x10ac2534fa38702 0x38ca7d3c9271f4b) (w 0x8ac3d54bf197e2 0x7ec39d824f05d2 0x38c1c0838303f2 0x66a7d4c1070212))) (q (q (w 0x7e40fa810d1e9a 0x3eae1db84a69e9b 0x30f27d6cd4f0e7e 0xfd41d08faf89c2) (w 0xbc7064fb18fd6 0x6f60de83b703f2 0x1efc17782eb06f5 0x123470985b49f67)) (q (w 0x10ac27487fd0736 0x11bc7d48927094e 0x3ecc33b80cb01a6 0x11bc7d6873b149e) (w 0x16840de80cb01a6 0x351e19c8d469c27 0x65c33b86ed1d09 0x1e4c3e78fb30632))))) (q (q (q (q (w 0xe0c39d82e91e7e 0x16840838bab0702 0x245c6c889188633 0x13ba376c9051132) (w 0x1f9c24642f585ea 0x2ffc48447e78736 0x10b43244fb59216 0x3a140f38b4916aa)) (q (w 0x2ff4421884f18b2 0xfd42ac80bc9f6f 0x79c5a486410f56 0x210c7db8c591d0a) (w 0x9bc13a8fad0e76 0x1f9c06580d31ed6 0x2d227dcc46f0b42 0x1ff475a81e70862))) (q (q (w 0x307c24585090b72 0x9bc13a846f0f56 0x34c527873b0b42 0x3dac3f38fb90196) (w 0x32ca7dcc46f0b42 0x41c7d34cb38a76 0x142417787fd06fa 0x1b5460f830b0cee)) (q (w 0x11bc39d8a4f0f56 0x14827d3c0cb01a6 0xed463b481b9036 0x11bc7d683f51d6a) (w 0x3ad62168ce298ef 0x13727ddc55b0946 0x3ef61f483e708ca 0x3efe32586b51431)))) (q (q (q (w 0x23327e0c3f30a41 0x10ac3e04fb59f6a 0x384e7dc8e129f87 0x1cfc25380591f25) (w 0x10ac1dd4f939a9e 0x10ac7ca4fb9894e 0x3ea42378927094e 0x34c2378f930fee)) (q (w 0x32cc4444fc58196 0x63c4558fc79166 0x344493810903ee 0x3f2e12687549f93) (w 0x3ed27e6cf7d0ab6 0x3f343d34fb59f8e 0x7dc0c78fb49f8f 0x15347e38fb90212))) (q (q (w 0x213c3cc81c91f92 0x293c398873b0fee 0x34c068846f0e7e 0x3ee613782750196) (w 0x3f264248fcb0f4d 0x9343f3866b0e31 0x1f0a7e5c84f07ea 0xbe442386730fce)) (q (w 0x48c3aa86d90c8e 0x48e7e5877d0f5a 0x7dc0c78fb50ab2 0x10ac01e837506ee) (w 0x249c253810f0a9a 0x11bc7dc80e300b2 0x9bc13a80cb01a2 0xc2c37a4fb59f8a)))))) (q (q (q (q (q (w 0x1e9c0fb866b0b5a 0x1cc43cc81c91f4e 0x34c08480e3149e 0x3ee613782750196) (w 0x3f2e28486d30ded 0x3ada7e6c8270abd 0xddc7e581238246 0x3c9c02c810f06ea)) (q (w 0x3ee449384a70856 0x3442378fb50be6 0x9bc13a80cb01a6 0x1ff27dace131f8a) (w 0x100c2c484250a06 0x3ee6237858b0946 0x3c1c6528a290b19 0x353c5278fb90aa6))) (q (q (w 0x3c9a7e2c16701c6 0x129c087855300b2 0x59c2378fc5124e 0x32c0698fb51c26) (w 0x189437a4e139142 0x6ec75e8a1a9f6b 0xd141a38e8e9f8b 0x3dac36485ef149e)) (q (w 0x34c2158f269d1f 0xdd40fc4fcf8196 0x26c0dc805905aa 0x34c0658e8f1f9e) (w 0x249c2378a850856 0xd145d64e8f81ca 0x384c74788a09fa3 0x38661968e189c27)))) (q (q (q (w 0xbd633782f50f7d 0x227c4468b57111d 0x3f4e64788a29d1f 0xbd433b4fd5914a) (w 0x3f5445985090da6 0x3d9c3f3873b18ee 0x37c709846f0b42 0x1efa17ac92701c6)) (q (w 0x1af448c42ef85de 0x3f5e4518b570d02 0x3f6667188a506ae 0x7dc0fd82490391) (w 0x384c70c82b89fb7 0x1e647ed818f01a2 0x42406f80d30e62 0x3f7649380e305ea))) (q (q (w 0x3f7e294853907f9 0x22cc793842d1fb1 0x38c17a80d31fba 0x249c25180db01be) (w 0x233217ace1308de 0x2f9444688d71b22 0x23927ecc6a51c32 0xcac4a14fdd9f96)) (q (w 0x2c4416e889f1fc3 0x3f8c0d88cfe9fc7 0xa1c02f81fa99ff 0x1be41c985b304da) (w 0x2354466832b02fa 0x3f741ab8cff111a 0xbac17382171fb2 0x123433b82a30f7e))))) (q (q (q (q (w 0x13842748559108e 0x1cc439d83f30a9e 0x1f9c06880cb18ee 0x11bc2d08f6b1ece) (w 0x3f5a143c2f51c26 0x31de253835701b6 0x129c67fc03d03ed 0x3f6a7ebc0e300b2)) (q (w 0x1cc425387990212 0x34c2378fd71f9e 0x1eec6054fd98196 0x16bc37c867705d6) (w 0x1384274848d0b66 0xba42c186f49817 0x1eac323875505de 0x3f760c886d11852))) (q (q (w 0x14827f2ce131149 0x3e4c40a88471fba 0xfd43e087c30ff2 0x34423785590ab6) (w 0x3f767ec80cb01a6 0x3f7424685b3148d 0x3f762f98fd908de 0x3f7475b842b18ed)) (q (w 0x63c3d78c0b0be6 0x3440658fd90322 0x1b5418b4c7788de 0x16cc3e886fb0de6) (w 0x143c2a9848d07ea 0x1ebc2f98c0b18ee 0x3f640c781911fca 0xbd414380d10196)))) (q (q (q (w 0xd52143ce1308de 0x1c5415282f58faa 0x17bc169873104aa 0x249c0dd8f6b0d92) (w 0x1b2606580d301ca 0x1f9c3d18ee505e9 0xa940fc81910496 0x1647eb82d50ce6)) (q (w 0x1b247e781b91c62 0x394493846f150a 0xa1e4508e13050e 0x3a7217ac32d1611) (w 0x3ed2364c17d0a76 0x1ebe2ac8e171e7e 0x1efa605c8150a41 0x34e263bc19b042a))) (q (q (w 0x3a760718e1381be 0x3f3e38486cf0e2d 0x25444898dcf1215 0x235a6e7c6a51112) (w 0x3f66467888d1ba2 0x20ec72cc6d51cb1 0x14243e087711fbb 0x3f9e36a86f49fcb)) (q (w 0x66c0fc82130391 0x3ea27f4cfdb1d86 0x38c39d80bd15c2 0xd641bc4feb81be) (w 0x66c10a82130456 0x14ec45543599d86 0x373e44483391b9e 0xc2c36a85190ded)))))))))) (q (q (q (q (q (w 0x2b846e788b31f4e 0x7ec0db85d904ea 0x3ee47f5835903ee 0x1f543c98fe9114a) (w 0x1cc439d8a4f0f32 0x34406981070212 0x38c06f80e5050e 0xd6623784a3124e)) (q (w 0x17c26e7c32d072d 0x31c47474fa78d06 0xfd43d08fda98e3 0x3fb62ed842d1fd7) (w 0x24c0518c030725 0x7dc0fd824904da 0x3a3c1ab832b1822 0x1004204840b148e))) (q (q (w 0x22cc75d8519091a 0x1e4c7f483b51fa6 0x1cc439d87570f32 0x34406981070212) (w 0x37c071835906de 0x249c25180db01ca 0x19da1acc28708de 0x175e17587550bae)) (q (w 0x302e3e08fe51815 0x22ca608c36f18e1 0xc2c72c4c719b9e 0x3ea457082751cb3) (w 0x3447838521114a 0x1cb440a8841149e 0x38c06980cb0e76 0x175c1be481589c2)))) (q (q (q (w 0x2b840fb83430db2 0x157c4528fa91d86 0x20541f7850d0baf 0x208c083835909c2) (w 0x1cec3c98fe908de 0x42406587310f32 0xa1c07280e301a6 0x208c08385d6902b)) (q (w 0x1e6439d87931fd2 0x39407181090e62 0xfbc1f884010b1a 0x11bc40a848d1d3a) (w 0x32c0698359050e 0x5f445545d7820e 0x30441368c36902b 0x156c747832b102a))) (q (q (w 0x30461b784e107ea 0x3c1c6088e130919 0x38c07280db08de 0x30de7e988b29823) (w 0x146452384090919 0xfbc237855f186e 0x10042c64c3787e2 0x30dc652848d1c27)) (q (w 0x208c2eb8c1107de 0x11bc398873f149e 0x34c0688359050e 0x41c07180e50196) (w 0x3b0c7eb45d78212 0x30463ca8f930e7e 0x7dc36c85db0e31 0x1e4c7618ae106ea))))) (q (q (q (w 0x8ac389837a986f 0x3ecc2ec819b0cee 0x1e4c61b81f903f6 0x30de215873b1e4e) (w 0x3b0c1ba878f1f91 0x3f5c7ca822504de 0x10ac0878c37076e 0x3a7660887f7094e)) (q (w 0x1d541be85d5185d 0x9d45708f7d0db2 0x1c4c2ec86769f27 0x3e4c1c08f4d1f66) (w 0x43439d8f270f26 0x229474ece9d00b2 0x32c608882d0abe 0x129c215828701a6))) (q (q (w 0xd64270846f0bae 0xd64253842b194a 0x34c06585d71822 0x3c9a7a6c46f050e) (w 0xd1c79d82d50372 0x157c7a688a51f53 0xd64253842b09c2 0x32c2eb8c11105a)) (w 0x3d36237828701a6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(18,125355601207437),(19,626473225010992263165351993426),(26,1026874047126118425),(31,4575283473772683313201),(41,7932847631706153353351),(46,3837377657284981891077),(71,4422080338314117699579800034803847),(72,68725181653069),(76,515045322516465967765447049350),(77,247720521641435143),(90,4021840617514677665836),(94,69825297129531),(95,1270064574820999191),(108,572024229395554336),(119,139103053717532),(128,963855542610223238),(133,572025876515348512),(145,42788241224567475544499296963469074238724731139003534442770956306),(148,9224371956933029240979),(169,4624934149143260406514033687306397),(188,4021840617514879008812),(204,21103522817663573781386730943262277636),(207,8560081978854747472005),(222,31435871731119442756968455),(256,117110941753497),(257,85771571437601),(258,1013430876934627488),(268,220455974060076),(285,1067459227310989472),(287,13825794191),(294,1648378493358686257),(316,292766964148076561),(320,106115355779241),(323,50779349004310155472052249),(325,7674633752568625479820),(326,1044941228033253512),(329,1787959290313760772),(341,1842004137056034834),(348,1540260),(353,16980123808),(365,104465886920854),(369,11611119749),(375,1819488887698251794),(378,16980345025),(379,155039394127890),(396,90552450345192613883991604767838400219809758557913092),(399,1013416030843027613),(403,139100905914525),(407,1148524020133765273),(409,139101979811997),(414,140204578439324),(425,1432213955031851062),(427,106115690905654),(428,415984427043277268429660561433),(430,140200686117036),(436,77078356160941473930887350),(485,8191327264457945718919),(489,1098999269653364935),(506,224306412503116),(513,53332622811168),(519,139102986404004),(520,8781713156154913759408),(522,130857454641328),(524,139101979844796),(538,1837529677708247086),(539,38387453479846891496267846),(540,71939646538214769784389806),(542,129757943029936),(563,1013430876934242449),(572,105011884277854),(580,37480722140567033904218156),(585,1031448024491663570),(586,120960776315076),(590,1148557008301654229),(599,999917878962077846),(602,123709488226454),(608,1121530463204942039),(612,16711868569),(629,623995532539951399431013286044),(630,1040450275608510614),(633,74357940935342691024781490),(639,9408852908469007302810),(655,29017651170518961356374044),(657,307037240588872628475169177628),(673,139103053660317),(697,139653010940118),(699,1071984270166769830),(704,7932919676104843198518),(705,37782953708079925550268453),(715,391843406030233604),(721,213861857525859),(739,1062977070777794724),(742,1071984270166614182),(747,415984427043245742129804419095),(754,77078245421935184387170482),(756,131404995559591),(759,495452590638030889),(761,563007134804648013),(778,16711983329),(796,76473561146694288360972484),(797,9335097462319832473764),(814,140204713099457),(832,135252682399894),(856,16711983319),(865,9076770979996205637767),(866,136905573720233),(867,136904298651801),(868,1139534415682609309),(869,16712007896),(870,192970331111500),(877,14905536733288342437946),(883,74357940935341590908985522),(886,8486069795636009238556),(899,139104060407996),(901,134153372057757),(915,140203706269886),(916,9408852905719624155286),(918,213856219611140),(919,14351814601070975533060),(920,216055242866692),(921,1992356458997280194564),(922,1148557009711014095),(923,864776896871931929),(924,213858904293420),(925,222652312633348),(926,3318039),(927,224851335888900),(928,117108324352147),(931,3252489),(932,3318025),(933,3350793),(934,131404458352762),(936,3285261),(937,3318029),(938,69826370846779),(941,3350799),(943,4612172464368527114300),(944,3252501),(946,3318037),(947,3350805),(948,1044943978355630216),(950,3252503),(952,3320765255823988736044),(953,3350807),(954,3186971),(955,3219739),(958,3350811),(963,3318049),(964,3350817),(966,3219749),(967,3252517),(968,3285285),(970,3350821),(971,3186983),(973,3252519),(974,3285287),(976,3350823),(977,216057927548972),(978,1787960941527588882),(979,217707194990636),(980,1801471740409700370),(981,222105241501740),(982,224854020571180),(983,1416267481562991595131506756624639025998192695),(986,3285297),(988,179776191578188),(989,1751932144508624914),(990,1769946543018106898),(991,1819486138919182354),(992,213861052039244),(993,216060075294796),(994,220458121805900),(996,3219773),(1000,3350845),(1001,17114833069),(1006,3350847),(1007,16979992749),(1009,3219781),(1010,16376102963),(1011,3837377684775725842509),(1012,3318085),(1014,3187015),(1016,3252551),(1017,3285319),(1018,3318087),(1020,222657145061452),(1021,468430992672219143),(1022,217709342736460),(1023,218259904036963),(1024,224307217989731),(1025,216060880781411),(1029,102266461061265),(1030,3318097),(1032,222108194734179),(1033,15053110685878018850874),(1034,106113677893728),(1035,12953534641),(1036,1108016365720871127),(1037,37480242601799905253621788),(1038,108312969494662),(1040,127557308907629),(1044,3318111),(1045,140203773345996),(1047,14499708363666732302394),(1048,125352446599209),(1049,3219821),(1050,3252585),(1051,1031443076219535496),(1052,604183958513249628683049336892),(1054,1148541615004664012),(1058,125909182619784),(1061,1099003665350721673),(1064,1031448024222597253),(1065,8560329705973257527462),(1066,8560329705973257527465),(1067,1135033013065031836),(1068,140202833862860),(1069,9335178535360200933549),(1158,1035953266741813289),(1168,463924093772251215),(1169,12617851013),(1170,69827377741886),(1171,51682885672982),(1172,779213455983091866),(1173,563009333223923780),(1174,69825297276990),(1175,10268852361),(1176,1148536666665402575),(1177,3837386676579804168214),(1178,69825297104947),(1179,140203706269907),(1180,8117549265122436989068),(1181,67624126308374),(1182,423386197889835033),(1183,1148557009039884501),(1184,9408839395470833500310),(1185,2023612),(1186,1098997070630109317),(1187,138003206545541),(1188,1139546511787262172),(1189,495453140528439366),(1190,119305065365528),(1191,119305065463832),(1192,1148557009576755388),(1193,106113677860960),(1194,123709958095064),(1195,140204712886460),(1196,140204712886465),(1197,1121531562716471449),(1198,140204712886445),(1199,119307280056404),(1200,16711876777),(1201,977386682524008512),(1202,139104933036248),(1203,572017632124526614),(1204,16712122612),(1205,9003024536647971258573),(1206,977386682524106816),(1207,1144033612632408160),(1208,14563876960),(1209,1148557009576886460),(1210,120960776315090),(1211,1031448024155627655),(1212,977381184965869622),(1213,572024229194113079),(1214,8412724170455587283040),(1215,106113677860892),(1216,3689754181594427990020),(1217,2040024),(1218,102266259710117),(1219,3172948079714691497988),(1220,127005338443912),(1221,120960776315085),(1222,106115489931424),(1223,123709823385753),(1224,977366891314806812),(1225,1121530463204868279),(1226,139103590645948),(1227,140203773083820),(1228,16711950551),(1229,968374537145360519),(1230,136905573990583),(1231,16376103059),(1232,106115624304809),(1233,118210855846020),(1234,12617883817),(1235,1148547662922252463),(1236,139104999932097),(1237,9076901584935490994326),(1238,120960709206169),(1239,1148522370866495638),(1240,8560185559446818193543),(1241,9408978994412280684709),(1242,139104999932061),(1243,9335151500565008490670),(1244,105007722922016),(1245,1139529467276443805),(1246,121510330744989),(1247,70126110225840184721735812),(1248,105015844151461),(1249,139102986543292),(1250,139101979771037),(1251,118761551667357),(1252,140204712886429),(1253,140204712829085),(1254,16980041885),(1255,855784546259771542),(1256,140200551833772),(1257,1031445275242627241),(1258,140204444647656),(1259,9297843613625530097688),(1260,1044941227764777096),(1261,725165861937872960),(1262,88521223381088),(1263,69825498669118),(1264,1139541563179573456),(1265,9335065933273479381197),(1266,1148518522240155798),(1267,140203236507838),(1268,140204444647640),(1269,139104999973021),(1270,1144045712428294318),(1271,1044930232648499336),(1272,106115624149152),(1273,1139538263033618601),(1274,4685909891719199383574),(1275,118207768879236),(1276,972883632921452680),(1277,968374537145335958),(1278,100615582834820),(1279,106114214838408),(1280,9371635123209427206198),(1281,1139516820409262233),(1282,981903480318443677),(1283,968361891083763857),(1284,69827377725500),(1285,571992890495336480),(1286,571992890495352870),(1287,1044961022799683748),(1288,1044953875101622408),(1289,201766424133708),(1290,4095636601008770613294),(1291,572008834085085206),(1292,1148557009711120606),(1293,3320765255821304053764),(1294,16980091054),(1295,110621398467688930677891135),(1296,16376062116),(1297,572010484829143110),(1298,76473634987712128386293907),(1299,62871706505693199774892168),(1300,468429892288651341),(1301,75566940623001156505264311),(1302,20771662115917615945649282286008549382),(1303,604186074354943536038968729682),(1304,100617327853740),(1305,76473634987712128990462130),(1306,139104127500494),(1307,106115154313373),(1308,4685909894469454929945),(1309,130857454665901),(1310,9298230997419579539660),(1311,140204578291884),(1312,4685909891719534927897),(1313,130857454665777),(1314,114905475416096),(1315,69827377856604),(1316,16712122600),(1317,130300517498972),(1318,2140029502323630850052),(1319,218254266122244),(1320,106115489980583),(1321,106115490046112),(1322,9298230997419579277484),(1323,138001393885276),(1324,184665178586136593),(1325,74357940935341591244529842),(1326,201764276387884),(1327,563017029805252677),(1328,134153036554404),(1329,12013584516),(1330,1040433780048076967),(1331,32946549363266367393218604),(1332,1099004215777747117),(1333,137997098778716),(1334,4058752127206357917734),(1335,1148553160413692070),(1336,12953559214),(1337,12685000861),(1338,563000536661000252),(1339,139104933036201),(1340,864796144030826669),(1341,9335151507164830122148),(1342,16376021165),(1343,134153035472933),(1344,436900846605959197),(1345,436900847075696665),(1346,391858252256043033),(1347,1148552611127369911),(1348,609126650398519927660924878935),(1349,391859901523484697),(1350,122602056810528),(1351,468396903785103365),(1352,1148557009711120574),(1353,6715317457704702353462),(1354,38387896237737305700835372),(1355,75318694191126),(1356,1121531563521933525),(1357,117112149426308),(1358,391851654179504153),(1359,62870636653085369849487502),(1360,7674624745369370738828),(1361,75566940623001156706558099),(1362,572010485164728352),(1363,4575283472122610548780),(1364,139646366089276),(1365,4095636594410358423596),(1366,4095636596059961507884),(1367,4649007398023202455628),(1368,53199193175658590463164552),(1369,123706400833689),(1370,109411541114962),(1371,292766963879641105),(1372,9298257997024627933340),(1373,1013431975908450337),(1374,1098997070764351684),(1375,562985690770677785),(1376,136905708339413),(1377,136901815623844),(1378,16712122584),(1379,4058752127208035762198),(1380,106115624075409),(1381,819740899793092633),(1382,16712122597),(1383,1148518522240204950),(1384,139101174423712),(1385,106115691372716),(1386,117657945956485),(1387,9076811514592278274246),(1388,972895730301067411),(1389,968374535333134468),(1390,9408965501208202059959),(1391,17114341536),(1392,1819489987478298665),(1393,1148557006153646104),(1394,1107994922022486151),(1395,38387490413869084560539692),(1396,3837386685925653004295),(1397,1044958823105200264),(1398,2040033),(1399,8781695141208258961583),(1400,972869339471618183),(1401,9002983983357046759557),(1402,12953559217),(1403,1013430876934611104),(1404,1139534415280054432),(1405,1013428677844263072),(1406,609136019573621941037767655577),(1407,118757994471557),(1408,9076838540034976899143),(1409,105011884302430),(1410,9076667379610442653856),(1411,16846323900),(1412,16980345020),(1413,1139514065522671684),(1414,1040435979809603759),(1415,572025877857533981),(1416,1148524020133937318),(1417,12617588869),(1418,4706053881015607109936734733910148),(1419,1148544913472413864),(1420,139105000005820),(1421,8302003195060381991048),(1422,9076843046387410083975),(1423,824251651280019591),(1424,134155653841060),(1425,15235252388),(1426,140204511650014),(1427,1859748),(1428,118211795779737),(1429,9408965512751396298927),(1430,16711983320),(1431,130857253478576),(1432,571992890025566240),(1433,127008962699430),(1434,1040432131183132807),(1435,12953510048),(1436,1144019871287713966),(1437,77078245228254011124416646),(1438,9298023808193663434908),(1439,15369388165),(1440,1108016912255041711),(1441,140204712632503),(1442,135252212572310),(1443,1139548706716352662),(1444,495453140528439334),(1445,127006345191574),(1446,9372054009106090352790),(1447,9408852906269715611798),(1448,117659959222405),(1449,140200014872726),(1450,544992186539229222),(1451,140200686051478),(1452,1148553160883183793),(1453,1013430876733063336),(1454,118761551364243),(1455,136901949841543),(1456,139103322169557),(1457,139101174472878),(1458,1148544911525994671),(1459,9076870068535266418886),(1460,9002984002601855557765),(1461,69827377872958),(1462,1148553159809417388),(1463,9298194926832661831741),(1464,136901949841558),(1465,16711606436),(1466,16712007863),(1467,118761551708356),(1468,1013428676703101064),(1469,2109620692289712716710386317246500),(1470,117109935120517),(1471,134152700895365),(1472,139100503220357),(1473,1013430876934693071),(1474,1148541614803321039),(1475,990910679572594820),(1476,1148544910854791304),(1477,1148544913740587177),(1478,1098999269653364805),(1479,9076843046387410460847),(1480,8412706192894945656989),(1481,4612172464368527310884),(1482,3136320334185749331972),(1483,140202632290487),(1484,31131979875570177766735876),(1485,1148557009710989502),(1486,752158315597078564),(1487,16376103099),(1488,9261373529272213880982),(1489,563007134804615245),(1490,787367948547166693104191651872),(1491,140203236540631),(1492,539025215890330305712005550430582863134746),(1493,544992186538844167),(1494,255034388472332383618454306820),(1495,4648863265240792809516),(1496,118210252169366),(1497,1148544913472413846),(1498,140203236450470),(1499,279253416822448153),(1500,103912372674652),(1501,292764215503298592),(1502,15089819488501457166344),(1503,15089819488502061203481),(1504,34088551628819),(1505,34088551653395),(1506,14610082545395875258407),(1507,53332421550148),(1508,68725651152941),(1509,572010485097168925),(1510,572010485097603104),(1511,5963285945831363328468749115490310),(1512,1148557008100319422),(1513,1148540514956067020),(1514,391851654649405465),(1515,4501496501875354673202),(1516,134153036513317),(1517,1139544860908814523),(1518,4575067281746162974748),(1519,378317763069919236),(1520,1026918033095172228),(1521,58337607564899076342235230),(1522,16376103095),(1523,14765711573),(1524,563017030409265229),(1525,9408947493957323702462),(1526,3837386691973973729321),(1527,1139532216055480524),(1528,3763500621640436334596),(1529,222653050986502),(1530,69822679752751),(1531,247725470047715335),(1532,1148555359436914878),(1533,9408965512753543831724),(1534,468430992873758767),(1535,140204712902839),(1536,1148557009106772159),(1537,106113677893648),(1538,103908211408928),(1539,972895723387936791),(1540,563003285440167968),(1541,136128899390811752415053107726935629594652),(1542,2361457992901016780828),(1543,14905261979072094126109),(1544,8295763049648060155643870734073860),(1545,9408974506756511072358),(1546,175375997321260),(1547,4648867771589467684908),(1548,4648867771589669011500),(1549,122106193546840882488279069),(1550,314465183056012789434441646124),(1551,68725651284027),(1552,68725651234845),(1553,9408965508355497582782),(1554,118761551708293),(1555,118209782145156),(1556,69827176046639),(1557,1139544861982556286),(1558,69825296998447),(1559,549493036112388155),(1560,36875705900513246224818205),(1561,405368501919383568),(1562,10469679129),(1563,95042183341613863074233009032632323202975849942925316),(1564,864776896066879513),(1565,127008023158934),(1566,50583642480708),(1567,119861197504711),(1568,122604070346814),(1569,1148553159809441964),(1570,4575283472122610548785),(1571,743153319124181060),(1572,468430992873914404),(1573,167679415926828),(1574,2361444477154332344336),(1575,486445941138989061),(1576,69822948237350),(1577,117110941868189),(1578,1139544859096793252),(1579,127008492937429),(1580,1639378441399271473),(1581,1819515279198765102),(1582,34088820334614),(1583,4612140932571918204965),(1584,486445941273698340),(1585,2324532975707915386898),(1586,463926292258414633),(1587,140203236368560),(1588,140203236368577),(1589,3837386676580274069545),(1590,572024229395554366),(1591,12953436324),(1592,106114684551292),(1593,999917878961037335),(1594,30239858483222),(1595,1000343807017011167210063937540),(1596,247725470584791078),(1597,8560329700476840444040),(1598,549495786166698034),(1599,1786065),(1600,8486529173794392449040),(1601,139103590383803),(1602,572025878461554743),(1603,1139516820879155369),(1604,3837386691975785865248),(1605,1108012515215138985),(1606,106115556671516),(1607,16980123831),(1608,139104999653550),(1609,121502545199136),(1610,1824027674583752780),(1611,1783495277937418316),(1612,105007051849766),(1613,11732696752056584101934),(1614,1148545463832150192),(1615,486445941273698372),(1616,801736402190434368),(1617,27203708975711765798461486),(1618,1837521980522930254),(1619,184724061036560),(1620,1076417492459233318),(1621,34088820334630),(1622,468429892825489444),(1623,572024777003687974),(1624,307037240588845604125068541956),(1625,139103321751709),(1626,139105066926284),(1627,16980222109),(1628,563003286044188704),(1629,563003284902903825),(1630,436895898266763281),(1631,563003286044024861),(1632,495453140528029734),(1633,16846323876),(1634,9076798001593969074199),(1635,9297978721614351212598),(1636,604183654879761112831909666970),(1637,14430150789),(1638,8560262142083711697029),(1639,68726725247067),(1640,1040453574210543766),(1641,609136625549358428175966994566),(1642,1044953874094497927),(1643,1044953874766020741),(1644,70126110225840185393381574),(1645,3837386668332997222436),(1646,2040023),(1647,999917878961954951),(1648,8523395679932774531204),(1649,69827377872990),(1650,9408974512256620175567),(1651,1148555360443285679),(1652,140204712829133),(1653,117109935161501),(1654,14631403599),(1655,4021863141561068068946),(1656,31435871794158843363450912),(1657,1468220762757849127),(1658,4021840609817492029444),(1659,490947340065611837),(1660,68726255427661),(1661,255035295166724126634533765124),(1662,468430992672694351),(1663,3837242545447534395399),(1664,16376021029),(1665,9076653868811560542377),(1666,130300517253180),(1667,1148538315999994054),(1668,1315111017260556292),(1669,123709890928846),(1670,119859250946199),(1671,4021840609816753848364),(1672,2040021),(1673,436900846606229533),(1674,571992890830938144),(1675,1035950524204638342),(1676,140200686117024),(1677,1148557009173799084),(1678,76473782561643824523026564),(1679,1139547610023387289),(1680,140204712960220),(1681,139105000005852),(1682,140203236270257),(1683,123709689569486),(1684,1044961021591658672),(1685,9076770962401871995015),(1686,74357129233564152391721113),(1687,972865490711093381),(1688,139104932790487),(1689,140200686092448),(1690,118757994471559),(1691,1099005867796758692),(1692,3689691126247949647876),(1693,1026937825311129732),(1694,1098999270056042692),(1695,14295728306),(1696,1099005867797004461),(1697,9003074085041173471396),(1698,9076770979996407218326),(1699,1139548161054613661),(1700,74357424264358147099312296),(1701,9408979022452310376605),(1702,1148557007496159389),(1703,1842020078028251140),(1704,1148539963052540076),(1705,106115624304815),(1706,1099002018902237397),(1707,1035925232349929606),(1708,69520245214845237038596230),(1709,129757943177392),(1710,125906363719837),(1711,563003285842878496),(1712,563000535318634528),(1713,123709958062240),(1714,140202833797280),(1715,106115489857691),(1716,8302034753247350628505),(1717,436899746758762521),(1718,134153640575110),(1719,4685909891720541642781),(1720,140202632265903),(1721,1013430876733325465),(1722,123709958095063),(1723,120960776315013),(1724,1013431976714305681),(1725,125909182128261),(1726,9076870068535266394319),(1727,1148545463832297679),(1728,15369470121),(1729,1071984270166999255),(1730,123709689569484),(1731,140202833731774),(1732,8523368657784919343254),(1733,118208842637462),(1734,125908578640082),(1735,8560329705424709935237),(1736,140204712927389),(1737,1139534415280120018),(1738,8302034751047723122833),(1739,1098997070630109389),(1740,436884902143926289),(1741,16711647410),(1742,1076417492459208774),(1743,572025878327336989),(1744,8302034753246813757597),(1745,9076798002144061571207),(1746,1071984268623028369),(1747,4686035998007800373303),(1748,88517196365916),(1749,121506840191070),(1750,125908578640019),(1751,125907034775709),(1752,139101174309024),(1753,15369388201),(1754,1062977069368352943),(1755,125908847075481),(1756,118207835979923),(1757,118207836004499),(1758,70126183859670450447646854),(1759,1098999269854716051),(1760,1071986467646464175),(1761,571992890830938160),(1762,140201759989950),(1763,1071984270166909094),(1764,571992890495352854),(1765,127008022667411),(1766,9003038047444504092822),(1767,139101174366368),(1768,140204712960157),(1769,140203303493808),(1770,2597141),(1771,6936696433977169420421),(1772,1062977069301235887),(1773,8560329700476370673800),(1774,436884902144081949),(1775,65289927291495658212761735),(1776,990898031430942873),(1777,563003285440184388),(1778,9076798003793396162710),(1779,972865490711134343),(1780,1044961020786090148),(1781,7932955736241568268438),(1782,1648386740299874343),(1783,1040432131183288470),(1784,14295646372),(1785,972885831676248197),(1786,1144037465621381325),(1787,15369429161),(1788,972870438983245974),(1789,553978492321488944),(1790,14647174191377277050886),(1791,553978492321488928),(1792,7969952820925654245509),(1793,71637415128356456358346950),(1794,423386197419933718),(1795,1013422626637562001),(1796,125906699378857),(1797,1040435979809603750),(1798,47834460635158),(1799,72241878047170970334658756),(1800,9408911461862038323398),(1801,436899746557763616),(1802,1148545463832068262),(1803,38386715538020300621275180),(1804,139100905013276),(1805,727940178971584252433408524294),(1806,79171347292193),(1807,83569393803297),(1808,563003285440069692),(1809,15101280465),(1810,9335178535359059845294),(1811,117108727029896),(1812,87971199107217),(1813,8302034750497363517593),(1814,309521885084379590869811314725),(1815,563000534983090213),(1816,391858251249369095),(1817,1468229559052197894),(1818,140204444647649),(1819,9076667379610442653865),(1820,121504558719036),(1821,7859258839086102732925),(1822,1148552057680445590),(1823,9408852905718818726041),(1824,562985691710201881),(1825,117112082473093),(1826,140203236565207),(1827,1148557009576632508),(1828,16376291492),(1829,1139538264443338925),(1830,140204712976574),(1831,1044931882184417446),(1832,136905708437673),(1833,631423777755100336306609701014),(1834,140200686117053),(1835,572025879535558743),(1836,110016861721351430827630636),(1837,77078319204407881946759340),(1838,125907034923177),(1839,122606351818844),(1840,125908847075538),(1841,123709353894045),(1842,1107989974488637606),(1843,3837386668332997222408),(1844,92919471218838),(1845,9408979023550479843517),(1846,1013431975707672733),(1847,572011034853392434),(1848,123709823819936),(1849,4685909891720273322016),(1850,1148557008704037036),(1851,1139538264174731440),(1852,1040449725516685462),(1853,1013431976445812881),(1854,140204713124056),(1855,125908376821907),(1856,17114800360),(1857,544996034964398118),(1858,544994935452770340),(1859,123709823836367),(1860,16980287645),(1861,1148552610657870031),(1862,31435871794148946349441060),(1863,5756059760215013638172),(1864,3837386660635610390535),(1865,423386199433338905),(1866,16980336797),(1867,2990417),(1868,139103053717710),(1869,47833453633555),(1870,778585565934500773111592100621719583408716017745732452356),(1871,33539064520742),(1872,3837386668333064380454),(1873,77078245471472032650027186),(1874,77078356151936474907336882),(1875,16980345005),(1876,139103322218702),(1877,123709958095061),(1878,1148541614467260561),(1879,423386199231766547),(1880,9371702663459204046949),(1881,255042852133805447216663412740),(1882,572025878461669447),(1883,4649011904371877331020),(1884,9408839397120100843670),(1885,2535548814157015163209898149330948),(1886,47832447107091),(1887,563017029335531597),(1888,126113984913915908),(1889,1315106070062211076),(1890,1747451633954234372),(1891,972895727750684819),(1892,423386197419933721),(1893,9408879915220948369577),(1894,139644487065687),(1895,139652338819167),(1896,138546988695614),(1897,563017029805154349),(1898,1044931881915957401),(1899,292766964148019217),(1900,999917878961823879),(1901,999917878961578119),(1902,1040455223679320279),(1903,69826371084375),(1904,572017629976780822),(1905,1837524728295251974),(1906,38386900045993434027507756),(1907,124809335447748),(1908,1008928926910300366),(1909,8486529194685113376822),(1910,885524789128048197636),(1911,572017632325853246),(1912,139104194724045),(1913,27203819656181702929203204),(1914,14905261978522136944672),(1915,1098981674178388102),(1916,4058752127205888016406),(1917,999917878961954963),(1918,1139538264443191472),(1919,626471413061271037147977580700),(1920,1067474069577007261),(1921,71939646596761015184359593),(1922,126113985249460228),(1923,1783478785128718412),(1924,9408695262137929769110),(1925,77078245480485829779841196),(1926,1067465272343003277),(1927,120960574496901),(1928,9371909829592087273534),(1929,9076870067985376362662),(1930,118761551593651),(1931,972894630118162585),(1932,3763541157889266212870),(1933,222855504085979446974875844612),(1934,4685972946511357853718),(1935,8412674679792853123225),(1936,8302025743848535761041),(1937,1148555359906750654),(1938,1071984270166507591),(1939,3763487110841554223108),(1940,3210048751038498021398),(1941,14647264289761727758386),(1942,972895727280873608),(1943,4685909891719199383577),(1944,7969700589106730508424),(1945,28110661603826625218134020),(1946,572008833883758630),(1947,121501739794500),(1948,135252682399910),(1949,38387232159450402621153321),(1950,299612623073587295913683378214),(1951,468429893160902701),(1952,8560257638483614703761),(1953,436884902143983641),(1954,38387232159441056772317225),(1955,3173191300482848571396),(1956,37782252628212986168188974),(1957,25993934493259411985842180),(1958,31904879643264319550888344221114507289),(1959,68726725238869),(1960,65287897906419078577971285),(1961,16577429668),(1962,1004372540053184550),(1963,69827377856572),(1964,572017632124346423),(1965,2576175538225075449395465706487852),(1966,50583374045252),(1967,88255422209552704338198532),(1968,68725584339012),(1969,3837377666631099293704),(1970,48851583274180361919220573648344784919),(1971,3837377684775725506565),(1972,4464575992130506637319),(1973,4464575992130506661895),(1974,119990389043703778071986194),(1975,143617668984422448746939432964),(1976,68726725271643),(1977,423386199433158681),(1978,140203706269759),(1979,563003286043729945),(1980,5719941592802475300182913255178258),(1981,391843405828792327),(1982,1819524072808636460),(1983,4095636601008770613297),(1984,563017029469773901),(1985,91813382119446),(1986,1013428676703101081),(1987,554003234286264358),(1988,463918594066292755),(1989,240189082819664412155060797484),(1990,14647106637931078631428),(1991,468430992672546863),(1992,9335115478367811158180),(1993,8194407947778118778760614472130592),(1994,98531291680769657035685929),(1995,319770968316895236),(1996,3468379745756100362244),(1997,1159777600484875878942155208630686328348147716),(1998,468429889805295621),(1999,252566972055261712116812529670),(2000,3837233542096905895941),(2001,35738289045533),(2002,427889798859579414),(2003,9261310487124506099878),(2004,172880724124544718970397518883188084195332),(2005,463918595878076423),(2006,123616465476733266517180420),(2007,52232909922372),(2008,123314123377395616809844740),(2009,14905261975223333683218),(2010,563017030409093165),(2011,67793183675686473214771921759121055785),(2012,14610258207224705490976),(2013,572025877991931983),(2014,614088385079247600375594942600),(2015,140204712976606),(2016,105181121531399714988720156),(2017,1751952487889862727),(2018,2089311044680208033113542966165508),(2019,549962109153704292830125639209693422665772),(2020,980486898272281048092235907116),(2021,68725584339004),(2022,14757962765303624187982),(2023,626471413061253009550160543838),(2024,2089249138005693364918512594763780),(2026,16979066934),(2027,31435281412766895853215751),(2028,9334872225705158426652),(2029,727940178934492589958258294790),(2030,117270416639039205540323372),(2031,123709890871453),(2032,16577470621),(2033,58337681383410466793963548),(2035,68726724984891),(2037,17282032973836262747131985280158990342),(2038,151102652702446934359133522337182110515206)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753631,get4 s2753631 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753631 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d327e9c3470e31 0x34c0658c11194a 0x175c253842b050e 0x227a7a6c35908de) (w 0x265469183390dba 0x3fa636d86769fcb 0x3fbe2af83f11f61 0x32c253842b1d39)) (q (w 0x10ac7f7846f01a6 0x32c608882d094e 0x3ea274ec46f01a6 0x3ea623784a70856) (w 0x10ac4528e9d1fde 0x30444168359094e 0xa1c06980cb0bae 0x89c0fd4e9d88de))) (q (q (w 0x3fbe36a83170456 0x2ffc4728ebf0df6 0x3fc624684090a9a 0x3fce02a861107d1) (w 0xedc7eb8ec31f29 0x1f1c3e6872d0f22 0x7da3e6cc110fee 0x1e4c0dd8e671d86)) (q (w 0x34027fac73b1e4e 0x3fd47188fd70546 0x3fcc3e68ff1118e 0x237c47386a907ea) (w 0x129c21583b301a2 0x34c06585d71822 0x3d342468399050e 0xd642a7855508de)))) (q (q (q (w 0x127c74e857b09ba 0x137608284870d82 0x59c2c684010741 0x30443f58e9d09ba) (w 0x123414380d30196 0x244226ec46f1e9a 0x340644b89030d92 0x3a763548be51145)) (q (w 0xfd428c8c8d1a02 0x13842378c110a9a 0x38c453f8fd69e9b 0xb4c38a8cc094ff) (w 0x29fc79381bb05aa 0x323468086a91983 0x15347a683f50a32 0x129c21584e10abe))) (q (q (w 0x3442378c11105a 0x3a727a6c0d30196 0x34043548cc1191a 0x10242af8a47191a) (w 0x10ac2a683a107e2 0x304441687eb094e 0xfd2660c46f091a 0x3d346604d018ab2)) (q (w 0x330606980cb01a2 0x3a760fb8ec303f1 0x3d364678c8f1221 0x1aa45f28fd911a9) (w 0xd527a6cc8d1e9a 0x19cc15285df04aa 0x1f540dd82d505a6 0x1aa453f87311e4e))))) (q (q (q (q (w 0x129c6468f4d115a 0x4347f74a7f86de 0x29fc2c686f30df6 0xe843e684010812) (w 0xdbc60887eb094e 0x33042aa8ca5091a 0x129c2158c1109ba 0x34406980cb0bae)) (q (w 0x436143846f06b2 0x2282143c0151a71 0x176c16a410d821a 0x208c2af83471dc2) (w 0xd6621587311e4e 0xb8435e86b91231 0x175e60d838089bb 0x9541a747cd95c2))) (q (q (w 0x2824671892505d2 0x304639d87be94ff 0x156c3688f8107e9 0x59c2c64c1b8ab2) (w 0x3d363048fbc9983 0x316e1dd87f518b5 0x22ba7dac3111f69 0x3ef615682df0d7a)) (q (w 0xeea7ebc19103e9 0x4344384c7d98fa 0x3a140f38b489fdf 0x2c227f8cc450c92) (w 0x11941f14ff3943a 0x2d4c4464ff78c12 0x3fee12a8b489ff3 0x2e427fec3351721)))) (q (q (q (w 0x60c4448fff8656 0x22544ed8ffea003 0x19da800c36f2002 0x139476f83bb0baa) (w 0x1844334500387e6 0x15941fe50058c5a 0x40263b680eaa00f 0x3852805c73d01d5)) (q (w 0x242c482900d8c0a 0x1aa41568e3ca01f 0x38f646f88e7118e 0x302a808c19b03e9) (w 0x302e28487710616 0x1e8a809c30b1fcd 0x22ca419c8331cb2 0xe8272cc6cf1352))) (q (q (w 0x31c280ac7930fd2 0xcac6b34c718306 0xdbc74789db1bc2 0x359e4b7811a93b7) (w 0x359c1cb8e550729 0x40048078de18306 0x395623784a30766 0x231a800c5011369)) (q (w 0x403e472888f139a 0x405e1da81b70ee1 0x1e9a6fecdfd0f4d 0x21347f84fd79fae) (w 0x3fc613787f91e32 0x406644f89cd11ad 0x40643e989b51ff1 0x1b6c1768dfa9ff3)))))) (q (q (q (q (q (w 0x19ac0f385b69bf7 0xddc15282f9059e 0x19da80dcae106ea 0x1eac1bd901d85da) (w 0x6cc16682cb0b5e 0x18ac80d81f903f6 0x547d0501b9ec6 0x11a430283e69f43)) (q (w 0x244c436891900f2 0x34844da8896a03f 0x403448b50218dba 0x10b478c500d9222) (w 0x22145718886a047 0x3ffe0ba8ffe95c7 0x17c27e7c42d1f9d 0x11e416f502583b6))) (q (q (w 0xb7a23cc6830d9e 0x1884623502795a6 0x286a623c707081e 0x286e06a850b0a36) (w 0x1cca547c011151d 0x640fd502981aa 0x2974126502b8022 0x286c7cc902b04ea)) (q (w 0x1c7479a842d04a2 0xec05c8f3b068e 0x2f4493846f0946 0x40ac8058ae0a05b) (w 0x40b4399803b0172 0x2e408688a5017a 0x249c23784a30076 0x23344f5888ca017)))) (q (q (q (w 0xab44f2502d8dba 0x40c680c902d205f 0x1c7c4e88f010cc9 0x11ac0bd8d7905ca) (w 0x21bc42e82ad0d72 0x3c0643e888710ea 0x40ce46a902f123d 0xed42ec8f671815)) (q (w 0x14640d882ad09ba 0x40de0bb898ea06b 0x40cc81a88cd111a 0x9d40d890311e02) (w 0x7dc136826f04f6 0x3e6400880192056 0x128c49380db0a02 0x29c0304f0188de))) (q (q (w 0x2e48148f00a063 0x249c23784a30076 0x40d64e488889e03 0x241481cc6091c29) (w 0x21c445a8889206e 0x640fb81b10376 0xecc2808f990022 0x40de780846f0946)) (q (w 0x200281dc18110c1 0x286c3d38191076a 0xb3436d81f50cee 0xde41a083450592) (w 0x142c0a2813f08de 0x1cec527873f0a3a 0x40f601d80b901aa 0x1cec0a2813f1de9))))) (q (q (q (q (w 0x128c01d80b901aa 0x3c0481b892708de 0x402e086900b114a 0x40fe36e89b510dd) (w 0x406436e80db1ff1 0x221a7fcc0db2066 0xcb45855033a07e 0x3faa821c46f2083)) (q (w 0x249421685db059a 0x221428c850919c6 0x2f927f5c1f70076 0x23547ff90458d52) (w 0x338a823cc8d113a 0x411c28c85091fda 0x3fac0fb803b0a02 0x128c7cc80110032))) (q (q (w 0x3fae086892708de 0x410c7f582cd1da1 0x3e64008801903ee 0x402c493848b021a) (w 0x11bc24590409fd7 0x60c26b811a9fdb 0x3fb448488852083 0x402c06d8feb0a3a)) (q (w 0x1cca7f5c10d124e 0x410e2518fed8076 0x3d4602a896d1ea1 0x2f41a38ae11f45) (w 0x2e439d9043114a 0x3fac246801b1e0a 0x249c23784a30076 0x9543d35043821a)))) (q (q (q (w 0x338c4928c21062a 0x60c1614b0f961e 0x323c43a88cd208f 0x412e13887a6a093) (w 0x373e45581831b9d 0x3fbc15e82af102e 0x413682186a5065a 0x2422827cb0f1109)) (q (w 0x36c8204b0f961e 0x41348278b0f124e 0xec7828a4f2086 0x2e424684a30036) (w 0x3fac086846f124e 0x3fae36b83f4961f 0x135c232861107c5 0x410e0538eeca083))) (q (q (w 0x89c117904d83f6 0x40a605c9028a09f 0x3f6a828cc8f10e9 0x1dbc3e1879d1242) (w 0x1e6c7ed50538ed6 0x143482980eaa0ab 0x6c00c848d178e 0xec8148f990022)) (q (w 0x249c05c846f0946 0x10942008450a053 0x203c246858502be 0x3c1439f85111502) (w 0x2e423784a30076 0x10b47bf5053924e 0xb340dd850d0e3a 0x40ac0fb848d178e))))))) (q (q (q (q (q (q (w 0x414c008801b0032 0x128c493810d2052 0x1c6a587cb0f08de 0x38427bfc6d905d2) (w 0x40a6301864b0b4a 0x5dc481898f10fd 0x414e481887f112e 0x1ff282bc6b905c9)) (q (w 0x412a82cc5190a12 0x14ec44b427784ee 0x18442e3504b9206 0x3d4443b505b8c5a) (w 0x92477681f69ea3 0x417652787a704ee 0x417e36a830d0df1 0x21dc470896d1fed))) (q (q (w 0xfbc7e0496d91ba 0x4186051827e9f83 0xdf2821d04303f1 0x2e439950638612) (w 0x11bc251803b20cb 0x3c042465067924e 0x2c3c08690670036 0x7bc8304f0188de)) (q (w 0x22944ed887083df 0x35400d848d0a02 0x36c587810d20ce 0x276e780892708de) (w 0x33ea5e2cbc503e9 0x94c0494cfb8376 0x41340f590609e03 0x1e9a833c2171d3e)))) (q (q (q (w 0x102437d5069868a 0x293c82c8ebb091a 0x41b612587a6a0d7 0x494776815d028d) (w 0x34e41f783f11fea 0x1de4237903d091a 0x49607480e7149e 0x1de67a8811715c5)) (q (w 0x34e4200904302ae 0x286c0dd8055091a 0x36c7938ff50126 0x1d647cc846f0946) (w 0x249c07480e7149e 0x13bc09c83788eb3 0x33ec0ae866f0592 0xb2c12c87a68273))) (q (q (w 0x2292164c2a50592 0x123433b85011cb2 0x3bb40fd85b30b5a 0x4fc053437988de) (w 0x4343bc45ad8286 0x154587892701b6 0x3c9c32485ee8ef3 0x19da67dc73f109e)) (q (w 0x2422179c2cf05e6 0x373e43e88dd1b9e 0x1b4c2d98c310df1 0x3c9c0dd8fc503ea) (w 0x417c3d34e598946 0x7e40c885b30366 0x254c08b4f5183f6 0x41bc7a68880a0df))))) (q (q (q (q (w 0xed44b68f5100aa 0x127c24386c11cb2 0x293c25183b301b6 0x17cc49380e901ce) (w 0x3e6428e848d0732 0x2ff467d4e5988de 0x5c40a34f4d9e4e 0x102c11581249ea3)) (q (w 0xd0469c81f50f4e 0x3e8c24682cd068a 0x39c527846f207a 0x84c808412581d2) (w 0x102c79387590376 0x11bc2518d3907de 0x3a4073873b0f26 0x8544094759924e))) (q (q (w 0x2044165819b0cee 0x10bc1da9043209a 0x142c09f8a1b084a 0x4943ac848d0286) (w 0x1cfc7cc846f0946 0x3a4073873b0f26 0xfbc69c4125924e 0x3bb48058ff5091a)) (q (w 0x3a4073836f04f6 0x249c23784a3024a 0x142e0868b0f13b6 0x3a7c16782f1028d) (w 0x3bb404e8277054a 0x102c7938ff50376 0x293c2458d3907de 0x1d666388ae285e3)))) (q (q (q (w 0x142c638cdcf114a 0x2c3c086812504da 0x1b4c618412593b6 0x142e28e846f1f96) (w 0x41ac0dd83152021 0x34e417883ef1f2a 0x3e64092851d091a 0x1cfc3fb846f0946)) (q (w 0x434073873b0f26 0x4964ed892701d2 0x410c337813709dd 0x113c12a8257059e) (w 0x6ec39f880f19f6 0x1de40ab8f270bde 0x7d477681910272 0x3c9c0dd8e671f8a))) (q (q (w 0x43407380e91f32 0x249c23784a30916 0x4941cd8b0f13b6 0xd141a08fd6826f) (w 0x46a09ccfa3059a 0x25b4571895312e2 0xe6409b83b50272 0x49452783b301b6)) (q (w 0x11bc2518b0f1f32 0x276c49380e701d2 0xde45d44137821a 0x6cc16682cb0322) (w 0x10bc2d69043209a 0x4fc81e8a1b084a 0x12340a281430276 0x3e640928a4f026e)))))) (q (q (q (q (q (w 0x3a423784a3161e 0x4344ed892701ce 0xdf4099901a826f 0x2b8477683410612) (w 0x1cfc421873b04f6 0x373c3ac896c8267 0xe6c7a683b50266 0x3e6409283b30732)) (q (w 0x3a423784a3161e 0x4344ed892701ce 0x31c2099c13704da 0x12340a2813f1dea) (w 0x1cec09b826d0266 0x3a42378b0f1f32 0x4344ed892701ce 0x293c09c8e588267))) (q (q (w 0x3e6449380e701d2 0x4e633786f2826f 0x92c2d9813b859e 0x2b84626905d0366) (w 0x308409b8bc904ee 0x494099851d091a 0x4347cc8a4f0e76 0x249c23780e901ce)) (q (w 0x3954438412593b6 0x36c0869037114a 0x6c4815826d01aa 0x6400881f70376) (w 0x49400d848d0a02 0x11bc4ed8b0f124e 0x239469088de824b 0x16947d380268267)))) (q (q (q (w 0x246480f83390c0a 0x40cc810889f1226 0x9c806891e804f 0x3c64212858b02ae) (w 0x6c41d98ff90376 0x7ec0fb84a304f6 0x3e6400080110032 0x2c3c086846f124e)) (q (w 0x143c28685030a02 0x2272013c1250a22 0x2b8c1cb8b0b02ea 0x9b423788a5191a) (w 0x3e64008801903f6 0x143c013848b021a 0x9e58781250a22 0x162400d81611f31))) (q (q (w 0x43409bc46f091a 0xec00d90648287 0x26a409988e684af 0x161c0af8eec8267) (w 0x34e41f784011fea 0x6c01d8f9904ae 0x249c05c848d0946 0x9c092810d08de)) (q (w 0x128c00d8f96804f 0x95e2378927091a 0x245a1bccc8f11ad 0xddc2c5442fa072) (w 0xb3405f82f90636 0x1dd43cb87d10392 0x1224212883b1086 0x92401d8c4518b2))))) (q (q (q (q (w 0x19cc33585a10452 0x3e747b38c4f03ee 0x14447cc80110032 0x49408685030a1a) (w 0x11bc2518927004e 0x1fdc71985848393 0x12341ce803b0e7e 0x9c05c84a30392)) (q (w 0xc6e493846f024a 0xb3c0c782a31941 0x33ec12a81f5048e 0x24847db85ef0376) (w 0x50c5878fed0636 0xe7439f839b024a 0xec01381c9091a 0x2e4086846f0946))) (q (q (w 0x142c7794143924e 0x123412b8585073a 0xec0a1850f19f2 0x11bc49380b90946) (w 0x9e0138125021a 0x22b2092c379123d 0x72645981439a42 0x2db450c82fb132d)) (q (w 0x416c2e1823d0d0a 0x2c6431686a10c22 0x135c6b1423d8dba 0xc6e0198cfe84af) (w 0x129c01c802f03ed 0x32d4691431b8636 0x35e42cc886708ae 0xcbc44e4379a076)))) (q (q (q (w 0x247c472888511aa 0x12262a98980865f 0x128416981bb1e4d 0x142e82d88de8a07) (w 0x24122c3c64b1e45 0x1ad438288990a76 0x16b636e87250cf2 0x18a23acc4091a71)) (q (w 0x19da3bcc6fb0812 0x192c789479789d2 0x1c92407c6b50b4a 0x129a4b6c6b906c2) (w 0x2e924edc42b01d6 0x8643c387d902d6 0x1ffc41f4b0f8f56 0x2e9633b86f50c52))) (q (q (w 0x178a1a9c3531ef1 0x1e747ed4ba98376 0x30c63c98c768f3b 0x175e13d815d0bad) (w 0xbc01c90151d39 0x3116000842b094e 0x4062638c0011302 0x348445a4c778286)) (q (w 0x32d628088ad1943 0x2cfc53e89fd16a5 0x235448f86a9055a 0xff267dc8851222) (w 0x33fe29385370e6a 0x22d467d8bff1145 0x6c4c04cfb8a9a 0x1cec2eb83789ac7)))))))) (q (q (q (q (q (q (q (w 0x63c18d8889019a 0x1a9423789cd057e 0x1a2c2e14379855a 0x21fc3168d230c22) (w 0x6c1cc86a506f2 0x30dc7c981fa86f3 0x175c25380610776 0x1cec39987430fde)) (q (w 0x63c18d872d0e62 0x156c44482bf019a 0xde429d846f055a 0x358c1ff86a50a9a) (w 0x22ac2ac855b0036 0x33450d43799146 0x63c18d8889186f 0x1a9423789cd057e))) (q (q (w 0x228c237848d055a 0xde667d855b06f2 0xde467dd0491149 0xde6013810d1166) (w 0x16340b08bff2031 0x154c2a68d630802 0x373e245854f0aaa 0x10042c681611fb1)) (q (w 0x154c2458dcf1ac6 0x31da6e7c54f0aaa 0x373c24685010a22 0x22cc7ea855508de) (w 0x19da1bcc02706f2 0x196450c4c778e26 0x170a6e7ca1d0d6a 0x16943168e558c06)))) (q (q (q (w 0x1a940a189131232 0x396621584311752 0x23825e0c0e71781 0x1a944ac89511b9e) (w 0xa9c63b8bc09b9f 0x1c0431688de98ef 0x7da779c6a51352 0x3af439f801d002a)) (q (w 0x3d3600d8f269e27 0x3e4e485904711cd 0x60c6994f97910e 0x203c48b4d33865a) (w 0x3a727ccc1b10376 0x3ede0dc8fa78066 0x3a40dc8fa7094d 0xeea7d3c78d0e62))) (q (q (w 0x3c4c3f68fd58376 0xe843ca87e11f6e 0x22227ebc3f11f62 0x6c7eb4fed819a) (w 0x19cc64c87269feb 0x6ec5d485e10c7e 0x172c34283689ff3 0xb0419286ff115a)) (q (w 0xb2c57081f5031e 0x50c33b82a3054a 0xdbc1628ff91002 0x1cec39f83990d4a) (w 0x9c2a6801b0172 0x22d423784a701d2 0x50e01384e91fea 0x39c75e8fd5094d))))) (q (q (q (q (w 0x209c7d387f3000a 0x11bc0a1855f1046 0x22aa0a1c01b004e 0x50c2118e591d52) (w 0x50e01383790732 0x11bc0a18cb50919 0xd1c5e08fa88287 0x9bc13a8fc6996b)) (q (w 0x165c527873b1f46 0x3e9c4238cb501d2 0xd1c5e0846f0036 0x9d43d14e599e76) (w 0x191c76088472056 0xa940dc81b3186e 0xd1c16882d51dc2 0x51409f837c9f53))) (q (q (w 0x1e140b5837c9f8f 0x19dc36c821917ba 0x9ec1658fc90ffe 0x40ac0fb826f04ea) (w 0x3f1c2cb80110032 0x3cec72c848d1f52 0x11bc2ad83471782 0x1e140a188b28f0b)) (q (w 0x50e086802706f2 0x1e164408d3311c1 0x208c699cfd70abd 0x16b27e4c46f1f4e) (w 0x3345e0833f1c32 0x3e5c00d854d1f92 0x1c7eb8fcc8b5b 0x16b40dd83b71d7a)))) (q (q (q (w 0x3efc3c245ad8036 0x15342d68ff91156 0x3aa46e745ad9f2e 0x108c2158ff91156) (w 0x16b62a68f970b5a 0x31323c2c5a51ca9 0x1e3c63a8277044a 0xc6c7db8f95054a)) (q (w 0x3e9c3f78f4d1c62 0xeea6e7c01b08de 0x31dc4088e558fea 0x11bc6e78fc9800a) (w 0x3f362d684a10ab6 0x1b7424685010265 0x50c2378f970b5a 0x43401386e906f2))) (q (q (w 0x2654829413383ca 0x2e40748a1b1c32 0x156c0868143094e 0x123428080270266) (w 0x11bc0f286e906f2 0x286e15286768b5b 0x191c33b82c71dc1 0x3bcc401884d0d9e)) (q (w 0x7dc63a87ef0fea 0x4400c902b0776 0x8943d34ef38002 0x3e54152878f18ea) (w 0x1fbc718831b1f6e 0x156c7798fa71e4e 0x11bc24685010266 0xde40a185ad0942)))))) (q (q (q (q (q (w 0x3f240f280270dd2 0x1ba41bc81330ab6 0x79401385ad08de 0x7ac62882768b5b) (w 0x3d420f5ca4f1dda 0xbdc82e8277044e 0x3a7416586770db2 0x1dec5278ec303d6)) (q (w 0x3146396878b000e 0x1eac826813d0469 0xb3c0d981e90126 0x1cec33b86d90e26) (w 0x63c62a850a83d3 0x1a9415182cb03ea 0x51c0528170846b 0x6640d9822b0126))) (q (q (w 0x1b6417b81fb03f2 0x314411a867703d2 0xfd420084090816 0x1dec39f848b0732) (w 0x200400d80b9000e 0x3e9c39f87570f02 0x129c05c80e90b2e 0x11bc2d6801b1f9a)) (q (w 0x1ba40a1810d06f2 0x9c099855b0ab2 0x1c545d4417183ca 0xb041518503059e) (w 0x7d40c7850b065a 0x156c0a186a503d6 0x1e2c74e83990266 0x6ec75e8ae90e5a)))) (q (q (q (w 0x434013801b02e2 0x6660f286e906f2 0x6642468a8f1e65 0x5c40dd8ebd15d2) (w 0x9c23781330ab6 0x7943748379021a 0x5c615282f28267 0x204c13b82350ced)) (q (w 0x1ba474e8eed02e2 0x1cb43c58a4f0e7e 0x3bb413f81fa8333 0xbb40cd814702be) (w 0x19dc40982f7042a 0x1ba40cc81b30596 0x1e2c003877b0e7e 0xfd4253840b0e5a))) (q (q (w 0x3b0439f8f4d1002 0x4cc2a785550aa6 0x1ec42458399004e 0x1ba41bc801b1f4e) (w 0x1e23781e5021a 0x1c0748dcf094d 0x154c374837908de 0x1e0f280270266)) (q (w 0x1f740a3cc9b0ced 0xeec3f787f71006 0x3af45e084a70366 0x1c00280e70176) (w 0x154c374837908de 0x79401381330aaa 0x19cc12a82ce800f 0x6ec5d485e10c92))))) (q (q (q (q (w 0xb5478090428333 0x57c0cc84a105e2 0xfd4200840b1dda 0x4cc2a785550aa6) (w 0x3c4c4278ec1004e 0x3a742378fa70eae 0x3af4574872d0f16 0xde400d81bb021a)) (q (w 0x1e00381e50dd2 0x35a0f4cfe51159 0x7a20f5cebd151e 0x1c24685010a22) (w 0x9c099855508de 0x384c1fa400783ca 0x6c760873f02c2 0x16341ba8f9483d3))) (q (q (w 0x31c425382d50802 0x1fbc0f480e90372 0xde4086846f1f4e 0x9c2a785530dd2) (w 0x122c099800703ca 0x20bc33b42358036 0x1fbc1dd42779006 0x2f04253834104ee)) (q (w 0x8d400280e70176 0x154c374837908de 0x9c099854f0aaa 0x407211ac00703ca) (w 0xb1c33b4277854a 0x9dc57086db0702 0x1d9c4088ef503d6 0x15fc2868ca50ff2)))) (q (q (q (w 0x11bc11a848d0a22 0x1c2a78553021a 0x1ba41bc81330aaa 0x34e211ac1e5004e) (w 0x12342c682778802 0x2a3c760851102c2 0x8d40dd8ebd15d2 0x1ba41bc8133000e)) (q (w 0x1e0f2810d08de 0x6cc05d81471781 0x1f7400d8f130e7e 0x3c1c3ff8c710267) (w 0x153c2aa855307ea 0x4cc77184a6828f 0x19ac09e8e310b2e 0x3e0437d858d0cde))) (q (q (w 0x11bc20084091166 0x9c2aa8553000e 0x51c00d848b03ca 0x51e0f2802708de) (w 0x84c5e4822b179d 0x1fdc3e487a1062e 0x3c1425383bb0fde 0x1d8c3c8819a846b)) (q (w 0xc6c06b822b05e3 0x1b5409e8235000a 0x10247c086fb0b1a 0x51c1bc8d630802) (w 0x153c2a9810d08de 0x6c24581e5004e 0x8d6116819a828f 0x11bc0a38de31165))))))) (q (q (q (q (q (q (w 0x30c433b4147800e 0xe843f087e90b46 0xbce18d80050036 0x311417984e91ac5) (w 0xbce0f2802708de 0x2ec3f085a30ced 0x358c2748ebb0742 0x7941bc802708de)) (q (w 0x3e9217bc2f30036 0x9c17982f720ca 0x11bc0f2810d0036 0xe40178e9c85e7) (w 0x3b0c7ca82f7894e 0xeec253440b8636 0x1fcc20590650a07 0x157c41188270f1a))) (q (q (w 0xfbc1f88409148e 0x9c086846f05e6 0x6c24581e506f2 0xbda285c14705e7) (w 0x1d8c3e087910856 0x1400080d70eba 0x168e2158f1885ef 0x276a2d6d065094e)) (q (w 0x1e643cf87c30e7a 0xc00880191fb6 0x27f22d6c2f70b5a 0x21dc1568e3d167e) (w 0x14642d64713918e 0x142c246851d09c2 0x9c086846f06f2 0x3f5c253450b83ca)))) (q (q (q (w 0x9c23780e918e2 0x8c4314473d83ca 0x9c27486f31f96 0x1cfc42183f503ca) (w 0x311469c47578e7a 0x9c23780cd0eae 0x6c245850b03ca 0xba431486f88eaf)) (q (w 0x1f7441f8355042a 0x13a433b88010ffe 0x8c470b47b19d6e 0x1ec42ac8a09148e) (w 0x2ec75e8bc10366 0x129c215873d1d82 0x9c23787570b2e 0x142c0a381e5021a))) (q (q (w 0x1c459801b0916 0x1fcc20581328e7b 0x209c416878d1006 0x102e00d855f1046) (w 0x10242058a471165 0x11bc39e83ef07e2 0x51c00381e5004e 0x2412205c48b0a16)) (q (w 0x22ca39ec903101e 0x1d5e2708eb70a32 0xb1c815824d0e31 0x213463b86771d82) (w 0x7ac3fc87ff0372 0x147428c90590ece 0x4342378c1b0da2 0x1ec60f2802709c2))))) (q (q (q (q (w 0x79401387571166 0x102c2468147000e 0x1cf23abc46f0a16 0x1cf64a98d671bc2) (w 0x221c43f880f1101 0x9b40d888a50e7a 0x14742cb902b151e 0x156c2468147021a)) (q (w 0x10ac25380db0816 0x142c0f280270eae 0x51e00388b308de 0x1bea205c6d51435) (w 0x1004204858d027a 0x9c2a785531302 0x378c00d850f03ca 0x1c4c46f450b88de))) (q (q (w 0x6f43c88ec28e27 0x35c76087630636 0x6f60f2810d08de 0xe340c7826d03e9) (w 0xab47f1473d8572 0x2b7c39e88d70362 0x6f47c4871306ae 0x163437d8157060e)) (q (w 0x142c6b184010812 0x11bc2878de30036 0x15542a98147021a 0x22cc0f280270a9e) (w 0x2e5c43a4713800e 0x1d5e4a988708e7b 0x10ac6229065094d 0x2cdc451479187de)))) (q (q (q (w 0x79408688a50eae 0x10c40cc47c98e26 0x10ac69941999752 0x211c41187130332) (w 0x9c39f8c1b1f4e 0x2a3c760851d091a 0x3af457481e5021a 0x11bc3e481470376)) (q (w 0x1c2a0a3c0071166 0x6dc7ca41998d52 0x1d0c3d187ed0e17 0x419403084a70e8a) (w 0x1c4e18d81f503f6 0x184253870b03f1 0x1d9406b80050172 0x1e4c3f687390e92))) (q (q (w 0xddc389819b0f16 0x1bec0b081690622 0x358c20084090b1a 0x9c2a78553021a) (w 0x51c0f2850f183e 0x1c2e2378de30036 0x7a2389cf890379 0x1f265e082d50372)) (q (w 0x1bea244c54f0911 0x1004204858d06e6 0x142c2cb87c90912 0x143c6f1801b0e16) (w 0x9c23785530a9e 0x12260a381e5021a 0x1bec2048c711a71 0x1474189848d1f96)))))) (q (q (q (q (q (w 0x9c23780cd01aa 0x7d2285c14703ca 0xc443d1819b036e 0x10243c68ae10df6) (w 0x157c75b88231052 0x307c244802705e6 0x7940a3848d0036 0x4114466470b88de)) (q (w 0xbc406b478d9206 0x7d2178c0050636 0x1e543d6823504de 0x129c33b8fb10bb2) (w 0x3dc405c80bb1da6 0x1c2c0de83f109d2 0x142c244802705e6 0x51c246801b183e))) (q (q (w 0x6c3c8846f03ca 0x9c086846f091a 0x10ac75b42f383ca 0x3c143c8c4a70e17) (w 0x1384244810d08de 0x1f2628c81e5004e 0x129c07588330ed5 0x9bc13a8c0b0856)) (q (w 0xbdc3e480032056 0x11bc17984e10a32 0x51c0f2810d004e 0x7d2179c50b0912) (w 0x2b8411a8fa3059a 0x1cb439d84a70f16 0x19bc2af8e310856 0x3f2c37b86fb1046)))) (q (q (q (w 0x147461083131f4e 0x9c23780cd01aa 0xbcc244814703ca 0x1ffc3cb855e846b) (w 0x6cc10c87a7104e 0xbc476080bb1d7a 0x8662cb84a70856 0x3f2c37d84091d6d)) (q (w 0x307c24482190622 0x165c253842b0e26 0x43411a848d0036 0x9c237814705e6) (w 0x165c3c8421983ca 0x8d4179848908de 0x14640f2802709c2 0x3cac3d342f18432))) (q (q (w 0x2b823b5c30b0dde 0xdf436a816b0f0e 0xb2c166876b174a 0x6ec605842b094e) (w 0x2a3c137827504f6 0x86428c82f12056 0x434013846f046a 0xbcc244814703ca)) (q (w 0xc4471681f48433 0xd241a18f7d04f6 0x175474e8b6b00c2 0x2ec25386770bb2) (w 0x1fe417b81bd1e0a 0x1b447c085ad0ab6 0x1e5423785590a16 0x43410c8c1b0e96))))) (q (q (q (q (w 0x6f60f28147004e 0x40ac13782751815 0x11bc6b1848d037a 0x9c2ad85590912) (w 0x51c10c86d11f02 0x12320dec50b03ca 0x6f472c8f3b0f62 0x9c23782190ab6)) (q (w 0x2c3a0dec14703ca 0xe8210cc26f04f6 0x1eaa11ac7d50fc6 0xe0418882cb868a) (w 0x7a2178cae11dea 0x123420080cd18e2 0x11bc0b085110b1a 0x9c2a78553021a))) (q (q (w 0x51c0f281bd0286 0xbde6b1848c85e7 0x129c48b83b32051 0x123400d85970e26) (w 0x247c488837908de 0x9c0a381430aaa 0xbcc0de800703ca 0x247c7cc89108913)) (q (w 0x1224652876703d6 0x50c2a9855505e6 0x1c0a381bd06f2 0x1e0f2810d004e) (w 0x129a0a1c2711865 0x3e540a3c1f9005e 0x6d409e858d0286 0x6442d987710df6)))) (q (q (q (w 0x1fc45278f6b0636 0x30842a9854f1e0e 0xc6c60886768287 0x13a47b885b30b56) (w 0x1bec18382b8837b 0x419418d818f0b66 0x6f475b842b094e 0x794013810d0286)) (q (w 0x1c2f980d5019a 0x50e610846f091a 0x306c52382ab17ad 0x123461081430da2) (w 0x1c0f2802708de 0x3cfc18b4143819a 0x405c7468770837b 0x1bec2d9862503d7))) (q (q (w 0x168433b86d5037a 0x2e405d84a71e32 0x1d843e880d7000a 0xe741cd8f0707ea) (w 0x11bc2a9854f1bc6 0x1c0f28027021a 0x405c74642718286 0x10ac0f58f1885e7)) (q (w 0x189418d8f05094e 0x1bdc37d86d50b66 0x79408680271f96 0x11bc246839d0be6) (w 0x1b540de41eb800e 0x19dc05d8ec086f3 0x3dc42d985ab0636 0xde4379448989d2))))))))) (q (q (q (q (q (q (q (q (w 0x1d942d785b30f9e 0x2e483280d70636 0x122475b842b094e 0x794013810d03d6) (w 0xe742f982710286 0x9c6003846f091a 0x16ac06b80bb0ced 0x1b4460d8a470ece)) (q (w 0x11bc246839d04e2 0x1c0f2810d004e 0x138475b41438286 0x5b410b906084e3) (w 0x1ed43c187bb0102 0x1d8c3b085830ea2 0x35c18d81f90eba 0x2e48328039005e))) (q (q (w 0x10ac2138433094e 0xd4a1bcc62504e2 0x1e6c3bb87a30fae 0x16841248fdb0f32) (w 0x3e747b38a8f0ce6 0xc00080110032 0x1d7c375862506f2 0x146401384e108de)) (q (w 0x434003850f0a3a 0xe0a1848b03ca 0x11bc1a9c0b90f21 0x143c28c802709c2) (w 0x7e21bcc1e50286 0x85c0f78039005e 0x20418b816d094e 0x1e0c21584270866)))) (q (q (q (w 0x1f043a887b50f9e 0x1d743b187650ec2 0x6441bc80d71d82 0xc3788c4f0b76) (w 0x146401384e108de 0x434003850f0a3a 0xe0a1848b03ca 0x7d4128824f16d5)) (q (w 0x3c620f7c6d11852 0x2ec25386770b42 0xde636880050172 0x647b385a11fb5) (w 0x142e06b80010022 0x306c3d0876706f2 0x138423780030ab6 0x1c28e8519004e))) (q (q (w 0xe0a181e5021a 0x19dc15482f30f55 0x16842db86eb0c4a 0xbce3758bd68287) (w 0x1821bcc32b0721 0x2d240fc82551b32 0x3e6c3d68005036e 0x1d84570831101ae)) (q (w 0x307c1ce81eb0e8e 0x378c78383f50ff2 0x11bc2a9854f0a1e 0x1c2f9810d004e) (w 0x6d40a345ad83ca 0x1f0439c8ae10856 0x35c760875d0eca 0x1b445eb8a46828f))))) (q (q (q (q (w 0x12240a380bb06a6 0x307c0f5839d0622 0x9c086846f091a 0x16b40f280070be6) (w 0x7ae5a08f0a836b 0xae433d833514e6 0x225435c82ad057e 0x2222244c90b119a)) (q (w 0xe04389c1571722 0x2b843d581f5049e 0x1c4c053475183ca 0x29e0f281fb00c2) (w 0x9ec3d3806120a9 0x1d4c04080a704de 0xc2c18887510e92 0x16dc33586f5060e))) (q (q (w 0x21d2053c39d0b52 0xcfc0ab8fbd04ae 0x1bbc10c837b0706 0x6442d786770daa) (w 0x304179894b014e 0x10c425388ab01b6 0x9c421584270866 0x1534086846f000a)) (q (w 0x16b40f285f3004e 0x1c00181b50a02 0x8667f38218814f 0xc2c3778f6d0f4d) (w 0x16bc2d9826f0432 0xbc18d8f6303f2 0x10ac25387330072 0x11bc1ce80a71d6e)))) (q (q (q (w 0x16b400385f3021a 0x9c00181b509c2 0x160c2da40a783ca 0xd4a10cc5a10286) (w 0x1e6c285427189c2 0x1e743b743538ec2 0xc6c76080eb0022 0x5ac631837c8a17)) (q (w 0x7e43af827b0b06 0xe401782170616 0x640c88ec1028e 0x10c4253894b0a16) (w 0xd4c3c190590856 0x43423780a704e2 0x13842d680070be6 0x7940138003036a))) (q (q (w 0x1fe40a18f188073 0x3d2437a40a7800a 0x29c25380c105e6 0x3e7a053c6d103de) (w 0x1c6415480c115ce 0x6442d78f7d0cee 0x1fe4368846f014e 0x138400385f30ab6)) (q (w 0x29e00281e5004e 0x2ec25382191e31 0x11bc00280a70172 0x1c2f9855b0ff2) (w 0x9c01c81b509c2 0x1ff41a981e50006 0x6d427080390ab6 0x1c2f9810d004e)))))) (q (q (q (q (q (w 0x1e9a01cc1e50006 0x293c7d181f5049e 0x16cc312831b20ba 0x123437d80cd01aa) (w 0xe428e83131842 0xc003810d08de 0xba437c400383ca 0x1f7409983550b56)) (q (w 0x3c6477184e90ab2 0x3af45e081b30376 0xc24685f3000a 0x9c215846f000e) (w 0x41b40fc403983ca 0xcc15282d50322 0x1d8471881b90636 0x129c01c80d71d82))) (q (q (w 0x11bc246839d0b2e 0x1c00181e5021a 0x29e70b8eb68073 0x3af425381bb0b45) (w 0x17cc237800501ce 0x9c27080070006 0x4174164413383ca 0x16ac31282f30816)) (q (w 0x2048334143949e 0x1d3c37a904f062e 0x19ac52787cb0f66 0x129c0b681430b6e) (w 0x10ac21384330862 0xc6c527878320b2 0xc2f9802708de 0x4cc0f2810d0a1e)))) (q (q (q (w 0x50e003839d0072 0x92c167866f0de9 0x10cc0d9816d2086 0x1e9c04081bd084e) (w 0x1d3c3c187cb20b2 0x143c2f98027149e 0xe409981e5021a 0x102c2d98191073a)) (q (w 0xc00381430b5e 0x10ac053408188de 0x3a40dc84a705aa 0x11bc0a181910102) (w 0x143c00380030be6 0x794013803909c2 0x11bc05381228103 0xc2f981e5004e))) (q (q (w 0x5b405140a7800e 0x1eac62687870147 0x1dfc051827e8247 0x2fc3bd87750f6a) (w 0x129c166812305f2 0x29c21584270866 0x5c7ce8a8f0366 0x19cc2d08ec10022)) (q (w 0xc6c37586250de2 0x143c08685bb0b72 0x4cc0f2802709c2 0xc23780810072) (w 0x3f0c3ae4017800e 0x642cb80d7094e 0xe42708133002e 0x794086802708de))))) (q (q (q (q (w 0x5e00380030be6 0x102c01cd05d1789 0x20652785ab0c4a 0x1be201cca4f0071) (w 0x16dc01c866b062a 0x28e18d808120be 0x17cc2d98f710ff9 0x3540518a4f004e)) (q (w 0x5c28e848d019a 0x1c23781e5021a 0x147437d41238006 0x410c125813a8287) (w 0x10cc0a1813d0282 0x1e9c0d98123084e 0x102c0c88027149e 0x35405185b30b5e))) (q (q (w 0x12340f2810d019a 0xc00b851d08de 0x4e47184123800e 0x35405185b30246) (w 0x5c28e848d019a 0xc0f2810d08de 0x317c0514017800e 0x6d406680d50626)) (q (w 0x794086846f091a 0x28e00b80070006 0x2062d9831b0101 0x1bd418583110071) (w 0xe618d85b70cd6 0x10c40d9834504b1 0x41643d38ae10866 0x1e42091ca4f0e76)))) (q (q (q (w 0x102c09180e9196a 0x20401c81910b5e 0x17cc086846f073a 0x143c00b80070006) (w 0x4cc0f2802709c2 0x3de43d140398146 0xdf40b587810eee 0x29c21584a7059a)) (q (w 0x3e74547826f04f6 0xc6c33985a11d82 0x143c00b810d0b72 0x14740f2802709c2) (w 0xc23780390266 0x1bc400386250dd6 0xa940a340818146 0x189404080190b06))) (q (q (w 0x138400b85f3021a 0x4cc28e81e5004e 0x1c001846f0146 0xc2c18881468007) (w 0xe4001875f189e 0x28c270851d0266 0x794013810d08de 0xe00b80070be6)) (q (w 0x22cc5cd8e191285 0x1554092900f06ae 0xcba00bd00f0a9a 0x7ea01cd00f2092) (w 0x2dec119844f2062 0x405c04981911d0a 0x1c3c36c8b49036e 0x20142d0816d0cee))))))) (q (q (q (q (q (q (w 0x3c643a3875b0f12 0x15643fe83f50f82 0x129c21580170072 0x1406680bb0172) (w 0x794013810d08de 0x1c1cd839d0006 0x63c19682b8802f 0x22cc527831b114a)) (q (w 0x33ec45940399e0e 0xe741cd80170072 0x1c0f2810d004e 0x11bc246846f0006) (w 0x39c7e28502802f 0x92c3d54039800a 0xa9416a81911f2a 0x6e418d8f6b094e))) (q (q (w 0xe452780e91c62 0x153c78387f90fe2 0xb0c45940398aa6 0xe445287570103) (w 0x11bc246839b073a 0x9c0018017000e 0x22ca00bc1e5021a 0x140400188a505ea)) (q (w 0xc4594017802e 0x28e81a90188127 0x3c642d08dfb0ced 0x7a425380bb1fe2) (w 0x37fa053c7f920ca 0x418a091c6db0612 0x48c33b87a505de 0xc6c06b85af02c2)))) (q (q (q (w 0x1fe43b080a7000a 0x12341ce839b1e0e 0xc003810d08de 0x9c2a785550aa6) (w 0x28a053c01703ca 0x22cc05385010a22 0x79401385550006 0xe741cd80388147)) (q (w 0x1c013846f091a 0x313a053c0a303ca 0x210401c8f9d18b2 0x28c053850d0ff2) (w 0x9c23785530a9e 0xe60f28003000e 0x28e1568b430579 0x24c35288b51146))) (q (q (w 0x48e0f28fee814f 0x63c18d8fed149d 0x228c15689cd057e 0x156c3fe839d0d4a) (w 0x22cc2ac848d0736 0xc003846f014e 0x2fea092c1e5004e 0x4ce36e895d0d72)) (q (w 0x28840a3ccb31119 0x1a9440d8cad031e 0x175c81d898e82d7 0x22ac0b5851b0ff2) (w 0xe400180070246 0x156c09284e10a02 0x5c05381e5004e 0x3dd479e40a78126))))) (q (q (q (q (w 0x48e2f781bb0c7e 0x3efc45741258a9a 0x9c45a854d024a 0x7940038093014e) (w 0xe6c78d8cb48127 0x156c2ac8007073a 0x24c1a38bc1004e 0x49605381e5002e)) (q (w 0x206c2cb80191959 0x4942468fa91f8e 0x156c1a38f3b1782 0xe405380930ab2) (w 0x434013846f002e 0xe001800703ca 0xe6c003cfad07e9 0x11bc069848d0196))) (q (q (w 0x23445cb88e0802f 0xe61568eca804f 0xe6c0658007115d 0x228c6f18039073a) (w 0x11bc43888a51166 0x3b3c2a785531fde 0x194c5384007893e 0x65c55385b68073)) (q (w 0xd540de82130dee 0x1f443378673054a 0x38c416a878f0fba 0x3c6401e87fd07ea) (w 0x123400b8a850736 0x21c407280d101a6 0x11bc2a9854f000e 0x10c44a540078006)))) (q (q (q (w 0x12341cd8eb70856 0x20541bc409388de 0x36c74788a506ae 0xd5c4f340a781a2) (w 0x10ac05384a6821b 0x11bc246839b1d6e 0x1e7c10b81c4814f 0x177c1db873b1822)) (q (w 0x3042092c5a11296 0x192410b82511ed2 0x2ec7d6884f024a 0xc237867701a6) (w 0x43445241258b42 0xfcc2748125004e 0x21c445a854d014e 0xb1c7fd4027800e))) (q (q (w 0x1be43128bad0f56 0x1cec15287c7037a 0x16841db86770e5a 0xcfc4f840a781ca) (w 0xf408782d502ae 0x22cc0538f271ef6 0x34454280d301ca 0x13a4452846f0196)) (q (w 0x2a141cd842b1d6e 0x1c0138871091a 0x293a003cfef08de 0x129c06a80cd076e) (w 0x9e23785f30ffa 0x29e195817d1319 0x2282086c60b1c29 0x32a4457416b8006)))))) (q (q (q (q (q (w 0xa3472d81b114aa 0xa6c03e861d13fe 0x1e003816b0b52 0x4143ab8ab31155) (w 0x22d400388a482db 0xe601c838e800f 0x65e03e861d15d5 0x1f45bc8ab50239)) (q (w 0x1aa469b41b589ae 0x6f60d28613036f 0x7166f18399115a 0x32320f7cfef08de) (w 0x24444428d8101a2 0x7be0038fef03de 0x225210bc8151111 0x21f406889031b5e))) (q (q (w 0xca43448c428433 0x6943548d81057e 0x225a138c87f0467 0x29c13880d10466) (w 0x8667f782190a9a 0x3446c0832b113d 0x1c10c88871226 0x29c20f7c1ef1fde)) (q (w 0x71445942198396 0x8cc48141c588de 0x15340e28adf0306 0x1e00381ef02d6) (w 0x68630981a11bd1 0x71659383071071 0xae2003c0071169 0x7160d286a9038a)))) (q (q (q (w 0x1c82003c0071149 0x29cc344868f0ca6 0x1aa46c08857057e 0x27445b641ef834a) (w 0xcb43f242338d72 0x5c7a68e310d4a 0x228c072848d094e 0x32c36e896d08de)) (q (w 0x154c2a786e915c6 0xb0a138c54d000e 0x1ba457180d1042e 0x227a138c00704e2) (w 0x242c44380d10d92 0x1c2a682711d9a 0x9fe6c088ac84e3 0x1c1388fef065a))) (q (q (w 0x26cc157828084e3 0x1a9419682b9057a 0xb1e003816b0553 0xe5c1c8835b0501) (w 0xb1c7668f928593 0x1e452800704e2 0xda2051c6a50145 0xaf4138c689055e)) (q (w 0x31d2163c0a30d4a 0x2f041c08a4f01d2 0x35843d542f3868a 0xcbe179831b983e) (w 0x7a21a9c8c3116e 0xecc25380b901d2 0x228c03e861d07ce 0x6c1cc846f06a6))))) (q (q (q (q (w 0x1fec70d4353820a 0x1dc30e876886f3 0x10ce31286fa873b 0x1eac6b186770db6) (w 0xd041b981c70bb2 0xa9c5e08ebd068a 0x1d843cd80d7000a 0x153c2a98f070ff2)) (q (w 0x219a281c1610036 0xe761cc839b073a 0xc6c1c1824b06f9 0x165c28184a68637) (w 0x1bec1b9893a8a07 0x584281450b9f02 0x1cfc01984a68a07 0x59c0658d4f021e))) (q (q (w 0x71443f458388de 0xe6c2008cc1110a 0x160c43845ad8732 0x153c2a985ad07ea) (w 0x1c237848d0036 0x11241a945ad82d6 0x11bc24680030b1a 0x3c1c3fc88a30a06)) (q (w 0x6c2a785530006 0x414003846f091a 0x71446743538b5a 0x102428541c591aa) (w 0x2442281c46f091a 0x714281850b837a 0x16340ab8e6901b6 0xe641a9839b0802)))) (q (q (q (w 0x5ac2378007091a 0x6744f743538b5a 0xab403e861d1aa2 0x15340b585ad06a6) (w 0x160c20083f486a7 0x11bc246801b1982 0x127c1a98ece8b5b 0x16be542887086a7)) (q (w 0x16ee75b842b1146 0x3c9a2ebc46f06a6 0x307c7bd8a2d1fa2 0x1b6e23784a71da6) (w 0xb5401e8bad1e4d 0x32c36d810f06e6 0x228c2cb84a710e2 0x1c37b8ed30626))) (q (q (w 0xfcc237848d0036 0xf9a36dc5d709d2 0x15471186eb8c3a 0xecc0728399021e) (w 0x1ec37546ef950a 0x2a141d983991c46 0x2424377816310d6 0x221446a846f091a)) (q (w 0x3fbc2eb84df0db6 0x23322ebc353000e 0x11bc00188b7036a 0x1bae0ab8e688db7) (w 0xc4c39d831b02d6 0x36c05c859701d2 0x123400d842b094e 0xd1416a431b88de)))))))) (q (q (q (q (w 0x3b043ae803d0e72 0x1eb440046ef81ae 0x19dc1a285ab0bb2 0x1bbc05d8bc11d7a) (w 0x3b4c1898597094e 0x3adc2748f711f96 0x1c60f86db0636 0x11bc246801b06a6)) (q (w 0xc6e2eb88b3020a 0x140c4128829065d 0x1bec18985970abe 0x10241f883ef0036) (w 0x142c197c46f091a 0x12341cd8399038a 0xcbc45b41c588de 0xc18d81c51186))) (q (q (w 0x16ba0e2c353000e 0x172218dc46f0856 0xd62197c2c10d26 0x17640e34503876e) (w 0x128416882d3068a 0xae41218d5a8a17 0x18746a8819d0522 0x16be156887d110e)) (q (w 0x1fac1d08093115d 0x129c06d8d4f1bde 0x6c1a98eb70856 0x714156846f091a) (w 0xae40ce8d508127 0x102448986fb060e 0x37dc2d780930736 0x12341a9854d1fde)))) (q (q (q (w 0x24e0e282ad08de 0x67400780f5159d 0x293c24480b70346 0x2e2448283b7004e) (w 0x9e15682c500fa 0x9c05bc46f0369 0x153421584a10ffa 0x5ac246801b06a6)) (q (w 0x9e0e2846f0126 0x6c45aa81b51209 0x129c06d8def13ca 0x5ac1568353004e) (w 0x9e0e2846f0126 0x11bc01381b51215 0x22b4049816b06a6 0x9e0e2816b1bee))) (q (w 0x225c0dac1771565 0x1e3415e86a9117e 0x102437d83070626 0xc04980270736) (w 0x1c24682c506a6 0x9e0e282ad08de 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,544992735355641897),(3,311997463743309831686675144768),(11,255046176864339887379362463769),(18,125355601207437),(19,41873237760356493771682410889571131477),(26,1026874047126118425),(28,1148549309572563120),(31,4575283473772683313201),(41,7932847631706153353351),(46,3837377657284981891077),(64,12953321596),(71,4422080338314117699579800034803847),(72,68725181653069),(76,515045322516465967765447049350),(77,247720521641435143),(81,17114833079),(83,123708011520157),(90,4021840617514677665836),(91,1013402835159277653),(94,69825297129531),(95,1270064574820999191),(108,572024229395554336),(119,139103053717532),(128,963855542610223238),(133,572025876515348512),(134,1148544911861424294),(145,5172564130882425194486115997245481),(146,171522586109517790256192554837569515733017),(148,9224371956933029240979),(153,1148557008100360375),(155,29319919527919615061008408),(156,68726725247027),(157,4612172457768839995430),(161,563009332753956893),(163,9335065911279755903004),(169,4624934149143260406514033687306397),(181,756671264831758421),(182,106114214731872),(184,441397847418920998),(188,4021840617514879008812),(203,1013428676568883353),(204,125907034849437),(207,8560081978854747472005),(208,125907236135081),(218,123706400809113),(219,127558718357668),(222,15369535657),(226,5111617868380148723608021543608405),(228,140202497507428),(244,1967621539725149485282229961768966),(245,631424986976067838521608888492),(247,9408974510606949810345),(256,117110941753497),(257,85771571437601),(258,1013430876934627488),(267,106113677393948),(268,869298644213637287),(281,140202632208556),(282,1436703261813415940),(285,1067459227310989472),(286,1148557008570138820),(287,13825794191),(294,1648378493358686257),(299,123709957603481),(312,9408979010356273135795),(315,3689713644246086500356),(316,292766964148076561),(319,12617850980),(320,106115355779241),(323,3689691126247949672454),(325,7674633752568625479820),(326,1044941228033253512),(329,1787959290313760772),(340,140204712665257),(341,1842004137056034834),(348,1540260),(353,16980123808),(355,1148557008100131004),(356,869298094457823392),(357,14905261980171605827628),(365,104465886920854),(369,11611119749),(375,1819488887698251794),(376,122106119759861839340838944),(377,119989097622984986554793988),(378,16980345025),(379,30226540096645993136242764),(396,90552450345192613883991604767838400219809758557913092),(397,5608238088206764597303),(399,1013416030843027613),(403,139100905914525),(407,9003056068991047401636),(409,139101979811997),(414,140204578439324),(425,5111479217583964265675242856964181),(427,106115690905654),(428,15952663001182005286527008519512702980),(430,140200686117036),(436,77078356160941473930887350),(444,727940178971584252433408524311),(462,564560505977892923889376862224),(485,8191327264457945718919),(489,1098999269653364935),(506,224306412503116),(513,53332622811168),(517,563003834994483255),(519,139102986404004),(520,8781713156154913759408),(522,130857454641328),(524,139101979844796),(535,9408974493560760926310),(537,563005484933021741),(538,1837529677708247086),(539,38387453479846891496267846),(540,71939646538214769784389806),(542,129757943029936),(563,1013430876934242449),(572,9261089781600605954142),(585,1031448024491663570),(586,120960776315076),(590,1148557008301654229),(599,999917878962077846),(602,123709488226454),(608,1121530463204942039),(612,16711868569),(622,6752310062980900307046),(629,623995532539951399431013286044),(630,1040450275608510614),(633,74357940935342691024781490),(639,9408852908469007302810),(641,140212287834427833788121549711947713363972),(645,48851137038881324065116173341024387078),(655,29017651170518961356374044),(657,307037240588872628475169177628),(673,139103053660317),(697,139653010940118),(699,1071984270166769830),(704,7932919676104843198518),(705,123616244115806033954414596),(707,140204511649982),(715,391843406030233604),(721,3763563682484472832006),(726,240188176236020702971228069913),(727,67102135258134805257912344),(733,3691774919721252293376388767563852),(739,1062977070777794724),(742,1071984270166614182),(754,77078245421935184387170482),(756,131404995559591),(759,495452590638030889),(761,563007134804648013),(778,16711983329),(796,76473561146694288360972484),(797,9335097462319832473764),(814,140204713099457),(832,135252682399894),(856,16711983319),(865,9076770979996205637767),(866,136905573720233),(867,136904298651801),(868,1139534415682609309),(869,16712007896),(870,192970331111500),(883,74357940935341590908985522),(885,92919001432097),(886,8486069795636009238556),(899,139104060407996),(901,4649011904371877314631),(915,140203706269886),(916,9408852905719624155286),(918,213856219611140),(919,14351814601070975533060),(920,216055242866692),(921,1992356458997280194564),(922,1148557009711014095),(923,864776896871931929),(924,213858904293420),(925,222652312633348),(926,9408839382822220644376),(927,224851335888900),(928,117108324352147),(931,3252489),(933,3350793),(934,131404458352762),(938,69826370846779),(939,106113677393944),(940,4021840605965778468868),(944,3252501),(947,3350805),(950,3252503),(952,3320765255823988736044),(953,3350807),(956,110016861721360227189096492),(958,3350811),(962,1099008066954502340),(964,3350817),(967,3252517),(970,3350821),(973,3252519),(976,3350823),(977,216057927548972),(978,1787960941527588882),(979,217707194990636),(980,1801471740409700370),(981,222105241501740),(982,224854020571180),(983,1416267481562991595131506756624639025998192695),(988,179776191578188),(990,1769946543018106898),(991,1819486138919182354),(992,213861052039244),(993,216060075294796),(994,220458121805900),(998,122106193546838133239447581),(1001,17114833069),(1006,3350847),(1007,16979992749),(1009,3219781),(1010,16376102963),(1011,3837377684775725842509),(1016,3252551),(1017,3285319),(1018,3318087),(1020,222657145061452),(1021,468430992672219143),(1022,217709342736460),(1023,218259904036963),(1029,102266461061265),(1030,3318097),(1031,140203236565158),(1035,12953534641),(1036,1108016365720871127),(1038,108312969494662),(1040,127557308907629),(1044,3318111),(1045,140203773345996),(1048,125352446599209),(1050,3252585),(1051,1031443076219535496),(1054,1148541615004664012),(1058,125909182619784),(1061,1099003665350721673),(1064,1031448024222597253),(1065,8560329705973257527462),(1066,8560329705973257527465),(1068,140202833862860),(1069,9335178535360200933549),(1158,1035953266741813289),(1168,463924093772251215),(1169,12617851013),(1170,69827377741886),(1171,51682885672982),(1172,779213455983091866),(1173,563009333223923780),(1174,69825297276990),(1175,10268852361),(1176,1148536666665402575),(1177,3837386676579804168214),(1178,69825297104947),(1179,140203706269907),(1180,8117549265122436989068),(1181,67624126308374),(1182,423386197889835033),(1183,1148557009039884501),(1184,9408839395470833500310),(1185,2023612),(1186,1098997070630109317),(1187,138003206545541),(1188,1139546511787262172),(1189,495453140528439366),(1190,119305065365528),(1191,119305065463832),(1192,1148557009576755388),(1193,106113677860960),(1194,123709958095064),(1195,140204712886460),(1196,140204712886465),(1197,1121531562716471449),(1198,140204712886445),(1199,119307280056404),(1200,16711876777),(1201,977386682524008512),(1202,139104933036248),(1203,572017632124526614),(1204,16712122612),(1205,9003024536647971258573),(1206,1148555358832697527),(1207,1144033612632408160),(1208,14563876960),(1209,1148557009576886460),(1210,120960776315090),(1211,1031448024155627655),(1212,977381184965869622),(1213,572024229194113079),(1214,8412724170455587283040),(1215,106113677860892),(1216,3689754181594427990020),(1217,2040024),(1218,102266259710117),(1219,3172948079714691497988),(1220,127005338443912),(1221,120960776315085),(1222,106115489931424),(1223,123709823385753),(1224,977366891314806812),(1225,1121530463204868279),(1226,139103590645948),(1227,140203773083820),(1228,16711950551),(1229,968374537145360519),(1230,136905573990583),(1231,16376103059),(1232,106115624304809),(1233,118210855846020),(1234,12617883817),(1235,1148547662922252463),(1236,139104999932097),(1237,9076901584935490994326),(1238,120960709206169),(1239,1148522370866495638),(1240,8560185559446818193543),(1242,139104999932061),(1243,9335151500565008490670),(1244,105007722922016),(1245,1139529467276443805),(1246,121510330744989),(1247,70126110225840184721735812),(1248,105015844151461),(1249,139102986543292),(1250,139101979771037),(1251,118761551667357),(1252,140204712886429),(1253,140204712829085),(1254,16980041885),(1255,855784546259771542),(1256,140200551833772),(1257,1031445275242627241),(1258,140204444647656),(1259,9297843613625530097688),(1260,1044941227764777096),(1262,88521223381088),(1263,69825498669118),(1264,1139541563179573456),(1265,9335065933273479381197),(1266,1148518522240155798),(1267,140203236507838),(1268,140204444647640),(1269,139104999973021),(1270,1144045712428294318),(1273,1139538263033618601),(1274,4685909891719199383574),(1275,118207768879236),(1276,972883632921452680),(1277,968374537145335958),(1278,100615582834820),(1279,106114214838408),(1280,9371635123209427206198),(1281,1139516820409262233),(1282,981903480318443677),(1283,968361891083763857),(1284,69827377725500),(1285,571992890495336480),(1286,571992890495352870),(1287,1044961022799683748),(1288,1044953875101622408),(1289,201766424133708),(1290,4095636601008770613294),(1291,572008834085085206),(1292,1148557009711120606),(1294,16980091054),(1295,110621398467688930677891135),(1297,572010484829143110),(1298,76473634987712128386293907),(1299,62871706505693199774892168),(1300,468429892288651341),(1301,75566940623001156505264311),(1302,20771662115917615945649282286008549382),(1303,604186074354943536038968729682),(1304,100617327853740),(1305,76473634987712128990462130),(1306,139104127500494),(1307,106115154313373),(1308,4685909894469454929945),(1309,130857454665901),(1310,9298230997419579539660),(1311,140204578291884),(1312,4685909891719534927897),(1313,130857454665777),(1314,114905475416096),(1315,69827377856604),(1316,16712122600),(1317,130300517498972),(1318,2140029502323630850052),(1319,218254266122244),(1320,106115489980583),(1321,106115490046112),(1322,9298230997419579277484),(1323,138001393885276),(1324,184665178586136593),(1325,74357940935341591244529842),(1326,201764276387884),(1327,563017029805252677),(1328,134153036554404),(1329,12013584516),(1330,1040433780048076967),(1331,32946549363266367393218604),(1332,1099004215777747117),(1333,137997098778716),(1334,4058752127206357917734),(1335,1148553160413692070),(1336,12953559214),(1337,12685000861),(1338,563000536661000252),(1339,139104933036201),(1340,864796144030826669),(1341,9335151507164830122148),(1342,16376021165),(1343,96114288695359378257608758),(1344,436900846605959197),(1345,436900847075696665),(1346,391858252256043033),(1347,1148552611127369911),(1348,609126650398519927660924878935),(1349,391859901523484697),(1350,122602056810528),(1351,57177356419077),(1352,1148557009711120574),(1353,6715317457704702353462),(1354,38387896237737305700835372),(1355,75318694191126),(1356,1121531563521933525),(1357,117112149426308),(1358,391851654179504153),(1359,62870636653085369849487502),(1360,7674624745369370738828),(1361,75566940623001156706558099),(1362,572010485164728352),(1364,139646366089276),(1365,4095636594410358423596),(1366,4095636596059961507884),(1367,4649007398023202455628),(1368,53199193175658590463164552),(1369,123706400833689),(1371,292766963879641105),(1372,9298257997024627933340),(1373,1013431975908450337),(1374,1098997070764351684),(1375,562985690770677785),(1376,136905708339413),(1377,136901815623844),(1378,16712122584),(1379,4058752127208035762198),(1380,106115624075409),(1381,819740899793092633),(1382,16712122597),(1383,1148518522240204950),(1384,139101174423712),(1385,106115691372716),(1386,117657945956485),(1387,9076811514592278274246),(1388,972895730301067411),(1389,968374535333134468),(1390,9408965501208202059959),(1391,17114341536),(1392,1819489987478298665),(1393,869278299422949400),(1394,1107994922022486151),(1395,38387490413869084560539692),(1397,1044958823105200264),(1398,2040033),(1399,8781695141208258961583),(1400,972869339471618183),(1401,9002983983357046759557),(1402,12953559217),(1403,1013430876934611104),(1404,1139534415280054432),(1405,1013428677844263072),(1406,609136019573621941037767655577),(1407,118757994471557),(1408,9076838540034976899143),(1409,105011884302430),(1410,9076667379610442653856),(1411,16846323900),(1412,16980345020),(1413,1139514065522671684),(1414,1040435979809603759),(1416,1148524020133937318),(1417,12617588869),(1418,4706053881015607109936734733910148),(1419,1148544913472413864),(1420,139105000005820),(1421,8302003195060381991048),(1422,9076843046387410083975),(1423,824251651280019591),(1424,134155653841060),(1425,15235252388),(1426,140204511650014),(1427,1859748),(1428,118211795779737),(1429,9408965512751396298927),(1430,16711983320),(1431,130857253478576),(1432,571992890025566240),(1433,127008962699430),(1434,1040432131183132807),(1435,12953510048),(1436,1144019871287713966),(1437,77078245228254011124416646),(1438,9298023808193663434908),(1439,15369388165),(1440,1108016912255041711),(1442,135252212572310),(1443,1139548706716352662),(1444,495453140528439334),(1445,127006345191574),(1446,9372054009106090352790),(1447,9408852906269715611798),(1448,117659959222405),(1449,140200014872726),(1450,544992186539229222),(1451,140200686051478),(1452,1148553160883183793),(1453,1013430876733063336),(1454,118761551364243),(1455,136901949841543),(1456,139103322169557),(1457,139101174472878),(1458,1148544911525994671),(1459,9076870068535266418886),(1460,9002984002601855557765),(1461,69827377872958),(1462,1148553159809417388),(1463,9298194926832661831741),(1464,136901949841558),(1465,16711606436),(1466,16712007863),(1467,118761551708356),(1469,2109620692289712716710386317246500),(1470,117109935120517),(1471,134152700895365),(1472,139100503220357),(1473,1013430876934693071),(1474,1148541614803321039),(1475,990910679572594820),(1477,1148544913740587177),(1478,1098999269653364805),(1479,9076843046387410460847),(1480,8412706192894945656989),(1481,4612172464368527310884),(1482,3136320334185749331972),(1483,140202632290487),(1484,31131979875570177766735876),(1485,1148557009710989502),(1486,752158315597078564),(1487,16376103099),(1488,9261373529272213880982),(1489,563007134804615245),(1491,140203236540631),(1492,4058752127206894788649),(1493,544992186538844167),(1495,4648863265240792809516),(1496,118210252169366),(1497,1148544913472413846),(1498,140203236450470),(1499,279253416822448153),(1500,103912372674652),(1501,292764215503298592),(1502,15089819488501457166344),(1503,15089819488502061203481),(1504,47832917008403),(1505,34088551653395),(1507,53332421550148),(1508,68725651152941),(1509,572010485097168925),(1510,572010485097603104),(1512,1148557008100319422),(1513,1148540514956067020),(1514,391851654649405465),(1516,134153036513317),(1517,1139544860908814523),(1518,4575067281746162974748),(1519,378317763069919236),(1520,1026918033095172228),(1521,58337607564899076342235230),(1522,16376103095),(1523,14765711573),(1524,563017030409265229),(1525,9408947493957323702462),(1526,3837386691973973729321),(1527,1139532216055480524),(1528,3763500621640436334596),(1529,222653050986502),(1530,69822679752751),(1531,247725470047715335),(1532,1148555359436914878),(1534,468430992873758767),(1535,140204712902839),(1536,1148557009106772159),(1537,106113677893648),(1538,103908211408928),(1539,972895723387936791),(1540,563003285440167968),(1542,2361457992901016780828),(1543,14905261979072094126109),(1544,2140065534968940511236),(1545,9408974506756511072358),(1546,175375997321260),(1547,4648867771589467684908),(1548,4648867771589669011500),(1549,15053115190025522962517),(1550,314465183056012789434441646124),(1551,68725651284027),(1552,68725651234845),(1553,9408965508355497582782),(1554,118761551708293),(1555,118209782145156),(1556,69827176046639),(1557,1139544861982556286),(1558,69825296998447),(1559,549493036112388155),(1561,405368501919383568),(1562,10469679129),(1563,418881499824365574),(1564,864776896066879513),(1565,127008023158934),(1566,50583642480708),(1567,119861197504711),(1568,122604070346814),(1571,9335043396576127787076),(1572,468430992873914404),(1573,167679415926828),(1574,2361444477154332344336),(1577,117110941868189),(1579,127008492937429),(1581,4095636594411230838790),(1582,34088820334614),(1584,486445941273698340),(1585,2324532975707915386898),(1586,463926292258414633),(1587,140203236368560),(1588,140203236368577),(1589,3837386676580274069545),(1590,572024229395554366),(1591,12953436324),(1593,999917878961037335),(1594,30239858483222),(1596,247725470584791078),(1597,8560329700476840444040),(1598,807173781578177826368549961734),(1599,1786065),(1600,8486529173794392449040),(1601,139103590383803),(1602,572025878461554743),(1603,1139516820879155369),(1604,3837386691975785865248),(1605,1108012515215138985),(1606,106115556671516),(1607,16980123831),(1608,139104999653550),(1609,121502545199136),(1610,1824027674583752780),(1611,1783495277937418316),(1612,105007051849766),(1614,1148545463832150192),(1615,486445941273698372),(1616,139103590645886),(1617,27203708975711765798461486),(1618,1837521980522930254),(1619,184724061036560),(1621,34088820334630),(1623,572024777003687974),(1624,307037240588845604125068541956),(1627,16980222109),(1628,563003286044188704),(1629,563003284902903825),(1630,436895898266763281),(1631,563003286044024861),(1632,436899746759057433),(1633,16846323876),(1634,9076798001593969074199),(1635,9297978721614351212598),(1636,604183654879761112831909666970),(1637,14430150789),(1638,8560262142083711697029),(1639,68726725247067),(1640,1040453574210543766),(1641,609136625549358428175966994566),(1642,1044953874094497927),(1643,1044953874766020741),(1644,70126110225840185393381574),(1645,3837386668332997222436),(1646,2040023),(1647,999917878961954951),(1648,8523395679932774531204),(1649,69827377872990),(1650,9408974512256620175567),(1651,1148555360443285679),(1652,140204712829133),(1653,117109935161501),(1654,14631403599),(1655,4021863141561068068946),(1656,31435871794158843363450912),(1657,1468220762757849127),(1658,4021840609817492029444),(1659,490947340065611837),(1660,68726255427661),(1662,468430992672694351),(1663,1148557009711014109),(1664,15053115173532311601228),(1665,9076653868811560542377),(1666,130300517253180),(1667,1148538315999994054),(1668,1315111017260556292),(1669,123709890928846),(1670,119859250946199),(1671,4021840609816753848364),(1672,2040021),(1673,436900846606229533),(1674,571992890830938144),(1675,1035950524204638342),(1676,140200686117024),(1677,1148557009173799084),(1678,76473782561643824523026564),(1679,1139547610023387289),(1680,140204712960220),(1681,139105000005852),(1682,140203236270257),(1683,123709689569486),(1684,1044961021591658672),(1685,9076770962401871995015),(1686,74357129233564152391721113),(1687,972865490711093381),(1688,139104932790487),(1690,118757994471559),(1692,3689691126247949647876),(1693,1026937825311129732),(1694,1098999270056042692),(1695,14295728306),(1696,1099005867797004461),(1697,9003074085041173471396),(1698,9076770979996407218326),(1699,1139548161054613661),(1700,74357424264358147099312296),(1701,9408979022452310376605),(1702,1148557007496159389),(1703,1842020078028251140),(1704,1148539963052540076),(1705,106115624304815),(1706,1099002018902237397),(1707,1035925232349929606),(1708,69520245214845237038596230),(1709,129757943177392),(1710,125906363719837),(1711,563003285842878496),(1712,563000535318634528),(1714,140202833797280),(1716,8302034753247350628505),(1717,436899746758762521),(1718,134153640575110),(1719,4685909891720541642781),(1720,140202632265903),(1721,1013430876733325465),(1722,123709958095063),(1723,120960776315013),(1724,1013431976714305681),(1725,125909182128261),(1726,9076870068535266394319),(1727,1148545463832297679),(1729,1071984270166999255),(1730,123709689569484),(1731,140202833731774),(1732,8523368657784919343254),(1733,118208842637462),(1734,125908578640082),(1735,8560329705424709935237),(1736,140204712927389),(1737,1139534415280120018),(1738,8302034751047723122833),(1739,1098997070630109389),(1740,436884902143926289),(1741,16711647410),(1742,1076417492459208774),(1743,572025878327336989),(1744,8302034753246813757597),(1745,9076798002144061571207),(1746,1071984268623028369),(1747,4686035998007800373303),(1748,88517196365916),(1749,121506840191070),(1750,125908578640019),(1752,139101174309024),(1753,15369388201),(1754,1062977069368352943),(1755,125908847075481),(1756,118207835979923),(1757,118207836004499),(1758,70126183859670450447646854),(1759,1098999269854716051),(1760,1071986467646464175),(1761,571992890830938160),(1762,140201759989950),(1763,1071984270166909094),(1764,571992890495352854),(1765,127008022667411),(1766,9003038047444504092822),(1768,140204712960157),(1769,140203303493808),(1770,2597141),(1771,6936696433977169420421),(1772,1062977069301235887),(1773,8560329700476370673800),(1774,436884902144081949),(1775,65289927291495658212761735),(1778,9076798003793396162710),(1779,972865490711134343),(1781,7932955736241568268438),(1782,1648386740299874343),(1783,1040432131183288470),(1784,14295646372),(1785,972885831676248197),(1786,1144037465621381325),(1787,15369429161),(1788,972870438983245974),(1790,30829748465705265861550086),(1792,7969952820925654245509),(1793,71637415128356456358346950),(1794,423386197419933718),(1795,1013422626637562001),(1796,125906699378857),(1797,1040435979809603750),(1798,47834460635158),(1799,72241878047170970334658756),(1800,9408911461862038323398),(1802,1148545463832068262),(1803,38386715538020300621275180),(1804,139100905013276),(1806,79171347292193),(1807,83569393803297),(1808,563003285440069692),(1809,15101280465),(1810,9335178535359059845294),(1811,117108727029896),(1812,87971199107217),(1813,8302034750497363517593),(1815,563000534983090213),(1816,391858251249369095),(1817,1468229559052197894),(1818,140204444647649),(1819,9076667379610442653865),(1820,121504558719036),(1821,7859258839086102732925),(1823,9408852905718818726041),(1824,562985691710201881),(1825,117112082473093),(1826,140203236565207),(1827,1148557009576632508),(1828,16376291492),(1829,1139538264443338925),(1830,140204712976574),(1831,1044931882184417446),(1832,136905708437673),(1833,631423777755100336306609701014),(1834,1824013929413140486),(1835,572025879535558743),(1838,125907034923177),(1839,122606351818844),(1840,125908847075538),(1841,123709353894045),(1842,1107989974488637606),(1843,3837386668332997222408),(1844,92919471218838),(1845,9408979023550479843517),(1846,1013431975707672733),(1847,572011034853392434),(1848,123709823819936),(1849,4685909891720273322016),(1850,1148557008704037036),(1851,1139538264174731440),(1852,1040449725516685462),(1853,1013431976445812881),(1854,140204713124056),(1855,125908376821907),(1856,17114800360),(1857,544996034964398118),(1858,544994935452770340),(1859,123709823836367),(1860,16980287645),(1861,1148552610657870031),(1864,3837386660635610390535),(1865,423386199433338905),(1866,16980336797),(1867,2990417),(1868,139103053717710),(1869,47833453633555),(1870,88255422205017766615908356),(1871,33539064520742),(1872,3837386668333064380454),(1873,77078245471472032650027186),(1874,77078356151936474907336882),(1875,16980345005),(1876,139103322218702),(1877,123709958095061),(1878,1148541614467260561),(1879,423386199231766547),(1880,9371702663459204046949),(1881,255042852133805447216663412740),(1882,572025878461669447),(1883,4649011904371877331020),(1884,9408839397120100843670),(1886,47832447107091),(1887,563017029335531597),(1890,1747451633954234372),(1891,972895727750684819),(1892,423386197419933721),(1894,139644487065687),(1895,139652338819167),(1896,138546988695614),(1897,563017029805154349),(1898,1044931881915957401),(1899,292766964148019217),(1900,999917878961823879),(1901,999917878961578119),(1902,1040455223679320279),(1903,69826371084375),(1904,572017629976780822),(1906,38386900045993434027507756),(1907,124809335447748),(1908,1008928926910300366),(1909,8486529194685113376822),(1911,572017632325853246),(1912,139104194724045),(1914,14905261978522136944672),(1915,1098981674178388102),(1916,4058752127205888016406),(1917,999917878961954963),(1918,1139538264443191472),(1919,626471413061271037147977580700),(1921,71939646596761015184359593),(1922,126113985249460228),(1923,1783478785128718412),(1924,9408695262137929769110),(1925,77078245480485829779841196),(1926,1067465272343003277),(1927,120960574496901),(1928,9371909829592087273534),(1930,118761551593651),(1931,972894630118162585),(1932,3763541157889266212870),(1934,4685972946511357853718),(1935,8412674679792853123225),(1936,8302025743848535761041),(1937,1148555359906750654),(1938,1071984270166507591),(1939,3763487110841554223108),(1940,3210048751038498021398),(1942,972895727280873608),(1943,4685909891719199383577),(1944,7969700589106730508424),(1946,572008833883758630),(1947,121501739794500),(1948,135252682399910),(1949,38387232159450402621153321),(1951,468429893160902701),(1952,8560257638483614703761),(1953,436884902143983641),(1954,38387232159441056772317225),(1955,3173191300482848571396),(1957,25993934493259411985842180),(1958,3763487110844976873478),(1959,68726725238869),(1961,16577429668),(1962,1004372540053184550),(1963,69827377856572),(1964,572017632124346423),(1965,2576175538225075449395465706487852),(1966,50583374045252),(1967,88255422209552704338198532),(1968,68725584339012),(1970,48851583274180361919220573648344784919),(1971,3837377684775725506565),(1973,4464575992130506661895),(1974,119990389043703778071986194),(1975,143617668984422448746939432964),(1976,68726725271643),(1977,423386199433158681),(1979,563003286043729945),(1981,391843405828792327),(1982,1819524072808636460),(1983,69825297096763),(1984,563017029469773901),(1985,91813382119446),(1986,1013428676703101081),(1987,554003234286264358),(1989,240189082819664412155060797484),(1990,14647106637931078631428),(1991,468430992672546863),(1992,9335115478367811158180),(2000,468412297619251205),(2001,35738289045533),(2005,463918595878076423),(2007,52232909922372),(2009,14905261975223333683218),(2010,563017030409134125),(2012,14610258207224705490976),(2013,572025877991931983),(2016,12839492374438441771036),(2019,51131653275677),(2021,68725584339004),(2023,5132053815797784654234914101256263),(2025,572024230267854903),(2026,98530332310453589293457414),(2028,9334872225705158426652),(2030,117270416639039205540323372),(2031,123709890871453),(2032,16577470621),(2036,1000293637481139055464473378866),(2037,1837538475210555468),(2039,6198790622437203173461),(2041,16980345006),(2043,1040455223477846212),(2044,77077211823232327721869353),(2046,8412706184648608448669),(2047,8412706195643724701849),(2048,139104999415901),(2049,6612379995671306050116424070217734),(2050,139103590547632),(2051,1148541615004565708),(2052,14646958002100945174534),(2057,68726725025851),(2064,1148557007965159452),(2065,4095636601008636354566),(2066,74357498236005667501957255),(2067,9076667379610442629270),(2068,140203236565190),(2069,57177826205701),(2070,9408978988359597080604),(2071,140200014823574),(2074,140204712886300),(2076,140203236311206),(2079,9408979009254075891736),(2080,1031448023015129241),(2085,9335079443514820132892),(2088,1139516818797805592),(2091,9408695262138332397718),(2092,1783494178157273166),(2093,139103590449316),(2098,243207575561093124),(2100,14610114074992253001772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753631 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43c1b9837704b1 0x191401e8033006e 0x38c42487a7094e 0x16ac33b8c110f4a) (w 0x123400d8c1f024a 0x32c76986f708de 0xb147f785af115a 0x1bdc18382bd0d52)) (q (w 0x6d44554093855a 0xc4c049816b1112 0xfcc2748f710dee 0x7141a9854d004e) (w 0x3e12013c8b3000e 0x37b45aa409389ae 0x153c2d641259296 0x1f9471841c58aa6))) (q (q (w 0x1f9433b42599e4e 0x225419c82590b42 0x222212cc6a508de 0x3adc274825913d6) (w 0x1b748168a850856 0x32c06880d3004e 0x714237848d0736 0x96645a800710e2)) (q (w 0xd4e309862d0b8d 0x21fc0d2848d0732 0x9647f7802708de 0xcbe30b832e8913) (w 0x412a274c1a50672 0x9c2a69021047a 0x12341cc80d1038a 0x227a0e2c46f000e)))) (q (q (q (w 0x714352891309d2 0x122424680d10732 0x3fbc013846f04b2 0x9665ff8886838b) (w 0x273453e8d51113d 0x714156825901a2 0x71601386a50a9a 0x129c28583411fd1)) (q (w 0x165c00280bb1782 0x2dec1c1425981ae 0xaf415f8307031e 0x38c41518673054a) (w 0x58406682f303d2 0x1a94374800304b2 0x154c3fc801b004e 0x3c1c3cd87610a9e))) (q (q (w 0x11bc003848d0736 0x7a645181c5020a 0x23140138dd11115 0x260212cc003117e) (w 0xbce0b0858d0802 0x6c2a7855304b2 0x7a4003846f091a 0xe640de88ce84b3)) (q (w 0x5a40de839c8913 0xe644c084010b1a 0x6c2cb84a70766 0x1224179846f091a) (w 0x123400d81e904b2 0x1c23785530a9e 0x16441f241e9838a 0x25c44aa807d1566))))) (q (q (q (q (w 0x373212cc3b31156 0x36c352897104e2 0xdbc2378259094e 0x1c2a688b50b52) (w 0x5ac1cc81e9004e 0x135c0cb41e9838a 0x11bc0f4848c832f 0x1a9413882be83d3)) (q (w 0x22d41b788ad034a 0x1c0f4854d02d6 0x1ae40f54007804e 0x29f450e8ecf0dba) (w 0x1a942a6849f057a 0x29f46a841e9855a 0xab43528003118a 0x37dc4b78dcc83d7))) (q (q (w 0x2e045ff8a01055a 0x1c16281e903d6 0x9c2a686a5038a 0x9e31f8726800f) (w 0x21820e2c9dd1111 0x356a0f4c88902e6 0x34c2c141eb8c3a 0x25644e4888e84b3)) (q (w 0x140481a88b285e7 0xe7600385110a1e 0x1464270846f0b75 0x1a244c8b3000e) (w 0x3ada274c6dd2002 0x13a4444851b0636 0x122400384e11146 0xbcc459431b873a)))) (q (q (q (w 0x230c559890885e7 0x3adc28c90350913 0x1c27085010006 0x13a618d839d038a) (w 0x5aa285ce691179 0xc28585839566 0x10ac70680db038a 0x13a618d839d09d2)) (q (w 0x1ad4457894b0391 0x1a944a8832506d2 0x22ac2c181831166 0x146c75b842b0862) (w 0x14042a684e90a3a 0xc6c1ce800709c2 0xa7430e820e8393 0xda6185837c8637))) (q (q (w 0x3ff2274c39d1155 0x5dc6a8850b9aba 0xab40018fef1116 0x6c42f188ae8a37) (w 0x383406d82e11bde 0x138475b842b0862 0xab435c80070a32 0x1c280851d0a36)) (q (w 0x2744681451b8a9a 0xe7428d81c88b07 0x29cc4d2439d89d2 0x2792274c36713a2) (w 0x4cc459451b83a2 0x1f426b811c8267 0x14041ce81328b23 0x1e0e4854d000e)))))) (q (q (q (q (q (w 0x4ce14282910441 0x72635481a514c1 0x351a003c0071169 0x2b8c43b439d8d1e) (w 0xec7b987328b5b 0x123425185890036 0x16be23789270172 0x1444287850105e5)) (q (w 0x40fc44242f38b5e 0x162c2128ca48b77 0x128c2dd816704b2 0x1404287851105e6) (w 0x966003846f0b5e 0x964179ce9310e1 0x11043904259800e 0x16222d7c3cf087e))) (q (q (w 0x110c2b845bb8dd6 0x3c222ebcb9b1522 0x36c2dd45e393a2 0x25fc73445bb924e) (w 0x16ec288892701b6 0x1916003825902d6 0x1c0c33482611439 0x1a94319845d1de2)) (q (w 0x4cc32986648db7 0x1c0c2098325143a 0x1a9436e86330e02 0x191632288a48dd7) (w 0x1ae4377c4e90d01 0x143c4e488b28de3 0x1c08281370a02 0x144444482590c8a)))) (q (q (q (w 0x9640828645026e 0x143c4594137800e 0x191651d89d084b3 0x21d237ccdf71205) (w 0x1bc444447139596 0x249c06d86f19146 0xdfe5fe837e8e93 0x3fbc3a480d120c9)) (q (w 0x123400d84a30076 0x1d26003892708de 0x36c7f7851d0de1 0x257445946f1924e) (w 0x36c37888a30bc6 0x1d242808fef124e 0x178e00382f3000e 0x26e228dc2ad0a35))) (q (q (w 0x187433346f184da 0x1644450474988ca 0xc455892701b6 0x1e00381370bc6) (w 0x182c32582910cc1 0x1e00388b4826f 0x227a2f1c0d1113d 0x37ba3a7c0d1139a)) (q (w 0x93c0e34751855a 0x1d6e82888848ea7 0x10941fa475f90ee 0x162c5e684031a9e) (w 0x1d8e2aa810701a6 0x288c2aa892710e2 0xc5a3b2c46f000e 0xe8431285ab185e))))) (q (q (q (q (w 0x1b442468a471412 0x409c061800e8ed3 0x53c15c8943033a 0x2224156832b1246) (w 0xb445187690a02 0x1ff43e787e1149e 0x156423787f90f82 0x34c0658f810ab6)) (q (w 0x1b4443880d1042e 0x1da6003876502d6 0x22923b5cd4f1835 0xcac13f47698ed2) (w 0x9fc6d9889684ff 0xa8c33982d50f5e 0x34c39f8e31007a 0x3940688a850196))) (q (q (w 0x306c0b5846f10e2 0x1b447c0855b0ed2 0x36cc46f427f800e 0xa8c33982d50f5e) (w 0x34c39f8e31007a 0x21dc0728a850196 0x11bc3b48c1b04fe 0x1b447c0855b02d6)) (q (w 0x1b24459427f800e 0x2272151c54d1156 0xa8e10b82a30586 0x34444287570585) (w 0xe7415e42a38546 0x1a9470c888f073b 0x237443b88e501a2 0x36c444242a38546)))) (q (q (q (w 0x1d9413f82a28d93 0x1f5c82c8a7e84ff 0x2e443880d3149e 0x1c5c21689270076) (w 0x11bc00384a30da2 0x85c04042a385e6 0x1b22040c75f01a2 0xa8c0408e930eae)) (q (w 0x22940b5827f0eca 0x1c2aa816c8103 0x185c140821082db 0x22aa13fc1a51cba) (w 0x5aa151c0070aaa 0x5b6452808102da 0x254c2dd851112fd 0xbce0b6808102d6))) (q (q (w 0xbcc49380db1cd1 0x22940b5808102da 0x5b635e8b448103 0xbce0e387a10869) (w 0xb542ed8251007a 0x156c23784a71dc2 0x10d60018007068e 0x10b42ed825105e5)) (q (w 0xc1a3871d1e6a 0x249c23784a30076 0x34c39f42f3800e 0x2ec3df45bb8196) (w 0x307c52385ab0cee 0x1b4400d848b1302 0x6468446c98ff2 0x22042d085b90b6a))))))) (q (q (q (q (q (q (w 0x1d342bb475f90fe 0x1af40e9860d05ba 0xecc2dd83b7115e 0x11bc2538c1b0da2) (w 0x228c15680071146 0xcba306c16b10e2 0xe641cd88cf034a 0x1d3619c8b0a865f)) (q (w 0x1d9648b89cd1131 0x273444b47698ea2 0x2734444476f9222 0x228c43888b301a2) (w 0x16ec60d460d8c1a 0x23523bac0e3000e 0x6940a34777988e 0x23543bb8147919e))) (q (q (w 0x14ec19c83f5065e 0x21d438980d10b76 0x38c3ba88d50d4a 0x156c2ac816b10ea) (w 0xa8e30682a3000e 0x306c36487950ebd 0x156c2ac800308de 0x1c36880811f02)) (q (w 0xcbc069876a865f 0x36c3a88df7000e 0xcbe0b582a30c1a 0x19dc1be82eb0f79) (w 0x16843cc87150e1e 0x1dbc3b28f651296 0xc237810701a2 0xcbc43880df0942)))) (q (q (q (w 0x36c1518df70ea2 0x1c0b580810c1a 0xcbe07288708547 0xa8e1518081086a) (w 0x1b447c0846f0d91 0x1b2655988cc8c1b 0x31f237ccab30df1 0xeea387c0050176)) (q (w 0x35c00080191892 0x41436486f90e1e 0x1f0c3f786d1094e 0x15540e285590ab6) (w 0x3ac00080d68df3 0x123428e86f90172 0x15640b5846f0c1a 0x1d9c3688f810ab6))) (q (q (w 0xa8c0828c1b0ee6 0x2412000c0070102 0x25c457f460d9566 0x18343a880f1001e) (w 0x1642306c1c5163e 0x228c5c088ab13fa 0x1c2aa80011166 0x39a2000c16b0546)) (q (w 0x240a37cc0d5038a 0xe641cd81bd0b22 0x165c1fa8c37091a 0x36c23786f90e7e) (w 0x2f040b5855501d2 0x40408435068e 0x1c2ac855b0546 0x7144c88df88003))))) (q (q (q (q (w 0x1db482c8a2c837b 0x1b4449280eb0692 0x11bc251803b017a 0x191a075c007124e) (w 0xed407542a384aa 0x1b243a6860d0912 0x6c06a81bd038a 0xec06d80030e66)) (q (w 0x2e4082846f0946 0x204000816b124e 0x55c8048fb8837b 0x36c05c81bd1cd2) (w 0x249c23784a30076 0x6f60b581050002 0xfd41cdc0d31a9d 0x1b447c080eb0a12))) (q (q (w 0x249c23780b9091a 0x128c671842d000e 0x16d2075c00708de 0xc642d09003007e) (w 0x30443b787f7076a 0x34c06885bb0eca 0xc6fb88710ea2 0x128c01d80db017a)) (q (w 0x249c23780b9091a 0x51c2d087e68007 0x400c7e085211e4e 0x16ec60887f7103e) (w 0x233446a80d301a2 0x5ac001846f10ea 0x6f4251803b017a 0x249c23780b9091a)))) (q (q (q (w 0x20400080eb000e 0x21bc4e688848007 0xc6b7876310ea 0x4251892701d6) (w 0x6f4003808108de 0x2e42458a2c8007 0x2f436889250692 0x249c23784a30076)) (q (w 0x5a01fc0070102 0x1dbc1da85a11cde 0x5e2378df70ed2 0x1c4c35283390739) (w 0x34400b88cd11aa 0x122c01d80db20ca 0x249c23784a30036 0x30448328a39000e))) (q (q (w 0x5ac05c801b0916 0x11bc251803b017a 0x6f40038081124e 0xe0008003007e) (w 0x1e19f89cf1439 0x20400082f30005 0xe7be8b6a8003 0x5e38c824d06f5)) (q (w 0xfe11782270149 0x2582040c17d146d 0x136408d40a589aa 0x8e44e840eb82ee) (w 0x51e35c82dd040e 0x5ae44f80d1110d 0x21c20dec0011161 0x34443e422f986a)))))) (q (q (q (q (q (w 0x1d8c25142f3912a 0xf9218cc46f124e 0x2d321cec45b074e 0x10d61568a7d204e) (w 0x3032244c1a313f9 0x148612a848b8462 0x2a922c8ce3714e1 0x191e0b3860d8a1e)) (q (w 0x1b160de869f0d89 0x1b2615e8a1d1571 0xc6a2c8c2ad0b21 0x1554493431b80f6) (w 0x1c3e32785ec8df3 0x1cce14281cd041d 0xe614d80390e4d 0xa1439fc6550cc9))) (q (q (w 0x17123a6ca1d0dfe 0x8823afc62d0c26 0x18744d8463b8c76 0x15e23b1c07d0126) (w 0x164c1d8843f07f2 0x1da60cb809308ca 0x65c3b485370761 0x65c37583b08ed3)) (q (w 0x3824591863a8ed7 0x834108825b143a 0x18ee0d2807d0c2e 0x39423bac4d912c1) (w 0x29cc15c47778d5a 0x1dfe34482be8ef7 0x16e62dc85a1115d 0x187c3c0c4db0d95)))) (q (q (q (w 0x1c6431f85ec8f07 0x1e0e3c181bc8f0f 0x1be23c6c61b1491 0xf4793479181ca) (w 0x1e5e16a8a850f2b 0xa323cccaed0379 0x258452a866707c2 0x18fc64288770536)) (q (w 0x6f430f85551cae 0x21f444286c510ea 0x221a1f0c7990f06 0x6f434f83e10eee) (w 0x250c53b43e18f06 0x35bc437879d8672 0x1c146d5898c8f43 0x21dc1968a490d06))) (q (q (w 0x187c34f85550f42 0x1e8474088868f43 0x187c3c1887d07c2 0x1c4a1f0c799037a) (w 0x191c4638a491fc2 0x322a323c8d5119a 0x26123d0c98907b2 0x1ebe15e82b9055e)) (q (w 0x1be445547b194e6 0x1e0c362864701ca 0xf843cc81bd0c3e 0x1ece1d98a848c8f) (w 0x191c34f87771169 0x1e741794647837a 0x1e443ce87128eef 0x250c52447778eee))))) (q (q (q (q (w 0x3a04068889f0672 0xf8432387770c3e 0x6f43c186c50f32 0x187e2aa892487c3) (w 0x1a7c15f86890f19 0xf861f081bd034a 0x1d32323c17b1af1 0x2d446f946c588ae)) (q (w 0x194c1428b2e8e9b 0x18bc1d285c68eef 0x83c13187268f07 0xc9450e81330ca6) (w 0x13c42a342c7858e 0x6947a94799883a 0x1ed676789268f3b 0x15da3ddc32d1285))) (q (q (w 0x353c1fa47bd8c7e 0x1f260b484508f8f 0x249c169842b0f29 0x3a3cac46f094e) (w 0x96c0f147cf95ca 0x146428487708fa3 0x1f961278c188fc3 0x55c65c47e785a6)) (q (w 0x1fb622e86688fd3 0x200602a83b307cd 0x1ef2401c3b71d65 0x18d411047bd8766) (w 0xb2e1a082ca900b 0x1a84691868b0ebd 0x204e4e885d69023 0xe3a40ac70f0441)))) (q (q (q (w 0x206e14d863515a6 0x3eaa40fc4db1305 0x1a2c58c482381d2 0x209e34c8968904b) (w 0x110c5cd482f8d66 0x2962419c6dd0e46 0x1eec413483982ca 0xb745288d488f77)) (q (w 0x210627883fc907f 0x346a3ddc7bb1149 0xcee193833b0ca6 0x228a42bc64d0aed) (w 0x193433348679d26 0x252e3dd88b090d7 0x3bfa3ddc7bb0379 0x18b435085c3074a))) (q (q (w 0x2586039811692bb 0x192c7268c010cc1 0x16944ae49699a4a 0xeb40d685c892bb) (w 0xe9421e83fc92df 0x10f62e186df102e 0x261645e85ff1205 0x264645685ff1141)) (q (w 0x280c0c1895d1309 0x29ea4aec5f7072e 0x74c76a49858d42 0x320c345843c934b) (w 0x10f631686a11632 0x25a44d8ceb11225 0x244a4d9c5f7087a 0x193c2ff86610c5a)))))))) (q (q (q (q (q (q (q (w 0x205c4b48b63118a 0x27264d983210bee 0x25a62fb89691169 0xc845b18817134d) (w 0x17dc486862d1632 0x17fc43f49a78dba 0x276e2fb8873087a 0x25724eec42d1e99)) (q (w 0x55c40b8501154a 0x1a941618b9f1612 0x252c3dd89db090e 0x140417a495d865a) (w 0x149c4d442f5954a 0x193c11083fd0dc2 0x39dc3a489f30c9a 0x55c17a887d08ca))) (q (q (w 0xdb217ac29b131a 0x269403e8989173e 0x17dc352838f05ea 0x257414d870d0f76) (w 0x230217ac8af065a 0x27244aec919134e 0x1e663cc8972934b 0x26944b482a91231)) (q (w 0xbd64a587bb05ea 0x2e406a803b17e1 0x11bc51189270b0a 0x22fa3ddc5110aaa) (w 0x10f44564969887a 0x44d3c5f7134b 0xbd44a580010bf2 0x1a2c51742f5865a)))) (q (q (q (w 0x18b44ca8b190a02 0x184421e49c98d42 0x276e6438ad2887b 0x269a4f2c4652009) (w 0x269e19680010bfe 0x356c45549ef9142 0xa6c2fb88a31036 0xc644f780011d26)) (q (w 0x1c3c3a489049037 0xabc1108a5104d6 0xae415e819d0d26 0xa6c1c786a51286) (w 0x27c607288a293df 0x25a44d985f912b9 0xd5c1c7495d8bee 0x244a4d9c29b1d26))) (q (q (w 0x26cc4ae4a03887a 0x206e4d3881b0002 0x15542fb89ef1141 0x17dc4d280010bf2) (w 0x26ce40d89a70002 0x17dc1548ecd13dd 0x42fc895d0002 0x25a62fb896892bb)) (q (w 0x25744b482a91405 0x269c40d89b30002 0x1d2217ac2f51296 0x2334468881b8c9e) (w 0xbd619682f49297 0x22924aecc83102d 0xefc42b42f585ea 0x4de31a813690af))))) (q (q (q (q (w 0x21aa31cc3a50c71 0x8e4330486b88aa 0x19346be49698c6a 0x26ce12d8660934f) (w 0x31824f7c45507f9 0x195432f4a038bf6 0x26ce13389b29437 0x274432888410e49)) (q (w 0x1c1431a86331a36 0x210635c86dd12e6 0x2252030c16900c1 0x14bc3844a2182b2) (w 0x6c43de452f8dbe 0x1b845c782208f7b 0x180c6a14a2d8d16 0x28de225858a945f))) (q (q (w 0x2bba52cc059021d 0x13ec0974a7b8cb2 0x29fe20f8f0c89f7 0x3ae2553c4bf1db9) (w 0xab45be4ab58ada 0x206635d88189597 0x1e0a574c2ad167d 0x182442b47838c22)) (q (w 0x2bbe25e8f2c90af 0x25ba3afc6a10ebd 0x1af45c7496f8d52 0x269e30489a69613) (w 0x3c2a585c5fd1ccd 0x1aac1e94b0f8d72 0x9c6156827087a7 0x11e258fc1c11d41)))) (q (q (q (w 0x135c3b444798d1e 0x1a9419c899e8ed3 0xa1e01982869687 0x39f20f7c63b03dd) (w 0xe941fe4b7989b6 0x2e26130822096fb 0x1e0630c878110e1 0x1c1438386e11009)) (q (w 0x115432a8666900b 0x2e961e083e6971f 0x65a5d6c06907d5 0x1da23b5c76b0e9a) (w 0x1daa3a6c1970e9a 0x59c437476b8c76 0x165c37c4bc582c2 0xc662aa83188df3))) (q (q (w 0x227a54bca9707cd 0x344069888d0df2 0x2f3e6b7886e8df3 0x21bc5ebc1611a29) (w 0x1c4c17986f9110e 0x209c4a183070672 0x22c440f882f05ea 0x18645ba88a28df3)) (q (w 0x1ab44158a18904f 0x3a5465b89270a9a 0x1be4413832f045e 0x1a941928b9e865f) (w 0x1be45bc832e904f 0x1c9a37cc8b1065f 0x19842a3825d09e2 0x348c31686110db6)))))) (q (q (q (q (q (w 0x2c6450e86531ba2 0x9040a945478dba 0x3a54383840f0dc2 0x54e29d89eb0672) (w 0x29f408e8b51035d 0x2594344884b057e 0x8bc34c84d91a3e 0x54e37c8153093e)) (q (w 0x22c40a986150df1 0x34c072879682a7 0x235a207cbc108de 0xcba30ac8870e9e) (w 0x2262052c153014a 0xcbe440815381a2 0x83a052c0a51161 0xc9450e81330396))) (q (q (w 0x1eba36dc6a517ca 0x1dac3a646e1943a 0x1d364c880008df3 0x17e4460474f814a) (w 0x24123b5c90d117e 0x22023cbc8bd0bfa 0x39d2415c8730bfa 0x17f448c484b8fa6)) (q (w 0x1ef438e48bd918a 0x22fe2aa8a231e6a 0x1a844d3863907f9 0x269c1fe46398b4a) (w 0x1c224b2c6830dbe 0x1c2631686a11e6e 0x119450e86530cbd 0x18b436e85471632)))) (q (q (q (w 0x1b3c4ee87088a8f 0x25ec07383390e3a 0x35bc4688899068e 0x15542528a230076) (w 0x22fa4bdc46f05ea 0x28b438449dd868e 0x170c1cc8e4b143a 0x2c2435e862d0d42)) (q (w 0x1a0c3874a2d8b4a 0x287428089b31a46 0x170c1cc89c9091a 0x11bc31686a10b4a) (w 0x1d3c05280010bee 0x2e401d82769367 0x153425284a30b0a 0x123400d8399047a))) (q (q (w 0x1e5c45e8d210a02 0x294000846f1366 0x3f3a13bc74f0b52 0xec4468f190672) (w 0x1eec5e3850d094a 0x17dc2aa8a2313ba 0x123428085cf0002 0x1eee05282f508de)) (q (w 0xce429789430c71 0x23341a38fc7112a 0x170c1cc848d0f76 0x1a842d28a2d04ee) (w 0x17dc17a874f0c5a 0x14be23780a50002 0x17dc2e186850869 0x1c343a7862d0d42))))) (q (q (q (q (w 0x1e5c2aa84a501b6 0x11bc13b80010a5e 0x17f44454639814a 0xe6438483390eca) (w 0x1d3c37484790c72 0x155425280db1ade 0x9dc000852f0f2e 0x11e6052846f05ea)) (q (w 0x17f42e88f59116d 0x1554511847912f6 0x11bc13b852f0f2e 0x1d3c05282f50002) (w 0x11946da89e484ef 0x18b413b89c9143a 0x42fb846f0e9e 0x156c2074277814a))) (q (q (w 0x4dc4e8440f9d26 0xecc70641379c9a 0x244c2fc891888f3 0x18e64be89048a5f) (w 0x18fc172833f0e39 0x36c2f885770d26 0x1af451184a50766 0x1404650474f8aaa)) (q (w 0x1d961cc846f091a 0xe0c1368a450cd1 0x17462e884a28f77 0x25ee1628b811401) (w 0xb143a881370c2a 0x110c27b83fc92fb 0x1f4c5ff86eb1a36 0x26ce2d3852f1d4a)))) (q (q (q (w 0x25f635282ad12fa 0x43c2a98f7b1e4d 0x59c74980e5150a 0x272623780cb01a6) (w 0x221c03e89890dc1 0x1a9448588d71392 0x417a827712fa 0x219a500c5cf014a)) (q (w 0x1b82516c8710a9a 0x1f44c446e18d4a 0x9dc51689898dc2 0x25f450086dd164a) (w 0x2806052800104ee 0x140428889b51111 0x17e469c49b58dba 0x163401989c90802))) (q (q (w 0x59c0728a85021e 0x123400d80010196 0x17e444049c988de 0x1dc1634a2d90fe) (w 0x16140b4854d1902 0x194c33384490b1a 0x272451686e1050a 0x14bc31c8eeb136a)) (q (w 0x42fb897d1402 0x9dc05282f506de 0x1b8423c8c8a92fb 0x9dc3a886bd01b6) (w 0x277418c887488f3 0x262400085f708de 0x26d605282f504ee 0xd1c207898910f9))))))) (q (q (q (q (q (q (w 0x173c23c89b5119a 0x262617a897d04ee 0x1dba4dac5f9112d 0x28b419780d10bf2) (w 0x27f40c58e688edf 0x273436d876f00ee 0xdbc2fb86e91702 0x44c4827705ea)) (q (w 0x174c45749dd814a 0x3bac1a38f351446 0x262431c855513ba 0xbd4000846f12fa) (w 0x1d941a9497d814a 0x1d9613b897d034a 0x1c4c1798791179d 0x37dc38483390eca))) (q (q (w 0x1d7c1a9868b0732 0x11bc4be863b034a 0x26ca1a9c27705ea 0x185231dc2ad0d4a) (w 0x4162863b026e 0x1d444bd8277014a 0x294000863b026e 0x2f6c110461584ee)) (q (w 0x1dba31dc6a5143a 0x43748479139a 0x2e043b44479814a 0x127c30a870d08f2) (w 0x11e61a98277090e 0x185631d82851035 0x193c78187b31295 0x173c2fb821f050a)))) (q (q (q (w 0x3a9c30a421f8c76 0x1a2c4e289648e13 0x5ae0b589eb0672 0x1b7459286eb10b1) (w 0xd1c207416b82d6 0x1bae17a853b0e26 0x11bc3758ea7043d 0x9dc0b585cf0af6)) (q (w 0xd4c05284790002 0x21ac1368fa2843f 0x14dc29d83fd10de 0x11944f986150a4e) (w 0x5ac10f8875068e 0xd4c13b80010bee 0x5ae052847905ea 0x14bc6c889b50dd9))) (q (q (w 0x140a10fc57b0dd2 0x249c706840f0ab2 0x32c069821f068e 0x28b477580e501a2) (w 0x29417a800102d6 0x29623c83530af6 0x11e405284d70df1 0xd4c13b8487093e)) (q (w 0x2c6436283fc814b 0x1d7c29385370d16 0xd4c05281a51022 0x25a442040a584ee) (w 0x5ae726864b13a2 0x1fe471984e30945 0x294453421f8fea 0x1b7442d893e84ef))))) (q (q (q (q (w 0x132c23342f58d46 0x16943028a0e86a7 0x11e623e849688cf 0x2a22271c25d0441) (w 0xcfc31f85770b9a 0x1d3c336892d0e2e 0x303a281c6bd0aaa 0x1b5c277453b8612)) (q (w 0x382a277c55908ea 0x18fc19f85f50d26 0x12a44b3892d0766 0x2f5230ac6bd094a) (w 0x394770863f1e4a 0x259a362c0e51f06 0x290470286eb8f7a 0x22fa376c55501ca))) (q (q (w 0x1e1a37cc555125a 0x1d3e341868b0d9e 0xdf2281c1d30a05 0x11b4252475f82ce) (w 0x1da60718a588ecb 0x27123b7c12907f9 0xfe42b847878676 0x11d425247b387ee)) (q (w 0x128a408c5590f7b 0x206e496871d1602 0x263a420c0e917ed 0x1a84517485b8a66) (w 0x1a1c3448f1e917f 0x25cc600838e9297 0x25a603e89fe92cb 0xff24bdc6710945)))) (q (q (q (w 0x6bc637497d9ba6 0x1a24182812b0016 0xa6c14488170bae 0x2c6424f896506ba) (w 0x15ec4b986350dba 0x353419689510a56 0x39441c412b8d46 0x86c10e836c9073)) (q (w 0xcc41ae8e6a92cb 0x262623e86968663 0x2a624d9c21b14f1 0x60c42d49dd8c32) (w 0x126e351849a90b7 0xc845b188170e7d 0x1cfe2b28b248643 0x311a4f5c4cb1b25))) (q (q (w 0x1a3419686a3171a 0x1a544f54a019352 0x2012522c53316b6 0x216445a480596c6) (w 0x14cc75581970746 0x221c67490068747 0xe8e2998eab0746 0xa143a486531169)) (q (w 0x29662998ea70c76 0x11e626584790af1 0x61a424c79b1091 0xa1414e89b7064e) (w 0x110c21f87490126 0x14cc3518e711d56 0x1e76196879c864f 0x2f54563833f004d)))))) (q (q (q (q (q (w 0x1534254402781ca 0xb0a013c0e5004e 0x3bd24dbca011b56 0x14542c64a018a76) (w 0x29e613783808a2b 0x1f32500cbbb1401 0x22223e6cbcb0ff2 0x55c5684a8982c2)) (q (w 0x22d409588a49533 0x17fc2aa89b68257 0x34ea4dbc8a1114a 0x26dc0954ac79e1e) (w 0x19224dbc8ab115a 0x2b4642385ef18ca 0x9d472687a3115e 0xdf41c1833f0682))) (q (q (w 0x255c7f98307048e 0x48c4574b01916a 0x14042c4854d164a 0x1b7444481611602) (w 0x2eb2091c8b51d12 0x48c4504b0189a2 0xab44c485d68247 0x169c36e86a30d72)) (q (w 0xbd4451884b13a2 0x1f4c40945d7893e 0x175c29588a30d72 0x26dc09188b5093e) (w 0x9442168c5a8247 0x24d41678a230bb6 0xd1c074892d0e3a 0x3b5a074c55513ea)))) (q (q (q (w 0x39cc6198771061e 0x2b1c12388730baf 0x162420185011fe6 0x222c0b08bcb0b16) (w 0x155405e88b71d12 0x212e74488889027 0x162c2018e730f9a 0x3a44098555017a)) (q (w 0x2234563886e8f9b 0x59c0b080ef1d12 0x26dc09180e90f9a 0x2f2c2eb40e9915a) (w 0x155405e858b0806 0x3a607488aa8247 0x21aa29dcbf30a75 0xd2453c45d78c12))) (q (q (w 0x1a341d4849a8f9b 0xc8474c449b9a46 0x18fc4ae86649027 0x204c58c86cf0e2e) (w 0x161422488a50c5a 0x4ac2aa849b0a02 0x194445a412b81d2 0x9b4224866507fa)) (q (w 0x58418383830b1a 0x14f4295862d01de 0x1a8c615849b0a02 0x2a242c440ef8c5a) (w 0x150428080ef0aaa 0x22ac074812b0936 0x21bc0af885c81d3 0x134403c83ec81df))))) (q (q (q (q (w 0xaf42688f148257 0x14f60dd8ef88937 0x3d0a2a0c4d11b19 0x48e0918349185a) (w 0x204e2aa8e730b15 0xc3e18782750705 0x24b4151c2a30e2d 0xec78c47178cda)) (q (w 0x1622435c4a3094a 0x2a5a4aec54f0a0e 0x3a2250c3b30942 0x26de10089898af6) (w 0x18747878733170d 0x26247f984d100fa 0x212a399c5890a02 0x1ccc4db88a502c2))) (q (q (w 0x212e0738f8c8e67 0x1eea4dbc2011149 0x348458c8501060e 0x1eee309862d0dba) (w 0xb1a4dbc9b71311 0x26241b7807d0c3a 0x3b3c4db87330a9a 0x2222163c733093e)) (q (w 0x21c4452815b1a9a 0x10942838cb08e67 0x162c2c484030952 0x3c1c22685148a0f) (w 0x1cc43a280630a0e 0x141e00880c9149e 0x38641548d4b111d 0x1ba40878f7b0a0e)))) (q (q (q (w 0x1ccc07281e50d46 0xb1c4c486e90b5a 0xb1c43845158e1a 0x79437485068e63) (w 0x2222399c10f1312 0x3dec39987459396 0x1cce39880e5021e 0x59c0b089cb10dd)) (q (w 0x145616385150e66 0x176c38b8849038d 0x79445a8967085a 0x12a401e84a51312) (w 0x1fd43cf41c781ca 0x381412781c68e67 0x1cc40728515127a 0x28720e3c5151d9a))) (q (q (w 0x1ae415683370b06 0x160e0e388a28a2b 0xcc283847717bd 0x43c25284a90022) (w 0x3cfc76b8ca68a0f 0x19dc3d28c631012 0x277c50f8ede8f3f 0xaa615488c68feb)) (q (w 0x202615685150579 0x1f1a154c6a30552 0x3a142da8c89003a 0x1d144ae88ad0b42) (w 0xaa43dd893f0c42 0x141c3988989038e 0x100c0f280a50dd2 0x1cc44c485890a02))))))))) (q (q (q (q (q (q (q (q (w 0x2014528831a803b 0x3a240c48c93065a 0x1a8c463832d131a 0x71c16389890af6) (w 0xcb44ed89a08553 0x16d64c488a50637 0x1e7c46742a98552 0x274c25183490baa)) (q (w 0x11d427289df1dbe 0x48c44685230672 0x71c46b8813017a 0x162428084030b16) (w 0x74154850701be 0x1ba4052898903ca 0x1c3af401d8e62 0x2d1c3824007860e))) (q (q (w 0x1a8c0038a61033a 0x141c28080db003a 0x29437482a90b12 0x1e398898903ca) (w 0x262435188090b05 0x1e24f80071d9e 0x246200ec51512a1 0x36c3a888990246)) (q (w 0x294374801d0a0e 0x16d42c4850103ca 0x3a2400387310d46 0x3b3a003c9890b06) (w 0x127c2c180071012 0x2292003c9890d46 0x1cc400381671532 0x17e445640078b06)))) (q (q (q (w 0x6941d4905a803b 0x237c19689a48247 0x1c2fb89890246 0x21aa091c0070bf2) (w 0x87c42687170fea 0x141c2c5840301c6 0x38e40985551472 0x71e47085f911bd)) (q (w 0x239a091c123115d 0x1c2fb831b0a06 0x26242c18123026e 0x4de23e83fc8247) (w 0x14bc45685f901c5 0xb1c51681670146 0x26240f280a50dd2 0x28e0918583000e))) (q (q (w 0x287409981cb0411 0x28c0d281c9064a 0x160c00385f71312 0x3c02186da8147) (w 0xf5c24c40e38ea2 0x1b6c37087a11916 0x1af435180e308fe 0x28c00385f71596)) (q (w 0x27aa003c9890b06 0x14cc755854d0eca 0x1b7c5c785788147 0x38e4d489590512) (w 0xdf2074ca4501d1 0x1c455412382ae 0xfb402383e2800f 0x3aac0718ff2808f))))) (q (q (q (q (w 0x14cc074849f0c3a 0xe8a071c8a5000e 0x345c049421f864e 0xf0423c42a99d56) (w 0x127c75580930552 0x1c3429980e90d46 0xdbc074821f10e2 0x1a10fc00701c6)) (q (w 0x18ea154c0e914b2 0x27cc06d89f1139e 0x14cc051861d08ca 0x9b43a440a3867e) (w 0x55c38e83810c7e 0x28c7558e710a9a 0xaa407480070a66 0x3aba051c0e3043e))) (q (q (w 0x9b46e140e388ee 0x87e1a386c481d3 0x3ce2091c3070245 0x1c22154c1d30d7a) (w 0x28c0038a450a66 0x1734130820a800f 0x3c5328221163a 0x28e34482b1055e)) (q (w 0x9f2163c0071161 0xd2c38d431b9896 0x2ac410343278db2 0x20c0d1877b0506) (w 0x39e20b9c07702e6 0x12fc256428381f2 0x10e42f543a38ad2 0x1a2c37186e51612)))) (q (q (q (w 0xd843258d251e46 0x10e66838c7e87af 0x12b223cc50f0ded 0x2d9a24cc47b0972) (w 0x19fc25644e58c9a 0x141e34f899c8a07 0x7d228accd7001d 0x6cc7b745238026)) (q (w 0x33f4213897a8b07 0x17360e08b488b6b 0x17b42f5805103b9 0x1b6e29389548c77) (w 0x1b7e46c800711b5 0x2182370c007114d 0x1c26452870582c6 0x1b8238bc05105c9))) (q (q (w 0x15944b646e1814a 0x1cc61de84ac8e3b 0x22a23a2c0d11125 0x12fc398475f814a) (w 0x3bec28a47318ace 0x12fc22983bd19be 0x27141fe47658ace 0x1e8625f8afa8f3f)) (q (w 0x17d23ddcaf907fa 0x1fd635d84ad0d22 0x2862402c6910959 0x159c6ca48098d6e) (w 0x24f633c89489093 0x140a36dc5630db5 0x1adc1d145038cf2 0xfac30883b08747)))))) (q (q (q (q (q (w 0x159c2998edb07ca 0x3c71183fd1706 0x24fe25f86db187e 0x10c1f2832d0831) (w 0x10661e284bf08b6 0x1c0222dc6831741 0x18cc22d893d1356 0x12fc29b83c50832)) (q (w 0x3fa20cc93f001e 0xc5460c40ff8012 0x13dc2ba493d8626 0x38422bac4af0966) (w 0x43a49fc6570792 0xedc54e49498022 0xc441c149518386 0xc2c772495584ea))) (q (q (w 0x307c3d349598622 0x15a45cd496d9ac2 0x1e4430497b8d6e 0x203a4c6c1211313) (w 0x7d24ced02900a2 0x14141fa49a58456 0xc401985e09357 0x35524dbcbab021e)) (q (w 0x31d41c049c58d56 0xa940188a4c9397 0xb4416a8949021e 0x12b2018cbc31396) (w 0x23224e7c6890d2a 0x236a4edc8cb014a 0x44c21a49eb8002 0x28fc17e85e493e7)))) (q (q (q (w 0xe541c882390442 0x205a17ec36116ca 0x35241ca85e58566 0x287e2a68ce293eb) (w 0x2916052800711d5 0x14523d7ca710f5d 0x1aec6e584c70d86 0x5c43d145158786)) (q (w 0x5c61dc8b950fde 0x644501822903e9 0xb4c15287a28d87 0x5c432487fb108e) (w 0x3047a341718002 0x2c2c16a82cf0066 0x5c40dd8b1f1f1e 0x15a449b83a28183))) (q (q (w 0x22fe31688be94b3 0x1572532c4c30b35 0x1b7458c455d8d9a 0x29e62988af68d9b) (w 0x299254bc3071c71 0xd2c3aa4a658ad2 0x1ee63dc83b88eab 0x17762ef8cf30bb9)) (q (w 0x125254cc505199d 0x14d44e24a9d8a6a 0x2bde18381c89563 0x2be606580d30e75) (w 0xe5a57dc7f10bb9 0x3a8a584c3911382 0x136c4f44b19855a 0x2a762668a9c963b))))) (q (q (q (q (w 0x129a5a3c5631b45 0x1aac69e4b498cda 0x2d9e2358f2096c7 0xab45ab804d1621) (w 0x146e07a851a96f3 0xdfe2d08f8f06fd 0x33c25c3cbc117bd 0x2ada5c6c5a11f1e)) (q (w 0x143c48f4ab782d2 0x227a5cdc0a5172b 0xf242724ba18a2e 0x1256014849489cb) (w 0x409a566c6b31599 0x15842c24a319462 0x2eae25a83fc8ac3 0x2eb611882290705))) (q (q (w 0x4ba5ddc0c30295 0x2fcc500412f89ea 0x162421384509403 0x1f9c1684bcb8b1a) (w 0x2e7e5cf88168fcf 0x2f3e189815d0705 0x8225edc5631bc9 0xf0c7fb4bf18536)) (q (w 0x2fee296849697ef 0x34c25fec6ab1b7d 0x8c54d4c01898a 0x2a7469a8121092e) (w 0x1632011c1770a6a 0x1fb254dc50f0122 0x3cc25947ed8c6e 0xfdc1fd8548953b)))) (q (q (q (w 0x302e28084968a93 0x303e32f82890cb5 0x27a2608c2a50b05 0x17941c74c1b898a) (w 0xd2c1a68c0c8bcb 0x303e60786689857 0x34a2617c63f19c5 0x112c2c24c3188ba)) (q (w 0x310e15b80c6986f 0x1e12272c6bb09c9 0x12f42564c458c5e 0x1afc6964c4788f6) (w 0xb4a627c4c71897 0x160e33a84730b06 0x30aa623c6bb188d 0x24ec7e94c2b868e))) (q (q (w 0x315640e83e898a3 0x369262cc3f71be9 0x202262dc4690c3a 0x139262fc6510ade) (w 0xa8c38d44e58c06 0x31860b383828547 0xba4379852119c5 0x148636889251412)) (q (w 0x3452631c3cd1b11 0x3ec1704c6f82ce 0x1482638c6bf056a 0x31d62c4816702b6) (w 0xc463782270701 0xc263bc167068e 0x9ac50c4031844e 0x286636e87251c4a))))))) (q (q (q (q (q (q (w 0x265c5874c7d8d46 0x3206527896c932f 0xf0c62a4c87971a 0x16d262ac4c71b96) (w 0x8e42714425884a 0x95452e423985f6 0x3b7c49282a31efe 0xe7a271c6d10ab2)) (q (w 0x19c41bc4015802a 0xd4a1bcc4a90946 0x13ca0bdc17b0a6a 0x12143734353890a) (w 0xab417d82bc873f 0x12140628b4a890b 0xc045f244858d52 0x169435e84850d2e))) (q (q (w 0x882180c6a9055a 0x1aa42d281d91a82 0x90c16041d98602 0x1aa40d585c5090b) (w 0x1af418081d9102a 0x214a0ecc2ad0b4a 0x169435e81db15ca 0x25bc0ec800f055a)) (q (w 0x1aa46a041d98b4a 0x1af41e690248603 0x13ce2408a32879b 0x1aa40d683af0b95) (w 0x76630181d8875f 0x1aa40d583370581 0x2b4c5388a68866f 0x3d459a45b58d52)))) (q (q (q (w 0x1a5e07e8b348b97 0xab453e8acf1699 0x21e4052887a8dcf 0x214e13d8bce902b) (w 0xdf437d824b14cd 0x92e6b08c1f0706 0x1d4a245c2e90915 0x2122399c3bb0e66)) (q (w 0x1da45274753830a 0x103450940cf819e 0x1b4450486f5002e 0x10c436886f709c2) (w 0x3e42424cb6b124a 0x191a509c62d0c22 0xf45c34a338ad2 0x3945ea82d51292))) (q (q (w 0x2f542e982d494bb 0x36743954a6781ca 0x1bd2534c6cf0cd6 0x2b96188837b0452) (w 0x2cd6492825519c5 0x1af4025826503b9 0x2d362f58577088e 0x25aa5c3c6ab133d)) (q (w 0x60c532496b8996 0x1c76371871c94cb 0x30c25a3c481168d 0x120c54e4bcf8c22) (w 0x2fde25f8bf6953b 0x16d234cc69913b9 0x36dc56345b586be 0x126e355849a93bb))))) (q (q (q (q (w 0x1cca1ebc6b907ad 0x18442a3403d807a 0x1cce2fe8ba88a8f 0x272a361c5fb0d85) (w 0x17e44db49cb868a 0x7600e88ae936f 0xd6c56982811c9d 0x3272563c1d30552)) (q (w 0x1d6437d4c3188ca 0xc4c06a851d091a 0xc0405182be8eb3 0x42fb85a512de) (w 0x22ca051c6a9034a 0x60c12b4c93814a 0x15ec10b85989937 0x329e31087849943))) (q (q (w 0xbdc280851d1941 0x32a6237854d0ab2 0x31125a6c3bf1699 0x1a0c0944cad874a) (w 0x3c64016800f19a6 0x2a142a6888f0766 0x17dc2378e93043e 0x21c426f85cf0002)) (q (w 0x11bc7dd86d11f02 0xbbc17580169963 0x19dc05d87a9002f 0x1f0c3fc87ff108e) (w 0x231c177c7fd0f8a 0x147428085cf1962 0x3e047dd84df05ee 0x16523d4c46f0da2)))) (q (q (q (w 0x1ea42cac4d7038a 0x1474435854d1952 0x15ec26f82f70a02 0x1b447c085cf08ca) (w 0x16523d4c46f1f76 0x19345a645958af6 0x17dc435854d07fa 0x3e042e784650002)) (q (w 0x1f162378fbb0da2 0x3f2c7a7823109c5 0x324c7dd87a90f8a 0x764354896f195a) (w 0x16a400085f708de 0x28e05185a50b9e 0x3f2c7a78cf71879 0x22d2271c3f10a12))) (q (q (w 0x42fb83fd1afe 0x18ea3d4c0a30b4a 0x1f1633185ed04b6 0x1ea63d486a91959) (w 0x263a39fc6e30e7d 0x2d360c18c9b09e2 0x28c3d4873f1169 0x71428e88b28147)) (q (w 0xe640278119091a 0x1f40498197079e 0x29424f857b09ae 0x3eec17b41c588de) (w 0x147444447a99f02 0x32ce2fe88ae9963 0x40e28cb59142 0x716051887107f6)))))) (q (q (q (q (q (w 0x23841fa83b70b75 0xd1c533840e996f 0x32a465b8ccf8002 0x3a4c7068f810ab6) (w 0x228c0728c930da2 0x16a423288b5038a 0x3afa0e2c4df0146 0x32dc1698cf18cde)) (q (w 0x11bc00088e10ba6 0x3a4c0728e0d0856 0x3af40698358996f 0x3a4c00085d3076e) (w 0x22bc1acc0e51c1a 0x33ce26f80a30af6 0xe267bc5291b41 0x17f4533888b067e))) (q (q (w 0x33cc65b8cf71132 0x28c232800101a2 0xe60e2856509be 0x23842fe81ef1171) (w 0x397411041ef90ee 0x1ddc14d86690c62 0x326c44085fd10e6 0x1dde2b284650bee)) (q (w 0x11bc06688230eb1 0x21c40da88888eb3 0x1d8c6de41b58eb2 0x6940da888100fa) (w 0x1ddc0f785a90bee 0x28c0e285650072 0x5dc44541b58002 0x21cc46082570eb2)))) (q (q (q (w 0x5dc42988988eb3 0x135c73d825710d2 0x1d6212bc5fd1102 0x1ddc0f78257036a) (w 0x28c2d480010072 0x228c64981c50aca 0x55c79b85988073 0x17f445c41b58702)) (q (w 0xe640da81c591c2 0x9b414882370b8e 0xcfc4e886311ab6 0x1c7437185650e4a) (w 0x14742ca41b58d72 0x5c15541ef8a02 0x211c47086770176 0x1f0c3fc8ca90ffe))) (q (q (w 0x3eec43583f50ffa 0x11bc48c86d11f02 0x137c05185a908ca 0x3f7200bc039058a) (w 0x190c3e08ae712b2 0x2282001c7f90006 0x42fe82ab9bee 0x338a00bc0170072)) (q (w 0x5c45944df8ba2 0x11bc01c81b5014a 0x28c23280010bee 0xe60d28782802f) (w 0x227c1ac80a711cd 0x28c2bd88d71232 0x324c06885a909c6 0x2f3c00b897d014f))))) (q (q (q (q (w 0x221a0dac0010bee 0x17dc5e781b512fa 0x231a0dac0170002 0x41644b64595996e) (w 0x18040b188351396 0x2a141ac842b10d2 0x11bc00080e51d26 0x26e4393435989c6)) (q (w 0x218c328856b02c6 0x29c2ca835907fa 0x138c00b80a30af6 0xe443885a91926) (w 0x6d4136829b053a 0xb4c67888028073 0x38342e980d30196 0x394237800109c6))) (q (q (w 0x22dc43980a79182 0x324c05185a90072 0x29e05388b68073 0xa6c6548c2f0e91) (w 0x333c45141b588ca 0x28c05381b50b2a 0x1b447c085a909c6 0x29e2378c931f76)) (q (w 0x32141a38ae50005 0x220443981b510ee 0x3e047dd80a710ea 0x11bc01c86d109c6) (w 0xe64980a30b52 0x333c7c08ca90389 0x16a423280010da2 0x3a4c2158c930146)))) (q (q (q (w 0x2b7a01cc0e51c1a 0x6cc3f040a782fa 0x2b9416a82e70de6 0x97431082211276) (w 0x1c9c32f8a3b067e 0x39b40ab84a0836b 0xd662a68465074a 0xff46e986510369)) (q (w 0x22f405381c506b2 0x10ac06888990072 0x17dc7498e0d0a9a 0x324c0f2801708ca) (w 0x17f444088d101ca 0xe05180010006 0xff201cc0a3115d 0x356c32882370f06))) (q (q (w 0x29e23286311476 0xe0a0dac5f70466 0x21b4473816315ee 0x1d2462d826d0536) (w 0x72453985e282c7 0x19545e783fc846f 0x221c11b8163050a 0x17f40018017118a)) (q (w 0x4ca0b1c0010072 0x1e0c5e781fd1cca 0x22840da86b9107a 0x17dc0b180a713a2) (w 0xe42fe8003002e 0x37dc00140398002 0x16a427182ee814f 0x11bc7dd86d11f02)))))))) (q (q (q (q (q (q (q (w 0x4cc2fe88a08267 0x28c00080a7038a 0x324c01c8003058a 0x32a426f886a8007) (w 0x138c7c08fbb0006 0x11bc00080390da2 0xe64985a908ca 0x12341d983992081)) (q (w 0x263c2a685010946 0xe623781831936 0x12341fe85011709 0x410445e8399074a) (w 0x128c26f83b30126 0x324c00b80a308de 0x24e000800309ae 0xc649846503dd))) (q (q (w 0x65c45040a78a9a 0x24c053848d0732 0x42fe800308de 0x29e05b80028127) (w 0x414000854d04ad 0x24c05388c10006 0x21aa053cc930146 0x12341fe85190846)) (q (w 0xecc8208399074a 0x11bc27180a70946 0xc64980170b52 0xe447040178126) (w 0x28c0018093002e 0x17e400bc8ad0007 0x30f201cc001115e 0x14247a784e30b62)))) (q (q (q (w 0x2dc43840938002 0x29e6778a468147 0xc3a640b785ee 0x24442ff88c28267) (w 0x28e051813282c7 0x36820cbcd251939 0x19a420e83f90af2 0x71606880a2836b)) (q (w 0xcfc3628b6b11a9 0x7be12182c90476 0x6d46508a1f1139 0x127c0f7863d083a) (w 0x19a43868003014a 0x175c23280010bee 0x18fc0e282170072 0x15ec051829b0e92))) (q (q (w 0x328428080a6836b 0x3e04435854d1952 0x24c06886d11f76 0x29400081b502c6) (w 0x173c001846508de 0x1efa053c0a30072 0x3eca0b1cf570616 0x2ec0b186290452)) (q (w 0x1fe43ff883b0cee 0x237c66790590f82 0x3eec3688f81016e 0x2de000846f0126) (w 0x228a0b1c0bb1f65 0x1f1c70683b310aa 0x3eec33b859f01a6 0x17dc10f846f19f2))))) (q (q (q (q (w 0x2daa0dac6d10002 0x211c7be8163049a 0x3eec04987c30ff2 0x1b447da8cf908de) (w 0x42fb821f036a 0x1ec20b1c0930b9e 0x1af442a8c8b0cfa 0x189401f8f56836b)) (q (w 0x6d4463840f1c2e 0xcc01b810f02de 0xe6c70683b31e32 0x1f0c3c48807089e) (w 0x33e40b1888f07ea 0x15ec04980d11f76 0x173c00085f708de 0x4cc05380a30072))) (q (q (w 0x2442019c0a51166 0x2940538033016e 0x28c01c85cf0006 0x28fc12d85ec8067) (w 0x219a01bc6b50d16 0x2c94791854d13a2 0x17dc3258c9d006e 0xe405184650002)) (q (w 0x2a1201fc033116a 0x15ec46b8e930e16 0x33e404980a308de 0x5c0528033123e) (w 0xa440e98e4e802f 0x42fb89b1002e 0xfc01980390006 0xc3258a3a8007)))) (q (q (q (w 0x17dc2328039007e 0x115c22340038002 0x213c68082a2802f 0x2a9c5be40339fd6) (w 0x2cf201ccbf709ca 0x138437b403f8436 0x29447640a78da6 0x4ce11285b6816f)) (q (w 0x236a0b1cad305b9 0x5be47188d90006 0x2ab20dacc7903e9 0x2494671858515ce) (w 0x18141d685c8838b 0xbac17482d083df 0x6941e887c483fb 0x28bc2d286bb0bd6))) (q (q (w 0x89635486030f0a 0x129211bc60f0981 0x8ee0728a850b46 0xbc212bc5d30f29) (w 0xa2a151c76915f2 0x1c477428b88d6 0x2e0c1fe42c9814a 0xbbe2158eb485d7)) (q (w 0x4fe09e813f1411 0xbc6214842719c5 0x1821acc0791c4d 0x784588406182ce) (w 0xbf607a82fd160a 0xe6e1f1841719b1 0x24ca1e8c5351aed 0x124a1fcc5fd0376)))))) (q (q (q (q (q (w 0x822207c47d0a4a 0xa060d28e5d0502 0x67a20bc4c719a1 0x174c01e419f80ea) (w 0x39c75e8bc11c1a 0x69c108403d8002 0x2d5c08982fc81cf 0x1acc5ba8507055a)) (q (w 0xf3e30483ce85fb 0x113e5b4869515e5 0x35ca249c3c31e81 0xf92260c47d0a4a) (w 0x8472444df98fe 0x330a271c6ab16d2 0x131c6f345958cf6 0xab44fd45a381ee))) (q (q (w 0x3cc2418b4e8b6f 0x16c13e45c98986 0x282c5fa853a80b7 0x59c6378c7701c2) (w 0x174628986f28a77 0x27a22e9c5f9193d 0x107c31e45e38d3a 0x3cfc7ab4245848a)) (q (w 0x4d4290441f8c4a 0x141427785891412 0x155459a41358aaa 0x213409280b489df) (w 0x59c60441258ff2 0x18165a08d488c03 0x28f232ac2971015 0x19ec39046698882)))) (q (q (q (w 0x8de34d82368d3b 0x333234dcaf90f55 0x1e4798470b80ea 0xfdc1fd85448e9b) (w 0x1d8e2878f5c8eb3 0x210c1fa86291e9d 0x1e265d68f568eef 0x1b44523848b0ded)) (q (w 0x1e5628b8d6a8917 0x3a62125c24b0b19 0x1efe63e87b198be 0x144c2c284050de5) (w 0x2c604480b08f8b 0x1dda073c07501cd 0x33142f047c78f5a 0x19d4236867105a6))) (q (q (w 0x1ffe1a287388fc3 0x1efa401c62f0cc5 0x31cc16a47bf8d6e 0xd1c0dd85fd1e8a) (w 0x20164028d82900f 0x3b22405cb85200d 0xe52411c0e51e3a 0x2e7a1c8c39115ea)) (q (w 0x23da41ac32d0d4a 0x214e36888e908f2 0x215657489fd0d01 0x1c0a0dac1b30369) (w 0x180c31d43218642 0x18ee35a864b0b4a 0x65a433ce4d11f5 0x297a0cbc4650c12))))) (q (q (q (q (w 0x32bc38c4407880e 0x2f7a436c3470376 0x180c18048b7951e 0xd2c17c43018b4a) (w 0x323217cc6d9054a 0x23ca36cc8910a1e 0x1b6428b88b98a22 0xf0c25f88048db3)) (q (w 0x1a1c37348058d76 0x1c05b467f8cfe 0xcac4a18680816f 0x2ce23580b29183) (w 0x113a462c0f718c5 0x44635581150222 0x37c208ac2a71821 0x3eec435444f855a))) (q (q (w 0xbf44f9486b8aaa 0x1acc3c68b370d3e 0x22ac7678ed085fb 0xe4419f8adf116a) (w 0x260c26a84c50586 0x13162ed8a408723 0xff226ac75f1165 0x294448478d8dc6)) (q (w 0x183445949599152 0x21e440a894f110e 0x34444c18e8110f6 0x253e360861919ba) (w 0xaf419580d11129 0x2bb40ab894f0c1a 0x186452486890d3e 0x1b6455248959166)))) (q (q (q (w 0x225445346d98656 0x3943da48959a22 0x225447a890b11ae 0x344424f8157129e) (w 0x18645ba8e8115da 0x23d455288ea8f6b 0x1ed44d480a50a02 0x2bb47408a490d06)) (q (w 0xe440ab86191a22 0x33744544391903e 0x4a44d143918722 0x33d2094c6e30ada) (w 0x22562d987b58812 0x253e35b856d1bc9 0x135c4bec5311315 0xf8e1e083e29307))) (q (q (w 0x262e3558d6d1579 0x362a4c7ca9b1795 0x1f413f49b181e6 0x86610c82809373) (w 0xa06028804507c9 0x39c385819f0c79 0x323c14d861d1ab6 0x15a411940e788ca)) (q (w 0x1c2e5698bb0833f 0x221a2f2c5e5107d 0x188408788851eae 0x2cdc0ab858f0842) (w 0x15400f85e5060e 0x335c1d3839d0c12 0x159c2b184ab07fa 0x12fc07386bf08ca))))))) (q (q (q (q (q (w 0x3e406d819f15a6 0x18f200fcc8f0e16 0xab4302441d883a 0xe2c6ad86650c12) (w 0xf0c66b442188ca 0x196c33344ab8c12 0x152a3b2c4650eca 0x12662b38e870932)) (q (w 0x196c4f683f707f6 0xef42b38446907f 0xf541ed802a93d3 0x9044f483fd15ae) (w 0x20fc3328637048a 0xd841af80970eca 0x17940c2838915a6 0x20435f800914a6))) (q (q (w 0x39c23284ab191e 0x20fc33249e9897e 0x2b4c1af83850486 0xe1635f8465191e) (w 0x20fe144838b13e9 0x10861ca86bf0841 0x90c20e801f1ae9 0x20fc210401f991e)) (q (w 0x90e04086bf070a 0x2b74393868f0c09 0x108635f83610ad2 0x17941218ae9003d) (w 0x119425584210d7e 0x27a200fc4bf01ce 0xe1440b87650c22 0x108400f835b06be)))) (q (q (q (w 0x12fc25580e70102 0xef424c401f88ca 0x229a121c3f707f6 0xa543f6435b8006) (w 0x21e4051887a870b 0x2bac1e7839c8147 0xfdc00484d700e6 0xd6c454439d874e)) (q (w 0xd6c3a288e88933 0x7c1ce80a30102 0x132c2988d768103 0x361c1fe40818102) (w 0x35da051c3610e3a 0xe7626583fd0a4a 0x3562255c3bf1fed 0x90401543898712))) (q (q (w 0x2cbc1ed82450c7a 0x2b541c486670cca 0x345c2208c9b0b36 0x39c647800908ca) (w 0x132c1d5839d0956 0x28241838b1281cf 0x140464788b51166 0xeac0738d7707ca)) (q (w 0x39e05184650996 0xe262cd84f10b39 0xe76480800311e9 0x7c04080e70931) (w 0x224c0018890803f 0x18743088d3a8103 0x11402182da81cf 0x34ec0078ad3108a))))) (q (q (q (w 0xab43558b5d14fa 0x12443d743db8996 0x175c2218e0f1d56 0xf6c14d8749171e) (w 0xff4265846501ce 0x74c5f843db8932 0x18f410d82410cb6 0xa6c30e874903d6)) (q (w 0x17a458a41eb991e 0x19f424b41db83b6 0x11f41e986bd0be2 0x7ac6478a3d03b6) (w 0x14945b383fb081e 0x28c23284cb169a 0x7ae10d863c83b7 0x28f40ed865b181e))) (w 0xfec0518465191e 0x12641ed80e7081e 0xa3803e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,123703179010133),(3,139102516093015),(10,1459212463857246217),(11,8781663611061588770958),(14,126459139006569),(15,1013416031312453753),(17,9003024536647970824345),(18,125355601207437),(19,77072858387118536547295257),(24,160950945708053964401347338262),(25,15053115177380602298444),(26,1026874047126118425),(27,77078282337941882249027756),(28,127008962781399),(30,36573216159660210968133651),(31,1135012671898640540),(35,1044953874766004359),(41,7932847631706153353351),(45,752682354924100121502851080197),(46,3837377657284981891077),(48,79792683055667943508590596),(64,8301998720048258031644),(71,4422080338314117699579800034803847),(72,68725181653069),(73,563016479982411861),(76,515045322516465967765447049350),(77,247720521641435143),(81,8301998715652695056505),(82,16979255381),(83,68725852823612),(88,62871706577752443885592718),(89,8301827554674377605256),(90,4021840617514677665836),(91,1139536058171293783),(94,69825297129531),(95,1270064574820999191),(96,6328060360181115262208229397959861173961996537315367418380292),(103,119989097514885949906165778),(108,572024229395554336),(113,51682885181459),(116,797206957395509303),(117,1121520012810723478),(119,5756068777312087449624),(127,819738705199775877),(128,963855542610223238),(133,572025876515348512),(134,1148544911861424294),(136,959350843404001413),(138,2029371555881054167044),(145,103914653884478),(146,20937795375076831286313785140057784364),(148,77077138554231571340304516),(149,8560248631284225745041),(151,121508518387858),(153,3984965149814423953453),(154,4686035998008068988992),(155,117112150016204),(156,68726725247027),(157,4612172457768839995430),(159,69827377242141),(161,563009332753956893),(163,631406548532830796058300022920),(169,1035913683047981081),(177,9076667379610442629286),(181,9408979022453585797303),(182,127005875363990),(183,9150598488138068787264),(184,772468305686171296656277982380905747113042722044642639876),(185,761194658957238405),(188,4021840617514879008812),(189,123709353599121),(203,140203236532417),(204,125907034849437),(207,1148541614467506348),(208,125907236135081),(218,3837170492802037260324),(219,127558718357668),(222,136346421878869),(226,2576175533993503016831289418793004),(227,8486529200182671515712),(228,125906699346089),(236,15504023735),(244,88520953921552),(245,1135037413527748783),(247,9003051565393433100421),(254,33539064520726),(256,117110941753497),(257,85771571437601),(258,1013430876934627488),(267,106113677393948),(268,8560320680631456948393),(271,70126220505415531740192793),(274,8781713155606768705718),(279,10470228053),(281,140202632208556),(282,1436703261813415940),(283,136904567431383),(284,12819341489),(285,252566972055261711015891640326),(286,1148557008570138820),(287,13825794191),(289,9298267022367435382940),(290,138554371768461),(293,309514329667076999896604573728),(294,1648378493358686257),(299,17447882224783805668369207009116045316),(300,138544975421525),(312,1148557008100130995),(315,16980279383),(316,292766964148076561),(319,125907034775688),(320,972891881876021383),(321,1040449725516931225),(323,3689691127350883926025),(325,8301823051074750234764),(326,1044941228033253512),(329,1787959290313760772),(337,2535516627715366463940708771561497),(340,127006345191593),(341,15369429032),(348,1540260),(353,16980123808),(355,139104865656919),(356,1139537157682937943),(357,1819489987813892140),(365,104465886920854),(369,11611119749),(373,8302025744948584440012),(375,69827377619015),(376,69827377635407),(377,1008892088639291477),(378,1148557007966085293),(379,30226540096645993136242764),(380,571990141984759834),(382,1121515617180377241),(384,15504023725),(391,292758717542432797),(396,572010484829167641),(397,2140043014223769698320),(399,1013416030843027613),(400,76473782561670215486791873),(403,69825297080375),(407,1035913686403563605),(408,1148557009710751933),(409,139101979811997),(411,139103590301869),(413,1148557005885464733),(414,140204578439324),(425,74357940935342691024519315),(427,106115690905654),(428,117108727029905),(429,123709286195287),(430,140200686117036),(436,562985691710447648),(444,727940178971566247381821734952),(447,31435871794158843229233184),(450,127557107720365),(452,1013430327178821792),(456,2040001),(461,70126110248360382821957830),(462,9371959417022582866041),(463,74357940935341589365407891),(465,1148541614467727558),(471,1062975421309100165),(485,8191327264457945718919),(486,8560329705974398378119),(487,1049456374747553926),(488,1013428677709635717),(489,120960574963911),(491,1148545463832027319),(496,92915712581717),(497,8560262142083846406279),(506,224306412503116),(508,4464575975085928947734),(513,53332622811168),(515,68727664648261),(517,563003834994483255),(520,8781713156154913759408),(522,130857454641328),(523,1040453574142926998),(524,9335065929423644672132),(526,1135037413527888044),(527,4686036001857030864941),(528,77077507516134642893119656),(530,468430991934496847),(535,9408974493560760926310),(537,563005484933021741),(538,1144049561658384534),(539,38387453479846891496267846),(540,1148536666665394374),(542,139103590424764),(551,14295687332),(557,1130522268155822230),(563,127008962683044),(572,563017030140862524),(578,1099008613153087652),(580,824251651615563927),(581,38388006873149258003234844),(585,8560329699926614417553),(586,990910679572848773),(588,123709421158521),(589,117111143235737),(590,1148557008301654229),(592,574467049602587974962543591449),(599,999917878962077846),(602,123709488226454),(608,123709756711065),(610,314470321470447071964445335577),(612,16711868569),(618,14362312789),(622,6752310062980900307046),(623,981903479311728776),(625,118761551110277),(626,127008962699471),(628,1148522920622235805),(629,623995532539951399431013286044),(630,1040450275608510614),(631,572025878663061551),(633,76473634987712128990503090),(637,122608030015634),(639,9408852908469007302810),(641,1103503968993730758),(643,16711876791),(645,8117391646283042914461),(650,70126220901799928511389849),(653,1148518521636069511),(655,29017651170518961356374044),(656,4686035996358868467740),(657,3837138962656239099909),(663,9371981942711529709673),(669,4685909879623900176409),(670,4058752127205888040982),(672,125908377288857),(673,139103053660317),(675,140204712960212),(676,1135030266232430748),(686,3542202753600629358668),(688,866596112242166784197556568142),(697,139653010940118),(698,628947897159993720095716720790),(699,1071984270166769830),(704,7932919676104843198518),(705,210474894029341685010047090692),(707,140204511649982),(712,1107991623890297001),(714,2056356),(715,391843406030233604),(721,118208238657671),(726,684616420914888728),(727,77078245480481431196590214),(730,125907034955959),(731,118209782268054),(732,1035885095678410788),(733,224855832338438),(739,1062977070777794724),(740,1148541614467260563),(741,1040432131183157383),(742,4058752127208975163439),(744,563017030879158349),(745,544994935452770372),(747,15503843504),(750,98531513050719486512644174),(753,140204444418261),(754,74357424277872794943283368),(759,495452590638030889),(761,563007134804648013),(768,4612122914325856264217),(774,4686035998007800537120),(778,69822218338743175975985174),(783,572025878663061566),(796,8486529217774857560160),(797,9408879935012090527912),(802,9408911461860494532791),(803,1013431976714281105),(810,12483698833),(814,140204713099457),(820,76170886951906917381406919),(831,116011363131542),(832,135252682399894),(843,1040449723704950919),(844,139104933036245),(845,3136207726600731697158),(846,1148553161353314526),(856,16711983319),(865,463926289976598566),(866,70126220505415531538866201),(867,136904298651801),(868,9002875904114023579804),(869,16712007896),(870,140204712960188),(876,623985859989565696502376620064),(877,1139534415481471191),(879,9335016377178527531072),(880,16979533911),(883,1108019661638131862),(885,574473998380395573308752715798),(886,70126220505421030774726681),(887,9408947463716861091990),(888,105015239254048),(892,70126220505421030774784055),(898,79169199546393),(899,139104060407996),(900,105562780213273),(901,968380035039068310),(903,9076843046387410395302),(905,819740904289640502),(907,74356280566225577106915463),(915,140203706269886),(916,9408852905719624155286),(918,213856219611140),(919,14351814601070975533060),(920,1108009217821393103),(921,4464607518426269147177),(922,1148557009711014095),(923,864776896871931929),(924,213858904293420),(925,222652312633348),(926,9408839382822220644376),(927,140203236532443),(928,117108324352147),(931,3252489),(933,3350793),(934,972863841443692689),(935,9261310487120478986302),(936,127005875314838),(937,8302007728900203356305),(938,69826370822199),(939,106113677393944),(940,1135030266232471759),(941,869278299288158232),(943,16980295765),(944,3252501),(945,563003285574426692),(947,3350805),(948,391835709717291015),(949,1035953269896061033),(950,3252503),(951,75566055071188231870718099),(952,3320765255823988736044),(953,3350807),(954,136904298537113),(955,123315045737117300424278060),(956,110016861721360227189096492),(957,11678285981),(958,3350811),(959,16577888420),(960,2039832),(961,15369609380),(962,1099008066954502340),(963,1148557006959206557),(964,4686035980413802225696),(966,140204578554060),(967,3252517),(968,4685909891720541560857),(970,563003285104205849),(971,8486511172590022500448),(972,5172640920343794502787276738101404),(973,3252519),(974,1139546510780276905),(975,1139530566318129309),(976,123709488226464),(977,216057927548972),(978,1787960941527588882),(979,217707194990636),(980,2576175541549510750351607013744722),(981,222105241501740),(982,224854020571180),(984,1148557008033210581),(985,123160269340877),(986,490947339595644932),(988,3320801285721727492102),(989,9335065931074456182944),(990,51683154124822),(991,1148557008100319445),(992,213861052039244),(993,216060075294796),(994,563017030140936269),(995,309515236103133249541041930284),(996,101553347880813606199631905),(998,571992889958408224),(999,9076694401208206639236),(1000,1035927981732978822),(1001,17114833069),(1006,3350847),(1007,16979992749),(1008,609133602643964089856338354214),(1009,3219781),(1010,4648867771589668995111),(1011,38083524775852071021019158),(1012,725148265993715797),(1014,127557107581101),(1016,3252551),(1017,3285319),(1018,71939609662750368669941926),(1020,222657145061452),(1021,468430992672219143),(1022,217709342736460),(1023,14351859657960319279148),(1024,1044949475913162761),(1025,8781695140107338227888),(1026,8781695141207990845655),(1027,4503229787092090940668270696914985),(1028,1148557009174118615),(1029,9408852910118341902540),(1030,3318097),(1031,140203236565158),(1032,69825095983126),(1033,572010484829118496),(1034,1139528367697231896),(1035,12953534641),(1036,130857387729111),(1037,609136323133165828765366542398),(1038,108312969494662),(1039,2039961),(1040,127557308907629),(1041,4685972942113311342617),(1042,139103590703292),(1043,2072763),(1044,3318111),(1045,8486258962214796730392),(1047,16980582583),(1048,125352446599209),(1049,1148557009710866622),(1050,16980123825),(1051,1031443076219535496),(1052,3579060193706555678737),(1054,1148541615004664012),(1056,391843407506776071),(1060,4686036000755103023164),(1061,1787976884513071108),(1064,1031448024222597253),(1065,67707742059715729851859004),(1066,1108011415166705817),(1067,15503843494),(1068,140202833862860),(1069,1139534415078629529),(1075,9408979005958091751510),(1077,314474552673922236670552981580),(1078,4685968447310448222249),(1098,490930295487635460),(1115,31435170547653219069345798),(1116,9298113844446847803421),(1118,9371981909726180876393),(1119,139103724937380),(1120,869299193969352854),(1122,8523368657784918974599),(1158,1035953266741813289),(1168,463924093772251215),(1169,12617851013),(1170,69827377741886),(1171,51682885672982),(1172,779213455983091866),(1173,563009333223923780),(1174,69825297276990),(1175,10268852361),(1176,1148536666665402575),(1177,3837386676579804168214),(1178,69825297104947),(1179,140203706269907),(1180,8117549265122436989068),(1181,67624126308374),(1182,4649142491166938611741),(1183,9408884439714182652111),(1184,9408839395470833500310),(1185,2023612),(1186,1098997070630109317),(1187,138003206545541),(1188,17593863946245),(1189,1112514466581643417),(1190,119305065365528),(1191,1148538315999994006),(1192,463918594066161671),(1193,106113677860960),(1194,562985690569449504),(1195,140204712886460),(1196,1139528367697264668),(1197,1121531562716471449),(1198,436899197472735261),(1199,119307280056404),(1200,87971199107205),(1201,977386682524008512),(1202,139650796011693),(1203,572017632124526614),(1204,106114214838425),(1205,1099002018432434381),(1206,14610384306913283522592),(1207,127558718603397),(1208,14563876960),(1209,1148557009576886460),(1210,120960776315090),(1211,1031448024155627655),(1212,977381184965869622),(1213,1148557008301646014),(1214,123709555384525),(1215,106113677860892),(1216,3689754181594427990020),(1217,123709353992345),(1218,1139538264443338916),(1219,3172948079714691497988),(1220,10268778512),(1221,972895731307741318),(1222,118757994471440),(1223,101554380970547025157554192),(1224,125355600846953),(1225,1121530463204868279),(1226,139103590645948),(1227,9408965499556988379308),(1228,16711950551),(1229,968374537145360519),(1230,140203236565127),(1231,16376103059),(1232,106115624304809),(1233,118210855846020),(1234,3837197513300155637798),(1235,135255434215631),(1236,139104999932097),(1237,15053106167432971141196),(1238,120960709206169),(1239,1148522370866495638),(1240,118208842637459),(1241,105565935550637),(1242,8412417925680926089244),(1243,36573806527539157284364295),(1244,125907034775705),(1245,1139529467276443805),(1246,121510330744989),(1247,70126110225840184721735812),(1248,105015844151461),(1249,139102986543292),(1250,123709823836373),(1251,118761551667357),(1252,299610809352780450746820124697),(1253,292764215503224854),(1254,16980041885),(1255,999917878962077875),(1256,140200551833772),(1257,1031445275242627241),(1258,140204444647656),(1259,9297843613625530097688),(1260,1044941227764777096),(1261,1139528367697477686),(1262,990909028292165785),(1263,69825498669118),(1264,1139541563179573456),(1265,9335065933273479381197),(1266,139103590686896),(1267,140203236507838),(1269,7896071221203576725568),(1271,14631444684),(1272,100061396803607),(1275,118207768879236),(1276,972883632921452680),(1278,100615582834820),(1279,106114214838408),(1280,19647073895251010994249734),(1281,486445391383175204),(1282,981903480318443677),(1283,968361891083763857),(1284,69827377725500),(1285,571992890495336480),(1286,571992890495352870),(1287,1044961022799683748),(1288,1044953875101622408),(1289,139103590695076),(1290,4095636601008770613294),(1291,572008834085085206),(1292,9408979023553902657756),(1293,1062977069368598703),(1294,16980091054),(1296,8264843959344669401113),(1297,572010484829143110),(1298,76473634987712128386293907),(1299,62871706505693199774892168),(1300,468429892288651341),(1301,75566940623001156505264311),(1302,8486529178192438960152),(1304,9076667379610174193814),(1305,9408852908468738433169),(1306,139104127500494),(1307,436900846203306001),(1308,4685909894469454929945),(1309,130857454665901),(1310,9298230997419579539660),(1311,140204578291884),(1312,4685909891719534927897),(1313,130857454665777),(1314,1139533859148005463),(1315,69827377856604),(1316,16712122600),(1317,130300517498972),(1318,2140029502323630850052),(1319,218254266122244),(1320,106115489980583),(1322,9298230997419579277484),(1323,138001393885276),(1324,1148548761964437702),(1325,74357940935341591244529842),(1326,26297235908875983368978457),(1328,134153036554404),(1329,12013584516),(1330,9408852905719489896601),(1332,631423777164660360175984369734),(1333,137997098778716),(1334,4058752127206357917734),(1335,1148553160413692070),(1336,12953559214),(1337,12685000861),(1338,563000536661000252),(1339,139104933036201),(1340,1013428677710028960),(1341,9408884439714383716527),(1342,16376021165),(1343,130302598054029),(1344,436900846605959197),(1345,436900847075696665),(1346,391858252256043033),(1347,1148552611127369911),(1348,85768417058849),(1349,391859901523484697),(1350,122602056810528),(1351,57177356419077),(1352,1148557009711120574),(1353,6715317457704702353462),(1354,38387896237737305700835372),(1355,121508719485053),(1356,68726725288027),(1357,563003285440143392),(1358,9076770979995400216723),(1359,62870636653085369849487502),(1360,7674624745369370738828),(1361,75566940623001156706558099),(1362,572010485164728352),(1364,139646366089276),(1365,4095636594410358423596),(1367,4649007398023202455628),(1368,123709488275613),(1369,123706400833689),(1370,1148538315932745878),(1371,436884902009708561),(1372,9298257997024627933340),(1373,1013431975908450337),(1375,562985690770677785),(1376,136905708339413),(1377,136901815623844),(1378,16712122584),(1379,1044962120096473257),(1380,106115624075409),(1381,117110270664837),(1382,16711983287),(1383,1148518522240204950),(1384,118479379365666524575940649),(1385,106115691372716),(1386,117657945956485),(1388,972895730301067411),(1389,968374535333134468),(1391,17114341536),(1392,1819489987478298665),(1393,869278299422949400),(1394,563017027993190445),(1395,38387490413869084560539692),(1396,15369429125),(1397,1044958823105200264),(1398,2040033),(1399,968391028141875336),(1400,972869339471618183),(1401,9002983983357046759557),(1404,222656809082886),(1405,119989946348879154363678798),(1406,609136019573621941037767655577),(1407,118757994471557),(1408,8560248631284359962759),(1409,105011884302430),(1411,16846323900),(1412,869298094659117216),(1413,4464575966839121977352),(1414,1040435979809603759),(1415,9408965508355497320620),(1416,1148524020133937318),(1417,12617588869),(1419,1148544913472413864),(1420,9408965511654300860599),(1421,8302003195060381991048),(1422,140204444647577),(1423,468430989786751023),(1424,134155653841060),(1425,15235252388),(1426,140204511650014),(1427,1859748),(1428,118211795779737),(1429,9408965512751396298927),(1430,16711983320),(1431,130857253478576),(1432,571992890025566240),(1433,127008962699430),(1435,12953510048),(1436,1144019871287713966),(1437,77078245228254011124416646),(1439,15369388165),(1440,1108016912255041711),(1441,16979828883),(1442,135252212572310),(1443,9076811514592278274183),(1444,67625804152854),(1445,127006345191574),(1446,123709756547225),(1448,117659959222405),(1449,140200014872726),(1450,544992186539229222),(1451,140200686051478),(1452,1148553160883183793),(1453,1013430876733063336),(1454,118761551364243),(1455,136901949841543),(1456,139103322169557),(1457,120960977641668),(1458,1148544911525994671),(1461,69827377872958),(1462,1148553159809417388),(1463,9298194926832661831741),(1464,136901949841558),(1465,16711606436),(1466,16712007863),(1467,118761551708356),(1468,140200686051463),(1469,2109620692289712716710386317246500),(1471,134152700895365),(1472,139100503220357),(1474,1148541614803321039),(1475,14295728275),(1476,131404123218092),(1477,1148544913740587177),(1478,3837386693622905561120),(1480,8412706192894945656989),(1481,4612172464368527310884),(1482,9372080965826292457557),(1483,140202632290487),(1484,31131979875570177766735876),(1485,9371513496330056687701),(1486,752158315597078564),(1488,9371648620263943970909),(1489,563007134804615245),(1490,8560226112736332939399),(1491,140203236540631),(1492,4058752127206894788649),(1493,1013429777355866262),(1495,4648863265240792809516),(1496,118210252169366),(1497,1148544913472413846),(1498,140203236450470),(1499,279253416822448153),(1500,103912372674652),(1501,6936696433976968110220),(1502,15089819488501457166344),(1503,15089819488502061203481),(1505,34088551653395),(1506,702645111263600673),(1507,53332421550148),(1508,68725651152941),(1509,12396648917279309037584),(1510,572010485097603104),(1512,1148557008100319422),(1513,1148540514956067020),(1514,391851654649405465),(1515,4685909879624235933725),(1516,134153036513317),(1517,9076811514592278274198),(1518,4575067281746162974748),(1519,378317763069919236),(1520,1026918033095172228),(1521,58337607564899076342235230),(1522,16376103095),(1523,14765711573),(1524,563017030409265229),(1525,9408947493957323702462),(1526,3837386691973973729321),(1527,1139532216055480524),(1529,222653050986502),(1530,69822679752751),(1532,1148555359436914878),(1533,9002997515050207035549),(1534,120960776315027),(1535,140204712902839),(1536,16980582615),(1537,106113677893648),(1538,103908211408928),(1539,972895723387936791),(1540,563003285440167968),(1541,1098997070630109277),(1542,2361457992901016780828),(1545,9408974506756511072358),(1546,175375997321260),(1547,4648867771589467684908),(1548,4648867771589669011500),(1549,140204444647639),(1550,314465183056012789434441646124),(1551,68725651284027),(1552,68725651234845),(1553,9408965508355497582782),(1554,118761551708293),(1555,118209782145156),(1556,69827176046639),(1557,4685756755037546446876),(1558,69825296998447),(1560,1148545463832289456),(1561,405368501919383568),(1562,10469679129),(1563,436900847076106257),(1564,864776896066879513),(1565,127008023158934),(1567,119861197504711),(1568,122604070346814),(1569,945858736420995219),(1570,1099005318041018564),(1571,8523395679382884892825),(1572,468430992873914404),(1573,8191327264458147291289),(1574,2361444477154332344336),(1575,999917328870596761),(1576,4685968426419525967894),(1577,117110941868189),(1578,70126220901775185808523398),(1579,127008492937429),(1580,139653010940109),(1582,34088820334614),(1583,140204712845519),(1584,436884902009765913),(1586,463926292258414633),(1587,140203236368560),(1588,140203236368577),(1589,3837386676580274069545),(1590,572024229395554366),(1592,118209782268051),(1594,4686035998008270356505),(1597,8560329700476840444040),(1598,9408979023552426246357),(1599,1786065),(1600,309512817513480117954294104068),(1601,139103590383803),(1602,572025878461554743),(1603,20771297059784267152073342978625683460),(1604,3837386691975785865248),(1607,16980123831),(1608,139104999653550),(1609,8322211925),(1610,1824027674583752780),(1611,1783495277937418316),(1612,105007051849766),(1613,123709957873817),(1614,1148545463832150192),(1615,486445941273698372),(1617,27203708975711765798461486),(1618,1837521980522930254),(1619,1099005318040944749),(1621,34088820334630),(1622,134155922612429),(1624,85770296336469),(1625,126451958226985),(1626,126455112474729),(1628,563003286044188704),(1629,563003284902903825),(1630,436895898266763281),(1631,563003286044024861),(1632,436899746759057433),(1635,9297978721614351212598),(1636,604183654879761112831909666970),(1637,14430150789),(1641,609136625549358428175966994566),(1642,1044953874094497927),(1644,70126110225840185393381574),(1645,3837386668332997222436),(1646,2040023),(1647,999917878961954951),(1648,8523395679932774531204),(1649,69827377872990),(1650,9408974512256620175567),(1651,1148555360443285679),(1652,140204712829133),(1653,117109935161501),(1654,14631403599),(1658,4021840609817492029444),(1660,68726255427661),(1663,1148557009711014109),(1666,130300517253180),(1667,1148538315999994054),(1669,123709890928846),(1670,119859250946199),(1671,4021840609816753848364),(1672,2040021),(1673,436900846606229533),(1676,140200686117024),(1678,76473782561643824523026564),(1680,140204712960220),(1681,139105000005852),(1682,140203236270257),(1683,123709689569486),(1685,9076770962401871995015),(1687,972865490711093381),(1690,118757994471559),(1692,3689691126247949647876),(1695,14295728306),(1698,9076770979996407218326),(1704,1148539963052540076),(1705,106115624304815),(1707,1035925232349929606),(1711,563003285842878496),(1712,563000535318634528),(1714,140202833797280),(1716,8302034753247350628505),(1718,134153640575110),(1720,140202632265903),(1721,1013430876733325465),(1722,123709958095063),(1723,120960776315013),(1725,125909182128261),(1727,1148545463832297679),(1730,123709689569484),(1731,140202833731774),(1733,118208842637462),(1734,125908578640082),(1735,8560329705424709935237),(1739,1098997070630109389),(1740,436884902143926289),(1741,16711647410),(1743,572025878327336989),(1747,4686035998007800373303),(1748,88517196365916),(1750,125908578640019),(1755,125908847075481),(1756,118207835979923),(1757,118207836004499),(1760,1071986467646464175),(1762,140201759989950),(1763,1071984270166909094),(1764,571992890495352854),(1765,127008022667411),(1766,9003038047444504092822),(1768,140204712960157),(1769,140203303493808),(1770,2597141),(1771,6936696433977169420421),(1772,1062977069301235887),(1773,8560329700476370673800),(1774,436884902144081949),(1775,65289927291495658212761735),(1781,7932955736241568268438),(1784,14295646372),(1787,15369429161),(1790,30829748465705265861550086),(1792,7969952820925654245509),(1793,71637415128356456358346950),(1794,423386197419933718),(1795,1013422626637562001),(1797,1040435979809603750),(1798,47834460635158),(1802,1148545463832068262),(1803,38386715538020300621275180),(1804,139100905013276),(1806,79171347292193),(1807,83569393803297),(1808,563003285440069692),(1809,15101280465),(1811,117108727029896),(1812,87971199107217),(1813,8302034750497363517593),(1815,563000534983090213),(1816,391858251249369095),(1818,140204444647649),(1821,7859258839086102732925),(1823,9408852905718818726041),(1824,562985691710201881),(1825,117112082473093),(1826,140203236565207),(1827,1148557009576632508),(1830,140204712976574),(1833,631423777755100336306609701014),(1834,1824013929413140486),(1835,572025879535558743),(1839,122606351818844),(1840,125908847075538),(1841,123709353894045),(1844,92919471218838),(1846,1013431975707672733),(1851,1139538264174731440),(1853,1013431976445812881),(1855,125908376821907),(1856,17114800360),(1857,544996034964398118),(1859,123709823836367),(1861,1148552610657870031),(1864,3837386660635610390535),(1865,423386199433338905),(1866,16980336797),(1867,2990417),(1868,139103053717710),(1869,47833453633555),(1870,88255422205017766615908356),(1871,33539064520742),(1876,139103322218702),(1877,123709958095061),(1878,1148541614467260561),(1886,47832447107091),(1887,563017029335531597),(1890,1747451633954234372),(1891,972895727750684819),(1892,423386197419933721),(1895,139652338819167),(1897,563017029805154349),(1900,999917878961823879),(1904,572017629976780822),(1906,38386900045993434027507756),(1907,124809335447748),(1908,1008928926910300366),(1909,8486529194685113376822),(1911,572017632325853246),(1915,1098981674178388102),(1916,4058752127205888016406),(1917,999917878961954963),(1918,1139538264443191472),(1922,126113985249460228),(1923,1783478785128718412),(1927,120960574496901),(1928,9371909829592087273534),(1931,972894630118162585),(1932,3763541157889266212870),(1937,1148555359906750654),(1940,3210048751038498021398),(1943,4685909891719199383577),(1946,572008833883758630),(1949,38387232159450402621153321),(1953,436884902143983641),(1954,38387232159441056772317225),(1957,25993934493259411985842180),(1959,68726725238869),(1962,1004372540053184550),(1963,69827377856572),(1965,2576175538225075449395465706487852),(1967,88255422209552704338198532),(1968,68725584339012),(1971,3837377684775725506565),(1973,4464575992130506661895),(1974,119990389043703778071986194),(1979,563003286043729945),(1982,1819524072808636460),(1984,563017029469773901),(1987,554003234286264358),(1989,240189082819664412155060797484),(1991,468430992672546863),(2000,468412297619251205),(2007,52232909922372),(2010,563017030409134125),(2021,68725584339004),(2025,572024230267854903),(2026,98530332310453589293457414),(2028,9334872225705158426652),(2031,123709890871453),(2044,77077211823232327721869353),(2047,8412706195643724701849),(2057,68726725025851),(2065,4095636601008636354566),(2068,140203236565190),(2069,57177826205701),(2071,140200014823574),(2076,140203236311206),(2091,9408695262138332397718),(2093,139103590449316),(2100,14610114074992253001772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753631 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ec56c8bdb187d 0x2eaa073c6bf097e 0x1afc25f80fd168e 0x76c073800e83b7) (w 0x1c2a051c01f0146 0x39e30e8385184e 0x182433284210cb5 0x86c14a87ed0c6e)) (q (w 0x39c1fb84650e16 0x132c4be40e7984e 0x23ec00188ee83b7 0x39c0ed8498870b) (w 0x55200fc01f0146 0x722051c14b025e 0x2bec64b40e78432 0x2fa418a830d15ce))) (q (q (w 0x16842fc858d1412 0x155436888fb11f2 0x3a10cc5570aa2 0x266c5d880fb1246) (w 0x2b9c38c43db855a 0x2fa418a830d067e 0x22b42c68a0907b6 0x39c10c8bb9115e)) (q (w 0x56c368861d158e 0x3a5c31440e78aa2 0x2f9210cc40508a2 0xd437b86a9060e) (w 0x1554073840f9142 0x103a073c6d11506 0x12da207c5550da2 0x120c07d828d07b2)))) (q (q (q (w 0xf6c0078ad31df6 0x1afc4cd832b1246 0x15341568ecf1112 0x31d4386840f0c3a) (w 0x314c45340e781ce 0x39c28785171112 0x1f140e240e79166 0x282418a830d026a)) (q (w 0x78209ac5170da2 0x3c6c581c59b96 0xa0462c83b0851b 0x2d14263828d19be) (w 0xab435f80f905c2 0xf660d482b88503 0xa041e284550ae9 0xb845a284c7051a))) (q (q (w 0xa0615686bf01f2 0xa02146c1570235 0x29c42da8d3f07b2 0x3e45a286811462) (w 0xa0638682ad0d7e 0x1f40ba89dd1121 0x143c28b811d0236 0x3b3c14685890a02)) (q (w 0xa3638688710502 0x6641958e691721 0x143c28b889102ea 0x2c0c46043d98a02) (w 0x1c347678e290406 0x13441ec858902ae 0x1c341568ecf051a 0xa3600f88710502))))) (q (q (q (q (w 0x187403e84890421 0x145c44843d98536 0x103e2c483db8a1e 0x1c3476782ad1a7e) (w 0x11f463f86648843 0x214c4ee8e43083a 0x2772220c00f10aa 0x114655286d90a02)) (q (w 0xb6416b8b410881 0x29c407880f5055a 0x2ba4429894b05ba 0x11441c5800f070e) (w 0x5d421083070652 0x3d414082ad02ae 0xf6c37b42d981e2 0x22a4228820306b2))) (q (q (w 0xd6636883070656 0x10841c6829f0405 0x27f415c81a915a6 0x3ffc28085208353) (w 0xd640d481310332 0xa3476783d905b2 0x39c45988710502 0x1c34156801f06de)) (q (w 0x6a60e2800e81cf 0x22aa0e2c5011cc1 0x355a073c01f01ce 0xa061c789a11a4a) (w 0x2bc3d9806f15b5 0x199430882450c7a 0x23aa146c4690cce 0x3e427588f70002)))) (q (q (q (w 0x13e414681890226 0x2cec54387970d1a 0xe2c3298b6504ca 0xcac1948a710b22) (w 0x2d5c5bc8b110502 0x1ae41b08adf172e 0x103a16cc2ad1216 0x55c459811309d6)) (q (w 0x44c14681888227 0x2a1c2a6868d09f2 0x2b7c5cb8b571676 0xca4569832b055a) (w 0x75c0e5831d102e 0x44e538826704ca 0x211c3e186270f45 0x177c2f0842d0c92))) (q (q (w 0x1bdc610866b0da6 0x227c48c85170df6 0x72c08988bd123e 0x29c45698247161a) (w 0xc1c16c82ad0362 0x22d2089c3290656 0x44e15681131622 0xd845bc82811621)) (q (w 0x7c0738113116a 0x22a2073cc8f055a 0xb2447d411384ee 0xa3600388a883af) (w 0x3d6a16cca4511ed 0xe7c1fe43598a26 0xe7e18887ac8717 0x5521ecc3671619)))))) (q (q (q (q (q (w 0x32fc446440f94e6 0x7ae0f586628843 0x35dc34889a71379 0x309c2764441928a) (w 0x1abc3038a4888a3 0xb0615882c08913 0xda2248c54f0f79 0x45416a44ab8682)) (q (w 0x11f45fd411585a2 0x13b61838e20896f 0x22a2184c3090ee1 0x104c4f744f181ca) (w 0x236c189889289f3 0x1576218855c8b23 0x16d646c80a511b5 0x2f0c04d80d31499))) (q (q (w 0x17a61a3810b0f9a 0xe2a2f8c1b11c29 0x19a41fe42b7856e 0x18161a087fe8717) (w 0x292a005c00b01fd 0x3fe39086650d9e 0x3e0437985b105ed 0x95c16942f788de)) (q (w 0x383400d82f70cde 0x143c0008763007a 0x16742b58d0a807b 0x2fcc3d542578b36) (w 0x7040e1869a8c0f 0x189e3048dc68387 0xff228fc55b0a3d 0xef46ef465b8db6)))) (q (q (q (w 0x1abe3c48f7c8cd3 0x317c63e8ce917a5 0x182461846d98d6e 0x1c761a38c508e17) (w 0x1c8a3a2c46113c5 0x178a3a4c6531b82 0x14142c445e3899e 0x24b42ed8a228ecb)) (q (w 0x3dc61d47899dde 0x7be2d281ee8f5f 0x1b4438c855d1249 0x4fe09f810e8abb) (w 0x31ea154c4e90551 0xc8c15d4719897e 0x13d409647bd855e 0x8e26680228f87))) (q (q (w 0x191a1cfc30b073d 0x24c23f6c5650a52 0x3df23ffc47b0976 0x5843fc8ddd061e) (w 0x3df43b48bf2907f 0x21160b08ddd061e 0xc1c45a8a091165 0x159c28189cf057a)) (q (w 0x12fc2808c3f0ffe 0x14cc298852507fa 0x14dc61f4531938a 0x1bac25445278a4e) (w 0x208c77c46eb9c0a 0x22463398bec90a7 0x4ca13bc27711d1 0xebc04641338452))))) (q (q (q (q (w 0x5d40bf832914fe 0xeb415c802b164e 0xae0d68aff00e6 0x8c45738e1716d5) (w 0x2365048a470aa2 0x1c820bac17f15bd 0x8a635b86e30ada 0x22421d7c32d0879)) (q (w 0x6ec04d82cf0772 0x22460ec80348e43 0x22f628189cf057d 0x230662580f90cfd) (w 0x32ea3bfc6790efd 0x20444d415f82be 0xfec2a5820491d3 0x104c6b4420587ee))) (q (q (w 0x170a1fdc56914ca 0xe961d2862f0c22 0x171a02cc05903f5 0x3d3a30bc617034a) (w 0x141a1f8c3f119ea 0xddc0fa42fd85fa 0xec15380ec8a0f 0x17f46358a0d05aa)) (q (w 0x1e9c555876d0376 0x26842f2403b868e 0x24bc26888368bcb 0x36dc23e84f91cfe) (w 0x11f46c644f98a82 0x1db66d6800e8a83 0xf8e1fe845507c5 0x11e1f1845d008d)))) (q (q (q (w 0xf8e4b786911849 0xf8c1d480470ed9 0x13c446540478c22 0x150402343e393e2) (w 0x21c40b28860808f 0x39820b2c4f90b1a 0x11a40b2850108fa 0x115422e83fd0892)) (q (w 0x7160e2858c82cb 0x26822a0c5011dcd 0x594455476d86ba 0x22aa0b2c0470996) (w 0x2e9241bc0470996 0x10c172490b80d6 0xff2496c3e7008a 0x1a2c371892f874a))) (q (q (w 0x13e027871692fb 0x1c5e31881ab0b8d 0x259c17785db1429 0x144c2828ec91482) (w 0x155430f8a47069a 0x188445989a181ca 0x89c4d249c58c5a 0x31324d2c1bb15ce)) (q (w 0x7dc0fa809d044e 0x1bac409818f059a 0x26944408a1508ce 0x155419384f90c22) (w 0x21ac2368e60813b 0x249472b809d0bfa 0x144c2828f5709de 0x21cc6d38a470a02))))))) (q (q (q (q (q (q (w 0x20dc2aa89c5110a 0x27627c862d0c42 0x285421181371cc1 0x119c2fe89a488cf) (w 0xc9c6718925069a 0x1ccc38a872088cf 0x4da375c09b0772 0x16940e28687134e)) (q (w 0x12ec317883711f6 0x17f437541c5808e 0x325c2bf87f1038a 0x3d5c233857d0aae) (w 0x291c28085130a0a 0x27443d88ff1176 0x20dc02384bb09f2 0x276316862f0c42))) (q (q (w 0x14047ab830713a5 0x11c25d88ff148e 0x27604e862d0c42 0x188427c89a110e1) (w 0x245a0e2c837013a 0x3b2452089670bb6 0x71444280e50dda 0x13e4316809d0aaa)) (q (w 0x185c04ec8370c22 0x20042f041c58752 0x17f4233c1bb03ee 0x214a2bec8bb11f6) (w 0x178607285fd0376 0x12444b381b92045 0x1b4470287c51482 0x3942aa85e1122e)))) (q (q (q (w 0x14820dcc0071142 0x22146d381350a82 0x15f400385550372 0x171c2cf818f038a) (w 0x1a9c04e85c30f0a 0x12ec30884f90752 0x27641b8165008e 0x18441d48467115d)) (q (w 0x6e665a88a102ca 0x176411d85d1122d 0x39454282d30922 0x716338866b0ce6) (w 0x144c2828e9f1945 0x6d437986f503ea 0x20ac44281bb1242 0x18840e288731102))) (q (q (w 0x19c42cf8e310b86 0x1a9c0dc86730cd6 0x13e441b86110752 0x290c0fc41b9800e) (w 0xecc31f83e700aa 0x20ac0dd8bed0bbe 0x12820e2c8731102 0x19d409c8a850afe)) (q (w 0x8ee0728ec905a6 0x8ec45081bb115d 0x167c0e288b30c42 0x6e40c78a0f0b8e) (w 0x59430884f90752 0x32720dcc007106e 0x22d431d880f04b6 0x2740b286110372))))) (q (q (q (q (w 0x110c5f741b9858a 0x33a411e8d210cbe 0x71630883a90c5a 0x22a211ec68517d5) (w 0x6e602384bb0372 0x119e02384bb1151 0x21c40728709021d 0x1a2c34287228a43)) (q (w 0x1ec29045418ca2 0x6841ae84f900aa 0x68623383a90372 0x15040d085af07cd) (w 0x59402384bb1216 0x169434586850372 0x21c20d0c6110752 0x24f416844f189e2))) (q (q (w 0x14b409c86fb1112 0x8ec0e08ee70a02 0x13c443888b3115e 0x171c31081a107fa) (w 0x2740b286110f06 0x20dc23385a5000e 0xea427c80470976 0x22d20d0c1b9034a)) (q (w 0x283a04ec1a1013a 0x18440dc809d034a 0x68668285c6813b 0x6e636786f31165) (w 0x197c31f8ecf19c5 0x22cc2808a470c42 0x59425d828d116a 0x7063088047106e)))) (q (q (q (w 0x140435381b91631 0x7040e28047091e 0x22ca0dcc62102ca 0x16f415c83070df6) (w 0x7040b281c50372 0x29a20dcc6210a02 0x16242fe854d0942 0x21bc39b8b6f1116)) (q (w 0x16242a6823c8477 0x14b41fe8e1f0ca2 0x2294189823b0a7e 0x8ee28086fb0de6) (w 0x10142a784a10249 0x16342c48d611912 0x21c44578e1f0bfa 0x14042cf870d1142))) (q (q (w 0x170c459823b114a 0x274435388a90372 0x1ae41d486110e2e 0x13e46fb84bb03b2) (w 0x7040e2883701ce 0x274451804702ca 0x27604e88a2824b 0x21120dcc04f1259)) (q (w 0x230c472889d028a 0x2dac2c4888511fe 0x111c49c863f0406 0x194020808b031a) (w 0xf9c45a8ecf0ae6 0x6e41e0833f13a2 0x11fc09b862d001e 0x170c1d2896f0d0e)))))) (q (q (q (q (q (w 0x3b9c7308b631bee 0x59426584f90d4e 0x184438b8125106e 0x27415680e70752) (w 0x22d2020c0470976 0x10445840659e22 0x1c8a020c047099e 0x286c50e404793a2)) (q (w 0x27606480ce8117 0x4d2064c55512cd 0x1abc1be41258aaa 0x1294072834e826b) (w 0x285401984750fba 0x5162a887648067 0x5520b2c7b10db1 0x109c3bb41558106))) (q (q (w 0x6e63218b6a831b 0x7f416a81bf1819 0xe6465341bf81c2 0x100406989808383) (w 0x117428a41c5891a 0x2e9c2b7869107fa 0x131c58b8d072072 0x17720fec6090786)) (q (w 0x1fbc423823b8c92 0x249c2a9803c869f 0x270a01ecc930b2e 0x1b6c3dd43a98a6e) (w 0x278c1fe4401897e 0x15a436d846518be 0x216c13b445d897e 0xe4444142778ebe)))) (q (q (q (w 0x9dc43d8815000e 0x1a342c784ac84ef 0x119e38187070d06 0x15ec13b87570801) (w 0x100625f865a84ef 0x341f2861d00fd 0x380c3a984190762 0x12fc2008453077a)) (q (w 0x16fc1f5448f8a62 0x1cc43ce807f07ca 0x1064247800d0906 0x114c25a87530016) (w 0xb143198401077a 0x2e25f8277020a 0x140c23386fd0641 0x114c2b387a11d0e))) (q (q (w 0x1fe00584bf077a 0x100429b832d0e0d 0x44c005c00b00fe 0x1a0c56288b080ff) (w 0x1fc26585331352 0x2e03f800b051a 0x1fe352832d0579 0x35cc24a89fd0cfd)) (q (w 0xab46e64277889e 0x1ae427482dc851b 0x156c21b4321855a 0x2012178c2f10c82) (w 0x72445044018c12 0x37606e872e8833 0x227221bccc71191 0x2322229c3db1172))))) (q (q (q (q (w 0x29448044679526 0x323c465448f91ea 0x30a459844958016 0x1fe41fa8135073e) (w 0x1b440b48cbb028a 0x12862ab8c36826b 0x3c4fb83c51a89 0x13e44a58b5d184a)) (q (w 0x22a423d84bd0402 0xc743e18dba896b 0x1aac6b6800f0656 0x2282274cb29135a) (w 0x346439244f18422 0x32c455445038ad2 0x140c589832b060e 0x229c01085950efe))) (q (q (w 0xb0c26181211166 0x12d445488ab0306 0x60c763800e896b 0xcac15c45038986) (w 0x12d428188aa8a43 0x3afc3e344b59152 0xe1e1c38ce68a07 0x228229bc5950e45)) (q (w 0x694450453f8536 0x12d44a985a2834b 0xa241cb44b59152 0xe5e27184e88513) (w 0xae42ca838714e1 0x22bc0dd81f7031e 0x2b7c35b88a103fa 0x308404641fd80aa)))) (q (q (q (w 0x25fc4578a9b0b12 0x3b1c6e584a102ae 0x22d4453800f0a1e 0xe5c0fe84c710c2) (w 0x1cc263806900f2 0x22ba03cc4b51152 0x236034800f1b96 0xafa0fecdcb001d)) (q (w 0x3c35483878562 0x1cc03481fd0ed6 0x22842fe808c872f 0x22a403c83970042) (w 0x2ec41af81a88043 0x1a445180f90b6e 0x86454802100e6 0x131c45e881d07c9))) (q (q (w 0x163422480f701e6 0x22bc0dd89330766 0x1dac57f815701b6 0x332c1ed88a10056) (w 0x39c45184c713f2 0x2a3425a88a90042 0x332c57f83db02ae 0x12d401084c713f2)) (q (w 0xae45489f71152 0x1aec6698c55164d 0x3dc01586090786 0x474454802101ce) (w 0x8601088a9098e 0x18844568a03115d 0xaf40c7868f0e06 0x294413586270572)))))))) (q (q (q (q (q (q (q (w 0x10f41c7882706da 0x323c35288a1106a 0x22a401088b3065a 0xac35b865c8057) (w 0x8645480211166 0x26fa015c2030b11 0x9fc0d180799346 0x131c03e861d13b2)) (q (w 0x22a401082011362 0x23607c8b448043 0xc12010c0211161 0x132401041a9855e) (w 0x640f940219152 0x9ae3b18c928033 0x1db213fc67b160d 0x42ff88a1033a))) (q (q (w 0xc164568021114e 0xaf43548d3f0572 0x884595838e86bf 0x1864740439786ba) (w 0xe6424d43e59162 0x1dac182818f0b72 0x6ac0ce88ad0c96 0xd7c13f82af072e)) (q (w 0x10f615c894307ca 0x198433283dd0935 0x6ac1208305087a 0x9fc4a18817072e) (w 0xf941af82af0572 0x23ac229802a860b 0xd6c458402b8dd2 0x366c69f802106bf)))) (q (q (q (w 0x840ab860c872f 0x229c492833f071a 0x127c767829b0402 0x80618288ab0042) (w 0x6645f08b5112c1 0x205c14f82af0406 0x18345f18021093e 0x66636880210fd2)) (q (w 0x1a5478b8c0b1b51 0x229c3558d3f09a2 0x3b3c15c82010332 0x8424f83051156) (w 0x22c20ccc305116a 0x66640f819901ce 0x25a468e8e43114d 0x1a54157836d14a2))) (q (q (w 0x20d4647807f071e 0x6644598c930d4a 0xc1415c827f0042 0x2c24157839680ff) (w 0x1fe15c807f0306 0x2d7456f82050af1 0xcb4010849f0206 0x326c26b81830656)) (q (w 0x34d403f811b169a 0x40e26b81831566 0x2c720c1c0031161 0x1bea0ccc8b10d3e) (w 0x1b8c791879707b6 0x19842b889b90c42 0x29c43298d7114aa 0xcb4459832b060e))))) (q (q (q (q (w 0x17dc6e98021093e 0x440b832906ba 0xc7401084870332 0xaa0ccc10300fe) (w 0x35c452a854d0082 0x29c41ae81750ca6 0xcb445983290656 0x205c0cc810300fe)) (q (w 0xaa100c07f063a 0x15c427b83df12ea 0xae2a68dc51dd2 0x18f42e0877f0a6d) (w 0x35c43d9802b0cca 0x29c41ae81750ca6 0xca41958021093e 0x40c03f832d1166))) (q (q (w 0xc7440b82010332 0x80c455402b80fe 0x22ac19f806482eb 0x22cc010849f1592) (w 0xac081807f065a 0x2e842c4406582fe 0x22ac24f8ecf0c3e 0xac19688b30042)) (q (w 0xcac081806502ea 0x205c1ca833f00fe 0x25fa0bfc07f063a 0xcb44598aa50a2e) (w 0x5fc45588b50042 0x40c03281750056 0xbf4010c07f0656 0x39c010402b9162)))) (q (q (q (w 0x17f400040218056 0x19603388a08057 0x2282033c61b1141 0x3dc08e407f8eea) (w 0x5fe10688a08207 0x3a0ccc9ff1141 0x40e2638aef0206 0x15bc49f868b1649)) (q (w 0xecc0d88f288403 0x80e07285eb0bda 0x2f5416a83b30be1 0x394101823d067e) (w 0x1052101c6b50c96 0x2d4a102c7230de2 0x10c4555420d81f2 0x19bc49a8fd3047b))) (q (q (w 0xb740e58a728537 0x14642ae42fd855a 0xc50483058a12 0xc7645588b51166) (w 0x3c041806d0155 0xb7407a80f104ca 0x2d4c1b6c2fd15fa 0xab419a8a7313a2)) (q (w 0x131c4c6438d8d72 0x229c00e80011152 0xe3415e8d3f0d52 0xdb21c6c861055a) (w 0x29f43738a7313a2 0xe34458869f1b36 0x1ae4156888910c2 0x55c0b081691c3e)))))) (q (q (q (q (q (w 0x132c1e8436d86de 0x2c623180b0871b 0x361c2358a2707f9 0x98427e8b0e872b) (w 0x53449c88590436 0x340548463081e 0x216432340a98a6a 0x2cc05480ad0112)) (q (w 0x2eec05140898a6a 0x28e10e8335010e 0xf8445480f91635 0x37c42fb88ab114e) (w 0xab4147819d0422 0x34ba03bc07702ae 0x146c0ab800f12e2 0xdb403b8b5301e2))) (q (q (w 0x5cc007407790e2 0x23a40ba40a99112 0x51c07c82d705fa 0x1c415c811716e6) (w 0x55c15681a31596 0x3c473440ad8d72 0x146c0ab80ad001e 0x2b40ae8860815b)) (q (w 0x22a203bc87100ee 0x133426c80ad86be 0x7840288af11c7e 0x2ce35c8b45205e) (w 0x17ec0a3c1bd114d 0x34bc45684cd09b2 0x3c4454800f15d2 0x218405980f901ea)))) (q (q (q (w 0x55c0ae88ab115e 0x1dc450887106da 0x15413d81f8829b 0x25c4697812110c2) (w 0x27442fd82dd0362 0x3c57482e3115a 0x222405980f501e2 0x1ae415688ab115e)) (q (w 0x21c403b814d1142 0x222203bc15706da 0xff2059c07702b2 0x1c9c2b2856b0162) (w 0x355c1b3826504ce 0x24dc39440b183c2 0x55c05882e0829b 0xab405987050d72))) (q (q (w 0x25455040b180ee 0x14a429c83fd08b2 0x13ec3234095810e 0xcd4043809502a2) (w 0x3600689d106ca 0x44548ab50729 0x22c404485fd114e 0x2dc402780450096)) (q (w 0x22bc058800d05ca 0x55c15688a10e0a 0x1bbc05980770d72 0x59c45586b90166) (w 0x11642cc400d80ee 0x381c27f83fd0ad6 0x2b5400780c3018a 0x2d7c04481468097))))) (q (q (q (q (w 0x22a402580490086 0x17f474088b0809f 0x2b0c45840958bee 0x229c05580031382) (w 0xd940448335010e 0x13c024804313a2 0x228404a88a90096 0x28c6a84049915e)) (q (w 0x14a429c83fd0ad6 0x1a7c71a404b855a 0x33ac0e58320809f 0x13c4588003114e) (w 0xab4454804b0092 0x28cc6c38fde8093 0x1c1402480a313a2 0x4140b3800d1156))) (q (q (w 0x564444815700ee 0x874023400d80ee 0x940a5827f1a1a 0xab41ec877b14e6) (w 0x192c39f81d90d72 0x1f3a023c00d02ae 0x2e2c086867d16fe 0x11c0e986b9055a)) (q (w 0x24a415c4047801a 0x1261b389d114e6 0x3f7c32b856b0e55 0x12e664814f0cf6) (w 0xff4703870910e1 0x196439385650ad6 0xaa4024804b14e6 0xab402380f10186)))) (q (q (q (w 0x76435c815706de 0x5644384047801a 0x133469740499112 0x5740018861114e) (w 0x222445888a9001e 0x3c4025c04902ae 0xab402380490b96 0x1caa023c00d0912)) (q (w 0x3f7c09786570dca 0x13e04181550296 0x13c53986590e4d 0x3c38280a313a2) (w 0x3ec07e804910e2 0x55c02380f90ad2 0x22aa023c00d0d72 0x1de07c804f9c3e))) (q (q (w 0x4ba043c047009d 0x3ba40a58bf906ca 0x9fc5c88759004a 0xaa45398ceb0ef6) (w 0x21c07889cd07b2 0x340ec8157055a 0x22aa012c04700ee 0x9402380779512)) (q (w 0x2f14510887c804b 0x21e2b48b16808f 0x22a4001817b114d 0x122438288b1010e) (w 0x21c400680250ea2 0x22aa043c04f0092 0x104c54f80899c3a 0x1d6427a823f0a8a))))))) (q (q (q (q (q (q (w 0x1dec28589c11252 0xab403b89cd19d6 0x40bc0b6875102ae 0x945a9821d1696) (w 0x3a2c7ef4077801a 0x1d4435c850b0dce 0x130c025409596a6 0x122433f811b018e)) (q (w 0x1dc04a82ad0b96 0x55c0068025010e 0x1cfc096404b86de 0x87403b80950096) (w 0xdbc006802516a6 0x130c056400d82ae 0x2182012c4cd09b2 0x2224007815d00da))) (q (q (w 0x46c69a812101e2 0x2b2012c02502ae 0x3ac08d84c3099a 0x1262012c02502ae) (w 0x1b1c45889fd0222 0x1262012c02501f2 0x484266811701f2 0x13644588157004a)) (q (w 0x960ab80250242 0x38ea025c4db1161 0x229c236844f103a 0x22cc4c88001094a) (w 0x58476786e10152 0x12c45a88ab1152 0x3c57480891a5e 0x36c07c80f501e2)))) (q (q (q (w 0x940068157055a 0x55c71480888097 0xa2a012c04b004a 0x2734459404b84ca) (w 0xb9c321869a80db 0xcfc1b58b6b15ca 0x3f44578681168a 0xdbc156802d0d2e)) (q (w 0x782016c8b50da2 0x1de00188a90802 0x1dc4918db9001d 0x1de00188a90b6e) (w 0x1dc07d8dd7001d 0x55c1b7836b0606 0xc1c00188a90e0a 0x18fc374857b063a))) (q (q (w 0xcfc492854d16d6 0x22d4012887100da 0x2c4c0554077801a 0x97407d800f0106) (w 0xc1c03b8b4504d2 0x15ec0ab833f063a 0x22a401686e90e0a 0x94438806d0006)) (q (w 0x141c5044077801a 0x22844c88501031e 0x29cc49181550572 0x3c59f80830096) (w 0x1a0416e80fb0362 0xc454802d00ee 0x1b43828157055a 0x3445a802510e2))))) (q (q (q (q (w 0x14d417e8b5a805b 0x229c35582ad057a 0x156428f404b805a 0x1034025833f124a) (w 0x22a41838a091eae 0x229c3558ab1057a 0x15ec09882ad005a 0x3600688b500da)) (q (w 0x229c29a84cb092d 0x1a1c35f88a90006 0x94027800d0cf2 0xb6012804e801b) (w 0xb4025caed1161 0x360128049001a 0x9631184070ba5 0x229a016c531114d))) (q (q (w 0x414036822f16c2 0x20bc45886e11152 0x2cfc61340499166 0x12445580350dce) (w 0x1afc352836f055a 0x20bc45886e11152 0x882024c8a11166 0x7240ce85a7144a)) (q (w 0x2d143a88a1d14c2 0x2e0400780fb0906 0x22a435f80491336 0x1a9441788b10dc2) (w 0x2782024c2ad1166 0x28d203bc4650c22 0x27445e889730ada 0x20e35287d318be)))) (q (q (q (w 0x21e465800713b5 0x21d204ac09d1e0d 0x51460e409d9982 0x187445040a381b2) (w 0x2ae53b88a08153 0xb02056c02115c5 0x183464940b18d56 0x30e2658a788167)) (q (w 0x2512062c4c70cd1 0x130c1fd40c789a2 0x4361b18d5281d7 0x324a08bccb91925) (w 0x8439e411b9f02 0x4be0208546825b 0x23020a2c2ad02c5 0x190c2e641478042))) (q (q (w 0x53e3558c0a8297 0x9da049c0931925 0x13e414641558042 0x22e37f808a82c7) (w 0x26da0b6c3b505e1 0xa4445041738b42 0x5ee0ce88a082eb 0x22820cec2991141)) (q (w 0x182c45041bd8c26 0x84614e88a08393 0x228212ec2851141 0x1f4450407b80f6) (w 0x1c603888a080fb 0x2282035c06b1141 0x72c45041a38346 0x7360e688a08397)))))) (q (q (q (q (q (w 0x22820e7c1cf1141 0x74c45041d583aa 0x69e0d388a083a7 0x228203ac0751141) (w 0x74445041ff83fe 0x82610488a083a3 0x2282103c2071141 0x82c450420f841e)) (q (w 0x77e0f281de8417 0x7820eec1e503b9 0x7940d741e183ca 0x7960f282a0835f) (w 0xdf2134c2f71925 0xea018c3810062 0x188409c403b854a 0x131c03e83e884ef))) (q (q (w 0xa2e35c88b4850b 0x1792146c1d1001d 0x98c0ee428f86c2 0xa661568d3e8523) (w 0xa8a14ec6ad1589 0xc6a150c1670956 0x94414d42a39852 0xa6e16882d5054a)) (q (w 0x163421380a70495 0x2a645238aae814f 0xaa60b98c868497 0xca160c0a70b11) (w 0x29043e28327085a 0x369c30f84ef1cae 0xa6a019c6d10aaa 0x1b441a38fd31f6a)))) (q (q (q (w 0xb4603e820e8537 0x722171c4650e31 0x1a2c2f585f503ba 0x13c2172cb250c96) (w 0x97411042e782ea 0x2a41f542f182ea 0x1c43c42f780fa 0x1a4c40d42fd910a)) (q (w 0x36c16d82e1067e 0xc6e35e81d30c2a 0x4a218ec9bd1aed 0x1ffc18e8d070a5a) (w 0x26bc1b381e08253 0x3c6e582b518e2 0x474039807d00d2 0x49c621407381f2))) (q (q (w 0xc7676c81e0824f 0x3a190ccdf03c1 0xb7219ac07500d6 0x34ac55c803f03c2) (w 0x8435c82ad0532 0xcfc5fc403f8d56 0xa0c3488ba683c3 0x19cc64c8c228507)) (q (w 0x6ec5d48bed0c7e 0xf1c0ea857686bf 0xdb60d1844e86cb 0x2ba1cac0670d95) (w 0x83c1f6823f0836 0x117c1fb80a90422 0x8fe7aa8806815f 0x268a1cbc1a30571))))) (q (q (q (q (w 0x1aac21a43d18906 0x13c43e8817e87b3 0xb6c0e5822087b7 0xace56789d10566) (w 0xf760e981c9041d 0xf7e253842b0949 0x9d457082cb1955 0xf960338ac087c3)) (q (w 0x2752055c6b30155 0x8e410443e980ce 0xd240dc43eb85ba 0x2de414082dc8373) (w 0x512140c361055a 0x5161948a710396 0x1c0450e84130e91 0x1a9436e86331c8e))) (q (q (w 0xff432982288693 0x317c35b8349143a 0x313a1fbc6cd06c3 0xd721fdc56d0902) (w 0x192c1b2440182f6 0x5ec27843658152 0x1160e680450442 0xe3a203c22907f9)) (q (w 0x31c081440d92ca 0x1c3a063c47b00fa 0x29b2081c1c9039e 0x99404b440f8376) (w 0x130c73d83cb0fea 0x5e2b383c9002e 0x23640058c8f1191 0x9964128984812f)))) (q (q (q (w 0x104e0de81a50116 0x106e6bd8977001d 0xe9c2a583fb07b5 0xf144d18aeb103a) (w 0x12fc05482f700fa 0xe9e0bb85c908ca 0xff461f865114b1 0x15a46ba85390a52)) (q (w 0x10ae33c869c87f7 0xda0f2c25f03c9 0x192c64e80379476 0x10b60be8e6c84bf) (w 0x15a46c3878d0e49 0x36c0a6443d8d6e 0x103c16a83b30c7e 0x5362b481bb1ff2))) (q (q (w 0x1662022c0450411 0x361222cc5250aca 0x72429f8c9d082a 0x1ca222fc64b0e7e) (w 0x1ad417285f5009a 0x2c94345864b126e 0x18dc33242e58ad2 0xf241fe846108c7)) (q (w 0x20f42cd42e585ca 0x132c061846508b2 0x116638988c88187 0x25ac343868d0e45) (w 0x361c393856507fa 0x28f4221857888db 0xe2653c859b0712 0x1b9a240c071001d))))))))) (q (q (q (q (q (q (q (q (w 0x3f42db449781e2 0x27ac46c40fd83a2 0x232400088ca8937 0x12960bd877a8943) (w 0x6dc15c839909d9 0xff20dbc1bd034a 0xaa43da44b58692 0x3d847a780cb01a6)) (q (w 0xb3c10c813889af 0xd141c082730492 0x163421387770f5a 0x307c2c48a9b1ac2) (w 0x120427842198a1e 0x1dec3de825d008a 0x6943548387037a 0x9ce60a83508493))) (q (q (w 0x70e08381c305a9 0x22a21a8ccff1431 0x194407f44818006 0xd4207fc3fd0a02) (w 0x308a1a8c6b70ad2 0x1a3425644e98c7e 0x13d654e800e89db 0x1c1c2b686350465)) (q (w 0xcec62f854307fa 0x149c1d3433b8f0e 0x11946ba859b05ee 0x22a21d3c4bf0ad2) (w 0x213c11d44f78002 0x45c28780a68477 0x9c427944f99926 0x169c1fe856d04e3)))) (q (q (q (w 0x1a9462f812f0692 0x13ee45984f38d6e 0xf6c27ec1a3001d 0x47427fc0f701e6) (w 0x142603e84c70a0f 0x2446b084d7155d 0x2740b38cb9084e 0x233421b850910ea)) (q (w 0x1ca04ec6e90002 0x32c6404073898e 0x22b45c6817301a6 0x3428781b710e2) (w 0xb9e0bd82e6836f 0x27403981b71155 0x22bc38684fb0152 0xb14284409d914a))) (q (q (w 0xfc20dbc0a910e2 0x109c5578f610036 0x180465c8a9b1ac2 0x1c340db816707e3) (w 0x25020dbc50f0002 0x13fc1cb84af07a2 0x8ea1e8c07d098e 0x2e344b687ad0fe2)) (q (w 0xc1c1e888810b42 0x35842a68427014e 0x307c00085890b1a 0xb14054870d0a1e) (w 0x131c27f811e8477 0x55c027811f80fa 0x6dc16280a90476 0x32c15488ae8477))))) (q (q (q (q (w 0x6dc11d816701a6 0x27445584fb0a1e 0x2a42848876813b 0x13dc04e88a48197) (w 0x51e2b48146813b 0x1aa40dbcb210b89 0x21c21e8c6210477 0x34444e43a7874e)) (q (w 0xe9c1fd8c3489af 0x50a04ec09d074f 0x50e36088e90b22 0x10641f581cb14e5) (w 0x106615681bd034a 0x141a04ec09d09ed 0x141e03e84c700e6 0x142643a804f0431))) (q (q (w 0x220451685f90832 0x2742fb850710fa 0x141e27988b30d6e 0x11a40578c3f05ed) (w 0x47c27f894f0316 0x2be03e84c700e6 0x143c18980a71a25 0x2bc43e804710de)) (q (w 0x22cc04e85f70a0e 0x1cc06540af89e6 0x22aa039c0af10ee 0x2be082804f0432) (w 0x2abc12585b11ec1 0x143c2c48601084e 0x16a467c863902ce 0x1c3445988a3015e)))) (q (q (q (w 0x106400e40cb893e 0x27435b84f30196 0x17e40a940cb80e6 0x2be26b88a3015e) (w 0x32c05782ab0039 0x229404e807309e6 0x143c4e44073874e 0x682057c90511f6)) (q (w 0x23e2065ca750732 0x75c6e8811f8bf2 0x142443e4153814a 0xf20d0c5a90492) (w 0xf6049826b0036 0x3bac01e811f11f5 0x109c0e243a78c72 0x180423780931972))) (q (q (w 0x2334465850f02ce 0x135e0b38218838b 0xed42dd882d0abd 0x3a4c5458093076e) (w 0x71405784d711ee 0x1c341d385a90342 0x12945a940af8262 0x13c20d0c6b9168a)) (q (w 0x68c3bd83b584ba 0x68407a80f1001e 0x74408040f180fa 0xacc4cb82dd0352) (w 0x9fc15c817b13a2 0x32e42a680a7060e 0x106431c850f01e2 0x2bc35c82ad001a)))))) (q (q (q (q (q (w 0x2742fb81531166 0x4bc08f40af80e6 0x32a078c0a503ae 0xbc415782bb060e) (w 0x1f445584f108a6 0x40635481a51166 0x47e43e821910e9 0x47c0e284d705e5)) (q (w 0x17dc2d48101008e 0x58416040479166 0x18e41d384530626 0x2dba023c8b3008e) (w 0x32e40538313136a 0x34155863908a6 0x2bc07888b3008e 0x12044528073013a))) (q (q (w 0x2572023c8a700e6 0x8e4103407382c2 0x1441ed409d85ae 0x1ec278405182fe) (w 0xc1c1e8407b833a 0x82403581e2815f 0x2a408680f189e2 0x14fc1c784010a7e)) (q (w 0x11a40c4410181ce 0x194c52a8667165e 0xcb40108adf14e2 0x404086c3290656) (w 0x11e02380a90a7e 0x72414283ad03f9 0x40659981d50786 0x131c08fc4390a29)))) (q (q (q (w 0xf0c32586270392 0x349a0a9cba70d22 0x2c94345825f127e 0xff20c4c73f0ad2) (w 0x67632582290402 0x68662f8349080d 0x2ef4165809f0701 0x59c22583f50ff2)) (q (w 0x684459409f889a 0x1ad40e2c64b0353 0x3d0c51f81e083ab 0x198c136817504ba) (w 0x109c5578f4f0c42 0x162454d84490a9a 0x192c38681670c02 0x21c20bac50f0392))) (q (q (w 0x75424f817502a6 0x83a0a9c047114a 0x5d60e4825d039e 0xae20a9c1531155) (w 0x382c4e8817b07d6 0x72435a82ad03a6 0x58418984f8839f 0x44c459403d807a)) (q (w 0x3a0f0c15303ab 0x40c6bf8221056e 0x6943548cad03de 0x72435a85a50602) (w 0x73c451410386ca 0xf445441e3808e 0x22940f0815303c6 0x1124604403d9156))))) (q (q (q (q (w 0x197464e81571166 0x14fc0e488ab15be 0xf602386b5007a 0x50a0a9c7350969) (w 0x5bc102815702a2 0x197c31080030d82 0x91418182fb08c2 0x197c178841d0b0e)) (q (w 0x118420a8a3b04be 0x22cc0818ce507fa 0x72439f818902a6 0xf402386b50c96) (w 0x229c023803d08be 0x1a341d9835e807b 0x11e35b84b1095e 0x1b5423c410381b6))) (q (q (w 0x14f419f84e88287 0x228a0a8c1bb05aa 0x1a341d14153801a 0x15a41fc81510766) (w 0x11e2b4804701b6 0x5420f0c2af14b5 0x13b2081c5fd0206 0x1adc7fc81030766)) (q (w 0x130c0a341038bfa 0x17f425f8046828f 0xa9c2398676808f 0x4243c58e9c82a3) (w 0x305a06eca8f01ba 0x78e16a82d3054a 0xb34425852303f1 0x7f643388b283df)))) (q (q (q (w 0x8065ff8bd1010d 0x22cc451833b1111 0x1e644ab42059152 0x1a941008383060e) (w 0x81445981610262 0x80619f8c931156 0x22cc2d687d30419 0xfdc45942058e1a)) (q (w 0x22a41028207806a 0x20a102c03d1926 0x1604102890906c2 0x20e3868c931152) (w 0x391446742018402 0x55c5038088840b 0x81610288d0841b 0x17f444088551219))) (q (q (w 0x764141887e841f 0xf42ff86b7041e 0x8661888432841f 0x2f1c7a780131129) (w 0x93c55781f503f2 0x2a6c2c48baf084e 0x228c006858d1ac2 0x143c01e870d183e)) (q (w 0x22ba11cc201093e 0x17fc102820f1122 0xcfc24f82390bfa 0x764456420f807a) (w 0x32cc01e4239915e 0x17f42ff8238848b 0xf410788a309ee 0x24140ec8902841f))))))) (q (q (q (q (q (q (w 0x22aa11cc5fd0bfe 0x295c1c9420f841e 0x237a12fcd250b0e 0x21d213fc3d71c8a) (w 0x2cda141c8c70042 0x1a02142cb971cbe 0x9fc45742b781f2 0xb0614288a484ff)) (q (w 0x143c10782cd9146 0x2f4a100c8ab0402 0x1adc5e88c5f0692 0xcfc16bc8b3041f) (w 0xbee3028ec485e7 0x4c17d83111c5d 0xcee58581bb03ea 0xd7e28787791c41))) (q (q (w 0x2a6c2c4818d0b19 0x1eb441d835f06e6 0x143c1a283410c0a 0x22bc40788ac831b) (w 0x1bec11681f50362 0x143c19d818d0622 0x8b601e820105e6 0x2d543618f6702e1)) (q (w 0x6ec2f78c650b42 0x7ec002806082e3 0x40ac0b085b301ae 0x143c1c18e210df6) (w 0x35a002c75d0e86 0x1b4c2d58fa102a2 0x109c3b8824b178e 0xc4c1b985890b1a)))) (q (q (q (w 0xd04302875d000a 0x8642f9850f068a 0xbcc287849f045a 0x632002c03d0402) (w 0xd463085a90622 0x804179849f000a 0x2ed44574005807a 0x35c05c82d30362)) (q (w 0xe843f5876718c2 0x584337801b0812 0x35847698e210df6 0x17f42ff818d0622) (w 0xf4179850f000a 0x2b4417d40058402 0x1861a283410f46 0x23e40b08dd11125))) (q (q (w 0x18411586c30706 0x2c2c0dd81f50026 0x324c0fe88b30bfa 0x80401e833f0e1a) (w 0x1427b4061800a 0x23ec40788f882a3 0x2e416983df0362 0xe843f5876701ae)) (q (w 0x19b400d84091302 0x3f2c37d81610cde 0x35847698c611c42 0x17f42ff818d0622) (w 0x14030850f02a2 0x22a2002c201007a 0x18619f8c9305ae 0x388437d902b0f69))))) (q (q (q (q (w 0x15c5e541518a1e 0x33409e872d1536 0x1e3c40687cb062e 0x7e40cd878b0f26) (w 0xba428787e503ea 0x6d460b405782a2 0x1bec33786d50b66 0x54628786f71c42)) (q (w 0x63615380b905a5 0x6d618b8dd501ad 0x92c55785b3178d 0x4f4540858d084e) (w 0x1f940fa818d036a 0x17cc01a815105d2 0x143c81580570b52 0x102411a835480af))) (q (q (w 0x40ac0a8ce210df6 0x6d610982150a1e 0xe841f780910ac1 0x1f543ed87e31052) (w 0x8c47a7892b06aa 0x143c81581b503f7 0x2e4a0dac213042a 0x15c0da81910c4a)) (q (w 0x6c3da40578a1e 0x6d62878e210df6 0x50409e80a1131d 0x1e3c40687cb062e) (w 0x143c0f8819b0f26 0x4244c340a18bfe 0x1ed409c413d805e 0x4f42c182d3091a)))) (q (q (q (w 0x94c05081f3031a 0xba428787e5182e 0x28602b85ff036a 0x6206ac0d51819) (w 0x28406a81b30022 0x15c2ff81b505d2 0x143c38681508023 0x1c340fd803d0bfe)) (q (w 0xf42ff849f0a1e 0x388200cc213042a 0x6c49540a18036 0x4400c80a10462) (w 0xf4386849f00ae 0x18428780050402 0x15345fc88ae8023 0x210469c80910b0a))) (q (q (w 0x3af437981390d9e 0x1c340da87e50f6a 0x17fc2fe850f067e 0xf4135801b0002) (w 0xeec33788408033 0xe841ef84a70236 0x1f5c3f187f31096 0x84c1aa87d50fb2)) (q (w 0x17fc00d8019042a 0x4237826b0bfa 0x1403080111152 0x16100803d0e1a) (w 0x1bdc37a85191a1d 0x1600288aa8023 0x1419f897b1165 0x15e00280031152)))))) (q (q (q (q (q (w 0x1861c18abb0ded 0x2ebc1278bd903e9 0x1c3403083070616 0x1a3c33d8057007a) (w 0x1b8c1fe84610d9e 0x361c2b486b70e4a 0x1202bc005067e 0xda02bc0570902)) (q (w 0x192c2c3870b0c12 0x7c472403788ca 0x10b4437406191aa 0xe94467409190ee) (w 0x21da06ac68b0cf6 0xe9446f411b825a 0x1a2c33d80d5003e 0x361c39286e307fa))) (q (q (w 0x22a419f86b70ad2 0x35600280570006 0x2382096c5011ae9 0x93c74188d10502) (w 0x1bdc18382e904e6 0x18fc38680d5025a 0x192c03087250d9e 0x25ec35b85690e4e)) (q (w 0x15c00188a9067e 0x4b43794057800a 0x22ba030c3ff1a1e 0xff445980610bde) (w 0x18fc32586cf0dc6 0x25ec2b487270e4a 0x22a401e8d870d6e 0x18619f8341068a)))) (q (q (q (w 0x130c0ab8bbf0121 0x18a42c985991086 0x1bdc37a85010a3a 0xaea048c46107fe) (w 0xe3a06ac8df0356 0x24418380d5052a 0x1b3c347867b007a 0x361c39286e307fa)) (q (w 0x22a42b486b716da 0x10b419740918006 0xf42f788e101d6 0xff4393864b0c7e) (w 0x15a435b87250dc6 0x2446c380031152 0x22a44bd88b30123 0x14001805700c2))) (q (q (w 0x19ec4be4057867e 0x15a40c48725121a 0x17dc6c3803d0d6e 0x18401b838480c3) (w 0x2db201bc03d0bfa 0x22a4030c6b70ad2 0xc01b80570446 0xe02002c33f000a)) (q (w 0x356002805782a6 0x228c4528331051d 0x3ae35b88b31c9a 0x228a096c0d51149) (w 0x4b4455850f050a 0x3c12075c0d501d6 0x4b68158b0b005e 0x394a09ecbb3115d))))) (q (q (q (q (w 0xb5431f83b301b6 0x1adc0dd840f18d6 0x45406d820c8283 0x141c0804f2056) (w 0x546075804f807a 0x6ae5e881411825 0x1a2c371892f0069 0x1c9444086510cf6)) (q (w 0xf447080210e4e 0x22ac4f381b58d6e 0x54401e80010282 0x3020a0c00501d6) (w 0x103c63584290baa 0x2292060c0010376 0x55c06088af04be 0x143c81585890b0a))) (q (q (w 0x153401e80050e1a 0x15b42b783fd07fe 0x54416b81411156 0xd5c45240c181d6) (w 0x30400280570e1a 0x18fc20788ae80af 0x1b7401e8809164a 0x15b43cf8a8881d7)) (q (w 0xa42075cc5f01d6 0x15a0a0c80f133a 0x18fc207404f809e 0x2b445988e11012) (w 0x71401e82070e1a 0x6a2056c6b70002 0x2b635b80ad0e3e 0x3afc24685b3050d)))) (q (q (q (w 0x1f84066866f0272 0x31ac09682cf03ea 0x4242878b0b0376 0x2b435b813d1616) (w 0x33606d803d000a 0xd745ac844908c5 0x1c7c452858507fa 0x3342a6856f0ada)) (q (w 0x2b4287902b022a 0xf406086b7000a 0x22a4455804f00ae 0x3ac451404f8002) (w 0x22ac00688b31152 0xe041bd83070622 0x15e0278001000a 0x306041850f0599))) (q (q (w 0x2292066c0571156 0x2b416b40eb86ba 0x1bca056c0011152 0x6d2084c6f70462) (w 0x22ba096c8a917f2 0xb3c0dd80eb0b0e 0x143c084866f0d9e 0x13c1118005015a)) (q (w 0x22ac066803d00ae 0xe040ab8d64809f 0x15e27b8005009e 0x33608281470505) (w 0x33408d83fb1871 0x15c00088a90ad2 0x10b422c40eb809e 0x10f406680eb172e)))))))) (q (q (q (q (q (q (w 0x402b88a90ad2 0x15c45240cd809e 0x334386835701d7 0x6ac1118090819b) (w 0x4454856900c2 0xd8c1724061807a 0x1cfc075835d1a4a 0x53403088af0c96)) (q (w 0x15c45480cd058a 0x1401e8001009e 0x15e01e8cb3009f 0x24445d3867d02d5) (w 0xf42ff85f71c8a 0x17dc13f820480c3 0x24601e85ff0bfa 0x17f446880e711c1))) (q (q (w 0x10fc3c640cd807a 0x279c63490290b0e 0x9a2075c8c7119e 0x15342a98bf90d9e) (w 0x9ac81483b30946 0xf5c46e88df0a1e 0x11bc64985f701d6 0x46e0a088ce81d7)) (q (w 0x46c09ec3d71149 0x17fc2fb809301d6 0x33404888a9007a 0x35602780d50123) (w 0x3ae09c8ebf1a1d 0xb3c123866f0cea 0x203c4ce81b103ba 0x20c401e414d858a)))) (q (q (q (w 0x143c188814c82a3 0x1b340d888b31d3e 0xc1c1228151101e 0x22ac2ff800506f6) (w 0x53606a803d009e 0x192c112862f0339 0xd4010887e82a3 0x17dc24f815111be)) (q (w 0xb3a0a8c03d0bfe 0x1aa40d8878504ee 0x143c1cc88ad101e 0x5444548c9304d6) (w 0xb14455814d00ae 0x13c2ff800501aa 0x1bc4284005807a 0x3bec20d800f030e))) (q (q (w 0x12fc6b2801f19be 0x2434468856907f6 0x13c01e85fd070a 0x119432240d5800a) (w 0x17dc06a864b0236 0x13c01b803d0bfe 0x50447c40d5800a 0xb1402b81890237)) (q (w 0x14001803701aa 0xf402785f70bfe 0x3f641838ddc800b 0x16a438688d50d9a) (w 0x27443e988b2806f 0x22ac16b833f006e 0xd7c1bb898e806f 0x1eac39c880d1076))))) (q (q (q (q (w 0x22ac027c50f183e 0x9ec2d4826f04ea 0x30401b8005007a 0x1c7c13840379156) (w 0x1a941a481a107fa 0x22cc02bcc5f041e 0xdbc01b85a70d6e 0x20340a98bca8183)) (q (w 0x13c60f8cf915c2 0x9d4137827b0a1e 0xf406088ab01ab 0x143c16040c1800a) (w 0xf40a6c0350506 0x30404188ab0002 0xde00088a9006e 0x11a477e804f122d))) (q (q (w 0x9ec137827510d2 0x17fc48680cd120a 0xf401b85f70bfa 0x13ea01bc00504da) (w 0x2b2041c4f706de 0x20c454803705e6 0x22ba041c8ab0002 0x9bc0278cf902e2)) (q (w 0x142878bc904f6 0x3aa056c70d007a 0x3063378675054a 0xb3c60b8c190285) (w 0x2f240dd8b1f0182 0x33e40b840c18a1e 0x2b44578b1f0182 0x22ac01e80050e1a)))) (q (q (q (w 0x13a01bc0370106 0x143c5e4827b04de 0x6c3da813a809f 0x66454826b0032) (w 0x5aa01bc245006d 0x319c1fe40838d42 0x141368c5f0452 0x2b601b88b30c96)) (q (w 0x30632586b50341 0x2b600080ad1151 0x19ec3718c4507f9 0xff42248802819b) (w 0x3ae2a6856d0b0a 0x3341fe86310821 0x29ec5fc86e3147e 0x180c27280eb1146))) (q (q (w 0x9b401b864b0a1e 0x4f40a040cd800a 0x2b406a88a9019a 0x180c000803d000a) (w 0xf406a814d006e 0x3360568001000a 0x28406b80b90229 0x2f2c1ba816106ee)) (q (w 0x33e43b0880d006a 0x307c3d387ab0b52 0x413d826f009e 0x4b2050c50f1792) (w 0x894075862114d6 0x9b430184e50282 0x143c01b864b0b9e 0x33405088a9058a)))))) (q (q (q (q (w 0x401e8005015a 0x131c348811e8173 0x18243138ba70786 0x67206ac64b10ee) (w 0xd406a8c690c12 0x33405088a90172 0x401b8005007a 0x812050c8ab015a)) (q (w 0xf42ff85cf00c2 0x22cc04188f880c3 0x17fc2fb80611196 0x3044884061807a) (w 0x46c0fe40839c8a 0x18416280830b9e 0x2842ff80371926 0x11a42494061807a))) (q (q (w 0x2842ff804e8107 0x244030803d000a 0x54400c40918142 0x2441628bc9009e) (w 0x17fc01b80610a1e 0xf400280a103da 0x22cc22e80199156 0xde00c80031152)) (q (w 0x86c325873f05c9 0x1fb429c80fe80c3 0x3ab423587130c8e 0x2462b486b710c6) (w 0x28642f80d110b9 0x3c042806f0131 0x337c12180a11df6 0x86c1fd8465097e)))) (q (q (q (w 0x9b4048819f028e 0xf413d80370dd2 0x642b486b7000a 0x14136870a80df) (w 0x40c43440858032 0x15a401e8ead0986 0x26602388808123 0x3441fd80471131)) (q (w 0x9ec04880478132 0xf400c806f000a 0x1bd418382bc8123 0xff423086650c42) (w 0x28fc13185f50792 0x1c9c345868f0d9e 0x1cfc59280610856 0xdc13680910c96))) (q (q (w 0x642b486b7000a 0x64240806f058a 0x228c5cb88a4800b 0x1400188a90ad2) (w 0x40c45740058032 0xc4548569007a 0xc45484c30032 0xf400280470032)) (q (w 0x21400c80031152 0x154c51b4005914e 0x1e9c0f784910ff2 0x32ec18583450596) (w 0x255413d8ab71b32 0x145c053401982d2 0x1bc313197e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,123703179010133),(2,17114497145),(3,139102516093015),(5,139103321989175),(6,12281454625),(8,309521885748574968614087933996),(10,1459212463857246217),(11,8781690634309157380249),(12,309516445471715248288376889361),(14,126459139006569),(15,123708011634809),(16,1581209),(17,1099002018432000153),(18,4612235524109293625421),(19,77072858387118536547295257),(21,544992185599828009),(22,15101255764),(24,2398355982997856133142),(25,38388006918203397829484569),(26,1026874047126118425),(27,563003284097597469),(28,127008962781399),(29,1416262035217067225583749366279567945563971608),(31,5172638440232180370413454722539561),(32,1876181),(34,8560127016499953066024),(36,100613635973145),(37,1843320),(39,37782621648667801081487401),(40,70126183936238790938525736),(41,7932847631706153353351),(43,9408979023552694640832),(44,3837138962656105013255),(45,752682354924100121502851080197),(46,3837377657284981891077),(50,84121834545192),(51,16712015912),(53,9195020328),(54,12282208380),(56,84121834528808),(57,436899197473005597),(58,9195003944),(59,139104194699489),(60,574473094970096311736594399364),(61,1044941227429077032),(62,10268778536),(63,136904298405928),(64,8301998720048258031644),(65,1044962121572622481),(67,1139528365683712054),(68,123154966519841),(69,9335097457920578281661),(70,1108003718115483801),(71,4422080338314117699579800034803847),(73,66526561099861),(74,240189082819655385712607600665),(75,1139534415010627648),(77,247720521641435143),(78,57733181580107307199561768),(79,1967616586453945731687391428812817),(81,21104030036372685446239567487525290016),(82,16979255381),(84,1908776),(85,139104932519976),(87,1044961018638082109),(88,117110606168211),(89,572010484829167648),(90,4021840617514677665836),(91,1139536058171293783),(94,69825297129531),(95,1270064574820999191),(97,140202833780896),(98,968387732492722311),(99,1098996520873828392),(100,572017632325853206),(101,70126146885093315647807548),(103,119989097514885949906165778),(108,572024229395554336),(110,31435760906515622496772119),(113,51682885181459),(115,12953510009),(116,797206957395509303),(119,5756068777312087449624),(120,70126183859674299409661992),(126,118209782013992),(128,1040457422433624104),(132,68727664771117),(133,572025876515348512),(134,1148545461281857712),(136,959350843404001413),(137,16980295892),(138,2287643987311497232388),(139,436900846740611104),(145,103914653884478),(146,4686035998007800365085),(147,945858736622321811),(148,9408825884671951413405),(149,8560248631284225745041),(151,17114833125),(153,468429893160804397),(154,4686035998007196393489),(155,117112150016204),(156,68726725247027),(159,4686035960620243927048),(162,1107991623890296872),(165,4685941425715099918383),(167,118761551708253),(170,8302025743848871223449),(175,563003284902879249),(177,9002984002600043749526),(178,140204712845525),(182,572025879065714767),(183,9150598488138068787264),(185,4464575992126815543303),(186,127005338173480),(188,4021840617514879008812),(189,11611185192),(191,1044926384022028328),(193,136354542051413),(198,3691298835),(203,140203236532417),(204,106114013265960),(209,11074052136),(210,15369281576),(211,125905155432488),(215,1026915284114505769),(219,9003074085041038917796),(220,572025879065534511),(222,15638241320),(223,158475065629483201102501584903),(224,1099005318040232005),(225,255041340054112651657076809753),(227,8486529200182671515712),(228,15638257704),(229,100617059360808),(230,96218475716648),(231,140203236188200),(232,100616522227752),(233,127005875298344),(234,14363033724),(235,1139537163924217958),(236,15504023735),(237,15101239501),(238,819750800901324841),(239,1035927981531652137),(240,9076897086833690337467),(241,38083524748825525051768854),(242,7084346956006177234985),(244,88520953921552),(245,623993719446414914264226988207),(255,91820295004200),(257,77077581330136376671658009),(260,1044931881714614312),(261,8560081975006121230376),(264,11879456808),(267,106113677393948),(271,70126220505415531740192793),(274,8781713155606768705718),(279,10470228053),(281,140202632208556),(283,136904567431383),(284,8264965570281188622377),(285,1062977070777729188),(286,4095636603756207259692),(287,35893516918730857462395918892006711334),(292,125904618725416),(294,1648378493358686257),(299,9408852906269581377696),(300,138544975421525),(302,11879702568),(306,1139538264443027620),(316,292766964148076561),(321,100059853537304),(324,106115489980576),(325,16577388670),(326,824250550828695592),(329,1787959290313760772),(332,14295728311),(333,38388006918205595376345110),(334,17114800344),(336,309514329482587034013875380249),(337,38387896039554180803002384),(340,170161290143531123540902925155333061099524),(341,15369429032),(345,1148518521837371432),(347,1108003718585311385),(348,1540260),(353,16980123808),(355,139104865656919),(356,1139537157682937943),(357,1819489987813892140),(360,1044931881714524200),(364,1139533865389334624),(365,104465886920854),(369,1044962122244219016),(371,127554959769640),(373,8302025744948584440012),(375,69827377619015),(376,12483698728),(378,1148557007966085293),(379,972891882010124328),(380,571990141984759834),(382,5608368711287790272536),(384,15504023725),(386,38388006891179600975142974),(388,222852783929048801468572074013),(391,292758717542432797),(396,572010484829167641),(397,8523219990610918957096),(398,69521425955105633276846121),(399,1013416030843027613),(400,569519521424225352752196542505),(403,69825297080375),(409,139101979811997),(410,9799016488),(411,139103590301869),(414,140204578439324),(423,970583075800442688314964295726),(424,1148557009576796375),(425,74357940935342691024519315),(428,314474553005990655443782287404),(429,123709286195287),(430,140200686117036),(436,562985691710447648),(438,117110270369832),(444,727940178971566247381821734952),(447,31435871794158843229233184),(450,8486515701484524347494),(451,16375906451),(452,42208100607864294487784918638227226784),(453,76170886951912415006654663),(454,123709353599109),(456,2040001),(458,16711876648),(459,12617556008),(461,70126110248360382821957830),(462,9371959417022582866041),(463,1842040971433844782),(468,139103322087612),(471,16980418753),(474,1044931331824353320),(485,8191327264457945718919),(486,8560329705974398378119),(487,1049456374747553926),(489,120960574963911),(492,1144049559578009750),(493,70126183859667699789512744),(494,1040432131048800296),(495,47834259382294),(496,14905261975772955222054),(497,117659958190103),(498,136905708183592),(500,140204444647464),(504,20937876482430209159827930207255527449),(506,224306412503116),(507,140204712960215),(513,53332622811168),(517,563003834994483255),(518,9371815287538842992813),(521,9335083947121696170024),(523,1040453574142926998),(525,1031448024155627666),(526,1135037413527888044),(527,4686036001857030864941),(528,55011880739619910873260086),(530,468430991934496847),(535,9408974493560760926310),(538,1144049561658384534),(539,9298113876332685008950),(544,74357940957857939979477125),(551,14295687332),(552,8523368657784919220356),(553,1135023664799686749),(557,1130522268155822230),(563,7822239228153448603702),(566,9408938486757934670014),(572,563017030140862524),(578,1099008613153087652),(580,2040039),(581,38388006873149258003234844),(583,1144053407936053374),(584,53332421566486),(586,1139534415145738326),(587,9076897068139576238227),(588,123709421158521),(589,7896161332229927927872),(590,1148557008301654229),(592,7896161326732369788982),(597,562985691509088288),(603,1098998720098902173),(608,123709756711065),(610,314470321470447071964445335577),(612,16711868569),(618,14362312789),(622,6752310062980900307046),(623,981903479311728776),(625,118761551110277),(626,127008962699471),(629,623995532539951399431013286044),(631,572025878663061551),(632,1044931881580167208),(634,74356907868122318575288452),(638,90719508283432),(641,2535603288052326241976796079046700),(656,12953354397),(659,1139534415615680711),(663,9371981942711529709673),(664,15101255893),(669,4685909879623900176409),(670,4058752127205888040982),(671,12953460776),(676,1135030266232430748),(686,38388006891177951707627582),(698,628947897159993720095716720790),(699,1071984270166769830),(715,391843406030233604),(721,118208238657671),(727,77078245480481431196590214),(730,1139528367697559616),(731,118209782268054),(747,15503843504),(753,17114800341),(756,2576175530365655480172649411510297),(759,495452590638030889),(768,4612122914325856264217),(771,2140029502324369203206),(774,4686035998007800537120),(810,12483698833),(844,139104933036245),(856,16711983319),(865,463926289976598566),(866,70126220505415531538866201),(868,9002875904114023579804),(877,1139534415481471191),(879,9335016377178527531072),(880,16979533911),(883,1108019661638131862),(892,70126220505421030774784055),(901,140203236532400),(905,819740904289640502),(910,572017630178107414),(923,864776896871931929),(925,222652312633348),(927,140203236532443),(928,117108324352147),(930,1139534415682797773),(931,3252489),(933,3350793),(934,972863841443692689),(935,9261310487120478986302),(938,69826370822199),(941,869278299288158232),(948,391835709717291015),(951,75566055071188231870718099),(952,3320765255823988736044),(953,3350807),(958,3350811),(960,2039832),(962,1099008066954502340),(964,38387195238944507204976679),(967,3252517),(968,4685909891720541560857),(970,563003285104205849),(973,3252519),(977,216057927548972),(978,1787960941527588882),(979,217707194990636),(980,2576175541549510750351607013744722),(981,222105241501740),(982,224854020571180),(983,1040449725718012039),(988,3320801285721727492102),(990,134152969289885),(991,1148557008100319445),(992,213861052039244),(993,121508518396059),(994,563017030140936269),(996,101553347880813606199631905),(998,571992889958408224),(999,9076694401208206639236),(1007,16979992749),(1011,38083524775852071021019158),(1016,3252551),(1020,222657145061452),(1021,468430992672219143),(1022,217709342736460),(1027,4503229787092090940668270696914985),(1029,9408852910118341902540),(1030,3318097),(1032,69825095983126),(1034,1139528367697231896),(1036,130857387729111),(1038,108312969494662),(1039,2039961),(1040,127557308907629),(1041,4685972942113311342617),(1049,1148557009710866622),(1052,3579060193706555678737),(1055,2576106207235092483328596299292701),(1060,4686036000755103023164),(1067,15503843494),(1068,140202833862860),(1078,4685968447310448222249),(1115,31435170547653219069345798),(1119,139103724937380),(1122,8523368657784918974599),(1158,1035953266741813289),(1170,69827377741886),(1171,51682885672982),(1176,1148536666665402575),(1179,140203706269907),(1181,67624126308374),(1185,2023612),(1187,138003206545541),(1188,17593863946245),(1190,119305065365528),(1192,463918594066161671),(1194,562985690569449504),(1196,1139528367697264668),(1197,1121531562716471449),(1199,119307280056404),(1201,977386682524008512),(1206,14610384306913283522592),(1207,127558718603397),(1210,120960776315090),(1211,1031448024155627655),(1212,977381184965869622),(1217,123709353992345),(1218,1139538264443338916),(1220,10268778512),(1221,972895731307741318),(1222,118757994471440),(1225,1121530463204868279),(1226,139103590645948),(1228,16711950551),(1231,16376103059),(1233,118210855846020),(1235,135255434215631),(1237,15053106167432971141196),(1238,120960709206169),(1241,105565935550637),(1245,1139529467276443805),(1246,121510330744989),(1251,118761551667357),(1252,299610809352780450746820124697),(1253,292764215503224854),(1254,16980041885),(1256,140200551833772),(1259,9297843613625530097688),(1261,1139528367697477686),(1263,69825498669118),(1266,139103590686896),(1272,100061396803607),(1275,118207768879236),(1278,100615582834820),(1280,19647073895251010994249734),(1282,981903480318443677),(1284,69827377725500),(1285,571992890495336480),(1286,571992890495352870),(1288,1044953875101622408),(1289,139103590695076),(1291,572008834085085206),(1294,16980091054),(1300,468429892288651341),(1301,75566940623001156505264311),(1308,4685909894469454929945),(1315,69827377856604),(1317,130300517498972),(1319,218254266122244),(1322,9298230997419579277484),(1326,26297235908875983368978457),(1328,134153036554404),(1329,12013584516),(1335,1148553160413692070),(1336,12953559214),(1340,1013428677710028960),(1342,16376021165),(1348,85768417058849),(1352,1148557009711120574),(1354,38387896237737305700835372),(1355,121508719485053),(1357,563003285440143392),(1361,75566940623001156706558099),(1362,572010485164728352),(1365,4095636594410358423596),(1371,436884902009708561),(1372,9298257997024627933340),(1375,562985690770677785),(1382,16711983287),(1386,117657945956485),(1388,972895730301067411),(1392,1819489987478298665),(1394,563017027993190445),(1396,15369429125),(1397,1044958823105200264),(1398,2040033),(1400,972869339471618183),(1401,9002983983357046759557),(1404,222656809082886),(1407,118757994471557),(1408,8560248631284359962759),(1409,105011884302430),(1423,468430989786751023),(1425,15235252388),(1427,1859748),(1430,16711983320),(1436,1144019871287713966),(1441,16979828883),(1444,67625804152854),(1450,544992186539229222),(1451,140200686051478),(1461,69827377872958),(1466,16712007863),(1467,118761551708356),(1469,2109620692289712716710386317246500),(1474,1148541614803321039),(1475,14295728275),(1476,131404123218092),(1478,3837386693622905561120),(1482,9372080965826292457557),(1484,31131979875570177766735876),(1485,9371513496330056687701),(1486,752158315597078564),(1489,563007134804615245),(1499,279253416822448153),(1502,15089819488501457166344),(1505,34088551653395),(1510,572010485097603104),(1514,391851654649405465),(1515,4685909879624235933725),(1518,4575067281746162974748),(1519,378317763069919236),(1523,14765711573),(1530,69822679752751),(1534,120960776315027),(1536,16980582615),(1537,106113677893648),(1538,103908211408928),(1539,972895723387936791),(1542,2361457992901016780828),(1549,140204444647639),(1555,118209782145156),(1557,4685756755037546446876),(1558,69825296998447),(1561,405368501919383568),(1567,119861197504711),(1568,122604070346814),(1571,8523395679382884892825),(1572,468430992873914404),(1574,2361444477154332344336),(1577,117110941868189),(1578,70126220901775185808523398),(1579,127008492937429),(1580,139653010940109),(1582,34088820334614),(1589,3837386676580274069545),(1590,572024229395554366),(1592,118209782268051),(1599,1786065),(1601,139103590383803),(1602,572025878461554743),(1604,3837386691975785865248),(1608,139104999653550),(1609,8322211925),(1610,1824027674583752780),(1611,1783495277937418316),(1615,486445941273698372),(1618,1837521980522930254),(1622,134155922612429),(1625,126451958226985),(1628,563003286044188704),(1629,563003284902903825),(1630,436895898266763281),(1631,563003286044024861),(1637,14430150789),(1642,1044953874094497927),(1644,70126110225840185393381574),(1645,3837386668332997222436),(1646,2040023),(1648,8523395679932774531204),(1649,69827377872990),(1650,9408974512256620175567),(1652,140204712829133),(1653,117109935161501),(1654,14631403599),(1660,68726255427661),(1669,123709890928846),(1671,4021840609816753848364),(1672,2040021),(1673,436900846606229533),(1680,140204712960220),(1681,139105000005852),(1695,14295728306),(1698,9076770979996407218326),(1711,563003285842878496),(1712,563000535318634528),(1718,134153640575110),(1722,123709958095063),(1723,120960776315013),(1731,140202833731774),(1735,8560329705424709935237),(1739,1098997070630109389),(1740,436884902143926289),(1743,572025878327336989),(1747,4686035998007800373303),(1757,118207836004499),(1764,571992890495352854),(1765,127008022667411),(1772,1062977069301235887),(1773,8560329700476370673800),(1781,7932955736241568268438),(1790,30829748465705265861550086),(1792,7969952820925654245509),(1794,423386197419933718),(1797,1040435979809603750),(1803,38386715538020300621275180),(1804,139100905013276),(1809,15101280465),(1811,117108727029896),(1813,8302034750497363517593),(1816,391858251249369095),(1824,562985691710201881),(1825,117112082473093),(1830,140204712976574),(1834,1824013929413140486),(1841,123709353894045),(1851,1139538264174731440),(1853,1013431976445812881),(1857,544996034964398118),(1864,3837386660635610390535),(1866,16980336797),(1868,139103053717710),(1869,47833453633555),(1871,33539064520742),(1876,139103322218702),(1877,123709958095061),(1886,47832447107091),(1887,563017029335531597),(1892,423386197419933721),(1904,572017629976780822),(1906,38386900045993434027507756),(1915,1098981674178388102),(1923,1783478785128718412),(1927,120960574496901),(1932,3763541157889266212870),(1943,4685909891719199383577),(1946,572008833883758630),(1949,38387232159450402621153321),(1953,436884902143983641),(1954,38387232159441056772317225),(1957,25993934493259411985842180),(1959,68726725238869),(1967,88255422209552704338198532),(1973,4464575992130506661895),(1974,119990389043703778071986194),(1979,563003286043729945),(1982,1819524072808636460),(1987,554003234286264358),(1989,240189082819664412155060797484),(1991,468430992672546863),(2007,52232909922372),(2010,563017030409134125),(2021,68725584339004),(2025,572024230267854903),(2026,98530332310453589293457414),(2031,123709890871453),(2057,68726725025851),(2076,140203236311206),(2091,9408695262138332397718),(2093,139103590449316),(2100,14610114074992253001772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753631 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf645987bf0009 0x11e0d281bd0415 0x1d40de81a709e1 0xde0b0803680c3) (w 0x12ec09489c7187d 0xac41a984ea80df 0x169c4d1806f07a6 0x1be0208ccb095a)) (q (w 0x1ba042c02110e1 0x11ec35b84bb18ae 0x1401e86e90d56 0x365a01ec0050a62) (w 0x1be355847b097a 0x246054807d1421 0x365a04cca891149 0x1423d86ab0976))) (q (q (w 0xf42b7856d07fa 0xa8a050c8b5007b 0x21c2053c10b026a 0x4a450240ad81f2) (w 0x2e623d84bb1262 0x22ca060c25b03bd 0x1f409040cd9802 0x1d1436d82ea81ab)) (q (w 0x237428788e481af 0x21e207fc8d901d7 0x2e5447a410393ae 0x13c440e8aea8237) (w 0x1d6054800f00ea 0x5a08fc5270735 0xef417b40178c9a 0x3aaa094c4c708aa)))) (q (q (q (w 0x28ac110412d8a6a 0x194c69082f50b4e 0x20cc5488e99026e 0x33a436e86b91c9a) (w 0x15241e7812a8277 0x134478783ab1c02 0x216473d412b88d2 0x4f60c084cd14f2)) (q (w 0x155406484c51c09 0x348c34589848193 0x16243e485848283 0x51e0eb89168287) (w 0x23ca0a6c49511b5 0x72c16e4097812e 0x5360a688fe82a3 0x54e3ad800b1109))) (q (q (w 0x235a0b0c0a11151 0x23ea0b5c8cb007a 0x23fa0b8c919007a 0x236a0c0c91f007a) (w 0x9920c4c8e7007a 0x14cc06b419d837a 0x21c46a40d78972 0x68636f88e4833f)) (q (w 0x23da0d3c3cd001d 0x175c1fe414d829a 0x12ec4dd88888353 0x1424741ab88f6) (w 0xc0038096836b 0x224a04bc2d9029a 0x23d20a6c89f007a 0x10445341c5800a))))) (q (q (q (q (w 0x7b628989aa83af 0x7be2a984250b15 0x199a0f8c01f1145 0x202c09641f38a7e) (w 0x76c2658535116a 0x14c4454412d9112 0x7f600288b483f7 0x61a00fc01f1149)) (q (w 0xff40618211138e 0x65c38584cb19ca 0x65e02080a90e7e 0x1dba100cc9305f9) (w 0x1f417142059fbe 0xc1c07442078392 0x352074c3a91cee 0x72437c40d5898e))) (q (q (w 0x83637088b28417 0x31a107c7891e69 0x1f408e40c78d46 0x84e07c8211898e) (w 0x49c16f81cb06d5 0x1afc15a848318e2 0x31440c83b0824f 0x33842ba8c590886)) (q (w 0x131c00480f70f5e 0x2292004c3c30d76 0x1ad453740c59b4e 0x263210ac8b5115e) (w 0x1534403421983d2 0xd1c0dd823e8447 0x23141e484f48453 0x3e41ec422b8d76)))) (q (q (q (w 0x8d626488b0845b 0x5060d281bd0281 0x6da11fc3251905 0x3d0a0dbc3070c42) (w 0x59c5728c6d014e 0xca053c6d1068e 0x3f52019c0e50192 0x11dc75e8e9b07be)) (q (w 0x32607287f1149e 0x8b209fc0e5027d 0x90e438822d8d7e 0x25d2122c5551eed) (w 0x2bc523424b8a6a 0x2612127c0cb015f 0x94e0de81a5164e 0xf6c66a818b15e1))) (q (q (w 0x40403e805102fe 0x131c12481bd034a 0x3c03883da8203 0x227c18980ca82ff) (w 0xdbc080425f91ea 0x6dc06542638af6 0x21e44438103148e 0x69402086a904c6)) (q (w 0x22a412988b3037a 0x1408088828197 0xdbc2bd80410196 0x88c49240cb9152) (w 0x240074103868e 0x18442d28dcb12de 0x18441278160836f 0x94e2fe8cda8447)))))) (q (q (q (q (q (w 0xee407687730fed 0x19042ea82a70ff6 0x21b47a28a0d05aa 0x22c2076c3470376) (w 0x94c4574263800a 0x143c0278223031e 0x6dc45385a91166 0x13e02080050af6)) (q (w 0x3c4d180f70965 0x416c3428691075a 0x131c35483871426 0x27dc02a811c8447) (w 0x131c2fe81bb03ee 0x88c0c781ad115e 0x10400281b7009e 0x32c45888a30af6))) (q (q (w 0x402027c8711152 0x32e2bd88710042 0x236407f80af08f1 0x2be368857b0082) (w 0x4060c48021110d 0x343a065c0cb1151 0x2c7c6068c4d02be 0x8c40c781f51d3e)) (q (w 0x17f40dd8a47015e 0x236447080ff08f2 0x15ec2d48021036e 0x1b440208611000a) (w 0x1408088b310e2 0x8445240ff8082 0x4041d788768203 0x1c4416740ff81fe)))) (q (q (q (w 0x32a08ec66f1f0e 0x236a065c28301fe 0x13c065887b0042 0x220c01088e28197) (w 0x13e02780cb01ff 0x2c8c03283b51439 0x6f445f898502fe 0x1960d286a9070e)) (q (w 0x97c2aa8da70841 0x92403288b308a6 0x10400281a5037a 0x1be416440cb809e) (w 0x63e1a38f3b02bf 0x18440c785fd02bd 0x57e6d388b3068e 0x11bc36880930f51))) (q (q (w 0x23240cf8087086e 0x127c02085a902be 0xf7c72a82ca810f 0x2d241888e311276) (w 0x1bcc37d81390b2e 0x24643c286210036 0xdc24685fd0732 0x2e6c459846f0002)) (q (w 0x21c0da88f511ae 0x1424f86a90196 0x802043c04f0082 0x21c43a88871b4e) (w 0x22c40278041000a 0x16d40d280ae810f 0x239c24f849b0bee 0x8446c8c93000a))))) (q (q (q (q (w 0x70447040938082 0x24c2fe848d148e 0x14473849b0d52 0x23640758c9308de) (w 0x127c01085b50af6 0x3bc55240938082 0x13c40358ef70656 0x1aa40d2853f00f6)) (q (w 0x10443c850f10ee 0x291c0e0888080f7 0x1aa403d85fd091a 0x17dc100850f08de) (w 0x21e400288870002 0x21c02780930082 0x3292027c08701fe 0x112402a858d177a))) (q (q (w 0x18fc0d88667008e 0xbb43aa8e9f01b2 0x89c06880a717ba 0x282c1be826d17ea) (w 0x75c0de8167068e 0x18b419c823a808f 0xfc203dc1bd034a 0x53403d891f0236)) (q (w 0x16a40eb804701a2 0x11e0b38041000a 0x104233807b086d 0x235403d8712810f) (w 0x23240b58087049e 0x13c0828041008e 0x23d2023c1bd034a 0x46a03dc0051e5e)))) (q (q (q (w 0x1ec05289c90f22 0xc6446b407b800a 0x1ee002807b1192 0x1d540dd80d90499) (w 0xdf457083e105da 0x21340b383471416 0x75c04d8af902c2 0x10403d804702ce)) (q (w 0x2ef2023c8a3009e 0x329452787b700b6 0xc9c06c8c97192a 0x143c2868bdd05da) (w 0x1edc13e405b844e 0x16c2c6809f15f2 0x3445fa822701c2 0x2f34018837d1786))) (q (q (w 0xc60b383471416 0x16242c6855102f1 0x38644ca405b81b2 0x75c280851104b2) (w 0x19d45db407b808e 0x277c63680b51d7e 0x4245238c2b00b6 0x34445986d108f2)) (q (w 0x1ec02781d70b52 0xebc02388a4809f 0x1040fe4047809e 0x11e4518047009f) (w 0x28241838a4b0475 0x17a202dc6d1034a 0x1ee0b38a090622 0x23f2023c0471161))))))) (q (q (q (q (q (q (w 0x23c4649891b07ee 0x1e0402340878082 0x22a4797848e8127 0x236447986b1025e) (w 0x22a204fc3910082 0x27e04f8c93019a 0x27c46a8c0113b5 0x27e04980470082)) (q (w 0x298a02dc50f00b5 0xbc415f8061008a 0x16c068889f0f7a 0x183c35481a507d2) (w 0x143c03d404583ae 0x16e0eb8045116a 0x1aa402d8c1b1151 0x22940eb80450542))) (q (q (w 0x11c04f88a30722 0x115c20940458126 0x19443e81411d52 0x25dc0bf4047808a) (w 0x6943548387037a 0x11e02388b280b7 0x882030c229120d 0x8fc13082b1066e)) (q (w 0x1844f280770836 0x324c45484c9098e 0x11c459804503ae 0x8a2030c021114a) (w 0x8dc43b8883097e 0x18443e881502a6 0x11c45980450082 0xfdc0b0891c808f)))) (q (q (q (w 0x18664988a90992 0x21f440a8351110d 0x11402086a900c2 0x11e02381d71166) (w 0x1fc02d81831151 0x21c42e780451156 0x114455405b83ae 0x130c11480a080c3)) (q (w 0x19626488b10202 0x19045068ae50075 0x1b441a3886d0c86 0x14001839d02de) (w 0x22c201dc1bb0d82 0x1364458407b965a 0x8401d807b80f6 0x16c03080650082))) (q (q (w 0x140a01dc1d7008e 0xbbc5728675054a 0x3d141a38a0d0372 0x11e2fe86d10376) (w 0x88201dc03b10e1 0x8f202dc1e1048e 0x24945b5830b0622 0xe445740659092)) (q (w 0xc454803b00c2 0x22c203fc06103ae 0x1ec0304093846e 0x16c3b8407b80fe) (w 0x3d3c80983fd0a32 0x18843178431148e 0x18fc1128ae5190a 0x1694354834716d6))))) (q (q (q (q (w 0x1aec27286d10602 0xc01c887a80b7 0x1ec44084891106 0xee030803b03ae) (w 0x3aa203dc0dd05a9 0x22cc0a0819d0116 0x1fe0de81a508ca 0x22e36b84e10e35)) (q (w 0x93a03fc07f00c1 0x11402088a7060a 0x6f403f809f868e 0x22c203fc49f034a) (w 0x18411b807f0142 0x1ee2fe807a80ff 0x2960dd83470b52 0x1dc4f287df1711))) (q (q (w 0x29448d8077847e 0x1dc48b40a5846e 0x602052c0a50072 0x21c48e40af80ee) (w 0x8dc24f80a5015e 0x16c02388ae810f 0x21c02085a9114e 0x24c01d806100fe)) (q (w 0x8dc45880a100c2 0x104089404780c2 0xd1c0dd807a80b7 0xf1c102800e80f7) (w 0x1fe2bb874f10ae 0x6c4043c10705a9 0x1ec1c28cad00fe 0x6942f481590102)))) (q (q (q (w 0x16a4308809f035a 0x18fc45380030d52 0x32142a686d115ca 0xd1c02d88b316d6) (w 0x1840208005073a 0x18402580470076 0x3c41338208808f 0x1194452853f03e6)) (q (w 0x11c0de81a50072 0x301c635405b80c2 0x6ec08e871b05aa 0x22cc00588a480f7) (w 0x1de03b88e480ff 0x2e03b800b1165 0x140428e82170b39 0x1dc068848a80ef))) (q (q (w 0x229c45284bf08ca 0x1042fe807b069a 0x58401c88af097e 0x11c03080450016) (w 0x22c401d805b093e 0x1262005c061046e 0x184005804b0082 0x2fc6e4400b9146)) (q (w 0xa9418582f90efa 0x88201cc77107ea 0x714478403b855e 0x23f40028900808b) (w 0x12e0c488e2808f 0x324202dc2ab0015 0x130c04687cf08b6 0x1aa457489fd092e)))))) (q (q (q (q (q (w 0x8fc00586bf055a 0x168c66a818a80c3 0x125c263800f0f9e 0xab43548ae9139a) (w 0x21c4308800b0d7e 0x2c02488b306de 0xdbc030887080f7 0x1ec00588b30092)) (q (w 0x1aa405686e680c3 0x1ee00586bf06de 0x241411c8e9115f1 0x20602d800b03b2) (w 0x20454d8c951971 0x1e3c03d80d30336 0x42c3e687a70f56 0x75c00685a912aa))) (q (q (w 0x38aa03dc05b0016 0x1afc1568ae90f9e 0x125c19f8c410016 0x2c35f86a9056e) (w 0x1ee03d836f10e2 0x3a4402c837100c9 0x1e3c0cd87ab15f2 0x16a400880d30f4e)) (q (w 0x1f3408589550da2 0x2c00681d700f6 0x16c0ec8cb300b6 0x22c4030804f0016) (w 0xac48e40118d62 0x16c00581d91232 0x22a2015c041008a 0x60c45540118022)))) (q (q (q (w 0x13e005800d0166 0x75c02782630055 0x2c56680110082 0x2294073800a8023) (w 0x2c56688b10022 0x30410d808e8017 0x1a4029818b03be 0x6bc05840118b46)) (q (w 0x36ec3e1821d05fe 0x42015c00b135a 0x3c07b83cb088a 0x1bc66584550056) (w 0x31c4d6852b1d32 0x228c08188b08023 0x482015c8af114a 0x4a44de40418292))) (q (q (w 0x367c444404f935a 0x102029c9ad0a02 0x2314115898b09c6 0x11ec4de804f0056) (w 0x2292015c9ad097a 0xae459802b00a6 0x10ec33286550315 0x311c19286ff0242)) (q (w 0x19341e4898b09c6 0x3a6400888c50456 0x26b425e802b1376 0x46454887108f6) (w 0x229a015c6090105 0x29c45140118022 0x228c29d81aa8083 0x2c01a80411166))))) (q (q (q (q (w 0x4445288a9114e 0x1c3412140119156 0x28242808be68083 0x10469f83070092) (w 0xafa020c8a7055a 0x1b9a027c6ab0346 0x42029c04f184e 0x14a020c8a90082)) (q (w 0x14e35f86ab055a 0x8b4029803510ed 0x10446c88dd11b6 0x46005870d0022) (w 0x131c1cb899f00f1 0x2222020c00b00fa 0x166183833917ae 0x1a9402c80a90081))) (q (q (w 0x7a406a4041890e 0x1b4401b8c6d026a 0xd1c43880411166 0x218401588ae8083) (w 0xd1c0208d9901da 0x20fa020c8711146 0x4202cca290612 0x301415c40418082)) (q (w 0x240158c550112 0x22b400e85ff00fa 0xd1c00585f710e2 0x22ac45180410e1a) (w 0xd401888a28013 0x4400488ab0016 0xae1138bdc8013 0x2645280091161)))) (q (q (q (w 0x30ac64b81bf149d 0x1b445048cf90212 0x2f0a018c0d301a2 0x282408480311856) (w 0xaa018c0d10da2 0x2f46898925185a 0xb7c19f838106fa 0x3435f82ad015a)) (q (w 0xc0c0bd82208057 0xe5c0078dbb0572 0x16e10988708083 0x2f746f581911739) (w 0x9ec6cc8ab7067e 0x1f346cc8343055a 0x143c0364061801a 0x1b600588ac80d3))) (q (q (w 0x1be368839f0ded 0xfd403780611865 0x163403685ff1452 0x4c4015855700d2) (w 0x345e687cd015a 0x105c19085b680c3 0x1a635f808d098e 0x144418780590b19)) (q (w 0x1a443f886f0bfe 0x184015854d0aae 0x345e687cd015a 0x122015c05b0016) (w 0x30ca02cc00d1972 0x1243008a9b026a 0x345e680590aae 0x22ac00480110056)))))))) (q (q (q (q (q (q (q (w 0x2ce40204009914a 0x22a400488b08023 0x268c4a18d448013 0xae665832d170e) (w 0x3c015804d0331 0x2e1c66584bb066a 0x14fc1c7402b865a 0xe5c0074041865a)) (q (w 0x7340cc404d970e 0x51469f405980d6 0x22ca02dc2ad0d7e 0xae45380090056) (w 0xabc0bd80590441 0x14840d1800f057a 0x2224355832b133e 0x22bc00e814a80b3))) (q (q (w 0x188c62b87f90f56 0x15442ab8315061a 0x282452388ad0a9a 0x2c28b815b0b12) (w 0x229c02d80591146 0x22ac00480850056 0xae01a8084803b 0x22ac005801d0012)) (q (w 0x19043dc8b54803b 0x16e042800880b3 0xc40848c2b1249 0xc6368850f08f2) (w 0x5cc65e80591d05 0x55c60181b113be 0x1041618199067e 0x841178b43066a)))) (q (q (q (w 0x6a2020c00b115a 0x22bc29f83331d2a 0x22cc010822f0082 0x8bc45681310062) (w 0x24005802106de 0x228a00ec01d00b6 0x2400e803181ce 0x2c015401d9156)) (q (w 0x1f2c20583168057 0x139c7d782930b56 0x30ac492855d022a 0x282406986f30212) (w 0x22aa020ccf90da2 0x22a400e80090056 0x10d2004ccdd1162 0x24454401d81f2))) (q (q (w 0x2dc6d388b28013 0xae005890f11be 0x2ff409b83c1001d 0x24478782f712ea) (w 0xb1c004405989a2 0x16d41a3820e80b7 0x16c0048555093e 0x369c004405b9166)) (q (w 0x107c1ac848a80c3 0x494671814b0696 0x155447181c7124a 0x2c2d085cf0012) (w 0x24015805b00c2 0x8841578d3e8057 0x7240ba82e7143a 0xac003891500fa))))) (q (q (q (q (w 0xd1c105405b8012 0x2424f85b511de 0x1c02d888280d3 0x324c459802b00d2) (w 0xec675402b8012 0xee0e4817505ce 0xac02dc0c50011 0x127c79781a08057)) (q (w 0x3cbc47140699926 0x1bc019806880df 0x18aa015c0090056 0x3d7c6248c9f032a) (w 0xde41d983e70732 0x11243c7879b1076 0x2a403e87fd0f82 0x7bc03984030b16))) (q (q (w 0x342aa85f90b42 0x67c4e68959016e 0x1a6005849f000e 0xb8415f81a313f9) (w 0x1a40a381d30d7a 0x8040cf86df055a 0x22cc3528c93093e 0x1a601580091162)) (q (w 0x72c12e80a905a1 0x233c037c2ad19d6 0x20340a140738016 0x107c3e28f7d06b2) (w 0x249467183430c82 0x1b442aa85f90b42 0x21fc03988ec80f3 0x233c44b800d0c1a)))) (q (q (q (w 0x2c2aa8cbf00f2 0x234403e803a80e7 0x2ae4705406f80de 0x223444c82ad03a6) (w 0x32fc37486ab00de 0x45c477406f8aaa 0x1554006831b0aaa 0x1cc438806f1146)) (q (w 0xdb44fe816280df 0x424d89630d56 0x2c46f849f0bf2 0x1cc18d88e080e7) (w 0x15540378877118e 0x72c58182da80df 0x1d0414640738aaa 0x33ac36482ff05b6))) (q (q (w 0x29f44fe80730442 0xab4355836d0532 0x1cc05988f080e7 0x238c469800d1106) (w 0xac004806900de 0x1c02488e480d3 0x127c0cf8c93114e 0x24034802b1162)) (q (w 0x4d42828c328057 0x1f1406c8a390b16 0x1b44004855502ce 0xae0158069114a) (w 0x1354360894d0729 0x1a6004849f0056 0x3942aa8a171149 0xaa034c0690012)))))) (q (q (q (q (q (w 0x2ac464406f9a22 0x1354034806f1166 0x1a60158009093e 0x9744de841d1bb1) (w 0x2c675897514fa 0x1cc04c8aa480e7 0x256c3438689029e 0x19c030887709a6)) (q (w 0xac374869f0012 0x145c552406180d2 0x1ee6d38737111e 0xf94343868900e5) (w 0x1ec033869f099e 0x1ba4015800900c2 0x249c46c406180d2 0x242aa80e51b4e))) (q (q (w 0x1a401580610f02 0x228c006858880c3 0x1ce453850f0aaa 0x21dc46384db1325) (w 0x229a03dc69f00e6 0x19c03d81670166 0x18403788a50012 0x22ca015c02b00d2)) (q (w 0x2392030c009058e 0x229a033c8e3000e 0x1a60048c9300c2 0x1be57f81491aed) (w 0x12dc4e38ced1529 0x21d44bc80791f6a 0x121c3688555119e 0x1e60058da70d56)))) (q (q (q (w 0x1f1427789550145 0x108203dc5550da2 0x369c03d800d00f2 0x1e645880090aaa) (w 0x6ba02dc05b00d1 0xab42278a7d1e1e 0x122c280805b118e 0x24940928ce304aa)) (q (w 0xac2aa807910ee 0x2c35580690012 0x1e603d800880b7 0xac02d88a502ce) (w 0x17fc250405b80d2 0x369c03c800d119e 0x22c40058009093e 0x238c2ff849a80f3))) (q (q (w 0x16c03c800b11be 0xac004849f00d2 0x16e53e81ae8057 0x752015cd110055) (w 0x369c0394069893e 0x2294004802b00d2 0x1a60cf88d28057 0xdbc44180e70505)) (q (w 0x91444d40738042 0xcc042802a80f3 0xc403dc0610012 0x314c03c40818056) (w 0x1ec039808111a6 0x186004802b00c2 0x24649820d11e1 0xc4458406180c2))))) (q (q (q (q (w 0x2403080850066 0x22ac01583910056 0x19dc23a8b7a8013 0x1cec3d2819300ba) (w 0x3a6c1ef83ba8057 0xc63b480df08ee 0x39404d89490191 0x17607483fc8067)) (q (w 0x1194054811f1ae9 0x18600580d7097e 0x1afc352870d0039 0x14407984fc803b) (w 0x2a403e8211078a 0x146261846505ee 0x2fd412880870701 0x1ce3688fd3068e))) (q (q (w 0x1e600482c500a1 0x1b6c00b81c900b9 0x21c400484c300f2 0x48c2ce40799166) (w 0x3aa41fe84610752 0x130c36d88af002e 0xd1c00484c30452 0x22a4459807910e2)) (q (w 0x21c400e88a2802f 0x5e45988a9002e 0x24162820700a1 0x7410988a2803b) (w 0xbc7a5401d9152 0x7e40fa8a0d0026 0x19414d826f0366 0x17fc00b83470206)))) (q (q (q (w 0x173c18e401380da 0xcfc49280650a9a 0x1f3415b808d05c2 0xab400686bf01f2) (w 0x4c45180090986 0x7400b80090986 0x21c2009c8711152 0x40400988a9046a)) (q (w 0x5e194840c8027 0x22ca009c01310e1 0x174459401d80c2 0x2a400e85670ac6) (w 0x3a466c401d8012 0x12fc29886090786 0x22bc005800908ca 0x7425f82291166))) (q (q (w 0x70c154401d8012 0x22c2d080d30816 0x33e401c806508e2 0x24942188e4100e6) (w 0x2f0c3688ae516d6 0xb41a3801300da 0xc2c555402f8012 0x2b942ae83f31f96)) (q (w 0x15ec5b58cf900e6 0xd1c03680130012 0xbc2fc802d0da2 0x760368009003a) (w 0x4c00e80491145 0xb60168008805f 0xbc40d183230571 0x49a01cc075001e))))))) (q (q (q (q (q (q (w 0x1c34444803901f6 0x228c07e8009097e 0x741b7802d01a2 0x5cc57c40398026) (w 0x2b6434881a680a3 0x18246c783c308a2 0x144457405d897e 0x42c3e687ab00ba)) (q (w 0x2401688a3001a 0x4c01c86d11f6a 0x76017801d00da 0x291a017c00900fe) (w 0x15ec03b853f1042 0x12fc05488a50012 0x10201cc00908ca 0x15ec452807701a2))) (q (q (w 0xe40048465097e 0x74009802f005a 0x74452401380da 0xcac144831e803b) (w 0x22016c53f02fa 0x22a4009801d03e2 0x15413683dc8027 0x36c006810f0702)) (q (w 0x74c16e833f05c2 0x22c200ec2ad0d7a 0x266400440138026 0x42009c8a90026) (w 0x3f435f82b7011a 0x1aac01140118042 0x4c0048003114e 0x55c0ae898c8047)))) (q (q (q (w 0x22cc266831306fa 0xd1c37088a71112 0xbe00980090006 0x55414c8a971165) (w 0x229c0048007099a 0x24001802f1146 0x8e43880230026 0x8c017c10110e1)) (q (w 0x176c5ea40399162 0x1c741a388230536 0x27c403688a30083 0x4c452820d0026) (w 0x51c0e4821e80a3 0x3b8416a8bd50bb6 0x127c0cf80e5068e 0x4c072804080bb))) (q (q (w 0x12402e404180da 0x38c7b6405d8026 0x1dc477287a708ea 0x168401281b902da) (w 0x3400e810b115e 0x3ed4020836f00a2 0x17403680130da2 0x15ec04b88b280bb)) (q (w 0x385c62e4061893e 0x228c036814b0ee2 0x1684012816d083e 0x4c03688110da2) (w 0x1ce538838e80cb 0x1b1402a833f02ea 0x2224457813f0392 0x228c29f8009005a))))) (q (q (q (q (w 0x14400989f100ca 0xcfc3278072805b 0x295431f8b6b115e 0x5c01685f70bf2) (w 0x1b438680510a7e 0x2200bc00b0dd2 0x17400b802d803e 0x4c004805d00c2)) (q (w 0xd6a00bc8b10072 0x4c00488b3000e 0x3b94071802a8073 0x17fc2d0802502da) (w 0x1e9c00986d100da 0x33c45b402b8f56 0x1fdc01580311bfa 0x2400187ad0f4e))) (q (q (w 0x4c03685ff0ed2 0x3ed400687cd0216 0x144020806d0da2 0x5c01c802306de) (w 0x4c0308008801b 0x546244023801a 0x1fac39d819303ee 0xba00ac7ad0f56)) (q (w 0x398c444402b801a 0x132c3048388805f 0x17c430846b030a 0x1c34457802f027e) (w 0x2c00486e9093e 0x1444f880651146 0xb4009806d0bfe 0x34011802b114e)))) (q (q (q (w 0x5c00980090006 0x16c15f40039162 0x2bb4004400d8016 0xe2c17b40038006) (w 0x2a423284c11306 0x272004c00b0996 0x1f471340138346 0x21ec01e8886802f)) (q (w 0x22a40b2891c8047 0xb1c00181610006 0xc011402b9166 0xc01581fc8047) (w 0xdbc35b8056805b 0x2c48e85cf0b4e 0x11426a802d0006 0xb600188b30056))) (q (q (w 0xd3a017c00302c1 0xbc45840318006 0x76c5c281368073 0x10626585350496) (w 0x22d2018c7a30061 0xf046b640518006 0x16417b83ed0292 0x1f425b83fd08aa)) (q (w 0x1aac26889c7002e 0xe7c13c40178152 0x15628281ed0ee2 0x1542c48d611f15) (w 0x12ac5c68c891976 0x21c202ac5f90b42 0x17e40008045002e 0x5e001803900da)))))) (q (q (q (q (q (w 0x86402ac16900a9 0x15e01b886f09a2 0x22ac43886e90011 0x114016801700ae) (w 0x1b42fc80390002 0x25b200bc8a30006 0x18c3a5874703da 0x2e34087894900aa)) (q (w 0x3942d081671912 0x22aa02ac5f912a2 0xc0988055025a 0x12ac099860680ab) (w 0xc4c0ac8abf06fe 0x15444485f90b42 0x11400b88a312a2 0x1b401685f90002))) (q (q (w 0x5e45880030072 0x29f448089fd0565 0xab43558053009e 0x44023402d8006) (w 0xdbc011802d000a 0xcf455140118006 0xa2c373400f801e 0x1aac027887113fa)) (q (w 0x2016c003055a 0xb402280050a5e 0x5c2e7836f0022 0x5c02480030016) (w 0xab41b381508023 0x1aac00740398d72 0x2ae416e400f8d72 0xe4675800f03a2)))) (q (q (q (w 0x4437480510d72 0x169c1b786ab009e 0x2c00b82ad0b9e 0x600081608023) (w 0x4402280050a5e 0x4600580030b9e 0x27440bd809d14c1 0x74417082dd0086)) (q (w 0x1aac0278ceb001e 0x3e01c86b9055a 0xf4a008c0111161 0x5e81c8857137a) (w 0x5a01cc011115d 0xcd423f838703fe 0x1401c86ab0076 0x65c45540399112))) (q (q (w 0xe40088881006e 0xee00280071166 0x22aa004c0070011 0xe401d8009006e) (w 0xbc00280071166 0xecc81c400980a2 0x153476484a90362 0xee07280398406)) (q (w 0x22bc07281c90071 0x2401780510022 0x12004c8b11146 0xb60018919005a) (w 0x27f40388013072d 0x74c26e8e0b10e2 0x4e00182ad005a 0x169c48c800f0009))))) (q (q (q (q (w 0x4c00e800b0006 0x16004836f0022 0x1448e81cf1229 0x1600180110012) (w 0x2634f83e900a1 0xd72002c8a5000a 0x1341c7806b05ce 0x1429f80a9021a)) (q (w 0x16001804500a2 0x14028848704c5 0x1ab434c40058012 0x26028802b1166) (w 0xc022881f10f1 0xd141a08030801f 0x36c3a688648023 0x1b0c00882d51b32))) (q (q (w 0x142ff85a10376 0x77412d81ea8023 0x182442b83bf1602 0x1154328801102e2) (w 0x12dc4e383fd0846 0x1aac02588fd09a2 0x1400580b90dd2 0x3e3c0f140118006)) (q (w 0x1400181bb05aa 0x13444c481188027 0x5200ec13103d2 0xd141a0866f004a) (w 0x7406d82d505a6 0x3af436188a50032 0x142fd8f6b0376 0x3c03680111162)))) (q (q (q (w 0x229400c8004802b 0x26243048dda8033 0x12dc1fe8455115e 0x6426889c70d56) (w 0x3200cc0050bfe 0xff422089a70d26 0x245425b89c70d6a 0x4400a8019129a)) (q (w 0x14007806d0d56 0x8c441401190e2 0x229401b8888802b 0x3c00480111156) (w 0x228c04288ab00a2 0x1b044a6829c8013 0x2602880090023 0x137c1f685e70b5d))) (q (q (w 0x390c4a3847d18fe 0x4444e882dd09a2 0x29f401480f501f2 0x8422786e7001a) (w 0x1435c82ad0d56 0x13440374015802a 0x14355800d0033 0xab414c80371112)) (q (w 0x64095818a803b 0x744b1801995e6 0x127c45580071166 0x3407a8299002a) (w 0x3c35580210dce 0x2415680510d72 0x4ec00c401d800a 0x3d44e8801d129a))))))))) (q (q (q (q (q (w 0xa64373800d14fa 0x1ae415686ab0042 0x3c0048015093e 0x44438800500a2) (w 0x388c12b400980a2 0x111a008c4c102ee 0x18f41ea866503ca 0x339449b89b316ee)) (q (w 0x8409e8d870ca2 0x260c1fe856b08ca 0x127400580050982 0x54304803e802b) (w 0x260c1fe849d19ca 0x15ec4af84c10022 0x2c00280510012 0xe3434a800c8013))) (q (q (w 0x1426586ab0496 0x3c00488708023 0xcc4aa87a68013 0x3940b384ab1396) (w 0x3e0058005006a 0x563ca8ba31e0d 0x6c40dd800f085d 0x2f7c74d818d0766)) (q (w 0x3940b387691292 0x660058005006a 0x175445686c30025 0x22bc0dd80270a7a) (w 0x3942fb86090027 0x760058005006a 0x7401d890d0025 0xd400380e50032)))) (q (q (q (w 0x228c00580050262 0x643b48a008027 0x2c002803502ce 0x3ddc2ff80148033) (w 0x19c46f888f0066 0x1401a86c10e6e 0x18fc29e40158016 0xa7c01d86671132)) (q (w 0x217c00e85ff08d2 0x5441c80e5112e 0x560058005006a 0x1bec09c83150fcd) (w 0x3ddc2138c33080a 0x22cc00a85170f2a 0x39441c84910032 0x1440098035000e))) (q (q (w 0x2c00280030012 0x3ddc5d18094802b 0x22342ff815b0f2a 0x4c00a88cf00d2) (w 0xf400486c1006a 0x22ac005800500a2 0x1442f188b08027 0x3122009c013002b)) (q (w 0xda40f38b990036 0x6c482b833f1e86 0x36c0b38955055a 0x142ff803501be) (w 0x59c3b488b70016 0xd445685ff01be 0x5a00cc00b000a 0xc45782150d22))))) (q (q (q (q (w 0x5c0d888b6802f 0x1da445685ff0032 0x144024813102ce 0x14004803501be) (w 0x2e8c2c640178016 0x1eb43b881ed0033 0x16845c686770daa 0x6e00285ff12aa)) (q (w 0x6c78c85130031 0xf7c45680050bfe 0x2f7c23b80bb1d36 0x12400b8d5f1292) (w 0x2401a81670ed2 0x5e002800b0262 0x6600980490011 0x6401b80171111))) (q (q (w 0x4c07388a50026 0x2b52009c0151156 0x238c5ab800d1996 0x1415686ab0bc6) (w 0x2354500889c801b 0xcc8344015800a 0x144468a5d0956 0x22b42f78214802f)) (q (w 0x2c00180051146 0x169c31f865303be 0x9b419f870b08da 0x5c1898abf06fa) (w 0x1c3b4801512aa 0x30c0ab81fb0d56 0x22c400580050022 0x4c02880090bc6)))) (q (q (q (w 0x22940c28860800f 0x55c1f1810f00be 0x1c00285310186 0x1e00980510012) (w 0x194433282410909 0x3aac1198d0b052e 0xab435581db10b2 0x30c020818708ca)) (q (w 0x1440038009020a 0x32008c36f0026 0x4140038011003e 0x229c00980510012) (w 0x2004c487000f 0x1c00189130bfe 0xc48e800b000a 0xe004800184c6))) (q (w 0x1e04001400599ba 0x2c00788aa8017 0x228c003800509aa 0x2294001861916ea) (w 0x145768002800b 0x241c880008007 0x6 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h26 h28 h36 h44 h58 h59 h64 h79 h92 h120 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have u90 := (R (R (R Z3964 u15 15) u26 26) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u100 := (R (R (R Z3969 u15 15) u36 36) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2753631 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1019,(R u37 Z1906 37),(R (R Z2670 u36 36) u56 56)⟩,⟨⟨(R Z272 u5 5),Z3933,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1213,(R u121 Z2102 121),(R u121 Z2934 121)⟩,⟨⟨(R Z560 u79 79),Z4132,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u85 Z1482 85),Z2329,(R Z3205 u128 128)⟩,⟨Z821,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2444,Z3470⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1957,Z2753⟩,⟨⟨(R Z374 u136 136),(R (R Z3963 u15 15) u79 79),(R Z374 u136 136),(R Z374 u136 136)⟩,Z1229,Z2188,(R u121 Z2977 121)⟩,⟨(R (R Z617 u74 74) u92 92),Z1530,Z2353,(R Z3258 u128 128)⟩,⟨Z922,(R (R Z1735 u33 33) u36 36),(R u57 Z2490 57),Z3506⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1109 85),(R u101 Z1996 101),Z2823⟩,⟨⟨(R u1 Z420 1),Z4027,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u90 (R Z1339 u74 74) 90),Z2255,Z3052⟩,⟨(R u10 Z688 10),Z1554,Z2374,Z3328⟩,⟨Z954,(R u100 Z1798 100),Z2580,Z3559⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z3897 u15 15) u79 79),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1159 85),(R u120 Z2051 120),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z520,Z4072,Z520,Z520⟩,(R Z1391 u92 92),(R u37 Z2278 37),(R u121 Z3138 121)⟩,⟨Z793,Z1586,(R Z2408 u15 15),Z3415⟩,⟨(R Z985 u81 81),(R u100 Z1862 100),(R (R Z2618 u59 59) u179 179),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1037 u92 92),(R u37 Z1911 37),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z288,(R (R Z3940 u15 15) u79 79),Z288,Z288⟩,(R u120 Z1217 120),(R u10 Z2124 10),(R u121 Z2938 121)⟩,⟨⟨(R u10 Z567 10),Z4139,(R u10 Z567 10),(R u10 Z567 10)⟩,Z1503,Z2335,Z3209⟩,⟨(R Z825 u79 79),Z1640,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3475⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3755,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1080 21),(R u37 Z1961 37),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z395,(R (R Z3971 u15 15) u79 79),Z395,Z395⟩,(R u57 Z1254 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 (R u90 Z2981 90) 121)⟩,⟨Z651,(R u90 Z1537 90),Z2359,(R Z3262 u128 128)⟩,⟨(R u90 Z926 90),(R u100 Z1752 100),Z2541,Z3522⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3821,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1130 21),Z2011,(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R u10 Z460 10),Z4054,(R u10 Z460 10),(R u10 Z460 10)⟩,Z1353,Z2259,(R Z3102 u92 92)⟩,⟨Z713,Z1562,Z2379,Z3357⟩,⟨(R Z962 u17 17),Z1808,Z2591,Z3599⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3911,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1169 85),(R u120 (R u100 Z2056 100) 120),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z532,Z4114,Z532,Z532⟩,(R u21 Z1449 21),(R u37 Z2290 37),Z3158⟩,⟨Z797,(R Z1600 u79 79),Z2414,Z3422⟩,⟨Z992,(R u100 Z1868 100),Z2639,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3697,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R Z1041 u92 92),(R u101 Z1932 101),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z3950,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u120 Z1221 120),Z2160,(R u121 Z2942 121)⟩,⟨⟨Z596,Z4146,Z596,Z596⟩,Z1515,Z2342,Z3226⟩,⟨Z896,(R (R Z1655 u92 92) u128 128),Z2476,Z3493⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1085 21),(R u37 Z1972 37),(R u120 Z2792 120)⟩,⟨⟨Z403,(R (R Z3978 u15 15) u79 79),Z403,Z403⟩,(R u121 (R u90 Z1271 90) 121),Z2219,(R u121 Z3028 121)⟩,⟨Z671,Z1541,Z2366,Z3319⟩,⟨Z936,(R Z1763 u97 97),Z2553,Z3546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1142 21),(R (R Z2034 u36 36) u56 56),(R u120 Z2840 120)⟩,⟨⟨(R u10 Z472 10),Z4058,(R u10 Z472 10),(R u10 Z472 10)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u100 Z2264 100),(R u57 Z3106 57)⟩,⟨Z721,Z1575,Z2385,Z3376⟩,⟨Z970,(R u100 Z1845 100),Z2600,Z3604⟩⟩,⟨⟨⟨Z181,(R (R Z3919 u15 15) u79 79),Z181,Z181⟩,Z1188,(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨⟨Z541,Z4121,Z541,Z541⟩,(R u21 Z1461 21),(R u101 Z2304 101),Z3178⟩,⟨(R Z802 u15 15),Z1608,(R Z2430 u79 79),Z3428⟩,⟨Z1005,(R u37 Z1875 37),Z2644,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3745,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1937 101),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3954,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1225,(R Z2167 u74 74),(R u121 Z2973 121)⟩,⟨⟨(R Z613 u74 74),Z4153,(R Z613 u74 74),(R Z613 u74 74)⟩,(R Z1525 u26 26),Z2346,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z906 u17 17),Z1712,(R Z2485 u128 128),Z3500⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3795,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1104 85),(R u101 Z1985 101),Z2796⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4019,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R (R u90 (R Z1335 u74 74) 90) u92 92),Z2250,(R u121 Z3038 121)⟩,⟨(R u10 Z677 10),(R u90 Z1545 90),Z2370,Z3323⟩,⟨Z944,(R (R Z1787 u33 33) u36 36),(R (R Z2565 u58 58) u178 178),Z3551⟩⟩,⟨⟨⟨Z149,Z3871,Z149,Z149⟩,(R Z1154 u151 151),Z2046,Z2850⟩,⟨⟨(R (R u10 Z484 10) u26 26),Z4068,(R (R u10 Z484 10) u26 26),(R (R u10 Z484 10) u26 26)⟩,Z1387,Z2268,(R u57 Z3118 57)⟩,⟨Z789,(R Z1579 u15 15),Z2394,Z3385⟩,⟨Z980,(R u100 Z1853 100),Z2610,Z3610⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3929,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1196,(R Z2086 u33 33),(R u121 Z2930 121)⟩,⟨⟨Z548,Z4125,Z548,Z548⟩,(R Z1470 u157 157),(R u101 Z2316 101),(R (R Z3183 u58 58) u190 190)⟩,⟨Z817,(R (R Z1627 u28 28) u160 160),(R Z2434 u79 79),Z3445⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1891 101),Z2649,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1027,(R u37 Z1907 37),(R u120 Z2674 120)⟩,⟨⟨Z284,Z3937,Z284,Z284⟩,Z1214,(R u121 Z2106 121),(R u121 Z2935 121)⟩,⟨⟨(R Z564 u79 79),Z4133,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u85 Z1487 85),Z2330,(R Z3206 u128 128)⟩,⟨Z822,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2450,Z3471⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,Z1958,Z2770⟩,⟨⟨(R Z375 u136 136),(R (R Z3965 u15 15) u79 79),(R Z375 u136 136),(R Z375 u136 136)⟩,Z1235,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2978 121)⟩,⟨(R (R Z640 u5 5) u15 15),(R u90 Z1532 90),Z2354,(R Z3259 u128 128)⟩,⟨(R u90 Z923 90),(R u100 Z1749 100),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3517⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1111 85),(R u101 Z1998 101),Z2824⟩,⟨⟨(R u65 Z443 65),Z4032,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R u90 (R Z1340 u74 74) 90) u92 92),Z2256,(R Z3099 u128 128)⟩,⟨(R u10 Z689 10),Z1557,Z2375,Z3351⟩,⟨Z956,(R u100 Z1799 100),Z2588,Z3560⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3902,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1166 85),Z2052,(R u120 Z2908 120)⟩,⟨⟨Z521,Z4076,Z521,Z521⟩,(R Z1392 u92 92),(R u37 Z2281 37),(R u121 Z3143 121)⟩,⟨Z794,Z1588,Z2409,Z3417⟩,⟨(R Z988 u81 81),(R u100 Z1865 100),(R (R Z2619 u59 59) u179 179),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1038,(R u37 Z1912 37),(R u120 Z2680 120)⟩,⟨⟨(R Z296 u69 69),Z3943,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1218 120),(R u10 Z2135 10),(R u121 Z2939 121)⟩,⟨⟨Z570,Z4140,Z570,Z570⟩,Z1504,Z2336,(R Z3210 u128 128)⟩,⟨(R Z827 u79 79),Z1646,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3488⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3756,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1081 21),(R u37 Z1969 37),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z400,(R (R Z3972 u15 15) u79 79),Z400,Z400⟩,(R (R Z1256 u17 17) u26 26),Z2214,(R u121 (R u90 Z2982 90) 121)⟩,⟨(R (R Z666 u69 69) u79 79),(R u90 Z1538 90),Z2361,Z3263⟩,⟨(R u90 Z927 90),(R u100 Z1753 100),Z2547,Z3524⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1131 21),Z2020,(R u120 Z2837 120)⟩,⟨⟨(R u10 Z463 10),Z4055,(R u10 Z463 10),(R u10 Z463 10)⟩,Z1355,(R u100 Z2260 100),(R (R Z3103 u92 92) u128 128)⟩,⟨(R Z718 u74 74),Z1566,Z2380,Z3359⟩,⟨Z967,Z1809,Z2592,Z3601⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3916,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1170 85),(R u120 Z2057 120),(R u57 Z2923 57)⟩,⟨⟨(R Z533 u15 15),Z4115,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u21 Z1452 21),(R u37 Z2291 37),Z3166⟩,⟨(R Z799 u15 15),(R Z1603 u79 79),Z2416,Z3424⟩,⟨Z995,(R u100 Z1869 100),Z2641,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3703,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1044 21),(R u101 Z1933 101),(R u120 Z2686 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3951,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1222,Z2164,(R u121 Z2943 121)⟩,⟨⟨Z598,Z4147,Z598,Z598⟩,Z1516,Z2343,Z3227⟩,⟨Z899,(R Z1656 u128 128),(R Z2482 u128 128),Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1086 21),(R u37 Z1973 37),(R u120 Z2793 120)⟩,⟨⟨Z404,(R (R Z3979 u15 15) u79 79),Z404,Z404⟩,(R u121 Z1274 121),Z2220,(R u121 Z3029 121)⟩,⟨(R u10 Z672 10),Z1542,Z2367,Z3320⟩,⟨Z941,Z1765,Z2560,Z3547⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,(R u21 Z1143 21),(R u100 Z2042 100),(R u120 Z2841 120)⟩,⟨⟨(R u10 Z474 10),Z4062,(R u10 Z474 10),(R u10 Z474 10)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2265,(R u57 Z3111 57)⟩,⟨(R Z722 u74 74),(R Z1576 u15 15),Z2387,Z3378⟩,⟨Z971,(R u100 Z1846 100),Z2604,Z3606⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3922,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1190,(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨⟨Z542,Z4122,Z542,Z542⟩,(R u21 Z1462 21),(R u101 Z2310 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z814,Z1609,(R Z2431 u79 79),Z3430⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1879 37),Z2645,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3746,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 Z1060 85),(R u101 Z1938 101),(R u120 Z2691 120)⟩,⟨⟨Z369,Z3958,Z369,Z369⟩,(R u120 Z1226 120),(R Z2168 u74 74),(R u121 Z2974 121)⟩,⟨⟨(R (R Z614 u74 74) u92 92),Z4165,(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,(R Z1526 u26 26),Z2347,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z908 u17 17) u26 26),Z1729,(R Z2486 u128 128),Z3501⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3810,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1106 85),(R u101 Z1986 101),Z2797⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4024,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,(R (R u90 Z1336 90) u92 92),(R u100 Z2251 100),(R u121 Z3039 121)⟩,⟨(R u10 Z678 10),Z1546,Z2371,Z3325⟩,⟨Z945,(R (R Z1788 u33 33) u36 36),(R (R Z2567 u58 58) u178 178),Z3553⟩⟩,⟨⟨⟨Z152,Z3872,Z152,Z152⟩,(R u85 Z1156 85),(R u100 Z2048 100),(R Z2858 u117 117)⟩,⟨⟨Z512,Z4069,Z512,Z512⟩,(R Z1388 u92 92),(R u100 Z2269 100),(R Z3129 u53 53)⟩,⟨Z790,Z1580,Z2399,Z3390⟩,⟨Z982,(R u100 Z1854 100),Z2613,Z3611⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3930,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1199,(R u121 Z2093 121),(R u121 Z2931 121)⟩,⟨⟨Z554,Z4126,Z554,Z554⟩,(R u85 Z1475 85),(R u101 Z2317 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z818,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2435,Z3446⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1895 101),Z2651,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3689,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1031,(R u37 Z1908 37),(R u100 Z2676 100)⟩,⟨⟨Z285,Z3938,Z285,Z285⟩,(R u120 Z1215 120),(R u121 Z2109 121),(R u121 Z2936 121)⟩,⟨⟨Z565,Z4134,Z565,Z565⟩,Z1496,Z2332,(R Z3207 u128 128)⟩,⟨Z823,Z1634,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3472⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3753,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1077 21),(R u37 Z1959 37),Z2771⟩,⟨⟨(R Z376 u136 136),(R (R Z3966 u15 15) u79 79),(R Z376 u136 136),(R Z376 u136 136)⟩,(R u57 Z1248 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 (R u90 Z2979 90) 121)⟩,⟨(R (R Z644 u5 5) u15 15),(R u90 Z1533 90),Z2356,(R Z3260 u128 128)⟩,⟨(R u90 Z924 90),(R u100 Z1750 100),(R u121 Z2516 121),Z3519⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3818,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1112 85),(R u101 Z1999 101),(R (R Z2827 u53 53) u56 56)⟩,⟨⟨(R u65 Z447 65),Z4033,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1341,(R u100 Z2257 100),(R (R Z3100 u92 92) u128 128)⟩,⟨(R u10 Z690 10),Z1558,Z2376,Z3352⟩,⟨(R Z957 u17 17),(R u100 Z1800 100),Z2589,Z3561⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3908,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1167 85),(R u120 (R u100 Z2054 100) 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z522,Z4077,Z522,Z522⟩,Z1393,(R u37 Z2284 37),(R u121 Z3144 121)⟩,⟨Z795,Z1592,Z2411,Z3418⟩,⟨Z989,(R u100 Z1866 100),Z2627,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3694,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1039 u92 92),(R u37 Z1913 37),(R u100 Z2683 100)⟩,⟨⟨(R Z297 u69 69),Z3945,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1219,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨⟨(R u10 Z576 10),Z4141,(R u10 Z576 10),(R u10 Z576 10)⟩,Z1510,Z2340,Z3211⟩,⟨(R Z828 u79 79),(R Z1653 u92 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3489⟩⟩,⟨⟨⟨Z88,Z3757,Z88,Z88⟩,(R u21 Z1083 21),(R u37 Z1970 37),(R u120 Z2790 120)⟩,⟨⟨Z401,(R (R Z3973 u15 15) u79 79),Z401,Z401⟩,(R u121 (R u90 Z1265 90) 121),Z2217,(R u121 Z3026 121)⟩,⟨(R (R Z668 u69 69) u79 79),(R u90 Z1539 90),Z2362,Z3317⟩,⟨(R u90 Z929 90),(R u100 Z1754 100),Z2548,Z3525⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3824,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1133 21),Z2026,(R u120 Z2838 120)⟩,⟨⟨(R u10 Z466 10),Z4056,(R u10 Z466 10),(R u10 Z466 10)⟩,Z1358,Z2262,(R (R Z3104 u92 92) u128 128)⟩,⟨(R Z719 u74 74),Z1571,Z2382,Z3372⟩,⟨Z968,Z1811,Z2593,Z3602⟩⟩,⟨⟨⟨Z178,Z3917,Z178,Z178⟩,Z1182,Z2064,(R u57 Z2924 57)⟩,⟨⟨(R Z534 u15 15),Z4116,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u21 Z1456 21),(R u37 Z2296 37),Z3167⟩,⟨(R Z800 u15 15),(R Z1605 u79 79),Z2420,Z3425⟩,⟨Z996,(R u100 Z1870 100),Z2642,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3742,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1046 21),(R u101 Z1934 101),(R u100 Z2687 100)⟩,⟨⟨Z333,Z3952,Z333,Z333⟩,(R u120 Z1223 120),(R Z2165 u74 74),(R u121 Z2944 121)⟩,⟨⟨Z600,Z4151,Z600,Z600⟩,Z1520,Z2344,Z3231⟩,⟨Z902,(R (R Z1657 u92 92) u128 128),Z2483,Z3496⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3773,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1102 u150 150),(R u37 Z1974 37),(R u120 Z2794 120)⟩,⟨⟨Z405,(R (R Z3980 u15 15) u79 79),Z405,Z405⟩,(R u121 Z1277 121),Z2221,(R u121 Z3036 121)⟩,⟨Z674,(R u90 Z1543 90),Z2368,Z3321⟩,⟨Z942,Z1782,(R (R Z2562 u58 58) u178 178),Z3548⟩⟩,⟨⟨⟨Z141,Z3867,Z141,Z141⟩,(R u21 Z1144 21),(R u120 (R u100 Z2043 100) 120),(R u120 Z2842 120)⟩,⟨⟨(R u10 Z477 10),Z4063,(R u10 Z477 10),(R u10 Z477 10)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u100 Z2266 100),(R u57 Z3112 57)⟩,⟨(R Z723 u74 74),(R Z1577 u15 15),Z2388,Z3382⟩,⟨Z972,(R u100 Z1847 100),Z2606,Z3608⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3924,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1193,(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨⟨Z546,Z4123,Z546,Z546⟩,(R u21 Z1464 21),(R u101 Z2311 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z815,Z1614,(R Z2432 u79 79),Z3441⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2646,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3747,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),(R u101 Z1939 101),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z370,Z3959,Z370,Z370⟩,(R u120 Z1227 120),(R Z2169 u74 74),(R u121 Z2975 121)⟩,⟨⟨(R (R Z615 u74 74) u92 92),Z4166,(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,(R u90 Z1527 90),Z2348,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u90 Z920 90),Z1732,(R Z2487 u128 128),Z3503⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3811,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1107 85),(R u101 Z1987 101),(R Z2804 u117 117)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4025,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R (R u90 (R Z1337 u74 74) 90) u92 92),Z2253,(R u121 Z3040 121)⟩,⟨(R u10 Z683 10),Z1550,Z2372,Z3326⟩,⟨Z946,(R u100 Z1796 100),Z2574,Z3555⟩⟩,⟨⟨⟨Z155,Z3895,Z155,Z155⟩,(R u85 Z1157 85),(R u120 (R u100 Z2049 100) 120),(R u120 Z2889 120)⟩,⟨⟨Z515,Z4070,Z515,Z515⟩,(R Z1389 u92 92),Z2272,(R u121 Z3132 121)⟩,⟨Z791,Z1583,(R Z2404 u15 15),Z3412⟩,⟨(R Z983 u81 81),(R u100 Z1856 100),(R (R Z2615 u59 59) u179 179),Z3612⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3931,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1205 u56 56),(R u121 Z2096 121),(R u121 Z2932 121)⟩,⟨⟨Z558,Z4130,Z558,Z558⟩,(R u85 Z1478 85),(R u101 Z2322 101),Z3194⟩,⟨Z819,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2437,Z3449⟩,⟨Z1016,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2656,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3690,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z1036 u92 92),(R u37 Z1910 37),(R u120 Z2678 120)⟩,⟨⟨Z287,Z3939,Z287,Z287⟩,Z1216,Z2117,(R u121 Z2937 121)⟩,⟨⟨(R u10 Z566 10),Z4138,(R u10 Z566 10),(R u10 Z566 10)⟩,Z1500,Z2333,(R Z3208 u128 128)⟩,⟨(R Z824 u79 79),Z1635,(R (R Z2457 u44 44) u176 176),Z3473⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3754,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1078 21),(R u37 Z1960 37),Z2773⟩,⟨⟨(R Z377 u136 136),(R (R Z3970 u15 15) u79 79),(R Z377 u136 136),(R Z377 u136 136)⟩,(R u57 Z1251 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2980 121)⟩,⟨Z650,Z1536,Z2358,(R Z3261 u128 128)⟩,⟨Z925,(R u100 Z1751 100),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3820,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,Z2009,(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R Z455 u74 74),Z4050,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1352,(R u100 Z2258 100),(R (R Z3101 u92 92) u128 128)⟩,⟨(R Z695 u142 142),Z1560,Z2377,Z3353⟩,⟨(R Z959 u17 17),(R u100 Z1801 100),Z2590,Z3598⟩⟩,⟨⟨⟨Z175,Z3910,Z175,Z175⟩,(R u85 Z1168 85),(R u100 Z2055 100),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z528,Z4078,Z528,Z528⟩,Z1447,(R u37 Z2287 37),(R u121 Z3150 121)⟩,⟨Z796,Z1597,Z2413,Z3420⟩,⟨Z990,(R u100 Z1867 100),Z2630,Z3637⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3696,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z1040 u92 92),(R u37 Z1914 37),(R u120 Z2684 120)⟩,⟨⟨(R Z298 u69 69),Z3946,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1220,Z2144,(R u121 Z2941 121)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4145,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1514,Z2341,Z3225⟩,⟨Z883,(R (R Z1654 u92 92) u128 128),Z2465,Z3491⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1084 21),(R u37 Z1971 37),(R u120 Z2791 120)⟩,⟨⟨Z402,(R (R Z3974 u15 15) u79 79),Z402,Z402⟩,(R u121 (R u90 Z1268 90) 121),Z2218,(R u121 Z3027 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1540,Z2365,Z3318⟩,⟨(R Z932 u81 81),Z1757,Z2551,Z3545⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3825,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1140 21),(R (R Z2032 u36 36) u56 56),(R u120 Z2839 120)⟩,⟨⟨(R u10 Z470 10),Z4057,(R u10 Z470 10),(R u10 Z470 10)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u100 Z2263 100),Z3105⟩,⟨(R Z720 u74 74),(R Z1574 u15 15),Z2383,Z3375⟩,⟨Z969,(R Z1817 u97 97),Z2594,Z3603⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3918,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1187,(R u57 Z2067 57),(R u57 Z2925 57)⟩,⟨⟨(R Z538 u15 15),Z4117,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u21 Z1458 21),(R Z2299 u173 173),Z3168⟩,⟨(R Z801 u15 15),Z1606,Z2425,Z3427⟩,⟨Z1001,(R u37 Z1873 37),Z2643,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3743,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u21 Z1050 21),(R u101 Z1936 101),(R u100 Z2689 100)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z3953,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u120 Z1224 120),(R Z2166 u74 74),(R u121 Z2945 121)⟩,⟨⟨(R (R Z612 u74 74) u92 92),Z4152,(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,(R Z1521 u26 26),Z2345,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z904 u17 17) u26 26),(R (R Z1658 u92 92) u128 128),(R Z2484 u128 128),Z3498⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1103 85),(R Z1983 u167 167),(R u120 Z2795 120)⟩,⟨⟨Z406,Z4018,Z406,Z406⟩,(R u121 Z1280 121),Z2222,(R u121 Z3037 121)⟩,⟨(R u10 Z676 10),(R u90 Z1544 90),Z2369,Z3322⟩,⟨Z943,Z1785,(R (R Z2563 u58 58) u178 178),Z3550⟩⟩,⟨⟨⟨Z147,Z3868,Z147,Z147⟩,(R u21 Z1145 21),(R u120 Z2045 120),Z2849⟩,⟨⟨(R (R u10 Z480 10) u26 26),Z4064,(R (R u10 Z480 10) u26 26),(R (R u10 Z480 10) u26 26)⟩,Z1384,(R u100 Z2267 100),(R u57 Z3117 57)⟩,⟨Z777,(R Z1578 u15 15),Z2390,Z3384⟩,⟨Z979,(R u100 Z1848 100),Z2607,Z3609⟩⟩,⟨⟨⟨Z184,Z3925,Z184,Z184⟩,Z1194,(R u57 Z2080 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z547,Z4124,Z547,Z547⟩,(R u21 Z1467 21),(R u101 Z2313 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z816,Z1620,(R Z2433 u79 79),Z3443⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1889 101),Z2647,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3749,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1066 85),(R u101 Z1941 101),(R u100 Z2693 100)⟩,⟨⟨Z372,Z3960,Z372,Z372⟩,(R u120 Z1228 120),Z2170,(R u121 (R u90 Z2976 90) 121)⟩,⟨⟨(R Z616 u92 92),Z4167,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1529,Z2351,Z3257⟩,⟨Z921,(R (R Z1734 u33 33) u36 36),Z2488,Z3505⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3813,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u85 Z1108 85),(R u101 Z1995 101),Z2806⟩,⟨⟨(R u1 Z417 1),Z4026,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R u90 (R Z1338 u74 74) 90) u92 92),(R u100 Z2254 100),(R u121 Z3041 121)⟩,⟨(R u10 Z684 10),Z1553,Z2373,Z3327⟩,⟨Z953,(R u100 Z1797 100),Z2579,Z3557⟩⟩,⟨⟨⟨Z158,Z3896,Z158,Z158⟩,(R u85 Z1158 85),(R u100 Z2050 100),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z516,Z4071,Z516,Z516⟩,(R Z1390 u92 92),Z2276,(R u121 Z3137 121)⟩,⟨Z792,Z1584,(R Z2406 u15 15),Z3413⟩,⟨(R Z984 u81 81),(R u100 Z1861 100),(R (R Z2616 u59 59) u179 179),Z3613⟩⟩,⟨⟨⟨Z188,Z3932,Z188,Z188⟩,(R Z1206 u56 56),(R u121 Z2100 121),(R u121 Z2933 121)⟩,⟨⟨(R Z559 u79 79),Z4131,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u85 Z1481 85),Z2325,Z3204⟩,⟨Z820,(R (R Z1630 u64 64) u160 160),Z2439,Z3469⟩,⟨Z1018,Z1905,Z2662,Z3666⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
