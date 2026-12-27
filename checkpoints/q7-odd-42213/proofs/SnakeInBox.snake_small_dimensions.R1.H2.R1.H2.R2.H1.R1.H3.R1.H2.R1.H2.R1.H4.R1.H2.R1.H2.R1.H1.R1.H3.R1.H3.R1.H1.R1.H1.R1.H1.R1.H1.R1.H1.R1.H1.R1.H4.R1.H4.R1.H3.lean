import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14227767331) (lf 57349) (lf 57349)) (lf 127005875364007) (lf 1053962173398220994) (lf 7315693613)) (node (node (lf 86321394720901) (lf 15302418532) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 8043744303020015894674) (lf 17114783975)) (node (lf 7822230220957683957892) (lf 855784546461073558) (lf 139103322218653) (lf 3244301)) (node (lf 855771350710796430) (lf 140200551833775) (lf 9003074085041039229124) (lf 3285391))) (node (node (node (lf 2483101701) (lf 2064547) (lf 2483101701) (lf 2483101701)) (lf 97318121824421) (lf 1695823) (lf 110621361574202983892762670)) (node (node (lf 927828394321764486) (lf 14227955796) (lf 927828394321764486) (lf 927828394321764486)) (lf 26941189333009) (lf 51682885648454) (lf 16980599003)) (node (lf 14429708439) (lf 1564859) (lf 69825498701855) (lf 3227943)) (node (lf 417827) (lf 1859779) (lf 135805324288167) (lf 123154966773776))) (node (node (node (lf 1543577607) (lf 139649252048936) (lf 1543577607) (lf 1543577607)) (lf 483375) (lf 16040845519) (lf 1007667)) (node (node (lf 3422724115) (lf 15772418144) (lf 3422724115) (lf 3422724115)) (lf 3557187603) (lf 16711950549) (lf 69826371108926)) (node (lf 17044376608787) (lf 1417373) (lf 122610245099679) (lf 3309887)) (node (lf 88255274414894044026257412) (lf 1630279) (lf 7047274537) (lf 123155772080156))) (node (node (node (lf 1140924423) (lf 117659958689846) (lf 1140924423) (lf 1140924423)) (lf 7315234853) (lf 123709085556881) (lf 1859795)) (node (node (lf 46732801187861) (lf 16644923512) (lf 46732801187861) (lf 46732801187861)) (lf 29140413874196) (lf 14698569883) (lf 17249050849)) (node (lf 51129505521685) (lf 11732412989545260630046) (lf 53332488618016) (lf 3178845)) (node (lf 56628003282983) (lf 57179973926980) (lf 136904835915945) (lf 125354929586206)))) (node (node (node (node (lf 1106053) (lf 15033172003) (lf 1106053) (lf 1106053)) (lf 8486285992611741450374) (lf 7315529805) (lf 139104127590573)) (node (node (lf 918828892453707908) (lf 1597547) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702695) (lf 51132995510293) (lf 16577781943)) (node (lf 47832446984211) (lf 1107989974220062870) (lf 139103053652125) (lf 3227927)) (node (lf 999903581552427150) (lf 1564849) (lf 9003074083391570215076) (lf 3219847))) (node (node (node (lf 4630814725) (lf 100066832859176) (lf 4630814725) (lf 4630814725)) (lf 128104447402121) (lf 7449731143) (lf 140203773255855)) (node (node (lf 26940249612297) (lf 139652204838996) (lf 26940249612297) (lf 26940249612297)) (lf 3288670225) (lf 14430134423) (lf 9372081034554964132026)) (node (lf 100615985488019) (lf 12819325083) (lf 69825364418639) (lf 3162411)) (node (lf 1466531) (lf 5167947781) (lf 9076870068535266394278) (lf 136349106503696))) (node (node (node (lf 4764917767) (lf 116560312827956) (lf 4764917767) (lf 4764917767)) (lf 1532077) (lf 1712209) (lf 67076786634802)) (node (node (lf 3025491222364862709779) (lf 126459138850916) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12282405043) (lf 136354475983060) (lf 9445881521099734106334)) (node (lf 10404369013426366930962) (lf 16980025517) (lf 140202699514015) (lf 3227973)) (node (lf 99517145063557) (lf 5839052807) (lf 8121032805) (lf 15771861020))) (node (node (node (lf 2751602697) (lf 12214689846) (lf 2751602697) (lf 2751602697)) (lf 1417381) (lf 1728595) (lf 16980582645)) (node (node (lf 10182981059645083369476) (lf 17047576702) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1098977826827436180) (lf 53332555816989) (lf 3187075)) (node (lf 414347110381682700) (lf 12819325087) (lf 6913040483) (lf 3211615)) (node (lf 56628540203047) (lf 647245) (lf 136355080077480) (lf 136350046027806)))) (node (node (node (node (lf 1204359) (lf 15435874339) (lf 1204359) (lf 1204359)) (lf 26940786663433) (lf 7315628109) (lf 1957999)) (node (node (lf 87420906365063) (lf 2064451) (lf 87420906365063) (lf 87420906365063)) (lf 12819226791) (lf 50583239688212) (lf 17249018089)) (node (lf 47832446984199) (lf 66524279136297) (lf 53332690034775) (lf 3326235)) (node (lf 53328528777233) (lf 1597507) (lf 61029808136231) (lf 86871082516496))) (node (node (node (lf 13221568645) (lf 117659019165736) (lf 13221568645) (lf 13221568645)) (lf 792726454291169416) (lf 4058707078566841466894) (lf 7449976913)) (node (node (lf 114910844559497) (lf 14362173526) (lf 114910844559497) (lf 114910844559497)) (lf 11879686313) (lf 122609976533143) (lf 9445872513900345131228)) (node (lf 118208171532423) (lf 1532061) (lf 105784551419033653416149022) (lf 3326251)) (node (lf 55528357437477) (lf 55531042086981) (lf 9076870067985174806694) (lf 10469269532))) (node (node (node (lf 10134610055) (lf 126455917625396) (lf 10134610055) (lf 10134610055)) (lf 1925295) (lf 6510223437) (lf 2007219)) (node (node (lf 14161240211) (lf 16913301604) (lf 14161240211) (lf 14161240211)) (lf 12282388627) (lf 6241869851) (lf 9445881518900173848766)) (node (lf 120407194837147) (lf 1564735) (lf 1843297) (lf 3342663)) (node (lf 125906229502117) (lf 127008023109831) (lf 66527500738601) (lf 10940039198))) (node (node (node (lf 11342520455) (lf 139650191573046) (lf 11342520455) (lf 11342520455)) (lf 15906218125) (lf 6107619411) (lf 16980549845)) (node (lf 117108525670547) (lf 279253966913945638) (lf 53332555702301) (lf 3260675)) (node (lf 18144022421519) (lf 17114325175) (lf 1876069) (lf 3195235)) (node (lf 88859811120685952352403462) (lf 1679555) (lf 876643) (lf 11275624488)))) (node (node (node (node (lf 1597587) (lf 1925283) (lf 1597587) (lf 1597587)) (lf 3837138962656239321096) (lf 15906480325) (lf 8523735119)) (node (node (lf 113811198713999) (lf 117661971955796) (lf 113811198713999) (lf 113811198713999)) (lf 16040583343) (lf 52232641470535) (lf 8523833403)) (node (lf 12282159251) (lf 4228341787) (lf 69825498701911) (lf 3178789)) (node (lf 1297089471455658000) (lf 811075) (lf 495453140528185382) (lf 100065222246416))) (node (node (node (lf 13221666949) (lf 11275165736) (lf 13221666949) (lf 13221666949)) (lf 1044931881915941000) (lf 14027448463) (lf 60480119504944)) (node (node (lf 936845489248256136) (lf 139652339056726) (lf 936845489248256136) (lf 936845489248256136)) (lf 797232803100295312) (lf 1761493) (lf 69826438225983)) (node (lf 1237141) (lf 16980074653) (lf 140202833862871) (lf 3277107)) (node (lf 55528894341157) (lf 117111747289221) (lf 7047274597) (lf 100066027552796))) (node (node (node (lf 13355901063) (lf 16912908340) (lf 13355901063) (lf 13355901063)) (lf 3288703013) (lf 794705) (lf 2023603)) (node (node (lf 46731190509587) (lf 136354877866086) (lf 46731190509587) (lf 46731190509587)) (lf 31339638464533) (lf 4501428942933745877018) (lf 17249067261)) (node (lf 981886983818403986) (lf 34638307647519) (lf 53332555735073) (lf 3260747)) (node (lf 8412490009117514285188) (lf 1035941177349128326) (lf 860201) (lf 13087522846))) (node (node (node (lf 11342585993) (lf 14362894422) (lf 11342585993) (lf 11342585993)) (lf 3288719375) (lf 14698586323) (lf 16443416757)) (node (lf 12147925125) (lf 105015642841255) (lf 139103053766869) (lf 3178761)) (node (lf 34636696870935) (lf 105015911309471) (lf 486445941139456068) (lf 3309933)) (node (lf 100616656707719) (lf 1794255) (lf 1925347) (lf 12215148598))))) (node (node (node (node (node (lf 155653) (lf 14228414548) (lf 155653) (lf 155653)) (lf 127005338427527) (lf 1679437) (lf 7315497005)) (node (node (lf 95117487743109) (lf 15435874371) (lf 95117487743109) (lf 95117487743109)) (lf 4228243471) (lf 1744981) (lf 17114783959)) (node (lf 1237015) (lf 1107989974220161190) (lf 139103053717709) (lf 3244303)) (node (lf 999886538786652302) (lf 140200551833759) (lf 9003074085041039229092) (lf 3309935))) (node (node (node (lf 4630585349) (lf 17046683683) (lf 4630585349) (lf 4630585349)) (lf 92919941079177) (lf 5436465223) (lf 140203773452495)) (node (node (lf 927837190414786694) (lf 15772319828) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288719401) (lf 51682885648406) (lf 16980598971)) (node (lf 12282159239) (lf 1532083) (lf 69825364451415) (lf 3260711)) (node (lf 811043) (lf 1613893) (lf 128108608413863) (lf 125353990062096))) (node (node (node (lf 2617319431) (lf 100067638165556) (lf 2617319431) (lf 2617319431)) (lf 876603) (lf 14966972559) (lf 811091)) (node (node (lf 5570207763) (lf 136354475212896) (lf 5570207763) (lf 5570207763)) (lf 3959873587) (lf 1843413) (lf 572024230268092478)) (node (lf 32437673631771) (lf 2072749) (lf 140202699612319) (lf 3326271)) (node (lf 99517413531813) (lf 5839118407) (lf 8121032807) (lf 125354795368476))) (node (node (node (lf 2751537159) (lf 123157516910646) (lf 2751537159) (lf 2751537159)) (lf 11879686309) (lf 123159329751244) (lf 1859763)) (node (node (lf 46732801122309) (lf 2064491) (lf 46732801122309) (lf 46732801122309)) (lf 30789882642452) (lf 9224371956933029675162) (lf 17249018081)) (node (lf 51129505521677) (lf 11732696719070832541742) (lf 17248821457) (lf 3244381)) (node (lf 30239321546759) (lf 57179302821896) (lf 136904835899561) (lf 126454441230366)))) (node (node (node (node (lf 1204357) (lf 15033720928) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 6241755205) (lf 130307497500845)) (node (node (lf 1171471) (lf 1925315) (lf 1171471) (lf 1171471)) (lf 12819243183) (lf 50583239802948) (lf 16577650871)) (node (lf 30238650327047) (lf 9076653868811560468630) (lf 8265136760400524181660) (lf 3277079)) (node (lf 18144022470673) (lf 2105535) (lf 9003074085041038983332) (lf 3309947))) (node (node (node (lf 2508919334607006007301) (lf 11274838056) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 128104984289445) (lf 5302181903) (lf 1144045712696983726)) (node (node (lf 2951695233922430500872) (lf 123159664394326) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11215841098488869093392) (lf 14967038151) (lf 16980599021)) (node (lf 118208171532435) (lf 12550824091) (lf 52232641437727) (lf 3195179)) (node (lf 1859747) (lf 6778691653) (lf 8781695141208057757862) (lf 16912613392))) (node (node (node (lf 4765048839) (lf 117659824472116) (lf 4765048839) (lf 4765048839)) (lf 1925293) (lf 6510223439) (lf 2023669)) (node (node (lf 10403111059) (lf 15301697636) (lf 10403111059) (lf 10403111059)) (lf 12550840499) (lf 1794139) (lf 9445881521099734106302)) (node (lf 10404369013426501148690) (lf 16980025501) (lf 9371954918371161194702) (lf 3342661)) (node (lf 125906229469349) (lf 6912794631) (lf 860261) (lf 136349911810076))) (node (node (node (lf 9740061023700435124228) (lf 15772074038) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15906218149) (lf 5839167571) (lf 16712114405)) (node (node (lf 10537312403) (lf 16913465464) (lf 10537312403) (lf 10537312403)) (lf 1499191) (lf 51133398294557) (lf 3195139)) (node (lf 86322065875085) (lf 17114325179) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 56628540137479) (lf 745551) (lf 1925227) (lf 16912728094)))) (node (node (node (node (lf 1335431) (lf 15436374118) (lf 1335431) (lf 1335431)) (lf 26940786647049) (lf 6241755149) (lf 8523735143)) (node (node (lf 96216999387271) (lf 2064579) (lf 96216999387271) (lf 96216999387271)) (lf 11745419407) (lf 14832804037) (lf 1153058410315284712)) (node (lf 10256632915856606773254) (lf 66524279119913) (lf 69825498701915) (lf 3178785)) (node (lf 1297054836638056464) (lf 565315) (lf 495453140528414790) (lf 10939924496))) (node (node (node (lf 10000375941) (lf 123156577386536) (lf 10000375941) (lf 10000375941)) (lf 1044931881915957412) (lf 14027448519) (lf 60480388137040)) (node (node (lf 792713258540826760) (lf 15772336214) (lf 792713258540826760) (lf 792713258540826760)) (lf 97318390276241) (lf 9076798001593970114710) (lf 2089087)) (node (lf 118209782210711) (lf 2072763) (lf 105785658228184424664121374) (lf 3178801)) (node (lf 29139809902597) (lf 55531042021381) (lf 1908841) (lf 10940022812))) (node (node (node (lf 11208351879) (lf 12080472116) (lf 11208351879) (lf 11208351879)) (lf 1925307) (lf 663629) (lf 2056439)) (node (node (lf 7748434236364146507923) (lf 139653278580836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6863008549520194945170) (lf 6376087635) (lf 9408965512754617893054)) (node (lf 120407194820755) (lf 34638576148511) (lf 53332690051153) (lf 3162443)) (node (lf 125905692565637) (lf 118211393151111) (lf 7047258153) (lf 92369580261406))) (node (node (node (lf 9731907717) (lf 14227767363) (lf 9731907717) (lf 9731907717)) (lf 1433647) (lf 5839151123) (lf 16980549813)) (node (lf 10537312389) (lf 279253966913945622) (lf 51132995575837) (lf 3293443)) (node (lf 34636831121431) (lf 12819226783) (lf 59930162520101) (lf 3228003)) (node (lf 100617059377319) (lf 1794253) (lf 1007723) (lf 12080021539)))) (node (node (node (node (lf 873787397950718084) (lf 16643981347) (lf 873787397950718084) (lf 873787397950718084)) (lf 3837174991453258285064) (lf 13758931085) (lf 8523735087)) (node (node (lf 96217938911367) (lf 123159530176596) (lf 96217938911367) (lf 96217938911367)) (lf 16040452239) (lf 52232641470487) (lf 8255135803)) (node (lf 14429642899) (lf 8254906427) (lf 53332690001951) (lf 3227941)) (node (lf 1335331) (lf 1614019) (lf 131407277777123) (lf 13087408144))) (node (node (node (lf 13221798021) (lf 15771959336) (lf 13221798021) (lf 13221798021)) (lf 385069) (lf 14966972615) (lf 59380607877168)) (node (node (lf 936845489248239752) (lf 125359358771296) (lf 936845489248239752) (lf 936845489248239752)) (lf 1466419) (lf 16711950551) (lf 69827176546398)) (node (lf 1237129) (lf 1482925) (lf 140202833862863) (lf 3309875)) (node (lf 55528357404677) (lf 125907840311429) (lf 57731273498665) (lf 13087506460))) (node (node (node (lf 13356032135) (lf 139650057355316) (lf 13356032135) (lf 13356032135)) (lf 3288702989) (lf 6510223377) (lf 2056419)) (node (node (lf 46732801122323) (lf 16913317990) (lf 46732801122323) (lf 46732801122323)) (lf 30789882757156) (lf 14967087323) (lf 17249067257)) (node (lf 981886983952621714) (lf 69823216672815) (lf 53332622934096) (lf 3293515)) (node (lf 8412526040113556504708) (lf 5436399685) (lf 8121032745) (lf 116558836432926))) (node (node (node (lf 756683911430455428) (lf 15033172035) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449485359) (lf 14295916691) (lf 17114800375)) (node (lf 14295408773) (lf 100617327796375) (lf 121510733455517) (lf 3211529)) (node (lf 52231030431767) (lf 140200551866551) (lf 486445941139456036) (lf 3342701)) (node (lf 127005875314855) (lf 1925327) (lf 2056427) (lf 1597475))))) (node (node (node (node (node (lf 155655) (lf 14362001443) (lf 155655) (lf 155655)) (lf 127005875298439) (lf 5436448837) (lf 13429720636300764741676)) (node (node (lf 112709673787525) (lf 15436636262) (lf 112709673787525) (lf 112709673787525)) (lf 7449600047) (lf 51132995625029) (lf 17114783927)) (node (lf 30238650327059) (lf 1107989974220161174) (lf 121510330736797) (lf 3178773)) (node (lf 999903581552459926) (lf 140200551768223) (lf 8707908163813707907236) (lf 3252619))) (node (node (node (lf 2483200005) (lf 17046986878) (lf 2483200005) (lf 2483200005)) (lf 97318121824393) (lf 6376005711) (lf 140203773452463)) (node (node (lf 927837191354310790) (lf 136353669906516) (lf 927837191354310790) (lf 927837191354310790)) (lf 26941055115281) (lf 47834259308566) (lf 17114816731)) (node (lf 14429642887) (lf 1532059) (lf 52232909938719) (lf 3309863)) (node (lf 1351843) (lf 5704884293) (lf 131407143297191) (lf 126453501706256))) (node (node (node (lf 4764803079) (lf 12080144436) (lf 4764803079) (lf 4764803079)) (lf 10994736881380318609442) (lf 16040714383) (lf 811059)) (node (node (lf 1812127763) (lf 16913268832) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 2040021) (lf 141304358887647)) (node (lf 32437539397651) (lf 2072733) (lf 140202699579599) (lf 3350935)) (node (lf 95119098552453) (lf 6912860231) (lf 66527500754985) (lf 126454307012636))) (node (node (node (lf 1140924421) (lf 125356540198966) (lf 1140924421) (lf 1140924421)) (lf 1450157) (lf 123159329751184) (lf 1728691)) (node (node (lf 10182836931262867980292) (lf 2064619) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12148170917) (lf 1810525) (lf 1157564759124410592)) (node (lf 144131132739452940) (lf 11732696719070832476190) (lf 1153045214564942032) (lf 3277149)) (node (lf 56628540153895) (lf 57179973926920) (lf 136355080093924) (lf 10604077086)))) (node (node (node (node (lf 1335429) (lf 15301640227) (lf 1335429) (lf 1335429)) (lf 26940786663461) (lf 7315497029) (lf 1067481769849749676)) (node (node (lf 9961593105863934074886) (lf 16643981379) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879702671) (lf 50583239802900) (lf 2039929)) (node (lf 47830836371463) (lf 31339772813353) (lf 9298167940976811278492) (lf 3244315)) (node (lf 53328528793629) (lf 2105521) (lf 1892455) (lf 3342715))) (node (node (node (lf 9463472261) (lf 13087604776) (lf 9463472261) (lf 9463472261)) (lf 128104447385737) (lf 7449862223) (lf 1076488969238724782)) (node (node (lf 2951695242168969052172) (lf 125358687682646) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 11879702697) (lf 14967038103) (lf 17249050861)) (node (lf 118209782145171) (lf 16845856923) (lf 69825364418591) (lf 3244331)) (node (lf 1351717) (lf 5704818693) (lf 9076843046387410583718) (lf 139647641436176))) (node (node (node (lf 11208302727) (lf 123157382692916) (lf 11208302727) (lf 11208302727)) (lf 1433763) (lf 663631) (lf 2056437)) (node (node (lf 14161207443) (lf 15772450916) (lf 14161207443) (lf 14161207443)) (lf 12148170899) (lf 6376104027) (lf 9445881521099733975230)) (node (lf 87421711769747) (lf 16979959965) (lf 8265145767599913156766) (lf 3211591)) (node (lf 125905424130181) (lf 56630687883271) (lf 7047258153) (lf 16912711708))) (node (node (node (lf 9731907719) (lf 136351656640566) (lf 9731907719) (lf 9731907719)) (lf 1417357) (lf 6107603027) (lf 16712114357)) (node (node (lf 12147925139) (lf 139654620758136) (lf 12147925139) (lf 12147925139)) (lf 30239992635415) (lf 53332555767885) (lf 3227907)) (node (lf 990878240020267148) (lf 12819292335) (lf 15504023779) (lf 3342687)) (node (lf 88858040197222780681601030) (lf 12175328519692063703106) (lf 893035) (lf 139648580960286)))) (node (node (node (node (lf 1597575) (lf 1925155) (lf 1597575) (lf 1597575)) (lf 31339370061833) (lf 15906513101) (lf 7449927759)) (node (node (lf 96217938927759) (lf 17046683715) (lf 96217938927759) (lf 96217938927759)) (lf 16040452263) (lf 9003002017000365523092) (lf 2056315)) (node (lf 10256777031044682629126) (lf 1531963) (lf 53332690034719) (lf 3211553)) (node (lf 1297089471455674396) (lf 581699) (lf 495453140528414758) (lf 92368640737296))) (node (node (node (lf 11074117765) (lf 125355600674856) (lf 11074117765) (lf 11074117765)) (lf 1044928033423917192) (lf 14966989007) (lf 60480388137008)) (node (node (lf 936828446616682632) (lf 136353804124246) (lf 936828446616682632) (lf 936828446616682632)) (lf 11879686289) (lf 15101255893) (lf 69827243663455)) (node (lf 118209782145159) (lf 12550840477) (lf 105785658223678075989245982) (lf 3211569)) (node (lf 55528894308389) (lf 97926681115943859833552900) (lf 7047274597) (lf 92369446043676))) (node (node (node (lf 13355835527) (lf 15772057652) (lf 13355835527) (lf 13355835527)) (lf 1053944579064430754) (lf 6510223437) (lf 2023651)) (node (node (lf 1220629) (lf 15435915366) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 8255168603) (lf 141304359002361)) (node (lf 120409073901723) (lf 69823216705591) (lf 53332690051105) (lf 3195211)) (node (lf 125906229436549) (lf 127008023044231) (lf 991337) (lf 98966650126366))) (node (node (node (lf 92918464454789) (lf 14228676692) (lf 92918464454789) (lf 92918464454789)) (lf 3288719399) (lf 102157552558725185994768402) (lf 16443547861)) (node (lf 12147990677) (lf 252231819058266134) (lf 12839366271999406604316) (lf 3326211)) (node (lf 52229017165847) (lf 17114325167) (lf 55531981545509) (lf 3309923)) (node (lf 96218610196615) (lf 1925325) (lf 1941739) (lf 12080930868)))) (node (node (node (node (lf 1089541) (lf 16644333688) (lf 1089541) (lf 1089541)) (lf 3837174995301750325256) (lf 14832738445) (lf 69826438291535)) (node (node (lf 113810124955783) (lf 125358553464916) (lf 113810124955783) (lf 113810124955783)) (lf 8781505959783715618958) (lf 47834326425623) (lf 13946306040904549089338)) (node (lf 10671546503) (lf 8254873627) (lf 69825498701903) (lf 3309861)) (node (lf 303139) (lf 1630403) (lf 131407277777095) (lf 116557896908816))) (node (node (node (lf 7231862348606289805445) (lf 136350717116456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 483373) (lf 16040714439) (lf 1007715)) (node (node (lf 1204243) (lf 126458870415456) (lf 1204243) (lf 1204243)) (lf 3691421747) (lf 1843415) (lf 69827176546366)) (node (lf 1220745) (lf 1482909) (lf 140202833862815) (lf 3162431)) (node (lf 55528894275589) (lf 125908377182341) (lf 8121032807) (lf 116558702215196))) (node (node (node (lf 7305658333200028598407) (lf 13087719478) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 663569) (lf 2056403)) (node (node (lf 29139004465157) (lf 139653412798566) (lf 29139004465157) (lf 29139004465157)) (lf 30789882757140) (lf 14832853147) (lf 17249067233)) (node (lf 1286173) (lf 69823216672799) (lf 53332622934048) (lf 3342667)) (node (lf 1368103) (lf 4765294601) (lf 136904835916005) (lf 117658348077086))) (node (node (node (lf 9887797121270329483268) (lf 15033983072) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243495) (lf 14698602707) (lf 16712130791)) (node (lf 14295670933) (lf 105015642742935) (lf 139103053766813) (lf 3227913)) (node (lf 3468267126628559306766) (lf 140200551866527) (lf 468429893160960036) (lf 3211631)) (node (lf 127004935774343) (lf 1794243) (lf 1941613) (lf 1335363))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362632278) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6715398561535624495238) (lf 6241787981) (lf 139104127590605)) (node (node (lf 112710479126669) (lf 1925187) (lf 112710479126669) (lf 112710479126669)) (lf 4058562945784431820814) (lf 51132995624981) (lf 16577781975)) (node (lf 47830836371475) (lf 1107986125593821334) (lf 139103053717661) (lf 3211543)) (node (lf 999903581552459918) (lf 9371806279240076607646) (lf 9003056068993060733092) (lf 3187075))) (node (node (node (lf 4630683653) (lf 98967321215016) (lf 4630683653) (lf 4630683653)) (lf 128104984289447) (lf 6375989319) (lf 131407143362735)) (node (node (lf 1187857) (lf 16913170516) (lf 1187857) (lf 1187857)) (lf 3288703017) (lf 51682885550102) (lf 17114816699)) (node (lf 14429905047) (lf 2056379) (lf 69825364451359) (lf 3326247)) (node (lf 1368227) (lf 6778626117) (lf 9076870068535266394310) (lf 15771762704))) (node (node (node (lf 2617434119) (lf 13087703092) (lf 2617434119) (lf 2617434119)) (lf 1433773) (lf 8781650092566125265038) (lf 679987)) (node (node (lf 3422740499) (lf 139653010145376) (lf 3422740499) (lf 3422740499)) (lf 92484965266054652776169490) (lf 2040033) (lf 141304358887615)) (node (lf 10404369013426501156891) (lf 12148121757) (lf 140202699579551) (lf 3178821)) (node (lf 125905692598437) (lf 6912925767) (lf 7047274537) (lf 10469859356))) (node (node (node (lf 2751537157) (lf 126456051843126) (lf 2751537157) (lf 2751537157)) (lf 15906250925) (lf 123159329734800) (lf 9224480056518695862450)) (node (node (lf 10182981046450943836164) (lf 17046683755) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12148056213) (lf 53332555817045) (lf 3162371)) (node (lf 414348759850500108) (lf 12819325111) (lf 1859683) (lf 3342685)) (node (lf 56627600613383) (lf 57179973910536) (lf 136355080093864) (lf 15771877406)))) (node (node (node (node (lf 1597573) (lf 15302156388) (lf 1597573) (lf 1597573)) (lf 22542605918217) (lf 5167947789) (lf 1135037413930401964)) (node (node (lf 9961593105864873598982) (lf 16644595832) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16040468655) (lf 46734747664404) (lf 17249018101)) (node (lf 47832447049751) (lf 66524279136309) (lf 1826911) (lf 3277083)) (node (lf 53328528793617) (lf 17181425840) (lf 56631493189671) (lf 85771570872336))) (node (node (node (lf 11074084997) (lf 116559507521576) (lf 11074084997) (lf 11074084997)) (lf 128104984289417) (lf 7449731087) (lf 1144045712696787118)) (node (node (lf 2951695242168969052168) (lf 126458199326806) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 11879702673) (lf 14430036119) (lf 16980484317)) (node (lf 100615985488007) (lf 1532085) (lf 69825364353055) (lf 3309867)) (node (lf 29140078370853) (lf 6778560517) (lf 9076870068535266164902) (lf 86871887822876))) (node (node (node (lf 13355786375) (lf 125356405981236) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 6510223439) (lf 2007267)) (node (node (lf 12013756563) (lf 136354743648356) (lf 12013756563) (lf 12013756563)) (lf 12550856883) (lf 8255152219) (lf 9445881521099197104318)) (node (lf 102815008792731) (lf 1135009372759752860) (lf 9371954918371161129118) (lf 3227975)) (node (lf 99517413499013) (lf 98531217821735768159698950) (lf 8121032805) (lf 139648446742556))) (node (node (node (lf 92918464454791) (lf 16912924726) (lf 92918464454791) (lf 92918464454791)) (lf 1941677) (lf 5704933395) (lf 16980549861)) (node (node (lf 14295408787) (lf 17047715966) (lf 14295408787) (lf 14295408787)) (lf 34638307581975) (lf 53332555767837) (lf 3252619)) (node (lf 1302559) (lf 12819292319) (lf 8634112179769926238370) (lf 3162467)) (node (lf 88859811084653856798556166) (lf 1695949) (lf 909419) (lf 11274616867)))) (node (node (node (node (lf 1335443) (lf 1335403) (lf 1335443) (lf 1335443)) (lf 3837174995301750325284) (lf 14027432077) (lf 7449927727)) (node (node (lf 113810124972175) (lf 17047249022) (lf 113810124972175) (lf 113810124972175)) (lf 12819226767) (lf 1761367) (lf 8523833435)) (node (lf 10671546515) (lf 4228341811) (lf 53332690001999) (lf 3244321)) (node (lf 1297089471455674384) (lf 680003) (lf 468430992672604198) (lf 98965710602256))) (node (node (node (lf 13221601413) (lf 126455112319016) (lf 13221601413) (lf 13221601413)) (lf 1044931881915957384) (lf 16040730831) (lf 495455339618631728)) (node (node (lf 936845489248256140) (lf 16913186902) (lf 936845489248256140) (lf 936845489248256140)) (lf 11879653521) (lf 16711868629) (lf 69827243532351)) (node (lf 7896026205551422750854) (lf 16980074677) (lf 140202833862875) (lf 3326257)) (node (lf 55528088969221) (lf 125908377247941) (lf 66527500755045) (lf 98966515908636))) (node (node (node (lf 11208417415) (lf 136351522422836) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 5436448785) (lf 2023635)) (node (node (lf 29139004465171) (lf 15772467302) (lf 29139004465171) (lf 29139004465171)) (lf 29140480991253) (lf 8255135771) (lf 141304359002337)) (node (lf 981886983952629915) (lf 69823216705567) (lf 53332689952801) (lf 3244363)) (node (lf 6641602578041397330052) (lf 963883583311200390) (lf 8121032745) (lf 100066161770526))) (node (node (node (lf 11342520453) (lf 14362001475) (lf 11342520453) (lf 11342520453)) (lf 4228259887) (lf 14430150867) (lf 16443547829)) (node (lf 14295474325) (lf 279253966913847318) (lf 12839352759550854397980) (lf 3350935)) (node (lf 52231030448159) (lf 17114325151) (lf 59930162274341) (lf 3342691)) (node (lf 127005338443943) (lf 1695939) (lf 1958123) (lf 12214255651)))) (node (node (node (node (lf 1409359877) (lf 2064419) (lf 1409359877) (lf 1409359877)) (lf 3837174995301750308872) (lf 15906480269) (lf 69826438291503)) (node (node (lf 113811198828687) (lf 126458065109076) (lf 113811198828687) (lf 113811198828687)) (lf 1450033) (lf 52232641372183) (lf 17114833147)) (node (lf 12282224791) (lf 549473243359494170) (lf 53332689936415) (lf 3211559)) (node (lf 319523) (lf 1728707) (lf 131407277777063) (lf 117657408552976))) (node (node (node (lf 1105927) (lf 16912810024) (lf 1105927) (lf 1105927)) (lf 876589) (lf 13893165199) (lf 1007699)) (node (node (lf 1543675923) (lf 15033262176) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 2040023) (lf 69827176415294)) (node (lf 10067542152) (lf 2072757) (lf 140202699612375) (lf 3244351)) (node (lf 88255274378863047984037892) (lf 954875284410613892) (lf 860263) (lf 117658213859356))) (node (node (node (lf 1122313) (lf 116560447045686) (lf 1122313) (lf 1122313)) (lf 3020201997) (lf 6510223377) (lf 2056371)) (node (node (lf 46731190509573) (lf 16643981419) (lf 46731190509573) (lf 46731190509573)) (lf 252230719546621972) (lf 14967070875) (lf 17249050873)) (node (lf 18143888236565) (lf 69823216607263) (lf 53332622835744) (lf 3277139)) (node (lf 30239724216359) (lf 5436383241) (lf 128108608659625) (lf 123155906297886))) (node (node (node (lf 9887797121271134789636) (lf 15301640259) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3154436111) (lf 14430134419) (lf 16712130743)) (node (lf 117110136283269) (lf 135801968320663) (lf 139103322218709) (lf 3178765)) (node (lf 122606218043535) (lf 105015642808479) (lf 486445941139210276) (lf 3244399)) (node (lf 100617059360903) (lf 1925339) (lf 7315693645) (lf 1597603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128234ec5f30d39 0x196418448f1878e 0xb2418243018602 0x23ce23584a28613) (w 0xdae1b5837504a9 0x129a47ac63f0d7d 0x193c2c548f7878e 0x77c17845858b0a)) (q (w 0x1cb40df824506b6 0x1bb437486ef0e32 0x28a2c5c0070dce 0x198c2d448f98536) (w 0xc940ad48fb8cb2 0x190417948fd82da 0x191c25148ff8d7e 0x14ec29b84009203))) (q (q (w 0x240e15e82f28a6f 0x1a7c3584905821e 0x11ac24649078ce2 0x3b407c801a9213) (w 0x45c08e801a9217 0x11ac08784a4921b 0x43c29684a2921f 0xb3c0ac491188d6)) (q (w 0x1e04391491385a2 0x19b433988ea8e47 0x1b7c37188c4922b 0xda41b98254922f) (w 0x1b6c36f88ee9233 0x24763c487549237 0x20bc48fc4c31065 0x248e2de86389243)))) (q (q (q (w 0x246c47586d911d9 0x249e1c18300924b 0xc12494c6430af9 0xb7a495c6850706) (w 0xc740a5492d861e 0x1a2c182492f89ae 0x24ce31f86ba9263 0x233412a49358942)) (q (w 0x24de0d281c30396 0x95249cc7070225 0x3f43de41c38386 0x1c1c08a493b8f6e) (w 0x24fe1588254927b 0x2506141827f05e1 0x2162496c2bd1259 0x22924a1c66d0cd2))) (q (q (w 0x22a24a2c6690ce2 0x1d6a4a3c85b01fa 0x9141f6872f0ed6 0x10ac21789349293) (w 0x10be1a883048857 0x1cc24a5c377071d 0xc12398c2450dee 0x7e4180494d8d0a)) (q (w 0xddc0c4494f86de 0x254e168830492a3 0x1c224aac6450af9 0x3dc42447098f0a) (w 0xc1a49dc93b01ea 0x98c12a49578ca2 0x2074447801a84c7 0x256e0f9830092b3))))) (q (q (q (q (w 0x1a4a1bdc37b04a9 0x8d24aec67b0daa 0x1afa4afc1a5034e 0x199418349618d2e) (w 0x1a8427149638cae 0x259e342830692cb 0x9124b4c647091d 0x184c360472f8e5e)) (q (w 0x25b60fe823692d7 0x25424b7c6510d61 0x23d425149518a7a 0x25ce156823692e3) (w 0x1f663e887d90035 0x25d609081250236 0x201c43c890d0fb9 0x1a2c183490d92ea))) (q (q (w 0x25d60d381a90ff2 0x25de09181190035 0x21c24bcc5190abd 0x22a24bdc89712ee) (w 0x25fe359897d8db6 0x152a0b5c16b0165 0x60421d84df89be 0x191c16e49818312)) (q (w 0x26161d183e09307 0x1bb24c3c69f0d91 0x1c39689898f0a 0x161c135860e9317) (w 0x9ac11c498d8b02 0x952133c60f04ce 0x139424a43498692 0xd2619b8348931f)))) (q (q (q (w 0xfb400389890ead 0x70e0e182e89313 0xb6a0e7c1cf05d1 0x14642504991857a) (w 0x54427e84e29327 0x265e15e82f0932b 0xce619c834d04a9 0x1bd21a6c1b50af9)) (q (w 0xb3406946f58dee 0x266632185788def 0x9a412a499b8916 0xb2418482e906f2) (w 0x267e1678666933b 0x85a318c6310d75 0x9524d0c5cd036a 0x1a8433349a3859e))) (q (q (w 0x13bc070848c934b 0x26a60d682de934f 0x26ae0da85d30af9 0x15824d6c46b0941) (w 0x12ac36449af88b2 0x952255c6930c9a 0xd0448c49b18d4e 0x117c2af49b3871e)) (q (w 0x26de1d5848a936b 0x1a4dcc66d0d25 0x1602376c6ef0dda 0x191c24646ef8cd6) (w 0xeac42749bb85be 0x26fe1d58864937b 0x69c10089a30609 0x270e1a886bc9383)))))) (q (q (q (q (q (w 0x271622c85d907c9 0x12424c5c98b0489 0x11641f049c78756 0x1cb639682449393) (w 0x9523abc75707d9 0xcd412a49cb865e 0xc9c0e14335868e 0xf820e1c5fb0cbe)) (q (w 0xb4a1a3c3ab0b96 0x18242c140cf819e 0x273632086be85a7 0x1a4e7c4ed0915) (w 0x612373c6e90dce 0x13bc24646e9829a 0x1b2a4e9c7cd13a3 0x17ec4d849d586e2))) (q (q (w 0x275e34f86ca9363 0x1ee24ecc46b1325 0xaf417a49db89de 0x277e1de858693bb) (w 0xc124f0c3830da5 0x146442049e38576 0x53406949e59062 0xdf436940f181e2)) (q (w 0x2e4043846293cf 0x276448d40878166 0x27a636f86929237 0x22da4f5c4ef1211) (w 0x1a4c36f88a71236 0x22dc4ec88ee9237 0x1a3c33486c9114e 0xf5c21d891b0c9a)))) (q (q (q (w 0x12fc02d839d0782 0x246e03980b48d1f 0x19f42d185a50d1d 0x276607089ea8d1f) (w 0x1a3a4f6c103027d 0x105c231468f898a 0x27a24f7c0b90166 0x5340c049f18cfa)) (q (w 0x27d607082dc93e7 0x15724fbc45907c9 0x10ec1eb49f9831a 0xcb4195866693f7) (w 0xe7425889fa865b 0x27f622c855e8963 0x4fa4ffc4590ab5 0x280e0818a0180be))) (q (q (w 0x24761f6891d0ed1 0x1a9c4f345358a6a 0x281614980a293cf 0x562503c1030949) (w 0x28260c48187022e 0x1202505c33b1395 0x12fc44c4a0d819a 0x284626388c6941f)) (q (w 0x12ac32689fb0d91 0x16c508839d0d26 0x1a3c2d285a30cfa 0x161c20c85828957) (w 0x1a3c37188c693f7 0x12ae25586db0956 0x15ea371c11f0609 0x284e16f8a118c8a))))) (q (q (q (q (w 0x272a50ac2930149 0x283433341cf839e 0x17ec1ff85f91116 0x129432185929397) (w 0xe3c1578a0a941b 0x286622e83e4942f 0x16b250dc6130d75 0x287633e85dd0ada)) (q (w 0xae250fc62504a9 0xcc412a4a2184ca 0x23b2511c38f04ca 0x23945054a258a5a) (w 0xd0412a4a27867e 0x1b3442d4a298662 0x1b32515c50f0a5a 0xe8c2c44a2d8a7a))) (q (q (w 0x28c62b48594945f 0x28ce02c805b060d 0x18d251ac43d0c5d 0x190c2cb4a378c26) (w 0x28ee2b685a89473 0x28c251ec1e50b31 0x184c2ca4a3f8c26 0x290e1d589aa9483)) (q (w 0xdb45144a458ad2 0x26f42474a47871e 0x49c4ba4a4988d6 0x21c4186885a92eb) (w 0x29361e085b09497 0x167c1814a4f8c22 0x1faa528c3710d96 0x294e45b88ef0a5a)))) (q (q (q (w 0x295612a82b5148d 0x295e0ee8103060d 0x1a452cc45d07cd 0x2976144838e94b7) (w 0x297e19d8a0b1232 0x246415780950539 0x297e19d8a0b14be 0xc0a530c3751415)) (q (w 0x28e42524a638402 0x1a141b8830294cb 0x106c20f858094cf 0x7fc4854a698112) (w 0xc444498a2710de 0x7fe19f88eb067e 0x294c45b88f711b5 0x49c08f81030402))) (q (q (w 0x282c26189ca94d7 0xcfc17f812714d6 0x176c10c4a6b8592 0x6b40ee813f00be) (w 0x26c42fb86ca8433 0x1b741c782891416 0x86419d82ff14d6 0xc4443782c905d2)) (q (w 0xcfc4754219867e 0x7fe0ff821905ff 0x227a10cc52d11e5 0x11ac4574a6b8c26) (w 0xa445134a6d913e 0xb2453341ff83fe 0x22a4188885f14df 0x29bc4304a71914a))))))) (q (q (q (q (q (q (w 0x11ac45a88b90622 0x4e40e74a6f94e2 0xc0c183836d12ee 0xdb450541cf8592) (w 0x29ce19f88b694e3 0x14b447b4a75897a 0x40c08f87db14ef 0x1a245368a710602)) (q (w 0x228c188885f039e 0x29d423588a510ea 0x73e25e84c314de 0x1292536c36d144d) (w 0x29d60818a6f878e 0x29b419f88db0602 0x282a0e7c1ff039e 0xc0c183836d1396))) (q (q (w 0x7fc16481cf0d12 0x21ba0e7c4bd0986 0x272e47581ff8622 0x29b6470831110d5) (w 0x98a53cc33f10dd 0xcfc4e542638516 0x272e37088ea8517 0x28620e7c1cf0515)) (q (w 0x73c5394a1980d2 0x29ce26381cf897a 0xba253dc5b10bcd 0x16c253ec64f0cc6) (w 0xa3c3654a7f8d0e 0x2a0e1b58a81871e 0xf9a37ac6f5000d 0x117431d4a8580d2)))) (q (q (q (w 0x19cc0ff8914950f 0x297418141ff94e6 0x192c4ea491586da 0x8644594a738c9a) (w 0x40c08f81270fce 0x2a2e1c583089513 0x289a546c205060d 0xb240e7864b122a)) (q (w 0x22da547c4c703fe 0x47c0938a5311e6 0x169c46d4a918206 0x128430886130782) (w 0xd441b78a530d82 0x2a4423585e90612 0x22dc325864f0cee 0x130c25e81cf114e))) (q (q (w 0x2a3c37086dd11de 0x73e10584c703fe 0x16620ffca71071d 0x7fa538c613078e) (w 0xa7c26388e11396 0xaa43ce4a8f839e 0x2a5619f88e49527 0x192c54541ff83fe)) (q (w 0xa4c53480b69517 0x1a2403d85e70412 0xc04184804d0caa 0xcec1c5802f03b2) (w 0x4fc545833d05d2 0x24c5134a698592 0x29a409e890b0172 0x229c1548a910f56))))) (q (q (q (q (w 0x1b8436e85631126 0x2a3c34684c303fe 0x24e0e7829f0416 0x6220e7c46b14dd) (w 0x131c14541ff812a 0xe041bd40938126 0x19dc0ea82e88517 0x158e14a830286f7)) (q (w 0xb241848291060d 0x117430986389217 0x2a2e3448a6294d3 0xba2547c6890611) (w 0x2409b426984d2 0xd441804a978016 0x18443694a9983ba 0x2a761a883029537))) (q (q (w 0xdfc18082930311 0x2a861448300953f 0x165a551c28b0611 0x2a9e1e38aa58ad2) (w 0x14ec0428a151235 0x1a1418186cd0a6e 0x14ee3428aa2810b 0x246e1b886850611)) (q (w 0x1b2a551c3c707c5 0xaa43d54aa99362 0x13402980b29557 0x2abe48c838e955b) (w 0x20824bac2eb12e9 0x131c40e4ab1867e 0x24e55880929567 0x2ac647984c31091)))) (q (q (q (w 0x40c181865f1456 0x28ae180811f0faa 0x1a1442d852d1561 0x40c08f87d51456) (w 0xdb41c782890602 0x1b841a1833304aa 0x28ae049831310aa 0x2162558c28f1361)) (q (w 0x28ae04983131456 0x2ad61a1833304a9 0xc4c51584bd1095 0x40c4794a2b8126) (w 0x1fa455cc52d156f 0xd3a55dca2b023e 0x275a1a7c247049e 0x1b2a55ecab5051e))) (q (q (w 0x24541478abf8cbe 0x14da560c371071e 0xb3c04286cd08c2 0x2b0412a89b10572) (w 0x23b41b8838f04ca 0x47c470820b1576 0x28ac44789770246 0x1b7455c88ec810b)) (q (w 0x28ac042811f0fd2 0x2b04510838e810b 0x130c452446186e2 0xe3a042ca2b010a) (w 0x23aa29bc36d1542 0x223e29b88e1156a 0x2422042ca2b010a 0x18442d8497781c2)))))) (q (q (q (q (q (w 0x2a861a886be9443 0x21651589cb0109 0x11ac3448a7511b1 0x2aee1b783009573) (w 0x22944e58ab9111d 0x21651580850986 0x28ac04284bd1169 0xc444214085898e)) (q (w 0xc34436488f90ae 0x223e44789cb8626 0x2160498085098e 0x2143fa83131565) (w 0x47c49540858126 0x21ba515c2c90127 0x1b32559c7eb021e 0x2ae64d8825506fa))) (q (q (w 0x1b3e36786530da1 0x1b463f1810f10cd 0x4da560c3ab11a1 0x23e209bc2c9059a) (w 0x14c50a48f9888a 0x28160298a04942b 0x18b2354c5fb0d51 0x17dc315462d8bee)) (q (w 0xf661ce83d88c57 0xf5a2b7c3a10add 0xe7c24043d7873a 0xefe1cd83be8903) (w 0x822103c1a7040d 0x17dc3174209834e 0x18362fa860c8c5f 0x762307c5f50c1d)))) (q (q (q (w 0x6940eb41d9834a 0x76e0d281da83af 0x26e2067c32b019d 0x694131432b8cfe) (w 0x26e62fb8a3484c7 0x7b2302c5ed0c09 0x67c0f841ed833e 0x7be0cf81ee83e3)) (q (w 0x11d2163c1a1058d 0xe4c1da4475872e 0xf3e1ca83ce876b 0x15aa310c5ef0c41) (w 0x6740df456b8be2 0x7060ce81c0837f 0x25ea097c12f129d 0x19bc169494f904a))) (q (q (w 0x1b8e33f86e285a7 0x2a9a4bdc67513bd 0x1a244e049df8b72 0x70e32681c29383) (w 0x28fa133c5f504cd 0x14a42154a358b6a 0x28fe1c68abc8857 0x2672528c68514a1)) (q (w 0x16fc534490b9216 0x162e0ce858a933b 0x1a379c6f3000d 0x1bc400346eb8dd6) (w 0x1bc63948244800f 0xb1a122c72b0489 0x1cec16347298e72 0x1cae3a983ec858f))))) (q (q (q (q (w 0xfb239cc75507d9 0x1d6c1f6473b8eb2 0xfb63ae83ec8ea7 0x15aa23ac75f08e9) (w 0x1ddc2b547558ee6 0x1d6e3b8856a8eb3 0x15aa3aec7750ad5 0x1e3434e456b8ede)) (q (w 0x1a763c5869c8ebf 0x1bc239ec7870e79 0x1e1c39546f18f0e 0x15ae3c3856a8e57) (w 0x912375c7890dd5 0x1e2439c42458f12 0x1d6e3c4875a8e73 0x1c6a37ec7850df9))) (q (q (w 0x1e14390471b8f0a 0x1d263c287488e43 0x1d523a7c7850e9d 0x1e0400347558f0a) (w 0x1cee3c0873a800f 0x1d4a379c76b0de5 0x1d143a147538ed6 0x1c463a287108e87)) (q (w 0x1cda393c7450e4d 0x222c00d47378e8a 0xfde1fb801a8e8b 0x6a1cfc39f0035) (w 0x1fec00d439b8736 0x1dbe444801a8ed7 0x6a1c8c3910035 0xe8400d439d873a)))) (q (q (q (w 0xfc61f8801a8743 0x6a1fec3fd0035 0x220400d4771905a 0x1dd643a801a8ee7) (w 0x6a3bbc8930035 0x21e400d4781912e 0x1e1e42e801a8f0b 0x6a3c4c8850035)) (q (w 0x211c00d478b90fa 0x1e6e3cd801a8f1b 0x100200dc7bb0035 0x1ffc20040198032) (w 0x3e00784008f77 0x1eea00ac0150801 0x20643a244019032 0x15be0d5856e8e8b))) (q (q (w 0x1daa067c1a9019d 0x205c3b7476b8336 0xe463fe83908edf 0x1d621d0c1ab0741) (w 0x68c3ae47598346 0x15ae0d1856a8ebb 0x1d523adc1a30eb5 0x1fc43b847558346)) (q (w 0x1dce40787728ee3 0x1dda3bac8030ee9 0x20943c047779042 0x1e1640387848f03) (w 0x1e223c3c7f90f0d 0x202c3c547899026 0x1e363fa878c8f17 0x6a3c9c7930f35)))))))) (q (q (q (q (q (q (q (w 0x2704180401b8f66 0x1eee2ec8a5a8f37 0x284a3fdc389147d 0x6d42bf47ff836a) (w 0x6d44aa82da905b 0xb0415f898a908f 0xb8c16e81b310bb 0x9a401781d890eb)) (q (w 0x644ac41d985d2 0x21e6470800f002a 0x21f609181190735 0x7ec440c6890b59) (w 0x2226137860c910b 0x222e1ae830f1209 0xc3c449c2bd05b9 0x2706145894c912f))) (q (q (w 0x1bb2509c3c710a1 0x128c25384730792 0x296e3098850947f 0xba2534c3ab11a5) (w 0x19cc1648aa78392 0x2b0e2e488d0957b 0x2b164b181f9073d 0x1e32444c8890d61)) (q (w 0x2a1a563c1230232 0x9945584a878baa 0xe3c36686cf1563 0x2b26341854706ee) (w 0xe3a565c1b505b5 0x1fee55a87fb06ea 0xabc566c36d071d 0xe8c24a4acf956a)))) (q (q (q (w 0x11bc236898895a3 0x2b4e22c83e69313 0x262a4b4c96905b9 0x1b324c5c1e103ce) (w 0xabc12a4ad58d3e 0xd743ed4ad7856a 0x184c0f2859495b3 0x144c4b04adb8ad2)) (q (w 0x113c22a83ec95bb 0x2b862ff863295bf 0x1572571c1e51461 0x11f44ca4ae58a2a) (w 0x1ea24cac6a10a82 0x2b9e40e88e115ae 0x1e6443587f915ad 0x1d4c3bc860495d3))) (q (q (w 0x2bae16282f28ef3 0x122a576c36f0609 0x144c2ae4aef89ce 0x2b52579c4e715e3) (w 0xddc3eb4af58d06 0xdc43f64af790e2 0x2b9257bcaf706de 0xddc57a4ae589ce)) (q (w 0x2bc257cc6d90a8e 0x106c0444af189d2 0x2bee0f285968837 0x2bf61ae85210d81) (w 0x252257fc64105e1 0x156c30c869909da 0x2c0656e86c10d7e 0x1e02581c1e305e9))))) (q (q (q (q (w 0x2c16474800f002a 0x164a583c6d915a9 0x1582584c5690c26 0xd5c35f4b0b88aa) (w 0x17b42f78632961b 0x2c461b886d2961f 0x1af2589c6830da5 0x1b0258ac27704f6)) (q (w 0x2c5258bc27704f6 0x2bfe13b827515fe 0x15ea58cc38315a9 0x9d417b4b1b8be2) (w 0x1242cb4b1d84ee 0x2c862b4857a963f 0xcfc591c33d0f99 0x2c7e0238b1e964b))) (q (q (w 0x2c9e47785470fd5 0x1d5a594c5690af1 0x10442bf4b2b8896 0x17bc35d4b2d8816) (w 0xcfc4714b2f8be6 0x2cce20885789663 0x1ac259ac679114d 0x17b458d4b378bfa)) (q (w 0x2ce601d839a9637 0x1dca59dc0250435 0x2cf60078019002a 0xc22339c6731669) (w 0x20845134b358d16 0x69459c4b3f867e 0x17b42f885789673 0x2d0e34c86bc9683)))) (q (q (q (w 0x1d5a0a5c14b02cd 0x1e125a2c3cf0e9e 0x22cc00c800f002a 0x1fac29088ee968f) (w 0x147428987529693 0x147428987569697 0x2bbe2368aee969b 0x2c1647480191609)) (q (w 0x1b4a495c1331255 0x10cc2314b4f887a 0x285c14c8a0a96a3 0x1b244744a1794be) (w 0xf3a52fc5f70bf6 0xf042594b538e9a 0x2d3435d4b558206 0x2d66202857896af))) (q (q (w 0xe740d489a50801 0xa541034b5b8742 0x15ba5aec5ad0b4e 0xa64316456f8bf2) (w 0x2bd657a898716bf 0x2da5b0c6130fc5 0x7ac17a4b63812a 0x2d9e1e083e096cb)) (q (w 0x157a5b4c3cb03d9 0x7cc1814b6b8a3e 0x169c25585a896db 0xf62255c67b0d66) (w 0x12c22cec59d087a 0x32c0ad44b180b2 0x2e401680888197 0x40c180402d816e)))))) (q (q (q (q (q (w 0x14dc55a415b83ba 0x1fea5b8c11f16df 0x40c5b747fb8d0a 0x1fc43fd88410432) (w 0x12f449088311076 0x20ec3708b710fa6 0x20f210cc5510fe2 0xcfc413830f098e)) (q (w 0x209a10cc2191052 0x14dc5114b6f867e 0x20fa511c6dd06e2 0x12f441842198432) (w 0x2dce28d84a296e3 0x1fea5bac5c91069 0x169410447fb8db2 0x275a5bbc05b052a))) (q (q (w 0x2a0c5144b798db2 0x143c2ad4a838682 0x18541e2859296f7 0x2dfe28d88f296fb) (w 0x15825c0c10f11e5 0x8225c1c19108be 0x28da5c2c2930d12 0x1a644a44b878b7a)) (q (w 0x1b0435f84290c36 0x63c4fe4b898942 0x2e3634c86be9717 0x2104290818d0abd) (w 0x11641b783710fa6 0x1e6c5388836971f 0x7742ea883b0686 0x6444fe4a718602)))) (q (q (q (w 0x29c608f8a709723 0x2b3c53886d91081 0x6440c687950fa6 0x29c63f8883b13fa) (w 0x143c4f28685160d 0x12e441e883114e2 0x2ad2538cb8f098a 0x1f4c5c9c1890526)) (q (w 0x2ddc5bc88410a42 0x1fc441d850f0966 0xc0418286650ab6 0x1a34264868b024e) (w 0x20bc2778b8f08b2 0x209a5c7c83314e2 0x20c4235833f134e 0x20bc5c7883d097e))) (q (q (w 0x20cc1a287b514e2 0x27e43e94a718432 0x63429089fc971f 0x29c6538883e972b) (w 0x20fa5cbca3911e1 0x2e6e4138b99867e 0x1a4a4f3c61113cd 0x269c3da4b9d8cfa)) (q (w 0x11ac41f8b9f868a 0x12fc2628831105e 0x2e64413830f107a 0x29c441482191066) (w 0x29c625f88308433 0x16a25d0c0d51401 0x23c25d1c5a70d1e 0x1cc09f4ba588d6))))) (q (q (q (q (w 0x15b43774ba781e6 0xa642b146ef8bba 0x2ea61028a1c8ac7 0x299a5d5c4410c59) (w 0x2afe1008625157e 0x2eb61988ad71365 0x19f42ee856d1745 0x19f42ee8692975f)) (q (w 0x2ece30c86ba9763 0x18641e1842b0861 0x1b3c1478a288857 0x15f25dac9b306ee) (w 0x1b6c3664bb78756 0x210429087d29773 0x123a5ddc37106de 0x16d42bd49999332))) (q (q (w 0x134c2464bbd8ad2 0x16cc4e44bbf899a 0x2eba5e0c393072a 0xa6c0c44bc38c22) (w 0x22525e2c3750d9e 0x146c4fc4bc79326 0xe542ea89c89793 0x17442be4bcb8726)) (q (w 0xe5c1ca89928ba3 0x2f3e11085a8979b 0xe641c981b50ba1 0x2f2e5e5887a8ba3) (w 0x12f45e54bd18986 0x17c2ea83e29797 0x21dc2528103027e 0x2f2c1c98397072a)))) (q (q (q (w 0xe5c439848f01aa 0x21ea5e5cbd10726 0x1e409f4bd1898e 0x2f5609884b297a7) (w 0x22425ebc3bf0b0d 0x21ec5e086930cd2 0x2f1c36d867d098e 0x12fc43b8397072a)) (q (w 0x2d7c3664bc197a2 0x19ac43f4b5f8d92 0xf842d985b90d26 0x264c44a867b08b2) (w 0x21dc1c98397072a 0x2f445e08883097e 0xe5436d8bc690ff 0x21dc5e8887f072e))) (q (q (w 0x1c411b4877897e 0x220e5e5888c90ff 0x4fa5e0c0fd027d 0x21dc4414bc780e2) (w 0x220e15e864890ef 0x183a5e5c53d0ac9 0x15b42c3427184e2 0x10d421b86ce97a3)) (q (w 0xe5c1ca84a0886f 0x2f662248564872b 0xc2a5edc0d5027d 0x7742cb4bdd8d16) (w 0x15e42728b3697bf 0x2f861b88300966f 0xba25f1c1fb060d 0x2f9e1648be58cee))))))) (q (q (q (q (q (q (w 0x19dc0e580ed05d1 0x1b2629c86c897d3 0xbd24f0c68513c1 0x3e43ba4beb9202) (w 0x3cc3ba4bed81da 0xa3c3174bef81d6 0x24fe156893e97e3 0x12925f9c6890605)) (q (w 0x1a042d34bf588d6 0x16ac34383d697ef 0x13341f64bf98b52 0x1a244cf4bfb8822) (w 0xd541ad8948933f 0x2ffe01d81d697fb 0x2df2600c56d1109 0x38c37a4b7d8b7e))) (q (q (w 0xca40ac4c0381b6 0x301648082f28653 0x9bc603c32104a9 0x47c0504c098d62) (w 0x286502830100a2 0x60a42ec85d05b9 0x182c2c443298652 0x3002605c3bb0c17)) (q (w 0x2c0c0df4c018bbe 0x1cb4379871b0222 0x13543af4c0d8e5e 0xa6c222862c981f) (w 0x2a0c32f89149823 0x2a0e34286dd1452 0x44417a804b0949 0x305607c837a9827)))) (q (q (q (w 0x165a5b6c36d16d9 0x305e0d1819f078e 0x2a9a60cc33f103d 0x2eda07fc67901fe) (w 0x2af260dc1a3033a 0x80451d4abd81f2 0x8041b683029477 0x13bc4fc4c1d8d12)) (q (w 0x24ce49984a293f3 0x29060d1819f1481 0x2e9260fc4c51001 0x13942ad4c218a32) (w 0x11d639d84749847 0x12ca612c419077d 0x1b32613c6d30cba 0xf6c2ad4c298d02))) (q (q (w 0x16a421e83d69857 0x305e2e18c16985b 0x1fcc0d0819d05b5 0xf045034c2f9832) (w 0x68407082e0940f 0x67660c87f3033a 0x207a0d0c5cf1835 0x306e0ce87b1068a)) (q (w 0x2c2a618c4970991 0x306c60f4b0b89da 0x30ce34b8648983f 0x206a51dc6891475) (w 0x24fa60bcc1f182e 0xf5c519887f059e 0x7ec2ef85a9087a 0x66c3448c010ada))))) (q (q (q (q (w 0x305c4084c35902a 0xc4c3f78497186a 0x206c617830f0fee 0x305e60c87f3183e) (w 0x30d6342837116f1 0x165452086111046 0x2ad20cfc1a3033e 0x66c36c8371157e)) (q (w 0x24ca0d1c689102a 0x40c33184a7149e 0x146434483010606 0x30dc1b68ab4986f) (w 0x20440fd81a31046 0x305c40685c9033e 0xc4c3f788150336 0xc3c3fb84c31012))) (q (q (w 0x200460c87f3185e 0x307c40d881f1836 0x68e01d83be833f 0x2012404c47f1589) (w 0x28a240fc19f0972 0x20040ce87b10a6e 0xc3c3fb8127103e 0x30643f988150336)) (q (w 0x307c40d819f100a 0xbc3b5481f985e 0xc1c11b823305a2 0x30040fd83d5095e) (w 0x8ce0cf88050d0e 0x33c0a886a90ccd 0x2fc411940cf865a 0x7ec2ef83d10b52)))) (q (q (q (w 0x2034408856d1802 0x208c2ea81a11482 0xc4c3f7881f0db2 0x200418787f70d16) (w 0x307c40d8c2f0972 0x67c4028c190fe6 0xc040f98a288343 0x1fbc40a819b06e2)) (q (w 0xc3c3fb81270626 0x12e4400819d0f62 0x206c617819f100a 0x1b9460c87f3183e) (w 0x67c40284bd0342 0x25320cdc81f183e 0x143c4fe419d86e2 0x6861cc875c833f))) (q (q (w 0x1d62119c3990ea9 0xe642b547558732 0xe661cc875a8ad7 0x2fb2138c41f04e1) (w 0x16dc552475981fa 0x16de2db8a308eb7 0x2ee23aec67d1745 0x17b45fd476b8cf6)) (q (w 0x1fbe2e08ada8f63 0x1de23f9c5b51611 0x1a0c57a47798bda 0x20063448abe8fef) (w 0x10aa402c6e1159d 0xfbc232442b8a52 0x19542d7446588ce 0xb345f444678b56)))))) (q (q (q (q (q (w 0x16be2dd8ae28b57 0x23c2400c3811001 0x1134215480d8a32 0x11360da892c8857) (w 0x204627384ed07d9 0x211a1a6c5690699 0x1cb240ac5cf0626 0x206e0cd85ef0c02)) (q (w 0xb7a40fc7550c91 0x11ac4db4823837a 0x2a9633f86929483 0x26dc2478c031021) (w 0x1a1458c4abf8336 0x764038839e958b 0x7660d28665005e 0x15a4567c3c70b25))) (q (q (w 0xf842348ad095b7 0x1b646144ae38942 0x233459e4af58d3e 0x129402385989613) (w 0x1bd40d083c90c26 0x190c21583ed0ea6 0x190c2464b198336 0x23bc51587ea967b)) (q (w 0x165a515c85910de 0x12cc59e850f1856 0x2e8e248868d0992 0x2ee600880090201) (w 0x2fa639c87690a65 0x15e25f6c89511ce 0x2fc632183a70bfe 0x2fee341847d0965)))) (q (q (q (w 0x305e08482c505e9 0x39260cc2810c41 0x306e0cd86e70e0a 0x22aa60fc2590381) (w 0x7dc45e84b913be 0x282c49f823103ba 0x1dc00688c11176 0x30a607f81c90596)) (q (w 0x22cc3d385191721 0xadc49f88e90f92 0x30be19e838f0d96 0x1e9a61cc1910ac1) (w 0x3c05b87c91722 0x15242a1817f08c6 0xe3437286d30a1e 0xcf419f800d185e))) (q (q (w 0x239448c417f952e 0x24fc14a82309877 0x5fa61ec5f71416 0x197c32c803d0772) (w 0x2a5c61d82cb187a 0xcec19f80ff0592 0x61a0bfc00d0392 0x136c26e8a0b0526)) (q (w 0x125420e850d07fe 0xe34118817f006e 0x197c32c8679185e 0x30ec1658c3d0cca) (w 0xcf407f82c9152e 0x340e4833b067e 0x1624138803c81ff 0x3fc09f403d877a))))) (q (q (q (q (w 0x12e4262803d1852 0x1dc0e48a7d067e 0x125201ec0fd0cf2 0xfc41fe839b0a1a) (w 0x16c42f2823481ff 0x30f407f805700b2 0x19640d48665059a 0xcfc33c82e914fa)) (q (w 0x27f20bfc33d065e 0x146c45c41c9831a 0x14643f642718a42 0x1faa138c2710fba) (w 0xee613887cd0392 0x1b941c7441d8d02 0x16c40e182990c4a 0x8ac2f2841d0cce))) (q (q (w 0x69419e833f0cf2 0x146c4fe41c385ca 0x22cc3f3818b05cb 0xadc49f87a70f92) (w 0x62e0d2833d065e 0x166c14e836b0771 0x70c2fc856f1416 0x14402c818b10fe)) (q (w 0xcec25c811d00ae 0x5fc0d2833d067e 0x3f401e84c50276 0x62e0c682e480a3) (w 0x70e3e687eb116e 0x19e402880ff022e 0x69419e833f0972 0xf4262813b02fe)))) (q (q (q (w 0x4740e1405181fa 0x694028847b073e 0x12e401e80fd02fe 0x4ec19e833f098a) (w 0x235c13888f680a3 0xe2449f86cb1166 0x16411885b1071a 0x30f407f811d00ae)) (q (w 0x196432f81a90cca 0x16ac0e582e914fa 0x19e4081813b00a2 0xcfc25c803d01fa) (w 0x3fa028c33d065e 0x6a4332817f978e 0x19e42d581cb05d2 0xcf419f803d01fa))) (q (q (w 0xb340bf41c380a2 0x19e417481a90cca 0xcf419f803d01fa 0xa760288bc082ff) (w 0x3f433c81d901fd 0x6443d540ff834a 0x13944d7833f164a 0x23ac5618ad283b3)) (q (w 0x11ec0ec84950746 0x17c03c807101fe 0x1440e1817f053a 0x3f433c833f067a) (w 0x1b4a01ec4c5007a 0x9c42ae40518c4a 0x14b41ae897081ff 0xcfc462417f821e))))))))) (q (q (q (q (q (q (q (q (w 0x1eba01ec03d0387 0x1e3a0ecc7910322 0x7660ec818d031e 0x1a042d885f7143d) (w 0x3c00c8792853b 0x18e2172c7a7002a 0x2eca1dcc2750502 0xddc516441d8c7e)) (q (w 0x13760fd8a6689b7 0x18cc31c825d0ef1 0xa5c1368c068adf 0x5b60c2818302da) (w 0xbcc17880470229 0x10343008948852f 0x166e0cd857d0af6 0x21fe34b85230d75))) (q (q (w 0x66c29185291291 0x173e2e783e092e3 0x157236bc6d71589 0x2c02505c55f080e) (w 0x66c43a4a1f8336 0x262e0cd898a90eb 0x1a373c19b0dcd 0x66c37540078336)) (q (w 0x26260cd89888dd7 0x1bb237ac19b0de9 0x66c37946ed8336 0x1cbe0cd872e8de7) (w 0x1cb2398c19b0e61 0x66c378472d8336 0x9160cd82448de3 0x2522516c19b147d)))) (q (q (q (w 0x66c5c449498336 0x2b0e0cd8bfc947f 0x300a42ec19b10b9 0x66c6064b018336) (w 0x131425c88b48337 0x2f0603c87a49713 0x2f1e379872503dd 0x1cba5fec73b0ec9)) (q (w 0x2340be4c038de6 0x1a345c48a0e811b 0x301e47d8306941f 0x15b40fd85df0b51) (w 0x30a622d87aa981b 0x1c72617cb0107d9 0x21c261dc1bf0de6 0x30f655286930cf6))) (q (q (w 0x1b0261fc4590c71 0x19f446e4c418a32 0x543c54c438cf6 0x31164608019001e) (w 0x1652623c6f507d9 0x25ba624c2f50c8a 0x192c358496f8cbe 0xc12625c69f13ae)) (q (w 0x31363328657024e 0xb6c16e80251875 0x2b5c04180b29877 0xf0c2504c4f80e6) (w 0x1d52629c52918a3 0x31561e383c91602 0xb6a49cc6eb1271 0x2fc60d4c578372))))) (q (q (q (q (w 0x1234225898898b3 0x316e1d283ad0ac2 0x317628b85110ead 0xc044e081f31345) (w 0x317e14586d29347 0x3c582868314bd 0x318e1d28c4698c3 0x29325f1c68917c5)) (q (w 0x7ec2d84a4d83ba 0x16040d1858298cb 0x17e42fa83f50347 0x31a61b888e898cf) (w 0x27fa635c6891819 0x13c1eb4c6d8a1e 0x2d9e1d18b6698df 0x2f3a638c1b5043d))) (q (q (w 0x8ae2fc85f70456 0x17dc2d4805b0b4d 0xf545ea4bcf8bf2 0x31ce1eb85b097ab) (w 0x228a63ac311042d 0x277a0e7c4c5039e 0x49c1834c7783ca 0x31ee5c087e698f3)) (q (w 0x153263ec1e505e1 0xfec4748a5f06ee 0xaf463e4a5f87fe 0x240e187890298fb) (w 0x48c3a24c7f90d6 0x19ec52f4c818232 0x22cc235880d11d2 0x131c25f88a3188a)))) (q (q (q (w 0xffc1fd83f5098a 0xf9c0d68a2e94bf 0x17e42fa8313043e 0x794181886a9907) (w 0x142c3584c8583ba 0x1544472866f068a 0x17d41ff83f50bf6 0x22cc63d886a990f)) (q (w 0x1a0c342850f0a7a 0x31ee2fb8b790d9e 0xaec3228c850b29 0x2d1c435868b05ba) (w 0x23a43098909112e 0x215427280e118f6 0xd1419f86b10f92 0xfec1fa85fb0cde))) (q (q (w 0x2142e085f507fe 0x228c64388c111ca 0x20ec466838911c2 0x179c2c14c7b871a) (w 0x321633a85f90bea 0x21ac53681e5042d 0x17dc2fd86cb0d0a 0x1bb45ab4c878b82)) (q (w 0x79c06b864108aa 0x85c17182db0c72 0x13fc189801d188a 0x1ac43e4885503ae) (w 0x17ec1258345067e 0x17ac1ff83fb07ea 0x20ec2e088870bea 0x2d5e30981ad0cea)))))) (q (q (q (q (q (w 0x2392644c1271669 0x6b464388e916ae 0xa7c4708c7b190a 0x20ec466858d0712) (w 0x12fc5a34b57871a 0x13fc4bb88a298f7 0x17ec2fa86b109ca 0x30fc6224c878cd6)) (q (w 0x321c1ff83fb07ea 0x321e3e486130b82 0x2d1c25d84b70a15 0xcfc3588855190e) (w 0x17ec14f88e5068a 0x17d41ff83fb07ea 0x2d5c335838d1076 0x19ec36544b7919a))) (q (q (w 0x2d5c25b88e90977 0xe242fb85fb071a 0x12ee36d84ba896f 0x6d45abcb3f10a9) (w 0x794128829f18ea 0x16ec365868510d6 0xe2425d88e11076 0x31d625b85fb0bee)) (q (w 0x31d4643c6d911c9 0x7941ae82f698eb 0x49c3f3886b14da 0x21aa645c1030242) (w 0x26ac42a8b350fde 0x322c25c88a30756 0x1a3441d85690712 0x2d1c63a88e9096e)))) (q (q (q (w 0x1fbe1fa83fb07fe 0x31ea645c1270601 0x31ee1fa83fb07fe 0x1f9a3f7c7ef11c2) (w 0xc04081811f14ee 0xe2414f821703ba 0x1fbc63a88e90b76 0x20ec18984b7036a)) (q (w 0x73a53bca9510aa 0x77451a41cf8206 0x29dc47081cf0602 0x1fbc63a88e90712) (w 0xc3410b41cf896e 0x6d40e7886b03ca 0x16ec14f8a9510aa 0x31120e7c83b096e))) (q (q (w 0x38445184ff1722 0x12de1ff83fb07ea 0x225a3f7c4ff1145 0x21ac1a287c9096e) (w 0x312c36786850a1e 0xb942fa86d916f2 0xfd41ff83fb056e 0xe2425d88e1039e)) (q (w 0x2a5442a85fb0bee 0xf1c1f044b791ca 0xb9414f899c946b 0xfd41ff83fb056e) (w 0x73e25b88e9039e 0x12de263875d1889 0x16142c0864b0455 0x2392115c5f90bea))))) (q (q (q (q (w 0x19a43584a778dbe 0x139447285f50bf6 0x228c1d5846b0916 0x323653b84c518eb) (w 0x2334647c64b0b05 0x7740d681b50b52 0x17d42fb821d043e 0x2ffc2c04c918bf2)) (q (w 0x17d41258bff8b06 0x17544704c938bf2 0x73c46b84b7192b 0xfd41fd83ff0bf2) (w 0x8846474c978bee 0xf841e084670b4e 0x17dc11583a308ba 0x73c46b85f90bea))) (q (q (w 0xffc1fd82b705ca 0x354411422187ea 0xd5439786f3027e 0x22cc4748c170222) (w 0x221c2f586870d02 0xaf417a810305e2 0x323e25c88a28457 0x169c1e083d7068e)) (q (w 0xaf417882850456 0x8940fe886b061e 0x12dc47081dd03f6 0x17dc2fc81cf11ae) (w 0x117431d86010c72 0x2c2414f82b705ca 0xfd41ff8c970442 0x76c11a422587f6)))) (q (q (q (w 0x119c5fc804f0012 0xfec2fb824b044a 0x8840e788d70bf2 0x22ca0edc2d5192e) (w 0xc14081812717ea 0x2f3c45183c1040e 0x192c32886750b4e 0x26840d688cd0b06)) (q (w 0x17d412881dd042e 0x12dc470883b0626 0xfd41fd83ff0bf2 0x1645fc42218bee) (w 0x119c02f83fb027e 0x113406a85f70bf2 0x1a24649886b1612 0x324411085a90c96))) (q (q (w 0x325c0ed883b0626 0x17dc14f84b711c2 0x17e41ff83fb07ea 0xb540e788d70712) (w 0x886239864883b7 0x2302112c20f05b5 0x1f2422c80e10fde 0x19bc35883451906)) (q (w 0x17ec14f820f11ca 0x23342d988970bea 0xc3415e82db036a 0x280c17a47ef83b6) (w 0x225c06a87ef043a 0xc340ed85b3053e 0x238441d838d057a 0x268635b86488fdf))))))) (q (q (q (q (q (q (w 0x177463d8c8d1611 0x235c1ff83fb07ea 0x35444b4a03839e 0x76c50187ee979f) (w 0x14b436988e88fdf 0x22cc3f384a70a1e 0x40c093811f0782 0x21ac34483010b62)) (q (w 0x17e42fb85fb0fde 0x1fbe0e788d70712 0x2fd62fb8b7911c9 0x254a5fcc0f3027d) (w 0x228a4a9c7451902 0xe41de813f1512 0x2334472866f0b12 0x8740d681b500be))) (q (q (w 0x17d44708313042e 0x23a441d85b30bf2 0x254c14f81dd17ea 0x235c3f785a1040a) (w 0x16861c481db039e 0x4fc544c0d505b9 0x238418982bd17eb 0x21ac1038057009a)) (q (w 0x20ec3f78a030b42 0xb7a026c1db04a2 0x4fc1f080d50aee 0xbd42d881030782) (w 0xaf42fc85f70456 0x81e187899080af 0x148c115c1090945 0x1bac39c88b308e6)))) (q (q (q (w 0x7bc2d8871f0d0e 0xf9c2e780610782 0x15c10381bd0aee 0x17ac2fb861b0c32) (w 0x117446b88870bf2 0x15e18786010bfe 0x15a2bbc68116f1 0x238411782270416)) (q (w 0x15dc47486390bc2 0xb9422e863b11ca 0x2c2414f85b3056e 0xffc0ed804d0bbe) (w 0x73c46b83fb07ea 0xf5a02bc5f70712 0xc042d881270246 0x89c02b886b0d12))) (q (q (w 0xfec2fb81db009a 0x73c46b83890bf2 0x3b407c8744809b 0x73e042821880af) (w 0x136128804d16ad 0x21520edc3ab1199 0x19c43584227952a 0xbc2117c5f50bf6)) (q (w 0x1a2463242e5939a 0xc021c4c5f90bee 0x151c36945a1823e 0x1d6c24f82f68fdf) (w 0x2d5e090813e9407 0x17dc2fd86830d91 0x31ee09983008d93 0x1d42640c6510605))))) (q (q (q (q (w 0xf1c5cb4c838dea 0xf340888a64972f 0x3236075874494cb 0x3246075811717a5) (w 0x22ca02dc05b07b1 0x252264bc4bd078e 0x6d45de4c998c2e 0x297e52f838e9937)) (q (w 0xfec1fa84b711ae 0x17dc02685f907fe 0x31d445944b794ee 0x29de53b84bf098a) (w 0x177446b804d14bd 0x297e25b8a77119a 0x29de4788643159d 0x297a63ac36f18f5))) (q (q (w 0x156a25bc4b70d22 0x252252fc4590a32 0xf6263dc6010bfe 0x1a144ea405580aa) (w 0x3c24eac5f70bf6 0x3c623d82d10252 0xf360f383cd0eb5 0x11441f3840b0ac1)) (q (w 0x32761a287c88eb7 0xbd439681e30dd9 0x235c1e08388993f 0x8be27f822e9943) (w 0xf5a651c61b0e59 0xe241808ca580b2 0x2752653c3fb03f6 0x9743194ca98dba)))) (q (q (q (w 0x1b644ea4cab8c72 0x32b61d383e093ab 0x17e42fa866f0b11 0xe261c488d6995f) (w 0x1c7a0a3c319028d 0x101c31d4cb1848a 0x32d636e86ce9967 0xe3a658ccb103dd)) (q (w 0x1a145884cb786de 0x22ca588c5f70bf6 0xeb437a4cb9897a 0xf941e388d69977) (w 0x1bd421483ec997b 0xa420584eb0d86 0xb8c24684a10c82 0x25a4086810705ba))) (q (q (w 0x17ac296846b11e6 0x1f9c65c80e1110e 0xd141a8836f0f92 0x2a5442a804d071e) (w 0x1b0e370822f1146 0x1f2465fc0e11125 0x228c361886b068a 0x2a5442a86e1045e)) (q (w 0xe22117c8c111ca 0x26b21c4c3c1192e 0x1b8465b87e70a5a 0xe2426188a3009a) (w 0xc3c43581cf11ca 0x12dc4708a9510aa 0x8be460822f1972 0xd441bb89050fcd)))))) (q (q (q (q (q (w 0xe2625b88e1061e 0x32a436e886b071e 0x23040268a9510aa 0x1b22361c22f11d2) (w 0x23a436188b30dba 0xb6a117c8c1045e 0x12dc64a46c384b2 0x23061d588468d93)) (q (w 0x286c64ac63d0b29 0x77446b8c978c26 0x146424b85a1194e 0x32844c94ca7845e) (w 0xd44650c8f512d6 0x329e1178519194e 0xc144a98ba71225 0x28402982090d12))) (q (q (w 0x47c0c481850602 0xffc1fd825106de 0x225c0b087c89227 0x146452f89fd068a) (w 0x239425b88e1045e 0x152c4898ca990d6 0x125c1ff83fb0aa2 0x2a5442a822f11d2)) (q (w 0x1b940c68c9c8a97 0x8bc2a884b713fa 0x1f9c28c804d071e 0xb265cc8e9045e) (w 0xfd41258463068a 0x8bc2a8804d07f6 0x235c34485b1142a 0xf045c588f10f4e)))) (q (q (q (w 0xd4447a88e51326 0x1f9c445886b1972 0x17e41fd85f70a96 0x238411788e90a32) (w 0x152e54a8855096e 0x21542a58ca71951 0xe1a653c8e9152a 0x329c65c83511942)) (q (w 0x146412982510a96 0x2b3a1c3c22f11d2 0x2754472454b8c7a 0xa1431c49d5870e) (w 0x2dfe0878b7e9943 0x6b40da8c851199 0x312c1a282db0a16 0xfd42fb86d90aee))) (q (q (w 0x8bc2a885f507fe 0x1bb2285c83b096e 0x142c4724c4b8222 0x89c18782bd0712) (w 0x275443584b711c2 0x1b644a5450b870e 0x2fac08788e50fce 0x117c65e4c85809a)) (q (w 0x1e463787a7053a 0x32140ee823100be 0xfec12988190496 0xe1c24b804d0bf2) (w 0xc3c16d81ad0a16 0x275443582bd045e 0x142e25b88e1044e 0x1b3a642c1eb14c9))))) (q (q (q (q (w 0x142c2878389190e 0xe1c4ea886b044e 0x17ec3f742278bee 0x1c38543878bee) (w 0xc41df4389852e 0x142e1fa813f0972 0x6b40da88cd0b12 0x17d416e82db01aa)) (q (w 0x194411388b30bf2 0x2cd418288550576 0x89c45981270d16 0x27cc3e447ef9076) (w 0xd6c12249d58fce 0x64c474871506aa 0xd442f5816f070e 0xd640b98c9e870f))) (q (q (w 0x36c1c387e706a6 0xaf444385eb01c2 0xe1e11388b3191e 0x192c34385e71925) (w 0x215425b883b070e 0x228a1c3c2271166 0xe8c24485890cea 0x116c034855b07ce)) (q (w 0x8bc2fc85f5070e 0x2a5411789fd1076 0x6cc0da81af119a 0xaf444b82db035a) (w 0x1fbc4358a9510aa 0x20ec1a884b711c2 0x29b46448854870f 0x238441d83870626)))) (q (q (q (w 0xd4411388b3096e 0x254c03b8bf4870f 0xc0418281f90576 0x22cc1a881270d16) (w 0x2a5442a8387044e 0x3845c589d493e7 0x228c3d380a30e8a 0x12e403b807900e2)) (q (w 0x8bc1fd8251027e 0x2f4c3d340a381aa 0x77403b823093ab 0x49408d82f50e8a) (w 0x6b4051804d0206 0x21ac15e889705b6 0x89c459835113e6 0x238454a8855070e))) (q (q (w 0x327447249f3896e 0x12e44518ba309de 0x15441fd80a300b6 0x1a2c0ee8c4d045e) (w 0x49c18081fb11ae 0x21ac1a882271166 0x2a5442a89f3061e 0xe1e25b88e1070e)) (q (w 0x8c427789c7126d 0x35407a813d0f92 0x8bc026825304a2 0x16ac0ed83e6827b) (w 0x1c43d3874508b6 0x8bc02f807700f2 0x16c41e089f683b7 0x77446b820f0d0e)))))))) (q (q (q (q (q (q (q (w 0xaf44cb8c7d05b6 0x22cc11785f90bee 0x12dc4708313044e 0x23342858cae84a3) (w 0xb6c06a81ad036a 0x23a447289cd05ba 0x94443587ef06e2 0xc4c1c382271166)) (q (w 0x238454a88551076 0x94443547ef896e 0x22cc41d87ef024e 0x2a5442a8387044e) (w 0x2734634830484a3 0x2e2c4ea47ef8576 0x28c46bc36f0fce 0x271a051c22f01aa))) (q (q (w 0x1f2445188cd09de 0xe407980fb0b12 0xc140fc865112a6 0x8bc2fc85f50602) (w 0xcc40448a38d16 0x285402d80b30966 0x1e9c03c823103f6 0xdbc2a787e71716)) (q (w 0xfec40c88a306e2 0x8bc2a8804d07fe 0x1dc09f48098d16 0x1a2c18081f912a6) (w 0xb840d6880911ae 0x1a2c3f7822f0146 0xa5c5c587a68147 0x1bac118870700f2)))) (q (q (q (w 0x11c05f81ad004a 0x265c17982db03ba 0x21ac18782bd112e 0x8bc02688870146) (w 0x21541c382271166 0x94425b88e1152a 0x40c0938c7e8147 0xe1c11388b30146)) (q (w 0x12dc4708a9510aa 0x9460da89908147 0x24a21c3c52111d1 0x3cc64647ef8756) (w 0xe1e1c387e69013 0x22cc2fb85fb1625 0x17de051850f044e 0xbcc375818d1279))) (q (q (w 0x2c4448983868bf7 0x239240cc50f045e 0x27d43e448a3868a 0x206443582bd1146) (w 0x238454a88550626 0x323c41d80a3096e 0x4fa40cc2271166 0x206407a81db83b6)) (q (w 0x2c4409783869077 0x21aa1c3c50f045e 0x3544048387112e 0x202605184b711c2) (w 0x192c633822d0b11 0xf041d584b3119a 0x116c23f83e507ce 0x1e403887a70e8a))))) (q (q (q (q (w 0x142c09f805f00ee 0x17d441d88551012 0x143c11388b30bf2 0x206411784830146) (w 0x2ab40c181d8845b 0x17ac09e8c5b00a6 0x28c287804d110e 0x13bc06a84911032)) (q (w 0x15c01f822f0f92 0x92c1fa80f90112 0xffc12980ed02b2 0x13640c81db045a) (w 0x168425981fb07b1 0x269c3f3846906de 0x1a2c58888e90a42 0x143c11388b307f6))) (q (q (w 0x1f2440c822f0146 0x15e0268855045a 0x38425b889711c1 0x8b43e4804d10aa) (w 0x21ac1c38056809b 0x323c40c80a3009a 0x3182026c2271166 0x46c3a2850f0716)) (q (w 0xffc1fa83fb024a 0x1f9c29088e90bee 0x89c459804d0242 0x2772026c22f0146) (w 0x1b240264057861e 0x10b42128638809b 0x12840248c588113 0x28e43b846b11e6)))) (q (q (q (w 0x1bd209ec53d0dad 0x2ccc24541db8222 0x1ca432442278762 0x1922116c5f30486) (w 0x1d9427a422f899e 0xfac27a424b8e76 0x8b62f8822c84a7 0x1ee21c3c3b10915)) (q (w 0x7c21f5c7cf1236 0xfd610d821f04ea 0x2bd21fdc04b0435 0x8f416343ff86ee) (w 0x8ec0f842c78382 0xfd460f81c1043a 0x21bc55d87ea896f 0x17ae34e86488a17))) (q (q (w 0x1bcc38f871d096d 0x307c10e45f58dd6 0xa141b245f78436 0x53e0a7818086cb) (w 0xc1c344868511b9 0x213409e885a8bf3 0x4f642187d510b2 0x123a34ec33f1581)) (q (w 0x1b5e23586c98756 0x1d5c38c8721096d 0xbb42fb47298e56 0x1c9c25b47458c92) (w 0x15ae2b587550e32 0x15ac32484cf0e51 0x1d122b5c5f5018e 0x1ca63aa871d099e)))))) (q (q (q (q (q (w 0x1d161d683c3188d 0x11ac1d683c30ad5 0x2e941ee80490816 0x15ae479846b0942) (w 0x1d1437a86f30e51 0xf1c1ee846b075a 0x1ca620580490212 0x15aa3b2c2a7147d)) (q (w 0x23cc23584a10e52 0x1ca619f88ee8ad7 0x210a3d3ca791236 0x1e9e3d3885b17c2) (w 0x23bc3f586dd1295 0x1f9e0e187c9867e 0xfaa2b5c8770ad5 0x6a451143eb867a))) (q (q (w 0x210c3db8371129a 0x1341f5884d10b6 0x12342b5848e87d7 0x214a2b5c6d708d6) (w 0x15ae2b588099662 0xc1240cc34b0f9d 0x10a4319483b86e2 0x2a644b548558846)) (q (w 0xd143db486b992e 0x2c94451c859110f 0x233610285ac9167 0x235e241868d1861) (w 0xc122b5c56b010a 0x238632986951542 0xd9c1b681a704a9 0x23960268305060e)))) (q (q (q (w 0x37c27584f3188d 0x244e00f8b3a91d3 0x24a600f8025043d 0x24de2f985f10c91) (w 0x238c49ec3c311d1 0x12840248b25067e 0x21dc23588f3017e 0x70a4a9c2d50ad6)) (q (w 0xe941f649d5810a 0xa86150872c93e7 0x8344fbc3c707e9 0x17dc2b88ac09447) (w 0x40c09f805f1446 0x11ac25080490916 0x2f9c5604a2391e6 0x17c10f81ad1566))) (q (q (w 0x5bc5118103027e 0x1c7c24582d51272 0x124379871d0dd6 0x21dc479846b0942) (w 0x1d1417789609447 0x1c741d583a50bee 0x11ac25080490de6 0x4fc02f8a6d91e6)) (q (w 0x11ac24588f30206 0x9c19f8a2311c6 0x11ac47980bf0916 0xb542b580d510ee) (w 0xb8a4a9c9d512a6 0x1a6458649d5835e 0x275458b872c9447 0x10a434b83ec952b))))) (q (q (q (q (w 0x87a54cc6c10d7e 0xd7c39681af07ba 0x2a565118a951532 0x162c3a2835512c1) (w 0x42449681b5035e 0x23cc2508049057a 0x11ac246848f0816 0xb6c1af89cc9543)) (q (w 0x31546194aad8e5a 0x11ac1d583a50e8a 0xeac2fa4af581b6 0x23a444345f5804e) (w 0xf0c1e385f50916 0x40c43b813f00be 0x214c23584a10092 0x2c3647980bf01aa))) (q (q (w 0x11ac25083dd14d9 0x2fc4298877004e 0x254c2b58b0d11e6 0x21dc49e8c5894db) (w 0x214c23584a10092 0x221a49ec8f3017e 0x29b4245893d01be 0x24f64a9846b0ad6)) (q (w 0x24b4536c1b31541 0x123c2058a949543 0x12437a86ed091a 0x24e4479846b0942) (w 0x11ac250804910ee 0xb0416e4a9591e6 0x2cbc54aca95161b 0x2c5e0d982e29623)))) (q (q (q (w 0x24dc5364b119622 0x11ac58882bd125a 0x186c3604a6d90ee 0x6bc511872d06be) (w 0x36c0718b2f0dda 0x23cc23584a10092 0x2c461ee89f686bf 0x36c07186eb0e3e)) (q (w 0x23cc23584a10092 0x21fc20884f49667 0x85c0f88591146e 0x288c556823b054e) (w 0x24e41af8b330916 0x1d9c37680e1165e 0x38c375871f1602 0x23cc23584a10092))) (q (q (w 0x7c643b8a6d01b6 0x2e321afc3ab1029 0x6bc2c5459186aa 0x164416d858b857a) (w 0x7c415e893706be 0x21dc53680e301b6 0x23cc23584a10092 0x1a3426441f1927a)) (q (w 0x162a49ec483102b 0x254c42c458b836a 0x2c5c54a4a3783e2 0x1a5c3ab4a6d91c6) (w 0x122c1f38649080e 0x17c1e18af518aa 0x1bb406a846b027e 0xb5c43b80e301b6))))))) (q (q (q (q (q (q (w 0x1244718103036a 0x11ac47984a114da 0x4fc02f89f6952b 0x36c375871f152a) (w 0x21dc53680d501c6 0x11ac25080490206 0x162c16d49f791e6 0x42455080e30b22)) (q (w 0x28dc47189f7057a 0x23cc250804903e2 0x21320f8c87708d6 0x254c0f880850626) (w 0x108c0b9855e83e3 0x2cbc27688111532 0x5cc2028a988847 0x27de592885892a7))) (q (q (w 0x7c451bc5510991 0x7c624b84830d1a 0xa8c10e82810c6d 0x1a1415d883a8c6f) (w 0x29b643488e7126e 0x181415f86370e59 0xf6c0d084cf0c92 0xf743bd83c70e8a)) (q (w 0x6bc37a86ed0de6 0x21dc23581b3036a 0x123424782e30816 0x23cc23584a10092) (w 0xf0c3954a958626 0x2a8620584f50ec2 0xf1c556c7530341 0x1d4c2f54b178786)))) (q (q (q (w 0x19222f5c3c3162e 0x2c3454a4b338342 0x23cc0818a6d0626 0x29b60f8846b0ad6) (w 0x275a54ac3450f71 0x1cb259ac68506e2 0xa8259dc2a70546 0x2a0c3e342a1854a)) (q (w 0x205c45f886911ce 0x66404642a5809a 0xf1c1ee85f49747 0x94e1f482528beb) (w 0x101c1f380691745 0xc7427a82410636 0x9063b384cf0ebe 0x9fe13e827f02f9))) (q (q (w 0x85c13c827702f9 0xd8c046431d84fe 0x13440a4408d863a 0xfd40348199011a) (w 0x90432482bf05ae 0x12841e183c718aa 0x1c0c39f8b0108d6 0x1c7c37687170e1a)) (q (w 0x38443b80e30dd6 0x6640be408d8912 0x526150827904ee 0x9fc0cc81710155) (w 0x24e4189808c82fb 0x12443b80bf01c6 0x236479846b0942 0x1cb40a4817d0439))))) (q (q (q (q (w 0x1fc32484d70d36 0x2c443a281af05ae 0xf741ed8c55074a 0x1c0449c80e108d6) (w 0x1bac38f86ed0e2e 0x21dc05f804901c6 0xa94189808d0916 0x384479846b0942)) (q (w 0x29b40f883131182 0x17d4474848a80ff 0x1c116846b0786 0x12405f88770146) (w 0x236479846b0942 0x7c404680df07d5 0x1fc479810314da 0x218c48d884c811b))) (q (q (w 0x1fc0468085118e 0x1fe0f888f30206 0x102c3a281a1045d 0x24b4246848f036a) (w 0xf1c23582bd126e 0x52610783e6811b 0xd143e7417d932e 0x19bc35785888333)) (q (w 0x38c0d9892c845b 0x8bc379808c845f 0x101c18d817c811b 0x122426784f50ebe) (w 0x8720bec0e10ece 0x66c0ef899704ee 0xf741d283ed0d36 0x11ac0d7817d0916)))) (q (q (q (w 0xaf416d83c3057a 0x9064f9848a82fb 0x24dc62a817d0c91 0x23040bec46b057a) (w 0x444046822f0dea 0x23a046c3110212 0x21dc04642778506 0x122c49b88e8811b)) (q (w 0x87c10b83dd05da 0x22fc3e4885284f3 0x26dc5a088e884ff 0x70c42642838756) (w 0xbc418d86488387 0x65c4978166854b 0x17dc05582ed0c92 0x23a424583dd07b6))) (q (q (w 0x97c11d823f011e 0x1c3438182790382 0x1bcc38e86ed0e2e 0x65c0b3408f90ee) (w 0x1a6c39682a104b6 0x77c1768649125e 0xf741d287450bee 0xa7c13f88e90916)) (q (w 0xf0c1e381a1011e 0x2342b580a3021e 0x1c340f8846b0942 0x1bcc38e86ed0e2e) (w 0x23cc08888770212 0xa0a047c07f0622 0x28c047846b0786 0x12840f8808d0ad6)))))) (q (q (q (q (q (w 0x23cc084811108d6 0x2f2a047c87700fe 0x1f9c42d87d50dba 0x24a414f810f0386) (w 0x23c013848b09ca 0x23cc250808d0ad6 0x11ac03f831103e2 0x7c01383e70892)) (q (w 0x1284046856b011e 0x11ac03f88f303e2 0x236615848a80ff 0x21a2047cb0d0e89) (w 0xaec15e86811076 0x2ae473893711aa 0x2044580808f091d 0xf0c23584e709da))) (q (q (w 0x40c43b80ab011a 0x23c447984a10092 0x1fc0f8846b0626 0x2ae00f8ad2811b) (w 0x2342b584890146 0x1282046c07f09de 0x1fc235848b1856 0xcfc42d407f811a)) (q (w 0x28e27788b2811b 0x23a0b3c08d11dd 0x14043e3408f8792 0xf243a241c1917e) (w 0x43458041f1874a 0xe940f883ed094a 0x149411fc0db08d6 0x2b143ef425b8a56)))) (q (q (q (w 0x1141fd425f90c6 0x11c020821a84f3 0x62213cc279094a 0x104465940a18142) (w 0x97c463427f8496 0x224266827e84bf 0x1a141b88b068113 0x23c08684a484ff)) (q (w 0xb740d982c10dea 0x14ac1f6846b05c6 0x1652047c40b10ee 0x191416082bf1316) (w 0xb7443381b3035e 0x1a14340861105c6 0x282141cb070d9e 0x2fb408f8421100a))) (q (q (w 0xa0c41288710fda 0x143c43b825f15ee 0x197c41d40a1809a 0x1fac342811f09b6) (w 0x284477886f118a 0x21a2047c40b011e 0x205c47388e30ff6 0x1b8446340a1809a)) (q (w 0x1b74462425f8db2 0x2efc047825f11de 0x284235848d091e 0x2c1c3428a94811f) (w 0xa8657b81990507 0x1a14176c37115a9 0xa821b1ca95063b 0x384287887704b6))))) (q (q (q (w 0x6a40d3830287d7 0xdc43428a8307f7 0x23bc43788c50f9a 0x2a143d644cf809a) (w 0x209443888c7100a 0x122c125840706c6 0xa841f5852b0a4a 0x23c07084cf04be)) (q (w 0x143c43b846b0142 0x2bdc141408f809a 0xa0e02f821c8143 0x120c3468a37011d) (w 0x23e189807f092e 0x7c4150c06307c9 0x8cc32482c10dea 0xeb42b786b50c26))) (w 0x1f7c1b1c5650892 0x1d5c1f6850f08d6 0x146429685290a46 0x7d7)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(22,62871669684270893469147278),(30,123159597981865),(38,235),(40,77078245480481981489201327),(42,126457663250575),(43,544965795038674966),(45,126457663250599),(63,4464580491881843695657),(66,15099961385),(67,67707446749697457930748040),(68,262474723942013353885711073308),(70,139654956302388),(71,311997463743273799039150628905),(73,140200014921887),(80,77078356052802297053560860),(81,53332555767860),(85,468427692124053509),(101,981886983952621719),(103,345768760463617649278324521429855204778139),(120,959367336615452819),(127,9371909846632638414880),(151,100616656642183),(155,7896021713497137275014),(158,6641395372868669702174),(163,10404369016175280226331),(164,3837283092687923503141),(165,5719867316399970477297095736967180),(167,7010605008561659625614),(173,104465885880343),(179,17046683700),(181,53198529038822694076924040),(182,4746633559128831128088861266329748),(190,20489232519885897061528067933646157041270073193680537586384900),(191,69824827285535),(197,53332152672285),(204,139654956302364),(205,9683563503006389360226722564636575695824484450308),(206,140200014921878),(207,14966071328),(208,222108194734179),(209,73753182904656193365115084),(223,10773348923201055662084),(224,1139532208941039644),(225,15033172020),(228,53332622434333),(231,15100870713),(235,810742502202318980),(236,711654512695975969),(237,123615875086332472095555588),(246,10846928735012546469894),(247,10847144907794660253702),(248,262470492369558261266127536146),(255,8191210148874180280465),(259,66524144902180),(260,1035923583082487942),(268,11274756136),(272,549493036447842323),(274,2066274054526262894601),(275,3837377684775725842509),(277,423386199232012307),(278,9335083949871347564708),(279,4464494902046164852741),(281,218259904036963),(287,17614096576441723353639437664159784981),(288,1010191111985696372254583668802),(290,1769972931565568044),(293,262472305979671133941301526556),(296,454894352381419561),(297,1567305453124837404),(301,2150170652891814121086016372858901),(303,141304223744096),(305,1053947328648847525),(307,9298226493818341236872),(308,1098977826827509908),(312,1144031963700273247),(315,9961593115210722435078),(316,31435281412775142526058503),(319,140204712902839),(321,5054876281347210813478),(325,9408893424920318804130),(331,688320656035441644330211852306),(334,631419243840446821342454792354),(336,468418346409598983),(338,29621708112329671178600486),(355,8194816467083355486296141260275716),(361,9335097462319832473764),(370,4685896367175817945126),(374,9445881522749001416887),(383,16644481144),(384,104465886920854),(388,1107989974220185750),(398,1153061709319749815),(404,549711270947250233615007760526),(405,1153058409375260853),(406,9076897086833086128283),(410,1053941830285279389),(412,1139539360263454877),(419,55531042111558),(420,1139539360733315234),(422,3837386693623106936873),(423,138550546129052),(431,544991085953720361),(433,757833223137587560180042969788345209263808223081634980083698655152860595852058665),(434,11732696745459447185438),(437,1148546560659128482),(445,1031423832416747653),(451,454914145604223053),(452,14290539747243178506192709895837499396),(456,80273342496835),(458,6308945987),(460,216060880781411),(461,887298196832829572),(462,896305396087570564),(463,950348591616016516),(464,124804368744580),(474,11953940565911115702276),(476,57179973738535),(479,116561924366468),(486,4464575992130506661895),(487,12027736550504854511622),(491,117661570228358),(492,126457663250566),(501,1569440071824844054123432397591656692051244007449375973417),(502,15053020595190753755202),(504,923326993851793540),(506,5963285945831437142463892603076614),(507,932334193106534532),(509,135252682399907),(510,986377388634980484),(511,1148557008704356511),(512,119860593524899),(525,887303695062114436),(526,69825297277007),(529,67793203891239154089839961206641909783),(533,8523538511),(535,1107986125593690175),(539,1153061706366836926),(550,4464566959640202780692),(560,9445881518896482418832),(562,15034097808),(563,1071984270166769830),(570,2150158273189152981948456065581074),(576,981902380739747986),(597,9408961004756541432034),(600,14966907031),(603,3278607011270598256519489436786753319976615940),(605,1148555360645005502),(615,1134976381772808220),(621,9445881521099733999775),(622,1148544910854865065),(623,9371954918370892693659),(645,1134998375629242398),(666,2555846082063747991168796903096350),(667,140749770711190),(669,77077654900917355112841366),(677,554003234286264407),(689,1108016912255041711),(695,272378244403847823530423582786),(699,1148557009174192318),(706,1062977070777794724),(709,1416241610797576531044503415009550893200752644),(712,69825297080375),(717,17614380564842425028692158333682303012),(718,131407277514886),(720,104465886920863),(725,125906229469331),(727,495452590638030889),(731,544996034964398118),(743,544991085618315332),(744,544991084745760809),(757,171519927227560951590257373392248553029682),(762,9500730840774808101661964586424974269088373293062),(763,5922721126019670882801484392628228),(764,6752310062980900307046),(765,1081703210230344638482805066916429080836489220),(770,1639370194458083372),(773,73752924623204367514050724),(774,130307430383788),(775,138554371571884),(784,13503584176538181550126),(789,139654017630382),(790,131407076245678),(791,139654017433774),(792,572024230200983633),(795,32644834412681078973472776),(825,16443154516),(839,1121523314164293729),(846,125356472967237),(852,1144052860663316666),(865,252230719546728493),(868,55531042127892),(871,1153061708313116862),(872,8486322015906839584791),(875,55531176370196),(881,1121500773102272671),(883,1751936540138848260),(884,8191210140077953040531),(885,1769950938648330244),(886,1787965337157812228),(887,1121526065091354820),(888,1751958533056086060),(889,1823994134176776196),(890,1842008532686258180),(891,7748447747163028619411),(894,3252489),(900,3252503),(904,3350811),(909,3252517),(912,3252519),(913,3285287),(915,3350823),(916,17047134334),(917,14352044320389790793794),(918,1783483730447679532),(919,1819512527466643500),(920,1842030525603495980),(923,3350833),(924,14499618272979467206722),(925,14794766178158820032578),(926,3187007),(929,3350847),(930,17614096576441723279861470218716069894),(932,3252549),(935,3252551),(937,14942340130748496445506),(938,224307217989731),(939,14610298737421724516418),(940,99515802632276),(941,468427692728123400),(942,9187550532977523703905),(943,1837537925454839866),(946,172881056573550247822200849275543070580777),(949,1148555360644874430),(951,80273342496875),(952,756685010740740136),(953,1026900988382969956),(954,954843394345042004),(955,138548264091780),(956,32946918338680239438708780),(960,1143994578694602878),(962,963850593599782998),(963,819735405523927094),(964,1035908187637710950),(965,1008886589873487968),(966,810728206269186100),(969,657604719426961424),(973,8634116662475879710870),(979,747680009971744820),(984,15053034108739421585474),(989,4563738641),(1004,711649014467035166),(1011,815248298033807390),(1015,468429892288667684),(1017,69825901404230),(1019,77380661434351023514378446),(1021,1148557008905363618),(1023,32644834507256671550906388),(1024,1153061707843035311),(1026,9335106467317178187921),(1028,876596),(1030,572013784035156050),(1032,123314344747336099095494722),(1034,123159665344633),(1036,1144053405720756252),(1037,14610321265866765189166),(1039,15053092659383337893938),(1041,3726494533608875917317),(1046,3984965149812410720297),(1059,3837377668281105031209),(1066,59380607868999),(1070,2150098842999179771801090436153348),(1077,6752183940747769995358),(1082,2150098842999179771801091845554182),(1083,67),(1084,1117012568181407864),(1086,887309742778802308),(1087,69826371084375),(1088,8560329705973257527462),(1089,549493036112338997),(1090,8560329705973257527465),(1091,139100300935196),(1092,77380587633871626778149068),(1093,4686017978109585170463),(1095,1116992775226073129),(1097,30790016999444),(1099,66524144902164),(1105,12080021532),(1126,74357498236005667501957255),(1131,123153423196245),(1136,9261089781600605954142),(1138,1107986125593870486),(1140,2150165700526935801809428260470790),(1144,56631157776466),(1145,51682885672982),(1146,69825297276990),(1147,56631157776406),(1148,131401304367238),(1149,1071984270166614182),(1150,66498963570875804693971084),(1151,4685896367175817945110),(1152,51682885394454),(1153,544969643463712790),(1154,3210012722792375951391),(1155,9445881522748330311893),(1156,50583374045204),(1157,4990076947966394960892562672631956),(1158,83021986971678),(1159,391859901523484703),(1160,572004987136565279),(1161,3837174991453258162181),(1162,1153056756819443887),(1163,17249017952),(1164,1053947327709200543),(1165,140200014946454),(1166,12950091770787864870978),(1167,117109263433768),(1168,92365419872296),(1169,544996034964226096),(1170,17248010360),(1171,1148518521434792086),(1173,1148536114761842847),(1174,544965795038658580),(1176,968378385771675798),(1177,572017632124526614),(1178,572017632124526662),(1179,7181320242),(1180,19949268407121976427069444),(1181,81919253839900),(1182,123159664599125),(1183,1053944579265732770),(1184,252231819058339855),(1185,16712114228),(1186,139104663568468),(1187,1143996227424780340),(1188,262470492037476332793191841836),(1189,140754602557599),(1190,1148522370866495638),(1191,1143997327339405366),(1192,1148541610709139598),(1193,555361926459572833109540019335185274494999),(1194,468429891147554852),(1195,1108020210789826710),(1196,1116972980930379896),(1197,855784546259771542),(1198,1148557009912496360),(1199,127554691555464),(1200,69825297342526),(1201,116010759012502),(1202,9335052421375286984858),(1203,1148518522240155798),(1204,382843355480367124),(1205,69825901346878),(1206,8560329678483520290951),(1207,1153060608667254963),(1208,2576128491667288936085707345477676),(1209,1044931332160143496),(1210,14429905059),(1211,414379000178581533),(1212,572010484829126688),(1213,8560320698775009263749),(1214,1157562007659987028),(1215,1157565308678602836),(1216,628941247698974383220349649038),(1217,45633491083284),(1218,108308875313222),(1219,9445881522749001547998),(1220,262468981064678267941168398340),(1222,623995532908949338447685451972),(1223,9002970490152766570589),(1224,30790016999460),(1225,572010484829143110),(1226,1139531116677685405),(1227,279253966913970214),(1228,3984965149813551693844),(1229,3984965149814021595204),(1230,69825900970001),(1231,75566866777478066511241399),(1232,4685914399718014181426),(1233,631420149206578397316054794390),(1234,76473634987712128990462130),(1235,436895898602479645),(1236,743124728398888980),(1237,454917442998018089),(1238,51682885673030),(1239,6510313504),(1240,1148555905367113890),(1241,9445786904819991306397),(1242,53332622442513),(1243,55531511914578),(1244,139654017376430),(1245,3394583746320766631956),(1246,1026919676791791668),(1247,1026920776303419446),(1248,77077654900915705845399702),(1249,105011884277870),(1250,53331011903496),(1251,55531511914516),(1252,57181114777668),(1253,1116992766971650089),(1254,69825297104947),(1255,436895898602676292),(1256,436895898602283028),(1257,9297861628023502684180),(1258,252230719211118612),(1259,9445881522749001547966),(1260,436896998315434013),(1261,6715317457704702353462),(1262,252231819259592726),(1263,56631627538470),(1264,9408965508355497320607),(1265,1107989974219931699),(1266,9371909852130196578344),(1267,9408947485158545809519),(1268,1139547611433173224),(1269,436896998315237396),(1270,9933226007),(1271,8265069183311872639112),(1272,1139547611298857191),(1273,123314344715806503187554370),(1274,382836758209249309),(1275,16911859740),(1276,436900846605951005),(1277,9003056068993060806820),(1278,6510329888),(1279,6510329948),(1280,10067542025),(1281,2454426608218827128124894301577254),(1282,113260906021007),(1283,109411541114962),(1284,67103426624814251014062222),(1285,53332622811168),(1286,4058752127208035762198),(1287,16710811732),(1288,486445941139071012),(1289,1035926876180766772),(1290,113260906135695),(1291,9445786907568770375825),(1292,57179302600721),(1293,69827176489054),(1294,1121523316177813670),(1295,21103644608692307073844409395480739884),(1296,9076838540037124833391),(1297,69825297080351),(1298,9372062948129113825311),(1299,12148129954),(1300,128654538719389),(1301,1134976378954219550),(1302,14647138180723541983236),(1303,9003074083391569952837),(1304,495453140528439334),(1305,1107994922022486151),(1306,468430991934488644),(1307,136353804877921),(1308,468430991665971238),(1309,8781695141208258961583),(1310,4058752127206894788649),(1311,21103644601263457986108502108830941228),(1312,55531511930965),(1313,454917444138868777),(1314,463926292661051433),(1315,9445786908669221552285),(1316,8412525993378942713876),(1317,9371765743541136334889),(1318,9076870067985173766183),(1319,9076838540034976899143),(1320,77380661420841874503426226),(1321,1144052858179797087),(1322,633896029137575206375218454673),(1323,1107986125592780823),(1324,57179168186376),(1325,1035926878865449012),(1326,140750240473255),(1327,69825498677335),(1328,1148546560659202210),(1329,9076838520244908998831),(1330,3837386685925653004295),(1331,140200014921894),(1332,1144039658134085701),(1333,1035944471051493460),(1335,56630687973398),(1336,136900472651816),(1337,1153061708783009975),(1338,83020040822866),(1339,495453140528382039),(1340,12215296054),(1341,614092617205154558101236809894),(1342,124806717800596),(1343,8781690634858913120422),(1344,9445881521099733713071),(1346,468418346275381265),(1347,66527701630993),(1348,81917374799922),(1349,1040435979809603759),(1350,9076838516396282527879),(1351,1040435979809628310),(1352,1144052856099364949),(1353,954842291477291049),(1354,139100435169308),(1355,963870386419851397),(1356,1010197459362776192571587182654),(1357,9408965512753543889007),(1358,1107986125593821247),(1359,999899734335545494),(1360,2150173130585465969776790174449692),(1361,468430991934390280),(1362,1153058410180968631),(1363,9002826357370692731013),(1364,633902378211985178799935684770),(1365,138548129177641),(1366,262474119626695511910847709250),(1367,9445786904820662419615),(1368,1148555909729231010),(1369,1135007172259405847),(1370,139103925813410),(1371,83019436843093),(1372,5192928282312435154891671529078943),(1373,100616455315606),(1374,1139511323186765957),(1375,17614319707706164455336192668613386246),(1376,138553766617157),(1377,2576128490155799620174094440783916),(1378,9445881522747390484639),(1379,824257697989820468),(1380,1153061706769121439),(1381,454894352247177257),(1382,140749770719407),(1383,495453140528414807),(1384,9003002017000365129797),(1385,57181114761224),(1386,9445881522749001416894),(1387,1053944579265675409),(1388,7822131125818600448055),(1389,495453140528439383),(1390,69825498669118),(1391,15053020599039849799746),(1392,495453140394049613),(1393,4949452701289053749914950640992326),(1394,436899197338517535),(1395,1116994974048518160),(1396,837769598127751184),(1397,279253966913716243),(1398,1107986125593763990),(1399,53332421550148),(1400,572010485097168925),(1401,572010485097603104),(1402,172881056431560996360063363657586268348422),(1403,105011816611870),(1404,140204712845471),(1405,3837386691973973729321),(1406,572017632325591071),(1407,571987942693019695),(1408,15089819494550180372486),(1409,2066283061725517496327),(1410,1144034165945630846),(1411,1148557009710989502),(1412,1026940575633997924),(1413,53332018831392),(1414,30789882511379),(1415,7181500496),(1417,9408965508355497582782),(1418,69827176046639),(1419,262473515126851682402793218114),(1420,172881056776399106286575917414674170265604),(1421,58830852235300),(1422,252231818991230998),(1423,468430992672219143),(1424,486445941273698340),(1425,16912916508),(1426,1482780),(1427,1135029716073299998),(1428,486445941273698372),(1429,119687567288490562035482690),(1430,468429892825489444),(1431,8523702366),(1432,1482859),(1433,14905518706793661481010),(1434,1153061709319880887),(1435,5192923331761572236401782127566916),(1436,108312969494662),(1437,1783483730447704105),(1438,54432000286740),(1439,1482926),(1440,58830852235332),(1441,69826370846779),(1442,2150187984959095415146879673450502),(1443,981902380337037398),(1444,1144052854421200991),(1445,122408425186410819356295234),(1446,119688342092277903713206338),(1447,77078245480477032680317118),(1448,123159329734855),(1449,14462706768234515324934),(1450,9076798001593969074199),(1451,118208171507848),(1452,3984965149814424215629),(1453,42041825443638678169279933591151755396),(1454,609136625549358428175966994566),(1455,77380661420849021262217422),(1456,1035914784237543454),(1457,7674638264415529607308),(1458,3800281511003225767943),(1459,109414628261968),(1460,88859848090739691953127463),(1461,436893149621911583),(1462,1107986125593895081),(1463,139099495628840),(1464,123706333118504),(1465,436896998113927190),(1466,1026913082138239016),(1467,131404995559591),(1468,1148557009711120574),(1469,122602056810576),(1470,6913015887),(1471,436896998315450399),(1472,423386199433338911),(1473,53332488200209),(1474,9113515823514512384134),(1475,572023680378134576),(1476,14295171158),(1477,53332622434321),(1478,69825297104955),(1479,50780714031842564631756829),(1480,53332622417937),(1481,626468390230060019382012338326),(1482,69825498177565),(1483,468430992404308006),(1484,12148080680),(1485,11274715176),(1486,1153058410180968679),(1487,76470756633529960311988264),(1488,10066501641),(1490,56631157776469),(1491,86321730297989),(1492,9187519006128649724039),(1493,131407076384942),(1494,9445786897123208568977),(1495,1121527164602982497),(1496,1153058410180960485),(1497,69827176415311),(1498,77380661348778228520837277),(1499,468429893161099300),(1500,954862087519248519),(1501,7047480487254344589352),(1502,59380540940324),(1503,52232909922324),(1504,1035920832222511120),(1505,1121523316177100897),(1506,9445881505701805940886),(1507,252559716987521837668862312452),(1508,436899747228540957),(1510,69825498636355),(1511,81921736892469),(1512,9003056070092773687460),(1513,92918800089233),(1514,74357461301979076927676551),(1515,604184865318429938479590047876),(1516,1153045214564941905),(1517,10067443733),(1518,7932955736241568268438),(1519,752158319288533062),(1520,140200014823574),(1521,1040432131183288470),(1522,1031423832416878740),(1523,1031424932129833108),(1524,2555846082366163931527589801771038),(1525,3468379729814993813526),(1527,954849442665644116),(1528,57181383319629),(1529,1040435979809603750),(1531,9408911461862038323398),(1532,86321730224261),(1533,9408839397120100843670),(1534,12876304794493026664514),(1535,604186074354943536044875022504),(1536,1040457421293019305),(1537,262463237744553761983627837444),(1538,3468379733113595944982),(1539,74357719601440899416244374),(1540,5192923331761572821935160869372066),(1541,73752924623204365970473093),(1542,9076870067985376010409),(1543,1837537925454880826),(1544,16040902799),(1545,3210102794784923336711),(1546,125906229543045),(1547,391843957598109715),(1548,13503584176538181550119),(1549,19949194611137382822494212),(1550,127005875388591),(1552,572013784035156053),(1553,121502545199184),(1554,130306356584580),(1555,631423777755100336306609701014),(1556,138548129570897),(1558,609136625549358436973200851078),(1559,2150158272886700134584118252052486),(1561,572011034853392434),(1562,140204713033911),(1563,69822476669742844266422359),(1564,436899746758762513),(1565,2028404385377269767271806780194822),(1566,9445854496202494558262),(1567,60480119644208),(1568,572017632325853246),(1569,136905774579814),(1570,1008926177124515936),(1571,262470492037476332790507159556),(1572,33249297426071185527193622),(1573,119989097627488584571437060),(1574,118211661512887),(1575,70729023415463032382406789),(1576,51682885648463),(1577,69824827506767),(1578,247617931981227830882779701269),(1579,454894352247177261),(1580,19949194611138482535448580),(1582,119687567288493311217205314),(1583,5172633493308538258687149508755618),(1585,2150158272886700103058918511525892),(1586,74357719596934552016576681),(1589,1071983720276615337),(1590,14966071388),(1591,117661570228361),(1592,31435797804513967284232200),(1593,609138438938087858917432672390),(1594,118209782268063),(1595,463926292795285545),(1596,1108003718115508390),(1597,269902968825080357342314709038),(1598,3800308533151081603113),(1600,1108020211259728038),(1601,1472713363241877508),(1602,468430991934283783),(1605,118210252169382),(1608,761195758737318033),(1610,554003234286264358),(1611,572014334193680422),(1612,2251609940426824538008949281472556),(1613,486445391383273513),(1616,468418345939894319),(1617,14610393324560650289196),(1618,117661570228375),(1621,60480119504941),(1622,468429891953074246),(1624,262474118076930293647676858374),(1626,1148548761964495038),(1627,140749770719391),(1629,15089819496200320204806),(1631,382836758343491613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14dc18081a71569 0x1341f5836f023e 0x2f6431943eb90ee 0x13462f685ef117e) (w 0x1d5c1f5836310c5 0x21dc23584d107da 0x14a429185190a1e 0x47c5c9830086c7)) (q (w 0x218c40587df06de 0x139420583630dc2 0x143c235848d091e 0x23c03f852d0a32) (w 0x1a644b84363809a 0xb5c10e86490546 0x9e40318047035e 0xfb40f88b01094a))) (q (q (w 0x14a4291846b1632 0x13421f5c0db01c6 0x22fc0e084d18dc2 0xe3c1b787ae8383) (w 0x1b8426444d7868a 0xfaa26bc4d70a03 0x135c54a43eb874a 0xfac2458089053e)) (q (w 0x1a341b180e10382 0x21dc23584970906 0x14b428c83130a1e 0x8720e0c08f00fe) (w 0x4fc02f80731556 0xb443bb82dd01aa 0x82434483050576 0x6240ee80530526)))) (q (q (q (w 0x294c548836f0602 0x23c35981c110de 0xc4c03f850f092e 0x1ec416086f4811f) (w 0x123c3ff82df0766 0x12920e0c1b5091a 0xb04213852b1272 0x123c16f81c10766)) (q (w 0x7060da887708d6 0x2cb42668c5d09e9 0x1bb43b383ab0916 0x38407180db1602) (w 0x6d458d82790382 0x1fc43b846b011e 0x424373408f8626 0x13d45508761094a))) (q (q (w 0x42406441c18816 0xece189889286c7 0x1d7a1f5c1090949 0x16643aa86490636) (w 0xf9411282bd132e 0x14cc2138425085a 0x161a26bc76d057a 0x97c36788d30cde)) (q (w 0x23bc65a88c48ad7 0x184416d81ad0ad6 0x31f42f3859906a2 0x159c0d0858d03ca) (w 0x135c26a864918aa 0x36c3798b010a1e 0xaf449b825b0746 0x1ae42cc425b88d6))))) (q (q (q (q (w 0x27ca26ac1e518fa 0x24dc12d85230a52 0x21dc580846b057a 0x43c0be84a484b7) (w 0x36c580846b09ae 0x79435b881e82fb 0xf8226bc2f505e6 0x101c0be84d7093e)) (q (w 0x96c24584cd09ea 0x2c043b380e10d1a 0x304c117807f0766 0x23c189846b057a) (w 0xaa40c9417d90ee 0x10142068b0b0c76 0x145c62e88110916 0x1bb4389817d0a36))) (q (q (w 0x38406d8b010dce 0x8bc03f88770766 0x11ac15e8c13126e 0x13d20bec08f0626) (w 0x11ac4db8b2d099a 0x2c043b380e1036a 0x20441c3425b90ee 0x1bb412d851718ba)) (q (w 0x6d449680db1602 0x8bc49b8c1302fa 0x21dc235808f057a 0xf92047c31300fe) (w 0x109c21284a50082 0x1a141b886cc82fb 0x96e03189c4845f 0x109c29581130949)))) (q (q (q (w 0x2c0400383ed0e16 0x36c071887708d6 0xf2403183e2870f 0x109c21283e08767) (w 0x29bc1ee84b689af 0x1bd406383dd894a 0x299c53c884289eb 0x13d22b5c7a7129e)) (q (w 0xfb438e8725075a 0x102c5df88770ea6 0x13d6235848d091e 0xa4011872307e9) (w 0x31c08989390e16 0x10b429584a50b26 0x191443b84f5084e 0xb1a216c46b091e))) (q (q (w 0x109415042c78e3a 0x9e41638753084e 0x102c21680050002 0x11ac246848f177e) (w 0xcfc42642a190ee 0xcfc050885a858f 0x23c051442d9456 0x2424042808f0386)) (q (w 0x23c03f82a10147 0x13bc26888be8543 0x143c235848d09ca 0x214c471834b0f8e) (w 0xa86150808f00fe 0x3260a081070191 0x50635a86131665 0x18c2fb80470949)))))) (q (q (q (q (q (w 0x5f43a9871d0792 0xbb4421417d8002 0x196412f833f10b6 0x2164164886e85db) (w 0x86c0ee856b05da 0x1bd400e80290046 0x143c43b85330192 0x8f403e816485db)) (q (w 0x31431e86bd06c2 0x12942c9819703c2 0xf6c22e84b70bee 0x1bd40a0856f07be) (w 0x1d4c3a087250e3a 0x14b439586ff0e2a 0x92c39c876905da 0x24dc205817d07da))) (q (q (w 0x123c5df848d10ee 0x11ac24783ad08d6 0xc240298b84818b 0xdbc08f81890a16) (w 0x3120b2c86f0fd6 0x31603f808f0542 0x4f609e833f1455 0x1fc06285290a56)) (q (w 0x2a6a051c0a3011e 0x1a7c342856f0706 0x31642d88430faa 0x13b406280a11031) (w 0x11ac24684ef0aa6 0x144428b850f10ee 0x28c28c851b1456 0x23a2050c08f00fe)))) (q (q (q (w 0x122412580d90766 0x31609187768147 0x9a40d2853b0232 0x19dc1648be706f6) (w 0x2164468886f11de 0x5f46234197809a 0xf720f0c5250a56 0x8f605f871d0e4a)) (q (w 0x11ac49c85f50949 0x210a150c02710ee 0xcfc176c85b063a 0x354287819704be) (w 0x1d4c11e82a0832f 0x11ac01383a502fa 0x364474423d90ee 0xcfc429823c8543))) (q (q (w 0x2c421c8a048613 0x15941808189071e 0xdbc08f86e1027e 0xcfc42688430faa) (w 0x11ac184848b09ca 0x148c29680d50a1e 0x236a058c1970a52 0x242c344823d1546)) (q (w 0x2f9c09f81a500be 0x21bc3f58677023e 0x2c4471885911a2 0x65c29685230a52) (w 0x70a058c04d01aa 0x23c03f80b1010a 0xe0c58340a18142 0x216c42187d50d0a))))) (q (q (q (q (w 0xcfc28c851b0a1e 0x216c36c82ec8163 0x14640588a2a832f 0x1fc05080b18a36) (w 0xb1406440a1811e 0x184451e40c983c2 0x1a0436788511426 0x1b8434f84db06ee)) (q (w 0xbcc58b89a0847b 0x1bd408482c5094a 0x8f442d852907da 0xeb40e080c90faa) (w 0x21dc426885302fa 0x123c2058bbf0a1e 0x706188846b091a 0x202412583ad0191))) (q (q (w 0x123c2058bbf0a56 0x326188846b091a 0x2684184c10915d5 0x68465d831d858a) (w 0x8c10d434b88d6 0xf7660b86f50052 0xfb41ee81e50695 0xcfc0e0434b8ea6)) (q (w 0x25441468b3e8383 0x109c25281030fce 0x1fac47188ef17d2 0x14a41a543df918a) (w 0x238c42c817d07be 0x2efc20580c90382 0x21dc235848d091e 0x7c1f340c98622)))) (q (q (q (w 0x1edc06c81f08383 0x221a1a5c853068a 0xd2c24580a309e6 0x12de43b846b10a6) (w 0x30418483530bd5 0x1294292852d03c2 0x12da0f0c027021e 0x11ac08784a5067e)) (q (w 0x12de064852b0a4a 0x11ac18883a503c1 0x13cc59241e191c6 0x21640f0848b0146) (w 0x14ac29284b711c6 0x28e064887708d6 0x1f520f0c33f10a1 0x132419f823d847a))) (q (q (w 0x143c24b8483011a 0xdae026836a896f 0x246212ac04d04a9 0x1343cd44d1809a) (w 0x13d602689b289b7 0xcd219cc04d0671 0x1344c64335809a 0x15ae0268a288a77)) (q (w 0x29522c9c04d148d 0x13413145eb809a 0xa2e026828a84c7 0x2ad22fac04d155d) (w 0x1341a4469b809a 0x1abe0268ab88693 0x3a380c04d1381 0x13456b400f809a))))))) (q (q (q (q (q (q (w 0x5602680148e1b 0x298200cc04d0031 0x13450b471d809a 0x1cfe02687fa8e47) (w 0x2ed23a0c04d1759 0x1344024769809a 0x1e9e0268c088f37 0x5b23e4c04d127d)) (q (w 0x13462f416d809a 0x1fee0268c4e8fcf 0xd2a026c04d1345 0x12dc43b833f0a46) (w 0xd2e34680c90146 0x284051868d096d 0x12de105807f011e 0x92c60d84070381))) (q (q (w 0x70643b83b30542 0xa8460b82110111 0x11241d981c107ce 0x213442986e10aca) (w 0x11ac24584e5067e 0x324188850f10ee 0x14a4291808f0142 0x1ffe105807f096e)) (q (w 0x18ec0a082c31675 0xfb4202840d0c66 0x1bb4379833f10a6 0x129405f81110dea) (w 0x11ac3ff80270696 0x23c05080c910ee 0x1fc25b85290a46 0xcfc429434b8416)))) (q (q (q (w 0xa9616182a4896f 0x1f5442d83ff10a1 0x143c047833f07ff 0x1fc1a585190a36) (w 0x145c4f947ff8416 0xf7403f834b0a22 0xc440f2887714ca 0x28f2402c20b0142)) (q (w 0x1ffc40285ef078e 0x3923ffc20b0142 0x15ba072cc171226 0x394402c1e51832) (w 0x1d4c39587830e0a 0x13bc2a984ed1012 0x23c23587ff0916 0x145c050831110ee))) (q (q (w 0x1fc1a585110a32 0x20141ee40e58416 0x1d4c0be88110f06 0x154c27688090fff) (w 0x11ac072848d091e 0x2841888877011e 0xd2c28885190a2e 0x1322072c20b00fe)) (q (w 0x154446b434b8906 0x21dc05f89389033 0x1884151863a903f 0x82c050483b8c66) (w 0x4441e484a49167 0x1b3c3128b3e9183 0xc72485c6dd06ee 0xfb43ab86f50466))))) (q (q (q (q (w 0x23bc291852902fa 0x236c3f588c51216 0x23c23588e310b2 0x82c03f850f10ee) (w 0x22cc188881901ca 0x45c3bb417d804e 0x5f61d2817c863b 0x1b741c7828f144d)) (q (w 0x5f248cc6cf1217 0x22cc03f88190146 0x7020bec20b011e 0x21dc047824b01b2) (w 0x1fc235848b099a 0x13cc4fb49298416 0x394105808f1252 0x11ac0be848b1032))) (q (q (w 0x14a41ef88589253 0x21dc047892907d2 0x122c266881901ca 0x82c03f846b02fa) (w 0x22cc40c808f0146 0x394471820b00fe 0x23a437a82408147 0x906608818882fb)) (q (w 0x1c7448c43e98d9e 0x29d409f48b38dba 0x1b9c38c85f700be 0x79460b891314ca) (w 0x35405180a10622 0x82c43b808f08d6 0x23a636e87688147 0x201248cc00f0f19)))) (q (q (q (w 0x13b43ff48058f06 0x1444246848f0aa6 0x238c18880c90a2e 0x23c03f846b0142) (w 0x28c072820b10ee 0x146406480a081cb 0x23c03f80a301ca 0x1d4c40240a18416)) (q (w 0x299c3c340a391c6 0x11ac4db80a08193 0x21bc40088da81cb 0x21623ffc33f167e) (w 0x59c36e87ff05da 0x1d5c37683cd0386 0x21dc09e852b0a4a 0x2162058c0b10a1e))) (q (q (w 0xd94501413d87fe 0x15a42d781e5054a 0xd6c4b842ed8622 0x9e416182f70362) (w 0x6c60888c1303c6 0x146c28c84ef0859 0x65c42c43658a1e 0x36406f80b0832f)) (q (w 0x2c9434e84f3091e 0x394287846b032e 0x1fc04780a10ae2 0xcfc0b240b18416) (w 0xc040d3869a82cb 0x1b8408f836f0a6e 0x213442c88430faa 0xd94058852d02ca)))))) (q (q (q (q (q (w 0x82c03f850f011e 0x2c9409e40b181ca 0x13bc408874305da 0x11ac28d85170a32) (w 0x3942878877011e 0x284058820b00fe 0x596150848e827b 0x14ac2528ac10792)) (q (w 0x13cc19f83df021e 0x15c443b846b164a 0x284058807f099a 0x221a176c0e5027a) (w 0xecc524852b0542 0x216442d823d137a 0x1fc287887705da 0x70c05080b10ae2))) (q (q (w 0x82c04780e5027a 0x123c0d882a0847b 0xcf43e684f30d3a 0x3942b8887708d6) (w 0x14a405080b10622 0x6c619f807f047a 0x305c125820f1659 0xf9c52481c10542)) (q (w 0x159422489bd0766 0x6c442688590dc2 0x15c42878877011e 0xc4407284cd09ca) (w 0x14a409e80a10162 0x1fe105807f047a 0x23e00780190f0d 0x1e22058c0190eed)))) (q (q (q (w 0x3960078019002a 0x28403f83ab1681 0xaf41878c1280ff 0xe3a09ecb010143) (w 0xab451341b18e3a 0x5448c41b18362 0x1841f241c18032 0x6945f2880e847b)) (q (w 0x206446242a18352 0x143c06a82a11166 0x125c2a8834a8543 0x1fac47487cc85db) (w 0x122a1a5c50f118a 0xd2c2958525047e 0x2164070887708d6 0x8fe52082a11032))) (q (q (w 0x5c00680130eed 0xdcc1c7423f847e 0x8fe11f88ee8543 0x3400981a70191) (w 0x2422064c0170352 0xccc3e4423f847e 0x1fd43ea894b0697 0x643b843658db2)) (q (w 0x1f241c743df801e 0xd0c199842d86d6 0x15963fa85258db2 0x317456f840d0c65) (w 0x36c05086ed0dea 0x122c013833f104e 0xddc3678611091a 0x1fc23588290fa6))))) (q (q (q (q (w 0x1b6434f822f10ee 0x16be288851b0a1e 0x3400983450035 0x25dc34ec525002e) (w 0x146c2d7833f06ca 0xd143da45af847e 0x242c41380e10e3b 0xd0c1b586cf091a)) (q (w 0x1fc23587f11066 0x38434e47438db2 0x1d0c19f848d0aca 0x8fc287846b0b5e) (w 0x1d0e07081988b5f 0x1f2456647ff811a 0x1232402c3330d36 0x8fc23585af0ffe))) (q (q (w 0x2741948188847f 0x11ac09e4329823a 0x16be2ef8bd0827b 0x2c600780150161) (w 0xfa22c7c58f03dd 0x1abc12a868106fa 0x1a041c2805086fb 0x18cc30886ce80a3)) (q (w 0xdf65e2837c870b 0xfa600b800d0fb1 0x16ba357c6dd0361 0x2e623ecc6770396) (w 0x208435748b380fe 0x235c45988e9867e 0xcc41a0842c9167 0x2162216c6dd0663)))) (q (q (q (w 0x1fc41385658aca 0x51c1b148b39166 0x123c01486ed0612 0x28415e813d05be) (w 0x51e388846b061e 0x1dda388c0c90e7d 0x242e41f87eb025e 0x123a48cc69d0f99)) (q (w 0x102c3b689299602 0x14ce2668be90a66 0x94c3b381470ec5 0x11ac05084cd0a66) (w 0x94e4058524828f 0x1fe4414842d0f71 0xd3c15889b08a67 0x1b741b8822f071e))) (q (q (w 0x14cc13f84ce869f 0x235c2a8850f00fe 0x1fe4292886e8ec7 0x20fc13f88288ecf) (w 0x9fc410834e8edb 0x143c03f876d0ece 0x22cc0ae88d705aa 0x163c324434f8ec6)) (q (w 0x1bac3af871f0b1f 0x123c07180db027a 0x12941ac83530816 0x43c482824b05ea) (w 0x133403f81470a56 0xc3c46b8551047e 0x21dc15e846b0142 0xaf44fa88b3069e)))))))) (q (q (q (q (q (q (q (w 0x51e459834f061e 0xd3e1bf837904a9 0x32da1bccc0111b9 0x13bc0cc434b8696) (w 0xdfc12f880486ff 0x210411f8871104a 0x8fe0a388ef00fe 0xb721bfc1470e51)) (q (w 0xc3c295c2bd0ffe 0x23bc11f837f10b6 0x38c40f4147828e 0x23cc081891a847f) (w 0x1fc413882906ff 0x275c220854c8e53 0xa2c026475f95aa 0x20a439f883e809b))) (q (q (w 0x5400d47638fe2 0x210a00dc00f0032 0x1abe43187f90d5e 0xe3c1588ab70099) (w 0x1fd442686dd06e2 0x1abc1bf87290d5e 0x2f14513437f8e52 0x40c08787d30a7a)) (q (w 0x20cc41388f30dba 0x1322357c07f0fe2 0x1a3424b848311d2 0x5b60a6816c8e53) (w 0x20641bf87290d5d 0xdfc3578565028e 0x1fe21bfc819028e 0x1abe0d481a712ce)))) (q (q (q (w 0x1f82394c5df0b0d 0x1ca446d48b3936e 0x19dc0e583c714fa 0x21ba394c3a31582) (w 0x7c40b240c5818a 0x596275846b0786 0x13ae5608c0111b5 0x1b7429e8bc50ad5)) (q (w 0x23a63f887d30f6a 0x133e2998711099d 0x246434e88210859 0x23cc081810f11d2) (w 0x51c03f80e1099e 0x10b646b837f1032 0x1b741b882b1071d 0x1d9c55b86af009a))) (q (q (w 0x10b444b807f0ec6 0x13646b837f028e 0x23a1bfc01507bd 0x13ac437408f802a) (w 0x10b61b3825487bf 0x59a267c4ef0f9d 0x14dc34d44eb809a 0x14cc44b88708a67)) (q (w 0x40c477825f0ffe 0x13ac46b855111e6 0x1360268825028e 0x7ba0a3c6170c71) (w 0x13ae60b830904fa 0x2fca357c07f1735 0x2a9c48546dd83f6 0x142c18181290c96))))) (q (q (q (q (w 0x21bc1b681f30592 0x4a619f8b3f0fd6 0xbd435b835b0b1d 0x1b841a5450b85e6) (w 0x364460817c8697 0x3540948b2501be 0x148c43b807f08d6 0x5f6026852d0a52)) (q (w 0xeb439483eb0de9 0x13cc1f6848f1182 0x4a419f8b251212 0x148c43b807f08d6) (w 0x5f4026852d0a52 0x29e419f890a8253 0x5041ed856e8b1f 0x1bd408482c5094a))) (q (q (w 0xfb424783ad0756 0xfc48484f30ea6 0x11ac19f87cd0eee 0x134294852310ee) (w 0x3e407680f502fa 0x3b407c858f0252 0x14b403f86af0252 0x47409f4129809a)) (q (w 0x45c0b6417d80e2 0xccc3e485f482db 0x163e37083db8686 0x1fd442687d510b2) (w 0x13428c852d0252 0xdb421641298d5e 0x1eac3948a58885b 0x4fc5e984a100be)))) (q (q (q (w 0xcfc23588f30206 0x8c2394c6af0252 0x1ddc3e481f500e2 0xcbc59f82e71042) (w 0x1ca407680f9067e 0x43c42141f58d5e 0x163c37087d50a66 0x1fd4479810310b2)) (q (w 0x7d4357812911ae 0x7d614081ee8253 0xeb4247801f07c5 0x1abe1d68c6285cf) (w 0x5b2394c72703dd 0x1041f1416d802e 0x28c2020c3c9094a 0x1d54619476383da))) (q (q (w 0x30044dc8c0c8fff 0xa7c04448198d12 0x1f8459681ad0462 0x47c3f181fb1802) (w 0xf9c1e0805f027e 0x8fc20384a514de 0x123c06a80e1070e 0x1464094846b0082)) (q (w 0x21dc02685230a5a 0x236c409834a8113 0x1fe42c7886e91d3 0x1f5c28c890b90c6) (w 0x122c026852d0112 0x28041f3408988d6 0x3540208387080e 0x1f4c08f848f0916)))))) (q (q (q (q (q (w 0x1fc23580891052 0x134291852d0252 0xf1c60088e88083 0x9f435e40898782) (w 0x166431e804703da 0x20644748613159e 0x2263598089094a 0x224560880f0695)) (q (w 0x1c7c03f846b0756 0x14a4291840b0e72 0x2a7c0208393009a 0x1f8a044c50f023e) (w 0x129453783c11802 0x1b8429981ed8206 0x1f4423583ab0fc2 0x224026852d0fd6))) (q (q (w 0x20645e040898082 0x2c6422e8b1f0f46 0x7c402f84a507ca 0x36c5ed8b0117a6) (w 0x1acc235890901aa 0x2a7c1c98129009a 0xeac1d283ad023e 0xe4c28783a507da)) (q (w 0x148c29480410112 0x11743c8434b809a 0x7c402f807907ca 0x4a448480db17b6) (w 0xd2c45981ed0726 0x148c296846b0112 0x10646b8041009a 0x1f5a044c7f90b1d)))) (q (q (q (w 0x14b428c80411216 0x186c31a4041809a 0xd2e54f869a83db 0x20fc414811f0fe2) (w 0x143c29680410fa6 0x236a020c04d00fe 0xf1c0fd87c5068a 0xf9a1c3c3510602)) (q (w 0x17c1c38a99080e 0x38c02486f5027e 0x128406a80db01c2 0x11ac4798103091e) (w 0x21dc0208129009a 0x6a45f18812870f 0x123c0708a949167 0xe1c437812908d6))) (q (q (w 0x24e437a8422870f 0x128406d80e30092 0x11ac43b88f3091e 0x108e0208129009a) (w 0x22cc299c6e10a65 0xf0408183c707be 0x10423588f30942 0x2aec1f443df870e)) (q (w 0x235a1f4c013034e 0x59454a43df87be 0x1f5c2508107021a 0x10423588f30112) (w 0xf7c43783870726 0x1a3424b84830992 0x19040bc84d88113 0x314c57a86af1532))))) (q (q (q (q (w 0x2c0406d848b074a 0x11ac24684a10092 0x23cc2508049047e 0x123443b8041009a) (w 0x226094808908d6 0x20a43f88533107d 0x1fc04488f30206 0x2c340f841798082)) (q (w 0x20ac211848909ce 0x5e441980410942 0x224094846b0432 0x254c11f438780fe) (w 0x12342ae855b1602 0x5e441983870916 0x1244158129009a 0x224479846b0942))) (q (q (w 0x1d52020c04100fe 0xd54122864918ae 0x1c7c393827d0d6e 0xf1c28582f505e6) (w 0xaf4187846b093e 0x5e620383e08113 0x42437a86af07da 0x1fc04484a505ce)) (q (w 0x10443b846b0142 0x13429485230252 0x18040dc857e8113 0xd54324872d0eaa) (w 0x92c54c869706b6 0x1b0211fc877057a 0x2b20fac99703ea 0xd5413b872d0d86)))) (q (q (q (w 0xf9c03581f506b6 0x65411f84070826 0x1c0c38b86f90e3e 0x4f437686e70dd6) (w 0xaf403f848f01c6 0x1341e38c531116 0x11ac05089ad02ca 0x4a418788f30212)) (q (w 0x1ffa056c04110ee 0xeb41d586af0dea 0x314c1e380ad02cb 0x11ac05082bd009a) (w 0x23cc08489ad10ee 0x154404480410252 0x1a3424b84830992 0x10340a086328113))) (q (q (w 0x14a41f683b1080a 0x122c02682bd0a46 0x28407186f3027a 0x22424680db10ee) (w 0x2b6094804108d6 0x12340568af51359 0x28415e80890916 0x4a4026887708d6)) (q (w 0xd4436e40418082 0x17cc56786bd11aa 0x102026c5f10bde 0x22602088531662) (w 0x7740fd859511a9 0x15e2050c5f10bde 0x235460088cb0756 0x17c42f785ed159e))))))) (q (q (q (q (q (q (w 0x2b603f80411072 0x2b3c0568a070bf1 0x28415d85ef009a 0x17cc32482bd10d2) (w 0x20e404485f108d6 0x15aa020c04100fe 0x1fe2c9804d855a 0x2262f08c2d0b59)) (q (w 0x2b4a050c9b90b51 0x26e2056c01f004e 0x6343f441298532 0x6564068850827b) (w 0x92a0fac4c71099 0x159c2d6423f8816 0x23ec09488848497 0xc1c33183010bc2))) (q (q (w 0x95c4a442778cfe 0xe1e2f08b9c85cf 0xf7e08b811d12b1 0x21e2203cb7f0fd1) (w 0x1ca440844138a86 0xbfe02082fe8847 0xbfa285c1170f0d 0x1c43bb4529898e)) (q (w 0x13bc4db453380ee 0x23142fcc33d0f9a 0x183a294c46b0a52 0x161c2c1826f0832) (w 0x72c2f1866d14fa 0x1be661285828d87 0x35426389d11189 0xa2419a87cd0d86)))) (q (q (q (w 0x16ac2998239046a 0x208446885e30396 0xcfc17f846b0a52 0xbfe12c86348513) (w 0x161c2c180391849 0x185c0f48594866b 0x16ae26388568a53 0x1daa30bc28910b1)) (q (w 0xa242d546c386ee 0x1b7c1c345ab8082 0x1ca631e859a8e07 0x14645d2870310a1) (w 0x215c30b87558cd2 0xa242d5884d0082 0x284c22c83468fff 0x1ffc42d86d5070e))) (q (q (w 0x10442b86170cd2 0xa2442785ab109a 0x1043aa88568fff 0x19a44ae475590b6) (w 0x1ffc2f187551167 0x213430b804110ae 0x122a144c2890b56 0xefc29d45ab966e)) (q (w 0x104e2a484128c2f 0x192424782d70af9 0xc7608e831c85af 0x9da3aac61108cd) (w 0xf1c3f947ff83f6 0x62460886d29197 0x31ac363830091af 0xf2462348e983f6))))) (q (q (q (q (w 0x2260fd80889213 0x142a485c02912d1 0x1b1c47d450b823a 0x24660fd8be30602) (w 0x2462497ca330739 0x1dc133493f8bc2 0x77417a42678832 0x10448b88ea92a3)) (q (w 0x2ada4aec2ed12a7 0x254c02089250a32 0x1ffc40688da92cf 0x1d1449447ff8db6) (w 0x11ac27684e71022 0x4242ad83c310ee 0x116447984a11182 0x1d16437851908d6))) (q (q (w 0x11ac49289670ffe 0x25744a982890082 0x230602088ea8fff 0x2a92044c67f0111) (w 0xc1a494c5e30cd6 0xe0c37149538232 0x178c335869292bb 0x13602684f492cf)) (q (w 0x25224bbc4c71179 0x7cc5d5498b8372 0x1934533822f14e6 0x2a9432884dd0ca2) (w 0x26360d682e089bb 0x22ea4d0c07f0f85 0x2682494c929098e 0x1f324d0c865101e)))) (q (q (q (w 0x1d1441089d900fe 0x1ffc14484c7118a 0x269c3e6407f9182 0x231441083310e8b) (w 0x1fc477846b098e 0x1fe46087ff0512 0x1d523ffc1eb1805 0x1b8446147558782)) (q (w 0x2306176804100fe 0x230a4d1cb810fd1 0x26ce49286e10a32 0x8fe247823f0919) (w 0x163c2928a250fd1 0xd143e549c1903a 0x27ce48a869a93a3 0x23044028b8110d9))) (q (q (w 0x270440e858f0fd2 0x27de020807f1186 0x101a501c81d1009 0x27dc501886d07b6) (w 0x2304020881d00fe 0x146456288ec880f 0x9fc47648c18a1e 0x146c46087e893ef)) (q (w 0x280e4dc8bae9183 0x1fe03f86df080d 0x19a4502c38712ed 0xb5c34a85aa940f) (w 0xb5e23583ab0ad2 0xb5a2d5c0e10f9d 0x6b42c34a138cd2 0x28962638862942f)))))) (q (q (q (q (q (w 0x281c33482d71252 0x219c40988049253 0x281e33483871842 0xb5e03f82d70511) (w 0x11ac16b89a71341 0x1cfa16bc07f0512 0xb5c43388dd1026 0xe1c5038c3d0bc6)) (q (w 0xa2403f89290cd2 0xf6c48787ec85af 0x178e4b3867b104a 0x203c1ed8b7f0fc1) (w 0xf1c61085e31426 0x178e16b828900fe 0xf6c3688b730fc5 0xe1c23585e31026))) (q (q (w 0xb5c175866900fe 0xf6c48787de870f 0xf1c03f84c71016 0x202a16bc2d7070e) (w 0xb5c50245e3898e 0xb5e1c3866900fe 0xa0a1c3c1b30b15 0x20ca141c13f053e)) (q (w 0x1354250458b898e 0x30842c584d5861a 0x162e16b846b078e 0x131c45e8bb11175) (w 0x243e334846b0d92 0x131c494c3450f81 0x1282487c90f01c2 0x123424784e703e2)))) (q (q (q (w 0x23cc23585190212 0x2ec43e141f18a32 0x59424549a18f8a 0xaf42358c511022) (w 0x44458080db0a32 0x14640f888f310ee 0x5962c58877121e 0x7c6251810310d5)) (q (w 0x1a4c5ce867f10cd 0x264c1e48abe8b17 0x243e1d5846b0856 0x243c4c9c3451341) (w 0x24a443b80e10cd2 0x2a12487c0e1098e 0x19a44c9445b88b6 0x22ea36bc6d713d6))) (q (q (w 0x25dc2ee84c70d92 0x11ac2c5890f0dae 0x30842c5c1650cd2 0x1f7c08f834a8daf) (w 0x202c4d6850f0a5a 0x1b5c1e38a25098e 0xdaa0b2c1650b16 0x162e366834b8686)) (q (w 0x1b5e0f2830d132d 0x1a6c1b586250d95 0xd0c1a287c50f66 0xdac540490f8d3e) (w 0xd143d989938d36 0x1d0c4d0c69f0686 0x19ec0cc474381c2 0x1f3a3a1c0e10e86))))) (q (q (q (q (w 0x11ac4638345134e 0x1a7c4c949ad898e 0x269c40549eb8686 0x131c23589a113d6) (w 0x292c44949a1935a 0x19ec33f884110e2 0xb5416b87431342 0x110456a416582ca)) (q (w 0x213a16bc69f0d96 0x17740ca47439482 0x216c42684ef0e86 0x131c1a2833f0f6e) (w 0x656334846b0d26 0x216c428880d03e9 0x11ac0ca867d067e 0x1fd44c9419582ca))) (q (q (w 0x1a7c33d8343067e 0x59636f8165032a 0x1c320cac34309b5 0x7d61b7838f0666) (w 0x1aba1fdc3fb0d35 0xa5418043938726 0x1d0e4ea88748d5f 0x11ac1a289a70f8d)) (q (w 0xa54316499382ca 0x5944c984b69343 0x12dc26388be896f 0x19a44f4416582ca) (w 0x273225bc1650b66 0x23ca4c9c2bb153a 0x176441b83db0da2 0x19f462188130a32)))) (q (q (q (w 0x5942df86df0cfe 0x16fc4bb46d1896e 0x12dc33e81650da2 0x15dc312869a82cb) (w 0x207425bc34306d6 0x1b4608884a28aef 0x1f2a479c16505d9 0x21415e834513ea)) (q (w 0x25de0208407107a 0x245407082bb05b9 0x1a241a2869b0f96 0x21440e897710da) (w 0x2160208407107a 0x230c042833f10ad 0x59402088d911e6 0x186c30c8728810b))) (q (q (w 0x1ca651186c10d7e 0x11ac24548f395ba 0x268e4d1886c92ef 0x125c24185010109) (w 0x113c2ad408582ca 0x20144e089a2889f 0x230c2ec883d07b6 0x14040b2881d05da)) (q (w 0xbb60b284970906 0x212280c5cb119d 0xc4c10c42ed85da 0x26b62eb8b749347) (w 0x8da4e0c2cf17e5 0x209a3e4c95f0f92 0x46426d495f8bae 0x175417649e9885a))))))))) (q (q (q (q (q (q (q (q (w 0x17540204085810a 0x59404288df05db 0x27ae2de8040810b 0x14da449c30d1125) (w 0x3844494a05823e 0x1fa4482886c9127 0xd4440e84d1085a 0x20f42df8406940f)) (q (w 0xe3c50c8ae6880f 0x276446181cf140e 0x281e2e3820b078e 0x215a509c0690439) (w 0xcfc3e58407140e 0x2141a18333068a 0x230a203c16511be 0x101c3708925101a))) (q (q (w 0x27ac042816508d6 0x2842d64085810a 0x5963448c068143 0x1d52203c5bb1641) (w 0x18b44eb475583ba 0xd3e1a784da901b 0x275e30385090d61 0x281e358865b17fd)) (q (w 0x252250cc38705b5 0xb5c4064a25857e 0x169c10283d6901b 0x3262514c62f0b52) (w 0x9044f04a2b8c2a 0x1202120c383023e 0x31ca068c0d109c2 0x26e04f809b0536)))) (q (q (q (w 0x2fba01bc0370835 0x14fc5fd409f81ee 0x13861648c148837 0xd32285c11f0a15) (w 0x172c5f8434d8b76 0x275e33789d68b77 0x1f9a4c4c3971311 0x21dc49c47e78d0a)) (q (w 0x290643b8c589273 0x1c421b1c2c506c5 0x1b6c26e471185d6 0x243e36c890e89bb) (w 0x2e2a4f4c01713d1 0x343fd4a478a42 0x4600883288ff7 0x28aa194c5ed18f5))) (q (q (w 0xa4c04d4a2b8bde 0x238632f88e08137 0xe1a002c00509d5 0x2c6c2cd4387861a) (w 0x28e44880a289d7 0xd8a2cdc5b915b5 0xfe4008436388e6 0x5b6075816c8023)) (q (w 0x9420d8c6d90361 0x19c6234a49861a 0xd4436b4a4b88a6 0x194c32f830a94a7) (w 0xf8452583e294ab 0x5440c243e38bb2 0x26364c9898c9497 0x15b42ee86230955))))) (q (q (q (q (w 0x264e07087b88957 0x1f0a530c0e10f89 0x95c3964a6581c2 0x29ce2eb883294db) (w 0x29d632a86630609 0x253a0aac15509c5 0x20624a7c2eb157a 0x16f44284a798532)) (q (w 0x2a060da82e294fb 0x2a0e27c850306fd 0xffa548c37105ad 0xffe28785190a36) (w 0x95254cc26f120d 0x9e449c4a9b8402 0x2a860d983f4953b 0x2e2551c0970311))) (q (q (w 0x2a9e04b8189086a 0x2abe13082590c75 0x9de0fd893f04ed 0x178404480591109) (w 0x13e428188788113 0x2ae62298632956b 0x136253cca7918d5 0x2af629184710d2e)) (q (w 0x21fc1f685ff1571 0x208c1d789549573 0x186c55c4823837a 0xb040dc86f510ba) (w 0x1d5a42ec2dd05c6 0x128c51684710b76 0x21c24aac5190856 0xb7255cc7f9096e)))) (q (q (q (w 0x198c5f94abf857e 0xf0430883510b62 0x128c253893311ea 0x1d544994acd8d12) (w 0xbd402584a68eab 0x17543194acf8222 0xf04308893495ab 0x18e249acc0118d6)) (q (w 0x40c5664ad788a6 0x5400c839a95b7 0xede1de83b70802 0xf9c1f283a71211) (w 0x6d40d7819a877b 0x178413b8aa48337 0x21dc15e819a84ef 0xfbc1f9854c8337))) (q (q (w 0x8f622e823c8a9b 0x148c484c4710945 0x1b9c38280e695d7 0x180c65140e790ee) (w 0x2cec229863b0c72 0x43451644538eae 0x11cc115410d8dda 0x157c5788b2a8457)) (q (w 0x11cc25146039416 0x265a578c0e7103e 0x25220efc35b03be 0x293c2504af589e2) (w 0x14b4527c8f50d82 0x198c1a8836f0fbe 0x2c3634483070602 0x2c4607780fb0f15)))))) (q (q (q (q (q (w 0x28fc45d83a71355 0x199c31e86970ada 0x14b447088f50d7e 0xc141a8836f0fbe) (w 0x27a423d82d104ae 0x20cc45f868910ee 0x1e82470cb0d03f6 0x17c039821d0552)) (q (w 0x284e1548a1293d3 0x23843c589e9027d 0x2c440fd883303ba 0x7ec5398b0d040a) (w 0x28b422948e1961a 0x29cc4f4c4a308e2 0x128c0fd841d1066 0x14b4511801d159a))) (q (q (w 0x47c08c87df0f16 0x231c47081030246 0x21dc26188c3117e 0x130c42648e18ce2) (w 0x231a470c8e11623 0x2b32586c1fb161a 0x40c08f87df0a5a 0x231c4d181fb161a)) (q (w 0x2c4447084c31186 0x2c36157838e91c3 0x148c35c8ad71585 0x2b5e0888b028a47) (w 0x1e2c1d1847b0929 0x17c03b845d07ce 0x2c0e5e9813f0f42 0xbcc35f849b0281)))) (q (q (q (w 0x1bcc1aa86991686 0x126e15e8ad7070e 0x8ac291c20d0a45 0x6bc24d8c170612) (w 0x2b2c44b82db004a 0x21dc5818833162f 0x175415e88bf0ce2 0x11c46194b038856)) (q (w 0x117452c8575077a 0x4fc3d088bb00be 0x22fc43b8bd30b5e 0x2b2c24d4575835a) (w 0x35c16d85751066 0x124c3e0889701ba 0x19c443b8b030a0e 0x17545e782bd117e))) (q (q (w 0xf245e344938856 0x15d611589e9094e 0x202c1ed838d0461 0x148e0d785229607) (w 0x6b42918b031241 0x77400e857505b6 0xbd43c5835b06aa 0x40c08b813b05e6)) (q (w 0x2142ea842b0926 0xaf445f88770b1a 0x2c5a249c88b0fbe 0x21dc291c5d50856) (w 0x5f441982bd117e 0x222c3ef8bcf0926 0x213446188c710c6 0x218a249c8e10986))))) (q (q (q (q (w 0x2c4426188c3061e 0x2b2a249c8e10926 0x1e2e0da85759422 0x2a0442380d515a1) (w 0x7ec2d048e18ce2 0x284621684da9243 0x217a540c4c50925 0x163c40287db1116)) (q (w 0x2c0e37080851006 0x28ba588c069043d 0x15b454387bb0bfa 0x6b40da889d0cde) (w 0x1e6c3ce8a931622 0x28be2eb889b1006 0x28bc42f82bd0a45 0x268c41788a110ee))) (q (q (w 0x214424889b1606 0x21454088a51152 0x214540889b098e 0x28be3428a908a47) (w 0x15343af84f91111 0x19c4342827f06e2 0x181c483454d8d3e 0x2a4614a880c8ebf)) (q (w 0x15242098ab50ebd 0x2e5c52b84a68827 0x295e2288cac8ebf 0x2a9c0c084df0311) (w 0x2cfc3fa44df812a 0x117c3d14b03849a 0x2c4618682188f47 0x1f7a4a8c9510b59)))) (q (q (q (w 0xd746024b178bea 0x311258cc10f0a5a 0xf8a590c4f90a06 0x305c06a861515a2) (w 0x79456b8897147a 0x29da568c3c7057a 0x9fc59a850f0c22 0x22fc43d8ad110c6)) (q (w 0x19c440584b7117a 0x181c62284790996 0x2c840e189071346 0xdf20e1c833118e) (w 0x40c08787df0a92 0xc4440582bd05ea 0x1a0445e82c703ca 0x28bc431883305ae))) (q (q (w 0x202c1a58a730386 0x231a0e1c8c70686 0x11e60e1825384a6 0x195c2cd861116f1) (w 0x19c444b80d5092a 0x195e32b849494ef 0xf1c2ed8a3909a9 0x149445444d583ca)) (q (w 0x277c140881a9473 0xafc01386ed0b36 0x15ec56582e30182 0x15a40da83cd069a) (w 0xbbc47a40c18ba2 0xd365cb88f711e2 0x58455e8adf0ab5 0x1bd4376860302be))))))) (q (q (q (q (q (q (w 0x21dc44b82db004a 0xf3615e8acf0456 0x6dc1d780670055 0xf243ab86ed0057) (w 0x58c0b084e90786 0x6de2ad8ae309e2 0x166e22884f10ac1 0x6d448385fd0ae9)) (q (w 0x22f44d180c08aeb 0x101c10685b68ba3 0x8ac1aa8a18880f 0xe1a2dbc2bd15ae) (w 0x16dc16d8ad7171a 0x16de59782bd0456 0x2de05b826d0059 0x20dc53b819f0ed9))) (q (q (w 0x2104413836b096e 0x183420c88350fe2 0x35432b419f84de 0x21941b5889716f2) (w 0x9b63388575166a 0x9b430884590c65 0x26b43c5880f11a6 0x9bc30684190bfa)) (q (w 0x2cd463b884284db 0x216c3fa84b710a2 0x184420386348aeb 0x216c25b88510aea) (w 0x67c136884f0fea 0x2d8a0cfc5fd135a 0x1e543e984078e1a 0x1a6c3da8191031a)))) (q (q (q (w 0x15d63f883450666 0x6343cb84070fa9 0xccc34d87b70322 0x9b4203c7f5068a) (w 0x107c20a819f0aea 0x27f20cfc26f0c1a 0x18d60cf826d8a32 0x1f0c0c68a050fc1)) (q (w 0x203c43283450d36 0x2f3428c878b0b6e 0x67c31a8575080e 0x9bc3068415083e) (w 0x216a0cfc9ad0bfa 0x101e469884111c2 0x16a42d3820307ad 0x1a6c41b82038bd2))) (q (q (w 0x105624b87f11436 0x2384432880f13e5 0x80c34d441f8b6e 0x105420f87f514b6) (w 0x14645e686bb0c22 0x196c32e8695080e 0x241c358896f0ca6 0x1a343388497033e)) (q (w 0xb20cfc33f135a 0x1124101c70d0132 0x26d42af84158f2a 0x169a2bac7f107de) (w 0x26401684330bd2 0x6443ca80998e1a 0x1a6c41b87b50aea 0x1fc450d83450686))))) (q (q (q (q (w 0x101a219c51907de 0x222434f865d04da 0x15d64d6867107de 0x1edc0c880990f2d) (w 0x296c1a283430d36 0x10cc2ba841f0fea 0x14645e686bb0c22 0x194c4d6868d080e)) (q (w 0x1a5432f865d0cb6 0xfbc444869f0d46 0x2660cf833f0ce2 0x1b3c2878549171d) (w 0x10520cfc3750c52 0x27942ae855b0322 0xccc1a1869b033e 0x125c3f88a830f6a))) (q (q (w 0x101e281850709ca 0x2c1406084b701c9 0x30658484010382 0x1a6c1b586290d9d) (w 0x9443fc40e58686 0x28bc072880f0fea 0xafc13984ea86d7 0x6d4565869b0c8a)) (q (w 0x234c412889510b6 0x145c28880c106d6 0x1fd220ac50f0a32 0x1c34574880f04a2) (w 0x110c0ec802d014e 0xccc517836b0a92 0x37454e40a78686 0x191c15e82c11202)))) (q (q (q (w 0x6d4565818d05c6 0x29c469885b0f9e 0x190431840a78182 0x2c240e08acb0f16) (w 0x9e40b989388183 0x27341608901004e 0x6d456582e30c8e 0x1a6a1b5c5b7108e)) (q (w 0x80e1a183330406 0x112422f87970fea 0x203c10187a2883f 0x2f34060841f06d6) (w 0x15742ad8449014e 0x140c203833f082a 0x264272850709f2 0x281434d4099935a))) (q (q (w 0x223c3fa885b0a9a 0xe3a053c219067e 0x291c3cb80c18e1a 0x1a6c2168a050faa) (w 0x223c3fa83330686 0xcfc10c89a30d1a 0x125c04c89a3014e 0xddc3e940998d1a)) (q (w 0xdae4d1878a814f 0xb6c06b82ff1875 0xaf444b8c850c22 0x27f4287876d0d9e) (w 0x16f420389070bfa 0x12dc3da8827106e 0x21041a2833f0696 0x15c441582190fe2)))))) (q (q (q (q (q (w 0xc5618a894885ff 0x1b3c1bb87d10695 0x10562eb86330c22 0x2b7c03e82430295) (w 0x1c37a86ff0e1e 0x37406b81af0dce 0xaf444b82db15ae 0x2da03ec45f08aa)) (q (w 0x1b3c608814b8e1a 0x2ae43fc87990666 0x154c22f807d15ee 0x146c28884150892) (w 0x1a7c117887702ba 0x127c62442438a1e 0x7943678611147a 0x1fd41ff81970696))) (q (q (w 0xcfc28785d70486 0x90e48385fd0c0e 0x35c37a859b07d9 0xaf444b8ad701ba) (w 0x21c21ffc89511ce 0x1a6c42d83ff140a 0x90c4128271067e 0x90e2888517092e)) (q (w 0x2b5c0f28c1701cd 0x1a043e243ff857a 0xffa20ac345121e 0xffe0f288971226) (w 0x2a5220fc33f110d 0x1a7c117841507fe 0x90c0cc841f010a 0x8be2eb89fd0a1e)))) (q (q (q (w 0xcfc064873f111d 0x90e4d1831102ce 0x26417f868d045e 0xffe1ff8414845f) (w 0x1584042887700fa 0x175c2ae851b0a22 0x1fe4072808e80fb 0x3940e0408f84fe)) (q (w 0x1f420ac33f0fea 0x1f62ae850f011e 0x1eb419980970295 0x1f44128271160a) (w 0x15742b0844908be 0x110459a407d892e 0xcfc20a888f0382 0x140c03e89a302ce))) (q (q (w 0x8bc272850709f2 0x1f604c868d05fe 0x181c0cf8463016d 0x101c44b890702c2) (w 0x1c4438680951052 0x6440c687950fa6 0xcfc34d87b5104e 0x1fc442083450666)) (q (w 0x27fa05bc07d0132 0xffa0a5c89702c2 0x294c367419f810a 0x18ec308827b0c42) (w 0x145c2ab87830c66 0x35c0a586f30a1e 0x6cc56b889710ee 0x8be2eb82bd05b6))))) (q (q (q (q (w 0xffa17fc22b01cd 0x17f42eb8085045e 0x124250422f920e 0x9ec323890110ea) (w 0x18ec16e89d50bde 0xe542ac81610c66 0x241c2fe89ff07ff 0x101c3888a94880f)) (q (w 0x155c57b8384880f 0x17f4203850f0a36 0x8be2eb822f120e 0x254016843708c5) (w 0x1f541a5869b0e1a 0xccc19f87f50f2e 0x63448386071532 0x8bc20f815d0322))) (q (q (w 0x1fb438685f4805b 0x1f3c0c8818d0f5a 0x20941a283330686 0xe84116402d805a) (w 0x5400783b70032 0x61a116c50309f2 0x5643c98377012e 0x5c00680130fa2)) (q (w 0x11642ad850f01ca 0x6440c681ad045a 0x175c15e819f05b6 0xccc27c850709ca) (w 0x1394636808e812f 0x26404b850309f2 0x7042a487d4811f 0x107c0c6833f082a)))) (q (q (q (w 0x23e28184f9011e 0x80c1b984351411 0x6343d687ed012a 0x2c14199869b0322) (w 0x140c04788250f9e 0x264016850709f2 0x2dc12180b700fa 0xabc150402d8d1a)) (q (w 0x6343ca87d300fb 0xd143da826d0322 0x30da047c7f10d36 0x10b458640978402) (w 0x6340ec8a95016f 0x1a6c1a1834502de 0x76405b87d681cb 0x1de43208bb2816f))) (q (q (w 0xffc27489d505ba 0x2f3428c84f102c2 0x281454a8a5f02b3 0x1a6c1a18345016e) (w 0x47c55d40b781ca 0x1fe40c687d1030f 0x175c05b81a70f66 0xd1428c8bcd0b6e)) (q (w 0x1e5c03e87d4816f 0x1fd40c8818d0d36 0x23c2b880b7083e 0x264016826d067e) (w 0x1a6c586879680fb 0x107c3fa842d0322 0x9b403e89a3111e 0x23c3468343067e)))))))) (q (q (q (q (q (q (w 0x18fc0f8402d805a 0x18fc478407d9436 0x2f342db408f9436 0x174442640998a32) (w 0x20cc405833f096e 0x67e07e8494816f 0xb453980b71175 0x2de01688c70386)) (q (w 0x10b450d8a8b1179 0xafc300886312e2 0x103415d8641057a 0x21ec4238acb0f16) (w 0x70e139880b117e 0x2e1c2fe85e7140d 0x80e34686710b1a 0x14b44b583511619))) (q (q (w 0xa7c15487a1162e 0x2a0445e8203045b 0x268c0e188bb0d66 0x202c34d833f109a) (w 0x20cc53980b70686 0x79c37a4203805a 0x275410b80d701ba 0x10241f68779035e)) (q (w 0x184c5c3887f0c72 0x108454088bd045a 0x268c0e182031642 0xcfc34d87c1109a) (w 0x22fc43d83450686 0xb453988331016 0xf32016c0b70d66 0x279442080b79072)))) (q (q (q (w 0x127449941c3892e 0x7c630987f303e2 0x25e1c580970d35 0xb741b7811f13c5) (w 0x157c0c681610fa6 0x20dc34484590ab6 0x20d40e1882903e2 0x1b6424b89e51082)) (q (w 0x2dbc2a8802d135a 0x41c08641c38e3a 0x308c0db4107945a 0x6de5fe84f6821b) (w 0x27fc101c16105c5 0x25c421422d836a 0x8ac19f822f90a2 0xb43388b03021a))) (q (q (w 0x232c59788770aa2 0x8ac01586f4821b 0x1fd43c6803f045e 0x43407e80fb01de) (w 0x2cbc465842b07da 0x13c443b89ad02ce 0x156c0b0816309d2 0x8b42a8802d0db2)) (q (w 0xae22c81c313fa 0x77464b80971191 0x203c1b7811f0602 0x213a086c6d911a6) (w 0x4344328099067e 0xac3f086d911a6 0x154401689fd031a 0x2892015c9ad0386))))) (q (q (q (q (w 0x1e2c56582730c02 0x20940da8b1b0d36 0x144428b88770db2 0x1b64046410d8a32) (w 0x17fc1b541638a32 0x58c2a8802d021a 0xb401589ad0386 0x1b64469410d8aa2)) (q (w 0xb40158519021a 0x25c3e2402b8aa2 0x2643dc81f1021b 0x107c3d986d90f9e) (w 0xebc5694099868a 0x264016422d80ce 0xac4d681c30aa2 0x70e1a287c28133))) (q (q (w 0x1464121c6d90331 0xb401581c30132 0x8ac0ed402b8aa2 0x24045674099872a) (w 0x8ac1ca86f50132 0x1154278855a8133 0x9b659788e683b7 0x27f2139c4730949)) (q (w 0xb424b86d913ca 0x19c1da42a18aa2 0xafe22c89c507c2 0x20ec310823b0ef1) (w 0x1d1c3be82bf078e 0x15bc2f7872b0e72 0x15c428c823b88b2 0x145c43b8511010a)))) (q (q (q (w 0x1b64473436b93fa 0x8ee43b823a870b 0xa86150836b0055 0x282c28c859b0485) (w 0x17542a8802d0542 0x210405b8b6e8543 0x154401686d913ca 0x25c41440b7892e)) (q (w 0x23c41b87f1016e 0xb436c89e51082 0x25e38e84970aa2 0x2b8c32382dd128d) (w 0x58411d83c30942 0x156c27281db09d2 0x19c4042819908b2 0xa9c56140b78ae2))) (q (q (w 0x2b4c014821f07ea 0x11cc47a86f500ce 0x1d4c39283ed011e 0x87c177876486d7) (w 0x19c569802907ba 0xdac25183ed0132 0x1fd411743b78856 0x56409f80fd045f)) (q (w 0xc1da8ad300be 0x128c08183b70226 0x1c2c15f83c906d6 0x13a4395873b0e8e) (w 0x21dc04281db031a 0x11642ad86d904da 0x64a001c08f0856 0x27a43768a230e2e)))))) (q (q (q (q (q (w 0x1eec1f08067093a 0x6dc20583b315a6 0x116443b847108e6 0x19c153821c82b3) (w 0x64a15fc6eb048a 0xd5415f87151426 0x5cc43b822b05de 0xd8418b8648857f)) (q (w 0x1c5438983990e7a 0x179a18bc1730326 0x6b42c485850ada 0x18ec10f83a30bfa) (w 0xd861548069150a 0x114a1b5c2bf05c9 0x4fa1d9ca23020e 0xecc40f82e31276))) (q (q (w 0x84402f806706d6 0x18ec569861b0426 0x6dc208840b0c66 0x40c25083c910ee) (w 0x156c21581590946 0x21436c826d08b2 0xa1415f831686d7 0xdac34b8add10fe)) (q (w 0x128425183c906c2 0x10ac047800302b2 0x9b422c855b016e 0x15c43468671010a) (w 0x1b6404b82a10056 0x20ea001c551005a 0x18ec3be82110b2e 0x19c031840d0dd6)))) (q (q (q (w 0x11cc24c89c507c2 0x2de28b85190c86 0x5141b180d70119 0xa9c3be82450dd6) (w 0xea431d883b0c6e 0x51643b8ad3081a 0x23415e822505e9 0x47c0ca408d828a)) (q (w 0xf24046887115ee 0x23653784a511ba 0xc6416d80e902d1 0x1c1459d82c305e2) (w 0x21dc08486e70dda 0x31c16f40e98c76 0x3a40b3881f1272 0x103431d82130422))) (q (q (w 0xf840338063081e 0x146c046849f138a 0x8ec05b849704e2 0x15c428c85170a22) (w 0xe140cc8877010a 0xc28c85570aaa 0xac2a8802d0db2 0x952001c0970542)) (q (w 0x17f4304863313ce 0xae34f80510d02 0x27f2001c5d50005 0x268c2a8802d02c6) (w 0xd0c1a740518006 0x6343ea808d823e 0x14420f80978fea 0x223c0b1808f03c2))))) (w 0xb436c81670d1a 0xc10c89a30aa2 0x3867e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,9335011860384760733783),(2,88859811269310238687559699),(3,1805979735667294212),(7,119860593524869),(8,999912927401312391),(10,119860593524871),(12,119860593524883),(13,981897982155915292),(21,42374274402127319858387777785399410768),(22,77380587516760990008942679),(27,108313439338637),(30,123159597981865),(32,66527433515093),(38,1153014424212332701),(42,126457663250575),(43,544965795038674966),(45,126457663250599),(62,6752080345311889571927),(63,9482387620504831451221),(66,16979255381),(67,67707446749697457930748040),(68,75264155684703895750516887),(70,1139537711599992991),(71,69825901346903),(73,140200014921887),(75,626467482096804196174222598173),(76,15089860038491900403716),(77,74357461319992923332534415),(79,86321663098964),(80,76775866388575340004229286),(81,343025563306857797587493411101421758390311),(83,1148522919614545950),(85,468427692124053509),(86,57181114376197),(88,138553096519884),(96,1153025970695061649),(98,1134990129024237622),(100,17114095670),(101,981886983952621719),(103,345768760463617649278324521429855204778139),(104,117661972979867),(114,77380587237474033786429471),(115,3099179116718851145732),(120,959367336615452819),(127,9371909846632638414880),(131,14647138180723542056964),(134,42706581267355167919751797792395943964),(148,139654017376447),(151,100616656642183),(155,7896021713497137275014),(158,9150296695278269636637),(160,122106193754026809466961970),(163,468430991464464431),(164,3837283092687923503141),(165,36573585135061437287505949),(167,7010605008561659625614),(170,75566055071195379099197599),(173,104465885880343),(178,8781695141205171814550),(181,53198529038822694076924040),(182,999920074226901139),(188,468425493705179204),(190,92919404068999),(191,69824827285535),(195,12282282143),(197,53332152672285),(203,999898081778909236),(204,139654956302364),(205,144294180105450492389471091393669242175492),(206,140200014921878),(207,9003002017000365523125),(208,222108194734179),(209,73753182904656193365115084),(216,1148557005348479138),(219,262471399174598936929398964252),(223,10773348923201055662084),(224,981897982156111924),(225,139103522553884),(228,53332622434333),(231,15100870713),(235,810742502202318980),(236,711654512695975969),(237,53332622811165),(239,4685725226541485776937),(240,139103656788020),(246,572016533283668015),(247,10847144907794660253702),(248,55313042188794999843045463),(250,9445872477061202043025),(255,8191210148874180280465),(257,3431346628428583673885),(259,66524144902180),(260,1035923583082487942),(268,11274756136),(272,549493036447842323),(275,3837377684775725842509),(277,51682885427219),(278,468429893093629957),(279,5213205720204705516447071769903156),(281,218259904036963),(286,57179302404103),(287,2150173129678587115110931150110740),(288,9408965503957450809503),(289,141304223744028),(290,1769972931565568044),(293,9076843046385531273315),(296,454894352381419561),(297,1139533862369476704),(298,102266259734690),(301,53331011903495),(303,141304223744096),(305,105015844151461),(307,9298226493817871474821),(308,1098977826827509908),(310,17046528094),(312,1144031963700273247),(313,47833453608979),(315,9187577554022310420630),(316,31435281412775142526058503),(319,140204712902839),(321,53500502207759377060143142),(324,761165517469425716),(325,1148522920622260386),(331,688320656035441644330211852306),(334,631419243840446821342454792354),(338,3615931166055868063782),(355,139103254085684),(361,9335097462319832473764),(363,9445881522749001294014),(370,4685896367175817945126),(371,428359293447726618612752400430),(374,8120885333),(383,232759024621528827622867386372),(384,104465886920854),(388,391847256200241171),(394,463021614547717266309927780396),(398,138549136646276),(404,32946955232168386186657838),(405,1153058409375260853),(406,9076897086833086128283),(408,1153061703682113693),(410,73753035317191154599231637),(412,139099899183261),(419,55531042111558),(420,139100369043618),(421,140204712648866),(422,4685941425714630418487),(431,544991085953720361),(432,5030641765661987278077701222899729),(434,9408978987264984383518),(444,76775239046128054444212326),(445,1031423832416747653),(446,77380661294707545201696918),(447,981897982156013608),(451,21103644531929143198848045331077283846),(452,14290539747243178506192709895837499396),(456,80273342496835),(457,32039855016569794759639046),(458,6308945987),(460,216060880781411),(461,887298196832829572),(462,896305396087570564),(463,950348591616016516),(464,124804368744580),(474,11953940565911115702276),(476,57179973738535),(478,144297005587169337887797071298041693143044),(479,116561924366468),(487,12027736550504854511622),(491,117661570228358),(492,126457663250566),(493,1153060604170485919),(495,1116980128896811128),(497,2150158270770784766324540019195910),(500,100616253915166),(501,391858252256043027),(502,15053020595190753755202),(504,923326993851793540),(507,932334193106534532),(509,1139545958407135406),(510,986377388634980484),(512,119860593524899),(521,5192928284428571879603474630172792),(525,1148538315932745878),(526,69825297277007),(527,16978968604),(529,144296673199048180279921125094338419023878),(533,8523538511),(534,105015642783906),(535,1107986125593690175),(550,4464566959640202780692),(551,53332622934095),(553,8032148671856411522394792449753129),(557,468427692124217361),(560,9445881518896482418832),(562,15034097808),(563,1071984270166769830),(570,2150158273189152981948456065581074),(572,5192923325413974304568135400554583),(576,981902380739747986),(585,628950013665689314127984197719),(589,1416241616447383727768004864296556215620747268),(597,1148554809681158351),(600,14966907031),(603,140204712976546),(605,1148555360645005502),(615,9371648620262064889941),(616,105014904504479),(618,38387859348748908074803241),(619,57180980633668),(621,1040435979809554582),(622,1148554809747890345),(623,42207532655818064223487422192606650504),(624,125906363785349),(629,2109620692289712716714784967737380),(634,1153018272503029917),(640,136354743648361),(645,87421308928054),(657,9372085527155850346583),(658,140204712468642),(660,468430992672481327),(661,76776124165530535678369845),(665,138549807693961),(666,2555846082063747991168796903096350),(667,140749770711190),(669,76171329691790631067287748),(677,554003234286264407),(689,1108016912255041711),(690,140199813521460),(693,11678269597),(695,272378244403847823530423582786),(699,1148557009845280888),(706,1062977070777794724),(709,77380661434362020241326242),(711,1139534412125585567),(712,69825297080375),(713,1153022121733275805),(717,53331481591837),(718,131407277514886),(720,104465886920863),(725,9371648620261259255829),(727,9003051565391419875492),(733,6778675277),(743,544991085618315332),(753,16711442528),(757,77378115468386087327735953),(763,5922721126019670882801484392628228),(764,9297974220214015533138),(765,1081703210230344638482805066916429080836489220),(769,980486898419940586668159139869),(770,1639370194458083372),(773,73752924623204367514050724),(775,138554371571884),(779,623995532835148849703758168196),(784,13503584176538181550126),(789,139654017630382),(790,131407076245678),(791,139654017433774),(825,16443154516),(839,1121523314164293729),(845,16979968162),(846,140204712468508),(852,1144052860663316666),(855,1076464776828543126),(865,1148555360644874399),(868,55531042127892),(871,1153061708313116862),(872,423386199232012295),(875,463904850171043881),(878,1040435979809603753),(881,1121500773102272671),(884,8191210140077953040531),(885,1769950938648330244),(886,1787965337157812228),(887,1121526065091354820),(888,1751958533056086060),(889,1823994134176776196),(890,1842008532686258180),(891,7748447747163028619411),(892,604184865318429938479120285828),(894,3252489),(896,9408663734191759048854),(897,1139547611298848937),(900,3252503),(902,102266460979345),(904,17114833079),(909,3252517),(912,3252519),(913,1153021021282099345),(915,3350823),(916,21103644626025583576110488168169766943),(917,14352044320389790793794),(918,1783483730447679532),(919,1819512527466643500),(920,1842030525603495980),(923,3350833),(924,14499618272979467206722),(925,14794766178158820032578),(927,140204712583330),(928,1153010575720292497),(929,262463237670798311987236470790),(930,9297861628023502684213),(932,3252549),(935,3252551),(938,574473998380395573308752715798),(939,14610298737421724516418),(940,99515802632276),(941,468427692728123400),(942,9187550532977523703905),(943,609121814252163785768116609094),(945,5963300801718105682453764661116934),(947,140199947739190),(948,9445881505700933525661),(949,1148555360644874430),(951,80273342496875),(952,756685010740740136),(953,1026900988382969956),(954,954843394345042004),(955,138548264091780),(956,32946918338680239438708780),(960,1143994578694602878),(962,963850593599782998),(963,819735405523927094),(964,1035908187637710950),(966,810728206269186100),(969,657604719426961424),(973,1139534413065109649),(979,633901773896676362166604251298),(984,15053034108739421585474),(996,1044937379474096264),(1004,1040457421158785193),(1011,77078245444448234050519202),(1015,468429892288667684),(1017,69825901404230),(1019,77380661434351023514378446),(1021,837764648178663557),(1023,17614360195764928077432756408097587204),(1024,1153061707843035311),(1026,1153060605110067362),(1028,876596),(1030,77380661434359820144066734),(1032,123314344747336099095494722),(1034,123159665344633),(1036,9371986446864738533545),(1041,3837377661683833667589),(1046,3984965149812410720297),(1053,906210193905181372408134221865),(1059,3837377668281105031209),(1066,59380607868999),(1070,1416241617112281731395045071970134029924089860),(1077,6752183940747769995358),(1083,67),(1084,1117012568181407864),(1086,887309742778802308),(1087,69826371084375),(1088,8560329705973257527462),(1089,549493036112338997),(1090,8560329705973257527465),(1091,139100300935196),(1093,4686017978109585170463),(1095,1116992775226073129),(1097,382836208453361693),(1099,66524144902164),(1105,12080021532),(1113,140204713124072),(1120,633901773822614611312606175319),(1125,69825901404247),(1126,74357498236005667501957255),(1131,631424986976103888759909769366),(1138,1107986125593870486),(1140,77682892790174936632467606),(1144,56631157776466),(1145,21103644626025583686808967008936558623),(1146,69825297276990),(1147,56631157776406),(1148,131401304367238),(1149,1071984270166614182),(1150,66498963570875804693971084),(1151,4685896367175817945110),(1152,51682885394454),(1153,544969643463712790),(1154,3210012722792375951391),(1155,9445881522748330311893),(1156,51683154124822),(1157,3136198723249297850373),(1158,83021986971678),(1160,572004987136565279),(1162,1153056756819443887),(1163,17249017952),(1164,77682892794679635771465878),(1165,140200014946454),(1166,12950091770787864870978),(1167,117109263433768),(1168,1040435979809530015),(1169,544996034964226096),(1170,17248010360),(1171,1148518521434792086),(1172,139103254085660),(1173,1148536114761842847),(1174,544965795038658580),(1175,74356280534697629862477956),(1176,968378385771675798),(1177,572017632124526614),(1178,69823915515782242878865495),(1179,7181320242),(1182,123159664599125),(1183,77682892871240829436764310),(1184,252231819058339855),(1185,16712114228),(1186,139104663568468),(1187,1143996227424780340),(1188,262470492037476332793191841836),(1189,140754602557599),(1190,1148522370866495638),(1191,76776124422288498580709502),(1192,4990047236500344243548244802945046),(1193,1107986125593821331),(1194,314468810239385577383876804612),(1195,1108020210789826710),(1196,1116972980930379896),(1197,855784546259771542),(1198,1148554806459515039),(1199,810740300024455220),(1200,69825297342526),(1201,116010759012502),(1202,9335052421375286984858),(1203,1153058410315161769),(1204,382843355480367124),(1205,69825901346878),(1206,8560329678483520290951),(1207,1153060608667254963),(1209,1044931332160143496),(1210,14429905059),(1211,50583374045252),(1212,572010484829126688),(1213,8560320698775009263749),(1214,1157562007659987028),(1215,1157565308678602836),(1216,628941247698974383220349649038),(1217,45633491083284),(1218,108308875313222),(1219,9445881522749001547998),(1220,32039670540121858879045636),(1221,17614319690372888063741565640496234533),(1222,609121813809716660770496225300),(1223,9002970490152766570589),(1224,30790016999460),(1225,6715317451105015078933),(1226,1139531116677685405),(1227,279253966913970214),(1228,3984965149813551693844),(1229,3984965149814021595204),(1230,69825900970001),(1231,75566866777478066511241399),(1232,131407076245671),(1233,92367097372725),(1234,76473634987712128990462130),(1235,436895898602479645),(1236,743124728398888980),(1237,454917442998018089),(1238,125355600846953),(1239,6510313504),(1240,1148555905367113890),(1241,9482766000939929952343),(1243,55531511914578),(1244,139654017376430),(1245,3394583746320766631956),(1246,1026919676791791668),(1247,1026920776303419446),(1248,1040435980078080166),(1249,105011884277870),(1250,53331011903496),(1251,55531511914516),(1252,57181114777668),(1253,1116992766971650089),(1255,436895898602676292),(1256,139104864895004),(1257,9297861628023502684180),(1259,9445872513899338244253),(1260,436896998315434013),(1261,6715317457704702353462),(1262,252231819259592726),(1263,56631627538470),(1264,9408965508355497320607),(1269,66527366406229),(1270,9933226007),(1271,8265069183311872639112),(1272,1139547611298857191),(1274,382836758209249309),(1275,9335169516062693638264),(1276,436900846605951005),(1277,9003056068993060806820),(1278,6510329888),(1279,6510329948),(1280,10067542025),(1281,76775977064535081310601313),(1282,140749770711199),(1284,67103426624814251014062222),(1286,4058752127208035762198),(1287,16710811732),(1288,1040432130780577942),(1290,113260906135695),(1291,9003056068993060732965),(1293,69827176489054),(1294,1121523316177813670),(1295,21103644608692307073844409395480739884),(1296,9076838540037124833391),(1297,69825297080351),(1299,12148129954),(1300,5152341175953073646119575497400494),(1301,33551491928950896100589612),(1302,14647138180723541983236),(1303,1153061709319626935),(1304,495453140528439334),(1305,1107994922022486151),(1306,468430991934488644),(1307,136353804877921),(1308,9335007357337640878164),(1309,8781695141208258961583),(1310,4058752127206894788649),(1311,21103644601263457986108502108830941228),(1312,1918587497101152796676),(1313,454917444138868777),(1314,463926292661051433),(1316,55529028624425),(1317,8191340761509711290518),(1318,9076870067985173766183),(1319,609136323133165828765366542398),(1320,77380661420841874503426226),(1322,1130507972356915350),(1323,468429893093924934),(1324,57179168186376),(1325,1035926878865449012),(1326,140750240473255),(1327,69825498677335),(1328,8486204891529061244949),(1329,9076838520244908998831),(1330,8412417914134711410709),(1331,140200014921894),(1332,1144039658134085701),(1333,1035944471051493460),(1334,1783520567308533806),(1335,56630687973398),(1336,136900472651816),(1338,124807321936022),(1340,9371986446865275478185),(1341,614092617205154558101236809894),(1342,1035926878462746676),(1343,8781690634858913120422),(1347,66527701630993),(1348,81917374799922),(1349,1040435979809603759),(1350,9076838516396282527879),(1351,1040435979809628310),(1352,633902378470275651570681495719),(1353,954842291477291049),(1354,139100435169308),(1355,963870386419851397),(1357,8523233532201361793186),(1359,999899734335545494),(1360,48851238468251133071118254148711137285),(1361,8191286718314182787217),(1362,1153058410180968631),(1363,62568921720526025079791752),(1364,633902378211985178799935684770),(1365,138548129177641),(1366,262474119626695511910847709250),(1367,57179973722149),(1368,1148555909729231010),(1369,1135007172259405847),(1370,9335169515514951745656),(1371,83019436843093),(1373,100616455315606),(1375,32439351549972),(1376,138553766617157),(1377,2576128490155799620174094440783916),(1378,9445881522747390484639),(1379,824257697989820468),(1380,1153061706769121439),(1381,454894352247177257),(1382,69822218338743175975985174),(1383,3468379729814993911815),(1385,57181114761224),(1386,66527836340304),(1387,3209985700644520271879),(1388,7822131125818600448055),(1389,69822218338756372330168407),(1390,69825498669118),(1392,495453140394049613),(1393,4949452701289053749914950640992326),(1394,436899197338517535),(1395,1116994974048518160),(1397,69825095983126),(1398,1107986125593763990),(1399,53332421550148),(1400,1906761929699527271409430762143748),(1401,572010485097603104),(1402,17614238568165740544017971682778382365),(1403,105011816611870),(1404,140204712845471),(1405,3837386691973973729321),(1406,572017632325591071),(1407,571987942693019695),(1408,15089819494550180372486),(1409,1335348),(1411,1148557009710989502),(1413,53332018831392),(1414,140750240473233),(1415,7181500496),(1416,92362802389045),(1417,9408965508355497582782),(1418,69827176046639),(1420,572004985190408223),(1421,58830852235300),(1422,252231818991230998),(1423,468430992672219143),(1425,16912916508),(1426,1482780),(1427,1135029716073299998),(1428,486445941273698372),(1431,8523702366),(1436,108312969494662),(1437,1783483730447704105),(1438,54432000286740),(1439,1482926),(1441,69826370846779),(1442,2150187984959095415146879673450502),(1443,981902380337037398),(1444,1144052854421200991),(1445,122408425186410819356295234),(1446,119688342092277903713206338),(1447,77078245480477032680317118),(1448,123159329734855),(1449,14462706768234515324934),(1450,9076798001593969074199),(1451,118208171507848),(1452,3984965149814424215629),(1453,42041825443638678169279933591151755396),(1454,609136625549358428175966994566),(1455,77380661420849021262217422),(1456,1035914784237543454),(1458,3800281511003225767943),(1459,109414628261968),(1460,88859848090739691953127463),(1461,436893149621911583),(1462,1107986125593895081),(1464,123706333118504),(1467,131404995559591),(1468,1148557009711120574),(1469,122602056810576),(1470,6913015887),(1473,53332488200209),(1475,572023680378134576),(1476,14295171158),(1477,53332622434321),(1480,53332622417937),(1482,69825498177565),(1483,468430992404308006),(1485,11274715176),(1487,76470756633529960311988264),(1488,10066501641),(1491,86321730297989),(1492,9187519006128649724039),(1495,1121527164602982497),(1496,1153058410180960485),(1499,468429893161099300),(1500,954862087519248519),(1501,7047480487254344589352),(1502,59380540940324),(1503,52232909922324),(1505,1121523316177100897),(1506,9445881505701805940886),(1507,252559716987521837668862312452),(1508,436899747228540957),(1511,81921736892469),(1513,92918800089233),(1514,74357461301979076927676551),(1515,604184865318429938479590047876),(1517,10067443733),(1518,7932955736241568268438),(1519,752158319288533062),(1520,140200014823574),(1521,1040432131183288470),(1525,3468379729814993813526),(1531,9408911461862038323398),(1532,86321730224261),(1535,604186074354943536044875022504),(1536,1040457421293019305),(1541,73752924623204365970473093),(1543,1837537925454880826),(1547,391843957598109715),(1548,13503584176538181550119),(1550,127005875388591),(1555,631423777755100336306609701014),(1556,138548129570897),(1559,2150158272886700134584118252052486),(1562,140204713033911),(1564,436899746758762513),(1565,2028404385377269767271806780194822),(1566,9445854496202494558262),(1567,60480119644208),(1568,572017632325853246),(1570,1008926177124515936),(1571,262470492037476332790507159556),(1573,119989097627488584571437060),(1574,118211661512887),(1582,119687567288493311217205314),(1586,74357719596934552016576681),(1590,14966071388),(1591,117661570228361),(1592,31435797804513967284232200),(1594,118209782268063),(1595,463926292795285545),(1596,1108003718115508390),(1600,1108020211259728038),(1601,1472713363241877508),(1602,468430991934283783),(1605,118210252169382),(1608,761195758737318033),(1610,554003234286264358),(1611,572014334193680422),(1613,486445391383273513),(1616,468418345939894319),(1618,117661570228375),(1621,60480119504941),(1624,262474118076930293647676858374),(1631,382836758343491613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14943e7818d0fd9 0xadc4a5405187b6 0x6340c887d10f26 0x3400988250f66) (w 0x27f4028c051002e 0x225a05bc003068a 0x52c4fe40c782c2 0x1b64121885b01d3)) (q (w 0xc2a8803d016e 0x1ecc1ed87ae816f 0x52e06e8822828b 0x225c07383af0155) (w 0x8ac04280e90386 0x1afa055c2bd159e 0x15fc31e86011586 0xebc56980210afa))) (q (q (w 0x297c27483ed0132 0x1edc0ed8b2f0856 0xd1405b80ab109e 0xc2a8803d10ee) (w 0x2ae29288708133 0x1fb42d081f30d35 0x21c4412818d15ee 0x27f402886d90486)) (q (w 0x1f5a028c3450006 0x2de07283db100a 0x1fe44098adb17c5 0x23c05b81a9034e) (w 0x264028800313fa 0x1e426f869a81cb 0x191c2504159856e 0x255442e82dd0092)))) (q (q (q (w 0x21943dc814b02c2 0x44a0b1c42b165e 0x240438584a10092 0xb7439d86470582) (w 0x76c0c6816109d2 0x1ecc086404990ee 0x23c21581630092 0x27f4597887714be)) (q (w 0x264028834501ca 0x78404b89fc81cb 0x213c42187b703e2 0x2641a2805101ca) (w 0x1460018551007a 0x2f4a04bc02501cd 0x1eb442d8947129e 0x2b4073409990e2))) (q (q (w 0x8dc0fb869a815b 0x23c42885df01cb 0xd9415b807910b6 0xf407487f50f2e) (w 0x63402880030aa2 0x225a086c9fd0322 0x4341158085015a 0x43420f82bd159e)) (q (w 0x15bc2f78048815b 0xb7432384a10786 0x13a40b081db10ee 0x8ba024c4590ab6) (w 0x1fd404c80b7011e 0x1544042803d06ca 0x64402480998006 0x1442b889fd031a))))) (q (q (q (q (w 0x24d43e24049815a 0x1ee438887cf011e 0x44e1bc8870821b 0x144086c3450219) (w 0x12600180ad0092 0xf0c2ad8809036d 0x129c22c85bb08e2 0x63408781c30946)) (q (w 0xc3c4fe8877010a 0x743c640518092 0x2f4c1e481170dea 0x2b643b8ae302fa) (w 0x2cc02e841716a1 0x24408e81fd0172 0x2b407d80ef0f1a 0x23c215885107da))) (q (q (w 0xd9403c82b710b6 0x19c43ea88530f2e 0x13c4274803d10ee 0x156c27285510322) (w 0x2b601e888680bb 0x144056845900b9 0xc2a8830f0456 0x23ca028c9fd0092)) (q (w 0x2b341188173035a 0x90c04787c503f6 0x1e3c05b8079056e 0xd143dc87c70f66) (w 0x70c0c7818d10ee 0xc02889fd031a 0x142c00e8a2c80bb 0x28fa056c8770206)))) (q (q (q (w 0xd4426888f504ae 0x10ac3ab80ad02b2 0x1d9c3cc87d70156 0x21dc24b88690ff2) (w 0x1a244c682308157 0xadc04787e303f6 0x2b63c887ed00f2 0x7ec0ac8b970f49)) (q (w 0x47c2d083e903ba 0x1c442a8849706de 0x2dc0568098816f 0xc02880ab0e22) (w 0x13c40c8805d0aa2 0x27fc27489fd02c2 0xdbc49087c48133 0x1f3c3dc87af011e))) (q (q (w 0x17404c869d068a 0x107a028c0510006 0xadc072405d831a 0x107a04cc5df00f2) (w 0x214404c87970322 0x1fd41b2885b011e 0xc3c02ec03d00ba 0x432072c0030aa2)) (q (w 0x27f40728003031a 0x2b208bc04900a2 0x13a40558711016e 0x15440c881db02c2) (w 0xc08684590ab6 0x12402889fd01ca 0xc2a8805d022e 0x312a024c05113fa)))))) (q (q (q (q (q (w 0x10c37640518212 0x225c06b83bd00bb 0x166c62e805105ea 0x52c15e85110a2e) (w 0x146447388d30157 0x2ac40740ad861e 0xc3c0568525102e 0x2ac12181448157)) (q (w 0x146443b834508b2 0x2ae00180490a36 0x2b601e836510b5 0x146400185510156) (w 0xed2055c0490a36 0x2de1f283e10046 0x127c1e38c1905e9 0x1d243be856f016e))) (q (q (w 0x145c28c8c5d0e72 0x1a72072c4590a22 0x17bc072410989e2 0x11642b081090ade) (w 0x144428b8877010a 0x166c0cc41098ae2 0x21408488e701ca 0xc3c2b8851910ee)) (q (w 0x2ac0248003057a 0x14640018551015a 0x1f5a055c0490a36 0x3241ed410984fe) (w 0x45e084810d8db2 0x7740fd89df11b9 0x21c44698af70b42 0xc24b811704e2)))) (q (q (q (w 0x12428d85190a1e 0x317208ec0ab022f 0xf8420580b70e92 0x146c2878108828b) (w 0xc08680ab0092 0x5142b0410d8156 0xf041e38112828b 0x21422c81448227)) (q (w 0x44c473857110ee 0x2ac08e810d0a32 0x1492055c0490006 0x12428d80030fa2) (w 0x1bb40288272821b 0xf841d783a718ba 0x1492089c3c7190a 0x2b8439c411d9026))) (q (q (w 0x7bc369871f0c22 0xbd4179827d06a2 0x2c3c287849f0792 0x1402e82f4828b) (w 0xe9c62e872100a2 0x5141f083e5075e 0x2c3c089811d0d02 0x144428b88770416)) (q (w 0x2ac2ab80030d3e 0x17618782bd0092 0xc02e880f0a49 0x154428c80ac80bb) (w 0xc024851b00ba 0x1bac23983ea80bb 0x2a40a2c06b0df6 0x2c3c072840d0c76))))) (q (q (q (q (w 0x32141f083e50046 0xc1058085078e 0x124055855710ee 0xc3c15e805d0ae2) (w 0xf0424f895082b3 0x16040d2802a82c7 0x58c1f083a30b5e 0x4742b685df0d02)) (q (w 0x143c001867102b2 0x17402480ab0aae 0xae086830f057a 0xf841f280230289) (w 0x17643b83c7190a 0xc2a8802b0159 0xae024851b0a32 0x2f1c086c0d7112d))) (q (q (w 0xf2417a82f304fa 0x47618782bd093e 0x144035804305e9 0xf941d38c5d0dfa) (w 0x6440a5811d07c2 0xc10583db0486 0xaf4412849704e2 0x239c4698113061e)) (q (w 0x2ac2ab85190056 0x2a1a089c8770092 0xf841f280a9081a 0x66202ec3c700ba) (w 0x237404c87ad0322 0x82c04280e500ba 0x2ac2ab88770006 0x1464015882511ce)))) (q (q (q (w 0x15c418782bd0092 0xc2a880ad0226 0xae024851b0a32 0x904562811f11d1) (w 0xc08b81090ece 0xac024851b0a1e 0x209434d40038d3e 0x9c4287811f153e)) (q (w 0x14640018871092e 0x1662001c02b0092 0x1754001402b8782 0x1262e188dc8007) (w 0x1763e483671381 0xdbc506815b0b31 0x20cc42684d510c6 0x14b43ef8613078e))) (q (q (w 0xc016825f011e 0x175400188bd067e 0x130c45e40998986 0x232c29288c68157) (w 0xc45d880b0132 0x2b622b86328133 0x11e204cc4c30131 0x264261800304be)) (q (w 0x283417785988133 0x2aec3ef40e58c26 0x1664296810303ba 0xf1c309808f141a) (w 0x152c35e41098006 0x42443180e50c26 0x130c04c8003078e 0xc05540998baa))))))) (q (q (q (q (q (q (w 0xb5424940ab8132 0xb1c00180ab0d1a 0xb601686d90006 0x124a072c00304a6) (w 0x1a3401e80e50d66 0x130c01680030156 0xb630886c08007 0x215a055c0bf01cd)) (q (w 0x20f446788d91936 0x20f463b88d8817f 0x3962628003119e 0x249446c89b3011d) (w 0xc05f41098dbe 0x28bc55a40bf8bfa 0x230404788ed120e 0x230c46c886d017e))) (q (q (w 0xc08480e5098a 0x3963788732817f 0x2fe19f84c3017d 0x281458681d912f1) (w 0x23b41a1869b085a 0xcfc1a2888f0aee 0x116441e881d017e 0x157a084c0031186)) (q (w 0x146422c8a5f0406 0xc42b81b50227 0xd143e588cf067e 0x23b208bc003107a) (w 0x42408b811d8aee 0x42600188c3017e 0x157c0c6808d0fd1 0x23628c8459103a)))) (q (q (q (w 0x1f2c046888f0225 0x215c0da88c3068a 0xcfc4928003119e 0x424001883d017e) (w 0x2fe4b08728811b 0x1304046c4c50119 0x236261808c8213 0x238a089c43d0c59)) (q (w 0x116445f853904fe 0x22c447385d5161e 0x1164587411790d2 0x24fc4ab8c3c828b) (w 0x246a0a5c1fb0bc2 0x12fc4584159824e 0x56c08b88de82b7 0x56e2548962822f))) (q (q (w 0x7ec41c85db0289 0x6220b1c1270602 0x58c02d8167887e 0x12f445f85210fca) (w 0x1994180850f0966 0x9b4093868b060a 0x17bc2f989c30d66 0x17142ca405b90d2)) (q (w 0x237a0b1c5f10bde 0x22c408b84bf00b6 0x45e23484b280b7 0xc7a0b4c9830919) (w 0x176461f41438286 0x6561488a5c82fb 0x6664de8999109d 0x6a60d481ab0ccd))))) (q (q (q (q (w 0x70e42480851095 0x1dd20edc64b1901 0x22d20f0c003010a 0x1f444f41f1898e) (w 0x21400188a90a46 0x89604288028407 0xeac594422f900e 0xf043088a7a8477)) (q (w 0x16c40d38a9a8487 0x175c41742538ada 0x22d212fc4c7114a 0x9ce26388310bae) (w 0x21445a8a870f3d 0x1f6c29682028523 0x2294454889904be 0x80e38884c70aa2))) (q (q (w 0x25bc35886531229 0xa7c10182910bfa 0x6541c781db067e 0x12f434d8a0506da) (w 0x131c37088050f36 0x80e4ba822e83b7 0xd820edc4c303b6 0x29641d588ad0cde)) (q (w 0x9cc3cf845d00d2 0x1e6c26380851062 0x13fc1018805039e 0x227a117c6e103b6) (w 0x2a4c3ce8523133a 0x97e04288a9105e 0xcfc12f822f1131 0x80c37088050f36)))) (q (q (q (w 0x154438881db09fe 0x186436041db897a 0x16fc51a42038a3a 0x188c1e88bf6845f) (w 0x6ee0dd857a84bf 0xae2139c36f1261 0x2bc2148c249049e 0x21442f42a185fe)) (q (w 0x11741b042bf90c2 0x1cc43bd8604858f 0xbfe22a8ae085bf 0xc5e1e385bf0ebd) (w 0xc1c145813904d1 0x2aa21a7c2c90606 0x167c3ac82690516 0xd8e16482050402))) (q (q (w 0x227c28d82c9062d 0xd3c4bf8aa506c6 0x19fc401895d0fb6 0x131c44d866d0592) (w 0x14640474317941e 0x226c454889f069f 0xc5e18b8a0f098e 0x9a42168a63144d)) (q (w 0x19b418b82c91006 0x2a343ac43638cfe 0xb2418b83630272 0x62c50743178cfe) (w 0x1f6a1b1c4c71136 0x1ef433f836315da 0x19fc1838205013e 0x1f6c36f81f486c7)))))) (q (q (q (q (q (w 0x200c0c8818d0f3a 0x7d622c85190abe 0x229a1b2c5dd0b0d 0x131c507889b03ea) (w 0x18f434c84ea83eb 0x310435f8add0c36 0x21cc50785190406 0x178441781b50b66)) (q (w 0x27c102830106a2 0xc5c42481f50f7a 0x16c218bc4c71136 0x16b2016c04f005a) (w 0x19fc18b81650252 0xc0435983630cc6 0x7d43de809f040a 0x10f414c8a28809f))) (q (q (w 0x17745d48165097e 0x814180804f113a 0x1acc0fa87bd013e 0x13e1b186630cfe) (w 0xd8c328897d0d25 0x1b2a04fc04f0cfe 0x2f8432f82f90b3e 0x13c454809f0d22)) (q (w 0x13e09c867f06c6 0x27e45488b3114d 0x9544d8832314a1 0xdc4400838f04ca) (w 0x27c34888030253 0x1cc3ce409f9152 0x14642af818f027e 0x9941c741f588b2)))) (q (q (q (w 0x4fa18bc8031422 0x1f6c0fa8775005a 0xc5c1a882f906de 0x13c33f866305a2) (w 0x226c507809f0a32 0x1ec09f402d898e 0x7d40c587bd0bd6 0xc1c57682050fb6)) (q (w 0x28441238249005a 0x27c027867f1006 0x131c44d8a0f0bc2 0x146417e8acc805b) (w 0x283c04f84c71136 0x2b32027c02d0206 0xfec453407b8a32 0x40c027807b0402))) (q (q (w 0x131c507889b005a 0xb6348809f0cfe 0x592027c66913e1 0x91c10084db0532) (w 0xb402788a680f7 0x12ec22089a0805b 0x674180865f0ed6 0x226c1a788a906e2)) (q (w 0xb444f84c7141e 0x146c08188f6809f 0x49c44c811f0fb6 0x226c027802d113e) (w 0x11743d0402d898e 0x214001889a809f 0x69c0d585ac813f 0x151429f81c083eb))))) (q (q (q (q (w 0x212c00181c285f3 0xc5e042880685fb 0xc8e0d581a714fd 0x9340d38a031439) (w 0x19ec36a880c86c7 0x11dc33881a886cf 0x5e620581788353 0x14c20d4c69f0351)) (q (w 0x1a0c0d4436b923a 0xde607087428353 0xe221c2c47d0801 0xe9e15e80db01c6) (w 0x1a0c21f8445184d 0x11bc24643b38312 0xd1441043b781b6 0x225c07083bd8f66))) (q (q (w 0xf3425f881c879b 0x3400980170f0a 0xf7625c8774879b 0x3400b8785079a) (w 0x26441043cd8026 0x131440e40998b1a 0xd3c40540998132 0x2641e643e9898e)) (q (w 0x200c04288208133 0x1dd204cc3cd0132 0x146c47b43cd898a 0x156c0bb856087d7) (w 0x25d41f4880687eb 0x343c380c9104a 0x2082064c0170026 0x3241f4c95903c2)))) (q (q (q (w 0x2643c38975100e 0x2c0c009800d002e 0x2c1c1bb87d08133 0x1e12064c50f0a3e) (w 0x6944fd43ff897a 0xe145ad44018356 0x3400b85b107a2 0xe160d581a70026)) (q (w 0x1e22084c1090449 0x12ac1eb42258132 0x69c0098363143a 0x422203c22506c7) (w 0x251440e870306c6 0x3400b81e1010a 0x2084084c4970026 0x1e121b1c0991026))) (q (q (w 0x5c006836307ba 0x26142c444098026 0xef2207c6070782 0x10242ad83bd89de) (w 0x394155440988b2 0x146425c878481cb 0x5c1124415904a 0x1022219c013001a)) (q (w 0x4c00b800d082a 0x20741bb8366882b 0x146c00181090fa2 0x42612681a9100e) (w 0x10520d4c3551685 0x42620488210212 0x200c41084bf062d 0x7c623424d8212)))))))) (q (q (q (q (q (q (q (w 0x26dc4e3846f0b76 0x135c57788170ffa 0xf9c1a380450812 0x5c3b983ab0b96) (w 0x4244018013001a 0x2641e7431788b2 0xc5c27687570e9e 0xd1c26b83e7008a)) (q (w 0x9344ac804115de 0x5c3b985cb0756 0x205c3fe8013001a 0x424401840908b2) (w 0x16c42078384849b 0x4241de8802862f 0x69c0d2831686cf 0x1844112866f0356))) (q (q (w 0x15c422c87fd0ade 0x5c0068785049a 0x2d4a0d5c8210026 0x11bc00f86eb0132) (w 0xf842458491008a 0x1043fe81ab074a 0x200c2ea845906ce 0x32441240998212)) (q (w 0x2be43e840c98a3a 0x6ae2898515104a 0x20840d580c90131 0x200c2ea80410f0a) (w 0x4c00b800d0212 0x1a1c11240998812 0x3402087850132 0x200c2ea8013002e)))) (q (q (q (w 0x167425940998212 0x2644ac40c98da6 0x266009800d002e 0x5c04c84bf080d) (w 0x2661268013001a 0x15bc30883230449 0xf0421388210356 0x17541f383e5074a)) (q (w 0x102422c87fd12b2 0x9342b881091006 0x341b187850132 0x1e1425f8013002e) (w 0x4c006801706c6 0x1b5a084c5e30133 0x4241f441ab86ba 0xffc00b800d0026))) (q (q (w 0x202c0098017001a 0x151c25940138132 0x1e243088c648133 0xe741d0896b0d82) (w 0x148462241098026 0xff4259890d097a 0xe7c1f883f7073a 0xd1400d4225892e)) (q (w 0x11642ad84ef0eee 0x12f425c8c450eea 0x4c1f883fd07ee 0xd743c3401b8a1e) (w 0x93624b8127121a 0x156c31e8b7d1021 0xf9a18bc4591436 0x20441d284911742))))) (q (q (q (q (w 0x1cc418b851d1696 0x30fc319825d0e5e 0x11641aa835b0c26 0x1dd42ea87870f12) (w 0x1a2c3438c4512b2 0x12cc25e84bf0972 0xe443b7824d0036 0xff41fb839f073a)) (q (w 0x18ba126c01307e2 0xc5e2d685a7052a 0x1dda112c50f0449 0xe9c44b4323867e) (w 0x7ac24b839115fa 0x1e1c191878d132e 0x1a1c3c486130d16 0x1dd425f8959049a))) (q (q (w 0x12f462241eb8972 0xfc41fe83f703d6 0x95c50f41eb8026 0x11643c4861b09b6) (w 0x153c4b586c106de 0x1dbc09384b30a1e 0x1acc1cf839d0722 0xfc41fb8c45049a)) (q (w 0x1e2212bc01307fa 0x143c4b586c11442 0xbcc0ee81030966 0x95c3c382bd132e) (w 0xe84191878d097a 0x934009839f073a 0x4220f5c3dd03d6 0x1a2c09384b30a1e)))) (q (q (q (w 0x1e344d1830f0f0e 0x12fc4ac81eb0646 0x4c1cf839d049a 0x18b45bc87768213) (w 0x49c180895b03f6 0x268c187878706e2 0xfdc08487810d06 0x6c43bb41eb8026)) (q (w 0x246c3c383110ee2 0x4243c081eb0f1a 0x21e20d8c4ad0026 0xff41fb81b1097e) (w 0x1e320d8c01307e2 0x25643c3830f0646 0x6c425984bf024e 0x1a0c009839f073a))) (q (q (w 0x1dda0d8c1090f02 0x179a0f5c351160e 0x199c0e586a7053a 0xcfc13482e90a76) (w 0xaf40ee878d0cee 0x7ac17982f70576 0xe8409381390f0e 0x12fc0d883f10736)) (q (w 0xe7400d84b30206 0x1e043418013073e 0x17a45ae41398212 0x1ddc36c87f70a4a) (w 0xfdc1d08139024e 0xe7400d84b3097e 0x1e043418013073e 0x2143bb401b8212)))))) (q (q (q (q (q (w 0xfc41fb801b168e 0x4261e6801307fa 0x16c42d381fb0bd1 0x67e33c819e8273) (w 0x4244ac81e10eed 0xfdc1f8801b168e 0x2d12084c01307fa 0xd1c5698855008a)) (q (w 0xeac27684e708b2 0x46409187848363 0x7ae3f7848a83c3 0x2772037c06f12d9) (w 0x10e4059424d83ca 0xabc2b542578176 0xd8e0f282f48647 0x2cc1b3c0950ad5))) (q (q (w 0xbe15b802f006a 0xe1647282cf04a9 0x141427d8257001d 0x3fe0c680fe84af) (w 0xd96335856d06c9 0x14321c8c25905c5 0x25ca1cfc3ef07f2 0xc5c317868f18de)) (q (w 0xe86220867d0d8a 0xb5a1dec29b0149 0x12fc0e142d78696 0x5920e1c859098a) (w 0xf36257807b1372 0xf762af8b0b1699 0xd1c5698063079d 0x2d321f4c4590bb2)))) (q (q (q (w 0x1e321fec5f70e36 0x2ef21ffc135025a 0x101e3008b8704b2 0x161a204c1210965) (w 0x99e0e6858304ce 0x18ea207c1c310ad 0x2ec220ac5d9054e 0xc8c2c944378cd6)) (q (w 0x33e06880ce8647 0x12ca068c3c10835 0xef2221c1330d16 0x10442443bd888a) (w 0x115625e84c31096 0x213222bc70d0165 0xec42ad8849096a 0x215c17e840b080a))) (q (q (w 0x21321d8c8590386 0xbf442484b508b2 0x26f442c81c310ae 0xec44a482590c76) (w 0x186c30c83290af2 0x16444298845017e 0x1afc34b863d0d82 0x2d9212cc57106ba)) (q (w 0x1a0c16b43b1963e 0x1b64341858a85af 0xb5e36c82d6880b 0x117e33282fb0965) (w 0xf82238c3a5139d 0x112c35d84778852 0x1141e744798a3a 0x113a249c3e107ce))))) (q (q (q (q (w 0xbf442c444f8a3a 0x212224fc4b9093b 0x11e44c444a18972 0x14945db885b0042) (w 0x104442c863f0c86 0x6644e386c915a6 0x103c2ea87f510a6 0x1152252c9bd109e)) (q (w 0x12b642684a98baa 0x103a25ac5d5081d 0x30c23a440f893a 0x6a44a440c389a6) (w 0x15a4203852905fe 0x4b418344078c26 0x65a23ac68b05a2 0xf620cbc50f0a42))) (q (q (w 0xdbc09781fb02ce 0x101c2b7412f9576 0x211452d84590406 0x59e56e885110a6) (w 0x261a203c6a516bd 0x1a7c36687a70532 0x13062258b6a8977 0x64e10e80690325)) (q (w 0xc0a269c2990c5d 0x135634286d30cbe 0x53e3868369029d 0xda61eb843b169d) (w 0x10ee448800310e5 0x744137c26f0b05 0x28ec14c830a89af 0x2a3a26dc6890402)))) (q (q (q (w 0x199a066c321019a 0x15b434480cd064e 0x952066c6770592 0x19dc2b6820109ae) (w 0x135a190c0cd002e 0x158c12a43278cee 0x33419085a9064e 0xb242b68689002e)) (q (w 0x75419a837a802f 0x8141fb40cd8cee 0x33449785ad062e 0x5c164856d0d12) (w 0xcdc12a40cd8026 0x160c1dd83270c1e 0x8141ce81d50b0e 0x16a42d38a3b034e))) (q (q (w 0x5c33b856d0d12 0x3343128348834f 0x7541df40cd834e 0xfcc307853b0b06) (w 0x1a244d886670902 0x5c33b82c90ada 0x15b419340cd819a 0x81451988808643)) (q (w 0xd26164856d0d12 0xd241ce83f7062d 0x33400b856d0d12 0x2202066c4e10642) (w 0x80431384db194a 0x69c164856d019a 0x25ec1cd40cd8026 0xe740ea81a78b0e))))))) (q (q (q (q (q (q (w 0x15b42d485a7040a 0x33400980170cee 0x75408443498d12 0xa2a0d3c677034e) (w 0x136c18589b9064e 0x69c102888100b2 0x4c00b82c90ada 0x3361a48689019a)) (q (w 0xf5446641a78972 0xcdc307430b8d12 0xe6c59c83bb0b06 0x6a193c6770ada) (w 0x954193858703aa 0x16b40fa82010642 0xc2c00b86770d12 0x183a00dc56d019a))) (q (q (w 0x3c23e86670d56 0x7542c385830776 0xb243448321073a 0x15b418580170cee) (w 0x5e066801b07a2 0x340d2840117ad 0x19dc2b681a7002e 0x5e23e89a4801b)) (q (w 0xb242708953125d 0x1a2400680130b46 0x6e2a38156801b 0x18ba066c56304a5) (w 0x182a0abc6a907f2 0x3320d2c67703a2 0x1a241978a270676 0x3600680130592)))) (q (q (q (w 0x33641780851061 0x20f20d3c9f50f7d 0x215a0e8c5d50bb2 0x10442541d588aa) (w 0x22d20fac84910ae 0x98a100c8a5010a 0x3ec4ac4253859e 0xa34504426381de)) (q (w 0x1c0a148c2910572 0x1b6451742b98cd2 0x78609381e08643 0x1fea193c36d12b5) (w 0x4cc13943378492 0x75626381d484e7 0xeca0efc30d03bd 0x17b416f43498a92))) (q (q (w 0xdb6009837c85bf 0x52a116c5d30459 0xeac0f5414b8cfa 0xdee1ca8a2c83d7) (w 0x4e2083c395020d 0xc340cd41398d12 0xdf62ec84528337 0x2fa1cac877074d)) (q (w 0x82c16340bf9636 0xd862ec8360858f 0x2ec05a828d0149 0xa362e188da816b) (w 0x4221cdc5d7107d 0x2ab4324400f801e 0x72c37c439d926e 0x72e2b686770fb2))))) (q (q (q (q (w 0x176c414800d104d 0xece1b9856a874f 0xfde0428003113d 0x62422382990c55) (w 0x157a098c13107a6 0xc41744018a36 0x150c5254447907e 0x229c17688b688a7)) (q (w 0x31c222ac4c3097a 0x82453344d78ba6 0x4a60918129122a 0xc5a26dcaab043d) (w 0xc6c60744df87ae 0xda61b4829c89c3 0x1f2421e83cd18dd 0x198c16788fb110a))) (q (q (w 0x234227cc1fb09ba 0x13e45b688190b96 0x16cc26e85bf11b6 0xbb447544dd8cfe) (w 0x1dda27dc4c709f3 0x67227fc0f901da 0x234208cc11905a2 0x176441f4503886e)) (q (w 0xf5c02c89808a0b 0x26e421e809b0532 0xfbc004861680b3 0x1642b6831716ba) (w 0x19ac2ee8baf0ada 0x19f41758483092e 0x24443f586b309f2 0x204221ec4fb118a)))) (q (q (q (w 0x123c580855b0856 0x22444718ac108b2 0x13ec462851908d6 0x146436888db087a) (w 0x216423584fb118a 0x241eb8b5c887b 0xd942c18419077e 0x17742b682db035a)) (q (w 0x120c24b866b0956 0x19f415e8b1105d6 0x2c44565441989f2 0x106446884ab857a) (w 0x10f441f88db11de 0x24944a5441990b2 0x10f6477868d053e 0x208436d87410e89))) (q (q (w 0x10f410e80690f56 0xd3c1b188ef1566 0x794175850509f2 0x231415e8b11107e) (w 0x216420c846b09f6 0x10f62778b228833 0x11ac21b85f911a1 0x236c20c84fb118a)) (q (w 0x297c492450b89f2 0x231428584f90d1a 0x13ec462843d09f6 0x3d44e9450b8832) (w 0x14145cb450d81aa 0x141641f850b03ca 0x1da435282650521 0xddc3b587231296)))))) (q (q (q (q (q (w 0x14643f588ef124a 0x1064282850f0a36 0x1a3427d88c51042 0x4a448d426589f2) (w 0x4a633f832b0592 0x216423083230e89 0x231423588210252 0x21bc27c867f09f6)) (q (w 0x4a627c86db04ca 0xd3c46d83411421 0x21bc27d88c51042 0x27643e6429184ca) (w 0x13ec46288ef0522 0x23144778519156e 0xdbc371429189f6 0xcac5e487ea8657))) (q (q (w 0xb2419e87cd09de 0x13ec46284f90386 0x99443781290522 0x1f3419888ee8253) (w 0x20842af89d90a32 0x4a4471807f08b2 0x25da132c4fb118a 0x259c3e68ac109de)) (q (w 0xd3c477867b0662 0x13e4471807f1042 0xa4627d88c50252 0x16fc2e5850311b5) (w 0x23144bc89248657 0xcac27c868d09f6 0x231422c84f904ca 0x2764462426589f6)))) (q (q (q (w 0x1bc46d432b89f6 0xbc03f87770b7e 0x208447187411922 0x2bf2017c129056e) (w 0x21bc46d88d11786 0x249426e85bf0b96 0x13ec46288e300fe 0x1be09484f90d1a)) (q (w 0x1fac03781950ad5 0xadc11b8239005e 0x60a017c1291042 0xc5c067831d088a) (w 0x19ac13383a100b2 0x234433e8baf0ada 0x13742df85cb11b6 0x238c026807f0db6))) (q (q (w 0x231424184971042 0x13609484f909f6 0x63c3d58079005d 0x2314094804d0fd6) (w 0x1f3413282d509f6 0xa4446d402f8656 0x13e401785b30bc2 0x99c0e5402f8252)) (q (w 0x172c46d88d10ada 0x250c24185b30b7e 0xbc14484f90386 0x131c01e402f8252) (w 0x23aa026c02f114e 0xbc453803d08aa 0x22c057403d809a 0x23bc1bb81891556))))) (q (q (q (q (w 0x143c28d85190fd6 0x30a40c887ab0abe 0x13602f883f0f56 0x67a02cc4591189) (w 0xf9c2ad83a309ca 0x1fac26881fe80df 0x164037850f0a36 0x11ec1668269167e)) (q (w 0x134039806d0eee 0x23141cd813f00be 0x19cc453882108aa 0x13601e87cd005e) (w 0x13402cc4c511d5 0x30e2026c02f114e 0x1f34037c7ab1852 0x2cfc31286e480ff))) (q (q (w 0x1c8c17a81dd0b62 0x13941cf83d700fe 0x231434684971042 0x236c33186590012) (w 0x20fc15d831106c6 0x1eaa03fc2c910de 0xdc04d845b08ae 0x125459f833b0746)) (q (w 0xc441b188db00fe 0xb24165813710de 0x196415d86630cca 0x19cc45384971042) (w 0xe6c081883f005e 0x180a01bc009118a 0x146c0c688ef06f6 0x28543f58a9714ce)))) (q (q (q (w 0x2ec0598439012a 0x208444888e30e1a 0x1fe00e8103092e 0x2a2c3f583eb11b5) (w 0x40c410811f085a 0x21bc18884da8117 0x1fc3d580690116 0x2cfc19781ad006a)) (q (w 0x19cc01b826905d2 0xe6c41f87cd005e 0x2314026813b007a 0x62c3f5403588aa) (w 0x11544628035063a 0x229c02c804d0f9a 0x105c0584035805e 0x2cc0c480b90a86))) (q (q (w 0x1b43bb4037954e 0x46c3bb403d80e6 0xcf401a404d824a 0xd607e84b9116e) (w 0x2f4a02cc37b0e59 0x6343d587eb0242 0x13bc22c85610322 0x229c01788b7164a)) (q (w 0x22dc25e88c5006a 0x1fe01a88a7005e 0xda045c4bf11d5 0x1fac15b809106ee) (w 0x26bc0c8818d0f56 0x3d43e684ef0eee 0x3e402684bd118a 0x22dc03f80ed0a66))))))))) (q (q (q (q (q (q (q (q (w 0xde01a88a7005e 0x26e236846f0725 0x23bc2868491089e 0x12f446284ef006e) (w 0x3b43e68777007e 0x1fc06a80f501f2 0x229c01788b711c6 0x26c2464037806a)) (q (w 0x12f4462407f8922 0x1f3427788c48137 0x22dc09f80f5097a 0x2be01a88a7005e) (w 0x1c8c59f838b03fd 0x2d24277812100de 0x229c01788b71042 0x26c592850f006a))) (q (q (w 0xd4453802f116e 0x33e1ae88fe80df 0x231401a843d114d 0x1bc22a88c513fe) (w 0x22dc0ac886e80df 0x3b601a88a7005e 0xcf4259832f0035 0xf427f847f0dee)) (q (w 0x19dc1b087ab00da 0x2b4c1e08ac10836 0xdc41f805f138a 0x229c01788b70d06) (w 0x17ea00dc459006a 0x191c237803f075a 0x13fc2b084910f9a 0x2bc06a80f50a1a)))) (q (q (q (w 0x224422c801b027e 0x20fc188868d005e 0xdc1cd806f01da 0x27fa00dc035114e) (w 0xd445380af887a 0x145428f875681eb 0xb14376847101ea 0x1fac00e81e30c8e)) (q (w 0x48402682f705e6 0x2244471801b0206 0x20fc188802f116e 0x229c01b806f01da) (w 0x28c10b401b806a 0xa9c20a82610c02 0x147c585894908b2 0xd641a981770a2a))) (q (q (w 0xc44359889111c6 0xe6c03780ed107e 0x6c01a88a7006e 0x2c406883e0803b) (w 0x22dc2018451074a 0x13fc09f404d805e 0x17c03487ab0122 0x20fc213842507ca)) (q (w 0x4840c480370736 0xbc45b801d0fd6 0x6c1a88035114e 0x2802051c50f118a) (w 0xbc45b87eb0242 0x952068c035114e 0x1b4c0d2829b064a 0xf04259865d0cc2))))) (q (q (q (q (w 0x1a0c41080d107ca 0x62401b839b00de 0xbc45b8121030a 0xd443f58035114e) (w 0xe8c56084590036 0x11b457780b10a1a 0x13405185350996 0x743f581210692)) (q (w 0x1acc44888e30a1e 0xe6c037802f116e 0xd4401a88a7006e 0x231405788c50036) (w 0x22dc25e8035114e 0x22c01a88a7005e 0xd4453802f116e 0x1b2420889888037))) (q (q (w 0x17200ec3ab0922 0x143c0e4403583f6 0x1fd41a284bb0f6e 0x6342b040378db2) (w 0x139422c841f009b 0x1a0c57c87d5006e 0x35430c801c806f 0x85409f863b02fa)) (q (w 0x8b4569805f00c6 0x11641d5871110b6 0xbf425c81271092 0x70c42b888f10b2) (w 0x82c42981cf109a 0x18fc23c405d8b9a 0x216c0cc86c9003a 0x49c09f871101aa)))) (q (q (q (w 0x8b4569805f00c6 0x213425c88490756 0x17342b8885303b6 0x21640e1885705fa) (w 0x70c254885680df 0x124427788868117 0x1a1c12540a38756 0x79410788510afa)) (q (w 0x290417a40af83ba 0x15f40f5864509de 0x28ac1f440b18756 0x1d5c4c4874f054a) (w 0x84c2b9817d0852 0x17fc30080a30162 0x2bbc24b884510a6 0xf040578063045a))) (q (q (w 0x213456984590b9e 0x210c1d5805d0116 0x17a442b82fd00de 0x82c0e1857110b2) (w 0x8ec0d8405d8b9a 0x22c426805d1336 0xbf424b884510a6 0x215c42c85cd0756)) (q (w 0x216417e84a10386 0x213202ec1c310ae 0x174427406f83aa 0x52c2578c008147) (w 0x1e32057c6b305d6 0x12b442b40b1840a 0x13bc45140d18386 0x74c13740ed8ab6)))))) (q (q (q (q (q (w 0x110c10282250b46 0x3134180865105a2 0x14843ea836f04e6 0x15b442d86890a1e) (w 0x3d63fa81271422 0x7d407a845901d9 0xbac42480a3074e 0x70c42b80d10416)) (q (w 0x70c24f88568147 0x134a051c0a301a3 0xf0409c84b30882 0x29e422c884f068e) (w 0x2f8c18089630cc6 0xbf425c81271092 0x70c42b868910b2 0x1bc051882703f6))) (q (q (w 0x28e0e188570baa 0x8c2076c1fb17c2 0x2b1a07ac1fb0562 0x3d607680f500ee) (w 0x3b407a81c5158d 0x189425886d281eb 0x198c1678255053a 0x3d414586dd0cbe)) (q (w 0x7ec05186890fea 0x26c44cf40ed81da 0x169436940f584aa 0x302c17c40f98966) (w 0x197c32881d301f2 0x6746268be11422 0x15b405186890fea 0x3b4413805d109e)))) (q (q (q (w 0x2c2076c40f024e 0x28c0ce8be105a2 0xdc420780ed07fe 0x125c24e40a38146) (w 0x216a058c1c310ae 0x49c38880ed90d6 0x70c42b8a7d10a2 0xbac42c81970146)) (q (w 0x212207ec0b11096 0x215c45184ef093e 0x82208dc9af0386 0x2a7c2598053025e) (w 0x6243458c4d0602 0x28c092c13306de 0x3f43ea8c6d0253 0x4be0e18857093a))) (q (q (w 0x4cc094854701d9 0x3f43ea80b11096 0x21440e188570b86 0x46c09785550146) (w 0x215c0518a7d00de 0x7342f3406f8386 0x165a051c5810b12 0x11a432182f516aa)) (q (w 0x11bc14b40b18c8e 0x2e8456940ed8c8e 0x18c1fe40fd8922 0x1fc1d283ad03c6) (w 0x210c42288530922 0x46e03781c3111e 0x1bb40f180630bed 0x223c42188450e36))))) (q (q (q (q (w 0xc7a031c06f0386 0xdf434c83550586 0x36406f815f00c6 0x113c2ad85130236) (w 0x210c422885309de 0x228c22c806f00ba 0x215c413895f1092 0xf8a06cc84d0386)) (q (w 0x18c00083ad079e 0x1ad4076839d058a 0x1d3c2b786130d72 0xf74290851d0e12) (w 0x3644fe8af31616 0x210c422885308b2 0x257c424804100ba 0x1bc413888f109a))) (q (q (w 0x87a031c1c310ae 0xda011c0230052 0x18c42d88590cde 0x257c02e81f5109e) (w 0x70c4138857109a 0x2d9c2c0403781a2 0x296c343856d0b4e 0x18fc238405d8c22)) (q (w 0x19bc02e856f0d7a 0x12e442488450ae2 0x18e22c885915ba 0x1cd456980a90555) (w 0xca416f8245074a 0x1ae461f8ad504ba 0x11642b0855b0a26 0xd541ad84b5089e)))) (q (q (q (w 0xdc105884510a6 0x210c25c8849109a 0x3460e1885700de 0x216403186ad07b5) (w 0xe944de81670bbe 0x14843ea812101fa 0xdc3fa84590ab6 0x12e422780d11092)) (q (w 0x70c42b806f1086 0x70c42b85d5109a 0x210c290825880c7 0x2f6c25240d180de) (w 0x1f540908037109a 0x2b4c02f804501a2 0x34642789bd068e 0x116425c8849096a))) (q (q (w 0x97416f40d9909a 0x248c0d48ad506b6 0x2144076ca5b02ce 0x13b406c85710bbe) (w 0xdc0318849096a 0x215c25c806f1086 0x36642684590386 0x1bc421858d01d9)) (q (w 0x3b622c81c310ae 0xb7c02e825d187d 0x19bc2b884590bfa 0x210c1ad835510b2) (w 0xf440e040fd80de 0x184402e85a70c0e 0x1f544ca80fd15aa 0x2164337845906ba))))))) (q (q (q (q (q (q (w 0x3b4428856d0d0e 0x215c03788430ae2 0x7dc19c405d8386 0x80c2b786110b52) (w 0x2144343856d00ba 0x21143fa857101da 0x12d442c84e709da 0x18c42484ef0f6e)) (q (w 0x213422c84b9006e 0x12d422c80d101b2 0x127442684b91092 0xda02ec1c310ae) (w 0xde02e885b0aca 0xd1c36483c1022d 0xde045803680bb 0x392031c3f9080d))) (q (q (w 0x1be319863904ba 0x4202ac43f00a9 0x2cc20b8463086a 0x46048806d0172) (w 0x229a036c33f006d 0x1cc4270408b89de 0x1fa059c31b0d6e 0x107456140b9889e)) (q (w 0xbc45340d191ea 0x14fc03140d9916e 0x39657f828680c7 0xd6c4a0861f03d2) (w 0xbd413e87fe81db 0x3f615e830f1206 0x22a208bc2c10441 0x1ef208dc8b905da)))) (q (q (q (w 0x22ba094c7bf05da 0x27c455412f87ee 0x52e36d862e826f 0x21bc26284bf057d) (w 0x57e044827682b3 0xf320b3c60f17fd 0x7ec600815f015e 0x2be2ee856d0cd6)) (q (w 0x185a0bbcb770799 0x199c25f84810016 0xfe40b3824902ae 0x19f42b1814b07de) (w 0x2bc26286db001a 0x10dc36f856d0eba 0x137a0a5c66b0bba 0x9ac0eb83ef0012))) (q (q (w 0x19f437783650a76 0x55e2ee856d0cd6 0x26e42d682fb027d 0xe40188167048e) (w 0x34335867d0776 0x1b7c2ee856d0eba 0xc605784370db6 0x21f41f7807b0c5d)) (q (w 0x340ab80310c2e 0x2bc26286db0026 0x10dc36f856d0eba 0x360a5866b0bba) (w 0x16b418b844108bd 0x2bc0a5800d02ee 0x19f43ae84370db6 0x360ac85dd0ada))))) (q (q (q (q (w 0x22aa018c917086d 0x34018407b810a 0x2f8c2578088801b 0x17843278651110a) (w 0x2214257815e8063 0x1b1c18180898cc6 0x2a940fd867d1232 0x22418040af8bc2)) (q (w 0x17840fd867d0606 0xd609d80348113 0x26e4442866317c6 0x2242f080af0532) (w 0x178401a40318062 0x17840fd803102ca 0xba018c2b910de 0x1a426b402f810a))) (q (q (w 0x1ef404287be806b 0xb2460e8a268113 0x214046802c815f 0x290c321848e811b) (w 0x52e10281088277 0x55e25f84c501b1 0x340188159011a 0x596138855a82bf)) (q (w 0x59e27783450f7d 0x283c0da88b703d6 0x57e25f85d902be 0x57c456808d11a1) (w 0x12fc0ac8031001a 0x20fc26280cc801b 0x3625f8031001a 0x3401b8013015d)))) (q (q (q (w 0x12fc455400d82b2 0x226a018c8c5010a 0x342638031098a 0xc61d5813a801b) (w 0x129a046c5111211 0x229a057c1110792 0x36209dc4c50572 0x4ee09d84830572)) (q (w 0xbcc17880470729 0x12fc09d4159857a 0x12fc03d889a8277 0x1b203dc4c5098e) (w 0x1b7c21b889d0956 0x3426288a7105e 0xd14453400d8276 0x1b4070803082bf))) (q (q (w 0x10dc45683450112 0x36436f8085019a 0x12fc09d800d0906 0x3361d5882e801b) (w 0x3e00c8015001d 0x2e9a00ac5bb1311 0x15040aa4019823e 0xd3c538413b88fa)) (q (w 0x131c419800d106e 0x146c05386ce82ab 0x131441740a78a1e 0x1b6c558894a82ef) (w 0x146c05387d30d86 0x131c41987f10a1e 0x23c40aa88410db6 0x5dc006883708d6)))))) (q (q (q (q (q (w 0x144c2b740a794e2 0x55622c844f0ab6 0x13220bbcb7d00fd 0x62e2418551014e) (w 0x62e0c58af9107d 0x1f4c0c684ef135d 0x111c418418b8316 0x12e40c580a7107a)) (q (w 0x62e420818b105e 0x1ba20cac3c50861 0x4ae1bb85470256 0x15841fa81751205) (w 0x2c7465041978ab6 0x67e1a2883e8333 0x2dc20c5c18b0f6a 0x6c641781a585da))) (q (q (w 0x20ca0e0c18b123d 0x29c41e818b034a 0x20ca0c5c1c1105e 0x69441e41c1897a) (w 0x12e441841a5814e 0x20bc02088308387 0x72e02084468393 0x73e41b800d1079)) (q (w 0x18e20e9c0a71079 0x22820eac61b162a 0x148a0ebc8e30006 0x200c25b41e9867e) (w 0x7a40fac0410006 0x8c15380d083ff 0x1bb40338ad30752 0x234499842906fa)))) (q (q (q (w 0x10ec0eb84a3094e 0x8ac05783110082 0x2b72046c5190b22 0xa9c10d894905de) (w 0xea401180290546 0x10ec0eb806715a6 0x14642c883110082 0xbbc0c940238856)) (q (w 0xdf459d84e915ba 0x27f401180510e2e 0x10ec0eb842b14be 0x16440bf83110082) (w 0x22a40ff808d0a32 0x8e020800303ea 0x200c51c86b303d1 0x8c0e58a370006))) (q (q (w 0x10400184970d1a 0x23629e8bc48047 0x2e1a068c5bd00f9 0xb54080419384c2) (w 0x72e16a8bb88203 0x227a00dc01b006d 0x87a01bc8a5001a 0x1b20f4c5d70552)) (q (w 0x89c4c541f5861e 0x18f447a85c9017e 0x1b0430d86190d7e 0xd1465f8128817f) (w 0xafc44c81f500da 0x240a094c0d903b6 0xa0c1c741f586ba 0xd4c1ac872e83ff))))) (q (q (q (q (w 0x1c379870b022a 0x38c48582e2800f 0x8565df836a822b 0x193c0ee82430b09) (w 0x6b42fe863907ca 0x1174163821d0746 0x1a452c81e9150e 0x82c2ea868d0552)) (q (w 0x87452683e483d3 0x86e1aa8386842f 0x1f6a10ec4c30251 0x1f7210fc003010a) (w 0x22ba110c7db010a 0x129a113c037010a 0xda116cbeb0eaa 0x227c44c80230baa))) (q (q (w 0x163c10f4023806e 0x174c0f5409f813e 0x92e1a288ea8487 0x171c4928521192d) (w 0xc9c29b81dd107a 0x28441c2830111b2 0x23aa12cc81d085a 0x12f446182590686)) (q (w 0x21b445a81270d16 0x42c17a4259805e 0x484065410b83c6 0xfc2065c32d0966) (w 0xce20f1c0f301d6 0x1b445b4261812a 0xfcc23180b484cb 0x6404088fd07f2)))) (q (q (q (w 0x2e005800901e6 0x11640b3852502c9 0x22dc36f8a0f07b6 0x22d40f888ab100e) (w 0x2d650788b48033 0x2c4415e815d034d 0x6605a801904ca 0xdbc1b880ff0fb9)) (q (w 0x11640ec855e81ff 0xfec50282af04e2 0x1acc33f86df071e 0x22dc45a81f11156) (w 0x6443080ff02ba 0x7c445580b509de 0x22e439f88b6816b 0x201c00c8861016a))) (q (q (w 0x2d61a288b68033 0x22da00cc0190f7e 0x3fe40383750d36 0xc3c1408285132d) (w 0x201c29288b682cb 0x59431c41679172 0x7fa0d3c5d70546 0x3540f280570206)) (q (w 0x1b6425b8897115e 0x3fc40385d7116e 0x59c41883111172 0x24f207fc2650032) (w 0x51a0b3c8990252 0x13a457a41478546 0x99628c893283ff 0x1bd2133c02f088d)))))))) (q (q (q (q (q (q (w 0x1acc0c54269808a 0x9be2908a2284d7 0x70e0e982670385 0x12f44198b9f00d9) (w 0x70c4178a1b0c7e 0x20bc017883f1062 0x20ca133c18b0386 0x20bc0e484bd173e)) (q (w 0x20dc006883d0386 0x1214243896884ef 0x9dc41984590ab6 0x20bc0e881c9097a) (w 0x20dc006883d0386 0x2e6c41f821904ce 0x9de0e889c884cf 0x15bc2fe84030345))) (q (q (w 0x14740e8845915aa 0x15c4415818b0a26 0x19bc0e1883d04ce 0x9742ea8c3e8347) (w 0xec1df84030ef2 0x15c42fe85810b06 0xa0622c8ad484fb 0x342b686110345)) (q (w 0xe8c13b41a3907e 0x169c1e0866f0b02 0x1a1c41f81a30ada 0xbc44144277801a) (w 0xaec12a86b91476 0x5c350813b0502 0x17f4304860706fe 0x62c29087d304ee)))) (q (q (q (w 0x169c2d483d103ba 0x1fc441f866f0346 0x1a1c2b682670432 0x5e0e0800d107a) (w 0xc042d18c4d0965 0x1a1c28788331776 0x99c09384bd0277 0x108c03f41a3802e)) (q (w 0x56422c851d0772 0x11c0e089970a42 0x20e45cd8903132e 0x163424b82671056) (w 0x20bc10c80170b66 0x3441e818b0386 0x124a13bc1a31052 0x15bc12283a50e9a))) (q (q (w 0x14741408c3f04ba 0x12f441984590a26 0x9dc35c835b06aa 0x16cc0c581a31052) (w 0x342c6883d002e 0x70c417882b1072 0x5e24b82670ae2 0x7c05483cb00d5)) (q (w 0x1bec2488ad307c2 0x91427683a51616 0xa0461f825d0ade 0x144c28e80a7107a) (w 0x20bc415883908b2 0x20dc30985bf0386 0x5c2b882670382 0x20dc3098b4280d7))))) (q (q (q (q (w 0x20a409287d28347 0x143c0d1835506ae 0x7541dc8c94824b 0x184c2df84590347) (w 0x184c0d141d5906e 0x1ac0ea81c08347 0x5e1338017024a 0x1ae1d2845107c1)) (q (w 0x49658a82751929 0x7062c08b390b05 0x20c200bc0170315 0x70c417801705da) (w 0x694417401783a6 0x70c0d841a58386 0x11fc09684b28363 0x11c481412d8d16))) (q (q (w 0xf042044047932e 0x9f403586550cc2 0x179c3098ad502aa 0xbc418882b106e) (w 0x144c287883f0cde 0x15c42ad85210fa6 0x210422c801709ca 0x20cc41e81d104d6)) (q (w 0x7560e1882f034a 0x11bc02280e31905 0x1ac2488ad30926 0x1ae22c83a508e2) (w 0x265c41481330275 0x1ae42d385b103ba 0x1a1c03581550c22 0x7542c6856d07a2)))) (q (q (q (w 0x14843e980a703a2 0x20ac10c84590ab6 0x69441984e50ae2 0x70c417802f1062) (w 0xdfc210826b1082 0x20fc00b84fd0a12 0x55607081688277 0x139410c813b0f6a)) (q (w 0x1b40e1882f002e 0x16d40e74017907e 0x4ee00b8835135a 0x125c09d81c903a5) (w 0x6c441941a58386 0x29e053883d08b2 0x271c24580df0029 0x12f441984ef089e))) (q (q (w 0x29c1f083e7008a 0x69441881c3105e 0x20e400b88350276 0x3340cf87b50316) (w 0x5600b88350386 0x7c424180850251 0x12c11e4017810a 0x27c58c811a8097)) (q (w 0x200c09485510a4a 0x1f6a04fc4bd002e 0x40c08788a9011a 0xb6c1b182510936) (w 0x35c06e809f002a 0x1b8443b830f112e 0x2284009869b057a 0x22641a280890046)))))) (q (q (q (w 0x1ea00bc4bd002e 0x12f400b82010aa2 0x29ba00bc06d0986 0xd4c482402388e6) (w 0xd8432581e880f7 0x8ea044c20b0d1a 0x7c134408d8b72 0x1f3204fc3e707c2)) (q (w 0x276c42f408b8116 0x5c0ed8860814f 0x1c4407f8860819b 0x8e400a40df8d66) (w 0x6e036801a8237 0x30fa036c127027d 0x10209dc8a914d6 0x124020418b8bae))) (q (q (w 0x520cfc8ed0093 0x2c441b1407180e2 0x2920d2c2bd002a 0xad419b80bb0872) (w 0x62039c073048e 0x3843e640a5897e 0x1a3401780a48363 0x12fc1a78018814b)) (w 0x5c44d868d006e 0x13140ab802d10be 0x1c3814a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,139102516093015),(2,88859811269310238687559699),(3,17614015394803177156301048845757890564),(5,67707963290056719189737605),(6,2040039),(7,14631420108),(8,8264934065977940910215),(9,163),(10,1376296),(11,16980385847),(12,14362280022),(13,52),(14,269902968825057839341090422788),(17,56630687481875),(21,896276805966422054),(22,136903426236500),(23,712789),(24,454910295165706260),(26,3726494533608741871633),(27,116556286443604),(30,138548264181897),(32,66527433515093),(35,4464391319804625461255),(36,9371981886636100870229),(37,57177222029319),(38,436899746758778909),(39,123154966773841),(40,14647106643980540108804),(42,15436669071),(43,544965795038674966),(44,262471701295256264959789809668),(45,7181353014),(46,609133602644171254339820191764),(49,9445881518899636953303),(53,17282032991171654906570473737214771253),(54,118209782120584),(55,272378849014286535341637959696),(56,9195020328),(57,6383285097968618750085),(61,3209999211993493839903),(62,6752080345311889571927),(63,3911124121526621863942),(66,16979255381),(67,67707446749697457930748040),(68,8449153765298110013457),(69,1135023664799686749),(70,59380540940373),(71,69825901346903),(73,140200014921887),(75,3099219652963989602310),(76,77078097766906256881344662),(77,16913195104),(79,123616502338688522714783762),(80,76775866388575340004229286),(81,614092012668444265344075858053),(82,2039893),(83,7822239228153448603702),(85,3099179117818564100100),(86,495455339618607121),(87,51682885427207),(88,4990022472859353824103123864969254),(89,4538376475924081524780),(90,14362583126),(91,97926828761958442332684358),(92,38387305919407849816096774),(95,1416262034386604003983869871148015184788234271),(96,1153025970695061649),(97,2150170652589545835751205056823317),(98,1134990129024237622),(99,4464530930843183751197),(100,42374213577182033815137242367451644038),(101,4990076945549982334363380362035355),(102,139103322161238),(103,4685896363877215756310),(104,6752080354657738408023),(108,16913187028),(111,140204712837206),(114,314470017726174489085523312654),(115,3099179116718851145732),(116,4464548966682304356381),(118,4685936896273862246447),(120,959367336615452819),(122,5172618633494152180603390147264674),(124,42374213577181429352227435052864430230),(126,164714279949929981244350774278580162674692),(127,117656200593463),(128,7822122130718134927413),(131,1787980734951317508),(132,9798992004),(133,2066283061725517570055),(134,544965795038601235),(137,131407076188334),(138,46733002711045),(139,549493036447866899),(140,17114259603),(141,1044931881580167208),(142,1139547060669759608),(146,4685968447862754123823),(148,1013427578130604118),(149,1148536113151058067),(150,999917328065290387),(151,1139537163924217958),(152,5152301558848911588035202345189511),(155,1139533865389334624),(156,74962182506742967994728631),(157,76775276002623161105023024),(158,9150296695278269636637),(160,122106193754026809466961970),(161,4501284809600976281629),(162,7181500513),(163,468430991464456233),(164,3837283092687923503141),(165,1040432130444902532),(167,53500944979185885357678734),(170,414377898720796701),(171,2064633),(172,212951378718400715111855800341),(173,118211661455526),(175,14228365396),(177,544994385696464934),(178,544996581498593327),(179,117661972242518),(180,414377898720796692),(181,53198529038822694076924040),(182,999920074226901139),(187,32040334690470204018950150),(188,57180846399558),(190,60479649480745),(191,69824827285535),(195,12282282143),(197,66526292647977),(201,4686017986905208365093),(202,4058747618660136378382),(203,36573585126067982062493727),(204,31435023072789718611910678),(205,17614035657403322253988199937570127876),(206,140200014921878),(207,9372063008604333727829),(208,222108194734179),(209,572014334193565743),(210,756661365938495510),(211,4464472384048028049449),(212,69826370822199),(213,4685936895723972141087),(216,1134992873709019157),(219,262471399174598936929398964252),(221,3984965149814423920645),(223,10773348923201055662084),(224,73753182904656193364574342),(225,2039935),(229,954848892909838389),(235,66527634841684),(236,711654512695975969),(237,16980385975),(239,571987392802971689),(240,100615448461398),(241,923326994590113926),(244,9076829475103979151377),(245,468429892758446116),(246,572016533283668015),(247,10847144907794660253702),(250,4686017960517264728086),(255,2150175606465101724096830399414301),(256,1139547059529613432),(257,69825498570814),(259,66524144902180),(260,1035923583082487942),(266,17614218290706688381977924330357768212),(267,40878588655868438485289966192516472840),(269,21103644531930654356122563617545666566),(270,123709420413014),(271,1139497575264215070),(272,1139528367697281054),(274,609131485068614060672138862687),(275,9335088446873300566118),(277,51682885427219),(278,574473998380395573307746213910),(279,56630687957060),(281,218259904036963),(286,57179302404103),(287,2150173129678587115110931150110740),(288,9408965503957450809503),(289,454914145603887140),(293,16644284536),(294,3800281511003427250198),(296,454894352381419561),(297,860288146155643045),(298,102266259734690),(299,547233879157993619320214716549),(300,1116958683990245407),(301,53331011903495),(303,9408884439714182652111),(304,9334782171858378825871),(305,1117009815576559736),(306,572017632325853206),(310,17046528094),(311,69825498406943),(312,1144031963700273247),(313,118209782366367),(316,31435281412775142526058503),(319,140204712902839),(320,66527836340321),(325,1148522920622260386),(326,138553901129833),(331,688320656035441644330211852306),(336,232759024621416237632183123972),(351,1139528367697477686),(355,74962403858596472123891729),(361,9335097462319832473764),(363,1148557007630491810),(367,4021840609816753848364),(370,4685896367175817945126),(371,428359293447726618612752400430),(374,8120885333),(383,495453140394188877),(384,104465886920854),(388,391847256200241171),(389,8560329705974398378119),(394,463021614547717266309927780396),(400,140204712779959),(401,1153022120793710737),(404,32946955232168386186657838),(410,73753035317191154599231637),(412,139099899183261),(419,55531042111558),(421,140204712648866),(422,4685941425714630418487),(423,69825901371479),(431,544991085953720361),(433,3800281511003225923606),(435,729670561345708175),(436,2843685336058022055627456380971875803604467846),(438,9445881505701604614294),(444,2150145887743097877278850109644806),(446,980486898419909052674674737193),(451,21103644531929143198848045331077283846),(452,14290539747243178506192709895837499396),(456,252230719479586836),(457,32039855016569794759639046),(460,216060880781411),(472,31435871780643096209276935),(473,105014233391261),(474,11953940565911115702276),(475,50583239565331),(476,57179973738535),(478,131402243891334),(479,116561924366468),(492,126457663250566),(495,1116980128896811128),(502,15053020595190753755202),(506,436899746759041055),(512,436896997979717663),(514,9408979025751449460898),(521,5192928284428571879603474630172792),(533,8523538511),(534,105015642783906),(535,1107986125593690175),(537,1884323),(545,8191322758108935544991),(550,4464566959640202780692),(551,69825498677327),(553,9408825870374541697174),(559,74357129229051205103542439),(562,15034097808),(563,1071984270166769830),(570,118209782268051),(571,499956738612125764),(572,4686022491057880162372),(585,98531291680774055686422596),(603,140204712976546),(608,53331615809567),(615,9371648620262064889941),(616,105014904504479),(617,139654017433791),(618,9408911456361728368806),(619,3726494533608741871624),(629,2109620692289712716714784967737380),(634,1153018272503029917),(640,136354743648361),(658,140204712468642),(661,76776124165530535678369845),(666,2555846082063747991168796903096350),(693,11678269597),(695,272378244403847823530423582786),(712,69825297080375),(717,53331481591837),(718,131407277514886),(725,9371648620261259255829),(743,544991085618315332),(770,1639370194458083372),(784,13503584176538181550126),(790,131407076245678),(845,16979968162),(855,1076464776828543126),(875,463904850171043881),(885,1769950938648330244),(886,1787965337157812228),(888,1751958533056086060),(889,1823994134176776196),(890,1842008532686258180),(896,9408663734191759048854),(900,3252503),(904,17114833079),(912,3252519),(915,3350823),(917,14352044320389790793794),(923,3350833),(932,3252549),(935,3252551),(939,14610298737421724516418),(941,468427692728123400),(945,5963300801718105682453764661116934),(956,32946918338680239438708780),(960,1143994578694602878),(984,15053034108739421585474),(1011,77078245444448234050519202),(1017,69825901404230),(1030,77380661434359820144066734),(1032,123314344747336099095494722),(1034,123159665344633),(1046,3984965149812410720297),(1053,906210193905181372408134221865),(1059,3837377668281105031209),(1066,59380607868999),(1077,6752183940747769995358),(1083,67),(1087,69826371084375),(1089,549493036112338997),(1093,4686017978109585170463),(1097,382836208453361693),(1099,66524144902164),(1131,631424986976103888759909769366),(1146,69825297276990),(1147,56631157776406),(1148,131401304367238),(1153,544969643463712790),(1154,3210012722792375951391),(1158,83021986971678),(1170,17248010360),(1171,1148518521434792086),(1172,139103254085660),(1173,1148536114761842847),(1174,544965795038658580),(1177,572017632124526614),(1184,252231819058339855),(1188,262470492037476332793191841836),(1189,140754602557599),(1190,1148522370866495638),(1201,116010759012502),(1202,9335052421375286984858),(1212,572010484829126688),(1213,8560320698775009263749),(1220,32039670540121858879045636),(1223,9002970490152766570589),(1224,30790016999460),(1225,6715317451105015078933),(1226,1139531116677685405),(1227,279253966913970214),(1232,131407076245671),(1235,436895898602479645),(1236,743124728398888980),(1237,454917442998018089),(1239,6510313504),(1245,3394583746320766631956),(1247,1026920776303419446),(1251,55531511914516),(1252,57181114777668),(1253,1116992766971650089),(1256,139104864895004),(1259,9445872513899338244253),(1264,9408965508355497320607),(1269,66527366406229),(1270,9933226007),(1271,8265069183311872639112),(1275,9335169516062693638264),(1276,436900846605951005),(1278,6510329888),(1279,6510329948),(1286,4058752127208035762198),(1288,1040432130780577942),(1290,113260906135695),(1291,9003056068993060732965),(1297,69825297080351),(1304,495453140528439334),(1310,4058752127206894788649),(1314,463926292661051433),(1316,55529028624425),(1317,8191340761509711290518),(1319,609136323133165828765366542398),(1322,1130507972356915350),(1323,468429893093924934),(1324,57179168186376),(1327,69825498677335),(1328,8486204891529061244949),(1330,8412417914134711410709),(1331,140200014921894),(1332,1144039658134085701),(1333,1035944471051493460),(1334,1783520567308533806),(1335,56630687973398),(1338,124807321936022),(1348,81917374799922),(1352,633902378470275651570681495719),(1354,139100435169308),(1359,999899734335545494),(1360,48851238468251133071118254148711137285),(1361,8191286718314182787217),(1363,62568921720526025079791752),(1365,138548129177641),(1367,57179973722149),(1375,32439351549972),(1376,138553766617157),(1377,2576128490155799620174094440783916),(1380,1153061706769121439),(1381,454894352247177257),(1382,69822218338743175975985174),(1385,57181114761224),(1387,3209985700644520271879),(1388,7822131125818600448055),(1390,69825498669118),(1394,436899197338517535),(1395,1116994974048518160),(1397,69825095983126),(1399,53332421550148),(1403,105011816611870),(1404,140204712845471),(1405,3837386691973973729321),(1406,572017632325591071),(1408,15089819494550180372486),(1411,1148557009710989502),(1413,53332018831392),(1417,9408965508355497582782),(1427,1135029716073299998),(1431,8523702366),(1438,54432000286740),(1441,69826370846779),(1444,1144052854421200991),(1445,122408425186410819356295234),(1446,119688342092277903713206338),(1451,118208171507848),(1452,3984965149814424215629),(1456,1035914784237543454),(1460,88859848090739691953127463),(1468,1148557009711120574),(1469,122602056810576),(1470,6913015887),(1473,53332488200209),(1476,14295171158),(1477,53332622434321),(1480,53332622417937),(1482,69825498177565),(1491,86321730297989),(1507,252559716987521837668862312452),(1511,81921736892469),(1514,74357461301979076927676551),(1518,7932955736241568268438),(1519,752158319288533062),(1520,140200014823574),(1525,3468379729814993813526),(1532,86321730224261),(1547,391843957598109715),(1548,13503584176538181550119),(1556,138548129570897),(1559,2150158272886700134584118252052486),(1562,140204713033911),(1565,2028404385377269767271806780194822),(1567,60480119644208),(1574,118211661512887),(1582,119687567288493311217205314),(1594,118209782268063),(1596,1108003718115508390),(1602,468430991934283783),(1605,118210252169382),(1611,572014334193680422),(1621,60480119504941),(1624,262474118076930293647676858374),(1631,382836758343491613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22a400684330a49 0x29426281570386 0x2034147894a8393 0x43c1a5822116f2) (w 0x22a433d81c9034a 0x34219801b0386 0x55c36f84bf0032 0xb442f868d006e)) (q (w 0x2e2200cc4c5014a 0x8d400a402d8a32 0x2960878bea806f 0xafa055c0250155) (w 0x1fa0abc8610006 0x2320d2c159008e 0x48404c401d803a 0xbc0eb408d8d06))) (q (q (w 0x70e09782268133 0x18a0e4c65908bd 0x17cc05940638d06 0x73e34f84048167) (w 0x1ca0a3c5c1028d 0x3409c40098012 0x1ce1cb80c2801b 0x492040c08104ad)) (q (w 0x1a0407c40c384f6 0x4960d9819a81f3 0x1a098c09d0261 0xac400a400790ee) (w 0x66e15980148273 0x520e2c1c50029 0xadc00a41d1855a 0x7562ef801483a7)))) (q (q (q (w 0x5203cc0790029 0x1d400a407780ee 0x75e114801480eb 0x520f8c1f30029) (w 0x7f400a41f383ee 0x7ee0fd801483ef 0x520e3c1c70029 0x88c00a41cd839a)) (q (w 0x7e60fc801483fb 0x5210cc2310029 0x82c1044015846e 0x82e10585e68413) (w 0x18e442a82a70c09 0x5c09b42218852 0x11d40844223892e 0x1a2c63c422780ee))) (q (q (w 0x761e2801c8453 0x20c0cd80750175 0x67432f80f880eb 0x204207ccc4d17c2) (w 0x66e2b0855f0a3a 0x1a418682a909ad 0x197402a80ca80d3 0x6240c2864d0cb6)) (q (w 0x1a0c2a3845311ae 0x7ec53340cb8242 0xd443318a4e830b 0x2b340818301060e) (w 0x21ba118c68903f6 0x125c118815782ae 0x8d62968313061e 0x9c411bc4c30fbd))))) (q (q (q (q (w 0x1f5c02087db0462 0xc3c18982350baa 0x1f6a11ac4970d66 0x8c42968271046e) (w 0x2a8211bc4970d66 0x1c84083800100ce 0x284430d8a6c8003 0xdf443f8aeb0206)) (q (w 0x14b4511826d0002 0x617580130d66 0x4083c21f0fd5 0x17542158877046e) (w 0x41c44581568003 0x8d417684970002 0x4be09788da8003 0x41a000c001092e))) (q (q (w 0x6000808f0a5a 0x322a047c025037d 0x15b405085a90532 0x71410c40a183f6) (w 0x7e409a8300820f 0x38e0718bc6826b 0x40c09381f510c5 0x48c0fc8be0837f)) (q (w 0x15b40e6897a8247 0x6fc3ef41f583aa 0x87e0fd8226837f 0xc0418382530029) (w 0xc040f88254802b 0x89e380828b059e 0x6446181371189 0x2211ac497026f)))) (q (q (q (w 0x1dc08340098106 0xb4407a81090272 0x7ec32886630cca 0x24b2041c1850246) (w 0xda2013c029004e 0x91c127865f0cc6 0x20c0c2812303f6 0xda014c3710d02)) (q (w 0x202c25b4015802a 0x30d45488c8a806f 0x38427789ba8107 0x4d207ac1b50626) (w 0x32fc3e7410786e2 0x5c0ed885e830b 0x8e60ee8056846f 0x19bc30481c70b05))) (q (q (w 0x1c403b8108838f 0x4d42ce81c880ef 0xe0c493892b13c2 0x122404f423b8a8e) (w 0x91644b809f81b6 0x21dc2b084c11022 0x18541f6424f88b2 0x139c276809f1956)) (q (w 0x5cc1a983f501fa 0xc3c08a845910ee 0x65206dc89701b6 0x2c042ad88110c2a) (w 0x240c023817102ea 0xc3c43b889701b6 0x1ee206dc24f08b2 0x1f5c22c80a7009a)))))) (q (q (q (q (q (w 0xa54645404d90c6 0x3f661a83710c5a 0x2be41a2804d0642 0x2e2c28780c8809b) (w 0x8ec3f580090f56 0x71409c865f0236 0x42403b8227129a 0x41c08c8127189a)) (q (w 0x134462886f06e2 0x36a004c0130d06 0x73a026c7c10f8e 0x32fc02640c98026) (w 0xd1400d85d5061e 0xec45be8392809b 0x190c237846d0922 0x1ebc4d384ef01c2))) (q (q (w 0xaf402687df0fca 0x2be400d85d5061e 0x93a026c009068a 0x23543f187c5031a) (w 0x2be41a2804d117a 0x136004801b0baa 0x235c02a865d0119 0x1fac1bb81210312)) (q (w 0x238c46d80db164e 0x1acc004804d118a 0x2600d85d50d06 0x49c084807717f1) (w 0x231457c87de809b 0x1960328a58811b 0x322004c4bd0011 0x1ef40c689fd0a1e)))) (q (q (q (w 0x226c57c83450fb6 0x7c49641078012 0x7e0138ad30042 0x12f40048107114d) (w 0x229a010c8150013 0x4a41768107846e 0x4a2004c0090042 0x81a010c2ed097a)) (q (w 0x5c608d8115835a 0xb5c03189d7001d 0x18e00986d90d3e 0x5d645e89eb1155) (w 0x1bb20cac2ed0251 0xef2086c757021a 0x28542d485ad07aa 0x21e03c8086839f))) (q (q (w 0x7ec093821f0029 0x87e0ea856d0616 0x2400984b710dd 0xdc40fd8c8a846f) (w 0x264211bc009046e 0xc5211dc219035a 0x59421485ff0c02 0x74461f863b04aa)) (q (w 0x17c11d829f0272 0x2b042e78aef15a6 0x4c22c84b711a2 0x8ee43b830f0012) (w 0xbd44cb8173049d 0x172129c2bd061e 0x1fac5938b5701aa 0x95e17a810304a6))))) (q (q (q (q (w 0x12dc0ee81d711a2 0x1a0400986b30476 0x7542d982bd061e 0x16cc0a284590012) (w 0x74c04341d7846e 0x65c0c7808b0f56 0x11643f581cf049e 0x1da043c5d5028a)) (q (w 0x32fc0b887cd0256 0x21c564830f071a 0x75c340856d04be 0x4c0048237096e) (w 0xaf41878256810f 0x8ea095c4590baa 0x2b4c02f812b03ba 0x12dc04388d11582))) (q (q (w 0x4c35985d5028a 0x21e11b80090d02 0x2312095c013096d 0x240438037806e) (w 0x8600d8021102a 0x21e00984b70011 0xdc40fd8c8b0051 0x2bc1158bc682e3)) (q (w 0x241428d80a506b2 0x2be1e4823c814b 0x63e39080050dd9 0x860108087114d) (w 0x1f9a043c01302e1 0x5c612383810d5e 0x253458981130391 0x2f82089c1710602)))) (q (q (q (w 0x2a520b8cc351342 0x143c2a289f901fa 0x73e1e5825a81fb 0x20a07ec0fd0191) (w 0x3f43eb86d915ee 0x20e57c86830d66 0x2be43f080630f5d 0x165432189a701b6)) (q (w 0x58c1a88b790c22 0x1a0c0f286d704a2 0x21406f83130bae 0x232403187c481fb) (w 0x175c127835f031a 0x2be407e87e311aa 0x37c041808501be 0xcd2041c021010a))) (q (q (w 0x194409f80d51352 0x1eac53a803d0576 0xdc40938119033a 0x2914468886f03d2) (w 0x82c34180210626 0x205401080830d1a 0x24b2042c08311b6 0x20444a48b01035e)) (q (w 0x13045858ae50aba 0xd4c1ac817302f6 0x79436b824d02c6 0xaf4189810b10ee) (w 0x214010808311b6 0x1fac06587cc81fb 0x1acc59380b1134e 0x1b5c1a881e50d06))))))) (q (q (q (q (q (q (w 0x8404183130bae 0x20c46d80fd010a 0x73c00f8006810b 0xc4c2eb824d0dae) (w 0x20c04280d88163 0x15140b888c48107 0x49c0ce865f0226 0x20c1b881750026)) (q (w 0xd641bc87c0810b 0x231404680630216 0x1b5c15e88bf10f6 0x218c12888bb117a) (w 0xc4c0418175010a 0x20e25e80638042 0x652042c2930411 0x4ac031c0630106))) (q (q (w 0x3e2046c86f0107 0x52a065c12706e2 0x1f3408c8be1174e 0x2c9c5c589f90f56) (w 0x20c46280cb0a1e 0x23409380630d66 0xb6c2448148811b 0x65c15e8313112e)) (q (w 0x238c2eb845904a6 0x32e04680210106 0x23440f483670f55 0x8418980131596) (w 0x62465f87cd057a 0x20c3f583770242 0xc4c03186810196 0x18c01b808d0042)))) (q (q (q (w 0x32c0958b268043 0xdc01080630d66 0x2054010c4bd00c6 0x8600d8021032a) (w 0x63401bc3450f79 0x1f6c44d802113fa 0x324287802115f2 0x18e25e8021114e)) (q (w 0x2052010c021020d 0x212010c02100c6 0x90452a805380a6 0x21ba031c11f0312) (w 0x12e4010408386e2 0x23607d8108810b 0x2d24093836f1495 0x27f4287834510de))) (q (q (w 0x36c3f640c9810a 0x2522065c8a911ba 0x184c0d181a91956 0x14743ed87e31616) (w 0x27f422c80cb0a42 0x184c34a86bc8197 0x23bc46d84e306a2 0x4844ca81511496)) (q (w 0x158428784e50196 0x11f4265845913fa 0x3260a280c9010a 0x3e6042834511dd) (w 0x1ad410f88830fad 0xeac2b787e10466 0x2d343a78493090a 0x163424b87db09da))))) (q (q (q (q (w 0x148428e84590d0e 0x4841d98a4a81f7 0x1584287814501f6 0x132c22c80f913fa) (w 0x22a2064c0c90026 0xf2c00e40fd899e 0xaac1d587f300ca 0x68c61f8cab0ade)) (q (w 0x1f1439b809f0c26 0x116458584ef1022 0x28c40d48b68803b 0x1de44a487270fe6) (w 0xa0465584f10f62 0x227c53587bd0186 0x3f428e801d0276 0x51422c89fd0ac2))) (q (q (w 0x1962658085003b 0x30e04280fd0ac1 0x15b433781cd0669 0xd1c3e18b5703aa) (w 0x44e045845909de 0x217a095c1fb18e9 0x354095813b912e 0x8941e0811316ae)) (q (w 0x2f540a984b300ee 0x25940a280fb0242 0x158428784e50116 0x132c22c80c313fa) (w 0x4c032868708fa 0x12ca032c8770192 0x1a2c1e981f902b6 0x3ac07987808187)))) (q (q (q (w 0xf941e0812c8193 0x322089c05f00ee 0x49c089813f0186 0x13b429a80db10e2) (w 0x108424b88a911ba 0x214266850f08b2 0x1a2c093805c8187 0x32c30987d70ade)) (q (w 0x1484266850f0fc6 0x204404f89fd09da 0x32604284590ac2 0x11940a7816b0305) (w 0x3cc0848131013a 0x4840b6807716ae 0x143c21085510192 0x15840a280c309ca))) (q (q (w 0x4c04289fd08b2 0xa0420881b6813b 0x514061809d14d6 0x21dc4fe8561099a) (w 0x27622c815d0842 0x93c534821f10e1 0x1d5c29a874f0926 0x27f42b084cd09da)) (q (w 0x1a1c2c68459092e 0x16c2061c08511ce 0x258c33184b30882 0x1a1c09381fb0452) (w 0x30c45440cb87a2 0x75443240c3810a 0x184435a88830b4e 0x15bc11984690cc2)))))) (q (q (q (q (q (w 0x2d34090805d0966 0x66c27680fb013e 0x143c343858d08b2 0x7bc4cb40db899a) (w 0x1d4430d86b90e4e 0x104424980450502 0x116420581790eb6 0x36c42f81b7061e)) (q (w 0x158426681450186 0x16341e880cb13fa 0x108443b8497013a 0x1582022c45902ba) (w 0x3f44d7409d848a 0x2f3c5ab40c3810a 0x484259847f00ee 0x143c06580fb014e))) (q (q (w 0x11642b089fd099a 0x133400e83d10d0e 0x21422c89fd0ac2 0x114061814510ee) (w 0x322007c065001e 0x27f4289851d01f6 0x15ba022c4590ac2 0x19630981a30ec6)) (q (w 0x219c064c36f0269 0x225c01f845900ca 0x1dc2018b5703c6 0x78a032c01302da) (w 0xb0409f86f5007e 0xeb4242856f0282 0x1634343849300ba 0x4840b6807700ca)))) (q (q (q (w 0x13942878497008a 0x2d343a787211696 0xfb422c8561013e 0x27f428e84030a26) (w 0x3e40a2801310ee 0x1cac3b084f7001e 0x158428e8513028a 0x100c22c80f913fa)) (q (w 0x11643b815d001e 0x1ebc04e812b0f71 0x14842b0887709de 0x2b0a02ec9fd08b2) (w 0x35c14b82db0372 0xaf400f83b5112e 0x1ef409580a7061e 0x1634249805d0fb6))) (q (q (w 0x1c243a4874f003a 0x2d34289852107da 0x11644fe85610a3a 0x51443b8085092e) (w 0x11400784030186 0xc14168804c801f 0x42200ec68b026a 0x3ac079807f007e)) (q (w 0x2a54437403f81aa 0xb9c216404582ba 0x1b0434c82030c36 0x49c00e83510d7e) (w 0x9b427684e7008a 0x4c042800f0aaa 0x2b4a022c0f910ee 0x1bc44b80a90912))))) (q (q (q (q (w 0x80c30c835b0c72 0x1362aa85910ab2 0x1761ad81650d81 0x114122804d1021) (w 0x1554136855910ee 0x11600780f9010a 0x11c08280e3112d 0x33c0b2861d05ca)) (q (w 0x1361878afd06ba 0x12ca032c11300d9 0x5341e080d30cb2 0x17c03b83e508fe) (w 0x1943eb8b570242 0x27fc28785570a42 0x113c24b805b007e 0xe94569403f81f2))) (q (q (w 0x18e40378ac30152 0x2761aa835b1956 0x144c29081a50d72 0xc3c43b84970aae) (w 0x3e401f89ff089e 0x2b740238c2e807f 0x2a6187835d112e 0x3c0228145007d)) (q (w 0x124401386ea807f 0x11c14b81590e0e 0xedc15e830f10ee 0xfe01f815e804f) (w 0x11664581f10d35 0x21c40c688ef15ee 0x30e00980850f9e 0xb842b681d5142d)))) (q (q (q (w 0x19bc2b7861310ce 0x191c1d183a5137e 0x269c24889c710de 0x147443b87b91326) (w 0x87c5b040cf8a26 0x271c1d287e10ade 0x21dc3d780e10922 0x2a8c1ec40d38d16)) (q (w 0x165c095836f0f4a 0xf041f280610086 0x123403f84690886 0x19406a81cb167a) (w 0x147428780d30266 0x155c06785210a26 0x16c00780c30aaa 0x27fa021c03f092e))) (q (q (w 0xd4405f4061814e 0x1ebc64587c304de 0x1f1409581fb043e 0x139c277812710d6) (w 0x10ba032c68b10ee 0x123408088f505a2 0x1b405d80d50066 0x74c345812700f2)) (q (w 0xce2ad844903b2 0x95403a869b1851 0xb4416781f10212 0xdbc13980c91916) (w 0x1942ad80330892 0x10c030849700b6 0x4c007803f0186 0xc3c04281848067)))))))) (q (q (q (q (q (q (q (w 0x17c5ab87ae8087 0x122440883e7009a 0x1f1c44b824501aa 0x21dc06385590aaa) (w 0x3c01f80330086 0x155c43b809c809b 0x51435c85130a3a 0x10c0268521004e)) (q (w 0x125c007803f0066 0x112013c04d13fe 0x229c09d801306de 0x1e7403c8b5701aa) (w 0x1ef40c681910fb6 0x1754007803f004e 0x122c04f848e801f 0xf14033898907da))) (q (q (w 0x2bbc1f083e70806 0x160401d83a3077e 0x139c26c40278b06 0x1a645a183190a26) (w 0xeb416f87791312 0x165410883e7074a 0x17f4013856716fa 0x51c0be82811956)) (q (w 0x15c443b81cf0c26 0xc8c3d5402788b2 0x21bc372868b03d2 0x2141898551068a) (w 0xce009868d001e 0xd1446d8a4511a1 0x5da01dc00f0066 0x16ac46e8b3d039e)))) (q (q (q (w 0x19bc013403f81fa 0x113c0d8807e804f 0x9e0e780270116 0x1f1453084ef02d1) (w 0x1a341058313004e 0x125c02d803b007e 0x2e2013c085001e 0x29143e18a6509de)) (q (w 0x3d44644043839e 0xfc01380430f8a 0x16c00780850076 0x11e44084027892e) (w 0x26ac121809f0c7a 0x234456081b50062 0x3c43b8459068a 0xcc07c849700b6))) (q (q (w 0xce27781548063 0x49c50883430f99 0xcc3dc80130066 0x3c18980270062) (w 0xc60da81ea804f 0x21447783130a55 0x11da019c00f004e 0x225c05484890896)) (q (w 0x204201dc4ed15fa 0x2724122877b0442 0x225c24484ed08b2 0x180423c8ac2807f) (w 0x26ac41681590c7a 0xec01f83ab089a 0x21dc24b81450066 0x139c013800f0626))))) (q (q (q (q (w 0x9840c4403389da 0x225c0ac83510242 0x2243d6849711de 0x65c3f6803111a6) (w 0x21422c855b0a1e 0x1aa01dc0130626 0x1ae4655856f0162 0xc41db889702b2)) (q (w 0x156c2898197089e 0xc60a2831308b2 0xcc43b803b092e 0x61201dc027001e) (w 0x125c01980310626 0x3c0138877010a 0xc60af80278076 0xce0ea868b0141))) (q (q (w 0xee24b8b891149 0x23ac01d84ef13a1 0xfe00c84bd1186 0xd6c4a083b901c9) (w 0x19940298bdc8087 0x952022c0550886 0x4c268404d8026 0x15600984f480a7)) (q (w 0x1a6a030c0130ad5 0x4c21640658026 0x1ae0098a1080cf 0x30203ac0130645) (w 0x4c01440898026 0x22e00982268053 0x27ba009c0130671 0x1941b98095154e)))) (q (q (q (w 0x1fa403c81d30242 0x26bc0c8818d0f52 0x27646187cb007e 0x1aa04fc61302f9) (w 0x1140c440a18686 0x1fa41b780a116f6 0x224c4368259024e 0x230c01d8459007e)) (q (w 0x12f447587cb013a 0x35c06e83888077 0x744030403f857a 0x27a022c6e500aa) (w 0x92c01d40558552 0x18630882168077 0x23b201dc0190075 0x116401d88b512f2))) (q (q (w 0x252c0e88064813b 0x10043f4409f8db2 0x22d4475809d013e 0x2362053c4590076) (w 0xaf458383630d02 0x9fc3f4886d06ee 0xec45a850f0a36 0x23ac053809d0abe)) (q (w 0xccc026409d88b2 0x15b423382d303e6 0x7f409f404d83aa 0x7d4026846707be) (w 0xb44fb404d83aa 0x29c4e5855f0a1e 0xec4758201013a 0x27c3f4402d88b2)))))) (q (q (q (q (q (w 0x27628c851b11da 0xd3c46c81d50459 0x32c2053c03b116a 0xca43218bc70376) (w 0x128c11585910c36 0x14044998beb15d6 0xf0c1e480a7119e 0x23ac04e88df111a)) (q (w 0xec45a88ed069e 0x22d4475809d094e 0x7ec0c340a78076 0x236405380a990da) (w 0xec45a88ed069e 0x1fa40c689d0814f 0x29e47580a70163 0xd1404f813d0f95))) (q (q (w 0x3bc0fb81088173 0x7d40ea804d08ce 0x1343088264809b 0xd3c46c88eb0402) (w 0x16205dc03b116a 0x186c17081b9037a 0x233c15e89330b22 0x23b404e88df0176)) (q (w 0x22d41e088eb0172 0x5343e540598076 0x23e43d481810322 0x14c03b807100f2) (w 0x1341ef81c7027e 0x8040ea81f50ada 0x190c275404d8076 0x2bac25185910c36)))) (q (q (q (w 0x233c280888d1266 0x16406a82d9009a 0x29c04e83c10786 0x2e4476834f11b2) (w 0x129c01d88b511d6 0xec01688b5013a 0xd3c46c80a911d6 0x23ac01680b911da)) (q (w 0x23ac058803b116a 0x86c4c8404d805a 0xaf41e482f30456 0xec45a830d0a32) (w 0x1464253888d11be 0x236408e803b116a 0x23ac15e830d06c6 0x28446c404d809a))) (q (q (w 0x47c029c8ed069e 0x22d4026886d0e22 0xb4058803b11d6 0xd0c045402d91d6) (w 0x27c3f4810f10da 0x1ea2026c8eb0206 0x1c60e980599722 0x1e40088263027d)) (q (w 0x8043e5807100b2 0x22d408787e9013a 0xec2a8810311d6 0x16603b813e8023) (w 0x4647583450021 0x2364008823110d9 0x23b4475809d069e 0xb401d88b5009a))))) (q (q (q (q (w 0xd0c209836c8023 0x374171404d8db2 0x13a43ab80510366 0x1f2c215830d09e2) (w 0xb446f888d0496 0x27fc008803b116a 0x14601d88b50a32 0x233c199806915cd)) (q (w 0x23b4492804d1296 0x22d408787e900a2 0x804008802d0206 0x22d2008c03b11d6) (w 0x136081803b00a6 0xd0c190806b02e1 0x23ac008886d009a 0x282008c02d0206))) (q (q (w 0x3bc046402d823e 0x47c0788058809b 0x130c461405181ee 0xbc45240118022) (w 0x6401d88b50022 0x1de415181ec8023 0xb7404b89908033 0x5fc437403b857a)) (q (w 0x285c16d40538fd6 0x10a02cc6450ace 0x4418782bd02ca 0x1a620684928087) (w 0x143c0ee802b0391 0x9cc099886b0602 0x22a2015c61306de 0x1efa038c011004e)))) (q (q (q (w 0x2522045c7cd0006 0x64c17140198032 0x22da046c0110722 0x76c4384097819a) (w 0x79c2cc4017802e 0x225c008409d8796 0x29e31f823e813f 0x4445e800f115d)) (q (w 0x226c00788988153 0x9c45c40b18022 0x4401088a9118e 0x218404288708173) (w 0x23bc04288b68177 0x44013889e817f 0x4401388a68183 0x31e013885e8187))) (q (q (w 0x3264558085118d 0x225a066c49907c1 0x23e0088207011e 0x2b64a483290159) (w 0x1a5c35d80730c91 0x25c4554073815a 0x33e083889a815b 0x34e2ff8b590c65)) (q (w 0x2b40428017118d 0x2644584017817e 0x1bc438c808e817f 0x1754008408f8352) (w 0x37610e801081b7 0x39625e80e3826e 0x8641ea81c50211 0x134c03b8139001a))))))) (q (q (q (q (q (q (w 0x322c23a806b0cc6 0x7ec09380cb0452 0x27a006c011010a 0x35404f40cb81c2) (w 0x1e452c87a081d7 0x3ac09f40ef80be 0x4409081be81d7 0x226c1d580ef01d6)) (q (w 0x22ec00688630972 0x38c07280c9117a 0x37206dc0db0022 0x32c49440dd897a) (w 0x218c25c889b118a 0x4dc45e8687043e 0x8d2065c0db01ba 0xbb406780cb0986))) (q (q (w 0xb72065c0110196 0x3fa055c2db0156 0x74c08d40db8972 0x40c11c40dd80f2) (w 0x1e40e9813f0432 0x175405740e38022 0x2e442cd8c5d031e 0x35407187ab0322)) (q (w 0xb6c16e81ad004a 0x32c15e830f10ee 0x39600880990b1a 0x2cc17f8399022d) (w 0x140cc8c190e3e 0x31743bf8c170612 0x63c07380ab0a2e 0x38c3d580af0542)))) (q (q (q (w 0xb6c16e81ad155e 0x29422c8099057a 0x32c43b830f003e 0x22c07b85d50022) (w 0xc24b848301ca 0x16008858d01b6 0x4418781110155 0xa44374099857a)) (q (w 0x4424b800311de 0xcc0064029800a 0xa405d80871172 0x22a002c011000a) (w 0x1acc2a8868d008a 0xbac0658053092e 0x163400280110006 0x4408a80dc801b))) (q (q (w 0x297c0dc81fe8053 0x17446882070856 0x2e443d5802903aa 0x14642c88b2f10ee) (w 0x34008858d0196 0x360088003000a 0x1464006823110dd 0x142c680cb0006)) (q (w 0x12e405a800d8022 0xa425c808a8053 0x263c5c140298022 0x2b4c23d879f0746) (w 0x175402f807700f2 0x12c3cf40338022 0x6b40dc80e31962 0x7d41aa88ad1322))))) (q (q (q (q (w 0x40c48680571206 0x22c41878033027e 0x116402188b70ce2 0xa40028b950baa) (w 0x34008858d0196 0xaf4008830f1512 0xd1404540298972 0x61c3ee8b950087)) (q (w 0x32c43088b703f6 0xa400880050b1a 0x2052002c4b9001a 0x142c680cb0aa2) (w 0x1634065800f0022 0x1efa002c011000a 0x1446d400d972a 0x264011803a8053))) (q (q (w 0x442e18c85061e 0x295c62e8b908047 0x38c3768c3b0f56 0x3540d6802501ae) (w 0x21dc16e89910046 0x4464282bd061e 0x166c05b403b878e 0x30a43d5874b0322)) (q (w 0x6e406b80e30dea 0x264401181ad004a 0xf1c01d809f01aa 0xa414680bf190a) (w 0xc3c241800510ee 0x4da012c0110006 0x3fc01280298986 0x18445ef84d4804b)))) (q (q (q (w 0x29bc506850f0c86 0x2a01dc3c711ee 0x1dc4f640458102 0x20c08c803b009a) (w 0x4bc0ab88ef0246 0xc0128005051a 0x2c0f0403b8022 0x2e07b8507027e)) (q (w 0x218445c8711116d 0xd32012c03b004a 0x55c014803b8a32 0x94002828d025e) (w 0x342025c0110006 0x130c09b80538a32 0x44002804b025e 0x2df4039404b804a))) (q (q (w 0x23c44b856901a6 0x6a415e80ed10ee 0x4418785c30c26 0x11640d48cab00de) (w 0x170c15e80ed0c26 0x120c0568011061e 0x1445788b1004a 0xcc09f405d8096)) (q (w 0x61c3df81f9009a 0x22dc338811f00a2 0x12c056805d02ae 0x2c00640338022) (w 0x9c45c5879f00f2 0x25c05680330fba 0x12c45b80250d66 0x2e008805d02ae)))))) (q (q (q (q (q (w 0xea006c19f1151 0x4bc0ab82230b86 0x1a34006801101b2 0x44002800b0012) (w 0x2402488a8801b 0x2600880050016 0x4bc0178053019d 0x14005800d0012)) (q (w 0x2c00881670022 0x2425c800e8013 0x12f43e0400b8022 0x32fc49488c4801b) (w 0x125c25e84b90162 0x2c0088009061e 0x2c25e8862804b 0x1af2005c009004a))) (q (q (w 0x1b41a880d5014e 0x16c43b815d003a 0x14bc30980b105d6 0x1f7c093886b0a4e) (w 0x125c05480b90056 0x12e4007800b000a 0x7600484bd0022 0x42430480390145)) (q (w 0x194433180670bca 0x8a4645801508ea 0x49c34580050d1a 0x3c25e88c50016) (w 0x2425c81cb0022 0x7c40324015803a 0x2314005806d002a 0x2425c800f097a)))) (q (q (q (w 0x13c08940158022 0x21ac287801500f2 0x12e4054800f0172 0x440028497097a) (w 0x2e004800b024e 0x4425c85c30151 0x2c0048497000a 0x50a002c009097a)) (q (w 0x81c08283870d32 0xaf41ae810b05e6 0x44002831310ee 0x218c0d587de8013) (w 0x1400880c9117a 0x9c56c86d68017 0x3e00280110182 0x231200ac0c11179))) (q (q (w 0x7625c84bd0186 0x9625e84b90171 0x21dc023803f013d 0xbe00880050626) (w 0x12f424b800f0015 0x2f40e0400b8972 0x6242fe85670122 0x32ac3ce80070cde)) (q (w 0x227428782810b2a 0x1540e78459003e 0x125c0138c970c26 0x58c128824d0242) (w 0xc4c36b835103ca 0x852003c0050022 0x34070848d09e6 0x190c3d080950026))))) (q (q (q (q (w 0x16541638189078a 0x184c337850f147a 0x1c06788bb192e 0x1b5c128816306a2) (w 0x125c43b868d03ca 0x12f400880050626 0x74090816f0972 0x12e425e8014800f)) (q (w 0x14105800b000e 0x125c01280110d1a 0x218c0638010800f 0x1c005c4bd0972) (w 0x42c0558902800f 0xc4c15e800906ba 0x42004c011000a 0xdc453400d81d2))) (q (q (w 0x3e00884b9004e 0x1d3c194806905bd 0x1ae41be82811956 0x341aa851d0a26) (w 0x21dc22c800f005e 0x77c003858d092e 0x9c4508009000a 0x4404284b900e2)) (q (w 0x3e1a2809b000f 0x12f40078cbf0f81 0x440028313019e 0x1e00580070972) (w 0x1f6c5ca80310f79 0x21425c8071004e 0x13cc00c400b8022 0x3840468abf00fe)))) (q (q (q (w 0x149c04e83450f82 0x21ac3098a450a5e 0x16c0938877117a 0x14189800705d6) (w 0x4400b88c5019e 0x1f7c25c80a1092e 0x2c0038127118a 0xb4060400b897a)) (q (w 0x12e405c801d0056 0x1c0058497097a 0xac01688bc801f 0x12e400e80b9001e) (w 0x1c24b800b097a 0x1e00880050bae 0x443ee80030fd5 0x120c004400b800e))) (q (q (w 0x260088007017e 0x3e1158125040d 0x241403d851b06b2 0x1c05f80050626) (w 0x37c45c40138022 0x2400988b7002b 0x16440074009800e 0x4400380bf0a32)) (q (w 0x22da007c00503be 0x44003800f0086 0x2b4c10982068027 0x32ac1948019081a) (w 0x144c35c817d0502 0xbc00683550a3a 0x77c00784590026 0x1c05f800510ee))))))))) (q (q (q (q (q (w 0x182004c0090022 0x4bc2b68c3f0d02 0x15c468820d041e 0x26452489910046) (w 0x120c002831308b2 0x23bc0088007116e 0x8340be400f8012 0xc4c36b89970c42)) (q (w 0x440028459034e 0x2bec1d180588027 0x16341e3822f0416 0x4400283130d1a) (w 0x192420680cc802f 0x2cc00b81a11076 0x1bb4379877f0026 0x1444086889701ae))) (q (q (w 0x116400681a70a2e 0x23440d781b30cea 0x2b5c0078251040e 0x141898877116e) (w 0x55c00482bd017e 0x52006c0070022 0x55c004800d0006 0x1c0148011000e)) (q (w 0xebc13c80e68013 0x211c17186470582 0x1418981b51596 0x2054008400d8022) (w 0x4e0048007001f 0x4400380090252 0x5c0c58106802f 0x4400280090026)))) (q (q (q (w 0x4e00380b48013 0x5e08f8a9f00c9 0x143c435802d025d 0x2e54005811f002e) (w 0x240038011116e 0x1c09b80130f7e 0x1c44c88b7002a 0x3a009c007012e)) (q (w 0x4a400380130906 0x1c00880130906 0x1a3416387aa801f 0x3c00180050626) (w 0x112009c6750022 0xf409f80c5071a 0x1a3403a86e50232 0x3c001800905d6))) (q (q (w 0x5600980f70022 0x2aac3d5803511a1 0x5e00880050626 0x3c020800d11a1) (w 0x3c00180150022 0x44003808b0022 0x4c00b400d8986 0x4e008800f0006)) (q (w 0x4bc044824900d5 0xd3c372836f023e 0x4434686b30002 0x240038137001e) (w 0x2c15d8092802b 0x27f40b0818d05ba 0x34002831313fe 0x23bc0048007026e))))) (q (q (w 0x3c0018013002a 0x814026400d8022 0x47c0c38063027e 0x34287851b0016) (w 0x23bc0418119007a 0xbac0028013002a 0x4dc008800f0006 0xe2618009000e)) (q (w 0x1f40e1802d0001 0x8445480cf0a32 0x10400188a70012 0x175c0038011001e) (w 0xd80050022 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  intro h36 h44 h56 h58 h59 h62 h64 h76 h80 h92 h94 h96 h108 h120 h188
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3995,(R u1 Z3 1),(R u1 Z3 1)⟩,Z980,(R u101 (R Z1904 u69 69) 101),(R u56 Z2766 56)⟩,⟨⟨Z284,Z4088,Z284,Z284⟩,(R u21 Z1142 21),Z2112,(R u121 Z3036 121)⟩,⟨Z510,(R Z1388 u92 92),Z2371,Z3375⟩,⟨(R Z771 u80 80),Z1597,Z2588,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4014 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1016,Z1958,Z2832⟩,⟨⟨(R Z348 u69 69),Z4118,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1188,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨(R u76 Z545 76),(R u94 (R u85 Z1475 85) 94),Z2392,Z3501⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1704 65) 101),Z2629,Z3909⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4033,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1050 21),(R u101 Z1998 101),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z414 1),Z4136,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1245 57),(R u108 Z2261 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z619,(R u96 (R u94 Z1540 94) 96),Z2421,Z3611⟩,⟨Z908,Z1765,(R u56 Z2654 56),Z3952⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4055,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1083 21),Z2052,(R u121 Z2942 121)⟩,⟨⟨Z478,Z4157,Z478,Z478⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u101 Z2320 101),(R u96 Z3306 96)⟩,⟨Z684,(R Z1574 u32 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3742⟩,⟨Z943,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2682,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3999,(R u65 Z19 65),(R u65 Z19 65)⟩,Z985,(R u37 Z1908 37),Z2797⟩,⟨⟨(R Z298 u69 69),Z4093,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1156 85),Z2135,(R u121 Z3040 121)⟩,⟨Z528,(R Z1392 u92 92),Z2375,Z3425⟩,⟨(R Z775 u80 80),(R u96 (R u94 Z1634 94) 96),Z2592,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4018,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1025,(R u37 Z1970 37),Z2852⟩,⟨⟨Z370,Z4123,Z370,Z370⟩,(R u56 Z1201 56),(R u108 Z2200 108),Z3155⟩,⟨Z550,(R u85 Z1487 85),Z2399,Z3517⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1725 36),Z2642,Z3915⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4039,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1062 85),Z2011,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z429 u137 137),Z4141,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u121 Z1265 121),(R u108 (R Z2270 u100 100) 108),Z3258⟩,⟨(R Z643 u5 5),(R u94 Z1544 94),Z2428,Z3635⟩,⟨Z923,(R u36 Z1774 36),(R u56 Z2658 56),Z3956⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4059,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u94 (R u85 Z1107 85) 94),Z2064,(R u121 Z2973 121)⟩,⟨⟨(R Z483 u12 12),Z4161,(R Z483 u12 12),(R Z483 u12 12)⟩,(R Z1338 u92 92),Z2333,Z3318⟩,⟨(R (R Z696 u30 30) u142 142),(R u96 Z1582 96),(R u57 Z2490 57),Z3752⟩,⟨Z954,(R u37 Z1873 37),(R (R Z2699 u100 100) u120 120),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4003,(R u65 Z25 65),(R u65 Z25 65)⟩,Z995,(R u37 Z1913 37),Z2806⟩,⟨⟨Z331,(R Z4099 u62 62),Z331,Z331⟩,(R u85 Z1166 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u108 Z3095 108)⟩,⟨Z532,Z1403,Z2383,Z3449⟩,⟨Z792,Z1659,Z2613,Z3897⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4024,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1036 u92 92),(R Z1983 u167 167),(R u56 Z2862 56)⟩,⟨⟨Z398,Z4127,Z398,Z398⟩,(R u96 Z1219 96),Z2214,Z3205⟩,⟨Z556,(R u96 (R u94 Z1529 94) 96),Z2404,Z3525⟩,⟨Z896,Z1729,Z2646,Z3941⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4043,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1068 85),(R u36 Z2022 36),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z450 65),(R Z4146 u62 62),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1277 121),(R u37 Z2285 37),Z3262⟩,⟨Z648,Z1553,Z2435,Z3651⟩,⟨Z927,Z1808,Z2662,Z3962⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4064,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1112 85),(R u57 Z2076 57),(R u121 Z2978 121)⟩,⟨Z492,(R (R Z1363 u59 59) u155 155),Z2344,Z3323⟩,⟨Z729,(R u96 Z1586 96),Z2541,Z3767⟩,⟨Z962,(R u101 Z1890 101),(R u37 (R u21 Z2719 21) 37),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4008,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1012 u148 148),(R u101 Z1937 101),(R u56 Z2814 56)⟩,⟨⟨Z336,Z4114,Z336,Z336⟩,(R u85 Z1170 85),Z2181,(R u57 Z3118 57)⟩,⟨(R u76 Z541 76),(R u21 Z1461 21),Z2388,Z3488⟩,⟨(R (R Z803 u12 12) u32 32),(R u37 (R u1 Z1678 1) 37),(R (R Z2619 u59 59) u179 179),Z3902⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4028,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1041 u92 92),(R u101 Z1988 101),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R Z404 u80 80),Z4132,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1231 u120 120),(R u108 (R u76 Z2253 76) 108),Z3231⟩,⟨(R u108 (R u76 Z595 76) 108),(R u94 Z1536 94),Z2414,Z3559⟩,⟨Z901,Z1756,(R u36 Z2650 36),Z3945⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4048 u62 62),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1077 21),(R u56 (R u36 Z2028 36) 56),(R u121 Z2938 121)⟩,⟨⟨Z466,Z4151,Z466,Z466⟩,Z1302,(R Z2299 u173 173),(R u96 Z3294 96)⟩,⟨(R Z669 u69 69),Z1570,Z2450,Z3666⟩,⟨Z932,(R Z1814 u100 100),(R u56 (R u36 Z2666 36) 56),Z3968⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4084,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1132 21),(R u121 Z2096 121),(R u121 Z2982 121)⟩,⟨(R u76 Z499 76),Z1378,Z2361,Z3351⟩,⟨Z736,Z1591,(R (R Z2562 u58 58) u178 178),Z3816⟩,⟨Z970,(R u101 Z1895 101),(R u101 (R u85 Z2745 85) 101),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3996,(R u1 Z5 1),(R u1 Z5 1)⟩,Z981,Z1905,(R u56 Z2769 56)⟩,⟨⟨Z285,Z4089,Z285,Z285⟩,(R u21 Z1143 21),Z2117,(R u121 Z3037 121)⟩,⟨Z512,(R Z1389 u92 92),Z2372,Z3385⟩,⟨(R Z772 u80 80),Z1598,Z2589,Z3824⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4015,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1018,(R u37 Z1959 37),Z2849⟩,⟨⟨(R Z349 u69 69),Z4119,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u56 Z1189 56),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨(R u76 Z546 76),(R u94 (R u85 Z1478 85) 94),Z2394,Z3503⟩,⟨(R u21 (R u1 Z849 1) 21),Z1712,Z2630,Z3910⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4034,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1057 21),(R u101 Z1999 101),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z415 1),Z4138,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1248 57),(R u108 (R u76 Z2262 76) 108),(R (R Z3237 u59 59) u191 191)⟩,⟨Z621,(R u96 (R u94 Z1541 94) 96),Z2424,Z3612⟩,⟨Z920,(R u36 Z1770 36),(R u36 Z2655 36),Z3953⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4056,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1103 85),(R (R Z2058 u100 100) u120 120),(R u121 Z2943 121)⟩,⟨⟨Z479,(R Z4158 u62 62),Z479,Z479⟩,(R (R (R Z1314 u30 30) u58 58) u154 154),Z2325,(R u96 Z3309 96)⟩,⟨Z686,(R Z1575 u32 32),(R u108 Z2478 108),Z3745⟩,⟨Z944,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2688,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4000,(R u65 Z21 65),(R u65 Z21 65)⟩,Z989,(R u37 Z1910 37),Z2798⟩,⟨⟨Z300,Z4094,Z300,Z300⟩,(R u85 Z1157 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3041 121)⟩,⟨Z529,Z1393,Z2377,Z3427⟩,⟨Z779,(R u96 (R u94 Z1636 94) 96),Z2593,Z3871⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4020,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1028,(R u37 Z1971 37),(R Z2854 u120 120)⟩,⟨⟨(R Z376 u136 136),Z4124,(R Z376 u136 136),(R Z376 u136 136)⟩,(R Z1203 u32 32),(R u108 Z2201 108),(R u94 Z3193 94)⟩,⟨Z551,(R u85 Z1490 85),Z2400,Z3519⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1726 36),Z2643,(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4040,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1064 85),(R u36 Z2016 36),(R u121 Z2930 121)⟩,⟨⟨(R u65 Z443 65),Z4142,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1268 121),Z2276,Z3259⟩,⟨(R Z644 u5 5),(R u94 Z1545 94),Z2429,Z3641⟩,⟨Z924,(R u36 Z1775 36),(R u56 (R u36 Z2659 36) 56),Z3958⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4060,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1109 85),(R u57 Z2067 57),(R u121 Z2974 121)⟩,⟨⟨(R u76 Z486 76),(R Z4165 u62 62),(R u76 Z486 76),(R u76 Z486 76)⟩,Z1341,Z2336,Z3319⟩,⟨Z702,(R u96 Z1583 96),Z2511,Z3756⟩,⟨Z956,(R u37 Z1879 37),Z2700,(R Z3979 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4004,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1001,(R u37 Z1914 37),(R u56 Z2811 56)⟩,⟨⟨Z332,(R Z4100 u62 62),Z332,Z332⟩,(R u85 Z1167 85),(R u108 Z2154 108),(R Z3100 u92 92)⟩,⟨(R Z533 u12 12),Z1409,Z2385,Z3469⟩,⟨(R (R Z798 u12 12) u32 32),(R u37 (R u1 Z1666 1) 37),(R (R Z2615 u59 59) u179 179),Z3899⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4025,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1037 u92 92),(R u101 Z1985 101),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R Z400 u80 80),Z4128,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1220,Z2222,Z3211⟩,⟨Z557,(R u96 (R u94 Z1530 94) 96),Z2406,Z3545⟩,⟨Z897,Z1732,Z2647,Z3942⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1073 85),(R u56 (R u36 Z2023 36) 56),(R u121 Z2935 121)⟩,⟨⟨Z455,Z4147,Z455,Z455⟩,Z1282,(R u37 Z2287 37),Z3263⟩,⟨Z657,Z1565,Z2437,Z3661⟩,⟨Z928,Z1809,(R u36 Z2663 36),Z3963⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4081,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1129,(R u57 Z2080 57),(R u121 Z2979 121)⟩,⟨(R u76 Z496 76),(R (R Z1364 u59 59) u155 155),Z2347,Z3325⟩,⟨Z730,(R u96 Z1587 96),Z2548,Z3769⟩,⟨Z967,(R u101 Z1891 101),(R u37 (R u21 Z2720 21) 37),Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4011,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1013 u148 148),(R u101 Z1938 101),(R u56 Z2815 56)⟩,⟨⟨Z343,Z4115,Z343,Z343⟩,(R u85 Z1171 85),Z2183,(R u57 Z3124 57)⟩,⟨(R u76 Z542 76),(R u21 Z1462 21),Z2389,Z3491⟩,⟨Z830,(R u101 (R u65 Z1692 65) 101),Z2621,Z3905⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4029,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1044 21),(R u101 Z1995 101),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨(R Z405 u80 80),Z4133,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1235,(R u108 Z2255 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u108 (R u76 Z600 76) 108),(R u96 (R u94 Z1537 94) 96),Z2416,Z3560⟩,⟨Z902,Z1757,Z2651,Z3948⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4049,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1079 21),(R u36 Z2029 36),(R u121 Z2939 121)⟩,⟨⟨Z469,(R Z4152 u62 62),Z469,Z469⟩,(R (R (R Z1310 u30 30) u58 58) u154 154),(R u101 Z2304 101),(R u96 Z3297 96)⟩,⟨(R Z670 u69 69),Z1571,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3668⟩,⟨Z934,(R u36 Z1819 36),(R u36 Z2667 36),Z3970⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4085,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1133 21),(R u121 Z2100 121),(R u121 Z3026 121)⟩,⟨(R u76 Z500 76),Z1381,Z2362,Z3352⟩,⟨Z743,Z1592,(R (R Z2563 u58 58) u178 178),Z3817⟩,⟨Z971,(R u101 Z1896 101),(R u101 (R u85 Z2746 85) 101),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3997,(R u1 Z9 1),(R u1 Z9 1)⟩,Z982,(R u37 Z1906 37),(R Z2778 u62 62)⟩,⟨⟨Z286,Z4090,Z286,Z286⟩,(R u21 Z1144 21),Z2122,(R u121 Z3038 121)⟩,⟨Z524,(R Z1390 u92 92),Z2373,Z3412⟩,⟨(R Z773 u80 80),Z1599,Z2590,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4016,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1021,(R u37 Z1960 37),Z2850⟩,⟨⟨(R Z352 u69 69),Z4121,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1194,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨(R u76 Z547 76),(R u94 (R u85 Z1481 85) 94),Z2395,Z3505⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1723 36),Z2639,Z3911⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4036,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z417 1),(R Z4139 u62 62),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1251 57),(R u108 (R u76 Z2265 76) 108),Z3245⟩,⟨Z624,(R u96 (R u94 Z1542 94) 96),Z2425,Z3613⟩,⟨Z921,(R u36 Z1771 36),Z2656,Z3954⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4057,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u94 (R u85 Z1104 85) 94),(R (R Z2062 u100 100) u120 120),(R u121 Z2944 121)⟩,⟨⟨(R Z480 u12 12),(R Z4159 u62 62),(R Z480 u12 12),(R Z480 u12 12)⟩,(R u94 Z1319 94),Z2329,(R Z3311 u120 120)⟩,⟨(R (R Z692 u30 30) u142 142),(R Z1577 u32 32),(R Z2485 u80 80),Z3746⟩,⟨Z945,(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R Z2694 u100 100) u120 120),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4001,(R u65 Z22 65),(R u65 Z22 65)⟩,Z990,(R u37 Z1911 37),(R Z2802 u120 120)⟩,⟨⟨(R Z323 u5 5),Z4097,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1158 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3052⟩,⟨Z530,Z1396,Z2379,Z3445⟩,⟨Z781,(R u96 (R u94 Z1647 94) 96),Z2594,Z3872⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4021,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1031,(R u37 Z1972 37),(R Z2855 u120 120)⟩,⟨⟨(R Z377 u136 136),Z4125,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u96 Z1213 96),(R u108 Z2203 108),(R u94 Z3199 94)⟩,⟨Z554,(R u85 Z1493 85),Z2401,Z3521⟩,⟨Z883,(R u36 Z1727 36),Z2644,Z3917⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4041,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1065 85),(R u56 (R u36 Z2017 36) 56),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z447 65),Z4143,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1271 121),(R u37 Z2278 37),Z3260⟩,⟨Z645,(R u94 Z1546 94),Z2430,Z3644⟩,⟨Z925,Z1785,(R u56 Z2660 56),(R Z3959 u62 62)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4062,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u94 (R u85 Z1110 85) 94),(R u57 Z2070 57),(R u121 Z2976 121)⟩,⟨⟨(R u76 Z488 76),Z4166,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1355,Z2340,Z3321⟩,⟨(R Z719 u80 80),(R u96 Z1584 96),(R u121 Z2516 121),Z3757⟩,⟨Z957,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2710 21) 37),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1006,(R u101 Z1934 101),(R u56 Z2812 56)⟩,⟨⟨Z334,Z4101,Z334,Z334⟩,(R u85 Z1168 85),Z2168,Z3105⟩,⟨(R Z534 u12 12),Z1447,Z2386,Z3470⟩,⟨(R (R Z800 u12 12) u32 32),(R u37 (R u1 Z1672 1) 37),(R (R Z2616 u59 59) u179 179),Z3900⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4026,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1039 u92 92),(R u101 Z1986 101),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R Z401 u80 80),Z4130,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 Z1222 96),(R u108 Z2250 108),Z3225⟩,⟨Z558,(R u94 Z1532 94),Z2408,Z3546⟩,⟨Z898,Z1737,(R u56 Z2648 56),Z3943⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u56 Z2025 56),(R u121 Z2936 121)⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,Z1288,(R u37 Z2290 37),Z3291⟩,⟨Z660,Z1566,Z2439,Z3663⟩,⟨Z929,Z1811,(R u56 (R u36 Z2664 36) 56),Z3964⟩⟩,⟨⟨⟨Z179,Z4082,Z179,Z179⟩,(R u21 Z1130 21),Z2086,(R u121 Z2980 121)⟩,⟨(R u76 Z497 76),(R (R Z1365 u59 59) u155 155),(R Z2353 u62 62),Z3327⟩,⟨Z731,(R u96 Z1588 96),Z2551,Z3773⟩,⟨Z968,(R u101 Z1892 101),(R u101 (R u85 Z2736 85) 101),Z3984⟩⟩⟩,⟨⟨⟨⟨Z35,Z4012,Z35,Z35⟩,(R Z1014 u148 148),(R u101 Z1940 101),Z2823⟩,⟨⟨Z344,Z4116,Z344,Z344⟩,Z1180,Z2185,(R Z3129 u62 62)⟩,⟨(R u76 Z543 76),(R u21 Z1467 21),Z2390,Z3495⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),Z2626,Z3907⟩⟩,⟨⟨⟨Z87,Z4031,Z87,Z87⟩,(R u21 Z1046 21),(R u101 Z1996 101),(R u57 Z2923 57)⟩,⟨⟨Z406,Z4134,Z406,Z406⟩,(R u57 Z1239 57),(R u108 (R u76 Z2256 76) 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u108 (R u76 Z606 76) 108),(R u96 (R u94 Z1538 94) 96),Z2418,Z3606⟩,⟨Z903,Z1758,(R u56 Z2652 56),Z3950⟩⟩,⟨⟨⟨Z139,Z4052,Z139,Z139⟩,(R u21 Z1080 21),(R u56 (R u36 Z2030 36) 56),(R u121 Z2940 121)⟩,⟨⟨Z476,Z4153,Z476,Z476⟩,(R (R (R Z1311 u30 30) u58 58) u154 154),(R u101 Z2311 101),(R u96 Z3300 96)⟩,⟨Z671,Z1572,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3670⟩,⟨Z936,(R u36 Z1822 36),Z2675,Z3971⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4086,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1140 21),(R u121 Z2102 121),(R u121 Z3027 121)⟩,⟨(R u76 Z501 76),Z1384,Z2365,Z3353⟩,⟨(R Z748 u143 143),Z1595,(R (R Z2565 u58 58) u178 178),Z3820⟩,⟨Z972,(R u101 Z1898 101),Z2753,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3998,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z983,(R u37 Z1907 37),Z2796⟩,⟨⟨Z288,Z4092,Z288,Z288⟩,(R Z1154 u151 151),Z2124,(R u121 Z3039 121)⟩,⟨Z525,(R Z1391 u92 92),Z2374,Z3424⟩,⟨(R Z774 u80 80),Z1605,Z2591,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4017,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1022,(R u37 Z1969 37),Z2851⟩,⟨⟨Z353,(R Z4122 u62 62),Z353,Z353⟩,(R u56 Z1195 56),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨(R u76 Z548 76),(R u94 (R u85 Z1482 85) 94),Z2398,Z3506⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1724 36),Z2641,Z3913⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4037,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1060 85),Z2009,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z420 1),Z4140,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1256,(R u108 (R u76 Z2268 76) 108),Z3246⟩,⟨(R Z642 u5 5),(R u94 Z1543 94),Z2427,Z3632⟩,⟨Z922,(R u36 Z1773 36),(R u36 Z2657 36),Z3955⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4058,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1106 85),(R (R Z2063 u100 100) u120 120),(R u121 Z2945 121)⟩,⟨⟨(R Z481 u12 12),Z4160,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u94 Z1331 94),Z2330,Z3317⟩,⟨(R (R Z695 u30 30) u142 142),(R u96 Z1580 96),Z2488,Z3749⟩,⟨Z946,(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R Z2698 u100 100) u120 120),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4002,(R u65 Z23 65),(R u65 Z23 65)⟩,Z992,(R u37 Z1912 37),(R Z2803 u120 120)⟩,⟨⟨(R Z326 u5 5),Z4098,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1159 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u108 Z3090 108)⟩,⟨Z531,Z1398,Z2382,Z3446⟩,⟨Z786,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2610,Z3896⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4023,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1034,(R u37 Z1974 37),(R Z2856 u120 120)⟩,⟨⟨(R Z378 u136 136),Z4126,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u96 Z1216 96),(R u108 Z2205 108),(R u94 Z3204 94)⟩,⟨Z555,(R u96 (R u94 Z1527 94) 96),Z2402,Z3524⟩,⟨Z894,(R u36 Z1728 36),Z2645,Z3940⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4042,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),(R u56 Z2019 56),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z449 65),Z4145,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1274 121),(R u37 Z2284 37),Z3261⟩,⟨Z647,(R u94 Z1551 94),Z2432,Z3645⟩,⟨Z926,Z1791,(R u36 Z2661 36),Z3960⟩⟩,⟨⟨⟨Z173,(R Z4063 u62 62),Z173,Z173⟩,(R u94 (R u85 Z1111 85) 94),(R u57 Z2074 57),(R u121 Z2977 121)⟩,⟨⟨(R u76 Z489 76),(R Z4167 u62 62),(R u76 Z489 76),(R u76 Z489 76)⟩,Z1358,Z2342,Z3322⟩,⟨Z724,(R u96 Z1585 96),Z2537,Z3765⟩,⟨Z959,(R u101 Z1889 101),(R u37 (R u21 Z2716 21) 37),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1011 u148 148),(R u101 Z1935 101),(R u56 Z2813 56)⟩,⟨⟨Z335,Z4102,Z335,Z335⟩,(R u85 Z1169 85),Z2170,(R u57 Z3117 57)⟩,⟨(R u76 Z539 76),(R u21 Z1458 21),Z2387,Z3471⟩,⟨(R (R Z802 u12 12) u32 32),(R u37 (R u1 Z1677 1) 37),(R (R Z2618 u59 59) u179 179),Z3901⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4027,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1040 u92 92),(R u101 Z1987 101),(R (R u56 Z2882 56) u184 184)⟩,⟨⟨(R Z403 u80 80),(R Z4131 u62 62),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u96 Z1225 96),(R u108 Z2252 108),Z3227⟩,⟨Z564,(R u94 Z1533 94),Z2411,Z3551⟩,⟨Z899,Z1755,Z2649,Z3944⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4047,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,(R u56 Z2027 56),(R u121 Z2937 121)⟩,⟨⟨Z465,Z4149,Z465,Z465⟩,Z1296,(R u37 Z2296 37),Z3293⟩,⟨(R Z668 u69 69),Z1569,Z2444,Z3665⟩,⟨Z930,(R Z1813 u100 100),(R u56 Z2665 56),Z3965⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4083,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1131 21),(R u121 Z2093 121),(R u121 Z2981 121)⟩,⟨(R u76 Z498 76),(R (R Z1366 u59 59) u155 155),(R Z2354 u62 62),Z3328⟩,⟨Z734,(R u96 Z1589 96),Z2560,Z3774⟩,⟨Z969,(R u101 Z1894 101),(R u101 (R u85 Z2742 85) 101),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4013 u62 62),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1015 u148 148),(R u101 Z1941 101),Z2824⟩,⟨⟨Z346,Z4117,Z346,Z346⟩,Z1182,Z2188,(R u121 Z3132 121)⟩,⟨(R u76 Z544 76),(R (R Z1470 u30 30) u157 157),Z2391,Z3500⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1703 65) 101),Z2627,Z3908⟩⟩,⟨⟨⟨Z88,(R Z4032 u62 62),Z88,Z88⟩,(R u21 Z1048 21),(R u101 Z1997 101),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z408 1),Z4135,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1242 57),(R u108 (R u76 Z2259 76) 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u96 (R u94 Z1539 94) 96),Z2420,Z3609⟩,⟨Z906,(R Z1760 u100 100),(R u56 (R u36 Z2653 36) 56),Z3951⟩⟩,⟨⟨⟨Z141,Z4054,Z141,Z141⟩,(R u21 Z1082 21),(R u56 Z2031 56),(R u121 Z2941 121)⟩,⟨⟨Z477,Z4156,Z477,Z477⟩,(R (R Z1312 u58 58) u154 154),(R u101 Z2317 101),(R u96 Z3303 96)⟩,⟨Z672,Z1573,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3703⟩,⟨Z941,(R u36 Z1831 36),Z2677,Z3972⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4087,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1141 21),(R u121 Z2106 121),(R u121 Z3029 121)⟩,⟨Z505,Z1387,Z2367,Z3372⟩,⟨Z768,Z1596,(R (R Z2567 u58 58) u178 178),Z3821⟩,⟨Z979,(R u101 Z1901 101),(R u56 Z2765 56),Z3992⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
