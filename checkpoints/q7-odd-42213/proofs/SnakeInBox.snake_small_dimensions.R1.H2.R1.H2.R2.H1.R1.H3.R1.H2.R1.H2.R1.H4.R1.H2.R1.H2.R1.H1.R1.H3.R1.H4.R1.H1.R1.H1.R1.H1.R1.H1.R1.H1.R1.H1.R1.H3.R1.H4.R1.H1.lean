import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2751003 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (lf 7449468967) (lf 14027448463) (lf 139104127590605)) (node (node (lf 86321394720901) (lf 139649252048936) (lf 86321394720901) (lf 86321394720901)) (lf 1499289) (lf 9076770979996205891734) (lf 2023639)) (node (lf 17593863946248) (lf 69823216672815) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 15369347237) (lf 118211393151111) (lf 1859683) (lf 3195197))) (node (node (node (lf 13221568645) (lf 117657408552976) (lf 13221568645) (lf 13221568645)) (lf 26941189333009) (lf 14027448521) (lf 17114718383)) (node (node (lf 6493974569610265067656) (lf 139650862661696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094124083) (lf 136903762026697) (lf 16980598971)) (node (lf 6241394717) (lf 1581121) (lf 139103053652125) (lf 3326229)) (node (lf 26940786663461) (lf 119310502125765) (lf 9003074085041039229124) (lf 3293509))) (node (node (node (lf 13355786375) (lf 139648178307096) (lf 13355786375) (lf 13355786375)) (lf 7084346957107568115856) (lf 6107619411) (lf 67076786634802)) (node (node (lf 5704491027) (lf 138552827412566) (lf 5704491027) (lf 5704491027)) (lf 35738222026781) (lf 8255168603) (lf 139105067049149)) (node (lf 35736342732817) (lf 55530236715013) (lf 12913288357382577635406) (lf 3293473)) (node (lf 385069) (lf 1794255) (lf 66527500738633) (lf 3244369))) (node (node (node (lf 40134926016521) (lf 1638472) (lf 40134926016521) (lf 40134926016521)) (lf 34638307680295) (lf 1098999269854716114) (lf 16980582645)) (node (lf 10256777027746147745798) (lf 12953559197) (lf 53332555816989) (lf 1148555360443678942)) (node (lf 123708011454621) (lf 1026932878649892996) (lf 53332622934096) (lf 3244331)) (node (lf 4094009357) (lf 13758931085) (lf 15638241449) (lf 3342687)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (lf 11879702695) (lf 14966972559) (lf 1135037413527748780)) (node (node (lf 112711552966797) (lf 117659958689846) (lf 112711552966797) (lf 112711552966797)) (lf 16711606425) (lf 119311441764553) (lf 16712016089)) (node (lf 1269787) (lf 11732696719620923899950) (lf 139103053766869) (lf 3178765)) (node (lf 30239724216359) (lf 1646665) (lf 59930162520133) (lf 3326269))) (node (node (node (lf 1105927) (lf 85772107743256) (lf 1105927) (lf 1105927)) (lf 35737416572945) (lf 123709085556937) (lf 130857723298000)) (node (node (lf 7674638256168252833928) (lf 125357748158536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8254873627) (lf 123709622395033) (lf 1144052860663316666)) (node (lf 3394471143134332141580) (lf 292768064666468384) (lf 9298167940976811278492) (lf 3277079)) (node (lf 26940786647049) (lf 8560262142083443769540) (lf 9003074083391570215076) (lf 3227975))) (node (node (node (lf 13355901063) (lf 105563585773596) (lf 13355901063) (lf 13355901063)) (lf 1378133375436873746) (lf 14698586323) (lf 2007251)) (node (node (lf 5704491013) (lf 138553498501216) (lf 5704491013) (lf 5704491013)) (lf 68723839311917) (lf 14967087323) (lf 1139548161054572732)) (node (lf 53328528744465) (lf 11953940561512800755716) (lf 140202833862871) (lf 3227941)) (node (lf 1433773) (lf 6241787981) (lf 1621353596925313064) (lf 3162451))) (node (node (node (lf 84122371432583) (lf 1867876) (lf 84122371432583) (lf 84122371432583)) (lf 34088551858214) (lf 1761367) (lf 16980549861)) (node (lf 118207768879239) (lf 139101174472861) (lf 53332555767885) (lf 1148553160883421374)) (node (lf 864779649611399312) (lf 47833655336967) (lf 123710025212121) (lf 3178801)) (node (lf 15906250925) (lf 1695823) (lf 15638012073) (lf 3342691)))) (node (node (node (node (lf 1089541) (lf 3342715) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 53331750412305) (lf 201218077605934)) (node (node (lf 113811198713999) (lf 139650191573046) (lf 113811198713999) (lf 113811198713999)) (lf 1384601) (lf 136904298930391) (lf 8389615707)) (node (lf 120407060603027) (lf 140200686117039) (lf 139103322218709) (lf 3162383)) (node (lf 1324087980348203014) (lf 44535120453641) (lf 59930162274341) (lf 3277119))) (node (node (node (lf 1543626759) (lf 105563317338136) (lf 1543626759) (lf 1543626759)) (lf 12953460911) (lf 15101206729) (lf 130857454665904)) (node (node (lf 1812127763) (lf 117661971955796) (lf 1812127763) (lf 1812127763)) (lf 16845873339) (lf 9150593986187843240088) (lf 68727731888189)) (node (lf 990895282853224602) (lf 35738154827808) (lf 69825498701915) (lf 3195163)) (node (lf 468396903785332744) (lf 8560262142083443769480) (lf 16040648871) (lf 3162443))) (node (node (node (lf 22541666164743) (lf 123155772080156) (lf 22541666164743) (lf 22541666164743)) (lf 12550856883) (lf 14698569875) (lf 2023603)) (node (node (lf 30238247673875) (lf 138555109113976) (lf 30238247673875) (lf 30238247673875)) (lf 11658900736126696767516) (lf 14967070931) (lf 2089087)) (node (lf 10625756950164750401552) (lf 112713432342661) (lf 1008928926708973774) (lf 3162407)) (node (lf 1417261) (lf 5167947789) (lf 15638241449) (lf 3277149))) (node (node (node (lf 110511187370117) (lf 100066832859176) (lf 110511187370117) (lf 110511187370117)) (lf 12282388647) (lf 47834259308566) (lf 2007269)) (node (lf 819738705199775878) (lf 139100905906333) (lf 53332555702301) (lf 3195139)) (node (lf 1315075283132653572) (lf 1468220762757849094) (lf 123709890961569) (lf 3309873)) (node (lf 15906218125) (lf 6375989319) (lf 1639370194458083372) (lf 3195245)))) (node (node (node (node (lf 106501) (lf 100065222246416) (lf 106501) (lf 106501)) (lf 16040583343) (lf 12396644407632502292552) (lf 17114718415)) (node (node (lf 1771031555610981269512) (lf 123158187999296) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 16711688361) (lf 136903762043033) (lf 8255135803)) (node (lf 2214830107) (lf 1144019871287689398) (lf 139103322218653) (lf 3195157)) (node (lf 11745419399) (lf 468414498119122952) (lf 486445941139210276) (lf 3178821))) (node (node (node (lf 4765048839) (lf 123155503644696) (lf 4765048839) (lf 4765048839)) (lf 11879686289) (lf 1728595) (lf 1007667)) (node (node (lf 14161240211) (lf 139652204838996) (lf 14161240211) (lf 14161240211)) (lf 12550824091) (lf 1794139) (lf 68727664771132)) (node (lf 1318945) (lf 46734412161093) (lf 69825364451415) (lf 3178785)) (node (lf 11879653543) (lf 745551) (lf 1108013066850189478) (lf 3293515))) (node (node (node (lf 22541666164741) (lf 139648446742556) (lf 22541666164741) (lf 22541666164741)) (lf 12685041829) (lf 6241820741) (lf 1859795)) (node (lf 47832447000599) (lf 12685107357) (lf 9224371956933029675162) (lf 69827176415294)) (node (lf 88521223381137) (lf 125908377247941) (lf 53332690051153) (lf 3309863)) (node (lf 7315267629) (lf 14832771277) (lf 16712016073) (lf 3244383))) (node (node (node (lf 6198790635083801870468) (lf 117659019165736) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 105015642742935) (lf 119311441649815) (lf 16712130775)) (node (lf 2214797335) (lf 35738356211759) (lf 68725718556701) (lf 3260675)) (node (lf 125905692598437) (lf 14430052551) (lf 1013431976714764448) (lf 3227955)) (node (lf 4228259887) (lf 6375989263) (lf 15906676909) (lf 3162479))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (lf 4228243471) (lf 14966972615) (lf 139104127590573)) (node (node (lf 95118293082253) (lf 105565330604086) (lf 95118293082253) (lf 95118293082253)) (lf 2039991) (lf 9076798002144061472918) (lf 2023607)) (node (lf 10805780631) (lf 11732417495893935570990) (lf 123709890978005) (lf 3178761)) (node (lf 15369281669) (lf 13893165191) (lf 23757357155) (lf 3244349))) (node (node (node (lf 11074117765) (lf 123154966773776) (lf 11074117765) (lf 11074117765)) (lf 35737416605737) (lf 15101206735) (lf 16040714415)) (node (node (lf 7674566190327676371080) (lf 116561655005256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8254890043) (lf 119311307448473) (lf 17114816731)) (node (lf 4093878285) (lf 35738356260897) (lf 9298167940976811344076) (lf 3162391)) (node (lf 22542605918217) (lf 128106595147973) (lf 9003074085041039229092) (lf 3342661))) (node (node (node (lf 11208351879) (lf 1277980) (lf 11208351879) (lf 11208351879)) (lf 1466419) (lf 5839151123) (lf 2023669)) (node (node (lf 1946361861) (lf 139652339056726) (lf 1946361861) (lf 1946361861)) (lf 68723839311931) (lf 6376087579) (lf 139104127525053)) (node (lf 53328528777233) (lf 55531042086981) (lf 123710025195735) (lf 3326241)) (node (lf 483373) (lf 14631420108) (lf 66527500738601) (lf 3260753))) (node (node (node (lf 40134926082057) (lf 1736788) (lf 40134926082057) (lf 40134926082057)) (lf 34638307680279) (lf 1098997070630109380) (lf 16712114405)) (node (lf 10256777044238822162438) (lf 16980123837) (lf 68725718605909) (lf 1148555360443678910)) (node (lf 123705863905425) (lf 1026937276964839556) (lf 53332622934048) (lf 3260715)) (node (lf 7315365933) (lf 15906611405) (lf 136904835899593) (lf 3195235)))) (node (node (node (node (lf 1204357) (lf 3195259) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 8781650092566125265038) (lf 1957999)) (node (node (lf 1215997189231337478) (lf 123157516910646) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 1581225) (lf 136903762043093) (lf 1121531563521933528)) (node (lf 1270064574820999186) (lf 11732696719070832541742) (lf 121510733455517) (lf 3244301)) (node (lf 25841275035655) (lf 44535120453701) (lf 59930162520101) (lf 3162431))) (node (node (node (lf 1543577607) (lf 1245208) (lf 1543577607) (lf 1543577607)) (lf 11215841098488869093392) (lf 14027432137) (lf 130857723297968)) (node (node (lf 188435) (lf 136352864600136) (lf 188435) (lf 188435)) (lf 4501284810151336230938) (lf 136904298930329) (lf 2072701)) (node (lf 103914654638235) (lf 35738289143856) (lf 9298167940976408625308) (lf 3293463)) (node (lf 57727112224777) (lf 7969930299079227113608) (lf 9003074085041038983332) (lf 3260743))) (node (node (node (lf 13356032135) (lf 109961632350236) (lf 13356032135) (lf 13356032135)) (lf 1499315) (lf 14295916691) (lf 2056439)) (node (node (lf 1243008891927805956) (lf 139653010145376) (lf 1243008891927805956) (lf 1243008891927805956)) (lf 68723839311901) (lf 14832853203) (lf 1139548160517701820)) (node (lf 53330676293657) (lf 11953940565911115702276) (lf 140202833862863) (lf 3260709)) (node (lf 1532077) (lf 7315529805) (lf 1908965) (lf 3277139))) (node (node (node (lf 110511187370119) (lf 2031736) (lf 110511187370119) (lf 110511187370119)) (lf 34088551858198) (lf 52232641372183) (lf 16980549845)) (node (lf 118209782161559) (lf 12684992669) (lf 68725987057749) (lf 9408965512754617893054)) (node (lf 1351717) (lf 47834057990151) (lf 123710025212065) (lf 3211569)) (node (lf 11611185293) (lf 5436465223) (lf 1941613) (lf 3228009)))) (node (node (node (node (lf 73733) (lf 83572547584016) (lf 73733) (lf 73733)) (lf 11745419407) (lf 53331750395977) (lf 2089199)) (node (node (lf 95667176464518) (lf 109964048269376) (lf 95667176464518) (lf 95667176464518)) (lf 2039977) (lf 123709622509721) (lf 8389615675)) (node (lf 102265051635858) (lf 140200551866551) (lf 123709890928797) (lf 3211535)) (node (lf 11745435815) (lf 57729796874309) (lf 486445941139456068) (lf 3309887))) (node (node (node (lf 4764852231) (lf 109961363914776) (lf 4764852231) (lf 4764852231)) (lf 11879702673) (lf 123709085524113) (lf 129757943038128)) (node (node (lf 3422740499) (lf 123159530176596) (lf 3422740499) (lf 3422740499)) (lf 12819325107) (lf 9150562459341049888920) (lf 68726792364093)) (node (lf 8117414157133615939724) (lf 12953460897) (lf 53332690001999) (lf 3244315)) (node (lf 468400752277372936) (lf 8560262142083443753096) (lf 1108016365787955398) (lf 3195211))) (node (node (node (lf 40133852209159) (lf 125354795368476) (lf 40133852209159) (lf 40133852209159)) (lf 12550824083) (lf 981902380739747986) (lf 2056419)) (node (node (lf 47830433718291) (lf 139654620758136) (lf 47830433718291) (lf 47830433718291)) (lf 11658900734477227884572) (lf 14967070875) (lf 69827243532351)) (node (lf 10625756967207516209176) (lf 125908377215173) (lf 1144037465621479630) (lf 3211559)) (node (lf 3288703013) (lf 7315628109) (lf 2040041) (lf 3293533))) (node (node (node (lf 110511187435657) (lf 105564391079976) (lf 110511187435657) (lf 110511187435657)) (lf 12819292327) (lf 51682885550102) (lf 2007253)) (node (lf 963853893275631750) (lf 1564735) (lf 68725987057693) (lf 3219847)) (node (lf 10773348923201055662084) (lf 118211393167559) (lf 123709622460577) (lf 3326257)) (node (lf 8707709976289488437388) (lf 7449731143) (lf 1639378441399271468) (lf 3244397)))) (node (node (node (node (lf 303109) (lf 105562780467216) (lf 303109) (lf 303109)) (lf 8781505959783715618958) (lf 12396576851988690042896) (lf 17114718383)) (node (node (lf 2951623176328392572936) (lf 125357211287616) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 16711491737) (lf 123709622493385) (lf 13946306041455445753914)) (node (lf 4093878299) (lf 1144019871287689390) (lf 139103053717709) (lf 3227925)) (node (lf 12282290311) (lf 468418346611163144) (lf 130307766132933) (lf 3195205))) (node (node (node (lf 9597689991) (lf 125354526933016) (lf 9597689991) (lf 9597689991)) (lf 12953460905) (lf 5839167571) (lf 811091)) (node (node (lf 945853788618670227) (lf 123159664394326) (lf 945853788618670227) (lf 945853788618670227)) (lf 16845856923) (lf 6376104027) (lf 563017030879117372)) (node (lf 18143888220177) (lf 55530505183301) (lf 69825364418639) (lf 3211553)) (node (lf 11879653541) (lf 181425459019852) (lf 1108016365787725990) (lf 3342667))) (node (node (node (lf 40133852209157) (lf 1376296) (lf 40133852209157) (lf 40133852209157)) (lf 1548453) (lf 50583239802948) (lf 1859763)) (node (lf 47832446984211) (lf 16980091067) (lf 1810525) (lf 69826371108926)) (node (lf 123705863938201) (lf 125907840311429) (lf 53332690051105) (lf 3326247)) (node (lf 4094009381) (lf 15906513101) (lf 15638012073) (lf 3277151))) (node (node (node (lf 7379454317793297612932) (lf 123156577386536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 9076653868811560468630) (lf 9076798002144061571270) (lf 2089207)) (node (lf 1677910025) (lf 69823350956087) (lf 68725718491165) (lf 3293443)) (node (lf 11342749829) (lf 118210990497927) (lf 1013431976714698912) (lf 3277107)) (node (lf 3288719375) (lf 4058707078566841466894) (lf 16980484301) (lf 3211631))))) (node (node (node (node (node (lf 155655) (lf 3342703) (lf 155655) (lf 155655)) (lf 7449600047) (lf 16040714439) (lf 130307497500845)) (node (node (lf 112710479126669) (lf 109963377180726) (lf 112710479126669) (lf 112710479126669)) (lf 12953510057) (lf 9076798001593970114710) (lf 16577650871)) (node (lf 14563877001) (lf 11732696719620923932726) (lf 139103322218715) (lf 3211529)) (node (lf 1026915284316102788) (lf 14430036103) (lf 1876195) (lf 3277117))) (node (node (node (lf 13221601413) (lf 138548129792016) (lf 13221601413) (lf 13221601413)) (lf 26941055115281) (lf 123709085573265) (lf 16040960209)) (node (node (lf 7674638256168252850316) (lf 117661166649416) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228341811) (lf 136903762026649) (lf 17114816699)) (node (lf 6241361933) (lf 35738356162593) (lf 8265136760400524181660) (lf 3211543)) (node (lf 26940786663433) (lf 119311039013063) (lf 8707908163813707907236) (lf 3162439))) (node (node (node (lf 13355835527) (lf 92369446043676) (lf 13355835527) (lf 13355835527)) (lf 3959873587) (lf 12470404365078758055954) (lf 2056437)) (node (node (lf 5704491033) (lf 125359358771296) (lf 5704491033) (lf 5704491033)) (lf 68723570860061) (lf 8255135771) (lf 1139548161054703836)) (node (lf 53330676293661) (lf 55531042021381) (lf 140202833862875) (lf 3178789)) (node (lf 483375) (lf 1679437) (lf 57731139051561) (lf 3293521))) (node (node (node (lf 79791760533807327459983364) (lf 1753174) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 30239992635415) (lf 1098999269653364932) (lf 16712114389)) (node (lf 100615582834835) (lf 106115557073053) (lf 51133398294557) (lf 1148555360443547838)) (node (lf 123708011454617) (lf 1630279) (lf 53332622835744) (lf 3309867)) (node (lf 3984766962290204639244) (lf 15906480269) (lf 128108474212521) (lf 3228003)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 11879702671) (lf 1712209) (lf 201219084509262)) (node (node (lf 1216014781417381894) (lf 125356540198966) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 1581209) (lf 119311441764505) (lf 2056315)) (node (lf 1270064576834265106) (lf 140200686117051) (lf 139103053766813) (lf 3260685)) (node (lf 30239321546759) (lf 57729259987013) (lf 55531981545509) (lf 3211583))) (node (node (node (lf 2617319431) (lf 92369177608216) (lf 2617319431) (lf 2617319431)) (lf 11215908654132681342992) (lf 15101206733) (lf 1071986469257216176)) (node (node (lf 417811) (lf 138551887888456) (lf 417811) (lf 417811)) (lf 12819341499) (lf 136903761928345) (lf 68727732019293)) (node (lf 846764701413228684) (lf 35738289143840) (lf 1826911) (lf 3326231)) (node (lf 216195324652584968) (lf 8560226109437932765320) (lf 15637995687) (lf 3293511))) (node (node (node (lf 1122313) (lf 116558702215196) (lf 1122313) (lf 1122313)) (lf 1532083) (lf 14698602707) (lf 2023651)) (node (node (lf 1243039678521819140) (lf 138553766936676) (lf 1243039678521819140) (lf 1243039678521819140)) (lf 68723570745373) (lf 16846135515) (lf 9335178535360133824700)) (node (lf 53330676293649) (lf 117111747322053) (lf 140202699612375) (lf 3309861)) (node (lf 1532079) (lf 6241755205) (lf 16712016101) (lf 3178845))) (node (node (node (lf 84122371432581) (lf 2064508) (lf 84122371432581) (lf 84122371432581)) (lf 30239925518358) (lf 51682885648454) (lf 2072821)) (node (lf 118209782145171) (lf 16980091053) (lf 53332555767837) (lf 3162371)) (node (lf 55528357437477) (lf 1468216364308684806) (lf 123710025179297) (lf 3244337)) (node (lf 15906218149) (lf 6376005711) (lf 68726792429645) (lf 3342697)))) (node (node (node (node (lf 2483101701) (lf 85771570872336) (lf 2483101701) (lf 2483101701)) (lf 16040452263) (lf 53331750395921) (lf 1958095)) (node (node (lf 113261375774854) (lf 116561118134336) (lf 113261375774854) (lf 113261375774854)) (lf 2039961) (lf 136903762043081) (lf 8523833435)) (node (lf 119859250946194) (lf 140200551833775) (lf 139103322218701) (lf 3244303)) (node (lf 12282306727) (lf 44535120437257) (lf 486445941139456036) (lf 3326271))) (node (node (node (lf 2617434119) (lf 116558433779736) (lf 2617434119) (lf 2617434119)) (lf 11879686313) (lf 14027399313) (lf 1007715)) (node (node (lf 10403111059) (lf 136353669906516) (lf 10403111059) (lf 10403111059)) (lf 12819325083) (lf 9150593986187843141784) (lf 68727664902236)) (node (lf 990895282651873420) (lf 869299194305052832) (lf 69825498701911) (lf 3277083)) (node (lf 468400752277356552) (lf 647245) (lf 1108016365787955366) (lf 3244363))) (node (node (node (lf 40134925950983) (lf 136349911810076) (lf 40134925950983) (lf 40134925950983)) (lf 1548467) (lf 1744981) (lf 2056403)) (node (node (lf 30238247673863) (lf 139654889193596) (lf 30238247673863) (lf 30238247673863)) (lf 11658900736126696652828) (lf 14698569883) (lf 69827176546398)) (node (lf 10625756967207516209168) (lf 117111478853765) (lf 1144036915530088654) (lf 3227943)) (node (lf 4094042157) (lf 6241755149) (lf 1908937) (lf 3162463))) (node (node (node (lf 110512261177481) (lf 109962437656616) (lf 110512261177481) (lf 110512261177481)) (lf 12819292311) (lf 119311441748167) (lf 17114800375)) (node (lf 963870385950048390) (lf 35738356244535) (lf 68725718556749) (lf 3227907)) (node (lf 1315106069726666756) (lf 13893181639) (lf 1013431976714764496) (lf 3162419)) (node (lf 1433647) (lf 5302181903) (lf 16980484325) (lf 3309933)))) (node (node (node (node (lf 565253) (lf 109960827043856) (lf 565253) (lf 565253)) (lf 1450033) (lf 12396644407632502292496) (lf 16040714415)) (node (node (lf 2951695233922430500872) (lf 136352327729216) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1116998272919339160) (lf 136904298930389) (lf 17114833147)) (node (lf 6241361947) (lf 1144019871287656622) (lf 121510330736797) (lf 3277077)) (node (lf 819750800968704134) (lf 468418346611146760) (lf 128108474179749) (lf 3227973))) (node (node (node (lf 10134560903) (lf 136349643374616) (lf 10134560903) (lf 10134560903)) (lf 11879653521) (lf 6107603027) (lf 811059)) (node (node (lf 1946361875) (lf 125358687682646) (lf 1946361875) (lf 1946361875)) (lf 9224227824150620029082) (lf 6241869907) (lf 68726725247036)) (node (lf 35736342732825) (lf 55531042054213) (lf 12913153249393756520526) (lf 3244321)) (node (lf 15637749925) (lf 1695949) (lf 1108016365385072806) (lf 3178833))) (node (node (node (lf 22541666230281) (lf 1490998) (lf 22541666230281) (lf 22541666230281)) (lf 134153036513444) (lf 121510599237829) (lf 1728691)) (node (lf 47832446984199) (lf 139100906021021) (lf 53332555817045) (lf 572024230268092478)) (node (lf 106113677893777) (lf 125908377182341) (lf 53332689952801) (lf 3162411)) (node (lf 3020201997) (lf 14832738501) (lf 16712016101) (lf 3293535))) (node (node (node (lf 9887797121270329483268) (lf 125355600674856) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1581239) (lf 8191327264458147414166) (lf 17114783959)) (node (lf 18143619768329) (lf 69823350956079) (lf 105180088500219139439820828) (lf 3318163)) (node (lf 15369314469) (lf 13490512007) (lf 1013431976446263456) (lf 3309875)) (node (lf 7449485359) (lf 14027448519) (lf 16980484269) (lf 3244399))))) (node (node (node (node (node (lf 141838207991812) (lf 3252619) (lf 141838207991812) (lf 141838207991812)) (lf 4058562945784431820814) (lf 16040845519) (lf 139104127393965)) (node (node (lf 112710479093893) (lf 116560447045686) (lf 112710479093893) (lf 112710479093893)) (lf 16711688375) (lf 123709622509781) (lf 2039929)) (node (lf 972865490711134344) (lf 11732696719620923932718) (lf 123709890977949) (lf 3293449)) (node (lf 1368103) (lf 963883583378350214) (lf 1876069) (lf 3309885))) (node (node (node (lf 13221798021) (lf 139647641436176) (lf 13221798021) (lf 13221798021)) (lf 35737416605713) (lf 14027448465) (lf 15906709713)) (node (node (lf 7674638256168252850312) (lf 123158724870216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8254906427) (lf 136904298930377) (lf 16846119099)) (node (lf 6241624093) (lf 35738221944865) (lf 9298167940976811344028) (lf 3227927)) (node (lf 57727649128487) (lf 119311039013061) (lf 9003056068993060733092) (lf 3211591))) (node (node (node (lf 11208417415) (lf 100066027552796) (lf 11208417415) (lf 11208417415)) (lf 3691405331) (lf 14430150867) (lf 2007267)) (node (node (lf 5704458245) (lf 136354475212896) (lf 5704458245) (lf 5704458245)) (lf 35738221912093) (lf 4501428942933745877018) (lf 1139548161054703804)) (node (lf 35736342700049) (lf 11953868503918762827780) (lf 123710025162959) (lf 3195173)) (node (lf 163831125229612) (lf 5436448837) (lf 66527500509225) (lf 3342673))) (node (node (node (lf 79791760605864921497911300) (lf 1835104) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 34638307581975) (lf 1098999269854716100) (lf 2040053)) (node (lf 118207768879251) (lf 139101174472877) (lf 68725718605853) (lf 1148555359906676926)) (node (lf 123708011454609) (lf 47834058006599) (lf 53332488618016) (lf 3326251)) (node (lf 12685025453) (lf 8707854109071898083468) (lf 16712016073) (lf 3309923)))) (node (node (node (node (lf 9798992004) (lf 3309947) (lf 9798992004) (lf 9798992004)) (lf 16040468655) (lf 53331750412361) (lf 201219084509230)) (node (node (lf 1216014783430647814) (lf 138550679928886) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 2040001) (lf 123709622509769) (lf 8523849851)) (node (lf 102814874558611) (lf 140200686117047) (lf 123709890928845) (lf 3293453)) (node (lf 1324083581899038726) (lf 40136939708425) (lf 59930430971973) (lf 3244351))) (node (node (node (lf 4764803079) (lf 100065759117336) (lf 4764803079) (lf 4764803079)) (lf 11879702697) (lf 14027432081) (lf 130857723101360)) (node (node (lf 679955) (lf 139651399532616) (lf 679955) (lf 679955)) (lf 12685107355) (lf 8265118743802991411352) (lf 68727732019261)) (node (lf 990879889489084556) (lf 35738289045536) (lf 53332690034775) (lf 3162395)) (node (lf 468400752277372964) (lf 8560262138234951729288) (lf 15235342503) (lf 3342663))) (node (node (node (lf 22541129293831) (lf 117658213859356) (lf 22541129293831) (lf 22541129293831)) (lf 1466515) (lf 14430134419) (lf 2023635)) (node (node (lf 1237015) (lf 139653278580836) (lf 1237015) (lf 1237015)) (lf 11658630518499585654812) (lf 14832853147) (lf 1139544861982818492)) (node (lf 10625612834976674545680) (lf 125907840344261) (lf 140202699579599) (lf 3326245)) (node (lf 12483674284) (lf 7315497029) (lf 15638241481) (lf 3244381))) (node (node (node (lf 110510650499205) (lf 2080894) (lf 110510650499205) (lf 110510650499205)) (lf 34088551759894) (lf 51682885648406) (lf 16443547861)) (node (lf 118209782145159) (lf 16980091037) (lf 68725987057741) (lf 3187075)) (node (lf 55528088969221) (lf 1468220762355195910) (lf 123709890961617) (lf 3260721)) (node (lf 15906349229) (lf 7449747535) (lf 68726792429613) (lf 3178861)))) (node (node (node (node (lf 4630585349) (lf 1179664) (lf 4630585349) (lf 4630585349)) (lf 12819226767) (lf 53331750363153) (lf 1958063)) (node (node (lf 44533509398537) (lf 117660629778496) (lf 44533509398537) (lf 44533509398537)) (lf 12953395353) (lf 119311441666201) (lf 8523833403)) (node (lf 1286173) (lf 864796144299327662) (lf 123709890863261) (lf 3178773)) (node (lf 12282355879) (lf 468418346611163204) (lf 468429893160960036) (lf 3350935))) (node (node (node (lf 4764917767) (lf 117657945423896) (lf 4764917767) (lf 4764917767)) (lf 12953460909) (lf 15101206673) (lf 1007699)) (node (node (lf 12013723795) (lf 138552693194836) (lf 12013723795) (lf 12013723795)) (lf 16845889723) (lf 9150593986187708924056) (lf 68727664902204)) (node (lf 990895282853224588) (lf 1613893) (lf 69825498701903) (lf 3326235)) (node (lf 11342766245) (lf 745549) (lf 1071984269831225510) (lf 3260747))) (node (node (node (lf 13745036271621) (lf 138548935098396) (lf 13745036271621) (lf 13745036271621)) (lf 1466533) (lf 6241820755) (lf 2056371)) (node (lf 47830433718279) (lf 139101174472891) (lf 16846119067) (lf 69827176546366)) (node (lf 10625756967207516176400) (lf 125907571875973) (lf 1843297) (lf 3260711)) (node (lf 3288702989) (lf 14027432133) (lf 1908905) (lf 3211615))) (node (node (node (lf 110512261243017) (lf 116559507521576) (lf 110512261243017) (lf 110512261243017)) (lf 12282290327) (lf 122610110881991) (lf 2040055)) (node (lf 1253401) (lf 69823350956091) (lf 51132995575837) (lf 3252619)) (node (lf 11611218085) (lf 113812943986823) (lf 8302034753247350751392) (lf 3195187)) (node (lf 3288719399) (lf 7449862223) (lf 15906676941) (lf 3342701)))) (node (node (node (node (lf 4630814725) (lf 116557896908816) (lf 4630814725) (lf 4630814725)) (lf 35737416622121) (lf 123709085573321) (lf 17114718415)) (node (node (lf 2951695242168969052172) (lf 138551351017536) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 4228358203) (lf 123709622493337) (lf 16980599003)) (node (lf 4093911069) (lf 1144019321196298414) (lf 139103053717661) (lf 3293461)) (node (lf 1384489) (lf 114912455614661) (lf 130307497435301) (lf 3260741))) (node (node (node (lf 11208302727) (lf 138548666662936) (lf 11208302727) (lf 11208302727)) (lf 12953460881) (lf 5704933395) (lf 679987)) (node (node (lf 5704458259) (lf 136353804124246) (lf 5704458259) (lf 5704458259)) (lf 1548349) (lf 6376087635) (lf 139105067180253)) (node (lf 53328528777241) (lf 46734143692805) (lf 12913288357932669026382) (lf 3277089)) (node (lf 8560081976655523119240) (lf 1794253) (lf 1908841) (lf 3211601))) (node (node (node (lf 40133852274697) (lf 1572928) (lf 40133852274697) (lf 40133852274697)) (lf 1499191) (lf 990910679573217476) (lf 9224480056518695862450)) (node (lf 10256632912558071889926) (lf 12953559213) (lf 68725987057755) (lf 140203773386943)) (node (lf 123705863938193) (lf 954875284611965060) (lf 53332555735073) (lf 3195179)) (node (lf 7315234853) (lf 15906480325) (lf 15638241481) (lf 3318163))) (node (node (node (lf 9887797121271134789636) (lf 138549740404776) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1499305) (lf 9076798002144061571222) (lf 17114783927)) (node (lf 2214797321) (lf 69823216705591) (lf 105181121531399715726917660) (lf 3326211)) (node (lf 125905424130181) (lf 14430101703) (lf 1013430876934635680) (lf 3178813)) (node (lf 4228243495) (lf 14966989007) (lf 15906480301) (lf 3260783))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ba46bc68f0db1 0x18dc22d48d98876 0xc440e748db8d6a 0x18dc36c430d861a) (w 0x237e2ed83ac91bb 0x1c60358071001d 0x1b2e36786450d95 0x1b3e33e854f08f5)) (q (w 0x23860288059000d 0x16962d286470b55 0x71c180818904d1 0x1bdc3a2876102e6) (w 0x1c37686f50dde 0x194432d85b482e7 0x193c32a86e08b57 0x1124335846091c7))) (q (q (w 0x4dc157811491cb 0x18e413548e7825e 0x23ae31f846e91d3 0x117e233864908bd) (w 0x19ac362865508c1 0x19ac34e86c488cf 0x11f4327848291db 0x120e2a3837308fb)) (q (w 0x1d5a477c35508c5 0x192c36247579002 0xa44146887291e3 0x224c250889491e7) (w 0x12b445148f5913a 0x128c45a48f7894a 0x20d247bc8f71156 0x23dc41e88330942)))) (q (q (q (w 0x23e634e86c891ef 0x21fc43e85f511d9 0x1eca47dc8771102 0x59443348fd901a) (w 0x2406218857491ff 0xb8c481c66d11f1 0x229c25188b2920b 0x12a424f88a2920f)) (q (w 0x18ec2cb4907920e 0x1314154810c9213 0xaa61bc8480821b 0x20c2262c6370da9) (w 0x23ce479882d0516 0x242e44984a91131 0x1182486c69d0d8d 0x128c443490f8ce6))) (q (q (w 0xbec36c4911910a 0x1cc640687309227 0x38248ac72501bd 0xd3422f49178e4a) (w 0x246e218857e9233 0x1b2a044c0890265 0x1bf4395491d8bea 0x1d943ef87b88dfb)) (q (w 0x73a395c1c70776 0xdec007491f8c36 0x19b417186c89243 0x71c38087669247) (w 0x249632484808ecf 0x1b22493c44708c1 0x73a494c2ef0cda 0xbcc197492b8d42))))) (q (q (q (q (w 0x24be1488878925b 0xf0a393c8070e4d 0x21c2498c50b0a3a 0x1cb2499c2910502) (w 0x17ec365472d8e02 0x117a49bc521126b 0x24a249cc34d0a3a 0x24f628f893b8d3a)) (q (w 0x20fa49fc313039d 0x56c433494189d6 0x251634a86d89287 0x15d24a3c69f09b1) (w 0x14341e149498a2a 0x1d963b281c69297 0xf0a4a6c5191251 0x44426c494f87ba))) (q (q (w 0x8d4319495188a2 0x237423749538bfa 0x255e49c83c292ab 0xcc24acc073020d) (w 0x1ae24adc21d0272 0xa5441a495d8d1e 0x258617d832e92bf 0x169a4b1c2fb04d1)) (q (w 0x1a9c32f496586a6 0xeec47e87fa92cf 0x244a4b5c61112d3 0x1a7437049138c72) (w 0x674104863092db 0x25c6030881292df 0x73a4b9c8070de9 0x1ed24bac2db05da)))) (q (q (q (w 0x25ce1dd800712e6 0x1c37886f31229 0x245640387b48de7 0x11b24bbc6350b29) (w 0x18042d049798a6a 0xb7417881ce8c03 0x1486290894a85bb 0x2ea37fc7010dfd)) (q (w 0x20243d84701849e 0x252e03f83bb0e12 0x25ee22d863b0b25 0x1b5a4bec2510cbd) (w 0x1a7c32f497f8c22 0xf0c30381ce9303 0x1b2c364869f0d42 0xf0a4c1c52105ba))) (q (q (w 0x261e34f89858bf6 0x12bc4c4c3a50c61 0x26364c483869317 0x6724c7c14b0ac5) (w 0x12c4c8c2110526 0x226c19e88929327 0x265e2fb85a0932b 0x1a8c34584770aa1)) (q (w 0x100c4c986e30c8a 0x16c42d685570cee 0xff42ff83c29327 0x6e44ccc6310c56) (w 0x8440ce899b839e 0x1b8437486a30d4a 0x16b402586771326 0x17fc31449938b62)))))) (q (q (q (q (q (w 0x73c23b84af074a 0x1a8c35283c30d16 0x1ba437184030c8a 0x267622a855704e6) (w 0x267e31881e90c51 0x19dc4c981971339 0xc5a4c9c5b10b5a 0x11dc370499d8532)) (q (w 0x11dc322868a9343 0x1a2a4d1c6e90dc6 0x15424d2c6650916 0x1ba437184030d46) (w 0x198c304862a934f 0xc5c0e582b30cbe 0xace10882990372 0x26a6314899f0c11))) (q (q (w 0x15441df84d10565 0x8440ce86e10806 0x1a944ce42b38096 0x12c108819d0566) (w 0x26764cc81ce8567 0x11a435585570565 0x8240dc819c8567 0xe1c34589891357)) (q (w 0x1ba437184030c8a 0xace234804b0566 0x269a4d6c3a5133d 0x19dc23482b304e6) (w 0x16bc2d885ad0aae 0x269e33288628567 0x67435186a51335 0x11dc10882730dc2)))) (q (q (q (w 0x73a4cdc04b1346 0x1b8410489af8d4a 0xff42018631133e 0x266c45884a1070e) (w 0x264c15989a70d16 0x16c42d6804b0cee 0x264e06c84728567 0xff4318499b8a6a)) (q (w 0x26244d9c3871363 0x12c0ce82091313 0x19dc3458283136b 0x26224dbc5ad0b62) (w 0x16c402589b70372 0x26de2d686770d16 0x19dc4db89a510c5 0x4024d3c9a70b5a))) (q (q (w 0xcf422d49b7819e 0x26ee34786b49373 0x71a4dec5eb0d69 0x1bd437b87618ec2) (w 0x1bd400349bf800e 0x198c2d049c18dee 0x2716108819c9387 0x271e10882090669)) (q (w 0x3c35484d70175 0x73412b81830cbe 0x198c355819d09af 0x18c41ed86088d53) (w 0x72410489c98c56 0x17141cc49cb833a 0x272e14189ca939b 0x18c4e649cf8d56))))) (q (q (q (q (w 0x168c14186a8939b 0x1aa634786b50bd6 0x169c2f5833711b5 0x67426b89d18b46) (w 0x11e427586ab0506 0x19dc34584af08ea 0xe2422a85af0aae 0xacc4d38293139e)) (q (w 0x198c02585ad0b62 0x16c42d6804b139e 0xcf41cc44d78526 0x274e21d8978939f) (w 0x272a4eac2bf0d71 0xa4c35585b10096 0x17408049cb8b5a 0xa0c1d2896e93af))) (q (q (w 0x1a2c2d8804b115e 0x262a4ecc5ad0cee 0x1aa24c5c4550aae 0x8244c5847908ea) (w 0x272c4ec8283033a 0xa4c26b86670d16 0x19dc15989a709d6 0x16bc2d885ad0096)) (q (w 0x135e1eb835e8567 0x11344b346a9804e 0x262e3b3880492cf 0x269e446833d1109) (w 0x6ca4e5c3cf0d69 0x276e2e289d980c6 0x1b5a4eec193039d 0xcfc45449df85e6)))) (q (q (q (w 0xf7c1af49e1868a 0x279634686b493c7 0x164a4f3c4170acd 0x18c1cc49e98c6a) (w 0x1ed63da83ba93d7 0x27b617582d9039d 0x27be22d86370d71 0x198434e89a10d15)) (q (w 0x27c645788ad1343 0x12c4d182731321 0x674350897c9323 0x267c10481b9039e) (w 0xba44e349f38c62 0x4fc45088591306 0x27ca174c1390296 0x11d41748567081a))) (q (q (w 0x264446a86610d16 0x273444042e98096 0x198419e89830326 0xd9446a88cf10b2) (w 0x72c18b498389da 0xa640dc89c91323 0x26841088273033a 0x19dc4f889831346)) (q (w 0xde42d885ad0096 0x16b433b82e906fe 0xba61bf85af0b62 0xf0c0e786050b45) (w 0x67435186a5036e 0x11dc10882730dc2 0x198c025868b1346 0x16c42d6867711aa))))))) (q (q (q (q (q (q (w 0x168a0dbc37f0b5e 0x181633184778bea 0x27cc2fa86a91385 0x6dc34584750c0a) (w 0x12c33b82e90cc6 0x11542d785b10b5a 0x31442541b786f2 0x1816121825c85d3)) (q (w 0x1aa637b86f511c1 0x258a37ac6030b45 0x79c36546f78486 0x12c4f983d91332) (w 0x1a841e181cf0c0e 0x9c4303c65f0d3e 0x16c42d686770cc2 0x23860cb837f0b5e))) (q (q (w 0x19844c1c4750d15 0x23862d6867711c2 0x211a4d0c0c51091 0x268437b89f1818a) (w 0x52c09f884893eb 0x1b2429089f493ef 0x1a7c32f828f04aa 0x19dc31585fb0786)) (q (w 0x19841bf85b1030e 0x2384025819d0412 0x20ac15981b70526 0x1b620dbc5ad0b5e) (w 0x260c0db42558c72 0x6de2d686770cc2 0x1a470c4e908b5 0x354376c6ef0dda)))) (q (q (q (w 0xacc0db886c8ddf 0x260e2768562836f 0x11c24fac13f0ac5 0x33c23949f981b2) (w 0x27f621d89f893f7 0x116a4ffc52d0ac5 0x3540804a01866e 0xace159886c9407)) (q (w 0x18c2502c69d0dc5 0xafc1984a079356 0xf0c32a84cb0d92 0x18a410e85fb13e6) (w 0x16bc2d8804b0c62 0x1a2c2578375074a 0x16b433b82b30cc2 0x52c2ab8455036e))) (q (q (w 0x13b442349f39056 0x281e12f8a069413 0x230c14c89c51409 0x271612f89fd112e) (w 0x282e44b82871111 0x67444882111409 0x2812143c299050e 0xa1c450888304e6)) (q (w 0x274c5054287938a 0x19dc02585b1050e 0xe944f98a0706ca 0xacc330868b095e) (w 0x155c33b8455036e 0x20ac2d885ad0096 0x225424589b4836f 0x22c42508386850f))))) (q (q (q (q (w 0xf0c37b8980874b 0x22e4443862b0bf6 0x26c41d289a508ea 0x16bc2d8804b030e) (w 0x19dc330868b036e 0x11a44c443a58b5a 0x65c5028287074a 0x12c10882090326)) (q (w 0x19dc34581b70b62 0x262a143c6610b5a 0x1b64102861105ee 0x262434543a58daa) (w 0xa0c0ce46f788d2 0x1bda4c0c04b050e 0x12c4c081b90cc2 0x1bde2d686770b62))) (q (q (w 0x26061bc84a11161 0x12bc1bf84750c0d 0x16bc2d885ad0aae 0x9c6025819d04e2) (w 0xa4c138848b10c9 0x6dc14386f71302 0x19842d686770d16 0x112c00741b7851e)) (q (w 0xa1e1ae85a684e3 0x40223ac63f08e1 0x14b423f45af80c6 0x1cba303c563019e) (w 0x18c42d46f79012 0x14d4440472f90c2 0x6dc159498190f2 0xace3f785f2836f)))) (q (q (q (w 0x21b24c4c06d0145 0xa240db49b58cc2 0x19dc24c868a938b 0x6da4f9c1b70b5a) (w 0x16c42d6896f0536 0x27cc1c383fd138a 0x12b4345496f8096 0x6dc4b785ad0cee)) (q (w 0x7244e4496f936a 0x262c30849b5833a 0x281e1f7820513e7 0x197a505c4ad070d) (w 0x1f5a15cc2bb0572 0x150447ec3bb11fa 0x26260408988941b 0x672507c2290661))) (q (q (w 0x6dc0258a118536 0x1a2c33189c89427 0x100c505868a942b 0x268c37186e90c8a) (w 0x126425689b29417 0x82402586ab142a 0x6dc4e28a130392 0x25bc33b85ad0b62)) (q (w 0x198433189b4836f 0x1a2c144829b1356 0x284214dc8cb0956 0xa6c50582110512) (w 0x263434542898096 0x1b8c37486450806 0x26ac0ce82111346 0x26644d7429b8096)))))) (q (q (q (q (q (w 0x72c4e444998d46 0x1a2c18b86610cc6 0x100c1c386e3094e 0x64c14c84990dc2) (w 0x19dc2d689ab0536 0x22ea14cc04b0b62 0xa6441c888b1326 0xd9424c86e10a5a)) (q (w 0xa6c0c9804b1356 0x19dc2d685b1036e 0x12ae2a488668533 0xa6425584990dc1) (w 0x19dc4d5829b0326 0x6dc2d885ad0096 0x1a2c4d683868533 0x1ba432289af0806))) (q (q (w 0x65c13989a30dc6 0x16b402586770532 0x6dc144886f0b62 0xa2633b85ad0b62) (w 0xcc214cc44708c5 0x165214dc2cb027a 0xf6c31544998c7a 0xdd425743db8c62)) (q (w 0x2407944ab86fe 0x151c23d44ad8016 0x11342a1847a8b5b 0x3b4227848092df) (w 0x145c044498d8d0a 0x264e076800e8113 0x15b6242856d0901 0x2076031805d1039)))) (q (q (q (w 0x1efc3cdc80d0f35 0x26b621883b29347 0x16d24d9c4db0ae9 0x10a42bf49b58b0a) (w 0x15f24e4c515138b 0x16f2505c4230a8e 0x11c0ce4a1186ca 0x1b1a13cc21104f2)) (q (w 0x1042dc4a138bea 0x285e32986e2942b 0x16f250cc67b0b7a 0x184c3704a1b8c26) (w 0xa663398298943b 0x16e237fc6ff000d 0x16142e58a1f8d02 0x288e030839c9443))) (q (q (w 0x3d249fc315127d 0x197a512c00b0012 0x8c09b4a278562 0x28ae34686cc9453) (w 0x612516c9af0dc5 0x17541d84a2f86a6 0x1a3432f4a318862 0x28d628884609467)) (q (w 0x28de2fb834f0b41 0x28e617382d7039d 0x1b5a51dc5850b65 0xdf45184a3d8d1e) (w 0x223c16588469463 0x1b9430d89ae947f 0x24543ce4a418dd2 0x1ba248ac3490776))))) (q (q (q (q (w 0x2332373c6e70c96 0x612374c8ad067a 0x120a521c02303d6 0x19e44d24483891e) (w 0xa662468298934b 0x1bd24b2c66f12c9 0x5644c446f58cd2 0xa1e33782869313)) (q (w 0x1a522c67308c5 0x1bc400346fb8df6 0x1e37c80068de3 0x71a37cc75d038d) (w 0x1d8c0e3475d8ebe 0x1d7e3bc8248838f 0x9223b1c77b0491 0x1df412447778eee))) (q (q (w 0x9263ba82488ef3 0xeea3bac7b10775 0x1edc1dd477b8f66 0x1ec63dc83ba8efb) (w 0x11121ddc7bb0775 0x1f2422247b38f96 0x1ede3f28582888b 0x160a3dcc7e90b05)) (q (w 0x1f9c2c147bb8fc6 0x1f26408869a8b07 0x1a6a3e5c80b0d35 0x20243c5469b901e) (w 0x1c4640487108f17 0x1d42391c8090e45 0x20243d247519012 0x1f5640487d48f4b)))) (q (q (q (w 0x1be23f1c8090ff1 0x202412446f99012 0x1dd640487748493 0x1c62222c8090889) (w 0x20343a34719901a 0x1e0640687808e8f 0x1bc23f2c80d0fe1 0x20343ae46f1901a)) (q (w 0x1dde40687768ebb 0x1eea3bdc80d0ef5 0x20343e547bb901a 0x1c6e403871a8f97) (w 0x1d523a4c8070e91 0x201c3ce4755900e 0x1ea640387a88f3b 0x1d7a3f3c8070fd5))) (q (q (w 0x201c3db475f900e 0x1d2e400874a8f6f 0x1e7a3f4c8010ffd 0x2004386479f9002) (w 0x1dbe400876e8e1b 0x1f0a3d5c8010f55 0x200400347c39002 0x71e40081c6800f)) (q (w 0x1c1a3bec8010ef9 0x1f7c38747078fbe 0x1c7e3ef871e8e1f 0x1e823a0c7df0e81) (w 0x1f7c3d647a18fbe 0x1f163ef87c48f5b 0x1f723e9c7df0fa5 0x1f7c37d47dd8fbe)))))))) (q (q (q (q (q (q (q (w 0x1ec63ef87b08df7 0x1d3a3cac7970f29 0x1e5c39b474f8f2e 0x1d6e3cb875a8e6f) (w 0x1e22390c7970e41 0x1e5c3a147898f2e 0x1dce3cb87728e87 0x238c3cbc6190785)) (q (w 0x1fae2a583c28fbf 0x119c22485fb0fbe 0x119e335851108c2 0x3a3efc06b1461) (w 0x117c22587f186aa 0x1fe6335851108c2 0x1ffe2e385c31151 0x20062ef83530765))) (q (q (w 0x654403c6830b71 0x17dc21686289013 0x20362a287ea9017 0x203e21885e90761) (w 0x165c0ec83cf0e55 0x86418b48118b2a 0x28c634e896d0dca 0x11cc22183691381)) (q (w 0x17044674a4788de 0x17044304a49915e 0x17044424a4b90d2 0x108c2ba4a4d911a) (w 0x1192528c54b149f 0x90c1354a53866e 0x82c10b80a094ab 0x165431a86b494af)))) (q (q (q (w 0x10fc21e897294b3 0x126624c826a94b7 0x270252ec69d0dc9 0x14c44a24a5f81a2) (w 0x2c6058810a928b 0x6ca530c6550901 0x25ca531c10104ce 0x1a343644a6581a2)) (q (w 0x29a612289be94cf 0x29ae0d8826902de 0x5bc0c680bf137d 0x29b60da81b302da) (w 0x38c537c0070e51 0x2fc539c03514e3 0x29d608081b3018e 0x57640c815d108d))) (q (q (w 0x97253bc0f904d5 0x5ac52ac0f914aa 0x1bfa53cc66d036a 0x31c05f8a7b81aa) (w 0x14437f4a7d8202 0x2fc53e8a7f80b2 0x914068826a9503 0x6340c487670dfe)) (q (w 0x6d40d9816f02da 0x2a16123826a9507 0x29fc5414a8781a2 0x6243b04a7f950e) (w 0x2a2626e845a9507 0x158a545c27d10b9 0x2a3e26e8a8d8a62 0xc22548c67d14b9))))) (q (q (q (q (w 0x1902182c305038a 0xc3c43743098b1a 0x15341e14a9390ba 0x2a5e31f826a952b) (w 0x97254cc5890c81 0x1a843644a9b82d6 0xb4c0e38784953b 0x2a86003871c953f)) (q (w 0x29ca546c4e11519 0x4040d980bd0186 0x16540b7834694e7 0x2a9631a8aa38b26) (w 0xf7c12e802706c1 0x118423286570912 0x19b428f86c90d96 0x1aa43b04aa7888e))) (q (q (w 0xcbc17a82f914c6 0x1aa605e8331058e 0x1b3a554c1e3153d 0x14241e14aab86e6) (w 0x2abe05e86fa955b 0xe72558c63904d1 0x2ad60318ab3867a 0x29a255bc18d04d9)) (q (w 0x9bc13580c7031a 0x1bc0544a69950e 0xcd442f406f8102 0x2aee09f88429573) (w 0x297a55eca8b10bd 0x2afe1368a5f81aa 0x5bc55f82470199 0x11ea55fc71b0362)))) (q (q (q (w 0x30c53d4ac186f2 0x159a53dc0bd0202 0x1dfc1674ac389d6 0x2b1e1518ac58df2) (w 0x2b2606380bf1381 0x1a4c1368761031a 0xa7c5624acb8c72 0x2b2e5348acb0d72)) (q (w 0x6a40d08abf0ec1 0x2b3631a86930b2a 0x2b3e18381c70f21 0x2b1c35a4ad1853e) (w 0x941b04ac78d7a 0x19cc09b846507c2 0x2b56244846095a7 0x2b5e22386731126))) (q (q (w 0x257435c86911419 0x1d9414f86d695b3 0xd1a56dc7b1141a 0x2b760da859900b2) (w 0xb1456fc6930d71 0x5d437d874c95c3 0x23be33988ee95c7 0x1d724c9c0ef1325)) (q (w 0x8b4534876b05fe 0x7f436b4a6983b2 0x29a45454ae583f2 0x5240a58ae501f2) (w 0x19b434686c695cf 0x2b9e2f58ae705de 0x2ba60fc81fd0db5 0x2b9c575c90d10dd)))))) (q (q (q (q (q (w 0x217c177866d0bd6 0x1bb2573cabb0296 0x164408081b1006a 0x116c02e80c7017e) (w 0x1dd43e2843d0836 0xfb42f987ef0fea 0x2bb62b385630796 0x7645768ae710d9)) (q (w 0x18e453b4ae78712 0x17f40c28a5495df 0x2bbc36b860b0c5e 0x10d4037833505e6) (w 0x19b40cf8abd102e 0x5240a582ef0272 0x29562fe890c80df 0x2ae44378af1861a))) (q (q (w 0x52c09c866d00de 0x1be0a5885f05de 0x2ae636b860b0c5d 0xeea037c06f1575) (w 0x2a3c42e8af39502 0x17f41868a9095eb 0x2bd44378af7921a 0x14b4336834304fa)) (q (w 0x1efa57ac2ef07da 0x92c54d4af98ef6 0x2a0401a88830362 0x40405f83bb0dfe) (w 0x2be420d805d0452 0x974125829c95f7 0x40401a81b095fb 0x99c1554aff80a2)))) (q (q (q (w 0x6c416a876501c6 0x8a411282210202 0x1e143e3841b00ba 0x1c37f86fb0e52) (w 0x5ac2ca863d15fe 0x130c26080bf15fa 0x45c1778af515f6 0xd0c1c4819f01ee)) (q (w 0x19b4573897b068a 0x1bc2b3856307da 0x17f41864ae7843a 0x2bee062884295eb) (w 0x2682580caf90835 0x2b9c57d4b038452 0x2ad44304ae790da 0x17cc3f2876a960b))) (q (q (w 0x7641e58b07845a 0x25ec19e88609613 0x2c3607c826e9617 0x2c2c58481f903ee) (w 0x5240a58b05157a 0xace3ba82b2960b 0x26e2587c1d90796 0x7645878aed087a)) (q (w 0x2c2c2b3856307da 0x6c2573cae7160a 0x2a9c4314aed80b2 0x2c2e55d8b0585c6) (w 0x2b5a582cb051085 0x52c44a89f70a3e 0x2c4643683891616 0x111c28f82ef15a5))))) (q (q (q (q (w 0x4e4585889513ee 0x7641594b138296 0x7dc5588ae4962b 0xe41b84ab183f2) (w 0x2ac411681d30362 0x14c43bd876b0f4e 0x184436a4b1787e2 0x204458dc6351633)) (q (w 0x1fec11681c303a6 0x1da2408c77b0ed6 0x2c7e1168b1d8df2 0x21b2590c01d0b31) (w 0x2c465738b111626 0x9a2589c2ff04d1 0x164c2cc863d0342 0x12243408ac09647))) (q (q (w 0x14b44318ac1888e 0x2c9e0ec85f2964b 0x2c4a594c3730785 0x1bfc3d14b13848a) (w 0x25ca595c01d068e 0xacc595859902de 0xace29880ab01aa 0x11fa592cb250ac5)) (q (w 0x25b2596c4470912 0x9b2597c6810c26 0x2c82598c101034a 0x3543788b2182de) (w 0x2a8c31e8b3101a2 0x1efc3cd87e5164e 0x2b9c5924b338836 0xd044e64b259622)))) (q (q (q (w 0x3541dd8b170dfe 0x2c0403181010156 0x218258bc53107da 0xc8442e8b170826) (w 0xacc4424b3584fa 0x105c11284150202 0xfb413e8b3500ba 0x2cd657b88908567)) (q (w 0xb8c336852d04fa 0x6c40b786fe966f 0x2c242f981f70fee 0x181259cc32103b2) (w 0x1654320860582d6 0x75c0ea81289677 0x16340d881f7045a 0x1c3b5871d019a))) (q (q (w 0x1eba59ec3410de2 0x27340b783710dfe 0x130459d8b3d0b32 0x2ce450684bf0986) (w 0x18c08080ab01aa 0xc8433683ed1666 0xbcc5484b3985c6 0xf2c2098b23115e)) (q (w 0x14b459b8b39078e 0x105c57b88ae966f 0x159c17182b3166e 0xace33685630a5a) (w 0x2bfc071872d0775 0xeec17b8766966f 0x8b259cc21f065a 0x1dd40e7876903ea))))))) (q (q (q (q (q (q (w 0x2cfe0cb8974967b 0xbb416d8b391679 0x5ac0e98afd057e 0x104c08080ab166e) (w 0x67c07b886100c6 0x2ce6298866d07da 0x2c3c17d83c71645 0x25ca59ec8931602)) (q (w 0x2c5c17d8b230682 0x40458780ab01aa 0x2ce459e80630826 0x224a587c53107da) (w 0x2ce61148b17882e 0x273259ecb2f115d 0x38c57f80370b22 0x7642f987ef0e46))) (q (q (w 0x2d0603181010156 0x29ba597cb2f1141 0x2bfc2cc80e30682 0x29be03181010156) (w 0x2d0e152875f0ec1 0x27325a2c21512e9 0x2d0c53880370612 0x5bc57e82bf065a)) (q (w 0x12fc2608a6f02d6 0x2cbc10f8223141a 0x104c08080ab1682 0x67c07b8b3d00c6) (w 0x2c3c33683ed0a5a 0xbcc59143099672 0x19f41e383cb0dca 0x2c8e4578b330d3a)))) (q (q (q (w 0xdc44e683410dd9 0x7642f987ef0f4a 0x40406a80ab07da 0xb040664b3380c6) (w 0x1c37d871d0eca 0x16641338341065a 0x1d9259ec0ab0362 0x5bc53586fb05ea)) (q (w 0x87c1118b3d0342 0x2ac06a8b33165e 0x2c8c03184130202 0xacc59c8b0f0612) (w 0xfb42968ae7164a 0xace58885670ac6 0x21b2184c69712fd 0x1dcc1dd42b38566))) (q (q (w 0x2b940ea85ed045a 0x257429885370d6a 0x52c55e4a6b8d1e 0x7e40fb826e95cf) (w 0x76407c8acb161f 0x2bbc0fc8ac69597 0x2b2c35e86b503aa 0x2b2e0a5813f15ce)) (q (w 0x2b4458f82a114ed 0x7e41344aef83b2 0x18e456681a11623 0x1af435a8a5903aa) (w 0x1a4c57786b8959b 0x1e0a577c1d9163e 0x1ae40b782cf1382 0x3f406a86390362))))) (q (q (q (q (w 0x7dc543826f04d2 0x2bbc591c1c503f2 0x29ac5738acd03b2 0x4fc0a581491596) (w 0x2b943088ada94d7 0x1ec4401895d03aa 0x1a3c35a85ed0a62 0x106a565c56707da)) (q (w 0x15042f6843d1372 0x1a4c3ea87c50d6a 0x8b458f87690ee2 0x75435e4acd87da) (w 0x106a592c5ef15b7 0x116c3c2833d0f86 0x2b64062843d059e 0x2cbe2b383ed141a))) (q (q (w 0x2cce2f6834312f5 0x2c9456681c5165d 0x106a566cb330ace 0x116c3b2833d0f8a) (w 0x283456c843d0586 0xb0c56f4b2f87da 0x87c597856695bf 0x2b365998b25159a)) (q (w 0x6c453882650c81 0x116c2c8858915fe 0x28345638691087a 0x40406380c5017e) (w 0x2b3402e82290442 0x159c1f68b251666 0x2cbe1b889cc959b 0x2cf606680010682)))) (q (q (q (w 0x106c03181010156 0x1e943e286b50bda 0x1dc43498ae10e32 0x8b458f876b0ed2) (w 0x2d062b383ed164a 0x2d1e4428b2d110d 0x106c3df87770c81 0x162c5388037139a)) (q (w 0x6c4055816f0b22 0x2f416747778202 0x106c3df87810de2 0x2d26031805900a2) (w 0x1f043d78b2f0835 0x164406a89c10dfe 0x6c43bb80d102de 0x12fc35a8b490202))) (q (q (w 0xfb45068ad90d22 0x27a435a47778ace 0x1dda5a4c5ed078e 0x2c945a081c503ee) (w 0x1dde53585671692 0x1a4435c82cb1679 0x18c080872b0156 0x1c7c3d687c50836)) (q (w 0x159c5a483ed0eca 0x268c20d4b3d95be 0x1ddc10f8b3c9347 0x19023bbca6b164a) (w 0x2a840664b3d8b16 0x2d063408b2c9543 0x2cb44304b4b915e 0x14b44318b4b0cfa)))))) (q (q (q (q (q (w 0x17420b8101019e 0x159c5658acd0eee 0x2c7a3bbc2b314d6 0x257446b8ae9053e) (w 0x2b2e0b58afc94d7 0x2b365928aef158d 0x4fc5668b251645 0x29ac57381490296)) (q (w 0x1ddc2b1814b0292 0x1b9a159c2b3164a 0xb8c12e47778c26 0x19b41718af694d7) (w 0x40405586fe959b 0x215a577c1a902de 0x22e257bc2e305c2 0x27043b64b239696))) (q (q (w 0x2c16582886c964b 0x7640e983070931 0x1e3c3b6822d0386 0x2c242ca4499961e) (w 0x2cc458781a90c7a 0xf1c1a34b2d8202 0x2d361e58b269697 0x1fcc3d18b4b0b32)) (q (w 0x287a5a7c9c10dfe 0x287e45785d506f2 0x18c25a8c2a7060d 0x18c0d84b538c26) (w 0x2bbc5764b558322 0x2bb63f787f70dda 0x19b45abc97504b9 0x2d66125827d113e)))) (q (q (q (w 0x2d6e1dc83b70835 0x13241f1854f0785 0x23e44868b3516bb 0x220c448866d05c6) (w 0x13c40664b35911e 0x1dac38c877b09d2 0x4040fa80ab045a 0x74c0d4816f16b2)) (q (w 0xf4c2cc4b5982d6 0x2f42804b5f879a 0x27043e88b61817e 0x1b5a5b1c7b50efa) (w 0x8b430881c30606 0x1e443b9880315ca 0x1df41dd87b10c6a 0x2d645af8b150b2a))) (q (q (w 0x1dce29b84bb0ab6 0x26c1ea81251295 0x2ac0b78a710062 0x252c5af8b369297) (w 0x17411281010156 0x156425d85370ee6 0x2bc22247738ab6 0x217a22bc457097a)) (q (w 0x76458344bd84fa 0x29c61f786109297 0x1da434b87e30daa 0x2ba40e9822d163e) (w 0x1d6c5aa8b4a960f 0x1fec40284dd0f36 0x1b541f786111022 0x16542cc8635003a))))) (q (q (q (q (w 0x2ba45848b0715fe 0x2b52583c5650792 0x2c0c44a8ad5888e 0x2ce43368afd05de) (w 0x67c07b827d113e 0x35406886f09607 0x8b4080876b166f 0x2ce60e981a902de)) (q (w 0x18f400e8a651661 0x2d7c58a85950b32 0x49403f4a6595fe 0x1c24047809b07aa) (w 0x34437886ed0e26 0x5bc59c810101aa 0x14dc53281d30352 0x2d562ad85590976))) (q (q (w 0x18f422c8a690b25 0x6840d4826d157e 0x2cdc0e9822d0eda 0x74c0b7822d0ed6) (w 0xd1c1b8839a94d3 0x1fec401879b0f5a 0x1e7c1a34abf8c22 0xfcc280839b0fa2)) (q (w 0x2c8422c8abf0772 0x2afe13681a5031a 0x2afc07e82670361 0x18f431a86d90daa) (w 0x2d7c4a585950b32 0x4fc0a4855f14d2 0x1ff453840fd9562 0x18d400e89c10daa)))) (q (q (q (w 0x16542cc8aff01a2 0x2ac45848b39165a 0x2a8c22c85929297 0x20145a68b1b14d3) (w 0x6845778aed0f46 0x99c4a24a718792 0x299653881b114ca 0xacc2ad80fd1579)) (q (w 0x1dce3b9885c81fb 0x1dce3b98ab116a9 0x252e2b2894b160d 0x29c612e86570d91) (w 0x220c551c66d05c6 0x2d3a55fcb03111e 0x2c0e590859908b2 0x2d343f7872301c5))) (q (q (w 0x2afc0b58aff1606 0x404055841709b6 0x354532472380ba 0x104408080ab0e46) (w 0x15944a5805d082e 0x3f4159877315d2 0x1c8e1e98b1481fb 0x13a4278871d0199)) (q (w 0xcb417b872b038e 0x4040558afd057e 0x3dc0b581a902de 0x87c0a58321033e) (w 0x14dc25d866d0446 0xbdc3fd897e8ee7 0x165431a872b0ef6 0x1c8c3b9894b96be))))))))) (q (q (q (q (q (q (q (q (w 0x87c15984bb0a6e 0x1fda3b9c0fd0446 0x332532cb270ece 0x1b5255fc4dd09c2) (w 0xfbc5348ae98c6a 0x1e8c55f872b081e 0x29940e387670e3a 0x2bf415f832d05ee)) (q (w 0x6a40b781010156 0xc840cf80f702d6 0x15941e48223043e 0xbdc4a24b038296) (w 0xe92583ca650e46 0x2c1e58385950c6a 0xbdc31a8a650b29 0x2c1c1f786db0daa))) (q (q (w 0x15945818b078792 0x52c159866d0ee6 0x1dce07e8223043e 0x1cac3fd82f70611) (w 0x12244564b098ef6 0xe74339844708c2 0x2c2427483cd116e 0x14dc391894b0352)) (q (w 0x87c26d85590976 0x1a5c36c47238446 0xfbc5744b0985ee 0x2c24532872b0b26) (w 0x19cc45b8a8f08b2 0x15941e48b071606 0x52c15987730e46 0x3f607e8223043e)))) (q (q (q (w 0x2caa391c4bb1419 0x2cdc136477388b2 0x2c7c11682450ed6 0x2b5e56b889495d3) (w 0x29c2581c3d30b25 0x19cc45b4a718cda 0x1e743e78500960f 0x11643b98347017a)) (q (w 0x1f3e3398ad48f3b 0x165a58dc8ad116e 0x18f412380630ee6 0x2d7c57f8b310202) (w 0xb8c47c886e8ee7 0x217c26d886d0cda 0x16ca595c2b301fa 0x184c2ea8b2d86f2))) (q (q (w 0x1c6455f877a9663 0x119238cc41b0f7e 0x2cfc13d4abf888e 0x29c415f832d05e6) (w 0x2174342886d0496 0x5ac15984db019e 0x2cac0a581a90202 0x1c8e5af8722966f)) (q (w 0x1f941a38b270b31 0x106c05f87bf0f36 0x2d7c39185650e32 0x1c66080805900c6) (w 0x1fd457687d316c1 0xee43ce8599164e 0x18c02c81a50e32 0x1c665af8aff0202))))) (q (q (q (q (w 0x2ac37887530321 0x10d41d647238362 0x22bc41385d506f2 0x1a7459f8a1e8fcb) (w 0x19b436586c50ca6 0x28145a2827a95db 0x1b2415f832d05e6 0x166419b87e50d3a)) (q (w 0x21b43368aed0bd6 0x18c42e86850496 0x2bfc26d8723009a 0x8a410f8719019e) (w 0x1d440c847198296 0x6c42cc8b270fde 0x2d7c38c8059003a 0x3f41598b3715fe))) (q (q (w 0x3f6595821f0296 0x3f438cc25f0539 0x2cac190819f01ee 0x162c22b864081fb) (w 0x2c7c152829f0d6e 0x156c11688d70ed2 0x74c3478ae50292 0x15642088b188e47)) (q (w 0x1dbc03f822d0136 0x1c5c38e87e30e1a 0x2ac55080cd0062 0x6a40b787230202) (w 0x13cc27784eb03a6 0x2b5a391c68f15ca 0x18c1cd47e59516 0x1b5440883f30fca)))) (q (q (q (w 0x136c0a4855f0ab6 0x2b9426f84ef09d6 0x1bf407147e58d1e 0x2ac408c1910eb2) (w 0x2b940d8810115db 0x166258ccaff0d1e 0xfbc36a4b2b8bde 0x1ada59bc5370aca)) (q (w 0x235a59cc5ef03aa 0x156c3f28b1f05fe 0x1f963478ae50292 0x40458c826712fd) (w 0x1fec116805d0362 0x2cdc3ba877b0ed2 0x137c27787230fca 0x1c8e3478b3915ca))) (q (q (w 0x3343f2c7750e2d 0x6a40b781010156 0x2c6617b832c92ff 0x25fc4a5872b0d66) (w 0x13ac391814b166e 0x2b9427984df09de 0xe72391c68f1672 0xfec35b836f0b22)) (q (w 0x1e143d783bb059e 0x35400386ff0c72 0x7ec5878a8704d2 0x2ba40e281f903fa) (w 0x5242af855b15ce 0x74c27984df09de 0x7ee0b781a10352 0x252e04d84110ee9)))))) (q (q (q (q (q (w 0x1ada4bfc6ad1679 0xd1c4bf89e993d2 0x2ba4207839a95d3 0x7143ba8249059e) (w 0x1e0c03f894b045a 0x11143cf870d0ede 0x1c6c06a80370062 0x33455087170e3a)) (q (w 0x13bc0fd81010156 0x74c27584f309be 0x25fa018c16f0352 0xb0c19689e9054a) (w 0x13ac27783470df2 0xe6c207877483f7 0xdc222879f03f6 0x33455087170e3a))) (q (q (w 0x52c10f81010156 0x74c0d4816f0062 0x13ac27984df09de 0x7ee0558aa08063) (w 0x1662124c027001d 0x1f3c43143478d66 0x136c275844590c2 0x16440881b08e1b)) (q (w 0x13ac27981fb0006 0x22123cfc14b15fe 0x1c32408c8870f9e 0x52c3cf810100c6) (w 0x99c359832c8e1b 0x16400e81b10b32 0x2bfc386877303f6 0x13ac279814b043e)))) (q (q (q (w 0x1c3615980fd0062 0x1db23cfc0630889 0x7640c8822d0eaa 0x740d8859903ee) (w 0x6c24a5c1fb00b2 0x252c02e822115da 0x252c3cf81009297 0x42a4a5cae715fe)) (q (w 0x8b4155876b0e62 0x18d40ec86b3163e 0x16640fb826504ce 0x16400e81b10b2e) (w 0xe72574c0d103f6 0x7ec00e8445082e 0x2bfc3b98ae900ba 0x136c27584f309be))) (q (q (w 0x17bc4bb8b388ee7 0x16241ce836e92ef 0x183c32086b707f6 0x3fc0c68ad10116) (w 0x1dec38887e308ae 0x1dac3b4826d04d6 0x8b43d48693048a 0x3e45878499163e)) (q (w 0x5242af855b12ee 0xc4386894b0ee6 0x13bc26f84f30e46 0xacc26d80fd09d6) (w 0x22e0cb827a8063 0x2cda07ec0511405 0xc443442b38d1a 0xdbe00d81b08063))))) (q (q (q (q (w 0x2b6a1fdc0c510a5 0x2cdc185445783b2 0x1cac3ae878d0933 0x183e198832f053e) (w 0x6ca386c6130dd5 0xcbc30781ff0f3e 0x137c35883310592 0x183e19884db09de)) (q (w 0x5b40d78aff0321 0x1e343c8875d0eae 0x18c5528b368e47 0x13c453987b10be6) (w 0x1e643f782d309c2 0xc2c37c87650efe 0xcbc198829f0e46 0x6443ad87a28ed3))) (q (q (w 0x2d7c57f8a6f15ba 0x1da40b681e3035e 0x1640da47698662 0x2d6c2b2405982de) (w 0x15042b247738976 0x1dcc28083b50792 0x1e1c3ea87c30fa6 0x1406169877f0f0a)) (q (w 0x252e22384890551 0x18c02e81270a01 0x70417e81ff0366 0x1da4198832f053e) (w 0x68c136460f8c1e 0x1bec56e824701a2 0x16437c87650f32 0x13bc35982c900c6)))) (q (q (q (w 0x1efc3b9879c8ed3 0x16645af8add0f36 0x3f402c816d03c6 0x1dcc35485008ee7) (w 0xbec031805d0ed2 0x183c07e8a6305f2 0x1406198832f053e 0x6443a984990ef5)) (q (w 0x6bc2ca863515fe 0x1c8c54f816d03c6 0x13b427484eb053e 0x2fc376449989ba) (w 0xb4c53a877f00a2 0xcbc14f84990382 0x13b427580590662 0x166224cc0310a02))) (q (q (w 0xb4c0b681e308b2 0x2fc07e80070f0a 0x140427584ed0932 0xcc4197829f00b2) (w 0xd40fd44998062 0x22ba280c1b30202 0x1402307c8b90f9e 0x13cc391c0590f3e)) (q (w 0x19b4583476989b6 0x225456a88928ee7 0x9f456b479d8ee6 0x25de0b581b48f9f) (w 0x21241778a6f95fa 0x9f43b9819f113e 0x1f3e07b87cf00c6 0x221c4478af7154d))))))) (q (q (q (q (q (q (w 0x1f3e3e78883108e 0x2afc20783370739 0x136c080803516c6 0x1e7403180590366) (w 0x1da43b984db112a 0x1384278885d04fa 0x136c01887690f9e 0x184c2dd479d8932)) (q (w 0x299c59b47cf8cfa 0x23e44578a678f6a 0x2c6c23082e30912 0x2704552c4470ee6) (w 0x1b2415988b8954f 0x22dc3da82e311f2 0x18c55342b38ee6 0x217c07e89c10566))) (q (q (w 0xe642078370954f 0x2afc5528337073a 0x1bc43d382b3154e 0x13c405e885f1382) (w 0x1da43b9872309c2 0xc43ce80fd00b2 0x2282159c49909b6 0x73a3b4c89f1276)) (q (w 0x17f40538335042e 0x1b2c21a823f0d42 0x221440c815d1252 0x9f457b888f108e) (w 0x576026806300ba 0x2bdc13e8a71111d 0x136c0ae89770f3b 0x13ac24c803110be)))) (q (q (q (w 0x29a20aec2b309da 0x1594366840f0bd6 0x2cdc29b868d0c6a 0xbbc3b487b50f32) (w 0x212433689c10dda 0x1da607e84db113e 0x61409a800b0229 0x2cdc3da41359486)) (q (w 0x8c40e7497790de 0x24a4346897694d3 0x3f44e0886d11f2 0x25de57b80c7017e) (w 0x23e44bb8a6710b1 0x3f44e08af710da 0x21b24bbc0c7017e 0x1d824bbc9770cda))) (q (q (w 0x299e2c986350556 0x31c05f89770ed1 0x13a427684dd02ba 0x136c24c82b309d6) (w 0xcdc55f886282bb 0x157c3cf8445073a 0x19cc43142b389b6 0xace0ae82b30933)) (q (w 0x1b623b4c14b10bd 0x2bdc437833505e6 0x1a343508a690f3f 0x2bdc36589290bfa) (w 0x1a343cf49778272 0x25dc40a823f0d92 0x4fc57b886d11f2 0x21b433681390292))))) (q (q (q (q (w 0x156c15984eb0ed2 0x14020aec4db02ba 0x1c8a159c1b502de 0x1224430479f8062) (w 0x11f24bbc44708c2 0x25dc4314aa58a5a 0x67c07b8a6e92ef 0x130c03e812894df)) (q (w 0x270437f83bb0e16 0x5b4209840f082e 0x159c2b180350156 0x40402c81b50366) (w 0x130e15f807d80c6 0x1e7c4bb806314de 0x183a3cfc15d0062 0x1efc3ae82fd0e1a))) (q (q (w 0x2d2429683ed0836 0xcbc2b3856305e6 0xb0c159806300ba 0x225419882cb0592) (w 0x190c32286730ee6 0xace0ae80310f3e 0x2d1a307c0bd1381 0x14c406888910cfa)) (q (w 0x33c296877b0de2 0x106c30787c08f3f 0x158c1f6805100ba 0x183c54149778ace) (w 0x6cc01a816d1022 0x2b844bb8101036a 0x20462b380591692 0x2a8c4bbc16b0b31)))) (q (q (q (w 0xcdc3e0841b0796 0x17455f8b1b0c1e 0x159c2b183ed00a2 0x5ac5388b1a8c1f) (w 0x9f4408860f036a 0x9f4408460f80b2 0x183e30782e31636 0x2b640d982cd1505)) (q (w 0x27043e0841b00ba 0x158c1f680fd017a 0x218a408cae10ace 0xdc41cc460f8c1e) (w 0x2afc37883370f4e 0x159c0558035081e 0x18c08080590366 0x57415987230c1e))) (q (q (w 0x197423f4aa78062 0x5ac296825d0ca2 0x4040da8563019e 0x12dc031807d057e) (w 0x1c8c3078389154e 0x574018855701ee 0x1f02159c4990566 0x17420d80bf1382)) (q (w 0xafc56c460f80a2 0x2ccc307872394de 0x25ea553c3ed018e 0x227a4bdc3c70796) (w 0xafc198884905de 0x314063860f14de 0x158c1f68aa712f6 0xd945524aa78ace)))))) (q (q (q (q (q (w 0x4041cc8563019e 0xe24031833d096e 0xc42ab80f7154e 0x2a96159845502ba) (w 0x116c26085910d69 0xd44e08a5b0f6a 0x4040da81b3017e 0x2a9e1f680c70c1e)) (q (w 0xa7c0ff816d153d 0xcc419781b50366 0x2a9c44f860f018a 0x159c2b1897b07da) (w 0x181c0804ad5818e 0x2b541c48063096e 0x2a9432186490cda 0x574018855701ee))) (q (q (w 0x262303c2b308aa 0x1fc20d8aa5811e 0x1c2c38a87c10312 0xd406289c10f3a) (w 0x6cc05f816b02da 0x183c0638101036a 0x158c4bd83ed154e 0x57401880c70ace)) (q (w 0x296a303c6070566 0x4040d9845b006a 0x31c1ce897b081e 0x181c3cec063067a) (w 0xace0ae80310566 0x29fc34c8ad10d71 0x1e9c3d7877b0eba 0xe641ce840f06e2)))) (q (q (q (w 0x63456385910bda 0x6cc0a5813f0312 0x181e03181b502da 0xa7c4c547c19516) (w 0x1b5436c82050c22 0x16441ce855d081e 0x1f044ae868f0d6a 0x1f0603181b502da)) (q (w 0x22dc42b844715a5 0x2b563fe8610954f 0x4fc57b8b0b154d 0x11141c487c10272) (w 0xc40ae82b30ed2 0x2a9e2c886bc888b 0x25ec207803912e5 0x2ad41cc843d087e))) (q (q (w 0xcf403181b308b6 0x18c0da816f15af 0x2b7629b86d895b7 0x3e4135829f14d9) (w 0x164422d89ef0c7e 0x5b40d98189158e 0x3fc5738ac7836a 0x2ba60a5813f15cf)) (q (w 0x29b2576c23f104d 0x6245768a7905fe 0x23e407f81b31516 0x2184436866d00de) (w 0x52409f8ae915ee 0xacc2228adb0ed2 0x2bf2159c15d0062 0x7fc0d7816b0932))))) (q (q (q (q (w 0x2b7c15f82c90eba 0x67c07b8331065e 0x106c3df803110be 0x159c2b183ed1692) (w 0x38a222c05d02ba 0x298c0ff87610e4e 0x6cc01a832f15be 0x1c8a24cc1010156)) (q (w 0x5b424c88950ce6 0x2d242b183ed036a 0x18c22244998ace 0x11160ae80310932) (w 0x12665a583c71345 0x6bc2cc81ff1551 0xbf454f4723853e 0x1f543e18b5b0a82))) (q (q (w 0x5b4169877f0f0a 0x1c8e14f83ed0e46 0x1d843aa86a90321 0x2b2c19781af03fe) (w 0x17424c8723058e 0xafc14f8a6f00a2 0x67c07b8331065e 0x159c2b183ed00b2)) (q (w 0x574018885f0ee6 0x130c28046a9888a 0x1dcc354806314de 0xc402c815d088a) (w 0x1ae43488540888b 0x2a1c0c844c392ba 0xb3c37881c5053e 0x1640d78a590bde)))) (q (q (q (w 0x9bc54546a98f02 0x68c167829f0f3e 0xc8402c86a902da 0x1f3a354c78100a2) (w 0x1b5c50f85d506f2 0x804357858110c2 0x29642cb818703fe 0x2a343bd46af835e)) (q (w 0x159c1f68811060a 0x2a343ba43058ac6 0x68c18282070c1a 0x2b84166875d0d5e) (w 0x234261827d0d52 0x1c443a887d50fc6 0x106c3df87bd0f16 0x164028805d0932))) (q (q (w 0x2d24190856307da 0x624552408d8ace 0x1c943df80e30836 0x2b6409186f10e26) (w 0x6cc01a80ab0a02 0xfb402c808d0202 0x2362b38b490ac6 0x61c50f8a9110d9)) (q (w 0x190413682f30b02 0x13040568b3504d6 0x1dec3cf8531097e 0x106c3df852d0de2) (w 0x3ec13640e387da 0x164c2cc863d0346 0x126402880e30796 0x217402c83ed00ba)))))))) (q (q (q (q (q (q (q (w 0x1b5a071c27d0642 0x2b3443643058d2e 0xc243b044999646 0x2ac53d89c1100a) (w 0x298c0c484990202 0x9f412e8651168e 0x33c02c85010ee6 0x5ac0d98101006a)) (q (w 0x22b2184c1b502da 0xc2417188b71682 0x14b40718101019e 0x159c2b1808d07da) (w 0x1d940c48a72811b 0x2cea071c1b315c2 0x1d8415f82a3097e 0x158c1f6807d0776))) (q (q (w 0x6d40b685670826 0xd405589c10dfe 0x16403181b30202 0x6241b889cd0b1a) (w 0x17cc37887a714e6 0x158c1f686fb01c6 0xd405586ed0fde 0x104c02c81b30202)) (q (w 0x18c0da816d0ace 0x5b437d80e30ee6 0x6cc28080350156 0x2340318101036a) (w 0x5740188059088a 0x23628f884280fb 0x14a2071caab0785 0x25b2184c46307ba)))) (q (q (q (w 0xbb452a44458c32 0x1fc04c44998cda 0x3140b68189011e 0x1c2402e81b50366) (w 0x1bc4376841b0e26 0x2a0407e80bf0f8e 0x183c53a44c3818e 0x158c4bd83ed0986)) (q (w 0xc43ce80c70ace 0x243203ec07d02ba 0xb8c3368acd16ba 0x140611981ce8987) (w 0x38a294c76900f9 0x21bc22388610912 0x218c421850b0a3a 0x2b9c09f8a8b0c0e))) (q (q (w 0x52c09f82b302ba 0x38e018852900fa 0x38c43684c310dd 0x277a071c5290566) (w 0x8fc31783350c16 0x17ac4308817086a 0x4e4582868f0d6a 0xace22a8149027e)) (q (w 0x130e15f895d15ed 0x218c07f8ac71515 0x1ba303c14b027e 0x21b44308817047e) (w 0x130c15986070292 0x1f04582406f827e 0x38c02c806f15ae 0x57403e813f0a52))))) (q (q (q (q (w 0x236a018c8690062 0x17c202cc3c70796 0xf2c037c7b10fea 0x38e402861080fb) (w 0x21a20aec5eb0c65 0xf2c39542b38b86 0xc615980308987 0x14a62ea86130b69)) (q (w 0x1d92303c2c31631 0xcba306c21f0446 0x65c2da460f85fa 0xc443246a98c2e) (w 0xc2c196403190d6 0xc2e3c8830a8d5f 0x184c24286590b65 0x2572384c5d506f2))) (q (q (w 0x12dc23f4711857e 0x1c9e17c832e8e47 0x1b923b9c6530dd5 0x1e0634e8499127e) (w 0x1d923cec4470909 0xbdc17e879f858e 0x1f06584872a8f7b 0x116a08dc11b098d)) (q (w 0x1a8436647c3887a 0x1f56489826a8f9f 0x28b23f1c30d1481 0x204611b8231061a) (w 0x184247cc3410731 0x184c1ed49139006 0x268e30988110baa 0x16e42d98215039d)))) (q (q (q (w 0x1b242fe86530d42 0x18541e149df8d96 0x108421583c2943f 0x1cbe0cf872e945b) (w 0x118423183dd06c1 0x1b1a531c00b14ab 0x298c0784a6d8d42 0x122c23f847b0092)) (q (w 0x29be33c8667088e 0x16ea539c2fb11ad 0x1240784a758c2e 0x217253cc47f08f6) (w 0x2a060188a7b8506 0x6ca552c16d1655 0x136c2b14aa98316 0x11844a78462958f))) (q (q (w 0x3dc12f8a6e929f 0x1b8432985b494df 0x16ca566c5d30c26 0x184c0db86e10ca6) (w 0x1ec2566c5d3159a 0x6c256bc5370a62 0x29fe53f80fd15de 0x1ed2393c21f0e4d)) (q (w 0xeea56cc5370a62 0x29fe298853714fe 0x1b6a56dc40f0ac9 0xcbc10e86310c16) (w 0xc4537886295cf 0x2a943b24a6f9502 0x171405f80c70df6 0x19e45664ae9867a)))))) (q (q (q (q (q (w 0xbec577c86f15db 0x2a2621e8a8895ff 0x1c9c2758adf15d1 0x13a4209856695d3) (w 0x171436c8a7f160b 0x29fc31c896294ff 0x29c253fcaff15de 0x99c0804aef85de)) (q (w 0x103c2098af295ff 0x171419e8945073a 0x2c1e34f83c295e7 0x24dc4ef892906fe) (w 0x296c22d49df85de 0xe742078413018e 0x21642e989df09b6 0x2ba45768af311aa))) (q (q (w 0x63406286790cce 0x171419e8a7f15fe 0x217c018886910c2 0x277e540872f14de) (w 0x111c2a6854f129d 0x218c43786670916 0x2b9a52dc2fb129f 0x253c2e98565081a)) (q (w 0x217c296803114b6 0x276a4a7c9df1502 0x2fc06386fb0c1a 0x1ebc59749db81fa) (w 0x35452dca7d067a 0x103c4ed82f504de 0x276e29688610aca 0x6342b2840f14b5)))) (q (q (q (w 0x21a44ed852d10c2 0x296e177893693b7 0x277c4a789db10bd 0x1baa4a7c72f1502) (w 0x13ac2b149db880a 0x29be20a856693bf 0x29a253fc4f30ac5 0x12641864a69846e)) (q (w 0xc4147894e9503 0x2b9e1b28484929f 0x13ac4474ae9819e 0x253c147876895db) (w 0x290c096494f8062 0x1a4435a4af384ba 0x1f5617d87d495ff 0x16e42d982150339))) (q (q (w 0xec401083a89617 0x2c661b183a88043 0x19e433385e70d15 0xc6018894f092a) (w 0x1b524a7c44f001d 0x18644d44b1b8d1e 0x2cae04281369647 0x23b62fd851b11d9)) (q (w 0x972018c03110c9 0xf0a521ca430cba 0x19d43454b2f87d2 0x2cee3d783709673) (w 0x103c1cb83f10ac9 0x275634689d4967b 0x40259fc58f08b5 0x17b42c94b418722))))) (q (q (q (q (w 0xf7c1b0433b8676 0xd243d087f4968b 0x78c00e8b478be2 0x17b41a188da9697) (w 0x2d36309862c8bdb 0x1af2113c2270661 0x153423d4b4f8bd6 0x5c60ef817096ab)) (q (w 0x16d2598c67d1661 0x1b442d982898512 0x140c1e14b598cea 0x2d408a4b5b8a1e) (w 0x14ac1df852696bb 0x1be43f785f08a4f 0x52420b85648a57 0x2d960a2898296c3))) (q (q (w 0x15f25b3c2fb0659 0x73418e4b69883e 0x19fc50243198632 0x7b42fa8184863b) (w 0x14b42364b6b8d8e 0x2dbe2fa86c496db 0x2dce34f8b718cd2 0x2dd633d86131021)) (q (w 0x28525bbc42d0785 0x17ac2c94a15807e 0x2dee075847e96f3 0x1676013859d0309) (w 0xd22517c355145d 0x168a5bec6ed0f32 0x16d25bfc5f90302 0x168a0dbc5b3036e)))) (q (q (q (w 0x103c3f24b818b0a 0x17342c289c28fcb 0x2e0e22384809387 0x117a5c2c49510e9) (w 0x17d43664a2f945e 0x17342c281b6970f 0x35c37f4b898cee 0xcf42cb4b8b81a6)) (q (w 0x28be24d8a2e971b 0x18ca5c7c487124d 0x14bc2b14b918862 0x115c1984b9389be) (w 0x107c2ba4b958592 0x10c42be4b978a8e 0x2e6e2c2865e9733 0x243a5b2c53516c9))) (q (q (w 0x123c2ba4b9d893e 0xd5422f4b9f8862 0x2e8621b857a86ab 0x16ca386c67b0e19) (w 0x19ec30f8ba386ea 0x287633d8a1c974b 0xf0a5d3c08711cd 0x152c3734ba98846)) (q (w 0x19a45094bab8c32 0x2eb634084809427 0x1192154c6810551 0xd4c2314baf8b3e) (w 0xde421880209763 0x2c660108b189767 0x19a434e82e70d8d 0x1a744a646038c06))))))) (q (q (q (q (q (q (w 0x2ede3358a34976b 0x1202212c4250af9 0x2ce25dcc47f0806 0x19dc3454b398bce) (w 0x11841ee84629777 0xc261848460977b 0x1b925dfc229065d 0x1a2a15dc2bb056a)) (q (w 0x2eea5e0c6770ba6 0x5842bd4bc38b9a 0x2f1e287845e978b 0x2f2623d804908fd) (w 0x1a2a5e5c38108f9 0x120233cc6790922 0x10b42bf4bcd808e 0x2b3633b8acc979f))) (q (q (w 0x168a5e8c61316b1 0x2f563638bd384b6 0x29ca5ebc05f0201 0x19bc5d84bd98a6a) (w 0x2f6e32a86c89763 0x2f7632586551791 0x24725efc13d0659 0xd4c22f4be185c6)) (q (w 0x2f962a4857497c7 0x18ba536c5f514d9 0x3a45e54be78416 0x2fa62258bb09797) (w 0x251a5f5c5850b4d 0xbec19549478a86 0x151435184d897db 0x1a041bc85ba97df)))) (q (q (q (w 0x2fce17d826a97e3 0xaa25fac68f0c81 0x2140544bf7889e 0xbbc48e4bf9885e) (w 0x1a741778a1297f7 0x2ffe38d878297fb 0xcb2600c3750761 0xffc1d54c03828a)) (q (w 0x3016074847d00d6 0x2f8a603c6190c61 0x13ac22d4be38946 0x249e24689269813) (w 0x2dba605c44d08fd 0x154a5b7c6690d3a 0xf5c3164c0d877e 0x11162a58444981f))) (q (q (w 0xcb2608c7550321 0xf7c1b14c13854e 0x2c8a60ac3a90042 0x9b2591c3bd0846) (w 0xe144a74c1791d6 0x253e340847d08fe 0x306628b8085025d 0x16ca60dc43b08e1)) (q (w 0x1a044a54c1d8cf6 0x25f6341897c9297 0x307e309867b0b75 0x308617f83010e55) (w 0x2022611c2ef1091 0x53440b4c258b0a 0x30a60a5882a984f 0x1f3e0e782dd0f9d))))) (q (q (q (q (w 0x251a615c4eb13dd 0xf0a4a3c505089a 0xc72616c41f0852 0x23ac135431d927e) (w 0x73a617c0d911d7 0x1b2436281ef055a 0x19f42268b549863 0x30962e88c2496ab)) (q (w 0x374136803908e1 0x30d61f5836c9867 0x255617d853512a9 0x30de09e82cb0659) (w 0x11ba4dac1971369 0x161459844c5898a 0x30ee2fd890c9873 0x281237ac1810de9))) (q (q (w 0x30f63098a058cf6 0x1b52596c5851659 0x1ada61fc68f0a6a 0x17dc1af4c418be2) (w 0x29d60c98a749887 0xe1a622c38b0ac1 0x31262da8c47880a 0x312e337835308c9)) (q (w 0x15fa624cc491011 0x10c424d851302c2 0x313e253868a989b 0x246a500c4db1401) (w 0x19a45c3491b8952 0x4dc01283e106c6 0x115419b845b09b6 0x14445ed8a34970f)))) (q (q (q (w 0x15fa5edc66b093e 0x14d44c743ff87fe 0xfac31b897898a3 0x1a0c4da4c53966e) (w 0x2f462e98bd0936b 0xd7a5fbc0e717ed 0x184c18e4c55804e 0x17ec216863298af)) (q (w 0x316e24b82a898b3 0x31760b184370af9 0x111c33584871469 0x317e2518be8946b) (w 0x2fda493c673124d 0x12a43ef4bf7892e 0x31863398abe8fbf 0x29b20dbc677036d))) (q (q (w 0x57c60c4a6d8cd2 0x29d62eb8a749833 0x1fe2472c50911c9 0x19f438447f98936) (w 0x298e3398a628e13 0x2e5a2f6c4f50bd9 0x171455a4c63891e 0x1e0633f8780956b)) (q (w 0x2dda4d1c67b1345 0x51c5df4c658846 0x16dc32685ba98cf 0x16ee2258a628b6f) (w 0x25ea531c4f51665 0xf245a4497b8792 0x16627a80589667 0x2d2626e84e90775)))))) (q (q (w 0x2fea557c0c3155d 0x19545d74bfb8a32 0x147c36486cb14e2 0x18741e14baf85de) (w 0x6f40dd83a70c62 0x9c1ef818506c2 0x7b42308465039e 0x1b2c32a86a10d3e)) (w 0x147c177892914e2 0x1bb8cd6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,8560262142083443769477),(24,1026874047126118425),(44,68725181653069),(55,4021840617514677665836),(56,110511187443849),(62,4021840617514879008812),(68,68009641365164960433545370),(69,9076653868811560542358),(70,139103053717532),(88,1270064574820999191),(113,224307821789230),(126,247720521641435143),(134,155039394127890),(141,36875705900513246224818205),(154,4624934149143260406514033687306397),(174,127557308907629),(184,1315111017260556292),(185,21103522817663573781386730943262277636),(219,1121527164670066785),(221,139103523479709),(227,220455974060076),(253,378317763405463556),(275,292766964148076561),(292,108312969494662),(298,69825297104947),(312,117112149426308),(316,105014636109975),(323,8560320698775009263749),(324,75264709141079201056088190),(332,118211795779737),(333,562985690770677785),(340,972895731106521238),(345,125352446599209),(348,9076897086833086128283),(349,1148553159809392795),(366,139100905914525),(372,900805693085909017),(386,69826370846779),(388,623995532539951399431013286044),(389,14757962747159199006766),(390,140200686117036),(396,139650863194294),(398,1148557009173799084),(413,4612154448320548937801),(419,37782769240639187515318308),(426,990910679573143685),(439,468396903785103365),(466,4686022485559046840364),(477,224306412503116),(493,130857454641328),(509,1026906483659022361),(511,8302039256846978113696),(530,8302034751047723122833),(546,1148557009711014095),(555,68725651152941),(559,120960776315076),(563,1148557008301654229),(570,47833453846550),(571,9335151507164830122148),(574,999917878962077846),(577,1013428127551529110),(588,17114833069),(597,8265118742703144231064),(598,117657945956485),(606,1499200),(609,32946549363266367393218604),(610,572017632124526614),(619,954878033391034500),(640,102266461061265),(656,139103053660317),(659,1135030266232471708),(660,1148553160077942950),(661,4021840609816753848364),(694,74357239909522245437104278),(705,27112800355),(718,1049447026616762533),(722,1062977070777794724),(725,130857454428326),(726,74357239914028594649227462),(727,328785314934104086),(731,130857454583974),(733,1026939476592099475),(758,68726255427661),(768,76473561146694288360972484),(769,1148557008569901229),(770,134153035472933),(771,572025876515348512),(774,1819489987478298665),(775,571992890025566240),(828,1121530463204942039),(845,14905536733288342437946),(852,1108013066850066607),(855,787367948547166693104191651872),(869,139104060407996),(871,9408812373322977894598),(883,140203706269886),(884,9298185943824139460677),(886,213856219611140),(887,14351814601070975533060),(888,216055242866692),(889,1992356458997280194564),(890,1139538264443338925),(891,3186971),(892,213858904293420),(893,222652312633348),(894,3318039),(895,224851335888900),(896,115459056910483),(899,3318025),(900,1148539965200212118),(902,140204511576254),(903,3318029),(904,103912372674652),(908,1116998271979683895),(909,3252501),(911,3318037),(912,3350805),(913,41211057896759131286836115244764561558),(915,292764215503298592),(917,3320765255823988736044),(918,3350807),(919,109953914445833),(920,3219739),(923,3350811),(928,3318049),(929,3350817),(931,3219749),(932,3252517),(933,3285285),(935,3350821),(936,3186983),(938,3252519),(939,3285287),(941,3350823),(942,216057927548972),(943,1787960941527588882),(944,217707194990636),(945,1801471740409700370),(946,222105241501740),(947,224854020571180),(948,105559626096665),(951,3285297),(953,9408947493957323702462),(954,213861052039244),(955,17114579134),(956,1819486138919182354),(957,216060075294796),(958,220458121805900),(960,140204712902839),(964,3350845),(965,3187007),(970,3350847),(971,140203773345996),(973,3219781),(974,9076798001594171441302),(975,14905261979072094126109),(976,3318085),(978,3187015),(980,3252551),(981,3285319),(982,3318087),(984,222657145061452),(985,14757800630218742456338),(986,217709342736460),(987,26643038307),(988,27381235811),(989,26374602851),(990,14905541204448350019613),(992,314465183056012789434441646124),(993,50583642480708),(994,3318097),(996,15053110685878018850874),(997,14499708363666732302394),(999,76473561164703735578198173),(1001,3318109),(1002,572008834085085206),(1006,3318111),(1007,123708548259975),(1009,1148553159809441964),(1010,10219933115482406223945),(1011,3252585),(1012,3285359),(1013,1148541615004664012),(1016,959377234770149510),(1020,1139534415078695046),(1023,1026930674324283433),(1024,8449581680390435315848),(1027,1044959371652948134),(1028,1044959371652948137),(1029,1071984270032773325),(1030,140202833862860),(1031,8302007721203017785480),(1032,1148553160883183793),(1038,900799093062967305),(1131,69827377741886),(1132,51682885672982),(1133,563009333223923780),(1134,69825297276990),(1135,7674750867053080813704),(1136,436895898602676292),(1137,140203706269907),(1138,139102919524565),(1139,8117549265122436989068),(1140,67624126308374),(1141,423386197889835030),(1142,140204712829133),(1143,972894631594893445),(1144,1139546511787262172),(1145,4295295000),(1146,8006751685094735937600),(1147,977347095474798616),(1148,3837377671030823256069),(1149,66497118752335100499361832),(1150,192970331111500),(1151,106113677860960),(1152,1013431976714764489),(1153,140204712886460),(1154,140204712886465),(1155,977365238222061640),(1156,468429892154327076),(1157,8006751703237483102272),(1158,1148557009576886460),(1159,120960776315090),(1160,8006706667240404090934),(1161,222108798533678),(1162,30226466255621554296102916),(1163,14462634676551925514246),(1164,990910679573176521),(1165,1013430875927609497),(1166,139103590645948),(1167,140203773083820),(1168,968384434159108228),(1169,139104999932097),(1170,9076901584935490994326),(1171,120960709206169),(1172,139104999932061),(1173,139105066664108),(1174,105007722922016),(1175,117658012532776),(1176,121510330744989),(1177,10268098600),(1178,139102986543292),(1179,139101979771037),(1180,972894631259349149),(1181,140204712886429),(1182,140204712829085),(1183,140200551833772),(1184,9297843613625530097688),(1185,88521223381088),(1186,69825498669118),(1187,1139534415481462938),(1188,9335065933273479381197),(1189,118211795820694),(1190,139104999973021),(1191,999917878961684612),(1192,9224371956933029240979),(1193,1139538263033618601),(1194,4685909891719199383574),(1195,8043753310768690962589),(1196,7969898751338826875025),(1197,97317584117820),(1198,69827377725500),(1199,136903425425432),(1200,571992890495336480),(1201,571992890495352870),(1202,8560320698775009566884),(1203,74357940935341591244529842),(1204,201766424133708),(1205,499949041896489006),(1206,1148557009711120606),(1207,9076811514592278274246),(1208,5608458756888971116553),(1209,3320765255821304053764),(1210,16980091054),(1211,743153319124181060),(1212,572010484829143110),(1213,468429892288651341),(1214,9224471039422762541239),(1215,37782953708079925550268453),(1216,9371909852130196578344),(1217,436900846605959197),(1218,139104127500494),(1219,139105067180238),(1220,7674552683927042113669),(1221,201764276387884),(1222,972895730301067411),(1223,436900847075991577),(1224,864796144030826669),(1225,118209782145156),(1226,8412616123095850721344),(1227,9003056068993060806852),(1228,8781695134059420057773),(1229,4685909891719534927897),(1230,71939646538214769784389806),(1231,130857454665901),(1232,864776896066879513),(1233,140201491505345),(1234,136904768676053),(1235,8412616117598292582454),(1236,9298230997419579539660),(1237,100067437764742),(1238,8560302678878136598664),(1239,140204578291884),(1240,1071984268556165296),(1241,1013431976446263389),(1242,1071984270032429231),(1243,83015275585544),(1244,454914145604223049),(1245,69827377856604),(1246,130300517498972),(1247,2140029502323630850052),(1248,218254266122244),(1249,136905037226180),(1250,8302025743848334500000),(1251,869298093920936096),(1252,9335065929974206242976),(1253,563017029805252677),(1254,3726571104149598183449),(1255,3837377677628094857224),(1256,604184865318429912086008791125),(1257,572010484829167686),(1258,138001393885276),(1259,184665178586136593),(1260,3837251556495415623705),(1261,77078245480477032680317118),(1262,102266125492391),(1263,563003286044188704),(1264,1026930671908069381),(1265,1067469673342738564),(1266,137997098778716),(1267,436899746289025041),(1268,4612172464368527114300),(1269,3837251568591855493145),(1270,12685000861),(1271,563000536661000252),(1272,819740899793092633),(1273,499942443484299308),(1274,436900847075696665),(1275,864776896871931929),(1276,391858252256043033),(1277,83019436843078),(1278,391859901523484697),(1279,122602056810528),(1280,121509256011858),(1281,247715573369208839),(1282,140204713033918),(1283,499944093087383596),(1284,6715317457704702353462),(1285,1013428677844263072),(1286,4649007398023202455628),(1287,292766963879641105),(1288,1108016365384810567),(1289,139105000005820),(1290,1108013066849689735),(1291,1148553160883462334),(1292,1148548760152293542),(1293,1148553160077918374),(1294,17114808542),(1295,16040804556),(1296,125908511408294),(1297,3837283095438514528273),(1298,117659959222405),(1299,74357940935336641697374386),(1300,8117414159882596360325),(1301,9335151509363249086587),(1302,14631444681),(1303,68010194880092556372541605),(1304,77078356160941473930887350),(1305,9076897086833086054523),(1306,139103322169557),(1307,9003056068993060806857),(1308,139101174472878),(1309,1108016365787979974),(1310,69827377872958),(1311,9297978754048064987190),(1312,1148553159809417388),(1313,9003038044696396234893),(1314,118761551708356),(1315,14647138180724011745284),(1316,9371972920119112179817),(1317,125357748330601),(1318,8412616117600708796470),(1319,1013431976714764495),(1320,1148541614803321039),(1321,1098999269653364805),(1322,73752887684684622807498884),(1323,7047444454062500708488),(1324,4612172464368527310884),(1325,16980222109),(1326,1148557009710989502),(1327,1787959290313760772),(1328,9261373529272213880982),(1329,563007134804648013),(1330,37480722140567033904218156),(1331,539025215890330305712005550430582863134746),(1332,12953534641),(1333,1139544859096793252),(1334,139103590383803),(1335,436899746557460497),(1336,139102986404004),(1337,572025878461554743),(1338,135253219205289),(1339,279253416822448153),(1340,609133602681357536392912240786),(1341,2039862),(1342,15089819488501457166344),(1343,563003286043754525),(1344,140204712665279),(1345,14610082545395875258407),(1346,34088551628819),(1347,34088551653395),(1348,53332421550148),(1349,1581110),(1350,572010485097168925),(1351,572010485097603104),(1352,1148557008100319422),(1353,106115690905654),(1354,1148540514956067020),(1355,45633893752854),(1356,4501496501875354673202),(1357,134153036513317),(1358,1139544860908814523),(1359,4575067281746162974748),(1360,378317763069919236),(1361,139102986444964),(1362,4612154448318535409705),(1363,4612140932571918204965),(1364,3837138965954975301639),(1365,9408812373322977894601),(1366,1139532216055480524),(1367,222653050986502),(1368,69822679752751),(1369,3837377677628564643848),(1370,3726625152843020312601),(1371,247725470047715335),(1372,8707800048278948495422),(1373,85768416796697),(1374,524342),(1375,1098999269787607236),(1376,122060220833993),(1377,563003285440167968),(1378,2361457992901016780828),(1379,121502545199136),(1380,218258762571782),(1381,74962403692009472916652069),(1382,140204444467297),(1383,4648867771589467684908),(1384,4648867771589669011500),(1385,564567156693471051244406833309),(1386,217710752022574),(1387,1824027674583752780),(1388,1783495277937418316),(1389,436900846203641888),(1390,572024229395554366),(1391,68725651284027),(1392,68725651234845),(1393,3689546993467687747588),(1394,69827176046639),(1395,9076798001593969721415),(1396,9076798001593969074199),(1397,1139544861982556286),(1398,9297978721614351212598),(1399,139102986207389),(1400,9408979022450968223932),(1401,604183654879761112831909666970),(1402,1148557009106772159),(1403,106115556671516),(1404,185273749717068),(1405,10469679129),(1406,74962403692009472916750488),(1407,68726725247067),(1408,3320778767723590647824),(1409,3837377684776262672452),(1410,436895898267099168),(1411,139105066926284),(1412,69825297129531),(1413,74357498213472275128451206),(1414,279253416017141785),(1415,30239858483222),(1416,247725470584791078),(1417,69822948237350),(1418,4575283472122610548785),(1419,7379562373944026071057),(1420,574473094970082798742581878982),(1421,69827377872990),(1422,167679415926828),(1423,2361444477154332344336),(1424,486445941138989061),(1425,9408974512256620175567),(1426,167676731244548),(1427,1639378441399271473),(1428,981902929958609095),(1429,8117490733720645378193),(1430,9076870068535132086473),(1431,14631403599),(1432,140202900906185),(1433,563007134804615245),(1434,7932919676104843198518),(1435,572024229395554336),(1436,1148554810553467081),(1437,1837515932202229766),(1438,3837359659931050475552),(1439,4021863141561068068946),(1440,2988701341748555882518),(1441,2324532975707915386898),(1442,1067478469435760772),(1443,32946918275626545650696196),(1444,1837521980522930254),(1445,4021840609817693560893),(1446,1148547662922514608),(1447,130300517253180),(1448,11732696752056584101934),(1449,140203303502000),(1450,1148538315999994054),(1451,1139544858090127524),(1452,1148554810150944994),(1453,123709890928846),(1454,119859250946199),(1455,468429892825489444),(1456,436900845800595473),(1457,307037240588845604125068541956),(1458,4685909891720541642781),(1459,571992890830938144),(1460,8302034751047723458720),(1461,76473782561643824523026564),(1462,122601385640006),(1463,140204712960220),(1464,139105000005852),(1465,139103590645979),(1466,17114341553),(1467,123709689569486),(1468,1067410293070250052),(1469,74357129233564152391721113),(1470,30225949719762040749342724),(1471,1099005867797004461),(1472,1099008067021611172),(1473,9076770979996407218326),(1474,9187455948035270967336),(1475,626473225010992263165351993426),(1476,136905171443809),(1477,1842020078028251140),(1478,3837377684775725768740),(1479,1099002018902237397),(1480,1062977070509400240),(1481,563003285842878496),(1482,563000535318634528),(1483,8302025743849005637833),(1484,1013431976446206112),(1485,9224480056518897189042),(1486,1013430876733325465),(1487,1013431976714756297),(1488,1013431976714305681),(1489,9076870068534930694345),(1490,1148545463496597705),(1491,66498963782546637051805829),(1492,123709689569484),(1493,140202833731774),(1494,972895731106496662),(1495,1139544861512999069),(1496,1031443076219551945),(1497,8560302678879076163717),(1498,140204712927389),(1499,1139534415280120018),(1500,9076770979996205965462),(1501,136905574121688),(1502,1098997070630109389),(1503,292768063391268881),(1504,16712106200),(1505,136905574097112),(1506,8302034753246813757597),(1507,1013428677710028996),(1508,9076798002144061571207),(1509,8191327264457945718919),(1510,74356907868128918665224327),(1511,1013430876934611104),(1512,17114800354),(1513,9003074085041039229117),(1514,76473782561670217097584866),(1515,328780366661992465),(1516,4686035998007800373303),(1517,1139534415078588569),(1518,1130525566757953671),(1519,292768064666312729),(1520,139103590645953),(1521,1031445275242733721),(1522,9408852908468806017232),(1523,1071986467646464175),(1524,1031443076219478163),(1525,1099005867796758692),(1526,571992890830938160),(1527,9408852908469007302810),(1528,1071984269093052582),(1529,571992890495352854),(1530,572025878730129458),(1531,118210990121107),(1532,7563957791726800871560),(1533,139103590686877),(1534,140204712960157),(1535,2597141),(1536,8560262142083846447240),(1537,436884902144081949),(1538,534855084371945943980223701127),(1539,1148545462288638128),(1540,563003285440184388),(1541,9076798003793396162710),(1542,1144037465621381325),(1543,8781713156154913759408),(1544,1787958741967364102),(1545,553978492321488928),(1546,586853704731496090487578239174),(1547,423386197419933718),(1548,1013422626637562001),(1549,47834460635158),(1550,1148548762434289862),(1551,140203303420070),(1552,38386715538020300621275180),(1553,1139516271525101596),(1554,125907370434729),(1555,79171347292193),(1556,83569393803297),(1557,563003285440069692),(1558,123709689569481),(1559,423386197889835033),(1560,9335178535359059845294),(1561,391858251249369095),(1562,1468218013576126470),(1563,562985691710201881),(1564,140203102232777),(1565,1148557009576632508),(1566,17114833086),(1567,572025879535558743),(1568,110016861820443817507520556),(1569,8744788131814651240580),(1570,3579091739247060246597),(1571,1076477972109123718),(1572,4990047234988744256249215199789190),(1573,1031445275242807497),(1574,1013427027637182621),(1575,9187586568371679535305),(1576,4685909894469454929945),(1577,4685909891720273322016),(1578,954875284611965093),(1579,140204712583340),(1580,1139538264174731440),(1581,968389382095708310),(1582,1013431976445812881),(1583,1031441426146336915),(1584,120960709206212),(1585,1013430876867518665),(1586,15101280465),(1587,292768063391211537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751003,get4 s2751003 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751003 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6f640e89711065 0x19021d3c3010a55 0x36446c481d8f72 0x1a7c286892892e3) (w 0x31ae1ef86ca98d3 0x15fa556c51b1559 0xf7462a4c6d8866 0x110c069847098ab)) (q (w 0x15ec21884b298df 0x2c941154c718af2 0xa7c150826898e7 0xe5c21c8a5298eb) (w 0xbb43654c7788da 0x14541e142ed8bfa 0x126c2ba4c798a0a 0x124c62e4c7b8862))) (q (q (w 0x170c4404c7d8a92 0x1dec3eb853e98ff 0x11941d084609903 0x36c123826c8743) (w 0x13d44e5845a9907 0x1bb438b80ca990b 0x32260e98174990f 0x74c06380bf15c5)) (q (w 0x2b8e03181b30362 0x21ba645c0d9182d 0x247c2de4c8d8a6a 0xffc2bc4c8f8cf6) (w 0x36c06e8c8687ff 0x15242424c9181b2 0x145c2bd4c938cfa 0x12fc3d94c95885a)))) (q (q (q (w 0x325e16486b88f67 0x382113c147044d 0x3861358269006a 0x326601e804108f9) (w 0x25be340837912dd 0x326e34a85390da9 0xdb264ec8e90dad 0x14ec3954c9f8f5e)) (q (w 0x17041cb4ca18a72 0x191c32c84649947 0x15941e48562994b 0x20f424688be994f) (w 0x122c25288369953 0x1df43e844a59952 0x2cb62e78b2c8fa3 0x25ca654c6ed0e05))) (q (q (w 0xbd43064cab87d6 0x29fa656c32d0662 0x2a0461e4a7f828a 0x31ae1ee8c6a9503) (w 0x32be0f881ef026d 0x13f2658c9dd0b6d 0xcd2659c7750f9a 0xc2a0f4c1ef03d2)) (q (w 0x125c4ac430b838e 0x32d60558c8692b3 0x32de299852f0f69 0x25ca65cc1fd0c21) (w 0x116c06480c10672 0x32ee1b483670876 0xe1a508c1871421 0x172c2da4cbd8082))))) (q (q (q (q (w 0x16d402585b2997f 0x1ed43d4836c9983 0x331606e89729987 0x16da663c67b0dc5) (w 0x1bfc64f4cc986ca 0x9ec1b289fa993f 0x27e24fdc6830b7a 0x1902665c26d0c7e)) (q (w 0x36c2374ccd8f6e 0x14d406c87d4999f 0x3346289857a8fab 0x27e2669c25504d1) (w 0x116a54bc0d9152e 0x28043664cd589b6 0x76c0f1859499af 0x336e03983b099b3))) (q (q (w 0x1caa66ec14b065d 0x33861618cdf8592 0x245a66dc49719b5 0x338e12389178de2) (w 0x192672c0cf04f5 0x138c35a4ca99952 0x18c0da4ce78d22 0x2f360258bcc99d3)) (q (w 0x116a675c68f0d6d 0x5c42c94ced8876 0x1e8c1a541718b2e 0x138c3e145938dfe) (w 0x6d2678c33d19df 0x1072679c16d0446 0xd142cb4af995f2 0xf342b34cf582de)))) (q (q (q (w 0x2c9267bc413073a 0x2c96115805b00a6 0x190267cc2f70609 0x18c1ce4cfb8ebe) (w 0x10ce219857699fb 0x33fe3b0818d1381 0x340634884bb0d69 0xaaa4fac4f313e9)) (q (w 0xb46654d038216 0x1d4a682c0d9005e 0x1d92683c18f0eba 0x32e2684c2fd05ee) (w 0x10ec6424d0b92d2 0x343e0c3826e9a1b 0x18ba407c077101d 0x13bc5374d11886e))) (q (q (w 0x344e06e89c094df 0x2efa484c33d1211 0xe40d94bbf829a 0x345e1b6802f1a2b) (w 0x32d23dec7bd0661 0x23642368d19806e 0x2ac60d4d1b8876 0x1c843d480cb1a2e)) (q (w 0x6d268ec3bb0f6a 0x11c268fc01302de 0x7c0da4d219986 0xcbc08f832a9a47) (w 0x23641f884709a4b 0x34a60c686f09a4f 0x7fc14f81db0ec9 0xcc40d981b50df6)))))) (q (q (q (q (q (w 0x3e407d80d7065e 0x34b625d87c29a57 0x34be3d183bb0692 0x1de415282a10655) (w 0xd0c581845a9a63 0x232c3c088c89607 0x2bbe28c8aee9a67 0x1ed419680f91a4d)) (q (w 0xb0c32084e3054a 0x27043b2869315be 0x2fc063843b0df6 0x1f463e884fe9a4f) (w 0x11b469ac3f31635 0x10c42584d378a76 0x25b269cc3af075a 0x222a69dc6130cf6))) (q (q (w 0xfc43ba4d339a66 0x11c40288d149a7b 0xca268acb8b0dfe 0x6440e281ff05a6) (w 0x3e407d8cf30366 0x11c41f8836c9a7f 0x11c41f88d169a83 0x1ebc695843b11b2)) (q (w 0x2fc063843b1a2a 0x12ec69f88d89a57 0xeec3c1875309c6 0xda41b389c10de2) (w 0xcf44dc897b139a 0x10ec68a8d2b156a 0x34ae05f80c7018a 0x34fe4368aef1085)))) (q (q (q (w 0x3ec0d8816b10ce 0xc126a1c0c511b2 0x342429d8d459972 0x34ce69f8d329a8f) (w 0x34ca69fcd470ec1 0x350407d81b102d6 0x6446a1852d1a7e 0x1bec3d788050ea6)) (q (w 0x10ec37f89c10de2 0x88c05f80c7018a 0x35143b04d41843e 0x18d436b4d438ffa) (w 0x20141dd8cb91606 0x18f4581877a9a8b 0x1a5c30882ab0ff6 0x1cdc3b3810b060a))) (q (q (w 0x34cc29c810b9a8a 0xc9419381b102d6 0x40429683f10072 0x35c02888d908e2) (w 0x2fc062843b1a82 0x1cde695821f0446 0x18d42c582c30d6d 0x64469387610362)) (q (w 0x35c4e086f10ea6 0x88c05f80c701f6 0x1a4435c4d27843e 0x32026a0c4e31a67) (w 0xc9c6a0810b8216 0x327c0288101064a 0x349c46c847107e2 0x31421d873714c6))))) (q (q (q (q (w 0x87c11180bf018e 0x1f1c20e47379a56 0x27341b483670dfe 0x1cdc55a833d12f6) (w 0x34ac11480bf018e 0x25ec25d8b62883b 0x10ec55a89b906d2 0x1ed239bc3f1018e)) (q (w 0x329c2b183eb09ba 0x273621d856508da 0x32dc5a4897b0acd 0x2e2c4e089cd0a66) (w 0x327a4e6c14b01ae 0x404299805100c6 0x10ec4e688d908e2 0x2fc063841d0296))) (q (q (w 0xeec678836c883b 0x107442d49cd8f5e 0x349e37f89cc883b 0x349a695c5ef0d6d) (w 0x327c55a873712f6 0x1cde05f80c707e2 0x14413783250365 0x27e439b80fd031a)) (q (w 0x216c06c88d90876 0x351655e841d883a 0x1de2611c2e31845 0x7dc0c842a5854a) (w 0xf0a6a4c1b1036a 0x6c26a5c5070a2e 0x1442388d4d8072 0x1e341834d4f81ae)))) (q (q (q (w 0x7e4581875d1942 0x18f412281b302da 0x30cc0288d4f04de 0x10ec4fc8737031a) (w 0x10746a280d911b2 0x1464638441d90b6 0x1f3427f473782c2 0x233c5fd88ca89ff)) (q (w 0x211c5fe88908f9b 0x1a4c6204b03911a 0x138c3ba872b0fde 0x310634986b697fb) (w 0x5d40d981c10321 0x1d346a2cd491912 0x354637886fb0ea6 0x36420e80c701f6))) (q (q (w 0x23646a9c0d701a6 0x355e32585b89aab 0x35661dd875b1a91 0x13fe3ba8bfd09fd) (w 0x219a5fecba11035 0xf1c2b34d5b82c2 0x1bfc6448d4e9abb 0x327a68ac74f1a2a)) (q (w 0x1d246a14d5f87e2 0x74c10f8c89064a 0x4046af8d4f1a2e 0x34543d7847107e2) (w 0x357c0288c9e9abf 0x1f8429f885f1abf 0x34541dd83c919fa 0xfc420e80c7017e))))))) (q (q (q (q (q (q (w 0x12ec21d8d5308e2 0xfc45a484591aaa 0x354c68a8d5508e2 0x10ec20e80c7017e) (w 0x358e17d86d69ac3 0x2dc4177869d10b1 0x1a6c3204d65923a 0x18c1b48d509acf)) (q (w 0x35a629f83b71a5e 0x14e41dd83391abd 0x2fc68a847107e2 0xfc46b4843b018e) (w 0x2fc68a87e108e2 0x327a6afc43b018e 0x9bc0c683bb0672 0x11c41f8853905f6))) (q (q (w 0x1c646af4d698876 0x355407b868710be 0x358422d841d1aa6 0x7540da4d5f8876) (w 0x35ae34982cf03b6 0x1e0444f8c850d7a 0x35b622d83cf0a5a 0xebe02685df075d)) (q (w 0x1d2c6a78c891a2d 0x1ebc3bf87850dda 0x35b414e477f9a2a 0xce444983af0efe) (w 0x31444d88a10776 0x345423883f106ca 0x107406380bf1aa6 0x10ec6b0845b066e)))) (q (q (q (w 0x12c46aa852f0a6a 0x1a1c2348d5f0aae 0xd221d7c0f708aa 0x4042b38063078e) (w 0x1e8c6af83af0296 0x31c05f8d531a2a 0x10ec6b0845b083a 0x231439b88cc875f)) (q (w 0x18146a744b190a6 0x19c4302cc9f1866 0x13d457b84b10e6f 0x11543438a8b0776) (w 0x12ec29680f708d2 0x10ec68a847107e2 0x33f41e483ba8f0b 0x31422c84bb0f0a))) (q (q (w 0x2fc68a847107e2 0x2a2a3c2c43b018e 0x2bdc25886710c0a 0xedc1e7853f1376) (w 0x11a422a86870692 0x11c41f8852d01ee 0x116c68a87e10f46 0x14e41dd44b18876)) (q (w 0x6d40ee809c8c0b 0x19041228765044a 0x23c302853f0982 0x1d340aa8d450312) (w 0x2b8c389873b0ea6 0x4043dc86f10df6 0x18c19c838b06d2 0x3143c2845b0962))))) (q (q (q (q (w 0x34543f0847107e2 0xc8421d80c7017e 0x6c464481b28963 0x9f4581888e8f0b) (w 0x1f8439b88688fc3 0x35aa39bc47115ee 0x159c35a86bd01fe 0x1dfc1e383cf0e6e)) (q (w 0x34543d184710692 0xce41dd47378642 0x14bc5a4845b0e6e 0x34541d784b10a6a) (w 0x2fc6a9847107e2 0x10ec6aa80c5018e 0xc1a1d7c85b083a 0x1e343c382cf0382))) (q (q (w 0xcba20ec6f10df6 0xeea258c60d0f7a 0x14e429d868f1a1a 0x1dfe0a585668e6f) (w 0x244a3c3c5d51a71 0x34aa3dec36d0f5a 0x5b40d747e18592 0x20a45da883e9227)) (q (w 0x20aa571c8391082 0xa044484af7875e 0x175421883a89607 0x33f61408846976b) (w 0x37a68ac28d1055 0x173c60f4d2b8dfa 0x1cac16184fe9a73 0xb0c62044ff89c6)))) (q (q (q (w 0xcfc1b389729a9f 0x1a34491886c867f 0x355626d89289aa7 0x1d82608cc110ec1) (w 0x24a467e49139226 0x357e5818cfd8d3a 0x9a431a81a10b29 0xc9419382450556)) (q (w 0xa8c3204d618c1a 0x16343b2832b1ad7 0x6d40c4826704ca 0x33cc2f98d610366) (w 0x348e00b8d228be7 0x1cc21a85cf0759 0x358646788af104e 0x1a745b7892910a5))) (q (q (w 0x233469c88ac9adb 0x20fc54088409a73 0x16e26b7c28d1503 0x17ac4bb4d718336) (w 0x25ca4bbc6cb14e2 0x25ce06484e509ee 0x1bca1b7c01306dd 0x6c0da4d738192)) (q (w 0x262c65c4d758026 0x25cc68d8d750446 0x1b6c66983f30402 0x11b401b80ab05f6) (w 0x35de58488d90876 0x20fc6bcc281111d 0x35d4695860c9af7 0x35dc37980370156)))))) (q (q (q (q (q (w 0x2ac1d7885f1612 0x236421d846d006e 0x222c4a688469a57 0x2b8c58182810d3a) (w 0x32bc3174ae38d56 0x2e8413d86df127e 0x92c33f843702be 0x210441788291026)) (q (w 0x2be41ce4caf9072 0x246c4428d7786ce 0xa04445884702b6 0x32bc6bc84f509c6) (w 0x874114818715c6 0x4c00d8d750362 0x33c22c84db1a36 0x35cc21d846d11b2))) (q (q (w 0x10ec23680370156 0xbbc4bb4ae391b2 0x210a3e6c8590f9a 0x1f363e6893b9276) (w 0x32be0ad891b10c1 0x229c6bcc5d5183d 0x13d42718d77195e 0x20ac437884310da)) (q (w 0x6c411481870f9a 0x346c009801b1aea 0x11b41b2845909b6 0x58c40b47cd8876) (w 0x1d840b687b8995f 0x99c34d81af0c82 0xca417a82f904c6 0x139409381210876)))) (q (q (q (w 0x1bec4e086ff09f2 0xca601b80ab0192 0x1bec09381211959 0x11b401b80ab0192) (w 0x2b8c3e688d90876 0x13961d78d2b10be 0x20a2695cb031081 0x33f4494c69d1252)) (q (w 0x210267ecd7b1a56 0x25dc41d49299252 0x34ae14682e317c2 0x235c1f982671ab1) (w 0x20fc27a84e31636 0x6c14681b1006e 0x10ec2368d1b0026 0xebc69583af11b2))) (q (q (w 0x3566272845909b6 0x34ae22c84db1a55 0x13e4695828d107d 0x34ae1d784e51ab2) (w 0x356623680370de5 0xee434a86110db9 0xbec3068d248dbb 0x1bec6ac885f1612)) (q (w 0x116c00e8cb50156 0x10ec23680371a56 0x1d82695c3af11b2 0xa3457b42218442) (w 0x99c36e4d2b9a56 0xce43c2833f0312 0x1d3437f8805067a 0x10ec23680370df6))))) (q (q (q (q (w 0x1a541dd46dd91b2 0x7419e8d509ab3 0x11b41c786dc9aa3 0x27c65446dd8876) (w 0x7846bdc1b51aef 0xed464f4d7d83aa 0x35ce0558d729aff 0x1ca639487571a91)) (q (w 0x37a3abc7551a91 0x346c009801b0e52 0x10ec23680371ae6 0x106a6b9c8d90156) (w 0x50c36e83eb078e 0x260c3e3845b0ac2 0xdc65a86ff09da 0x2364055843b08da))) (q (q (w 0xfcc68546dd9ae6 0x2a2413384e90db6 0x6c6ba81b108b6 0x35cc36e8013003a) (w 0x10ec23688d9075e 0xa7c36c46dd9a56 0x161460e47c78d2e 0x160a685c5cb0c26)) (q (w 0x359a695c3670f62 0x359e1b38d2b0f62 0x231441d891b1151 0x231441d885302b6) (w 0x13d427187b49237 0x88611282209ae7 0x896462851910a5 0x36062fa85df0b49)))) (q (q (q (w 0x8840fb8ca90361 0x35426c1c9c10ec2 0xb1435d4d51871e 0x242c5da4d858d26) (w 0x242e44c88311126 0x6ca6c3c09b0459 0xb041964d779aee 0x362e05586f29b13)) (q (w 0x236421d846d006e 0x74571845a9b1b 0x10ec36e83af1b1a 0xeec3ad819095c7) (w 0x345442f4d8d86ce 0x2b8c6c8c3af1b1f 0x2a0e54181ae95c7 0x364e33486c30b51))) (q (q (w 0x31d46bd81a51b0d 0xbe43b04d87838a 0x365e0fc87609b2b 0x364e50985851b25) (w 0x6d41c7897308b5 0x366e4b989b89b33 0x116c6bfcd7f16f9 0x99410387609b3b)) (q (w 0x217a131c24504c6 0x116c32084db1aa6 0x32a40da85910b16 0x48404f458b8876) (w 0xa9c3204d53824a 0x1d826cfc269054f 0x5b42c881891b0a 0x20ca6d0c1b50366)))))))) (q (q (q (q (q (q (q (w 0x3684026828d0f0e 0x11a422a86871216 0x36c4e0846d06ca 0x116c19b88d901ba) (w 0x1e1e21d8d1b09f2 0x19040ab810d0251 0x27413382650656 0x116c1c7838b0f0a)) (q (w 0x7740e0808f12e6 0x1c546cc817503b6 0x1d344e0873d0e66 0x1a6419f41dd8df6) (w 0x1e1413286410c1a 0x139422d838f0672 0x160c0ee874d0642 0x11b468d83670df6))) (q (q (w 0x2b8c46c80db01ba 0x4a238ac43b075e 0x7540eb8d9982ae 0x43434c87610442) (w 0x1e140c482650c82 0x116c1c78339067e 0x160c0ee871512e6 0x10ec2368d1b06ce)) (q (w 0x1d344e0873d0e66 0x3741d780db0df6 0x36720ebcae311b2 0x37406d832109ca) (w 0x236421d846d03ae 0x35bc42f41d795c6 0x1b741d781d703bb 0x3504348811a83af)))) (q (q (q (w 0x35fa08dc4f90876 0x13e422d811b1976 0x10ec2368d1b03ae 0x236406e83af01b6) (w 0xd9c6cd41d795c6 0xbd448944e58876 0x1a66692826705f2 0x1a6438acd6f1215)) (q (w 0x13944e08365066e 0x11b436e8d1b03ae 0x236406d80dd0876 0x299a399c3af15c6) (w 0x99c132816d0b16 0x354c6bb8d7b0312 0xca44b983eb07ea 0x49c092811d0242))) (q (q (w 0x13944e0873308b6 0x11b436e8d1b03ae 0x236406d80dd0876 0x17ca08ec3af15c6) (w 0xbd4160832d0232 0x1bec114860d1952 0xd0c38a86ff0fee 0x75c2728365066e)) (q (w 0x10ec23686dd1a36 0x2b8c46c80db01ba 0x77208cc11d075e 0x116c0938121195a) (w 0x1b7468d86fb0232 0x236406d80dd0876 0x1e1a08cc3af15c6 0x37427289c10d32))))) (q (q (q (q (w 0x11b468d88d901b6 0x18e435a411d8876 0x1644194c269024b 0x2c7c6c1818903f2) (w 0x47422b82210c1a 0x46427c845b15c2 0x270437d81d709ca 0x37406d83af1a36)) (q (w 0x2b8c46c843b08da 0x476146885e8233 0x3241d787cd1b1d 0x1b7408c801d08b6) (w 0x360444941198876 0x19041518cac83af 0x359c69587b10abe 0x2e1a1fac367073a))) (q (q (w 0xbbc2e785851aae 0x216446788af1ac2 0x2352272c9291ada 0x159409c84e51a72) (w 0x9941fa8cc307d6 0x8a40c3836519fa 0x6c0da81b108da 0x236468d80010026)) (q (w 0x136c36e83af0876 0x13b427584e909ba 0x7721fac4590232 0x46427583f5075e) (w 0x31146bf41dd8dba 0x116c236801d006e 0x46421d88d90156 0x7468c41dd83ba)))) (q (q (q (w 0x10ec46c845b08da 0x139661a856087eb 0xaac16a83270ac9 0x1e240c882670162) (w 0x1fbc3fb86f70ea2 0x2c545938a6507d6 0x18d40ec81f7006e 0x33d459081b10c7a)) (q (w 0x346c009801b1a3e 0xebc26e84e909da 0x11b446c81dd0232 0x1ebc27241918876) (w 0x116c1a280370dfe 0x2ac23681911372 0x236421d811903ba 0xd1408d8caa8323))) (q (q (w 0x17b422d83f50ac2 0x11b401b819109d6 0xebc21d88d90156 0x21a208cc1dd0232) (w 0xda419f411b96de 0x12a45cc41918672 0x7de0178d4c83bb 0x11c401a802b0361)) (q (w 0x1b4c40e41f783ee 0x75c44d42d584d6 0xcfe3098cc683af 0x1cac02a860d1551) (w 0x1be21fac9150f62 0x17c40d987ef043e 0xfc4238802b006a 0xf3c2f843f587ea)))))) (q (q (q (q (q (w 0x130432044dd8d7a 0x16143098cbe89cb 0xf3c1fa455f8cf6 0x10ec56f8d410d7a) (w 0xfc406f847087eb 0xda402a83988b17 0x1e440a886ae8be7 0x1a663b281c70e82)) (q (w 0x1adc2f887b70fe5 0xe3c6a246af8c82 0x31c441c46dd88e2 0xd243d0874c8e2b) (w 0xac01a839b0f0a 0x41f883ed08e2 0x1e1401a84708e67 0x24543a6836900aa))) (q (q (w 0x1cce00087330f62 0x136c4348b6f10dd 0x1d343ac86dc8ea3 0x354423846dd8156) (w 0x1e1e00e843b0de6 0x1b743c347a196fa 0x7419c87330f62 0x7448a86dd8876)) (q (w 0x1f3606089728f0f 0x217440ec2811055 0x1902489c3af1217 0x172c2d049298da6) (w 0x233c2c285f514cf 0x2b8e336811b1553 0x24a4542c0db1509 0x17d444d4929848e)))) (q (q (q (w 0x2c5633689230d8a 0x1bfc00f80170361 0x64464f40179906 0x4c1ce401f803a) (w 0x210414688a0970f 0x30d60c3855e9733 0x634622c02f0f09 0x634622847098e3)) (q (w 0x1d1e3a386f101ba 0x1e6463887a506d9 0xedc69783490e9e 0x21a40b58d92988b) (w 0x1904122860d036a 0xcdc37f86fb0f72 0x210a655c69d003a 0x253408d8cab0182))) (q (q (w 0xe3c21d83690d3a 0x19b46228aa910ce 0x2aa6260801d066e 0x21a42d4864d1461) (w 0x5ac12e82db0d86 0x914132860d035e 0x1ee408d86410486 0xcdc336832104be)) (q (w 0x7405586fb0dfe 0x11c406e81190a5a 0x1304554886f0876 0xce41b6411b8232) (w 0x36c2388c810b53 0x1f6c3a387ab000a 0x10ec08d853f0fae 0x219a08dc01d0232))))) (q (q (q (q (w 0x46c1f48ae318f2 0x116a08dc913066e 0x46e21d811b0ea2 0x35a4137818d0dfd) (w 0x34fa3a8c2fb150a 0x1bec692821f0446 0x1d4406e8c911382 0x10ec00e87470ff6)) (q (w 0x1d72518c2fb150a 0x321c3fd8d750446 0x6340c487cd0c22 0x9ac1378c9d048a) (w 0x4841964aa985f6 0x5441964127824e 0x1a5c0e38a9f0e7e 0x9946a187b70c82))) (q (q (w 0x6c410f82230452 0x3244009801b1aea 0x28c422d8aa9024e 0x10ec29d82fb150a) (w 0x1cfc08d886c8e7f 0x46e1d781191226 0x34ea39fc55f10d1 0x2e665cc8ae38a5a)) (q (w 0x2c7a533c58514cd 0x1d24587822103a6 0x7dc6388d17048a 0x1e9c00f81911866) (w 0x311600e843b0e8e 0x160c3d685a90f61 0x10ec62280051252 0x2e64235853b0a72)))) (q (q (q (w 0x1aac08d8b988b53 0x2e660cf83af0232 0x246a5c3c3c9170d 0x308c1e48397123a) (w 0x2ac06e89730fa2 0x14e41d7811b08e2 0x136c08c8b990a76 0x67c355891308b6)) (q (w 0x914320491b8876 0x1f445c38c8692e7 0x32722f9c5f30f9a 0x1a34308864104c2) (w 0x1eb458a87bb1006 0xdb40d88b0f0f4e 0x4009801b1aea 0x2c3c0e987608f9b))) (q (q (w 0x31c468b82450e92 0x327c3d38c3303ee 0x14e42f987cd0e8e 0x116c26d8b990a76) (w 0x46c48d846b0876 0xebc08c86ab1226 0x68c0f245f3833e 0xb441b6839d034a)) (q (w 0xf243c487670f5a 0xbfc2c183d507a6 0x24a43e882d50312 0x3040568c83150a) (w 0x14e408d85f3000a 0x244c22d8b990a76 0x246c235843b0d56 0x882168c19f0232))))))) (q (q (q (q (q (q (w 0x270465481a51626 0x8840ea8d98834b 0x190434b810d1b06 0x32240d2878504ca) (w 0x1d1400387351382 0x47c0f241a58dda 0x68c04787651af6 0x1a5c36982690312)) (q (w 0x75a0f2c6fb0c82 0x9940d7816b14d6 0x55a0ebc66d0486 0x76c0478129013a) (w 0x6d40d981730312 0x19040f28697021a 0xf3c1e881a503ae 0xcdc1dd83c70672))) (q (q (w 0x1c39a86ff08b2 0x1cec3dc801d0156 0x32443a386ff0e26 0x16a423880ab01ba) (w 0x244c21d82d1003a 0x14e4355811b075e 0x67c08c8b990a76 0x55e1228d9e811f)) (q (w 0x1f2411081d70c81 0x1aac3c28ca902ae 0x1bb43a289c10dfe 0x32a411681b482af) (w 0xa8c0ba81290286 0x19043e4810d0386 0x1aac0ab818904ca 0x1d1400387350dfe)))) (q (q (q (w 0x11c419c83d10dda 0x1bfc00f87b90776 0x14bc29a8533190e 0x116419b8119011e) (w 0x244c00e87470ed6 0x1e21d819f075e 0x1c06e8c4508e1 0x14bc29989130876)) (q (w 0x1e0cf8119011e 0x1e5400fcb510c81 0x4363d387af0f76 0xce469582a71acd) (w 0x11c40c4810d06da 0x36c0568c83150a 0x244c21d8007000a 0x14bc29a85330d56))) (q (q (w 0x1e0cf8119011e 0x32a086cd6510d1 0x432094cc8306de 0x1c22d84db09da) (w 0x46404785350876 0x35741dd4007833e 0x7464386ff028a 0x159c1928d16821b)) (q (w 0x11c413783c70672 0x43406e818d0e66 0xebc21d87470f4e 0x46429785331226) (w 0x11640478007033e 0x1f2c3204157803a 0xce46b341738f76 0xbd40b987a706da))))) (q (q (q (q (w 0x36c0568a8508e2 0x244c21d8157000a 0x14bc29a85330d56 0x1c0cf8119011e) (w 0x5ce1228d6a82af 0x1a6c19782610c81 0x32b409481730c1a 0x2d243d887210b06)) (q (w 0x116c276855b09d2 0x14cc1d7843b02ae 0x23c29a80070a5e 0x67c08c86ab1226) (w 0x2b400f8a84800f 0x7400b86ff0312 0x1d2c0ba40178f2a 0x77c0ba401f8e3a))) (q (q (w 0x55e0cf8912811f 0x11c401a802b0f09 0x6961b6847082e7 0x1dd43a583f102e5) (w 0x406587170e3a 0x2fd46404173800a 0x2b41f88cc31a56 0x75e6c58c8708e2)) (q (w 0x1d643bd86fd0b15 0x4c00d8d490ea6 0xe0b981d70006 0x1b5a0b9c19f1b21) (w 0x321c1308d751972 0x63440189290c82 0x1c8409487b10f6e 0x1a3c27c84f51ae6)))) (q (q (q (w 0x12ec1d7843b0e6e 0x25ca0ebc19f0232 0x23fc41541e58d26 0x1ccc0c88cc28443) (w 0x6460cf81190876 0x11c438187a51a2d 0x7dc0da8d8b00ca 0x2ac68b847084c3)) (q (w 0x1d343d2871f0196 0xc9c13081750e8a 0x1af40a2814d0592 0x1b741e383cf0ace) (w 0x14bc29983af0f0e 0x5cc0cf84eb0232 0x98621d8c09003a 0xb2c0868b9507e9))) (q (q (w 0x14cc1d780c1028a 0x5cc27581190a5e 0x10ec604801d033e 0x9bc0c6810c854f) (w 0x23c35e42d1950a 0x18341c782c9036a 0x1ec448a872b0e92 0x2b7c2978533196e)) (q (w 0x159c19186bc85ab 0xbe416a83c7079e 0xa9c648847105a2 0x13ac604801d04c2) (w 0x46421d85330a5e 0x9860b9819f075e 0x1af41e787330f41 0x13e4165845b1a82)))))) (q (q (q (q (q (w 0x46421d80c10192 0xa9e0b9819f075e 0x140fb801f0195 0xb561f88c80803f) (w 0x99c0d743d188e2 0x1d14306808f1a4a 0xfc437686fb08e2 0x1f5c31c853f1866)) (q (w 0x1d1c6a086b90d7a 0x32427c8ae10596 0x67c08c843b0182 0x23e0ab826102e6) (w 0x1f6c3db84e50a7d 0x320c0c481c70ec2 0xfc400f8c87015a 0x320200fcc9108e2))) (q (q (w 0xb246a086bd079e 0xfc456f8261003e 0x116c00e8c9108e2 0x5cc0ab83af011e) (w 0x7e0cf81190876 0x98421d8c9107a1 0x46425d808f02ae 0x71e00f84f5033e)) (q (w 0xb0c3588ccd0ec1 0x5443a0860c87ab 0xf54357832d0d26 0xfc4238826504ce) (w 0x87c111822909fe 0x13d40e38d7506de 0x46421d808f003e 0x9840b9819f075e)))) (q (q (q (w 0x3434001401f82ae 0x14e413082a70d1e 0x4641d7801f0876 0x75c22d4003833e) (w 0x7c29d80031462 0x5cc0cf81190876 0x87c11486988007 0x23e0308150803f)) (q (w 0x4320e3c2f90ec9 0x116c1e380c10e66 0x10ec0a284ed0ace 0x4642978533075e) (w 0x5cc0cf80030236 0x6440568d66821b 0xbd42388535122a 0x43400e8c9105a2))) (q (q (w 0x14bc299843b08b6 0x244c1d7811b0232 0x6460b9819f0006 0x22b42e786131839) (w 0xd942c281910672 0x116c00e8c9108e2 0x235446689130876 0x4640b9811b0a6a)) (q (w 0x4340018007033e 0x235461a88cc8323 0x6445a487210252 0x46c2998535021a) (w 0x1c0b980031226 0xe0cf83af0232 0x1e0d9802b08e1 0x330a086ccd9059d))))) (q (q (q (q (w 0x7dc65a847107e2 0x4646a086bd0b22 0x26e4531819f075e 0xc21d845b068a) (w 0x19040568c868237 0x34042c8858903ee 0x12ec64041918982 0x98605583d083af)) (q (w 0x6bc10081ff1479 0x3522153c68f15ca 0x32c00080130036 0xf563568a9885a3) (w 0x2b7c1a2860d1a39 0x13ac60487b11372 0x46421d85330a5e 0x67c0018a63075e))) (q (q (w 0xfc40c5800687eb 0x1c7c3ba86f90c1a 0x1e0658c870e2e 0x9843478a991375) (w 0xb240c88007015a 0x116c56f811b068a 0x298c08c83af0876 0x46e1fa819f0006)) (q (w 0x41c14084a91109 0xcbc0c5c1391056 0x35240d7804d03fe 0x6463ac860d0eca) (w 0x134032818b013d 0x1943ab409f836a 0x27c10f82290ec2 0x644383870f00fe)))) (q (q (q (w 0x18d435b82c30592 0x27e19e83450b2a 0x62e41781dd1109 0x4e40c582810e29) (w 0x1a4c358801f0662 0x27c0b6858d0c82 0x219c06780b307aa 0xfc41f683f908e2)) (q (w 0x11a422a800503ae 0x14b41d786870876 0xfd40cf8a630232 0xcf455e811b09b6) (w 0x310400f409f8006 0x1ac467d8760803f 0x164410f801f0586 0x7dc67981b30b1a))) (q (q (w 0x11c437980350056 0xd1404f8c8107e2 0xc53183af0876 0x2af408d84bb07ea) (w 0x363200fc19f0232 0x27e0d7832b03fe 0xb420c5c4bb04c1 0x1ca20c8c71b0eaa)) (q (w 0x7dc64380df0026 0x5445a1832c81bf 0x6cc4f4822912fe 0xd401581c50586) (w 0x6c0b68c87000e 0x35cc1f8847101be 0x7c0c581910e7a 0xc53183af0876))))))))) (q (q (q (q (q (q (q (q (w 0x2af408d84bb07ea 0x330a00fc19f0232 0x338435b4035800a 0xd423880b307aa) (w 0x348201ac68f054e 0xd42c686410166 0x14ec347843b067a 0x46425d800314c6)) (q (w 0x27a01ac005033e 0x17bc3598ca11a8e 0x1ec44018599054e 0x27e25d853b1986) (w 0x8040d9808f065d 0x1b5c161872b0c1a 0x5b44bf8d0913d2 0x2b42388cc3013e))) (q (q (w 0x10ec00280350156 0x14ec3d8868f07ea 0x46c25d800314c6 0xebc00f87370e86) (w 0x6440cf8abd0232 0x12ec00f853b0f6a 0x298c1d781190236 0x7e0cf8abd0006)) (q (w 0x34940d781ff0ec1 0x17bc0fb8d831382 0x1af406080c90b22 0xb2c57089b908b6) (w 0xebc21d801f09f2 0x7e0cf8abd0006 0xc1c2c4829f0d75 0x130429c8795002e)))) (q (q (q (w 0x2a140c48cc3139a 0x26e453180051906 0x10ec001801f08b6 0x5e0cf811907e2) (w 0x9bc0b68d970365 0x6340fb802f048a 0x32c643871b1866 0xd146488471002e)) (q (w 0x67c1d7843b08b6 0x320200bc003003e 0xcf455280359842 0x2a1423883f11986) (w 0x298c21d800501b6 0x12ec2758003003e 0x98a047c19f0232 0x17bc1ea81e51b06))) (q (q (w 0x361a04fc9c10b12 0x1adc6be82cf00fe 0x27043c1876d0e16 0x54c04f85950c6a) (w 0xfb41fc83f708e2 0x270439e8d7307e2 0x298c08c843b03ee 0x67c1d784eb003e)) (q (w 0xcf41a28017011e 0x18e435b409f8006 0x54c6bb81f904d2 0x4341f683f90312) (w 0x1e0c6b9876100fe 0x4644e0870b0e7a 0x67c1d784eb14c6 0xcf41a28017011e))))) (q (q (q (q (w 0x16340f2859102da 0x10ec00f8003013e 0x9bc1f8803480ff 0x1fc06e818d08e2) (w 0x298c21d809f02da 0x12ec2758003003e 0x1fe0cf8119002e 0x46421d80350215)) (q (w 0xc00f8a63033e 0x26e0a9809a806b 0x27e3b28b1f0e82 0x1dbc39c809b0459) (w 0xaac05887350dee 0xfe42388267013e 0x62401a83f107da 0x4c00c8d1f06de))) (q (q (w 0x17bc359863d190e 0x16642cb81f70d5a 0x46425d84eb075e 0x1fc00b808f033e) (w 0x66001801f0876 0x32c2388d3d0e2d 0x23c00c801b1922 0x46421d80170976)) (q (w 0x7c531819f075e 0x360c54140178006 0x16242f781e50033 0x270400c407f9382) (w 0x18d416686ba8033 0x1fc6c285950032 0x34043da409b83ee 0x270408c8a630b22)))) (q (q (q (w 0x116c06080c90136 0xebc00b84f91372 0x7c001843b033e 0x2c627c86bc813f) (w 0x48c6bb81f90651 0xfb41fc80b1023e 0x27043b08189013e 0x16340f2816d0232)) (q (w 0x304064809b0b22 0x116c0cf83af1372 0x7c00b84f90876 0x494619409f8006) (w 0x32404d8591013e 0x13e44dc845b0182 0x67c1d7843b002e 0x26a00bc003003e))) (q (q (w 0x30406482cb154e 0x10ec4dc845b0236 0xc00f819f075e 0x7dc03f409b802e) (w 0xb2400c407f8b22 0x165431a86b70586 0xbe4103401983ee 0x18341fc83f70312)) (q (w 0x270437d8d730ec2 0x3743a883d0813f 0x5b42c681e5013e 0xd1419e807f0032) (w 0x7c53183af0876 0x12ec27580170006 0x26c047819f0232 0x1cc4681875c8033)))))) (q (q (q (q (q (w 0x99c19681510e76 0x8a401a83f108e2 0x321c68f836f043e 0xebc2cb81f70c7a) (w 0x46425d84eb002e 0x6404784f9033e 0x17bc356801f0876 0xd604d86b30006)) (q (w 0x6c4bf8245000d 0x298c1d785ef006a 0x67c08c84bb002e 0x10ec04d808f09f2) (w 0x1a00fc003003e 0x27a459082c30592 0x13e40478019003e 0xebc21d809b0976))) (q (q (w 0xc531819f0232 0x36c0d24007802e 0x7e43b24017800a 0x914137816d1a2e) (w 0x30cc0c681f708e2 0x1ea400b89c101ba 0x14cc2978cb70f62 0x66003886c802f)) (q (w 0x14b44208781105d 0xd66c58d20803f 0x1fe34d82c11825 0x19043af82a51b11) (w 0x32c2c6814500fe 0x1c6c01a800503ee 0xd141a18cb70f62 0xebc21d89b908b6)))) (q (q (q (w 0x14d429980070006 0x5cc0cf81190a5e 0x13b46af801e806b 0xebc436803509b6) (w 0x67c08c8535000e 0xd141a18016803f 0x46421d89b908b6 0xd600f819f0006)) (q (w 0x10ec1a2833d002d 0x7c001819f0232 0x2c8203fc03509d2 0xb4a047cd1f164e) (w 0x68c17a859903c6 0x5c065839d150a 0x32b403f8129011e 0x1ec439087890fea))) (q (q (w 0x15642ad84e91692 0x14bc00f803509da 0xebc08c843b0a66 0x67c0b980070006) (w 0x464571886e802f 0x1d4200cc19f0032 0xc1a28343198a 0x2a1408c853b0a72)) (q (w 0x67c0b9801905f6 0x6c5af401f82ae 0x2aa409387d11922 0xbec542801f08b6) (w 0x55c00c85390a76 0x46421d8173002e 0x1c001819f075e 0x26b2003c85b0007))))) (q (q (q (q (w 0x2bda00bc0770bd2 0x356c42140198516 0x6414b8006803f 0xd6015839a8033) (w 0x290200cc01910bd 0x1baa03bc67f127e 0x1fe32b824d123e 0xcbc4e080dd161d)) (q (w 0x1d92047c2f9150a 0x23e0478adf172a 0x1af204dc87f10e2 0xbe40c7409f8bde) (w 0x32c0028a851906 0x7465b871b0eaa 0xc8c47440b3828a 0x26a06fcd0d0d7a))) (q (q (w 0x14cc65b87b10166 0x23a204dc01d0a5e 0x1af40a283231922 0xf1c1e78d0d0ace) (w 0xa04499887f0136 0x10ec22d801d0522 0xbc238409b81ee 0x2fc5c581010dfe)) (q (w 0x23a085c43b0296 0x42c41f882f0166 0x14cc65b83bb0f62 0x10ec22d801d0a5e) (w 0x116c1e780de8167 0x51464880df8876 0x1dfc2b3883f105e 0xc04d80b3078e)))) (q (q (q (w 0x6421d845b003a 0xa0413f8af68137 0x20aa04dc09b0167 0xfc442e810b93f2) (w 0xe3c64f410d9902 0x10ec238845b1a0a 0x22b461688de8233 0xcdc080804d071e)) (q (w 0x46e4fc836501b2 0x1ba4616807511bd 0x27e41b283370b0e 0x232408d8147104a) (w 0x9ba03ac43b08b6 0x1c5c01c86f905f2 0x1ee208dc0cb190e 0x190417c85890ece))) (q (q (w 0x23a093c0ad150a 0x14fc06f87d90fba 0x7435e82cb1922 0x116c1e783b7076a) (w 0xfc4085408f8876 0x349c2f840df8876 0x9bc01c89c10fe6 0x46c08c81010646)) (q (w 0xb2c6488471024e 0x13046808d41192e 0x26c42e80df1902 0x2b7c21d845b003a) (w 0xa44003410b8032 0x169a085c10b000f 0x179415f825d0cb6 0x1af4438817d0ce2))))))) (q (q (q (q (q (q (w 0xf3c047888d110a 0xc08583430672 0x116c19b809b0032 0x17445f5408f8876) (w 0x2334085c17d0ce2 0x6464084b900ea 0xfc404d845b066e 0x21fc148883f13f2)) (q (w 0x10ec047888f0006 0x19c42f28bea80eb 0xce446688ad02fa 0x23c43f80750686) (w 0xc21d845b066e 0x12a440740758166 0x17842fa85a4811f 0x4661b484708137))) (q (q (w 0x1d200bc4a9002d 0x37408c407595c6 0x46e4a188428233 0x205a03ac07510dd) (w 0x21b2093c84302b2 0x13b427584db1276 0x10ec086412980ea 0x21b403a84f50976)) (q (w 0x1a746aa8074821b 0x13dc06f8c8082a3 0x12ec42e81511086 0x1c094810d00ea) (w 0x37e161832c80eb 0x73a03ac0b300e9 0x217a086c22f046a 0x1d4437412982c2)))) (q (q (q (w 0x546540883080eb 0x18ba0a9c9711055 0xb6c4ba810d0c36 0x17ec36286c707b2) (w 0x21b20abc66d0d3a 0x267c49f415989d6 0x62e4f8882e82e7 0x21720c8c691098d)) (q (w 0x1d40a980b38166 0x54e10e892c80eb 0x18c203ac00700e9 0x116a0d1c4310bd2) (w 0x58c40a41a59ae6 0x7fc0c741c582b6 0x7766418a8503af 0x329c5c583eb0775))) (q (q (w 0x3e40638565151e 0x1d6c07140f98a6a 0x80401c80e3831e 0x10ec2388c9d04de) (w 0xc03a82fb0a76 0xfcc10080e283ef 0xc17d86db19a6 0x236421d846d006e)) (q (w 0x31c37f400380ea 0x3644154075817e 0x2cc00c81f701c7 0x8143084007800e) (w 0x81e1e4839c83ef 0x6400380030165 0x1b5c65c832a8007 0x66211857a800f))))) (q (q (q (q (w 0xdb2059cae50655 0x75404e422d8f5a 0x314420409d83c2 0x2bec41541e190b2) (w 0x2144062883884c3 0x236407c846c84c7 0x78c56240f98876 0xa9e29a88d8852f)) (q (w 0x159a155c6170b69 0x3640a589f91682 0xb4e0a689e685a3 0x8bc1a1c61d0c5d) (w 0x168a1a2c9750d86 0xd7a1c7c5f50bc2 0x278c2d143af87ba 0xf4606c82a68793))) (q (q (w 0x327a1eac0750775 0x9bc4fc83f58072 0x11661b289f887f3 0x2e82235c53511ad) (w 0x108c1a244c182be 0x131e2968a1c868b 0x13961f184c90a49 0x11b2059c2fd0165)) (q (w 0x182c2db44f786ca 0x14965c583ba89ff 0x236413683f107e9 0x1caa1fac43b08e2) (w 0x2b4229fc4f509c6 0x30545c8458383fe 0x163627c88288b17 0x13fa2d4c755196d)))) (q (q (q (w 0x17f40e744ff86ca 0xbd40e345cf8d96 0x2dc4329838e838f 0xaac0e745d18cd2) (w 0x17ce25388608bcb 0x18f620183fd0af5 0x284a011c0230259 0x105c51146998ca6)) (q (w 0x180e301830c8d37 0x1a74371840714b9 0x1abe6238b0a8d5b 0xf0a358c14913ad) (w 0xa3c42f46bb8992 0x1b7630d831c8da7 0x313a16ec2dd05e2 0x18542db42f18bc6))) (q (q (w 0xfc1b183ac8dd3 0x25c442e46f38012 0x1bf65788c3c8def 0x21aa383c6150c61) (w 0x2bd431546d38da6 0x1c2e5ba8613187a 0xd5e1ab81830b4d 0x1c3e0c18c6b06bd)) (q (w 0x170c422851910f5 0x10843194713844a 0x1a7c534834f0786 0x17d45098a6d0b42) (w 0x231238ac6690b0a 0x216a38ec87b0b86 0x11da38fc8690b86 0x31fc46744778cd2)))))) (q (q (q (q (q (w 0x1cc63108a048e53 0x2432399c6210b69 0xb8c38744e589ca 0x16142fa85a30b42) (w 0x1c3e2df887d0cd2 0x16fc430871510d1 0xb9c18687308e6b 0x177c38a42e79472)) (q (w 0xc2e187348e2b 0x36442e473185c6 0x1cde145885a8e6b 0x68a398c6d30e62) (w 0x293444587398c2e 0x1cf65368a688e77 0xe2422a828b0e1d 0x1b4c00185c10b8e))) (q (q (w 0x1ba2369c85f0e62 0x277439946e986ea 0x1802387c67b039e 0x10843834601869e) (w 0x1cc630b81ce8e0f 0x194c35086a90b9d 0x79c31545cf8d92 0x194c35441e78bfa)) (q (w 0x1cce34186cd0f9e 0x18aa3a3c6151745 0x10841e1462b8412 0x1d4630e86288e97) (w 0x1b9210ac2150c55 0xc7449f86190d76 0x243436485fd0bf6 0x19218ec67f0d3a)))) (q (q (q (w 0x14343664065829a 0x61c27f450d8d3e 0x18ae35481ce89ff 0x2e0235dc6530d42) (w 0x10442b247538b96 0x1d763d88d088eaf 0x26d23afc0510201 0x1354229476b8c42)) (q (w 0x25f415e80b98172 0x1540d9425184a2 0x1a6034800e80ab 0x2cb226ac48f12dd) (w 0x1754374476d8d02 0x1dbe3318bc28dd3 0xbc23bfc671175d 0x19a41c742f18cc6))) (q (q (w 0xd5e3388356871f 0x1d1a354c6830d51 0x76453247478baa 0xe8633983a08f0f) (w 0x77203fc65100fd 0xa7c20e41dd800a 0x6ee3bf81ba883b 0x20aa379c6f31355)) (q (w 0x17d45ea477f852a 0xbc4325864d0f13 0x1bcc38345e38bc6 0xf0c21083750dd2) (w 0x1bce2ec8c6914b6 0x1a7c3d0c34f0785 0x17d43c487471386 0x16142ec86770cc2))))) (q (q (q (q (w 0x18a410781ce8f4b 0x194c21086f50c66 0x108430e86308f73 0x1ae03583b08f93) (w 0x31ac314861712e9 0x16840c1835f085a 0x19b42e585850ea6 0x8240ce47cb8bea)) (q (w 0x1f362ea86e90e0e 0x1f3e0a2814b1051 0x1f4600487cd0785 0xeb2153cc91054d) (w 0x12ac37487cd007e 0xfe21087d106c6 0x224407cc53501f1 0x31a401f83c2875b))) (q (q (w 0xfe2f3845514b6 0x31c42382a710b1 0x18740e742a7818a 0x12ae32986290dea) (w 0x284c2fa8a6d0f71 0x296c634803f0786 0xa9e2f382a705de 0xfc3dccb651051)) (q (w 0xa9c42087a50da6 0xa9e22a86f2807f 0x17d45098a6d0955 0x31a41e18421054e) (w 0xfc13182ef14b6 0x5145b3403f8bce 0xfe141803e854f 0x12ae33085e71775)))) (q (q (q (w 0x179e02e81470201 0x2f0201fc03f0955 0xfc25784ab8cc2 0x21ac14a845508d2) (w 0x19d43cb896c807f 0x31a452d88d90a5a 0xfc53d80e304c2 0x157a01fc86b052a)) (q (w 0x1b408340e38422 0x173430f8b5880db 0x7b409a46f38b0a 0x31a43658a710d42) (w 0x1e5e28c894d05de 0x2112174c2e91065 0x9823d2c82d018a 0x1e5e01f8797052a))) (q (q (w 0x11543e586610bc5 0x4ba01fc797007e 0xfc435412f89a6 0x31c06c83f8807f) (w 0xfa1fcca850876 0x78201fc86b0526 0x180412d83c30a1a 0x17d42c287530e8e)) (q (w 0x22bc2e188cf0d06 0xa7400185bf1102 0x1a1c36983210cda 0x1ffc43a44d3807e) (w 0x178e38f80028a1b 0x28043994601807e 0x17d42c281810b42 0xc2df843b0c02)))))))) (q (q (q (q (q (q (w 0x1b4c19082ef15fa 0x1cce01f86870cda 0x2d9442285c310a5 0x335a38ec0030e3a) (w 0x1bd42d0825b0d76 0x19b434185850ea6 0x1ccc38e87978bea 0xc8414e85bf0876)) (q (w 0xfc00186870da6 0x1cce24c8c568e3b 0xa74399871d09a5 0xfc34386d30642) (w 0x171c3cb887c89a7 0x16fc21d84d30b82 0x1b4c190829d0006 0x306a269c03f0d0e))) (q (q (w 0x18c41b2820b19ca 0x16fc0cb86170b6e 0x1e92105c6830006 0x31441d85190b86) (w 0x21f2389c5570e26 0x14363ff850d0b82 0x173c4ba820b0862 0x19b42df86830e26)) (q (w 0x82e01f80030496 0x161437a86bb0f11 0x16fc105866d0d06 0x1b4c190829d0006) (w 0x82e269803f0d0e 0x25e466984ff0db5 0xa0410544d38a6a 0x1c4e3a383c28417)))) (q (q (q (w 0x1b3238ec64b0d3e 0x1cce2fa866919aa 0x18b41cfc39f09ad 0xaac2d981991356) (w 0x192c35081cf0c2e 0x82c37a825b0e66 0x1d4c2d08337004e 0x16fc21d84550b0a)) (q (w 0x17d4334803f0006 0x13dc60e40278c02 0xbec269420b8a5a 0x13de32582aa89af) (w 0xfe64b8853b07f1 0x180608689990e1d 0x1a74309820b1439 0xc2df843b10de))) (q (q (w 0xfa464f420b807e 0x1544055838d003a 0x30c426d84c908b6 0x11b41b2803714ea) (w 0x30f450e852d08de 0x1934329864710de 0xc21d84690416 0x26ca105c03f004e)) (q (w 0xcdc236845b0a5a 0x12a4047801706ca 0x23e1488840802f 0x4042998d05193d) (w 0x52c4b880d913f2 0x1a8621d80bf018e 0x232c44885c1011e 0x1b4c013827f119e))))) (q (q (q (q (w 0x1bda047c03f0006 0x9c148882b0a5a 0x9fc047869d143a 0xb44350408f804e) (w 0x9fc01342d18876 0x1c3e14888388d43 0x10ec26b80f9105d 0x9c14880030b7e)) (q (w 0x1c3a07cc03f0da6 0x222c2e082fb07f2 0xc35080f9118a 0xfc369808f004e) (w 0x98c1e887b8811f 0x1ccc177820b0316 0x26c329833704fe 0x23c148817d071e))) (q (q (w 0x23e01386d30876 0x19b44ba8a9d039d 0x26c11787388137 0x32c422c873a81f3) (w 0x16fc0e6822f0c2e 0x24dc38e420b8136 0x7844a682ef0ca6 0x55c40642639492)) (q (w 0x55e131869d143a 0x1704131c2fb07f1 0xc28c82250316 0x31401f86d30aae) (w 0x894176820a844b 0x9c0ab85570876 0x23c01f86a10006 0x1c1c10e8d248417)))) (q (q (q (w 0x145428c83c31052 0x10c44a980f90a0a 0x20ec17d85c11066 0x16fc0ab820b105e) (w 0x1b4c04780270006 0x9c148803f0d42 0x284c1a283c2807f 0xe3c28285150ca6)) (q (w 0x23c01f817d0ba2 0x191c3644027804e 0x1284345403f8ca6 0x24fc0f3831c811f) (w 0x18c207ccc3d0c26 0x9c43141578c2e 0x82e1f98c9e83cf 0x3122112c49b18d9))) (q (q (w 0x1e7a0cac1950d06 0x332454b42c18582 0x343c06c8c9d0c16 0x13fc262431d81b2) (w 0x14d406c899b182e 0xb9e17386fc868b 0x134a047c5d9011d 0x21221c7c53511ba)) (q (w 0xd641e141298252 0x291c1f98ad488b3 0x11ba269c473098a 0x14410544d78872) (w 0x40423984c500c6 0x82e06b875e80a3 0x13141f984411601 0x14d423986b108de)))))) (q (q (q (q (q (w 0x11bc10288dc89ff 0x24da269c4d3098a 0xefc2a845d185ba 0x11042374551877a) (w 0x333a350c5390d17 0x37455b46d38886 0xffc4728b768dfb 0xffe24f85110afe)) (q (w 0x217a387c6690ea5 0x18ba173c66b05ce 0x218238ec827084e 0x1ac220bc817082e) (w 0x7244c846b181b2 0x1ce609f81008e67 0x185422e8b7308b1 0x2f042fa8b891386))) (q (q (w 0x5941ff445d8cd6 0x1cee335846482cb 0xb5c51c8a690685 0xd0e2a28a1c85af) (w 0x11923afc49b176d 0x19543358aa30b3a 0x294c4bb459d9246 0x248c32a82e30cd6)) (q (w 0x144442d85c30f2f 0x127c233886e8f3f 0x2c0a3d2c25f053a 0x26a3dcc49f08ce) (w 0x210441786dd8dba 0x1ee628882ed0f72 0x1c623e5c0f70539 0xbb436e47cd81ee)))) (q (q (q (w 0x1b7643787cb0a22 0x17140b783410b2d 0x171609d8bd68b2f 0x4ee09c813b17f9) (w 0x23aa3e5c7550ff9 0x194c5e947d18a5a 0x17742fa8b71123a 0x1f6606c81008faf)) (q (w 0x240a3edc2ed0135 0x158c19684db057e 0x14b41798843028a 0x1a7450e8c3d0376) (w 0x15923f9c2e710ce 0x36439c4417882e 0x210c146882b00c6 0x1ce642d885f0376))) (q (q (w 0x20cc09f8ac70f2d 0x224c0dd828d1096 0x14d442d85c30e72 0x219c55e87f310de) (w 0x1ff61608cac8e73 0x104c278c4f10acd 0x205610f832e901f 0x12c2393c7270ff9)) (q (w 0x25e2258ca8d0f62 0x16642ca838b0c76 0xb04198878703a6 0xbb404d81f50e56) (w 0x158c20784db0f62 0x514546880f0aca 0x22044c088451612 0x74e2e084690d56))))) (q (q (q (w 0x159420784b11085 0xe2e29a81bb194e 0xe2c2cac1451085 0x74c43785351612) (w 0x74e3f987390376 0x329c2b28c530961 0x14d4584884b028a 0x74c43a88af0376)) (q (w 0x74e43387390fe6 0x21a21c5c2c10661 0xb9c43741d383a6 0x345406c84fe8b33) (w 0x14d41c48ca70aca 0x34540dd8aba89ff 0x2a2c42d885f09fe 0x219c0e9859910be))) (q (q (w 0xcb41798c3c89ff 0x1ce64378903057e 0x1ce426d84c70ac5 0x6ec34e8843028a) (w 0x128c03544c790de 0x131e26384fe80d7 0x25e410083f30f79 0x237436d825504d2)) (q (w 0x14d44aa82fb01ba 0x1cac163822681bb 0x7d44168c531602 0x329c26d87db0502) (w 0x51454685650ac6 0xe2443881bb108a 0x113c5351612 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(3,110621398517215331566993468),(11,557135889237393394508434677842),(12,1013431976714690720),(15,106113677393948),(16,8560262142083443769477),(17,6936718953624775114885),(19,16979255381),(24,1026874047126118425),(26,3837283095438648598535),(31,139103456428220),(40,2576098778686797149094144129515524),(42,3837251556495415623687),(44,68725181653069),(50,5354796317494725334120294602817540),(52,689131017068421252),(53,70125556787483129102409863),(54,7969714099905612619909),(55,4021840617514677665836),(56,110511187443849),(58,224855832338438),(59,140202632208556),(62,4021840617514879008812),(63,1148539963522310316),(68,68009641365164960433545370),(69,9076653868811560542358),(70,139103053717532),(71,1121531563521777865),(77,139102986289324),(78,2951753796110950449160),(79,563005484933021741),(88,563009332753956893),(89,572024227247915055),(92,117661972979867),(110,4685909891719669227575),(111,562985691710447648),(112,84023517582450822507331602),(113,140203102036143),(124,1148557009576853687),(126,247720521641435143),(133,15369535657),(134,12483698857),(140,391858252457369607),(141,88520954478620),(142,1253440),(146,68726725247027),(147,88520953921552),(148,1013415480079679516),(151,8228238769199743475852),(154,4624934149143260406514033687306397),(157,557140121178841854371046858777),(168,684616420914888728),(169,105015239254048),(171,127557308907695),(172,138544975421525),(174,127557308907629),(178,1139534415078629529),(184,88255422209552704338198532),(185,9408911461860494532791),(197,819740904289640502),(200,4612109407376003186714),(202,70126036429850092552659078),(209,1071980419862626473),(210,14610384303066133938244),(219,1121527164670066785),(221,16980287645),(222,900803498021822473),(226,1013398437112283152),(227,1819489987813892140),(233,626466576915221174666862207063),(235,1324092927747874822),(238,1324106122894049299),(240,1144000077460652117),(242,563003834994483255),(243,16980279383),(244,1067459227310989472),(251,201218077605951),(253,378317763405463556),(259,3837341644433029365768),(261,391835709717291015),(266,129757942767783),(272,106113677393944),(274,8302025742198798286993),(275,42041156017646217649439775699874791464),(278,1824000734870953990),(292,108312969494662),(296,5071206583964293841118646878298295),(298,69825297104947),(304,10470228053),(305,38386604889078856866521113),(312,117112149426308),(316,105014636109975),(323,8560320698775009263749),(324,75264709141079201056088190),(331,4021678471983831302172),(332,118211795779737),(333,562985690770677785),(338,1819488887698251794),(339,4685909879624235933725),(340,972895731106521238),(341,1108013066850001062),(345,125352446599209),(348,9076897086833086128283),(349,1148553159809392795),(352,1819489987679600669),(360,29319845718424221232062489),(361,436899746289295377),(362,4649011904371877314631),(363,9335115465172194959549),(366,1148557005885464733),(371,140204712828992),(372,900805697582309448),(374,16980345005),(376,1121531562515243209),(386,69826370846779),(388,623995532539951399431013286044),(389,4648863265240792809516),(390,140200686117036),(396,139650863194294),(398,8559861255186825011225),(404,4612172457768839995430),(413,4612154448320548937801),(415,17114808510),(417,140204511600859),(418,8559861260686060871705),(419,37782769240639187515318308),(426,990910679573143685),(427,1044961022799585413),(439,57177356419077),(453,14905261971924463124509),(455,8559861260686060929079),(463,954878033323925636),(464,990909030104375495),(466,4686022485559046840364),(467,314469716896762211421487816748),(470,76773504597268781186072601),(471,995412079304810628),(477,224306412503116),(484,4949482416688578056022604863799428),(488,4685909891720541560857),(490,3320796782122099744774),(493,130857454641328),(506,215427259165901850785358168068),(508,38386604889078856665194521),(509,1026906483659022361),(511,1139534415078359193),(523,900799096821628960),(526,311980235037594151600418504708),(530,8302034751047723122833),(537,68010268698602296885641361),(546,1148557009711014095),(555,68725651152941),(556,1031444175731146949),(558,1139547610292068449),(559,120960776315076),(563,1148557008301654229),(565,572025878663061566),(570,47833453846550),(571,1139538264443338916),(574,999917878962077846),(577,1013428127551529110),(588,17114833069),(594,977398225181523992),(597,16980582616),(598,117657945956485),(600,2576106203608241187964968470052893),(606,1499200),(608,1013431976714281105),(609,32946549363266367393218604),(610,572017632124526614),(611,5132014198089491718732657380302935),(617,4685896380920853872644),(618,123709756727497),(619,116004785676310),(622,110016861721360227189096492),(626,5172640920343794502787276738101404),(632,436893149487693853),(635,1130531064986853542),(639,626466576915221157071521767488),(640,102266461061265),(646,1026930677478531177),(656,139103053660317),(658,27204041026120535947534340),(659,1135030266232471708),(660,1148553160077942950),(661,4021840609816753848364),(671,37782363340203724858834988),(680,123160269340877),(687,17114636454),(694,74357239909522245437104278),(705,4648867771589668995111),(709,4706083596715148973401333604860080),(710,5756068766866458976280),(713,30226244885681618611650564),(714,85768417058849),(715,454917443333464069),(716,139102516133952),(718,76473155264272672914505896),(722,1062977070777794724),(724,1328615222764298316),(725,130857454428326),(726,74357239914028594649227462),(727,328785314934104086),(731,130857454583974),(733,1026939476592099475),(738,328778717394550801),(743,76473634987715427592274103),(744,1148557006959206557),(753,1026913082138091605),(754,9076843043635946946726),(755,292756517445353489),(758,68726255427661),(761,136904298930248),(768,631421359682118194211589669033),(769,1148557008569901247),(770,15053115173532311601228),(771,572025876515348512),(774,1819489987478298665),(775,571992890025566240),(789,9076843043635947036844),(798,1013430876330582176),(828,1121530463204942039),(837,51683154124822),(844,139103590703292),(845,3837359656632179826705),(848,69825095983126),(852,127558516924591),(854,1148557009710866622),(855,4990064567963125765912518083281030),(856,3579060193706555678737),(861,9335183040059004084396),(869,139104060407996),(871,9408812373322977894598),(873,51682885427219),(878,626472621581212731562108370969),(883,140203706269886),(884,13893181606),(886,213856219611140),(887,14351814601070975533060),(888,216055242866692),(889,140204444524751),(890,1139538264443338925),(891,819706815067103257),(892,213858904293420),(893,222652312633348),(894,391843407506776071),(895,224851335888900),(896,115459056910483),(899,127557242003632),(900,1148539965200212118),(901,140204712984769),(902,140204511576254),(903,139104060481700),(904,103912372674652),(905,1108009767778484425),(906,1139536613296578748),(908,1116998271979683895),(909,3252501),(910,76775571258671361665515536),(911,125355600846953),(912,3350805),(913,41211057896759131286836115244764561558),(915,14905261975772418277405),(916,9371972902526926135401),(917,3320765255823988736044),(918,3350807),(919,109953914445833),(920,16040542380),(921,105565935550637),(922,100061396803607),(923,1581096),(925,1139531666299699396),(926,1139536612759666865),(927,17114120292),(928,3318049),(929,3350817),(931,135255098515657),(932,3252517),(933,119860794851529),(935,3350821),(936,1062977069368598703),(937,134156258156708),(938,3252519),(939,436900846203306001),(941,3350823),(942,38386715538020300755558444),(943,1139534415078768841),(944,217707194990636),(945,1801471740409700370),(946,222105241501740),(947,224854020571180),(948,105559626096665),(949,1148545463697727663),(950,130857253396681),(951,16711983320),(953,9408947493957323702462),(954,213861052039244),(955,17114579134),(956,1819486138919182354),(957,216060075294796),(958,220458121805900),(959,2039832),(960,140204712902839),(962,88255422205017766615908356),(964,9335178535359865463010),(965,3187007),(970,3350847),(971,9335043410325995847781),(973,3219781),(974,9076798001594171441302),(975,76472860084831299375669349),(976,1031444175261343941),(978,626472621581212731562108370999),(980,3252551),(981,3285319),(982,3318087),(984,222657145061452),(985,14757823148216879308818),(986,217709342736460),(987,26643038307),(988,9335065928319635996696),(989,26374602851),(992,314465183056012789434441646124),(993,50583642480708),(994,3318097),(995,69825297096763),(996,1044948926493753519),(997,3006759),(998,1116998271978889241),(999,702645111263600673),(1000,1004350549820629014),(1001,3318109),(1002,4685909891719199383577),(1003,1139547611298832604),(1004,391843406298685448),(1005,16980345006),(1006,3318111),(1007,123708548259975),(1008,563017030409134125),(1009,1148553159809441964),(1010,10219933115482406223945),(1011,3252585),(1012,3285359),(1013,1148541615004664012),(1016,959377234770149510),(1020,1139534415078695046),(1023,1026930674324283433),(1024,8449581680390435315848),(1027,1044959371652948134),(1028,1044959371652948137),(1029,1071984270032773325),(1030,140202833862860),(1031,436891499951816733),(1032,1148553160883183793),(1034,292768063793995808),(1038,1499160),(1131,69827377741886),(1132,51682885672982),(1133,563009333223923780),(1134,69825297276990),(1136,436895898602676292),(1137,140203706269907),(1138,139102919524565),(1139,8117549265122436989068),(1140,67624126308374),(1142,140204712829133),(1143,972894631594893445),(1144,1139546511787262172),(1145,4295295000),(1146,8006751685094735937600),(1147,977347095474798616),(1148,3837377671030823256069),(1149,66497118752335100499361832),(1150,192970331111500),(1152,1013431976714764489),(1153,140204712886460),(1154,140204712886465),(1155,977365238222061640),(1156,3837377677628765970468),(1157,442392),(1158,1148557009576886460),(1159,120960776315090),(1160,8006706667240404090934),(1162,30226466255621554296102916),(1163,3172948079714691497988),(1164,990910679573176521),(1166,139103590645948),(1168,968384434159108228),(1169,139104999932097),(1170,9076901584935490994326),(1171,120960709206169),(1173,139105066664108),(1175,117658012532776),(1176,121510330744989),(1177,10268098600),(1178,139102986543292),(1179,139101979771037),(1180,972894631259349149),(1182,140204712829085),(1183,140200551833772),(1184,9297843613625530097688),(1186,69825498669118),(1187,1139534415481462938),(1188,9335065933273479381197),(1189,118211795820694),(1191,999917878961684612),(1192,9224371956933029240979),(1195,8043753310768690962589),(1196,7933005263191407771793),(1197,97317584117820),(1198,69827377725500),(1199,136903425425432),(1200,571992890495336480),(1201,571992890495352870),(1202,8560320698775009566884),(1203,74357940935341591244529842),(1204,201766424133708),(1205,499949041896489006),(1206,1148557009711120606),(1208,423386199433338905),(1210,16980091054),(1213,468429892288651341),(1217,436900846605959197),(1218,139104127500494),(1219,139105067180238),(1220,7674552683927042113669),(1221,201764276387884),(1222,972895730301067411),(1223,436900847075991577),(1225,118209782145156),(1226,8412616123095850721344),(1227,9003056068993060806852),(1229,4685909891719534927897),(1230,71939646538214769784389806),(1231,130857454665901),(1232,864776896066879513),(1233,140201491505345),(1234,136904768676053),(1235,8412616117598292582454),(1236,9298230997419579539660),(1237,100067437764742),(1239,140204578291884),(1240,1071984268556165296),(1242,1071984270032429231),(1243,83015275585544),(1244,454914145604223049),(1245,69827377856604),(1246,130300517498972),(1247,2140029502323630850052),(1248,218254266122244),(1250,8302025743848334500000),(1251,869298093920936096),(1252,9335065929974206242976),(1253,563017029805252677),(1255,3837377677628094857224),(1256,604184865318429912086008791125),(1257,572010484829167686),(1258,138001393885276),(1260,3837251556495415623705),(1261,77078245480477032680317118),(1262,102266125492391),(1263,563003286044188704),(1264,1026930671908069381),(1266,137997098778716),(1269,3837251568591855493145),(1270,12685000861),(1271,563000536661000252),(1273,499942443484299308),(1274,563003286043729945),(1275,864776896871931929),(1276,391858252256043033),(1277,589327770019236242009468158039),(1278,391859901523484697),(1279,122602056810528),(1281,247715573369208839),(1283,499944093087383596),(1284,6715317457704702353462),(1285,1013428677844263072),(1286,4649007398023202455628),(1287,292766963879641105),(1288,1108016365384032295),(1289,139105000005820),(1290,1108013066849689735),(1291,1148553160883462334),(1292,1148548760152293542),(1293,1148553160077918374),(1294,17114808542),(1295,16040804556),(1296,125908511408294),(1298,117659959222405),(1299,74357940935336641697374386),(1300,8117414159882596360325),(1301,9335151509363249086587),(1302,14631444681),(1303,68010194880092556372541605),(1305,9076897086833086054523),(1306,139103322169557),(1307,9003056068993060806857),(1308,139101174472878),(1309,1108016365787979974),(1310,69827377872958),(1311,9297978754048064987190),(1313,9003038044696396234893),(1314,118761551708356),(1317,125357748330601),(1319,1013431976714764495),(1320,1148541614803321039),(1322,73752887684684622807498884),(1323,7047444454062500708488),(1324,4612172464368527310884),(1325,16980222109),(1326,1148557009710989502),(1327,1787959290313760772),(1328,9261373529272213880982),(1329,563007134804648013),(1331,134156258156740),(1332,12953534641),(1334,139103590383803),(1335,563003284902903825),(1336,139102986404004),(1337,572025878461554743),(1339,279253416822448153),(1340,609133602681357536392912240786),(1341,2039862),(1342,15089819488501457166344),(1343,563003286044024861),(1346,47832917008403),(1347,34088551653395),(1348,53332421550148),(1349,1581110),(1350,572010485097168925),(1351,572010485097603104),(1352,1148557008100319422),(1353,106115690905654),(1354,1148540514956067020),(1355,391851654649405465),(1357,134153036513317),(1359,4575067281746162974748),(1360,378317763069919236),(1361,139102986444964),(1365,9408812373322977894601),(1366,139103053717710),(1367,222653050986502),(1368,69822679752751),(1369,3837377677628564643848),(1370,3726625152843020312601),(1372,8707800048278948495422),(1374,524342),(1375,1098999269787607236),(1376,122060220833993),(1377,563003285440167968),(1378,2361457992901016780828),(1380,218258762571782),(1381,74962403692009472916652069),(1382,140204444467297),(1383,4648867771589467684908),(1385,564567156693471051244406833309),(1387,1824027674583752780),(1388,1783495277937418316),(1389,436900846203641888),(1390,572024229395554366),(1391,68725651284027),(1392,68725651234845),(1394,69827176046639),(1395,9076798001593969721415),(1396,9076798001593969074199),(1397,1139544861982556286),(1398,9297978721614351212598),(1399,139103321751709),(1401,604183654879761112831909666970),(1404,3542180230654153293840),(1407,68726725247067),(1408,3320778767723590647824),(1410,436895898267099168),(1411,139105066926284),(1412,69825297129531),(1413,74357498213472275128451206),(1414,279253416017141785),(1415,30239858483222),(1416,247725470584791078),(1419,7379562373944026071057),(1420,574473094970082798742581878982),(1421,69827377872990),(1422,167679415926828),(1423,2361444477154332344336),(1425,9408974512256620175567),(1426,1480737233094692327419541605974025),(1428,981902929958609095),(1429,8117490733720645378193),(1431,14631403599),(1432,140202900906185),(1433,563007134804615245),(1434,7932919676104843198518),(1435,572024229395554336),(1436,1148554810553467081),(1437,1837515932202229766),(1438,3837359659931050475552),(1439,4021863141561068068946),(1442,1067478469435760772),(1443,32946918275626545650696196),(1444,1837521980522930254),(1445,4021840609817693560893),(1446,1148547662922514608),(1447,130300517253180),(1449,140203303502000),(1450,1148538315999994054),(1451,1139544858090127524),(1453,123709890928846),(1454,119859250946199),(1456,436900845800595473),(1457,307037240588845604125068541956),(1459,571992890830938144),(1460,8302034751047723458720),(1461,76473782561643824523026564),(1462,122601385640006),(1463,140204712960220),(1464,139105000005852),(1466,17114341553),(1467,123709689569486),(1468,1067410293070250052),(1469,74357129233564152391721113),(1470,30225949719762040749342724),(1471,1099005867797004461),(1473,9076770979996407218326),(1474,9187455948035270967336),(1476,136905171443809),(1477,1842020078028251140),(1478,3837377684775725768740),(1479,1099002018902237397),(1481,563003285842878496),(1482,563000535318634528),(1483,8302025743849005637833),(1485,9224480056518897189042),(1486,1013430876733325465),(1487,1013431976714756297),(1490,1148545463496597705),(1491,66498963782546637051805829),(1492,123709689569484),(1493,140202833731774),(1494,972895731106496662),(1496,1031443076219551945),(1497,8560302678879076163717),(1498,1013428676904665284),(1499,1139534415280120018),(1500,9076770979996205965462),(1502,1098997070630109389),(1503,436884902143926289),(1504,16712106200),(1506,8302034753246813757597),(1507,1013428677710028996),(1508,9076798002144061571207),(1509,8191327264457945718919),(1510,9076770979996205637767),(1511,1013430876934611104),(1512,17114800354),(1516,4686035998007800373303),(1517,1139534415078588569),(1518,1130525566757953671),(1519,292768064666312729),(1520,139103590645953),(1521,1031445275242733721),(1522,9408852908468806017232),(1523,1071986467646464175),(1524,1031443076219478163),(1526,571992890830938160),(1527,9408852908469007302810),(1528,1071984269093052582),(1529,571992890495352854),(1531,118210990121107),(1532,7563957791726800871560),(1533,139103590686877),(1535,2597141),(1536,8560262142083846447240),(1537,436884902144081949),(1538,534855084371945943980223701127),(1539,1148545462288638128),(1541,9076798003793396162710),(1542,1144037465621381325),(1543,8781713156154913759408),(1544,2140065532221906542598),(1546,586853704731496090487578239174),(1547,423386197419933718),(1548,1013422626637562001),(1549,47834460635158),(1550,1148548762434289862),(1551,140203303420070),(1552,38386715538020300621275180),(1553,139100905013276),(1554,125907370434729),(1555,79171347292193),(1556,83569393803297),(1557,563003285440069692),(1558,123709689569481),(1559,423386197889835033),(1560,9335178535359059845294),(1561,391858251249369095),(1562,17114636327),(1563,562985691710201881),(1564,140203102232777),(1565,1148557009576632508),(1566,17114833086),(1567,572025879535558743),(1569,8744788131814651240580),(1573,1031445275242807497),(1574,1013427027637182621),(1576,4685909894469454929945),(1577,4685909891720273322016),(1578,995412079304810661),(1580,1139538264174731440),(1581,968389382095708310),(1582,1013431976445812881),(1583,1031441426146336915),(1584,120960709206212),(1585,1013430876867518665),(1586,15101280465),(1587,292768063391211537),(1588,16980336797),(1589,139101979844796),(1591,47833453633555),(1593,121332028120386467543837097988),(1594,33539064520742),(1595,4949452701287430391396619166228550),(1596,139103322218702),(1597,1013431976714739913),(1598,1148541614467260561),(1601,47832447107091),(1602,563017029335531597),(1603,126113984913915908),(1605,423386197419933721),(1606,139644487065687),(1607,9408857399971791863974),(1608,391843406030233604),(1609,9408852905719624155286),(1610,1013431975707672733),(1611,563017029805154349),(1612,999917878961578119),(1613,69826371084375),(1616,38386900045993434027507756),(1617,4464566973385440542788),(1618,124809335447748),(1619,53332622811168),(1623,123705863905296),(1625,29017651170518961356374044),(1627,1783478785128718412),(1628,201218077605937),(1630,963883583378350217),(1632,1108016365787955335),(1633,3320765255824928464902),(1635,140204511707326),(1637,3210048751038498021398),(1640,8302034749398522790045),(1645,70125630574459423940616337),(1646,436884902143983641),(1647,309512213530320782689804173358),(1649,25993934493259411985842180),(1651,68726725238869),(1652,3837251556495415607321),(1653,69827377856572),(1654,50583374045252),(1655,68725584339012),(1656,563005484866117705),(1659,3837359658831538552840),(1660,69826370871355),(1663,143617668984422448746939432964),(1666,391843405828792327),(1667,2140029502325107515398),(1668,1819524072808636460),(1669,17114636486),(1670,563017029469773901),(1671,91813382119446),(1672,1071986468787191953),(1673,14647106637931078631428),(1674,1581080),(1681,468412297619251205),(1684,14499388562457818710020),(1686,52232909922372),(1688,14905261975223333683218),(1689,68725651497020),(1690,572025878461669447),(1691,572025877991931983),(1693,17114833118),(1696,68725584339004),(1701,123709890871453),(1703,68726725025851),(1708,1837538475210555468),(1713,572024230267854903),(1714,1139536614571098140),(1720,9076843043636752343175),(1721,1783494178157273166),(1722,57177826205701),(1724,140201223045286),(1735,524312),(1738,14610114074992253001772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751003 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x314c25881bb1085 0x14d45848565194e 0x89e1c480dd044e 0x6ec42382811051) (w 0x374113814b028a 0x13fc0e98389098e 0x18341c540dd90ce 0x406b805083a7)) (q (w 0x2c240e98aaf000a 0x74e55782c080a3 0x2052113c5d50e0d 0x109c22c42c785fa) (w 0x206c11984650c5e 0x2c5c40d41438286 0x18bc31482330bbe 0x308c0a18565081a))) (q (q (w 0x1b543058be10fb6 0x247432a868d0d3e 0x14d42fa866b16e2 0xb5c55641438b32) (w 0x182c39e862e8467 0x8cc509868d0daa 0x1584206885f0bea 0x166429a814309b6)) (q (w 0x874317414381ba 0x8ce2b28331081a 0xcc410e82290e39 0x51439d84590c3a) (w 0x1aac47d87db1aca 0x19545b785f50b0e 0x247415f8b710d3e 0x182c2ca82328717)))) (q (q (q (w 0xe2c0dd85350daa 0x2dc448e868d057e 0x21ba119c5f5004e 0x103431783c30c32) (w 0xafc1988567043a 0x14242fa808d028a 0x2bac11984db0a36 0x158a046c5f50cd6)) (q (w 0x136c04685350b2a 0x3740a182330a3e 0x128c5d8408d90ce 0x2b4c521813681bb) (w 0x8ce35489748287 0x23740fbc1f70da9 0xdc661438b8c6e 0x158a258c46d08de))) (q (q (w 0x2182263c52f09c2 0x146e42d84ff8b8e 0xa442ccc5570119 0x1c7606d8d128e0f) (w 0x32dc2b2839108e5 0x13845b14739901e 0x158c653847307d6 0x105427844e18aca)) (q (w 0x1ce403384e1196e 0x2f44e086f10e0a 0x1c1c41540678026 0x67c355806689c3) (w 0x210a033c1010b32 0x4046828067127a 0x20a2033c4e101b2 0x19c0a58145127a))))) (q (q (q (q (w 0x63a033c70705ce 0x13141f9838b0f96 0x11bc2cc819f10de 0xb9e06c84730072) (w 0xb9a1c5c7ad0eb1 0x19c6178c1703fe 0x19c64684e101b2 0x19e2cc827f10ba)) (q (w 0x30ba173c2fb071d 0x55a1c7c2f30a5a 0xf0a0abc7db045e 0x59442f44e18892) (w 0x20c43cf883a89e3 0x23604684f10b33 0x15cc318861d160d 0x8c462c8655176e))) (q (q (w 0x14b426b875e89e3 0x155226bc51118f6 0x2414118869f0f92 0x36426b47059246) (w 0x22343cf888289af 0x1a1c5b387a48e0f 0x2f6c15f885d0642 0x4e419647398272)) (q (w 0x19e03388668e77 0x1061d980410751 0x23e2028c13d00a1 0x741cc43b380b6) (w 0x10ce0af84328eb3 0xc723afc21d17d9 0x3dc046478785f6 0xa0439c83fe811b)))) (q (q (q (w 0x233a046c08d00ce 0x1a1c3e6870b0f2e 0x4ea1ffc0670a22 0x18c26981010a5a) (w 0x4ee43988931092 0x248c11884f10669 0x4ea269c51105c6 0x134c424813b8186)) (q (w 0x6ec1ff831d05e6 0x166406c85110fb6 0x1b721ffc067011a 0xffc2ce88490276) (w 0xbb40dd868701b2 0x19c04685990a22 0xffe25e87068277 0x1c6209dc0670276))) (q (q (w 0x4ec190808d0d0e 0x1a1c36e87b889a7 0x1a1c14e44f180ce 0x23441545998642) (w 0x18c44ad857a8b3b 0x241c384230806 0x1b1465282bf168a 0x1aec35485cf0b6e)) (q (w 0x1a0c288866b08d2 0x210a2e7c1970c2e 0x1460fa852d00a2 0x9ec067872f0201) (w 0x1b7609c832d05e6 0x216c36e80510af5 0x1b143648627057e 0x2182028c1970d06)))))) (q (q (q (q (q (w 0xd9419b885b13d6 0x194c32a85bd08ca 0x65c2ce85cf00a2 0xbb433587db0c2e) (w 0x13c42cc824b0d06 0x6ec09d84d30642 0x1460338511011a 0x14441584d707fd)) (q (w 0x29c209dc067011a 0x28bc32c829d0466 0xbb42ea849b176e 0x23434381bb8a22) (w 0x4ec190806700a2 0x2360e687da80a3 0x4ee2ed843102ad 0x16dc65e825b037d))) (q (q (w 0x55c08686170846 0x175c33586c90fb6 0x1444176808d13ba 0x194c155809a821b) (w 0x27742eb810d0c96 0x11a428882ed011a 0x436028809b80ce 0x4ea0abc2bf0e75)) (q (w 0x144086813b8a22 0x26c286405180ce 0x1f7c3fc409b80a2 0x1f6c38281ba821b) (w 0x1444343810d18f6 0x11a4028813b0b7e 0x13da028c0670136 0x2dc42e585f5042a)))) (q (q (q (w 0x144402889750b0a 0x19c288891d00ce 0x83c0df405180a2 0x27740e78a150b56) (w 0x1944127824d001e 0x26e028886a80cf 0x1b62086cb1d0455 0x148a09dc69705fe)) (q (w 0x3ac62d41bb899e 0x1aa44ce85b2839b 0x331c32986a30d4a 0x83e187861316ea) (w 0x1ae210acb551459 0x185451d423389d6 0xffe324847a85db 0x6ba010c021001d))) (q (q (w 0x62467f44d3802a 0x16cc025819c89af 0x4ac08944f18b6a 0x2402095c0b5055e) (w 0x23408942af8a0a 0x251c3408c0b016a 0x2194282857902b6 0xd941cb4113804e)) (q (w 0x170419e868108f6 0x20cc41b883b089a 0xabc0138575081a 0x44c282869f16e2) (w 0x189413b85b489ef 0x3c401f86cb0c4e 0x302c5e480b50256 0x15d422689470d02))))) (q (q (q (q (w 0x2aca01fc5050af2 0x22f4452805f0b82 0x10dc27b803f1042 0x15d4206869f16e2) (w 0xabc08980270a0a 0x4ae25588be8227 0xfe0898027007e 0x4ac34081031815)) (q (w 0x15e40138113007e 0x2394431403f8a0a 0x14444b403f807e 0x2ba41cd4113912a) (w 0x144431412b8202 0x51e0a38816855f 0x9c15744ab90be 0x13de1b9847a855f))) (q (q (w 0x2192291c98d001d 0x10143174599946a 0x16ae01388648b3b 0x13de2a3848f09ed) (w 0x2da22e7c9370785 0xf0c2edc48f0a8e 0x19642de46279392 0x25b2324c68108f6)) (q (w 0xff41e146978cfa 0x1c162a383c28dbb 0x23c2212c5470849 0x150c01f47078c86) (w 0xffe32183fe807f 0xeac1d885df06c5 0x2e5c2a385111932 0x2ca40078c2d0786)))) (q (q (q (w 0x31aa385c48f007e 0x10a401e83ab05c6 0x298201ec37b091e 0x249436244298c96) (w 0xf42fd84290e0e 0x3c247851506f6 0x24078403d8e16 0x1204268855286f7)) (q (w 0xdfc60e442988fa 0x4c08045538c3e 0x88c16483308e0f 0x19f42a48a5c8e17) (w 0x16142e685b28e33 0x1cc40b472f8cee 0x342c025855e80e7 0x1cee26f83ba8e73))) (q (q (w 0x1e5e4f78adf19bd 0xcba3cfc673171d 0xb44df47a5961e 0x9bc3838101048a) (w 0xb654387a504d6 0x1946328865d08f5 0x1eb64448027110d 0x169a3dcc003112d)) (q (w 0x14b458d47bd8b9a 0x9c02888b28f93 0x1f3601888788f97 0x2fdc24b8bcd0041) (w 0x1c3a010c3790d02 0xf4c659470f8bea 0x14f647e853c8fb7 0x284a3efc5490d2d))))))) (q (q (q (q (q (q (w 0x143c4e247f38d3a 0xc1617f83048ff3 0x15e23fec4df15fd 0x26ea40ac5430a06) (w 0x144c3cf481b8bd6 0x18f631e83868f3f 0x208605f80c70df5 0x209633984db08c9)) (q (w 0x2f22413c67308c9 0x150c5e4482d8a8e 0x1a943008c1c9073 0x184c2eb86530d46) (w 0x18dc2384601943a 0x214e5428aa090a3 0x1b4a43ac14d141d 0x23522d4c1dd0b52))) (q (q (w 0x237e01386d389d6 0x1caa472c90908b5 0x159a273c4e709f6 0xbb227dc41309de) (w 0x100405048eb86fe 0x17744cb40a18152 0x23c629984728803 0x1204264840308b1)) (q (w 0x23e63408447129e 0x4aa2a0c5410ac1 0xdfc2d648fb80c6 0x143c5e745ad8d02) (w 0x23f440a83c291fb 0x76419848159416 0x14c50148ff83c6 0x241605a812c9203)))) (q (q (q (w 0x1c9a267c4cf0229 0x171c6744727955e 0x158c1f6841a9213 0xf1c1a5441b8ace) (w 0xb2c0a083308697 0x198c2c287bc8283 0x1ef61bc8bb4878f 0x1cba489c50b08c1)) (q (w 0xa262c286770512 0x246e27580590acd 0x2f1a073c0e70901 0x145c5d3448186b2) (w 0x285c0db491f877e 0x2e415c41b78cea 0x249612284d68173 0x24a617f83011589))) (q (q (w 0x1cbc2da804b0c79 0x19dc17885cd0b0a 0x16d402589aa85e3 0x28e439e404b8b66) (w 0x94c05d42318462 0x23e405b865e8177 0x111c2308463099a 0x2de2c286810cde)) (q (w 0x299a129c68111d5 0x2c05b44638bee 0x16c02989c0816f 0x111c246847a899b) (w 0x1a163428b7a8c7b 0x1cbe6858739070d 0x18fc21f84d704d9 0x1b3e47186ce8e7b))))) (q (q (q (q (w 0x2452475c2fb1251 0x180c35648f9803a 0x23e422d46038cfa 0xef61de8c0c8d5b) (w 0x21e1a8808707cd 0xd4630c854f0d2d 0x23821f3c01b02e9 0x172c12946978672)) (q (w 0x7de0fb86d884a7 0x1582470c14b0661 0x1f8a47cc537081e 0xe145d649298cfa) (w 0x24de0a58b66925b 0x11fa49dc23f1a21 0x754197493d8d02 0xbec01689371287))) (q (q (w 0x2c473494d8296 0x25560ea802c92a7 0x1b94618821912d9 0xd7a335c66b0d3a) (w 0x262a1f0c02507c2 0x235c0fb87c7040a 0x1f1e34785391936 0x256e1c3840313b5)) (q (w 0x8960af85130449 0xdf6341837d1ae1 0x9ea13bc2770e01 0x1a0c0cb89b50432) (w 0xf0c51b83868e03 0x1614403840512df 0x1144227800d0ce2 0xf7c389835e92e7)))) (q (q (q (w 0x94412d85a70b46 0x2c33885850d06 0x1144227844b0caa 0x9cc4b985b484a3) (w 0x9462c2868304a2 0x9ec20280ed12dd 0x1a9c00688070b6a 0x92c128865f056e)) (q (w 0x9dc33886830b0a 0x161434182510572 0x2dfc0e742518ce2 0x9443388585032e) (w 0x7be0f7825c84e7 0x9de33881810b46 0x231c46989d3117d 0x9dc2f24405916a))) (q (q (w 0x1614341825104e6 0x31442742518496 0x11c4139c8371162 0x27b4353865f0872) (w 0x17e412e83c3039e 0x60c2d385a306b6 0x16e4176819b001e 0x944338824b0d06)) (q (w 0x112e14085850d52 0x9740e78453144d 0x168c1c385f90782 0x19c4004818306ae) (w 0x22dc60d88c08783 0x11c451e88c288a3 0xc6c15b865f0872 0x1240cd827b05e6)))))) (q (q (q (q (q (w 0x1a0c22583c1001e 0x1aa412886710496 0x168218dc4510b0a 0x17d435d86c9075e) (w 0x201c024870112ea 0x92c341837d0336 0x3c2c286f50ce2 0x1c045ab43af84a2)) (q (w 0x92c1d78183095a 0x22ba1d7c2810ce2 0x28f400188810b8e 0x112c51e88b88897) (w 0xbcc432886d080a 0x1a0c1be819b04f6 0x112e067827f0496 0x218c228c51b0005))) (q (q (w 0x9744f68273080a 0x112c007818306ae 0x9fc14080cf0e02 0x19c412585850636) (w 0x21aa139c3af04a2 0xd5c432886308a2 0x16e4612819b001e 0x1614341827306ca)) (q (w 0x3a139c27d04a2 0x16cc4da819b0782 0x92c2c286830b6a 0xebe309831b84a2) (w 0x9de125858504ed 0xd7c2d086250ae9 0x114c26884cb077e 0x12cc13982b70cbe)))) (q (q (q (w 0x124141828104f6 0x1a0c1be819b100e 0x944338824b0b0a 0x944007831b0c16) (w 0xf0613b83af039e 0xf0c26884cb0ae9 0xac430a86250cbe 0xd6c12e82730966)) (q (w 0xd5c2d385a30506 0xebc1e082810306 0x92c2c28683039e 0x9dc18d860b0ce2) (w 0x3c1ab838684e7 0x188c38088070092 0x92c2c28273032e 0x2dfa139c31b04a2))) (q (q (w 0x265c1e142b18ce2 0xadc32f844908b2 0x16c41c3804904f6 0xac40e786710496) (w 0x1a0c13985850d52 0x60c007427b8c2a 0xadc143800e856f 0x9ec2dc831b8336)) (q (w 0x1a0c139858504a2 0x161418d85b484f7 0x9ce341827304a2 0x9ec1be8357001d) (w 0x9ce128858504e6 0x9ee03185c70731 0xc6e34183851ae1 0xdf6007835b143d))))) (q (q (q (q (w 0x259c1be82b70b4d 0x16cc0cb8277039e 0x19c412586830b72 0x1614139831b04a2) (w 0xf0c4b3862a856f 0x3c0c185a706b6 0x19c4125868304ee 0xdfc2c2831b04a2)) (q (w 0x9462e58273056e 0x9ce41a8027106d 0x9de33784590b41 0x64621e84e30321) (w 0x130a0a0c2290281 0xcc419686bd03f2 0xa5a15bcb9515be 0xe2c0eb4297853e))) (q (q (w 0x59c21241d786da 0x30c10589c086b7 0x299c62a870e86fb 0xf4c4b443878bea) (w 0x1a3c4ae86b7000e 0xfdc34786b90976 0xa221c5ca3d11ae 0xe442942898b9a)) (q (w 0x36454b826f0e0e 0xf063378b9a875f 0x262a202cac91ae5 0x1ada212ccb91562) (w 0x112e164832b03b2 0xfbc2f88341072d 0xd44e043418f62 0x110c395834107de)))) (q (q (q (w 0x2c6c239846d0882 0x1d9c3b08ca10fee 0x81458d40358eca 0x9ba1a0c8d7040b) (w 0x84c0ce445181b2 0x16dc20586830086 0x146426040438b66 0xbb62e582ec88a7)) (q (w 0x1002256c44d1071 0x113c07344018cc6 0x12ce24787bc81cf 0x1f5a047c661011d) (w 0x17044e744c38cc6 0x83e33f820e8997 0x1b3a268c00b123d 0xe40eb451b8a9e))) (q (q (w 0x75e1b388f08073 0x1e222d0c33d11c9 0xbe43d245b18cd2 0x28c10680948b73) (w 0x10c45a940958152 0x223c3c388d48147 0x342c22d8d73113e 0x9c60d836506d6)) (q (w 0xa2c00185bf0876 0x1fb406380751716 0x161c0cf85c90fce 0xcdc00182510712) (w 0x19ec025436b8216 0xa44420861316a6 0x97415f8cea8b93 0xdac14885c9107e)))))))) (q (q (q (q (q (q (q (w 0xd5c3a980670bd6 0x19c40be82510562 0x10c400185bf004e 0x9c43640678b0a) (w 0x155c00f857a86d7 0x17962f58a668b93 0x1ab426d84f90b91 0x14e621d852d0a72)) (q (w 0x118a021c3750085 0x192c4a8434f869e 0x330c014800f1616 0x27e4296884906ca) (w 0x16fc21d89710f0e 0xe2441584b90006 0x10ec69b868f1a1a 0xa9415080068053))) (q (q (w 0x1fec32080ad0ec6 0x1df43bd87b10f6e 0x136c01488830f6a 0x34dc25c86ad09f2) (w 0x10ec1c4868f1a1a 0x12a408d8576800f 0x12c42968539000e 0x12e435684db09f2)) (q (w 0x343421883890aae 0x1e21d8d370d1e 0x14b41e186150085 0xe2400185bf0962) (w 0x34dc3478d0d0862 0x78c3e340298876 0x1c0148d4119ce 0xd5c1a7836b1a6e)))) (q (q (q (w 0x16fc21d82510ce2 0x19c2c285870006 0x339c5a587c2800f 0xa61db84e31a82) (w 0x16fc1e18ba510dd 0x10e00385850006 0x18b42da820909e1 0x10c338834e80cf)) (q (w 0x46e35183428087 0x1e003804310de 0x10e6868d370d59 0x216a0d2c9c10349) (w 0x1c43442a184fe 0xa42c787c2854b 0xd0e00184e319ce 0x20ac218843b002d))) (q (q (w 0xd3e59f89ba802f 0x1c2f144b98d5a 0x23342e1887e8aef 0x5e00b85768bc7) (w 0xf8c1df85551789 0x31400b43bf8c66 0xc7451e888e8c47 0x7a614281e905e6)) (q (w 0xefc2e487c910ad 0x11a40f4860907c6 0x18cc3688007004e 0x89c21880030b7e) (w 0x68c3058623003e 0x68e2ab80170476 0x14e42e484db069d 0x34dc68684b10a5a))))) (q (q (q (q (w 0x178c1a180c50d1e 0x10ec01380030346 0x5c00384310712 0x33ac16187788347) (w 0x17c40ec8d3083d3 0x1fbc32080ad03d2 0x35cc3ba87b10f6e 0x343425c889b04c6)) (q (w 0x10ec1a18d370d1e 0x2b469841d98006 0xd94404885c815b 0x160406385251836) (w 0x10ec2f68d370c82 0x1a3c00185bf0f0e 0x2b465c8a3c83d3 0x1dec3d887fb1a12))) (q (q (w 0x10ec69b83890686 0x7a434787e10bda 0xd0c00185bf0f0e 0x35c03a40ad8712) (w 0x17bc04e8cea81af 0x9fc44183f91842 0xbc019810102aa 0x106406b8c1b1986)) (q (w 0xeec3bd87430f7e 0x31469b85ed015a 0xe2421d85570686 0x21b42bb81a3002e) (w 0x7644664033804e 0xe2401381a30066 0x16d2019c017000e 0x19ec32989af0412)))) (q (q (q (w 0x14b449f86f6813b 0x2d4c04e8a1d198e 0x10c400185bf0c26 0x2b6019886f002e) (w 0x22444b882d513f1 0xd0c00b843b0aae 0xcc46a85ed0712 0x1ca413f82a5004e)) (q (w 0x1e01980070006 0x2b40038613133d 0x1e00185bf0862 0x184c08d8c65133d) (w 0x1cbc52540178b7e 0xc00384690a96 0x143407189ae8067 0x184c3008a1d0dce))) (q (q (w 0x35e211840a815b 0xc00b80330159 0x5f41e44017800e 0xce2c286710216) (w 0x1c00185bf08aa 0x13fc00140ad8012 0x2b6056885b000e 0x21c2071c2511109)) (q (w 0x38e07185c704a2 0x42e402860503ed 0x1c00180ad1495 0x1c5258002815b) (w 0x11a40ca885c82ab 0x2b400380030b7e 0x171c42d81550b0a 0x218421d81190006)))))) (q (q (q (q (q (w 0x34341ea4119800e 0x22bc014868f1a6e 0x5542c380170876 0x42a014c0070232) (w 0x343421d8d3700ea 0x6920d1c1190d1e 0xd9c1c680c7017e 0x22040ca889113f2)) (q (w 0x11a401485c70346 0x1c00185bf0876 0x5542c280ad002e 0x5c43740298232) (w 0x1bfc0088032802f 0x20c417d810b150a 0xc2df84550522 0x1a3c686843b1a6e))) (q (q (w 0x4600185c710b6 0x38c0ca8933105d 0x16142df84690022 0xa414580030b8e) (w 0x1c05681550232 0xc2e3885b002e 0x42a003c00710c2 0x1c43640119ab2)) (q (w 0x13543d04007804e 0x1ae200bc4b304a6 0x29f2014c6910976 0x14dc56c83bb099a) (w 0x29f402980748067 0x22540038896815b 0x2c440d740e3913a 0x2c6c50385608217)))) (q (q (q (w 0xe0c176411991ae 0x19dc2c284010786 0x5f41cf806682ab 0x161434085b30306) (w 0x19c42e58a670ea6 0x6562ee867880cf 0x68e1e18547149d 0x25720d2c3f11a69)) (q (w 0x2c6a0ecc11f0242 0x1920f4c3ef07da 0xd2c1cc40658296 0xf642be41f78736) (w 0x1bcc39742278af2 0xa162b5846084c7 0xa961d483dd1631 0x306c01c86970b51))) (q (q (w 0x10ec06d8c83150a 0x36e2a889a88073 0x86a0dbc613036d 0x172c0cc85b7008a) (w 0x86e1bc8cda808b 0xb5622485031739 0x74a02bc0570455 0x253406a89611562)) (q (w 0x32e2176c14b126e 0x2b740c7875b100a 0x2a7c1518c7519f2 0xb0c56e8424831f) (w 0x75417d868f147a 0x253406a81d5031e 0x24dc17d89611562 0x2cea0c7c2ed0296))))) (q (q (q (q (w 0x18ec4dc42ed80ea 0x38219dc33b09ea 0x10fc1dd8c210e5a 0x2ce21a5c63f087a) (w 0xf94304434f8cca 0x14d41a041f183e2 0xe0e0a58ac28683 0x14021ccc47504d5)) (q (w 0x198c0ca439f8472 0xefe2758cec832b 0x339a1e4c0ad0775 0xf963fb83bb0be2) (w 0x33aa1f7c52d1599 0xa5c35c43f991fe 0x1d4a14bc68f1376 0x2db437544018cde))) (q (q (w 0xf0a20cc6550872 0x1096309811b1016 0x2ab215bc2b70acd 0x12ce335847586a2) (w 0x13bc2b083cb0d69 0x306c0a28c908797 0x135617c86f88973 0x12ca280c5f70c59)) (q (w 0x1a9c15e44b38cfa 0x42e0c4810a857b 0x6216bc2d70d8d 0x172c27845258a96) (w 0x13c633d86130b0a 0x21b21e6c3cd1395 0x20b41e1453980a2 0xdbc55044ad895a)))) (q (q (q (w 0x16142e582b08aa3 0x15de074892c8563 0x12c22bcc2471249 0x21b2258c5351a6e) (w 0x184c14445a98b56 0x172635183c28513 0x177643b89a510f1 0x1a8c2a689511241)) (q (w 0x18161e78b468bc7 0x143c48c46238b22 0xea2254c4a90c4b 0x246c20d437786ee) (w 0x18ae2a480768753 0x218a330c3e30c11 0x19e64328665800e 0x1a0e2be84c90afd))) (q (q (w 0x1a5e46180071171 0x1a9e42780071099 0x24ea354c4f91035 0x72430446bb8bd6) (w 0x189624d86248d93 0x4da367c4871029 0xb94379c12d099e 0x1bd63378abe85cb)) (q (w 0x257416682c50231 0x136c625411989e6 0x1bde0f38864858b 0x22ea37fc05110c9) (w 0xe1c26147018f96 0x12e02586308987 0x198c26145738ae6 0x198e01388ba8987))))))) (q (q (q (q (q (q (w 0x146a389c49d10cd 0x1d9a28dc61f06fe 0x32541e147298592 0x184c3298cc68e87) (w 0x27b409b475397a2 0x1d8e53f88468eb7 0xd2364c6c90c59 0xaa201ac3a506ce)) (q (w 0x6ec09642a99326 0x1dd6127825c8377 0x1a6083806d00d1 0x37a036c52f0d15) (w 0x15bc178410785ea 0x29ec12f86770096 0x12e3b785cd0b0a 0x9ba178c6631165))) (q (q (w 0x2f02297c26b0af2 0x112448945798cce 0xfbe1f7886e8cc7 0x1b32345c1b710dd) (w 0x142422483c104b2 0x36443242598d3e 0x1d2e1ec874a8783 0x5523b7c2fb18cd)) (q (w 0x225a0aac61508b2 0x213a3bcc68f1ac6 0x1b6a3bec8970596 0x16bc06889450066) (w 0x14f2019c14b05f6 0xcc43146db87ee 0x4c2019c85f10b6 0x358c08b8d4b0252)))) (q (q (q (w 0x29ea094c68f14f6 0x268444a47899ac6 0x2e409487890f43 0x182c30a8617039e) (w 0x21bc34782b10cee 0x1dfc07b84af17a2 0x2e633385850af2 0x97c33b85730095)) (q (w 0x12e2e6858514f6 0x96c2d18c43078d 0x12c35780b90012 0x19dc14984c310da) (w 0x16143338a7b04be 0x1dfc07b84af0b9a 0x9c44b404b8af2 0x1a3c3c440b9912a))) (q (q (w 0x16d40c384508253 0x21bc17d81290c16 0x22ec178886d17a2 0x19dc02584a71132) (w 0x16142bc877f14f6 0x1244433404b8b9a 0x12e02581298af2 0x179c411843501b5)) (q (w 0x2f4430986530dc2 0x22ec06c85d90cee 0x16da06dca7b0efe 0xd9417d860b1a1e) (w 0x21bc34789fd1ac6 0x21b42ec887b01b6 0x1dfc45d8a7b01b2 0x226425782f10526))))) (q (q (q (q (w 0x12c2bc877f01ee 0x17cc2bc40db8252 0x10ec20289b885e3 0x307a1e3c36906ce) (w 0xf1c3bf4405830e 0x10ec06c847105e2 0x16a44328a7b0efe 0x4a402580db10d2)) (q (w 0xbec3a9886e8097 0x218a06dca7b05e6 0xa3c2bc87130096 0x4a61a2886e8097) (w 0x1dfc53d8689036e 0x1a2a178c04b0af2 0xae415e43c78ba6 0x27b40e78449049a))) (q (q (w 0x2e24357861702aa 0x122c3e685850562 0x1dfc53d825f0cee 0x174c02585790cce) (w 0xf0c1e2803282ab 0x182c1298a7b051e 0x12bc333824d12ce 0x1dfc07b82f102aa)) (q (w 0x73c1c485570af2 0x12c5c486170562 0xf22019c6770b0a 0x17b44a285630a6e) (w 0x21dc0a582fb09d6 0xc443e887310fe 0xa3c3bf804b0066 0xe24178815514f6)))) (q (q (q (w 0x2b458283ba8067 0x17741e1894507d2 0x31a40a5803105f6 0xcc42f84c314b6) (w 0xe2402585d302aa 0x29ec147877f05e2 0xce149804b078e 0x216a0aac0d90b5d)) (q (w 0x1da40aa42b98526 0x1b4414482b90062 0x29ec147877f0096 0x29ec12f831882ab) (w 0xce147803302aa 0x5563bf87d914f5 0xa3c01989f70b5d 0x29ec3bf80d90096))) (q (q (w 0x7742668154857b 0x29ec3bf804b13ee 0x1ed43aa8033051e 0x21140eb84c7101e) (w 0x27dc53d80d9057a 0x12c3bf828f0066 0x21bc3bc88c082ab 0x2e24305826308ba)) (q (w 0x29ec25781550f9a 0x155c2bc877f01ee 0x55614783890096 0x22da0ebc68f1ac5) (w 0x98e0eb8857018a 0x29ec131828910dd 0x2e24305877f0066 0x122c1c484c30096)))))) (q (q (q (q (q (w 0x55423480310af2 0xcc3d0804b0efe 0x554245877f051e 0x75c43742638af2) (w 0x2114062877e83af 0x122c13188770066 0xce149857902aa 0x184c318821d19b9)) (q (w 0x4a42e9804b0efe 0x36c2f3881f086a 0x228c24a88b101b2 0x1dfc0258a7b10ee) (w 0xa3c47a82930ba6 0x36e2bc86870066 0x21bc0db838f1599 0x122c4528129868a))) (q (q (w 0x12c53d80db0942 0x15e401985d30efe 0x1f340188b8481b7 0xcc02585790efe) (w 0x16c430b892a82ab 0x5542c28b890562 0x12c01385d30526 0x182c0eb415581b6)) (q (w 0x29ec2c28b8917a2 0x6de025815510da 0x12c0db82930f99 0x6de2bc84950efe) (w 0x13ac1e883ef131d 0x554436877f14f6 0x218206dc04b01b6 0x36e01980db036e)))) (q (q (q (w 0x174c24a8129112d 0x29ec14780db1126 0xcc02585790efe 0x12e17a84d48067) (w 0x26f206dc00b06f5 0x4a6370862f0d1a 0x343435a858f0d59 0x18e41fa41558876)) (q (w 0xefc01c801d02aa 0x2d6a01cc4eb0006 0x6de2be857f0a96 0x15820ebc5d517e1) (w 0xf0a131c1e90a6e 0xdcc6024289807e 0xaf61fc8d088527 0xd4433588ed1529))) (q (q (w 0x175405142f18cfa 0xc6621689488147 0x19bc2fa845914cd 0x186c5f386e2868b) (w 0xe3e2998ada86f7 0x158a1a7c4a1069d 0x109c4c443c789be 0xfbe074894a8793)) (q (w 0x258455882c117bd 0x235a1fac13d05f6 0xfe634786d70db6 0xe6e0f481a50735) (w 0x1692228c1d90201 0xf5e2fb863307ae 0x1176352824d0cbd 0xb6612682d904b9))))) (q (q (q (q (w 0x1ca2245c67d0f39 0x15437d44918586 0x141c260405589ae 0x122455544958a8a) (w 0x123c2d644a1888e 0x12b43f8845e894f 0x189422384610c86 0x2d426c44ad891e)) (q (w 0x12b41e185431816 0x1184321864509ee 0x12b6223848f0c4a 0x143c28184a70785) (w 0x2ca2253c447095a 0x1f6a256c5050a2a 0x12be4ae8ceb0052 0x1b820f3c1e71161))) (q (q (w 0x130e33e86a30a9a 0xb8c509865704b9 0x352c0b444c78ce2 0x18bc2ba857d073e) (w 0xdfc1e185ff085a 0x72c32985bd08f2 0x18ac50e86e704f2 0x1524309811b0c02)) (q (w 0x11e6128803084f3 0xb92266c6a710a9 0xd1c2d042e58396 0x2d1c6734347867a) (w 0x128c40043b7876e 0x11243a58c5f00e2 0x2ec2038c0dd17c6 0x2fa400740dd8892)))) (q (q (q (w 0xf0c210837689ab 0xddc215804086ef 0xd5c32c88ee8083 0xd4c02084d486ef) (w 0x2222020c5df06ee 0x1021bbc7350782 0x52440b404181ba 0x37603885671056)) (q (w 0x37426d84491895 0x10ac1e1840d086a 0xb142b340dd8842 0x126c06e8866858b) (w 0x126c43340dd8082 0x66415543c18082 0x25aa0ccc1cf001e 0x137c4cd84c5034a))) (q (q (w 0x11ac4dd830109de 0x17ac43680d90a6a 0x10e4625442b8bea 0x136c27784df0962) (w 0xe24215883f1376 0x1c42fa85eb0782 0xfa42708c4a8857 0x2c6c46b830112d6)) (q (w 0x193c3a384e08893 0x17dc1e08585058a 0x137c22485590ab6 0x23044dd84db09de) (w 0xf0402084890856 0x299c2fa85f70bd6 0x2d4a020c3530cde 0x21bc278855f0412))))))))) (q (q (q (q (q (q (q (q (w 0x97c02080dd0bbe 0x37632687728083 0x1042c2817d12c9 0x2d3c2d240418bbe) (w 0x104128885c858b 0xd4e3a889748083 0x10ca05ec0bd06f9 0x14d408c442b8936)) (q (w 0xaf615e832c8233 0x1e5423780d90605 0xc0e4b580110882 0x25121e3c531078d) (w 0x1bc37c8ad7040a 0x17c447c87ef0fea 0x147459542058d66 0xbc623a82f08883))) (q (q (w 0xf2c14f81e30409 0x235c11984eb1376 0x14fc69942058d1e 0x20409b44498e56) (w 0x10962e5842488eb 0x19a258c3ed07c9 0x124c34244c584a2 0xfd655783f489ab)) (q (w 0x179226bc9430659 0xf740dd44d9866e 0xb020ddc52707c2 0x2de436642c19562) (w 0x132a1eec68d0c6a 0x5c4000801506e2 0xeec3bd874f0f4e 0x5c631d8b8d087a)))) (q (q (q (w 0xdc61ce83eb0995 0xe21f5c2ef0d95 0xdac64888d90a66 0x31416588f28073) (w 0x24d221ec4f912ba 0xfc31344f18a2a 0x5940f344f7891e 0xa3c41e41658b56)) (q (w 0x59441b827300a2 0x19542b5847a82cb 0x79e36386cb0c96 0x155c0b2822109ed) (w 0x886247828882cb 0x341d585e900f1 0x30541ad803d06c6 0x123c110841f06e6))) (q (q (w 0x166c1d84273894e 0x3414580790756 0xd6c06d803d04e6 0x8841b9841f0906) (w 0x59407b825f0bf6 0x1b0416b403d891e 0x176c63183ff03ce 0x123c1b9841f0a8e)) (q (w 0xb8c3654079807a 0xf403c82210a2a 0x21aa03cc6f7007b 0xf437f8165851e) (w 0xdfc242403d80f2 0xcc43540798d02 0x127404d886483cf 0x248c32a8a35176e))))) (q (q (q (q (w 0x16b2110c8630a22 0x248c36589850caa 0x1c12139c03f05c6 0xa261398515007e) (w 0x192c35f859d08f5 0x974145833316d6 0x93c227866d05c6 0xa241e18a0b0846)) (q (w 0x93e01f82730a2a 0x194412e828b16d5 0x93c0078bdd0702 0xa241e1866d05c6) (w 0x93e01f82730a2a 0x93c06d837f08f9 0xa3412f82890786 0x36e1398515007e))) (q (q (w 0x20ea048c091039d 0x9ce4dc824f87f6 0x10e413580cf00f1 0x218403cc2730c7e) (w 0x15a428c84db05e6 0xf4110828d01b6 0xb5e02a87648513 0xb5c127816d0b41)) (q (w 0x7846ba830105fe 0xba41398079087e 0xa2438c8335043a 0xf414682e30a1a) (w 0x8840b2828b10b6 0x15a42b8851909b6 0x1e6118803d81b6 0x29b43178219063d)))) (q (q (q (w 0x97c03c83350bea 0x180c06d856f0ae2 0x14141e182e3007a 0x261c491403d8a2a) (w 0x1e601e82e30d96 0x24078837f0ad9 0x151c0c280190016 0x97c55185f503da)) (q (w 0x192c17186cb051a 0xa2c01e89230caa 0x88422a86f700f2 0xf648083f48033) (w 0x321a03cc48f0865 0xe741cb8013005e 0x36e06886ee805f 0x221a078caed110d))) (q (q (w 0x9c46141659412 0x26ec44841e19172 0x6ec09b4219911e 0x221c00388888377) (w 0x113451942219116 0x6413e8888849f 0x1244572860e84e7 0xf1c3d883bb057a)) (q (w 0xa26347814d14de 0x216a11dc23b10b5 0x98c1a5417d82fa 0x6e00d81ac84c7) (w 0x31da145c3bf06d5 0x26c215ec53b03d2 0x342c309872f16ea 0x194c50e42d78b96)))))) (q (q (q (q (q (w 0x332a174c54f0aa6 0x16cc2da8365030e 0xd9420242ff81b2 0xbcc54b826f063f) (w 0x184c06c82ff01ba 0x54c1ed43338cf6 0x8dc0f941538dc6 0x8de186833483e7)) (q (w 0x358c1a5c3f713e5 0x95631c825506b7 0xdce27184f507f1 0xbac04189050de5) (w 0x4f442143818396 0x145c3ad4397903a 0x4e42a2854b0786 0x51c49f8083062a))) (q (q (w 0x2d74044880c862b 0x24fc18986e105d6 0x1242de8a190ca6 0x46c14080f3008e) (w 0x22633f81390c26 0x352c30f854b0dd5 0x3ce57981310c8a 0xf0c60c84ab1055)) (q (w 0x188437385450a96 0x9fc13a80f313da 0x92c04480e5016a 0x94433f81390642) (w 0x2d609e882a8113 0x2241cb40e59086 0x187c35286ea8113 0x11d40968d4b099e)))) (q (q (q (w 0x188437340f38102 0xe0449f80f313da 0x394415800f028e 0x3ac2a480ed01de) (w 0x22633f81390112 0x224075cc2910cd 0xdfc1e140898502 0x15244718c951926)) (q (w 0x27b2076c11b0c26 0x33440a183150116 0x218c2898673044a 0x10dc0768865000e) (w 0x19fc125814710d6 0x22413f82510066 0x3ac072882b0272 0x22e61388668113))) (q (q (w 0xfaa044c2810111 0x33ba076c5190bfa 0xd9c15e40ef866e 0x9fc128871e81e7) (w 0x21820a1c28310d6 0xfe42968cf100f2 0x17b4003886511ae 0x66c1bc8522844b)) (q (w 0xf0c305808703ae 0x1e429685430daa 0x7a455a8861091e 0x33ac22485eb07d2) (w 0x89417e832305ee 0x1c4328147086e 0x1e62f6868f0fc2 0x33bc07f85910369))))) (q (q (q (q (w 0x26ec191832707f2 0x17b403c84db12ba 0x9444344079800e 0x9fc42d8079010f) (w 0x21bc0a180e51852 0x3ac141886b0112 0x218203cc81d0502 0x14ac1e081df1212)) (q (w 0xee427e40ff90d2 0x34243b387d30022 0x33ac1e980ff0fc2 0xc8c19282f712ba) (w 0x46431868f05fa 0xafc1938acb1211 0x14ec21584af10c2 0x219400888d70a5a))) (q (q (w 0x218c28986730f3e 0x9fc42d832100f2 0x2d407280eb1852 0x22440e886f028e) (w 0x46140828310d6 0x114c2a185470b9d 0xbbc157886500f3 0x20740a3801110da)) (q (w 0xa0c07580e510d6 0x129c43140118502 0x98451a88628113 0x3fe0208860816b) (w 0x31a4577808d0269 0xbbc28c8bfb01da 0x11e4433408d816a 0xabc43280f7011a)))) (q (q (q (w 0x21b4141886b10b6 0x15344c2408d84fe 0xd4449f8a91121a 0x1eb205ac66d0932) (w 0xf52076c88900a2 0xf1c3e0413599de 0x17a442d4143966e 0x89633987748337)) (q (w 0xa4a130c49b0ff1 0x277c1b54275892e 0xa4e686836a84ff 0x11215ec669070d) (w 0xd0c1b540458c2e 0xc4e339825c85ef 0x2ca18ac64f0831 0x19b412c40b38d1e))) (q (q (w 0xd0e361835284b3 0x216a1a9c5c106e1 0x5dc42d4235846a 0xd9e2f0885a82ef) (w 0x216a1b8c5d710b5 0x8bc42d423d847a 0x6e60dc885a845f 0x216a0bdc17b10b5)) (q (w 0x5e442d41938326 0x5fe0bf885a82f3 0x216a148c29110b5 0x67c0ce41bf837e) (w 0x6160cf8184833b 0xa72120c19f0481 0x67c03d429d833e 0x5560aa836a80f7))))))) (q (q (q (q (q (q (w 0x67e19789550659 0x169a1c3c5eb0249 0x22521cbc67102fa 0xe7644d889300e2) (w 0xe5a1d5c2110339 0x1f94017439786ce 0x5bc05782cb0196 0x168467889b91856)) (q (w 0x2be2f684eb067a 0x952086cae50219 0x9ac13782450402 0xfb401482b682df) (w 0x26ec50640298ace 0xfcc18142558ffa 0x30fc4cd83cb0276 0x14d45ec846b0682))) (q (q (w 0x1f840b7426b8d1e 0x5be34782fb1ac6 0x16cc2de819d06e1 0xade50e86130ca6) (w 0xc0e11a822f039d 0xee054803b0149 0x29641f80511069 0x178a054c93106a9)) (q (w 0x12840548b550a16 0x2ee08780ba8153 0x43e28e835908bd 0x2cc21aac2f30e19) (w 0xa1a0e6c1cd0cb2 0x5fe1b3858502fe 0x341a1acc35d0531 0xbec1c5435d8402)))) (q (q (q (w 0x11c41f8846e8763 0x94c12c82768773 0x247438a82bd0b96 0xb8c2fa870f0b0a) (w 0xf641bd42598d02 0x17ec61d86c512ea 0x130a13bc66d0d3a 0x9dc4ba83c30c36)) (q (w 0x1fcc1bdc3510cfa 0xf0626183c2877f 0xaae1b881930555 0xf1e33682e30d8d) (w 0x2f2c32482130125 0xdfc06b849318ba 0x9f444240938a8e 0x9f444340d78032))) (q (q (w 0x11da109c8950032 0x5f41a183d38d32 0x17d426243d586ce 0x836106824087b3) (w 0x272120c4870a35 0x184c5a983eb933e 0x2eac2e486e487e3 0x15ea1f9c67d0a92)) (q (w 0x2ea21fac5030a8a 0xdc411d8b5307b6 0x324a1fdc6130236 0x19ec15b85bd008e) (w 0x2874329861311c6 0x17fc31742b78a92 0xf0c202c42d07ff 0x119215bc2b706fe))))) (q (q (q (q (w 0x143c216862f07be 0x195435283c314d2 0x46c19f8bab0c8a 0x17e420044198c26) (w 0x1fac2be417982f2 0x126c130843107ea 0x26a4203855484c3 0xfd647e857d0d06)) (q (w 0x2222200c7b91129 0xf0a20fc8870006 0x44417442b84ee 0xafc0dd44338296) (w 0x6ee19b83e11856 0xd442fe8c790d95 0x73c15a894687c3 0x13c41f0861b0786))) (q (q (w 0x21b438c87df06a2 0x1c43243e1857e 0x186c15d83168873 0x113428384c317de) (w 0x301a15dc67d0a92 0x5f41eb83c30846 0xa8442e43d786ce 0x136c30c81288893)) (q (w 0x39c007444d8786 0x15342fe8076889f 0xd4429083c30d96 0x219216ec5d105ba) (w 0x13ac01444538006 0x3a13fc36b04fe 0xa44415417b82f6 0x168c32d825c88cb)))) (q (q (q (w 0x11d62f5846f8ce2 0x1a1c266877d0161 0x27bc19b82c48163 0xa2c00e8038858b) (w 0xafc23a447d85ee 0x120e15e8b6e88eb 0x125c010c2150041 0xde430981d706e2)) (q (w 0x2dda10acb310cb2 0x287432983f10aa6 0xf0a24cc11b0a92 0xba630984c305d2) (w 0x5f424ec67113a1 0x9dc1e044a18b0a 0x25c19743c186a2 0xeec3d88a7d038e))) (q (q (w 0x25e20a814b0822 0x21b2208c3670941 0x19ec30984158782 0xb2c207802e8943) (w 0x26e4615843f02e2 0x20ec2e0833d0676 0xd520b8c4eb1066 0x8d41178cdd135e)) (q (w 0x339c2f5862d043a 0x103429683ed141a 0x52c1c185631236 0x13ac1b886130da2) (w 0x11a41488170845f 0x20aa0b8c4eb0822 0x11a41178171042a 0x5c6433885f0942)))))) (q (q (q (q (q (w 0xe6648806d0071 0x11f40a282cb04fd 0x5c437b886c842b 0xe3425c8566846b) (w 0x1af213fc0030726 0x22a401c858f0596 0xc14589e104fe 0x24bc41b403989d6)) (q (w 0x13ac2088039045e 0xe2410a88648073 0x8d40b884490072 0xbfc445403990be) (w 0x219a0b8c58504a2 0xf6c17440398072 0x85611d861306e2 0x10aa01cc7370071))) (q (q (w 0x6e41eb422f888a 0x2c20dcc11b0abe 0x38c0a981390266 0x18a42f580070d0e) (w 0x7c415a82ad085a 0x18a41818661067e 0x10b41ed899f07e2 0x21b40dc8b230786)) (q (w 0xdc408d8499045e 0xfec01c867b0c26 0x7744e040398072 0xe443140b18eaa) (w 0x38e22e81ce8073 0x972099c01110b9 0x1ec04a41539452 0x2562d683c280f7)))) (q (q (q (w 0x259a0dcc6550d46 0xdc09a41dd849a 0xcf408084cb06a6 0x10fc320403780c6) (w 0x1d143c24135848e 0x36e1b780db01f6 0x99c38e84d30365 0x8be61e886c83e3)) (q (w 0x8d63c08a9101d9 0x21b442e82dd1085 0x1394481427f90ca 0x19b411a8331057e) (w 0x9fc4368145022e 0x8d6179836b10ce 0x546368828102a1 0x54401883bf10d9))) (q (q (w 0x54601c836b10ca 0x544464837b0169 0x1b441b58865166a 0x30e444640b5846a) (w 0x22c4ac886082a3 0x54444242358272 0x1ffc0e6883a82a3 0x73601c85c304a2)) (q (w 0x188a04fc2c9013d 0x2a246738015072a 0x7fc50681af0366 0x246c2b1830b07da) (w 0x21740088567172a 0x13ac01c86d115be 0x73205ac0b508d2 0x171c2e1815108f2))))) (q (q (q (q (w 0x2d601c8469016a 0x217422985c3010d 0x21e4338039016a 0x2dd419f89d50669) (w 0x226c61c8892816b 0x21c55e41cd841e 0x7fe179822e810f 0x2a441a882771529)) (q (w 0x30aa13bc86d0cfa 0x159a13fc4eb09ba 0xc8c48d85630962 0x12c3b387ef04fe) (w 0xab627582f905ea 0x77c0d781870e7d 0x13ac15682c90d7a 0xb7601c808703fe))) (q (q (w 0x32c0da800500c9 0x1af46ba81450b22 0x1c0c27583311856 0x4d406540058e2e) (w 0x2a2434885891a46 0x159c1f6872b04aa 0x1416583230ac6 0xbe417a804b0e2e)) (q (w 0x27c53184eb015e 0x7fc275846905ba 0xab2002c039010e 0xc447085870592) (w 0x21c0ff8469000a 0x75c43040058072 0x2ac13681870c26 0x1e8c39088e10196)))) (q (q (q (w 0x18e400e83cf0692 0x325c61586bd028a 0x170c15682c9172a 0x7fc27580050b8e) (w 0x114c002c0870072 0x61c2af88bc8097 0x32c055826d0772 0x24541a487a30e42)) (q (w 0x18e431b801d079e 0x30ac6a086bd028a 0xb245ca8c9711c2 0x12c2e385c3055a) (w 0xe400281ff09d6 0x9dc4324005810e 0x42a025c2f306d6 0x1fdc37c874f07ce))) (q (q (w 0x9fc31c86930fde 0x106a032c4eb0d72 0x1bb402a891b009e 0x1e0c16780c1023e) (w 0x1d143a687490f8a 0x160c0d781b302ea 0x13e032829f09d6 0x1a4c2c8810b159d)) (q (w 0x1ae461586bd0c72 0x2ac136405589d6 0x2ffc0654065848e 0x1644544409f859e) (w 0x159c1f68255141a 0x19404f811f1306 0x15414f8583035e 0x13c2c38a630062)))))))) (q (q (q (q (q (q (q (w 0x159a027c4eb1aea 0x1561ca8061029e 0x1d0441083490182 0x1e343c9879b0de2) (w 0x6bc0da818d060e 0x30ac35e83cf03be 0x7040e184eb1aea 0xed402c854080c3)) (q (w 0x1f7402a809f8692 0x1e4c05f879b0e82 0x634183841d0f1a 0x6bc0da8ce711b6) (w 0x1840ed82cd03c6 0x7040e184eb1aea 0x5b42f78a5880ab 0x13e275804f00aa))) (q (q (w 0x30ac35e801d0c09 0x2641d4405589d6 0x1e0c1678123023e 0x5d43a687490f8a) (w 0x170c2e384eb0356 0xac07d891680c3 0x116c30281248133 0x19404c873d04da)) (q (w 0x2b3c1018061035a 0x15414f84eb0b06 0x18602785c70b86 0x6a04cc0c91589) (w 0x18404c81890026 0x170c2e38055053e 0x1e2c1834013809e 0x1af41e783490f32)))) (q (q (q (w 0x171c27586d11856 0x27a00dc0390b86 0x1e343c9879b0fba 0x78c67388db060e) (w 0x11a427586d10036 0x70c01c85c30b8e 0x74615401b8382 0x78c00e88da80c3)) (q (w 0x13c009801b00c2 0x21c01c86d108d2 0x4e02584eb000a 0x1642b0852d0e19) (w 0x49434686fd16fa 0x160c3028c830d6a 0x13ac17986d100aa 0x7400185c30b8e))) (q (q (w 0x1bf200dc0390516 0x11c4149836d0c72 0x1eac38e83490772 0x1e343c8878f0f36) (w 0x6c0e181c1060e 0xa2c2e385c3003a 0x4c43280030876 0xe436880050096)) (q (w 0x1dda002c867010e 0xbcc00280138a92 0x12c21c80048097 0x28c2ea83ea800b) (w 0x12e2188613067e 0x2192027c4930539 0x16fc24c40138026 0x15402588a480ab))))) (q (q (q (q (w 0xcba025c0390b8e 0x26600280878266 0x218204fca8b10be 0x19c05fc869015e) (w 0x1c2434686b50bd6 0x14bc06786130e1a 0x97c66e84eb1aea 0x27c0028039045e)) (q (w 0xd1c61a88c48183 0x2cc44538a9b035e 0x1c3406e86450cae 0x8bc15f80c10c26) (w 0x30600280390656 0x4940c4806501c1 0xeec037872b0e5a 0x8d40c880af081e))) (q (q (w 0x14bc09680cf0212 0x16546ba8561010a 0xafc09c800309d6 0x3dc045832b0586) (w 0x1961e2832f01d6 0x153c2a683c310ce 0x1411780c10a5a 0x217a045c09f0072)) (q (w 0x13ac2b18139016a 0x8bc3bb88670a5a 0x2a4c42f408b8116 0x22c00280870da2) (w 0x15342e78594810f 0xeaa05ac3511a76 0x2fc060c55f0e72 0x2d4436825f0e12)))) (q (q (q (w 0xcbc19582bf19ba 0x2fe06780050072 0x153c2a680650785 0x35d429780bf0a5a) (w 0xcbc04580b510da 0x1401c832b057e 0x21b2032c867010e 0x2fe33e861312da)) (q (w 0x19f405f86df0829 0xa344718722817f 0x34a439240c98cfa 0x2ac31f80e104d2) (w 0xc4064899508b6 0x1a1c30980c10e12 0x13ac6ba825f0006 0x33c01c8005017e))) (q (q (w 0x204420683fe8193 0x217c2b083c3061a 0x14b42a7854d0dbe 0x13ac6ba852f0192) (w 0x22c33e8005017e 0x219c03280870072 0x2192032c00310ca 0xb24433886d016a)) (q (w 0x14197832b057e 0x217a043c0650006 0x1284432408b861a 0x78c35a40b58006) (w 0x22c19f40bf8d72 0x2d427580bf0d1a 0x219c043806503a2 0x141f0832a80cb)))))) (q (q (q (q (q (w 0x44197408780ca 0xc04388648117 0xf0c0278a0a810f 0x28fc64a83f30576) (w 0xcbc19581390022 0x1aac19080390d0e 0x1403280870a92 0x21c0458220810f)) (q (w 0x21e0328557000a 0x22e2a482270371 0x1a1c2a48a1d009e 0xcbc09c825f0642) (w 0x1401c8065010e 0xc009404f88a6 0x217a043c0650027 0x1b44549804f809e))) (q (q (w 0x40c0454087810e 0x287433e849308fe 0x22e2a4861311c6 0xc345ba8311056d) (w 0x4c309811b009e 0x194432808704be 0x120c45640138006 0x191c07c404f9872)) (q (w 0x13c3ff88cd1662 0xe42e185c70b7e 0x16fc0e6815080cb 0x21e01c85c30b8e) (w 0x342c19f84030b91 0x221444687771346 0x1a340aa40c99106 0x11b429685330e1a)))) (q (q (q (w 0x13ac1458d0b06ca 0x32410788991136 0x32621d836b0b7e 0x217a070c0c11119) (w 0x32407080fb841e 0x170c2e385bf05ee 0x21e04388650072 0x14aa04cc0130132)) (q (w 0x18e431f8125190a 0x61c0ce826903ea 0x32612f855f0e72 0x322070c2b30071) (w 0x21b463a84eb0592 0x3842af87f3030e 0x170c002832b057e 0x26401c801310ce))) (q (q (w 0x19c2fb82e88193 0xa3441d40e18c26 0x38444d80310213 0xe42e185bf08d2) (w 0x299c1c3826881c3 0x21a42af8671030e 0xdac14584eb066e 0x219c06480e110ca)) (q (w 0x170c002809904be 0x22f2002c0390026 0x97c24c80998182 0x14003804b013e) (w 0xe400985bf0b86 0x106c20783e4800b 0x9fc193891b0ace 0x1be43b387c50fde))))) (q (q (q (q (w 0x4e2758adf0eca 0x18343e281330835 0x4c56f85ed015e 0x8a400184eb0062) (w 0x363a025c223043e 0x87c009409f8062 0x32627584570452 0x6c00e86050651)) (q (w 0x3e200dc8650516 0x19ec1e040f98cd2 0x161c025410b8c26 0x8a410f82230026) (w 0x1a8c23183c28027 0x1034280404b8c8a 0x14b42a685610786 0xf0c2fc8c0e8247))) (q (q (w 0x1c3435189af0096 0x94c091885d0ed6 0x87430984eb0b96 0x3ec060404b800a) (w 0x2d400988650096 0x172c0018039000a 0x1401c8013013e 0x14ba009c0b50006)) (q (w 0xc9c03080cb0156 0x2bc20d8325028a 0x17b438d87c50062 0x2b7c3b087650b0e) (w 0xc114821f0192 0x1c32025c4eb08ae 0x19c09185eb13ca 0x8742e582530182)))) (q (q (q (w 0x219412f84eb0c26 0xe400280b50026 0x42444d40618006 0x9a40fc8b1e813f) (w 0x1a6c0d0863f18ea 0xcf42d089b91856 0x196401040af89d6 0x75c5988379092e)) (q (w 0x184c41888930baa 0x268c2ea82e88043 0x2bc010828d1066 0x21940308031013e) (w 0x13ac00984570096 0x2d400180050072 0x6a41a9401390ce 0xcf42d08cf10f2e))) (q (q (w 0x542010c5ed043e 0xe42e185c700ca 0x21b407c88bc8097 0x170c2df804b1112) (w 0x42c466404b8072 0x264117404f809e 0xdac025825f009e 0xe400985c30b8e)) (q (w 0x13e21a821a8097 0x1400985c30191 0x4c043804b0072 0x324070801a80c3) (w 0x13ac030825f08ae 0x69c2e185c70096 0x219c01c80050026 0x184c3ef886c8027))))))) (q (q (q (w 0x4c00388650026 0x184c08d82b68037 0x145c226404b8392 0x10dc0c584c1092a) (w 0x152433e881918fa 0x204c260882880c3 0x8401b84db09f2 0x6c2f680050452)) (q (w 0x4443080390026 0x6c43480610502 0x87405180390452 0x12642e58549000a) (w 0x8600980550026 0x13e42bd81c50539 0x10b4317812907c6 0x8442de837f0786))) (q (q (w 0x12c3738653135e 0x1a1c309811b143a 0x8a4190801b043a 0x152433e80050072) (w 0x10e4010825f0026 0x12c494401b8026 0x152430986e7061e 0x20ac573827a8043)) (q (w 0x19f401c84d504f2 0x224c2a4861311c6 0x8740518021132a 0x219424c85cb000a) (w 0xde00d8013000e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,1148534461332889648),(3,123703179010133),(8,12281454625),(9,1148541064509857877),(11,125909182636233),(12,139103321989175),(13,1148534461332889665),(15,106113677393948),(16,1148541614467588272),(17,6936718953624775114885),(19,16979255381),(20,37782510959200007860224032),(22,19647332212725034982252566),(23,31435023117832310143254546),(24,1026874047126118425),(25,249),(26,11602063208964857975651991795072845887106684665900),(27,1148534465493934165),(28,140201960611880),(29,7674638256168252833927),(30,38386088290163452388024345),(31,1139534415481471191),(32,15369674953),(33,21104030036373592066880364656596762696),(34,1031428780085076103),(37,9408852905717744926893),(39,1044953324540076177),(40,139102516093015),(43,752682354924100121502851080197),(44,68725181653069),(51,8781713154506317529270),(52,7969714099905612628113),(53,70125556787483129102409863),(54,53332421566486),(55,4021840617514677665836),(56,125908377215129),(57,110511187370000),(58,224855832338438),(59,140202632208556),(60,9335065929423309217937),(61,34564106562010543295006309156171841577),(62,4021840617514879008812),(63,1148539963522310316),(68,123709488177236),(69,140202833797273),(70,12281937945),(71,1139547611432919241),(72,932347388990988431),(73,1071980420802404505),(74,8302016736649750921420),(75,1967616586453945731687391428812817),(77,139104865656919),(78,9408970011955795730604),(80,7637744768020833730696),(81,140202833682608),(82,5608368711287790272536),(84,77077101647232625978974365),(86,15089819498398605377561),(88,14647106637932219383812),(89,572025876515356719),(91,8449595192839054729363),(92,1139528367697559616),(93,945858736622321811),(94,14647106630235101306905),(95,68727664771117),(96,1148543811880140841),(107,1139534414206214216),(109,31435760906515622496772119),(110,1148548762098712766),(111,562985691710447648),(113,77078097897519442973540524),(114,85772108046369),(115,9076770979995400216723),(117,123155503390753),(118,1139528365683712054),(119,108310284689493),(120,9298113876332685008950),(121,4949452701288279081244944572735561),(126,247720521641435143),(127,15369674824),(131,562985691509088288),(134,38387896039554180803002384),(135,1031443076219510941),(137,9335016377178527531072),(140,572025878663061533),(141,17114603739),(142,1253440),(146,68726725247027),(147,88520953921552),(149,40878264097695863098152565067800059912),(151,8228238769199743475852),(157,69825297080375),(160,562985690300915729),(161,21104030036372685446239567487525290016),(163,79169199546393),(169,73752592410659409079017605),(171,103914653884478),(172,138544975421525),(174,127557308907629),(178,7822239228153448603702),(183,4686036000205347151894),(184,609138438974994863353909403673),(185,9408911461860494532791),(187,11611185192),(188,125908376985640),(189,90719508283432),(190,15369281576),(191,125908376657960),(194,1026915284114505769),(197,819740904289640502),(199,4685909879623900266521),(201,11745419304),(202,136904567431383),(204,74357498213465677387415684),(205,15638011944),(206,819750800901324841),(207,2398355982997856133142),(209,8302025744948584440012),(210,69827377619015),(219,9408852906269581377696),(221,41875225651923098187364681901077700693),(222,900803498021822473),(223,8560081975006121230376),(227,1819489987813892140),(233,2398351474450225111046),(236,69827377242141),(238,9076897086833690337467),(240,1144053407936053374),(242,563003834994483255),(243,120),(244,69827377635407),(247,1099008613153087652),(248,982955826473919144470224642071),(249,8707732500884695056524),(251,802216581217963555740656402436),(253,378317763405463556),(258,38388006909196199044751433),(259,3837341644433029365768),(261,391835709717291015),(262,7084346956006177234985),(265,1139534415010627648),(266,140202162528296),(268,9372080996613356224566),(274,117110606168211),(278,1824000734870953990),(280,139103590424753),(281,563017030140862524),(283,9408708775685859410080),(285,12953460776),(286,11879456808),(288,1148541614467752143),(292,108312969494662),(295,74357940935341591244456059),(296,1876151),(297,15369691343),(300,139103590604993),(304,1148541614333436064),(305,172884213550892417266390405701732030316568),(309,4686035998007800291353),(312,117112149426308),(313,1139534415145738326),(314,7933032307332046069895),(317,4464440867097980248089),(322,73752777035747027410632865),(323,8560320698775009263749),(324,4686035998007196393489),(328,1253416),(331,38388006873149258003234844),(332,118211795779737),(333,562985690770677785),(334,1116998272919207977),(336,1499176),(338,574473095154568256077478568134),(339,4685909879624235933725),(340,7969961829224622252164),(341,135255098253352),(343,16979533911),(344,1876141),(348,2039848),(350,1139536614638911688),(352,122106193546839783446552605),(354,70126146885093315647807548),(355,571992889958408224),(360,29319845718424221232062489),(361,436899746289295377),(362,123709756711065),(363,1148543813423792321),(364,134152969289885),(370,7121222423158889529484),(371,8559861260686060953655),(374,3173222829532087787526),(376,140204712845525),(379,544985588530061384),(383,74357719601438144193814553),(385,12483698728),(386,69826370822199),(388,623995532539951399431013286044),(393,117110606282916),(394,9408911450314413629510),(396,1139534415682797773),(397,1044959372793798791),(398,8559861255186825011225),(399,140203302379559),(409,9408884434757050884121),(413,4612154448319676522569),(415,17114808510),(416,572025878663061551),(417,9335097457920578281661),(418,1139536614437593294),(421,499951789333135404),(423,140204444393673),(425,36573732668494825799581704),(427,1044961022799585413),(428,1031442526463271045),(429,314473645721158975884328550444),(430,4095438417333848432646),(435,15638241320),(437,8322211925),(440,1908776),(441,38388006891179600975142974),(443,117659958190103),(446,119989097514885949906165778),(448,779210707002646673),(449,4612122914325856264217),(453,572025876515373116),(455,436896997912944672),(459,125909249589288),(460,391851654649405462),(461,4686036001855554265096),(462,7084238830028674629696),(463,12483698833),(464,990909030104375495),(466,4686022485559046840364),(467,314469716896762211421487816748),(470,76773504597268781186072601),(471,26297235908875983368978457),(472,572025876515356727),(473,3837377671030823395333),(475,309515236324525701424663068676),(476,47834259382294),(477,224306412503116),(478,139653010940109),(483,139105000063169),(484,7637659195779623010437),(485,563017030140936269),(486,68727664648261),(488,4685909891720541560857),(489,1139538264443027620),(490,9335083947121696170024),(492,1139541562978132180),(494,626471412470813048267707555908),(498,123315045737117300424278060),(503,968391031363149959),(504,140204578767056),(506,42208100607864294487784918638227226784),(508,38388006891177951707627582),(512,7896161332229927927872),(514,1071980420131061933),(523,900799096821628960),(524,1148541614333370558),(527,7896161326732369788982),(530,140203102314702),(532,628947897159993720095716720790),(537,684600474036781089),(542,572025877857370141),(544,7859236316688711655569),(548,442408),(549,563017027993190445),(551,74356907868122318575288452),(552,4686035960620243927048),(556,1031444175731146949),(559,120960776315076),(561,134155788198084),(562,327704),(563,1148557008301654229),(565,572025878663061566),(567,1062977070777729188),(570,1044961018638082109),(571,1139538264443338916),(576,1031448024223228109),(581,9408839394920943370390),(584,1842040971433844782),(586,1148541614735728785),(588,140203303641303),(590,70126147164337935236169813),(594,977398225181523992),(595,123709488275657),(596,1013427027905683609),(597,105562780213273),(598,9335065932723656401095),(601,1148557008100319445),(606,1499200),(611,139103590424740),(613,4464566976134219612168),(615,121508518387858),(616,1013422626838913157),(619,35738289020960),(620,134155787411525),(624,117112150016204),(627,37782363308667531545640989),(632,139103322087612),(637,563003284903239712),(639,109959283810345),(658,1148541614803247264),(660,1148553160077942950),(661,4021840609816753848364),(663,2287643987311497232388),(668,117106310848599),(670,3542202753600629358668),(680,31435170547653219069345798),(687,17114636454),(699,972895731106128007),(709,4706083596715148973401333604860080),(710,5756068766866458976280),(713,30226244885681618611650564),(714,85768417058849),(715,454917443333464069),(716,139103322153046),(727,328785314934104086),(732,292764215503224854),(733,1026939476592099475),(738,328778717394550801),(758,68726255427661),(771,572025876515348512),(774,1819489987478298665),(786,123709353992393),(798,9076798001594171441305),(817,1098998720098902173),(818,123709286195287),(828,123709421158521),(843,9371959417022582866041),(848,69825095983126),(852,1067422939064475677),(856,3579060193706555678737),(861,1071980419325501549),(868,623993719446414914264226988207),(871,123709488275616),(873,9372080965826292457557),(878,119860794851527),(883,140203706269886),(884,13893181606),(890,1031445275377049796),(891,16980295892),(896,1139533865389334624),(899,17593863946245),(901,562985690569449504),(902,140204511576254),(903,16980418724),(904,103912372674652),(906,1139536613296578748),(912,3350805),(915,19647073895251010994249734),(917,3320765255823988736044),(919,1148543813423841480),(920,16040542380),(921,105565935550637),(922,100061396803607),(923,1581096),(924,17114636423),(925,15053106167432971141196),(929,8302034752147167641757),(939,436900846203306001),(940,468414498118631429),(942,38386715538020300755558444),(943,797206957395509303),(944,217707194990636),(945,55011880739619910873260086),(947,224854020571180),(948,105559626096665),(950,130857253396681),(951,4685765758937326624785),(963,8559861255187026337817),(975,123709488275613),(980,3252551),(984,222657145061452),(985,14757823148216879308818),(986,217709342736460),(989,26374602851),(993,50583642480708),(999,702645111263600673),(1000,1004350549820629014),(1002,4685909891719199383577),(1008,563017030409134125),(1009,1148553159809441964),(1012,3285359),(1023,1026930674324283433),(1030,140202833862860),(1031,436891499951816733),(1037,130300651741276),(1038,1499160),(1040,222656809082886),(1042,117112082825309),(1043,120960574963908),(1064,67625804152854),(1082,436884902009708561),(1131,69827377741886),(1134,69825297276990),(1135,9371513496330056687701),(1137,140203706269907),(1139,8117549265122436989068),(1140,67624126308374),(1141,4685756755037546446876),(1145,4295295000),(1147,977347095474798616),(1148,572010485164662857),(1149,40878264097695863098152565068404097049),(1150,1013428677710028960),(1152,328793011515498503),(1155,977365238222061640),(1157,442392),(1159,120960776315090),(1160,8006706667240404090934),(1165,563003285440143392),(1166,139103590645948),(1171,120960709206169),(1176,121510330744989),(1177,10268098600),(1180,972894631259349149),(1182,999917878962176150),(1184,9297843613625530097688),(1186,69825498669118),(1191,999917878961684612),(1193,8117549265122436939909),(1195,8043753310768690962589),(1197,631424986976031819071848169606),(1198,69827377725500),(1199,136903425425432),(1200,571992890495336480),(1201,571992890495352870),(1205,499949041896489006),(1213,468429892288651341),(1222,972895730301067411),(1226,8412616123095850721344),(1232,864776896066879513),(1235,8412616117598292582454),(1239,140204578291884),(1243,83015275585544),(1244,454914145604223049),(1245,69827377856604),(1248,218254266122244),(1251,869298093920936096),(1260,3837251556495415623705),(1263,563003286044188704),(1273,499942443484299308),(1274,563003286043729945),(1277,589327770019236242009468158039),(1279,122602056810528),(1286,4649007398023202455628),(1288,1108016365384032295),(1293,1148553160077918374),(1294,17114808542),(1295,16040804556),(1296,125908511408294),(1298,117659959222405),(1301,9335151509363249086587),(1306,139103322169557),(1310,69827377872958),(1311,9297978754048064987190),(1314,118761551708356),(1317,125357748330601),(1320,1148541614803321039),(1322,73752887684684622807498884),(1323,7047444454062500708488),(1327,1787959290313760772),(1329,563007134804648013),(1331,134156258156740),(1334,139103590383803),(1335,563003284902903825),(1337,572025878461554743),(1339,279253416822448153),(1340,609133602681357536392912240786),(1342,15089819488501457166344),(1343,563003286044024861),(1347,34088551653395),(1348,53332421550148),(1349,1581110),(1350,572010485097168925),(1351,572010485097603104),(1359,4575067281746162974748),(1360,378317763069919236),(1365,9408812373322977894601),(1366,139103053717710),(1368,69822679752751),(1370,3726625152843020312601),(1372,8707800048278948495422),(1376,122060220833993),(1378,2361457992901016780828),(1385,564567156693471051244406833309),(1387,1824027674583752780),(1388,1783495277937418316),(1389,436900846203641888),(1390,572024229395554366),(1392,68725651234845),(1404,3542180230654153293840),(1408,3320778767723590647824),(1410,436895898267099168),(1412,69825297129531),(1414,279253416017141785),(1420,574473094970082798742581878982),(1421,69827377872990),(1425,9408974512256620175567),(1426,1480737233094692327419541605974025),(1431,14631403599),(1433,563007134804615245),(1435,572024229395554336),(1436,1148554810553467081),(1438,3837359659931050475552),(1444,1837521980522930254),(1446,1148547662922514608),(1453,123709890928846),(1456,436900845800595473),(1464,139105000005852),(1466,17114341553),(1473,9076770979996407218326),(1481,563003285842878496),(1482,563000535318634528),(1487,1013431976714756297),(1493,140202833731774),(1497,8560302678879076163717),(1500,9076770979996205965462),(1502,1098997070630109389),(1503,436884902143926289),(1516,4686035998007800373303),(1519,292768064666312729),(1522,9408852908468806017232),(1529,571992890495352854),(1531,118210990121107),(1532,7563957791726800871560),(1533,139103590686877),(1536,8560262142083846447240),(1537,436884902144081949),(1544,2140065532221906542598),(1553,139100905013276),(1561,391858251249369095),(1563,562985691710201881),(1567,572025879535558743),(1574,1013427027637182621),(1576,4685909894469454929945),(1580,1139538264174731440),(1582,1013431976445812881),(1584,120960709206212),(1586,15101280465),(1591,47833453633555),(1593,121332028120386467543837097988),(1594,33539064520742),(1596,139103322218702),(1597,1013431976714739913),(1602,563017029335531597),(1605,423386197419933721),(1607,9408857399971791863974),(1608,391843406030233604),(1616,38386900045993434027507756),(1617,4464566973385440542788),(1623,123705863905296),(1625,29017651170518961356374044),(1627,1783478785128718412),(1628,201218077605937),(1632,1108016365787955335),(1633,3320765255824928464902),(1646,436884902143983641),(1649,25993934493259411985842180),(1651,68726725238869),(1653,69827377856572),(1656,563005484866117705),(1659,3837359658831538552840),(1669,17114636486),(1674,1581080),(1686,52232909922372),(1703,68726725025851),(1713,572024230267854903),(1724,140201223045286),(1735,524312),(1738,14610114074992253001772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751003 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x16f4418836504f5 0x12c4d782110116 0x844498995006e 0x287437385cb0ca6) (w 0x87430984990146 0x152433e8039000a 0x4c003801b10ca 0x14cc3ab400590c6)) (q (w 0x1d840f8806d0f62 0x29bc16182f9038e 0x1c2c1148875177e 0x26dc2454013829a) (w 0x2c9200dc3650722 0x13cc014402180be 0x12014c2cb14fe 0x6fa01bc86d0966))) (q (q (w 0x1d6201cc17d06ce 0x40409581fb0036 0x14223867d08aa 0xa60a280288097) (w 0x1c3406e82ab135d 0x195c38640558c26 0x5dc39982eb0626 0xb6405d817a80c3)) (q (w 0x12140fa8385039e 0x135c54380cf18e6 0x154179819f065e 0x1433984470cfa) (w 0x12c02d805f00c2 0x3ac01489011086 0x2174232885f10c2 0xa44259821510da)))) (q (q (q (w 0x15643380051582 0x1614158819301c5 0x19cc525805b8abe 0x2b0433e8005088e) (w 0x117a02ac00500aa 0xa8402a405f89b6 0x1541b8849880ab 0x9ec061859280ab)) (q (w 0x3f400d80d10096 0x19f447d85af19ee 0x18c002844708aa 0x15423480310b0e) (w 0xdfc498884280c3 0x18f4493885f0052 0x20ac01b80050cfa 0x1c843d140659a2a))) (q (q (w 0x6c00081f7019a 0x23ec2d7804b0156 0x220c21980018052 0x1422384550cfa) (w 0xc42c3806301ee 0x6e02a85c708d2 0x171c00d876900c1 0x20c40b401b80aa)) (q (w 0x18409f81491086 0x6042fc81f310ba 0xc400d87e305be 0x19f423485c700ca) (w 0x6e430803700aa 0x115433e80110001 0x18c2e38005088e 0x15423480310b0e))))) (q (q (q (q (w 0x6c032827d10be 0x218400280371582 0x643380051582 0x11845de85030129) (w 0x424384470ce6 0x116437a4001800a 0x111c2468bbc8037 0xdc45a640378ce6)) (q (w 0x103411e8c6107be 0x158c2b2841709b6 0x1524296885f01d6 0x15341e180370712) (w 0x219c00280010a9e 0x12e39b80010a92 0xf0c00280371055 0xde000854f0a9a))) (q (q (w 0x147401d895300f5 0x210c217823f010a 0x4e409f8769102e 0xc201dc0f70786) (w 0xec2b184db0036 0x14234803716c2 0x42a6854f0a5a 0x1524433804b0712)) (q (w 0x165442f403b8002 0x15601d88608097 0x1224296805f0ac5 0x153c2a683c3069a) (w 0x15602a80050002 0x218442184891271 0x153c2a683c3027e 0x4002803700aa)))) (q (q (q (w 0x42a488670076 0x43201bc86f0003 0x20aa01dc6070512 0x7f44f940559266) (w 0x2aac054895680bf 0x168a030c4470912 0xf141e1406586ce 0xc6401f81a2810f)) (q (w 0x10b408d83c28117 0x227a04acbe514a2 0x225404cc89909d6 0x2a64a08834813f) (w 0x20d2057c6d31171 0x3447340b58b1a 0x2ee25682a4801b 0x192049c6150125))) (q (q (w 0x2c6a032c5850cde 0x203462e40c392d6 0x3260b1849f11fa 0x32e5b8865308ed) (w 0x3364578041119d 0x3465d5861902e5 0x2e0a06ec273112d 0xcdc321827b06ca)) (q (w 0x386223845f08c2 0x2302071c213116d 0x3403d40dd81ba 0x2192006c08509a2) (w 0x4448407b806e 0x446040859112 0xd9451040f991aa 0xcdc0d8827b030e)))))) (q (q (q (q (q (w 0x17d43878a6702d6 0x3ee03185c70cd2 0x4264508001112d 0x22a085c36707a5) (w 0x223a045c4870a22 0x44c44f410d81da 0x48e3d986408227 0x2a3456b8adb0f61)) (q (w 0x3a094c145101e 0x170401a412b8636 0xd6347852b1942 0x302099c2530689) (w 0x172c2118bab01a2 0x37445d40d18e5e 0x4d600281e081bb 0x35e44980d7114d))) (q (q (w 0x374003805101c5 0x445740dd8e02 0x442740e3914a 0x1445c414d90b2) (w 0x546277873a829f 0x162a0aac23b0c61 0x129c432416386f2 0x5ce002886e82db)) (q (w 0x2872052c36b0149 0xafc3af417587e2 0x328a0bbc4f118b2 0x5d20bdc1a503d2) (w 0x5d621284230a96 0x6461b3818d90de 0x64e24684471279 0xd8a0d0c2af10d9)))) (q (q (q (w 0xef420382750eda 0x3a41f7894f0852 0xde434084970012 0x3a629c88648013) (w 0x14a20d1cbd910bd 0x69643788610cf6 0x171c430807110d1 0x249c2848132834f)) (q (w 0xdfc227413390da 0x21aa0d4c6810aee 0x4cc07441ab852a 0x7740e741338356) (w 0x94c155839708b2 0x19c434085850562 0x5fc138805a835b 0x16e39c867b0ce2))) (q (q (w 0x219201ec13d0079 0x6d64368051035a 0x6d407d81331055 0x21ac074886d01fe) (w 0x5f41b380ca81d3 0x3ee16d8a6c8197 0x1162074c03301d1 0x15dc00780b70352)) (q (w 0xd6414c848d088e 0x2f6407440b790ca 0x137c079896a8267 0xc041e5829709b6) (w 0x171c08c846b1636 0x14d4099889d073a 0x1a3c22a86710b0e 0x5ac18940f381d2))))) (q (q (q (q (w 0x6244b181af0486 0xafc161805f13e6 0x1a3c51e838b0896 0x161c0d3805f85f6) (w 0x120416a83c307d2 0x3cc43380e9093e 0x119405b885f10d6 0x54205bcd151056)) (q (w 0x17ac35b86b50922 0x1a3404e81f50c5a 0xfa41fe895b033a 0x1ce4060867b0c26) (w 0xac43978d0b0abe 0x1c412f886f0b96 0x3ce074807b08d2 0xafc412859f0625))) (q (q (w 0x18b42f586b70d6a 0xc5403f868d013a 0xd9420183fd12b6 0x1ce4060867b0c26) (w 0xac42e5872f1a16 0xa3412f80f31142 0x3a403d846900e2 0x21ba03fc0b70522)) (q (w 0x11a4038809d81a2 0xe64508826e80e3 0x1fc03888668183 0x1c614880b700f6) (w 0x21aa03fc183050d 0x225a038c82b00e2 0x6b445d818f0e6e 0xec66e40b780e2)))) (q (q (q (w 0xbec0a5844b15ba 0x2dc03d403b8d1e 0x3a41358866816f 0x14c05887b481a3) (w 0x13ec1c781010e0e 0x14e06c806d0296 0x344029805b1141 0x2dc07f873701d2)) (q (w 0x16c465405380e2 0x2dc03880d100a6 0x9a4121831280a7 0xafc16189f30402) (w 0xbec225817d0716 0x29cc3478d6307ee 0x1cdc42f80e900f6 0x9141b4835c80b7))) (q (q (w 0x2fcc1cc844b04de 0x36434782fb1ac6 0x1b607480ff0322 0x1161818045039d) (w 0x3c022824d0625 0xbcc67582bf044a 0x5fc0bc831d0bd6 0xd9c0be80e900ca)) (q (w 0x1140ba88a0808b 0x16c1b3873700da 0x116435805300e2 0xb1c303835b14e5) (w 0x157c43740538d1e 0x18c08080db030e 0x1c2c02980e30b8e 0x16e07485870082))))))) (q (q (q (q (q (q (w 0xc9c4f9818913b1 0x358c1cd844b0586 0x1ec34782fb0762 0x10443085c700c6) (w 0x1c4022805b01d2 0x31bc1dc836c80b7 0x3643d489c10886 0x1c2c031876100cb)) (q (w 0x16e408387070416 0x1b607480d90202 0x232c33d861302e1 0x1e1c0c680b18b96) (w 0x16c036814b0b96 0x48a02dc04500e2 0x18443fd87e90f76 0x1a3c1cd8a3d11ae))) (q (q (w 0x624133826500f6 0x161c08080ab01b6 0x18c2e380e908aa 0x4440cc406d81fe) (w 0x24c400d813103ba 0x1fc158867105c2 0x1a0412985850b96 0x219409c885f1086)) (q (w 0x219436788668037 0x1b409c801b027e 0x6e02d804500e2 0x81a036c0d908a1) (w 0xc0414b8cb3079a 0x1a3c22a85cb063a 0xe6c036826b01d2 0x1a8407f85c700c6)))) (q (q (q (w 0x16c02280e901b2 0x224a03fc0710036 0x161c02080cd05ae 0x19ec437404188d2) (w 0x43c3318a1f05fe 0x2de2e585850ce2 0x2dc42482d710b1 0x155c09f84b508d2)) (q (w 0x4041c4846901ee 0x16c03f804100c6 0x1c400d80d9008a 0x11a404e80b0816f) (w 0x11405b80410712 0x1fc038801b00b6 0x137c4b5401b90d6 0xf2c2b1838f0682))) (q (q (w 0x1063478535187e 0x32da00dc01b10b9 0x27d409f80bd101e 0x6e128801a808b) (w 0x6a02dc513121d 0x1f3c196401b8066 0x17d423782bf05de 0x1fe23a89ba80e3)) (q (w 0x21b4054809d858a 0x1442082fb00e2 0xa4441e882f106a 0x1c61b3817d0036) (w 0x2fdc1ab8009001d 0x262ab85df0b0a 0x14c033855b1035 0x29cc6b1844b0c16))))) (q (q (q (q (w 0x3e00d868f05f6 0xf0c12b824f0d69 0x299c23185a70bd6 0x53416981270376) (w 0x3c45c80e3015e 0x161434082530b96 0x21b401485570ce2 0x10fc017400f8036)) (q (w 0x164642833900a7 0x814164853100de 0x257447c868f0b8e 0x3c404288850432) (w 0x161c014800f110e 0x24435886d0036 0x28ac6b1400f80e2 0xf64387860b04b6))) (q (q (w 0x6c2fa8671057a 0x21ac004885d00f6 0x14435400f801e 0x2194007801b00b3) (w 0x1fc119400f9056 0x424146884080ff 0x6c00280088163 0x76402940099056)) (q (w 0x246c19c8413190a 0x26ec05f853100de 0x14e2e3820511f2 0x161c44a8893013e) (w 0x6c436868f0aae 0x2a40298832813f 0x1a3c04f828d106a 0x14e00d858710da)))) (q (q (q (w 0x14c08e82591061 0x6c00280b10012 0xa3444b400991e6 0x260078009106e) (w 0x14e41e828d1139 0xb9a004c00f0012 0xbdc021400f8b96 0x3c421d868f0b8e)) (q (w 0x221c08680ed083e 0x11a400d8587001e 0xee411681c6801f 0x21441648c3311d2) (w 0x1ad435e81251922 0xcdc53385eb003a 0xc014845b0b8e 0x224446f886d0876))) (q (q (w 0x1c400781351172 0x6c00284690ce2 0x2f64052400f8012 0x3e007886a803b) (w 0x19c422d84d91375 0x10ec00288a10087 0x155c44a809906d6 0x6c234828d0172)) (q (w 0x13ac21d804280e3 0x20d40028841014a 0x3c00480710036 0x218a004c00f00a6) (w 0x29f45a4400f8036 0xe4206804d0ace 0x2cdc30581870c62 0x2a7c151830518ea)))))) (q (q (q (q (q (w 0x2ac40ea80c50076 0xbec4b0832d043a 0xe600783670296 0x5f42fa82ef08dd) (w 0x2b41db403b86ce 0xf9450680c71512 0x277c48d8b9507da 0xec46a80af0706)) (q (w 0x3c01c80c5029a 0x52c00d80050b0e 0x59401d80f08073 0xec0c540438036) (w 0x214021809d111e 0x3dc00d8039110e 0xe61b3817d0012 0x10e00287d51171))) (q (q (w 0x9c16883d1015d 0x221a013c0050086 0x9e0028027075a 0xa8c1828b371971) (w 0xbec4b0832d0c1a 0x208403d88030296 0xe40a5800f01fa 0x2174004801b004e)) (q (w 0x1dc402b8a7c804f 0x2b6456b8b491382 0x2a7c151813b166e 0xe60ea84eb09d2) (w 0x25c41087710455 0x75406a80390ace 0xcb454380c51562 0xbec4b08a8f033e)))) (q (q (q (w 0x14c403e40398296 0x10e59b85630ace 0x21b4263803b1091 0x9c00784eb09da) (w 0x1a3c03f404d82fa 0x131c01d89a080a7 0xd9c026805310da 0x24013800f02fa)) (q (w 0x564611891c8077 0x9c00784db09da 0x321431f8a76809b 0x10c4a28add00de) (w 0x8cc05f89bb11d6 0x161c062886d0d1e 0x10e0268009001e 0xeea013c02710bd))) (q (q (w 0x18bc03a861d010e 0x159c07e8b37081a 0x1b7423d4053951e 0x1bdc40b852d085e) (w 0xcd417986d91572 0x192c17181390292 0xf1c34f868d0caa 0x73c346869f00a6)) (q (w 0x1c5407d83c7096e 0x131c17182310302 0x13402185f5004e 0x3c07b85570076) (w 0x5ca004c01b0012 0x21ac42e80090036 0x9e43380098066 0xee0ee81f5039d))))) (q (q (q (q (w 0x6c158873100cd 0xdac2fa886501f6 0xb241a5404390da 0xe2c46b8a3d0586) (w 0x1340fa819c809b 0x28f430585b51982 0xbec2c285cb0d02 0x1ec00780430522)) (q (w 0x217c013800f000e 0x3c0038865051a 0x1caa029c1ab004e 0x353c1e184f50076) (w 0x17dc1fb89bb19ce 0x19c2258a730bd6 0x19c417d8a3d0c16 0x1a3c15885850036))) (q (q (w 0x67201dc68104a6 0x15e2da8cc1138e 0x73c29681dd0e85 0x15c30586171636) (w 0x15e340816105c2 0x182c1e283a71479 0x60c533806706be 0x26ec24e80bf0bd6)) (q (w 0x15c41480b515c2 0x94c01d883111e6 0x210441b868f002e 0x172c41e8175000e) (w 0x14c01985850562 0x6c33885870086 0x2b1201dc027001e 0x6c40fa8c7503b6)))) (q (q (q (w 0x17ac0c3819d19d6 0x6c0338cc10b6a 0x10e34085cb0b0a 0x32c63c842307a9) (w 0x42c1a18c7880a7 0x2fec43640578196 0x10c402b886c80df 0x1b6202bc36702fa)) (q (w 0x9a038c6950976 0xafc5ef406f80de 0x5f4456884b0216 0xf601e885680eb) (w 0xbec037805700ea 0x234401d846901f2 0x14e013819500a6 0x6c43183730139))) (q (q (w 0x14c02bc2fb0012 0x14e234817d06ce 0x654029803710d5 0x65414e4037804e) (w 0x9c01b80f70642 0x6c37b40378076 0x5f41b3805680a7 0x21b44318007053a)) (q (w 0x1a1c002869700a6 0xc8401380f70036 0xcc43580370076 0x1439b885e800b) (w 0x21b400c885e806f 0x13e400f857e8033 0x31414b405389b6 0x15e247843100a6)))))))) (q (q (q (q (q (q (q (w 0x9a00bc017004d 0x10a037c0050032 0x10e00d80670d52 0xf1423180ef0a79) (w 0x2c6c0e781dd0786 0x10e021860b0c2e 0x10a033c01710c1 0x161423480090ce2)) (q (w 0xe6c34082530562 0x1bc007806700c6 0x13fc01d8005006e 0x11a403d8037002e) (w 0x16013819510d6 0x140f3801b0cf1 0x14f40614005804e 0x2172004c4f509c6))) (q (q (w 0x35c4564005800a 0x225414788b4801f 0x6e0a788b4802f 0x4b2002c2510009) (w 0x40c16c81150e22 0x2ee40738249004a 0x1a042bb81a906fe 0x147c331893110da)) (q (w 0x123414c84470ce6 0x18f2013c92709b6 0x136c340837f13fe 0xde4938aad0096) (w 0x14434816f10b9 0x64c067885f0077 0xdc43683090992 0x19cc493848d004e)))) (q (q (q (w 0x219c432882b088e 0xde2ea804e804f 0x2172013c02710c5 0x217c0028031031e) (w 0xcba013c867004e 0x5140948c030582 0x3540e9404385f6 0xcb455881d5005a)) (q (w 0xa82016c2fb12c2 0x14025c81d0062 0x210a013c867004e 0x13e15f82ef054e) (w 0xb1c54f896b0609 0xcb426b8b05167a 0xf7436c406785f6 0x1be33684db0ab6))) (q (q (w 0x10fc46e855d005d 0x13c033806f1372 0x21a419e82fb10da 0x98c4dc402f800a) (w 0xcec34784eb0fc2 0xdc4308043005e 0x25142328bbf102e 0x20ac434885d05f6)) (q (w 0xa42017c027000a 0x1441588690b86 0x17b41fc402f805e 0xbc433403799e2) (w 0xc401c885c805f 0xd4c1764039800a 0x240455880210996 0xbec543896109ae))))) (q (q (q (q (w 0xe44334021867a 0x217c4358027005e 0xbe0028868804f 0x219c002804b004d) (w 0xe639b802790ca 0x9e01380311a29 0xe2021c0311055 0x9e4338005004e)) (q (w 0x16243c181e5059d 0x14bc25f8d2d14be 0x2fc47588d707f2 0x1a3c4ae80c70d6a) (w 0xae401340398bda 0x1414a80428097 0x20ca013c0270096 0x9c4334043852a))) (q (q (w 0x23cc00e883c804f 0x9a00ec0270522 0x1f54089404b8346 0x2272027c36b08d2) (w 0x9ac02740678faa 0x76013801d00ce 0x234086404f80aa 0x13c00e886b08d2)) (q (w 0x137c580401d804e 0x31442b280410512 0x14d40a583cb166e 0x13c42f868f004e) (w 0x21b200ec2b9003a 0x218c020c0270136 0xe92027c02706d6 0x1f843318939165e)))) (q (q (q (w 0x14d4446882f1222 0x2f6433984550d1e 0x50a02ac0050712 0x1a3c1e583410e16) (w 0x15444240678a6a 0x33ac3f080350ec6 0x19c0088323111a 0xd0446b8b090796)) (q (w 0x1a3c013853517b2 0x13a01ac86b000a 0xa04441404b8096 0x7401a88310096) (w 0x19c0134035809e 0xd442f814b0097 0x107a01ac04f003a 0x12c008888d0b86))) (q (q (w 0x14013846917b2 0x170c200404b90d6 0x12c002889b113a 0x9c234804f006a) (w 0x345400ec033003a 0x2a2c020802704d6 0x68445a4035803a 0xd601a802706d6)) (q (w 0xd468a826b1515 0x74147801d004e 0x8e0118184803b 0xdb200ec01d10cd) (w 0x31bc08083b900c6 0x9e10580d30886 0x36407e870700c9 0x1060bb83c2806b)))))) (q (q (q (q (q (w 0x10c40cd80bb173d 0x12e002808b091e 0xcba016c13d0059 0xbec5588201161a) (w 0x210a027c68f1ac6 0x15fa02ac8650f3e 0xf0c21684f102ae 0x124c01f809318f2)) (q (w 0x21b441582fb003a 0xa0442e403f90ca 0xfe01f890a80cb 0x258c00a802b19c5) (w 0x87c0c481b3035e 0xfc17d804d02de 0xa44032802f0b86 0x6ac41540159056))) (q (q (w 0x5608e80150057 0xfe218819b02a9 0x1422385bb14f1 0x5600a882a80cb) (w 0x21b2025c04b10d9 0x12c2a385430082 0x215a020c01d0336 0x743cf8599005a)) (q (w 0x1e40a3404b802a 0x210c43082ef0042 0x104016886310da 0x7400a802f0096) (w 0xde40bb8b188043 0x10c424784a70baa 0xb64368005003a 0x1e7c51a803d1159)))) (q (q (q (w 0x1c43e1403d803a 0xcf41a9897b15f2 0x1dbc4308063156a 0x170c016803d10c6) (w 0x5400e85570042 0x132010c2fb005e 0x8417d8015009e 0x84046885c8043)) (q (w 0x22400e402d802a 0x33c40bd875c807b 0x155c44289a7006e 0x17b434787e1003a) (w 0x5ec3954041800a 0xdc19e8cf105fa 0x1f8400e855710c2 0x4430385ed0d1e))) (q (q (w 0x8422440418082 0x263432c812a8097 0x17545d983790552 0x13600e885d091e) (w 0x2574059860709cd 0xe6c4218a3f027a 0x221444380630f3e 0x382027c6ab003a)) (q (w 0x4044ae80cf09b6 0x121c02a80630596 0x4400e886310c2 0xbc34787e1009e) (w 0x12c0268041002a 0xb60168021005e 0xb452580210099 0x7400c8021800a))))) (q (q (q (q (w 0x8ec0ae89ba805b 0x217c00e855700a6 0x74218848f0336 0x14c06280388083) (w 0x10c4247855710be 0xb401e8041003a 0xf60178021002a 0x1b3c340828514f1)) (q (w 0x19cc22384870b76 0x7412f80f710c6 0x10600a803d000a 0x5ec004843d052d) (w 0x218401b833d0602 0xde017801d0aae 0x240f48ab510c1 0xe427183f90602))) (q (q (w 0x54531801d0aae 0xb40208037005e 0x1040628021007a 0x2245254009802a) (w 0x58a016c005003a 0x123c218885f0476 0x142df8557001e 0x28f41808056801f)) (q (w 0x155c42f803f0c16 0x11540078861003a 0x242e085c3005a 0x8400a802f003a) (w 0x2a2c010885e8013 0x260f388650012 0xea006c15f0019 0x217c0d080090e6a)))) (q (q (q (w 0x3640b7400f8012 0x3a00ac02f0012 0x8623282a10e6e 0x11a42ab80dd10d9) (w 0x86010886a805b 0x7443680510cc9 0x14ec02f40378012 0x2401785c314e6)) (q (w 0x8401b881d10ba 0x2400e800710c6 0x30441be85508073 0x1d9c3b087af004e) (w 0x170c105801d000e 0x154201dc009005e 0x1d9c60887af004e 0x181c01d40278416))) (q (q (w 0x1a3c3f08011058e 0xc840078015005e 0x5601080370072 0x54004802d0039) (w 0xde00a8d8e805b 0x54c18981eb0309 0x4dc569865d0073 0x7c28982e1189a)) (q (w 0x1433985571086 0x126c2ea83f4803f 0x205c430843702ce 0x7c036805d00c6) (w 0x7435584690da2 0x24007885d000a 0xe409b400f897a 0x218a00fc0050ce6))))))) (q (q (q (q (q (q (w 0x540168037001e 0x84004801d000e 0x197400f400790d6 0xb84626851315a6) (w 0x972004c00502c2 0x1a007c0050046 0xbc446940078066 0x1c03d800710ca)) (q (w 0x1ea00ac86d0136 0x2944270401d800e 0x126c289805b0c4a 0x8e003886e8043) (w 0xe82001c00300f5 0xb66bc86e91262 0x35e201bc00110c9 0x322c239818706ca))) (q (q (w 0xe606c83330a5a 0x14b4645831f08e5 0x8c06c83710666 0x21ac42e8465003a) (w 0x10a01dc2b90542 0x544368675011e 0x257c00d40158046 0x184455401b800e)) (q (w 0x824364403d8002 0x1ba41ba806b033a 0xf0c21086190baa 0x128c01fc6631272) (w 0xf43558673114a 0xea01ec03b000a 0x3002020c85f0026 0xf0c21080730baa)))) (q (q (q (w 0x128c49c86730cc6 0xec2e1804110c2 0x23dc01f88aa8083 0x1aac339803d0082) (w 0xec002801b005e 0xa4421402f9056 0x54017886710be 0x345443380230036)) (q (w 0x2ce4021401590ba 0x19cc00a868711ee 0x20ac14080230036 0x18bc106840a802b) (w 0x1ccc52286090746 0x2eac30c8b2311c6 0x152c218828d0192 0xec16a84a90786))) (q (q (w 0x21841408467000a 0x8c00a8557120e 0xec626829c802b 0x6c00a882a805f) (w 0xc42ea8038802b 0x5442e80050076 0x21aa01cc8670046 0xb201ec023069e)) (q (w 0xb600381a50cb2 0x170c01681870aa1 0x45c0a5820b10d2 0x5401880d30046) (w 0x159a016c0050076 0x170c66184ef1666 0x31bc1dc88690076 0x2e4c3838aa10886))))) (q (q (q (q (w 0x52c105808d005a 0x1408b80150062 0x23400a402d8076 0xb4421403f8072) (w 0x217c01c803f0052 0xf4433803904fa 0x1c9c42b402d90c2 0x365201cc03b111e)) (q (w 0x211c1d78107006a 0x87405140358076 0xe438580350536 0x4e40b680510416) (w 0xd3c07b802f04c2 0x541a7886b0076 0x205a017c02d0046 0x40402e885f02ce))) (q (q (w 0x129c130813906ee 0x8c00a802f0076 0x7b40f7402f805a 0x2d6c11c86190c5e) (w 0x18944068c7b00ee 0x5a4218824b0ce6 0x5407b82610042 0xc840168023005e)) (q (w 0x218c430802f097a 0xb6432c8c8e802b 0x61452a80470092 0x1a451280f50702) (w 0xec00286730b76 0x94097870c8043 0x138441386a306c2 0x9600289310786)))) (q (q (q (w 0x28405380830121 0xe7c5fc8025084e 0x24c42708826805b 0x2040538361084e) (w 0xb418b8a57042e 0xb641cf810517f2 0xf22017c0050ce6 0x61438680250812)) (q (w 0x96c0e586a50882 0x96002803b005a 0x61415a800b099d 0x96c399800f003e) (w 0xec339802504ae 0x840178105000a 0x210c0098127102e 0x1ffc00083211056))) (q (q (w 0x14443680290712 0x1401d8867006e 0xac011801510ba 0x3ac2d7400b903a) (w 0x401d80f706ee 0x2c00a802303ce 0x16041b28a1a801f 0x15442cb83b3030e)) (q (w 0xc410588691542 0x2ac1c487ff0cfe 0x4400a80630202 0x23401480050076) (w 0x2c007802310ce 0x4e141886a8017 0x363c005c00f0016 0x8dc04182e4801f)))))) (q (q (q (q (w 0x4e44218b7505c2 0x1ac42d78045102e 0x217c42e837710da 0x12d42dd803b0002) (w 0x14407b80010d0e 0x219443380050712 0x5400781e70002 0x2c25e800b0046)) (q (w 0x9041e1400190c6 0x129404a850f0a06 0x32ba005c01d10ca 0xec0ad88430282) (w 0xb5424f8c65036e 0x2c028886d1056 0x4011801b0056 0xe7c0de81b28017))) (q (q (w 0x65c0e78405043a 0x1a9429689fb030e 0xcfc37383c30ca6 0x2eac12586130236) (w 0xbcc060400f8076 0x19ec50e86e70ca6 0x2c6c7401b8c26 0x3600683c28017)) (q (w 0x144c24a84370a4a 0x4e407b80e5028e 0x18c06c81010076 0x7442e803b0712) (w 0x152433e8064803f 0x7c0f34021890e 0x8c005801510c6 0x87c013401f8002)))) (q (q (q (w 0x1c2c61b80df065e 0x74007808d05e6 0x2c07b83890ffe 0x8c008825f002a) (w 0x1401d8001003e 0x32007c01f0026 0x2eac255884916b6 0x46c63280f70832)) (q (w 0x1f4400d400d8076 0x220c00488468023 0xddc00682f30022 0x2601d80f70042) (w 0x6440b86bb0d79 0x48408f885f10ba 0xddc08080090b8a 0xe2407b802100c6))) (q (q (w 0x84432803b0c26 0x5a004c0f70712 0x540118009029e 0x1c007800b0002) (w 0x1154000c00f097a 0x233c2e180028013 0x1401d8001000e 0x2402c800711a6)) (w 0x66 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h26 h28 h44 h51 h58 h59 h64 h79 h92 h120 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u115 := (R (R (R Z3974 u15 15) u51 51) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751003 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1142 21),(R u101 Z1988 101),Z2796⟩,⟨⟨Z284,Z4033,Z284,Z284⟩,(R u92 (R u90 Z1423 90) 92),Z2220,(R u121 (R u115 Z3039 115) 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1571,Z2354,Z3328⟩,⟨(R u90 Z927 90),Z1809,Z2488,Z3599⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3908,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1188,(R u120 Z2043 120),(R u115 Z2850 115)⟩,⟨⟨Z400,Z4078,Z400,Z400⟩,(R u21 Z1452 21),Z2263,(R u121 Z3138 121)⟩,⟨(R u10 Z684 10),Z1606,Z2375,Z3420⟩,⟨Z990,Z1846,Z2588,Z3639⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3939,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1229,(R u57 Z2076 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u10 Z466 10),Z4131,(R u10 Z466 10),(R u10 Z466 10)⟩,Z1503,(R u37 Z2290 37),Z3194⟩,⟨Z791,Z1728,(R Z2408 u15 15),Z3473⟩,⟨(R u21 Z1044 21),(R u101 Z1895 101),Z2661,Z3691⟩⟩,⟨⟨⟨Z160,(R (R Z3969 u15 15) u79 79),Z160,Z160⟩,Z1352,(R Z2166 u74 74),(R u121 Z2973 121)⟩,⟨(R Z534 u15 15),(R u90 Z1538 90),Z2333,(R Z3258 u128 128)⟩,⟨Z819,(R Z1761 u97 97),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3521⟩,⟨(R u21 Z1084 21),(R u101 Z1938 101),(R u120 Z2686 120),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1156 85),(R u101 Z1999 101),(R Z2804 u117 117)⟩,⟨⟨Z293,Z4055,Z293,Z293⟩,(R u92 Z1430 92),Z2251,(R u92 Z3098 92)⟩,⟨Z618,(R Z1578 u15 15),Z2361,Z3372⟩,⟨Z941,Z1818,Z2547,Z3604⟩⟩,⟨⟨⟨Z88,Z3918,Z88,Z88⟩,Z1199,Z2048,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z405,Z4106,Z405,Z405⟩,(R u21 Z1467 21),Z2267,(R Z3155 u117 117)⟩,⟨(R Z695 u142 142),(R (R Z1627 u28 28) u160 160),Z2379,Z3427⟩,⟨Z1001,Z1865,Z2592,Z3645⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3946,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1256 u17 17) u26 26),(R u121 Z2096 121),(R u121 Z2933 121)⟩,⟨⟨(R u10 Z477 10),Z4139,(R u10 Z477 10),(R u10 Z477 10)⟩,Z1515,(R u101 Z2304 101),(R Z3207 u128 128)⟩,⟨Z795,(R Z1735 u33 33),Z2414,Z3491⟩,⟨(R u85 Z1060 85),(R u37 Z1907 37),(R (R Z2670 u51 51) u56 56),Z3697⟩⟩,⟨⟨⟨Z172,(R (R Z3973 u15 15) u79 79),Z172,Z172⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2170,(R u121 Z2977 121)⟩,⟨Z547,Z1542,Z2340,(R Z3262 u128 128)⟩,⟨(R Z824 u79 79),Z1774,Z2462,Z3545⟩,⟨(R u85 Z1106 85),Z1958,(R u120 Z2692 120),Z3774⟩⟩⟩,⟨⟨⟨⟨Z35,Z3872,Z35,Z35⟩,(R u85 Z1166 85),Z2020,(R (R (R Z2829 u51 51) u53 53) u56 56)⟩,⟨⟨Z336,Z4064,Z336,Z336⟩,(R u92 (R u90 Z1434 90) 92),Z2255,(R u57 Z3111 57)⟩,⟨Z651,Z1588,Z2367,Z3382⟩,⟨(R (R Z962 u17 17) u51 51),Z1825,Z2560,Z3610⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3925,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u120 Z1217 120),(R u120 Z2054 120),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4114,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1482 85),Z2272,Z3168⟩,⟨(R Z720 u74 74),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2385,Z3443⟩,⟨(R (R Z1013 u28 28) u148 148),Z1869,(R u115 Z2639 115),Z3661⟩⟩,⟨⟨⟨Z149,Z3952,Z149,Z149⟩,(R u121 Z1274 121),(R u121 Z2109 121),(R u121 Z2938 121)⟩,⟨⟨Z515,Z4165,Z515,Z515⟩,(R Z1523 u26 26),(R u101 Z2313 101),Z3211⟩,⟨(R Z799 u15 15),Z1751,(R Z2430 u79 79),Z3498⟩,⟨Z1076,(R u37 Z1912 37),(R u115 Z2677 115),Z3746⟩⟩,⟨⟨⟨Z182,Z4018,Z182,Z182⟩,(R u92 Z1369 92),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 (R u90 Z2981 90) 121)⟩,⟨(R Z559 u79 79),Z1546,Z2344,Z3319⟩,⟨(R (R Z904 u17 17) u26 26),(R (R Z1791 u33 33) u51 51),Z2474,Z3550⟩,⟨(R u85 Z1112 85),(R u37 Z1969 37),(R (R Z2776 u53 53) u56 56),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3902,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u85 Z1170 85),(R Z2032 u56 56),(R u120 Z2840 120)⟩,⟨⟨(R Z374 u136 136),Z4070,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u92 Z1438 92),Z2259,(R u57 Z3124 57)⟩,⟨(R u10 Z672 10),(R Z1602 u79 79),Z2371,Z3413⟩,⟨(R u115 Z981 115),(R (R Z1842 u44 44) u164 164),(R (R Z2567 u58 58) u178 178),Z3632⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3931,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1224 120),Z2064,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z450 65),Z4123,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1490 85),Z2276,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z777,Z1723,Z2394,Z3469⟩,⟨(R u92 Z1020 92),(R u37 Z1879 37),(R u115 Z2644 115),Z3668⟩⟩,⟨⟨⟨Z155,Z3960,Z155,Z155⟩,(R u90 Z1319 90),(R u10 Z2135 10),(R u121 Z2942 121)⟩,⟨Z522,(R u90 Z1532 90),Z2325,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z814,Z1755,Z2437,Z3505⟩,⟨(R u21 Z1080 21),(R u101 Z1933 101),(R u115 Z2681 115),Z3753⟩⟩,⟨⟨⟨Z188,Z4024,Z188,Z188⟩,Z1384,Z2205,(R u121 Z3028 121)⟩,⟨(R u10 Z566 10),Z1558,Z2348,Z3323⟩,⟨Z922,(R u115 Z1799 115),(R Z2484 u128 128),Z3557⟩,⟨(R u21 Z1131 21),(R u37 Z1973 37),(R u120 Z2792 120),Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1143 21),(R u101 Z1995 101),Z2797⟩,⟨⟨Z287,Z4050,Z287,Z287⟩,(R u92 (R u90 Z1424 90) 92),Z2221,(R u121 (R u115 Z3040 115) 121)⟩,⟨(R u92 Z597 92),(R Z1574 u15 15),Z2356,Z3351⟩,⟨(R u90 Z929 90),(R u115 Z1810 115),(R (R (R (R Z2511 u17 17) u33 33) u51 51) u53 53),Z3601⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3909,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1193,(R u120 Z2045 120),(R u115 Z2851 115)⟩,⟨⟨Z401,Z4103,Z401,Z401⟩,(R u21 Z1456 21),Z2264,(R u121 Z3143 121)⟩,⟨(R u10 Z688 10),Z1609,Z2376,Z3422⟩,⟨Z992,Z1847,Z2589,Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3940 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1235,(R u57 Z2080 57),(R u121 Z2930 121)⟩,⟨⟨(R u10 Z470 10),Z4132,(R u10 Z470 10),(R u10 Z470 10)⟩,Z1504,(R u37 Z2291 37),Z3204⟩,⟨Z792,Z1729,Z2409,Z3475⟩,⟨(R u21 Z1046 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2662,Z3692⟩⟩,⟨⟨⟨Z161,(R (R Z3970 u15 15) u79 79),Z161,Z161⟩,Z1353,(R Z2167 u74 74),(R u121 Z2974 121)⟩,⟨(R Z538 u15 15),(R u90 Z1539 90),Z2335,(R Z3259 u128 128)⟩,⟨Z821,(R Z1763 u97 97),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3522⟩,⟨(R u21 Z1085 21),(R u101 Z1939 101),Z2687,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3867,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1157 85),Z2009,Z2806⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4056,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u92 (R u90 Z1431 90) 92),Z2252,(R Z3099 u128 128)⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1579 u15 15),Z2362,Z3375⟩,⟨Z942,Z1819,Z2548,Z3606⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3919 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1205 u56 56),(R u120 Z2049 120),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4111,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R Z1470 u157 157),Z2268,Z3158⟩,⟨Z700,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2381,Z3428⟩,⟨Z1005,Z1866,Z2593,Z3647⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3949,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 (R u90 Z1265 90) 121),(R u121 Z2100 121),(R u121 Z2935 121)⟩,⟨⟨(R (R u10 Z480 10) u26 26),Z4140,(R (R u10 Z480 10) u26 26),(R (R u10 Z480 10) u26 26)⟩,Z1516,(R u101 Z2307 101),(R Z3208 u128 128)⟩,⟨Z796,(R Z1737 u33 33),Z2416,Z3493⟩,⟨(R u85 Z1062 85),(R u37 Z1908 37),(R u120 (R u115 Z2674 115) 120),Z3703⟩⟩,⟨⟨⟨Z176,(R (R Z3978 u15 15) u79 79),Z176,Z176⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2188,(R u121 Z2978 121)⟩,⟨Z548,(R u90 Z1543 90),Z2341,Z3263⟩,⟨Z883,Z1783,Z2465,Z3546⟩,⟨(R u85 Z1108 85),(R u37 Z1959 37),Z2753,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3895,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u85 Z1167 85),Z2022,(R u120 (R u115 Z2837 115) 120)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4067,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u92 (R u90 Z1435 90) 92),Z2256,(R u57 Z3112 57)⟩,⟨(R (R Z665 u69 69) u79 79),Z1592,Z2368,Z3384⟩,⟨(R u115 Z969 115),Z1830,(R (R Z2562 u58 58) u178 178),Z3611⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3928,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u120 Z1218 120),Z2055,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4115,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1484 85),Z2273,Z3178⟩,⟨Z721,(R u92 Z1649 92),Z2387,Z3445⟩,⟨(R (R Z1014 u28 28) u148 148),Z1870,(R u115 Z2641 115),Z3663⟩⟩,⟨⟨⟨Z150,Z3953,Z150,Z150⟩,(R u121 Z1280 121),(R Z2112 u97 97),(R u121 Z2939 121)⟩,⟨⟨Z516,Z4166,Z516,Z516⟩,(R Z1525 u26 26),(R u101 Z2317 101),Z3227⟩,⟨(R Z800 u15 15),Z1752,(R Z2432 u79 79),Z3500⟩,⟨(R u21 Z1077 21),(R u37 Z1913 37),(R u120 (R u115 Z2678 115) 120),Z3747⟩⟩,⟨⟨⟨Z185,Z4019,Z185,Z185⟩,(R u92 Z1372 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 (R u90 Z2982 90) 121)⟩,⟨(R Z560 u79 79),Z1553,Z2345,Z3320⟩,⟨(R Z906 u17 17),Z1796,Z2479,Z3551⟩,⟨Z1128,(R u37 Z1970 37),(R (R Z2777 u53 53) u56 56),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3903,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z1180,(R Z2034 u56 56),(R u120 Z2841 120)⟩,⟨⟨(R Z375 u136 136),Z4071,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u92 Z1440 92),Z2260,(R Z3129 u53 53)⟩,⟨(R u10 Z677 10),(R Z1603 u79 79),Z2372,Z3415⟩,⟨(R u115 Z982 115),(R (R Z1843 u44 44) u164 164),Z2579,Z3633⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3932,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u120 Z1226 120),(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨⟨(R Z455 u74 74),Z4124,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u85 Z1493 85),(R u37 Z2278 37),(R (R Z3183 u58 58) u190 190)⟩,⟨Z788,Z1724,Z2399,Z3470⟩,⟨(R u92 Z1026 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u115 Z2645 115),Z3670⟩⟩,⟨⟨⟨Z156,(R (R Z3963 u15 15) u79 79),Z156,Z156⟩,(R u92 (R u90 Z1325 90) 92),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2943 121)⟩,⟨Z528,(R u90 Z1533 90),Z2329,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z816,Z1757,Z2439,Z3506⟩,⟨(R u21 Z1081 21),(R u101 Z1934 101),(R u115 Z2683 115),Z3754⟩⟩,⟨⟨⟨Z191,Z4025,Z191,Z191⟩,Z1393,Z2217,(R u121 (R u115 Z3036 115) 121)⟩,⟨(R u10 Z567 10),Z1560,Z2349,Z3325⟩,⟨(R u90 Z923 90),Z1800,(R Z2485 u128 128),Z3559⟩,⟨(R u21 Z1132 21),(R Z1983 u167 167),(R u120 Z2793 120),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3825,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1144 21),(R u101 Z1996 101),Z2798⟩,⟨⟨Z288,Z4053,Z288,Z288⟩,(R u92 Z1425 92),Z2222,(R u121 Z3041 121)⟩,⟨(R u92 Z611 92),(R Z1576 u15 15),Z2358,Z3352⟩,⟨(R Z932 u81 81),(R u115 Z1811 115),(R u121 (R u115 Z2516 115) 121),Z3602⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3916,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1194,Z2046,(R u120 Z2888 120)⟩,⟨⟨Z403,Z4104,Z403,Z403⟩,(R u21 Z1458 21),Z2265,(R u121 Z3144 121)⟩,⟨(R u10 Z689 10),Z1614,Z2377,Z3424⟩,⟨Z995,Z1849,Z2590,Z3642⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3943,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1248 57),(R Z2086 u33 33),(R u121 Z2931 121)⟩,⟨⟨(R u10 Z472 10),Z4133,(R u10 Z472 10),(R u10 Z472 10)⟩,Z1510,(R u37 Z2296 37),(R Z3205 u128 128)⟩,⟨Z793,Z1732,Z2411,Z3488⟩,⟨(R u21 Z1050 21),Z1905,Z2663,Z3694⟩⟩,⟨⟨⟨Z163,(R (R Z3971 u15 15) u79 79),Z163,Z163⟩,Z1355,(R Z2168 u74 74),(R u121 Z2975 121)⟩,⟨Z541,Z1540,Z2336,(R Z3260 u128 128)⟩,⟨Z822,Z1765,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3524⟩,⟨(R Z1102 u150 150),(R u101 Z1941 101),Z2689,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1158 85),Z2011,(R (R (R Z2827 u51 51) u53 53) u56 56)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4057,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u92 (R u90 Z1432 90) 92),Z2253,Z3105⟩,⟨(R (R Z644 u5 5) u15 15),Z1583,Z2365,Z3376⟩,⟨Z944,Z1821,Z2551,Z3608⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3922,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1206 u56 56),(R u120 Z2051 120),(R u120 Z2908 120)⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4112,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,(R u85 Z1475 85),Z2269,Z3166⟩,⟨(R Z718 u74 74),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2382,Z3430⟩,⟨(R (R Z1010 u28 28) u148 148),Z1867,(R u115 Z2630 115),Z3649⟩⟩,⟨⟨⟨Z141,Z3950,Z141,Z141⟩,(R u121 (R u90 Z1268 90) 121),(R u121 Z2102 121),(R u121 Z2936 121)⟩,⟨⟨(R (R u10 Z484 10) u26 26),Z4146,(R (R u10 Z484 10) u26 26),(R (R u10 Z484 10) u26 26)⟩,Z1520,(R u101 Z2310 101),Z3209⟩,⟨Z797,Z1749,Z2420,Z3495⟩,⟨(R u85 Z1066 85),(R u37 Z1910 37),(R u115 Z2675 115),Z3742⟩⟩,⟨⟨⟨Z178,(R (R Z3979 u15 15) u79 79),Z178,Z178⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 (R u90 Z2979 90) 121)⟩,⟨Z554,(R u90 Z1544 90),Z2342,Z3317⟩,⟨Z896,(R (R Z1788 u33 33) u51 51),Z2468,Z3547⟩,⟨(R u85 Z1109 85),(R u37 Z1960 37),Z2770,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3896,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1168 85),Z2026,(R u120 (R u115 Z2838 115) 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4068,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u92 (R u90 Z1436 90) 92),Z2257,(R u57 Z3117 57)⟩,⟨(R (R Z670 u69 69) u79 79),Z1597,Z2369,Z3385⟩,⟨(R u115 Z971 115),Z1831,(R (R Z2563 u58 58) u178 178),Z3612⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3929,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u120 Z1221 120),(R u120 Z2056 120),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z443 65),Z4121,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1487 85),Z2274,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z722 u74 74),(R Z1656 u128 128),Z2388,Z3446⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1873 37),(R u115 Z2642 115),Z3665⟩⟩,⟨⟨⟨Z151,Z3958,Z151,Z151⟩,(R u92 (R u90 Z1315 90) 92),Z2117,(R u121 Z2940 121)⟩,⟨⟨Z520,Z4167,Z520,Z520⟩,(R Z1526 u26 26),(R u101 Z2320 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z801 u15 15),Z1753,(R Z2434 u79 79),Z3501⟩,⟨(R u21 Z1078 21),(R u37 Z1914 37),(R u120 (R u115 Z2679 115) 120),Z3750⟩⟩,⟨⟨⟨Z186,Z4022,Z186,Z186⟩,(R u92 Z1373 92),Z2198,(R u121 Z3026 121)⟩,⟨(R Z564 u79 79),Z1554,Z2346,Z3321⟩,⟨(R (R Z908 u17 17) u26 26),(R u115 Z1797 115),(R Z2482 u128 128),Z3553⟩,⟨Z1129,(R u37 Z1971 37),(R u120 Z2790 120),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3906,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z1182,(R Z2035 u56 56),(R u120 Z2842 120)⟩,⟨⟨(R Z376 u136 136),Z4076,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u92 Z1445 92),Z2261,(R u121 Z3132 121)⟩,⟨(R u10 Z678 10),(R Z1604 u79 79),Z2373,Z3417⟩,⟨(R Z983 u81 81),(R (R Z1844 u44 44) u164 164),Z2583,Z3635⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3937,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u120 Z1227 120),(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨⟨(R u10 Z460 10),Z4125,(R u10 Z460 10),(R u10 Z460 10)⟩,Z1496,(R u37 Z2281 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z789,Z1726,(R Z2404 u15 15),Z3471⟩,⟨(R u92 Z1030 92),(R u101 Z1889 101),(R u115 Z2646 115),Z3689⟩⟩,⟨⟨⟨Z158,(R (R Z3965 u15 15) u79 79),Z158,Z158⟩,(R u90 (R Z1339 u74 74) 90),Z2154,(R u121 Z2944 121)⟩,⟨Z532,Z1536,Z2330,(R (R Z3237 u59 59) u191 191)⟩,⟨Z817,Z1758,Z2444,Z3517⟩,⟨(R u21 Z1082 21),(R u101 Z1936 101),(R u120 Z2684 120),Z3755⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4026,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 (R u90 Z1421 90) 92),Z2218,(R u121 Z3037 121)⟩,⟨Z570,Z1562,Z2351,Z3326⟩,⟨(R u90 Z924 90),(R u115 Z1801 115),(R Z2486 u128 128),Z3560⟩,⟨(R u21 Z1133 21),(R u101 Z1985 101),(R u120 Z2794 120),Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3854,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z1154 u151 151),(R u101 Z1998 101),Z2799⟩,⟨⟨Z291,Z4054,Z291,Z291⟩,(R u92 Z1427 92),Z2250,Z3052⟩,⟨(R Z613 u74 74),(R Z1577 u15 15),Z2359,Z3357⟩,⟨Z936,(R Z1813 u97 97),Z2541,Z3603⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3917,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1196,(R u120 Z2047 120),(R u120 Z2897 120)⟩,⟨⟨Z404,Z4105,Z404,Z404⟩,(R u21 Z1462 21),Z2266,(R u121 Z3150 121)⟩,⟨(R u10 Z690 10),Z1620,Z2378,Z3425⟩,⟨Z996,Z1855,Z2591,Z3644⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3945,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1251 57),(R u121 Z2093 121),(R u121 Z2932 121)⟩,⟨⟨(R u10 Z474 10),Z4138,(R u10 Z474 10),(R u10 Z474 10)⟩,Z1514,(R Z2299 u173 173),(R Z3206 u128 128)⟩,⟨Z794,(R Z1734 u33 33),Z2413,Z3489⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1906 37),Z2667,Z3696⟩⟩,⟨⟨⟨Z164,(R (R Z3972 u15 15) u79 79),Z164,Z164⟩,Z1358,(R Z2169 u74 74),(R u121 (R u90 Z2976 90) 121)⟩,⟨Z542,Z1541,Z2339,(R Z3261 u128 128)⟩,⟨Z823,Z1770,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3525⟩,⟨(R u85 Z1104 85),Z1957,(R u120 Z2690 120),Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3871,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1159 85),Z2016,(R (R (R Z2828 u51 51) u53 53) u56 56)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4063,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u92 (R u90 Z1433 90) 92),Z2254,(R u57 Z3106 57)⟩,⟨Z650,Z1586,Z2366,Z3378⟩,⟨(R (R Z959 u17 17) u51 51),Z1822,Z2553,Z3609⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3924,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u120 Z1215 120),(R u120 Z2053 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4113,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R u85 Z1481 85),Z2271,Z3167⟩,⟨(R Z719 u74 74),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2383,Z3441⟩,⟨(R (R Z1011 u28 28) u148 148),Z1868,(R u115 Z2636 115),Z3651⟩⟩,⟨⟨⟨Z147,Z3951,Z147,Z147⟩,(R u121 (R u90 Z1271 90) 121),(R u121 Z2106 121),(R u121 Z2937 121)⟩,⟨⟨Z512,Z4147,Z512,Z512⟩,(R Z1521 u26 26),(R u101 Z2311 101),(R Z3210 u128 128)⟩,⟨(R Z798 u15 15),Z1750,Z2425,Z3496⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1911 37),(R u115 Z2676 115),Z3745⟩⟩,⟨⟨⟨Z180,(R (R Z3980 u15 15) u79 79),Z180,Z180⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2980 121)⟩,⟨Z558,(R u90 Z1545 90),Z2343,Z3318⟩,⟨Z899,(R (R Z1789 u33 33) u51 51),Z2472,Z3548⟩,⟨(R u85 Z1111 85),(R u37 Z1961 37),Z2771,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3897 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1169 85),Z2029,(R u120 (R u115 Z2839 115) 120)⟩,⟨⟨Z372,Z4069,Z372,Z372⟩,(R u92 Z1437 92),Z2258,(R u57 Z3118 57)⟩,⟨Z671,(R Z1600 u79 79),Z2370,Z3412⟩,⟨(R u115 Z980 115),(R (R Z1839 u44 44) u164 164),(R (R Z2565 u58 58) u178 178),Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3930,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u120 Z1223 120),(R u120 Z2057 120),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z446 65),Z4122,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1488 85),Z2275,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z723 u74 74),Z1712,Z2390,Z3449⟩,⟨(R u92 Z1017 92),(R u37 Z1875 37),(R u115 Z2643 115),Z3666⟩⟩,⟨⟨⟨Z152,Z3959,Z152,Z152⟩,(R u92 (R u90 Z1316 90) 92),(R u10 Z2124 10),(R u121 Z2941 121)⟩,⟨Z521,Z1530,(R u101 Z2322 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z802 u15 15),Z1754,Z2435,Z3503⟩,⟨(R u21 Z1079 21),(R u101 Z1932 101),(R u120 (R u115 Z2680 115) 120),Z3752⟩⟩,⟨⟨⟨Z187,Z4023,Z187,Z187⟩,(R u92 Z1375 92),Z2201,(R u121 (R u115 Z3027 115) 121)⟩,⟨Z565,Z1557,Z2347,Z3322⟩,⟨(R u90 Z920 90),Z1798,Z2483,Z3555⟩,⟨(R u21 Z1130 21),(R u37 Z1972 37),(R u120 Z2791 120),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3907,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1187,Z2042,(R u115 Z2849 115)⟩,⟨⟨(R Z377 u136 136),Z4077,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u21 Z1449 21),Z2262,(R u121 Z3137 121)⟩,⟨(R u10 Z683 10),(R Z1605 u79 79),Z2374,Z3418⟩,⟨Z989,Z1845,Z2586,Z3637⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3938,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 Z1228 120),(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨⟨(R u10 Z463 10),Z4130,(R u10 Z463 10),(R u10 Z463 10)⟩,Z1500,(R u37 Z2287 37),Z3192⟩,⟨Z790,Z1727,(R Z2406 u15 15),Z3472⟩,⟨Z1038,(R u101 Z1891 101),Z2647,Z3690⟩⟩,⟨⟨⟨Z159,(R (R Z3966 u15 15) u79 79),Z159,Z159⟩,Z1341,(R Z2165 u74 74),(R u121 Z2945 121)⟩,⟨(R Z533 u15 15),(R u90 Z1537 90),Z2332,Z3257⟩,⟨Z818,(R Z1760 u97 97),Z2450,Z3519⟩,⟨(R u21 Z1083 21),(R u101 Z1937 101),(R u120 Z2685 120),Z3756⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4032,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u92 (R u90 Z1422 90) 92),Z2219,(R u121 Z3038 121)⟩,⟨(R u10 Z576 10),Z1566,Z2353,Z3327⟩,⟨Z925,(R u115 Z1808 115),(R Z2487 u128 128),Z3598⟩,⟨(R u21 Z1140 21),(R u101 Z1986 101),(R u120 Z2795 120),Z3822⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
