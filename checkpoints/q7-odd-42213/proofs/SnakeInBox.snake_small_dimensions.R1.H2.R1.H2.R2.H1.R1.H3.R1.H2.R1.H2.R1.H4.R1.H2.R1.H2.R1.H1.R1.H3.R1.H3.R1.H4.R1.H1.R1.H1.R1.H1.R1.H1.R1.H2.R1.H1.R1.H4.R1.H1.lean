import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3424565) (lf 155655) (lf 155655)) (node (lf 92919941079177) (lf 131954281152576) (lf 92919941079177) (lf 92919941079177)) (lf 1859779) (lf 136904835899561)) (node (node (lf 92919001325703) (lf 3514795) (lf 92919001325703) (lf 92919001325703)) (node (lf 62125695688721) (lf 17047683198) (lf 62125695688721) (lf 62125695688721)) (lf 15906513101) (lf 9372022478413690945710)) (node (node (lf 1237015) (lf 125353990062096) (lf 1237015) (lf 1237015)) (lf 11437260579116744491030) (lf 52232641470487) (lf 16980598971)) (node (node (lf 417827) (lf 15435874339) (lf 417827) (lf 417827)) (lf 68723570810909) (lf 15101321423) (lf 9482770506747171700960))) (node (node (node (lf 4630683653) (lf 3309887) (lf 4630683653) (lf 4630683653)) (node (lf 10994736881380318609442) (lf 2031811) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 56630687899719) (lf 1925347)) (node (node (lf 1216014783430656015) (lf 3178861) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 132503030833321) (lf 100949364644900102929432590) (lf 132507057856689)) (node (node (lf 12282159239) (lf 117657945423896) (lf 12282159239) (lf 12282159239)) (lf 101717107974297) (lf 2040009) (lf 141304224522429)) (node (node (lf 55528894275589) (lf 105564391079976) (lf 55528894275589) (lf 55528894275589)) (lf 69823350956091) (lf 6913040483) (lf 3514795))) (node (node (node (lf 4764803079) (lf 3162443) (lf 4764803079) (lf 4764803079)) (node (lf 7315365933) (lf 131955757547606) (lf 7315365933) (lf 7315365933)) (lf 12101424440460528091144) (lf 139104396091597)) (node (node (lf 936845489248239752) (lf 3424627) (lf 936845489248239752) (lf 936845489248239752)) (lf 12282405043) (lf 53331750395977) (lf 2023651)) (node (node (lf 1270064574820999186) (lf 1597468) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 136902151184537) (lf 14967070875) (lf 141304358953199)) (node (node (lf 1368103) (lf 109963242962996) (lf 1368103) (lf 1368103)) (lf 12819325111) (lf 1062977070777794724) (lf 3195163))) (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 138553766936676) (lf 4228243495) (lf 4228243495)) (lf 1695939) (lf 69826438291503)) (node (node (lf 15944596496403) (lf 3383707) (lf 15944596496403) (lf 15944596496403)) (lf 103916265447589) (lf 1728595) (lf 17114783927)) (node (node (lf 122058542629006) (lf 12214255651) (lf 122058542629006) (lf 122058542629006)) (lf 16845889723) (lf 16980386013) (lf 141304358969585)) (node (node (lf 127005875364007) (lf 126456051843126) (lf 127005875364007) (lf 127005875364007)) (lf 106115557171377) (lf 9076843046387410583718) (lf 3424553)))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 128105521160357) (lf 13422362691) (lf 128105521160357) (lf 128105521160357)) (lf 55530236715013) (lf 136904835670185)) (node (node (lf 92919001325701) (lf 3375461) (lf 92919001325701) (lf 92919001325701)) (lf 62126769446953) (lf 13758931085) (lf 1657386792662171728)) (node (node (lf 47830433718279) (lf 138548129792016) (lf 47830433718279) (lf 47830433718279)) (lf 105015777091735) (lf 1540278906820018198) (lf 9372081034554964132026)) (node (node (lf 1466531) (lf 1335403) (lf 1466531) (lf 1466531)) (lf 95509714816837451367415836) (lf 17114587351) (lf 3187075))) (node (node (node (lf 10000343173) (lf 3522881) (lf 10000343173) (lf 10000343173)) (node (lf 1433763) (lf 117661166649416) (lf 1433763) (lf 1433763)) (lf 127007486189767) (lf 62129722662989)) (node (node (lf 13892722831) (lf 3244399) (lf 13892722831) (lf 13892722831)) (lf 106114751733905) (lf 14027448463) (lf 8892402629997261095088)) (node (node (lf 1253401) (lf 10201423896) (lf 1253401) (lf 1253401)) (lf 136902151184567) (lf 15101141145) (lf 1139548160517701820)) (node (node (lf 95119098552453) (lf 117659019165736) (lf 95119098552453) (lf 95119098552453)) (lf 69823216672815) (lf 1876069) (lf 3211535))) (node (node (node (lf 4765048839) (lf 3293515) (lf 4765048839) (lf 4765048839)) (node (lf 11879686285) (lf 125359358771296) (lf 11879686285) (lf 11879686285)) (lf 13490512069) (lf 139104127590573)) (node (node (lf 82814444134824463330082835) (lf 3252619) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12282388627) (lf 62127843385361) (lf 2056403)) (node (node (lf 14698373275) (lf 15301640220) (lf 14698373275) (lf 14698373275)) (lf 9150449853405433495704) (lf 53332555816989) (lf 140204578824383)) (node (node (lf 56628540153895) (lf 126455917625396) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833775) (lf 1612349146651181126) (lf 3244321))) (node (node (node (lf 40134925950983) (lf 3490139) (lf 40134925950983) (lf 40134925950983)) (node (lf 11879702671) (lf 138553901154406) (lf 11879702671) (lf 11879702671)) (lf 1925339) (lf 140203907735783)) (node (node (lf 29139004497941) (lf 3506559) (lf 29139004497941) (lf 29139004497941)) (lf 846777897163571364) (lf 1761491) (lf 17249018041)) (node (node (lf 6509797401) (lf 548899) (lf 6509797401) (lf 6509797401)) (lf 1548349) (lf 1826911) (lf 141304358904001)) (node (node (lf 8486285992611741450374) (lf 16644489270) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9445602264933595545776) (lf 136904835916005) (lf 3162411)))) (node (node (node (node (lf 1335443) (lf 3506487) (lf 1335443) (lf 1335443)) (node (lf 8560081976655523119240) (lf 15033983072) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15369576645) (lf 9150666052579047833768)) (node (node (lf 7379454317793297612932) (lf 3506533) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 106114751783081) (lf 8707854109071898083468) (lf 1657386792527724592)) (node (node (lf 10256632912558071889926) (lf 10939990040) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 7010591510958326464662) (lf 9076798001593970114710) (lf 1711436586065690684)) (node (node (lf 24741763391493) (lf 2031651) (lf 24741763391493) (lf 24741763391493)) (lf 106115557138605) (lf 6510338141) (lf 3252619))) (node (node (node (lf 11074117765) (lf 3293509) (lf 11074117765) (lf 11074117765)) (node (lf 1053944579064430754) (lf 131954818023496) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 127008023044231) (lf 62129722466349)) (node (node (lf 927837190414786694) (lf 3408241) (lf 927837190414786694) (lf 927837190414786694)) (lf 8855301943827497320616) (lf 16040845519) (lf 1007715)) (node (node (lf 101715094462613) (lf 138548666662936) (lf 101715094462613) (lf 101715094462613)) (lf 106115288703145) (lf 6376104027) (lf 1720444884832075870)) (node (node (lf 125905424130181) (lf 131952670539816) (lf 125905424130181) (lf 125905424130181)) (lf 12953575611) (lf 1603336999258325028) (lf 3178773))) (node (node (node (lf 11208302727) (lf 3440975) (lf 11208302727) (lf 11208302727)) (node (lf 15906218149) (lf 131956428636256) (lf 15906218149) (lf 15906218149)) (lf 128106595147913) (lf 9298240007368015970476)) (node (node (lf 14161191059) (lf 3375485) (lf 14161191059) (lf 14161191059)) (lf 33538661720085) (lf 123709085573265) (lf 1728691)) (node (node (lf 1946329101) (lf 16107044892) (lf 1946329101) (lf 1946329101)) (lf 4228341787) (lf 68725987057693) (lf 9445881521099733975230)) (node (node (lf 88859811084653856798556166) (lf 139650057355316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356260913) (lf 131407277777095) (lf 3227941))) (node (node (node (lf 40133852209157) (lf 3342685) (lf 40133852209157) (lf 40133852209157)) (node (lf 16040452263) (lf 2031723) (lf 16040452263) (lf 16040452263)) (lf 6241787981) (lf 140203907735727)) (node (node (lf 99516071190675) (lf 10939924496) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163456660) (lf 1728661) (lf 8523849851)) (node (node (lf 6509764625) (lf 13422362659) (lf 6509764625) (lf 6509764625)) (lf 68723570860085) (lf 69825498701911) (lf 141304224751809)) (node (node (lf 22542605918217) (lf 13087801408) (lf 22542605918217) (lf 22542605918217)) (lf 1153027620096901296) (lf 132506789404841) (lf 3309867)))) (node (node (node (node (lf 1409359877) (lf 3277117) (lf 1409359877) (lf 1409359877)) (node (lf 368675) (lf 15436636262) (lf 368675) (lf 368675)) (lf 125907840311429) (lf 876643)) (node (node (lf 112711552868493) (lf 3424615) (lf 112711552868493) (lf 112711552868493)) (lf 132504104607919) (lf 6375989319) (lf 132507192107185)) (node (node (lf 12282175639) (lf 105563317338136) (lf 12282175639) (lf 12282175639)) (lf 9076653869361651826838) (lf 16711950551) (lf 141304224768237)) (node (node (lf 55528088969221) (lf 17046683683) (lf 55528088969221) (lf 55528088969221)) (lf 1135012671898730668) (lf 17248821471) (lf 3391749))) (node (node (node (lf 7231862348606289805445) (lf 3424585) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288702989) (lf 123159664394326) (lf 3288702989) (lf 3288702989)) (lf 40136939708425) (lf 110016824868412175078228012)) (node (node (lf 792713258540826760) (lf 3506545) (lf 792713258540826760) (lf 792713258540826760)) (lf 3959857203) (lf 1712209) (lf 811059)) (node (node (lf 12416393353) (lf 11274616860) (lf 12416393353) (lf 12416393353)) (lf 136901614280873) (lf 104576584825608357357961242) (lf 14093884496544365527102)) (node (node (lf 125906229436549) (lf 100067638165556) (lf 125906229436549) (lf 125906229436549)) (lf 140200686117047) (lf 1062977070778040516) (lf 3408153))) (node (node (node (lf 11208417415) (lf 3408215) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 126459138850916) (lf 1433647) (lf 1433647)) (lf 12175328519692063703106) (lf 62129856897071)) (node (node (lf 12013756563) (lf 3473789) (lf 12013756563) (lf 12013756563)) (lf 1387141674136010772) (lf 132506252353681) (lf 16712130775)) (node (node (lf 10403111055) (lf 11274616867) (lf 10403111055) (lf 10403111055)) (lf 12685107355) (lf 15101305051) (lf 141304359002361)) (node (node (lf 127005338443943) (lf 109963377180726) (lf 127005338443943) (lf 127005338443943)) (lf 141300197744829) (lf 131407143297191) (lf 3309863))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 40134926016521) (lf 40134926016521)) (node (lf 1450033) (lf 16644964464) (lf 1450033) (lf 1450033)) (lf 7315628109) (lf 140203773255855)) (node (node (lf 10268876933) (lf 13087408144) (lf 10268876933) (lf 10268876933)) (lf 1396149973036711974) (lf 1613973) (lf 8523833403)) (node (node (lf 1297089473536032784) (lf 15033172003) (lf 1297089473536032784) (lf 1297089473536032784)) (lf 68723839311917) (lf 12913288357932669026382) (lf 141303956250849)) (node (node (lf 1333088032240467976) (lf 125357211287616) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 811075) (lf 136905372803301) (lf 3211569))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473717) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716705222823) (lf 16644571200) (lf 101716705222823) (lf 101716705222823)) (lf 1613893) (lf 136905372803273)) (node (node (lf 110512261111943) (lf 3539297) (lf 110512261111943) (lf 110512261111943)) (node (lf 62125695672361) (lf 139654889193596) (lf 62125695672361) (lf 62125695672361)) (lf 14027432077) (lf 1974385)) (node (node (lf 30238247673875) (lf 126453501706256) (lf 30238247673875) (lf 30238247673875)) (lf 101717107957927) (lf 52232641372183) (lf 17114816731)) (node (node (lf 811043) (lf 15436374118) (lf 811043) (lf 811043)) (lf 68723570745373) (lf 17114603743) (lf 9482770506746634698944))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 1433773) (lf 16912449603) (lf 1433773) (lf 1433773)) (lf 47833655336967) (lf 2056427)) (node (node (lf 9731956871) (lf 3309933) (lf 9731956871) (lf 9731956871)) (lf 106114751766673) (lf 14027448519) (lf 141303419314385)) (node (node (lf 14429905047) (lf 123155503644696) (lf 14429905047) (lf 14429905047)) (lf 136901614297269) (lf 1646745) (lf 1153060609606910172)) (node (node (lf 88253503491431971867082756) (lf 11274838056) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823350956087) (lf 106993846205060452603936802) (lf 3547567))) (node (node (node (lf 1543626759) (lf 3195211) (lf 1543626759) (lf 1543626759)) (node (lf 90673421238059478307602444) (lf 16644751446) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1477220814650114056) (lf 139104396091565)) (node (node (lf 1543675923) (lf 3473779) (lf 1543675923) (lf 1543675923)) (lf 12550840499) (lf 62127843418185) (lf 2023635)) (node (node (lf 1270064576834273307) (lf 13422362652) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 136901614182553) (lf 16846119067) (lf 141304358887647)) (node (node (lf 30239724216359) (lf 117659824472116) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866551) (lf 1892455) (lf 3293467))) (node (node (node (lf 40133315338247) (lf 3359067) (lf 40133315338247) (lf 40133315338247)) (node (lf 7449600047) (lf 139653278580836) (lf 7449600047) (lf 7449600047)) (lf 1794255) (lf 110620845065368920025317422)) (node (node (lf 29138736029715) (lf 3408255) (lf 29138736029715) (lf 29138736029715)) (lf 103916265447573) (lf 6107619411) (lf 16577781943)) (node (node (lf 122058542596238) (lf 12215148598) (lf 122058542596238) (lf 122058542596238)) (lf 12550824091) (lf 139103322218701) (lf 141304358969569)) (node (node (lf 127005338427527) (lf 12214689846) (lf 127005338427527) (lf 127005338427527)) (lf 141300197728433) (lf 9076870068535266164902) (lf 3457321)))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 14362001475) (lf 128104447385737) (lf 128104447385737)) (lf 11953832472922519257092) (lf 9150666052579048063176)) (node (node (lf 92919001391241) (lf 3391845) (lf 92919001391241) (lf 92919001391241)) (lf 62125695639569) (lf 15906611405) (lf 1657386792662171696)) (node (node (lf 47832447000599) (lf 139647641436176) (lf 47832447000599) (lf 47832447000599)) (lf 101717107859607) (lf 1540282755446259734) (lf 2072701)) (node (node (lf 1859747) (lf 1925283) (lf 1859747) (lf 1859747)) (lf 106115557187765) (lf 17114587343) (lf 3195139))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (node (lf 1532079) (lf 123158724870216) (lf 1532079) (lf 1532079)) (lf 127007083520135) (lf 62129722662957)) (node (node (lf 11745222791) (lf 3285391) (lf 11745222791) (lf 11745222791)) (lf 132504104607913) (lf 14966972615) (lf 9445818464107209818288)) (node (node (lf 1677910037) (lf 15771828248) (lf 1677910037) (lf 1677910037)) (lf 101717107875993) (lf 16711950489) (lf 1153060608667254972)) (node (node (lf 125905692598437) (lf 123156577386536) (lf 125905692598437) (lf 125905692598437)) (lf 11732417495893935570990) (lf 59930162274341) (lf 3358995))) (node (node (node (lf 79187223900077411688054791) (lf 3342667) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 15906250925) (lf 126458870415456) (lf 15906250925) (lf 15906250925)) (lf 110514274869385) (lf 130307497500845)) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (lf 12550824083) (lf 62128917192721) (lf 2056371)) (node (node (lf 119859250946194) (lf 15435874332) (lf 119859250946194) (lf 119859250946194)) (lf 9150449853405299277976) (lf 68725718605853) (lf 140203773386943)) (node (node (lf 56627600613383) (lf 131953475846196) (lf 56627600613383) (lf 56627600613383)) (lf 17114325175) (lf 1612349146651181094) (lf 3277089))) (node (node (node (lf 22541129293829) (lf 3178845) (lf 22541129293829) (lf 22541129293829)) (node (lf 16040468655) (lf 139653412798566) (lf 16040468655) (lf 16040468655)) (lf 1053962173398220994) (lf 132507192058063)) (node (node (lf 29138736029701) (lf 3539327) (lf 29138736029701) (lf 29138736029701)) (lf 846777897163571348) (lf 1794259) (lf 16712016057)) (node (node (lf 6509797393) (lf 1597475) (lf 6509797393) (lf 6509797393)) (lf 35738222026805) (lf 53332690034775) (lf 141304358772929)) (node (node (lf 8486322024707295297670) (lf 138550679928886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1153027620231151800) (lf 128108608659657) (lf 3195179)))) (node (node (node (node (lf 1597587) (lf 3522871) (lf 1597587) (lf 1597587)) (node (lf 8560118005452542083208) (lf 15301640259) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907571875973) (lf 9150666052578913616040)) (node (node (lf 15944059559941) (lf 3539301) (lf 15944059559941) (lf 15944059559941)) (lf 97318524493969) (lf 1695823) (lf 132507192107241)) (node (node (lf 10268893331) (lf 92369177608216) (lf 10268893331) (lf 10268893331)) (lf 9076653869361651925158) (lf 1843415) (lf 1711436586065559612)) (node (node (lf 55528357437477) (lf 2031779) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472885) (lf 6510321745) (lf 3293443))) (node (node (node (lf 13221601413) (lf 3342661) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 16644636744) (lf 1417261) (lf 1417261)) (lf 7896134315035445444742) (lf 68726792429645)) (node (node (lf 1187857) (lf 3441009) (lf 1187857) (lf 1187857)) (lf 8855234388183685070992) (lf 14966972559) (lf 1007699)) (node (node (lf 10268893333) (lf 139648178307096) (lf 10268893333) (lf 10268893333)) (lf 106115288703129) (lf 6241869907) (lf 1720444884832075838)) (node (node (lf 99517413499013) (lf 16644374568) (lf 99517413499013) (lf 99517413499013)) (lf 140200686117051) (lf 1603340847750348836) (lf 3227925))) (node (node (node (lf 13355786375) (lf 3457359) (lf 13355786375) (lf 13355786375)) (node (lf 12684992653) (lf 16644833376) (lf 12684992653) (lf 12684992653)) (lf 745549) (lf 9298226494919463764140)) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (lf 1387141674136125476) (lf 132505178595473) (lf 1126035161941164210)) (node (node (lf 4093878293) (lf 2031644) (lf 4093878293) (lf 4093878293)) (lf 94905178124558541550665754) (lf 68725718491165) (lf 9445881521099197104318)) (node (node (lf 88859811120685952352403462) (lf 105565330604086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1441187619047702576) (lf 131407277777063) (lf 3309861))) (node (node (node (lf 40134925950981) (lf 3211615) (lf 40134925950981) (lf 40134925950981)) (node (lf 16040583343) (lf 2031851) (lf 16040583343) (lf 16040583343)) (lf 7315529805) (lf 140203773452495)) (node (node (lf 10268876947) (lf 100065222246416) (lf 10268876947) (lf 10268876947)) (lf 1499191) (lf 14161584277) (lf 8389615707)) (node (node (lf 6510092313) (lf 13423108168) (lf 6510092313) (lf 6510092313)) (lf 68723570860061) (lf 69825498701903) (lf 141304224686305)) (node (node (lf 26940786647049) (lf 109964048269376) (lf 26940786647049) (lf 26940786647049)) (lf 565315) (lf 136904835915977) (lf 3326251)))) (node (node (node (node (lf 2483101701) (lf 3309885) (lf 2483101701) (lf 2483101701)) (node (lf 385059) (lf 16107044931) (lf 385059) (lf 385059)) (lf 15369543813) (lf 1007723)) (node (node (lf 94567664820356) (lf 3457383) (lf 94567664820356) (lf 94567664820356)) (lf 132503030849681) (lf 7449731143) (lf 132507192074417)) (node (node (lf 100615582834823) (lf 10201096216) (lf 100615582834823) (lf 100615582834823)) (lf 9076653868811560468630) (lf 1843401) (lf 139105067180253)) (node (node (lf 29140078338053) (lf 17046986878) (lf 29140078338053) (lf 29140078338053)) (lf 1135011022429913260) (lf 17248821457) (lf 3416479))) (node (node (node (lf 1105927) (lf 3457353) (lf 1105927) (lf 1105927)) (node (lf 7315267629) (lf 125358687682646) (lf 7315267629) (lf 7315267629)) (lf 44535120453641) (lf 139104396091621)) (node (node (lf 936828446616682632) (lf 3539313) (lf 936828446616682632) (lf 936828446616682632)) (lf 3557187603) (lf 53331750412361) (lf 679987)) (node (node (lf 828746454143238280) (lf 12080021532) (lf 828746454143238280) (lf 828746454143238280)) (lf 136901614280857) (lf 14967087323) (lf 141304358985967)) (node (node (lf 6641602578041397330052) (lf 105565196386356) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12953575599) (lf 1062977070778040484) (lf 3473689))) (node (node (node (lf 13355901063) (lf 3424599) (lf 13355901063) (lf 13355901063)) (node (lf 3288719399) (lf 15301697636) (lf 3288719399) (lf 3288719399)) (lf 1695949) (lf 69826572574799)) (node (node (lf 14161240211) (lf 3506557) (lf 14161240211) (lf 14161240211)) (lf 103916265447603) (lf 8855446076609906966728) (lf 16712130743)) (node (node (lf 104463940632718) (lf 11275624488) (lf 104463940632718) (lf 104463940632718)) (lf 16845873339) (lf 139103322218715) (lf 141304359002353)) (node (node (lf 100616656707719) (lf 117659958689846) (lf 100616656707719) (lf 100616656707719)) (lf 106115691389105) (lf 9076870068535266394310) (lf 3326247))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416622121) (lf 138554572243056) (lf 35737416622121) (lf 35737416622121)) (lf 100344827939109294114897932) (lf 9372026984762366017742)) (node (node (lf 12147957909) (lf 109960827043856) (lf 12147957909) (lf 12147957909)) (lf 1396149973036711958) (lf 120960373522580) (lf 8255135803)) (node (node (lf 1335331) (lf 15033720928) (lf 1335331) (lf 1335331)) (lf 68723839311901) (lf 140202833862875) (lf 141303956250817)) (node (node (lf 1333091880732508168) (lf 126456722931776) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 1614019) (lf 132506789388489) (lf 3326257))))) (node (node (node (node (node (lf 1106053) (lf 3506485) (lf 1106053) (lf 1106053)) (node (lf 101716168335497) (lf 138551351017536) (lf 101716168335497) (lf 101716168335497)) (lf 55530505183301) (lf 136905372803241)) (node (node (lf 84122371432581) (lf 3228003) (lf 84122371432581) (lf 84122371432581)) (lf 62126769446957) (lf 14832738501) (lf 62129856946225)) (node (node (lf 47830433718291) (lf 131951059927056) (lf 47830433718291) (lf 47830433718291)) (lf 101717107957911) (lf 1540282755446358086) (lf 17114816699)) (node (node (lf 1351843) (lf 876579) (lf 1351843) (lf 1351843)) (lf 95507501207548606221221916) (lf 17114587355) (lf 9482770504547611443392))) (node (node (node (lf 78582687194285503361908741) (lf 3375425) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1417379) (lf 16913031292) (lf 1417379) (lf 1417379)) (lf 56630687948871) (lf 1941613)) (node (node (lf 96216999387271) (lf 3342701) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607917) (lf 14966989007) (lf 9445818464107210014928)) (node (node (lf 118209782145159) (lf 125354526933016) (lf 118209782145159) (lf 118209782145159)) (lf 106115288719529) (lf 2039961) (lf 1153060609606910140)) (node (node (lf 88255274378863047984037892) (lf 13087604776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823350956079) (lf 15504023779) (lf 3383707))) (node (node (node (lf 2617434119) (lf 3244363) (lf 2617434119) (lf 2617434119)) (node (lf 11879686309) (lf 138552827412566) (lf 11879686309) (lf 11879686309)) (lf 1477224663142154248) (lf 132507057627309)) (node (node (lf 1812127763) (lf 3506547) (lf 1812127763) (lf 1812127763)) (lf 12148170899) (lf 62128917192777) (lf 2023603)) (node (node (lf 12550627475) (lf 14362001436) (lf 12550627475) (lf 12550627475)) (lf 7084382990303170461848) (lf 1810525) (lf 141304358887615)) (node (node (lf 56628003282983) (lf 123157382692916) (lf 56628003282983) (lf 56628003282983)) (lf 17114325179) (lf 61029808365607) (lf 3326235))) (node (node (node (lf 22541666164743) (lf 3391835) (lf 22541666164743) (lf 22541666164743)) (node (lf 11879702695) (lf 131956831289446) (lf 11879702695) (lf 11879702695)) (lf 1925327) (lf 110621361578709332567638062)) (node (node (lf 29139004465171) (lf 3441023) (lf 29139004465171) (lf 29139004465171)) (lf 101716973625493) (lf 5839151123) (lf 16577650871)) (node (node (lf 1946361873) (lf 12885426211) (lf 1946361873) (lf 1946361873)) (lf 16845856923) (lf 16980353229) (lf 141304358969537)) (node (node (lf 127005875298439) (lf 15772074038) (lf 127005875298439) (lf 127005875298439)) (lf 141300197695665) (lf 9076870067985174806694) (lf 3506473)))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 6789194545579406164104) (lf 14362894422) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11953940561512599404548) (lf 8855486620552901755048)) (node (node (lf 110511187435657) (lf 3424613) (lf 110511187435657) (lf 110511187435657)) (lf 91880723694654925561987088) (lf 14832738445) (lf 13577312605488510795824)) (node (node (lf 47832446984211) (lf 10200776728) (lf 47832446984211) (lf 47832446984211)) (lf 105015642841255) (lf 14967038151) (lf 68726792364093)) (node (node (lf 1351717) (lf 16107044899) (lf 1351717) (lf 1351717)) (lf 139101174472891) (lf 9371954918371161194702) (lf 3219847))) (node (node (node (lf 13221568645) (lf 3178821) (lf 13221568645) (lf 13221568645)) (node (lf 1925295) (lf 126457259802696) (lf 1925295) (lf 1925295)) (lf 127008023109831) (lf 68727060930637)) (node (node (lf 13892706439) (lf 3342703) (lf 13892706439) (lf 13892706439)) (lf 132503030800529) (lf 16040714439) (lf 9445818464106941382832)) (node (node (lf 1677893641) (lf 131951596797976) (lf 1677893641) (lf 1677893641)) (lf 136901614297257) (lf 16711753881) (lf 2089087)) (node (node (lf 99517145063557) (lf 125355600674856) (lf 99517145063557) (lf 99517145063557)) (lf 11732696719620923932718) (lf 1603340847750594628) (lf 3391763))) (node (node (node (lf 9597689991) (lf 3490125) (lf 9597689991) (lf 9597689991)) (node (lf 12684992677) (lf 15033262176) (lf 12684992677) (lf 12684992677)) (lf 14027399367) (lf 139104127393965)) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (lf 6863008549520194945170) (lf 101553901350691461298487312) (lf 1859795)) (node (node (lf 1946378261) (lf 876572) (lf 1946378261) (lf 1946378261)) (lf 1531963) (lf 68725987057741) (lf 9445881521099734106334)) (node (node (lf 56628540203047) (lf 16644472884) (lf 56628540203047) (lf 56628540203047)) (lf 17114325167) (lf 1612345298024710182) (lf 3326241))) (node (node (node (lf 40133315338245) (lf 3244381) (lf 40133315338245) (lf 40133315338245)) (node (lf 12819226791) (lf 16107044971) (lf 12819226791) (lf 12819226791)) (lf 1679437) (lf 132507192058031)) (node (node (lf 29139004465157) (lf 83572547584016) (lf 29139004465157) (lf 29139004465157)) (lf 828761849185206420) (lf 1728659) (lf 1153058410315186360)) (node (node (lf 6510092317) (lf 1335363) (lf 6510092317) (lf 6510092317)) (lf 68723839311931) (lf 69825498701915) (lf 141304224751857)) (node (node (lf 1384489) (lf 139650191573046) (lf 1384489) (lf 1384489)) (lf 1153027620231151792) (lf 128108608659625) (lf 3244331)))) (node (node (node (node (lf 873787397950718084) (lf 3391803) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118009301034123400) (lf 15302418532) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15369609413) (lf 893035)) (node (node (lf 24740152582149) (lf 3359079) (lf 24740152582149) (lf 24740152582149)) (lf 132503030849705) (lf 6376005711) (lf 141303419363565)) (node (node (lf 100615582834835) (lf 98966247473176) (lf 100615582834835) (lf 100615582834835)) (lf 9076653869361651925142) (lf 2040023) (lf 14020088513050138345532)) (node (node (lf 29139809902597) (lf 16912449571) (lf 29139809902597) (lf 29139809902597)) (lf 139101174472877) (lf 1585320401457348688) (lf 3326211))) (node (node (node (lf 11074183301) (lf 3375433) (lf 11074183301) (lf 11074183301)) (node (lf 3288703013) (lf 138551887888456) (lf 3288703013) (lf 3288703013)) (lf 1646665) (lf 68726792429613)) (node (node (lf 3288473609) (lf 3457393) (lf 3288473609) (lf 3288473609)) (lf 1466419) (lf 16040714383) (lf 1007667)) (node (node (lf 10268893321) (lf 286748) (lf 10268893321) (lf 10268893321)) (lf 136902151184565) (lf 8255152219) (lf 1720444884831944766)) (node (node (lf 125906229502117) (lf 138549740404776) (lf 125906229502117) (lf 125906229502117)) (lf 106115691372719) (lf 130307766132901) (lf 3211543))) (node (node (node (lf 11208351879) (lf 3293521) (lf 11208351879) (lf 11208351879)) (node (lf 15906349229) (lf 138553498501216) (lf 15906349229) (lf 15906349229)) (lf 876621) (lf 1957999)) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (lf 1387141674136125460) (lf 132506252353741) (lf 17114800375)) (node (node (lf 6241361941) (lf 16912449564) (lf 6241361941) (lf 6241361941)) (lf 12819341499) (lf 12839492374438441861196) (lf 9445881518900173848766)) (node (node (lf 100617059377319) (lf 12214362166) (lf 100617059377319) (lf 100617059377319)) (lf 106115691421881) (lf 128108608413863) (lf 3211559))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040452239) (lf 16912449643) (lf 16040452239) (lf 16040452239)) (lf 6241755205) (lf 140203773452463)) (node (node (lf 12147925139) (lf 105562780467216) (lf 12147925139) (lf 12147925139)) (lf 34638307680295) (lf 1810629) (lf 8389615675)) (node (node (lf 6510092305) (lf 14362001443) (lf 6510092305) (lf 6510092305)) (lf 35738221977645) (lf 69825364451415) (lf 141304224686273)) (node (node (lf 1333091880732508196) (lf 117660629778496) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 581699) (lf 136904835915945) (lf 3457325)))) (node (node (node (node (lf 4630585349) (lf 3211583) (lf 4630585349) (lf 4630585349)) (node (lf 483375) (lf 16107724912) (lf 483375) (lf 483375)) (lf 1630279) (lf 1941739)) (node (node (lf 112161729912964) (lf 3506535) (lf 112161729912964) (lf 112161729912964)) (lf 106114751766697) (lf 5302181903) (lf 141303419363505)) (node (node (lf 12282159251) (lf 13087473688) (lf 12282159251) (lf 12282159251)) (lf 106115288719541) (lf 2040033) (lf 139105067180221)) (node (node (lf 55528894341157) (lf 98967321215016) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 1153045214564942032) (lf 3449251))) (node (node (node (lf 1543577607) (lf 3490121) (lf 1543577607) (lf 1543577607)) (node (lf 4094009381) (lf 14362173526) (lf 4094009381) (lf 4094009381)) (lf 44535120437257) (lf 132507057823949)) (node (node (lf 936845489248256140) (lf 3359091) (lf 936845489248256140) (lf 936845489248256140)) (lf 3959873587) (lf 62127843434569) (lf 1666398938913718322)) (node (node (lf 1269787) (lf 12214255644) (lf 1269787) (lf 1269787)) (lf 106115288604825) (lf 16846135515) (lf 141304358985951)) (node (node (lf 8412490009117514285188) (lf 12080144436) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117039) (lf 1044961022799544484) (lf 3490073))) (node (node (node (lf 13356032135) (lf 3473751) (lf 13356032135) (lf 13356032135)) (node (lf 4228259887) (lf 131956697071716) (lf 4228259887) (lf 4228259887)) (lf 1679555) (lf 69826572574767)) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101716973740181) (lf 8265082710607389065360) (lf 17114783975)) (node (node (lf 122056126677134) (lf 12080021539) (lf 122056126677134) (lf 122056126677134)) (lf 12819325107) (lf 16980353243) (lf 141304359002337)) (node (node (lf 127005875314855) (lf 123157516910646) (lf 127005875314855) (lf 127005875314855)) (lf 141300197744825) (lf 9076870068535266394278) (lf 3375401))) (node (node (node (lf 84122371432583) (lf 3473761) (lf 84122371432583) (lf 84122371432583)) (node (lf 62125695688745) (lf 139654083887216) (lf 62125695688745) (lf 62125695688745)) (lf 14027432133) (lf 8855513644349823500462)) (node (node (lf 12147925125) (lf 117657408552976) (lf 12147925125) (lf 12147925125)) (lf 1396146124410372118) (lf 1761367) (lf 17114833147)) (node (node (lf 303139) (lf 15301640227) (lf 303139) (lf 303139)) (lf 33538661785629) (lf 15101321435) (lf 141303956119745)) (node (node (lf 1333091880732491784) (lf 12885778496) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1630403) (lf 132506789388457) (lf 3375413))))) (node (node (node (node (node (lf 1335429) (lf 3522869) (lf 1335429) (lf 1335429)) (node (lf 128104984289445) (lf 139650862661696) (lf 128104984289445) (lf 128104984289445)) (lf 42336097181701) (lf 132506789159081)) (node (node (lf 92918464454789) (lf 3309923) (lf 92918464454789) (lf 92918464454789)) (lf 62125695672337) (lf 15906480325) (lf 62129722499121)) (node (node (lf 30238247673863) (lf 16644177936) (lf 30238247673863) (lf 30238247673863)) (lf 105015777091751) (lf 1540282755446358038) (lf 16846119099)) (node (node (lf 1368227) (lf 1925155) (lf 1368227) (lf 1368227)) (lf 95509714830349899919622172) (lf 14967038159) (lf 3162371))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 1532077) (lf 17046683715) (lf 1532077) (lf 1532077)) (lf 56630687883271) (lf 68727060930661)) (node (node (lf 11745239183) (lf 3211631) (lf 11745239183) (lf 11745239183)) (lf 132503030833297) (lf 16040730831) (lf 9445818464107210014896)) (node (node (lf 7896026202252887867526) (lf 126454038577176) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106115288719513) (lf 16711950537) (lf 1153060609606779068)) (node (node (lf 99517413531813) (lf 109962437656616) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705591) (lf 8634112179769926238370) (lf 3408135))) (node (node (node (lf 4764917767) (lf 3260747) (lf 4764917767) (lf 4764917767)) (node (lf 12685025453) (lf 139652339056726) (lf 12685025453) (lf 12685025453)) (lf 1477224663142137864) (lf 139104127590605)) (node (node (lf 5570224147) (lf 3539315) (lf 5570224147) (lf 5570224147)) (lf 12550856883) (lf 53331750363153) (lf 2056419)) (node (node (lf 14698111123) (lf 15033171996) (lf 14698111123) (lf 14698111123)) (lf 9150418326558640242840) (lf 68725987057755) (lf 140204578824415)) (node (node (lf 30239321546759) (lf 125356405981236) (lf 30239321546759) (lf 30239321546759)) (lf 12819292335) (lf 61029808136231) (lf 3211553))) (node (node (node (lf 40133852209159) (lf 3440987) (lf 40133852209159) (lf 40133852209159)) (node (lf 12819243183) (lf 16644882534) (lf 12819243183) (lf 12819243183)) (lf 1794243) (lf 110621361574202983892762670)) (node (node (lf 15944596496389) (lf 3473791) (lf 15944596496389) (lf 15944596496389)) (lf 103915996881045) (lf 6107586579) (lf 17249018089)) (node (node (lf 4362313753) (lf 12886237248) (lf 4362313753) (lf 4362313753)) (lf 9224227824150620029082) (lf 1135030266232520908) (lf 141304358904033)) (node (node (lf 6715398561535624495238) (lf 131953610063926) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 869299194305118384) (lf 132506789404901) (lf 3522857)))) (node (node (node (node (lf 1597575) (lf 3473719) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123428) (lf 15033172035) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907840344261) (lf 9150634525732254580904)) (node (node (lf 7379382255801213173892) (lf 3457381) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 91882494649641645491191824) (lf 15906480269) (lf 1657386792661942320)) (node (node (lf 47832446984199) (lf 10200834072) (lf 47832446984199) (lf 47832446984199)) (lf 100617327796375) (lf 14430036119) (lf 1711436586065690716)) (node (node (lf 29140078370853) (lf 16107462768) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021045) (lf 1843297) (lf 3227907))) (node (node (node (lf 10000375941) (lf 3227973) (lf 10000375941) (lf 10000375941)) (node (lf 1532067) (lf 15772221512) (lf 1532067) (lf 1532067)) (lf 127007486173319) (lf 68727060930605)) (node (node (lf 13892968591) (lf 3375473) (lf 13892968591) (lf 13892968591)) (lf 132504104607889) (lf 13893165199) (lf 9445818463007429755056)) (node (node (lf 1261021641035644936) (lf 16644243480) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614297241) (lf 1117015867253129368) (lf 69826438225983)) (node (node (lf 125906229469349) (lf 11275165736) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405495) (lf 1603340847750594596) (lf 3490067))) (node (node (node (lf 10134560903) (lf 3359055) (lf 10134560903) (lf 10134560903)) (node (lf 11611185293) (lf 15772418144) (lf 11611185293) (lf 11611185293)) (lf 13490512009) (lf 8855504637150434525356)) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 132506252353743) (lf 1859763)) (node (node (lf 4093878299) (lf 1925148) (lf 4093878299) (lf 4093878299)) (lf 4228358203) (lf 53332555702301) (lf 9445881521099734106302)) (node (node (lf 56628540137479) (lf 138550545711156) (lf 56628540137479) (lf 56628540137479)) (lf 1581121) (lf 1612349146650951718) (lf 3178789))) (node (node (node (lf 22541666164741) (lf 3277149) (lf 22541666164741) (lf 22541666164741)) (node (lf 11745419407) (lf 16108052592) (lf 11745419407) (lf 11745419407)) (lf 5436448837) (lf 140203907735759)) (node (node (lf 10182728842672787832836) (lf 9663905808) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 846776247694688404) (lf 1728709) (lf 2056315)) (node (node (lf 4362280977) (lf 1597603) (lf 4362280977) (lf 4362280977)) (lf 33539064504349) (lf 53332690001999) (lf 141304224751841)) (node (node (lf 26940786663461) (lf 12885450816) (lf 26940786663461) (lf 26940786663461)) (lf 1153027620231119024) (lf 136905372803303) (lf 3260715)))) (node (node (node (node (lf 1089541) (lf 3178813) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034107016) (lf 15435874371) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13758931077) (lf 909419)) (node (node (lf 112709673787525) (lf 3408231) (lf 112709673787525) (lf 112709673787525)) (lf 106114751783057) (lf 7449747535) (lf 132507192107217)) (node (node (lf 10268893319) (lf 100065759117336) (lf 10268893319) (lf 10268893319)) (lf 9076626847213796245654) (lf 1761433) (lf 1711436585126035516)) (node (node (lf 55528894308389) (lf 16912769148) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971885) (lf 15101321425) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3408201) (lf 13221798021) (lf 13221798021)) (node (lf 4094042157) (lf 139651399532616) (lf 4094042157) (lf 4094042157)) (lf 44535120453701) (lf 110016382146554406048989228)) (node (node (lf 97316511015049) (lf 3482023) (lf 97316511015049) (lf 97316511015049)) (lf 3691421747) (lf 8781650092566125265038) (lf 811091)) (node (node (lf 12416393367) (lf 1335324) (lf 12416393367) (lf 12416393367)) (lf 101716973658265) (lf 6376087579) (lf 1720444884026638398)) (node (node (lf 125905692565637) (lf 139649252048936) (lf 125905692565637) (lf 125905692565637)) (lf 12953575607) (lf 128108474179749) (lf 3375385))) (node (node (node (lf 13355835527) (lf 3359063) (lf 13355835527) (lf 13355835527)) (node (lf 15906218125) (lf 139653010145376) (lf 15906218125) (lf 15906218125)) (lf 876635) (lf 69826572574823)) (node (node (lf 14161207443) (lf 3441021) (lf 14161207443) (lf 14161207443)) (lf 1387137825643986964) (lf 123709085556881) (lf 16712130791)) (node (node (lf 6241624093) (lf 17046683676) (lf 6241624093) (lf 6241624093)) (lf 12685107379) (lf 12839366271999406604316) (lf 9408965512754617893054)) (node (node (lf 96218610196615) (lf 13087719478) (lf 96218610196615) (lf 96218610196615)) (lf 106115691421873) (lf 127008828350631) (lf 3227943))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 40133852274697) (lf 40133852274697)) (node (lf 8781505959783715618958) (lf 17047576702) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 7315497029) (lf 131407143362735)) (node (node (lf 99516071190661) (lf 9664225296) (lf 99516071190661) (lf 99516071190661)) (lf 34638307581975) (lf 1810581) (lf 8523833435)) (node (node (lf 1297071878934036496) (lf 14362632278) (lf 1297071878934036496) (lf 1297071878934036496)) (lf 68723839311925) (lf 69825364418639) (lf 141304224555201)) (node (node (lf 10920688686960707141640) (lf 123158187999296) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 680003) (lf 128108608430249) (lf 3178801)))) (node (node (node (node (lf 2483200005) (lf 3277119) (lf 2483200005) (lf 2483200005)) (node (lf 483363) (lf 2031683) (lf 483363) (lf 483363)) (lf 47834058006599) (lf 1958123)) (node (node (lf 43433863536647) (lf 3539303) (lf 43433863536647) (lf 43433863536647)) (lf 97318390276241) (lf 7449731087) (lf 141303419347177)) (node (node (lf 118209782145171) (lf 109961363914776) (lf 118209782145171) (lf 118209782145171)) (lf 101717107974313) (lf 1843353) (lf 141304224653501)) (node (node (lf 55528357404677) (lf 100066832859176) (lf 55528357404677) (lf 55528357404677)) (lf 35738356244535) (lf 1859683) (lf 3482023))) (node (node (node (lf 2617319431) (lf 3539273) (lf 2617319431) (lf 2617319431)) (node (lf 7315234853) (lf 15772336214) (lf 7315234853) (lf 7315234853)) (lf 1477224663142154308) (lf 132507057823917)) (node (node (lf 936845489248256136) (lf 3391859) (lf 936845489248256136) (lf 936845489248256136)) (lf 3691405331) (lf 62128917192783) (lf 2056439)) (node (node (lf 1270046982634954770) (lf 12885426204) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 136902151184553) (lf 14832853147) (lf 141304358985919)) (node (node (lf 8412526040113556504708) (lf 13087703092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17114341567) (lf 1062975421309026468) (lf 3522841))) (node (node (node (lf 7305658333200028598407) (lf 3490135) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449485359) (lf 16644866148) (lf 7449485359) (lf 7449485359)) (lf 1794253) (lf 69826438291535)) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (lf 103915996995749) (lf 8855378520966094717072) (lf 17114783959)) (node (node (lf 122058542629014) (lf 12080930868) (lf 122058542629014) (lf 122058542629014)) (lf 12819325083) (lf 15101305037) (lf 141304359002305)) (node (node (lf 127004935774343) (lf 125356540198966) (lf 127004935774343) (lf 127004935774343)) (lf 141300197744817) (lf 8781695141208057757862) (lf 3408169))) (node (node (node (lf 92918464454791) (lf 3490145) (lf 92918464454791) (lf 92918464454791)) (node (lf 62126769446959) (lf 16913465468) (lf 62126769446959) (lf 62126769446959)) (lf 14832771277) (lf 9372026984762365821102)) (node (node (lf 810731505810817156) (lf 123154966773776) (lf 810731505810817156) (lf 810731505810817156)) (lf 1396149973036613654) (lf 52232641470535) (lf 16980599003)) (node (node (lf 319523) (lf 15302156388) (lf 319523) (lf 319523)) (lf 68723570810925) (lf 140202833862863) (lf 141303419248833)) (node (node (lf 101716168335525) (lf 15772155968) (lf 101716168335525) (lf 101716168335525)) (lf 1728707) (lf 136904835899593) (lf 3391797))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa542c4210a09 0xc62543c10d021e 0xc52188c3110d8a 0x1bc439a43198582) (w 0xecc1de82309513 0x2a2e35987348767 0x22c4546c8d51115 0x2a4619982ea951f)) (q (w 0x20d4549c8e110ad 0xbf254bc50b152b 0x226c40885cd0d72 0x217442f879f0f42) (w 0x1e7e21081c90a16 0x234a54cc8e11011 0x2a7643c8a9b91aa 0x70c17c4a9f8e1e))) (q (q (w 0x1fb40d282210752 0x1e3c3c487910f9e 0x1772550c0030f0e 0x1cca551c6c50d9e) (w 0x1ad417d4aa58cae 0x23944088aa78e6a 0x216c42f879d0f42 0x2aae35d85069553)) (q (w 0x237a556c6fd0e45 0x2ac64688aaf91c2 0x1c3c559ca9b1161 0x3a416a4ab58d12) (w 0xb24163814a956f 0x280c1a189a09573 0x2af63ac8aac9577 0x2afe3b8876f13ed)))) (q (q (q (w 0x2afc52a877d1409 0x2b0e35f87229583 0x2b161d883bb0461 0x2702563c5a10b91) (w 0x27ca564c9cd0a42 0x28ca565ca030a42 0x247a566c5250a46 0x2b464978acf8a42)) (q (w 0x14ac5154ad3959a 0x14a45194ad58a5a 0x248a294cad514a6 0x14a4497891f0a4e) (w 0x1bf43af87268a53 0x2b5e1a08aba95ab 0x2b663b287591409 0x2b645418771140d))) (q (q (w 0x2b6e467884295b3 0x2aec56b833d1365 0x2b5e1df815a9577 0x2b5256ec6fd0e4d) (w 0x238443b4adf8726 0x1af2571c8df15c3 0x200245ec7a5117a 0x1d7c50148019196)) (q (w 0x2b9656c8a7f1502 0x2b9e44d88b710b9 0xc42574ca990ff9 0xf2c18a4aeb8796) (w 0x2bbe4998aed8dc2 0x21fa570cae110ad 0x2bbc48b487f9102 0x246419f892e95df))))) (q (q (q (q (w 0x1cc2578cabb1226 0x2bd62828af38d66 0x1cd257bc6fd0e49 0x1d7456e4af98746) (w 0x1f0646787c095bb 0x44257dc8e111a1 0x69c11841118f6a 0x2bf636282ea8f6b)) (q (w 0xfc257fc29d0461 0x202417c4b018556 0x2c1647088ae9607 0x1caa583c0fb1399) (w 0x21d44244b098c76 0x2c2e11084590fe2 0x2c3607a82c505d5 0x2bd2587c0f50029))) (q (q (w 0x1c9a24ec49d093e 0xefc1f7449f8726 0x8843cb87f295eb 0x2c4654585048fe7) (w 0x16c2589c3bf02c5 0x1c041184b158d72 0x2c661228230962f 0x5258dc8d50ffd)) (q (w 0x178a510c9931442 0x8c258ec1dd0dc6 0x189c4924b1f8786 0x1b543ac86ec9643) (w 0x2c9619c86ec9647 0x2c9e0c281870425 0x2252594c6250e55 0x2cb64448b2b91c2)))) (q (q (q (w 0x1732597c6f70e69 0x1fc41104b31965a 0x2c1658288de8fe3 0x2cd639b8b338d1e) (w 0x2c4a59bc1df0429 0x2a2c2834b138b06 0x1e9442b88df1673 0x10b42148a289677)) (q (w 0x2cfe40088d6967b 0x15441c0871305aa 0x232c46b4b4181d2 0x2d1659f87129687) (w 0x1c4a587c0fd161d 0x2ac43884b478aa2 0x2d2e32986a89693 0xbe45a6ca9911a1))) (q (q (w 0x2d3e37883a30e26 0x2d4648a8323122d 0x2d44197833b1371 0x2d461d182f88677) (w 0x189431385bb1249 0x1ffc46a87de96a7 0xa2416981f516ab 0x15042c64b57832e)) (q (w 0x58c0ad84ab16b3 0x2d7620885bc96b7 0xb4a5afc7a311b9 0x2d861c08551168a) (w 0xe742b887571265 0x202442b82f90a0a 0x116456d88a696c7 0x100c21f4adb8cc6)))))) (q (q (q (q (q (w 0x217c5884b65906a 0x20443ce87a111ca 0xe8c2b882f9101a 0x2d9e05f88ec9623) (w 0x23945b4c8cb10b5 0x2be45b6c50516d7 0x15c458886b50d76 0x2dbe46588389623)) (q (w 0xc1c0b14b7190f6 0x70458889170616 0x204c5af871096e7 0xadc49682f916a6) (w 0x7fc48a86ad06ee 0x245c0f383390406 0xe74183826d1262 0x1d343aa86ef0dfa))) (q (q (w 0x61c36b8b731266 0x1bf43a64b5f8382 0x2394465880c96e7 0x2dd639a82f9101b) (w 0x1114030807916cd 0x4040b14b67906a 0x1e9440482fd16ef 0x1ab449684c516ce)) (q (w 0x245c1368265056e 0xcd419481e7122a 0x2d7c578891903da 0x2d7e0e081870dd2) (w 0xa8c5bcc07911d9 0x2dee41a8b67088a 0x1fb45bec8c90f1d 0x16e45904b7f8006)))) (q (q (q (w 0x9e432884030d22 0x22bc5b38b7b087e 0x1314341892b106a 0xe740b14b219262) (w 0x2d9e28587350202 0x1e945bdc85711be 0x1bc42b8841d1642 0x15c45bd4b219262)) (q (w 0x8dc1464b7b8de2 0x1a2438880b50cba 0x20b420686270d22 0x116442087890fee) (w 0x165400e854d0a8e 0x22bc4688445087e 0x2dec3d2883510ee 0x13142b8891b1252))) (q (q (w 0x94432840b58de2 0x85a5bdc5b90b7a 0x2e06328824b04a2 0x2d25c1c7090da5) (w 0x24643b889311642 0x2d7c376849308b6 0x10cc25784a30956 0x175c290891f07fa)) (q (w 0x1b5c20e805d0bb2 0x2d628a89210baa 0x13ea590c3970461 0xbb417886d10e42) (w 0x77458889168e43 0x2e1e0e0841d170b 0x1ffc28286bb05ad 0x1f7c3d2879b10ae))))) (q (q (q (q (w 0x2e260cb81f50fba 0x16f432480350375 0x24545c489250b72 0x10741fe80df161e) (w 0x232c3f04b899226 0x1a440fa8b8b9166 0x16e42de8625031a 0x13842a284fa971b)) (q (w 0x215c43d85050b2a 0x1f743f087a50f3a 0x1c8448a4b8f8ae2 0x7d4492818d032e) (w 0xe3c5904721971a 0x1c825c6c2eb1643 0x61c20e8b89171e 0x175c2ea805d0382))) (q (q (w 0x1cb41e787830ae2 0x244c144858f0d06 0x4041ce8b5a8e43 0x14142858a8b1713) (w 0x20d43d2885711be 0x2e1c3908403087e 0x1bb42c784c5016a 0x12bc25184ab16be)) (q (w 0x148448f83fd0866 0x107402e85d90bae 0x15c439685d50dae 0x2a2205ac5151242) (w 0x215c46f850b1712 0x107421f88350f4a 0x24842b8872d0b1e 0x14e409e81608e43)))) (q (q (q (w 0x210c22c854709c6 0xe9433188a70f1a 0x23945448731073a 0x15c448d892910ce) (w 0x2df44224b878de2 0x31c22c800316fb 0x142c034807309c6 0x20e442d84430a0a)) (q (w 0x1c842608b870f3a 0x246c494890f083a 0x198a063c9210ae2 0x1bc45448731074a) (w 0xc341e08b828e43 0x24ac543891702c6 0x2e0e080891b121e 0x1e3c5c1802303f1))) (q (q (w 0x138c22c88450f22 0x216c282850b09c2 0x10f45c3879d0fc2 0x246c49481c10982) (w 0x10f649885710e5a 0x101c2228b6f170d 0x23443874b89803a 0x237c23a84770f4a)) (q (w 0x229c422872108b2 0x1e2c3c7878d0f22 0x24a427084e31706 0x24c4378872d1236) (w 0x2e1c23a85948e43 0x216c3d2879d10ee 0x142a42dc57110ae 0x2e2442d85050e42))))))) (q (q (q (q (q (q (w 0x15c420e80c7087a 0x247c48989311242 0x12ac257849308c6 0x2e1402e83fd0866) (w 0x24b43bd876d1232 0x1bb40e085c3016a 0x12bc25184ab16be 0x145449083fd0866)) (q (w 0x17642eb8521123e 0x175436b841d00ba 0x31e54f8594816b 0x10f6359862d0a9a) (w 0x2bbc1e586cb0ead 0x246c4878a87122e 0xc52390c1011266 0x216e16486d30e7e))) (q (q (w 0x2a7e3cd88d30e25 0x1cfc36980d902b9 0x5c00a8aef82c6 0x21143c8878f0e42) (w 0x404280843d08b2 0x1384499891b1252 0x2a74389443d89c6 0x2e0e39f81628a03)) (q (w 0xbf2577c4e115dd 0x23443884b4d969a 0xbc440483690f4a 0x6b41808b0f16a6) (w 0xd740f38917059a 0x1b4c1ce826d061a 0x2bbc00a8b830eae 0x1acc27081c1030e)))) (q (q (q (w 0x1ed4176430d8d76 0x1b4c39f816086bb 0xbcc09380d501a6 0x1cfe20d8b7a81ab) (w 0x65c1b482e91229 0x234c2d78711031a 0x1a44458879b1116 0x47400a47b58c4e)) (q (w 0xa243da89250e7e 0x245c0ee830f1226 0x1adc21e830d01aa 0x61c1fe84e10d66) (w 0x175c2ec85d500ba 0x24c449989211256 0x35649684c51232 0xb4a186c11d10b5))) (q (q (w 0x2d945bd430f856e 0x1c145b1443d9256 0x6ac48a8231056e 0x1c423dac92b035e) (w 0x2d8c3cd86ef11a6 0x11041bb82b7106e 0x2e041788061122a 0x2d4c2dd865104aa)) (q (w 0x7040c381d90f6a 0x24ac5bd84031262 0x24b4262843d0f4a 0x6343f281f4887b) (w 0x194441e85bb0f42 0x79c1448223087e 0xc3448b843d1226 0x100c27c84ef002a))))) (q (q (q (q (w 0x10741fe8b7b0e7e 0x175402e81c1030e 0x131449585d70bb2 0x2df422c430d925a) (w 0x1414284856b0e42 0xbfa21ec91b1252 0x1fac5438221073e 0x199c453878d0f16)) (q (w 0x1a44344828504fe 0x1e943d088af1022 0x102421e885710be 0x246c494890f080a) (w 0xf4417c427f898a 0x1a4435886b90e22 0x222c46988b30b5a 0x1e943cd879d1012))) (q (q (w 0x10fc41a88371072 0x9fe31384c504fe 0x245a21ec6b10b5d 0xbb213fc1c104fe) (w 0x245458787218582 0x1f840fa818d032e 0xa2434888b30f3a 0x189c13f81dd1226)) (q (w 0x131406a830d124a 0x1d844988919125a 0x2d449987590eca 0x128c2558b5f0dda) (w 0x10cc22d8493095e 0x148448f85151242 0x1b5c2e1841d07fa 0x175402e81c1030e)))) (q (q (q (w 0x141205ac5d70bb2 0xb0c11840d58ae2 0xc3632385b884ff 0x16c23c6c2b705f1) (w 0x1e5c3ca479d832e 0x37616280dc8f2b 0x8c23cbc7030da5 0xbb417583c1049a)) (q (w 0x1b4a3dac2c10632 0x21fc2ca47e1858e 0x2a1e20185b89117 0x204442fc88110bd) (w 0x49e069812695df 0x8c25a9c19703e9 0x1bc43894b5f858e 0x2d960c682d696c7))) (q (q (w 0x2df60b880bf11e9 0x2e064ef862713cd 0x1a9c251864508d5 0x27e2322c3fd0d5a) (w 0x189c2dc89c706ee 0x2e0e38787130c4a 0x1a96356824b0d49 0x27d2286c50d0ea9)) (q (w 0x1d541df8b8582e6 0x145429084330956 0x2df25c3c05d07fa 0x79c101820502e6) (w 0x1d541368307077e 0x10cc25784a30956 0x13f402e818707fa 0x176429086ed170e)))))) (q (q (q (q (q (w 0x10ca102c6d70baa 0x80c0f34b7d8a42 0x81405a4b8784ca 0x2e263828230840b) (w 0x2e125c7c3291709 0x2e3c0c381e7067e 0x28ec0cb89c2971f 0x6344fa85bb066a)) (q (w 0x1f940fd81f90512 0x1314222883d0f42 0x26a4520865100f6 0x88c13281d90d5a) (w 0x28a422d84a3171e 0xff451f85210866 0x176402e81c1083a 0x28ee2ea870b0bae))) (q (q (w 0x215c285810116b5 0x1ec22288350f4a 0x2e3e2c7841d098a 0x142c5c8caef05f9) (w 0x27625c9c10b056e 0x267c5c78b958a42 0x10742b88b93172f 0x11143d1883e9733)) (q (w 0xbf4262807b1026 0x148408582b7146e 0x10745cc89b713da 0x2e6e2b88b8e9733) (w 0x2e64564899d13a2 0x2e762b88b929733 0x1ab453e89e71396 0x2e6429084330946)))) (q (q (q (w 0x79c137826d04ca 0x10741fe8329066a 0x2e7e02e81c1030e 0x2e864f38b111401) (w 0x148421984a30d5a 0x26825d1c41d07fa 0x2e5a5c7cacb171e 0x9945d18b8f1622)) (q (w 0x10740f3826f04da 0x15c402e81c1030e 0x2e5e3178710971f 0x148421984af16b5) (w 0x2e9e2c783fd174b 0x1745c783070616 0x17542ec8a3b173e 0x2eae440883c9753))) (q (q (w 0x7ec2228bad8fca 0x281a5d7c289098a 0x2e7c5d48bb182e6 0x2e7e51d85d50bb2) (w 0x26ea5d1cba314f9 0x15c40b989d31726 0xce419f8ba99762 0x107451d8b9f03ba)) (q (w 0x1e8c3df4a3b8382 0x2d428a8a3a8f7f 0x175436b86ed040a 0x1e443c78002840b) (w 0x1e463d28b028f1f 0x28ee136826507d1 0x2c0e136826507d9 0x1a9c35684810ca5))))) (q (q (q (q (w 0x2ebe03d8bae973f 0x110a5d8c4b90d59 0x1fcc4564bb380f6 0x7845af8314976b) (w 0xb041744b5f830e 0x1f9e3d187e6976f 0x1e8c4094bb983f6 0x2eee16280149027)) (q (w 0x26c25dec1d90461 0x26844d6877b0c4e 0x2f062628444977f 0x1e8c4034bc380f6) (w 0x201e15483e68f47 0x1c3a5bfcb7f0441 0xc8c3904bc58c4a 0x2f26262843e978f))) (q (q (w 0xbe23f6c7ed0441 0x1ac42d64bcb8d72 0x21164228458979b 0x2eea5e7c38b0461) (w 0x2eee17882eb035a 0x188c365835b06b9 0x22d645b88b486bb 0x29ea5e8c69110fa)) (q (w 0x29f25e9c7590ec2 0x2f4e5e98a830eda 0x2f563ff88d50f71 0x2d4a5ebca8d106d) (w 0x1f9c0fc4bd98512 0x280403d8bc1107e 0xbaa5edc9f31342 0x9341754bdd806a)))) (q (q (q (w 0x1dc419f86ec97bf 0x2f8e45b883a97c3 0x3641664be58f76 0x2f9e1918bb681b3) (w 0x16ea5f4c3230631 0x6545504beb8c92 0x2fbe0b4893e97db 0x1e1c0014bf182e6)) (q (w 0x65c5f647878f12 0x2fb645b87e28f13 0x2e442844bf38f76 0x2fde08582b717eb) (w 0x216a5fcc1010a15 0xd400a80d10196 0xb041918be705d6 0x2e263118b8890b7))) (q (q (w 0x6340cb85bd13f1 0x2ff637e874e97f7 0x276a5c3c187170d 0x27d25ffc9f50652) (w 0x30065038515171e 0x2902601c3fd16f9 0x2cf435689a9175e 0x2cf620e84a3085a)) (q (w 0x2cf4602c5151805 0x17542ec805d0382 0x2ebc51b4c07816a 0x10745c789b71813) (w 0x2e8c5c7c4fd0382 0x148421984a30d5a 0x2ff46008c0709fa 0x9b413281d903c2)))))))) (q (q (q (q (q (q (q (w 0x176402e81c107fa 0x2e8e2ea86d7016a 0x98c33183a11769 0x2d25dac7310e6a) (w 0x2f5416b4c0782e6 0x26dc2908c089817 0xc2c27e8ba69813 0x2e8c0f3830717fa)) (q (w 0x1754376805d030e 0x2f6a5d1c6d70bb2 0x26ec4fc8521032e 0x128c2194ba79342) (w 0x30361fe86ad0a42 0x2e4c5b9857114f9 0x279c4e584330956 0x303420e83fd0a42))) (q (q (w 0x2dcc5d44c0f89fa 0x10741fe84330956 0x77419c852109fa 0x176402e81c11746) (w 0x175436b86ed016a 0x2d428a8b849747 0x30345204b859746 0xa0c3c44ba3981e)) (q (w 0x7e40818107074e 0x1f9417e82f903f6 0x20f43d287a11012 0xadc03d8bc1106a) (w 0x276c4e18a29148e 0x282c4ba8a3d1352 0x1e8615b82fc8f13 0x14845d18b990f11)))) (q (q (q (w 0x9b45fe841d0a2a 0xca45c381e704de 0x1bb45c28be1066a 0x1740e081870dae) (w 0x1e2605a85d90baa 0x29044d48baf1451 0x1c643f04a4193ea 0x2fac2dd84ef0462)) (q (w 0x2e9c5ed818d17f6 0x1db43b889a11376 0x10cc23281730a42 0x10741fe85150a42) (w 0x1740e081870dae 0x2d43c485d70baa 0x28fa38cc1e103ba 0x2e164f289ff1622))) (q (q (w 0x27d25ccc51513b5 0x5cc4e989bb173a 0x107438c85151747 0x1e243b880b50382) (w 0x1c640b98ad88e33 0x1c6605a87890e16 0x76419c8b211775 0x29dc6048ba7830e)) (q (w 0x70420e8ad917a6 0x17458787590e16 0x10ca5d4c3fd030e 0x2e825e9c3fd0a2a) (w 0x107413681e11736 0xb045c64b9b8382 0x27625c6c18703ce 0x7845cd8acb1622))))) (q (q (q (q (w 0x10b452086e9171a 0x10742908bd3095e 0x1db43ac87710382 0xff40c3805d161e) (w 0x2d43c487191752 0x14845174b8d83da 0x2e344ff8a6f175e 0x1dc405a81c1083a)) (q (w 0x2682517c7890eda 0x14545c24a6f82e6 0x28bc53781dd174e 0x1dc438c8b0f1752) (w 0x61c20e83fd0f12 0x1c6605a805d0382 0xb1427d802d0029 0x91c17682170da2))) (q (q (w 0x1e265878bbb034e 0x1b4c0d684ed0029 0x1e2413f8b0f05da 0x116c23184650ace) (w 0xd7428a85210866 0x1b5c0ec83391776 0x17458785d70baa 0x24e213fc3fd030e)) (q (w 0x1aec17e435d82d2 0x1ba43aa47898a12 0x1c642ec86d70e12 0xff421984ab08c6) (w 0x106c2de4a2f80ba 0x2e365c78a7a970b 0x1e0c52082051802 0x545c286530d52)))) (q (q (q (w 0x28bc369875709da 0x107419a82db05c2 0x17642ea81c10dae 0x9fc0c380b50bae) (w 0x8ac111858f0e32 0x116c0f0826504da 0xff421984ab0946 0xb6e02e822d0a42)) (q (w 0xb14354c14b02c1 0x12ac2318b0f05da 0x1aa2517c3fd0866 0x12ac23186d309da) (w 0x28bc16f83fd0866 0x9bc136852105b6 0x61c02e85d70456 0x1aec2844a418dae))) (q (q (w 0x202442b8788971f 0x1d840b98bda8f13 0x63452087090eca 0x107416d86ed145e) (w 0x17540e081870dae 0x163c38c827f016a 0x118c136826f0456 0x8b429083fd0866)) (q (w 0x5cc4e942db80ba 0xb6e28a82da945f 0x300459e8c0d1719 0x1b5c37482050eaa) (w 0x1c642ec85d50382 0x1741fe84330956 0x6e45a54a41816a 0xb143ab80150f06)))))) (q (q (q (q (q (w 0x1bb417582f10d96 0x17642ea86d71482 0x1c6413f8187161e 0x99413682230b1e) (w 0x128c22d82db03c2 0xff428a84330956 0x290602e822d0a42 0xb6c520833507cd)) (q (w 0x2fc216dc26d04ca 0x10cc23282310716 0xbac12685150a42 0x79c19182c1178e) (w 0xff4587827f05b6 0x2d402e81870b1e 0x42c3c442db8e32 0x9541ad839888cb))) (q (q (w 0x2cf61e587569483 0x27aa5a5c19703f1 0x300a5c6ca45173a 0x2d044a24b9b80ba) (w 0x2e3437882b7173a 0x70405a87190a2a 0x100c5e44b41883a 0x116c2148b7b13b2)) (q (w 0x20d434189e5083a 0x175402e83fd16fa 0x2e924f2c7190bae 0x142c5448101073a) (w 0x10741fe885711be 0x276c2b8872d0b1e 0x2df603080be93b7 0x1a4422288f304f2)))) (q (q (q (w 0x10a44ec84c502e2 0x2e045cd84af0946 0x1e9441a88af13ca 0x2e3402e868313b6) (w 0x10740e080b50e32 0x2e8a4edc5151682 0x2d044ed89e70ef6 0x2d40e0841d0a2a)) (q (w 0x1ad438949db85b6 0x1ffc46989e585aa 0x14545cd479b8f36 0x27b43b28a2e8fff) (w 0x16ea469c9db016a 0x11044fc812d16ca 0x1c3c20186250c4e 0x27cc26285911706))) (q (q (w 0x20d446887ff0852 0x1acc3c487a50ffa 0x10745fb8b930216 0x2d42eb85d50382) (w 0x1c6450282b705b6 0x2d9628a89f49683 0x281c3b08a011682 0x2d0646989db180e)) (q (w 0x634220812d05ad 0x298c5bd85bb0806 0x234438786250c4e 0x1e243d287fd106a) (w 0x42c26286b30b22 0x291c51b8bf71726 0x1ffc22d842d0852 0x1dec56c8a7714fa))))) (q (q (q (q (w 0xadc5a083cf0eca 0x70420e89db11a6 0x1c6405a85d70baa 0x20d45e189388883) (w 0x40428588570f4a 0xedc5ad47a5883a 0x25142b889430f4a 0x10cc257816912ae)) (q (w 0x25442c7805d07fa 0x1dec28a852102d2 0x11040ee80b50eca 0x1e945f880b48f4b) (w 0x26a42b889b68f4b 0x13b416486d290af 0x239442e8b6691a7 0x20e441d88cb116e))) (q (q (w 0x272c37885711786 0x26743b2877b13a2 0x270c4e789bb1382 0x2d420e8c070f4a) (w 0x12bc25582db0e32 0x58a3d2c429085a 0x2aa41ce8161024e 0x1d944e885710a16)) (q (w 0x49e4e189b90216 0x26ea41dc3c50ead 0x774220812702e6 0x2d402e841d0f4a) (w 0x10b425784ab05b6 0x11060b98a04824f 0x2e345418755077e 0xca422047a58382)))) (q (q (q (w 0x81437689cf0f4a 0x1b5c255842d024e 0x2d42ec85d5083a 0x17460282db0e32) (w 0x236c40289e4816b 0x2d629280b4824f 0x1f72102c0850175 0x110640482db91c2)) (q (w 0x1c3a38cc0610889 0x14b421947a58c4e 0xd941b186d29013 0x2026255880886cb) (w 0x273e317837f0e21 0x16524e8c4c10b29 0xf0c3ab49db95c2 0x61c115870503ce))) (q (q (w 0x20ee382883a8787 0x2362058c26f0161 0x1ad43f18711116e 0x189c1bb8b5717b2) (w 0x28de1c88bce93cb 0x216c1e1824d0731 0x1b5c0c381dd178e 0x17642eb805d07fa)) (q (w 0x154406343c38eca 0x1cc4582868a90b7 0x2b6632e827d14ef 0xff428688090ea9) (w 0x2b862958a569013 0x1bb4197834303cd 0x61c570880904da 0x12ac602480980ba))))))) (q (q (q (q (q (q (w 0x79c136875515c3 0x29225a0c05d030e 0x1c4431286270b76 0xddc3c488e111a2) (w 0x28e44e289f70216 0x14745abc92313ba 0x14745284b67883a 0x2e0e28e8a549703)) (q (w 0x2e243228b8116ce 0x188c37787030dfa 0xb52322c1870382 0x2b843a64ae995d2) (w 0x2c9402e8b870c8a 0x2d040ff833f03b2 0x17542eb85d9016a 0x16e20ffc5150dae))) (q (q (w 0x29444f28a490c96 0x26ac4e289f714aa 0x113422485270d4a 0x2e24255846b0866) (w 0x1d3c3aa86230e06 0xc1c1918bfd0a1a 0x7fc0ee81e10652 0xff436b81870382)) (q (w 0x17642eb85d500ba 0x175436b86ed016a 0xc1e28e8a5683ff 0x176405a880903fe) (w 0x1bb20ffc6d70baa 0x121c2dd444d8646 0x2d4183450d8b7a 0x27945bd8a48860f)))) (q (q (q (w 0x4bc06f83c3138a 0x295452785d70baa 0x1eec255845b0eb2 0x110c20187e3116e) (w 0x27743f28881107a 0x7ec3ee88e108ca 0x1d944fb828900f6 0x10a4515876114a2)) (q (w 0x1494491842d1472 0x1d8c05a81c1083a 0x58a1e1c1ff060e 0x27741e181010796) (w 0x7ec3ee88e108ca 0x10a451c8a2b00f6 0x70425584af085a 0x1d845288289083a))) (q (q (w 0x1494491876513ee 0x2d40ff83070ec6 0x6345ab43c38ffe 0xadc5fb82d30d66) (w 0x1ff44fb89c506ee 0x248c085878911c2 0x149413f89dd1472 0x175c2ea841d0382)) (q (w 0x29543b08a510eca 0xf0c4d581dd0eb2 0x2d40ff83070ec6 0x238444441ff8a2a) (w 0xc1e35c85ae84ff 0x120435343c385ae 0x1ec0fd44298d5a 0x142435b85c8885b))))) (q (q (q (q (w 0xfac14b8a3688cb 0xa8c1d9452787de 0xba22ebc3eb07e2 0x92c39286cb048a) (w 0x1a9626484448c8b 0x1cc23b1c0a7017d 0x9fc46f47898cae 0x1f8e599873084ff)) (q (w 0x1bb23ffc8cb11c9 0x1de636b85ef0ef2 0x1b5c2f485a50bc1 0x237e33a82309013) (w 0xfac13582470565 0x2d0c44649e587de 0xb045ee8be695c3 0x2d0608f8a209667))) (q (q (w 0x2d0e1f8824505e1 0x23ea5abc4eb0295 0x1d425b3c07b00ea 0x2bec44a4b878b06) (w 0x189c2e5871115f7 0x6f41744b8d8b42 0xc5a5cdc2270586 0x19fa5cec05b00ba)) (q (w 0x19845854ba1895a 0x1adc2e64ba38cbe 0x2c3e1fe8b0e974b 0x22ca5d3c5a50bb9) (w 0x22643458ba99196 0x2eee457868e975f 0x2ebe3138baf0b95 0x2e3637886571719)))) (q (q (q (w 0x2ebe2d08657175d 0xfba5e4ca8f0d15 0x3ec1764bcf8532 0x2236465888c97a7) (w 0x1c925eccae10b5d 0x1ffc44c4bdb8c4a 0x1f8e37887e28fff 0xfac1f882a51589)) (q (w 0x226e45b889a97bb 0x1c4216dc2db1129 0x10742f248958c4e 0x1d3c2e9831297c3) (w 0x22dc4474bf78772 0x20e65d48838911f 0x1e426484470d22 0x300613283ee9753))) (q (q (w 0x300e1c88a37158a 0xfac1f882a31589 0x301e0538276980b 0x28dc6018ac5052e) (w 0x8c2601cc050722 0xfc41d783b5054a 0x10742f04c0987d6 0x7841894c0d8382)) (q (w 0x30461d78230981f 0xc4a609c5610e55 0xbc260ac6e10772 0x1c9260bc0290056) (w 0x99c58c4c198c76 0x306e02985e09633 0xbac17882c31631 0x20f42224c1d87e2)))))) (q (q (q (q (q (w 0x2acc348483d9102 0xf8c3b14c1f8e1e 0x3086363874e8ec7 0x111a611c6cf05d1) (w 0x13242234c258806 0x30a636782ec984f 0xa615c26b0e9d 0x1bc460f47958f2a)) (q (w 0x30b612585be983f 0x28da617c079088d 0x30041894c318532 0x79418b4c01876a) (w 0xfbc1da8a369867 0x10842e74c3587e2 0x30e605180be986f 0xe6258fc3c9163d))) (q (q (w 0x6e41764c3b8456 0x30fe1388312987b 0x1b8437e83c90e9e 0xc6413683169883) (w 0x20e42224c438582 0x311626486570d1e 0x303a623c5a10b95 0x2f7c1764c0f8dc6)) (q (w 0x312632b868a97bf 0xc4a414c82b1051 0x9bc0b1482b873a 0xc42625c3c70622) (w 0x2c7c18c4c4d84ca 0x10842d085cc989f 0xac612282b098a3 0x313a3dacc430f69)))) (q (q (q (w 0xa2c4964c4f8dc2 0x1b8418c4c5391da 0x310459043198772 0x2e243a74c418582) (w 0x14402a80b898ab 0x316656283ee98af 0x226262dc0590625 0x6245e948999196)) (q (w 0x103c2dc4c5d830a 0x9ac5c44c5f8c7a 0xe541c6823098c3 0x88c115839a98c7) (w 0x318c1358bfc98cb 0x31a6365874e98cf 0xfba635c5a50bb5 0x1112626c3b5189a))) (q (q (w 0xedc1884c6d952a 0x2d265a48a8898df 0x1d42638c6f10e65 0x1ad437782fb073a) (w 0xb0408c8aec98e7 0x30d46188c0898eb 0xe4415283f09863 0x31e636385be98ef)) (q (w 0xf143a84c7b8e46 0x1c9263ecb890462 0xbac60e86cb0c3a 0x1d5260ec39307d6) (w 0x6f23a9c7530d7e 0x2c23aac031049e 0x6143aa40b180aa 0xb360c482cc8eab))))) (q (q (q (q (w 0x1a02311c6230e11 0x187c33d46818c3e 0x19f630f867c8cf7 0x10ca2d3c4010b4d) (w 0x61c0f3443387fa 0x7ae0c381ea83cf 0x19fa0f4c18703d1 0x1874327467f8c3e)) (q (w 0x194630e86508c9f 0x6f230ec61d0ca5 0x6140dd41bd830a 0x6fe0c281be8377) (w 0x362329c6db17d1 0x1b6c22640d986c6 0x113638e8a4086c7 0x31d218cc31d0631))) (q (q (w 0x61458c47098642 0x2c6630f8ba09483 0x18da31cc6150c71 0x5fc0e946378c2a) (w 0x7460bf81d083a7 0x68a206c3f30819 0x185c33241a382fa 0x102e1f9840a8ccb)) (q (w 0x198a333c6170ccd 0x18642d146638c2e 0x6960be81a48b47 0x1912599c3231665) (w 0x1b8c5af4645872e 0x2e6e1178b9a96bf 0x2ea224ec5770939 0xf8c6334ba18516)))) (q (q (q (w 0x2fa63708bf69753 0x2a825d1c6171745 0x1e4c0014aa182fa 0xe3c580028f27) (w 0x12a012c7990049 0x1eac064404b8f4e 0x1e663d680c88f17 0x882064c7af0191)) (q (w 0x1fac11047a78fd2 0x8863f782208f57 0xd4a121c7f50485 0x210422c4353902a) (w 0x1ebe42184588f5b 0x11623f4c84708b1 0x212c22c47eb9092 0x11ee426847a88b3))) (q (q (w 0x12823f7c84f0941 0x214425047f590a6 0x205643185388943 0x14e2420c8650a71) (w 0x219c29c484390d2 0x211e44285a28a73 0x1af22d1c8870b45 0x230435e4849917e)) (q (w 0x213646386bc9097 0x1af2427c8c50d79 0x23843c546bd9186 0x1fbe47087ee8f17) (w 0x9240ac8e11029 0x23543cc402591aa 0xd4e46a83528f33 0x2122420c8d51081))))))))) (q (q (q (q (q (q (q (q (w 0x22dc121484991aa 0x1fd645b87f48487 0x1ef2425c8cb1095 0x220406447bd9102) (w 0x11ee440847a8193 0x1e9a421c8811085 0x23343d647a7919a 0xe46780028f5b)) (q (w 0x1eba3d5c8cf0f55 0x23243d947af919e 0x1f4646487d08f67 0x20ba3ebc8c90fad) (w 0x2324423482f9192 0x8864558220908f 0x1f0a3f4c8ab0fd1 0x21d441847c390ea))) (q (q (w 0x214643a88549063 0x1faa3c9c8750f25 0x208c3e247eb90ea 0x1f6e41187da8f8b) (w 0x1fea3e6c8230f99 0x118400a47fb9046 0xffe1ff801488c3 0x521fdc3fb0029)) (q (w 0xff400a482392d6 0x1006200801487fb 0x5222ec45d0029 0x269400a446788ce) (w 0x215650a801490a7 0x52431c9f10029 0x287400a4865944a 0x21a6506801490cf)))) (q (q (q (w 0x5243ac9d70029 0x247400a48819432 0x221e5088014910b 0x52455c9bf0029) (w 0x250400a48b791f2 0x4e009846a802b 0x11aa45fc96f08d5 0x3c23540098012)) (q (w 0x11ae4c588be801f 0x3622d3c18b0b4d 0x5ec41140d98312 0x10060c584009047) (w 0x211a2d1c1830b45 0x256c42948478306 0x21564bf885490a7 0x2192431c96710c5))) (q (q (w 0x263c4334865932e 0x21a64bb886890cf 0x220243ac96310e9 0x244444248819306) (w 0x221e4bd8886910b 0x22da455c95f1155 0x24dc00a48b791e2 0x22fe5af8310802b)) (q (w 0xf0a1ebc3d71751 0x65c2d943c3832e 0x65c58a82d29183 0xaec15c8b7e9187) (w 0x231616c82d5032a 0xbb45ef802b0379 0x2c6c54688c2918f 0x3c0098a209187))))) (q (q (q (q (w 0xb4a464ca730012 0x1e8c44688cb860e 0x189c38888dd11ae 0x1b8c2f048cd832e) (w 0xbea46ac1dd119f 0x1c9a470c8eb1026 0x23e632788f184aa 0x24764e084211391)) (q (w 0x142c27284230f1d 0x6b417649418a0e 0x23e647c872292c7 0x132c0fe8b8b0d21) (w 0x91c63044cb80ea 0x132e14584ca92d7 0x1ac4401888f0b5d 0x189c0cb88cd05a6))) (q (q (w 0xf5c1de83ee92df 0xa8c60843d798c6 0x262e1f883eb052e 0xa5c4d2c3b507dd) (w 0x13ea4dfc98b18c6 0xf5c1f549d78806 0x233435a896e87af 0x179432a8732919b)) (q (w 0xba24b7c6c70dde 0x2e6c16189f1806a 0x19141338231141b 0x284660e83f107d6) (w 0x2a6c2d786b10e1d 0x13142234a15951a 0x2876128864e9433 0x1c9439382e90916)))) (q (q (q (w 0x2c5a512c6bf0d8a 0x2c5e39587270496 0x2d7e0e281cb16fd 0x28425cdc6fd0ea1) (w 0x9440de4a118726 0x1b2c17482eb006a 0xbaa5d4c72b0e4e 0x8c2506c2c3141a)) (q (w 0x1e3a5fbc2a3052e 0x7242e541038206 0x2cba608c5a10cae 0x3140a0456d8ada) (w 0x5060e48c46818b 0x2cbe0bf817d03e9 0x264c5398bf7120d 0x1fac451863898c3))) (q (q (w 0x228e15f82fa8c73 0x27b2633c3b70629 0x2eda63ac3b7077e 0x122c3274c7f863a) (w 0x1c043934c818e4a 0x288405181629907 0x321e12281bc990b 0x254a644c1c90b99)) (q (w 0x122c3934c8b82d2 0x122c2ae88c8991b 0x323e37e8af70e4e 0x1722648c0e10f25) (w 0x218a649c5a10cae 0x3256004800f0026 0x2e6a64bc1c705f9 0xefc1f64c998ebe)))))) (q (q (q (q (q (w 0x327618e83e69937 0x327264fc31d0629 0x16bc4be4c9d876e 0x40a650c17d0306) (w 0x2abc5534103820e 0x41e44188771026 0x284c51186270b59 0x29d2553c3f307f2)) (q (w 0x328e30a861b0e22 0xe12652c6f11129 0x88440f4385902e 0xfb240bc34f075a) (w 0x186c3874ca7873a 0xdcc37a87129953 0x2d060928b409957 0x1cca656c55112a5))) (q (q (w 0x2bda657c25d04be 0xb041a44cb18ebe 0x326a659c2f105de 0x1e9c3fb4c9b8ed2) (w 0x842d94cb5851e 0x102c3ca8832996f 0xb0418e82ea9973 0x301e1e38c069977)) (q (w 0xa3a65ec3cb1735 0xfcc5d9428f8fee 0x18642d74cbf87ea 0x330635c85cc8c33) (w 0x330e12e825b05fd 0x32a2662c25d05f1 0x2f343874ca98c2a 0x1732663c63308de)))) (q (q (q (w 0x96c6234047808e 0xe4c65d4cc984be 0x11e02280469997 0x16b2666c6690d59) (w 0x1ec0fc4ccf8b42 0x32de0cc8cb699a3 0x334e26084bb1089 0x335618e8393176d)) (q (w 0x48e37281230635 0xe4c17786cb0e4d 0x186c30b873099af 0x336e334875299b3) (w 0x16ba66ec4e909f5 0x1ec2224cdf8b3e 0x186630a861899c3 0x338e31a82370e21))) (q (q (w 0x111264fc2c1193d 0xdc1fd4ce58976 0x18d421e8ce299cf 0x33ae00f81f899d3) (w 0x2192676c6e5193d 0x2fcc0fe4cef81fa 0x339e0c28ce697e7 0x198a4ffc9ff1929)) (q (w 0x1be439948a99152 0x2a426980bc992b 0x19b40f085dc99e3 0x24007886899e7) (w 0x111a51fca3f0026 0x1b1c3ab4b7196e2 0x33de0e081f899eb 0xa9414c83b318a9))))) (q (q (q (q (w 0x10242214c558ed2 0x33ee2b288c899f3 0x11bc3878ae10b59 0xabc1f64cfd8c66) (w 0x50424d85cc99ff 0x16ba680c1c90b42 0x19543984d038476 0x341e1ad8a0c9a0b)) (q (w 0x322a684c7010e49 0x2ccc0de4d0b8a2a 0x1772686c323176e 0x1d84334874d0d8e) (w 0x1b1c2ed4d0f8bde 0x343c33480b50e9a 0x227a687c7610bde 0x1e443ee4d119026))) (q (q (w 0x344e3ac8af68f23 0x1d5a68ac6270d21 0x9cc51b4d17895a 0x300e6028c030a4e) (w 0x346615282990461 0x346e0c4818505d1 0x165268ec6cb05d9 0x1bc40634b7196e2)) (q (w 0x209454c82fa9a3f 0x348e379870e9a43 0x17842ed827103cd 0x169e31085a69a4b) (w 0xbaa310c73d0da5 0x9cc33e473d93e2 0x349e6468d1293e3 0x188a5edc36917b5)))) (q (q (q (w 0x7bc345453d8a7a 0x34a645a85af188e 0x1c5a695c6f10e61 0x15945564bd997b2) (w 0x29c05e4d2d8c82 0xf343a74d2f8536 0x5a44a24d318ce2 0x16b2685cd0b1a67)) (q (w 0xbf2319c4050c66 0x1fb43c98103039e 0x10fc5044d358fe2 0x2f269bc3f507e6) (w 0x177269cc0bf004e 0x1b5439685db03fe 0x34ee1bb871083ff 0x2f405f80270139))) (q (q (w 0x34f60808310804f 0x1bc455a4d3f8382 0x1bc453b4d418cae 0xe445a14a778cae) (w 0x2ff25a1c76b0766 0x1dcc3914d438dc2 0x351e31d87229a8b 0xf5e1dc86e107ad)) (q (w 0xe346318d191349 0x1b8c6194d499812 0x1b743348c549867 0x31162108c449a97) (w 0x141a60dc0511835 0x1a646584d4d8d66 0x2ff43388c6307d2 0x1bc454f88e28d33))))))) (q (q (q (q (q (q (w 0x353e2a883811512 0x2ff21ebc75f07ad 0x1dd46a44d518ebe 0x31dc1d983ea9a93) (w 0x355657087169aa7 0x6f26abc76915e9 0x1ca26acc2ed17be 0x92c3944d5b8c92)) (q (w 0x357e27584fa9abb 0x16ea5d2cba51509 0x1bb26b0c63f036a 0x17bc3764d638dae) (w 0x17726b3c6d71acb 0x16ea05ac5db016a 0x17e43764d698b4a 0x16e26b6c7611ad7))) (q (q (w 0x18946b7c5e90b4a 0x30fe1398c3e9ae3 0x194a6b9c1e51011 0x316e16086db18b6) (w 0x142a6bac76d1ad5 0x31a460a4d778842 0x7a2634c1e10cea 0x169405a4d7980b2)) (q (w 0x1bb26bdc6d70bd2 0x1cc26bec6d70bd2 0x1a841f44d7f8cb6 0x41408487948d43) (w 0x360642284591282 0x1fba6c1c24b07d1 0x2a4c32d841f093a 0x2b9c2e4449d955e)))) (q (q (q (w 0x35d26c2c50b0fdf 0x1732561c63b1586 0x2c143444d8795ce 0x362636a8b9a960b) (w 0x1d426c5cbf707cd 0x1dc6224d8d8eca 0x364603b8c269b1f 0x11965498b2b08c9)) (q (w 0x1cca6c9c8350889 0x16842d74d958ffe 0x5fc0c082f89b2f 0x366e08585089b33) (w 0x1b4a580c3311601 0xddc4664d9d8b4a 0xbac1628ce69b3f 0x5cc4f74da185e2))) (q (q (w 0x36866d084fa9b47 0x36962b883a31551 0x181450b8c891345 0x10fc2628a1b0bde) (w 0x2f8c1fc83f307ea 0x19546bd4da79136 0x36ae292891a9b53 0x1d4a6d6c771093d)) (q (w 0x9d40b14daf8ce2 0x13642ce4db18ea6 0x1b74334874c9b67 0x36de2bf87529b6b) (w 0x1d4a6dcc2510375 0x162c3a94dbb8b06 0xe543924dbd8cde 0x282a6dfc6490dfa))))) (q (q (q (q (w 0x1bf46984dc18a2a 0x370e3d188929a63 0xbaa6e2c7fd05a9 0x1d646c44dc7866a) (w 0x37262928a1e9b13 0x372e401888f0b61 0x213a57cc6f115f1 0x2a3c344484f90be)) (q (w 0x192c0dd4dcd8b5a 0x110c54a8d9a9b9f 0x368e19f8da29ba3 0x2a9a6e9c6c703fd) (w 0xfcc1fa843f17ae 0x1d344f88750954f 0xfdc1fa8d9a8e9b 0x1ab25ebcdab13e3))) (q (q (w 0x195447b8a1b055a 0x172425c84c7098a 0xfe41f983f5087e 0x36ae2b88af891ef) (w 0x1d843bd8a2713de 0x289c51180d516d6 0xfdc1fa87610eda 0x2dae15b82d49447)) (q (w 0x375638085430295 0x16726ebcac507cd 0x18ec6844dd98b06 0x376e12b86509a13) (w 0x127a6eec5a50b79 0x129c3a94ddf8eee 0xde45cb4de1894a 0xadc1d182fa972f)))) (q (q (q (w 0x19426f2c10b1bc7 0x147450f4de784aa 0x20d45498bd69bd3 0x148450484c51a6e) (w 0x37046f48a0f13aa 0x2c460e48b1097af 0x37ae2de84f905d9 0x2c9436b88f7142d)) (q (w 0x27bc15583ee91ef 0x1bb436a8a271b4a 0x204c15b82fb073a 0x369c47b89bd10c2) (w 0x27c442e8be31136 0x28245eb8a1b1446 0x42c6f48a0f0a42 0x368c292891b13aa))) (q (q (w 0x37a450785251236 0x23dc65f89a291ef 0x27544f8885d17c6 0x148450485251236) (w 0x26f619a86ec91ef 0x34c247bc8f71b81 0x23dc50f49d58eb6 0x27c60f6860e91ef)) (q (w 0xc6a504c1dd0425 0x12e42ce4a1b8796 0x2f5e3b98b089447 0x1c8a65fc6e50635) (w 0x34c637e863b0eb6 0xc426d1c76d0dd9 0x1d745564da78772 0x77418b4dc18ac2)))))) (q (q (q (q (q (w 0x37b607d8cca9bd3 0x368a6c1cd8315ed 0x3c41764def8bde 0x1f5c0e94df1835e) (w 0x37d612781ba9be7 0x286a59ec6e11679 0x5141b34a1b8dc2 0xc7c0d787209bef)) (q (w 0x37e60808c6e8e43 0xbf26fdc4f90b79 0x16445ba4dfd9556 0x2d3e1d186f1169e) (w 0xba2135c26b0cfd 0x2bfa6ffc1af0586 0x1b8c1894aff8522 0x380e36e85da9c03))) (q (q (w 0x381623c853108b1 0x178a3f0c6e30fc1 0x2c2a703c6690dba 0x6ea704c3a70752) (w 0x16e41268037806e 0x1b1c706c5bb1c17 0x1db431d8b090e46 0x38462d288d49c1f)) (q (w 0x2400780131109 0x3d406e4e139256 0xd7c0a54e1589da 0x350e58f8d4286bf) (w 0x2a640858aab05f5 0xd541184e179526 0x3866393872304aa 0x1c4400f87951c09)))) (q (q (q (w 0x3816169871305aa 0x2c419381190621 0x5761af815c9c37 0xd7e3788381168d) (w 0x8425a3c0f717bd 0x387604381a9053e 0x384270fc64b0b7d 0x325c0d24e118bda)) (q (w 0x1fb43c987d1021e 0x12d433e4e218fe2 0x1b2c6004e2384ea 0x389e31385ae9c4b) (w 0xf4a714c51d12f1 0x2d441d18a99104a 0x25e2412c18102fe 0x14664ba8d0b0a32))) (q (q (w 0x10846288ae70a15 0x38b629089709c57 0x14744bc85711c56 0x32c4114e2f82fe) (w 0x2602718cb3305d6 0x18242fa89711c56 0x5cc7144e3382fe 0x32c07e88229c53)) (q (w 0x208e08e88229c6b 0x38bc4cc87651869 0x994080832312fa 0x261c51b81e11302) (w 0x6e4411417b82f6 0x259402c851902f6 0x16471a8bc71c52 0xc8c16080591c62))))) (q (q (q (q (w 0x5ec1db831282f7 0x259419186db0582 0x59c49a417b9c52 0x14641db89648a33) (w 0x25d20bdc17b0ca6 0x149448745198a2a 0x5fc21085cc9047 0x389c4be49878306)) (q (w 0x30d64c389810bd2 0x1c3a0bdc17b1045 0x25f43138ca115c2 0x389e32b85ca95c3) (w 0x33460be817f19a1 0x26424b1c0fd12c5 0xf1c188417b82f6 0x2e9e0f08ba69c5f))) (q (q (w 0x141a718c6250b5d 0x3ec60e4af395e6 0x2cbe1448b2e983b 0x1c9271ac6d105d9) (w 0x26422b1c5630c9e 0x42c17e4e378a3a 0x38ee2b88e2a9c73 0x1b5436b89991302)) (q (w 0xe741804e3d82fe 0x266444f8d891026 0x26042b4857118a2 0x38f437685f51c66) (w 0x37aa180c18102fe 0x6bc37686c10d8a 0x42c180897d0c02 0x25e419c817b12c2)))) (q (q (q (w 0x208c71685191c6e 0x37ae08588228603 0x261c44e885f0a16 0x260471685710842) (w 0x1b6436b899912ea 0x38b236cc6ed0daa 0x5cc4b24e3380f6 0x2fb471981f89c7b)) (q (w 0x5fc08582fd101e 0x38ce4ac817d0302 0x208c0bd89610602 0x1b745fe43018a32) (w 0xc044c84e3f8cd2 0xc043ac89908603 0x390e66889589c83 0x2632722c7711321))) (q (q (w 0x172c32b89910eda 0x5fc5a8880f1136 0x39144b281830302 0x1cdc2b885189c8b) (w 0x5fc5a8881311d6 0xe8c71b89790302 0x2584180877112ca 0x206c1c44e4782f6)) (q (w 0x23ac2b6816d0fd6 0x5fc5a888251026 0x25a410f82190302 0x25e438582cf130a) (w 0x5ec4b083a31c6e 0x259465086850c52 0x1db44c6865b0ee2 0x19546bd897d0602)))))))) (q (q (q (q (q (q (q (w 0x86671b89791c8e 0x86444988131b31 0x25843b889650746 0x26044c8830102f6) (w 0x258472089991c8a 0x1cca10cc30102f6 0xe261d18301901a 0x243a40dc7610dd9)) (q (w 0x224c409852d1c72 0x26344be86270b5e 0x6040bf86030bfe 0x5ec4b0818302fa) (w 0x14544ba8219132a 0x2a3444d8c348c07 0x60c0be880b101e 0x30d66f582fc904b))) (q (q (w 0x5ec4b0818102fe 0x2094650c51512ea 0x14544ba8219132a 0x3282412c60312e2) (w 0x261c44f8ca19026 0x20944c685ef1302 0x180c4b8851512ea 0x20964098c348c07)) (q (w 0x189c2d78ca11125 0x8644ca817d0306 0x1bc42b88788986b 0x1b5436b89991302) (w 0x6040bf8e389943 0x36a66d489809b33 0x226c47589870e62 0x37ae2b8880f1026)))) (q (q (q (w 0x36a639887891b51 0x26643788deb05f9 0x1bb4290876512e2 0x8644ca818102fe) (w 0x25d4085851d12f2 0x25940bd89610a2a 0xce4292890f1c52 0x37ae61a897d0c06)) (q (w 0x23944b88899130d 0x1b5c6508b5d1302 0x25f40d78deb0d82 0x25d410c8995186a) (w 0x180c28e89790a2a 0x60c0bf8e269bd7 0x5fc41288ea8307 0x25d40bd89610302))) (q (q (w 0x15c439848258a2a 0x1d944de4e278de2 0x38de29689709c53 0x3664347890f098a) (w 0x1f743f38a991176 0x38a44b28289165e 0x5ec4b08e271332 0x32846f589590c06)) (q (w 0x25d428e8979104a 0x390610c89950a2a 0x36644c38e37121d 0x2cbc3ee8a991656) (w 0x195c4cc8e2912ca 0x2564301817b12c2 0x25e44128ca11bd6 0x265428a89750a3a))))) (q (q (q (q (w 0x25f210cce410432 0x8644c08d7b186a 0x14744bc8e410caa 0x26343bd86d88433) (w 0x14744bc83350432 0x5ee0bd89610c06 0x25942928173121d 0x264428e897902f6)) (q (w 0xcc41c58dfe82f7 0x180e07d813a8433 0x31dc51b83b3179d 0x12b421946d99aa6) (w 0x26424b2c5dd104b 0x2b8c6d449758a4a 0x1a22570cae10b2a 0x3a449a4ae38caa))) (q (q (w 0x2c6c0be893585ae 0x243c0c0817b12ba 0x33447164b2f92ea 0x256459789910fbe) (w 0x25825e7c991065a 0x6040bf8bcf1c72 0x243a5e7cb2f1016 0x26025e7cbcf12ea)) (q (w 0x1b5436b89990306 0x25e43bd8e3c8307 0x1b5c2f787790dda 0x14844b889871302) (w 0x26445e78b2f112e 0x37f23bcc975121e 0x1fa440f83ab0216 0x196c2a3854d079e)))) (q (q (q (w 0x389c57087831512 0x5fc39686f10ae2 0x26144b4821f0436 0x238c42c880b0e16) (w 0x13143768975121e 0x14844b8851d12f2 0x2f3c59788970306 0x86e3bc898d1322)) (q (w 0x86c4cc87651c79 0x2f3c376851d12f2 0x26340c18975121e 0x2cbc44b89910ef2) (w 0x26042fa8e428307 0x243c0c18e2d130e 0x2cbc44b87df12ea 0x19a40ff41839322))) (q (q (w 0x87e16383128437 0x2ca23bcc7a305a5 0x38cc487496986d2 0xca41a0833f12c2) (w 0x15c42108b928683 0x26644c08971121e 0x1b5c290852512c2 0x5fc37686db0daa)) (q (w 0x14744bc817b12ba 0x60c4ca87710682 0xd0627a8d6e8307 0x38f24b0c6c909f5) (w 0x208c28e89790306 0x227c3d189348307 0x25c44be898118a2 0x5fc30486010bea)))))) (q (q (q (q (q (w 0x5ec4ae817d0302 0x2c6c49a417f8306 0x14844b88cd10fbe 0x5f40c0817f12b2) (w 0x1494487817b12ba 0x5f619e83ea82f7 0x2e9a0bfc67118c5 0x5ec4c841818dc6)) (q (w 0x1b841dc8d5082f7 0x208e3b08d648307 0x146210dc5ef0435 0x129c340417b82f6) (w 0x1e2228cc6a70d5e 0x5ec4c847ff8ffe 0x243e6e4891a82f7 0x211a2d1c3f90b45))) (q (q (w 0x123c6ed43f987f2 0x246e1918c5a908f 0x38fa49ac75f1b7d 0x1b5471449598eb6) (w 0x208e36e882292bb 0x343a4b8c2af1935 0x1b5c05a49758dba 0x25e636a8d8c816b)) (q (w 0x2b0a4bec6d71b39 0xcdc6f849818eda 0x261637e8d26866f 0x18e24c3c31d1861) (w 0x11c467e46398c2a 0x1b663b486d8931b 0x26fa4c8c6e318d1 0x1afc4b749958eee)))) (q (q (q (w 0x266611a8ce892df 0x1a6224ec5770939 0x1b042f146998ebe 0x1b546b645df8bbe) (w 0xcde16283368bc7 0x26424c2c7591309 0x17e470749918792 0x2b0e2388cc6937f)) (q (w 0x335224ec4bd0939 0x16843ce4ae1834e 0x5ec0738c909653 0x2d9c5bc891e965f) (w 0x30c0238b7e96f3 0xb5c169825d069e 0x1e8c3c682fd03ea 0x72415b88130fce))) (q (q (w 0x8dc1694b7f82f6 0x1f9c3d18b7f03ea 0x7d25bfc1c9056e 0x72466482630f22) (w 0x30c3c947918282 0x16c417e8021008e 0x2c6c5468a9905ae 0x23dc15b87df0fba)) (q (w 0x7240cb85a105e6 0x6416b404782f6 0x23dc15b87a316fe 0x11dc2054b7f85e6) (w 0x16c42d7801d0872 0x11c0fc8b7f1126 0x7242e687f11062 0x65c15b87910b42))))) (q (q (q (q (w 0x11e0bd81410c2e 0x139e37d84e71099 0x11dc422882f0815 0x102c2738cb88817) (w 0x10e423b823b008e 0x2dfc44985b10b5e 0x185c68082f311ee 0x7e402081f50282)) (q (w 0x5ec2d081c90b9a 0x10e60d082d68817 0x36ca273c75d16e5 0xcb437646fb8ece) (w 0x19ac05a47918db6 0x2136243872a9063 0x14745bfcbf113ed 0x37f25d3c5251232))) (q (q (w 0x2ec25e7ca991526 0x4142844bb18caa 0xb5a618c42109ca 0x1b8465e4c359b96) (w 0x31a6300820e98b7 0x17225e5cbcb0b95 0x326e2d08c918842 0x1caa650c10b025d)) (q (w 0x141a65cc643072e 0x76c1094cbd820a 0x21cc2bc40818102 0x108428445798f5e) (w 0x101431485ac8f5f 0x112427d48738d6e 0xafc17e4449961e 0x4047154b0f821a)))) (q (q (q (w 0x15a451c813b198f 0x29443028a529993 0x33243ab8a57171a 0x9c41368a4b0a2e) (w 0x83410b81c103b2 0x29545158a3715fe 0x2240038a4f1492 0xda416186cb0d8a)) (q (w 0x3ec0d682f10726 0x332619989630a46 0x33461f78a7315fd 0x250c4a28e3b1295) (w 0x33f60b5890699d3 0x34bc5408a5f19d2 0x1e042f886a303d6 0x161446446a38382))) (q (q (w 0x1a8c3ab8ce98b16 0x33441f1820d042e 0xe4c0d68005000e 0x29cc56246a38202) (w 0x2bfc138820c9a03 0x1a8a687c61f146e 0x1b2c3628039082e 0xb0468082c31a1e)) (q (w 0x6b4178839112c6 0x9bc0b046a3800e 0x11a429d853f146e 0xcc27d848d0ace) (w 0x33441f1820d0d46 0x258c68082c30da2 0x6b417883910726 0x17f44234033800e))))))) (q (q (q (q (q (q (w 0x106c5c285bf0072 0x3324019813a88d3 0x148c28b852508d2 0x6b41788c290726) (w 0xce19980fb0112 0x119c1fd856709f5 0xaac305446988ba 0x16c2f2820d0426)) (q (w 0xb14687846900b2 0x30a436281890da2 0x1a8e1c5839305da 0xe4c08b811308d1) (w 0x149409a86a3030a 0x3ec19980330a46 0x13b408b83fe92c7 0x3ec351818512c6))) (q (q (w 0x149429180330666 0x45c2344135826a 0x6bc17681890da2 0xccc07d8135066e) (w 0x180a019c3930066 0x1b4a019c0330666 0x254a09ac7410e76 0xcc045833799fa)) (q (w 0x19d43ab40338a4a 0x8b41488dd688d3 0xcc17881a71a36 0x8c2116c33301f6) (w 0xb0c68d822d14e6 0xccc17881a705d6 0xce29280fb0066 0x294a116c43d1129)))) (q (q (q (w 0xce019843d8a4a 0x237a301cd551b2d 0x187e36e85e50c3e 0x1a8e15b8377169d) (w 0xc423a0c75916e5 0x35fa46fc3b7064a 0xefc5c349638d66 0x332654683c2969f)) (q (w 0x1a24347823b0c71 0xadc69083d28c73 0x18ac5854cd18746 0x5ec2d885af08ee) (w 0x1bdc2ba87309a03 0x15d42bb8b0a9a1f 0x1d7462d4d2182f6 0x1b3636684fa9a4f))) (q (q (w 0x2e8a5dac17b1769 0x5ec4624ba382f6 0x2d7e0bd8b5e918b 0xa3c3c17b0f0d) (w 0x5ec3ca400382f6 0x1e3e0bd878e8f2b 0x1fc23c9c17b0f25 0x5ec3f947f182f6)) (q (w 0x1fb60bd87ec8fe7 0x1eaa3d3c17b0f4d 0x5ec11047ab82f6 0x25060bd89408443) (w 0x32d2585c17b1615 0x5ec40b4cb582f6 0x40e0bd8102902f 0x360269ac17b1a69))))) (q (q (q (q (w 0x5ec7044d5382f6 0x35960bd8e049aab 0x290a0bdc17b1c41 0x248228bc92f0a2e) (w 0x145c6b6c5150a4a 0x35fe36b89e08a2f 0x360658584050b59 0x7426c6c5251259)) (q (w 0x21ba6ccc7930fb2 0x2a8c18b486f8fd2 0x7742f685dc9b3b 0x1e4c3e94da98b4a) (w 0x1b544f641a5834a 0x1d023e9c7910dda 0x131459a47418daa 0x36fe262868e966b))) (q (q (w 0x4c004800f110d 0x1e5422c4dc9949e 0x14ec2588e129b97 0x122c3af8d511736) (w 0x2b7e1c98cb115be 0xefc56f86d5125d 0xea4180878c95bf 0x2132180c1cd0cc2)) (q (w 0x65c16b4485890a 0x5fe0bf8d50909b 0x376e10a802b041d 0x2d5a5dec1871779) (w 0x21ac2ab40db81b6 0x7c0d24b578f5a 0xfb20d2c2d305aa 0x17026f5c2550496)))) (q (q (q (w 0x12543444df1836e 0x4460018110892b 0x21126ffc31f176d 0x30f2702c56f0ad6) (w 0x37a2704c0f70642 0x7045f04de98dc6 0xadc08582fa9c1f 0x38a60f385e49c43)) (q (w 0x10ca716c6e31b51 0x179c2ee4e3380a6 0x38e60cb81fc9c6f 0x2a9271dc1c90f19) (w 0x18bc5854e3d8de2 0x293e28e8a4e9c7f 0x1d3a720c6b91921 0x11a721c7650daa))) (q (q (w 0x38ec16983a70482 0x2cac54c8b1b056e 0x1f7c54685af0fba 0xc52023c5a1032e) (w 0x7d26bcc3131af2 0x108421f4e45808e 0x39265aa81fc9c8f 0x2f3a725c6dd0e9d)) (q (w 0x42c2854e4d8216 0x309603d8c249c9f 0x2fe618d841d17f1 0x16e2728c6270d15) (w 0x212201bc5bb006e 0x10745e04e5389ca 0x395e20d85be9cab 0x354272cc10d0a0d)))))) (q (q (q (q (q (w 0x9042d74d518dba 0x2a2c5424e5b847a 0x391272eca93155e 0x2e92722c1c9032e) (w 0x1f443f64ba58842 0x330417c47d18346 0x1de63bc88ea85f3 0x7f2660c6c505d1)) (q (w 0xe7469e4e5f80f6 0x2a4c5958ba49a7b 0x398e54987ae9cc3 0x293a5d1c5471745) (w 0x253c292892b02d2 0x253e0c682d89257 0xfc2445c88b1139 0x7bc2e54a4f86d2))) (q (q (w 0x399654688991b2e 0x2364595888d1a51 0x34a62d088d111ae 0x324241ec83d1139) (w 0x2da444c8a850d6e 0x399e2b88e2711ca 0x1314734c5710b29 0x1a2c1e88aa49cd7)) (q (w 0x2a6c45788e7112a 0x189c44b8b2b1136 0x2c2a1e8c6f10cae 0x1eda552c62b0c52) (w 0x2aac4704e6d88ca 0x42c57c88e19552 0x2db43c44af98746 0x1adc44c8c9096db)))) (q (q (q (w 0x195c3c48b6d11ca 0x65c1694b6d8842 0x39c61db83ee9cdf 0xb5201ac0350375) (w 0x15c47274e7386d2 0x39d615c82d29c9f 0x108427185750a09 0x39e63d388a09cef)) (q (w 0x111a73dc1c10625 0x71c3c74e7d80f6 0x14c43874e7f8fda 0xefc1f44e818de6) (w 0x41408487949d07 0x3a1e037878e9d0b 0x3a2637a83710e21 0x19743f64e8b9616))) (q (q (w 0x3a3e37887889d1b 0x1e3a748c4790d11 0x101421f4e938846 0x3a5e3d587d49d2b) (w 0xe843f84e9983a2 0x24ac5394e9b874a 0x114422585c09257 0x11460e082fe8897)) (q (w 0x36ea539c4d90d55 0x1ac42e54e9d877e 0x3a7e32b87890b97 0x1a3a750c1c91cc1) (w 0x43c3c74ea384c6 0x1e1c3d880ee9d4b 0x3aa612086909d4f 0x4ba755c4c50b29))))) (q (q (q (q (w 0x349a756c0650212 0x43c3ca4d278b06 0x1bee2c186fa9d5f 0x74a758c6350e21) (w 0x3ace0fc81fd04b6 0x7e203ac07503f9 0x1ddc5d44eb58092 0x1a245364eb78726)) (q (w 0x1b8c3708a6a9d73 0x88440c4ebb862e 0x107c22c4221870e 0x20661bc8eb0870f) (w 0xb0475d8187189d 0x221a627c92b0642 0x2d1c5ef81e501e2 0xc841608c4f1d76))) (q (q (w 0x1fc2627ca4b14ae 0xc9c6d34eb1857a 0xe4c3bb83f09b4f 0x37ce6f987ec9d77) (w 0x24ca75ec70913cd 0x2b7e48a893115be 0x3afe19383b90629 0x8c2760c1e50bc1)) (q (w 0xc5c1d783b5030e 0x33aa761c92b062a 0x7c0fe4ceb8032 0x1f547594ec58032) (w 0x3b2637b84589d8f 0x3b2e39b87350936 0x2a82766c3b707d5 0x2a860cb82b7031e)))) (q (q (q (w 0x179c33485a51c05 0x3afe3708ebe9c07 0x3b3e141827d0fd9 0x133273ac3711ce9) (w 0x1f6c0e944cd90a2 0x74e20f842108b2 0x1d5a3edc33305e1 0x3ad2428c163096a)) (q (w 0xf40fc40418082 0x1060208509008a 0x32626fac0311be9 0xc4a75ac6e10772) (w 0x274a768c189030e 0xdf416c4ed398b6 0x4340644ed5831e 0x3b5e3348e4a8193))) (q (q (w 0x1b742d286691c6d 0x1b841dc87509c6f 0x108c03484429db3 0x3b760e485ce9db7) (w 0x139e36e867509cd 0x228a76fc5e70b71 0x2d0c1f548a3821a 0x6ea5a1c92b0666)) (q (w 0x169476f4ee18c92 0xece49583b29dbf 0x2b12118c92b0461 0x24ac39f4ac59256) (w 0x22fe49588be8e7f 0x2e7a3dac92b0f69 0x24ac5bd4b9f9256 0x28de4958a3696f7)))))))))) (q (q (q (q (w 0x261a5eec92b17b9 0x24ac52049879256 0x2c7e4958b1e9483 0x3012604c92b1811) (w 0x24ac62c4c059256 0x318e4958c6298b3 0x31f2590c92b1641 0x24ac6204c7d9256)) (q (w 0x149e49585269883 0x2842004c92b0011 0x24ac4c54a119256 0x175e49585d69317) (w 0x2fda58bc92b162d 0x24ac0074bf79256 0x4e4958012801f 0x1a6262ac92b18a9))) (q (q (w 0x24ac60146999256 0x34664958d189807 0x352a36cc92b0db1 0x24ac6a44d4b9256) (w 0xf5e49583d69a93 0x26526c5c92b1b15 0x24ac70c49959256 0x350e4958d429c33)) (q (w 0x375a57fc92b15fd 0x24ac5de4dd79256 0x5fe495817e977b 0x22f2495c2bd1179) (w 0x30c0884ee385ea 0x1bd44954111921e 0x3b963bf89869257 0xc42455c0091155)))) (q (q (q (w 0xa243484ee78242 0xe163d383849dd3 0xeca2bccd550af1 0x3c4554eeb8722) (w 0x18fc2dd48ab8026 0x1112776c5fd0356 0xa040bb406380c6 0xf601e84448503)) (q (w 0x158a777c4770d11 0x2bfc58b82190e02 0x3aec58082910c8a 0xebc57f42198726) (w 0x26922b1c3f107d6 0x158c1c68c6315fe 0x19161e68dae8ac7 0x45c056815d02c5))) (w 0x5761bb8716815b 0x37724d2c6b505a5 0x8d41e94b018bda 0x6eec2d3034a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,80273342496796),(18,126033025614159698469126149),(19,7674764365755724210318),(25,1008912431551160473),(26,810742502202318997),(27,71335183677961894102401192),(30,12101424440460527722503),(32,103374078441400680801665031),(35,89767428043307229095829545),(37,125730867955240634914242567),(49,12101424440460527673351),(58,10920688686960572833809),(64,70124486763719268796407943),(86,8191336267255530012807),(88,113260906021007),(90,9187550532977523703905),(98,1270064574820999191),(99,37783433354953239219109968),(100,1062178850868946647605405974547),(106,12618144956902162448454),(108,100067639189659),(109,14161494171),(110,7748447747163028619411),(129,14647012062339038109700),(131,13023973324872827199510),(136,1992356458997481521156),(145,968378385771675814),(147,15790975927630359339028),(154,9482775003198496850098),(160,13208364209366676987945),(174,14020088505352482988085),(189,28317776298909169624835092882556359134184931999748),(190,9445602264933595422873),(191,631425893670518123384773517474),(192,8781695141208258961583),(193,1148557009173881015),(209,10773132750418941878276),(210,51177306242105847302383458256748167174),(221,810742502202318980),(222,1026915284316102788),(223,1026919682631049348),(232,10847144907794660253702),(233,144294679154188313281223648958407906746374),(243,819750800968704134),(244,1035923583082487942),(245,1035927981531652230),(255,9408961004756541432034),(258,7674534665130284777605),(268,633901772974109455108250345634),(269,1148554810352263394),(271,9076653871010986516646),(272,307041168638452088749129302044),(278,940942028867029695485570416676),(280,102266259734690),(289,128452353101016640017170444),(309,1144046262788145329),(319,3137893),(320,87046828264671276278448152),(327,117269936861548858160021520),(344,8855301943827497287845),(358,837769598330101906),(365,2941225),(380,108210298300744259745538086),(384,4686022490505305563183),(387,1603340847750209572),(390,9335097462319832735940),(391,1387141674270367780),(392,855785096552431766),(396,1148524020133961878),(411,16644178017),(413,1121498015665127448),(416,1121526065091354845),(425,126035017979635242799349786),(430,92365486620697),(431,14020097521897922011165),(433,1153058409375260853),(434,1108009767241474203),(450,262462633392378466706752110620),(451,1010191111911895880212456988738),(452,11474446838077608960055),(473,1148524020670759074),(481,107605761626495690282967060),(488,108505778346419773397311553),(491,9408978994412817670306),(508,218259904036963),(509,887298196832829572),(510,896305396087570564),(511,950348591616016516),(512,124804368744580),(517,59488956659663841706005026728650768388),(518,1459221259950268420),(532,9445818464106941358256),(534,10920801280799883444249),(537,963883583378350214),(540,11363649242107861958661),(542,15033639008),(544,2548009),(548,66498668616648501276983430),(549,8707894637619850805385),(550,138004615659709),(552,1396207697866973206),(556,15053020595190753755202),(558,923326993851793540),(560,932334193106534532),(562,15237506057473788264470),(563,986377388634980484),(564,77078245480481981489201327),(565,119860593524899),(573,129661279064764051601522700),(578,1153060606586691772),(586,13577312605488510918735),(590,15237582624165011775561),(591,9445872513898734166197),(592,126941269766614630185615374),(613,34156139337704901708029969),(614,122407871739043814562168848),(627,9408979015306290380975),(640,1589839396126556220),(646,1044961022799618212),(651,704536),(652,633902075796053850299794063534),(659,77378373754333815486300305),(660,6443040792),(668,126941712488478997090025498),(670,1144052860663341242),(689,77380587377133459648880802),(694,1720444883154198590),(700,17614218290707897049534109230584750124),(721,222108194734179),(723,15436906723),(741,1612356293946564646),(747,77380661164111953577394321),(751,1071984270166769830),(753,1148554810352246968),(769,37782916823603376103587876),(780,195720251220004),(782,1135037413527748780),(783,631419243840446821342454792354),(784,77682892857727284460273842),(785,1144052860663316666),(793,13134644785966536564809),(795,13429734148748914294828),(796,61147003104704680988997221355635703874),(802,1153061708514443439),(807,1080994217999302828),(808,1135039063399170220),(809,1121500773102297238),(817,13503521126143398363182),(818,13503584177088541343790),(819,13503584176538181550126),(829,1144046262788341966),(830,1080995317645164718),(831,1144046262788145326),(832,1144045712428351662),(844,631425893670518123384773476514),(848,633898146639552617923256746168),(849,38388006895667805359087654),(850,12101573059248230899720),(852,8191336257911895769230),(862,1909593318791725106),(870,124809335308436),(876,9408924951217289207970),(893,1148550411231920273),(900,140200014946457),(908,1477255999693332550),(912,1031424932129874068),(926,846777897163571333),(927,76171182117838041390874757),(928,1148557009912447198),(934,633902378359595187678180262094),(937,1153061708313116862),(938,125355601207437),(945,77681158625073231324913800),(956,1724911646188912676),(963,1751936540138848260),(964,14093884496544566927454),(965,124824616366432827151122451),(966,1396149973036736550),(967,1787965337157812228),(968,1153058409375260841),(969,1823994134176776196),(970,1842008532686258180),(971,9408947487359716966578),(972,126033542186047456325828627),(973,15385147558008749203476),(974,13134536697924198768681),(975,31133308234815862091358230),(976,1396146124611698710),(977,3547445),(978,14020088513050473963612),(979,1751958533056086060),(981,1769972931565568044),(982,14352044320389790793794),(983,12618036865013211799574),(985,3252501),(986,74355727132377067843403924),(990,3514649),(991,3547417),(992,3219739),(993,3318043),(994,3350811),(998,3350817),(1000,262460819671553603842240454660),(1001,77380439978821254500040758),(1003,3252519),(1005,7121289988698641997972),(1008,9224412492627606724791),(1009,38388006967750141026107440),(1011,3547433),(1012,14794766178158820032578),(1013,14942340130748496445506),(1014,1783483730447679532),(1015,1544795152240623686),(1016,1819512527466643500),(1017,1842030525603495980),(1018,128452427041132916653998094),(1021,3350833),(1023,13245334269153927553118),(1024,3449141),(1027,7121298999747529744529),(1028,1121523316177813670),(1030,3137847),(1033,3547447),(1034,124826092304153396034289690),(1035,38085074315869460290191404),(1036,14020088513049668362285),(1037,9408961009155191931064),(1041,1148554810352263352),(1042,1076477972109123718),(1044,3547457),(1045,9076626847213796245567),(1047,3252549),(1048,75264524646616316440600673),(1052,3023177),(1053,1148553160883421371),(1054,1616836251590639624),(1056,126035018123768025208995866),(1057,129661795582611912733114394),(1058,14610298737421724516418),(1059,138554573168781),(1060,1878068121400131634),(1061,1896082519909613618),(1062,11363649242107862130708),(1063,1544801748974714930),(1064,77078245480477032680243350),(1065,756685010740740136),(1066,1026900988382969956),(1067,9371909852130196578344),(1069,37783433354953239219011613),(1071,3514711),(1073,864771401797632064),(1074,1134987379439861884),(1075,1080944183911415920),(1076,963850593599782998),(1079,12876304794493026664514),(1081,13134590742770001485897),(1082,819735405523927094),(1087,3514721),(1088,1035908187637710950),(1090,684627416702812184),(1091,1008886589873487968),(1093,1616845598848942160),(1094,3449189),(1095,3481957),(1098,14020088513050473963580),(1100,3449191),(1101,3481959),(1105,1396163717401862163),(1108,14610325770565971460142),(1109,981897982156111924),(1114,3481969),(1115,657604719426961424),(1118,1860053722890649650),(1119,8523251547150365327510),(1120,13134568224770857803817),(1121,15385039458423552778281),(1122,51177427936563469212387987541813526534),(1123,68915560935102388437680265),(1124,136354073264332),(1125,107605761626495690752827428),(1126,4612194980714644938793),(1127,8560329705973257527462),(1129,1126035161940942995),(1130,8560329705973257527465),(1135,869295344739205270),(1136,115759333124481663594061846),(1144,9445872513899875238061),(1147,1491011),(1148,77380587633869427754893516),(1159,548888),(1165,1121500773102297223),(1166,8486403092793753395252),(1173,15237573608719084118071),(1178,1148557008569901229),(1184,983027757818548728225922727940),(1191,1387199398966370324),(1196,1148557009375518910),(1198,1148554809747972277),(1200,138003474841748),(1201,14093884491595489370191),(1202,4990047236500344315685013342699654),(1204,1153060607592603709),(1205,9408970012502665863330),(1207,115461677079162465094197310),(1208,1148550409084174481),(1210,9408961006405741690977),(1212,9408965514402811355326),(1214,9224493560170953719986),(1216,9335174030110769250488),(1218,1148557009912176828),(1219,9445818439364641202338),(1221,77378373745326616365777041),(1222,4612235513113841639501),(1224,77380661335251488196714671),(1226,76472859994754360032903313),(1228,14021128846212858257453),(1234,1387176309222187044),(1246,9445854497302006735029),(1247,76473745654667421699965096),(1255,14020088513050473570349),(1256,12986944728738600427593),(1258,1148557009711145135),(1259,120960373129285),(1261,1544788004811014224),(1266,633897844481704544926036197520),(1272,9150634525732254580777),(1279,981897982156210240),(1284,70126220762173494038659208),(1286,8412562077158187901096),(1288,633901773084789919550507647138),(1290,15385147566807594008612),(1292,12101573072442572177416),(1293,1148518522240155798),(1294,1080994217999302821),(1296,136349240836228),(1297,1153045214564941905),(1298,633901773785977887723682726069),(1303,864791190523265049),(1307,869298644079460514),(1309,9445602263833815408807),(1311,981902380337037398),(1312,105015844151461),(1319,1153027619828400189),(1335,864783493941755929),(1337,77380144857966263972266129),(1339,38388006967749042118574128),(1346,12618036868861838114889),(1347,1062977070778040389),(1348,1720444885033271358),(1349,1720444882952806462),(1350,3416421),(1351,3023205),(1352,7121289988699581522068),(1353,3383639),(1354,2810185),(1355,1481735960290443286),(1356,3383607),(1357,3416445),(1358,3121505),(1359,1878069772278267964),(1360,3456788386828252150479121295447848218536230916),(1361,1071984270166614182),(1362,2292182188181463838263381710028846),(1363,9298185895992430764099),(1364,12655038443398636167190),(1365,1540282755446104086),(1366,1153061709319864540),(1367,3383679),(1368,3137917),(1369,3121521),(1370,37783433377478385121067088),(1371,11363464594523139842073),(1372,119859049816219),(1373,101715093749800),(1374,1148557009912430812),(1375,1157564209166024768),(1376,1157562001754161216),(1377,14021128846212858519629),(1378,106115691282594),(1379,1612349146651205702),(1380,12080185396),(1381,12885491776),(1382,1253448),(1383,136899398795288),(1384,10201137176),(1385,589848),(1386,1148557007965921468),(1387,1148524018187550862),(1388,38387896287284599256899625),(1389,2271904730338006202848682145497134),(1390,1148557008301686972),(1391,7121127828872801714200),(1392,9334921796642577686697),(1393,1657456062096048208),(1394,141295700901952),(1395,2941271),(1396,1400652473018236948),(1397,1148519072331514006),(1398,1148519072331612310),(1399,2810167),(1400,101709120864280),(1401,115465033918161135642271766),(1402,1153061705292906672),(1403,1153061709319864508),(1404,38388006882169101775986713),(1405,3121511),(1406,1112492474403037332),(1407,869296994543542434),(1408,1040457421158686884),(1409,1153027620096827559),(1410,1724940787072729168),(1411,136349710721076),(1412,9445872508951536042172),(1413,262470492037476332793191841836),(1414,103366442524819),(1415,1396163716931960851),(1416,314467903397401868480129982505),(1417,1148541612990840974),(1418,1603336997244919844),(1419,77380587498732848208527522),(1420,1144046262788087982),(1421,3416373),(1422,8781695141206178586793),(1423,1148522920622260386),(1424,1139514621721690274),(1425,1148557009912398008),(1426,9445854497302006636713),(1427,1044936279962443912),(1428,13134545706772720951337),(1429,3383655),(1430,2941285),(1431,14942159953224739758086),(1432,1607841698397339686),(1433,1121499673590669445),(1434,314470926191611300160465256496),(1435,70126220762169645747732615),(1436,115465033918152339079282710),(1437,15237582613719651172374),(1438,1148555359906676919),(1439,3121461),(1440,1117010917370028164),(1441,5192928275964061815782284467576980),(1442,1391681012522254396),(1443,6789217068525815013509),(1444,38388007008281438160666684),(1445,10920927384338228887560),(1446,1715901697953677334),(1447,9445881521099733999809),(1448,11437553318590417354790),(1449,10920927384338698674214),(1450,2531625),(1451,262472305979671133941301526556),(1452,9371954918370892693659),(1453,76775054650753708889129102),(1454,1044961022799585444),(1455,2150190453584585897409895756611588),(1456,37783433305389451108974621),(1457,1711437685778513980),(1458,136902083264576),(1459,900799093062967305),(1460,3449175),(1461,1387141674270367764),(1462,38387896287281850478157897),(1463,3449161),(1464,29319919527915765965029384),(1465,9445881522749001547998),(1466,38387896201690914952200230),(1467,122058542530583),(1468,900803498021822473),(1469,76171182117838041390874820),(1470,936845489248256009),(1471,123158187737113),(1472,136905304703072),(1473,138555176222816),(1474,1044961022799282309),(1475,9445881521099733999806),(1476,1148555905367113890),(1477,3023145),(1478,38388006967746293205008422),(1479,1540278906014556182),(1480,1544764912113598486),(1481,28412966809694825110355993),(1482,136901412061238),(1483,14020088513050473668653),(1484,136901412175926),(1485,9445881522749001416894),(1486,9076694401758298259591),(1487,633901471333153050184327233708),(1488,4169450589554852831249),(1489,21104030009139818081447655068085469228),(1490,108211478892378172974243878),(1491,16711680064),(1492,633901773084911518939671339176),(1493,3514697),(1494,2695465),(1495,38388006967746293204910118),(1496,9445818460804647608401),(1497,12101392913613734617113),(1498,63473212966840620113051787592276123692),(1499,846777897297813668),(1500,1950085029682266120),(1501,1855545176266244144),(1502,1040433780048076967),(1503,636376444237428443040021217320),(1504,12101573072442572193800),(1505,99136086609449551411879961),(1506,1711498158918287452),(1507,1121496924677243028),(1508,1607847196761096240),(1509,108210298332287599078989862),(1510,1603349094557589572),(1511,15237433991081509568534),(1512,1589832798117167152),(1513,828761849185206425),(1514,2531609),(1515,9335137994716412084412),(1516,37782916814594527581405220),(1517,1153060609605869629),(1518,9445818439364976771234),(1519,828761849185280148),(1520,9076870067985174544455),(1521,3481929),(1522,2695449),(1523,1121499673590669476),(1524,5192928283521324121560996096958642),(1525,9335097462319832473764),(1526,3481897),(1527,105559626350617),(1528,12885696537),(1529,1265537886321934344),(1530,26297162157928486757777430),(1531,869296994543485073),(1532,6937193211099269804917620864696407),(1533,574472489769213077312093102117),(1534,9445881522749001547966),(1535,9187442420738211446838),(1536,77380329122716427715231919),(1537,9445602261634590720145),(1538,9445602263833815302289),(1539,8781474434586324025489),(1540,77380144655277889710121122),(1541,1265540635704983572),(1542,9076843046387409543207),(1543,8523251547150365376687),(1544,108203546837467422882455593),(1545,1153060608667295932),(1546,9408708773487305965734),(1547,846777897163235461),(1548,9445872513900143747260),(1549,9076843046387410083975),(1550,77380587377133459514605721),(1551,38388006967749041380261936),(1552,9445881518900173889726),(1553,1022420481855627428),(1554,12101951365465422241817),(1555,12101573059248096681992),(1556,1022418282630906004),(1557,77380661420849018577494191),(1558,8449626707038779580580),(1559,12101424440460393652241),(1560,12618036865012607426579),(1561,8523224525002509566087),(1562,30528992813381748808515604),(1563,13208364209365737611302),(1564,936845489248206983),(1565,1135012671898640556),(1566,8449437547608159715461),(1567,9076874545743393079471),(1568,633902378470018916152197423266),(1569,9076626847213997645974),(1570,314470925933311835585707646984),(1571,1612349146651205670),(1572,13577375657532561612848),(1573,999900284628361366),(1574,9445602261634725044374),(1575,554652452634508220337224466528),(1576,13208332683068834390054),(1577,8855121781692070961176),(1578,77078097884015240020369570),(1579,792725353370058887),(1580,9445602261634255257762),(1581,1153061709319749815),(1582,101167217795225),(1583,8892375604550803497161),(1584,1116998822943662096),(1585,1139516821281816738),(1586,138551150149807),(1587,9076667380160534036630),(1588,75264081708555524902273188),(1589,9076870068535266418886),(1590,1544778657552711688),(1591,869295895434543254),(1592,1720444885033402430),(1593,767600205018338591858888204310),(1594,106115690905654),(1595,9445818439364708311213),(1596,1130533264211607716),(1597,77380587570812985120686244),(1598,77380661402821424854696098),(1599,869298094457921700),(1600,633901773896658352168154661036),(1601,1153060607593251003),(1602,74961592026242138244259972),(1603,1026918033095172228),(1604,13208332681418425950249),(1605,16643792921),(1606,9445872513899875115196),(1607,9445881522749135503548),(1608,13208364209366475923529),(1609,13208440776058035019846),(1610,1720444884026376251),(1611,11437229051169969717255),(1612,9408979023552426025150),(1613,13208364209366677250121),(1614,869298094457921712),(1615,9076667383459068944534),(1616,10330568524683177787400),(1617,208924121587772),(1618,14020097521898996146236),(1619,1153027620096835647),(1620,208915598762076),(1621,1711436584052023325),(1622,136347831246941),(1623,1720444884831576111),(1624,1148557009039663292),(1625,614076294861681134167680811156),(1626,277330607695589446404865884176),(1627,13134568224769045602309),(1628,9445872508950931742893),(1629,869298094457921684),(1630,12617996332616565071891),(1631,7932955736241568268438),(1632,1112492474403037348),(1633,1396146124343336982),(1634,11437229051170506792998),(1635,45640750174646680762785830),(1636,126041880375618785197236244),(1637,1139516820879220884),(1638,77380661380308928101482672),(1639,1603340847884836932),(1640,38385793119740276307787798),(1641,119687567288490562035458114),(1642,1139516820879220900),(1643,77380587498735597255950484),(1644,210015244607582),(1645,9445881516150925017278),(1646,120960709066900),(1647,1603406269162233892),(1648,12101424440460527869977),(1649,14020088513049668231213),(1650,12101501004952929615880),(1651,108312969494662),(1652,140204377366732),(1653,1333088032240345093),(1654,7932969250889076744342),(1655,9297974246605583335548),(1656,1085481321462112396),(1657,74357830281905344559374511),(1658,9408947493957323702462),(1659,1333157301674344456),(1660,12101519016052702380037),(1661,1139547059999424718),(1662,136349106315293),(1663,9445818439365111021713),(1664,484580867991042345405566264820243863289892),(1665,13134536697922923634724),(1666,1720506457818873950),(1667,9261292448533922095272),(1668,9445872508951535780027),(1669,6510264345),(1670,75264044833085625088704680),(1671,1720444884026613847),(1672,2941239),(1673,1148557009912430780),(1674,13577366650332836921392),(1675,77078245480477032680317118),(1676,1085473625552068770),(1677,103366442524835),(1678,1130504673687797908),(1679,38388006945224996063772752),(1680,2576128491667288936085707345477676),(1681,1711436585126035547),(1682,609136625549358428175966994566),(1683,140204712927415),(1684,115154353777909426801123369),(1685,1720444885033402462),(1686,1153061709319905485),(1687,1085481871150817420),(1688,1148557009375502556),(1689,117654254436377),(1690,3456759802610970293228846808983953707041439748),(1691,180333329383491),(1692,936845489248256133),(1693,14020088513050138124341),(1694,828762947890700311),(1695,855785096551391255),(1696,38388006967749042118557776),(1697,77380661434355418943291554),(1698,9335178533710866424028),(1699,9445872513900143747292),(1700,9335137974922451017890),(1701,9408924972108614082722),(1702,1540298698834763798),(1703,38388006895683748747452445),(1704,9408979019154983493822),(1705,465523892125557326400555437718122614956036),(1706,2576128490155799620174094440783916),(1707,1148550409084141744),(1708,68915560935102388437680260),(1709,9335178527112722612397),(1710,9335178522162772713645),(1711,120960977502356),(1712,8892375604550803300525),(1713,1153058409375654072),(1714,34714098371530974360876913147404806476809793323014),(1715,1153058409979633848),(1716,1062977070912282788),(1717,9445854497302611009720),(1718,16710811672),(1719,1121526065091354820),(1720,1121523316177797229),(1721,9187519006128649724039),(1722,9335174032860353700024),(1723,12618036868861838041110),(1724,609136019573626447386241253544),(1725,1121527164602982497),(1726,1153058409308528824),(1727,1121532109115932726),(1728,3969679664935280474793129573946818688950059052),(1729,633902378470036933849577357485),(1730,33249260510085932839911446),(1731,1544791303614152742),(1732,1148557009912316094),(1733,58337681405932864185581713),(1734,136905304703000),(1735,314470925933311835585707712529),(1736,12101573059248096747537),(1737,1855527031841275912),(1738,1616862093402554430),(1739,1603340847884836900),(1740,252559716987521837668862312452),(1741,12617964804669589348377),(1742,609138438975003848568770707606),(1743,4612194980714980483113),(1744,66498668558093459783843974),(1745,9335174032860353724600),(1746,103670074941846170930438166),(1747,9408708772936409096342),(1748,9076870067985376010409),(1749,115457101809195093984813111),(1750,9335178538107838931125),(1751,9445881516150320775343),(1752,9445881505702812704918),(1753,9445818456959444811921),(1754,9445881521099398504670),(1755,9445881514501254799550),(1756,1067452079008948356),(1757,1153061708313141438),(1758,1153061708514320574),(1759,13577312605487772540976),(1760,140204713017569),(1761,2924853),(1762,1855516035382657044),(1763,9187347846801680384148),(1764,1008926177124515936),(1765,262470492037476332790507159556),(1766,34156213174253781957345348),(1767,71637304344289428509073540),(1768,215426352508498191853126098952),(1769,9408970018003512787175),(1770,139105066508434),(1771,7121289990348714901666),(1772,1153061707440685264),(1773,8560118009301034123397),(1774,3568538476257635046128936893837132156448686086),(1775,9335178524913699397813),(1776,1153061706366836926),(1777,11437553318590417379350),(1778,93696436884977388666396697),(1779,1135039063399170237),(1780,8523224525002509721750),(1781,1153051809688305837),(1782,1139516820879220889),(1783,9335174032860353716408),(1784,8707908163811694452869),(1785,262474118076966323544475885574),(1786,98967322140813),(1787,9224227824150620029075),(1788,869295895434543127),(1789,1044961022799282325),(1790,103374594981762691779313686),(1791,846777347407683748),(1792,8523251547150365376678),(1793,1148550411634647238),(1794,119687567288493311217205314),(1795,9408924972660920205478),(1796,8449433044008532385925),(1797,584377824689863841435209760933),(1798,71335183677961894706446504),(1799,9076870067985173766183),(1800,1040457421293019305),(1801,981897982155882520),(1802,99516138307731),(1803,15237433991081979469849),(1804,77380587633858430155210914),(1805,62266801009150399167463567),(1806,8560068465856640852101),(1807,8449626711987856973988),(1808,11437373172956055117849),(1809,131957436235919),(1810,77380513828852892930859183),(1811,14093884498193632993367),(1812,4990062091780815668180820811907206),(1813,31133566520765789206003734),(1814,1071983720276615337),(1815,828762948495523990),(1816,1603411766250586148),(1817,963883583378350217),(1818,950360688592978068),(1819,1148550411634647206),(1820,10920927384338698674184),(1821,11437445230550093045801),(1822,14093884498193834369086),(1823,20771479616327491572077834781940203566),(1824,13208364209365737611315),(1825,9408965514403885097150),(1826,38387195256937462955900969),(1827,12101528030949210136644),(1828,1391638675888308232),(1829,9445881521099197178046),(1830,15237433991081509568537),(1831,103367843486942513972305945),(1832,13577366650333441073200),(1833,15385134050510213890067),(1834,12101960390808229715976),(1835,1062975421308764293),(1836,12617996332616565317651),(1837,1603336999258267693),(1838,124826276812127629019258942),(1839,10920801280799883427865),(1840,15237474527328594370598),(1841,15237474523479968129046),(1842,8539926918379562255679575762018345),(1843,38388006954235494054682697),(1844,12987079838376689066064),(1845,106390158108042179981795401),(1846,10367565622014466637846),(1847,11363649245956354228265),(1848,1153027619828457648),(1849,1387212592636117012),(1850,1387177408666705956),(1851,12618144960200965808201),(1852,1643872141999194156),(1853,9076653869361651925031),(1854,12101424440460393652249),(1855,17613609726801645310645872814238875652),(1856,1711436585126060123),(1857,9445881489759759958192),(1858,15089828501747556081668),(1859,119988322751631005075972102),(1860,1711436585125765173),(1861,517249969098023311461261407400700556984364),(1862,119688342123810798424244268),(1863,14093884498193834369118),(1864,13577312605487504162893),(1865,119989097659022580941733892),(1866,12101519019901463371846),(1867,1328620168083259436),(1868,262474118076930293647676858374),(1869,14905541226988472623148),(1870,1153061708313141441),(1871,115465624213973144219402278),(1872,124825391327875845084078121),(1873,13577312588992816218159),(1874,119989097627488584571437060),(1875,19948309149407446254534660),(1876,13577312588992682000429),(1877,12987016787982040137801),(1878,10330568516986596392967),(1879,123615875086332472095555588),(1880,14905446623357811671084),(1881,732949363068065805943653335046),(1882,1148557008100139191),(1883,626466576952146184164456439976),(1884,13577884562641187070032),(1886,9408920441018511130678),(1887,9408708772937214402710),(1888,74357498236005667501957255),(1889,74356059178275094828253334),(1890,1333091880732368901),(1891,970634455073768626038872539142),(1892,123315119627687931564097602),(1893,8276168942867201469388755357417534),(1894,1153027620096901303),(1895,14610330271413866733609),(1896,1107989974287311011),(1897,77380661434346623453364278),(1898,11363433064927097757716),(1899,9445881521099398504638),(1900,9445881521098123124919),(1901,12101455965657785245703),(1902,13208364209364596613161),(1903,1085497268072390852),(1904,76473302878739515617616004),(1905,124826092322162295106363431),(1906,8892344059559316725922),(1907,855785096552431751),(1908,13577312604387119996969),(1909,9408708777335999340706),(1910,1085493419445690537),(1911,13577312605486631723077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142275dc9a50e25 0x6141764ef18846 0x388c0b14ef38312 0x1b741e287531deb) (w 0x36c277bcc7d0462 0x12e438c4db1879a 0x1b741e684688e33 0x36c66d88ef688d3)) (q (w 0x2c02778c10f1de1 0xa841184ef7835e 0x6bc6ff4295852a 0xf1c1e082309bff) (w 0x3bee56f89189df3 0x3bf62c2858b13fd 0x24009800f0029 0x3c06126872a9dff))) (q (q (w 0x16ba5c3c6cb170d 0x1bcc4204f03831a 0x16142c58dc89083 0xdd40ce82d29e0b) (w 0x3c1e1648de886eb 0x23521d7c3af0461 0x3c262fb8de90d9e 0x228c785c26103a1)) (q (w 0x1ddc10c4f0d961e 0x27746658a548433 0x3c3e14a82149997 0xfc4788c29d1589) (w 0x2bfc62c417d82fa 0xeba789c395071a 0x346c10c43af876a 0x47409088868433)))) (q (q (q (w 0x384458c8da89e2b 0xb1c7874da98dc6 0x7747848de9089e 0x8fc16946078c0e) (w 0x1dcc267859c847f 0x3c3e65783d29e13 0xfaa78bc65d0d15 0x37a44c14f1998c6)) (q (w 0xf045204f1b8312 0x3c76238843e9483 0x288278fcd1907d9 0x1782790c121023a) (w 0x3c8e2fa896592ca 0x1eba792cb190bb9 0x24745638f2795ce 0x286248ec4351392))) (q (q (w 0x23a474f4f298042 0x3cae42e885f1136 0xa843038e330429 0x9cc58c84ad0462) (w 0xc442fa8aa311aa 0x1b6c18b82c70d9e 0x181e2fa8d628543 0x44e08981171441)) (q (w 0x3cb626884d71191 0x366a797c465115d 0x16044644f319b0e 0x1c8c240859c9e67) (w 0x1bf43ae858311f2 0x3cde2c2814a9e6b 0x364a79cc0511441 0x351a79dc49d083e))))) (q (q (q (q (w 0x2f343d24f3d8ee6 0x16ec2438650979b 0x764149820e9e7f 0x2b9e5738c9a9e83) (w 0x1a2a78bccaf1e2d 0x69c1184f43846a 0x3d1617582f10586 0x3d1e4fd876514d5)) (q (w 0x1dc46d686bf0dd9 0x38fe3168e3e9b5b 0x1a2a7a4c3bf12f1 0x299a7a5c691092e) (w 0x19e43ab4f4d8bbe 0x3d3e0338c6c8cf3 0x15fe2bd857f1191 0x204c44d8e4105f5))) (q (q (w 0x39063d7886110ba 0x177a1d2c3a51e1d 0x10846494f0f8caa 0x3d4e0b789069ea3) (w 0x3d560b18e230ead 0x37727abc4231b95 0x3c8a6eec8290f46 0x1b042de4f5983ba)) (q (w 0x3c0e4468f029eb7 0x37a418887451545 0x36546234f5d83ba 0x3d7e0c68d969b2b) (w 0xff2573cae71509 0x17d47ae4f61973a 0x99613281ea9ec7 0x219608e812110c9)))) (q (q (q (w 0x364a7b2c5ed1411 0x3d9e32b842108ca 0xbf440bc261102d 0x39e431b4f699c42) (w 0x13144ed8a849cf3 0x1a242018d709ed7 0x2a1435887ee9ae3 0x87a3f7cb6d0842)) (q (w 0xc6a1efcaff07be 0x1b6c7ac43c7878e 0x3db630087909eb3 0x1bb27b7c115062d) (w 0xdfc40b4f718c02 0x278441189ec902f 0x6140c3820e9ee7 0x6fe6ed81be9eeb))) (q (q (w 0x852791c6d71e45 0x113e0ee88d5089e 0x2322787c41d1e1d 0x2fa7bbc7290c8e) (w 0x20e43444f798152 0x1ddc2b88a529073 0x3dee3858a0315ca 0x2dca7bec4330bc9)) (q (w 0x3c4c0be4f7f8ce6 0x3e061488b1682fb 0x15a42b88c5b1501 0xd3c11e82209f07) (w 0x3e1658c8d7a847b 0x3e1e24e88af0d11 0x2c8a3f7c6570fdd 0x18264a189570c12)))))) (q (q (q (q (q (w 0x2d2788cf1107d5 0x3c441f84d059a0a 0x2cac2054f119e26 0x2a860ca8aa09e27) (w 0x2c5a5c8cb910a0d 0x108c5fa4f8984ce 0x15c2194f8b838e 0x358c36d89e09f1b)) (q (w 0x1e46134f8f8dda 0x22243f38f12984f 0x16840cb85af1126 0x1a6c62a4f13856e) (w 0xecc33a874e8d37 0xe544a5893718c6 0x1e45e04c558dfa 0x1d3c2588b9a9f23))) (q (q (w 0x20946924f938dfa 0x1c046408b16904b 0xfb45fb82970546 0x7440ce8e969903) (w 0x7f43eb8ece9d2f 0x25cc4ca4f959d66 0x2fda5b3c07b16ce 0xedc4c583ef071a)) (q (w 0x2fce5f9812e9f2f 0x35e278cced11e31 0x231251dc3131476 0x1a643064d799daa) (w 0x3e6e32a80b49f33 0xf0e16c89690785 0xb5a4b4c2710cf9 0x190c1d94f9d9542)))) (q (q (q (w 0x2f565ea812e9f3f 0x1c941f486431589 0x3e8e12681ba9f43 0x3e7e4ac8f9f15ed) (w 0x2e425e8cbd11cd5 0x2a1a7d2c10f038e 0x3b842de4a878c4a 0x6e42de4ee18b72)) (q (w 0x318c1f64fa78826 0x2c9c57f82149f53 0x354633a8d50964f 0x2c027d5c6750bb9) (w 0x3132209c4130362 0x3c942f04c4d8232 0x56c2be8ab89f5b 0xecc6a84faf82c6))) (q (q (w 0x1ca26a8cc63072a 0x2b841d74fb18c9e 0x3ece5628f1e95c3 0x34627c0cf8107d9) (w 0x2ef47d54d099a12 0xc325dec6dd0462 0x1b1c418430d881e 0x3eae3218230881f)) (q (w 0x316a6cec6e31b39 0x1a4c6a14c5b99d2 0x1b047068c188d27 0x17e43b6863b0d7e) (w 0x38360b389469a87 0x3c3a7dacaaf0e61 0x190c3494fb78382 0x3ed632a8fb48d27))))) (q (q (q (q (w 0x35a2588c4211621 0x1bbc6824d698bce 0x19f45fe4d058d8e 0x2f265e48d9697fb) (w 0x18627dccef9117d 0x10213fccd904fe 0x249a7ddc7df10b2 0x3ef632a86571af6)) (q (w 0x3efe39186c7006d 0xf1a5fecf9317f9 0x79421943c783c2 0x3f0633f85dd0bb6) (w 0x3c063248f0117d5 0x50a126c24d0b7d 0x196c5dd45378a6e 0x3b825ddc4bd093a))) (q (q (w 0x2eb450c4ee18806 0x3f0e33a8180975b 0xf2c08c8ef51679 0x3bd60c782d2967b) (w 0x3e2a1e3c6e3078d 0x9d47be4f8b821e 0x3822055c0af0156 0xcac04040af8582)) (q (w 0x2d3e3b58b4e8103 0x33ca6d6c3351b59 0xafc0644cf38dc6 0x86619882188193) (w 0x1e42704c32d1ec5 0xcf40be4f638eca 0x158e192856282fb 0x3d1262ac75f18a9)))) (q (q (q (w 0x1a7c3494f459a36 0x1a7e77987b48d27 0x2b23dac76b1685 0xf941ef40ad8016) (w 0x113e2fb844e87bf 0x2a925a1c6151c7d 0x9bc0554aa58c2a 0x60008f0c8157)) (q (w 0x102a71fc4bd1e75 0x108c0e9440b832e 0x3b2e1fa8eca83a7 0x34025daccd91769) (w 0x13940644d018c32 0x8661c982188193 0x3c42056c4630159 0xfd40e94ef38eee))) (q (q (w 0x3b2e66c8eca83a7 0x38626f7c6d71bdd 0x3282273cb9b09ce 0x128c2ed4b9b80f6) (w 0x1cac3808faa9943 0xcb448b4f0d8e4e 0x2fb42054f118686 0x1b2c18d4f3b9656)) (q (w 0x15f47994f7d8d7e 0x173668885cc8afb 0xd9a57bcc8d15ed 0x1b747bf41498292) (w 0x3cce0ca82d6991b 0x24327bfc3271a91 0x2fd27d5c16d02e6 0x3cc60858f310d72))))))) (q (q (q (q (q (q (w 0x19bc338846b18f9 0x19c63ac86d516e6 0x7f2506c38f1419 0xf3433c4b73975a) (w 0x19cc0ff46798b16 0x16720ffc5a50bd2 0x226c17c4bad89a2 0xbe6430885d1026)) (q (w 0x203a7e2c4d11191 0x2c847a24fc7916a 0x1b0436783149f93 0x16947058d689f97) (w 0xc6c1ce87369c17 0x17842ef86cf0caa 0x354283841d0202 0x15c43718a93155e))) (q (q (w 0x2c8464182309f9b 0x3f3e36387269907 0x380436782c71779 0x36a25dec1dd163e) (w 0x14845294da984e6 0x3f4e28e8a809fa3 0x28cc7eac51d1455 0x251c28e89529faf)) (q (w 0x3f6e0b98fd982ce 0x65c58d8a8d0785 0x3f760b389528787 0x248c7efc16d1219) (w 0x24bc7f1c51d1fc3 0x238c6824fdb9fb6 0x2c2a7f2c3c30e4e 0x2c6c6644fe79a1e)))) (q (q (q (w 0x3fa628d8a529993 0x251a7f5c51d1491 0x3fbe0b38fed8a3a 0x248a7f8c51d1355) (w 0xd044df4ff38a3a 0x5cc7f743418c76 0x18ec7058bd69feb 0x5cc4e24e0b8bce)) (q (w 0x3fe6194893c9fef 0x3e4a7fdc16912a1 0x24dc7cb4ffd8772 0x24f43b8832911de) (w 0x3ffe0b8816917e2 0x23fa800c51d13ed 0x251c4bd81651f2e 0x2772801c3290a3a))) (q (q (w 0x400480190058a3a 0x3f6c7ff870b1582 0x400e0b4893c9fff 0x401e476816b1219) (w 0x2b52804c9111f2e 0x4024491500b9aa2 0x246419487710a3a 0x3ffe7ed8fff122e)) (q (w 0x3ffc806cc8b125d 0x404628d8a32a01f 0x2c5a809c3c314bd 0x231258bc3ed052e) (w 0x63c32a8af30212 0xb6412c81e1180e 0x2c5c1b48c6307c2 0x1ee458d8777132a))))) (q (q (q (q (w 0xedc3db8aaf1526 0x375406d86d2980f 0x58c0b0811d060a 0xe346318569014e) (w 0x29c41db8b17180e 0x2a043bb86e3143e 0x294c4ca85612016 0x9da182c9931406)) (q (w 0x1b3c631866d0156 0x9e41db831b07da 0x2d2c0fe81010382 0xf0c3dc87df025e) (w 0x297c519819700f6 0x264c27e8e0b0a36 0x158437189b3139a 0x1a1c4604c078eee))) (q (q (w 0x200c204888f088e 0xae43ea82d70006 0x7f47ca8eb3020a 0x1f7c41b8ead025e) (w 0x297c80981970f72 0x375603d8a1f14e2 0x4040558faf078d 0xc1458b812f18c6)) (q (w 0x1584371899309fa 0x28cc03d8a530eee 0x254a182ca03076e 0xc14705c90702ca) (w 0x170c6ea85a51fd2 0x294c3bb856113d2 0x29e47f48a331406 0x280c8078a53180e)))) (q (q (q (w 0x273449789e91366 0x2ab2182cfdb1ffe 0xfb2478c6fd11e2 0x61c18b4c078532) (w 0x7841184dd58312 0x15742b28e129f5f 0x403e05481629fff 0x129405f50138b02)) (q (w 0x16fa80ac0a902c6 0xfc280bc647082a 0x1e427c4c3eb1f12 0x3c6c15050198bea) (w 0x7742e1832d1c12 0x3d6402d88d49e37 0x157467d4f598bea 0x99e133823099f7))) (q (q (w 0x3be280dc5f70a5d 0x23fc4bd8f151c3a 0x3d64367831302de 0xcb459185210542) (w 0x294c4bd89f70bea 0x77437184fd17e2 0x3fdc4dd416f860a 0x3be470e88628543)) (q (w 0x5c447a8121023a 0x3c6c7ac86cf0626 0x259c2fa90190a42 0x77437184fd1406) (w 0x3fde51789dc9c3b 0x1dbc80c416f82de 0x3f662c78fd8a03b 0x1a2280fd01d1406)))))) (q (q (q (q (q (w 0x10cc2ef50218986 0x407c28e89e8a047 0x40620b7c30502de 0x406c6ed501f8ee2) (w 0xc4c79082c715fe 0x1b8c19283b711be 0x407c27e899303ba 0xc9480f89931de6)) (q (w 0xcfc3b8860691bf 0x5bc46f89e92037 0x159477f416f860a 0x2a8c5fc48df8aba) (w 0x1cc41ce86550bbe 0x15c47e686b31516 0x2fe65578a930dc6 0x3bfe363818b1c31))) (q (q (w 0x100620083fd11a9 0xc2477c81a91411 0xc26090811d0802 0x25ba504cda91c59) (w 0xe7470c8eff1e4a 0x1014261847a9b53 0x1bdc29c4eff8c52 0x408229cc57509c6)) (q (w 0x1bde68784590c52 0x3c961b7837d0fe1 0x68421c84091629 0x138c4398844962b) (w 0x1274439c5071282 0x139a7e6ca930ae2 0x1bf436e875d0b06 0x2c7c163831a89cf)))) (q (q (q (w 0x409615c82d4a043 0xe742f286cf1c01 0x2bcc545841d0caa 0x2a4c55785070a16) (w 0x2f8428250278dc6 0x2f8639b8a8b0caa 0x47447680871109 0xc4c0ba83090242)) (q (w 0x248c7ac89190d9e 0x4074290901f1e36 0x24bc2fa8f112032 0x245c48886e303ba) (w 0x5be27e830502de 0x2bca182c4e51b31 0x393c5e78f119f6e 0x40761df8f929f6f))) (q (q (w 0x407e7ec851d1405 0xc12814c1731c19 0x385c5e785070752 0x42c17988f71526) (w 0x407c8148b7e860b 0x264c2738a80a03f 0x40ae0b98a5289cf 0x16146e48e731309)) (q (w 0x295c3ac8d891f26 0x2a4c5578fb6a05b 0x3027dbc5710216 0x1bfc12b864d1f8a) (w 0x2c5c6098727158a 0x19362b089930eee 0x36640b0813d0191 0xbf42b48ac5014e))))) (q (q (q (q (w 0x1ff44028a99060a 0xe546318e7304b2 0x264c48382a90c9a 0x7b417988f70b86) (w 0x42c0978061056e 0x3f1619f86068c9b 0x19c03880770c99 0x1ddc7e2810b025e)) (q (w 0xe747398f808c9b 0x1edc58d8a991c42 0x264c15b864d0f72 0x40443bb8fc50ac2) (w 0x2b8a326c7771f8a 0x322c5294e73915e 0x294a326c64d1f03 0x402c4a9856102d2))) (q (q (w 0x406c4c9864d1502 0xa82326c16f203e 0x19344e6901b0a3a 0x1ef45cd90108543) (w 0x139a326c9b31022 0x42c32685611bc6 0x40b2273ca032056 0x2a647108de3073a)) (q (w 0x42c3dc87b71636 0x1484515501f856e 0x26ac80f8b9b2057 0x139c28e81730dae) (w 0x27e280fc2a102de 0x70420e8809109a 0x2a645f182fd1786 0x1ee43db87bb1636)))) (q (q (q (w 0x2b2c15b810b1736 0x407c4d089f71402 0xd142738def0a3a 0x139e150816f05e6) (w 0xe344a9816518c1 0x38841ce8f8907de 0x264c2b087770c9a 0x141c2728f9c8c9b)) (q (w 0xbcc47b8571074e 0x3e2615b82fd038e 0xbcc1a3864d1f01 0xd1e273816f0542) (w 0xd744d544e78a3a 0x110c0028ee086bb 0x177420e84ad0866 0x29242d285e91012))) (q (q (w 0x3e22326c4350dae 0x29f2770c57119b2 0x298c1a088091caa 0x296c4a087ec9cab) (w 0x20241a7818f032a 0x142c20e82d505ae 0x3b8472a8d890ad2 0xe740e082610c9a)) (q (w 0x2f8c4268e2105fa 0x2c6c54c8a93155e 0x1ec3dc87b70f76 0x23dc27e835d1736) (w 0xadc150810b05e6 0xa86273834702de 0x5a41a7c5211285 0xd1c150902b0c9b)))))))) (q (q (q (q (q (q (q (w 0x5a449d42a189ce 0x139e28e89c5068f 0x3ffa150c2a1139a 0x24ee1df900b1f26) (w 0x24ba72ac0490a15 0x3f7c48c4ee18542 0x147480fc9231f3b 0x40be1508ee1205b)) (q (w 0x102428287951d95 0x1ff461a8a93080a 0x2a846bd82d7124a 0x1ac437c8fa50caa) (w 0x1cd454587371146 0xadc49482f311ee 0x13d42de4fa58ae2 0xb5c1b4818d0e4e))) (q (q (w 0x16942f48d0505aa 0x30d2818c84d124a 0x141c7e686b70812 0x223c3fe8a930ae2) (w 0x1cc3c74c359006 0xbdc5a98b4b1d9e 0x23dc61a810f021a 0x200c5f682b705e6)) (q (w 0x2d261ac197074e 0x189433685af0b3e 0x1dc47f2872318c6 0x1ab27f2c5ef032e) (w 0x12e433588ed055e 0x16544868e1302d6 0x3f942a2855d0aca 0x30d449685ef1a0a)))) (q (q (q (w 0x148448f89291222 0x201443f8803111e 0x1dc480d89132062 0x18e261ac2b70ae2) (w 0x131424e8e6b1d22 0xd0432a892d1a1e 0x23dc38589251af6 0x1ff4290891f05e6)) (q (w 0x201443f8803116a 0x1dc480d89132062 0x14744918571205e 0xa8448a82b71dc2) (w 0x30d47d2463982de 0x40c43fe86391532 0x14744918571056e 0x24540b7901b1226))) (q (q (w 0x40bc3b88521123e 0x3efa31cc2a11dc2 0x15143128c359e02 0x24b42628e6b0d12) (w 0x17a46bd83410caa 0x21fc42689250b4a 0x239c47487a3116a 0x148448f863911d6)) (q (w 0x40bc80d87711226 0x14744918915056e 0x5be150816f1dc2 0xf343398fff1c31) (w 0x24442b48d890e82 0x21e231cc7590dfa 0x7fc2ca89251992 0x24b47098625098a))))) (q (q (q (q (w 0x15142ae85650e4a 0x402c6a88f9f1226 0x247c31c902f2036 0x24cc37e87590a42) (w 0x3b8428e892302de 0x5be15089151222 0x5bc150c0e912a5 0x232e0cb88ca8c73)) (q (w 0x11ac007801307f5 0x3d5a682c41b082a 0x3a462238445080a 0x1412770c11d0801) (w 0x22a21fac3f507ee 0x142c57989410936 0x22a602d831087ef 0x14ba780c1971d65))) (q (q (w 0x130c6124f5789fa 0x1384271884509f6 0x3a42612c5071282 0x15a42ba85771446) (w 0x3b1e0018ec69447 0x14ba7cfc82d0819 0x98c5454fa5886a 0xfde1fb8af30a0e)) (q (w 0x5ea7dfc6391399 0x24e40bdc197031e 0x23dc1b482d3129a 0xc127f2c2b705e6) (w 0x2a4c0858bcf1caa 0x17d478d8790860b 0xcb40b98e1c9cab 0x3fb45178fbf2036)))) (q (q (q (w 0x3efc80d816f01d2 0x14740748946945f 0x3c6e2908fd69c3b 0x38767df8e1d02dd) (w 0x3f5e0748173127d 0x20b43ea8f010819 0x108c23a87870006 0x1ec5e18a191cd6)) (q (w 0x3c0643b88350fba 0x3f5e70e8fd702dd 0xca481381e11e31 0x2a2c1ce87710dae) (w 0x2abc2b88a930a0e 0x3a40958fed127a 0x34dc78089389e33 0x254426288350b86))) (q (q (w 0x3a47f68f191286 0x34de29080e301d6 0x3f5c69b8ff91bdd 0x28bc0b780e91f7e) (w 0x34de80d8bf0945f 0x378c6d2880d1671 0x7f26d2c5710746 0x204c1d38aa11d9e)) (q (w 0x30943c788611552 0x3a449f4f018846 0x3f9278cc10b1b4a 0xe9c41f8c810f46) (w 0x30942f4839d0752 0x2a645498fb71c2e 0x15c417988f70216 0x38fc4a689370ee2)))))) (q (q (q (q (q (w 0x5c4477893900f6 0x20d47808bc2984b 0xbcc47b810b0fba 0x309403d8e3f0ae2) (w 0x2522612c939129a 0x2a347db8fcd0bd2 0x1514735887910ee 0x23dc085894d184a)) (q (w 0x3ac07480df05e6 0x309678c8d3701c6 0xfde5498aaf07ed 0xd3c0748c2512a1) (w 0x5bc0748fbf1c3a 0x406c49f434f945e 0x8dc3c3828e984b 0xb4c0fe81c3038e))) (q (q (w 0x24e44a481971696 0x5c417988f7056e 0x1ff46128341025a 0x3fb46d28fb70fba) (w 0x3efc1a786830bde 0x5bc07180eb01d2 0x3efa147ca2f0216 0xa3e147834f89ce)) (q (w 0xbcc47b82b702f5 0x139e3398d0482f7 0x5bc074828f12ad 0x1d062c58740851f) (w 0x402c5f84a2f8ce6 0x251c074893711be 0xa3c51780e90a3a 0xd3c147c63902de)))) (q (q (q (w 0x18e2648062869f 0x15d431cc4e30a0d 0x30964878ea6945f 0x1a4434786311d19) (w 0x18c64228ecf0986 0x24ba347c4e51cb1 0x13942834c81869e 0x4022088cc250222)) (q (w 0x3f7c48c87710652 0xd3c640851d1246 0x70478780d49a6f 0x2abc5a88a8b0e6e) (w 0xe8c2b88a991526 0x8400c844696a3 0x2d4441a816d184a 0x24646d2810f0186))) (q (q (w 0x131449985f52036 0xadc496851d1246 0x5b46124019922e 0x1cdc1d386308043) (w 0x39bc4928fbd1a1e 0x220c43e87a3116a 0x243c0a981551cd6 0x1e3c15b85711252)) (q (w 0x2f3a061c0ed121e 0x2434061810f038e 0x2a4c557849d0d1e 0x1474491892d0ae2) (w 0x39ac0aa890c8187 0x6448980c310ee 0x24b428e89231266 0x24540b78d37122e))))) (q (q (q (q (w 0xd3c5698c81069e 0x248c1948f9c8033 0x646f7834f0a3a 0x334c2ca40c39902) (w 0x2014400887f0a72 0x5540a681531cde 0x70c3c648018ae2 0x1e3c4004b518752)) (q (w 0xadc2b883f7021e 0x39ba400c0e501da 0x249440087fd02a6 0x2464578901b0682) (w 0x245c15b890d02da 0x1a0c6f78ad30186 0x245448785c30032 0x320428e89231252))) (q (q (w 0x661a7893302de 0x1b74488875f1275 0xd3c7f18c808187 0x5bc061891882df) (w 0x294a00cc34f0032 0x45478340c38a3e 0x12d402f416f8656 0x2ea02fc42f0bca)) (q (w 0x2dac4f443418146 0x20060878c96869f 0x230a49dc5390c61 0xc1c7374c8186d2) (w 0x230c06f89d6992f 0xebc45f48c38786 0x1c043218fb293af 0x1e4a669c7270e56)))) (q (q (q (w 0x35a269bc0e501da 0x100c6134e1d8c76 0x34de69b8f249cb3 0x39ba753c2b71cdd) (w 0x1b847fe4f0186d2 0x354480e8c8e9e0f 0x365a787c9930dba 0x2ab20a0c141165a)) (q (w 0x162c6748cfb0c8e 0x2134076840a9e33 0x203c58d8bed1136 0xfa2792c2b71016) (w 0x297a7d9c2ab067a 0x264c13c8d091c8a 0x31b6636850a9f7b 0x129425180ad1c51))) (q (q (w 0x1c9435586bf0d8e 0xfb456283bb0c86 0x24ba714c66b1efe 0x130474a4fbf82d2) (w 0x56c5ac81629d2b 0x33f45acc0a7202a 0x34641f781370272 0xe346318953158a)) (q (w 0x264c2c784fd072a 0x203c44d8ba49faf 0xfb41ce8e3b05f2 0x15c42108fbd0392) (w 0x38a41578cfc85f3 0x254c67d82f914ce 0x26cc4f48fd719a6 0x264c0be8acd1efe))))))) (q (q (q (q (q (q (w 0xcc41f4417d9502 0x69c17442f98556 0x1dc5194ba58662 0xccc60e4e29920e) (w 0xe541d9817e983b 0x3ef627586d282ff 0x3f5e0c4818b08d6 0x5fc1d986431a25)) (q (w 0x1ff47374fe58daa 0x3ff61ab86d29ff3 0x24e47ffc1691225 0x252c0b48926a013) (w 0x3dc619f8f70a03b 0x3c11883ff1ff9 0x169c23580130012 0x36244ac8dbd0b0a))) (q (q (w 0x3ff636a89d50dfa 0x3f5c231858b0ce1 0x23c43938ffd1c32 0x275469686fd1a62) (w 0x19bc3a046718daa 0x1d060b48e128cdf 0x157433788df0a4a 0x502337cd2d0ce2)) (q (w 0x244c4928917032e 0x25245e78ff88283 0x40240b481c90216 0x40740a09003056e) (w 0x31540b489108283 0x18940a085c32016 0x50656a8369155a 0x3b44290900b0c19)))) (q (q (q (w 0x14940a083291646 0x19546c485690daa 0x13ea0a0c6fd1c86 0x2400783ff01fe) (w 0x191c682846b0026 0x13ec06782cc8ce3 0x2b9c56948f18da6 0x2b9c30449d5924a)) (q (w 0x40744ea81691292 0x8a42b188f109c2 0xcfc80d8bfd0b4e 0x19c447c8141090e) (w 0x1cb45568ad5071a 0x15a436a8f930a4a 0x390c32a8d890b0a 0x237a0a0c6fd077e))) (q (q (w 0x14940a085650e82 0x36242c286d51f26 0xca41eb4141877e 0x138448e8ac88c13) (w 0x18244dc88f10216 0x19c424389c70b4e 0x15941c68d51155a 0x257c56f88ab130a)) (q (w 0x3e4c2c286550282 0xefc2928d891c86 0x1b5437e872d0e16 0x1a8635087248283) (w 0x1f9c3d18ceb1099 0x65c7898d971126 0x3523a0c1c9056e 0x70466348ab8d76))))) (q (q (q (q (w 0x37ba478c313062a 0x245c49388f98652 0x32d4035878e923b 0x2d4411d83a70fda) (w 0x1e340fc8b0f1002 0x11c7228f250e82 0xbcc47b82b70392 0x189466f406b832e)) (q (w 0x200c35380b5111e 0x318c1f082d30cda 0x8ee2f78def06d2 0x33fc4dcc16b11d9) (w 0x271e4888643158a 0x159436388311c25 0x271c39587250aba 0x1ac49385ef0476))) (q (q (w 0x24cc4868925032e 0xf3c34189111252 0x1bc205406b856e 0x11c0cb889b03f2) (w 0xbf44ab8949101e 0x42c15b81c902d2 0x102e0b4894a808f 0x33fc418c17111dd)) (q (w 0x271e49b8643158a 0x1cac392840f11bd 0x5a449b823b138e 0x385a11dc5ef032e) (w 0x2c6c54c8a931f12 0x2522207c7b90f6e 0x102c11d88df82d2 0xadc804806b008e)))) (q (q (q (w 0x1a843d18f00808f 0x111415a86cb107e 0x2b4c263842111e2 0x148437688ed16f2) (w 0x1b6c19483b71f2e 0x24cc49289170ae2 0x5c4479406b9222 0x271e36d90028477)) (q (w 0xda441f87a31cdd 0x1b2c26386a1088a 0x23c437688ef056a 0xedc7cb842100f6) (w 0x24dc4a185710652 0x14840b48957127a 0x2402350d009138e 0x277c1948f9702e2))) (q (q (w 0x402403586a112fe 0x1b6c6bf406b808e 0x24060b4891c8d43 0x240449e88f91295) (w 0x22023c04700d6 0x6ec35786a7094e 0x1b1c60c839507c2 0x159427a85b90b82)) (q (w 0x17e46a18d750aba 0x11a035c9bf0c76 0x39ba023c06b0a4a 0x1ae15b874117b6) (w 0x23e662882db1695 0x18ec4c084f50b71 0xbf435b85cc9203 0x103c5cd45cd97ea)))))) (q (q (q (q (q (w 0x260a207c10b0ae2 0x173248ec18b0436 0x1c9249bcf310d76 0x1b2c7d04981943a) (w 0x2ea468c84f71b8e 0xe4c19a8d1b141a 0x24063608900937f 0x26fc2fc89c79aea)) (q (w 0x26024dfcba7066a 0x371c4c0c2f10d96 0xcd45d4856509ee 0x3ab46bc49d58726) (w 0x13ec20188c0943b 0x34da564c6c90c4a 0x38c46a24ad59002 0x230c73786c90d72))) (q (q (w 0x230e0cb8a8d0ac2 0xda46098ac90e4d 0x15841e180df1186 0x3a450e48c3951a) (w 0x326c5d88ce0943b 0x2b7e0808f7c9593 0x133c78484b10d55 0x16fc01a84fa95cf)) (q (w 0x2ec62bd8db4806b 0x3142461cb1b1185 0x3ec5484bdb8392 0x2fd64c98cd29523) (w 0x16c60cc84090b61 0x36f260ccc631e19 0xcc41744c51877e 0x31560c281890726)))) (q (q (q (w 0x24da34bc6970b39 0x331e0e489378216 0x334e0e48421126d 0x58c0b080d30295) (w 0x78c21785e499bf 0x32c07f41e38cee 0x34c66698a329a37 0x350e1f6826b0bb9)) (q (w 0x3ada574cae91c41 0xca46a44d45863a 0x302c5cd4d7592f6 0x251c0b389f69817) (w 0x35fe29289189af3 0x1aa235c46b07fd 0x3d7a035c89f0f46 0x1aec3d74d89951a))) (q (q (w 0x32e665c8c828f5f 0x318a6f7c5690a15 0x12ec22c4e318532 0x189464b4e438982) (w 0x65c3938aad06d2 0xd1c48a4c978dfa 0x2f41298026868f 0xa6e14d823084a7)) (q (w 0x193a626c3271899 0x1a3c6124ed19bd6 0x3c3619383ee9e03 0x4646374f13852e) (w 0x2db435987ee98df 0x2db61938ecc8fdf 0x1a4439a8279194d 0x1cac39386250dde))))) (q (q (q (q (w 0x15c42628e6b0a8a 0x1a1415c8fe6994f 0x9f44658e6f0c52 0xc9c1f846858506) (w 0xccc4c08a909197 0x55416c498181f6 0x89c6c54f2582ae 0x3cc603e813a9b17)) (q (w 0x3d7e03984091431 0x3abe1fa868f1d5d 0x153c2a484591f9a 0xfd4735849d1ebe) (w 0x33665578cd91526 0x198a4e5cebd1395 0x22fa75ec73104c6 0x362e19383b71b16))) (q (q (w 0x16fc2e085a50c21 0x7f42018625031a 0xa2c03c8c2f0d22 0x3c1ff4c2f886a) (w 0x3ee41ca8d8a9f13 0xaa41064f938232 0x3ee60768b149f43 0x3a92439c41f10e5)) (q (w 0x185c75c4ea5821a 0x742064eb98c2a 0x1e5200ec445087e 0x17227ebc0eb01c6) (w 0xbe22e4c6b709fe 0xbe61c98ae10eea 0x11f6240847d0b71 0x2a2c06a4ae189b6)))) (q (q (q (w 0x2ece2108bb29fcf 0x1fba126c24d0069 0x325c5034ff98ad2 0x28044fc89bb1ea2) (w 0x325e090831a9377 0x142a7fec07119f1 0x32f2817c109084e 0x109c2324cbd89ca)) (q (w 0xbdc2e750318212 0x142a819cb2b08ca 0x40d654984650e5e 0x2b1425584af02c1) (w 0x40de00281b31a4a 0x1d281ccef10f1d 0x17421940758516 0x142a81dc5db0bba))) (q (q (w 0x121427d487390e6 0x1cac12886c90c9e 0x1ddc1c98cd71bbe 0xeec6a144858ac2) (w 0x325a0f1cb0303c6 0x8ac65c4c9783ca 0x1efc5cd422f845e 0x350e0dc8e5699af)) (q (w 0x297c53387411399 0x14944d94e578a4a 0x40fe2928a32a07b 0x41063b687751405) (w 0x280272bce572079 0x97469b503d8fde 0x38ec5a9884d1cde 0x204c3f387a300d2))))))))) (q (q (q (q (q (q (q (q (w 0xadc44f88f912a6 0x299c4e68bdb0392 0x2f6a12eca5f1366 0x149412e406b80d6) (w 0x976094890f207e 0x299c53c8f7b0fdd 0x41043858ae51466 0x27ec81e89f29ef7)) (q (w 0x2afc3b8903d8ae2 0x41043858ae51ef6 0x395c30a825c9ef7 0x142c0e08df884bb) (w 0x3e0c4448a931cc2 0x65c2108d97064e 0x299c4e68a0313d2 0x3dec5298a5f1366))) (q (q (w 0x34dc7374e578c4a 0x264c7bf4d37909a 0x2ab47838cfaa087 0x410c53c87ef1502) (w 0x280c4f48e571f06 0x9742928a5314ce 0x316a12ecf7b207e 0x5b44a94aad9a5a)) (q (w 0x149472bca5318b7 0x40244d5425d84ba 0x1ac4924f8384ba 0x4074525406b99a6) (w 0x1ae37e806b2013 0x15c43f780471259 0x24bc49189191266 0x1ae035900919a6)))) (q (q (q (w 0x247c81fc1691285 0x3e0c0358a2b2087 0x2672035cf7b04ba 0x272448a89c119a6) (w 0x1a62035c25d00d6 0x183402389159fca 0x267619486db0dda 0x26cc4ad89a1133e)) (q (w 0x26ea4e0cf7b1356 0x1e8c5468b2b0aca 0x20fc41b88351dfa 0x24645008bc31da6) (w 0x974806866f0282 0x108403589c11ef6 0xca47cc86ec8cdf 0x27dc4ee86d50772))) (q (q (w 0x1a624ddc97b14a6 0x27840a083b90652 0x299c350898313f6 0x1ac7bd89bb0cde) (w 0x19be5f889188283 0x15c43f74699808e 0x26ee4f389ed0d43 0xca450386a11401)) (q (w 0x18344dd86db0dda 0x3dec12e8f570d32 0x183234cc14100d6 0xca436d86ed1aea) (w 0x1a6452989f713ba 0x3e3a34cc06b1ef6 0x278402383290c1a 0x1a645338a4b13f6))))) (q (q (q (q (w 0x11e0358f7b0282 0x25cc4f9899d13b1 0x3dec0238a331456 0xd1c4e2404780d6) (w 0x11e12e804700d7 0x11a0a0c173125d 0x248a1a3c25d1f56 0x9741a386999c1a)) (q (w 0x1e9c3fb4047808e 0xd1e350892c84bb 0xb6c0fe47f79266 0x3eac34c42db9ea2) (w 0x1d643b687f6933b 0x147449747f7925e 0x11c4e0c51f1377 0x272628e89b2938b))) (q (q (w 0x20dc44b82991591 0x183c50188c31832 0x10842b0899314be 0x272428e8fdd0ee6) (w 0x288a3b9c9c5008e 0xf0c5d585b101c6 0x1fbc44b889d151a 0x15846938a811ea2)) (q (w 0x27a45388a1f00f6 0x297c53c85a119a6 0xb6a1e1c9c90a3a 0x2a04144819700f6) (w 0x3dec52f89b314f2 0x1dcc1e1876f0eba 0x299a16dc047138a 0xb6e02382db0a3a)))) (q (q (q (w 0x11c16d851d1465 0xb6c28e89cc85b7 0x264c60e4047808e 0xf0e62d8a0285b7) (w 0x11c529892f05b6 0x14947f089be8ebb 0x3e043aec0470eba 0x26fc814875c8edf)) (q (w 0x2ea23aec0470ede 0xe4c19989810aca 0x1dce0b68a028edf 0x254c7df89530ede) (w 0x407a461ca530edf 0x260602389d50a4a 0x1aec2e48d1105f5 0x27265f889aa938b))) (q (q (w 0x26044e48cc71fed 0x183446189d506c6 0x1d7621080470eba 0x1d747bd876d1cad) (w 0x10fc2d58ee89187 0x1f9c5d588af03ea 0x2f6c44f889d1656 0x27a414484210392)) (q (w 0x16ac38481408b57 0x26cc53c8785098a 0xf3c0238a5314be 0x506461875d1ef6) (w 0x149481487f71245 0x5063ae8f7b0282 0x292c53385252039 0x149482141418282)))))) (q (q (q (q (q (w 0x50451585ab9466 0x1d7628f892e8283 0x35143fbc1671405 0x147c4978d3113d2) (w 0x15844d98a6712a6 0x50428e80470282 0x64787817c808f 0x50602383c3139a)) (q (w 0x1dcc4a982db1f7d 0x39aa0a0c14112a6 0x2abc7f3417d9e4a 0x10740be88771526) (w 0x1e8c5a981c10bbe 0x2cd432a81970fce 0x1be468042db8ae2 0x23ac39a856d0d62))) (q (q (w 0x2cd432e82db1126 0xb6e0cb8bbb0ae2 0x33646318f1313d1 0x5ac3fe8ca7120e) (w 0x224c45d88eb02fa 0x15c44c9883f1106 0x3f322b6c39d032e 0x2fe454689e905ee)) (q (w 0x704039887910ee 0x1e8c5a981fd02fa 0x65c16d856d0fce 0x29c450f8019139a) (w 0x3b3c75289e885b7 0x1a141b4836f1196 0x2abc24e8fb91f9a 0x21e443b87a3151a)))) (q (q (q (w 0x9e45388a1f1106 0x27a46268c6286df 0x223c45a8cd9194e 0x1ff44018aaf17c6) (w 0xb6c0cb836f02fa 0x15c43b78019139a 0x254c53c8a5f1326 0xb6e4d98c5b1406)) (q (w 0x280c16d8f0f1501 0x11c0a0861318b6 0x2b920a0ca3314a6 0x294c38582db98b6) (w 0x3d7c3ca86f686df 0x2dbc45a86550d1e 0x21f42ed8a93155e 0x124c217887710f6))) (q (q (w 0x1ca42a28cfb1cd6 0x28840de803b04a2 0x26cc52f8a71143e 0x52c81b442f8ae2) (w 0x146d0855d19f6 0x1b3c36882c5085e 0x283457e82f10d96 0xccc5838a9113d2)) (q (w 0xe4c16789931bda 0x1cb43c289531f7e 0x52e5298a7906de 0xc9c0b58f93120d) (w 0x21fc66c436f9326 0x200c4028be3111e 0x2b52217c5710ffa 0x2134441881316a2))))) (q (q (q (q (w 0xadc217817d1cde 0x1e144a9836f13d2 0x29c450f8a530e5a 0x27340cb801914f2) (w 0x184c0a582db14be 0x26cc52980470e16 0x41020a5c1411466 0x294c0a0814b18b6)) (q (w 0x52e2928faa8283 0x5040bec5250d32 0x5b40ba88ee85b7 0xdbe292801882eb) (w 0x502217c5250d31 0x5043b8866f0a4a 0x2754337456d85b6 0x5042b682db0032))) (q (q (w 0x15b60a08525008e 0x1a163b689bf06dd 0x2afc4fb89d506dd 0x50416d86850ada) (w 0xb6e28e8141808e 0x37ac1ce84511b51 0x78c54c8aaf1906 0x27a40858b9b0f6e)) (q (w 0x26cc4c98a03063a 0x2a047e78019125e 0x3f020f1c7270d7e 0x79479083c700be) (w 0x306c0f183cf0692 0x304c3938fcf0d7e 0xb8c16e8a2115ba 0x13f406f80f501fa)))) (q (q (q (w 0x17e51980190ac2 0x50402f84850fed 0x644a9892f0c26 0x1fda02fc2db008e) (w 0x24bc4a9805f1d6e 0x5042b080470032 0x17e0a0851f05b6 0x78e4a987f7125d)) (q (w 0x50416d82dd8a3e 0xdbc1c98bf486df 0x11c02f851f0032 0x17e16d81410ac2) (w 0x78a1b7cfdd125d 0xb6c0a0805f0eee 0x9202fc1410a3e 0x1024076809300da))) (q (q (w 0xe9c39a40258342 0xdac169406d8df2 0x36643ea81a10f56 0xbec087837503a2) (w 0x204c3d1878d1146 0x131475c4093856e 0x38243e9414194da 0x28f20e8c5f5065a)) (q (w 0x3f461e436b8a2a 0xdae1b58a7086eb 0x16d412886930c9d 0x31045f38d13130a) (w 0x19ac63543c786c6 0x12161948c6688a3 0x65c5638b2d0c31 0x70c73f456d8c2e))))))) (q (q (q (q (q (q (w 0x1a1654d87168c9f 0x10ca349c4770c6d 0xc5c335850f173a 0xbf237bc5dd0bc2) (w 0x38c075864f0206 0x7346ca4103856e 0xe2c68c476f8752 0x1dce63b8bdd18b2)) (q (w 0x1e360c4818b0da5 0x190e32183950e55 0x1f4e0538bf71f51 0x290a3fbc57b1db1) (w 0x230e28988a38a3a 0x241c53c82791889 0xebc4ca8d4907de 0x28cc5338a8116ce))) (q (q (w 0x1ddc28e851b1326 0x26065bb8f669197 0x167425c84df0fa6 0x1ec53c87ef0ad2) (w 0x146c0238a331a8e 0xf544c98a671502 0x117c23188cb0652 0x1c9c1ca838d0fee)) (q (w 0x156c24f81290032 0x7b446187770dfe 0x264c2b189b28ab7 0x156c3e9c7770a3a) (w 0xc74508455b9382 0x146c02348cb8ac6 0x158c023c8cb0032 0xebc1f548cb8eee)))) (q (q (q (w 0x335418e8393036a 0x12e42548980930b 0x1fbc03d85690b3a 0x1d745338a791502) (w 0x3c1c28d851d1466 0x1c8c1ca8671075e 0x15843e98d470e4e 0x156c46589850032)) (q (w 0x2b9c30847d38eee 0x30d419483e11a0a 0x318c38e8c01006a 0x1afc2b1855b072a) (w 0x1ddc4c286cb0d8e 0xd636485610a36 0xfb448382791b1d 0x28cc53c83af162e))) (q (q (w 0x19244978a671502 0xd4395851d17ae 0x6437e85610a36 0x11c3e98777130a) (w 0x264a01ac7770ac6 0x7f201ac0350a3a 0x65c03d8b4b04b6 0xd601a88c2808f)) (q (w 0x3eba2adca8d199d 0x158e2d285e5030e 0xd429581290eb9 0x18bc31381a4806b) (w 0x73c21389368e3b 0x67e0cf85ae839f 0x109e1608f210635 0xdb61bc836d1a41))))) (q (q (q (q (w 0x29dc4718e6511c9 0x189c2d08e8f0cae 0x1d761ca8ac486f3 0x1f4e380838d1bed) (w 0x230e113822b0565 0x176701805d1c6d 0x442465c37f1de9 0x30a45c241119e02)) (q (w 0x5141cc49818372 0x26162a38458828b 0x16f24cac4c9185d 0xd5c5f449bf8bd2) (w 0xfac12382311712 0x26461dc899107de 0x78445f82731b39 0xb1c68c49c98446))) (q (q (w 0x1c4c3798b4293ab 0x2ba24ecc5511956 0x22420049e1856e 0xcac0ee82130102) (w 0x28dc7a2408182de 0x13a43c6416f8662 0x61c7c288088657 0x34445ed44018452)) (q (w 0x14944c9478d9c76 0x1b543ac8bfc941b 0x283650689109423 0xcaa511c5251221) (w 0x344b2432b8dfa 0x3c724b2c18b030e 0x11e45ab4a3d88ea 0x62c0c285ba94db)))) (q (q (q (w 0xcae36f832a94ef 0x2d7236fc6470b7d 0x17ee0c581850bf6 0x20f2548cb3f06bd) (w 0x2d0c344483d8992 0x38f469e84649593 0x317256acaaf0cae 0x14324afc95f0666)) (q (w 0x16ec328818b030a 0x440038a208a1b 0x5cc5064add801a 0x2ba628a886895cf) (w 0x48a57ec51515b9 0x266a091c1870312 0x380460a88810d42 0x3400381890022))) (q (q (w 0x25dc5738967030e 0xca456e41238246 0x48e57389670246 0x48a0c4c41f0a15) (w 0x1c0088875076e 0x48e5738967001a 0x61c36b8ae30bc9 0x288443ac4c50316)) (q (w 0x22c442289830c52 0x138c20e8421083e 0x141c2858941151a 0x34003801110e6) (w 0x2df2314c98912da 0x10cc2518bc1095e 0xa2c43a88b7083a 0x265c313869104f2)))))) (q (q (q (q (q (w 0x44791885305b6 0x62c0c3800d000e 0x16a427e84c5086a 0x264c42e88b517c6) (w 0x18419f8fa092db 0x5c4222895b116e 0x2204506842117b6 0x34003801112da)) (q (w 0x259c2628187030a 0x217444d8be315ce 0x264a4b6c1231326 0x61c006805f1e46) (w 0x21d24c4c4fd0316 0x16b44c98a8d1162 0x260c4c489970c4e 0x1adc20e84210812))) (q (q (w 0x25b4283850b0c52 0x10ca314c4350b52 0x34200880903fe 0xcfc6344401830e) (w 0x331c45b895b0552 0x2204506842102e2 0x1c00886830802 0x10d40c38185001a)) (q (w 0x13f40918ae712ce 0x1432314c62912fe 0x62e0c58185044a 0x1c00886291441) (w 0x100416d4225801a 0x100627e89932036 0x288a286c3811199 0x288409182250216)))) (q (q (q (w 0x89600680070022 0x2ba212ec25d0519 0x340088007044a 0x2bf443442259326) (w 0xfac37589648c53 0x225464d83691306 0x22c44578a9b1656 0x25e432a86ef0d12)) (q (w 0x1b543b283bf0ea6 0x14544bb85711336 0x2b9c4b384c5086a 0x215431382250ad2) (w 0x265c00680070022 0x1fee3fd828c90ab 0x1c00888551441 0x14545104855801a))) (q (q (w 0x1c008886910eb 0x334c5064869801a 0x17a4300888110a6 0x1c00888691326) (w 0x21540c58123001a 0x15c431441238d06 0xefc508418b9336 0xcac4bb84011326)) (q (w 0xe9c64a42298452 0x48c114818a8657 0x10d45738967044a 0x3400380110d06) (w 0x62e2a38d228247 0x2c6c54683070871 0x14844b942258342 0x200a091cadd0246))))) (q (q (q (q (w 0x8a615b87fd1e76 0x48e091851d12f5 0x2882183cab31ca1 0x3400880070246) (w 0x10063b58dd88247 0x19fa21bc4370b59 0x9c62f085db04e2 0xae476780651d0d)) (q (w 0x21345a981f90576 0x28dc6e34065832e 0x23ac74f44398582 0x18a640788131136) (w 0x1d4c1f7896b07d5 0xdfc0ce89a490a7 0x5a400a4855939e 0x221428e8dc9002b))) (q (q (w 0x119c22e84610a4a 0x91461644678246 0x220632b8c9090d3 0x184a233c4671441) (w 0x22de2f285db03ba 0x379a4adc6b30a11 0xc7465985bd0bce 0x30f420d81b91a86)) (q (w 0x1c862d287210582 0x1136170844d0b7d 0x13ec36484eb1eed 0x6417282e119f6) (w 0x3854276836492cf 0x19dc682896692d7 0x1c0437f82310ac6 0x1e124b6c6e31326)))) (q (q (q (w 0x1ca439286730ac2 0x179c2db85b512ce 0x28840f285e50bc2 0x6e42d2896d11a6) (w 0xd2437182e1036a 0x3be42134785835e 0x28840f284279326 0x1c0c7de49678372)) (q (w 0xb6e29082da92db 0xdcc1c18f170fe5 0x25ee071800292e7 0x25fe58d8a9b1d75) (w 0x24ca4c1c6b10e25 0x147452b898982d2 0x5a44ab499792ae 0x269603f8b369337))) (q (q (w 0x2a044cbc525132d 0x9141288518941b 0x7243d04a118446 0x288e15b8c0a8f43) (w 0x12a606084a90171 0x1b6c194877b1ad5 0x2b8e4c4895695bb 0x17e4573c63d0b71)) (q (w 0x2bf63778b6095d3 0x2cb60e484210b99 0x8c259ac95b0e1d 0xb6259bcec3058e) (w 0x357a5a9c0e90702 0x11bc2064b5d8ab2 0x26fe2d289be96cf 0x168459481c91661)))))))) (q (q (q (q (q (q (q (w 0x2ca420482289653 0x379a114c2b71cde 0x118c2b34b298726 0x53c389456788b6) (w 0x3934606850a829f 0x1d3a598c10b1526 0x149403549e593ca 0x18a46fe406b8a3a)) (q (w 0x3672314c1c91e56 0x272628789c91632 0x2f2a5bbc00501fd 0x2b1a44cc8131132) (w 0x235c595888d086e 0x13ea21bc5a111a2 0xabc7384ac78196 0x2e761df83ea96fb))) (q (q (w 0x2d2280c5010b29 0x193a5e5c6d51842 0x27541f44be9857a 0x1ae03589cc93ab) (w 0xe161d383a90709 0x27360fc82f70e69 0x1ccc475889911c9 0x2fd63bd8d669133)) (q (w 0x33fa470c8e11511 0xa0c3484bf986d2 0x300620f8e4e97fb 0x302e2b8810b11c1) (w 0x303614c8c631a11 0x3076682863d1dbd 0x308603880670f1d 0x176701805d0865)))) (q (q (q (w 0x1cca1c2c3a30709 0x1dd46064c2d8746 0xa5c0538252981b 0x1cd675e873484a7) (w 0x1652617c75b1a59 0x30622b9c5730976 0x1dfc5394c198eea 0x156c4584a73855e)) (q (w 0x2dde0058b768ab7 0x337261ac0a30179 0x1da466d4c418836 0x3136139867e988b) (w 0x156e32b855b0d15 0x31764da83431261 0x15dc74d84790fd5 0x34ac39987110e26))) (q (q (w 0x1e8c55788dd1a1e 0x25ea633c6f10ffa 0x91c133497b81d6 0x3a44a2426786aa) (w 0x2c2a1aac9c31242 0x12ac68b49c386e6 0x25c2484c698866 0x10ac7604417882e)) (q (w 0xc2c06e4c6b8dc6 0xc6a06ec2c105d6 0x7840c0830b84e6 0x317c21941818dc6) (w 0x12b458c811f0026 0x2c46785dd0636 0x1b4c5c483610e0e 0x1b8c2d282c109da))))) (q (q (q (q (w 0x1c1e113822b0022 0xd6c38380f501b9 0x1b8c27686d306ca 0xbba06ec2c10b4a) (w 0x16ec12a870781ea 0x16940f08231036a 0x317e06e80110582 0x1d242dd863f1899)) (q (w 0xc5c369823105ca 0x32c06881810636 0x12b406e80110582 0x169462f85dd119e) (w 0x95417740d18dc6 0x4a63bc1b50b76 0x1122186c30d0dfe 0x10cc369830d0a7a))) (q (q (w 0x3f0c0c0811f01ae 0x12b40688c770462 0x37462f88cf0bba 0x1694371800b0022) (w 0x38744c740d18582 0x259206bc1850246 0x376091898f0bf6 0x13ac6828ae7001d)) (q (w 0x16c18d83610da6 0x8c416085d90866 0x3742d28cf31ac2 0x2882186c66b0dc6) (w 0xfea1b0c1e50372 0xd82224c5bd170a 0x794224869506c6 0x1694068830d0bc2)))) (q (q (q (w 0x339c2dc86e301ba 0xc342f081e50892 0x1b8c06e80d10b4a 0xff40dc8448861b) (w 0x16942ee85db03ca 0xd8637180dd01a2 0x6e429ec46710cd 0x13cc2de45d98892)) (q (w 0x2c7c36981b518ee 0x60418d8b190e92 0x17640f288cf00b6 0x37406882c10b4a) (w 0x288206ec3610dc6 0x16e40c0c69506c6 0xc346358fa70822 0x3442d2836101ba))) (q (q (w 0x16e40c085da81bb 0x17640dc8ce707fa 0x1b8c2d280d10892 0x1a541b1899281a3) (w 0x48c4c78a770bba 0x1b8c2d280d1030e 0x1b8c2188ec081a3 0x3462d280dd01a2)) (q (w 0x1b7a06ec123131d 0x48e0dc80090832 0x6060dc84190b7d 0xb0418e83b71c01) (w 0xc847b78f60830f 0xff2186c2c1015e 0x4743544361823a 0xc342f4836e87fb)))))) (q (q (q (q (q (w 0x179c06e85d50dc6 0x17a40c38a0301a2 0x188a0c3c0d10baa 0x105427d85650b12) (w 0x4a186c54309d2 0x14442a1830d0b0e 0x61c08f8e1512d6 0x169416084e90da6)) (q (w 0x122c6f3430d8dc6 0x6e46a182ef0e36 0x1d1c62644119882 0x14442f28cbf0962) (w 0x1066371812503ca 0xc32208c0fd0821 0x1064208887501ea 0x169437184e90da6))) (q (q (w 0x61c06885e70582 0x6d41cb82ee861b 0x158c0f0830a872f 0x37416086e30462) (w 0xc2e0c380d10bce 0x2f7c18e832103c5 0x17a4160896b0616 0x169437180f501a2)) (q (w 0x106661f85628823 0x32ec5ef838b146e 0x37416086e3063a 0x11260c380d10bce) (w 0x10661ad84190461 0x19fa208c11d0821 0x139a279c62308c6 0x7942f284f30e06)))) (q (q (q (w 0x9542268d4307f6 0x88c11381b505de 0x37416085a50dc6 0x10440c380d10bce) (w 0x405c33b88c884ab 0xe5c3c285630462 0x169437186ff0e02 0x61c2f380dd0582)) (q (w 0x17a41868a430642 0x1c84213430d81a2 0x174c33a862308be 0x37437185630462) (w 0x3442f485e7030e 0xd6c4b382ee872f 0xc841868255072e 0x1b4c20880d10bd2))) (q (q (w 0x95637185a50582 0x9545ef841905d5 0xb042d286e30da6 0x61c06885e701ba) (w 0x48c80b8f8884ab 0x13ac06e82e10732 0x6e409083fe8247 0x30fc33b812305de)) (q (w 0x1b8c2b1830b0462 0x179c06e82c10b4a 0x954208818701a2 0x3442f48fdc8247) (w 0x3442f4892f1406 0xc363718c9685c3 0xc321cbc1b51c3d 0x17941ccc67f163e))))) (q (q (q (q (w 0x37416086e303ca 0x116c0c380d10bce 0x10541cb81230456 0xb821fdc4490b4a) (w 0x9541fd83ff015e 0x3442f380dd0892 0x8ac1cc42558822 0xc2a170c0dd0582)) (q (w 0x7942f282e10242 0x1b8c12a80fd08ba 0x61c06885e701ba 0x10541cb845b0822) (w 0x6d463f42558b4a 0x280a170c3af146e 0x9cc170830b9fba 0x7942f285e701ba))) (q (q (w 0x17a40c385a50dc6 0x61e160830d01a2 0xe66339896d001d 0x3442f48187125d) (w 0xfee08d8c32830f 0x61e16081870642 0xbbc324838f0245 0x6e46a187210892)) (q (w 0x61c29e80fd015e 0x179c16085a504aa 0x2be20880d10bd2 0x166c50d83cb170d) (w 0xd2a068c55f0922 0x1d2c3a1831107da 0x34429784e90a22 0x17942f085eb1012)))) (q (q (q (w 0x16fc6fa81e50dc6 0x34670880af0b4a 0x48e19383b907cd 0x147c0918e571405) (w 0x3e8c0dd886901a2 0x3c0578d050b7e 0x7942d288091c22 0xc32068c53d0242)) (q (w 0x192c1188b1f058e 0x1b8c2f2867501a2 0x14f400781e50b4a 0x34142dc40d181ba) (w 0x8c40c3c64b0247 0x1d3c16385d10cea 0xee43b58f7d0636 0x8c212ac5a50dc6))) (q (q (w 0x2c047e181ab2042 0x2baa1c7c6e30bda 0x2bc682838f0696 0x794007805b04aa) (w 0x14f406880dd0a3a 0x26fc6dc8d6e84ab 0x9542978e551a0a 0x16c2158431015e)) (q (w 0x26fa068c53d01a2 0x169468281231b9e 0x12246b742558bd2 0x3e4510434b891e) (w 0x9a466f438f81e6 0x1632134c8c30566 0x3cc2208c45b08be 0xb142334117822e))))))) (q (q (q (q (q (w 0x106617881b905d6 0xbf2213c6bb1de1 0x10fa215c2fb1e16 0x127424b86370812) (w 0x1e3a218c6170fd6 0x2c2c2188497007a 0x142c28284e309ca 0x1fb469088a51a56)) (q (w 0x2abc54987f10fe6 0x2a241318d2a807b 0x15642af88c88863 0x113648e80dc8893) (w 0x314222ec75f1e0d 0x160c78244898ed2 0x139e1c88ba4892f 0x260217ccc5505f1))) (q (q (w 0x1c0c3fb44e981fa 0x121636d84848a23 0x11421d8c3b10fa5 0xed417044518bce) (w 0xf1e3ac83c685c3 0x362a2a1c0dd1b61 0x1dfc3b945598232 0x161e1fa89408ac7)) (q (w 0x1bda2c4c6e3116d 0xfd4439458d8dc6 0x17460f6899487eb 0x104e16484130a79) (w 0x174e3b387031761 0x14f210fcb1f043d 0x15d439a45d58012 0x17ae76488ad08b2)))) (q (q (q (w 0x26f22fdc2231875 0x14c438946378ef6 0x8d42d746a98de6 0x22d446b888d0d22) (w 0xc4a11ac6b711b2 0x1e9236fc31d075e 0x33140fa46f78de2 0x1c6e1c08ab683eb)) (q (w 0x15e2390c0f70fb5 0x366c71085070932 0x12660858a991526 0x8c239ac6cd0b79) (w 0x1d0e36782c71dda 0x98613082630b9d 0x98e2228b670885 0x39023a3cbe5025d))) (q (q (w 0x2e223a4c3a3138a 0x34c0b0474b8cea 0x195c44c40d382c6 0x110417f47678392) (w 0x4846194441885a 0x1dce21982708243 0x2bca242c1010909 0x113c2c647858b8e)) (q (w 0x2724719458d83ba 0x2bfc59384ad089e 0x1b3c1638aa311aa 0x113e0ee8f63065a) (w 0x9cc219805b16b5 0x12b658c84ad0156 0x18a23e9c4331a49 0x340a314c10b0ae2))))) (q (q (q (q (w 0x389415947f78326 0xfbc1f5824713ca 0x19a45e542478772 0x16143a842b38ec2) (w 0x6543ca48678e06 0x21d63b48ccc90e7 0x180a44cc52514fd 0xbac1768369031a)) (q (w 0xe546c146038c4e 0x95c247861c914b 0x22de1df8c448c3b 0x3a42467c6b70b61) (w 0x1e542f584531586 0x247620f8ce488a7 0xbea4a0c57115f1 0x259654c8a93171e))) (q (q (w 0x322214dc2a70535 0x2cb435c86bb1e4e 0x21e43598a9e854f 0x25ae0ff805c92cf) (w 0xbcc0e8850f1c21 0x6ac04041d18e5a 0xb46f840818bda 0xa7c125844b011e)) (q (w 0x6ac040820f1eca 0x38442f6805b177a 0x1cc67c408183ba 0xa7e3b58510811f) (w 0x112e1188b890fc1 0x15342ca84730e1d 0x14463ba8f1e88e7 0x16e42df81b10c21)))) (q (q (q (w 0x25b63178bfc8fc3 0x2b6a02ec48900b9 0x7aa4c0c4730a8e 0x1d8c51b41eb80a2) (w 0x136c25280ac8ec7 0x1f405f80b90906 0x2c245d440ad8146 0x26563788b60931f)) (q (w 0x70c40987e703e9 0x1ac19986d883eb 0x279651b806a938b 0x1ab425585e50c1d) (w 0x28fc13984cf1e12 0x1bfc14c8b030a22 0x32e411786410d7e 0x146c6ef8b091f9e))) (w 0xe4c4bb85611826 0x117c06b0432 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,657599221734318105),(12,1139537711398584407),(14,99143871148963304418385990),(16,29318849310482276865327108),(18,126034243265919892595023877),(19,7674764365755724210318),(25,1008912431551160473),(26,139103321989303),(27,71335183677961894102401192),(30,309073252423276170384538187657179788771233073170071596),(32,103374078441400680801665031),(35,89464237222577361268318233),(37,125730867955240634914242567),(46,77077913371533560258298049),(47,1139536063473451095),(49,12101573059248230899719),(50,419277059774614987902954369941925930410004),(53,1474612),(54,1720444882952609847),(58,10920981420936351916049),(64,631419243951064233740460114071),(71,12101519016052702650373),(73,4828255632155160073100154185134072239816556584),(85,74357461319992925010387087),(86,72543814219039465127682183),(87,127008962437301),(88,113260906021007),(90,9187550532977523703905),(97,16644251744),(98,1270064574820999191),(99,37783433354953239219109968),(100,15827698258648691277843),(104,42374010715946587046437480186510459012),(105,122058542571662),(106,12618144956902162448454),(107,139103724937379),(108,100067639189659),(109,14161494171),(110,1966243),(129,540419908405385789073630399235132445892629),(131,13023973324872827199510),(136,846779399837820634627183788036),(137,136349710737540),(139,828746454008995975),(144,1040432681274720391),(145,8707908163813708087502),(147,15790975927630359339028),(154,9482775003198496850098),(160,1657456611449118793),(162,9298023808193461969043),(164,9224358429639392583858),(165,16710901825),(167,14020088513049064087579),(174,14020088505352482988085),(183,7121258459653295325332),(186,9664471105),(189,421967749017621098016838501415330152333316),(190,16711942209),(191,77078356160951919358484642),(192,8707894651364148945029),(193,1148557009173881015),(195,70126147164367627486863533),(196,12617996332616364138518),(197,1711436585126076507),(207,13134568224772871004165),(209,10773132750418941878276),(210,51177306242105847302383458256748167174),(221,810742502202318980),(222,1026915284316102788),(223,4706083584322330994628697534021797),(231,463918594066161671),(232,77078208519438739678093481),(233,2150158273491089243907087965470759),(241,16644571288),(243,819750800968704134),(244,1035923583082487942),(245,1035927981531652233),(250,15975128093302922223652),(255,1148554809681158351),(258,7674534665130284777605),(268,1139534413736353961),(269,1148554810352263394),(271,631423775873361286408464285858),(272,307041168638452088749129302044),(274,15385071001762416197637),(276,255046176163273525740431646761),(278,940942028867029695485570416676),(279,5192923331156999191127708976988212),(280,102266259734690),(282,115154353768898377913335853),(285,819734303528632345),(286,307041168638461097597651427356),(287,11363685274753373192237),(289,128452353101016640017170444),(291,5192928282312656385221665146339472),(294,4787215711312213245700122248380584),(297,7674764375102714142865),(298,5050891988826462662457761843183748),(302,262462633281657466569179332624),(304,1612345296145604655),(305,99143871148959455724503044),(306,1035927981732978822),(307,105016045478050),(308,594278322283607341255663878288),(309,1144046262788145329),(312,628947897750361596845895565510),(319,572015983326904356),(320,87046828264671276278448152),(327,76473081297118850762317849),(330,1085469776657326242),(333,1085469776657268881),(335,1148541614736023735),(336,136342998818837),(339,31133049917346786107006998),(344,8855301943827497287845),(345,77078208564476386293039201),(358,837769598330101906),(365,1139547610224590935),(366,16644841664),(368,8449478085502700003490),(380,9335137974922383892649),(384,4686022490505305563183),(386,8376949633909195151582347344945156),(387,14056981996249889415216),(388,574474000741979680196495859848),(389,16644571161),(390,1040435979809603719),(391,1387141674270367780),(392,855785096552431766),(396,1148524020133961878),(405,1720444884026351671),(411,16644178017),(413,1121498015665127448),(416,936828446482432135),(419,594257162724064806676216750104),(421,1121523316177870989),(423,11364311342172256772116),(425,126035017979635242799349786),(426,963869286505037845),(430,123156576927769),(431,14020097521897922011165),(432,7342628389138786730116),(433,1153058409375260853),(434,1108009767241474203),(437,876630),(438,21104029996757999467943174895263260718),(439,16644243521),(442,1031425481885761669),(444,38388006967746293205286953),(450,314468808837270880602240155676),(451,1010191111911895880212456988738),(452,11474446838077608960055),(455,136349710721158),(459,8449626711987857039533),(460,631423777792034362898391646343),(466,115464222261428487545389103),(471,869299743725289634),(472,1139516821147631763),(473,1148524020670759074),(481,16644571233),(483,77078356174431381488050338),(488,108505778346419773397311553),(491,9408978994412817670306),(495,636375536251859229494211821730),(506,59157582676319694354885823030704128004),(507,68623971425745345577507974570825662468),(508,218259904036963),(509,8523224525002509590663),(510,67103426624814252624633998),(511,950348591616016516),(512,1148541614803255489),(517,126450683093017),(518,1459221259950268420),(519,21103644608690191010825628886476464148),(520,1144037465621446861),(521,594281042772579386687822831750),(523,8707854109071897665669),(524,69217939977471082215030897),(531,12617964799720780357639),(532,9445818464106941358256),(533,767611684168060962188527058950),(534,10920801280799883444249),(535,136904230830145),(536,1720444885033271343),(537,963883583378350214),(539,115154243088435036375621705),(540,75262753538481367301767316),(542,15033639008),(544,180757986115227590320183255062),(548,136354543149262),(549,631419243840500862888850063522),(550,140204443983974),(551,5050914272654343720800708505968802),(552,9076883578784258318534),(553,1287493794168585036344339250396331564879129902389621647573349841289220),(556,15053020595190753755202),(558,1148557007093506231),(560,932334193106534532),(562,15237506057473788264470),(563,80273342496881),(564,1148555359436914863),(565,65894242622850078675615876),(569,114860939934234693262360653),(573,129661279064764051601522700),(574,1044961022799651021),(578,1121502422369714199),(580,140203907473601),(586,13577312605488510918735),(587,140202699489376),(588,4605248179172709738345306038479912446600773657),(590,15237582624165011775561),(591,9445872513898734166197),(592,126941269766614630185615374),(596,932341889620869256),(598,42207978933217037973738369961749446855),(613,34156139337704901708029969),(614,122407871739043814562168848),(627,869294245831614633),(628,1044961019980849285),(633,76776087835077566113726638),(640,37783433305411993916276796),(646,4612194980714175078429),(651,704536),(652,633902075796053850299794063534),(659,77378373754333815486300305),(660,6443040792),(667,1270067325613342747),(668,15495837029652341907482),(670,131951194325124),(673,9445881515600564813974),(684,69822587372734632858689681),(685,38387564223370526038982704),(689,8892344059559383834786),(691,138553499295951),(694,3948067158065498464297),(697,12987079838376689000521),(700,17614218290707897049534109230584750124),(702,136354543165644),(703,1148554259522642124),(707,119998505593084561550655492),(708,5030631864864080937448332884230327),(710,4888635188482085828447941007114409),(721,222108194734179),(723,15436906723),(725,13422567496),(728,13134536697924534214661),(740,13208364209366274596947),(741,1612356293946564646),(742,31133049903827740552118294),(744,61151141169391593414703951042989858833),(745,1148550411634614491),(746,8855419053362740609158),(747,77380661164111953577394321),(748,594281345004146879235148103814),(751,1071984270166769830),(753,1148554810352246968),(757,67798375979969928268801065987965812802),(765,138551351550127),(769,3732411555168788437774706762621020),(771,1153058409308160169),(772,9408979025199747227810),(780,195720251220004),(782,138554371768461),(783,631419243840446821342454792354),(784,77682892857727284460273842),(785,1144052860663316666),(788,314470925933356879279032705049),(792,539068416266718458408634578121970246172713),(793,13134644785966536564809),(795,9187586566722411831477),(796,1540282755714834454),(801,9445872508950931841197),(802,1153061708514443439),(806,136895707807769),(807,2150098843603716459575852614696964),(808,1135039063399170220),(809,1121500773102297238),(817,13503521126143398363182),(818,13503584177088541343790),(819,13503584176538181550126),(823,105563317608512),(824,626469297182814283415147675800),(828,1148555360443424943),(829,1144046262788341966),(830,1080995317645164718),(831,1144046262788145326),(832,1144045712428351662),(834,1878069771338743868),(839,1540282755446136851),(841,13429734148748914237484),(843,77380144862470413355827420),(844,123155503644737),(845,77078097884012491241300130),(847,9076626847213997441172),(848,4685981958111478079561),(849,38388006895667805359087654),(850,12101573059248230899720),(852,1711436584253612092),(862,1909593318791725106),(870,124809335308436),(876,9408924951217289207970),(879,609124836751527081486377599138),(891,14020097521898996146268),(893,1148550411231920273),(899,846776247694688403),(900,140200014946457),(908,1477295585937137734),(909,11363757328498918924313),(910,419248647526212502388084480795719975976966),(912,7121289988698641997957),(922,8560320695475333529748),(926,846777897163571333),(927,76171182117838041390874757),(928,3984960646211910934569),(929,72846230064824316528500898),(931,1481698022776799240),(932,2576138397605750055805788902318102),(933,9408970012505484394658),(934,633902378359595187678180262094),(937,1153061708313116862),(938,125355601207437),(942,1139516821416157346),(945,636364051456599914313369657480),(947,38387896287281848330412073),(951,38387896273771052065546287),(953,42207978933214922353554038862598701190),(956,1724911646188912676),(962,7748727257969004527485739950465046),(963,1751936540138848260),(964,14093884496544566927454),(965,124824616366432827151122451),(966,255046176679795871702692831273),(967,1787965337157812228),(968,1153058409375260841),(969,1823994134176776196),(970,1842008532686258180),(971,9408947487359716966578),(972,126033542186047456325828627),(973,15385147558008749203476),(974,13134536697924198768681),(975,31133308234815862091358230),(976,11437445226701668032534),(977,3547445),(978,14020088513050473963612),(979,1751958533056086060),(981,1769972931565568044),(982,14352044320389790793794),(983,12618036865012607639574),(985,3252501),(986,631417429234187251788138356884),(990,3514649),(991,3547417),(992,3219739),(993,3318043),(994,3350811),(998,3350817),(1000,262460819671553603842240454660),(1001,40878466961410820634118651451989622918),(1003,3252519),(1005,7121289988698641997972),(1008,5030631864259581138656470505128069),(1009,38388006967750141026107440),(1011,3547433),(1012,14794766178158820032578),(1013,14942340130748496445506),(1014,1783483730447679532),(1015,4685981958111276752969),(1016,1819512527466643500),(1017,1842030525603495980),(1018,128452427041132916653998094),(1019,13134536697922923634729),(1021,123615026459538941398024208),(1023,13245334269153927553118),(1024,11437373169107428777991),(1027,7121298999747529744529),(1028,1121523316177813670),(1030,3137847),(1033,3547447),(1034,124826092304153396034289690),(1035,311998672742776795077575876647),(1036,14020088513049668362285),(1037,9408961009155191931064),(1041,1148554810352263352),(1042,40878608940755437874414784485063458950),(1044,3547457),(1045,9076626847213796245567),(1047,3252549),(1048,79171346989081),(1052,1481746407194722384),(1053,1148553160883421371),(1054,13245271191818223099912),(1056,126035128804232467466305562),(1057,129661795582611912733114394),(1058,14610298737421724516418),(1059,138554573168781),(1060,1878068121400131634),(1061,1896082519909613618),(1062,11363649242107862130708),(1063,1544801748974714930),(1064,77078245480477032680243350),(1065,633902378396380563593334554786),(1066,114859316620751259287593005),(1067,9371909852130196578344),(1069,37783433354953239219011613),(1071,3514711),(1073,864771401797632064),(1074,1135007721545826428),(1075,1153061708849963198),(1076,1031448572636569773),(1079,12876304794493026664514),(1081,123615100264526885496700934),(1082,77077913376038258994585776),(1087,3514721),(1088,108203546837467422681391177),(1090,684627416702812184),(1091,1008886589873487968),(1093,1616845598848942160),(1094,3449189),(1095,3481957),(1098,14020088513050473963580),(1100,16912687228),(1101,3481959),(1105,15101247574),(1106,77380661434330680401526957),(1108,7342659926432953974919),(1109,12618144956902162350131),(1114,3481969),(1115,1148550411634589889),(1118,1860053722890649650),(1119,8523251547150365327510),(1120,13134568224770857803817),(1121,1080966726785761424),(1122,51177427936563469212387987541813526534),(1123,68915560935102388437680265),(1124,136354073264332),(1125,11363757328498919055401),(1126,4612194980714644938793),(1127,13134536689678197006341),(1129,1126035161940942995),(1130,8560329705973257527465),(1135,125351037247513),(1136,38388006882169101574660118),(1144,40877614983828106289944744062851145801),(1147,1491011),(1148,255046176679795866753950859272),(1152,76473745681695617339662520),(1159,548888),(1162,631425893781221132213648031906),(1165,1121500773102297223),(1166,12101501009351378804744),(1173,15237573608719084118071),(1178,1148557008569901229),(1179,3800421130838347137049),(1181,314317488360671302127272026096118809958098534073180186),(1184,38388006895679900658098201),(1191,1387199398966370324),(1196,1148557009375518910),(1197,1540298698364862486),(1198,1148554809747972277),(1199,106113812078644),(1200,138003474841748),(1201,14093884491595489370191),(1202,15237402456538739040278),(1203,1589839394113216572),(1204,1080995317645164711),(1205,77078208564475836403204296),(1206,13577366650331427348521),(1207,115461677079162465094197310),(1208,1148550409084174481),(1209,556765430383695264656238594625199506169885),(1210,9408961006405741690977),(1212,9408965514402811355326),(1213,14499438108649850052614),(1214,9224493560170953719986),(1215,15385147558008749203492),(1216,284381912989084402944574317364699373442528071626801198),(1217,1711436584522055740),(1218,1010196854899879905402200621122),(1219,9445818439364641202338),(1220,1143997876692328477),(1221,77378373745326616365777041),(1222,4612235513113841639501),(1223,633901773564526864856119681192),(1224,633902377732338309336034369698),(1226,38388006895661207953637405),(1227,17047691390),(1228,14021128846212858257453),(1229,139646433239065),(1230,15033630785),(1234,70126220762169645747806343),(1244,684626314707312664),(1245,15100739608),(1246,9445854497302006735029),(1247,1121523316177797284),(1248,1843224),(1249,20771337592410081520240228793716146205),(1250,9408924951215812583476),(1251,9335174030110970650808),(1252,5152326320672602172008432993231014),(1253,9408920425622596403252),(1254,63476640706446059509822717908278763528),(1255,14020088513050473570349),(1256,12986944728738600427593),(1258,5192893603971444587754762314080418),(1259,69822587354720235020370070),(1260,63140865380791356107833936900438474781),(1261,1544788004811014224),(1264,26296424243129542303227924),(1266,869298643609600052),(1272,9150634525732254580777),(1279,981897982156210240),(1284,76775645023141754001875113),(1286,2080894),(1288,77380624486820780614983845),(1290,15385147566807594008612),(1292,12101573072442572177416),(1294,419274401176599498545831742355587631128601),(1296,136349240836228),(1297,215423631761244696245591810068),(1298,633901773785977887723682726069),(1303,1540300897656692758),(1307,869298644079460514),(1309,42540285907390561996526975170991505576),(1310,1477231810236194886),(1312,105015642824869),(1319,1153027619828400189),(1334,269902968640626434001976442908),(1335,864783493941755929),(1337,8892402629996791210129),(1346,12618036868861838114889),(1347,1044961022798831685),(1348,1720444885033271358),(1349,1720444882952806462),(1350,3416421),(1351,3023205),(1352,11400659863431165681693),(1353,3383639),(1354,2810185),(1355,1481735960290443286),(1356,3383607),(1357,3416445),(1358,3121505),(1360,421971238626495623837783361260723659489286),(1361,1071984270166614182),(1362,279807395833728110513388732462),(1363,9298185895992430764099),(1364,12655038443398636167190),(1365,1540282755446104086),(1366,9445881522749135790263),(1367,3383679),(1368,3137917),(1369,3121521),(1370,37783433377478385121067088),(1372,119859049816219),(1373,101715093749800),(1374,1148557009912430812),(1375,1157564209166024768),(1376,1157562001754161216),(1378,106115691282594),(1379,990907379897000083),(1380,61147023387114284271687726732105170990),(1381,12885491776),(1382,1253448),(1383,136899398795288),(1384,10201137176),(1385,589848),(1386,68625127698899583332016240310006505542),(1387,1148524018187550862),(1388,38387896287284599256899625),(1389,2271904730338006202848682145497134),(1390,1121528813735911607),(1391,1130507972356915223),(1392,594281345004146902877802709192),(1393,139648178307169),(1394,141295700901952),(1396,9187564042126802657476),(1397,1148519072331514006),(1398,1148519072331612310),(1399,2810167),(1400,101709120864280),(1401,115465033918161135642271766),(1402,1153061705292906672),(1403,9445881522749269713084),(1404,38388006882169101775986713),(1405,3121511),(1406,75864707303714712369528861),(1407,869296994543542434),(1410,1724940787072729168),(1411,136349710721076),(1413,262470492037476332793191841836),(1414,103366442524819),(1415,1396163716931960851),(1416,314467903397401870129397424169),(1417,1148541612990840974),(1418,107605761594955099728412677),(1419,633901772789642017670159417489),(1420,1144046262788087982),(1421,3416373),(1422,8781695141206178586793),(1423,1148522920622260386),(1424,1139514621721690274),(1425,1148557009912398008),(1426,9445854497302006636713),(1428,8855504620655411175605),(1429,3383655),(1430,31133049917338539434254358),(1431,14942159953224739758086),(1432,8377244302933689243461209767206937),(1433,1121499673590669445),(1434,940937797626638517488289628182),(1435,609124836788429574634028155030),(1436,115465033918152339079282710),(1437,15237582613719651172374),(1438,77078245453459833969107097),(1439,3121461),(1440,1117010917370028164),(1441,309519165997544756919495245870),(1442,1391681012522254396),(1443,6789217068525815013509),(1444,38388007008281438160666684),(1445,10920927384338228887560),(1446,1715901697953677334),(1447,1148555360443572417),(1448,11437553313092724973609),(1449,11363757328497979400217),(1450,2531625),(1451,262472305979671133941301526556),(1452,5152286701149666042906178862850184),(1453,76775054650753708889129102),(1454,123709756571796),(1455,2150190453584585897409895756611588),(1457,1711437685778513980),(1458,136902083264576),(1460,3449175),(1461,1387141674270367764),(1462,1153027620096893081),(1463,3449161),(1464,29319919527915765965029384),(1465,279803768023152502811975254024),(1466,38387896201690914952200230),(1467,98966248267911),(1468,900803498021822473),(1469,76171182117838041390874820),(1470,9445818439364708327569),(1471,123158187737113),(1472,136905304703072),(1473,138555176222816),(1474,1044961022799282309),(1476,1148555905367113890),(1477,3023145),(1478,38388006967746293205008422),(1480,28412966863738020437475350),(1481,28412966809694825110355993),(1482,136901412061238),(1483,14020088513050473668653),(1484,136901412175926),(1485,84628017435285879810891796),(1486,1153061705292939448),(1487,633901471333153050184327233708),(1488,4169450589554852831249),(1489,21104030009139818081447655068085469228),(1491,16711680064),(1493,3514697),(1494,9445746397716005118097),(1495,38388006967746293204910118),(1497,99135717629532080812924953),(1498,7748194942241286616875219410231340),(1499,846777897297813668),(1500,1950085029682266120),(1501,4685981949314176983088),(1503,636376444237428443040021217320),(1504,12101573072442572193800),(1505,99136086609449551411879961),(1506,1711498158918287452),(1507,1121496924677243028),(1508,34156213174254881670037540),(1509,633902378322665666335762530401),(1510,940942028867029695485570678852),(1511,15237433991081509568534),(1512,2576145826757216852107715328679984),(1513,828761849185206425),(1514,1391626030229389320),(1515,9335137994716412084412),(1516,37782916814594527581405220),(1517,108202661339699891323461673),(1518,9445818439364976771234),(1519,828761849185280148),(1520,63477573991950504935607605853692813374),(1521,3481929),(1523,1121499673590669476),(1524,2150098842696874520912291057254404),(1525,9335097462319832473764),(1526,3481897),(1527,105559626350617),(1528,12885696537),(1529,14508622630532926236950536),(1530,1121528813870129336),(1531,869296994543485073),(1532,9445818439365110669373),(1533,574472489769213077312093102117),(1534,13577312604387119833129),(1535,9187442420738211446838),(1536,846789373845033079410140831769),(1537,9445602261634590720145),(1538,9445602263833815302289),(1539,9445818439365111021743),(1540,77380144655277889710121122),(1541,38388006895679900456771609),(1542,9335137994714264248482),(1543,8523251547150365376687),(1544,108203546837467422882455593),(1545,1153060608667295932),(1546,9408708773487305965734),(1547,846777897163235461),(1548,9335137989766461898914),(1549,9076843046387410083975),(1550,8892371100950639263949),(1551,38388006967749041380261936),(1552,14647043593583743614985),(1553,1022420481855627428),(1554,1033125766064871882756),(1555,12101573059248096878609),(1556,1022418282630906004),(1557,77380661420849018577494191),(1558,14093884496544365289527),(1559,140204713058509),(1560,12618036865012607426579),(1562,936845489248239751),(1563,13208364209365737611302),(1564,936845489248206983),(1566,8449437547608159715461),(1569,9076626847213997645974),(1571,1612349146651205670),(1572,13577375657532561612848),(1573,999900284628361366),(1574,1144046262788145343),(1575,554652452634508220337224466528),(1577,8855121781692070961176),(1579,792725353370058887),(1580,9445602261634255257762),(1581,16643792961),(1582,9298280511169976664088),(1584,1116998822943662096),(1585,1139516821281816738),(1586,138551150149807),(1587,51344007512730298545539453113579569196),(1588,631424986976031819071848169606),(1589,8560329705973458854023),(1590,28412966854740718129430536),(1591,869295895434543257),(1592,1720444885033402430),(1593,767600205018338591858888204310),(1594,106115690905654),(1596,1130533264211607716),(1597,77380587570812985120686244),(1598,77380661402821424854696098),(1600,15385435793333240111145),(1602,74961592026242138244259972),(1603,1026918033095172228),(1604,13208332681418425950249),(1605,16643792921),(1606,9445881522747994783951),(1607,9445881522749135503548),(1608,13208364209366475923529),(1609,13208440776058035019846),(1612,9408979023552426025150),(1613,13208364209366677250121),(1614,869298094457921712),(1615,9076667383459068944534),(1616,74357719601440902302277839),(1617,208924121587772),(1618,14020097521898996146236),(1620,208915598762076),(1621,1711436584052023325),(1622,136347831246941),(1623,1720444884831576111),(1624,1148557009039663292),(1626,277330607695589446404865884176),(1627,13134568224769045602309),(1630,1540282755445891091),(1632,1112492474403037348),(1633,1396146124343336982),(1636,15385071001762416369684),(1637,67706967156864590407270454),(1640,38385793119740276307787798),(1641,3800421132487614603289),(1643,130869430035545445743403028),(1648,12101424440460527869977),(1649,14020088513049668231213),(1652,140204377366732),(1653,1333088032240345093),(1654,7932969250889076744342),(1655,9297974246605583335548),(1656,1085481321462112396),(1657,8892375605650314944687),(1658,9408947493957323702462),(1659,1333157301674344456),(1661,139104865722574),(1662,136349106315293),(1663,9445818439365111021713),(1664,59152937974807478921969944492704645156),(1666,125908712800453),(1667,9261292448533922095272),(1669,6510264345),(1670,75264044833085625088704680),(1672,2941239),(1674,13577366650332836921392),(1676,1085473625552068770),(1677,810731505945059460),(1678,1130504673687797908),(1679,38388006945224996063772752),(1680,2576128491667288936085707345477676),(1684,115154353777909426801123369),(1685,1720444885033402462),(1687,1085481871150817420),(1688,74960779977655086718722073),(1689,117654254436377),(1690,3456759802610970293228846808983953707041439748),(1691,51177428023221085351112044226535464966),(1692,936845489248256133),(1693,14020088513050138124341),(1695,855785096551391255),(1696,38388006967749042118557776),(1700,9335137974922451017890),(1701,9408924972108614082722),(1702,1540298698834763798),(1703,38388006895683748747452445),(1704,9408979015304142626978),(1705,465523892125557326400555437718122614956036),(1706,2576128490155799620174094440783916),(1707,1148550409084141744),(1708,68915560935102388437680260),(1709,9335178527112722612397),(1710,9335178522162772713645),(1712,8892375604550803300525),(1713,1153058409375654072),(1714,34714098371530974360876913147404806476809793323014),(1715,1153058409979633848),(1716,1085497268072390820),(1717,9445854497302611009720),(1718,16710811672),(1719,1121526065091354820),(1720,911199133069738041490151178309),(1721,9187519006128649724039),(1723,12618036868861838041110),(1724,123158187999257),(1725,1121527164602982497),(1726,1153058409308528824),(1727,136902083084312),(1728,3969679664935280474793129573946818688950059052),(1730,33249260510085932839911446),(1731,1544791303614152742),(1732,1878091761571389541),(1734,136905304703000),(1735,314470925933311835585707712529),(1736,12101573059248096747537),(1737,1855527031841275912),(1739,1603340847884836900),(1740,252559716987521837668862312452),(1741,12617964804669589348377),(1742,71939646596753318401589398),(1743,4612194980714980483113),(1745,9335174032860353724600),(1746,38386973832963681350492182),(1747,9408708772936409096342),(1749,115457101809195093984813111),(1750,9335174025162362724533),(1751,9445881516150320775343),(1753,9445818456959444811921),(1754,9445881521099398504670),(1755,9445881514501254799550),(1757,1153061708313141438),(1758,1153061708514320574),(1759,13577312605487772540976),(1760,140204713017569),(1761,2924853),(1762,1855516035382657044),(1765,262470492037476332790507159556),(1766,34156213174253781957345348),(1768,215426352508498191853126098952),(1769,9408970018003512787175),(1770,1107986675685154966),(1771,7121289990348714901666),(1773,8560118009301034123397),(1774,589385676195812714953657517110199597547526),(1776,1153061706366836926),(1777,11437553318590417379350),(1778,93696436884977388666396697),(1779,1135039063399170237),(1780,8523224525002509721750),(1783,1540353673946251286),(1785,262474118076966323544475885574),(1788,869295895434543127),(1789,1044961022799282325),(1791,1031427681043259561),(1792,8523251547150365376678),(1794,119687567288493311217205314),(1795,9408924972660920205478),(1797,16644177945),(1798,123151745294361),(1799,9076870067985173766183),(1800,1040457421293019305),(1801,981897982155882520),(1802,99516138307731),(1803,15237433991081979469849),(1804,77380587633858430155210914),(1805,62266801009150399167463567),(1808,11437373172956055117849),(1809,131957436235919),(1811,14093884498193632993367),(1812,1117002668414541833),(1813,31133566520765789206003734),(1814,1071983720276615337),(1815,828762948495523990),(1816,9335137974922786513058),(1817,963883583378350217),(1818,950360688592978068),(1820,10920927384338698674184),(1821,11437445230550093045801),(1822,14093884498193834369086),(1823,4685981949314176983048),(1825,123314344747334449559576642),(1826,38387195256937462955900969),(1827,12101528030949210136644),(1828,1391638675888308232),(1829,9445881521099197178046),(1830,15237433991081509568537),(1831,103367843486942513972305945),(1832,13577366650333441073200),(1833,15385134050510213890067),(1834,9187518997881305768086),(1836,12101951383607364100113),(1837,1603336999258267693),(1838,124826276812127629019258942),(1839,10920801280799883427865),(1840,15237474527328594370598),(1841,15237474523479968129046),(1843,38388006954235494054682697),(1844,12987079838376689066064),(1845,106390158108042179981795401),(1846,10367565622014466637846),(1847,11363649245956354228265),(1848,1153027619828457648),(1849,1855614445700350032),(1850,1387177408666705956),(1851,12618144960200965808201),(1852,277331515939669825596911108140),(1853,9076653869361651925031),(1854,12101424440460393652249),(1856,1711436585126060123),(1857,9445881489759759958192),(1858,15089828501747556081668),(1860,1711436585125765173),(1861,517249969098023311461261407400700556984364),(1862,119688342123810798424244268),(1863,14093884498193834369118),(1864,3657466509065925752195006043365936717879115780),(1865,119989097659022580941733892),(1866,12101519029247312207942),(1867,17614340000011127101951973209923690502),(1868,262474118076930293647676858374),(1870,1153061708313141441),(1872,124825391327875845084078121),(1873,13577312588992816218159),(1874,14647106643980540108804),(1875,11363649245956488470569),(1876,13577312588992682000429),(1877,12987016787982040137801),(1878,10330568516986596392967),(1879,123625283051928447866822660),(1880,14905446623357811671084),(1881,732949363068065805943653335046),(1882,1148557008100139191),(1884,202326246514768),(1887,9408708772937214402710),(1889,74356059178275094828253334),(1890,1333091880732368901),(1891,49183504813245866964854251157456994308),(1893,123324527485173324740878398),(1894,1153027620096901303),(1895,14610330271413866733609),(1896,77380107959970117470134462),(1898,11363433064927097757716),(1899,9445881521099398504638),(1901,12101455965657785245703),(1902,13208364209364596613161),(1903,1085497268072390852),(1904,574474000446768720773330813060),(1905,124826092322162295106363431),(1906,8892344059559316725922),(1907,855785096552431751),(1908,13577312604387119996969),(1909,9408708777335999340706),(1911,13577312605486631723077),(1913,9335065917328412975266),(1915,1040457421158785193),(1916,105015642783906),(1917,5608377720134768689176),(1919,129661463572743782413180940),(1921,1896106160080855138),(1926,9445602264933259935897),(1927,9445881522749135708353),(1928,63477573957288180182837350397078986774),(1930,1008906931979452512),(1931,115465993148859566883962927),(1932,9445881522749135691999),(1933,16710893640),(1936,136351724003460),(1937,616563963369094323334083297414),(1940,99136086609449548123275269),(1942,1117016417277452433),(1943,13614192578987347722262),(1945,11363433067675876753413),(1946,9408979020254294057180),(1947,1148540513009492114),(1948,1116984526607818884),(1950,9335178533710396661980),(1951,623994323909329235073576566948),(1952,70126220762169095992148113),(1953,13577312605488510509093),(1955,9482747976646218530880),(1956,1148555360644874433),(1957,1657386792527716400),(1958,9150657044827889516646),(1959,12654826762671814287367),(1960,108203546837467422882717769),(1961,136349106053145),(1962,631424986976148929156377723030),(1963,1117015866313211991),(1964,616563963369094323335022846103),(1965,1112516666678870180),(1966,636378257774015576790543966358),(1968,609126650177158998776142250116),(1971,314470925933311839435676106760),(1972,3456787025699210412184038061023333265229160470),(1973,279805582297442758076450619465),(1974,1153058409173934249),(1976,9445854497301805408425),(1977,75264524430416589580189750),(1978,1044936280432255139),(1980,936862533758886024),(1982,1130507972356915350),(1983,9335137974922383736985),(1984,16644833305),(1987,314470926191660835908545536073),(1989,26297162171439285639913479),(1990,963883583378350223),(1992,99136086609449551411879953),(1994,49183728018801218013165088064927760390),(1995,77380587377133459648823441),(1997,9187523510829667180641),(1998,105563317608472),(1999,1747451636101980164),(2002,1117015867252736073),(2005,10201342017),(2006,628947897750361596845895303334),(2008,626473226597592430477972045996),(2009,77380144655278989490069657),(2010,1860118046267359326),(2011,1022608598670229528097451335705),(2013,15348082927576656674823),(2015,136349643186205),(2017,9408884439714383716527),(2018,1153058409308233897),(2019,3023159),(2020,76471347307691621823561876),(2021,1022421581367271574),(2023,1153060608063275196),(2024,15034032224),(2025,17047494782),(2026,136902620217416),(2027,15089733919008555704326),(2028,15100026905),(2029,1245249),(2030,16643530777),(2031,83569393803288),(2032,123155503390744),(2033,136899398737944),(2036,16644644960),(2037,136904499298400),(2038,16710893596),(2039,136895640641561),(2040,136900472733736),(2041,136899398991896),(2042,16710639641),(2044,8227819876156455968841),(2045,131948912320537),(2046,12101519016052702519301),(2047,756688306791841821),(2048,136902083346496),(2049,100062068129817),(2050,136901412257846),(2051,83572548182040),(2052,126458870825062),(2053,9408979015305954599074),(2054,16644243553),(2055,999912929481638033),(2056,16644841544),(2057,1013423728363749521),(2058,7637807827212045525128),(2060,1153058409308151977),(2061,1139547610426122409),(2062,126454038577249),(2065,589329584920738304981307015302),(2066,1387141674538803220),(2067,8377207150223629689048501349703702),(2068,15032918041),(2069,136904230830152),(2070,136902083805208),(2071,12618036868861837647879),(2072,15237506057473787895815),(2073,124825649622825273462874167),(2074,124826276812123779587629078),(2076,8052963389933746529860423050739716),(2077,609138438975003871660595593416),(2078,594280739471172763566899650624),(2079,109957672927257),(2080,141304224686144),(2081,109961364119624)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x307a255c39300d5 0x3d467745118a9a 0x19062908a348c1f 0x25de2d285e71ac1) (w 0x286e1c882a307d9 0x28fe36e87030ea1 0x1be415e83a706a5 0xd4e2138800857b)) (q (w 0x2954213c16912a9 0x22644988a7f0a3a 0x2a3454983f494ef 0x308c6fd82f0953f) (w 0x2b0e2928924956f 0x258e54589631aa9 0x38046f480811411 0xafc5f4408183ba))) (q (q (w 0x28265fb83ee857f 0x2a2e6ac80f10a79 0x2d22573c5c71c9d 0x18fc28c4b018de2) (w 0x14661ed8ac50776 0x2b4a31fc5151451 0x2c0e2908fd50c9a 0x2d4a31fc5210c7d)) (q (w 0x2c0c53c4a919522 0x44600f81109613 0x12ce0af84b302b5 0x394a593c31d00d5) (w 0x47429e4b498576 0x2d9e07a853c96c3 0x1aa4eac9d51475 0x13c1884987930e)))) (q (q (q (w 0x30343574a3b80a2 0x2e1e3ba85e70c76 0xc7417c8393131d 0x20741d542f98eea) (w 0xe4e44c8930863b 0x2e8a0d9c1b30e41 0x1eac18e4b8f8a9a 0x1dec3b2867e863b)) (q (w 0x169479f89be9747 0x245a5d2c1bb0bd2 0x2ec62928ba982e6 0x58a5dec7711379) (w 0x400c8024be580b6 0xb4a5f4c525122e 0x23943d18b691156 0x274a455ce2711d6))) (q (q (w 0x35c450c4c339762 0x169405a8655098a 0x154449e4c3b8bd2 0x31060b98930987f) (w 0x31022c6c7430b19 0x3dd42c647438a4a 0x33cc1968f6d0d3a 0x35ca2c6c5a50bd2)) (q (w 0x69234ec1e51152 0x24c20d2c2d501c6 0x3d6472a48a98a4a 0x7fc12a80129883) (w 0x1b5c46984f30e06 0x2e9411382230b4a 0x1ba451f44f3815e 0x2bae1e58aeb0b0a))))) (q (q (q (q (w 0x136a622c651006d 0x7444e444db894e 0xcb40ee8e111882 0x19ba0e8c5e90b4a) (w 0x272656e814b0a4a 0x2e2c3444c5197d2 0x35bc5fd862503f2 0x218c2f0841b0382)) (q (w 0x1ba4469869d0866 0x169436b87450e76 0x1954057806b0bd2 0x132c47a46e983fe) (w 0xd2c15886250182 0x2e14015812317f6 0x218c27584ef0e7e 0x2b847e188d312fa))) (q (q (w 0x7fc21985e10606 0x1ec3748d7d0dae 0x7444d080af00d6 0x163c29089f3098a) (w 0x17a42d280b51402 0x1c0c0c389fe8563 0x16c57541879712 0x140f28d7301a2)) (q (w 0x3f0c0c388d30562 0x13f406e86d703fe 0x169405781290032 0x22d461d40d18bd2) (w 0x61e47288e716de 0x61c71380d1140d 0x27cc0e889a100f6 0x169405a86550a42)))) (q (q (q (w 0x645028a010bd2 0x2d946bf80af0252 0x346628814b17d2 0x35cc39f84f308c1) (w 0x16945d18b1908b6 0x1d943b880dd0bd2 0x10ca0a5c3291afa 0x19dc13988090d3a)) (q (w 0x1454290814b03c2 0x113c040414b8652 0x61e19480dd0bd2 0x6ec22d80050ee5) (w 0x35bc4df8b7b04a2 0xac62f485a50dae 0x314406881870295 0x2fa42f485a5016a))) (q (q (w 0x89c31188d281a3 0x10cc622853d08c6 0x176c20a841b03ca 0x14840a582b10bba) (w 0x2bc2f485a50dae 0x35f43b2877115ba 0x1e0a0a5c5150652 0x28fa0c3ca390032)) (q (w 0x147451c42b18af6 0x14946bc89228607 0x34ea0a5c51d0296 0x52c5f4434b967e) (w 0x31ac20940d181a2 0x163406e81d10102 0x2fa4068832d1c5a 0x3102040c5a50bd2)))))) (q (q (q (q (q (w 0x34636788d50a1e 0x1b5c7ae87450626 0x17d43c881dd065a 0xc4c06883108297) (w 0x17d40ee832d0dae 0x7460b9892081a3 0x1e0c0c3801913ea 0x13dc1228fb08827)) (q (w 0x1e0c2098fc905d2 0xf7c133851d01ba 0x77419680dd0dae 0x1b1c626845b0f22) (w 0x9cc58c88d50d9e 0x204290814b01a2 0x3b82209c5150bea 0x104c6ed8215009e))) (q (q (w 0x1b3c6f481dd01ba 0x3441398b1911aa 0xcb42fa85210296 0x23543678de90232) (w 0xcb40a582731632 0x52e29080d10bea 0x246449f816511e9 0x14740ba818684e7)) (q (w 0xa40438bdf04e6 0x4741848ef91ec2 0x1e440ee80dd07be 0x1484068850f0232) (w 0x5d636b85f5065a 0x3740ba8ddb06c1 0x16c2fa81dd065a 0x2c746ce8aa30796)))) (q (q (q (w 0x77429080d10296 0x274a068c5f5065a 0x1d947e2414b9752 0x89441b8a1882eb) (w 0x61e038840901d6 0x8960688c3313b9 0x31a139c525122d 0x27b43788571187e)) (q (w 0xcfc31386ed0eca 0x1b5c2fa89eb044a 0x279c262808113be 0x3445cc80d113ba) (w 0x52a112c0d1172a 0x89429280d12036 0x34628e80d113ba 0x2d2c7ca80491785))) (q (q (w 0x65c03d87df106e 0x89656c8b0a8297 0x2462184cb051c4d 0x2f1a1b0c32f0652) (w 0xd2c16a43df831a 0xd2e1bb86bb0d66 0x48616083230241 0xc8c3b2899112b9)) (q (w 0xf261e48c0e8827 0x358a1dac3b5181d 0x2942227c7651322 0x11866c6851d1ff6) (w 0x10c448e89810e25 0x2f8c43f88dd1c4e 0x200c40287a3155e 0x132e37882d30ffa))))) (q (q (q (q (w 0x13be5f4832917e1 0x24846cf80191261 0x204277892506c2 0xc8c035832f08c2) (w 0x247474844ef97d2 0x13bc537891289e7 0x2fa4194832f01a2 0x13f428b44ef8a2a)) (q (w 0x15ee1dc88a48a1f 0xb0459983b5146d 0x188e04088de8b1b 0x2eac30c818b09e5) (w 0x1f7c3f28a8d1536 0x4243c987d91d66 0x170c4a2807b020a 0x2043858aa70a2a))) (q (q (w 0x65c3138187098a 0x1a7623088cd0702 0x23341c085151289 0x2a541fa46e988c2) (w 0x16440c580e309e6 0x2a3454d8a151992 0x1ec26281970296 0x23341b88627030e)) (q (w 0x3ae454786188297 0x2a9c34e86e90296 0x65c04085c30e16 0x25520a5c461098a) (w 0xad473d469d81d2 0x2c6c5f682d700ca 0x1a7409787b90f76 0x28145538a75076e)))) (q (q (q (w 0x65c09482cf051e 0x3e52374c07b098a 0x1945e182b90092 0x2c6c5f68be305ae) (w 0x65c09787b90f76 0xdac505835500f6 0x2fa436b85c30dd2 0x5cc311814b09de)) (q (w 0x118416785150252 0x2fb45a540658102 0xc4442681c11006 0x281424283b7056a) (w 0x1ec09482cf051e 0xe5476642b98202 0x27d452289d70ee2 0x194080812b0572))) (q (q (w 0x52c2778be901ba 0x19628a81730c46 0x28d446683811285 0x188c0328a29051e) (w 0xb3c28a84610252 0x52e292891e80cb 0x22a215cc05f1ad9 0x34415c8d7f1b3e)) (q (w 0x2b0c03284610102 0x3e1a15cc08100ca 0x15342a387eb0cb6 0x1bc456c80c70fe2) (w 0x262c1234355898a 0x37429289330eca 0x15c413f8354848f 0xda41bf8371048e))))))) (q (q (q (q (q (q (w 0x65c4878627119a 0x1b5c6b6805f1152 0xedc77342478296 0x13bc032824684ff) (w 0x118404080d117d2 0x2040328ac30572 0x14b402f40658a42 0x354a123c9a90032)) (q (w 0x15342a38a93093a 0x1bc465280c711a2 0x3742278857136e 0x131431389a3135e) (w 0xae648989a9134e 0x268415c83811271 0x1494489818702e6 0x189c5f48521134e))) (q (q (w 0x14541678247136a 0x1944d6846109de 0x3272032c0d10102 0x28dc6868be7048a) (w 0x119a123c2c1076a 0xb046ac80f50242 0x91c5f88f9c8243 0x9fa123c0dd0a4a)) (q (w 0x9fe07a846703ca 0x13bc032824700d5 0x1965f480d10102 0x189c5468a9b0459) (w 0x10ec6f78756845b 0x7dc7288ee90caa 0x8b43ef88591162 0x2f1c189818d0382)))) (q (q (q (w 0x3dc1b48b1f1712 0x2a2c0808b33168e 0x1b5c2e183fb189e 0x1cb4524862701ba) (w 0x26ac14482c10792 0x8b41bd894681ef 0x7de1448e5f0fbe 0x27dc81580f70d31)) (q (w 0x3de51c80dd0826 0x48407e83df03ed 0x48651589ab1492 0x4840fbc5251245) (w 0xf3c3c183630be6 0x9fa07bc0f70e16 0xb041da84390b1a 0x3de07b89f701ba))) (q (q (w 0x28e407b82db14a9 0xe044a340f78a2a 0x1ac4d588cd0243 0x11840688be901ee) (w 0x147404080651492 0x9fe28a8a38848f 0x91c144ca550032 0x11845f480f70a4a)) (q (w 0x34428e80650102 0x1ac6cf828881ef 0xcbc191832913ee 0x19452489ab01ee) (w 0x3445f4851d08c2 0xca45fa40658102 0x2774032842f13ee 0x19a43638e4a81a3))))) (q (q (q (q (w 0x147406840f78436 0x149463a834481a3 0x170c4f68f730566 0xb3c0f680650bde) (w 0x16c4229424781a2 0x2a6c5a48aaf1756 0x1f7c3ee87e5151a 0x108c2ef81c11696)) (q (w 0x1bc42e1841d083e 0x1fdc65a428980f6 0x11c72f8e7502e2 0x21643f387a3151a) (w 0x167c14480d510c2 0x1942f78683016a 0x277c0cb89e311ee 0xa2606882470102))) (q (q (w 0x39d40208ce31be5 0x2da40238e5f1696 0x23943f387a31536 0x1ec0cb88eb11c6) (w 0x19540b982888083 0x278c2e180411c4e 0x1bc4068808113be 0x1065cc8273048e)) (q (w 0xa2603586371865 0x1b5c03285ef0082 0x1b5c144404181a2 0xa2606880650bde) (w 0x1f9c0238cb51cbd 0x33fc1ce8a8911d6 0x274c3bd817111e6 0xda41bb837f06e2)))) (q (q (q (w 0x170c12385710996 0x23dc06880650d06 0x65c02086bb13c6 0xa2403d808113be) (w 0x3f12020c2731732 0x267c03280478ef6 0x2ec406840418082 0x1065ca804113a6)) (q (w 0x17c29283390031 0x1b5c2f78da30102 0x1044f580650a42 0x177c10184288083) (w 0x1060208b988407 0x7445ff4247a032 0x17bc1b180d10032 0x1040328d67065e))) (q (q (w 0x7443a18a0483a3 0x1946b383290a2a 0xaca0e8c0d10082 0x5cc5ff42898796) (w 0x14540328d6701a2 0x16c401042b99ada 0x1c4c7dd88d7111a 0x1ad40cb82d912fe)) (q (w 0x39bc15d86bb0d72 0x2dbc250402186ee 0x12ec48e809f0caa 0x1eb43d38e05016a) (w 0x108c3d887b30d9a 0x3bc201863500d2 0x16c43ce85af184a 0xb6406f8e75121e)))))) (q (q (q (q (q (w 0x39bc15d86b9032e 0x15442a6854506ee 0x24a41b080210a8e 0xcbc4898081124a) (w 0x1ac6b382b9048e 0x1942f7804106c6 0x74a034c0d103a2 0x3b14675808f04f6)) (q (w 0x1f9c5d58fbb184a 0x1a44498891151a 0x842a685510a8e 0xb6473786bb0576) (w 0xd841bb81971252 0x7442f7836300d6 0x91c4898081124a 0x359c19782b901a2))) (q (q (w 0xa22010c0650082 0x10406880650bde 0x2ed420f803c80d3 0x11cc1d083a51032) (w 0x1bc42b88a890e22 0x209c46e80691266 0x1e8c5578be310fe 0x1ff440188051636)) (q (w 0xae434185c30042 0x24a40408925121e 0xd841bb80d1065e 0x1041b1806b1ace) (w 0x2b4c0e880650bde 0x1046b3832917e2 0x342010c06501a2 0x194010877b17e2)))) (q (q (q (w 0x843bd8d7f007b 0x1494486402180ca 0x840b6803d0083 0x17bc31b402181a2) (w 0xb14383403d8dae 0x1a62b5863880cb 0x83a040c52515c5 0x39f2047c1d90522)) (q (w 0x2a6c5e6409f8d0e 0x2ada068c627151a 0x16ec4df84151bce 0x374c3ab40ef8b4a) (w 0x1a241ce85690caa 0x21e44588e210b2a 0x74601086d71016 0x1e64610874709e5))) (q (q (w 0x381422c87c50286 0x141a0a1c1690ade 0x1014359814313b6 0x62c3d2871705a2) (w 0x2a6c50a80d11d12 0x1314313818703a2 0xadc08582f311ee 0x2cc473941438042)) (q (w 0x74601086d7016a 0x74e4588a9f115d 0x9720c4c1891aa5 0x2a3454d89991d12) (w 0x1a2412f818910b2 0x189c0c381d30d22 0xbf440b82d4830f 0x42c40888051c42))))) (q (q (q (q (w 0x6bc0774189856e 0x265c0ba8bf0848f 0x384c14a842884bb 0xd0c2c2858b078a) (w 0x19a441189750566 0x170c2268d8d0ec2 0x5d47ce427b8bea 0x43c211850a8513)) (q (w 0x151c3798500852b 0x1e8c38e8b008573 0xadc1bb810f021a 0x36ac03588e111d6) (w 0x1e0c48c8b250746 0x8417988f70dae 0x7b438586830b1e 0xb6e4cb85710bea))) (q (q (w 0x19540c687790e61 0x24942d28d7b0b76 0xadc37886250c4e 0x90a197c5710042) (w 0x5dc0cd8095050e 0x11646aa87cd0f2a 0x2a4c24e82950d1e 0x234446c85510a9a)) (q (w 0xcbc5808711018e 0x8417988f70572 0x131437885711252 0xf9c13c868c812b) (w 0x355424e865b115e 0x24a417988f7073a 0x265c32d86888487 0xa043464287898a)))) (q (q (q (w 0x116458587cd0cba 0x2a2447388b5050e 0x31c2a3854d0486 0x24a401082f311ee) (w 0x13144cb86f10ae2 0x3ed443b4243879e 0x1c3449285951af6 0xdc41c082430c4e)) (q (w 0x15c404a836906fe 0xf3c26289970de2 0x21fc7358ad2812b 0x35ec32a873111d2) (w 0x15c4313870d124a 0x6bc55b42818de2 0xa562a8890c850f 0x2b3c262832f818e))) (q (q (w 0x265c37885710502 0x1314313832e8503 0xe4c49685710de2 0x5d480d877b132e) (w 0x24843038521123e 0xcbe28e89230a2a 0x1454490828905b5 0xd8e28e892305b7)) (q (w 0x379a197c32f2059 0x10542dd86950e3e 0x35ec77b81af050e 0x17d419789250b4a) (w 0xa1e28e89230c0e 0x24841b182890129 0x148448f85f50a2a 0x24a04ac51d1246)))))))) (q (q (q (q (q (q (q (w 0x20a46ee83d304b6 0x36944758045021a 0x24641d18dab0d46 0x24b413d877b132e) (w 0x6415b8931012a 0x1474491828700d6 0x170c28a86071242 0x7b401082f311ee)) (q (w 0x43c08840459252 0x2da46f182d305aa 0x23ac47288130f46 0x15c41d18dab1a9e) (w 0x8415b827b132e 0x2bc419c806b06ee 0x24e3418d6d03da 0x24c62e80190a2d))) (q (q (w 0x35b2049c33903da 0xb6c62e40958032 0xcfc049892d012a 0x3fcc1a1833903da) (w 0x14947f140938686 0x4464e78e8a812b 0x2abc45e823512c5 0x2d42cf811111a2)) (q (w 0xc2432a865d0cb6 0x131406385470a9a 0x8415b82f311ee 0x8d631385710de2) (w 0x248c49682811261 0x1df43b2877b2036 0x181c02289191242 0x24c04a85250a2a)))) (q (q (q (w 0x24e28e81f6808b 0x23dc17d82bf05fd 0x19cc6db41f785e6 0xa0672d8d8084f7) (w 0x1e8c0fa88011a6d 0xadc17988f71026 0x3bac2934287832e 0x15c468f42898bae)) (q (w 0x189c2b88354857f 0x105426d8c3885b7 0x189413c8c531ade 0x163c2b883090fc6) (w 0x35ec4128c1b0caa 0x84179843509fa 0x1a0c36b85e90b4a 0x1142928913098a))) (q (q (w 0x117c12a432f8126 0x2e9411382cd0732 0xcbc4cb81ff12ba 0x2c29289190e16) (w 0x24c6bd8825000a 0x10d42d284fd008a 0x1b5c01082f30bd2 0x26f400c400b8d06)) (q (w 0x24320ffc6d70ee2 0x389c4718a9b06be 0x18dc4b5806b132e 0x7fc498800b125a) (w 0x1b5c2f48d7b0caa 0x13f421a85251232 0x2654486400b8126 0x10d402f89310126))))) (q (q (q (q (w 0x1ac0cb8021056e 0x114489800b124a 0xefc15942558a4a 0x24640498255132e) (w 0x167c7cd42558a4a 0x2a3445a85af0d12 0x1a3a166c80b101e 0x32dc3c787eb0ade)) (q (w 0x1fb43f8818b0a9a 0x2a6c50a8cc91526 0x22c445781f5151a 0x2f2c32a86891176) (w 0x1d941668801077e 0x23344cb837106fe 0x24b42628627046a 0x24a417988f704aa))) (q (q (w 0x17c49880931232 0x65c01082b7086a 0x244c005892500d6 0x90a0fac0450a4a) (w 0xe041b8837f173a 0x24b431388cd06d2 0x7d42f786eb0dce 0x244c049891900d6)) (q (w 0x11421a805f1262 0x7d6292800b124a 0xefc121c8531e91 0x62c279868f0ad2) (w 0x22cc54d8a9316de 0x1a4420488b1115e 0x23b46298b791742 0x24a417988f70512)))) (q (q (q (w 0x131419a84351222 0x62e3b2892d0c4e 0xa540c582bf132d 0xf449684c50c4e) (w 0x249402f893103ea 0x11448980210016 0x24c21a85251232 0x3f7c2928acf1ada)) (q (w 0x1aa005c5250126 0x3ec03540459c2a 0x62e004846a81f7 0x26c449c84c510b5) (w 0x74a0facbbf134e 0x64c5fe8b730812 0x252431382db0506 0x15c42628169129a))) (q (q (w 0x23841d38ffb00f6 0x74e2b881f5207e 0x2fc05d82490139 0x7d600785d4813b) (w 0x74a124cd0b1471 0x42c37882f311ee 0x2a0e9c0210016 0x4c0fa42559af2)) (q (w 0x16b444786bc83eb 0x95628e8254852b 0xbec0fb86b90b61 0xb3628e8d78857f) (w 0x1f7a16dce0d0015 0x23fa197ce5f045a 0x1b9c601834382ca 0x95401e80dd066a)))))) (q (q (q (q (q (w 0xd564a3800b00d6 0xea41d385531a41 0x2a4c15f870f07ea 0x1edc5468a9b1532) (w 0x1bc417988f70f72 0x15d42bc43638c4e 0x204c5988eff05f6 0xad446e88d111b6)) (q (w 0x55461482ed194a 0x2e6c06f815102a6 0x29240cc819306c6 0xbcc47b818d01de) (w 0x840858a4d066a 0x2b0409481ff128e 0x2c03d8e3f079e 0xd544de895d132e))) (q (q (w 0x95401e8a510dae 0x3be2908a2b00d6 0x193c11684230095 0x39c0708153165e) (w 0x1ec08582f311ee 0x2a3420485b28097 0x12c5cd87b906c6 0x1eac3f887a90142)) (q (w 0x42c03d81651c7e 0x12e1d383a90c4e 0x2861418383065d 0x7dc44980e719ad) (w 0x28520c9c10b057e 0x64c405822d02ae 0x12e31380a10096 0x2862f084ad0bb9)))) (q (q (q (w 0x1aec07390390c61 0x2c3c2ba8b9b074e 0x1ef445d82ff05fa 0x1f9c54c8a931662) (w 0x7040fc87dd0fca 0x13f417988f70142 0x64e03d8e3f0216 0x64c2d2804b1491)) (q (w 0xf45288a4d01de 0x251c2908a2b0016 0x1b5c4de83cf1582 0x9541aa895d132e) (w 0x235a025c02100d6 0x32947a080ef9e06 0x189c4038369146e 0x167c2738ac50686))) (q (q (w 0x3f45b341938d9e 0x269479181d902de 0x64c0b288ff0552 0xf452880dd066a) (w 0x251c290800b09fa 0xf3c36b89bd1582 0x9541aa895d132e 0x64e02589ab00d6)) (q (w 0x26ac0c982471491 0x1ac01e83350096 0x4a412a835503fe 0xcd4123404b8016) (w 0x14f20c9c06b007a 0x3eb407e80f503be 0x28dc61180dd02de 0x2c2a0b7c0dd011e))))) (q (q (q (q (w 0x12c13f41998a96 0x342c005404b8a3a 0x3edc444422d8096 0x195405a859f0b5e) (w 0x2c26286270612 0x9747fd804b0042 0x17d40ba816f031a 0xf4025800b045a)) (q (w 0x237c36b806b066a 0x17d480d8193084e 0x74a05ac04b0016 0x24e403d89511876) (w 0x3edc41a88af02d2 0x25740ff899714ee 0xf41e786d7137a 0x12c094822d00d6))) (q (q (w 0x8400580b5086a 0xcd46018830816b 0x2d4373803d01ba 0x5a4035804b0016) (w 0x31a01ec04b0016 0x2d62b585470de6 0x15bc20f8a971239 0x62e007818a82df)) (q (w 0x12c005803d17e1 0x196c5a1403d9606 0xb3c1478d328097 0xc0c0058129007a) (w 0x2c09482cf051e 0xbf20c9c515007a 0x2c6c54c884d0256 0xadc5a587df0fba)))) (q (q (q (w 0x2f5442641d380f6 0x15742b281f483ff 0x1bc41c48de2845b 0x3ac03781fe848f) (w 0x9560b4800a80df 0x9fa15fc65b1aa9 0x7fa181c2550a3a 0x6fc04741ff80f6)) (q (w 0x23e11181d90522 0x6fe28a83031289 0xc0e3888b3f16d5 0x185c4d7830904b9) (w 0x1262184c1bf0016 0x14dc3c5432f8de6 0x6540bd858709ca 0x1fc408187c31446))) (q (q (w 0x2a4c17988f70fda 0x42c54c82fd0386 0x14745264355856e 0x286420f8b5686c7) (w 0x24ac206826309c6 0x1e4c3c385a3105a 0x654389862d01c6 0x39d437a8e8916d6)) (q (w 0x232c400835506e2 0x2c6c54d8a9917c6 0x23dc3dc87b70f76 0xdae03d82b705e6) (w 0x309c34884770819 0xa2c2648be3116a 0x1c4c31685568713 0x5e41c488d91d12))))))) (q (q (q (q (q (q (w 0x2ad21c4c6f506e2 0x199c422854d0c5a 0x138c1c484c502de 0x21b42d1882d1256) (w 0x1e4c3c387c7114e 0xe9c1cf897b0f1e 0x23dc54c8e211002 0x42c03d82b705e6)) (q (w 0xdac5cd80eb01c6 0x3e7a10ec6f5043a 0x151c50c83898f5a 0x168c427439982de) (w 0x138c35487930a0e 0x21ac13185570846 0x7ea1cfc713105a 0x108c0e38ce10d0e))) (q (q (w 0x18b41cc839f0f0e 0x1f7441a8e890e26 0xdc437a821d11a2 0x1ec15b82f311ee) (w 0x2e6c07580e30216 0x108c131421d86d6 0x7ec767882f0f1e 0xd5432787dd106a)) (q (w 0xe6603d82f311ee 0x63c4658b551cbd 0x2f5438d439f8506 0x38c1cc43a181d2) (w 0xdac10e8b9b01d6 0x42c03d83a1073e 0x164455a421d856e 0x6fc00584c503a2)))) (q (q (q (w 0x296c2d285e906c6 0x87430a861b0c2e 0x6fc00580210b86 0x5a44a6421d807a) (w 0xdae005851d149a 0x151c5858b691801 0x11cc1d388e5139e 0x389c46888770b2a)) (q (w 0x3edc2b88c0b0752 0x131417988f70de2 0xe6412e89388733 0xdac2f48d7b0caa) (w 0x8401e8169043a 0x5a44a4800b037e 0xe667f5836b8016 0x202c58d871b128d))) (q (q (w 0x1df405081c105fa 0xf415b86d71ee2 0x6fc08584fd0a42 0x17a42d280210016) (w 0x3fc2050c72d1fe2 0xb34050899702ea 0x1a0c10e836b0732 0xcbc3fe40a18016)) (q (w 0x23dc1a58b6b0606 0x7045a6421d85e6 0x23c4cb8fad194a 0xb6c4fb833f02ea) (w 0xf415b82cf0dae 0x8400581bf0216 0x48405085a90d06 0x8d412e408f807a))))) (q (q (q (q (w 0xf400584c50612 0x23a166c627037e 0x23e05082cd0a3a 0x7442c8814310ad) (w 0x26bc28e89ab098a 0x13f4005803d011e 0x23e0508627037e 0x50c2b4854d030d)) (q (w 0x2d44d089971e92 0x13140b98171046a 0x8408582f311ee 0x189c00581bf007a) (w 0x26bc04786c70142 0x108c51e40b59fe2 0x1bdc1d48e991616 0x388417e88551d12))) (q (q (w 0x1e8c24e8bab11b2 0x224444784e31026 0x16b414a88931112 0x42c15b82f311ee) (w 0xc0a0a1c6f10c4e 0x6742bc41878702 0xc14710830f09c6 0x204c3d1849d117a)) (q (w 0x48465288dd11a2 0x1bc40a184050812 0x23dc2e18175132e 0xf401082b705e6) (w 0x23c2cf800b037e 0x2d4166851d149a 0xb3428e8d790142 0x23e050800b016a)))) (q (q (q (w 0xd7205ac0e9030d 0x2c04785f50a3a 0x5042ab8ca8811f 0x2a3444788b111b2) (w 0x21b422a84570c32 0x71c071878f0c9e 0x1bc0ff83a106e2 0x65c46681d3073e)) (q (w 0x23dc050808f00f6 0x6fc08582b705e6 0xf434180210016 0x28681f8a2a811f) (w 0x23c290800b0a3a 0x2e0c213800a811f 0xd12047c193011e 0xacc12e8121877e))) (q (q (w 0x4a4179872d1046 0x2e0c010803d059e 0x23c53d85ef0016 0x1a7420741418326) (w 0x28143bd8fc5136a 0x29ec0a089971b4a 0xf45c18a3514ea 0x6fc08585210326)) (q (w 0x50604780210016 0x1fb40818aef0b0d 0x3ac08582f311ee 0x9545818b9b129a) (w 0x2c01081bf007a 0xadc3db87fd1196 0x50e0a08021007a 0x28c452e806f07ed)))))) (q (q (q (q (q (w 0x50c7db85ef0bd2 0xadc17988f70b86 0x15c4047810b0a42 0x6fc60583a9074e) (w 0x840058141007a 0x17bc2fa89b080df 0x23c4a84143811e 0x2bbc215417584aa)) (q (w 0x42c03880670b0e 0x19542499022830f 0x2e4c71385eb0382 0x217c01d842311d2) (w 0x1fcc3f685870f1e 0x13f417988f70b86 0x302c1d483a70216 0x15c437888d108e6))) (q (q (w 0x3ac0718fb710ee 0xdfc11f8710838f 0x71c0c3812e83a3 0x1edc2b8810b0b86) (w 0x7443d587d50fda 0x1bc47db88d10ffa 0x302c1d383a9056e 0x25044fe89f3030f)) (q (w 0x11c4d78186838f 0x50c0ba81c71606 0x2c010803d00de 0x50404781bf0a42) (w 0x1c6c465835480df 0x11e45b14187856e 0x97c54d8adb1a76 0x91c40585750aee)))) (q (q (q (w 0xddc6688de515f2 0x42c17988f713ee 0x40c3f641c78de2 0xbcc47b88cb16d6) (w 0xe844a34103856e 0x71c02389ab00f6 0xf415b85c30a3a 0x2c04780210216)) (q (w 0x5044cb806f06c6 0x1bc0478b81037e 0x14840378fd5132e 0xe844a84047932e) (w 0xadc2f7814300f6 0x23c010810b007a 0x1be00581bf0282 0x5d441181210565))) (q (q (w 0xb3c09482f304ba 0x11c3968021007a 0x125a090c06f0016 0x19a441181210406) (w 0x204442f850b083a 0xf407b839d1c42 0x86c3638db50ad2 0x6fc010810b0ec2)) (q (w 0x506023806f0016 0x129426e861d18ad 0x1ab421486a70b2e 0x5041a281e71a96) (w 0x142c20e8e0704da 0x15a4710881110be 0x1b1c07b8db5073a 0x86c41186690ec2))))) (q (q (q (q (w 0xb3c09482f312d6 0x13f42908193007a 0x11c22680210216 0x1bc00581bf0b86) (w 0x2c0c04781211702 0x8619c806a8017 0x3a3c01ecab11949 0x1be14d8d38808f)) (q (w 0x1aa047c3350db1 0x28442dd40f7866a 0x35ac2fc86c1006e 0x14947ff40378016) (w 0x48628e89391356 0x5060da839105d1 0x50e25f856f0b29 0x1aa0baccc31d45))) (q (q (w 0x162c42841938e7a 0x71e2c5900e837f 0x1c603880eb025d 0x74e1f78e3107d5) (w 0x7fe3158f430b5d 0x1aa101c60300d5 0xb14035421b8ca6 0x8fe3b08dbc846b)) (q (w 0x190a123c3cb10cd 0xccc03542558eea 0x69e0d3806a84bb 0x1aa14ac2e900d5) (w 0xbac03542b385da 0xb36191806a858b 0x1aa16dc38b00d5 0xbbc03542e98722)))) (q (q (q (w 0xbb6178806a85d7 0x1aa07fc2cf01fd 0x3d403540f181e2 0xb8e171806a81eb) (w 0x1aa07ec0fd00d5 0xcc403542e585ca 0x6b60d6806a85df 0x1aa178c31f00d5)) (q (w 0xb0403543098642 0xc7e167839a8583 0x1aa16fc2df00d5 0x6bc03542c38586) (w 0x6d60da806a835f 0x6ea0dcc1b900d5 0xb9c03541bb859e 0xc865db806a85cf))) (q (q (w 0x1aa191cbe700d5 0xb3c06c432f8d3e 0xc6618c806a81b3 0x1aa198cc1700d5) (w 0x2f7c03543338e12 0xce6590806a866b 0x1aa1a2cc4300d5 0x149c035434b987a)) (q (w 0xd76611806a86ab 0x31921b1cc2900d5 0x2894035436b859e 0xe46463806a8717) (w 0x1aa1cccc9f00d5 0x3274035439b99da 0xe96601806a873f 0x1aa1e2c91b00d5))))))))) (q (q (q (q (q (q (q (q (w 0x127c03543c98db2 0xf7e4de806a87a7 0x1aa1fdcbd300d5 0x257403540338066) (w 0x104e660806a881f 0x1aa215c7b500d5 0x37fc035442f9996 0x86610c806a8873)) (q (w 0x1aa21dcee500d5 0xb3c147444d9b5a 0x113e1678670851f 0x1aa126c2cf0499) (w 0x158c035445389d2 0xf1e1e3806a88ab 0x346a00cc2cf0031 0x1f6c0354457859e))) (q (q (w 0x119e594806a88c3 0x1aa235cb0d00d5 0x2bc03544779a0e 0xb86170806a815f) (w 0x1aa0c0c18100d5 0xe5c03544858bb2 0x125e1678b76872f 0x1aa20cc41900d5)) (q (w 0x1b7c035437586ea 0x127e68e806a8933 0x1aa250ce3500d5 0x1d8c03544a58e42) (w 0x12ee50d806a895b 0x1aa25fcab700d5 0x6cc035406580ca 0x132e307806a8367)))) (q (q (q (w 0x1aa17cc2f900d5 0x25dc03544db931e 0xa26144806a89bb 0x1aa273cbbd00d5) (w 0xb3c01b408f811e 0x1ae0a0806a806f 0x5060fd8e0f0889 0x3cca167c3a71541)) (q (w 0x1d0448b44e981d6 0x13ce07489e089df 0x149e38282c30da5 0x16f2129c25313c9) (w 0x122c2df452d86c6 0x105436882df09f6 0x2f3c788850a8917 0x1f4229bcaaf1526))) (q (q (w 0x28540688cab0046 0xaca068c6271536 0x1d7c2bd45638d8a 0x1da414c83e88acb) (w 0x74c3ae8bdc8533 0xf471e41d38eea 0x290c0948d6c807b 0x163609485168af7)) (q (w 0xb122d1cd6d1485 0x3ecc4ea45ad846a 0x147412445af864e 0x15ec4908a430493) (w 0x16fc12b80388b67 0xc9c1a741b7836e 0xe042a8879a869f 0x13b4275818a8bab))))) (q (q (q (q (w 0x393c3c283048317 0x2a4c2b8810b1c9a 0x1b0467a4305955e 0x10d47c08ad289d7) (w 0x176629085d78a36 0x3d322f4cb1f0e9d 0x1d3a2f5c1c10392 0x2abc57945ef8766)) (q (w 0x322c7f445f39526 0x2c9c18845f5925e 0x32f43ca460385c2 0x183e7908fca8c0f) (w 0x2abc549857115e5 0xf1e16683c68c33 0x1e8c63388dd139d 0x4844d9461b8de2))) (q (q (w 0x8c40da83228243 0xd1616683450672 0x172a21fc4c1087d 0x241a12dccaf04b6) (w 0x167479685cb82ca 0x118c22d89530afa 0x118e28e87770ac2 0x290a311c5811759)) (q (w 0x26ea315ca331aee 0x482231c51f08c6 0x3414126433d867a 0x3cf436386c90dfe) (w 0x158402f863b17ae 0x936231851b1146 0x36ba31bc9931de5 0x1ddc1d98c2f0afe)))) (q (q (q (w 0x40d43fe46399326 0xa841b489e105aa 0x18e45408ac507da 0x264c5338c190842) (w 0x1ddc085851d1466 0x93415582b70a36 0x228c00c856104aa 0x936289851f1376)) (q (w 0x16740978f2d1c51 0x1fbc23285690f6e 0xa8453386570842 0x642b08a3314f2) (w 0x146c3bb810b0a3a 0x3cd231cc45f049a 0x18e45408dc10c8e 0x228c126851d0ac2))) (q (q (w 0x1a2231cc51d125e 0x1d4c25c86551e5e 0x1672321c57f0b3a 0x1fbc2b480a709be) (w 0x190c33d8a8104ee 0x7040858a7907aa 0x299c5198421126e 0x334c0908aff0c6e)) (q (w 0x146c519892f14ce 0x1c8c31288a30032 0x1bfc3938c63071a 0x1584231863903ea) (w 0x147412680dd0eee 0x3282126c51f0a26 0x17c5214463894e 0x304c28d8649094f)))))) (q (q (q (q (q (w 0x12ac28e85130432 0x129a26fc777049a 0x9a42c081f50c8e 0x137c56283ed162e) (w 0x146c06e85130a3a 0xf4c37f84ab1826 0x93410c87770ac2 0x3dc02f822e84d3)) (q (w 0x9a426d851317ae 0x12ac28d87770432 0xc2c10cc561049a 0x29e2117c9c10a3a) (w 0x108476e424d8a3a 0x195c3a487ee84d3 0x1ffc649430b8216 0x22c046805e87a7))) (q (q (w 0x21c03f8a20811b 0x10e409044a78242 0x15ec0b489208873 0x137e4a28a3909b7) (w 0x86a2b0cb050e65 0x4822bdc3c516c2 0x12ac1624217842e 0x6be0d781208b03)) (q (w 0x6ca31bc2350565 0xebc1cd41b385d2 0x12960dc84a48737 0x16b231ccd111911) (w 0x19d47aa40f181e2 0x44c0b145ad8eae 0x13f4129806f0822 0x279405382db0b1a)))) (q (q (q (w 0x264c12e83550f02 0x5ac4a9406f8956 0x1bc25c85008823 0x1bc42a88411120e) (w 0xba453f8953158a 0x163c4c983690956 0x1be540858d0ae2 0x140608b846b1441)) (q (w 0xabc6eb81b3160e 0x17a0d9c99304ba 0xcc29181170832 0x6cc53c8781160e) (w 0x9742c78993074a 0x294c19b806f0b1a 0x2b5c79b816280bf 0x230c20c804d01e2))) (q (q (w 0x44c2808c870276 0x9741df83e70066 0x61402f89c514f2 0x564102404d88c2) (w 0x12e4161847706ce 0x5ac348890718c2 0x9e42a88a151162 0x297c313825d07ce)) (q (w 0xc409d8953094a 0x294c53c804d0662 0x6144e28033031a 0xfac3af889908c2) (w 0x13602f825d077e 0xfa2078c6cb0589 0x5661d982311856 0x11840c2842b0099))))) (q (q (q (q (w 0x149402f404d8a4a 0x2bd2026c04d0a3e 0x50c4ec405f84ba 0x294a0a1c5510e2e) (w 0x2fdc28f8525066e 0x1344af805f05b6 0x10f4292806e80bf 0x17e026805f0a3e)) (q (w 0xca037c06f14a5 0x189c5ec40338a3e 0x222a0c2ca7914be 0x10842d68c890ad2) (w 0x16941a58a670226 0x63456684c5030a 0x1b1c367859f06c6 0xda412e858d0d82))) (q (q (w 0x2794019812107b2 0x254c2a889e912be 0x1da453c84ab1132 0x17c026851f00de) (w 0x58c06d8620830b 0x36e36e80ab02b6 0x2f8c54d887d0285 0x299c2108bc1106e)) (q (w 0x44c09d806101b6 0x243c2eb834b1466 0x254c12c84fd0252 0x2ac05c890681b7) (w 0x299c291816b0dba 0x297c3aa83910406 0xda427e82df01b6 0x299a05cc9530aa2)))) (q (q (q (w 0x2b45ed86130fa6 0x5ac4838acd0a46 0x189c38b88d11656 0x4841b484fd14be) (w 0x19e44a9855113d2 0x61405c8563093e 0xf64019876914f2 0x12ac44c805f07c6)) (q (w 0x279412e858d05b6 0x13428f806f12be 0x16ec234861081b7 0x175c245846719d2) (w 0x2e424f83fb01b6 0xb6c12e858d030a 0xf641f184ab1132 0x29e44af89e50066))) (q (q (w 0x13428f806f0ed2 0x147c21e852500be 0xcc199806e8067 0x3ec28f8525009a) (w 0x13646d87168067 0x292202fc7650485 0x2e3c387406f95ba 0x1ff431283a703a2)) (q (w 0xdc7338b7511a2 0xadc0f681c91d42 0xde2b886f10bc6 0x2e61c085510e2d) (w 0xcba06dc2130241 0xc2452981858db6 0x6ce07d851f0232 0x6cc07d818518b5))))))) (q (q (q (q (q (q (w 0x3ee7ed83090232 0x28820c2c6fd15ed 0x149451041b38a3a 0x8161df89588407) (w 0xa3a109c00b1e8d 0xb2c1d842438252 0x91e370824684b3 0x307206bc0d7170d)) (q (w 0xef414c425d88b6 0xa6636a8914851f 0x2cda165c2c10931 0x1b842f442df9baa) (w 0xcc630a8e788613 0x16221a5c6610edd 0x37424243678016 0xe4630b8ada81bb))) (q (q (w 0x12a12dc25f04b5 0x14941a7404b8cba 0x5ee0ca817a869f 0x4821d8c6050241) (w 0x6a4090429d853a 0x69e0d381208353 0x482148c2910241 0xaac09042a98552)) (q (w 0xece30081208557 0x4821ecc5fd0241 0x17c409043e38bda 0x10662fb812087f7) (w 0x482196c32d0241 0xc94090433f867e 0xbbe1778120864b 0x482156c2ad0241)))) (q (q (q (w 0x81c09042938526 0x22e0458120840f 0x482044c0890241 0x1fc0904087810e) (w 0x20e041812080ff 0x4820d6c1ad0241 0x82409042f185e2 0x7560ea81208413)) (q (w 0x4820ebc1d70241 0x77c09041d983b2 0x7760ee812083bf 0x4820d5c1ab0241) (w 0x82c09041b18362 0x80610081208417 0x4820edc1db0241 0x83c09040218042))) (q (q (w 0x8361068120841f 0x48210ac2150241 0x7b40f341218422 0x7a60f681e883cf) (w 0x6ea0dec1ed0379 0x7b41a441bb83da 0xd260f686128423 0x1832215c1ed0c21)) (q (w 0x7b4048446183da 0x7b634185d08123 0x16f21ccc2e10731 0x9440dd4467835e) (w 0x178223bc5b90b7a 0xee42d7448583ba 0x121637184848917 0xfba24cc3250621))))) (q (q (q (q (w 0x221224fc2ab064a 0x1bb200ac203002a 0x12963bd83b1067e 0x560d98015110d) (w 0x83a0d9c6d51035 0x7043538b9f04a2 0x187435542518caa 0x1e3c15e893a8a03)) (q (w 0x39c0a9814d01c2 0x5e22b1c2f311ee 0x1626074897b0f8e 0x12421080711b31) (w 0x4bc00d82d68093 0x1494493401b81d6 0x30522c6c00b00e3 0x522d6c1dd064a))) (q (q (w 0x26009800f0012 0x3e31e84150b81 0x18471482a90181 0xb5c40287bd025e) (w 0x22fa009c2b70216 0xebc192843300b6 0xf64357405b890a 0x17ba2d7c2ab0efe)) (q (w 0x22046488a810caa 0xc944f445b99326 0xb5c1b482b707e2 0x227c3d180df05b2) (w 0x1b1c3608a430b72 0xc9430745d18b3e 0x273c6388d5513d2 0x226c54d88e7158a)))) (q (q (q (w 0x195c2bb8575112e 0x2a0437887ef1102 0x29c43bb876b14fe 0x167c5338a1f1326) (w 0x241c71486a48bc7 0x22741548bab0bd3 0x6ac2f185b90ba2 0x1b1c2cf86cd0362)) (q (w 0x116c09185c10d82 0x147c497845f08da 0x144c5218a670842 0x146c519855f082a) (w 0x123c24185af14f2 0x38a441e45ed8a3a 0xa7415485b9120e 0x1b1c3608a330842))) (q (q (w 0x26470545ef8b3e 0x1b342f785d10be3 0x144c521851f125e 0x146c519855f082a) (w 0x123c24185af14f2 0x6ac62c45d18a3a 0x17442df8209040e 0x123c20a8a671326)) (q (w 0x2b1a2e8c5ed0a3a 0xd6400a815f09da 0x157c05f831f0146 0xf9c04d8483082a) (w 0x81c10581ab158a 0x264c2df87e10412 0x16bc2cc87770bda 0x105428d848f0906)))))) (q (q (q (q (q (w 0x241a103c51d0ba2 0x26461084450992 0x22742f18b491756 0x1b34440802f112e) (w 0x15d442282070b3e 0x2a0437887ef0aee 0x17443bb876b14fe 0x24bc50f8a7108da)) (q (w 0x290c53384210a3e 0x28cc2af84150a26 0x120c2d78a790a36 0x24ba103c51d091e) (w 0x17a451942098be2 0x3a3c2008a808417 0x29fc473859d0ad2 0x178c2dc8c7b1136))) (q (q (w 0x167c366802f0412 0x6342df8c790d82 0x120c2d78a79040e 0x299c28f846d091e) (w 0x157c20a85131486 0xbe28e851b1466 0x2b145408ff902bd 0x33406589930802)) (q (w 0x29e427684fb0197 0x1fc31e864b002a 0x135c0608491010e 0x10542898a430552) (w 0x147428d8a330abe 0x39dc12d8110810f 0x2a043788d8f1c7e 0x12043238a7f0802)))) (q (q (q (w 0x287c538846d0c4a 0x70424c89e8819b 0x3d9c2e781010216 0x44653384210cae) (w 0x150c32a810108c9 0x165c0888a811b76 0x2b1406684910b36 0x1a0c53384211326)) (q (w 0x2abc5958a930992 0x1d344408a80840f 0x166c2cb86c10b3e 0x6ac24885bf18f2) (w 0x2a6c59582070c96 0x1a0c1058837106a 0x28cc533842108b6 0x16ba103ce29120e))) (q (q (w 0x2fa104c4d50c7a 0x26c00a80a500fe 0xdd44f280f50522 0x1b3c1ae836300d6) (w 0xbc0d782ef0b7e 0x264c20a855f0922 0x1ac2dc402f8a3a 0x31e436086cf0b3e)) (q (w 0x6bc1778b2b0b7e 0x120c1058207106a 0x117c017859b1e5a 0x299c210851f125e) (w 0x157c20a85131486 0x82453c851b1466 0x444540402f8a3a 0x20d45958ac50802))))) (q (q (q (q (w 0x241c714820b0992 0x28cc53384211326 0x191c423864b010e 0x82453c802f0902) (w 0x157c2898a430a36 0x1474533851f125e 0x180c05181e8805f 0x16647908c4b02c6)) (q (w 0xb04593835506ea 0x24bc66989e91326 0x299c28d8a330a3e 0x32c00a40878a3a) (w 0x11dc36684971466 0x1cd2052c5131486 0x1c42015c02b0052 0x1bc41c0868b1566))) (q (q (w 0x9e454089530cae 0x29401580c10802 0xebc01a8a7f010e 0x24bc66989e91326) (w 0x299c28d8a330a3e 0xae28e85131486 0x7040668f5b0595 0x2abc03a842d031a)) (q (w 0x1f9c54d8a931656 0xa2c41f8837106a 0x10ac01589070416 0x1204423864b14f2) (w 0x10844c986250c7a 0x334c4f4803500f6 0x28cc28f892f005e 0x144c5218a670a36)))) (q (q (q (w 0xae28e855f082a 0x147428f8e0b125d 0xc6c1b581e880eb 0x10ec22b83ed092e) (w 0x1b3c366877f055e 0x17042df842b0d82 0xd428e851b0a3e 0x2940dd8086814b)) (q (w 0x105c2488099075e 0x27a4015807509ae 0x290c4c9802f19a6 0x24bc2af84150a26) (w 0x299c28d8a330a3e 0x147428f81e30a3a 0xbe79083108057 0x9bc2f2407583b6))) (q (q (w 0x2f43618e3304ea 0x27941f084fb0182 0x1d2c3a8408785c6 0x10346e840998ea6) (w 0x1e542f08833083a 0x13b41ff803b03be 0x38c27d86c309c2 0x29606f812d01d6)) (q (w 0x1bcc0ae8f4b16ad 0xc0c45a88dd050a 0x1e8c0b38377043a 0x4c16b8a031006) (w 0x264c53882b7014a 0x29e45198a1f1486 0x280c05d8f528027 0x16c219805300ae)))))))) (q (q (q (q (q (q (w 0x29fc00989e9090a 0x211c325818d0362 0x119c2de86250c8e 0x116c1f1812308fa) (w 0x264c20a85a908da 0x4e2d2845f04ba 0x2ee2029c51d05b9 0x30446e81c104f2)) (q (w 0x33c04887110636 0x254c07f84970702 0x10047908a810de2 0x146c4978a3300f6) (w 0xffa02bc51d0a3e 0x13ec46986d1061a 0x246371899312c2 0xebc04880571c15))) (q (q (w 0x264c24886250c96 0x146c2c780130b4a 0x147c497824314fe 0x157c20a85131486) (w 0x14c01586e30a3a 0x16fc12781ba80af 0x4c2d28057091e 0x147428f892f0056)) (q (w 0x157c20a85130a36 0xc42df40578b1e 0x3c5c4624031891e 0x2abc45a8ead1daa) (w 0x234446c87bf0f46 0x2a04378871111ba 0x29c407483810802 0x12443128953143e)))) (q (q (q (w 0x29e42d280570062 0x146c009845f04ba 0x24bc1218a7f0b1e 0x10542898a430a3e) (w 0x14c015851d0abe 0x14e7968e0a8063 0x147c497845f0062 0xe844a940318a3a)) (q (w 0x27a415b810b00af 0x290c1218a7f0062 0x144c015801300f6 0x146c519858f0abe) (w 0xc628e851f125e 0x11642b481910c0d 0x28bc0b181c31616 0x10b472f834d1c7e))) (q (q (w 0x9e46308a81009e 0x28c2008341158a 0x2a4c5f68907186a 0x1eec01d8a0302ca) (w 0x541b789530f6e 0x29c406f80f51736 0x42c03d8a1f1326 0x21c7054091925e)) (q (w 0x1b4425082eb0422 0x21e497899309f6 0x241a048c0fd0121 0x306c4a981650682) (w 0x13b40dc85b5002a 0x24427d80870d86 0x11b422d8647108e 0x97453c8a331486))))) (q (q (q (q (w 0x147c497801308be 0x16941cb858f0a36 0xac01880af13d2 0x157c20a85130a3a) (w 0x179413580be810f 0x15a40b18059009e 0x42c6cd8507083a 0x5542b140918146)) (q (w 0x1efc45a8b9b014b 0x218442c885d16d2 0x13b41ff803b0122 0x397a048c6c309c2) (w 0xf9c3dd827917da 0x37c17282e71736 0x2a0471f809109f6 0x26c5018401158a))) (q (q (w 0x29c422d836f12a6 0x97453c8a431326 0x163c009807b08be 0x147c497851b1466) (w 0x147405789e9072e 0x124401881810a26 0x21c2df818d0abe 0x14c20a802b0b4a)) (q (w 0x147428f845f125e 0xe743678be08027 0x409c0808311062e 0x2abc54986e303ba) (w 0x14e0d4820c8063 0x2cac46e89831911 0x369a043c7fd0f46 0x2e12048c11b03b6)))) (q (q (q (w 0x26e1f185a50362 0x3a05dc6391c75 0x99406d400f8bf2 0x22c09d40cb842e) (w 0x33e1648ebe819b 0x5414e808900a5 0x1b3c36882c90896 0xcf42d6809103ba)) (q (w 0x2261b8902480a7 0x18b473a887308b1 0x106463440ff9686 0x1b2c367861f0bba) (w 0x774111822b0cea 0x1b7402985ad0122 0x45406740538772 0x33e370821e8123))) (q (q (w 0x83a088c3b10365 0xb6208ac31304ce 0x1640f4411b97aa 0x346415280cf05be) (w 0xee41f4828f0556 0x8c40d3821680b3 0x27aa067c1d700a2 0xfba0aeca6919a6)) (q (w 0x12428541818552 0xac40fa4191997a 0x1b2c5a741a984f6 0x83a0d9c6dd0b5a) (w 0x9a448f40cf819e 0x133c00441bb924e 0xfec15588750852 0x1a020ebc6690ba6)))))) (q (q (q (w 0x78e1f686ab06d6 0x1aec27184e91aa5 0x6ac2dd41f5950a 0x1fc10642078c92) (w 0x37c066407f83b6 0x82611b8ea8819b 0x52108c1c1186d 0x1e0088007001a)) (q (w 0x18a006c43d1245 0xa4c13b40118846 0x19d40ec83cd014e 0x8762438de680c7) (w 0x60e0c189691b4d 0x26210fc26f03d1 0x15410f4099877e 0x4640b18b3d1efa))) (q (q (w 0x87e1dc8f0c80ab 0x8ae4e98033122d 0x249211bc2b71195 0x7d2121c9f90066) (w 0x110a0fac07b123a 0xcf40e9424f9842 0xcf41f3425b800e 0xf9c3658d5c84bb)) (w 0x4cb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,1769950938648330244),(3,163),(4,14631420108),(5,2040039),(6,15033171992),(7,1121528813736009892),(8,12101573066945013620743),(9,15369773261),(10,9798992004),(12,1139537709519003701),(13,93097618525725993520513029),(14,99143871148963304418385990),(16,136901613223976),(18,126034243265919892595023877),(19,7674764365755724210318),(21,126459206967501),(23,9150440845656490033284),(24,1022608294705032899583736995880),(25,12953264180),(26,139103321989303),(27,1569461779783832331201066352766618642785268237146272473129),(30,38388006967746293205024828),(32,16710336536),(34,84672462872628),(35,38388006967746293205286972),(36,3122222758188621402443607571442206877851762706),(37,314474553079813667132507963450),(38,1927609367239819324),(41,631419243397702443925350064168),(42,631421964071222995438592532521),(43,74958012740843705938919432),(44,42540468488705584704290381137112916130),(45,315820422545363654568992668773513369501736),(46,77077913371533560258298049),(47,77078208478886550144745634),(49,1148544910317723688),(50,103365100068916),(52,1540284404982276118),(53,8449478081654073696308),(54,1720444882952609847),(55,75264524610566625814151264),(56,136904633532440),(58,74960411407617964272287784),(63,55617340003327623834951720),(64,139654687866977),(65,110510113611816),(67,765084727010671615886188011561),(68,1387177408666705940),(69,84122371432488),(70,9335079406134445023319),(71,9408961006403191062580),(72,1148524020133732499),(73,16710893592),(74,16710639640),(76,633902378211953671196005204130),(77,127008962027560),(78,7674764348711280640132),(79,812122821947332581836175253529),(80,123158724673561),(82,2574904578716223888894788862364394205864811656155064606726),(85,74357461319992925010387087),(86,72543814219039465127682183),(87,127008962437172),(88,113260906021007),(90,37783433354930146722947097),(92,14020088505352818434077),(93,31133455732201210788618281),(97,16644251744),(98,1270064574820999191),(99,37783433354953239219109968),(100,15827698258648691277843),(101,574473698252265853157117050920),(102,6789090952341205876757),(103,4705979597358883394684320961953832),(104,567611759503734255397161606097245829398557),(105,122058542571662),(106,12618144956902162448454),(107,9335137995816192049345),(108,100067571884085),(109,8560118003803140194344),(110,72544109497576520995094580),(119,1715962174986035298),(120,1130506872912248884),(122,10000425012),(123,136902151184436),(125,12281454644),(126,10000310324),(127,28135300469020532069232304747031250388287192449030),(129,422001312795365075836505977658005979996185),(131,13023973324872827199510),(136,1148554810351878184),(137,136349710737540),(138,40878466857411162469216502701664518184),(139,828746454008995975),(141,18135842811234582790307848),(144,8560081975006121230376),(145,8707908163813708087502),(147,15790975927630359339028),(154,9482775003198496850098),(160,446499651826177397732060062507843207897096),(161,63145469517483154905729446549880422429),(162,9298023808193461969043),(164,9224358429639392583858),(165,136902620020760),(167,14020088513049064087579),(172,42540468498610614810766361070618902690),(174,623991299749632836744430034969),(183,3579060206902842671112),(186,911217564834384499353651109910),(189,51509734987502575441508606129801043986),(190,16711942209),(191,77078356160951919358484642),(192,9445602264933326790696),(193,5172640919135089967524943303483542),(194,1153061709319610556),(195,562197647966791730944219014152751562432537),(196,71116253667620108876413680918311673876),(197,14161658060),(200,3813808560819881709149160973381030672651722774),(201,846777896961876020),(204,20771337599837721755952508793843449885),(207,13134568224772871004165),(209,10773132750418941878276),(210,51177306242105847302383458256748224518),(211,95118829191208),(212,77380661375804778315612350),(213,125905692565544),(214,90718635196456),(215,125905154768936),(216,125905155432488),(217,9408879932813805543464),(218,125905692565556),(219,69219341984059481622904965),(220,125905155432500),(221,7261672150977268573073227454423064),(222,1026915284114505769),(223,9408965512752537256086),(227,1148531717184864401),(231,463918594066161671),(232,114859316620756203868667949),(233,1139543209829400738),(234,100617059360808),(235,77380661380308377942892584),(236,127005338427432),(237,100616522227752),(238,127005875298344),(239,127004801294376),(241,2854841154172281947912000228642947867627356213),(243,819750800901324841),(244,1035923583015108649),(245,1035927981531652233),(246,7464738912279247193402483138699281),(250,255944746921214765512029718413402192626781014425149465),(251,767554863178799545422083964932),(255,111234309995293603084910637),(256,91820295004200),(257,84122438516868),(258,1148557009375518913),(259,9335097462319832473640),(260,1657386790648520749),(261,99141067694259250158682137),(262,6789194543930004275240),(263,8560118009300832780328),(264,13208620918393862283337),(265,1157562001888428096),(266,8560118009300832550952),(267,8560118009300698333224),(268,139103321989175),(269,1121500773102043188),(270,1135039063399112893),(271,9445881489759424348313),(272,307041168638452088749129302044),(274,11602029745596728857628841806401344117648094756905),(276,255046176163273525740431646761),(277,819690320177823768),(278,139104328851662),(279,16980385847),(280,102266259734690),(282,12013690932),(283,11363757329598632009769),(285,819734303528632345),(286,307041168638461097597651427356),(287,1148554810352066750),(289,1026875694917255192),(291,140754602909879),(292,136903559659545),(294,16107970672),(295,983023525803340261985565745170),(296,42540407629094653199503658337270300711),(297,62871669760841433385934900),(298,1139543211641413805),(300,139101174456467),(301,1139543209829146664),(302,7121298999746992742440),(304,1612345296145604655),(305,99143871148959455724503044),(306,626464157919780223451095523501),(307,105016045478050),(309,1144046262788145329),(312,628947897750361596845895565510),(313,136901411913752),(317,9445881510652964102334),(319,136904230830166),(320,3969679664935280474793129573946818689151483950),(323,1072088114281993252032808820765),(324,77380661164109753077604404),(328,106114751782952),(330,846777896962129972),(332,77078356174462718240555170),(333,1085469776657268881),(334,106114751766568),(335,1148541614736023735),(336,136342998818837),(339,31133049917346786107006998),(340,106114751537192),(341,132504104607784),(342,132503030603816),(344,9445881510652964200638),(345,828760198978109492),(348,4612122919274396909628),(350,15385156547615750807578),(351,21103786620225480697436294949592555564),(352,12282388532),(353,12550823988),(354,846777896961998900),(358,136901614297140),(359,421971238626495625348940635779010127872006),(365,106115557187636),(368,8449478085502699847732),(372,106115557072948),(373,846774597487591476),(374,846777896022474804),(375,106115287646248),(376,101717106917416),(380,9335137989766461972532),(384,4686022490505305563183),(386,1022576859423557065249462099972),(387,14056981996249889415216),(388,77380661420844620061180066),(389,314470925933311835586848808985),(391,1387141674270367780),(392,855785096552431766),(396,1148524020133707828),(398,32038895686787773938122796),(400,846777897297674292),(401,1121499673590530100),(402,106115288719400),(405,1720444884026351671),(406,136901614297128),(407,9076626847211917049908),(408,33853944789819433645621292),(409,140200014716980),(410,828760199582089268),(411,16644178017),(412,1139514621251829812),(413,1121498015665127448),(415,136902151184424),(417,1008885487810879513),(418,5132066198220824089491154436014132),(419,594257162724064806676216750104),(420,9150666052578913615913),(421,4686022490508392587311),(423,93094409386788946069331988),(425,103374594950229797806350343),(431,14020097521897922011165),(432,1121498024322269208),(433,1022418281489924148),(434,1108009767241474203),(435,594283158466672309414565298359),(437,138551150108725),(438,21104029996757999467943174895263260718),(439,16644243521),(442,1031425481684066356),(444,38388006967746293205286953),(450,314468808837270880602240155676),(451,1010191111911895880212456988738),(452,262473514794756239832709087236),(453,633901773785977887723682725940),(455,136349710721158),(456,277332120254960645426268094510),(457,16912449560),(460,74357387384380797488382004),(461,64986884071752070709035060),(463,869298094457880628),(464,37780887443024900887068680),(466,9445602261633315512372),(472,136905372803112),(473,136904835899432),(474,8523265057949247488175),(481,16644571233),(482,1121500773101920308),(483,9408979025199075967028),(484,9408924951217289052212),(488,108505778346419773397311553),(489,38387896287281850947977286),(491,9408978994412817670306),(492,132506789388328),(495,9445854497302006734900),(497,128108608659496),(506,59157582676319694354885823030704128004),(507,68623971425745345577507974570825662468),(508,218259904036963),(509,132506789404712),(510,67103426624814252624633998),(512,1148541614803255489),(517,126450683093017),(518,1459221259950268420),(519,1148554809747972148),(520,16643792913),(521,1112492474402897972),(524,128108608430120),(531,138546787393561),(532,9445818464106941358256),(533,9150666052579047833641),(535,67706967008232606685118516),(536,1720444885033271343),(537,963883583378350214),(539,115154243088435036375621705),(540,1031427681042202664),(542,15033639008),(543,12101501003853417988164),(544,180757986115227590320183255062),(548,136354543149262),(550,9335174025162362724404),(551,626469297182814283415147446325),(552,9076883578784258318534),(553,1044961019980455988),(554,8892344059559383679028),(556,15053020595190753755202),(558,1148557007093506231),(560,8855486620552901754921),(561,9076843046387410673871),(562,15237506057473788264470),(563,8560320698773867495464),(564,1148555359436914863),(565,103366442246196),(569,114860939934234693262360653),(573,129661279064764051601522700),(580,140203907473601),(581,42540468488705584704290381137045635225),(586,13577312605488510918735),(590,15237582624165011775561),(591,9445818439365110980648),(594,1121531563320287272),(595,1116972981668618280),(596,932341889620869256),(597,139101174472756),(598,636364051456599903866868269108),(601,113812205420694),(605,9445602264932588593204),(607,8560320677882342178868),(613,1134989028707237940),(614,122407871739043814562168848),(621,117654254436381),(622,1085494519158644788),(623,15034138710),(627,9335174032859749425204),(628,11363433067675876794373),(629,1148548762098712766),(631,450656117465984422183696670744),(633,26296424243129542303260697),(640,633901471333153047983961800845),(646,4612194980714175078429),(647,1761304),(648,314474553079800149735885086768),(651,704536),(652,42540448193913860576834153861061484706),(659,9408947487359112798260),(660,6443040792),(662,70126147029240944149037108),(667,1022608598670229526448183894038),(668,15495837029652341907482),(670,131951194325124),(673,9445881515600564813974),(684,69822587372734632858689681),(685,38387564223370526038982704),(688,38387896287285699708321854),(690,9408978994412817670317),(691,138553499295951),(694,3948067158065498464297),(697,12987079838376689000521),(700,17614218290707897049534109230584750124),(701,9187559517083812266036),(702,136354543165644),(703,1148554259522642124),(704,9334921797192131969076),(707,119998505593084561550655492),(708,237704437180238600122392510470),(710,16710942744),(721,14362001432),(723,15436906723),(725,13422567496),(728,13134536697924534214661),(729,1753174),(740,13208364209366274596947),(741,136349105758233),(742,31133049903827740552118294),(746,15385147560757058314260),(747,2031817),(748,201),(751,1071984270166769830),(757,74962182511230063470780455),(761,15237582622516214161430),(762,16644645016),(765,138551351550127),(769,69218124440399974285623348),(772,9408979025199747227810),(780,15237582622516415488022),(781,420610109544294034534921802653665629536309),(783,631419243840446821342454792354),(785,1153045214430617745),(788,314470925933356879279032705049),(789,103372308125991632708026390),(792,539068416266718458408634578121970246172713),(793,13134644785966536564809),(795,828752501322965044),(799,16710811720),(800,138555176222792),(802,1153061708514443439),(806,136895707807769),(807,2150098843603716459575852614696964),(808,1135039063399170220),(817,13503521126143398363182),(818,13503584177088541343790),(819,13503584176538181550126),(823,105563317608512),(830,1080995317645164718),(831,1144046262788145326),(832,1144045712428351662),(834,1878069771338743868),(839,1540282755446136851),(841,13429734148748914237484),(843,77380144862470413355827420),(845,77078097884012491241300130),(848,4685981958111478079561),(870,124809335308436),(891,14020097521898996146268),(893,1148550411231920273),(908,1477295585937137734),(909,11363757328498918924313),(910,419248647526212502388084480795719975976966),(928,3984960646211910934569),(931,1481698022776799240),(937,1153061708313116862),(947,38387896287281848330412073),(963,1751936540138848260),(964,14093884496544566927454),(966,255046176679795871702692831273),(967,1787965337157812228),(969,1823994134176776196),(970,1842008532686258180),(971,9408947487359716966578),(973,15385147558008749203476),(975,31133308234815862091358230),(976,11437445226701668032534),(977,3547445),(979,1751958533056086060),(981,1769972931565568044),(983,12618036865012607639574),(990,3514649),(991,3547417),(992,3219739),(994,3350811),(1003,3252519),(1008,5030631864259581138656470505128069),(1009,38388006967750141026107440),(1011,3547433),(1012,14794766178158820032578),(1013,14942340130748496445506),(1014,1783483730447679532),(1015,4685981958111276752969),(1016,1819512527466643500),(1017,1842030525603495980),(1018,128452427041132916653998094),(1021,123615026459538941398024208),(1030,3137847),(1033,3547447),(1034,124826092304153396034289690),(1045,9076626847213796245567),(1047,3252549),(1052,1481746407194722384),(1053,1148553160883421371),(1056,126035128804232467466305562),(1057,129661795582611912733114394),(1058,14610298737421724516418),(1059,138554573168781),(1060,1878068121400131634),(1061,1896082519909613618),(1071,3514711),(1074,1135007721545826428),(1075,1153061708849963198),(1076,1031448572636569773),(1079,12876304794493026664514),(1087,3514721),(1088,108203546837467422681391177),(1094,3449189),(1095,3481957),(1098,14020088513050473963580),(1101,3481959),(1105,15101247574),(1108,138555176222744),(1109,2576175537922622588514282166984740),(1114,3481969),(1115,1148550411634589889),(1120,13134568224770857803817),(1122,51177427936563469212387987541813526534),(1124,136354073264332),(1125,11363757328498919055401),(1126,4612194980714644938793),(1127,13134536689678197006341),(1135,125351037247513),(1136,38388006882169101574660118),(1144,40877614983828106289944744062851145801),(1147,1491011),(1148,255046176679795866753950859272),(1152,76473745681695617339662520),(1159,548888),(1178,1148557008569901229),(1179,3800421130838347137049),(1191,1387199398966370324),(1197,1540298698364862486),(1200,138003474841748),(1202,15237402456538739040278),(1203,1589839394113216572),(1206,13577366650331427348521),(1207,115461677079162465094197310),(1208,1148550409084174481),(1209,556765430383695264656238594625199506169885),(1212,9408965514402811355326),(1213,14499438108649850052614),(1215,15385147558008749203492),(1218,1010196854899879905402200621122),(1219,9445818439364641046580),(1220,1143997876692328477),(1221,77378373745326616365777041),(1222,4612235513113841639501),(1229,139646433239065),(1230,15033630785),(1244,684626314707312664),(1248,1843224),(1249,20771337592410081520240228793716146205),(1251,9335174030110970650808),(1252,1121528813735829601),(1253,9408920425622596403252),(1254,63476640706446059509822717908278763528),(1255,14020088513050473570349),(1256,12986944728738600427593),(1259,69822587354720235020370070),(1264,26296424243129542303227924),(1266,869298643609600052),(1272,9150634525732254580777),(1284,77378373754334915199254673),(1286,2080894),(1292,12101573072442572177416),(1294,419274401176599498545831742355587631128601),(1296,136349240836228),(1303,1540300897656692758),(1309,855785096552194183),(1310,1477231810236194886),(1312,105015642824869),(1319,1153027619828400189),(1334,269902968640626434001976442908),(1337,8892402629996791210129),(1347,1044961022798831685),(1348,1720444885033271358),(1350,3416421),(1352,38388006895661207014055961),(1353,3383639),(1356,3383607),(1357,3416445),(1358,3121505),(1360,421971238626495623837783361260723659489286),(1362,279807395833728110513388732462),(1364,12655038443398636167190),(1365,1540282755446104086),(1366,9445881522749135790263),(1367,3383679),(1369,3121521),(1370,37783433377478385121067088),(1372,119859049816219),(1373,101715093749800),(1374,1148557009912430812),(1375,1157564209166024768),(1376,1157562001754161216),(1377,136904499298328),(1378,106115691282594),(1380,61147023387114284271687726732105170990),(1381,12885491776),(1382,1253448),(1384,10201137176),(1385,589848),(1386,68625127698899583332016240310006505542),(1387,1148524018187550862),(1390,1121528813735911607),(1391,1130507972356915223),(1394,141295700901952),(1395,6936898554770341732061924385153049),(1396,9187564042126802657476),(1398,1148519072331612310),(1400,101709120864280),(1402,1153061705292906672),(1404,38388006882169101775986713),(1405,3121511),(1406,75864707303714712369528861),(1409,2039880),(1412,16107044936),(1413,262470492037476332793191841836),(1416,314467903397401870129397424169),(1417,1148541612990840974),(1418,107605761594955099728412677),(1419,633901772789642017670159417489),(1421,3416373),(1425,1148557009912398008),(1427,106115288719412),(1429,3383655),(1430,31133049917338539434254358),(1434,940937797626638517488289628182),(1436,115465033918152339079282710),(1437,15237582613719651172374),(1438,77078245453459833969107097),(1439,3121461),(1440,1117010917370028164),(1441,309519165997544756919495245870),(1442,1391681012522254396),(1444,15385134050510213914643),(1448,11437553313092724973609),(1449,11363757328497979400217),(1450,2531625),(1451,262472305979671133941301526556),(1452,5152286701149666042906178862850184),(1453,76775054650753708889129102),(1454,123709756571796),(1455,2150190453584585897409895756611588),(1457,1711437685778513980),(1460,3449175),(1461,1387141674270367764),(1462,1153027620096893081),(1463,3449161),(1464,29319919527915765965029384),(1466,38387896201690914952200230),(1469,76171182117838041390874820),(1470,9445818439364708327569),(1471,123158187737113),(1473,138555176222816),(1474,1044961022799282309),(1478,38388006967746293205008422),(1480,28412966863738020437475350),(1481,28412966809694825110355993),(1482,136901412061238),(1483,14020088513050473668653),(1485,84628017435285879810891796),(1487,633901471333153050184327233708),(1491,16711680064),(1493,3514697),(1495,38388006967746293204910118),(1497,99135717629532080812924953),(1501,4685981949314176983088),(1504,12101573072442572193800),(1506,1711498158918287452),(1508,34156213174254881670037540),(1511,15237433991081509568534),(1512,2576145826757216852107715328679984),(1517,108202661339699891323461673),(1518,9445818439364976771234),(1521,3481929),(1522,999908531435061383),(1525,9335097462319832473764),(1526,3481897),(1527,105559626350617),(1528,12885696537),(1529,14508622630532926236950536),(1531,869296994543485073),(1532,9445818439365110669373),(1538,9445602263833815302289),(1539,9445818439365111021743),(1540,77380144655277889710121122),(1541,38388006895679900456771609),(1542,9335137994714264248482),(1544,108203546837467422882455593),(1548,9335137989766461898914),(1549,9076843046387410083975),(1551,38388006967749041380261936),(1552,14647043593583743614985),(1554,1033125766064871882756),(1558,14093884496544365289527),(1559,140204713058509),(1560,12618036865012607426579),(1562,936845489248239751),(1563,13208364209365737611302),(1571,1612349146651205670),(1572,13577375657532561612848),(1574,1144046262788145343),(1580,9445602261634255257762),(1581,16643792961),(1584,1116998822943662096),(1585,1139516821281816738),(1590,28412966854740718129430536),(1591,869295895434543257),(1592,1720444885033402430),(1593,767600205018338591858888204310),(1594,106115690905654),(1598,77380661402821424854696098),(1600,15385435793333240111145),(1602,74961592026242138244259972),(1605,16643792921),(1606,9445881522747994783951),(1607,9445881522749135503548),(1612,9408979023552426025150),(1613,13208364209366677250121),(1617,208924121587772),(1618,14020097521898996146236),(1622,136347831246941),(1624,1148557009039663292),(1626,277330607695589446404865884176),(1630,1540282755445891091),(1641,3800421132487614603289),(1648,12101424440460527869977),(1649,14020088513049668231213),(1652,140204377366732),(1653,1333088032240345093),(1656,1085481321462112396),(1659,1333157301674344456),(1661,139104865722574),(1662,136349106315293),(1663,9445818439365111021713),(1664,59152937974807478921969944492704645156),(1666,125908712800453),(1669,6510264345),(1674,13577366650332836921392),(1676,1085473625552068770),(1684,115154353777909426801123369),(1685,1720444885033402462),(1687,1085481871150817420),(1688,74960779977655086718722073),(1690,3456759802610970293228846808983953707041439748),(1695,855785096551391255),(1696,38388006967749042118557776),(1700,9335137974922451017890),(1701,9408924972108614082722),(1702,1540298698834763798),(1703,38388006895683748747452445),(1704,9408979015304142626978),(1705,465523892125557326400555437718122614956036),(1706,2576128490155799620174094440783916),(1707,1148550409084141744),(1709,9335178527112722612397),(1714,34714098371530974360876913147404806476809793323014),(1716,1085497268072390820),(1717,9445854497302611009720),(1718,16710811672),(1727,136902083084312),(1730,33249260510085932839911446),(1731,1544791303614152742),(1732,1878091761571389541),(1734,136905304703000),(1736,12101573059248096747537),(1737,1855527031841275912),(1739,1603340847884836900),(1740,252559716987521837668862312452),(1747,9408708772936409096342),(1753,9445818456959444811921),(1757,1153061708313141438),(1759,13577312605487772540976),(1761,2924853),(1762,1855516035382657044),(1765,262470492037476332790507159556),(1766,34156213174253781957345348),(1771,7121289990348714901666),(1776,1153061706366836926),(1779,1135039063399170237),(1788,869295895434543127),(1794,119687567288493311217205314),(1797,16644177945),(1803,15237433991081979469849),(1804,77380587633858430155210914),(1805,62266801009150399167463567),(1808,11437373172956055117849),(1809,131957436235919),(1812,1117002668414541833),(1813,31133566520765789206003734),(1815,828762948495523990),(1820,10920927384338698674184),(1822,14093884498193834369086),(1823,4685981949314176983048),(1825,123314344747334449559576642),(1826,38387195256937462955900969),(1827,12101528030949210136644),(1828,1391638675888308232),(1830,15237433991081509568537),(1831,103367843486942513972305945),(1836,12101951383607364100113),(1838,124826276812127629019258942),(1839,10920801280799883427865),(1840,15237474527328594370598),(1841,15237474523479968129046),(1843,38388006954235494054682697),(1844,12987079838376689066064),(1845,106390158108042179981795401),(1846,10367565622014466637846),(1847,11363649245956354228265),(1848,1153027619828457648),(1851,12618144960200965808201),(1854,12101424440460393652249),(1856,1711436585126060123),(1857,9445881489759759958192),(1858,15089828501747556081668),(1860,1711436585125765173),(1862,119688342123810798424244268),(1865,119989097659022580941733892),(1866,12101519029247312207942),(1867,17614340000011127101951973209923690502),(1868,262474118076930293647676858374),(1870,1153061708313141441),(1872,124825391327875845084078121),(1874,14647106643980540108804),(1875,11363649245956488470569),(1877,12987016787982040137801),(1879,123625283051928447866822660),(1880,14905446623357811671084),(1881,732949363068065805943653335046),(1882,1148557008100139191),(1887,9408708772937214402710),(1889,74356059178275094828253334),(1891,49183504813245866964854251157456994308),(1893,123324527485173324740878398),(1896,77380107959970117470134462),(1898,11363433064927097757716),(1899,9445881521099398504638),(1901,12101455965657785245703),(1902,13208364209364596613161),(1903,1085497268072390852),(1905,124826092322162295106363431),(1907,855785096552431751),(1911,13577312605486631723077),(1917,5608377720134768689176),(1919,129661463572743782413180940),(1927,9445881522749135708353),(1930,1008906931979452512),(1931,115465993148859566883962927),(1932,9445881522749135691999),(1933,16710893640),(1936,136351724003460),(1940,99136086609449548123275269),(1942,1117016417277452433),(1948,1116984526607818884),(1956,1148555360644874433),(1959,12654826762671814287367),(1960,108203546837467422882717769),(1961,136349106053145),(1963,1117015866313211991),(1965,1112516666678870180),(1972,3456787025699210412184038061023333265229160470),(1973,279805582297442758076450619465),(1980,936862533758886024),(1983,9335137974922383736985),(1984,16644833305),(1989,26297162171439285639913479),(1990,963883583378350223),(1992,99136086609449551411879953),(1995,77380587377133459648823441),(2002,1117015867252736073),(2005,10201342017),(2006,628947897750361596845895303334),(2015,136349643186205),(2019,3023159),(2021,1022421581367271574),(2023,1153060608063275196),(2024,15034032224),(2025,17047494782),(2026,136902620217416),(2027,15089733919008555704326),(2028,15100026905),(2030,16643530777),(2031,83569393803288),(2032,123155503390744),(2038,16710893596),(2039,136895640641561),(2042,16710639641),(2045,131948912320537),(2046,12101519016052702519301),(2048,136902083346496),(2049,100062068129817),(2050,136901412257846),(2051,83572548182040),(2052,126458870825062),(2053,9408979015305954599074),(2054,16644243553),(2056,16644841544),(2057,1013423728363749521),(2058,7637807827212045525128),(2062,126454038577249),(2067,8377207150223629689048501349703702),(2068,15032918041),(2069,136904230830152),(2071,12618036868861837647879),(2072,15237506057473787895815),(2073,124825649622825273462874167),(2077,609138438975003871660595593416),(2078,594280739471172763566899650624),(2079,109957672927257),(2080,141304224686144),(2081,109961364119624)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a64658e6f0661 0x9be32e827d1b7d 0x8f616a823d05ad 0x1bb2142c3e30b75) (w 0x135c004428f8766 0x195c2b0429389a2 0x8f63d1823c854b 0x2a22165c0230819)) (q (w 0x2abc4e78d2b057e 0x1bc443c88771536 0x86401a89e8857f 0x2fb45f18140806b) (w 0x866094850e8283 0x30216ed00d14a5 0x2d145b540c188fe 0xdc41bf87ec85bf))) (q (q (w 0xb7628982dc85c7 0x2b12118c0070461 0x1c4f242e5800e 0xc0e0038bdc85cf) (w 0x3022186c007130d 0x1c602431f800e 0xcf60038c588663 0xce21a0c00718c5)) (q (w 0x1c63e4339800e 0xd76003898a86ab 0x34621cbc00717ed 0x1c1e443af800e) (w 0xf360038d4a8793 0xf5a1f4c0071a91 0x1c70c43d7800e 0x105e003861e87ff)))) (q (q (q (w 0x3e5a216c0071bad 0x1c7bf443b800e 0x115e0038d508897 0x5fa22dc0072015) (w 0x1c60c417f800e 0x11de003860888bf 0x275a23ec007162d 0x1c2ac447f800e)) (q (w 0xa6600382988903 0x1a6a1e3c007078d 0x1c1704483800e 0x12160038c0c85c3) (w 0xa6a133c00704cd 0x1c28c429b800e 0x124600384ac891f 0xe92047c007011d))) (q (q (w 0x1c14443a5800e 0x115600384548513 0xc220e9c00703a5 0x1c3014309800e) (w 0xd160038344892f 0xe6a129c00704a5 0x1c1cc439b800e 0x17e003805e8733)) (q (w 0x56224cc0071411 0x1c0294159800e 0x122e003848a80a7 0x16202dc00700b5) (w 0x1c0674059800e 0x4560038114819f 0x39c2003c0070131 0x86416e40998efe))))) (q (q (q (q (w 0x2d447e3826e8433 0xb7667d825484df 0xa3a21dc3290875 0x862250c33f0eca) (w 0x10dc6a044ad8a2a 0x10de32b86270dee 0x7ae10781eb042d 0x2ee05d86b116e9)) (q (w 0x12b4267c58f0a5d 0x135651e8b5689a3 0x1ff4317849d1aa9 0x154c38d80b513c2) (w 0xadc37880e90a96 0x9d45f2843289af 0x40ec1388c4d0cfe 0xe0426b427188c6))) (q (q (w 0xd453f895308c7 0x2a0451984d114a6 0x12b4521892f14f2 0x135e5018a1f14e2) (w 0x195c595821115a9 0xb2c12742118842 0x20bc38d8b530576 0x1354127c553108a)) (q (w 0x15dc10887fd106a 0x299c21087ef0a62 0x28cc5218a71143e 0xba26aca81095a) (w 0xedc26a809b03ba 0xc94529803514fe 0x19dc02d402f8b52 0x7747d685dd0446)))) (q (q (q (w 0x16e2d283e30dc6 0x29e4268802f125d 0x3a2478b8280805f 0x222445788e7112a) (w 0x14c42bb889b11a2 0x1fbc7a885a10422 0x3292140c6270de2 0x254c1c0871b167e)) (q (w 0x29e41db8313056a 0x24bc192803514fe 0x7743718a5f1502 0x297c1408a6709ab) (w 0x135c4f48325005e 0x1344529803514fe 0x2a0453c8a71143e 0x12b45198a031486))) (q (q (w 0x299c3508a52805f 0x12b45218019006a 0x23240a38a208503 0x404c0af80170146) (w 0x287c0808e8502c6 0x135c736812e89af 0x3a42a985cb08b2 0x299c2108a71143e)) (q (w 0x135e51984ad1486 0x11e423888391479 0x2d5c01584d68a1f 0x143c5298a71143e) (w 0x27a42b48531076e 0x1a8432b84210fde 0x29fc71f8a6719a6 0x12b45218a030502)))))) (q (q (q (q (q (w 0xae4978a3300f6 0x1e8c54d8e89030d 0x39f441f8837106a 0x61e23c847508e2) (w 0x212408183f905c5 0xea41d388130f46 0x28bc470886110b2 0x61c5ab85750a66)) (q (w 0x1bc415b810b08c6 0x3b6a081c07b1c7e 0x654165878f17c6 0x4bc08d82bb0f76) (w 0xe04074807b0742 0x2d54759411b905e 0x424742819516a6 0x211422c87d70236))) (q (q (w 0x254c03d854b0aa6 0x38fc2d485c30206 0x290c53c807b1502 0x134450f8a71095a) (w 0x280c1408a7f0056 0x28cc0178a791502 0x1534112402b925e 0x40e37885710a8e)) (q (w 0xac52f850d12a5 0x28cc017828114fe 0xae5018a8114f2 0xbe23a84711b99) (w 0x1bc4212857707a5 0xae2eb802a830f 0x14c42bb886f0aa9 0x1a8421087ef0a1e)))) (q (q (q (w 0x290c5388a1f1466 0x11e401742258cae 0x299c2eb8224805f 0x12b45218a7f0032) (w 0x59c5ab42259502 0xaee2a989528503 0x2322140c1730501 0x152c4a942cb8026)) (q (w 0x287c15d828107a7 0xac112892f14e2 0x33840d2428194f2 0x142c28280430d76) (w 0x28cc20f84bd0fea 0x175c2568a43143e 0x2da45b78b97112a 0x238c47288e71536))) (q (q (w 0x196c2bb861b1a56 0x8941bb86f10502 0x24bc5388a1f0056 0x12b45218a8114f2) (w 0x280c01a8f808057 0x3f74021c92f14fe 0x3bbc72341a5925e 0x22745958bab115e)) (q (w 0x28740bc42258986 0x38844f4805b03da 0x29c450f865d0e5e 0x2a045198a0314f2) (w 0x2a1a140c4ad1486 0x7b46c8868907c6 0x2dbc46e87e70992 0x169446c88b511ae))))) (q (q (q (q (w 0x46c0ca8e848577 0x98a08dc17916a6 0x400d8c210092 0xadc08583a905fa) (w 0xaec08d805b13d2 0x290c50f828118e2 0x299c5018a791502 0x1efc40984ad1466)) (q (w 0x2abc46e87a30fce 0x22d446b8b6f11a2 0x297c41787d711b2 0x2dac04483aa8003) (w 0x10c45448d5301d6 0x4024c7e9103e 0x2abc54988dd0f46 0x1fa43e5884508b2))) (q (q (w 0x234424e8a71143e 0x290c53c8a811466 0x140c0974001895a 0x1dc008820b1fae) (w 0x28cc5218a1f0166 0x2dbc46e87bf095a 0x2d40bc401191ae 0x233400884d513d2)) (q (w 0x23743d18a030092 0x39ac5298aaf1526 0x1f2c22c88db10fe 0x12745388a1f0fd2) (w 0x1bc4015871311a2 0x12b4521892f1502 0x29e43138a330b52 0x24bc5338001034a)))) (q (q (q (w 0x1c4c46d887f1cd6 0xac54081a50de2 0x12b45218a3314f2 0x108c2c488c48003) (w 0x16c0f68ce112da 0x1a243978e2113d2 0x1bc45388a1f1e2e 0x29e4261862d1406)) (q (w 0x12b45218a811466 0x27a408585368023 0x2a0452183e300b6 0x108c15088c48093) (w 0x440248ce112da 0x280c5388a1f1e2e 0x23743d187e71026 0x235c5b788d1155e))) (q (q (w 0x21fc73588d9116a 0x2a04378871311b6 0x130c31684ad1486 0x4652f8a3314f2) (w 0x1fe44f4897b05bd 0x8e4033828d09aa 0x307c4608d91088e 0x16a42028eff1e2e)) (q (w 0x431684c30022 0x24bc5338a03143e 0x22345b788d1155e 0x294c46c88b511ae) (w 0x1c4c46d887f1cd6 0xac54081a50de2 0x12b45218a3314f2 0xea40e184408003))))))) (q (q (q (q (q (q (w 0x254a008c27d0216 0x40d280498702 0x66c5a940018bae 0x20743e08003027e) (w 0x42c08483ab063a 0x32f4544843106a2 0x2a4c5578815145e 0x287c46e88d10f46)) (q (w 0x138c2ba86f114e2 0x1c4a02dc4ad1486 0xac497805b0092 0x454081a50de2) (w 0xb4c0f78c488003 0x27a4188832501fe 0x1ae40e0839d04c2 0x30dc71e81010216))) (q (q (w 0x119445a8c311102 0x2a4c5958aaf2062 0x237446888d90f46 0x1bc45388a1f0e26) (w 0x15dc2ba84210cae 0x12b45218a330fde 0x175c501892f0092 0x2a0401581a50002)) (q (w 0x254a000c36f14f2 0xb2c52f8627016a 0x1dac13d82b118e6 0x38841ce859114a6) (w 0x42c53386dd14f2 0x15a42568a4313d2 0x2c6c38d89528057 0x27a415b802b1016)))) (q (q (q (w 0x1ef40ba81908057 0x2a645498e4d116a 0x27843fe8803100a 0x100202dc10b16d6) (w 0x287c074805b0972 0x19e2568a4313d2 0x142c02d8f4f1fad 0x155c20f84bd10e2)) (q (w 0x29c450f806716ae 0x290c4f4810b0a8a 0x134402dca53095a 0x24bc0008a3314f2) (w 0x107c25e8c6c80cf 0x1ec1d084cf16ae 0x29e45388a1f00ce 0xadc0218a331406))) (q (q (w 0x290c49789e90216 0x217c6a64067895a 0x388446888110e22 0x1dac0d4839d1c2e) (w 0x11b423c854d14a6 0x280c000802b00ce 0x27a40858a670086 0xae2568a43125e)) (q (w 0x19e08582b71ed1 0xae02180490055 0x6cc466801314bd 0x1344529876b0352) (w 0xee4021808994f2 0xac0248a030002 0x397a015ca670086 0x1efc3f3812f05a2))))) (q (q (q (q (w 0xf4c01540ff80f6 0xac4149402b8086 0x2784714839d0b3a 0x42c15b80e90742) (w 0x46e4a984ad1486 0x13ca09fc4ad0a5d 0x112413d8953073a 0x35320bcc4ad1486)) (q (w 0x42c3cd82df10b2 0x2a4c44683f48323 0x189c38b88d111ae 0x644075801314be) (w 0x5e408d85690afe 0x29e4538813f0ed6 0x10c5198a030002 0x27a4085802b14ce))) (q (q (w 0x1242568a43125e 0x224533402b8086 0xac02480010772 0x256a015c0431406) (w 0x42c16f818910be 0x18b434288368113 0x3f5c0968459088a 0x10845388a1f0112)) (q (w 0x13142568a43039e 0x217c59a411b9466 0x2d0c40588111536 0x46c1b8837f00ce) (w 0x287c2b5856f0b22 0x24dc0e6810b14e2 0x28cc2568a430842 0xa441b583ec80cf)))) (q (q (q (w 0x10046dd8de10cfa 0x170c021870b077e 0x28cc49789e919a6 0x1dac2568a430056) (w 0x1514501800114a6 0x10c01589e900ce 0x24bc53c80010e5a 0x29c4150808880cf)) (q (w 0x28cc2568a430842 0x1cb4021802b13d2 0x124033892f0002 0x4b40c440678086) (w 0x22621084c5088a 0x1c4451e853500b5 0x2dac071871d0e2e 0x294c3b583ed06d2))) (q (q (w 0x82c1ce82a90112 0x1e8c54d8be31c42 0x216442e885f1026 0x287c033862b10c2) (w 0x280c000872d14e2 0x42c15b84210086 0x12b452181cf19a6 0x29e4015892f13d2)) (q (w 0xff458940439466 0xee43a88705053e 0x388c501876b0dc2 0x1dac1dc85c30ea6) (w 0x280c000802b027e 0x409f85830086 0x169414240018bae 0x61b780008057)))))) (q (q (q (q (q (w 0x10e3db86bb1cc5 0x12b402dc0350a5d 0x2d2469a40679406 0x1b40e8801b0b8a) (w 0x2a6c37882b705fa 0x188c0f1401b9a56 0x38a41ce854509b2 0xe844f082df0c4a)) (q (w 0x254c0748381016a 0x1dfc53f8a810de2 0x24bc66982ab056e 0x12b45218a671466) (w 0x10c09740898002 0x264192807b0742 0x290c07485cb055e 0x24bc2568a330002))) (q (q (w 0x294c04489e912a6 0x19c53f8a0309a2 0x112437d404394ce 0x42e5816914a6) (w 0x42448953125e 0x1aba021ca030086 0x2d4714862509b2 0x24bc15b80010742)) (q (w 0x1bc44f4877f12a6 0x29fc1fd80010556 0x12b40008a430032 0x28cc03d805680cf) (w 0x15e49789e9056e 0x15c0eb80671501 0x12b4521801914fe 0x1a5a02bc0010efe)))) (q (q (q (w 0x11446b485db0892 0x297c20e85e70b4a 0x6340cb85090ad2 0x1c6c5a986bb1556) (w 0x6453f8001125e 0x1ee458d84ad1486 0x3a409787b71526 0x1b8c24f807b12a6)) (q (w 0x294c3bf8057076e 0x280c000804309a2 0x1a0200cc92f1466 0x27c41b584290df6) (w 0x15f400982af19fe 0x241c80984491b66 0x1dfc497895302ca 0x172a021c0350002))) (q (q (w 0x24ba02bc92f2026 0x107c26640678b96 0x10247fe87d9088e 0x2fb45f18ec71d66) (w 0x297c0cb8b531006 0x36cc2be846d0026 0x15c22480670166 0x1ec02185c312a6)) (q (w 0xd43bf8a7f093e 0x1a0c50f84d114a6 0x4240808a330002 0x42c4f483b7020a) (w 0x12b4521892f0032 0x217c81740019406 0x1fc469a87931022 0xc1446887fd03a2))))) (q (q (q (q (w 0x1bc415b80eb01c6 0x302c1d383a90ae2 0x62fa80008033 0x2021c75b1559) (w 0x1ebc16a400186de 0x1ee43db8b1b1526 0x29b43884057825e 0x28ba033c6f116c6)) (q (w 0xd041f540899526 0x1d7c57a83bf0522 0x2cb436e8a668133 0x27a41df82b71932) (w 0x290c51985691d6a 0x96429e40b3895a 0x2fac0ec81df0462 0xf8c04d85a50bbe))) (q (q (w 0x297c0d083f4816b 0x290c538818d016a 0x4ea08dca79095a 0x2d42ef81130402) (w 0x297a05ac3e30136 0x3964434412d9a02 0x3f2c1f3890706ce 0x29e408c848108fe)) (q (w 0x7841ce83411466 0x17cc8138b390caa 0x2abc5498a7f1502 0x15c404c8a80827f) (w 0xf8c29b8dc482f3 0x46c6804189856e 0x1b432a865d0d6e 0x17cc4478a2f0a0e)))) (q (q (q (w 0x1ff44018a93155e 0x287c0c48a5f05aa 0x29e454086a114ce 0x290c20f841d056e) (w 0x254a0c4ca33095a 0x64643b8e6b02aa 0x1a8453383e30a6e 0xc3a0cdc4ad1486)) (q (w 0x3a640d0819f1b86 0x197455286b71b32 0x28bc283868f00da 0x2a4c55785f3179e) (w 0xe9c74c8b90833f 0x309455484e50752 0x7c0ce815507ea 0x21dc44482d31cd6))) (q (q (w 0x66c52f819f0ffa 0x287c20f84230312 0x29fc0bc812914e2 0x290c54086a10002) (w 0xadc5198a79095a 0xb4c01f8e96803f 0xb540cd8a5f088a 0x2f8c1d483a705fa)) (q (w 0x217455488130f46 0xadc00f850b10c2 0x29fc0bc84c514e2 0x12b45218a810d42) (w 0x31ba00fca3314f2 0x400f89e903ba 0x290c54086a114ce 0x7e5198a79095a)))))))) (q (q (q (q (q (q (q (w 0x177c07981df0405 0xfe04d83e3016a 0x7e53f8099003d 0x2d65ad84af1f19) (w 0x45018abb003d 0x1a3c036864e803f 0x37145498aaf179e 0x15c415b818f032a)) (q (w 0xa0c23a8d5482f3 0x161c03981fd1432 0x28bc0368e6b0c62 0x2f8c45a887f05f6) (w 0x2a645498aaf17da 0xb643fe8803100a 0x15c415b841f02f2 0x1e8c0bc82d88313))) (q (q (w 0x15c40c4850b10c2 0x161c0398f2882f3 0x200c5f188b50c62 0x1a3c03682cf061e) (w 0x2a4c55782fb145e 0x107c21181911532 0x6260bc8571056e 0x290c000832713d2)) (q (w 0x63e50f8a71095a 0x6462858a930321 0x27a40bc8571031e 0x290c5198001064e) (w 0x29e450f8a71095a 0x2a045728f0e831f 0xadc5968a67031e 0x280c000832713d2)))) (q (q (q (w 0x12b45218a3314fe 0x624521418f803e 0x64450f8a71095a 0x290c51981790ae2) (w 0x29e450f8a71095a 0xefc22b83ea82f3 0x299c0bc8a8115ca 0x29fc50182b7165a)) (q (w 0x7c2568a431466 0x1044630401f831e 0x89c1ca83e702f3 0x2a043508a6708fe) (w 0x27a41eb8119076e 0x4521818f003e 0x29e42568a7f1406 0x148c000401f9466))) (q (q (w 0x200fc01f0313 0x117a0c7ca0304b6 0x179c353866d09ea 0x646242863b1dbe) (w 0x224c1fb88cf0a0d 0x3a9c14387fd10c2 0x299c4a9819114be 0x1a0c5388a1f0f3e)) (q (w 0x66e51984ad1486 0x40cd844b13d1 0x6242568a430ae2 0xadc0e485cc8337) (w 0x1b840bf848a833b 0x1764059862a82ff 0x27a43d0881110be 0x2a041028a6702fe))))) (q (q (q (q (w 0x7c820818f0336 0x280c00084ad14fe 0xd7c54e8eaa803f 0x15c44a980b38aa2) (w 0x28cc2568a4302ff 0x14fc0b0419b94f2 0x159c2468e231192 0x211c3f086cd09d6)) (q (w 0x5860d8841b0072 0x168406580ef0171 0x58452f860b0c4e 0x163c000800501f2) (w 0x254c53c8a670e16 0x14f40518cfc800b 0x44c09d816301e6 0x160008953000a))) (q (q (w 0x50c4a940cb8ad2 0x2a6c232887d0cb2 0x111441b883517c6 0x10842628a1f00c2) (w 0x32c51984ad1486 0x1fea065ca7914ce 0x199c11888ad0466 0x345432a825f1076)) (q (w 0x236403188b50d12 0x189c0b580b9120e 0x15a453c84c514be 0x170c2568a430ade) (w 0x8c2031ca810dba 0xd9405585bd0356 0x57c0b184f109f2 0x26c2d281130276)))) (q (q (q (w 0xa74118409b87c6 0x11a436380aa8173 0x18c4a940ab8dba 0x15a45198abb0136) (w 0x280c25683bf0002 0xcda031ca810dba 0x18e03180010116 0x66c54083bf0196)) (q (w 0x280c00f80011576 0xc543658b3c8137 0x26c37080530232 0x2a042568569077e) (w 0x7c0008abb0336 0x353438940539406 0x21e443b8a9b1526 0x32e656809b9d56))) (q (q (w 0x12b45218a3314f2 0x14e0c4801f00a6 0x10c424d89d10721 0x21fc315850b145e) (w 0x236c5498aaf0c32 0x287c2a8835f11a2 0x290c54085711466 0x50e4a980ef895a)) (q (w 0x58634182ab1aae 0x14c0b084351599 0x7c50180011576 0x273c559896c80a7) (w 0x2eec0f988aa82c3 0x355432d841f1c7e 0x26c15c854d02c2 0x13142b886f111c2)))))) (q (q (q (q (q (w 0x28c0f689068337 0x14f43ef88371162 0x4c407c85d502c6 0x28cc00080df01e6) (w 0x324093413194f2 0x11b4702878f01ca 0xd94270818b1f16 0x4054055813d0462)) (q (w 0x1b7415b816302be 0x6dc09b85690aa2 0x2ae2d280170836 0x34144b0848d0181) (w 0x3640a386d31192 0x14f40af901509da 0x287c05680ab0226 0x15a4098800114e2))) (q (q (w 0x254c0b5890713d2 0x233452f85a50dba 0x12b45218a330b1e 0xf941aa40ab94f2) (w 0x241c05582970546 0x154404d856902d6 0x2cb453386dd12a6 0x66c54083bf056e)) (q (w 0x28cc000832713d2 0x29c42568a4314f2 0x7c40a0409b943e 0x1e8c17e830f03de) (w 0x1c4c46e88d91026 0x1b7415b87570dde 0x409c809a8183 0x3260bf8a808137)))) (q (q (q (w 0x29e451984ad1486 0x10840ce89e881cb 0x12b45218a6700aa 0x4cc64240558002) (w 0xeb2079c0f301f2 0x202c45882fb02ea 0xe4410818d12fe 0xadc23680970fd6)) (q (w 0x9e44588dbe8073 0xd5c0c6842d12fe 0x62c32881350b7e 0xd5420b834d0072) (w 0x79c219841b036e 0x3cc09d81170226 0x195433a8673120e 0x297c2d280c102d6))) (q (q (w 0x29c450f82f3119a 0x26c53c84c50e16 0x1b742b7856b0e5a 0x41df856900aa) (w 0x39451984ad1486 0x254c2a88a0300a6 0x6fc70d4039803e 0x4ec0b186cb01e6)) (q (w 0xe44f481191d7e 0x15a402a86dd0136 0x3945198001077e 0xe6501801f00a6) (w 0x2dc06c813515e9 0x28840b1815f09da 0x241c03e80850226 0x297c2d280c102d6))))) (q (q (q (q (w 0x426282f3119a 0x1f64a98551077e 0x1b4455c853f09f5 0x3afc0af8029005a) (w 0x24408c8a3b0a7a 0x29e401c807d13d2 0xefc2b480550136 0x280c00f80e50002)) (q (w 0x290c06580531466 0x7c53c8a33095a 0x22dc54040298bae 0x2bf201cc5690ae2) (w 0x1b7452f874f032e 0x1da402e8669077e 0x2cb4533868301de 0x419389e9056e))) (q (q (w 0x1f62568a431466 0x21dc388847304d1 0x254a04bc8d10ffa 0xabc19b407d80fa) (w 0x1f434181431aae 0x26e157821e80fb 0x2de2108e611b25 0x14c014818900f9)) (q (w 0x29fa00fca03003e 0xa441a040298132 0x48a029c3eb07de 0x19dc0b1815b0a82) (w 0x16941a0871f04ea 0x12d4258816280fb 0x14c03e83e704d6 0x81c17280b5007e)))) (q (q (q (w 0x33f203ec5a507c6 0xe3c09d40998552 0x32e04580ad0183 0x4044a9809919fa) (w 0x29fc12d80010b1e 0x455d801f1406 0x290c0648a7881df 0x22c67e40c9895a)) (q (w 0xefc0008953000a 0x162b48a330192 0x13142ca89671ed5 0x28cc533800501e7) (w 0x12b45218a79195a 0x3243968062800b 0x57a031ca3301de 0x48c29e8585028e))) (q (q (w 0x178475281df002e 0x107c2d283e3108a 0x6fc2828a5f083a 0x1acc31286270c5a) (w 0x2a4c38987170dde 0x165443c88771536 0x1436e80630572 0x29e426280c9077e)) (q (w 0x32b45198a71143e 0x4040008abb01de 0x290c00f82f31406 0x3344834005895a) (w 0x21fc2ca84c705aa 0x1c4c46e88db0f46 0x355c54085710de2 0x28cc15b80050556))))))) (q (q (q (q (q (q (w 0x3bc65684ad1486 0x7c08080011576 0x22c06040059406 0x76c4a9816b120e) (w 0x144f483b70622 0x2aec00f81011406 0x2322002c1890002 0x356c32382310292)) (q (w 0x179435f86c50e52 0x19fc2ef83490b4a 0x40540f3834119f6 0x2d453f80ad16b2) (w 0x18942a28bd0802f 0xf94380872508fa 0x5c13c839707c2 0x131453f83270b1e))) (q (q (w 0x290c54086a114ce 0x3eb200bca3314f2 0x3f3c35f86490692 0x25ba031c3ff0e56) (w 0x2fc55787250946 0x12a4054887704ae 0x18c2a28cfb1cd6 0xf541ed80ad03ce)) (q (w 0xe741dd83dd05ca 0x254c0b58907002e 0xc9c00281010b1e 0x29fc0008a03003e) (w 0x290c54086a114ce 0x4e45198a79095a 0x3c642a140178002 0x299a031c75f126a)))) (q (q (q (w 0x71c5ed8cfb08b6 0x10441438907113e 0xefc4a9806314be 0x140808a71002e) (w 0x280c00f832713d2 0x12b45218a7f0002 0x2d641a040179466 0x2ea045c2af19fe)) (q (w 0x2b615b84210392 0xb9416e84d31ef1 0x4e405ac2af0116 0x163c000816b120e) (w 0x2ee2568a7f12a6 0x33a467d864508bd 0x410405d8c2f0912 0x7c5018101002e))) (q (q (w 0x5e000852314fe 0x2a2406282bd11c5 0x11646aa8b0b0f8a 0x2ec31685108177) (w 0xae403c828b1c7e 0x38fa05fc4c50ae2 0x1f1c05d800300e6 0x43473481770a9a)) (q (w 0xe2b884c5021e 0xafc54d854d0e25 0x58405f800310f2 0x1bc413780b30572) (w 0x5ea001c4c50ae2 0x7f46b281c30dea 0x1f9c3d18a9b03f6 0x3e4441f88371026))))) (q (q (q (q (w 0x43415b856f0a06 0x2ce1458079021e 0x16f429e81471a09 0x13ac187818d170a) (w 0x299c2158e23010e 0x2ee53c88cd14be 0x2fe15183e50a85 0x154405d81390155)) (q (w 0x28c2b489e90002 0x57c0b180bf12a6 0x241c0e385690a06 0xc9c08083bf0822) (w 0x2ae00084ad1486 0x18b43ca83870a09 0x1c4c38b80ed0d66 0x21dc54d85d51526))) (q (q (w 0xae42a88eab10f2 0x2ac4a980bf898a 0x43c0868a71143e 0xc9c4f48a791466) (w 0x2a042568a430002 0x29c450f8a790006 0xc9c4f480050252 0x5c0008a03003e)) (q (w 0x2ae2568a431466 0x1e42108ea11b25 0xe9c04b40c1898e 0xadc75080ad0602) (w 0x2a8204bc6f10ae2 0x1e8c557830f00da 0x1c4c46e88d11026 0x15c43788cad018b)))) (q (q (q (w 0x4345388a1f1502 0x419389e9021e 0x10fa066c4ad1486 0x1c5c45084590d26) (w 0x2a6c5d587870f2a 0xc3c44b889d032a 0x19540438edd046e 0x140c3a98a670452)) (q (w 0x15a42b5856f0072 0x43c0868a71143e 0x290c1df87690d06 0x2d147534039895a) (w 0x17476b8a5f0dde 0x390a02ec769095a 0x33ac2ca86f30f2a 0x1f7443b834f0e26))) (q (q (w 0x724750808711a2 0xe402e8a670842 0x287c06683bf195a 0x27a4087810d14e2) (w 0x290c5198001064e 0x7c00280ab095a 0x5ea00bc0171406 0x5a01cc30f00da)) (q (w 0x2fb44e640178312 0xb643fe8803155e 0x3a94039819501da 0x15c42a78549108a) (w 0x1ff40f9830e80bb 0x21e24e8e3f1776 0x3b41418e491da9 0x3a943f88073032a)))))) (q (q (q (q (q (w 0x17442287eb0df2 0x254c2a78549010e 0x290c00f8a71143e 0x28cc002826f095a) (w 0x1e8c557803880bb 0x3aac44188771026 0x29c42b8826f00ba 0x7c08680051466)) (q (w 0x5e201cc4ad1486 0xefc57a83eb071a 0x280c01c8a8115ca 0xe653f8a79002e) (w 0x1b8c1db82650629 0x1a84533847f072a 0x29e42568a431502 0x12ca02ec1011466))) (q (q (w 0x15741db83151572 0x1b8c02ec05d19f6 0x40454086a114ce 0x12b45198a791486) (w 0x117423f8182810f 0xe44f480870aca 0x404501800114fe 0x2ea01cc017003e)) (q (w 0x58c48380a3038e 0x3cc2b480b302be 0x29c450f8a670842 0x290c53c8a330202) (w 0x25fc41b4087895a 0x20bc752801d032a 0x232200ec5031c0a 0x74236818b0f2e)))) (q (q (q (w 0x241c0af81c701b2 0x287c05f816b0ad2 0x28cc262810114e2 0x1b74087810d05e6) (w 0x290c4668a5f0b4a 0x29e40438953095a 0xc5408cad077e 0x40948a71143e)) (q (w 0x28cc002801f1406 0xe42568a4314f2 0x2cf42b480f28007 0x7653c8a3314ce) (w 0x2b5c0b1853b1571 0x21401680b109f6 0x79429e80f90276 0x369c04881bf003a))) (q (q (w 0x1b4436583b90dc2 0x27a40728cad1d7e 0x12b452180390006 0x7c0808a030002) (w 0x32b453f4003802e 0x15c437880c503a6 0x4345388a1f1502 0x290c0e98a7f021e)) (q (w 0x15a4060401d895a 0x241c1ac8a6702be 0xc0c15783af079a 0x743b48d57077e) (w 0x12b45218a330202 0x280c2258a7e803b 0xe626380b6805b 0x744f48cad0059))))) (q (q (q (q (w 0x1400b80031406 0x1eaa042c001003e 0x210c453823306a2 0xe44331847f09c6) (w 0xc440e08e6114ce 0x39a42b9839d0982 0x21fc5448d2b0862 0x1c4c46888db155e)) (q (w 0x15c401686f1010a 0x45388a1f1502 0x12b45218a330202 0xc00e89e90d06) (w 0x280c00f8005002e 0x299c03c8038810b 0x1d4476b89070ad2 0xee404d86cb0382))) (q (q (w 0x1da475f8da70dc2 0xc00e89e9010a 0x42568a431466 0x1400f81011406) (w 0x254a001c189002e 0x5e001800582ae 0x5ec16b80ed0441 0xe9c34782090c9e)) (q (w 0x1e8c5498bcf116a 0x21dc43e81071026 0x7615b85711106 0x287c00e80171cd5) (w 0x12b4521800314e2 0x2a0453c826f098a 0x280c19389e91576 0x40a00fca330002)))) (q (q (q (w 0x22402540398e1a 0xe473580c710ee 0xfb413c8bbb0fc6 0xdfc4708781073a) (w 0x7c38586f106e2 0xc1b48a71143e 0x163c19389e90ae2 0x280c2568a431502)) (q (w 0x2aec5198a79098a 0xbdc765401f8002 0x2dc40fc8bc1080e 0x1fc40bd879300e6) (w 0x22d403682090fe6 0x204c3f38aaf16de 0x220c43b887b10fa 0x9bc26285711cd6))) (q (q (w 0x5c01cc10f021a 0x29c450f8a79003e 0x290c5408a330006 0xc9c4f48abb095a) (w 0x301a00fc0011406 0x12e12a845f05ca 0x39a459c84c11aa9 0x218444188eb00d2)) (q (w 0x299c0c88a5f050e 0x15c45388a1f0f3e 0x290c5408a3312a6 0x2b45334079895a) (w 0x134c046839d01ae 0x12b452180b519fe 0x40467e80011502 0x151467d849300f2))))))))) (q (q (q (q (q (q (q (q (w 0x41044a9837d0096 0x28cc2b8800306d2 0x163c55d832713d2 0x280c2568a431502) (w 0x29fa00fc01f0002 0xc00f804b8092 0x46c01f812c803f 0xea432a86b7083a)) (q (w 0x186403485070a16 0x299c0008a1f1676 0x28cc53c849d0d42 0x290c557857100da) (w 0x3a3201fca93095a 0xe7401287371d4a 0x26406583e7120e 0xda45388a1f12a6))) (q (q (w 0x82452f857100da 0x2a3401f810100fa 0x7c43b8aaf10f2 0x163c50186a114ce) (w 0x22d400184c50002 0x29e400b8e6b10fa 0x12b45218a811466 0x940648a7e804b)) (q (w 0x12400140259466 0x96012818f14fe 0xc443b80051cd5 0x28cc53c86a114ce) (w 0x165218a810ae2 0x1415583b704b9 0x280c000802513d2 0x7c256800306d2)))) (q (q (q (w 0x39ac01c801c800b 0xc5388a1f002e 0x9bc26284ad1486 0x12451980051502) (w 0x12a00ec00314f2 0xc501801d03a6 0x107409f401d803e 0x172012ca930a16)) (q (w 0x21ec5b780250202 0x29fc00b8e6b10ee 0x7c2b88a030002 0x1a8453386e3000a) (w 0x2a042568a4314f2 0x1600e89e91466 0x14385878116d9 0xc1b48a030002))) (q (q (w 0x1600e89e90b1e 0x27a400280490059 0x160018001003a 0x3234031810100a9) (w 0x5e1df8ce91da2 0x32c40c280011576 0xda43968ae5191e 0x145018a7f0006)) (q (w 0x5c014401d9466 0x32c40c28a33003a 0xda43968ae5191e 0x145018a7f0006) (w 0x29fc5728c8f0912 0x1cb400183691406 0x6240018049000a 0x2001c95302da))))) (q (q (q (q (w 0x280a000c0030186 0x2a0a001ca7f006a 0x29ec3208a690d42 0x1942002c00b148a) (w 0x5e10b85bb053a 0x252c4ab86a11285 0x1a8447d401d92a2 0x2414481890b11fe)) (q (w 0xd1c80e401f91fa 0x12b42d9801d02d2 0x247a012c0010016 0x16cc00e802502d2) (w 0x2624000800b095a 0x12b42d9800b003a 0xe5417240258002 0xa619f80530662))) (q (q (w 0xa4669843b13b9 0x5944fb8abf11fe 0x28ac525894702ce 0x12b42d98025001a) (w 0xb7a016c0010016 0x1bc41c080e908c6 0x1c4c652824e8063 0x84446887fd106a)) (q (w 0x27dc01889dd0652 0x1bc42ba857702ce 0x2e0c3f784210702 0x283c5268a39128e) (w 0x29445158a571496 0x12b40168025001a 0x2012c0010016 0x40f4503402d8a4a)))) (q (q (q (w 0x9601680248063 0x11dc31284ef1249 0xa41168abd089e 0x24647a485850b16) (w 0x5a40b6901d200e 0x1bf400087590016 0x11dc49e4039804a 0x5c4477802919a6)) (q (w 0xe4486894b17e2 0x43ac85b30016 0xb482184ad004a 0x59401488fe805b) (w 0x1d64669816713ee 0x27da01cc00b1496 0xe44ee816708ee 0xb40068a2b128e))) (q (q (w 0x9400084ad0b66 0xe625684da805b 0xcfc3898afb0375 0x1d4c02f86ef0caa) (w 0xefc079856912f2 0x24641c085510eca 0x14942c6800b1262 0xe4012816902da)) (q (w 0x363201fc001005a 0xfe000803f02d2 0x401f816904e5 0x3cc2b4805e807f) (w 0xd841c085510772 0x5b480e89311232 0x24b2024c00b02d2 0x4012804902d2)))))) (q (q (q (q (q (w 0x14940168039007e 0xefc0c040398002 0x5c43b2833f11de 0x2c4a58cd317e2) (w 0xd6c33e8308807f 0x12641b5858b0546 0x1261ae805f07de 0x1d941dc832911de)) (q (w 0xfc49e8bf102e2 0x12b44a280010016 0x9400080390082 0x60201cc5ab005a) (w 0x27dc47f8765067e 0x27840b38165073a 0x3a40058a4b19a6 0xca4024403f8702))) (q (q (w 0x27dc47f87650772 0xfc4ee816702ca 0x28ac51c89471706 0x940168039001a) (w 0x96000800b095a 0x24ca016c5210001 0x149449440398a4a 0x960168024807f)) (q (w 0x94016c51d0001 0x2abc8198e3c804b 0x14ac49340498cae 0x1484516404b8016) (w 0x1560b98b8280a7 0x111202ec6d50941 0x12b4124405f8e8e 0x102c52540638002)))) (q (q (q (w 0x15a034c0010016 0xcfc0e9406d8216 0x448488f500f3 0x253c090407d804a) (w 0x2e4c43081c10f46 0x27da042c5711c9e 0xab40428b830052 0x1b4030807700fa)) (q (w 0x108400080250762 0x8ea036c06300d2 0x27ac4ee89d30052 0x1bb2036c06d0002) (w 0x251a03bc6db065a 0x1f607488ef02e2 0x449f802912a9 0x1b4014c0e900fa))) (q (q (w 0x401283b100ee 0x1db43bd8a0480db 0xaac19f83f080fb 0x9403e806d06d2) (w 0x5a411e406d8002 0x142c0e688611552 0xadc08580291726 0x27f44e985710842)) (q (w 0x2c03689f713f6 0xec403e807700c6 0x2832014c001004a 0x4012833f0222) (w 0xa6014806d96fe 0x2a4c30c8ae7179d 0xa458140858ae2 0xa6000851d0002))))) (q (q (q (q (w 0x2784043c39d07dd 0x644688ca28113 0x251c085870b010a 0x1a4527808901d2) (w 0xec403b88f700c6 0x419f80250556 0x6480189dc8033 0x401283b100ee)) (q (w 0x204c474801a8033 0x216442f87b70ffa 0x42c727808510c2 0x274c2b884210602) (w 0x644fb89fb13fa 0x23dc03186f10016 0x401283b100ee 0x1b401480011606))) (q (q (w 0x943bd8bee8033 0x1dec5bf401b8002 0x6601280010032 0x62014c80d0e71) (w 0xb481480010a3a 0x4074669893c8033 0x2c03181690252 0x1aaa034c0190002)) (q (w 0x338425c8593178a 0x216442e8a9b17c6 0x1de2c9871280db 0x1e8c5f188dd19c2) (w 0x13a2042c2d51006 0xc743c78e5d0ffa 0x2141b8837f05c6 0x40348b02810b)))) (q (q (q (w 0x226669900480d3 0x1a4046c51d1495 0x62048c0010016 0x24400080630112) (w 0x1a60008b0300d2 0x1e8c5d5885f03e9 0x2ba2044c89f113a 0x232048c0091a0a)) (q (w 0xca41f440998016 0x26e000802500d2 0x26c5348a911295 0x2b745258a59032e) (w 0x6401289fb0a3a 0x5cc000800b00d2 0x2ae000800b011a 0x23ba04dc09b17e1))) (q (q (w 0xca40b8816916fa 0x1a401280010ef6 0x338407f8076815b 0x1b454d8be304f2) (w 0x142c430885910ba 0x3540e08d8680ef 0xad435c86bb0636 0x41433080848163)) (q (w 0x1bc4733812b0212 0x1b2042c5710842 0x2c406a83c10536 0x1dc08080850d76) (w 0x1bc4733865505e6 0x23d400d85710842 0x27bc4fe8a0502e2 0x1b6c012809b015a))))))) (q (q (q (q (q (q (w 0x18c00c800100d2 0x37e402b401b8156 0xc7c1b4894701d2 0x2b7452488f90382) (w 0x943bd851d0652 0x1ec03180ab00d2 0x4004000801b0032 0x200dc0010036)) (q (w 0x6c0b981671fda 0x296a00dc0011606 0xfba036c9fd15ba 0xca403bc6ed0906) (w 0x29ac4fd82130772 0x1a436d80250016 0x2522042c01b0002 0x34fc02b409b95ba))) (q (q (w 0x1ec012809b11f2 0x6463a80010652 0x6c03482f300c6 0x298c14c8a6080af) (w 0x199423287fc8157 0xad4453816f1cde 0xc44189897b0202 0x23e40e081c50396)) (q (w 0x2b7463a80570156 0x1a0c0b4893f0652 0x6c03486db05e6 0x64042842100f6) (w 0x2ae000802500c6 0x5a449f8329063d 0x1a4055836900fa 0x24fa03ec001004a)))) (q (q (q (w 0x26c49f405780ae 0xb1c1d783ee8137 0x1dec1948c750626 0x5ba055c6db05e6) (w 0x1954332874f15be 0x11b470280891936 0x91c1e5823f0012 0x229c0558a070ec2)) (q (w 0x7140e5897b0f1e 0x38c04d88f90382 0x1a0c0b4805701d6 0x1a403d801b0db6) (w 0x640428001004a 0x26c000405780c6 0x2d7a044c069004a 0x41458d8a8d162a))) (q (q (w 0x32d471c8bf30fbe 0x2240cb88f9038a 0x1ec012868302e2 0x2260318019010a) (w 0x38c04d8b5f11f1 0xdc41bf808901d6 0x1ec03e80570702 0x214000802500d2)) (q (w 0x1b202bc0630032 0x21421080570ada 0x6403180250002 0x3204509405780d2) (w 0xca456e883700b2 0x27bc5138bb30ef6 0x9400583f3142e 0x1a436d801900c6))))) (q (q (q (q (w 0x1ba02cc01b0002 0x92036d0010a3a 0x6c00080690156 0x6403d88f90382) (w 0xb44fb401980c6 0x15c04c806d0032 0x4034802500b2 0x5cc00cc0011606)) (q (w 0x6600080191fde 0x353a00dc9011ad5 0x1dec6bf402d810e 0x15e00c80250002) (w 0x243401681d31151 0x15c29289190556 0x9457880390ae2 0x12b400c85a30002))) (q (q (w 0x640208000805b 0xb6016804182da 0x9041d383a91969 0x3043a0878d1c8a) (w 0xfc01286830452 0x15c4000858d0842 0x15e25680190b46 0x23c41638499200d)) (q (w 0x245c36d8361076e 0x168c2b8858d00ae 0x6448c877b095a 0x22a02bc001004a) (w 0x18ec24786af0e32 0x17e43bd800b0036 0x123c5fc4059855e 0x1644548037012e)))) (q (q (q (w 0x3a8408088ed106a 0x245c15b8b2d0182 0x15c56185f915ba 0x1a0c00589190ef6) (w 0x10842c7890f004a 0x401c85710b1a 0x149425680190b46 0x3f7a016c02d0002)) (q (w 0x4292802d0032 0x3f7c5788110805b 0x6400080250a4a 0x23e45614037805a) (w 0x3a9436380730122 0x243c2b48e051e92 0x72401f84ad0b46 0x2423680190b1a))) (q (q (w 0x1d8436a83bf10ce 0x15e01284890002 0xc3c561818d001d 0x1ff44b883690452) (w 0x15c0608ea111da 0x12241df88670012 0x943b082b7165a 0x42c684210daa)) (q (w 0x6448c84ad0b46 0xd841db8076801f 0x1d8448c800f122e 0x6400086d5004a) (w 0xdc000802d0a4a 0x24c00c8ad30082 0x1262000c0010032 0xcc41c6839505ca)))))) (q (q (q (q (q (w 0x6614880b8801f 0xe244228e930885 0xb63b58e9c804b 0x1b9408f82c91d85) (w 0x1062a68984806f 0xc4406d8a410429 0x1662e38c2c80af 0x18e2928c5b0185)) (q (w 0x280a034c51f0879 0x401980630a4a 0x2bb41ba886480db 0x52037c0010582) (w 0x85c02884cb0c6e 0xf641558453041e 0x1de00082ef035e 0x133a03ec06d06dd))) (q (q (w 0x216256806d0bae 0x3ea043c07d1405 0x16c04340898002 0x12b40368a7f0bae) (w 0x70403080da80b7 0x1dc02e800480c3 0x24c42568055140a 0x1602d8b8300da)) (q (w 0x281403680551261 0x190402d405580b6 0x574166806e80ef 0x24c425685b300ee) (w 0x1402d800b00da 0x574581406f8002 0x1da043c00b15ba 0x1540438a7b0d42)))) (q (q (q (w 0x29a4002806f1506 0x2c03689311706 0x16256805b0b66 0x41d98021138d) (w 0x1be3508ad280ab 0x24cc02a8077925a 0xecc28e8b23001a 0x400589270042)) (q (w 0x3dc5888918810f 0x147400d800d0676 0x249c568876d0bf2 0x21e00080870016) (w 0x1da045c06f124d 0x16cc0058927010e 0x16c28e800d00da 0x3bea03bc4ad000a))) (q (q (w 0x1b400680771f56 0x1de000805b0a3a 0x15ec19c826d0229 0x6bc36d82c10872) (w 0x21e00083b30042 0x1cb4048c1690039 0x27dc25584be812f 0x294452589dd0616)) (q (w 0x148404380a1012e 0x841d9805508a6 0x16cc03b800b035e 0x1402d851d095a) (w 0x26745d340558002 0x1db42fc801b01ee 0x2c2200dc0010a3a 0x139c5f840878c52))))) (q (q (q (q (w 0x40438b950db6 0x21c2ff8090810f 0x2c029872d0016 0x3a029c51d2056) (w 0xc400f80f70ee2 0x2c21a817302e2 0xd1200fc72d0002 0xdd478a821b0782)) (q (w 0x277436d82c1059a 0x14c00f8a4b19a6 0x2c03680550036 0x147425685b300ee) (w 0x6e000800500b6 0x266a00fc64d1e35 0x334c01083b31646 0xf1c80140538002))) (q (q (w 0x6c00f8053141a 0x12b42d9800500ee 0xa3a029c00100b6 0x277466980558042) (w 0x295c36a8759078e 0x6c00f851d00a6 0x12b42d9800500ee 0x152002c00100b6)) (q (w 0x14804401b8002 0x1b402d800b0a3a 0x7e81e89f6800b 0x24ba029c00108a9) (w 0xf0c03440558066 0x1560008055125e 0xf8c015821d0b79 0x40d780050e16)))) (q (q (q (w 0x40dc8b8480b7 0x1de0a7884080d3 0xbfc17d81c31d61 0x8d407a82b2810f) (w 0x2667c080548123 0x3d5a04dc2191485 0x404840a18252 0x85c79c820e8123)) (q (w 0x2441ec82ab08a6 0x2ae00081af05de 0x121c2098c1b002d 0xac02d846701ba) (w 0x1438585a507c6 0x40d782ef0122 0xaa4253820c802f 0x59449b89070382))) (q (q (w 0x254c00b8a670842 0x280c17780ab0122 0x175c519809b00fa 0x5e0008055035e) (w 0x241c26c825319fd 0x5a4529877f02ca 0x59c50184dd05ca 0x26c6698a6712a6)) (q (w 0x15400b85d71466 0x5a452980130002 0x21a015c05512a6 0xbcc47b87eb0af2) (w 0x130c23d804c80b7 0x28bc6e5404d8c5a 0x23dc54c8a9306a6 0x27c72f40ab85e6)))))))) (q (q (q (w 0x23443ee88350e2e 0x5540a9804d0156 0x42c07080e702a2 0x16a026c07b1c7e) (w 0x2f8c5178e7d0986 0xa0c54c8a930a6e 0x2e6c5f987b70f76 0x1ec71f810b009a)) (q (w 0x28841388c34809b 0xbac032824b0d8a 0x16ec4238de70ca2 0x594483804d031a) (w 0x1c2c0348b7b0806 0x299c2d284fd14e2 0x4c2be872d19a6 0x29e4002816914a6))) (q (q (w 0x28cc04d89530056 0x402a80170bae 0x35541198026809b 0x288417d83970146) (w 0xbac03282b50586 0xbcc47b841b0b6e 0x2a640268e3f14e2 0x130c3db8a93145e)) (q (w 0x280c03d84b904a6 0x7b4483810b02ce 0x1eec5f68be3116a 0x29e40b48a530026) (w 0x28cc04d89530056 0x402a80170bae 0x9b 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,136354542354496),(2,1876092),(3,77380661402826375878418604),(4,14631420108),(5,2040039),(6,15033171992),(7,1153060605781278865),(8,314470925342952964936547246105),(9,15369773261),(10,9798992004),(11,136354810224680),(12,106115355779112),(13,1153058410315161640),(14,76775645018622205146882076),(15,594280740356652543638118260800),(16,136901613223976),(18,3657466508899772252721287022556177225918513156),(19,7674764365755724210318),(20,11474446838077609197630),(21,136355616956471),(22,140203706294465),(23,4169459612149284053069),(24,628946083992553156790731857984),(25,12953264180),(26,139104865755329),(27,7932969247590541787283),(28,139654687866904),(30,38388006967746293205024828),(31,16710983704),(32,123315045764145496264917058),(33,1148557009845362871),(34,84672462872628),(35,38388006967746293205286972),(36,1022576860456691853358942175287),(37,136904297988120),(38,695797263928695897760090169399),(41,132506252222648),(42,2031640),(43,70124486763717618589302824),(44,945824577910272758283002896423),(45,421967749200254402591634047318574577819670),(46,1148554809546645544),(47,24181209932193064376500232),(48,8560118002695306272777),(49,1253441),(51,63140905975320217622819762066220875804),(53,8449478081654073696308),(54,153),(55,4685981958111478079512),(56,136904633532440),(58,74960411407617964272287784),(59,8458705676936036747695022576123933),(60,1139547611097210920),(62,2031681),(63,55617340003327623834951720),(64,139654687866977),(65,110510113611816),(66,2031713),(67,1000349247404596392922376904726),(68,1499201),(69,69518843010058866842591256),(70,136904633532512),(71,1148554810351951924),(72,12349374611),(73,16710893592),(74,16710639640),(75,72544035579941407848849433),(76,2031840),(77,2031702),(78,7674764348711280640132),(80,1117015866312679449),(82,2574904578716223888894788862364394205864811656155064606726),(87,127008962437172),(96,255044968012293730547548889105),(103,574460400068223070638363279400),(104,567611759503734255397161606097245829398557),(105,122058542571662),(120,1130506872912248884),(122,10000425012),(123,136902151184436),(125,12281454644),(126,10000310324),(162,9298023808193461969043),(165,136902620020760),(172,5192928283521803565767378060378284),(174,623991299749632836744430034969),(190,16711942209),(195,38388006967746293205229647),(201,846777896961876020),(204,20771337599837721755952508793843449885),(209,10773132750418941878276),(211,95118829191208),(212,77380661375804778315612350),(214,90718635196456),(215,125905154768936),(218,125905692565556),(222,1026915284114505769),(234,100617059360808),(236,127005338427432),(237,100616522227752),(239,127004801294376),(244,1035923583015108649),(245,574473698252265859756737200168),(246,7464738912279247193402483138699281),(251,767554863178799545422083964932),(255,111234309995293603084910637),(262,6789194543930004275240),(263,8560118009300832780328),(264,8377090783555639188407467368964169),(265,1157562001888428096),(267,8560118009300698333224),(274,108505261770026216487231561),(277,819690320177823768),(279,16980385847),(289,1026875694917255192),(292,136903559659545),(294,16107970672),(296,42540407629094653199503658337270300711),(307,12819341489),(319,136904230830166),(324,9445881489759491203124),(328,106114751782952),(330,846777896962129972),(334,106114751766568),(338,38387896287284599861149758),(339,31133049917346786107006998),(340,106114751537192),(341,132504104607784),(345,828760198978109492),(352,12282388532),(353,12550823988),(354,846777896961998900),(358,136901614297140),(365,106115557187636),(368,1031430430359216180),(370,12953575596),(371,106115557081140),(372,106115557072948),(374,846777896022474804),(375,106115287646248),(376,101717106917416),(380,9335137989766461972532),(387,14056981996249889415216),(390,1153054008711503924),(396,1148524020133707828),(400,846777897297674292),(401,1121499673590530100),(405,1720444884026351671),(407,9076626847211917049908),(409,140200014716980),(410,828760199582089268),(414,1153027619828400300),(417,1008885487810879513),(420,9150666052578913615913),(421,4686022490508392587311),(425,103374594950229797806350343),(433,1022418281489924148),(438,21104029996757999467943174895263260718),(442,1031425481684066356),(444,38388006967746293205286953),(450,314468808837270880602240155676),(452,262473514794756239832709087236),(453,633901773785977887723682725940),(457,16912449560),(460,9076829514694921470004),(461,7932969247040047595572),(463,869298094457880628),(466,1153027619828146228),(472,136905372803112),(473,136904835899432),(474,8523265057949247488175),(481,16644571233),(482,1121500773101920308),(483,1148557009911996468),(484,1148550409084141620),(488,108505778346419773397311553),(492,132506789388328),(495,9445854497302006734900),(517,126450683093017),(518,1459221259950268420),(519,1148554809747972148),(524,128108608430120),(531,138546787393561),(535,67706967008232606685118516),(539,38388006967746293205270601),(540,1031427681042202664),(542,15033639008),(548,136354543149262),(550,9335174025162362724404),(553,1044961019980455988),(554,1085491218207932468),(556,15053020595190753755202),(560,8855486620552901754921),(565,103366442246196),(584,77681158625073229311574068),(586,13577312605488510918735),(587,8449478081103512387636),(594,1121531563320287272),(595,1116972981668618280),(597,139101174472756),(605,9445602264932588593204),(607,8560320677882342178868),(623,15034138710),(640,633901471333153047983961800845),(651,704536),(659,9408947487359112798260),(660,6443040792),(662,70126147029240944149037108),(667,1022608598670229526448183894038),(668,15495837029652341907482),(685,38387564223370526038982704),(700,17614218290707897049534109230584750124),(702,136354543165644),(704,9334921797192131969076),(707,119998505593084561550655492),(710,16710942744),(723,15436906723),(728,13134536697924534214661),(740,13208364209366274596947),(741,136349105758233),(747,2031817),(748,201),(757,74962182511230063470780455),(761,15237582622516214161430),(765,138551351550127),(792,539068416266718458408634578121970246172713),(793,13134644785966536564809),(799,16710811720),(808,1135039063399170220),(823,105563317608512),(848,4685981958111478079561),(891,14020097521898996146268),(947,38387896287281848330412073),(963,1751936540138848260),(964,14093884496544566927454),(970,1842008532686258180),(979,1751958533056086060),(991,3547417),(1013,14942340130748496445506),(1015,4685981958111276752969),(1016,1819512527466643500),(1017,1842030525603495980),(1033,3547447),(1045,9076626847213796245567),(1059,138554573168781),(1061,1896082519909613618),(1071,3514711),(1088,108203546837467422681391177),(1101,3481959),(1105,15101247574),(1114,3481969),(1135,125351037247513),(1144,40877614983828106289944744062851145801),(1147,1491011),(1159,548888),(1179,3800421130838347137049),(1202,15237402456538739040278),(1206,13577366650331427348521),(1209,556765430383695264656238594625199506169885),(1222,4612235513113841639501),(1230,15033630785),(1244,684626314707312664),(1248,1843224),(1249,20771337592410081520240228793716146205),(1252,1121528813735829601),(1253,9408920425622596403252),(1286,2080894),(1296,136349240836228),(1303,1540300897656692758),(1309,855785096552194183),(1337,8892402629996791210129),(1353,3383639),(1356,3383607),(1357,3416445),(1367,3383679),(1369,3121521),(1370,37783433377478385121067088),(1376,1157562001754161216),(1380,61147023387114284271687726732105170990),(1381,12885491776),(1385,589848),(1398,1148519072331612310),(1404,38388006882169101775986713),(1409,2039880),(1427,106115288719412),(1429,3383655),(1436,115465033918152339079282710),(1440,1117010917370028164),(1441,309519165997544756919495245870),(1451,262472305979671133941301526556),(1454,123709756571796),(1460,3449175),(1463,3449161),(1473,138555176222816),(1478,38388006967746293205008422),(1485,84628017435285879810891796),(1487,633901471333153050184327233708),(1491,16711680064),(1493,3514697),(1495,38388006967746293204910118),(1497,99135717629532080812924953),(1508,34156213174254881670037540),(1517,108202661339699891323461673),(1521,3481929),(1526,3481897),(1527,105559626350617),(1544,108203546837467422882455593),(1560,12618036865012607426579),(1571,1612349146651205670),(1592,1720444885033402430),(1605,16643792921),(1618,14020097521898996146236),(1641,3800421132487614603289),(1648,12101424440460527869977),(1649,14020088513049668231213),(1656,1085481321462112396),(1659,1333157301674344456),(1663,9445818439365111021713),(1669,6510264345),(1684,115154353777909426801123369),(1687,1085481871150817420),(1688,74960779977655086718722073),(1706,2576128490155799620174094440783916),(1718,16710811672),(1727,136902083084312),(1730,33249260510085932839911446),(1732,1878091761571389541),(1734,136905304703000),(1739,1603340847884836900),(1753,9445818456959444811921),(1779,1135039063399170237),(1797,16644177945),(1803,15237433991081979469849),(1813,31133566520765789206003734),(1815,828762948495523990),(1822,14093884498193834369086),(1823,4685981949314176983048),(1843,38388006954235494054682697),(1851,12618144960200965808201),(1854,12101424440460393652249),(1856,1711436585126060123),(1857,9445881489759759958192),(1866,12101519029247312207942),(1872,124825391327875845084078121),(1874,14647106643980540108804),(1879,123625283051928447866822660),(1889,74356059178275094828253334),(1905,124826092322162295106363431),(1907,855785096552431751),(1930,1008906931979452512),(1936,136351724003460),(1942,1117016417277452433),(1960,108203546837467422882717769),(1961,136349106053145),(1965,1112516666678870180),(2002,1117015867252736073),(2015,136349643186205),(2024,15034032224),(2025,17047494782),(2026,136902620217416),(2028,15100026905),(2030,16643530777),(2032,123155503390744),(2042,16710639641),(2045,131948912320537),(2046,12101519016052702519301),(2048,136902083346496),(2049,100062068129817),(2050,136901412257846),(2056,16644841544),(2062,126454038577249),(2079,109957672927257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4ba013c279004d 0x2a4c45c8353014a 0x2eac5b788130f7e 0x42c41f8837106a) (w 0x1a22032c07b1c7e 0x103431687171566 0x5540a98787105a 0x2b22034c0e101ce)) (q (w 0x2abc45a8a2f0656 0x2e6c3db87bb1526 0x2a425b865500d2 0x108c5ae8f2d0012) (w 0x39f46708403083a 0x4408582f311ee 0x241c2be807b1c7e 0x2da429c406982ca))) (q (q (w 0x5340aa8025145e 0x7f2012c0e101ce 0x40c681b5004e 0x194412580bc804f) (w 0x2a401385bf108e 0x1345f68b5d0012 0x130c0128b9b0f76 0x241c03280690972)) (q (w 0x1c2c2d4801302ca 0x169453882f311ee 0x294c71f8cd314ce 0xac53c807b02d2) (w 0x42c4a98017000a 0x1542eb809b1466 0x7dc203805a8013 0x161a012ca2f1672)))) (q (q (q (w 0x18c420386890e5e 0x941d38d551686 0xbcc47b8e7d12da 0x28bc03d8e3f0022) (w 0x8cc04340258216 0x13c0b1839d05ca 0x12e4261809d0fd6 0x28c009857d004a)) (q (w 0x22d451781ed120e 0x2a4c5578bed17c6 0x28843db87bb1532 0x37c07a80fd1736) (w 0x38fc0b48a530012 0x1ec53882f311ee 0xac53c81671406 0x42c4a98017000a))) (q (q (w 0x1542eb809b1466 0x4c0d440098002 0x5a4529876b077e 0x59c50180091502) (w 0x334c53389530056 0x5c2eb8a330136 0x1dac144400980aa 0x14400a40138002)) (q (w 0x5e10b820f08a6 0xdc1ba81250029 0x24fc593806b0736 0x9600082c1128a) (w 0x9e0008b2708a9 0x2441ec82ab002d 0x83200bc001035e 0xb841738a3b0522))))) (q (q (q (q (w 0x40ed8439035e 0x1d4133807e8057 0x28840158a031ea6 0xbc421c809106ea) (w 0x244f482c1035e 0x27a2015c00100aa 0xde000800901f6 0x1ac76183751681)) (q (w 0x1b9401b8a03164e 0x244f482c11486 0x33dc24b404d8002 0x3c8423783890046) (w 0x1f7441a8bb319c2 0x1fbc71f82110aea 0x5a4529802714f2 0x287c53880050b52))) (q (q (w 0x108402a802b00f6 0x299c2eb8a33009a 0x2c9c1ba8953015e 0x27a416080371406) (w 0xc62015c0010012 0xdd40158a811e42 0xb0401b8a03164e 0x26000800913d2)) (q (w 0x1454004402b9ada 0x10546f385ba806f 0x14385852d06c6 0xdc124404d8002) (w 0x33a01bc02b0012 0x13e16d82e70522 0x2428e817d0011 0x16e21082a680a3)))) (q (q (q (w 0x149401080171231 0x110a032c0010012 0x1f7403981f90046 0x1dc42c4069906a) (w 0x5dc22c84e31cee 0x1f2402085950982 0x21dc0348ea50f2a 0x304750865f11a2)) (q (w 0x108437885711cce 0x106086810f0392 0x10401c840f1afd 0x17e40a5806500b6) (w 0xdc47b80050bb2 0x24028858d007e 0xe944dc40058002 0x246407b8765121a))) (q (q (w 0x2b4c35080390a4a 0xdc2c680051b1a 0x1600080510012 0x144010801717dd) (w 0x5e0008009000a 0x1dec0b883a51205 0x2c0c66989fb01ee 0x144004800b002e)) (q (w 0x5e0008037000a 0x24290903f0009 0x280402e8a7c8073 0x24dc030805e8083) (w 0x108404b8041098a 0x42c028800b0072 0x37c2908037000a 0x8400b84bf009a)))))) (q (q (q (q (q (w 0x400481af0766 0xe404b82128073 0x13427c8f5b0036 0x841d98521097e) (w 0x144004800b035e 0x400b8037000a 0x6e2908008802f 0xdc0028cd3207e)) (q (w 0x14094901d002e 0x22002c0090016 0x13c4fb40178126 0x12fc229851d002a) (w 0x6bc01083b30122 0x3f5201cc0010012 0x5c0048cd30036 0x1440028039006e))) (q (q (w 0x240058005011a 0x14801822a800b 0x14802800100a2 0x244e480058012) (w 0xde1e28014802f 0xac02881690049 0x47401b4025800a 0xb041e58aed0057)) (q (w 0xe6201bc001059a 0xc2015c2e10056 0x144015800b006e 0x1b6c00b801b004a) (w 0x2416682c106ea 0x20aa00bc001000a 0x144800401b8382 0xe62012c009002e)))) (q (q (q (w 0x1b6c012851d1e2a 0x5c16682c106ea 0x160008009000a 0xaca004c0010529) (w 0x416240178002 0xae00080f6804b 0xba2018c001164d 0x417640378002)) (q (w 0x10600080f48073 0x68a026c00101f9 0x4160404f8002 0x16e00082c280a3) (w 0xc8202ec0010955 0x4191405f8002 0x196000832e80c3 0xcca034c00105cd))) (q (q (w 0x4186406b8002 0x1d6000833480e7 0xe7a03bc0010715 0x41e2407f8002) (w 0x23600083c8810f 0xf7a048c0010325 0x402240938002 0x26e000840e808b)) (q (w 0x10ba04ec0011395 0x4226409f8002 0x29600083c68147 0x11aa054c0010709) (w 0x424840ab8002 0x2be00084ba815b 0xb32058c00105f1 0x404740b38002))))) (q (q (q (q (w 0x2d600083a4811f 0x149a05bc00101a1 0x401040b98002 0xce00080328043) (w 0x160205dc00105dd 0x407840bd8002 0x30600081ac817f 0x69a061c00105e1)) (q (w 0x412140c58002 0x6000822a818f 0x290a029c0bb00a5 0x2e0c53f40c99a62) (w 0xa0c13e87f08197 0x107432a85ea819b 0x2abc4b282ff18e2 0x63403040cf9532))) (q (q (w 0x17ec0f4406186d2 0x280c0b9851681a3 0x24400a40d594a6 0x13400a40d78156) (w 0x30400b40418082 0x3141064017809a 0xe206cc0bb053a 0x3140f540c18182)) (q (w 0x5402680c081b7 0xdcc3f9404d8156 0xcc7df40c18706 0x14544a980d514a6) (w 0xc5c0ed804081ab 0x35426f406580ca 0x37612281bc81ab 0x1d9c5d782830151)))) (q (q (q (w 0x34a465286f10392 0x297a054c6570c4e 0x75471740df800a 0x76c77340e18186) (w 0x5f45d340e38186 0x3abc22c40e58786 0x217c74a85b11cee 0x227441a88891c56)) (q (w 0x15c45ed8ea10392 0x24ba074c4210b42 0x3b664580eb8066 0x3c47640ef81ca) (w 0xac019890d02d6 0x88c06d40f18ef6 0x3a415583b1173e 0xe4c73386550cbe))) (q (q (w 0xac00582f301e2 0x31c2c6803f121e 0xfe002877b079e 0x14436d83b711e1) (w 0x3634063803f0002 0xac1e785710b1a 0x2f2000c0051606 0x109c01580a309ee)) (q (w 0x25c25283b10d8a 0x458184350016 0x1dc40078902807f 0xfc0ae8cd302e2) (w 0xbcc581802b0016 0x9446c2400f8002 0x3bc00780d4807f 0x1446f400f81ca))))))) (q (q (q (q (q (q (w 0x168401f8e2a812f 0x25c20580050842 0x15c43bd82ab0762 0xfe385802b0016) (w 0x3fec01f8cd32039 0x42c581800b0066 0x394077800f0002 0x1cc801400f81aa)) (q (w 0x47fd80010ef6 0x35407280ef001e 0x3e0448a028003 0x1c4000806f01a9) (w 0x7a019c3c30016 0x35401981730a42 0xf0c00580010d06 0x2c292808a803f))) (q (q (w 0xfe29084608067 0x7200fc0ed003d 0x1a0c39681690a42 0x35400f80330016) (w 0x10f44ce40018002 0x13dc058401d8002 0x1e466989dd013e 0x294400e89f71606)) (q (w 0x2c5258a55001a 0x7e00080d514a6 0x11647fe8c310f29 0x89401d8bab10be) (w 0x1342bb8575113a 0x11843f788810842 0x1dc04985211456 0x27dc560805d0056)))) (q (q (q (w 0x7c3418657003a 0x294c0058a4b0b42 0x3540068a4914aa 0x140008a4d141e) (w 0x259402c82fe803b 0x340858a99155e 0x7e1d180d50002 0x28ac319834b06d9)) (q (w 0x283c0b3852100ce 0x15dc52485a1149a 0x3540068af90aea 0x292c00f888911a2) (w 0x1bc400089f70016 0x19200fc005003a 0x2244ee403380a2 0x44fb8a53003e))) (q (q (w 0xee0008a52803f 0x344a380b50685 0x4528877b0056 0x3b8a00fc01f0076) (w 0x17cc6238e3d09fe 0x1bc45958aaf0092 0x292c32b85a1003a 0x7c5248a530016)) (q (w 0x354000800d0216 0x152c4e1400d800a 0x32940ff802f128e 0x234444488af0dee) (w 0x2934507834b001a 0x7406a81870de2 0x2c52586570b42 0x7c0008a4914a6))))) (q (q (q (q (w 0x6c71e400d800a 0x745958aaf188e 0x29240058a4b0cae 0x1b6c0598051003e) (w 0x4529800d13ba 0x1846cb401b800a 0x6c4688889194a 0x2c525800d13ba)) (q (w 0x7400f862714a6 0x600280011492 0x147406f400d8a26 0x147c000401b8002) (w 0x7e28e8000803b 0x132015c0530001 0x34451403b80d2 0x74497400d8002))) (q (q (w 0x12611789e8803b 0x254a029cfdd0039 0x20c02b405986f6 0x514022405783b6) (w 0x134020801500ea 0xac5014015802e 0x1954014402b80a6 0x189431a8a7303ee)) (q (w 0x39c0a981550e2a 0x1edc0b28b9b120e 0x42c5388e1711a2 0xd453f86f113d2) (w 0x28cc4a9800d0036 0x40298a030a36 0x1402014c02b003a 0x36cc2248cf10cd6)))) (q (q (q (w 0x59448384d9055e 0x254c01a80290ad2 0x1dfc28d80c914ce 0x27a400080531406) (w 0x3427e801d0056 0x14046974029800a 0xabc67f80690cda 0x172c002877f09b2)) (q (w 0x254c5338029073a 0xac27e851b0192 0xd4006801d13d2 0xa600080531406) (w 0x3a015c51b0001 0x14740148001004e 0x15c00a400f8002 0xa602880171e42))) (q (q (w 0x29e201ac0eb1405 0x3e000851d001e 0x21c18980d101ad 0x1b6c05980510016) (w 0x1e9c3e7804e8083 0x154c24a8578808b 0x2cac37b8ce3115e 0x2a46948baf1d02)) (q (w 0x1d9c0e483791822 0x1bc4000858f0cae 0x112027c00f0c4e 0x37403f40238046) (w 0xc402880910012 0x14740244009800a 0x3d4429440458002 0x6c006800f07a2)))))) (q (q (q (q (q (w 0x42c780450196 0x6c02580008037 0x6e00f8fdd003a 0x76000851d0005) (w 0x195c2ad80231791 0x66405b4023801e 0x38f415288e3131a 0x8c13c83e7073a)) (q (w 0x23dc1b483730706 0x189c50180bb14e2 0xd2c2d0800d030e 0x74378800f14be) (w 0x8e00289e90036 0xbd459585c91095 0x11c5c688d111ae 0x16840118ca5007a))) (q (q (w 0x1bc4006800f0cae 0x6c00e8a5f13d2 0x129c2e54023800a 0x172a022c1df01b2) (w 0x11417283e70552 0xda402680ab0176 0x254c0118a67006a 0x12600d8a030176)) (q (w 0x2ac1f3804505c9 0x11605d8953009a 0x195413b80a70b95 0x29c06984a68097) (w 0x12e42648907015a 0x12c39886890ad2 0xeec19e802b1466 0x114034803703b2)))) (q (q (q (w 0x3c52f86270de2 0xae00280bb12a6 0x1a4448384c92021 0x401582790552) (w 0x140078a5f0c4e 0x234446c8aaf116a 0x8c5338049194a 0x297c00e800f12a6)) (q (w 0x1400d8a03006a 0x72011c0010a3a 0x55c37b401d8036 0xae00788d1194a) (w 0xde2a984c31569 0x30406683071949 0x1cbc01b84590fd6 0x33c29b8a2f074e))) (q (q (w 0x1ec71f802b1526 0x1a0c51983490022 0x3c313810b0de2 0x34538804f14ce) (w 0x7447b8a5f0046 0x146c002801b006a 0x428e800112a6 0x4480289e88023)) (q (w 0xa008c0010b1e 0xe00880010112 0x299c071839d0079 0xa47908419002a) (w 0x297c00783cf00b2 0x14400b80030e16 0x5600280110186 0xda44718d8900bd))))) (q (q (q (q (w 0x1bc400880470f12 0x297c00780030c4e 0x38401d401b800a 0x280c1db8f2101c6) (w 0x30c0288017002a 0x25cc65240158022 0x22bc473845916ae 0x226c01785751536)) (q (w 0x10dc00d88971656 0x195c0c385a11ea2 0x29c400680010b1e 0xc31386f1143e) (w 0x6e002800f14be 0x299c3718f210065 0x5c00a8a330036 0x5600880c300a2))) (q (q (w 0x2d5c1bd80091405 0x329437b8369005e 0x61c2d08d290aea 0x42c7865706f2) (w 0x287c5388011001a 0x5452f80030c4e 0x22000c005001e 0x280c01883b500d2)) (q (w 0x299c00a801100a2 0x7c00880890002 0xe0318fe08003 0x1f47fa809500f9) (w 0x360008a808013 0x382a007c0c502b1 0x280c52980bb0026 0x340048085006a)))) (q (q (q (w 0x27dc3378525001b 0x46006851d0012 0x295c00080810019 0x16c00740158002) (w 0x840128039017e 0x3400887650daa 0x2e400c8e82801f 0x2c2d3800f09e2)) (q (w 0x3401087650daa 0xfba007c0050022 0x3c03483bd0522 0x3401080110eca) (w 0x36006851d002a 0x3f4456985211915 0x280c018808c801f 0x565818a328023))) (q (q (w 0x3e00a851b001e 0x9fa00ac0011419 0x294c0058a4b19a6 0xc0b9801793ba) (w 0x10a00cc00d001e 0x4a47d2401b814a 0xf3c0208d0b09fa 0x7600683cb0036)) (q (w 0xf2c00e804114a5 0xf3c00180190036 0xe0068015001e 0xd4292808f1231) (w 0x342a00cc003002a 0x334c4fd401d8142 0x23c00fc00d13a6 0x10d4685801d0016)))))))) (q (q (q (q (w 0x540078019002e 0x10200bc00d0006 0x4400683cb011e 0x5400180170036) (w 0x346698d0a8007 0x24b42928a788023 0x2c53c40178006 0x3c00b801114ca)) (q (w 0x24b2008c00314a2 0x3fec0008a7d013a 0xe0018a510022 0x3f4c00140119382) (w 0x3f6400840178002 0x32453340198006 0x3421a851d13d2 0x19a40168a028037))) (q (q (w 0x5c289801b0016 0x640088003001e 0x14740138a02801f 0x9340018019001e) (w 0x2bc2e540038006 0x1b742c183bf000e 0x28cc4a9876b0036 0x280c54085130bae)) (q (w 0x402a80990012 0xc400985ca800f 0x280c5408953000e 0x400480550132) (w 0x246859000800f 0x1182007c517000e 0x291c31f809b086a 0x2c00186830a2a)))) (q (q (w 0x34002800f000e 0x24565400f8002 0x2c0368919003e 0x3e00780070012) (w 0x27dc007806b0cdd 0x60008009140e 0x6000851d000d 0xc341803f0135)) (w 0x1400380010016 0x15001a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h52 h58 h59 h64 h78 h79 h106 h108 h122 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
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
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3566,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1018,Z4075,Z1018,Z1018⟩,(R u101 (R u65 Z1704 65) 101),Z2688⟩,⟨⟨Z175,Z3763,Z175,Z175⟩,⟨Z1192,(R Z4166 u60 60),Z1192,Z1192⟩,(R u101 Z1934 101),Z2858⟩,⟨⟨Z512,Z3910,Z512,Z512⟩,(R Z1367 u59 59),Z2183,(R u121 Z3138 121)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4003,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1519,(R u79 Z2417 79),Z3311⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3611,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z4098 u60 60),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1773,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z3810,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,Z1221,Z1983,Z2898⟩,⟨⟨(R u79 Z555 79),Z3930,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1423,(R u108 (R u106 Z2263 106) 108),Z3200⟩,⟨⟨Z903,Z4019,Z903,Z903⟩,Z1557,(R u57 Z2490 57),Z3337⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1085 21),Z4129,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R Z1840 u44 44),Z2793⟩,⟨⟨(R Z405 u80 80),Z3837,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u121 Z1265 121),Z2022,(R u121 Z2936 121)⟩,⟨⟨(R (R Z640 u5 5) u15 15),(R Z3948 u78 78),(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1439,(R u101 Z2317 101),Z3242⟩,⟨⟨Z936,Z4038,Z936,Z936⟩,(R u79 Z1591 79),(R Z2593 u122 122),Z3443⟩⟩,⟨⟨⟨Z141,Z3724,Z141,Z141⟩,⟨(R u21 Z1140 21),Z4146,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u101 Z1894 101),Z2824⟩,⟨⟨Z460,Z3881,Z460,Z460⟩,Z1325,Z2064,(R u121 Z3038 121)⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z3985,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,(R u85 Z1488 85),(R u106 Z2367 106),Z3295⟩,⟨⟨Z980,Z4058,Z980,Z980⟩,Z1643,Z2644,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1030,Z4079,Z1030,Z1030⟩,Z1728,Z2693⟩,⟨⟨Z181,Z3775,Z181,Z181⟩,Z1200,(R u101 Z1938 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z521,Z3916,Z521,Z521⟩,Z1373,(R (R Z2194 u44 44) u59 59),Z3155⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4007,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1525,(R u79 Z2427 79),Z3318⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1065 85),Z4104,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1797,Z2765⟩,⟨⟨(R u79 Z335 79),Z3821,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1225,(R u101 Z1988 101),Z2908⟩,⟨⟨Z565,Z3934,Z565,Z565⟩,Z1427,(R u108 Z2267 108),(R Z3209 u122 122)⟩,⟨⟨Z921,Z4024,Z921,Z921⟩,Z1571,Z2541,Z3384⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1105 85),Z4133,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u108 Z1846 108),Z2797⟩,⟨⟨Z429,Z3854,Z429,Z429⟩,(R u121 Z1277 121),Z2030,(R u121 Z2940 121)⟩,⟨⟨(R u79 Z660 79),(R Z3953 u78 78),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1445,Z2333,Z3252⟩,⟨⟨Z945,Z4043,Z945,Z945⟩,Z1597,(R (R Z2615 u52 52) u59 59),Z3471⟩⟩,⟨⟨⟨Z151,Z3739,Z151,Z151⟩,⟨(R u85 Z1158 85),Z4152,(R u85 Z1158 85),(R u85 Z1158 85)⟩,(R u101 Z1901 101),Z2837⟩,⟨⟨Z471,Z3885,Z471,Z471⟩,(R Z1336 u122 122),(R u121 (R u106 Z2093 106) 121),(R u108 Z3097 108)⟩,⟨⟨(R u16 Z790 16),Z3989,(R u16 Z790 16),(R u16 Z790 16)⟩,Z1500,Z2382,Z3299⟩,⟨⟨Z985,(R Z4062 u60 60),Z985,Z985⟩,Z1654,Z2675,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3578,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,Z4086,Z1038,Z1038⟩,(R u106 Z1752 106),Z2698⟩,⟨⟨Z191,Z3782,Z191,Z191⟩,Z1213,Z1957,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z533 u15 15),Z3921,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1388,Z2222,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z895,(R Z4011 u60 60),Z895,Z895⟩,Z1537,(R u16 Z2439 16),Z3322⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4110,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1811,Z2769⟩,⟨⟨(R Z349 u69 69),Z3827,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1230,(R u101 Z1998 101),(R u57 Z2923 57)⟩,⟨⟨Z594,Z3938,Z594,Z594⟩,Z1431,(R u37 Z2278 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z925,Z4030,Z925,Z925⟩,(R u79 Z1582 79),(R (R Z2565 u52 52) u58 58),Z3412⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1109 85),Z4137,(R u85 Z1109 85),(R u85 Z1109 85)⟩,Z1854,Z2803⟩,⟨⟨(R u65 Z441 65),Z3873,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1305,Z2046,(R u121 Z2944 121)⟩,⟨⟨(R u16 Z682 16),(R Z3957 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,(R u21 Z1461 21),Z2345,Z3260⟩,⟨⟨Z959,Z4049,Z959,Z959⟩,Z1608,Z2626,Z3491⟩⟩,⟨⟨⟨Z156,Z3749,Z156,Z156⟩,⟨(R u85 Z1168 85),(R Z4156 u60 60),(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u37 Z1907 37),Z2841⟩,⟨⟨Z488,Z3899,Z488,Z488⟩,(R Z1340 u122 122),(R u108 (R u106 Z2147 106) 108),(R u57 Z3106 57)⟩,⟨⟨(R u16 Z795 16),Z3993,(R u16 Z795 16),(R u16 Z795 16)⟩,Z1507,Z2388,Z3303⟩,⟨⟨Z992,Z4066,Z992,Z992⟩,(R Z1658 u80 80),Z2680,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3602,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1045 21),Z4090,(R u21 Z1045 21),(R u21 Z1045 21)⟩,Z1757,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z289,Z3787,Z289,Z289⟩,Z1217,(R u37 Z1969 37),Z2889⟩,⟨⟨(R u79 Z544 79),Z3925,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1392,(R u108 Z2255 108),Z3186⟩,⟨⟨Z899,Z4015,Z899,Z899⟩,(R Z1550 u78 78),(R u108 Z2467 108),Z3330⟩⟩,⟨⟨⟨Z87,Z3654,Z87,Z87⟩,⟨(R u21 Z1079 21),Z4124,(R u21 Z1079 21),(R u21 Z1079 21)⟩,Z1822,Z2778⟩,⟨⟨(R Z400 u80 80),Z3831,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u57 Z1242 57),Z2011,(R u57 Z2927 57)⟩,⟨⟨(R u108 Z611 108),(R Z3943 u78 78),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1435,Z2299,(R Z3237 u59 59)⟩,⟨⟨Z929,Z4034,Z929,Z929⟩,Z1586,(R Z2588 u122 122),Z3433⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1129,Z4141,Z1129,Z1129⟩,(R u37 (R Z1888 u5 5) 37),Z2813⟩,⟨⟨(R u65 Z449 65),Z3877,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1314 u28 28) u58 58),Z2057,(R u121 Z3028 121)⟩,⟨⟨(R u79 Z761 79),Z3981,(R u79 Z761 79),(R u79 Z761 79)⟩,(R u85 Z1481 85),(R u106 Z2356 106),Z3291⟩,⟨⟨Z969,Z4053,Z969,Z969⟩,Z1636,Z2639,Z3505⟩⟩,⟨⟨⟨Z160,Z3759,Z160,Z160⟩,⟨Z1182,(R Z4162 u60 60),Z1182,Z1182⟩,(R u37 Z1913 37),Z2852⟩,⟨⟨(R u106 Z500 106),Z3905,(R u106 Z500 106),(R u106 Z500 106)⟩,(R (R Z1363 u28 28) u59 59),(R u108 (R u106 Z2158 106) 108),(R u57 Z3118 57)⟩,⟨⟨(R u16 (R Z801 u15 15) 16),Z3999,(R u16 (R Z801 u15 15) 16),(R u16 (R Z801 u15 15) 16)⟩,Z1515,(R Z2406 u15 15),Z3307⟩,⟨⟨(R (R Z1013 u28 28) u52 52),Z4071,(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,(R u37 (R u1 Z1678 1) 37),Z2684,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3568,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1020,(R Z4076 u60 60),Z1020,Z1020⟩,Z1712,Z2690⟩,⟨⟨Z177,Z3764,Z177,Z177⟩,⟨Z1195,Z4167,Z1195,Z1195⟩,(R u101 Z1935 101),Z2859⟩,⟨⟨Z515,Z3911,Z515,Z515⟩,Z1369,Z2188,(R u121 Z3143 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4004,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1520,(R u79 Z2418 79),Z3314⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1060 85),Z4099,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1774,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u79 Z331 79),Z3816,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1222,(R u101 Z1985 101),Z2902⟩,⟨⟨(R u79 Z557 79),Z3931,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1424,(R u108 (R u106 Z2264 106) 108),(R Z3205 u122 122)⟩,⟨⟨Z904,Z4020,Z904,Z904⟩,Z1560,Z2511,Z3339⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3663,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1102,(R Z4130 u60 60),Z1102,Z1102⟩,(R (R Z1842 u44 44) u52 52),Z2794⟩,⟨⟨(R u1 Z408 1),Z3839,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1268 121),Z2023,(R u121 Z2937 121)⟩,⟨⟨(R (R Z642 u5 5) u15 15),(R Z3949 u78 78),(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1440,(R u101 Z2322 101),Z3245⟩,⟨⟨Z941,Z4040,Z941,Z941⟩,Z1592,Z2594,Z3447⟩⟩,⟨⟨⟨Z148,Z3733,Z148,Z148⟩,⟨(R u21 Z1144 21),Z4147,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u101 Z1895 101),Z2829⟩,⟨⟨Z462,Z3882,Z462,Z462⟩,Z1326,(R u57 Z2076 57),(R u121 Z3040 121)⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z3986,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,(R u85 Z1490 85),Z2369,Z3296⟩,⟨⟨Z981,Z4059,Z981,Z981⟩,Z1647,Z2645,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,Z4083,Z1031,Z1031⟩,(R Z1734 u42 42),Z2694⟩,⟨⟨Z184,Z3776,Z184,Z184⟩,Z1201,(R u101 Z1939 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z522,Z3917,Z522,Z522⟩,Z1375,(R (R Z2195 u44 44) u59 59),Z3158⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4008,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1527,(R u79 Z2428 79),Z3319⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1066 85),Z4105,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1801,Z2766⟩,⟨⟨(R u79 Z343 79),Z3823,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1226,(R u101 Z1995 101),Z2909⟩,⟨⟨(R u16 Z566 16),Z3935,(R u16 Z566 16),(R u16 Z566 16)⟩,Z1428,(R u108 Z2268 108),(R Z3210 u122 122)⟩,⟨⟨Z922,Z4025,Z922,Z922⟩,(R Z1574 u15 15),Z2560,Z3401⟩⟩,⟨⟨⟨Z113,Z3670,Z113,Z113⟩,⟨(R u85 Z1106 85),Z4134,(R u85 Z1106 85),(R u85 Z1106 85)⟩,Z1848,Z2798⟩,⟨⟨(R u65 Z434 65),Z3861,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1280 121),Z2031,(R u121 Z2941 121)⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R Z3954 u78 78),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,Z1446,Z2339,Z3257⟩,⟨⟨Z946,Z4046,Z946,Z946⟩,(R u79 Z1598 79),(R (R Z2616 u52 52) u59 59),Z3472⟩⟩,⟨⟨⟨Z153,Z3742,Z153,Z153⟩,⟨(R u85 Z1159 85),Z4153,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u101 (R Z1904 u69 69) 101),Z2838⟩,⟨⟨Z473,Z3886,Z473,Z473⟩,(R Z1337 u122 122),(R u121 (R u106 Z2096 106) 121),(R u108 Z3098 108)⟩,⟨⟨(R u16 Z792 16),Z3990,(R u16 Z792 16),(R u16 Z792 16)⟩,Z1501,Z2383,Z3300⟩,⟨⟨Z988,Z4063,Z988,Z988⟩,(R Z1655 u80 80),Z2676,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3579,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1039,Z4087,Z1039,Z1039⟩,Z1754,Z2699⟩,⟨⟨Z258,Z3783,Z258,Z258⟩,Z1214,Z1958,Z2886⟩,⟨⟨(R u79 Z539 79),Z3922,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1389,(R u108 (R u106 Z2250 106) 108),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z896,(R Z4012 u60 60),Z896,Z896⟩,Z1539,(R u16 Z2450 16),Z3325⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R Z4111 u60 60),Z1076,Z1076⟩,Z1813,Z2770⟩,⟨⟨Z353,Z3828,Z353,Z353⟩,Z1231,(R u101 Z1999 101),(R u57 Z2924 57)⟩,⟨⟨(R u108 Z595 108),Z3939,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1432,(R u37 Z2281 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z926,(R Z4031 u60 60),Z926,Z926⟩,Z1583,(R (R Z2567 u52 52) u58 58),Z3415⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1110 85),(R Z4138 u60 60),(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u37 Z1875 37),Z2804⟩,⟨⟨(R u65 Z443 65),Z3874,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1310 u28 28) u58 58),Z2047,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u16 Z683 16),(R (R Z3958 u60 60) u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,Z1470,Z2349,Z3261⟩,⟨⟨Z962,Z4050,Z962,Z962⟩,(R (R Z1628 u28 28) u64 64),Z2627,Z3495⟩⟩,⟨⟨⟨Z157,Z3752,Z157,Z157⟩,⟨(R u85 Z1170 85),(R Z4157 u60 60),(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u37 Z1908 37),Z2849⟩,⟨⟨(R u106 Z489 106),Z3902,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1341,(R u106 Z2152 106),(R u57 Z3111 57)⟩,⟨⟨(R u16 Z796 16),Z3994,(R u16 Z796 16),(R u16 Z796 16)⟩,Z1510,Z2390,Z3304⟩,⟨⟨Z1001,Z4067,Z1001,Z1001⟩,(R u37 (R u1 Z1666 1) 37),Z2681,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3603,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1049 21),Z4095,(R u21 Z1049 21),(R u21 Z1049 21)⟩,(R u106 Z1758 106),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3789,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1218,(R u37 Z1970 37),Z2892⟩,⟨⟨Z546,Z3926,Z546,Z546⟩,Z1393,(R u108 (R u106 Z2260 106) 108),Z3192⟩,⟨⟨Z900,Z4016,Z900,Z900⟩,(R Z1551 u78 78),(R u108 Z2478 108),Z3331⟩⟩,⟨⟨⟨Z88,Z3656,Z88,Z88⟩,⟨(R u21 Z1080 21),Z4125,(R u21 Z1080 21),(R u21 Z1080 21)⟩,Z1825,Z2790⟩,⟨⟨(R Z401 u80 80),Z3832,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u57 Z1245 57),Z2016,(R u57 Z2928 57)⟩,⟨⟨(R Z612 u80 80),(R Z3944 u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1436,(R u101 Z2304 101),Z3239⟩,⟨⟨Z930,Z4035,Z930,Z930⟩,(R u79 Z1587 79),(R Z2589 u122 122),Z3436⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1130 21),Z4142,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u101 Z1889 101),Z2814⟩,⟨⟨(R u65 Z450 65),Z3878,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1315,Z2058,(R u121 Z3029 121)⟩,⟨⟨(R (R u79 Z771 79) u80 80),Z3982,(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,(R u85 Z1482 85),Z2358,Z3292⟩,⟨⟨Z970,Z4055,Z970,Z970⟩,Z1637,Z2641,Z3506⟩⟩,⟨⟨⟨Z161,Z3760,Z161,Z161⟩,⟨Z1187,Z4163,Z1187,Z1187⟩,Z1931,Z2853⟩,⟨⟨(R u106 Z501 106),Z3906,(R u106 Z501 106),(R u106 Z501 106)⟩,(R (R Z1364 u28 28) u59 59),(R (R u106 Z2168 106) u122 122),(R u57 Z3124 57)⟩,⟨⟨Z830,Z4000,Z830,Z830⟩,Z1516,Z2411,Z3308⟩,⟨⟨(R (R Z1014 u28 28) u52 52),Z4072,(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,(R u101 (R u65 Z1692 65) 101),Z2685,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,Z4077,Z1023,Z1023⟩,Z1724,Z2691⟩,⟨⟨Z178,Z3769,Z178,Z178⟩,Z1197,(R u101 Z1936 101),Z2863⟩,⟨⟨Z516,Z3914,Z516,Z516⟩,Z1370,(R (R Z2191 u44 44) u59 59),(R u121 Z3144 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4005,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1521,(R u79 Z2424 79),Z3315⟩⟩,⟨⟨⟨Z61,Z3614,Z61,Z61⟩,⟨(R u85 Z1061 85),Z4100,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1782,Z2753⟩,⟨⟨Z332,Z3817,Z332,Z332⟩,Z1223,(R u101 Z1986 101),Z2906⟩,⟨⟨Z558,Z3932,Z558,Z558⟩,Z1425,(R u108 (R u106 Z2265 106) 108),(R Z3206 u122 122)⟩,⟨⟨Z906,Z4021,Z906,Z906⟩,Z1562,(R u121 Z2516 121),Z3341⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3665,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u85 Z1103 85),Z4131,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R (R Z1843 u44 44) u52 52),Z2795⟩,⟨⟨(R u1 Z417 1),Z3840,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1271 121),Z2028,(R u121 Z2938 121)⟩,⟨⟨(R u79 Z656 79),(R Z3951 u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1441,Z2329,Z3246⟩,⟨⟨Z943,Z4041,Z943,Z943⟩,(R u79 Z1595 79),Z2607,Z3449⟩⟩,⟨⟨⟨Z149,Z3735,Z149,Z149⟩,⟨(R u85 Z1156 85),Z4150,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u101 Z1896 101),Z2830⟩,⟨⟨Z465,Z3883,Z465,Z465⟩,Z1328,(R u57 Z2080 57),(R u121 Z3041 121)⟩,⟨⟨(R u16 Z788 16),Z3987,(R u16 Z788 16),(R u16 Z788 16)⟩,(R u85 Z1493 85),(R u106 Z2372 106),Z3297⟩,⟨⟨Z982,Z4060,Z982,Z982⟩,Z1650,Z2646,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1036,Z4084,Z1036,Z1036⟩,(R Z1737 u42 42),Z2696⟩,⟨⟨Z185,Z3778,Z185,Z185⟩,Z1203,(R u101 Z1940 101),(R Z2883 u64 64)⟩,⟨⟨Z528,(R Z3918 u78 78),Z528,Z528⟩,Z1378,(R u108 Z2201 108),Z3178⟩,⟨⟨Z883,Z4009,Z883,Z883⟩,Z1530,Z2429,Z3320⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1068 85),Z4107,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1808,Z2767⟩,⟨⟨(R u79 Z344 79),Z3825,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1227,(R u101 Z1996 101),Z2910⟩,⟨⟨(R u16 Z576 16),Z3936,(R u16 Z576 16),(R u16 Z576 16)⟩,Z1429,(R u108 Z2269 108),Z3211⟩,⟨⟨Z923,Z4026,Z923,Z923⟩,(R Z1577 u15 15),(R (R Z2562 u52 52) u58 58),Z3403⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1107 85),Z4135,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u108 Z1849 108),Z2799⟩,⟨⟨(R u65 Z437 65),Z3866,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1282,Z2035,(R u121 Z2942 121)⟩,⟨⟨(R u16 Z672 16),(R Z3955 u78 78),(R u16 Z672 16),(R u16 Z672 16)⟩,Z1447,Z2343,Z3258⟩,⟨⟨Z954,(R Z4047 u60 60),Z954,Z954⟩,(R u79 Z1599 79),(R (R Z2618 u52 52) u59 59),Z3475⟩⟩,⟨⟨⟨Z154,Z3745,Z154,Z154⟩,⟨(R u85 Z1166 85),Z4154,(R u85 Z1166 85),(R u85 Z1166 85)⟩,Z1905,Z2839⟩,⟨⟨Z476,Z3895,Z476,Z476⟩,(R Z1338 u122 122),(R u121 (R u106 Z2100 106) 121),(R Z3100 u122 122)⟩,⟨⟨(R u16 Z793 16),Z3991,(R u16 Z793 16),(R u16 Z793 16)⟩,Z1504,Z2385,Z3301⟩,⟨⟨Z989,Z4064,Z989,Z989⟩,(R Z1656 u80 80),Z2677,Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3591,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1040,Z4088,Z1040,Z1040⟩,(R u106 Z1755 106),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z259,Z3784,Z259,Z259⟩,Z1215,(R u37 Z1960 37),Z2887⟩,⟨⟨Z541,Z3923,Z541,Z541⟩,Z1390,(R u108 (R u106 Z2252 106) 108),(R Z3183 u58 58)⟩,⟨⟨Z897,Z4013,Z897,Z897⟩,Z1541,(R (R Z2456 u44 44) u64 64),Z3327⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3652,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1077 21),Z4112,(R u21 Z1077 21),(R u21 Z1077 21)⟩,Z1818,Z2771⟩,⟨⟨(R u16 Z370 16),Z3829,(R u16 Z370 16),(R u16 Z370 16)⟩,Z1235,(R u101 Z2000 101),(R u57 Z2925 57)⟩,⟨⟨(R u108 Z600 108),(R Z3941 u78 78),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1433,(R u37 Z2284 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z927,Z4032,Z927,Z927⟩,Z1584,Z2580,Z3424⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3694,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1111 85),Z4139,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u37 Z1876 37),Z2806⟩,⟨⟨(R u65 Z446 65),Z3875,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1311 u28 28) u58 58),Z2051,(R u121 Z3026 121)⟩,⟨⟨(R u16 Z684 16),(R Z3959 u78 78),(R u16 Z684 16),(R u16 Z684 16)⟩,(R u85 Z1475 85),(R Z2350 u42 42),Z3262⟩,⟨⟨Z967,Z4051,Z967,Z967⟩,Z1633,Z2630,Z3500⟩⟩,⟨⟨⟨Z158,Z3756,Z158,Z158⟩,⟨(R u85 Z1171 85),Z4158,(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R u37 Z1910 37),Z2850⟩,⟨⟨(R u106 Z495 106),Z3903,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1352,(R u108 (R u106 Z2154 106) 108),(R u57 Z3112 57)⟩,⟨⟨(R u16 Z797 16),Z3997,(R u16 Z797 16),(R u16 Z797 16)⟩,Z1511,Z2394,Z3305⟩,⟨⟨(R (R Z1011 u28 28) u52 52),Z4069,(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,(R u37 (R u1 Z1672 1) 37),Z2682,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3608,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1050 21),Z4096,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1765,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3791,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1219,(R u37 Z1971 37),Z2894⟩,⟨⟨(R u79 Z550 79),Z3927,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1421,(R u108 (R u106 Z2261 106) 108),Z3193⟩,⟨⟨Z901,Z4017,Z901,Z901⟩,Z1553,(R Z2485 u80 80),Z3333⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3658,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1081 21),Z4127,(R u21 Z1081 21),(R u21 Z1081 21)⟩,Z1831,Z2791⟩,⟨⟨(R Z403 u80 80),Z3833,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u57 Z1248 57),Z2017,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z618,(R Z3945 u78 78),Z618,Z618⟩,Z1437,(R u101 Z2310 101),Z3240⟩,⟨⟨Z932,Z4036,Z932,Z932⟩,Z1588,(R Z2591 u122 122),Z3437⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3721,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1131 21),Z4144,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u101 Z1890 101),Z2815⟩,⟨⟨Z455,Z3879,Z455,Z455⟩,Z1317,Z2059,(R u121 Z3036 121)⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z3983,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,(R u85 Z1484 85),(R u106 Z2361 106),Z3293⟩,⟨⟨Z971,Z4056,Z971,Z971⟩,Z1639,Z2642,Z3508⟩⟩,⟨⟨⟨Z172,Z3761,Z172,Z172⟩,⟨Z1189,Z4164,Z1189,Z1189⟩,(R u101 Z1932 101),Z2855⟩,⟨⟨(R u106 Z505 106),Z3908,(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R Z1365 u28 28) u59 59),Z2170,(R u121 Z3132 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4001,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1517,(R u79 Z2412 79),Z3309⟩,⟨⟨(R (R Z1015 u28 28) u52 52),Z4073,(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,(R u101 (R u65 Z1698 65) 101),Z2686,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1028,Z4078,Z1028,Z1028⟩,Z1725,Z2692⟩,⟨⟨Z179,Z3773,Z179,Z179⟩,Z1198,(R u101 Z1937 101),Z2875⟩,⟨⟨Z520,(R Z3915 u60 60),Z520,Z520⟩,Z1372,(R (R Z2193 u44 44) u59 59),(R u121 Z3150 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4006,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1524,(R u79 Z2426 79),Z3317⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1062 85),Z4101,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1785,Z2764⟩,⟨⟨(R u79 Z334 79),Z3820,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1224,(R u101 Z1987 101),Z2907⟩,⟨⟨Z562,Z3933,Z562,Z562⟩,Z1426,(R u108 Z2266 108),(R Z3207 u122 122)⟩,⟨⟨Z920,Z4022,Z920,Z920⟩,Z1566,Z2537,Z3342⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3666,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1104 85),Z4132,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R (R Z1844 u44 44) u52 52),Z2796⟩,⟨⟨(R u1 Z421 1),Z3841,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1274 121),Z2029,(R u121 Z2939 121)⟩,⟨⟨(R u79 Z657 79),(R Z3952 u78 78),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1444,Z2332,Z3251⟩,⟨⟨Z944,Z4042,Z944,Z944⟩,(R u79 Z1596 79),Z2613,Z3470⟩⟩,⟨⟨⟨Z150,Z3737,Z150,Z150⟩,⟨(R u85 Z1157 85),(R Z4151 u60 60),(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u101 Z1898 101),Z2832⟩,⟨⟨Z470,Z3884,Z470,Z470⟩,Z1331,(R u57 Z2083 57),(R u108 Z3095 108)⟩,⟨⟨(R u16 Z789 16),Z3988,(R u16 Z789 16),(R u16 Z789 16)⟩,Z1496,(R Z2379 u78 78),Z3298⟩,⟨⟨Z983,Z4061,Z983,Z983⟩,(R Z1653 u80 80),Z2674,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3577,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1037,Z4085,Z1037,Z1037⟩,Z1750,Z2697⟩,⟨⟨Z189,Z3780,Z189,Z189⟩,Z1206,(R u101 Z1941 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z532,Z3920,Z532,Z532⟩,Z1381,(R u108 Z2205 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z894,Z4010,Z894,Z894⟩,Z1533,Z2435,Z3321⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1069 85),Z4109,(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z1810,Z2768⟩,⟨⟨(R u79 Z346 79),Z3826,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1228,(R u101 Z1997 101),Z2911⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z3937 u60 60),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1430,(R u108 Z2274 108),Z3231⟩,⟨⟨Z924,Z4028,Z924,Z924⟩,Z1580,(R (R Z2563 u52 52) u58 58),Z3408⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1108 85),Z4136,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u108 Z1853 108),Z2802⟩,⟨⟨(R u65 Z440 65),Z3868,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,Z2045,(R u121 Z2943 121)⟩,⟨⟨(R u16 Z674 16),(R Z3956 u78 78),(R u16 Z674 16),(R u16 Z674 16)⟩,(R u21 Z1449 21),Z2344,Z3259⟩,⟨⟨Z956,Z4048,Z956,Z956⟩,Z1606,(R (R Z2619 u52 52) u59 59),Z3488⟩⟩,⟨⟨⟨Z155,Z3746,Z155,Z155⟩,⟨(R u85 Z1167 85),Z4155,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u37 Z1906 37),Z2840⟩,⟨⟨(R Z481 u42 42),(R Z3896 u78 78),(R Z481 u42 42),(R Z481 u42 42)⟩,(R Z1339 u122 122),(R u108 (R u106 Z2145 106) 108),Z3105⟩,⟨⟨(R u16 Z794 16),Z3992,(R u16 Z794 16),(R u16 Z794 16)⟩,Z1506,Z2387,Z3302⟩,⟨⟨Z990,Z4065,Z990,Z990⟩,(R Z1657 u80 80),Z2678,Z3522⟩⟩⟩,⟨⟨⟨⟨Z35,Z3598,Z35,Z35⟩,⟨Z1041,Z4089,Z1041,Z1041⟩,(R u106 Z1756 106),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z286,Z3786,Z286,Z286⟩,Z1216,(R u37 Z1961 37),Z2888⟩,⟨⟨(R u79 Z543 79),Z3924,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1391,(R u108 (R u106 Z2253 106) 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z898,Z4014,Z898,Z898⟩,Z1544,(R u108 Z2466 108),Z3328⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3653,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1078 21),Z4113,(R u21 Z1078 21),(R u21 Z1078 21)⟩,Z1819,Z2776⟩,⟨⟨Z385,Z3830,Z385,Z385⟩,(R u57 Z1239 57),Z2009,(R u57 Z2926 57)⟩,⟨⟨(R u108 Z601 108),(R Z3942 u78 78),(R u108 Z601 108),(R u108 Z601 108)⟩,Z1434,(R u37 Z2291 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z928,Z4033,Z928,Z928⟩,(R u79 Z1585 79),Z2583,Z3432⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1112 85),Z4140,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u37 Z1885 37),Z2811⟩,⟨⟨(R u65 Z447 65),Z3876,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1312 u28 28) u58 58),Z2052,(R u121 Z3027 121)⟩,⟨⟨(R u16 Z687 16),(R Z3960 u78 78),(R u16 Z687 16),(R u16 Z687 16)⟩,(R u85 Z1478 85),(R Z2351 u42 42),Z3263⟩,⟨⟨Z968,Z4052,Z968,Z968⟩,Z1634,Z2636,Z3501⟩⟩,⟨⟨⟨Z159,Z3758,Z159,Z159⟩,⟨Z1180,Z4161,Z1180,Z1180⟩,(R u37 Z1911 37),Z2851⟩,⟨⟨Z499,Z3904,Z499,Z499⟩,Z1358,(R u108 (R u106 Z2156 106) 108),(R u57 Z3117 57)⟩,⟨⟨(R u16 (R Z798 u15 15) 16),Z3998,(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,Z1513,Z2399,Z3306⟩,⟨⟨(R Z1012 u52 52),Z4070,(R Z1012 u52 52),(R Z1012 u52 52)⟩,(R u37 (R u1 Z1677 1) 37),Z2683,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3610,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1053 21),(R Z4097 u60 60),(R u21 Z1053 21),(R u21 Z1053 21)⟩,Z1770,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z319,Z3792,Z319,Z319⟩,Z1220,(R u37 Z1974 37),Z2896⟩,⟨⟨Z554,Z3928,Z554,Z554⟩,Z1422,(R u108 (R u106 Z2262 106) 108),Z3199⟩,⟨⟨Z902,Z4018,Z902,Z902⟩,Z1554,Z2488,Z3335⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3660,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1083 21),Z4128,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R (R Z1839 u44 44) u52 52),Z2792⟩,⟨⟨(R Z404 u80 80),Z3835,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u57 Z1251 57),Z2019,(R u121 Z2935 121)⟩,⟨⟨(R (R Z639 u5 5) u15 15),(R Z3946 u78 78),(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1438,(R u101 Z2311 101),Z3241⟩,⟨⟨Z934,Z4037,Z934,Z934⟩,(R u79 Z1589 79),(R Z2592 u122 122),Z3439⟩⟩,⟨⟨⟨Z139,Z3722,Z139,Z139⟩,⟨(R u21 Z1133 21),(R Z4145 u60 60),(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u101 Z1891 101),Z2823⟩,⟨⟨Z459,Z3880,Z459,Z459⟩,Z1319,Z2060,(R u121 Z3037 121)⟩,⟨⟨(R (R u79 Z773 79) u80 80),Z3984,(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,(R u85 Z1487 85),(R u106 Z2366 106),Z3294⟩,⟨⟨Z972,Z4057,Z972,Z972⟩,Z1641,Z2643,Z3509⟩⟩,⟨⟨⟨Z173,Z3762,Z173,Z173⟩,⟨Z1191,(R Z4165 u60 60),Z1191,Z1191⟩,(R u101 Z1933 101),Z2856⟩,⟨⟨(R Z506 u78 78),Z3909,(R Z506 u78 78),(R Z506 u78 78)⟩,(R (R Z1366 u28 28) u59 59),Z2181,(R u121 Z3137 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4002,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1518,Z2416,Z3310⟩,⟨⟨Z1017,Z4074,Z1017,Z1017⟩,(R u101 (R u65 Z1703 65) 101),Z2687,Z3564⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
