import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2690333 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214362166) (lf 57349) (lf 57349)) (lf 56628540203047) (lf 114362498449544) (lf 2056439)) (node (node (lf 10268778629) (lf 138553766936676) (lf 10268778629) (lf 10268778629)) (lf 7449485359) (lf 1008921229322190992) (lf 3326211)) (node (lf 47830433718291) (lf 34088551759894) (lf 121510733455517) (lf 3178845)) (node (lf 18143888220177) (lf 11732417495893935570990) (lf 61029808365607) (lf 13087506460))) (node (node (node (lf 4630585349) (lf 125357211287616) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 5436448837) (lf 16443416757)) (node (lf 13892722831) (lf 1450033) (lf 6174711890) (lf 3244321)) (node (lf 118209782161559) (lf 16845889723) (lf 53332690001999) (lf 3244399)) (node (lf 12953329817) (lf 106115691323553) (lf 1621357445350457384) (lf 12886237248))) (node (node (node (lf 4764803079) (lf 876611) (lf 4764803079) (lf 4764803079)) (lf 876591) (lf 1695823) (lf 68727664902204)) (node (lf 1237139) (lf 106114751766697) (lf 6376104027) (lf 3309867)) (node (lf 1270046982634954770) (lf 33538661785629) (lf 53332622934096) (lf 123154966773776)) (node (lf 319523) (lf 1630403) (lf 139104127590605) (lf 917539))) (node (node (node (lf 13745036271623) (lf 125358687682646) (lf 13745036271623) (lf 13745036271623)) (lf 4094009381) (lf 16040714383) (lf 8188182622)) (node (lf 14295474329) (lf 12550856883) (lf 68725987057749) (lf 3342661)) (node (lf 103914386186381) (lf 106115557073053) (lf 8634112179769926238370) (lf 116558433779736)) (node (lf 95119098552453) (lf 8412670172895966150788) (lf 62129856946257) (lf 11275206696)))) (node (node (node (node (lf 1106053) (lf 123157516910646) (lf 1106053) (lf 1106053)) (lf 100617059377319) (lf 13960249480) (lf 2056419)) (node (node (lf 11342585993) (lf 138553901154406) (lf 11342585993) (lf 11342585993)) (lf 7449600047) (lf 5704933395) (lf 3326217)) (node (lf 47832446984211) (lf 855784546461073558) (lf 123709890928797) (lf 3342685)) (node (lf 53328528777233) (lf 12953575607) (lf 1108016365720846502) (lf 125354795368476))) (node (node (node (lf 1122437) (lf 12885819456) (lf 1122437) (lf 1122437)) (lf 216195324652584968) (lf 7315497029) (lf 2056315)) (node (lf 927837190414786694) (lf 35737416605737) (lf 1098999269653364932) (lf 3227941)) (node (lf 12282159239) (lf 35738222026805) (lf 6376054863) (lf 3252619)) (node (lf 15101075617) (lf 869299194305052832) (lf 1007723) (lf 14227767331))) (node (node (node (lf 9597689991) (lf 1597552) (lf 9597689991) (lf 9597689991)) (lf 1532077) (lf 6375989319) (lf 141304224768237)) (node (lf 10403111059) (lf 864788446912544936) (lf 14967087323) (lf 3309873)) (node (lf 14698127515) (lf 95507501207548606221221916) (lf 123710025212065) (lf 15771762704)) (node (lf 1368227) (lf 55531042086981) (lf 1067481769849749676) (lf 98967321215016))) (node (node (node (lf 22541666230281) (lf 14362214486) (lf 22541666230281) (lf 22541666230281)) (lf 12685025453) (lf 53331750412305) (lf 141304224555201)) (node (lf 12147990661) (lf 1482805) (lf 68725987057693) (lf 3162443)) (node (lf 10403111055) (lf 139100905971885) (lf 59930162274341) (lf 126454038577176)) (node (lf 125905424130181) (lf 12027736546106338197510) (lf 7583965233) (lf 12080144436)))) (node (node (node (node (lf 1204359) (lf 15772074038) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 1679555) (lf 1859763)) (node (node (lf 112710479126669) (lf 16913358972) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 14430150867) (lf 3277079)) (node (lf 10268893331) (lf 1107989974220062870) (lf 139103053717709) (lf 3309923)) (node (lf 53330676293657) (lf 864796144299327662) (lf 9076870067985174806694) (lf 138548935098396))) (node (node (node (lf 11074117765) (lf 14362001475) (lf 11074117765) (lf 11074117765)) (lf 792726454291169416) (lf 15906513101) (lf 1007707)) (node (lf 6493974569610265067656) (lf 62126769446953) (lf 47834259308566) (lf 3227943)) (node (lf 1253401) (lf 68723570860085) (lf 123710025162959) (lf 85771570872336)) (node (lf 106113677893777) (lf 1153027620231053472) (lf 2056427) (lf 15033720928))) (node (node (node (lf 10134610055) (lf 123159530176596) (lf 10134610055) (lf 10134610055)) (lf 1925295) (lf 14027448519) (lf 9445872513900345131228)) (node (lf 10537345171) (lf 3691421747) (lf 9224371956933029675162) (lf 3211583)) (node (lf 981886983818403986) (lf 106115557187741) (lf 1013431976714698912) (lf 10200834072)) (node (lf 29140078370853) (lf 14295867589) (lf 7584211023) (lf 13087604776))) (node (node (node (lf 9731907719) (lf 15033262176) (lf 9731907719) (lf 9731907719)) (lf 11611185293) (lf 12396716465226540220432) (lf 3162371)) (node (lf 810733705035399300) (lf 4026966052) (lf 68725718491165) (lf 3293515)) (node (lf 14966841495) (lf 1564735) (lf 1062975421309026468) (lf 138548666662936)) (node (lf 6641602578041397330052) (lf 15503909063) (lf 811059) (lf 123157382692916)))) (node (node (node (node (lf 1597587) (lf 13087801408) (lf 1597587) (lf 1597587)) (lf 127005875298439) (lf 1794243) (lf 16980549845)) (node (lf 1216014783430647814) (lf 12819226767) (lf 14430134419) (lf 3277083)) (node (lf 12282175639) (lf 8254890043) (lf 8265136760400524181660) (lf 3195245)) (node (lf 10805813393) (lf 35738289143840) (lf 925797) (lf 12080930868))) (node (node (node (lf 13221798021) (lf 15301640259) (lf 13221798021) (lf 13221798021)) (lf 385069) (lf 15906611405) (lf 1135045110511911098)) (node (lf 7674638256168252833928) (lf 91882494649641645491191824) (lf 1108007568553951382) (lf 3162411)) (node (lf 17593863946248) (lf 68723839311925) (lf 14967038159) (lf 100065222246416)) (node (lf 123708011454617) (lf 581699) (lf 68727060930605) (lf 15436374118))) (node (node (node (lf 13355901063) (lf 15772319828) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 14966972615) (lf 9335178535360133824700)) (node (lf 14295474323) (lf 3691405331) (lf 53332555816989) (lf 3350935)) (node (lf 51131384602653) (lf 139100906021021) (lf 1859683) (lf 100065759117336)) (node (lf 55528894341157) (lf 14295801989) (lf 110620845065368920025317422) (lf 125355600674856))) (node (node (node (lf 84122371432581) (lf 126459138850916) (lf 84122371432581) (lf 84122371432581)) (lf 15906218125) (lf 15101206733) (lf 3252619)) (node (lf 954862087519223940) (lf 34638307680279) (lf 123709890978005) (lf 3162451)) (node (lf 999903581619568782) (lf 4362592311) (lf 1892455) (lf 98966515908636)) (node (lf 30239724216359) (lf 127008023044231) (lf 2056437) (lf 15772057652))))) (node (node (node (node (node (lf 155653) (lf 13087719478) (lf 155653) (lf 155653)) (lf 56628540137479) (lf 114362498449544) (lf 2023651)) (node (node (lf 11342520453) (lf 15435915366) (lf 11342520453) (lf 11342520453)) (lf 4228243495) (lf 1728595) (lf 3350935)) (node (lf 30238247673863) (lf 105015642742935) (lf 139103053766813) (lf 3244381)) (node (lf 35736342732825) (lf 106115691405495) (lf 61029808136231) (lf 116558702215196))) (node (node (node (lf 2483134469) (lf 126456722931776) (lf 2483134469) (lf 2483134469)) (lf 22542605918217) (lf 6241787981) (lf 16577781975)) (node (lf 113811198713999) (lf 35737416622121) (lf 5704925252) (lf 3293473)) (node (lf 12282159251) (lf 12550824091) (lf 6510338135) (lf 3285391)) (node (lf 15100813465) (lf 141300197744817) (lf 893035) (lf 1597475))) (node (node (node (lf 2617434119) (lf 1925187) (lf 2617434119) (lf 2617434119)) (lf 10994736881380318609442) (lf 5436465223) (lf 68727664771132)) (node (lf 1269907) (lf 97318390276241) (lf 6241869907) (lf 3326251)) (node (lf 1270064576834273307) (lf 68723570810925) (lf 53332622934048) (lf 125353990062096)) (node (lf 417827) (lf 1728707) (lf 139104127590573) (lf 1335408))) (node (node (node (lf 22541666164743) (lf 126458199326806) (lf 22541666164743) (lf 22541666164743)) (lf 7315234853) (lf 8781650092566125265038) (lf 8188182590)) (node (lf 12147957893) (lf 12282388627) (lf 53332555767837) (lf 3227975)) (node (lf 14832345229) (lf 139101174472877) (lf 1876069) (lf 117657945423896)) (node (lf 125905692598437) (lf 1630279) (lf 62129856946225) (lf 138549740404776)))) (node (node (node (node (lf 1204357) (lf 125356540198966) (lf 1204357) (lf 1204357)) (lf 96218610196615) (lf 745551) (lf 2056403)) (node (node (lf 11342651529) (lf 917611) (lf 11342651529) (lf 11342651529)) (lf 11879702695) (lf 6107619411) (lf 3293455)) (node (lf 47832446984199) (lf 1107989974220161190) (lf 139103322218701) (lf 3211615)) (node (lf 53330676293661) (lf 12953575599) (lf 1071983720075411622) (lf 126454307012636))) (node (node (node (lf 11074084997) (lf 138551351017536) (lf 11074084997) (lf 11074084997)) (lf 97318121824421) (lf 7315628109) (lf 1024123)) (node (lf 1187857) (lf 35737416605713) (lf 1761367) (lf 3309861)) (node (lf 14429642887) (lf 35738222026781) (lf 12913153249393756520526) (lf 3187075)) (node (lf 88521223381137) (lf 1153027620231151792) (lf 1941739) (lf 14228414548))) (node (node (node (lf 10134560903) (lf 16912449603) (lf 10134560903) (lf 10134560903)) (lf 1925293) (lf 7449731143) (lf 141304224653533)) (node (lf 12013723795) (lf 797232803100295312) (lf 16846151899) (lf 3178813)) (node (lf 12550627475) (lf 95509714830349899919622172) (lf 141302345490641) (lf 9664593936)) (node (lf 1466531) (lf 46734412128261) (lf 1135037413930401964) (lf 100066832859176))) (node (node (node (lf 9740061023700435124228) (lf 138552827412566) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879686285) (lf 62128917192781) (lf 17249042656)) (node (lf 14295474309) (lf 32988906012708) (lf 68725718556749) (lf 3195211)) (node (lf 12819062927) (lf 139100905971869) (lf 486444291670442020) (lf 10201423896)) (node (lf 125906229502117) (lf 14430101703) (lf 508967238280806448) (lf 13087703092)))) (node (node (node (node (lf 1335431) (lf 12214730806) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 1794253) (lf 1728691)) (node (node (lf 112711552868493) (lf 16912449648) (lf 112711552868493) (lf 112711552868493)) (lf 12819226791) (lf 14698586323) (lf 3293463)) (node (lf 100615582834835) (lf 9076653868811560468630) (lf 121510330736797) (lf 3342691)) (node (lf 53330676293649) (lf 1581121) (lf 843877) (lf 11274616867))) (node (node (node (lf 13221601413) (lf 14362894422) (lf 13221601413) (lf 13221601413)) (lf 92919873962120) (lf 14832738501) (lf 1007675)) (node (lf 7674566190327676371080) (lf 62126769446929) (lf 51682885550102) (lf 3260711)) (node (lf 18143619768329) (lf 68723570860061) (lf 15101321431) (lf 9663963152)) (node (lf 123705863938193) (lf 1153027620096835744) (lf 1941613) (lf 15301640227))) (node (node (node (lf 11208351879) (lf 125358553464916) (lf 11208351879) (lf 11208351879)) (lf 1532067) (lf 14966989007) (lf 9445872513900345131196)) (node (lf 12147957907) (lf 3959857203) (lf 1810525) (lf 3277119)) (node (lf 1286173) (lf 139101174472891) (lf 1153045214564941984) (lf 10939990040)) (node (lf 29139809902597) (lf 15369609413) (lf 7584210991) (lf 116559507521576))) (node (node (node (lf 92919001325703) (lf 15772418144) (lf 92919001325703) (lf 92919001325703)) (lf 15906218149) (lf 15101206735) (lf 3187075)) (node (lf 954848893111255172) (lf 16443154597) (lf 105180088500219139439820828) (lf 3342667)) (node (lf 855771900466610318) (lf 35738356244535) (lf 1099004218327990436) (lf 10469269532)) (node (lf 8412490009117514285188) (lf 14430036103) (lf 679987) (lf 125356405981236)))) (node (node (node (node (lf 873787397950718084) (lf 116561118134336) (lf 873787397950718084) (lf 873787397950718084)) (lf 6715398561535624495238) (lf 1925339) (lf 16980549813)) (node (lf 9731956871) (lf 16040583343) (lf 8043744303020015894674) (lf 3293467)) (node (lf 14429659287) (lf 4228341787) (lf 1826911) (lf 3309933)) (node (lf 12953329821) (lf 35738289045536) (lf 7584129065) (lf 12214255651))) (node (node (node (lf 1105927) (lf 15302418532) (lf 1105927) (lf 1105927)) (lf 483373) (lf 14832738445) (lf 2072701)) (node (lf 1204243) (lf 106114751783081) (lf 1108003719927611542) (lf 3195179)) (node (lf 2147688456) (lf 35738221912093) (lf 1008928926708973774) (lf 105562780467216)) (node (lf 123708011454609) (lf 680003) (lf 68726792429645) (lf 1925155))) (node (node (node (lf 13356032135) (lf 14227996756) (lf 13356032135) (lf 13356032135)) (lf 3288703013) (lf 16040714439) (lf 9445872510601273245884)) (node (lf 14295670931) (lf 12282405043) (lf 68725718605909) (lf 3178821)) (node (lf 10805813403) (lf 106115557138605) (lf 6913040483) (lf 105563317338136)) (node (lf 55528894275589) (lf 15369543813) (lf 131407344877774) (lf 126455112319016))) (node (node (node (lf 92918464454789) (lf 15301697636) (lf 92918464454789) (lf 92918464454789)) (lf 1433647) (lf 14027432081) (lf 3260675)) (node (lf 954862087519273092) (lf 34088551858214) (lf 139103322218715) (lf 3227987)) (node (lf 999903581619536014) (lf 4362592303) (lf 7449927751) (lf 100066027552796)) (node (lf 30239321546759) (lf 8486466157489704943750) (lf 2007267) (lf 12080513076))))) (node (node (node (node (node (lf 155655) (lf 116560447045686) (lf 155655) (lf 155655)) (lf 88859811084653856798556166) (lf 13289160840) (lf 2023635)) (node (node (lf 92919001391241) (lf 15772467302) (lf 92919001391241) (lf 92919001391241)) (lf 7449468967) (lf 5839167571) (lf 3178761)) (node (lf 47830433718279) (lf 135802505322663) (lf 123709890928845) (lf 3277149)) (node (lf 53328528777241) (lf 12953575611) (lf 495452590436827174) (lf 117658213859356))) (node (node (node (lf 4630814725) (lf 12885778496) (lf 4630814725) (lf 4630814725)) (lf 2751782949) (lf 7315529805) (lf 16577781943)) (node (lf 11745222791) (lf 35737416622097) (lf 6174711876) (lf 3178789)) (node (lf 14429642899) (lf 9224227824150620029082) (lf 6510338127) (lf 3309935)) (node (lf 12953329809) (lf 106115557105825) (lf 909419) (lf 1335363))) (node (node (node (lf 4764917767) (lf 1925315) (lf 4764917767) (lf 4764917767)) (lf 1433773) (lf 6376005711) (lf 563017030879117372)) (node (lf 1466515) (lf 106114751766673) (lf 6376087635) (lf 3178801)) (node (lf 10537361555) (lf 68723570810909) (lf 53332622835744) (lf 126453501706256)) (node (lf 811043) (lf 1859779) (lf 130307497500845) (lf 16912449571))) (node (node (node (lf 13745036271621) (lf 14362173526) (lf 13745036271621) (lf 13745036271621)) (lf 7315365933) (lf 1712209) (lf 8188051518)) (node (lf 14295441541) (lf 12550824083) (lf 68725987057741) (lf 3293511)) (node (lf 8117414157133615939724) (lf 139101174472861) (lf 7315693637) (lf 123155503644696)) (node (lf 99517145063557) (lf 56630687948871) (lf 7584210993) (lf 100067638165556)))) (node (node (node (node (lf 1335429) (lf 126456051843126) (lf 1335429) (lf 1335429)) (lf 127005338443943) (lf 12175328519692063703106) (lf 2056371)) (node (node (lf 86321394720901) (lf 1925232) (lf 86321394720901) (lf 86321394720901)) (lf 12819243183) (lf 5839151123) (lf 3211543)) (node (lf 10256777027746147745798) (lf 1107989974220161174) (lf 123709890863261) (lf 3318163)) (node (lf 35736342700049) (lf 12819325111) (lf 1108012517094375590) (lf 15771861020))) (node (node (node (lf 13221568645) (lf 14227767363) (lf 13221568645) (lf 13221568645)) (lf 792726454291169416) (lf 14027432133) (lf 8389615707)) (node (lf 2951695233922430500872) (lf 62126769446957) (lf 51682885648454) (lf 3162407)) (node (lf 14429905047) (lf 68723839311931) (lf 123710025195735) (lf 3219847)) (node (lf 106113677893785) (lf 1153027620231151776) (lf 1958123) (lf 14362001443))) (node (node (node (lf 11208302727) (lf 16913031292) (lf 11208302727) (lf 11208302727)) (lf 1433763) (lf 7449862223) (lf 141304224653501)) (node (lf 12013756563) (lf 864788446912544912) (lf 14698569883) (lf 3244349)) (node (lf 14698111123) (lf 95509714816837451367415836) (lf 141302345490593) (lf 138548129792016)) (node (lf 1859747) (lf 55531042021381) (lf 1957999) (lf 105564391079976))) (node (node (node (lf 84122371432583) (lf 125359358771296) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 53331750395921) (lf 17249042624)) (node (lf 14295670941) (lf 4026966066) (lf 51132995575837) (lf 3244363)) (node (lf 14966546575) (lf 139100905906333) (lf 1099008066820260036) (lf 15771828248)) (node (lf 125905692565637) (lf 15503843527) (lf 1007699) (lf 116560312827956)))) (node (node (node (node (lf 1597575) (lf 138550679928886) (lf 1597575) (lf 1597575)) (lf 100617059360903) (lf 1695939) (lf 9224480056518695862450)) (node (lf 918828891648401540) (lf 11745419407) (lf 14295916691) (lf 3326231)) (node (lf 118207768879251) (lf 4228358203) (lf 139103053717661) (lf 3228009)) (node (lf 10625756967207516209168) (lf 35738356260897) (lf 925799) (lf 11275624488))) (node (node (node (lf 1351813) (lf 15033172035) (lf 1351813) (lf 1351813)) (lf 96768366002312) (lf 15906480325) (lf 16980599003)) (node (lf 7674638256168252850316) (lf 91882494649641645491191848) (lf 1108007568553951430) (lf 3309863)) (node (lf 2147688470) (lf 35738221977645) (lf 15101321423) (lf 92368640737296)) (node (lf 123708011454621) (lf 1597507) (lf 68727060930661) (lf 15302156388))) (node (node (node (lf 13355835527) (lf 126458065109076) (lf 13355835527) (lf 13355835527)) (lf 1925307) (lf 16040730831) (lf 9445872513900345000124)) (node (lf 14295441555) (lf 3557187603) (lf 53332555817045) (lf 3309887)) (node (lf 33537319477275) (lf 103916399665309) (lf 1153045214564843680) (lf 92369177608216)) (node (lf 55528894308389) (lf 13758931077) (lf 7449927759) (lf 117659019165736))) (node (node (node (lf 10268778631) (lf 15033303136) (lf 10268778631) (lf 10268778631)) (lf 12684992653) (lf 14027448465) (lf 3195139)) (node (lf 954862087519273106) (lf 1098981675319574692) (lf 105181121531399715726917660) (lf 3178833)) (node (lf 999887088542466190) (lf 4362592315) (lf 9003074083391570215076) (lf 10940022812)) (node (lf 8412526040113556504708) (lf 15503777927) (lf 67076786634802) (lf 126455917625396)))) (node (node (node (node (lf 1089541) (lf 117660629778496) (lf 1089541) (lf 1089541)) (lf 8486285992611741450374) (lf 1053962173398220994) (lf 16443547861)) (node (lf 113809185431687) (lf 16040452239) (lf 1744981) (lf 3326235)) (node (lf 100615582834823) (lf 12819341499) (lf 53332690034775) (lf 3342701)) (node (lf 15100813469) (lf 35738154827808) (lf 827433) (lf 12215148598))) (node (node (node (lf 1543577607) (lf 15435874371) (lf 1543577607) (lf 1543577607)) (lf 876589) (lf 15906480269) (lf 68726792364093)) (node (lf 5570224147) (lf 97318524493969) (lf 1108007568553853078) (lf 3244331)) (node (lf 10805780631) (lf 68723839311917) (lf 1843297) (lf 116557896908816)) (node (lf 1335331) (lf 811075) (lf 68726792429613) (lf 1335403))) (node (node (node (lf 7305658333200028598407) (lf 138552693194836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 16040845519) (lf 8255168575)) (node (lf 10537345157) (lf 12550840499) (lf 68725718605853) (lf 3227973)) (node (lf 10537361549) (lf 106115557138589) (lf 106993846205060452603936802) (lf 10201096216)) (node (lf 88255274378863047984037892) (lf 125908377247941) (lf 131407344681134) (lf 11275165736))) (node (node (node (lf 9731907717) (lf 15772450916) (lf 9731907717) (lf 9731907717)) (lf 3288719399) (lf 123709085556881) (lf 3293443)) (node (lf 1237015) (lf 34088551858198) (lf 123709890977949) (lf 3277139)) (node (lf 999903581216882830) (lf 4228341815) (lf 7449927719) (lf 105563585773596)) (node (lf 56628540153895) (lf 14027382981) (lf 2007251) (lf 138550545711156))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117659958689846) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811120685952352403462) (lf 13960265864) (lf 2023603)) (node (node (lf 10268844169) (lf 15435956326) (lf 10268844169) (lf 10268844169)) (lf 4228243471) (lf 6107603027) (lf 3293449)) (node (lf 47832447000599) (lf 135801968320663) (lf 139103322218709) (lf 3293533)) (node (lf 35736342732817) (lf 106115691372719) (lf 1108016365720846534) (lf 123155772080156))) (node (node (node (lf 9463472261) (lf 15772155968) (lf 9463472261) (lf 9463472261)) (lf 26940786647049) (lf 6241755205) (lf 16577650871)) (node (lf 13892706439) (lf 62126769446959) (lf 14832804037) (lf 3195173)) (node (lf 118209782145171) (lf 1548349) (lf 6376087639) (lf 3342703)) (node (lf 15100813457) (lf 141300197728433) (lf 876643) (lf 1597603))) (node (node (node (lf 4765048839) (lf 917571) (lf 4765048839) (lf 4765048839)) (lf 1417379) (lf 7449747535) (lf 68726725247036)) (node (lf 1728659) (lf 106114751733905) (lf 4501428942933745877018) (lf 3211569)) (node (lf 12550643867) (lf 68723570745373) (lf 53332488618016) (lf 9664552976)) (node (lf 1351843) (lf 1613893) (lf 139104127393965) (lf 16912769148))) (node (node (node (lf 22541666164741) (lf 15772336214) (lf 22541666164741) (lf 22541666164741)) (lf 11879686309) (lf 62128917192783) (lf 7382745150)) (node (lf 14295670937) (lf 6863008549520194945170) (lf 53332555702301) (lf 3342663)) (node (lf 10805797015) (lf 103915996946589) (lf 6778560549) (lf 125354526933016)) (node (lf 125906229469349) (lf 56630687883271) (lf 7584194641) (lf 105565196386356)))) (node (node (node (node (lf 1597573) (lf 12214689846) (lf 1597573) (lf 1597573)) (lf 100616656707719) (lf 1695949) (lf 1859795)) (node (node (lf 95118293082253) (lf 16912449643) (lf 95118293082253) (lf 95118293082253)) (lf 11879702671) (lf 102157552558725185994768402) (lf 3227927)) (node (lf 10256777044238822162438) (lf 1107986125593821334) (lf 139103322218653) (lf 3342687)) (node (lf 53328528744465) (lf 12819292335) (lf 1108016365720617126) (lf 10469900316))) (node (node (node (lf 1155205) (lf 14228676692) (lf 1155205) (lf 1155205)) (lf 96768366002340) (lf 14832771277) (lf 8389615675)) (node (lf 114910844690577) (lf 35737416572945) (lf 51682885648406) (lf 3211559)) (node (lf 118209782145159) (lf 33539064504349) (lf 15101321435) (lf 83572547584016)) (node (lf 123705863938201) (lf 9445602264933595480224) (lf 1925347) (lf 14362632278))) (node (node (node (lf 13355786375) (lf 117661971955796) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 6375989263) (lf 139104127525053)) (node (lf 14161240211) (lf 1466419) (lf 16846119067) (lf 3277117)) (node (lf 14698373275) (lf 106115557187765) (lf 1153045214564942032) (lf 85772107743256)) (node (lf 1351717) (lf 11953940561512599404548) (lf 7584211047) (lf 11274838056))) (node (node (node (lf 92918464454791) (lf 126458870415456) (lf 92918464454791) (lf 92918464454791)) (lf 12684992677) (lf 62128917192721) (lf 17248813248)) (node (lf 14295670917) (lf 3557179428) (lf 68725718556701) (lf 3260747)) (node (lf 14966841499) (lf 7084401006900703232156) (lf 1099008066820260004) (lf 10201464856)) (node (lf 125906229436549) (lf 13893165191) (lf 1007667) (lf 117659824472116)))) (node (node (node (node (lf 1335443) (lf 12885450816) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 1794255) (lf 16980549861)) (node (lf 918828892453707908) (lf 16040452263) (lf 14698602707) (lf 3162395)) (node (lf 10268893319) (lf 4094124083) (lf 139103053652125) (lf 3178861)) (node (lf 10805813401) (lf 35738289143856) (lf 843817) (lf 12080021539))) (node (node (node (lf 1613957) (lf 15033983072) (lf 1613957) (lf 1613957)) (lf 96768365985928) (lf 13758931085) (lf 16980598971)) (node (lf 7674638256168252850312) (lf 91882494582086001678942224) (lf 999917328870719638) (lf 3326247)) (node (lf 1677901832) (lf 35738221977629) (lf 14967070935) (lf 98965710602256)) (node (lf 123705863905425) (lf 565315) (lf 68727060930637) (lf 15435874339))) (node (node (node (lf 11208417415) (lf 14227955796) (lf 11208417415) (lf 11208417415)) (lf 1053944579064430754) (lf 14027448463) (lf 9445872513899808129212)) (node (lf 12147990675) (lf 3959873587) (lf 68725987057755) (lf 3326271)) (node (lf 51131384569883) (lf 139100906021045) (lf 1153045214430625952) (lf 98966247473176)) (node (lf 29140078338053) (lf 15369674949) (lf 7449927727) (lf 123156577386536))) (node (node (node (lf 11342520455) (lf 138553498501216) (lf 11342520455) (lf 11342520455)) (lf 15906349229) (lf 123709085573265) (lf 3227907)) (node (lf 954862087250788484) (lf 1499191) (lf 105181121517887267174711324) (lf 3293521)) (node (lf 999903581619568790) (lf 35738356211759) (lf 1099008066820014244) (lf 92369446043676)) (node (lf 1368103) (lf 127008023109831) (lf 2023669) (lf 12080472116)))) (node (node (node (node (lf 2483101701) (lf 123158187999296) (lf 2483101701) (lf 2483101701)) (lf 8486322024707295297670) (lf 1679437) (lf 16443547829)) (node (lf 11745239183) (lf 8781505959783715618958) (lf 50583239802948) (lf 3178785)) (node (lf 118207768879239) (lf 12819325083) (lf 6510338139) (lf 3211631)) (node (lf 10805780625) (lf 106115691421857) (lf 925737) (lf 12885426211))) (node (node (node (lf 2617319431) (lf 15436636262) (lf 2617319431) (lf 2617319431)) (lf 483375) (lf 8707854109071898083468) (lf 68727664902236)) (node (lf 369322658980085779) (lf 106114751783057) (lf 9076798001593970114710) (lf 3260715)) (node (lf 87971199107208) (lf 68723839311901) (lf 53332690051105) (lf 117657408552976)) (node (lf 303139) (lf 1614019) (lf 110016382146554406048989228) (lf 1925283))) (node (node (node (lf 1122313) (lf 123159664394326) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 14966972559) (lf 7449862207)) (node (lf 12147990681) (lf 12148170899) (lf 53332555767885) (lf 3293509)) (node (lf 12684861595) (lf 139101174472885) (lf 15504023779) (lf 13087473688)) (node (lf 99517413531813) (lf 125908377182341) (lf 7584211053) (lf 15771959336))) (node (node (node (lf 92919001325701) (lf 15301738596) (lf 92919001325701) (lf 92919001325701)) (lf 4228259887) (lf 15101206673) (lf 3318163)) (node (lf 30238247673875) (lf 30239925518358) (lf 139103053766869) (lf 3342675)) (node (lf 1318945) (lf 4228309039) (lf 6912794663) (lf 10469531676)) (node (lf 30239724199943) (lf 13960265924) (lf 2007219) (lf 105565330604086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22561f285210959 0x225e40685951025 0xc2618486070621 0x1992188c2db0619) (w 0x121425748998c56 0x18fc2f6849e9137 0x227e2f68664913b 0x195a21bc4370129)) (q (w 0xbb232bc65b0bf2 0x17ec2bb465b85a2 0x7e417d45718ae2 0x1af40ee824306fe) (w 0x19dc33986790d4a 0x16222bbc0070ce2 0x4d2450c6070c22 0x173c33148a3820e))) (q (q (w 0x229e2f782fc914b 0x22a629a852f0839 0xbf2455c5f3095d 0x121425048ad85a2) (w 0x44408b801a915f 0x12dc30284bc9163 0x12f629883eb096f 0x22ce17182e102a1)) (q (w 0x4fa359c7230d65 0xe2c12b48b58346 0x68409f48b7870a 0x1bae39686ea9173) (w 0x207a45dc4850959 0x22f609f81a31172 0x163245fc3f300b9 0x1ffc1f886230422)))) (q (q (q (w 0x230640e87cd1046 0x12ea461c3f10b19 0x18ac33048c587e2 0x23262f68660918f) (w 0x198a465c3d10951 0x21f412b48cd8c56 0x233e0e381df03ce 0x1992468c3f3096d)) (q (w 0x235631588d386f2 0x5ca46bc59310d9 0x39c3c148d9832e 0xb0412b48db8ef2) (w 0x237e16882ee91bb 0x1a4a470c3790735 0x18643f6467f8cfe 0x39c42d46938c36))) (q (q (w 0x1c3437848e38ff6 0x2396121840d0d82 0x1952473c3f30035 0x1b0a474c61b06be) (w 0x12b2361c2430d06 0x83c18448eb913e 0x1952477c38911db 0x12b2478c36b0c36)) (q (w 0x18dc12b48f387c6 0x1a3e394868e91eb 0x236c06f80e10fd9 0x1014216840691b7) (w 0x1a56341869491ef 0x195247cc26704ad 0xfcc25d48fb8bfa 0x1dbc2cc876691fb))))) (q (q (q (q (w 0x2406171801a91ff 0x240e10886250b1d 0x8da482c2090611 0x1dc2483c2c103be) (w 0x6e43f3490989c2 0xf04473490b8fe2 0x21440dc881a91cf 0x71c0e48232921b)) (q (w 0x244624284a2921f 0x12da489c52d11a1 0x18c433249158a66 0x1814309830e922f) (w 0x246e2f786649233 0x128a48ec63509a1 0x1b04121491f8be6 0x248610982348d83))) (q (q (w 0xc3a491c5950edd 0x84431283f51202 0x24962e686669203 0x22c2493c89f095d) (w 0x22c608d87af1066 0x1e74494c627061d 0x190a495c1c90396 0x24be274892d868a)) (q (w 0x190a498c3790731 0x17c20449338c56 0x18ac320493588ca 0x24e61bc82fa926f) (w 0x12b249dc3d70ae5 0x17cc176493d8a46 0x1034375871e927f 0x1ca433b471f8bb2)))) (q (q (q (w 0x250e00386bd1283 0x15b42b982730b95 0x9b41398236928b 0xda412b49478b96) (w 0x2504376435786ae 0xbaa4a0c40d000e 0x1ca4376494985a2 0x52428184d09297)) (q (w 0x253e2e0856c929b 0x254617286370c29 0x95a4a9c2d105f5 0x10fa1acc35906da) (w 0xc7c1c84955806e 0x1a024abc17b02ea 0xb8430a46818d06 0x25661e3856c8d07))) (q (q (w 0x1f4204495b893e 0xdc4314866492bb 0x2586170825692bf 0x254a4b1c62b0c7d) (w 0x138c250496586f2 0x25a62dc864092cf 0x22da4b5c5e30c81 0x66c1d983b106c2)) (q (w 0x25be237854492db 0x1a4b8c4650a8d 0xeaa33bc6790cee 0x128233cc2930516) (w 0x25d617789738be6 0x25de149828b075d 0x5da4bcc57110fd 0xce4321497b828e)))))) (q (q (q (q (q (w 0x25fe07e813492fb 0xc324c0c4290c7d 0x25860e4821712c2 0x18524c1c2db05e9) (w 0x83412b49858642 0x26260a38164930f 0x260a4a1c9430485 0x17bc176498b83d6)) (q (w 0x25f64be8339131b 0x18fa35ec6bd0485 0x10324c7c4a10bda 0xd3c12b46ed8dda) (w 0xd9c1aa82569323 0xd9e413877d06ab 0x25424c9c5ed0c85 0x33417349518932))) (q (q (w 0xb9e2f788d2819b 0x128a4cac5c30add 0x19c40034997878e 0xe241d446718ce6) (w 0x26661f1893c8ce7 0x150a4cdc4851279 0x6142a1499d89c6 0x268607e84b2933f)) (q (w 0x268e0df81c305dd 0x4e24d2c3c7093d 0x6941d441398206 0x26a6271877a934f) (w 0x15ca4d5c2d105fd 0x23c05a49ad87be 0x1a5e3958696935f 0x18524d8c5230fa9)))) (q (q (q (w 0x1f324d9c49505c6 0x19124dac7ff0422 0x1e405946458c56 0x26de1a282ec80f3) (w 0x1bde38686f708e1 0x19024dcc4910971 0x1c2a4ddc5b90686 0x1e2375c40d0dd6)) (q (w 0xa540544079811a 0x1c2e07e84b0852b 0x15424c8c35b1321 0x10d42b749bd8a66) (w 0x60c1ce49bf8ae6 0x13bc32149c1867e 0xafc4c849c3868a 0x22ba4e2c3b1075a))) (q (q (w 0x99c17a49c789de 0x272613686530c1a 0x19824e5c4ef0941 0x14c425a49cd8b9e) (w 0x125c29684b4939f 0x274e24c84ba93a3 0x95a4eac627024e 0x15d21a8c35106c2)) (q (w 0x7cc17a4361878e 0xc3a124c24905ba 0x17724ebc05900b6 0x175c47249d988b6) (w 0x157c2c449db8baa 0x275c149821c93bb 0x48425d830f061a 0xecc1c3835093bf))))) (q (q (q (q (w 0x11e42ab49e18762 0x22a24f2c50b13c7 0x1552454c7eb0ff2 0x48449549e78a66) (w 0x19024efc9df13d3 0xf8c2c849eb8b6a 0xc3a4f7c5cd13db 0xa409f49f181fa)) (q (w 0x22dc14583b093e7 0x22da4fac35b1322 0x27de1d683b3058a 0xafc14fc09f053d) (w 0xd6c4c889f5116e 0x85c18549f593ee 0x141c28780f293f3 0x2400886690caa))) (q (q (w 0x27f61c1825693f7 0x161a4ffc1470649 0x173c42a4a018b9a 0xa3447c4a0390b6) (w 0x2816027858c91f3 0x281e2fd861105e9 0xa441d84a098ade 0x283621885569417)) (q (w 0x12da340c681000d 0x188c2c64a0f8a5a 0x21fa509c55f1423 0xc3a50ac59f0b3a) (w 0x8641874a17809a 0x286e04f817a9433 0xb6c1888293061d 0x27e631289f88527)))) (q (q (q (w 0x101a50ec6250621 0xabc3a54a1f87ea 0xa2c1844a218562 0x289605084629447) (w 0x289e0d488b70761 0x95a4f4c2f713d1 0x2802514c36306a6 0x288c1d84a0187c6)) (q (w 0x252c36e4a23870e 0x15d24a5c3cf081a 0x10da515c6510c12 0x14c14a40338066) (w 0xa562d8863880a7 0xfea21bc5ad0bb5 0xf142b043fb8782 0x126e1e1849a8ac3))) (q (q (w 0x86a1f0c3bf07c1 0x72410f421b8392 0x8760e4821c843f 0x17222edc5ad0bb9) (w 0x16ac2e545c98b56 0x7ce0e381f28b97 0x7d20f8c1c703e1 0xc8c06641f5838e)) (q (w 0xc8e0e388f8819b 0x16fa2eec5ad13b1 0x70410345bf8b46 0x8160e08204840f) (w 0xf3a247c3bb091d 0xee41f443cf876e 0x17662d285d887d3 0x7722aec5a70ab9))))))) (q (q (q (q (q (q (w 0x4a447741dd837e 0x23be03b89208c73 0x24ea1b3c7a106cd 0x185c4ca48f98c3a) (w 0x1e60d580789243 0x28aa0d5c61d1359 0xda44e4493b8c2e 0x25863128960932b)) (q (w 0x9224a3c5ab128d 0x6944fb424984a6 0x24061e0890084a7 0x27d24d6c5a513b5) (w 0xbdc4ef49c9834a 0x6fe0df857693b3 0x1a2bbc67d000d 0x19ec00346758cea))) (q (q (w 0x19ee35c8242800f 0x90a33ec6bb0485 0x1ba420642438d7e 0x1aee377840c8d73) (w 0x103235fc6f10819 0x1bec247440d8de6 0x1bbe37e848e8dd3 0x123a378c6ff091d)) (q (w 0x1c4c2ae448f8df2 0x1576388855c8de7 0x19ea356c72b0d59 0x1cac35c467b8e56) (w 0x123e395848e8d73 0x1c62353c72d0d4d 0x1cb433a46f98e5a 0x19f6396867c8ceb)))) (q (q (q (w 0x1ac2354c7290d51 0x1ca436e46b18e52 0x1b8e39486e28dbb 0x1ba237dc7290e29) (w 0x1c8c00346e98e52 0x90e3918242800f 0x1a1a35dc7230d75 0x1c3434546878e1a)) (q (w 0x1a6e386869a8d17 0x1b7a351c70d0d45 0x1c3437246df8e1a 0x1bf638687068dcb) (w 0x1afa2bbc70d0aed 0x1b6436b46bf8e1a 0x1a7636c869c8daf 0x1a2235bc6d90d6d))) (q (q (w 0x211400d46898db2 0x105620a801a8db3 0x6a1e1c3c30035 0x1e8c00d43bf877e) (w 0xed61da801a8dff 0x6a1e0c3c10035 0x104400d43c5878a 0x106620c801a8823)) (q (w 0x6a383c7d10035 0x20bc00d470d9076 0x1c4e40c801a8e23 0x6a38ac84d0035) (w 0x20cc00d47199092 0x1ca6401801a8e47 0x6a395c83f0035 0x20dc00d472d8ebe))))) (q (q (q (q (w 0x1e8e3f5801a8ebf 0x107200dc7810035 0x1e9c20e40198032 0x3e007841c8f03) (w 0x1e0200ac0150839 0x1efc36c441d8f7e 0x15860e685608db3 0x1bfa066c1cb0199)) (q (w 0x1e941da46ff837a 0xf160e683c4876b 0x1572379c1c50de5 0x1e54383455d838a) (w 0x1c363da870c8e0f 0x1c4a388c7ab0e21 0x1f1c38a47138f42 0x1c663e187188e2b))) (q (q (w 0x1ca2391c7af0e45 0x1ee439547298f3a 0x1cb63a9872c8e57 0x1e8a3afc7b10ebd) (w 0x1dd400d47818f32 0x1e8e30d89948037 0x27623d3c9610611 0xce43c847d18c4e)) (q (w 0xb4c4a147eb866e 0xbb40e9880385aa 0xf5c204481985e2 0x47408983be905f) (w 0x20de312858c9067 0x9dc32a483b8422 0xa34166483f8b92 0x8cc13381f4859b)))) (q (q (q (w 0x1c1a422c21311de 0x1fd2424c0d501ca 0x1012426c7fb0b9e 0x44c08e88330782) (w 0x1fec2cc87f29287 0x202c2cc881292c3 0x22042cc8892932b 0x214c2cc885a93b3)) (q (w 0x164c2cc888693b7 0x246410783c293bf 0x20fe41f865093eb 0x27f24fbc2110b11) (w 0xecc1d682bf058a 0x28ae1c383b093fb 0x27f64fe8a29057e 0xb74516c03505e9))) (q (q (w 0x1e8c14682570492 0x2502124c3b3075a 0x12924a0c489090e 0x9cc2e44a2f89c6) (w 0x194c32a82f50872 0x12fa518c6010c0e 0x247c1764a338a36 0x195413688f4946b)) (q (w 0x186c12448f58cae 0x9cc0f9424986be 0x195430682f5006a 0xafc12b41f38cae) (w 0x3fc33b4a37858a 0x245e28f89169473 0x28ee233846b0819 0x12ea51ec0d70e21)))))) (q (q (q (q (q (w 0x125c4a64a3f8c16 0x1a424a6c6350a6e 0x1ca2003c10f000e 0x6c43bd46918136) (w 0xb6417e4a418e72 0xc32522c0ff1487 0x189c16d812d0712 0x29260bf897e948f)) (q (w 0x150a525c4d5093d 0x293e26a8a4d8a3e 0xbf221cc4390b91 0x18dc32a4a518be6) (w 0xd3412186ce94a7 0x293626c8a4c869b 0x295639d81990ef9 0x295e06d80ef0769))) (q (q (w 0x232a52cc3ef0801 0x643894a5b8a22 0xbea52ec00f002a 0x7ec17f4a5f8bde) (w 0x5b60b680b483f7 0x2986046807d0171 0x2e2531c4d30941 0x23403e800f08ea)) (q (w 0x26c04780b094cb 0x29a6235854694cf 0x234251cc1031471 0x13842a348d18256) (w 0x16a4320888e94d7 0x18ac4f54a6d8b46 0xd26365834894df 0x23f2538c5a90c7d)))) (q (q (q (w 0xb5c2fa48fd8256 0x29d629c84b694e7 0x258a53bc62f0c85 0xa043314a798b6a) (w 0xedc24f4a7b84fe 0xa043334a7d8776 0x297c53d4a7f84fe 0x1bd213ec27f04fa)) (q (w 0x12d2238c4710d72 0xa7a37ac62307e2 0x168c538429f871e 0x29c612e864694bf) (w 0x4ea53bc32d14ed 0xf244a0406780ce 0x2a0653e84a1094a 0x260a508c3f11421))) (q (q (w 0x1952541c61b06be 0x16943304a858c1a 0x18cc3324a878b52 0x2172545c3751513) (w 0xfc42c34a8d8c42 0x15142238660951f 0xdd41cc4a918a4a 0x2a5610b83129527)) (q (w 0x128209cc0630271 0x543864a97817a 0x29c254cc00f0032 0x12444624a7184be) (w 0x2a761bd839a9537 0x2a3254fc22305fd 0xdc43324a8d8c36 0x2a8e09683129543))))) (q (q (q (q (w 0x199252ec82714b9 0x18cc3314aa58a4a 0x2aa600c83c0954f 0x2aae35f871b0b7d) (w 0x2a4a556c7270bb1 0xaa43604a93865a 0x543914aaf8546 0x2ac64338019001e)) (q (w 0x12ea559c59d10c1 0x2ad631383f3025e 0x239255bc3d10801 0x18dc32c4ab99516) (w 0xb9e17382fc9577 0x101a37ac4910de9 0x11142a14abd87e2 0x13a419f8642957f))) (q (q (w 0x149428f86be9583 0x149428f86ec9587 0x292e2438a4a958b 0x2b1e29b853914b9) (w 0x27244e2829b1321 0x151a4e2c1a504a6 0x13a42a1446d88da 0x72c0e382f49393)) (q (w 0x12fc307858c9593 0x2b3627088149597 0x2b3e07680ef0035 0x1eac42c89c50e79) (w 0xfac1f98aa8938b 0x6400a87189553 0x36c1e04ad1911a 0xf561ea840895a7)))) (q (q (q (w 0x12d256ac3f1096d 0x101256bc3eb0a72 0x2b3a56cc8f707c2 0xde41734acf81b6) (w 0x161c14b821a85cf 0x16bc2b0421b8b1a 0x101c01683fe8ac3 0x2b6e0258400805b)) (q (w 0x2b761f9812f096d 0x176a56fc4990785 0x73c1184ae188aa 0xf3c36f871a95c7) (w 0xf2444e471b8b7e 0x2afc2a34ae58b76 0x2b9e02f8230957f 0xddc574c20105f5))) (q (q (w 0x28e410182fe95d7 0x2bb636086bd0aee 0x2e404d808d0e25 0x9c05a4aef816e) (w 0xaac1ce4af1816e 0x2bd6104830a95e7 0x190257bc3cd0949 0x1c5c2df4af98672)) (q (w 0x2dc013809695f7 0x62c4ce4027816a 0x2bfe239855495fb 0xa640544b018a6a) (w 0x14bc14cc17702ea 0x58c04b4b03882e 0x2dc135802f0876 0x189450c41638166)))))))) (q (q (q (q (q (q (q (w 0x28160268a048877 0x28663ec85990fc1 0x4fa582c0750785 0x1b40cf8b07822e) (w 0x19c436d83ce9613 0x2c2e2e186588db7 0x1c1a586c55f0add 0x1c1a587c0ef01b6)) (q (w 0xc3418580c100ae 0x2c4e2e886609623 0xea258ac4910951 0x2c258bc1a5146e) (w 0xf5c25440b18062 0x2c6e28386569633 0xe720ddc1bb13f9 0x12f24fec33d14e2))) (q (q (w 0x141400a847315b6 0x29c61f984f9094e 0x2b6e26084c50941 0xee458ec1070961) (w 0x166441c4b1f8776 0xedc1dd84a29643 0x2c96315884a9647 0x2ca62a98b278cd2)) (q (w 0x12a2595c37905f9 0x138453e4b2d806e 0x2cbe0c2813494fb 0x20b2598c1910269) (w 0x25ac3314b338946 0x2cd616885f492d7 0x18ac59bc3bd0776 0x2cee14e817a9673)))) (q (q (q (w 0x186459ecb231059 0x2d0653e882c967f 0xef41dd8b290be9 0x20e42cc88469653) (w 0x2d161eb88389687 0x24c619b818b1261 0x20025a3c47f0aa1 0xee449e4b499672)) (q (w 0xc645394b4b8776 0x2a3e3118a8e94e7 0x165441e4b4d8abe 0x12c25a8c847169f) (w 0xed25a9c3bb0772 0xbb25aac019001e 0x2d661688b57866e 0x7c25adc6230975))) (q (q (w 0x188c4624b5d84e6 0x2d7e1b28654918b 0x19625b0c3f10809 0x2d3a5b1c6190a2a) (w 0x157c47c4b4f8c46 0x2d9e1eb857096cb 0x2da625c84590975 0x8da5b5c1910a85)) (q (w 0xabc1cd4b6d8542 0x2dc61f888f696df 0x12e25b9c5331061 0x176a5bac4b500b2) (w 0x4ac25f4b7788ba 0x2dee0ce855296f3 0x23525bec3d70ad9 0x186452d4b7f8a46))))) (q (q (q (q (w 0x25ba5c0c49114b7 0xf441ff4b83831e 0x18dc2678150970b 0x2e1e45b83a8899f) (w 0x23da5a0c0e71681 0x182c47d4b8987e6 0x2e2e5a5883091f7 0x1fa25c6c53911a1)) (q (w 0x61c1cd4b399672 0x2d4a5c8c2b3171f 0x19a42a94b5381fa 0x2d3c5ba4b938372) (w 0x211c591882d0922 0x283432b4b4f9062 0x2e560c18398941b 0x26da5cbc53311a1))) (q (q (w 0x1d45834b9985a2 0x2e6e23c8550960f 0x2e7623c83d30801 0x20b25cfc5cf1199) (w 0x68c2ab4ba181ce 0x12f448980149747 0x210c00a8b549227 0xfcc5ce891296ab)) (q (w 0x2e82489c075023e 0x11e42044b9d9646 0x2e962af85729743 0x29c62488a710951) (w 0x295c5388b1d1061 0xf5c1dd88430772 0x2e743ae8b23105a 0x1542421c8010c3e)))) (q (q (q (w 0x14b448e4a578a6a 0x211c4218b20923b 0x14b42988b549087 0x2e9e1bc839694e3) (w 0x2ca428d84ad16e5 0x142416883bb0772 0x2dce0708b3c9653 0x2cb45a780d90769)) (q (w 0x2c7441884910a66 0xee430c8b730eba 0x200459e85090776 0x212c19c82ec969f) (w 0xb445948817169e 0x2cf442187e91002 0xc9c1764b29833a 0x212c30c8655169f))) (q (q (w 0x2dce31482d10c56 0x2cda5d4cb57102d 0x2c9c5d44b7396e6 0x1dfc59e82d116e6) (w 0x210c3f48b371652 0x141c5924b279002 0x200459e8b37164e 0xf02421c8430fd2)) (q (w 0x182c3284b2596ea 0x10b421884a9164f 0xcf44b44b298c32 0x2cae1688b2a92d3) (w 0x18ac4e14b37820e 0x2dce13389209387 0x15b25bac4991189 0x24d42a34ba98abe)))))) (q (q (q (q (q (w 0x2e345aa49358276 0x3ac2898501076a 0x24d40c2877f01b2 0xf5c24884a909a6) (w 0x2c7c41688310c3a 0x210c41a880114fa 0x124428a84a894fb 0x29f44258b3f07ae)) (q (w 0x2ccc4008b1f1062 0xedc1dd81850efe 0x24d2599c843106a 0xf5c24884a909a6) (w 0x2c7c4188b33167a 0x20d453e884b167e 0x211c59088011086 0x105403a8404926b))) (q (q (w 0x20e41eb80e501aa 0x1d743d283eb0b32 0x13fc5aa8847126a 0x2d2c41a4a7d8a22) (w 0x20c459fc8431667 0x114c2004a7d94fa 0x29f45a4884a9757 0x2d2603a83b494fb)) (q (w 0x1fa449a80e70eb9 0x1fc1da4a7d94fa 0x127c4164bad80e6 0xedc1dd84d314fa) (w 0x2ebe109823294fb 0x1d744218b411069 0x200459c884b126a 0xf5c58a48019096)))) (q (q (q (w 0x200430b8b3d1087 0x29f459f88311686 0x125c29b84b89003 0x10141f88b50926b) (w 0x2c562cb883c94fb 0x1f3c1da8499118a 0x48453e808b00ea 0x125c25c4a7d9002)) (q (w 0x11e45aa8a711673 0x20b2538c8010c4e 0x374072877f145e 0x10142288a71106a) (w 0xedc53e80810812 0xc3a538c8010242 0x2d742b64a7d85c6 0x2cfe2fe860f0ae6))) (q (q (w 0x73c2b9855f1629 0x2c5619b861d05e2 0x2d0641a8a711715 0x29c44188b531169) (w 0x2c543e74a719682 0x3540708bad0efe 0xeec1db84a3105a 0x2e743f44b1594e2)) (q (w 0x3545a44b15962a 0x6e44f984a3105a 0xedc1dd8b15102e 0xed258aca711682) (w 0x2c5402581130102 0x8ca1dac80114e2 0x1d409f4a718422 0x15ca5a0c11d162b))))) (q (q (q (q (w 0xc4a5a1c55f03d2 0xed45904b498c4e 0x8443e743b5908e 0x20042c9859d107a) (w 0x2d4e04588b496a3 0x22c2044b558232 0x141c30c84a896bb 0x2e76108830e9717)) (q (w 0x15425d6c2cf05d9 0x24042c64bb18a36 0xc3c41e87cf0c22 0x20e45a885930b3a) (w 0x20043d283d707b2 0x164c5a24901876a 0x20044808625107a 0xf644194901876a))) (q (q (w 0xed43d288011202 0x1e9609088c4876b 0x2cf2419c08b027d 0x9c40f843b5876a) (w 0x2d160a583249203 0xbfa5a8c0830465 0x643884bb39156 0x2ed642c8015001e)) (q (w 0x2ede06980e30e21 0x12dc25c83f915bd 0x3743884adf8c46 0xa442ed4bb981a2) (w 0x79c16e82f49777 0x237615d88dc977b 0x12c25dfc6250615 0x188c54d4bc1890a)))) (q (q (q (w 0x1a0e31286829537 0x2f0e1be837f11c9 0x7c25e2c4e10a85 0xdac3be40398072) (w 0x2f262af883a978f 0x2aea512c4751449 0x1cb255dc25706b2 0x1db400780150032)) (q (w 0x13ec24b891c9797 0xc7e18f8150892f 0x247623984790029 0x2f3608388ab05f9) (w 0x2b46446800f15a1 0x2b425e7c1190611 0xbb25e8c5130a02 0x187442148039006))) (q (q (w 0x2f4e18f81749087 0x8c25eac62b125d 0x2f5e03d81e10586 0x12c25ecc5051195) (w 0x2f6e08582ff008e 0x1bfa5eec44307d1 0x148c4934bdf85be 0x38c37f492786f2)) (q (w 0x2f8e08e811317c3 0x1bfa5f2c1210975 0x34c18780e3041e 0x1eca5f1c2db17c6) (w 0x2fa60f38be78b26 0x83c0398beb8466 0x1edc06980e30dfe 0x2f825f1cbe30c4a))))))) (q (q (q (q (q (q (w 0x15844c24be181a6 0xbcc0ef81e704ae 0x2f9a179c7bb037a 0x17c09d49858c3e) (w 0x9a43cf82370306 0x95c4c282f51322 0x35c3b982f3071a 0x1d443dd81bd018e)) (q (w 0x1edc188829317c6 0xbce16d830f0422 0x95c13489851459 0x7940148237071a) (w 0x8443db82f30dfe 0xc3c1498311041e 0xbce16d87bb037a 0x1bfa0f2c1e516a1))) (q (q (w 0x30418181e50252 0x1edc2ca87c08607 0xbcc181830b0422 0x12c5f542f385b6) (w 0x30418381e50dfe 0x79617986250f6e 0xc0e291818f0a89 0xbcc3128be90f6d)) (q (w 0x26161c38904860f 0x6f418382f51322 0xbcc2fb82db0f76 0x17c11b430783ca) (w 0x60c1ce813b0542 0x1eec0de83550ee6 0xc1c3cf8be30ea2 0xbcc2fb82f5064e)))) (q (q (q (w 0xa34117430785b6 0xc1c104830917c7 0x18943db8be903ca 0x85c4ee41e585e6) (w 0xc1e2ce87b285e7 0x284a4eec5970f25 0x1b8c3904a1387e2 0x1e4c2cf87c097d3)) (q (w 0x232425741e583ca 0x2fae034813a9193 0x2fb60e181c11271 0x2fbe28585c90ca5) (w 0x95c46e820d045d 0x1e4c3db81e7177a 0x170c3e0859f0b2a 0xd7c30d87bb037a))) (q (q (w 0x2fce0f5892097e3 0x23e25fac1a10759 0x16643d94bf78c1e 0x28260f38a0897f3) (w 0x25ba5fdc4d30a81 0x77c1174bfd8312 0x7945f6879a97ff 0x1ecc5f88a0897db)) (q (w 0x1f042cf85990f26 0x1e7a3d9c61b06be 0x27323d9c7b317da 0x1982504c62b0a46) (w 0x22ba5f8c62b0a46 0xa45ef4c0189c2 0x84c106899105ea 0x1eec0de822f046e))))) (q (q (q (q (w 0x172a5efcbed0f3e 0x15cc5ef83d30582 0x187c2af81e70ade 0x1e7c3d987c117f2) (w 0x28cc33047c197da 0x15c31585f50906 0x16342c3821b0b9a 0x1ecc3e281c50386)) (q (w 0x1f041f881e50c46 0x7142af8306838b 0x1dca0e2c7c10f26 0x39c06f87a9138e) (w 0x41c3a887b30f8a 0x1e6c0e181c105fe 0x7060e287ad03ca 0x2ef20e1c1a1170d))) (q (q (w 0x4ea0e2c61f069e 0x1cc5f041e58302 0x2240f28732860f 0xa437f80d70ee6) (w 0x17c02683070ea2 0x71446e8237045e 0x1e7c3dd81bd03ce 0x7043db89dd17da)) (q (w 0x6f60e087b717ce 0x6f60de89a30f2d 0x70610983f50b19 0x15b2183c3e30e15) (w 0xb84185434f8862 0x1c2e26989a48dff 0x155a399c4df14d1 0x108c27b475188a6)))) (q (q (q (w 0x1e4e2918b6a8ee7 0x2a4422185ed1279 0xbce31282f28f2f 0x23223cdc2e113fd) (w 0x3f430884b313de 0x148c31283090616 0x1ea61f184048f3f 0x28323d6c11516e9)) (q (w 0xed43ae47b38a16 0x15761de855c876b 0xed21dec3bd0de5 0x39c5db46f3963e) (w 0x1ede30e8b188ebb 0x2ef23ddc42f1651 0x13ac57247c18c3e 0x211600488448f8b))) (q (q (w 0x7ca4d1c5f71461 0x19a40dd41f38c36 0x26960cc8aee8377 0x3d607a800b01f5) (w 0x3ee2c586030b1d 0x2b622c5c0771089 0x21e22c7c405006e 0x274a422c5970b3a)) (q (w 0x75446f49d38182 0x12ec49589f493bb 0x2a0a4f7c9d50c4e 0x137c20649f583be) (w 0x4b43ff4a0d89aa 0x28ce1de85f49463 0x1b6a0edc1db05dd 0x10d432b46db837a)))))) (q (q (q (q (q (w 0xc5418b82fa94d3 0x2bbe083813695cb 0x12ba54cc87d1531 0x83c1194b198202) (w 0x2407c4b1f80e6 0x3bc5694b298022 0x42416c82fe95a7 0x13ac4c0849e96d7)) (q (w 0x2e1e2cc888c96eb 0x19623a8c7510aa5 0xe241844bb78a1e 0x2c4e2f68b12977b) (w 0x2bca262c4c50ddd 0x10c08646ef831a 0x12da579c2fd05f6 0x12da5efc05700b6))) (q (q (w 0x2b7a5f0c04b009e 0x5c0058533024a 0x188c1f889d08017 0x18c4293866097cf) (w 0x2fe6453866297db 0x2392601c6e707d1 0x30160de85270a52 0x3a603c2d305d9)) (q (w 0x150a23bc47d08ee 0x26b2604c5450846 0x6f440c49ad837a 0x19c60de86709033) (w 0x250233ac1bd0ce9 0x6f43404941837a 0x19de0de86768d03 0x1b022bbc1bd0aed)))) (q (q (q (w 0x6f436146c1837a 0x1af60de86bc8d87 0x19f233dc1bd0cf5 0x6f4121467d837a) (w 0x2a060de8a808487 0x2ae2003c1bd000d 0x6f44724ab9837a 0x2abe0de8aae91cb)) (q (w 0x28e21a6c1bd0699 0x6f45764a39837a 0x2f0e0de8bc295db 0x8d20dec1bd1005) (w 0x812401c073041e 0x2032605c5770d6a 0x1c12606c80b0b26 0x30463b98c0f8d76))) (q (q (w 0x304e4308b6510c5 0x239260ac5770d81 0x27da155c4710556 0x82412b4c178abe) (w 0x18043068637061e 0x1ac33886849833 0x306e29486668d0b 0x307628e84d50a85)) (q (w 0x1d7a60fc073027d 0x21cc00c800f002a 0x308e340840c9843 0x309628b85031795) (w 0x254a4e4c18b1391 0x8061008c2786fe 0x126431381270971 0x10ce2198a689853))))) (q (q (q (q (w 0x1002534c1d505dd 0xf445968029085e 0x8d4041872c9857 0xac1174c2d91de) (w 0x7244c34c2f846a 0x30c60f68570930f 0x2394466828512a5 0xcc427584db1786)) (q (w 0x93c1b74c338686 0xfe42c64c35848a 0x176261bc6230426 0x18945ce4c398502) (w 0xf640148400973b 0xb4408382fc9877 0x30fe1088590987b 0x1f7c620c59f1119))) (q (q (w 0x1622622c2c71887 0x15c42b6822b0bee 0x311416584a3078e 0x92c5478867090a) (w 0x16bc2d582510b5a 0x305a622cb8710fa 0x18745be4c478c4a 0x21f45bec5af0b56)) (q (w 0x3114624c859170e 0x27de31289f6988b 0xfa2625c3e301f5 0x22e2371c6ed0dc6) (w 0x2232626c11700ea 0x31144428c4f8b2a 0x31462ca8884988b 0x2392629c0c1027d)))) (q (q (q (w 0x41c5d94c558b72 0x316608384b298af 0x2682601c6811805 0x1e324d0c31307c6) (w 0x2c725b1c89116c6 0x41c62dc2ff0be6 0x7dc10883e31022 0x2a3c43385890b0e)) (q (w 0x15b262ec5ad0b5e 0x12ba01cc56f0072 0x4641884c5f8212 0x38c36c4c618c4a) (w 0xb22631c3f501a6 0x92e128824b188a 0x319602c805512ad 0x31940be819902a1))) (q (q (w 0x106c008805900aa 0x319612882550722 0xf02633c3270739 0x308a634c0dd01a2) (w 0x17cc49c4c6b888a 0x148c547886698db 0x31be43985af0b5a 0x94443e88cf0add)) (q (w 0x233e2d785ab04aa 0x27de2d785ad13ed 0x1efc07d8c6518d1 0x6443b6818b0f1a) (w 0xde41cd81930e92 0xa842d689f71022 0x92c622882710e6 0x319648d82fa8e93))))))))) (q (q (q (q (q (q (q (q (w 0x31bc1bc874903ee 0x209c12589f71022 0x3a40a84749988a 0x5dc2c380c30782) (w 0x5fc07e82f50bee 0xe6c1808327059e 0xe441bc8ba71272 0x16b40fb82130456)) (q (w 0x106c12a82510f7e 0xbdc12582a10b5e 0x2c7212acc45104e 0x1db21c8c10714a2) (w 0x219c1bc839118c6 0x162407d862307c6 0x209c2d785ad04aa 0x17dc5db4255988a))) (q (q (w 0x7dc448878d0b12 0x254c1938339066e 0x16ac2d685b1072e 0x311441382a10b5e) (w 0xde43a482550ff2 0x2e2a12acc45104e 0x1244596441b8922 0x20423a4c5070c32)) (q (w 0x956125825513ee 0x23aa3dfc0970165 0x98433e48eb86f2 0xde46324a518d5e) (w 0x16b43128c3e976f 0x16b407d4c3f8b5e 0x318c0fb8bb698c7 0x31144138c3f1022)))) (q (q (q (w 0x2ede12a851b0496 0x27dc43388eb1021 0x146c5db83e307e2 0x3114413824b04aa) (w 0x95608c88b48497 0x92e446824b18a1 0xc9c19b833916c5 0x1962475c5ab0b62)) (q (w 0x185c242856d0e16 0xce4475889110b2 0x16bc2d585b1064e 0x1c2e16d830a8b63) (w 0x224643e861f119d 0x233e19483350d85 0x1b62017c02f02c9 0x46418748eb806a))) (q (q (w 0x2ede07e831296c7 0x6441cd4c3f86e2 0x314606886d8988b 0xbd2631c6a90d79) (w 0x25f2303c5f70c0e 0xde45cf4c6989c2 0x20440fb896498df 0x16bc2d689f70b12)) (q (w 0x31ce26b89ac98e3 0x2f3a63ac1cf05e1 0x28e435e4c7786e2 0x31662918c5898f3) (w 0x26e263dc8910fbd 0x6fa63ec627025a 0xbea63fc10301fe 0x17543304c8185ae))))) (q (q (q (q (w 0x19ec38b45d58a4a 0x2a5e54b80068e2f 0x150c2a284d71475 0x40408286809907) (w 0x321e31589cc990b 0x1654644ca8f1109 0x2442645c5af0b5a 0x13a44cf4c8d878e)) (q (w 0x10401f8c5a933f 0xc6c0a14c5b820e 0x323e33e86ae8637 0x812648c3710731) (w 0xdd43604c8f991e 0x17dc4ac4c9386f6 0x219c42c8c5d1222 0x221443e8c8b16fa))) (q (q (w 0x16bc2d585950b32 0x16ae4468c430eda 0xc023b6c48516e9 0x167c63d485983ee) (w 0xbb24acc88d0b32 0xb442cc887d0b62 0x27dc40889590ff2 0x31043ef8c4f110a)) (q (w 0x23ac11b45b1911a 0x92c04588ef18a6 0x21cc0dc8c4f110a 0x21ce62087df0b56) (w 0x16c4433862318e1 0x31043ef8c4f110a 0x21cc41389590ff2 0x11b6272846c8b63)))) (q (q (q (w 0xd2c365837f0cf5 0x2236232840090e7 0x23ae2d580dd18a1 0x259a4acc19316dd) (w 0x1e325b7cb570be6 0x7a45b786d901a2 0x22443fc808b046e 0x200c442859310fa)) (q (w 0x16c42d5824b13ee 0x2e1c448487d9886 0x310c2d88b6f0ff2 0x224606f85aa910b) (w 0x23ac46f807315c5 0x254c0fb85ab0496 0x1e3444887f906f2 0x310c43e8811110a))) (q (q (w 0x22160e788de90fb 0x1cc40182371022 0x1fe42d5824b11d6 0x1fe662087df1122) (w 0x16c424289670f19 0x1e3643385b18ff2 0x16bc2d685971911 0x1f7c04588b88ff3)) (q (w 0x209c3c685ab0ff2 0x2a3c10f478d90fa 0x4543ef86d9185e 0x219c3fc8121023e) (w 0x9442d6878d0b62 0x31242d5824b0b5e 0x18c08281368497 0x94613086c080c7)))))) (q (q (q (q (q (w 0x231a2d5cc931835 0x14a425685ad8896 0x1aec38284f48b5f 0x16b622485ac8b63) (w 0x1aee26d862d0c85 0x2f1a2dec5bd0c81 0xd407946d986be 0x321450647059506)) (q (w 0xd7c33481f28f1b 0x60418d80be8fbf 0x1a040358a4505b2 0x316c206869d0d12) (w 0x2bbc56d8427079a 0x112425084a31146 0x41c44d8485163a 0x1a2631786408637))) (q (q (w 0x198a2c0c5810be9 0x8436d469d86f2 0x1124010894a8ff3 0x4ea408c4b1026e) (w 0x2b6c40848278042 0x128425184271136 0x160c1804867890a 0x18f4178487d97f2)) (q (w 0x16a457c88249123 0x90c36748eb8b46 0xa241c046cf8696 0xcd40ec82f093ef) (w 0x23d44bb8312941b 0x19a432a83af0c02 0x16f2571c24b0c2e 0x249407d45bd867a)))) (q (q (q (w 0x1576372855c924b 0xeca344c32d0d11 0x1b8a58ec35f0cd2 0x8642c64b6f8896) (w 0x19544af83ac96fb 0x18a4550830c92bf 0x72412b4aa18c02 0xc341878383070e)) (q (w 0x169c2fa4b878496 0x258c4474bc78b52 0x18c42064c418b46 0x199c332844b1887) (w 0x2b8c30b8a849893 0x2b8e1c483ac950b 0x6fa627c37d1511 0x31460ea82d103a2))) (q (q (w 0x199262ec09b00b9 0x1b6a638c633062a 0x31ee25084a3084e 0x240204cc2870131) (w 0xc2a480c5750062 0xbc2644c1cb0392 0x2fa645c1d10682 0x19745194c958212)) (q (w 0x28ce17f82fd03fa 0xf3c64bc6df0d55 0x326e304856c9933 0x7c2521c1091485) (w 0x92c12b4c9d8b86 0x22de12588b684af 0x25b23d3c24b0f4d 0x92c1ac496d8496))))) (q (q (q (q (w 0xd56125835486b3 0x26424a2c24b1289 0x92c1a849918496 0x278612589e086a3) (w 0x94a191c24b0645 0x92c51342538496 0x28a61258a28944f 0x3a1abc24b06ad)) (q (w 0x92c124400f8496 0x23d612588f48493 0x5251bc24b146d 0x92c00c40158496) (w 0x29961258a648033 0x244a554c24b1551 0x92c58b49138496 0x6ee12581ba962f))) (q (q (w 0x247246ec24b11b9 0x92c55d491d8496 0x11de12584769577 0x261a0e1c24b0385) (w 0x92c60c49878496 0x6840d487648497 0x327e00787809833 0x1b02650c1290611)) (q (w 0x19ec1a44ca386ee 0x186c56482488693 0x643944ca586be 0x32a648e8ca7801e) (w 0x3c00c80150e55 0x20a40cd878e9957 0x6940cd8730995b 0xb445ed4a5594aa)))) (q (q (q (w 0x66c0d48786995f 0x6400a8c9e9963 0x32ce1c583b0993f 0x22dc65ac8dd0751) (w 0x3c00c8706996f 0x32ee46e83b09973 0x70e0e181e3046d 0x23d40e2863717dd)) (q (w 0x2c7415d87a311ba 0x23725f7c61b06be 0x32f61d983ad0706 0xd4c51488dd1455) (w 0x2f4c0bd4a2b997a 0xef25e9c117014e 0xcd43604cbf8d86 0xcfc3bb4cc18652))) (q (q (w 0x33160c687309987 0x100a663c20b0465 0x2b42664c47507da 0x68c3c34ccb8142) (w 0x67c3984ccd832e 0xcd4472419f832e 0x33460f38ba4999f 0x4744764cd38c3e)) (q (w 0x34406e875e91db 0x335e083886699ab 0x2d1c39a431b8636 0x187c0f3898299b3) (w 0xe3c1c6825699b7 0x32d60a38cb499bb 0x4ec2a2805f1119 0x82c052805c911b))))))) (q (q (q (q (q (q (w 0x6400a801a814b 0x9bc32b4cdf801e 0x35c074872c99c3 0x18b42634ce38e9e) (w 0x339e045840499cb 0x21b2674c02518f5 0x2e72675c86f1792 0x5465c4ced85c6)) (q (w 0x329a677c9e51973 0xe0c12b4ca7802a 0x33ce16d8b9c99e3 0x33d61bb82a70735) (w 0x33de5ce86111075 0x290c67cc2830409 0x20ec3954cfb96d6 0x33fe1088bbe99fb))) (q (q (w 0x34060bc805102ed 0x340265bc147196d 0x2022680ccb7116e 0x19a45f74d038352) (w 0xc94104825697df 0x1f1a682c8b7177a 0x3282683c1c71506 0x6a45154d09841e)) (q (w 0x237411b4d0b8cd2 0x22da686c1e7038a 0x2fd41d98d0f8582 0xd4c46e8a2697eb) (w 0x19a45fa8a2786c6 0x33c61c38cf09a23 0x2fbe30d8ac917dd 0x344e09181290ebd)))) (q (q (q (w 0x198a67ec3c519f9 0xe3c4824d158ba6 0x2e413881f49a2f 0x305a68cc23114c2) (w 0x305e3128bc90bba 0xe5a688c1a31a21 0x26ec64986630bc6 0x346e31583390c82)) (q (w 0x3466044847f1a31 0x25ee66e897b04ad 0xe5a65ac3511969 0xe3c59d4d1d94f6) (w 0x2cee41d85890bba 0x77268fc38d0645 0x348e1768d2184c2 0x19dc35e837f1891))) (q (q (w 0x31c401282610d02 0x128c17782ed084e 0x312617b880105a2 0x32f44f082bb06a1) (w 0x32f62ee858893c3 0x1772692c3c70805 0x2e7445083090536 0xd2267bc21119ee)) (q (w 0x109c2d84d2784ca 0x34a60f189208b63 0x299a581c14d1605 0x170c12b406f80de) (w 0x34ae490825694cf 0x34aa696c3f50b1d 0xa2c1ab87c1140e 0x22c3e0c233046e))))) (q (q (q (q (w 0x4443864d2b83ce 0x19442188ba29a5f 0x2eec2c34ba3907e 0x198c2e685889a63) (w 0x79c48787c09a67 0x34d614880fa8f83 0x2eba663c077198d 0xf842014d3780ee)) (q (w 0xa445dd8ae1081e 0x84c47783f501f6 0xb0c03743e180ee 0x31562db8c5480df) (w 0x34e63bc83650fcd 0x1a1269dc2850cc5 0x143c5bd4d3d807e 0x34fe0da89e096f7))) (q (q (w 0x327a6a0c4ef0f0d 0x34726a1c4fb0a16 0x173407d4d1d86f6 0x8d41f68bba9a8b) (w 0x7a41ed85709a8f 0x352e0128a349a93 0x35362fb86030ae5 0xf026a7c1e907b6)) (q (w 0xa2c10f49d793ae 0x354611b8233043f 0x354e09181290e29 0x355616083a71a01) (w 0xb041d38cb702c9 0x13ac26d88e49aaf 0xb1c29a80529ab3 0x32d41d4817702e6)))) (q (q (q (w 0xe245de890506a2 0x1c5c2df4cb5836a 0x63c23785468e2f 0x23741d186fe9ab7) (w 0x35761c783128dff 0x308a6afc211182e 0x30521f2c3e707ca 0x177441d43e78406)) (q (w 0x308e1f18d44982b 0x311c60b829b0611 0x942514d458422 0x200a6b0c2ef18f6) (w 0x355a401c8ed0746 0x14ec2098503012a 0x355465b88d908be 0x70c16082c70746))) (q (q (w 0x2560d680dd06ca 0x6b62b9855f1aa1 0xe8e0c982b30735 0xc46cc4df1295) (w 0x35466b084a30942 0x13540a186970d49 0x2fc19a832903ba 0xbbc25080030212)) (q (w 0x259c1688d6105da 0xcd40ee40bf890a 0x23620a1c2ed05de 0xaf412b46978002) (w 0x318e63181dc91b3 0x355625185b10941 0x1e326abc6251abd 0x121425184a1079a)))))) (q (q (q (q (q (w 0x174437e85aa8f1b 0x8d22d5c5b109ea 0xb1c33945b18dfe 0x21ce13088729abf) (w 0x32ea1b9c3731945 0x2fd41b18353116e 0x11840bd4ca38342 0x1fc1ed81ac9977)) (q (w 0x33a417841ad83d2 0x326c3284ce9946a 0x358e30b85c107a6 0x1b3a6b2c01f05e1) (w 0x35a618a8d6784c2 0x35ae0e783c71749 0xeb26b6c8b70759 0x66c4b68d0f9a1e))) (q (q (w 0x343e68783b29adf 0x343a6b8c1a9144e 0x29441024d0f8352 0x31460e98c5094a3) (w 0x17226b9c28d11e9 0x1e8c45b4d7593ca 0x2faa58ecb1d075a 0x41c44d4d77831e)) (q (w 0x237c11181369af3 0x88e08382d105fe 0x155458084fb1951 0x32a668189e50aa6) (w 0x2c026bdc32705e1 0x14bc6534d7d9a06 0x32a64f28d7d1952 0x2d240ccc8b1031)))) (q (q (q (w 0x159c2514d7d84e2 0x2b8e0d08ae29aff 0xeb41d98b7319e1 0x33c450582f296e7) (w 0x157c5b983631452 0x15b464e85729417 0x36062428966993b 0x16c631282110b61)) (q (w 0x15ca64ec6171939 0x16326c1c3db03de 0x167c3b74d8580ae 0x35ba6c4c7551b0f) (w 0x343a6c5c75306ca 0x36043b28a270ea6 0x36243a98d8b0e9e 0x362e2ce886c944f))) (q (q (w 0xebc2fb85fb1a61 0xdc4314817f0caa 0x110c60d86610a8a 0x135437184410896) (w 0x11445784d309be 0x148c49e889b07c6 0x285450c4c1b890a 0x18d427d86549433)) (q (w 0x21d44f28b0115a2 0x34c630b88750372 0x290c1688caf1ac1 0x282c1b887cb1b1b) (w 0x1e543eb81b9075a 0x121460d8d310b3e 0x28642b18a27076a 0x34c62cf878e9417))))) (q (q (q (q (w 0x31d42b94d8f8eee 0xc9c6c8c911078e 0x286430b855f1416 0x364e1708bbe9417) (w 0x282c045890f1945 0x237411a4a0b944e 0x167c4434d95921e 0x328c6ccc7db1b2f)) (q (w 0x289c5058d9b8f72 0x21d42cc886c9417 0x243e045890e944f 0x1f226cec59d0ecd) (w 0x1f226cfc7f30b3a 0x35b26d0c7fb0b3e 0x28640d0855f17e6 0x185c6c48da11592))) (q (q (w 0x36826b6ca0b1432 0x35b65058d6d06be 0x8ba6d1cca30ead 0x79c69488dd130e) (w 0x23fa6d2c55f038a 0x368e6d18da51946 0x368a6d3c90f0ea5 0x282e6b68da71416)) (q (w 0x282e5058d9b0ed1 0x35b667881130f4d 0x366e06e89971939 0x121443a89670f1e) (w 0x1dda6d1c2e90cd2 0x167c3eb89671b36 0x19a424282e91b46 0x36046c74d9b9432)))) (q (q (q (w 0x368e334887501be 0x1f5c6c080df0eed 0x36a42cf8da29b53 0x19a42af8d9b1b42) (w 0x282c6c48d991432 0x3dc05d8d609b37 0x121424e82d117b6 0x30b26d1c757076a)) (q (w 0x33c418586ff0196 0x30b6312821119ee 0x1d625a1c3db1685 0x16646d38c2d1b46) (w 0x2d0c2af8d290ede 0x366c50588ff0c2e 0x366c6d388ff1b4a 0x34406e8718985b))) (q (q (w 0x368c4b3878e9b47 0x31226d1c48510ea 0x24f444d88af0212 0x148c24282d117b6) (w 0x31242d889949893 0x22c6d1859910da 0x45c04a45b18b16 0x12ac6248cd5012b)) (q (w 0x55c64a4cd58cd2 0x12142508d6105da 0x31243c3415785a2 0xb445ed8cd502ae) (w 0x55e2b18669090a 0x22c33484ab0129 0x2f6e30b8b430e52 0x2f6c40183c11791)))))))) (q (q (q (q (q (q (q (w 0x2f6e30b8b4301a2 0x20244018d6d0ebd 0x200c6b6801a992b 0x32546c08bdb0ef6) (w 0x19a40458b4302ae 0x16c42af8d290c2e 0x2543c041578cd2 0x19a404584ab01a2)) (q (w 0x150a2d8c6171686 0x70c16387370312 0x16c43bc87f109c6 0x25843f8808b0a46) (w 0x1c320abc66902ae 0xf8406987190b32 0x261c6ca43e1945a 0x22c48383e105ba))) (q (q (w 0x30b40ab861b1b4a 0x369c50583b5093a 0x37439541579b36 0x3124406880301a2) (w 0x34343fa8d810f16 0x277c437808b10f2 0x1d3a1f0cda70ed2 0x8d404587651b02)) (q (w 0xe9c1a98365130e 0x366c1f0815706c6 0x222a0abca0b0cd2 0x328c3ee43a78b3e) (w 0x55c3b587bd074e 0x21c42918a8687c3 0x55e0ab83e10cd2 0x32721f0c3a70fb9)))) (q (q (q (w 0x134c1e386590c12 0x185c06e84a10946 0x1f846d38ca28b63 0x34438c47bd8ede) (w 0x259c3c78095035a 0x1f0c24284ab05ee 0x25630b866910ea 0x32dc0a58d4f01f1)) (q (w 0x18dc1708d05061a 0xe240e188dd0582 0x34ac04581a10232 0x21fc04580951026) (w 0x1ef43f0876f0f86 0x12742cb85950b26 0x464511409582ae 0xd943c7414b8342))) (q (q (w 0x16542cb87bc835b 0x259c43a41c382ae 0x16540e186690f1e 0x55c242809506ca) (w 0x55e14882f2812b 0x34d20e1ccbd0b19 0xe2450e429192ee 0x33c45df47bd81fa)) (q (w 0x200e16d821113ea 0x5ec0b9852f1165 0x134c325895a9167 0x2c8c16a8c7a8c97) (w 0x13545b78660920f 0x12842f7893d0796 0x2c8c4888d6118f6 0x32ec2c343cb890a))))) (q (q (q (q (w 0x13ec56883ed0a6a 0x6a41c48a850a16 0x365c312887f0abe 0x256e2cb859f0b3a) (w 0x21d24bbc3b91175 0x167c3e1495b92b6 0xe9c1e5895a9417 0x41c08281011026)) (q (w 0x167c2ce889b01fa 0x1fea1d3ca0b0b2e 0x35e4409495b8b3e 0x204c3068aa0945b) (w 0x134c07e810711d2 0x167c24284a11136 0x204a1d3c3a712b6 0x6a45b942238446))) (q (q (w 0x21d4111887f0abe 0x167c2ce8d970a46 0x88e1d38a0b0b2e 0x167c43a8b7b0f1d) (w 0x142c27d8cca950b 0x2a8614788f50596 0x142c1658ae10f7d 0x15c474829101f6)) (q (w 0x1c6426783f50096 0x2a840bc817b0192 0x22dc1d78a8502a6 0x157c5f981a91b06) (w 0x165c1108d9710fe 0x88c4ad861b0a36 0x282c1d3852310ea 0x2e92064c59d0b3e)))) (q (q (q (w 0x41440c42238c2e 0x9ec110889b07c2 0xa462cf87fb12ee 0x6a401c864f0aa5) (w 0x21fc43a86170abe 0x148c1af83631b32 0x28a40d682910a36 0x282c064832706be)) (q (w 0x8842ce859f0b2e 0x1f846b7878e8193 0x28b20d6c48512ce 0x3243f088751a16) (w 0x340a0d6c0c9035a 0x343c43a4291820e 0x1f0c0d643a78fc2 0x40400e86da835b))) (q (q (w 0x226c64e8427020a 0x157c48883c70942 0x12143e787d91b32 0x225c4078c1a899f) (w 0x20660bf81348f7f 0x23a648888270db5 0x2064542c1050202 0x28ac0bf854309be)) (q (w 0x16646bc89770f7e 0xa444af47bf8b2a 0x185c250889b09a6 0x20666bc8485132a) (w 0x121447484ed0941 0x4140808cb109db 0x2064515817f026a 0x165426789770f7e)))))) (q (q (q (q (q (w 0x33c458847bf8b32 0x189416d8d8317e6 0x1f646cc87cb0abe 0x36944ca48198c36) (w 0x200c43c4aa1912e 0x1efc40c8aa119b6 0x1efe6bc85990b2a 0x1ee43da8c170f39)) (q (w 0x35e43df824d0f2a 0x3240d685950b32 0x237c690865a835b 0x237c2b389108f7f) (w 0x148c06483a69623 0x2cd43fb43a7835a 0x1bcc18d85a90b4e 0x298c47a4b6f890a))) (q (q (w 0x6a41c483af02ae 0x36643eb87cb0c2e 0x343c40441578fb2 0x298e685886c8fb3) (w 0x4d4082810109d9 0x5fc6588911076e 0x2dbc0ab87d91456 0x6b429180c9090a)) (q (w 0x55e1d385990b2a 0x21ea276c7dd10cd 0x13b418d88831b4a 0x298a276c1070de6) (w 0x13b440c8aa119b6 0xe9c2ca859902ae 0x3260d685230192 0x18940abc3891911)))) (q (q (q (w 0x164c58887b90f3a 0x185c6468572835b 0x71c3cc81ad0f6a 0x186c56441ad839a) (w 0x32604a80c9035a 0xd9424e813101e9 0x32604a80c906be 0x226c03181010795)) (q (w 0x368444588750a46 0x8842ce859f0b2e 0x165429184ce874f 0x28643f087d70ac6) (w 0x8443cf44cf874e 0x21d45b788130712 0xc2a276c59913be 0xe1c1fa83c105c6))) (q (q (w 0x305c5e486250422 0x165430b87f51686 0xf2c67588088f3f 0x35842f786610af6) (w 0x2a1c082810107c6 0x2c8c242889b095a 0x3f467b886e8797 0x21d443888110b2a)) (q (w 0xf2c29185271012 0x2c8c48884a1084e 0x1e7c3fd43cb890a 0x133c1e589610fca) (w 0x13b40d683a716de 0x19a404a83a7099e 0x1ef440941ad8192 0x221c2918d7910ce))))) (q (q (q (q (w 0x165c423888b10ea 0x28b21d3c59d0b3e 0x1f0c43a88030a46 0x158c2cc89df1432) (w 0x6b40648669012a 0x148c438831a8797 0x2062267cd790de6 0x13b63ca87e10b2a)) (q (w 0x1bce43f859510f1 0x2b245508cdb1006 0xe9c1e584cf09da 0x19a404a81ad0c36) (w 0x2560d6835f0192 0x237a064c59f1051 0x185c0d6c9111ad6 0x16642ca88211046))) (q (q (w 0xe9e04a87e71052 0x311a1e5c0951051 0x208c1088bc91a8e 0xf2c2cc85951042) (w 0x1d6c04583a70ffe 0xe9e04a80c90f9a 0xa6c43382e3176d 0x2d0c31283f50782)) (q (w 0x26d45e48c47182e 0x2dbc41186170ffe 0x20a42cc85951042 0x1e844128817074e) (w 0xe9e04a80c90f9a 0x33421e5c3d3129d 0x1f344108823132e 0x20a42cf85990b2a)))) (q (q (q (w 0x25424283a70c36 0x1824694824a812b 0xe9e07e8bc08497 0x95a267c0771a59) (w 0x60c3c3479b8f36 0x1ef60fb8c228f3f 0x199433083751359 0x204623a80b28fb3)) (q (w 0x1e9a40cc4670a89 0x11a42a2494f99ba 0x52453280f688d3 0x9b413c81650186) (w 0x299a13cc1990b8e 0x33743cd45c78c6e 0x128a3cdc6590b86 0x1a5e6a884a10d2e))) (q (q (w 0x28b62e085170ca1 0xbaa531c52f15a1 0x27944544a6598a2 0x299e5808d430aa6) (w 0x195a550c431107d 0x171e1ac86550b8e 0x3572550caa10ca1 0x33844904ac9842e)) (q (w 0xa9c6604b6f8b86 0x2dee28785c696e7 0x145c23d8091087d 0x2aea5dbc5c107a6) (w 0x2a563128cdd152a 0x9c40b2814501ed 0x2aee1b6892103da 0x126a564c6251591))))))) (q (q (q (q (q (q (w 0xc94067c0cf099a 0x2ee224dc2e10d06 0x22466444cd81c2 0x6de0db8b468d07) (w 0x28b25dcc61f1b05 0xeec4a04a2d8c2e 0x1b6e1db86da9283 0x300a565c6231595)) (q (w 0xee43fc4bdb8772 0x2c0e0088b028ff3 0x2dea2e3c6170b8d 0xbdc4f74b7b8c2e) (w 0x252e1db894a93df 0x2f4a371c3b90dc5 0x6845fa4bd38022 0x300e2d18c5497eb))) (q (q (w 0x32da1dcc3b907c9 0x1467d43e58336 0x306e0098d00800b 0x1e6a616c1b31a31) (w 0x1043fc479b8c2e 0x2fbe1af8bee8ff3 0x2f4a037c19900dd 0x19a46b84bd3882e)) (q (w 0x306e0cd8c1a9893 0x7ca3cdc3590f35 0x101a0f9c36b0a1e 0x149c6aa4c5588fe) (w 0x32260d18b0098f7 0x12025a8c1e916a1 0x2c046774c959612 0x18d427d8ba29947)))) (q (q (q (w 0x328e0d18ca2996f 0x2cee10886251675 0x32ee300860d0625 0x176a664c6090cb1) (w 0x29420380fb08ae 0x2961fa821300ba 0x134c1e38c9b0cb1 0x95c31b849a88af)) (q (w 0x2fcc24dc35719ba 0xb6c30d855f1592 0x337450d897a9937 0x286e5f485d892f7) (w 0x2fa623c8473001d 0x4d2128c57704a1 0x6443a74ccb8306 0x1342014cd18316))) (q (q (w 0x338602f840299ab 0x1b0a408c0a11021 0x1282675c2ad054e 0x115e242891108ae) (w 0x33be3eb859710dd 0x1ddc67dc59d0f11 0x34162cb878a9a03 0x343e2ca85970fc1)) (q (w 0x1f5c68cc59f10e9 0x282e50587949a43 0x198433383951319 0x110c2258545131b) (w 0x34b62428523127a 0x22bc26f84d50dc5 0x34b424284af008a 0x22be2428523127a))))) (q (q (q (q (w 0x24f463287bd0ccd 0x17bc34b4c658a46 0x34b42bd8bed0cc2 0x1a5e2428523127a) (w 0x22be2918a87115d 0x204a696c3371b21 0x350e3e58d358b3e 0x351e27d852f0aa5)) (q (w 0x351c651859f15a1 0x36642af83cb1912 0x68c50c86171a1e 0x192e30b864a9947) (w 0x28863a58a21171d 0x28840db853514c5 0x11cc52b41b78b3e 0x14bc5c88cd89443))) (q (q (w 0x6dc3f08a211972 0x37c6c78ca30c96 0x167440541b78346 0x295e1bc8c648c97) (w 0xc325c8c4210db5 0x1e9a66cc6030c22 0x163414d83e3074e 0x157c312821705e6)) (q (w 0x30f46518d8885e7 0x2dbc1798d4306f2 0x34842878a0b16f6 0x157c6968d8f115e) (w 0x185c6d08d0f1b32 0x1e6a1d3c0951432 0x282c2e1864905e6 0x363c4578d210a1e)))) (q (q (q (w 0xe9c30b8da11a5a 0x343c6cc8a190abe 0x16c455d43a7812a 0xe9c2b7803904de) (w 0x143c242849d033a 0x34b46c788af1a42 0x36846878d990abe 0xe604a8a190c2e)) (q (w 0x350c1d3c3791b19 0x12146d08b230072 0xe650c8563012a 0x326a2d8c3f50781) (w 0x295c2578d4301fa 0x121424e84ab0a46 0x28646878d991416 0x126a324c0950072))) (q (q (w 0x282c24e84ab05e6 0x157c01c8bf30c2e 0x126e50c8d0f1b32 0xde466b81b71b11) (w 0x348424d88011a86 0x157c1e580390c92 0xf842b186171b32 0x2542428a191a1e)) (q (w 0x6de1f18bc08073 0x199a24dc8d710dd 0x18442e6831306e2 0xf8c07e858d01f6) (w 0x148c312893d095e 0x1f9452b87f08c93 0x4041938ce88f37 0x12144338457020a)))))) (q (q (q (q (q (w 0x115e59186170ac6 0x192246bc57b0959 0x2aee01c8211090a 0x1e325b7c18d0269) (w 0x2a1c2a287f90886 0x40426f813b127a 0x64448881350a86 0x110e2918977090a)) (q (w 0x186c1ab8a5304ad 0xc6c2d28bf88f1b 0x110c04a497786f2 0x277c3794a5391fe) (w 0x18242fd86548de7 0x326e293891a96f7 0xcd419b83950b56 0x40467488e91ac2))) (q (q (w 0x21fc651c867020a 0x128421383b710f6 0x13d266bc4850946 0xc4c38483711936) (w 0x326e16780fd190a 0x2f04020852917b5 0xcdc64d8137095e 0xf3417782f105aa)) (q (w 0x15e431d8cd70ace 0x1bcc108862514a6 0x128421383b70072 0x121404a88ff0946) (w 0xa6c5708ce094a7 0x2f041f180fb026e 0xb6c6798bbf01fa 0x128c1e38a5312c2)))) (q (q (q (w 0x23fc01c84850422 0x41c4bb4a538de6 0x8845298801132a 0x25de04a88ff0072) (w 0x8d4133803503e9 0x1bcc108808b14e2 0x33f2529c03912ee 0x38c089811d0782)) (q (w 0xe44878a5319e6 0x243e4bb86f30af2 0x12145888caf017d 0x1e242cc878e817f) (w 0x1bcc2428a5694a7 0x243e04a890f132a 0x1ea2588c0fd16a5 0x2d4e4888bc1078e))) (q (q (w 0x22c4878a271622 0x2f02487c03912ee 0x16643da47a98f52 0xa6c60b47b58f86) (w 0x1654445869692ef 0x6445424697915e 0xedc441876910ce 0x244424284a1084e)) (q (w 0x252c0c88826950b 0x165444a888b0ede 0x158c55d84d5150a 0x12142508427121e) (w 0xc4a413c0951222 0x189410882cf19ba 0x21bc2e180fd1ac2 0x115c43381050202))))) (q (q (q (q (w 0x1ec443887650b2a 0xedc41387f110ea 0x158c01c84851222 0x158c34b4457921e) (w 0x25409883b5121e 0x1fec2ca87f48d2f 0x115c55d8697104f 0x34a41798c1688af)) (q (w 0xbce01c890f0abe 0x21bc34bc59510e9 0x115e1798457112b 0x22be2bc88af0129) (w 0x25422b84850f35 0x22bc0d688088f37 0x115c48786170f36 0x225c05f88948f37))) (q (q (w 0x115c400879b104e 0x2fe01c8221012a 0xe5448d852918f5 0x35844748ce90306) (w 0x18ec43381050202 0x2c8c29e890f0ac6 0x244424284a1084e 0x1dba22bc88b012a)) (q (w 0x2fc01c845716aa 0x328a22bc2f3104e 0x14f448785630c76 0x121425084271646) (w 0x165444180951222 0x20cc0d78b288f37 0x2d4c23980fd07f6 0x1da40458409080a)))) (q (q (q (w 0xf1c22b85950f36 0xe424e84ab1222 0xbce1798827017e 0x11464986e507d1) (w 0x149c44d84ad1236 0xbbc19a85ab0816 0x109c5d281cf05e2 0x12841e38813101e)) (q (w 0x121431d8911035a 0x15e440080bf0a7a 0x157c30b82f31a5a 0x2c0a0d6c095121e) (w 0x11fc3c080190346 0x10241fa83ed01fa 0x1d5c0458ce716a6 0x884488831b078e))) (q (q (w 0x1f941e58b430fee 0x185c01c855f035a 0xbcc40080bf121e 0x225c24283a6817f) (w 0x243c2b180bf104e 0x25604a82f31002 0x25405fcc8d19a5 0xc2a0d6c039121e)) (q (w 0x193c3c6820917c6 0x15c46a681cd0c9a 0xb6c0f386170ae6 0x1dba179ccdb06d2) (w 0x265c17943a78116 0x2544878039090a 0xc6c695876e88af 0x243c01c82211116)))))))))) (q (q (q (q (q (q (w 0x34ac3b445ab812a 0x16ac2ca88830636 0x24441e38573039a 0x88422b8801112e) (w 0x243c04a81e70c2e 0x1b8a01cc1ad0072 0x40409a40958896 0x115e0828134835b)) (q (w 0x1afc5ee84c30959 0x41425745ab8dca 0x193e35f85ab0986 0x32723cdc635107d) (w 0x157c1eb88f9006a 0x13fc2888cb890cf 0x23a60388c5c915f 0x243e10c83f50252))) (q (q (w 0x23d23d3ccf10f4d 0x28ea47ac3af057e 0x24f41dd848b0d02 0x2a1c2a2846717b6) (w 0x7241874a858a46 0x219c50c4abb8396 0x2c463cb85449607 0x139c3408523081a)) (q (w 0x1e3c423888b09b2 0x27de4fb866096a7 0xe45aac59f10b5 0x8641fa88e897bb) (w 0x2f8e167831291d3 0x5da5eecb0317b9 0x2c0c3e94c7b8a36 0x7c1284b038072)))) (q (q (q (w 0x2f745814251862a 0x33c410b8be29607 0xc9c1b18a2905da 0x2dcc1cd4bdd8c4a) (w 0x214a5b9cc930732 0x25545da4be38b3a 0x51413c80a101ee 0x23c0b280b30292)) (q (w 0x2aec4a7427986da 0x2840bd494f8c4a 0x2ed264dc53512ab 0x3c2651c4fb0a16) (w 0x18d424989b3165a 0x19a45334cd38c32 0x11240208bda94cf 0x17cc16a88ab0962))) (q (q (w 0xeca66bc32705da 0x8c21d9c3ad1ae6 0xa3412b4ce19776 0x20ec56485dc851b) (w 0x19545bd860d0b12 0x1622696c2110c4a 0x9cc1174d5195c2 0x18341d08cf10ca6)) (q (w 0x28ac1088b9d0612 0x2a441bd8cce8743 0x17b4245889f05da 0x19245458c090be6) (w 0x206c0c88ccf8a46 0x20b442b87ed10a2 0x1e4c3c34d558072 0xe626aec4d30a2a))))) (q (q (q (q (w 0x30fe0c18ccb187e 0xe7409d82a115cd 0x207c49f864895cf 0xe543314d6b8fce) (w 0xa6c65d80fd026a 0x162441d85cd0bba 0x357432a8b7b0c52 0x355419b82110c4a)) (q (w 0xc1c69643958422 0x1e1c28a8b7b1076 0x73c61f8ae70322 0xbb417882cf0be6) (w 0x8446aa8625072a 0x8c403d8d12860f 0x1d041ac82bd1592 0x6440c687b10f0e))) (q (q (w 0xb3c0e78c3f15ce 0xc1c19382ed05e2 0x34b203dc2110c4a 0x6443c984d312fe) (w 0xe561568c92860f 0x119c1ce83990c9e 0x148c3c985451812 0xc9c327c1910af2)) (q (w 0x1fa43f887fb060e 0x2dea03dc07b0fee 0x1b0c2c48a3b17f6 0x198413085cd0ba6) (w 0x17cc2f6848b05de 0x35ac291864918e2 0x207c41288170c4a 0xc9c6b543078fce)))) (q (q (q (w 0x84403d8829060e 0x19241dd8cce80f7 0xc1e0c88523150e 0x30fa40bcc7515cd) (w 0x6aa5bdc337175a 0x1ea5d6c55f03d2 0x268203dcb030cde 0xdc42e680fb1142)) (q (w 0x19242f6889f0cc2 0x206a324c6250a46 0x18643498851060e 0x2c0c108803900f6) (w 0x141c287878280f7 0xc4c00b8cdc860f 0x23a416782790e22 0x194177873d08fe))) (q (q (w 0x2dcc2bb801d003e 0x215c3c1885b033a 0x17c1838625105a 0x5bc3048b3a84f3) (w 0x9c413981650cb2 0xe6c150823103ea 0xc4c6ab837101d6 0x5be0ce82110c4a)) (q (w 0x20ec0e7845b19c1 0xb3c30888a105de 0x5bc52949a18422 0xc1c10882791aae) (w 0xc9c19a805f1342 0x3f40808105102e 0x2dec01c81350276 0x1d2a0b7c6250422)))))) (q (w 0x354213cc7430b32 0x9c432c80b90c12 0x844312823104e6 0x3372138c0890586) (w 0x2b2413c82710f6a 0x84431283131aae 0x4e3 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,10847144930335655264275),(3,25994340335139282386731012),(5,127008694263955),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(19,515044718053547161499015979150),(22,13960265861),(23,8117414157133615939717),(25,108313439240333),(28,16979255381),(41,113260906021007),(49,47831507476487),(51,22542136057861),(55,779215654804922503),(60,7674552683927042113669),(61,626467483609491300701524647961),(74,33551602663466231138934790),(76,1216014784571498502),(82,1040424432722575495),(88,53198824209243672341971077),(95,8523427185885625114709),(100,12885426217),(102,100067639189659),(103,117661972979867),(122,116560313417880),(125,130857387475110),(156,247720521641435143),(161,88255274473445787856863236),(165,1153027619761283225),(171,135252883726499),(177,8154397717272777048200),(182,67405289081771745413832844),(183,23112715645667418414574291739161550435643646279705),(207,88520953921552),(213,1031448573777313925),(214,47830903496723),(219,109407246131222),(221,9335065917328345809041),(222,262463237818372264577114095620),(223,144296340263207871467024375518977994047492),(224,1108012517094137991),(225,1108012517094178982),(226,1031430430090764457),(237,55528894382085),(238,10773348923201055662084),(242,15944596463624),(248,810742502202318980),(249,77380587534781986460991645),(250,1026919682631049348),(253,247725470047715335),(256,56628540252207),(258,10847144907794660253702),(259,10847144912193109417990),(269,74357461319984127709347974),(270,1035923583082487942),(271,1035927981732978822),(273,1139537714687279268),(289,1806001728584532012),(292,633901773084789917900367741088),(293,76473819387575228819587222),(296,2150098845115095104028022419824646),(297,1153027620096721041),(298,123707340300424),(299,102266259734690),(312,344406301463642533846145936041260692455440),(318,3691388975),(326,860289795288826018),(328,58337386136381010359820311),(329,1107986125795221654),(330,138555311210682),(332,67102983767830900373586054),(335,8781474434586324025489),(341,152464114477142015958780054190553332850734),(358,864796143695265936),(371,51681409032214),(377,9335083933376122888361),(385,436896997979660305),(387,1139534415614607388),(388,104465886920854),(392,1107989974220185750),(397,32039744336098754493218841),(399,981889732597473426),(401,105015844151461),(420,262462633392378466706752110620),(422,307041168527758110209454997532),(423,9003042556543770403012),(424,869298643609600157),(426,851279847053607069),(427,1139514621721690274),(428,1139514621251829917),(432,9003074083391569952837),(435,7084401004151520624668),(441,14905446628856175190060),(456,391851654649405465),(458,14905478176593689436209),(464,42540427918931593564177393367647535254),(465,508960088569397265),(467,92917927378968),(473,633901773675207332047424340128),(474,548888),(476,262474421489161483201370275844),(478,224307217989731),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(485,1139544861513105613),(487,1459221259950268420),(490,114362967720069),(496,1376363),(498,58337607546889627984175259),(499,17614360195764928077432756408097587204),(500,1468229558850871302),(509,1035945575865442438),(518,15053020595190753755202),(520,923326993851793540),(522,932334193106534532),(524,986377388634980484),(525,1139534415213011140),(526,119860593524899),(537,1153060606586691772),(539,16040902862),(540,130307430523052),(541,1040432131183132807),(545,436896998315532313),(555,47830903496711),(564,436900846203306001),(566,563003284902903825),(568,277330608654923736974124138512),(571,1013429776952729733),(583,14351972260597132320786),(587,1139534415481462938),(589,126459139850336),(603,122060220711062),(606,123709488226454),(610,14757823148216879308818),(614,86321931534420),(615,1040456872476614791),(630,76471679349081645429211176),(686,179776997064803),(688,15436906723),(696,129757741613220),(699,1823994134176776196),(704,4501505510174120886311),(709,1040456870329131143),(711,125358554267784),(725,551275048751903001356574278560723528859654),(726,8389255239),(727,68725315878991),(728,1040440926202380420),(734,563017030409134125),(735,13429734148748914294828),(739,77380587539282836839481501),(740,130307430383788),(741,138554371571884),(746,67077122302031),(748,13503521126143398363182),(749,16040706222),(750,16040648878),(771,135802303979684),(796,106115154387079),(802,68726725247036),(804,1040432130377392215),(805,125356539822121),(807,4685516424932527643861370859388953),(811,1153060608667254972),(813,4026982453),(824,1751936540138848260),(825,869298094457880736),(826,1769950938648330244),(827,1787965337157812228),(828,1153027620096827559),(829,1751958533056086060),(830,1769972931565568044),(831,3318039),(832,1842008532686258180),(833,1040445326530781329),(834,19948751844240868136501252),(835,3318025),(836,68726725025851),(837,3318031),(839,3252503),(840,6715272448100063543350),(841,139104663273524),(842,3350807),(843,15033229408),(845,3318043),(846,67077591801911),(849,3318049),(851,3219749),(852,3252517),(854,3186983),(856,3252519),(857,3285287),(859,3350823),(860,14352044320389790793794),(861,68725584339004),(862,1783483730447679532),(863,14942340130748496445506),(864,1819512527466643500),(865,1842030525603495980),(871,307041168638452088749129302044),(875,3350847),(876,1139514621720789020),(877,3689691126247949647876),(878,3252549),(879,3318085),(881,32040297760945562395926534),(882,3318087),(884,14647120165776485146642),(885,12950091770787864870978),(886,14610298737421724516418),(887,292766964148019217),(888,15052948535398095282194),(889,1884388),(890,127008492937429),(891,14942367147398458343440),(892,3219821),(893,3252585),(894,3318109),(895,636375536251859229494211821730),(898,626461740068109465145184551058),(899,756685010740740136),(901,1107989974220185766),(902,1026900988382969956),(904,954843394345042004),(905,864771401797632064),(906,1134987379439861884),(907,277331515939669825596911108140),(908,80273342496880),(909,33853944789819434383802372),(911,2271904730338006202848682145497134),(913,963850593599782998),(916,819735405523927094),(917,1035908187637710950),(918,684627416702812184),(921,508960089911697440),(932,1139534415213011077),(936,1153045214430617760),(942,99516071067732),(943,1008886589873487968),(950,563017029469773901),(953,105181121517887267174752284),(960,810728206269186100),(966,77380587498728999716487330),(969,436899747228819481),(971,436896998047211552),(973,77380587606841232384024780),(975,8264843959344669401113),(977,1153060604975915181),(978,1040449725516931225),(979,8523265057398753345686),(980,882780299594473494),(982,127008022667411),(985,9445872500153832145056),(986,1867939),(987,125908847075538),(989,1153060607123661005),(990,127001042673703),(991,10773348929249242054660),(992,1139536611954204808),(994,68726255427661),(1000,69521167673649411661299865),(1004,302088502893881115386365616172),(1007,76472970819353782246613160),(1013,1134992872366907445),(1020,3689691127350883926025),(1024,1491011),(1025,76473081355682694657548450),(1032,932333093527847048),(1035,51083240490517518887419929),(1036,508960090515693600),(1043,15436513332),(1047,125908377272456),(1049,92919471218838),(1051,1040455772025577638),(1053,1040455772025577641),(1055,77380587633871626778149068),(1057,125908847091925),(1058,15436906537),(1060,959359089875402792),(1062,126455917699124),(1068,91813382119446),(1075,9335092958719332745384),(1081,2515281253486273311526558770700316),(1086,463909798443147286),(1090,11073413173),(1094,7305793412048569499673),(1096,563009883046584356),(1098,15436873824),(1099,15436529718),(1100,8389378110),(1101,51682885672982),(1102,563009333223923780),(1103,6308913214),(1104,130857387319462),(1105,47832447057945),(1106,67077793439806),(1107,67624126308374),(1108,1013432525396541492),(1109,51682885394454),(1110,34088551882774),(1111,9335047913926496157736),(1112,84122774044758),(1113,557130448407167381872800088206),(1114,123705327009928),(1115,106115691282594),(1116,106113140965512),(1117,51682885673030),(1118,689133215487361088),(1119,7932847631706153353351),(1120,68311392817365298125914152),(1121,1108012517094514854),(1122,127008023134358),(1123,8389509214),(1124,60479448473622),(1125,1098999269653364941),(1126,8389509182),(1127,15089914069593136472110),(1128,14899929223),(1129,67076518060087),(1130,68725785501751),(1131,499956189795901522),(1132,6862986027123340492945),(1133,84118277095452),(1134,869296994543542434),(1135,3691421732),(1136,35737819283488),(1137,84120156405812),(1138,262470492037476332793191841836),(1139,968383332164452484),(1140,1040432129304043655),(1141,105561505751093),(1142,855784545856987271),(1143,127005405552775),(1144,9445872513898734067869),(1145,109407715909714),(1146,42540427918928269018182463084981125265),(1147,13758939272),(1148,125909249728676),(1149,1153060607593439420),(1150,135254360342663),(1151,15302066200),(1152,604186074244249544311061151885),(1153,1071983718196240553),(1154,855784546259771542),(1155,30226281806182569916547076),(1156,9297843613625530097688),(1157,6641553030194527731764),(1158,7822144650911939199040),(1159,127005875118215),(1160,5839167556),(1161,1031448024155627655),(1162,123709488152726),(1163,6510305342),(1164,116010759012502),(1165,6308741171),(1166,123709689569415),(1167,5704810547),(1168,1139536614974136484),(1169,10201391128),(1170,1040440376714575934),(1171,436896996973273110),(1172,968374537145335958),(1173,118208439959606),(1174,563017029805056029),(1175,563017030140600349),(1176,436884901674262557),(1177,8389361724),(1178,135254628819094),(1179,8389492796),(1180,35737819299878),(1181,77380587570812985120686244),(1182,53332153090118),(1183,5570527285),(1184,32039670540121858879045636),(1185,6752237998240103989380),(1186,9298258017367942070468),(1187,1135037411916849288),(1188,32989040255012),(1189,32040223973969267557703684),(1190,139102919516317),(1191,127005875339414),(1192,76473634987712128721838227),(1193,34088551882790),(1194,8191286718314249896081),(1195,67102467358087024095707278),(1196,436884902143926289),(1197,12080021545),(1198,114362363814021),(1199,633901773675207332047424323678),(1200,15302295604),(1201,8389492828),(1202,35737819324454),(1203,53332018872349),(1204,563017031214440493),(1205,4612235519708495314993),(1206,1153027619291414685),(1207,508960090515308561),(1208,114905475416096),(1209,6174711859),(1210,50583239565348),(1211,8818584124653988929705),(1212,1062957275205730404),(1213,549700692145365843807141281937),(1214,68725651284021),(1215,10133700633),(1216,563017029805252677),(1217,1098981675453816996),(1218,869295345141883030),(1219,1040433780048076967),(1220,8117414171977224265868),(1221,9003042535651304448173),(1222,495447640419770401),(1223,68726725247061),(1224,869298644079460514),(1225,68725651431484),(1226,15302311990),(1227,13221142610),(1228,109407917236306),(1229,53332153114694),(1230,436900846605959197),(1231,563003286043729945),(1232,8523220019203254845493),(1233,9445872512250003554485),(1234,515041091276020755919761637440),(1235,869299194305052817),(1236,6715317457704702353462),(1237,30240126844950),(1238,33551491928950896100589612),(1239,62870636653085369849487502),(1240,963862685744357416),(1241,75566940623001156706558099),(1242,8523260544995784310824),(1243,68723033915421),(1244,1108007568553975958),(1245,563017031214342189),(1246,1013430876867526816),(1247,1099004218328064164),(1248,562985690770677785),(1249,68725181423645),(1250,9445687834975312445456),(1251,68725315903517),(1252,563003286044024861),(1253,68725181661213),(1254,67077793439838),(1255,9076811512392852299974),(1256,1108009218089869510),(1257,135254360244371),(1258,118210789040275),(1259,74356280534697629862477956),(1260,16913301628),(1261,15302557780),(1262,55529028624425),(1263,1884261),(1264,77378373722800370482413725),(1265,1153045214430601376),(1266,1153060607928934560),(1267,1153045214095081632),(1268,118209782243481),(1269,563017031214735420),(1270,9076870067985174544455),(1271,7932991765037983121540),(1272,1107986125593821207),(1273,87971199107205),(1274,9334921796642577686697),(1275,96114104088290558092984374),(1276,1040435979809603759),(1277,626473226745152857424285335687),(1278,563000535318634528),(1279,9224227824150620029085),(1280,1108012517093662791),(1281,126458065182804),(1282,1108012517093875847),(1283,124807187701924),(1284,563012082741289047),(1285,1376419),(1286,55529699713069),(1287,1013430327111630998),(1288,127008761372838),(1289,127008962699430),(1290,1867817),(1291,9076622340863510519943),(1292,1867944),(1293,12064675088394053337134),(1294,1040435979809628310),(1295,127007552766087),(1296,123709823770784),(1297,9445602261084432236694),(1298,1071978770998018193),(1299,15302656096),(1300,1139516821281816738),(1301,77380587377132908953485472),(1302,9445872513899338244253),(1303,53332018757661),(1304,968379483134885942),(1305,1010189298707611369461237751830),(1306,46733808074805),(1307,869296994543485073),(1308,14647012062339038109700),(1309,123314603042287727034376258),(1310,7822234725106060394580),(1311,1130538760830238870),(1312,7121262956098378498064),(1313,47832917008403),(1314,34088551653395),(1315,118210453495989),(1316,10805764121),(1317,53332421550148),(1318,53332421115933),(1319,53332421550112),(1320,2150187976193350061137708989063174),(1321,15302098972),(1322,88514981232656),(1323,8522832659051927052343),(1324,936862535100989575),(1325,139102516822221),(1326,981897982156210240),(1327,8389484636),(1328,7674638256169058181253),(1329,1013432525530955888),(1330,17613609731754312494234035557071208454),(1331,9335065917328144465972),(1332,55528894382121),(1333,563003285440167968),(1334,16912310332),(1335,68727060865084),(1336,1040432130579267720),(1337,441397847553171511),(1338,118211393142934),(1339,68725651284027),(1340,68727060865116),(1341,8187682863),(1342,1107986124788383891),(1343,6308634671),(1344,32040260876468462655946756),(1345,1139516820879220900),(1346,279805280065956296231785381892),(1347,876638),(1348,6308741179),(1349,6308765755),(1350,134702322122836),(1351,130857387704535),(1352,67076719501344),(1353,68723839295520),(1354,344406301565081826216675123445727528984726),(1355,227806962269875444903082770436),(1356,1026940575633997924),(1357,127008023158934),(1358,35737349513248),(1359,2029367050631890780169),(1360,77380587633871626778149073),(1361,9076766462650871070886),(1362,67076719501374),(1363,7382483003),(1364,8043748802220791185540),(1365,2271899778577775274351287710793772),(1366,15053047628335000698926),(1367,14905446628855839596585),(1368,981902380337037398),(1369,125358687567913),(1370,118211594346631),(1371,959381083598143624),(1372,2150168177918171692144604718940204),(1373,135252212474006),(1374,127008023117960),(1375,53332488609824),(1376,563017030140698653),(1377,14942340134597927993410),(1378,14610298741271156064322),(1379,1004420928095387712),(1380,1040432131183337622),(1381,8523395679381877997718),(1382,9297978721614351212598),(1383,117110136160284),(1384,119860593524848),(1385,959376134184910982),(1386,127008492937366),(1387,135254360342735),(1388,1026937276561686660),(1389,6376087637),(1390,122060220588167),(1391,8523395679379461947524),(1392,16040730798),(1393,1153027620096893081),(1394,33539064520742),(1395,51083240936376631245930521),(1396,463904850171019311),(1397,463906499438460975),(1398,144296838723706290810476723457673614475268),(1399,47832447000584),(1400,7674638256168252850309),(1401,84023517582450822507331602),(1402,9076653868811560542377),(1403,55531511914501),(1404,563017030878896181),(1405,14315177864286972772396),(1406,436900846606229533),(1407,1153045214564835488),(1408,140752589545632),(1409,1139537711398715479),(1410,7785255666367503343748),(1411,10738671751),(1412,10268844167),(1413,76473782561666368001245357),(1414,1099008066954502308),(1415,959366237707616296),(1416,436900846740561952),(1417,62128715882575),(1418,87971199107207),(1419,7121298999747663904913),(1420,423386199231766547),(1421,9445872506202488479932),(1422,633901772974109457307273543840),(1423,824251651548455047),(1424,15301746755),(1425,696387),(1426,609133602644441524198700105860),(1427,9445872510601273245907),(1428,116560313417863),(1429,35737819324438),(1430,1098999269653364869),(1431,53328260309014),(1432,53330676228118),(1433,15033098307),(1434,549493036112338997),(1435,391848905400557593),(1436,1108007568822427798),(1437,69823805010965885489512598),(1438,1736771),(1439,8449559153044570308740),(1440,100616052613255),(1441,1099005318040723589),(1442,9224227824150620029075),(1443,1013431976714305681),(1444,7932955736241568268438),(1445,6510272579),(1446,130857387729111),(1447,12684009522),(1448,125905424138373),(1449,3164333226058343123200577042956292),(1450,14227767337),(1451,35737685082141),(1452,35737819324445),(1453,1040449725517054102),(1454,114362364010649),(1455,77380587633871626241056925),(1456,127008023019656),(1457,1107986125593821337),(1458,127008962683044),(1459,129757741752484),(1460,1108003719927685270),(1461,47832447107091),(1462,92919739514929),(1463,35735805804561),(1464,127008023093384),(1465,122105677222655503190294560),(1466,563017029335531597),(1467,16040845486),(1468,9076798001593970114695),(1469,74355690162263947768733721),(1470,9076838540037124972679),(1471,563003285574262839),(1472,139102651064525),(1473,508960090515251217),(1474,117111948681414),(1475,9076667379610442629270),(1476,118211258417287),(1477,1139534415078768836),(1478,14430101639),(1479,292768063861006353),(1480,3689713644246086500356),(1481,9335065933273747693721),(1482,292768064666312729),(1483,15101255815),(1484,68723168157725),(1485,1013431976714674336),(1486,1040432131183288470),(1487,68727060881470),(1488,123708817047688),(1489,633901773896676366566932840601),(1490,1099005318040944804),(1491,35738154885168),(1492,1099008066954502340),(1493,1004416529646256264),(1494,1040457422299537541),(1495,1040424433662099591),(1496,1013430876397371487),(1497,423386197419933718),(1498,981901280825409620),(1499,1139536613564719249),(1500,125909249466501),(1501,16040706225),(1502,106115154362518),(1503,1040435979809603750),(1504,47834460635158),(1505,262470492037476332793527459884),(1506,563003286044188704),(1507,7181320242),(1508,1040457421293019305),(1509,981897982155882520),(1510,423386197889835033),(1511,104465886920857),(1512,995412629462950000),(1513,8191286701821307068551),(1514,68725986730013),(1515,779215655408902277),(1516,1099002018432434381),(1517,3763487110841554223108),(1518,626467482465779657331442892853),(1519,122060220457095),(1520,122060220211335),(1521,125358553333801),(1522,9076766473646994022553),(1523,127008694296791),(1524,123709689569413),(1525,22542136057873),(1526,7382720599),(1527,9335065917328211648672),(1528,68726859505751),(1529,1139536614974202029),(1530,9445602263832808669337),(1531,125908377297060),(1532,60477300727830),(1534,508960090515283985),(1535,815248301188522150),(1536,68725987008597),(1537,309519165997544756919495245870),(1538,262472003526792244406432153644),(1539,4027015221),(1540,53332622811168),(1541,252559716987521837668862312452),(1542,126459139506230),(1543,12876304794493026664514),(1544,20605184100368234344513846969725632540),(1545,7896165820435117408342),(1546,8818584123004184543401),(1547,1040457420286312617),(1548,106113677393944),(1549,67102504278595670371442823),(1550,436899197473169440),(1551,761196308224721031),(1552,1008926177124515936),(1553,127004733988935),(1554,9335047910074916995096),(1555,30240126918694),(1556,122060220588179),(1557,9002970490153370960005),(1558,564568666633107321234807562385),(1559,96768366002309),(1560,1062975419295572101),(1561,2535563671855448907461402873487413),(1562,864795044384989340),(1563,1040455773166313607),(1564,13503521126143398363185),(1565,117111948624005),(1566,391847256133115929),(1567,609121814252442988052010475545),(1568,16912310364),(1569,15053097165180512075842),(1570,436884902143983641),(1571,1071983720276615337),(1572,1139534413736255650),(1573,130857387212871),(1574,12953264263),(1575,6308716599),(1576,2150098843603716500108249126813702),(1577,87971199082632),(1578,123708346867848),(1579,423386197419933721),(1580,436896997308817433),(1581,391843405828792327),(1582,7305658333200229924999),(1583,423386199232012307),(1584,1040435979809628313),(1585,262473513614020486333089488900),(1586,8522832659051927027767),(1587,103908211294240),(1588,563003285440045109),(1589,2150170653798360943369593620054020),(1590,45634095079462),(1591,563012082741026871),(1592,6308732987),(1593,2535576054278599099717986134999084),(1595,100616455266367),(1596,2150098843603716468584700197396484),(1597,855771900466610271),(1598,122060220833975),(1599,144296340263207871467024375518978463948804),(1600,34088820334630),(1601,1010196855158174857030877593632),(1602,15089828501747556081668),(1603,68727060881502),(1604,140752589545625),(1605,29140078370845),(1606,13221158997),(1607,262474118076930293647676858374),(1608,105007723020320),(1609,1819512527936544812),(1610,8265082710607388680327),(1611,2662693),(1612,1319609671501783044),(1613,8301967182756507205777),(1614,76473007717332334281031812),(1615,981897982156111924),(1616,104465886920839),(1617,9335065932723455115348),(1618,77380587534764394274947232),(1619,981897982156128310),(1620,633901772974109454007328833590),(1621,1035947774888738918),(1622,88518202753052),(1623,391858251249393671),(1624,106113677393948),(1625,1153027619291521184),(1626,68009198620786994378416278),(1627,77380587606841232719569049),(1628,981897982156013608),(1629,1130507972356915350),(1630,9076838540037192007846),(1631,32040297805993102333558828),(1632,14905446628856040955950),(1633,6198808639032118452264),(1634,5756032705080064180249),(1635,96218610172039),(1636,9335151509363719110844),(1637,35736074264598),(1638,88520954478620),(1640,702645111263600673),(1641,42041825399075859549211149787003584664),(1642,936857587298918535),(1643,57125508504424571369234436),(1644,124807321936022),(1645,1031427681043259561),(1646,105015642783906),(1647,981897982155915292),(1649,815235104430587928),(1650,4612109407376003186714),(1651,108864805871769),(1652,247613700556306164502466019334),(1653,15089945617330784911409),(1654,1040432130579153043),(1655,126458870956128),(1656,869299743725289634),(1657,1040432131384615062),(1658,508942495712141344),(1659,127005875314838),(1660,10847144917140509089798),(1661,125354794885148),(1662,59848580340443732211957862),(1663,1040435979809603753),(1664,125355601133596),(1665,869294794445946934),(1666,126454306512924),(1667,869295345544487036),(1668,104465886945415),(1669,9335065917328345866402),(1670,8449478080004202184840),(1671,1376359),(1672,9335065917327406284953),(1673,1008906931979452512),(1674,67077793103919),(1675,100617059377302),(1676,15033172009),(1677,14905532223640260059189),(1678,67074571862063),(1679,105015642824869),(1680,15033761888),(1681,88255274419400942389862404),(1682,114362497957957),(1683,269902967459890680502558244892),(1684,1139536614974136489),(1685,9335083925128846000281),(1686,5192923329947704414099313152827542),(1687,8412404431376664789092),(1688,10469318684),(1689,9076838540034976989246),(1690,12214255657),(1691,127004935749767),(1692,9334903780586948034588),(1693,67074370428967),(1694,19948751938817560292696068),(1695,77379554359464781218594973),(1696,8264843975289668870229),(1697,12215189558),(1698,1040457420286271638),(1699,1153060607929049248),(1700,129757741392005),(1701,382838957232398341),(1702,135805055565988),(1703,135805055344773),(1705,1135007721545826428),(1707,8523427186985741394070),(1708,2535563671855448907461402672087084),(1709,508960090381033489),(1711,7121289989798489227409),(1712,247613700556306160653973995526),(1713,1153060608197492941),(1714,32988905676805),(1715,307041168638452088749129244700),(1716,307041168638461097597651427356),(1719,9445602263832808669341),(1722,77380587575316035327590560),(1723,53329065615377),(1724,423386199433338905),(1725,12684009508),(1726,62870636653088118829883534),(1727,55531042127909),(1730,9076838540037124710535),(1731,10200883224),(1732,11275534360),(1733,125359358738473),(1735,11275567132),(1737,1040435980078080166),(1738,869296994006646920),(1740,15436415078),(1742,125354526449688),(1743,125356406538292),(1744,12080971828),(1746,76473081517817778801025186),(1747,11342733336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690333,get4 s2690333 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690333 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c213ccc150b11 0x18941088b7b060e 0x20c1e042718072 0xb8c4d0883b140a) (w 0x72e31281cb0c22 0x17963c785e50cc5 0x17bc2f287b506b1 0xdc419382ed072e)) (q (w 0xc4c5648d5704e2 0x72c312821116f6 0x8c40a388d884e3 0x2f5c046803502ca) (w 0x1e0c39e87ab0e22 0xf141e0883a8bcb 0x11dc21e80b291b3 0x19640a781690b92))) (q (q (w 0x8c20b4c637064a 0x95c15e809f0162 0x3ac3988bd702d2 0x4a410888d9175a) (w 0x93413c40b18246 0x5a61088625039a 0x236466e81e114e1 0x179213cc1290246)) (q (w 0x4a418382110162 0x7466b82790246 0x48c09b805f11b2 0xe413880fd0252) (w 0x18941088b7b0af2 0x311a058c1690396 0x634058427192ee 0x5ca058c16f02fe)))) (q (q (q (w 0x57e450829d02be 0xdb41ac8cdd1592 0x95a0b7c211033a 0x30fc57382e104de) (w 0x5bc3bc8c350306 0x8443128d2d064e 0x1de20b7c5070f32 0x48c665878101d6)) (q (w 0x2582137c0fd0252 0x10d45c542799aae 0x184c32c8b3b1152 0x141c13c860d0c22) (w 0x57c54a443d833a 0x19341b6835919ba 0x1e64108819d087a 0x334c0a8415f8a0e))) (q (q (w 0xa74459854d02fa 0x228441d85dd071e 0x189430882e105c6 0x57c13c85070422) (w 0x2c43f6826f02de 0x166441040b18072 0x72c4148d5702a3 0x1c4c5d6815082bf)) (q (w 0x20a40af81290246 0x2c43f380391036 0x1cf2058c07b1606 0x2b2407e8b6f185a) (w 0x2dec3c18bbb0bba 0x162441d881b08b6 0x17fc30c86170d26 0xe403d80b10bf6))))) (q (q (q (q (w 0x1ee58182110c4a 0x2c6195833b0d81 0x57e1cc83950739 0x149c2458631098d) (w 0x2f742ff83a082df 0x5fc09a80fd173a 0x27c409b417d9456 0x1bfc11a805f0396)) (q (w 0x5f6108862502fa 0x8440be86490fe1 0x189403d81571892 0xf44653407b9606) (w 0x154451084090a5e 0x63402f873908fe 0x141c09a813702fe 0x33020abc039100a))) (q (q (w 0x57e5b9815f0472 0x12543948a050149 0x157c07e87b70c0a 0x55c2838995175a) (w 0x55e01c88050ffe 0x148c0af84670b55 0x148c2a28c091026 0x203c40085790f26)) (q (w 0x20240c88135020a 0x1ec3f287ff02ae 0x14f465441579606 0x4d40bf817d8cd2) (w 0x72c148817c8397 0xa24128417d8a7a 0x227c02082ed05de 0x12cc45588c9091a)))) (q (q (q (w 0x200409b8523095e 0x36434841cb901e 0x1a0c653814902e6 0x34a41eb83cb116e) (w 0x1dec07589950abe 0x5fc0c781850e72 0xe440286190f3a 0x5f440481cb01fa)) (q (w 0x246c36a89f68473 0xbbc2d58c710bde 0x302400f846705e2 0x148c54285450a86) (w 0x41411c813b1026 0x5f440481cb0202 0x1f9440781570726 0x2c0c2bc807b1002))) (q (q (w 0x4a403b80a480f7 0x1edc24a88d882af 0x1d4c0ab88ff175a 0x1d6401c87610a0e) (w 0x19220abcb0300f6 0x1d943ac817d8422 0x1ee03d8b0302ae 0xdc42c88611177d)) (q (w 0x232444f83e30b9a 0x55e31284af0966 0x227c2e689ed0959 0x316c52841cb8cce) (w 0x196c1bf837d104a 0xbf417f8b2b15de 0x8e608382d111be 0x2fe42e68c4b0721)))))) (q (q (q (q (q (w 0x9460838859020e 0x8e43f3826f86f2 0x8e603d82210af2 0x1abc2468bc70cf9) (w 0x98418a82051816 0x196c141801f18b6 0x237c61e82ff15de 0x41c17b880105a2)) (q (w 0xa463de88c884f3 0x148c1accc591766 0x4d40bf8a670fe2 0x9e411c8395820e) (w 0x8e62bc807b0442 0xb4446f8a9f04f1 0x2ec417343a1820e 0x332c3f8830708fe))) (q (q (w 0x41c09a817f1662 0xe543f342e78072 0xb9c2bc8aef0742 0xe843e480690e6e) (w 0x1ec2bc823915de 0xbc412d839c8473 0x41c1ac42e7866a 0x29a441043078a46)) (q (w 0x1cb469b875486b3 0x42c08480eb18a2 0xbdc40080d91656 0x1d3c19481cf0ed6) (w 0xe5601c8761066e 0xde4291889f14ad 0x237c1ca865a8743 0x8e43ab807b0eb6)))) (q (q (q (w 0x306419383b2872b 0x1d8430c87530cb6 0x2f2a21ec7570072 0x141c21e446793ca) (w 0xe43b0853d0cd2 0xe561ca823900f6 0x10f6291889f18c9 0x42c17f80470965)) (q (w 0x15dc358800488ef 0x10f41bf86c10d7a 0x1d9c0ed847713ba 0x9842918c7116ca) (w 0x1d9446f81cf0cb6 0xbdc4008579072a 0xb4401c87610ed6 0x1603d82390eae))) (q (q (w 0x180430486291a65 0x8e60ce877c80f7 0x1eda1cac2b30739 0xefa263c5070c16) (w 0xf7420e80150032 0x2d543e943dd87be 0x15362cf87d287bf 0xd9433481b50765)) (q (w 0x17961c588f48b23 0xe741cc8375155d 0x18a624584ae8bf7 0x123462f464d8a4e) (w 0x7dc611893c8d07 0x148c49c889f0cce 0x7e44a9469186f2 0x4645ce41f986fe))))) (q (q (q (q (w 0x363a3dec2ed059e 0x1400d811d19ee 0x754433870c9077 0x23a439a470d8e0e) (w 0x1d2a42cc2b10566 0xe6442c818711d2 0x8641898371072e 0xbb4167870d023a)) (q (w 0x1ef419b862505e2 0x394070883b066e 0x1cd20c3c00501aa 0x33b2386c2b10566) (w 0x28a44af47bd8226 0x19a428d8a231576 0x20ee38981b91726 0x20821d9cbdd0765))) (q (q (w 0x19a41d948598b3a 0x228606487cc8767 0xece28386190766 0xc3c43382cf06b1) (w 0x33dc1d981b90f9a 0x189441d80130432 0x186428380d501ca 0x140c38119000a)) (q (w 0x354072875e86b3 0x2ef41088d208767 0x61c1ac881f0232 0x33dc6d04187800a) (w 0x61e0028119030e 0xd663948b590035 0x22d241dc09b0165 0x3841ac88a980ea)))) (q (q (q (w 0x140c380d501ca 0xc9c28d895e9157 0x196c0dc86691726 0x186445487290e26) (w 0x3544558507030e 0x2e3a454c00501ca 0x2c2403987370e1a 0xe446d87fb027e)) (q (w 0x1406a80e50f02 0x140d187e506f2 0x124c3db8cb69157 0x155c3a887bb193e) (w 0x22ac3f3890b0cd2 0x22a400285070c32 0x45c1ac48a9830e 0xd6606a80e501c2))) (q (q (w 0x10b621684550029 0x22a4002818706b1 0x5c45a783ac86b3 0x1ca43348b9305a2) (w 0x39409e81170e26 0x61c1ac850701aa 0x1e0209ec8a9000a 0x4f4088811701ca)) (q (w 0x195209ec0051152 0x145432d832700f6 0x19bc0fb8b590f0e 0x18641c9896506f2) (w 0x28cc14186c280f7 0x4245b58a430d06 0xb444ee8c51091a 0x5c646f865b04c2))))))) (q (q (q (q (q (q (w 0xcbc0b88c1f0fad 0x196c3c3803b022e 0x4c41da80e10766 0x7ea1acc1a110e2) (w 0xb440b881fb8216 0x1ec1ac881e82e3 0x1409e87f11012 0x1b0c556407b830e)) (q (w 0x153408c8cf6827b 0x1403d803910b6 0x133403980a4830f 0xcdc3c180fd0fa6) (w 0x167c01c8b2b0cb6 0x61c402803910b6 0xe403d87ed000a 0xe43d58d10814b))) (q (q (w 0xd662d98360830f 0x14428818707bd 0x1ec052881b0072 0x124c254407b8072) (w 0x1c62052c61909fe 0x8c0ee418781aa 0x1814309830a86c3 0x15360ef82f48767)) (q (w 0x170400c800f01e1 0x186428a8b5e8e27 0x22ae30584a89153 0x12a2390c6b10e41) (w 0x1eec20e8015077e 0x32dc30580e501aa 0x18640dc8ba30aae 0x6e43a847bb8a0e)))) (q (q (q (w 0x236e239854e9167 0x1eea474c0c101e1 0x2c6a3ddc5071166 0x18341af854d0b92) (w 0x172630c8507107e 0x2e2a41fc5150f0d 0x18641ee8713164e 0x10741e148f58a0e)) (q (w 0x182c51680151217 0x23d45c580d901d6 0xdf436048f587ba 0x1e2c0c2876892bf) (w 0x139e273854692ef 0x1a02151c2a30735 0x115c206847100ca 0x3024526813b035a))) (q (q (w 0xfa222bc5230a8a 0x160c142844b1436 0x199c48d82fb127a 0x249c1bc810b113e) (w 0x3843c449278a46 0x26860c8818b0ece 0x2992151c37b0545 0xb440fd868306fa)) (q (w 0x7ec5448c5093db 0xb4434189ed05d6 0x9d401341fb950e 0x28c01342eb816a) (w 0x6242328735146e 0x26c42a1854102fe 0x1ddc1a983631452 0x12ac3ca87cd115e))))) (q (q (q (q (w 0x9e288851509a6 0x1cba051c1851145 0x10024f6c74f0312 0x296c043848311e6) (w 0x1b6636c8d3891e7 0x2bc42e081f11275 0xafc04f81a505d6 0x25bc232873507ae)) (q (w 0x1e5451485230a8a 0xd7c013836506c6 0xafc65940278f9a 0x9c0bf81890e6a) (w 0x1f3451483650eee 0x1dba013c7950fc2 0x204c514814b08ae 0x2a1c1b287c30f1e))) (q (q (w 0x1e5c5a5832703f6 0x36842cf85230a8a 0x1dba175c35f004e 0x204c51481850296) (w 0x167c1b287c30f1e 0xc9c2918b4b03f6 0xbac1af80271b42 0x286401380c91432)) (q (w 0x52e4558654804f 0xf5c30c854309a6 0x28c27642eb8a46 0xc2c10c871888af) (w 0x13b63128cf101b6 0x22ae50c802705d5 0x148c0fd8c7102e1 0x5c63f0888b108e)))) (q (q (q (w 0x204c0b880e70ff5 0x17942e3417195c6 0x1e3c3a585e58a2a 0x5c43b78185031e) (w 0x5c60bf86190f86 0x58a0a5c6190295 0x1cd404381638142 0x22bc2a0846508de)) (q (w 0x148c1eb814b09a6 0x1cd24f8c59f02fe 0x6140c787770bca 0x5fc30c87950eaa) (w 0x28640b889f10b3e 0x9e45088ab004e 0x302464987970ded 0xaa415783990a8a))) (q (q (w 0x222c1938523073a 0x1b438c41718fc2 0x14ec22980790166 0x3640b9814902c2) (w 0x204c08c897b19ba 0x171c3fd809f03f6 0x1d2c28a80ed06da 0x62c0c9876f0f1e)) (q (w 0x148c0b8817f0322 0x12ac42387c30fc2 0x1b619380271432 0x1c1c20083ef1971) (w 0x39404388f3014a 0x151423283d701aa 0x167c1ce870d00f3 0x36620b0c3270a46)))))) (q (q (q (q (q (w 0x5843aa8d0f0c9e 0x28642cf87cf0fba 0x5860368327004e 0x1d540b8c0e10eed) (w 0x6440c5859f03f7 0x1b6013806d02c2 0x62c6c780ed10cd 0x1b46878d9905d6)) (q (w 0x9e6908a19004e 0xe741cc82ad06e5 0x58623584e680db 0x3272156cc0f09ed) (w 0xbae1eb80e701ca 0xbac3aa84570009 0x158c6878d990abe 0x121b6ca190f9a))) (q (q (w 0x18c44e687db01da 0x151439a8c1100f2 0x18ec588896f0a86 0x1f743e78a190072) (w 0x1ddc3f084ab1362 0x12ac4d88c0906da 0x198414485d880f3 0x115e2f6889f06db)) (q (w 0x12b425780450dc5 0x36642af82ea808b 0x11ae16d84ec85d7 0x2fcc23583071025) (w 0x157c0028d891772 0x165c4148d9905d6 0x286403c859f1416 0x6140768d8e80f3)))) (q (q (q (w 0xbac6cc8d89000a 0x1e650c80791a1e 0x2f6a175c0e10f1d 0x19bc013446b8772) (w 0x9e03c83930a7a 0x15142a184d91475 0x21fc0ed8b5280f3 0x2c24072871889b3)) (q (w 0xe9c0c4874b18a6 0x139e0bf81310f1e 0x2c20c3c0e5030d 0x2c635f806d19ea) (w 0x20ba276c3d716b9 0xf2a1d3c131074e 0x330403644f78c1e 0x160c13c406d8d7e))) (q (q (w 0x12cc01382211192 0x1b9435a453b820e 0x17961eb84028bb3 0x193e03b80830e31) (w 0x1d2a35ac1e71505 0x5fc3c783651abe 0xe9c23285448def 0x16542bc876f0de6)) (q (w 0x1da2386c523004e 0x38426c4797800a 0x15142a18465074e 0x204c168868308ee) (w 0x1c343cb80270ff6 0x114408b83fa874f 0x22c27684051172 0x136625586f307ae))))) (q (q (q (q (w 0x22c45c80e51a5d 0x16c420248678b16 0x2eb404580d507ae 0x166401388670b63) (w 0x9c1d38da709b2 0xe9e291870d0f2e 0x1e842cc85b11041 0x101c22b899889b3)) (q (w 0x11942d5808b0e4a 0x11dc2a285431812 0xb4426c85231622 0x20943f388230ffe) (w 0x9c3868797074e 0x14ec5d943a79002 0x209c44b8523020e 0xe9e1d38131000a))) (q (q (w 0x148428e841f00d9 0x29422885451956 0xf5c67a8465080a 0x1bcc443808b09da) (w 0x9c40687f51106 0x16c2036c3a71002 0x258222bcb65038e 0x303223bc7990b62)) (q (w 0x14ee2ca8579124e 0x9c2a2846509d9 0x14ee1d3853b0a46 0x165429d89270eb1) (w 0xb44348453b874e 0x16ac22b89948b57 0x1e5c03683a7004e 0x1e5c03684770a76)))) (q (q (q (w 0x24f2036c0270a76 0x14ee2458bed0af6 0x15ee40682790fe9 0x204c2d5c1071661) (w 0x4c4002857b0b2a 0x9c11083a700da 0xe9e073876880db 0x79c1af8a0711f1)) (q (w 0x165437988290af7 0x136441445b18af2 0x1d6c6d288fe89b3 0x16c41d380e70ea6) (w 0x208c2bd86f2874f 0xe9c183857b8b62 0x79c5b243a7804e 0x2652348c57b0b63))) (q (q (w 0x1b40138691074e 0x1adc51d8544874f 0xddc02382050916 0x2f345d984b3095e) (w 0xc1c47f46b7820e 0x1d4e37980e70e1b 0x12ca3cbc9230ed1 0x41c2bfcbb30afe)) (q (w 0x73469587970a46 0x1fd601381e711f2 0x220c44385230d6d 0x73469587970fea) (w 0x1d4c0f3822111f2 0x1d4c0f38b65004e 0x16c44ca46b7804e 0x1b41d386b7112e)))))))) (q (q (q (q (q (q (q (w 0x2082036c801004e 0x296a1d3c8230b26 0x11441fd801509ee 0x22c27680a5080a) (w 0x1e3a1fdc3d70c32 0x15fa276c78b0b2a 0x1e5c08382790a46 0x225c2bd882707f6)) (q (w 0x9c11084ab0de6 0x219c2cc84e689ef 0x9c07384d901c2 0x265438684f700da) (w 0x115c00244e789ee 0x9c27b84e70d22 0x1bcc1fd879689cf 0x26842cc82ea89ef))) (q (q (w 0x64427b84570316 0x12ac013806d09ce 0x142d888fe8af7 0x139c0c884f70af6) (w 0x1b601384ab00da 0x139e24588d717d9 0x19622bdc00f0785 0x16c630486191af6)) (q (w 0x1a4641485951045 0x27fc35bcb2f09d9 0x33c45c38a2901fa 0x182430882bb11ba) (w 0x352447c82370b86 0x1bcc6a7808303d2 0x30c078460989ee 0x28a412b82e1064a)))) (q (q (q (w 0x4d407e89050496 0xf5c1798153030a 0xc92386c5c319e2 0x8ac17083a902b6) (w 0xc2412588f904ae 0xd946788cd9120a 0xb1c2ca874482b7 0x5fc0c783a90dee)) (q (w 0xd940ad80fd026a 0x170c678870d09da 0x1bcc27b860907f6 0x56e255802700da) (w 0x16c407e85150d6d 0x18440e781e3170e 0x18642b685710c06 0x1bcc1eb82f3104e))) (q (q (w 0x71c0e688f88457 0x13dc0ad822a8497 0x1bcc125806d0956 0x210433d415b804e) (w 0x4140ee86a50ce2 0xbc413f82d305aa 0xe64176813505ce 0x4ea115c337073a)) (q (w 0xcdc11583259aca 0x195466e8cba8457 0x92c30c8817064e 0x19bc2e382090322) (w 0x14542e1824b0a7a 0x8844ef822b09da 0x209c0ad86910322 0x12ac27b83d705e6))))) (q (q (q (q (w 0x25fc01386f300da 0x13dc0ad86910322 0x16c21fdc0270956 0xfec2b68571039e) (w 0x64411584ed0a2a 0xbcc413815b0d22 0x1bcc4ef84f707ae 0x9c11086190956)) (q (w 0xe0c6c9415b80da 0x54441442f39b2a 0x1b40be802682a3 0x79c002402782b6) (w 0x7c2036cb6508ae 0x19a43dd40318062 0x102402783fe82b7 0x115e6878d9887f7))) (q (q (w 0x1814514839f15e9 0xf440a544f78c26 0x19a428385c906be 0x171e077872c8b63) (w 0x2c621c8c87d0721 0x6cc5a3448d891a 0x8ae0c1822a8c13 0x1a5a35bcbf70f6d)) (q (w 0x247420446f7804e 0x7a432787190e1b 0x1edc35b80a5092a 0x1bdc283859507ae) (w 0x1c3237bc4570de6 0x12540f4872b00ee 0xf5c3db86b7014a 0x1bdc43785070de6)))) (q (q (q (w 0x269a35bc02708ae 0x1ec35b46f7858e 0x9c513470d804e 0x22c4a18cf68ea7) (w 0x183c30281c08f77 0x5a60b487ba8383 0x1c2e10886250e15 0x3ec2398bbb11dd)) (q (w 0xfd41098077080e 0x39c06d80ef0e5a 0xb445ab8a528f77 0x56c26c8169132a) (w 0x39450c80e112c2 0x56e3a986b7000a 0x16c40a881831145 0x28643dd80ed14a6))) (q (q (w 0x5a635b875302b6 0x1dc0ef8c550599 0x236469b88ef07ea 0x1ed40b489950e16) (w 0x286406d80ef0b62 0x56e35b875302b6 0x1adc03680271a41 0xfd41ff402782b6)) (q (w 0x29406d83c3123a 0x7bc01385070f6e 0x2d941eb81c70e1a 0x1b12013c6b702b6) (w 0x12d2036c2b70cf6 0x4b425b415b8922 0x165c1f8888282d3 0x1366096830c859b)))))) (q (q (q (q (q (w 0x16942d4866306e2 0xb3425f46b78c4e 0x146c31386b70c26 0xb363ee8a87025a) (w 0x12fc44183e30b09 0xc2430981f70422 0x189c2d382cd0d6e 0x16942d4866306e2)) (q (w 0x203c543812d0a36 0x24fc25042cd90ca 0x1ade2d98af88b0b 0x1c3629784f90aa1) (w 0x180e2fb86031289 0xe723a9cc670ca9 0xacc3a98693066e 0x1e0c40d873d10b6))) (q (q (w 0x13ec31a8039004e 0x1d4e2ca88548d27 0x10621cac39510d1 0x2ce46a681c703de) (w 0x7be5cb84b707fa 0xff640e83950e7d 0x5fc3498aa103de 0x534193854f034e)) (q (w 0x6740a7836f02ce 0x194413b85530352 0x53631a84fb0caa 0xc9c0a6849707f9) (w 0x6a434986350caa 0x154c0d3817f033a 0xcdc1ca414d89f6 0x20743c2873f0fde)))) (q (q (q (w 0x186c26881670972 0x1a4c0a685f70bfa 0x18d40ce81a9034e 0x53627d855302fe) (w 0x53e430859910d1 0x20720b3c59910c1 0x33a20f7c81b004e 0x21a21b7c5f305aa)) (q (w 0x14b40a643958b3e 0x1fba24bc66907fb 0x218a2a7c7ed0072 0x165c3e945fd8b2e) (w 0x9c3ddc8550d27 0x1c423fac0050072 0x1f5240bc0270072 0xe543ea48419566))) (q (q (w 0x1ebc3348a2b10cf 0xf7a24bc1a9092e 0xe401387ab1456 0x125e33481a9092e) (w 0x35d2124ca2b0491 0x186432a865106c6 0x1f4a43ec6690a0e 0x28ac43e88ab97c6)) (q (w 0x28ac349487d8cd2 0x1a4e00288550cd2 0xd7c0f58cf10759 0x1d4438948f39506) (w 0x1a4c28388a90ca2 0x125c43e861711e6 0x165c42a46518cd2 0x1426387ba8d27))))) (q (q (q (q (w 0x19443348a2b11e6 0x19462c98854898f 0x131c124800510a6 0x1eaa263c0270cd2) (w 0x116461d4713804e 0x1eee46e83aa88b3 0xd7c4fa89a3170d 0x16743e9487d85b6)) (q (w 0x19a438280c110fa 0x214c38984c7036a 0x14328487d804e 0x1946013885310fa) (w 0x216c3a988030009 0x1fd4401c713004e 0x7ac3d386928feb 0x1fd43828a830182))) (q (q (w 0x9c32888030fa6 0x131e38984c7036a 0x189c06089fb0e45 0x19e418583090c02) (w 0x7ac67883ab0596 0xd416d835f0cd2 0x18ec68381bb1506 0x213c61487048377)) (q (w 0x7cc3ef85070a92 0x2a3468381bb0492 0x6ee26386690c76 0x91410e8a9b1155) (w 0x189c0938b87061e 0x131c42082e30022 0x91630c88aa83e7 0x3c2124c3eb0969)))) (q (q (q (w 0x164442082cb8e92 0x7cc12288ab0a0e 0x10720f9c1bb098e 0xd940da84330ea2) (w 0x1eac20d82cb0a0e 0x91633480170f5e 0x125c26381bb03e6 0x30a4016871083e7)) (q (w 0x14c423983eb15ba 0xd8c01843ab9946 0x170421f86571276 0xc6334847907a6) (w 0x2ed42a4c53111b5 0x125c1d586690062 0x7cc26381bb109e 0x56c6148b248063))) (q (q (w 0x12443a488f50a62 0x19a424b88670c4e 0x6ec12281f30062 0x1eda018c4c7092e) (w 0x19a42838a2b09ee 0x18dc67887ba82b7 0x56c58d86550b86 0x125c33486b5048a)) (q (w 0x18642838031098e 0x56c263814e82b7 0xd7c21985c88377 0x10cc00c41f38cd2) (w 0x30a41868531073e 0x28ac16582e3024e 0x106c0f982451a7e 0x19a40ad81bb0c4e))))))) (q (q (q (q (q (q (w 0x56e01884c7092e 0x100456e80830829 0x14c4614847307d6 0x328c2e086568377) (w 0x30a438841f3976a 0x14c40dd83db15ba 0x1eac24b89db03e6 0x30bc38841bb8cd2)) (q (w 0x824482812f024e 0x6ec1cf83a51452 0x213c33487ab1456 0xc6263803102b6) (w 0xbdc685812d1255 0x6ee2ca886282b7 0xc401c87af1a15 0xe4433415b82b6))) (q (q (w 0x922018c03102b6 0xb41e141f38a62 0xfac0f98add1852 0x916298862708e6) (w 0x21fa124c53115fd 0x1674568850b1ac6 0x2862165c6690b3e 0xb2c65c850b1ac6)) (q (w 0x125c3348a0b048a 0x3e2018c03102b6 0x48412489f30032 0xe44ed415b8372) (w 0x125c652815b1082 0xc40dc866913ca 0x56a122c50f0a0e 0xe443389e911e6)))) (q (q (q (w 0x279424b824507be 0x141c01881b90cd2 0x3407c415b8a1e 0x22c5158bef18a6) (w 0x19a4283850f02b6 0x2f920adc0310372 0x2ed401c8ab10c4e 0xefc1e083c31716)) (q (w 0x1d4420e8019001e 0x19a45a089e502b6 0xc601881b9092e 0x32e20adc60f0969) (w 0xff412489e50596 0x2aa467381b90cd2 0x5400c841d077e 0x9241fe89e5001e))) (q (q (w 0x1caa122c6690372 0x14cc25a42cb8b2a 0x1654568439f8c46 0xe7c395866907fa) (w 0x19a41fe8aa9082a 0xeae5f08406874b 0xf7e48e80150a62 0x19a41fe8aa9074a)) (q (w 0x106e0d48248874b 0xf7c1e1441d883a 0xff420e8aa9074a 0x180451f43a58cd2) (w 0xe940d489e487bf 0xe9600c800f0cd2 0x10761248a490979 0xe9633483fd0749))))) (q (q (q (q (w 0x10ce29285d10ccd 0x125e0978127077d 0x4d409d803d1501 0x19bc32b44c795ee) (w 0x18dc1a98b4489ef 0xf7428284a886a7 0x302426b840c87bb 0x18ac54885230f26)) (q (w 0x25022e4c1910d86 0x1294250803d0042 0x11c2328c1350276 0x12d2152c2a5054e) (w 0x201232bc3c10786 0x231a33cc8070072 0x1adc2b846b58a36 0xbc417681cf0bde))) (q (q (w 0x1fc46c46b78672 0x1ef41088233163e 0xe401388508e0b 0x7240e6858c8e27) (w 0x1ebc31183f10e93 0x1fbc013854e8f77 0x1ef62e688cc8a9f 0x2e6a375c6eb0a55)) (q (w 0x1224250450d8a1a 0x1fd628289e28fbf 0x172c0e681c7137d 0x7340e382470ade) (w 0x91e1be8aa6838f 0x200e2a384450ca1 0x21f62718161133a 0x279a455c4e1131d)))) (q (q (q (w 0x10bc2a948d98352 0x71e0e387b491e7 0xe7a3dac4f90aa5 0x6345f5439f87e2) (w 0x165450887b891f3 0x2e9a482c1cd0392 0x248e315837912d6 0x1ee42fb8cbd0e91)) (q (w 0x7340e48595038e 0x5c0068817049a 0x241439141c78026 0x5c0068013038e) (w 0x71e23f89bc801b 0xb2a0e4c11b1229 0x251454c41cd8c46 0x161c14b85da849b))) (q (q (w 0xf041e285878b1a 0xb2c0e6800d082a 0x9362cc824c839b 0x1664126861f1531) (w 0x1ca413c872c849b 0x16542028cfd0116 0x73455883c1077e 0x3420884150832)) (q (w 0x932165c59f0e0e 0x2ac41df83c5102e 0x104420a8419039a 0x7361658781001a) (w 0x93629a81a317a5 0xffc165c34f1289 0xf160158402869f 0x1b0c60183470c81)))))) (q (q (q (q (q (w 0x34c07187228833 0x44c08e87228e53 0x1cc03f87228e5b 0x1ee6038883a8e93) (w 0x95a40bc4e50a8d 0x12da482cb8705c2 0x86a48ac45b08ba 0xfdc4e7421b9b0a)) (q (w 0xa742ed43f78c46 0x99412f839c853b 0x24ee2af8836924f 0x8446ca82e119fd) (w 0x25061a282f0927f 0x251a4b5c52d1671 0xf6c6a4840908f2 0x97412d82f092df))) (q (q (w 0x1206229848092f7 0x266655483eb001d 0x230c3c08951130d 0x2d0c61b86231a52) (w 0x368441386170abe 0x10bc64f48c392c2 0x35624a8c4c908a6 0x266425d49a18ba2)) (q (w 0x12445c089b90a6e 0x49432b44bb825a 0x3c232bcadf0256 0x14fc1cd49a38012) (w 0xb040fa49a78cce 0x300c279863e9373 0x85c14f44198832 0xdfc1a4429f86a2)))) (q (q (q (w 0x148c44c49bf86fa 0x231c50084ac939b 0x18741ee8c9e939f 0x12e4265861487bb) (w 0xffa062c0c1018a 0x209c37a83f112a2 0x132e4b083d71086 0x327a2a7c8c30a9d)) (q (w 0x2512461c47317ce 0x25841eb861d0abe 0x26fe1bc89be92a3 0x5e24f1c0650275) (w 0x15944b149e98332 0x14942634565893e 0x21324f8c4e3133a 0xffa426c5cd169a))) (q (q (w 0x27d65c083d71332 0xfc42af82970b19 0xa5e21b85db0c46 0x2c1221bc8a70d39) (w 0x245451248a78102 0xdb61b68664922b 0x26e611a89b90465 0xc3a4fbc3f916b5)) (q (w 0x27ee31382e3024e 0xe02500c6230971 0xa2463888e5067a 0x1b543158665118e) (w 0x444d146d58d7e 0x28dc1a889889347 0xde44ac42bf857e 0xf6424b8a9a92b3))))) (q (q (q (q (w 0x22e608d88b8892f 0x214a4c4c5231621 0x9a41464a0b8b26 0x7c46f428d863a) (w 0x11ec3dc431d8276 0xc4c02981729423 0x10fa50dc2e1028e 0x109c36d443f9202)) (q (w 0x20b2480c4a30942 0x2df2512c84b004e 0x2872515c62507ea 0x31c30a83210182) (w 0x187c16d855f0c4a 0x15bc13b89828643 0x157c10b825703d6 0x5e19080170c3e))) (q (q (w 0x5c16d80c1061d 0x157c51540178c4a 0x3600687c2842f 0x85c1e084150b0d) (w 0x2ee400b855f0c4a 0x1c6200bc00d0abe 0xfe45be4217839a 0x26444c542778c4a)) (q (w 0x85a190c61f19e2 0x1d8a1fcc0d701d2 0x1f5238cc7610072 0x1e123e1c7d30072) (w 0xa524c5c86b136e 0x3392127c5dd049e 0x1c7a14ac48709b6 0xa042f1844d0982)))) (q (q (q (w 0x29b41cb86650cc6 0x18ac57c842b0c76 0x1052140c3391266 0xc8a260c0d501ca) (w 0xc2411a8a1d85c2 0x28b6382808b173a 0x10122e3c0db0b8d 0x28b2519c3c1077e)) (q (w 0x10944724a2d8422 0xe741cc864704fe 0x349a323c9fd14ee 0x176467c49fd862a) (w 0x19a458e45d987d2 0xbfa51bc1a906be 0x1e0251fc2fd19f2 0x97c3204a438932))) (q (q (w 0x231a320c33d072e 0x5e2144c8990512 0xafc05c4a49828e 0x1cb6090872c94a3) (w 0x171a52bc53318f9 0x346d245c781ce 0xf2e30b83ca94cb 0x326a2a6c35b0a99)) (q (w 0xe141a94a67834e 0x69e0d381c686a7 0xc820e3c6271545 0x143c2c84321870e) (w 0x195e31186568b23 0x27f2461c4791185 0x11c2ec49fd8b46 0x4f62d2813c8bb3))))))))) (q (q (q (q (q (q (q (q (w 0xa920d8c1b1057d 0x20c4b742418482 0x90612082aa854b 0x191a155ca870da9) (w 0x2e9c40e42bf94be 0xf4c2044647900e 0xd6c4c387968dab 0x23745ff496f838a)) (q (w 0x844385838319e2 0x32342024383801a 0x294a4c3c21700b2 0xa9406e89d91396) (w 0x22c09f8c53130e 0x261e0dc84850072 0x4fc07e80370f51 0x45c10b40378372))) (q (q (w 0x6e409f8c53006e 0x1ea62cf8892806f 0x270c6c74a718fc6 0x1d410b8a7101a2) (w 0x261c6d080370102 0x34c10b40378072 0xd3a4c3c45707ea 0x157c30f8987191a)) (q (w 0x261e01c8a1908ae 0x314c37984cf042d 0x38c4c3808b1a1a 0x3424e81b9006e) (w 0x2b846928910806f 0x3ec15d821700ee 0x1bcc1fa821311de 0x3410b80771a1a)))) (q (q (q (w 0x27644e38a52899f 0x22224c3c03911df 0x2bbc44b4a538b2a 0x8bc4c2896f041a) (w 0xbd446e825700be 0x79c0e28d0d0a9a 0x30406b89870c3e 0xdc00684cf05be)) (q (w 0x34341fc8986899f 0x3426780090106 0x1bfc6178216899f 0x189467b8d3f0182) (w 0x162c13c89950422 0x23fc37989610af2 0x100a2a6c00d0442 0x1b8423c8c85036e))) (q (q (w 0x20c6a483cf128e 0xedc1e38039003a 0x1fe45e041b78ac6 0x12142508427026e) (w 0x3454360458b9222 0x26ec18b83710d7e 0x33a40bb862b0a52 0x205440788131ac2)) (q (w 0x41c24280390fca 0x32d2370c51b020a 0x112c15546ff801a 0x18ac3708661095a) (w 0x1f9440a8ce909b6 0x162c08381050dfe 0x3dc05d80c10186 0x109c1db81b5036e))))) (q (q (q (q (w 0x158c48884850942 0x127407a80390a9a 0x35820dbc037099e 0x1d641688caf0212) (w 0xedc24280fd1a8a 0x4263cb85631222 0x11244a580010dc5 0x15e40848bc11136)) (q (w 0x1dc43cb875709b6 0x15342b181b70ed6 0xe448884a1084e 0xdc24e80f5090a) (w 0xc6c40a40f5899e 0x42640080390ee2 0x226c00184491295 0x2efa0dbcbc10b16))) (q (q (w 0x9c451583c10196 0x157c5e48d450422 0x89413c40cb801a 0x41c16882ff11be) (w 0x109c26d81b68637 0x41c24284a30942 0xdc6c485631a86 0x28641f0803914e2)) (q (w 0x31ec4e743b781ea 0x741c48217028a 0x3f408281011202 0x128421384db036e) (w 0x270c4888d8f036a 0x5c3128a2b1b42 0x36242b1855f076e 0x28641f0845714e2)))) (q (q (q (w 0x121401c803701ea 0x3d664686b6806f 0x368400b826f1a85 0x115c01c8a7101ea) (w 0x22ea1dbc8a11432 0x6bc28683e30a36 0xf1c6c78945069e 0x368430f89111396)) (q (w 0x157c01c8a71090a 0xedc6c48a1908ae 0x29c445080f5006e 0xede01c80371432) (w 0x3d41f0ca531125 0xfd434888270de6 0x244410b83c7080a 0xdc06f80d101ba))) (q (q (w 0x133e1db808b0072 0xe427689c707c1 0x2ebc0e6454d899e 0x7360f380d31772) (w 0x157c04587790f1e 0x1ff40e688928b17 0x22c01c858b138e 0x15342af84cf076e)) (q (w 0x20540e78704839b 0x20ac3f5865b05e2 0x270c07a877c8b17 0xdc00681cd0b16) (w 0x153426783b70072 0x73601c84cf11de 0x223c11080170211 0x133e01c89d907c2)))))) (q (q (q (q (q (w 0x15366b082cf1aad 0x12c407e81050202 0x1ff40848bc907c6 0x27641f08563099e) (w 0x12143b8888f1096 0x1ffa084c2210072 0x3f408281010a9a 0x20943ad81b70636)) (q (w 0x128407a842709b6 0x158c59184851222 0xedc0e681090af2 0x3d43484101806e) (w 0xedc0e681090202 0x4140db40f5806e 0x2444213856706de 0x1aec53682f105da))) (q (q (w 0x54447f833912fa 0x42401c8b2301ea 0x3d601b83b7039a 0x3f40838cf31329) (w 0x11fc3a341018de6 0x1040c684030dc6 0x136c09b813500be 0x244425083c7084e)) (q (w 0x15e40a88109090a 0x226c22483e30de6 0x3d44b081011782 0xdc1db81cd11fe) (w 0x2b6c21381b6806f 0x121444d89110942 0xfe2020c0370ac6 0x79c66d8355198e)))) (q (q (q (w 0x342768827112e 0x271c08380bf0203 0xedc07a81cd0212 0x2d0c10b41b7806e) (w 0x28ac6ab85ff05c6 0x4042af81b70fca 0x271c02080fd020e 0x3d41db81cd0212)) (q (w 0x2fc3ab4041806e 0x3d41db81cd0f2e 0x32345d240bf806e 0x165430f81e71106) (w 0x2fc020888b0fee 0xde1db80f5006e 0x1282020c5b31751 0x231a05fc48509b6))) (q (q (w 0x149c27340f591ae 0x42624280f48203 0x5140dbc00f042d 0x5040b7431b8292) (w 0x1034293836c82df 0x25221b7cc430e4e 0xede1a1893704c6 0x1c04206862b0831)) (q (w 0x138432143e38d72 0x14cc5f486568833 0x214a224cbe711b2 0x133e43084b18072) (w 0x2072273ccf10615 0x15ca2a6c81b006e 0xc5417e456787b6 0x2445084317862e))))) (q (q (q (q (w 0xd4404781648b17 0x279a1c5c38b116e 0x215235bc53311e6 0x203235cc039004e) (w 0x1ae443146bb8c4e 0x15442398caa8d73 0x1ae4287819d129a 0x14c42968caa8dc3)) (q (w 0x1ae2296c6b90dc2 0x67428646e18a66 0x231a296c52d0dc2 0xe72370c447088a) (w 0x9c3e946e38672 0x14bc3da46ff8fc6 0x63415988e08e03 0x1d1e28689988e0b))) (q (q (w 0x1ed60a484fd09a1 0x1fae24984f90f6d 0x79c0e288dd045d 0x2624010846a8ff3) (w 0x6b4082813b1336 0x137c60e8911026a 0x21dc44785230a86 0x278453841ad806e)) (q (w 0x148c6bc88150cd6 0x6440c2882b0f22 0x21dc3e381ad02fe 0x9c449f41ad806e) (w 0x226e193865a88d7 0x1ff4235881517ea 0xf844ec87c71a1a 0x6b43b88a710116)))) (q (q (q (w 0x8445a880ca88d7 0x11ac41583a1102a 0x21dc4ec83e114e2 0x32e01b866b006e) (w 0x2c5a1d0c1e9046d 0x34dc1f0446b864e 0x228607180d30e2a 0xfcc45081e70b1d)) (q (w 0x22c07180d30e2a 0x39c42e80cb10d6 0x22ee08f8b149143 0x29c246bc2db1251) (w 0x1a5457948a19142 0x121c244840d1786 0x84417948d98be6 0x103451d881685e7))) (q (q (w 0x148664185210a3a 0xc0a40bc5230511 0xc0e3f7873708de 0x1d5c18182c71b41) (w 0x314c02c82168607 0x3112477c13f01ba 0x85412b42a7854e 0x4a466e83131436)) (q (w 0xf6c0418408842b 0xf5604183d48627 0x33606780cd0c29 0x33e0f185c50ae1) (w 0xaac30ac927126d 0x150c60485c909ae 0x64454988171522 0x24da2e4c5230c56))))))) (q (q (q (q (q (q (w 0x2fc4155836d0bc2 0x139426b85230c56 0x151454886bf0e4a 0x15e417b87e90fee) (w 0x139426b85230c56 0x150c09880050ffa 0x27f432148f38a46 0x1f22480c62b12c6)) (q (w 0x1acc09982070452 0x1b4c259803b0c72 0x16b43c0825d04c2 0xaac07583490702) (w 0xbdc3f487f7062a 0x1de406c88990fce 0x97c1038228862b 0x1b4c33e86b304c6))) (q (q (w 0x2c32103c3810da2 0x73c6cf86398c3a 0x16fa114c7c90452 0x1ace36386f90b3a) (w 0xae411481f70c91 0x4cc103823b0d66 0x16b42e884b3020a 0xc5449b85b317e2)) (q (w 0x135c27284e10fda 0x63c40b88991202 0x23cc2bc8523030a 0x1fdc3f482f70b92) (w 0x1f2409880050ffa 0x19ac14f83ae8267 0x14f425587990606 0x1ff45f885cd0712)))) (q (q (q (w 0x5f40994207800a 0x135c27282070e3e 0x2fc440b88991202 0x63c0c287370ef2) (w 0x17243f388f302fe 0xbdc3f487f70a46 0x4c400287fd0af2 0x2f6401a8b3e8267)) (q (w 0x157c5b283d7128a 0x1f242cd87f30c3a 0x93c4d9878082fb 0x2eb45e487eb1456) (w 0x189430e855f188e 0x1fb43fd817d12c2 0x1409987f1006e 0xfc448141338262))) (q (q (w 0x81e2a787fc82fb 0xfc43fe86b51595 0x5f42e6812d0a9e 0x368409987ef0422) (w 0x5f61bd867a8267 0x1d5a114c6171615 0x1f2451681330232 0x1e64099875712b6)) (q (w 0x8ee2fb88ca8267 0x13a419f82bf0a8d 0x1504212863e853f 0x20c1d042b989ca) (w 0x4ce0998826857f 0x4cc3f283070ead 0x1fbc3f8882708ee 0x1572181cda10996))))) (q (q (q (q (w 0xbe41f485f50aca 0x12bc2d788990216 0x1214291899b01ea 0x138431581330fca) (w 0x1ff43f883030fda 0x55414a40f58a9e 0x111c1bf890111ca 0x313c46388990a82)) (q (w 0x1fdc2a182b911aa 0x13844b182650fd2 0x4cc3f2862b0832 0x2f0c21484a482ab) (w 0x258c13287e90fee 0x1f94315841909c2 0x554292851f0266 0x29e442687f28267))) (q (q (w 0x23343fd854f0ffa 0x138407a87ef0266 0x153c3fe83030fda 0x23642c040f58fe2) (w 0x5560c5829e8267 0x2e1214fc1f71425 0x18ec4a880f508f2 0x290c0f94207840e)) (q (w 0x30dc46185870626 0x1fb401b87ef0c46 0x36844b0855f040e 0x1e02103c82701ea) (w 0x2eb43f583dd092a 0xfd43f780370fda 0x36844b083f107da 0x3d6413820701ea)))) (q (q (q (w 0x2f0a103c0d30e45 0x227c3308341088e 0x17b424384210cb6 0x138c2a08967094a) (w 0x38c584820685f3 0x218410987f8840f 0x16542cc87d510c6 0x38c39187af0b3e)) (q (w 0x2ac2181c86901a6 0x3d2189c9e51a8e 0x71407a43159322 0x13ec2858ab08743) (w 0xf761af80f4875f 0x1282212c4271301 0x111e27786430bda 0x8dc02680db0e29))) (q (q (w 0x71446e80ef0ff2 0x276401387c703ce 0x3fc57641c5804e 0x132e271885c88ef) (w 0x12c22a7c0171429 0x6441ce44b1804e 0x14e429b8a988abb 0x239468a8aaa8acb)) (q (w 0x160644c8663089a 0x166e44f8b131785 0x17261f884970809 0x11629185af0089) (w 0x2c1c088c111042d 0x21ac065885c8d67 0x160e2c18c588d6b 0x85a369c4e10941)))))) (q (q (q (q (q (w 0x1c5607586f981b2 0x141c5c0854915a1 0x2b5a2a4c66907fa 0xf5c5e885130c06) (w 0x2b2301c4911086 0x65437088c7089e 0x13ac2708c33135a 0x8c6b084a5090e)) (q (w 0x4012831d003e 0x1b1c3df82b50006 0x1b0433e86a90d46 0x237c32d83310d7a) (w 0xb444db8201076e 0x1fac5108ad08403 0x2f0c43a841f0a12 0x4042bf85230a52))) (q (q (w 0x180c4348107187a 0x1bcc4ef820110b6 0x221c1db88471116 0xb444db8cad0f1e) (w 0x14bc3da41019126 0xad607582168403 0x402227c8d10e29 0x31fc09a41018442)) (q (w 0xb441978185063a 0xdfc574457f84c2 0x2b942be82468c07 0x196c2bf86031ace) (w 0xb44423888b11be 0x1ecc568457f8c76 0x6a439bc3fd0492 0xe442d47578cd2)))) (q (q (q (w 0x226c3ab4779804e 0x15fc43a877910d2 0x221c1c9810113be 0x15a44bc410188ae) (w 0x73c2d984a5078e 0x224c27088df131e 0x142a488688aff 0x2b422a4c13105d2)) (q (w 0x155c3a884790e02 0x26dc3c781b50a12 0x152616885491126 0x216c01b844910d1) (w 0x12ca224c00d0a92 0xdf4361836f0b5a 0x226420f83b706fe 0x14bc4348ad1020e))) (q (q (w 0x19a444985330a6a 0x14be28d88471116 0x128456884411865 0x196c3c781b50a1a) (w 0x1bd4241885b136e 0x188c1f88be7096a 0x152616888471116 0x12a406c8051077d)) (q (w 0x5242fc817702f2 0x288456884930402 0x1e3c28480eb0a1a 0x6a417e89b706e2) (w 0x21a4083803710b6 0x19a429788930a92 0x15e4168800d0892 0xc5c1418d6680a3))))) (q (q (q (q (w 0xd2a0bcc2ff05fa 0x28e43668ac5189e 0x1284213802502f2 0x98416889670946) (w 0x4d40c281788893 0xbe4439889e8a5f 0x120c25f851b189e 0x3f454d885b0892)) (q (w 0x21a431183f10a5e 0x18ec00288df0cb6 0xb4417488471116 0x15fc42d44498262) (w 0x3f408388691536 0x2f5465683ac8a5f 0x14bc17e83711126 0x226c16883930892))) (q (q (w 0x14443a84490cd6 0x1bca028c3930202 0x10a438d410196c2 0x196c1a282ea8893) (w 0xbae028876f1126 0x942b4803b0db5 0x129410b84890852 0x37446f86d3131e)) (q (w 0x309a01dc4e101a2 0xec42d442983fe 0x196c1a2878f05d6 0xee028876f1126) (w 0x2b9412385d50265 0x9843018d670632 0x211c44583930267 0x54c20f87790c76)))) (q (q (q (w 0x2314307858685d7 0xbac443862307e2 0xe4c0a9817901fa 0x1de4434863b1116) (w 0x46c46242eb881e 0xf9a297c9670906 0xb4445682ff0506 0x12dc28d82f88507)) (q (w 0x23921f3c8471116 0x221c2a4c6030baa 0x259c2f684870a5e 0x984175878f065e) (w 0x222c20f88df0cb6 0x1de443482d1108e 0x353443f42eb8ede 0x152428d83c91672))) (q (q (w 0x3f41f3899905f2 0xf1c01288870506 0x73c130832f0a5e 0x12942f68489090e) (w 0x138c4b388df0cb6 0xb44423888b001a 0x12e2141c77910d2 0xf2428d887f1a9a)) (q (w 0x12946388483078e 0x180c26f8d670942 0x73c43488470266 0x222c168817901fa) (w 0x1f840fc8d668267 0x85c28d81c118e2 0x221c3d688c515be 0x5e407e80dd0266)))))))) (q (q (q (q (q (q (w 0x21a4168888b001a 0x237c32d878f0ede 0x1dbc14187790c76 0x61a099c39305d6) (w 0xf5c37941c1823e 0x10042298ad08507 0xfcc25b8283014a 0x70454d818700ea)) (q (w 0x21a4099885b1702 0x14401d876f0ef2 0x23bc04584568077 0xfc44498b990f1e) (w 0x29643a81b9048a 0x1fac0c383f50de5 0x3412684c08267 0x1d420441c181c2))) (q (q (w 0x2b4423c83d1030e 0x73442d81330382 0x29643a80a510d2 0x1e3a099cc4d030d) (w 0x4545cc821701ba 0x9145078893023e 0x4cc42d803710d2 0x72443441158ede)) (q (w 0x21d43b780a5006e 0x1424496878e8267 0x224c0dc8a2109a6 0x322433488930c56) (w 0x100403a81868383 0x704568847907a2 0x29408a813310b6 0x1443b7803b10ea)))) (q (q (q (w 0x34c45d82168077 0x734471405181c6 0x3d40dc805110d2 0xdc077885a814b) (w 0x45406d8216822b 0xec07a803710b6 0xd7c3348736822b 0x2bdc38e85be8267)) (q (w 0x17cc3018aed0d86 0xccc25284a1084a 0x18ac4c7844704ca 0x35c443878f09de) (w 0x2ec06d885b0016 0x224c3b788471116 0x180c57640bb8266 0x120c244839f110e))) (q (q (w 0x99419984a10be6 0x211c445898f088e 0x13bc3b78217003a 0xfe442d88930f1e) (w 0x2ec10b80ef0266 0x29407a811510d2 0x179443f40bb8076 0x2f0c0bd85bb0096)) (q (w 0xd1c3318bed06e2 0x190c4b1878f0b9a 0x29c269850908c6 0x11041f78a210a6a) (w 0x211c4458ad1123a 0x224c315803710b6 0x6043c740a78ef2 0x11fc076874b026a))))) (q (q (q (q (w 0x41c5ec80a70e1a 0x45601b885b0c42 0x29c28d85050aa1 0x120c24984af123a) (w 0x41c01b885b022a 0x3d405d8b9710d2 0x6a401d80a50ede 0x29e6008874814b)) (q (w 0x21a43bc8893014a 0xf5c2af834e8177 0x1e3a08aca1908ae 0x3d43b780ed0146) (w 0x29443a88690076 0x1aca099c0bb10b6 0x238c09941c181c6 0x14205dc03b0176))) (q (q (w 0x146c2a141338342 0x134c3c788d1030a 0x36c42180ed042e 0x1bca0e6c0ef142a) (w 0x3434095824d9536 0x3d4077864f042e 0x7343f080db001a 0x3d4099876f10ea)) (q (w 0x224c223878e839b 0xa0e193835f06ba 0x1d2c21a818f1119 0x186c28b858b0cb2) (w 0x14e429b866b15a2 0x234409583df0a36 0x341fc8d6f07e6 0xbae43a81330ede)))) (q (q (q (w 0x17c1e38d0d0201 0x614006813b145e 0xa0c3f082eb0f1e 0x21d407a81330ede) (w 0x29405d81cd10b6 0x12245c841018076 0x28bc09c80670a8e 0xa0e0c284e312ce)) (q (w 0x52175c8fd042d 0x1d2c29c85370b16 0x1e3c1fc8d7711a2 0x40450a85630506) (w 0x4cc3b781cd10b6 0x21d401d80f50176 0x10846354101814a 0x3fc0818065090e))) (q (q (w 0x259c517899d0a8e 0x216c27181350276 0x32b40d2874b039a 0x222c1c9810102fe) (w 0x3d4099876f108e 0x29443a80bb0076 0x10840818c6a8077 0x4ec24484870042)) (q (w 0x28bc4ce81350a8e 0x2960c284e312ce 0x131a05dc4450a8d 0x34343794101957e) (w 0x7360458d0c8267 0x85a141c3830de5 0x12643e842f985c6 0x27cc10b82e30f5a)))))) (q (q (q (q (w 0xcce09088bb1066 0x61a141c2831431 0x29c44941879682 0x21a40c3885b0ef2) (w 0x115a053c1a10666 0xd1e1c4830d0c4a 0x6b63bc8c010359 0x35dc176846b0e95)) (q (w 0x1f8443a8389001a 0x3d41a382e1059e 0x29c3b7834705b6 0x267c1a8878e859f) (w 0x19ac2918a23075a 0x21d43bc8893001a 0x1d2c03481e4868f 0x264466d828280d3))) (q (q (w 0x216a1a7c00d01ea 0x189c05e89670976 0x224c3bc8869000e 0x194030813517aa) (w 0x204c423800d03ca 0x32b40d2874b02fe 0x796409834f0726 0x7921a7c7791125)) (q (w 0x19aa0f2c813130a 0xb041d483b106c6 0xd1c4348627120a 0xb3c0f28985001a) (w 0x29c3b7838910ea 0x343414141e59026 0x115a167c00d0c9e 0xb3e16787e10a9e)))) (q (q (q (w 0x216a0d6c1ad0edd 0x2f543c781ad01d6 0x1de444982cf01ea 0x4a40918869042e) (w 0x204c05381e5025a 0x52456840a790ea 0x52604d858b02e6 0x6b60bb845f02e5)) (q (w 0x2bea053c03b014d 0x24dc0ea86710856 0x250403189331916 0x2572031c0f5068a) (w 0xdc42d83d908fe 0x3be07780f483ab 0x3ac3c781d500d1 0x18a034c03710b6))) (w 0x26dc4a082d503a6 0x18e07a8893108e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1139537711398584407),(3,25994340335139282386731012),(5,127008694263955),(6,163),(7,119860593524869),(10,119860593524871),(11,127008962437301),(12,119860593524883),(13,702641815212294172),(19,16980287575),(22,13960265861),(23,8117414157133615939717),(24,139103321989303),(25,108313439240333),(27,15100207189),(28,16979255381),(29,12952928311),(32,1099005318040944749),(34,309517050119137546082376630348),(40,118209648001177),(41,113260906021007),(49,76168967968039163218075673),(51,22542136057861),(52,8301633873498228465689),(54,277330607474187983474303238160),(55,779215654804922503),(60,1010193228122421062063626649629),(61,1139537711398125655),(74,33551602663466231138934790),(76,1216014784571498502),(81,436896996301971481),(82,32040113270980228684161049),(83,15033966704),(88,18777495598732707710884520402922766365),(93,436901396831920160),(95,68725584355413),(98,74357940935341591244718227),(100,12885426217),(101,138546787311701),(102,5071211541165059901782640270147739),(103,1031437027764445353),(119,14295277620),(122,1474612),(125,130857387475110),(128,32040260898990309553471513),(132,563006584579088469),(136,84122774061188),(138,1135041260811763880),(153,8486371568151621288072),(156,247720521641435143),(158,33854018585804027250196524),(161,88255274473445787856863236),(164,510088726065673619345895383152),(165,9445872497405590012092),(166,1153060607929073883),(167,15302574166),(168,15302393920),(170,37782510936674313209126941),(171,8523220012051395698710),(173,1108010317802823878),(175,14905478176593689354272),(176,508960089374457885),(177,8154397743112306958472),(179,125358687789142),(180,122060220711095),(182,67405289081771745413832844),(183,85232664893616318113349650),(184,959359089874632732),(188,2515281253486199497524266913726486),(190,14352044306644888666156),(195,959367336682528880),(207,88520953921552),(211,123709823836305),(213,1031448573777313925),(214,932349587209011350),(216,66498041319243261519470732),(219,981897982155833478),(221,126458199416918),(222,262463237818372264577114095620),(223,144296340263207871467024375518977994047492),(224,99516540985495),(225,1108012517094178982),(226,7859182269645496221783),(227,968378385771675814),(228,123709488152729),(229,74357461319966529617059902),(230,8449478080004202184857),(237,55528894382085),(238,10773348923201055662084),(247,1139528366354497600),(248,810742502202318980),(249,1108009217821393103),(250,1026919682631049348),(252,30240126918697),(253,959359082291232792),(256,1126023616599310493),(258,10847144907794660253702),(259,963869836328443990),(266,40877939499904373259731064315926675591),(267,9798992004),(269,74357461319984127709347991),(270,1035923583082487942),(271,1035927981732978822),(273,1139537714687279268),(276,9335178527112722612397),(277,30226355516597670351446041),(284,1013415480079679516),(285,1112510068535476429),(288,18611342099260499994968268333807779889),(289,1806001728584532012),(290,1139534415212847257),(291,7382458423),(292,1153045214095073440),(293,15369674915),(294,125358755717270),(295,1135045110847455431),(296,1040379346839592985),(297,1153027620096721041),(298,123707340300424),(299,102266259734690),(311,1040379347040919577),(312,1040457420823257257),(315,1040455773166428295),(316,3763527634444456624153),(318,3691388975),(320,4612145421877625995317),(321,125357279076533),(324,8389378095),(326,105016045478050),(328,8522819148252306530326),(329,1107986125795221654),(330,563001636575420442),(331,131407009210574),(332,67102983767830900373586054),(334,16040706191),(335,127008962699303),(337,35737282355232),(338,1135033015279624325),(339,4169401045560502640665),(341,309513422898871268334912380982),(342,2515281262251981731506388558430236),(346,117108525645958),(348,563017030140936269),(351,125905893924997),(357,9298258017367942111428),(358,7181353014),(371,35737685041184),(373,1108003719927185540),(377,1040437629076971656),(380,100617327526020),(385,963876435277324374),(387,1040384846075453465),(388,104465886920854),(392,1107989974220185750),(393,77380587521265141942583382),(394,869298643609600052),(395,33539064520726),(397,927853683961716870),(398,247727118711201797),(399,981889732597473426),(400,8449478085502700003490),(401,105015844151461),(402,270245116848054277),(409,118209782218905),(420,262462633392378466706752110620),(422,307041168527758110209454997532),(423,8322416727),(424,869298643609600157),(425,1139516821147631763),(426,851279847053607069),(427,1139514621721690274),(428,9003042556540749717573),(432,10773348923201055662093),(435,7084401004151520624668),(438,13503566162689428013134),(439,1010192925890988672556984795202),(441,14905446628856175190060),(453,544751955003749634081444544657),(456,3800421126440300519446),(458,14362001449),(464,1031430430090666036),(465,508960088569397265),(466,9335065929424517562561),(467,126459139588160),(469,999917328736501895),(471,9335065932723589333078),(473,116011228913830),(474,548888),(475,68723168157741),(476,262474421489161483201370275844),(478,224307217989731),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,936857587298902149),(485,139103590695117),(487,1459221259950268420),(490,114362967990405),(494,139101174472756),(496,16913318012),(497,170159960956082823346942273597896275738670),(498,58337607546889627984175259),(500,1468229558850871302),(507,1040455223410835663),(508,12147990662),(509,13960249479),(510,1153060607929049303),(518,15053020595190753755202),(520,923326993851793540),(522,932334193106534532),(524,563017030140862524),(525,1153045214095073473),(526,1153045214095073305),(530,68727664648261),(532,30240126918663),(534,1076480171736342663),(537,62128917176382),(539,495431697299857430),(540,130307430523052),(541,1040432131183132807),(542,1040384846075510839),(543,40546241087151246336802813209816236200),(545,436896998315532313),(547,68725181480989),(548,4132561619850535206916),(551,122060220833949),(555,1884328),(556,1004419828852318341),(563,633901772974222057192153088024),(564,436900846203306001),(566,563003284902903825),(568,277330608654923736974124138512),(571,144296838723706290810476723457673614516228),(576,1008928926104912016),(582,51682885181459),(583,14351972260597132320786),(587,8523364153084907806882),(589,126459139850336),(600,139103522553943),(603,122060220711062),(605,9335160505017161932962),(606,123709488226454),(610,14757823148216879308818),(613,9298113844446847803421),(614,86321931534420),(615,1139536064413335652),(620,1108003718585311410),(627,74356059173768746019111074),(630,15436316700),(635,9335115473969160388796),(646,1013431975707672733),(656,1010196855158174857030407831584),(662,1139537164662710374),(669,56631359135831),(678,1013427578131185728),(686,436884902009765913),(688,15436906723),(690,1026943325017047140),(691,1099004218327728261),(696,129757741613220),(699,1823994134176776196),(701,65894242622850079749456006),(704,170161456398450072011575910210939197538348),(705,33551491960482140067782681),(706,50583239622709),(707,1108012517094441158),(711,125358554267784),(712,9335151503314122981533),(717,2292174756914044807241926277783596),(725,436896996973273113),(726,8389255239),(727,68725315878991),(728,76472970819349933955915945),(734,563017030409134125),(739,117110136160280),(740,8523364153083968110728),(741,138554371571884),(746,67077122302031),(748,3763487110844574400551),(749,16040706222),(750,16040648878),(765,14905446628855973748768),(766,126458199195689),(769,56628540227631),(771,135802303979684),(772,1013431976714281105),(778,562985691576115232),(788,51683154124822),(796,1062976521022120100),(800,563017027993190445),(802,68726725247036),(803,7896071254737473208368),(804,1040432130377392215),(805,125356539822121),(806,6107619350),(807,92918531563632),(808,32039928803546090067722265),(811,1040453574143000708),(813,4026982453),(824,1751936540138848260),(825,869298094457880736),(826,1769950938648330244),(827,1787965337157812228),(828,1139528367697477686),(829,1751958533056086060),(830,1769972931565568044),(831,3318039),(832,1842008532686258180),(833,51682885427219),(834,19948751844240868136501252),(835,3318025),(836,68726725025851),(837,3318031),(839,3252503),(840,15436611648),(841,126458064961577),(842,3350807),(843,15033229408),(845,3318043),(846,67077591801911),(849,3318049),(851,3219749),(852,3252517),(854,3186983),(856,3252519),(857,87971199115396),(858,138552828133500),(859,1153045214095057056),(860,139103657705574),(861,1112515566226948150),(862,1783483730447679532),(863,14942340130748496445506),(864,1819512527466643500),(865,1842030525603495980),(871,307041168638452088749129302044),(873,68725986992210),(874,125908041703560),(875,3350847),(876,1139514613868953628),(878,3252549),(879,3318085),(880,8389271631),(881,562985691106377760),(882,3318087),(884,14647120165776485146642),(885,262472306053458114634320543810),(886,14610298737421724516418),(887,292766964148019217),(888,15052948535398095282194),(889,1884388),(890,127008492937429),(891,869299194304995473),(892,117108525547652),(893,3252585),(894,3318109),(895,756672912958324776),(896,1153045214363558048),(898,508942495711961105),(899,756685010740740136),(901,1040435979809628329),(904,954843394345042004),(905,139103254085719),(906,14295474310),(907,277331515939669825596911108140),(908,1139528367697231896),(911,2271904730338006202848682145497134),(912,3006759),(913,963850593599782998),(916,963869836328353878),(917,1035908187637710950),(918,824242854582845526),(921,508960089911697440),(931,557140121105158535093331165341),(932,7895967656007152246870),(936,1153045214430617760),(937,126458065199188),(942,99516071067732),(943,1008886589873487968),(950,563017029469773901),(953,105181121517887267174752284),(956,16979460183),(966,77380587498728999716487330),(969,436899747228819481),(971,15436283928),(973,77380587606841232384024780),(975,8264843959344669401113),(977,1153060604975915181),(978,1040449725516931225),(979,8523265057398753345686),(980,16912449577),(982,127008022667411),(987,125908847075538),(988,936836693155217543),(989,15503482966),(990,16040042558),(991,10773348929249242054660),(992,1139536611954204808),(993,1139528367697362984),(994,68726255427661),(1004,302088502893881115386365616172),(1007,6174711827),(1013,125909182669013),(1018,1153045213960839328),(1024,1491011),(1025,262472608284922024940978569241),(1032,932333093527847048),(1035,68725987008559),(1036,508960090515693600),(1047,125908377272456),(1049,92919471218838),(1051,1040455772025577638),(1053,7674566190327542120583),(1055,9335061429123893952540),(1056,125358688239702),(1057,125908847091925),(1058,15436906537),(1060,959359089875402792),(1068,125357210992681),(1075,14362673238),(1086,34156065550752795857231897),(1090,11073413173),(1096,563009883046584356),(1098,15436873824),(1099,15436529718),(1100,8389378110),(1102,563009333223923780),(1104,138550613057660),(1105,47832447057945),(1106,67077793439806),(1107,950348592085876873),(1108,9445872513898264404125),(1109,68726725288021),(1110,34088551882774),(1111,9335047913926496157736),(1112,84122774044758),(1113,9445746396615620960409),(1114,123705327009928),(1115,106115691282594),(1116,118210453250184),(1117,118208238657671),(1118,689133215487361088),(1119,7932847631706153353351),(1120,68311392817365298125914152),(1122,127008023134358),(1123,8389509214),(1124,60479448473622),(1126,8389509182),(1127,15089914069593136472110),(1128,14899929223),(1129,67076518060087),(1130,68725785501751),(1131,968374537346662550),(1133,1153045214564942031),(1134,869296994543542434),(1135,3691421732),(1136,35737819283488),(1137,84120156405812),(1138,262470492037476332793191841836),(1139,968383332164452484),(1140,810733705035440260),(1141,105561505751093),(1142,855784545856987271),(1144,9445872513898734067869),(1146,5192923325414011220622115417260184),(1147,13758939272),(1148,35736879570961),(1149,1153060607593439420),(1150,135254360342663),(1151,15302066200),(1152,37782326352131738525089820),(1154,74356059173766546995822742),(1155,30226281806182569916547076),(1156,9297843613625530097688),(1157,65894242622850078675615876),(1158,7822144650911939199040),(1159,127005875118215),(1161,1031448024155627655),(1162,8191322756459667832977),(1163,6510305342),(1164,116010759012502),(1165,6308741171),(1166,123709689569415),(1167,5704810547),(1168,1139536614974136484),(1169,563012080190849079),(1170,1040440376714575934),(1173,118208439959606),(1175,563017030140600349),(1176,436884901674262557),(1177,8389361724),(1178,135254628819094),(1179,8389492796),(1180,35737819299878),(1181,1040457421293019302),(1182,53332153090118),(1184,68723033800733),(1185,6752237998240103989380),(1186,9298258017367942070468),(1188,32989040255012),(1189,32040223973969267557703684),(1190,139102919516317),(1191,127005875339414),(1193,34088551882790),(1194,8191286718314249896081),(1195,67102467358087024095707278),(1196,436884901674164241),(1199,14905446627756126617644),(1201,8389492828),(1202,35737819324454),(1203,53332018872349),(1204,563017031214440493),(1205,1108009218089869462),(1206,1153027619291414685),(1208,114905475416096),(1209,6174711859),(1210,50583239565348),(1211,8486204919017993150497),(1213,3557171245),(1215,10133700633),(1217,1098981675453816996),(1218,869295345141883030),(1220,53332153065504),(1221,9298122869237550063666),(1222,495447640419770401),(1223,68726725247061),(1225,68725651431484),(1226,15302311990),(1227,13221142610),(1228,981902929958592674),(1231,563003286043729945),(1232,20771479621279251839931340023090495532),(1233,98966516727943),(1234,515041091276020755919761637440),(1235,4058720596511609569328),(1236,6715317457704702353462),(1237,30240126844950),(1239,62870636653085369849487502),(1240,963862685744357416),(1241,75566940623001156706558099),(1242,8523260544995784310824),(1243,68723033915421),(1244,68915892971987167645597828),(1245,563017031214342189),(1246,1013430876867526816),(1247,32038858784290777862602780),(1248,562985690770677785),(1249,68725181423645),(1250,9445687834975312445456),(1251,68725315903517),(1252,563003286044024861),(1253,68725181661213),(1254,68725987008574),(1256,1108009218089869510),(1257,135254360244371),(1258,118210789040275),(1259,74356280534697629862477956),(1260,16913301628),(1261,15302557780),(1262,55529028624425),(1265,17593863905285),(1266,1153060607928934560),(1268,8191210138978240045198),(1269,563017031214735420),(1270,5756068777312087449624),(1271,7932991765037983121540),(1272,32040260898986457705979929),(1274,76473007681313984837451938),(1275,1040449725516660871),(1276,1040435979809603759),(1277,118209782268051),(1279,9224227824150620029085),(1280,1040453574143393942),(1281,126458065182804),(1282,1108012517093875847),(1283,124807187701924),(1284,563012082741289047),(1285,125358553489492),(1286,55529699713069),(1289,127008962699430),(1290,1867817),(1291,9076622340863510519943),(1292,1867944),(1294,860288146155643045),(1295,127007552766087),(1296,123709823770784),(1298,68175560081475),(1299,15302656096),(1300,1139516821281816738),(1301,127008761110663),(1303,53332018757661),(1304,968379483134885942),(1305,729663413110751364),(1306,46733808074805),(1307,1139534413736353954),(1308,14647012062339038109700),(1310,7822234725106060394580),(1311,88859811125191751070040070),(1312,7121262956098378498064),(1314,34088551653395),(1315,118210453495989),(1316,8191210155471317213326),(1317,53332421550148),(1318,53332421115933),(1319,53332421550112),(1320,4462645154196358473610754666889352),(1322,88514981232656),(1323,123709488275639),(1324,936862535100989575),(1325,139102516822221),(1326,981897982156210240),(1327,8389484636),(1328,7674638256169058181253),(1329,1013432525530955888),(1330,9335092958717990576297),(1331,1013423728363749521),(1332,55528894382121),(1333,563003285440167968),(1335,68727060865084),(1336,16912810108),(1337,441397847553171511),(1338,118211393142934),(1339,68725651284027),(1340,68727060865116),(1341,8187682863),(1342,1107986124788383891),(1343,6308634671),(1345,1139516820879220900),(1347,876638),(1349,6308765755),(1351,130857387704535),(1352,67076719501344),(1353,68723839295520),(1355,227806962269875444903082770436),(1357,127008023158934),(1358,35737349513248),(1362,67076719501374),(1367,14905446628855839596585),(1370,118211594346631),(1371,959381083598143624),(1372,2150168177918171692144604718940204),(1373,135252212474006),(1374,127008023117960),(1376,563017030140698653),(1377,14942340134597927993410),(1378,14610298741271156064322),(1379,1004420928095387712),(1380,1040432131183337622),(1381,8523395679381877997718),(1382,9297978721614351212598),(1383,117110136160284),(1384,119860593524848),(1385,959376134184910982),(1386,127008492937366),(1388,1026937276561686660),(1389,6376087637),(1390,122060220588167),(1392,16040730798),(1394,33539064520742),(1397,463906499438460975),(1401,84023517582450822507331602),(1403,55531511914501),(1404,563017030878896181),(1406,436900846606229533),(1408,140752589545632),(1411,10738671751),(1415,959366237707616296),(1417,62128715882575),(1419,7121298999747663904913),(1424,15301746755),(1425,696387),(1428,116560313417863),(1429,35737819324438),(1430,1098999269653364869),(1431,53328260309014),(1432,53330676228118),(1433,15033098307),(1434,549493036112338997),(1435,391848905400557593),(1436,1108007568822427798),(1438,1736771),(1440,100616052613255),(1441,1099005318040723589),(1444,7932955736241568268438),(1445,6510272579),(1446,130857387729111),(1450,14227767337),(1452,35737819324445),(1457,1107986125593821337),(1458,127008962683044),(1459,129757741752484),(1460,1108003719927685270),(1462,92919739514929),(1464,127008023093384),(1466,563017029335531597),(1467,16040845486),(1468,9076798001593970114695),(1471,563003285574262839),(1472,139102651064525),(1473,508960090515251217),(1476,118211258417287),(1478,14430101639),(1482,292768064666312729),(1483,15101255815),(1484,68723168157725),(1487,68727060881470),(1488,123708817047688),(1491,35738154885168),(1493,1004416529646256264),(1497,423386197419933718),(1499,1139536613564719249),(1500,125909249466501),(1501,16040706225),(1502,106115154362518),(1503,1040435979809603750),(1505,262470492037476332793527459884),(1506,563003286044188704),(1507,7181320242),(1509,981897982155882520),(1511,104465886920857),(1514,68725986730013),(1516,1099002018432434381),(1519,122060220457095),(1520,122060220211335),(1523,127008694296791),(1524,123709689569413),(1528,68726859505751),(1534,508960090515283985),(1536,68725987008597),(1537,309519165997544756919495245870),(1538,262472003526792244406432153644),(1539,4027015221),(1540,53332622811168),(1542,126459139506230),(1545,7896165820435117408342),(1547,1040457420286312617),(1548,106113677393944),(1549,67102504278595670371442823),(1552,1008926177124515936),(1554,9335047910074916995096),(1556,122060220588179),(1557,9002970490153370960005),(1560,1062975419295572101),(1561,2535563671855448907461402873487413),(1564,13503521126143398363185),(1565,117111948624005),(1568,16912310364),(1570,436884902143983641),(1574,12953264263),(1575,6308716599),(1577,87971199082632),(1579,423386197419933721),(1580,436896997308817433),(1582,7305658333200229924999),(1584,1040435979809628313),(1585,262473513614020486333089488900),(1588,563003285440045109),(1590,45634095079462),(1591,563012082741026871),(1593,2535576054278599099717986134999084),(1595,100616455266367),(1596,2150098843603716468584700197396484),(1600,34088820334630),(1603,68727060881502),(1607,262474118076930293647676858374),(1608,105007723020320),(1609,1819512527936544812),(1610,8265082710607388680327),(1611,2662693),(1612,1319609671501783044),(1616,104465886920839),(1621,1035947774888738918),(1624,106113677393948),(1628,981897982156013608),(1631,32040297805993102333558828),(1632,14905446628856040955950),(1633,6198808639032118452264),(1634,5756032705080064180249),(1636,9335151509363719110844),(1637,35736074264598),(1638,88520954478620),(1640,702645111263600673),(1642,936857587298918535),(1645,1031427681043259561),(1646,105015642783906),(1647,981897982155915292),(1649,815235104430587928),(1653,15089945617330784911409),(1655,126458870956128),(1656,869299743725289634),(1657,1040432131384615062),(1659,127005875314838),(1661,125354794885148),(1664,125355601133596),(1665,869294794445946934),(1666,126454306512924),(1668,104465886945415),(1671,1376359),(1673,1008906931979452512),(1674,67077793103919),(1675,100617059377302),(1676,15033172009),(1677,14905532223640260059189),(1678,67074571862063),(1679,105015642824869),(1681,88255274419400942389862404),(1688,10469318684),(1690,12214255657),(1693,67074370428967),(1694,19948751938817560292696068),(1696,8264843975289668870229),(1700,129757741392005),(1701,382838957232398341),(1705,1135007721545826428),(1708,2535563671855448907461402672087084),(1709,508960090381033489),(1716,307041168638461097597651427356),(1719,9445602263832808669341),(1723,53329065615377),(1724,423386199433338905),(1726,62870636653088118829883534),(1727,55531042127909),(1731,10200883224),(1732,11275534360),(1733,125359358738473),(1742,125354526449688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690333 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x183c21f85c50429 0x2b4448e86050c26 0x1fac30e83d70f6e 0x52450c8509001a) (w 0x36451082170252 0x6d428482210712 0xdc42d80630f1e 0x3352031c8130062)) (q (w 0x164200414980b6 0x24740a483090096 0x21fc19087eb07ae 0x3406d82170b3a) (w 0x1a4031803710b6 0x231422b40599026 0x18745ec8ad080c7 0x12440f98a150fd6))) (q (q (w 0x88422b40698c4e 0x7561f8802c836b 0x12f20f2c479036a 0x115a0f9cad1025a) (w 0x8840f281f317ce 0x4bc093821683cb 0x88424c806283e7 0x2d244cb814880c7)) (q (w 0x146c315866506e2 0x2ad456e86130906 0x2b4423c8063042e 0x7940f984bd12d6) (w 0x21a4313806910b6 0x204c018889300b2 0x1bcc1e980ce80b3 0x25ac4c28999120a)))) (q (q (q (w 0x189c0f98cf713de 0x298c0bb4063801a 0x2f640d480c3035a 0xb8c18685f7092a) (w 0x216c184820f042e 0x18c4348389006e 0x33e3f080c100d3 0x3b428487b71371)) (q (w 0x83c1d9803710b6 0x18e03188690712 0x18c474870b0265 0x3406782170c9e) (w 0x1f8403483890262 0xc415286f280c7 0x1f84031808305e6 0x216a02cc81300b2))) (q (q (w 0xccc4348037030e 0x1643b740638372 0xec40980a700c6 0x1d8401b87628077) (w 0x1e1401b878280b3 0x134025830880c7 0x218c01b885480d3 0x33e07680f4814f)) (q (w 0xd0c49b826305e1 0x1ad40e28a7081db 0x22843b8413390d6 0x138427487828293) (w 0x6b64cc84be830f 0xab20e2c0290829 0x1c4c42f41e59812 0x98e31384ba842b))))) (q (q (q (q (w 0x31ca152c4b110c1 0x1b441c042ad89ca 0xca460342cf8cfa 0xa8c66085fa85e7) (w 0xcce29b8bca8643 0x217a1a3c5ef15f1 0x2b0c0af435f8072 0xe0e09589f686c7)) (q (w 0xbb21cfc33d0d85 0xe43c24347868e 0xec41443b18f06 0xf261c48ca08767) (w 0x28f21efc9c90ef5 0x32a1f3c78301d2 0x18a21f7c0391802 0xddc15344158a3a))) (q (q (w 0xbdc40085210d86 0x10b420342a78322 0x2b2a1bbc40501f6 0x2cac4b280fd03ee) (w 0xd7e1af8850883f 0x29d20e4c3f10391 0x138453c442d8236 0x10fe5028a1e886b)) (q (w 0xb2229c55f0795 0x11cc52e445f97d2 0x24742bd446388f2 0x1012235c47908e6) (w 0x242a258c3f5140a 0x330c3f1400f801e 0x12c02b83768977 0xdde25d87cc80af)))) (q (q (q (w 0x12ee40e833f0f09 0x2dc059826b012d 0x6400a81b6812f 0x56c10d84b68167) (w 0x206c01c881c82b7 0x9ae00a800e836f 0x27c2260c5d11805 0x145c05944c7830a)) (q (w 0x144405945038a06 0x6a435b451189fe 0x134406183be8a2f 0x2ca061c4a9165a) (w 0x68c0e043bf88f2 0xa620e0c0f5116a 0x69c2868a210636 0xb410b4299972e))) (q (q (w 0x14760c18cc489a3 0x1024290c49508d5 0x14be1eb87eb0f6e 0x15264cc85391229) (w 0x3d22a7c26d1861 0x104c3cd457b86ba 0xb741c289fe8aff 0x13fc2bf438586ba)) (q (w 0x3d407387548aff 0x16fe5cc899f0b17 0xc9c1ae865b01e9 0x11cc3f58cb886bb) (w 0x10b22f2ca1908f2 0x3f4462442d87d6 0x17ee2b484a48bf3 0xaae44c8bc30555)))))) (q (q (q (q (q (w 0x18d429b88d10185 0x1f542488b811972 0x1f8c37f88af0c32 0x1f6a061c7d30f2a) (w 0x1f8408d8a9b0b2a 0x18a44d885be8c53 0x21222dfc0e10eee 0x6842df87cb1682)) (q (w 0x1cd419382528b7f 0x18ac3ca8d5b0c86 0x1f8431d853d0cd6 0x2862129c5bf0eaa) (w 0x94c26986299086 0x1054023809484a7 0x31645f88c870572 0x1f544d8810718ae))) (q (q (w 0x94c31587e10fba 0x11e2df87550f96 0x25622b812d1535 0x36448780eb0e0d) (w 0x321c39a87770fb6 0x2544d88b83133e 0x11c2df87550fc2 0x1edc2908550808f)) (q (w 0xfd408a40958fd6 0x18ec50c84570c3a 0x1c1c06d81f0822b 0x15b44a2802b0b8a) (w 0xf5c5b2855f0812 0x286422b85e50c3a 0x11c3eb81150057 0x7cc10d40478c76)))) (q (q (q (w 0x188c5b2855f006a 0x286422b8a9b07e2 0x127402386ff0faa 0x188c1f8815a806b) (w 0x115c5a6829708ba 0x126438340479432 0xb43ca81f3035a 0x103c20b804704ee)) (q (w 0x157c14b845d08aa 0x115c1f88623169a 0x1854649402d9432 0x5c15387ca808f) (w 0x1b8c1ce80f5067a 0x179c2f48a190d12 0x1c1a08ac1910fba 0x56e2488c2b13a6))) (q (q (w 0x36407a8b590eed 0x6b64ea87cb161e 0x32e20f8c61d1431 0x1c1c0ad80291756) (w 0x124425a89d311fa 0x12d40f884c9094e 0x115a0adc6290922 0x10da0adc15b0c46)) (q (w 0xb43ea41f186f2 0x37e06f80f48437 0x3d2129c5391971 0x9c42b427785be) (w 0x28dc03d42a7911e 0x9c25582150f56 0x10de2ca885a85bf 0xb7a22bc03910aa))))) (q (q (q (q (w 0xb7e22b8039060e 0x12ac16f826f036d 0x60c17342df88ae 0x26bc0b5838a88af) (w 0x3d20b5c8b7058a 0x47c54d42c587f2 0x77e0ef80f48717 0x3d217ac2f501e9)) (q (w 0xc4407a40e981d2 0xd6e1ad80f48623 0x3d2073c0e701e9 0xba407840d781ae) (w 0x3de17480f681e3 0x3d207cc2e901f1 0x36c07a40d381a6 0x38e07180f481b7))) (q (q (w 0x3d21fcc61b01e9 0x187c07a44a78c42 0xb6e16d80f4896b 0x3d216ec2dd01e9) (w 0x7ac07a41e783ce 0x7d617481f483d7 0x3d21b5c36b01e9 0x23c407a436986d2)) (q (w 0x14864c180f48993 0x3d21b3c36701e9 0x1e8c07a435586aa 0xd5e1ab80f48b7f) (w 0x3d2149c29301e9 0x2a0c07a45c5940e 0x17a652380f48bcf 0x3d230acacf01e9)))) (q (q (q (w 0x1d7407a461b938a 0x188656980f48c3f 0x3d2314c2e91651 0x338c07a46078c0e) (w 0x196667980f48c9f 0x3d235bccdb01e9 0x299407a46cd8f82 0x1b6e5dc80f48da3)) (q (w 0x1ea371c78d01e9 0xba447a407b85d2 0x16c62d880f48e17 0x12386cc6101e9) (w 0xba4474400585d2 0x171e2e380f48e37 0x3d238ec2e91345 0x235c07a4017802e))) (q (q (w 0x1cde45080f48e6b 0x3d2066c2e90199 0xc0c07a405180a2 0x5260a480f485d3) (w 0x3d2181c72901e9 0x4cc07a4207840e 0xa0e14180f48267 0x3d21f3c3e701e9)) (q (w 0xe1407a41cd839a 0xf3448f81da81eb 0x128c2f982ee870b 0x2c021e6c021003e) (w 0x159a1d7c3af0cd2 0x1d4418945678abe 0xc4e0d48669075e 0xea1d7c5950075))))))) (q (q (q (q (q (q (w 0x196c40347298b32 0xafc45888328ea3 0x1b842e885eb0542 0x20c44328c330c7a) (w 0x20cc6a488b08eaf 0x1d443ab89630b66 0x201c17481a910c2 0x166442783130d6a)) (q (w 0x40c647475190d2 0x22b44a98d15173e 0x165451f47578c56 0x4d409b819500c2) (w 0x8c403b872280c3 0x5dc1508053028a 0x174428d85eb02f6 0x18f42cd84410dc2))) (q (q (w 0x2ac24384eb1866 0x940ca84a3094a 0x3f451c801d063a 0x1af434f86b100c2) (w 0x1d5c1b8837f0cf6 0x21941c9853d10d2 0x270c11081a91062 0xd0c19882d11316)) (q (w 0x73c18986b50cb6 0x201c3a8876311be 0x2b6c375401d909e 0x2dd4418886500c3) (w 0x226417e844d0be6 0x213c403853d0cc6 0x8c618986b50c56 0x5942a580330811)))) (q (q (q (w 0x237416081471836 0x134c1d486f7058a 0x18c480835d1ade 0xdc418986b50726) (w 0x8c409b805f06fe 0x1ebc00e81a9100e 0x1cfa0a3c7510ec6 0x111c0c083270dee)) (q (w 0x8c41b88135028e 0x1d8c18986b5109e 0x17142ba41478ea2 0x16cc1e384b503ce) (w 0x1294193823190c2 0x13bc223859912c6 0x258c11884a4888f 0x1134375423194f2))) (q (q (w 0x15d631586631132 0x152c019805507fd 0xf9460d816502e6 0x35bc07e89bf04b2) (w 0xdc437b84d3058a 0x8c426d84eb0aea 0xd7429e88651062 0x6a4434844700c6)) (q (w 0x213c18986b50f5e 0x27ac00e8807028e 0xea446e83a110c2 0x136c275857506e2) (w 0x111c031835d0462 0x14f400e862b10d2 0x1ad441887af10ca 0x213c40381a90626))))) (q (q (q (q (w 0xce51c8136803b 0xbc200ec01d10cd 0x4dc3b140559a96 0xafc11a872d00be) (w 0x82439480fd10c2 0x51e00e82bb130a 0x1ca44308c170375 0x742cf87d5028e)) (q (w 0x4a40918722803b 0x7600e803a828f 0x8c628085130165 0xb4417f81f918f1) (w 0x74c0e8895306fa 0x74e23983be83a3 0xffc204804f0c41 0x7e6196839e809f))) (q (q (w 0xffc38e80290781 0xf5c297849508d6 0x104215fc7eb0f6e 0x1e2a17fc0eb01b2) (w 0x27440e9435d8b26 0x210c379439f9876 0x1caa1dfcbe70743 0xfac61d80c10756)) (q (w 0x12f4239853107ee 0xefc05943ab8922 0x12c10b43ab8756 0xfc41cf80c10802) (w 0x2f642fb83a11536 0x12441d5847907a2 0xe7e2bc86f28097 0xe7a1d0c59310fd)))) (q (q (q (w 0x12f2025c04b1086 0x141427c8019024a 0x2f840e240198096 0xfdc37983d70802) (w 0x2cc0e989990a62 0x141427c8491001a 0x12ca00cc0190096 0xd22025cbb30522)) (q (w 0x13c42f5825d04f2 0xf8c4b189370846 0x197c29485271806 0x944025837f06fa) (w 0x41c29e882d10ae 0x213c42d859510aa 0x167c183826f10a2 0x216c427859510aa))) (q (q (w 0x164462980f88097 0x1b44002890d0116 0x167c30b87d31686 0x14f43d5885b13b6) (w 0x3e6427839310aa 0x2d320e2c59910a5 0x12c1bc89db0f7a 0x280c466429190aa)) (q (w 0xa44183c57906f2 0x19e401881ee8523 0xe7e2558713004e 0x21dc4358a571029) (w 0x295c0f743ab90ba 0x201a1dfc0311036 0xefe1df88050032 0x217c42882631011)))))) (q (q (q (q (q (w 0xeae1d583bf0f62 0x29c41f08c1713b1 0xe7e1d5839f102a 0xf82065c0390195) (w 0x20540968a7119ee 0xeb21d5c49d0d6a 0x19a43ce8d031452 0x167c01d43bf8062)) (q (w 0xefe1df87d70783 0x4b45de82111129 0x2ca1f2c85f1012 0x14cc12489e5029a) (w 0xc4c01886691a06 0xeac06583bf07ca 0xf5410e414d873e 0x3c1f886131692))) (q (q (w 0x12dc25c83c308c6 0x2e5c25e8c291672 0x207c2998627025a 0x5343d087ff036e) (w 0xdfc1cf849d0756 0x3e1b8827b06f6 0x5a20a6c2971699 0xada0b4c53307e2)) (q (w 0x1b14340839f93c6 0x23921d5c48f0de2 0x5c2fe43bf9522 0x37c25d886a8787) (w 0xf5606987490d9a 0xde4403870d0bf9 0x5fc58343e586e2 0xf9618183e50736)))) (q (q (q (w 0xf961f282b110d1 0xe4c1f283d50fa9 0xdc4476864687ab 0xc0c5b68393072e) (w 0x34c3a481e707aa 0x1cfc1578646872f 0x1f541ea8393040e 0x201a103c2f7072e)) (q (w 0xe5c3ea82070786 0xabe174881c840f 0x229c4174207840e 0x9aa174c0d50496) (w 0x15b4202843108a2 0x124c30783d70c3a 0xba406a824b114e 0x247452c80b284d7))) (q (q (w 0x1edc1eb87eb0a0a 0x39406a821700ea 0x114464a42e984d6 0x39406a821705d2) (w 0x101413587b7085e 0x39406a821700ea 0x6242a3426b87ae 0x9ac204418988de)) (q (w 0xf5c06a821700ea 0xfd4201426b81ca 0x906120839c85d3 0xe5e07780db042d) (w 0x92c3f581d3009d 0x173c464404f87ae 0x148c46443c38a46 0xf9623a80b287ab))))) (q (q (q (q (w 0xe621fbc0cb0dfd 0xf5c1fd4047808e 0x9c0158a190bca 0xe02015c0190faa) (w 0x122c36b84af020e 0x1c7a1b7c71f06de 0x2a2c26b88e512d2 0xd43e687931a1e)) (q (w 0x2fc43e787dd0b5a 0x1f5c29182b9102e 0xe061fb862b0056 0x15143ed81150e3d) (w 0x1f740c88d0f1312 0xae440b8bf10f9e 0x4561fb862b0a46 0x454200c0350f99))) (q (q (w 0x1f5c1c0893d0916 0xe062c581158056 0xe045ea811503f5 0x45601587d707ee) (w 0x135c12f8a93077d 0x64468e839d09ca 0x18ac19c893315f2 0x147c26b854283f7)) (q (w 0x1f5c0fd840084bf 0xe063ee87cf0056 0x5c2129c53704a5 0x1d5401587d717aa) (w 0xe0607381718702 0x27220b8c171019d 0x18b42a38155088a 0xddc0aac4e90c86)))) (q (q (q (w 0x1f340c881710eee 0x1f3c1c08755006a 0xae31d802b0fae 0x1f8c45783eb02b5) (w 0x56e08a87d50056 0x23441f581ad0e0d 0x56c59682530186 0x186401a8a5b0f9a)) (q (w 0x1f54248802b0fc6 0x2522015c49d022a 0xb43e1403584b6 0x177c33040c38056) (w 0xdc3eb84e112c6 0x1f8c315802d0faa 0xac3e987e10186 0x30e4488974805b))) (q (q (w 0x154208ac3590949 0x49c25f415b83a6 0xd22093c6270932 0x40c18b830103fe) (w 0x254c02188ac82e3 0x129421086508087 0x86c291802c835b 0xac01b87d2805b)) (q (w 0xae10d802d0fae 0xeca016c63701e9 0xe400e40f58b3e 0x15fc05941ff893a) (w 0x2794283826b1166 0x3e210dc6690372 0x7fc1c983b30b2a 0x164c267421b8436)))))))) (q (q (q (q (q (q (q (w 0x86c30c861701f2 0x9c38c40f983fe 0x119a07cc0f90ec6 0x91460c83fd0492) (w 0x3e6334853d01f2 0xe920ffc6690835 0x7fe33481ff0a2e 0x7fc07c82df0039)) (q (w 0x7fc01388408437 0x141c1ee814b07ae 0xf5c2d8821b0cd2 0x141c33483dd0296) (w 0x1fac385414b8436 0x74c0d4855683ff 0x186428386690afe 0x116407842498436))) (q (q (w 0x125423588db1152 0x1edc3f581ff0c16 0x141c0a582490496 0x19a407c81310436) (w 0x194c21c865481f3 0xdfc69d89528297 0x19c2bb832083ff 0x1e5c00b88fe8437)) (q (w 0x1e5c1388d888493 0x1adc015425391fe 0x9c61bc828084b7 0xc5e07f81030ce1) (w 0x26ac09b803f147d 0x1efc35286ad062e 0xdfc1db895e8693 0xdde566880486b3)))) (q (q (q (w 0xe060c384cb0f21 0x201a1dfc9a91009 0xfae4048805006e 0x1cfa1a4c2d10691) (w 0x146201cc73d0072 0x1d8a1fbc40f082e 0x29ec54e43fd840e 0x1afc206804703f2)) (q (w 0x18ac0c9846d04be 0x7e6103814e808f 0x85a103c2370055 0xaa11bc0e301a6) (w 0x68445d41e783ce 0x28ca0fcc1f9046e 0x48414944018f76 0x103e28d8c4e8813))) (q (q (w 0x1e1a208c0e70f55 0x32c06f83ef1396 0x7e60fc8037090a 0x712039c0730055) (w 0x10442cf802b039a 0x7e447180e703f2 0xd142748644838b 0x7e6119802a839b)) (q (w 0x8ce25587ad0801 0x100629c85371841 0xe741ba82a90d85 0xa8e15188cf0732) (w 0x246c34e844d0279 0x3c68a43758bde 0x115c13f81bc801f 0x4d41ce803d0732))))) (q (q (q (q (w 0x1d920dec3370276 0x1cf213fccd10f3e 0x2d02208c73f006e 0x1cda11bc23702fe) (w 0x21441af885f138e 0x51c01b83e6882f 0xdc391441b8252 0x11f441d442187ce)) (q (w 0x299c0b9801502ba 0x18041008305009a 0x1ee200ac09b0c0a 0xc2466e808f08fe) (w 0x4c0c68411002a 0x35c20d84210492 0x5fc31380cf01d2 0x20ea00ac153046e))) (q (q (w 0x35c3888129142e 0x57616d80e9011e 0x3374188812907cd 0x5760a987ab02ba) (w 0x35c391804d1075 0xc441878cdd011e 0xdc3d780e9028e 0x104423f82db02ba)) (q (w 0x9240c6801502fe 0x12da0aec0cf046e 0x35c55d80e913ae 0x540ae812d0a66) (w 0x6443a0401585b6 0x64c3b2415d8e5e 0x10ec6774173831a 0x3a406b875f00de)))) (q (q (q (w 0x1ec416d831119ba 0x64e0748d1280df 0xd5435b406f80de 0x64c24d8cef1a2e) (w 0x6443d8806f0c4a 0x540b9815d0492 0xc8c2904015846e 0x18c04984a7016a)) (q (w 0x5d429a853319be 0x33740948011063e 0x4604d838d0026 0xc3c30382671af9) (w 0x442098097009a 0x3374094800905b6 0x2d2004c09b0026 0x11fc004826904ea))) (q (q (w 0x5fc0c1851d0136 0x540098cdd04fe 0x2611b8249046e 0xac12481831a09) (w 0x4a421d80091a12 0x2611b801505b6 0x48c03180ef0035 0x18540314011825a)) (q (w 0x4418886270027 0x6e00b8cfa8023 0x2411b801104fd 0x3402008c0150306) (w 0xd5c29081df03d6 0x872037c77507f2 0x1e3a00dc02b0036 0x6c32c878b173e)))))) (q (q (q (q (q (w 0xdc439a806f0f22 0x4b43ba8cdd071e 0x9fc0c180110026 0x9240048237002a) (w 0x9c33c4009846e 0x97c55c4011900e 0x32c51240139522 0x6e06582a6802b)) (q (w 0xf9a037c2e506a5 0x4b40a340938c2a 0x26e2998400812f 0x32a094c17302b9) (w 0xb6c27341478eda 0x5ce01382de82bb 0x2520bac4350195 0x168c38b40958496))) (q (q (w 0x31606380c48327 0x27d205fc0bf0195 0x169438f40c78496 0x8de125852e83d7) (w 0xd1a125c5d30981 0x694528425f8672 0x9d63158d1c84cf 0xaa153c3bb0b35)) (q (w 0xb0c01542c18582 0x7860f0802a8587 0xaa0efc1df0055 0xb1c01542bb8576) (w 0xaf615e802a858f 0xaa042c0850055 0x22c01540898112 0x1fe03f802a8117)))) (q (q (q (w 0xaa03bc0770055 0x82c01542098412 0x836106802a8417 0xaa109c2130055) (w 0x78c01542118422 0x7a60f4802a83c7 0xaa041c0830055 0x8bc015420f841e)) (q (w 0x8b6116802a845f 0x872015c2350055 0x884164421d8442 0x8d607f81348443) (w 0x1602155ca870555 0x74c1ff42c98b46 0x12d40f3857285bf 0xc16108858c85cb))) (q (q (w 0xc12188c08b0809 0x84418443058c4a 0xd42191c389063f 0x24ac18483a90412) (w 0xd1e17b812d0712 0x1b21a9c0ed059d 0xa141ba406d94f6 0xb5e17e830105ae)) (q (w 0xae4627844b06dd 0x273440b8bf118b2 0xc06315852316fe 0xde434e85bd05ad) (w 0x12c42e42d78c56 0x4dc00f82ee8097 0xdbe108822c86ab 0x167c10883f51275))))) (q (q (q (q (w 0xdd644983e113b2 0xf3a1c6c5f3120d 0x26ca1c7c4a3084e 0x251410b8413049e) (w 0x18745b283d703d2 0x157c50985890d6a 0xf842cf86251276 0x33c2127c9d91126)) (q (w 0x7860fc8bbf03c2 0x6f619b83250379 0x93e1088375049d 0x15da192c1830379) (w 0x7c00343758fbe 0x27e04f89e88777 0x434352800303b9 0xca419a867f0cf6))) (q (q (w 0x80c17682ef1982 0x43616882fb05fa 0x213a101c3390cb5 0x12405a42fb8a66) (w 0x47410b40498172 0x1d8205acc53027e 0x1ae205cc771004e 0x72a17ec4ab000a)) (q (w 0xc2418783710c22 0x1894108815701fa 0x72e018875882af 0xa5c22a843f09a1) (w 0xfc43118b4d0abe 0xffe16a82ee87cf 0x100607780db0ebd 0x872088c1170221)))) (q (q (q (w 0x84c07d411795ba 0x7a40d5421d87ea 0x22c45e41ab8abe 0x95c17081e08823) (w 0x7e416082bb03ea 0x24620f0c2110056 0x7d609087a50422 0x21bc209c7ad07cd)) (q (w 0x2d607280b48837 0x10062488ab50801 0x105e06f84170f0d 0x87e103821f03f1) (w 0xc241878a1d0055 0x289c0f481f88843 0x84408e81130ebe 0xa0208ec69710de))) (q (q (w 0x21bc108883518ee 0x189416d8b628847 0x10be34b886f0422 0x1e9c218c2c10055) (w 0x21bc10887b1023a 0x1a5c2178423103e 0x476255821510ee 0x1fc10b811314f9)) (q (w 0x1894108811d00e6 0x207a089c69710de 0xb6c08ec2810712 0x20d4184830f06e2) (w 0x1894255821510ee 0x5c6c5442390de 0x10be34b886f0226 0x2142089c59d0225))))))) (q (q (q (q (q (q (w 0x7b42b3443584d6 0x21b42ff82e30ebe 0x108c10c894f0226 0x44e34b886f0232) (w 0x44c18683710239 0x21bc31288350232 0x12ac10a88770d2e 0xcc41764113885e)) (q (w 0x105a0f6c2d1023b 0x8662558435093a 0x7fc59a81ed197d 0x10d42428219076e) (w 0x1a5c31588710ac6 0x85443b81131012 0x3f420841ed8956 0xdb210cc59d147e))) (q (q (w 0x18ac2dd85b5180a 0x1e1a1b6c6c30e4e 0x35641a2885101c2 0x21c41b6863f126e) (w 0x7fc1db81ed10da 0x21dc34b88350c56 0x44c40484ab042a 0x12cc085821886db)) (q (w 0x1ac41b685290b5a 0x7b443688710d7a 0x18ac0ff82d1076e 0x44c404883504e2) (w 0x1a5c255821510ee 0x44c40482d1023a 0x42e255821510ee 0x1a2449185bb03d5)))) (q (q (q (w 0x18ac34e823f065a 0x248c13a813c823b 0xde431586410d3a 0xcfc06f878683d7) (w 0x149c294811d03d6 0x42c0e2881f11a6 0x44c40481ed10da 0x21dc41a862b0d2e)) (q (w 0x237a085c4ab042a 0xcc46034113804a 0x2abc1b98c80823b 0x84449d41eb8552) (w 0x86621081f883db 0xcb6185828d045d 0xdb61bd85d71199 0xd6c18a820902b9))) (q (q (w 0x95c0ef820682bb 0x2ca026c20b009a 0x203218ac50b09f6 0xc4402435b8062) (w 0x8ba1b9c81b01f2 0x14d4059404d809a 0x13e40e9437b8e02 0x15ba20bc5550aa6)) (q (w 0x108630b85c303c6 0x108e039807f042d 0x9b61368273040d 0x1482139c2e30845) (w 0x4bc39a41df83be 0xda40ef412f841e 0x42c42f41df87f2 0x1036675840c86d3))))) (q (q (q (q (w 0x11da217c12b0589 0x274059443585ce 0x12602480b70122 0x50a04ec1cb0ee1) (w 0x128c26f80251932 0x325c0ee40b78942 0x74c4de41cb879e 0x4740c9825e8873)) (q (w 0x101c27e87468877 0x11fc04486090366 0xf1c25241b3801a 0x1e4221fc5b30ae2) (w 0x21dc4478815014a 0x17c10344459002 0x13844c986d2888f 0x11462ca88688897))) (q (q (w 0x16e0fc805b043d 0x21ba1f2c47b07c9 0xdc00e44598b2a 0xb1c044820688c7) (w 0x5860c2816088cf 0x8ca235c3690ec9 0xfc4045831107b6 0x2da236ca130426)) (q (w 0x119c39c40b79afe 0x16cc1e3889c88eb 0x79c25a856f0ae6 0xb7417a44798abe) (w 0x123e2af82e488fb 0x138c57e80bb0161 0x2ee39982f71002 0x1f40388c29042d)))) (q (q (q (w 0xcc4317841880fb 0x85c4738b788927 0x138408a88aa892b 0x12560068494822b) (w 0xb6616c84890be9 0x128c53484df079d 0x12661e784a28913 0x1674437801710d9)) (q (w 0x17ec45544a18b2e 0x99431f44a789c2 0x7143b342658c86 0x15dc07f8b30895f) (w 0x2082259c2f71002 0xcc35e44af895e 0xaa419e839c8067 0x2bac21a8b308553))) (q (q (w 0x13b219ec19105a2 0x1bcc5ea88430462 0xcfc0aa443587c2 0x196c194833c82ab) (w 0x81a19ec191063a 0x1ffa25bc08303d2 0x6f6400877b037a 0x6f20aac18b02a9)) (q (w 0x26aa0dec77b0306 0x39410b44b99472 0x20c17f871a8977 0xfc454d840500ae) (w 0x1b202bc00d07a2 0xb32036ca93008e 0xbfe2d485a50d3a 0x1a3425281130ce9)))))) (q (q (q (q (q (w 0xb441da804315e6 0x35a417743d18fbe 0x46c09f44c185da 0x33241e544cb832e) (w 0x158406243cb8b82 0x2da45c088430166 0x316248871b01e2 0x337412b82e10619)) (q (w 0x14dc05940f1801a 0x2edc2a480b289a3 0x21ba273c00d129a 0x314c10b44ed8a5a) (w 0x6744a6815a89f3 0x46c14c415b8a66 0x138441542998a66 0x13f640d84fb903e))) (q (q (w 0x312280c9090ec1 0x12442548b2d092e 0x31600686270c32 0x1bc0d8808d01ed) (w 0x66c1b28b170752 0x66c1a3406f801a 0x3de2e989a0811b 0x4b416082bb01e1)) (q (w 0x1af2046c627011a 0x2a5a198c3310686 0x25cc5344343879a 0x36455a82b4868f) (w 0x24d405942b58922 0x12f44b580b28a0f 0x15c42a785ca8a17 0x3412b4513896e)))) (q (q (q (w 0x145e00688b684af 0xd4228cc00d12d9 0x341ab4351801a 0x1476006894286af) (w 0x337228fc00d19e1 0x343714521801a 0x14be00686568a5b 0x99a0d8c00d0361)) (q (w 0x341464267801a 0x125e0068496851b 0x5aa131c00d04c5 0x3415f416b801a) (w 0x14c600688e6857f 0x78229ac00d0b91 0x3402641e1801a 0x576006815c809b))) (q (q (w 0x56a006c00d0659 0xcbc631415b8a1e 0x196c17781ff0682 0x354211432d85a2) (w 0x152e04588b88a93 0x78e13681e30ae1 0x108a2a7c5170759 0x153a211c13f01a2)) (q (w 0x153e28c819b0582 0xaec4fc84b705f1 0x157c51581c3070e 0xb3a17cc6250422) (w 0xa2629388990512 0xb3e2af82110b11 0x14642a782bb06a1 0xb06160825686a3))))) (q (q (q (q (w 0x84418782730431 0x35425d42738c4a 0x68c2a480b481ab 0xc3e1078308816b) (w 0x144a12ac08b04a9 0x7a61ed81e91742 0xe1e3b4826b10f1 0xf220f2c1e50a85)) (q (w 0xf2606c8217041e 0x31641aa84150771 0x148c24682d1020e 0xf2607583c88773) (w 0x10560418077042d 0x2eca246ca4904ad 0xf5629183d50b06 0x1abc11f820515c9))) (q (q (w 0x3fc36586750696 0xbdc4008179062e 0x323c25c40ff84c2 0x8fe17b88010d7a) (w 0x9f4021c043191d 0xde44b282ff11c2 0x198218bc191166e 0xb3a1a5c5d10a4a)) (q (w 0x4b419144b98c4a 0x12ee35c88888647 0x144e3c880270f09 0x209228cc6230d75) (w 0xb34447869d01f2 0x20722a7c5a90b4a 0xc8c3bd43138626 0x23440643238f16)))) (q (q (q (w 0xce08e80328aa3 0xbc22a9c37310b9 0x21aa2aacc0718c6 0xaec16043138626) (w 0xe2418583a905c2 0x203431c880a8583 0x6f60de87fe85c3 0x27604e80f90ee1)) (q (w 0x1922127c24f1029 0x9e440a85578422 0x208a2b0c4ab0976 0x1546431878b0aa2) (w 0x15c62d28bf110e1 0x23ac40081fb1011 0x2bac23b45738726 0x1c4c43b447785a2))) (q (q (w 0x4600888148aff 0x2e9a0f7c1ef1055 0x202a01ac335006a 0x16064068807169a) (w 0x1cfc3a28b4d0e85 0x21b401888808b07 0x2224276878a8b13 0xbc416a83ba89db)) (q (w 0x12321ddc03d05da 0x157c210858b8a2e 0x20543bd880b0336 0xb4c19782ec8b1b) (w 0x1b04561807885a7 0x6140b082d30d86 0x17842f180ac80f3 0xc4e189885e82c3))))))))) (q (q (q (q (q (q (q (q (w 0x2592197c55310a1 0x2af2021c3790086 0x21b42a9cbe703a6 0x16462c084b910c2) (w 0x160e2c880890b05 0x20720d5c1ab0df1 0x2e0404d459b8076 0x2b245bb409b8dea)) (q (w 0x4b407d8acb0c22 0x3ee1f88211106e 0x16b644388691026 0x20b22d8c01910b5) (w 0x275459184150a6a 0x200441e883107e2 0x25dc4b880c68a6b 0x210c269851509fe))) (q (q (w 0x137c29f82a6818f 0xc7452584a3094a 0x21f2153c3490226 0xa9c2a884ff830a) (w 0x14fe29a80c710aa 0x1bca07cc0f906b5 0x3e443785990a7e 0xd6e44483b31046)) (q (w 0x1ccc35f83631031 0x31c42a8363949e 0x2da063c15f0de6 0x1c16a83ff017a) (w 0x221a05bc03d079a 0xc942768191018e 0x31e29a888906b6 0xc7411a8429037d)))) (q (q (q (w 0x61403c82d311be 0x284c2b2407985a2 0x26520dfc9ab03ee 0x1454075884303e6) (w 0x2cbc0df8a310646 0x2a6c37a8b8101fa 0x7b440241bf8b32 0x13fc03c89db03e7)) (q (w 0x14e42c540798b32 0x66c210820d08c2 0x157c5098b4d052e 0x276c40d8783046b) (w 0x6fc03c8599054e 0x11742c642d387e2 0xa5c460820d08c2 0x157c5098b4d03da))) (q (q (w 0x27ec20a435b87e2 0x5444ca821103c2 0x6fc03c82d306b6 0x1e62cc853507e2) (w 0x117415386f510b9 0x2d340f68297102a 0x166403c89d907e2 0xec40d40798a6a)) (q (w 0xf42718342837f 0xb4e0c28b2f0276 0x14e429b80570165 0x1e41d940578dea) (w 0xca432d4079818e 0x25fc54d4317862e 0x7ce0f988528687 0xd6e2cc815f06c6))))) (q (q (q (q (w 0x64409a80b70275 0x15c1ad85ac816f 0x1e40c8831707e2 0x1b3a03cc0c70a6a) (w 0x56400784bf081e 0x129407e85ed0906 0x44c18e83550946 0x26c197865b0692)) (q (w 0x3e1f8862305a2 0x202451389d507cd 0x26520acc3f10032 0x10721a4c1510b12) (w 0x7b446088090cd2 0xd242af8b4d052e 0xfc429a8599001e 0x17e409b400f8766))) (q (q (w 0x2af4251805f0906 0xcbc16f81d3078e 0x3c43b801917ce 0x146c492400f87e2) (w 0xde44b2841f03ee 0x1a940be839a852f 0x1ac1c681430566 0x4ec343803d079a)) (q (w 0x1ae179815f026a 0x20243bd81b30e71 0x8440968aca8287 0x17344c6851b0286) (w 0x7cc035818d0b06 0x14d4192859902b2 0xa5c2d683f1052e 0x31c03c83f1001e)))) (q (q (q (w 0xd540c78d3c801f 0x3f409a81371356 0x120c42b84bf05b2 0x146c4388bc70dea) (w 0x153c31182d107e2 0x169c44182cd150e 0x3e29a800f0b52 0x218c5b281cf05dd)) (q (w 0x16641d9407985a2 0x218203cc07910c2 0x201c2cd859905f2 0xa9c1d940c7903a) (w 0x5e408180ff070a 0x213c32d80a511be 0x14d406382d100f2 0x1e6007886310ca))) (q (q (w 0x31e2af8a2b0355 0x31c43085990b59 0x201c05b8785109e 0x14d403c8317064a) (w 0x1e6007886310ca 0x36420a8237029d 0x63439f40c78a1e 0x9f40fc839b0112)) (q (w 0x237c02181f7039e 0xbcc432837912ca 0x146c18d809e81ff 0xa6c0c6898d0e7e) (w 0x70c1f685cd00d6 0x24ec1678a2b10d2 0x21942b1855f08a6 0x201c0a786250422)))))) (q (q (q (q (q (w 0x1e14063884f01fe 0x218c4328535064a 0x21ac03c831310be 0x354c18f400f801e) (w 0xbe40f083890106 0x12ec41582790022 0xa7402e406b8956 0x354c20a83f5043a)) (q (w 0x36438a819d1442 0x144c108850901d6 0x1ac59b83250022 0x5400d85610afe) (w 0x17625584bb0d6a 0x196a007c00f05fa 0x1542035c8df04c2 0x21bc131885505a6))) (q (q (w 0x222429a882301f2 0x13b203cc4ab101a 0x1e419a84570aba 0x123203cc06b12f6) (w 0x161c106846108ba 0x188c2af8a13169a 0x1ac007409f87e2 0xf1c1118348818f)) (q (w 0x7640f982d3146a 0x3fe1a082f1039e 0x26520a1c3230ef9 0x1ffc28b819b013e) (w 0x14840e3409f84b2 0x57e28f830a82b3 0x844182861102b1 0xfc412c8143013e)))) (q (q (q (w 0x14d403c83f101fe 0x1b74381409f8956 0x109c1e78adb09ea 0x161451a85cd0cc2) (w 0x7cc2c185ef03ae 0x283417682f10322 0x14d4192807905ce 0xcd4377823d0956)) (q (w 0x1e41f88057013e 0x93a04fc0c7001e 0x3c03c809f00d6 0x1e60e78c1280d7) (w 0xbe4171841503c1 0x1894108881d02be 0x73c111409f900e 0x283417883c710c2))) (q (q (w 0x243c38a884f146a 0xc9437787850e7e 0x96404f8335047a 0x14d40638005100e) (w 0x1ac25d800f000a 0x3c02e886a801f 0x8940e8400f80d6 0xbdc400888311be)) (q (w 0x1ae07a800e80bb 0x17403583f1052d 0x14e44aa405d801e 0x6c40b6807c80d7) (w 0x11ec048826702ca 0x253403585030166 0x66c1b2812d0712 0x98c42a82d30f16))))) (q (q (q (q (w 0x3e44378d770e8a 0x20f4255800f1046 0x1222048c05d101a 0x43c1ba82d5017a) (w 0x215433f86df007a 0xc8403381350276 0xc94276819104c6 0x3c41e880d0122)) (q (w 0x246255805d059a 0x12443bd80eb05d5 0x3f459780c104c6 0x20fc254409f9536) (w 0x26e04f809a8183 0x12ac169859f037d 0x5ac037409f967a 0x73c1e3822280df))) (q (q (w 0xd1c4ba84a51016 0x25341f2806e818f 0x1ce452080c709a6 0x1ffc3bd88051aee) (w 0x118429c817a80df 0x2042063cb4d029a 0x1f60598ac700fa 0x23c03e845310b1)) (q (w 0x4b44a68a55129e 0xf046bb873b0efa 0x2852037c09f00de 0x19a420e83a508a6) (w 0x159a03ec7ff1012 0x49c10b83db078a 0x534515845508ba 0x21b42af8617169a)))) (q (q (q (w 0xc61f880310b3a 0x1f40188169103d 0xd0a018c09b00de 0x125c060406f8322) (w 0x1bc41a8809064a 0xb3424880190c32 0x12643b9406f8956 0x19742a28c090a86)) (q (w 0xef462285f50c62 0xffc05e8a69044e 0x4ec01e821b05aa 0xa8c0338325026a) (w 0x64419086fd0dbe 0x2cf425582cd00fb 0x3c28c803100de 0x69a047c05d0122))) (q (q (w 0x26e43a874b0a1e 0xc9447c8d310b3e 0x1bc59e84ab059a 0x3c0488031011e) (w 0x2202018c05d0a32 0x237c4ee81d1053e 0x3a02ec88f1096 0x1be018882b0782)) (q (w 0x27540ea890f042d 0x23e443b874d08fe 0x17440a806f00fa 0x212c447888907e2) (w 0x3a018c00f0062 0xc425d8005072a 0x143d4800e800b 0x3e2ca83b2800b))))))) (q (q (q (q (q (q (w 0x12018c2630ef5 0x144202ec3b30b2a 0x2cbc06280fd16d2 0x1be313849102a6) (w 0xb3203ec08d1009 0xca423b408d8036 0xde459580350732 0xc7417b880105fe)) (q (w 0x2462558191011f 0x210c10b8ab51015 0xc428a80eb01b2 0x24419285930922) (w 0x2ad438a8030813f 0x124404f880100de 0x1402e8091011a 0x165405b885a8063))) (q (q (w 0x2442558031167a 0x23a018c00500ba 0x1142037c1910b56 0x2dc427408f804e) (w 0x14ec0f24091967a 0x24406585231312 0x6440478b3d064a 0xc4002805d00de)) (q (w 0x174002806f011a 0xbdc400833c8063 0x6e00d886480bb 0xc601885970009) (w 0x1be1c68d2305dd 0x1b7c1ba80bd071d 0x1bc35286ab0ce2 0x15e42d8889480df)))) (q (q (q (w 0x23600285950062 0x4ec1e6803d00dd 0x26c3c7406f826a 0xbfc192806f031a) (w 0xc400784ab011a 0x23600285950b26 0x1654046877910d1 0x64416408d800a)) (q (w 0x2c8c41a80919062 0x165c0464015802a 0x560028031002a 0x54002857907c1) (w 0x105c3fa837a800b 0x85c0388048802b 0x15c3c2403194c2 0x15c43240498f16))) (q (q (w 0xfc4d5408d9106 0x47411f80331472 0x1d12019c65b0662 0x2a6c1b8843500d6) (w 0x63c07e8c1312a6 0xd540ed8c8f02fe 0x2340198001063a 0x3b408e85350c76)) (q (w 0x1431581ff05a2 0x215a01fc8df039e 0x12a035c5a31156 0xdc44ed8855018e) (w 0x5fc2d08953054e 0xc740ed8c8f01fa 0xcc37d800106aa 0x7fc01f806b0662))))) (q (q (q (q (w 0x18ac31d82d10cb6 0x14076811d0a6a 0x15c1a8881c807f 0x18ec024c66b0092) (w 0x2f5401f85510a7a 0x50c3c2406b800a 0x206c03e884e811b 0x11242928b1280fb)) (q (w 0x129c21280251296 0x22ac0618487094a 0x23403e86d309c2 0x3b401f82cd00d6) (w 0xfe002862b17aa 0x1542035c53909a1 0x4741a940498092 0x148c40b88990137))) (q (q (w 0x14f401f857104f2 0x2d2c29a403f800a 0xfc1c988eb03f6 0x1054116403f800a) (w 0x2de51c8134813f 0x20c205ec00f007d 0x7ec3bf8b3d056a 0x23ac5ea853d0ae6)) (q (w 0xe4c475805d0726 0x17601f8005017a 0x226415c83b90135 0x15c440b852303f6) (w 0x17429e862b1696 0xeea01fc005007e 0xca02ec3451732 0xce076862b03fe)))) (q (q (q (w 0x12454d823710c1 0x23403e80bd8aa2 0x1664037805d0066 0x4d407e85350c76) (w 0x134c002813b00be 0x1f42b580bc80bb 0xbbc046863d0be2 0x7c010894105e2)) (q (w 0x134c02e831d079a 0x17c09a80fd0c76 0x1e202ec0050276 0x15441ff807d1536) (w 0x14d40198007011a 0xf24403400781fa 0x1f454d8079903a 0x1c18e808d0aa2))) (q (q (w 0x24cc53c834500de 0x4ec07e803d00ba 0x1e29a8005026a 0xeca01ec45f0a5d) (w 0x295c42a4007800e 0x160c2c0886f10c6 0x1bac13d84410bb6 0x137446688c70136)) (q (w 0x24dc49985df0b6e 0xd142cc8b990302 0x258a02ec5351386 0x130c463809902c2) (w 0x254c37484c50816 0x1ac410285f5032a 0x8c1de868b0d46 0x90c0018001003e)))))) (q (q (q (q (q (w 0x76c36186c10d7a 0xb4446f81ff0066 0x8e08e80ed0c56 0x234024801900f1) (w 0x14d431d849d0046 0x1401f800700ba 0x1e1406387888093 0x14c04f406f8f16)) (q (w 0x1bc0bb817b028a 0x146c05583710542 0x2c4c0ca89530bd6 0x3dc31e84410dc2) (w 0x1a8c358820501fa 0xd5425284a31866 0x73c36086bd0002 0xcc089802303b6))) (q (q (w 0xb4432d88df03fe 0x474076862b0a6a 0x30a011c05d02fe 0x1b842f580ad06c2) (w 0x231c1438adb0a56 0x29ec2e98d15032a 0x1a9c33e870f0d42 0x43c34686950d1e)) (q (w 0x41c283cd026e 0x474076862b0006 0xf1c27584a48003 0x2b84220840300c2) (w 0x26c13d85dd0bb6 0x16442e688cd118e 0x2a40bd40038a6a 0x26c28d844104f6)))) (q (q (q (w 0x233446386eb06e2 0x3b426d80f709d6 0xc03b8089023a 0xce2a885350b32) (w 0x25d425285b70395 0x4dc07e803312c6 0x42cc800300be 0x8c046855100fa)) (q (w 0x14076805d0092 0xecc003817f007e 0xe00583e68003 0x61d985950001) (w 0xbe40f080831a25 0x207c4048389063e 0xc7c43c400790de 0xfaa005c2e116ce))) (q (q (w 0x3f40058855063e 0x1aa40ee801f026e 0x18ac16486ed06e2 0x2c82005c5b3039e) (w 0x2c41e8b3d0c72 0x73c27885b30b5e 0x24cc49b8a6f0be6 0x12ac1a289b71282)) (q (w 0x3b408e82790512 0xf243c5401f806e 0x16bc0054023901a 0xbc449b85f30b6e) (w 0x3b413c84ab05da 0x1894160400b823a 0x105411b40338422 0x1dec405850901b2))))) (q (q (q (q (w 0xdc00583270066 0x8e13c80231962 0xc9c42a803307d5 0x12ac2cc800b0046) (w 0x3b408e82790512 0x2e00f8cb1006e 0x20043bf83c91679 0x52005c01f0016)) (q (w 0x8e42a680158cda 0x18ec003801f0016 0x1e1d982790956 0xbe40f081230829) (w 0x2005c389063e 0x3c002803f000e 0x2f9c2ca88828003 0xecc4c784d30872))) (q (q (w 0x168c432801910ae 0x21ea003c8250352 0x134c28d80950b32 0x215c52f8a870766) (w 0x21c40d48007006e 0xfc0028001104a 0x12b408283e88003 0x102c293848b0c9a)) (q (w 0x13cc02a8554800f 0x16dc37286fd000e 0x24dc68d89bb0456 0x18ac13a893314de) (w 0x16541c988eb0672 0x1c2400384f2801f 0xbcc07686c30dce 0x9d41c988eb006e)))) (q (q (q (w 0xce449989370856 0x4ec02f836e800f 0x6f4150883d039e 0x270419289410306) (w 0x2cdc43a800702a6 0x4007839311d6 0x64a003c005007e 0xdb417980ed0b26)) (q (w 0xce449989370856 0x401f8007001e 0x14342854007800a 0x2014313819d025a) (w 0xa443c1884f05f6 0x1e140ce8014801f 0x9d42aa401f8032 0x97c51a82f10ad2))) (q (q (w 0x196c02a80ed059a 0x7c00740238672 0x3e01183930c76 0xce432d82cd0649) (w 0x1c0118091001e 0x2022007c0050002 0xc943c38203056a 0x21c441a885f10a2)) (q (w 0x401f8023001e 0x2072000c007000a 0x3b421d4007803a 0x24cc57c82750856) (w 0x18ac2ce83b30672 0x2c4c2d7400f8b3e 0x3c002401d8a52 0xf9401840018002)))))))) (q (q (q (q (q (q (q (w 0x1d842718584800b 0x7e000876e801f 0x8e3cb800311fd 0x3c3a740318002) (w 0x15c3cb400f8002 0xfe00087630067 0xc43b28033001d 0xcb2007c0010ec6)) (q (w 0x69433987590b32 0x17b4012872f058e 0x25d44b384a50312 0x1d9401f876109c6) (w 0xd1419b875b013a 0x7c3b5800f064e 0xf2007c0010e9e 0x962998be707e2))) (q (q (w 0x8e00080230ec5 0x43b180fb0f2d 0x8c411d80b28063 0x1c5429c853711fa) (w 0xa52019c491089e 0x300c34c8ac30282 0x1f7c12185b70d82 0xedc4b181ff0696)) (q (w 0xed431584e10926 0x23fa01ec0010ed6 0xfc414b875b046a 0xc43ac803d0ee2) (w 0x8c3b280330ec2 0x1d8c00f800f02a6 0xf2c059400f8002 0x1e5a00fc617184a)))) (q (q (q (w 0x32a007c001001e 0x6ac15f40238212 0x25140e9850507f6 0x157c1eb87eb0c3a) (w 0x3c2558059004e 0x1e5c00088ff0002 0xba2018c0010eca 0x7343a781ab00ee)) (q (w 0x18742b682cb0b66 0x18ec018855f07ae 0xf600088ff0002 0x401e8c010ec1) (w 0x1da201ec00f0062 0x1dbc018803d1412 0x2e2018c001001e 0x3c018803d8196))) (q (q (w 0x46c3400f8002 0x3943964001801e 0x844312808b0432 0x40fa8868801f) (w 0x7d44304031910e 0xfe2cc80010de6 0x116c0458bbb0055 0x84425c81ed0093)) (q (w 0x74c36a40538002 0x189c045896b0a16 0x14c43788630242 0xc60008031007e) (w 0x2f9c00c845f15b1 0x22c434887507e2 0xed4138403f8002 0x15600080538262))))) (q (q (q (q (w 0x21a201fc03f110d 0x221c01f800108da 0x21840458552807f 0x15e2cc8001144e) (w 0x41358053000d 0xfd4068821680a7 0x101a02ec0010b0e 0x17202fc3ed08e6)) (q (w 0x33432d8327005e 0x185c13588070abe 0x18d42878001035e 0x802017c4530166) (w 0x2cc31a802f0c0a 0x114c5ac878500be 0x22c003805310d6 0xc41b4880704d6))) (q (q (w 0x11b401f80570002 0xbe000803f00ae 0x20345ac805509d9 0x13e2018c02f0062) (w 0x1a4412281b903d2 0x21e404589130062 0x1664017886f10c6 0x2f3a017c001007e)) (q (w 0xa0440383710422 0x409883b504e2 0x464139403190c6 0x68c1c98014807f) (w 0x9c000810b0002 0x1acc2084015805e 0x42c0d180e500a7 0x5600a8001005e)))) (q (q (q (w 0x4085803713b6 0x152409f4055805e 0x2e643be40578002 0x12e202ec00101c2) (w 0xfac0f982110092 0x1ad2024c5630002 0xed41bc807b0502 0x15400a80490262)) (q (w 0x12ac000810b006e 0x7a40294049805e 0xdcc48680538116 0xdc02a80150092) (w 0x5601780010216 0x5408580b5014d 0x126000802f0956 0x203425582030975))) (q (q (w 0x126024802f002a 0x6e4072811100ad 0x5405380491046 0x401784ab0216) (w 0x40078806802b 0xc441ec8232801f 0x12604583f10716 0x1dea007c001001e)) (q (w 0x155c0088bd501c2 0x54000800f0956 0x384289400f8af2 0x124450040558002) (w 0xa14333851b00aa 0xbfc17683290086 0x3f449880351272 0xb442bc8015115a)))))) (q (q (q (q (q (w 0xed4140800f06f2 0xde42bc80010262 0x541bc843d001e 0x81a007c00f0af2) (w 0x20aa02ac085058e 0xeb202bc02700ba 0x6841b883270cd6 0x148c29e88990cb6)) (q (w 0x221402a405d8002 0x313406a40558002 0x3c000805700bf 0x864072851c80af) (w 0x26d43ff86250116 0x15e000800f00ae 0x15e02b805f0001 0x3c00080491039))) (q (q (w 0x1ca4430400f80ae 0x4007826b0092 0x51c022400f80ae 0x206c40e8485017e) (w 0x4c41da862b04e2 0x269a022c8eb0002 0x8b402182a1050a 0x237c1e881cf05e6)) (q (w 0x24e421e81f7109e 0x6c0db8379006a 0x4c404580450d6a 0x3c2bc80150002) (w 0xa5c0a8403585a2 0x401a846d07e2 0x18ec02e8014806b 0x108c06e88b08087)))) (q (q (q (w 0x1261a8898a808b 0xd2022c0450001 0x15e400a863b00ba 0xb4431d866b0092) (w 0x15e400a80350a7a 0x1545fe80388093 0x148c21e837f0982 0x5401d839305a2)) (q (w 0x3c35a80350af2 0x11402ac0490036 0x11601a80010342 0x6240e784670071) (w 0xec16884e305de 0x1ad401a8579002a 0x3c02a884f0092 0x15402283b080ab))) (q (q (w 0x152c00780490d6a 0x201201ac001006a 0xd40ab87ff18d2 0x15e400a8523001e) (w 0x114018881c808b 0xfc00840318af2 0xc601a80010062 0x5400583ef1009)) (q (w 0xc401a800f0af2 0x3c0058806801f 0x141a005c0350062 0x23dc007c11b085a) (w 0xfe045803187e2 0x15e401a800b0a32 0x80c411400b8002 0x5ba01ac00b1112))))) (q (q (q (q (w 0x175415682ab0d36 0x1a0c32d8c4f06b2 0x4c41da8035076e 0x18ac3328bf10002) (w 0x9ac37940358a46 0x208a022c0010016 0x4c41da880d04e2 0xd440240498002)) (q (w 0x23ac15c80490046 0x1140058523125e 0x1532011c62b0c76 0xda41f58037060e) (w 0x40228023002a 0x12ec06584368047 0x1140058023006b 0x2c021880c8047))) (q (q (w 0x18ec02e40438046 0x154084880480ab 0x8c02285230086 0xdc0298a0a8087) (w 0x10c00a83690372 0xe4c02280010c76 0x11400580350046 0xd61f788548047)) (q (w 0x10e29181091035 0x139426b80ed0fb1 0xd402183391266 0x2c09883b50a46) (w 0x10e3158001008a 0x8c021825506d1 0x347c01540438002 0x902029c30903f2)))) (q (q (q (w 0xcdc4c485451812 0x13343c1818b149a 0x2a2c0458053041e 0xed429185950232) (w 0x12ec00080230262 0x6dc065801b0016 0x6e02280430d6a 0x1ad400d82550429)) (q (w 0x401180450086 0x2c01a80148037 0x5600d83af008a 0x218a00dc66b06a1) (w 0x56005801508a2 0x164c30182ff0219 0xde416880010262 0x23da011c0150956))) (q (q (w 0x37465580d10a62 0x1e2c4a6808b085a 0x449880231112 0xf82011c0150016) (w 0x143c14c40358016 0x165401a88750f1e 0x333400a84ab005e 0xc540d3402f8002)) (q (w 0x8c5ac802e806b 0x2c348800b112e 0xde42be88cc8047 0x8c00589650092) (w 0x13ac26d85748047 0x2c0118896805f 0x2011c00b0d22 0x8e01180150a96))))))) (q (q (q (w 0x3c400783d303c5 0x22c10c82090de6 0x8c09086270016 0x2005c0150002) (w 0x27dc1c3401580ea 0x165c2ce81310922 0x8e000811f0016 0x4fc01181970c51)) (q (w 0x8e000811f002a 0x21bc40689310f15 0x2043d682168087 0x10c3118030808b) (w 0x2c2cb80010996 0x85c06880428063 0x40188029008a 0x8e011800b0b2e))) (q (q (w 0x401181c9110d 0x8e00585970b3e 0x2a00ac0151711 0x1145b84029836a) (w 0x189c00780150052 0x167c41480230002 0xf0400540158016 0x9ac0004015802a)) (w 0xe52011c00b142a 0x1de2014c00b002a 0x18c6b50b3e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1245237),(1,127008962781399),(2,8043573137643249221777),(3,1013427578130317376),(4,100609676443681),(5,434216),(6,74355911599816155940028456),(7,135254360293529),(8,117659959001142),(9,170161456337580558466008478801594526564384),(10,1761333),(11,127008962437172),(12,15101255893),(13,1135030264352972840),(14,68727060750415),(15,626466878925283617644441960472),(17,1744949),(18,15503990999),(19,16980287575),(20,704565),(21,96768164429864),(22,1139516821147459636),(23,309517049897758600600194924606),(24,963886876812042281),(25,14430150813),(26,1139534415212953745),(27,15100207189),(28,1139528367697166352),(29,1581168),(30,83571205922840),(31,1108012516355809320),(32,1099005318040944749),(35,37782843009592837372649489),(37,9298122900023741440025),(38,6862981519123384008744),(39,125909182619700),(40,118208238657588),(44,1013427578130858008),(45,8486398590298805567528),(49,1013427578130890780),(51,22542136057861),(52,104465886683271),(53,14967038156),(54,1393962651314563480906905926676423795336871968),(57,84121834545192),(59,9195020328),(63,84121834528808),(68,9731907624),(69,10268778536),(71,139102583955559),(73,73672916631580),(75,100615448461398),(81,436896996301971481),(82,32040113270980228684161049),(83,1035951623716372582),(88,18777495598732707710884520402922766365),(89,14631420108),(91,14647012062339507888132),(93,2292174757820739180954049361215517),(100,12885426217),(101,8322211925),(103,14295474228),(105,10268860468),(107,10537295924),(109,14295392308),(111,10537345076),(113,10268745780),(115,14295441460),(116,10537181236),(119,14295277620),(120,1107986125325435030),(122,524329),(124,1139537164663005286),(128,32040260898990309553471513),(138,73752924623181822760329301),(139,69521425950584441463431209),(148,1008889889078911009),(151,968374534258720808),(153,1135024766794563636),(156,247720521641435143),(158,33854018585804027250196524),(164,138546787024920),(165,77380587633871626777886892),(166,127008962699470),(167,15302574166),(170,563003284164976669),(171,1040432125545472040),(173,139103322169501),(174,9076667382909312073768),(177,8154397743112306958472),(179,125358687789142),(184,17613569171887772042394912835011551239),(185,139094059835417),(186,508962289740341333),(195,954848891298914397),(196,508960090381066257),(207,88520953921552),(214,32039928803547739469381657),(218,1884201),(219,1139528367697559616),(221,126458199416918),(224,123705326895156),(226,12953264180),(239,1139511322648936488),(243,125905154768936),(245,122105418783585388707782694),(247,963875881695739968),(248,60477502054422),(252,91270472073256),(258,10847144907794660253702),(259,96768030212136),(260,100617059360808),(261,96218475716648),(262,127005338427432),(263,100616522227752),(264,127005875298344),(265,127004801294376),(267,9798992004),(270,130857386958888),(271,8486322019207656554536),(272,864788446912544809),(276,9335178527112722612397),(278,792724804889280552),(279,96768164659240),(291,7382458423),(292,100615514914840),(293,37783101327077308130410554),(294,125358755717270),(296,1040379346839592985),(297,105015642619928),(299,12483674284),(301,1031427681042202664),(306,68727664771117),(309,15369674905),(310,130303738839080),(311,1040379347040919577),(314,68723839303727),(315,12013690932),(318,3691388975),(319,1008892088639037473),(321,125357279076404),(326,12819341489),(328,7821982483390122090521),(329,1107986125392363572),(338,139103523487844),(340,562985690569449504),(343,963854438668697652),(348,563017030140936269),(349,106114751782952),(350,97318524297256),(353,97318390079528),(354,10537189428),(358,7181353014),(363,37783064393052364340650006),(365,12282388532),(366,12550823988),(370,1031448572635545640),(378,1098981675118133300),(383,7181353025),(384,2535578531065556520650690733203481),(385,963854441890103348),(388,104465886920854),(391,855784544581771304),(409,8228216244057733791768),(422,307041168527758110209454997532),(423,8322416727),(424,140750441652264),(427,139100905914420),(430,126454307004444),(431,1139533865390080096),(435,7084401000295847854108),(436,123159664861280),(437,139100905775156),(443,9298113876332685008950),(448,1135023664799686749),(449,127008023134343),(456,3800421126440300519446),(458,14362001449),(459,14295285812),(463,6166129832889946322975906448220165),(464,15301738599),(465,508960088569397265),(467,126459139588160),(469,83816571796859675474568445818597454174565989257199622),(473,917568),(479,7822239228153448603702),(481,508963389251969046),(490,3800466176180469571606),(494,139101174472756),(495,55011880739619910873260086),(496,16913318012),(497,170159960956082823346942273597896275738670),(498,14631444625),(499,127008962699410),(501,963886880704430134),(503,6510272597),(507,1008927826794635420),(508,16980549684),(510,1031441968183803928),(512,8265109736052033847348),(516,9076766458802043297844),(518,2292174755704676234238833057022001),(521,127008962699417),(522,9799016488),(524,563017030140862524),(525,8449617710283274109024),(528,1139536614974136360),(535,118208037314612),(536,869289846979493928),(537,62128917176382),(543,1031414481936941141),(545,436896998315532313),(546,76170591596807562296205337),(547,96768029425673),(549,68725986992188),(556,126458870505568),(561,1013427578131193941),(563,106113879121960),(564,436900846203306001),(565,123159664394264),(566,1040457422433624104),(568,277330608654923736974124138512),(570,7121262957747646038032),(572,69823915254531130474790952),(574,1098981675722113076),(576,1008928926104912016),(583,1040457421157728296),(586,9076798001593969688708),(589,126459139850336),(592,1008906928287809577),(599,1026875694917255192),(600,1108012517094359175),(601,122407318197095717618630660),(602,16443547700),(603,125905893629992),(605,126458199507046),(606,123709488226454),(611,3911164660520807800857),(612,9445872513898733871156),(615,1139536064413335652),(620,1108003718585311410),(627,9335083943819738267793),(630,1035896090862026780),(635,9335115473969160388796),(637,9298167925025503092800),(638,9298167936027263213632),(640,9298113859840010592280),(641,139103053660317),(651,12953575596),(656,12819292332),(662,9445872497402972569652),(664,118210855846020),(678,1013427578131185728),(696,123153691795543),(699,1823994134176776196),(701,106115556941876),(711,125358554267784),(725,436896996973273113),(734,563017030409134125),(735,1153060604707446836),(738,124807187562548),(739,117106981371928),(748,3763487110844574400551),(755,1139516820879081524),(756,118210453495860),(781,9445687834968802623504),(783,84121632800820),(800,563017027993190445),(805,125356539822121),(806,6107619350),(807,684620814129266712),(827,1787965337157812228),(829,1751958533056086060),(830,1769972931565568044),(834,19948751844240868136501252),(840,15436611648),(841,126458064961577),(856,3252519),(858,138552828133500),(862,1783483730447679532),(864,1819512527466643500),(876,1139514613868953628),(877,125909249073204),(886,14610298737421724516418),(889,1884388),(898,508942495711961105),(912,3006759),(916,1581157),(921,508960089911697440),(922,968374536339898420),(937,126458065199188),(956,16979460183),(971,15436283928),(980,16912449577),(994,68726255427661),(1024,1491011),(1025,262472608284922024940978569241),(1035,68725987008559),(1058,15436906537),(1098,15436873824),(1099,15436529718),(1100,8389378110),(1105,47832447057945),(1106,67077793439806),(1119,7932847631706153353351),(1126,8389509182),(1128,14899929223),(1130,68725785501751),(1136,35737819283488),(1147,13758939272),(1149,1153060607593439420),(1151,15302066200),(1161,1031448024155627655),(1163,6510305342),(1168,1139536614974136484),(1177,8389361724),(1180,35737819299878),(1190,139102919516317),(1195,67102467358087024095707278),(1196,436884901674164241),(1201,8389492828),(1226,15302311990),(1227,13221142610),(1234,515041091276020755919761637440),(1242,8523260544995784310824),(1247,32038858784290777862602780),(1248,562985690770677785),(1252,563003286044024861),(1253,68725181661213),(1254,68725987008574),(1261,15302557780),(1270,5756068777312087449624),(1289,127008962699430),(1290,1867817),(1299,15302656096),(1303,53332018757661),(1304,968379483134885942),(1308,14647012062339038109700),(1314,34088551653395),(1319,53332421550112),(1322,88514981232656),(1333,563003285440167968),(1337,441397847553171511),(1339,68725651284027),(1340,68727060865116),(1343,6308634671),(1349,6308765755),(1351,130857387704535),(1352,67076719501344),(1353,68723839295520),(1357,127008023158934),(1362,67076719501374),(1367,14905446628855839596585),(1371,959381083598143624),(1376,563017030140698653),(1377,14942340134597927993410),(1378,14610298741271156064322),(1386,127008492937366),(1394,33539064520742),(1403,55531511914501),(1406,436900846606229533),(1411,10738671751),(1433,15033098307),(1446,130857387729111),(1450,14227767337),(1458,127008962683044),(1471,563003285574262839),(1472,139102651064525),(1478,14430101639),(1482,292768064666312729),(1487,68727060881470),(1506,563003286044188704),(1519,122060220457095),(1536,68725987008597),(1538,262472003526792244406432153644),(1542,126459139506230),(1545,7896165820435117408342),(1564,13503521126143398363185),(1568,16912310364),(1570,436884902143983641),(1575,6308716599),(1579,423386197419933721),(1580,436896997308817433),(1582,7305658333200229924999),(1590,45634095079462),(1591,563012082741026871),(1608,105007723020320),(1637,35736074264598),(1640,702645111263600673),(1676,15033172009),(1690,12214255657),(1696,8264843975289668870229),(1709,508960090381033489),(1724,423386199433338905),(1731,10200883224),(1742,125354526449688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2690333 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xfbc0118b550015 0xdc42d40438052 0x10c1b48029008b 0x8c005859f0002) (w 0xf9c1f04001802a 0x2e000886b01b6 0x16ac008801707c1 0x2c255826b0ee2)) (q (w 0x6443540118002 0x12ea008c01110ee 0x12ac449859516ca 0x1ea400081e70022) (w 0x20ac25581328023 0x2e000800b0022 0xe5c1f980770809 0x95a008c00107ae))) (q (q (w 0x23c60940158576 0x9c00881e70ac6 0x12c2011c0010016 0xf5c1cb86230abe) (w 0x42cf8597110e 0x8a021c0230053 0x2c0138043072a 0x8e00083fc8017)) (q (w 0x407340438022 0x2e7c5b287688093 0x1243ad83790ede 0x14e00081e70016) (w 0x16cc02ac5c50add 0x13a44998963064e 0x13a02bc001096a 0x15c235804f8002)))) (q (q (q (w 0x14c0e280cf0e9e 0x2c0f380430956 0x92c44340438002 0x10c1358d8680a7) (w 0x15e00888688087 0x158c2ca80111825 0x46000805703ce 0x1904552806d1889)) (q (w 0xbdc40083790322 0x406740578c56 0x20041ea830080bb 0x315a02fc10705ee) (w 0xf0c4e68c590bb2 0x186083801d0a46 0x16ac0f38b650d21 0x63c451406d8002))) (q (q (w 0x79c02e84670e62 0x44051806d0002 0x2d9444a40118086 0x13c008800103ce) (w 0x1b600080da8023 0x442cf802910d1 0x4067878e8053 0xa445181830b3e)) (q (w 0x4407a80110086 0x14f42b8805e8023 0x10e27889628053 0x62423a405f8b6e) (w 0x1dec0aa84e90ffe 0x2004005881300ba 0x44404800103ce 0x2e02780111a6a))))) (q (q (q (q (w 0x8bc0fc828d00d1 0x3bc10b8011841e 0x40f3825b00da 0x400c8400809f) (w 0x5c0da804e8033 0x258a005c0010016 0x1fc10f404f887e 0xaf44ab4069842e)) (q (w 0x7c00285390142 0x253406b8199085e 0x1d3a00fc00106d6 0x1be3b58cd10176) (w 0x1da200fc393003d 0x5242808479173e 0x245c397806f003e 0x1d843b783790746))) (q (q (w 0x2bc240401f8eb2 0xd5c23e825680df 0x81c0fc85bf0416 0x85a039c00100e6) (w 0x4069807301c6 0x101c47b806e80e7 0x81c0fc805b17be 0x11b4045805100d2)) (q (w 0x14600081e701a6 0x8c00f853d0046 0x14a00fc0010016 0x165c4b188cd122e) (w 0x1a4c2708a7706f2 0x361c00588010826 0x1e2a029c0010292 0xac4273839b0316)))) (q (q (q (w 0x165c3a288870236 0x16e209837912b2 0xa3c0958071117d 0xb142df82210516) (w 0x4a406b894d000a 0xde41cd817f19a2 0x14c02d876f0562 0x14f41c9866f003e)) (q (w 0x34d400f83950002 0x13f4027401f803e 0x14e29e800b1036 0x16e00082af0ec5) (w 0x20a42cf853d00a1 0x400f805b038a 0xd444f6854680a3 0x2c29e866b0a02))) (q (q (w 0x79c233872f08de 0x7e202dc0010ede 0x105410b82570416 0x9dc16e84210db6) (w 0x16c1ee82f50b8a 0x16e00081e7096a 0x167c028801f0eb6 0xf7a00fc0510ede)) (q (w 0x1ad2028c52316fe 0x12ac00584b500e6 0x142037c00103ce 0x146000806f01be) (w 0x12ac0058b7f0061 0x14f433780511a6a 0xf2018c393003e 0x7c018875916fe)))))) (q (q (q (q (q (w 0x9a413680548063 0x40f38207096a 0x6dc0f38052807b 0x71440d80cb0956) (w 0x102028c0010016 0x127c4b18823078e 0x121425a80510b2e 0x14f440d84fb0196)) (q (w 0x2c25581c5036e 0x167c02d40418002 0x7c020875b0ede 0x110c402401f8062) (w 0x2a4461c40318b56 0x7ac18c824703fa 0xbfc4708399155e 0x106392819106f2))) (q (q (w 0x3a405985390929 0x13dc47d86010b82 0x35c4a6836b0992 0x83429640518002) (w 0x21542af8a131242 0x14f41c9866f0b2a 0x2c148885d10b6 0x58a029c00103ce)) (q (w 0x2534281819907ca 0x5343a940558112 0xe8c39e805507ee 0xde442d853d00a6) (w 0x167c005829110ba 0x14e005884f10b6 0x81403285cf056d 0x1ac433b86c90276)))) (q (q (q (w 0x91c5728ac51586 0x138426f834d189e 0x6b202dc00104ba 0x1be2a185470a4a) (w 0x29413e810300b6 0x238409a8399148a 0x16e0c8837905fe 0xac4020405380a6)) (q (w 0x19c259819111c2 0x1060c880530272 0x134c1df805106ed 0x150a029c53d0016) (w 0xe4c33780531006 0x1ccc407853d100e 0xc402088051026 0x7c0c8800b1002))) (q (q (w 0x79c2e281148063 0x622020c001096a 0xd4430d8783030e 0x216c29e885d0cd6) (w 0x12dc07940538002 0x95c15d83a90336 0x9dc098800b0a2e 0x12d40f382f505ba)) (q (w 0xf742e284210002 0x400581e700a6 0xb6000802c80cf 0x216c40d859f00cd) (w 0x19e00f80310016 0x16e44df85df1199 0x20a4052893312c6 0x14f441284fb1056))))) (q (q (q (q (w 0xc9c02040718002 0xd44222862b0832 0x19c038853d0cd6 0x106400801f0062) (w 0x106020803101e9 0x6dc33780510ef9 0x79c02640718016 0x12dc10b404d8002)) (q (w 0x8a412b82bb009a 0xbd4306827705ba 0x134c27186d900e2 0x40f3853d096a) (w 0x1df402a873a809b 0x20a40528d5b00e2 0x2c29e8825036e 0x12941e382e480e3))) (q (q (w 0x13403883dd0b8a 0x10407a800103ce 0x200400f803100ce 0x81c01e8014803f) (w 0xb1417a807705ba 0x40f384b50af6 0xf1c2478896807b 0x1ffc01e877b145e)) (q (w 0x2c00f88050062 0x7c409859f0002 0xc639980b0803f 0xbd2020c00b10b5) (w 0x4074404d8002 0x1c600080d280cf 0x3ba03ac00101c5 0x413b40778002)))) (q (q (q (w 0x1ee00083f880f3 0xb6a03ec0010969 0x41ee407f8002 0x20e000836a8103) (w 0xd5a042c00106cd 0x4149408d8002 0x24600085c4811f 0x179a04ac00101ad)) (q (w 0x41a640998002 0x276000864e8137 0x26fa04fc0010db5 0x42e340a18002) (w 0x5e00080168147 0x522054c0010e69 0x418140ab8002 0x2be0008132815b))) (q (q (w 0x24a058c0010505 0x430f40938002 0x2e600085e8816b 0xb1205ec00101bd) (w 0x40b840bf8002 0x30e00082e48183 0x712062c00103cd 0x412440c78002)) (q (w 0x260008008819b 0x96a067c0010811 0x40ef40d18002 0x35600081c081a7) (w 0x57206bc001025d 0x423c40d98002 0x37600084ae81b7 0x1a2000c0010941))))))) (q (q (q (q (q (q (w 0x1a606280711226 0x1c603a8071042d 0x1dbc0d18075960e 0x21d206fc01f10ea) (w 0xbc02740e1803e 0x2c14888cd0b4a 0xbe1bc801f1002 0x15dc3638065056d)) (q (w 0x40c13e86c10cfa 0xe6c09d833b0656 0x1e3c0c18b951996 0xbc522889302b6) (w 0x222c4008597018a 0x3841bc80df0956 0x37c001888681bf 0x11206fc3b301c2))) (q (q (w 0x38406f88690016 0x19bc03940459026 0x1ce063807d018a 0x1cc00f85970835) (w 0x1ce00f87650156 0x233443785cd1699 0x207c1bc8073173e 0x7c0228765018e)) (q (w 0x14602a805080e7 0x840fb8c6d0945 0x40c1508685045a 0x9fc66588e10276) (w 0x1d0404480510f0e 0x20043378705148a 0x314098800b10a2 0x1cc1bc80450726)))) (q (q (q (w 0x27c0794021803e 0x13403c800b007a 0x8440f80810122 0x4c400f807d018a) (w 0x167c022402180e6 0x7c43b8021009b 0xf46a0804e8043 0x2c428802f103e)) (q (w 0x8403984ab003e 0x207a010c04d018a 0x13bc1378787007a 0x217c428845901b6) (w 0x841af86b508d6 0x167c00f80450016 0x1a43cb4021808a 0x14601080030042))) (q (q (w 0xacc25e80350e89 0x60c09a839b01fa 0xde42ca888909da 0x1562ca8044806b) (w 0x15441180f91111 0x84022801f006a 0x13bc027403580a2 0x208c42a803d0f16)) (q (w 0x2c01a802f00aa 0xc02880c50956 0x35201ac04d0042 0xf600580590116) (w 0x213c01e81730095 0x3f40f8403d8016 0xfd410e8c5d0b9a 0x18c05f859510c6))))) (q (q (q (q (w 0x8b4150839b0306 0xe40448379018a 0xdc00380230e0a 0x265c06140398016) (w 0x17cc45288630abe 0xe40fb89390bde 0x8c1bc802f0d6a 0x2c01e8037000e)) (q (w 0x31401a8021008a 0xc44b4007809a 0xfac003801f1012 0xe003801f0016) (w 0x2c3b080110169 0x1e00180d1018a 0x32c01186270019 0x2ac0468209000e))) (q (q (w 0xc06880c500fe 0x3f4648830c801b 0x344193807f026a 0x189c00fc0030012) (w 0x32c434800d0006 0x94c26c400d8082 0x35c038862700fe 0x272017c0030043)) (q (w 0x121400880711396 0x314003802f0046 0x1e006800301a2 0xe7415084470275) (w 0x240688327018a 0x1e1d980070006 0x1c4313801f0199 0x1a006c00301ae)))) (q (q (q (w 0xc00b88550b2a 0x32c0dd40118016 0x340018007002e 0x112c22c401f8022) (w 0xc0688327002e 0x7e008801f000e 0x5c0058595014d 0x7c0068003000e)) (q (w 0x189c06c8690801b 0x3400180d1002e 0x2c04c81b6803f 0x7c00680c50006) (w 0x1654600886e8047 0x1c00180170376 0x2c00f80230d6a 0x118c2a640078022))) (q (q (w 0x7c006800b000e 0x221c2cb80078022 0x1a001c003002e 0x85a001c0030b3e) (w 0xcca003c07711a2 0x1b40518007171a 0x1d3a005c0491702 0x2ac3158ac10066)) (q (w 0x23da005c0490016 0x188c00783f1010e 0x163c1f980b4801b 0x1d845aa80030116) (w 0x1d6a005c8690016 0x2e005881b0092 0x4d407e8a9b07c1 0x64450a82ff00ae)))))) (q (q (q (q (q (w 0x1ac003400f8006 0x3c008cb8100da 0x28e4362839e801f 0xcac09a86bd0cf6) (w 0xe6413e82ff04ba 0x205200bc37911c2 0xcc008877b02aa 0x3e005800f1002)) (q (w 0xc0c88a150755 0x156c5478854803f 0x173400f8a730ab2 0x40c12e809b048e) (w 0xe64522827d122e 0xa446228017026a 0x214c42b880506f2 0x64450a8801001e))) (q (q (w 0x30e2007c0030016 0x29cc2ad82050e42 0x2b941238a91003e 0x40c12e809b0c66) (w 0xe64522827d122e 0x15c6228017026a 0x201c430886506f2 0x200450a8191001e)) (q (w 0x2e41480030016 0x3e428801110ed 0x233422685930279 0x9740078a9311aa) (w 0xde41cd839904fa 0x9fa007c00310da 0x207c024800f0066 0x2c404885110be)))) (q (q (q (w 0x3e03b82168017 0x5e50a80d700da 0x554049401f8006 0x23c07880d310ba) (w 0x7c4168a1501ae 0x2c0018627025a 0x6442f401f90d2 0x66005801f10a2)) (q (w 0x6440d80171039 0x932005c0030016 0x49400740178006 0xc4ed80170256) (w 0x2e001800b02ce 0x1bcc04583f10b1d 0xc005849d001f 0x343a140178ede))) (q (q (w 0x167442289590ece 0xfa006c003002e 0x1d64606859d0c46 0x36001800d1016) (w 0x3e24e8003001d 0x2c0068d190eca 0x5fc018819e801b 0xe8c21982ff00ea)) (q (w 0x344008379122e 0x18dc12b400d8016 0x1ec16182bd0296 0x3447f40178006) (w 0x289c00189950006 0x1494234400d8006 0x285402d89948033 0x3451380031002))))) (q (q (q (q (w 0x26a006c0030016 0x3c3ad401f84ba 0x2c00688210b3a 0x19bc00b400f8006) (w 0x20c39d8a55000a 0x19405b40058efa 0x63c00c86ed0276 0x137c26a894d000a)) (q (w 0x1df404a849d09fa 0x66412881f014a 0x21453c80171055 0x269415e88290cde) (w 0x15040c784650e76 0x1df440f88210a86 0x30433b40178006 0x1f1413280a1158a))) (q (q (w 0x2bdc052862b1266 0x6408088208047 0xbe0018825103e 0x99401180a11489) (w 0x8e052862b1266 0x8c415894d0009 0x6400b802f031e 0x1df404a8821082a)) (q (w 0xc412881f014a 0x343ff800f142a 0x16001800b1002 0x2bf444c8a7f003d) (w 0xdc41cd83991516 0x189c03f812d061a 0x35c038400d8012 0x2b5408b80a8801f)))) (q (q (q (w 0x146c6ce8627019e 0x84001812d001a 0x5e06b80be801b 0x1484069838100dd) (w 0x28540968017061a 0x189c03f849d001a 0x2400582f7059a 0x1d92006c003000a)) (q (w 0x126a007c001001e 0x4d407e80a90422 0x3c00080030012 0xe9a000c005001a) (w 0x285451880a9136a 0xc00282f70002 0x62c05d88688003 0x245c43280bd0f0a))) (q (q (w 0x20743b1885f06f2 0x16a002c0010016 0x217c4188005142a 0xc000881d0016) (w 0xc2410780ac800b 0x55405580d30a42 0x1d8c08c80bd0f0a 0x217c430859d1062)) (q (w 0x25c187400d8006 0x34c03380bf0a42 0x2a440238470801f 0x13843e28a7914d6) (w 0x1e1400786b50c56 0x293c0068a15098e 0x217c00288070012 0x2074418886110ca)))))))) (q (q (q (q (q (w 0xc005849d0002 0xc06388fe8003 0x2cc2328ab6800b 0x146c29c85370a8a) (w 0x1dc20a8531000e 0x1e44003c18500da 0x400280110066 0xd72005c00313b6)) (q (w 0x24c00187890706 0x14c00384910066 0x4002800b0c76 0x2852003c003144e) (w 0x1e003800b8006 0x2262002c0050001 0x106401182650142 0xbdc400862b09c2))) (q (q (w 0x111462080a50f12 0x20041c9801b0702 0x36001849d05ee 0x200443d80a50f11) (w 0x1bca007c00305ee 0x5401540118006 0x105405f82130862 0x3a00ac095005a)) (q (w 0x3400880150e52 0x1600380050002 0x2652003c0b11015 0x400280030172) (w 0x53c0058003144e 0x235444040018006 0x2aa002c0031042 0x4414877916fe)))) (q (q (q (w 0x12ac2d581ee8017 0x400580290196 0x3600183a08017 0x148c44381571025) (w 0x2e0058001001a 0x2c00080270f51 0x1ad42ce84ce801f 0x400584ab001e)) (q (w 0xaa4009400f8006 0x148c31582b9102e 0x460008b330ae2 0x2dfc00880090c95) (w 0x3c06480030002 0xc43f400b8016 0x2e01d800a801f 0x4600182a51101))) (q (q (w 0x2c00084ab0b32 0x272402e87888027 0x166400185231042 0x56009800b0002) (w 0x1200bcb7f1035 0x18ec291801702ea 0x202c0048bc4800b 0x14291882110a6)) (q (w 0x4c00a85990006 0x2ba002c00b0002 0x1400084ab004e 0xe4c2cc80dc802b) (w 0x2c00a80610006 0x2c2cf80050002 0x16640018006802b 0x140058015000f))))) (q (q (q (q (w 0x3742808a78802b 0xc31d80c70726 0xc6bc8852802f 0x640ba804a8033) (w 0x18ec00385230956 0x1400a8013002e 0xc51380010016 0xc02487668003)) (q (w 0x401286f2800b 0x2e0018869000f 0x41c1bc839105ad 0x3a009c00f0016) (w 0x16ec02140158b3a 0xdc024885a802f 0x55a00cc00b0002 0x5c4438275180a))) (q (q (w 0x16f43c7800d067e 0x204c004805d1526 0x643b780150026 0x18ac007888b108e) (w 0x401b885b069e 0x1664005c3b30016 0x53c0018006801b 0x2c441040078006)) (q (w 0x12ac0068010801f 0x144294011800e 0xc0038001006e 0x3443c8251000b) (w 0x440058c6f000e 0xc4ca800306f2 0x24cc26e840c801b 0x7419f89c100be)))) (q (q (w 0x1402e87891526 0x2c41c887b10a6 0x440038001006e 0x1664001800d0012) (w 0x17c1f140058016 0x1741bf837d0f12 0x21e4326801d04a2 0x202c42981070b2a)) (q (w 0x2c29e887b01ba 0x440038001006e 0x16640018801000a 0x1400740018016) (w 0x2c2cc80030002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h52 h58 h59 h60 h63 h64 h74 h79 h92 h100 h108 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u127 := (R u63 Z3211 63)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690333 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4051,(R u1 Z3 1),(R u1 Z3 1)⟩,Z954,(R (R u100 Z1866 100) u108 108),(R u121 Z2935 121)⟩,⟨⟨(R u100 Z182 100),Z4146,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1133 21),(R Z2061 u120 120),Z3327⟩,⟨Z516,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2362,Z3742⟩,⟨Z788,(R Z1574 u15 15),Z2607,Z3948⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4071,(R u1 Z39 1),(R u1 Z39 1)⟩,Z989,(R u37 Z1906 37),(R u121 Z2982 121)⟩,⟨(R u79 Z335 79),Z1182,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3471⟩,⟨Z548,(R u85 Z1488 85),Z2387,Z3821⟩,⟨(R u79 Z809 79),Z1640,(R u52 (R Z2670 u36 36) 52),Z3988⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4091,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1052 21),Z1958,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u74 (R u65 Z434 65) 74),Z1219,(R u37 Z2278 37),Z3524⟩,⟨(R (R Z639 u5 5) u15 15),Z1517,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3909⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),Z2796,(R Z4009 u120 120)⟩⟩,⟨⟨⟨Z146,Z4125,Z146,Z146⟩,(R u21 Z1081 21),(R u101 Z2000 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u74 Z498 74),(R u121 Z1274 121),Z2341,Z3641⟩,⟨Z705,Z1540,Z2537,Z3929⟩,⟨Z921,Z1763,Z2862,(R Z4030 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4056,(R u65 Z19 65),(R u65 Z19 65)⟩,Z967,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u121 Z2939 121)⟩,⟨⟨(R u100 Z186 100),Z4152,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1144 21),(R u57 Z2074 57),Z3359⟩,⟨Z528,(R Z1388 u92 92),Z2368,Z3749⟩,⟨Z792,(R u79 Z1585 79),(R Z2642 u116 116),Z3953⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4075 u120 120),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R (R Z1010 u28 28) u148 148),(R u37 Z1911 37),Z3105⟩,⟨(R Z349 u69 69),Z1193,(R Z2164 u108 108),Z3491⟩,⟨(R u79 Z555 79),Z1501,(R u63 Z2399 63),Z3854⟩,⟨(R u79 Z813 79),(R Z1653 u92 92),(R u37 (R u21 Z2720 21) 37),Z3995⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4096 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1062 85),(R u37 Z1969 37),Z3186⟩,⟨(R u65 Z443 65),(R Z1230 u120 120),(R u101 Z2304 101),Z3550⟩,⟨(R u79 Z648 79),Z1521,Z2465,Z3913⟩,⟨(R u85 (R u65 Z868 65) 85),Z1729,(R Z2802 u120 120),Z4017⟩⟩,⟨⟨⟨Z158,(R Z4129 u120 120),Z158,Z158⟩,(R u85 Z1104 85),Z2020,Z3306⟩,⟨(R u74 Z502 74),Z1288,Z2345,Z3661⟩,⟨(R u79 Z761 79),Z1544,Z2560,Z3933⟩,⟨Z925,(R Z1788 u36 36),(R u52 Z2878 52),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,Z971,(R u101 Z1890 101),(R u121 Z2943 121)⟩,⟨⟨Z288,Z4159,Z288,Z288⟩,(R u85 Z1159 85),(R u121 Z2093 121),Z3427⟩,⟨(R u79 Z539 79),(R Z1392 u92 92),Z2372,Z3773⟩,⟨Z796,(R Z1601 u127 127),Z2646,Z3959⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4083,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1038 u116 116),(R u101 Z1934 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z400,Z1200,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3501⟩,⟨Z565,Z1507,Z2413,Z3896⟩,⟨Z817,(R Z1657 u92 92),(R u101 (R u85 Z2746 85) 101),Z4000⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4115,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1068 85),(R u101 Z1985 101),Z3205⟩,⟨(R u74 Z486 74),(R u57 Z1239 57),Z2325,Z3608⟩,⟨(R Z669 u69 69),Z1529,(R Z2483 u108 108),Z3920⟩,⟨Z894,(R u100 Z1749 100),(R u63 Z2814 63),Z4021⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4135,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1108 85),(R Z2034 u36 36),Z3317⟩,⟨(R u74 Z506 74),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2349,Z3668⟩,⟨(R u79 Z769 79),Z1553,(R Z2590 u116 116),Z3938⟩,⟨Z930,(R u100 Z1799 100),(R u57 Z2927 57),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4066,(R u65 Z32 65),(R u65 Z32 65)⟩,Z982,(R u101 Z1898 101),(R u121 Z2978 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R u85 Z1169 85),(R u121 Z2106 121),Z3446⟩,⟨(R u79 Z544 79),(R u21 Z1456 21),Z2377,Z3811⟩,⟨(R u79 Z805 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u60 (R u52 Z2658 52) 60),Z3984⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4087,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1044 21),(R u101 Z1939 101),(R Z3155 u127 127)⟩,⟨Z405,Z1206,(R Z2219 u108 108),Z3517⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1513,(R u79 Z2426 79),Z3902⟩,⟨Z822,(R u37 (R u1 Z1672 1) 37),Z2768,Z4004⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4119,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R u101 Z1995 101),Z3209⟩,⟨(R u74 Z492 74),(R u57 Z1251 57),Z2333,Z3613⟩,⟨Z687,Z1536,Z2488,Z3924⟩,⟨Z901,(R u100 Z1753 100),Z2829,Z4026⟩⟩,⟨⟨⟨Z178,Z4141,Z178,Z178⟩,(R u85 Z1112 85),(R u100 Z2048 100),Z3322⟩,⟨(R u74 Z510 74),Z1353,Z2356,Z3697⟩,⟨(R u79 Z774 79),(R u63 Z1560 63),Z2594,Z3944⟩,⟨Z941,Z1811,(R u121 Z2931 121),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4052,(R u1 Z5 1),(R u1 Z5 1)⟩,Z956,(R (R u100 Z1867 100) u116 116),(R u121 Z2936 121)⟩,⟨⟨(R u100 Z183 100),Z4148,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1140 21),Z2064,Z3328⟩,⟨Z520,Z1384,Z2365,Z3745⟩,⟨Z789,Z1580,Z2613,Z3950⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4072,(R u1 Z41 1),(R u1 Z41 1)⟩,Z992,(R u37 Z1907 37),(R u121 Z3039 121)⟩,⟨Z336,Z1187,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3473⟩,⟨(R u79 Z550 79),(R u85 Z1490 85),(R u63 Z2388 63),Z3823⟩,⟨(R u79 Z810 79),Z1641,(R u37 (R u21 Z2710 21) 37),Z3990⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4092,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u74 (R u65 Z437 65) 74),Z1220,(R u37 Z2281 37),Z3525⟩,⟨(R (R Z642 u5 5) u15 15),Z1518,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3910⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1703 65) 101),Z2797,(R Z4010 u120 120)⟩⟩,⟨⟨⟨Z149,Z4126,Z149,Z149⟩,(R u21 Z1083 21),Z2009,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u74 Z499 74),(R u121 Z1277 121),Z2342,Z3645⟩,⟨(R u74 Z715 74),Z1541,Z2541,Z3930⟩,⟨Z922,Z1765,Z2863,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4057,(R u65 Z21 65),(R u65 Z21 65)⟩,Z968,(R u37 Z1879 37),(R u121 Z2940 121)⟩,⟨⟨(R u100 Z187 100),(R Z4154 u120 120),(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1156 85),(R u57 Z2076 57),Z3388⟩,⟨Z532,(R Z1389 u92 92),Z2369,Z3752⟩,⟨Z793,(R u79 Z1587 79),(R Z2643 u116 116),Z3954⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4077,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1016,(R u37 Z1913 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z353,Z1196,Z2170,Z3495⟩,⟨(R u79 Z556 79),Z1503,(R Z2404 u15 15),Z3866⟩,⟨Z814,(R Z1654 u92 92),(R u101 (R u85 Z2736 85) 101),Z3996⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4099,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1064 85),(R u37 Z1970 37),Z3198⟩,⟨(R u65 Z446 65),(R Z1231 u120 120),(R u101 Z2316 101),Z3598⟩,⟨(R u79 Z656 79),Z1524,Z2469,(R Z3914 u120 120)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1730,(R Z2803 u120 120),Z4018⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4131,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1105 85),Z2025,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨(R u74 Z503 74),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2346,Z3663⟩,⟨(R u79 Z764 79),Z1545,(R (R Z2566 u58 58) u178 178),Z3934⟩,⟨Z927,(R u100 Z1796 100),(R (R Z2883 u64 64) u184 184),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4061 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,Z972,(R u101 Z1891 101),(R u121 Z2944 121)⟩,⟨⟨Z289,(R Z4163 u120 120),Z289,Z289⟩,(R u85 Z1166 85),(R u121 Z2096 121),Z3428⟩,⟨Z541,Z1393,Z2373,Z3774⟩,⟨Z797,Z1606,(R u60 (R u52 Z2649 52) 60),Z3981⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4084,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1936 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z401,Z1202,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3503⟩,⟨Z570,Z1510,(R u79 Z2415 79),Z3898⟩,⟨Z818,(R Z1658 u92 92),Z2753,Z4001⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4116,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1069 85),(R u101 Z1986 101),Z3206⟩,⟨(R u74 Z488 74),(R u57 Z1242 57),Z2329,Z3610⟩,⟨Z671,Z1530,(R Z2484 u108 108),Z3921⟩,⟨Z897,(R u100 Z1750 100),(R u63 Z2815 63),Z4023⟩⟩,⟨⟨⟨Z175,Z4136,Z175,Z175⟩,(R u85 Z1109 85),(R u100 Z2042 100),Z3318⟩,⟨(R u74 Z507 74),(R u74 Z1334 74),Z2351,Z3670⟩,⟨(R u79 Z771 79),Z1554,(R Z2591 u116 116),Z3941⟩,⟨Z932,(R u100 Z1800 100),(R u57 Z2928 57),Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4068,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z983,(R u101 Z1901 101),(R u121 Z2979 121)⟩,⟨(R u79 Z331 79),(R u85 Z1170 85),Z2112,Z3447⟩,⟨(R u79 Z545 79),(R u21 Z1461 21),Z2382,Z3816⟩,⟨(R u79 Z806 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u52 Z2660 52),Z3985⟩⟩,⟨⟨⟨Z88,Z4088,Z88,Z88⟩,(R u21 Z1046 21),(R u101 Z1940 101),Z3158⟩,⟨Z406,Z1213,(R Z2220 u108 108),Z3519⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1514,(R Z2429 u127 127),Z3903⟩,⟨Z823,(R u37 (R u1 Z1677 1) 37),Z2770,Z4006⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4120 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1077 21),(R u101 Z1996 101),Z3210⟩,⟨(R u74 Z495 74),(R u121 Z1265 121),Z2335,Z3632⟩,⟨(R u74 Z698 74),Z1537,(R u57 Z2490 57),Z3925⟩,⟨Z903,(R u100 Z1754 100),(R (R Z2853 u120 120) u127 127),Z4027⟩⟩,⟨⟨⟨Z179,Z4142,Z179,Z179⟩,Z1129,(R u100 Z2050 100),Z3323⟩,⟨(R u74 Z511 74),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2358,Z3701⟩,⟨(R u79 Z775 79),(R u63 Z1562 63),(R u52 Z2600 52),Z3945⟩,⟨Z944,Z1817,(R u121 Z2932 121),(R Z4046 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4054,(R u1 Z9 1),(R u1 Z9 1)⟩,Z959,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u121 Z2937 121)⟩,⟨⟨Z184,Z4149,Z184,Z184⟩,(R u21 Z1142 21),(R u57 Z2067 57),Z3351⟩,⟨Z521,Z1385,Z2366,Z3746⟩,⟨Z790,(R u79 Z1582 79),(R (R Z2620 u59 59) u179 179),Z3951⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4073,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u52 Z993 52),(R u37 Z1908 37),(R u121 Z3040 121)⟩,⟨(R u79 Z343 79),Z1190,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3488⟩,⟨(R u79 Z551 79),Z1496,(R u63 Z2390 63),Z3824⟩,⟨(R u79 Z811 79),Z1646,(R u37 (R u21 Z2716 21) 37),Z3991⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4094,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1060 85),(R u37 Z1960 37),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u74 (R u65 Z440 65) 74),Z1222,(R u37 Z2287 37),Z3545⟩,⟨(R u79 Z645 79),Z1519,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3911⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),Z2798,Z4013⟩⟩,⟨⟨⟨Z152,Z4127,Z152,Z152⟩,(R u21 Z1085 21),Z2011,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R u74 Z500 74),(R u121 Z1280 121),Z2343,Z3649⟩,⟨Z721,Z1542,(R u52 Z2553 52),Z3931⟩,⟨Z923,Z1782,(R u52 Z2866 52),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121)⟩,⟨⟨Z284,(R Z4155 u120 120),Z284,Z284⟩,(R u85 Z1157 85),(R u57 Z2080 57),Z3424⟩,⟨(R Z534 u15 15),(R Z1390 u92 92),Z2370,Z3756⟩,⟨Z794,(R u79 Z1591 79),(R Z2644 u116 116),Z3956⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4081,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1036 u92 92),(R u101 Z1932 101),(R u57 Z3111 57)⟩,⟨(R Z376 u136 136),Z1197,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3498⟩,⟨(R u79 Z557 79),Z1504,Z2409,Z3868⟩,⟨Z815,(R Z1655 u92 92),(R u101 (R u85 Z2742 85) 101),Z3997⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4100,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1065 85),(R u37 Z1972 37),Z3199⟩,⟨(R u65 Z449 65),(R Z1232 u120 120),(R u101 Z2320 101),Z3601⟩,⟨(R u79 Z657 79),Z1525,Z2471,Z3916⟩,⟨(R u85 (R u65 Z875 65) 85),Z1732,Z2806,Z4019⟩⟩,⟨⟨⟨Z172,Z4133,Z172,Z172⟩,(R u85 Z1106 85),Z2026,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨(R u74 Z504 74),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2347,Z3665⟩,⟨(R u79 Z765 79),Z1546,(R Z2588 u116 116),Z3935⟩,⟨Z928,(R u100 Z1797 100),(R u57 Z2924 57),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4063,(R u65 Z27 65),(R u65 Z27 65)⟩,Z979,(R u101 Z1894 101),(R u121 Z2945 121)⟩,⟨(R Z296 u69 69),(R u85 Z1167 85),(R u121 Z2100 121),Z3430⟩,⟨Z542,(R u21 Z1449 21),Z2374,Z3795⟩,⟨(R Z801 u15 15),Z1609,(R u60 (R u52 Z2652 52) 60),Z3982⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4085,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1937 101),(R u121 Z3137 121)⟩,⟨Z403,Z1204,(R Z2217 u108 108),Z3505⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1511,(R u79 Z2417 79),Z3900⟩,⟨Z819,Z1659,Z2764,Z4002⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4117,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1073 85),(R u101 Z1987 101),Z3207⟩,⟨(R u74 Z489 74),(R u57 Z1245 57),Z2330,Z3611⟩,⟨Z674,Z1532,(R Z2486 u108 108),Z3922⟩,⟨Z898,(R u100 Z1751 100),(R u63 Z2823 63),Z4024⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4137 u120 120),(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1110 85),(R u100 Z2044 100),Z3319⟩,⟨(R u74 Z508 74),(R Z1336 u92 92),Z2353,Z3689⟩,⟨(R u79 Z772 79),(R u63 Z1557 63),Z2592,Z3942⟩,⟨Z934,(R u100 Z1801 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4043⟩⟩⟩,⟨⟨⟨⟨Z35,Z4069,Z35,Z35⟩,Z985,(R u101 (R Z1904 u69 69) 101),(R u121 Z2980 121)⟩,⟨Z333,(R u85 Z1171 85),Z2117,Z3449⟩,⟨Z546,(R u85 Z1475 85),Z2383,Z3817⟩,⟨(R u79 Z807 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u60 (R u52 Z2662 52) 60),Z3986⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4089,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1048 21),(R u101 Z1941 101),Z3178⟩,⟨(R u1 Z421 1),Z1214,(R Z2221 u108 108),Z3521⟩,⟨(R u74 Z592 74),Z1515,Z2435,Z3907⟩,⟨Z830,(R u37 (R u1 Z1678 1) 37),Z2771,Z4007⟩⟩,⟨⟨⟨Z139,Z4122,Z139,Z139⟩,(R u21 Z1078 21),(R u101 Z1998 101),(R u63 Z3227 63)⟩,⟨(R u74 Z496 74),(R u121 Z1268 121),Z2339,Z3635⟩,⟨(R u74 Z702 74),Z1538,Z2511,Z3926⟩,⟨Z906,Z1755,(R (R Z2856 u120 120) u127 127),Z4028⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4143,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1130 21),Z2052,Z3325⟩,⟨Z512,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2359,Z3703⟩,⟨(R u79 Z776 79),(R u63 Z1566 63),(R u52 Z2601 52),Z3946⟩,⟨Z945,(R u100 Z1845 100),(R u121 Z2933 121),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4055,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z962,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z2938 121)⟩,⟨⟨(R u100 Z185 100),(R Z4150 u120 120),(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1143 21),(R u57 Z2070 57),Z3357⟩,⟨Z522,Z1387,Z2367,Z3747⟩,⟨Z791,Z1584,(R Z2641 u116 116),Z3952⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4074,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1001,(R u37 Z1910 37),(R u121 Z3041 121)⟩,⟨(R u79 Z344 79),Z1191,(R u74 Z2161 74),Z3489⟩,⟨Z554,Z1500,(R u63 Z2394 63),Z3825⟩,⟨(R u79 Z812 79),Z1647,(R u37 (R u21 Z2719 21) 37),Z3992⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4095 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1061 85),(R u37 Z1961 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u74 (R u65 Z441 65) 74),Z1225,(R Z2299 u173 173),Z3546⟩,⟨(R u79 Z647 79),Z1520,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3912⟩,⟨(R u85 (R u65 Z862 65) 85),Z1712,Z2799,Z4014⟩⟩,⟨⟨⟨Z155,Z4128,Z155,Z155⟩,(R u85 Z1103 85),Z2019,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u74 Z501 74),Z1282,Z2344,Z3651⟩,⟨(R u79 Z751 79),Z1543,(R u52 Z2557 52),Z3932⟩,⟨Z924,Z1785,(R u52 Z2871 52),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4059,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,(R u101 Z1889 101),(R u121 Z2942 121)⟩,⟨⟨Z287,Z4158,Z287,Z287⟩,(R u85 Z1158 85),Z2086,Z3425⟩,⟨(R Z538 u15 15),(R Z1391 u92 92),Z2371,Z3757⟩,⟨Z795,(R u79 Z1596 79),(R Z2645 u116 116),(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4082,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1933 101),(R u57 Z3112 57)⟩,⟨Z399,Z1199,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3500⟩,⟨Z558,Z1506,(R u79 Z2412 79),Z3895⟩,⟨Z816,Z1656,(R u101 (R u85 Z2745 85) 101),Z3998⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4114,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),(R u37 Z1973 37),Z3204⟩,⟨(R u65 Z450 65),Z1235,(R u101 Z2322 101),Z3602⟩,⟨(R u79 Z660 79),Z1527,(R Z2482 u108 108),Z3918⟩,⟨Z883,(R Z1735 u36 36),(R u63 Z2811 63),Z4020⟩⟩,⟨⟨⟨Z173,Z4134,Z173,Z173⟩,(R u85 Z1107 85),Z2031,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨(R u74 Z505 74),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2348,Z3666⟩,⟨(R u79 Z766 79),Z1547,(R Z2589 u116 116),(R Z3936 u120 120)⟩,⟨Z929,(R u100 Z1798 100),(R u57 Z2925 57),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4065,(R u65 Z31 65),(R u65 Z31 65)⟩,Z980,(R u101 Z1895 101),(R u121 Z2977 121)⟩,⟨(R Z298 u69 69),(R u85 Z1168 85),(R u121 Z2102 121),Z3441⟩,⟨(R u79 Z543 79),(R u21 Z1452 21),Z2375,Z3810⟩,⟨(R u79 Z804 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u60 (R u52 Z2656 52) 60),Z3983⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4086,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1938 101),(R u121 Z3138 121)⟩,⟨Z404,Z1205,(R Z2218 u108 108),Z3506⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1512,(R u79 Z2421 79),Z3901⟩,⟨Z821,(R u37 (R u1 Z1666 1) 37),Z2767,Z4003⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4118,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1988 101),Z3208⟩,⟨(R u74 Z491 74),(R u57 Z1248 57),Z2332,Z3612⟩,⟨Z681,Z1533,(R Z2487 u108 108),Z3923⟩,⟨Z900,(R u100 Z1752 100),(R u63 Z2824 63),Z4025⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4139,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1111 85),Z2046,Z3321⟩,⟨(R u74 Z509 74),Z1341,Z2354,Z3694⟩,⟨(R u79 Z773 79),Z1558,(R Z2593 u116 116),Z3943⟩,⟨Z936,Z1808,(R u121 Z2930 121),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4070,(R u1 Z38 1),(R u1 Z38 1)⟩,Z988,Z1905,(R u121 Z2981 121)⟩,⟨(R u79 Z334 79),Z1180,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3469⟩,⟨Z547,(R u85 Z1487 85),(R u63 Z2385 63),Z3820⟩,⟨(R u79 Z808 79),Z1635,(R u60 (R u52 Z2665 52) 60),Z3987⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4090,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1050 21),Z1957,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z429 u10 10) u137 137),Z1216,Z2222,Z3522⟩,⟨(R (R Z616 u92 92) u108 108),Z1516,Z2439,Z3908⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),Z2776,Z4008⟩⟩,⟨⟨⟨Z141,Z4124,Z141,Z141⟩,(R u21 Z1080 21),(R u101 Z1999 101),(R u63 Z3231 63)⟩,⟨(R u74 Z497 74),(R u121 Z1271 121),Z2340,Z3639⟩,⟨(R u74 Z703 74),Z1539,(R u121 Z2516 121),Z3927⟩,⟨Z920,Z1758,(R u52 Z2860 52),Z4029⟩⟩,⟨⟨⟨Z181,(R Z4144 u120 120),Z181,Z181⟩,(R u21 Z1131 21),(R u100 Z2055 100),Z3326⟩,⟨Z515,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2361,Z3706⟩,⟨Z777,(R u63 Z1571 63),(R u52 Z2604 52),Z3947⟩,⟨Z953,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u121 Z2934 121),Z4050⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
