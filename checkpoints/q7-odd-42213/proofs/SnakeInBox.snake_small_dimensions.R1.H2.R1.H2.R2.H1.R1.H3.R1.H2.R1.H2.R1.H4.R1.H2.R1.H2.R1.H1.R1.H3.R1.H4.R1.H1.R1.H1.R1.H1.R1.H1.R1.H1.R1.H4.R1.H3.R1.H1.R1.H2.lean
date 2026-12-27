import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2755209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126456722931776) (lf 57349) (lf 57349)) (lf 3020201997) (lf 6107619411) (lf 3350935)) (node (node (lf 6198790635083801870468) (lf 16644882534) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1482905) (lf 53332555767837) (lf 3506497)) (node (lf 117108257235077) (lf 581699) (lf 1892455) (lf 3244399)) (node (lf 123708011454621) (lf 12175328519692063703106) (lf 16040960233) (lf 138548935098396))) (node (node (node (lf 2483200005) (lf 15436636262) (lf 2483200005) (lf 2483200005)) (lf 7449468967) (lf 1540282755446358038) (lf 3358995)) (node (lf 918828892453732493) (lf 68723570860085) (lf 69825498701911) (lf 3244363)) (node (lf 118207768879239) (lf 125907840344261) (lf 57731273269289) (lf 3539325)) (node (lf 55528894308389) (lf 15906513101) (lf 2072825) (lf 15033720928))) (node (node (node (lf 4764917767) (lf 117661971955796) (lf 4764917767) (lf 4764917767)) (lf 35737416605737) (lf 119311441764505) (lf 3359007)) (node (lf 7674566190327676371080) (lf 139101174472877) (lf 140202833862863) (lf 3473751)) (node (lf 1946378259) (lf 56629748359175) (lf 909419) (lf 123154966773776)) (node (lf 15503532199) (lf 16040714439) (lf 8523833403) (lf 109962437656616))) (node (node (node (lf 40134925950981) (lf 139652339056726) (lf 40134925950981) (lf 40134925950981)) (lf 3557187603) (lf 9150562459341049888920) (lf 3309867)) (node (lf 46732801122323) (lf 12953575599) (lf 1013431976446263456) (lf 3424613)) (node (lf 103914654638221) (lf 44535120453641) (lf 9298226494919463764140) (lf 125354526933016)) (node (lf 483373) (lf 14027448521) (lf 1720444884026638398) (lf 117659824472116)))) (node (node (node (node (lf 1335429) (lf 138551351017536) (lf 1335429) (lf 1335429)) (lf 12685025453) (lf 1531274456545771588) (lf 3514795)) (node (node (lf 1155085) (lf 2031851) (lf 1155085) (lf 1155085)) (lf 2040001) (lf 68725718556749) (lf 3227973)) (node (lf 7822230220957885309060) (lf 1630403) (lf 13208364209916567142438) (lf 3482023)) (node (lf 864779649611399312) (lf 1925327) (lf 130857723297968) (lf 12080021539))) (node (node (node (lf 10000343173) (lf 16913031292) (lf 10000343173) (lf 10000343173)) (lf 91277957943850287122137102) (lf 122610110881991) (lf 3424537)) (node (lf 5301723143) (lf 68723839311925) (lf 8523620447) (lf 3178833)) (node (lf 963853893275631750) (lf 125908377247941) (lf 16712016103) (lf 3441023)) (node (lf 125905692598437) (lf 1695823) (lf 2072805) (lf 15436374118))) (node (node (node (lf 10134560903) (lf 14227955796) (lf 10134560903) (lf 10134560903)) (lf 11215841098488869093392) (lf 136903762043081) (lf 3227943)) (node (lf 7674638256168252833928) (lf 7084401006900703232156) (lf 1144037465621479630) (lf 3391835)) (node (lf 102814874558611) (lf 118211393167559) (lf 1958123) (lf 85772107743256)) (node (lf 8486285992611741450374) (lf 8781650092566125265038) (lf 1711436586065690716) (lf 125355600674856))) (node (node (node (lf 40134926082057) (lf 15772418144) (lf 40134926082057) (lf 40134926082057)) (lf 11363464594523139899412) (lf 6376087635) (lf 3211569)) (node (lf 29138736029701) (lf 17114325167) (lf 123709555343520) (lf 3359079)) (node (lf 1812127759) (lf 99135754491495030974873608) (lf 61029808201775) (lf 16644243480)) (node (lf 1417379) (lf 14027432137) (lf 17114579134) (lf 12080472116)))) (node (node (node (node (lf 1597575) (lf 14227767363) (lf 1597575) (lf 1597575)) (lf 15906218125) (lf 1531274456545656852) (lf 3178761)) (node (node (lf 9887797121270329483268) (lf 17047576702) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1116998272785121432) (lf 105180088500219139439820828) (lf 3375433)) (node (lf 1677910023) (lf 55531042054213) (lf 130857454854342) (lf 3449251)) (node (lf 417827) (lf 5436448837) (lf 129757943038128) (lf 1597603))) (node (node (node (lf 7231862348606289805445) (lf 123158724870216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452263) (lf 122060287959238) (lf 3244315)) (node (lf 113261375774854) (lf 33538661785629) (lf 69825364418639) (lf 3391829)) (node (lf 1261021641035644936) (lf 8412634141899923931268) (lf 16712016101) (lf 10939924496)) (node (lf 1368103) (lf 5436465167) (lf 1876149) (lf 16912449571))) (node (node (node (lf 13356032135) (lf 139652204838996) (lf 13356032135) (lf 13356032135)) (lf 11879702673) (lf 123709622493337) (lf 3408169)) (node (lf 10134659219) (lf 69823350956091) (lf 1585320401457348688) (lf 3375457)) (node (lf 102265051635858) (lf 127007083520135) (lf 13429720636300764741676) (lf 98966247473176)) (node (lf 57727649128457) (lf 53331750412305) (lf 1711436585126035516) (lf 16644374568))) (node (node (node (lf 110511187370119) (lf 126459138850916) (lf 110511187370119) (lf 110511187370119)) (lf 11363464594523139899412) (lf 53332555817045) (lf 3473717)) (node (lf 46731190509573) (lf 1441187619047702576) (lf 59930430971941) (lf 3506535)) (node (lf 1288081172219478030) (lf 8560262142083443769540) (lf 17114718439) (lf 98966515908636)) (node (lf 1532079) (lf 14027432081) (lf 3162371) (lf 139650057355316)))) (node (node (node (node (lf 872488965) (lf 15033983072) (lf 872488965) (lf 872488965)) (lf 4228259887) (lf 1761367) (lf 3326221)) (node (lf 112710479126669) (lf 104466222637210) (lf 53332690034775) (lf 3490121)) (node (lf 5838659591) (lf 55531042021381) (lf 130857387475110) (lf 3391869)) (node (lf 1351717) (lf 6241755205) (lf 811091) (lf 14228414548))) (node (node (node (lf 4764803079) (lf 15772221512) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 122060220711062) (lf 3391773)) (node (lf 10035244958226898321416) (lf 103916399665309) (lf 123710025195735) (lf 3539285)) (node (lf 14563877013) (lf 47834058006599) (lf 16712016041) (lf 13087408144)) (node (lf 10847144907794593103878) (lf 7449731087) (lf 8523849851) (lf 98967321215016))) (node (node (node (lf 40133852209159) (lf 14362173526) (lf 40133852209159) (lf 40133852209159)) (lf 11879653521) (lf 136904298930377) (lf 3522857)) (node (lf 15944596496403) (lf 8523341883) (lf 193520556818512) (lf 3514795)) (node (lf 10478164998020038606868) (lf 8486430125394151096454) (lf 15906676909) (lf 109961363914776)) (node (lf 10920940892388331929608) (lf 12396644407632502292552) (lf 69826438225983) (lf 12080144436))) (node (node (node (lf 110511187370117) (lf 138553766936676) (lf 110511187370117) (lf 110511187370117)) (lf 1368215) (lf 51133398294557) (lf 3375425)) (node (lf 86321931657363) (lf 106115557105825) (lf 13134568226422340206628) (lf 3244397)) (node (lf 88521223381137) (lf 8560262142083443753096) (lf 17114718383) (lf 117658213859356)) (node (lf 1417261) (lf 15101206673) (lf 3252619) (lf 116561118134336))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12885778496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234853) (lf 5839151123) (lf 3416479)) (node (node (lf 7379454317793297612932) (lf 138553901154406) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 2039989) (lf 68725987057741) (lf 3522881)) (node (lf 117108525670533) (lf 680003) (lf 13208364209916567371846) (lf 3285391)) (node (lf 123705863905425) (lf 1695949) (lf 16040960209) (lf 139648446742556))) (node (node (node (lf 4630683653) (lf 2031683) (lf 4630683653) (lf 4630683653)) (lf 4228243471) (lf 1540278906820018198) (lf 3178773)) (node (lf 1140973575) (lf 68723570860061) (lf 6510338135) (lf 3260747)) (node (lf 14429659287) (lf 112713432342661) (lf 57731139051561) (lf 3359103)) (node (lf 55528088969221) (lf 15906480325) (lf 2040037) (lf 15301640227))) (node (node (node (lf 4765048839) (lf 123159530176596) (lf 4765048839) (lf 4765048839)) (lf 26941055115281) (lf 123709622509769) (lf 3408159)) (node (lf 7674638247921714299016) (lf 139101174472861) (lf 140202699612375) (lf 3490135)) (node (lf 3959660571) (lf 56630687948871) (lf 876643) (lf 16644177936)) (node (lf 127004935774343) (lf 13893165199) (lf 2072701) (lf 116559507521576))) (node (node (node (lf 22541666230281) (lf 125359358771296) (lf 22541666230281) (lf 22541666230281)) (lf 1482805) (lf 1794139) (lf 3326251)) (node (lf 15944596496389) (lf 17114341567) (lf 123709958062240) (lf 3457381)) (node (lf 720662262378037388) (lf 57729796874249) (lf 1957999) (lf 126454038577176)) (node (lf 876591) (lf 15101206735) (lf 14093884496544365527102) (lf 123157382692916)))) (node (node (node (node (lf 1597573) (lf 139650862661696) (lf 1597573) (lf 1597573)) (lf 15906250925) (lf 1531274456545771540) (lf 3547567)) (node (node (lf 15944059559941) (lf 16912449643) (lf 15944059559941) (lf 15944059559941)) (lf 1384601) (lf 51132995575837) (lf 3293509)) (node (lf 1237015) (lf 1613893) (lf 13208364209366475784230) (lf 3359091)) (node (lf 1008911880453030032) (lf 1794243) (lf 1071986469257216176) (lf 12080930868))) (node (node (node (lf 13221568645) (lf 17047249022) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 122610110881943) (lf 3473689)) (node (lf 5301985295) (lf 35738221912093) (lf 69825364451415) (lf 3293521)) (node (lf 1253401) (lf 117111747289221) (lf 15638257865) (lf 3506559)) (node (lf 125905692565637) (lf 5436465223) (lf 2072789) (lf 1925283))) (node (node (node (lf 13355786375) (lf 15772319828) (lf 13355786375) (lf 13355786375)) (lf 11215908654132681342992) (lf 119311441666201) (lf 3309863)) (node (lf 1812127763) (lf 9298023808194401697964) (lf 1144037465621446862) (lf 3178845)) (node (lf 120407060603027) (lf 127007486189767) (lf 1941613) (lf 10200834072)) (node (lf 1384489) (lf 1712209) (lf 1711436586065690684) (lf 126455112319016))) (node (node (node (lf 79791760533807327459983364) (lf 16644833376) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1387141674136125476) (lf 104576584825608357357961242) (lf 3375413)) (node (lf 46730922074117) (lf 1581121) (lf 6913040483) (lf 3408231)) (node (lf 4228079639) (lf 12101532526851584983048) (lf 69826438094895) (lf 138548666662936)) (node (lf 1532077) (lf 114912724066449) (lf 140203706269886) (lf 15772057652)))) (node (node (node (node (lf 1335443) (lf 14228676692) (lf 1335443) (lf 1335443)) (lf 8707709976289488437388) (lf 14564368581) (lf 3178765)) (node (node (lf 9887797121271134789636) (lf 16913465468) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1531963) (lf 105181121531399715726917660) (lf 3408201)) (node (lf 5838675991) (lf 46734143692805) (lf 130857454854310) (lf 3187075)) (node (lf 811043) (lf 6241787981) (lf 1007715) (lf 13422362659))) (node (node (node (lf 1105927) (lf 125357748158536) (lf 1105927) (lf 1105927)) (lf 12819226767) (lf 999917878962077846) (lf 3277083)) (node (lf 1187857) (lf 68723570810925) (lf 6376054863) (lf 3424597)) (node (lf 153933305790472) (lf 8412670170696942895236) (lf 15638241481) (lf 92368640737296)) (node (lf 25841275035655) (lf 6375989319) (lf 1745077) (lf 16912769148))) (node (node (node (lf 1122313) (lf 123159664394326) (lf 1122313) (lf 1122313)) (lf 11879686313) (lf 136903762026697) (lf 3424553)) (node (lf 10403111059) (lf 4362592303) (lf 1585320401457348688) (lf 3408225)) (node (lf 119859250946194) (lf 127008023109831) (lf 13429788191944845393964) (lf 105563317338136)) (node (lf 10920688686960707141640) (lf 53331750395977) (lf 16980484285) (lf 138549740404776))) (node (node (node (lf 110512261111943) (lf 15301697636) (lf 110512261111943) (lf 110512261111943)) (lf 1387141674136010772) (lf 68725987057755) (lf 3506485)) (node (lf 46732801187861) (lf 175926223028284) (lf 57731139018789) (lf 3539303)) (node (lf 1288081174635429910) (lf 7969930299079227113608) (lf 16040911055) (lf 105563585773596)) (node (lf 1925295) (lf 15101206729) (lf 3187075) (lf 12885450816)))) (node (node (node (node (lf 2483101701) (lf 15301640259) (lf 2483101701) (lf 2483101701)) (lf 3288719375) (lf 52232641470535) (lf 3211535)) (node (lf 112710479093893) (lf 1548349) (lf 69825498701915) (lf 3539273)) (node (lf 10268893331) (lf 97926090784102505085681668) (lf 1908841) (lf 3416479)) (node (lf 29140078370853) (lf 7315497029) (lf 811059) (lf 14362001443))) (node (node (node (lf 1543626759) (lf 16644636744) (lf 1543626759) (lf 1543626759)) (lf 35737416622121) (lf 123709622509781) (lf 3440925)) (node (lf 10035389073414974177288) (lf 139100906021021) (lf 140202833862875) (lf 3359063)) (node (lf 14563877001) (lf 56630151028807) (lf 15638012073) (lf 109960827043856)) (node (lf 11745435815) (lf 14027448519) (lf 8389615707) (lf 105564391079976))) (node (node (node (lf 40134925950983) (lf 15772336214) (lf 40134925950983) (lf 40134925950983)) (lf 12953460881) (lf 123709622395033) (lf 3162411)) (node (lf 29138736029715) (lf 8523341871) (lf 193520556802128) (lf 3539297)) (node (lf 10478164998020038606860) (lf 8486466157489704943750) (lf 16980484301) (lf 116558433779736)) (node (lf 10920940892388331913224) (lf 12396576851988690042896) (lf 1720444884832075870) (lf 13087703092))) (node (node (node (lf 110512261111941) (lf 139653278580836) (lf 110512261111941) (lf 110512261111941)) (lf 12752044182) (lf 68725718605853) (lf 3408193)) (node (lf 117108525670547) (lf 12953460897) (lf 13134550210374361710628) (lf 3309933)) (node (lf 123705863938201) (lf 647245) (lf 16040714415) (lf 123155772080156)) (node (lf 3288703013) (lf 5839167571) (lf 3260675) (lf 117660629778496))))) (node (node (node (node (node (lf 1106053) (lf 15772155968) (lf 1106053) (lf 1106053)) (lf 7315234829) (lf 1744981) (lf 3449251)) (node (node (lf 7379454317793767399558) (lf 139653412798566) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1581225) (lf 53332555702301) (lf 3547567)) (node (lf 7822230220957885309074) (lf 811075) (lf 13208364209916567371814) (lf 3309935)) (node (lf 123708011454617) (lf 1794253) (lf 15906709713) (lf 11274616867))) (node (node (node (lf 4630814725) (lf 2031811) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 1540282755446259734) (lf 3375385)) (node (lf 3154255887) (lf 35738221977645) (lf 69825498701903) (lf 3293515)) (node (lf 14429642899) (lf 117111478853765) (lf 1621353597059530792) (lf 3383707)) (node (lf 55528894341157) (lf 15906480269) (lf 2040021) (lf 15302156388))) (node (node (node (lf 79187223900077411688054791) (lf 125358553464916) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 35737416605713) (lf 136904298930391) (lf 3522847)) (node (lf 7674638256168252850316) (lf 103915996946589) (lf 140202699579599) (lf 3539287)) (node (lf 6107144219) (lf 56630687883271) (lf 1007723) (lf 138548129792016)) (node (lf 15503581351) (lf 16040845519) (lf 68727732019293) (lf 117659019165736))) (node (node (node (lf 40133852274697) (lf 126458870415456) (lf 40133852274697) (lf 40133852274697)) (lf 33538661834773) (lf 6376104027) (lf 3440943)) (node (lf 29139004497941) (lf 140200686117039) (lf 123709957996704) (lf 3506533)) (node (lf 846764701413228692) (lf 12101532530700077023300) (lf 69826438291535) (lf 10201423896)) (node (lf 10994736881380318609442) (lf 123709085573265) (lf 17114710238) (lf 125356405981236)))) (node (node (node (node (lf 1204359) (lf 13422362691) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 1531270608053633044) (lf 3358983)) (node (node (lf 24740957921293) (lf 16913358972) (lf 24740957921293) (lf 24740957921293)) (lf 2039977) (lf 68725718556701) (lf 3342661)) (node (lf 1677910035) (lf 46734412161093) (lf 128108608413863) (lf 3391859)) (node (lf 303139) (lf 1053962173398220994) (lf 130857723101360) (lf 12885426211))) (node (node (node (lf 10000375941) (lf 116561655005256) (lf 10000375941) (lf 10000375941)) (lf 16040468655) (lf 119311441649815) (lf 3490073)) (node (lf 9961593105863934074886) (lf 68723839311917) (lf 6376087639) (lf 3342673)) (node (lf 1261021641035644936) (lf 125907840311429) (lf 15638257833) (lf 3539327)) (node (lf 6641602578041397330052) (lf 6376005711) (lf 2072757) (lf 2031651))) (node (node (node (lf 13355835527) (lf 16644735060) (lf 13355835527) (lf 13355835527)) (lf 11879702697) (lf 136903762043033) (lf 3326247)) (node (lf 5570224147) (lf 1564735) (lf 1144036915530088654) (lf 3277149)) (node (lf 120409073885339) (lf 127008023060679) (lf 68726792429645) (lf 10939990040)) (node (lf 22542605918217) (lf 53331750412361) (lf 1711436586065559612) (lf 11275165736))) (node (node (node (lf 79791760605864921497911300) (lf 138553498501216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1387141674136125460) (lf 14967070875) (lf 3391797)) (node (lf 46732801155093) (lf 35738356260913) (lf 1876069) (lf 3424615)) (node (lf 6375563287) (lf 12101532530700077023240) (lf 13503516619794991923246) (lf 139648178307096)) (node (lf 1925293) (lf 15101206733) (lf 140203706269886) (lf 16644472884)))) (node (node (node (node (lf 1597587) (lf 14362001475) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 14564368533) (lf 3244301)) (node (node (lf 86321394720901) (lf 17047683198) (lf 86321394720901) (lf 86321394720901)) (lf 12685107355) (lf 105181121517887267174711324) (lf 3424585)) (node (lf 47830433718279) (lf 55530236715013) (lf 127558852591782) (lf 3219847)) (node (lf 1351843) (lf 7315529805) (lf 1007699) (lf 13423108168))) (node (node (node (lf 1543577607) (lf 126457259802696) (lf 1543577607) (lf 1543577607)) (lf 16040583343) (lf 122060287959190) (lf 3326235)) (node (lf 44533509398541) (lf 68723570810909) (lf 8523604055) (lf 3473749)) (node (lf 153933305774088) (lf 8412670172895966150788) (lf 15638241449) (lf 98965710602256)) (node (lf 56628003282983) (lf 7449731143) (lf 2040041) (lf 17046683683))) (node (node (node (lf 13745036271623) (lf 125358687682646) (lf 13745036271623) (lf 13745036271623)) (lf 12953460909) (lf 119311307448473) (lf 3457321)) (node (lf 84672462880915) (lf 69823350956079) (lf 193520556818524) (lf 3440993)) (node (lf 1286173) (lf 127008023044231) (lf 16980484325) (lf 10201096216)) (node (lf 10920940892388331929636) (lf 53331750395921) (lf 16980476092) (lf 139649252048936))) (node (node (node (lf 92918464454789) (lf 15772450916) (lf 92918464454789) (lf 92918464454789)) (lf 1564839) (lf 53332555816989) (lf 3522869)) (node (lf 46732801122309) (lf 175926223028272) (lf 59930162274341) (lf 3342697)) (node (lf 1288081174635429902) (lf 8560226109437932765320) (lf 16040911023) (lf 109961632350236)) (node (lf 1532067) (lf 123709085524113) (lf 3195139) (lf 13087801408)))) (node (node (node (node (lf 4630585349) (lf 15302418532) (lf 4630585349) (lf 4630585349)) (lf 7449485359) (lf 52232641372183) (lf 3457297)) (node (lf 112711552966797) (lf 35738222026805) (lf 6510338139) (lf 3162443)) (node (lf 118207768879251) (lf 97926681079912863791333380) (lf 57731273498697) (lf 3441021)) (node (lf 55528357437477) (lf 7315628109) (lf 679987) (lf 14362632278))) (node (node (node (lf 4764852231) (lf 138551887888456) (lf 4764852231) (lf 4764852231)) (lf 26941189333009) (lf 119311441764553) (lf 3490077)) (node (lf 10035389090457605750792) (lf 139101174472885) (lf 123710025162959) (lf 3408215)) (node (lf 7969714099905612644488) (lf 56630687899719) (lf 9150634525732254580904) (lf 116557896908816)) (node (lf 127005338443943) (lf 14966989007) (lf 8389615675) (lf 11274838056))) (node (node (node (lf 22541666164741) (lf 16644751446) (lf 22541666164741) (lf 22541666164741)) (lf 7084346957107568115856) (lf 136904298930329) (lf 3195179)) (node (lf 46730922074131) (lf 12953575611) (lf 123710025113761) (lf 3375461)) (node (lf 10478164998020038557708) (lf 1646665) (lf 16980484269) (lf 117657945423896)) (node (lf 8560081976655523119240) (lf 12396644407632502292496) (lf 1720444884832075838) (lf 109963242962996))) (node (node (node (lf 110511187435657) (lf 15435915366) (lf 110511187435657) (lf 110511187435657)) (lf 1581237) (lf 53332555767885) (lf 3440961)) (node (lf 86321931657349) (lf 869299194305052832) (lf 13134568226422339960868) (lf 3342701)) (node (lf 106113677893777) (lf 745549) (lf 140203773452495) (lf 125354795368476)) (node (lf 4094042157) (lf 6107603027) (lf 3293443) (lf 123158187999296))))) (node (node (node (node (node (lf 1204357) (lf 16644571200) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 51132995510293) (lf 3457285)) (node (node (lf 7379454317793767399556) (lf 2031723) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1581209) (lf 68725987057693) (lf 3178821)) (node (lf 7822230218758660702340) (lf 1614019) (lf 13208337187768711561254) (lf 3342703)) (node (lf 123708011454609) (lf 1794255) (lf 130857723298000) (lf 11275624488))) (node (node (node (lf 78582687194285503361908741) (lf 16912449603) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7449468943) (lf 12617996332616565440534) (lf 3408153)) (node (lf 5301739535) (lf 35738221977629) (lf 6510338127) (lf 3342667)) (node (lf 14429642887) (lf 125907571875973) (lf 15638257893) (lf 3408255)) (node (lf 55528894275589) (lf 1062963875027648652) (lf 2039989) (lf 15435874339))) (node (node (node (lf 9597689991) (lf 126458065109076) (lf 9597689991) (lf 9597689991)) (lf 35737416572945) (lf 123709622509721) (lf 3211559)) (node (lf 7674638256168252850312) (lf 139100905906333) (lf 1144037465621479638) (lf 3359067)) (node (lf 10404369013426366930962) (lf 98531217821735768159698950) (lf 1941739) (lf 139647641436176)) (node (lf 15503515783) (lf 14966972559) (lf 68726792364093) (lf 123156577386536))) (node (node (node (lf 40134926016521) (lf 15033262176) (lf 40134926016521) (lf 40134926016521)) (lf 33538661720085) (lf 6241869851) (lf 3178801)) (node (lf 46731190542357) (lf 17114325179) (lf 1013431976446263456) (lf 3539301)) (node (lf 846764701413179532) (lf 12101424440460528091144) (lf 69826438291503) (lf 15771828248)) (node (lf 1433773) (lf 123709085556937) (lf 17114710206) (lf 126455917625396)))) (node (node (node (node (lf 1335431) (lf 13423370312) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 12544200348022960848916) (lf 3383707)) (node (node (lf 42333143965709) (lf 17046683755) (lf 42333143965709) (lf 42333143965709)) (lf 2039961) (lf 68725718491165) (lf 3342663)) (node (lf 47830433718291) (lf 55530505183301) (lf 131407143297191) (lf 3252619)) (node (lf 319523) (lf 1679437) (lf 130857454665904) (lf 12886237248))) (node (node (node (lf 13221601413) (lf 117661166649416) (lf 13221601413) (lf 13221601413)) (lf 11745419407) (lf 122609976533143) (lf 3522841)) (node (lf 95667176464518) (lf 68723839311901) (lf 8523604059) (lf 3375445)) (node (lf 153933305790484) (lf 8412670172896167502018) (lf 128108608430249) (lf 83572547584016)) (node (lf 8412526040113757855906) (lf 7449747535) (lf 1876181) (lf 2031779))) (node (node (node (lf 13355901063) (lf 138552693194836) (lf 13355901063) (lf 13355901063)) (lf 12953460911) (lf 123709622493385) (lf 3375401)) (node (lf 82814444134824463330082835) (lf 4362592315) (lf 1843297) (lf 3318163)) (node (lf 120409073868947) (lf 118210990497927) (lf 68726792429613) (lf 92369177608216)) (node (lf 26940786663433) (lf 44535523123217) (lf 14020088513050138345532) (lf 15771959336))) (node (node (node (lf 110510650499207) (lf 139653010145376) (lf 110510650499207) (lf 110510650499207)) (lf 1387137825643986964) (lf 14899962010) (lf 3424565)) (node (lf 29139004465157) (lf 1441187619047702576) (lf 59930162520133) (lf 3457383)) (node (lf 6375858199) (lf 12101532530700077006856) (lf 13503584176538449985582) (lf 92369446043676)) (node (lf 1433763) (lf 123709085556881) (lf 140203706269886) (lf 138550545711156)))) (node (node (node (node (lf 873787397950718084) (lf 14362894422) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 118761551593620) (lf 3293453)) (node (node (lf 95118293082253) (lf 139654889193596) (lf 95118293082253) (lf 95118293082253)) (lf 12819325083) (lf 1826911) (lf 3457353)) (node (lf 5838659603) (lf 55531042086981) (lf 1071984270166769830) (lf 3375485)) (node (lf 1368227) (lf 5436448781) (lf 1007667) (lf 14227767331))) (node (node (node (lf 2617319431) (lf 13422649416) (lf 2617319431) (lf 2617319431)) (lf 16040452239) (lf 118761685827734) (lf 3375389)) (node (lf 44533509398537) (lf 106115557187741) (lf 8523604047) (lf 3490133)) (node (lf 10805780629) (lf 1630279) (lf 16712016073) (lf 105562780467216)) (node (lf 56627600613383) (lf 7449862223) (lf 2040025) (lf 17046986878))) (node (node (node (lf 22541666164743) (lf 126458199326806) (lf 22541666164743) (lf 22541666164743)) (lf 11879686289) (lf 136903762026649) (lf 3506473)) (node (lf 1220629) (lf 8523358271) (lf 1585320401457348688) (lf 3490145)) (node (lf 51129237069845) (lf 7896134315035445444742) (lf 15906676941) (lf 13087473688)) (node (lf 10920940888539839889416) (lf 53331750363153) (lf 2089087) (lf 105565196386356))) (node (node (node (lf 110510650499205) (lf 16644866148) (lf 110510650499205) (lf 110510650499205)) (lf 1564823) (lf 68725718605909) (lf 3350935)) (node (lf 83418980732527781374738436) (lf 175926223011888) (lf 13134568226422340206660) (lf 3178861)) (node (lf 1288081174635397134) (lf 8560262142083443769480) (lf 17114718415) (lf 116558702215196)) (node (lf 1053944579064430754) (lf 14027399313) (lf 3227907) (lf 109964048269376)))) (node (node (node (node (lf 4630618117) (lf 15435874371) (lf 4630618117) (lf 4630618117)) (lf 4228243495) (lf 1540282755446358086) (lf 3522833)) (node (lf 918828891648401540) (lf 68723839311931) (lf 53332690001999) (lf 3195211)) (node (lf 10268893319) (lf 117111747322053) (lf 57731273498665) (lf 3506557)) (node (lf 29139809902597) (lf 7315496973) (lf 1666398938913718322) (lf 15033172003))) (node (node (node (lf 2617434119) (lf 139651399532616) (lf 2617434119) (lf 2617434119)) (lf 35737416622097) (lf 136903762043093) (lf 3522845)) (node (lf 97317584773257) (lf 106115557073053) (lf 140202833862871) (lf 3424599)) (node (lf 1269787) (lf 47833655336967) (lf 893035) (lf 117657408552976)) (node (lf 11342766215) (lf 14966972615) (lf 8523833435) (lf 13087604776))) (node (node (node (lf 40133852209157) (lf 138552827412566) (lf 40133852209157) (lf 40133852209157)) (lf 3959857203) (lf 136903761928345) (lf 3244331)) (node (lf 29139004465171) (lf 140200686117051) (lf 123709958062288) (lf 3391845)) (node (lf 103914654638235) (lf 57729796874311) (lf 15906480301) (lf 123155503644696)) (node (lf 385069) (lf 123709085573321) (lf 1720444884831944766) (lf 116560312827956))) (node (node (node (lf 110512261243017) (lf 15772467302) (lf 110512261243017) (lf 110512261243017)) (lf 1482921) (lf 68725987057749) (lf 3473729)) (node (lf 117108525703317) (lf 565315) (lf 1062977070777794724) (lf 3211631)) (node (lf 123705863938193) (lf 745551) (lf 9372022478413690945710) (lf 16644276252)) (node (lf 7315267629) (lf 5704933395) (lf 3326211) (lf 125357211287616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x107a44cc33d083d 0x1b5244dc343093e 0x135444ec6290e22 0x22862dc85de913f) (w 0x1022451c3fb0841 0x7da452c5c90b2a 0x177a16fc2df05ca 0x1c6c36f48a78b2a)) (q (w 0x183c35d84249153 0x22b609988ab8c4a 0x128c21248af8946 0x22ce076826c9163) (w 0x1aea45ac4c50861 0x1a4634888b78e4a 0x1b4c45cc71b0e31 0x120c26a85c91177))) (q (q (w 0x8c413d48bd8a9a 0xb1c0fb82e90bce 0x54a45fc5d50576 0x23060b18167052a) (w 0x1084461c8b70c49 0x231e2ce8420918b 0x1c8a464c3fb0815 0x177c38b88cb8e4a)) (q (w 0x23362dc84b50b9a 0x233e25e83490865 0x9b2468c0e70259 0x167415388d381ca) (w 0x22c608988b091ab 0x235e2d385ad1125 0x1fb43ee84530fbd 0x117c22e883091b3)))) (q (q (q (w 0x21ac22d883a91b7 0x11643af48db91b6 0x236e46d87690eb2 0x1aba31cc71b0c71) (w 0x237e35d88dd8e4a 0x57433787110c75 0x1c6c33d426984d2 0x238e38a869e91c3)) (q (w 0x1b42472c3f309bd 0x23a639188e78e4a 0x1c2c2cf48eb89b2 0x1c44337470b8c1e) (w 0x1bbc38486c091db 0x23c62b885e691df 0x1ac2479c59909f5 0x23de36988f58e36))) (q (q (w 0x1b5a473c8e70d75 0x23ee34088f98db2 0x10da47ec8e10cd9 0x1c4435948ff869a) (w 0x574207863b1203 0x24162ca85da9207 0x1c5a483c7250cf1 0x23b413949098e4a)) (q (w 0x2436177890b8cfa 0x243e3ee845f0fd9 0x13a2488c31f082d 0x16843f7491387e6) (w 0x15542ea49158b4e 0x18f6304863c922f 0x168448cc5ab1099 0x198436786a49237))))) (q (q (q (q (w 0x1fb248ec1e50702 0x24862d6891f8b42 0x198a491c34f002d 0x13ea331c1e50c02) (w 0xb3417a49258b36 0x24a638d866c924f 0x20963d78825002d 0x19ca495c55b0ba9)) (q (w 0x9bc496c6b70db2 0x2172498c40d125f 0x20ba22fc44b08be 0x113622f883b089a) (w 0x103437187090d69 0x23dc26d445f89f6 0xc7c07d84169267 0xb9e17381f6926b))) (q (q (w 0xbd4483c9070e45 0x9c42ce840e926f 0x24ce499841084e3 0x248a49cc6d90d6d) (w 0x152c2ea49238612 0x24f639286e89277 0x103249fc5bf0bbd 0x19840f249418b3a)) (q (w 0x250e1e0857e8cc3 0x11ba4a2c3a30b0d 0x121c0ae49478296 0x47c08d80169293) (w 0x23b438e494b9056 0x9cc4a6c5cd11db 0x254624385cc929f 0xde24a9c23905ed)))) (q (q (q (w 0x255e1e5895580a6 0x256614782830ea1 0x1d3a4adc28f0eb5 0x238438c495d8382) (w 0x19424afc2f311c3 0x258e33689618e36 0x259632987110cf9 0xc7c4b3c3e906f1)) (q (w 0x25ae2ce826c92d3 0x15b41c088e30dfd 0x1afe38886be91c7 0xb5c17a496d8e52) (w 0x1a56388869492df 0x25ce1b689718daa 0xa243a9497589b2 0x25e6033872e92ef))) (q (q (w 0x197c4bdc70f0bed 0x1c44329497d8006 0x25fe16b88a08ca7 0xe04001897b0d41) (w 0x260645d85cc92f7 0x1c3c350498389b6 0x261e2c984f8930b 0x7da4c4c4a1083d)) (q (w 0x13ea4c5c2bb058e 0x23a42ef498d8342 0xb5c25484d9131f 0x17fe30085fe9323) (w 0x1024300c59909ed 0x264e30186b10dbe 0x752361c6d90d85 0x1b4426a49958342)))))) (q (q (q (q (q (w 0x107c4cbc6bb0c1e 0x25fe24b897e9333 0x266e24080f30815 0x102413284ef0b3d) (w 0x16e42e685c90816 0x168c3b5876108fe 0x183c38b86af0b42 0x1af4301870d0d76)) (q (w 0xfec19b84a1083e 0x9964ac85a50eb6 0x1732277c54b0b11 0x22ec26d459f8b72) (w 0x9ac0d0895c8e1b 0x173438e86050cde 0x10242ce85b90552 0x173438e86050d66))) (q (q (w 0x13ea38bc5b90552 0x25da45dc1a10a46 0xd343ac83110e2e 0x1d8423f82650eba) (w 0x1dac2d387510b46 0x16943ad876d0b42 0x1c5e13a85e684cb 0x257626a88fb05e5)) (q (w 0x996287871704c9 0xbca4bbc95f0b99 0x267e136899d91fa 0x16241dd855f0719) (w 0x13524d0c3090b1e 0x82c2c349819302 0x265c458420b8b1e 0x1c5e28787169347)))) (q (q (q (w 0x15824d2c5a51081 0x172a4d3c5870416 0xaa417b89a991c2 0x26b61dd858e9357) (w 0x1a4457c113115d 0x26c636c8698935f 0x26ce2c783cb1321 0x4d4317c60b0c5d)) (q (w 0x26ce2dc89b2936b 0x21024dbc2890ff1 0x136424b84a1086a 0x161c30483cb0dae) (w 0x26ac17b854b0d02 0xaa413c89b30472 0x21442dc82890ff2 0x169c2d285b70fbe))) (q (q (w 0x1b5e38b850f0a1a 0x10224d5c52306d9 0x39c3b849b38622 0x2406480871c9373) (w 0x17344ddc5950815 0x1814304871d0d6e 0xa337c66f0ce6 0x21ea2fbc5f90bee)) (q (w 0x19bc13981a10b46 0x102a2fcc47f0552 0x1c742ce86050d66 0x181633785cd04da) (w 0x202a35bc6270269 0x7043ea85f90512 0x1b5c13280ed0e2e 0x26f614487fa8bf3))))) (q (q (q (q (w 0xfec20588df1311 0x26fc1a689bc937f 0x16e430282a9066e 0x258435849bf88fe) (w 0xc44291841103ae 0x1a414487f692c3 0x1ffc4b087f69383 0x6c42d189c10512)) (q (w 0x11fc2dc86050552 0x99407685f9137e 0x167420549618dae 0x227e44f8134937f) (w 0x6842d182890ffd 0x11fc30282a912c2 0x16e436b826501da 0xa243dd49618bf2))) (q (q (w 0x16e44b086050552 0x70423f80ed0bf2 0x1ee22fcc2650dae 0xa0c3f249618506) (w 0x8e427784f69383 0x195c20481d90b32 0x180c30486b10dbe 0x148c1b586930d32)) (q (w 0x2704188896100d2 0x1fc2277c47f0362 0x12a426a46098506 0xcdc2d184ee8d33) (w 0x1b5c0e0850f0a1a 0x268a277c5f904ca 0x1f741a687e10942 0x13bc141847f066e)))) (q (q (q (w 0x182413286d70bf2 0x4ca277c7170bf2 0xc443f245f980c6 0xaa430246098fba) (w 0x198c38346d781da 0x196630586588dbf 0x792305c60b0ce9 0x19bc136467592fa)) (q (w 0x3b44b0c5970cdf 0x79236bc6d70552 0x1a41b5465f8cbe 0x1a86350838092fb) (w 0xae616282b903ed 0x1c6420485950b99 0xd92162c6030d62 0x4d24d1c4db12e2))) (q (q (w 0x1c6c31349c180a6 0x9ba4e2c66d1387 0x271e33686b11282 0x1a5a4e4c0ed04dd) (w 0x272e31586978e12 0x59a4dcc0ed1371 0x19f417a49cd812a 0x1a40328732939f)) (q (w 0x4d444e84da93a3 0x27562cb85de93a7 0x10224ebc8f50c4d 0x17c400149d988fa) (w 0x270c4e345f18be6 0x3b418881a1026a 0x1a42d1891510f2 0xd3441e81c10fa6))))))) (q (q (q (q (q (q (w 0x24540d088788be7 0x16842f949c38b46 0xbda2f9c26509de 0x1c2432a49c78cf6) (w 0x225a4edc62b0cab 0x107c4c484970bda 0x4ba2f6c50f066e 0x183c31289dd8226)) (q (w 0xfec13a85ed0d76 0x230c21145ed81da 0xa0c2f687ee8c1f 0x99613285f310be) (w 0x27222f6c48109a9 0x275c09745f38c16 0x27224f0c40b13bf 0x9924f1c18d0322))) (q (q (w 0x1c44314426589de 0x26224f2c67d0c53 0x9924cbc4a1132e 0xb4436f42658b42) (w 0x176c2ef82250ada 0x4d44e2826e8dbf 0x27a6185836693cf 0x1a417b89e50265)) (q (w 0x27b6034813293d7 0x213a4f7c0e90269 0x9962d0826509de 0x13be0d0852303ad) (w 0x17324f8c0970189 0x27d613689f38b2e 0x180e301866d0e32 0x136238cc67b05e5)))) (q (q (q (w 0x4ca4fbc42511ce 0x1a427749cb9396 0x1c7c33989f493f3 0x9962d2826493f7) (w 0x9924fec8fb09b5 0x1c943274265851e 0xad4079866e93ff 0x28064ce826a8cdf)) (q (w 0x2662501c2b51301 0xa541654a058946 0x282612382f6940f 0x1022505c2b50ee5) (w 0x4ac4ac4a0d914e 0xe8c4aa81d2941f 0x163c2c389a70472 0x27e441f495587e6))) (q (q (w 0x19b438d865112aa 0xaa40d080ed04e6 0x16dc44b887b10a2 0x22442d085a30b4a) (w 0xa0c3f882891016 0x1db443781c10faa 0x14340d8828f0e2e 0x105a286c2650a1e)) (q (w 0x2404204450f8616 0x752336c3110ba2 0xabc17b47178cb2 0x19be246866e9123) (w 0x255625a82d70bbd 0x284615a848d0c09 0x9bc509c59b09f1 0x232448085cc942b))))) (q (q (q (q (w 0x285e15a80f3091a 0xe862c783a10b11 0x286619e84b50849 0x286e21185990a05) (w 0x39c50ec48d1191 0x2886246840a943f 0x288e0a181451239 0x4a2512c7110e51)) (q (w 0x10c2513c007000a 0x49421b4a298972 0x28b609288249457 0xb8c517c4bf0bd1) (w 0x228c46f840a9463 0x1a4031873a9467 0x1c94357840a946b 0x228c4dc86bb091a))) (q (q (w 0x1dc42d287df07f6 0xadc15f81f68d77 0x140c48486e8946f 0x15942b3891c9213) (w 0x28ee1f983789473 0xcf446488df0845 0x123413848df87f6 0x11aa138c0f3056a)) (q (w 0x24042e74a3d828a 0x1b8638886e0947f 0x56241cc5371071 0x7c0484a41828a) (w 0x1b1c39286369487 0x10040a28a3d02b2 0x1b1e51286ec8c6f 0x1bba391c8dd0e45)))) (q (q (q (w 0x12f427346ef8e12 0xfb427448dd87c6 0x28f625c84e2944b 0x20b2374c9ff0dd1) (w 0x29433a49ff8a6e 0x5dc0a181410146 0x19c41384a4582e6 0x1c2437142718d6a)) (q (w 0x291e21d84348dc7 0x292624b86bd083d 0xa525c5710bc9 0x23451145ff8bfe) (w 0x1452526c15902ba 0xcf42844a4f8a4e 0x107c0b6815894a3 0x1c6c38886bd0c76))) (q (q (w 0x233231dc6b10d66 0xba417346b185ae 0xba6275850485cf 0x1a0a359c4bf0869) (w 0xfe406446838d0a 0x294e2758506919b 0x25b42104a55867a 0x25b62dc84b512aa)) (q (w 0x295e1f9852b06ed 0x2882376c7110dd9 0xfec519471181e6 0x191634286449467) (w 0x295a52cc5b90bb9 0x16e44aa4a5786a2 0xe044c2868894b7 0xb5c49b4689863a)))))) (q (q (q (q (q (w 0x15242bf493794b6 0xd6e184835a8aff 0xd5a1acc30906b1 0xc1c19743578612) (w 0xcd61838334865f 0xcca198c3070661 0x110c4674333860e 0x7260cb81c8919f)) (q (w 0x6b22b0c5470ac1 0x6540d741ad832a 0x6be2a48942832b 0x154a4a1c5a11385) (w 0x14fc2a845538a7e 0x63e0c781b88aa3 0xd1a0dcc2ff0639 0x15042b7431d8602))) (q (q (w 0xc6e17f831a868f 0x252a2b6c5410ad9 0x147452a456f8f6e 0x26160898a189297) (w 0x28424d0c1ed1341 0x121c50149c381e6 0x18de25686369407 0x1aea508c5411471)) (q (w 0x17f400146bb8b4e 0x17d62fa80028bfb 0x9a001c5fb0005 0x183402240278c0e) (w 0x33e31080ce808b 0x7922fdc65b03c9 0x199411441e58cba 0x181e34e83808453)))) (q (q (q (w 0xe02306c69f0701 0x1a941c046218d46 0xe0635383808cb7 0x1902235c6c908d5) (w 0x1c9402246418e4a 0x33e39280ce808b 0x1872235c71b08d5 0x1c24013461d8e12)) (q (w 0x18b636c862c804f 0x187a31fc6850c7d 0x1c4c2fd461f8d0a 0x181e38986068bf7) (w 0x7922fac7150be9 0x1c5430641e58e2a 0x192638786488c1b 0x1882001c7030005))) (q (q (w 0x1b3c30b46218e06 0x1976367868a8c2f 0x17f2332c6cf0d55 0x1b3c32d45fd8d9e) (w 0x18d633b86348cb7 0x1862326c6770c99 0xc1c00b46198cee 0xc261848016860f)) (q (w 0x5a1c5c38b002d 0x207400b46778f7e 0x1a2e40780168d0b 0x5a34ec813002d) (w 0x20a400b469f8fea 0x1a9641580168d47 0x5a353c817002d 0x1d5c00b46ab9042))))) (q (q (q (q (w 0x1b3e40c80168d93 0x5a36cc7db002d 0x541c640178e72 0x1c0e3c8838c802b) (w 0xe32005c00b0719 0x1eac38140118022 0x19de3c38676871b 0x1a2a342c7a50d09)) (q (w 0x1e6434e468b8f2a 0x1a7e3c7869e8d3b 0x1a92351c7b30d45 0x1e7435346a58f6e) (w 0x1aae3d486aa8d4f 0x1b3a364c74d0d91 0x1e2c36c46cf8f42 0x5e39880168db3))) (q (q (w 0x285235dc6bb1229 0x68427e47038342 0x684492826a8e13 0x1c4e0388a568e1f) (w 0x1c5615382a90f01 0x1c6e130825f0ce9 0x1c96139826d033e 0x1c3e49488a90e1d)) (q (w 0x2c00880151049 0xc9c1bc47319112 0x209239cc53307e6 0x145208dc11f0236) (w 0x18ec46f411f8382 0xfec07982b50e22 0x161a31dc48d067a 0x24723abc55707da)))) (q (q (q (w 0x13ec29f81ff0736 0xcf43f3478789f2 0xcfc2fb478b8fba 0x1e4621084250806) (w 0x1e5615482af0ee1 0x13043d0c3e309bd 0xc6404589028f4b 0x9840a080ce8f53)) (q (w 0x1eae0e08512819f 0x10da3d9c5350ae2 0xff44bd47b78216 0x39c20847bf87fe) (w 0x1fd64eb84108fb7 0x2504136480f826a 0x1812409c92911ea 0x6dc33a460592c2))) (q (q (w 0x126c49f4817836a 0x207607181349033 0x1352410c49d09a9 0x11c424d881911d2) (w 0x11c424d84d49053 0x237e23888209057 0x249606e810d025d 0x23d446588a70815)) (q (w 0x24fe26a86d30da2 0x22d24b0c4c30e61 0x3642fe48b58692 0x1a4188836e81b3) (w 0x25403b80c893af 0x15c0888132942b 0x64c27c87a29433 0x49c3524a39831a)))))))) (q (q (q (q (q (q (q (w 0x295e465862494ab 0x172252ec47f09b5 0x16f42e64a5f8a8a 0x28b2151c2a30b7b) (w 0x8742ee4a2d824e 0xbfc2044a618432 0x1bdc2a94a638606 0x7fc532c53f0c0e)) (q (w 0x92c2fd866694cf 0x29a630386a88497 0x7fc2a94a6b87b6 0xc6c2ff868c94db) (w 0x10d2011c2ff0046 0x14fc52f431b887a 0x297e0fe85d08d1b 0x264e2a683171325))) (q (q (w 0x141a537c29f0b79 0x3ac09a4a718082 0xc5c3df4a7380ba 0x298e531840b0822) (w 0x140a022c0450c49 0x29c253ac3b3076e 0x15c42c74a71807e 0x29e627584f694ef)) (q (w 0xf6a53dc14702e9 0x1bf21bec37f06fa 0xdfe29f8a6d0cc6 0x29b62a285410bb5) (w 0x29f616885c10bbd 0x144253fc39d09ed 0x1a41b64a81869a 0x13641d785da9507)))) (q (q (q (w 0x7f42e54a85894a 0xb4417941fd8a9e 0x2a260348134950f 0x2a2e14f82cf05e5) (w 0x7f253dc21b14f5 0x9ea0fec54f130e 0x3342054987838a 0x7fc52f40cd81ba)) (q (w 0x2a3616982f494bf 0x76a547c62d025d 0x145a548c13513b6 0x164c5424a938ae2) (w 0x9ec02884388b27 0x2a5e0b784d4952b 0x63a380c7010ad9 0x18643564a998c92))) (q (q (w 0x2a6e1cb809107b6 0x179254ec49d0701 0x541844a9f8aee 0xe441ca88a49543) (w 0x2864492897a9547 0x1542552ca7311be 0x19d2553c65b0df6 0x2a2c5398a19124a)) (q (w 0x90411d86830c5e 0x2a8c1d6891c9553 0x136c26a88df14de 0x2aa435c86db0e42) (w 0x2aa623f82410476 0x249416982ad0ce9 0xbdc5458a731432 0x1a0c317867585ea))))) (q (q (q (q (w 0x2aae23f84d50db6 0x144a556c89d0265 0x2a1a557c52b0ae2 0x9043304a87853e) (w 0x7142894ab18476 0x443534ab38aea 0x1a9e42d80150016 0x216e26c897106dd)) (q (w 0x25c633c88cb0bbd 0x2ad623f85b31099 0x1eb42d98aa91099 0x2a2a554c823110e) (w 0x247455bca6f11c2 0x129c169891c9573 0x16cc4268993093a 0xbd441188870f5a))) (q (q (w 0xab436988b914de 0x2aee36d868305ee 0xb4c55c4abd89b6 0x19f417b82f5055a) (w 0x1eb424e8aa50c52 0x2af41d68823110e 0x2a962d9884d1576 0x264c33d86270ce9)) (q (w 0x1eb42d9884d154a 0x21dc5548823110e 0x16cc555884c8ceb 0x2aa441188870f5a) (w 0x76233ac675154b 0x19d2554c2f512ca 0x144233ac807156a 0x2ad61a68aab8ae2)))) (q (q (q (w 0x2a9455a84a91129 0x147c440851b100e 0x19d443b85231076 0x28b421a467590ba) (w 0xd3c0938436954b 0xfa418f8372956b 0x10dc26180490e62 0x1261a788b50862)) (q (w 0x136a55cc68305e5 0x25c4179497392e6 0x9ec0d881d69577 0x29f653e891c957b) (w 0x235a55fc3fd0811 0x19f417946758cea 0x279409a4ac18c52 0x2b1646585e09587))) (q (q (w 0x2b1e17a89070bc1 0x29ca564c2d7127d 0xb5c5634acb8c5e 0x2b3e16f85e8959b) (w 0xdba33ac27d0ce9 0x179a568c62b0d2e 0x141a569c25505be 0xfa43984ad58dd6)) (q (w 0x2540624ad787c2 0x257e4af859e95b3 0x19d256dc3ad09a9 0x12a444b46758506) (w 0x2b7e56182f495bb 0x28644928a730bed 0x2b862dc89809433 0xabc4bb4ae38952)))))) (q (q (q (q (q (w 0x26a41794977890e 0x129424d865a9353 0x1204073893e95cb 0x2ba64b282ee95cf) (w 0x1eda575cac50da1 0x23ec26a47b7866e 0x276e4ed813291f7 0x18a40964aed83b2)) (q (w 0x2bc623f84d495df 0x1352579c3d509b5 0x93c0fb4af5890e 0x227426c4af784aa) (w 0xd3c550489d826a 0xc8c1bc4aa18692 0x16ec2e4432387d6 0x238647082f687d7))) (q (q (w 0xc8a4e7c629139d 0xfdc1bb407780ee 0xac1b8406f80de 0xcd41b8432386ee) (w 0x23de47b840a95f3 0x23e426a4afb89aa 0x135447485da95fb 0x2bfe2dc85da91d3)) (q (w 0x179a580c577134d 0x12a45664b038af2 0xd941d984d8959b 0x8fc54643b3879a) (w 0xc3c2a684f6960b 0xf3425384d8960f 0x29d653a84d89613 0x15440dc865d0df5)))) (q (q (q (w 0x1b9449c84089617 0x153418b88a4961b 0x136a452c8b911ea 0xeac2814adb95b6) (w 0x29d653a8b0f875e 0xbda37fc6ff068d 0x130c2184b11848a 0x15c429585109627)) (q (w 0xc640758410962b 0x14442868512962f 0xaa42e5450d8bae 0xefc21783569633) (w 0xf5c26c4b1b809e 0x2c7e1ea84d6963b 0xd6a1efc3df09cd 0x24e42074b21877e))) (q (q (w 0x2b4e2b88ad29647 0x13fa592c04b06b1 0x155c2c84b278aae 0x135447384209653) (w 0x12a42dc8a029657 0x2cb62ae85d49407 0x10dc21a83bf06b1 0x26042ca8b2a965f)) (q (w 0x17c434381b89663 0x1c3638685d08d0f 0x144a599c3cb018d 0x136259ac51104ca) (w 0x22dc2104b378946 0x13644c886d10b2a 0x2ce61e5858c9323 0x13523edc3110fb5))))) (q (q (q (q (w 0x4542ff498f931e 0x1a841c08791021e 0x23be47785069677 0x286e45b893d1435) (w 0x104259ec3f30b21 0x10045954b3f8622 0xbda5a0c4730932 0x102a52fc2ad14be)) (q (w 0x19ca5a1c46508d2 0x2d161368a8f951e 0x4ba5a3c7f5025d 0x12842f64b4981ca) (w 0x2d2e496826c8bdb 0x2d361f9844309bd 0x2d3e0818325082d 0x1ce25a8c3f909c9))) (q (q (w 0xd2c288473980f2 0x2d56079826c96a7 0xc8a5abc2c30ba9 0x2be25acc34d07e6) (w 0x110c2ad8af98646 0x1b9a5adcb3d07e6 0xf9427347178e2e 0x2d7e30586e696bb)) (q (w 0x10da5b0c8c3025d 0x108a5b1c435077e 0x19ac1364b6196c2 0x91c17a4b658e16) (w 0x2da60c084e496cf 0x2dae218804f0869 0xbfc18180ed0819 0x14362b8850c96db)))) (q (q (q (w 0x137a5b7c49709bd 0x12e42374b71897e 0x2dd61a6851696e7 0x19f25bbc5b91385) (w 0xaa41354b798d2a 0x2df647585e096f7 0xfc45bfc0990191 0x2e0e0cc84fe9703)) (q (w 0x135229ec1cb0a79 0xd642184b858946 0x2e26166827a970f 0x13925c5c55909fd) (w 0x208a5c6c4970796 0x12d420f4b8f851e 0x2e4e1c284c89723 0xbc24aac8cb12a9))) (q (q (w 0x25525cac2cd0472 0x130454f49558b72 0x2e5e0a580d4953f 0xcd25ccc2a905e5) (w 0x2e6e1b883230746 0x2c061c183e31601 0xde41e0804b06b5 0x7341b54b9d86e2)) (q (w 0x23a25cfc94b067a 0x17fa5d0c47f0b72 0xb125d1c0e101ea 0xb9c2f34ba588fe) (w 0x1c6e38d826c974f 0x25462dc82b512a1 0xb2e0f381f10595 0x2dee0c6819116f5))))))) (q (q (q (q (q (q (w 0x26763c482a9133a 0x2dec23f8afd0ce5 0x2b06560812e95fb 0x2ea6034833d115d) (w 0x2b7e031824715bd 0x13ea5d5c2830f59 0x64c0c68bad8622 0x2ebe16b82f2831b)) (q (w 0x2ec61fc8183018d 0x4d2482c9050841 0x12842ed4bb380c6 0x11fc4644bb58b72) (w 0x2ede1eb84da9193 0x2ee65d58b7b0f11 0x1eb23c6c2890f19 0x1eb25ddc7970b4a))) (q (q (w 0x14343d34bbd851e 0x171451c851b0a3e 0x24e42dc840b0f6a 0x19c4339870b0dc6) (w 0x64c0c889e30cd6 0x1e8c5d5878901da 0x64414687848323 0x2ef43a583fb0b46)) (q (w 0x244a0c8c7ad1776 0xa6c49d419388b6 0x18b407689dc8e17 0x2eac3c489e30ce6) (w 0x1d2e3d6828f0e96 0x1e5a3d3c1130265 0x6443d8874b0b56 0x143e06b850e8323)))) (q (q (q (w 0x26223a5c3930929 0x244e54283ab0b2a 0x14324f1c3cb09b1 0x2eac4ce450d8a52) (w 0x12fc57e879e933b 0x267416685e9092e 0x16943cb81910f36 0x16843d88bab0f12)) (q (w 0x1e6e13b85e88323 0x1e4c0c68b5f1771 0x16943cb851b0a6e 0x16843d885a30f46) (w 0x636291818c933b 0x1e4c4a9c9531679 0x1e7c1468785031a 0x167c2e5847f0a96))) (q (q (w 0x182c371867b0e42 0x1e5c5bd86711252 0xaa42d187a30b4a 0x16e44ce8bab0f12) (w 0x16843d881910f6a 0x11fc302418d8f1a 0x1e1608e88fe8323 0x1e262ad83ed0b21)) (q (w 0x139a3c6c44b11fd 0x24aa3c9c18307f2 0x6343d647978586 0x1d565c78754831b) (w 0x112c3c2479f96da 0x1c4e22d87128f0b 0x33a39cc45b0e71 0x122445240cf81be))))) (q (q (q (q (w 0xe261c48b008f47 0x1223d6c52313ad 0x3c43d44049887a 0x7f60fd81fc81e3) (w 0x21a3d4c4a11321 0x422042c085000a 0x132a043c105000e 0x264a082c4c7070e)) (q (w 0x122455141098912 0x1f440398824898f 0x132e068843680e7 0x1ec6238847d0701) (w 0x3623dac4eb1319 0x1d6206cc18d01c6 0x9ba071ca3512f2 0x63434348a5834e))) (q (q (w 0x25e649682728d0f 0x13ea4c6c28f0ea5 0x24f434b86e3173e 0xfec4d986af0d6a) (w 0x2e8c3d846af89d6 0x26460c689b3081a 0x264e1378b5f09f5 0x138c27283f308c1)) (q (w 0x275e46188a2933b 0x24045104a35825e 0x24062cb859d0b9a 0x13ac51cc33d0a05) (w 0xfcc22784de950b 0x2bf608784209547 0xfcc227818109d1 0x43c1a1897a9603)))) (q (q (q (w 0x25ee0c688a3083e 0x10925b6c33d0845 0xfb427248e791ce 0x2e3e454870296f7) (w 0x28a25cfc2ad0b99 0x12ac2ed4bab869a 0x12b42104bb98b7e 0x97c4594bbb8226)) (q (w 0x13641c984d49167 0x1b7e0c686de977b 0x288a522c18d1489 0x6345264a23831a) (w 0x28460c68a10949b 0x205a392c18d0e49 0x6343c34817831a 0x17c60c685f08f0f))) (q (q (w 0x17d2001c18d0005 0x6343df45f5831a 0x17fe0c685fe8f7f 0x17f22fbc18d0bed) (w 0x63433045fd831a 0x198e0c686628cc3 0x17ea32fc18d0cbd 0x6340f245fb831a)) (q (w 0x1e460c6879083cb 0x29f2531c18d14c5 0x63448e4a7d831a 0x2ac60c68ab0923b) (w 0x2862125c18d0495 0x6340114a19831a 0xdfe0c6837e8047 0x1c6a59dc18d1675)))))) (q (q (q (q (q (w 0x6345d1471b831a 0x2e8e1e6891c831b 0x2efe3b4844110b9 0x2efc21f84570eb9) (w 0x3e407e882488af 0x12a44ea899e977f 0x18843664bc185ae 0x17fa5e2c74b1787)) (q (w 0x37c0b981750076 0x5d25e3c0ef02ae 0x51c5e4c1730076 0x2f1c3a580e1031a) (w 0xe0430386350d96 0x135426c8bbd075e 0x23e433c86410a82 0xbcc411874b8d02))) (q (q (w 0x170440c88a10bc2 0x2f0416b84a90bbe 0x2f2e2fe8660978f 0x91653582451239) (w 0x23d43cf85a51021 0x2f1c179867b0e96 0x20642ef85c11782 0x12a416b85e11142)) (q (w 0x21540d087c48bbf 0x177c55c872c8e97 0xe6c2a945df85ae 0x68427587b509f2) (w 0x834103858a9573 0x18462f88610840f 0x18c453d406d80da 0x18c62fe85f70cc2)))) (q (q (q (w 0x29ee24c847115f5 0xd925e0c5ff0701 0xbf25e3c3cd0672 0x49421a4bcd82fa) (w 0x2f460d0826e979f 0x3b45e9c0e50eed 0x285c2cb866e97ab 0x2f5e0918434942f)) (q (w 0x124630386cb0921 0x28d20d5c1ab09fd 0x7c416446cb8226 0x4442fb41f183ce) (w 0x70c1aa85148593 0x127c24c86a08387 0x2f6e10e856c97b3 0x24a424680f313e9))) (q (q (w 0xa9c5aa49f59172 0x2f761868bc096ab 0xc940808455082d 0x105c01483728203) (w 0x44c2104373864a 0x166c45d4bdf896a 0x2f8e293851297c3 0x4c25f2c1a103b5)) (q (w 0x6841394be781da 0x1c5e38b84f897d3 0x22225f5c18709d1 0xfe42c34bed8512) (w 0x152459a886917df 0x3e41844bf18a8e 0x3e60bc813d01fa 0x7b412e8bf11111))))) (q (q (q (q (w 0x1e9a5f8c1f317da 0x14a44444bf380d2 0x15243d54bf197e2 0x17fa3d5cbf10a5a) (w 0xa344444bf1822e 0xa74152866297eb 0x23f647e82f097ef 0x2fe612f8261102d)) (q (w 0x21a45fdc47f0dad 0x16941fc888d1096 0x1d9c3f585870b42 0x151c2a4828f0506) (w 0x2fb40f6825d100a 0x2e1a0f6cbf503e6 0x67c13541f396d6 0x21a62ff868e900b))) (q (q (w 0x1ed20f6c1ed1111 0x8e4493488d8622 0x1ae308806a924f 0x22b2308c2830fd5) (w 0x169442547eb8226 0x76c32888a9111a 0x1eac43f82390342 0x1a429888750a36)) (q (w 0x20e43e7828f0ece 0x7b429c861103da 0x10dc592813c83db 0x7b60f688888a73) (w 0x1aba133c26705ed 0x1ba417446118a42 0x15242c446af932a 0x25ea0f6c1ed0a8e)))) (q (q (q (w 0xaa42ef45478632 0x1d9e45b8b6c8a93 0xbda3d5c0ed1025 0x68413547cf91f6) (w 0xbdc4b281da9073 0x7b62da81ec9097 0x203a2dac04d06b1 0xc4420648758622)) (q (w 0x23ee06d8bc090ff 0x9aa4b2ca110bb5 0x15942ed497b84be 0xc4440945db894a) (w 0x7f45e54b2581da 0xc4423b8abe97db 0x1004255841e97eb 0x17ec37b44ab867a))) (q (q (w 0x2ffe40b850697fb 0xbda600c5fd1561 0x9040ed4c039562 0x29a41ee4c05833a) (w 0x68c18c84fa87bb 0x1642fa866894d3 0x2222603c24900be 0x231c13741ed83da)) (q (w 0x43c08a85fe9113 0x302e23e84da9813 0x1982606c1e50c8d 0x2bca607c2d505a2) (w 0xf4448e4af38906 0xc444794c11960a 0x16744cd48f39366 0x304e30588f516aa))))))))) (q (q (q (q (q (q (q (q (w 0x4c260ac0f50bed 0x108a60bc057022a 0x306660485ff068a 0x29fe18b8a7f0811) (w 0x124e31086cd0925 0x63a310c54f0b95 0x1b360eb81db042e 0x9ca60dc04303ad)) (q (w 0x154260ec1a1054e 0x6941394b9f973e 0xab431041a5854a 0x2fc65f883808c43) (w 0x307e29583f306e1 0x2fc6020834317e1 0x30862aa85330b21 0x308e18983391781))) (q (q (w 0x145254cca990cbd 0x191c3664c25838e 0x30a611e865e984f 0x30ae0cd82a504e5) (w 0x64a555c5271555 0x11dc3504c2d82f6 0x90c6144c2f8912 0x85c03581d68487)) (q (w 0x1d542fb865f0486 0x25ee150897a80d7 0x30a616782d30cbd 0x30c617882d3031d) (w 0x1d5440b806b03a9 0x10341cc868680d7 0xcfc61141d58816 0xe460d4687861a)))) (q (q (q (w 0x17a260dc1190846 0x4642114c2385c6 0x141640b85049867 0x154261ac2610bfd) (w 0x2f8a61bc5d10736 0x16c1b54be38ae2 0xcfc6194c39867e 0x30ee123872e9867)) (q (w 0x7da16fc1ed05bd 0x7b445f41f783da 0x262e0f6898a917f 0x28da15cc1ed0571) (w 0x7b44d34a3783da 0xb9e0f682e6934f 0x42005c1ed0015 0x7b400a401183da))) (q (q (w 0x2b3e0f68ace802b 0x2b4a57bc1ed15ed 0x7b45504ad383da 0x7b60f68ba69543) (w 0x307a5d3c00b0db1 0x443554c3d866e 0x28ea61fc00b002a 0x2e9a620c07f0a76)) (q (w 0x308a5d3c0150022 0x5433b4c43892e 0x13ac27c4c458016 0x311e15485d089f3) (w 0x1982624c59704d5 0x1dba625c29d054a 0x3b43f14c4d855e 0x31242e64c4f8ebe))))) (q (q (q (q (w 0x15562aa84fe9893 0x1d42620c45b1881 0x31464dc874901e6 0x314e3f280ed0ec1) (w 0x2d2262ac17f0e69 0xb4c48e4c578226 0xf061e085e498b3 0x22fa62dc35b077e)) (q (w 0x16ec23548bf8aba 0x317601281d488d7 0x7da622c0111889 0x2f7262fc2e105ba) (w 0x3ac2ff4bdd8626 0x13ac53f4c6181ba 0x139253fc8a911ea 0x29841784c6387c6))) (q (q (w 0x3d42fb8c2e94c3 0x3196206840901c2 0x28fa633c39306c9 0x28fe388848d056a) (w 0x31a63bf80e70ed1 0x25b2635c4a310d5 0xe642494c6d8226 0x17b424088f68927)) (q (w 0x9fc3f645ed87f6 0x15d4289427f851a 0xf941f7873091ef 0x31c62518b2a98df) (w 0x277c5104c7387f6 0x28861fc84e893bf 0x31d63b48c6913c1 0x13ea5ecc5f717b1)))) (q (q (q (w 0x11fc4f04b0d961a 0x273e4e7813298ef 0x2d42568cad10265 0x292c3f34c7982fe) (w 0x31f649c89b298f7 0x31fe2ab832109fd 0x320625d84c10e61 0x2252530c2d514c1)) (q (w 0x1cc2641c3fb18da 0xa2c3b44c8587ce 0x32265478272990f 0x1b2a2f6c0f30bd9) (w 0x32360768c8b8946 0x323e24484771239 0x1542648c3c30e61 0x1a1c632455197fa))) (q (q (w 0x23d435f841f0672 0x464393872908ee 0x296c25a86b1022e 0x17dc614496d92da) (w 0x31961fd8c6c97fb 0x21dc5b687b31101 0x189c3128b25116e 0x3b415483fb025e)) (q (w 0x1ece641827f0226 0xe404983d90175 0x1aa40d28743007a 0x1a240bf85f70c26) (w 0x108c4ce8c2f0c0e 0x231c13084970966 0x1874139826d004a 0x11dc4948813116e)))))) (q (q (q (q (q (w 0x189c312862b0912 0x277c3bf812f13c2 0x208c1fd8419080a 0x21ac076812b0552) (w 0x224c13f87b30226 0x321c5fd8807190e 0xf6449827f100e 0xf21ecc3e90b21)) (q (w 0x2b0c179403d850a 0xf6146803c8c0f 0x2812309c6d31709 0x12343a447b3867a) (w 0xd141a18bc0933b 0xec41138a7c940b 0x191439581770bc2 0x228c1c986c50d86))) (q (q (w 0x12841fd87a918e2 0x177c15282d71052 0x19e432081748f53 0x12d43654ac3828e) (w 0x12b425984929783 0x189c47a840d0d96 0x554089812f13c2 0x208c01e85c307f6)) (q (w 0x124e13f8c8701da 0x2814440852f023d 0x20ec18c8423066e 0x2c9440988b7019e) (w 0x189c312848b08f2 0xa9c0898b4918ea 0x208c1fd84930efe 0x9fc64380ed0256)))) (q (q (q (w 0x9fc64380ed1916 0x204c62e8272819f 0x21da08fc92911ea 0xf406784938b52) (w 0x6841888930807b 0x14be497840a819f 0x24be33989391335 0x101c2ea854b0e11)) (q (w 0x2636144898c9693 0x117a62ec0ed0d95 0xc440678c6d8b36 0xbfc5ee40cf8342) (w 0x31c60738bc097bb 0x1c0a63ac4970d95 0x175430588a90a96 0xfec21086c50d7a))) (q (q (w 0x321e2b18b349907 0xa6c362860b04e5 0x320e0d08c831146 0x1c2e139870b0e05) (w 0x9ca645c2891005 0x2714098492f925e 0x32562b9858e9927 0x23c264bc2870ed1)) (q (w 0x326e44a8c9985c6 0x325a64ecc2d0efd 0x147c2494c978b42 0x5740478a4c993f) (w 0x32860768bc0949b 0x24ec3814ca3992e 0x326a381c9291152 0x326e2d088811946))))) (q (q (q (q (w 0x1fb2651c2850fa1 0x326e2d08c9b0b5a 0x2f024f0c11313c1 0x329615e82c31372) (w 0x168464b8ca10fd9 0x1af43818492994f 0x308c24b81131146 0x1fb4653889501da)) (q (w 0x9f42d08c9f192e 0x326e64d85a11946 0x325a610c3f31841 0x308a64fcc9b194a) (w 0x26e464f889518ea 0x326c15e82c3192e 0x9840ea42bd8b42 0x271413941d58f3e))) (q (q (w 0x33e29180ce938b 0xaf615e85a1100d 0x7b263ac3e11929 0x14ac41d4c958aba) (w 0x18b44ee4c978a52 0x327e1398c9b8ce6 0x329e0d08ca581da 0x7b42ae82090b11)) (q (w 0xaf2654c7af0ae2 0x32b614d8cab8bbe 0x1d0c058807d1761 0x243411c824718ea) (w 0x1dfc0f882d701e6 0xbac4358c2d0e26 0x1da43f6829b192e 0x2ec62b58ac683e3)))) (q (q (q (w 0x2b344b782271585 0xc55886610c66 0xa7441481190bfa 0xb5c2ef87a9054a) (w 0x38407a85ed0942 0x32a464a85d4844f 0x11ba3d4c7af0ae2 0x15cc5a9446f829a)) (q (w 0x7dc082846e9587 0x24ac39885d50aba 0x106426785ed0efe 0x168444a87af1242) (w 0x1da2082cab31586 0x16844908c2d1942 0xc2c61e841e96a7 0x22dc49c840d096a))) (q (q (w 0x329c335867311b6 0x1dfc07982a704e6 0xfec082886b16a6 0x225449081a1057a) (w 0x41664b85a11076 0x15d447b822b0b11 0x7c42f6877f1316 0x41414d85d3194e)) (q (w 0x20ec3d78c97057a 0x168444a89210342 0x325c2d088770f52 0x7c62c081ec820b) (w 0x7b2115c0ed15f5 0xb1e4c582c70af2 0x1b8c27cc51f09f1 0x174e1a285068b13))))))) (q (q (q (q (q (q (w 0xbcc2f6c90713a9 0x1fb462e87688f53 0x45c03549218946 0x2d4e44382a5053a) (w 0x1b8c61ec93b09f1 0x228c5a982730ce2 0x194435e83191836 0xaf41fd870308be)) (q (w 0x2d4e275851f0342 0xdd41c0846315ad 0xcdc586830b062e 0xfec44d841f0f62) (w 0x118e2758823110e 0x1644059857904b9 0xf2c58783db0b0e 0x2ae4269854b03f2))) (q (q (w 0x1bbc3688b4909f2 0x1b0445b88a914fe 0x147c0d085c30d7a 0x1bf637e86ad09d6) (w 0x3541b8814b15ad 0x1c419a88250276 0x107c231833700f2 0x42c08c818d0dfa)) (q (w 0x208c17583fb080a 0x35c28f81a11076 0x2d4c079877f1256 0x21dc44084a30256) (w 0x6dc2e9413b857a 0x1b0437e86ef031a 0xbac1fd813b1146 0x2d4c275851f1046)))) (q (q (q (w 0x21dc44084a30256 0x22fc0f8413b857a 0x1dfc3d7810b0baa 0x22a461e414b81e6) (w 0x4ec0a588a30d7a 0x684490812b16a6 0x21dc08288810fda 0x24ba09dc5a10946)) (q (w 0xa6c163877f01e6 0x6843d783fb0276 0x4ee2d087ed10ee 0x3b44ee87030c4d) (w 0x3cc5b78b528297 0x1da446d8c2d0efe 0x20ec1f9851f0296 0x2fc420f414b90d6))) (q (q (w 0x11e426f84971146 0x24e44ee840b11b6 0x19ac33988b70c5a 0x117c1398319062e) (w 0xa6c163877f01e6 0x4ec43583f30296 0x208c44383fb112a 0x1fb40d0883b0f5e)) (q (w 0x41444084eb0a3e 0x151a09dc5a110ee 0x29ec08a847d0d7a 0x28d4115870308be) (w 0x147c0d083fb01da 0x299427c414b89d6 0x14bc33884710dc6 0xa74035826104de))))) (q (q (q (q (w 0x117c18b8319054a 0x32ac28f84eb0342 0x1af43758a711136 0xfec3818c830ca2) (w 0x52c275851f0b86 0xaf411384a1057a 0x1c5a035c823110e 0x9842fe88171562)) (q (w 0x9cc61589c9053a 0x152c27c86e70c16 0x13ac22f83190baa 0x19440d086bd1836) (w 0x147c1fd82bd0e06 0x11e42df86368297 0x320c20f8117140a 0x30b43bf84b5054e))) (q (q (w 0xc6418b814b0ed2 0xfec381845f0d7a 0xaf441d8823110e 0x21ac275851f0342) (w 0x3cc64e87688297 0x21ac0a581f181da 0x2432035c83b00d6 0x60c16b8743048e)) (q (w 0x20ec5e087690326 0x21ac14d81a1057a 0x220409d806b195a 0x16843f68877020a) (w 0x1ac656886b03e2 0x21dc41d87ed0276 0x1ae08285a11102 0x1aa082c5df1129)))) (q (q (q (w 0x16843e8406b8b52 0x2ffa035c06b0277 0x13ba0a5c26104be 0xdaa0f8c0530362) (w 0xa3c3b1422781c6 0x145c19b8b908457 0x2f1c61c899088c7 0x148c1fd89b11272)) (q (w 0x24ec27e45178622 0x166c135829b0a46 0x19cc18886e51176 0x68444388230a2e) (w 0x225435e846289fb 0xb1c38781c50aea 0x118e3d7829b1316 0x15cc63183bf0a21))) (q (q (w 0x2acc0fb814d0e62 0x24ac2ea81650aba 0x15b20b2c7af08c6 0x125c2f1841f0672) (w 0x2ac45a88c0f0b82 0x19c4ca87430482 0x1c1c32586cd031e 0x1c9c61c818d0bfa)) (q (w 0x225432886930d7a 0x262c163870f042a 0x1ebc41188870536 0x3d418881a10a46) (w 0x13f4435817b01c2 0x3b43b480f30efe 0x8561fd82bd019e 0x26540fb82931561)))))) (q (q (q (q (q (w 0x17f428c81b1038a 0x22dc20f8c1b066e 0x1b9c36e84970cb2 0x16142c0870909ca) (w 0x8542ea854b0aba 0x1ebc411888702ca 0x35c18881a10a46 0x21ac0bd80e101ea)) (q (w 0x1da4079877f09fa 0xfec15e80cf01da 0x2e341b241658a02 0x1b9445b89b1083e) (w 0x220419e888d0dba 0x13f4435817b02ca 0x3b407987690efe 0xfec2918311019e))) (q (q (w 0x16843f687d10926 0x18c548406b80d6 0x59602b8132819f 0x85622e817b09d1) (w 0x2732149c19b04d5 0x232c4ea40fd81fa 0x11762f6899e877f 0x2eaa0a9c46d02a5)) (q (w 0x11045eb44638886 0x145e2998c7e89fb 0x2b0a297c51f0f69 0xc0c3df45478a56) (w 0xdfe0ff837e8adb 0x22322c0c4011775 0x123448045c18a46 0x178e17f86888ba7)))) (q (q (q (w 0x28122f6c3010d0d 0x30845ad46378602 0x1a1e28f86ae8c97 0x2a12344ca6d0dbd) (w 0xc4430846af8a3a 0x1b7e15a89f48c23 0x1bf6146828300d5 0xf861f0857b0b1d)) (q (w 0x19c22bdc0650269 0x2e742c345898b12 0x1c0e27c830b0a96 0xaf238bc6370a0d) (w 0x1bf40358887007a 0x1ae1fd8afa807b 0x9ba01ec5ad0079 0x117417942bd833e))) (q (q (w 0x1bf603189ce88bb 0x74a3dac70f0ca1 0x14c1ba47bf9562 0x1d3c073876e86eb) (w 0x228e16b85e0911b 0x177a45fc1d105ed 0xb5c22e4901854e 0x2312497c4971243)) (q (w 0x1f924c5c9dd0226 0x279a4c8c7b90a46 0x22a438549b18342 0x2772385c1a11252) (w 0xf448d49cd8c4e 0x2316462812e939f 0x9840878a8f04dd 0x100c08788c493cf))))) (q (q (q (q (w 0x22ae455812e918b 0x69413981a70e35 0x28164948b8e93eb 0x247253dc037031d) (w 0xa243fe4a858476 0x1b360cf86cc9573 0x22260d084971111 0x2b0e04a810302cd)) (q (w 0x262a1dec3bd018d 0x189c494826d0b3a 0x7427d4afb825e 0x2d2612f826c961b) (w 0xbda5a9c0fb1049 0x7ee152827303f6 0x76a5adc3151325 0xc0c20f4b8d848e))) (q (q (w 0xed43804b8f8602 0xed621289050f22 0x1c0602c833f1159 0x5925c8c5f5184d) (w 0x4543804165822a 0x108411288a68e03 0x76a1dac3b5120a 0xc0c4c4426784ce)) (q (w 0x232c1da43038602 0xb4455843b5916e 0xbd24c4c2f705e6 0x251c00a4bab8d06) (w 0x2f06163892a9777 0x99e341865904cd 0x3025e3c28d0fa9 0xae198802f0056)))) (q (q (q (w 0x1d542f8862301ed 0x17dc08c8790805f 0x3de2ce826a8183 0x17c60d08a131071) (w 0x143e387850f04e5 0x1c92311c96304e5 0x23f441c49638066 0x9cc130802291fb)) (q (w 0x189c49488d49427 0x23560728c571316 0x20ea4c5c62f0bf1 0x231a5f8c74300ca) (w 0x2f4260dc625116e 0x92a547c0e5151e 0x1ba4277424b842e 0x271409a46e99296))) (q (q (w 0x308615380e5138b 0x9ca4e5c9cb06d9 0x12ec5254b5f96be 0x30f65f9883a984f) (w 0x13ee0d1831509f5 0x308263ac11315f5 0x15fc2c64c218342 0x1fae25a87ea98ff)) (q (w 0x320e1e983cd0701 0x136a64ac3cd0cb5 0xbd264ec3d3090a 0x19c5c64ca18476) (w 0x329e16a8ca0971b 0x3063c881170181 0x1c3a24acbc30929 0x1e460d088391426)))))))) (q (q (q (q (q (q (q (w 0x2072509c05d1811 0x1744f7481d80ba 0x22dc48984d89787 0x8c5e849139196) (w 0x32a62ce88388047 0xaae155824105ed 0x141c38381b5068d 0x100c20d85ff0a06)) (q (w 0x106e16d85e0868f 0x140e2a086af10f9 0x252c30682210dfd 0x1642281c5030d5e) (w 0x36c2ff460d8472 0x69c58646af81d2 0x23e44f141a793de 0x1c1e19e897c8dff))) (q (q (w 0x252e1bc804b06e1 0x23124bec2a705e5 0x3a42fe49e381b6 0x4541a28424961b) (w 0x100e2018afc9957 0xa62363c6c71471 0xa1c4034a3985ba 0x32b6144880095fb)) (q (w 0x199e12485fb0ccd 0x32be19e80690fd5 0x45402b83451159 0x32ce14787d09963) (w 0x303265ac5a50fd9 0xbdc1688a7b054a 0x68417a81db132a 0x29ee3418ca70cb2)))) (q (q (q (w 0x16fe34485bf14f9 0x2ac4607825f1401 0x329c2df4c0d8482 0xc3c19c86831196) (w 0x216c4ba86db0da2 0xc3e250852309b2 0x271a2dfc2d71129 0x6c45c4485b8e1e)) (q (w 0x1e36091878c938f 0x212265bc2a91351 0x167422f4cb98b4a 0x68429183111326) (w 0x12fc3cd86b29977 0x2fec2d0888a8f37 0xa243f488031972 0x200e3b288870506))) (q (q (w 0x219c65cc445110d 0x1e6a359c8670d66 0x32e425f8431085a 0x216440188670d66) (w 0xa3c443442d911e 0x15cc288442d885a 0xa0c15487e88d67 0x219e16b89a89007)) (q (w 0x222c2a2853f1006 0x10b621688871916 0x10b621685a1110d 0x21ca2a2c2d7196d) (w 0x21240768cbb0b46 0x150c14687cd0b4a 0x102a401c8870fd2 0x200c41b487392d6))))) (q (q (q (q (w 0x223e076812e9007 0xe0c1f4857f040d 0x11ec017420783ce 0x1d542fb86a1185e) (w 0x2461cf8090805f 0x1c424d4c12304f5 0x24c2388c0f31696 0x5425a5c19f0626)) (q (w 0x57e069829502be 0xd6214ac1f502a1 0x9e42894cb796d6 0x57c2ea85850b06) (w 0xe1c5b981f3086a 0x21720afc4e309be 0xfcc01e815f0b42 0xa3c42e415f89be))) (q (q (w 0x57e0af891a8b07 0xe0408681110bfd 0x1674130811e8b0b 0xa560098294823f) (w 0x2a5265cc05104f5 0x654018838b024e 0xa5c05085a9065e 0xa541c2815103d6)) (q (w 0x317c4c381f68063 0x5461608b2c8143 0x53c21c83590142 0x214018800d01a6) (w 0x21c14a8285001b 0x16b41c381870302 0x110c21d844716e6 0x32018c4b902be)))) (q (q (q (w 0x2d442d68087070e 0x110c21d844716e6 0x3614284b902be 0x2bdc2ae8c5f05f9) (w 0x341618b57029a 0x31e404f400d96e6 0x41c14a82c302ce 0x340f480130012)) (q (w 0x111c5b985ad070a 0xc425c815f0876 0x1f7c01e87e0801b 0x2164e7885c8063) (w 0x2172043c4bb1845 0x273c006809f8512 0x2861448ca2801b 0x10c2069c2891231))) (q (q (w 0x85c0ed41078692 0x53e0d0806909de 0x27a0cac31114f1 0x41a04fc0d3007a) (w 0x124a083c4bd0886 0x9f43f680ed0e16 0x3b435b80d30512 0x18c069827d0fda)) (q (w 0x21a20f5c2890e86 0x10418e8b4b021a 0x166427581310756 0x1a4c1b7836b0b36) (w 0x1c2c1888cbb0c4e 0x124c03480ed007a 0x34c27484431076 0x3463781871046)))))) (q (q (q (q (q (w 0xa240f5827d0fda 0xa2414287d1013e 0x192c17c85d483d7 0xd3422184e91736) (w 0x148c440883b15ae 0x16a428d88770a3e 0x343b481eb0fa2 0xa2414280d3080a)) (q (w 0x152c300400d813e 0x23d445485d5081a 0x110c25e83de813f 0xc1c5508c1e81a7) (w 0x4400a800b187e 0xa1c00641eb8886 0xa5625e8b5c801b 0x2ab214bc4b902bd))) (q (q (w 0xd4c28842c180d2 0x49418342f98afa 0xab4425432f824e 0xd4531438b8482) (w 0xf7e58b812f026a 0x146555805117c5 0x15b2149c2b30525 0x10442058035003a)) (q (w 0x29aa2bec12f026a 0x49406a423f847e 0x180633d8bae8b5b 0x76a425cc8715fd) (w 0x21a6123806715d2 0x21424c3c3d712e9 0x13ec5fc4a638a92 0x19ac36e8c051072)))) (q (q (q (w 0x13ee28e84eb0c9e 0x2d6a36ec28d0f85 0xedc2ce834701d2 0x24f450d842516da) (w 0x1ba40db84fb116e 0xa343e180690342 0x1d6c42488110552 0x147427585d7051e)) (q (w 0x21142d0884f067a 0x11a42814347936e 0x22dc49e8b0716da 0x189c31283ad1152) (w 0x140445681331396 0xede19e851d09d6 0xd1c234c2830fbd 0xd1e147875b0226))) (q (q (w 0x15c41fc82570b1d 0xaa4434873d0a52 0xb3417182e70ff2 0x23c40d085230f32) (w 0x1f0c23489cf109e 0x21141a38847051a 0x13ee2868846868f 0x13ec19e89af0db9)) (q (w 0xa3c3ad83471086 0xa3465787c2868f 0xa3c3ad834710a2 0x1cb46068a7a89f7) (w 0xc3c1e686890cb6 0x1a429181a10716 0x11cc45e88491022 0x12842dc82a91302))))) (q (q (q (q (w 0xa3c4e7884f0eb6 0x214414687c308d2 0xd1c42284fb136e 0x11a64aa864e861f) (w 0x1c7430586e10be1 0x16442a58b190e42 0x8e4123873d07f2 0x16e40d0846903b6)) (q (w 0x273c42785290552 0xa243fc82830fbe 0x1d6c034834710a2 0x148c1878843051e) (w 0xcf43f5430f908a 0x1d6c034830f108e 0x1b741a38851051e 0x32ec2cc887e861f))) (q (q (w 0xd340cb8514868f 0xa3c3d741978f3a 0xe6463344698e9a 0x65e29581968733) (w 0x13ee587833b06c9 0x2542281c0e11829 0xeec1ac45f191da 0x134625384d08777)) (q (w 0xfaa1a3c0ed068d 0x12fc52343eb88e6 0x13de49d84f68d13 0x1b7606e80eb0bf9) (w 0x105a370c06917cd 0x12e45b546e988a2 0x1d361fc8bea8e3b 0x31d23ccc0db0be9)))) (q (q (q (w 0x22e42e8479d81da 0x22e462447eb8cf6 0x22e44f9883890d3 0x24a443449519252) (w 0x1c4615a871090d3 0x255606d81a113cd 0x136a4d7c9db03b5 0x1aca4dbc3d30906)) (q (w 0xaa450046b386a6 0xf5c4fe8a0893e7 0x127c1e689f693fb 0x14441e284309403) (w 0x14460928a54878b 0x276e03489db09dd 0x9ca4c9c4eb1325 0xf6a523c0e5056a))) (q (q (w 0xf6e26d84d5075a 0x281e0b18a0702cd 0x13da4c9c1a11325 0x1eac206829b0b32) (w 0x10d227bc8f51152 0xd3460f4a558972 0x1ba607f86e894f7 0x28fe2cb859d147d)) (q (w 0x2a5636d8c130da5 0x137a56bc5a10925 0x11143cd4ae987da 0x197c6148ca0961f) (w 0x22e45458a5f1432 0x1b6c36986830c5e 0x1fa43ec849715e2 0x9dc21a4b2d88fe))))))) (q (q (q (q (q (q (w 0x1f5c5968b4b8bd2 0xa244ac89150f72 0x1f7c58787e3051a 0x2ac45464b518b4a) (w 0xf3432d891d151b 0x297c26d88df07a6 0x22e434086db14de 0x11fc313862d0c5e)) (q (w 0x16ec5cf85c896b7 0xf4c1e686a117ea 0x22e447a86f908fe 0x2dce61482f496bb) (w 0x136c36d868314be 0x22e45378ab116ba 0x237c6414b5d88fe 0x17fc5ae86d309b6))) (q (q (w 0x29cc4f681110bfa 0x11fc5ad8a19124a 0x1f840898c7294e7 0x329c572866096b7) (w 0x2e7e2af83d896bb 0x2a570c4a115c1 0x13621a4caa10692 0xca420b42c18582)) (q (w 0xfbc1f28ba68653 0x2a8616b895e87cb 0x60c5104ba7855e 0x24de123893697c7) (w 0x2a425f3c28d0f71 0x13a20d1c1a301d6 0x12e41f24beb82fe 0xf960bf84e309d2)))) (q (q (q (w 0x182409987b706d5 0x19f43ef86950c52 0xd742d182f50b4a 0x1d441f2873500ca) (w 0x2f9a304c2d7141e 0xf9439a8609048e 0x18263eb8b0f0fe2 0x12343dbc5a50fbd)) (q (w 0x1e545508771122a 0x1f5c58787f10c12 0xf2c5414609922a 0x182614486088ee3) (w 0x2a0e2c3824f0afd 0xbf2035c47f00d5 0xa243f64bf5946e 0x2a0e5418590981b))) (q (q (w 0x112423f8b5b0ea1 0x2ca2487c8d9121e 0x32dc5894b5b87d2 0x17c02c85f69827) (w 0xcc62d78330982b 0x146555805106ad 0x228a44dc89b1239 0xd2421948a38952)) (q (w 0x2e4e1c18b928867 0x17925e6c25b1799 0x276260fc577098a 0x149c35949d9861a) (w 0xdbc01c831c8d67 0x15b4204403986ca 0x127448e4c3f81d6 0x319e16b8ac09893))))) (q (q (q (q (w 0x266a270c17f09c1 0x1b6c30580f312d6 0x196a4b5c6d311ea 0x17342588c0f073a) (w 0x2ee457f85dd0b96 0x19ac30588cb0e42 0x3a43cc44b18b72 0x1e6625089128bbb)) (q (w 0x244e086811117f9 0x17ea164c10d0591 0x30924cdc2d3059e 0xf43ae4bb986aa) (w 0xf43e24bfd8eb6 0x3cc2e94c258f86 0xf442e45d38cde 0x11dc235466f909a))) (q (q (w 0x91c448446b87fa 0x8641ca891c98e7 0x29bc17b82f30ba2 0x39409a439594be) (w 0x20740b285f69907 0x13642398ba2990f 0x10425d1cbbd09aa 0x7fc2e54c3f987e)) (q (w 0x2bfa0ffc2ad05e2 0x1032650c8a1044a 0x814048497992f2 0x3f60bc80fc8123) (w 0x29ea5adc53316b5 0xd4c1e24a7b8886 0x1c1e2908706878b 0x7aa2e9c2b50ba5)))) (q (q (q (w 0xce450041eb871a 0x264e28f8992871b 0x1bf2067c247019d 0x36c4f346fd848e) (w 0x3065c780c093cf 0x8fa1c9c3931789 0x2d8c29c41e383c6 0x68e02e81a2847f)) (q (w 0x91229cc9290f21 0x3b427b41e383c6 0xe563468394848b 0x13de3b580ed0fdd) (w 0x311c434854b1705 0xaa445c830b080e 0x28dc0a68a388d1b 0x1c4651f8710829b))) (q (q (w 0x2c423c8c2e70bd1 0xc2c1ba4a01855a 0x25164a289a686eb 0xf2251ccad314ed) (w 0xc840f543c987c6 0x140453d86b308c6 0x16ec23285cc83d7 0x296c4838bae88c7)) (q (w 0x28fe1e98c0a88cb 0x27604e855f074d 0x2daa469c2b511a5 0x12f43d04a77897e) (w 0x29ee16b8aba8f43 0x220a588c28f0ed5 0xa343e94b6b869a 0x2e3e1fd887e9707)))))) (q (q (q (q (q (w 0x2c8a5e2c52317c9 0x230c3704b238b32 0x1b8608983fb16da 0x32ec35c859b0be5) (w 0xd1e07681a1068e 0x1dac5c1883d122a 0x213a2f9c879051e 0x17ce2d185f30b4a)) (q (w 0x230e2f984591441 0x152c5cd84f916d5 0xb5c1778239167a 0x277442f8b0f112e) (w 0x24a4371862d0cf6 0x1c5460e86710ce6 0x13dc3f783f30f02 0x21e42d2884f0506))) (q (q (w 0x20245c189430b46 0x17cc29b84590512 0x230a510c28f0ed6 0x52a461ca2102fe) (w 0x22a449e8bd114d2 0x76c328864f1252 0xd3444184eb0a3e 0x52e413888b066e)) (q (w 0x52c51583230d45 0x225c16b890d054a 0x1fbc1f98b0f156a 0x1694427828309ee) (w 0x18c4a185a310f2 0x1d14123828f0ed6 0xa244048b831186 0x52e2f9853708b2)))) (q (q (q (w 0x24a445b888909bd 0x44c4ee86270c4a 0x13dc43c814b10be 0xa0c2d1884f0fde) (w 0x1dac5c185a507e6 0x52e2f98459051e 0x1e622f9cc6d1261 0x193e312862f0db6)) (q (w 0x1ae2444c14b1125 0x2aa2461cc091596 0xa244494943848e 0x29a648a88929443) (w 0x98c3b584f70d95 0x128c449828f14d2 0x2f72365c88910da 0x104420583fd07fe))) (q (q (w 0x11dc24483dc9113 0x1f84141885c94d3 0x8040494acb868e 0xfc01d81d30172) (w 0x24e034889e8077 0x59205cccb50fbd 0x31846048057008a 0x230c63b404581d6)) (q (w 0x87c11180450816 0x196c48e8ab105ea 0x126424f83fb0702 0x80647a8612808b) (w 0xc5c62985a30fd9 0x4ac100840b0812 0x8063ef87e107f6 0x59436e8a8d0cc1))))) (q (q (q (q (w 0x1fa4341862f14be 0x29bc1fd840b0fb2 0x1f8401887df0d96 0xe0460c8c7a843f) (w 0x128424f84990fe2 0x1b1436d8af1092e 0x8043ec87e9043e 0x1b2c20580eb01ba)) (q (w 0x1f7c3f083fb0062 0x5945ec8af0843f 0x1c8438f862f11f2 0x102c06e80eb043e) (w 0x1b2c1fd87d90fd2 0x8043ef87e10062 0xe04630812e843f 0x11424f8499083a))) (q (q (w 0x297c0b28af114de 0x1a0c31786d30e3e 0x87c35c88f51272 0x1f7c01886cb0402) (w 0xc63f087d90fd2 0x1160978a130269 0x2a1c100cb510fe1 0x1fb453787210d06)) (q (w 0xbda10fcc0d0fae 0x904156854f0fd6 0x1fb46538200883b 0x29aa100cc0d0fae) (w 0x76401d84f107d6 0x15c0d9813303a6 0xeb41ef80e718c2 0x23e458b8af114ba)))) (q (q (q (w 0x1e8c32986290c3a 0x19fc34088f51172 0x8ec100867b0cfa 0x1f643f486190cc6) (w 0x1fb4224821f083a 0x30343eb84050062 0x1f7448f87ef08fe 0x8441d285608077)) (q (w 0x8062508ca08367 0xc6202847f0061 0x30a2108ca1916e5 0xc43f143a59432) (w 0x1f74224845911b2 0x2e21f5cc0d0fae 0x111430444f188fe 0x186608984248c13))) (q (q (w 0x1f7a195c32b082d 0x14342d287f118ca 0x1d4460687d7122a 0x183c3d3471f941e) (w 0x16943ef83fb0226 0x1ee4507875100d2 0x1c7c1ae878b051a 0x13a42fc8c548e3f)) (q (w 0x1aec21086c50c5e 0xfcc08984df092e 0x1ee448a875107d6 0xa3465a87df07f6) (w 0xfae38f87dd141e 0x1f7430485a31321 0x1e52304c3eb0fc2 0x2d9c179873507ca)))))))))) (q (q (q (q (q (q (w 0xfac3f08445122a 0xb5c4b88c0d0fae 0x1f5c48a85b9092e 0x2c3c3f884df181a) (w 0x1f84222828d0f72 0xa3430443e587d6 0x3521f2c3e507e6 0x12a44c743eb827e)) (q (w 0x1f8c27889148c13 0xb5c30444f187ca 0x1aee50c865e8c13 0x30343eb8b2d1229) (w 0x1d443db83e50fc6 0x1c7e147828d0f72 0x3e61a7807d01f1 0xf6a3c5c71f17ad))) (q (q (w 0x1bac37887a311f2 0x1fae52987e48de3 0x1bc6379898b0de1 0x37437888170fd5) (w 0x1f643f48b4701d6 0x245460687d7083a 0x1f9401d86ad0a3e 0x10d408583e50fc6)) (q (w 0x87c5e786d9064e 0x1ee427889150172 0x1d44146835d0e3e 0xd3c19b830b0f16) (w 0x1c7c218834d0fce 0x1b6c085898a864f 0xfdc52e8735086a 0x1c7c3dc83790796)))) (q (q (q (w 0xa3448a80b9064e 0x1e2c3a883e50fc6 0xd3e16685e8864f 0xf6c5ae86fd0fe2) (w 0x1e8c34086db15e2 0x4cc313862d0c5e 0x13c420e87d90fd2 0x245405c803b0d5a)) (q (w 0xf943f18c0d0fae 0x42c21a403b86ba 0x1f9419380530076 0x13c448a821f0b46) (w 0x1d44146871f0f72 0x1f7a01dc5370f16 0x1f643f48cb514e6 0x1ee460687d7122a))) (q (q (w 0x1f8c01d87dd051a 0x1eda01dc95907ca 0x238431040318062 0x80205cc2ad0482) (w 0x1e6210fcca7120e 0xc9e33c868111f2 0x1f5c14680310f71 0xf943f1803b181a)) (q (w 0xa3c3a84031922a 0x239c5c240318062 0x63c3df403b8946 0x11410f8a870042) (w 0x30545f380010c9a 0xe0432d86a11676 0x23e420184d9079a 0x1a0c31786590d7e))))) (q (q (q (q (w 0x1ca439584730906 0x158c5da88e90e5a 0x16e42508529166a 0x1fa43f0850d0fe2) (w 0x1d443ee89150fb2 0x30343eb83e50fc6 0x232c42540218a02 0x1f8c57886d10a52)) (q (w 0x12a448a87df07ca 0xf943f18031087e 0x8628680210fe2 0x63e1e6833912e9) (w 0x1822010ca0f0041 0xcec4d1421f88fe 0x29cc3dc44f1879a 0x10044cc4621851a))) (q (q (w 0x2ea45f344018932 0x1f743a883e50fc6 0x8601087e7141e 0x1f743ec87e90c41) (w 0xf943f18a0f0ea2 0x10fc3ef8c0d0fae 0x245401880210fc2 0x841ae890e8043)) (q (w 0x24541f287e30062 0x121c26d40218fda 0xf9611d865e8063 0x1ce41038c410359) (w 0x6b629985170642 0x4d4099811118c1 0x24941c086a1182a 0x10fe1e684d8840f)))) (q (q (q (w 0x237c51f8b09040d 0x145e19b803a840f 0x85e10b821d0a11 0xdba284c4c714d5) (w 0x2e743ab462180be 0xf0e1e185b48c9b 0x28e22dac4c118c5 0x1a9a35fc3f30a56)) (q (w 0x2102353c4bb0982 0x10ec51e46d99596 0x1c7e25182c08de3 0x82a39ac481109d) (w 0x25406147398ac6 0x1e2e26289608ea3 0x1e6642f86cb109d 0x6423d1c2830041))) (q (q (w 0x3b4519419181da 0x1ee60d08a468f6f 0x291a3dfc4a9127d 0x1aa2c4c54b0b12) (w 0x1045e5406b8942 0x263c15982a1044a 0x2e8459580e101ea 0x1ac4cb85b915c2)) (q (w 0x10623f83fb0942 0x248a035c5f1148d 0x2c2a112c4c3128e 0x130c21a45f18736) (w 0xad4246894c8faf 0xf7e56d83de8fb3 0x1e4213ec27d0041 0xd3419147dd897e)))))) (q (q (q (w 0x18c64147df8a56 0x844dc8bd28fc3 0x1f962998b3c8fc7 0x494197830906e1) (w 0x29541a44127824e 0xc2622181251456 0x31fa197c4b91699 0x317c1708af70abe)) (q (w 0x244216ec38305ba 0x121c3bb42e1889e 0x1f8c644444f88fe 0x3a447d455f84c6) (w 0x1f9e14e88b28fc7 0x1fa66538c4b1311 0x1fae26a88690da5 0x172a3f6c279086d))) (w 0x3b42dc827311da 0x1fdc416883f0552 0xb97 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(6,16980385985),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(16,1474612),(17,419244659253953566905695262797196106547206),(19,128450877253388956818538501),(21,564563529583925776382690467982),(23,20771337599837721755763337266649415684),(24,1585335794821365789),(28,6653437518339196800118881595760708),(29,436899747228860438),(30,16979255381),(32,314474552821496187610827604021),(34,123622995624126564679229460),(36,9408956488511255027847),(40,9408879935014238273736),(53,38388006895661207014055961),(54,178283314408939000453610389508),(55,8560262138234951311495),(57,9150490364358582894632),(59,8560262140434175893637),(66,16980574422),(67,140202833830081),(72,1207024624592855044),(73,29319919527911915526496276),(78,936861435589664925),(79,1032518464258541976168249720852),(80,1581096),(92,4612235513111626752041),(96,14648255077280830267396),(102,12544200348019135275027),(103,31434469571377318393446417),(105,1013428127551529120),(108,14942159953224739758086),(113,900803498021822473),(120,250091696365813772688004620293),(123,1387154318989631524),(124,4381532849361518494536726897410193),(126,846763051877277829),(128,117111478493317),(130,9372062935482716618805),(131,123709488226505),(132,15385147564608570695757),(141,136349710737540),(143,69288037731720674820661510648021286918),(147,574469468155712448458019496068),(157,16979918888),(165,138555177050236),(166,8080543201828881580189),(167,732891939054826197901163962393),(168,16980123821),(169,122608030015634),(175,1139534415682822360),(178,1261055727171215367),(198,15089819494550180372486),(199,31435650401716857226207240),(200,4612122914324513988633),(201,123708548317337),(202,107598382910852910686052425),(203,127007083225174),(209,31435797935115607229014021),(210,11363649248705133256724),(211,881497936615941464543983771653),(213,8707908163811694452869),(214,628943061641223229214865916057),(215,1144045712428294318),(217,138554371768461),(220,11953940561512800755716),(225,1044962121572753543),(228,1035923583082487942),(234,56494218272293882079840806851290644484),(241,17614096561584327188257083269163991089),(242,1769972931565568044),(245,1040457423105220809),(246,140203705860258),(248,89466672481051857104838697),(249,8486502191785355886792),(251,102266259734690),(253,11807303351597028188180),(254,114861087508177387602190381),(255,114859759342613973703311405),(256,14093884498192760496175),(259,871594416375427377095636434969),(261,130857454665901),(264,53174799168554637821301394886822797337),(266,1121520016233308313),(267,13208337187766832341039),(271,4686036011752366972993),(274,631415616657173125778357067908),(275,6653125571957956327228293180325929),(276,126941269622481847775969294),(277,136904633532440),(287,569517707998534876020811677844),(289,14610298719827592028177),(290,1032518461159475452188928942105),(293,32038895664264827327799312),(306,1121523314164293729),(307,1072087508490764745174706987016),(308,227799103071384261606796066828),(312,128150748948012475185659933),(318,1581108),(319,1384500),(329,11363757328498919055401),(330,8302007728900203085969),(331,1139534415481471191),(337,1711436584052023325),(341,1441187617906696221),(348,851279847053607069),(350,11363433067675876753413),(352,29319919473868719998050326),(354,15385147558010427047996),(355,1148557005885292701),(356,1787965337627713540),(357,1135012671898681519),(366,76775275984664294376071330),(367,1148524020670759074),(368,1013427027905683604),(371,140200551743650),(372,13208364209916567396390),(380,1148545463832207567),(385,1540300898059345987),(387,887298196832829572),(388,8302003219252859125907),(391,9187505485976468881481),(397,999917329072070806),(398,12027736550504854511622),(401,8560262142083443769477),(403,1445725305884565583),(404,1031443076219510932),(405,972894631258914949),(407,123709756727497),(408,959378884239335556),(409,1026937276696404100),(410,1026937276964839556),(419,3726625148993387438105),(420,8043748802220925706402),(423,17114579007),(427,963883583378350214),(428,1035941177416278150),(429,1035945575865442438),(441,7969952820925856006277),(442,8560226109437931724809),(446,1513259508011958288),(447,4575283464424686755886),(448,15053020595190753755202),(452,9408974512256620175567),(453,37782769078483210838769672),(454,436896997912944662),(457,2515281262251981731508037960089628),(458,63144820480369490933441471402446692412),(460,12101532537847171063878),(464,130857454641328),(466,5679337158002905149120721946222617),(473,106397573658627413702680644),(474,8376949633909195151592244694401028),(475,20937876489859058136833828505528745992),(477,1035942826683719814),(478,67405252188283597323616392),(479,1860056471401119795),(480,140202632405191),(481,126457260597391),(482,1044962121640239311),(484,8781663611061588770958),(492,1062977069167222960),(493,106397868775004646683508752),(494,262472305868950137102397882384),(495,58492928527080002236423596970835386388),(496,1044948926493753519),(498,119687567144357779625836585),(501,82473305399323),(512,436899747497435206),(513,1540282755445891091),(525,1720444884026638383),(526,4612140932571649646633),(534,876630),(537,549711271869839665271319838870),(543,1585320401457242185),(550,119307279974472),(551,954848891298914397),(555,119311306506264),(558,38386863053418398359134228),(559,257522057164249056065618214932),(561,1711436584253612092),(562,572025877991792700),(564,1335320),(565,15385147559110341468186),(567,122060489056413),(584,2150173130585465956269840052797468),(585,16980574308),(586,2515281262251981731506388558430236),(597,12618144960200965808201),(600,51344007512730298545539453113579569196),(611,14021056788617746849869),(613,972895730300788883),(616,1585320401323032655),(624,8302034751047790207121),(631,89464237222577360865640456),(632,31435871776159289402007620),(635,9297969744653746610197),(636,13134568225872583925796),(637,886464203882927368394676707396),(638,122060220833945),(641,14647097636781151133702),(642,3991983132392807325053001755931206494487461892),(644,517285692445210994337682371364177278681104),(646,17114800359),(647,69292256797301140698157940413340917796),(648,1144032512986611838),(651,896269658335404054),(663,13134545706772720951337),(668,69288118900976797830923147639467089926),(670,9150634525732254580777),(674,4686036011753105006645),(675,15503843529),(676,572025878662881333),(680,32947139744644019507281964),(681,1639378441399271468),(682,1139538264443093156),(687,64078824093971460756021270),(688,1135037413527748780),(694,32039670540121858879045636),(695,1143998428126150782),(701,1261048029516038161),(702,6896712543703496560642099014475796),(703,1144045712428351662),(704,188022595969049),(705,14362550358),(706,262470492037476332790977060868),(708,4807240592208833571637136569114649),(713,14094897809208564785231),(719,1711437685778513980),(726,118207835963539),(730,140202833731744),(734,1711436584052031547),(735,139654620258367),(736,107598198429891477224464425),(741,42207289232241101884491809914328743961),(745,68725181423645),(749,14093884496543895789647),(750,14499438108649850052614),(751,572010483352567861),(753,262473514794756239832910438404),(758,262470492369558262365773406226),(760,4021840607618468773892),(761,257522056684620191652699734036),(762,1769950938648330244),(763,1787965337157812228),(764,1261030437330010129),(765,1751958533056086060),(766,1823994134176776196),(767,1842008532686258180),(768,228706941935676),(769,15385147558008749203476),(770,4612100396326377136148),(771,2398355985746165399560),(772,572024229395660865),(773,3547445),(774,129757943038001),(775,1265559329550417942),(776,31133566511758590756855849),(777,228704928890967),(779,3318029),(780,1540282755446259737),(782,3481873),(783,3547409),(784,99135754491495030840303621),(785,1337602078234935316),(788,3449113),(790,3514649),(791,3547417),(792,26125523834746536901935366280785028203013233229828),(794,3350811),(795,262474421489161483201370275844),(796,3416349),(797,37782732284096247601995805),(798,3514653),(799,3547421),(800,3383583),(802,3547423),(804,3252519),(805,626467785877943291241995747504),(806,38552277399015948238422725936553730244),(807,1265581320789745743),(809,3449129),(810,3481897),(812,3547433),(813,14942340130748496445506),(814,3318085),(815,1783483730447679532),(816,1819512527466643500),(817,1842030525603495980),(818,3318097),(819,32038674262801896899411984),(822,309517654545131344502293340220),(823,139104865665236),(826,8412530502476195242009),(827,756685010740740136),(833,3547457),(834,1026900988382969956),(835,33249260523574189116170278),(836,1148541614467752086),(837,900800198816596040),(838,8458339278116590225033410459901973),(840,2810185),(842,3449161),(843,3481929),(844,193522570109020),(846,954843394345042004),(847,864771401797632064),(848,14610298737421724516418),(849,1134987379439861884),(850,1143994578694602878),(851,9408852910117939150934),(853,1035908187637710950),(855,15089733919008555704326),(856,4686035995259021303868),(857,127008962699471),(859,228700096462856),(861,5679337158002905117586178705793049),(863,9408879932814342496418),(865,3514711),(867,115758705980227952252215369),(868,684627416702812184),(869,138546787311701),(870,6004321182859828933574743132520453),(871,1008886589873487968),(875,4612100396326712680473),(876,64685353223780759960363033),(878,14942245541958624911366),(879,1878069769794920477),(880,31133049971391630768676889),(881,3481957),(884,1013427027301343385),(886,3449191),(887,3481959),(888,1013430327111753888),(894,2398355975300804952081),(895,235859270705246),(896,423386198627786759),(897,3969848465594639959279380343780892915039281188),(899,99135717629532080812924953),(900,107598382910851808959569961),(901,126039851215756278637076500),(902,4612172460519632535612),(903,126034354072493372836585513),(904,4612172453921891459101),(905,1040455222470844551),(906,1134992872366907445),(907,487301963811353673864738312059618219671556),(908,228702781161532),(909,51177427936563469212387987540404125700),(910,1013430327178879111),(911,29319661219451688064327702),(913,3137877),(914,51177427936563469212387987541813526534),(920,136354073264332),(922,9298113844446847803421),(924,127557308883055),(933,8412679160296561352741),(934,123709555220625),(936,62870636581019528467644549),(938,548888),(939,1071984270032773325),(947,15237474523479968129046),(952,99139628415836901037383705),(962,1040449724912705683),(963,484579372508127609298420768501293839138852),(964,1139538264174731440),(965,1148554259388358860),(966,127008023060633),(968,140202632118434),(969,1013431976445812881),(970,810733703222796349),(971,139101979811997),(972,138552828133500),(973,140202833805527),(974,3468379745758248083481),(975,186922681524277),(976,123709555400911),(977,2039860),(978,140202833805519),(979,153937466564616),(980,4685896368825488080947),(981,15384967400829514850329),(982,99135643833552435346219033),(984,123314344747336099095494722),(985,3800466178931396591689),(986,89766579484054497595400233),(987,28413151353713248545480726),(988,93091900251237576014536729),(991,4685909894469320687636),(999,3579091739246523285552),(1003,1148538315999994006),(1004,11400650854581838192669),(1005,102762421323924269040902169),(1006,1148541614467416226),(1007,8523368657784785150085),(1008,10330415394599534272529),(1009,2150158270771006118239077379776518),(1010,1062975421241958576),(1011,11363577191111498047513),(1012,122113314269300151913193513),(1013,37782510954696407897251876),(1014,118761685827751),(1018,1265562078530797588),(1025,109963243249689),(1026,11363464594523139940357),(1031,3394583752915957219336),(1033,15384967400829514850324),(1035,2150190453584585897409895756611588),(1036,1720444883154198590),(1038,1261030437598470149),(1040,193520556802139),(1042,136349240836228),(1044,572010485097603134),(1045,1585336894333083733),(1052,11363649245956354228265),(1069,257522056057354327554863267881),(1075,4686036011753105006652),(1076,15385147558008749203492),(1081,102770058275970783923052564),(1082,30528771529025051397619720),(1087,12544240880419607224340),(1092,841831266642862133021270769670),(1094,6198808653876867432469),(1095,1261054628464893974),(1096,1441220604597764125),(1100,12618036868861838114889),(1101,3813571725788089097428966604677465285943738412),(1102,3579091732646768836616),(1104,1720444885033271358),(1105,1720444884026662977),(1106,11363649242107861958661),(1107,1720444882952806462),(1108,3416421),(1109,3468379737509561810964),(1110,3468379737509561810952),(1111,436896997308571656),(1112,1540284404713701401),(1114,1148536666665377993),(1115,3383639),(1116,3416445),(1117,107598124629397786098835497),(1118,4612235513113774637133),(1119,11806389120873141706761),(1120,8043501078399339872396),(1122,423386195406520339),(1123,1540282755446104086),(1124,12544348973408069525524),(1125,3383679),(1126,8301827554674377588872),(1127,1013428127551529110),(1128,10330559503190271901704),(1129,11363757328498918924313),(1130,3468379734762661847065),(1131,1482876),(1133,119303454654488),(1134,1013428677844263072),(1135,193520556793941),(1137,274854729019115366590001463342),(1138,123709958062281),(1141,210562987049040),(1143,12654934865557425012774),(1144,17114652862),(1145,881516070503235680685217357860),(1146,3416405),(1147,127558852403366),(1148,3514721),(1150,250083535267882063511752671273),(1151,1040450275608436886),(1152,572010483352510493),(1153,227806659927749087301724176396),(1154,115465033918161135642271766),(1155,3137857),(1156,14056914437307206746182),(1157,1445688469291827220),(1158,19647332235247981995261972),(1160,972894631259349140),(1161,262463238002884740209696759812),(1163,16980418748),(1164,16980574292),(1165,2072660),(1166,262470492037476332793191841836),(1168,4685896368825353805844),(1169,7933005284632488460420),(1170,153937332346899),(1171,175934679687233),(1172,3416373),(1173,16980222140),(1174,2793781),(1175,8227819849765290942484),(1176,25692699239112873404039188),(1177,3579082728199984545812),(1178,7969952819276588228755),(1179,4686035992508765642769),(1180,3514709),(1181,16980082797),(1182,3383655),(1184,1531270607113969684),(1185,31434469665955660219686920),(1186,9298230997419579539653),(1187,122060488810643),(1188,85838345315539249942134796),(1189,8560262142083443753095),(1191,37783433282875301464145940),(1192,126035128835757662777286697),(1193,96722773477331946982350908),(1194,3726634145196720463891),(1195,8560262138234816569353),(1197,136903425425432),(1198,3579091739246523301948),(1199,4686035995257544884284),(1201,51178016225478991900676069276831260692),(1202,63473212966837899587181743815665336364),(1203,8560262140434176311432),(1204,8560262144832491298952),(1205,13023838211936069525533),(1206,172884213733421723996520405304915589038133),(1207,175930383802416),(1209,31435650392705809278091272),(1210,31435650401713008532832264),(1211,4612235510912603635741),(1212,25692699239116721896062996),(1213,1387177408666705956),(1214,1441187619047645213),(1215,1720497661725876289),(1216,4612235510914550038588),(1217,4612235510914415722556),(1218,12618144960200697258009),(1219,31435650401709160040374280),(1221,1950081180317696017),(1222,16710631448),(1225,31133566403653505653219348),(1226,89464348029142593159110694),(1229,1751958533525987372),(1230,5756068766866458976280),(1231,2398355985748044693524),(1232,8781695134059420057773),(1234,136903559659604),(1235,9298230997419579539660),(1236,118210252030105),(1237,99135643811030588717342728),(1238,1071984268556165296),(1239,31433842382078812268707848),(1240,30527332525343722908581896),(1241,12544240884268099321929),(1242,238045945298952),(1243,1585335794821341257),(1245,1531291499445788692),(1246,136903559659584),(1247,1531274456545517588),(1248,153940822007828),(1249,563017029335293981),(1250,2213847999418284015624),(1251,10066845735),(1252,11363577184513824161817),(1253,31435023117833409453539336),(1254,228704257253396),(1255,2072663),(1256,756683907134595081),(1257,3579082725447514095624),(1258,1720444882952634419),(1259,1265563178176782358),(1260,12544222866021097775177),(1261,30528070408617471045214230),(1262,153937466564628),(1263,37782068178760806374227988),(1264,3394592769464886042644),(1265,423386197285609491),(1266,2629913),(1267,391842307055493139),(1268,12101951365465422479368),(1269,22065294554938933353062422),(1270,1261048030589820950),(1271,1261037034399662085),(1272,62870636653085369849487502),(1273,4611978786491584626724),(1274,51177428023221085793878941840464576518),(1275,3579091736498750930966),(1276,89464237222577360865640473),(1277,15790975927630359339028),(1278,29319845655362830996938769),(1279,1121524414547656776),(1280,1441220604597739537),(1281,572025878662783005),(1282,126034501659974902867107860),(1283,623979814880775734392358338700),(1284,1441187618913329169),(1285,7084252354570109820981),(1286,945888953394594157173219557438),(1287,16711360564),(1288,314470321470415540720478142508),(1290,62871559003799854209179781),(1291,562997787881807901),(1292,14647975849154721423385),(1293,124825649627337670324174870),(1294,12544348967910376710164),(1295,12544348967910376710169),(1296,16913014908),(1297,262466865186185465618499870747),(1298,123709555318944),(1299,117657945956485),(1300,1013430327178879174),(1301,118761685827731),(1302,136353871487108),(1303,140202833797310),(1304,140202833797313),(1306,3468379745755899019284),(1307,869298643609600157),(1309,8560302678878136598664),(1310,1013430327178879136),(1311,1585320400853246025),(1312,10478165015064549236756),(1313,9887797135016103903245),(1314,47522051017481406482645613344060481540),(1315,11363757328497979400217),(1316,1873620046371766342),(1317,17114652894),(1318,47189744013587044282383003896950980625),(1319,127008962560166),(1320,108202919607636519171989542),(1322,1013430327178879126),(1323,3137817),(1324,1720444885033402430),(1325,1720444885033214017),(1326,1585335794821406800),(1327,14020966716625669070893),(1328,115464222261428487545389103),(1329,76774611528019490816663605),(1330,37480722203628425615786028),(1331,37480722203628425615786033),(1332,2535563672762438451610998977085456),(1333,262470492148165809933201719312),(1334,210015244607582),(1335,1711436584052072507),(1336,13208337187768711176199),(1337,2535563673064374704558034179661849),(1338,108211847831768195333365839),(1339,1148541614534877319),(1340,13134568226422474448964),(1341,572024229194113084),(1342,519972560299795235629690440237428496515116),(1343,126034354081518715711144013),(1344,1071984270166909129),(1345,76775497453693314849685697),(1346,17614096554156082120668583234478899241),(1347,1441221708136063035),(1348,1261048030589820948),(1349,175930249584699),(1351,30527332525343723177058326),(1352,31433842382078812268691464),(1353,1148545463832068262),(1354,13023838211936405069853),(1355,1585320401322893335),(1356,32040297616812779986280454),(1357,24483625863555102978187268),(1358,123314344747337198137344066),(1359,17114603727),(1360,572025878327337020),(1361,123709958037705),(1362,1117014767875842180),(1363,269902968788186869195566759980),(1364,31434469665959508711882760),(1365,140203236565190),(1366,194065480204296),(1367,140203236335782),(1368,14905446628855839596585),(1369,15571148975),(1370,118761685852295),(1371,68725651284027),(1372,136904230830144),(1373,4686022485558174400572),(1374,89467521089827690019848200),(1375,1531274456948449348),(1376,2398355985746165415956),(1377,7859159740101682143365),(1378,1860056472475123774),(1379,4685968442362645954608),(1380,38386973864503724162424852),(1382,572017632325673008),(1383,1148539963723579554),(1384,31435023117832309941911560),(1385,1148544911525945506),(1386,15348159500319019548710),(1387,2072676),(1388,62870636594536924620898437),(1390,1144052852139499615),(1391,2398355975300804935697),(1392,4686035998008136097852),(1393,572025878663102524),(1394,122408425186410819356295234),(1395,38386973864499874327928857),(1396,123709958062285),(1397,1589840494832894014),(1398,31433842382079911780335624),(1399,1896029188494884872),(1400,1585335794821480533),(1401,1585335794821341201),(1402,1585335794821480477),(1403,106115355779234),(1404,574473094970082798742581878982),(1405,28412966764657727445843988),(1406,16644251712),(1407,1720444885033402462),(1408,1013427027637182621),(1409,17114316975),(1410,175926222905361),(1411,107599010100150317097787465),(1412,193520556695625),(1414,122406174444903459155230726),(1415,140204444491991),(1416,138555176222744),(1417,1148538315999994054),(1418,140203236335814),(1420,14020088513050138124341),(1421,122608969900183),(1422,1585320401457192977),(1423,12986944728738600427537),(1424,1035950524204638342),(1425,15827752322189144653844),(1426,126034243319974085320417305),(1427,1044961021390258340),(1428,1044961021591658672),(1431,8486475169636828758150),(1432,37782510954696409709248534),(1433,6493974569610265034833),(1434,1121527164670107745),(1435,193520556761168),(1436,130857722839121),(1437,465523892125557326400555437718122614956036),(1438,1062977070509400240),(1439,12544240884268099248148),(1440,563003285842878486),(1441,1531276106215890964),(1442,2213848007114865426452),(1444,1387141674538803220),(1445,140202632478935),(1446,123709958054089),(1447,972894630990553221),(1449,9150544413602230616196),(1450,11363577191111095369757),(1451,139104060186781),(1452,70126220946839223790018693),(1453,125907840344240),(1455,1607818055877165076),(1456,3210102802479491235860),(1457,118761685901462),(1458,36875853429412795251048468),(1459,1441187619047546897),(1460,1013431975909269661),(1462,12618036865013211799574),(1463,123709555343455),(1464,1148541614534877392),(1466,8781695141207319584934),(1467,572025877857476637),(1468,2695489),(1469,123709957972128),(1470,4685968444013859700798),(1471,62871706577752443885592712),(1472,7563957791726800871560),(1474,193520556802135),(1475,69521425955105635424600198),(1476,11141300287),(1477,1044961020786090148),(1478,89464347903048400192700433),(1479,12544240881519320178708),(1480,49183545467200383874201322732220628996),(1481,139653010940109),(1482,1441256895997812796),(1483,986374640124461203),(1484,1441220604597878837),(1485,586853704731496090487578239174),(1486,591805464962424588981524570308),(1487,1044947826982125741),(1489,58488567378209363114513462012817031212),(1490,15385147560759206117436),(1491,572025878327336989),(1492,3800466176181677662233),(1493,238048629997616),(1494,107598235323386772274618404),(1495,175930383802428),(1496,38386863116470442543939631),(1497,1261030437329993745),(1498,14093884498193632993367),(1499,1585320401322975249),(1500,127558852731015),(1501,999912380665405587),(1502,193520556818509),(1503,1116979029519540358),(1504,1148557006959034525),(1505,1261037035473543173),(1506,89464237222577361335427080),(1507,139654687866920),(1508,1288081174635429895),(1510,869299194304897169),(1511,122060287959187),(1512,11363649242107862130708),(1514,954848886466486293),(1517,1648378493358686257),(1518,262470492295739760873408970758),(1519,1540300897388216345),(1520,107598124516805045628854313),(1521,123709554892945),(1524,11363649245956354154516),(1525,1013428677374091409),(1526,34714633589413080599290772618992969846256446783492),(1527,1071986469257355409),(1528,1117002668414541833),(1529,1261055729318830105),(1530,58337681351883070110957725),(1531,15089914069593136472110),(1532,2150190453584401461496005454520324),(1533,4612122914324849532953),(1534,1139528367697231896),(1535,3991977687542609296293890848450006720660520964),(1536,2150098845719447346883892655210500),(1537,122113314174702019414540329),(1538,89464348029149190027550728),(1539,12130544221903226470881691335905116169),(1540,15089828501747556081668),(1543,14905541226988472623148),(1544,435579043897361968613270922097335309008913),(1545,631418941461512557183219908808),(1546,14647043593583743614985),(1547,10330568516986596392967),(1549,1265563178176503830),(1550,93091014645392451370721300),(1551,17114521807),(1552,30527775260712291088408584),(1553,17114579137),(1554,1139528367697362984),(1555,140203236532443),(1556,1783483730917580844),(1557,11363487112520941248532),(1558,123708548292761),(1559,119688268305299409180672066),(1560,792370484953813609180878397446),(1561,1540278906820042759),(1562,15089733919010300411908),(1563,940944446718610369150523506732),(1564,99135754523020228232028167),(1565,5608458752491461615640),(1566,10331293683941938372633),(1567,6896281736338326593711902633959430),(1569,17114341471),(1570,981897982156013608),(1571,14020088505352482988085),(1572,2150175607069564678944540112306220),(1573,14905446628856040955950),(1574,6198808639032118452264),(1575,8264952076524132671509),(1576,810733705034899477),(1579,1261055727976554521),(1580,2150158270771006118245676999983148),(1581,1148544363179597958),(1582,423386199433322521),(1583,106115691282594),(1584,15089819494548301324294),(1586,4686035992510108016665),(1587,4685765761685031927828),(1588,1116978479696093205),(1589,136354475008087),(1591,1117016417277452433),(1592,572004987136352281),(1593,11806479192864413949969),(1594,3468379732013882744852),(1596,123709957578897),(1598,15827761329388399509577),(1600,1148554259522642124),(1602,9150598490336890831049),(1603,983009019209995691254937231378),(1605,16710983744),(1606,436896998315434009),(1607,2535563671855448907461402672087084),(1608,1117012568047149199),(1609,1391626030229389320),(1610,1002763471934451529142858489922),(1611,15638257736),(1612,17114652865),(1613,169880385167380),(1614,1585320400316342301),(1615,3210003713942578470932),(1616,1720444885033271343),(1618,3210116307782694371353),(1619,1441221704109383721),(1620,11363649258601207734313),(1621,12618036868861837647879),(1622,136904633532480),(1624,3800452665380647936007),(1625,11275542568),(1628,109414158876807),(1629,30528992889953937791459348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755209,get4 s2755209 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755209 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b2196c32d0015 0xf442947ef8296 0x212e15484648fe3 0x2142436c5b90a89) (w 0x1cba44fc84108ca 0x31c43b948b3926e 0x230e3a987f90ff6 0x21ea46cc28f0ebd)) (q (w 0x20b2470c85518ca 0x100c643430f861e 0xfbe1f784e88807 0x27e09a809f0c4d) (w 0x20ba473c2ad0cc5 0x21545fe8841068e 0xd1c3fb48e9984a 0x143a476c7ff0ff2))) (q (q (w 0x2e8a287c1a11252 0x2a2c17b82410476 0x31f433948fb8946 0x1b8c23f88f2921f) (w 0x23ce33989390ce2 0x1dd63ba83470ef9 0x8248ac34710f1 0x44c38f46758cea)) (q (w 0x32ec2cc85f28e3f 0xfdc19186ce923f 0x19ec504874100de 0x28ac15482731252) (w 0x16841a684490fde 0x14a41a380ed1062 0x210a037c8d90342 0x168c431806f0b4a)))) (q (q (q (w 0x3b44858a0880df 0xaa465288d88647 0x214c421803d0d96 0x168c43181a100de) (w 0x1f1a037cab90b4a 0x1be3d1806f051a 0x23664e187750e91 0x2102476c8ed0ea5)) (q (w 0xd1c3ae430f861e 0x289a485c855105e 0x2dec005493f851e 0x4cc61d494d947a) (w 0x2566341862f05ee 0x1d64291831106d1 0x3b463343698ec2 0x38c4ac869b06d2))) (q (q (w 0x21144d5882c86d3 0x1a6c26f83cb06d2 0x25340bf80e312b2 0x14541e283371636) (w 0x23b4154893f088a 0x8408585a50b46 0xa2414785290506 0x1f7c09440e384f2)) (q (w 0x1c094c3f308b2 0xa3c0718369800a 0xf160c484e281c7 0x2c6c1e283f909bd) (w 0xf1629484450a2a 0x168c1e288d9061d 0xa0c01085b90b4a 0xa2413c80e30252))))) (q (q (q (q (w 0x38e0028007051e 0x1b8c3398b231175 0xad4079827104e6 0x52a094c48d0342) (w 0x319a071c0e30b42 0x1eec3e180ed0552 0xa3c144828d0e9e 0xa0c010810b0b4a)) (q (w 0x38e07185a10296 0x38c138c50d178d 0x20fc1a3876c878b 0xda441f469b90f6) (w 0x2144147876d068e 0xa0c01085a50a1a 0x38c1e2850d10f6 0xaa464f40e38b46))) (q (q (w 0x1db407682891016 0x14442b781a110c2 0x14340a5887b10a2 0x16942d185a104e2) (w 0xda6141802101c6 0xd5a1e2c69b0fa9 0x219a288c04f11ca 0x2cf446187950a96)) (q (w 0xde404080bf02fe 0x13341c284e9066a 0x175c1ab83f30a22 0xa34144828f0506) (w 0x1a2a040c5b9009e 0x19dc34e86c9068e 0x204092834d0d0a 0x144c0a5804f0ae6)))) (q (q (q (w 0x168c2d085b70a2a 0x841b480e30b4a 0xa3414785290506 0x273c474408184f2) (w 0x23b43dd40e38042 0x206040806e824b 0x1f243e08b251399 0x9e615480ed0f8a)) (q (w 0x842d1850d0789 0x175c47043578506 0x84144812506ae 0xa34071814b061e) (w 0x168c2d28283051e 0x158c5f7436980de 0x152c2a784b10e76 0x20342e582730646))) (q (q (w 0xda41a381a1106e 0x9e448583570bae 0x494076814b0552 0xa3c2d1830f01c6) (w 0x1bc14180210b4a 0x38e14682890a52 0x1c8458c854b12a5 0x16e4494860b0cf6)) (q (w 0x3b444f42798552 0x1d2a191c0210552 0x9e4191827308ca 0x3172191c0210552) (w 0x26f426f8357892e 0xfcc01083230ff2 0x52c2d185290b4a 0xc8e22c850d0b42)))))) (q (q (q (q (q (w 0xda61bc862d1381 0x25e4139830b0ce6 0x68407683fb0552 0x21ec42888611016) (w 0x52c286832304e2 0x38c1f985a108b2 0xa0c01085a50b46 0xa34144852900de)) (q (w 0x3b449083c481c7 0xefc4f942718552 0x6845d782d70cf2 0x9c43e18851108a) (w 0x10d409284970552 0x2c3c2d0814b11fe 0xa3c2d180e3088a 0xa0c01085a50102))) (q (q (w 0x38e146828900de 0x84154870f0e31 0x1d84291895b0622 0xb5c146874f0b46) (w 0x263414185a5051e 0x9c603785a10296 0x1d74274817f1165 0x9e413988ff18a2)) (q (w 0x9c446d875907e6 0x52c154850d0eda 0x256c4c681a10b42 0x168c071874f0ec2) (w 0x842d28081051e 0xa34294806f0506 0x23243918bb480df 0x2fec076880b0ff6)))) (q (q (q (w 0xaa443487268103 0x1d744c681a1176a 0x1db4147874f0ec2 0xa24147847f0102) (w 0x59458682728103 0x1a0c317860b0fd2 0xaa40d0872d12aa 0x21043fc87c3176a)) (q (w 0x2114424881110a2 0x1e64144808112b6 0xa3414180210b46 0x158c28685a10b4a) (w 0x206294806f166a 0x38e03782650fd9 0xaa423f8ae30789 0x14541a6812514c6))) (q (q (w 0xa3c14485b701c6 0xa3414180210b46 0x14a4037850d0b4a 0x38c28a406f8102) (w 0x2042948449069a 0x20f41a38b108103 0x21e43e9884f0102 0x168c2d285a100de)) (q (w 0x1be14682830042 0xc4429181a1123d 0x38e5fd86748103 0x4965cc89071141) (w 0x1582132c12711fd 0x2ac417a420f841e 0xa0e195800a84e3 0x1f0a191c7f11085))))) (q (q (q (q (w 0x1f4a195c7c10622 0x21521dfc7bb189a 0x5fc1f743c58db2 0x1e64224883c87df) (w 0x143657584d48963 0x114e25884531079 0x2df2258c8f51111 0x267a288c3cd0ad6)) (q (w 0x2fec4204529853a 0x4cc06d8c148adf 0x3b4313857a8b6f 0x19de60a81328b97) (w 0x1a6e0728c9311a5 0x7ca36cca050ca1 0xf0625f84310782 0x8b40f385611679))) (q (q (w 0xfcc57c89a7035e 0xf450e86ca835f 0xfec0898b6083cf 0x10c603787cb067a) (w 0x1d3c21880ed0f45 0x28f41f78c448863 0x311214ac445052a 0x13a427183e70972)) (q (w 0xf022b0c0d30886 0x1f4a391c06f088a 0xa6c2a585c70baa 0x22a45928411032a) (w 0x1cee076851d11ea 0x2dfa3a5c0ff1221 0x24d23cac17d04b6 0xa243e847ed887a)))) (q (q (q (w 0x1fee2958b748fe3 0x1f42420c4630729 0x1f42433c7cb00de 0x16cc010488988b2) (w 0x44c5b78a348b67 0x840768b0f0f8a 0x16941f985a70f86 0x5fc14a45a78e9e)) (q (w 0x23745128c44852b 0x307c5748c44913f 0xa3c3a748b3897e 0xa243dd8bfb1177) (w 0x1f4c2d287a30f86 0x100623984009187 0x10fa464cc1513dd 0x86444d443f893e))) (q (q (w 0x2e6417b859d04be 0x1a0413681fb08e6 0x18b44948603116e 0x226e15486270c4a) (w 0x180a302c2a90c09 0x226e313889b0906 0x234e1c384c31825 0x23662dd84731301)) (q (w 0x1c32470c8f513b1 0x267a1eac54d07aa 0x1c3615389770b2e 0x822d8c5b10041) (w 0x98c14842818502 0x235e46b80208523 0xb2a010c2b90041 0x98c62742b984c6))))))) (q (q (q (q (q (q (w 0x23a61318c508597 0x281a401c2631005 0x98c27b48ff84c6 0x6b613181ac89ef) (w 0x98e18c89411149 0x6c206859d1391 0x1bc423440d803a 0x66c13948a5909a)) (q (w 0xaf607482bc920f 0x242e452803d10ad 0x13a248fc1810efd 0x34c2218a3d190a) (w 0x24fe544883a81a7 0x2d4a473c29f11cd 0x12ec63c4941969e 0x254e21e88b4929b))) (q (q (w 0x19f445b86290805 0xaac60744038cf2 0x196c350840305e6 0x100e24284750942) (w 0x5942fb80d91189 0x20741688c0f0cbe 0x193c17982ab194e 0x3662508403064e)) (q (w 0x2a8a201c9cf1125 0x16944034475897e 0x6c42878ad4890b 0xb743e8827b0a3e) (w 0x21dc44084eb050a 0x16941f385af056a 0x3440098a310b66 0x110c265834d066e)))) (q (q (q (w 0x16942d5889305c2 0x3462d287ed0efe 0x2ad44128b4f0efd 0x2252265c2890886) (w 0x2316144881d9462 0x2af24aac00d1441 0x143c005865105ba 0x12e421780630342)) (q (w 0x137c3a187d10a36 0xfcc3a682851476 0x23142eb8107069a 0x1da42d788770f5e) (w 0x132c2d982b50202 0xc9420b802912aa 0xa242218ab5104a 0xa41f983728053))) (q (q (w 0xa242218ab5104a 0x4c06883088053 0x248444a40298052 0x169406b871501a3) (w 0x16ac17084850fda 0x2f3c1848497097e 0xa422180130b66 0xe9c2a58544850b)) (q (w 0x224c41285b9005a 0x16942d98475112a 0x16ac18f82e1090a 0xa42218ab507ce) (w 0x12e44724029850a 0xa408384430016 0xb62d288248053 0xa142218ab50052))))) (q (q (q (q (w 0xa1626185e48053 0x2e4216ec03d0d95 0x23d443943098cb2 0x237c542431f9252) (w 0x1a4c36982f50766 0x25ec3c343258cf6 0x4a6188812886e7 0x1814154868d1749)) (q (w 0x121c30143b388fe 0x255c09a43e7856a 0x139c05f858e88eb 0x132e0b5812c890b) (w 0x2172027c04f1971 0x59435745458946 0x12844824045808a 0x9ba2c7c8cb116e))) (q (q (w 0x1f42137c1cd17f2 0x2ea2f2c7c71186 0x1242053c0a7079e 0x4ca05dc4af096e) (w 0x16943e844918592 0x1b2e2d187d08d1b 0xd622bdc0ed0af5 0xd662228a290e3a)) (q (w 0x1c5618683d306c9 0x1c7625784b70701 0xd623c3ca1705b9 0x25f21acc06f070e) (w 0x1e8c153831f0cf6 0x1eec34687c301ce 0x1eec16b88bb0512 0x10c43e140e78512)))) (q (q (q (w 0x32cc3e887c50d1a 0x23e410344318f82 0x15f2439c62f040f 0x230a1c8c4110722) (w 0xaa4420457d8b42 0x5ec2b04841875a 0x2e9427a88688ac3 0x22e423f82a9188e)) (q (w 0x22ee2be87d089eb 0x1c722b0c5610f8e 0x2dbc490471d91ce 0x1f443d180ed0552) (w 0x15843a7868d0f86 0xfcc22187f10f76 0x4ec3e988bb0f8e 0x110c1f98b710faa))) (q (q (w 0x98a09dc8bb0f8e 0x1474433426381ea 0x15863e086cb0f92 0x111409d8359113d) (w 0x172a3f8c8bb0f8e 0xcac3e087c30e76 0x1e8c36587c90d1a 0x1ccc3f8817b0e9e)) (q (w 0x4ec45d87c7052a 0x2dc17b413b8fa2 0x4ee09d8866816f 0x6ba14ac5c70821) (w 0x311403785370712 0x6bc25d84de8b8f 0x171a25dc3f3070a 0x13322e3c6cb0d1a)))))) (q (q (q (q (q (w 0xe0c61684df0b4e 0xfcc29b84bb0b8e 0x1bc61286cb1112 0x12ee09d868d0fa2) (w 0x179425d813b0861 0x4ee346813b184a 0x1a343e180f30f45 0x1d3a218c13b0ede)) (q (w 0x1f442188cb313c2 0x1f0c16e848d07f6 0x12ee09d876f0d1a 0x4ec3b782a7125d) (w 0x22340798a0e8b8f 0x16543ec8b548bcb 0x27ec49c840f0b3a 0x22cc07387d4881f))) (q (q (w 0xd64222813b0ede 0xbda073c4bb0f8a 0x1a040ca84fb14ce 0x18b4454893d0d2e) (w 0xa6c31386250c56 0x27e275809f026a 0xfe426f85c70f45 0x1eec3de809f13a2)) (q (w 0x1f2419587c10512 0x122c23c85610d96 0x12343e988b30faa 0x1dbc34687c301ce) (w 0x1f141ac84450276 0x1d3c03787cb0976 0x1a343e185e5051e 0x299204fc13b0ede)))) (q (q (q (w 0x6545d6820311be 0x23d41e986e30da6 0x10c459f89330d6a 0x230c24085c309e2) (w 0xcac2b0809f0f8e 0x1a343e187bd0f82 0x1f2c275813b0ede 0x27e36587c900de)) (q (w 0x1f1c224828f0b4d 0x12ec3e2809f0afa 0xa3c468874e81cf 0x9cc4fa84f314e2) (w 0x1f5413c85b914c2 0xc2c51d805301ce 0x19ec31386eb0e4e 0x1e8c24686df081e))) (q (q (w 0x1f1c21887d3077e 0x11242be85370b42 0x1f2c3dd84eb013e 0x1ef43e6806f0512) (w 0x1a343e186cb0f92 0x12ec3e2813b0ede 0x12e4398409f8fa2 0x2f54474875a81cf)) (q (w 0x148c0e1809e8277 0x17f43f441c38a36 0x14ac540432b9786 0x9fe13f809e877f) (w 0x10c65d18b091891 0x65223cc0671285 0x1cd43c041958a3a 0xcb4593444f889e))))) (q (q (q (q (w 0xaa44b6432d8016 0x1744e2448b87f6 0xba40dc44bb81d2 0x197423e89311422) (w 0xb4412081d1039e 0x20ac13080cd07fe 0xcac17982f70fd2 0x271403480570976)) (q (w 0x23e449c866b127a 0x18b409789290cf6 0x27a02bc2730ce6 0x3b45a240cd851a) (w 0x73e145809e8373 0x16c021c04306d5 0xa2e079840e83a3 0x2092174c1830325))) (q (q (w 0x210a08ec11d0242 0x256c42641218946 0x6843118bc4881f 0xad424385d089e3) (w 0x14456989ac89e7 0x15862938aab0ae2 0x15f62f389270741 0xbdc16882410cc5)) (q (w 0x169e6538bf705e6 0xf22109c2550425 0x169419943c98ae6 0x12fc2bf45738b46) (w 0x168429b894509be 0x7bc19a83830f5e 0xa41838419032e 0x20920cbc3f30886)))) (q (q (q (w 0x65e0cb85c78b46 0x65e0cb85731049 0x1eba2b9c2891049 0x1eba2e8c3070b4a) (w 0xdda2f2c3070b46 0xd6c274825d017e 0xe8c144828d0b22 0xfcc22c85370706)) (q (w 0x1bc2f28333066a 0x7a40cb85d10f5e 0x1e8a05fc30703de 0x1b3c2d086a317f6) (w 0xa243c78469017e 0x2fe412869d060e 0x2fa0cbc46311b1 0xb8c5e640bf8ba2))) (q (q (w 0x1a8c2d0882483d3 0x976147882483df 0x912146c53b013d 0x12fc35343078622) (w 0xcd650f82dc8667 0xa0a0a6c1f50299 0xfc43ca41f58206 0xb961728b028507)) (q (w 0x53a231caf105b9 0x14fc2a8414f8a46 0x14ee31d82dc88d3 0x238a2a8c0290c95) (w 0x14fc55345d18a82 0x3e622580f88a7f 0x29a20c7c49f031d 0x10416e45e588fe)))))))) (q (q (q (q (q (q (q (w 0x12161fc84848083 0xa2a206c0eb0819 0x94c04f428b856a 0x14d629a809e84a7) (w 0x27a296c52d013d 0x93404f425984b2 0x1fe03f809e849b 0x27a03ac075013d)) (q (w 0x6f404f41bb8376 0x7060e0809e837b 0x27a0d4c1a9013d 0x6fc04f407b80f6) (w 0x27e0ee809e837f 0x20a0e4c1cb0391 0x72c14840838396 0x776154889a8397))) (q (q (w 0x3002148c4731041 0x9e4352462380b6 0x1a7c5fd86cf161e 0x1b240f782890a6e) (w 0x18ee412868b04ba 0x9cc15485730d3d 0x7bc0d083470c76 0x15ce12e86c901da)) (q (w 0x15ce2b985c70d09 0xc440ca82951649 0x65645488f501da 0xa5641285730199) (w 0xa5614a85a50d39 0x2f144bd803f17d9 0x1a40d089f9029e 0x15ce47c8b08807f)))) (q (q (q (w 0x76c0eb81fd0495 0x92e14a882483fb 0x2e741b88b210909 0x5c1f9845906f2) (w 0x1a7c5fd80cf0d9e 0x147c34582890a6e 0x168c34283470342 0x209403780cd0d56)) (q (w 0x92c016869d01da 0x97436480bf03de 0x5c3d18824802f 0xb60bf88cc802f) (w 0x2fe0e0852d013d 0x29020eac59d03a9 0x240a0f7c77f18d2 0x7400c82690b3a))) (q (q (w 0x322c44340198036 0xa242d088088037 0x8ae037822a803b 0x92e129824d03ed) (w 0x1c2414d893b1125 0x21ac454870f09ea 0x3162126c5230622 0x148c18883251612)) (q (w 0x265212ec8870da6 0x9a629184ef0c46 0xa74152847104b9 0xa74152825c852b) (w 0x1b8c2a9870884bb 0xa5412e8abf0d6a 0xa9415485230622 0x97604085030df2))))) (q (q (q (q (w 0x9741bd83d30071 0x148c188818d0d1e 0x194413488170d26 0x221c070829d054a) (w 0x9a40e8808101ea 0x148c1888887053a 0x194404080f501c2 0x10c0eb41d18d26)) (q (w 0x10e349865100b6 0x15b43d8890f04d5 0x2ac41e983ab04be 0xc445e2836f06d6) (w 0x17f40c685230342 0x75e04080e101ea 0x1c2418e837b0aa5 0x19c447986e30b82))) (q (q (w 0xc440f0825f04d6 0x30c20f0c5230342 0x17d4323867b0676 0x78413485fd1562) (w 0x140c37c818d0d1e 0xc440d085230086 0x38407a865103a2 0x4ac3aa88870102)) (q (w 0x19c407b89b283c3 0xe429786e30d6a 0x1a3c1b081e10f62 0x10c0eb8081031a) (w 0x74418881a10a46 0x1d5444386510d26 0x2f8413540398256 0x1ae435a860b0dc6)))) (q (q (q (w 0xf342b687b10812 0x63401c83650e2a 0x1d5434981d10086 0x68418888870256) (w 0x93404080f50a46 0x115c426844d0073 0x160c223886b0256 0x20ec22684328087)) (q (w 0xe1c1c184190f5e 0x63623f8c4681ef 0x74644982a901a1 0x18c2073c4bd01cd) (w 0x20ac4478111021a 0x25bc2d5884d04c6 0x191430588f511f2 0x1c9c39586830c5e))) (q (q (w 0xb5c41188870e5a 0xa9414e85491126 0x5a0ebc9010bbe 0x2e00a80110016) (w 0x17aa008c4450f41 0x225424b856305be 0x44c4c286191436 0x5645b833d0f5e)) (q (w 0x78606480470189 0x71c0fb8149002d 0x18436641c5838a 0x632480c10002) (w 0x1865a782251625 0x218a06ac14901a9 0x14cc4b341498b46 0x2d7c2e042258642)))))) (q (q (q (q (q (w 0x23bc619424d8342 0x97619e8521036e 0x21aa131c2a11691 0x324c1394295851e) (w 0x9845fc871685bf 0x153c23b85c516ca 0x1b8c49c84f90816 0x19ac3388673127a)) (q (w 0x117c13983170632 0xfec275851f0342 0x183c60b431d85ba 0x134a192c115068a) (w 0x6c44ed434587a2 0x14b40de88f686df 0xdee14683d8837b 0x16421c3c00d0ff1))) (q (q (w 0xf6629a855904a6 0x102625f8a77170d 0x1daa219c5270ead 0x2dea22fc84f122a) (w 0x6045fa44858302 0xf8e1f1800a897b 0x2a2e2ca250015 0x1bc42e245c791ba)) (q (w 0x13a22e2c43b11ba 0xcdc1cc45eb8886 0x13461e684d08733 0x2a235c49d08d5) (w 0x3c00b449d95d2 0x1982004c0130012 0x15743c8400f960a 0x307c00585d50986)))) (q (q (q (w 0x1dac009cbc1058e 0x1b4582865e858f 0x103449281110592 0x3b40fd87e70f3e) (w 0x17d625f8b4c881b 0x2a14ac2950ebd 0x12fc525460f87da 0xa1417c800a8c33)) (q (w 0x8c40e442858ae2 0x140c38d42f984f6 0x28fc584865a8a07 0x140c614462391be) (w 0xe6c234450385a6 0x22e461b8ba48737 0x18bc50c463188fe 0x191e0db85028c77))) (q (q (w 0x84e2ac80970425 0x12fc54f815f0939 0xb3c311866082bf 0x2e94537839a893b) (w 0xaa445c847f031a 0xe6e15085bc831b 0x10c22dec5590fc9 0x10cc0054431859e)) (q (w 0x1a82324c571184e 0x42c16484390732 0x192e0328c068733 0x18449189350691) (w 0x1976004843d169e 0xa41e0c6190781 0x5e45c046638876 0x1a2e1548a0a8d0b))))) (q (q (q (q (w 0x2ca2346c1c11525 0x32c0a3468f8a6a 0x2f32065c17702ea 0x2e244ea41778586) (w 0xf4c2d383808d3b 0x106c48e45a78936 0x73c3b4441b9422 0x97c294469f819a)) (q (w 0x1a0431482068a53 0x7ec24e42078cfa 0x24a416980ed040e 0x127631786db0c4e) (w 0x1bb409a8361042d 0x1cb4394891d0c5e 0x2df456385e1079a 0x14a422e82a51422))) (q (q (w 0x23d4206888e842f 0x1b4c341862f0c16 0x3b426c889d0db6 0x9601285e286c3) (w 0x7ee341860b03f5 0x1552206c4a50a21 0x21dc18581990a6a 0x3b4592881304e6)) (q (w 0xbcc33d85119252 0x1b6c1248baa8aab 0x19a444e84d900ca 0x24740f28ae5079a) (w 0x14a42aa82a51896 0x3b4411888705ae 0x1cb4439872a8bc7 0x81c17a8bdb0bc2)))) (q (q (q (w 0xb5407684a9042e 0x1c1400988950bc6 0x33444388230cb6 0x1034004847108fa) (w 0x4c44a85e305aa 0x11c423e80cd1076 0x191406542178012 0x106c563872d0436)) (q (w 0x12a4065c1df0ace 0x15945be41df8c6a 0x1a7a10dc4a5079a 0x6940124217842e) (w 0x96494881304e6 0x1bcc396859314e9 0x4c2df41a58db6 0x164e00480cd081b))) (q (q (w 0x24745fb80250e31 0x14a423e84710f62 0xf441248acc804b 0x7943348361075e) (w 0x94252845d054a 0x4c44a8823110e 0x3b42c9852906ba 0x2406682170d3e)) (q (w 0x7042b187fa83cb 0x32c0f18881159a 0x1ec431a84a906c2 0x221c23e847102aa) (w 0xd7400988951046 0x2434f80ed0a52 0x17840eb8ad68197 0x32e06584a50ad6))))))) (q (q (q (q (q (q (w 0x85c34f859303ca 0x240668013112a 0x232c453887e83cb 0x178c34f421791ea) (w 0x4c44a847d08e2 0xd8c4da42498012 0x8744518b7d0e5a 0x3b4254820712de)) (q (w 0xb5441188870d3e 0x7941248013112a 0xa9433342078012 0x2df422e8ac707a2) (w 0x14a401284a50aca 0xd86004840c8493 0x149422e8bf70de9 0xd840128249094a))) (q (q (w 0x22540f28823110e 0x81c34f80ed0026 0xb5406540258012 0x4c34f8895004a) (w 0x33400482071076 0x1d440c540259236 0x2252065c0050162 0x120448c41e59202)) (q (w 0x9606680250efe 0x32c117823304f5 0x9641f880750186 0x1c04d88c10316) (w 0x27437f868080eb 0x2416682e71732 0x2a2c582891c8137 0x1b6c4ba86830676)))) (q (q (q (w 0xfc426c874317e2 0x7dc0fc809d0796 0x6ec0df801701aa 0x147403a809b04f6) (w 0x16bc20a841310ee 0x208c44384cf05d6 0x1e2c24b883b0256 0x2421584c50986)) (q (w 0x2b0203ac8811126 0x1a841cc809b8b6e 0x18a447c81a71612 0x19f434088a90d2a) (w 0x120c1548b990cf6 0x13ac28e834f08e6 0x208c44385af10ee 0x1a7c03a883b1102))) (q (q (w 0x11fc42684870efe 0x94449848308e6 0x43446482c880eb 0x23e458486a10136) (w 0x2e6433e86810c52 0x13c597409b8552 0x13140fa8a2d086e 0x15dc2f740cb91a6)) (q (w 0xb340658aa503ea 0x20ec03a809b11a6 0x11cc2418823110e 0x225434f884d0efe) (w 0x94449847f090e 0x2504488873080eb 0x10f402488b500c2 0x70428940618012))))) (q (q (q (q (w 0x18403a85710a5a 0x1dfc23f884d112a 0x15240128893090e 0x10da012c0251126) (w 0x177c44a865d145a 0x3340124075887a 0x1ec40ef891c804b 0xb5c152829d0436)) (q (w 0x32e23e84710bbe 0x18bc1608bc31225 0x247436d83cd094e 0x26c16782d30862) (w 0xbac09581ca81ab 0x69e0cd838a8317 0x48c4d481f10279 0x5e415482f3059a))) (q (q (w 0x194450487430377 0x21dc291870f0cf6 0x3fc20b85af0616 0x20ec0c5876908ae) (w 0x1d20c5c2a90832 0x1dfc0c5843d169e 0x14ba03ac2a9109a 0x3520c5c1a116be)) (q (w 0x20b42908069034e 0x169445288491022 0x121c241847300ea 0x216a0d3c02508fe) (w 0x6fe18583a30c1a 0x10bc13d85790391 0x2741b882e703da 0x130c00583e9037e)))) (q (q (q (w 0x27fc45a8ab51696 0xd7403782a90a3e 0x21120efc0090892 0x21440ef81ed8b46) (w 0x16942e1844f0a92 0x69c2d288a508fe 0x9423f848700ea 0x69c2d2840e834f)) (q (w 0x9423f848700ea 0x69e2d7887680eb 0x18bc19541df8a46 0x16ac44941f18d06) (w 0x2b5a0fcc07503eb 0x4a103c83b068e 0xdd44d8422f8012 0x75c45389d51262))) (q (q (w 0x2b5c16b80ed0342 0xb5c56f874307ee 0x2254295834d01da 0x12a44408207045e) (w 0x12043bf822f112a 0x1d444981f9109a 0x18ec32f41d7804a 0x2b34451823b0e5a)) (q (w 0x177c152829d1422 0x221c012822f112a 0x11c403a88931046 0x2134240877f08fa) (w 0x21320ebc1d703f2 0xe20fcc07503ea 0x20ec01cc4cf0832 0x943c6889315ae)))))) (q (q (q (q (q (w 0x7e40eb876900ea 0x4c44a42339102 0x208c44380cb0493 0x12043bf80751126) (w 0x32e004823303f2 0x3f408e80f9086d 0x284456682470e86 0x177c14d82a5053a)) (q (w 0x8bc00488951046 0x1064065883b089a 0x1da403a8893004a 0x1dfc23e847103ae) (w 0x32e11981f90902 0x1bc03a85a11105 0x69448e40fd8196 0x1a1c13781b50c16))) (q (q (w 0x147c0d081a31522 0x1c9c2f0411d9422 0xdfc1768ae5140a 0x284408e823b1562) (w 0x68402b82a5053a 0x168442740578a3e 0x1d406585a5023b 0x6962d2875a8347)) (q (w 0x1a04311849d04e1 0x1f9c31786db0c5a 0x21e20ebc6271252 0x17ca0fcc5a10b46) (w 0x147c0d089930b3a 0x14c50286b68467 0xc2c1d383790a96 0x130c00580990466)))) (q (q (q (w 0x14dc1fb8b4b116a 0x20f422988970e8a 0x1dac22f8057019e 0x1684413888b09ee) (w 0x7e427681a10a3e 0xa3c23e8471080a 0x7e42d0844e83f3 0x32c07e81a3080a)) (q (w 0xd62012c02500ea 0x19fc4b74075865e 0x18c0ed88510caa 0xfbc39e824716e2) (w 0x147c03a800b07da 0x111400888450342 0x2294421875b0b46 0x1d430740cb8b4a))) (q (q (w 0x210c07ec011042a 0x32c06641a38b4a 0x2822065c0250346 0xde20d1c57b13ca) (w 0xfdc1b441f99382 0x20c43a086730a6e 0x93406782730616 0x5240d0851f0316)) (q (w 0x1bc43287ef0552 0x52210ac75f0596 0x8542248831068e 0x32c2d080cd0ebe) (w 0x29ea10ac28f004a 0x93624b82a90b72 0x147c0d080ed019d 0x221443d87470eda))))) (q (q (q (q (w 0xfbc5b884df049a 0x4403a800b07da 0x1fbc222806f0b46 0x85406580250b42) (w 0x32e066821501fa 0x214207ec5a10fdd 0x2dc426f88cb12fe 0x2c60e83ed0cd6)) (q (w 0x168c0088075108a 0x1d6c5ea80cd088a 0x169407e88430eee 0x1dec24680fc842b) (w 0x14dc13c8be8849b 0xaa42d187750efa 0x12343a48783091a 0x93458788e901fa))) (q (q (w 0x32c0128215019a 0xe7405d40cb851e 0x221c16b886d1576 0x224c2dc82a91046) (w 0x9442681550b56 0x292c20440bb8196 0xf0444a40fd8f4a 0x213421d80290176)) (q (w 0x2ee01280cb10d6 0x19ea0aac6631129 0xe9c177830b0f56 0x13a43a18161048e) (w 0x156c1f683ef0536 0x1e8439882d71256 0x124a0b0c769052e 0x110c1034215868e)))) (q (q (q (w 0x172a0b0c76902c2 0x146c43b883b060e 0x92c3c4868f06f6 0xfb41f782bb0e86) (w 0x1e84398892b0ab6 0x2e02125c009052e 0x5fc12c80e71382 0x3b42bd874318f2)) (q (w 0xd4c1e4424d8ed2 0x7dc237800b015e 0x15740de81c318f2 0x24ac2ea888101ce) (w 0x1444122829b0a3a 0x21dc188824d0c4e 0x92c221883b0b52 0x2be004876902c2))) (q (q (w 0x58617a89e5127d 0x2ec01280af10d5 0xefc41d40af8196 0x284429f8881164a) (w 0x296413985630406 0x19e433d88cb1252 0x21b45d78529096e 0x3b441180d105ae)) (q (w 0x11dc15485d70ed2 0x2bc44980bb0912 0xb3451740af8196 0x16a444982a905de) (w 0x1a041a3824710ee 0x31e43a1857b0c5a 0x6f62fa883b097e 0x66418585351715))))))))) (q (q (q (q (q (q (q (q (w 0x6544e287ab10ee 0x4c3ee88930552 0x189c0de86191102 0x20ec3a18bf10af6) (w 0x1da407685f518f2 0x2bc44a8009097e 0x32c012886b0176 0x138c1f680e6815f)) (q (w 0x111c0bd80bb89d2 0x9443580af032b 0x12fc06840af8196 0x1da407282a7092e) (w 0x124c44940d18efe 0x213441d848d068e 0x94435843b0886 0x32c057877f0ed2))) (q (q (w 0xa5c3d0800a837b 0x42c57741c395d2 0xa9c5d784350cfa 0x21ac068876901ca) (w 0x32c057877f004a 0x80c07e88948407 0x2134014883b00d2 0x6f40e18893091a)) (q (w 0x2bc06887690efe 0x3f6065802510d6 0x12dc4cf8c350701 0x17c02c81d105ae) (w 0x198c41d88950406 0x11ec247884d0052 0x221c0e18893091a 0x1da407282a71046)))) (q (q (q (w 0x21ac05780d10efe 0x180202cc0cb004a 0x34615388930a22 0x225451782cd0aa9) (w 0x20ec246889301a2 0x16421d8443109a 0x1dfc3b482a701fa 0x32c012886b015e)) (q (w 0x24340d0849280b3 0x73c0798743048e 0x2ec0c182d71236 0x2ee223877f054e) (w 0x32c4358059015e 0xee401740d1804a 0x232c0ba8bc90bc2 0x3bc0ab86790c82))) (q (q (w 0xb5c22e897d01be 0x4ac1538887092e 0x344449848f00b2 0x13f406580af0efe) (w 0x224c246884d00b2 0x32c057877f01a2 0x3463cd8894815f 0x21ac02c8447015e)) (q (w 0x1fe2012c0250196 0x9402cc2890b4a 0x1ff423f8808815f 0x942d080af0512) (w 0x22a445c803e815f 0x3a406d86590c16 0x227416086db0da6 0x241a01fc3d7163a))))) (q (q (q (q (w 0xd043f140cb8566 0x28440340fd8676 0x1cc20bac02502af 0x2acc2a381f7029a) (w 0x1c2c27c851b1102 0x1d0c5d986271152 0x20441d8c5f02ee 0x152c43b80a10342)) (q (w 0x5445ab8797122e 0x1dfc161876901da 0x21ac2d5884d0902 0x2401280af100e) (w 0xf3447585da837b 0x1d0c5f889868387 0x5f456c41d19076 0xcdc1e183bb03a2))) (q (q (w 0x10f45a74005800a 0x148c01f42039076 0x96c599403f80c6 0x14840e8897502fa) (w 0x1341aa804b1102 0x12e19b883b00d2 0x144ba85751671 0x28dc1ae8439066e)) (q (w 0x25ec0fe40058012 0x24a445488b90caa 0x42c4f686270c56 0x23041c2820f000a) (w 0x5f412d8ac3012a 0x1a4291803f0e86 0x208c4438025100e 0x40c00388770342)))) (q (q (q (w 0x121c3bf847f109a 0x11fc42682031126 0x1644984870efe 0x2e5c1418c91018d) (w 0x5f412d83cb01f6 0x7444ba80170106 0xcdc02580690a46 0x28b418d84391076)) (q (w 0x201c2d78877000a 0x2134243877f004a 0x1da40ba84a908fe 0x2bc0de889310d6) (w 0x98c065841a800b 0x189c31289291196 0x70c1c086af026a 0x58a025c0690b72))) (q (q (w 0x2b0c04a82b702a6 0x1e081800702fa 0x1c3a1803f0405 0x1a72026c823110e) (w 0x40e4d8813514ae 0x2e441c085730cad 0x40c07480db0d5e 0xcc0258881038e)) (q (w 0x1a40d08823110e 0xf1c1de404b8a46 0x20c07d8b970992 0x5f412d804b002e) (w 0x221c1ae803f0e86 0x1da451685d71046 0x2e5c1a4403f90d6 0x2ad44a089230097)))))) (q (q (q (q (q (w 0xfc41d843d086e 0x16bc43b804d145a 0x9440380051726 0x121c3bf84730906) (w 0x12a42eb847f109a 0x1da40de889302ea 0x1600480af10d6 0x213201fc0af02e9)) (q (w 0xc22026c47f0b5e 0x25d436d811101fa 0x3a403484d90582 0x21dc0d0889d01b6) (w 0x120c4118887009a 0x18441d806908e6 0x121c3bf847f109a 0x3140238082809b))) (q (q (w 0x96c00382830132 0xf2c1eb874302fa 0x308c24b878b009a 0x18441d8025100e) (w 0x121c3bf8769007e 0x11fc4268005112a 0x2bc43581bd1126 0xa1456983a0800f)) (q (w 0x146c29088810ae2 0xfc030883b000e 0x21343bf8005112a 0x6f4449847f090e) (w 0x94057886b100e 0xc4c31040058012 0x13a4246891e800f 0xa422183f3109a)))) (q (q (q (w 0x2a0a01fc00d1126 0x21dc29e81a10b12 0x22040f985af09ba 0x1dfc00688930ed2) (w 0x10ec3d0879b0b8a 0x22c18a8026808f 0x4b408681111722 0x291c31386510ce2)) (q (w 0x77c43b81a10a1e 0x1d0c02385010b5e 0xad4426843b0e9a 0x208c3bf848d01ca) (w 0x5d4034800d1126 0x94403803f1076 0x8a2013c769000a 0x2bb2023ca1105b6))) (q (q (w 0x24740da823d0592 0x1c1b6833b185e 0x24a434b80cb04c6 0x1d0c49f86270c56) (w 0x221c5b48c790796 0x1da407680691046 0x1714426848908ee 0x3444980270302)) (q (w 0xfc41d81750a42 0x1e0028025100e 0x32c1318a1115fd 0x189c31289291196) (w 0x11dc0768823127e 0x125c25f88950912 0x344498881000e 0x9c0c085c5109a))))) (q (q (q (q (w 0x201c01f876902ea 0x6aa003c005004a 0x2eec1b380170616 0x156413b8439066e) (w 0x1a5c57b81f7097a 0x2ee4559862b029a 0x2da439883cb127e 0x149c0768069090a)) (q (w 0x21341a388770d66 0x20ec3b481810b8a 0xcb40e2404d8012 0x19540e981990532) (w 0x317c0d8893f0c56 0x8e412a8af7149e 0x15d42c88429146e 0xfb4219855709d2))) (q (q (w 0x149c02684b901ce 0xd1c43b80070d66 0x6042e2884d01da 0x20ec0ba8069004e) (w 0x944038769007e 0x1d6a003c009000a 0x12343fc4027933a 0x1a01fc5a50ee6)) (q (w 0x1b640ed404d8512 0xe842c382390a96 0x10bc5cd40838342 0x8d4116827b167a) (w 0x20e041857f0462 0x1fe447680ed0a6e 0x33428f80630b4a 0x52c01f83ef0e6e)))) (q (q (q (w 0x1d4c40087ff0b42 0x2c1f684df009a 0x2c3c2d1801100ea 0x14003806f088a) (w 0x201c1438005804a 0x11b43984007804a 0x1a008cb63086a 0x274a002c005051e)) (q (w 0x20ec3a18bf107ae 0xa84159865e800f 0x2e4c5a78aa4804b 0x13616b87be807f) (w 0x1d631383e703e9 0x135464e84d11539 0x7ec48982f2815f 0x17fc05786db0d06))) (q (q (w 0x4d401a805f021a 0x221c0028075025e 0x201c07282a71046 0x225424b834e815f) (w 0x1448084d50aaa 0x2fec44982a712d6 0x201c3bf80af109a 0x20ec43587690142)) (q (w 0x135442084da815f 0x18bc45c86810db6 0x192a062c6270c5a 0x4bc09a821d021a) (w 0x1b6c341862f05ea 0x12a434c82a50a1a 0x208c00285df05ae 0x124432f40fd9076))))))) (q (q (q (q (q (q (w 0x18bc4b7821d0c96 0xa7428686db0d06 0xb5c2548699054a 0x3f407480db0bbe) (w 0x201c4118887000a 0x2e6207ec83b10d6 0x4bc33d86d3152e 0x208c06282a90c06)) (q (w 0x5bc33b4103800a 0x1344148809b0d42 0x26e06284d5136e 0xb4c32589130265) (w 0x22e45cc82f714be 0x26c36d86d30d06 0x31408180e901b6 0x225400988930552))) (q (q (w 0x208c443800501fa 0x2441d886b100e 0x4e3b480a1015e 0x14c18d89690f15) (w 0x1d409781350216 0x201c21e8901112a 0x7ec38d40af81ca 0x86401a80190c16)) (q (w 0xbdc44781350d72 0x189c1d6839105e6 0xc7c26a84db0cf6 0x14057884d12d6) (w 0x201c1538823110e 0xd6146801981ca 0x10dc07d87ed0095 0x2d3c55a8a2d002e)))) (q (q (q (w 0x2401a877f087a 0x8bc02688948097 0x3b4026cbfb1126 0x201c002804b109a) (w 0x1da400980350efe 0x2f42009c0a110d6 0xd649488f5137e 0x20ec03480750269)) (q (w 0x1da4072886b0026 0x5b41a286a08097 0x18c045812d0592 0x14c28d81fc80eb) (w 0xfdc12d80c30b22 0xb9405880750e86 0x2244118887100e 0x24402e84ca80eb))) (q (q (w 0x31cc4488ab10c2e 0x152c2dd80750e1a 0xa8c27985cd073e 0x1b8c390815902ba) (w 0x182c31e89530092 0x194436988950ce2 0x291c4fd867b0c4e 0x224c15a83e700d6)) (q (w 0x16bc43b81a10b56 0x143bf80e50096 0x4c4358769110e 0x24740a7853e8093) (w 0x32c13185c9136e 0x24a445c86550db6 0x1294313862b0c5e 0x1a404981350936))))) (q (q (q (q (w 0xafc0f4404b8b72 0x12c24b8895159e 0x16ac44980070126 0x208c44380051076) (w 0x124009886b0ed2 0x16b400b40078012 0xfc0088b4f1282 0x28b2008c43d156a)) (q (w 0x10f40308011169e 0x12440380070023 0x4d406281f4800f 0x208c002883b00d2) (w 0x12e2a481f4807f 0xfc02ec061112a 0x4c4358769000e 0x328401240078092))) (q (q (w 0x18bc46589ed0592 0x1a6457186db0da2 0x21a201fc0e90952 0x29401286610336) (w 0xb242fe8243017a 0x22e44f6839b0222 0x1b6c369862f0c3e 0x36c07483d709b6)) (q (w 0xb9451b402580d2 0xb8c0128743179a 0x16ac449803f112a 0x208c44380051076) (w 0x1a62012c009100e 0x44012403f955a 0x1a0c2d3401190d6 0x260c4c08721079a)))) (q (q (q (w 0x9615485b90b3e 0xfc36d811103e1 0x2a2c601403f8d32 0x44434185fd00d7) (w 0xaa404d89ed0db6 0x20ec2d58893018a 0x1744118887000a 0x1c07480db0022)) (q (w 0x4c43587690092 0x174c1038892800f 0x18bc15886ba8023 0x1b6c4b582d905b6) (w 0x126254869915ce 0xd43698c4309a9 0x12444a85a910ee 0x208c4438005100e))) (q (q (w 0x21ac2e9889301da 0x1c42680130ed2 0xf7c4968c1c8093 0xc7c299862710ee) (w 0xbac1538a950032 0x221c00280110092 0x2134076886b0026 0x224a008c769000e)) (q (w 0x66c2d4853f0b92 0x16742ca83cd1392 0x1b6c2058b4309b6 0xc3449488f51172) (w 0x24c40786270c5e 0x1a40768823127e 0x1441d834710ee 0x1c426886b0026)))))) (q (q (q (q (q (w 0xaf42f840198ed2 0x102c20885c90b3a 0x3b449488f51172 0x1b4c34c82488093) (w 0x142d48877006a 0x12202ec00901da 0x1a642dc86d3006a 0x1d60c882b301da)) (q (w 0x3b447a89bb0091 0x2ecc0f487428093 0xd402440a581da 0x1d444a80a50c4e) (w 0x224c0c882b30536 0x201c00c835d00ba 0x3b44358013000a 0x1dfc3b48007109a))) (q (q (w 0x443bf804d0022 0x14003884d01da 0x2b3a003c86b0ed2 0x2d6c2c8878b0ab2) (w 0x2f2008c0090a66 0x4b416481690486 0x4e0a180630116 0x10ec3788c6f09d1)) (q (w 0x2fc409a4019830e 0x233c52a800a8093 0x240fb404d8886 0x86004802080bb) (w 0xb9a052c009146d 0x2456740af8012 0x30e0048af6817b 0xd2207dc00915a5)))) (q (q (q (w 0x2462f40fd8012 0x52e00487908207 0x49a07cc00901f1 0x2413241278012) (w 0x58e00487dc82a7 0x15820b4c0090d7d 0x2425e416d8012 0x2600482c682df)) (q (w 0x29120bacbf903b1 0x11a429f82db096e 0x173c0a2808b011e 0x5640ae80cb04c6) (w 0x18e449488b90c82 0x39409686270c4a 0x4a045c5b9056a 0x18f40ac815d016a))) (q (q (w 0x19c4339861d0c5a 0x1a40d084f1148e 0x1dfc0d382b501ca 0x171400c81810e86) (w 0x1da44118887000a 0x1c403800d1126 0x24fa009c83b02ae 0xad418f80198c4e)) (q (w 0x201c0068893000a 0x4c42680ed000e 0x2da2047c1570ed2 0xcdc27f851b0ee2) (w 0x9dc08184390ab2 0x11a05ac18105fa 0x247444080a3036e 0x1cc41d486b30ada))))) (q (q (q (q (w 0x8e4061824f029a 0x208c4438485016a 0x28c02340b587fa 0x15b448e8239102e) (w 0x149c05382fd1102 0x27427f80890206 0x39c1f68557074e 0xff44e48199016a)) (q (w 0x102c14d859d07fe 0x187434b80cb04c6 0xc3449488f5063e 0x18ac314830b0626) (w 0x2cc024880f0c4e 0x224c4118887000a 0x21dc0768069001a 0x20ec009884d068e))) (q (q (w 0x1dfc0c081570ed2 0x11e0038807011e 0x272408181990425 0x102c14d859d179a) (w 0x3b449488f5063e 0x1402387430032 0xd1c43b80ed100e 0x1da441d8013109a)) (q (w 0x2074047877f02ae 0x22a009c807000e 0x1343a1810b00c6 0x2a0c2f58557030e) (w 0x208c44380050bae 0x7ac08384ed07e6 0x201c006889302ae 0x4c29980070ed2)))) (q (q (q (w 0x58c12a80108033 0x4c1f98019112a 0x1412008c807000e 0x147c2758a11003e) (w 0xbec27440198a5e 0x644408c97167a 0x173c2a5854f0a9a 0x208c44380050b72)) (q (w 0xad41f9844306ba 0x21dc00688930efe 0x7bc0a18141103a 0x18f4390815902ba) (w 0x19cc305893d0dc6 0x684523866b0ce2 0x1dfc15a801110ee 0x55c0068893000a))) (q (q (w 0xa442680ed100e 0x463b480070026 0x4400fc18101a5 0x4600388070026) (w 0x2a82009c6d71099 0x443bf82a7000a 0x4c023c00702aa 0x1da400285a91126)) (q (w 0x147453c40498022 0x2fc30a88810122 0x9641308199182a 0x1945aa827302ba) (w 0x1b8c0298bf100be 0x1ad4407860b0c7e 0x208c3ed83110d72 0xa9c3b480e51076)))))))) (q (q (q (q (q (w 0x246c02388928113 0x12443b8089109a 0x11e00880050efe 0x16a444985af0025) (w 0x1263b48011000a 0x3b418887f50499 0x1da400285ab109a 0x2a8444a4089800e)) (q (w 0x1c002843b0f36 0x224c00980110552 0x12443b80890027 0x1da40088005008e) (w 0x85442640479076 0x11c41d87690b56 0x1da400880050026 0x1e2407e85508027))) (q (q (w 0x622023c443052e 0xa34274804704b2 0x110c00882eb07e6 0x2a82023c0070026) (w 0x1dfc0238893054e 0x110c06880050022 0x1da2023c0070026 0xa442684430496)) (q (w 0x11e02380070026 0x224c024c2a91541 0x142fa8895008e 0x72c00380130022) (w 0x3da003c01105d6 0x20443b4011898a 0x11e2e9884c8027 0x201c044c287000d)))) (q (q (q (w 0x57c05d88948117 0x288a047c007088e 0x56426b82ab079a 0x18f447c867b05a6) (w 0xa9c4fd83e70e1a 0x2760e780068123 0x21ac3bf81e50115 0x16a407980128147)) (q (w 0x20ec3bf85ab109a 0x140124013813a 0x27441d88871046 0x4c449886b0116) (w 0x2a2c4e38268814f 0x194406f80ef05e6 0xe3c4a880910cf6 0x16bc24b878b10ee))) (q (q (w 0x221c411800509fa 0x2743bf82a71076 0x4c44980070246 0x29c44a886b0116) (w 0x1dfc0098893008e 0x22545508892808f 0xa9c0028689011e 0x48c04580470efe)) (q (w 0x2ddc068408f800e 0x23c42680131126 0x1c02384470efe 0x50c0a080188027) (w 0x5640ae8205028a 0x24f4371863d09f2 0x19ac3388673062e 0x68407982730316))))) (q (q (q (q (w 0x11e0f2877e8033 0x125c44981a10fd5 0x16bc27e85ab10ee 0x1dfc1538007000a) (w 0x17ec11d8994811f 0x50c0a086f7102e 0x5640ae82050aa6 0x1954371863d09f2)) (q (w 0x62c33886730632 0x21dc0d0851f183a 0x221c41185c30b52 0x246079838f054e) (w 0x19840ae86171485 0xb4c31e8a090556 0x1c344fd867b059e 0x244449828b0dbe))) (q (q (w 0xe3c047884d01e6 0x48c00887d70e62 0x22c1538047013a 0x1dfc44380051102) (w 0x1c009844b06ba 0x2c54051404790d6 0x11e0098047069a 0x23e02380bb000d)) (q (w 0x1fc51d830b0515 0x1c2258005051a 0x11c014884d0efe 0x1fe04788930026) (w 0x307402681ad10ed 0x167c390860b00fe 0xa9c091808f1126 0x1444a8089100e)))) (q (q (q (w 0x21343bf80f3000e 0x17d400980470052 0x2092026c013008e 0x1343c287130fbe) (w 0x4c225804707e6 0x238448e4013800e 0x86c2ca86d30ace 0x135428682a5053a)) (q (w 0x177c16b86091052 0x99c25840478952 0x1b6c36983410676 0xf5c1238bb712e6) (w 0x2132026c52100ce 0x208c002804b008e 0x220444a883b110e 0x8bc449404b8116))) (q (q (w 0x21a40cd863080ff 0x22433d806a8113 0x3252035c2a90df6 0x1a5438a8973032e) (w 0x1b541a0805b1172 0x1ac31185fd0da6 0xaa430280e101ea 0x274290804300fe)) (w 0x1420c8441109a 0x4c00388871046 0x12c045883b1102 0x87)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,65969876607802838155950695660552364073),(1,1805979735667294212),(2,14429167669),(3,136353871495221),(4,9408807837833620324376),(5,14631420108),(6,16980385985),(7,122113314174702019280207889),(8,77078171553880899432136776),(9,136353871527989),(10,8377249242904642378504770446499865),(11,9798992004),(12,172881056756119170447198071400549425946653),(13,876608),(14,16711123008),(15,9150598488687086411933),(16,103915527053364),(17,419244659253953566905695262797196106547206),(18,21104029996758604115306912148063952937),(19,7822122132365992763416),(20,123709488275657),(21,564563529583925776382690467982),(22,8301827553025110147208),(23,20771337599837721755763337266649415684),(24,1585335794821365789),(26,126034243351505879311917076),(28,41210428966237358146481997438026948649),(29,436899747228860438),(30,16979255381),(31,172881056634402422045825156196637320822792),(32,38387305919405101037404213),(33,74961887295780245287477301),(34,123622995624126565484666905),(35,21103644623548494497910622544781123637),(36,572025878327337013),(37,76775940166535637749211189),(38,17614360272527487489519310958152196113),(39,13356220551),(40,9408879935014238273736),(43,778600532259419377595662316661586114408076309577962037268),(44,16710795328),(46,12483674284),(48,9408956488511255027869),(53,67128549350812223093518962157527932969),(54,178283314408939000453610389508),(55,2040039),(57,9150490364358582894632),(58,2576175533993429198319900040699929),(59,8560262140434175893637),(61,110510113595432),(63,1148554258851012732),(64,3726625148993387438100),(65,7012956221420523035535324952048534270079288635381810706049157792752893960),(66,16980574422),(67,140202833830081),(69,136353870774325),(73,29319919527911915526496276),(77,479138343962291102029631371005531292639250),(78,136353870684200),(79,8560081975006121230376),(80,1581096),(82,106115557081245),(87,17114325164),(91,11806281034482084618249),(92,4612235513111626752041),(94,140202632290476),(96,14648255077280830267396),(98,84931650950845872730546229),(101,11363757328498583478292),(102,2039848),(103,31434469571377318393446417),(105,1117016417076060320),(106,1393940870750453478199875775019639134916780057),(108,172881056634404904272801227475779668123673),(113,564538440425052069116923682841),(120,250091696365813772688004620293),(124,64987179291706597158600849),(125,140203236270257),(128,117111478493317),(129,12953575596),(130,9372062935482716618805),(131,123709488226505),(132,15385147564608570695757),(141,136349710737540),(142,136903425753172),(143,69288037731720674820661510648021286918),(144,1008922871139590228),(146,4686035996357056512053),(147,70125667499476617243320452),(148,37782658488106155097006109),(157,954848893110493205),(164,136904230862944),(165,17114579116),(166,986394433817002141),(167,89464237222577361268318233),(168,16980123821),(169,70126220906306276918108292),(171,16643522600),(176,614078708174885326958870339604),(178,1261055727171215367),(180,1148544913673625793),(182,9408879935014238224577),(183,8301904132362797957277),(186,3300654586388159899672982579552849538878341124),(187,1139516821348786321),(197,31133566403657354145243156),(198,8458074319959292453412463599534124),(199,3837359664329499680776),(201,123708548317337),(202,1117016417075699865),(209,210471871973069588414983249937),(210,136899398893592),(211,16644743268),(212,125905692565544),(215,42208100607864899061415723891162710217),(217,138554371768461),(220,3136216737648679788566),(221,239479468449358906188540789948489649671297277362610217),(223,38551831126575079402658185603998720041),(224,15503515688),(225,38387896242242555669504073),(228,1035923583015108649),(231,1253416),(234,6896266878941755256873348539400196),(235,46691283527549217101363653676062023705),(238,46691668915620048241965111134101348372),(240,7674638256168252833927),(241,17614096561584327188257083269163991089),(243,1531271707766267924),(246,136903425556564),(248,71947041400341473385902101002742546438),(252,693316547667280901514734018580),(255,114859759342613973703311405),(256,14093884498192760496175),(261,130857454665901),(264,53174799168554637821301394886822797337),(267,8458787381582317729345535205687316),(271,4686036011752366972993),(274,1031443075682607240),(275,6653125571957956327228293180325929),(276,126941269622481847775969294),(277,16710942744),(279,140204712845469),(281,31133566480222945857052692),(287,569517707998534876020811677844),(297,11879686184),(300,11879456808),(302,31133455808773400778055687),(305,1387177408666705940),(307,1072087508490764745174706987016),(316,765117070277842784901568929845),(318,1581108),(319,426024),(320,1253428),(321,923344037020311688),(326,15638011944),(328,193522435891291),(329,11363757328498919055401),(330,15033171992),(348,1135012671898640437),(350,11363433067675876794373),(354,15385147558010427047996),(356,1787965337627713540),(366,8322211925),(367,18135842811234582790307848),(368,1013427027905683604),(370,17114341551),(372,123708548259985),(380,8818579599611132952617),(385,1540300898059345987),(391,9187505487084370067540),(398,17614360282429496646496306924706144276),(399,15384998935372755279892),(401,1139533865390080096),(402,31133049957863237821300743),(403,1445725305884565583),(404,1031443076219510932),(408,959378884239335556),(409,1148541615004549206),(410,1531271707766267929),(419,3726625148993387438105),(423,17114579007),(427,1004350551364116505),(428,1121520016971981000),(429,1035945575865442438),(439,50476379540005569981259798),(441,32521845915531629119176253086813916266607652749348),(446,1513259508011958288),(448,15053020595190753755202),(451,1139534415010627648),(452,9408974512256620175567),(454,436896997912944662),(457,2515281262251981731508037960089628),(458,63144820480369490933441471402446692412),(466,5679337158002905149120721946222617),(473,1032512118910716586802417246261),(474,8376949633909195151592244694401028),(475,20937876489859058136833828505528745992),(482,68916667879307815548166169),(490,37782658542159797596684305),(492,125908041441320),(493,106397868775004646683508752),(494,262472305868950137102397882384),(496,1044948926493753519),(497,123709689569484),(498,119687567144357779625836585),(499,15385147560757058314260),(501,82473305399323),(503,1013428677172764817),(512,563003285842878534),(513,16644014167),(525,519972560299817519759766127567471764783148),(526,4612140932571649646633),(534,876630),(543,1585320400987480137),(561,1585320401457307733),(562,572025877991792700),(565,15385147560759608909850),(570,693316547667249373560845836308),(572,31434764827383183528214545),(581,2576175536713327825012629216698421),(586,2515281262251981731506388558430236),(597,12618144960200965808201),(605,2213848002167801323525),(611,14021056788617746849869),(624,8302034751047790207121),(631,89464237222577360865640456),(634,126035128835760413234176053),(635,9297843628468399939605),(636,13134568225872583925796),(637,886464203882927368394676707396),(638,122060220833945),(641,419245490041708581165140276767419340472324),(644,517285692445210994337682371364177278681104),(647,1032507282617047744532183425065),(651,896269658335404054),(662,15638257704),(663,13134545706772720951337),(666,15638241320),(668,69288118900976797830923147639467089926),(669,3800421139085892427805),(671,32946918338680239438708780),(674,136353803935839),(687,64078824093971460756021270),(695,529902414494705247877689942041),(701,10330559527381406785553),(702,11807064755936547151937),(704,188022595969049),(705,14362550358),(706,262470492037476332790977060868),(711,15237582622516415488022),(719,1711437685778513980),(723,3568292112821534112499934936021202642653323305),(726,118207835963539),(728,1876020),(729,1744948),(730,140202833731744),(734,1031448023216292013),(736,107598198429891477224464425),(739,8302016736649750872224),(744,33551455035463848864268334),(745,68725181423645),(749,14093884496543895789647),(750,14499438108649850052614),(751,572010483352567861),(754,309517049787042104611669819408),(758,262470492369558262365773406226),(762,140202833797321),(763,1787965337157812228),(764,1261030437330010129),(766,1823994134176776196),(767,1842008532686258180),(769,15385147558008749203476),(770,4612100396326712680468),(771,2398355985746165399560),(773,3547445),(776,31133566511758590756855849),(777,228704928890967),(785,122416726221243987983409218),(788,3449113),(790,3514649),(791,3547417),(795,262474421489161483201370275844),(798,3514653),(799,3547421),(802,3547423),(803,28135088598325862856129281189829694053922877267972),(804,1148544913942257870),(806,38552277399015948238422725936553730244),(807,1265581320789745743),(809,3449129),(810,3481897),(812,3547433),(815,1783483730447679532),(818,3318097),(822,309517654545131344502293340220),(823,139104865665236),(826,8412152194057900466201),(833,3547457),(834,7563957790077264994440),(837,864776898751209525),(838,1148545463832068136),(840,2810185),(842,3449161),(843,3481929),(845,37780887443024900887068680),(847,327704),(848,14610298737421724516418),(855,15089733919008555704326),(856,4686035995259021303868),(865,3514711),(867,115758705980227952252215369),(875,4612100396326712680473),(878,14942245541958624911366),(880,31133049971391630768676889),(881,3481957),(884,1013427027301343385),(886,3449191),(887,3481959),(894,2398355975300804952081),(896,423386198627786759),(897,3969848465594639959279380343780892915039281188),(899,99135717629532080812924953),(903,126034354072493372836585513),(904,4612172453921891459101),(910,2576175536713622932381563565350958),(911,3579060207452598640665),(913,1148554809278390472),(914,51177427936563469212387987541813526534),(920,136354073264332),(924,127557308883055),(933,7969952819276588228761),(938,548888),(947,15237474523479968129046),(963,47834460495901),(965,1148554259388358860),(966,127008023060633),(969,1013431976445812881),(972,138552828133500),(974,3468379745758248083481),(977,2039860),(978,140202833805519),(979,153937466564616),(980,4685896368825488080947),(981,15384967400829514850329),(982,99135643833552435346219033),(985,3800466178931396591689),(986,89766579484054497595400233),(987,28413151353713248545480726),(988,93091900251237576014536729),(999,3579091739246523285552),(1003,1148538315999994006),(1008,10330415394599534272529),(1010,1062975421241958576),(1012,122113314269300151913193513),(1013,37782510954696407897251876),(1015,138555176222816),(1025,109958343860249),(1026,11363464594523139940357),(1031,3394583752915957219336),(1033,15384967400829514850324),(1036,1720444883154198590),(1042,136349240836228),(1045,1585336894333083733),(1052,11363649245956354228265),(1061,572025877991792693),(1069,257522056057354327554863267881),(1076,15385147558008749203492),(1082,30528771529025051397619720),(1100,12618036868861838114889),(1104,1720444885033271358),(1108,3416421),(1109,3468379737509561810964),(1110,3468379737509561810952),(1111,436896997308571656),(1112,1540284404713701401),(1114,1148536666665377993),(1115,3383639),(1116,3416445),(1118,4612235513113774637133),(1119,11806389120873141706761),(1123,1540282755446104086),(1125,3383679),(1130,3468379734762661847065),(1131,1015860),(1132,563003286044237884),(1133,119303454654488),(1138,123709958062281),(1139,15089999660526313381934),(1140,702645110458195989),(1142,564564738362135384879714967593),(1144,17114652862),(1146,3416405),(1148,3514721),(1149,479170744280076426255796091080669873537065),(1150,250083535267882063511752671273),(1151,623979814585573784367605579829),(1156,14056914437307206746182),(1157,1139537163924963430),(1158,19647332235247981995261972),(1165,2072660),(1166,262470492037476332793191841836),(1172,3416373),(1175,8227819849765290942484),(1179,4686035992508765642769),(1180,3514709),(1182,3383655),(1183,10331293683938851233812),(1187,122060488810643),(1188,85838345315539249942134796),(1189,8560262142083443753095),(1190,1148541614735728785),(1191,37783433282875301464145940),(1192,126035128835757662777286697),(1197,136903425425432),(1198,3579091739246523301948),(1199,4686035995257544884284),(1201,51178016225478991900676069276831260692),(1202,63473212966837899587181743815665336364),(1203,8560262140434176311432),(1210,31435650401713008532832264),(1213,1387177408666705956),(1216,4612235510914550038588),(1221,1950081180317696017),(1222,16710631448),(1229,1751958533525987372),(1232,8781695134059420057773),(1234,136903559659604),(1239,31433842382078812268707848),(1241,12544240884268099321929),(1243,1585335794821341257),(1246,136903559659584),(1250,2213847999418284015624),(1253,31435023117833409453539336),(1255,2072663),(1257,3579082725447514095624),(1259,1265563178176782358),(1262,153937466564628),(1263,37782068178760806374227988),(1265,423386197285609491),(1266,2629913),(1267,391842307055493139),(1268,12101951365465422479368),(1269,22065294554938933353062422),(1270,1261048030589820950),(1271,1261037034399662085),(1272,62870636653085369849487502),(1275,3579091736498750930966),(1277,15790975927630359339028),(1278,29319845655362830996938769),(1280,1441220604597739537),(1281,572025878662783005),(1284,1441187618913329169),(1286,945888953394594157173219557438),(1290,62871559003799854209179781),(1292,14647975849154721423385),(1293,124825649627337670324174870),(1298,123709555318944),(1303,140202833797310),(1306,3468379745755899019284),(1309,8560302678878136598664),(1316,1873620046371766342),(1317,17114652894),(1318,47189744013587044282383003896950980625),(1320,108202919607636519171989542),(1325,1720444885033214017),(1326,1585335794821406800),(1329,76774611528019490816663605),(1333,262470492148165809933201719312),(1334,210015244607582),(1337,2535563673064374704558034179661849),(1342,519972560299795235629690440237428496515116),(1343,126034354081518715711144013),(1347,1441221708136063035),(1349,175930249584699),(1351,30527332525343723177058326),(1353,1148545463832068262),(1355,1585320401322893335),(1356,32040297616812779986280454),(1357,24483625863555102978187268),(1360,572025878327337020),(1361,123709958037705),(1364,31434469665959508711882760),(1365,140203236565190),(1367,140203236335782),(1368,14905446628855839596585),(1369,15571148975),(1370,118761685852295),(1371,68725651284027),(1378,1860056472475123774),(1379,4685968442362645954608),(1380,38386973864503724162424852),(1382,572017632325673008),(1384,31435023117832309941911560),(1390,1144052852139499615),(1391,2398355975300804935697),(1392,4686035998008136097852),(1401,1585335794821341201),(1402,1585335794821480477),(1405,28412966764657727445843988),(1406,16644251712),(1408,1013427027637182621),(1411,107599010100150317097787465),(1415,140204444491991),(1418,140203236335814),(1423,12986944728738600427537),(1432,37782510954696409709248534),(1435,193520556761168),(1437,465523892125557326400555437718122614956036),(1438,1062977070509400240),(1440,563003285842878486),(1442,2213848007114865426452),(1445,140202632478935),(1446,123709958054089),(1451,139104060186781),(1452,70126220946839223790018693),(1453,125907840344240),(1456,3210102802479491235860),(1459,1441187619047546897),(1462,12618036865013211799574),(1463,123709555343455),(1468,2695489),(1469,123709957972128),(1472,7563957791726800871560),(1474,193520556802135),(1478,89464347903048400192700433),(1479,12544240881519320178708),(1482,1441256895997812796),(1483,986374640124461203),(1484,1441220604597878837),(1487,1044947826982125741),(1491,572025878327336989),(1492,3800466176181677662233),(1493,238048629997616),(1496,38386863116470442543939631),(1502,193520556818509),(1503,1116979029519540358),(1506,89464237222577361335427080),(1510,869299194304897169),(1511,122060287959187),(1518,262470492295739760873408970758),(1519,1540300897388216345),(1521,123709554892945),(1525,1013428677374091409),(1528,1117002668414541833),(1529,1261055729318830105),(1532,2150190453584401461496005454520324),(1533,4612122914324849532953),(1535,3991977687542609296293890848450006720660520964),(1538,89464348029149190027550728),(1540,15089828501747556081668),(1544,435579043897361968613270922097335309008913),(1549,1265563178176503830),(1550,93091014645392451370721300),(1552,30527775260712291088408584),(1555,140203236532443),(1556,1783483730917580844),(1557,11363487112520941248532),(1558,123708548292761),(1559,119688268305299409180672066),(1561,1540278906820042759),(1564,99135754523020228232028167),(1566,10331293683941938372633),(1567,6896281736338326593711902633959430),(1571,14020088505352482988085),(1579,1261055727976554521),(1581,1148544363179597958),(1582,423386199433322521),(1584,15089819494548301324294),(1586,4686035992510108016665),(1588,1116978479696093205),(1589,136354475008087),(1593,11806479192864413949969),(1594,3468379732013882744852),(1596,123709957578897),(1600,1148554259522642124),(1606,436896998315434009),(1607,2535563671855448907461402672087084),(1611,15638257736),(1612,17114652865),(1613,169880385167380),(1615,3210003713942578470932),(1619,1441221704109383721),(1620,11363649258601207734313),(1621,12618036868861837647879),(1622,136904633532480),(1624,3800452665380647936007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755209 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x21dc123830b10b5 0x5e41948743082e 0x48c27e823f0f16 0x16ac07f88930552) (w 0x22c0098007109a 0x27429080430096 0x8fa02dc83b1102 0x35c3a1812302f2)) (q (w 0x16c03f8605009a 0x22c0258043013a 0x1c44380051076 0x10e43588810026) (w 0x23e440c8b1f0835 0x19e434085651196 0x12a41238b67159a 0x3e421b404b85ae))) (q (q (w 0xa9414e804b0e86 0x1444a81230bbe 0x21ac00988871046 0x10c04e80070896) (w 0x1a12025c08b1102 0x282417b87430472 0x89443b89510cf6 0xf4429f404d8552)) (q (w 0x135c2358c470336 0x22e44a8886911f2 0x19ec3408497027e 0x2efc5048bcf0b5a) (w 0x1e40388743104a 0x141c7804d00fa 0x1c22580131046 0x1f5c398404d8552)))) (q (q (q (w 0x213402681230022 0x12c11780611126 0xd74225808b013a 0x4c003886b0086) (w 0x460038013032a 0x20ec04e8039000d 0x19440dd403990d6 0x27f428787430cf6)) (q (w 0x224c43b82a90a46 0x16ac07f84410b5e 0x20ec0098007000a 0x10e04e808b10d6) (w 0x1ac1d986d30c45 0x208c2d488930097 0x149c426883b110e 0x10c426803910ee))) (q (q (w 0x2744358011000a 0x4c00381950116 0x4c3c680108027 0x27942d34007800e) (w 0x1b4c41580568023 0xe606680068027 0x210a021c289000d 0x23b2026c863068e)) (q (w 0x1c02185a30b4a 0x4409a40438072 0x461e680690126 0x242201fc0db007d) (w 0xc0418289810bb2 0x942dc895f0b3e 0x1fba012c2a90a42 0x444e940578092))))) (q (q (q (q (w 0x207c42380ed0023 0x1a4008405b80d2 0x209c42780ed0023 0x20f2012c05b004a) (w 0x1a02dc82d17f6 0xfc00840618b4a 0xd1c40d403f80d2 0x168c401803f1022)) (q (w 0x10c0308005019a 0xc5c009403f800e 0x20b40768233006a 0x203441b88351066) (w 0x168c03785c3007e 0x1840028007019a 0x10b401240138086 0x1bc20c801300b6))) (q (q (w 0x140038043019a 0xd1c43d401380c2 0x4c012c83f10a2 0x1c06685a300c2) (w 0x942d080568027 0x3342d1801300c2 0x4e0218005000e 0x960038405034a)) (q (w 0x1d8c3b28755008d 0x1d2201fc7590eb6 0x171a023c13b183a 0xd6402383ef02fe) (w 0x1cbc01f875f088a 0x1b9c32c860b171a 0x684012875b0b82 0x1d643b687610a42)))) (q (q (q (w 0x168c06680130ec6 0x10c003806f000a 0x211c5fd88828027 0x1b4c086809a804b) (w 0x3141548603025e 0x99c5458ab0807f 0x44436d85fd0d06 0x3a406d89ed0136)) (q (w 0x2044427803f018a 0x209c0eb403f80d2 0xfc0768bfb026a 0x16c01280690a42) (w 0x1bc20c842d0b42 0x1c02180cd0b4a 0x134418403f800a 0xfc2d180cd161e))) (q (q (w 0xfe00380130b4a 0x14c42d0804b0ed5 0x1d643b2875509da 0x11e06685a50eb6) (w 0x244d982a91951 0x1b9c372860b1272 0x1d8404085c111d2 0x1bc3b180cd008e)) (q (w 0x262d2875b0eb2 0xfc00487230ebd 0x1c00280430026 0x169403a87f88013) (w 0xa2440580050072 0x241ae8007003a 0x1dcc34580188027 0x18c04140198fe6)))))) (q (q (q (q (q (w 0x641f78737169a 0x3b408380cd0a3e 0x168c3fc87ff035e 0x4c3fe802907e6) (w 0x6c00e88011016 0x14dc2d0806f000a 0x1c00482890892 0x13dc56e8ac88027)) (q (w 0x298a00cc84f112e 0x16842d2801917f6 0xa4550886e8033 0x762d087ef0552) (w 0x2cf2014c6d71085 0x14c2a581db0472 0x19543718a3b09f2 0x9cc0c586710616))) (q (q (w 0x21440d0851f01da 0x168c024888510f6 0x1fbc154801d0052 0x1400980cd0032) (w 0x112429b85a100de 0x1daa009c0070012 0x4c3a9876d0092 0x1c14485a1000a)) (q (w 0xc2c23a84d28027 0x8cc24b86270da6 0x3b40668b4b006a 0x1440087f90ffe) (w 0x168c2d2828900de 0x2400985370892 0xc2c0fc4019800e 0x21e401a82330c4e)))) (q (q (q (w 0xbe200ec84f09ee 0x2e642be842f059a 0x25440df867b06e2 0xaa407188450a3e) (w 0x130c00583e9003a 0x940668ab51696 0x1bc00284190032 0x14dc2d185a50b42)) (q (w 0x240098449116a 0x14c4b34019800e 0x130c09a830b0016 0x3345a586270316) (w 0x210c15480ed063e 0x1fbc3fe88650292 0x168403780050032 0x22d429b85a50512))) (q (q (w 0x240098b0f0892 0x49c13d4019800e 0x1cbc2bc80770392 0x28242be83e9059a) (w 0x130c33d800b05e6 0x1a7c55a8b4b12a2 0x1d4c3b587610552 0x4c2d188b50032)) (q (w 0x168429b84490512 0x1c03780050012 0x2bea002c007051e 0x1c041c683810d5e) (w 0x260ee812e800f 0x2e312859d0ecd 0x44c15489dd168a 0x4c2009c00510ba))))) (q (q (q (q (w 0x284034869b0016 0x1441d885d01ca 0x53402e400b8ed2 0x22540b688768033) (w 0x96c3f08742803b 0xc7431788770fca 0x1c4415a86b90a96 0x224c4438823066a)) (q (w 0x21741fd80ed001a 0x1cc2014c769000a 0x21dc2998b5b07c2 0xbf40b7829b063a) (w 0x1442e88871046 0x22045d48156806b 0x1441d885d0ed2 0x14641b788768073))) (q (q (w 0xed444a816d0ae2 0x24a445b88c7057a 0x22bc3138625066e 0x14040ab806913da) (w 0x201c411883b0072 0x217425187690226 0x306c62b4039800a 0xfe2518113151e)) (q (w 0x5dc373898b0e85 0x5442a5810309f2 0x1534011404396ae 0x14bc27c8cab118e) (w 0x189449488a9116e 0x292011c1a10c4e 0x96c5e6858d046e 0x31c04b81b30206)))) (q (q (q (w 0xfdc12d817d0192 0x4cc2fc80530e86 0x1dfc02188930046 0x21dc0d089e7007e) (w 0x220462e884d0b5e 0x128c3b48113100e 0xe41ae800510ba 0x8042e8403f82ae)) (q (w 0x189432788cb0b1e 0x162c2ba80188087 0x32439880970366 0x96c0be82830752) (w 0x14c3a1838107ee 0x10c09985f9008a 0x1dfc2d78877117a 0x1045018b41109a))) (q (q (w 0x224c64c88950b72 0xfc28089cf192e 0x128c01c835d02ae 0x44c40388871046) (w 0x663b4800510ba 0xcf403484b51159 0x217408981571076 0x5ba01cc769000a)) (q (w 0xe444a82e305ca 0x224c440800b0efe 0x1442e8113001a 0x6443588070ed2) (w 0x5431285f88017 0x2c12d82550e86 0x44c40388810a42 0x20ec3b4800510ba))))))) (q (q (q (q (q (q (w 0x12d400e400b82ae 0xad416f8afb0342 0x1442e811301ca 0x64435800d1126) (w 0x20ec0ab8069100e 0x5ba00ac00b0ed2 0x149c28a8ab304ea 0x21dc2918b06803b)) (q (w 0xaf459d8599003a 0x22dc46385810842 0xcdc19c89291152 0x4cc45686270c4a) (w 0x224c08988871046 0x201c00c886b001a 0x1da441d815700d2 0x12d400a877f0016))) (q (q (w 0x56002885d112a 0x53c19f82931531 0x25ec21288c709de 0x18ac49488b70caa) (w 0x68403486270c4a 0x2c64c8014803b 0x69c4264015900e 0x12d462e801d0073)) (q (w 0x3ec3a188950bf2 0x2c280801504b6 0x44c443883b02ae 0x224c3b4800510ba) (w 0x201c00c886b001a 0x24a43dc88768017 0x315c42686270b5e 0x1da4002885d0052)))) (q (q (q (w 0x64435800d1126 0x55c440800b100e 0x32c1318964802b 0x1b14361860b0e56) (w 0x1edc5ef848908ee 0xfec08985b9096a 0xd5c05e402981da 0xb8c043803504aa)) (q (w 0x21340768029112a 0x543bf8b010302 0x2174411888102ae 0x344498769000a) (w 0x2c403801910d6 0x39415a8afa802b 0x317442640358226 0x12d401a877f1602))) (q (q (w 0x2c00a8169112a 0x224c3b4800510ba 0x201c00c886b001a 0x17c0ee89ee8017) (w 0xe040038c090d5e 0x2b840e187010906 0x5615485b90942 0x5c40b982230159)) (q (w 0xec5de849508ce 0x128c4438823071a 0x2d045de80068033 0x1b4430d80190552) (w 0x22dc03285dd0c8a 0x1c0462e88ab0d8a 0x128c46a88b1115e 0x208c440833d0226))))) (q (q (q (q (w 0x1441d885d110e 0x663b4800b10d6 0x70424185171525 0x119446c8895000e) (w 0x224c15481130946 0x208c00c89cf0a5a 0x1441d885d110e 0x1e3b4800b10d6)) (q (w 0xe4c1c086af0125 0x7c4362401987a6 0x25d408780190956 0xb742508701115a) (w 0x1a4290818f067a 0xfe201885c8033 0x31409a4043800a 0x352023c0e5090e))) (q (q (w 0x27ac46c83d30482 0xaa408984a30e3e 0x208c43580070086 0x20ec005885d110e) (w 0x2202003c769000a 0x119400988951496 0x20ec42e877f01ca 0x10c1548769000a)) (q (w 0x27a2009c4970016 0x15640d484ff0796 0xedc43b853507b2 0x2a4a024c823067a) (w 0x7042b88c271342 0x94c02488810a5a 0x1e9c31586970296 0x119444a81131076)))) (q (q (q (w 0x217400582a90ed2 0x1260038043000a 0x4c0248c7917e1 0x4e24b80070ed2) (w 0x39461081e70071 0x2fcc31388f500d2 0x2c3b4883b0026 0xbba01cc00510ba)) (q (w 0x31e43a18247069e 0x18b434080390efe 0x4c2328bf3112a 0x1441d885d092e) (w 0x10c15480070ed2 0x14b434640138016 0x225419b833d1102 0x21740898465115a))) (q (q (w 0xaa43b480051076 0xe6009800b0086 0xaa4002846510b9 0x21da024c00b0086) (w 0xcf4440801d1556 0x44c5f988ad066e 0x221c01c8049112a 0x1da4002883b10ba)) (q (w 0x1dfa00ec0130086 0x10c002885d006a 0x1392009c7690026 0x4c0bf8b811902) (w 0xfe412c8049112a 0x740298bf100d2 0x1e3b4883b000e 0x2172009caa30cdd)))))) (q (q (q (q (q (w 0x31aa00ec005096a 0x1442e80138026 0x29aa01ac497000e 0x252401880b7072e) (w 0x180c31e88f90cf6 0x127c243804713f6 0xc607282a70932 0x23d419a8aa31099)) (q (w 0x1442e81350c4e 0xe63b480e5000e 0x83404f82750bd1 0x52c1468253167a) (w 0x21dc64d8c1c808f 0x18c3a182570b7a 0x52c01c8053008e 0x2c003800510ba))) (q (q (w 0xc4435876901ca 0x7444a80351126 0x217444388230efe 0xd743b4800b000a) (w 0x224a01ac497000e 0x4e24b885d0026 0x1abc1c0848307a9 0x142a2403980aa)) (q (w 0x1cc44a380728093 0x94c1c48b9f00f6 0xfcc146804707b2 0xc940ea40478296) (w 0x16bc555884d1102 0x11c0d0819f10ee 0x44c2ce8423066e 0x24a447a88b704da)))) (q (q (q (w 0x4d44e286270c4a 0x125c1ae876910ba 0xd400982a90b86 0x22540058005000e) (w 0x12e024886b003a 0x18c026cc790e85 0x4c2e1804b008e 0x2a8c426876901da)) (q (w 0x7444a804910d6 0x140038497006a 0x1463a885c8027 0x10c15480130ed2) (w 0x14042401d8016 0x27dc1e88038806b 0xd442588928073 0x1442e800b112a))) (q (q (w 0x74076891a806b 0x70455740438ed2 0x236401c88ac808f 0x18dc2418b308073) (w 0x221c19b868d1102 0x13ac285404991b2 0xdc37780471102 0x1b042418a6b075e)) (q (w 0xec4fb803900da 0xa3402488ad084a 0x3a41ae88871046 0x4c46c803501b6) (w 0x3b442685af10ee 0x1da40898007003a 0x2c02188930552 0x20e201bc00510ba))))) (q (q (q (q (w 0x189449488b7118e 0x22fc29c40398c4e 0x1b6c369803b8d06 0x1b1401d86bc808f) (w 0xec1d588b08077 0x1141c0804709b2 0x120c01c87a702ca 0x44c01b81a10fd6)) (q (w 0x2174443882311b2 0x21dc009835d000a 0x74076884d0b5e 0x224c15480070ed2) (w 0x2a8a005c00b0086 0x2c43582e11902 0x35c076884d006a 0x1e3b48007003a))) (q (q (w 0x4e403800b850e 0x4a00ec1cf000d 0xaa401f4035820a 0xd60028013006a) (w 0x30201bc4051235 0x9ac1498c29033e 0x1a0c30588b705e6 0xe615486db0da2)) (q (w 0x22dc49488050181 0x10fc33c867b0d42 0x236401c88fb136e 0x201cc2a90946) (w 0x194c20f889906be 0x19e433e86a1116e 0x236447d8b37087e 0x2472000c2a90946)))) (q (q (q (w 0x107c11d82410672 0x1b4434188b705ee 0x260424180010db6 0xe42cb859d04be) (w 0xaa400e84a311b2 0x221c41180371126 0x1442e883b0026 0x9040d0818c8003)) (q (w 0x1f3c3f586d30432 0xaa423f846312ba 0x74251803985ba 0x4c000803b909a) (w 0x109a000c00510ba 0x5641ca816b0756 0x182c31e85950e42 0x19ec60e89fb129e))) (q (q (w 0xa9c0d088690d7a 0x1c8431f815a807f 0x5c405483951536 0x10c08d83ea8087) (w 0xcc08c8101002e 0x35c06f80ef0bee 0x135c354837d007e 0xbcc2518c291336)) (q (w 0x19ec32186d318e6 0xa9c243841d10d2 0x217444388230efe 0x4c003835d000a) (w 0x16bc43b801d0342 0xce01b88930002 0xd443988b97002d 0x220408d8b150696)))))))) (q (q (q (q (q (q (q (w 0x21dc287851f0202 0x224c154801d0b5e 0x3fc0098035006e 0x1c22a80330e96) (w 0x46c09e40178002 0x5e403e83f7142a 0x282417b87430472 0xaa407f80170cf6)) (q (w 0x7401b88930066 0x4009800708aa 0x1442e80130076 0xa1c24588068003) (w 0x20ec00388871046 0x1442e889505ba 0x27c40f080b08027 0x23fc15c8209012e))) (q (q (w 0xad4232401782ce 0x1e1c42685ab1126 0x1dfc44a800510ba 0xce0038287100e) (w 0x69a009c0131099 0x213433d84510a1e 0x1442e878705ee 0xa9c000886b000e)) (q (w 0x74123883b0a42 0xd63bf800b100e 0x69c5e2850f0ca1 0x20ec033877f054e) (w 0x2c403801d048e 0xd601a88808017 0x1e4a01bc53b1099 0x60c2288a251902)))) (q (q (q (w 0xd43a180370077 0x21ac003885d1102 0xcc3bf883b0002 0x192443b4035800a) (w 0x7400587a50a46 0x114401a80331076 0x2e003800110d6 0x21ac01a84c11495)) (q (w 0x213201bc0330002 0x192443b81290016 0x4435801d006e 0x214449877f1076) (w 0x2e01a80050066 0x21dc2a585270b0d 0x21341fd81290e22 0x2c3a183f90076))) (q (q (w 0x21444980350ae2 0x1442e877f0066 0x4435801d000e 0x24dc449400b9076) (w 0x74002885d0b56 0x4c0038287100e 0x16bc0154035912a 0x13840bd8383078e)) (q (w 0xcc2015c6e908a2 0x133400b8385012a 0x138437480ff0056 0x5ec042828708a2) (w 0xfe400280070016 0x1d0c009800110d6 0xc443da4013806a 0xbba015c523178a))))) (q (q (q (q (w 0x1484166836d16f2 0x309c44085e9067a 0x13945bd83cb0e62 0x67c32340358b6a) (w 0xbbc5c681d90336 0x1b1434186590c16 0x14444085211132 0x21341fd802b10ee)) (q (w 0x32041f684e908a2 0x19c1238035092e 0x7442e88871046 0x21444982a91076) (w 0x16d41438807000a 0x21ac005817b0026 0x5a015c0070002 0x2f8c39880990272))) (q (q (w 0xac3a183f9129a 0x5ec04282870b6a 0x2c0098005000e 0x23f2005c00110d6) (w 0xa9c12382d70f52 0x342d7880710ee 0x4435801d0cde 0x1442e8895096a)) (q (w 0x2bf2006c7430efe 0x740068893126e 0x1442e8895000e 0x21ac0038c2d0e86) (w 0x2efa006c00b0002 0x46c09e80d712c6 0x7fc11c823b142a 0x1a0c30588b905e2)))) (q (q (q (w 0x296c16b872d0e4e 0xcc14388070552 0x60c04288930b72 0x225400683f500fa) (w 0x1442e88871046 0x1c005845b003a 0x2392006c00110d6 0x21ac003800b08b6)) (q (w 0x147c5ff40138002 0x2341a1814109d6 0x57452681591102 0xb4c49e863d11e2) (w 0x19ac33982cd059e 0x12340788c1d121a 0xb8442683fb01e6 0x221c41181a1026e))) (q (q (w 0x21444982a710ba 0x91c00280131902 0x3400e8185100e 0x1dfc000886b0016) (w 0x19243264017800e 0x5c43b85330642 0x140098c810982 0x2c1f9800708b6)) (q (w 0x64c000886b001a 0x443580070016 0x341748742801b 0x443580070016) (w 0x4435800b185a 0x67c25d4001800e 0x2e2c1875c800f 0x32b2006c5a110bd)))))) (q (q (q (q (q (w 0x15bc429401380de 0x760128864802f 0x9600080051379 0x2015c0cd0001) (w 0x31e2019c005134a 0x68c3bc873f125e 0x5c15480ed0ba6 0x14015800d004a)) (q (w 0xd60008033080a 0x24a432a817504d9 0x1c313862b0336 0x3b4123857b019e) (w 0x31e201bc0690a42 0x13fc3bc85570666 0x1eac18f830b091a 0x4d44e286270332))) (q (q (w 0xd443080370e7e 0x20541e280690a62 0x3b4037885710b2 0x9400b82a90056) (w 0x40068033080a 0x316c4304035800a 0xc2c13c83711296 0x21540d0818b04e6)) (q (w 0x14dc22c83f30b46 0xaa400b8035105e 0x1014076802b004a 0x1442b800d0066) (w 0x5200bc00100de 0x78a00ac33d0802 0x1a0c39582f70bb6 0x27dc21286c50d86)))) (q (q (q (w 0x2407480db0c6e 0x2b8424188d90b72 0x128409282d10552 0x4e00980008013) (w 0x39415380d90021 0x17f419387e88023 0x169400040258702 0xd62d080008067)) (q (w 0xde00b8ba90055 0x1c1a008c0110031 0x6617f83030d22 0x15042a186c714d9) (w 0xec00a80108077 0x4629084a10032 0x6844f380230265 0x120c6048024802b))) (q (q (w 0x2364003810f022a 0x1284154800915c2 0x6601b80128013 0x64008890b0039) (w 0x5c000806f000a 0x4626780330056 0x6c3f980410ff1 0x414480170066)) (q (w 0x2044004811c8033 0x6401c88471092 0x403784a10022 0x2601980170056) (w 0x4601e83870645 0x20043f980290ff1 0x4015806f0512 0x5c00480110f32))))) (q (q (q (q (w 0xb72004c033000a 0x212c3cc401198ca 0x400b80050b42 0x2004c0090066) (w 0x1b84009401980b2 0x4e00c80170056 0x6e00b8c8d0031 0xc2c1b8894b18b5)) (q (w 0xfcc2d187ff0466 0x14dc00d87fd08b2 0xa243fb880b1002 0x1400c80ed0026) (w 0x24000802b00de 0x1bc2d288468027 0x214200dc0010033 0x1ce40a5401d8b4a))) (q (q (w 0x189424b83cb1436 0x44c5f988ad1396 0x74019830f0a62 0xd740048001000a) (w 0xcf4015852100d2 0x2d82004c0170036 0x12b413087ab0bda 0x2fcc3ce8b450c4e)) (q (w 0x4037887d0226 0xb7415480ed07f6 0xac0098009002e 0x7610580ae8037) (w 0x5c00486e10035 0x1b4c57a40098056 0x6e072803107ce 0x51a011c49911b1)))) (q (q (q (w 0x1a0c32281711516 0x22c44fb86c50762 0xc31b83810c66 0x278c59885ff0906) (w 0x6c09081131962 0x1e641548023000e 0xcc4248811006a 0x4c0158005099e)) (q (w 0x5c00080090032 0x24a445483728007 0x189c25984ad0476 0x6843d38015135e) (w 0x1e08984eb0a3e 0x1c0318beb0e79 0x1e6415481130abe 0xfcc0f685a10342))) (q (q (w 0x2044416884308b2 0x1400c80030066 0x4c000802b002e 0x47c31340038012) (w 0x21c2003c9dd0372 0x1bc2d18c9f0342 0x206c0898006802b 0xb7415480ed0b46)) (q (w 0x1c0d08c9e800f 0x3b41548015064a 0x2400182dd07f6 0x4c000802b002e) (w 0x22a4381870e8007 0xc4c68000800f 0x4e14780008013 0x5600080030455))))))) (q (q (q (q (q (q (w 0xc000803312b5 0x11fc3d98014802f 0x2c00b83fb05ba 0x8a200ac0050006) (w 0x1bb42b48ab10156 0x2f742fe87250a06 0x9845fc825d0a0e 0x30ac13183130b36)) (q (w 0x1d54494881304da 0xb7400482a907f6 0x2c19e8765002e 0x1bc3b18521000a) (w 0x6601580030002 0x45c63c8bdd044d 0x2db461984970966 0xfec34986bd1132))) (q (q (w 0x6e290833d06ba 0x148461986911871 0x29440e6826a8047 0xdac27d83af0b36) (w 0x1b0434b86ef06ca 0x8c01784b31132 0x6407080f5080e 0x11dc013801b1252)) (q (w 0xa541fd84050912 0xb7400482a9002a 0x2c19e8765002e 0x1bc3b18521000a) (w 0x2601580030002 0xc00085a30ec1 0x540048610802b 0x5c000806f0ec6)))) (q (q (q (w 0xac00280030016 0x184a004c001051e 0x5416e847f09ea 0x5c00082890ea6) (w 0x6600280030016 0x137c31b870f1491 0xb742448477080e 0x3d4070851f07f6)) (q (w 0x8e358876c8037 0x14dc0378005000d 0x1e28f81a10002 0x14c1bb804f06b5) (w 0x194417781db059a 0x1cbc12380070cf6 0x8c1c484e902fe 0xa5446d83f30036))) (q (q (w 0x147c18e88e90032 0x54276802b0342 0x1d643a985370552 0x1d5403787630eca) (w 0x2c00b82dd007a 0x2414480050006 0xf8a000c0130002 0x4140400387da)) (q (w 0x1e000827e800b 0x16c2004c00104f9 0x43d1400b8002 0x414087688027) (w 0x5e00085b2802b 0x235a006c2dd0019 0x401040198002 0x600086748037))))) (q (q (q (q (w 0x363cc800d0cdd 0x4ac3bf8c6913bd 0x8642e83fb001a 0x4c011c0171099) (w 0x2a2c1f282f4804b 0xf6a013c3a51432 0x22e436d8a5d098e 0xa6313862f11ea)) (q (w 0x2ac432f86651432 0x91c120823b08fe 0xae23f8ab714e6 0x29741488af31821) (w 0x2804013862f0db6 0x23e454b85f8804f 0x9c33e86810c52 0xa2013c2cf08fe))) (q (q (w 0xab447382110d5a 0xa6539847f05ee 0x135414883ad0a11 0x23d445c88f914ba) (w 0x9c014867b0d02 0x9e23f8a7305a6 0x201a014c0130029 0x4003402f8012)) (q (w 0x2c43580050ed2 0x181a018c0130003 0x323c1c0829f18c2 0xc2019c48908ee) (w 0x87c42640318806 0xc400b88070b72 0x21aa018c0090026 0x21da018c0310026)))) (q (q (q (w 0x54a01ac00b0026 0xfcc221852b16b2 0x23d40848c3e806f 0x232c5b788a08073) (w 0x5fc3a18b670cf2 0xb5c018844301a6 0xec00f88068077 0x1eb200fc03107e6)) (q (w 0x1a541c0803b879e 0x2b7c33e811118c2 0x31e43a18b670dfa 0xf641184770912) (w 0x44434a803b0071 0x2d9c37e867b0cfa 0xec53e403f8622 0x19f411088cb0d2a))) (q (q (w 0x11e45b38ac70cf2 0xee16b8035048e 0x24fc31382170c49 0x12dc2c240419076) (w 0x1bf456f803b01d6 0x1c7201dc2d70052 0x181c0b080410476 0xb5c41d80691046)) (q (w 0x17841d787ac8083 0x19e433e88cb0d2a 0xb24019865f150e 0x16e405c80690222) (w 0xebc562403385ae 0x4cc56886250bca 0x2ec2021c0350622 0xb240198c2f0476)))))) (q (q (q (q (q (w 0xb5c03480350086 0x17942c28ad08067 0x1040758033096e 0x208c23b84890076) (w 0x20ec188802900d2 0xce01a85b90172 0x2ac45548221158d 0x44416485fd0cbe)) (q (w 0x232c506403b85ae 0x4cc313862511ea 0x37407582d70076 0x19ec653403b901e) (w 0x44416480390cbe 0x257c14f85b90172 0x4241ee403985ae 0xe40998ad10c4e))) (q (q (w 0x3ac01d84b7095e 0x257c407803f053e 0x133c05c82d70066 0x1a441185b90062) (w 0xd441d83110052 0x244038007003e 0x10b400c8017109a 0x2e9c2468022803f)) (q (w 0x31a424688748047 0xa63bf812b109a 0x7c3bf8023005d 0x220200fc0130032) (w 0x148c28f883b006e 0xc401a801f000e 0x4c42e401f8026 0x44426401f803e)))) (q (q (q (w 0x540048807002e 0x275c0994011803e 0x22540098010803f 0x1b6c0138baa8023) (w 0xb7423f8b850056 0x143b48007004a 0x44038823110e 0x17d4008400190d6)) (q (w 0x139a011c83b0002 0x9e0bf83ef1902 0x12b40ce8a7f1239 0x189c16782d30966) (w 0x17e437e801f135e 0x44c1fd8063048e 0xae00380250a3e 0xb40b382510035))) (q (q (w 0x28d404c805301ae 0x31e424b8c81003e 0x221c015874302fe 0x2174089882310ee) (w 0x2c0128c2d0ed2 0x15c4295801c8037 0x8200ec3f311e2 0x5c012885d0226)) (q (w 0x74440801b002a 0x201c000883b0046 0xf401f40158022 0x9443b8523110e) (w 0xb34026800b000e 0x1da40348029145e 0x544038019000a 0x4400084bf10ee))))) (q (q (q (w 0x660058017000e 0x2a2c3a186dd001d 0x9c5c78c051872 0x23d432a86970d02) (w 0x189c315862d0796 0x1a40898c3d15a2 0x221c002876908c2 0x148c188835d1046)) (q (w 0x9442e800d10ee 0x201c0058007002e 0x5400c80110002 0x16345ca85e6800b) (w 0x19ec61385710006 0x1844162854b1102 0x1dfc157848d0cda 0x217400683fb000a))) (q (w 0x201c00a83110032 0x94000801110ee 0x4c0058017000e 0x12) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h15 h16 h28 h44 h58 h59 h64 h91 h92 h110 h120 h122 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4072,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1082 21),(R u57 Z2076 57),Z3328⟩,⟨⟨Z188,(R Z4151 u60 60),Z188,Z188⟩,(R u92 (R u91 Z1423 91) 92),Z2342,Z3618⟩,⟨Z500,(R u37 (R u1 Z1672 1) 37),Z2594,Z3821⟩,⟨Z819,(R u37 (R Z1888 u5 5) 37),(R u120 Z2886 120),Z3959⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4090,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1142 21),(R (R Z2193 u44 44) u59 59),Z3401⟩,⟨(R Z297 u69 69),Z1507,Z2388,Z3665⟩,⟨Z547,Z1750,Z2657,Z3879⟩,⟨Z898,(R u101 Z1934 101),(R u122 (R u121 Z2973 121) 122),Z4000⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4114,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1193,Z2253,Z3460⟩,⟨Z401,Z1541,Z2416,Z3721⟩,⟨(R u15 Z619 15),Z1775,(R u37 (R u21 Z2716 21) 37),Z3909⟩,⟨(R u91 Z971 91),(R u101 Z1996 101),(R u57 Z3118 57),Z4022⟩⟩,⟨⟨⟨Z157,Z4132,Z157,Z157⟩,(R u57 Z1245 57),Z2273,Z3524⟩,⟨Z469,(R u91 Z1584 91),(R Z2483 u110 110),Z3778⟩,⟨Z711,Z1825,Z2804,Z3932⟩,⟨(R u21 Z1046 21),(R u120 Z2043 120),(R (R Z3236 u59 59) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4077,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1104 85),(R (R Z2138 u44 44) u58 58),Z3337⟩,⟨⟨Z247,(R Z4157 u60 60),Z247,Z247⟩,(R u92 (R u91 Z1427 91) 92),Z2346,Z3635⟩,⟨Z511,(R u101 (R u65 Z1698 65) 101),(R Z2619 u59 59),Z3830⟩,⟨(R Z824 u79 79),(R u101 Z1896 101),(R (R u120 Z2907 120) u128 128),Z3983⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4100,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1154,Z2201,Z3434⟩,⟨(R u15 Z318 15),Z1513,(R u15 Z2392 15),Z3689⟩,⟨(R Z560 u79 79),Z1755,(R u120 Z2678 120),Z3883⟩,⟨Z922,Z1958,(R u122 (R u121 Z2977 121) 122),Z4004⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4118,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1205 u56 56),Z2257,Z3501⟩,⟨Z405,Z1547,(R Z2432 u79 79),Z3735⟩,⟨Z650,Z1796,(R u101 (R u85 Z2742 85) 101),Z3918⟩,⟨Z985,Z2009,(R (R Z3179 u58 58) u64 64),Z4026⟩⟩,⟨⟨⟨Z161,Z4136,Z161,Z161⟩,(R Z1309 u28 28),(R u37 Z2287 37),Z3546⟩,⟨Z473,(R u91 Z1597 91),(R (R Z2487 u110 110) u128 128),Z3784⟩,⟨(R u15 Z735 15),Z1841,Z2825,(R Z3937 u60 60)⟩,⟨(R u85 Z1061 85),(R u120 Z2049 120),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4081,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1112 85),(R (R Z2143 u44 44) u58 58),Z3351⟩,⟨⟨(R Z270 u5 5),Z4161,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 Z1446 92),Z2351,Z3652⟩,⟨(R u15 Z517 15),Z1726,(R (R Z2641 u113 113) u123 123),Z3861⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1906 37),(R (R u120 Z2911 120) u128 128),Z3992⟩⟩,⟨⟨⟨Z87,Z4105,Z87,Z87⟩,(R u85 Z1168 85),(R (R Z2217 u105 105) u123 123),Z3445⟩,⟨(R (R Z352 u69 69) u79 79),Z1517,Z2399,Z3708⟩,⟨(R (R Z589 u28 28) u44 44),Z1761,(R u120 Z2684 120),Z3899⟩,⟨Z936,(R u37 Z1962 37),(R u122 (R u121 Z2981 121) 122),Z4013⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4123,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1218 120),Z2262,Z3509⟩,⟨(R u65 Z434 65),Z1557,(R (R Z2456 u44 44) u64 64),Z3758⟩,⟨(R (R Z665 u69 69) u79 79),Z1801,(R Z2776 u56 56),Z3923⟩,⟨Z1008,Z2020,(R (R Z3184 u58 58) u64 64),(R Z4031 u60 60)⟩⟩,⟨⟨⟨Z176,Z4141,Z176,Z176⟩,(R Z1313 u58 58),Z2330,Z3568⟩,⟨Z477,(R (R Z1628 u28 28) u64 64),Z2554,Z3791⟩,⟨(R (R u15 Z746 15) u16 16),Z1865,(R u120 Z2837 120),Z3944⟩,⟨(R u85 Z1066 85),(R u120 Z2053 120),Z3317,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4086,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1131 21),Z2170,Z3380⟩,⟨Z288,(R (R Z1496 u89 89) u125 125),Z2383,Z3658⟩,⟨(R u15 Z530 15),Z1732,(R (R Z2646 u113 113) u123 123),Z3874⟩,⟨Z883,(R u37 Z1910 37),(R u57 Z2926 57),Z3996⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4109,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,(R (R Z2222 u105 105) u123 123),Z3452⟩,⟨(R Z374 u16 16),Z1532,Z2409,Z3715⟩,⟨(R u92 Z607 92),Z1770,(R u120 Z2691 120),Z3905⟩,⟨(R Z962 u27 27),(R u37 Z1974 37),(R u57 Z3106 57),Z4017⟩⟩,⟨⟨⟨Z150,Z4127,Z150,Z150⟩,(R u120 Z1227 120),Z2266,Z3515⟩,⟨Z460,(R u15 Z1569 15),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3763⟩,⟨(R Z694 u16 16),Z1814,(R u120 Z2792 120),Z3928⟩,⟨(R Z1014 u28 28),(R Z2032 u56 56),Z3231,Z4036⟩⟩,⟨⟨⟨Z182,Z4146,Z182,Z182⟩,(R u92 (R u91 Z1375 91) 92),Z2336,Z3614⟩,⟨Z486,Z1646,(R Z2563 u58 58),Z3813⟩,⟨Z814,Z1870,(R u120 Z2841 120),Z3951⟩,⟨Z1076,(R u120 Z2057 120),Z3322,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4073,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1083 21),(R u57 Z2080 57),Z3331⟩,⟨⟨Z191,Z4152,Z191,Z191⟩,(R u92 (R u91 Z1424 91) 92),Z2343,Z3619⟩,⟨Z503,(R u37 (R u1 Z1677 1) 37),(R Z2615 u59 59),Z3823⟩,⟨Z821,(R u101 Z1889 101),(R u120 Z2888 120),Z3960⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4097 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1143 21),(R (R Z2194 u44 44) u59 59),Z3412⟩,⟨(R u15 Z305 15),Z1510,(R u15 Z2389 15),Z3666⟩,⟨(R u91 Z548 91),Z1751,Z2663,Z3880⟩,⟨Z899,(R u101 Z1937 101),(R u122 (R u121 Z2974 121) 122),Z4001⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4115,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1194,Z2254,Z3462⟩,⟨Z402,Z1542,Z2420,Z3722⟩,⟨(R u15 Z621 15),Z1782,(R u37 (R u21 Z2719 21) 37),(R Z3915 u60 60)⟩,⟨Z972,(R u101 Z1997 101),Z3158,Z4023⟩⟩,⟨⟨⟨Z158,Z4133,Z158,Z158⟩,Z1288,Z2276,Z3525⟩,⟨Z470,(R u91 Z1586 91),(R (R Z2484 u110 110) u128 128),Z3780⟩,⟨(R Z719 u110 110),Z1837,Z2806,Z3933⟩,⟨(R u21 Z1052 21),(R u120 Z2045 120),(R Z3237 u59 59),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4078,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1106 85),(R (R Z2140 u44 44) u58 58),Z3339⟩,⟨⟨Z258,Z4158,Z258,Z258⟩,(R u92 (R u91 Z1428 91) 92),Z2347,Z3639⟩,⟨Z512,Z1712,(R Z2620 u59 59),Z3833⟩,⟨(R Z828 u79 79),(R u101 Z1898 101),(R u120 Z2908 120),Z3984⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4102,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),Z2203,Z3436⟩,⟨(R u15 Z320 15),Z1514,Z2394,Z3694⟩,⟨Z565,Z1756,(R u120 Z2679 120),Z3885⟩,⟨Z928,(R u37 Z1959 37),(R u122 (R u121 Z2978 121) 122),Z4008⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4119,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1206 u56 56),Z2258,Z3505⟩,⟨(R u1 Z417 1),Z1548,(R Z2433 u79 79),Z3742⟩,⟨Z651,Z1797,Z2753,Z3920⟩,⟨Z989,Z2011,(R (R Z3180 u58 58) u64 64),Z4027⟩⟩,⟨⟨⟨Z163,(R Z4138 u60 60),Z163,Z163⟩,(R (R Z1310 u28 28) u58 58),Z2299,Z3563⟩,⟨Z474,Z1606,(R u57 Z2490 57),Z3786⟩,⟨(R u15 Z736 15),(R Z1842 u44 44),Z2826,Z3938⟩,⟨(R u85 Z1062 85),Z2050,(R (R Z3261 u125 125) u128 128),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4082,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1128,(R u122 Z2157 122),Z3372⟩,⟨⟨(R Z272 u5 5),(R Z4165 u60 60),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1447,Z2353,Z3653⟩,⟨(R u15 Z519 15),Z1727,(R (R Z2642 u113 113) u123 123),Z3866⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1907 37),(R u57 Z2923 57),Z3993⟩⟩,⟨⟨⟨Z88,Z4106,Z88,Z88⟩,(R u85 Z1169 85),(R Z2218 u105 105),Z3446⟩,⟨Z353,Z1518,(R u15 Z2400 15),Z3710⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1762,(R u120 Z2685 120),Z3900⟩,⟨Z942,(R u37 Z1969 37),(R u122 (R u121 Z2982 121) 122),Z4014⟩⟩,⟨⟨⟨Z141,Z4124,Z141,Z141⟩,(R u120 Z1221 120),Z2263,Z3510⟩,⟨(R u65 Z443 65),(R u15 Z1561 15),(R (R Z2457 u16 16) u44 44),Z3759⟩,⟨(R (R Z670 u69 69) u79 79),Z1808,(R Z2777 u56 56),Z3925⟩,⟨(R Z1010 u28 28),Z2022,(R u122 Z3202 122),Z4032⟩⟩,⟨⟨⟨Z177,Z4142,Z177,Z177⟩,(R (R Z1314 u28 28) u58 58),Z2332,Z3569⟩,⟨Z478,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2557,Z3792⟩,⟨(R (R u15 Z747 15) u16 16),Z1866,(R u120 Z2838 120),Z3946⟩,⟨(R u85 Z1068 85),(R u120 Z2054 120),Z3318,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4087,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1132 21),Z2181,Z3384⟩,⟨Z291,Z1500,Z2385,Z3660⟩,⟨(R u91 Z541 91),Z1734,Z2647,Z3875⟩,⟨Z894,(R u37 Z1911 37),(R u57 Z2927 57),Z3997⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4111 u60 60),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1187,Z2250,Z3454⟩,⟨(R Z375 u16 16),Z1536,Z2411,Z3716⟩,⟨(R u92 Z611 92),Z1771,(R u120 Z2692 120),Z3906⟩,⟨(R u91 Z967 91),(R u101 Z1985 101),(R u57 Z3111 57),Z4019⟩⟩,⟨⟨⟨Z151,Z4128,Z151,Z151⟩,(R u120 Z1228 120),Z2267,Z3517⟩,⟨Z462,(R u15 Z1573 15),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3764⟩,⟨(R Z695 u16 16),Z1817,(R u120 Z2793 120),Z3929⟩,⟨(R Z1015 u28 28),(R Z2034 u56 56),(R (R Z3232 u59 59) u64 64),Z4037⟩⟩,⟨⟨⟨Z183,Z4147,Z183,Z183⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2339,Z3615⟩,⟨Z492,(R u92 Z1649 92),(R Z2565 u58 58),Z3816⟩,⟨Z816,(R u37 Z1873 37),(R u120 Z2842 120),Z3952⟩,⟨(R u21 Z1077 21),(R u57 Z2067 57),Z3323,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4074,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1086 21),Z2117,Z3333⟩,⟨⟨Z192,Z4153,Z192,Z192⟩,(R u92 (R u91 Z1425 91) 92),Z2344,Z3620⟩,⟨Z508,(R u37 (R u1 Z1678 1) 37),(R Z2616 u59 59),Z3824⟩,⟨Z822,(R u101 Z1891 101),(R u120 Z2897 120),Z3981⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4098 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1144 21),(R (R Z2195 u44 44) u59 59),Z3432⟩,⟨(R u15 Z308 15),Z1511,Z2390,Z3668⟩,⟨(R u91 Z554 91),Z1753,(R (R Z2672 u56 56) u60 60),Z3881⟩,⟨Z901,(R u101 Z1941 101),(R u122 (R u121 Z2975 121) 122),Z4002⟩⟩,⟨⟨⟨Z113,Z4116,Z113,Z113⟩,Z1196,Z2255,Z3467⟩,⟨Z403,Z1543,Z2425,Z3724⟩,⟨(R u15 Z622 15),Z1785,(R u37 (R u21 Z2720 21) 37),Z3916⟩,⟨(R u91 Z980 91),(R u101 Z1998 101),Z3166,Z4024⟩⟩,⟨⟨⟨Z159,Z4134,Z159,Z159⟩,Z1294,(R u37 Z2278 37),Z3539⟩,⟨Z471,Z1588,(R (R Z2485 u110 110) u128 128),Z3782⟩,⟨(R Z720 u110 110),(R Z1839 u44 44),Z2823,Z3934⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2046,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4079,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1109 85),(R (R Z2141 u44 44) u58 58),Z3340⟩,⟨⟨Z261,Z4159,Z261,Z261⟩,(R u92 (R u91 Z1429 91) 92),Z2348,Z3641⟩,⟨(R u15 Z513 15),Z1723,Z2630,Z3835⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),(R (R u120 Z2909 120) u128 128),Z3987⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4103,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1159 85),Z2205,Z3437⟩,⟨(R Z323 u5 5),Z1515,(R u15 Z2395 15),Z3696⟩,⟨(R (R Z586 u16 16) u28 28),Z1757,(R u120 Z2680 120),Z3886⟩,⟨Z930,(R u37 Z1960 37),(R u122 (R u121 Z2979 121) 122),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4121 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1215 120),Z2259,Z3506⟩,⟨(R u1 Z421 1),Z1553,(R Z2434 u79 79),Z3746⟩,⟨Z654,Z1799,Z2770,Z3921⟩,⟨Z992,Z2016,(R (R Z3181 u58 58) u64 64),Z4028⟩⟩,⟨⟨⟨Z164,Z4139,Z164,Z164⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2317 101),Z3564⟩,⟨Z475,Z1608,Z2541,Z3787⟩,⟨(R u15 Z737 15),(R Z1843 u44 44),(R Z2829 u56 56),Z3939⟩,⟨(R u85 Z1064 85),(R u120 Z2051 120),(R (R Z3262 u123 123) u128 128),(R Z4047 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4083,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,(R u122 Z2159 122),Z3375⟩,⟨⟨Z284,(R Z4166 u60 60),Z284,Z284⟩,(R u85 Z1481 85),Z2354,Z3654⟩,⟨Z521,Z1728,(R (R Z2644 u113 113) u123 123),Z3868⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1908 37),(R u57 Z2924 57),Z3994⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4107,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1170 85),(R (R Z2219 u105 105) u123 123),Z3449⟩,⟨Z369,Z1519,(R u15 Z2401 15),Z3712⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1763,(R u120 Z2686 120),Z3901⟩,⟨Z943,(R u37 Z1970 37),(R u122 (R u92 Z3093 92) 122),Z4015⟩⟩,⟨⟨⟨Z146,Z4125,Z146,Z146⟩,(R u120 Z1223 120),Z2264,Z3512⟩,⟨(R (R Z455 u89 89) u105 105),Z1562,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3760⟩,⟨Z671,Z1811,(R u120 Z2790 120),Z3926⟩,⟨(R Z1011 u28 28),Z2026,(R (R (R Z3208 u110 110) u125 125) u128 128),Z4033⟩⟩,⟨⟨⟨Z179,Z4143,Z179,Z179⟩,(R u92 (R u91 Z1372 91) 92),Z2333,Z3570⟩,⟨Z479,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2560,Z3800⟩,⟨(R (R u15 Z748 15) u16 16),Z1867,(R u120 Z2839 120),Z3949⟩,⟨(R u85 Z1069 85),Z2055,Z3319,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4088,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1133 21),Z2188,Z3395⟩,⟨Z293,Z1501,(R u15 Z2386 15),Z3661⟩,⟨Z542,Z1735,Z2650,Z3876⟩,⟨Z896,(R u37 Z1913 37),(R u57 Z2928 57),Z3998⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4112,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1188,Z2251,Z3456⟩,⟨(R Z378 u16 16),Z1539,Z2413,Z3718⟩,⟨Z613,Z1773,Z2697,Z3907⟩,⟨Z969,(R u101 Z1986 101),(R u57 Z3112 57),Z4020⟩⟩,⟨⟨⟨Z155,(R Z4130 u60 60),Z155,Z155⟩,Z1229,Z2268,Z3519⟩,⟨Z463,(R u91 Z1580 91),Z2470,Z3775⟩,⟨(R Z697 u16 16),Z1818,(R u120 Z2794 120),Z3930⟩,⟨Z1038,(R Z2035 u56 56),(R (R Z3233 u59 59) u64 64),Z4038⟩⟩,⟨⟨⟨Z185,Z4148,Z185,Z185⟩,(R u92 (R u91 Z1421 91) 92),Z2340,Z3616⟩,⟨Z496,(R Z1656 u128 128),(R Z2567 u58 58),Z3817⟩,⟨Z817,(R u37 Z1875 37),Z2849,Z3953⟩,⟨(R u21 Z1078 21),(R u57 Z2070 57),Z3325,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4076 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),Z2135,Z3334⟩,⟨⟨Z193,(R Z4156 u60 60),Z193,Z193⟩,(R u92 (R u91 Z1426 91) 92),Z2345,Z3632⟩,⟨Z509,(R u101 (R u65 Z1692 65) 101),(R Z2618 u59 59),Z3825⟩,⟨Z823,(R u101 Z1895 101),(R (R u120 Z2906 120) u128 128),Z3982⟩⟩,⟨⟨⟨Z61,Z4099,Z61,Z61⟩,(R u21 Z1145 21),(R Z2196 u59 59),Z3433⟩,⟨(R u15 Z309 15),Z1512,(R u15 Z2391 15),Z3670⟩,⟨(R u91 Z558 91),Z1754,(R u120 Z2674 120),Z3882⟩,⟨Z903,(R Z1957 u110 110),(R u122 (R u121 Z2976 121) 122),Z4003⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4117,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1199,Z2256,Z3500⟩,⟨Z404,Z1546,(R Z2431 u79 79),Z3733⟩,⟨(R Z643 u5 5),Z1791,(R u101 (R u85 Z2736 85) 101),Z3917⟩,⟨(R u91 Z982 91),(R u101 Z1999 101),Z3178,Z4025⟩⟩,⟨⟨⟨Z160,Z4135,Z160,Z160⟩,Z1305,(R u37 Z2285 37),Z3545⟩,⟨Z472,(R u91 Z1592 91),(R Z2486 u128 128),Z3783⟩,⟨(R Z723 u110 110),(R Z1840 u44 44),Z2824,Z3935⟩,⟨(R u85 Z1060 85),Z2048,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4080,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1111 85),(R Z2142 u58 58),Z3341⟩,⟨⟨Z262,Z4160,Z262,Z262⟩,(R u92 (R u91 Z1430 91) 92),Z2349,Z3651⟩,⟨Z516,Z1724,Z2639,Z3854⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,(R (R u120 Z2910 120) u128 128),Z3988⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4104,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1167 85),Z2214,Z3439⟩,⟨(R (R Z347 u69 69) u79 79),Z1516,(R u15 Z2398 15),Z3707⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1759,Z2683,Z3895⟩,⟨Z931,(R u37 Z1961 37),(R u122 (R u121 Z2980 121) 122),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4122,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1217 120),Z2260,Z3508⟩,⟨Z429,(R u15 Z1556 15),Z2435,Z3756⟩,⟨Z663,Z1800,Z2771,Z3922⟩,⟨Z995,Z2018,(R Z3183 u58 58),Z4029⟩⟩,⟨⟨⟨Z174,Z4140,Z174,Z174⟩,(R (R Z1312 u28 28) u58 58),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3566⟩,⟨Z476,(R (R Z1627 u16 16) u28 28),Z2547,Z3789⟩,⟨(R u15 Z743 15),(R Z1844 u44 44),(R Z2830 u56 56),Z3943⟩,⟨(R u85 Z1065 85),Z2052,(R (R Z3263 u123 123) u125 125),Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4084,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1130 21),(R (R Z2165 u105 105) u110 110),Z3378⟩,⟨⟨Z287,Z4167,Z287,Z287⟩,(R u85 Z1487 85),Z2382,Z3656⟩,⟨(R u15 Z525 15),Z1729,(R Z2645 u123 123),Z3873⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1909 37),(R u57 Z2925 57),Z3995⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4108,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1171 85),(R (R Z2220 u105 105) u123 123),Z3451⟩,⟨Z372,Z1529,(R u15 Z2402 15),Z3713⟩,⟨(R u92 Z603 92),Z1765,(R u120 Z2690 120),Z3903⟩,⟨Z946,(R u37 Z1972 37),(R u122 (R u92 Z3094 92) 122),Z4016⟩⟩,⟨⟨⟨Z149,Z4126,Z149,Z149⟩,(R u120 Z1224 120),Z2265,Z3514⟩,⟨Z459,(R u15 Z1563 15),(R (R Z2459 u16 16) u64 64),Z3762⟩,⟨Z678,Z1813,(R u120 Z2791 120),Z3927⟩,⟨(R Z1013 u28 28),Z2029,Z3211,Z4035⟩⟩,⟨⟨⟨Z180,(R Z4145 u60 60),Z180,Z180⟩,(R u92 (R u91 Z1373 91) 92),Z2335,Z3613⟩,⟨Z481,(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2562 u58 58),Z3810⟩,⟨(R (R u15 Z749 15) u16 16),Z1869,(R u120 Z2840 120),Z3950⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 Z2056 120),Z3321,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4089,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1140 21),(R (R Z2191 u44 44) u59 59),Z3399⟩,⟨(R Z296 u69 69),Z1504,Z2387,Z3663⟩,⟨(R u91 Z546 91),Z1749,Z2651,Z3878⟩,⟨Z897,(R u37 Z1915 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3999⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4113,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1190,Z2252,Z3458⟩,⟨Z396,Z1540,Z2414,Z3719⟩,⟨Z618,Z1774,(R u37 (R u21 Z2710 21) 37),Z3908⟩,⟨(R u91 Z970 91),(R u101 Z1995 101),(R u57 Z3117 57),Z4021⟩⟩,⟨⟨⟨Z156,Z4131,Z156,Z156⟩,(R u57 Z1242 57),Z2269,Z3521⟩,⟨Z465,Z1583,(R (R Z2482 u110 110) u128 128),Z3776⟩,⟨Z700,Z1824,(R u120 Z2795 120),Z3931⟩,⟨(R u21 Z1044 21),Z2042,(R (R Z3234 u59 59) u64 64),Z4039⟩⟩,⟨⟨⟨Z187,Z4149,Z187,Z187⟩,(R u92 (R u91 Z1422 91) 92),Z2341,Z3617⟩,⟨Z498,(R u37 (R u1 Z1666 1) 37),(R Z2590 u113 113),Z3820⟩,⟨Z818,(R u37 Z1879 37),Z2858,(R Z3958 u60 60)⟩,⟨(R u21 Z1080 21),(R u57 Z2074 57),Z3327,Z4071⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
