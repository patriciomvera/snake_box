import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 57349) (lf 57349)) (lf 88859811120685952352403462) (lf 14027399305) (lf 57731273498665)) (node (node (lf 7379454313395251101828) (lf 14227767331) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906218125) (lf 123709085573321) (lf 60480388137040)) (node (node (lf 12147990677) (lf 1925315) (lf 12147990677) (lf 12147990677)) (lf 1499191) (lf 6241869851) (lf 68727732019293)) (node (lf 52229017165851) (lf 17114325179) (lf 140202699579599) (lf 3293467))) (node (node (node (lf 2483200005) (lf 117657408552976) (lf 2483200005) (lf 2483200005)) (lf 31338833174565) (lf 1794243) (lf 128108474212521)) (node (node (lf 113810124972175) (lf 123156577386536) (lf 113810124972175) (lf 113810124972175)) (lf 16040468655) (lf 14698602707) (lf 2056439)) (node (node (lf 10256777031044682629126) (lf 17047289982) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1107989974220062870) (lf 53332555767885) (lf 69827176415294)) (node (lf 999903581552459918) (lf 2105535) (lf 17248821457) (lf 3326247))) (node (node (node (lf 4764803079) (lf 116558702215196) (lf 4764803079) (lf 4764803079)) (lf 1044931881915957412) (lf 14832738501) (lf 8389501029)) (node (node (lf 792713258540826760) (lf 126455917625396) (lf 792713258540826760) (lf 792713258540826760)) (lf 11879702697) (lf 51682885648454) (lf 16980549813)) (node (node (lf 1237141) (lf 138552827412566) (lf 1237141) (lf 1237141)) (lf 12550824091) (lf 139103322218653) (lf 1157564759124410592)) (node (lf 55528357437477) (lf 11953868503918561476612) (lf 130307766132901) (lf 3350935))) (node (node (node (lf 22541129293829) (lf 13423067166) (lf 22541129293829) (lf 22541129293829)) (lf 128655344124076) (lf 7449731087) (lf 7449927727)) (node (node (lf 1220629) (lf 136351656640566) (lf 1220629) (lf 1220629)) (lf 12282405043) (lf 16711868617) (lf 1153058410315284712)) (node (node (lf 102814874558611) (lf 15772467302) (lf 102814874558611) (lf 102814874558611)) (lf 1135009372759752860) (lf 69825498701903) (lf 3244301)) (node (lf 125906229502117) (lf 12027664488512300269574) (lf 468430992672604198) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (lf 100616656707719) (lf 876621) (lf 8121032805)) (node (node (lf 86321394720901) (lf 15435874339) (lf 86321394720901) (lf 86321394720901)) (lf 3288719375) (lf 123709085524113) (lf 1007715)) (node (node (lf 14295670933) (lf 16913031292) (lf 14295670933) (lf 14295670933)) (lf 30239992635415) (lf 4501428942933745877018) (lf 68727664902236)) (node (lf 52231030448159) (lf 12819226783) (lf 8265145767599913156766) (lf 3244321))) (node (node (node (lf 11074084997) (lf 15771762704) (lf 11074084997) (lf 11074084997)) (lf 3837174995301750325284) (lf 5436448837) (lf 1117020816129196200)) (node (node (lf 113811198828687) (lf 15771959336) (lf 113811198828687) (lf 113811198828687)) (lf 12819226767) (lf 51132995624981) (lf 2056419)) (node (node (lf 10671546503) (lf 126458065109076) (lf 10671546503) (lf 10671546503)) (lf 66524279136297) (lf 53332555702301) (lf 9445881521099734106302)) (node (lf 53328528793617) (lf 1597507) (lf 15504023779) (lf 3260715))) (node (node (node (lf 4765048839) (lf 126454307012636) (lf 4765048839) (lf 4765048839)) (lf 385069) (lf 14832738445) (lf 68726792429645)) (node (node (lf 936845489248256136) (lf 138550545711156) (lf 936845489248256136) (lf 936845489248256136)) (lf 97318390276241) (lf 14430134423) (lf 9298276040562678857908)) (node (node (lf 17044376608787) (lf 15033262176) (lf 17044376608787) (lf 17044376608787)) (lf 2072763) (lf 139103053652125) (lf 3227907)) (node (lf 55528894341157) (lf 125907571875973) (lf 8707908163813707907236) (lf 3342661))) (node (node (node (lf 11342520455) (lf 125354929586206) (lf 11342520455) (lf 11342520455)) (lf 3020201997) (lf 14027448463) (lf 110621361574202983892762670)) (node (node (lf 29139004465157) (lf 1638595) (lf 29139004465157) (lf 29139004465157)) (lf 12282388627) (lf 1843413) (lf 8389615675)) (node (node (lf 981886983952621714) (lf 16643981419) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216705567) (lf 52232909938719) (lf 3178773)) (node (lf 1026915284316102788) (lf 127007083520135) (lf 128108608413863) (lf 3277149)))) (node (node (node (node (lf 1597575) (lf 85771570872336) (lf 1597575) (lf 1597575)) (lf 127005875364007) (lf 12175328519692063703106) (lf 136904835916005)) (node (node (lf 774704907479523460) (lf 17046683683) (lf 774704907479523460) (lf 774704907479523460)) (lf 7449468967) (lf 1728595) (lf 811059)) (node (node (lf 1237015) (lf 14362935382) (lf 1237015) (lf 1237015)) (lf 252231819058266134) (lf 16846119067) (lf 16980484317)) (node (lf 34636696838159) (lf 140200551866551) (lf 53332555735073) (lf 3227941))) (node (node (node (lf 13221601413) (lf 86871887822876) (lf 13221601413) (lf 13221601413)) (lf 3837174995301750308872) (lf 7315497029) (lf 909419)) (node (node (lf 1187857) (lf 100067638165556) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 46734747664404) (lf 1859763)) (node (node (lf 14429642887) (lf 138552693194836) (lf 14429642887) (lf 14429642887)) (lf 8254906427) (lf 68725718556701) (lf 9408965512754617893054)) (node (lf 1297089471455674384) (lf 811075) (lf 59930162520101) (lf 3326257))) (node (node (node (lf 11208351879) (lf 138548935098396) (lf 11208351879) (lf 11208351879)) (lf 876603) (lf 5436465223) (lf 139104127590605)) (node (node (lf 3422724115) (lf 13423263798) (lf 3422724115) (lf 3422724115)) (lf 1466419) (lf 16577650839) (lf 17114783975)) (node (node (lf 10404224882845128286226) (lf 139653010145376) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1482909) (lf 9298167940976408625308) (lf 3318163)) (node (lf 88255274414894044026257412) (lf 125908377182341) (lf 1892455) (lf 3260743))) (node (node (node (lf 110510650499205) (lf 136350046027806) (lf 110510650499205) (lf 110510650499205)) (lf 11879686309) (lf 16040845519) (lf 140203773255855)) (node (node (lf 10182836931262867980292) (lf 14362894422) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 30789882757140) (lf 1843401) (lf 114248139091603012690067514)) (node (node (lf 51129505521685) (lf 17046683755) (lf 51129505521685) (lf 51129505521685)) (lf 69823216607263) (lf 105785658228184424664121374) (lf 3211543)) (node (lf 56628003282983) (lf 7896134315035445444742) (lf 9076870068535266394278) (lf 3318163)))) (node (node (node (node (lf 1409359877) (lf 100065222246416) (lf 1409359877) (lf 1409359877)) (lf 1035923583082487942) (lf 1925325) (lf 136904835915945)) (node (node (lf 9961593105864873598982) (lf 13087604776) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4058562945784431820814) (lf 6107619411) (lf 2056437)) (node (node (lf 47830836371463) (lf 1638507) (lf 47830836371463) (lf 47830836371463)) (lf 855784546461073558) (lf 68725987057755) (lf 69827243532351)) (node (lf 3468267126628559306766) (lf 140200551833759) (lf 53332622835744) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 100066027552796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104447402121) (lf 7315496973) (lf 1958123)) (node (node (lf 1771031555610981269512) (lf 116560312827956) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 26941055115281) (lf 1761367) (lf 16712114405)) (node (node (lf 100615985488007) (lf 126458199326806) (lf 100615985488007) (lf 100615985488007)) (lf 1564859) (lf 139103053766869) (lf 17249067233)) (node (lf 417827) (lf 1859779) (lf 486445941139456068) (lf 3244351))) (node (node (node (lf 13356032135) (lf 98966650126366) (lf 13356032135) (lf 13356032135)) (lf 1925293) (lf 7449731143) (lf 1135037413930401964)) (node (node (lf 10403094675) (lf 125356540198966) (lf 10403094675) (lf 10403094675)) (lf 3959873587) (lf 16711868629) (lf 16577781943)) (node (node (lf 10404369013426501148690) (lf 136354743648356) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 2072733) (lf 53332690034719) (lf 3211529)) (node (lf 99517145063557) (lf 1630279) (lf 56631493189671) (lf 3195211))) (node (node (node (lf 11342585993) (lf 12080021539) (lf 11342585993) (lf 11342585993)) (lf 11611185293) (lf 6510223439) (lf 7449976913)) (node (node (lf 14295408787) (lf 15302418532) (lf 14295408787) (lf 14295408787)) (lf 12148170917) (lf 1794139) (lf 17114816731)) (node (node (lf 414348759850450956) (lf 139654889193596) (lf 414348759850450956) (lf 414348759850450956)) (lf 11732696719070832476190) (lf 140202833862815) (lf 3326231)) (node (lf 56628540203047) (lf 13490512009) (lf 9076870067985174806694) (lf 3228003))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (lf 100617059377319) (lf 15638012041) (lf 8121032807)) (node (node (lf 1155085) (lf 14362001443) (lf 1155085) (lf 1155085)) (lf 1433647) (lf 114912858284177) (lf 60480388137008)) (node (node (lf 14295474325) (lf 16643981379) (lf 14295474325) (lf 14295474325)) (lf 31339772796951) (lf 6376087635) (lf 68727664902236)) (node (lf 18144022421519) (lf 12819292335) (lf 140202699579551) (lf 3326235))) (node (node (node (lf 4630683653) (lf 123154966773776) (lf 4630683653) (lf 4630683653)) (lf 22542605918217) (lf 1925339) (lf 136904835670185)) (node (node (lf 113811198713999) (lf 125355600674856) (lf 113811198713999) (lf 113811198713999)) (lf 12819226791) (lf 14430134419) (lf 2023651)) (node (node (lf 10671546515) (lf 117661971955796) (lf 10671546515) (lf 10671546515)) (lf 9076653868811560468630) (lf 68725987057749) (lf 69826371108926)) (node (lf 999903581552427150) (lf 17248542897) (lf 1153045214564942032) (lf 3162411))) (node (node (node (lf 4764852231) (lf 117658213859356) (lf 4764852231) (lf 4764852231)) (lf 1044928033423917192) (lf 15906480325) (lf 7315693613)) (node (node (lf 936828446616682632) (lf 12080472116) (lf 936828446616682632) (lf 936828446616682632)) (lf 97318524493969) (lf 51682885648406) (lf 16443547861)) (node (node (lf 1237129) (lf 139652339056726) (lf 1237129) (lf 1237129)) (lf 16845856923) (lf 139103053717709) (lf 3162371)) (node (lf 29139809902597) (lf 11953940561512599404548) (lf 128108474179749) (lf 3178821))) (node (node (node (lf 1188959098322862084) (lf 116558836432926) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1417261) (lf 14027448519) (lf 8523735119)) (node (node (lf 29139004465171) (lf 138550679928886) (lf 29139004465171) (lf 29139004465171)) (lf 12550840499) (lf 1761481) (lf 2056315)) (node (node (lf 120407194820755) (lf 136354877866086) (lf 120407194820755) (lf 120407194820755)) (lf 1564735) (lf 53332689936415) (lf 3326221)) (node (lf 125905692565637) (lf 12027736546106338197510) (lf 495453140528185382) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (lf 127005875314855) (lf 745551) (lf 7047258153)) (node (node (lf 95117487743109) (lf 1925155) (lf 95117487743109) (lf 95117487743109)) (lf 7449485359) (lf 1008921229322191048) (lf 1007699)) (node (node (lf 117110136348821) (lf 17046683715) (lf 117110136348821) (lf 117110136348821)) (lf 34638307581975) (lf 14967087323) (lf 8389492828)) (node (lf 17044242358287) (lf 17114325167) (lf 1843297) (lf 3326241))) (node (node (node (lf 13221568645) (lf 136349106503696) (lf 13221568645) (lf 13221568645)) (lf 3837138962656239321096) (lf 6241787981) (lf 1117020815994978472)) (node (node (lf 927828394321764486) (lf 136350717116456) (lf 927828394321764486) (lf 927828394321764486)) (lf 16040583343) (lf 51132995510293) (lf 2056403)) (node (node (lf 12282224791) (lf 14227955796) (lf 12282224791) (lf 12282224791)) (lf 66524279119913) (lf 68725987057693) (lf 9445881521099733975230)) (node (lf 53328528777233) (lf 565315) (lf 1053968771944571074) (lf 3309867))) (node (node (node (lf 11208302727) (lf 10469859356) (lf 11208302727) (lf 11208302727)) (lf 483373) (lf 15906480269) (lf 68726792429613)) (node (node (lf 936845489248239752) (lf 139650057355316) (lf 936845489248239752) (lf 936845489248239752)) (lf 11879686289) (lf 14967038151) (lf 17114800375)) (node (node (lf 32437673631771) (lf 15772418144) (lf 32437673631771) (lf 32437673631771)) (lf 12550840477) (lf 8265136760400524181660) (lf 3252619)) (node (lf 55528894275589) (lf 125908377247941) (lf 9003056068993060733092) (lf 3162439))) (node (node (node (lf 13490004103) (lf 126454441230366) (lf 13490004103) (lf 13490004103)) (lf 7315234853) (lf 14966972615) (lf 140203773452495)) (node (node (lf 46731190509573) (lf 14227767363) (lf 46731190509573) (lf 46731190509573)) (lf 1482805) (lf 1745097) (lf 8523833435)) (node (node (lf 1286173) (lf 16644923512) (lf 1286173) (lf 1286173)) (lf 34638307647519) (lf 69825364418639) (lf 3227925)) (node (lf 1026919682631049348) (lf 127008023109831) (lf 131407143297191) (lf 3342685)))) (node (node (node (node (lf 1597587) (lf 86871082516496) (lf 1597587) (lf 1597587)) (lf 127005338427527) (lf 1695949) (lf 128108608659657)) (node (node (lf 918828892453707908) (lf 98967321215016) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228243471) (lf 5839167571) (lf 679987)) (node (node (lf 47830836371475) (lf 15034024032) (lf 47830836371475) (lf 47830836371475)) (lf 279253966913847318) (lf 9224371956933029675162) (lf 9445872513900345131228)) (node (lf 52231030431767) (lf 140200551866527) (lf 53332622934096) (lf 3260709))) (node (node (node (lf 11074183301) (lf 10469269532) (lf 11074183301) (lf 11074183301)) (lf 97318121824421) (lf 5167947789) (lf 876643)) (node (node (lf 44531361898505) (lf 12080144436) (lf 44531361898505) (lf 44531361898505)) (lf 26941189333009) (lf 50583239688212) (lf 1728691)) (node (node (lf 14429905047) (lf 139652204838996) (lf 14429905047) (lf 14429905047)) (lf 3959840795) (lf 105181121531399715726917660) (lf 141304359002337)) (node (lf 1297089471455658000) (lf 1614019) (lf 55531981545509) (lf 3277107))) (node (node (node (lf 13355835527) (lf 139648446742556) (lf 13355835527) (lf 13355835527)) (lf 10994736881380318609442) (lf 6376005711) (lf 130307497500845)) (node (node (lf 1812127763) (lf 116560447045686) (lf 1812127763) (lf 1812127763)) (lf 3691421747) (lf 122609976533143) (lf 17114783959)) (node (node (lf 10404368998033204142098) (lf 126459138850916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 2072757) (lf 1826911) (lf 3326211)) (node (lf 99517413531813) (lf 7822338331541218279556) (lf 61029942616135) (lf 3293511))) (node (node (node (lf 11342520453) (lf 138549069316126) (lf 11342520453) (lf 11342520453)) (lf 1450157) (lf 14966972559) (lf 1076488969238724782)) (node (node (lf 10182981046450943836164) (lf 15033172035) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 252230719546621972) (lf 2040033) (lf 17114833147)) (node (node (lf 51129237020685) (lf 17047576702) (lf 51129237020685) (lf 51129237020685)) (lf 11732412989545260630046) (lf 140202833862875) (lf 3227927)) (node (lf 30239321546759) (lf 8486430125394151096454) (lf 8781695141208057757862) (lf 3342687)))) (node (node (node (node (lf 4630585349) (lf 13087408144) (lf 4630585349) (lf 4630585349)) (lf 1035927981531652230) (lf 1695939) (lf 128108608430249)) (node (node (lf 87420906365063) (lf 13423149096) (lf 87420906365063) (lf 87420906365063)) (lf 11879702695) (lf 5839151123) (lf 2007267)) (node (node (lf 47832447049751) (lf 1925320) (lf 47832447049751) (lf 47832447049751)) (lf 1107989974220161190) (lf 53332555816989) (lf 69826438225983)) (node (lf 855771350710796430) (lf 140200551768223) (lf 53332488618016) (lf 3227943))) (node (node (node (lf 1105927) (lf 10469531676) (lf 1105927) (lf 1105927)) (lf 128104984289445) (lf 14027432133) (lf 1925347)) (node (node (lf 2951695233922430500872) (lf 117659824472116) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 3288703017) (lf 52232641470487) (lf 16712114357)) (node (node (lf 118209782210711) (lf 14362173526) (lf 118209782210711) (lf 118209782210711)) (lf 1532083) (lf 121510733455517) (lf 17249050873)) (node (lf 811043) (lf 1613893) (lf 486445941139456036) (lf 3277119))) (node (node (node (lf 7305658333200028598407) (lf 100066161770526) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532079) (lf 5302181903) (lf 1957999)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 1761493) (lf 16577650871)) (node (node (lf 87421711769747) (lf 138553766936676) (lf 87421711769747) (lf 87421711769747)) (lf 12148121757) (lf 53332690001999) (lf 3227913)) (node (lf 125906229469349) (lf 56630687948871) (lf 61029808136231) (lf 3244363))) (node (node (node (lf 13490069641) (lf 12214255651) (lf 13490069641) (lf 13490069641)) (lf 15906218149) (lf 6510223437) (lf 7449976881)) (node (node (lf 117108525670547) (lf 15435874371) (lf 117108525670547) (lf 117108525670547)) (lf 12148170901) (lf 6376104027) (lf 17114816699)) (node (lf 10537361557) (lf 11732696719070564040734) (lf 140202699612375) (lf 3195163)) (node (lf 56628540137479) (lf 14027399365) (lf 1908841) (lf 3309923))))) (node (node (node (node (node (lf 155655) (lf 3309935) (lf 155655) (lf 155655)) (lf 96218610196615) (lf 647245) (lf 7047274537)) (node (node (lf 9887797121270329483268) (lf 15033172003) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719399) (lf 123709085556937) (lf 60480119504944)) (node (node (lf 12147925125) (lf 16644595832) (lf 12147925125) (lf 12147925125)) (lf 34638441930775) (lf 8255168603) (lf 8389607532)) (node (lf 34636831121431) (lf 12819292319) (lf 140202699514015) (lf 3178785))) (node (node (node (lf 4630814725) (lf 125353990062096) (lf 4630814725) (lf 4630814725)) (lf 31339370061863) (lf 1053962173398220994) (lf 1117020816129425608)) (node (node (lf 96217938911367) (lf 126455112319016) (lf 96217938911367) (lf 96217938911367)) (lf 11745419407) (lf 8043744303020015894674) (lf 2023635)) (node (node (lf 12282159251) (lf 123159530176596) (lf 12282159251) (lf 12282159251)) (lf 31339772813353) (lf 53332555767837) (lf 141304358887615)) (node (lf 18144022470673) (lf 2105521) (lf 6913040483) (lf 3195179))) (node (node (node (lf 2617434119) (lf 123155772080156) (lf 2617434119) (lf 2617434119)) (lf 1044931881915957384) (lf 13758931085) (lf 8389501005)) (node (node (lf 7674638247921714299016) (lf 15772057652) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702673) (lf 47834259308566) (lf 16443547829)) (node (node (lf 1220745) (lf 125359358771296) (lf 1220745) (lf 1220745)) (lf 1532085) (lf 121510330736797) (lf 3187075)) (node (lf 55528894308389) (lf 125907840344261) (lf 9003074085041039229124) (lf 3227973))) (node (node (node (lf 1188972292462395396) (lf 117658348077086) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 3288703013) (lf 14966989007) (lf 8523735087)) (node (node (lf 46731190509587) (lf 139650191573046) (lf 46731190509587) (lf 46731190509587)) (lf 12148170899) (lf 2040023) (lf 8523849851)) (node (node (lf 981886983952629915) (lf 138553901154406) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638576148511) (lf 69825498701855) (lf 3211535)) (node (lf 125906229436549) (lf 127007486189767) (lf 131407277777123) (lf 3342673)))) (node (node (node (node (lf 1597573) (lf 3277179) (lf 1597573) (lf 1597573)) (lf 127004935774343) (lf 876623) (lf 66527500738601)) (node (node (lf 95118293082253) (lf 16643981347) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 1008921229322158224) (lf 1007667)) (node (node (lf 117110136283269) (lf 17047249022) (lf 117110136283269) (lf 117110136283269)) (lf 279253966913945638) (lf 14832853147) (lf 16980599021)) (node (lf 34636696870935) (lf 17114325151) (lf 53332690051153) (lf 3178789))) (node (node (node (lf 10000375941) (lf 138548129792016) (lf 10000375941) (lf 10000375941)) (lf 3837174991453258285064) (lf 7315529805) (lf 1925227)) (node (node (lf 927837190414786694) (lf 138549740404776) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452239) (lf 50583239802948) (lf 2056371)) (node (node (lf 14429708439) (lf 15772319828) (lf 14429708439) (lf 14429708439)) (lf 4228341811) (lf 68725718556749) (lf 9445881521099197104318)) (node (lf 1297054836638056464) (lf 581699) (lf 1876069) (lf 3326251))) (node (node (node (lf 13355786375) (lf 15771861020) (lf 13355786375) (lf 13355786375)) (lf 483375) (lf 8707854109071898083468) (lf 68726792233005)) (node (node (lf 1204243) (lf 12214362166) (lf 1204243) (lf 1204243)) (lf 11879653521) (lf 14967038103) (lf 16712130791)) (node (node (lf 50029859676187) (lf 136354475212896) (lf 50029859676187) (lf 50029859676187)) (lf 16980074677) (lf 9298167940976811344028) (lf 3260675)) (node (lf 88253503491431971867082756) (lf 117111747289221) (lf 9003074083391570215076) (lf 3211591))) (node (node (node (lf 110512261111943) (lf 10604077086) (lf 110512261111943) (lf 110512261111943)) (lf 7315234829) (lf 16040714439) (lf 140203773452463)) (node (node (lf 46732801187861) (lf 14228676692) (lf 46732801187861) (lf 46732801187861)) (lf 29140480991253) (lf 2040021) (lf 8523833403)) (node (node (lf 18143888236565) (lf 16912449643) (lf 18143888236565) (lf 18143888236565)) (lf 69823216672815) (lf 52232641437727) (lf 3277077)) (node (lf 1368103) (lf 118211393151111) (lf 135805189808295) (lf 3211615)))) (node (node (node (node (lf 106662426886276) (lf 92368640737296) (lf 106662426886276) (lf 106662426886276)) (lf 127005875298439) (lf 1679555) (lf 128108608659625)) (node (node (lf 25840603766799) (lf 100066832859176) (lf 25840603766799) (lf 25840603766799)) (lf 7449600047) (lf 6107603027) (lf 67076786634802)) (node (node (lf 47832446984211) (lf 15302459492) (lf 47832446984211) (lf 47832446984211)) (lf 100617327796375) (lf 1810525) (lf 2089087)) (node (lf 52231030431759) (lf 105015642808479) (lf 436900847076114464) (lf 3309861))) (node (node (node (lf 13221666949) (lf 92369446043676) (lf 13221666949) (lf 13221666949)) (lf 92919941079177) (lf 7315628109) (lf 1007723)) (node (node (lf 26940249612297) (lf 13087703092) (lf 26940249612297) (lf 26940249612297)) (lf 3288719401) (lf 14832804037) (lf 9224480056518695862450)) (node (node (lf 100615985488019) (lf 123159664394326) (lf 100615985488019) (lf 100615985488019)) (lf 8254873627) (lf 105181121517887267174711324) (lf 17249067261)) (node (lf 303139) (lf 1630403) (lf 59930430971973) (lf 3309875))) (node (node (node (lf 11208417415) (lf 10603487262) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 7449747535) (lf 1135037413930598572)) (node (node (lf 3422740499) (lf 117659958689846) (lf 3422740499) (lf 3422740499)) (lf 3959857203) (lf 9076798001593970114710) (lf 17114783927)) (node (node (lf 10404369013426501156891) (lf 15301697636) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1417373) (lf 53332690034775) (lf 3350935)) (node (lf 95119098552453) (lf 8412634141899923931268) (lf 57731273252903) (lf 3342663))) (node (node (node (lf 13490004101) (lf 139648580960286) (lf 13490004101) (lf 13490004101)) (lf 15906250925) (lf 16040714383) (lf 1144045712696787118)) (node (node (lf 10537312403) (lf 15033983072) (lf 10537312403) (lf 10537312403)) (lf 29140413874196) (lf 2040009) (lf 16980599003)) (node (node (lf 144131132739452940) (lf 138555109113976) (lf 144131132739452940) (lf 144131132739452940)) (lf 11732696719070832541742) (lf 123710025195679) (lf 3277079)) (node (lf 56628540153895) (lf 13490512069) (lf 9076843046387410583718) (lf 3162467)))) (node (node (node (node (lf 1409392645) (lf 13422952464) (lf 1409392645) (lf 1409392645)) (lf 1384489) (lf 1794255) (lf 136904835899593)) (node (node (lf 96216999387271) (lf 116559507521576) (lf 96216999387271) (lf 96216999387271)) (lf 12819243183) (lf 14698586323) (lf 2007251)) (node (node (lf 47832446984199) (lf 16644636792) (lf 47832446984199) (lf 47832446984199)) (lf 1107989974220161174) (lf 68725718605909) (lf 69827176546398)) (node (lf 999886538786652302) (lf 9371806279240076607646) (lf 15101321437) (lf 3260711))) (node (node (node (lf 1543577607) (lf 13087506460) (lf 1543577607) (lf 1543577607)) (lf 128104447385737) (lf 15906513101) (lf 2056427)) (node (node (lf 2951695242168969052172) (lf 123157382692916) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 3288670225) (lf 47834326425623) (lf 16980549861)) (node (node (lf 118209782145159) (lf 15772336214) (lf 118209782145159) (lf 118209782145159)) (lf 1532059) (lf 139103053766813) (lf 17249050849)) (node (lf 1351717) (lf 55531042086981) (lf 468429893160960036) (lf 3309887))) (node (node (node (lf 1122313) (lf 10603749406) (lf 1122313) (lf 1122313)) (lf 1925295) (lf 7449862223) (lf 8523735143)) (node (node (lf 14161207443) (lf 12214689846) (lf 14161207443) (lf 14161207443)) (lf 3959840787) (lf 16711950551) (lf 2039929)) (node (node (lf 102815008792731) (lf 139653278580836) (lf 102815008792731) (lf 102815008792731)) (lf 16980025517) (lf 69825498701911) (lf 3326217)) (node (lf 125905424130181) (lf 56630151012359) (lf 495453140528414790) (lf 3260747))) (node (node (node (lf 110512261177481) (lf 1597475) (lf 110512261177481) (lf 110512261177481)) (lf 1417357) (lf 6510223377) (lf 7315726417)) (node (node (lf 117110136283283) (lf 15436636262) (lf 117110136283283) (lf 117110136283283)) (lf 12148056213) (lf 6241869907) (lf 9372081034554964132026)) (node (lf 990878240020267148) (lf 12819325111) (lf 122610245099679) (lf 3244315)) (node (lf 88858040197222780681601030) (lf 13490495625) (lf 7047274597) (lf 3342691))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338443943) (lf 745549) (lf 66527500754985)) (node (node (lf 9887797121271134789636) (lf 15301640227) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4228259887) (lf 114912724066449) (lf 59380607877168)) (node (node (lf 14295408773) (lf 16912449603) (lf 14295408773) (lf 14295408773)) (lf 34638307680279) (lf 8255135771) (lf 8389607516)) (node (lf 52229017165847) (lf 17114325175) (lf 9371954918371161194702) (lf 3211553))) (node (node (node (lf 9463472261) (lf 126453501706256) (lf 9463472261) (lf 9463472261)) (lf 57728186064937) (lf 1679437) (lf 1049465172316979368)) (node (node (lf 113810124955783) (lf 11275165736) (lf 113810124955783) (lf 113810124955783)) (lf 16040452263) (lf 1744981) (lf 2023603)) (node (node (lf 14429642899) (lf 125358553464916) (lf 14429642899) (lf 14429642899)) (lf 66524279136309) (lf 68725987057741) (lf 9445881521099734106334)) (node (lf 53328528793629) (lf 17181425840) (lf 106993846205060452603936802) (lf 3244331))) (node (node (node (lf 4764917767) (lf 125354795368476) (lf 4764917767) (lf 4764917767)) (lf 1044931881915941000) (lf 15906611405) (lf 8389500973)) (node (node (lf 936845489248256140) (lf 136351522422836) (lf 936845489248256140) (lf 936845489248256140)) (lf 11879686313) (lf 51682885550102) (lf 16443416757)) (node (node (lf 10067542152) (lf 126458870415456) (lf 10067542152) (lf 10067542152)) (lf 1532061) (lf 139103053717661) (lf 3195139)) (node (lf 55528088969221) (lf 125908377215173) (lf 9003074085041039229092) (lf 3293509))) (node (node (node (lf 9731907719) (lf 123155906297886) (lf 9731907719) (lf 9731907719)) (lf 7315267629) (lf 16040730831) (lf 69826438291503)) (node (node (lf 46732801122323) (lf 1638467) (lf 46732801122323) (lf 46732801122323)) (lf 12550856883) (lf 15101239497) (lf 8389615707)) (node (node (lf 981886983818403986) (lf 139653412798566) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823216705591) (lf 69825364451415) (lf 3244303)) (node (lf 810742502202318980) (lf 127008023060679) (lf 131407277777063) (lf 3178845)))) (node (node (node (node (lf 1204359) (lf 3342715) (lf 1204359) (lf 1204359)) (lf 100617059360903) (lf 876635) (lf 8121032745)) (node (node (lf 112710479126669) (lf 16912449571) (lf 112710479126669) (lf 112710479126669)) (lf 3154436111) (lf 1008921229187940496) (lf 811091)) (node (node (lf 7822230220957683957892) (lf 14228717652) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 279253966913945622) (lf 14967070875) (lf 17249050861)) (node (lf 52228882915343) (lf 105015911309471) (lf 53332689952801) (lf 3195173))) (node (node (node (lf 11074117765) (lf 139647641436176) (lf 11074117765) (lf 11074117765)) (lf 3837174995301750325256) (lf 6241755205) (lf 893035)) (node (node (lf 927837191354310790) (lf 139649252048936) (lf 927837191354310790) (lf 927837191354310790)) (lf 8781505959783715618958) (lf 50583239802900) (lf 1859795)) (node (node (lf 12282159239) (lf 136353669906516) (lf 12282159239) (lf 12282159239)) (lf 4228341787) (lf 51132995575837) (lf 9445881518900173848766)) (node (lf 1297089471455674396) (lf 680003) (lf 59930162520133) (lf 3178801))) (node (node (node (lf 10134610055) (lf 136349911810076) (lf 10134610055) (lf 10134610055)) (lf 876591) (lf 1695823) (lf 110016824868412175078228012)) (node (node (lf 1543675923) (lf 13087719478) (lf 1543675923) (lf 1543675923)) (lf 797232803100295312) (lf 14430036119) (lf 16712130743)) (node (node (lf 32437673615379) (lf 138553498501216) (lf 32437673615379) (lf 32437673615379)) (lf 1482925) (lf 9298167940976811278492) (lf 3293443)) (node (lf 88255274378863047984037892) (lf 125907840311429) (lf 9003074085041038983332) (lf 3227975))) (node (node (node (lf 9731907717) (lf 15771877406) (lf 9731907717) (lf 9731907717)) (lf 486415151055273996) (lf 13893165199) (lf 131407143362735)) (node (node (lf 46732801122309) (lf 14362001475) (lf 46732801122309) (lf 46732801122309)) (lf 30789882757156) (lf 16711950537) (lf 8255135803)) (node (node (lf 51129237069845) (lf 16913358972) (lf 51129237069845) (lf 51129237069845)) (lf 69823216672799) (lf 69825364418591) (lf 3326229)) (node (lf 30239724216359) (lf 127008023044231) (lf 9076870068535266394310) (lf 3277151)))) (node (node (node (node (lf 1089541) (lf 98965710602256) (lf 1089541) (lf 1089541)) (lf 819750800968704134) (lf 1794253) (lf 136904835915977)) (node (node (lf 9961593105863934074886) (lf 11274838056) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449468943) (lf 5704933395) (lf 2023669)) (node (node (lf 30238650327047) (lf 15436677222) (lf 30238650327047) (lf 30238650327047)) (lf 135801968320663) (lf 53332555817045) (lf 69827243663455)) (node (lf 2287540397372235497486) (lf 140200551833775) (lf 53332622934048) (lf 3326245))) (node (node (node (lf 13221798021) (lf 98966515908636) (lf 13221798021) (lf 13221798021)) (lf 128104984289447) (lf 6241755149) (lf 1941739)) (node (node (lf 44532435656713) (lf 13423247412) (lf 44532435656713) (lf 44532435656713)) (lf 3288719377) (lf 9003002017000365523092) (lf 16980582645)) (node (node (lf 118209782145171) (lf 125358687682646) (lf 118209782145171) (lf 118209782145171)) (lf 549473243359494170) (lf 123709890977949) (lf 17249067257)) (node (lf 319523) (lf 1728707) (lf 59930162274341) (lf 3211583))) (node (node (node (lf 13355901063) (lf 92369580261406) (lf 13355901063) (lf 13355901063)) (lf 1532077) (lf 6375989319) (lf 1067481769849749676)) (node (node (lf 3025491222364862709779) (lf 123157516910646) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3557187603) (lf 14430150857) (lf 16577781975)) (node (node (lf 10404369013426366930962) (lf 15772450916) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 2072749) (lf 69825498701915) (lf 3178761)) (node (lf 125905692598437) (lf 8412670170696942895236) (lf 61029808365639) (lf 3162443))) (node (node (node (lf 110512261111941) (lf 11274616867) (lf 110512261111941) (lf 110512261111941)) (lf 1417381) (lf 1712209) (lf 7449976937)) (node (node (lf 12147925139) (lf 15301640259) (lf 12147925139) (lf 12147925139)) (lf 30789882642452) (lf 1117015867253227720) (lf 16980598971)) (node (node (lf 414348759850500108) (lf 139654620758136) (lf 414348759850500108) (lf 414348759850500108)) (lf 11732696719070832541726) (lf 123710025097375) (lf 3293463)) (node (lf 56627600613383) (lf 15638012103) (lf 9076870068535266164902) (lf 3195235)))) (node (node (node (node (lf 4630618117) (lf 116557896908816) (lf 4630618117) (lf 4630618117)) (lf 26940786663461) (lf 1925327) (lf 136904835899561)) (node (node (lf 96217938927759) (lf 117659019165736) (lf 96217938927759) (lf 96217938927759)) (lf 11879702671) (lf 14295916691) (lf 2007219)) (node (node (lf 10256632915856606773254) (lf 16913072252) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1107986125593821334) (lf 51133398294557) (lf 69827176546366)) (node (lf 999903581552459926) (lf 1564849) (lf 17248821471) (lf 3309863))) (node (node (node (lf 2617319431) (lf 13423050780) (lf 2617319431) (lf 2617319431)) (lf 792726454291169416) (lf 14027432077) (lf 1941613)) (node (node (lf 97316511015049) (lf 125356405981236) (lf 97316511015049) (lf 97316511015049)) (lf 11215841098488869093392) (lf 52232641372183) (lf 16980549845)) (node (node (lf 7896026205551422750854) (lf 136353804124246) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 2056379) (lf 139103322218709) (lf 17249018081)) (node (lf 29140078370853) (lf 55531042021381) (lf 486445941139210276) (lf 3326271))) (node (node (node (lf 22541129293831) (lf 13087522846) (lf 22541129293831) (lf 22541129293831)) (lf 1925307) (lf 6375989263) (lf 7449927759)) (node (node (lf 7748434236364146507923) (lf 15772074038) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 92484965266054652776169490) (lf 1843415) (lf 17249018101)) (node (node (lf 120407194837147) (lf 15435915366) (lf 120407194837147) (lf 120407194837147)) (lf 16980025501) (lf 53332690001951) (lf 3178765)) (node (lf 99517413499013) (lf 56630687883271) (lf 495453140528414758) (lf 3293515))) (node (node (node (lf 13490266249) (lf 1638435) (lf 13490266249) (lf 13490266249)) (lf 1941677) (lf 12396644407632502292496) (lf 7315529777)) (node (node (lf 10537312389) (lf 1925187) (lf 10537312389) (lf 10537312389)) (lf 1098977826827436180) (lf 8255152219) (lf 2072701)) (node (lf 1302559) (lf 12819325087) (lf 140202699612319) (lf 3277083)) (node (lf 88859811084653856798556166) (lf 15638077641) (lf 66527500755045) (lf 3309933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc24bdc3ff0915 0x156c26046f18c6a 0x180c46d497d87b6 0xc64353832092ff) (w 0xc86170831c8633 0xdbc4c0c6e50e41 0x261624984c29307 0x261e381868b0959)) (q (w 0xe061c0838b04c1 0x260a4c4c68b0e41 0x1a6c2e7498b8aca 0x7bc18645c98b92) (w 0x1e9c0e7825306da 0x1d243a2874b0f1a 0x2b22e7c0070e86 0x1ac42f8498d855a))) (q (q (w 0x197438f498f8d4e 0x5f419e81689323 0x15dc2ba84249327 0x15de34984c28aeb) (w 0x46c4cac2d3061d 0x1afc3798712932f 0x266e24984ae9333 0x267607b81050029)) (q (w 0x524cfc6e50e0d 0x13124d0c1230252 0x269624989a38236 0x124c08d856f0985) (w 0xba41738166934f 0x1e76401879c9353 0xdfe1bf838904c1 0x243a4d5c5a50bb9)))) (q (q (q (w 0x24ba4d6c4ed09ea 0x26be4d6891d09d6 0x26c627a84f31225 0x25344d9c4f11239) (w 0x13ac45c49b59362 0x1cec4bc49b7916e 0xe340cd49b98e6e 0x26f627488a09377)) (q (w 0x244c4dfc4eb1249 0x13c4274890e9383 0x1a124e2c9c11387 0x138c49a49c78c06) (w 0x13c448849c99226 0x27244e6c4df1397 0x273e1cc83189393 0x274636a83990639))) (q (q (w 0x5624e9c32705e5 0x1c72283c507066a 0x275e26089d58d16 0x276649084f112a1) (w 0x276e43084f110cd 0x74c0ed895704c1 0x234427588d293bb 0x27862ff894493bf)) (q (w 0x47a3bdc80b0ef5 0x74c13049e38ee2 0x20dc084884093cb 0x27a6163826093cf) (w 0x27ae45b84f5118d 0x27b6149828f0619 0x27be41f84f11089 0x22da4e9c2d313a5))))) (q (q (q (q (w 0x23224f8c90f0212 0x1dda4f9c6bb0d6e 0x1fc43ef47518ea2 0x1dde12984110f56) (w 0x118622d846113ad 0xe9a4ebc3630639 0x1d543d649f5871a 0x1b5418e47ad84a6)) (q (w 0x27e6104831893ef 0xe340d149fb870a 0x27fe174831c93fb 0x1dca500c6910b79) (w 0x40c45c4773900e 0x1de24f3c9e70202 0x9c413047798eaa 0x241648280149407))) (q (q (w 0x281627184f5127d 0x281448e84e51221 0x281e1018318940b 0x12c21c8c39104c1) (w 0x1bac3904a098926 0x1a94359831e9417 0x283e36a831e941b 0x1c8a3d5c7ab04a5)) (q (w 0x8341224a118cba 0x57c0ce4a138c36 0x285e34f8712942b 0x286616381d3048d) (w 0x130a4fec57913f9 0x217c00a4a1b9312 0x23b44d08862943b 0x4bc09280149343)))) (q (q (q (w 0x288648688e5143f 0xf961f583e51221 0x161a511c52b0e0d 0x1a4c1784a258a1e) (w 0x28a63798726944f 0x1e9c515c8070e91 0x9ec32c4a2d800e 0x91a517c5c50b96)) (q (w 0x9d632c827504f6 0x982518c6fd0d69 0x1f6a1aec34d06ba 0x28ae20880071456) (w 0xbfa4f2c9e505fd 0xb4c17741df83be 0x28d640387da9467 0xbfa51bc6890b75))) (q (q (w 0x15742604a3985c2 0x57c29e85129477 0x28f6169830c8a7b 0x1d4a51fc1c50b79) (w 0xb9406f47538eaa 0x12b434785b88eab 0xe3c13b82609483 0x290e170832105fe)) (q (w 0x1c72522c2e70d69 0x7141144a478cf2 0x982525c60b1493 0x1b943814a4d85ce) (w 0x149407684ae949f 0x294e24984c094a3 0x1b8434c84cb0e4d 0x295e265872e94ab)))))) (q (q (q (q (q (w 0xdfa37dc6fb04c1 0x166252cc3a706aa 0x1aec3704a5b88fa 0x1d2c3a4800694bb) (w 0x1d2e35c85c48e93 0x245252fc15d033d 0x10c43814a618c82 0x844526831c94c7)) (q (w 0x299e103826094cb 0x982534c6411145 0x28b4129415d82ba 0x1e9e3d38252945b) (w 0x1c0a535c6910619 0x2342536c4af0d16 0x16e2537c89b0416 0x1f6c2084a718d12))) (q (q (w 0x29ce1a282608fb7 0xd2e1ad834b04c1 0x18f4356833f13c9 0x2796345870686b7) (w 0x11f440e4a75895a 0x29e6346872094ef 0x1d0e3a28743000d 0x12ba3a2c15b033d)) (q (w 0x29f64288a7b8a4a 0x1ca253fc5250b2d 0x4442634a81870e 0x1bee31e86fa9507) (w 0x1092542c3bb0959 0x1bcc3944a8782be 0x2a2e2498a3a9513 0x172a546c2d30621)))) (q (q (q (w 0x1a343834a8f87a2 0x68a549c2f11523 0x38425b4a958222 0x227c2ae88ae952f) (w 0x3ec0ad80de9533 0x26e654589b881f7 0x250254dc5251335 0x1b8439d89311372)) (q (w 0x250454589789373 0x1b7c35b87271262 0xfc423589b90d32 0x139402c83b507b2) (w 0x1b7e36685e90bd6 0x51a4dcc0ed1535 0x13d436f4a9d8222 0x10fc24546df89da))) (q (q (w 0x1c2a21fc0c90182 0x3b41784a9f8c82 0x2a8e0d385969543 0xfc2552c6410e05) (w 0x1ad2553c46b09ea 0x1c121a0c3430682 0x159426343438c8e 0xf64545890e9553)) (q (w 0xfc41f284f509da 0x139402c83b509ea 0x2aae02e814687cb 0x13d44904aad8222) (w 0x2b21f2c3e5155f 0x1cdc1f24ab1854a 0x684091816687cb 0xd3c5394ab38346))))) (q (q (q (q (w 0x2ade06e84a4956b 0x14ac55181a110c5 0x248c49988410aba 0x2aee291899e9573) (w 0xcf455c8abd9242 0x11bc23583470672 0x2afe0d585969573 0x207c560c55d0a56)) (q (w 0x2af449189331082 0x9dc139824700f2 0x107c55c826106aa 0x13d41f8846b0e4e) (w 0x13b4370869909ca 0x1641da86cd042e 0xf9436f85eb0bd2 0x1b745458a049573))) (q (q (w 0x2af627a892107b2 0x4440958aa910c5 0x1b943908363063a 0x2af449189330aba) (w 0x13d41f8846b0e4e 0x1b8434c869f09ca 0xed41ec86cd09da 0x1b7c2f585e900b2)) (q (w 0x2a9c39746df87ca 0x26b252bc3b514ae 0x1641518a57157a 0x17ac1f286df1572) (w 0x13cc4a843e58d9a 0x1c9c23583f08dbf 0x1b8452a869909ea 0x1b3402c86df076a)))) (q (q (q (w 0x1b7e1f285eb0bd2 0x68c0cf846f150d 0x25422bac3b50aea 0x1cdc36f83e50e7e) (w 0x4ac18e46df8dbe 0x295e298870694ab 0xbcc543c6910b75 0x2aa6298899a954f)) (q (w 0xa940574ab981da 0x77e0ef8a72957b 0x18ec4808ab70d69 0x1772539c63d0846) (w 0xb1455a4ab78d1e 0x27c0644ac3874e 0x2b1e32e871c958b 0x982564c531095d))) (q (q (w 0x982565c37d0706 0x9cc1674acd8cda 0x2b461d382a1159f 0xe9c139834704c1) (w 0x1c1c372897695a7 0x15bc4bb4ad58e72 0xd4c4b78ab495af 0xd1c1aa826095b3)) (q (w 0x2b762bc872a95b7 0x295a56fc5a50bbd 0x16418f4ae18dca 0x11b433a4ae380ae) (w 0x2b9e32e868295cb 0x17c2574c68f0bc1 0x7d42f14aeb8b52 0x2bbe32e8ade95db))))))) (q (q (q (q (q (q (w 0x2b6a4c1c56f1305 0x1772578c3a70706 0x8842dd4af38d12 0x8862d28aef0c82) (w 0x86257ac6e50e39 0xc6c18e829b025e 0x2be6320870495ef 0x2bee32d83d90bf1)) (q (w 0xc6a57ec3631301 0x2bfe1c387290bce 0x21ca580c6410b7d 0x2c0e4a089790ade) (w 0xdfc582c29b074d 0xaba583c34f156a 0x2c1c1bf82c5013e 0xc6a583c34f156a))) (q (q (w 0x2ba42624b098422 0x1b541c3831a95d3 0x111422585c49617 0x260c43844458126) (w 0x25d44bb88e1127e 0x26741078ab4961b 0x20e441e884d161f 0x266c4784b1186a2)) (q (w 0x2ad44cd893c9627 0x1b6c589899d041e 0x2392589c0e10642 0x2c442988b13133e) (w 0x24b458788d29623 0x2672587c10911da 0x242456c88e3041e 0xd4c1948b0f1622)))) (q (q (q (w 0x167c0d18b0c961f 0x2ad4028820f09be 0x1ce4587896b120a 0x2c3607b810506a6) (w 0xc8436a8ae112e5 0x24b4426832911be 0xa6c55a8ad912d6 0x4241a88b0d074e)) (q (w 0x1ad439c86fc961b 0x233c14d8317074e 0xee42108329156a 0x26744828901076e) (w 0x3dc17d8b0d00aa 0xbee1a28353020a 0xedc1dc84211461 0x2c3630389169463))) (q (q (w 0x2482587ca610e09 0x13c448f8b0f0dca 0x9745188a1f03ca 0x29ca518c31705c2) (w 0x4cc5188ab509d2 0xb841a28353062e 0x1b64586822a9463 0x51c19084f100ba)) (q (w 0x1ca2586c1bd03da 0xa6c55a86fb0c72 0xc5c5188739074e 0xb8417f8b0d069e) (w 0x267c29888d2862f 0xe9c39c88e509d2 0x238c41c8ab50536 0xd4c194831711be))))) (q (q (q (q (w 0x14c456a431786a2 0xd4c4ba84e9125e 0xa6c1d38351109e 0xbec18b896b156a) (w 0x28c62b78984862f 0x2342586c58b1369 0x2b844964b0f89e2 0x21344b984e91623)) (q (w 0x2c4e56c8351156a 0x24e258ac56f1301 0x2c4a58bc9290926 0x2c341948b0f070e) (w 0x77a18bc3170546 0xc7c1c18a1f0282 0x2712589c2e10636 0x2b244184b198926))) (q (q (w 0xb8458589209637 0x247c570883e963b 0x2b844234b1f938a 0x24a2590c92712b6) (w 0x2c8e4b2884915c2 0xd441a98b1f1639 0xc5e18b84f10b16 0x2c764b5832911bd)) (q (w 0x2c3a14ec29d1405 0x2b244274a038652 0x17d258fc0e10202 0x280c4da4b25809a) (w 0xc5e18b8a038b16 0x2c9e09988f1143d 0x124c4c0856f1635 0x2ca61d28ac49637)))) (q (q (q (w 0xbfa595c515133d 0xe9a596c69b0d62 0xa843944b2f8542 0x1a598c381074e) (w 0x1b442f847538ea6 0x2c1418d4b338b52 0x14742564b358706 0x1a6434b8a80966f)) (q (w 0x21bc518893c9673 0x2cee088812b0266 0x1bfc59082211645 0x217c51888ec9643) (w 0x4ac50f8b271442 0x21ba42fc3010222 0xd8c1c289810ade 0x2ce44b98b3b0642))) (q (q (w 0x2ad431c892d127a 0x288634b82e1166a 0xe8455a8b091641 0x276430782e106a2) (w 0x2c8e1d083209643 0xc7c2f7821507e1 0x25cc1108b3b12c2 0x18e420f890112ae)) (q (w 0x183c31589c51642 0x1a6c3628a210e72 0x137c27883170d2e 0x8742c58b0d09d2) (w 0x88650182e109e6 0xc5c34b8b3515b1 0x13cc501822105c2 0x2c0c4c289409443)))))) (q (q (q (q (q (w 0x2c86088812b0266 0x19741ec85ef12c9 0x2c0c39184c10cb6 0x18ac1908363070a) (w 0x1a6c3628b210926 0xc5c49889410d2e 0x25e427484df09e2 0x884510873d0e72)) (q (w 0x88610e84f31406 0xc5e1d383831569 0x287c17f802f0195 0x287e17081410286) (w 0xaf44138aef1049 0x2bbe15e882e9443 0x2c3436e82fb0631 0x2cf615e881e85f7))) (q (q (w 0x25cc4268b1112dd 0xc5c1a98351070e 0x3245104317874e 0x2ad418d8211054a) (w 0xb841588b3b0742 0x50c4ec86c50d2e 0x2c461588317138a 0x29cc589821103bd)) (q (w 0x2bbc0f28a210db2 0x345888a1f05fe 0xac4170814110be 0x217e34b8b2283bf) (w 0x8641528445018d 0x1a8c36c80810c52 0x7a418c83210096 0xbfc1a783a10052)))) (q (q (q (w 0xb840a3885f06a2 0x217e58d89c8888b 0x217c491856f10c5 0xd8c1c289d91302) (w 0x40407086970642 0x217c1d082fa90bf 0x8742c581df088a 0x1ce427886dd044a)) (q (w 0x13a426f83170b42 0x8841588227161a 0x32404e8ad883bf 0x20b42228145133a) (w 0x242449882bd1642 0x1cf439c85a103be 0x1b7427484f1062e 0x884158821d161a))) (q (q (w 0xe5c1c8409d9406 0x1b140f282fe83bf 0x89632d87288443 0xc7a113c2a70635) (w 0xbee17083210546 0xc8218bc6d91611 0x9dc17f43918db2 0x2c004813e888b)) (q (w 0x7b41b183188b43 0x267632d873090bf 0x280e18c82a50345 0xa6c18c4a1f872a) (w 0x29ce0ef83209443 0x29ca577c5a50bc1 0x1b541904a738daa 0xaf44164b09870e))))) (q (q (q (q (w 0x2c4e15e881c9623 0xe9a58dc2bd1049 0x15418d4b2386fe 0x2cfe32e85e29677) (w 0x2745a0c4f1116d 0xd24130409d8656 0x4444c24b4386ae 0x2d1e0768ac8968b)) (q (w 0x2d2612a825b06c1 0x2d2e5a182a11511 0xa845a6c6ad0e51 0x2d3e1c383a7166a) (w 0xe9a5a8c1110985 0x2b3e1c38b4f159e 0x28861c18a21074d 0x2c325a7c0ed1335))) (q (q (w 0xe1418c409d813a 0x231c19488b096a7 0xcac19288e096ab 0x1c7a5aacb5516af) (w 0x28d43e24b598dca 0x2d6e1e18a358822 0x27425aec6410c8a 0x17325afc2e10256)) (q (w 0x1caa5b0c7130d52 0x2d8e37d82610726 0x1cb639686a10e5d 0x9e6017827903d1) (w 0x2af2397c4751319 0x144558498d80a2 0x1bf631e86fc9563 0xfca339c6390ce5)))) (q (q (q (w 0xee42d543f3876a 0xfc61da83f08b57 0xf4a252c3b70949 0xecc1ea43d38766) (w 0xf5e1d983d687ab 0x195a33ac6390ce9 0x18dc32c46578c6e 0x195631b86548cb3)) (q (w 0x28e255ec6cf0641 0x18e45724a398d76 0x193e317864e95cb 0x8020fec1b703f9) (w 0x6dc0ff4201836e 0xb7e0dc82de83ff 0xf821e1c3ab0785 0xeb41f143e1875a))) (q (q (w 0x7360da81cc87c7 0x19a21e0c3ab0781 0x18cc2d346698c62 0x73e0da81ce8b4f) (w 0x27ea0e8c1b503a1 0x1b450949fb8272 0x29563678a549427 0x2d82547c6c3151d)) (q (w 0x1b645324b618d7a 0xd6e34c835a94cb 0x118213ac63704e9 0x14ac55144618ad6) (w 0x2b5639f8ad496cb 0x2bfa5a5c3a51695 0x18bc5ae4aff8daa 0x290e17d8a4296bb)))))))) (q (q (q (q (q (q (q (w 0x1a2e7c1b50b9d 0x1d1c003474f8e9e 0x1e3a680068e8f 0x94a3a6c7a304a5) (w 0x1ea412947a38f4a 0x1e963d982de84a7 0x104216fc7b505bd 0x1f6420847a98fae)) (q (w 0x1ed63ee84108f67 0x10423ebc7df0821 0x1fe42d344118fc2 0x1f763fe85a68fb3) (w 0x169a3efc7f70b4d 0x1fd42d347e18ff6 0x1fd640686f08b4f 0x1f2a378c80f0de1))) (q (q (w 0x20243a647cb9012 0x1ea640487a88e9b 0x1e3a2d3c8090b4d 0x202c3a3478f9016) (w 0x1e8e40587a28e8f 0x1f7a3d9c80b0f65 0x201c3ad47df9016 0x1dae403876a8eb7)) (q (w 0x1e6a3c8c8070f21 0x201c3e2479b900e 0x1f3e40387ce8f8b 0x1e4a3ecc8070fb1) (w 0x200c3e847939006 0x1e40180068fa3 0x1ed2129c80304a5 0x1fc43c047b59006)))) (q (q (q (w 0x1f1e3f887c68f03 0x1d3a3e9c7f10fa5 0x1fc43eb474f8fe2 0x1efe3e087be8faf) (w 0x1e0a3cbc7c10f2d 0x1f043d047838f82 0x1d763e0875c8f43 0x1d8a3b7c7c10edd)) (q (w 0x1f043c547638f82 0x1ec63e087b08f17 0x523e0c9010029 0xedc00a441b8836) (w 0xece1d98014876f 0x523f8c87d0029 0xed400a43a98752 0xee61dc8014876b))) (q (q (w 0x5220ac4150029 0x226400a44218842 0x1fe647c80148fef 0x523fdc8e90029) (w 0x242400a47fd91da 0x201e48680149007 0x52404c8f10029 0x23f400a480b919e)) (q (w 0x203e47a8014901b 0x5243ec8b50029 0x20f400a481b9036 0x4e0098424802b) (w 0x1092006c00d0849 0x6ec3ee40118022 0x1f760dd87e0884b 0x1f7a2d3c1bb0b4d))))) (q (q (q (q (w 0x6ec3ec47df8376 0x1f8653283188fb3 0x2d7241ec39f1695 0x71455348998756) (w 0x1c2c31f85cc916b 0x71450082ee919f 0xb5c16a8a2c91d3 0x23b617b82f10386)) (q (w 0xbfc222802903d1 0x44009890491e3 0xeca47ac96b001a 0x241247cc12f024a) (w 0x17d247ec12f024a 0x242610589018db2 0x7aa486c27f0cad 0x186c509824304e2))) (q (q (w 0xc9c4cb4a01841a 0xb4c1784a6586de 0xbfa5a5c327154f 0x27da5aec1db05ca) (w 0x15a43eb4b6783be 0x19744604b698ada 0x2db60ec82fe96d7 0x182445f4b6f85c2)) (q (w 0x2dce304891496e3 0x1c4a5bac60912b5 0x4943fb490d921a 0x49443e4b77825e) (w 0x82c2f84b79825e 0x2df60e282ee96f7 0x2d0c41e838b074d 0x2dfe1c183a6907b)))) (q (q (q (w 0x12da5c0cb43058a 0x1a345be4b838776 0x11dc0654b8595f2 0x2e263e183c0970f) (w 0x2e2e2dd86890e05 0x2e3624b84951455 0x28b60f881f71459 0x9825c7c6f30e55)) (q (w 0x177a165c2cb058a 0x2e462d2865d03ea 0x10425c9c5571415 0x54a5cac47908f6) (w 0x7d456f40d381a6 0x15662ac8596972f 0x128429e4b998a36 0x20aa29ec6f50afa))) (q (q (w 0xb2a2bec96b0596 0x193a37ac81911be 0xc3a3ffc7d70ffe 0xe1418e4b9b85b6) (w 0x1b6c170813b173b 0x183c3058958973f 0x2e8e28b84ac9743 0x2e3a5d2c5570b2d)) (q (w 0x9341bd4ba78da6 0xe3442d437786ee 0xe1c43a437b91ca 0x15621bdc37b070a) (w 0x16bc34a45598a2e 0x160c1c68ba69753 0x146c5d24ba78e6a 0x2eae0f98310974b)))))) (q (q (q (q (q (w 0x25cc0068011100d 0x22403880ca900f 0x2eb639a8b8e80e3 0x2ebe2d2865d0bb9) (w 0x166a5d8c08d0181 0xda43904bb388f6 0x6ec2dd888686d3 0x11743404bb5836a)) (q (w 0x2ee632e8680976f 0x25b25ddc6410b71 0x2ef631786350e0a 0x2efe32085231715) (w 0x1cc25e0c6e71729 0x18d43814bc3870e 0x2f1e3748706978b 0x1c7a5e4c6d30e61))) (q (q (w 0x12b25e5c2870516 0x1c8a5e6c3af0756 0x16fa5e7c2870516 0x1d4c3e44bd18046) (w 0x2f4e1d580230782 0x16ea5eac399171d 0xa1c1864bd78c66 0x2f163178bc497b3)) (q (w 0x2f6e0db81b50459 0x290632483bd1481 0x17825eeca710e05 0xa1456f4bdf808e) (w 0x16942dd4be18516 0x115c22e85dc97c7 0xd4c1a8885097cb 0x2f7e0228bde97cf)))) (q (q (q (w 0xf025f4c58310e5 0x2fa44bc4beb8852 0x2fb61b1830c97d3 0x6625f7c33106f1) (w 0x71c5e84bf182ae 0x10bc21a85be97a3 0x18d4318871c8b7f 0x2fd61a9896c97e7)) (q (w 0x16e25fbc4ab17a5 0xf9c2f74bf9886a 0x166422a871c97f7 0x18bc5eb4bfd8ac2) (w 0x29c6538870497af 0x2fc25ffc0370765 0x841164bf18512 0x4c00887f89803))) (q (q (w 0x99c38547f9801a 0x301636d83209807 0x301e31786330b71 0x5da604c6ed0e3d) (w 0x10b44c34c0b82b2 0x1f3c3ed4c0d8852 0x30463738706981f 0x4c00680111011)) (q (w 0x12542564809927a 0x30561c6872c9827 0x1f5a60bc5650b2d 0x1f6a60cc5610aae) (w 0x2e8a60dc5610aae 0x4c4034ba3892a 0x160c430480792e6 0x11b43984c1d9242))))) (q (q (q (q (w 0x2b0c1558ab4983f 0x1ab417f4b07960e 0x4441ec84d49843 0x309618386949847) (w 0x1c0a60dcc1b0e39 0xa9c10b4c278dce 0x16aa614c5f50bde 0xaac33945ab8c76)) (q (w 0x30b604f80c69857 0x1662617cbcd11d5 0xef44c34be597ca 0x7ec18849878c92) (w 0x115422885dc9863 0x9c0634be597ca 0x158c2cc4c338192 0x30de101831a986b))) (q (q (w 0x177a61cc63f0e15 0x1b8c34487310cb6 0x1b7c2f84c3b8e0e 0x1b7e36587150bde) (w 0x15c23584d307e1 0x36e06d816889a7 0x5a62a884170a99 0x215a2a6c4eb1135)) (q (w 0x1dd408f45518abe 0x9c0494c3d800e 0x1fda013c0c70192 0xd3c1c04c3f80d6) (w 0x20f636a883c9883 0x2b4a621c64114e1 0x2b4e39c83871442 0x227a622c4f11135)))) (q (q (q (w 0x12c5924c4789be 0x31262958596964b 0x165a625c6091145 0x154444f4c4d8a46) (w 0x20f639a883c989f 0x16415385eb0431 0x314e39a8a8898a3 0x2b6a62ac47d0d0d)) (q (w 0x2612598c3551662 0x215c44f8c578abe 0x316e08d898498b3 0x444094813118b1) (w 0x48c0938c4e98b3 0xdc2e181e8989f 0x22b454f88a28b87 0x1734225865898bb))) (q (q (w 0x7941e48b2d0072 0xd3c03a8c5d0d8a 0xd7c41a4c5d86a6 0x317e2918525115a) (w 0x227462288a118ba 0x317c44e4c5d89d6 0x318662288a109d6 0x31660358c59028d)) (q (w 0x318e3a187c30785 0x51c03d8abf1029 0x1132632c9850222 0x58c04880131872) (w 0xff4200807b0152 0x215c0a381a3033e 0x2a642af8c4f0702 0x22b40b48c650aa6))))))) (q (q (q (q (q (q (w 0x11141a98ab5106a 0xb9445486c506a2 0x138c44f8c590fee 0x2a645084eb113a) (w 0x1a64200c72f0e61 0x1ec47881a30d2e 0x313c42b8147071a 0x227c2a98a990abe)) (q (w 0x1b9c5154c4f85ca 0x29d434a83bf12fa 0x261408e8303130e 0x30a2181c4930b4a) (w 0x51a515c40307f2 0xc0c4528a2b168a 0x1a5c34d86c1115a 0x334453889710ee))) (q (q (w 0x22540548c4f1146 0x318462c8c5d0fee 0x138c275889d113e 0x7a2181cc451142) (w 0xc0c515c2ff088a 0x31643fb82e50152 0x2284275889d18c2 0x20d2054cc5d188a)) (q (w 0x1ec40a8351157e 0x49458481471532 0x227462c87f70152 0x311445084e309d6) (w 0x166a054cc6118ba 0x20d2181c1ab08fa 0x2a407081011536 0x13ac44e8c451142)))) (q (q (q (w 0x266a054c4e3113e 0x1d40a38a9b81c2 0x68c17480510fee 0x215c09589d1139e) (w 0x157454c855f06f6 0x13ac44e88a10aa6 0x313e44a84e3113e 0x317615286d90431)) (q (w 0x227c2758a9b1139 0x6a42cb4c6189c6 0x319e1c2885718cb 0x20d2634c6d9063a) (w 0x31b64568c6b86b2 0x22bc4cd899f01da 0x22a410c825516ce 0x31be3fb82e91126))) (q (q (w 0x31a46378c670631 0x51c174807b102a 0x318462c8b770fee 0x13ac44e84e3113e) (w 0x1d45a8814696ef 0x22742498c6116ee 0x313c271889f09d6 0x31b25a8c8951142)) (q (w 0x2d445bbc5230a4a 0x22ac0548893064e 0x228427584f5113a 0x1bb439040a9988a) (w 0x313e551885696a3 0x164a200c6ad0801 0x2a444d4c598a46 0x318626581a28153))))) (q (q (q (q (w 0x17c2633c6cd0dc1 0x51a1f2c5ef07ca 0x1d2a634c0ff00de 0x89a3a5c6110b52) (w 0x2cec55e42278556 0x19ca59dc2e10d9e 0x2d345854c6d88e2 0x8625a6c2110cda)) (q (w 0xb2c52c4c6f80aa 0x16a41f24c71868e 0x1b82639c6cd0c22 0x1c7263ac6cd0c22) (w 0xa8456d4c778cc6 0x31e652c838d0e5a 0x1caa63dc3531159 0x17f42dd4c7d8e6e))) (q (q (w 0x140c2574c7f8b4a 0x1b9434a450389f6 0x2f362918bcc9903 0xe2c39682ad0345) (w 0x32160d48a5a9907 0x268a643c55f1545 0x16f24d1c3af075a 0xeb451d4c898c1a)) (q (w 0x1b5c5fd4c8b875e 0x2d763628b5c97f7 0xcf619e835102cd 0xec41d581c51911) (w 0x323627588e69913 0x21742a9873518f1 0x1304483890b1076 0x2f3451d85251346)))) (q (q (q (w 0x13c427188f311de 0x239c1d788ff075a 0x268e64688eb185e 0x23ea617c3d1096d) (w 0x1e40a34c8f95de 0xac41b183a69923 0x32565e689069927 0x1caa64bc4f511cd)) (q (w 0x1712393c7271856 0x3841784c2b878e 0x326e03482449933 0x51a64ec4e311cd) (w 0x1a40a34c9f8212 0x23364d188cc9943 0x239a4d1c2d30d29 0x128c06f4ca389e2))) (q (q (w 0x329609380f705ca 0x172a653c2810cb1 0x1be42894ca98b52 0x119c39645138ae6) (w 0x9fc32c446788ca 0xebc1d684c08ae7 0x32b62a985989957 0x23ba657c5230959)) (q (w 0x2d7c42e4cb1993a 0x23342ae855f1216 0x4cc26288ee9967 0x23341d783ad0222) (w 0x171435e8c94996b 0x1ce42d14c9584f6 0x32e630988e6996f 0x168a651cca311e5)))))) (q (q (q (q (q (w 0x57265dc55308ee 0x1cc40cf8c950cda 0x20ec35e86f30b96 0x23ac5e68a51120e) (w 0x21741cc88e709d6 0x23fc659855f1166 0x16a446686d9075e 0x154c6518cb51972)) (q (w 0xeb464e88ef0982 0x322c658415d875e 0x51a0aec15d1216 0x3256258883b81c2) (w 0x21720aec15d1945 0x1bcc36a87310732 0x242c2a9855f0cb6 0x28ec26085dd120e))) (q (q (w 0xec41d783ad179a 0x23bc4758603119a 0x13c427184eb11e6 0x5760ae88fb11ce) (w 0x5760ae8c971205 0x225c0f6820b191d 0x22cc42e8c89139e 0x242c659855f0222)) (q (w 0x182451d84c1098a 0xebc1d68c971206 0x5760ae88f7119a 0x32c242ec3870631) (w 0xc7a0aecca302ba 0x1b1417f48b38416 0xff447348f785c2 0x12c4070815d028e)))) (q (q (q (w 0x23ac1d583af196a 0x3dc17f415d991a 0x23da473c6c503b6 0x1dc12148fb83b6) (w 0x15dc18849038c36 0x3400987fc979b 0x1ff2644c92d0022 0x1ff2646c0f7020a)) (q (w 0x19d2647c0f501fe 0xb044f44c978542 0x327636c831a93d3 0x17ba651c4930989) (w 0x1b5c1f84cb18da2 0x1042659c5f10be6 0x291265ac43509f6 0xdb43bb4a458db2))) (q (q (w 0xdc0f34cb986ce 0x32fe2d48908997b 0x330607380ef0ea5 0x1d5253ac52314e9) (w 0x4207ec49f01fa 0x982240c481090a 0x1d4c65a44858672 0x1c1c17887050042)) (q (w 0x4ac055475585de 0x2ae5588319009e 0x13da661c6e51445 0x30f2662c14700f6) (w 0xbdc16982d7004a 0x173261ec4ab05e2 0x32fa329c3cf0ca6 0x2eac0e74cbf8c2a))))) (q (q (q (q (w 0x1e9c3a78791023a 0x9ac3854cc78f56 0xab423a86729993 0x332666482ee9997) (w 0x2b6c59886ad1669 0x1312666c6d50e72 0x333e08e83110092 0x1a52668c45107c5)) (q (w 0xf642634cd38926 0x335e082822099ab 0x21fa61bc383186d 0x19045da4cd989ea) (w 0x42459584b6976b 0x138c43f4b2b8d8e 0x2db266ec88319b7 0x2ad2086c6c7021a))) (q (q (w 0x19045c54b6d9116 0x14ac274888499bf 0x20cc5708881133e 0x22441a98351111e) (w 0x13ac4404ce18daa 0x2202671c87f1462 0x220c43f84eb130a 0x339617d81110266)) (q (w 0x157c39687391109 0x22441138ce50aa6 0x220c170838319c6 0x44409588550266) (w 0x130a17dcce105f6 0x2baa670c7310aa6 0xe0c18d4aeb8422 0x2db2671c6d90422)))) (q (q (q (w 0x149455142fb85f6 0x2a8e2b28aa296db 0x27542614ce58a4a 0x339e35982fe93ab) (w 0x33a60dc81b70621 0x164a675c4f110fd 0x6ac52d4ced8a2a 0x74e0e9824099df)) (q (w 0x1352678c44307a5 0x33d63988cf38d56 0x33de0dd81b919a5 0x33e6372855d158d) (w 0x33ee372855d0e39 0x2976365873714b9 0x1caa67ec5231335 0x18245da4cff8da2))) (q (q (w 0x22341a9888f110e 0x2aa44194d0199b2 0x38408481011102 0x30a2681c353111e) (w 0x51c1fc807f00d6 0x44444886d11a06 0x220467b83110dca 0x6e40db861309d6)) (q (w 0x336c44182fb10f6 0x34042d48353111e 0x9d62218274836f 0x172a0dbc1b710fd) (w 0x16a40ed85c704ea 0x186c03f8d010d8a 0x6dc194887710fe 0x22341a982fb10f6))))))))) (q (q (q (q (q (q (q (q (w 0x1fc12341b799b2 0xd144f481db0c42 0x51a13ac87f1116 0x17466e81111a06) (w 0x21ec1948ce917b6 0x9d443b860705f6 0x336444681b71112 0xd4c5da888e84eb)) (q (w 0x222413a88870bfe 0x6de66c888d036e 0x9d644084eb10fd 0x17c417dc46d07e1) (w 0x22060978ca090ff 0x12da441c65b0d01 0x2422443c6c3078e 0x754123488990fe))) (q (q (w 0x27a43f8826100e6 0xba417382090406 0xe1c44589f70632 0x2ed664088908fe3) (w 0x21e40da81b905dd 0x22341938bdb836e 0x32060db887919b2 0x4440958c5710a9)) (q (w 0x51c11c87f090ab 0x12bc07088550632 0x20cc66688850a46 0x124c4458387168e) (w 0x21e4195887704ea 0x2f6c640887b036e 0x124c0dd81b9176a 0x3b417a41bb84ea)))) (q (q (q (w 0x6dc43c81b50372 0x224439b8b30836b 0x33dc41986e30dca 0x1b3c13a888b036a) (w 0x320443d81bb111a 0x51c03f84f6836b 0x16620ddc1110373 0x14845d94239835a)) (q (w 0x29441ac88328fe3 0x6d44478ceb110a 0x9d40db88790926 0x6de1618ac4836b) (w 0x1a5213ac55d0b2d 0x10ac29a42c38dd6 0x11443458a3a8a6b 0x1b64575483397fa))) (q (q (w 0x1b541c38c5290ab 0x131c57d89d490ef 0xc6418d81110d62 0x337243cc55d0db2) (w 0x111c32c41b5836a 0x21ee1c389f6888f 0x1f623eec3b10fb9 0xec421247d98762)) (q (w 0x169e1d885a6884b 0x329a1d8c3b10fbd 0x42464647df8896 0x222e2ff8aee910b) (w 0xf92446c5ff15bd 0x1b2c63e43e58d9a 0x22463178cb4911f 0x2eba562c6051721))))) (q (q (q (q (w 0x17fc5f14aeb8bfa 0x261e296898695df 0x1ffa500c0091401 0x1b645a647ff8c5e) (w 0x2d3639e8b809663 0x12325c0c6091775 0x17da246c48f0826 0x239a247c5f30d46)) (q (w 0x18045cb45f385ca 0x1b60368a008bef 0x2cc2473c52d1481 0x14b46064a01872e) (w 0x22ac03e882a9483 0x2e460e289d29663 0x2e5e28b85210821 0x17fc51fc5a5147d))) (q (q (w 0x2ece0e582f2975f 0x1b825dac1b518c5 0x1b545ea4bbb8d9e 0xa1c53585de97ab) (w 0x1a41db4a6b8516 0x2f6e359802911e2 0x2f8e379873519fd 0x1ad23fcc9570ff1)) (q (w 0x21ca5fec6f30daa 0x2324471897916be 0x1a41048242981b 0x31f630688ae98c7) (w 0x3e0078009021d 0x32063d987ed0ae1 0x1042646c90b12e2 0x1d4c5da8b37966e)))) (q (q (q (w 0xb6c1884ca7836a 0x298c2564cb5822a 0xa443344a638a5a 0x1d0c3b480f099b3) (w 0x9940e84cdb836a 0x33a6275891299bb 0x24f4414855d19dd 0xb344f48973109a)) (q (w 0x33ae1a883a70e52 0x32677c1ab0b35 0x1cc42c2857f1236 0x16841a98ceb0e82) (w 0x2134661897299ef 0x33fe1c6837f12de 0x27a4680c2a7047d 0x33da681c639156a))) (q (q (w 0x1ab43538039079a 0x168467f82e31a06 0xd4c1a8810d05c2 0x6821e6c1d9069e) (w 0x142c2868ab5054a 0x12dc224854f0846 0xe9411f83cd0062 0x1ab435386c719d6)) (q (w 0x33fc1718d030d66 0xd4408682e10b42 0xc60ec834f06a6 0x51a086c7df0071) (w 0x136c2768ce90062 0xc6084807309d6 0xecc171c54f096d 0x90a1e6c4150842)))))) (q (q (q (q (q (w 0x15402b85f90c4a 0x1acc1728d03079a 0x1b1c17f8b2d0d4e 0x16861a8834506a6) (w 0x250a3efc3d5096d 0x21d2675c5650abe 0x33ae67588650aba 0x33ac48f89811241)) (q (w 0x1d041d3836319ef 0x1d041d34cff8da2 0x17e41ad82ab0cda 0x8ec3128cff0d6a) (w 0x8ee17c83530d8e 0xd1417cc91b13d1 0xd8c1c08cf686b7 0x16ac55a85e5055e))) (q (q (w 0xd6c64d823b0c76 0x4a402a804f00ae 0x16841a9834f09b6 0xc427584ed0286) (w 0x14ac385404f8212 0x2564157c6410477 0x24da1adc975109e 0x165c2af85ab953e)) (q (w 0x130a2f2c1a70a56 0x157c32085bb0d1e 0x17962f288471086 0x21a4418852b19bd) (w 0xd6c48f8b730bca 0x13c1e6812306b7 0xd441a984db0d8e 0x50c2d081bd0222)))) (q (q (q (w 0x42401884eb09da 0xedc094835a809f 0x16840de804f093e 0x136c27580310212) (w 0x4441a8835309da 0xbe411f404f8286 0xbfc35983cd00aa 0x50c02785f303b6)) (q (w 0x13ac01881090d8e 0x13e1a8834506a6 0x1acc17ccca10799 0x1b1c2f981db05fe) (w 0xd441a980310212 0xb9417c435b809e 0x42436382ff0d66 0xbe61a883530062))) (q (q (w 0x12dc24f8bdb028d 0x106421183d50a9e 0xd4c27581090d8e 0x14343ef454f86a2) (w 0x127c07e8165082e 0x16860278c9e8a1b 0xf32286c6c70a19 0xf3608486c717b6)) (q (w 0x123a171c3d505c5 0x298438543d58cda 0x25623efc91f0bcb 0x190463f4bdb953e) (w 0xd444238be71092 0x1f7e1a987de9937 0xf5464d852b123d 0x104c1f887410fbe))))) (q (q (q (q (w 0x58c1bf83a705c6 0xf3424f80fd0a1a 0x168411e823500d2 0x6f42a78ab513d2) (w 0xd44027835b05f2 0x1b1c1a78353068a 0x136c27580310212 0x19b4398403189da)) (q (w 0x3f66758596809f 0x46c2b7836f1435 0x8d6102823e82c7 0x8f63208a3715f1) (w 0x203a018c03119d1 0x6ac41842e38246 0x6a440842f99026 0x130a17cc2f9034e))) (q (q (w 0x18e4566435b93ca 0x17121e6c6d10bf2 0x206a223c4b5088e 0x20a4008800d0026) (w 0x45408e8cda896b 0xa1414886848a1b 0x16861c68adc8a9f 0x1ffa363c20b1615)) (q (w 0x1f7e340868504ce 0x5f4154827d0909 0x4820bec19f033a 0x676187830d008a) (w 0x16ec21886430eed 0x1c72242c1b50b7a 0xf8a51bc6eb0ace 0x15ac3bb4acd8faa)))) (q (q (q (w 0x2f5256ec1b50ace 0x1abc25b47338e66 0x10ac2cb46af8d36 0x6d44764c9b8b32) (w 0x28b60da8a2c91db 0x1a3a1c1b50e85 0x6d43a34007836a 0x2e360da8b8c8e8f)) (q (w 0x1d223a9c1b50ea5 0x6d43a74749836a 0x1eae0da87aa8e9f 0x1e9a3d6c1b50f59) (w 0x6d43a647a7836a 0x1e8e0da87a28e9b 0x1dda129c1b504a5 0x6d45fb4777836a))) (q (q (w 0x2f4e0da8bd297ef 0x30f2650c1b51971 0x6d43aa4c3d836a 0x32e60da8cc08eab) (w 0x16220dac1b5198d 0x824122450b8a16 0x3fc4824cc180d2 0x1ed43f44cc781ea)) (q (w 0x1d3c3d545358a6a 0x25e04b819899ef 0xc7a67fc1190985 0x18542f84d03931e) (w 0x1042682c5a90416 0x1d0c3ab4d079972 0x73c3a787949a13 0x1eac3be8bf09a17))))))) (q (q (q (q (q (q (w 0x1c8a5f8c74f0e92 0x1fd634a87f50aba 0x4c0068011101d 0x1d4c2084d0d9296) (w 0x177a688c4511a1f 0xbca689c3110d22 0x19243bb4d15838a 0x1c1c38586e90dce)) (q (w 0x91401482409a2f 0x285e3568a168053 0x1bcc54486970e25 0x1a94099831c9a33) (w 0x846854d1b8d66 0x302685c2ef05e2 0x22e03782cb0116 0x198c38e84530d01))) (q (q (w 0x278e3a389e29a3b 0x1f6a68fc0cf19b5 0x2932690c55b0aaa 0x293618c8b670406) (w 0x348e29880ed1525 0x22ca692c1df0e61 0x185c48d48b38db2 0x349e279894a8c2f)) (q (w 0x3412694c20b0bf1 0x184c6154d2b8db2 0x30ae31d86370d86 0xfc2696c55d1301) (w 0xfd42e44d2f809a 0x18e42f885ef0466 0x123a698c63b0c6e 0x171c2e2823307ea)))) (q (q (q (w 0x18dc31c8d310d2e 0x13c44a543f58c76 0x34ce1938a3c9a63 0x274a5bdc6d916f5) (w 0x444111814701c2 0xcac169830f147a 0x1642f74d3580ba 0x16631d86390be2)) (q (w 0x34de55481011099 0x34e63ed87cf07c5 0xfc269bc0e11a6d 0xca411443f787ee) (w 0x34f627a891a9a77 0xc7a69fc4eb1235 0x138c48d4d418266 0x42469b892c9a87))) (q (q (w 0x351662d886e9a6f 0x351e16981f50619 0x1f024cac3271329 0x25aa6a4c125025e) (w 0x13c448d4d4b9a7a 0x353e6a188089a9b 0x17124c8c6e51321 0x18ec31b83c70d86)) (q (w 0x6ac292859a9aa3 0x106420f8d0d109a 0x237a6a9c92d0846 0x35560f681f50636) (w 0x33126abccfb1279 0x26144cd811101c2 0x1cb43698553127a 0x148c4cf89730e52))))) (q (q (q (q (w 0x24b42c586390c7a 0xd642a587129ab3 0x162c6ac896f0d7a 0x18dc21184190c7a) (w 0x24f46a288de9ab3 0x1b4c36a85530af2 0x18e46298d458e5a 0x1a446aa85de9ab7)) (q (w 0x237c36d82f105a2 0x19744cd8b4b1012 0x14540768d5b12e6 0xd4c389884d118a) (w 0x106431e86bd06b2 0x181431b8423083e 0x16743964d55813a 0x145438386e512e6))) (q (q (w 0x1ca22cec96f0c72 0x351631c863d1a8a 0x1b943428cbb0e39 0x16746a289730cba) (w 0x35644a58d5512de 0xac44b5892d0c0a 0x97412c82cf073e 0x16761d288a912ae)) (q (w 0x171c2e683c70c51 0x32ee361863b0c6e 0x237c58e81f50451 0x18e431e87290daa) (w 0x1d2460d4d458c0a 0x7dc071868d08f6 0x8a417b82ef0d0a 0x14fc19580171a1a)))) (q (q (q (w 0x1c4c42688c503ce 0x18f412c835906a6 0x18b4211841f0832 0x22a430288ff0c6e) (w 0x306e32e81bd0d86 0x1c74342858d133d 0x3556372865d0c0a 0x168c2738629088d)) (q (w 0x1c74342855308ee 0x1b94361863b04b2 0x3554686444792de 0x197460d896f088e) (w 0x32ec0de8d4512e6 0x1064158896b0b3a 0x17441cf8423083e 0xe9445489570c0a))) (q (q (w 0x139e30e8d50888f 0x20222cec6470eed 0x107c20c8cfb09ca 0x349c32e84470846) (w 0x2d3c4964c1b888e 0x18dc38985150a7e 0x246a29fc6b90c7a 0x108c20c854b09ce)) (q (w 0x18f431b87130a7e 0x152a273c84d0d72 0x139c40484dd09b2 0xd641a98713118a) (w 0x106431e8c1b12de 0xe9431b8423083e 0x13664ab84470d72 0x25cc26ec6cb0e51)))))) (q (q (q (q (q (w 0x18f41d2844709b2 0x1372223c39f0c72 0x34dc56c44d98e6e 0x6f40e288c505fe) (w 0x137612e82b11a76 0x1b5449e88df03ea 0x1ca434b86a70da6 0x13644b588a90c02)) (q (w 0x111c31e8639073e 0x14fe10c831a89cf 0x8ba273c3a509cd 0x237a5a7c32903ea) (w 0x108c6a74c1b958a 0xc72693c419083e 0xc62637c31b18de 0xb8429f4d458266))) (q (q (w 0x174460d86cf1676 0x25cc454825d073e 0x334a29fc44709ce 0x1e9c49686ed05b2) (w 0xf7c48d874909d6 0x32d456f85e10cce 0x7d469d81c70382 0x169447f862d0652)) (q (w 0x34dc4b746678c02 0x306e170835305fe 0x2b645708b2b1259 0x213460d81e9006e) (w 0x2bdc34b86a506a2 0xac433388df05c2 0x17441cf825d04b2 0x25cc45484470b5a)))) (q (q (q (w 0x14fc4b58d2709ce 0xbcc24d8bd2806f 0x15bc4c285770986 0xc64088812b10de) (w 0x10c411481ed03ee 0xe7c1588baf15de 0x349c27389730c02 0x22a41958447038a)) (q (w 0x7a66a58037118a 0x237c0fa83250451 0xdc46281c503d2 0x22a422386010562) (w 0x3b469f892c806f 0x237c1ac884d1696 0x13644b58c530daa 0x7a631e8639073e))) (q (q (w 0x11f4223cd4d1295 0x25bc320868709cf 0xb3425a82b103d2 0xdc20c8423083e) (w 0xe7c26c896b0c06 0x315229fc63d0c72 0x315468646678c82 0xb3425a82b10e72)) (q (w 0x180c20c8423083e 0x18e41cf84d912d6 0x2cae01b86410c7a 0x3434018847d1aa5) (w 0x2ebe211841f0832 0x21bc08d89851389 0x237c5d7858b0af2 0x1b542a98351127a))))) (q (q (q (q (w 0x2cac394872d0da6 0x108c20f82cd096a 0x18e41cf80370832 0x2cae29f88c50c7a) (w 0x2cac5d7c25d15b1 0xf4a29fc53f118a 0x173431080350212 0x10640ed82ff0b8e)) (q (w 0x3542595c63b0c6e 0x2614496891b0c42 0x11f432386869837 0x21bc2bc8d0d1a16) (w 0x306c08d8115023a 0x2cac46282d3064e 0x1b542a9893d11be 0x1cb434b86a70da6))) (q (q (w 0x108c20f84190e52 0x25ac4ab821d11fe 0xe9431e863909b2 0x107c16684b50562) (w 0x180c01b84190846 0x18e41cf84d912d6 0x231229fc53f0c7a 0x14fc4b78baf03d2)) (q (w 0xac427389c683d3 0x108c20f82cd096a 0x25cc01b865d0832 0x13cc2a544e783d2) (w 0x18dc38984230832 0x1adc39d83590c7a 0x13b44b784e712d6 0x3432273c4e712d6)))) (q (q (q (w 0x246c27784e11aae 0x1974211841f0832 0x271c23e8d3089c3 0x25cc270896b0cba) (w 0x107c16684b503d2 0xac401b84190846 0x1ca201bc91b09ce 0x1a5c17f41e98da2)) (q (w 0x1d4c56644b58d4e 0xc8c1ec8a8289c3 0x13cc1f28d0c89cf 0xdc1fa896089df) (w 0x255c34b85c687eb 0x7b40de81c50be2 0x18dc31c822f0462 0x32f42e2453f8c76))) (q (q (w 0x18dc12c89c78b8e 0xfd44544a838c76 0x1824307891b12ae 0xdc4b084ef12d6) (w 0x106420f84230c76 0xfd448d4b2b8c72 0x444651892c87eb 0x7ac019814709d6)) (q (w 0x964247824307b2 0x2fec49e807f05d6 0x1f0260dc6390c76 0x51c06c816701fe) (w 0x44408d886f0336 0x237c19382d30622 0x2b460d81ed0416 0x2fec03f806d127a)))))))) (q (q (q (q (q (q (q (w 0x97416683f51236 0x13bc4b5839f04be 0x108c31d803712c2 0xbac31c8419083e) (w 0x4cc651893c80db 0xf6410b831d0222 0x1b0c2f78059125a 0x255c2e386970d3e)) (q (w 0x7b41148a4b037a 0x22a4195863704ba 0x108c31d84ef12d6 0xfd631c8419083e) (w 0x32cc5fdc4eb1259 0x51c18580571946 0xf6402e841f1a6a 0x24f436c88df091e))) (q (q (w 0x18e431d85f10dae 0x1fe426e8b9101c2 0x1b5c54188df127a 0x17c44c786970db2) (w 0x22a4195853f07ea 0x13bc4b58b2b00da 0x107c20c86390562 0x25841cf863b0846)) (q (w 0x24b2036c2eb006e 0x13763a383f581ce 0x255c277c6131235 0xc944b08a4b1507) (w 0x13ac26e87589497 0x274c00c891b00c6 0x7cc05888ff0446 0x964167896b1496)))) (q (q (q (w 0xac401b806d04ba 0x1c6434a42cf9152 0x8c40e28a8289bb 0xdc4b082b1059e) (w 0x1b445483250bf6 0xdc30b8960859f 0xb3e03682cf0c2f 0x154c2b7873112e5)) (q (w 0x24f44378759898e 0x444099812b07b2 0x237c36c83190bf2 0x18ec31c863d059e) (w 0xb3e01b8961073e 0x27fa525c0ff028d 0x25824ffc7c11a92 0x255c036803709de))) (q (q (w 0x25ac1958229038a 0xac40f688a90bf6 0x1b430b806d059e 0x2a0e08a84c2859f) (w 0x246a595c6d118a5 0x258403682cf0c36 0x335c315406d806e 0x185c36c83211a92)) (q (w 0x23141708c9d0416 0xdc4b0839f00da 0x343462b892c859f 0x106416784f109d6) (w 0x24f40888423083e 0xc84095886f0266 0xe7c01b89610db2 0x1d62167c06d118a))))) (q (q (q (q (w 0x21bc16785ef07b2 0x444099812b127a 0x18e431e86d90642 0xdc4b0839f0c76) (w 0x1622167c06d118a 0x1b4439487310e72 0x18f40bf816312e6 0x12e4211841f0c72)) (q (w 0xfc45298bfa82c7 0x32c402c855307b2 0x18e431e86d10e62 0x185e25c863b083e) (w 0x124c2a98a950989 0x13ac558892d14a6 0xf641f88217059a 0x9742f885ef00b2))) (q (q (w 0x18ec0b1886f0972 0xb3c46f8639083e 0x1661cf803712c2 0x1d6607b81050f81) (w 0x2a5602b80530345 0x107c54a84f107e1 0x15402881a29837 0x68407b833c997b)) (q (w 0xb341198ab1096a 0x107c12e8cbd042e 0x1b4462839f0846 0x2a2c5fd41a1859e) (w 0x2a5460d83f11a1a 0x12e40d0848f07b2 0x107c211816310de 0x25cc46f86390832)))) (q (q (q (w 0xdc4b082cf0c2e 0x2a20d0c059073e 0x161c0d04233813a 0x1b4436b893d09e2) (w 0x107c31c85f11966 0xdc4b0863b0846 0xf9c02c893c8343 0xdc4b081a10bda)) (q (w 0xb340568c6080b3 0xfc45cf812d042e 0x107c12e81a100b2 0x3dc0b34059873e) (w 0x2b405f81470202 0x97c12e819f0346 0x132c1cf8423083e 0x107c02c83f7025a))) (q (q (w 0x16403688c480b3 0xb3c0b188de80b3 0xdc4b0839f127a 0x246a02cc05910de) (w 0xdc4b0805907ce 0x2b60f4897280b3 0x26942a98a9510dd 0xe7c16788df14a6)) (q (w 0x1641f7893d07b2 0x231205fc03712c2 0x15c026806d193e 0x16605f892d00b2) (w 0x85c02a804b028d 0x18e42fc85ef046e 0xdc4b0863b04ba 0x231408482cf00b2)))))) (q (q (q (q (q (w 0x13a44a540bf80da 0x213437287070a56 0x1b441a8897315b2 0x97403688c5017e) (w 0x2b6205fc03712c2 0x25cc426816395c2 0x59e12e86d106a2 0x21341d281630159)) (q (w 0xe7c12e863d0202 0x258431c806d118a 0x51c05f892d006e 0x8dc10b80550096) (w 0x23140b385f90bde 0x97431c806d059e 0x16401b89610c76 0x171a01bc0bf125a))) (q (q (w 0x97c12e895713ba 0x2dea02cc63b0c6e 0x34a2036c63b0c72 0x2b631d86390db2) (w 0xc6a05fc12b0631 0x1b1402c416385c2 0x12fc189405992ae 0x4b40a341679116)) (q (w 0x85e2c686868343 0xc6a167c13b0631 0x70c118439f8d3e 0x4ac099858887cf) (w 0x18a1fbc423083e 0x47457444b59a12 0x3d43e044cb87be 0x185e3c887a68bdb)))) (q (q (q (w 0x147438141cd839a 0x71463f47c18dce 0x1b94382494b8c82 0x27760de82f6934b) (w 0x2132167c385059d 0x15742c94a8b8a56 0x2dee02983f295d3 0x18e431e86d51501)) (q (w 0x2e7e28c85929503 0x2a2e1a88a8b133d 0x3ea60dc2d505dd 0x3ee24f82e9026a) (w 0x127e0e383bf0b79 0x16f60fb83df1115 0x222e3d381f30e91 0x318637384fb0e05))) (q (q (w 0x1ddc64fc6e90e09 0x25841ec80ac9967 0xc6402b83f099a7 0x1b410580ad0c36) (w 0x1b9456340ad883e 0x2a0639a8a809a13 0x552686c153066d 0x10ac3404155865e)) (q (w 0x1ddc32287031a53 0x34d61c283a69a63 0x18e431e86d51785 0x1d6464882189787) (w 0x68c36c8cbd1562 0x107c12e83210632 0x124c5314ab18256 0x352e3d081fc9a7f))))) (q (q (q (q (w 0xd8c1c6899710dd 0x353669e896b064e 0x25cc1a98a8b12dd 0x4040dc4a8b888e) (w 0x2b1c34485de9a9f 0x7b44b08d518cba 0x157425c80bf015a 0x334c51d40ad888e)) (q (w 0xd8c669c9891422 0x111c2ae80ad1aa7 0x27fc63489a8815b 0x14410c86d9063a) (w 0x68c0cf83190156 0x107c12e83850256 0x30ac1fa49a98846 0x7140df8957036a))) (q (q (w 0x18b45a582ef0042 0xb4c69e896b11fe 0x6d40fa8cb487eb 0x840e281bf12c2) (w 0x18b45a582ef07ea 0xb4c69e896b11fe 0x25cc1b683671236 0x12121faca8b118a)) (q (w 0x18b43098957038a 0x123c48d8c2b91fe 0x1bb44b083d908b2 0x7b40f78a3b0d12) (w 0x1c8c5c987211a8e 0x237c1fa8a3d1312 0x162c2c386391352 0x157425c8423083e)))) (q (q (q (w 0x2a2c462844712e6 0x29fc49643f59152 0xd6442684eb034e 0x162c01b83a70e82) (w 0x246c4378d3d088e 0x25cc22389a98aba 0x1b6461585ee9aab 0x18e4508866512c2)) (q (w 0x116448d87230c76 0x28ec34486ed07b2 0x26243918b930e42 0x299446f8d5506c6) (w 0x157445483f510de 0x34f44b5844712e6 0x24b21faca8b118a 0xd6442684eb01da))) (q (q (w 0xdc1d387411696 0x34f44b584470b16 0x258430d82449857 0xd8c51e8a1103da) (w 0x1fc4b980371856 0xfd405688df1236 0x25cc2ae8a8b118a 0x334c1ce4c2b888e)) (q (w 0xfd46158d5506c6 0x25cc2ae825f04ba 0x161c558425d888e 0x12e4211841f0b16) (w 0xc4496439d888e 0xc1445483f5930a 0x162c1ce88df163a 0x111c4b9855d1a7a))))))) (q (q (q (q (q (q (w 0x237a182c36304ba 0xcac19388a9015a 0x97469e896b12e6 0xc144c08bae815b) (w 0x231422389730aba 0x4040dd40ad815a 0x2b44d441bb930a 0x22a46a9844712e6)) (q (w 0x25ac54588c50656 0x111c4b9855d1a7a 0xfd4462430584ba 0x2c74193811b1152) (w 0x2b4437830511be 0x25ac4b9855d04ba 0x2b6223858b1a7a 0x51c025802b13fd))) (q (q (w 0x255c07081bd0b9a 0xcac5c282f105de 0x25ac18c863b0c6e 0x1cc525425d9a7a) (w 0x22a44fd89ff060b 0xb4434f836104ba 0x25bc5af89d1118a 0xe1c540858907ee)) (q (w 0x97c12c86d51786 0x12e42c58423083e 0xf3212ec0ad088e 0x9640f6830b19aa) (w 0x32212cc63b04be 0x1ec48d425f80f6 0x34dc1ad8111028e 0x2ebc1a8884d0a56)))) (q (q (q (w 0x1a121adc447118a 0x153c15a830d052a 0xd6c2ad858f0eee 0x23fc31681ab1052) (w 0x191c3228bc711be 0x1c1c373868d0e16 0x111c1a8884d0a56 0x2ebc12e8d3d163a)) (q (w 0x177c4b0435b918a 0x1cc43bb86d103de 0x166c2a9855b0cf2 0x1a24373835b0b2e) (w 0x2f1c38386450c8e 0xd44426852b0e16 0x18b431c863d071a 0x2b45d788df11fe))) (q (q (w 0xd6e12e8447118a 0xc3c0fa825912c1 0x157c08d8bcd0aee 0xd6c4374259888e) (w 0x97446f8b1d04b2 0x226212ccd3d015a 0x1c2c26186e70ab6 0x12e40dc81110e0e)) (q (w 0x24b42918493095a 0x111c5d7858b0062 0x46c62b435b9a7a 0x12b4011835a86c3) (w 0x24b424985231336 0x34dc12c88a90062 0x111c2c588c5175e 0x71465d895684b3))))) (q (q (q (q (w 0xd64177854b037a 0x18e439a8b2b1a32 0x162c31b84230832 0xd6e4548d3d088e) (w 0x3ca1cec11d0e91 0xfd6223852b0a46 0xfd42c98bc10e0d 0x4743a187530ed2)) (q (w 0x23fc3168cb5179a 0x13bc29f43f5888e 0x7d4111821f12c2 0x2e140e1895707ea) (w 0xb4c1938b4b05de 0x25ac12c825d11be 0x1a243aa43f79a7a 0x32d418884bf0bc2))) (q (q (w 0x1b444b081f50996 0xfdc2a9855b0e62 0x18f46a6835b12de 0xb4c47f862d0c72) (w 0x111c12c83271152 0x97446f8d3d12d6 0x1cd44fa435b815a 0xfd408d896f10de)) (q (w 0x246a1fac037179a 0x7b411f83f780fe 0xd6c056803707ea 0xbc41778021037a) (w 0x97446f82d3064e 0xfd669e896b04b2 0x73a20cc1fb0995 0x1e9c29387911a2e)))) (q (q (q (w 0x111c47f862d0eee 0x73c3cb8890883f 0x23fc57c87050e0e 0xa3414a85de839f) (w 0x1a24374841f0847 0x15542ad821d039e 0x2584396873512de 0x18f42a987310da2)) (q (w 0xbc417780210c72 0xd6c0568d4d07ea 0x237c1698447064e 0x34f44b5825904ba) (w 0x99410b8cc889df 0x7e420f421784d6 0x73c27786e9061a 0xbc41778021042e))) (q (q (w 0x1cd4368896f12c2 0x15546a6872d0e62 0x8741fa85530ab6 0x96419382d306b6) (w 0x18f4056825d11be 0x111c69e896b0c72 0x28f410f82ee815b 0x6740038774839f)) (q (w 0x2b60568d26842f 0x51a12cc5230e0d 0x3fc2f6425d80e6 0x25ac30780ac86b7) (w 0x34f46a743f59a7a 0x274a20fc4470b16 0x91c46f84ef837a 0x3841ad80691982)))))) (q (q (q (q (q (w 0x17ec69e896b006e 0x107c46281b9015a 0x111c69e84a70b16 0x6e21adc3f51152) (w 0x17fc4b08a130eb2 0x25ac01b80591236 0x17ec223858b1a7a 0xfd445484a7015a)) (q (w 0x213452888c4883f 0xd6c20f84470926 0x22a21adcd43127a 0x182402c43f587ea) (w 0x17ec1fa8d3d12d6 0x17fc4ab4059815a 0x1b46a4896103ba 0x2b42fd8d3d12d6))) (q (q (w 0x107e1938a8c80db 0x164462806d11be 0xdc122824703da 0xd6c08880ad0bf6) (w 0xfdc1fa8d3d12d6 0xde48d8bfb07ea 0x8ba02cc4590d09 0x1b61f180410092)) (q (w 0x347a02cc45100b1 0x261426080ad808e 0x8c21adc15d0926 0x1cca1fac019038e) (w 0x34e426243f78af2 0x14fe22b84c4888f 0x12b22a5c11d0ea5 0x1914343454f976a)))) (q (q (q (w 0x13ec60945ed9482 0x18b63e484110786 0x12b2199c3330a11 0x1a5231bc3bd17f2) (w 0x18e631a82510f4a 0x18ee3e483c3166d 0x130431ec45915e9 0x1fa429947338ad6)) (q (w 0x102c29947598f6a 0x1fa666884c08f4b 0x304231cc6330c71 0x192c38248298a3a) (w 0x32d43188d0e909b 0xb7a437c1f50bee 0x20e2199c68d0666 0xb7a454c8531612))) (q (q (w 0xe1419048c5865a 0x1b644b348df8db2 0x1cba47fcb090642 0x1cb40af84890902) (w 0x1ce44fe819f0b46 0x21ca240c0370af2 0x12264b288e311be 0x8b411882850401)) (q (w 0x1cbe22b87a88b47 0x235c55484811151 0x122442d88d111ca 0x13141bd811111fe) (w 0x145422b856b0ada 0x8b246fc493095e 0x1edc1bc48ff8092 0x24b61c68be29237))))) (q (q (q (w 0x21362b3884d1941 0x24f64718b5310e5 0x10444abc7a10b45 0x258631885db08b2) (w 0x8b2441c8830e61 0x1e540fa8b4f19ba 0x238a4b5c74f09c2 0x3374117496f86a6)) (q (w 0xa541bc4973845a 0x27fe00d8bb49353 0x232445e83f71195 0xb7a1fbc8b110b2) (w 0x34fc2084a818e9e 0x2a2e2b3856b0dca 0xd4c558c4f1123d 0x2cde1a9894e963b))) (w 0x2d0445e4baf963a 0x5e1cbaf1783 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(6,1053962173398220933),(7,954862087519248519),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(19,62871669684270893469147278),(20,1044931881915957381),(24,123159597981865),(27,235),(39,77078245480481981489201327),(44,57179906826288),(54,807168341448865030436876058665),(56,7674750854955835465861),(69,8633913991144248819845),(75,44863351597381040143491275976083636230),(78,15099961385),(84,11274756136),(85,927845989125062799),(86,21460868502579972841578500),(95,104465886920863),(105,10404368998033204142103),(109,981886983952621719),(125,959367336615452819),(126,9371909846632638414880),(134,76171071275208273185276037),(170,10404369016175280226331),(174,67),(177,1107989974220185766),(179,2454426608218827128124894301577254),(180,1135030266232471708),(190,579423041885830131666939723924),(206,688320656035441644330211852306),(208,118208171507848),(218,9683563503006389360226722564636575695824484450308),(219,7674633757517367353480),(220,74961665921338910543364244),(221,41210611658986026595257865393918369877),(230,262460819671553603842240454660),(231,18740416487090127597084713),(232,10773348927599370608644),(233,8560104498502420471974),(239,1148546560659218604),(244,9445881521099197178046),(254,10846928735012546469894),(255,10847144907794660253702),(256,10847144912193109417990),(267,14290539747243178506192709895837499396),(272,1031423832416747653),(274,9445881521099733713007),(275,1108016912255041711),(281,15100870713),(282,6494042136800291520647),(284,87046238103985947683291152),(285,68726725287965),(286,68726456885284),(297,1806001728584532012),(300,68727664812117),(302,92918800089221),(303,936859235224002702),(314,572010485164728352),(316,125355601207437),(334,1053947328648847525),(343,68726255525917),(353,572011034853392434),(357,128655344148625),(359,118209782268063),(367,14905230450026009223186),(369,8264857500384752599136),(380,711654512695975969),(381,1076477972109123718),(385,53332488200209),(386,92919269867653),(395,1040435979809603759),(396,104465886920854),(400,1107989974220185750),(409,8194326240411312030649116459950098),(414,119858915401874),(416,9076897086833086128283),(417,8389607469),(421,128655008579741),(429,28412966877247168575610884),(430,139103925870766),(432,436896998315450399),(436,572024229194063903),(443,1432213954964668446),(445,105011816611870),(447,128655679651999),(448,140203437580460),(456,1040435979809628310),(462,119989097627488584571437060),(463,1108020211259728038),(468,80273342496835),(472,216060880781411),(473,108311694327940),(474,109411205955716),(475,116008275722372),(476,124804368744580),(480,1459212463857246212),(481,1459221259950268420),(486,77077544414117043620905126),(489,954875284611965060),(490,9408884439712303276198),(491,1026937276696404100),(496,1468220762757849094),(497,1468229558850871302),(498,9187550532977523703905),(499,31434137584033785293373445),(504,963883583378350214),(505,1035941177416278150),(506,31435797804511218035236869),(507,54406311020664021645164574),(512,631423777164660390964994629766),(520,15053020595190753755202),(522,112709740839044),(524,468430991934283783),(525,113809252466820),(527,544965795038674966),(528,120406322233476),(529,468430992672546863),(530,224307217989731),(543,67707446857794294348103816),(546,1098977826827509908),(547,17614339972785212019921104479910543366),(560,69824827482127),(563,1153061706366836926),(576,631417430230369983511210991766),(578,17614380564842425028692158333682303012),(580,76169005032684441536217118),(582,123159329702032),(583,1071984270166769830),(591,3837377684775725506565),(594,981902380739747986),(602,2435051291319650533380),(613,3837386685925653004295),(617,122608969900183),(620,1148555360645005502),(622,4685914399718014181426),(624,30830486412040401280090116),(627,609126650398519927660924878935),(631,743160462661034004),(641,52232909922324),(643,1270082716897075218),(645,8265145769249180598430),(646,215421516141055859897210675204),(649,9408852908469007302810),(666,20605184100368234344513846969725632540),(670,1139531116677685405),(671,427889798859579414),(677,123615875086332472095555588),(678,14295564328),(679,2028468767025094827514121668313092),(680,6198817630840223883304),(684,436899197338517535),(697,16913375436),(698,579423947990079194407487381654),(699,51682885394454),(702,1116994974048518160),(718,2535571103424878000936832075251758),(720,9445881521099733999775),(721,5963285945831437142463892603076614),(723,213861857525859),(725,1026938371174006870),(734,4464575992130506661895),(735,468429892825489444),(737,1049447026616762533),(740,1062977070777794724),(743,11601851321933478112127283614826985679610540244996),(754,125357748363356),(758,563007133730840624),(761,125906229469331),(763,495452590638030889),(779,1319612968828518444),(790,8275485591804860788177345702281220),(795,3837377684775725842509),(796,14757877189211370979346),(797,67793163348704680587203968074812768260),(798,572025878461669447),(807,13429788191944442740780),(809,73752924623204365970473093),(810,138554371768492),(811,130307430383788),(812,138554371571884),(819,4612154448320481591313),(820,13503584176538181550126),(825,131407076245678),(826,139654017433774),(855,1022438075987951764),(867,1148544910854865065),(879,9408961004756541432034),(888,15053110685878018850874),(890,837769598127751184),(893,140204578291884),(894,1144052860663316666),(915,77380661420849021262217422),(918,1153061708313116862),(919,117571947095157761389420610),(921,572025877991931983),(929,1751936540138848260),(930,8191210140077953040531),(931,1769950938648330244),(932,1787965337157812228),(933,1121526065091354820),(934,1751958533056086060),(935,1823994134176776196),(936,3318039),(937,1842008532686258180),(938,170161456337575601869779078897910964961286),(940,2515281263158786803703400460992540),(941,3252489),(942,3350793),(945,3350797),(949,3252501),(951,3350805),(953,3252503),(955,262470492037476332793191841836),(956,3350807),(957,3219739),(960,3318043),(961,3350811),(965,3350817),(967,3219749),(968,3252517),(969,3285285),(971,3350821),(973,3252519),(974,3285287),(976,3350823),(977,1769972931565568044),(978,105181121531399714988720156),(979,1783483730447679532),(980,14352044320389790793794),(981,1819512527466643500),(982,1842030525603495980),(984,3350833),(985,14499618272979467206722),(986,14794766178158820032578),(991,3350847),(992,68726725238869),(994,3252549),(995,3318085),(997,3187015),(999,3252551),(1000,3285319),(1001,3318087),(1003,14942340130748496445506),(1004,218259904036963),(1005,14610298737421724516418),(1006,222108194734179),(1007,2515291169097210980392989583048770),(1008,8634116662475879710870),(1012,98531217857769513719308294),(1016,53332018831392),(1018,544472392338743929706584993514618278592562),(1019,756685010740740136),(1020,1026940575633997924),(1021,109960961769604),(1022,954843394345042004),(1023,307042076661112988414421516332),(1025,1134987379439861884),(1027,1144034165945630846),(1028,981902380337037398),(1029,819735405523927094),(1030,1035908187637710950),(1031,1008886589873487968),(1037,657604719426961424),(1044,8389353557),(1049,4685909891720273322016),(1053,10067443733),(1054,140204713001143),(1062,1416267481563032159949807070412337272437858359),(1066,8781695141208258961583),(1070,140200014823574),(1071,100615380787239),(1079,1148625866756142866285768114191956277628813316),(1083,140204713033911),(1084,69822476669742844266422359),(1085,140200014921878),(1086,810728206269186100),(1087,4990047236500344315685013342699654),(1088,100616656552071),(1089,631424986976067842365201383504),(1090,99515802632276),(1091,8449599694789079015572),(1092,40878466961410820634091620507504132230),(1093,17613609726801645310645872814238875652),(1094,544996034964398118),(1095,1148555360644874430),(1096,15053034108739421585474),(1100,4612176960270029594628),(1108,6678423998696555724828),(1113,1040432131183288470),(1114,32644834507256671550906388),(1122,14905252968024146075666),(1126,1491011),(1127,73752924623199417563848796),(1135,41874353235931896687978217937870176276),(1139,563007134804648013),(1140,3837377668281105031209),(1142,2150098842999179771801091845554182),(1144,73752887527039391577047177),(1146,1117012568181407864),(1147,1031424932129833108),(1148,108314177495172),(1149,1031424932129874068),(1150,1116993323036344440),(1151,31434690999862946835791879),(1152,8560329705973257527462),(1153,8523301078498788278405),(1154,1116972980930379896),(1156,8560329705973257527465),(1158,77380587633871626778149068),(1165,14462814841979846115358),(1174,1148557008704356511),(1182,9297906693159451541534),(1189,563006585048571945),(1195,8295763050251379241217826500968454),(1200,10140327370247743785153733803335013936508780478470),(1205,90552450311710188280770736876116738880890148529160196),(1207,100067705847862),(1209,5922721126019670882801484392628228),(1213,1049461872507076812),(1214,463924093772251215),(1215,1035927977974374454),(1216,69827377741886),(1217,572025877991710751),(1218,51682885672982),(1219,68726255427661),(1220,69825297276990),(1221,572025878662799391),(1222,113260906135695),(1223,1071984270166614182),(1224,69827377815614),(1225,66498963570875804693971084),(1226,544969643463712790),(1227,3210012722792375951391),(1228,9445881522748330311893),(1229,50583374045204),(1230,9408965512753543889007),(1231,8523849820),(1232,954846142989500446),(1233,549493036112338997),(1234,8523849836),(1235,572004987136565279),(1236,11732696745459447185438),(1237,495453140528439366),(1238,2039892),(1239,983124),(1240,2039904),(1241,16644841592),(1242,983136),(1243,12080283700),(1244,436896998315434013),(1245,1148505326489878670),(1246,117109263433768),(1247,123158791979092),(1248,15033172052),(1249,1843284),(1250,786516),(1251,604186074354943536044875022504),(1252,786518),(1253,15101247574),(1254,1843286),(1255,1148518521434792086),(1256,1148518522240098454),(1257,544965795038658580),(1258,572017632124526614),(1259,1107986125593690175),(1260,17046683744),(1261,10603986974),(1262,90713467822100),(1263,12214501430),(1264,8412724170455587283040),(1265,19949268407121976427069444),(1266,8389361747),(1267,81919253839900),(1268,128655344148649),(1269,12080578612),(1270,252231819058339855),(1271,10469769244),(1272,109961162686516),(1273,136905640345652),(1274,140754602557599),(1275,1148522370866495638),(1276,855784545856962695),(1277,100616656642183),(1278,1148541610709139598),(1279,30225949706249592599814150),(1280,1153061707843035311),(1281,8191210153273300607126),(1282,983126),(1283,855784546259771542),(1284,47834460618772),(1285,69825297342526),(1286,116010759012502),(1287,1148518522240155798),(1288,69825901346878),(1289,1040442026653720711),(1290,8191340744467146784910),(1291,1153060608667254963),(1292,1044934630963486856),(1293,572008835561537558),(1294,711649014467035166),(1295,999899734335545494),(1296,140749770711190),(1297,68727664812061),(1298,9371954918370892693659),(1299,45633491083284),(1300,9445881522749001547998),(1301,73752887527039391577047172),(1302,2150190453584585897409895756611588),(1303,623995532908949338447685451972),(1304,572004987136368662),(1305,30790016999460),(1306,11990861078954968186946),(1307,69826371084375),(1308,1121496924677243028),(1309,572010484829143110),(1310,279253966913970214),(1311,3837386693623106936873),(1312,68725181653069),(1313,609140252437304072374379004052),(1314,75566866777478066511241399),(1315,572024230200983633),(1316,31435797804513967284232230),(1317,86321730224261),(1318,77077654932443652016119958),(1319,69827377856604),(1320,436895898602479645),(1321,51682885673030),(1322,1121500773102272671),(1323,68727664713757),(1324,1153050159279759517),(1325,53332622442513),(1326,140204444549301),(1327,8191210155471250104470),(1328,125357748363373),(1329,563017029335531597),(1330,4686017978109585170463),(1331,8634116660276118233255),(1332,1026913082406707240),(1333,31435871591491361701224486),(1334,563009333223923732),(1335,1040441476292984872),(1336,563009334029361220),(1337,9408893420522138075286),(1338,68725986992196),(1339,109960827248721),(1340,69825297104947),(1341,436895898602283028),(1342,76168082578372321199407124),(1343,436900846605959197),(1344,163425616602537183589726994436),(1345,423386199232012307),(1346,108308070047826),(1347,486445941139071012),(1348,9445881522749001547966),(1349,1010197460063806521014512951362),(1350,252231819259592726),(1351,8560320698775009263749),(1352,8389361715),(1353,563000534714720276),(1354,999908531435200647),(1355,9003002017000365522965),(1356,9371909852130196578344),(1357,81919790997589),(1358,9933226007),(1359,8389435484),(1360,382836758209249309),(1361,572010485164269597),(1362,68727664844892),(1363,30790016999444),(1364,562997787881611284),(1365,10067542025),(1366,9932300297),(1367,17047691390),(1368,16913277052),(1369,67103426624814251014062222),(1370,15704957102),(1371,495453140528291910),(1372,562997787881807901),(1373,69827377766485),(1374,1121500773102297238),(1375,436900847075696657),(1376,4686035998007800078353),(1377,1153050160219463825),(1378,572013784303329321),(1379,69827176489054),(1380,562996688168656916),(1381,128655679742124),(1382,1837524728295251974),(1383,9445881518896482418832),(1384,1153052908998426768),(1385,9408893443612016353430),(1386,1157548807681933404),(1387,9372062948129113825311),(1388,12148129916),(1389,15704899741),(1390,2576128491667288936085707345477676),(1391,495453140528439334),(1392,69827377668125),(1393,1107994922022486151),(1394,139654017376430),(1395,572016533284118576),(1396,572010485164728400),(1397,69825901404230),(1398,4058752127206894788649),(1399,544994935452770340),(1400,1153050159749660829),(1401,554003234286264390),(1402,69827377872990),(1403,74357424264358147099336872),(1404,8389607525),(1405,9076838540034976899143),(1406,105011884302430),(1407,77380661420841874503426226),(1408,563007134804508708),(1409,9372081014208897974367),(1410,140750240473255),(1411,1153050159615303825),(1412,140200014946454),(1413,140200014921894),(1414,1843320),(1415,15100985398),(1416,1134986279256465449),(1417,109960826855465),(1418,572025877991768095),(1419,1035945576267300947),(1420,6443163731),(1421,1026899886588960809),(1422,15100977276),(1423,74960079208566763698167890),(1424,9372080997165997981781),(1425,1153050159279866015),(1426,9076843046387410083975),(1427,100615448461398),(1428,9482563298827141521544),(1429,1148557009174192318),(1430,124806717800596),(1431,140753528930479),(1432,9150490359409638965264),(1433,9408911461862038347942),(1434,1153056756819443887),(1435,123157450031200),(1436,1153061708783009975),(1437,1121500773102297223),(1438,954842291477291049),(1439,572014334193483814),(1440,15100969012),(1441,16980459694),(1442,83019436843093),(1443,562996688168853533),(1444,138550546129052),(1445,66524144902164),(1446,1139539363686178961),(1447,36573843430010865532084232),(1448,69825297104955),(1449,100616455315606),(1450,1116992775226073129),(1451,1116992766971650089),(1452,69827377872958),(1453,262473514794756239832709087236),(1454,1031423831812767891),(1455,140200014946463),(1456,77380587570812985120686244),(1457,633902378211967181993612247199),(1458,563003286043746333),(1459,9408893420521936748694),(1460,122407650373614628820762655),(1461,1035926878865449012),(1462,436900846605951005),(1463,9002835366219214913669),(1464,1026919679208005684),(1465,125357748330601),(1466,1135032458745421929),(1467,756658069954011176),(1468,824257697989820468),(1469,1035941177416278159),(1470,454894352247177257),(1471,140749770719407),(1472,563016480653590596),(1473,9003002017000365129797),(1474,563005482517045289),(1475,792713258406576209),(1476,1747442840008957956),(1477,4612172464368527310884),(1478,262468981064678267941168398340),(1479,9445881522749001416894),(1480,4464566959640202780692),(1481,69825498669118),(1482,15053020599039849799746),(1483,123314344747336099095494722),(1484,436899193781739549),(1485,279253966913716243),(1486,1107986125593763990),(1487,563003286044237904),(1488,136354743525417),(1489,53332421550148),(1490,572010485097168925),(1491,140204712845471),(1492,4501496501875354673202),(1493,2066283061725517496327),(1494,1148557009710989502),(1495,12147720288),(1496,6494033123002691993736),(1497,3726494533608875917317),(1498,30225949706249592599789572),(1499,486445940736655439),(1500,572016533284118608),(1501,1153058410180968631),(1502,2064491),(1503,4612154448320481894436),(1504,12080382004),(1505,8322285620),(1506,8389484636),(1507,8389361723),(1508,9408965508355497582782),(1509,69827176046639),(1510,3468379729814993813526),(1511,69825296998447),(1512,3984965149810598518789),(1513,3099395315889445421062),(1514,9445881522747390484639),(1515,58830852235300),(1516,2066283061726054572070),(1517,1117018060303040604),(1518,4612172464368527310916),(1519,468430992672219143),(1520,468430992873758767),(1522,3837386691975785865248),(1523,12147720220),(1524,9298163434072474353694),(1525,1459212464192790532),(1526,860218318844739622),(1527,11732696752056516853790),(1528,79327204186965461012833467434564999974414723166814212),(1529,8523702366),(1530,12147720299),(1531,3431436709216217350150),(1534,77078356151936474907336882),(1535,108312969494662),(1536,31434137529985090864611333),(1537,68725651152941),(1538,968378385771700374),(1539,58830852235332),(1540,69826370846779),(1541,5719867316399970477297095736967180),(1542,9297726534876007923742),(1543,12064648055249806393410),(1546,1153061708313116831),(1547,572010485164277791),(1548,122408425186410819356295234),(1549,32439351549988),(1550,1004420927826411550),(1551,77078245480477032680317118),(1552,1130537659036631188),(1553,9076798001593969074199),(1554,4501446951832817950743),(1555,68726725247067),(1556,609136625549358428175966994566),(1558,7674638264415529607308),(1559,73752924596187168735658117),(1560,3800281511003225767943),(1561,936845489248256133),(1562,436893149621911583),(1563,1107986125593895081),(1564,15905824860),(1565,5172623582532897679568863211782182),(1566,1886474563802689474874628349550598),(1567,7416347802642181816360),(1568,140203437580469),(1569,68726456885316),(1570,15100870696),(1571,123706333118504),(1572,563003286043754525),(1573,1026913082138239016),(1574,563003286044188704),(1575,50780714031842564631756829),(1576,131404995559591),(1577,1148557009711120574),(1578,486445940870610961),(1579,436896998315253782),(1580,563003286044188752),(1581,423386199433338911),(1582,9113515823514512384134),(1583,6678478012752811696168),(1584,68726725271643),(1585,1044935730206638215),(1586,436900847075713041),(1587,1153058410180968679),(1588,86321730297989),(1589,139099495530524),(1590,131407076384942),(1591,74357424264358147099312296),(1592,1153050158138892433),(1593,1121527164602982497),(1594,1153058410180960485),(1595,69827176415311),(1596,9445881512302029824157),(1597,99517077618728),(1598,9371702663459204046949),(1599,59380540940324),(1600,2555846082366163931527589801771038),(1601,9445881505701805940886),(1602,53332622434321),(1603,436899747228540957),(1604,981901280825409620),(1605,69825498636355),(1606,628911624662493794067850821662),(1607,954849442665644116),(1608,92918800089233),(1609,17180385329),(1610,675614716601188420),(1611,139654017433777),(1612,81917374799922),(1613,53332622811168),(1614,1040435979809603750),(1615,8389492795),(1616,2576128490155799620174094440783916),(1617,47834460635158),(1618,118209647952019),(1619,170158797759864816824706172686144343425028),(1620,9003056070092773687460),(1621,6308945987),(1622,122602056712224),(1623,563003285440184388),(1624,9408911461862038323398),(1625,2535568627544799430176282276905004),(1626,391843957598109715),(1627,1148541614937571536),(1628,15089819494550180372486),(1630,999903582089371783),(1631,1040457421293019305),(1632,1044935730676441223),(1633,69827377766429),(1634,74961665921338909268279441),(1635,1116979029250982008),(1636,4612100380382988746797),(1637,16040902799),(1638,1148546562940919965),(1639,3210102794784923336711),(1640,1468229559052197894),(1643,125906229543045),(1644,13503584176538181550119),(1645,19949194611137382822494212),(1646,10773348927599706152964),(1647,563007134804705316),(1648,631424986976139899957829845014),(1649,127005875388591),(1650,572010484694507549),(1651,1098994319703179412),(1652,15034130528),(1653,1144031963700273247),(1654,121502545199184),(1655,436899746758762513),(1656,1067469673342738564),(1657,9261373532570748764310),(1658,631423777755100336306609701014),(1659,262463237744553761983627837444),(1660,572025879065796695),(1661,572025879535558743),(1662,563003285574426644),(1663,423386199231815687),(1664,8818336396986193051784),(1665,74357719601440899416244374),(1666,9076870067985376010409),(1667,2150158272886700134584118252052486),(1668,69827377815646),(1669,2028404385377269767271806780194822),(1670,5719941592802475295674364483305490),(1671,262470492037476332790507159556),(1672,2150158271677700505475193753354244),(1673,33249297426071185527193622),(1674,3726494533608876089364),(1676,77380661434355422500454590),(1677,118211661512887),(1678,572024230133956687),(1679,19949194611138482535448580),(1680,119687567288493311217205314),(1681,562996686424023069),(1682,631424986976139924156146180268),(1684,495455339618738253),(1685,1071983720276615337),(1686,572025878663061566),(1687,963883583378350217),(1688,170161456418732482824153409256714609737772),(1689,544969643463712806),(1690,140749770719391),(1692,262474119257666047147430658054),(1693,36573843213834234657816612),(1695,563017029469773901),(1696,1108003718115508390),(1698,118210252169382),(1699,3800308533151081603113),(1701,15089679871965743341574),(1703,614085967227608361769584795798),(1704,572014334193680422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ba240c38d0901 0xd444224be386a2 0x2aa45f18bc097f3 0x255c2124bfb9786) (w 0x8b24abc22d0bb2 0x27fc0fa8bb5004a 0x11fe15e847e9823 0x2c24609c35312f1)) (q (w 0x2174458496f92de 0xf0a4b7c96f1196 0xfda3e3c7950f8e 0x27d21fbcc0d06a6) (w 0x25e44398c2b8e72 0x334e59b8cbb86a6 0x22a266ac2b11782 0x2b4c41b4d1786a2))) (q (q (w 0x345c45e88cb1162 0x120445b4ad3806e 0x22f4465883710b2 0x7c43bb448197c6) (w 0x148c5f34d1787b6 0xd6441b4d278a4a 0x148c46485251a6f 0xe1c18e4d3d9a4e)) (q (w 0x114422c86809a87 0x2f9c69b88c89a93 0x12bc69e8bfa9a9b 0x14c459b4bfb8926) (w 0x28426a9c351108a 0x353242fcd5110be 0x8542fa4d4d8a4a 0xdc565831c9aab)))) (q (q (q (w 0x147c2978d0e9597 0x646004d5781d6 0x6401082309803 0x18d431986949ab3) (w 0x14744b08af49ab7 0x11c0ae8be70a5a 0xd6c00c8021045a 0x124c26082eb17f6)) (q (w 0x26045f34961930a 0x8411689610616 0x26145fd835b0032 0x2ac44a7496185d6) (w 0x25842988bae9abb 0x258404e8d5292c3 0x354e15987a692c3 0x247a6afcaab0461))) (q (q (w 0x253a6b0c4f115c2 0x347c1a98d6115c2 0x12b42608023008e 0x2fec0ae8493130a) (w 0xbda4b0c96105d6 0x1bb41b44d61837e 0x1164375841086d3 0x1e9a6b1c7230e42)) (q (w 0xda46b183711ac2 0x359e0e28bb49acb 0x1304023811513a6 0x12bc258842f130a) (w 0xdc453c4d698926 0x8c26b5c7a705de 0x25845e04d6d8cfe 0x274c0e18d689adf))))) (q (q (q (q (w 0x12c42178d649ad3 0x11c3a98749095e 0x278c4c284930982 0x124c260804702ba) (w 0xb5c1784d65930a 0x2fcc6b2cd651ae3 0x35d60e182f69ae7 0x5746b48d739ae6)) (q (w 0x176c51b84109aef 0x1742d1822d07b6 0x71447483bd028e 0x10c45dc84e09af3) (w 0x3bc1e184050852 0x35ee65c87c901ce 0x1e9c1b886650e45 0x2fcc3a481bf06d2))) (q (q (w 0x130402380e701de 0x35ea6bec9850926 0x1d1c3cc8bf31af2 0x38465c80e701de) (w 0x44424984c1008e 0x10d42994d79930a 0x8042ed8ae7146e 0x35ac12482bb0452)) (q (w 0x35f46bc84ad06d2 0x3b437f8bf313c6 0x1e6465c87eb0e92 0x130402380ef0e8e) (w 0x35dc07389850926 0x2f425a4ae782ba 0x2df26bcc2311ad7 0x6fc1774d7b85a6)))) (q (q (q (w 0x35fe1b38b509afb 0x360616981bf0b9d 0x360e6bd8d7f05de 0x39c57382d31ab6) (w 0x11c0ae8d7701de 0x35bc4c284930982 0x35de0e28d8095cf 0x36063188af512d9)) (q (w 0x35966c08d751ac9 0x11643ed851d0a11 0x260457a8a63031a 0x1d244f18d5d0dca) (w 0x5746b280ef01ce 0x261424984c1008e 0x26c02d418d9b02 0x35a40778d8294c7))) (q (q (w 0x6346b2c2d3022a 0x11c5738d6f1b02 0x57424989850982 0x27419588bc831b) (w 0x278a0c6c961031a 0x57453f80eb034e 0x11643eb4961819e 0x1a3453c871d118a)) (q (w 0x25f42d14ae797e6 0x1dc43ba87b30f3a 0x345c3cd85a29ad3 0x16626b7c22d0f4e) (w 0x36066b18451030a 0x47c1b482bb1add 0x2e8c5e785211ad2 0x8c0108d59095a)))))) (q (q (q (q (q (w 0x5744b0835b0032 0x124c260804717e6 0x33426b4c985019e 0x164c2148bb5158a) (w 0x1d4c29287d5095a 0x1304023815d1a3e 0x35a44c280cf0926 0x1bb415d87ac958b)) (q (w 0xc2c29087211ac6 0x356411684ad179e 0x2b1400c80230042 0x26140ae8bfb1ad2) (w 0x6345f984930982 0x14846c08b96958b 0x10a46b14d6997e6 0x165c2c98d81830a))) (q (q (w 0x32e44f18d69095a 0x5746b980ef01ce 0x124c260804717e6 0x5745628d65130a) (w 0x124c260804717e6 0x2e5a562c18d130a 0x1c7408f84590ef2 0x2fcc0ae86ed06d2)) (q (w 0x2f3c05d4d65808e 0x1ef43c48373035a 0x47c2cc87510ee6 0x35a46b1845108b6) (w 0x11c5f9815d172e 0x205a3b9cd650a42 0x23226b4ccc506a6 0xa441154d7397ce)))) (q (q (q (w 0x176c1154bcf979e 0x1eac6b482b907c6 0x2fcc2c58723179e 0x1eac15c80b88457) (w 0x8ac1b881850322 0x5743eb87b30f9a 0x6460238bf30222 0x6440d484510b31)) (q (w 0x1de408f8d731ad2 0x14842918d650ee6 0x7401084ad1746 0x33c66d80190046) (w 0xca45fd896101c2 0x13040238ac50656 0x6342c589850222 0x124c25c84a70dba))) (q (q (w 0x70c6b3401d82ba 0x12c417b842f02ba 0x124c2608047095e 0x1f720c6c32b130a) (w 0x1f7434a41918fae 0xcac6b8818c8457 0xd6441c418d97f6 0x1b541c38a888ee7)) (q (w 0xaec15a87a6958b 0x2f3e21a864e9747 0x3596296851d0fb5 0x212a6a9c2b91aa5) (w 0x252446e8971199a 0x150441f4d67806e 0x6cc04b45419226 0xa1425a822c9ad3))))) (q (q (q (q (w 0x5743a487a71aa6 0x361625a85a29b07 0x5bc6ab845b0331 0x1ba4384416f82e2) (w 0x1e9620287a49b0f 0xa3e146828f0331 0x8a414482870331 0xdd404b4d89851e)) (q (w 0x6cc0cc40979b12 0xa266a98289050e 0x1a0c6c5c47f0d01 0x193c27f86950bae) (w 0x11c3d284e10a66 0x61405e44ff82ba 0x8bc25a80950532 0x175c144809582ba))) (q (q (w 0x28b43d381570d2a 0x1d243c4877d0de2 0x8ba144c15d008e 0x60c05d464f9ad6) (w 0xaf46b441838366 0x93434a83350662 0x35ae2eb86809ad3 0xa2614486871ad2)) (q (w 0x101c21b84350856 0x1f940df82ed09fe 0x1d243c487671002 0x11c3f587a509c2) (w 0x8a2215c0cf02ba 0x13fe0ae8a2d1b06 0x1a1205bc0b70d09 0x176c05b81990166)))) (q (q (q (w 0x5741188229096a 0x354c0d980968167 0x9241ba80b3012f 0x1d9c3dc82d509fe) (w 0x13846b387490f12 0x14cc28082ef02ba 0x25c13740b38f4a 0x1ee416a815709fe)) (q (w 0x1d243c4877d0ece 0x25e1778d6702ba 0x2cc2038437086a 0x278c3d284e10856) (w 0x57402380cf0fd6 0x60c14740b39ace 0x1d243c480950446 0x6cc5f8409582ba))) (q (q (w 0x1e9c04a8d53050e 0x21c34a86e902ae 0x1df43b081bf05da 0x57406787490f12) (w 0x1e6455685a2812b 0x124c26080470e8e 0x1f7404a815d130a 0x3594228845907b6)) (q (w 0x384059852d0a3a 0x1d244f18cb90656 0x57406780ef0e9e 0x124c2608d67008e) (w 0xa2204ac0ed130a 0x1d9c0df82ed0e16 0x11c27087490f12 0x138404b80cf02ba))))))) (q (q (q (q (q (q (w 0x101c21484310866 0x2542568bb5080a 0x3bc4f18cb90656 0x359c0ae80cf008e) (w 0x3b44c284930982 0x71455585a2812b 0x1d1c3cc80e10222 0xcac00e809501de)) (q (w 0x261406784c1008e 0x25e249815d031a 0x2bbc27f82671abd 0x359c0708111038a) (w 0x7404a80ed01de 0x33c26080470656 0x25c249818d130a 0xcac04a81c51836))) (q (q (w 0x193a04ac18d003a 0x16c4340409782ba 0x168c15e84b48167 0x1a543ee80b3016f) (w 0x25c14383750662 0xf6c462896f03da 0x5bc228845908b6 0x14c40b981711aae)) (q (w 0x1ee43a789e30222 0x18e43a387990e92 0x1304023835b000e 0x5744c280cf0926) (w 0x2f40c581768167 0x176411784b5034a 0x1c2c27086f10d2a 0x1014203842905be)))) (q (q (q (w 0x2ed4125826b04d2 0x1e543a989e303a2 0x5be023815d0e9e 0xa5414b81a50331) (w 0x28b41178adf096a 0x1e9c205814d09c2 0x1a1a0a6c15d0e92 0x1bbc34a418388a2)) (q (w 0x1044199814d0317 0x16cc1de85b70306 0x1d4c4f1816f0382 0x11c00386390e9e) (w 0x4446af849302ba 0xccc0c587a6829b 0x1d4c270841117c2 0x1c31c874f0e92))) (q (q (w 0xef42db8d4902df 0x124c1328cdd0b66 0x60e0ae874f0f2a 0x12d437889570d29) (w 0xb7c6c18d531806 0x18e43a787490ea6 0x1a020c5c15d000e 0x1e5425a89730bb6)) (q (w 0x5da124c15d0e9e 0x62c0a58249034a 0x10a4218843309c2 0x5745da8405080e) (w 0x5743a48ba28297 0x1d1c3cc80b68317 0x16940b740b782ba 0x62c12580b707b6))))) (q (q (q (q (w 0x5340c1814b077a 0x1c31c80b3095a 0x3840ae835b13c6 0x124c2608047019e) (w 0x3ac56940b3930a 0x4440c6801d0166 0x22f2059c095130a 0x2744a888d71612)) (q (w 0x261408880950166 0x7bc3d34095803a 0x12c42178bb48167 0x1e942a740b7895e) (w 0xd64429414b880a 0x1af438885cc829b 0x3bc0e189d282df 0x124c5c880b68307))) (q (q (w 0x1fac0a5418b8306 0xa54341414b8ea6 0x1a542eb8682831b 0x356c0c681b50662) (w 0x362a0c6c15d09c2 0xcc434a85d71a52 0x2f3c0c68a6b036a 0x1d4c40087e51ab6)) (q (w 0x6360ae84e103ea 0x1a52124c2930131 0x29ac0da83311ad6 0x10a42188433012e) (w 0x6bc0c684ad176a 0x1e241698d5b037e 0x13846a3824903ea 0x1d9c24980ed0296)))) (q (q (q (w 0xb4c177815d0e92 0x9260ae8d78831b 0x6361698b7d0319 0x21c37480b3012d) (w 0x1f74202845b0d2a 0x1d3c6ad84e119a2 0x1d243b087530faa 0x10c438540b382ba)) (q (w 0x359465384ad04df 0xa1c3d342898e92 0x87c3748a3d051f 0xf6c3ee80b30d2a) (w 0xb4c6ad81bf0512 0x5743a787490926 0xb4c0d782ef01da 0x3b40ae87490f12))) (q (q (w 0x60c0c5818d16fa 0x46c08a815d05a6 0x230a059c329023a 0x25aa0c5c9491976) (w 0x124c26081111556 0x261408e811501c2 0x16820c6c15d0652 0xa643d342938da2)) (q (w 0xa5e16c83070612 0x2a7216fcb371179 0x2cc5fd833381c2 0x124c04a89850982) (w 0xcc434a437580ba 0x87c2d9842b861a 0x16dc384421f85b2 0x7d44378d3b0dce)))))) (q (q (q (q (q (w 0x10de260832909c2 0x16dc0f78d870f4d 0x2aac118822f0382 0x3840888437081a) (w 0x261408e81150e92 0x14c425688e702ba 0x1036249832906b6 0x4545da84050319)) (q (w 0x6364c2811d02ba 0x1bc221bcbf51185 0xc240e886950496 0xf6c04b82490fba) (w 0x10dc6ab845108b6 0x12b40b9851f02e2 0xd6c24984c1031a 0x4543a787950ea6))) (q (q (w 0xca44c2811d02ba 0xc34197817682e7 0x12d405a8d5305b2 0x10cc270896b03ea) (w 0xca42558bb5080a 0xa4a05ac15d0e92 0x230446486f30e72 0x32ec1ed88cb10b2)) (q (w 0xb7c05a84ad1aae 0x5740b982b10316 0xd6c08e811b022a 0x124c26080b317f6) (w 0x5ce04a801d130a 0x2f145da84050511 0xd6c0b98531095a 0x124c26080b317f6)))) (q (q (q (w 0x261408e815d022a 0xdd45a74173812a 0x57408a811d09c2 0x2544c284930982) (w 0x16624984c100b2 0x19ec3d3821f15dd 0x17dc5f082bb0c62 0x62e3a4832909c2)) (q (w 0x2cc08d8cd500b1 0x261424984c1003a 0x1a343814059812a 0x2f1c5d1840c831b) (w 0x5cc02c8531178a 0x4540ae835b0e92 0x13040598bfb023a 0x16604a89850926))) (q (q (w 0x3ac08d81110901 0x16401184ad0a2a 0x261426080b317f6 0x1662498095003a) (w 0x2564658c2b10b1 0x2ce425835912d9 0x5ce5da89ff07cd 0x35bc4b88a0f11b9)) (q (w 0xb4416a81ed050a 0x60c6b082f3045a 0x2ed44ff81730386 0x4440ae84ab1ae2) (w 0x261424984c1008e 0x5ce29085170656 0x55c1148d890401 0x66210fc2d505da))))) (q (q (q (q (w 0x1a5437883350662 0x9343fa4199843e 0x8bc118820105da 0x6640c281a9096a) (w 0x1d243be800713c6 0x57406787470f32 0x88c05d82388333 0x92c1778a3d010e)) (q (w 0x46c34a86f10662 0x116c3ee819905a6 0xcac4be845108b2 0x1d243c487610e9e) (w 0x5742608047019e 0xbb46a98d848333 0x1d1c3cc874905aa 0x2f3c340421f82ba))) (q (q (w 0x87c34a86f10496 0x33c3a787dd1002 0xcc40e7421f82ba 0x87c16986950de2) (w 0x114422c81990fba 0x1d3c0598b9712fa 0x12c406780ef1972 0x57428b852102e6)) (q (w 0x124c260804714a2 0x164a059c32b130a 0x33c0778bb50852 0x57405984af095a) (w 0x261424984c1008e 0x18ea059c01d00b2 0x3bc65c84510852 0x12bc2568bc50b26)))) (q (q (q (w 0x130402380b30a46 0x1640ae8493130a 0x5ce1a98d368167 0x6660598d3d00b1) (w 0x2ed40d384290b29 0x8c067815d13c6 0x6ac25a41cf808e 0x1014214896b0b2a)) (q (w 0xd6c0e7815d176a 0x12b42608023008e 0x1642498985019e 0x73e0cc80b317f6) (w 0x2b210fc8a9106d 0x261425684c10046 0x232a056c15d0926 0x11c4b0422386a6))) (q (q (w 0x8e624989850982 0x73c1948249815a 0x1640598bfb0332 0x71419582f68167) (w 0x6b408d85a28333 0x166434282bd096a 0x2e5c51f845108b2 0x1e2465c8a510956)) (q (w 0x5743a387990e92 0x11c0cc80ef01ce 0x2f5c24984c1130a 0x2bba0e7c1c50656) (w 0x11f466884b51ada 0x3bc0e281cf0b26 0x66465c87d501ce 0x11c0ae80590166)))))))) (q (q (q (q (q (q (q (w 0xcac4c284930982 0x73e06983368333 0x87e10f83591ae5 0x1e1c3bd81cf0f45) (w 0x87c08d830b035a 0x1a2415e867f0b32 0x8b414282670d22 0x841fa849f17a2)) (q (w 0x12ac1ad8c070032 0x16400e85170a4a 0x4440cc8bfb0166 0x62c5a7401d930a) (w 0x6ac2288cd1096a 0x1f5411c85970b26 0x12b41df835b0ea6 0x2cc02c815d003a))) (q (q (w 0x11c0cc8bfb019e 0x764c284930982 0x164c1df88291a21 0x148c4c38bc5095a) (w 0x33c2608047003a 0x1640ae8493130a 0x760cc8bfb0166 0x922059c22312f1)) (q (w 0x6645fd80591a9a 0x9220c5c01d0652 0x74194818b0a46 0x7602c819917f6) (w 0x1660d184750e61 0x62e46b8bd510cd 0x13140ccc04111fd 0x15a42088cb90232)))) (q (q (q (w 0x8b20e7c4930ada 0x6642628045007a 0x87e36a87728333 0x1a1a111c0ab0345) (w 0x62c4a842398862 0x2e5411c84108317 0x1b541c38bac8473 0xbdc0e18b5a8493)) (q (w 0x92e217815d0ada 0xb5c16a8a2d0bbd 0x236c0e181bf0d22 0x1b4432d82f705e2) (w 0x9365d6872d0daa 0x4ac2278b4d0445 0x9344728875191a 0x154c0ae818b06f6))) (q (q (w 0x1ab46a1418b806e 0x1b5409585a10447 0x25e4471894f10e6 0x62e217824b0316) (w 0x25c44b6883d11b9 0x1cf44a8424b806e 0x1ce44a7424d8e6a 0x140c0c5824d12f2)) (q (w 0x92c24984af0962 0x1b541c38b8e8317 0xa164ec87730497 0x238c4a78ccd10a1) (w 0xa12144c03712f2 0x62c0768289049a 0x87c514418b8aa6 0x532142c553029a))))) (q (q (q (q (w 0x1f7c32d82850e6a 0x88c398428582ba 0x21cc1c386d50256 0x196c142897911c6) (w 0x574290858d0fbe 0x87c5d642238aa6 0x174117421f86f6 0x532149c1ed050b)) (q (w 0xa12197c553043e 0x33140a381ed1622 0x238c439812b139e 0x12bc070832f12f2) (w 0x156c2aa8a510446 0x1b740c5858b0abe 0x7424984b9094e 0x15bc4ed418b8656))) (q (q (w 0x28845a142238aba 0x88e01b82230256 0x88c197cb0f11ad 0xa945a142238aba) (w 0xe1409583190346 0x88c39e88d710ce 0x742b7855d0aa6 0x8ba111c0370316)) (q (w 0x51c02e806f1622 0xba440182f101c2 0x86436c831d05a2 0x68c0f68051054a) (w 0x2c0c59083850632 0x62c38a822311c6 0xcac00e85530972 0x224416b87528317)))) (q (q (q (w 0x12c445a82f3077e 0x1312111c1c5095e 0xb5c22b856d13c6 0x12c41798223077e) (w 0x88e0e2815d0926 0x190c198c2d509fd 0x169457785050d2a 0x131422b84e10822)) (q (w 0x2f5c1de81cf13c6 0x88c65c80e701de 0xcac0e2819902ba 0x348429943358926) (w 0xcd425685bf09f6 0x39c65c87490fd6 0x66411180ed01de 0x124c0c581c517ae))) (q (q (w 0x62e195801d02ba 0x2a9a19ac11501ad 0x7d4270435b8656 0x46c2b684c50622) (w 0xdd607382d30926 0x52e3f9814b0ae1 0x18b21f3c6bd0b95 0x3b40a5840b080e)) (q (w 0x356c1ba80e71972 0xcda0a5c49305a6 0x6fc2e783670dda 0x159c0a982ef05a6) (w 0xb4c6ad83750296 0x1c3bf80ed0926 0x741ad815d01ce 0x124c1698ccf0306)))))) (q (q (q (q (q (w 0x6b20a5c18b0656 0x10c43f88687057a 0x34845cb84ad0852 0x1e140a5855f0ab6) (w 0x39c65c87430e92 0x740ae835b01da 0xb4c6678d5b0306 0x2df40c5832b0926)) (q (w 0x52e195818b05a6 0x359c2b7837316b1 0x2ed20a9c24f0c62 0x14b4178815d05ae) (w 0x124c19584b1095e 0x93e37f8bbc8317 0x8bc1e187c51745 0x115c262803d008a))) (q (q (w 0x57416a824f16b6 0x14b40c582f10656 0xcac2588503095e 0x62e1958d750926) (w 0x12ac38484311769 0x124c17681990d1a 0x93e0ae80e701de 0x73c6b289e30a7d)) (q (w 0x3bc24981990e92 0xdd6296815d01ce 0x93c256852302a6 0xbb40cc80070f76) (w 0xcac5a3815d05aa 0x62c07380ef0926 0x1b541c3872a82a7 0x1f2413783c2849f)))) (q (q (q (w 0x12ac077815d1972 0x3bc5ad42ed8316 0x1a543748ba287eb 0xf0c3e187c50b4e) (w 0xf4022822f0bc6 0xfd422b845d098a 0x124c6ad80ef02ba 0x12ac176882904de)) (q (w 0xcac0a5818b02a6 0x47c26242ed803a 0x1dd422b856d023f 0x124c65c80070822) (w 0xfd607380ef02ba 0xacc14381b3032d 0x1a54374877702ae 0xf7c021822f0fb2))) (q (q (w 0x46426280410092 0x574208878b0f06 0xf7c59f40439ab6 0x1b9434a87d903ee) (w 0x1ecc3f680430ae2 0x124c6ad815d1aca 0x10e29684fb0a46 0x1df43d383771a19)) (q (w 0x1c0434a87d90f72 0x8bc2f18681056a 0x15b4262803d008a 0x115c229845d0ad6) (w 0xdd40df83f50086 0xbb425684fb0a5a 0x62c07381531ab6 0xcac0a58b47003a))))) (q (q (q (q (w 0x192c19840438926 0x13842d28aef0d2a 0x278c2058505098a 0x3bc07381cf07ea) (w 0x239c5eb81990446 0x5742498043038a 0x10e0a5832b003a 0x7bc51e8287012d)) (q (w 0xb4c0df8087036a 0xbbc0ae87430ebe 0x2bb421286950dd2 0x117c22e856d035e) (w 0x14b46b2845708a6 0x32e46ad8b470a46 0x39c3a187850e92 0x124c1698ccf06b6))) (q (q (w 0x54e195818302ba 0x55e0ae826f0821 0x20a40ab84050785 0x32e43e48153095a) (w 0x52c00e815d06b6 0xb4c6678d5b0306 0x2df4021832b0926 0x10e195804305a6)) (q (w 0x30341a9821f1195 0x54e097880e8297 0x5260a4811301ad 0x55e38b865d0455) (w 0xf402287c712e5 0x62e0008457098a 0x31720cbc00116b6 0x24f419081b380a2)))) (q (q (q (w 0x21cc1c2812b0346 0x4bc40141cf91c6 0x15b40cb8d0e843f 0x8c5ad42238ad2) (w 0x22c2115c5690ada 0xd4c125c8cb0496 0x5745ad42b3849a 0x662190c02305db)) (q (w 0x34454088f7037a 0x5741288d5b12aa 0x3946ab433181c2 0xdd61a98bc086b7) (w 0x2eb21bbc0431785 0x22c442c86d50732 0x15742af85531196 0x1cd412543f586a6))) (q (q (w 0xfd4606440b9196 0xddc1fac55f0aba 0x522206c043003a 0xf8a0a4c22305b6) (w 0x5243e680031822 0x10dc0cb87590f66 0x140c08d856d098a 0x124c25784b1085e)) (q (w 0x4545cd41498652 0x120616d84dd08b7 0x8b41f183090989 0x1a543a980250036) (w 0x15ac24987dd0902 0x9400d822c893f 0x2b62116ccb50ea6 0x44466989fd053e))))))) (q (q (q (q (q (q (w 0x25e46408457098a 0x13764a7887312da 0x8c415c81b102e9 0x2b74012801b003e) (w 0x120437685070ea6 0x7bc0fa87dd093e 0x1e1c3e6877f045a 0x1f5c3d987b50822)) (q (w 0x65c26e856b0eb2 0x5241ba896d1192 0x12bc2588503085e 0x6e194815d0926) (w 0x7cc00fc04112e5 0x7cc00f84c48293 0x7e3c78747023a 0x8b43e581f507c5))) (q (q (w 0xf0c3cb87c30292 0x526203840f0c5a 0x196c3488bed0e59 0x5d60fa8aed0bc2) (w 0x23020d8c1490ae1 0xdc1c042b986a6 0x98601b826086eb 0x1f821bfc03706fd)) (q (w 0xdc5214381806e 0x140601b8a58893f 0x28ba1a5c0370695 0xdc55a4503806e) (w 0x147e01b8ada8a0f 0x2bc2299c0370ae9 0xdc14e454f806e 0x77e01b81de853b)))) (q (q (q (w 0x2d0a2bac0371645 0xdc1ae4595806e 0x168601b8b6286bb 0x2b0a2d8c03714e5) (w 0xdc5b345bf806e 0x3601b800c8b9f 0x42165c0370595 0xdc0094011806e)) (q (w 0x178e01b8c408027 0x20f2316c037160d 0xdc6384639806e 0x190e01b8c788c77) (w 0x27a2327c0371999 0xdc0be467b806e 0x19fe01b8d2482fb 0x299a045c0370115))) (q (q (w 0xdc52646f1806e 0x87437f8376806f 0x34c19b87ac86ef 0xcde16c869481a7) (w 0x10aa388c3531185 0x24b4460442b85b2 0x1a523b3c8591196 0xd4c3b3477b97de)) (q (w 0x15742af85530086 0x1df610e801d06ee 0x10442148cef0969 0x741bb85550ab6) (w 0x25cc1168cdb0956 0x32d426587430f1a 0x8c0fa804302ba 0x87437f840d0652))))) (q (q (q (q (w 0x1e142048c108f0b 0x1df40fa8cb50996 0x1bfc206832902ba 0x1bfc3ef4409843a) (w 0x32d460080f08efb 0x7d466c877c8f0b 0x20143b487850efb 0x148421b87d70f52)) (q (w 0x102425685250b1a 0xca40ae80430926 0x15742ad86ff081a 0x87400e83770aaa) (w 0x20143be822c8813 0x10dc3eb8197172e 0x12bc258858d0a42 0x57402184930812))) (q (q (w 0x156c37f840d0652 0x741bb85550aba 0x184c2814377843a 0x1b141dd8427123e) (w 0x1dec22d44098b52 0x8b43a981ef01a2 0x65c21bc7bf0046 0x157c2088d210fb2)) (q (w 0x1dee2aa855d0ab6 0x23244ad840912c9 0xddc02184310e16 0x25b2204c4ab043a) (w 0x10243bd477d978a 0x574021801d0926 0xddc255877d043a 0x1dee13783208813)))) (q (q (q (w 0xddc3be8409081a 0x87400e85550ab6 0x12ac13744098956 0x1e5613581d08f0f) (w 0x10343be878716b5 0x12ac01184090652 0x15542ad837702ba 0x1f7a204c21d003a)) (q (w 0x20143c2878799b2 0x14845cb87d70ede 0xca425685250b1a 0x1024657840d12da) (w 0x124c2ad855d0aaa 0x87400e815d0086 0x4940a9440986ee 0x335c2228acb02a7))) (q (q (w 0x251c17086c50db2 0x27446b8945117a 0x2f1441483208f6b 0x10c0c584ab081a) (w 0x1f1e249821d003a 0x3443e185a70d29 0xc842828ca70786 0x10340ae801d0926)) (q (w 0x169e3e38023043a 0x1f2e0ae80cf13c5 0xcc6461833111b9 0x1f1c2d387cb0a7d) (w 0x10c0118331003a 0x25ca29fc493043a 0x131402285a7807a 0x66466e806d0f8f)))))) (q (q (q (q (q (w 0x1f861f184c48fbf 0x1e3c3e887df0f96 0x293c2b887ed0fde 0x14fc20284070862) (w 0x1034021801d0926 0x14fe01184ab043a 0xcc429f826f0455 0x57424984ab0046)) (q (w 0x10243da840d003a 0x14fe10e804301c2 0x1ea43c984570f8d 0x3c419887690eda) (w 0x60ae80050002 0x1314198c4571a71 0x47a3b6c15d0f96 0x1e7c3d9875108ae))) (q (q (w 0x6401085a30f32 0x40ae876d0006 0x4ac36c849e8007 0x2374436895f0d8a) (w 0x1ed400188c312aa 0xad4343400381c2 0x111a08fc6810cd2 0x111e0ae8d671a3e)) (q (w 0x111c00c80210b45 0x15b46b38d650f36 0x14b400080030ade 0x14fc256853109f6) (w 0x10c249840d0f6a 0x38410e801d02ba 0x52426240018812 0x74249811d032e)))) (q (q (q (w 0xca410e815d0086 0x2ed2001c15d176a 0x124c07280030316 0x87400e815d0086) (w 0xe01180010652 0x267c64085050e0d 0xc28684c508ae 0x574021801d0926)) (q (w 0x12ac0008409043a 0xe2558bc50046 0xe34396866d15b1 0x1f6424040198e72) (w 0x65c20887db0ea6 0x644bc85670ad6 0x23244b28873129e 0x10c249800312da))) (q (q (w 0x87400e855302ba 0x4194840906ee 0x1f7c21b40038046 0x1fcc3c783b10fa2) (w 0x8c2b887ed0fde 0xec609188028293 0x10c40a48a4f1ab9 0x124c0018405080e)) (q (w 0x8740ae8043003a 0x4194840906ee 0xa8428340038956 0x1cb40a4c739074e) (w 0x15a42b68320888f 0x2f141378003003a 0x10c25584091786 0x644bc4003843a))))) (q (q (q (q (w 0x664b28873129e 0x574640852d1192 0x2b72137c4fb0aa6 0x336c16c8d590576) (w 0x7cc0f784810d2a 0x35943b787850fb2 0x2a2c37285310a5a 0xca40ae80430926)) (q (w 0xd6a240c21d003a 0x1e5c3e780eb0fbe 0x10c20887db0eb2 0x124c25684fb02ba) (w 0x35ca1adc21d003a 0x9bc240835b0a5e 0xddc10e8043003a 0xca400184ad0812))) (q (q (w 0x34a137c4930002 0x1c0434a84250f06 0xc2418582bb0d02 0x14346ac8c0103de) (w 0x13ec0ae80430a62 0x114c001845d095a 0x741378457098a 0x124c0008329043a)) (q (w 0x34c26e88c881a7 0x10c13784050ad6 0x13ec204837702ba 0x742498003095a) (w 0xaec34140d3843a 0x1a541b287010f56 0xcda137c0d108b6 0xaec6ac43098dd2)))) (q (q (q (w 0x3c4194826e866f 0x7bc18487ab066e 0x1f64402878519b2 0x14b46b28b690ed6) (w 0x15bc2b68bc30a62 0x10240ae804301a6 0x41948003095a 0x610e801d0926)) (q (w 0x34e29883511095 0x12b400088c312da 0x87402184930006 0x2f143bd400186ee) (w 0x1034001c523195e 0x15542ad84930652 0xa137c21d003a 0x742aa855b0926))) (q (q (w 0x6ac15e80bc8007 0x10a42198099096a 0x12b4208828312e6 0x1d4c56c87650f1a) (w 0x7c66d87431aae 0x7d465a84cb1802 0xc206896d1192 0x157c2ad855504de)) (q (w 0x574021801d0926 0xe0008377043a 0x2b844a881531611 0xb8466b8351108a) (w 0xca44a288bd11ae 0xc10e8043013a 0x744148c808133 0x169c26240bd82ba))))))))) (q (q (q (q (q (q (q (q (w 0x1e3c3a383df03ee 0x15c420380bc82a7 0x3ac0a987ed003a 0x874021815d01ca) (w 0x1f2c26240bd8926 0x54e20284570316 0x54c00180bd0001 0x2640758531095a)) (q (w 0x124c10e801d0086 0x1cb466581a2817b 0xe1c59a8c6e82a7 0x6620c5c2e10daa) (w 0x2e8c3c8874903a2 0x10c24985ed1806 0x10c46c3821d02ba 0x740ae80bd0456))) (q (q (w 0x14c425680eb01ca 0xc8205ec4930132 0x159c2b586e51a7e 0x124c29884ad017a) (w 0xd4442940bd803a 0x1ce42f1844683a3 0x7460e88bf903ef 0x93c1d386ad15ed)) (q (w 0x232c39c86d5070e 0x7460e888bd1162 0x141c418812b1405 0xd4441c422b86a2) (w 0x26441b1822b04df 0x2f40e8856f1782 0x87400e85530086 0x2f600180010ba2)))) (q (q (q (w 0x2f1c186866106f1 0x7d457685e10d22 0x74422b81b083a3 0x7c3f687b70006) (w 0x12b400e87531516 0x5746008cdb0a62 0x32d4265821d0086 0x26405e800103ea)) (q (w 0x2d404b401f8926 0x10a42198189032a 0x46c1118313098a 0x300466d801d0926) (w 0x132c10e804302ba 0x12b400f81f5196a 0x132c6008cdb0a62 0x124c05e81f5196a))) (q (q (w 0x410e815d0086 0x34c5e240018132 0x10c000801f9186 0xddc0018d5d043a) (w 0x2aa467e8be28003 0x1ce432140038002 0x2d6006887c8133 0x10c67e80031781)) (q (w 0x1e1a001c001043a 0x1f5c116880503ea 0x16342908b97032e 0x156c2aa84af0962) (w 0x10344b683290036 0x10c00e84930006 0x41bb821d02ba 0xc740d981a2817b))))) (q (q (q (q (w 0xb8409583850632 0x68c152851e81a7 0x65609583850632 0x1574001801b0819) (w 0x10c00e8001017a 0xe54f8001843a 0x6e68b8be10451 0x205ecbf91179)) (q (w 0x65e00184ab1886 0x2d620d8c03d045d 0x2f2c1148291051a 0x6c3d541b38dca) (w 0x1c04325869505ba 0x2b7a00dc5a50b76 0x16dc65981f10cc2 0x131469c801b0382))) (q (q (w 0x57464087d70226 0x87405e823309f6 0x1c045d441d1800a 0x131406a86810447) (w 0x74422b845308ba 0x65c258852d003a 0xc29185310926 0x746000821d0086)) (q (w 0x1314036847f023d 0x16f40cc81190b6e 0x1f3c3a488050fc6 0x32043ed87d70f52) (w 0x8cc00e815d0926 0xefc10e8043017a 0xac404a411f8002 0xf42de822f11be)))) (q (q (q (w 0x15b426289e3008a 0x5740e8811f08ae 0x14b400e84fb0dfe 0x124c0cb84b1077e) (w 0x148c29880bd0466 0x410e80430006 0x1c142db801a807b 0x169434a80d5098a)) (q (w 0x18c15e82288037 0x16cc0d985a30402 0x34e426280d50d2a 0x1f5c37280050036) (w 0x16dc382401b82ba 0x1d7400d87530332 0x15ac3728a8b0f42 0x65c25883bf007a))) (q (q (w 0x14c429680bd0466 0x124c001852309f6 0x8740ae8043003a 0x874021801f0002) (w 0x10dc2d787088007 0x2b342b485050ace 0x1465a81f51a72 0x12bc473832902ba)) (q (w 0x124c0008003095a 0x8ba00dc01d08ae 0xb6418981c1051e 0x333c0f981990082) (w 0x6c0788cdb0ed6 0x12b41df850d098a 0x5740218493095e 0x40018329043a)))))) (q (q (q (q (q (w 0x1ddc1b28c808037 0x7d4198403d9942 0x1408a8cb5098a 0x239c194815d0926) (w 0x7427d80010006 0xc246c182968083 0x1d242d7864b0446 0x1174262868102ba)) (q (w 0x359422b845308be 0x57424981990e92 0x1040018329003a 0x18e00083bf0036) (w 0xa1c186868d0e09 0x15b40f781af012e 0x1e9c043845308be 0x1d243b087891aca))) (q (q (w 0x239c194801d02ba 0xefc00d80410a46 0x16cc18485b70382 0x124c001800100c6) (w 0xf41b58c80812b 0x1a341898457109a 0x47466781f3098a 0x124c03181c1012a)) (q (w 0xc473832902ba 0x6c27d85230002 0x45808063803a 0x13143978768812b) (w 0x254010850d01e2 0x13ec02080630962 0x10c00e84930036 0xc473821d02ba)))) (q (q (q (w 0x7bc69d401b8002 0x192c1848d830f4e 0x5743a483290b5e 0x10619481991716) (w 0x1042db85310e15 0x12b456480e501d6 0xc00d85310926 0x874021801f0002)) (q (w 0x6e15982888007 0x7c468b81c10909 0x1a5438b86ed15be 0x6c2b38d390b4a) (w 0x33c262845707ea 0x1425780e501a2 0x154c0ae80430926 0xef4001821d003a))) (q (q (w 0x28044b2401b8002 0x7e1a98ad911c6 0x1ce400f824b1191 0x1d242de82df0166) (w 0xfdc2b685690fb6 0x7e1fa855302ba 0x238c581812b0911 0x16f416f8b4106a6)) (q (w 0x159c2b587db0e92 0xfd400f87150ade 0x12e41df83bd0036 0x8740ae8043003a) (w 0x124c25680030002 0x45443787e08037 0xa1c3d5401f800a 0xb6418981c100da))))) (q (q (q (q (w 0x7cc0cc85bd098a 0x7c3a4811d199e 0x155469087d70f9e 0x232200fc3290ab6) (w 0x18e5f380418ece 0x115c69c85690ace 0x32d407284c503ea 0x5742498005022a)) (q (w 0x59a04ac3290aa6 0x17dc0fa842b1352 0x6204bc3290b4a 0x124c04b804106a6) (w 0x15a43ed40198aa6 0x5743dc80190ada 0x1edc00c4041877a 0xa1c01e87a30ad2))) (q (q (w 0xc4c0e0845700da 0x6642de84c505b2 0x1d2408e8ccf03e6 0x25419480410f9e) (w 0xef40ae83bf003e 0x424984af095a 0x7402180030036 0xdb456e4019843a)) (q (w 0x66416c83130382 0x1d2408e8ccf03e6 0x642b3856b0fb6 0x12b41df83bd012a) (w 0x124c00d8329095e 0x8740ae8043003a 0x52a00cc0030002 0x154c2af855d0a4a)))) (q (q (q (w 0x7e20588c88037 0x6c2a982df163a 0x7402180030032 0xd4c0e7403d843a) (w 0x1b651085948083 0x216439e80958256 0x10445e88c91162 0x10c00d803d0ade)) (q (w 0xc10e801d0aa6 0x25c031401b8032 0x15742928b970f7e 0x10c249855f0ab6) (w 0x64001855302ba 0x400d821d003a 0xc58e894e8003 0x10c5e083530002))) (q (q (w 0x202a000c21d0002 0x203200cc00d0026 0x6e00680130022 0x25b410e80430e21) (w 0x2b62000c0030002 0x2a7c60640038582 0x2a7c456401d85d6 0x132c4b2403d8002)) (q (w 0x3940f682070e92 0x2b641608be7047e 0x48c094880303b2 0x21cc48f807f0372) (w 0xefc1de8d21153e 0x12e425380e1095a 0x162c0ae86dd0926 0x764cd803d003a))))))) (q (q (q (q (q (q (w 0x32ea020c1f71141 0x10454f894f0006 0xe2a98001003a 0x761698327199d) (w 0x1fc0a3812b11c6 0x2324439891f1972 0x12b41de8411153e 0xc0ae8493007a)) (q (w 0x266c07085550ab6 0x32042298bb68007 0xef46ae864118c2 0xc249815d095a) (w 0xf600e8cb88007 0x25e2021c4f11241 0x102001c003153e 0x178c1d340418002))) (q (q (w 0x25e160850680c7 0x2a7c6ae406380c6 0x2d6a001c0030abe 0x1c2a05ec3ab0fe2) (w 0x35601180d19132 0x1672078c2030a0d 0x1c2c14186e90862 0x2d208fc51f0e0e)) (q (w 0x47a05ac0130022 0x155406a411f9052 0x12b42a980410ab6 0x2d6a020c493095e) (w 0x52e011815d0bda 0x12b40ae855b023d 0x124c25780ed106a 0x3324685411f8002)))) (q (q (q (w 0x193c44a82d3003a 0x39c41a811f1142 0x12bc020889301da 0x124c05488af115a) (w 0x1060ae80030002 0x124c25680d512b5 0x1ab431f8882823f 0xbfc2e683a10d4e)) (q (w 0x47c0ed86c5165a 0x8c05e858f00c6 0x156c2aa84ad0776 0x47e07085530926) (w 0x2cb425683bb119d 0x25144a781db0d8a 0x3840fb8493023e 0x354464411f8aa6))) (q (q (w 0x1e2c15b81ac81ab 0x1ba421884110eee 0x52c383870b1806 0x12b401180bd02ba) (w 0xda05ec0ed0926 0x99411c41678256 0x741778cb91a16 0x4249832705a6)) (q (w 0x59c471419781ce 0x21441aa8197071a 0x12b40ae80bd10e6 0x12b406a80ed0926) (w 0x124c2af855b0aaa 0x2f60018041023e 0x13dc4ed809913dd 0x1314088814700fe))))) (q (q (q (q (w 0x14142188c8108ae 0x129c25687070e16 0x154c0ae86dd0972 0x26442840d58926) (w 0x154c06a894f10e6 0x124c06884ac8133 0x35742b4856d01de 0x2f45e080ed0132)) (q (w 0x1040708003023e 0x2f61c483a68133 0x3461a285070cf6 0x52c42982b10a01) (w 0x1d0406888cb01da 0x162c2ad855519d6 0x25e425686dd0972 0x124c04c80030082))) (q (q (w 0x1b1459688ce8007 0xc4ec404183b6 0x1caa001c99b0132 0x4ac1cc89d10d5a) (w 0x10040d140998daa 0x4ac1cc89d11922 0x19ea06ac6d51102 0x4c3fb411f8692)) (q (w 0x3114450414b801a 0x65e33d83a682cf 0xd5c1a481af86ea 0x10c434041b38e6a) (w 0x1d243a98d21172a 0xd4c44980e7003a 0x196c25784ad0046 0x225442b838d0e5a)))) (q (q (q (w 0x93c0ae80010926 0x157c2a987350de6 0x73e00181b30aaa 0x52444980ed18d5) (w 0xd5c1ba872d095e 0x1cd400084931142 0xc2a981cf0366 0x232c076814c8293)) (q (w 0x19ec5bf41cf86a6 0x12ba0e8c3490b2a 0xc2498149039e 0xf6249803c8007) (w 0x23620a4c0890071 0xbba020c8e30082 0x2a7c02041f78d1a 0x266c0708001112a))) (q (q (w 0x10624984ad0776 0x1092115c0791039 0x1854654422d8f5a 0x92e2ec81fe8473) (w 0x20fa143c1f70e0d 0xe4c0a9428f89e2 0x54e2d082610da2 0x13e368839b009d)) (q (w 0x17d20a9cc8302a5 0x349c00142978d62 0xade39c80628567 0x41a88835108a) (w 0xcc603a87f685bb 0x31ea16ec2b305b9 0x14c416f8001056e 0xace159800305ba)))))) (q (q (q (q (q (w 0x8e636281db0471 0x6ba16ec0011889 0x1ce40d7c34706aa 0x20dc000889305bf) (w 0xc29188bd0a62 0x6cc46443378566 0xacc0008893066e 0x104401e8b4a8567)) (q (w 0x82c30d8296866f 0xf7c48989470d8e 0x1b5408c84c507b2 0x1ddc5f080b8852f) (w 0x6040c7814f010e 0xb5c63f80d70392 0x1d24032889916b6 0x13144078d39002e))) (q (q (w 0x22040a38111024a 0x23cc20887630eb6 0x27e2043c8a100fe 0x21c27b40b9825e) (w 0x3fc40740878972 0xffc01440d781ea 0x13dc407820300e2 0xb3466281250a3e)) (q (w 0x2e406b80871046 0xe1c14b8cb90962 0x3204208833711ae 0x124c25c84a71aca) (w 0xacc29688f30dba 0x211400088a109f6 0x21e00185230a62 0x5ec052825d101d)))) (q (q (q (w 0x67c0d1851f02b6 0x13144338111071a 0x124c04384570ada 0x211400088a10aa6) (w 0x21e00185230a62 0x1d2422d81550669 0xf417984b1004a 0x124c193801d05a6)) (q (w 0x6cc44a40a58f06 0x21ca0a7c00111c6 0x35631c88ad01aa 0x1f6c0528087029d) (w 0x5742ad8b970a42 0xc27d855f0a4a 0x27ec40140a58566 0x3fc31c88ad10e6))) (q (q (w 0x214206ac0d501ea 0x29406a88350366 0x157c00185250002 0x253a052c553010e) (w 0x21c05288a10366 0xb7c41c40878002 0x193c41a40a5912a 0x405282df01ab)) (q (w 0x2d2416386fa829f 0x1ce41c3824f074e 0xbac37f814f02ab 0x29406a85530566) (w 0xa220a7c0870002 0x4052814f0492 0x53e043858b0aa6 0x22520c0c1b311c5))))) (q (q (q (q (w 0x5520c7c8ad0492 0x40c781810492 0x5ac04382eb0aa6 0xc0a785310566) (w 0x55616e8086829f 0x97627882df107d 0x2ea043c155010e 0x1a5205dc26904ca)) (q (w 0x2a8404341558496 0xacc0a7832705a6 0xe541c78260810f 0xc29189d8829f) (w 0x47c69a424b810e 0x9a6292814c823f 0x2394134824d03a1 0x25e400088af0006))) (q (q (w 0x304a001c0870496 0xbc2126c0870496 0x232c19382d3039e 0x92c4bc8003049a) (w 0x3bc3e54003810e 0x26140888b08810f 0x44498895039f 0x12c19884f68497)) (q (w 0xba425780e1028e 0x1b541c38d430632 0x124c25c84a7112a 0x12e000858b0dba) (w 0x266c126c0e10371 0xa5e25c84a70513 0x1622159c58b0dba 0xb765c78a8908e2)))) (q (q (q (w 0x12a01bc1df006d 0x12e4c281110566 0xcc644a86391159 0x238c4288355006d) (w 0xcc44c281110366 0x12c29185250002 0x331423e88148097 0x12e425385930b16)) (q (w 0x1b7424984af01c2 0x44c2811116ee 0x44415943358006 0x3845a542b3930a) (w 0x247c03f8337828e 0x6cc4288d4f1192 0x12e425389850222 0x1494291858b0dba))) (q (q (w 0xc02583350566 0x4c00880148097 0xadc4584335801a 0x2d1401b434791ae) (w 0x1ce41c383a7058e 0x92c1a388bd06b7 0x73e1258347039e 0x215c2bc8c830a0d)) (q (w 0x261439c81110236 0x92e00088a11126 0x266c07082b70371 0x44436e84b9094e) (w 0x6ec4224347930a 0xd4c15b894f0a62 0x6ee36e84b9094e 0xd1a1bbc15b02f9)))))))) (q (q (q (q (q (w 0x12c0e7824b0376 0x6ee0258bc10006 0x6e20e7c21f11c5 0x253a10fc84501ae) (w 0x2e410f8ab906ae 0x12e42538387006e 0x2d1400088a10dba 0xb4c64c81b88497)) (q (w 0x92c46b8327068f 0x1b7425c84a7168a 0x12c00180011142 0x10c41e1404b8376) (w 0x29412e80d48497 0x12c0dd80ed0002 0x15e4641851e871f 0x97442b88350e72))) (q (q (w 0xe3c4c281110236 0x6ec07680030002 0xba4459425d8096 0x2941ad80d4871f) (w 0x12c0018aa90002 0x9740dd8b4b04ba 0xcc41ad8180814b 0x9740528b4b0002)) (q (w 0x12e02581bb0006 0x62052c0110295 0xdf413040198022 0x52e29182b281ab) (w 0x52c4bc82691335 0x261408881b901c2 0x4457800312a2 0x129c25c86dd0096)))) (q (q (q (w 0x2422001c04b0086 0x10e30d88b30d62 0x148c62681ab0159 0x444662881518f6) (w 0x129c2c5855d130a 0x444986dd0972 0x13c4450404b81c2 0x12e000804b015b)) (q (w 0x42498c5f095d 0x4449804b015a 0x60614681fe8097 0x226a0ddccb508b6) (w 0x12e00180010096 0x7fe406861b1211 0x55212ec20b1939 0xc3c188871906da))) (q (q (w 0x1a542eb87dc82ab 0x1c7464f832d0446 0x175c69c42238dca 0x44c57382698d2a) (w 0x1ef414a804706e6 0x1c7422c83ab0fae 0x9a2196c4930982 0x1f5c111832d060e)) (q (w 0x1c741d5804708b2 0x14b428e84b10982 0x1b944c0899b130a 0x47a134c0030926) (w 0x14c4137411f8e7a 0x211a020c6ff0082 0xd4457087050c82 0xc22137c6e511f6))))) (q (q (q (w 0x328456e89910fba 0x1c1414186410c8e 0x34fc3eb84930a0e 0x5742b585670dca) (w 0x106001826f0082 0xc2ae80e1175e 0x10408089ee84df 0x9bc001855d1552)) (q (w 0xc2ae8bae8083 0x19ec12340418082 0x9be0ed83450c42 0x51a020c0410095) (w 0xdda183c0690252 0x15745e0432d8246 0x15d2020c0410006 0xcc61ab83490cf6))) (q (q (w 0xe0c06a435b8e7a 0x52c2928be681ab 0x2b844f7414b8566 0x1040a5800306a2) (w 0x1040a58baf0096 0x1a411f414b8096 0x14941594205840a 0x129c5a281b88567)) (w 0x1bbc6dd0972 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544992735355641897),(1,4649124500410815144021),(3,1805979735667294212),(6,119860593524869),(7,954862087519248519),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,981897982156128310),(13,1035947774888738918),(14,4464503924088960884743),(15,8191165085937522098228),(19,62871669684270893469147278),(20,1044931881915957381),(24,123159597981865),(27,1148518521837527190),(30,1012671525351600718481382088725),(32,36573917221512752847822900),(33,8523301094442847772822),(37,50779349013319003994234932),(39,9408965504507206557855),(44,631424986976067851716553597078),(49,140754602598569),(54,140754468397206),(56,7674750854955835465861),(67,25691666153878105062809606),(69,837764648178663557),(74,140754468397215),(75,12148154537),(76,1153061707239055519),(78,15099961385),(82,981897982156013608),(84,11274756136),(85,927845989125062799),(86,110512193667112),(89,139646433460276),(90,981897982156111924),(91,247613700556306142509884555268),(92,104465886945415),(93,2951681734118866010120),(94,140749300949151),(95,104465886920863),(104,140749636444319),(105,999899734738272415),(106,12819292332),(107,1008892638194090080),(109,981886983952621719),(120,100617462030503),(125,959367336615452819),(126,9371909846632638414880),(134,76171071275208273185276037),(143,1139534413065167007),(164,59243416400319521383055493),(165,54708357927066548812030004),(166,139654956302364),(167,105015642783903),(169,9445881505701604614294),(170,400193166920488674546261960138306997108742),(171,122106193754026809466961970),(174,67),(177,1107989974220185766),(179,11275075624),(180,1135030266232471708),(183,9335083949871347564708),(185,16978968604),(186,5192928275054083547759193950183465),(190,67103500272163014149587092),(192,10847144917140509089798),(193,4464494902046164852741),(197,9445881510100389503144),(198,68726725247027),(199,9408839369076446249000),(200,262474119626695511910847709250),(202,122058072907933),(203,140750240563369),(204,31435281412775142526058503),(206,688320656035441644330211852306),(208,118208171507848),(215,140754602500253),(216,31434137561511938664620039),(217,17114833065),(218,9683563503006389360226722564636575695824484450308),(219,7674633757517367353480),(220,74961665921338910543364244),(221,727939573918189475328489054214),(230,262460819671553603842240454660),(231,9297839136966555172918),(232,140754468397225),(233,8560104498502420471974),(239,140200551833772),(244,9445881521099197178046),(251,67623723638820),(254,10846928735012546469894),(255,4584322282169650579126320450535526),(256,10847144912193109417990),(258,792729753027379335),(267,14290539747243178506192709895837499396),(271,5030592243528567645562796214321180),(272,1031423832416747653),(273,67128589962671338353355842272172171323),(274,9445881521099733713007),(275,1108016912255041711),(277,109962505297936),(278,32040297805993102333558828),(281,15100870713),(282,6494042136800291520647),(284,1040457421158785193),(285,68726725287965),(286,68726456885284),(292,140204712902839),(293,1459226209363206148),(294,74961665921338910543364117),(295,1153061709118423223),(297,1806001728584532012),(300,68727664812117),(302,1040435979809603753),(303,936859235224002702),(304,12483674284),(308,2535600813986337430961136148578324),(311,1031434827734524040),(314,572010485164728352),(316,125355601207437),(322,5054876281347210813478),(323,563000534714720292),(324,5030592243528567645562793395675221),(327,15100772380),(329,6161829570946303131689),(331,74961665718642837283332181),(334,105015844151461),(343,68726255525917),(345,51081580427684767083438109),(347,140202833518761),(348,139103656788020),(353,572011034853392434),(357,12483698833),(359,118209782268063),(366,5192928284428498070106432943407262),(367,140202833420445),(369,8264857500384752599136),(374,32040223973969267557703684),(380,711654512695975969),(381,1076477972109123718),(385,53332488200209),(386,92919269867653),(387,92919404068999),(388,563003834994483255),(395,1040435979809603759),(396,104465886920854),(400,32040223973969267557703701),(406,8191345248066774139027),(407,12214599734),(408,140754468282527),(409,9126993941),(410,981897982155915292),(411,675614719016886325),(414,119858915401874),(416,9076897086833086128283),(417,8389607469),(419,5030592243528567645562790979493941),(421,12148129949),(429,139103321792671),(430,16980025518),(432,436896998315450399),(436,69825297080351),(442,17114325164),(443,67706081564515419225251925),(445,105011816611870),(447,12819202207),(448,1040435979809554582),(455,1040432130579153043),(456,1040435979809628310),(462,119989097627488584571437060),(463,1108020211259728038),(468,80273342496835),(472,9297875168512487489660),(473,108311694327940),(474,109411205955716),(475,116008275722372),(476,124804368744580),(480,1459212463857246212),(481,1459221259950268420),(486,77077544414117043620905126),(489,954875284611965060),(490,9408884439712303276198),(491,1026937276696404100),(496,1468220762757849094),(497,1468229558850871302),(498,9187550532977523703905),(499,9335097462319832662180),(504,963883583378350214),(505,1035941177416278150),(520,15053020595190753755202),(522,112709740839044),(524,468430991934283783),(525,113809252466820),(527,544965795038674966),(528,120406322233476),(529,468430992672546863),(530,224307217989731),(543,67707446857794294348103816),(546,1098977826827509908),(557,391847256200241171),(560,69824827482127),(563,1153061706366836926),(578,17614380564842425028692158333682303012),(582,123159329702032),(583,1071984270166769830),(594,981902380739747986),(602,2435051291319650533380),(617,122608969900183),(620,1148555360645005502),(624,30830486412040401280090116),(627,609126650398519927660924878935),(631,743160462661034004),(639,144297005627654919562082713571980572934148),(640,140749300818077),(641,76171329691790631067287748),(643,1482926),(645,8265145769249180598430),(646,215421516141055859897210675204),(649,9408852908469007302810),(655,1425565),(665,68009604521225754697244822),(666,20605184100368234344513846969725632540),(670,1139531116677685405),(672,1139532215182163996),(677,123615875086332472095555588),(678,14295564328),(679,140749770719389),(680,6198817630840223883304),(684,436899197338517535),(697,16913375436),(698,140749300924575),(699,51682885394454),(702,1116994974048518160),(714,2072750),(718,2535571103424878000936832075251758),(725,1026938371174006870),(728,1148518522441531542),(734,4464575992130506661895),(735,140750240522385),(737,1049447026616762533),(740,1062977070777794724),(743,1148518522240204950),(753,17114325173),(754,125357748363356),(761,125906229469331),(779,1319612968828518444),(790,140749636362385),(795,3837377684775725842509),(796,17114833079),(797,140748159950993),(798,572025878461669447),(809,73752924623204365970473093),(810,138554371768492),(811,130307430383788),(812,138554371571884),(819,4612154448320481591313),(820,13503584176538181550126),(825,131407076245678),(826,139654017433774),(829,12483698857),(831,77078245480485829779841196),(855,1022438075987951764),(867,1148544910854865065),(879,9408961004756541432034),(888,1040433780048076967),(890,837769598127751184),(893,140204578291884),(894,1144052860663316666),(915,77380661420849021262217422),(918,1153061708313116862),(921,572025877991931983),(929,1751936540138848260),(930,8191210140077953040531),(931,1769950938648330244),(932,1787965337157812228),(933,1121526065091354820),(934,1751958533056086060),(935,1823994134176776196),(936,3318039),(937,1842008532686258180),(938,170161456337575601869779078897910964961286),(940,2515281263158786803703400460992540),(945,3350797),(947,76472749255711231345852446),(949,3252501),(953,139100435169308),(955,262470492037476332793191841836),(956,3350807),(958,16912310364),(960,3318043),(961,3350811),(970,10773389486384832880644),(973,3252519),(974,3285287),(976,3350823),(977,1769972931565568044),(978,12839492374438441771036),(979,1783483730447679532),(980,14352044320389790793794),(981,1819512527466643500),(982,1842030525603495980),(984,3350833),(985,14499618272979467206722),(992,68726725238869),(994,3252549),(997,1992383480595245744132),(999,3252551),(1001,3318087),(1003,14942340130748496445506),(1004,218259904036963),(1005,14610298737421724516418),(1006,222108194734179),(1012,98531217857769513719308294),(1016,53332018831392),(1019,756685010740740136),(1020,1026940575633997924),(1021,109960961769604),(1022,954843394345042004),(1023,307042076661112988414421516332),(1025,1134987379439861884),(1027,1144034165945630846),(1028,981902380337037398),(1029,819735405523927094),(1030,1035908187637710950),(1031,1008886589873487968),(1037,657604719426961424),(1044,8389353557),(1049,4685909891720273322016),(1053,10067443733),(1066,8781695141208258961583),(1070,140200014823574),(1071,6752183940747769995358),(1083,140204713033911),(1084,69822476669742844266422359),(1085,140200014921878),(1086,810728206269186100),(1087,4990047236500344315685013342699654),(1088,100616656552071),(1090,99515802632276),(1091,8449599694789079015572),(1092,40878466961410820634091620507504132230),(1093,17613609726801645310645872814238875652),(1094,544996034964398118),(1095,1148555360644874430),(1100,4612176960270029594628),(1113,1040432131183288470),(1126,1491011),(1140,3837377668281105031209),(1142,2150098842999179771801091845554182),(1144,73752887527039391577047177),(1146,1117012568181407864),(1148,108314177495172),(1149,1031424932129874068),(1150,1116993323036344440),(1152,8560329705973257527462),(1153,8523301078498788278405),(1154,1116972980930379896),(1156,8560329705973257527465),(1158,77380587633871626778149068),(1165,14462814841979846115358),(1189,563006585048571945),(1213,1049461872507076812),(1215,1035927977974374454),(1216,69827377741886),(1217,572025877991710751),(1218,51682885672982),(1219,68726255427661),(1220,69825297276990),(1221,572025878662799391),(1222,113260906135695),(1223,1071984270166614182),(1224,69827377815614),(1225,66498963570875804693971084),(1226,544969643463712790),(1227,3210012722792375951391),(1228,9445881522748330311893),(1229,50583374045204),(1230,9408965512753543889007),(1231,8523849820),(1232,954846142989500446),(1233,549493036112338997),(1234,8523849836),(1235,572004987136565279),(1237,495453140528439366),(1238,2039892),(1239,983124),(1240,2039904),(1241,16644841592),(1242,983136),(1243,12080283700),(1244,436896998315434013),(1245,1148505326489878670),(1246,117109263433768),(1247,123158791979092),(1248,15033172052),(1249,1843284),(1250,786516),(1251,604186074354943536044875022504),(1252,786518),(1253,15101247574),(1254,1843286),(1257,544965795038658580),(1258,572017632124526614),(1259,1107986125593690175),(1261,10603986974),(1262,90713467822100),(1263,12214501430),(1264,8412724170455587283040),(1265,19949268407121976427069444),(1266,8389361747),(1267,81919253839900),(1269,12080578612),(1270,252231819058339855),(1271,10469769244),(1272,109961162686516),(1273,136905640345652),(1274,140754602557599),(1275,1148522370866495638),(1277,100616656642183),(1280,1153061707843035311),(1282,983126),(1283,855784546259771542),(1284,47834460618772),(1285,69825297342526),(1286,116010759012502),(1288,69825901346878),(1289,1040442026653720711),(1290,8191340744467146784910),(1291,1153060608667254963),(1292,1044934630963486856),(1293,572008835561537558),(1294,711649014467035166),(1295,999899734335545494),(1296,140749770711190),(1297,68727664812061),(1298,9371954918370892693659),(1299,45633491083284),(1301,73752887527039391577047172),(1304,572004987136368662),(1305,30790016999460),(1306,11990861078954968186946),(1307,69826371084375),(1308,1121496924677243028),(1309,572010484829143110),(1310,279253966913970214),(1311,3837386693623106936873),(1312,68725181653069),(1314,75566866777478066511241399),(1315,572024230200983633),(1316,31435797804513967284232230),(1317,86321730224261),(1319,69827377856604),(1320,436895898602479645),(1321,51682885673030),(1322,1121500773102272671),(1323,68727664713757),(1325,53332622442513),(1326,140204444549301),(1327,8191210155471250104470),(1328,125357748363373),(1329,59847953106111429574983815),(1330,4686017978109585170463),(1332,1026913082406707240),(1334,563009333223923732),(1335,1040441476292984872),(1336,563009334029361220),(1338,68725986992196),(1339,109960827248721),(1340,69825297104947),(1341,436895898602283028),(1342,76168082578372321199407124),(1343,436900846605959197),(1345,423386199232012307),(1346,108308070047826),(1347,486445941139071012),(1348,9445881522749001547966),(1350,252231819259592726),(1351,8560320698775009263749),(1352,8389361715),(1353,563000534714720276),(1354,999908531435200647),(1355,9003002017000365522965),(1356,9371909852130196578344),(1357,81919790997589),(1358,9933226007),(1359,8389435484),(1360,382836758209249309),(1361,572010485164269597),(1362,68727664844892),(1363,30790016999444),(1364,562997787881611284),(1367,17047691390),(1368,16913277052),(1369,67103426624814251014062222),(1371,495453140528291910),(1373,69827377766485),(1374,1121500773102297238),(1375,436900847075696657),(1376,4686035998007800078353),(1378,1153061709319880887),(1379,69827176489054),(1380,562996688168656916),(1381,1107986125593870486),(1383,9445881518896482418832),(1384,1153052908998426768),(1386,1157548807681933404),(1387,9372062948129113825311),(1392,69827377668125),(1393,1107994922022486151),(1394,139654017376430),(1396,572010485164728400),(1397,69825901404230),(1398,4058752127206894788649),(1399,544994935452770340),(1401,554003234286264390),(1402,69827377872990),(1403,74357424264358147099336872),(1404,8389607525),(1405,9076838540034976899143),(1406,105011884302430),(1407,77380661420841874503426226),(1408,563007134804508708),(1410,140750240473255),(1412,140200014946454),(1413,140200014921894),(1414,1843320),(1415,15100985398),(1417,109960826855465),(1418,572025877991768095),(1419,1035945576267300947),(1420,6443163731),(1421,1026899886588960809),(1423,74960079208566763698167890),(1426,9076843046387410083975),(1427,100615448461398),(1428,9482563298827141521544),(1429,1148557009174192318),(1430,124806717800596),(1431,140753528930479),(1432,9150490359409638965264),(1433,9408911461862038347942),(1434,1153056756819443887),(1436,1153061708783009975),(1437,1121500773102297223),(1438,954842291477291049),(1440,15100969012),(1442,83019436843093),(1443,562996688168853533),(1445,66524144902164),(1447,36573843430010865532084232),(1448,69825297104955),(1449,100616455315606),(1450,1116992775226073129),(1451,1116992766971650089),(1452,69827377872958),(1454,1031423831812767891),(1455,140200014946463),(1456,77380587570812985120686244),(1458,563003286043746333),(1461,1035926878865449012),(1462,436900846605951005),(1463,9002835366219214913669),(1464,1026919679208005684),(1465,125357748330601),(1466,1135032458745421929),(1468,824257697989820468),(1469,1035941177416278159),(1470,454894352247177257),(1471,140749770719407),(1472,563016480653590596),(1473,9003002017000365129797),(1474,563005482517045289),(1475,792713258406576209),(1476,1747442840008957956),(1477,4612172464368527310884),(1478,262468981064678267941168398340),(1479,9445881522749001416894),(1481,69825498669118),(1482,15053020599039849799746),(1483,123314344747336099095494722),(1484,436899193781739549),(1486,1107986125593763990),(1487,563003286044237904),(1488,136354743525417),(1489,1783483730447704105),(1490,572010485097168925),(1491,140204712845471),(1493,2066283061725517496327),(1494,1148557009710989502),(1496,6494033123002691993736),(1497,3726494533608875917317),(1498,30225949706249592599789572),(1500,572016533284118608),(1501,1153058410180968631),(1502,2064491),(1503,4612154448320481894436),(1506,8389484636),(1507,8389361723),(1508,9408965508355497582782),(1509,69827176046639),(1510,3468379729814993813526),(1513,3099395315889445421062),(1515,58830852235300),(1516,2066283061726054572070),(1517,1117018060303040604),(1518,4612172464368527310916),(1519,468430992672219143),(1522,3837386691975785865248),(1524,9298163434072474353694),(1525,1459212464192790532),(1529,8523702366),(1531,3431436709216217350150),(1534,77078356151936474907336882),(1535,108312969494662),(1536,3837174991453258162181),(1537,68725651152941),(1538,968378385771700374),(1540,69826370846779),(1541,5719867316399970477297095736967180),(1543,12064648055249806393410),(1546,1153061708313116831),(1547,572010485164277791),(1548,122408425186410819356295234),(1549,32439351549988),(1550,1004420927826411550),(1551,77078245480477032680317118),(1552,1130537659036631188),(1553,9076798001593969074199),(1554,4501446951832817950743),(1555,68726725247067),(1556,609136625549358428175966994566),(1558,7674638264415529607308),(1559,73752924596187168735658117),(1560,3800281511003225767943),(1561,936845489248256133),(1562,436893149621911583),(1563,1107986125593895081),(1564,15905824860),(1565,5172623582532897679568863211782182),(1566,1886474563802689474874628349550598),(1567,7416347802642181816360),(1570,15100870696),(1571,123706333118504),(1572,563003286043754525),(1573,1026913082138239016),(1575,50780714031842564631756829),(1576,131404995559591),(1577,1148557009711120574),(1578,486445940870610961),(1579,436896998315253782),(1580,563003286044188752),(1581,423386199433338911),(1585,1044935730206638215),(1586,436900847075713041),(1587,1153058410180968679),(1588,86321730297989),(1589,139099495530524),(1590,131407076384942),(1593,1121527164602982497),(1594,1153058410180960485),(1595,69827176415311),(1598,9371702663459204046949),(1599,59380540940324),(1602,53332622434321),(1603,436899747228540957),(1604,981901280825409620),(1605,69825498636355),(1607,954849442665644116),(1608,92918800089233),(1609,17180385329),(1610,675614716601188420),(1611,139654017433777),(1612,81917374799922),(1613,53332622811168),(1614,1040435979809603750),(1615,8389492795),(1616,2576128490155799620174094440783916),(1617,47834460635158),(1618,118209647952019),(1619,170158797759864816824706172686144343425028),(1621,6308945987),(1622,122602056712224),(1623,563003285440184388),(1624,9408911461862038323398),(1625,2535568627544799430176282276905004),(1626,391843957598109715),(1627,1148541614937571536),(1628,15089819494550180372486),(1630,999903582089371783),(1631,1040457421293019305),(1632,1044935730676441223),(1633,69827377766429),(1634,74961665921338909268279441),(1635,1116979029250982008),(1636,4612100380382988746797),(1637,16040902799),(1639,3210102794784923336711),(1640,1468229559052197894),(1643,125906229543045),(1647,563007134804705316),(1648,631424986976139899957829845014),(1649,127005875388591),(1650,572010484694507549),(1651,1098994319703179412),(1652,15034130528),(1653,1144031963700273247),(1654,121502545199184),(1656,1067469673342738564),(1657,9261373532570748764310),(1658,631423777755100336306609701014),(1659,262463237744553761983627837444),(1660,572025879065796695),(1661,572025879535558743),(1662,563003285574426644),(1663,423386199231815687),(1664,8818336396986193051784),(1665,74357719601440899416244374),(1666,9076870067985376010409),(1667,2150158272886700134584118252052486),(1668,69827377815646),(1669,2028404385377269767271806780194822),(1671,262470492037476332790507159556),(1673,33249297426071185527193622),(1674,3726494533608876089364),(1676,77380661434355422500454590),(1677,118211661512887),(1678,572024230133956687),(1680,119687567288493311217205314),(1681,562996686424023069),(1685,1071983720276615337),(1686,572025878663061566),(1687,963883583378350217),(1688,170161456418732482824153409256714609737772),(1689,544969643463712806),(1691,139100300935196),(1692,262474119257666047147430658054),(1695,563017029469773901),(1696,1108003718115508390),(1697,1148553157192073366),(1698,118210252169382),(1700,59380607868999),(1701,15089679871965743341574),(1704,572014334193680422),(1706,74357498236005667501957255),(1708,3837174995301750185989),(1709,7181320242),(1710,16912449632),(1712,252230719211118612),(1713,1010197459362776192571587182654),(1714,119688268305299409180672066),(1723,1416241610797576531044503415009550893200752644),(1725,454894352381419561),(1726,252230719546695721),(1727,69825297080375),(1728,555361926459572833109540019335185274494999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xefe036811b1161 0x12c0208b4106ed 0xacc69b43778296 0x9a4464804b117a) (w 0x52c020837701c2 0x28c408883be8567 0xacc1ad873d10b2 0xddc07082691192)) (q (w 0xc02580410296 0x4d409c880e8083 0xee40ff87fa8097 0x52e332871e826b) (w 0x34120ffc32d0ff5 0x9a636c8cbf15ca 0x4ac0a3807303fd 0x2204278828f10c2))) (q (q (w 0xa3e07080ed03ff 0x12c208fc11f1ab9 0x154c0208493051e 0xace00185150ade) (w 0x219c03f812b1929 0x157424982b31226 0x124c25680030ade 0x59c001855d065e)) (q (w 0xace001855d0002 0x1fea1bbc3630171 0x7fc07f80f513f6 0x13c428a853113de) (w 0x15bc2ae8553023e 0x15bc2ae89db0006 0x267c001411f8006 0x3b42a0828e83ff)))) (q (q (q (w 0x13c40ff8d5d1336 0x15bc2ae85530082 0x35a08fc11f0006 0x2d1c42281b913f6) (w 0x1b7424984b9094e 0x47c433812b0082 0x35e001855d0ade 0x197444680170785)) (q (w 0x82c06c8947101e 0xe145a9819f03da 0xeac3d487c30006 0x219c09581b9001e) (w 0x129c0b584b90dba 0x10bc3ac804105d6 0xeac2b585670aa6 0xa24001855d0ade))) (q (q (w 0x47c433812b01ae 0x157436e84b9094e 0x3e15980030ade 0x3c001855d065d) (w 0x35e3328682801f 0x2d1c41a81951129 0x215c2a980410926 0x400780030ade)) (q (w 0x4ac50f859481b3 0x215c06c88ad112a 0x42a9856f001e 0x1d246b2400f8006) (w 0x12c425680e701de 0x3d40b080de81b3 0x1a9427887fb107e 0x281c18e821f04c2))))) (q (q (q (q (w 0x5c06fc32f0172 0x44c34a875305a2 0x1eac1b985d704c6 0x1f3c3db822307c6) (w 0x148c3d987d70822 0x12e4253851d1aca 0x34fc08883630dba 0x36414a8b470dca)) (q (w 0x13040238af508b2 0x26144cf849302ba 0x3c02080031302 0x98417380de823f) (w 0xdc450387a704c6 0x37e2c584b906c6 0x37c391865d07c5 0x1f9c3d2814700e6))) (q (q (w 0x1d0c3a483690f9a 0x3bc02387cb0e8e 0x130407080e701da 0x129c4c281110962) (w 0x10400186dd0926 0x162c0ae811f001e 0x1b60368ab081bf 0x2614088824d0961)) (q (w 0x1b7424984b9094e 0x1dca06fc0df001e 0x10424984b101da 0x37e08f80df11c6) (w 0x444558873d00d9 0x1b608f800f130a 0x3d439183771019 0x34e40dc845901fe)))) (q (q (q (w 0x10c4a388490a2e 0x47e1ec84a709ee 0x29444898043128d 0xf64023885f023e) (w 0x12e44c281110982 0x10400186dd0926 0x37c21783ab001e 0x47e587804380da)) (q (w 0x8342278c97091d 0x236c69c861b1426 0x352a0b0c3d911a2 0x28446a88b97051a) (w 0x3d4405816107b6 0x130402381b901fe 0x14944c288390222 0x129c08f88d70a2e))) (q (q (w 0x436e84930972 0xeac00780030e2a 0x10e02180df085e 0x11643428c930e45) (w 0x44412640df88a2 0x12e425389851336 0x3c036811f8dba 0x13c408f406d8086)) (q (w 0x10c036800f11a2 0x1b60008c450087 0x20d429183591159 0x124c03688a114a2) (w 0x47e00080430082 0x164c65c8d81010d 0x47c25684af0b2e 0x104001806d1142)))))) (q (q (q (q (q (w 0x124c2608047112e 0x3c0008043130a 0x1a542ec83e2801f 0xc3c3cf87190fa6) (w 0x15ac25f81550622 0xc9c37287548087 0x1b618088cd05a6 0x247c08fc359107d)) (q (w 0x343a0aac0ed09e2 0x12c4179842f004a 0x454036815502c3 0x159c2b58043098a) (w 0x7416983270002 0xc18088cd0926 0x362036c00f0082 0xd6c2cf891f01be))) (q (q (w 0xc1c03987fb065a 0x13c441f88611076 0x30f425880e101da 0x1b452989850222) (w 0x2334249801d064e 0x1040018a650602 0x582036c515001e 0x44408a807f1076)) (q (w 0x15ac4898043098a 0xc9c000855d0ace 0x2334249801d05a6 0x3c02080030602) (w 0x2ec177404380da 0xd9c2cc87a7035a 0x358c228846106da 0xb4c1938521172e)))) (q (q (q (w 0x1e245298301119a 0x261408883468177 0x129c036804301b3 0x10419386dd0972) (w 0x55c3404043801e 0x10441de84290862 0xc16985670ad6 0x3bc3a7803d095a)) (q (w 0x39c18088cd003a 0x3c2498043095e 0xd6c48f406d8082 0x129c0dc84f110c2) (w 0x169416140df81c2 0x10a466883c30822 0x37a0aac59308a2 0x1b44c28111133e))) (q (q (w 0x1b7425c8043095e 0x1040018a650926 0x15740b34043801e 0x1b602180010006) (w 0x1d5c03280bb0159 0x3bc01e87490e86 0x74553889b01da 0x1b44c281150926)) (q (w 0x29941938301119a 0x400780410006 0x55445040658086 0x1f243ea889b09e2) (w 0x12b425780ef007a 0x10c0368a5300ca 0x124c00e82d30002 0x1040018301119a))))) (q (q (q (q (w 0xd4c5de4003801e 0x3e00188c30006 0x7b410585df12bd 0xc7c01ec6330c62) (w 0xc45389850222 0xe6418d40418002 0x157c4b8886d0daa 0x13c44a440438aba)) (q (w 0x4453803d0086 0x1a5416882d311ba 0x124c00786330c6a 0x25c2000c0031232) (w 0x438e80410daa 0xb4c46e82d10c62 0x18cc24986350d2a 0x147a000c003001e))) (q (q (w 0x356a001c54f0582 0x21fc2fa400f85a6 0x2b942f8403d8c32 0x10e08685c88083) (w 0x16c2032c2ab15c9 0x3c405f406d91fa 0x2b2a05dc871070a 0x76427988670096)) (q (w 0x1b3c35d8a39088a 0x3842ae856f0176 0x23f4565404b85c2 0x165c0d388708177) (w 0x26cc4a681b90256 0x25d41a8884f0a62 0x38425c84a706a6 0x339400a404b8096)))) (q (q (q (w 0x4bc092880f143a 0x111456540158256 0x13cc00a40bf85c2 0xd4405f8a3903b2) (w 0x38402586cf0d76 0x12e27a88b6802b 0x216205fc73f0005 0x37e0958597034e)) (q (w 0x2c2a00ac01513d5 0x556170897701e2 0x1b3c0abcc370a0d 0xa0aac2e102aa) (w 0x21620b0c8cb0e6e 0x2662a9855f0132 0x65a06fc0df1a85 0x149404c80df05ce))) (q (q (w 0x58441b84f3117a 0x232c36783870e6e 0x540aa88c70133 0x154c4ce40158002) (w 0xd4c564897481bf 0x5562498001109e 0x1b3c0abc2e102ad 0x55600a835102aa)) (q (w 0x18644c780651211 0x1b3c18f86b10632 0x58600b874e80cb 0xa0b3c523095d) (w 0x22f40b388c90e76 0x2a92001c493017e 0x22fc29880bf8dca 0x22da0cac6b913e6))))))) (q (q (q (q (q (q (w 0x232439d8bbb0c46 0x65e00088c71552 0x65a0d6c55d1309 0x26400088c7032a) (w 0x5544638003106e 0x319a001c001002a 0x4a448240158c32 0x14c455240998246)) (q (w 0x43728351109e 0x55415b897682ab 0x315c43841558002 0x65e1b08870832b) (w 0x7fe25c84a709ed 0x24c0ec83ff048d 0x27c06080c9090e 0x2cc41668507069e))) (q (q (w 0x213c10e81ab1056 0x32404f8506843f 0x11dc23e882b059a 0x87c03f859b0447) (w 0x2534427853103fe 0x321c43841ff8002 0x5544a681ff043f 0x41a8884f0a62)) (q (w 0xbf411a890482ab 0x7fe0a380f7020a 0x3dc08280691209 0x23d20ffc1b903fe) (w 0xd4c4ba42358afe 0x5560008155049b 0x1cc15382a1047d 0xc1c1cd89050e62)))) (q (q (q (w 0x51c03989048513 0x2b54068428f860e 0x21c41a8884f0a62 0x34615b89771306) (w 0x154c039822318b1 0x129c0dc82890132 0x1a9c356894d0972 0x7fc04c81050442)) (q (w 0x213c64388710a0e 0x148c0d6897706a2 0x129c2f980d1129a 0xd1433d81db0972) (w 0x5544ac800311c2 0x2c7c14740d18002 0x44408d88710be6 0xc470849301a2))) (q (q (w 0xe000815512b2 0x932068c65d15e5 0x86a001c0030002 0x13cc00141558c36) (w 0x186433686de83ff 0x16b453087028437 0x20fc48985250dca 0x248439b80628447)) (q (w 0x7fc00183510446 0x1cc034880283ff 0x7fe0ff891e8447 0x171c126c4430cb1) (w 0x171c13f824c8513 0x187c35d8b2d0b96 0xace48a828f83b6 0x211a15bccf10b8d))))) (q (q (q (q (w 0x2b2442242c39592 0x38427981670926 0x7fc1a884930566 0x29ec4a742b38006) (w 0x214414780e109e6 0x91c121829b0696 0x187c0ed85f30446 0x124c0ff82b312b6)) (q (w 0xd4c00184f50006 0x35e5e580d68007 0x33c20ffc2650d05 0xa3e2e585c7006a) (w 0x7e633081f90bbd 0x21f2159c6450b39 0x44f5432f8246 0x19e42dc40038006))) (q (q (w 0xdce39d8014868f 0x1c7a1bbc6890909 0x19c439843bd8522 0xf0e1e98502877f) (w 0xec211ac5850469 0x196c24743b18252 0x68c665873087eb 0x7741e485c887ef)) (q (w 0x7741e4810d0c42 0xf6105803c821b 0x100630c8623122d 0x263a202c4f511a1) (w 0x82c45983190e4a 0x102657183b4880f 0xc42205c619080d 0x44da440d83da)))) (q (q (q (w 0x14b428e87768853 0x1904291870a8857 0x25640a0810c8867 0x247403f89750866) (w 0x2640ca44378002 0x42148111086e 0x148c2c58296886f 0x421b842912ea)) (q (w 0x51c27a822a852f 0x10de2ae8aae8457 0xa5c39b8111130a 0x1cdc21b44478852) (w 0x8ac23e8592886f 0x10dc67e852301c2 0x8ae2238429052e 0x8ac21bc4f5123d))) (q (q (w 0xe4c52f422b852e 0x111e3f485928727 0x82c13483950645 0x113e4dc884e872b) (w 0xc7a01ec6cf0079 0x4bc3fd4459824a 0x1ae4370445d824a 0x1ae448a445f8c3e)) (q (w 0x1dda230c4f5002a 0x147c41f447f8392 0x33ec490821b14a2 0x5434d83e50cb6) (w 0x100424984f5122e 0x33e40d78920802b 0x124c27a8a51107e 0x80c6364015802a)))))) (q (q (q (q (q (w 0x1a64585824f1672 0x54214421b8d3e 0x5614b822b0006 0x82c48483f90489) (w 0x1a7c363821a8457 0x10dc14b421b9776 0xf6c6874015802a 0x7ec67b429787be)) (q (w 0xfd61ec83f483f7 0x12c2200ca51109d 0x2de17980b7004a 0xe8e05c83a31981) (w 0x2534200c3590801 0xc214c4930e7a 0xe52240c001002a 0x2b5c43843958db2))) (q (q (w 0x1652244c35b0366 0x316c470449f966a 0xd6c438848103a2 0x400a894d0912) (w 0x2384198819686b7 0x400a835b03a2 0x5439d81978902 0xd6e27a8916802b)) (q (w 0x226a240c4f311ad 0xb4c68a448989ea 0x70c6bb44b1864a 0x51c15882848997) (w 0x130c088885e850b 0xd64528883e89bb 0x14164d8849309ea 0x28f228ec35706e9)))) (q (q (q (w 0x1ca2290c1f5064a 0x21242ca83750cda 0x14b6379835706b2 0x1bcc3948471171d) (w 0x1b741a989ea8a5f 0xbec61445058a0a 0x14fe153831885f7 0x16522a0c2a70ce5)) (q (w 0xd5c1ba8b2b0cda 0x100624984008ad3 0x4200456d8a0a 0xd4c46344018a0a) (w 0x141400084010ae3 0x35459788548803 0x213a2cec3570b2a 0xb4c1ac859f9542))) (q (q (w 0x40cb88ab013a 0x3b416882f08b43 0xd642ca884f166a 0x2742d088e10db2) (w 0x15c400081971156 0x44b18401129a 0x141400084290a0a 0x100603a8a4a813b)) (q (w 0x1c84332866306ed 0x51a1bbc3690e46 0x2742b8442980d6 0x51a04ec0010a0a) (w 0x15b44da43fd87fa 0xf240f285ca8adb 0x14142b685708b43 0x15c619580a88adb))))) (q (q (q (q (w 0x226a2d1c60f1895 0x183c41a45a78c1e 0xeec4ee85ca8b5f 0xd642d780ed1412) (w 0x15c42d186bd0b52 0x16be2b6809d0bf6 0x9122d8c2e71939 0x167446845b38cf6)) (q (w 0x2dcc1988861134e 0xd2437885b300fe 0x2742fd85af06ae 0x183c452459d8ada) (w 0x269c0e888da8b5f 0x16742d7833110d6 0x25722cec56d013a 0x183c45745d798fa))) (q (q (w 0x18244a245ed8ad2 0x17de33685f08be7 0x1fc2d489210da2 0xa4120824503d6) (w 0xd242ca867b0de2 0xbac2fd85ed06ae 0x183c0d988a48053 0x2742ce802912ce)) (q (w 0x183c44940298ada 0x15b404e83530b3b 0x1fc2d945ed8052 0xd241a986f1116e) (w 0x2742fd85ed06ae 0xa601482b90052 0x271a2f6c1b31195 0x16a41ab83530e1e)))) (q (q (q (w 0x17ec2d186bd0b5e 0x187e014856d013a 0x12e4253832701b1 0x1bc42d940d98aba) (w 0x3d409281b88c87 0x20345a283048c97 0x36446d83a30c96 0x9bc46089b91092)) (q (w 0x259c03f89530aba 0x129c48b8609128e 0x20fa06cc5fb0972 0x1fc48988b71372) (w 0xd641a986f1048a 0x3641ab83a50692 0x2742fd85050c3e 0xa439a873d0ada))) (q (q (w 0x27603f86428053 0x354206cc4f11299 0x180c000430583ea 0x14160958a208747) (w 0xa601483a30ad9 0x219a020c0410be9 0x443fd456d870a 0x254a30fc013001a)) (q (w 0x1bc42fb46438c06 0x328a2fbc6d104c2 0x1b64681464b8222 0x1b1e0f683f48c9f) (w 0xe0236fc6731511 0x1524389414f829e 0x15fc05245498ca2 0x1c0626582ee8ddb)))))))) (q (q (q (q (q (q (q (w 0x1b7a384c0470f95 0x19b442a46df8a5e 0x1c460818c8e8e1f 0x2fda38bc2e119ad) (w 0x180451f442f885e 0x168636285a08c03 0x2e322a4c6bd0a91 0xeac5da43af875e)) (q (w 0x1cbe3038b4e8e33 0x12d233fc6d50cfd 0x5744f144b582ba 0x13861d684e08e7b) (w 0x86a086c0770219 0x1cd4296421b8e6e 0x27630d809c8a5b 0x34e239fc5651909))) (q (q (w 0x186c1154757875a 0xace31782b28457 0x6ea14bc3ad052d 0xc942654005800a) (w 0xeb65eb84848377 0xcb21d7c3af194d 0xd8c290432d81ea 0x132e0af819e890b)) (q (w 0xefe2c2839b077d 0xb8438b844500d9 0x1116076883880db 0x18be41f80ed116d) (w 0x1d664508607128d 0x259a3adc60f1141 0xc723aec8af0c0e 0x251a3b0c6a30d62)))) (q (q (q (w 0xd8c391476593c2 0x123c358865b0646 0x130c1ec81110bea 0x1db62ae86d91476) (w 0x190a2e9c5d30981 0x182442346438c12 0x1ac417385f68edf 0x1dee10581df193a)) (q (w 0x2302134c2ab04d1 0x4a419747858c06 0x1e1e3018916865f 0x8023c4c1c505ed) (w 0x150c0524201807e 0xe1c297478b8a72 0x15742af87668f1b 0x9fc4cc47678aa6))) (q (q (w 0x1e462b488748f1f 0x2e523c9c8330b31 0x111e2c984470932 0x1cf23cbc21104c1) (w 0x2840d147a58332 0x68c23280c88f6b 0x99434347bd8142 0x102c03247bf84d6)) (q (w 0x15c48440658416 0x222201ec619007a 0xcd2205c20b0db2 0x139a3e3c5390a86) (w 0xd8c32d848f131e 0x1db434589890e3a 0x2422247c6d90aba 0x34aa273c3b9076a))))) (q (q (q (q (w 0x1bac284426984d2 0x23923b6c5670932 0xb5417847c98ad2 0x17e43588c9c8fa3) (w 0x26241ec865b06c6 0x1b6426184c713aa 0x1b1e36389d48fbf 0x4741888049098d)) (q (w 0x1f8e08887de8fc3 0xf2c00880130765 0x82c24743cb87a2 0x7140df81b48fcb) (w 0x18640328bba836b 0x1f9e305891480cb 0xc0446682d30369 0x104c20b8588836b))) (q (q (w 0x1fa624c84c28b13 0x3ca384c7090981 0x1da60ae87430ed2 0x2a0a3f2c61b0fc9) (w 0x126c26147eb8936 0x28f23e5c7690f96 0x13023f6c36d03de 0x4941c747ef95f6)) (q (w 0x26243f78722871f 0x1fce01489c48fdf 0x2eaa3fac2c5074d 0x2a1c5be4801823a) (w 0x2e0a41ec1c51077 0x1afc3c488e901c2 0x213606a83808f13 0x1e3211ac235033d)))) (q (q (q (w 0x3a45d9478d8daa 0x2432437c29710db 0xe1c2c482dd0a72 0x1bcc35f86d50492) (w 0xbdc16b8bd290ff 0x1a94359831a9103 0x222608d84c69107 0x1ef40cd8a250345)) (q (w 0x11f4412419b813e 0x224619280a88f7b 0x2f4a206c40d0be9 0xa45a5841901c6) (w 0x12da454c5a50b72 0x22045be48b58d4a 0x16f430085bb0862 0x16ee01485a5038a))) (q (q (w 0x20ea2dec5290b35 0x18060e289990c7e 0x20ee1b7811b1435 0x20043f583670e01) (w 0x2d440dd470185a6 0x1fac38082ef1002 0x9a0ddcbf305a6 0x28d2063c0c704fa)) (q (w 0x165c2cc8beb0a36 0x16e40e5818f0aa6 0x169457788a917ca 0xd642b48835114a) (w 0x228c45388af1126 0x168c01486ff112e 0x9fc32b84270c7e 0x9f607088b48397)))))) (q (q (q (q (q (w 0x23641ba8b4b18a6 0x16e635f8601158a 0x2c6c48a807b0189 0x196c66582a10d06) (w 0x25742dc85950ad2 0x10f431f85a3107a 0x9fc32b84430896 0x16e601489b6818b)) (q (w 0x30b20e5c1cb018a 0x205442b86018596 0x165441a81ab034e 0x2162380c3590692) (w 0x6ac0d388170c02 0xd641a48595106e 0x72c38080c50c03 0x9fc32b844b087a))) (q (q (w 0x225406a83a6818b 0x30b442b41cb94ca 0x165440a82cb0396 0x15744498a5b0692) (w 0x220627589148397 0x8a2454c5a3107a 0xaec63f82310402 0x20ec1b487ad0382)) (q (w 0x30b442c41c197e6 0x1f5c208879f0382 0x20dc14182cb174a 0xd641a48595102e) (w 0x72c45488bf14b6 0x109c31f85991066 0x9fc32b844b087a 0x15742d18bf31916)))) (q (q (q (w 0x141443441c1818a 0xd642ca8847034e 0x157441e81bb11b2 0x70438086011916) (w 0x195c21e844b018a 0x3162d1863f04fe 0x257445787891195 0x17bc10983f08383)) (q (w 0x72e275862b0be2 0x12e45638595114a 0x166433c88a88403 0x127c46c443d8aba) (w 0x1652225c1bb0f12 0x8042258b6b0396 0x1574645871d0cb6 0x1aa435586e30382))) (q (q (w 0x26643898a170d42 0x1b7435f84b9018a 0x9a062c3530b46 0x11dc0e5c2cb0146) (w 0x296c2cc8201902a 0x18ac2f7449f8826 0x28c01384630906 0x6ac40a80a38596)) (q (w 0x16544528835093e 0x104c563835906ae 0x72c40b44638aba 0x11f41ac83570b2a) (w 0x118c21e859908ee 0x7042ae871d0cb6 0x1b8c37b86f30d56 0x104c48686a10d52))))) (q (q (q (q (w 0x10f636e85a30d7e 0x20dc0d580a3102d 0x2dac1ac83570b2a 0x196c231843d0896) (w 0x7042ae8c8b0e3a 0x1aa435085a30dba 0x1bdc37186ad0d56 0x1afc209890d0de6)) (q (w 0x313a051c0c506a6 0x19c439685530b0a 0x6ac10040c58716 0x31454c85970b26) (w 0x20d41a483570b2a 0x151c28a84b90f16 0x15a400d41c18a86 0x1fe405a88070b76))) (q (q (w 0xdd4338872c8037 0xeb2100c3570b2a 0x165434882d50506 0x242c46581c516fa) (w 0x155400d820112ba 0xb562a9855d0ab6 0x11cc17c82cb004d 0xd5c1a482010b0a)) (q (w 0x15dc07487a4875b 0xbdc34982d305ae 0x214c0e28b7d034e 0x6c1d6895d1196) (w 0x20f43468a468037 0xeb63fc80b516fa 0x8c0cc81850e79 0x1a4c53c82d70aee)))) (q (q (q (w 0x23a40e28b7d05ee 0x72c2ca41998376 0x205c0e5c3570692 0x1ef216bc47708fa) (w 0xeb416b81990396 0x164c23b801b1916 0x7041a982d50b2e 0x14542a385390a86)) (q (w 0x21fa00dc5a30146 0xd4c5aa88cb012a 0xb2c1d340958152 0x141442c873f102e) (w 0xd241ab859501aa 0x2a42b886dd16aa 0x6c2b8809506a6 0x2d2a00dc6dd0972))) (q (q (w 0x2a2444a86a5152e 0xbda04ac6bf158a 0x127413284b701c2 0x19c434180a5057e) (w 0xf1c3d880950cb6 0x146c23e889b172a 0x225c35f85970b32 0xa0c28e88a70152)) (q (w 0x2564cc86510c7e 0xbbc07181ff1a15 0xb4c5a584190cb6 0x2542a9818f0e5a) (w 0x180c0e089990c7e 0x15a441a8893114a 0x16541ac83530a3a 0x1bfc44b80a9115e))))))) (q (q (q (q (q (q (w 0x3a43a940958b5a 0x1fac1698b4b1002 0x29627588d08147 0x3c48c8491110d) (w 0x2d2c05180e1172a 0x18e4052400f82ba 0x146c2cc800f0147 0x1da20c7c5b90b2e)) (q (w 0x2d2c17788010386 0x212a0ccc7eb05a6 0xd6419a41ff86b2 0x34dc014819884cb) (w 0x13e4132878d0ee6 0x1bfc0c781ff0a6a 0x11e464d85970052 0x26643288cab0b32))) (q (q (w 0x13ac490418f86a6 0x1cb20c7c18f0333 0x183c340865b0a3a 0x2141288c0a83ff) (w 0x1d4c3af877f172a 0x38c0df8743000e 0x2d2c177880101d2 0x94623e847b05a6)) (q (w 0x332c132c2cb018d 0x1f2440c83490e5a 0x163423e825106f6 0x157c2aa81ff08ee) (w 0x1bcc12788cd02d6 0x12fc68941ff8aa6 0x7d4396865b15da 0x7fc3b3801f0a3a)))) (q (q (q (w 0xd4c2a9860f0dfe 0x6644cc863f0ca2 0x7d465a8768803f 0x21220ffc2d31002) (w 0xb561ac852d0da2 0x7d45a58c0103fd 0x93c16a877303ff 0x5340b980290de6)) (q (w 0x183c0c78553003e 0xd4c31c8b54803f 0x7c0a6c5710166 0x6c04a86dd0dfe) (w 0x63e0ff82d4803f 0x166c014815d04a2 0x183c2cb855f0aaa 0x924100801883ff))) (q (q (w 0xd4c10080b48033 0x154c00c81ff049f 0x28413241ff8b2e 0x33ac403882f0692) (w 0x166c23b847d03fe 0x2b12050c4b90b2e 0x93c5aa80b508e2 0x2842b880b306a6)) (q (w 0x14542a385390a86 0x1b7437f8095003e 0x122c063401f8036 0x5c432884eb018a) (w 0x22540e08b4b1332 0x215c31c82cb013e 0x224c0d581a7102a 0xd241a98595106a))))) (q (q (q (q (w 0x7c00d88af06b2 0x148421187aa812b 0x142422386890dde 0x164c007840f0932) (w 0x6fc5a5816d02e2 0x1d1c3e687530e9e 0xbbc0e1815d0fd6 0x3e30782d31002)) (q (w 0x1cb2050c029031d 0x196c1458669090a 0x163c40286810d0e 0x3c3a785530ab6) (w 0x20045a5815d01c6 0x183c16982ef0386 0x2ce3f58768801f 0x183c014800f031d))) (q (q (w 0x1302007c9990c7e 0x1a4c2bb88ed008e 0xbc46b086310516 0x16440b886810d0e) (w 0x3c05140c59956 0x119c275848a801f 0x1654165809f004e 0xd4c40b88590a3a)) (q (w 0x2664328878f0692 0x5cc0b581ab034e 0xb2c2ba400f801e 0x6ac0d3882f10ea) (w 0xd641a4835710a6 0x72c409400f801e 0xee40b740278a16 0x4400683cb0026)))) (q (q (q (w 0x9a051c5430a72 0x11dc10080278b0a 0x5ae05185430a8e 0x5ac2c985530401) (w 0x6ac0d381bd0146 0x12e416980a105de 0x79a050c5150c1e 0x11dc0b58027001a)) (q (w 0x69c00c85530b26 0x151c28a84b90356 0x661ab85430a72 0x643e3878d0ee5) (w 0xbac2a3801b0142 0x2d42c288588033 0x5cc0d38353049e 0x662a185390032))) (q (q (w 0x72c1c484651565 0x69c4178875013e 0x201c1a485950356 0x14e42a1801910a6) (w 0x7c00d800f0a8e 0x1bfc04a814d012a 0x13ac430400f8dba 0x19440f38b608033)) (q (w 0x7e04f80c71866 0x12d2013c2c50179 0x8a407480e3007e 0x6fc15d8d610462) (w 0x2fcc6458ba50eee 0xda42cc88331936 0xfe2ae8a5b0c1e 0xfc04ac4eb107d)))))) (q (q (q (q (q (w 0xfe1ac85950506 0x6ec00c85050149 0xfc2ca855d1916 0x20ec5bf88b0807f) (w 0x7c42c40a1858a 0x11dc40b82c50142 0x165c2cc8a5b0a2a 0xfc2ca88b7078e)) (q (w 0xd5c1ac854d0aba 0x84443c401f86a6 0x1fd452d8816807f 0x15c45aa80d50b2a) (w 0x15342ae86dd003e 0x1fd200fc35306ae 0xbe43b980a181aa 0xd5c1ac817f034e))) (q (q (w 0x28442d40a38b2a 0x1a3463b40a185f2 0x146c6b082f10ffe 0x15742948171018a) (w 0x11dc12f40bd9916 0x27c05e859311a2 0x15740d588190dea 0x1bfc05085050ee6)) (q (w 0x16541ab834906b2 0x4ac5a940a18146 0x6ec30780a08147 0x2162050c55d1916) (w 0x69c2ca8817004e 0x16b405081730356 0x3c00f83530a9a 0x1fd440b40278036)))) (q (q (q (w 0x5cc06a81ab0b2a 0x7c013857116aa 0x153436e835706a6 0x1372007c01b001e) (w 0x7e563801b8d16 0x9e2ae8c8b0375 0x1fca050c63f0b89 0x12f44ea400f801e)) (q (w 0x2f632e8aeb09ba 0xe8401fc03f0b29 0x31e23d85bc818b 0x15740a6c7350331) (w 0x5b61ac809482d7 0x211a0b7c21107a9 0x1fac2a5417386b2 0x15dc3f0418f9956))) (q (q (w 0x1fac6558753031e 0x11ec2948592831f 0x197c1ed89aa8377 0x72e5f989708383) (w 0x130426180470ead 0x9c06288d083ff 0x9e1a988b7122e 0x2342062c4eb0b4d)) (q (w 0x9c1828ac70036 0x3c2a6814d09d6 0x162c007816b0b16 0x1244617400f818a) (w 0x3c2b889b68037 0x21d2007c3530052 0x6cc013c853034e 0x9f416e40c58662))))) (q (q (q (q (w 0x243420b84431696 0x1bcc3c783751332 0x22220b5c6bf0972 0x259c43a851b10de) (w 0x5ac4ae81cb10a6 0x145464d87eb0662 0x162c1ac80c50b2e 0x1d5a100c2d3001e)) (q (w 0x72c42984510a36 0x1e440b585d11112 0x326c16987e10402 0x166419885970a2a) (w 0x3c2c58359018a 0x3c2c580310bda 0x5ae0b88b4a818b 0x16642cb851b1729))) (q (q (w 0x3160a680c482e3 0x5c40c780e91695 0x57404a817197e6 0x111c32e8a368397) (w 0x164c5f987d5172a 0x8fc04d81548403 0x1f40db80c9048e 0x209448a81bd059a)) (q (w 0x63c074886d13a6 0x5ac2c984770402 0xc040ae81ab0032 0x25416987e11076) (w 0x31400783590396 0x55627588b6818b 0xc401480c5136d 0x2392062c00f0b16)))) (q (q (q (w 0x3c0a681d10366 0x72e1b88722831f 0x3241d382a90b29 0xd1a0e8c2cd00f2) (w 0x1a3c436871d0782 0x1f0c0ff86930d16 0x16645f98ba50f52 0x1f9442442019936)) (q (w 0x2f4100883f049f 0x5743c989df1102 0x1e40cd85948403 0x2f4435419b859a) (w 0x94643088690fca 0x82c6a8819b104d 0x4ac1c28b5303da 0x12e40d381ab04a2))) (q (q (w 0x93a128c7150b16 0x9440b9883f017a 0x3c014820113be 0x5ce062818f06b2) (w 0x2f415c87e5116d 0x63c0b988bf1162 0x3c2c58031018a 0x5ce0108768818b)) (q (w 0x2074430812b1921 0x16520c7c4eb11a2 0x2072100c245040e 0x13ac23e814d03a2) (w 0x5320e8c4771076 0x218445b833102e2 0x162c01881d102ba 0x536275800f0b32))))))))) (q (q (q (q (q (q (q (q (w 0x16520b5c16b136d 0x218440e8079036e 0x5ac2c9847709d6 0x5340d381ab0062) (w 0x5b4007858b0052 0x117400d84c2829b 0x35200dc1470222 0x82405c823f03ae)) (q (w 0x6c08380f90ff6 0x11f440e8079059a 0x13ac46884eb0d7e 0x16642cb85150037) (w 0x2e60a680c5001e 0x41c07c819b1035 0x63c1c2812b13f6 0x277c31c84b90032))) (q (q (w 0xa42c581a70356 0x53405c80c582da 0xb3410040b9801e 0x26da0a6c61500f2) (w 0x3c2c580290062 0x22da0b5c0b9064e 0xd8c43c40318062 0x245c0ff8a6f1312)) (q (w 0x146c0d98921017a 0x245448c88d1107e 0xd6423c84eb043a 0x166464d816b001e) (w 0x165c28a801b0b2e 0x6e0b5800f0b32 0xc9c018c4eb0061 0x2e400d80c50b16)))) (q (q (q (w 0x4541ce401b801e 0x2f639a8c148173 0x1032062c1b3001d 0x2d2a0b5c3d9097e) (w 0x3140cc416d81c6 0x1e7a00dc01b0aba 0x13ac3c341718fa6 0x66e2758b72831f)) (q (w 0x13ac0a68a5b1039 0x63c00d800f0336 0x15740cc41b78036 0x6a062c0c5036e) (w 0x66c00d418f831e 0x6ac0a6881c8037 0x63c00d84eb023e 0x16c2007c0c5001e))) (q (q (w 0x244a00dc5b306fa 0x3e27584e9001e 0x31610586d902c5 0x203a067c0cf0ed1) (w 0x1d343d7411f80d2 0x58e5058376829b 0x24ea0c7c46d0ce5 0x28320cdc91909c6)) (q (w 0x181c2ef41b78992 0x12ba0e8c6330c62 0x7bc4454201944e 0x21621c8084849f) (w 0x946320860b0d05 0x140a12fc2a31609 0x22ea132c6970d46 0xe7a13ec8b90052))))) (q (q (q (q (w 0xa43fe428b8d2e 0x1e5c2fc42a3801e 0xa464442a98b52 0xa44e442b99012) (w 0x162c3f989228577 0x13a42c584df0576 0x191c3208d0a8577 0x2bd41fa84c085ab)) (q (w 0xc7c173867a85af 0xbde05987ca85bb 0x13f43ec8c250985 0x198c14a82b30f4e) (w 0x2bd44c08ac71afe 0xc3a182c6470dca 0x1eac16c83090976 0x1f5c0a589910fb2))) (q (q (w 0x15ac27d8ca10fb6 0x191c21a86e5060a 0x235401488d28297 0xcc630885ca860b) (w 0x98437d833b15fd 0xe1c50083a704e6 0xf9432d8cfa84e7 0xe04155864e866b)) (q (w 0xaca19dc2550422 0x2f1c38383478dce 0x1ba41a343718a56 0x13642388540868f) (w 0x21ec18c86ad111e 0xb9c1654377870e 0x318c03984e68713 0xe761c7820b0486)))) (q (q (q (w 0x249208fc073023d 0x2d21cfc029001e 0x9f205ac5810af6 0x85a1d6c8bb001e) (w 0x85e16980e701de 0x1b4c237847519e9 0x125c25743c18346 0x138c3fd43c781ce)) (q (w 0xf5627587fa8797 0x166a1fac4f50ff5 0x1ff20c4c5930312 0x2794257440d89d6) (w 0x5360a682be881f 0xf8215fc3671811 0x146461343e1981e 0xb843608bfc8847))) (q (q (w 0x180c2fa880c886b 0x10e61da83b90bf6 0x17d42f782a70ce9 0x182428187f8887b) (w 0x1b143fc44438bf6 0x140a223c6090886 0x1032225c61d0d72 0x13d4482860f0002)) (q (w 0x105420d83cb1012 0x106c210861f0842 0x7240fb4463882a 0x13c40dc41c98686) (w 0x32d408880b701c2 0xb4c1938ccf0622 0x10e409a81ed1016 0x99448281970c06)))))) (q (q (q (q (q (w 0xea41dc87f90896 0x1fdc30f83b50766 0x20243fe849308c6 0x10841e583d50572) (w 0x110a09ac41b082a 0xee448281970d92 0xae43fe88090766 0x106c20a84210796)) (q (w 0x187c09a85ad09ea 0xf5423187f705d6 0x4d620d84150842 0x4d42fd8623032d) (w 0x108430f83cb1012 0x118c3fb84150836 0x103209ac3d50ffa 0x4d443e84470006))) (q (q (w 0x202415183b90766 0x187c1fa89050796 0x65e20a841b0842 0x202400083d50ff9) (w 0x108420a841b0796 0x7dc1fa88f483ef 0x7de20a841b0842 0x1b3461484350879)) (q (w 0x23d43fc880d0896 0x17ec307860b0c0a 0x21f40cb87f703ee 0x10841dc861f026a) (w 0x105420d83b50766 0x82c3154135876e 0x13120cbc5f90bde 0xacc38241f78d16)))) (q (q (q (w 0x2c2402a8b0a84cb 0x1b9457c405585c2 0xae654882f48547 0x25e217ac1991265) (w 0x2a321d4c0290a46 0x11a406043b783ea 0xb1428f43b98196 0xf563468af8858b)) (q (w 0xfd656582e704c1 0x151429d83b90019 0x16cc173825c8773 0x191c385440d8416) (w 0x10d62958c868843 0xcc635c85a90661 0x2ba21cc3530ae5 0x2b4439442ad855a))) (q (q (w 0x111e28e852e8887 0x232427684e504f9 0xcec572864e84fb 0x4dc43e444b899e) (w 0xb641274463827a 0x119655288be85b3 0x153a233c6b918e9 0x1b6c26a42c5858a)) (q (w 0x11d4156413b8276 0x22ec00088b8855b 0x30c2234c4df09d2 0x1b4c223447397be) (w 0xc5426a44478e6a 0x138c1d644758d66 0x9f637f827d118e 0xc7a241c4e31175))))) (q (q (q (q (w 0x4de36d82e9026e 0x2c9402b82dd0489 0xb7636c85a9197e 0x121657a86790b25) (w 0x19d224ec6f90e4d 0x11cc16a449f8556 0x38c383870b0d12 0xc9c16986031696)) (q (w 0x4bc09287fc896f 0xfc42358c1e8977 0x1b641f48d5488d7 0x78413f85c6897b) (w 0x2154155832283c3 0xe4213fc6d90422 0x1ad206ec33901ba 0x16a436c80dd067e))) (q (q (w 0x98206ec6c505c2 0x1b142d4821103c2 0x1b140f0433981ba 0x784113826083c3) (w 0x1b6406e83390be2 0x88206ec2e10b52 0x1b140f285a1051e 0x10f410a841a8673)) (q (w 0x1b6419c84090bea 0xce606e82e10b52 0x78432c834d04c1 0x7942e585c7079e) (w 0x17bc42a8215076a 0x1b142d486d90be2 0x19b41ae433f81ba 0xf4a19cc33f0672)))) (q (q (q (w 0x171c0f28bff097a 0x129420b86590a06 0x16a436c86fb0d6a 0xce406e86c505c2) (w 0xd762d481e08673 0x1b6410a8ae31201 0x10f21c8c2e10b52 0x1b641c883b50836)) (q (w 0xd7419c80dd0b52 0x16841f843398e2e 0x9fc4808057076a 0x16a419c82110cde) (w 0xce619f80dd05c2 0xcfe2e58a8f0765 0x17bc10a83b503ca 0x37436285a90be2))) (q (q (w 0x4d21c8c6d90672 0xcfe362833f03ca 0xc8c57281e103bd 0x854480805704fe) (w 0x37417085a9067e 0x7861c886d90672 0x9fe36c83ef1aa9 0xf3c2e3834d0cb1)) (q (w 0x1b142d483b317fe 0x172c0f283ca8647 0x8441ae82610646 0x37436286d90bea) (w 0xc8e2d481e104fe 0x128435a870d0cb1 0x172c2e383cf001a 0x1b641ae83b503ca))))))) (q (q (q (q (q (q (w 0x9fc06e86c505c2 0x78419183eb0b52 0x1c5c22c840881bb 0x1b6406e85e905c2) (w 0x78611382a881bb 0xaa637e841d0ce9 0xd14283834f03c1 0x37606e82e10db2)) (q (w 0x78644e8029113d 0x248c45d8aa11085 0x243c550883e8647 0x85402b885c8673) (w 0xcfe2d3891c80af 0xd36497859f118d 0x22ea1aec469118d 0xe4645c88c70002))) (q (q (w 0xece4978029127d 0x91414ec2e70539 0xe7403f88b30632 0x6021dac20b0c36) (w 0x161a0b8c3e302e2 0xc421e5c413082e 0x2bd20c0c30f0302 0x16ba1e9c981052a)) (q (w 0x1adc1b944098c06 0x106e39a878c86e7 0x281a042c26d0109 0x95c045426d8706) (w 0xd76279835c8117 0xf0222cc3250fd9 0x1240b843c18b0a 0x1b6362806c82e3)))) (q (q (q (w 0x6d20cbc6d9032d 0x57410b41b5864a 0x58e5eb8162842f 0x32c061829f015d) (w 0x25942ff895a815f 0x35433d81d28187 0x31610580c506fa 0x102a0e9c4f116e5)) (q (w 0xc9c468820b05ba 0x17ec3c385a9116e 0x1e1a14fc1d30466 0x19ec2838241040e) (w 0x17ec14f81db068a 0x12e427881d30466 0x183c45641d38002 0xa7e30189648467))) (q (q (w 0x1c6216ec60310d5 0x2f14190437d8862 0x2bd2190c4ad095e 0xa6c2f844698ba6) (w 0xa6e36886a90df6 0x15e65f80570815 0x2d1c48f44a18b52 0x8e445b82df107e)) (q (w 0x2dcc3c380290926 0x427886dd067e 0x110421d8cb685bf 0x2a1411c42df85be) (w 0x1b7419f8d23116e 0x10ee298878716e6 0x154c2bc8c5b10c1 0x12e425088d105be))))) (q (q (q (q (w 0x2dcc36e833f0bf6 0xb7e00084f10f0e 0x15e2d484b900ad 0x144c0be869d051d) (w 0x75c30f815f0a6e 0x32c41c9866b0bee 0x13044c283d90222 0x16a4253843b107e)) (q (w 0x21842bc82df123e 0x1e1c02b88d118b6 0x17ec0e9833f16e6 0x13c401486dd0926) (w 0x14c50a40578002 0x22da029c3f10022 0xa3e51e817d8696 0x14c33585f103da))) (q (q (w 0x218429983630736 0xf6465181110236 0x128446886d10b52 0x74c48f843b107e) (w 0xb7c02b85530926 0x17ec19f8b730f0e 0x13c436e84b90052 0x3409a40538002)) (q (w 0x57e0af815b001b 0x57c0cf8363051d 0x5f6169817c82bf 0x46c430811102bd) (w 0x81c335817d0622 0x17d465881ed041a 0x20fc25088d100a6 0xb7c02b85530876)))) (q (q (q (w 0x1e1c2d486d1123e 0xa425c833f16e6 0x42fd84930dba 0x1db2029c4f103a6) (w 0x1e043eb8d6502a2 0x1a541b387dd0fb2 0x32d40be8d5b061a 0x16b424981ed040e)) (q (w 0x233441f86e50ba2 0x12e420588d11306 0x16a42fd86dd067e 0xa448f878716e6) (w 0x64434a40578002 0x76c14441519ab6 0x22dc12a86c50472 0x159c0a882d302fa))) (q (q (w 0x2334468805705ae 0xcfc2fd84b90816 0x17445b985a90b5a 0x1b7421d883f0f0e) (w 0x247c39986e51a7e 0x15e24980010052 0x1b1411c81db056d 0x4e41ca415f8b52)) (q (w 0x54416882d311a2 0x21840af88b702ba 0x83416b856f0ace 0x34fc39980570012) (w 0x24842d685d10dca 0xcfc5b98787123e 0x124c36e8029094e 0x14c02bc0010bf6)))))) (q (q (q (q (q (w 0x28ca029c1d309e2 0x99209cc9a504d6 0x35418d415f8dca 0x6465ec822882fb) (w 0x74e30983c90b95 0x24a211cc5711a45 0x18f2132c029001e 0x114c57a428988ae)) (q (w 0xc9c09c428f88aa 0x6a42af85988273 0x15fc26542b788fa 0x5ae0b584c485af) (w 0x2c2a16fc4490195 0x4bc1398b350432 0x9ce1f8843c8433 0x76c1a2867b0481))) (q (q (w 0x8ac2258d2e8483 0x242433d85b308da 0x86c35882e7131e 0x14c4ba421b8416) (w 0x9a4206422b89e6 0x2d2c19989848697 0x9bc464834b11c6 0x253c4bc855d0bf6)) (q (w 0x1fc14f8b750456 0x25d40008233123e 0x232427782468667 0x38407a81010446) (w 0x8ac4a7849314fa 0x3844ba80010bf6 0x7b465a422391c6 0x6f400e8243016e)))) (q (q (q (w 0x247c30489d300fe 0x42fd8493120e 0x2de1698975064e 0x88c05b80971191) (w 0xda04bc0e111c6 0x73c6318cc104e2 0xa7a01bc3011006 0xdc01980b7873a)) (q (w 0xba443d40338bf6 0x25c01981cf824a 0xce19989750002 0x30a04bc5fb016d) (w 0x7540eb8037071e 0xa7a01bc5fb012e 0xde2fd80370ef6 0x4341d8836110e5))) (q (q (w 0xcc115894f123e 0x4199803711c6 0x25d40008b7512ea 0x129c25c80330372) (w 0x25d400082330456 0x241e14033886e 0x16a421e8c290826 0x25e1c28a54806f)) (q (w 0x28ca05bc4eb123d 0x138c4a040c3864e 0x88e05b89310066 0x339a115c6991841) (w 0x88c48f42338d3a 0x2b3c1c482188447 0x119c3708377074e 0xe1c36a86b908be))))) (q (q (q (q (w 0x8dc10c42718e6e 0xe1c36a86e1074e 0x86643d8b0b0e6e 0x104465087790339) (w 0x8de3498495092e 0x166a00dc20b0035 0x1a120d4c47d0352 0x22da06fc59301be)) (q (w 0x138c1c8429f89c6 0x22dc4db84a70667 0x22da1a5c04b0c16 0x2e2213ec8c904fa) (w 0xd7445e43778f52 0xe2614f88ba86bb 0x26da14fc29f0721 0x177a1c7c8bd0a46))) (q (q (w 0x2e520f8c66103e2 0x11921c9c6410846 0x75448143958dca 0xec610a887c8737) (w 0x8742ce804b0665 0x55445b804b118e 0x157457e88788667 0x196c695839487e3)) (q (w 0xc6429183630e3e 0x22ec26d81331172 0x224c10586e507e2 0xd7413e88cb0666) (w 0x2de4039801a84fb 0xccc449827d0bf6 0xd761da88b684fb 0x9f6199889304fa)))) (q (q (q (w 0x1dec30a81d70739 0xb1c11f41d78c2a 0x1cc5bc43338416 0x2de2199c35d0666) (w 0xcce1ae833303aa 0xf3433684d30e61 0x1ab435882e704c2 0x1b6419981df04ba)) (q (w 0x9761ae820b04fa 0x186c3bd839b16f1 0x82c13e835d04ba 0x98437d8a4484bb) (w 0x167427583908667 0x22dc12e804b118e 0x13542f5873086bb 0xe5432980b4872b))) (q (q (w 0x2134356869f03c6 0x1b6443d8d1b10ba 0xd2c45f85a904fa 0xd74099825d1126) (w 0x217417483b0816b 0x2d4231827d10f6 0x2d613e838706ba 0x149c2c9842d0e05)) (q (w 0x26dc3c2800084bb 0xe2402588c7016a 0x9f61628ace816b 0x1a3c1888c230bc1) (w 0xa7a1a5c6930922 0x55402588c70b3a 0x11e42ad859282ab 0xeb41c788c8853f)))))))) (q (q (q (q (q (q (w 0xd7602588c70972 0x13ac0a38a9b1171 0xe260aa807f06ba 0x12bc5b880e10219) (w 0x55445c83910926 0x12c46384b9075a 0xe2419784eb06ba 0x22f42af88590097)) (q (w 0x12c45b4155916e 0x13ac62d88b88097 0x216445b80b51162 0x22dc24181550096) (w 0x4b41c683c08097 0x12e5a0804a816b 0x5320aac41d0939 0x536340868504ce))) (q (q (w 0x2db2133c46f16f5 0x2d2a197c86519d6 0x2ca4283435d81da 0x18b423b807b0713) (w 0x69c41084f710ca 0x1b742cb85930356 0x24d44218525094e 0x2a7c2e48936871f)) (q (w 0x88c0608093005e 0xd4c1d28439013e 0x14943168507069e 0x210c1fd848707fe) (w 0x1ec31683510712 0x13ac27889351246 0x24e0f78190805f 0x12a0c8c5070095)))) (q (q (q (w 0xd4c0254345868a 0xe26292893086a7 0x82c64e81d704d1 0x3460688ac683af) (w 0x4d2134c2db05b1 0xcc49842d98246 0x15ec0aa42db9282 0x260412e8ca082ab)) (q (w 0x1c621c8c6e50272 0x10c401285b70076 0x29b42598135092e 0x3d407f89d302ce) (w 0x7ea1cdc52301c2 0xc9c4ca8311051a 0xc1c16c41fb85a6 0x1fc137439d8372))) (q (q (w 0x3c6078824084df 0x190a1d6c2e90269 0x3162fd85a3018a 0x4d21d8c4090001) (w 0x15942424125824a 0xa5a1dac523149e 0xd4402543c18936 0x148c295884086a3)) (q (w 0x996132893887e3 0x19d21cfc39f1269 0x139418243fb8e6e 0x1cdc233440989da) (w 0x18442d483348817 0x1024471840b11ca 0x139446a43358902 0xf40324335866a))))) (q (q (q (q (w 0x102632c89c680cb 0x75a205cc510895 0xf0a0ebc6110436 0x1394252800b09ea) (w 0x102412b82a90d6a 0x89c1fd8413083a 0x13b439b80dd0d9a 0x1cec2d483e503ae)) (q (w 0x86e35c861108ce 0x79c209800904e5 0x1d2c198850304f6 0x18442d486b90d9a) (w 0x17d418a814684e7 0xac204825515ca 0x1ae436683cf006a 0x18442d483e501ba))) (q (q (w 0x75c23387370e76 0x104c19d86748057 0x9cc01583c311f2 0x13b439b80dd09ea) (w 0x1cec2d483e503ae 0x86c35c861108ce 0x10f423884748057 0x86c015840b0bea)) (q (w 0xf94233873703ae 0xcd430885a90d9a 0x4d417489f68057 0xac4d8403591f2) (w 0x22cc267803c8057 0x186434d869f1212 0x24242678064807b 0x1c9418d80658d62)))) (q (q (q (w 0x2eec10586cd080e 0x19418c40dd8c32 0x186410586cd0636 0x6e0a1801a80cb) (w 0x2b9448486b11166 0x19430c80dd0556 0x6a01ec4f5007a 0x82c01e864f0c32)) (q (w 0x210a00dc4050c32 0x141a01ec8410052 0x9f2032c2e119c6 0x2efc16d40dd8e6e) (w 0x24444d684a70052 0x75e3f38915038a 0x75a10dc2150269 0x122427a84e50056))) (q (q (w 0x194025401b8036 0x249200dc4050036 0x6c4d8402b89da 0x19608881808037) (w 0x75e0148cfd0065 0x2f72139c5550fd1 0x2944025427d8c82 0x20fc249861914ba)) (q (w 0x26bc39b84f5035e 0x1407942a98dba 0x3ce1a18cb2800b 0x118400a867d15d1) (w 0x2abc3728aa50e06 0x564d685230552 0xb6c00a86dd1409 0x26c44d684a706e6)))))) (q (q (q (q (q (w 0xc340228216802b 0x5210bc2d3061e 0x9a4189401589ca 0x9a618088cd061e) (w 0x129c16d80291409 0xaa627286dd135a 0x2a52189c5e30b7d 0x11b41e58861093e)) (q (w 0x2abc01b83c31306 0x119c17d87370012 0x1ae42d4861118e6 0x5400d83010d9a) (w 0x26c437f84e50b16 0x6e29180be802b 0x281429180150bc9 0x1b7427a84ed135a))) (q (q (w 0x3200ac2a91362 0x632006c0130022 0x4618782690c8e 0x1c2a009c6630565) (w 0xf5453882f10956 0x124c65740378c82 0x148c275889c84d3 0xa455480328553)) (q (w 0xc560958c6885f7 0x1f6a18dc52518d5 0x333c3a48d0b0c92 0x1a2c37380e301d2) (w 0x33243838b4b0e16 0x1c62198c29f05a6 0x18fc213818d199e 0x16a436285c50a06)))) (q (q (q (w 0x168c07280eb0c12 0x12c1dd81d70762 0xcc2fd8239095a 0x227c0f080010926) (w 0x129c24488ab0152 0x138c44d40eb8a4a 0x2272075c0eb031b 0x3ae07582398a9a)) (q (w 0x166c0c481871329 0xd8411c41878b26 0x228c0858886866b 0x145416a8af90096) (w 0x2a444b8c9f0e0e 0x1e741ed81808217 0xde43db87bb0f66 0x1a2c248825d0216))) (q (q (w 0x130c44e8049051a 0x9cc2638bcd0aee 0xcd44538897130a 0x22b40c6889f0fd6) (w 0x2a4075883506b2 0xebc2ff84e08217 0x164c0118a4108a2 0x413481d714a6)) (q (w 0x474275889d0a46 0x6063f588a7112e 0x6042bb810b061d 0x22ac0548359115a) (w 0x20d40c6889f0912 0x26541a8410b81d6 0x60641a84891156 0x34fc38185b50641))))) (q (q (q (q (w 0x300c34142d58926 0x1ecc3d185270c9a 0xde42ea85db0f6e 0x7dc188828d02e2) (w 0x15540c0868d0dd2 0xd64456810b0ab6 0xcd444b80a9114e 0x3ac41a818d113e)) (q (w 0x6062ec830882e3 0xd6445682a90e0d 0x5c60b880eb106a 0x147a0fbc2a91159) (w 0x2e466487a70506 0x8c286868d0dd2 0x413481d705aa 0x5c4275889d0a46))) (q (q (w 0x225c085855b0aaa 0x2a41ac88ad114e 0x63444f84891156 0x3ae44d80eb106a) (w 0x42e44f800f03c1 0x5c624488ab174e 0x42c26b831b1139 0x226c0fb84891156)) (q (w 0x215c2c286ec8217 0x7de2a98597034e 0x22743858a8f14d1 0x348c17482770fee) (w 0x1d841fa82150bce 0xfdc025887b10ba 0x215c069812b143e 0x92445680a9034e)))) (q (q (q (w 0x9de36a83870e62 0x12c2758d231139 0x157c42b889b01a6 0x22b405482770b2e) (w 0x1b8c38342778492 0x9de12488ad04ee 0x1a2c07487090985 0x21ec168870705e2)) (q (w 0x2d7c09588ad0096 0x165c2c481a702e2 0x2a413b855303ee 0x227c08588950b16) (w 0xba461f40a9831a 0x42e43d81470802 0x44409585511309 0x75c19f80e10216))) (w 0x22ac44f88950002 0x63405488350912 0xa98472 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,761165517469425716),(2,400217923933899419159358254057230923112452),(3,1805979735667294212),(6,14631420108),(7,139102516093015),(8,2535563671552368803245114481885188),(9,314474553006017673191443873838),(10,2040039),(12,14295482398),(13,572025878931578965),(14,4464503924088960884743),(15,6752080345311889571927),(19,9371657643955940237345),(20,16979255381),(21,136904230830164),(23,7896111786589263372374),(24,123159597883444),(25,138546787311701),(26,9408726791184349970564),(27,4612154448319676350517),(30,1139528367697264668),(31,76473081342171892150968407),(32,76775866388575340004229286),(33,623991905946860888497117528197),(37,1474612),(39,9408965504507206557855),(41,123703179010133),(42,140200014946439),(43,9371846775896218968120),(44,631424986976067851716553597078),(49,140754602598569),(50,727954383812882076747837014022),(54,77078171616918101954822264),(56,7674750854955835465861),(66,1207024624592855044),(67,25691666153878105062809606),(69,95117487751301),(73,31434137593042084462665764),(74,14295466012),(75,136901480038559),(76,1116980128896811128),(78,1040442027324833961),(80,9003056068993060733037),(81,12282282143),(82,14295679030),(84,1148510270466211880),(85,927845989125062799),(86,110512193667112),(87,62871743390167550533894278),(89,232759024621528827622867386372),(90,140202162643103),(91,16913178748),(92,14647106643980540108804),(93,74962477438447873818656888),(94,1148557009174118559),(95,69827377799260),(97,66524144902180),(98,1026921332502110313),(99,53331481591837),(103,3099179117818564100100),(104,572014334193680454),(105,999899734738272415),(106,12819292332),(107,572024230133956655),(108,136352931709024),(109,981886983952621719),(110,9408961009151299092637),(111,5172633493306766785719396249239600),(117,756674013140803624),(120,1044961019913740457),(121,2535603290470952680485948456714286),(125,959367336615452819),(126,9371909846632638414880),(134,9298190447976543060101),(143,1008899235062554720),(146,100615448477828),(154,9798992004),(155,118209782268051),(156,4686036011199792324653),(157,8191322758108935544991),(164,59243416400319521383055493),(165,21104030004188964729351315429941248055),(166,272378849014286535341637959696),(167,1040432130780553366),(168,2474706541639984282934696663859250),(169,9445881505701604614294),(170,9445881518899636953303),(171,135252212621481),(174,67),(175,38388006864149755531313198),(176,1824030971037630470),(177,314468205776462247725266927647),(179,563003285440184340),(180,1135030266232471708),(181,334876401347877406664766002575905323892758),(182,544965795038601235),(183,9408884439712303341743),(185,3099219652963989602310),(186,5192928275054083547759193950183465),(190,1107986125593870502),(192,37782732261570551944241191),(193,4464494902046164852741),(195,36573585126067982062493727),(196,436899746759041055),(197,9445881510100389503144),(198,14429782056),(199,131407076188334),(200,1425460),(202,74959230527719588487667734),(203,614090199095238393812951285943),(204,17047396478),(205,876630),(206,688320656035441644330211852306),(208,118208171507848),(212,53332488216593),(214,572010484829167638),(215,140754602500253),(216,31434137561511938664620039),(217,17114833065),(218,17614035657403322253988199937570127876),(219,118211661455526),(220,74961665921338910543364244),(221,53332622811165),(224,468430992874070095),(228,563005482517045293),(229,572017632124198943),(230,262460819671553603842240454660),(231,17114259603),(232,544994385696464934),(233,73752998423703006441930885),(235,53332153114644),(239,140200551833772),(240,1139528367697362984),(244,9445881521099197178046),(248,468430992672415785),(252,468430992672481327),(253,164714279949929981244350774278580162674692),(254,10846928735012546469894),(255,262474119405294048980687765580),(256,414377898720796692),(258,792729753027379335),(267,212951378718400715111855800341),(268,1148554810553196722),(269,1040432130444902532),(271,74959230527719588823228445),(272,1031423832416747653),(273,2064508),(274,9445881521099733713007),(275,1108016912255041711),(277,138000857333908),(278,32040297805993102333558828),(281,116010624778388),(282,631424380963487400631592992888),(283,1416241614121194212421805985906661911161045022),(285,68726725287965),(286,68726456885284),(288,1044961019779424422),(292,140204712902839),(293,1459226209363206148),(294,138554371514540),(295,2150098843603716459575852614696964),(296,563010433339228201),(297,1806001728584532012),(300,68727664812117),(302,563017030140936269),(303,17181302951),(304,12483674284),(306,1139537163924217958),(307,126457260597391),(308,563003285574426692),(310,100617059377302),(311,125907571744937),(312,140204444524727),(313,53332421566486),(314,572010485164728352),(316,125355601207437),(318,563007134804705348),(319,8560329705974398378119),(322,53500502207759377060143142),(323,563000534714720292),(324,69827377619015),(325,134702926586022),(327,69827377635407),(329,6161829570946303131689),(331,262474421489161483201370275844),(333,77078282337941882249027756),(334,860288146155643045),(335,53332488675407),(337,8523849829),(342,131402243891334),(343,68726255525917),(345,37782953658532082238308398),(347,53332152672273),(348,563000534513254420),(349,2072801),(351,69826370822199),(353,68914527665189795045982228),(354,140749770563729),(357,12483698833),(359,118209782268063),(363,9408825870374541697174),(364,87421308944516),(365,138552828133500),(366,1035914783834841118),(367,8154397742013869072520),(369,8264857500384752599136),(374,32040223973969267557703684),(378,17046683732),(379,232759024621416237632183123972),(380,711654512695975969),(381,47834460299284),(385,53332488200209),(386,1139528367697477686),(387,92919404068999),(388,563003834994483255),(393,140754602598545),(394,824246153520488581),(395,1040435979809603759),(396,104465886920854),(401,64685353579603614302142514),(406,999920074226901139),(407,76774685463614573492477981),(408,1393961289187992246251251993666124316936568861),(409,631423173033954123608812273836),(411,675614719016886325),(412,7822320292943989481522),(414,119858915401874),(415,136352864993385),(416,9076897086833086128283),(417,8389607469),(418,1531956),(419,4612240021110173220910),(421,4990022472859353824103123864969254),(422,74961223046327964568846386),(424,1286196),(425,2072628),(429,16711991398),(430,544982287847432221),(432,436896998315450399),(436,69825297080351),(440,37782953690057279629803549),(442,17114325164),(443,262470492258846274375257702404),(445,105011816611870),(446,4021840605965778468868),(447,12819202207),(448,1040435979809554582),(452,9298113844446847803421),(455,554661821809623728567144333397),(456,172884214037704913400008563384017880539189),(457,123315045764147695556632642),(458,42374213577181429352227435052864430230),(461,388758209434621058569401196597),(462,614085967227608355171843866756),(463,1139533865389334624),(465,66527366406229),(468,9371513496330056687701),(470,100617327526020),(471,20771337617170997999964174930765987844),(472,1035920281392832597),(473,1139547059529613432),(474,572025878663045151),(475,3800281511003427250198),(476,547233879157993619320214716549),(478,572024227046481959),(479,9408965512752537133215),(480,262474421489161487049996951556),(483,50583239565331),(486,77077544414117043620905126),(489,69827377741871),(491,1026937276696404100),(496,262470492332633250670230126598),(497,1468229558850871302),(499,9335097462319832662180),(504,954848891298914397),(505,1035941177416278150),(506,1107986125325435030),(507,631424986976103888759909769366),(510,110514140266644),(512,110511455912069),(519,68725651447828),(520,15053020595190753755202),(522,112709740839044),(524,468430991934283783),(525,140204712779959),(527,544965795038674966),(528,8389361709),(529,68726725288027),(530,224307217989731),(532,110510986133639),(533,2535563671855448907461402672087084),(535,418872699906048006),(537,68726255525973),(538,563003285573984285),(543,67707446857794294348103816),(545,77380661420849018577420432),(546,6715317451105015078933),(547,140204712845519),(551,74959156740743293649461301),(556,571987392802971689),(557,391847256200241171),(558,109963444936836),(564,38388006931717495716503634),(565,631424986976031819071848169606),(569,31435871780643096209276935),(570,74357129229051205103542439),(575,17614319690372888063741565640496234533),(580,16711483432),(582,123159329702032),(583,70126220757660545743331415),(591,139654017433791),(600,454893802491289620),(602,81073589989720068),(603,2535600813079200218274011338309661),(605,954863736451006548),(606,8560329705973458854023),(624,3763487110841554223108),(639,144297005627654919562082713571980572934148),(640,140749300818077),(642,140749770711199),(654,17114833087),(655,1425565),(656,463904850171043881),(670,1139531116677685405),(671,1076464776828543126),(676,9445872513899338244253),(678,14295564328),(679,140749770719389),(684,436899197338517535),(692,17114833127),(694,1008911332173152286),(702,1116994974048518160),(714,2072750),(720,8560320698774204096645),(725,1026938371174006870),(735,140750240522385),(737,1049447026616762533),(740,1062977070777794724),(743,1148518522240204950),(747,9371972902526926135401),(761,1026943868463816800),(779,1319612968828518444),(790,140749636362385),(791,900818891990278165),(795,3837377684775725842509),(796,17114833079),(797,140748159950993),(801,126459139006569),(805,83018967064646),(810,138554371768492),(819,4612154448320481591313),(825,131407076245678),(829,12483698857),(831,9408965508355497320620),(855,1022438075987951764),(867,574473998380395573308752715798),(879,77380661434359820144066734),(888,1040433780048076967),(903,9408884439714383716527),(904,86321663098964),(907,125906363785349),(908,3689691126247949647876),(918,1153061708313116862),(919,4464575966839121977352),(921,572025877991931983),(927,69825498177553),(930,8191210140077953040531),(931,1769950938648330244),(932,1787965337157812228),(935,1823994134176776196),(936,3318039),(937,1842008532686258180),(938,170161456337575601869779078897910964961286),(940,8486511172590022500448),(941,1008898683628757088),(942,9371981909726180876393),(944,124807321936022),(945,3350797),(946,8486529217774857560160),(948,3099179116718851145732),(949,3252501),(951,1026906485068472348),(955,262470492037476332793191841836),(958,16912310364),(961,3350811),(963,126457259958377),(970,10773389486384832880644),(973,3252519),(976,3350823),(977,1769972931565568044),(979,1783483730447679532),(981,1819512527466643500),(982,1842030525603495980),(986,8191286718314182787217),(991,57179973722149),(992,68726725238869),(994,3252549),(999,3252551),(1000,32439351549972),(1003,14942340130748496445506),(1005,14610298737421724516418),(1007,69822218338743175975985174),(1008,3468379729814993911815),(1009,69822218338756372330168407),(1013,51682885427219),(1015,609136323133165828765366542398),(1016,53332018831392),(1021,109960961769604),(1024,3209985700644520271879),(1030,1035908187637710950),(1031,1008886589873487968),(1044,8389353557),(1062,127005875339414),(1070,140200014823574),(1071,6752183940747769995358),(1078,3726494533608875991045),(1083,140204713033911),(1085,140200014921878),(1089,116011228913830),(1090,99515802632276),(1092,423386198426705951),(1094,544996034964398118),(1096,92362802389045),(1100,4612176960270029594628),(1126,1491011),(1144,73752887527039391577047177),(1149,1031424932129874068),(1150,1116993323036344440),(1154,1116972980930379896),(1165,14462814841979846115358),(1189,563006585048571945),(1213,1049461872507076812),(1215,1035927977974374454),(1216,69827377741886),(1217,572025877991710751),(1218,51682885672982),(1219,68726255427661),(1220,69825297276990),(1221,572025878662799391),(1222,113260906135695),(1225,66498963570875804693971084),(1226,544969643463712790),(1227,3210012722792375951391),(1231,8523849820),(1232,954846142989500446),(1233,549493036112338997),(1234,8523849836),(1238,2039892),(1239,983124),(1240,2039904),(1242,983136),(1244,436896998315434013),(1245,1148505326489878670),(1246,117109263433768),(1247,123158791979092),(1248,15033172052),(1249,1843284),(1250,786516),(1252,786518),(1253,15101247574),(1254,1843286),(1257,544965795038658580),(1258,572017632124526614),(1259,1107986125593690175),(1266,8389361747),(1267,81919253839900),(1270,252231819058339855),(1272,109961162686516),(1274,140754602557599),(1275,1148522370866495638),(1280,1153061707843035311),(1282,983126),(1283,855784546259771542),(1286,116010759012502),(1288,69825901346878),(1289,1040442026653720711),(1292,1044934630963486856),(1297,68727664812061),(1301,73752887527039391577047172),(1305,30790016999460),(1307,69826371084375),(1308,1121496924677243028),(1310,279253966913970214),(1316,31435797804513967284232230),(1317,86321730224261),(1319,69827377856604),(1320,436895898602479645),(1323,68727664713757),(1326,140204444549301),(1329,59847953106111429574983815),(1338,68725986992196),(1339,109960827248721),(1341,436895898602283028),(1343,436900846605959197),(1353,563000534714720276),(1358,9933226007),(1359,8389435484),(1360,382836758209249309),(1361,572010485164269597),(1363,30790016999444),(1367,17047691390),(1371,495453140528291910),(1373,69827377766485),(1374,1121500773102297238),(1375,436900847075696657),(1376,4686035998007800078353),(1379,69827176489054),(1381,1107986125593870486),(1392,69827377668125),(1398,4058752127206894788649),(1402,69827377872990),(1403,74357424264358147099336872),(1408,563007134804508708),(1412,140200014946454),(1413,140200014921894),(1414,1843320),(1417,109960826855465),(1418,572025877991768095),(1419,1035945576267300947),(1420,6443163731),(1427,100615448461398),(1430,124806717800596),(1433,9408911461862038347942),(1437,1121500773102297223),(1438,954842291477291049),(1445,66524144902164),(1451,1116992766971650089),(1452,69827377872958),(1454,1031423831812767891),(1456,77380587570812985120686244),(1458,563003286043746333),(1462,436900846605951005),(1463,9002835366219214913669),(1465,125357748330601),(1472,563016480653590596),(1474,563005482517045289),(1475,792713258406576209),(1477,4612172464368527310884),(1481,69825498669118),(1482,15053020599039849799746),(1483,123314344747336099095494722),(1484,436899193781739549),(1486,1107986125593763990),(1487,563003286044237904),(1488,136354743525417),(1489,1783483730447704105),(1491,140204712845471),(1494,1148557009710989502),(1496,6494033123002691993736),(1500,572016533284118608),(1502,2064491),(1506,8389484636),(1507,8389361723),(1508,9408965508355497582782),(1510,3468379729814993813526),(1517,1117018060303040604),(1524,9298163434072474353694),(1536,3837174991453258162181),(1538,968378385771700374),(1547,572010485164277791),(1548,122408425186410819356295234),(1549,32439351549988),(1550,1004420927826411550),(1556,609136625549358428175966994566),(1561,936845489248256133),(1562,436893149621911583),(1563,1107986125593895081),(1564,15905824860),(1565,5172623582532897679568863211782182),(1571,123706333118504),(1572,563003286043754525),(1577,1148557009711120574),(1578,486445940870610961),(1580,563003286044188752),(1581,423386199433338911),(1586,436900847075713041),(1588,86321730297989),(1602,53332622434321),(1603,436899747228540957),(1612,81917374799922),(1614,1040435979809603750),(1615,8389492795),(1617,47834460635158),(1618,118209647952019),(1622,122602056712224),(1626,391843957598109715),(1628,15089819494550180372486),(1630,999903582089371783),(1633,69827377766429),(1634,74961665921338909268279441),(1635,1116979029250982008),(1636,4612100380382988746797),(1639,3210102794784923336711),(1647,563007134804705316),(1648,631424986976139899957829845014),(1649,127005875388591),(1652,15034130528),(1653,1144031963700273247),(1654,121502545199184),(1657,9261373532570748764310),(1660,572025879065796695),(1661,572025879535558743),(1662,563003285574426644),(1663,423386199231815687),(1664,8818336396986193051784),(1667,2150158272886700134584118252052486),(1668,69827377815646),(1671,262470492037476332790507159556),(1676,77380661434355422500454590),(1677,118211661512887),(1678,572024230133956687),(1680,119687567288493311217205314),(1681,562996686424023069),(1686,572025878663061566),(1688,170161456418732482824153409256714609737772),(1689,544969643463712806),(1696,1108003718115508390),(1698,118210252169382),(1700,59380607868999),(1704,572014334193680422),(1708,3837174995301750185989),(1725,454894352381419561),(1726,252230719546695721),(1727,69825297080375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed202cc58500b1 0x3ac054410b8b0a 0x14c62340a9915e 0x5c605489bc81d7) (w 0x22ac05480eb1141 0x2a60b8889d0912 0x164a075c3130095 0x57a0b8c28f0ac2)) (q (w 0x2d6415f856b06da 0x227a0afca3715ea 0x12a0fbc89d0002 0x2af402541018202) (w 0x9de172804a8473 0xa3e4b6800f1255 0xa62154c603003d 0xbfc025429993da))) (q (q (w 0xb561a7804a857f 0x43a084c1090095 0x3dc025410f85d6 0x416082804a81ef) (w 0x12a172c6bb0095 0x76402542ff8d8a 0xb86170804a83b3 0x12a0edc1db0095)) (q (w 0xbac0f341e583ca 0x7ae17581ea83cf 0x12a17ec2fd0095 0x28e402543139432) (w 0xc86584804a8637 0x12a110c2210095 0x2cb402543358b7e 0xd3e5ae804a8677)))) (q (q (q (w 0x12a1b9c8f10095 0x18b402543c3980a 0xf3e59d804a8797 0x12a19ec33d0095) (w 0x221402543d5994a 0xfee47d804a87cb 0x12a202ca5d0095 0x34c02544078e2e)) (q (w 0x62e0c5804a81a7 0x12a0abc1570095 0xd7c025406380c6 0x1b6036804a86bf) (w 0x12a204c2eb0c5d 0x28ac025440b8b42 0x15602a804a881b 0xc8a1a6c2eb0699))) (q (q (w 0x90402542eb85d6 0x8ae115804a8483 0x12a119c2330095 0xe3c025432396de) (w 0x3c6078804a871f 0x12a017c02f0095 0x9bc02540c5818a 0x24bc00a89288097)) (q (w 0xbfc0de82ee84df 0x2a82216c5c50b92 0x16a40e9443185a6 0x58c31b847e83a7) (w 0x1c8434489890c12 0x10de39186650cc6 0x3ca05fc0bf126d 0x190468e87c101ae))))) (q (q (q (q (w 0x103a06bc9870dca 0x182406b44398a62 0xc24254870681af 0x1d4c12784250dd2) (w 0x39c6be8d7b03e6 0x28f42908b4b01de 0xa141d3430985a6 0xd941b587aa850b)) (q (w 0x1c3a787750242 0x48607f8148800f 0xcc20a4c9cd1269 0x233429587070c6a) (w 0x24e2180c3270602 0x172a198c26f0052 0x15746a8433b8676 0x191c30b87948877))) (q (q (w 0x1b1c263443d8c82 0xfc455f4441979a 0x2f1c01281cc8893 0x7363208b8b04fa) (w 0xca13ec32b050d 0x1a9c15f40338052 0x11cc003444b8d2e 0x1a4c24b8311061a)) (q (w 0x25dc551884e861b 0x2ec2228c06d06a2 0x95e12b882b0afa 0x45e0f981170621) (w 0xd0426a812d01b5 0x3fc07a841481b7 0xd06291814883e7 0x244220acb270641)))) (q (q (q (w 0x122c057445389d6 0x2244c9841d082e 0x2c00480ff062a 0x2be2038b268013) (w 0x372186c68f0619 0x114c49140dd8d9e 0xc9c16982ea862b 0x6441aa8453140a)) (q (w 0xc521c5c3750716 0x147c5a5884301da 0x28f220bca050322 0xa561938291052a) (w 0x16aa20ec0e1081d 0xd44018804b07e2 0x1ba40fd4455926a 0x96407380ef1992))) (q (q (w 0x51c49181110682 0xc9c5a580e109d6 0x1fc49c845505a6 0x2814477893b013a) (w 0x1b7427b41fb926a 0x25040fd891088ab 0x96c16083a70e72 0xe2c0d9841704aa)) (q (w 0x19b428f41fb9286 0x1eec0c48378882f 0x1ba41a3825308f2 0x96438583090506) (w 0x273417589350a3e 0x23bc49d84a70682 0x227c19482d31afa 0x1a12184ca0503f6)))))) (q (q (q (q (q (w 0xd1e30782b5052a 0xa12184c3090629 0x7d420f82858222 0x15a45a5893901c2) (w 0x183c18489410e6a 0x227c19489430716 0x110a184ca0503f6 0x2cca22bc22b0896)) (q (w 0x7d448889390c26 0x6f411e8229126e 0x97c15882a108ae 0xca41c583a701d6) (w 0x644502889f0c1e 0x672075c3531282 0xe3c072856306f2 0x1d443dd84531246))) (q (q (w 0xdc434687ab04a6 0x1c2c3838421178e 0x3ac39c89350a56 0xd4c14188431282) (w 0x23bc49d819106a2 0x227c4a183090652 0x3960708a0503f6 0x1c1c3458a7b0629)) (q (w 0x250439c89350a56 0xd441a980eb1086 0xd4c12c894081d7 0x273449a8a7b0d16) (w 0x40408488431246 0x250c18480e501d6 0x2a8c4a140e583f6 0x24d44918525082a)))) (q (q (q (w 0x392075c453139a 0x69c07588d5182e 0x149427b802f10ca 0x331408081051086) (w 0x273449a89230dba 0x13da075ca0508a6 0x248c36e832f005e 0x1c5450289cd126a)) (q (w 0x235407283511086 0xbe22980eb015e 0x24d442185250605 0x114c4e6892306a2) (w 0x392017c02f1042 0xe2057c8d50e2a 0xe60f185cd0502 0x1302075c52b1525))) (q (q (w 0x156c32f83db156e 0x157432e89d483f7 0x94e2b28368847b 0x7862a684e303c1) (w 0x148c52786770e39 0x227c0fb80531142 0x78445686e509c6 0x227400a88ab0152)) (q (w 0x4c40a341e18a9a 0x1144ca41f780ce 0x63444f4045947a 0x15740f083b0831b) (w 0x122405488ab031a 0x2b444d854d113a 0xd944cb40a99136 0xdb41de8a3c815b))))) (q (q (q (q (w 0xd143788240831b 0xe2442841e18c2a 0xc0c40f424187e2 0x207c014882084bf) (w 0x18e407288d48503 0xd4442142b18e2a 0x250454f83098a56 0x39446a81490c72)) (q (w 0x250c01789370e2a 0xc5401780be862b 0xd4c4a0402f8612 0x2a2017c149005e) (w 0x2b8442240bf848e 0xc2627189128293 0xfc418ac99f1241 0xd44120432f86a2))) (q (q (w 0x1c2c011824a8713 0x243c54f840f14ea 0x2f1c5d184db0f8a 0xd4448c883f0a56) (w 0x272401784e30152 0x71c20789268497 0x1ba4135824f1ab2 0x2ef41f887070e16)) (q (w 0x136c15f835105fe 0x57406680f704ee 0x3360de83290dfe 0x1c1c38586e90879) (w 0xd4426d8bbd07e2 0x4d20e3c6ff002e 0x7bc0e380cd819a 0x1741948231045e)))) (q (q (q (w 0x51411941c78152 0x245c2a986d709aa 0xbe402681310b2e 0x71c26d806707e2) (w 0x6f41a8872f09c6 0x17405483290462 0x160c02783f6838f 0x64426d837f065e)) (q (w 0x414225822b05aa 0x160c18a404f825a 0x4b4225823309aa 0x136c02683f1028a) (w 0x13602783510102 0x13c02680670199 0x8bc0de84e3038e 0x2724017824b0462))) (q (q (w 0x183c054832900ba 0xb5406a404d8152 0x138c46881330786 0x249a026c02f009a) (w 0x13e40f8b3d0cce 0x243a02ec4e3005d 0x4241f8805d083a 0x8da040c9c90202)) (q (w 0x3360ae83b502e2 0x40408483f10839 0x5c626d890e828b 0xe9406482ad0e61) (w 0x79419a84770456 0x4448a881d0312 0x24841ba8a9f0352 0x218400b82d51576))))))) (q (q (q (q (q (q (w 0x49c09884cd0ff6 0x51c088812d09a2 0x148c05483290efa 0x2342008c6ff02e2) (w 0x4600881470266 0x420b8c133028d 0xbc026805d0102 0x149441f40119392)) (q (w 0x1762a98cec809b 0x44040c3530445 0xe9468087308023 0xdd411584cd0322) (w 0x4d416a81d900e6 0x18c36981270262 0x19b433883f28263 0x71e369873109aa))) (q (q (w 0x154c2c182f90b2d 0x59405a800c8463 0x113411881c70a22 0x6441d080910caa) (w 0x162c24682d5068a 0x138c09a83d50946 0x1e409a834f07ae 0x4c40a3806900e6)) (q (w 0x88c1a883f102d2 0xc427180630366 0xe9410240b58b16 0x3dc09a819105fa) (w 0xbc03180b5020a 0x243a05ac9c90022 0x138c1af804d809a 0xc542c580310712)))) (q (q (q (w 0x2d427183530446 0x464e4802f0022 0x2d627184e51239 0xca008c02f0022) (w 0x75c008402f84d2 0x596181882a8263 0x6ce1a987410669 0xd440088ac1109d)) (q (w 0x71e4bb835312ea 0xdfc0e381b31055 0x10a20d9c58b05aa 0x90454f41298252) (w 0x21a20e3c925124e 0x1dbc1208c87153e 0x8c60e380010be6 0x213c4388523190d))) (q (q (w 0x2702119c033129a 0x92e30782378002 0x9a6492855f10c5 0x254446b898310cd) (w 0x13c4487426b8022 0x9dc029891c84ef 0x13c4274801109e6 0x4425c84f704ef)) (q (w 0x29dc62c42ad894e 0x219c62d88d6857f 0x11340068585057e 0x1be42e085530122) (w 0x189c39681e50b86 0xa8422b8443091a 0x129c0b483450596 0x1b2c00a835106a6))))) (q (q (q (q (w 0xb541ba8191080a 0xd4c1118011074e 0xb54156837504ee 0xab420285fb0006) (w 0x190c00040918022 0x27433d89f50466 0xb541a880110096 0x7a204ec4f5068a)) (q (w 0x258c4fa866d0536 0x17ec30786050466 0xdd40c883510022 0xf2c0b2416985aa) (w 0x2534427823307e2 0x27405481690002 0xd4c11184a706a2 0x9dc048801109ea))) (q (q (w 0xb541ba83a68123 0x21140d28822813b 0xdc20b4c2f910ce 0x696295870b053e) (w 0x440ae89c5012a 0xa0c1a9822306a2 0x207a0f4c0910322 0x7a449288410892)) (q (w 0xb2c150872d0aa6 0x2440c88375013a 0x88c1a282d506a2 0xc0a048c27706a6) (w 0x2761a982230a56 0x14ac04e899f105d 0x269204ec3530446 0x2bd41b38b9f0026)))) (q (q (q (w 0x20e42ae8d2d08fa 0x57404e88531022 0xd4c11183510022 0x1c1a009c1910506) (w 0xca44d286410296 0xc427680a9129a 0x252446b89250dca 0x440ae801312a2)) (q (w 0x2009c3530446 0x5244a8409d8c1e 0x9dc048801306a2 0x20ba0a4c3530446) (w 0x148c55d88530606 0x88c1a880130292 0x4e048827706a6 0x267c4298c8710e9))) (q (q (w 0x214c0138c488293 0xd4c11183511302 0xf2c675833506c6 0xf2c13580110972) (w 0x9dc1a982230026 0x6cc4a640138122 0x88c38a826a8123 0x33a20a5c27706a6)) (q (w 0x7844a341b384ee 0x8c400086030eb6 0x1cdc4a681b3124a 0xd44008814b12a2) (w 0x9dc1a9822305aa 0x81409f414b8026 0x6e411881db069e 0xd4400884b90062)))))) (q (q (q (q (q (w 0xe9413b83530446 0x4fe00981910e6e 0x2740d280951081 0xd4409f80a902ba) (w 0x440a583530446 0x213a09fc1910506 0x1cdc09f8871086a 0xd4c11183510022)) (q (w 0x1d0209fc14b0026 0x4fc009827709da 0xfc40a441b386a6 0xd4c11183510366) (w 0x4fe008814b027e 0x9dc1a986dd0e81 0xfc20a4c7150026 0xd4c111899f09da))) (q (q (w 0x4fc0a4809106a2 0x91a0a4c2770e2a 0x50c09a814b83b2 0x1cdc55741238246) (w 0x17ec00181c68367 0xe7427b8123021a 0xe941a9822306a2 0x4fc0dc83070026)) (q (w 0x9dc00884b90062 0x10b2018c0130366 0x16a434683bb1872 0xca43ae8259095a) (w 0x2a447280910bae 0x441a982230926 0xfe40a3410d8bf6 0x16a4614840b0132)))) (q (q (q (w 0x18145d089630da2 0x43419f81290c1e 0x2a409f82770bf6 0x1c2a018c1490062) (w 0x28627b83fd0142 0x7942e3824d0675 0xbfc11180a10132 0x26466281648143)) (q (w 0x12e405086b10442 0xd4c21982228143 0x13dc243897a821b 0xefc0b2809f1866) (w 0x2640f2844b0456 0x100c27b41238972 0x25640508123028e 0x2444278191021a))) (q (q (w 0x9dc16a80310002 0x12e409f8013074a 0xd4c11183f10022 0xa0c0d2403186a2) (w 0x43642080a18322 0xd44008815d0062 0x88a018c3530446 0x57400883530142)) (q (w 0xc60188351012a 0x214a091c4eb1239 0x52401887370142 0x88c1a8801102ba) (w 0xaa018c01306a6 0x1cdc4a886e514ae 0x211400983530446 0xae13b83510062))))) (q (q (q (q (w 0x28601884a71389 0x2c3ad811f0295 0x6e2005c5fb074a 0x2c3ad830705c6) (w 0x253405089250002 0x4c09f80310056 0x2e00884b904ee 0x17ec3ac80f10ec9)) (q (w 0x15bc68440138002 0x25c4a888670057 0x4c4a682e50432 0x24940c88ce3128e) (w 0xb841a982230022 0x19044ae40138016 0x3040b482750e16 0x5f457b8279054a))) (q (q (w 0x25c367831b06e6 0xd441f882e50432 0x64467182d501aa 0xd4c111800b05c2) (w 0x87a018c0130022 0x4400581470256 0x247403a8351109e 0x88c00983f10062)) (q (w 0x2ea018c35106a6 0xc4206869705ca 0xc600582e105aa 0x1b4228809110e1) (w 0x88c00983f10016 0x492036c35106a6 0x101c0368239079e 0x2c16a80d50062)))) (q (q (q (w 0x1b3c19188fc8063 0xc461b826d0d2e 0xc600582e10322 0x267c49986d502ad) (w 0x441fd80c50002 0x1b600583530446 0x88c008815d0219 0x2a404e835106a6)) (q (w 0x4c1f8803100da 0xd4c11183510022 0x4441138ce08027 0xbd437183210daa) (w 0xb844cf89e50e0e 0xc429580948063 0xb5406a84a706a2 0x6441a982230022))) (q (q (w 0x4a018c00b0026 0x62a009c03119d2 0x4a018c73900c6 0x13a40094063961a) (w 0x1b4015886280db 0x2c1a982230256 0x44009806300a6 0x51c34b83728057)) (q (w 0xb840158acb140e 0x2c16a80d50322 0x34c27488628057 0xfec56385530ade) (w 0x2c00880530056 0x88c37280630026 0x1b4494893306a6 0x14c0c88ce30062)))))))) (q (q (q (q (q (q (q (w 0x2c170801300c6 0x14c4e2400b8022 0xae00082328027 0xac4f384351249) (w 0xae0bf81090202 0xc64bb83b11265 0x4400081451299 0x2c27a860504ee)) (q (w 0x68c287833c80c7 0xc0c40f809b1376 0x218c4d0852b071a 0xac03189e7124a) (w 0x181413b80110212 0x41407b813509ea 0x18e05480810016 0x234c1a9815f0445))) (q (q (w 0x2c084801102ba 0x467e894c80db 0x157400f40918066 0x1974048892500da) (w 0x181427a80630062 0x1744005810901c2 0xc605482770022 0x2562001c0030021)) (q (w 0xe8c00185fd09ea 0xe018804b0022 0x1540e681f911a5 0x169415189330842) (w 0x249c12082230bfa 0xc492892b06a6 0xc410e804b026a 0x3dc0848101020a)))) (q (q (q (w 0x2a001c2770016 0x2112001c00313e2 0x40407081d705f6 0x2c13b80110006) (w 0xc63c380008007 0x3840eb4055923a 0x3840f082c280c7 0xcc249800b0202)) (q (w 0x27405480690626 0x12c4a9406d8022 0x1824054806d0f0e 0x3dc0828135013a) (w 0x442fd80030016 0x1a603480a88097 0x26d400580e10261 0x38417d404b8096))) (q (q (w 0x40058101109e 0x642025c0110096 0xc0c40f8a630426 0x279c307802b10c6) (w 0x24a41f283e900d6 0xfc4001826f0022 0x4040258109124a 0x97a015c00b0282)) (q (w 0xac0548a13059a 0xf944f3810107e2 0x12c49280031252 0x13c4040800b0212) (w 0xae005804b13e2 0x5449482fb1091 0x40408480030056 0xe008800b01c2))))) (q (q (q (q (w 0x12ba005c01506b5 0xc27a81af0812 0x9c448a40118e6e 0xae444881c511a2) (w 0xc204883f1a46 0xd8c142402b8152 0x12bc07085210622 0x2344169889103ea)) (q (w 0x1cdc001802b01ba 0x148c00880a90c0a 0x13d400584931362 0x245c67c89208017) (w 0x13d44d8800b002a 0x2812005c6dd140a 0x26b436e800b0066 0x4612180a88017))) (q (q (w 0x2ee2015c11b1799 0x84067404b8c8a 0x15602a891080db 0x20646a800f0609) (w 0xcc2048c033051d 0x17f40e0409784ca 0x2ee35384748143 0x482060c6d302a9)) (q (w 0x18140f8406f80de 0x6e00d8032818b 0xdda00ac015032d 0x2241dc40cf8756) (w 0x376368839481a7 0x6d2078c60919bd 0x57400340f78386 0x4061cd8100800f)))) (q (q (q (w 0x2a2082c2c70151 0x75405441098592 0x47e16080a8821b 0x2a2090c2cd0151) (w 0x188405441258c2a 0x4fe30d80a88263 0x2a203cc0790151 0x1fc054407d80fa)) (q (w 0x1ce03980a880ff 0x2a20a2c2030151 0x8340544149840e 0x55610580a88297) (w 0x2a20abc1dd0151 0x824054407780ee 0x59611f80a882bf 0x79a054c2450151))) (q (q (w 0x8743144169843a 0x171413d816882fb 0x51428f41698b96 0x64636185cc8317) (w 0x4d20cbc1ed0055 0x3520d7c073026e 0x6ce0088c9d021a 0x3720dac6db1a81)) (q (w 0x346c42e887b0d5a 0x1aac13380da81bb 0x68c0cf86990d52 0x1b4c2c182d707ee) (w 0xf2402140db825a 0x55458541b982ae 0x71e09080ca8383 0x6420e6c3270005)))))) (q (q (q (q (q (w 0x1ac43f741918d5e 0x44418c831f06c6 0x75636c81550fbe 0xc9c2b781d991a2) (w 0x244a0edc8610656 0x5743eb825d09d2 0xf4c3d58af50cc6 0x1b941a1856f06d2)) (q (w 0x15c487800f123e 0x13020eec9190e2a 0x77424c8cff07c6 0xf4c3d386630f9e) (w 0x24641a1836915ea 0x3c48f86e50ade 0x218438a8057121e 0x243a02bc91703b6))) (q (q (w 0x197457a891f001e 0x15bc43041db8746 0x351202bc05703b6 0x16a402085f10556) (w 0x4340b241db82aa 0x57c09e831883bb 0x1ab4112888c827b 0x1b5442e887b03da)) (q (w 0x57c42e41e1870e 0xb9c0d9412f825e 0x41408f81eb04c2 0x4fc0aa80a90022) (w 0x6be0aa81ae8367 0xc6418f829d0151 0xc640a2826083cb 0x77e2e781df05ce)))) (q (q (q (w 0x25340f3c0011389 0x2c4a686030016 0x219c2b781d483d3 0x7a44a3812b03d7) (w 0xc641c281ea83e3 0x7a44a3815503e2 0xd8c58a856c83d7 0x12e41cf894f0632)) (q (w 0x7ac30681e683e3 0x7c20f3c00b129a 0x15a0f5c9470fc6 0xc4c2892509d6) (w 0x2c4a6856f02fe 0x1eac0b0880e82ff 0x213418e826305d2 0x5fc08881190226))) (q (q (w 0xda41b181eb042a 0x23cc2b78b1507a6 0x7a44a386d91292 0x253425c839f129e) (w 0x74c48941138016 0x1a7c174880f03c6 0x8540a781e7128a 0x44c433812b03e2)) (q (w 0x7a44a3800b129a 0x44c433812b173a 0x44e0f489470db2 0x35fc1b3845b0ea9) (w 0x268c11682d30dca 0xc09c818d003a 0x16b44e084930e66 0x7a4372894911e6))))) (q (q (q (q (w 0x253c08988d7039a 0x2c4a684b9073e 0x1c0c21589c48233 0x4644a289490c82) (w 0x23cc372818d0272 0x25341cf894f039a 0x44c46b84b90016 0x46458c87328233)) (q (w 0x2c4a6839f129e 0x1143aa41198972 0x35fc1b3856b08b6 0x252447982d30232) (w 0x44c46b81cd0dca 0x253425c839f129e 0x2922089c0030016 0x46615a82510522))) (q (q (w 0x53e005824b1299 0x4d4082807303b9 0x1ac435982e90666 0x70409781550d3e) (w 0x5fe19b894c82c3 0x274a0e6c07f1225 0x5fa011c0250046 0x73400580030222)) (q (w 0x5fe3d1891a804b 0x77632081c9193e 0xf646748ca31249 0x1b4409285a90bea) (w 0x8da0f1c11312a2 0x253401281e30be6 0x44419b40258016 0x73401281ed083e)))) (q (q (q (w 0x92c005894d0006 0x11aa012c00b129a 0x1ac41e685f1027e 0x95412d866d0d5a) (w 0x5840e0812f02aa 0x53c0b0c3870da2 0x254425c802511ae 0x180c4a640258226)) (q (w 0x9601289470016 0x244c0128001137d 0x42012c00b129a 0x9449a401183ca) (w 0x53e19582008227 0x53a0e6c3870279 0x1cc09a414f81da 0x446a406980d2))) (q (q (w 0xeec53a407391a6 0x7961ee85dc83c7 0xe1c33982a71a89 0x79e468841b10ee) (w 0x10c441f41e9923e 0xc0f481eb864e 0x292a0f4c91f06b2 0x7c6099813500d2)) (q (w 0x10e20e6c1cd039e 0x73441f420381da 0x816001820311a2 0x2e1a103c38d01b5) (w 0x265409a81890112 0x7dc0a38111024e 0x6a440e812100f2 0x148c080820710c2))))))) (q (q (q (q (q (q (w 0x8141018913107e 0x22626f81e90006 0x23ac4208241096d 0x22448741019262) (w 0x49e07280728113 0x243a044c08908a9 0x22604489cd00a6 0x1c420c4c4791869)) (q (w 0xe640a3831902be 0x4c40dc41e98256 0x7a603f81e883ef 0x81629189e502cd) (w 0x2a2104c60304c9 0x1b7c394811f054e 0x82e39a86f30a3a 0x49c106c4e30111))) (q (q (w 0x1c5430183a3024f 0x4a40dc82d88427 0x75c16e80e1028e 0x25c49c800106c2) (w 0x84c4a388db09c6 0x84e044807f0262 0x84c3218001024d 0x14c4e641278e2a)) (q (w 0x30a093c12700a7 0x32109c0bf037a 0x1bcc22380c10a92 0x25fc03942198e6a) (w 0x251c1d18934843b 0x1c6432f81e4843f 0x1c1c32288990d12 0x148c53a88290e16)))) (q (q (q (w 0x1f40c580a883cb 0x384102418b8242 0x82c09a82db0372 0x1b5403f81cf025e) (w 0x4c4106821f024e 0xd0454f421f8112 0x18e416d42218002 0x410f89370442)) (q (w 0x77a10fc20d024e 0x6e405f8141020a 0x4bc406814182ae 0x190c104807f039e) (w 0x22410f85fb0c06 0x49e029820d024e 0x1f6090807d017d 0x84c0dcc11f0a3d))) (q (q (w 0x826044813100fe 0x28cc08f81bd017d 0x824080807f0b2a 0x4c449488d3064e) (w 0x82609389250112 0x248c15b81e910c5 0x2240c5881f041a 0x4d20c5c127124a)) (q (w 0x73c097820b0282 0x82436a813100fe 0x13c404441418112 0x7720a0c1410413) (w 0xe4c1878527030e 0x1eb43d380b9019e 0x7240118c9f0846 0x24c40508b810c82))))) (q (q (q (q (w 0x1c5427183591246 0xb4c49288eb1256 0x249c2d2832703f2 0x24a404486030282) (w 0x5b43a440a1824e 0x6240638b990fb6 0x47c2ca40b9834e 0x1cd405c886313ea)) (q (w 0x284420810110da 0x24ac19382d308e6 0x249c2d2860311d6 0x49c49289290282) (w 0x207c09080708143 0x248c43183ff056e 0x24940c581cd03d2 0x73c09781350112))) (q (q (w 0x1c609380a111a6 0x131c26182730781 0x7842a981110376 0x24c205cc7350492) (w 0x138c49180b9055e 0x5c03888411256 0x234c0e7812f026a 0x249c49480890142)) (q (w 0x82409389250282 0x9a40cb40718006 0x1fc4fa80a910c6 0x4cc0d780108113) (w 0x4942d4827f02aa 0x39c077837c8023 0xe1c0aa8d448143 0x147a05cc07111a2)))) (q (q (q (w 0x1b442f880c78292 0x1c42b4891e819f 0x16a420b80ce8203 0x2452093c125019f) (w 0xc9c0938037806e 0x17ec0678b72824f 0x1c40808339024e 0x138c05c82d3064e)) (q (w 0x1ac41ab83328173 0x704500828b1106 0x33e39a838702aa 0x1c401982db015e) (w 0x157c63240af8172 0x2a60dc80a88203 0x812063c07f018e 0x23442fd80c7088a))) (q (q (w 0x1c40b0811300e6 0x51a063c0af0172 0x38407384e10c96 0xbc0eb829f0046) (w 0x1fc0728493199e 0xb4c089852308aa 0x2e405780c7064e 0x14c03885d10e2a)) (q (w 0x23408480ca815f 0x2be0578002811b 0x2bc05cc4e3121d 0x6ac6568bac818f) (w 0x41440f837508fa 0x243c09f80890242 0x210419380c71246 0x1cd4067835911a6)))))) (q (q (q (q (q (w 0x2bc49280710da2 0x5546a281608113 0x191438540cf870e 0x107c3888a9c81cf) (w 0x1fc05481ed0296 0xc04420890f027e 0x33c46980c71246 0x249403880891262)) (q (w 0xc05789c3015e 0xe5c29f867e8113 0x63c05d40a984aa 0x2a418c89f71792) (w 0xf64679872a815f 0xedc0ba83630222 0x79a05dc6d30a42 0x86441840c789c6))) (q (q (w 0xf82084cba710d2 0x4240c281890ab2 0x177c023868f14a2 0x3432d842715da) (w 0x7441b1858118a6 0x14841db8d7b0176 0x183c0ae86d303ea 0xac439a80c10656)) (q (w 0x138c48b40478052 0xac406380470177 0x5a2014c0890052 0x21ec3b08c690d3e) (w 0x20fc40e81e30266 0xe1c2918d230352 0x5f4468891f006e 0xcac30780290dba)))) (q (q (q (w 0x20e201bc4e30112 0x238c42d8d2301b6 0x21ec35680ae808f 0x1c541bd80470266) (w 0xcac0148715183a 0xde27180370112 0x21ec66282d11931 0x1bc0de8286808f)) (q (w 0x20840238b270792 0x148c36e81a900aa 0x252c49b8d231086 0x156044809d0656) (w 0x208415e847d01bd 0x4ac43d80470d5a 0x224195860f0dba 0x15443283870daa))) (q (q (w 0xdc10e82db0a46 0xde044809d0052 0x27401b80bb1271 0x6fc4e940378112) (w 0x165c5cb87771972 0x64c0c487f10ab2 0x7441b2836b030a 0x5740fa8521076e)) (q (w 0x2ec169832b022e 0x214202ac0370112 0x30ea037c87301b6 0xd2c528806f0a46) (w 0x7d43698715183a 0xcac307852106c6 0xdc044802909c6 0x138c103406f80aa))))) (q (q (q (q (w 0x25944358d231092 0xcac014805500de 0x70c18640558112 0x35f40ae89d302ce) (w 0x1be0fa82d30656 0x27403780ef03c9 0x183c29183c71296 0x15416d89391276)) (q (w 0xa4044809d006e 0x251c1d189c88053 0x2342014c0530052 0x15a4014403789c6) (w 0x4cc1c380dc80ab 0x2174634821a80df 0x2db44168851039e 0x1bc2a98be9190a))) (q (q (w 0xa438a8055129e 0x1fea057c0370266 0x8544c68a770116 0x73c42e884d09c6) (w 0x22e09985230b26 0x22c42283551099 0x1bc2a985810b06 0xdc09980af1a46)) (q (w 0xde044832b0052 0x1be02a84e3123d 0x11e423d8393075d 0x57408b81870ea6) (w 0xf1c5e2818305a6 0x962045c32b0a46 0xad40d840af8dd2 0x28f420f817f000e)))) (q (q (q (w 0x22c0578007849e 0x35f42918bc5078e 0x57425c871500de 0x60c169832b0c1e) (w 0xa6201bc089006e 0x7bc14a82b506d6 0x1e9a037c2d30656 0x5741e38749178e)) (q (w 0x137c01b83088177 0x184c387851e806f 0x24dc69188431222 0x274195860f0442) (w 0x35f400340c18112 0x2bc169808b0306 0x148c1e380c111aa 0xa438a805505b6))) (q (q (w 0xdc49a893b11de 0x224195860f013a 0x2e4003c00300a6 0xde15d89308053) (w 0x1c46986391261 0x1ab4054851e80a7 0x97414b405590f6 0x131c00b868b0936)) (q (w 0x44425d82730986 0x3524079408b9256 0x147a054c1190c82 0x2a4493861302de) (w 0xf645b2825d1082 0x130c26389290d16 0x24ac088808b04e6 0x1154023855f11d6))))))))) (q (q (q (q (q (q (q (q (w 0x1b7415b881f00a6 0x22419589250c1e 0x1c46980291246 0x14ac17b82f0808f) (w 0x37c02f80610aa6 0x2ac23e822f0346 0x2494307881f167a 0xa449180890656)) (q (w 0x16442e81ed05a2 0x1b54095887b0d5a 0x16600388630732 0xb4402c8c991989) (w 0x218c095805310f6 0x22419586dd008e 0x11e00388d30052 0xe3468c805d0179))) (q (q (w 0x1a14431863f0cb6 0x2cf423e82b718aa 0x224492860f103e 0x1cd401480071246) (w 0x1fac07b80c280a7 0x157c03780ad00b3 0x11c492892b00bb 0x1c49180890656)) (q (w 0xb2c16f405f8052 0x19441e2834916c2 0x32037c735090e 0x22e08581530afe) (w 0x26841db81d31251 0xd5c037808b0222 0x35ec0de89270d7a 0xe34487807b0186)))) (q (q (q (w 0x1cd4029805f10c6 0x22419580471262 0x1da45a54053800e 0xedc397811500c2) (w 0x17e19582d31002 0x107c114806d154d 0x16a430985f103da 0x200402f89290da2)) (q (w 0x1a1432d890f05a6 0x248c044832b0c1e 0xd1c0d280070052 0x207c59e804f08fa) (w 0x249402380530c1e 0x1c47580291246 0xcac02e404f8112 0x20043b48aa680bb))) (q (q (w 0x12d202fc32b05a6 0x45411480618386 0x20041db81f50e5e 0x5aa037c32b05a6) (w 0x184c08a87eb0936 0x70c493805f0b52 0x30c169832b038a 0x1bc03dc9290da2)) (q (w 0xa449180890c1e 0x17a037c007121e 0x5fc08a8c1b0386 0xcac6be8521076e) (w 0x1bc15a807b05a6 0x13c0588715121e 0x248c492804700ba 0x1c044892b0052))))) (q (q (q (q (w 0x19143738d0e809f 0xa7c383802101c6 0x14ac075823b04fa 0x23ac4958053009e) (w 0x11c1698801124a 0x1c49180890656 0x1c4e180030052 0xa61698d7c800f)) (q (w 0x1dc0988157017d 0x13e26d8006808f 0xb3a029c1070269 0x6dc26a405f82aa) (w 0x1be36d83ed02be 0x1ac426a84710bf1 0x4cc0aa81b5141a 0xdfa03dc3eb0dae))) (q (q (w 0x2182044c7b5011a 0x148c2b2891f0a7a 0x13c490859b0b32 0x14f43a0863a8117) (w 0x162c36e856510c2 0x247a046c04f1242 0x165c054c52306b2 0x22c53b808d0157)) (q (w 0x7b4699400d801a 0x68c02d88d106c6 0x4d41f680a700de 0xcb403481a101fe) (w 0x154c2b28861025a 0x24842cd85990a2a 0x4b4044405b809e 0x24842a9856510c2)))) (q (q (q (w 0x29dc0558079009e 0x36006805b08ee 0x484065808302f1 0x166c40e847700f2) (w 0x20fc02684090606 0x4f2006c90f001a 0x23c0e3405b870a 0x1be23b8a7700f2)) (q (w 0x2d2c46840838b32 0x68407081f300b6 0x166c28a832d00d2 0x24842b288610aa6) (w 0x34041806f009e 0x10fc04f859480df 0x29dc43080790242 0x29fc2cd891f0aca))) (q (q (w 0x248441f804d0406 0x34209806f121e 0x4d2006c58b009e 0xfcc09d406f81fe) (w 0xc7417481f08107 0x1ba044c6db027a 0x114683406f81ea 0xc9c1b78b4b1726)) (q (w 0x2241aa80d48117 0x8c3a340898266 0x67410b87710966 0xb4c193815d008a) (w 0xacc48f4023878e 0xd9c38d868106b2 0x155c2b2802306da 0x248425c858f0ac2)))))) (q (q (q (q (q (w 0x8e0ae80a9009e 0x218404d806f0341 0x1e4090808b0192 0x246453b847b08f2) (w 0x164c23b804f1242 0x22446880a90046 0x8e487800d02ba 0x3514037c1450b29)) (q (w 0x80c0d3897906f6 0x226027885311ca 0x207424887b50105 0x4b402f838500b6) (w 0x20fc43081ab14a2 0x2242a9856511a2 0x10da02dc00d0046 0x3514423825306c6))) (q (q (w 0x17c0aa80111062 0x1494099885f1092 0x17e36d815d0a2e 0x43c4c482e913ad) (w 0x32c070802d095e 0x1b6c099807902e2 0x164c23b82f90242 0x267c2ca891e805b)) (q (w 0xb41c28d45028a 0x234425c819b00be 0x34011808900b6 0x36487802303d6) (w 0x1b6c3c3801116e5 0x2482008c00d11a2 0x2aec48f4023809e 0xf9a016c02306b2)))) (q (q (q (w 0x274c48f83bb037a 0x14940768d230966 0x1e1c5b9883f0b52 0x4401683270bf6) (w 0x53a006c90f001a 0x34016883f009a 0x259429189288023 0x49436d81da805b)) (q (w 0x16e03b81f6809b 0x12a02fc1b90a01 0x12e2ab8c19172a 0x47c18b80470759) (w 0x16a425e80410706 0x10636c8155027e 0x2d44ba81230765 0x25d427583b2808f))) (q (q (w 0x24fa03cc0b500ef 0x13ac49780b51372 0x51c0bd819e8107 0x16c5ed408980fe) (w 0x154c044809901fe 0x17c3a0838d0a46 0x20c42786ff0b16 0x11c48e84eb125e)) (q (w 0x24bc05a893f130a 0x24bc0ca891d09d6 0x2d449f891d09d6 0x20e282851e80b7) (w 0x2d449f844f135d 0x22e0d689768113 0x2a4c07782ed14e9 0x39c2ad85550a46))))) (q (q (q (q (w 0x24fc4b48325170a 0x331a046c523016a 0x4ac0a38319197a 0x26142a9808d11c2) (w 0x26bc044808b071a 0x1d12046c0b5127e 0x22c4d7408f8aa6 0x2612045c0b5127e)) (q (w 0x13ac497834d011e 0x73c4708b5705a6 0x2d449f808b071a 0x1d40358099026a) (w 0x261449f4075811a 0x24fc2af84eb125e 0x26ba045c871016a 0x1d4045408d8a46))) (q (q (w 0x11e02d8047123a 0x51a02dc069028d 0x24fc275892f00c6 0x247403f8111016a) (w 0x2343834063808e 0x25dc48e80790dca 0x56c213823480eb 0x4a401789050e32)) (q (w 0xd3407080ef0802 0xe34275892f1526 0x45408e8871170a 0x24fc169811b064a) (w 0xbe088808d016a 0x4d401d8087095d 0x124c04680890802 0x24fc08884eb125e)))) (q (q (q (w 0x40412b403b816a 0x1ac028820f07ea 0x29444278401026a 0x13ac49784930076) (w 0x23840e7885d0daa 0x24fc03b808d005e 0x18c0238111016a 0x14a017c075123a)) (q (w 0x3ec02d403b81f2 0x362023c1030256 0x2e005891d005e 0x8f421d830b1421) (w 0xbc40b98a32805f 0x12c684405185a6 0x14e13289648097 0x239202dc2bb1281))) (q (q (w 0x2522031c8d5009e 0x238a035c63119f6 0x11403640758102 0xb4c1b38c1b061e) (w 0x72a03bc00b064e 0x16c49a40798aca 0xde01b892480b7 0x460058011121d)) (q (w 0x2064888033121d 0x2442043c0911275 0x180c02540238046 0x35c005404b8016) (w 0x6f431f81908113 0x2f1c60d8c9f0a2a 0x35f434683428117 0x176c3458d30811b))))))) (q (q (q (q (q (q (w 0xfbc0868134811f 0x1a4082801502ca 0x4dc42686b1093e 0x138c03d81b51a8a) (w 0x2c02781550266 0x27240098024802b 0x1b417840258016 0x136c072404f85de)) (q (w 0x1b4007891e80db 0x1e6c002407b8016 0x47402740058ed6 0x246169800b064e) (w 0xbbc01087e10165 0x2c19382d305e2 0xde42938bc68133 0xa3404c855f1a42))) (q (q (w 0x1ee40488995083e 0xbc45de8021000a 0xb4c193815d05de 0x3c012800b0602) (w 0x1744253806d0016 0x2342002c4eb00f6 0x214a010c4b902c2 0x153a036c83902c2)) (q (w 0x47c01088e50e82 0x942c586dd0a3e 0x86005800f000a 0x554051802701f9) (w 0x1b429588d102c2 0x9425c80050042 0x584471402189d6 0x12e4007802112f2)))) (q (q (q (w 0x52010c0050016 0x18c0678943009a 0x1600580050042 0x2c2ae83010131) (w 0x1425380b7002b 0x86005800f004a 0x2c41c805f00ad 0x162c36e874103aa)) (q (w 0x1574005800f0e2a 0x330c0108025000a 0x9e2758025000a 0x8401381d511c5) (w 0x14012800f0aba 0x13ac26d89110016 0xbac02f8864800b 0x942c584548043))) (q (q (w 0x192013c00b000a 0x3bc3a381470f32 0x75c00e83c701c2 0x24cc4a184930752) (w 0xb4c193800702ba 0x2c00285d1004a 0x2ea026c02700fe 0x4740eb852301de)) (q (w 0x1ac2ae80150882 0x63409c8027027e 0x942c583270dca 0x1d04010804d0016) (w 0x1c36e86ff1316 0x162c02682d3064e 0x86012800b000a 0x11040888c99028d))))) (q (q (q (q (w 0x13416983270aba 0x9c012807f027e 0xd6416d404d8016 0xa0202fc0050042) (w 0xbcc18181bd00fa 0xb4c19380ed0a4a 0x9c012800b027e 0x134491802105b6)) (q (w 0x17c01e4027800a 0x1401082db004e 0x9e271800c8043 0x2c00280250042) (w 0x10602081b28043 0x1c472892100fe 0x136010800b000a 0x1342ae802103b1))) (q (q (w 0x1c020405f804a 0x10603f800b000a 0xc144698abb05b5 0x14012805f0082) (w 0x13da026c04d0042 0x1b7402688d50082 0x2c00280250b16 0x9400280270042)) (q (w 0x8648b80058016 0x5fa013c55f1111 0x126c14684c50302 0x2440288995083e) (w 0x106448c8327094e 0x10600580050f0e 0xac139836b011d 0x46c4cb80270986)))) (q (q (q (w 0x57402080ad0abe 0x1e1c0fd8919064e 0x2c01080050602 0x28cc2c687be8043) (w 0x1e1c0108cc90132 0xc9c25380050602 0x3c48f800b05a6 0x13a408940218016)) (q (w 0x13ac0728021004f 0x34c004402191a2 0x245b2883e8013 0x157c15b881d0242) (w 0x1a4274812b10c2 0xae09781cf026a 0x2fc31283d10071 0x1d8434f8105021a))) (q (q (w 0x4d4015887b03be 0x73c1c3803b00d2 0x1400586dd025e 0x8427481131242) (w 0x13ac005800f123e 0x86275800b0046 0x9c011c01511a1 0x3c48f8021094e)) (q (w 0x15a015c4eb0016 0x2c6618849008e 0x157400582a9000a 0x84274811309d6) (w 0x157415440398056 0x14c27481130077 0x2c002802b0072 0x8627589110042)))))) (q (q (q (q (q (w 0x1400580310045 0x1c44908081004a 0x8e00580050042 0x1c449983a312cd) (w 0xae00580050042 0x7425680a1149d 0x2c5c016801b19fa 0x8400288db1252)) (q (w 0x6e00586ff0056 0x5424984690001 0x11a200ac55d0016 0x5446980730926) (w 0x84005855d0036 0x13c408940158056 0xba00ac023002a 0x1d401b855d0c06))) (q (q (w 0xac00a80530066 0x5601080050016 0x140128abb1251 0x5200dc02b0042) (w 0x6c015800b0076 0x6c00981128037 0xec01b40138016 0xac00980530066)) (q (w 0x2c0028021002a 0x273455d81128027 0x1c400989431246 0x5600580050042) (w 0xb6c00dc3590079 0xd740108015003b 0x2c01080131246 0xb6c03780a28047)))) (q (q (q (w 0x8400a802300ea 0x1e845ca40258016 0x534375804903fa 0x2b1c0688d5100f2) (w 0x33ac129865d190a 0x250c0ae802510ca 0x1449c893b00e2 0x8c010801300b6)) (q (w 0x24e4301800b002a 0x16002800b0026 0x136c006401389c6 0x3600580050026) (w 0x3400284b91391 0x27242718010800b 0x250a006c4db0972 0x35fc02c40118562))) (q (q (w 0x2c00680870aba 0x114c009c00508b2 0x3c0084015801a 0x3403a8015016e) (w 0x4600680270016 0x1f4200ac00d08a5 0x2c002832b00ee 0x2654022804e8043)) (q (w 0xb4c00580050656 0x131c14483908047 0x1d24600830b04e6 0x843f587a7154e) (w 0x330c696855d00d6 0x162c014815d08b2 0x1419582d31002 0x17400240218016))))) (q (q (q (q (w 0x149c0a840258016 0x126c2ad86e9178e 0x2641db827302fe 0x574048802300a2) (w 0xcac16988010052 0x94010800b000a 0x182011c4a7002a 0x24c117847d196a)) (q (w 0x200415a834703de 0x2c002832b05a6 0xb60ae81a48057 0x3c40ee845b085d) (w 0x8c0e284b11602 0x2004012802b005a 0x2c002832b05a6 0x8e25380150042))) (q (q (w 0x9c01184eb1231 0x460528011001a 0x76008800d0039 0x44491835d00e5) (w 0x7600e800d0016 0x109432280cd1345 0x1eac3d68a4f0096 0x1b9429180af0112)) (q (w 0x250c22c801d0052 0xcac0ae893b1246 0x44c0398007000a 0x76005800d0022) (w 0x27449980210025 0x1c0028113003a 0x2c006801100e6 0x4a00ec9cd0027)))) (q (q (q (w 0x7404e890f09e2 0x4600580050022 0x4e00680151245 0x4c253801b1281) (w 0x1494100401b801a 0x4c089801b01da 0x2c002832b001a 0x20c4324013939a)) (q (w 0x248c4a18741076a 0x1b740898015000e 0x4c37f80110016 0x344e5800d1086) (w 0x5469189228037 0x1419580130036 0x2da009c00d0016 0x560058013001e))) (q (q (w 0x4ac0518293028d 0x207458982b70032 0x1419580130022 0x6e27581030016) (w 0x1d84033803502d1 0x76002814718d2 0x126c04581bd09fd 0x5c1e8804307be)) (q (w 0x11740a184c70986 0x17440be801d0222 0x1b0c08180110dba 0x247c002832b1232) (w 0x2c009800f09d6 0x11740a18008802f 0x245c1aa83a50702 0x1d041c384eb002e)))))))) (q (q (q (q (w 0x4c00786dd058a 0x62004c0110016 0x154c2af80550256 0xb1404687410012) (w 0xcac00886dd123e 0x2c009800f000a 0x6c275800d0226 0x2452004c00d0226)) (q (w 0x3c05b84eb170a 0x14005832b0026 0x2627480950012 0x157c0ac808502ed) (w 0x7fc3c187630b1e 0x104436a838701be 0x1a2437382b5018a 0x38c32281990dc6))) (q (q (w 0x2f1c18189e501d2 0x288c0168bbd053e 0x14ac075823b1986 0xcac008815d002a) (w 0x44c004800f000a 0x13a40058013001a 0x123c10885948013 0x157400f80970c26)) (q (w 0x440038933006e 0x4c00080091262 0x202007c00d0016 0x25a00ac00d0012) (w 0xdc2ae801f007e 0x24c400880071266 0x3400480130002 0x58c431400d8016)))) (q (q (w 0x7140068363070a 0x157400a800f124e 0x14008815d006e 0x4c00080071266) (w 0x218a006c00b0012 0xb14041881f0e7e 0x162c66187411082 0x400389330dba)) (q (w 0x4400580090026 0x44e2800d0dfe 0x2c307800b0026 0x3000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R u1 Z3 1),(R u1 Z3 1)⟩,Z962,(R u108 Z1862 108),Z2651⟩,⟨⟨Z190,Z3995,Z190,Z190⟩,(R u85 Z1112 85),Z2042,(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R u76 Z497 76),Z4094,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1341,(R u37 Z2285 37),Z3166⟩,⟨Z728,(R u96 Z1583 96),Z2425,Z3447⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3908,(R u1 Z43 1),(R u1 Z43 1)⟩,Z991,(R u101 Z1898 101),Z2689⟩,⟨⟨Z335,Z4025,Z335,Z335⟩,(R u85 Z1159 85),(R u121 Z2102 121),(R u121 Z2935 121)⟩,⟨⟨(R Z534 u12 12),(R Z4113 u36 36),(R Z534 u12 12),(R Z534 u12 12)⟩,(R Z1392 u92 92),Z2340,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z774 u80 80),(R u96 (R u94 Z1636 94) 96),(R u108 Z2478 108),Z3506⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3950,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1037 u92 92),(R u101 Z1936 101),(R u56 Z2764 56)⟩,⟨⟨(R Z400 u80 80),Z4043,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u96 Z1213 96),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2979 121)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4131,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,(R u85 Z1490 85),Z2371,(R Z3311 u120 120)⟩,⟨Z896,(R Z1734 u36 36),Z2580,Z3613⟩⟩,⟨⟨⟨Z153,(R Z3969 u36 36),Z153,Z153⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1974 37),(R u56 Z2813 56)⟩,⟨⟨Z459,Z4062,Z459,Z459⟩,(R u121 Z1265 121),(R u108 Z2257 108),(R Z3100 u92 92)⟩,⟨⟨Z650,Z4149,Z650,Z650⟩,(R u94 Z1551 94),Z2390,Z3375⟩,⟨Z927,(R Z1787 u36 36),(R (R Z2618 u59 59) u179 179),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,Z970,(R u37 Z1876 37),(R u56 Z2658 56)⟩,⟨⟨Z284,Z4003,Z284,Z284⟩,(R u21 Z1132 21),Z2055,(R u57 Z2923 57)⟩,⟨⟨(R u76 Z501 76),Z4100,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1355,(R Z2299 u173 173),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z734,(R u96 Z1587 96),Z2430,Z3471⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3913,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1011 u148 148),(R u37 Z1906 37),(R Z2698 u120 120)⟩,⟨⟨Z346,Z4029,Z346,Z346⟩,(R u85 Z1169 85),Z2124,(R u121 Z2939 121)⟩,⟨⟨(R u76 Z543 76),Z4117,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1403,Z2344,Z3259⟩,⟨Z786,Z1659,(R u121 Z2516 121),Z3522⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3954,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1044 21),(R u101 Z1940 101),Z2770⟩,⟨⟨(R Z404 u80 80),Z4048,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1220,(R u108 Z2200 108),Z2998⟩,⟨⟨Z619,Z4135,Z619,Z619⟩,(R u96 (R u94 Z1530 94) 96),Z2375,Z3321⟩,⟨Z901,Z1754,Z2590,Z3641⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3973,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1082 21),(R u101 Z1988 101),Z2832⟩,⟨⟨Z476,(R Z4080 u36 36),Z476,Z476⟩,(R u121 Z1277 121),(R u108 (R u76 Z2262 76) 108),(R u57 Z3112 57)⟩,⟨⟨(R Z670 u69 69),Z4156,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1569,Z2395,Z3412⟩,⟨(R Z932 u81 81),Z1801,Z2630,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3896,(R u65 Z27 65),(R u65 Z27 65)⟩,Z980,(R u37 (R Z1888 u5 5) 37),Z2675⟩,⟨⟨(R Z294 u69 69),Z4015,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1142 21),Z2064,(R u57 Z2927 57)⟩,⟨⟨Z512,(R Z4104 u36 36),Z512,Z512⟩,(R (R Z1365 u59 59) u155 155),(R u101 Z2322 101),(R u94 Z3204 94)⟩,⟨Z741,Z1592,Z2450,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3940,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1015 u148 148),(R u37 Z1911 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z353,Z4034,Z353,Z353⟩,Z1182,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z547 76),Z4122,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u21 Z1462 21),Z2348,Z3263⟩,⟨(R (R Z802 u12 12) u32 32),(R u37 (R u1 Z1678 1) 37),Z2548,Z3551⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3959,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1057 21),(R u37 Z1959 37),Z2796⟩,⟨⟨(R u1 Z414 1),(R Z4053 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1235,(R u108 Z2206 108),(R u121 Z3036 121)⟩,⟨⟨(R Z639 u5 5),Z4140,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u96 (R u94 Z1538 94) 96),Z2381,Z3326⟩,⟨Z908,Z1758,Z2594,Z3647⟩⟩,⟨⟨⟨Z180,Z3978,Z180,Z180⟩,(R u85 Z1103 85),(R u101 Z1998 101),Z2852⟩,⟨⟨(R Z480 u12 12),Z4084,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R (R Z1311 u30 30) u58 58) u154 154),(R u108 (R u76 Z2267 76) 108),Z3129⟩,⟨⟨Z684,Z4160,Z684,Z684⟩,Z1573,Z2406,Z3424⟩,⟨Z943,Z1813,Z2642,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3902,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z985 u81 81),(R u101 Z1892 101),Z2682⟩,⟨⟨(R Z326 u5 5),Z4021,(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z1154 u151 151),(R u57 Z2076 57),(R u121 Z2931 121)⟩,⟨⟨Z530,(R Z4108 u36 36),Z530,Z530⟩,(R Z1388 u92 92),Z2332,Z3227⟩,⟨(R Z748 u143 143),Z1598,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3500⟩⟩,⟨⟨⟨Z87,Z3945,Z87,Z87⟩,Z1025,(R u37 Z1915 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z374 u136 136),Z4039,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1194,Z2170,(R u121 Z2974 121)⟩,⟨⟨Z555,Z4126,Z555,Z555⟩,(R u94 (R u85 Z1475 85) 94),Z2361,(R u96 Z3300 96)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1704 65) 101),(R (R Z2562 u58 58) u178 178),Z3609⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3964,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1064 85),(R u37 Z1970 37),(R Z2803 u120 120)⟩,⟨⟨(R u65 Z437 65),Z4057,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1248 57),(R u108 Z2252 108),(R u121 Z3040 121)⟩,⟨⟨(R Z644 u5 5),Z4145,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u96 (R u94 Z1542 94) 96),Z2386,Z3352⟩,⟨Z923,Z1765,Z2610,Z3663⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3983,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1108 85),(R u56 Z2019 56),(R u56 Z2862 56)⟩,⟨⟨(R u76 Z489 76),Z4088,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u94 Z1319 94),Z2276,(R u121 Z3143 121)⟩,⟨⟨(R (R Z697 u30 30) u142 142),Z4167,(R (R Z697 u30 30) u142 142),(R (R Z697 u30 30) u142 142)⟩,(R Z1577 u32 32),Z2418,Z3430⟩,⟨Z954,(R u108 Z1853 108),Z2646,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,Z967,(R u108 Z1864 108),(R u56 Z2652 56)⟩,⟨⟨Z247,Z3997,Z247,Z247⟩,Z1129,Z2044,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R u76 Z498 76),Z4097,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1344,(R u37 Z2287 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z729,(R u96 Z1584 96),Z2427,Z3449⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3909,(R u1 Z44 1),(R u1 Z44 1)⟩,Z992,(R u101 Z1901 101),Z2693⟩,⟨⟨Z336,Z4026,Z336,Z336⟩,(R u85 Z1166 85),(R u121 Z2106 121),(R u121 Z2936 121)⟩,⟨⟨(R u76 Z539 76),Z4114,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1393,Z2341,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z775 u80 80),(R u96 Z1641 96),(R Z2485 u80 80),Z3517⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3951,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1039 u92 92),(R u101 Z1937 101),(R u56 Z2766 56)⟩,⟨⟨(R Z401 u80 80),Z4044,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1214,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2980 121)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4132,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,(R u85 Z1493 85),Z2372,Z3317⟩,⟨Z897,(R Z1735 u36 36),Z2583,Z3632⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3970,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1076,(R u101 Z1985 101),(R u56 Z2814 56)⟩,⟨⟨Z465,Z4063,Z465,Z465⟩,(R u121 Z1268 121),(R u108 (R u76 Z2258 76) 108),Z3105⟩,⟨⟨Z657,Z4151,Z657,Z657⟩,Z1553,Z2391,Z3380⟩,⟨Z928,(R Z1788 u36 36),(R (R Z2619 u59 59) u179 179),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,Z971,(R u37 Z1879 37),(R u56 Z2660 56)⟩,⟨⟨Z285,Z4006,Z285,Z285⟩,(R u21 Z1133 21),(R Z2058 u120 120),(R u57 Z2924 57)⟩,⟨⟨Z504,Z4101,Z504,Z504⟩,Z1358,(R u101 Z2304 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z735,(R u96 Z1588 96),Z2435,Z3475⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3915,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1012 u148 148),(R u37 Z1907 37),(R Z2699 u120 120)⟩,⟨⟨(R Z348 u69 69),Z4031,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1170 85),Z2135,(R u121 Z2940 121)⟩,⟨⟨(R u76 Z544 76),Z4118,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1409,Z2345,Z3260⟩,⟨Z792,(R u37 (R u1 Z1666 1) 37),(R Z2537 u81 81),Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3955,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1046 21),(R u101 Z1941 101),Z2771⟩,⟨⟨(R Z405 u80 80),Z4049,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u96 Z1222 96),(R u108 Z2201 108),(R u121 Z3026 121)⟩,⟨⟨Z621,Z4136,Z621,Z621⟩,(R u94 Z1532 94),Z2377,Z3322⟩,⟨Z903,Z1755,Z2591,Z3642⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3974,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u21 Z1083 21),(R u101 Z1995 101),Z2849⟩,⟨⟨Z477,Z4081,Z477,Z477⟩,Z1288,(R u108 (R u76 Z2264 76) 108),(R u57 Z3117 57)⟩,⟨⟨Z671,Z4157,Z671,Z671⟩,Z1570,Z2399,Z3415⟩,⟨(R Z934 u81 81),Z1808,Z2639,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3897,(R u65 Z32 65),(R u65 Z32 65)⟩,Z981,(R u101 Z1889 101),Z2676⟩,⟨⟨(R Z298 u69 69),Z4017,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1143 21),(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨⟨Z525,(R Z4105 u36 36),Z525,Z525⟩,(R (R Z1366 u59 59) u155 155),Z2325,Z3205⟩,⟨Z743,Z1595,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3493⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3941,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1016,(R u37 Z1912 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z360,Z4036,Z360,Z360⟩,Z1188,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z548 76),Z4123,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u21 Z1464 21),Z2353,Z3293⟩,⟨(R (R Z803 u12 12) u32 32),(R u101 (R u65 Z1692 65) 101),Z2551,Z3559⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3960,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),Z2798⟩,⟨⟨(R u1 Z417 1),Z4054,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1239 57),Z2214,(R u121 Z3037 121)⟩,⟨⟨(R Z640 u5 5),Z4141,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u96 (R u94 Z1539 94) 96),Z2382,Z3327⟩,⟨Z920,Z1760,Z2600,Z3649⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3979,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u94 (R u85 Z1104 85) 94),(R u101 Z1999 101),(R Z2855 u120 120)⟩,⟨⟨(R Z481 u12 12),Z4085,(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R Z1312 u58 58) u154 154),(R u108 (R u76 Z2268 76) 108),(R u121 Z3132 121)⟩,⟨⟨Z689,Z4161,Z689,Z689⟩,(R Z1574 u32 32),Z2411,Z3425⟩,⟨Z944,Z1814,Z2643,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3905,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z988 u81 81),(R u101 Z1894 101),Z2683⟩,⟨⟨Z331,(R Z4022 u36 36),Z331,Z331⟩,(R u85 Z1156 85),(R u57 Z2080 57),(R u121 Z2932 121)⟩,⟨⟨Z531,(R Z4109 u36 36),Z531,Z531⟩,(R Z1389 u92 92),Z2333,Z3231⟩,⟨(R Z771 u80 80),Z1599,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3501⟩⟩,⟨⟨⟨Z88,Z3947,Z88,Z88⟩,Z1028,(R u101 Z1932 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z376 u136 136),Z4040,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u56 Z1195 56),Z2183,(R u121 Z2976 121)⟩,⟨⟨Z557,Z4127,Z557,Z557⟩,(R u94 (R u85 Z1478 85) 94),Z2362,(R u96 Z3303 96)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1712,(R (R Z2563 u58 58) u178 178),Z3610⟩⟩,⟨⟨⟨Z139,Z3965,Z139,Z139⟩,(R u85 Z1066 85),(R u37 Z1971 37),Z2806⟩,⟨⟨(R u65 Z443 65),Z4058,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1251 57),(R u108 (R u76 Z2253 76) 108),(R u121 Z3041 121)⟩,⟨⟨Z645,Z4146,Z645,Z645⟩,(R u94 Z1543 94),Z2387,Z3353⟩,⟨Z924,Z1782,Z2613,Z3665⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3985,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1109 85),(R u56 Z2025 56),(R u56 Z2863 56)⟩,⟨⟨Z492,Z4089,Z492,Z492⟩,(R u94 Z1320 94),(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨(R u94 Z703 94),(R Z1578 u32 32),Z2420,Z3443⟩,⟨Z956,(R u108 Z1855 108),Z2647,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3824,(R u1 Z9 1),(R u1 Z9 1)⟩,Z968,(R u37 Z1873 37),(R u56 Z2654 56)⟩,⟨⟨(R Z270 u5 5),Z3999,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1130 21),Z2048,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R u76 Z499 76),Z4098,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1347,(R u37 Z2290 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z730,(R u96 Z1585 96),Z2428,Z3469⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3910,(R u1 Z45 1),(R u1 Z45 1)⟩,Z994,(R u101 (R Z1904 u69 69) 101),(R Z2694 u120 120)⟩,⟨⟨Z343,Z4027,Z343,Z343⟩,(R u85 Z1167 85),Z2112,(R u121 Z2937 121)⟩,⟨⟨(R u76 Z541 76),Z4115,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1396,Z2342,Z3246⟩,⟨Z779,(R u96 (R u94 Z1647 94) 96),(R u57 Z2490 57),Z3519⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3952,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1040 u92 92),(R u101 Z1938 101),(R u56 Z2767 56)⟩,⟨⟨Z402,Z4045,Z402,Z402⟩,(R u96 Z1216 96),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2981 121)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4133,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,(R u96 (R u94 Z1527 94) 96),Z2373,Z3318⟩,⟨Z898,Z1750,Z2588,Z3635⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3971,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u21 Z1077 21),(R u101 Z1986 101),(R u56 Z2815 56)⟩,⟨⟨Z466,Z4064,Z466,Z466⟩,(R u121 Z1271 121),(R u108 (R u76 Z2259 76) 108),(R u57 Z3106 57)⟩,⟨⟨(R Z668 u69 69),Z4152,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1565,Z2392,Z3384⟩,⟨Z929,Z1797,Z2621,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3870,(R u65 Z23 65),(R u65 Z23 65)⟩,Z972,(R u37 Z1880 37),Z2662⟩,⟨⟨Z287,Z4011,Z287,Z287⟩,(R u21 Z1140 21),(R Z2062 u120 120),(R u57 Z2925 57)⟩,⟨⟨Z505,Z4102,Z505,Z505⟩,(R (R Z1363 u59 59) u155 155),(R u101 Z2311 101),(R u94 Z3193 94)⟩,⟨Z736,(R u96 Z1589 96),Z2437,Z3488⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3916,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1013 u148 148),(R u37 Z1908 37),Z2700⟩,⟨⟨(R Z349 u69 69),Z4032,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1171 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨⟨(R u76 Z545 76),Z4119,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u21 Z1458 21),Z2346,Z3261⟩,⟨(R (R Z798 u12 12) u32 32),(R u37 (R u1 Z1672 1) 37),Z2541,Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3956,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1050 21),Z1957,Z2773⟩,⟨⟨Z406,Z4051,Z406,Z406⟩,(R u96 Z1225 96),(R u108 Z2203 108),(R u121 Z3027 121)⟩,⟨⟨Z622,Z4138,Z622,Z622⟩,(R u94 Z1533 94),Z2378,Z3323⟩,⟨Z904,Z1756,Z2592,Z3644⟩⟩,⟨⟨⟨Z177,Z3975,Z177,Z177⟩,(R u21 Z1086 21),(R u101 Z1996 101),Z2850⟩,⟨⟨Z478,Z4082,Z478,Z478⟩,Z1296,(R u108 (R u76 Z2265 76) 108),(R u57 Z3118 57)⟩,⟨⟨Z672,Z4158,Z672,Z672⟩,Z1571,Z2400,Z3417⟩,⟨Z936,Z1809,Z2640,Z3752⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3900,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z982,(R u101 Z1890 101),Z2677⟩,⟨⟨Z308,Z4018,Z308,Z308⟩,(R u21 Z1144 21),(R u57 Z2070 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z528,(R Z4106 u36 36),Z528,Z528⟩,Z1381,Z2329,Z3211⟩,⟨Z744,Z1596,(R (R Z2457 u44 44) u176 176),Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3943,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1018,(R u37 Z1913 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z370,Z4037,Z370,Z370⟩,(R u56 Z1189 56),(R u108 Z2154 108),(R u121 Z2945 121)⟩,⟨⟨Z550,Z4124,Z550,Z550⟩,(R u21 Z1467 21),Z2354,(R u96 Z3294 96)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),Z2553,Z3560⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3961,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),(R u37 Z1961 37),(R Z2801 u120 120)⟩,⟨⟨(R u1 Z420 1),Z4055,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1242 57),Z2222,(R u121 Z3038 121)⟩,⟨⟨(R Z642 u5 5),Z4142,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u96 (R u94 Z1540 94) 96),Z2383,Z3328⟩,⟨Z921,Z1761,Z2604,Z3651⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3980,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1106 85),(R u101 Z2000 101),(R Z2856 u120 120)⟩,⟨⟨(R u76 Z486 76),Z4086,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u108 (R u76 Z2269 76) 108),(R u121 Z3137 121)⟩,⟨⟨(R (R Z692 u30 30) u142 142),Z4165,(R (R Z692 u30 30) u142 142),(R (R Z692 u30 30) u142 142)⟩,(R Z1575 u32 32),Z2412,Z3427⟩,⟨Z945,(R u108 Z1846 108),Z2644,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3906 u36 36),(R u1 Z40 1),(R u1 Z40 1)⟩,Z989,(R u101 Z1895 101),Z2687⟩,⟨⟨Z332,Z4023,Z332,Z332⟩,(R u85 Z1157 85),(R u121 Z2096 121),(R u121 Z2933 121)⟩,⟨⟨Z532,(R Z4111 u36 36),Z532,Z532⟩,(R Z1390 u92 92),Z2335,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z772 u80 80),Z1605,(R u108 Z2462 108),Z3503⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3948,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1031,(R u101 Z1934 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z377 u136 136),Z4041,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u56 Z1201 56),Z2185,(R u121 Z2977 121)⟩,⟨⟨Z558,Z4128,Z558,Z558⟩,(R u94 (R u85 Z1481 85) 94),Z2365,(R u96 Z3306 96)⟩,⟨Z883,Z1729,(R (R Z2565 u58 58) u178 178),Z3611⟩⟩,⟨⟨⟨Z141,Z3967,Z141,Z141⟩,(R u85 Z1068 85),(R u37 Z1972 37),(R u56 Z2811 56)⟩,⟨⟨(R u65 Z447 65),Z4059,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1254 57),(R u108 Z2255 108),Z3052⟩,⟨⟨Z647,Z4147,Z647,Z647⟩,(R u94 Z1544 94),Z2388,Z3359⟩,⟨Z925,Z1784,(R (R Z2615 u59 59) u179 179),Z3666⟩⟩,⟨⟨⟨Z186,Z3990,Z186,Z186⟩,(R u94 (R u85 Z1110 85) 94),(R u56 Z2031 56),(R u56 Z2871 56)⟩,⟨⟨Z495,Z4090,Z495,Z495⟩,(R u94 Z1331 94),(R u37 Z2281 37),Z3155⟩,⟨(R Z719 u80 80),(R u96 Z1580 96),Z2421,Z3445⟩,⟨Z957,(R u108 Z1859 108),(R u56 Z2648 56),Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z969,(R u37 Z1875 37),Z2656⟩,⟨⟨(R Z272 u5 5),Z4001,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1131 21),Z2050,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨(R u76 Z500 76),Z4099,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1353,(R u37 Z2296 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z731,(R u96 Z1586 96),Z2429,Z3470⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3911,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1007,Z1905,(R Z2696 u120 120)⟩,⟨⟨Z344,Z4028,Z344,Z344⟩,(R u85 Z1168 85),Z2117,(R u121 Z2938 121)⟩,⟨⟨(R u76 Z542 76),Z4116,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1398,Z2343,Z3258⟩,⟨Z781,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2511,Z3521⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3953,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1041 u92 92),(R u101 Z1939 101),(R u56 Z2768 56)⟩,⟨⟨(R Z403 u80 80),Z4047,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u96 Z1219 96),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2982 121)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4134,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R u96 (R u94 Z1529 94) 96),Z2374,Z3319⟩,⟨Z899,Z1752,Z2589,Z3639⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3972,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1080 21),(R u101 Z1987 101),Z2824⟩,⟨⟨Z469,(R Z4079 u36 36),Z469,Z469⟩,(R u121 Z1274 121),(R u108 Z2260 108),(R u57 Z3111 57)⟩,⟨⟨(R Z669 u69 69),Z4153,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1566,Z2394,Z3385⟩,⟨(R Z930 u81 81),Z1799,Z2627,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3872,(R u65 Z25 65),(R u65 Z25 65)⟩,Z979,(R u37 Z1885 37),(R u56 Z2665 56)⟩,⟨⟨Z288,Z4013,Z288,Z288⟩,(R u21 Z1141 21),(R Z2063 u120 120),(R u57 Z2926 57)⟩,⟨⟨Z510,(R Z4103 u36 36),Z510,Z510⟩,(R (R Z1364 u59 59) u155 155),(R u101 Z2317 101),(R u94 Z3199 94)⟩,⟨Z739,Z1591,Z2444,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3917,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1014 u148 148),(R u37 Z1910 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z352 u69 69),Z4033,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1180,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨⟨(R u76 Z546 76),Z4121,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u21 Z1461 21),Z2347,Z3262⟩,⟨(R (R Z800 u12 12) u32 32),(R u37 (R u1 Z1677 1) 37),Z2547,Z3545⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3958,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1052 21),Z1958,Z2778⟩,⟨⟨(R u1 Z408 1),Z4052,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1231 u120 120),(R u108 Z2205 108),(R u121 Z3029 121)⟩,⟨⟨Z630,Z4139,Z630,Z630⟩,(R u96 (R u94 Z1537 94) 96),Z2379,Z3325⟩,⟨Z906,Z1757,Z2593,Z3645⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3976,(R u76 Z178 76),(R u76 Z178 76)⟩,(R (R Z1102 u30 30) u150 150),(R u101 Z1997 101),Z2851⟩,⟨⟨Z479,Z4083,Z479,Z479⟩,(R (R (R Z1310 u30 30) u58 58) u154 154),(R u108 Z2266 108),(R u57 Z3124 57)⟩,⟨⟨Z678,Z4159,Z678,Z678⟩,Z1572,Z2401,Z3420⟩,⟨Z941,Z1811,Z2641,Z3754⟩⟩⟩,⟨⟨⟨⟨Z35,Z3901,Z35,Z35⟩,(R Z983 u81 81),(R u101 Z1891 101),Z2681⟩,⟨⟨(R Z323 u5 5),Z4020,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1145 21),(R u57 Z2074 57),(R u121 Z2930 121)⟩,⟨⟨Z529,(R Z4107 u36 36),Z529,Z529⟩,Z1387,Z2330,Z3225⟩,⟨(R Z745 u143 143),Z1597,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3496⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3944,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1022,(R u37 Z1914 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z371,(R Z4038 u36 36),Z371,Z371⟩,(R u56 Z1192 56),Z2168,(R u121 Z2973 121)⟩,⟨⟨Z554,Z4125,Z554,Z554⟩,(R (R Z1470 u30 30) u157 157),Z2359,(R u96 Z3297 96)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1703 65) 101),Z2560,Z3608⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3963,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1062 85),(R u37 Z1969 37),(R Z2802 u120 120)⟩,⟨⟨(R Z429 u137 137),Z4056,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 Z1245 57),(R u108 Z2251 108),(R u121 Z3039 121)⟩,⟨⟨(R Z643 u5 5),Z4143,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u96 (R u94 Z1541 94) 96),Z2385,Z3351⟩,⟨Z922,Z1762,Z2606,Z3661⟩⟩,⟨⟨⟨Z183,Z3981,Z183,Z183⟩,(R u94 (R u85 Z1107 85) 94),Z2011,(R u56 Z2860 56)⟩,⟨⟨(R u76 Z488 76),Z4087,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R (R Z1314 u30 30) u58 58) u154 154),(R u108 Z2270 108),(R u121 Z3138 121)⟩,⟨⟨(R (R Z695 u30 30) u142 142),Z4166,(R (R Z695 u30 30) u142 142),(R (R Z695 u30 30) u142 142)⟩,(R Z1576 u32 32),Z2417,Z3428⟩,⟨Z946,(R u108 Z1852 108),Z2645,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3907,(R u1 Z42 1),(R u1 Z42 1)⟩,Z990,(R u101 Z1896 101),Z2688⟩,⟨⟨Z334,Z4024,Z334,Z334⟩,(R u85 Z1158 85),(R u121 Z2100 121),(R u121 Z2934 121)⟩,⟨⟨(R Z533 u12 12),(R Z4112 u36 36),(R Z533 u12 12),(R Z533 u12 12)⟩,(R Z1391 u92 92),Z2336,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z773 u80 80),(R u96 (R u94 Z1634 94) 96),(R u108 Z2467 108),Z3505⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3949 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1036 u92 92),(R u101 Z1935 101),Z2753⟩,⟨⟨Z385,Z4042,Z385,Z385⟩,(R Z1203 u32 32),Z2188,(R u121 Z2978 121)⟩,⟨⟨Z564,Z4130,Z564,Z564⟩,(R u94 (R u85 Z1482 85) 94),Z2367,(R u96 Z3309 96)⟩,⟨Z894,Z1732,(R (R Z2567 u58 58) u178 178),Z3612⟩⟩,⟨⟨⟨Z147,Z3968,Z147,Z147⟩,(R u85 Z1073 85),(R u37 Z1973 37),(R u56 Z2812 56)⟩,⟨⟨Z455,Z4060,Z455,Z455⟩,Z1256,(R u108 (R u76 Z2256 76) 108),(R u108 Z3090 108)⟩,⟨⟨Z648,Z4148,Z648,Z648⟩,(R u94 Z1545 94),Z2389,Z3372⟩,⟨Z926,Z1785,(R (R Z2616 u59 59) u179 179),Z3668⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z3993 u36 36),(R u76 Z187 76),(R u76 Z187 76)⟩,(R u94 (R u85 Z1111 85) 94),(R Z2033 u36 36),(R u56 Z2875 56)⟩,⟨⟨(R u76 Z496 76),Z4092,(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1338 u92 92),(R u37 Z2284 37),Z3158⟩,⟨Z724,(R u96 Z1582 96),Z2424,Z3446⟩,⟨Z959,(R u108 Z1861 108),Z2649,Z3816⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
