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
private def s704602 : Store4 := (node (node (node (node (node (lf 57349) (lf 68726792429613) (lf 57349) (lf 57349)) (node (lf 55528894308389) (lf 3178761) (lf 55528894308389) (lf 55528894308389)) (node (lf 16376045716) (lf 3277179) (lf 16376045716) (lf 16376045716)) (lf 5302181903)) (node (node (lf 4765048839) (lf 811059) (lf 4765048839) (lf 4765048839)) (node (lf 3837138962656239321096) (lf 3326241) (lf 3837138962656239321096) (lf 3837138962656239321096)) (node (lf 8254906427) (lf 138549069316126) (lf 8254906427) (lf 8254906427)) (lf 549490837760466970)) (node (node (lf 1946329107) (lf 8523833403) (lf 1946329107) (lf 1946329107)) (node (lf 3288719399) (lf 3195197) (lf 3288719399) (lf 3288719399)) (node (lf 69823216705591) (lf 125356540198966) (lf 69823216705591) (lf 69823216705591)) (lf 6376087583)) (node (node (lf 10404368998033204142098) (lf 9445881521099734106302) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3691421747) (lf 3195211) (lf 3691421747) (lf 3691421747)) (lf 1459221259950268420) (lf 468429893160960036))) (node (node (node (lf 1409359877) (lf 8523735087) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927599370608644) (lf 3227925) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 252231819058266134) (lf 1277980) (lf 252231819058266134) (lf 252231819058266134)) (lf 663569)) (node (node (lf 1384585) (lf 2056439) (lf 1384585) (lf 1384585)) (node (lf 15570641032) (lf 3309861) (lf 15570641032) (lf 15570641032)) (node (lf 68723570860085) (lf 1490998) (lf 68723570860085) (lf 68723570860085)) (lf 6241869853)) (node (node (lf 3556941829) (lf 68727664902236) (lf 3556941829) (lf 3556941829)) (node (lf 4228243495) (lf 3309887) (lf 4228243495) (lf 4228243495)) (lf 69823216607263) (lf 6376005665)) (node (node (lf 33537319477269) (lf 9408965512754617893054) (lf 33537319477269) (lf 33537319477269)) (node (lf 3691405331) (lf 3318163) (lf 3691405331) (lf 3691405331)) (lf 647245) (lf 495453140528414758))) (node (node (node (lf 4630683653) (lf 7449976881) (lf 4630683653) (lf 4630683653)) (node (lf 56628540153895) (lf 3293463) (lf 56628540153895) (lf 56628540153895)) (node (lf 135252682399894) (lf 125354795368476) (lf 135252682399894) (lf 135252682399894)) (lf 557076)) (node (node (lf 2951695233922430500872) (lf 17114783975) (lf 2951695233922430500872) (lf 2951695233922430500872)) (node (lf 163831125229612) (lf 3227943) (lf 163831125229612) (lf 163831125229612)) (node (lf 11658617006051033448476) (lf 2080894) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 8389369933)) (node (node (lf 2080563219) (lf 9445872513900345131196) (lf 2080563219) (lf 2080563219)) (node (lf 1450033) (lf 3227973) (lf 1450033) (lf 1450033)) (lf 17114325175) (lf 6308888608)) (node (node (lf 3468267126628559306766) (lf 3195139) (lf 3468267126628559306766) (lf 3468267126628559306766)) (node (lf 33538661720085) (lf 3309933) (lf 33538661720085) (lf 33538661720085)) (lf 5436448837) (lf 7047274597))) (node (node (node (lf 1543626759) (lf 60480119504944) (lf 1543626759) (lf 1543626759)) (node (lf 26940786663461) (lf 3326235) (lf 26940786663461) (lf 26940786663461)) (node (lf 3825639465) (lf 1294366) (lf 3825639465) (lf 3825639465)) (lf 573462)) (node (node (lf 1812127763) (lf 8523849851) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 3244331) (lf 4094009381) (lf 4094009381)) (node (lf 16980091061) (lf 125356405981236) (lf 16980091061) (lf 16980091061)) (lf 778319)) (node (node (lf 3691175943) (lf 9445872510601273245884) (lf 3691175943) (lf 3691175943)) (node (lf 26941055115281) (lf 3211591) (lf 26941055115281) (lf 26941055115281)) (lf 17181425852) (lf 59930162520133)) (node (node (lf 1297054836638056464) (lf 3293443) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 270246767524872212) (lf 3309935) (lf 270246767524872212) (lf 270246767524872212)) (lf 5436465223) (lf 1941613)))) (node (node (node (node (lf 155653) (lf 13429788191944442740780) (lf 155653) (lf 155653)) (node (lf 55528088969221) (lf 3326217) (lf 55528088969221) (lf 55528088969221)) (node (lf 34638307581975) (lf 3342715) (lf 34638307581975) (lf 34638307581975)) (lf 7449862223)) (node (node (lf 1188959098322862084) (lf 8188084274) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3837174991453258285064) (lf 3178789) (lf 3837174991453258285064) (lf 3837174991453258285064)) (node (lf 8254873627) (lf 139648580960286) (lf 8254873627) (lf 8254873627)) (lf 1810525)) (node (node (lf 3556941843) (lf 13946306041455445753914) (lf 3556941843) (lf 3556941843)) (node (lf 4228259887) (lf 3244349) (lf 4228259887) (lf 4228259887)) (node (lf 69823216705567) (lf 138550679928886) (lf 69823216705567) (lf 69823216705567)) (lf 8523604047)) (node (node (lf 10404369013426501156891) (lf 9445881521099733975230) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3959857203) (lf 3244363) (lf 3959857203) (lf 3959857203)) (lf 6912860231) (lf 486445941139210276))) (node (node (node (lf 4630585349) (lf 69826438291535) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 3211543) (lf 30239724216359) (lf 30239724216359)) (node (lf 279253966913847318) (lf 92369446043676) (lf 279253966913847318) (lf 279253966913847318)) (lf 6241689621)) (node (node (lf 9887797121271134789636) (lf 16980549861) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 385069) (lf 3326245) (lf 385069) (lf 385069)) (node (lf 68723570860061) (lf 1867876) (lf 68723570860061) (lf 68723570860061)) (lf 761933)) (node (node (lf 10182836931262867980292) (lf 68727664771132) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3154436111) (lf 3326271) (lf 3154436111) (lf 3154436111)) (lf 11732412989545260630046) (lf 6308986960)) (node (node (lf 33537050976269) (lf 17249067261) (lf 33537050976269) (lf 33537050976269)) (node (lf 1482805) (lf 3162467) (lf 1482805) (lf 1482805)) (lf 745549) (lf 468430992672604198))) (node (node (node (lf 4630814725) (lf 7315529777) (lf 4630814725) (lf 4630814725)) (node (lf 56627600613383) (lf 3326231) (lf 56627600613383) (lf 56627600613383)) (node (lf 16510279830) (lf 126454307012636) (lf 16510279830) (lf 16510279830)) (lf 6375923735)) (node (node (lf 2951695242168969052172) (lf 17114783927) (lf 2951695242168969052172) (lf 2951695242168969052172)) (node (lf 3288703013) (lf 3260711) (lf 3288703013) (lf 3288703013)) (node (lf 11658900734477227884572) (lf 98967321215016) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 8389369885)) (node (node (lf 3691175955) (lf 9445872513900345000124) (lf 3691175955) (lf 3691175955)) (node (lf 26941189333009) (lf 3260741) (lf 26941189333009) (lf 26941189333009)) (lf 17114325151) (lf 6174670880)) (node (node (lf 2214846493) (lf 3227907) (lf 2214846493) (lf 2214846493)) (node (lf 270246767524986916) (lf 3342701) (lf 270246767524986916) (lf 270246767524986916)) (lf 6241755205) (lf 57731273498665))) (node (node (node (lf 4764852231) (lf 59380607877168) (lf 4764852231) (lf 4764852231)) (node (lf 22542605918217) (lf 3178785) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228358203) (lf 92369580261406) (lf 4228358203) (lf 4228358203)) (lf 6376104027)) (node (node (lf 3422740499) (lf 8389615707) (lf 3422740499) (lf 3422740499)) (node (lf 3020201997) (lf 3309867) (lf 3020201997) (lf 3020201997)) (node (lf 16980091037) (lf 126455917625396) (lf 16980091037) (lf 16980091037)) (lf 1040479)) (node (node (lf 10256632915856606773254) (lf 69827176546398) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3288703017) (lf 3227975) (lf 3288703017) (lf 3288703017)) (lf 140750240579760) (lf 55531981545509)) (node (node (lf 29140078370853) (lf 3318163) (lf 29140078370853) (lf 29140078370853)) (node (lf 12617949332) (lf 3252619) (lf 12617949332) (lf 12617949332)) (lf 6376005711) (lf 8389501029)))) (node (node (node (node (lf 155655) (lf 1957999) (lf 155655) (lf 155655)) (node (lf 10773132750418941878276) (lf 3244301) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 279253966913945638) (lf 92368640737296) (lf 279253966913945638) (lf 279253966913945638)) (lf 6375989263)) (node (node (lf 1188972292462395396) (lf 2023669) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3837174995301750325256) (lf 3195173) (lf 3837174995301750325256) (lf 3837174995301750325256)) (node (lf 4501284810151336230938) (lf 1376296) (lf 4501284810151336230938) (lf 4501284810151336230938)) (lf 761947)) (node (node (lf 1946329093) (lf 17114833147) (lf 1946329093) (lf 1946329093)) (node (lf 3288719375) (lf 3277117) (lf 3288719375) (lf 3288719375)) (node (lf 69823216672815) (lf 139650191573046) (lf 69823216672815) (lf 69823216672815)) (lf 6375989279)) (node (node (lf 10404369013426366930962) (lf 9445881521099197104318) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 3557187603) (lf 3293515) (lf 3557187603) (lf 3557187603)) (lf 6912794631) (lf 56631493189671))) (node (node (node (lf 1409392645) (lf 69826438291503) (lf 1409392645) (lf 1409392645)) (node (lf 56628003282983) (lf 3227927) (lf 56628003282983) (lf 56628003282983)) (node (lf 12752183446) (lf 98966515908636) (lf 12752183446) (lf 12752183446)) (lf 753732)) (node (node (lf 1187857) (lf 16980549813) (lf 1187857) (lf 1187857)) (node (lf 483373) (lf 3162407) (lf 483373) (lf 483373)) (node (lf 68723570810925) (lf 1884262) (lf 68723570810925) (lf 68723570810925)) (lf 1024093)) (node (node (lf 12147990677) (lf 563017030879117372) (lf 12147990677) (lf 12147990677)) (node (lf 7449468967) (lf 3350935) (lf 7449468967) (lf 7449468967)) (lf 11732696719070832476190) (lf 51683221176352)) (node (node (lf 34636831121431) (lf 3162371) (lf 34636831121431) (lf 34636831121431)) (node (lf 33538661834773) (lf 3195235) (lf 33538661834773) (lf 33538661834773)) (lf 745551) (lf 495453140528185382))) (node (node (node (lf 1543577607) (lf 60480388137040) (lf 1543577607) (lf 1543577607)) (node (lf 10847144912193109417990) (lf 3195163) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 3825655861) (lf 138548935098396) (lf 3825655861) (lf 3825655861)) (lf 770118)) (node (node (lf 1543675923) (lf 16577781943) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 3162411) (lf 4094042157) (lf 4094042157)) (node (lf 11658900734476825231388) (lf 138549740404776) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 1826911)) (node (node (lf 2080563207) (lf 9445872513899808129212) (lf 2080563207) (lf 2080563207)) (node (lf 3288719401) (lf 3293509) (lf 3288719401) (lf 3288719401)) (lf 140200551833759) (lf 6913040483)) (node (node (lf 2214846481) (lf 3252619) (lf 2214846481) (lf 2214846481)) (node (lf 270246767524986900) (lf 3211631) (lf 270246767524986900) (lf 270246767524986900)) (lf 7315497029) (lf 7047274537))) (node (node (node (lf 2617434119) (lf 1007715) (lf 2617434119) (lf 2617434119)) (node (lf 31339370061863) (lf 3211553) (lf 31339370061863) (lf 31339370061863)) (node (lf 8254890043) (lf 98966650126366) (lf 8254890043) (lf 8254890043)) (lf 8255152219)) (node (node (lf 225194276496244755) (lf 8389615675) (lf 225194276496244755) (lf 225194276496244755)) (node (lf 4094009357) (lf 3326251) (lf 4094009357) (lf 4094009357)) (node (lf 139100905971869) (lf 138550545711156) (lf 139100905971869) (lf 139100905971869)) (lf 778271)) (node (node (lf 12282224791) (lf 69827176415294) (lf 12282224791) (lf 12282224791)) (node (lf 3288670225) (lf 3342663) (lf 3288670225) (lf 3288670225)) (lf 6778626117) (lf 59930162274341)) (node (node (lf 55528357437477) (lf 3326211) (lf 55528357437477) (lf 55528357437477)) (node (lf 16376103093) (lf 3187075) (lf 16376103093) (lf 16376103093)) (lf 6375989319) (lf 7315693613)))) (node (node (node (node (lf 141838207991812) (lf 8523735143) (lf 141838207991812) (lf 141838207991812)) (node (lf 10773348923201055662084) (lf 3178773) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 279253966913945622) (lf 98965710602256) (lf 279253966913945622) (lf 279253966913945622)) (lf 663629)) (node (node (lf 1187977) (lf 2056437) (lf 1187977) (lf 1187977)) (node (lf 3837174995301750308872) (lf 3227941) (lf 3837174995301750308872) (lf 3837174995301750308872)) (node (lf 1548349) (lf 1474612) (lf 1548349) (lf 1548349)) (lf 8389369947)) (node (node (lf 3557007381) (lf 2072701) (lf 3557007381) (lf 3557007381)) (node (lf 7449485359) (lf 3326269) (lf 7449485359) (lf 7449485359)) (node (lf 69823216672799) (lf 139654889193596) (lf 69823216672799) (lf 69823216672799)) (lf 6376104017)) (node (node (lf 33537051025429) (lf 9445881518900173848766) (lf 33537051025429) (lf 33537051025429)) (node (lf 3959873587) (lf 3342667) (lf 3959873587) (lf 3959873587)) (lf 1468229558850871302) (lf 61029808136231))) (node (node (node (lf 2483200005) (lf 13503584176538181550126) (lf 2483200005) (lf 2483200005)) (node (lf 30239321546759) (lf 3277079) (lf 30239321546759) (lf 30239321546759)) (node (lf 16510337207) (lf 100066027552796) (lf 16510337207) (lf 16510337207)) (lf 753684)) (node (node (lf 1771031555610981269512) (lf 16443547829) (lf 1771031555610981269512) (lf 1771031555610981269512)) (node (lf 483375) (lf 3211559) (lf 483375) (lf 483375)) (node (lf 68723570745373) (lf 2064508) (lf 68723570745373) (lf 68723570745373)) (lf 761885)) (node (node (lf 1237015) (lf 68726725247036) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 3178821) (lf 7449600047) (lf 7449600047)) (lf 12819292319) (lf 6308986912)) (node (node (lf 34636696838159) (lf 3187075) (lf 34636696838159) (lf 34636696838159)) (node (lf 29140480991253) (lf 3309923) (lf 29140480991253) (lf 29140480991253)) (lf 181425459019852) (lf 1908841))) (node (node (node (lf 4764803079) (lf 60480388137008) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 3244315) (lf 1384489) (lf 1384489)) (node (lf 3825655849) (lf 139648446742556) (lf 3825655849) (lf 3825655849)) (lf 770070)) (node (node (lf 3422724115) (lf 2056315) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 3195179) (lf 7315267629) (lf 7315267629)) (node (lf 12685058205) (lf 100067638165556) (lf 12685058205) (lf 12685058205)) (lf 778331)) (node (node (lf 3691241495) (lf 9335178535360133824700) (lf 3691241495) (lf 3691241495)) (node (lf 3288719377) (lf 3342661) (lf 3288719377) (lf 3288719377)) (lf 12752224432) (lf 194620404039779)) (node (node (lf 2214830097) (lf 3260675) (lf 2214830097) (lf 2214830097)) (node (lf 252230719546621972) (lf 3285391) (lf 252230719546621972) (lf 252230719546621972)) (lf 7315628109) (lf 860201))) (node (node (node (lf 4764917767) (lf 1007667) (lf 4764917767) (lf 4764917767)) (node (lf 3837174995301750325284) (lf 3244321) (lf 3837174995301750325284) (lf 3837174995301750325284)) (node (lf 4228341787) (lf 100066161770526) (lf 4228341787) (lf 4228341787)) (lf 8255168603)) (node (node (lf 1220629) (lf 8523833435) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 3178813) (lf 7315365933) (lf 7315365933)) (node (lf 1564735) (lf 139650057355316) (lf 1564735) (lf 1564735)) (lf 8523604059)) (node (node (lf 10067542152) (lf 69826371108926) (lf 10067542152) (lf 10067542152)) (node (lf 11879645328) (lf 3162443) (lf 11879645328) (lf 11879645328)) (lf 6778560517) (lf 486445941139456036)) (node (node (lf 29139809902597) (lf 3350935) (lf 29139809902597) (lf 29139809902597)) (node (lf 134153036538004) (lf 3219847) (lf 134153036538004) (lf 134153036538004)) (lf 7449731143) (lf 8389501005)))))
set_option maxRecDepth 65536 in
private def p704602 : Prog := (q (q (q (q (q (q (q (q (w 0xd260b181b90329 0x9521a5c23904b9 0x3fa113c259044e 0x22c0824255826e) (w 0xae404380b1028a 0x9cc13782750546 0x41a043c00704da 0xaca12cc05701c2)) (q (w 0x9ac12942b385ee 0x4e4116834d848a 0xd460aa810c869f 0x9421a9c11501ed) (w 0xbfc14a4251848a 0xd56145805a852b 0xa421a9c0e106a5 0xba4172427b84f6))) (q (q (w 0xa46058816f0576 0xaf21abc1810329 0x44215ec0b104fe 0xbec14643598466) (w 0xa4e13f8292851b 0x2c209ec13d01fd 0x8b409e42bb8576 0xae417d8272827b)) (q (w 0xbec171435b800e 0xd7e070810486bb 0x9f21b0c08103c1 0x20404f427d84fe) (w 0xd8e023818e84ff 0x9cc0034365835e 0x5d4124427384ea 0xd6e1ad80b084eb)))) (q (q (q (w 0x5ba15cc2b90161 0x9b400342e385c6 0x49c0ab426d84de 0x6bc0e7426f81a2) (w 0x986122826086cf 0x77a1b4c1fb049d 0x96a1b5c0f70442 0x6cc0c7436d840e)) (q (w 0xdc60ea81e886df 0xa421b9c207042d 0x96a105c20b041a 0x54408743758472) (w 0x9f4003410f8466 0xdde0d3818c84fb 0x4321bcc2350221 0x9a21bdc25f027e))) (q (q (w 0x7540f54269840a 0xd660a8835883d7 0x9721bec04706dd 0x45c19b437f827e) (w 0xd7416843818232 0x7fc1aec16102de 0x1741a8438383f6 0x994114826686a3)) (q (w 0x956026825484cb 0x1a133c1c306ad 0x9c4003427984f2 0x1e13b800684e3) (w 0x2c213bc2b50161 0xb7c0b740b1856e 0xade170816e856b 0x5ba16fc2e502dd))))) (q (q (q (q (w 0xbb40eb416f85ce 0xb9617781d685c3 0x90a0ebc2eb03ad 0xc0c12142e78602) (w 0xab617e82ac8487 0xad213bc2fd04ed 0xbf40eb42b585fa 0xa9617f82a483af)) (q (w 0x9c2160c2ff0581 0xbfc058427185fe 0xade17f82b68163 0xa22170c2ff05c1) (w 0xbec153428985f6 0xac617d82b0854f 0xb6a168c2fb05a1 0xbdc16942db85f6))) (q (q (w 0x1e17b800685a7 0x9e216ac2e905a9 0xba416f427985d2 0xb2e16682ca85bf) (w 0xa62155c2cd0555 0xb341414299859a 0xb1e16682c68507 0xdaa150c2cd0541)) (q (w 0x81c1bd42cd8102 0x51c08a825885d3 0x45407080f4828f 0x2dc0ba829084b3) (w 0x922175c1df03c2 0xd6a176c1df043a 0x98a177c08d0126 0x2440f442f7848a)))) (q (q (q (w 0x18217dc1d5040e 0x2441b840398072 0xb7c178820280c3 0x41e074810685e3) (w 0xc7a17ec1a50319 0xc8a17fc34502a6 0xbfe17f814f02a2 0x74a180c26b05ed)) (q (w 0x50c12e4187830e 0x9dc15f81308287 0x6b41764303823a 0xc0c12442ed83f6) (w 0x8f41254303849e 0x31c12f431f8256 0x9ac12843578186 0xd6e00881e284a3))) (q (q (w 0x6321b5c0b5049d 0x3041b8437b82ba 0x7540ef4385818e 0x4e409b8314870f) (w 0x8b409c80fe8713 0xe2e090814c81ff 0x3f21adc08306b5 0x78a1c6c22d0272)) (q (w 0x28a0f1c17302ee 0x2dc1b5438f801e 0xe4609c832e86d7 0x92a1c9c1710319) (w 0x19c0d043958476 0x68612a830880cf 0x65a130c26b04c1 0xb3c0b0439780ae)))))) (q (q (q (q (q (w 0x904148439984da 0x97c12e817f0412 0x90412e4209832a 0xe760a981588737) (w 0x63a1cfc0d1042d 0x4ec11343a18336 0x8ac09d8252844f 0x6b40c643a384d6)) (q (w 0x4061178100874b 0xe9e0bb819b02dd 0xea6021804904f9 0x662013c02700bd) (w 0xeae02c81090042 0x8a1d6c17902cd 0x6b40c742838506 0x8c61188262875f))) (q (q (w 0x17a0acc13b02b1 0x1e40e842638052 0x61e0d581868763 0x4cc0b082d30589) (w 0xb4e11f8222858b 0xbea0f5c1f103d5 0x7c41c341f583ea 0xbee0d8837a83e3)) (q (w 0x18207ec22501f9 0x6c41c9406183e6 0x6940d5816e83e7 0xd860ea8360870f) (w 0x8c6122826b0461 0xc82113c26b044d 0xd461a1834706a2 0xe641bbc37702dd)))) (q (q (q (w 0x3a4084439384fa 0x9d40c640e980a6 0x33410741098362 0x9b4143804a84eb) (w 0xed605980888767 0xc8a1dbc07703a5 0xeca191c1bd0376 0xbc21dcc05300b2)) (q (w 0xbc610a8219016e 0xa021ddc2dd02cd 0x70c12f43bd84da 0xb9c0dd825e877f) (w 0x9f40b742e78446 0xd521e1c1790783 0xd41d9435584e2 0x6e40db82e2878b))) (q (q (w 0xf2611a8112878f 0xf2e17182db02cd 0x4121e6c117013d 0x2921e7c0e10122) (w 0xeea1e8c1170122 0x64c08543d384fa 0x2fc0ef419383d6 0x1fc05343d58172)) (q (w 0x8e1de802287af 0xef60b280590331 0x786041815f03c1 0x24e049816503d5) (w 0x59611d819b0491 0x98a031c11f00c5 0x8740f4411f809a 0x3ca0f4c20706da))))) (q (q (q (q (w 0x8620f5c35f0132 0x84052420782fe 0x81a1b6c167002e 0x7c1e2420782f2) (w 0xf6e0cb819507b3 0x20e0048083014d 0x7ce0f981ff0435 0x7fe16b816106ed)) (q (w 0xdc404f807d0415 0xe560d3839486ef 0xf0604880e90781 0xd6618b8359061d) (w 0x28c05380c10129 0x8601080a287bb 0x252118c1530461 0xed404480a50156))) (q (q (w 0xed4051408987ba 0xf4c154809107a2 0xed405240ab84f2 0xdac18143b58146) (w 0x5321efc21b01aa 0x2c1cc40cf819e 0x8e4084816e87c3 0x27a084c1bf0386)) (q (w 0x4dc07d41c380fa 0x13409e4137809a 0xe6400980a2809b 0x22209ec3e10122) (w 0xb3c16b82ad0556 0x36c104408982c2 0xaa416a81608413 0x58c04682908473)))) (q (q (q (w 0x136026831682c7 0x5fc0518103077d 0xf841cc83cb0026 0x4f600f8053027a) (w 0x584044828305ad 0xddc03e82ea8113 0x7540f3820d0416 0x97c046814a8417)) (q (w 0x88c120820b06e2 0x9f40ea803b00a2 0x7c1c383cb0596 0xde4189403b834a) (w 0xefc09f8137061e 0x13c01d834902fe 0x70a046c1af032a 0x40c0ab82b901a2))) (q (q (w 0xefc09f8141028a 0x9f4139838702fe 0x7c1c4808d00a6 0x2360d781ad032a) (w 0xefc11a813f0221 0xec1a4817f0676 0xee0ca804f066e 0xae403e80d90799)) (q (w 0x1e40a081450206 0x5e40bf81d1077e 0x9f41398387053e 0x23401d839700a6) (w 0x6bc0cb8195003e 0x2360a881108077 0x4dc18a834f062d 0x5e40bf82148387))))))) (q (q (q (q (q (q (w 0xcdc029827d070e 0x94c0fc8225011a 0x91413582270276 0x70c19e833f061a) (w 0x68c027815f0076 0x65c0ca801f02e6 0x55a01dc1af035a 0xefc016813f01be)) (q (w 0xd741a4817f0112 0xb60ca813d003e 0x97c0bf81e70795 0x28c0688157027e) (w 0xb40058013014e 0xb60ca801f0712 0x14418e814f0219 0x65400f804f0732))) (q (q (w 0x55c09f82088113 0x2c00980a701a2 0xc3419b813b0112 0x65409e802d067a) (w 0x6b40d181c2805b 0x9141d14089835e 0x23619f8339061a 0xec0168089067a)) (q (w 0x6940b981a3032e 0x63c0c881af035a 0x4dc1c68314805b 0xe1a01dc1af035a) (w 0xc740bf805104fa 0x7c09f814f04be 0xba410383ca80a3 0x4ec028815701a2)))) (q (q (q (w 0xec19e830d0702 0x6440ca815f003e 0x6ac0d28197009e 0xee01681af035a) (w 0xe04135815102b1 0x70c19e833f061a 0x6b40d7803b00a3 0xee0c7802d0346)) (q (w 0x682044c1370621 0x95418a40df845a 0x6bc04480df045e 0x442044c03b035a) (w 0x37e114823706fe 0xcec1b9809d03d1 0x95c0fc8113046a 0xd3419f838101be))) (q (q (w 0x4ec0cb804f0456 0x22419e8339061a 0xb40d181ad035e 0xe3a016c18f0076) (w 0x3c053403b8012 0x4dc18a40898012 0x34e06982b8813b 0x37e03d80b501f1)) (q (w 0xae2088c2410285 0x5ba089c0df06ae 0x97c12e817f047e 0x8841ea83e0826f) (w 0x1ec07b80f9014e 0x44c09b81490572 0x2041cc41138222 0x65400f805306a6))))) (q (q (q (q (w 0x63c0c88173032e 0x4fe10980a6827b 0x4f61a9807f0279 0x63c0c881730225) (w 0x65400f827d04e6 0x65400f8355032e 0xcc0114113832e 0x50e0a0839a8067)) (q (w 0x21e070807b010d 0x57c07b80e50225 0x21a0a7c1910102 0x6a409940878102) (w 0xf740f3816306ea 0xae413b82b1057e 0x29c07180c101be 0x2c07b80f90146))) (q (q (w 0x65c0ca801f00fe 0x55e0c7819102e6 0xd2c09681450571 0x114039835482b3) (w 0xf720d0c03506ce 0xa3c15b82b30692 0xac41ee41a98516 0x58e05182b902c6)) (q (w 0x4dc0bc806d03a1 0x44406d816283d3 0xd5c0d581a900b6 0x3c044818d05fa) (w 0x6841ed80090022 0x65c01a8195003e 0xe640fa83ac8353 0xb740c681cb02e2)))) (q (q (q (w 0x7c1e2827d035e 0x6a40cb8035032a 0x90406d82bc83eb 0x40c0d5825d026e) (w 0x224051818d06ae 0x7d40048011001e 0x6540cb802d0352 0x6a61a4835c8113)) (q (w 0x7d6120811b04b9 0x44c07280f5058a 0x6441b2807f00f6 0x63c0d6814f0356) (w 0x3940ab8112829f 0xe1a089c14f01ee 0x4da0a7c1ab03d2 0x73c0e5806d02e2))) (q (q (w 0xea41aa814f031a 0x7c08980490086 0x27a089c197032a 0x55e0818133016a) (w 0xf3c12f817f07a5 0x21c079815902ae 0x12413982c30286 0x44c0708053027a)) (q (w 0x65400f808906ca 0xa4c1c34087832e 0x44412d805b02fe 0xc2044c01f0482) (w 0xa7c0a5807906ae 0x74413d828d0592 0x4dc0bc818100b6 0x6ac00f8387029e)))))) (q (q (q (q (q (w 0x3fc18341118112 0x27419e4113804e 0xd5c06680a0813b 0x59c0f380a0819b) (w 0x33415d811301b2 0x36401740a184be 0x524036806f0576 0xb7c15b82d90142)) (q (w 0x742037c01f009e 0x44c037807502f2 0x444149805b013a 0xbf40d581ad0112) (w 0x44006800f031a 0xfc01a83b30012 0x46408b802d0342 0x13c0ca801f010e))) (q (q (w 0x4ec187400d832e 0x36c06a82b880df 0x2260bb8202810f 0x2860d881a705c5) (w 0x28a066c0d901a5 0xae406680c10046 0x8c1ee40d384e6 0x8f4095824c81b3)) (q (w 0x32406580708223 0x31406180708193 0x292062c0c9013e 0x34c04f40338066) (w 0x79404f40c985de 0x4cc12180b50446 0x9cc16180c9025a 0x6440b983988197)))) (q (q (q (w 0x4741214113831e 0x1fc1a9412b833a 0x5d4127413d8092 0x2841c9818d0287) (w 0x30c15c40a184e6 0x41409082228293 0x39c04c81db0297 0xe5411d80668133)) (q (w 0x2640f840678366 0xe1406d82110572 0x9cc08b83d300c2 0x36e10f82488133) (w 0x4d40924105820a 0xe641f083d6824b 0x88c0d482e4826b 0x1ec1638133023a))) (q (q (w 0x3d407b82d705aa 0xe00180e502c2 0x28c07180c102c5 0x1fc09e80df01ee) (w 0xc1cc83e1026a 0x65400f83650316 0x6ac0d28119032e 0x27c06280948007)) (q (w 0x19607180ef00ca 0x90c091812100e1 0xb9a032c0650446 0x29c04a80ef015e) (w 0x1b403a8023014a 0xa5c003835500ca 0xd413882af04e6 0x26c01883b080cb))))) (q (q (q (q (w 0x2b4079835f0056 0x88c121812b0242 0xb9403280e100ae 0xd240bc817f0302) (w 0xa7c14282790232 0x65400f803504e6 0x3bc06680d88057 0x9c4157827301c6)) (q (w 0x2b4044821480cb 0xbcc03282230486 0x19601a827905ca 0x90c095812103d5) (w 0xb9403280e10446 0xd240bc817f0056 0x1241d48279070e 0x6ac0018191006a))) (q (q (w 0x65400f8365034a 0x72a001c119032e 0xd4024839902e2 0x7c001818f031a) (w 0xe0068197032a 0xea40bc817103fd 0x63c0c681cb0092 0x65400f8003035a)) (q (w 0xd3c0264003832e 0x6b40d7809d011a 0xae001800d0346 0xe6403981710399) (w 0x7c008803506aa 0x73403b802280cb 0xe640b481710156 0x4400f83db00ca)))) (q (q (q (w 0x65c01a818d032a 0x1960158003005a 0x6340ca801107b1 0x3fc19f406d832e) (w 0x65400f81a080e3 0x1d60368073832e 0xb40158065022e 0xb0c09940038006)) (q (w 0x2fc07280e304e6 0x3dc07c81ad02be 0x4640c78191059a 0xf72015c08106ca) (w 0x374011807900ae 0x5e40bf81d10432 0xd940c5838706c2 0xabc139829f0752))) (q (q (w 0xac024804304e2 0x4640ca8197003e 0x4fc0f840658102 0x72c0c483ad0046) (w 0x10c024808100ca 0xc01583a905ba 0x4640cb8195003e 0xe601c81248057)) (q (w 0x70c04e8227067d 0xe4058406586b2 0x1e414e82950582 0x74403280570206) (w 0x8740fc80dd0426 0x28c06080b70442 0x3c04181e106b6 0x6940d783db0012)))))))) (q (q (q (q (q (q (q (w 0xb4001800d0346 0x260cb804f0056 0xeb4011809907a1 0x73c0e5807702f2) (w 0xf6c13e82dd00e6 0xc004818d02be 0x7c015802d006a 0xf0a004c197032a)) (q (w 0x1b40e5815f00ce 0x240d682fb031a 0x65c01a8195003e 0xe015802d0006) (w 0x260d181af00a1 0x1d2007c071068d 0xac016800d0012 0x1d2004c003022e))) (q (q (w 0xc08b8009035a 0x82001c02b005a 0x1540cc8009802e 0x7140e0816f0752) (w 0x7400a80a2801b 0xc02004c0090332 0x7e1a0823302a2 0x86119815105ed)) (q (w 0xc8c17f805d0219 0x7e41cf402b868a 0x814037825102b6 0xbfc18082650466) (w 0x7c115802d84d6 0xd941a881b50056 0x9a00fc003037a 0x6ec001402b80ba)))) (q (q (q (w 0x39413e401f803e 0xb3407b815f074e 0xe6040818f0322 0x5f40e283550331) (w 0x3dc01c815f01ca 0x32201cc0810322 0x88c0fe805181c6 0x5bc0ea81f1033e)) (q (w 0xd540cc817d07a6 0x10c024815d001a 0x20400480390752 0x78c1e340558232) (w 0x10c1398055031a 0x20400480390092 0x7e08c8003003e 0xd7201ec0530079))) (q (q (w 0x6441d081730372 0x1e202ac13d031e 0x5d40c3821b01ba 0xf1c1c3818d02e2) (w 0x9cc14d81bd0372 0x11c02183a904da 0xeac09e800300aa 0x7c02ac11901c2)) (q (w 0xf1c1c3837a80cb 0x10c1d482730372 0xeac032808106a6 0xc00f80e1027a) (w 0x5d41cc401f8232 0x3b410f818b049a 0x10c02480ef0012 0x1961d78119074a))))) (q (q (q (q (w 0xf4a033c0f1049d 0x66407881290196 0x5ac0de83550142 0xb5c084816102d2) (w 0x10c024837d0752 0x1b61d7811900ca 0x21a037c04906b9 0xb440eb8223047a)) (q (w 0x2940f68161059e 0x60c0cc8015003a 0x50c024806f02fa 0x1b400480f1072a) (w 0x7c1d780650316 0x662032c0030232 0xa3c0be81c500b6 0x1241d4800702de))) (q (q (w 0x1941d240078086 0x804028405b803e 0xf4c0ea81f10446 0xd540b6819f0332) (w 0x124021800d000e 0x20417d80090072 0x7c08c800300b6 0xd7a006c055000f)) (q (w 0xaec045827f0186 0x10c094812d04f2 0x34040835301e6 0x1c070813d0756) (w 0xed2003c119003e 0x66400a801d0472 0x41ae800102fa 0xbc40aa82688003)))) (q (q (q (w 0xcdc18e82450466 0xb4026400d867e 0x71c0d5800d045a 0x6e40da818f035e) (w 0x6ec0de8351036e 0xcda006c0070006 0xd7200ec33f0042 0x554180401f8022)) (q (w 0xcfc19b831d0466 0x3fc0dd81bd036a 0x9ac00e4021807e 0x841a8401d867e) (w 0xc00681bd0376 0x14c083400d800e 0x4c00580a28043 0xf4a005c0e904fa))) (q (q (w 0x5c1da402d8022 0x662021c08f0073 0x9c402c808f0072 0xa9c0434039854a) (w 0xeac021836d01ce 0x4401c802d05b2 0x10e0738222805b 0x83a026c0e70295)) (q (w 0x5d410a821b018e 0x6e413e816f02e2 0xbd400181b70376 0x3408b80110072) (w 0xe604b8007048e 0xe402c802d0331 0x91c0068117000e 0xb604b80030372)))))) (q (q (q (q (q (w 0xc7419f82310675 0x1461c582228073 0xb6416e82e10596 0x840cc808b02ce) (w 0x14029803701d2 0x91c0068117005a 0xc0dd81b9037a 0xedc011402d812e)) (q (w 0x6dc0dc816f02e2 0x2c1d9818b0006 0xef413682a3076a 0x44048800701d2) (w 0x25c123800d022e 0x91c1784023805a 0x3a401d804a805b 0x24413a802c8077))) (q (q (w 0xbe4143803b005b 0x71c0d582df056a 0x1c011818d035e 0x6e4123800d022e) (w 0x25c00181b70376 0xbe4016800a8047 0x6ac16f8001070e 0x8c0c78191038e)) (q (w 0x91c0068117000e 0xc0db81bb0372 0x1440104023812e 0x2c13e808b006e) (w 0xbc2016c2cb0022 0x59c0cc403b84ea 0x10e11e804280a3 0x5d40e98069049d)))) (q (q (q (w 0x6dc0dc835d02e2 0x440d680970006 0x5d41ef4055874a 0xe9402a801f02e2) (w 0x6dc0dc8007035a 0x3ea00fc0970006 0x1c00f833d0722 0x7e01f8023012e)) (q (w 0x24401d4023875e 0x416f800b05f2 0x6440e381ab070e 0x45c0dc81b7031e) (w 0x1c0018023001a 0xc0dd801f012e 0x9c1834001812e 0x6400a802f01f6))) (q (q (w 0xac183400b809e 0xbc07d8337063a 0x2c0cc80170036 0x1a4035829101aa) (w 0x2e01f8127025e 0xda2006c10f0651 0xf1c139831f0016 0x1c0de81b9036e)) (q (w 0x11402080970006 0x4c2005c00105f6 0x88c11e836907aa 0xdc0cc83cb03aa) (w 0xb1c0258005006a 0x5741e3816f0512 0x6e40db83a502be 0x404b8003000e))))) (q (q (q (q (w 0x2e0d6818f0016 0x5340ec811b0499 0x67c0df82cb005a 0x2441e583bb0382) (w 0x1407480210116 0x6340c782fb022e 0xc0be80010016 0x5240524015812e)) (q (w 0x5c073810b00fa 0xa241d5808f0012 0x66400a804b0766 0x63c0c6815f0772) (w 0x2c08b8097000e 0xf3200ac1ad0002 0x5e06982b90116 0x45c0ec82010086))) (q (q (w 0x45c00b401984e6 0x4bc126401784e6 0x4440ef8017043a 0x5e08b80090032) (w 0xbec0ee816505c5 0x11400b82730006 0x6cc0c6836f0082 0x2c0008097002a)) (q (w 0x6e0d9824e8033 0x1ac01980c30209 0x5ec0c2801b00d2 0x9cc15c808b0032) (w 0x10c03e81170006 0x11400b81dd03b6 0x63404b836f0082 0x400580150366)))) (q (q (q (w 0x6406d83aa8033 0x104022801703ba 0x540d9836f031a 0x2e000800b022e) (w 0xc0400e813901f9 0x6ec00782ff06a2 0x1c0c7803f037a 0x2c04b8003036a)) (q (w 0x14c1e08050801f 0x30c15d4005800a 0x39c085807d06da 0x23c00480930332) (w 0x1413980590756 0x6dc1e382df05b6 0xcf2002c1170372 0x33c0c940098072))) (q (q (w 0x7540308091009a 0x5740024015822e 0xc007818d02be 0x72002c001012e) (w 0x6ec0d783510386 0x1c0d181b5037a 0x1400580970006 0x540e18008801f)) (q (w 0x6ec0d783870596 0x6d400381bd0372 0xc00281a30016 0x6000800f012e) (w 0xbb412780b90109 0x7ec033400383f6 0xc197400585da 0x57c0ae83c7054e))))))) (q (q (q (q (q (w 0x1e00080eb031a 0x419a80050665 0x38408a83aa800b 0xbb403380028013) (w 0x241a1400383f6 0xea4014805f00ba 0xa9c001833d0642 0x57c0ae83c702de)) (q (w 0x1c0008005031a 0x63c01f81b70372 0x1600483a88007 0xd72001c1bd0005) (w 0x1a41814007830e 0x93c10a836b018e 0x441ae838303e6 0x440f9835c8017))) (q (q (w 0x560008324801f 0x5e01f81010655 0x1e2005c00b0679 0x5bc14882a101ae) (w 0x93c1b5823d02ea 0x44003800f0496 0x9ba00cc047031a 0xc64007801902a6)) (q (w 0x1c0e4800b065e 0x6e40db818d0022 0xcc40018017037a 0x4ec1ce4003831e) (w 0x1e13583090632 0x6f41c6832706c6 0xcba001c3310006 0xc0d681a3069e)))) (q (q (q (w 0x18c01e400b864e 0x64400982730042 0x24070800501ee 0xb8c0068299022a) (w 0x66c0dc83870356 0x2c0de8003035e 0x2ec05980308007 0xe00183308017)) (q (w 0x3e0c7803f04c5 0x72c01381890609 0x85a008c18f007e 0x3441128261040a) (w 0x89c0ad834d03f2 0xcd4185826b0276 0x440d181ad035e 0x13c02b831b02a6))) (q (q (w 0xc0068001032e 0x65c027800e8023 0x76c0958222801f 0x644009811304fa) (w 0x17c01f835304b2 0x47c19e80e10052 0x14c02c8007062a 0x6b40cb804f00ae)) (q (w 0x34008800f035e 0x6ec001c3310006 0x13c08f8308800f 0x1c0078197035e) (w 0xcb2006c327002a 0x65c02782e90792 0x3e19480070006 0x9cc15c8145026d))))) (q (q (q (w 0x7d400980b904fa 0x64407b80f502e6 0x2d4018401181c2 0x2c0794013817a) (w 0x74415c80790026 0x5e413381450282 0x4540d58387026e 0x2e14f819501c2)) (q (w 0x5840b781d505a5 0x72c0bc8171075a 0xa04012800a8027 0x124002827304da) (w 0x6540048011008e 0x454003819700a6 0x3c0068003028e 0xb7400940018002))) (q (w 0x63c024800505ae 0x1c0ca8001031a 0x34001800901c2 0xa40544001801e) (w 0xc0fb83248007 0x103de 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok704602 : (runProg 5 (evenMask 217) (s704602,get4 s704602 0) p704602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h44 h56 h58 h59 h64 h76 h80 h81 h92 h96 h108 h120 h188
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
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
  have u33 := (R u81 Z3991 81)
  have u100 := (R u81 (R Z3994 u36 36) 81)
  have u53 := (R u81 Z4007 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u107 := (R u108 (R u100 (R u76 Z2258 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2264 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2267 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2269 76) 100) 108)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have u42 := (R (R u81 Z3996 81) u106 106)
  have u43 := (R (R u81 Z3998 81) u107 107)
  have u48 := (R (R u81 Z4000 81) u112 112)
  have u60 := (R (R u81 Z4012 81) u124 124)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s704602 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2771,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z898,Z3351,Z898,Z898⟩,⟨(R (R (R Z1338 u82 82) u89 89) u92 92),Z3870,(R (R (R Z1338 u82 82) u89 89) u92 92),(R (R (R Z1338 u82 82) u89 89) u92 92)⟩,(R u37 Z1971 37)⟩,⟨⟨(R u1 Z104 1),(R u57 Z2927 57),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1012 u148 148),Z3475,(R Z1012 u148 148),(R Z1012 u148 148)⟩,⟨(R u21 Z1462 21),Z3979,(R u21 Z1462 21),(R u21 Z1462 21)⟩,(R (R Z2299 u41 41) u173 173)⟩,⟨⟨(R u42 Z466 42),(R u57 Z3118 57),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u21 Z1130 21),Z3599,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1566,Z4057,Z1566,Z1566⟩,(R u43 Z2395 43)⟩,⟨⟨(R Z640 u5 5),Z3259,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u57 Z1239 57),Z3663,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z1735 u33 33) u36 36),(R (R Z2565 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u56 Z2815 56),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z908 u17 17),Z3415,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1365 u59 59) u155 155),(R u81 Z3942 81),(R (R Z1365 u59 59) u155 155),(R (R Z1365 u59 59) u155 155)⟩,(R u56 (R u48 Z2031 48) 56)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u121 Z2935 121),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R (R (R Z1039 u82 82) u83 83) u92 92),Z3495,(R (R (R Z1039 u82 82) u83 83) u92 92),(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨Z1507,(R u81 Z3986 81),Z1507,Z1507⟩,(R u42 Z2336 42)⟩,⟨⟨(R u42 Z479 42),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u42 Z479 42),(R u42 Z479 42)⟩,⟨(R u21 Z1140 21),Z3611,(R u21 Z1140 21),(R u21 Z1140 21)⟩,Z1573,(R u48 Z2444 48)⟩,⟨⟨Z683,Z3263,Z683,Z683⟩,⟨(R u57 Z1251 57),Z3756,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u37 Z1873 37),(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 Z2863 56),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z945,Z3428,Z945,Z945⟩,⟨(R (R Z1390 u89 89) u92 92),Z3953,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R Z376 u136 136),(R u121 Z3036 121),(R Z376 u136 136),(R Z376 u136 136)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3501,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1521 u32 32),(R u81 Z4016 81),(R Z1521 u32 32),(R Z1521 u32 32)⟩,(R u42 Z2346 42)⟩,⟨⟨(R u43 Z525 43),Z3206,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1182,Z3635,Z1182,Z1182⟩,(R u96 Z1586 96),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R Z748 u143 143),Z3319,(R Z748 u143 143),(R Z748 u143 143)⟩,⟨Z1305,Z3816,Z1305,Z1305⟩,(R u37 Z1906 37),(R u60 Z2649 60)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R u56 Z2884 56) u64 64) u184 184),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z990,Z3449,Z990,Z990⟩,⟨(R u60 Z1409 60),(R u81 Z3962 81),(R u60 Z1409 60),(R u60 Z1409 60)⟩,(R (R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z417 1),(R u57 Z3106 57),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u21 Z1081 21),Z3521,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u96 Z1539 96),Z4042,(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u48 (R u43 Z2387 43) 48)⟩,⟨⟨(R u43 Z532 43),Z3210,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1194,Z3644,Z1194,Z1194⟩,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2547⟩,⟨⟨(R (R Z798 u12 12) u32 32),Z3325,(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,⟨(R (R Z1314 u58 58) u154 154),Z3824,(R (R Z1314 u58 58) u154 154),(R (R Z1314 u58 58) u154 154)⟩,(R u37 Z1959 37),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z2778 u53 53),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,Z3359,Z899,Z899⟩,⟨Z1358,Z3872,Z1358,Z1358⟩,(R u37 Z1972 37)⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1013 u148 148),Z3488,(R Z1013 u148 148),(R Z1013 u148 148)⟩,⟨(R u21 Z1467 21),Z3980,(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2329⟩,⟨⟨(R u42 Z469 42),(R Z3129 u53 53),(R u42 Z469 42),(R u42 Z469 42)⟩,⟨(R u21 Z1131 21),Z3601,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1569,Z4063,Z1569,Z1569⟩,(R u43 Z2399 43)⟩,⟨⟨(R Z642 u5 5),Z3260,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u57 Z1242 57),Z3665,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u43 Z1782 43),(R (R Z2567 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,Z3424,Z941,Z941⟩,⟨(R (R Z1366 u59 59) u155 155),Z3943,(R (R Z1366 u59 59) u155 155),(R (R Z1366 u59 59) u155 155)⟩,(R u42 Z2135 42)⟩,⟨⟨(R Z272 u5 5),(R u121 Z2977 121),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u21 Z1044 21),Z3496,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1510,(R u81 Z4002 81),Z1510,Z1510⟩,(R u48 (R u42 Z2340 42) 48)⟩,⟨⟨(R Z480 u12 12),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u21 Z1141 21),Z3612,(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R Z1574 u32 32),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z688,(R u96 Z3294 96),Z688,Z688⟩,⟨Z1288,Z3765,Z1288,Z1288⟩,(R u37 Z1875 37),(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u56 Z2875 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z946,Z3430,Z946,Z946⟩,⟨(R (R (R Z1391 u83 83) u89 89) u92 92),Z3954,(R (R (R Z1391 u83 83) u89 89) u92 92),(R (R (R Z1391 u83 83) u89 89) u92 92)⟩,(R u43 Z2188 43)⟩,⟨⟨(R Z377 u136 136),(R u121 Z3038 121),(R Z377 u136 136),(R Z377 u136 136)⟩,⟨(R u21 Z1077 21),Z3503,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R Z1524 u32 32),Z4017,(R Z1524 u32 32),(R Z1524 u32 32)⟩,(R u42 Z2348 42)⟩,⟨⟨(R u43 Z528 43),Z3207,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1188,Z3637,Z1188,Z1188⟩,(R u96 Z1589 96),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u48 Z781 48),Z3321,(R u48 Z781 48),(R u48 Z781 48)⟩,⟨(R (R Z1310 u58 58) u154 154),Z3817,(R (R Z1310 u58 58) u154 154),(R (R Z1310 u58 58) u154 154)⟩,(R u37 Z1910 37),Z2651⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R u56 Z2885 56) u64 64) u184 184),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z992,Z3469,Z992,Z992⟩,⟨(R u21 Z1449 21),Z3963,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u37 Z2278 37)⟩,⟨⟨(R u1 Z420 1),(R u57 Z3111 57),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u21 Z1082 21),Z3524,(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨(R u96 Z1542 96),Z4043,(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R u48 (R u43 Z2388 43) 48)⟩,⟨⟨(R Z533 u12 12),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u56 Z1195 56),Z3645,(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R u96 (R Z1656 u80 80) 96),Z2551⟩,⟨⟨Z894,Z3326,Z894,Z894⟩,⟨(R (R (R Z1335 u82 82) u89 89) u92 92),Z3854,(R (R (R Z1335 u82 82) u89 89) u92 92),(R (R (R Z1335 u82 82) u89 89) u92 92)⟩,(R u37 Z1960 37),(R u56 Z2764 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2806,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z904 u17 17),Z3375,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1363 u59 59) u155 155),Z3900,(R (R Z1363 u59 59) u155 155),(R (R Z1363 u59 59) u155 155)⟩,(R u37 Z1973 37)⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R u121 Z2930 121),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1014 u148 148),Z3489,(R Z1014 u148 148),(R Z1014 u148 148)⟩,⟨(R Z1470 u157 157),(R u81 Z3982 81),(R Z1470 u157 157),(R Z1470 u157 157)⟩,(R u48 (R u42 Z2330 42) 48)⟩,⟨⟨(R u42 Z477 42),(R u121 Z3132 121),(R u42 Z477 42),(R u42 Z477 42)⟩,⟨(R u21 Z1132 21),Z3602,(R u21 Z1132 21),(R u21 Z1132 21)⟩,⟨Z1571,Z4064,Z1571,Z1571⟩,(R u43 Z2400 43)⟩,⟨⟨(R Z643 u5 5),Z3261,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u57 Z1245 57),Z3668,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u43 Z1785 43),Z2610⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2824,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,Z3425,Z943,Z943⟩,⟨(R (R (R Z1388 u83 83) u89 89) u92 92),Z3944,(R (R (R Z1388 u83 83) u89 89) u92 92),(R (R (R Z1388 u83 83) u89 89) u92 92)⟩,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170)⟩,⟨⟨Z353,(R u121 Z2979 121),Z353,Z353⟩,⟨(R u21 Z1046 21),Z3498,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1518,(R u81 Z4004 81),Z1518,Z1518⟩,(R u48 (R u42 Z2341 42) 48)⟩,⟨⟨(R u76 Z497 76),(R (R Z3183 u58 58) u190 190),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u21 Z1142 21),Z3613,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R Z1577 u32 32),(R (R u48 (R Z2457 u44 44) 48) u176 176)⟩,⟨⟨Z730,Z3317,Z730,Z730⟩,⟨Z1294,Z3767,Z1294,Z1294⟩,(R u37 Z1879 37),(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R u56 Z2880 56) u64 64) u184 184),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z962 u17 17),Z3443,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u60 Z1398 60),Z3959,(R u60 Z1398 60),(R u60 Z1398 60)⟩,(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z408 1),(R u121 Z3040 121),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u21 Z1078 21),Z3517,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R Z1526 u32 32),Z4032,(R Z1526 u32 32),(R Z1526 u32 32)⟩,Z2382⟩,⟨⟨(R u43 Z530 43),Z3208,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u56 Z1189 56),Z3639,(R u56 Z1189 56),(R u56 Z1189 56)⟩,Z1598,(R u57 Z2490 57)⟩,⟨⟨(R u48 Z786 48),Z3322,(R u48 Z786 48),(R u48 Z786 48)⟩,⟨(R (R Z1311 u58 58) u154 154),Z3820,(R (R Z1311 u58 58) u154 154),(R (R Z1311 u58 58) u154 154)⟩,(R u37 Z1911 37),(R u56 Z2654 56)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u57 Z2923 57),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z994,Z3470,Z994,Z994⟩,⟨(R u21 Z1456 21),Z3964,(R u21 Z1456 21),(R u21 Z1456 21)⟩,(R u37 Z2284 37)⟩,⟨⟨(R (R Z429 u41 41) u137 137),(R u57 Z3112 57),(R (R Z429 u41 41) u137 137),(R (R Z429 u41 41) u137 137)⟩,⟨(R u21 Z1084 21),Z3525,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨Z1545,Z4048,Z1545,Z1545⟩,(R u48 (R u43 Z2389 43) 48)⟩,⟨⟨(R u76 Z544 76),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u56 Z1201 56),Z3651,(R u56 Z1201 56),(R u56 Z1201 56)⟩,(R u42 Z1729 42),Z2560⟩,⟨⟨Z896,Z3327,Z896,Z896⟩,⟨(R (R (R Z1336 u82 82) u89 89) u92 92),Z3866,(R (R (R Z1336 u82 82) u89 89) u92 92),(R (R (R Z1336 u82 82) u89 89) u92 92)⟩,(R u37 Z1969 37),(R u56 Z2766 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u56 Z2811 56),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z906 u17 17),Z3412,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R (R Z1364 u59 59) u155 155),Z3901,(R (R Z1364 u59 59) u155 155),(R (R Z1364 u59 59) u155 155)⟩,(R u56 (R u48 Z2025 48) 56)⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u121 Z2931 121),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z1015 u148 148),Z3491,(R Z1015 u148 148),(R Z1015 u148 148)⟩,⟨Z1500,(R u81 Z3984 81),Z1500,Z1500⟩,(R u42 Z2335 42)⟩,⟨⟨(R u42 Z478 42),Z3158,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u21 Z1133 21),Z3604,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1572,Z4167,Z1572,Z1572⟩,(R u48 Z2437 48)⟩,⟨⟨Z677,Z3262,Z677,Z677⟩,⟨(R u57 Z1248 57),Z3670,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z1788 u33 33) u36 36),Z2613⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z2832 u53 53),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z944,Z3427,Z944,Z944⟩,⟨(R (R (R Z1389 u83 83) u89 89) u92 92),Z3945,(R (R (R Z1389 u83 83) u89 89) u92 92),(R (R (R Z1389 u83 83) u89 89) u92 92)⟩,(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R Z374 u136 136),(R u121 Z2981 121),(R Z374 u136 136),(R Z374 u136 136)⟩,⟨(R u21 Z1050 21),Z3500,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1520,(R u81 Z4014 81),Z1520,Z1520⟩,(R u48 (R u42 Z2342 42) 48)⟩,⟨⟨Z512,(R (R (R Z3184 u58 58) u64 64) u190 190),Z512,Z512⟩,⟨(R u21 Z1144 21),Z3632,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u96 Z1585 96),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z741,Z3318,Z741,Z741⟩,⟨Z1296,Z3773,Z1296,Z1296⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2647⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R u56 Z2881 56) u64 64) u184 184),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z989,Z3445,Z989,Z989⟩,⟨(R u60 Z1403 60),Z3960,(R u60 Z1403 60),(R u60 Z1403 60)⟩,(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z414 1),Z3105,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u21 Z1080 21),Z3519,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u96 Z1538 96),Z4034,(R u96 Z1538 96),(R u96 Z1538 96)⟩,(R u48 (R u43 Z2383 43) 48)⟩,⟨⟨(R u43 Z531 43),Z3209,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u56 Z1192 56),Z3641,(R u56 Z1192 56),(R u56 Z1192 56)⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R u48 Z792 48),Z3323,(R u48 Z792 48),(R u48 Z792 48)⟩,⟨(R (R Z1312 u58 58) u154 154),Z3823,(R (R Z1312 u58 58) u154 154),(R (R Z1312 u58 58) u154 154)⟩,(R u37 Z1913 37),(R u60 (R u56 Z2665 56) 60)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u57 Z2925 57),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1011 u148 148),Z3471,(R Z1011 u148 148),(R Z1011 u148 148)⟩,⟨(R u21 Z1461 21),Z3965,(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u37 Z2290 37)⟩,⟨⟨Z459,(R u57 Z3117 57),Z459,Z459⟩,⟨(R u21 Z1085 21),Z3598,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1553,Z4049,Z1553,Z1553⟩,(R u43 Z2394 43)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨(R (R (R Z1231 u86 86) u87 87) u120 120),Z3661,(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R (R Z1231 u86 86) u87 87) u120 120)⟩,(R u42 Z1732 42),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z897,Z3328,Z897,Z897⟩,⟨(R (R Z1337 u89 89) u92 92),Z3868,(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,(R u37 Z1970 37),(R u56 Z2767 56)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p704602 ok704602)
