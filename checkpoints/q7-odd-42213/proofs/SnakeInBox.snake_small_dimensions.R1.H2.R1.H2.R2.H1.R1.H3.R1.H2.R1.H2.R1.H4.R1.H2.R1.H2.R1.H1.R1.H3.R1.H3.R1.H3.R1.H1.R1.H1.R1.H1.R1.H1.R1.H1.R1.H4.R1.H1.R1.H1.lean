import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2722680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (lf 125905692565637) (lf 1794255) (lf 69826572574799)) (node (node (lf 3154255887) (lf 117658213859356) (lf 3154255887) (lf 3154255887)) (lf 11879702671) (lf 14295916691) (lf 2039929)) (node (node (lf 1677910035) (lf 139653278580836) (lf 1677910035) (lf 1677910035)) (lf 1396149973036711974) (lf 123709890928845) (lf 3326211)) (node (lf 103914654638229) (lf 8523341879) (lf 13134568226422340206660) (lf 3178821))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (lf 127005875298439) (lf 13758931085) (lf 1080995317645164718)) (node (node (lf 10403094675) (lf 105565330604086) (lf 10403094675) (lf 10403094675)) (lf 12953460911) (lf 1098995421161226388) (lf 8523833403)) (node (lf 100615582834835) (lf 4228341811) (lf 69825364451415) (lf 3408153)) (node (lf 10551960982613844475918) (lf 1441187619047702560) (lf 61029808365607) (lf 3178833))) (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (lf 163831125229612) (lf 16040730831) (lf 141303419347121)) (node (node (lf 46731190542357) (lf 131954281152576) (lf 46731190542357) (lf 46731190542357)) (lf 3691421747) (lf 6376104027) (lf 141304358887647)) (node (lf 1261025489527685128) (lf 4362575925) (lf 1144036915530088654) (lf 3195179)) (node (lf 53328528777233) (lf 9445602264933595480224) (lf 1908841) (lf 3539287))) (node (node (node (lf 84122371432581) (lf 100065759117336) (lf 84122371432581) (lf 84122371432581)) (lf 15906250925) (lf 123709085573265) (lf 2007267)) (node (node (lf 117110136283283) (lf 136353669906516) (lf 117110136283283) (lf 117110136283283)) (lf 33538661720085) (lf 6241869909) (lf 141303956250849)) (node (lf 120409073885339) (lf 851282596235411612) (lf 1153045214564843680) (lf 3522869)) (node (lf 864779649611399312) (lf 56630687948871) (lf 1941613) (lf 3375461)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (lf 30239724199943) (lf 6241787981) (lf 69826438094895)) (node (node (lf 6493974569610265067656) (lf 131951865233436) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452263) (lf 981902380739747986) (lf 25233924200)) (node (node (lf 3691192343) (lf 136355548954736) (lf 3691192343) (lf 3691192343)) (lf 11437260579116744491030) (lf 1008927827197264028) (lf 3514795)) (node (lf 8117414157133615939732) (lf 106115691372719) (lf 128108474179749) (lf 3162439))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (lf 11879637129) (lf 1695823) (lf 62129856946281)) (node (node (lf 12013723795) (lf 123157516910646) (lf 12013723795) (lf 12013723795)) (lf 132504104607919) (lf 52232641470535) (lf 8255152189)) (node (lf 118209782161559) (lf 16845873339) (lf 6376054863) (lf 3522845)) (node (lf 4362346525) (lf 106115691421857) (lf 13208364209916567371814) (lf 3277139))) (node (node (node (lf 11208351879) (lf 105562780467216) (lf 11208351879) (lf 11208351879)) (lf 12483674284) (lf 13893165199) (lf 8892402629997261095088)) (node (node (lf 29139004465157) (lf 1753174) (lf 29139004465157) (lf 29139004465157)) (lf 3691405331) (lf 104576584825608357357961242) (lf 140203773386943)) (node (lf 88520954912905) (lf 4094074909) (lf 1585320401457348688) (lf 3326251)) (node (lf 53330676293657) (lf 55531042086981) (lf 66528037642341) (lf 3277149))) (node (node (node (lf 684626317392527492) (lf 117657945423896) (lf 684626317392527492) (lf 684626317392527492)) (lf 15906349229) (lf 1080987069898670284) (lf 2056403)) (node (node (lf 99516071190661) (lf 126458199326806) (lf 99516071190661) (lf 99516071190661)) (lf 11363464594523139899412) (lf 6510321749) (lf 1157564758855909600)) (node (lf 119859250946194) (lf 69823350956091) (lf 194620404039779) (lf 3506487)) (node (lf 55528894341157) (lf 1468229558850871302) (lf 7315693645) (lf 3506533)))) (node (node (node (node (lf 1409359877) (lf 3506547) (lf 1409359877) (lf 1409359877)) (lf 1324114368627269638) (lf 7315497029) (lf 132507192058063)) (node (node (lf 7674638256168252850312) (lf 105565196386356) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 1531274456545771540) (lf 17181909236)) (node (lf 47832447000599) (lf 104465887019158) (lf 69825498701915) (lf 3227913)) (node (lf 2214813719) (lf 140200551833775) (lf 9003056068993060733092) (lf 3342663))) (node (node (node (lf 1006706695) (lf 3473789) (lf 1006706695) (lf 1006706695)) (lf 15637717129) (lf 6375989319) (lf 62129722695761)) (node (node (lf 1220629) (lf 136351656640566) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 1540278906820018198) (lf 208915397312572)) (node (lf 963853893275631750) (lf 9224227824150620029082) (lf 140202833862875) (lf 3195173)) (node (lf 6509830169) (lf 141300197744801) (lf 128108608413863) (lf 3473749))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 62128917192783) (lf 1007715)) (node (node (lf 83417800140907063963435012) (lf 1966192) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12148170899) (lf 16846151899) (lf 1153061708313116862)) (node (lf 84122707067016) (lf 106115557187741) (lf 1585320401457250336) (lf 3326257)) (node (lf 123705863938201) (lf 1459221259950268420) (lf 136905372803303) (lf 3440993))) (node (node (node (lf 86321394720901) (lf 131951596797976) (lf 86321394720901) (lf 86321394720901)) (lf 3288719399) (lf 5839167571) (lf 1728691)) (node (node (lf 117108525670533) (lf 125359358771296) (lf 117108525670533) (lf 117108525670533)) (lf 1098981675319574692) (lf 6510321693) (lf 1157561459784024256)) (node (lf 51131384569883) (lf 4362592303) (lf 59930430972003) (lf 3178813)) (node (lf 12148121765) (lf 117661570228358) (lf 132507057823917) (lf 3424615)))) (node (node (node (node (lf 4630683653) (lf 3408249) (lf 4630683653) (lf 4630683653)) (lf 12282290311) (lf 14832771277) (lf 140203773452495)) (node (node (lf 1812111379) (lf 125356405981236) (lf 1812111379) (lf 1812111379)) (lf 62126769446957) (lf 117112149942421) (lf 1040507)) (node (lf 3691175943) (lf 1531963) (lf 6510338135) (lf 3178773)) (node (lf 6375858209) (lf 1581121) (lf 61029942616135) (lf 3260747))) (node (node (node (lf 2617434119) (lf 3383707) (lf 2617434119) (lf 2617434119)) (lf 127554490237064) (lf 7449731087) (lf 13577312605488510992432)) (node (node (lf 29139004465171) (lf 117660629778496) (lf 29139004465171) (lf 29139004465171)) (lf 16174686353) (lf 122060220809366) (lf 1720444884832075870)) (node (lf 10330320810210796666888) (lf 4094124085) (lf 140202699612375) (lf 3211559)) (node (lf 18143888220177) (lf 141300197630113) (lf 1071984270166999206) (lf 3408215))) (node (node (node (lf 1188959098322862084) (lf 136349106503696) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 7315365933) (lf 62128917192721) (lf 811059)) (node (node (lf 99516071190675) (lf 123159530176596) (lf 99516071190675) (lf 99516071190675)) (lf 837769598330101906) (lf 1810525) (lf 141304358969537)) (node (lf 3959660571) (lf 106115557073053) (lf 1153045214564942032) (lf 3391797)) (node (lf 106113677861009) (lf 125908377182341) (lf 16175145189) (lf 3539297))) (node (node (node (lf 112710479093893) (lf 100066027552796) (lf 112710479093893) (lf 112710479093893)) (lf 7449468967) (lf 5839151123) (lf 16712114357)) (node (node (lf 7822122132367603810436) (lf 139653010145376) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1098981675319459988) (lf 105180088500219139439820828) (lf 3227907)) (node (lf 51131384569877) (lf 69823216705591) (lf 55531981545509) (lf 3440961)) (node (lf 15369412773) (lf 745551) (lf 1957999) (lf 3309933))))) (node (node (node (node (node (lf 155655) (lf 3375473) (lf 155655) (lf 155655)) (lf 125906229436549) (lf 14631420108) (lf 69826572574767)) (node (node (lf 5301739535) (lf 123155772080156) (lf 5301739535) (lf 5301739535)) (lf 16040468655) (lf 14698602707) (lf 25233924200)) (node (node (lf 30238247673875) (lf 131956831289446) (lf 30238247673875) (lf 30238247673875)) (lf 1396149973036711958) (lf 123709890928797) (lf 3350935)) (node (lf 121508719763613) (lf 8523341871) (lf 13134568226422340206628) (lf 3227973))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (lf 1035927981531652230) (lf 15906611405) (lf 1144046262788145326)) (node (node (lf 12013707411) (lf 1490998) (lf 12013707411) (lf 12013707411)) (lf 11879702673) (lf 9003002017000365523092) (lf 17114816731)) (node (lf 118207768879251) (lf 94905178124558541550665754) (lf 6376087639) (lf 3424537)) (node (lf 1318945) (lf 11806208975238779502624) (lf 56631493189671) (lf 3211601))) (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 14027448463) (lf 132507057660081)) (node (node (lf 29138736029701) (lf 136352327729216) (lf 29138736029701) (lf 29138736029701)) (lf 3959857203) (lf 6376087635) (lf 141304358887615)) (node (lf 1261025489527668744) (lf 4362575917) (lf 1843297) (lf 3244331)) (node (lf 53330676293661) (lf 1153027620231053472) (lf 62129454243941) (lf 3391835))) (node (node (node (lf 9731907717) (lf 105563317338136) (lf 9731907717) (lf 9731907717)) (lf 12684992677) (lf 132506252353741) (lf 2007251)) (node (node (lf 86321931657349) (lf 139652204838996) (lf 86321931657349) (lf 86321931657349)) (lf 1387141674136125476) (lf 51133398294557) (lf 141303956250817)) (node (lf 102265051635858) (lf 1564735) (lf 1153045214430625952) (lf 3359031)) (node (lf 1008894837687255184) (lf 56630151012359) (lf 7584194661) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 7315529805) (lf 13503521126143398363182)) (node (node (lf 7674566190327676371080) (lf 136349911810076) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040583343) (lf 1744981) (lf 25233924200)) (node (node (lf 5838675991) (lf 139654083887216) (lf 5838675991) (lf 5838675991)) (lf 100617327796375) (lf 995415378645057692) (lf 3547567)) (node (lf 8117414157133615939724) (lf 140200686117047) (lf 9003074085041039229124) (lf 3211591))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (lf 15637733513) (lf 5436465223) (lf 62129856946257)) (node (node (lf 14161207443) (lf 125356540198966) (lf 14161207443) (lf 14161207443)) (lf 12953460909) (lf 52232641372183) (lf 7315628093)) (node (lf 118209782145171) (lf 12819325083) (lf 8523604055) (lf 3490079)) (node (lf 6509830173) (lf 141300197744829) (lf 13208337187768711561254) (lf 3375445))) (node (node (node (lf 13355835527) (lf 1179664) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 16040845519) (lf 9445818464107209818288)) (node (node (lf 46731190509573) (lf 1835104) (lf 46731190509573) (lf 46731190509573)) (lf 11289668611578937106450) (lf 14967087323) (lf 1153061709118554334)) (node (lf 720660063086346376) (lf 4094009373) (lf 12986944728738600452128) (lf 3178801)) (node (lf 53330676293649) (lf 46734412128261) (lf 132506789404901) (lf 3318163))) (node (node (node (lf 15944059559941) (lf 123155503644696) (lf 15944059559941) (lf 15944059559941)) (lf 15906218125) (lf 1008921229322190992) (lf 2056371)) (node (node (lf 117108257235077) (lf 131955757547606) (lf 117108257235077) (lf 117108257235077)) (lf 1387141674136010772) (lf 53332555767837) (lf 1157564758855909568)) (node (lf 1286173) (lf 35738356211759) (lf 15504023779) (lf 3522871)) (node (lf 55528894275589) (lf 127008023109831) (lf 7315693613) (lf 3539301)))) (node (node (node (node (lf 2483101701) (lf 3539315) (lf 2483101701) (lf 2483101701)) (lf 12282355879) (lf 5167947789) (lf 132507192058031)) (node (node (lf 7674638256168252833928) (lf 1474612) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622097) (lf 1531270608053633044) (lf 16712106216)) (node (lf 3691175955) (lf 100617260679318) (lf 6510338139) (lf 3326217)) (node (lf 4228128795) (lf 864796144299327662) (lf 9003074083391570215076) (lf 3162443))) (node (node (node (lf 1543577607) (lf 3506557) (lf 1543577607) (lf 1543577607)) (lf 96768164659336) (lf 7449731143) (lf 62129722695729)) (node (node (lf 15944596496403) (lf 139650191573046) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607917) (lf 1540282755446259734) (lf 1711434935858593852)) (node (lf 963870385950048390) (lf 1548349) (lf 123710025162959) (lf 3227941)) (node (lf 4362346513) (lf 106115557105825) (lf 131407143526599) (lf 3490133))) (node (node (node (lf 1122313) (lf 125353990062096) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 53331750412305) (lf 1007699)) (node (node (lf 83418980732527781374738436) (lf 2031736) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12550856883) (lf 14967070875) (lf 1148555359906676926)) (node (lf 87971199107208) (lf 103916399665309) (lf 1585320401323032608) (lf 3227955)) (node (lf 106113677893777) (lf 125908377247941) (lf 16175145191) (lf 3473761))) (node (node (node (lf 95117487743109) (lf 136349643374616) (lf 95117487743109) (lf 95117487743109)) (lf 4228259887) (lf 6107603027) (lf 1126034062429536434)) (node (node (lf 117110136348821) (lf 126458870415456) (lf 117110136348821) (lf 117110136348821)) (lf 1098981675319574676) (lf 6241820749) (lf 3162371)) (node (lf 33537319477269) (lf 69823350956079) (lf 57731139264549) (lf 3350935)) (node (lf 11611185285) (lf 126457663250566) (lf 132507057627309) (lf 3457383)))) (node (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (lf 15503646887) (lf 15906513101) (lf 140203773452463)) (node (node (lf 3422724115) (lf 131953475846196) (lf 3422724115) (lf 3422724115)) (lf 62126769446929) (lf 1098999269653364932) (lf 1007707)) (node (lf 5838659591) (lf 4228358203) (lf 69825498701903) (lf 3277077)) (node (lf 6375858203) (lf 35738356260913) (lf 61029942616103) (lf 3293515))) (node (node (node (lf 4764917767) (lf 3408255) (lf 4764917767) (lf 4764917767)) (lf 127555161342088) (lf 100949364644900102929432590) (lf 13577312605488242360368)) (node (node (lf 46731190509587) (lf 123158187999296) (lf 46731190509587) (lf 46731190509587)) (lf 132504104607889) (lf 118211594469526) (lf 1720444884832075838)) (node (lf 10330320810210796666888) (lf 4094124061) (lf 140202699579599) (lf 3227943)) (node (lf 35736342732825) (lf 869299194305052832) (lf 1044962122311188646) (lf 3424599))) (node (node (node (lf 84122371432583) (lf 139647641436176) (lf 84122371432583) (lf 84122371432583)) (lf 7315234829) (lf 12396644407632502292496) (lf 679987)) (node (node (lf 117108257235091) (lf 125358553464916) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 53332555817045) (lf 141304358904033)) (node (lf 6107144219) (lf 103915996946589) (lf 1013431976714698912) (lf 3424565)) (node (lf 123705863905425) (lf 116561924366468) (lf 16712016101) (lf 3162467))) (node (node (node (lf 112711552966797) (lf 105563585773596) (lf 112711552966797) (lf 112711552966797)) (lf 7449600047) (lf 12470404365078758055954) (lf 16443547861)) (node (node (lf 7822230218758660702340) (lf 126459138850916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1499191) (lf 123709890978005) (lf 3252619)) (node (lf 85837127663781805736280084) (lf 8523341883) (lf 59930430971973) (lf 3506497)) (node (lf 15369281669) (lf 181425459019852) (lf 69826572574823) (lf 3211631))))) (node (node (node (node (node (lf 141838207991812) (lf 3408241) (lf 141838207991812) (lf 141838207991812)) (lf 1026919682631049348) (lf 1679437) (lf 69826438291535)) (node (node (lf 96216999387271) (lf 125354795368476) (lf 96216999387271) (lf 96216999387271)) (lf 12819226791) (lf 14430134419) (lf 25233924200)) (node (node (lf 47830433718291) (lf 136354877866086) (lf 47830433718291) (lf 47830433718291)) (lf 1396146124410372118) (lf 123709890863261) (lf 3416479)) (node (lf 6936696433977169445004) (lf 106115691405495) (lf 13134550210374361710628) (lf 3293509))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (lf 11879637157) (lf 14832738445) (lf 1144045712428351662)) (node (node (lf 14161191059) (lf 116560447045686) (lf 14161191059) (lf 14161191059)) (lf 16174686383) (lf 1098999269653250196) (lf 17114816699)) (node (lf 100615582834823) (lf 12819341499) (lf 8523604059) (lf 3490073)) (node (lf 2214830105) (lf 1441187619047604256) (lf 61029808136231) (lf 3293521))) (node (node (node (lf 13355786375) (lf 83572547584016) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 14966972615) (lf 9445818464107210014928)) (node (node (lf 46730922074117) (lf 139650862661696) (lf 46730922074117) (lf 46730922074117)) (lf 3557187603) (lf 8255168603) (lf 141304358756543)) (node (lf 88520954929301) (lf 4362575901) (lf 53332690051153) (lf 3260715)) (node (lf 35736342700049) (lf 1153027620096835744) (lf 66527500755045) (lf 3440987))) (node (node (node (lf 10268778629) (lf 1245208) (lf 10268778629) (lf 10268778629)) (lf 11611185293) (lf 123709085556881) (lf 2007219)) (node (node (lf 99516339658901) (lf 123159664394326) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674136125460) (lf 6241869853) (lf 141303956119745)) (node (lf 119857237680274) (lf 35738356244535) (lf 1859683) (lf 3408183)) (node (lf 1008911880453062800) (lf 56630687883271) (lf 7584194637) (lf 3424613)))) (node (node (node (node (lf 9798992004) (lf 3391859) (lf 9798992004) (lf 9798992004)) (lf 56628540137479) (lf 5436448781) (lf 13503584177088541343790)) (node (node (lf 7674638247921714299016) (lf 139648446742556) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452239) (lf 51132995510293) (lf 140754200461544)) (node (node (lf 30238247673863) (lf 139654620758136) (lf 30238247673863) (lf 30238247673863)) (lf 105015642742935) (lf 1826911) (lf 3383707)) (node (lf 8117414155484147122316) (lf 140200686117039) (lf 9003074085041039229092) (lf 3227975))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879620745) (lf 6376005711) (lf 62129856946225)) (node (node (lf 12013756563) (lf 126456051843126) (lf 12013756563) (lf 12013756563)) (lf 11879686289) (lf 1540282755446358086) (lf 208915397443676)) (node (lf 118209782145159) (lf 16845889723) (lf 8523604047) (lf 3522847)) (node (lf 2214797329) (lf 106115691323553) (lf 131407277777095) (lf 3391829))) (node (node (node (lf 11208417415) (lf 116557896908816) (lf 11208417415) (lf 11208417415)) (lf 3288703013) (lf 16040714383) (lf 9445818464106941382832)) (node (node (lf 46732801187861) (lf 1867876) (lf 46732801187861) (lf 46732801187861)) (lf 12282405043) (lf 16846135515) (lf 1153061709118554302)) (node (lf 720660063086346376) (lf 95507501207548606221221916) (lf 1585320401457348640) (lf 3211569)) (node (lf 88521223381137) (lf 55531042021381) (lf 136904835916005) (lf 3375457))) (node (node (node (lf 24740957921293) (lf 125354526933016) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488437388) (lf 1080978823360118928) (lf 1859795)) (node (node (lf 117110136316053) (lf 136353804124246) (lf 117110136316053) (lf 117110136316053)) (lf 103915996881045) (lf 6510321741) (lf 1157564758855778496)) (node (lf 33537319477275) (lf 4362592311) (lf 15436906723) (lf 3359035)) (node (lf 1315079681447600132) (lf 118211393151111) (lf 13429734148748914294828) (lf 3359079)))) (node (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (lf 11745419399) (lf 7315628109) (lf 140203907735759)) (node (node (lf 1204243) (lf 116560312827956) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 12544200348022960848916) (lf 17181909224)) (node (lf 5838659603) (lf 104465886920854) (lf 53332690001999) (lf 3178765)) (node (lf 6375612443) (lf 1144019871287689390) (lf 9003074085041038983332) (lf 3195211))) (node (node (node (lf 2617319431) (lf 3539325) (lf 2617319431) (lf 2617319431)) (lf 127555161342116) (lf 5302181903) (lf 62129454063665)) (node (node (lf 29138736029715) (lf 1572928) (lf 29138736029715) (lf 29138736029715)) (lf 12953460881) (lf 122609976533143) (lf 208914457788476)) (node (lf 1253401) (lf 35738222026805) (lf 140202833862871) (lf 3309861)) (node (lf 6509830161) (lf 141300197728433) (lf 131407143297191) (lf 3539285))) (node (node (node (lf 13745036271623) (lf 126453501706256) (lf 13745036271623) (lf 13745036271623)) (lf 3020201997) (lf 62128917192781) (lf 1007667)) (node (node (lf 83418980840616371454885892) (lf 2080894) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12282388627) (lf 16846119067) (lf 141304358969585)) (node (lf 87971199090824) (lf 106115557138605) (lf 141302345490593) (lf 3309875)) (node (lf 123705863938193) (lf 117111747289221) (lf 16712016103) (lf 3490145))) (node (node (node (lf 95118293082253) (lf 139648178307096) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 5704933395) (lf 16712114405)) (node (node (lf 117110136283269) (lf 131956428636256) (lf 117110136283269) (lf 117110136283269)) (lf 1098977826827436180) (lf 6241820701) (lf 3187075)) (node (lf 51129505521685) (lf 8523358271) (lf 59930162520133) (lf 3375425)) (node (lf 15369347237) (lf 126458200121478) (lf 131957301805228) (lf 3539303)))) (node (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (lf 15503515783) (lf 14832738501) (lf 131407143362735)) (node (node (lf 5570207763) (lf 136351522422836) (lf 5570207763) (lf 5570207763)) (lf 11215908654132681342992) (lf 990909030104334484) (lf 1007675)) (node (lf 5838921751) (lf 4094124083) (lf 6510338127) (lf 3326229)) (node (lf 6375858199) (lf 35738356260897) (lf 57731273252903) (lf 3342667))) (node (node (node (lf 4765048839) (lf 3441023) (lf 4765048839) (lf 4765048839)) (lf 127555161325704) (lf 14027448519) (lf 13577312604388730732592)) (node (node (lf 46732801122323) (lf 125357211287616) (lf 46732801122323) (lf 46732801122323)) (lf 8855301943827497320592) (lf 122060220711062) (lf 1720444884831944766)) (node (lf 1261025489527685140) (lf 35738221977645) (lf 1008928926708973774) (lf 3309863)) (node (lf 53328528777241) (lf 1153027620231151792) (lf 1071984270166769830) (lf 3473751))) (node (node (node (lf 9731907719) (lf 85772107743256) (lf 9731907719) (lf 9731907719)) (lf 11879686309) (lf 12396716465226540220432) (lf 1666398938913718322)) (node (node (lf 99516339626131) (lf 126458065109076) (lf 99516339626131) (lf 99516339626131)) (lf 33538661834773) (lf 6510321755) (lf 141304358904001)) (node (lf 102814874558611) (lf 864795044787683500) (lf 1153045214564941984) (lf 3473717)) (node (lf 123708011454617) (lf 125358017388676) (lf 16712081641) (lf 3228003))) (node (node (node (lf 918828891648401540) (lf 1277980) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702695) (lf 14430150867) (lf 16443547829)) (node (node (lf 7822230220957683957892) (lf 131956697071716) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 34638307680295) (lf 123709890977949) (lf 3260675)) (node (lf 85837127663781805736230924) (lf 4228309039) (lf 59930430971941) (lf 3522881)) (node (lf 99517413499013) (lf 1695949) (lf 62129856897103) (lf 3285391))))) (node (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 5436448837) (lf 69826438291503)) (node (node (lf 113261375774854) (lf 126454307012636) (lf 113261375774854) (lf 113261375774854)) (lf 11745419407) (lf 14698569875) (lf 3080313)) (node (node (lf 1677910023) (lf 139653412798566) (lf 1677910023) (lf 1677910023)) (lf 1396149973036613654) (lf 121510330736797) (lf 3449251)) (node (lf 8117288054694580748428) (lf 140200686117051) (lf 13134568226422339960868) (lf 3342661))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (lf 11208532105) (lf 15906480269) (lf 1974385)) (node (node (lf 10403111059) (lf 117659958689846) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 1761367) (lf 16846119099)) (node (lf 118207768879239) (lf 12685107355) (lf 69825364418639) (lf 3522841)) (node (lf 2214830097) (lf 1441187618913386528) (lf 13208364209916567371846) (lf 3227987))) (node (node (node (lf 10134610055) (lf 85771570872336) (lf 10134610055) (lf 10134610055)) (lf 1532079) (lf 16040714439) (lf 9445818464107210014896)) (node (node (lf 46732801155093) (lf 1736788) (lf 46732801155093) (lf 46732801155093)) (lf 3959873587) (lf 6376087579) (lf 140204578824383)) (node (lf 88520954929289) (lf 4094074925) (lf 53332690051105) (lf 3309867)) (node (lf 53328528744465) (lf 1613893) (lf 66528037642343) (lf 3178845))) (node (node (node (lf 10268844169) (lf 116558433779736) (lf 10268844169) (lf 10268844169)) (lf 15906218149) (lf 132506252353681) (lf 2056419)) (node (node (lf 117108525703317) (lf 125358687682646) (lf 117108525703317) (lf 117108525703317)) (lf 1387137825643986964) (lf 53332555767885) (lf 141303419248833)) (node (lf 119859250954395) (lf 4362592315) (lf 6913040483) (lf 3424567)) (node (lf 1351717) (lf 1468220762757849094) (lf 7584194605) (lf 3457381)))) (node (node (node (node (lf 1089541) (lf 3424627) (lf 1089541) (lf 1089541)) (lf 1324087980348203014) (lf 6241755205) (lf 140203907735783)) (node (node (lf 7674638256168252850316) (lf 100067638165556) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8781505959783715618958) (lf 1531274456545771588) (lf 140754200461544)) (node (lf 47830433718279) (lf 104465887019174) (lf 53332690034775) (lf 3178761)) (node (lf 8117414157133615890572) (lf 140200551866551) (lf 8707908163813707907236) (lf 3293511))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (lf 15637815461) (lf 7449747535) (lf 62129856913457)) (node (node (lf 7748434236364146507923) (lf 131953610063926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16174686381) (lf 1540282755446358038) (lf 208915397443644)) (node (lf 819738705199775878) (lf 12550824091) (lf 123710025195735) (lf 3178789)) (node (lf 4362346521) (lf 141300197744817) (lf 131407277777063) (lf 3424597))) (node (node (node (lf 13355901063) (lf 117657408552976) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 1712209) (lf 9445818463007429755056)) (node (node (lf 46732801122309) (lf 1884262) (lf 46732801122309) (lf 46732801122309)) (lf 12550840499) (lf 14832853147) (lf 1153061709118423230)) (node (lf 87971199107220) (lf 106115557187765) (lf 12986944728738600452128) (lf 3244337)) (node (lf 106113677893785) (lf 1459212463857246212) (lf 15638257893) (lf 3408225))) (node (node (node (lf 9887797121270329483268) (lf 126454038577176) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433647) (lf 1728595) (lf 1859763)) (node (node (lf 99516339626117) (lf 139652339056726) (lf 99516339626117) (lf 99516339626117)) (lf 846776247694688404) (lf 53332555702301) (lf 1157564758318907584)) (node (lf 51129237069845) (lf 69823350956087) (lf 1876069) (lf 3522875)) (node (lf 1315106069726666756) (lf 127008023044231) (lf 132507057823949) (lf 3408231)))) (node (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (lf 15503581351) (lf 14027432133) (lf 140203907735727)) (node (node (lf 1543675923) (lf 123157382692916) (lf 1543675923) (lf 1543675923)) (lf 35737416605713) (lf 1531274456545656852) (lf 2056315)) (node (lf 47832446984211) (lf 855784546461073558) (lf 69825498701911) (lf 3244301)) (node (lf 4228128791) (lf 1144019321196298414) (lf 1892455) (lf 3244363))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (lf 1044931881714614408) (lf 7449862223) (lf 13577312605488510992464)) (node (node (lf 46730922074131) (lf 116561118134336) (lf 46730922074131) (lf 46730922074131)) (lf 16174817457) (lf 122060220809414) (lf 2089087)) (node (lf 18143619768341) (lf 4362575931) (lf 140202833862863) (lf 3162407)) (node (lf 6510092321) (lf 141300197728417) (lf 1071984270166999238) (lf 3359063))) (node (node (node (lf 13745036271621) (lf 131951059927056) (lf 13745036271621) (lf 13745036271621)) (lf 7315234853) (lf 53331750395921) (lf 811091)) (node (node (lf 86321931657363) (lf 117661971955796) (lf 86321931657363) (lf 86321931657363)) (lf 12550824083) (lf 9224371956933029675162) (lf 141304358969569)) (node (lf 1946378259) (lf 106115557138589) (lf 123709890896033) (lf 3375413)) (node (lf 123708011454621) (lf 125907840311429) (lf 136905372803301) (lf 3514795))) (node (node (node (lf 112710479126669) (lf 98966515908636) (lf 112710479126669) (lf 112710479126669)) (lf 4228243495) (lf 6107619411) (lf 16712114389)) (node (node (lf 6641530511650192507012) (lf 136354475212896) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9002857884217955877012) (lf 6241755165) (lf 3195139)) (node (lf 51131384602653) (lf 4228341815) (lf 59930162520101) (lf 3408193)) (node (lf 12148056197) (lf 745549) (lf 130307430383788) (lf 3178861)))) (node (node (node (node (lf 11074084997) (lf 3473785) (lf 11074084997) (lf 11074084997)) (lf 127005875364007) (lf 15906480325) (lf 140203773255855)) (node (node (lf 10134659219) (lf 139650057355316) (lf 10134659219) (lf 10134659219)) (lf 11216124826914795126800) (lf 1098999269653364884) (lf 8523833435)) (node (lf 47832446984199) (lf 8254890043) (lf 8523620447) (lf 3375385)) (node (lf 10551960982613844508694) (lf 1441187619047702576) (lf 61029808365639) (lf 3359055))) (node (node (node (lf 9597689991) (lf 3473791) (lf 9597689991) (lf 9597689991)) (lf 483373) (lf 14966989007) (lf 141303419363505)) (node (node (lf 29139004497941) (lf 126456722931776) (lf 29139004497941) (lf 29139004497941)) (lf 1466419) (lf 999917328870719638) (lf 1720444884026638398)) (node (lf 1261021641035644936) (lf 35738221977629) (lf 1144037465621479630) (lf 3162411)) (node (lf 35736342732817) (lf 1153027620231151776) (lf 1071983720075411622) (lf 3490135))) (node (node (node (lf 10268778631) (lf 98966247473176) (lf 10268778631) (lf 10268778631)) (lf 12685025453) (lf 132506252353743) (lf 2056437)) (node (node (lf 117108525670547) (lf 131955623329876) (lf 117108525670547) (lf 117108525670547)) (lf 29140480991253) (lf 53332555816989) (lf 141304358772929)) (node (lf 120407060603027) (lf 864795044787617948) (lf 9445746397716005126304) (lf 3506485)) (node (lf 123708011454609) (lf 1630279) (lf 1117024664621465828) (lf 3342691))) (node (node (node (lf 1140973575) (lf 116558702215196) (lf 1140973575) (lf 1140973575)) (lf 12819243183) (lf 14698586323) (lf 16443416757)) (node (node (lf 1237015) (lf 136354743648356) (lf 1237015) (lf 1237015)) (lf 34638307680279) (lf 121510733455517) (lf 3293443)) (node (lf 88521223397525) (lf 69823216672815) (lf 59930162274341) (lf 3547567)) (node (lf 125906229502117) (lf 1794253) (lf 62129856897071) (lf 3309935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x243e0d4836d0741 0x24461f085150959 0x244e391881d0fa1 0xbbe177866505f1) (w 0xbe607781fd06b6 0xbba48ac2cd0621 0x1af248bc0ef03ee 0x246e1c089198d32)) (q (w 0x61248ec471095d 0x123a48fc26304ca 0x922490c6ad0ca6 0x1af2491c387071a) (w 0x1b7c2b149258ca6 0x24a641687e2924f 0x1edc259492b900a 0x24b60a0871f0e1a))) (q (q (w 0xb92497c5190965 0x24ce1608931818e 0x12da49ac35705e5 0x20e43db49378a76) (w 0x24ee41c87629273 0xb0409e83030e3e 0x147c48d493d818e 0x2506416882a927f)) (q (w 0x153435689438f9e 0x251e2f484ed128b 0x163e2c786610b29 0x1bd42cac72f03dd) (w 0x16e24a4c0050de6 0x44409e494b8cde 0x253e2fd86ba929b 0x5a24a8c6690d95)))) (q (q (q (w 0x254e0c3818f064e 0x255625789390e3d 0x1af44abc6550605 0x1c2441e876912b3) (w 0x256e3dd87bf0e0e 0x12724aec65b095d 0x127a24ec4a50cc6 0xb0418144a58cd2)) (q (w 0x12424b0c11d12bf 0x20e441b496388e2 0x1af44b3c82912cb 0x25a634c852b0d62) (w 0x25ae238811d0961 0x474295895b095d 0x2504402496d88e2 0x25c631b86ad12df))) (q (q (w 0x24ba4b9c0bf05c9 0x159c2d3492f8216 0x20dc41c881692eb 0x127a4bcc68712ef) (w 0x20e43d5497b81da 0x202c32e497d8f6e 0x20b43bb480b8e1a 0x2606413879492ff)) (q (w 0x20dc4c1c8390f99 0x1a324c3c551130b 0x1b7c2ae49898cee 0x263636b86949317) (w 0x12b24c7c81d0eb5 0x20243de49918cae 0x24ec3ab47bd8fe6 0x265641687ac9327))))) (q (q (q (q (w 0x206c34349978f9e 0x266e3e889998e0e 0x12b44c1c9830f6d 0x267e3eb87d4933b) (w 0x1ae24d0c97f0eb1 0x20743d749a38d32 0x269e32986b8934b 0x206434349a9895a)) (q (w 0x1eb44d6c7051357 0x26c62388493135f 0x25ea4d9c6990d75 0xdbc35e497b8cfe) (w 0x1dd24dbc699136b 0x26643bc49b99072 0xe924dec3a51377 0x20e441449bf8eea))) (q (q (w 0x270e49d87749383 0x21fa4e2c1f10491 0x9224e3c87701da 0x26b43ac49c98556) (w 0x272e16082e7135b 0xb9a4e6c2b70789 0xd8c1d249cf8582 0x274e076889293a3)) (q (w 0x20e440149d5918e 0x23824ecc7ed13af 0x1e6a4edc89d01da 0x9041fd87470f96) (w 0x277e34888d293bb 0x224a4f0c2190625 0x279646989e38cf2 0x3844f3c2d105e5)))) (q (q (q (w 0x10d421c89a893d3 0x10e615b83bc886b 0x1d224d4c1f105dd 0x21e23a4c2410e06) (w 0x198c25d49eb823a 0x1d64416881893db 0x27c623e849e93df 0xc524f9c38b0621)) (q (w 0x39c44a49f58432 0x1afa44ac9c701ca 0xb3417949c78bf6 0x27e612e824893ef) (w 0x1d7a4fdc82d0eb1 0x1ec24fec7b30fae 0x21b23d8c7e71012 0x14fa4ffc8710b92))) (q (q (w 0x84c18a4a0189a6 0x28161c782489407 0xe9a4dcc9b9106d 0x1f5c3d94a079342) (w 0x225c0ee88909413 0x283615b823c9417 0x283e0e881cf1175 0x1de4508c81d1035)) (q (w 0xe9450ac6851427 0x28664ca8818942f 0x1af250dc8390fd9 0x19c41894a1d8d3e) (w 0x288632d8492943f 0x20da3a3c7470481 0xa141cb49d793ae 0x275c35d4a23864a)))))) (q (q (q (q (q (w 0x289e2238624944b 0x135a514c6e70c99 0x1a0a0afc48702be 0x7c411e4a2b9432) (w 0xadc1e14a2d8556 0x28c649284ae945f 0x49c519c1230019 0x134150823a946b)) (q (w 0x2a416781330492 0x3940aa4a37945a 0x13c40be4a39839e 0x28f6090800c9477) (w 0x29064598a3f824a 0x20ba521c9c30741 0x2074417498f931e 0x291e4c786b0948b))) (q (q (w 0x1ac2524c4f10d61 0xf642504a4b89b2 0x293e4b386ae949b 0xc04528c93b1051) (w 0x294e34c836f0d62 0x68c38687750741 0x1b8c2f188de94ab 0x1abc27488b711b6)) (q (w 0x35c0064a578d62 0x290c1804a5981c6 0x25fc4154a5b86de 0x55252ec3a112ff) (w 0x1a9c3394a5f81c6 0x298633b86928d4f 0x19dc531c5b10d25 0xfec4c087fa94cb)))) (q (q (q (w 0x1eea533c60b1303 0x29ae41e8a69903a 0x20743b34a6d895a 0x1af41808767907a) (w 0x29c640a86f894df 0x17d2539c837127d 0x99e2c5859104ce 0x128a539c70d14e5)) (q (w 0x29c43cb4a7589b2 0x1ac2538c3fb000a 0x1ac253bc7051056 0x29ee2a98a799286) (w 0xb8a53ec9c505e9 0x20543cb4a7f8582 0x2a0e32885829503 0x12b2542c2cd05e9))) (q (q (w 0xdbc1d24a878a2e 0x2a2e16083009513 0x1af2546c287010d 0x1c0c3804a8f930a) (w 0x1c5441287928e03 0x195c2c0470387f6 0x1c143d687e3091e 0x1f8e16986728e2b)) (q (w 0x2a46420899f0a91 0x1efa549c9391051 0x2a563b487bf8fae 0x9224f3c0dd13cd) (w 0xe7448c4a9785a6 0x20a441e854d0d62 0x1eec38687070f9a 0x1a6423884ad0f6e))))) (q (q (q (q (w 0x1a64356470d89d2 0x1eee1b78a8a8f6f 0x2a6627580cd0921 0x1ac254dc6790d1d) (w 0xe045374a9d8d32 0x154a54fc6990a3e 0xe141df4aa19286 0x26764ce854c9547)) (q (w 0x1532552c5b10d29 0x19d43464aa78392 0x22ac2f188ae9553 0x2ab652e86b09557) (w 0xb94557c9a10741 0x10f42f984029563 0x1532559c64d0c8e 0x9843224a7994f2))) (q (q (w 0x260c2a64ab58c9a 0x2ae610d88a4956f 0x2aee3228ab50bed 0x1aba55ec6a50491) (w 0x179c3574abf92fe 0x2b0e31686ae9583 0x2a7a393c70b0e4d 0x11642a84a9f8582)) (q (w 0x2b1e0608876958b 0x125c564c9a5105d 0x16442f083c70d5a 0x194c2484acb8b1a) (w 0x20bc3d98acd8d62 0x1d6c3af87070e12 0x1d0e3a182408eb7 0x2b3e00286f90df6)))) (q (q (q (w 0x1be637d86f90009 0x124237dc207153d 0x20bc32d87070f5e 0x1c1e3ad86b105ca) (w 0x1ebe142827d0779 0x2a7e173865b0921 0x191c326841b0bed 0x23342f188d095a3)) (q (w 0x2b5624186a695a7 0x2b5e06383410e0d 0x228a56cc4110d59 0x2a5c1884adb8436) (w 0x19e43494add843e 0x1a4a570c89315bf 0x2c424b4ae38cea 0x2b9e16682f095cb))) (q (q (w 0x922574c70b0ed5 0x16c456f4aeb842e 0x2bbe06389ce95db 0x2332385c70b0ec1) (w 0x1bec4514761879a 0x1ab2578c21b1126 0x7fc5734af38bc2 0x2bde3ad82e495eb)) (q (w 0xd040638af98caa 0x1b6445a4ad795ae 0x2b5c57888d515f7 0x2a94274886505b6) (w 0x2bf6564849095e3 0x194c3564aff8d5a 0x196c57f4b018922 0x19442c04b038caa))))))) (q (q (q (q (q (q (w 0x1e5e3cb83fa960b 0x922583c34f0491 0x21ec584c35b06a6 0x2c364bf86b49617) (w 0x29f6335832914f9 0x123c587c6530d61 0x1c143d6882b1623 0x201e40488069627)) (q (w 0x1f4e2a9863d0fa6 0x2bc4576caed1125 0x2c56122839295e3 0x1c8258bc1090279) (w 0x21f258cc759105a 0x9c1794b1b8182 0x2c7e13182f2963b 0x24f2590c0c705cd))) (q (q (w 0x2b1a591c1090702 0x2b416c4ac7818e 0xb6603a826c815b 0x212a592c6551369) (w 0x1eb424b4b2788b2 0x4241834b298e0a 0x2cb632a86bc9657 0x12597c9950e41)) (q (w 0x2caa379c6f50de6 0x13ac24846f58702 0x2cc619983ba9657 0x1532599c4eb0a99) (w 0xe2c3664b35837a 0x1c3628b870c966f 0x2ce623884e91339 0x2cee2488b2f0279)))) (q (q (q (w 0xc1259ecb2f0921 0x14342a64b3f8212 0x2d0e1e3848e9683 0x1c8e3bc881d0e45) (w 0x2a1a3bcc36d060d 0x2cea5a2c517156e 0xb041824b4788e2 0x2c426c849e9693)) (q (w 0x2d3628c88ee9697 0x2d3e258865b0609 0x5025a8c3d90b21 0x2ab2391c3a70e46) (w 0x20ca5a9c69906de 0x20ac35647098e12 0x19941884b558e0a 0x2d66061814296af))) (q (q (w 0x231a5adca431515 0x143425c4af195e2 0x29945784b5d81fe 0x2d7e28c855095e3) (w 0x2d8617286550d61 0x1c1638287591056 0x2d6a3acc7770741 0x260c2a84b5b8682)) (q (w 0xf6424e4b638966 0x120416a867296cb 0x2da61a286b496cf 0x2d825b5c65505c9) (w 0x161a5b6c8330ebe 0x25b25b7c7d70fd2 0xdb4545496d8702 0x2dce0d1815496e3))))) (q (q (q (q (w 0x2dd61a480cd15ed 0x1bee33b86fb11c5 0x211a5bbc69911a9 0x54c0a7806714b2) (w 0xd240d181b501fe 0x1dac52b854d0612 0x20e43bf88290f9a 0x24fc1c088371086)) (q (w 0x19d402882070a3e 0x13a446a82c10cee 0x6dc3ac476b96ee 0x1ac4415882d06da) (w 0x13a45bb876b0682 0x1bee4518af10df6 0x29e23accaaf05c5 0x1ab23b5c3490356))) (q (q (w 0x86c37d482b8bc6 0x20de23e84b88df7 0x295e2f383470d5d 0x267237dc6fb14c5) (w 0x5524cec519036e 0x21ec52c8a6380ce 0x68c0da81ab1092 0x11c428c899d1672)) (q (w 0x1b64578805107be 0x212646484e90df6 0xd72143c2870111 0x1f5c5b6435d864e) (w 0xd2443d499d8f66 0x2a5654a84b0955f 0x1b642d88a61116d 0x12b259cc8490df6)))) (q (q (q (w 0x6dc5ad4b6d8ca6 0x2ce659c820706da 0x2ce42d88a611571 0x2d5c34948499092) (w 0x12e409488a29573 0x55259cc6930cc6 0xc1c032876314aa 0x12e41b180ff146a)) (q (w 0x1a4c32f86630da6 0x2ce41608af70162 0x1d8e2748341040e 0x1f543eb876916e1) (w 0x2c40a781a30a9a 0xd0410382c115ee 0x15323eac50d09d2 0x2ae44514a55836e))) (q (q (w 0x1d8c25a86c50faa 0x212453288c7116a 0x16d42d886fb0db2 0x2c1a2d8caed15e2) (w 0x98c1af46fb86aa 0x1f5628f854c8ec7 0x1a643b5c4f10ed5 0x16c62d88aa49093)) (q (w 0x299635c89d70c71 0xc1a4c9c99305c9 0x123a4e1c3a51386 0x11f42504ab99592) (w 0x2bc627a8b7495db 0x2a9446a86d71195 0xdd435e4aa58b62 0x19642c14af78a56)))))) (q (q (q (q (q (w 0x193420d8646960f 0x289651286389673 0x12c45abc6570b4d 0xefc15386fa96eb) (w 0x30443c4b798786 0x30427a896296f7 0xf14158892296fb 0x17ec35c4b7f877e)) (q (w 0x2e0e27a84909703 0x2e160ac815b13b9 0x1a425c3c81d1079 0x1b843474b898cee) (w 0xe525c6c5d11717 0x4c25c7c243048a 0x9225c8c009000e 0x1b943484b938c36))) (q (q (w 0x1f925cbc679172b 0x14cc25b4b99948a 0xb3458e8ae69737 0x120c29784b6963b) (w 0x4ac24284ba973b 0x2e86095800c973f 0x2e8e1e2825d05dd 0x16be32585af0c9d)) (q (w 0x2e961c585350d9d 0x25f648e897d0921 0x2e9e1a883590491 0x4ea5d4c3c70b25) (w 0x27043f64b3d967a 0x159c2f185a90d5e 0x270657e86b08fdb 0x2eae34c8afd89ea)))) (q (q (q (w 0x75c1e24bad8182 0x13c0288312975f 0x2ece0f382ee9763 0x325dac50b0ab1) (w 0xbcc573809f004e 0x111c3114bb7859a 0x181430389dc9773 0x2ef632b85aa9777)) (q (w 0x54a5dfc56b0b71 0x17ec3f64bc18086 0x7c17a4bc38d32 0x246a5e2c0e902aa) (w 0x24ac31c4bc78a56 0x2f2615483c29257 0xf0c1e28389174d 0x9245d38aa29797))) (q (q (w 0x2a8e5e582b30552 0x1aca5e6c6510b4d 0x2f4624a8bcf9592 0x16023f2c81d0fc9) (w 0x2e1c3f847b18f62 0x1fce40487f2970f 0x15825e9c45f0ac1 0x15725eac45f0a66)) (q (w 0x2e125ebc52f09fa 0x2045674b858102 0x6840ac815700fe 0x1aba03fc1a7033e) (w 0xf7c2df40818bc6 0x178c5b787b282af 0x1f9e40487e696df 0x20260a9801d029d))))) (q (q (q (q (w 0x1a525ecc5cd15c5 0x2f763708bdb8ba2 0xbd417983250ec5 0x2f7e13e83c28ec7) (w 0x2f861b180ff0621 0xe141c482b30491 0x16ea5f1c3bf078a 0xc3a5f2c20707be)) (q (w 0x1eb45884be7843e 0x206440e882d105e 0x291440d47ad9036 0x1a0c522c6b11037) (w 0x12c25f4c6991623 0x24e440b4bbd977a 0x2fb634184b317d7 0x1a0a5f7c4f517d1))) (q (q (w 0x2fac257497792ee 0x2fce2388bf18d06 0xc3a5fac3850491 0x25dc48c4bf78716) (w 0x7400f82ee97f3 0x2e9636f8ba497f7 0x28663418a190921 0x2ff646f85fb11b9)) (q (w 0x2ffe46e847111d1 0x16ea4fcc27f13f1 0x2fac3414c01808a 0x301607684a09807) (w 0xbc2603c52b17e5 0xbd2604c6610cde 0x3012605c6610cde 0x1b32606c67f08fa)))) (q (q (q (w 0x248c1e18c0f8506 0x304e1c089689823 0x1a0a380c7010009 0xd8c1df4c159036) (w 0xaa437d4c178666 0xe245ef830e9833 0x2cde32f8b3697bf 0x1bea60dc2210625)) (q (w 0x30761e283c30712 0x25a260fc3250729 0xe445024c2186ea 0x308e27a86b0940b) (w 0x1ad2612c24706bd 0x80c17a4c2789ea 0xa241874c298cfa 0x245414283129857))) (q (q (w 0x17843254c2d859a 0x30c62b385a8985f 0x30ce48a8c2d183d 0x11c461aca2b1705) (w 0x2c7e58f82f4986f 0x1a0a61cc5350971 0x1c0994c3b9032 0xd8c18a4c3d8012)) (q (w 0xccc5d94c3f840e 0x31062fc86d29767 0x30861a284f51841 0x24523bec77f0ef9) (w 0x159c2d54c43940a 0x2bdc53584ae988b 0xbca535c6990a56 0x2452619c2cd1866)))))))) (q (q (q (q (q (q (q (w 0x2af43664c478716 0x312e2388bac9893 0x3e2626c0a50ce5 0xc3a627c00b000e) (w 0x2dbc2494c51809a 0x1fc640e87f096df 0x2e0a629c50d0ab9 0x91c1b04c55819a)) (q (w 0x19ac3664c578486 0x316e2b585b698b3 0x12824bec47112f9 0x2c341d14c5d8042) (w 0x1c2435a4c5f8bc6 0x1dfc39647098f66 0x1ece52789188e5b 0x26f2527c69915ed))) (q (q (w 0xd1443c4c6186ea 0x1b3c30b8abc98c7 0xd144434c658da2 0x31a61a2887c98cf) (w 0xf441fd8a810f05 0x31ae2f185e51503 0x306660e8c1917c5 0x30761aa82b30789)) (q (w 0x2a32636c52b1231 0x19e457340498092 0x2a1633c8a84951b 0x24d2056c32f0159) (w 0x19ec5a8432f81ca 0x2d4633f8c04926b 0x29f2602c11d0ef1 0x170c5e14a7d8cbe)))) (q (q (q (w 0x10d629384349787 0x123f6c5c30fd9 0x1bdc00246ff8dfe 0x1637e80048def) (w 0x90237ec73f0481 0x1d14120473f8e82 0x1d063a982ca8483 0xc8a165c7550595)) (q (w 0x1dbc19147458eda 0x1d4e3c983fa8647 0xfea3aac79507f5 0x1e6c1fd476d8f32) (w 0xfee3ce83fa8edf 0x11ea21dc79f0875 0x1ea423d47938f4e 0x1e563e184c888f7))) (q (q (w 0x15a2264c7c50991 0x1f7c2b447998fba 0x15a63ed85688f37 0x19723cec80d0cb9) (w 0x204c32e479f901e 0x1976408865c8f4f 0x10ea3a2c8390e89 0x20b43ca443b9072)) (q (w 0x1e76416879c8f2b 0x1c923cfc81d0f3d 0x1f5c39547258fae 0x1ca63bf87288e57) (w 0x1cda191c77f0645 0x20943c44737904a 0x1bf641286fc8eff 0x15a23a9c8250ea5))))) (q (q (q (q (w 0x209c3984569904a 0x1bde41386f68e63 0x1d5239fc8270e7d 0x20543884755904e) (w 0x1cce40a87328e23 0x1e0a39dc8150e75 0x20543c64783902a 0x1d0640a87408f13)) (q (w 0x1e623c6c8150f25 0x1ff40024793902a 0x9063fe8240800b 0x1e123b6c7fd0ed9) (w 0x1f2c3c747858f96 0x1e663e587a48f1f 0x1dba37fc7cb0dfd 0x1dcc389476f8f96))) (q (q (w 0x1c763b9871c8e27 0x2c723a8c7730ea1 0x2b7418a47738cf2 0x1ea61668a368f4b) (w 0x1f0e35a85e10b25 0x285a3e2ca15074d 0x267462a47cb86ea 0x2b3a3ebc0cd09ea)) (q (w 0xc0a3edc2c50586 0x16ea3eec36d023a 0x2ba418147df8436 0x2f1c406c8430ffb) (w 0x203e08e82c10702 0x1912408c763061d 0xaf2409c5ef08c6 0x5c435642bd84fe)))) (q (q (q (w 0x1cb44a0819f0102 0xe045e388431076 0x5c62f186990a56 0xbca40ac38112c1) (w 0x19ac3528b1f06be 0x1a144f782e4903b 0xbd2413c2c1104b 0xc42416c1f905a2)) (q (w 0x284c1d04839940a 0xdd4509c687133b 0x26764ce8684946f 0xcfc51b4add86ea) (w 0x174c3078646963b 0x14a4291876e98df 0xdd41b688b298e3 0x31d616087dc98e7))) (q (q (w 0xa6c50b4c77915e 0x31e650a890e942f 0xb3463dc1f705e9 0x22ac2e488ae98fb) (w 0x32062e488cc98ff 0x240a40ec65f1039 0x32641c5c50b92 0x117c2ac4c858432)) (q (w 0x12040064c878a6e 0x322e1b688a29913 0x8e4187838f13f1 0x183c2e9894b0476) (w 0x2e140d04c8d8436 0x20e0d08083033e 0xdb4160899312c1 0xd144dd890e9327)))))) (q (q (q (q (q (w 0x323e1c683c2970b 0x2fd2503ca0705c5 0xf141df82a70562 0x3246227809297eb) (w 0xf3a649c02705e1 0x19443564c958f02 0x325e49489410b06 0x326623a847314e1)) (q (w 0x125a583cb070605 0x28841724b2f965e 0x1c1a64dc9fb132a 0xa9c124470795f2) (w 0x40c37c4af98562 0x28762888a1c993b 0x327e228845507f5 0x1532650c0dd0019))) (q (q (w 0x4244ac4ca38a26 0xb1c56749598702 0x329e4c2854c994b 0x40c654c2c90605) (w 0x136c288854c9957 0x32be00d8496995b 0x4f2658c4db1945 0x100a659c0b70202)) (q (w 0x196c1814cb58a72 0x265449d8491196f 0x42409e87210e3e 0x16002871a9973) (w 0x127a38dc0f3093d 0x17ec2d34cbb81ea 0x1c40494cbd8ace 0x330622a8552997f)))) (q (q (q (w 0x3272661c37b0d79 0x4241814c9d821a 0x331e2748552998b 0x236c664c6990101) (w 0x1bf43b8834c9997 0x325a18fc31f069b 0xf723b8c5e309d2 0x128c666c421004a)) (q (w 0x333e33f80f3031e 0xcec668c69d0d61 0x33560968ba099a7 0x335e13982750d75) (w 0x336613982750d7d 0x336e22e87530f41 0x641e787010f0d 0xc843a0874299bb))) (q (q (w 0xef41aa8c648e83 0x338636e838b19bf 0xc1a671c6590b55 0x1ad2672c27304e2) (w 0xf2438a4ce7849e 0xcdc66847158bd2 0x1600280d499a3 0x30c206ac03b0b55)) (q (w 0x207a674c27504e2 0x1a242c18ceb8fce 0xf2464c4ced8ace 0x169a677c491092e) (w 0x352678c431086e 0x1c9c41140d58072 0x33d6344814119e7 0x193267bc407079d))))) (q (q (q (q (w 0x159c2c04cf98c1e 0x33f61c583bc99f7 0x33fe20784150b0d 0x1b42680ccf30d15) (w 0x159c06a4d038c1e 0x341e23e84a29a0b 0x146c2a8842f0d71 0x17ac12786ae9a13)) (q (w 0x34361b483a09a17 0x343e33f847d0e35 0x32688cb050d5d 0xd9c1d04d138056) (w 0x2a0c6854d15866e 0x9446734d0b8bd6 0x1b4c30786f099cf 0x147c5fc4d178d9e))) (q (q (w 0xf7c28684bc9a33 0x34761b883a49a37 0x142268fc6a10d75 0x2482690c4a1083a) (w 0x17b2691c4070816 0x182a692c76f0ff2 0xd0c5674d279002 0x343619b8d0c9a53)) (q (w 0x16e2695c3730749 0x3192696c613043e 0x1b741c58ce10566 0x34be1998a9c99c3) (w 0x123a698c6670da5 0x2c941814d3388e6 0x3192592c93b12ca 0x312269ac6dd1246)))) (q (q (q (w 0x1b7415982a91246 0xd5c07989f69893 0x259435e4d378cfe 0x34ee5cc85809a73) (w 0x34f62f484070d5a 0xf7269fc767127d 0x350624f84a1083a 0x2a726a1c00901c2)) (q (w 0x329c48c4a5d94ba 0x351634c8a78994f 0x10742014d478a3e 0x2ab26a4c49f0942) (w 0xe82556c4f1068a 0x14443cb4abf957e 0x111c3694d4b8a36 0x353e274854c9a9b))) (q (q (w 0x153222bc4570aa5 0xaa41244d5189e2 0x19ac17a4d538566 0x355e0e983c49aab) (w 0xbba6acc0f50019 0x24ec1814d5b86ae 0x1ab26afc7751abb 0x2c341d34d618d36)) (q (w 0x3562586c3430bce 0xdbc5924d5981c2 0x26fe1b789bf164b 0x265e2a689970921) (w 0x1882649cc9305e5 0x12140064d638516 0x15344c286b89acb 0x359e30a8aba930b))))))) (q (q (q (q (q (q (w 0x35a60798b0905e5 0x34726b5c6d50d19 0x266c2a64d1d8526 0x35be4cd85529adb) (w 0xc0a6b8cce90749 0x35d60848d7386da 0x15426bbc41f07b9 0xf41f34cf199e2)) (q (w 0xf443c287f89af3 0x96400c8d7b8bda 0x28242474d7d8922 0x16043298d7f8fd2) (w 0x360620385e91a7a 0x26542f483c91241 0x19546ae49219282 0xdb44878aad0eea))) (q (q (w 0xdb40d04aad8212 0x82c18041a18212 0x8341824d5d86d6 0x1d0c37f8c9d1b07) (w 0x10ac2d34c9d8e8e 0x33c66788d85885e 0xc3a6c3c51d0aa1 0x178435a4d898426)) (q (w 0x363629c84b69b17 0x125a3bcc1090ef1 0x2c426c7c3cd018a 0x28443414b118ca6) (w 0x15346c9c7d11b23 0x16dc55285b89b2b 0xd043574d978d6e 0x366e22383f29b33)))) (q (q (q (w 0x13ec2014d9d8b5a 0x126c6d0c5011b3f 0x111425a83f09b47 0x13c44a24da5809e) (w 0x3941794da7837a 0x36ae3ce883a9b53 0x29962fd869914c9 0x36b641d89410101)) (q (w 0x5c26d7c6d70d21 0x19dc2504171823a 0x178c34c8a249b63 0x36ce2388a18944b) (w 0x1b7c49183551745 0x36d62f18d109747 0x2f46328865717a1 0x194c3f48a090929))) (q (q (w 0x12565e886b30b02 0x30ea359c129029d 0x210435d4bd19252 0x183c6244db78f7e) (w 0x292e1998a4a9893 0x12ec299804507e5 0x10c6004db98972 0x36ee33a8dae9803)) (q (w 0x12ba6dec6d90d21 0x153a6dfc7cd1272 0x10c0a84dc19286 0xd046da4dc38626) (w 0x178c69d86b49b6b 0x36fc2a64d3b8682 0x371609484b89b7f 0x2fc26e3c4f11b29))))) (q (q (q (q (w 0x147c4244dc98a32 0x1a6453b883a9093 0x13c41a48a779232 0x104e209817c9b97) (w 0xd246e6c65314f1 0x15343e7899518aa 0x24e448e4dcf89d2 0x4a450f84ba9ba3)) (q (w 0x375636a86949ba7 0x375e22385ad0c41 0x2e9a6ecc4590c79 0x1ba608c3591822) (w 0x11141f947038e06 0x12ec6eec4b91bb7 0x1ccc38b4ddf890a 0x378649183be8e2f))) (q (q (w 0x49c0a94de3983a 0x379e28c891c9bcb 0x154a6f4c11d1239 0x2e6435a4deb9b26) (w 0x53c02081549bdb 0x29e43298dbe9bdf 0x1bcc3c083d09be3 0x2a8655086b49be7)) (q (w 0xeea6fac67f05e5 0x7fc2c64df786b2 0x4746e84df98be2 0x16dc2d885b89bf7) (w 0x2d7e0db8b5e8b63 0x1a3a6fec8170d05 0x30aa6ffc6d50bae 0x11f425d4c2b8516)))) (q (q (q (w 0xb3462889149c03 0x380e225862098a3 0x15326c9c5c91b25 0x17343474e05951e) (w 0x381e30086b88b9b 0x169a21ac4350875 0x18da21dc4b30f7a 0x17ec5c087bd93ae)) (q (w 0x382623e849a93af 0x1b443678c2b1579 0x206c3564e0b940a 0x383634c86831037) (w 0x2dd649c8a1b16e9 0x301a6e8cdd10e3d 0x210448c4e0f8216 0x2e1c35d4e118f7e))) (q (q (w 0x2ed60eb8bb49c27 0x247270ac7b10925 0xd6c57a4e178a1a 0x38660778c2895eb) (w 0x160a70dc12d1c01 0x36fa70ec5670b86 0x13742878e1f88ee 0xd0c67383a69c43)) (q (w 0x1a644bc86ba9c47 0x32ac1058ca49c4b 0x1242652c3070606 0x12c2713c4c10986) (w 0x2fac3434e298222 0x38ae4d7848e97d7 0xf141df832b13f1 0x38be49d88169c5b)))))) (q (q (q (q (q (w 0xb04718c3030d0e 0x38d62b586729c67 0x12e271bc2c105c9 0x1b942ae4e39825e) (w 0x126c014849e9c77 0x4f271fc6771c7b 0x77471d4b2f965e 0x39060328a5e9c77)) (q (w 0x4f2721c1bd0aa5 0xb446894e458e4e 0x4f2723c2ef05e6 0x72409e4e49817e) (w 0xd5c72384a29c97 0xdb41d24e4d81e6 0x30427584969c9f 0x145c1b7895a9ca3))) (q (q (w 0x2b0e56186ba9ca7 0x2b1272ac9fd05c9 0x6ac6df4e57836a 0x47472dc5191cb3) (w 0x397e40b86869cbb 0x1a1c40b893912d5 0x3986233855e92d7 0x12b2731cbeb0961)) (q (w 0x7e41774e6597d6 0x39a630786ca9ccf 0x1b4203cc07912a5 0x39b630a8e6b8a6e) (w 0x20b2737c0cd05c9 0x2084343482d8cfa 0x38b671682ee9ce3 0xc0a601cc031c51)))) (q (q (q (w 0x7ba739c10906c6 0x2ba46ba4e758e66 0x1ff63fe87c09cef 0x12ea73cc70b0fd5) (w 0x53a73dc4b9088a 0xb046624e7d83ba 0x3a06033814a9cff 0x3a0e24f841d0941)) (q (w 0x24da690cd21093d 0x14ec25c4e8587d6 0x357e6af83a09d0f 0x6c42a64e898682) (w 0x3a3633c82f29d17 0x53a6ffc6751bfd 0x1b9434a4e8f83a2 0x3a4e1c08e7e9d23))) (q (q (w 0x75c2af4e9595d2 0x3a66280849c9d2f 0x3a6e25b804f0971 0x12f274ec4d302d1) (w 0x6dc1d243ed87da 0x11f474d4e9f86da 0x1cae39587689d43 0x4246ba836d033e)) (q (w 0x3a8e02684ba833f 0x1b3a2ebc5d70d29 0x2e026b1c6cb1ac6 0x3a9e28b8ea58d32) (w 0x2b12754c05f0475 0x29cc40b4eab838e 0x19547184a738d0e 0x3ab61a482e49c63))))) (q (q (q (q (w 0x3a6a757c2b71d51 0xb043ce4eb18cd2 0x3ad60dd83a09d67 0x2462756c2c11d59) (w 0x17ec7124eb792f2 0x39c63928e709d73 0xd5c7334ebb8282 0x3afe0d783a09d7b)) (q (w 0x2ba43ee4ec186da 0x3b163438ec39046 0x26d634c89791369 0x1a2441181091c89) (w 0xb4424280ae9c8b 0x1562763c12301b2 0x120424f4ec98a6a 0x3b364dd83a69d97))) (q (q (w 0x49c1f64ecf837e 0x3b4613585f487db 0x2c5a769c56b0b21 0xdbc1cf4ed58376) (w 0x14c435184d69daf 0x3b6e0ee85609db3 0xc0a560c3431581 0x3b7e1608edd86de)) (q (w 0x3a6a770c2690be9 0x17543494ee38906 0x3b9e2ee86949dcb 0x27c2774c34105c5) (w 0x25ca775c67701ce 0x79c2c74eed8582 0x29360758a4c9ddf 0x12da778c5190a99)))) (q (q (q (w 0x10042658ef387e6 0x62277ace830a12 0xe8277bc1cf01ca 0x3fc6b94ef9836e) (w 0x3bee07689f09ae7 0xe8277ec4830971 0x4946e14eff8682 0x183613c860c9b87)) (q (w 0x293a780c38b0629 0x2044148f0392ca 0x86c1894f058d32 0x3b433f82f49e0f) (w 0x8401481509e13 0x10c0228dd29e17 0x3c3e1ff853e9e1b 0x2c72788c2bf05c9))) (q (q (w 0x19f417a4b1d8352 0x36417a4f13859a 0x3c4a78ac67d03f2 0x31c4a64f1383f2) (w 0xff422f8d669e2f 0x25741824d678db6 0x364074800c9e33 0x12e41f78d649e37)) (q (w 0x38c0064d65897a 0x3c7e14186229e3b 0x3c860fc82cf05e1 0x8ea4e4c2a11391) (w 0x398a791c217054a 0x13041fd4e6388e2 0x1a644a24f25882a 0x9e41074f2789d2))))))))) (q (q (q (q (q (q (q (q (w 0x1f7a794c5a70b56 0x1a644c24f2b8ad6 0x1a42797c4e91e5b 0x33c3804f318cf2) (w 0x13a45894f33817a 0x4444ae83029627 0x392279ac9391276 0x1f6c1724e49834a)) (q (w 0x36362418d8c8fb7 0x292634c83491491 0x12f279bc3470d61 0x173c7954f398252) (w 0x39d673a87429e57 0xd1c17182570d69 0x2f7a79dc94113f6 0xefc5d38c110cd6))) (q (q (w 0x12c25efc38b0dbe 0x2ba449c8305007a 0x304608f8823102e 0x6dc23884e91b7d) (w 0x1fec3054f3d8a32 0x12bc4bc89249e7f 0x25e6295837517d6 0x29e27a0cd010279)) (q (w 0x30a27a1c4f1068a 0xcb46264f4581d2 0x3d1e1c48d88989b 0x31ee33f80f518f5) (w 0x26724f0c12d13c1 0x50a7a4c3450352 0x4f2679c68719e6 0xe245014e719ce2)))) (q (q (q (w 0x25e608589789e97 0xcc410c80a70261 0x6a41d04f4d861e 0x2efe10f8bbe9e9f) (w 0x3d4623381db0121 0x54a4d3c9a7095d 0x19c417a4f539e1a 0x19cc2d984be9eab)) (q (w 0x3d5e0f882348b67 0x35aa7acc7670d75 0x107c1ed4d6b8bba 0x3d760ee83c29eb7) (w 0x1ae27afc6d70d1d 0x2a6a7b0c6990a2e 0x13a44b14f638db2 0x3d9608e830492c7))) (q (q (w 0x3d9e33e834f1e41 0x307437d89231791 0xe2c5174bc99bc6 0x16e422383f09bc7) (w 0x49402f814a9ed3 0x3db62e9823a9ed7 0x3bc27b7cf690fbd 0x17445304ef18362)) (q (w 0x3dce0d885509ee3 0x330270bc0ff1c2d 0xccc1de4f7589ce 0x3de64d682e29eef) (w 0xe8221fc43f0ac5 0x145c5534f7b86ea 0x1a3c3308d96954f 0x1a3e36a85d10c1e))))) (q (q (q (q (w 0x3b9a4fec9fd0921 0x1940aa4f7d8dc6 0x76c23385609eff 0x127433d8ccc9f03) (w 0x2e027c1c49f031e 0x19ec24f4b87970e 0xec418a4f858a06 0x109c7684f8782a6)) (q (w 0x27c633b89f09da3 0x321a77dc67f1df5 0x17146224c878db6 0x3e262e28c30988b) (w 0x3a1a682c5c51a09 0x19f457a4e8788fa 0x32ee33f8cba95eb 0x3bda791c5d31e45))) (q (q (w 0x19f47904ef786ae 0x32f62e18cbc9e43 0x350a676c5c519d9 0x13cc4904d438cfe) (w 0x6860d781a09243 0x34726efc00b1bbd 0x102469e4d1d8366 0x35a633f8d689a7b)) (q (w 0x67a5e4c6dd1791 0x19fc726419f835e 0x1f5e1a487d69c9b 0x2c32685c24d1a15) (w 0x13cc6c04b0d8532 0x3c561688f149b03 0x1c526a1c4811a85 0x13cc691471589e6)))) (q (q (q (w 0x136c27383fa9a47 0x1a2464d881889b7 0x3e360f582e69f17 0x25f2730c6db1cc1) (w 0x24e478c4f8f8222 0x4142584f199276 0x39e42c24f9188f2 0x374409e4e7985ce)) (q (w 0x1ac45648b829ba3 0xc02564c6550cb6 0xf727c9c31b063a 0x2d44741802b0b12) (w 0x327cac0ed0cfe 0x44409f4f9780be 0x3e0629a8f809f33 0x12ba7cdc035041d))) (q (q (w 0x11145004f9d820a 0xc0a500c4bb0972 0x3e7e08486891c5e 0x123a7d0c3e114e1) (w 0x1c046f983fb09c2 0x45c16483049f47 0x13cc56c848e9f4b 0x34a27d3c941132a)) (q (w 0x124424786b10032 0x342694c941132a 0x53a7d4c6f30e32 0x5527d5c12301b2) (w 0x85c77a4fad83ba 0xecc61e82330df6 0x19fc0aa8e3d02a2 0xd5c1668065000e)))))) (q (q (q (q (q (w 0x19c407681f705de 0x147c5a64ef598f6 0x3ebe2788aa0969b 0x23427d8c657095d) (w 0x2f4470e4fb39902 0xe045184fb58bc6 0x2fe27dbc11d0a56 0x3eee2958fb98702)) (q (w 0x2027dec2150465 0x3c546a14a839506 0x3b46f7800d1e2b 0x23cc7da88f09f7f) (w 0x186c0f381f911ea 0xa3c11985c10c2e 0x1bec1d483b30476 0x19c47ca87a8851f))) (q (q (w 0x3ed617987a985de 0x11c7df867f051e 0x17c0a88127009a 0x3bd478a800d01da) (w 0x49c33f8fb4808f 0x34076805f02a2 0x3eea147cef51e2a 0xa3c1d9823b0b82)) (q (w 0x1347df804711f2 0x494454812711ca 0x34076805f02a2 0x2e22023cef51e2a) (w 0x1ea47464fb5876e 0x49c02388f71f6a 0x3c54006805f02a2 0x11e77a80ed1f7e)))) (q (q (q (w 0xbcc3d4c6711a81 0x3c56076867f1cce 0x234a6f6cded1c39 0x3b411881551f6a) (w 0x327dacef51e2a 0x5527dfcef51d52 0x3efa7e0c3b3045a 0x3b47e081f91a86)) (q (w 0x3f066a1800c9f7f 0x3efc1138151009a 0x3c5407681f91f6a 0x3ef41244fb59dea) (w 0xb44006805f1392 0xd3c7da82f51f7b 0x3b433f8f1506aa 0xd3c7de4f159dea))) (q (q (w 0x19fc17782f506aa 0x3f027dacef501da 0x54402681f91dea 0x3ef60768fb5044e) (w 0x19a428686cf1699 0x2fc46e388809f87 0x49c7ca846f1f86 0x170478a8357008e)) (q (w 0x5541db83a90346 0x3efc118815101fe 0x3b47da8fbd051e 0x3bd47da81f91f82) (w 0x6ac0da8846808f 0x2e4e5c985be851f 0x3c1a77ac45911a1 0x10fc2ae4f158cca))))) (q (q (q (q (w 0x15244c1891c887f 0x47c7d4498389d2 0x157a7cac111022e 0x381a7dac4630a0a) (w 0x86c5fb4e078ca6 0x261e4c38b809f7b 0x1a1a23dc4c308f5 0xd0c35844c3948a)) (q (w 0x3844168d429f7f 0x13402884bc9f83 0x10402284bc9f87 0x42c29589a69f8b) (w 0x42c29184ae9f8f 0x3f2e71886ba9f93 0x1e46380879107d1 0x50409e8037018a))) (q (q (w 0xf2c2494fcd9966 0x1e2c3aa86f7018a 0xc1c655803d07d2 0x24e47148fcd0332) (w 0x148c5748727132a 0x2fcc4118819102e 0xf2e08584710d12 0x3f36290852713b9)) (q (w 0x3f3e41a877d073d 0x128a498c2c31261 0x502251c6610cda 0x3f4e0858fd1835e) (w 0x3f562a884090a99 0x2a7275fc3751d7d 0x86411d4fd78682 0x176c47d4fd980be)))) (q (q (q (w 0x1cf41084fdb8baa 0x132c29f4fdd8dfe 0xdd428f89188a7f 0x3f8614b89dc9fbf) (w 0x3c547724fe399b6 0x3f964a583129e2b 0x16e27f3c0c71561 0x3fa62b5821b0b9e)) (q (w 0xfea7f5c2070465 0x18943244fed9e66 0x210c3be83a09fdf 0x6dc1ba8fdf1fe3) (w 0x164379870e9fbf 0x1d0c39d820e9fe7 0x2b8e2ed8ae29feb 0xec3ce82dd1f51))) (q (q (w 0x640b98575012e 0x1ac435684ad123a 0x25045348491091e 0x3d8441d883d132a) (w 0x145c23886991e5e 0x35460e18d5085bb 0x21825d7cba7175d 0x3fde1b1838b12c2)) (q (w 0x181c1bf8f591515 0x4ac25c4f598416 0x164c4364ff9890a 0x19bc33285e10bc6) (w 0x8ec00f82349ff7 0x3ffe0ee85629ffb 0x40061358269031d 0x3f160938fc50299))))))) (q (q (q (q (q (q (w 0x13e2801c129106d 0x12f2802c7530f8e 0x2522803cd6507e6 0x252617182e5002e) (w 0x18457c80730111 0x1ae42168636a013 0x201c40b89650c02 0xfbc2dd500b903e)) (q (w 0x25c7d4500d843a 0x404613a860aa01f 0xc5441c8213152d 0x13d40668b60a027) (w 0x1b4a5b0c94113f6 0xcfc7375015940a 0x405e2748a549cdf 0x406616081110605))) (q (q (w 0x406e295810b095d 0x2a7a80ec21b0b7d 0x208c40c870b132a 0x407e02283f0953f) (w 0x1632810c0b1139d 0x19c45a850238b9e 0x3b46f782f31c8e 0x1e241f450258cfe)) (q (w 0x4745f950278f2e 0x40ae0948312a053 0x40b60a9809f02a9 0x2892817c699129d) (w 0x14945dd4a258bf6 0x4fa818c6bb1232 0x11f47795033818e 0x277281bcea1206b)))) (q (q (q (w 0x3ac7d650398bce 0x40f60758154a077 0x3eda81fc4c113b9 0x1a1c40b893912ca) (w 0x41060888f189f6f 0x38a2821c1110965 0x52a822c3050cb6 0x45c257504781c6)) (q (w 0x2f060268bc0a093 0x412e09180db02a1 0x26fa826c12902a5 0x26fe28b81c90222) (w 0x38a2827c42d14e1 0x208c5748111196e 0xe9265bc8171272 0x12e2828c375035e))) (q (q (w 0xb341875053943e 0x94c12c8582a0ab 0x41660948314a0af 0x1d2282dc27b13b9) (w 0xe7a82ec335067a 0x170c51249a19342 0x417e332830e944b 0x2772830c4e915ad)) (q (w 0x419619b90638686 0x419e1b180ff062d 0x2ef61f2811f1779 0x1ab2834c1c90749) (w 0x33dc835c69b09c2 0x41b6085891c99ef 0x3b32837c2911379 0x14475150718366))))) (q (q (q (q (w 0x41ce02883f29d47 0x277283ac3411d99 0x24ec5b850778bfe 0x290c80c50798eea) (w 0x41ee34c86ae9487 0x41f60f385e31c39 0x3f7a83fc29913b9 0x25c4a450818682)) (q (w 0x83416082e50606 0xd043dd8ac10102 0x210c3858ae90d32 0xdbc817883b1282) (w 0x421626e8bbaa107 0x17ec34c8dad0d75 0x421e28b85489b5b 0x20431c839b129d))) (q (q (w 0x1fcc4a08803107e 0x17ec2f187ef1436 0x31c64d439b8d32 0x200e1ba86be8fe7) (w 0x2032844c0e7029d 0x26dc4ad880d92ba 0x2e02845c36f0222 0x16c0a9508d94da)) (q (w 0x3f3e7e78080a11f 0x424681789b9073d 0x3272025c04b07e5 0xd8c68c5093816a) (w 0x410e28b9042a12b 0x1ae284bc2c305c5 0x1fda84cc51b0c0a 0x31c7c5509b8dfa)))) (q (q (q (w 0x42761b48d1e9f17 0x1ab284fc2790e91 0x36ca850c69b0982 0x327a851cbf3026e) (w 0x42962a6855109ba 0x429e082810f0e01 0x42a634e83390d5d 0xe7a855c24f13b9)) (q (w 0x42be1a190ad8532 0x3bfa858c3c71361 0x31c7c750b38392 0x13c459a4f8f89d2) (w 0x42d62748d94966b 0x411285bc29513b9 0x41160888037006a 0x16285cc03d0e01))) (q (q (w 0x1c4e1fd8713035a 0xe8285dc73f0e71 0x102431b50bd86c6 0x20644a085e50d5a) (w 0x842204c81f100e 0x10244ee50bba176 0xdcc1b48746a17f 0x253e5e6894ea183)) (q (w 0x205a5e6c4711f4d 0x2d92781c6851e06 0xd144874fa781e2 0x3b0e7618688a187) (w 0x2e04862c6510b51 0x10bc4ee50c78bf6 0x4744ae87dca193 0x143c4ee50cb8a32)))))) (q (q (q (q (q (w 0x115e2768456a19b 0x2ba4865c9392195 0x3c62867c823102e 0x8345de4f19823a) (w 0x9dc13d85a8977b 0x434e0758150a1a3 0x277286ac02107b5 0x422286bcd1d08a6)) (q (w 0x13a45f45089839e 0x10dc216863aa1b3 0x32860778ca0a1b7 0x12c2807c03b201d) (w 0x42c7a050dda04e 0xd1461150df835e 0x1c041f284b0a1c3 0x179431e50e3a14e))) (q (q (w 0x10cc4d150e59a46 0x43a629384ad21cf 0x130a875c1c500b1 0x43be27090ed8d36) (w 0x3292878c5eb0d5d 0xc8416550f386d6 0x13f428284028597 0x136e85384da8643)) (q (w 0x220c44686df1c15 0xb34177835706aa 0x43de0858bf2a1eb 0x103c1e690450e25) (w 0x124c4a68f991c4e 0x11c471484310922 0x1aba389c111123a 0xdbc35d50f98d3a)))) (q (q (q (w 0x43f600a8df2a1f7 0x4fc21880151501 0x103c48e8e270962 0x389e23884910926) (w 0xbaa87fc6ab05d5 0x43aa880c33d03d2 0xd0c87850eb806e 0x440e36d855ca1e3)) (q (w 0x271a87cc33721f1 0x16ea61fd0c7187e 0xe2412450c78442 0x441e1889105870a) (w 0x18da884c2cd0625 0x330a885c42b0866 0x6ac5994cc38d42 0xb2c219876ea21b))) (q (q (w 0xb2e32a8b2d0d72 0x443e350831b0d79 0x2a043c083e10ad1 0x103c354880b07a2) (w 0x13cc27087968f03 0x425e19c9096a223 0x444e1b383710e85 0x6460cb81910e89)) (q (w 0x1244249840f1be5 0x12b400c900e8e8b 0x205c4ca8939091e 0x11c43418bf31032) (w 0x20844cf910ca01f 0x18f2886d00f0d06 0x436c54084070822 0x1b3286dc523019e))))) (q (q (q (q (w 0xe2c36751158c1e 0x44660678a80a22f 0x446e799852907f5 0x3288ec55d10d5) (w 0x4540511f824a 0x32a608b8ca88003 0x44860ee8ba3077d 0x5d60bc81750741)) (q (w 0xbba0bcc2c71015 0xa0c37d51238df6 0x1b7c0ee91210786 0x5e634e8178a24b) (w 0x23d2893c0191501 0x220a894c8a919c2 0x1b42895c1cf03ba 0x36ca5d1cba3224a))) (q (q (w 0x2ecc35a512589d2 0x23e2896cc971767 0x44a644b88bb2252 0x2c24897cc2b2029) (w 0xbd4177865f06b6 0x22a444182cd01ca 0x44c6435889711f2 0x21d443886db2239)) (q (w 0x44ce1bb89dca23b 0xfea891c1f72245 0x123c05b83c921c6 0x363e2388d8f0922) (w 0x356a871c2cd1f79 0x1b7447a513583ce 0x197c57351378dbe 0x382c88b81f106aa)))) (q (q (q (w 0xf9437c5139859a 0x1e5c25880cb0176 0x265438a89390922 0x44ee2388819102e) (w 0x100a89ec11d0d06 0x359c3658b390d46 0x44f443785d30c1e 0xadc5e481d710ba)) (q (w 0x1b7c89c88610ade 0x44b64a0912ca27b 0x1a0c6d988190162 0x21ac89e88710bc6) (w 0x44e4457513d90c6 0xd5c0eb89cca27f 0x44fc67088a2a283 0x24e46c7513fa26e))) (q (q (w 0x23cc40c8817132a 0x450e45490e30d06 0x30464b913510f1 0x1a0c6d988190162) (w 0x450c36f91391556 0x44f42b7913f0c4e 0x24e46c783caa26b 0x1a2440c8817132a)) (q (w 0xf2c89a88b48797 0x14a428c850d227a 0x1ad26c7c8d50a46 0x13f4201513585c2) (w 0x21c488e8fb50c2a 0x31c50c4fb590d6 0x44f644888631433 0x286644f8a1910e9)))))))) (q (q (q (q (q (q (q (w 0x21743f7899518a9 0x21bc1038baf1862 0x3ef45fb8c2b1392 0x1b4433586a50bf2) (w 0x1b7c430838b222e 0x1c547f68490a27f 0x1a246088819132a 0x21ac42f913f0582)) (q (w 0x2e9a38ac471227a 0x75c5ef4fed8542 0x31c563888f112e 0x148c38a83cb1b66) (w 0x44f450c85190a52 0xf2e28684711b1e 0x206238acbc911e9 0x2f7e2f18683225a))) (q (q (w 0x3ccc6c7c2c11821 0x44fe0ee88caa25b 0x44dc89f8ba30e29 0x248a38ac0b117be) (w 0xf0c1e2913f86aa 0xaac37d8de0a287 0x36ca8a1d1430542 0x33461b47158e2a)) (q (w 0x1464505912b228b 0xf141ac8922a28f 0x23d415b91498786 0x44d464b514ba26e) (w 0x178c34188191282 0x36cc06688832296 0x33443e5135912e 0x2ebc8a7c893229b)))) (q (q (q (w 0xf0c1c682b70dbe 0x44d436f88d1056e 0x1ad41708892975f 0x1a0c40c8941192e) (w 0x451c6d98baf0bc6 0x146428687150a32 0xf2e45a88d50796 0x399c06083571111)) (q (w 0x1c5605888fd10e2 0xccc17a8ffb0d69 0x21b473381f90cfa 0x23c475e8882975f) (w 0x2c443580c11d7b 0x339c13a831e9ff7 0x43945e686b50c6e 0x3045408c6b080e))) (q (q (w 0x123c1e38019175e 0x207c4ca8941100e 0xb6c23886831032 0xd5469a431f8162) (w 0x339e4368baf9cce 0x339c0608baf1109 0x1b7c18f87152282 0x2c428685290a46)) (q (w 0xd5c446431f9ff6 0x21d448080c11cce 0x14641e5831f0162 0x1c5610986fa863f) (w 0x40e218fc31f1b65 0x1ad4137869d0822 0x2ebe1998ba70d62 0x1b4432385f11245))))) (q (q (q (q (w 0x21c47da82b70bb2 0x339e43581d70dbe 0x2ebc1488ff70781 0x123c294852321b6) (w 0x2ba44ca8941100e 0x1a0c4118819103e 0x33442e81d719ce 0x21b4435885f0dbe)) (q (w 0x11c450c85190a1a 0x248a50cc3cb063e 0x2ebe1df83c50556 0xc7c50c80c71125) (w 0x7d42f8858c863f 0x36ca673c5d91433 0x7745d1431f863e 0xf1c3e14ba38dbe))) (q (q (w 0x28ac40c848f1282 0x399c60583330d06 0x146447881f90cfa 0x14340588ba308e2) (w 0x282c066912a9747 0x31bc02f82229f6b 0x17c47fbc23d046a 0x22642ec892303ea)) (q (w 0xe341c582b70dba 0x17c42ec8ff69133 0x2e9c491888503ea 0xe341c582b70dba) (w 0xf141e18899019a 0x1b7415b85191f6a 0xf2c18f8ba311a2 0xe2c4b088a89133)))) (q (q (q (w 0x2ebc1dd86df06c6 0x31ac14886b50666 0x2504403848f21b6 0x206440f8ae9132a) (w 0x33c23886831046 0x3ed444985230a52 0xf2c5d188990a32 0x17c42c7431f863e)) (q (w 0x22662ec83cb83ea 0x399c60583330f85 0x23523e1c1f90cfa 0xc7e45a8db3063e) (w 0x2e8e1ed80650479 0x3ed649189c90785 0xefc7fbc3851391 0x159c2c14ffb878a))) (q (q (w 0x223c0638860a1b7 0x9241698f4ca1cb 0x11c48964f4da026 0x33447118746a25b) (w 0x451e038802ca26b 0x44d43e282730741 0x45461a086b4a26b 0xdc2585153911e)) (q (w 0x1f0c45551558e02 0x455e32a82e28f87 0x2dc08591551fa5 0x2e14068515588e2) (w 0x4554430836d1952 0x6429483fb0e3a 0x1c9c40c8995091e 0xc7c16d882315d2)))))) (q (q (q (q (q (w 0x11c434188171272 0x43cc3c851599b66 0x3efc66890451a52 0x34a623884b11282) (w 0x342879c52322b1 0xdb45c2871d1952 0x19c425515987f6 0x1bf41b58306a2b7)) (q (w 0x3447d48719007a 0x168c3a4879a9f53 0x3e943ce836b0aea 0x12c47d4809b1952) (w 0x43bc7df83451f2a 0x14a48ac84c52142 0xc7c66888a30137 0x25044118ae905b6))) (q (q (w 0x123c00c88171272 0x11c43418819132a 0x12c22bac1351b66 0x4746028ca92172) (w 0x43ca2d1c3fb06da 0x19543ee45758aea 0x2c43e1879b979a 0x123c1e483c71282)) (q (w 0xc7c2ba8471132a 0x1a0c40c882315d2 0x32943c845759b66 0x5041ce8307007a) (w 0x13148778fbf1a52 0x173c769439d8b46 0x169c2e788ac898b 0x22ac21884370b1e)))) (q (q (q (w 0xb8c0f3857f2232 0x1ac487786550ca2 0x223c8a983410bc2 0x286c4a088230e16) (w 0x123c1e38491102e 0x15d43418819132a 0x25222d1c471063e 0xd0479d82e30afe)) (q (w 0x2f46c782c122a2 0x12444a088230e16 0x11c440c8995091e 0x38a4088839c8f87) (w 0x6442f8529016e 0x11c44ca8491091e 0x26a1cec31f1282 0x168c3e1839d026a))) (q (q (w 0x24e4411872715d2 0x12442478019102e 0x25046688471132a 0xc7c2ba86831032) (w 0x10443cd91528137 0x25044118ae90136 0x1a0c40c8995091e 0x26e238831f0aea)) (q (w 0xb8c4a4824d073d 0xcd419e8746873b 0x168e8aa83fa8aeb 0x208c393831f0a52) (w 0x123c00c88171272 0x11c43418819132a 0x18dc47e479b9b66 0x382c80a86db0bf2))))) (q (q (q (q (w 0x1a5c19982ef03e2 0x2f3448088f10d6a 0x1e6c1e484070822 0x14642868f1310ca) (w 0x201c4a08db30162 0x20644ca848f103e 0x26c16684710d06 0x3417c8e0a8f37)) (q (w 0x21f404a81d11ed6 0xb3416d80b101a2 0x39a446740d1826a 0x3440b5913b103a) (w 0x1c7446588d10db6 0x143421884ab07f6 0x123c00c85190732 0x20644ca84710f36))) (q (q (w 0x36cc0588bdf0d06 0x233a068c09b063e 0x3c1c1898207188a 0x24e406884b101fe) (w 0x11c416688171436 0x34646a809b0d06 0x123c0688529224d 0x11c43418819132a)) (q (w 0x19f446640d19b66 0x104435a833305e6 0x36cc05880d10792 0x20644ca848f1282) (w 0x26c16684710d06 0x455c358409b8a46 0x45441a0857f01a3 0x26c449471d9126)))) (q (q (q (w 0x1cd43c283d08f37 0x195479d82e303de 0x45441a084110d62 0x6404d871d0f36) (w 0x1c2c4ca8941091e 0x1a0c6d988231032 0x161204dc31f08e2 0x31c44d431f8ace)) (q (w 0x33442f471d90e2 0x300a3cdcac710ba 0x24e42d147c388e2 0x208c40b80c50e4e) (w 0x26c260868921be 0x75c8a145a38a52 0x22a42d188a10dbe 0x411438045a390c2))) (q (q (w 0x25340a08cb3018a 0x1c4c713489b823a 0xc1c01e86f9018a 0x24e444d81991952) (w 0x205c5748727132a 0x1f0c34488231032 0xcdc4ee47c3823a 0x26f44ce8293052e)) (q (w 0x754431884506da 0x2eba44dc1a303ae 0x2b1e43183570dbe 0x9e41cf86ab0c71) (w 0x42bc16389dd19ca 0x2b1c1b687dd180a 0x207c3be8ae9100e 0x226c88e86831046))))))) (q (q (q (q (q (q (w 0x168c08e87c310d6 0xfec3cb84d90a1a 0x26c26084f30a52 0x21e43e1885c8b47) (w 0x14a43cb83fb0b46 0x168e04d84c109e6 0x168a3e1c1a51e81 0x168e28c809b09ea)) (q (w 0x3bdc1ab86df1c59 0xd0c3a3489b81ca 0x13cc638899d1a3a 0x2b1e34488230efa) (w 0x208c57487dd058e 0x7341b688510d12 0x4372601c1a3141e 0x205c49489391c3a))) (q (q (w 0x79c341802f1032 0x29c17785e3001a 0x3bdc1ab8ebd2296 0x2b1a652c88301ca) (w 0x298c4284ac78366 0x2ba43ee82c7158e 0x22ec1b686891046 0x53c61e84f3194a)) (q (w 0x129c44180e51806 0x14a426084d908e2 0x26c27a88a9023a 0x2672601c5a30a32) (w 0x211c1b68ac7066e 0x7740e881db10f6 0x161a652c4f50346 0x7e42624d298bc6)))) (q (q (q (w 0x226c45a4fa98cfa 0x42bc4ee489b89b2 0xf481388d10416 0xb1c563884b1cc2) (w 0x1df45748c050fba 0xdb43448e631046 0x329408e84c11136 0x136429484f31146)) (q (w 0x26c2d18c030a1a 0x226e36f91428b47 0x26c27a85a310f9 0x43d483e8ebc8b47) (w 0x4c440c809f1252 0x2fdc47982190d06 0x22ec8948c4721c6 0x4552563c2cd05f6))) (q (q (w 0x208c40b87271272 0x300e86f8689018a 0x13cc29483fb158e 0x130428684a709ea) (w 0x146443585a30136 0x7dc51f8c42958f 0x13d48984ca583e2 0x14345638135194a)) (q (w 0x168c17d85190136 0x28148978f4c958f 0x27dc177865f03e2 0x28146c44ca5859a) (w 0xb341ad8b0b1d7b 0xd6c75e8b089617 0x22d2652c2cd194a 0x8ca75ecac703ae))))) (q (q (q (q (w 0xd8c50281f120de 0x4c410c8041061e 0x8641898f4d859a 0x3740778ebd001a) (w 0x168c166850d194a 0x44e2652c1a3094e 0x300c43d4ebd8dbe 0xc3a601c85d07f6)) (q (w 0x310c50280a7190a 0x63c0c482ef04ca 0x160a7dfc917059a 0x18e40f690270b3e) (w 0x22f414885e3079a 0x92c0f88af50466 0xc4c1878041140a 0x124c006802f0432))) (q (q (w 0x12c47df80b101ba 0x26544948939100e 0x1a0c40c8817103e 0x230463889170e6a) (w 0x11c4431810b1616 0x300c6529103059a 0x13cc2d185291d7a 0x136456384c109ea)) (q (w 0x26a239ac50d0136 0x26a61c88a051612 0x4c458480a70311 0x245418782190426) (w 0x2112638c2cd1352 0x8cc1568f4d0366 0xc3c0208a0503e2 0x437c00682190626)))) (q (q (q (w 0x31c405880dd01de 0x3af46018ca50e6a 0xb3426084a70a52 0x168c56384f509e6) (w 0x1cd6286809b09b2 0x84c58489170019 0x26a448a830f0242 0x7447b580e5059a)) (q (w 0x1cd4601c87d01ca 0x2b1c2d1809b09ea 0xd441ac8fb48b47 0x224a39ac6df175e) (w 0x1540a045a38b46 0x31c602f8152958f 0x3af651f8ca5801a 0x6b41e6803700b1))) (q (q (w 0x4f471384b1027e 0x124c88887110216 0xd1c8994f4d88e2 0x44b44b0882706fa) (w 0xfec341882315d2 0x27d609289f49f6b 0x3efe04d84e91195 0x41be15282af0491)) (q (w 0x1c4e38981111c4d 0x165283ec10b1c91 0x1abc379857f04ae 0x209417586550036) (w 0x31c08781051f16 0x42be0eb8734904b 0x3d3285cc85d10c6 0x205c39389951272)))))) (q (q (q (q (q (w 0x31c34488231032 0x437629485a30136 0x1f1442283711fc1 0x68c0ea8d15133a) (w 0xf94795886ea1bf 0x46c43684b107be 0x11c4246911b1b6a 0x250449488610982)) (q (w 0x1a2440b89391032 0x437c50e389e6 0x1954162801b0102 0x438c24982e505d6) (w 0x44441a090df223a 0x1364286847109e6 0x14a42a1809b0982 0x208c385877d10ba))) (q (q (w 0x1a2440c8941132a 0x168c7df90dd2172 0x1f0e08587c28003 0x604d84f50001) (w 0x283c43c87351141 0x21ea86ec54310f2 0x22d286fc1dd03a2 0x43ce86f90e38e6a)) (q (w 0xf0c62b82ab1579 0x1b7c1c58ffb222e 0x168c16d90f310f6 0x486f90dd0a1a) (w 0x3f843e250f39f7e 0x13cc1a08d151a3a 0x76c42385291fc3 0x1df426081a303a2)))) (q (q (q (w 0x3f8287ac6891046 0x3cac4664fe18366 0xf9446888cf1b6a 0x212c2588e6107be) (w 0x11c4246911b0236 0x24e427989411252 0x14a47f08819102e 0x130434488230efa)) (q (w 0x2a026dac50d09b2 0x195400d86af0afe 0x36d424982e505d6 0x11c427983410a52) (w 0x2654411870b0982 0x43d434488191282 0x168c7df800121e6 0x26c27a88a30136))) (q (q (w 0x36d605e89488003 0x13cc26085291f69 0x62d180010136 0x26e33e81f915cd) (w 0x441a000c00111a9 0x44322d1c2ef03e2 0x13a489290b52146 0xaac6fb4fb58002)) (q (w 0x68c07f838b2026 0x42d45f9879b21ca 0x11c489e82db224a 0x47da84e905b6) (w 0x20844cf90169bef 0x40a40008df70d16 0x111c3654df78002 0x15340d1814e9f6b))))) (q (q (q (q (w 0x36cc41080b1133e 0x28148094fbf8d06 0x2fcc07f8fbe9fc3 0x404e06b814e9f7f) (w 0x46fb84e91f7d 0x428e4d489149bef 0x21aa85ac1cb1589 0x42bc44850b9a172)) (q (w 0x2dee5bd8860a1cb 0x2182872d0e5112d 0x42c43150f38216 0x217a87ac0ff188e) (w 0x2fcc87990f50216 0x43d600090290002 0x228444781dd1135 0x311c45a488f9152))) (q (q (w 0x440e4478bf301fe 0x3f84886c0ff17e5 0x1b7c1c583c30556 0x223c5058891112e) (w 0x37dc87a90292206 0x42c435488f8002 0x2fcc085900ea1eb 0x43cc5f951039b66)) (q (w 0x6a467483a2a233 0x3041a2886d10de 0x92c88183630e86 0x3f8478989151e0e) (w 0x223c6689119059a 0x2504411877d0162 0x12b401d86f91436 0x6404b88171272)))) (q (q (q (w 0x26546d98471091e 0x2fcc07f86831032 0x43d45f951038002 0x4466650885ca1eb) (w 0x864085885d1352 0x43cc16689150626 0x440c5f980ff09ea 0x43dc42f50f38002)) (q (w 0x1e52879c00121e6 0x40a487950f78d36 0x6a489a50298002 0xd1404b80cb0dfe) (w 0x25044ca84710922 0x1a0c411877d1032 0x265409a8491201e 0x24e4256803b1032))) (q (q (w 0x2fcc2388683102e 0x37a485188a8a01f 0x228a851c88301ca 0x300e08e84f51806) (w 0x428a4e8c29113a1 0x205c49c80ff1806 0x403c27a8bf30d06 0x4744544c039126)) (q (w 0x223c6019028a01f 0x2092447c0011bee 0x2504411870b0682 0x1d12412c6891032) (w 0x487a4c038036 0x29640a750299bee 0x27d48a2912b1106 0x428e88688bb0716)))))))))) (q (q (q (q (q (q (w 0x138440585790f01 0x124c256801b0d52 0x1aa64e782e50922 0x1e065f990a3201d) (w 0x1be40d191131339 0x2c404b80cf029e 0x1d12807c34101fe 0xb1400d86af0afe)) (q (w 0xb9417584930caa 0x92c807474588e2 0x47407f88a91fc2 0x208c38583410e8a) (w 0x1a2440c8941132a 0x205c49c84ad0076 0x1e045f984710d12 0x37dc44790290002))) (q (q (w 0xcf40f482e28f03 0x40a60208232a01f 0x37dc62a810b2171 0x2fcc3448819132a) (w 0x37de44784710002 0x45f9882510c9 0x21f2412c88f1bee 0x223c06690df21c6)) (q (w 0x3c1a6fbc781104a 0xaac1e150a385aa 0x3f8445a86df0716 0x30dc86f90dd221a) (w 0x37dc41287810002 0x265449c86a8986f 0x208c40c88170e16 0x11c461b82c10d12)))) (q (q (q (w 0x1aa66fb888f0002 0x1f141d082972225 0x76c4234c378366 0x3a044254df783a2) (w 0x3fc61b8df72173 0x2f406786f90162 0x11c43eb83410e8a 0x2654411870b0efa)) (q (w 0xec34488191282 0x2fcc40b8939095a 0x1e0441286a90d12 0x60008471111e) (w 0x22ca354c4eb1119 0x446a4745823a 0x1e061668f068003 0x1f5e1b582951379))) (q (q (w 0x3c1c412c66f0fbd 0xb041a082e4911f 0x37de13b8210986f 0xfea86ec52b0001) (w 0x32b47ea90a70856 0x145c09b80c50aa2 0x429e0858864995b 0x1c4a871c21b061d)) (q (w 0x2ba439389951272 0x1c4e4118819102e 0xd8c085891510c1 0x45f980ff17f2) (w 0x1a0c40b89391bd2 0x167c81350f3a1ba 0x45416590f59016 0x259435c84330076))))) (q (q (q (q (w 0x4562388939095a 0x10cc08a82ff21e9 0x259425686b90076 0x205c27984e11272) (w 0x2fe43418db317e6 0x45600084710d32 0x48798e0f10bd 0xbfe37391408597)) (q (w 0xd8c45180ff1229 0x301e5fc8fbb180e 0x208ac0b10229 0x53a603d0dd180e) (w 0x8ca6d9cbf301fe 0x3efa707c21500be 0x282c0e7887709d6 0xb2c86e8db31122))) (q (q (w 0x3c0c86e8115180e 0x31438041158002 0x2c2417b42cb816e 0x301e30186ba9417) (w 0xb8a6d9c0650019 0x40441cf4fbf84ae 0x1b9c55150118d76 0x43d666b839ea1e7)) (q (w 0x228a881c6030c71 0x167c3ce82bf0622 0xd8c888878907d2 0x268c219869901fe) (w 0x24e4256803b12ca 0x33c567510d88e2 0x124479b910f017a 0xec13d910d17d2)))) (q (q (q (w 0x24e44b284ad1346 0x206440b89951282 0x1a645fc868317e6 0x437408a800108e2) (w 0x223e2e9888e97e7 0x8d279bd10b0f21 0x7ba86ecffd040a 0x2ba440a510d84a6)) (q (w 0x45400086891046 0x3fb45e5400197e6 0x20560e781159ff6 0x315427a8349179d) (w 0x20461668810979f 0x2fce2ea8f690b75 0x21ca7b4cbb90b71 0xcc27f6c88b0182))) (q (q (w 0x7c40068249014e 0x27dc17789170cbe 0xc3c10982191612 0xb3448689a9122a) (w 0xc3c1c888d4a237 0x19e41798b090426 0x447600082cd2236 0x234a892cbb10b75)) (q (w 0x2ac00651298002 0x21d2896c56d0ce6 0x30cc520888d0182 0x29aa897c0b105f6) (w 0x30cc898c0ff08e2 0x2c41cc86b70cf2 0x12b289ac8932252 0x1efc4cf891d195a)))))) (q (q (q (q (w 0x86c8964cad88e2 0x310c5028c51061e 0x2c7c0fb912f103a 0x44744698679150a) (w 0x2c400082cd1e26 0x6dc6df512f8732 0x1f3449c906ca273 0x44bc449506d9a9e)) (q (w 0x3fc72c512fa26a 0x1efc42086bc9cb3 0x3fc187891d06c6 0x2c2461982130d32) (w 0xb3417986b706ae 0x2c7c8838c32a26b 0x1c54187513b859a 0x246427a836310f6))) (q (q (w 0xccc16686990d62 0x1ee43df89411082 0x44d489d80ff123a 0x14ac469867905e6) (w 0x1c5635b80b1059a 0x44f60eb86e50229 0x9ec8a0c2590699 0x1ac4356831b228b)) (q (w 0x1a6427489191346 0x7747bf8a3ea297 0x1c5444951539cfa 0x28fc10991228e2b) (w 0x230c7f68c4717ee 0xb34058890d2236 0xd5c58588c4a237 0x28fc4314b0b82d6)))) (q (q (q (w 0x231443d8c430182 0x45567a386faa247 0x2c7c0fb8b0b2246 0x446c33c8a8505e6) (w 0x41b288dc0b1059a 0x68c0e7885f0a32 0x227c36c90e5022a 0x39644f9485f9122)) (q (w 0x41b63328dbc9cb3 0x225c27585191cb2 0x217c43b879b22a6 0x446c44e889f1122) (w 0x11c4058912f0e2a 0x42c53547158002 0x79c49490da8f37 0x1a641a28afc90bf))) (w 0x22462868c4090ef 0x2c240fb8a3f1859 0xb340728da9150a 0x8978cf2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(2,25389360799403214108672004),(35,1008923427472842905),(36,13825794191),(37,126457663250575),(60,544759511306622050728527675525),(63,708130114515592900495888490500),(64,1711434936194211900),(65,5801001902343641559859666943655953),(77,125906699346101),(86,100067639189659),(104,14020912655286051184676),(106,13208337187768711176199),(138,1153027619761160349),(171,1071983720075149383),(175,9224371956933029240979),(184,38387564191836529467064349),(186,11806335077677747380245),(188,1860040527677186103),(200,124826092151012864009969687),(207,3468280650073100206105),(208,10551960984264655446030),(288,220455974060076),(307,73753330478608783041462468),(323,53199193175658590463164552),(327,85771571437601),(350,8855301951524280041616),(357,1842018978516606982),(364,71333560125763489279221905),(366,314470019165205194763240382488),(375,103366241058964),(380,99517413433477),(383,1085491218207907997),(399,13134550211474074664996),(400,123709890871453),(401,130870721258093759498174490),(407,9002880402216092672153),(422,19345063877848428137775132),(430,864795044384964763),(461,108505778292371630066540609),(462,53175367061162214819954161126564052998),(485,1085495068914647213),(502,999917328669024391),(509,224306412503116),(516,13909394532861330915405),(521,703177750449056501326776868884),(538,68629144009654251201440942259461283910),(540,1153054008711561404),(541,272378244514564324466885181462),(543,1153045214430617760),(555,1585320400316006417),(573,14757823148216879308818),(586,7707583075871918369900481097465876),(590,120960574849172),(593,1022438075987951764),(594,1130537661654278292),(609,67078330220604),(610,1099005318040944804),(612,126941712488478997090025498),(621,240188478356786131135161884676),(671,1144037465621504206),(692,213861857525859),(698,1819489987679658030),(711,1062977070777794724),(714,1747451633954234372),(721,58337607596435822028701844),(727,77380144848956314797605031),(728,9187550532977523703905),(729,5071206587893929989214439466221718),(742,1153058410180960485),(747,140754200436965),(774,13503584177088541343783),(814,1927607717301207090),(839,140204444623079),(851,9003029041896664555698),(852,9371648620262064889941),(857,968374535937269908),(889,213856219611140),(890,1396185707164516377),(891,216055242866692),(892,218254266122244),(893,106115557138606),(894,213858904293420),(895,222652312633348),(896,224851335888900),(897,27203708975702417130758148),(898,1878051626175340564),(899,414377898989232148),(900,187473981046844),(901,3547445),(902,4685909891720541683777),(904,3252489),(905,13909236891477518524436),(906,6751976753173402910741),(907,2400525),(909,9003002017000365400221),(910,8855247886883912065045),(913,19647258394216945212899336),(914,3514649),(915,3547417),(916,3547421),(917,2547999),(918,3547423),(920,3219749),(921,3252517),(922,1148541612990922909),(923,3186983),(925,3252519),(927,216057927548972),(928,19042574141505591390339090),(929,217707194990636),(930,1144014369366663191),(931,222105241501740),(932,224854020571180),(936,3350833),(937,213861052039244),(938,216060075294796),(940,19647332235247982129479712),(941,1391662868097105940),(944,125350030385157),(945,73751559406503730701631636),(947,3137847),(949,549492487161815069),(950,220458121805900),(951,222657145061452),(952,126034686127415642915774500),(953,1121499673590669445),(956,1396151622304055321),(958,3547457),(959,3187015),(960,127005875413142),(961,3252549),(962,3318085),(964,3252551),(966,14647120165776485146642),(967,3318087),(968,3763487110841554223108),(969,218259904036963),(970,126035018123768025208995866),(971,217709342736460),(972,3318097),(973,572004986935320601),(974,1878068121400131634),(975,1896082519909613618),(978,1040435979809554582),(979,1945622115810689074),(980,9003038045795303719044),(982,1697907642758365244),(983,1153027620096827559),(984,12581165904211053658180),(985,4686022493256701952060),(987,208915732987996),(989,11437553318590417379366),(990,14130714927699797540944),(991,3514711),(993,4464580488029660192788),(994,4464580475937112850464),(997,4686017987456105054240),(1001,279807093712985204193264795680),(1002,1585336894333091872),(1003,4464621008333423632416),(1005,762589200042650530362150666244),(1006,1396163717603188786),(1007,1044962122311188663),(1009,9224471039422762541239),(1010,3449189),(1011,3481957),(1014,36876406957859438825275430),(1016,3449191),(1017,15384967400829514850329),(1022,1544768760739938326),(1025,1720444884026638401),(1027,3481969),(1028,87971199107205),(1029,1860053722890649650),(1030,115767265224433358701256726),(1031,69824827285557),(1032,73751559370474932877361300),(1033,77380144857964065217847501),(1034,1153027619761135769),(1037,207266130002012),(1038,9408969986663605567636),(1042,1044962120432017587),(1043,4464580473187998277652),(1045,1711434936194211932),(1046,125906229297299),(1051,122060220833942),(1052,1148518522240204950),(1060,69825498357789),(1071,15385327710792890245221),(1083,4685855845774891655188),(1095,1085494517078352022),(1096,1148555356684542047),(1098,689132662241525788),(1099,1121496924677185689),(1100,132506520682669),(1101,1148541612991094944),(1159,1441187618913443869),(1160,12618036870511105556559),(1161,2892057),(1162,104465887043734),(1163,103366241001605),(1164,210015244501054),(1165,210015244501047),(1166,1540282755446382614),(1167,6383316631413488566420),(1168,229254953082957),(1169,140200686117036),(1170,1720444882952806462),(1171,9408852908468268966048),(1172,3416421),(1173,13171484235866900856880),(1174,28412966809682178847457288),(1175,1540284404713701401),(1176,11363577188362718978073),(1177,11363577188362450542617),(1178,8560320698775009263749),(1179,1148536116574019782),(1180,3383639),(1181,3383607),(1182,25691961310803128658108438),(1183,210015244525623),(1184,3416445),(1185,3121505),(1186,4501491996077509541920),(1187,4501460470880117825568),(1188,762601289559132622183368638470),(1189,1071984270166614182),(1190,10330568524683647590420),(1191,7748766872050630666602952947974206),(1192,1153061708313116883),(1193,66498963579883003948712076),(1194,1265563178176757782),(1195,1396183508611162134),(1196,14094708658023879335961),(1197,12655038443398636167190),(1198,1540282755446104086),(1199,1396149973036736534),(1200,1396163717401862197),(1201,1531277205459083284),(1202,3383679),(1203,3137917),(1204,572007736049909820),(1205,544983389372465207),(1206,69824827531319),(1207,3121521),(1208,36876406957862187805933648),(1209,11363464594523139842073),(1210,13208364209916567396422),(1211,25703686248),(1212,572023678968537113),(1213,990909030104211609),(1214,3468402264857574031380),(1215,3121473),(1216,201766424133708),(1217,3579091736499086557206),(1218,38387896273767753061204000),(1219,314473646385412920766806753312),(1220,140754200363221),(1221,9408852909568585900192),(1222,140204444549345),(1223,3121461),(1224,1540285504695230534),(1225,3210026235790281318420),(1226,3416405),(1227,29319919527918515347783700),(1228,3448953),(1229,2891897),(1230,4464580475937247166496),(1231,3514721),(1232,1391648023146627120),(1233,210015244632158),(1234,3449173),(1235,115465033918161135642271766),(1236,9408699765738161021076),(1237,3407993),(1238,2531449),(1239,2793593),(1240,544983389372448788),(1241,210015244632126),(1242,572023679438299191),(1243,1720444882952658999),(1244,3137857),(1245,2629753),(1246,544971293200875552),(1247,38386973832963681350451225),(1248,4501419931885596278804),(1249,19647332212727234408218646),(1250,102266729513125),(1251,14093884491596093440062),(1252,12953534641),(1253,544965795038658580),(1254,1153054008711544992),(1255,1387138925356941332),(1256,1441256895997812768),(1257,117108257234996),(1258,84122639433780),(1259,314473646385435442613838397520),(1260,3023207),(1261,9150274193224595308596),(1262,3320765255823988736044),(1263,17181868152),(1264,118209782366343),(1265,16712114228),(1266,16442654772),(1267,1098981675319402643),(1268,1098995419684708499),(1269,819740899927097367),(1270,134704604430486),(1271,3088693),(1272,1121517267924459668),(1273,1148524020133937302),(1274,104465886814343),(1275,1098981675453816980),(1276,105015844151461),(1277,3416373),(1278,1391662868097286164),(1279,8855464059666629992472),(1280,9371954913972577329302),(1281,104465886994582),(1282,140200551833772),(1283,19647258416744840498020384),(1284,3514709),(1285,73751153519583464705466516),(1286,1085495066498465928),(1287,725165861937872960),(1288,3449209),(1289,544971293200973856),(1290,21542936680),(1291,36574175475913290428973073),(1292,9003096603039176081581),(1293,3383655),(1294,1720444883154198590),(1295,116010759012502),(1296,1531270607113969684),(1297,1144019321397624999),(1298,4685981958111746310192),(1299,1144045712428294318),(1300,72846562326919316090921136),(1301,22885113960),(1302,1044941228570157192),(1303,1153054008711561376),(1304,115465033918152339079282710),(1305,968358042658717828),(1306,118207768879236),(1307,572023677492101152),(1308,869294244422164616),(1309,85837312131222542831747084),(1310,824242854582861956),(1311,100615582834820),(1312,9371635123209427206198),(1313,215421214167891416914290016281),(1314,207266129870908),(1315,169882734526524),(1316,1711437683899146269),(1317,208922041884794),(1318,9003042549397011505285),(1319,210015244443713),(1320,3121463),(1321,38386789266441003673731110),(1322,1585320401457348673),(1323,1711434936193818669),(1324,86321931657350),(1325,38385793119740276106379296),(1326,4685887361626233339936),(1327,720662262310830213),(1328,16712007893),(1329,87971199090833),(1330,38387564223371075929227312),(1331,33854018585810625662386222),(1332,3449175),(1334,1724930340168548422),(1335,38387896201690914952200230),(1336,3320765255821304053764),(1337,69827109330999),(1338,9002970490152766570589),(1339,572008835897081916),(1340,4501442454832206544928),(1341,4501442453731889610784),(1342,1130507422466949268),(1343,1387141674270367780),(1344,3689754181594427990020),(1345,940942028424285317519381069860),(1346,1121496924677243028),(1347,12618144956902162448454),(1348,11806488200064608370720),(1349,1396149973036736550),(1350,1121499673590669476),(1351,1589840495638200382),(1352,1724931989905834064),(1353,3121495),(1354,1400667318371532822),(1355,100617327853740),(1356,12544222866021097578525),(1357,140754200363189),(1358,208915732856892),(1359,13909259409475521249300),(1360,3984933619668022165536),(1361,9445818439364641030301),(1362,1121523314164293758),(1363,106390158035981836829073433),(1364,140754200363237),(1365,1080989267109191734),(1366,29318849472630556088049689),(1367,864776894657568821),(1368,19647332235247982129446932),(1369,633898146676441616215547707565),(1370,9445818464106941382829),(1371,1544788004811014176),(1372,1715922041267961924),(1373,77380144857964065150599372),(1374,140204578291884),(1375,4501491978483175751712),(1376,1711434936193916973),(1377,945901042652916415797861515313),(1378,12987016787982039646225),(1379,10330320810210796642311),(1380,3394583748519655612436),(1381,4949482416688577839806934749454356),(1382,14021056770475804819476),(1383,2140029502323630850052),(1384,77380144857964065150337196),(1385,16107995245),(1386,9003029041897000100018),(1387,414377899324776473),(1388,1711434934784729157),(1389,15503515702),(1390,4686017987456105152544),(1391,16712007861),(1392,16712007732),(1393,2040037),(1394,1531305793096949828),(1395,1098981675453816996),(1396,3547447),(1397,127006076666023),(1398,1098996520874180756),(1399,11363577185613537116185),(1400,46732801359901),(1401,208923115077724),(1402,1031424932129906845),(1403,1720444884831887425),(1404,106115355779217),(1405,141304358969408),(1406,4501388405037460594708),(1407,4501491993328126410772),(1408,14021056779272367808532),(1409,486439342995562516),(1410,13134635782615975370820),(1411,7221305374369186113955629134807062),(1412,103915996954781),(1413,6973693518110358749248),(1414,508957339790188576),(1415,208913383972924),(1416,544992735691169852),(1417,1878054376632254524),(1418,864796144030826669),(1419,1261038134381191188),(1420,2531609),(1421,85767611424789),(1422,572023677492043805),(1423,1098977826827509908),(1424,11363577184513824161817),(1425,4685855830930679398425),(1426,15237582613718174720022),(1427,79172421296209),(1428,1878051627853185044),(1429,12544222866021097381908),(1430,1720444882952634419),(1431,27808430103891370167156756),(1432,869299193499615293),(1433,12986944728738130296861),(1434,1585320401456832537),(1435,9445881518350417797303),(1436,9445818464106941358256),(1437,27808430166941764950343700),(1438,227806659927586938473215590408),(1439,1396146124410372121),(1440,1585389670891225120),(1441,1531332181376016466),(1442,38386973855493775927328800),(1443,27808503967428858670661652),(1444,1396146124611698710),(1445,1098995421160382485),(1446,139652338819167),(1447,103374594950228148538884118),(1448,959382182505652377),(1449,4685887361626099081248),(1450,229256362557532),(1451,13208364209916567248966),(1452,10330415389651463372805),(1453,2398355982999265525792),(1454,118211593625623),(1455,1585320400987488321),(1456,1878047777884643357),(1457,29319919505397767626555414),(1458,1031445275242299525),(1459,9224471039422963835027),(1460,1711427238203236381),(1461,1387176309222187028),(1462,1540298698834763846),(1463,279805884676431076427940790292),(1464,1396151622304178214),(1465,84122572750881),(1466,124825649627337670324174870),(1467,2080891),(1468,9445602264933125587089),(1469,6715317487940734992405),(1470,1531271707766267929),(1471,9445881489759759761553),(1472,14093884496544566927454),(1473,1531270608053313556),(1474,66524816007197),(1475,13245334269153927553118),(1476,17181909205),(1477,1121530463808979169),(1478,1121530463808970977),(1479,139650863194285),(1480,117657945956485),(1481,77077544414117043620905126),(1482,136905574064321),(1483,136904298733749),(1484,3121509),(1485,1013428127752904902),(1486,123709756727494),(1487,118210789040275),(1488,968374535333134468),(1489,70125519875978382674264217),(1490,9408965501208202059959),(1491,106115557081245),(1492,9003074083391569952837),(1493,4685855845774556110868),(1494,4685855845774556110873),(1495,1153061705292939424),(1496,109413689344135),(1497,14020340728922922254373),(1498,5192853998655932773559741399441569),(1499,9002857885317668724870),(1500,1144046262788087982),(1501,38387490413869084560539692),(1502,108211478896886720403791879),(1503,8781695141208258961583),(1504,91819959591047),(1505,4685981958111746293798),(1506,9002826357370088792197),(1507,210015244443703),(1508,1148550409084117152),(1509,9445602261084499345565),(1510,1878068120661958733),(1511,4501491989479634149405),(1512,23958855784),(1513,9445818456959444705440),(1514,9445818456958974943392),(1515,9445746396066401747101),(1516,16711999717),(1517,140754200436967),(1518,136905372786913),(1519,54709354118805472481681500),(1520,100617259835415),(1521,9445818439364976763040),(1522,1044962122310148135),(1523,1040435979809603759),(1524,572023680109609020),(1525,2809977),(1526,4464580491881843572758),(1527,4686017987457447329821),(1528,4464580491881843671062),(1529,9187519004480455884934),(1530,9445602263833748177041),(1531,1148524020133937318),(1532,572023680109625406),(1533,103366240837765),(1534,8855473099851636269140),(1535,1035945576267300947),(1536,1044962122310688903),(1537,6896266878942124263804720187064326),(1538,1396163717603188774),(1539,14093884496544566591535),(1540,124807187701924),(1541,124806717800596),(1542,968391031027835033),(1543,9445881521095975510191),(1544,13909236889828251287559),(1545,572007736049893431),(1546,25569468520),(1547,1153027618216861757),(1548,9445818439364641202336),(1549,1040432131183132807),(1550,9445818439364506919072),(1551,1144019871287713966),(1552,572004987136647197),(1553,1711434934314827805),(1554,864795044049420444),(1555,1711427237733433373),(1556,1031423832416747653),(1557,131403921899695),(1558,100617462079638),(1559,9445818464105330507885),(1560,13208364209916567396390),(1561,76775792421428668772040852),(1562,4464580486933705367572),(1563,1387144423049437204),(1564,1148541614467727510),(1565,27918278760),(1566,117659959222405),(1567,7748766888976957276835357435682910),(1569,1148518522441531542),(1570,13208413748962578186278),(1571,1148524020133961878),(1572,1148550411634352305),(1573,4685864854623078293529),(1574,73752813785104041485967507),(1575,954848893111279751),(1576,104465887043719),(1577,1153045214430232671),(1578,1531270608053510173),(1579,103915929854108),(1580,1153061708312854707),(1581,1071984270167023814),(1582,9002970490149545255045),(1583,279804977649934889141087371296),(1584,572023677492002848),(1585,819740898450972726),(1586,9445881516150320775340),(1587,1035913683047817277),(1588,10469515325),(1589,4169455102501000355844),(1590,210015244443710),(1591,9445881516151260635312),(1592,87971199107207),(1593,139650191073343),(1594,1396163717603188789),(1595,93700606277005852296093749),(1596,4464580475937112907805),(1597,117110136520837),(1598,1098978926540259461),(1599,8855464076159304409142),(1600,125352446664809),(1601,1080990362527146085),(1602,100616522317956),(1603,1148550411231920335),(1604,117112149426308),(1605,12214345791),(1606,1148550411634270344),(1607,9445881489758954578080),(1608,6493974569610130817105),(1609,1098981675319574661),(1610,1747442840008957956),(1611,15385071003414905454628),(1612,3136320334185749331972),(1613,15384967400829514850324),(1614,51509674068472335329081600336944316420),(1615,1837530776884428881),(1616,99516339626118),(1617,1585320401323122720),(1618,720660063086329988),(1619,4685909895569302077472),(1620,1396163717401862163),(1621,1396149973036507155),(1622,1062190940680720776838831611925),(1623,12544200348019940556805),(1624,1585320401255964704),(1625,1261054627055607827),(1626,1148540514956067020),(1627,13909236883231651323929),(1628,27808430076882417256439828),(1629,990909030104211589),(1630,13208440776058035019846),(1631,62870636594536924620849285),(1632,12987016787981905797152),(1633,210015244501051),(1634,1396149973036711961),(1635,1585320400853270560),(1636,1711437684973281340),(1637,114856365533520330727522364),(1638,15302434957),(1639,564567156693471044646867304605),(1640,208913383825467),(1641,208913383776285),(1642,118209782145156),(1643,1720444884831576111),(1644,1720444882952527919),(1645,4132476041012858945552),(1646,3099395315889445421062),(1647,633902378027445682119143497904),(1648,9408924967160811806901),(1649,13208337187766832357414),(1650,1396146124343336982),(1651,1099010815599329453),(1652,13208337187768912715823),(1653,3088741),(1654,544994935452770340),(1655,841829755485587614731245502468),(1656,886471457437845056170932953120),(1657,544953148775759880),(1658,4464580457792821968904),(1659,114859906839988328357994500),(1660,77380661380308928101482672),(1661,13134568226422474448964),(1662,9445881489759759950000),(1663,13134550210374026240036),(1664,18858582120),(1665,9445881516150925017278),(1666,13208413748962577801223),(1667,9003002018100078477460),(1668,115465402853049207104331808),(1669,14021128834667986165805),(1670,1441221704109482016),(1671,990910129817165981),(1672,114861087431616193937047612),(1673,108312969494662),(1674,175926223003680),(1675,631424987049895369756034728126),(1676,572023680109649982),(1677,118207567093831),(1678,175926222905361),(1679,1720444884026376251),(1680,73752740119739232385466516),(1681,1711554781082427469),(1682,33853944789827131569438764),(1683,15053047628335000698926),(1684,13134590744420476813348),(1685,11806488200064138600480),(1686,8892375605650314944687),(1687,208919893893212),(1688,1148548762098712766),(1689,1531274456948449348),(1690,1148550411030372524),(1691,959372835784401053),(1692,1860056473280430142),(1693,279805884676489628720654983221),(1694,4501473983878291660877),(1695,170982581739575),(1696,9003038045797384093828),(1697,125358621237395),(1698,4685909895569302061088),(1699,572010485164507168),(1700,9002993009801110864020),(1701,1783495277937418316),(1702,9408965499558397796542),(1703,1585320401457291296),(1704,1585320401457127453),(1705,132504104681649),(1706,1130537659036631188),(1707,9445602263833278390417),(1708,117110136283270),(1709,869294244891959444),(1710,11437445232199360462895),(1711,19647332235249081641074710),(1712,208914457788507),(1713,77380661420845722727334094),(1714,1040453574142902404),(1715,9408924972660719100111),(1716,959366238379032733),(1717,140204444647665),(1718,544988887534764064),(1719,544988887400448032),(1720,7261894951168312449307894763348000),(1721,1396198901975277618),(1722,1396151622304153625),(1723,130307430326404),(1724,1468220762757849127),(1725,33853944789819434383802372),(1726,56494461720635688689786308427396980797),(1727,1607835650211070020),(1728,3837377684775725834317),(1729,11437445226701466550279),(1730,13208337187768711651407),(1731,1585320400517718048),(1732,104465887019183),(1733,208923114831932),(1734,140202431144134),(1735,13909236889828251312135),(1736,28253823080),(1737,194071923400805),(1738,4464580493531580956704),(1739,9408961004756541432034),(1740,1711434935858372661),(1741,131407076188294),(1742,131407277514886),(1743,1013431426489106636),(1744,123709890928846),(1745,9003024534998502457540),(1746,14966907031),(1747,4501491996077509025817),(1749,1724945734069534770),(1750,4685981958111746310204),(1751,140204444647649),(1752,1121513419298078868),(1753,84122438541446),(1754,6247229771624459081448719323930630),(1755,1544804499364626494),(1756,8486515702034146181257),(1757,140204444524769),(1758,140204444647617),(1759,29319919527919614859411478),(1760,14056855885013754445856),(1761,824256598612541575),(1762,999917328870596761),(1763,4464580493531580465181),(1764,4464580493531111112726),(1765,4685909895567288737821),(1766,3579091739247731245088),(1767,3579091735397427052573),(1768,28412966877236173258014740),(1769,968382783818088601),(1770,140204444623080),(1771,1080995317846433966),(1772,111225344855152483302244369),(1773,126458804101254),(1774,8486470663288355209350),(1775,126458266828947),(1776,9445881489759759859872),(1777,9445881516148374560928),(1778,968361891083649159),(1779,1540284404713824278),(1780,1540282755446382647),(1781,4464580493531446640672),(1782,34156139364759488579469348),(1783,87971199090823),(1784,29319919527919613383016470),(1785,3689691126247949647876),(1786,959370086871089300),(1787,1324114369768120326),(1788,73753367372096930460377261),(1789,1860038328989687863),(1790,27649843304),(1791,140204444623077),(1792,118211795796118),(1793,1080995317645303982),(1794,38387896215219308503482400),(1795,14093884491595489370191),(1796,1098999269787607236),(1797,9445881505702342967468),(1798,572023680378142812),(1799,792729752691744903),(1800,188574767759422),(1801,1616862093402554430),(1802,267426484283635822124312592404),(1803,1540353678241357909),(1804,1031423832416821381),(1805,968391031162069127),(1806,13134590746619634556964),(1807,29319919527921814218211350),(1808,436899197472735254),(1809,14020966698481915109408),(1810,69827109437502),(1811,6937425968304082457275573987360788),(1812,12617964804669589348377),(1813,544986138151632964),(1814,77378373745324965554774164),(1815,3088695),(1816,554009278781251606),(1817,544969643463712790),(1818,9224471042172816867506),(1819,1387141674270367764),(1820,67103316034419601811062918),(1821,9187491980684071280793),(1822,1098999269653364869),(1823,1121517267790217349),(1824,87971467567237),(1825,12986944727638283100185),(1826,4464580470437675474964),(1827,9002898420463094104198),(1828,1261037034668236822),(1829,10330613566177009647636),(1830,66498779337642041645703302),(1831,1441187618577842208),(1832,12544222866020157857817),(1833,103670074941846170930438166),(1834,1535760461839351828),(1835,1585329197751713809),(1837,3579082729299630071830),(1838,3579082729299630284829),(1839,3375225),(1840,77077913344508114605703313),(1841,544983389372465174),(1842,544987237797478470),(1843,125906699329684),(1844,9445881521099398504670),(1845,9445881514501254799550),(1846,9445881516150522241214),(1847,11363577191111095369757),(1848,544953148775776276),(1849,1396220891536703513),(1850,3689610048812018343940),(1851,1950094376470724633),(1852,257522057164172478927826354196),(1853,118211594543254),(1854,1013416029299327124),(1855,1396149973036736537),(1856,720660063086346385),(1857,1098995421161300116),(1858,1148544913002610895),(1859,1148536116775346326),(1860,19647332212729983992594454),(1861,1585320401457348633),(1862,1121499673456427156),(1863,1013396238090027156),(1864,136904768757953),(1865,1396185707164639257),(1866,1950128461331210265),(1867,77379554490089513994952861),(1868,1013427027905642644),(1869,122060220809351),(1870,122608030015634),(1871,1441205211435032624),(1872,122060220833927),(1873,118211594215559),(1874,1720444884228038750),(1875,14093884491596093464663),(1876,1044931881714524295),(1877,12987016787982039588881),(1878,1387138925356883988),(1879,8892375584755567239303),(1880,138003609215111),(1881,15385134050509878386741),(1882,11806208975238779346969),(1883,69827109306430),(1884,572023680713678910),(1885,544953148775776264),(1886,824246703007875204),(1887,1441221704109490201),(1888,1441187618913443865),(1889,4464580488032076357682),(1890,544983388030165042),(1891,968373436022988947),(1892,9445881507354093740240),(1893,1098999269652856979),(1894,544971293066657824),(1895,4464404832802060869649),(1896,16108069005),(1897,9003056070092773687460),(1898,10330469445491644112916),(1899,11806488200064943972400),(1900,9408852908469007302810),(1901,9445746397715199697049),(1902,11437553318590417354774),(1903,11437553318590417379350),(1904,131957301805245),(1905,122060489285767),(1906,16712106215),(1907,17181909233),(1908,1387144422915194916),(1909,9187469458837173674137),(1910,11363464595622852796441),(1911,1062977070777794597),(1912,1585320401323089945),(1913,8486502191235264528518),(1914,131947905556497),(1915,8117436686676624883865),(1916,1441205211435089980),(1917,990910129817165977),(1918,122060489285782),(1919,1441187619047645216),(1920,1148524020133838998),(1921,572023680109568065),(1922,4685981957011295182908),(1923,127005875388566),(1924,959366238378950809),(1925,108312164221061),(1926,968374535467376775),(1927,1144037465621381325),(1928,1387207095547764756),(1929,125906363785364),(1930,136904701304982),(1931,84628017489329076144701465),(1932,1860038328989442086),(1933,99516071190662),(1934,707149264137109638),(1935,1144046262788145329),(1936,125906699378869),(1937,132506654728328),(1938,1837528577726980174),(1939,4685959436814605000736),(1940,886453928013460644046087569414),(1941,127008962560183),(1942,4685968444013859799072),(1943,4685968444013859741728),(1944,17181909173),(1945,1842018980395655174),(1946,15237433991081979469849),(1947,7464206541237527723723230841716740),(1948,999917328065290393),(1949,1878051625705553965),(1950,436896998315532310),(1951,14462751817976295047214),(1952,4464580457792821968916),(1953,4501442454830394376221),(1954,1031423832416788613),(1955,106115154460847),(1956,544992733879058461),(1957,106115154436246),(1958,6937425968303824202858545610432532),(1959,1441187619047702557),(1960,72846082459332233862955144),(1961,7932924198398115102855),(1962,1098994319703179412),(1963,1044934631164846246),(1964,4686022490505305563183),(1965,130306356584580),(1966,9445746381771072995481),(1967,1148554810553598177),(1968,1720444884026662999),(1969,1148554809747972277),(1970,1396163716932059174),(1971,125907034923189),(1972,628946084066479763372562038950),(1973,824246703007891591),(1974,1085494515601817736),(1975,70126220951341721757991046),(1976,136905372786901),(1977,1585320401457250329),(1978,12987016787981436035104),(1979,1153027620231053373),(1980,544968543817842724),(1981,1441221704109490208),(1982,16712081601),(1983,87971199090821),(1984,77380661380305078736593041),(1985,66498779337639291457347732),(1986,8449622212787215507604),(1987,77680605177702377904586888),(1988,13208413752811003355174),(1989,36573843348953219870400537),(1990,11363649242107861958661),(1991,29319919505400515399163929),(1992,1540278906014343187),(1993,1396149423549374502),(1994,26296165952668867930267652),(1995,84122438541444),(1996,10330568524683177787400),(1997,1324087980348203017),(1998,12617996332616565071891),(1999,4464580474287509880857),(2000,255042852133805447216663412740),(2001,6896266878942124304358557175824388),(2002,1396163716931960851),(2003,1031445275242373253),(2004,127008962543797),(2005,968373436425642131),(2006,1013416029299310728),(2007,3984933613069609992221),(2008,1540285504695230486),(2009,131956697145449),(2010,9445881521098123239623),(2011,69827109249079),(2012,572023680109625399),(2013,572023680109568055),(2014,1148544911525994674),(2015,11363685274753373192237),(2016,14295670931),(2017,122060220457095),(2018,8191322730618124664967),(2019,14094852773213029195801),(2020,1540281106178916377),(2021,115457101791187840623108118),(2022,38386900045993434027507756),(2023,36876406917306148840767536),(2024,1261043631469543432),(2025,1261055728781828104),(2026,1585320401457225760),(2027,1711437683563700277),(2028,1044935730676310151),(2029,136904834859108),(2030,3763342978061292322820),(2031,69825498456124),(2032,140200014872726),(2033,2271852729299684337512623165022254),(2034,8781695141205171814550),(2035,210469454010749894714980565017),(2036,130857387729079),(2037,96768030212135),(2038,9150287705672744869909),(2039,5152328797761643523430703074508974),(2040,1724914395572043808),(2041,81073589989720068),(2042,2140065532221906542598),(2043,106115691372721),(2044,122060220588179),(2045,1153027620096893088),(2046,127555161342085),(2047,9445746396615688069273),(2048,8744747577974843482260),(2049,999917329071923353),(2050,29017651170518961356374044),(2051,8191322755906690662532),(2052,477901076598062975933941399685),(2053,113945944521174806136946767),(2054,1044962122311327879),(2055,11363649248705133297709),(2056,520012275326686678888104799910442517905468),(2057,720662262310944915),(2058,9408965508355497320620),(2059,1585320401457291329),(2060,11437373172956055117849),(2061,1540300897388216345),(2062,1071983720075411639),(2063,117661570228361),(2064,1387190602537803812),(2065,9003074084491283415204),(2066,959370086870941849),(2067,3763541157889266212870),(2068,792724804889403527),(2069,968374537145335961),(2070,87971199082632),(2071,1720444884228038718),(2072,945824577910272761031580663852),(2073,10330559516384411435016),(2074,8486502191235465855110),(2075,1035949974516048078),(2076,34156176199688195385278510),(2077,8301994206003068993669),(2078,959354691828908165),(2079,28715419661567709145317420),(2080,15237433991081509568537),(2081,103367843486942513972305945),(2082,103374594950219900188172295),(2083,5903665252851260653701),(2084,12617996332616565317651),(2085,968391028141875336),(2086,968374535937269896),(2087,28715308994614063085436932),(2088,1441221704109391897),(2089,999917327058518166),(2090,104465887043750),(2091,13134550210374361653293),(2092,968378385771577497),(2093,33551012259561783922475052),(2094,1842007985816510510),(2095,134702926586022),(2096,436895897461628953),(2097,27203708975713965023117358),(2098,3320765255824458620974),(2099,824256599484260375),(2100,11806353092076257017881),(2101,208914457780309),(2102,140204444229811),(2103,16174760113),(2104,544971293066657809),(2105,126457663250599),(2106,544971292596895776),(2107,279808000370424894123485380652),(2108,1445691218205253670),(2109,208915732987964),(2110,1261055727976554521),(2111,279801652587471656092023791662),(2112,69825498456117),(2113,4685981958109330333749),(2114,314470321470447075264389660716),(2115,12987079838376689066064),(2116,959372834039341206),(2117,4685896380920317272089),(2118,314473646385412919117069566022),(2119,720660063086321799),(2120,38387564200831634563891248),(2121,421967249968925371922678417641454482661380),(2122,860257355937153121),(2123,169328750534692),(2124,14093884496543895789647),(2125,200664764760108),(2126,1720444884026400827),(2127,1842033274382549031),(2128,208914457813083),(2129,127005875159187),(2130,15054128493344745832480),(2131,10201260055),(2132,208914457518133),(2133,27203708975711765798461486),(2134,11806425149670295044141),(2135,140202833617053),(2136,887275652884635668),(2137,11806353092076257058841),(2138,12987016787982039916561),(2139,279801652587471656092023791660),(2140,720660063086346256),(2141,3763397025106856566790),(2142,1441256888481579040),(2143,62642344035143504190247107892770881580),(2144,1819524072808636460),(2145,175926222970909),(2146,13208422760010325221414),(2147,8560329705973257527431),(2148,33551012273072582468943916),(2149,15238406774100727439415),(2150,240189082819664412155060797484),(2151,1697910391671627831),(2152,13208337187768711503919),(2153,959350843336884357),(2154,116561924366473),(2155,6490611260739975555614857920610321),(2156,4686017987458252841020),(2158,8560316169884131492006),(2159,1013398437112578076),(2160,1711434934314868765),(2161,127006345191602),(2163,1720444882952773703),(2164,14094852773211485651023),(2165,79791723824976111685672964),(2166,66526628241468),(2167,66526561083452),(2168,1711434935388610605),(2169,8892344059559316553885),(2170,945882908765622169971961856047),(2171,15385007946422381330458),(2172,208914457567291),(2173,14093884496544365289527),(2174,3689691126247949672454),(2175,11363685292895314935828),(2176,11363649248705133256724),(2177,111225861386506744799559727),(2178,106115691372716),(2179,869295345343234198),(2180,100617462005910),(2181,13577312604388730724423),(2182,1315106070867517444),(2183,1720444882952626235),(2184,217709544120398),(2185,217707664891948),(2186,9445881521099398504638),(2187,9445881521098123124919),(2188,6678405983748827086872),(2190,453140764064730983749097545813),(2191,824242854582960260),(2192,633902377437019264621860823188),(2194,70126220951324678992216199),(2195,3689754181594427990037),(2196,136346421878869),(2197,869283249036984348),(2198,619043772604215822317322813572),(2200,680113368560476225),(2201,27203708975712865108738092),(2202,4949361084055072314427427496058965),(2203,1157565304919687264),(2204,29319919527919614859681814),(2205,9372044968370992496788),(2206,1121520015226888349),(2207,1148524020670898357),(2208,32945590042491546430193692),(2209,1153061705292882080),(2210,274855634311405921422960656412),(2211,59243416400319521383055493),(2212,9445881489758954455197),(2213,7748821341411768855456647788003356),(2214,85767611654165),(2215,98966516178965),(2216,1711427238203236405),(2218,869298644213735602),(2219,1387176309222187044),(2221,10268778512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722680,get4 s2722680 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722680 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3c13f90290261 0x22761668b090426 0xc4c10c8ca12275 0x19e416686b72262) (w 0xbb444e489fa252 0x281446a489d81ba 0x7c40988a6b98a2 0x374253889d151a)) (q (w 0x31066428312913b 0x447406e80ef113a 0x44a41668897113e 0x86c53e912c912f) (w 0x21dc43e489f8426 0x29f644b871508e2 0x3c4c44f86791021 0x7dc166867905e6))) (q (q (w 0xb3458f8a6b150a 0x3a45c848118cf2 0x204404f889f801a 0x44a444b8a7d0732) (w 0x49407c4a6b894e 0x29ac5c8c09f000e 0x44a41cc848b1022 0x1a4a408ca7d112e)) (q (w 0x2bf443e4a6b8bb6 0x15b4339869708e2 0x19e416680a514d6 0x20cc56986b494fb) (w 0x21f427a8b831412 0x8f42ee85db08e2 0x97c53e8c41003a 0xccc17683250492)))) (q (q (q (w 0x245461687630f02 0xbb616683990cf2 0x15b41248c4d0019 0x1dcc546809b03e2) (w 0xc4c10c876305da 0x20443c08915185a 0xe648948679112e 0x168a176c2cd0e2a)) (q (w 0x14ac89a45a3859a 0x19e416682f31616 0x14ac708891c9023 0x3fc0068c5106c6) (w 0x3bc06e80e5113a 0x204406e80ef1882 0x3be17682cd2252 0x84c34c8bf71219))) (q (q (w 0xb3419986fb0d62 0xcc405385a29023 0x84c10c8249001a 0x7c40fb9105061e) (w 0x20444fb82ef0cbe 0x13d45c18a091066 0x2e4444f45a3859a 0x168c253848b013e)) (q (w 0x11c400088c31116 0x1eac4b28c6c8b47 0x11c448a8b8306c6 0x222c2d18c47121a) (w 0x36222d1c0011186 0x3a3458f86fb220a 0x4552408c679059a 0x1dcc0064897859a))))) (q (q (q (q (w 0x204404f8b91112e 0x1dce2d1848b116a 0x225c88381f11519 0x3bc2d18773116a) (w 0x224c38a82cd05da 0xbb680f823a81df 0x12444ca87cf1de1 0x1c5623888768b47)) (q (w 0x2023b9c5d50d19 0x5cc8a5481192de 0x250442086b1136e 0x24746df87b90f7e) (w 0x11c428b84e912fa 0x184c2dc41738d32 0x22764b688b08c27 0x118623084650805))) (q (q (w 0x44e2232c11d1bcd 0x25be08e889f8a32 0x29f636e82b719bd 0x247257ec4670ac5) (w 0x2162585c5171ca6 0x6c46df4c41838e 0x1c943df8e26989b 0x337e3b28769132a)) (q (w 0xeea6d4c11d1e79 0x1b8434a4e1183a6 0x2352814c5dd1cb3 0x19e46d790db92da) (w 0x439689480ef1146 0x228a582cb051055 0x44764b6911b81de 0x448e2ea861b1b2d)))) (q (q (q (w 0x160c00b8f95113d 0x20bc4d287e50922 0x2b4c46786b50ace 0x22d46b5912309d2) (w 0xd5c58488d51196 0x11c41778c0b0666 0x19e4072816b0ade 0x3e546f3512da252)) (q (w 0x26946f3c48f079a 0x11c44158aff105e 0x1dc43dc84e902d6 0x28246f38490a25f) (w 0x44bc32885830fd2 0x234456987710f72 0x23544658d6b09d2 0x5ac88e912d03ce))) (q (q (w 0x15bc894867908e2 0x8f26f3d11b21ca 0x25c412f845922b6 0x16c489185f90492) (w 0x202c2b388cf0baa 0x447619986b51052 0x24441fd8bbd0e01 0x92c22890b6a25b)) (q (w 0x92445a86370c72 0x16c48918f630bf2 0x1a7489688cf0baa 0x2ec1e4911d0d36) (w 0x201c5c1848f0196 0x20c449c8a1b134a 0xb3c35a8829105e 0x302c17a8333057e)))))) (q (q (q (q (q (w 0x2344275847105de 0x15bc33c8d6b15a6 0x31a46de88b4a16f 0x2e0c50488330d6a) (w 0x447643e86790162 0x114414c82952199 0x25c431c83191aa2 0x3d8c2fc8249116a)) (q (w 0x15942ea85b12246 0x38742c183c9119e 0x20bc4d287e5091e 0x1f3c27584711056) (w 0x3d8a2b2c771100a 0x44b445a88cf0baa 0x32c05d83c918d2 0x20c45c1848f0d6a))) (q (q (w 0x160c3f487e71412 0x1fbc2b286510d36 0x79c0f887710f72 0x2344569911d216e) (w 0x21f44658d6b09d6 0x11c46f3896d11aa 0x43942b791290cf2 0x3fc44f4565a236)) (q (w 0x20a44b2902e9bcf 0x23342ed8adea16f 0xbba2b2d1290aca 0x1612866c0e51612) (w 0x13ac72e45859afe 0x228c43e88cb1aff 0x44764b688a2a237 0x27725c5c5dd1715)))) (q (q (q (w 0x9bc4148d8102f2 0xccc58486b51542 0x2c406082ef10fa 0x2c3459d8e210a2a) (w 0x159c27481c91b7e 0x232c45a811115a6 0x36f443288cf11a2 0x19e423888a311aa)) (q (w 0x17742ea88cd223a 0x19e407790e50d26 0x228a6c0c5652252 0x335c88150e5a1b6) (w 0x16a417e86baa207 0x1f8450d89651016 0x44b62b385fb1c3a 0x38a4897c03d0f21))) (q (q (w 0x1f845748939060e 0xc0a898c1110fd6 0x123432c8c970eca 0x3148988d290b06) (w 0x44c60888471016e 0x4f409f90eb1c51 0x43ae08887250f7e 0x43ac3b487e9160d)) (q (w 0x44443888b6f079a 0x422c293913115fe 0x1a3437288b506de 0x1a6489688cf0baa) (w 0x1612583c11108e2 0x1be41fd91110792 0x161605b80c50596 0x42842c28f4d0921))))) (q (q (q (q (w 0x38a448e8bbd07c2 0x24e450d8a091062 0x1f843f487e70e4e 0x233c2b38e1d0fd6) (w 0x2c1c46a8f5f0baa 0x2194468811115a6 0x19e407784711146 0x36040f385652252)) (q (w 0x44a433c8b8b119a 0x24445de85848fd3 0x1fbc59d8e210ace 0x1dc40e488cf0f72) (w 0x1a4c46888b50baa 0x5cc46a8d6b1b7a 0x2194465811109d2 0x19e407784711146))) (q (q (w 0x1fa46c081e72252 0x17d2077c8cd0aca 0x1634134841f1716 0x19e460582ef0b22) (w 0x3d6a0b9c1f90bb6 0x15962c8858d0052 0x44a433c8a6b01dd 0x16164b6890681df)) (q (w 0x347a3f4c7e11c39 0x1a8635082c71b56 0x2712535c6550d75 0x2c2417982ef059e) (w 0x11441f08b62938b 0x13a459d4b078a2a 0x2c2e0888b0a96df 0x17fe2ff820b0b51)))) (q (q (q (w 0x8125dec5e52071 0x8ec12e8bf3000e 0x224a12ec6610472 0x1ec424740ef81de) (w 0x313628c8c4c8f63 0x1ab268fc2790d75 0xd47ee4d819066 0x3d6e0eb81149b57)) (q (w 0x3c2a81cc5db1535 0x30242b250eb987a 0x13d4441512d9cce 0x44d630b8ad0a263) (w 0x44e61248aeb0c25 0x252c223906f05d9 0x86c783888f05a6 0x149c01b902685db))) (q (q (w 0x1ee409f891d0962 0x43d2783c4710e42 0x20cc8a850f586e6 0x452e62a84f51412) (w 0x2824258910b1e99 0x1d7c49c88070e4a 0x1d7617287570eba 0xf405e80cf1e6d)) (q (w 0xc1417284b10ace 0x1c2c49c880b100e 0x20d4414883115d2 0xb042f184710102) (w 0xdac88591329017 0x3cde181900f0962 0x2ba43858939100a 0x13cc3f587e11252))))))) (q (q (q (q (q (q (w 0x178c2388d3b0b02 0x202c34d86510582 0x201c79b4f4d8682 0x20c4574870b1272) (w 0xb0423888351052 0x454424689929e6f 0x1a6c7a683c91e6e 0x3cde2f183411016)) (q (w 0x1c9c7a6c1af0279 0x19543ae5133906a 0xd0423891331b32 0x1d760778ad7018e) (w 0x20a44b28af711a9 0x234407783410102 0x1b8436b8af796ee 0x17e42de4b77a252))) (q (q (w 0x149c1f0843aa267 0x454e3168d988877 0xfc25bbcb771199 0x257417251558c32) (w 0x1df4385839ca2b3 0x1c945048e26a2bb 0x389e3ab875f1272 0x326a5f9c21b17e5)) (q (w 0x35c652515f8036 0x3a3c0e88ca581c6 0x44a45718b76a2c3 0x458e28c901696ef) (w 0x44ba22ec1cb08b9 0x12c448e83050862 0x2a4c48e512f88e2 0x233a549c517153a)))) (q (q (q (w 0x3cf446551658baa 0x459e84088d49e7b 0x45a65bb80ef1196 0x267c52ac51914a9) (w 0x23442f191511066 0x232c27486d501de 0x44a45bb9169119a 0x384e7098c3096ef)) (q (w 0x38723aec10b0eb9 0x2ec4006516983ce 0x44a45718b76a2d7 0x45b613e822296ef) (w 0x228a8b7c2070609 0x25be274847112de 0x44a446586e51169 0x202c713517196ee))) (q (q (w 0x2772405c0c71266 0x10ec713c4f309c2 0x11c42f1856715fe 0x1a647ac85fb0d32) (w 0x2eb61a48bac8877 0x1e7457785790925 0x138478389fb132a 0x178c21d8aff09e6)) (q (w 0xce416080c708e2 0x1a64088880b068e 0x15e616a800c8877 0x13a423880c70b45) (w 0x202e84d85ec8b47 0x32fa5bbcb771169 0x1b8c4684cbf856a 0x212c0328cbe9e0f))))) (q (q (q (q (w 0x494090887d001a 0x3d8431586ac997f 0x32fc43a91738d32 0x113c22c89411082) (w 0x3343dc87bf0346 0x25f448e8dbf1306 0x11c425380ff169a 0x2e044374cbf89d2)) (q (w 0x42e443a8f150d32 0x1efc0d184591082 0x24746df89830162 0x1b64238851912fa) (w 0x18043c8517589d2 0x46c5a28f2f130e 0x11c485c8ef5036a 0x21f24c3c69909d2))) (q (q (w 0x261c46a5177839e 0x2f406680cf22ee 0x45de37186d90162 0x1a647b0862b15fd) (w 0x23548bcc4e908e2 0x26544b287cf0a92 0x11c48bb84910f56 0x44a45bb86d901de)) (q (w 0x3e8a8bbd17109d2 0x2f3424880bd019e 0xb7441d803b132a 0x17ec5c0908d07c2) (w 0x21d478a869910de 0x32fc8ba851922ee 0x1b6407784711e0e 0x45c4274912916ee)))) (q (q (q (w 0x3c1e4b6890a997f 0x45cc46a5175915e 0x1ee43df89411082 0x13a428c891d1306) (w 0x25b443a517381fe 0x45d28bdc86122ef 0x1b643718cbf22e6 0x45ce8b8912916ee)) (q (w 0x2c40d184592171 0x11c44be8dbf1306 0x45e42a450b989d2 0x1eac4ca89650f9e) (w 0x45e627484710922 0x33c4c381cf13d5 0x45e405880bd019a 0x146485c87452172))) (q (q (w 0x2ddc37186d901de 0x45cc8bd91712252 0x1b8c36c8cbf22ea 0x45e23a2d12916ee) (w 0x11642a949878a2e 0x168c3a249eb838e 0xf423a2d17101de 0x3ccc2f285e30f0e)) (q (w 0x2c4c2489151019e 0x1f3c08d89951282 0x11c428c9017113e 0x260a08dc4e90682) (w 0x158a44fc519023a 0x40a4894498388c6 0x2aa62ed8aa896ef 0x1a5265fcaf71199)))))) (q (q (q (q (q (w 0x32fc45a50b98baa 0x1d148948aa916ee 0x8ae1158312997f 0x7447208a3f02a6) (w 0x1994569914b10fa 0x2aa42388daf0d2a 0x1d1489480ef10ca 0x32fe5bb8cbf116a)) (q (w 0x240445590831fb5 0x1a542ed8af711fa 0x2bde894874501de 0x21f474780ff1e6d) (w 0x33405888a311a2 0x228a747c0ef119a 0x36ec74783411326 0x3cda6ddc0ef2252))) (q (q (w 0x2aa44364e8f823a 0x21c489487451d1e 0x2bdc6dd886101de 0x2bde5bb8cbf116a) (w 0x2ddc4688ad30eb9 0x2bdc3a291291552 0x2fcc600825c8ebb 0x17543b986610436)) (q (w 0x1d763ae88b484bb 0x3c5c80c81991239 0x976554825c95ef 0x24f60d7836d1279) (w 0x44a252ac7cf14a9 0x232a5bbc7451dce 0x2ddc07788d10236 0x232a3aec75d116a)))) (q (q (q (w 0x19941154bf3a0c2 0x3a440ee869102a6 0x235428691168457 0x2c427a8bab12fa) (w 0x3fec0aa887d0666 0x3fc51f80651c82 0x219432f81dd0456 0x8ae23886911196)) (q (w 0x1a5265fcba7175d 0x13d442e4dbba2ca 0x39f449c8e169d1f 0x136405887e11c76) (w 0x11c43d88e150b02 0x1cd486d45818ace 0x1cd60ee80cd10fa 0x17fc29481e913b9))) (q (q (w 0x1c2c50d897d05d2 0x1eac34d869d023a 0x315427a8bcf0f6a 0x42bc5d7887d0666) (w 0x159c238896d11aa 0x16041e481dd0582 0x234439a856f15a6 0x1d743a286950bba)) (q (w 0x232c43280ef2252 0x1d141158dbb1146 0xf12115d1290eba 0x32fa2c0c1cf174e) (w 0x13a416e4735839e 0x1ec61a4870885bb 0x21f25e7c4e91532 0x448c5698bcf0e6a))))) (q (q (q (q (w 0x17e416e88d50d1e 0x233c3b986610b62 0x32fe8b2856f08e2 0x74c4228459113d) (w 0x2f3c42e8ba7175e 0x448c43088710bc6 0xb7443a8fbd0d1e 0x198433285b10bf2)) (q (w 0x459465f886f0ee6 0x17ec16e484588e2 0xe3415083c285bb 0xb7446a87358e6a) (w 0x2b4c5e7887d039e 0x15bc2388ee711a2 0x3bc1158865108a 0x8ae89487450eba))) (q (q (w 0x445c59b82131c05 0xb76332865f17ee 0x1c9c574811115ed 0x1eae3d589390f6a) (w 0x36f2422c1a31645 0x21f45d688d505ba 0x10ec46842dda27a 0x129c12e82dc8877)) (q (w 0x21f212ec2db08e2 0x23543d590af18aa 0x232c12e88a30876 0x1d743a280ef08e2) (w 0x168c5bb822b2252 0x2182115c0ef0456 0x2aa4466425d92da 0x8ac894874505bb)))) (q (q (q (w 0x10ee0e787348457 0x3e822d1c5191f1d 0x834567473587ca 0x1d761ef91328e8b) (w 0xebe4fa83af1fb1 0xab615682a30491 0x136a3d5c7fd1239 0x11c42498491079a)) (q (w 0x136e14d8dd88927 0x265464d8c0305d5 0x2ba476f47fd93f6 0xdcc14c8ff4913f) (w 0x42c7a64af786d2 0x2cde0f385909647 0x259425780ff187d 0xc4a5bbc9391436))) (q (q (w 0xe043d54bad813e 0xa2418a47ab8a56 0x1eae08e87aa979f 0xb4c1874c038582) (w 0x32fe4e4823a987f 0x36ee47a85c911e1 0x24726ecc61b0b71 0x2d346f44e0397d6)) (q (w 0x385e5f58e15894e 0x16ea71dc283177d 0x1040344e7d9ed2 0x4447014e919ffa) (w 0x2bbc88689329c07 0x23f42e388fa95df 0x3c5e0fc912c9dcf 0x37661248aeb1bb1)))))))) (q (q (q (q (q (q (q (w 0x198c32f816109ad 0x2cb64dc8b2c82c3 0x39ba495c92b1c39 0xa542ba4e6f8582) (w 0x3cde79a871e8aeb 0x41da7a6c61b177d 0x2cb45584f698bfa 0xdbc4d082e4965b)) (q (w 0xb3463d49a18582 0x3d161668f4498f7 0x3e022e6c6750b99 0x11dc7e446758db6) (w 0xe6e2e1839a9f03 0x378a7c7c1d721e5 0x13d45644de38dba 0x3e8636f91209593))) (q (q (w 0x3c5a49ec1091279 0x2fc3e14f178cfa 0x1a861bc86a09f93 0x24aa176c5d305d9) (w 0x69c041492b8b86 0x3e8e64c8fa28107 0x40227ecc03721f9 0xd245b04fdb83b2)) (q (w 0x31360858c4c96c3 0x5525efc5c917bd 0x68c6295009839a 0x41de21e85b698a7) (w 0x8aa879c5c30455 0x6ec09e50fd8b82 0x2cb659683a0a21b 0x1d2258dcb1b10c9)))) (q (q (q (w 0x32b2890c299052a 0x2fac6f44cad8a2e 0x37a614d89bc97d7 0x3762894c66f0621) (w 0x241a896d06f1566 0x12b2899c9010b8a 0x41143c8514b8b32 0x44471481410a2a)) (q (w 0x2dc06281c91c06 0x208c3938ae908e2 0x380e34388171272 0x380c20385c51be5) (w 0x38a40a08553006e 0x405b81c90222 0x205c49c88230e4e 0x123c00c8821133e))) (q (q (w 0x1a1c40c89950922 0x17144374e0388e2 0x433c343516590da 0x3f642158492a19f) (w 0x267c0a18a870aa2 0x139c39389951272 0x206440b8821020a 0x26c46e889971046)) (q (w 0x145c23881c90d0e 0x124e2e288ce820b 0x320c77344e7919a 0x22142e48888950f) (w 0x37461608ec49907 0x8fe11f83351291 0x3b1646885c7119d 0x1f6a4aac9550279))))) (q (q (q (q (w 0x3b9e88082eb03d6 0x1272489c9130279 0x34040a14fd9804e 0x416e219905a9a03) (w 0xe961d085750749 0x18f22bac4310f21 0x92231ec257049a 0x15ac811427f84fe)) (q (w 0x3dbe10d8f6ea047 0xe82596c3751659 0x3c440dd910d20ce 0x7ec49a4f11867e) (w 0x1a7c26450678ad6 0xf72264c52108ee 0xb4c18b5171882e 0xb0c1725173940a))) (q (q (w 0x16fc337830ea2eb 0x24941ef85f906c6 0x259425784b3134e 0x55c25651799272) (w 0x55e35f89250bf2 0x4114129831b2175 0xc147cc8e3704ee 0x1c9c38589392032)) (q (w 0x1a1c411881715d2 0x411608882c11396 0xe9a8bdc0df0019 0x45f619e82eb049a) (w 0x45fe1b681af1485 0x47c182803d0965 0x23fc4bc88bca303 0x46161e98402a307)))) (q (q (q (w 0x35d20afc15f0805 0xffc29e51878582 0x11dc257453d87fa 0x34a8c5c5212313) (w 0x4122069c6f30e32 0x484851471988f2 0x428e075800ca093 0x2e3c15e518d81b6)) (q (w 0x2e3e3a48d26857b 0x2ea2693d1050f49 0x36c0064ba98bc2 0x46461be90baa31f) (w 0x1c7c4fd893922b1 0x42c05f813d0e42 0x464e338830ea2b3 0x33b25f6c11d17d9))) (q (q (w 0x7c4178519583ce 0x432e49d90caa32f 0x46661218245072d 0x2661648099033d) (w 0x16ea0cfc2431629 0x6948ac4b15a2de 0x14c473451598a56 0x14ac0d28954a2df)) (q (w 0x466e1c68e6a92ab 0x466a493c1dd124d 0x27c07b519b8c3e 0x467e312864aa33b) (w 0x3cde1b68f371645 0x4686119892922d1 0x28c2277c4ef0aa5 0x474406c95b101a)))))) (q (q (q (q (q (w 0x159c678495b8702 0x15341b18a8e9463 0x1c640694a8f877a 0x2e043298b768e33) (w 0x13be22a84ee96ef 0x468e2fe83e112e9 0x182e35c827b0c15 0x409a492c653124a)) (q (w 0x469625684af0076 0x5428d3c3830d7d 0x29c09951a9947e 0xdac1b290baa357) (w 0x2c528d6ce33060a 0x1c02255c3df0956 0x1cf258ac0c3016a 0x12a42d351af8f1e))) (q (q (w 0x25945bb44a98cae 0x2fc7884b779bfa 0x32fc1c28c3e9bfb 0x23042e488bc987f) (w 0x256e295895a997f 0x3d3a788c0bf1e81 0x36c7cb4f4f867e 0x12ca8d8c80902a6)) (q (w 0x3e728d9c10f07ca 0xf945ba4f9d88f2 0xb0c11f4b75821e 0x46d619f8c78847f) (w 0x415269ccd39102d 0x25c06950558436 0x70c0e58846a36f 0x46ee1b1830ea373)))) (q (q (q (w 0x7ac39f833505c5 0x403c1088fdd0e72 0x2a2c6548303023e 0x47e1608ae90e16) (w 0x8ca108c4470c41 0x7dc86682a3050e 0xa1e03381cd00e2 0x34b42db8ab30491)) (q (w 0x1b3433386a30d4a 0xe2c36e860f1892 0x1ce65d383bc8c43 0x2ace40c89411b31) (w 0x27ca4f6c9ed0d25 0x6c47a051bda0da 0x47068398314a37f 0x130a8e1c0f51851))) (q (q (w 0x3a6c6ce51c589d2 0x197c33186cb096e 0x14d436b8daf0d2a 0x471e23e84b69b3b) (w 0x36e24ccc999105d 0x30ac32551c9890a 0x316e3088c5aa397 0xd0441a877d1d7d)) (q (w 0x198c25b51cd9b32 0x89611283bca39f 0x3c9a8e8c0c70279 0xadc39c51d38bc6) (w 0x14742a747398426 0x47562f08d988a9f 0x1e5c88884e501a5 0x454c35d51d78df2))))) (q (q (q (q (w 0x1d5c3858965106a 0x1a6416082e51342 0x361421689909343 0x37562ee8dd49323) (w 0x384e1bf820b1c25 0x31560668e5518a9 0x33ea72ace9b07e5 0x41c380515397a2)) (q (w 0x1ff28ecc3fb0202 0x445a3fec65b058a 0x42c4aa51db8a62 0x3ff4034823a92ab) (w 0x477e223864aa3bb 0x79c78885c10469 0x4f439089fb05d6 0x47861c18c069e23))) (q (q (w 0x100a8f1ce2f1515 0x1c09751e5887a 0x18641f585b6a3cf 0x3bb61a48eeca3d3) (w 0x47ae2f385e31291 0x1d764d1875d0959 0x47b60a080110279 0x3f361a183371f99)) (q (w 0xd40d0872b1809 0x140424d40318062 0x68633d8403230a 0x24d2395c1c11b8d) (w 0x3262602c2031816 0x125c2488033002a 0x16aa64cc13d0286 0x50401a91ef806e)))) (q (q (q (w 0xa5466d4d059a0a 0x4ac05742938526 0x33928f8c48505aa 0x38be4de86871c5e) (w 0x5041638035159d 0x38bc181830723da 0x208c5748cab0e4e 0x19c425b4cab8d0e)) (q (w 0xdbc34c8fcea3e7 0x20bc5e88d109f9f 0x445c4bd19b22 0xd1444a82f29b23) (w 0x21fa8fac2db0666 0x7cc11951f7974e 0x75c5d383bea3f3 0x47f604f8130a3f7))) (q (q (w 0x79c32a91d50b1d 0x47561a082eb05ca 0x3fbe1fe84171fdd 0x3de28ffc0651f2d) (w 0x465c8824f798682 0x480648a82cd112e 0x1aea65ac53b1969 0x12ca901c69912ee)) (q (w 0x10548025205832e 0x481e0db899ca00b 0x482624e84d90d69 0x4a48018ddb0975) (w 0x15fc9044ddb88fa 0x3a0c1ee5209878e 0x483621889dca417 0x1d3e0d9874f053d))))))) (q (q (q (q (q (q (w 0x6662a481991bd5 0x19a430a83f3097d 0xfca907c6cf0da2 0x2c442485211887a) (w 0x48564bb89a2a427 0x485e36f85350ac1 0x169a14ec7510539 0x35823a8c5a91af2)) (q (w 0x25045804d6189ba 0x2c063438819132a 0x20da6bcc5030939 0x204431c52198a6a) (w 0x178c2e185fb0d32 0x100429790349023 0x13d45888c34a06b 0x30d624686b49623))) (q (q (w 0x486e14d81c5074d 0x3b5a90ec5031a1d 0x2b0e34c836f1586 0x1b42822c0c72089) (w 0xfcc71c84470716 0x208a71cc6df0a6a 0x13843584e959d2a 0x3a261608e88a43f)) (q (w 0x1bfa910c0c71e81 0x1282911c0b7018a 0xa2431152258cf6 0x2b9a913c5bb0b6e) (w 0xb3444b830f044a 0x48a63c48750844b 0x48ae1df89f90789 0x2e22916c8970135)))) (q (q (q (w 0x267c6a7522f8db2 0x195426152319042 0xd2c88189dca467 0x48d627b84e50676) (w 0x3a6a91bc5331d35 0x7744c552398a5e 0x1a9489685b69317 0x183c2e986670d46)) (q (w 0x12c2896c6db1cd2 0xe341af44b18ca6 0x1aba91dc3250486 0x48f63a48bbd0696) (w 0x3a6c0918a4d0019 0x293633686610972 0xb34623804d17ed 0x402c91a8080a47f))) (q (q (w 0x25042f186990f6e 0x201c40b89651032 0x3b46fa5235903e 0x32a480c80049beb) (w 0x159c8688d70a483 0x195432d89c09ae3 0x342174c75b05d2 0x3152068c9fb1282)) (q (w 0x19ec811475b8692 0x19dc9058b509383 0x139427b89dc98ab 0x154a811c33b0696) (w 0xfac62d520b89da 0xae0158fd898b7 0x22604984430111 0x2c640a04fd983a6))))) (q (q (q (q (w 0x162a58cc11114fe 0xa9c5d352438bde 0x1d661a08758854f 0x202922c70b14fd) (w 0x20c417192478caa 0x38743f587e70e16 0x11f46d847e78bc6 0x2a5e54b91068fd7)) (q (w 0x158427d850123c9 0x11148c252498aba 0x11f46b284bb0996 0x16dc22584b6a497) (w 0x493e1a38c9ca49b 0x141c27f8fd90805 0x141c27f84029fb3 0x2e6e1f58b9aa4a3))) (q (q (w 0x8ea929cda10055 0xfbc10e84bb0082 0x14044c152558ba6 0x3ba63858ee89307) (w 0x495e12c82511d99 0x53a92cc36312bd 0x1b9c21c51b1a362 0x33760598cdca4b7)) (q (w 0x5a292ec56b0b75 0x179c35a4169899e 0xb047bc44cf8696 0x43c563829ea4bf) (w 0x1d1c39f86ff0e9a 0x43e1d383a104e6 0xd760c3835d031d 0x3bf22ebc6e10bad)))) (q (q (q (w 0x1b842ac4ac78a5e 0x25048ea526188be 0x498e41188190e16 0x2232932c2b70469) (w 0x13fc24f526781ce 0x451e1ec914689ff 0x326bcc0e71af1 0x2ac2934c0270146)) (q (w 0x49ae16081bb017e 0x475c4db84370d75 0x5c05c803912ca 0x2ac46af84f70eea) (w 0x296c5a983a10eb2 0xdbc93586990582 0x84644526b868a 0x35e46f78155093e))) (q (q (w 0x33e2644c1d10a06 0x348c6b7526d8db6 0x17643274d2389d2 0x12ea937c5ef1adf) (w 0x100428452718246 0x145c6a2527387fa 0x49d62e4868a9a8b 0x24e48208be50965)) (q (w 0x225424f4be58222 0x225624584d909e2 0x424274cc3d31d31 0x305c512504186de) (w 0x42dc35750919022 0xf141e1833306c6 0x1a642f190910522 0xffc2828078a123)))))) (q (q (q (q (q (w 0xa36146808680f3 0xe5a52ec37514b9 0x259c4154397864a 0x297285bc6991236) (w 0x357a93bc4f5068a 0x322293ccabf0caa 0x1804713527b81ce 0x2bf60ed8afca4fb)) (q (w 0x3b9293fc39b1979 0x1f3477852818cee 0x1a7c5c04ef19e6a 0x1e2c3c487551a96) (w 0x352e91487428f17 0x3da592cb250ee9 0x46746a040f7800e 0x48a623184029e6b))) (q (q (w 0x158c297928388be 0x13e435645638aba 0xe0c1bd923d177a 0x1a641fd876d0f92) (w 0x2f544c18d9e8edb 0x143453c45638ac6 0x386e1f78e1a8f93 0x33ea942c51712f9)) (q (w 0x4a262f192878b86 0x265e2748471132d 0x4a2e23884e91899 0x1602946cba70781) (w 0x12da2c0c1cf191e 0x197c334868d1bae 0xdfc1a6468d8d9e 0x1984349437986f2)))) (q (q (q (w 0x1b8c5ed4c8f8b62 0x437612190dc9baf 0x25943c5c78b0ea1 0x444406528f9436) (w 0xa9c5fa480d8a2e 0x36142a542a79796 0x38940ce89a28a97 0x2be16b80ae833b)) (q (w 0x28c25c84d10ce5 0x2a433940a3813e 0x127c25084cd2496 0x15ac33d847d0146) (w 0x3b8c1f940a38012 0x113414640a99b1a 0x113634c84c2851b 0x480a250c6dd1cd1))) (q (q (w 0x254449b44cd8702 0xde61b7837889a3 0x24de220843d09a1 0x253a488c91113b9) (w 0x253e2fd8a1b12ca 0x34e24a8ca2b2425 0xe0408486871c62 0x2fd606a8d829457)) (q (w 0x3dca401c51f1005 0xc2c25f4d398a3e 0x255c87d430b8ce2 0x360e01e8ff492af) (w 0x3c3a515c51f1455 0x15467a4d8d87fa 0x316e2e58c5a9c63 0x481a305c60b0d79))))) (q (q (q (q (w 0x45144d14f0f86da 0xc6c4a089650d5a 0x2fe45f48819102e 0x42527b9c6990d06) (w 0x14ac85b50958b82 0x45161f784baa16f 0x481e16a812b0625 0x18da62ec0eb18b9)) (q (w 0x170c4ba463793b2 0x36341ee49d98736 0x45ee078917aa427 0x3a8441b809f0019) (w 0x3a862808402906f 0x3dca2c3c2530b0d 0x147c745524b837a 0x15340e4924a9d17))) (q (q (w 0x13c43418821133e 0x3de00580f6a497 0x4a4629785330805 0x340a949c6a31ac5) (w 0x93c6554d038dba 0x4a5e3628314a52b 0x41a41d3837120c5 0x27c2831c1c91a2a)) (q (w 0x41a623e8e3f106e 0x34422adc1d50ab5 0x188a688c9291282 0x38c03c46238516) (w 0x2b3a03cc1d10012 0x4a662b38ce91a0a 0x96012842107b5 0x224c43e80e510c9)))) (q (q (q (w 0xf9c3bf87a08843 0xf4215829b08b6 0x16a44ec89d714ca 0x159c2fd85c30736) (w 0xc3a3bfc5e30d32 0x41ba3d0c6d30cd6 0x276632686cb0d4a 0x1ad43288bf523d5)) (q (w 0x1c2c4a08a1b0d62 0x206440b80b915d2 0x171c34288271046 0x26428f5c3490582) (w 0x97c13f49918856 0x4a6e119827f864a 0x2d6406180131395 0x16f46d2831696b3))) (q (q (w 0x36962e9821b1296 0xf3a7a1c1c31e85 0x11146a6529d802a 0x41c37c4d4d87e2) (w 0xd9c37e41018202 0x121c353529f86e2 0x2efc1458316890f 0xc944fb46a7843e)) (q (w 0x2efc0558914977f 0x2452052c67d014a 0xca419689f7013e 0xb342b580a50ce6) (w 0xd1443f409f8cfa 0x9a457340a5916e 0x87c12481ff0b1a 0x2ae04f867d0ad6))))))))) (q (q (q (q (q (q (q (q (w 0x2eb605582cd1759 0x7fc2c6826905ed 0x30ac1244bbf8cfa 0x2ac2dc8bad177e) (w 0x27e166856b013e 0x19f410185651851 0x7fc2b28bbe8157 0x2eb633e82cd0ad6)) (q (w 0xb342b582212249 0x15ac055809f001a 0x19f46fc40ab859a 0x461492184029857) (w 0xc5c196867308fe 0xb342da83f1009e 0x34b461582490cfa 0xcb630880ab0ad6))) (q (q (w 0x3caa308c9350019 0x80c308432d865a 0x16e41108611801a 0x24d6055809f0ad6) (w 0x7fc5df84990b21 0x2ee43638a050ce6 0x16ec02786a7062e 0xb342b586110442)) (q (w 0x24d4055809f0cfa 0x1842055c935065a 0x431a0ffc56b013e 0x184c2fa432d87de) (w 0x100c56a8249043e 0x80c2c8858d07ae 0x19f41668bad001a 0x15ac19681ff013e)))) (q (q (q (w 0x173c0558f2b07d6 0x2ae0928c1a813f 0xb3458f88391865 0x80e1a08aae83ff) (w 0x1b1c18b421f85c6 0x6cc42844998ce6 0x2bc40668ac88c23 0x162e8c2858a8ce7)) (q (w 0x3d340fa91730491 0x21f2262c5cf098a 0x162a353c8c715e2 0x4614262458b8cf6) (w 0x7d46ec48398cf6 0x126420f82d30b1a 0x3fa42e7856b098a 0x1264332916a8933))) (q (q (w 0xfbc02788390912 0x88600684030442 0x21041cf8c071f99 0x1ee43df877d179a) (w 0x43da244c6990f82 0x299a24cc47309c2 0x130413a862f082a 0x1a1454e8d99086e)) (q (w 0x20d435e86bb073e 0x1c2c4b287771032 0xd0434c875713f6 0x10dc2608a66898b) (w 0x1af435d82750c5a 0x2594411877d073e 0x1a646cc8415102e 0x20644a08341153a))))) (q (q (q (q (w 0x20e61a08bd08c5f 0x277249ac2d313f1 0xe8435a82730816 0x27e67118cd1074e) (w 0x2d3a557c31b2281 0x208c5748037006a 0x37da564c8171272 0x26021f4c3e9235e)) (q (w 0x2fa43579011082a 0x1a6435884c10d32 0x20644a088230efa 0x10dc342881712ca) (w 0x25d24c0d20317f2 0x3982306cc450c1a 0xf49204b4f83aa 0x32dc4a6830723da))) (q (q (w 0x208c3938ae90222 0x2efe33d8e34975b 0x2f461818df70609 0xd0c1cf82510d5d) (w 0x246413d89a284a3 0x24615680909837 0xd141cf897f1539 0x2a5418342ad86de)) (q (w 0x419a4bfc4710222 0x1b7c8cd4a958b9e 0x27a633f89e89867 0x465a65bc2451fb5) (w 0x3d46024d2d86aa 0x37de0ee9216980b 0x27b26fcc6a323b5 0x120c91c49ed8252)))) (q (q (q (w 0x38d624292708907 0x24da730c47d2449 0x3c48a349378a76 0x40461f5924c9fb7) (w 0x13427a9c1251ea5 0xd2433944d18a76 0xfa601e83e88ce7 0x31527f7c41f1fdd)) (q (w 0xdac7174c5581da 0x3bc628c8ef09c5f 0x3f8a833c5c92469 0x38e41fa42938526) (w 0x34162e28d0487eb 0x4a6271cc0bf1e21 0xa040434f118b8a 0x3d5a045c0930116))) (q (q (w 0x41541c291051392 0x2e8c44c42818436 0x42c49314ba383ea 0x3d5e34380010b82) (w 0x454406885e11ddd 0xd044a083c7091a 0x3b44800835c891b 0x3b4688290e286bb)) (q (w 0x3bbe24791270921 0x34ca7f1c52b2349 0x1384877906b1afa 0x25044ca847107ee) (w 0x45ba1fbc6871032 0x205a6bec6db0d46 0x37ee343850d1bf6 0x32ae0d783431955)))))) (q (q (q (q (q (w 0x400619985e120f5 0x14ac858d14b1345 0x43be5028c64a18f 0x34ca892c1b31379) (w 0x138483583f70af6 0x20644a089950002 0x17e47e343f78d0e 0x2af413e85b89a67)) (q (w 0x4a0c55a427d8cce 0x1b6c2e0860f1afa 0xf6c010823ca24f 0x22640fa864f08c6) (w 0x449c27382af0be2 0x224a893c6db0b82 0xccc1a091418136 0x36928a3c1b31d9a))) (q (q (w 0x451c4254da58c1e 0xa4415b82b9116a 0x139c201846324de 0x281429b85311b4a) (w 0x489386db21de 0x2fac4514da58916 0x451e6d2850d17d7 0x87c3ab893b12c1)) (q (w 0x452e16084fd043f 0x118c20186a30d95 0x45be8a386db08be 0x27624e7c9fd139d) (w 0x451c36d85c122de 0xb0410f49d98002 0x87c8a5815e843f 0x7e40fd8893001a)))) (q (q (q (w 0x100c45184e703ce 0x1d6c43e415f8002 0x27f61608471043f 0x15942c880250319) (w 0x13f40b08ed90cda 0x224a0b0c3250656 0x17040b089fd1e42 0x100c6d288a309ce)) (q (w 0xc948a3912d0c2a 0x449c4ec86170492 0x3ea0b0c0010916 0x1f40c5818d03a2) (w 0x2c4fe914b169e 0x7e40fd815f1126 0xcac192816103ce 0x228c27383631246))) (q (q (w 0x185c55e82491b4a 0x44b44ec86150806 0x42459127228e 0x449c8a386db18ca) (w 0x156207dc0010916 0x451c07d86db08c6 0x224c06689ce82bf 0x21f42c781e703f2)) (q (w 0x57c26c8505083a 0x139c45180fb0bde 0x11c46d29147225a 0x1a1a07dc0010b82) (w 0x163c06681e7153e 0x1364282842310fa 0x3b147d488930b82 0x1c110415f9f66))))) (q (q (q (q (w 0x15ac7958f6f0016 0x3d5a005c3ff07fa 0x1b7c45a835d0162 0x7440af841b0abe) (w 0x87c2cb904510ca 0x170400588a30582 0x3ecc7628fa91126 0x129c000847101f6)) (q (w 0x22d436f843a82bf 0x57c2c781e71ef2 0xb0410f904510ca 0x165c2388fa91126) (w 0x3ecc762800b1146 0x407d84a70b82 0x58636f8e9682bf 0x7544258c8b1bd1))) (q (q (w 0x363c6da418d8346 0x92c1ad88930582 0x63c19983271bb2 0x58445a818d030e) (w 0x265424784f510fa 0x208c40c80b10e16 0x11c446886871362 0x3ecc2b5856f0b82)) (q (w 0x407d88a31d8a 0xf1c012841d082e 0x3b14005848b02be 0x42e080fb1f66) (w 0x2d0c7d4415f894e 0x19cc40c8893132a 0x13d47628fb30d0e 0x228c6fd815e82c3)))) (q (q (q (w 0x3ecc2e084a70016 0x2e00080fb1d8a 0x2fac79583df1cc9 0x3ec2388fb31d8a) (w 0x754236415f8002 0xc5c361855d0ab2 0xf6c27e82670cca 0x13c22380070806)) (q (w 0x3cac10d8fe91ede 0xf7c4b541878ad6 0x58443e81871146 0x2c0af850d08e2) (w 0x122c2e08fb31d8a 0x63600080fb094e 0x19f40fc8ca11415 0x3ecc15f82c11126))) (q (q (w 0x81c10e82171eca 0x61c451818d0b76 0x584411887d15d2 0x2c0af850d0d0e) (w 0x3ec7d98ec50ad6 0x1704238848b094e 0x3dbc88e400b8002 0x3ecc2b585c1094e)) (q (w 0x1d7207dc0011d8a 0x259407d821d0a56 0x235434388171272 0x42e084711d8a) (w 0x189c1fb8fe281f7 0x20645e6859701f6 0x24e44b290e90d32 0x2c46a8687102e))))))) (q (q (q (q (q (q (w 0x431c46740fb88e2 0x1a1c40b893912ca 0x11c400580fb11aa 0x95c53f400b8002) (w 0x208c385834720f6 0x1eda07dc8191282 0x1a645de923d09f2 0x57e3a987c707f6)) (q (w 0x235446990d91195 0x61e1218c2482c3 0x6362ee86e31535 0x87e34d84c10d61) (w 0x12ba110cb251ef5 0x261441e813714d2 0x99e28b85fb1702 0xc3a193c24d0b05))) (q (q (w 0x2c45c43f7a20a 0x20aa260c8c3116e 0x174c46744f98d32 0x1aec2fc8bbb0c8e) (w 0x178492d82b706c6 0x259446887b70dce 0x206440b90671282 0x1a0c199833b0696)) (q (w 0x2e0c239869917d2 0x5ac58d84970792 0x13f42bd8b0089fb 0x26bc0b58b1b092e) (w 0x1d7637389cc89fb 0x9ec315842f171d 0x2fe44d185491776 0x1b7449184388c57)))) (q (q (q (w 0x25ae1a489728f8f 0xc0a4b9c1270019 0xbba18ec31d0636 0x3cc444949af81d2) (w 0x442c19b8e269363 0x25044038cc91056 0x289441d883f0532 0x228c64590fb1c26)) (q (w 0x30c41ef82071ba6 0x2334569839b24fe 0x3bc4648adf0bb6 0x17ec34c86e5116a) (w 0x36bc46a8ee5119e 0x1b8446888930cf2 0x27342e08692939b 0x27364498679118e))) (q (q (w 0x259484e90fb1fe9 0x20a414a8299007a 0x33243f6881124fe 0x32240b98c69119a) (w 0x233c2fd89cd01da 0x234437288b51dca 0x36bc46a86990dc2 0x5ce4d888930cf2)) (q (w 0x43ea3f6c5351d35 0x27360dd836f1fe2 0x2d1a4e7c0df1d95 0x21940b584f51636) (w 0x27f62ce912e93b3 0x398c49c80c5016e 0x434388170e26 0x232a389c111060a))))) (q (q (q (q (w 0x68c8a14a0ba516 0x21f43ad89d91126 0x322a4ecc471215e 0x1eac46a4b2585f6) (w 0x22d437287ab93b2 0x1c4c4698a0b164a 0x1c4e08881350606 0xbfc43e8b1b12a9)) (q (w 0x233c46685c311a2 0x11c437287732072 0x17047af88d5026a 0x38a217fc00b11a6) (w 0x25562ce859b1b6e 0x12245e68ce520fd 0x149c1b781110f72 0x2c0a244d08b0a42))) (q (q (w 0x1e442f284f3018a 0x1224714803d204e 0x25544678b8d11a2 0x422c18385270a42) (w 0x235417f88b506de 0x11c407785c11ebe 0xb2416386550222 0x2c4f288d31126)) (q (w 0x28da164c7130582 0x3ac477942ff835e 0x439a244c66907fa 0x10b44d147138862) (w 0x3ec343442f885e 0xf6425185908f73 0x9224aac67b03f6 0x44a450189d999ce)))) (q (q (q (w 0xd040d98a129407 0x284e09683169417 0x276633782d313b1 0xb041818c1705c9) (w 0x2c961608d72946f 0x2d0e2ae84190ac1 0x298a5a3ce55239d 0xb045584b4f83b6)) (q (w 0x71414d8a8897d7 0x2a261ec8e60838b 0x7e47b389c90469 0x398c2ce83e8982f) (w 0x408b8fa51952 0xfa662b87ae822f 0x167662e86711789 0x33e2019c0331591))) (q (q (w 0x13ec4bd47af8dba 0x7c7aa497b88fe 0x3b633f80ed18ba 0xb3407480d922d5) (w 0x309632f8d549593 0x30e262ec6631ea9 0x454a644c123090a 0xe046624ce58b8a)) (q (w 0xccc0f38dec99f3 0x35562f182f305ea 0x482a61fc21b187d 0x145428783fb193e) (w 0x20ac1e84d73a14a 0x363e073815487a3 0x369613584270bed 0x24a42f5905720f5)))))) (q (q (q (q (q (w 0x5b47b94db59282 0x1374264854d17d2 0x145c410899f1422 0x132684f880082db) (w 0x36de22c81b50aa5 0x267c2a488910c75 0x18ee40f88071042 0x331a3a9c7531929)) (q (w 0x1e1467b48918392 0x1e16203874713ba 0x32562f18d61193d 0x357a67bc5172115) (w 0x12726ecc337058e 0x111c55d4de987aa 0x2d1e3318b469577 0x1d1a156c4f50559))) (q (q (w 0x195473b4deda446 0x13a46a789450fb2 0x147c7024dfb836e 0x8241834e55836e) (w 0x39561ba8e548413 0x20de23e88371a81 0x3ec2730d25720f5 0x223a732c10b0a56)) (q (w 0x3ff4006812d07de 0x174c10d82b7240e 0x39de33289d8911f 0x390a74bc0550df1) (w 0x2af43f14e4389e2 0x16d436947e38492 0x941364ecb897e 0x9d486286ac9db3)))) (q (q (q (w 0x35c44de85ed04e2 0x345471189dd06e2 0x154a3fcc76f0ff2 0x1df43fc49f993f2) (w 0x286c40c89411046 0x12ca3fcc68b102e 0x47b439a4e238216 0x152420586ac9e43)) (q (w 0x3e74790440b89da 0x14640d8892f0216 0x3d2c73b83109e43 0x1ac44e48f769eaf) (w 0xe2c88b86970d4a 0x1bf61b586fc9ecb 0x49ba4dac5171369 0x9420b826d0756))) (q (q (w 0x17c40fa88991746 0x1b7421d4025856e 0x2e8e91886869133 0x3dbe15b85d30f5d) (w 0x32ae76081091955 0x8d411e80430445 0x156e281855a9ee7 0x285e1b681b3142d)) (q (w 0x2b3a7bbc4012525 0x112402540bb8176 0xb4406c8e8c8097 0x3e968ff823c8893) (w 0x3f542a8824f2191 0x200c66c8a1d1986 0x1df44b2899f1ef6 0x26f441188171042))))) (q (q (q (q (w 0x2f4a401c375036e 0x2f244494a1d8a6e 0x33661bb909297a7 0x262a7bdc0cd1d59) (w 0x1bec4494fa98a62 0x3f8e8f186889f63 0x2b627b3cf671125 0x1df4655440f881e)) (q (w 0x100a56cc6871046 0x48dc2014cab88be 0x172c61550398906 0x1a8c36750458ad6) (w 0x13c4274887ea0ff 0x429633181fea13f 0x5c089811901a5 0xb043ac8ab11abe))) (q (q (w 0x26b449940d386da 0xca61948248a18f 0x357a864c1c91d99 0x724729851712ba) (w 0x27746038d249ca7 0x436648c86bb086e 0x32873c37d1b55 0x14046f4511da28a)) (q (w 0x45160939144a25f 0x167240ec81d1125 0x3c222cec67f028e 0x3df44685147859a) (w 0x3a340a28914a297 0x3cc416683b1076e 0x3cc694588a4828b 0x12428a9c5391eed)))) (q (q (q (w 0x1a643d9516f89d2 0x24ec92789328f67 0xf34390871f13f6 0x47441be837708ea) (w 0x42465c8b3b165e 0x13a406382c10362 0xe2c42488d49267 0x2cee6de88d4965f)) (q (w 0x3a4a142c2850445 0x145c4cb4d3f9a7e 0x9ec01d8acea2e7 0x33c70283470672) (w 0x35147978dbf017a 0x145c8b98b450d32 0x2b4201dc4e908e2 0x79c8104acf8bf2))) (q (q (w 0x327423a879c968b 0x3a5674a8686993b 0x40860eb85030ab9 0x465e74987671235) (w 0x37ca6bdc4111af5 0x104400d857f005e 0x2c0424b800d08ea 0x35c07189cb22de)) (q (w 0x20644ca84e90162 0x9dc3a240d78d0e 0x1d16160895f060a 0x272e07f838112bd) (w 0x291a6f9c5391df9 0x291e7bd834909ea 0x413a77ecdef0019 0x11cc00a8407021a)))))))) (q (q (q (q (q (q (q (w 0x4f42a9814308ea 0x3045958e511666 0x208c39381bd09d6 0x20844cf8819132a) (w 0x391c57644078d0e 0x2af41984b2b8cfe 0x5fc599c2491246 0xd24278923282ff)) (q (w 0x14644cb4e4792d6 0xdc7908790a09f 0x24bc2a88fd50856 0x205c49c85191c42) (w 0x47b40a08821133e 0x1e460d888230e4e 0x353c691851d1931 0x1c9c0d880c709d2))) (q (q (w 0x20644a089951046 0x2a1a497c821133e 0x2cd2140c5c10502 0x27bc7234a878a32) (w 0x14d487749ef8d0e 0xc541f48a96966b 0x41ea1f4d105122a 0x108c2fb4c15982a)) (q (w 0x391e1a48c148847 0x37e66fc8e6d0805 0x2a7a877cbfb1125 0x2c4714a9f818e) (w 0x2c43f519b91de 0x10418a51a59102 0x17cc8cf51af8086 0xe1488283891aa6)))) (q (q (q (w 0x2c46e438587fa 0x3384449519f91d2 0x34b4882822499c3 0x224c112c2cd0cfe) (w 0xadc93784e71f92 0x7740eb886510fa 0x15028e8c4630dce 0x47442a0c55f1bc6)) (q (w 0xffc1fe88c90dce 0x15022afc50108c6 0x118c1ff83fd0dce 0x86c74845418a02) (w 0xadc2e982ed187e 0x15040ee81df05db 0x23522a0c8d10abe 0x139c8ac8e7713e6))) (q (q (w 0x157e7a58fc90692 0x34b437d91050871 0x157c44982cd0cfe 0x37e446a455f9e96) (w 0xd2471c9159061a 0xadc2af82251126 0xbb4432810b0dce 0x7740eb81df10fa)) (q (w 0x4412112c8c90346 0x86c1e1926504c6 0xbb615b85d31ff6 0x1b9c83e8f5b10f9) (w 0x1a1c411872711a2 0x306444988c910ca 0x23443738541044a 0x20c07f91b08abf))))) (q (q (q (q (w 0x13dc3968afd1096 0x24644b4884309b2 0xe2c12588d50a56 0x3e3c43e8363220a) (w 0x28bc3738be30666 0x23242a082250abe 0x3b42041c8d10dce 0x199426b8163048a)) (q (w 0x3fe40068e3d0cbe 0x368420190350a5e 0x391a0b1c47d2072 0x192c44985c10bc2) (w 0x235415b8c7b0c9a 0x471c00683f5088e 0x117c2998b9b1ff2 0x77423e903902c6))) (q (q (w 0x1b9c2b181d710fa 0x18946178e4682c7 0xef444b8c571126 0xadc1fe838509ce) (w 0x174c10d91dc844b 0x235415b822524aa 0x14040d085590a6a 0x58c1fe83ff08c6)) (q (w 0x7740eb81df10fa 0x1b9c041847d0ac6 0x13d427e408391a2 0x6867c788d082c7) (w 0x233467e816311a9 0x224a0b1d22d112e 0xadc0b182258ce6 0x234437381a110fa)))) (q (q (q (w 0x36e20b1c083118e 0x121490384630b5e 0x3420182b304d2 0x20240a98ac707d2) (w 0x4a47a98bd517c6 0x23240b181dd1f1e 0x1b9c04188c70016 0xd54112408391a2)) (q (w 0x68628f8ca682c7 0x68c1b1838b11aa 0x21f427583c5077a 0x58e43e82b302c6) (w 0x10e444b822510f9 0x396a112c163220a 0x3fc09488c908e2 0xebc6d942b389d6))) (q (q (w 0xe1682485d3187e 0x34620b1cd2702c6 0xc441b1802509ce 0xfa67a58a970916) (w 0x453c273834912a1 0x199416689d91126 0x42541f444fd90fa 0x13ac7a584fd0622)) (q (w 0x1b7446a816310fa 0x58e43e82b3044a 0x390451f90130019 0x232400085c1075e) (w 0x942734225839e 0xd8c28f8bf90b82 0x3d2c5d38a970776 0x2a8c36e88d5056e)))))) (q (q (q (q (q (w 0x64c24c4025839e 0x443c2a6840b0c56 0x259434c851f17f2 0x964410899f102e) (w 0x1a0c40c89410f6e 0x5860b082b389d2 0x122c11281290049 0x232c0b181cf1546)) (q (w 0x1b740b088d4804b 0x58c0e78aa302c3 0x36cc61f42259196 0x8942e083af2092) (w 0x58c0e78aa3004a 0x20c46588d12296 0x23441c282ec804b 0x896424887c82c7))) (q (q (w 0x170439542ed839e 0xe2c68186210a1a 0x73c43e82ed11aa 0x2f9a1c2c1d91096) (w 0xb346fa86fb0752 0xea41c288928753 0x20c46588d102c6 0x232a0b1c025118e)) (q (w 0xe160e7887d165e 0x139c72d80ff1ead 0x14643b58dc70ca6 0x3c021d4c4f11192) (w 0x11f40948ddb1d46 0xe1417688d50752 0x73c43e81a31196 0x11e023889285db)))) (q (q (q (w 0x231a176c8c705da 0x11e439a4385808e 0x23245a684b3095e 0x3fc51f8129001e) (w 0xea47a58ba68753 0x13c426e893910fa 0x1a0c5f4881709da 0x280a1d4c33311aa)) (q (w 0x39c1a88955147e 0x19ec26c84f110fa 0x24642cc920486a3 0x20a449c89651ec2) (w 0x139c1a886b11a8a 0x232428b83a90b82 0xeec4fa83331bb6 0x235434c82b7119e))) (q (q (w 0x42a44ee43519bc6 0x499418690888753 0x1a0c2e084e703ea 0x1af443e883d1422) (w 0xd8c882851f1b96 0x378c46a869906a2 0x231c0b182ed070a 0x20c46588d1004a)) (q (w 0x58e69b8892804b 0x235428f83631d6d 0x267c74542ed8716 0xe1634383519042) (w 0x10e21d7c67b1a0d 0x127a1f4c8cb05da 0x1ce40c0905f2326 0x231c26c82ed022a))))) (q (q (q (q (w 0x232c278887d09d2 0x45604188d107d2 0xb942f682c32135 0x6c46844181a0f6) (w 0x1a640c0833913ba 0x20644a088230e16 0x20844cf881712ca 0x18244d141818d0e)) (q (w 0x95c17543e98a36 0x146e1a3907b09fb 0x1f6c37c83e90f2d 0xb9417582c503d6) (w 0x212c02b91d8858b 0x74c0a1813d1a12 0xbb459845418346 0x2594410899f0a82))) (q (q (w 0x13c443e8699102e 0x1c9c15b84ed09ba 0x1b7446a86871046 0x232c0128865022a) (w 0x34922a0c8d10106 0x205c4b2818107d2 0x1c2c40c89410a36 0x1ae20c0c6871046)) (q (w 0x233c6828bbb0a8e 0xb0c0c082c521c6 0x41ec17282bf0cb2 0x13b4176851b0a82) (w 0x1c2c393869909ba 0x286c40c89411046 0x2354343881712ca 0x232c46881150dba)))) (q (q (q (w 0x60601288650106 0x1e3468285171249 0x2d42bb82df0f3a 0x438c68288ce858b) (w 0xb1417182bf0cb2 0x25544e7800c858b 0xb14466867b0bb2 0x13a446384d920f6)) (q (w 0x1c2c39384f110fa 0x286c40c89411046 0x1dbc3ff87970162 0x34241fd8701005e) (w 0x20844cf82ed0362 0x1a64343881712ca 0x137408a86dd11aa 0x234404188cb09da))) (q (q (w 0x21940c080b50186 0x15475d42c5804a 0xeec0e9884b020e 0xfec38082c50666) (w 0xbb415b81b11a12 0x13c443e84dd09da 0x267c40b89650d32 0x1b7446a86871042)) (q (w 0x20c46588d1022a 0x21940c080b50186 0x68c5a04115804a 0x60636e8de31eca) (w 0x267c0c08e8b11a9 0x1a1c40c88211282 0x23440128865022a 0x58208ac0831196))))))) (q (q (q (q (q (w 0x415404d843909ce 0x34dc46383571196 0xef204dc8cb05da 0x2f240f182bb112e) (w 0x147c92541618dba 0x235482a922d09ce 0x224c04d887d02c2 0x9443282ed022a)) (q (w 0x20c468914b1196 0xdec1c189dc804b 0x1edc205862a8137 0x5b44a08965133e) (w 0xcec40c88171042 0x1a645f486830696 0x7f44d7411589e2 0x5b600088d882c3))) (q (q (w 0x60672d81ab1b99 0x4a720fec2a90779 0xaa6676831f0822 0x24c215dc4ed2109) (w 0x121c20142c5866a 0xbb61eb840285bf 0x41fa1ebc6551b31 0x1a648e643e98a62)) (q (w 0x15064c78d98890f 0x111c31186c30d29 0x198482f87df0b72 0x1754349821b0baa) (w 0x157e55b84b28a8f 0x228a2bbc6d90ee5 0xfac26845478a8e 0xf1c53a44d18c32)))) (q (q (q (w 0x16be1a187488b33 0x2e521ebc3d705c9 0xccc6a346098cee 0x18ae66a911c8c4b) (w 0x32361c7011ae5 0x5546f7812100c2 0x39c0e686fb829e 0x24a44a08a828e57)) (q (w 0x5a40c247398bc6 0x232c5ee854682d3 0x1f6e0d78b2c8ee7 0x151a3ffcf4310f1) (w 0x2f6c2a349519ee2 0x25a6424888092ab 0x2e3a4d7d2511c79 0x1b8c45a44338866))) (q (q (w 0x1dcc840854712aa 0x27662a385d115c2 0x238a4facca110fd 0x224c3b9906112a2) (w 0x276446285d115be 0x151c4aa86e30daa 0x3c547fe8a4092a3 0x21d4647863f0436)) (q (w 0x1dcc2e888a312a2 0x151c4aa86d513b2 0x1b5637290b88a8f 0x3b923b9c2170c25) (w 0x143c8c449518cf2 0x27665cd8d4892ab 0x178c49489411609 0x28be33b8e089407))))) (q (q (q (q (w 0x290644980f31ab5 0x224c2d19281116d 0x37a253ac54712a2 0x43a541c40324a2) (w 0xe9c12687491ae6 0x1c944cf877505c6 0x1d943b4893b13f6 0xd0406180b50392)) (q (w 0x366479286b09547 0x250449c84b10e92 0x1c8438f824d0a2a 0x50458c8723125a) (w 0xc147ee8035007a 0x290c1b583651546 0xb040e481110682 0x151c53a80c3016a))) (q (q (w 0x432c38f436b8b2e 0xdac2a381111c96 0x2544449436b94ea 0x24b61b28dd88e47) (w 0x1c8a521c36d0a8d 0x1464562436b86d6 0x2e9c5d781d3109a 0x29d62d18a8710fe)) (q (w 0x68c0de91f7175d 0x2a8e13b8daa950f 0xc140a091ed1f22 0x24e45f290190956) (w 0x1f643e68ae90e4e 0x168c4688a8714ea 0x224c34791230582 0x1b647b186610cee)))) (q (q (w 0x2354088836b0aee 0xdae2a385d50b2e 0x1a9a255c6d92171 0x6dc06945778876) (w 0x17e487d40d38682 0x20a410389650b72 0x168e34c8a9d14a6 0x294e2ea8a61118d)) (q (w 0x436a1d4ca570751 0x232452985470956 0x29d65ee88ea8957 0x1a545ee86d71e0d) (w 0x47a543c5d50a8e 0x1e9c3bb883b21ea 0xd0423882c11d66 0x8fc36f0d32))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(2,25389360799403214108672004),(5,123703179010133),(18,106115153993840),(21,120960574595205),(24,28412966787176825094217735),(25,1697904891965546503),(29,4685909891720541544480),(35,1008923427472613428),(36,13825794191),(37,15436669071),(60,1013422626637553797),(63,708130114515592900495888490500),(64,1711434936194211900),(65,1013416031312355440),(68,7637744768020833730696),(69,62871743399174749788635270),(72,7674683292164526555272),(76,3468280650071422443539),(77,4685878361574743728172),(79,127008962437301),(81,8523427206779434082451),(82,954868684588482621),(84,9408875427566655824078),(85,1040432131183157383),(86,100067639189659),(87,7748474768760792842387),(93,210467337800197687965095346180),(104,1878051626175340580),(105,29319550471423356597141528),(106,13208337187768711176199),(107,388759419245884388736634380341),(118,959366236701008005),(119,57180443811892),(123,810733705035423879),(125,1697926882198462509),(128,218254736023556),(130,314473343563590142557753122836),(135,3568500366626807825299474953578387378423349252),(138,2576165632588919607584682720788509),(139,93696215524059500811575315),(141,4169401057656674197557),(143,2576118589960769260385115256053813),(162,9187347844052901175449),(171,7748727289405614060789395989651518),(175,63140905945606634144033648414097358894),(176,846776247359053957),(177,959372835784204340),(180,547226323740569426758552666252),(182,8265096174670315257943),(184,38387564191836529467064349),(185,136904298405940),(186,11806335077677747380245),(188,1860040527677186103),(191,5172492350612421461391375919718549),(192,29319919527919613382991894),(195,105565801275548),(198,136905372475573),(200,124826092151012864009969687),(204,106389936706580898820784191),(206,1720444884764966935),(207,105565935550637),(208,572010485164523552),(226,96718751551107551914565649),(254,9445818439365111021743),(255,9002875899716178198676),(257,105563585749045),(260,11437260579116543033351),(264,1080995317645107374),(271,208913585365052),(272,38386863053417298511790102),(274,85770430586933),(277,6980034645),(287,93090977751907603291717638),(288,220455974060076),(296,14020966714974589665325),(302,6715299459798464634904),(307,21103969166862767283573406774688161813),(318,77078282337941882249027756),(319,12819341489),(320,72543961761470707582050409),(322,1035932929870848134),(323,815237854485684357),(326,16040190086),(327,85771571437601),(329,277325772619590373231521382449),(334,15089724909611687182352),(339,9445602261083425579153),(340,7221340040619295027379512805720073),(342,4685855836428371886109),(345,4686017987458252841021),(349,38387490413872933992087596),(350,9372026958920956649616),(354,11363577191111498047513),(356,11437994683450540875801),(357,1842018978516606982),(364,71333560125763489279221905),(366,17181909092),(367,73752813852667382349578387),(372,3394583748519789887508),(374,1031444175261311109),(375,103366241058964),(380,99517413433477),(383,572023677492101145),(389,8191322751510859112615),(398,1396149423549374486),(399,13134550211474074664996),(400,123709890871453),(401,130870721258093759498174490),(403,107598382910851810972803117),(404,138001394286764),(406,8560329705974398378119),(407,9002880402216092672153),(422,19345063877848428137775132),(424,1697926885017354265),(430,594282855829226881257624019092),(437,9187518949497022111769),(444,38385719337267581029810204),(450,572023679639846937),(459,1144019321397625006),(461,13245334264205454123073),(462,53175367061162214819954161126564052998),(466,122113314206227216940310560),(468,7707617740913359700087078841131054),(471,8449599695888791928980),(485,1085495068914647213),(488,940932357349792305212144787460),(491,114859316544163674591764500),(500,1153061707440677054),(502,999917328669024391),(506,5172583969359073115189290684530822),(507,869295345343234214),(509,224306412503116),(515,4464548961734501834777),(516,13909394532861330915405),(517,14021110830164813267021),(519,208915397189701),(521,703177750449056501326776868884),(528,81917106159640),(529,130307430523052),(535,210015244394575),(537,33854018585800178959499308),(538,68629144009654251201440942259461283910),(540,1153054008711561404),(541,1153061705292685465),(543,1153045214430617760),(548,1121499673456222355),(550,69827109290044),(555,1585320400316006417),(558,831929559901757939104627564577),(560,123709689569425),(562,1540284404713824311),(573,14757823148216879308818),(577,123709756727431),(579,572016530666463257),(580,1130529965207118029),(582,1032512118910536427422817361941),(585,126451958227045),(586,7707583075871918369900481097465876),(588,1878052727767605274),(590,120960574849172),(592,9408965510005369061569),(593,1022438075987951764),(594,1130537661654278292),(596,108202919607636519708975187),(597,136904701558977),(600,1540298698364862486),(608,9150598488138068787264),(609,67078330220604),(610,93394205583216460339593269),(612,1652882090032988199),(614,572023680512360503),(615,1711429986982141981),(616,1153061707843297487),(621,111225344855152483302383633),(627,126459139006569),(631,12987016787980898795549),(636,1711437684973281372),(638,11363685274753373151252),(639,9002997513400737833108),(653,14020912674527034843156),(670,123160269340877),(671,1144037465621504206),(672,1391679362315067445),(675,16711999542),(677,59490092477078132327647508554412843040),(679,12986944727638283509792),(685,8302034749398522765457),(687,29319919527919614054105110),(689,9445818456958974992544),(690,73753035317191154599231637),(692,213861857525859),(698,3763563672035219521540),(699,77380661249683093195235378),(700,100617327526020),(704,9445881489758954430617),(706,9371981873439679619127),(707,107598382910851808959635501),(709,71335183677961896652873934),(711,1062977070777794724),(714,1747451633954234372),(716,9002970490149544894533),(718,7859128211055597133957),(721,4706091024654332079630940163727410),(727,1842007985816551470),(728,9187550532977523703905),(729,5071206587893929989214439466221718),(742,140754200355045),(747,136905372770529),(767,108203030288100962167349295),(772,136904298897601),(773,945896811412547764048678862926),(774,60819442221795472521859221434713882694),(776,1008885487811174433),(777,8892375605650314879142),(784,9408924972660920164535),(785,1144046262788145343),(786,851250155071701024),(789,8523364151434700537988),(791,13909417044809133572149),(795,13245271212161739063376),(797,62645041934840539475104434952243642416),(798,13577312602188096577573),(814,1927607717301207090),(825,5704687645),(826,9408924968811555397777),(838,5192928283219350957119112755003566),(839,140204444623079),(848,4685968444562810036279),(851,116558701961266),(852,9371648620262064889941),(857,968374535937269908),(865,871543943390372007863797202948),(874,136904701649089),(889,213856219611140),(890,1396185707164516377),(891,216055242866692),(892,218254266122244),(893,824246703007891601),(894,14351859657960319279148),(895,222652312633348),(896,224851335888900),(897,27203708975702417130758148),(898,1878051626175340564),(899,414377898989232148),(900,187473981046844),(901,3547445),(902,4685909891720541683777),(904,3252489),(905,210015244378183),(906,4685864854623413837844),(907,2400525),(908,56826403581734853130793640006887981060),(909,9003002017000365400221),(910,8855247886883912065045),(913,16711999540),(914,3514649),(915,3547417),(916,3547421),(917,959367336481202321),(918,3547423),(920,3219749),(921,3252517),(922,31133160660864922755940356),(923,3186983),(924,15385093521413042044964),(925,3252519),(927,216057927548972),(928,19042574141505591390339090),(929,217707194990636),(930,6287802010311564384735479185162244),(931,222105241501740),(932,224854020571180),(935,119687788505281716136804385),(936,886463599641382996314285588558),(937,3320792278522472734724),(938,216060075294796),(940,2398355981899552555040),(941,382851051860410397),(942,1085491218207965344),(944,125350030385157),(945,73751559406503730701631636),(947,3137847),(949,549492487161815069),(950,7707630120313309832035357472423999),(951,222657145061452),(952,126034686127415642915774500),(953,1085495069049110703),(956,1396151622304055321),(958,3547457),(959,2576145825246207169560265739567169),(960,127005875413142),(961,3252549),(962,7707583068919746253291336390508548),(964,3252551),(965,4259929638372566421661998378183848577152434252),(966,14647120165776485146642),(967,3318087),(968,13909281928571290566674),(969,218259904036963),(970,126035018123768025208995866),(971,217709342736460),(972,3318097),(973,572004986935320601),(974,1878068121400131634),(975,1896082519909613618),(976,9408911456361728368806),(978,1040435979809554582),(980,9003038045795303719044),(981,5192853989888785048118366835195926),(982,1697907642758365244),(983,77077913376038258994585776),(984,1535786852735688733),(985,572016532612694076),(987,208915732987996),(988,572023676820955181),(989,11437553318590417379366),(990,14130714927699797540944),(991,3514711),(993,4464580488029660192788),(994,4464580475937112850464),(995,1148550409084174508),(996,8227797349361487675424),(997,4686017987456105054240),(1001,279807093712985204193264795680),(1002,1585336894333091872),(1003,4464621008333423632416),(1005,38386863053417298377515028),(1006,1396163717603188786),(1007,1044962122311188663),(1009,77078024029469556937703596),(1010,3449189),(1011,4169428086949341995044),(1012,15200626082875104337956),(1013,1121514519011033236),(1014,1148541614467727495),(1016,3449191),(1017,15384967400829514850329),(1020,20106845323645122970578014174225899552),(1022,1032472219045714252643984113670),(1023,55011880726109111991148598),(1025,13909417055256641781825),(1027,3481969),(1028,87971199107205),(1029,33853944789819433645621292),(1030,4685909891718998056985),(1031,69824827285557),(1032,4685981958111746293808),(1033,77380144857964065217847501),(1034,1153027619761135769),(1037,207266130002012),(1038,9408969986661927780404),(1042,1044962120432017587),(1043,4464580473187998277652),(1045,1711434936194211932),(1046,125906229297299),(1051,9003038050745522495620),(1052,36573991008492344945680437),(1058,5940423595620087275545),(1060,69825498357789),(1071,15385327710792890245221),(1083,4685855845774891655188),(1095,1085494518219284663),(1096,12986944723789992697881),(1098,73752334255307820823715892),(1099,106115557154997),(1100,1148550409083920537),(1101,1148541612991094944),(1102,9150404785519161172053),(1103,15975452360722967076886),(1159,1441187618913443869),(1160,56826586148181901351099326660969087020),(1161,1589788262325731348),(1162,104465887043734),(1163,103366241001605),(1164,210015244501054),(1165,210015244501047),(1166,1540282755446382614),(1167,6383316631413488566420),(1168,229254953082957),(1169,140200686117036),(1170,945896811412502722554310058062),(1171,9408852908468268966041),(1172,3416421),(1173,34156213174254881670037540),(1174,292766415063351318),(1175,13909390020463932383257),(1176,11363577188362718978073),(1177,31133566534275487368650777),(1178,860288146155643045),(1179,1153061706769506511),(1180,3383639),(1181,3383607),(1182,382841706145816601),(1183,210015244525623),(1184,3416445),(1185,3121505),(1186,4501491996077509541920),(1187,4501460470880117825568),(1188,762601289559132622183368638470),(1189,1071984270166614182),(1190,10330568524683647590420),(1191,124826276857169123924820030),(1192,16711999669),(1193,66498963579883003948712076),(1194,1540284404982276118),(1195,945879886451019090203496603670),(1196,14094708658023879335961),(1197,8523538487),(1198,1540282755446104086),(1199,1396149973036736534),(1200,1396163717401862197),(1201,1531277205459083284),(1202,3383679),(1203,3137917),(1204,7895909094915056517173),(1205,1387137825643929625),(1206,69824827531319),(1207,819708464334544961),(1208,36876406957862187805933648),(1209,968358042658816132),(1210,13208364209916567396422),(1211,25703686248),(1212,572023678968537113),(1213,1013430326977274009),(1214,3468402264857574031380),(1215,26297272838396777641328665),(1216,314473344117069035308554108988),(1217,9445818456958840709280),(1218,38387896273767753061204000),(1219,4685981954812272091156),(1220,140754200363221),(1221,9408852909568585900185),(1222,140204444549345),(1223,3121461),(1224,108211478896886720404004943),(1225,3210026235790281318420),(1226,3416405),(1227,3579091736499086163988),(1228,3121273),(1229,2891897),(1230,4464580475937247166496),(1231,3514721),(1232,314470924531246688846741938196),(1233,210015244632158),(1234,3449173),(1235,115465033918161135642271766),(1236,9408699765738161021076),(1237,3407993),(1238,2531449),(1239,9002970490153437732997),(1240,17181909044),(1241,210015244632126),(1242,4686017983609290891319),(1243,1720444882952658999),(1244,3137857),(1245,2629753),(1246,544971293200875552),(1247,38386973832963681350451225),(1248,1062976521022120100),(1249,19647332212727234408218646),(1250,1098977826558943380),(1251,14093884491596093440062),(1252,12953534641),(1253,1396198906136027189),(1254,314473646274561299195126587417),(1255,1098999269652930707),(1256,1441256895997812768),(1257,117108257234996),(1258,84122639433780),(1259,314473646385435442613838397520),(1260,604184562939365055085472792724),(1261,9150274193224595308596),(1262,3320765255823988736044),(1263,17181868152),(1264,118209782366343),(1265,16712114228),(1266,16442654772),(1267,1098981675319402643),(1268,117110606307475),(1269,12987016787981905371153),(1270,9187523502031695700121),(1271,544988884782784537),(1272,1121517267924459668),(1273,1148524020133937302),(1274,7822234720708013490204),(1275,1098981675453816980),(1276,63145470000274934339295371903032066080),(1277,3416373),(1278,3813849396531600745681108077505292219220901892),(1279,8855464059666629992472),(1280,9371954913972577329302),(1281,15385093521413042307140),(1282,140200551833772),(1283,19647258416744840498020384),(1284,3514709),(1285,544971293200916497),(1286,1085495066498465928),(1287,725165861937872960),(1288,3449209),(1289,7932955736241568268423),(1290,21542936680),(1291,4464621029774571528209),(1292,9003096603039176081581),(1293,3383655),(1294,9445881516150522241184),(1295,116010759012502),(1296,1531270607113969684),(1297,1144019321397624999),(1298,4685981958111746310192),(1299,1144045712428294318),(1300,72846562326919316090921136),(1301,572023679639543833),(1302,1044941228570157192),(1303,1121517267924459716),(1304,886471457437845057820200394784),(1305,968358042658717828),(1306,118207768879236),(1307,6288309625574591244827885333299220),(1308,869294244422164616),(1309,85837312131222542831747084),(1310,824242854582861956),(1311,100615582834820),(1312,959372834509135924),(1313,136904700338239),(1314,207266129870908),(1315,549485887474802717),(1316,1711437683899146269),(1317,208922041884794),(1318,8449631224934608576665),(1319,210015244443713),(1320,3121463),(1321,16711999572),(1322,1873550777474801729),(1323,1711434936193818669),(1324,86321931657350),(1325,38385793119740276106379296),(1326,572007734573498400),(1327,720662262310830213),(1328,16712007893),(1329,87971199090833),(1330,38387564223371075929227312),(1331,33854018585810625662386222),(1332,3449175),(1333,1720444884026376243),(1334,1724930340168548422),(1335,38387896201690914952200230),(1336,3320765255821304053764),(1337,69827109330999),(1338,9187519003930699628630),(1339,572008835897081916),(1340,4501442454832206544928),(1341,4501442453731889610784),(1342,9408924967160811864245),(1343,1387141674270367780),(1344,3689754181594427990020),(1345,8043739796118229385349),(1346,1121496924677243028),(1347,9187519003923854319701),(1348,1031442526463230085),(1349,1396149973036736550),(1350,1121499673590669476),(1351,42539210835689464898702162003615252512),(1352,1724931989905834064),(1353,38386973855493776128573462),(1354,127008962683013),(1355,869295345074798742),(1356,12544222866021097578525),(1357,140754200363189),(1358,208915732856892),(1359,13909259409475521249305),(1360,3984933619668022165536),(1361,3763419539254957645828),(1362,1121523314164293758),(1363,106390158035981836829073433),(1364,17181909221),(1365,1080989267109191734),(1366,29318849472630556088049689),(1367,32945590051500394952376348),(1368,19647332235247982129446932),(1369,1697924136976261173),(1370,9445818464106941382829),(1372,1715922041267961924),(1373,633898146455062667435502567623),(1374,140204578291884),(1375,4501491978483175751712),(1376,1711434936193916973),(1377,945901049773382146248086618167),(1379,123709756727446),(1380,896316943308628117),(1381,4949482416688577839806934749454356),(1382,14021056770475804819476),(1383,77380144830940264873164911),(1384,77380144857964065150337196),(1385,16107995245),(1386,9003029041897000100018),(1387,414377899324776473),(1388,544971293200932889),(1389,15503515702),(1390,4686017987456105152544),(1391,16712007861),(1392,16712007732),(1393,2040037),(1394,1531305793096949828),(1395,1098981675453816996),(1396,3547447),(1397,127006076666023),(1398,1098996520874180756),(1399,762659319474357768217977626628),(1400,46732801359901),(1401,208923115077724),(1402,1031424932129906845),(1403,314470924531251189147431657478),(1404,106115355779217),(1405,141304358969408),(1407,4501491993328126410772),(1408,544994934714441748),(1409,486439342995562516),(1411,34155954870289456265691158),(1412,103915996954781),(1413,38386973832974677137874969),(1414,508957339790188576),(1415,208913383972924),(1416,4464580486932228972564),(1417,1878054376632254524),(1418,1842001386330562566),(1419,1261038134381191188),(1421,85772108210197),(1422,572023677492043805),(1423,1098977826827509908),(1424,11363577184513824161817),(1425,1261055728781828116),(1426,1396198901975277621),(1427,79172421296209),(1428,1878051627853185044),(1429,7933059321781978038406),(1433,77076142290419659933319322),(1434,77380661380305078736838828),(1435,9003056068993060732965),(1436,9445818464106941358256),(1437,136905573802110),(1438,227806659927586938473215590408),(1439,1396146124410372121),(1441,1153045214564819104),(1442,1387199404939075637),(1443,1103508367442895054),(1444,1396146124611698710),(1445,1098995421160382485),(1446,139652338819167),(1447,123705326993553),(1448,959382182505652377),(1449,4685887361626099081248),(1450,229256362557532),(1451,13208364209916567248966),(1452,84629271732816998652125189),(1453,2398355982999265525792),(1454,118211593625623),(1455,1585320400987488321),(1456,229253879078941),(1457,29319919505397767626555414),(1458,1031445275242299525),(1459,9224471039422963835027),(1460,1711427238203236381),(1461,1387176309222187028),(1462,1540298698834763846),(1463,29319587441460051418726420),(1464,1396151622304178214),(1465,84122572750881),(1466,124825649627337670323806215),(1467,453124442237842974866498371671),(1468,9445602264933125587089),(1469,6715317487940734992405),(1470,1531271707766267929),(1471,9445881489759759761553),(1472,14093884496544566927454),(1473,1531270608053313556),(1474,66524816007197),(1475,13245334269153927553118),(1476,17181909205),(1477,136905574195425),(1478,1121530463808970977),(1479,33854018585804027250196524),(1480,7822243731756700311687),(1481,77077544414117043620905126),(1482,136905574064321),(1483,136904298733749),(1484,3121509),(1485,1040455223410835663),(1486,123709756727494),(1487,118210789040275),(1488,968374535333134468),(1489,544988887534706720),(1490,9408965501208202059959),(1491,106115557081245),(1492,9003042556540749717573),(1493,4685855845774556110868),(1494,933433086857085603257308643353),(1495,1153061705292939424),(1496,109413689344135),(1497,14020340728922922254373),(1498,5192853998655932773559741399441569),(1499,9002857885317668724870),(1500,1144046262788087982),(1501,38387490413869084560539692),(1502,4169455102501000265774),(1503,9224412494277075681458),(1504,91819959591047),(1505,4685981958111746293798),(1506,9002826357370088792197),(1507,210015244443703),(1509,9445602261084499345565),(1510,1878068120661958733),(1511,1076464776828543126),(1512,93702598165046504173256710),(1513,1148550409083945012),(1514,9445818456958974943392),(1515,9445746396066401747101),(1516,16711999717),(1519,6678387953955746127964),(1520,100617259835415),(1524,572023680109609020),(1525,19647332235249081842401300),(1526,4464580491881843572791),(1527,4686017987457447329821),(1528,4464580491881843671062),(1529,1008853050137681945),(1530,886458763716739102561779728391),(1531,1148524020133937318),(1532,572023680109625406),(1533,103366240837765),(1534,8855473099851636269140),(1535,1035945576267300947),(1536,1044962122310688903),(1537,572004987136565301),(1538,1044961021927006341),(1539,14093884496544566591535),(1540,124807187701924),(1541,124806717800596),(1542,968391031027835033),(1543,9445881521095975510191),(1544,13909236889828251287559),(1545,572007736049893431),(1546,572023680378142780),(1547,1044961020584829094),(1549,210015244501039),(1550,9445818439364506919072),(1551,1144019871287713966),(1552,572004987136647197),(1553,1711434934314827805),(1554,138000857333908),(1555,1711427237733433373),(1556,1031423832416747653),(1557,8892375604550803300525),(1558,100617462079638),(1560,13208364209916567396390),(1561,1148541613930717359),(1562,14020011931512890425365),(1563,1387144423049437204),(1564,1148541614467727510),(1565,27918278760),(1566,117659959222405),(1567,1044962120096473224),(1568,9150233644883486449689),(1569,1148518522441531542),(1570,13208413748962578186278),(1571,1148524020133961878),(1572,1148550411634352305),(1573,4685864854623078293529),(1574,436899747228958745),(1575,954848893111279751),(1576,104465887043719),(1577,1153045214429700129),(1578,75264044945690459179786372),(1579,103915929854108),(1580,1153061708312854707),(1581,1085494519158989007),(1582,116010624778388),(1583,279804977649934889141087371296),(1584,572023677492002848),(1585,819740898450972726),(1586,9445881516150320775340),(1587,1035913683047817277),(1588,10469515325),(1589,4169455102501000355844),(1590,210015244443710),(1591,9445881516151260635312),(1592,87971199107207),(1593,139650191073343),(1594,1396163717603188789),(1595,93700606277005852296093749),(1596,4464580475937112907805),(1597,117110270763141),(1598,1098978926540259461),(1599,8855464076159304409142),(1600,125352446664809),(1601,8855464061865653248028),(1602,100616522317956),(1603,1148550411231920335),(1604,1148541614467260563),(1605,12214345791),(1606,1148550411634270344),(1607,1121527164670107745),(1608,6493974569610130817105),(1609,1098981675319574661),(1610,15054254594134580666449),(1611,15385071003414905454628),(1612,6896712539471997906047565113270292),(1613,15384967400829514850324),(1614,38093843204517340408020783446986799297487815516164),(1615,1837530776884428881),(1616,99516339626118),(1617,1585320401323122720),(1618,720662262310944917),(1619,4685909895569302077472),(1620,1396163717401862163),(1621,1085491219885859020),(1622,129661980063560699528552469),(1623,12544200348019940556805),(1624,1585320401255964704),(1625,1261054627055607827),(1626,140202699579596),(1627,7121222419309793493125),(1628,27808430076882417256439828),(1629,990909030104211589),(1630,13208440776058035019846),(1631,8855464081656862548032),(1632,12987016787981905797152),(1633,210015244501051),(1634,1396149973036711961),(1635,1585320400853270560),(1636,1711437684973281340),(1637,114856365533520330727522364),(1638,15302434957),(1639,564567156693471044646867304605),(1640,208913383825467),(1641,208913383776285),(1642,118209782145156),(1643,1720444884831576111),(1644,421967250070337419940936769761190739091460),(1645,4132476041012858945552),(1646,25390246427770735405735942),(1647,93997672215712058747043860),(1648,9408924967160811806772),(1649,13208337187766832357414),(1650,544994935452770372),(1651,1099010815599329453),(1652,13208337187768912715823),(1653,3088741),(1655,841829755485587614731245502468),(1656,886471457437845056170932953120),(1657,544953148775759880),(1658,4464580457792821968904),(1659,4685909891719199383577),(1660,1396185707164614681),(1661,13134568226422474448964),(1663,13134550210374026240036),(1664,4464580457792821952520),(1666,7261795921103104352266216754323463),(1667,9003002018100078477460),(1668,115465402853049207104331808),(1669,14021128834667986165805),(1670,1441221704109482016),(1671,990910129817165981),(1672,15385071003414905258044),(1673,108312969494662),(1674,175926223003680),(1675,631424987049895369756034728126),(1676,572023680109649982),(1677,118207567093831),(1678,175926222905361),(1679,14093884496541143916583),(1680,73752740119739232385466516),(1681,114860497194348781022847008),(1682,33853944789827131569438764),(1683,1040437629076996246),(1684,13134590744420476813348),(1685,11806488200064138600480),(1686,1098984424098644141),(1687,208919893893212),(1688,1148548762098712766),(1689,14094852834786821201945),(1690,1148550411030372524),(1692,1585336894332993561),(1693,279805884676489628720654983221),(1694,4501473983878291660877),(1695,572010482681421849),(1696,9003038045797384093828),(1697,125358621237395),(1698,4685909894469454888992),(1699,572010485164507168),(1700,9002993009801110864020),(1701,59485184133954048623355364925325557804),(1702,9408965495159814340742),(1703,1585320401457291296),(1704,1585320401457127453),(1705,132504104681649),(1706,604169449632310621235699294300),(1707,9445602263833278390417),(1708,117110136283270),(1710,11437445232199360462895),(1711,19647332235249081641074710),(1712,208914457829467),(1713,77380661420845722727334094),(1714,1040453574142902404),(1715,9408924972660719100111),(1716,959366238379032733),(1717,140204444647665),(1718,544988887534764064),(1719,9445818463007228428464),(1720,886461786031288140784654999584),(1722,1396151622304153625),(1723,130307430326404),(1724,1013427027301343385),(1725,4132561619850535206916),(1726,1148550411634614491),(1727,3579060210201981804573),(1728,235303676510300),(1729,2619698896935045136423),(1730,13208337187768711651407),(1731,1585320400517718048),(1732,104465887019183),(1733,208923114831932),(1734,139653010940109),(1735,959354692097482888),(1736,7896071221203576725568),(1737,194071923400805),(1738,4464580493531580956704),(1739,9408961004756541432034),(1740,1711434935858372661),(1741,131407076188294),(1742,140204444491991),(1743,1013431426489106636),(1744,123709890928846),(1745,9003024534998502457540),(1746,15906668685),(1747,4501491996077509025817),(1748,436896998315532343),(1750,4685981958111746310204),(1751,140204444647649),(1752,1121513419298078868),(1753,84122438541446),(1754,15385156571807825543213),(1755,1585329197751697425),(1757,8855464099249048592480),(1758,140204444647617),(1759,29319919527919614859411478),(1760,14056855885013754445856),(1761,824256598612541575),(1762,999917328870596761),(1763,4464580493531580465181),(1764,4464580493531111112726),(1767,3579091735397427052573),(1768,544983388030165045),(1769,968382783818088601),(1770,17114800369),(1771,136905372786881),(1773,8486470664936548933766),(1774,8486470663288355209350),(1775,126458266828947),(1776,9445881489759759859872),(1778,968361891083649159),(1779,5571353610007513546817),(1781,4464580493531446640672),(1782,25691813696313194063241222),(1783,87971199090823),(1784,29319919527919613383016470),(1785,140202431144086),(1786,959370086871089305),(1787,9408852905719489896601),(1789,32644576221330385949614105),(1790,6491133728864293958900754025783321),(1791,140204444623077),(1792,118211795796118),(1793,299610809352780450746820124697),(1794,38387896215219308503482400),(1795,14093884491595489370191),(1796,1098999269787607236),(1797,9445881505702342967468),(1798,572023680378142812),(1799,792729752691744903),(1800,7121298999746992775313),(1801,314473646274736963223181254703),(1802,12618716914054838526007),(1803,9371490978331517165623),(1804,1031423832416821381),(1805,1040449725718257799),(1806,13134590746619634556964),(1807,29319919527921814218211350),(1808,436899197472735254),(1809,1540282755446259737),(1810,69827109437502),(1811,3431477246563149266988),(1812,12617964804669589348377),(1813,544986138151632964),(1814,77378373745324965554774164),(1815,4464404830053214715926),(1816,36573843110238797569335303),(1817,544969643463712790),(1818,118210788794515),(1819,1387141674270367764),(1821,8560329707621518287023),(1822,1098999269653364869),(1823,1121517267790217349),(1824,87971467567237),(1825,1585320400517308441),(1826,4464580470437675474964),(1827,4686017989657745596445),(1828,1261037034668236822),(1830,66498779337642041645703302),(1831,1441187618577842208),(1832,12544222866020157857817),(1833,2576106206327918440218564071989270),(1834,572024229395660865),(1835,1585329197751713809),(1836,136905372795105),(1837,3579082729299630071830),(1838,3579082729299630284829),(1839,3375225),(1840,114852638881355786889830432),(1841,544983389372465174),(1842,1540300898193563673),(1843,125906699329684),(1844,9445881521099398504670),(1845,9445881514501254799550),(1846,9445881516150522241214),(1847,11363577191111229612061),(1848,544953148775776276),(1849,1396220891536703513),(1850,3689610048812018343940),(1852,257522057164172478927826354196),(1853,118211594543254),(1854,76775645027646455489609894),(1855,1396149973036736537),(1856,720660063086346385),(1857,1098995421161300116),(1858,1148544913002610895),(1859,1148536116775346326),(1860,2398355982999265476630),(1861,1585336894333091865),(1862,1121499673456427156),(1863,702645110995329048),(1865,1396185707164639257),(1866,572023676820955161),(1867,14646827394412813819908),(1868,1031448024021835924),(1869,122060220809351),(1870,122608030015634),(1871,1441205211435032624),(1872,1013431426824708302),(1873,118211594215559),(1874,1720444884228038750),(1875,14093884491596093464663),(1876,1044931881714524295),(1877,12987016787982039588881),(1878,1387138925356883988),(1879,8892375584755567239303),(1880,138003609215111),(1881,15385134050509878386741),(1882,11806208975238779346969),(1883,69827109306430),(1884,572023680713678910),(1885,544953148775776264),(1886,824246703007875204),(1887,1441221704109490201),(1888,1441187618913443865),(1889,4464580488032076357682),(1890,131956831363177),(1891,968373436022988947),(1892,9445881507354093740240),(1893,5172633488774476053746941877870742),(1894,544971293066657824),(1895,4464404832802060869649),(1897,9003056070092773687460),(1898,10330469445491644112916),(1899,11806488200064943972400),(1900,71334445664062866655125668),(1901,9445746397715199697049),(1902,11437553318590417354774),(1903,11437553318590417379350),(1904,131957301805245),(1905,122060489285767),(1906,16712106215),(1907,762601591975086493424551100422),(1908,1950094376336506916),(1909,9187469458837173674137),(1910,1387138925356883993),(1911,841829453254155232924540715084),(1912,3579082729298288107545),(1913,8486502191235264528518),(1914,131947905556497),(1915,8117436686676624883865),(1916,1441205211435089980),(1917,990910129817165977),(1918,720660062952112260),(1919,1441187619047645216),(1920,1148524020133838998),(1921,572023680109568065),(1922,4685981957011295182908),(1924,959366238378950809),(1925,108312164221061),(1926,968374535467376775),(1927,4464580493529634537527),(1928,3992214526894595767931420418098451497250603012),(1929,125906363785364),(1931,1044961021859954869),(1932,1860038328989442086),(1933,99516071190662),(1934,707149264137109638),(1935,1144046262788145329),(1936,846835615479039309905115316249),(1937,132506654728328),(1939,4685959436814605000736),(1940,886453928013460644046087569414),(1941,127008962560183),(1942,4685968444013859799072),(1943,4685968444013859741728),(1944,7822239195717184176153),(1945,1842018980395655174),(1946,4949472508331970054572149914656900),(1947,3468379734762796032020),(1948,999917328065290393),(1949,1878051625705553965),(1950,1008854150991585302),(1951,14462751817976295047214),(1952,4464580457792821968916),(1953,549492487161913373),(1954,1031424932129742981),(1955,106115154460847),(1956,544992733879058461),(1958,9408884439714383716527),(1959,1441187619047645213),(1960,72846082459332233862955144),(1961,968374535937269895),(1962,1098994319703179412),(1964,4686022490505305563183),(1965,1153045212618481821),(1966,9445746381771072995481),(1967,1148554810553598177),(1968,1720444884026662999),(1969,1148554809747972277),(1971,125907034923060),(1972,34156250045217882449068076),(1973,824246703007891591),(1974,1085494515601817736),(1975,1148550411634475201),(1977,8560325178182897877156),(1978,12987016787981436035104),(1979,9445881515601102094555),(1980,544971292596912164),(1981,1387155418165714973),(1982,16712081601),(1983,87971199090821),(1984,188022595969049),(1985,66498779337639291457347732),(1986,8449622212787215507604),(1987,77680605177702377904586888),(1988,13208413752811003355174),(1989,36573843348953219870400537),(1990,11363649242107861958661),(1993,1396149423549374502),(1994,26296165952668867930267652),(1995,84122438541444),(1996,10330568524683177787400),(1997,1324087980348203017),(1998,1540282755445891091),(1999,4464580474287509880857),(2000,77077322904563873509220500),(2001,841829452995846767744980664324),(2002,1044931881580306578),(2003,1031445275242373253),(2004,9408852908469007163545),(2005,968373436425642131),(2006,1013416029299310728),(2007,3984933613069609992221),(2008,106115557081140),(2009,131956697145449),(2010,9445881521098123239623),(2011,69827109249079),(2012,572023680109625399),(2013,572023680109568055),(2014,1148544911525994674),(2015,11363685274753373192237),(2016,14295670931),(2017,122060220457095),(2018,8191322730618124664967),(2019,14094852773213029195801),(2021,115457101791187840623108118),(2022,38386900045993434497392686),(2023,38387564191824435174891568),(2024,1261043631469543432),(2025,1261055728781828104),(2026,1585320401457225760),(2027,1711437683563700277),(2028,547233879785268492816664854664),(2029,69218862224589580804358277),(2030,3763342978061292322820),(2031,69825498456124),(2032,140200014872726),(2033,4464580474287509905446),(2034,8781695141205171814550),(2035,210469454010749894714980565017),(2036,130857387729079),(2037,96768030212135),(2038,9150287705672744869909),(2039,628946386297930151885222052014),(2040,1724914395572043808),(2041,81073589989720068),(2042,2140065532221906542598),(2043,106115691372721),(2044,122060220588179),(2046,127555161342085),(2047,9445746396615688069273),(2048,208923115626623),(2049,999917329071923353),(2050,32946770778245046251143196),(2051,8191322755906690662532),(2052,707149264069992584),(2053,113945944521174806136946767),(2054,1044962122311327879),(2055,11363649248705133297709),(2056,8560329705974398599375),(2058,9408965508355497320620),(2059,1585320401457291329),(2061,1540300897388216345),(2062,1071983720075411639),(2063,117661570228361),(2064,9445746397715535241373),(2065,418877650392956957),(2066,959370086870941849),(2067,3763541157889266212870),(2068,16712081633),(2069,968374537145335961),(2070,87971199082632),(2071,1720444884228038718),(2072,945824577910272761031580663852),(2073,10330559516384411435016),(2075,1035949974516048078),(2077,8301994206003068993669),(2078,959354691828908165),(2079,28715419661567709145317420),(2080,38387564200831634429632560),(2081,103367843486942513972305945),(2082,1085494519158710445),(2083,5903665252851260653701),(2084,127005875183763),(2085,968391028141875336),(2086,968374535937269896),(2087,436896998315261972),(2088,1441221704109391897),(2089,999917327058518166),(2090,127006345191605),(2091,13134550210374361653293),(2092,968378385771577497),(2093,33551012250551835888664620),(2094,1842007985816510510),(2095,134702926586022),(2096,436895897461628953),(2097,792310944914534286517384642585),(2098,3320765255824458620974),(2099,13909417055257715580957),(2100,1121518367771648213),(2101,208914457780309),(2102,140204444229811),(2103,16174760113),(2104,544971293066657809),(2105,126457663250599),(2106,544971292596895776),(2107,8781695141208057848015),(2108,1445691218205253670),(2110,1261055727976554521),(2111,1153061707239350462),(2112,69825498456117),(2113,4685981958109330333749),(2115,12987079838376689066064),(2116,959372834039341206),(2117,4685896380920317272089),(2118,314473646385412919117069566022),(2119,720660063086321799),(2120,77378373619194486019907685),(2121,421967249968925371922678417641454482661380),(2123,169328750534692),(2124,14093884496543895789647),(2126,1720444884026400827),(2127,116558702321757),(2128,208914457813083),(2129,959350843269857414),(2130,7785390790851347792020),(2131,10201260055),(2132,208914457518133),(2133,27203708975711765798461486),(2134,11806425149670295044141),(2135,140202833617053),(2136,945889557857553510131626074194),(2137,11806353092076257058841),(2138,12987016787982039916561),(2139,4685981957011630907447),(2141,3763397025106856566790),(2142,1441256888481579040),(2143,62642344035143504190247107892770881580),(2144,1819524072808636460),(2145,175926222970909),(2146,13208422760010325221414),(2147,4464494904795078238233),(2148,4464548950739721256985),(2149,1860039978256965687),(2150,815247201072816281),(2151,544988887064780855),(2152,13208337187768711503919),(2153,959350843336884357),(2154,116561924366473),(2155,6490611260739975555614857920610321),(2156,63473212966839713197272094643673579564),(2157,139643815895095),(2158,8560316169884131516582),(2159,1013398437112578076),(2160,1711434934314868765),(2162,139650191253589),(2163,30829932937645752548663300),(2164,14094852773211485651023),(2165,963878634367688837),(2166,66526628241468),(2167,103363288014900),(2168,1711434935388610605),(2169,508963389520404565),(2170,115464222261428487545389103),(2171,15385007946422381330458),(2172,208914457567291),(2173,14093884496544365289527),(2174,15637078101),(2175,11363685292895314935828),(2176,11363649248705133256724),(2177,945897415875457571913424764975),(2178,106115691372716),(2179,869295345343234198),(2180,100617462005910),(2181,13577312604388730724423),(2182,10330469431197724491796),(2183,1720444882952626235),(2184,217709544120398),(2185,217707664891948),(2186,9445881521099398504638),(2187,9445881521098123124919),(2188,6678405983748827086872),(2189,8264961085921806688338),(2191,824242854582960260),(2192,1842034374364053553),(2194,544971293200875537),(2195,77077913344502613893128297),(2196,124807321936022),(2197,869283249036984348),(2198,1148550411634614494),(2199,1013427027905249413),(2200,1008892084881170517),(2201,9371981942711529709673),(2202,633902378027490737355931115692),(2203,1157565304919687264),(2204,8892375605650314969260),(2205,9372044968370992496788),(2206,1121520015226888349),(2207,1148524020670898357),(2208,125906699345972),(2209,1153061705292882080),(2210,1040449725516685447),(2211,959367338091905177),(2212,9445881489758954455197),(2213,16711688304),(2214,85767611654165),(2216,1711427238203236405),(2217,9445881515601102069975),(2218,9408915964910768808070),(2219,1387176309222187044),(2221,10268778512),(2222,8782530966036362604872121761021958),(2223,126033652911562739270451205),(2224,123705595469974),(2225,1585320400987529281),(2226,8486529178192438960152),(2227,139644486819893),(2228,13134824936549372452965),(2229,896316943107244164),(2230,1035927981732978822),(2231,1531277205324840980),(2232,125358352932996),(2233,4685909891720541372436),(2234,1387141674538803220),(2235,9371630584422273048600),(2236,1022608294668062850242652594198),(2237,117108525670534),(2238,96725429056282854917668884),(2239,3210026235790281318425),(2240,103374594981762691779411975),(2241,74961813396165574542417945),(2242,1031444175731146949),(2243,1396151622304178201),(2245,1540300897656692758),(2246,117108257235078),(2247,959350843269759108),(2248,30829932951165349268873222),(2249,116011228913830),(2250,743160466218213477),(2251,572008833413980185),(2252,139650796011693),(2253,9371959417022582866041),(2254,6641530511650326749316),(2255,8486515701484524347494),(2256,1032495191625001777100105769061),(2257,108203030288100962368938063),(2258,8301998720048258031644),(2259,1720444884026638383),(2260,824242854381551748),(2261,963870386218524806),(2262,51510039260786947015310701385824256006),(2263,104465886683271),(2264,117108727029910),(2265,12618036868861837647879),(2266,4464580475936777347101),(2267,25388475337674377253666820),(2268,702640713217089569),(2269,100617260679231),(2270,1148554807130644630),(2271,4464580493526949871636),(2272,8486430124843791212694),(2273,1031441424804364421),(2274,549505681502937148),(2275,122060220833990),(2276,8486515702030119624841),(2277,633898146602546534286789836975),(2278,4686022493254755721241),(2279,134705074331846),(2281,38387564191842029642883104),(2282,940927525705320017642188611604),(2283,230280424164576413541132713988),(2287,77380144848943670346965168),(2288,1720444884832100399),(2290,119860794851527),(2291,819738705199775877),(2292,9408884439714182652111),(2293,36574175471424533738987549),(2294,1261025489527685125),(2295,108202698242201282962071559),(2296,968374535534575763),(2297,122060220711091),(2298,73751153519571914463911997),(2300,792728653314195589),(2301,9445746381771072979101),(2302,963853893275656326),(2303,10268852361),(2304,1098984424232886422),(2305,572023680512360510),(2307,118209782268051),(2308,114855811842953446685114405),(2310,28715308972093318854197292),(2311,5192928280801130306443336580513926),(2312,126457864577158),(2313,9371972933319761895556),(2314,572023680512360542),(2316,1148541614467752086),(2317,11806425149670160539665),(2318,1013428127954018461),(2319,1711434934717685820),(2320,36573843348944971653914646),(2323,76775645027646455489872070),(2324,1085491219885859022),(2325,9445602263833949544608),(2327,140204444393665),(2333,1148522921024938140),(2335,1148524020133961863),(2338,1950091627691679780),(2339,1711429987586244659),(2340,9445746397715535290528),(2344,121510330744989),(2345,1013427027972497541),(2347,544995482657988640),(2348,1396220891536728086),(2350,1044962122512515238),(2351,544971292731154468),(2352,9187564039927511089359),(2353,113949818819361072117882900),(2355,9371905340287721914396),(2356,98417364869254),(2357,4685765758938131988509),(2358,77077913376038260135559344),(2359,9445818459157528420528),(2361,123160135065756),(2362,206716307120229),(2363,572003886282571805),(2364,32643395485580735895830550),(2365,1099002018432000153),(2366,314470926228486768960565788716),(2367,4685981958111746375745),(2368,16711999701),(2370,38386973855493776128262164),(2371,13134590746619634556996),(2372,1603343596663906372),(2373,53332153114649),(2374,77378373754329416970010781),(2375,562167573940008090638130521646518516695116),(2376,123710025162956),(2378,2454332512987560175262018752946198),(2379,9482774994399517786262),(2381,860291443818004616),(2382,1459212463857246217),(2383,213859374194732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722680 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15cc2b8854114fd 0x47e1a08699023e 0x150653a8a8714a5 0x23d4472868f21b5) (w 0x150652985470a82 0x1b5c33085a311a9 0xb042ea86951dca 0x26322b8c3410a8e)) (q (w 0x47c11545738baa 0x294c2cb857311aa 0x213a08fc8930a8e 0x268414d80b1169e) (w 0x1b5c46a836f1f9e 0x151c2ea88690d2a 0x1504465811f0682 0x300c2a3411f9126))) (q (q (w 0x1506529889311aa 0x26342a08bd911cd 0x254446585d5023e 0x22d208fc4ab116a) (w 0x12ac46485471b52 0x3b7a08fc11f14a6 0x143407f86bf0ece 0x12ae1b784b70976)) (q (w 0x479a2a0c77d1df1 0xd0450345738012 0x79c01381550346 0x1947fe82390522) (w 0x12e45528123001a 0x23546cb86c1096e 0x1a5433185470582 0x17547728661201a)))) (q (q (q (w 0x3c7c2da90dc804f 0x10dc53347679772 0xe7c87a90fb0c5a 0x25043ba88431b32) (w 0x29bc3b2893b15d2 0x1d9c2dc82070f76 0x15c434c84f309c2 0x165c91386ef0682)) (q (w 0x2f6444982c10732 0x1adc2ea86950cc2 0x12e22b8c54706de 0x68c2868e41146a) (w 0x1a6452d8a6f1106 0x16e4103834115e2 0x198c33082c10b62 0x9c1b785d51dca))) (q (q (w 0x3ba442145b18a8e 0x48c6b2850d0d7e 0x8d47fe81e7001a 0x17e431f84ab0b6a) (w 0xdbc2b886e10b62 0x198c8069011004e 0x219477286950cc2 0x151c4a888930582)) (q (w 0x9e08f8a530baa 0x12ae0138dd71169 0x12ac57d8767244d 0x2f6434a8adf191e) (w 0x19843319011004e 0x47e08f85d51dca 0x232a013c0271169 0x47c01384ab8daa))))) (q (q (q (q (w 0x47e30c8e6a804f 0x224a2b8c9731ac9 0x48c6b245b19656 0x2fec77e45718ae2) (w 0x28e407283571f56 0x6ac70245b5839e 0x2de231fc51f0702 0x13fa34acb7f227e)) (q (w 0x482439c44ff88fe 0x1afe4a085e31a22 0x1dc239cce8d1125 0x13a42f189411766) (w 0x1e9e1998b128ecf 0x1eee27a80c115fd 0x16f24a8c3451895 0xac7aa45bd87de))) (q (q (w 0x2202503ccbb01ea 0x1a3251cc8b9068a 0x3f42346c6d10c36 0x2ae44154a538212) (w 0x13e252dc4f30792 0x29be34c80812046 0x16f253acef510ad 0x16f62ea800d043a)) (q (w 0x137e28784df1c3d 0x21f2543c6011779 0x3147d14aa58c7e 0xcd485d4ab7816e) (w 0xcd619a8ab09573 0x81c85d826f1cf9 0xb5c16f426f8b2e 0xb7e0dd926a85af)))) (q (q (q (w 0xd04013917f0a8d 0x25046644ac58e46 0x15d62ba84ae95bf 0x2c5a1b5c95b06d5) (w 0xb044b5875f0e4a 0x6f439180bf0a8e 0x42409f4af1804e 0x25ac3af8725017e)) (q (w 0x9c2a387230582 0xc14551895e95f7 0x125c23a80150212 0x2fc2cb84f50eb6) (w 0x1d7c50487571276 0x151c39182c112d6 0x3b5445b4015804e 0x2bec00a88d90daa))) (q (q (w 0x25ac3af8725017e 0x151c39182c115e2 0x36848344015804e 0x235205fc47d1736) (w 0x151c05f85351d26 0x3d7a23ac723004e 0xb7c45c46d58baa 0x332447385cd0dca)) (q (w 0x1c2c41a847511d6 0xb044b587571276 0x1c8c1a480270a8e 0xb7e00a8677171a) (w 0x19dc16f86d511a9 0x5657888cb002a 0x19dc6a080df0b79 0x4bc73d40df88fa)))))) (q (q (q (q (q (w 0xbec0048007135e 0x19dc01381350a8e 0x244c663412f88fa 0x9c83088b485bf) (w 0x1b044c444758e46 0x465c46a85d501be 0x151c39188370a1a 0x2f64013812f0cee)) (q (w 0x37e23a88b710f6 0x1c8c1608d75004d 0x42cc3ba893b0a8e 0x37c5218723004e) (w 0x34fc46a40df802a 0x4be2a380270e46 0x2eba23ac1a3162d 0x2c9c16f45bd8db2))) (q (q (w 0x16f40d181d30212 0x31c27487070666 0x1c8c463887d2296 0x4bc01392810a8e) (w 0x355a06fc01501be 0x465c46a412f856a 0x2fe05f850d0a6a 0x3a2426c81a30ab9)) (q (w 0xb041a0836f0b46 0xc84422855c8b47 0x12e407f85a3116e 0x14348cb45a39736) (w 0x1b8433086630b46 0x9c2a385d1171a 0x3f9a2d1c87d0e46 0xdbc1a082c1035e)))) (q (q (q (w 0x20d409b889e8b7b 0x178c4d08ccb157e 0xdbc2de88db11be 0x1a642d188b50682) (w 0x12ac39180270a8e 0xd047f388c68b47 0x15741b181a3116a 0x134434783210d1a)) (q (w 0x168c46a86d70a6a 0x9c2a387230582 0x1c8c05f84ab10fa 0x2f6446580270a8e) (w 0x56464801501be 0x38da05fc36d1d11 0x5206fc6af131e 0x9c465854706d6))) (q (q (w 0xdae56280148643 0x1b944c487ab118d 0xb0409a836b116a 0x9c00a81110e46) (w 0x5619085d50a8e 0x9e1a38fbf0d5d 0x1b5c87e8b89118d 0x3ed45a34321931a)) (q (w 0x36bc1b5c65f239e 0x5419088c90a6a 0x2b8c46643218dae 0x23541a48cc90957) (w 0x6c3a944d18642 0x3bc27284f70a8f 0x13e48d192870b06 0x233456985c30ace))))) (q (q (q (q (w 0x250449484d115c6 0x2e0441e87f11076 0x234419088d50d32 0x13462868015119e) (w 0x170c8d18e1314dd 0x151a2aec6990bf6 0x160c27a84e52216 0x159c27c8cbd250e)) (q (w 0x23444668ad30b86 0x14cc201840515c6 0x201c26888c90a5e 0x20fc49489410fe2) (w 0x1a645c0883b107a 0x233c46888d510fa 0x13462868321002a 0x151e75289671991))) (q (q (w 0x2b8c41d8adf1199 0x5446788d51d4a 0x168e468850d0642 0x233456985c110bd) (w 0x2b8c3498a8d1076 0x233c46a88a31d4a 0x19e42868321002a 0x168c1a088930666)) (q (w 0x44f445a45a391a2 0x168e26885a31146 0x42a488581eb0f09 0x387470989d7250e) (w 0x24a42fd85e3197a 0x20fc403883d0fe2 0x20ec4a0869914ae 0xb922dec5c31d4a)))) (q (q (q (w 0x27ec4a08d11186a 0x3da488589748b9b 0x43e483584f31c4e 0x17462e185e30d6a) (w 0x21434982310121 0x31740068461048e 0x1c6c27f8a07138a 0x7547e0850301e6)) (q (w 0x10143bf88cc810b 0x14cc34984030bb6 0x231c16488c90a5e 0x224c4f2884b010a) (w 0x150c3409083038a 0x2ba43be85a309a2 0x544678ea51086 0x2344286832111aa))) (q (q (w 0x75684882dc8123 0x24445a86e503ae 0x235400a88cf09a2 0x752048c8d10642) (w 0x74484188b50dca 0x2354048886502e6 0x134446885a3119e 0x2468148321002a)) (q (w 0x326c0eac3c723a9 0x43cc46842c99282 0x231c00a88cf2052 0x1e3c12690c085bb) (w 0x1d448178e1d0c72 0x36144b287e5100e 0x25c4414882f1062 0x17ec1cd856709f2))))))) (q (q (q (q (q (q (w 0x118634c85c30bc6 0x10c43a887892221 0x170c23084f30efe 0x23441cd927f0bf6) (w 0x150c37286e1116a 0x10c600a88cf0ace 0x1a64268cad32399 0x235421889b10ade)) (q (w 0x10f45da45a38642 0x2d1c84883fd0802 0x168c45a8b95239e 0x54467809111a2) (w 0x231c16e84311192 0x2aea2d1c32111aa 0x473c5a383fd08be 0x10c42d185dd1716))) (q (q (w 0x24400a82dd1192 0x15bc463832111aa 0x168e0ee88b485bb 0xf7c21e927f0ac2) (w 0x10c434891cf168e 0x10c600a88cf1192 0x15642b081d10a15 0x10c21fec40107fa)) (q (w 0x40a446885c30456 0x233c04882dd10ca 0x231c19088d5002a 0x31a475a40918956) (w 0x714425808510fa 0x43ec1b788430efa 0x40a446885fb0cee 0x24434c8015119e)))) (q (q (q (w 0x4682042c32111aa 0x2894020883b0522 0x8641b18313205e 0x2334569800d18a2) (w 0x228c5718c7b059a 0x544678fc1010a 0x40a4468832111aa 0x2b8c26840858122)) (q (w 0x1a6481480851126 0x277a042c32111aa 0x1a0404288b50dca 0x4242042c0910cee) (w 0x3fd2048c6e503ba 0xa5414c8965213a 0x2f0c408803d1052 0x420c1a0927f1b32))) (q (q (w 0x1a642fd8091116a 0x2b8c46888cd15a6 0x21443281732052 0xc8400a88cf11aa) (w 0x159c2e18d3a807b 0x250492385cc810b 0x26e481740918bc6 0xd040e2c3751d7e)) (q (w 0xb761f28af68457 0xc8649c89652161 0x25c44148455251d 0x17ec2f185c31056) (w 0x1e2a218c6990ace 0x10c427685450c6e 0x170c2b38ea52132 0x261a218c5e30d32))))) (q (q (q (q (w 0x1a64274847104ce 0x10c62fd843084cf 0x134623884e9091d 0x224a285c3650df9) (w 0x1a54449456186ae 0x17568c2849a8b9b 0x14c600a85311eed 0x261231bca911d49)) (q (w 0x19e62fd86990a3e 0x13e2346d0251125 0x39e2218c43112ce 0x1e5a347c3cd03d6) (w 0x304437c89490bd2 0x194c34d80b90192 0x3cec2618e370d6a 0x208c38582c10692))) (q (q (w 0x2db205cc8191282 0xd2405c84c30856 0x1e5a064c8171272 0x32cc28e8cdb1d2e) (w 0x6c46a78cc71962 0x4240a08d2323da 0x265441187270362 0x20844cf88191282)) (q (w 0x431c44946958d0e 0x3bba1abc33306ae 0x26545e686ad0af6 0xc12360c4711282) (w 0x64360865513fa 0x13444b181171cc6 0x208c57484e90002 0x205c49c8819132a)))) (q (q (q (w 0x42c3c840198d0e 0x205c49c8f9d0d0e 0xb544f941178d0e 0x1b5664988928d83) (w 0x1b86105820d1bd9 0xace27482b317d1 0x64c217849913b9 0x152420582590706)) (q (w 0x1edc48c84c30a9a 0x20644a084e90d32 0x25946618821133e 0x64e28f8687102e) (w 0x430224cc51f1005 0x146408b46fd9cc2 0x2ba44b28956822f 0x1c8e1b78823102e))) (q (q (w 0x2b623a8d21d1125 0x3cc449475786da 0xc9e2f5832681e7 0x24423adcd551125) (w 0xe9c32d82c304e6 0xb948be84dd2166 0x27ec38289390ef6 0xd04390871f0e4a)) (q (w 0x394449475f8392 0x1dfe1a0870681cb 0x1c123c2c9151125 0x1c16390875f09da) (w 0x1d7e22a85e51541 0x2a620085390151 0x29e2168c2d11125 0x44ba3c5c69b09ba)))))) (q (q (q (q (q (w 0x9348ab478f81d6 0xcf492b83a71b32 0x37dc36f89368f23 0x1ed441a8acc8f57) (w 0x1ed4394817c8f6b 0xd6c449480389ea 0x7c60f8889286b7 0x224a197c32f1125)) (q (w 0xbd444942f185e2 0xbe617c889285eb 0x224a179c2f31125 0xd54449434f869e) (w 0xbde17b889286ab 0x224a177c2ef1125 0xb6c07e4837922e 0x37606e889281fb))) (q (q (w 0x224a06cc0d91125 0x3a444940e181c2 0x3d607a889281d3 0x224a33fc67f1125) (w 0x7dc449467d8cfa 0xb36166889283ef 0x224a1b0c2db06c1 0xd4c44942cf859e)) (q (w 0x7e60fc889286a7 0x224a102c2db0409 0x2b9c449483f945a 0x217e5468892908b) (w 0x224a44fcb091125 0xb6c0564911950a 0x244e54d8892815b 0x224a48acc1d1125)))) (q (q (q (w 0x2d444494917988e 0x25ae606889292af 0x224a4b8cb1f1125 0x2edc44947638ec6) (w 0x263662188929313 0x224a4d0cc2d1125 0x30a444949af978a 0x271660488929373)) (q (w 0x315a4efcc0b1125 0x20b444949e585b6 0x27f66678892905b 0x224a4fbc9f71125) (w 0x35a44494a079a86 0x290e6ac8892945b 0x224a537cc511125 0x2bd44494a859a1e))) (q (q (w 0x2a467338892951b 0x224a54dce2d1125 0x38644494aa39d8e 0x2b1672688929577) (w 0x224a566cf1b1125 0x3bdc4494ad99e12 0x2b9e789889295bf 0x224a578cefb1125)) (q (w 0x3f044494af59f56 0x2bee7b1889295ef 0x224a57ecc7b1125 0x3e844494aff9e8a) (w 0x2c268848892960b 0x224a58bcca11125 0x44ec4494b1997be 0x29f653e8892963f))))) (q (q (q (q (w 0x224a44bc8971125 0x1e044494b2ba232 0x1c7616d871c8f03 0x224a44dc89b1125) (w 0x26a44494b2da286 0x2cbe86688929353 0x224a4f3c9e71125 0x37d44494b319e2e)) (q (w 0x2d3e69688929683 0x224a5a8d0551125 0x47d44494287850e 0x2de6602889296db) (w 0x46725bfd2011125 0x31544494b8d85b6 0x2e5e5cb88929767 0x3cd24f4c9e91125))) (q (q (w 0x48fc4494bb585b6 0x7fe0ff8892976f 0x224a0c6c18d1125 0xb6c07b4bb99856) (w 0x2f168e1889281ef 0xd7204fc09f1125 0x25ec44942db85b6 0x25ee60b889286bb)) (q (w 0x224a5e4cc251125 0x31f44494bd998ba 0x2b26564889297b7 0x224a076c0ed1125) (w 0x5144494bdda28e 0xa061408892828b 0x224a5efd0a51125 0x1674449416182c2)))) (q (q (q (w 0x27d64fa88928b3b 0x224a224c4491125 0x16d44494be3a08a 0x1d9e3b388928b6b) (w 0x3e3238dc71b1125 0x1a1a449c3cd1442 0x5446e4a21a4c6 0x47405f4be591c2)) (q (w 0x23b444e890c817f 0x41ac88183a8913b 0x250434c85e32016 0x201c40b89651032) (w 0x149404d4be7903e 0x24845f3409b8a5a 0x457c1754be78b92 0x208c3858819019e))) (q (q (w 0x3040d28e7097f7 0xc6c66b90aa9807 0x305480586392142 0x207c40388191282) (w 0x205c4b289a32406 0x18e634c86850812 0x1db6292852d0ed9 0x2e627880b90d0d)) (q (w 0x2e428a80c90a91 0x13c43438821133e 0x27741e48a028173 0x178c4a0906b1c4e) (w 0x29c026800c8193 0xb343c2830f106e 0x47c40064c059352 0x3bc602883711da)))))))) (q (q (q (q (q (q (q (w 0x84c02685c3113e 0x2d443c2830f120a 0x174241bc9a9059a 0x7a432a82e5131e) (w 0x24440287ef0fce 0x47ba2e8c3410b86 0x35439d81391f36 0x1c2c4988ee70e86)) (q (w 0x174406f8d99106a 0x31c2f183a7052a 0x1ddc3f381e90ace 0x170c04887ef0e42) (w 0xd4c17b40d58682 0x19ec2ea4139859e 0x277c2c8435388fa 0x16be19b85ae8ba3))) (q (q (w 0x17561a381e90fcd 0x29223afc4ed0ebd 0x1252402c4f11b82 0x2d9224accfb1732) (w 0x25041eb493181d6 0x15f43ac43d793f6 0x1a641b782c1157e 0x17ec266457d8682)) (q (w 0x1d664bb8ea4899b 0x235a4bbc6992061 0xec436949a992b6 0x34440c43b18d96) (w 0x7645e94b518d0a 0x1a8c29c86ca96cb 0x1be47ea8796980b 0x125a09bc0c3026e)))) (q (q (q (w 0x143475b46ab8d56 0x37140948bde9813 0x30361a48c229817 0x2dfa608d1a51115) (w 0x225c16689e11312 0x1f560d587d49313 0x9141ac8169031d 0x37dc20c898a82d3)) (q (w 0x49c0a6498b8a6a 0x305e011807c96ff 0xcfe160833f1abd 0x1ac46cc84150bd9) (w 0x1b740fe45ed8682 0x306615f82f483fb 0x314a487d079121d 0x142c2ca4c1d89b2))) (q (q (w 0x33c385854114fe 0xffc234808a8a17 0x38c03889530802 0xffe0e68009000e) (w 0x2c4a2a0c4e90861 0x13a43bf8341091a 0x1a742f18e74891b 0x25042618f3b0d6a)) (q (w 0x1a761678b928b2b 0xbca4a9c4990d0d 0x3940aa4c2385a2 0x285650a839e984b) (w 0x8042c9826b0059 0x8061a48878805b 0x1eda135c41b0be9 0x147c40249999332))))) (q (q (q (q (w 0x11fe23f8402900b 0x30a64a08d8b0b1d 0x269a615c0e105e9 0xbba4d3c93912ca) (w 0x33543c24c2d9dc2 0x145c2fd8f2c985f 0x42c28c8df0986b 0x311e7c08f209887)) (q (w 0x179435686531899 0x286c5ab84ac9897 0x14542fe83e11272 0x267c8f686c2895b) (w 0x13b462545fd8e4a 0x1efc8d985fc8d87 0x3f544a186c28bfb 0x17ec4d346c38a32))) (q (q (w 0x145c08a47258a2e 0x20644a086fc822b 0x1a1c411877d0742 0x1efe36d8e6c8dfb) (w 0x250e28884dd0a99 0xcfa4d3c51f1985 0x3fc219fc36d023a 0x43b25abca4f06ea)) (q (w 0x1fca625c9dd1c4e 0x25041a080c703aa 0x123624689aa83ab 0x2a7a126c24d14fd) (w 0x208c38580c721fe 0x17e41c08e248fe7 0x16e02d8b7e953f 0xfca5bfcba9092d)))) (q (q (q (w 0x4792241cb9d0906 0x19a425b85590912 0x149429683fa8913 0x336c2e385aa973b) (w 0x195c01b8055006a 0x2a04080848f1d76 0x1e5c64c80c50596 0x2654411872707f6)) (q (w 0x1a1c40b8a1b1032 0x123e0db87f8818b 0x120e00a84010905 0xe6545803912bd) (w 0x208c40c8f3b0a15 0xd043bf86870582 0x144c28e848e8a17 0x144e57282f6891f))) (q (q (w 0x16ae3428b611031 0x4544589857f01a1 0x3464a084e90682 0x224a3bfc56105dd) (w 0x9642c347f9819e 0x247428a801884b3 0x258c40b89391f2a 0x663438819132a)) (q (w 0x41da2c3d1990779 0x7dc17744418882 0xc04b91ac9127 0xb041ce40038582) (w 0xcfe0d4833e923b 0x2582572cb871979 0x347c5454b8786ee 0x2ea61bf893b12ca)))))) (q (q (q (q (q (w 0x10d2626c9e11741 0x24e421786050a4e 0x2bf4626443592ca 0x2bb23c0c2cd0f02) (w 0x19ec6734c4d803a 0x13d427c4c518ad6 0x75c41d885d1282 0x242629d091205e)) (q (w 0x2d2c3584c558682 0x169c14a8d829697 0x1a6c90f4c578b52 0x31760f882348d37) (w 0x18ea63dc5352259 0x13a4580463b957a 0x3d9c575897a9603 0xdbc317497b8b9e))) (q (q (w 0x1bca63ec68715d7 0x2f42081c103021a 0x40c5a49033006a 0xd6577872f0e6e) (w 0x16ea081c4e91149 0x154a086c5b922aa 0xd20e0c4590382 0x208c57487270e16)) (q (w 0x194c40d40358d0e 0x229a379ce2b0d0e 0x1cde45488a50016 0x208c40c870b03a9) (w 0x2c451041d58d0e 0xe4e30d83929037 0xd2510c1dd1efd 0x1ef435d40358582)))) (q (q (q (w 0x1eb63d686868f7b 0x2504411877d13f1 0x27e6410899f1032 0x1bf42d78cd71a55) (w 0x115c4a1876f07f6 0x208c3be86990396 0x20844cf881712ca 0x83453841cb8d0e)) (q (w 0x250e36c89b08dfb 0x232a538c2890465 0x32510c0e91442 0x232446581dd15ea) (w 0x19bc1794a219442 0x5945994aef8cc2 0x21e47dc888c82cb 0x232c0ee8c709667))) (q (q (w 0x28864648a21024e 0x1dfa42dc93f10b5 0xb4417a477f81ca 0xd540b04bd181b2) (w 0x323e094891682c3 0x29d2649cd1911c5 0xacc4594a75964e 0x326e15988d4964f)) (q (w 0x22bc444863f1215 0x1f563ea887c9943 0xcc40a580a712e5 0x272411682cf0d4a) (w 0x224c0f889230776 0x3942b081cf0efe 0x25ce7bf800c814f 0xfca65dc123024e))))) (q (q (q (q (w 0x1b4c25f861b0c3e 0x14341478d948c3f 0x187c26a8166998f 0xd3c7d883ab198e) (w 0x3ecc0068aa3090a 0x187e49183ba89ab 0x135417781f1045a 0x194033800d105a)) (q (w 0x427c65d814b00be 0x150c0238b2d014e 0x340938c70845b 0x8b611680e901b2) (w 0x1a0c2e08b311f65 0x29d42a987d11422 0x3b144bd8fb289ab 0x29d426a83551bd6))) (q (q (w 0x8b426ac1d90346 0x150c02380a7213e 0x331c79184e6814f 0x1f1c69a909f1f62) (w 0x7c40fc8b651132 0x8b62a18047014e 0x143453e8fc30509 0x68c410899f0a9a)) (q (w 0x174c84f8bd30d06 0x28343bf82330b82 0x29c15b8c8f045a 0x28842a180471192) (w 0xe1c3529114845b 0x37cc73d816707e6 0x121455188991c6a 0x8b402f800d0246)))) (q (q (q (w 0x232451080a70dba 0x427c2e08cc6845b 0x2d9444c8d35141a 0x8b40b081f700ca) (w 0x150c02388c9014e 0x2fa446a40a79442 0xccc2e0909f02c3 0x7dc4498a0d0efe)) (q (w 0x8b62a1804701d2 0x20844cf87d511a9 0x11c3e8d09f0d06 0x1f5651080a70a86) (w 0x30fc34c8aa51145 0x8f40fc84e711aa 0x29c84f87d50b82 0x28842a18047056e))) (q (q (w 0x73c51a814a8fab 0x29c11687d501ca 0x2a3a116c8c91442 0x235434c86250a3e) (w 0x12145008aa28fab 0x17c2a18147001a 0x44e42734a0180ca 0x7c4118832b0fa2)) (q (w 0xadc1778aef0776 0x20b45518543008e 0x189446a47d181b2 0x63a312ca010fa2) (w 0x192421185f7084e 0xa2c2738deb089e 0x7c411882492272 0x1dfc0ae86610776))))))) (q (q (q (q (q (q (w 0x20b4312832f0ac2 0x3406c82d11546 0x2804032805f056e 0x288405388c9045a) (w 0xcbe64d88c68517 0x324c59381b510b5 0x139c341881712ca 0x8c489c8363220a)) (q (w 0x57457783bb03e2 0x2a8c41685610efe 0xa2c006828f01b2 0x17c2a18047056e) (w 0x8b4500806700ca 0x8b64648a21014e 0x8b4145c4e9118d 0x8b65108543008e))) (q (q (w 0x15840e78a9b15bd 0x150c374909f01ca 0x150c023868109b2 0x3d9c7d9832e884f) (w 0x17de2a180471392 0xccc1e281a30fa9 0xf120b0cfb302c2 0x13562a1804709aa)) (q (w 0xd544bd8ec5065d 0x11c2fb816109aa 0x1a042a186e9084e 0x29e51080a7045a) (w 0x540b0c431119d 0x8b646988d5119a 0x2422213ca21014e 0x109e05384272296)))) (q (q (q (w 0x222c34c863f1161 0x1dfc571890d1312 0x29c213867d03f2 0x427a213c8c91442) (w 0x11c46484270b6a 0x234a213ca210a86 0x6360538427031a 0x2682213c0d91845)) (q (w 0x366c36944d58252 0x6344a188d28b6b 0x76484740a7814e 0x17de0748892831b) (w 0x2ee2678cd30175 0xbca312c04711c1 0x2c623bfc65f0cd6 0x236446d88df213e))) (q (q (w 0x31fc84f8e5c8fa3 0x41408dbb1906 0x37223e8c7d108e2 0x53c2c180ff0cae) (w 0x17242f188191252 0x73c05381e724ea 0x236c7d980008fab 0x17243ea816c90b7)) (q (w 0x2f4c42d88d1014e 0x2d041778b05039e 0x5b605382f30cfa 0x1f1e46881f10f8d) (w 0x5b43e386270fa1 0x2d041778b05014e 0x396a0b6c2f30cfa 0x3974458891701fe))))) (q (q (q (q (w 0x23fa3e3c4e908e2 0xad430f47d5906e 0x36fc0da885903e2 0x11c43ea88b1023a) (w 0x222c0e7851909d2 0x23dc179867d0f8e 0x1ce405382ef160a 0x48ac36c88d28c3f)) (q (w 0x1f1e30f82cf05de 0x23dc4588d7f1115 0x303c1de47d588e2 0x1f5241bc9230492) (w 0xb343e381cf1b7a 0x2c14053861f0cca 0x2c1483686248c3f 0x2d0447047c78c3e))) (q (q (w 0x187e30f87c70e72 0x1f04065872d00fd 0x22c408e846512fa 0xef412583630716) (w 0x1b7428c8d53106e 0x134c225840280ff 0xcc463286cd0a7a 0x222c03f8245070e)) (q (w 0x2d9436e81cf10b2 0x242447084e917a6 0x129c39c8b4111ee 0x187c582877f014e) (w 0x1b740f8883680ff 0xbbc3bf89090663 0x41b403f82cf0c3e 0xb3c198407f80fe)))) (q (q (q (w 0xbbc03f816d0efe 0x11c54887d08663 0x1fc0538b050662 0x247c57c8c168663) (w 0x14f474e83bb030a 0x5a21c3d22b0d8a 0xe1c369892304ca 0x1dfc05384a7039e)) (q (w 0xb4416782ef160a 0x248a0b4c07f02da 0x5a4198426583e2 0xe1e28c88d882d3) (w 0xa0c1dd81cf0661 0x1fc0b682cf0492 0x99417781f102d2 0x13c4650407f85de))) (q (q (w 0x242c47a88890d32 0x5b600a88ce82d3 0x21f40d584f11869 0x1892141c0a702da) (w 0xa0e05382830faa 0x1fc42ae8ae311e1 0x23cc41d883d1282 0x22a400a852b1236)) (q (w 0x29c14188f71106 0x5a603f816911aa 0x23fc28b81ab23a5 0x2424445890d11c2) (w 0x1ce45a0867d11ee 0x29c0b482cd13ee 0x11c3e8416980fe 0x5a654880a702d2)))))) (q (q (q (q (q (w 0x8c212812f00f9 0x2a6c1228adf030a 0x8e0e782ef2456 0x11240e788931df9) (w 0x5a4011807f0dd2 0x1f600588c68047 0x1f4097c89d11c1 0x6160538169894e)) (q (w 0xb347b58a3d220d 0x1ce45a081848507 0x17c7d6418580fe 0xa0c0c282d1001a) (w 0x8c0ee81f11126 0x7c006402385de 0x231a0c2cdef02aa 0x340908283a1ca))) (q (q (w 0x29c3468def029e 0x554177801f00fe 0x2a446a08282803f 0x29c03f84a7187a) (w 0xcc616686710cca 0x22c444584f10c7d 0xcc40a844258d32 0x484449800c8663)) (q (w 0x2d040a882831b86 0xcc6053807f0662 0xbbc16681f1220d 0x1fc02382828893) (w 0xcc40a38449014e 0x11c46c401f803e 0x23e4454896d00ff 0x7743ae4147814e)))) (q (q (q (w 0x227200fc023003e 0x3e5a011c4a70016 0x5a47d68af701da 0xa0e05386df0dca) (w 0x129c0998af702d1 0x7746f7814f014e 0x77444d82831362 0x170489a8fb282d3)) (q (w 0x43ac707800c8507 0x19f40fc882d0ba2 0x129c00085c10506 0x1f5400f8355014e) (w 0x158459683b31f62 0xa0e0538169003e 0x3ba198c4712235 0x29c1418afb0b82))) (q (q (w 0xece08e8df08507 0x23644528387213e 0x11c2b08333014e 0x248c0b483c30346) (w 0xa0e00f828306aa 0xa3c44181a710a1 0xa0c1a789c8834f 0x13d46094283803e)) (q (w 0xd3e47c88a91106 0x29dc4598e5d1119 0x11c425384e9169a 0x764531434f869e) (w 0x3514023909e870f 0x112605385610666 0x22cc44684f10765 0x29c2538b4d0892))))) (q (q (q (q (w 0xa0c0a385610666 0x15840b48387034e 0xd3c03f4147803e 0xe0435b85610666) (w 0x5a400f80a71152 0xa0e0b4804680ff 0x42e3897b11e5 0x23dc14188d90fa2)) (q (w 0x23e436e86d9226e 0xd542b080a700fe 0x1fe0a38169003e 0x7e44168e0f0265) (w 0x129c023814f0fa2 0xed40b48561014e 0x51c36e8fb1076e 0x13c40c04133803e))) (q (q (w 0x22c44458519023a 0xccc05386d90266 0x1fc00f81470ac2 0x37c41c3828e8267) (w 0x11c0a7909f01fe 0x129c03f8133169a 0x5a42b08333014e 0x11e00f8147076e)) (q (w 0xb3400f8f471f61 0x2c4ea401f808e 0x8a023c01f014e 0x11c46940238d6e) (w 0x1fe4b688da808f 0x45ca023cb97008d 0x276c48b890d0356 0x9451f88f71116)))) (q (q (q (w 0x39407480b1014e 0x2099d14b003e 0x275400f41478b8e 0x6063e781c082d3) (w 0x2e0c2e689951096 0x108446a88cb213e 0x7c4e980e50162 0x29c0b48471026a)) (q (w 0x261c46541c1808e 0x7c05881c10507 0x70602380a702d2 0xa0e36c828311a9) (w 0xa0c0e081450661 0x11c00f80e50162 0x11e8a580a702d2 0x139c02f81f91419))) (q (q (w 0x3400085c11d8a 0x36407480a711a6 0x11c0b48597003e 0x26540c08852808f) (w 0x3aa42758b83056a 0x25ec10e888511e2 0x11c400f80e50162 0x29c02f883f0016)) (q (w 0x3446885c91d8a 0x170400f80d901d2 0x427c72e88a2828b 0x39409a84211196) (w 0x4cc238801f13a6 0x29c00581450c4e 0xb34055413391a6 0x29c09980ee8157))))))))) (q (q (q (q (q (q (q (q (w 0x11c0b6801f13aa 0x11e01e88ca803f 0x21f456987b10921 0x7c554843b229a) (w 0x13a48a586270db2 0x228a053c471008e 0x2222077c87d102a 0x221c84f888d186a)) (q (w 0x122c0d181cf2256 0x1e1c1e884d08267 0x115479989951282 0x2e0431b83e51076) (w 0x1a642748471211a 0x5164c380cf0a2e 0x5422c86fb10a9 0x12bc0cb86bc82d3))) (q (q (w 0x421c3e6893912ca 0x514456803b02d2 0x1a6428b89870162 0x23542748471002a) (w 0x3bc3718133003e 0x232c8a58015014e 0x2eaa01dc0ef0dca 0xec066834908e2)) (q (w 0xf447c40ef803e 0x3be05380ef0267 0x28244198a4911a9 0x7c01d80ef1532) (w 0x235201dc0a708e2 0x1614053801f028a 0x452c01d80a7002a 0x3bc053813281df)))) (q (q (q (w 0x29c4b6803a814f 0x232c274822c8077 0x29e01e86810d6e 0x122c46a86d90aed) (w 0x2b8c053801f0582 0x3032053c03b2296 0x202400640ef8d32 0x228c0948f531bbe)) (q (w 0x29c01d88c9002a 0x46f440288d48267 0x232c43e812914ea 0x452c313801f1146) (w 0x68c0ee81cf03b2 0xec46480a70266 0x24c22180868077 0x76412182b1196e))) (q (q (w 0x118c7ff408780c2 0x48c6ef40a78a0a 0xec4634133802a 0x5162f184aa8077) (w 0x12741e392890955 0x39c43e41698076 0x1ab41a484d902d2 0x7c41487e10d5e)) (q (w 0x400c45441698076 0x14ac1c088c9172a 0x40bc752850d0a3e 0x19dc0a2816912ca) (w 0x38da0a2c6990076 0x5a64fd89411696 0x5168a5814502d9 0x6061a484f10d69))))) (q (q (q (q (w 0x19dc6de814511a9 0x3c04451403b8076 0x51600681271d46 0x2fe20cbc5f10c95) (w 0xeb451381971d8a 0xc541b191050712 0x234c0a988a31f0e 0x14fc235849b07ba)) (q (w 0x380473d850d1b1a 0x235401d8e9b1d46 0x54c0ee818d028a 0x516825800d024e) (w 0x1994700916b1145 0x340939145028a 0xd2443e4145a096 0x234a0c6c01f104e))) (q (q (w 0x3abc76241978076 0x45140a2818d0b82 0x49c0a880b12112 0x12820a2cea3032e) (w 0x100c29d91e90cce 0x31bc7b785d30836 0x183c36e8c051892 0x65e1388fdc831b)) (q (w 0x32320e0c1f11089 0x2ce2116d04923fe 0x2632141c6cd13a2 0x248c1e042b18252) (w 0x10dc5c743318dba 0xe1e0608b10869f 0x38cc01c8017236d 0xeb600a88e88713)))) (q (q (q (w 0x7dc44189111821 0x21aa143cafd050e 0x211a1d9c1b7035e 0x6a40d9800d00c2) (w 0x53c6f781550242 0x2f0418943b58346 0xed44e98acd1722 0x21321dac1a3059a)) (q (w 0xede42788590016 0x3940a743d18366 0x3221dc1a3076a 0x110e16689e3135e) (w 0x28fc030859d07a1 0x4a409281210886 0x3940aa81a30876 0x1842030c1a3076a))) (q (q (w 0x6dc14343b5836e 0xed407481290352 0x1840928121001a 0x220c0728e80850f) (w 0xa1c0d481b7076a 0x6bc43281a300c2 0xa1e16689e080c3 0x41744ee8c9f1b0d)) (q (w 0x27721dac1b7067a 0x11541b3899f1962 0x37ac4ce882108a2 0xa6414a81b70d16) (w 0x13ec7d4919887a3 0x110e36d8ec88877 0x3912224c21f0f15 0x290c4fa44558362)))))) (q (q (q (q (q (w 0x134e36b85308923 0x468a275c015206d 0x7c5ef45058b86 0x14f60788a828a63) (w 0x7f22aec67f0e35 0x546b141fd871a 0xa9e0e982a6871b 0x302a2bbc6db1669)) (q (w 0x19f42e84585803e 0x17460d78e4e8b3b 0x345a043c007010d 0xd045b64611802a) (w 0x18963038e128c3f 0x394a31bc67f1129 0x1c47ec464b86de 0x1a3e067868e8d1b))) (q (q (w 0xf5a371c603150d 0x248c83f43d78682 0x18362e2860c8df7 0x10d2361c1b10d85) (w 0x171c5bb443587c2 0x1cb62b38d048e37 0x1dfa06bc0d701c9 0x19ac32f89710652)) (q (w 0x1c161a087048653 0x6bc82892951d7d 0xe8239cc36f0212 0x1ce23aec9bd252a) (w 0x1ce634388230efa 0x16423d8c4dd1945 0x8ea3e0c67d03f2 0x52411e47c7856e)))) (q (q (q (w 0x1f4692288228293 0x3de434386551565 0x201662c830e8fab 0x1f0240ac32506c1) (w 0x1aac7c5482d8bb2 0x265406387f30afe 0x1774530457f9032 0x1fce10d83148d57)) (q (w 0x11f429a83f5238d 0x164e33d859287eb 0x20644a0821f13f1 0x20844cf8553085a) (w 0x20de34b8a44843f 0xb9a21cc38b0871 0x4fe061813f0026 0xb9e03292070019))) (q (q (w 0x22fa135c64304d5 0x190e00a886f0076 0x153a41fc4e922a1 0x864402454f88a2) (w 0x17bc1e9858e908f 0x19ec70488c8909f 0x1e921e9c50107a6 0x1f7c88283f1009e)) (q (w 0xadc3738d6e8f4b 0xc3a428c4630bde 0xfc047485b8432 0x2c4d4403f8126) (w 0x224e36f88d4811f 0x2324449895b1145 0x225606d814e9127 0x54a44dc0652075))))) (q (q (q (q (w 0x225244ed02d223e 0x226c75e48958242 0x19bc0ab4895912a 0x3fc18a831306c6) (w 0x259449c821b22f2 0x14ac343881702af 0x247e467895b1146 0x247c29585c70eb1)) (q (w 0x247e00b81ee8eb3 0xce4161909705ca 0x8d2398c7310e7e 0x3fc404473f83f6) (w 0xdd4317494392be 0x3a94204876c92f7 0x20644a085fb1d72 0x1a64342881712ca))) (q (q (w 0x25f602f81448edb 0x4b610c812d0629 0x11f47008e7b2381 0x263619e90ac9313) (w 0xf0a4d7c06702a5 0x283c0c449bd8716 0x2ba0c4c3330682 0x86c81540af82ba)) (q (w 0x2bc837864882bb 0x183c8a2800d0ba6 0x27461b68bea8c93 0xc5433286c50d21) (w 0x12ec1f990731762 0x275600a81291b8a 0x127c16d866d0b19 0x2626094898885b7)))) (q (q (q (w 0x2040588b6b13a5 0x2f72040c9410d7e 0x19486949e183ee 0x27e615c823c93eb) (w 0x280609282191e01 0x1a1405886bf1031 0x37747004a0d904e 0x23c46dd8a0c941f)) (q (w 0x3409488a9152a 0xd248c6904b02a2 0xe2c6174a1191ea 0x1fbc5748c9c9443) (w 0x473c1ef8cbd0fea 0x1754347850d0672 0xb042de862501be 0x159c2f18699018e))) (q (q (w 0x292c17940df8b86 0x33122dec67f093e 0x205c574896514d6 0x175634283811046) (w 0x512347c3490a8d 0x51623e80071e1a 0x1e003847d12f9 0x40ac11d82d320dd)) (q (w 0x271c68d894e8feb 0xf644b5494f92ca 0x289e07489b892fb 0x227251ec1f905e9) (w 0x1114839489da07a 0x371481589ed088b 0x11f450749ed802a 0x1160228e00941f))))))) (q (q (q (q (q (q (w 0x112522c0211899 0x86c17340458082 0x292e33f8b1e9493 0x19fc50382d11479) (w 0x298e652814e947b 0x29ae11e916d0471 0xc5418989350475 0x29de157823c926b)) (q (w 0x3db253ec97b0d0d 0x1cc0434a838436 0xaac03291f8810f 0x19c416a87e3001a) (w 0x280410d86650cde 0xce48ba4a879f7a 0x19bc6a68b92951f 0x86c12182470cd6))) (q (q (w 0xe2c5438fbd1402 0x286c67182e2848f 0x1a2441188170e16 0x1b0609086c0950f) (w 0x174c307821b1fc9 0x8c45e8800c9523 0x29ba118c05f00ca 0x7dc0f8800d140a)) (q (w 0x1c5638a88829533 0x8d249ac9350471 0x27e254dc30f04fe 0x181c4d949f980c6) (w 0x43449064aa586e6 0x2eec35d89751346 0x160a559c6990ace 0x46ca56fc5eb03d2)))) (q (q (q (w 0x6344794af78a2e 0x2be647a88f91176 0x441257dc43d23bd 0x79c1194afd83e2) (w 0x33bc28e854a960b 0x2c9e1c5812c8a97 0x10c12481f10479 0x98c1024b2d842a)) (q (w 0x185449b864c840b 0xdac3358b4e84c7 0x185429d83b11a6a 0x84c402464d97a6) (w 0x99417748058c2e 0x27940fe4265877a 0x1f463e8868883fb 0x345cf84451ff1))) (q (q (w 0xb9e02f806505ce 0x81c4fa80ff1691 0x11168258233001a 0x193a3b9c5d30ee5) (w 0x193e2ec85f1055e 0x163a1fec45f07f9 0x3bca4f2c5d903f2 0x2792598c5350fda)) (q (w 0x183259ad1850bde 0x132662289750992 0x9f2306c5cb1025 0x9f6307926d156a) (w 0x100a409c01d00d1 0x1bea4bad1531316 0x15c4201846d010e 0x14d43d58df71316))))) (q (q (q (q (w 0x11b60ef85cc810f 0x9247d882ab0779 0x1b3c36886a50c36 0x1bee3d589748b9b) (w 0x492461983290761 0x2cc43f684471486 0xca629a847d238e 0x471c36884471661)) (q (w 0xf121d8c53508fa 0x3a0c6cf497583ba 0x100a5a5ca43093e 0x100a08fc11f07d2) (w 0xfa64c587ab0152 0xd8421d8a1d0805 0x25d47ae8983064a 0xadc00f81dd0b02))) (q (q (w 0x1eae0eb928c8877 0x8d24c5c21500d1 0x2ce46554a1d965a 0x35f42e982b70f5e) (w 0x260c2014b2d8c1e 0x22560ee88949307 0x225c1de8afd1089 0x29c2014afd856e)) (q (w 0x29e0ee8bd517ae 0x225411a8a231eb9 0x288e2e982b712ea 0x7fa5a6c2d523fd) (w 0x32125a7c12101b2 0x2d3c0ff8b0901d2 0x2d960fb82f49613 0x2dae10c805d0465)))) (q (q (q (w 0x1bc25b6c1b12441 0xf441d34b778d02 0x1df4468834109d2 0x23221e8c68b1046) (w 0x3b144638b918002 0x2e566c888b69727 0x1942fb825f0479 0x177c0b38aa3001a)) (q (w 0x9140f8867d165e 0xac426a82871612 0x445341678252 0x3b141e84245914a) (w 0x232c45a88c7036e 0xdac19981c08563 0x1534286821f1c16 0x267c03082cd09d2))) (q (q (w 0x44841fd41c19042 0x231a584d06307a3 0x22d4762868b0382 0x2ddc45182b11196) (w 0x13a428541c19726 0xd0478742b181a2 0x142e0e088b51d8a 0xd0462a81131291)) (q (w 0xdb4106895f131a 0x23cc45d88f516e2 0x2064160850b11b2 0x208c3858ae90efa) (w 0x142e0e08ec50d12 0x8cc11d81f90bbd 0x2e4e5e486ca9293 0x19645cfccf113b9)))))) (q (q (q (q (q (w 0x252410383011f26 0x1f5c1488299133a 0x3a7c1b68f751962 0x2ba43be8681036e) (w 0x267c40b8a1b1046 0x456c762868b1042 0x23444678ec5142e 0x22d40e0850b118e)) (q (w 0x4243ae450b9196 0x1df40e4875d86da 0x2194762868b1046 0x1f5e45a81c10a16) (w 0x19a47588d9b096d 0x21aa368c6cf0da2 0x208c3be88bb0eba 0x22ec1d98ec50d06))) (q (q (w 0x7060e0850b0fae 0x142e15c80670479 0x2672247c48f119d 0x123c6b647d79916) (w 0x70431384e91a46 0x1a1c40c8941132a 0xbbc1e387a6891f 0x16762ec81f90b3a)) (q (w 0x1e9e2f083c713c9 0x125a247c1b7091d 0x16740588b010f4e 0x170427384e9091a) (w 0x1a1c40c8995091e 0x36cc11e41c18382 0x2cbc09c82a5143a 0x19f45e885d901ca)))) (q (q (q (w 0x28c4398413983f2 0x9cc14f874d0eaa 0x42cc83a87910892 0x1c2c3be81c90682) (w 0x286c40c89411046 0x1a2c410899f102e 0xc9e1938ecc891b 0x70645a81c1118d)) (q (w 0x2dc41b6820d1239 0x7060e088ca891f 0x16522cecb250299 0x9dc106842923ae) (w 0x1e45a4895f0806 0x3f140a6800d01fe 0x1f4441380b1017a 0x20648ff813517f6))) (q (q (w 0x1e6160882315d2 0x1e46ae84f30b29 0x413445182c124be 0x322405481d123fe) (w 0x2c464853511a2 0x2d8443e882315d2 0x3b143428bfb1032 0x169a03cc341119e)) (q (w 0x19643fe8f6907c6 0xbac279825718d6 0x2b5c7c583d705ca 0x1e443280c7058a) (w 0x286c411870b17f6 0x1a6c4688c55102e 0x1a1440c89410682 0x70445a88cf1d8a))))) (q (q (q (q (w 0x5360d7875c80f3 0x3940e88fc512e5 0x35745fa80ba84ef 0x2ee06586550ca2) (w 0x32e1438b1715cd 0x59c43e8c791145 0x1a0464480a904ee 0x232429a88b51d8a)) (q (w 0x34443b08f1087c7 0x233414c83671966 0x32c4ce83a715a6 0x1df440c88d100c2) (w 0x205c50d88230e4e 0x32e1c3887d0d06 0x1df40658ec11145 0xf8c43286831046))) (q (q (w 0x232445a80791d8a 0x32e46781c10016 0x22d4644827718d1 0x465417742778a6a) (w 0x31a458b8ad3119a 0x232445182872282 0x53446783330016 0x219434188230efa)) (q (w 0x22d446480cb04ee 0x3b140e0800b00f2 0x2d0c2014079918e 0x1b6c05483fd03a2) (w 0x2ec41f940cb8a6a 0x371479c83fd0ce2 0xd8c0df8ab084ef 0x1b44425887d229a)))) (q (q (q (w 0x431c43286750196 0xf8e29a86db0582 0x2fec1eb857f1af5 0x1a2c0638f8b1032) (w 0x9dc125912710ca 0x14d41f188a30aee 0x70403c86db0c4e 0x70400588c90682)) (q (w 0x139c634899c8497 0x110c0d1841d105a 0x100c33684631686 0x1b441fe83631662) (w 0x1e436d80a90196 0x32e0e085350496 0x100c2f9807b04d9 0x319436781f10d46))) (q (q (w 0xd6c29a86db0f7e 0x374006407b86c6 0x21f213bc2ef05f2 0xabc1c3899d00f6) (w 0xccc13b8c6880f7 0xa1c03081f100f6 0x70443288a30aee 0x1ee065824b00f2)) (q (w 0x1ec89385771145 0x219203cc0790382 0x208c3be807b829a 0x32c03c824b8d0e) (w 0x1e60e0800b1192 0x231a065c49105dd 0x378203cc8b500f2 0x81c11a41c18556)))))))) (q (q (q (q (q (q (q (w 0x348ff904684ef 0x2c9c360835b8252 0xf8e451887d039e 0xff6762801f0b56) (w 0xa4415582a10c75 0x1c464844438776 0x48c4af800d0332 0x19c02d814b01fe)) (q (w 0x73c6db884b056a 0x234443e84e901ae 0x208c57485ab1196 0xff43448821133e) (w 0x16e03c801f1d8a 0x1a0c465892f10c9 0x2c5c155816480e3 0x84c2ef82ef047a))) (q (q (w 0x450409581f721de 0x225c48b8a2117ee 0x35e5938681059a 0x3b1403c88a300e2) (w 0x3120b2c05b0152 0x348c65880b10ece 0x6c42a791bf0aa6 0x234443284e90212)) (q (w 0x25044ca80711196 0x1a0c410899f1032 0x3b1402d8165119e 0x373c286920e80b7) (w 0xe2c59381290356 0x1b7400f88a307c6 0x1c416086a680e3 0x1b7415b8581003e)))) (q (q (q (w 0x1c6465807900b6 0xe2c21c8805174d 0x31636e886110ba 0x219434a80251145) (w 0x1e402d80710c4e 0x15845d7405b9196 0x35a038c6df03ae 0x1a944e440d7a2a6)) (q (w 0x39fa0b2c6cf0782 0xccc23a816506c6 0x42bc339887c82cb 0x212c0d68e448333) (w 0x35c2368b1b1146 0x1bec432819900e2 0x16c03c86df1d8a 0x31c0b290c681af))) (q (q (w 0xa14409823282cb 0x11b41de8265189e 0x3384038835503e2 0x1e415b86df003e) (w 0x1eac5748e7280e3 0x1a0c160887d1046 0x20c43288a30b56 0x90c893807107d2)) (q (w 0x35c31382b71a6a 0x1e402d86df0a6a 0x73c52f405b918e 0x16c7628b9080e3) (w 0x1b040f38fa481af 0x2e41a488a305d2 0x1604274887d019a 0x170436e82b71196))))) (q (q (q (q (w 0x258c46540cd8002 0x31c3438819132a 0x35c46480cd10ca 0x336463805b00f2) (w 0x16c066807d1191 0x228c0888eba819b 0x8f457e81a300a6 0x21940fc867d17a6)) (q (w 0x232400085c109ce 0x16c06b82b70dba 0x231c03c80cd003e 0x1e62288d8680b7) (w 0xd9c1da83d1074d 0x1e43b783a506e2 0x32c4411877d1eea 0x1d0a066c821133e))) (q (q (w 0x41c0808ff31a3a 0x41c02c40d79966 0x34041758e710026 0x4e34288230e16) (w 0x7bc7cd8037150d 0x1bfc0808f1119ea 0x1cec00980b50186 0x444c3a387110e66)) (q (w 0x286c411872706ce 0x4e1398685102e 0x38c437c4199a436 0x2a3c40583d6835b) (w 0x1ccc0f787d4850b 0x1e4468a91131016 0x1df440c89410e16 0xa1406186871046)))) (q (q (q (w 0x1cc43a6829f08ae 0x267c86483a104e6 0x1c2c0e487911042 0x208c3be88191282) (w 0x3320f7c3410d0e 0xa1634380cd836e 0x1d2c14f42e991d6 0xa4c94f827308a6)) (q (w 0x1e4483a8d150742 0xbae5af8fd50f16 0x159c39683e71e51 0x2c464c8b2a86cf) (w 0xccc1a281f105de 0x143410f842d1c16 0x13a47ba854d0aa6 0x20644ca88230e4e))) (q (q (w 0x1841668821133e 0xe1e1a28386843f 0x87c34543a59106 0xed60f88a76843f) (w 0xd9e39e878906cd 0x2c421e0c0b11601 0x13d487083450176 0xf8e86188848177)) (q (w 0x16341e3866f0a25 0x17841f3c67d0b1e 0x304451c8c2687fb 0x74461244398d02) (w 0x2504587916e88a7 0x30a223ac4e9132a 0x1a1c3d68819078e 0x4a6a289c3450923)))))) (q (q (q (q (q (w 0x144535430d861a 0xb8458040518472 0x51c47242e18ee2 0xad4708457f91e6) (w 0x17ce00588c88b2b 0x1bf21fec33307f9 0x6b231dcb3f00f2 0x71c03c87970202)) (q (w 0xf0c15091fa8203 0x336422a41ad83ae 0x1a0c4118ae91f3e 0x106c23441c78582) (w 0x1d4049808904da 0x16ec1f7828c8113 0x22d2024c0490b72 0x93c55c4093850a))) (q (q (w 0x3a7c13883a10072 0x9b65b881b706da 0x2ba43be80931182 0x228c2cb86871046) (w 0x2e42049c8cb00b6 0x292449a42719f66 0x15ac196821b0252 0xa3643282858b9e)) (q (w 0x206406680d111f9 0x16c1468fb30d16 0x33604988b51196 0x3360668bf31169) (w 0x434600804f1269 0x86c2b585cf24ba 0x3ecc00082e88837 0x33445a88cb0836)))) (q (q (q (w 0x1642049c05b0126 0x30e46f9866305da 0x3fc645895e819b 0x15c457481fb019a) (w 0x228c34388651046 0x173c8f480930a6a 0x22aa066c05b0ad6 0xba6345881918aa)) (q (w 0x1672176cc551109 0x39bc17681d101c6 0x32242b891ff05d2 0x1c2c57488190a6a) (w 0x3ecc432868b1046 0x24c02d80cd11a2 0x33449e88a2819b 0x24c00588c9116a))) (q (q (w 0xa342e781d4819b 0x54a0eac0cd00b6 0x3224094828da3fe 0x244176886d03a2) (w 0x1a2c40c86730682 0xbb6094905285d3 0x14d417682e910e1 0x3d02174cfb30436)) (q (w 0x44040d78d0101ae 0x31c16288cd0ff2 0x1c9c385899505d2 0x1a2c41188190efa) (w 0x33402d81d51f66 0x2c46488b50126 0xac446540938126 0x2192066c6871032))))) (q (q (q (q (w 0x16c83088a3045a 0x33604988cb019a 0x22d206bc1b713a1 0x47a491440cd819a) (w 0x14d4734866704fa 0x17cc0eacd7d0db6 0x16c04985d3019a 0x1b4c25a81528127)) (q (w 0xeec1558229157a 0x16e42db8217174e 0x2db443240cd839e 0x7cc11a42178b82) (w 0x252c30d87e30556 0x19bc00680ff042e 0x416418a905f2326 0x86c7de8b27240e))) (q (q (w 0x24c02d88a30716 0x7d413b42179196 0x248c7f182298556 0x32bc01a42b186c6) (w 0x8a454540359642 0x29d2114c3631246 0x186c5d384430b2a 0x173c2b581cf019a)) (q (w 0xac634385cf0562 0x233456982e10121 0x31c01a409191a2 0x15bc158803590ca) (w 0x1c2c16085970122 0x1a1c40c89951046 0x212a048c8d109d2 0x186c5d385951b6e)))) (q (q (q (w 0x208c5748229019a 0x15ac3438821133e 0x170464085c9006a 0x13a446886a70122) (w 0xb04049805b0b2e 0x20644ca88230e16 0xd646582170d0e 0x2e42048c8251f79)) (q (w 0x13c08640cd8b82 0x86c1c583150122 0x228c0668fbd0cde 0x24601a809300b6) (w 0x24e446584651191 0xd40488687102e 0x1a5c28684a0806b 0x25044cf86ad0a92))) (q (q (w 0x13a434388191042 0x1ebc323844f0bc2 0x1b7430785d31196 0x24c02d8035056e) (w 0x1b7c5968086806b 0x3ef43358ba4810f 0xd42f988a30123 0x2192066c05b0126)) (q (w 0x208c3938ae902ca 0x1b7c29a80cd0d0e 0x24c01a85f3010e 0xb340ae403580b6) (w 0x159420f8c2c8127 0x7e433e858d0b22 0x228a066c56b0b9e 0x87c45a415d8126))))))) (q (q (q (w 0xe9445d4165850e 0x87e1c38888842f 0xbe410b81651182 0x3ecc0068a0510ca) (w 0x27c9038287061e 0x57445182cd0436 0x1a04378803500b6 0x17841e386f282bb)) (q (w 0x7e433e858d0b22 0xb3c17a41658ad6 0x19f43b985650492 0x174c2b58be303f2) (w 0x7dc54d8844842f 0xa1c2dc800d0cc2 0x228c166821b240e 0x16c0ae860f0ba6))) (q (q (w 0x173c0b2415d806a 0x39458c88cc82cb 0x178c63486b48453 0x20644a08229119a) (w 0x234412584e90d0e 0x13a401a805b02ca 0x8a6465815d116a 0x154a158c75710d5)) (q (w 0x32c474f851d0526 0x233449081b7202e 0x20844cf88230efa 0x1a1c40c894119a2) (w 0x13a40b2862709d2 0x8a40ae8035116a 0xaec8cb00b6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,6287846589451531618079919199920147),(2,25389360799403214108672004),(3,968391030826279047),(5,123703179010133),(9,11053765911272413338151499950368372456744523341840),(10,2040039),(12,2454411749613514542705138114723844),(15,12953264180),(17,9150598470540177629269),(18,106115153993840),(19,14020912671778255814701),(21,120960574595205),(22,604183958513249633632395526277),(24,28412966787176825094217735),(25,1697904891965546503),(26,1148534461332889653),(28,1396149973036736519),(29,16711688345),(30,2040033),(31,7674638256168252833927),(34,118211795296391),(35,2039904),(36,8560329705974398566543),(37,15436669071),(40,8560325187529149284488),(45,140203169316985),(48,100609676443681),(56,869281050014056581),(60,1585329197751590944),(61,1441235451762974775),(62,123709286195287),(63,8412670130558258044983),(64,1032535087911119563984965771324),(65,1013416031312355440),(66,34155954888306602816315445),(67,9408879932815282020505),(68,39881383598817348051967330852317307016),(69,62871743399174749788635270),(71,68009973514619386877108279),(72,9408879932815282020535),(73,1040449723704746036),(76,3468280650071422443539),(77,572009384579162156),(79,127008962437172),(81,8523427206779434082451),(82,954868684588482621),(83,77380144799407921796718745),(84,140203169374423),(85,1040432129505288244),(86,100067571884085),(87,7748474770410060284051),(92,4464548962834013659165),(93,517288686960484432227158532910509711613981),(95,391848905400557600),(98,77077913200354432481722392),(100,8458044610607422997860232032796716),(101,6936714435726596800540),(102,1080990919531593780),(104,15385039474368149200949),(105,29319550471423356597141528),(106,279805582444976163423791611929),(107,3578961117264472350740),(108,84122639949876),(110,86321663205428),(111,40711968403448759650195132458142703641),(112,117107988783156),(114,86321931657268),(116,84122639835188),(118,959350842464444468),(119,1711437683093839901),(121,117108525670452),(122,117107988668468),(123,702645114753835061),(125,1697926882198462509),(126,7822122130718134927413),(128,479137679490287409469591116224276784619524),(129,954863183070994486),(130,314473343563590142557753122836),(134,77077581330138584218648710),(135,3568500366626807825299474953578387378423349252),(138,314473343821889596685405290525),(139,66526963752985),(141,4169401057656674197557),(143,9445881510652964077758),(150,118210252169351),(151,9372062999814012846200),(153,136903627317395),(155,479133691420899604187727744184777600811014),(156,1085493414815014964),(159,93097618525725993520513029),(162,7933059324530891366535),(163,544997684231725141),(164,8560081973906408415381),(166,1441218405574565913),(171,15238051037011849756759),(174,77077286110168112769736789),(175,63140905945606634144033648414097358894),(176,69517920609798189512097878),(177,959372835784204340),(178,8523427152895108882484),(179,42374172997506639198433157716527751220),(180,1032515745098262440041779748917),(182,2039910),(184,38387564191836529467064349),(185,136904298405940),(186,11806335077677747380245),(188,1860040527677186103),(191,5172492350612421461391375919718549),(192,1711427238538682397),(194,743181909715222674),(195,105565801275548),(196,544741073306273501966554865717),(198,1148550411634532545),(200,124826092151012864009969687),(201,69827109331029),(203,3763356488860174434308),(204,239463482126561127368558914609962125025372405718319129),(206,1720444884764966935),(207,105565935550637),(208,572010485164523552),(211,123155772473377),(214,1153045212618539165),(224,9445881489759759900832),(226,4685981958109330374681),(227,20106683061890598924688727867601920004),(229,4686017983608686911505),(234,9408924972660920426711),(247,36574138564428336887930905),(248,11611185204),(251,11074052148),(252,15369281588),(254,9408924951216685023285),(255,9002875899714097807412),(256,819740898182479925),(257,105563585749045),(258,1026924629963341877),(260,11437260579116543033351),(264,1080995317645107374),(267,1085494519158964276),(271,594258371428564028665679585305),(272,38386863053417298511790102),(274,85770430586933),(277,4685981958109330317337),(278,1148550411634270361),(280,1099006412451815476),(287,93090977751907603291717638),(288,220455974060076),(290,7896161326732369788982),(291,9408879926766491590809),(293,83571004416055),(294,11363464595622852960301),(296,14020966714974589665325),(300,13134550210372348387373),(302,6715299459798464634904),(305,77380661380308927027732656),(306,77380661164111953040408628),(307,38387564200849228427862041),(309,130306155094188),(310,96725503009916526566760501),(311,5152326320672602221470503928127494),(312,1080989269256773717),(315,127555161325607),(318,633902378396466153429483135184),(319,12819341489),(320,72543961761470703555387444),(321,53174312759680156535453295225940221984),(322,1040457422433869977),(323,118209782014004),(325,14227873885),(326,87971199107218),(327,85771571437601),(329,277325772619590373231521382449),(334,15089724909611687182352),(339,1153027619761135761),(340,7221340040619295027379512805720073),(342,4685855836428371886109),(344,8264825958692135903287),(345,572023680109650005),(349,38387490413872933992087596),(350,9372026958920956649616),(356,8458527445913092890311299235749908),(357,1842018978516606982),(358,12282388532),(359,12550823988),(360,12013690932),(363,9003029034749436321939),(364,71333560125763489279221905),(365,2721017623845237218512078685373925843878969397),(366,21103786600412696970201225015891206183),(367,29319587432452852163985428),(371,1035946124077375625),(373,34714589253376493088098267488225553781652982243360),(375,103365100077108),(376,1098981675118133300),(377,1098981675118002228),(378,1098976176620339252),(379,9002857882567748780084),(380,95118292983860),(383,572023677492101145),(389,8191322751510859112615),(390,7047507517102942773384),(398,1396149423549374486),(399,13134550211474074664996),(400,124826276821139776546201682),(401,130870721258093759498174490),(403,7220837431825299726623496554782752),(404,633902377621630835392586981428),(406,8560329705974398378119),(407,1144030861705674849),(408,77077913200374231879483552),(410,19647332230744382502076436),(415,391848905400557597),(422,19345063877848428137775132),(423,33854018585813373099032620),(424,1697926885017354265),(425,8449599697538193727694),(426,106115557072948),(427,58337644372797387545436185),(429,64986515033279558147260550),(430,1013430326977044532),(432,851282595698409525),(435,36907343527858081878402073304857303162312657731609),(437,9445881518349881163991),(444,38385719337267581029810204),(450,572023679639846937),(451,4464580486932564516889),(452,51510039216220198906672293369675448341),(454,77380661420850671200747726),(457,77077839584536922911359158),(459,1144019321397625006),(461,13245334264205454123073),(462,53175367061162214819954161126564052998),(468,7707617740913359700087078841131054),(470,136903559790678),(471,8449599695888791928980),(472,77380661330765482836009150),(473,123155503390753),(474,1085495065156059188),(475,9150598488138068394000),(480,671102872180236373),(485,1085495068914647213),(488,34155475169369098644045873),(489,1031448024021835862),(491,1878060422603907092),(497,11806943113657771892791),(499,6896603643066257636832965005320244),(500,9408875429215654650009),(502,999917328669024391),(506,5172583969359257645680422563233926),(507,869295345343234214),(509,224306412503116),(510,6896593738636850556526258238758964),(511,594278926820155492881434476677),(515,4464548961734501834777),(516,13909394532861330915405),(517,14021110830164813267021),(519,208915397189701),(521,703177750449056501326776868884),(525,1148544913942167735),(528,81917106159640),(529,130307430523052),(530,9150404801462549807201),(531,1098981673440272436),(535,210015244394575),(536,38387564200851428122263638),(537,33854018585800178959499308),(538,1860056472005304399),(540,63142893871846742555610908871979876437),(541,633902378027459203913343221913),(543,1153045214430617760),(544,1044962122311278799),(546,51511946082145930707019894731108180021),(548,1711421190822133792),(550,69827109290044),(553,1013396238089912372),(554,4464580493528963162132),(555,1585320400316006417),(558,831929559901757939104627564577),(560,38387564200851427786670145),(566,9445881507352281227316),(570,1878054376632188948),(573,14757823148216879308818),(575,117112150016204),(577,136904298946775),(579,572016530666463257),(580,633901168695811224612172939479),(582,20106845323645123154982397368168816656),(583,53175408140975964663274613804951314450),(584,70126146885091116624551996),(585,126451958227045),(586,2190757759856118276640972260999188),(588,1697926886628008001),(590,120960574849172),(593,1022438075987951764),(594,1130537661654278292),(596,108202919607636519708975187),(597,2039908),(598,124825760307802113252712527),(600,1540298698364862486),(608,9150598488138068787264),(609,67078330220604),(610,93394205583216460339593269),(612,487305287226166384151074513448677029658668),(614,4686017992406525075511),(615,1711429986982141981),(616,1531277205459083332),(617,1148554810285105371),(618,968374536943902772),(621,111225344855152483302383633),(623,3579078225696647258134),(627,126459139006569),(629,1121518367436087502),(631,12987016787980898795549),(636,1711437684973281372),(638,11363685274753373151252),(639,1098998719897116820),(642,13208377720165559361615),(645,1085495064552218769),(649,574473395282666427388329992221),(653,14020912674527034843156),(664,7785350241959946649652),(670,981901830580838533),(671,1144037465621504206),(672,38387564200851428122214485),(675,4685981958111746572348),(677,267919560943494719489967352392084668777455649122467844),(679,12987016787981905813536),(685,8302034749398522765457),(686,990909030104014900),(687,29319919527919614054105110),(688,106115556941876),(689,9445818456958974992544),(690,73753035317191154599231637),(692,213861857525859),(696,1040453574142926980),(697,100065759912069),(698,6936836650514047664979981656702980),(699,9408924968811555643564),(700,100617327526020),(702,38387269043919255486504992),(703,69521499733023047719583829),(704,9445881489758954430617),(706,8191322743262508384308),(707,77380624270623806024188077),(709,71335183677961896652873934),(711,1062977070777794724),(713,8707894651364685938852),(714,869299194304897169),(716,9002970490149544894533),(721,123705863905344),(725,544992735221162013),(727,224854490456110),(728,7933059321779763331124),(729,5071206587893929989214439466221718),(730,77078245408419438105444486),(734,114855812122218960081862708),(742,77380661335267431719354420),(744,1441187618577842201),(746,4686017990757257240601),(747,136905372770529),(758,940944446607983952301572661292),(761,123709420413013),(763,103364361756724),(766,71282143441296294335518267652475895826),(767,108203030288100962167349295),(772,136904298897601),(773,945896811412547764048678862926),(774,77380144857963515462033613),(776,77078245412924138787963070),(777,8892375605650314879142),(783,9002812832822210338877),(784,9408924972660920164535),(785,1144046262788145343),(786,38387896246749454301323311),(789,8523364151434700537988),(791,13909417044809133572149),(795,7859258815441166639156),(796,4686017992406927769704),(797,32156492790610382073394504366302785299527103561732),(798,13577312602188096577573),(799,4686022487209253724189),(801,136896043286552),(804,2843673084231277879875737732210440575558779012),(805,314466089639638480372145266710),(806,633902378027481723011931316276),(807,1153054011127627949),(814,1927607717301207090),(825,5704687645),(828,4685981958111478120480),(830,16443547700),(831,16443416628),(838,547233879785268492816664821893),(839,38387564200851427920617501),(845,208913316880444),(846,631419243840446817494164095028),(848,4685968444562810036279),(851,116558701961266),(852,9371648620262064889941),(853,16712081621),(857,968374535937269908),(863,126038375674395365970059324),(864,1148524020133732499),(865,508960090045915161),(872,9445881510103007027390),(874,1098981675117879348),(880,255041339906525182220868722709),(881,4685981962510329921594),(890,1396185707164516377),(891,216055242866692),(892,218254266122244),(895,222652312633348),(896,224851335888900),(897,27203708975702417130758148),(898,695753435497298990399475621908),(899,414377898989232148),(900,187473981046844),(901,3547445),(902,4685909891720541683777),(905,210015244378183),(906,554644290392720721813535465492),(907,2400525),(908,56826403581734853130793640006887981060),(909,55313042265361691200700503),(910,8855121764102300934165),(913,13909417049207180025878),(914,124826276857168573766492182),(915,3547417),(916,3547421),(917,959367336481202321),(918,886449697400281292996817920007),(920,14500528005600076218412),(922,31133160660864922755940356),(923,7896161326732369723446),(924,572023677492060185),(925,3252519),(927,1044961019443855493),(928,19042574141505591390339090),(929,217707194990636),(930,6287802010311564384735479185162244),(931,222105241501740),(932,224854020571180),(935,119687788505281716136804385),(936,1013428127953821748),(937,3320792278522472734724),(939,66524816007193),(940,69827109462103),(941,604168541830983634356594769972),(942,11806461178466844016665),(943,508960089374687264),(944,125350030385157),(945,73751559406502079957729332),(947,1032486727188765481096786386996),(949,549492487161815069),(950,38387859393794253418922068),(951,222657145061452),(953,132506655146159),(956,1396151622304055321),(958,3547457),(959,138001326964788),(960,1040449725718257716),(961,3252549),(962,104465886789684),(965,436900847008841760),(966,14647120165776485146642),(967,1013427027905290373),(968,940931155286197499954991570976),(969,218259904036963),(970,126035018123768025208995866),(971,217709342736460),(972,3318097),(973,572004986935320601),(974,1878068121400131634),(975,1896082519909613618),(976,9408911456361728368806),(978,574474002033391397287658709164),(980,9003038045795303719044),(983,77077913376038258994585776),(984,193520556793888),(985,572016532612694076),(986,1945605622263676948),(987,208915732987996),(988,572023676820955181),(989,4501491989479633952793),(990,314473646385444452012183388222),(991,1148550411231813822),(992,1044961022799544372),(993,4464580488029660192788),(994,4464580475937112850464),(995,1085495066498482312),(996,8227797349361487675424),(997,4686017987456105054240),(1000,4464580473187998277668),(1001,279807093712985204193264795680),(1003,6715159835564155830304),(1005,38386863053417298377515028),(1006,1396163717603188786),(1007,1044962122311188663),(1009,77078024029469556937703596),(1010,3449189),(1011,4169428086949341995044),(1012,15200626082875104337956),(1013,1121514519011033236),(1014,1148541614467727495),(1016,3449191),(1017,127006345191574),(1018,72846340889406145347920008),(1023,55011880726109111991148598),(1025,3136216726102398369804),(1027,3481969),(1028,87971199107205),(1029,33853944789819433645621292),(1030,4685909891718998056985),(1031,69824827285557),(1032,4685981958111746293808),(1034,860291444220592181),(1037,70126147029221699809189941),(1038,9408969986661927780404),(1043,4464580473187998277652),(1045,1711434936194211932),(1046,1085493419445878836),(1051,207274786914364),(1052,36573991008492344945680437),(1055,14020011938111033974837),(1058,1098981675453677620),(1059,9445881514498905792647),(1060,69825498357789),(1063,8892375604549931081892),(1064,1085493419378843841),(1069,104465887019143),(1071,1121499673590530100),(1083,4685855845774891655188),(1095,1085494518219284663),(1096,12986944723789992697881),(1097,1157548813655220406),(1098,1013427027100229785),(1099,106115557154868),(1100,1148550409083920537),(1101,1013427027099984005),(1102,959367336682528904),(1103,103915527053364),(1159,2398346975800010784797),(1160,1121496923536261172),(1161,140754200363060),(1162,9445818439363969941556),(1164,210015244501054),(1165,210015244501047),(1167,1315106069726666773),(1168,229254953082957),(1169,140200686117036),(1170,945896811412502722554310058062),(1171,9408852908468268966041),(1172,3416421),(1173,34156213174254881670037540),(1174,292766415063351318),(1176,1031445275242340485),(1177,31133566534275487368650777),(1178,1044935730005196936),(1179,1153061706769506511),(1180,3383639),(1181,3383607),(1183,210015244525623),(1184,3416445),(1185,93697654667361212768378933),(1186,4501491996077509541920),(1187,4501460470880117825568),(1190,10330568524683647590420),(1191,1022603457747123634779745738814),(1192,4685864854623413837849),(1193,69827109331009),(1194,1540284404982276118),(1195,959382182505422900),(1196,14094708658023879335961),(1197,8523538487),(1198,1540282755446104086),(1199,1396149973036736534),(1200,1396163717401862197),(1201,1531277205459083284),(1202,3383679),(1203,3137917),(1204,7895909094915056517173),(1205,968391031027605556),(1206,69824827531319),(1207,819708464334544961),(1208,1098976177224319028),(1210,9445746381770938777753),(1211,115457101710104355632791596),(1212,572023678968537113),(1213,1697926885352677429),(1214,8449577176787116400692),(1215,26297272838396777641328665),(1216,314473344117069035308554108988),(1217,77380144799409572406739104),(1218,38387896273767753061204000),(1219,4685981954812272091156),(1220,8486470664937018941593),(1221,6457112610508662448260),(1222,11806425149670294986797),(1223,3121461),(1224,108211478896886720404004943),(1225,3210026235790281318420),(1226,3416405),(1227,3579091736499086163988),(1228,69827109421148),(1229,2891897),(1230,4464580475937247166496),(1231,3514721),(1232,100617059221556),(1233,210015244632158),(1234,3449173),(1235,210015244525627),(1236,963886877013344311),(1237,3407993),(1238,2531449),(1239,87971199107217),(1240,17181909044),(1241,210015244632126),(1242,4686017983609290891319),(1243,1720444882952658999),(1244,1031422181135917108),(1245,2629753),(1246,9445881489759424348320),(1247,38386973832963681350451225),(1248,1062976521022120100),(1249,19647332212727234408218646),(1250,124807187562548),(1251,14093884491596093440062),(1253,1396198906136027189),(1254,314473646274561299195126587417),(1255,1098999269652930707),(1256,2398346975800010735636),(1257,117108257234996),(1258,77078208447370699675721881),(1259,314473646385435442613838397520),(1260,604184562939365055085472792724),(1261,9150274193224595308596),(1262,3320765255823988736044),(1263,124805576818740),(1264,959367336212602932),(1265,16712114228),(1266,1085497267937902644),(1267,1098981673708707892),(1268,117110606028852),(1269,12987016787981905371153),(1270,75264192528650248245362841),(1271,544988884782784537),(1272,1121517267924459668),(1273,1148524020133937302),(1274,117108257243269),(1275,1098981675453546548),(1276,1085495064552153221),(1277,3416373),(1278,564567156693471044645457993780),(1279,8855464059666629992472),(1280,1148524020133732487),(1281,15385093521413042307140),(1282,140200551833772),(1283,125358620958772),(1284,3514709),(1285,544971293200916497),(1286,527399030911047930188531163189),(1287,1035946126090616966),(1288,2676403881953454851575659067593010280342659101),(1289,7932955736241568268423),(1290,4464580475937247166512),(1292,9003096603039176081581),(1293,3383655),(1295,116010759012502),(1296,9408807857626910064692),(1297,5192925804921088642680633773293721),(1298,4685981958111746310192),(1299,1031422181471461428),(1300,72846562326919316090921136),(1301,572023679639543833),(1302,959364588843016244),(1303,1121517267924459716),(1305,968358042658717828),(1306,118207768879236),(1307,6288309625574591244827885333299220),(1308,963875883843239997),(1309,85837312131222542831747084),(1310,117107921674292),(1311,100615582834820),(1312,959372834509135924),(1313,117107988676660),(1314,1098996520873697413),(1315,549485887474802717),(1316,8523364136589280223366),(1317,9371905356780463620148),(1318,8449631224934608576665),(1319,210015244443713),(1320,3121463),(1321,1261043633482833928),(1322,1873550777474801729),(1323,1711434936193818669),(1324,86321931657350),(1325,4501514516274065588301),(1326,572007734573498400),(1328,16712007893),(1329,87971467567254),(1330,38387564223371075929227312),(1331,33854018585810625662386222),(1332,3449175),(1333,8560325178182092259462),(1334,1724930340168548422),(1335,104465886666804),(1336,1076457079710187656),(1337,69827109330999),(1338,131951059804241),(1340,4501442454832206544928),(1341,4501442453731889610784),(1342,572023679975170101),(1343,1387141674270367780),(1344,3689754181594427990020),(1345,1085494516071661704),(1346,990910129816969268),(1348,1031442526463230085),(1349,1396149973036736550),(1350,1031424931592904756),(1351,169328750534676),(1352,1148550411634270358),(1353,38386973855493776128573462),(1354,127008962683013),(1355,869295345074798742),(1356,1148518521367576628),(1357,8560140531148065652900),(1358,208915732856892),(1359,131400163336247),(1360,3984933619668022165536),(1361,968358592548855860),(1362,1720444883556638767),(1363,106390158035981836829073433),(1364,17181909221),(1365,1080989267109191734),(1366,29318849472630556088049689),(1367,32945590051500394952376348),(1369,63477898215836046079449322656922812460),(1370,9445818464106941382829),(1371,841829452995846767745450549254),(1373,1031422181739896884),(1375,4501491978483175751712),(1376,1711434936193916973),(1377,945901049773382146248086618167),(1378,66498779337642040034902068),(1379,123709756727446),(1380,896316941429547060),(1381,4949482416688577839806934749454356),(1382,84122639843380),(1383,77380144830940264873164911),(1384,77380144857964065150337196),(1385,16107995245),(1386,9003029041897000100018),(1387,414377899324776473),(1388,959364588171894836),(1389,15503515702),(1390,4686017987456105152544),(1391,13134550210374361587757),(1392,16712007732),(1393,2040037),(1394,38387896287281850947977286),(1395,125906363514932),(1396,3547447),(1397,13909417044809133514805),(1398,1098996520874180756),(1399,124807187431476),(1400,990910129816936500),(1401,208923115077724),(1402,968361891083739188),(1403,103367843513969610435272711),(1404,67707778565886061436469312),(1405,9445818463005751959728),(1407,1031424930250530868),(1408,544994935049986068),(1409,486439342995562516),(1410,96768164429861),(1411,34155954870289456265691158),(1412,6490650876937184922515829558820889),(1413,38386973832974677137874969),(1414,508957339790188576),(1417,1878054376632254524),(1418,1842001386330562566),(1419,86321663098932),(1420,5460781243502124826676),(1422,572023677492043805),(1423,9372044968368912105524),(1425,1261055728781828116),(1427,1148536115432972423),(1428,1878051627853185044),(1429,5608481308422950846488),(1430,9445881516150925041857),(1431,783716505653289012),(1432,9408875429215654789326),(1433,76773504862999852174000156),(1434,72846230222468997331918900),(1435,9003056068993060732965),(1436,9445818464106941358256),(1437,136905573802110),(1438,227806659927586938473215590408),(1439,1396146124410372121),(1440,959370086669557812),(1442,1387199404939075637),(1443,1103508367442895054),(1444,1396146124611698710),(1445,73752776990707732131659828),(1446,100617327681673),(1447,9002875899714299125812),(1448,4464580490780519866404),(1449,4685887361626099081248),(1450,229256362557532),(1451,572004985794428960),(1452,84629271732816998652125189),(1453,2398355982999265525792),(1454,118211593625623),(1455,1585320400987488321),(1457,29319919505397767626555414),(1458,1098976175546474548),(1459,9224471039422963835027),(1460,1711427238203236381),(1461,824255499839086727),(1463,29319587441460051418726420),(1464,1396151622304178214),(1465,84122572750881),(1466,124825649627337670323806215),(1467,1157557060663509113),(1468,1044961021926613044),(1469,6715317487940734992405),(1470,1531271707766267929),(1471,6896623449200081049625321626312724),(1472,14093884496544566927454),(1473,1531270608053313556),(1474,66524816007197),(1475,1396163717200535605),(1476,17181909205),(1477,136905574195425),(1478,5756068781163868618805),(1479,33854018585804027250196524),(1481,77380661366792627164446772),(1482,7896161332229927927872),(1483,136904298733620),(1484,3121509),(1485,1040455223410835663),(1486,224308895670348),(1487,3992312525391659499750099943870906355778158624),(1488,968374535333134468),(1489,544988887534706720),(1491,106115557081245),(1492,15237582629110666403887),(1494,933433086857085603257308643353),(1496,109413689344135),(1497,75264044945690457300566068),(1498,4949472508331969946483559767244853),(1499,1148524020133584948),(1500,8892375604550803234868),(1501,38387490413869084560539692),(1502,4169455102501000265774),(1503,9224412494277075681458),(1505,4685981958111746293798),(1506,1031441424602669108),(1507,210015244443703),(1508,137999716352052),(1509,9445602261084499345565),(1510,1878068120661958733),(1511,1076464776828543126),(1512,1098968479300739124),(1513,1148550409083945012),(1516,116009483796532),(1517,1098978924325543988),(1518,959367336950964276),(1520,100617259835415),(1521,1085494519158644788),(1522,116556286443604),(1523,1032555938708523820471909261365),(1524,572023680109609020),(1526,4464580491881843572791),(1527,4686017987457447329821),(1528,4464580491881843671062),(1532,572023680109625406),(1534,8855473099851636269140),(1535,1035945576267300947),(1536,1044962122310688903),(1537,544982286102372374),(1539,14093884496544566591535),(1540,122604070314046),(1544,9150598488138068492316),(1546,572023680378142780),(1548,1098968478964416563),(1549,210015244501039),(1550,1153045206041075745),(1551,1144019871287713966),(1552,572004987136647197),(1557,9002970472558433034292),(1560,13208364209916567396390),(1563,1387144423049437204),(1565,27918278760),(1566,117659959222405),(1568,9150233644883486449689),(1569,3579082729298153701401),(1571,103373488217656165558485017),(1573,299607182058763219455162302508),(1575,954848893111279751),(1576,1085494519158972589),(1577,348486532179303863009700365860517181898776),(1578,126034686127415642110304309),(1579,487303127007546920679568019529408759341100),(1581,1085494519158989007),(1582,1044931882184392756),(1583,279804977649934889141087371296),(1584,572023677492002848),(1585,819740898450972726),(1587,1035913683047817277),(1588,10469515325),(1590,210015244443710),(1592,87971199107207),(1593,139650191073343),(1594,1396163717603188789),(1595,93700606277005852296093749),(1597,1148550411634614487),(1598,4686017986356593483829),(1599,8855464076159304409142),(1600,125352446664809),(1603,1148550411231920335),(1604,1148541614467260563),(1605,12214345791),(1610,15054254594134580666449),(1611,15385071003414905454628),(1615,1837530776884428881),(1619,4685909895569302077472),(1620,1396163717401862163),(1622,129661980063560699528552469),(1624,1585320401255964704),(1625,1261054627055607827),(1626,140202699579596),(1628,27808430076882417256439828),(1631,8855464081656862548032),(1632,12987016787981905797152),(1633,210015244501051),(1634,1396149973036711961),(1636,1711437684973281340),(1638,15302434957),(1640,208913383825467),(1641,208913383776285),(1642,118209782145156),(1643,1720444884831576111),(1645,4132476041012858945552),(1646,25390246427770735405735942),(1647,93997672215712058747043860),(1648,9408924967160811806772),(1650,544994935452770372),(1652,13208337187768912715823),(1653,3088741),(1656,886471457437845056170932953120),(1657,544953148775759880),(1658,4464580457792821968904),(1659,4685909891719199383577),(1660,1396185707164614681),(1661,13134568226422474448964),(1663,13134550210374026240036),(1667,9003002018100078477460),(1668,115465402853049207104331808),(1669,14021128834667986165805),(1670,1441221704109482016),(1673,108312969494662),(1674,175926223003680),(1678,175926222905361),(1680,73752740119739232385466516),(1682,33853944789827131569438764),(1683,1040437629076996246),(1684,13134590744420476813348),(1687,208919893893212),(1688,1148548762098712766),(1689,14094852834786821201945),(1690,1148550411030372524),(1692,1585336894332993561),(1694,4501473983878291660877),(1696,9003038045797384093828),(1698,4685909894469454888992),(1699,572010485164507168),(1700,9002993009801110864020),(1701,59485184133954048623355364925325557804),(1703,1585320401457291296),(1704,1585320401457127453),(1710,11437445232199360462895),(1712,208914457829467),(1715,9408924972660719100111),(1717,140204444647665),(1718,544988887534764064),(1720,886461786031288140784654999584),(1723,130307430326404),(1724,1013427027301343385),(1726,1148550411634614491),(1728,235303676510300),(1729,2619698896935045136423),(1732,104465887019183),(1734,139653010940109),(1735,959354692097482888),(1737,194071923400805),(1740,1711434935858372661),(1742,140204444491991),(1744,123709890928846),(1745,9003024534998502457540),(1746,15906668685),(1747,4501491996077509025817),(1748,436896998315532343),(1750,4685981958111746310204),(1751,140204444647649),(1752,1121513419298078868),(1753,84122438541446),(1754,15385156571807825543213),(1757,8855464099249048592480),(1759,29319919527919614859411478),(1763,4464580493531580465181),(1768,544983388030165045),(1769,968382783818088601),(1770,17114800369),(1773,8486470664936548933766),(1778,968361891083649159),(1779,5571353610007513546817),(1781,4464580493531446640672),(1783,87971199090823),(1784,29319919527919613383016470),(1789,32644576221330385949614105),(1790,6491133728864293958900754025783321),(1791,140204444623077),(1792,118211795796118),(1793,299610809352780450746820124697),(1794,38387896215219308503482400),(1795,14093884491595489370191),(1797,9445881505702342967468),(1798,572023680378142812),(1802,12618716914054838526007),(1803,9371490978331517165623),(1805,1040449725718257799),(1806,13134590746619634556964),(1808,436899197472735254),(1809,1540282755446259737),(1810,69827109437502),(1811,3431477246563149266988),(1812,12617964804669589348377),(1815,4464404830053214715926),(1817,544969643463712790),(1821,8560329707621518287023),(1822,1098999269653364869),(1823,1121517267790217349),(1824,87971467567237),(1825,1585320400517308441),(1826,4464580470437675474964),(1827,4686017989657745596445),(1828,1261037034668236822),(1832,12544222866020157857817),(1834,572024229395660865),(1835,1585329197751713809),(1836,136905372795105),(1839,3375225),(1842,1540300898193563673),(1844,9445881521099398504670),(1847,11363577191111229612061),(1848,544953148775776276),(1853,118211594543254),(1854,76775645027646455489609894),(1855,1396149973036736537),(1857,1098995421161300116),(1858,1148544913002610895),(1859,1148536116775346326),(1861,1585336894333091865),(1863,702645110995329048),(1866,572023676820955161),(1868,1031448024021835924),(1869,122060220809351),(1871,1441205211435032624),(1872,1013431426824708302),(1873,118211594215559),(1874,1720444884228038750),(1875,14093884491596093464663),(1877,12987016787982039588881),(1878,1387138925356883988),(1881,15385134050509878386741),(1882,11806208975238779346969),(1884,572023680713678910),(1885,544953148775776264),(1887,1441221704109490201),(1889,4464580488032076357682),(1890,131956831363177),(1893,5172633488774476053746941877870742),(1894,544971293066657824),(1895,4464404832802060869649),(1897,9003056070092773687460),(1899,11806488200064943972400),(1900,71334445664062866655125668),(1901,9445746397715199697049),(1902,11437553318590417354774),(1903,11437553318590417379350),(1904,131957301805245),(1905,122060489285767),(1909,9187469458837173674137),(1910,1387138925356883993),(1912,3579082729298288107545),(1914,131947905556497),(1919,1441187619047645216),(1921,572023680109568065),(1922,4685981957011295182908),(1925,108312164221061),(1932,1860038328989442086),(1934,707149264137109638),(1935,1144046262788145329),(1939,4685959436814605000736),(1941,127008962560183),(1943,4685968444013859741728),(1944,7822239195717184176153),(1947,3468379734762796032020),(1948,999917328065290393),(1949,1878051625705553965),(1950,1008854150991585302),(1951,14462751817976295047214),(1952,4464580457792821968916),(1953,549492487161913373),(1956,544992733879058461),(1958,9408884439714383716527),(1959,1441187619047645213),(1960,72846082459332233862955144),(1961,968374535937269895),(1964,4686022490505305563183),(1965,1153045212618481821),(1966,9445746381771072995481),(1967,1148554810553598177),(1968,1720444884026662999),(1972,34156250045217882449068076),(1977,8560325178182897877156),(1981,1387155418165714973),(1982,16712081601),(1984,188022595969049),(1985,66498779337639291457347732),(1986,8449622212787215507604),(1988,13208413752811003355174),(1994,26296165952668867930267652),(1996,10330568524683177787400),(1998,1540282755445891091),(2003,1031445275242373253),(2004,9408852908469007163545),(2006,1013416029299310728),(2007,3984933613069609992221),(2008,106115557081140),(2009,131956697145449),(2011,69827109249079),(2012,572023680109625399),(2013,572023680109568055),(2014,1148544911525994674),(2018,8191322730618124664967),(2019,14094852773213029195801),(2021,115457101791187840623108118),(2022,38386900045993434497392686),(2023,38387564191824435174891568),(2025,1261055728781828104),(2026,1585320401457225760),(2027,1711437683563700277),(2029,69218862224589580804358277),(2030,3763342978061292322820),(2031,69825498456124),(2032,140200014872726),(2036,130857387729079),(2037,96768030212135),(2038,9150287705672744869909),(2039,628946386297930151885222052014),(2041,81073589989720068),(2043,106115691372721),(2044,122060220588179),(2048,208923115626623),(2049,999917329071923353),(2050,32946770778245046251143196),(2051,8191322755906690662532),(2052,707149264069992584),(2053,113945944521174806136946767),(2054,1044962122311327879),(2055,11363649248705133297709),(2058,9408965508355497320620),(2061,1540300897388216345),(2062,1071983720075411639),(2063,117661570228361),(2064,9445746397715535241373),(2067,3763541157889266212870),(2068,16712081633),(2069,968374537145335961),(2071,1720444884228038718),(2079,28715419661567709145317420),(2080,38387564200831634429632560),(2081,103367843486942513972305945),(2085,968391028141875336),(2086,968374535937269896),(2087,436896998315261972),(2091,13134550210374361653293),(2092,968378385771577497),(2093,33551012250551835888664620),(2095,134702926586022),(2096,436895897461628953),(2097,792310944914534286517384642585),(2098,3320765255824458620974),(2099,13909417055257715580957),(2100,1121518367771648213),(2103,16174760113),(2104,544971293066657809),(2105,126457663250599),(2106,544971292596895776),(2110,1261055727976554521),(2111,1153061707239350462),(2112,69825498456117),(2116,959372834039341206),(2117,4685896380920317272089),(2120,77378373619194486019907685),(2121,421967249968925371922678417641454482661380),(2124,14093884496543895789647),(2127,116558702321757),(2129,959350843269857414),(2131,10201260055),(2132,208914457518133),(2135,140202833617053),(2137,11806353092076257058841),(2138,12987016787982039916561),(2139,4685981957011630907447),(2141,3763397025106856566790),(2142,1441256888481579040),(2143,62642344035143504190247107892770881580),(2144,1819524072808636460),(2146,13208422760010325221414),(2149,1860039978256965687),(2151,544988887064780855),(2154,116561924366473),(2155,6490611260739975555614857920610321),(2156,63473212966839713197272094643673579564),(2159,1013398437112578076),(2160,1711434934314868765),(2163,30829932937645752548663300),(2164,14094852773211485651023),(2167,103363288014900),(2168,1711434935388610605),(2171,15385007946422381330458),(2173,14093884496544365289527),(2177,945897415875457571913424764975),(2178,106115691372716),(2179,869295345343234198),(2182,10330469431197724491796),(2183,1720444882952626235),(2186,9445881521099398504638),(2187,9445881521098123124919),(2194,544971293200875537),(2196,124807321936022),(2197,869283249036984348),(2200,1008892084881170517),(2201,9371981942711529709673),(2203,1157565304919687264),(2206,1121520015226888349),(2208,125906699345972),(2210,1040449725516685447),(2212,9445881489758954455197),(2213,16711688304),(2216,1711427238203236405),(2217,9445881515601102069975),(2222,8782530966036362604872121761021958),(2224,123705595469974),(2225,1585320400987529281),(2226,8486529178192438960152),(2227,139644486819893),(2228,13134824936549372452965),(2232,125358352932996),(2233,4685909891720541372436),(2235,9371630584422273048600),(2237,117108525670534),(2240,103374594981762691779411975),(2241,74961813396165574542417945),(2242,1031444175731146949),(2243,1396151622304178201),(2245,1540300897656692758),(2246,117108257235078),(2247,959350843269759108),(2248,30829932951165349268873222),(2252,139650796011693),(2253,9371959417022582866041),(2255,8486515701484524347494),(2258,8301998720048258031644),(2259,1720444884026638383),(2260,824242854381551748),(2261,963870386218524806),(2263,104465886683271),(2264,117108727029910),(2266,4464580475936777347101),(2268,702640713217089569),(2269,100617260679231),(2271,4464580493526949871636),(2274,549505681502937148),(2275,122060220833990),(2276,8486515702030119624841),(2277,633898146602546534286789836975),(2288,1720444884832100399),(2292,9408884439714182652111),(2293,36574175471424533738987549),(2294,1261025489527685125),(2297,122060220711091),(2302,963853893275656326),(2303,10268852361),(2305,572023680512360510),(2307,118209782268051),(2312,126457864577158),(2313,9371972933319761895556),(2314,572023680512360542),(2316,1148541614467752086),(2317,11806425149670160539665),(2324,1085491219885859022),(2327,140204444393665),(2333,1148522921024938140),(2344,121510330744989),(2345,1013427027972497541),(2348,1396220891536728086),(2351,544971292731154468),(2352,9187564039927511089359),(2355,9371905340287721914396),(2356,98417364869254),(2359,9445818459157528420528),(2361,123160135065756),(2362,206716307120229),(2363,572003886282571805),(2364,32643395485580735895830550),(2365,1099002018432000153),(2366,314470926228486768960565788716),(2367,4685981958111746375745),(2370,38386973855493776128262164),(2372,1603343596663906372),(2373,53332153114649),(2376,123710025162956),(2378,2454332512987560175262018752946198),(2379,9482774994399517786262),(2381,860291443818004616),(2382,1459212463857246217),(2383,213859374194732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722680 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a6274816504e1 0x667ca89550031 0x13a42f183c11631 0xd4114805a84e3) (w 0x534454422982ba 0x8a611488ca858b 0x11c44518de71521 0xb8602d84e91192)) (q (w 0xb82174c99b22c5 0x2da2114c22902ba 0x1d8446680190af6 0x265400084d112c6) (w 0x20644a088171272 0x59446484e90d0e 0x57401a822909d2 0x6646588b500b6))) (q (q (w 0x23420aec2cd1f79 0xd406688cd04e2 0x634114c8cb00b6 0x258a138c05b0032) (w 0xccc4ca82650162 0x13a42a98aa10f9e 0x191c0d1844f0bc2 0x232c5e988c90f5e)) (q (w 0xadc36e860f0ba6 0x16c00c82710452 0xd40664019806a 0xe1c43e422980b6) (w 0x281443282f9116a 0xa1c049830f001a 0x228c166821b240e 0x16c01a82291f66)))) (q (q (q (w 0xd8c07f8eca8453 0x208c5748301060a 0x19ac33882070d0e 0x8417b8237057e) (w 0x17d4130826907b6 0x16342c88565083e 0x15ac2e781f90cfa 0x322c1d0423780b6)) (q (w 0xccc0d188b504c3 0x3a403285f702aa 0x1df417d85350ae2 0x9c67d986831046) (w 0x1df4138807b1169 0x8dc7d986831046 0xd402d85350452 0x6400588c90032))) (q (q (w 0x68c0c584388453 0x20643be89410506 0x2c34084c11046 0x1b6c23186450bc2) (w 0x369419583250d0e 0x19148378423222a 0x118c59c8ab504fa 0x75410b8d670806)) (q (w 0x183c2e98d7d0db6 0x6401a805b0452 0x228c722886483ab 0x9941e280b10346) (w 0x3ecc49182ab06aa 0x2cb429a85cd019a 0x7c0ae86df0be6 0x16c01a801903aa))))) (q (q (q (q (w 0x41641234019918e 0x395a01ac38b0436 0x2d4873415d8a32 0x42459f91ed1d76) (w 0xb040d884551cfe 0x1a1c411872715d2 0x18d434541d58b2e 0x1f3440b8e9f16be)) (q (w 0x3172114d0cb0eea 0xc3c1c78a0520de 0x8de2e982cd0436 0x90c1c88bcf2029) (w 0x1b4c108830a84e3 0x19ac13883150622 0x13a45bf8b008423 0x18441c986ca84e3))) (q (q (w 0x100a141c66b059e 0xb8633486a31736 0x2b52176c9c50ac9 0x13b466042f7859e) (w 0x228400f886085f3 0xc2e09487848603 0x28521c9c4111015 0x7c43643a58682)) (q (w 0x2c4c66883928783 0xd044a084e9107e 0xf061e088bc8727 0x1b6c6be860d0805) (w 0x3a6c2da43c58c1e 0x49621edc47d238e 0x11f436884b901fe 0xe2492f44118032)))) (q (q (q (w 0x122c6458c37236a 0x1c2c7628019026a 0x22d4343882315d2 0x344c5c943899146) (w 0x100c8e38e9b088e 0x274c20e8a3d196a 0x2ddc1c4896b15e2 0xe2600c847d0152)) (q (w 0x10e602e80630019 0x208c3be807b1145 0x22d476283890d16 0xe2668a83d080f7) (w 0x110e68a87b11611 0x2192231c0b11ce1 0xd044ce4465a006 0x1140a983630346))) (q (q (w 0x376c094898902ce 0x219476280190d02 0x11603d8b7722a6 0x42cc3c8819920c5) (w 0x1e43d8834105f2 0x1c2c3be82fb119e 0x267c40c89411046 0x59e0e4868b1042)) (q (w 0xa1c7058a4312e1 0x640b382cd0cfe 0x1ec34086f111a2 0x110a03dc0451d8a) (w 0x14342a88fd508a2 0x157444441678392 0x59c4818d51091a 0x15442a68ef509b2)))))) (q (q (q (q (q (w 0x72403d850d1faa 0x208c3be801908fa 0x3b143458821133e 0x290c0ff4045808a) (w 0x22d402288ca80f7 0x208c3be8260808b 0x6dc0b3c3410d0e 0x60c52281548333)) (q (w 0x107428485b1001a 0x274c0548e9b147a 0x19fc23e896b15e2 0x640cc886504c3) (w 0x59a20ec8b51196 0x208c3be82c50392 0x12fa0b3c41d0d0e 0x228a162d073009a))) (q (q (w 0x208c3be8443829a 0x107620e84698d0e 0x46340068a891155 0x22bc43080811912) (w 0x5a2040c47d0fda 0xd8c369865f0d2e 0x11f41a0808112be 0x471c223921901fe)) (q (w 0x2ba438584650032 0x6434588231032 0x11f45988ec5116a 0x95c26440818032) (w 0x95e9448ce5063e 0xf640068c8910c9 0x1d4435b825707c6 0x208c3be8aed078e)))) (q (q (q (w 0x334440b8a1b1252 0x136434188191282 0x1fb4521867f093e 0x221a12bc01908fa) (w 0x10a47628257170a 0x643a8847d1662 0x2f6c66a42579146 0x344be88bc863f)) (q (w 0x218c40c8a031912 0xc7c12b86831182 0x127c57684d9078e 0xf7c040867f1486) (w 0x11490c87ed238e 0x206762801908fa 0x21948e3800707e5 0x348212bc0810032))) (q (q (w 0xd8c03883db0cbe 0x48c4af91ff001a 0x1c25c918d01fe 0x2194200801908fa) (w 0x2ba404082571146 0x95e76286831046 0x1b7c1f4841110c1 0x1a0c4118ae904ae)) (q (w 0x6423280811d8a 0xf6e00f886484af 0xca2040c08104ae 0x1b5451042578dbe) (w 0x22d2194c2cd112e 0x1a2c411877d0886 0x214a1f1cec50102 0x156c0788fa70d7e))))) (q (q (q (q (w 0x392490d887d0a06 0x206407f88b50682 0x1a2c41187270efa 0x3b141f18cd511a2) (w 0x471c21e92190102 0x11400c847d1662 0xfa623488b487c7 0xf8c521867f063e)) (q (w 0x11f402292190fda 0x18ea18fc0810032 0x4fc05a87b105f2 0x2ba408484550362) (w 0x267c411870b0e4e 0x228c160868b1042 0x20446888cb119e 0x392443c43e39d8a))) (q (q (w 0x1b7c07f84112042 0xc7c00c83e32432 0x1a2c411872715d2 0xc421f1cec50102) (w 0x7ec7ed42118422 0x14c944884b119a 0x50417c87530202 0x21f405a87b100f2)) (q (w 0x233c4f791bf0362 0x6424588d11196 0x206449488230e4e 0x2043458821133e) (w 0x335400780ff1d8a 0xf8c18f838b0422 0x2c9c108812b07ea 0x4d400c83e30716)))) (q (q (q (w 0x1b4a080c31f0102 0x2cc31d42119246 0x290417a887d057e 0x1d4c94488cd03f2) (w 0x1ec417c91ed0162 0x6c4084845500f2 0x1c9c574867f0916 0x267c40c89291046)) (q (w 0x228c1f1c68b1042 0xca446888cb119e 0xc7c080867f04ae 0x20600c8ec50102) (w 0x38ca080c1fb0479 0x3fc45188b51916 0x95e00c847d0972 0x219445181d50101))) (q (q (w 0x21e41008fae83ab 0x41fc20142019556 0x11141ea83630772 0x2ba4015849d12be) (w 0x1a1c6f5882309b2 0x3a148a28a750402 0x2a5423e84b901fe 0x5540ec81a300e2)) (q (w 0x2042b880eb00ca 0x2844441402b8032 0x15c403280710056 0x20400c847d228a) (w 0x2d142c8402b84ae 0x7662e79185075e 0xae465802b03a9 0x1a8c26b80ad177d))))))) (q (q (q (q (q (q (w 0x6433d847d03b2 0x494443e40ad8ad6 0x47a445180ad1dda 0x15c443285c10ad6) (w 0x2040158fb3152a 0x22aa015c9ad0032 0x7564508aab1072 0x81c36985ad0471)) (q (w 0x2ba44af8b4906c6 0xf1c0ea86851046 0xb8420184fb093a 0x1e3c0758a9524a6) (w 0x21c644857123fe 0x20423e8b9b238e 0x64015921901fe 0x2b4506886c810f))) (q (q (w 0x21c44318da10682 0xac040847d1736 0x1a14411870b0032 0x22d2043c0871146) (w 0x208c5748087230e 0x1562043c8a30d0a 0x197c2808da3082e 0x21c36f86cf023e)) (q (w 0x208c574895f06c6 0x11f45cd88a30d0a 0xac90c80ff0102 0x28c00640878032) (w 0x3ecc1e98a950806 0xac3f68b9b010e 0x64040847d094e 0xc5c1f785788057)))) (q (q (q (w 0x21e10d8cd5097e 0x28e00c84650055 0x1a5c54a8ad31b31 0x42cc1b18611010e) (w 0x208c3be808108fa 0x28c34588191282 0x232c45a802b0032 0x69c67a88648147)) (q (w 0x740108d0724a2 0x7cc11980530872 0x186c07f87e30556 0xc5482f866f0c32) (w 0x3ef404392070f42 0x86c23e80a30716 0x6401590030102 0x21f407886be8043))) (q (q (w 0x37f44688341119a 0x20643be87270e16 0x2a5410d868b1046 0x335404888b510ca) (w 0xac80180212432 0x16ca010c0190102 0x16e400686c705aa 0x15ac66a8087065a)) (q (w 0x17047d98a950cf6 0x11f4015821b0042 0x2b62010c0190102 0xa0c432857103ee) (w 0x1a0437880190102 0x841ed402b8042 0x22d4234802b8056 0x8741f7869c810f))))) (q (q (q (q (w 0x2b140f882f315de 0x29042b080f324a2 0x842048c67f08fa 0x2440f8877f0c32) (w 0x64520856101e6 0x822051c0210102 0x2cc4ee8ff306fa 0x47b44f584cf19a6)) (q (w 0x13bc09e87b119ea 0x6c4084807909e2 0x1c9c57480a310fa 0x267c40c89411046) (w 0x228c465868b1042 0xae46880870056 0x11f43f68b9b1695 0x403400640878cfe))) (q (q (w 0x46143518bbf05a2 0x7e42b591e90b22 0xac2e08fb3152a 0x8433f8781010e) (w 0x8600c847d0102 0x71a015c41d1169 0x6c473f8b5906fa 0x1042040c8cf10ca)) (q (w 0x228c342882315d2 0x21e01580210dba 0xd8c1038d310b71 0x12e407f83031692) (w 0x2ba4160801908fa 0x183c45186851046 0x21e04380210ba6 0x17430a82c50465)))) (q (q (q (w 0x3d4335800d0d96 0x99452082f103c6 0xd540f8891513d2 0xac15b86dd1a6a) (w 0x84130867f08fa 0x552015c019010e 0x13fc03289f903ca 0x28f4201800d1a26)) (q (w 0x25ac4e98e851d06 0x174c33f847d228a 0x84432805d831a 0x1d7445a40a38032) (w 0x6c434188230efa 0xac0c688a30146 0x2be2051c021010e 0x17405188a90562))) (q (q (w 0x165c04386270d6e 0xae00c802b0042 0xb62043c1671169 0x21944f7887d174e) (w 0x213c30a8a4d08d6 0x7d432786470b1a 0x1704273867b0be2 0x1b7415b80191196)) (q (w 0x28e0108d350486 0x2ee2043c02b010e 0x22d469a8355138a 0x139c43281f908d2) (w 0x842e0808704c2 0x95a015c0190056 0x21e0158021031a 0x6445a805d0495)))))) (q (q (q (q (q (w 0x21c451805d831a 0x2192015c0210056 0x2e7a043c56f03de 0x4c68a856708ae) (w 0x21c4678865119a 0x286c4cf87910892 0x9cc3be870b1282 0x208c40c88171042)) (q (w 0xd0434587c5133a 0xbec01086270766 0x4e01580192006 0x445c1a484f1106d) (w 0x218c36e80c50d06 0xd641de408785f6 0xadc36e8d350716 0x21c4f788b510fa))) (q (q (w 0xac80180210026 0x26f2009c8cb0032 0x42cc45a40878dba 0x1a2c46588230efa) (w 0x16e4698836310ca 0x183c2e9818d0436 0x6480180210026 0x7bc45a40138056)) (q (w 0x232c24980a310ca 0x6480180210c4e 0x42ca051c0130056 0x34c41b188cb1376) (w 0x86c2dc88b510ca 0x1704051860f031a 0xac80180210026 0x2c45b240138032)))) (q (q (q (w 0x3fc0958f41001a 0x1ea051c287059a 0x3d45b240ad8cfe 0xa1c056812b001a) (w 0x4c670867f059a 0x4e01080190056 0x67c4ba85731769 0x2bec2ec842304d2)) (q (w 0x140c352906f04c6 0xec430a8c870d96 0x486423e8b3106d6 0x232015c6db238e) (w 0x7845da807300c6 0xe2c801906f0c9e 0x4864015838f140a 0x1b6c1d8836b0ac6))) (q (q (w 0x471c3f692110096 0x31ec5988c870a06 0x290c40e402b88fa 0x1b2c281802b0c9a) (w 0x31ec5988615190e 0x8400986db0fda 0x1a12009c01908fa 0x428c0aa40219f66)) (q (w 0x1fcc4c4402ba096 0x14f4519404b8252 0x19c0154063a112 0x18aa015c1a3051e) (w 0x4a410d89f5240e 0x6423e8865008a 0x1f8a039c0130a6a 0x15ac8c2859103ea))))) (q (q (q (q (w 0x17047d98f4d0cf6 0x8b46ed408d8032 0x139c2f7858a815b 0x14e42018019065a) (w 0x3162e080130a76 0x1b141c7906f1671 0x3143378a130d92 0x14ec29c84030b82)) (q (w 0x4da062c2190026 0x50c0a080b5020e 0x274c74140eb8362 0x139a078c67f08fa) (w 0x2cd429a88a300ba 0x4c29d85390806 0x1e04022405d8032 0x41e00985350032))) (q (q (w 0x1d243a58c9f053d 0x1f144ce8371253e 0xd0468a879121ae 0x2504411870b0efa) (w 0x20844cf87b11032 0x154445a811f8d16 0x14343458821133e 0x14ec29c8403080a)) (q (w 0x2cdc92f41378026 0x228c33d91850ad6 0x6445a80731f66 0x1142e085390a76) (w 0x11609b80130a6a 0x26741b189891915 0x12d42db40738032 0x198420b841f0c92)))) (q (q (q (w 0x14f40738e83093a 0x14e4201847d0a0e 0x4de30785d30a76 0xd04039822d0fad) (w 0x206c7414073916a 0x100c273867b230a 0x2e1443e41678b82 0x8b409b88a3033f)) (q (w 0x14e445a847d02ce 0x1cc00c80130a76 0x12a022c04510ca 0x14346e3404b8716) (w 0x14e4003806310fa 0x1ce00c80130a76 0x19ec54a918f1d05 0x47ac46780731f66))) (q (q (w 0x21f4278804b1146 0x18c468840308fa 0x4c29d8539000e 0x12e02288650032) (w 0x8cc2e081e716a1 0x13c409191ff0476 0x21f450782230692 0x1c2c081fd015a)) (q (w 0x63415b86dd0032 0x116022804b10ca 0x12e0db81ab10f5 0xaa039c1b71169) (w 0x1cc432800700c6 0x14ec29c8019008a 0x3c4432402b8026 0x14e420180190056)))))))) (q (q (q (q (q (q (q (w 0x1542015c0130a76 0x1a2c410899f023e 0x14e420184050a1a 0x11a2022c0130a76) (w 0x14ec23e8ec5011a 0x18e00980190a72 0x273a039c49303dd 0x14f42dc800d0cc2)) (q (w 0x21f4307821b0a0e 0x11a44f78073018a 0x1142e080630c4e 0x14ec29c8403116a) (w 0x11601580190026 0x1dc029803f0115 0x1ec443e80eb03a6 0x29d403c82b513de))) (q (q (w 0x14ec29c840311a2 0x113c4118727008a 0xac410899f0aa2 0xd9a01fc0130a1a) (w 0x2b7c3b787970102 0x49bc466856719e2 0xadc0c688cf0f62 0x1544227803f0dba)) (q (w 0x1c9c4948a1b133e 0x206440b882115d2 0x1434253868b1046 0x14ec29c8403080a) (w 0x4c022802b026a 0xfe01f868680e7 0xcc4337817f0945 0x2e9c2c581f50832)))) (q (q (q (w 0x17bc427926f10fa 0x139c4f78617230a 0x1b7415b818d1672 0x6403985c1007e) (w 0x4c29d85390806 0x11a201fc0450056 0x6c401f88b5020e 0x24443e40458056)) (q (w 0xf8c6b684f1119e 0x234402283291146 0xfc33f853b0a1a 0x4c00c802b0362) (w 0xa1c051807a808b 0xfc33f88b508d2 0x1ce00c802b0362 0x2c443e856104c9))) (q (q (w 0x228c6b6845509e2 0x1cc36e82b7004a 0xfc28680450c4e 0x116009802b0362) (w 0x2cd4234823709cd 0x14ec29c840300c6 0x4c01581b1007e 0x3b4a031c0450032)) (q (w 0x3b147d981f9230a 0x172039c5c10cfe 0x22d40398627004a 0x14ec29c804500c6) (w 0x4c01581b1007e 0x4c29a88cb0032 0xae35488e28027 0x16fa01fc4e911c5))))) (q (q (q (q (w 0x287c33784bf0896 0xfac094821b2056 0x1fd490391fe808b 0x52a02ec5d30436) (w 0xb541ad40638252 0xcba039c12d0622 0x147c7dc40778026 0x2060fa823c80f7)) (q (w 0x2962045c01311a9 0x18e49a80630432 0x682046c9530115 0x22d40e7807306c6) (w 0x219427488a30252 0x212a039c08b011a 0x4a40318067036a 0x68c03b85c11146))) (q (q (w 0x4184031c86500e6 0x2a5c15b808080e7 0x86c10984e71d8a 0x3fc02988b5126a) (w 0x31c2e08e7119e6 0x18c03988a30362 0x894045406380ee 0x29cc045406380c6)) (q (w 0x2772031c8c700c6 0xcd2039cbbb234e 0x44c37c40778586 0x335494b8b888103) (w 0x38fc46a88a3011b 0x45ec751906908fa 0x2742048c47d13e2 0x28e2a183b30682)))) (q (q (q (w 0x2c405190810121 0x283a048c9f101ce 0x21e466a808d0432 0x12c7ef89d1111a) (w 0x38fc04880150732 0x27c4058906908fa 0x12e26c84f10682 0xd9414c80172125)) (q (w 0xe9c6ae8a7f186e 0x1df4574870b2166 0xa2a046c2c10682 0x163a025c8d30096) (w 0xabc2f881f51db2 0x28e93388748123 0x48a2056c7db10d9 0x396446c40c58906))) (q (q (w 0x47e2ee86ab020f 0x2b628683410159 0x21ba09bc7db10e1 0x2b409b85470fb6) (w 0x461446a850d0682 0x232c299852f0a6a 0x41a451789f10162 0x12241c640ad802a)) (q (w 0x134c29a8559126e 0x8ac47181378dae 0x2f9446f88d910ce 0x2b608f8015015a) (w 0x13640568eeb118d 0x12c46540ad8096 0x179c4b290d8823f 0x13f44bb414b8eea)))))) (q (q (q (q (q (w 0x1dd43bb896513f6 0xdd42438ebf00ee 0xd0438e8871035e 0x5fe1ba8dac82cf) (w 0x59c571822b10da 0x178c0a541678682 0xdd42438ebf00ee 0x21bc48180c7035e)) (q (w 0xd0400a869902ce 0x5409b4077a052 0x241c06a8900826f 0x242c43a81af15c6) (w 0x548148077026e 0x5540938f1c80ef 0x74409991ff02a6 0x1384279811f00ee))) (q (q (w 0x283a03bc4d9015a 0x27c471f80f7171a 0x238a056c01508fa 0x40a446f8137038a) (w 0xd045f288d910ce 0x498406240ad815a 0x1b5c29a81370ab2 0x22348148166818b)) (q (w 0x31427a84f3110e 0x12c26c80ad2262 0x3792056c077002a 0x36c8c6855523fe) (w 0x231c83489f11712 0x5fc44240d59196 0x13d4443888d1112 0x3148148ae30682)))) (q (q (q (w 0x1dc05680d52262 0x234c02584d9002a 0x1de4b289b28097 0x22ea056c1db135d) (w 0x36e45b80d589d2 0x484a07bc5fb0f79 0x41a45178e3f15c6 0x47e35b84d908fa)) (q (w 0x219a09bc4e911bd 0x2840c7414b89d2 0x22403a84390316 0xad42ca910503ea) (w 0xa2c465407583a6 0x48bc46a4089823e 0x22402588b50516 0xd4a044c8d31196))) (q (q (w 0x1cfa050c52f0a66 0x16e41f5800d1e3e 0x86c3ef832d240e 0x49f208fc5cf0ad6) (w 0x10f45a341538c06 0x198c00a84b70ab2 0x236c347887e82cf 0x5fe4718be511be)) (q (w 0x5fe0bf84f510f9 0x2f9446f909111b5 0x3fdc5e5418b91c6 0x21c4629886c831b) (w 0x23520d0c86f10ea 0x228c46688cf01be 0x62c0c681a111a2 0x5fc0eb81ad06c6))))) (q (q (q (q (w 0x1a4455481670a1a 0x31400a86e51712 0x22d426c808911a6 0x3a3c43340c58096) (w 0x234c81480c481bf 0x19451a40898112 0x2240aa80c5829e 0x222c07381cf02cf)) (q (w 0x23dc27484f111c2 0x5fe02588c30112 0x62e003889b231d 0x38c52c8a3518e1) (w 0x62c47084f51116 0x2240bf81dd02ce 0x158a071c04b1186 0x1b9c05341678dce))) (q (q (w 0x5fe01d88b4814f 0x12e025808901c6 0x1d0a044c5ff1a95 0x1c0a071c339068e) (w 0x49a4119418d82b6 0x47fc15e83ef02a2 0x5160a28dda8343 0xf0c4ba91991029)) (q (w 0x69e37381dd056e 0x19b478581fb0b21 0x39ec7fc800d0cc6 0x6ae094853307da) (w 0x48c51a91ff00e1 0x3441c9407194c6 0x2d6c3bb820b1e76 0x6dc160836d0742)))) (q (q (q (w 0x46404041b58682 0x457408c83028103 0x71e36c8aa88233 0xef453a82910fa5) (w 0x24cc451838b054e 0x22d435387070666 0x234458185c320c2 0x6c443288c7018e)) (q (w 0x1b640e388cd15a6 0x12aa063d061116a 0x12c25388d50862 0x23444698015119e) (w 0xf3c202850883ab 0x1d24096878722f6 0x2a3c4518363052a 0x23405890b3074e))) (q (q (w 0x28bc6d8877d0e16 0x1ad41e381eb106a 0x233456980850fce 0x7241a08b0d15c6) (w 0x122c23e922f116a 0x2a446788650a86 0x231a046c8d1002a 0x12c0ea808d018e)) (q (w 0x234c00a88cf10ca 0x23402388d2811b 0x14cc75080a0808f 0x4a474389d4811b) (w 0x118446a40a188fa 0x233401d88b5094e 0x5446788d115c6 0x228c05880d6818f))))))) (q (q (q (q (q (q (w 0xec45a80a10fd6 0x21f405890088143 0x5ea06bce6f186e 0x21f42a78a3b031a) (w 0x5440d181cd0162 0x35c4518129209a 0x212c05088c70792 0x2b7c70e84db03d6)) (q (w 0x1ca43f28807133e 0x20c441988cb0e16 0xf41e38835105e 0x2b4c1a0808522a2) (w 0x23342e18567018e 0x47fc46788d1116a 0xec00a804b15c6 0x11e02388d30266))) (q (q (w 0x21600681271cf5 0x286077898f1ef5 0x8f42c78fef21a9 0x90c15785f103ea) (w 0x35e7be88b4818f 0x3a1a077c8d3008e 0x11f46a08d490ae6 0x4b600a80a90cee)) (q (w 0x6363559061118d 0x1aac56b85dd020d 0x234c0258865031a 0x22ca077c0ef008e) (w 0x420448388e3036a 0x1a4c331866513da 0x189c00a85dd14c2 0x40a4465410782fe)))) (q (q (q (w 0x11c0778dd5020e 0x1e92023c04b11a6 0x39f42dc82430c3a 0x12e2b585cf0436) (w 0x286c5ba820f0b51 0x1e5c39d83a91052 0x20f4534901a81df 0x2b92083c52b1d4a)) (q (w 0x5fe34c83e10a4e 0x299441e87f119d1 0x1a6428b8f6101de 0x159c2e185e30bf6) (w 0x11c408340ef82fe 0x63632f84a4820f 0x24a409d929d2511 0x6d63ec87cf0e4e))) (q (q (w 0x7560e487050279 0x1a6454e90050d5d 0x13a4549890c83b3 0x78e53686b883c3) (w 0x86c1898b4d1269 0x8bc2c541ef8ba6 0x19ec24d866d0b26 0x148c0ad90f683f7)) (q (w 0x9ac8c281fa83fb 0x7744938fa9087e 0x294476e41fb8556 0x4848ff42019992) (w 0x82e0d48b568413 0x17d2107c47f093d 0x84611e858d0556 0x232443281bd1885))))) (q (q (q (q (w 0x88e2788349008e 0x25040c08ae315a5 0x70c278854d0f9e 0x1464469803b116a) (w 0x11c464887d0446 0x11c46441819196 0x22d401d88648387 0x88e01e88d28077)) (q (w 0x19c44e41818302 0x5b4469406783b6 0x4fc4aa873483b7 0x3e7416081112086) (w 0x14c11d42258a2e 0x2334103813b0bb6 0xfec07785a9162a 0x25540d880790cae))) (q (q (w 0x1fc409a90a7095e 0x2504205822515ee 0x267c28b86991076 0x1c2c41e8a691082) (w 0x17ec7b088430e4e 0x1abc199807481df 0x170c26c8631119a 0x3bc0d886791a72)) (q (w 0x212c15a82251146 0x29a44cf840b1d56 0x2104393870b1282 0x3d84421883b107a) (w 0x17ec34c8517116a 0x60446981db1196 0x14640e140758386 0x2c543c181b481df)))) (q (q (q (w 0x38841fd879707ca 0x23342a88b63160e 0x71c08581b10d86 0x5b4077848b11aa) (w 0x22d446981c300ea 0xad436c91488277 0x29d445a88d503a6 0x1d40c088d30276)) (q (w 0x24e462340759196 0x1d7c3ec87cd0e4e 0xe9a09dc3410392 0x2d42fe877b0712) (w 0x154422890a703aa 0x3bc3c581db0276 0xd0409a81c30ebe 0x234446580750392))) (q (q (w 0x212c3e7815c80eb 0x228c2e1872b0d7e 0x219407380d30956 0x5401d8341119e) (w 0x122c0c0816b11a6 0x11c03a88cb1192 0xf6469803d11a2 0x1d64658267118d)) (q (w 0x70c465928b118d 0xee469803b007a 0x231a069cae310d9 0x232c01d803d0236) (w 0x88c46880471192 0xf646980d70077 0x1c841d08be10279 0xf840f140d78eee)))))) (q (q (q (q (q (w 0x1e2a077c5270c0a 0x256c456411b8a1e 0x5b62ee86928277 0x231c46986770076) (w 0xd044fd82c88303 0x153422e8548836b 0x13a40688a548387 0x459c6ff88cc81a3)) (q (w 0x232c01e803b11a6 0x23240c088cb01a2 0x234c814803d008e 0xf674a803b8076) (w 0x417a023c11f0095 0x654191404b8756 0xce41618cc306f6 0x1a6440b89651046))) (q (q (w 0x169c6c185a881a3 0x22b44e088aa823f 0x38f40258f828303 0x140c70d862b22f6) (w 0x12e90381d708fa 0x5a20cac52b02ad 0x235a0e3c47d0cf6 0x74e01d88d900c6)) (q (w 0x75645380131165 0x76e483801311d1 0x1e3423d83f91249 0x10bc13d8a6683c7) (w 0x102c4d1891909ba 0x1a6428f8e8b1a72 0x205c4b288191282 0xec3438821133e)))) (q (q (q (w 0x8961a789188447 0x8ae46280131171 0x174c310888f11dd 0x239400988f8845f) (w 0x181c1c18e24846f 0x1e7404e81e28487 0xc643a182410f26 0x189c2458c510492)) (q (w 0x78e07d8684813b 0x90619e824d1dad 0x441a0f1c1e30075 0x209a125c12b05aa) (w 0x93601d87d1123e 0x95e480801311cd 0x98645a888f1145 0x98e47580131215))) (q (q (w 0x99646d8f2b1149 0x2772134c2ff0075 0x478452b82f90f62 0x88c0d889a700f2) (w 0x259440c89410d32 0x1a1c410899f102e 0x22c46440798076 0x223400988808447)) (q (w 0xa0e111803a84d7 0x64471407980f2 0xec08b80788517 0xa3e539803a80f3) (w 0x336c28d80551629 0x3a9403980eb07f6 0x34e44d387b109da 0x1c9c0d883850a3e))))) (q (q (q (q (w 0x20644a088230e16 0x259484c8821133e 0x1a6401d8687102e 0x15601d822300f2) (w 0xea03cd0810445 0x26442a840eb822e 0x257409f429f8a2a 0x1560758054827f)) (q (w 0x3ae40c8be70075 0x9864648261119d 0xac645a80831145 0xaf620785e919f5) (w 0x22d446a90af10f9 0x3d6c02588c68587 0xd1c19c887d02a6 0x383460a8e470c72))) (q (q (w 0x228c0238c8115a6 0x232446788b515b6 0x12e31386b70076 0xec2f185c91c8d) (w 0xf402588ca82a7 0xadc514404b80aa 0x234401e8260858b 0x26c5c0403d8096)) (q (w 0x10244a0896514ae 0x3ae43428819102e 0x1a6401d85fb0b8e 0xec74a82b08097) (w 0x15401e804b1196 0x182a01ec03b0446 0x200437f83e50eb2 0x9c3a487470e26)))) (q (q (q (w 0xdec1c18e23027e 0x31b4295865b08f2 0x1c2c08586992036 0x1c9c4b288191282) (w 0x1a1c40b89391046 0x41f416140278076 0xec34388230e4e 0x15401e80271196)) (q (w 0x14a45de8d98804f 0x16401b84b30962 0xe8414a929f0e1e 0x3e0400890750f22) (w 0x6bc68a8b230216 0x24e438587271fa6 0x486c40c8941102e 0xec34388230efa))) (q (q (w 0x1e4408740118682 0x1df41a081af1a2a 0x2504411870b0e4e 0x30c01d86871032) (w 0x2c8c0138011016a 0xec34388230e4e 0xd041344011804e 0xec0088223004e)) (q (w 0x149c70390e88023 0x460088864804f 0xf5a01bc4e91fad 0xd042f186bf0162) (w 0x169432990be807b 0x15627b84128097 0xec7d9805d1191 0x16601d84e70022))))))))) (q (q (q (q (q (q (q (q (w 0x26e0f7812507e1 0x3cac142844711d6 0x282a05ac0111fd2 0x100c42888b506ea) (w 0x6ac0568ac710aa 0x76c47489030252 0xec02c80b511e6 0xea02cc0110b82)) (q (w 0xa1446440c39902 0x189c0618ec50022 0x3d4202cc03b00b2 0x6cc2be410f8572) (w 0x4fc7d688b4827f 0x3ecc008810f1096 0x401a087c8cd0076 0x47fc03281231812))) (q (q (w 0x127c3308049021e 0xe045cd85c11b42 0x164451801311aa 0x4423e9145231a) (w 0x22d2024c03b1192 0x291c43e80a718fa 0x228c7d980110d32 0x231c01d801311aa)) (q (w 0x232c46480590092 0x43e63e803a8093 0x12601d804909cd 0x49ec7ae881512e9) (w 0x4fe00882b70dce 0xb5a0d5c27d1cd1 0x45148c6800d1d32 0x2a54628847d0492)))) (q (q (q (w 0x15ac3b98c5b0cf6 0x9a6639862e84c3 0x9f601d80130d0e 0x1b9c7ae839712e9) (w 0x9f44508285856e 0xec009801103aa 0x1cc42968f3e84fb 0xe0448d82c39366)) (q (w 0x205c38589651752 0x1a6434387b91046 0x31cc08c42c98076 0x2ba40da8119817a) (w 0xd0434388231032 0xa14164822b11c6 0x1dcc130827d0582 0x15ac2b785c10022))) (q (q (w 0x2320dac03b0026 0x23654a85710a5e 0x208c57489cb14c5 0x19cc43e868703a2) (w 0x98c457808d11be 0x6d6008803b036a 0x28d475690891105 0x15ac3b98a95013a)) (q (w 0x22ec4b288190582 0x1cc43fd801115d6 0x1c2c34c88171752 0x1ee42b786871046) (w 0x2a2a04ec03b046e 0xd8c18c80392176 0x2e9c04883bb0492 0x74c33988832256))))) (q (q (q (q (w 0x2ea445d82b7013a 0x208c40b8aeb15d2 0x1a6434387b90ee6 0x6d411b88f51152) (w 0x1242b585c10022 0x24602c803b1192 0x90401c80030739 0x5a417287770eca)) (q (w 0xb041b78341098a 0x59a04ec6990076 0x11f404e88bf03ba 0x276008856f0cf6) (w 0x21f457580a7117d 0x27446e86730d0e 0x240c456803b0022 0x24447981db11d2))) (q (q (w 0x12602c803b0092 0x228c009810f11a9 0x1c443e40918076 0x24445a81dd0142) (w 0x228c465808d118e 0x30c464801311aa 0x4401d804900b2 0xec02486271d8a)) (q (w 0x25d41028a228093 0x16615b86e71136 0x4402e801304d1 0x24601d86850076) (w 0x2dc401c8197073d 0x29fc00181eb18e6 0x403c0098341186e 0x95c0ea803b0582)))) (q (q (q (w 0x1df4574870b0122 0x17402486851046 0x69a001c03b0022 0x17401d8013014e) (w 0x2d744af405d8022 0x22d2048c3811236 0x1a12001c00300ba 0xec131809d92f6)) (q (w 0x3d4c524904c8143 0x15c45748942821f 0x3ee4342850d1046 0x77408788af0702) (w 0xc13180a11182 0x232400880490076 0x27604e803a8007 0xec0ed80a18092))) (q (q (w 0xd245f788dc82cf 0x77437388870ac6 0x240c0b388bf014e 0x4401d800303b6) (w 0xe46588c90092 0x445318e41147d 0x65e01e8c3a82d3 0x40ac6e981a10629)) (q (w 0x86c0949207015a 0x2b6008803b0026 0x4405681dd021d 0x11f40c58f82815b) (w 0x136419980c9114a 0x402c854910310f2 0x7740a9882b1992 0x4445088ab1556)))))) (q (q (q (q (q (w 0x205c4b28627015a 0x1a6452b881f100e 0xec34288191282 0x139419190d8821f) (w 0x1ac40b785e50702 0x54c1a48ead1c8e 0x205c4b288230e16 0x20644a0869914ae)) (q (w 0x5be160803b0d0a 0x38c4af800f0101 0x143466483810ae2 0x4c0b78b33110a) (w 0x2ba431380ad0022 0x2ea440c89411046 0xec34288170d32 0x3ac23e88b682df))) (q (q (w 0x208c57488bd0122 0x744038881712ca 0x1a14008810f02de 0x232405080490076) (w 0x226c00640eb8006 0x298c5fe8123024e 0xce41a386030192 0x18e440c900b110e)) (q (w 0x189c3428153182a 0x178c34c81dd0076 0x3ac47d88bf0022 0x232400180490142) (w 0x226c51a814e8007 0x88a050c1dd0316 0xe465803b0006 0x8cc1f781f30019)))) (q (q (q (w 0x188c8ff82ab203a 0x41649038d270cde 0x86c09480452056 0x116008803b0026) (w 0x3ae22f85370355 0x43e2b782c91141 0x25945d482c31f71 0x1a1441188170e16)) (q (w 0xe0401d81e30d32 0x274087805d115e 0xc2b78049016a 0x31c1b0410f9192) (w 0xf0c4ba8563064a 0x29c15b86e703ba 0x240c0b388bf0bb2 0x232400980030022))) (q (q (w 0x46461b40a78076 0x2314574870b0682 0x1a1402e88e31046 0x75413182c104c2) (w 0x4c05380b5021e 0x124008803b1192 0x21e202ec0030ade 0x22940ee85ab00e2)) (q (w 0x29e008803b1142 0x1e4c39780e30499 0x2442378eb30ad2 0x25944118ae91032) (w 0x205c34c8ba901f6 0x4205ac03b0d0a 0x2d4053407180e2 0x23404e8627015a))))) (q (q (q (q (w 0x174001856f0092 0x3f204ec0111192 0x1acc82688092392 0x1c44568129112a) (w 0x2062053c01103ba 0x291c34288dd038e 0x1a644438349014e 0x59c45f81dd00e2)) (q (w 0xc024803b013a 0x8fa04ec0111192 0xe44af826f0226 0x4c6398b71131a) (w 0xec31380ad03aa 0x774038826a8073 0x1c2c01c822b0ce6 0x1a0c411877d15d2))) (q (q (w 0x173c2b5808d11c6 0x2324009809d03b6 0x124008803b00ba 0xe46580030ade) (w 0xe60088a3f03dd 0x46348ff8b7316ad 0x228c0f781250242 0x12600180110682)) (q (w 0xd0442b81b316ad 0x232c02488af00ce 0xeda024c0110006 0xdd414882b9224a) (w 0x7bc51f80651506 0x1a0402488df0e6e 0x44465800b094e 0x22d2024c03b0006)))) (q (q (q (w 0x44465805d912a 0x23402c88a0811b 0x16600886b71196 0x16445788951181) (w 0x1f1a02cc0111196 0x174c10d81ef0412 0x16446f87370982 0x2c25386810092)) (q (w 0xec00180111196 0xa024c003101e 0x1d6401d4059901e 0x1cda024c0490006) (w 0x8b446a408d901e 0x29e451809d8022 0x2c12056cfb30075 0xafc16a82e323fe))) (q (q (w 0xa441b1870b061e 0x1a143e2899d1046 0x19c42b81b3015a 0x29c45783410436) (w 0x29e01d80110516 0x1b6c6b381a31305 0xa2c46a80bf1afa 0x29c2e9803b0016)) (q (w 0xc465800b0092 0xec7d980b58076 0x208c5748c7681c7 0xbec05a80e30d0a) (w 0x232c0058049014e 0x65a053c03b0006 0x189c01d88ab18fe 0x214c14d9070816b))))))) (q (q (q (q (q (q (w 0x1a1440c8341007a 0xa2c03380ad0076 0x189c01d80110016 0xb040618ec2807b) (w 0xa2c053803d016a 0x232c01d800b0092 0x1b7c21d403d8006 0xa2c01e805c814f)) (q (w 0x232c024803b0016 0x17645180110006 0x22d4053c0a711a9 0xbec005828b0022) (w 0x46ac0c440b58076 0x28c28190891bde 0x28340ee8349111a 0x4d4480890b118a))) (q (q (w 0xa2c05682fb094e 0x44465803b0016 0x39c666818e8147 0x80c86f85031af2) (w 0x22f450683330692 0x25d2061c0110076 0x38e36f81dd0382 0x209c05886bf1199)) (q (w 0x234406180e30666 0x2b434288190146 0xa2c01e805d016a 0x44465800b0092) (w 0xe201ec03b0006 0x29f401d4039952a 0x407c71d823a8093 0x3fa47958e7d088e)))) (q (q (q (w 0x1762b585cf0436 0x2282051c759115d 0x314401c813f101e 0xc465803d0cf6) (w 0x28c01d40398092 0xe402e80590093 0xc01e84a70d6e 0x1b6c07583c48073)) (q (w 0x1646e888b280b3 0x28e01d85cf013a 0x4202ec41b00b9 0x17445140ad829e) (w 0xf446580390146 0xb6a05ac003094e 0x27ec2818a7f03ce 0x1d9443e81a30162))) (q (q (w 0x31d419f80bf1326 0xe6433d85cf0682 0x232c01e80390146 0x2312051c0b50006) (w 0x173c6288059027e 0x46c400840598cf6 0x87402785ba816b 0x89c7708180809f)) (q (w 0x46340868e991f5a 0x77407180b5009e 0x173c2b788a11166 0x28c02c805d0ad6) (w 0x129c01e88cb0072 0x4205fc0110006 0x3ab443d40c38b46 0x38e00880b101ce))))) (q (q (q (q (w 0x13c5a482070219 0x1c2c07180ad01fe 0x2314343882315d2 0x2b601d856b0b9e) (w 0x3b6a027c04f2319 0x100c46a85370882 0x47fc240849f09f6 0x224c0278e991f5a)) (q (w 0x2fc06180ad016a 0xe4051805900ba 0x4446584a70cf6 0xf42b585cf0006) (w 0x111c04d80108073 0x1cdc132805d1fd2 0x238c407803b0ade 0x129c01e80390032))) (q (q (w 0xec00188cb0016 0x29240a84039919e 0x386c8c6803d8252 0xe403c803a809f) (w 0x66401c40598b2e 0x234202ec03b0b2e 0xe841398749193e 0x345483a87910892)) (q (w 0x2d7c0db803b0682 0x1c2c3be805d013a 0x2504410899f1046 0x165c01c86871032) (w 0x228a02ec03b00b2 0x17428b807982ae 0x165c01c8687102e 0xbaa02cc03b00b2)))) (q (q (q (w 0xe202ec1b70a32 0x208c3be8ae904da 0xec02c85970d0e 0x4d48c0871880b3) (w 0x205c49c8ae90022 0xb0417282e3002e 0xec34388230e16 0xec05c85190137)) (q (w 0x16445a409d8072 0x25848c88b488147 0x1a1c4118ae9023a 0xb0428c91810076) (w 0x205c49c882315d2 0xd1c01d80390d0e 0x122c141809d0672 0x91c46a409d8b2e))) (q (q (w 0x4404e80a31146 0x11447740ad894e 0x7541158035045e 0x4401d809d015a) (w 0x1164ad803580b2 0x824541409d9146 0x4415b809d03de 0x205c010409d8146)) (q (w 0x2740248157008e 0xd428b803b0d6e 0x28c02285970072 0x165c53980388043) (w 0x11e01a80458076 0x299a024c1cf00e1 0x13c450407184f2 0x84464404f9172)))))) (q (q (q (q (q (w 0x21240248878813b 0x274003918d007a 0x13c01a85970072 0x4402c8021008e) (w 0x238c70a88ee800f 0x1a1c40b89390032 0x1c2cb80390076 0x165c01c8063008a)) (q (w 0x2292010c03b000e 0x25040ab88a1006e 0x1c0108819102e 0x1a1c2cb80390a2e) (w 0x29f445c40358076 0x231417488ee806f 0x165c01c801911c6 0xd401ec03b000e))) (q (q (w 0xf401d8597006e 0x1c00c88d4806b 0x1e440b40378076 0x145c01d80210d0e) (w 0xf62cb8039006e 0x5a2022c1930075 0x229c4b48011039e 0xe401a8037007a)) (q (w 0x1c03180210b2e 0x1e01d85970072 0x2ba416087dd1169 0x8601d86871046) (w 0x2fb201ac007119d 0x12a01bc03b0a32 0x2fc478c895506fa 0x146408e8961006e)))) (q (q (q (w 0x24e44118ae9170e 0x226476288d1095a 0x4446a80b910fa 0xd43438817000e) (w 0x151431e40378076 0x3cec1a3809b14fe 0x226476288d1006e 0x4405c88d510fa)) (q (w 0x2064160848b000e 0x207c40388230e16 0xde010803b0d0e 0x136446a81fb1199) (w 0x5c3a28f3b03d2 0x47fc53f8319012a 0x3eb4155833306c2 0x2c40d68f5d077e))) (q (q (w 0x1c2c4af8a3706c6 0xb04411881915d2 0x440ee80b501fe 0xec0538ec4802f) (w 0x1a1201ec0070022 0x232c449803d002e 0xbec01080370072 0x5e01d82230076)) (q (w 0x4444e82090169 0xa7c1e882928043 0x34547ea878b20ea 0xd0428c81b716be) (w 0x286c49c88230efa 0x1a1c410899f102e 0x171c02e40378076 0x1c2c4a0899f006e))))) (q (q (q (q (w 0x208c40c88210efa 0xd41a0803b0d0e 0x46340c64037916a 0x17b201ec6cd108e) (w 0x17e408f86510ace 0x1efc3fb8da1007a 0xa5c468929f0db6 0xe841d383630536)) (q (w 0x212c0d18d1d1a2a 0x228c46a80670042 0x205c3be89411436 0xec34288231032) (w 0x286201ec0110682 0x24c451f8fe12252 0x11e33d87bf1b42 0x5242ab845f041d))) (q (q (w 0x7d4157864f109e 0x1b6c0108047140a 0x3b1445188d50cf6 0x232c01e85c109ce) (w 0x4445a8035006e 0xd600b803b000e 0x371a00bc0171145 0x21c0d1887d0a32)) (q (w 0xadc01d80111132 0x5c44a88cb11aa 0xffa01bc011006a 0x1dac43e403d8d1a) (w 0x212c32982b5007a 0x234428c815d095e 0x267c40b893901fe 0xec44a86831042)))) (q (q (q (w 0x2804360800d23fe 0xf64016403d8022 0xaac0f9823d0bbe 0x27cc7f091290cca) (w 0x46348ff800d007a 0x1a0450086c10716 0x235400880070076 0x5c44a88cb006e)) (q (w 0x32016c011006a 0x280436091ff0202 0x139c76288d5056e 0xec00b802d0b82) (w 0x88c0088035000e 0x203c45140178076 0x254c45a402d802e 0x2d5c45a40358076))) (q (q (w 0x840e882030346 0x5c01a88cb0022 0x73c0104035805a 0x232c008884910fa) (w 0xb400b8035112a 0x205a00bc8c90022 0x385c46540218642 0x16c471919b1166)) (q (w 0xb601d8007002e 0x4ea01ac96d11b9 0x201bc02d000e 0x8634384710042) (w 0xf623883211cbd 0xdc4ad88a5048a 0xb400b803b0a2e 0xb400b803b011a)))))))) (q (q (q (q (w 0x5c02d88d4805b 0x237201bc03b000e 0xf45ca4045808a 0x420428b803b116e) (w 0xdc00b8007008a 0xf403e88ca807b 0xe201ec0170076 0xdc00b8007008a)) (q (w 0x8400b88c68073 0xe401b803b0a2e 0x20c295871a802f 0xe401e8037005a) (w 0x5e01d80171196 0x312c77f81911dbd 0x13cc302877d15d2 0x130c7128823102e))) (q (q (w 0x3d6416086870f72 0xdbc1a0803b0d32 0x5e00b88c88043 0x2e7406882510e91) (w 0xec34c837515ba 0x2504411877d0682 0x22c00b402d9032 0x1ec01d40378076)) (q (w 0x1a1424c88a1006e 0x24201cc0370076 0x205c4b2882315d2 0x2fe201ec8a108fa) (w 0x2fa420a8375005a 0x1a6455283411b32 0x259400188191282 0x5c2538685102e)))) (q (q (q (w 0xe401e802d8076 0xdc01d80170d0a 0x3acc2378090807b 0xe0454589b30b42) (w 0x205c4b2882315d2 0xec00b86851032 0xb445080458d32 0x5c25380390006)) (q (w 0x342c040874e805b 0xc0c77f83a518aa 0x24a43be836d091e 0x35741a088191282) (w 0x33c05e8ae90582 0x1a14411870b186e 0x238c0ea822b0076 0xf401c8003005a))) (q (w 0xec00b8013094e 0x11f40738f84805b 0xe401088c68073 0x1c273887d1196) (w 0x5c253803b0006 0x218022 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,56081536172085),(2,25389360799403214108672004),(3,1892405),(5,123703179010133),(8,1245237),(9,17114521721),(10,2040039),(11,1753141),(12,17114497145),(15,12953264180),(16,38387269021401257349652508),(17,9150598470540177629269),(18,106115153993840),(19,14094852773213230522447),(21,9371900838335818244189),(22,105565330931765),(24,28412966787176825094217735),(25,1697904891965546503),(26,8486457106853230469175),(27,1032245),(29,983093),(31,1144030862041161821),(34,572014334193360949),(36,968380033294082101),(40,8560325187529149284488),(42,85836574302007384460206100),(48,100609676443681),(49,968390476238168117),(56,33854018585810625662386215),(57,7748194936498224836867085530775596),(58,67707667889925768629379097),(59,227057674862654),(63,8412670130558258044983),(65,1013416031312355440),(66,7933045821426577326212),(68,487303127007546920679568114115996318883884),(69,14429438073),(71,68009973514619386877108279),(73,1040449723704746036),(76,3468280650071422443539),(79,127008962437172),(80,1013428127954116761),(82,954868684588482621),(84,140203169374423),(85,1040432129505288244),(87,7748474770410060284051),(90,117108727005237),(93,517288686960484432227158532910509711613981),(98,968361891083747465),(99,76775681921134053354537133),(100,8458044610607422997860232032796716),(101,6936714435726596800540),(102,1080990919531593780),(105,136899399024664),(106,1008911875889078336),(107,1030021427609017415204690141204),(108,84122639949876),(109,1008922877649199168),(110,86321663205428),(111,954848893110820888),(112,117107988783156),(114,86321931657268),(116,84122639835188),(118,959350842464444468),(119,4686022490507453284431),(120,968391031631585332),(121,117108525670452),(122,117107988668468),(123,314473646385435442613838282814),(129,954863183070994486),(130,314473343563590142557753122836),(131,4685981958110806974489),(138,314473343821889596685405290525),(139,66526963752985),(141,436899197472964640),(150,631424684080498639506322423956),(151,9372062999814012846200),(153,136903627317395),(155,1080980466318450781),(156,1085493414815014964),(162,8486470664937220268185),(163,544997684231725141),(165,954846690396577816),(166,1441218405574565913),(171,15238051037011849756759),(175,63140905945606634144033648414097358894),(176,69517920609798189512097878),(177,959372835784204340),(178,8523427152895108882484),(180,100616052645941),(182,16712106225),(184,38387564191836529467064349),(185,136904298405940),(186,11806335077677747380245),(188,1860040527677186103),(191,4685981958111746515023),(194,743181909715222674),(195,105565801275548),(202,1860113651978985559),(206,1720444884764966935),(207,85770027671607),(225,7140240110045289805723028951760961),(226,4685981958109330374681),(229,4686017983608686911505),(234,819724409534857270),(236,940872816793842005703051935772),(237,1035897191648772182),(240,628948497785444761346194767894),(248,11611185204),(251,11074052148),(252,15369281588),(254,15384998938673102340125),(255,9002875899714097807412),(256,314470925859425772952711741462),(261,572004985794428957),(264,4949502224636011730335010926133384),(267,1085494519158964276),(271,594258371428564028665679585305),(272,38386863053417298511790102),(273,8456708182),(274,7748194939218935174332905525985324),(276,4464621025927757307959),(280,1099006412451815476),(283,1008875593884500054),(289,69827109380143),(290,7896161326732369788982),(293,968380035039068307),(296,14020966714974589665325),(299,1026889992394014806),(300,13134550210372348387373),(302,6715299459798464634904),(307,38387564200849228427862041),(309,702630819223224348),(312,6896623449200081049631919031623700),(315,127555161325607),(319,12819341489),(320,72543961761470703555387444),(323,118209782014004),(325,116556689252436),(326,87971199107218),(327,69825498374197),(329,277325772619590373231521382449),(334,15089724909611687182352),(339,1153027619761135761),(340,7221340040619295027379512805720073),(342,4685855836428371886109),(344,1013376444128559158),(345,572023680109650005),(349,38387490413872933992087596),(350,114861087494666588854722637),(354,8892402627797768077505),(357,1842018978516606982),(358,12282388532),(359,12550823988),(360,12013690932),(366,21103786600412696970201225015891206183),(367,29319587432452852163985428),(371,1035946124077375625),(374,604184865318366874887982850100),(375,103365100077108),(376,1098981675118133300),(377,1098981675118002228),(378,1098976176620339252),(379,9003029041897000099892),(384,819690320177823768),(389,968378385771470900),(390,7047507517102942773384),(398,1396149423549374486),(403,7220837431825299726623496554782752),(422,19345063877848428137775132),(423,33854018585813373099032620),(424,1697926885017354265),(426,106115557072948),(427,58337644372797387545436185),(430,1013430326977044532),(444,38385719337267581029810204),(451,4464580486932564516889),(461,13245334264205454123073),(470,136903559790678),(474,1085495065156059188),(480,1026875694917255192),(485,1085495068914647213),(488,34155475169369098644045873),(499,6896603643066257636832965005320244),(500,105565331071001),(507,869295345343234214),(509,224306412503116),(510,6896593738636850556526258238758964),(515,4464548961734501834777),(517,14021110830164813267021),(519,208915397189701),(528,81917106159640),(530,9150404801462549807201),(531,1098981673440272436),(536,38387564200851428122263638),(537,33854018585800178959499308),(538,1860056472005304399),(550,69827109290044),(553,1013396238089912372),(561,671102867079372822),(566,9445881507352281227316),(570,1878054376632188948),(584,70126146885091116624551996),(586,2190757759856118276640972260999188),(590,120960574849172),(596,108202919607636519708975187),(608,9150598488138068787264),(614,4686017992406525075511),(615,1711429986982141981),(618,968374536943902772),(621,111225344855152483302383633),(623,3579078225696647258134),(627,126459139006569),(629,1121518367436087502),(636,1711437684973281372),(642,13208377720165559361615),(645,1085495064552218769),(649,574473395282666427388329992221),(664,7785350241959946649652),(671,1144037465621504206),(672,38387564200851428122214485),(675,4685981958111746572348),(677,267919560943494719489967352392084668777455649122467844),(686,990909030104014900),(687,29319919527919614054105110),(688,106115556941876),(689,9445818456958974992544),(690,73753035317191154599231637),(696,1040453574142926980),(698,6936836650514047664979981656702980),(699,9408924968811555643564),(703,69521499733023047719583829),(706,8191322743262508384308),(707,77380624270623806024188077),(716,9002970490149544894533),(727,224854490456110),(734,114855812122218960081862708),(744,1441187618577842201),(746,4686017990757257240601),(747,136905372770529),(761,123709420413013),(763,103364361756724),(772,136904298897601),(777,8892375605650314879142),(783,9002812832822210338877),(786,38387896246749454301323311),(795,7859258815441166639156),(796,4686017992406927769704),(799,4686022487209253724189),(801,136896043286552),(805,314466089639638480372145266710),(807,1153054011127627949),(814,1927607717301207090),(825,5704687645),(830,16443547700),(831,16443416628),(845,208913316880444),(848,4685968444562810036279),(863,126038375674395365970059324),(874,1098981675117879348),(880,255041339906525182220868722709),(881,4685981962510329921594),(890,1396185707164516377),(891,216055242866692),(892,218254266122244),(896,224851335888900),(900,187473981046844),(902,4685909891720541683777),(906,554644290392720721813535465492),(907,2400525),(909,55313042265361691200700503),(913,13909417049207180025878),(914,124826276857168573766492182),(915,3547417),(916,3547421),(918,886449697400281292996817920007),(924,572023677492060185),(928,19042574141505591390339090),(929,217707194990636),(936,1013428127953821748),(939,66524816007193),(941,604168541830983634356594769972),(945,73751559406502079957729332),(947,1032486727188765481096786386996),(950,38387859393794253418922068),(953,132506655146159),(956,1396151622304055321),(958,3547457),(962,104465886789684),(970,126035018123768025208995866),(972,3318097),(973,572004986935320601),(974,1878068121400131634),(975,1896082519909613618),(980,9003038045795303719044),(985,572016532612694076),(986,1945605622263676948),(987,208915732987996),(989,4501491989479633952793),(992,1044961022799544372),(993,4464580488029660192788),(996,8227797349361487675424),(997,4686017987456105054240),(1006,1396163717603188786),(1010,3449189),(1012,15200626082875104337956),(1023,55011880726109111991148598),(1025,3136216726102398369804),(1027,3481969),(1030,4685909891718998056985),(1032,4685981958111746293808),(1038,9408969986661927780404),(1046,1085493419445878836),(1058,1098981675453677620),(1064,1085493419378843841),(1069,104465887019143),(1071,1121499673590530100),(1083,4685855845774891655188),(1095,1085494518219284663),(1096,12986944723789992697881),(1099,106115557154868),(1103,103915527053364),(1159,2398346975800010784797),(1160,1121496923536261172),(1161,140754200363060),(1168,229254953082957),(1172,3416421),(1173,34156213174254881670037540),(1174,292766415063351318),(1178,1044935730005196936),(1180,3383639),(1181,3383607),(1183,210015244525623),(1184,3416445),(1186,4501491996077509541920),(1187,4501460470880117825568),(1190,10330568524683647590420),(1191,1022603457747123634779745738814),(1192,4685864854623413837849),(1193,69827109331009),(1195,959382182505422900),(1196,14094708658023879335961),(1197,8523538487),(1201,1531277205459083284),(1202,3383679),(1203,3137917),(1206,69824827531319),(1207,819708464334544961),(1208,1098976177224319028),(1211,115457101710104355632791596),(1212,572023678968537113),(1214,8449577176787116400692),(1215,26297272838396777641328665),(1216,314473344117069035308554108988),(1218,38387896273767753061204000),(1219,4685981954812272091156),(1220,8486470664937018941593),(1221,6457112610508662448260),(1226,3416405),(1227,3579091736499086163988),(1228,69827109421148),(1230,4464580475937247166496),(1231,3514721),(1232,100617059221556),(1234,3449173),(1236,963886877013344311),(1237,3407993),(1240,17181909044),(1242,4686017983609290891319),(1243,1720444882952658999),(1244,1031422181135917108),(1247,38386973832963681350451225),(1248,1062976521022120100),(1249,19647332212727234408218646),(1250,124807187562548),(1251,14093884491596093440062),(1254,314473646274561299195126587417),(1257,117108257234996),(1259,314473646385435442613838397520),(1260,604184562939365055085472792724),(1261,9150274193224595308596),(1262,3320765255823988736044),(1263,124805576818740),(1264,959367336212602932),(1265,16712114228),(1266,1085497267937902644),(1267,1098981673708707892),(1268,117110606028852),(1272,1121517267924459668),(1274,117108257243269),(1275,1098981675453546548),(1276,1085495064552153221),(1278,564567156693471044645457993780),(1279,8855464059666629992472),(1282,140200551833772),(1283,125358620958772),(1284,3514709),(1293,3383655),(1298,4685981958111746310192),(1299,1031422181471461428),(1301,572023679639543833),(1302,959364588843016244),(1303,1121517267924459716),(1308,963875883843239997),(1310,117107921674292),(1311,100615582834820),(1312,959372834509135924),(1313,117107988676660),(1315,549485887474802717),(1317,9371905356780463620148),(1319,210015244443713),(1321,1261043633482833928),(1325,4501514516274065588301),(1326,572007734573498400),(1328,16712007893),(1330,38387564223371075929227312),(1332,3449175),(1333,8560325178182092259462),(1335,104465886666804),(1336,1076457079710187656),(1340,4501442454832206544928),(1341,4501442453731889610784),(1344,3689754181594427990020),(1346,990910129816969268),(1350,1031424931592904756),(1354,127008962683013),(1356,1148518521367576628),(1357,8560140531148065652900),(1358,208915732856892),(1359,131400163336247),(1361,968358592548855860),(1363,106390158035981836829073433),(1364,17181909221),(1365,1080989267109191734),(1366,29318849472630556088049689),(1367,32945590051500394952376348),(1369,63477898215836046079449322656922812460),(1371,841829452995846767745450549254),(1373,1031422181739896884),(1375,4501491978483175751712),(1376,1711434936193916973),(1377,945901049773382146248086618167),(1380,896316941429547060),(1381,4949482416688577839806934749454356),(1382,84122639843380),(1383,77380144830940264873164911),(1384,77380144857964065150337196),(1385,16107995245),(1388,959364588171894836),(1392,16712007732),(1393,2040037),(1395,125906363514932),(1396,3547447),(1399,124807187431476),(1400,990910129816936500),(1401,208923115077724),(1402,968361891083739188),(1407,1031424930250530868),(1413,38386973832974677137874969),(1414,508957339790188576),(1419,86321663098932),(1420,5460781243502124826676),(1422,572023677492043805),(1423,9372044968368912105524),(1428,1878051627853185044),(1429,5608481308422950846488),(1430,9445881516150925041857),(1431,783716505653289012),(1437,136905573802110),(1438,227806659927586938473215590408),(1440,959370086669557812),(1447,9002875899714299125812),(1449,4685887361626099081248),(1450,229256362557532),(1459,9224471039422963835027),(1461,824255499839086727),(1463,29319587441460051418726420),(1468,1044961021926613044),(1469,6715317487940734992405),(1470,1531271707766267929),(1473,1531270608053313556),(1474,66524816007197),(1477,136905574195425),(1479,33854018585804027250196524),(1482,7896161332229927927872),(1483,136904298733620),(1484,3121509),(1486,224308895670348),(1488,968374535333134468),(1489,544988887534706720),(1494,933433086857085603257308643353),(1496,109413689344135),(1497,75264044945690457300566068),(1499,1148524020133584948),(1500,8892375604550803234868),(1502,4169455102501000265774),(1505,4685981958111746293798),(1506,1031441424602669108),(1507,210015244443703),(1508,137999716352052),(1510,1878068120661958733),(1512,1098968479300739124),(1513,1148550409083945012),(1516,116009483796532),(1518,959367336950964276),(1521,1085494519158644788),(1522,116556286443604),(1524,572023680109609020),(1528,4464580491881843671062),(1532,572023680109625406),(1534,8855473099851636269140),(1535,1035945576267300947),(1536,1044962122310688903),(1537,544982286102372374),(1539,14093884496544566591535),(1544,9150598488138068492316),(1546,572023680378142780),(1548,1098968478964416563),(1549,210015244501039),(1550,1153045206041075745),(1551,1144019871287713966),(1552,572004987136647197),(1557,9002970472558433034292),(1560,13208364209916567396390),(1566,117659959222405),(1568,9150233644883486449689),(1575,954848893111279751),(1579,487303127007546920679568019529408759341100),(1581,1085494519158989007),(1583,279804977649934889141087371296),(1584,572023677492002848),(1585,819740898450972726),(1587,1035913683047817277),(1588,10469515325),(1590,210015244443710),(1599,8855464076159304409142),(1600,125352446664809),(1605,12214345791),(1610,15054254594134580666449),(1611,15385071003414905454628),(1619,4685909895569302077472),(1620,1396163717401862163),(1622,129661980063560699528552469),(1624,1585320401255964704),(1625,1261054627055607827),(1628,27808430076882417256439828),(1631,8855464081656862548032),(1633,210015244501051),(1634,1396149973036711961),(1636,1711437684973281340),(1640,208913383825467),(1641,208913383776285),(1642,118209782145156),(1643,1720444884831576111),(1645,4132476041012858945552),(1646,25390246427770735405735942),(1647,93997672215712058747043860),(1653,3088741),(1659,4685909891719199383577),(1660,1396185707164614681),(1663,13134550210374026240036),(1668,115465402853049207104331808),(1670,1441221704109482016),(1674,175926223003680),(1682,33853944789827131569438764),(1684,13134590744420476813348),(1687,208919893893212),(1689,14094852834786821201945),(1694,4501473983878291660877),(1696,9003038045797384093828),(1698,4685909894469454888992),(1699,572010485164507168),(1703,1585320401457291296),(1712,208914457829467),(1717,140204444647665),(1720,886461786031288140784654999584),(1723,130307430326404),(1728,235303676510300),(1729,2619698896935045136423),(1732,104465887019183),(1734,139653010940109),(1735,959354692097482888),(1737,194071923400805),(1742,140204444491991),(1747,4501491996077509025817),(1748,436896998315532343),(1750,4685981958111746310204),(1751,140204444647649),(1753,84122438541446),(1754,15385156571807825543213),(1757,8855464099249048592480),(1759,29319919527919614859411478),(1773,8486470664936548933766),(1783,87971199090823),(1784,29319919527919613383016470),(1789,32644576221330385949614105),(1791,140204444623077),(1792,118211795796118),(1793,299610809352780450746820124697),(1794,38387896215219308503482400),(1798,572023680378142812),(1806,13134590746619634556964),(1809,1540282755446259737),(1810,69827109437502),(1811,3431477246563149266988),(1812,12617964804669589348377),(1815,4464404830053214715926),(1823,1121517267790217349),(1825,1585320400517308441),(1832,12544222866020157857817),(1834,572024229395660865),(1842,1540300898193563673),(1848,544953148775776276),(1853,118211594543254),(1861,1585336894333091865),(1875,14093884491596093464663),(1882,11806208975238779346969),(1884,572023680713678910),(1885,544953148775776264),(1890,131956831363177),(1894,544971293066657824),(1895,4464404832802060869649),(1904,131957301805245),(1905,122060489285767),(1912,3579082729298288107545),(1921,572023680109568065),(1922,4685981957011295182908),(1939,4685959436814605000736),(1943,4685968444013859741728),(1944,7822239195717184176153),(1947,3468379734762796032020),(1948,999917328065290393),(1950,1008854150991585302),(1953,549492487161913373),(1956,544992733879058461),(1959,1441187619047645213),(1967,1148554810553598177),(1972,34156250045217882449068076),(1977,8560325178182897877156),(1984,188022595969049),(1988,13208413752811003355174),(1996,10330568524683177787400),(2008,106115557081140),(2009,131956697145449),(2011,69827109249079),(2012,572023680109625399),(2013,572023680109568055),(2018,8191322730618124664967),(2019,14094852773213029195801),(2021,115457101791187840623108118),(2022,38386900045993434497392686),(2023,38387564191824435174891568),(2030,3763342978061292322820),(2032,140200014872726),(2037,96768030212135),(2038,9150287705672744869909),(2048,208923115626623),(2049,999917329071923353),(2053,113945944521174806136946767),(2061,1540300897388216345),(2067,3763541157889266212870),(2068,16712081633),(2071,1720444884228038718),(2079,28715419661567709145317420),(2080,38387564200831634429632560),(2086,968374535937269896),(2087,436896998315261972),(2091,13134550210374361653293),(2093,33551012250551835888664620),(2098,3320765255824458620974),(2099,13909417055257715580957),(2100,1121518367771648213),(2103,16174760113),(2112,69825498456117),(2117,4685896380920317272089),(2120,77378373619194486019907685),(2127,116558702321757),(2135,140202833617053),(2138,12987016787982039916561),(2139,4685981957011630907447),(2142,1441256888481579040),(2144,1819524072808636460),(2146,13208422760010325221414),(2149,1860039978256965687),(2151,544988887064780855),(2159,1013398437112578076),(2160,1711434934314868765),(2167,103363288014900),(2168,1711434935388610605),(2173,14093884496544365289527),(2177,945897415875457571913424764975),(2182,10330469431197724491796),(2183,1720444882952626235),(2201,9371981942711529709673),(2203,1157565304919687264),(2206,1121520015226888349),(2208,125906699345972),(2213,16711688304),(2224,123705595469974),(2226,8486529178192438960152),(2228,13134824936549372452965),(2232,125358352932996),(2233,4685909891720541372436),(2235,9371630584422273048600),(2241,74961813396165574542417945),(2242,1031444175731146949),(2245,1540300897656692758),(2253,9371959417022582866041),(2255,8486515701484524347494),(2258,8301998720048258031644),(2260,824242854381551748),(2263,104465886683271),(2268,702640713217089569),(2269,100617260679231),(2274,549505681502937148),(2276,8486515702030119624841),(2277,633898146602546534286789836975),(2288,1720444884832100399),(2294,1261025489527685125),(2297,122060220711091),(2302,963853893275656326),(2303,10268852361),(2305,572023680512360510),(2307,118209782268051),(2312,126457864577158),(2313,9371972933319761895556),(2314,572023680512360542),(2333,1148522921024938140),(2361,123160135065756),(2362,206716307120229),(2363,572003886282571805),(2364,32643395485580735895830550),(2365,1099002018432000153),(2367,4685981958111746375745),(2370,38386973855493776128262164),(2372,1603343596663906372),(2373,53332153114649),(2376,123710025162956),(2378,2454332512987560175262018752946198),(2381,860291443818004616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722680 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243c3ba859b00ed 0xdbc1a080211e9e 0x420400b84a70006 0x235445a88a3005a) (w 0x8601d80170026 0xb600b80490021 0x9aa01bc28f006d 0xe6471802d0ce6)) (q (w 0x5c25380450005 0x291c2b188c6807b 0x232c43e81dd0dce 0xf401685c711a2) (w 0x5c253803b0006 0xe2001c6990022 0xdc00182370142 0x5c00984a70022))) (q (q (w 0xe45180210076 0x794151858916d5 0x126c073839507ba 0x24d433282d31b1a) (w 0x8645d8853f2352 0x38044fa8e7b05ce 0x2d46ed89892006 0x1c2a1806308fa)) (q (w 0xc094803b0026 0xe52010c0170022 0x481c05783110426 0x47fa016c2d5090a) (w 0xc09480072392 0x5a201bc0170022 0x4401088cb03a2 0x2c7401d40218006)))) (q (q (q (w 0x22c01088b510fa 0x4132010c0170076 0x5c00881dd006e 0x232a01bc0210006) (w 0x4401d814500c6 0x840018017000e 0x28f40424003806e 0xc4be847d13a6)) (q (w 0x460948a4a800f 0x4614124800305ed 0x2f8c62d8773105a 0x5e001867d0ad6) (w 0x26fc1b792950c95 0x1752010c1c90222 0x300400640378bf6 0x107c770821113d2))) (q (q (w 0x173c4e08a950f82 0xc0fc867d0ad6 0x1c8c07f894e8073 0x1a2c2fd836f102e) (w 0x2f14070800c8077 0xc166828715ce 0x342658ee2807b 0x2bc44be8bd10806)) (q (w 0xc0fc867d000e 0x262a003c00301e2 0x8d47b9823d03be 0xadc373856316f2) (w 0x1c0fc80170bb2 0x2ee41af40458006 0x11e00185d90272 0x12643989b510c5))))) (q (q (q (q (w 0x17c119804d02a1 0xd7c1ec825f001a 0x49ec5e88957059e 0x274c1778bd905ea) (w 0x12e00181f90cfa 0xccc2f089c50b19 0x234411488b4809f 0x277c56c82cf008e)) (q (w 0x23244e981f905de 0x1c00f804b1196 0x1e43288d30006 0x11e23b84e503f9) (w 0x2594111893f1195 0x30aa025c687102e 0xc520405985a2 0x1c08b804a80b7))) (q (q (w 0xc140588c188097 0x8d402982071f32 0x19f42ec82b7047a 0x176001811103f2) (w 0x1bd2025c04b1195 0x3ad42cd87751276 0x31a40dd89cd133a 0x1a641b788cf10fa)) (q (w 0x232411180170ea2 0x11445a40178006 0xbec46880171192 0xfa200bc04b000e) (w 0x1c9c57482fb00ba 0x11646886871046 0x1760d7836d1759 0x11400b4063970a)))) (q (q (q (w 0x18a44ce4017800e 0x31a40dd8abf139a 0x11643e869906de 0xe4762876d119d) (w 0x88c3a88045116a 0x189c2a1848b1192 0x122c02e40398006 0x256c01c40458d0e)) (q (w 0x1b341508a7080bb 0xbbc5e48fb12476 0x253475d80b100a6 0x11b443e884b0372) (w 0x235445a86df00b6 0x11b2033c0030222 0x17403340778dbe 0x1a1c41187270eae))) (q (q (w 0x1c02580170072 0x162003c00303f2 0x1c46940178006 0x232c3a888c8800f) (w 0x1eda01cc00310fa 0x1da025c5e509ee 0x2f7443240598006 0x17600181f91146)) (q (w 0x4600189d30021 0x228a02ec00700b9 0x1f0c43e4007800e 0x9fc8d740779192) (w 0x1e610c82350472 0x2b9c07980b100ed 0x1e42e08003007a 0x450400b8bc5001a)))))) (q (q (q (q (q (w 0xc166867d03f2 0x47841bd815e807b 0x12c34c8c6d008e 0xf400340479282) (w 0x1e57188d300ba 0xf600185030ab9 0x231c4698c690921 0x1f2425f404b800e)) (q (w 0xbd419985650cda 0x41bc8dc82cf05e2 0x49c11e80510572 0x85c84f867d00be) (w 0x1c09c85d903f2 0x29aa02ec0030d32 0x223203bc00d00ca 0x238c486807b8a26))) (q (q (w 0x427c10b807700ba 0x1c33e813917a2 0x17600185d903f2 0x52c4cc804f0921) (w 0x174439886710ea 0x17640fc80070cfa 0x234a02ec0031192 0x1c02e807d8032)) (q (w 0x644a9887480bb 0x2ec446408190e6 0x2160ea81db1216 0x854597909f0095) (w 0x2f4403b805f0472 0x1c06681f90cfa 0x2b0c09b404b8006 0xccc1118be90206)))) (q (q (q (w 0x1df400380e505de 0x259440c89411046 0x21e0018683102e 0x238a045cc6917d1) (w 0x21c84f808b010a 0x205c57489411436 0x1c34188231032 0x33402585c111a6)) (q (w 0xc02e81f9000e 0x12c003807c8097 0x2662025c0070102 0x22dc06d91c507fa) (w 0x265434c8543000e 0x17600186871032 0x206001801f1169 0x230a025c8650096))) (q (q (w 0x1ffa042c873003e 0x21e28b89b50d32 0x427c043807b11c5 0x640fc85d90272) (w 0x1ee001804b000e 0x241a043c9b51145 0x242c274814702ca 0x1c00c808711c6)) (q (w 0x1ee025807b0006 0x1ec43089b510e9 0x1ee02580070032 0x1c4708da91161) (w 0x17203dc07b0096 0x129c5ca85c103f2 0x1c00f8019118a 0x648bb405d8006))))) (q (q (q (q (w 0x12c02e800710ce 0x214001807b0602 0x238a025c00300f6 0xfa010c0190042) (w 0x640108e031616 0x1a1c65688208043 0x8445288b3020a 0x28ac47140218032)) (q (w 0x75201fc0070032 0x1c010875712a6 0x158406540218096 0x176001909f09e2) (w 0x174226804f1331 0xadc11a823d0086 0x238c33e81f90bb2 0x22dc00180070032))) (q (q (w 0x28ac025404f800e 0x2714058827080f7 0xc33e81f905de 0x1a1c40c8995010b) (w 0x64203888d0ac2 0x1ec4628003000e 0x1c00c804b009e 0x43bc006404f8042)) (q (w 0x21e001856113ce 0x271419981bd1a8d 0x21c43c8b7b1596 0xadc11a823d0086) (w 0x4d433e81f90bb2 0x1c08188a50096 0x6445980030d32 0x1c02780211142)))) (q (q (q (w 0xfe01f804a809f 0xde475c8165117d 0x101c22689990bce 0x150c46280d51182) (w 0x21e00180070032 0x101c04283571119 0x1a1c40c899500f6 0x84027803f010e)) (q (w 0x228c02580070032 0x250457983e68043 0x270a01fc003132a 0xfec14982cb041a) (w 0xdb4658892d1972 0x1534448842d0212 0xbb4177404b8392 0x1c33e8561009f))) (q (q (w 0x1ee00185d903f2 0xdfc5578cad1b01 0x44440681e1250a 0x21600186990d6e) (w 0x11cc2288bbd16a9 0xdf41bb87210ca6 0x32e409e8b6f05be 0x21e0d8810909d2)) (q (w 0x8f2010c02111a5 0x1c463408b8c82 0xdcc3a0865c811b 0x2dc65683430b3e) (w 0x35143868ca71e5e 0x72434c851722e6 0x13a048c00308e2 0x13e00180070cfa))))))) (q (q (q (q (q (q (w 0x13a010cae30041 0x25600181f90bb6 0xc003813910cd 0xae4767884c8137) (w 0x17c052823d0522 0x7e42ec8bd100ee 0x7c45b85970cfa 0x1c04d887f10ce)) (q (w 0x142c426409b8006 0x178434c8abf037e 0x4e42c6887f014a 0x7c45b867d03f2) (w 0x175c470828b10ce 0xc003802111b2 0xdbc46e856b0b96 0x175c470828b0136))) (q (q (w 0x237c46c801f116e 0xc010800710ce 0x27600182f08137 0xbca050c00305e9) (w 0xc1aa40a38006 0x29e00182ee814b 0x362056c00301e5 0xc07040af8006)) (q (w 0x2de00180e8816b 0xb4205cc00301e9 0xc0f640bb8006 0x2fe00189e2817b) (w 0x19f2061c0030cfd 0xc16640cb8006 0x34600182ce819f 0x211206ac00313b5)))) (q (q (q (w 0xc42f40d98006 0x386001878481b7 0x2442071c003113d 0xc57040e78006) (w 0x3ae001891281d3 0x1d8a079c00312e1 0xc4dc40f58006 0x3f6001881c81f7)) (q (w 0x27da080c00313f9 0xc50341058006 0x43e0018740821b 0x28b2002c0030009) (w 0xc53741138006 0x47e0018bd28233 0x2a12090c0030da9 0xc54641238006))) (q (q (w 0x4de0018aa2824b 0x26c209dc0031575 0xc578413d8006 0x5160018af4827f) (w 0x2c5a0a4c00315fd 0xc58c414f8006 0x5760018b1e82a7 0x26820b2c0031655)) (q (w 0xc1a641678006 0x5be00189e682d3 0x2d020c0c0030ea1 0xc5d941898006) (w 0x63600183788317 0x2e5a0c7c0030c6d 0xc4f441918006 0x65e0018bb68327))))) (q (q (q (q (w 0x7fa0ccc0030841 0xc55741a18006 0x6ae0018a42834f 0x5ca04fc003013d) (w 0xc3ad41738006 0x6ce0018bd8835b 0x3b20dac0031591 0xc14040ed8006)) (q (w 0x6fe0018530836f 0x58a08ac0030229 0xc3b341638006 0x71e001835c8383) (w 0x2b3206ec00301b9 0xc07241cf8006 0x74e00189d281cb 0x16120eac0030ac1))) (q (q (w 0xc0fc41db8006 0x7e001801e83bb 0x2bba0f0c003084d 0xc05541e38006) (w 0x79600181f68157 0x7c2030c00300c1 0xc26a41e98006 0x7b60018bd083d7)) (q (w 0x8c209cc0030271 0xc8a041ef8006 0x7ce0018ae683e3 0x114a0fac0030bed) (w 0xc5a741f78006 0x7ee00183b483f3 0x2a620fec0030b79 0xc4f241ff8006)))) (q (q (q (w 0x81600182868407 0x2782104c003112d 0xc513420d8006 0x33600180cc841f) (w 0xc02108c0030781 0xc10b421d8006 0x3c600180f0842f 0xc2a049c0030125)) (q (w 0x19b425d40038006 0x13402880070aca 0x7b403b805f0472 0x234a026c1dd0196) (w 0x40a402688c90016 0x41bc06880a11196 0x7b403b805f047a 0x7742cb80210196))) (q (q (w 0x234404d88650bb2 0x14601088ca809b 0x241c7b982910559 0x13c10b8187110e) (w 0x1c0ee85d90272 0xd0c1a74077803e 0x26045fc9203066e 0x61e0d48b528273)) (q (w 0x1c00c804d00ed 0x1c10b40778136 0x13403b88bf0137 0xd140c34077803e) (w 0x26c482418789ea 0x14402685d7042f 0x26c437407780ee 0x33203bc04d00ee)))))) (q (q (q (q (q (w 0x13403b8903000e 0x2504697803e809b 0x175c469403f8d32 0x1de028804d0eae) (w 0x337c4ca8bcd156d 0x25fc18383e50eca 0xa2411a409b8222 0x89e15b82c51ee6)) (q (w 0xadc02790010c8d 0x38942fc88b50dce 0x20644a085d903ba 0x14403b83810d0e) (w 0x10dc03886f4809f 0x1c634c86bd1c4a 0x1c00c804f11a9 0x47cc00e80fa809f))) (q (q (w 0x10c233921100d2 0x8d411e9291044e 0x85c15b88510b2e 0x7742ec804f1186) (w 0x175c03b804d026a 0x23c464404380a2 0x13e00380192336 0x23e00385d70981)) (q (w 0x14c27a81a51679 0x8f46088fed08e2 0x1ec47688e1023a 0x7742ec85d7056e) (w 0x13c0478007026a 0x13402880770086 0x22fc00a84c08087 0x13e5718908809b)))) (q (q (q (w 0x10e451804311a1 0x1a600e846700d1 0xea03bc1d50145 0x10c31388dd1d8a) (w 0xee0038ae311c2 0x47cc093820f0019 0x19442d383df097a 0x17ec4e386bb0a1a)) (q (w 0x3ae203dca1b12ca 0x394053408f86de 0x438456188870666 0x205c3be894112ca) (w 0x23c34288231032 0x1a640ee80430076 0x205c1c0807a8077 0x7b401d88bf0d06))) (q (q (w 0x3b140ee80cb003e 0x21ba01dc0430c4e 0x189c762803b099a 0x2b8c469403b8086) (w 0x189c00380cd0076 0x3b1401b403b8086 0x233c01d80430c4e 0x1c0668ae311a6)) (q (w 0x234a01bc0430c4e 0x1e5201dc86502e6 0x1494271847302b6 0x1c4d4407b8d3e) (w 0x33601b80510be6 0x4ba07dc0510076 0x33400380370d6e 0x26c1488276819b))))) (q (q (q (q (w 0x1b9445a836f2082 0x11c419980ef1552 0x176c4648095119e 0x3ec34c80cd002a) (w 0x10c2b781dd011a 0x23b201bc03700a2 0xa2c4704043875a 0x234c01b822280a3)) (q (w 0x23b400c88ee812b 0x6400588f88137 0x144010809511a6 0x7da010c007006e) (w 0x39401bc1d1018a 0x865718020812b 0x316439801910e9 0x228a066c0192335))) (q (q (w 0x176403c40218042 0x237c43381cf01df 0x7cc0f881dd000e 0x42f418840fb8042) (w 0x39c441180ff0efa 0x7c419980cf0d0e 0x8403081f30162 0x5240f6800c825f)) (q (w 0x52601081dd0196 0xccc0038a5d0189 0x8140a4806103e2 0x13d4571815b8042) (w 0x7cc102814902ca 0x3120b2c0fb0042 0x17048b980790292 0x1a0400580011196)))) (q (q (q (w 0x2c40f881dd000e 0x316464802103e6 0x21cc48480ef0291 0x3be01081f103ba) (w 0x176c03c814901a5 0x3ec0b280c501de 0x1840f881dd0ade 0x2b8c47040d38042)) (q (w 0x3be0698007025e 0x17042ec80e3043d 0x14c18a823d0426 0x1c9c1d0814306c6) (w 0x3fc41182910efa 0x77473886871d9a 0x7cc05881f10666 0x3bc069802100c2))) (q (q (w 0x56414983a280a7 0x10b420684c70336 0x1ca47218d4f02f6 0x200c3da87770f9e) (w 0x23dc44584e908ea 0x1840f980b10666 0x38c02980ef01a6 0x7742ec8a9b0426)) (q (w 0x3ee01081f1019e 0xa400e808b0405 0xc94070812b01f2 0x3ac6ff80c70492) (w 0x2a6c10980e301f6 0x27c06780070bb2 0x4d40f981f103ba 0x14c027802101a6)))))))) (q (q (q (q (q (q (q (w 0x25dc0368858803b 0xc4466a89f906ea 0xf2c1248319064a 0x269424b83c700aa) (w 0x1ed4417883b0e52 0xccc54e803f1006 0x241403081f30162 0x38c44584f5013e)) (q (w 0x7742ec8a9b0426 0xa601081f1019e 0x15dc327806903f5 0x1764014890d0db6) (w 0x81400e8ae31212 0x34c09a802103e6 0x23da00ec05301de 0x2a02014c8ed2516))) (q (q (w 0x269466d8e5100d6 0x1444401882f081a 0x29e44408a9d085a 0x15bc8b984e914f6) (w 0x7cc05881f10666 0x3bc069802100c2 0x239201fc699003a 0x7cc058803f0e2a)) (q (w 0x7454d821301c6 0x176406781dd01de 0x349201fc02103e2 0x20cc20686b504b6) (w 0x1f3c50485151122 0x258c08d89971006 0x23bc015888d08ea 0x84c071803f11f2)))) (q (q (q (w 0x17640148dff1536 0x77406780070ade 0x7cc05881f10666 0x74029802100c2) (w 0x14c02780d301de 0x4ec06e800c8053 0xae01081f3019e 0x222201fc05311a5)) (q (w 0x242c0a7847110ee 0x175c7af807911d6 0x74014803f0bb6 0x7c40ee80cb01de) (w 0x7601081f30162 0x840f882091169 0x56a00ec01d0053 0xac0a4800701be))) (q (q (w 0x234a015c021040a 0x4382015c02b025e 0x26544a08b830ca6 0xae571802a807f) (w 0x27c2bf84751355 0x7cc05881f10666 0x23400e802b0042 0x23b482788f6809f)) (q (w 0x1840f980b1009e 0x13e046802b0042 0x3148cf81c50199 0x7c4199809f000e) (w 0xac0108061003a 0x216a029c04f011a 0x52402f82192536 0x840f881dd019e))))) (q (q (q (q (w 0x234083801c80ab 0x23b4010809f120a 0x14c02a88730056 0x53c502885a80d3) (w 0x840f980cf024a 0x1a60298069121a 0x81c1d186332189 0x47f4188831306c6)) (q (w 0x1ad426785e51ed2 0x20cc34d8cd10d62 0xfc50487770fde 0x30446278b7d09ea) (w 0x23b402a887300d2 0x1c0278053120a 0x7c4199809f019e 0x8403081f30162))) (q (q (w 0x2b8c046801d0056 0x7c43340078052 0x60c0aa401d916e 0x30c6a080ed03ea) (w 0x1c09f81d308fa 0x64c090800c8043 0x79405040298186 0x682015c0c30172)) (q (w 0xac66a800d016a 0xfe06180cf040a 0x23745fe839b1f11 0x4a418982070126) (w 0x1c46d80cf0c4e 0x14e4a988ca809f 0x234a02ac92920ad 0x32029c8b500a6)))) (q (q (q (w 0x7a41244069816e 0x2bc09b80a70656 0x1ae60f81f5001a 0x17044ff861322c9) (w 0x85428f838117f2 0x78c00680d10492 0x7a40f281930146 0x2b402d81d5043a)) (q (w 0x30c1cc801f02c6 0x794053406d800e 0xa2045c00d00f3 0x23606782050412) (w 0x13c4046863f0439 0x219c036885d0d32 0x1e2036c01f0732 0x22a03cc00d0172))) (q (q (w 0x28ac451408b829e 0x92c006409f811a 0x2d610281e903ca 0x1747458d930049) (w 0x28ac4528205016a 0x1b404f800711b6 0x2b403b405d80a6 0x64c03c406d8186)) (q (w 0x17602e88ca80ef 0x2ca203cc01f10c9 0x15344a287cf0af6 0x28ac03c8052813f) (w 0x25141c181a68173 0x6c428f8e051a8e 0x29a062c1030d32 0x31410280b5029e)))))) (q (q (q (q (q (w 0x3161cc816b03aa 0xacc0d8851f013d 0x944558b7b0d32 0x1c245909f003e) (w 0x1a0c0db88aa818f 0x31c313835124ea 0x1e424580c5213e 0x419c93a40c5800e)) (q (w 0x17405c80c4818f 0x171403840b980a6 0x24844ee8db50b92 0x331416386591032) (w 0x9e44ac85250a5a 0x205c4b281091f96 0x208c57486f50702 0x21ac47880718d0e))) (q (q (w 0x2e402e8007003e 0x31c012405d80a6 0x2d4053814f1106 0x17445482050412) (w 0x1c02980b911e2 0x48c470405d9192 0xe0465384d909d2 0x7c43981b10a3e)) (q (w 0xbec47b842511ee 0x2acc44789048173 0x286c4b2833b1212 0x178c04f888b00f6) (w 0x1f3c3e68d470bd6 0x13a479380b1029e 0x238405389471a9e 0x2d40d8851f0412)))) (q (q (q (w 0x2e44588205011a 0x23fc34c801f10e6 0x174476800711ee 0x1c466405380a6) (w 0x5740f28ba080bb 0x2fc102814f01ce 0x2e605f816c813f 0x8640d540c580a6)) (q (w 0x1bbc09e40c78626 0x14c35b80c50197 0xc0f5806a818b 0x41a493984ea80d7) (w 0x231c05689f0819b 0x233c218854109b2 0x452c0038015119a 0x28ba068c053018a))) (q (q (w 0x11f435b8e3f2426 0x14fa069c007019a 0x33435b80d324e6 0x2332066c0d100a6) (w 0x33484f800702c2 0x3148a5801501a2 0x14e46488cb00a6 0x22f2062c12902b9)) (q (w 0x33600388ff136a 0x14c46989b51169 0xaec3cc81c281a3 0x36d44cf840b2182) (w 0x20841b486051282 0x1a0c5fc92151032 0x1a6428b85c50ace 0x7e400640d380ba))))) (q (q (q (q (w 0x23ec45580ab041a 0x59a055c0070186 0x33c1068113147e 0x3d418740dd9146) (w 0x21e444380cf0436 0x30c0e980dd01bf 0x37634c85171e86 0x55c03087cd1a9d)) (q (w 0x145c47d88ab11b6 0x40c72a40e1800e 0x2e8c46e40e78d32 0x353c46340eb8a2e) (w 0x18407581570f9a 0x219406e80e70a2e 0x3502069c8b501a6 0x74c0df820d0186))) (q (q (w 0x3761068a3f000e 0x181c2f5810f0f39 0x329c6df80970f9e 0x45cc6a78f2f1e4e) (w 0x374470847109d2 0x21cc34c85170ace 0x230c458806111fe 0x19411c4097800e)) (q (w 0x174c1898a3f03ca 0x33c04b89050436 0x34c48488731162 0x336a04bc0d100a6) (w 0x2a9c2a881cb09ba 0x25944cf840b1a12 0x206440b88211282 0x14c28b81c90d0e)))) (q (q (q (w 0x34e04b88b50d32 0x12746bb91712395 0xa941998d4509b2 0xac05681130146) (w 0x1c06780530186 0x1f340ab890481bb 0x23842748d4f0122 0x7247a1888b01ba)) (q (w 0x34c48488c31162 0x34404b86990dda 0x24602985170d6e 0x2fc05c86ef0d21) (w 0x416a048c6b70122 0x26142af831b0696 0x137c6f88947194e 0x1a6428b81bd09e2))) (q (q (w 0x1b40f287a8812f 0x222c05cc05b015a 0x4447db88ff012e 0x244061805300f2) (w 0x9410e40d1800e 0x34e00f839910e6 0x2e600380c30171 0x37645180250121)) (q (w 0x23fc445810b012d 0x34406980b901ba 0x34600380530122 0x21cc433802504b9) (w 0x13a404240d3803e 0x3edc47f88e1012e 0x3cc2042c0070222 0x4a2c4704025804a))))))) (q (q (q (q (q (q (w 0x3440698085004a 0x452c048839900a6 0x17247dd40258122 0x17c0e68d8e810b) (w 0xccc85a807710b2 0x21043d9888b133e 0x230c4db836f1e86 0x12406685e3010a)) (q (w 0x632024c6990a2e 0x305440c865700aa 0x49d42e48bf917e2 0x22f446180970bc6) (w 0x145c0248cf70222 0x126003802500a6 0x21b4055871b1155 0x156003851711fe))) (q (q (w 0x102c4ee90f11169 0x9ec6648d61221e 0x48544a08965133e 0x205c410900b17f2) (w 0x145c93a85c91032 0x63a042c5e30d32 0x8344a28a3f037e 0x21cc06a88b100c2)) (q (w 0x1542f180851186 0x1a6401280530a2e 0x460a02ac0490916 0x39946da4085800e) (w 0x3584887840b13ba 0x25944cf827b1992 0x2fe490a89411272 0x206440b88212016)))) (q (q (q (w 0x1a6428b92750b92 0x46ec3d940918bc6 0x2b410980a30666 0x3d0c067888b0226) (w 0x178c04888c31162 0x145c0248055010a 0x30c34c802500a6 0x22dc4da88e08093)) (q (w 0x51c070405592da 0x1c47f88bd11b6 0x48540ab8bfc810b 0x172440b8001048a) (w 0x189c28b84a724ea 0x22c40308f268157 0x178c05588c311c2 0x12402a8517010a))) (q (q (w 0x32a024c02500a6 0x12401286270d6e 0x1564b688c68093 0x58c042cbc70439) (w 0x45440b885d12ca 0x21cc10892750b92 0x2ae003801f0732 0x17451580971115)) (q (w 0x12405581110172 0x221204bc053004a 0x22ac0db8163022a 0x2e6003839911fe) (w 0x22c40b18da71115 0x25c05c85e30122 0x189c02985170156 0x25e34c8049004a))))) (q (q (q (q (w 0x116464a824f0539 0x1c944eb8a651052 0x2ae2a385c30c4a 0x178c34c8517110e) (w 0x233c39287e88173 0x369c05c805b03ce 0x1a6428b805d0bc6 0x7c4328111002a)) (q (w 0x58c45140b98732 0x1742f18da710fa 0x7c43286990a2e 0x9402980970172) (w 0x3a9c32140978092 0x20a40a9896510e6 0x52c4c384f90162 0x7c1cc821110ce))) (q (q (w 0x6dc00040b9800e 0x1c47f88db1156 0x3c9c1538c408197 0x369c47088b11116) (w 0x15406585e30122 0x189c28b86b70dd2 0x12404b80b90d32 0x23ea02ac053004a)) (q (w 0x24600388db04ce 0x4444b680ab11b9 0x2442f186990a2e 0x25c03a80b88123) (w 0x1d602980250092 0x261c10480b10209 0x1a0403a8be5115a 0x15400a8091017e)))) (q (q (q (w 0x1241cc80970172 0x964658053004a 0x33c06180c702b9 0x74c0e389d88093) (w 0x82a029c0c308fa 0x49ec4428055868a 0x21b401282110186 0x9400588db000e)) (q (w 0x2462e282bc80eb 0x14945ce85af03b1 0x2fe401285431e92 0x24434288191282) (w 0x206430289291282 0x171431286852406 0x25e34c836f0916 0x30c0c0927b10d1))) (q (q (w 0x221c02988808157 0x2ac04b8865170a 0x2322029c05d004a 0x25e1cc88a3007e) (w 0x2ae35b801110c9 0x36ca029c053012d 0x7440fb8fc5028a 0xdc43e409781ca)) (q (w 0x9446381870332 0x3ce40da81da806f 0x2fe4286809710f2 0x2e601283751e92) (w 0x1c451809309cd 0xde02980370172 0x4e4029c09113b9 0x2fe466b84370a4a)))))) (q (q (q (q (q (w 0x24a41ba87cb2406 0x1df4686881712ca 0x20644a090f11046 0x24e02e86990d0a) (w 0xde43280371191 0x2e65a984d9027d 0x61c1a281a911c2 0x31e01280951116)) (q (w 0xd140d480b911bd 0x7bc0fb8889030e 0x31c05f8b8b01d2 0x49dc46340b9804a) (w 0x22c4445803f00c2 0x2560128399012a 0x4cc10280690189 0x25405f8b8b115e))) (q (q (w 0x1a601286b70172 0x1a4438902910e5 0x20401280371192 0x1a60528586806f) (w 0x13dc433818110b9 0x942f48e0d09e6 0xde01b88648103 0x24a052c0830439)) (q (w 0x892049c037035e 0x389413a8d1504a2 0x1a640d7837518c2 0x20644a088230efa) (w 0xdc343881712ca 0x24e02e80930b8a 0xb1c6da8053171d 0x14b429282790cb2)))) (q (q (q (w 0x17547dc86f519f2 0x2504494882315d2 0x1a6402e86851032 0x22dc0c0887a80a7) (w 0xde02980368173 0xadc0348a9f15a1 0x9435b88b50dce 0xdc00385c105f6)) (q (w 0xac401240378126 0x234c46880370126 0x3201bc0252052 0x8140a78cd5005a) (w 0xde01b88d0805b 0x14e00f820500d5 0xda035c0c324f5 0x28fc0df40939e06))) (q (q (w 0x874067820d03fa 0x13040e98699178e 0x3162538025003e 0x3144318bc70149) (w 0x205c4a089650126 0xdc01286851032 0x29603588c68127 0xafc30f820b10f9)) (q (w 0x293c4218ae90fba 0x9400580a50186 0x4741a28220818b 0x3148d281a90a56) (w 0x9400580a5094e 0x74c02a80de818b 0x2c05283990186 0x2c06288c7004a))))) (q (q (q (q (w 0x219400f88b5004a 0xdc02e80930b8a 0x24e01d802480ab 0x256c450405580aa) (w 0xaa2052c03712f2 0x25e401b40c583ce 0x90c66189dc8197 0x24421a8db50a56)) (q (w 0x20644a089290ace 0x24e48c5869912ca 0xdc02e8687102e 0x3f1c2e98ace819b) (w 0x24e4066895b115a 0x42c343881712ca 0x943738069006e 0x1c35b80a5056e))) (q (q (w 0x17046998ad0819b 0x1b9c15b8069019a 0x24e401286b7014a 0xdc343881712ca) (w 0x330c0394069800e 0x259449c852b1f02 0x36d401b8687102e 0x24a42b38091086a)) (q (w 0x205c34c88191282 0x1ce01b805d0d0e 0x388c6618c1b0865 0x24601b852b1f8e) (w 0x406c04886571b69 0x259449c881900e6 0x17401b8687102e 0x14ac0ab88be80e7)))) (q (q (q (w 0x1a403985c50106 0xdc3438817004a 0x234c02a80cb00ba 0x1563388100806f) (w 0x7e42e801f10f5 0xde0129029006d 0x754281805500d9 0xdc4684055800e)) (q (w 0x1a605680a2806f 0x2fe45f48c1d1339 0x15c46334073804a 0xccc012809703ea) (w 0x32040398bf90a1a 0x1c1b78037011e 0xdc31386eb018e 0x20e46486b70732))) (q (q (w 0x180419b8343207d 0x30540408bf90c06 0x178c2e48e0d0c72 0x20c434886d10e6) (w 0x1c01b88a306de 0x206406488848107 0xcdc1a186030c02 0x1cc9018685068a)) (q (w 0xd8c04a804f1f66 0x44094800322c2 0xdc31380250d6e 0x4192001c00705f6) (w 0x219c27086030c02 0x2ac7068639182a 0x21cc2f185c90102 0x1bac464800310da))))))))) (q (q (q (q (q (q (q (w 0xdc31386b70106 0xea001c0070732 0xe01280030d02 0xdbc817896721c1) (w 0x22ac44288fb11b6 0x460038699006e 0xa027c14d0005 0x32445240738e72)) (q (w 0x180c19b83430302 0x3054805881910f2 0x2aac34290670c72 0x189c01288ab18fe) (w 0x1cc0038699006e 0x389c463407391a6 0x480c296862d1c1a 0xdd43e591e117f2))) (q (q (w 0x1df4686881712ca 0x20644a08ac11046 0xdc34c8c810d0a 0x1841cc803f000e) (w 0xe4463408180e6 0xb4004808a8073 0x2afc19983451116 0xe6435b820506ea)) (q (w 0x23fc2f1869900c2 0x1cc0408007006e 0x1ce21580888013 0x159c93f839b01ee) (w 0xdc2f186990bf6 0x1a4c2e08015119e 0x2afc1a18337017e 0xdd434c80370bc6)))) (q (q (q (w 0x228c0018009035e 0x250406b408180ba 0x22141a290e10182 0x1c03080cf11b6) (w 0x1a646348abe8107 0x20c1ba80370bc6 0xe6435b803f013e 0x2404080610d32)) (q (w 0x1df402740038006 0x23b42e486851046 0x1c00188e7006e 0xa6419b80728013) (w 0xe6c5128dad01ee 0x17ec2e1856724fe 0x178c004801511d2 0xc47380370d32))) (q (q (w 0xc453800706de 0x235c06180688013 0xcdc1a18a390192 0x206480586030666) (w 0x17243428639182a 0x1a6400480cf0732 0xc47380370bc6 0xd0c62b404f800e)) (q (w 0xd8c55f8a25066e 0xe6c6188207061e 0x10c2fd85c30ace 0xdc34c85e3009e) (w 0x33c17d800311ce 0xe003800900c2 0x3940a28185014d 0x21ec012886321be))))) (q (q (q (q (w 0x419c19980b900e2 0x22842f18685182a 0x189c01288bd197e 0x2600380370006) (w 0x942a190670071 0x17401b85c90d0a 0x2402e807900e2 0xc45a40099146)) (q (w 0xe40c888d28073 0x2601280090073 0x300c70686e30339 0x221427a807b19a6) (w 0x2d446d80a7029e 0x6dc1028209011a 0x20644a080370c4e 0x1c343881712ca))) (q (q (w 0x2400188bd0422 0x53c43e4043800e 0x81445a80b5014e 0x17242f18c150666) (w 0x17243429067006e 0x2401b80030086 0xc01c80248007 0x260eb80548007)) (q (w 0x1d4001c0031191 0xe60018979000e 0x205c4b28a4f0005 0xdc01c85c90d0a) (w 0xc4ad88aa8073 0x2140014043800e 0x962027c81712ca 0x419c0af8169081e)))) (q (q (q (w 0x402c012800b0a86 0x440c40c89411252 0x178c34c881f100e 0x259401b85c90006) (w 0x4448c5831d102e 0x2ba42f18c150072 0x1a1440b89391046 0x15600180370b92)) (q (w 0x2284122800910f1 0x1a14027906700aa 0xdc01280430b92 0x2601c8003094e) (w 0x24e44b28027008d 0x1a144428819102e 0x22f446d81b702c6 0x2c01b86270a86))) (q (q (w 0x2401c8003004a 0xfdc43d400b800e 0x28c10c81e9015a 0x33c0618029013a) (w 0x9c0ca919e804f 0x205c83386390bf6 0x172460a86850666 0x129c01b800b0bc6)) (q (w 0x2401c8003004a 0x2e1998f048013 0xdc0b88177216d 0x6c37b40278006) (w 0x32a494485830f46 0x34f4574892908b6 0x3dc421883b0536 0x150c1b790fb144a)))))) (q (q (q (q (q (w 0x5fc2f18699004a 0x49fc1f285670bf6 0x24a00dc003006e 0x319c78240298012) (w 0x22c44ad80028073 0x2e6466440438012 0x79c2e083331a52 0x6cc1e386930146)) (q (w 0x2b401e849d0ce2 0x9406180370a06 0x319c0dd9278807b 0x170c00d4047910e) (w 0xdbc08880470037 0x11e01b85e30006 0x204493f82dd1b59 0x11c63188ad1786))) (q (q (w 0xa40218015007a 0x13e02e8003006e 0x238400180230049 0xa011c04f0012) (w 0x78202ac00700fe 0x37bc032800d0016 0x9407281d103ee 0x2e05f8003006e)) (q (w 0x154005801b10dd 0x218202ac015006e 0x13c02a88ab0016 0xda005c0070046) (w 0x3084443401b8036 0x54001801b11ba 0xda414c8d8280ab 0x36b44088bc306e6)))) (q (q (q (w 0x1544568c6324fe 0x8c00a800b0022 0x23ea005c04f006e 0x5401b88db020e) (w 0x1a600380558006 0x20f453490271c51 0x5bc0458c07005e 0x1a6401b83331f9a)) (q (w 0x1484293801b06de 0xf42038c0032116 0x1c47e78201058e 0x422c52d85270a42) (w 0x1a400d88dd17fe 0xdc00184a70222 0x6e34c80bf002a 0x2294034c1071159))) (q (q (w 0x2c00180370036 0x6e0278023002a 0x11c452895110f1 0x8c00a801b0022) (w 0x2e02780030016 0xbf450d84a90f3d 0x151c5e18829105e 0x151a008ccc91b5a)) (q (w 0xc01b852b004e 0x190c01e801f0037 0xa00fc0070422 0x170c2fd86990022) (w 0x21ea008c567006e 0x10c45e803d0036 0x9430480070016 0x6940b840238086))))) (q (q (q (q (w 0xf44438003006e 0x2c00f802311f6 0x228c0038043002a 0xc4b6801c803f) (w 0x93c129892a803b 0x189435087bb02d2 0x159c00884710bf6 0x22dc02685e30b86)) (q (w 0xc2538025117a 0x4600380370d32 0xc01b810711b5 0x6c43e4023800e) (w 0x94011909103ae 0x443728035006e 0x540018025003a 0x2294034821c8023))) (q (q (w 0x10c00a801f0022 0x2e0058003006e 0xdc43f8107110d 0x82403b40118006) (w 0x2600488d28037 0xe401b8c691b59 0x4641b1805d007a 0x1240868a3f0262)) (q (w 0x129c01b86b70056 0x2400a80cf0006 0x2200ec0070016 0x36a00fc00700aa) (w 0x20ec199892922d2 0xc3c1b1902f1b5a 0x170c1cd8c31040e 0x2c00480cf0bf6)))) (q (q (q (w 0x1e6a011c0370bc6 0xa400f802317fe 0x5400184a7003a 0x182445a401d8012) (w 0x8e00e8009004a 0xc01b8107118d 0x42013c0290046 0x2ffc45f913d0f76)) (q (w 0x7c2f1802711ba 0x9400e80230052 0x540058003094e 0xe01b86990012) (w 0x23c493d8b851109 0x240400c80c3219e 0x23fc001800704ae 0x1d5c003886d000e))) (q (q (w 0x2600388ff1156 0xc434801310e9 0x6240fa87a88017 0x1dd40ba4011800e) (w 0x146477890cb1e6e 0x47b4002401d86da 0x432c79b871f0132 0x7240888519003a)) (q (w 0x760018222800b 0x8409f80a90a11 0x74469401f81e2 0x24844cf804a8043) (w 0x8e27487650ed2 0x1b842f5834324f1 0x32e449680230ef2 0x13a40e4810906da))))))) (q (q (q (q (q (q (w 0xcdc1b283a08047 0x1de40648764804b 0x1744370851d052a 0x178c2e180871bf6) (w 0x72401284e9161a 0xd140e48aac804b 0x1ac86788ca804f 0x1714000805110ca)) (q (w 0x67c00180210012 0x403140299146 0xa445185c50d0a 0x2646980210012) (w 0x3cc4778a3f1fc1 0x30c01f81d30056 0x26a010c003019e 0x2c010801900a6))) (q (q (w 0x2d9a005c0030732 0x860d5800d01fa 0x21940e98a3f0341 0xa606780c30056) (w 0x14400c91330001 0x165c1cc800b0052 0x2e00180070012 0xa606783911b11)) (q (w 0x8201ac00311a9 0x118c07a40218186 0x864189830f01fe 0xd401481130042) (w 0x15b41cc80c30056 0x2403080cf0b2e 0xc9a01bc0070016 0x1be405387430666)))) (q (q (q (w 0x3454016800f03ca 0xe1c135814f1966 0x286c102872d1ae2 0x23bc3be87271252) (w 0x44118819102e 0x240489986870ace 0x2c01b80510032 0x2403085970732)) (q (w 0x362000c0070006 0x10450281e9061a 0x8410c8313061e 0x33c061802b0226) (w 0x446940098052 0x2e867801c8003 0x2c465806b10f9 0x228c43280350032))) (q (q (w 0x1d5c005c8a3170a 0x3e01a8013114e 0x38a200ec0450031 0x3f74182865b0aea) (w 0x38bc8f680b30066 0x860dd910d0282 0x2c007801d0069 0x2ba400081110042)) (q (w 0x205c49c88230e4e 0x228c005800f0d0e 0xc4529400b91a6 0x146400290cb0e3e) (w 0x241c0048018800b 0x3e00380030ada 0x28418680410355 0x281406181e9013a))))) (q (q (q (q (w 0xc4c18780350032 0x41cc800f0436 0xc32000c00b019e 0x5c04e800d0082) (w 0x234a005c0cf0186 0x74c0a840018002 0x232200bc8c7001f 0x2fc6d78015003e)) (q (w 0x14140bc83d08033 0x13b426e87e10746 0x6b42c187770fde 0x23445698c8b0d7e) (w 0x79c00385671146 0x62c338846f0366 0x129c0e980bf187a 0x29842e0805d000e))) (q (q (w 0x36bc46581a30666 0x55400c88cf017e 0x35ac00a81d30022 0x3c00080bf006a) (w 0x26944cf854a801f 0x20a441788331436 0x13d424a86b5079a 0x6646348ad31196)) (q (w 0x3401780e90b82 0x1742b38133016e 0x36bc46480b101ca 0x405f80351ad6) (w 0x54446781a3000e 0x544648133051a 0x232a008c0170002 0x36bc00b801112de)))) (q (q (q (w 0x460008035017e 0xc22007c00f118d 0x317c3b282911fd6 0x232c64581c109d2) (w 0xafc46688a311a2 0x1c00080bf0142 0x7940aa83330346 0x170400680b703ea)) (q (w 0x35ac0748133024e 0x401a80bf1b5e 0x5e007801101fe 0x3c00b8f3d1191) (w 0x2fc6d7801101fe 0x2342007c001006a 0x1c46688cf035a 0x232c46384e90023))) (q (q (w 0x3453080bb015e 0x3c032805f03de 0xd46b580151b5e 0x364328001017e) (w 0x21f2007c0070259 0x4d400780ad004e 0x14464400f9146 0xd400688a3001e)) (q (w 0x36bc46540058002 0xd405f8005001f 0x240a002c8c70002 0x1400a88fd0046) (w 0x405f80351ad6 0x1dda00bc007001a 0x21c01280b10382 0x5446688cf0b86)))))) (q (q (q (q (q (w 0x5c0008005001a 0x2352002c8a3000e 0x400280bf001e 0x35ac46840058006) (w 0x3600080bf006a 0x38c06d816f03fd 0x140148001017e 0xd400488c6801f)) (q (w 0x1400a856d0732 0x2df200bc0070002 0x1c5c03740198e12 0x387426d8255017a) (w 0x1ca43f2880702fa 0x20bc41883c9079a 0x2c435a8495106a 0x2b4c43e8c690b86))) (q (q (w 0x427c46688cf0022 0x5c2458035001e 0x2fc00a800d0c4e 0x1403080cf0002) (w 0x644644005800e 0x21f46348d9d09ea 0x5c465803b15a6 0xd400780bf1ad6)) (q (w 0x1c00280010d02 0x1e2002c8b50003 0x4c4648005022e 0x34a2006c8d3006a) (w 0x19c40f381530b32 0x30c036805b015a 0x1e1c062400f8b92 0x1c9c494870100ce)))) (q (q (q (w 0xcc41188190166 0x212c34387c300ae 0x3aec27388cf10fa 0x68c0eb81df0216) (w 0x232c46688a3165a 0x1489b811f00f2 0x4c464800d11a2 0xc0288001006a)) (q (w 0x3a008c8d3000e 0x23c46dd868319d6 0x1c01a8627215e 0x5600688ca801f) (w 0x3372009c0131191 0x325c6948cff0066 0x6e40f38ebb1ce2 0x24a443e884b00ce))) (q (q (w 0x1a1c41188190e4e 0x178c2e480790222 0x402c801300ba 0x3c00a88a30006) (w 0x440068051000a 0x64698003006a 0xc4c50281e90015 0x33c015821b061e)) (q (w 0x240cb801a8017 0x144000800b0ada 0x60018007006a 0xd4000848b00f9) (w 0x1405f8b3a8003 0x30002 0x0 0x0))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h36 h44 h58 h59 h62 h64 h79 h92 h100 h108 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u84 := (R (R (R Z4022 u20 20) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2722680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,Z928,(R u101 Z1895 101),Z2814⟩,⟨⟨(R u15 Z308 15),Z3951,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1158 85),(R u121 Z2100 121),Z3052⟩,⟨⟨(R u15 Z513 15),Z4147,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1363 u28 28) u59 59),Z2366,Z3327⟩,⟨Z709,(R u15 Z1572 15),(R Z2562 u58 58),Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,(R u101 Z1938 101),(R Z2855 u117 117)⟩,⟨⟨(R u65 Z437 65),Z4050,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u84 Z1213 84),(R Z2167 u108 108),(R u57 Z3118 57)⟩,⟨Z541,(R u21 Z1458 21),Z2394,Z3433⟩,⟨(R u15 Z749 15),(R (R Z1629 u28 28) u64 64),Z2607,Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1987 101),Z2900⟩,⟨⟨Z472,Z4075,Z472,Z472⟩,(R u57 Z1239 57),(R u37 Z2278 37),Z3245⟩,⟨(R (R Z590 u28 28) u44 44),(R u62 Z1513 62),(R Z2434 u79 79),Z3519⟩,⟨Z792,Z1656,Z2647,Z3724⟩⟩,⟨⟨⟨Z178,Z3924,Z178,Z178⟩,(R u85 Z1106 85),Z2046,(R u121 Z2932 121)⟩,⟨⟨Z495,Z4121,Z495,Z495⟩,Z1305,(R u62 Z2335 62),Z3307⟩,⟨Z654,(R Z1551 u126 126),(R Z2486 u108 108),Z3570⟩,⟨(R Z824 u79 79),Z1782,Z2753,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,Z953,(R u37 Z1907 37),Z2826⟩,⟨⟨Z400,Z3957,Z400,Z400⟩,(R u85 Z1168 85),(R Z2112 u97 97),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u15 Z518 15),Z4162,(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1367 u59 59),(R Z2379 u126 126),Z3337⟩,⟨Z720,Z1584,Z2583,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1021 84),Z1958,Z2860⟩,⟨⟨(R u65 Z446 65),Z4056,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1217,Z2181,(R u62 Z3168 62)⟩,⟨Z548,(R u85 Z1482 85),(R u15 Z2400 15),Z3458⟩,⟨(R u15 Z780 15),Z1635,(R Z2616 u59 59),Z3703⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3903,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1997 101),Z2908⟩,⟨⟨Z476,(R (R Z4104 u36 36) u100 100),Z476,Z476⟩,(R u57 Z1251 57),Z2299,Z3257⟩,⟨Z602,(R u62 Z1519 62),(R (R Z2456 u44 44) u64 64),Z3525⟩,⟨Z796,Z1729,Z2658,Z3746⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3930,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1111 85),(R Z2058 u100 100),(R u121 Z2940 121)⟩,⟨⟨Z499,Z4126,Z499,Z499⟩,(R Z1313 u58 58),(R u62 Z2341 62),(R Z3311 u126 126)⟩,⟨(R (R Z670 u69 69) u79 79),Z1557,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3578⟩,⟨Z901,(R (R Z1788 u33 33) u36 36),(R u62 Z2770 62),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3840,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z959 u17 17) u20 20),(R u37 Z1911 37),Z2838⟩,⟨⟨Z404,Z4035,Z404,Z404⟩,Z1182,(R (R Z2140 u44 44) u58 58),(R (R (R Z3101 u92 92) u108 108) u123 123)⟩,⟨Z522,(R (R Z1390 u92 92) u123 123),Z2385,Z3353⟩,⟨(R u15 Z725 15),Z1597,Z2591,Z3651⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3877,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u84 Z1031 84),(R u37 Z1969 37),Z2871⟩,⟨⟨Z459,Z4062,Z459,Z459⟩,Z1222,(R (R Z2194 u44 44) u59 59),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨(R Z560 u79 79),Z1496,Z2411,Z3489⟩,⟨(R u15 Z784 15),Z1642,Z2630,Z3712⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3909,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1080 21),Z2019,(R u57 Z2923 57)⟩,⟨⟨Z480,(R (R Z4110 u36 36) u100 100),Z480,Z480⟩,(R u121 Z1271 121),(R u101 Z2316 101),(R Z3262 u123 123)⟩,⟨(R (R Z615 u92 92) u108 108),Z1529,(R (R Z2460 u44 44) u64 64),Z3551⟩,⟨Z816,(R (R Z1735 u33 33) u36 36),Z2678,Z3760⟩⟩,⟨⟨⟨Z284,Z3936,Z284,Z284⟩,(R u21 Z1130 21),(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨⟨Z503,Z4133,Z503,Z503⟩,(R Z1336 u92 92),(R u62 Z2345 62),(R Z3316 u126 126)⟩,⟨Z681,(R u15 Z1561 15),Z2542,Z3598⟩,⟨(R u84 Z920 84),(R (R Z1813 u97 97) u100 100),Z2792,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3859,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z970 84),(R u101 Z1933 101),Z2849⟩,⟨⟨(R u1 Z411 1),Z4042,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1197,Z2152,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u15 Z529 15),Z1447,(R u15 Z2389 15),Z3412⟩,⟨(R u15 Z734 15),Z1606,Z2600,Z3666⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R u84 Z1039 84) u92 92),(R u37 Z1974 37),(R Z2881 u64 64)⟩,⟨⟨Z465,Z4069,Z465,Z465⟩,(R u84 Z1227 84),(R (R Z2219 u108 108) u123 123),(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z586 u28 28),(R u62 Z1507 62),Z2420,Z3500⟩,⟨Z788,Z1652,(R Z2642 u123 123),Z3718⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3915,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u21 Z1085 21),Z2031,(R u57 Z2927 57)⟩,⟨⟨Z488,Z4115,Z488,Z488⟩,(R Z1282 u81 81),Z2329,Z3297⟩,⟨(R u15 Z621 15),Z1540,(R Z2482 u108 108),Z3564⟩,⟨Z820,Z1758,(R u84 Z2686 84),Z3764⟩⟩,⟨⟨⟨Z291,Z3945,Z291,Z291⟩,(R u21 Z1142 21),(R u57 Z2080 57),(R u121 Z2976 121)⟩,⟨⟨Z507,Z4140,Z507,Z507⟩,(R Z1340 u92 92),Z2351,Z3321⟩,⟨Z690,Z1566,Z2551,Z3616⟩,⟨(R u84 Z924 84),(R u37 Z1879 37),Z2806,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R u1 Z9 1),(R u1 Z9 1)⟩,Z929,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2815⟩,⟨⟨(R u15 Z309 15),Z3952,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1159 85),(R u121 Z2102 121),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z515,Z4150,Z515,Z515⟩,(R (R Z1364 u28 28) u59 59),Z2368,Z3328⟩,⟨Z713,(R u15 Z1573 15),(R Z2563 u58 58),Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z988 u81 81),(R u101 Z1939 101),(R Z2856 u117 117)⟩,⟨⟨(R u65 Z440 65),(R (R Z4053 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u84 Z1214 84),Z2168,(R u121 Z3143 121)⟩,⟨Z542,Z1470,(R u15 Z2395 15),Z3434⟩,⟨Z777,(R Z1630 u64 64),Z2610,Z3690⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),(R u101 Z1988 101),Z2901⟩,⟨⟨Z473,Z4076,Z473,Z473⟩,(R u57 Z1242 57),(R u37 Z2287 37),Z3246⟩,⟨(R (R Z591 u28 28) u44 44),(R u62 Z1515 62),Z2435,Z3521⟩,⟨Z793,(R Z1657 u92 92),Z2648,Z3735⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3925,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u85 Z1107 85),Z2051,(R u121 Z2933 121)⟩,⟨⟨Z496,Z4123,Z496,Z496⟩,(R (R Z1310 u28 28) u58 58),Z2336,Z3308⟩,⟨(R (R Z665 u69 69) u79 79),Z1553,(R Z2487 u108 108),Z3572⟩,⟨(R Z825 u79 79),Z1784,(R u62 Z2764 62),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,Z954,(R u37 Z1908 37),(R Z2829 u53 53)⟩,⟨⟨Z401,Z3958,Z401,Z401⟩,(R u85 Z1170 85),Z2117,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u15 Z519 15),Z4164,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1381,(R Z2380 u126 126),Z3339⟩,⟨Z721,Z1586,Z2588,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1025 84),(R u37 Z1959 37),Z2862⟩,⟨⟨(R u65 Z447 65),Z4057,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u84 Z1219 84),Z2188,(R u62 Z3178 62)⟩,⟨Z554,(R u85 Z1487 85),(R u15 Z2401 15),Z3465⟩,⟨(R u15 Z781 15),Z1636,(R Z2618 u59 59),Z3707⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3906 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,(R u101 Z1998 101),Z2909⟩,⟨⟨Z477,(R (R Z4105 u36 36) u100 100),Z477,Z477⟩,(R Z1256 u17 17),(R u101 Z2304 101),(R Z3258 u123 123)⟩,⟨(R Z612 u92 92),(R u62 Z1520 62),(R Z2457 u44 44),Z3545⟩,⟨Z797,Z1730,Z2674,Z3756⟩⟩,⟨⟨⟨Z258,Z3931,Z258,Z258⟩,(R u85 Z1112 85),(R Z2059 u100 100),(R u121 Z2941 121)⟩,⟨⟨Z500,Z4129,Z500,Z500⟩,(R (R Z1314 u28 28) u58 58),Z2342,(R Z3312 u126 126)⟩,⟨Z671,Z1558,(R u121 Z2516 121),Z3579⟩,⟨Z903,Z1808,(R u62 Z2771 62),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3841,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z967 84),(R u37 Z1912 37),Z2839⟩,⟨⟨Z405,(R (R Z4038 u36 36) u100 100),Z405,Z405⟩,Z1190,(R (R Z2141 u44 44) u58 58),(R (R (R Z3102 u92 92) u108 108) u123 123)⟩,⟨(R u15 Z524 15),(R (R Z1391 u92 92) u123 123),(R u15 Z2386 15),Z3359⟩,⟨(R u15 Z727 15),(R Z1600 u79 79),Z2592,Z3661⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3878,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R u84 Z1036 84) u92 92),(R u37 Z1970 37),Z2872⟩,⟨⟨Z460,Z4064,Z460,Z460⟩,Z1223,(R (R Z2195 u44 44) u59 59),(R u62 (R Z3183 u58 58) 62)⟩,⟨(R Z564 u79 79),Z1500,Z2413,Z3491⟩,⟨(R u15 Z785 15),Z1646,Z2632,Z3713⟩⟩,⟨⟨⟨Z141,Z3910,Z141,Z141⟩,(R u21 Z1081 21),Z2020,(R u57 Z2924 57)⟩,⟨⟨Z481,(R (R Z4111 u36 36) u100 100),Z481,Z481⟩,(R u121 Z1274 121),(R u101 Z2317 101),(R Z3263 u123 123)⟩,⟨(R (R Z616 u92 92) u108 108),Z1532,(R (R Z2461 u44 44) u64 64),Z3557⟩,⟨Z817,Z1755,(R u84 Z2680 84),Z3761⟩⟩,⟨⟨⟨Z285,Z3937,Z285,Z285⟩,(R u21 Z1131 21),(R u57 Z2070 57),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z504,Z4134,Z504,Z504⟩,(R Z1337 u92 92),(R u62 Z2346 62),Z3317⟩,⟨Z683,Z1562,Z2545,Z3613⟩,⟨(R u84 Z921 84),(R (R Z1814 u97 97) u100 100),Z2795,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z971 84),(R u101 Z1934 101),Z2850⟩,⟨⟨(R u1 Z414 1),Z4046,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1202,(R Z2164 u108 108),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u15 Z530 15),(R u21 Z1449 21),Z2390,Z3417⟩,⟨(R u15 Z740 15),Z1608,Z2601,Z3668⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R u84 Z1040 84) u92 92),Z1983,(R Z2884 u64 64)⟩,⟨⟨Z466,Z4070,Z466,Z466⟩,Z1228,(R (R Z2220 u108 108) u123 123),(R (R Z3233 u59 59) u64 64)⟩,⟨(R Z587 u44 44),(R u62 Z1510 62),Z2425,Z3501⟩,⟨Z789,(R Z1653 u92 92),(R Z2644 u123 123),Z3719⟩⟩,⟨⟨⟨Z172,Z3917,Z172,Z172⟩,(R u21 Z1086 21),(R Z2033 u36 36),(R u57 Z2928 57)⟩,⟨⟨Z489,Z4116,Z489,Z489⟩,Z1288,Z2330,Z3298⟩,⟨(R u15 Z622 15),Z1543,(R Z2483 u108 108),Z3566⟩,⟨Z821,(R (R Z1760 u97 97) u100 100),(R u84 Z2688 84),Z3765⟩⟩,⟨⟨⟨Z293,Z3946,Z293,Z293⟩,(R u21 Z1144 21),(R Z2086 u33 33),(R u121 Z2980 121)⟩,⟨⟨Z509,Z4141,Z509,Z509⟩,Z1341,Z2356,Z3322⟩,⟨Z694,(R u15 Z1569 15),Z2553,Z3618⟩,⟨(R u84 Z925 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2811,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3827,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z934 u81 81),Z1905,Z2823⟩,⟨⟨Z332,Z3953,Z332,Z332⟩,(R u85 Z1166 85),(R u121 Z2106 121),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z516,Z4151,Z516,Z516⟩,(R (R Z1365 u28 28) u59 59),Z2370,Z3331⟩,⟨Z718,Z1580,(R Z2565 u58 58),Z3639⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1016 84),(R u101 Z1940 101),(R Z2858 u117 117)⟩,⟨⟨(R u65 Z441 65),Z4054,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u84 Z1215 84),(R Z2169 u108 108),(R u121 Z3144 121)⟩,⟨Z546,(R u85 Z1475 85),(R u15 Z2398 15),Z3437⟩,⟨(R u15 Z778 15),(R (R Z1631 u28 28) u64 64),Z2613,Z3694⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3895,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),(R u101 Z1995 101),Z2906⟩,⟨⟨Z474,Z4078,Z474,Z474⟩,(R u57 Z1245 57),(R u37 Z2290 37),Z3247⟩,⟨Z592,(R u62 Z1516 62),Z2437,Z3522⟩,⟨Z794,(R Z1658 u92 92),Z2649,Z3737⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z3928 u36 36) u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u85 Z1108 85),Z2052,(R u121 Z2934 121)⟩,⟨⟨Z497,Z4124,Z497,Z497⟩,(R (R Z1311 u28 28) u58 58),(R u62 Z2339 62),Z3309⟩,⟨(R (R Z666 u69 69) u79 79),Z1554,Z2488,Z3574⟩,⟨(R Z827 u79 79),Z1785,(R u62 Z2767 62),Z3778⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3835,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z956,(R u37 Z1909 37),(R Z2830 u53 53)⟩,⟨⟨Z402,Z3960,Z402,Z402⟩,(R u85 Z1171 85),Z2135,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z520,Z4166,Z520,Z520⟩,Z1384,Z2382,Z3341⟩,⟨Z722,Z1588,Z2589,Z3645⟩⟩,⟨⟨⟨Z87,Z3875,Z87,Z87⟩,(R u84 Z1027 84),(R u37 Z1960 37),Z2863⟩,⟨⟨(R u65 Z449 65),Z4058,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u84 Z1220 84),(R (R Z2191 u44 44) u59 59),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨Z558,(R u85 Z1488 85),(R u15 Z2402 15),Z3467⟩,⟨(R u15 Z782 15),Z1640,Z2626,Z3708⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3907,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1077 21),(R u101 Z2000 101),Z2910⟩,⟨⟨Z478,(R (R Z4106 u36 36) u100 100),Z478,Z478⟩,(R u121 Z1265 121),(R u101 Z2310 101),(R Z3259 u123 123)⟩,⟨(R Z613 u108 108),Z1521,(R (R Z2458 u44 44) u64 64),Z3546⟩,⟨Z814,Z1732,Z2675,Z3758⟩⟩,⟨⟨⟨Z261,Z3932,Z261,Z261⟩,Z1128,(R Z2060 u100 100),(R u121 Z2942 121)⟩,⟨⟨Z501,Z4130,Z501,Z501⟩,Z1331,(R u62 Z2343 62),(R Z3313 u126 126)⟩,⟨Z674,(R u15 Z1559 15),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3589⟩,⟨(R (R Z904 u17 17) u20 20),Z1809,(R Z2776 u53 53),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z968 84),(R u37 Z1913 37),Z2840⟩,⟨⟨Z406,Z4039,Z406,Z406⟩,Z1191,(R Z2142 u58 58),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨(R u15 Z525 15),(R (R Z1392 u92 92) u123 123),Z2387,Z3372⟩,⟨(R u15 Z728 15),(R Z1603 u79 79),Z2593,Z3663⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R u84 Z1037 84) u92 92),(R u37 Z1971 37),Z2878⟩,⟨⟨Z462,(R (R Z4067 u36 36) u100 100),Z462,Z462⟩,(R u84 Z1225 84),Z2214,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨Z565,Z1501,Z2414,Z3495⟩,⟨(R u15 Z786 15),Z1647,Z2639,Z3715⟩⟩,⟨⟨⟨Z146,Z3911,Z146,Z146⟩,(R u21 Z1082 21),Z2025,(R u57 Z2925 57)⟩,⟨⟨Z484,(R (R Z4113 u36 36) u100 100),Z484,Z484⟩,(R u121 Z1277 121),(R u101 Z2322 101),Z3295⟩,⟨(R (R Z617 u92 92) u108 108),Z1537,Z2471,Z3560⟩,⟨Z818,Z1756,(R u84 Z2682 84),Z3762⟩⟩,⟨⟨⟨Z287,Z3939,Z287,Z287⟩,(R u21 Z1133 21),(R u57 Z2074 57),(R u121 Z2974 121)⟩,⟨⟨Z505,Z4137,Z505,Z505⟩,(R Z1338 u92 92),(R u62 Z2348 62),Z3318⟩,⟨Z684,(R u15 Z1563 15),Z2547,Z3614⟩,⟨(R u84 Z922 84),(R (R Z1815 u97 97) u100 100),(R (R Z2803 u117 117) u126 126),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z972 84),(R u101 Z1936 101),Z2851⟩,⟨⟨(R u1 Z415 1),Z4047,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1203 u20 20),(R Z2165 u108 108),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u15 Z531 15),(R u21 Z1452 21),(R u15 Z2391 15),Z3420⟩,⟨(R u15 Z743 15),Z1609,Z2604,Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R u84 Z1041 84) u92 92),(R u101 Z1985 101),(R Z2885 u64 64)⟩,⟨⟨Z469,Z4071,Z469,Z469⟩,Z1232,(R (R Z2221 u108 108) u123 123),(R (R Z3234 u59 59) u64 64)⟩,⟨(R (R Z588 u28 28) u44 44),Z1511,(R Z2430 u79 79),Z3505⟩,⟨Z790,(R Z1654 u92 92),(R Z2645 u123 123),Z3721⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3918,(R u84 Z173 84),(R u84 Z173 84)⟩,(R u85 Z1103 85),(R Z2034 u36 36),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z491,Z4117,Z491,Z491⟩,Z1294,(R u62 Z2332 62),Z3299⟩,⟨Z650,(R Z1548 u126 126),(R Z2484 u108 108),Z3568⟩,⟨Z822,(R (R Z1761 u97 97) u100 100),(R u84 Z2691 84),Z3769⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z3949 u36 36) u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1156 85),(R u121 Z2093 121),(R u121 Z2981 121)⟩,⟨⟨Z510,Z4144,Z510,Z510⟩,Z1352,Z2359,Z3323⟩,⟨Z697,(R u15 Z1570 15),Z2554,Z3619⟩,⟨Z926,(R u101 Z1889 101),Z2812,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,(R u37 Z1906 37),Z2824⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3954,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1167 85),(R u121 Z2109 121),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u15 Z517 15),Z4153,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1366 u28 28) u59 59),Z2373,Z3333⟩,⟨Z719,Z1583,(R Z2567 u58 58),Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1018 84),(R u101 Z1941 101),Z2859⟩,⟨⟨(R u65 Z443 65),Z4055,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1216,Z2170,(R u121 Z3150 121)⟩,⟨Z547,(R u85 Z1481 85),Z2399,Z3439⟩,⟨(R u15 Z779 15),(R (R Z1632 u28 28) u64 64),(R Z2615 u59 59),Z3701⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3896,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1066 85),(R u101 Z1996 101),Z2907⟩,⟨⟨Z475,(R (R Z4103 u36 36) u100 100),Z475,Z475⟩,(R u57 Z1248 57),(R u37 Z2291 37),Z3252⟩,⟨Z596,(R u62 Z1518 62),Z2439,Z3524⟩,⟨Z795,Z1712,Z2652,Z3742⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3929,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u85 Z1109 85),Z2057,(R u121 Z2939 121)⟩,⟨⟨Z498,Z4125,Z498,Z498⟩,(R (R Z1312 u28 28) u58 58),Z2340,Z3310⟩,⟨(R (R Z668 u69 69) u79 79),(R u15 Z1556 15),(R u57 Z2490 57),Z3575⟩,⟨Z883,(R (R Z1787 u33 33) u36 36),(R u62 Z2768 62),Z3780⟩⟩⟩,⟨⟨⟨⟨Z35,Z3837,Z35,Z35⟩,(R (R Z957 u17 17) u20 20),(R u37 Z1910 37),Z2837⟩,⟨⟨Z403,Z4034,Z403,Z403⟩,Z1180,(R (R Z2138 u44 44) u58 58),(R (R Z3100 u92 92) u123 123)⟩,⟨Z521,(R (R Z1389 u92 92) u123 123),Z2383,Z3351⟩,⟨Z723,Z1592,Z2590,Z3649⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,(R u84 Z1028 84),(R u37 Z1961 37),Z2866⟩,⟨⟨Z455,Z4061,Z455,Z455⟩,(R u84 Z1221 84),(R (R Z2193 u44 44) u59 59),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨(R Z559 u79 79),(R u85 Z1490 85),Z2409,Z3488⟩,⟨(R u15 Z783 15),Z1641,Z2627,Z3710⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3908,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1078 21),Z2011,Z2911⟩,⟨⟨Z479,(R (R Z4107 u36 36) u100 100),Z479,Z479⟩,(R u121 Z1268 121),(R u101 Z2311 101),(R Z3260 u123 123)⟩,⟨(R (R Z614 u92 92) u108 108),Z1527,(R Z2459 u64 64),Z3547⟩,⟨Z815,(R (R Z1734 u33 33) u36 36),(R u84 Z2677 84),Z3759⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3933,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1129,Z2064,(R u121 Z2943 121)⟩,⟨⟨Z502,Z4132,Z502,Z502⟩,(R Z1335 u92 92),Z2344,(R Z3314 u126 126)⟩,⟨Z678,Z1560,Z2541,Z3596⟩,⟨(R (R Z906 u17 17) u20 20),Z1811,Z2791,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z969 84),(R u101 Z1932 101),Z2841⟩,⟨⟨(R u1 Z408 1),Z4041,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1196,(R (R Z2143 u44 44) u58 58),Z3105⟩,⟨Z528,(R Z1393 u123 123),Z2388,Z3375⟩,⟨(R u15 Z730 15),(R Z1605 u79 79),Z2594,Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u84 Z1038 84),(R u37 Z1972 37),(R Z2880 u64 64)⟩,⟨⟨Z463,Z4068,Z463,Z463⟩,(R u84 Z1226 84),(R (R Z2217 u108 108) u123 123),Z3211⟩,⟨Z566,(R u62 Z1504 62),Z2416,Z3498⟩,⟨(R u15 Z787 15),Z1648,(R Z2641 u123 123),Z3716⟩⟩,⟨⟨⟨Z152,Z3914,Z152,Z152⟩,(R u21 Z1083 21),Z2026,(R u57 Z2926 57)⟩,⟨⟨Z486,Z4114,Z486,Z486⟩,(R u121 Z1280 121),Z2325,Z3296⟩,⟨(R u15 Z619 15),Z1538,Z2476,Z3563⟩,⟨Z819,Z1757,Z2684,Z3763⟩⟩,⟨⟨⟨Z288,Z3944,Z288,Z288⟩,(R u21 Z1140 21),(R u57 Z2076 57),(R u121 Z2975 121)⟩,⟨⟨Z506,Z4138,Z506,Z506⟩,Z1339,(R u62 Z2349 62),Z3319⟩,⟨Z687,(R u15 Z1565 15),Z2548,Z3615⟩,⟨(R u84 Z923 84),(R u37 Z1875 37),(R (R Z2804 u117 117) u126 126),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3862,(R u65 Z64 65),(R u65 Z64 65)⟩,Z980,(R u101 Z1937 101),Z2852⟩,⟨⟨(R u65 Z434 65),Z4049,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1205 u20 20),(R Z2166 u108 108),(R u57 Z3117 57)⟩,⟨Z532,(R u21 Z1456 21),(R u15 Z2392 15),Z3432⟩,⟨(R u15 Z747 15),(R (R Z1628 u28 28) u64 64),Z2606,Z3680⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1046 21),(R u101 Z1986 101),Z2894⟩,⟨⟨Z471,Z4072,Z471,Z471⟩,Z1235,(R Z2222 u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨(R (R Z589 u28 28) u44 44),Z1512,(R Z2432 u79 79),Z3517⟩,⟨Z791,(R Z1655 u92 92),(R Z2646 u123 123),Z3722⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3923,(R u84 Z175 84),(R u84 Z175 84)⟩,(R u85 Z1104 85),Z2045,(R u121 Z2931 121)⟩,⟨⟨Z492,Z4120,Z492,Z492⟩,Z1296,Z2333,Z3300⟩,⟨Z651,(R Z1550 u126 126),Z2485,Z3569⟩,⟨Z823,Z1765,(R Z2694 u100 100),Z3774⟩⟩,⟨⟨⟨(R u15 Z305 15),Z3950,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u85 Z1157 85),(R u121 Z2096 121),(R u121 Z2982 121)⟩,⟨⟨Z512,Z4145,Z512,Z512⟩,Z1353,Z2362,Z3325⟩,⟨Z698,Z1571,Z2560,Z3620⟩,⟨Z927,(R u101 Z1891 101),Z2813,Z3824⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
