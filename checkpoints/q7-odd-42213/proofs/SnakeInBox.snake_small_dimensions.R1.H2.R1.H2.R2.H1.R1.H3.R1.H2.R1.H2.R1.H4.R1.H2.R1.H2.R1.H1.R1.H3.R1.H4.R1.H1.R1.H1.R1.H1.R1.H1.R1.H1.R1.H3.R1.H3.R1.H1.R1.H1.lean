import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2754804 : Store4 := (node (node (node (node (node (lf 155653) (lf 7449468943) (lf 15101272217) (lf 3383707)) (node (lf 1220629) (lf 12416622745) (lf 1008928926708973774) (lf 3227975)) (node (lf 10404369013426366930962) (lf 35738221944865) (lf 1621353597059760168) (lf 3391869)) (node (lf 1026919682631049348) (lf 14027448519) (lf 1859763) (lf 1736788))) (node (node (lf 13221601413) (lf 11879702697) (lf 53332555767837) (lf 3490077)) (node (lf 46732801122309) (lf 68723839311931) (lf 1013431976714764448) (lf 3359063)) (node (lf 8117414157133615939732) (lf 1613893) (lf 15906676909) (lf 139647641436176)) (node (lf 57727112241189) (lf 1008921229322190992) (lf 8389615707) (lf 139652339056726))) (node (node (lf 13355901063) (lf 483379) (lf 123709890928797) (lf 3309867)) (node (lf 47830433718291) (lf 106115557138605) (lf 13134568226422340206660) (lf 3195235)) (node (lf 35736342732825) (lf 126457663250566) (lf 17114718415) (lf 1277980)) (node (lf 483373) (lf 1531274456545771588) (lf 14020088513050138345532) (lf 483373))) (node (node (lf 3154255887) (lf 828761849185206420) (lf 69825498701903) (lf 3522871)) (node (lf 10330320810210796666888) (lf 8523358271) (lf 57731273252903) (lf 3342701)) (node (lf 123708011454609) (lf 14832771277) (lf 129757943038128) (lf 139649252048936)) (node (lf 11879686309) (lf 119311441748167) (lf 1148555360443547838) (lf 11879686309)))) (node (node (node (lf 1204359) (lf 16040452263) (lf 104576584825608357357961242) (lf 3293455)) (node (lf 29139004465171) (lf 864792845361676440) (lf 1585320401457348688) (lf 3244363)) (node (lf 33537051025429) (lf 11806208975238779502624) (lf 1908967) (lf 3359103)) (node (lf 2751782919) (lf 16040714439) (lf 2023639) (lf 1884262))) (node (node (lf 1105927) (lf 106114751766697) (lf 68725718556701) (lf 3490079)) (node (lf 99516071190675) (lf 68723839311925) (lf 1859683) (lf 3490135)) (node (lf 10551960982613844508694) (lf 1459221259950268420) (lf 139104127590605) (lf 105563317338136)) (node (lf 57727649128457) (lf 5704933395) (lf 8255135803) (lf 139653010145376))) (node (node (lf 22541129293829) (lf 102266662445202) (lf 139103053717709) (lf 3244337)) (node (lf 47830433718279) (lf 139101174472877) (lf 130307766132933) (lf 3424613)) (node (lf 35736342700049) (lf 1695949) (lf 140203773452463) (lf 126454307012636)) (node (lf 1532077) (lf 121510599237829) (lf 139104999932092) (lf 1532077))) (node (node (lf 1187857) (lf 3422871575) (lf 6376087639) (lf 3440961)) (node (lf 1261025489527668744) (lf 516155) (lf 13208337187768711561254) (lf 3342703)) (node (lf 29140078370853) (lf 13758931085) (lf 811091) (lf 123157382692916)) (node (lf 11611185293) (lf 9076798002144061571222) (lf 3187075) (lf 11611185293)))) (node (node (node (lf 4630618117) (lf 35737416622121) (lf 1810525) (lf 3375385)) (node (lf 29139004497941) (lf 12819341499) (lf 1585320401323032608) (lf 3178833)) (node (lf 51129505521685) (lf 106115691389089) (lf 15638241449) (lf 3506559)) (node (lf 6912532487) (lf 53331750395921) (lf 15638143161) (lf 123159530176596))) (node (node (lf 4764852231) (lf 11879686289) (lf 123709890978005) (lf 3309863)) (node (lf 99516339658901) (lf 68723570810925) (lf 15436906723) (lf 3277149)) (node (lf 2214830105) (lf 125358554259588) (lf 1957999) (lf 123155503644696)) (node (lf 10920940892388331929608) (lf 14430150867) (lf 17114816731) (lf 138553901154406))) (node (node (lf 9740061023700435124228) (lf 1387141674136125460) (lf 9298154428528259072156) (lf 3473717)) (node (lf 188423) (lf 139100905906333) (lf 1062977070778040516) (lf 3408231)) (node (lf 106113677893785) (lf 1679437) (lf 16040960177) (lf 105564391079976)) (node (lf 3288703013) (lf 972894631594852500) (lf 1720444884832075870) (lf 3288703013))) (node (node (lf 7674638256168252833928) (lf 170427658059798) (lf 8523604047) (lf 3547567)) (node (lf 7969822190145161576596) (lf 8523341871) (lf 131407143297191) (lf 3424627)) (node (lf 55528088969221) (lf 5436465223) (lf 2056439) (lf 139650057355316)) (node (lf 15906218125) (lf 14564384981) (lf 3260675) (lf 15906218125)))) (node (node (node (lf 10000343173) (lf 35737416572945) (lf 51133398294557) (lf 3490073)) (node (lf 46732801155093) (lf 16845856923) (lf 123709890961617) (lf 3424597)) (node (lf 103914654638229) (lf 869299194305118368) (lf 68726792429613) (lf 1179664)) (node (lf 126455515504774) (lf 15101206733) (lf 135255501242552) (lf 139652204838996))) (node (node (lf 10134560903) (lf 1466419) (lf 121510733455517) (lf 3522857)) (node (lf 117110136283269) (lf 106115557187741) (lf 55531981545509) (lf 3440993)) (node (lf 2214797329) (lf 1468220762757849094) (lf 1648386740299874350) (lf 139648178307096)) (node (lf 8560118005452542083208) (lf 14430134419) (lf 68726792364093) (lf 8560118005452542083208))) (node (node (lf 95118293082253) (lf 103916265447589) (lf 6510338139) (lf 3408183)) (node (lf 118207768879239) (lf 4362592315) (lf 1892455) (lf 3211625)) (node (lf 123708011454621) (lf 6241755205) (lf 130857723298000) (lf 123156577386536)) (node (lf 7315234853) (lf 1540282755446358086) (lf 14093884496544365527102) (lf 7315234853))) (node (node (lf 82814444134824463330082835) (lf 106115288703129) (lf 140202833862871) (lf 3293509)) (node (lf 1269787) (lf 105565935583406) (lf 9076843046387410583718) (lf 3449251)) (node (lf 125906229469349) (lf 6375989319) (lf 2056419) (lf 125357211287616)) (node (lf 3288719375) (lf 14564384921) (lf 3416479) (lf 3288719375))))) (node (node (node (node (lf 141838207991812) (lf 11879702695) (lf 1008925627905638552) (lf 3178761)) (node (lf 15944596496403) (lf 12953526441) (lf 1144037465621479630) (lf 3342663)) (node (lf 102265051635858) (lf 11806208975238779502624) (lf 197919140266024) (lf 3416479)) (node (lf 1368103) (lf 14966989007) (lf 1126035161941164210) (lf 1753174))) (node (node (lf 11074183301) (lf 106114751783057) (lf 53332555702301) (lf 3359007)) (node (lf 83417800140907063963435012) (lf 68723570860085) (lf 1013431976714698912) (lf 3408215)) (node (lf 8117414155484147122316) (lf 55531042086981) (lf 16980484301) (lf 85772107743256)) (node (lf 26940786663433) (lf 1728595) (lf 8389615675) (lf 125359358771296))) (node (node (lf 13356032135) (lf 417811) (lf 139103322218701) (lf 3326251)) (node (lf 204823) (lf 106115557138589) (lf 13134568226422340206628) (lf 3342691)) (node (lf 53328528777241) (lf 745549) (lf 17114718383) (lf 116558702215196)) (node (lf 483375) (lf 1531274456545771540) (lf 1711436585126035516) (lf 483375))) (node (node (lf 5301739535) (lf 846776247694688404) (lf 6510338127) (lf 3350935)) (node (lf 1261025489527685140) (lf 4362592303) (lf 61029808136231) (lf 3211631)) (node (lf 864779649611399312) (lf 15906513101) (lf 1007715) (lf 105565196386356)) (node (lf 12685025453) (lf 122610110881991) (lf 1148555359906676926) (lf 12685025453)))) (node (node (node (lf 9798992004) (lf 12819226767) (lf 14967087323) (lf 3391763)) (node (lf 46731190509587) (lf 4228358203) (lf 12986944728738600452128) (lf 3260747)) (node (lf 51129237069845) (lf 1441187619047604256) (lf 15638257833) (lf 3383707)) (node (lf 6912548903) (lf 16040845519) (lf 17114783975) (lf 2064508))) (node (node (lf 4764803079) (lf 11879686313) (lf 68725718491165) (lf 3522847)) (node (lf 117108525670547) (lf 35738221912093) (lf 6913040483) (lf 3539287)) (node (lf 10551960982613844508686) (lf 125908377247941) (lf 139104127590573) (lf 1245208)) (node (lf 10920688686960707141640) (lf 6107619411) (lf 17114833147) (lf 126459138850916))) (node (node (lf 22541666164741) (lf 1482805) (lf 139103053717661) (lf 3375413)) (node (lf 5838675991) (lf 139101174472861) (lf 130307766132901) (lf 3457381)) (node (lf 53328528744465) (lf 1794253) (lf 131407143362735) (lf 138548935098396)) (node (lf 1532079) (lf 121510599237781) (lf 139104060407996) (lf 1532079))) (node (node (lf 26939175854089) (lf 4228177943) (lf 8523604059) (lf 3473729)) (node (lf 101715631349911) (lf 8523341883) (lf 13208364209916567142438) (lf 3482023)) (node (lf 55528357437477) (lf 15906480269) (lf 811059) (lf 125356405981236)) (node (lf 15906218149) (lf 9076770979996205891734) (lf 3195139) (lf 15906218149)))) (node (node (node (lf 2483200005) (lf 26941189333009) (lf 53332555817045) (lf 3408153)) (node (lf 46731190542357) (lf 12685107379) (lf 123710025212065) (lf 3244369)) (node (lf 51131384569877) (lf 106115557171361) (lf 1908905) (lf 3539327)) (node (lf 10847144907794660253702) (lf 1513254010252525584) (lf 16510681304) (lf 125358553464916))) (node (node (lf 2617434119) (lf 12953460905) (lf 139103322218715) (lf 3375401)) (node (lf 117108525703317) (lf 68723570810909) (lf 1876069) (lf 3318163)) (node (lf 2214830097) (lf 1630279) (lf 69826438291535) (lf 125354526933016)) (node (lf 10920940892388331913224) (lf 14698586323) (lf 17114816699) (lf 139653412798566))) (node (node (lf 92919001325703) (lf 1387137825643986964) (lf 1826911) (lf 3506485)) (node (lf 712727) (lf 7084401006900703232156) (lf 1062977070778040484) (lf 3424615)) (node (lf 123705863938201) (lf 5436448837) (lf 16040927409) (lf 1376296)) (node (lf 4094042157) (lf 990909030104334484) (lf 1720444884832075838) (lf 4094042157))) (node (node (lf 1543675923) (lf 170428463366166) (lf 123710025195735) (lf 3178821)) (node (lf 7969822186296669536392) (lf 1040447) (lf 9076870068535266394310) (lf 3506547)) (node (lf 55528894341157) (lf 6376005711) (lf 2023651) (lf 1572928)) (node (lf 1433647) (lf 119311441764505) (lf 3293443) (lf 1433647)))) (node (node (node (lf 11074084997) (lf 11215841098488869093392) (lf 68725718605853) (lf 3522841)) (node (lf 29139004465157) (lf 1548349) (lf 123709890961569) (lf 3473749)) (node (lf 103914654638221) (lf 869299194305052832) (lf 1639370194458083372) (lf 116557896908816)) (node (lf 1384489) (lf 123709085556881) (lf 15571026104) (lf 123159664394326))) (node (node (lf 11208302727) (lf 434227) (lf 139103053766813) (lf 3162411)) (node (lf 6641530511650192507012) (lf 139101174472891) (lf 59930430971973) (lf 3490145)) (node (lf 4362346521) (lf 1468229558850871302) (lf 17114718439) (lf 92369446043676)) (node (lf 8560118009301034123400) (lf 981902380739747986) (lf 1711436586065690716) (lf 8560118009301034123400))) (node (node (lf 112710479126669) (lf 103916265447573) (lf 53332690001999) (lf 3424567)) (node (lf 83573018345606) (lf 69823350956091) (lf 57731273482279) (lf 3228009)) (node (lf 106113677861009) (lf 7315497029) (lf 130857723297968) (lf 125355600674856)) (node (lf 7315365933) (lf 1540282755446358038) (lf 140203773386943) (lf 7315365933))) (node (node (lf 10134659219) (lf 12953526453) (lf 140202833862863) (lf 3342661)) (node (lf 1946378259) (lf 1581121) (lf 9076870068535266164902) (lf 3187075)) (node (lf 125906229502117) (lf 7449731143) (lf 2056403) (lf 126456722931776)) (node (lf 7449485359) (lf 15101272277) (lf 3449251) (lf 7449485359))))) (node (node (node (node (lf 1106053) (lf 12819243183) (lf 6376104027) (lf 3211529)) (node (lf 29138736029715) (lf 12953526425) (lf 1843297) (lf 3162443)) (node (lf 119859250946194) (lf 1441187619047702576) (lf 15638257893) (lf 3441021)) (node (lf 3154452519) (lf 16040730831) (lf 2089207) (lf 1835104))) (node (node (lf 13221666949) (lf 12953460911) (lf 68725987057693) (lf 3408159)) (node (lf 83418980732527781374738436) (lf 35738221977645) (lf 1013431976446263456) (lf 3424599)) (node (lf 8117414157133615890572) (lf 55531042021381) (lf 16980484269) (lf 92369177608216)) (node (lf 57727112241161) (lf 5839167571) (lf 8523833435) (lf 126458870415456))) (node (node (lf 1122313) (lf 12550840499) (lf 123709890863261) (lf 3391789)) (node (lf 5838675991) (lf 139101174472885) (lf 13134550210374361710628) (lf 3375461)) (node (lf 35736342732817) (lf 745551) (lf 16040714415) (lf 123155772080156)) (node (lf 163831125229612) (lf 1531270608053633044) (lf 139105000063196) (lf 163831125229612))) (node (node (lf 9961593105863934074886) (lf 846777897163456660) (lf 8523620447) (lf 3375425)) (node (lf 1261021641035644936) (lf 69823350956079) (lf 13208364209916567371846) (lf 3285391)) (node (lf 1008894837687255184) (lf 14832738501) (lf 1007699) (lf 1474612)) (node (lf 15906250925) (lf 9076798002144061571270) (lf 1148553160883421374) (lf 15906250925)))) (node (node (node (lf 1409359877) (lf 16040583343) (lf 14967070931) (lf 3178773)) (node (lf 46732801122323) (lf 4094124083) (lf 1585320401457348640) (lf 3293515)) (node (lf 51131384569883) (lf 1441187618913386528) (lf 15638257833) (lf 3408255)) (node (lf 56627600613383) (lf 14966972559) (lf 17114783959) (lf 2080894))) (node (node (lf 1543626759) (lf 106114751766673) (lf 105181121531399715726917660) (lf 3178789)) (node (lf 117110136283283) (lf 68723839311917) (lf 194620404039779) (lf 3391835)) (node (lf 10551960982613844475918) (lf 116561924366468) (lf 139104127393965) (lf 116558433779736)) (node (lf 10920940892388331929636) (lf 5839151123) (lf 16980599003) (lf 138553766936676))) (node (node (lf 22541666230281) (lf 33538661834773) (lf 139103053652125) (lf 3391797)) (node (lf 188435) (lf 139100905971885) (lf 128108474179749) (lf 3539301)) (node (lf 53330676293657) (lf 1794255) (lf 1144045712428351662) (lf 139648446742556)) (node (lf 12483674284) (lf 990910679573217476) (lf 2089087) (lf 12483674284))) (node (node (lf 6493974569610265067656) (lf 170428463464486) (lf 69825364418639) (lf 3506497)) (node (lf 101715631349909) (lf 8523341883) (lf 128108608413863) (lf 3359091)) (node (lf 29139809902597) (lf 8707854109071898083468) (lf 679987) (lf 126455917625396)) (node (lf 12684992653) (lf 9076798002144061472918) (lf 3227907) (lf 12684992653)))) (node (node (node (lf 4630683653) (lf 35737416605737) (lf 53332555816989) (lf 3424537)) (node (lf 29138736029701) (lf 12819325083) (lf 123710025179345) (lf 3375445)) (node (lf 85837127663781805736280084) (lf 106115288670369) (lf 1941613) (lf 98965710602256)) (node (lf 127005338443943) (lf 15101206735) (lf 16510681272) (lf 126458065109076))) (node (node (lf 4764917767) (lf 12953460881) (lf 123709890977949) (lf 3408169)) (node (lf 117110136316053) (lf 68723570745373) (lf 59930430972003) (lf 3375457)) (node (lf 4362346525) (lf 56630687948871) (lf 69826438291503) (lf 126454038577176)) (node (lf 101716705222823) (lf 14295916691) (lf 1144052860663316666) (lf 139654889193596))) (node (node (lf 92919001325701) (lf 1387141674136010772) (lf 53332690034775) (lf 3522869)) (node (lf 5838659591) (lf 1564735) (lf 1044961022799544484) (lf 3457383)) (node (lf 106113677893777) (lf 6241787981) (lf 15906709713) (lf 116559507521576)) (node (lf 7315267629) (lf 990910679573102740) (lf 1720444884831944766) (lf 7315267629))) (node (node (lf 1812111379) (lf 1396149972701069334) (lf 140202833862875) (lf 3227973)) (node (lf 7969822190145161576584) (lf 140200686117051) (lf 9076870068535266394278) (lf 3539315)) (node (lf 55528894275589) (lf 7449747535) (lf 2023635) (lf 116561118134336)) (node (lf 3288719399) (lf 15101272279) (lf 3326211) (lf 3288719399)))) (node (node (node (lf 13221568645) (lf 11215908654132681342992) (lf 53332555767885) (lf 3326235)) (node (lf 46731190509573) (lf 35738222026805) (lf 123709622460577) (lf 3490133)) (node (lf 103914386137229) (lf 869299194036617376) (lf 1639378441399271468) (lf 125353990062096)) (node (lf 26940786663461) (lf 14027432081) (lf 2056315) (lf 125358687682646))) (node (node (lf 13355786375) (lf 3959857203) (lf 123709890928845) (lf 3195179)) (node (lf 1237015) (lf 139100906021045) (lf 57731139018789) (lf 3514795)) (node (lf 6509830169) (lf 127008023109831) (lf 16040911055) (lf 98966515908636)) (node (lf 8560118009301034107016) (lf 1744981) (lf 1711436586065690684) (lf 8560118009301034107016))) (node (node (lf 918828892453707908) (lf 846777897163571364) (lf 69825498701911) (lf 3473719)) (node (lf 117657878806662) (lf 4362592303) (lf 61029942616135) (lf 3178861)) (node (lf 123705863905425) (lf 5167947789) (lf 130857723101360) (lf 126455112319016)) (node (lf 7315234829) (lf 1540278906820018198) (lf 1148555360443678942) (lf 7315234829))) (node (node (lf 12013707411) (lf 101716973658265) (lf 140202699612375) (lf 3162439)) (node (lf 3959660571) (lf 35738356260913) (lf 1908841) (lf 3219847)) (node (lf 810742502202318980) (lf 5302181903) (lf 2056371) (lf 138551351017536)) (node (lf 7449468967) (lf 123709622493337) (lf 3514795) (lf 7449468967))))) (node (node (node (node (lf 1204357) (lf 12819226791) (lf 6376087635) (lf 3326217)) (node (lf 46730922074131) (lf 12416524441) (lf 53332690051105) (lf 3195211)) (node (lf 1286173) (lf 1441187619047702560) (lf 15638257893) (lf 3539325)) (node (lf 56628003282983) (lf 14966972615) (lf 2023655) (lf 1867876))) (node (node (lf 13221798021) (lf 11879702673) (lf 68725718556749) (lf 3440927)) (node (lf 83418980840616371454885892) (lf 35738221977629) (lf 1013430876934635680) (lf 3473751)) (node (lf 6375858209) (lf 1459212463857246212) (lf 15906480301) (lf 98966247473176)) (node (lf 26940786647049) (lf 6107603027) (lf 8523833403) (lf 138553498501216))) (node (node (lf 22541666164743) (lf 12148170899) (lf 139103322218653) (lf 3178801)) (node (lf 1677910023) (lf 106115557073053) (lf 13134568226422339960868) (lf 3391845)) (node (lf 53330676293661) (lf 181425459019852) (lf 140203773452495) (lf 125354795368476)) (node (lf 1433773) (lf 1531274456545656852) (lf 139105000063164) (lf 1433773))) (node (node (lf 96216999387271) (lf 4228276263) (lf 69825364451415) (lf 3408193)) (node (lf 1261025489527685128) (lf 8523358271) (lf 13208364209916567371814) (lf 3309935)) (node (lf 1351717) (lf 15906480325) (lf 1007667) (lf 116560312827956)) (node (lf 12684992677) (lf 8191327264458147414166) (lf 3162371) (lf 12684992677)))) (node (node (node (lf 4630585349) (lf 1450033) (lf 9224371956933029675162) (lf 3277077)) (node (lf 15944596496389) (lf 4094124059) (lf 1585320401457250336) (lf 3342667)) (node (lf 33537319477269) (lf 106115691389105) (lf 1908965) (lf 3441023)) (node (lf 6912598055) (lf 1712209) (lf 16577667257) (lf 117661971955796))) (node (node (lf 2617368583) (lf 12953460909) (lf 105181121517887267174711324) (lf 3211559)) (node (lf 86321931657349) (lf 68723839311901) (lf 15504023779) (lf 3178845)) (node (lf 1318945) (lf 125358017388676) (lf 1135037413527748780) (lf 117657945423896)) (node (lf 10920940888539839889416) (lf 6107586579) (lf 16980598971) (lf 139653278580836))) (node (node (lf 9739988966106397196292) (lf 1387141674136125476) (lf 8265136760400524181660) (lf 3424565)) (node (lf 5838659603) (lf 139100905971869) (lf 130307497435301) (lf 3359079)) (node (lf 53330676293649) (lf 14631420108) (lf 16040960233) (lf 98967321215016)) (node (lf 1417261) (lf 990910679573217428) (lf 69827243532351) (lf 1417261))) (node (node (lf 7674638247921714299016) (lf 170428463464470) (lf 8523604055) (lf 3522881)) (node (lf 119307817394325) (lf 516143) (lf 127008828350631) (lf 3391859)) (node (lf 55528894308389) (lf 1695823) (lf 1666398938913718322) (lf 138550545711156)) (node (lf 15906349229) (lf 123709622509781) (lf 3252619) (lf 15906349229)))) (node (node (node (lf 4630814725) (lf 26941055115281) (lf 68725718605909) (lf 3473689)) (node (lf 46730922074117) (lf 16845889723) (lf 123710025113761) (lf 3391829)) (node (lf 85837127663781805736230924) (lf 869299194305118384) (lf 68726792429645) (lf 105562780467216)) (node (lf 95668787273862) (lf 14027448465) (lf 16510550200) (lf 138552693194836))) (node (node (lf 4765048839) (lf 7084346957107568115856) (lf 139103053766869) (lf 3457321)) (node (lf 117110136348821) (lf 106115557187765) (lf 57731139264549) (lf 3408225)) (node (lf 6509830173) (lf 56630687883271) (lf 1648378493358686254) (lf 138548666662936)) (node (lf 8560118009301034123428) (lf 14698602707) (lf 2072701) (lf 8560118009301034123428))) (node (node (lf 24740957921293) (lf 101716973740181) (lf 69825498701915) (lf 3359031)) (node (lf 118207768879251) (lf 4362592315) (lf 1062977070777794724) (lf 3539303)) (node (lf 123705863938193) (lf 7315529805) (lf 15906709681) (lf 117659019165736)) (node (lf 4094009381) (lf 1761367) (lf 1720444884026638398) (lf 4094009381))) (node (node (lf 5570224147) (lf 106115288703145) (lf 123710025162959) (lf 3260741)) (node (lf 7969822190145161560200) (lf 140200686117039) (lf 8781695141208057757862) (lf 3252619)) (node (lf 10773348923201055662084) (lf 5436465167) (lf 2023603) (lf 123158187999296)) (node (lf 4228259887) (lf 123709622509721) (lf 3350935) (lf 4228259887)))) (node (node (node (lf 11074117765) (lf 106114751783081) (lf 68725987057749) (lf 3391773)) (node (lf 46732801187861) (lf 35738222026781) (lf 1013431976714764496) (lf 3539285)) (node (lf 8117288054694580748428) (lf 869298094524989600) (lf 16980484325) (lf 126453501706256)) (node (lf 22542605918217) (lf 15101206673) (lf 8523849851) (lf 126458199326806))) (node (node (lf 11208351879) (lf 3557187603) (lf 139103322218709) (lf 3244331)) (node (lf 1677910035) (lf 139100906021021) (lf 59930162274341) (lf 3539297)) (node (lf 6510092321) (lf 117661570228358) (lf 16040911023) (lf 105563585773596)) (node (lf 385069) (lf 51132995510293) (lf 1711436586065559612) (lf 385069))) (node (node (lf 1171471) (lf 846777897163571348) (lf 6510338135) (lf 3506487)) (node (lf 1253401) (lf 532543) (lf 61029942616103) (lf 3309933)) (node (lf 123708011454617) (lf 7315628109) (lf 130857454665904) (lf 138549740404776)) (node (lf 90673421238059478307602444) (lf 1540282755446259734) (lf 1148555360443678910) (lf 90673421238059478307602444))) (node (node (lf 10403111059) (lf 12416622761) (lf 140202699579599) (lf 3211591)) (node (lf 6107144219) (lf 35738356260897) (lf 57731273498665) (lf 3375485)) (node (lf 1026915284316102788) (lf 7449862223) (lf 1859795) (lf 139650862661696)) (node (lf 7449600047) (lf 14564368537) (lf 3547567) (lf 7449600047))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbcc3dbc59f0ba9 0x1eee1d283da8f73 0x1ef62dd85650781 0xbd617a82f70399) (w 0x1b1a3dfc5650ba9 0x1a841ef47c18e06 0xf7a3e1c6110c02 0x26412847c588be)) (q (w 0x9e412f47c78476 0x11fc1f242798586 0x1c2c35047c98b1a 0x1f3638586568f97) (w 0x38c13787cf8c22 0x1f4e04c87d18476 0x1c023eac4650f71 0x1f6635b87d78e06))) (q (q (w 0x714178818504d9 0x17bc316863f02ee 0xc2f385ed0bd2 0x18b606580e282ef) (w 0x1f6e2ba857b0bb9 0xf3c28f8025065d 0xecc2d685c5079a 0x1f7e3e586108fbb)) (q (w 0x159c13747e187b6 0x1c3c32f87e38baa 0x1a9435485fb0bfa 0x1f9e2b683da8fcb) (w 0x1fa62e2857b079d 0x1fae069823b04dd 0xf0a3f6c5ab0b89 0x1c2c38447ef874a)))) (q (q (q (w 0xf6a3f9c6ff0fe3 0xe94069846f0fca 0xf9c2ba83ec8feb 0xfb6048825087cf) (w 0x6623e2c0c50f89 0xa1c3a84199840e 0x1dbc28f876a8fef 0x1e5c28f87928ff3)) (q (w 0x1ff62b885c48ff7 0x1cac3ffc3ff0f01 0x200e20087849003 0x1c0c30f48058e56) (w 0x201e2d585c88c3f 0x2026350870b0d29 0x1fda405c7030ccd 0x16143c647f7850a))) (q (q (w 0x1a1a407c597101b 0xb1440348118dfa 0x205638586b49027 0x1bb42b748178e12) (w 0x1be432746ed8c02 0x1b5437586a69033 0x20763e6864a9037 0x1adc40fc7030d2d)) (q (w 0x1a8640a86a09043 0x1af435d481587b2 0x1932411c66d0d77 0x209e18188259016) (w 0x1fdc39282830e51 0x20a637c86988fef 0x171a415c5650ba1 0xb842ea482d8b56))))) (q (q (q (q (w 0x20c63858664905f 0x97a419c7cd0cc9 0x8a40e648358aee 0x20e6119831e906f) (w 0x94a41dc65704d9 0x2d43b2483d8476 0x210628f85ca907f 0x1a32310c5fd0c41)) (q (w 0x7141a386410d66 0x21162c485969087 0x2b400548478f06 0x212e16285c89093) (w 0x190e0e285f70c85 0xf62426c3b1079d 0x15ac262484f8f7e 0x214e16785c890a3))) (q (q (w 0xf3a42ac5af0399 0x7840e648578896 0x216e381864c90b3 0x113442ec5230b95) (w 0x218635e865290bf 0xf1412988638d3a 0x219e1fc878290cb 0x1a6e36586eb0d35)) (q (w 0x1c22434c4c5078a 0x1af434e48319062 0x21b62c2859490d7 0x1d8a437c27f0b29) (w 0x6f2438c76902be 0x5443bb48738466 0x14542e5487582a6 0x21e638586ce90ef)))) (q (q (q (w 0xd3a43dc5a50ba9 0x15b41e2487d8876 0x190632081c490ff 0x214a440c5850b2d) (w 0xd941a74883888e 0x1efe3df83da910b 0x221e0a882cb063d 0x9c2444c833060d)) (q (w 0x1c12445c6010cae 0x16fc12888199032 0x223604884250566 0x16fa447c6f90e09) (w 0x2e442448919032 0x9b43e686fe9093 0x224e2cf82e10b7e 0x225639682810ecd))) (q (q (w 0x9b244bc2e104d9 0x1c0244cc2e11112 0x226e183880b9016 0x2262448c891049d) (w 0x123244ec2a7028e 0x2044371489f827e 0x213a408c537068e 0x17ec2fe870f0d52)) (q (w 0x1174136865b0cbe 0x1be4352484f85c2 0xf64450c70f0d4b 0x159c2b6882f1147) (w 0x164a427c45d109e 0xb9c18548a58b0e 0x65c0da855e914f 0x22ae2d585dc9153)))))) (q (q (q (q (q (w 0x1c3c32dc6f90cb5 0x22be2ea826d115b 0x17b2458c2030abd 0xc31f88b38dee) (w 0xaf416681cc916b 0x22e617387b6916f 0xd1c00188b30d11 0x1f663ec85be9167)) (q (w 0x1a2245dc23b049d 0x11741ec48bd8dee 0x230629484d2917f 0x732461c23b04d9) (w 0x21f2462c2bf05a2 0x5bc262487d889a 0x232640b85d4918f 0x232e1738465091e))) (q (q (w 0x13022fac5f70be9 0x1a5c36383c10ad2 0x1c243ea45f78bf2 0x1b1e2dd86ff0c02) (w 0x197c354c6bd0d51 0x233e0b781ac919b 0xf12468c2e11185 0x16b42c148d38ad2)) (q (w 0x108404f83c291ab 0xd3c29681cc91af 0x172c2e485ad0b5e 0x156a296c87d118a) (w 0xe3c2af48d98a2a 0x167c46c86c691b7 0x2376291834e8d8f 0x22ba46fc59f0b7d)))) (q (q (q (w 0x23862cf846505e6 0x208e2468823060d 0x9ca40ac8150919 0x15b41e048e38cbe) (w 0x239e1c3833e91cb 0xc1a44dc89b0b7d 0x23ae12888e9904a 0x156c1c08527069d)) (q (w 0x1f6424648ed8abe 0x157c0f285588fb3 0x23c6350848c91df 0x81c0cb828305f1) (w 0xe1c2ee85e50b66 0x23ce0218595067e 0x17941f1c3e30b25 0x23de1f185dc91eb))) (q (q (w 0x65c14182f9052e 0x23cc2ca88f5040e 0xfc42c942978086 0x23e646683de91e7) (w 0x23ee2ac88ef0a5d 0x73247ec8e70bb9 0x6d40cb48ff91da 0x239c2f249018406)) (q (w 0x240e2d981cc91cf 0x13c42768587052d 0x5341548898852f 0x22c445449058476) (w 0x22c619f83811153 0x157a483c8cd04e1 0x80c484c33f0702 0x13b42788043032e))))) (q (q (q (q (w 0x242c0da89089217 0x242e27684f10086 0xa0c3b389050ee9 0x232a486c18304fe) (w 0x65c101855f071e 0x17fc30d48cb8b3e 0x10c0a688ca8c37 0x232e48684f109da)) (q (w 0x9ec3b3823b11c1 0x23cc3cc88cb0eea 0x13b40c185871216 0x161c2ca82970e56) (w 0x24c39e48cb89da 0x1adc1c7849091c3 0x16ec38085f90abe 0x1d8c46c859f029a))) (q (q (w 0x9fc14181b50ee2 0x13c427685870b2a 0x20a438248d9883e 0x60c48287729053) (w 0x16fc2b283c2920b 0x17ec2fe87050d3a 0x1f1c2fec64f0ca6 0x107c482877f0552)) (q (w 0x165414188d90132 0xa327c4ed0b0e 0x20ea2f6c5ef0bda 0x1a641e145ef8c02) (w 0x944382856d0bf6 0xf0a2fdc5fd0b7e 0x80c36346998ada 0xd8c297469d832e)))) (q (q (q (w 0x1232363c55b0abe 0x134073470588ca 0x193c34e878c9077 0x10c14b88cb083e) (w 0xa5e39584f109da 0x193e04c82a90bf5 0x16ea34ec6430dd1 0x2041e348cb86b6)) (q (w 0x18e62ff863891b3 0x732482c5ff0cc1 0x26441e490b832a 0x19562ff8654907b) (w 0x16ea45ac8b50389 0x17f4128490d8a2a 0x264487c5670bfb 0x712327c64f0552))) (q (q (w 0x15ac136463f8c7e 0x1a2634483469223 0x16fa489c2b70399 0x1a5c38083c10aca) (w 0x16ac47b47018bf2 0xbe247bc78d0f16 0x161c47b49158392 0x134a47bc4f109da)) (q (w 0x1c0c30949178a3e 0x24c3a049198c9a 0x24760f3825e9237 0x1f4a48fc81d112d) (w 0x50c490c0c305e6 0x1722296c52d0e7e 0x248e2be84910822 0x16bc47f48db91b6))))))) (q (q (q (q (q (q (w 0x164c1f085830b5a 0x1ad4185820f11b6 0xa6c32b86010cca 0xb8411d8899112e) (w 0x6540c1852d029a 0x1cac19e829711ee 0x161c27684f109de 0xa0c2ca452d8eca)) (q (w 0x236c437852c91b7 0x2382296c58709da 0x159c41748db8132 0x180432b8709112e) (w 0x1c260a6848f0d6a 0xc2a470c13d1241 0x14ac26948ff8cd2 0x249e0618272924b))) (q (q (w 0x198449185ff0d7d 0x8e444c88970536 0x9ec49087648bff 0x16b42c185ff0ee6) (w 0x4f42ad8523069e 0xe3c0c181970406 0x164c1f085951152 0x13c427680430b0e)) (q (w 0x165219ec33d09de 0x50c39f43e18b0e 0x14b419e44ef829a 0xcf6395829711ee) (w 0x39a296c5670ba9 0x207c30945ff8f9e 0x195e32b89268cc3 0x179e2f485e70005)))) (q (q (q (w 0x157c1c784650e11 0x534332830b041e 0x180432b45e985c2 0x13b40c182e10bd2) (w 0x1dba2f4c8f709e2 0x161c2ca827b11c2 0x17a43be88f709da 0x180617989268bd3)) (q (w 0x1cac14b833d0bd1 0x17e434b83c2852f 0x17a63758636867b 0x1f7c1ee45f98c2e) (w 0x18de1d280cb0c5a 0xf7232bc4210919 0x4f43164697920e 0xf0c33080e28e13))) (q (q (w 0x22a606380e68efb 0x38a30ac6f90c29 0x9ca470c0bd0102 0x23c445f48f785be) (w 0xe943be48bf88ba 0x248e2d585de91e3 0x161c494c4030b25 0x12141de829709da)) (q (w 0x24ae16a8272852f 0x1e042c983f11211 0x10c2c385951202 0xa5e14b84f109da) (w 0x24260408411079d 0x226a496c56d07b9 0x39a44dc59f05c2 0x254074492f8186))))) (q (q (q (q (w 0x24ce061888a9263 0x16fa49ac8891185 0x218412849378ace 0x23cc19f48618c32) (w 0x16541fc88b09273 0x13b402185870b26 0x166214bc29709e2 0x1c2c31948b187fe)) (q (w 0x1fd617987f49277 0x17f6159809f0bf9 0x93a49ec2df1185 0xec41f448e991d2) (w 0x250610c830c927f 0x16624a1c8cd07b9 0xb0448949458502 0x65c14385949227))) (q (q (w 0x25261ff8592928f 0x164a473c8f511cd 0x251a4a5c7a90802 0x10c4a588e7040e) (w 0x65c10388e6928f 0x23b448148e78086 0x2074128494b8b62 0xc2c4198272929b)) (q (w 0x6544a588fc929f 0x161c276890111ce 0x38a47ec04309e2 0x4ec04c82730f9e) (w 0x1da43bb87910186 0x252c2ee495188f2 0xb54479818312a2 0xfd42c948f591ea)))) (q (q (q (w 0x23f447a87311297 0x239c43781950506 0x13b402185871202 0x161c2ca829709e2) (w 0x196449e48e789da 0x1e32326c64d0e06 0x13c414b894711ce 0xf52276c58709da)) (q (w 0x10a42fe44f18642 0x239e237882e8bfb 0x23d6129856b0985 0xd8e2af83630ab5) (w 0x249a47ec3f10b31 0x240606185ff8bfe 0x15dc2e384cb04b9 0x132e2cd85970ae2))) (q (q (w 0xbd24a3c50f0b29 0xb142e383190a56 0xfd442249518b56 0x15f40f0825c92a7) (w 0xc724aac1e50b8e 0x10a41e14957844a 0x3f407f884292b3 0x25761fd859692b7)) (q (w 0x161c4afc5090b29 0x141c25784f892c3 0x223c36449638b0e 0xedc23983e48d93) (w 0x1eec40483c2911f 0x259602687189013 0xae615c82c70399 0x9724b3c22f063d)))))) (q (q (q (q (q (w 0x7260e4824502fe 0x25a629985351085 0x1ee24b5c5090b35 0x159c13a496d88de) (w 0x1bac387865d0bb2 0x25be36986d50df2 0x139a4b3c2c112cd 0x1b24261496f92de)) (q (w 0x170628c816b0b82 0x171a364c69b0981 0x1bac36a49718a2a 0x25ce1ca84a48dab) (w 0x129215ac2b50b81 0x1b3a2e0c39508ee 0x1844ad46cf9276 0x1b2e37586ca80c3))) (q (q (w 0x97a375c40112d5 0x104404085c90afa 0x131a49dc3c1078a 0x97c0b3857d12e2) (w 0x22843dd44c784ca 0x24fe1f7893e9143 0x6600c801b04c9 0x21624bac51f0b8d)) (q (w 0x22844b64859840a 0x2162450c0d308de 0xc7c12f8265048a 0x25de05a83d092db) (w 0x255a4bcc5790bbd 0x160412e495785ea 0x25f629d85dc92f7 0x139a2fac5f50005)))) (q (q (q (w 0x2474130497f8956 0x1c00280dc923b 0x19be338866e81bb 0x177a184c7130612) (w 0xfc03649819206 0x1be4369403f8076 0x260e21f83ce8da7 0x261616482bb0399)) (q (w 0x20224c3c09f12b1 0x19c43154809874a 0x19c62cf88e68c57 0x17942f085431205) (w 0x1e2c157874091cf 0x9bc16a85e09207 0x19d24c4c5670b3a 0x22f61948347117a))) (q (q (w 0x25b6162896d0631 0x178e2f185710bc9 0x7e00f81e902fd 0x23f20f4c58911e5) (w 0x2c413c45e58b12 0x23ce06988f684f3 0xa47ec2cd12a9 0x17ac00145f38be6)) (q (w 0xe2f880028bd7 0x71203cc60b00f1 0x18f40e245f18c76 0x77e32281de838b) (w 0xd1a305c685068d 0x1a2c1a3463b8d0e 0x191634683468c7b 0x10221a3c68f068d))))) (q (q (q (q (w 0x1b0c25644098d5a 0x12b636084ac8d0b 0x15ba343c6ef0add 0x1bd42b7468b8de2) (w 0x15be379856e8d1b 0x1e2311c70b0c45 0x1c0c0ef40798e06 0x1026381840883bf)) (q (w 0x1a2a343c7030d0d 0x1af430c468b8df2 0x18a635e86288c33 0x17c233ec6fb0cf9) (w 0x1bec30545f18df6 0x17ae37e85ea8c17 0x18ea0e2c6fd0389 0x1bf4256463b8dfa))) (q (q (w 0x19d637b8674895b 0x1b6a340c6f70d01 0x1b9433b468f8dee 0xe37280028cef) (w 0x182231ec6e50c79 0x1acc33c46098d66 0x17ce35985f28cf3 0x1872322c6b30c89)) (q (w 0x198c303461d8cc6 0x198e1a587dc8c0f 0xc0a356c16f11e9 0x1ace16f87eb1066) (w 0x1af60b78851049d 0x1b0615382a90e95 0x98448e801b02fd 0x216c3e086bc8d87)))) (q (q (q (w 0xb7c069826e8d7b 0x1b96482826e8db7 0x7bc2e446ef8e26 0x7541ad88428de3) (w 0xbe2379c4c3098a 0x16ac45585e1041a 0x1bde1ca849e8deb 0x18409646f988f6)) (q (w 0x18609680630252 0x1faa031c2a70d65 0x1eea359c23b129a 0x30c13746fb8fca) (w 0xbde17b831c8dfb 0x972038c1f100e1 0x72412287038046 0x23f410281cd0393))) (q (q (w 0x1c2e4b6831f0632 0x22ca3a5c673064d 0xf1a3eec3a9074e 0x21fc12848518cc2) (w 0x215243fc85b103e 0x7962e585c903ca 0x165a2fdc90f0bf5 0x22d247ac58907e2)) (q (w 0x178247ec187031a 0xb14385490f8b56 0x8c0f5817e8e17 0x17242be825d04be) (w 0x72412f40238b96 0x88c0e641c9848a 0x2fc2f64223845a 0x21ee22b887a845b)))))))) (q (q (q (q (q (q (q (w 0x3a24a6c57b07d5 0x62c4bf4955811e 0x263622c848c9317 0x186c073826b0361) (w 0x31c2fa498f8c72 0x3a40738097010e 0x2fc04380e29323 0x12c02385f49327)) (q (w 0x12324c8c9931322 0x115c43d8817902e 0x90c13749958826 0x12324ccc0bf132f) (w 0x243a4cdc41308ae 0x104c4c6499d8b1a 0x267e23e834e931b 0xf0c4d0c56d04dd))) (q (q (w 0x184c308881f0f9a 0x17224d1c0c301c6 0xc30749a58b5e 0x1761b4805c8007) (w 0x183e1b38027065d 0x12ac4d3c18b09d1 0xbcc23285d69353 0x26b604185f29357)) (q (w 0x210a4d7c56704d9 0x62413849b1883a 0xbb617685d49367 0x8b2454c0471151) (w 0x23841f440c7818e 0x123c2088453079e 0x1f8a116c3b10922 0x1afc35a89050fe2)))) (q (q (q (w 0x26d620f849091c3 0xc6a4dbc081079d 0x168c2df49b985aa 0x7dc0fd85d29377) (w 0x182c36e851c937b 0x7d44d789bc937f 0x17c432349af83ee 0x1a4210ec21d0c8f)) (q (w 0x9b24e0c3930c16 0x75428e49c385d6 0x270e12089c28a3b 0x170a4e2c171035d) (w 0xc8c2fb49c783a6 0xa844dd45f78a2e 0xe00180a69377 0x25fa053c03509d1))) (q (q (w 0x3a20fac1fb03ea 0x1f720fdc04b012e 0x27261e183c70646 0x272e1bc837f09c9) (w 0x1922053c033014d 0x14ec2af46498bda 0x273e25584c0939b 0xd0e1a283430725)) (q (w 0x1ac40438083085d 0xd16344863d0bda 0x2746131857d0b91 0x1474370c6430dc1) (w 0x13061af84c093a7 0x118424783750ba1 0x275e16d830693ab 0xc1a1bbc377091d))))) (q (q (q (q (w 0xc1a16cc2a105b2 0x14940bf45b98b72 0x276e00981ae93b3 0x1de04380770785) (w 0x38a4e3c1d5138d 0x17e40d949dd8c32 0x14ec27d45f981d2 0x158c4ea49df8b1a)) (q (w 0x48c003810493ab 0x1752082c01f02fe 0x169c2e9412388c2 0x278e061827093c3) (w 0x20b24f2c5411155 0x1ef24f3c2cd0a4a 0x146a1abc35306ae 0x14da3dec6450dbe))) (q (q (w 0x264c45a46e98dd2 0x186c16c81fb1152 0x27a610a82110cde 0x26ec1ab83731085) (w 0x1c1c248848d131a 0x8444f4869f0d7e 0x22d24f4c41f042a 0x22a44c982e3055a)) (q (w 0xc2c18682d903f6 0x123435f866f0c36 0x1aec38242d9883e 0x275e15089d68e0b) (w 0x27ae10882150c81 0x27b633287f10ba9 0x9ac31f89c50bd9 0x22a407382d7017e)))) (q (q (q (w 0x19bc30d8639060e 0xc1a135c5bf0e0e 0x27b418349c58cde 0x27be314812c93db) (w 0x8bc11282f51301 0x182437385369303 0x6142b380650bb2 0x1804137802f0316)) (q (w 0x188c3e687f1025a 0xbcc06180e70c22 0x262c1bd84e8805f 0x14de0c584ab09fe) (w 0x90412182ef1169 0x27c606189e304e6 0x5ac0d681d50985 0x241431c87c113e2))) (q (q (w 0x1a724f8c6d70da2 0x904177853902d6 0x278c139898b035e 0x185c3e688790bd2) (w 0x185e0c580c30c22 0xf9a4f9c5310ba1 0x18021f3c0bd0666 0x7324fac0e70f9e)) (q (w 0x16bc27c84f30412 0x172c2e485250af2 0x27d606189f493ef 0x18044fcc8ad0fa9) (w 0xb664f482d893f7 0xd9419749fd88ca 0x1c05683cf07a2 0x27fe2d785c6815b)))))) (q (q (q (q (q (w 0xf9402080ad01b5 0x16241d883f107d2 0x262428b85ba9403 0x17b43e687d70d12) (w 0x1e3404386650cce 0x268c185845908c6 0x107c4f482d913fa 0x27c44c544598186)) (q (w 0x1e2427f84ab0316 0x118e45585310a76 0x241418581a30c01 0xdd44e049898cde) (w 0x123424789ab083a 0x26544c486bf0e26 0x1e2c231878d08ca 0x11c02582df08b2))) (q (q (w 0x12ec2dd4459809a 0x205c3db44638782 0x280422c87808977 0x11663c3858901be) (w 0x123434883550725 0x186435d867d045a 0x13a429b865f0672 0x12ac0c589f104e6)) (q (w 0x162427e85090f12 0x12c0f483f10186 0x1d02116c04d008e 0xe4e208842110a6) (w 0x1d04429844d069d 0x11fc1c989a30126 0xe4a33ec5ab08fa 0x1c4c246882f0b3a)))) (q (q (q (w 0x19f43c689890d7e 0x8b43c082d90f16 0x1e1c22c845305be 0x14fc27d422d8ee6) (w 0x22dc29285c685b3 0x10406d4459839a 0x17b233ec3e907ca 0x1a46454899303f6)) (q (w 0x205e1e7888507a1 0x13d2417c0df1401 0x142429d85dd0af2 0x1e6423287e2910b) (w 0x60c0c58795110a 0x18443e687f104e6 0x1f8e16f80c301ce 0xa5c2ee857909e5))) (q (q (w 0x221628488850a76 0x1f8a4c4c9050dad 0x115c32247e38b12 0x1f3c139445788c2) (w 0x1f8e41787e28f9f 0x37c3f18a010ee9 0xbf44c747e3845a 0x107c4bf826b0dae)) (q (w 0x1e2c298859d039e 0x26742f185e111ce 0x62c27f82d505ba 0x22143c4818b1202) (w 0xddc096426b8b12 0x184430a86230d72 0x23fa1bbc0c301ce 0x39c01786150432))))) (q (q (q (q (w 0x1194017c0c306ee 0x9ae135878d05c2 0x24022f7c5ef0c65 0x9ac3c3482f85be) (w 0x9ae11687e30ee6 0x1f8e1d883f1079d 0x1e5428483e313bd 0x7a21f1c5890f32)) (q (w 0x4343a449018a12 0x2dc0948307091a 0x205c31186690d72 0x142407386110c2a) (w 0x11f423f81e90186 0x263e1f883b108a6 0xb7c4c789010f65 0x60c229802f07c6))) (q (q (w 0xbe417818b05be 0xf8e43c85370c2d 0x9ac116802f0ee5 0x85414789b0805f) (w 0xc2c183848d131a 0x188c33486b90252 0x17fc3088615030a 0xb7c061837701ce)) (q (w 0xb3c42f428f88a6 0xbc147877286ef 0x382017c22d04d6 0x107c246422d8c32) (w 0x8bc11281cc84d7 0xa3e4998610845f 0x1a0c2f589910486 0x14dc27483390cfe)))) (q (q (q (w 0x12ac025804713e2 0xf8c30843398316 0x1e24061833901ce 0x142427e87870f02) (w 0x185e4f382f487c7 0x9ec2ca88f507c5 0x27d21f1c589005e 0x1e043c4818b0672)) (q (w 0xf8c28484fd0f0e 0x9ec2c488f50b2a 0x9ba017c13d005e 0xc3219cc6650f9a) (w 0x8240cb43e39016 0x23fa104c4f909e6 0x62c4fd46158c2a 0x19fe0c5894e8cd3))) (q (q (w 0x97a35cc8210785 0xa6c4b847038e06 0x148c22487ec9017 0xbe01787829043) (w 0x972417c5850b25 0x15dc2e3870313b2 0xb7c13747038ae2 0xd9c19748ff8186)) (q (w 0x253e4e5848e9267 0x146c19486790dbd 0xb740c7826c92e3 0x31c0c88270931f) (w 0x2646320863f0be6 0x13961ba837109c9 0x11f41f2494f929e 0x23de06188f69327))))))) (q (q (q (q (q (q (w 0x13cc276c4ed09e9 0x16f24d5c5850b9a 0xe241a049b18552 0x16241fc85968713) (w 0x195e0a386569397 0xf524ecc6870e19 0x147c2e249df887e 0x174a4f8c5ad13d3)) (q (w 0x26024fac6a90e22 0xd3a4fec58b0a76 0x15941ed4a018732 0x123435083da9407) (w 0xc5c2a8882c8d43 0x28164918543130a 0xd02503c35d022d 0xfac504c3e9070e))) (q (q (w 0x166a1dcc5890772 0xbd418c4a0b8a1e 0x5fa507c967141b 0xca2508c027099a) (w 0x134a339c5e70ce6 0x2022509c52102f6 0x153c2ee4a1581a6 0x2be057800a8a9f)) (q (w 0xa5e279829709e9 0x285e09f845f091d 0x134250cc4af09a5 0xfaa50dc507095e) (w 0x185c5024a1d8762 0x287e2c289468c2f 0xb2c510c44b100d 0x2326464848c9447)))) (q (q (q (w 0x161c28384af052d 0x161c2838594944b 0x147c3fe8946944f 0x206e40d84e89453) (w 0x82c0bf801900dd 0x28ae2c2890e8033 0x2132508c91d1421 0x10fc2e5484d87de)) (q (w 0x1b2636483c4945b 0x271e15689c70619 0x101e20284070785 0x20e2517c0cb07b9) (w 0x8ec128483984ee 0x27764ee86529463 0x941e74a3384a2 0x21440714a35879a))) (q (q (w 0x18ac179812890a3 0x28de3ea84650e26 0x38a51cc23b0db5 0x5340714a3b8122) (w 0x24c21083c6947b 0x117417087e4947f 0x195e22e86569483 0x1a82521c86304a1)) (q (w 0x2916069845f026e 0x128a51dc0c31475 0x162c4be44a3873e 0x291e04f825092fb) (w 0x221a524c2cb0b95 0xb2c2e44a4b8466 0x133e26783d2949b 0x14ac2d582c90b8d))))) (q (q (q (q (w 0x294637286aa949f 0xfaa529c6550d99 0xfa21f5c3e9070e 0x123252ac58907e2) (w 0x53416f80c311c2 0x2966049863694af 0x1bf252dc27b04bd 0x1a1c32c46fd8476)) (q (w 0x199c40f8a3e94bb 0xf3c1b283d0947f 0xce619c830694bf 0xa6614c82950bc1) (w 0xb7c49ac2a91269 0x1004142859a94c3 0x299611d868694c7 0x161c533c5090b25))) (q (q (w 0x29ae28388a494d3 0x164a37ec2f30df9 0x1041f44a6d8a1e 0xec41f8804187ca) (w 0x18a432f4a6f8b12 0x30c47f82df0252 0x29ce2c4859294e3 0x129a4a5c5891295)) (q (w 0x161c4424a758732 0x29de29d89aa910b 0x29e62e3825909a5 0x29ee28f8523065d) (w 0x22e2427c18b109d 0x2cc42b4a7d88ba 0xfce1d883f314ff 0xc6a540c57b0b91)))) (q (q (q (w 0xa6c42f4a838aa2 0x15c42bd8040950b 0x4861618120950f 0x20e2544c13b060d) (w 0x11e424f4a8b858a 0x27fe28f89fe951b 0x103a547c2050ab9 0x178a207c4750b62)) (q (w 0x166a548c383070a 0xb841374a938a26 0x2a5e1db8040952b 0x1f8a54cc5ab12e9) (w 0x9ec2ca4a9b8166 0x2a7e289886e953b 0x1232550c147060d 0xedc1f44aa388be))) (q (q (w 0x2a9e2d589e8954b 0xf32554c3ff0b2d 0x10fc3f64aab887e 0x2abe05a8260955b) (w 0x982241c34b0905 0x2792054c1790152 0x32c3fb49e588f6 0x2ace3f382709563)) (q (w 0x16e222805b023d 0x9c416b80731169 0x22ba08fc26d131e 0x167c44c8893090e) (w 0x91412e498f85c2 0x87c41b4ab582f2 0x14fc110855a906f 0x13ca55bc5cb118a)))))) (q (q (q (q (q (w 0x162c27d4ab98b16 0xfec2c94abb8a76 0x2afe013817c957b 0x2b0626984d103ce) (w 0x147c42085c50af2 0x23405085f49587 0x2b1e20f8700958b 0x1f3406587e704dd)) (q (w 0xa440e64ac98f96 0x2b2e2e485c503de 0x1f603e82570491 0x264e2c683b71325) (w 0xac412781d90b85 0x1efa0ecc7d710b6 0x1eea566c2e108ba 0x34c567c65f0d52))) (q (q (w 0xabc3ec4ad18fd6 0x142454e47d9884a 0x2b56200888095a7 0xf6a56bc13d01c5) (w 0x134074482b9056 0x2b6e291882c95b3 0xf6a56ec5130b29 0x5ec4924907920e)) (q (w 0x2b7e2c5892282f7 0xa044e54ae18a76 0x2b8e1b3832c9397 0x2aa2572c6a3145d) (w 0x15dc5574aa98502 0x107c3f74ae79162 0xb660ca82d88fdf 0x244a574c53b0d8d)))) (q (q (q (w 0x255e507896712ae 0x166a507c13d1545 0xa6c43b4aa38802 0x2bae22385c890ef) (w 0x1722278c08109e1 0x150c4c24aed8896 0x10fc540898295df 0xe0c2534af187fa)) (q (w 0x10be1aa842e95e7 0x16fa53bc50914ed 0x263a57ac59f0e0e 0x144c0f4498f8552) (w 0x2be6142859695ef 0xcb257dc41f0bf5 0xe7c2524afd804e 0xfbc4c14aff82ba))) (q (q (w 0xb2c42f4b018762 0x29561d88a549607 0x257a582c5851539 0x161c14b495f8b16) (w 0x16e0ab805a852f 0x2b9a054c27d0151 0x142c16c427d8502 0x198e21b866285b3)) (q (w 0xee2031c13500c5 0xe5450043b98012 0x29c609d8a7095cf 0x13ea55bc50b156d) (w 0x2a227bc4f70ae6 0x13fc4c540a9848e 0x2b61da80ac848f 0x2b0a1dac4270bed))))) (q (q (q (q (w 0x109c1ab44fb8a1e 0x104c20e834686af 0x231e25588c68bef 0x133a4c5c08f1359) (w 0x17242e589d10af6 0x133e05b82cf0896 0x172c2bd860f07a5 0x2dc167885313a2)) (q (w 0x2594395460f8896 0x1cc05388b4935b 0x94c12781f70516 0x19544618271035a) (w 0x62c11d89050c72 0x6b40e9824e83ef 0x8ec31c865503ee 0x17bc0d641d38316))) (q (q (w 0x62c27f81f503fe 0x1cc2f941f5848e 0x13141388015014e 0x216c3e087cd04a6) (w 0x12ac11d86350c66 0x29e0c584ff02de 0x19540e9800d04a5 0xea434641d38476)) (q (w 0x14742f983270b42 0x130c379800f06b6 0xac0e986cd098a 0x1b7405381af035a) (w 0x14dc32085f10cf2 0x12ac0c584ff09d2 0x29e0b7823b03ea 0x7d62d483af0d19)))) (q (q (q (w 0x168c19387dd0d19 0xd6c34489bf0cea 0x179c1d3874a83ef 0x7dc2d481f50d1a) (w 0x130c1ad81d5014e 0x14dc0e986cd098a 0x13a40d7802b035a 0x74e255818b09fe)) (q (w 0x6ba0fac6850dd9 0x20220c6c18d008e 0x111c39f41f78196 0x16b421d885283ff) (w 0xebe1b385ca874f 0x15dc4bb8a11155d 0xa0405a85970aea 0x1f2c55940b587fe))) (q (q (w 0xd9457e451d8f9a 0x147c51484d109a6 0x94c52984c48b53 0x38c3ef87ba8bdf) (w 0x16fc41489588be3 0x86a33ac5670ada 0xa3413646498c92 0x2444273428b8516)) (q (w 0x9c266832e851b 0x14c00544cd94be 0x149416685ca8d0b 0x11e41fb8afe859b) (w 0x30606083da8dbb 0x19cc1a384170781 0x90c13846f38bea 0x232c1e0474b819e))))))))) (q (q (q (q (q (q (q (q (w 0x1f7e3eb881f084e 0x28e2f3860d0145 0x1e82414c32f07a5 0x263a488c46508be) (w 0x2bcc25049598476 0x33c06a80a292ef 0xfbc555498f8196 0x28463e086ac937f)) (q (w 0x297e17980d304e5 0x2abe062846907b5 0x1a0e2fa86830675 0x2ace233846d1085) (w 0x1232561c57f07a5 0x12021aac48f06aa 0xb9c5444af38816 0xfc41ff872e9513))) (q (q (w 0x1e3c1fc872c95ff 0x14b409f88ea8f1f 0x64a583c2e708ca 0x17d2318c5f30c62) (w 0x224094812b005a 0x4aa085c09b0216 0x2b140808129005a 0x1abc085842f011a)) (q (w 0xdd41a3860b0c3a 0x188c246848f06aa 0xb633686bb0cca 0xc1a080caff0f1d) (w 0x17542d38b07005a 0x175c09f87b710f6 0x1c4a016c46505ce 0x4fc173802d138a)))) (q (q (q (w 0x42e2f38602805b 0x1eca095c5851155 0x17c21bac5850b0e 0x180e049842f8196) (w 0x1cc01a83711165 0x1eec24480150646 0x1aec1e183c107b2 0x1c3c388881f0d4a)) (q (w 0xd622e83a50e1a 0x21e4138856b09cd 0xeba244c90507b3 0x5bc12943af86ca) (w 0x187657789228c17 0x6e0dd801b036d 0x6ee04c80910e85 0x7be0f881ef0249))) (q (q (w 0x10ba311c90b09ed 0x72c16946af8276 0x1cc051478f838e 0x116c22a8688938b) (w 0x291e1538a46958b 0x9ba569c58715a5 0xcfa577c23b0196 0x141427a4b07807a)) (q (w 0x1a24340833a9613 0x2c360c588c29617 0x25a2587c18b124d 0x11ae2e987b708d6) (w 0x29a588c5850bbd 0x2c3412782eb03b6 0x21e43e6885b0476 0x18d43e084c30c66))))) (q (q (q (q (w 0x18ce27f84ab02de 0x2c4e0b7818b035a 0x177a58ac161094d 0x32c28e4b178b16) (w 0x2c6e06583de9633 0x134a374c6430dd1 0x2afc2684b1d82ce 0x33c1ed4b1f89a6)) (q (w 0xf0400a898e9643 0x117452083de9647 0x26864d08a2e964b 0x28d24dfc3b1137d) (w 0x130a593c43f0762 0x190a0edc1d703b6 0xc12594c29d054a 0x13fc5894825904a))) (q (q (w 0x8f411f88fc9627 0x193e20f864e9657 0xc2a085c10b009d 0x1b3c4bf4b2d829a) (w 0x222457746cf919e 0x1f9c37785d69113 0x117406582e11482 0x2cbe154802c919f)) (q (w 0x2c943f384e3115d 0xb84467845d1482 0x26443f44e38196 0x1bbe3f386ee90ff) (w 0x32c45c88cf8fca 0x20741274b3185c2 0x2cd60b7824e9667 0x8ec599c16f1665)))) (q (q (q (w 0x2c6e22e8b1a966f 0x9b211ec23d049d 0xc942624b398482 0x12c2f944c582e2) (w 0x18fc0c485ec9677 0x168c15185bc967b 0x2d0601b85f4967f 0x15723efc3a50fbd)) (q (w 0x1f9c36d4b43873e 0x1f9e3e5845f01a6 0x230a5a2c0d50bd9 0x3920cec305033a) (w 0xf025a3c0470192 0x142260c3230982 0x1ac42164b498292 0x14642de463d8c7a))) (q (q (w 0x2d36222834e9697 0x16742e84b4f886a 0x2d4e17085d296a3 0x3941bc800f1179) (w 0xd643dd840707ba 0x101e1d283c3078a 0x2d560b782a704a9 0x2d2a5a4c02b1691)) (q (w 0x344ed4b4b855a 0x84e109863e93b7 0xd1a176c5a705d9 0x175c2ea837b0b4a) (w 0x8ec0b4817686f7 0x12bc55c417782de 0xca22d2c5050a76 0xd6421686b10cee)))))) (q (q (q (q (q (w 0x109c20b8688885b 0x84e10b82128cef 0x1ac63c284470e81 0x8f20ffc1ff0eed) (w 0xd64339423d8546 0xc0a5abc3c3078a 0xb144ba41098212 0x2d6e152830496b3)) (q (w 0x7d2273c8fd09cd 0x9c4137818b0b9e 0x12bc29d8b0883eb 0x27941a748fd8b16) (w 0x1bb2584c4330886 0x33c4cb46ed8b9e 0x1bb612186ed132f 0x4460898111060d))) (q (q (w 0x42c0d189c30425 0x57c3a2410b8bda 0xb74320411382a2 0x62c1bc8b0a82bf) (w 0x270e2d8834e8427 0xb0e16181591071 0x2d762a08435069d 0xc7418f82c105e9)) (q (w 0x8a44898a0c8583 0xbd210fc2c1043e 0x8cc18e831f058e 0x1d9404f87408583) (w 0xc7c11482f4858f 0x27c08942298632 0x20dc18e411390e2 0x8a416482bb05ea)))) (q (q (q (w 0xaee22388068453 0x1bd241bc4ab0985 0x170a122c577048a 0x2d041ee45c38552) (w 0xb7c06988f3132e 0xa943204871868e 0x27c3934a0d853a 0x7325a0c8db0e46)) (q (w 0x220a115c2210456 0xe2c2404b5f8afa 0x172a5b0c90f1246 0x168420441e783ce) (w 0xa940b9824e8813 0x168603d800a82e7 0x20425afcb5f04bd 0x12ac2604b63882e))) (q (q (w 0x2d7a5b2c7c1103e 0x26f41824b5f859e 0x1e2c525874096cf 0x4fc3504a4b8ee6) (w 0x195c21086b896d3 0x14341f046b9874a 0x59c040886896d7 0x13d212ec25d04be)) (q (w 0x1984316425f8a7e 0x28ba330c3a5078a 0x117c5b4481b9036 0x2d941bd4b6981a6) (w 0x117401a88bf0d6e 0xe941708657132a 0xdea5b2c1470842 0x17d440f87c10982))))) (q (q (q (q (w 0x175404e86b70ac6 0x265422e8035117e 0xe9417086b90cae 0x1eea01ac1470842) (w 0x1a821bdc45d1482 0x1aa420344c1827a 0x196432f881f0c32 0x25ec49281cc8ac7)) (q (w 0x6f410188b7156a 0x100454941b98372 0x80e2c28adc837b 0x1a122eac8a10f1a) (w 0x17543c5468580aa 0x9842bb85948bab 0x1e324bdc1790a22 0x10042cb4ab5943e))) (q (q (w 0x131c34d893a96db 0x1a6e4018a92898f 0x27404583370be9 0x51c35c8b65102a) (w 0x1d0434d845d0842 0xb3c3c487730f1a 0x16142c38835058a 0x2762ea83a515ba)) (q (w 0x1d043c284211489 0xe9404e80b1037a 0x5e40dc409d8f0e 0x27428880a90d0a) (w 0x22843c6409d8baa 0x2a7c2c2878b0153 0x17562b586e48373 0x38c0728b49145d)))) (q (q (q (w 0x1a1606586190d52 0x2a4a263c2cf098d 0x504330469b8806 0x2d7c3a046e58126) (w 0x1dca40ac0810126 0xe9412e86e5058a 0x1f3437685f484bb 0x11b43088337068e)) (q (w 0x18b431b877d080a 0x32c1d28141085e 0x2a2c24d884a8ddb 0xc8c19286ed0ee6) (w 0x1e34441874104ba 0x2b7443685710aee 0x1e2425585131526 0x21c212ec81516d6))) (q (q (w 0xcd420c87cd0f96 0x18b431b877d0c22 0x106606583a50282 0xef4395825d0d35) (w 0x1e1c0dc809d07ae 0x134c0128ae2813b 0x15cc56e402589aa 0x5e4288897b004a)) (q (w 0x98212ec3bd0373 0x962b98577004a 0x278204ec25d0139 0x9762d3824113b2) (w 0x51c01a80d50d41 0x11741d284210116 0x169e2c2886e806b 0x17d4342865f1331))))))) (q (q (q (q (q (q (w 0x1bb6065837a8beb 0x1b26191835f0d91 0x1652438c14d085d 0x1d92425c84b0ae2) (w 0x117c260409d813a 0x17d401b88e28983 0x181c0a08a590d0a 0xc941df83470c7a)) (q (w 0xde06583a50646 0x130204ec27f0139 0xefe06583a5083e 0x39a2fac00f0789) (w 0x55c25146078c2a 0x18561068aca8947 0x18f62d58a2b1156 0x2743b246858b0a))) (q (q (w 0x238e45b8974813b 0xda263c0b1098d 0x9fc0dc403788ce 0x24ee20188808373) (w 0x3bc41a497b8f52 0x2b743b982c51072 0x1a6a4ecc27f1526 0xac58549e184fe)) (q (w 0x3943dd83dd08da 0xf761d286130d46 0x13da515c2e516cd 0x21ac2034a458a62) (w 0x192c32987cb0c32 0x2a2e30980e4880f 0x2b1c12784bf0b85 0x107c154885b0fae)))) (q (q (q (w 0x107c5b444bf8476 0x227e22f889e953f 0x291a571c0d306f5 0xb7c568486390c6) (w 0x16625a4c45f15a3 0x1b8428d45998a22 0x8ec43189868dc3 0x237c3f98a7c90c7)) (q (w 0x2d7e14d87c68fe7 0x38a0dec2870379 0x32c3be4b658276 0x18443e68a3896cf) (w 0x28e6062813b01c6 0xb7c3e94b6f8132 0x1adc44f4b718276 0x2dd6143895e96e7))) (q (q (w 0x1e125bbc5110b29 0xb0254fc3a5153e 0xa0c54942c182b2 0x54415c831e96f3) (w 0x2df64af878c96f7 0x1e1a5bfc6550f8d 0x4f42f84b81956a 0x2e1604c8b838196)) (q (w 0x117c5c24b8788ba 0xcdc19a88b2970b 0x29161998a449167 0x94c5ab80170789) (w 0x1b6a00bc85b103e 0x2e26069845f159e 0xd3a528ca510f75 0xcdc34b4b8b870a))))) (q (q (q (q (w 0x8ec54a4b8d8322 0x2e3e29281cc952b 0x28520afc2d702bd 0x11bc3574a1588be) (w 0xbfc5bf86aa8d5f 0x26421787bb14a2 0x1f1a17fc0cb0476 0xb7442d8643054a)) (q (w 0x1df430985f705ae 0x53451e845b0fa6 0x10840a1877c96ff 0xcf619e86589723) (w 0xb6616c88c513ed 0x8ec17080d314a1 0x2a4a5c9c46f013a 0x18440714b95900a))) (q (q (w 0x2d960628b64972f 0x1ce2568c45315a1 0x1caa5ccc7a9037a 0x16144028597050e) (w 0x2e4c5c48b991737 0x2dfa5c9c09d0476 0x32c17f8099074a 0x2745b78b9285ff)) (q (w 0x207c46b8a4a96ff 0x34c22f83db0d46 0x1cac46bc5b7074a 0x292e0cd87f7013a) (w 0x292c0cd87f71729 0xa6c18c87729497 0x1aac16a86550f8e 0x17c41ed8a51025e)))) (q (q (q (w 0x32c11d8099074a 0x121449d89108be3 0x37c1eb83bd0be2 0x17244b48b509277) (w 0x1f1c41e829b03ae 0x1aac35486550e22 0xbac2088413083a 0x1174528880907b6)) (q (w 0x75e11d8099074a 0x1aac2e4865516bd 0xe9440483db0822 0x121c19e48098132) (w 0x178416a87d315de 0x16ac2c2880908a6 0xa5a19ec099074a 0x1674286871113e6))) (q (q (w 0x20243bd86a90af2 0x1dfc22e81d707b6 0x24ec1418ab1067a 0x17c24f9c19b074a) (w 0x2ac604e8a4b08de 0x1784455849b0c29 0x16ac2c288810452 0x25ec3b982298f1a)) (q (w 0x37c1eb83bd1562 0x292c2f8845313e6 0x11bc40445f1813a 0x17c414187728c2b) (w 0x25ee43c81d28be3 0x94c2f7864b064a 0x8ec0b784ab0c66 0x5b60b6817693e7)))))) (q (q (q (q (q (w 0x62c0bbc0d3120d 0x8ec1d2845d0ea6 0x41ac88bc9497 0x207c00b83c3078a) (w 0x241c32c833508ce 0x34c5c682710d2e 0x62c11d83a513e6 0x2ac606a8b8c917b)) (q (w 0x3c405e846f120d 0x22f4040872b0226 0x292c40287530316 0x8ec12585f1074a) (w 0x44e10281e481e3 0x29420f2c2cb15d5 0x292e06988bd85e6 0x165c5a8c5870f11))) (q (q (w 0x8ec5254b8d900a 0x3c45c68a4b88ba 0x3c4142872a81e3 0x7342a5834e81e3) (w 0x62c22e81768a97 0x42c43585f4971b 0x94c0d681af0ca6 0x18d458682eb02da)) (q (w 0x62c11d80170cb2 0x1004533401793e6 0x1dec2c38a4b0eee 0x8ec5c687508217) (w 0x114c0bb41ad874a 0x7fc43a84010942 0x27c39f81ad0eee 0x42c0c583a50476)))) (q (q (q (w 0x17c407887510e52 0x241c067801682ef 0xe9411d8ab108ba 0x43421641ad8316) (w 0x1e412883c3078a 0x1964233885b103e 0x4067874b120e 0x6b400b823b074a)) (q (w 0x2ac40c5817713e6 0x3c439487510216 0x17c42db83a50476 0x142428787aa8003) (w 0x1b1431c897a802f 0x12ac0b784c30d9a 0x154c4c040798476 0x16543c68741110e))) (q (q (w 0x221a078c80d050a 0x102c2a7410b8aae 0x20b456d8807089e 0xbd4502410d8b56) (w 0x1e3408681778592 0xa141de859516da 0x3c640680f1020e 0x1654416810b0219)) (q (w 0x1caa085c28516da 0x243a000c00101e2 0x3c62d585df0716 0x9d2000c0010ee5) (w 0x142448287890316 0xbcc06987bb0d56 0xb1422e8a5b0472 0x1d9440187530f1a))))) (q (q (q (q (w 0x4361428af90b2a 0x1c0a0d6c2c50ec9 0x251c38541ff92ea 0x2be4086876501de) (w 0x1c0c3b240ef850a 0x3bc2b8828512ea 0x42f8872b035a 0x1c2c24d80228003)) (q (w 0x4364a380ef858a 0x5dc1de85850215 0x42c2872b050a 0x52c41d40018ee6) (w 0x5de5c8873c8217 0x55430d810b0e29 0x180c3dd873d0d56 0x1d6a0d6c12f0196))) (q (q (w 0x20f41e2819f0972 0x186c32a881f01ca 0x1aac35186a90ade 0x20243dd89070b3a) (w 0x2641d280cb0476 0xb2c111831a84eb 0x16bc16a87490e3e 0x2e44097814b03ae)) (q (w 0x32c21788090df6 0x75e04c845d074a 0x20a5c14b15b1 0x100c2cb4223970e) (w 0x1d94216c27b0817 0x121406f83d7077a 0x21a2111c0010446 0x110c57e444f8ad6)))) (q (q (q (w 0x147c27d8a1b09a6 0x100c13a84b9895e 0x92c06f83d7077a 0xc8c1e2454f8a12) (w 0x194c42d886b07ba 0x5bc41e43dd907a 0x154e32c856310b6 0x15be04c80cb15de)) (q (w 0x2641d2816f07b9 0x119c3c383dd8196 0xef42a784030972 0x136412580df07ae) (w 0x2c7441e44b98a12 0x153e20384af0a3e 0x14242c984b90ea5 0x186c0cf80e48973))) (q (q (w 0x101c48386ab107a 0xe94065823b0f76 0x7d430845f58132 0x5a40cf864301ca) (w 0xbac1788271107a 0x8ec2b78563080e 0x17d404c83a50196 0x7d44f9878883eb)) (q (w 0x12e63a984b90132 0x165a37dc42d0ed1 0x1d943a8c27b01de 0x141c077483b8966) (w 0x1d9413d8a9d0b2e 0x9ec086859690d3 0xf5c1de86fb0eca 0x17c411184b901be)))))))) (q (q (q (q (q (q (q (w 0xb2455f410d8002 0x88e4ba84d109a6 0xb140ff44b98a3e 0x15c43b281ff84f6) (w 0x21d608685f10df7 0x15c400080cb0c29 0xb14381410d821a 0x11bc45e461584f6)) (q (w 0x43608688748e07 0x243ac45f1705 0xb1452d4887970a 0x22f62be85ab0ee2) (w 0xbd4022838f00e1 0x2d84073848b061e 0x1ad40858715027a 0x10ec35587cb0c36))) (q (q (w 0x117c46d81ad07b6 0xe941eb827b0ee2 0x10442e380cb090a 0x102c04088bd0b92) (w 0x121406f83d7077a 0x1c6000810d110e 0x1c416582c511b5 0x1c600088750002)) (q (w 0x6b613d84030995 0x221c038842d0e9d 0x37c2f883d7077a 0x1dc2038c4850002) (w 0x15c42c28b8503fe 0x43400085f100e2 0x114c487878c80e3 0xccc31b41ff84ea)))) (q (q (q (w 0x62c3d98963024e 0x114c138890f0306 0x7fc25985f50ac6 0x32c11d856f05aa) (w 0x17c40008099021a 0x1ea43a88770824f 0x1da441d876a83ff 0x102e13d861684eb)) (q (w 0x251a0ffc1ff04ea 0x180a13ac77104f6 0x243c098842d88a6 0x1da40f282f50e7a) (w 0x126c4a8456f8b56 0xb1440984cb035a 0x9d4527856f04f6 0x17c41eb83bd03fe))) (q (q (w 0x1c4086800101be 0x154c1384127824e 0x49a0d6c0cb0476 0x201a093c10d101a) (w 0xe941e1841116be 0x38c309881f10b6 0x79439d80930262 0x9d63ac85ab018a)) (q (w 0x165c24d895101dd 0x9d43a7827b1026 0x49c3b087590b0a 0x42f8810d00e2) (w 0x95443b86ac8003 0x6000877280e3 0x94a077c0990359 0x149417a410d82da))))) (q (q (q (q (w 0x164c1428402824f 0x13f41eb83bd0b2a 0x6b63b984850002 0x207c41e84bd0789) (w 0x1eec35586a30caa 0xf1604c83a50196 0x1d4c1e2846707b9 0x1da4434876c87bb)) (q (w 0x154e1ee81f4897b 0x1d743ad80cb0a9d 0x12f404c83dd0aa6 0xa0c54e8593100a) (w 0x427e81ad0b2a 0x12f627f875287bb 0x12f43a981f50ec9 0x2a742c983dd100a))) (q (q (w 0x13f40d685950506 0x246407243dd8002 0x3bc0b781a5107a 0xa0c06581ff0132) (w 0x427e81ad0b2a 0x1d3a0d2c4b307ba 0x20f20ffc76104ea 0x32c07784070342)) (q (w 0x7fc0d280ef8132 0x2a74141880507ba 0x6b427e85950b26 0x293c2b741a18002) (w 0x6940d087710ed6 0x2a742c9880503fe 0x13f40d685950506 0x6863b983dd0002)))) (q (q (q (w 0x6dc00d82c90301 0x241c16a8183062e 0x100a00dc3a514a2 0x12141eb83bd11ae) (w 0x13f43fb859b0ea6 0x6840008b5109fe 0x6964f087268303 0x6040d289d90ec9)) (q (w 0x12145a884ff0ea6 0x68400083d7077a 0x1e9453187348303 0x20143fb859a834b) (w 0x13f40c081a509fe 0x6060d085870002 0xa0c14284b90e65 0x15cc2b884fd04f6))) (q (q (w 0x6942d48786834b 0x15cc00084fd077a 0x6820c0c1810342 0x11bc1e241a596a2) (w 0x9ec14187610e9e 0x75c3a741ad8b0a 0x161c2c287610c2a 0x180426f85d883af)) (q (w 0x7fe165831705aa 0x159c0ff8b4102ed 0x37c27e83a50036 0x1aa438886ab120a) (w 0x8cc065845d0f76 0x24ec4f087710966 0xf5c1de848503ae 0x6b425980df0b0a)))))) (q (q (q (q (q (w 0x6840c081a509fe 0x8a43d4401b8002 0x12f41e2845308de 0x20e424d89e082ef) (w 0x1d940ebc2c51096 0x166c00d84bd02ee 0xef40d284ff035a 0x161400084fd07ae)) (q (w 0x6e0c080df0342 0xa0c3b681f50eb9 0xdd43d585a904f6 0x161c2b984fd077a) (w 0x1dac3fc822282ef 0x15c427e85b701de 0x696141827b0ae6 0x138426d8a6515c9))) (q (q (w 0x158c57782710b9e 0x32c04c823b1012 0xa0c0d287610e9e 0x16142b883a504f6) (w 0x66c37d41a582ee 0x4bc31b40ef81de 0xa6c16a84e10632 0x101c1288aef04e2)) (q (w 0x264065823b0ac6 0x60400d81a502ee 0x1d3a0bbc0010342 0x6b62b8875b16b2) (w 0x16a42cd81d70ed5 0x13f41eb83bd035a 0x5dc06f85730002 0x60400d81a501de)))) (q (q (q (w 0x63b981a10002 0x1c0a00dc1271059 0x49e11d80ef81a6 0x13d20bbc54915bd) (w 0x13140e941818a92 0x19743e085e90daa 0x8ec0b784ab0cb2 0x6962ce88ae8343)) (q (w 0x261416482f502ed 0x1a7c244869482ef 0x31435041ad8786 0x7d648c825483af) (w 0x6020ffc9ff045d 0x6062c581cd1216 0x16bc14b853f0399 0x1aba111c5250af2))) (q (q (w 0x1abc00042298132 0x8ec5c4880284eb 0x1d9400082fb0512 0xf1628483e1114a) (w 0x1b6a1eec29b0059 0xf8627f823b0342 0x2c32203c8030511 0xb8427f84898342)) (q (w 0x1e627f80788937 0x101e2ca84070b25 0x20da25cc81d1619 0x15142ac44bd89fe) (w 0x1e1c1f0800089b7 0x14b21e2c3c50f12 0xf143b243e19062 0x15cc5608974878b))))) (q (q (q (q (w 0x14b6287851f0ae2 0x417d8b49080d 0x1d941e2850f0a5a 0x2c7c0f084d2878b) (w 0x101e0c18a4483c3 0x2bf21e2c3c50ea5 0x15e426884d3075e 0x14b6287851f12ea)) (q (w 0x17e22a2c5051431 0xf6a2a4c04d0292 0x11c073454f919a 0x10040a984a68aa7) (w 0x15be14882d28ab3 0x79e29581e71249 0x93a295cac90c21 0xf8447545cf82d2))) (q (q (w 0x86010805c87c3 0x231a02ec3ef164d 0x7544e945d989fe 0x17d61d58aae8be3) (w 0x88a10fc277043d 0x10a433a42238a12 0x18060618b7084ef 0x1b3a2d4c50f0b51)) (q (w 0xbac12e460389fe 0x74e0b781d284bb 0xb62030c13300c1 0x1f7437941338a16) (w 0x132451a832e85b3 0x15d41e683670b36 0x15c421f85c507f6 0x133c30744c992ba)))) (q (q (q (w 0x68627f81a0899f 0x1df2260c0c50981 0x100c417460f8822 0xef41678aeb0a12) (w 0x19d614085ab07ae 0x1cac4be81410859 0x258414086750e82 0x10b63c685ab0002)) (q (w 0x2582307c60f1595 0x10b41e246758502 0xb3c0588834885b 0x251c2b985a88163) (w 0x243c106860e8b53 0x21c40a684530256 0x161400083a50f4a 0x24aa307c0cb0b56))) (q (q (w 0x114c308890f0f9a 0x44388a3d0d5b 0x14c409546af8196 0xe940fb81ad08a6) (w 0x10620d6c18b0196 0x214c3a286e5064a 0x13fc0d684110d92 0x16ac00083a50956)) (q (w 0x6b62c2818b0d5e 0x114c095854311c5 0x1bd20fbc5ab03ee 0x1d140a0842f08a6) (w 0x10442e48853057a 0x1abc0d687a303ee 0x417d860f0316 0x10ba0d6c5ab0b0a))))))) (q (q (q (q (q (q (w 0x1d040a0862d0d5a 0x6b444187890316 0x16ac2c280010196 0x10b43c687530e56) (w 0x241447941ad878a 0xe941e1818b0d3e 0x1d4c1c987890002 0x6b414088811006)) (q (w 0xf14216878d0b56 0x7de1b88682835b 0x29e220cc6b90e81 0x2b3c479442d8a3e) (w 0x1e240c580d308de 0x1cac140800112c2 0x1d4c1e281ad04ea 0x140c31d86d8835b))) (q (q (w 0x66c3308b7f0646 0x21c422a845b09b2 0x1daa13ac001029a 0x9d406587af067a) (w 0x18043b44275835a 0x1dc2281c001067b 0x13e40c186af16de 0x9d431b84af0666)) (q (w 0x161c0008503029a 0x1cc213ac1ad0a1a 0x9d427cc7271692 0x9d60d682870002) (w 0x161435784e10139 0x18dc17f87710eda 0x419e8001029a 0x4143827509f2)))) (q (q (q (w 0x13f45bf4275835a 0x4300876485ff 0xcf45cd8738867b 0x6b41438275090a) (w 0x13e6436878c84eb 0x40d682ff04ea 0x172c2d78b8e84eb 0x9d2281c8c50b92)) (q (w 0x1e3213ac765024e 0x9d400082ff0b4e 0xde401b45a7835a 0x1b9452c842f0efa) (w 0x15c444187410282 0x1e1443781b90f0e 0xef42db80cb06f6 0xb8417f819b074a))) (q (q (w 0x2c456e40378002 0x4395827f0832 0x9fc2d38037172a 0x2a8a01bc1ad04ea) (w 0x17a40e941ad850e 0x2624274427590f2 0x169e0a080e28833 0xc1a307c88b0c21)) (q (w 0xb5403043e187c2 0x51c0a6872280c3 0x24c04b898e8c6f 0x206c2b586968cc3) (w 0x524303456b8196 0xdec3c64149809a 0x1cac000824b0cc2 0x181e01b83c50f0a))))) (q (q (q (q (w 0x1e1c19284fd098d 0x41c05889c50b2a 0x16a412580df074a 0x131e06a83bd0502) (w 0x1e243c384ff0069 0x258400084c70e82 0x1d4c1de82810b52 0x1e143c6800106f6)) (q (w 0xd601b8607078a 0x5fc1ddc0070775 0x294411c82630b06 0xe9c5b082d508be) (w 0x16ac1de83d7059e 0x12c406989e70b0a 0xf5c1de840314d2 0x181e48d872a898f))) (q (q (w 0x91a263c081098e 0x143c49446618a62 0xf5c2638585077a 0x131e01a83c5006e) (w 0xeea0e4c2bd0391 0x9842c1817f081a 0xb540698a510472 0x150c37a85df08a6)) (q (w 0x279c4b084b108b2 0xbec2d583bd07ae 0x72404085850002 0x131c1408a1f0502) (w 0x1e1401a83c5006e 0x141c2a389aa806b 0x7ac0824239895e 0xe9c2e589d10b5e)))) (q (q (q (w 0x4162238883059e 0x247407980dd02fd 0x165c2bb86c304c2 0xf5c30382810802) (w 0x297a06ec081020a 0x3ce23780d30a9e 0xf1401a80dd006d 0x126426d834e81bb)) (q (w 0x164c4f484330886 0x96426985730af2 0x14b428785a9116e 0xf1401a83bd0a3e) (w 0xa4417c403581ba 0x416155830281bb 0x18a433281090251 0x42609a865f0f9a))) (q (q (w 0x2cb40f5cac90cc9 0xe9e23a834e857b 0x13e219ec33d0e55 0xa1c1ddc00105fe) (w 0x1d940938035067a 0xef41eb869a867b 0xf1601a833d04fe 0x22fc3f884dd0bad)) (q (w 0x1d0432b81470d6a 0x1e242b880b10726 0x41d289610b2a 0xeec04e82e108ba) (w 0x9fc12582ff0f0a 0xf14000833d006a 0x20540d6872a8163 0x9fc000803705fe)))))) (q (q (q (q (q (w 0x601a80b1067a 0xd611588ed0301 0xde45b89a50399 0xf82058c2a70059) (w 0xa742f8418185ce 0x8ae55e8784835b 0x1f0403842ff8f02 0x38a038c16f10b6)) (q (w 0x1f0c071433d8fc2 0xeee42d8a108727 0xf1621b8449069d 0x201a1f0c44b1491) (w 0x1bc43f6417782ee 0x2bb4391440d8b56 0xc64089831e8933 0x131e10281cc8227))) (q (q (w 0x2daa111c2230b91 0xaac32044db8506 0x101c41544dd853e 0x1b6a203cb1b0a3a) (w 0x74418644f98f9a 0x101a0e8c2a504aa 0x117406587cb0fe2 0x136c51c8772880f)) (q (w 0xb7c09d88888a8f 0x151e2a387648a9f 0x172e2a3828912c1 0xbac1ed83ad0219) (w 0x8ec138818908ba 0x5dc07883c4821b 0x428482fe8caf 0x2b2217fc4850b0e)))) (q (q (q (w 0x216c3e687cb021a 0x117438486130c22 0x195c3c6410d8196 0x2bbc16a87810b0e) (w 0x43456b86110f9a 0x406587530f0a 0x1d9417f85cb0a8e 0xbfe1a88842821b)) (q (w 0x126614d82a70931 0x192a086c10d0e55 0x16b41a744f989f2 0xcae195834e8a8f) (w 0x2b322a9c0c90aa5 0x1449c45cb8196 0x157c5618381065e 0x88412f85230a3e))) (q (q (w 0x5a60b481aa84bf 0x2a5452088ad0f7d 0x97a0d5c45d05c2 0x161c55b8133032a) (w 0x112c281853f0a12 0x157c1c085468267 0xb2c11285c913ee 0x14fc09982891606)) (q (w 0x161c3a2844b0a06 0x29a41fd850912c2 0x136c099873e832b 0xb2c11183e084bf) (w 0xa243a082238896 0x25840ca81ab04be 0x32c08680910102 0x29a20cac0010f02))))) (q (q (q (q (w 0x4cc144425f87f6 0xb6c4f541338446 0x1d92111c30d060e 0x148c1d34195832a) (w 0xe9e556897d13ca 0x25822a3c23b11fd 0x1ea43a681338266 0x20412f8091032a)) (q (w 0x153c3bb4657821a 0xd241a584808d37 0xa6c099869a8d3f 0x1d042258a230b92) (w 0x20412f86570b56 0x1dd232bc10d0122 0xaec0f2829b0a9e 0x5da0f2c5ab0002))) (q (q (w 0xb543ba8b610876 0x41eb8aef0db6 0xac0fb42bb8476 0x1aec07387c5091e) (w 0xaec32f86190d52 0x7943c8813d08be 0x195c3cc8743018a 0x2440ca84d90002)) (q (w 0x161c0868085012a 0x41d3876683cb 0x6543b8858b0b56 0x7ac18341f783ca) (w 0x5dc2e487630536 0x1da422f813d0b56 0x1dc457082d503ee 0x1a0a0bbc19503ca)))) (q (q (q (w 0x1f2c09687c50062 0xeb4047836f0c56 0x1cf424086bf0d6a 0x112c21b8a0f0982) (w 0x25f416a81770822 0x1da409e845f15c2 0x13641eb80c503ee 0x16ac0008767021a)) (q (w 0x23e0ca81e50ee2 0x292086c3ab07b5 0x2c82052c5e70c1a 0x6144614177875a) (w 0x2004534419585e2 0x26ca047c08f0002 0x198c50041eb81aa 0x10fc0fbc4a712ee))) (q (q (w 0x13c412a42bb87fa 0xcbc55542f18d7a 0xff64128b34874f 0x182a260c23b1669) (w 0x2ccc3f544f190b6 0x5fe0bf82628a9f 0x147205ac0b50b35 0x183c071458b8316)) (q (w 0x179e065823b0316 0x1b54305809b03a5 0x196432e885b0bd2 0x28d4499409b8476) (w 0x26dc359460d879a 0x197c35483db0746 0x28ca1d1c0d30fd6 0x8ec06581430122)))))))))) (q (q (q (q (w 0x162e069858a8c1f 0x179e04881430bcd 0x8ec06988f90db5 0x1a6e065810a8caf) (w 0xc4032860913d5 0x4b41ef80fd06fa 0x18a435482190252 0x23cc332865f0606)) (q (w 0xb7c069818b0b16 0xdf63e687e680cb 0x19429c82ab0d39 0x4a409680fd0402) (w 0x197c36a8629048e 0x34c0c588f30cba 0xbd430e406585be 0x161400d82018592))) (q (q (w 0x112c1d187648037 0xa6c14882f90f1e 0x4ac22982d507fe 0x1d0409b80648747) (w 0x1963a987730f0e 0xa9c09bc64b1669 0x1d243ae801706fa 0x144c11d80650ef6)) (q (w 0x172422587650a1e 0x150409584530746 0x198c5b0834f06de 0xf5c1ff894914d2) (w 0x16142d585cd090a 0x24cc1e940659042 0x92416980070156 0x10343f685830526)))) (q (q (q (w 0x12c41a784370766 0x16ac1448961143e 0x2ae03288210b0a 0x12c416982930b05) (w 0x10dc1d98aa7081a 0x3742d58ae116c2 0x1c49940dd8f1e 0x1e03e824907a6)) (q (w 0x2c1c08e811900d9 0x160c25886230266 0x82c1d083b3000e 0x1bd4491855f0902) (w 0x2a9c3f685430442 0x112c28182d1057e 0x2ac289820301ba 0x2084032848507ae))) (w 0x3c5ab0b0a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(1,25389360799403214108672004),(3,5172640910973955178358064307511383),(11,15637200996),(12,20828717869472982687118714755260691850276870693004),(13,140204712665279),(15,125355601207437),(16,108313439338637),(17,76472970796818191319736488),(18,74659729681894428019957924),(22,572010483352567861),(23,8412530502476195242009),(26,5172603778516096750461322916217001),(27,1139531664151920812),(31,6494006103054195196039),(32,9076798002144061571207),(45,8301958157414907936913),(46,1139534415213011077),(48,708159432147454299405669285905),(49,391848905266298909),(56,1032518465439133596883513319444),(59,12544200348019135275027),(60,3984960646211776618500),(71,1139537711398584407),(77,11474338740137854574621),(78,761165517469425716),(81,15717068780756244143063044),(82,25388475337673277540712452),(83,108202661339683947062591529),(84,139646366048341),(86,1026939476591943827),(87,707149264137109638),(88,572010483352510493),(90,7969952807730374049945),(96,12617996332616565071891),(99,218254736023556),(119,69824827531314),(120,1148557009710866622),(121,69824827506726),(128,119302783664152),(130,96716463925149484414402589),(132,770027116590623453922224947221),(133,10330613552982870114321),(134,1540282755714834454),(136,11806335077677747380245),(137,9335043399330544681120),(143,6287802012427000061084647896956932),(144,66498041337256560517398676),(145,14093884496543492988990),(147,69824827531317),(149,140204713033950),(155,15200572013287940964393),(164,19647332181198187853430801),(165,10330613552982870097937),(175,222105711403052),(180,89462466222551896017911816),(182,767561209891769560786784108550),(185,11363649248705133297709),(187,188022797295635),(189,9335097462319832539309),(191,564557484106178382911016960132),(192,38386863053417298377572372),(198,89464348038143194538647559),(202,1396185707030372393),(204,126456656355462),(206,792375319292019495444523851813),(208,11474338740140002156585),(210,9260837533836078628902),(213,4685909891719199367190),(214,307042075775556673538286297134),(220,125908309942441),(221,954848886466486293),(222,15100879001),(226,216057927548972),(228,9335079424828760301736),(232,96725429056282854917668884),(233,886454532439467931273647169540),(235,29319919527919614859411481),(236,15385147558008279416877),(237,13134550210374361653293),(239,126034501461787381667758092),(240,71335183677961894102442152),(242,76473081297118850762317849),(243,9335097462319832858797),(244,15571017941),(245,1396163716596441095),(247,8744747577974843482260),(250,1265544484197007380),(251,9335065932173967794336),(253,10330559509787811454981),(255,1139536612759666865),(256,1148557009710751933),(257,17114267817),(260,74357498236005667501834374),(265,28715308972093317713289222),(270,2361444477154332344336),(271,1148524019999645856),(273,122113314269277611589181472),(276,4685864854623414034457),(277,135255501217888),(278,15827450544176243048456),(279,12953534641),(284,140203236565199),(286,1387177408666705956),(290,9408979010356273127603),(291,1612349146651205673),(302,572017632392921147),(303,15503990997),(309,12987070831177568526368),(314,1052373858783932616013489971204),(315,4612068857384486019092),(316,869294245831483545),(318,1044952223686361241),(325,170428396429350),(326,108210298332288151586324518),(327,154484739457049),(331,1071984270166999137),(332,1148553159809392795),(346,2535603289261842429467073706270749),(348,106115557081245),(349,1139534415078359193),(350,29319919505389520752607257),(352,9408852893623251181725),(353,1013416031178530973),(355,98966516178965),(358,139102986346669),(364,6896328780477671077391603794493444),(374,210015244501051),(376,567642167764628043597491691458048284762148),(378,140200686117036),(379,9408708773486836179104),(383,7563570437072225681452),(388,14130498728526183006240),(405,1031444175731146949),(412,2398355985747843219478),(414,28412966863725374375903252),(417,184724061036560),(418,2515249074903823188992562502352900),(419,224306412503116),(426,1585320401457225760),(427,14021056788617746849869),(433,130857454641328),(442,16576921702),(443,139101979713693),(445,4685909891720541642774),(446,227055661408321),(452,131407076188294),(457,28412966809682178847457300),(467,626466576952128180762808254596),(471,139101979844796),(474,15385147564608570695757),(476,1035946675980648595),(477,126034501659974902867107860),(479,563003285574426649),(482,139103053717710),(492,124833028351989302738337814),(494,851250155071479861),(496,1139540462392582301),(497,1715907196182986784),(499,999917878961037335),(501,9076770979996205965462),(502,11363464594523139842073),(505,1139528917520195737),(510,250083535267882063511752671273),(515,124830151204862002941583385),(516,126035128804232467466305562),(517,1148557009710751925),(519,9408852908469007302810),(524,11474343244840013709350),(534,76473782507623172875428021),(535,3468379745756368805908),(551,257522056684620191652565516308),(555,1824027674583752780),(556,1139548157161939118),(561,7708157486397782161131526119137362),(565,7748194943148349920961368431214636),(577,1144037465621381325),(580,31435871794169838479777833),(588,626473225601125891704227274776),(589,38387195256953956435664937),(593,1013431976714281105),(598,216060880781411),(604,1391668913867497513),(605,38388006895683750760792096),(606,13134568225872583925796),(607,126035128835760413234176053),(608,1387164214594281513),(610,107598235323386772274356229),(611,105015844151468),(612,139103322153144),(613,9335083944371574735029),(614,70427898945374174525563028),(615,139102516584605),(621,15503728809),(622,1819489987679600669),(625,38387896242242555199627289),(626,13208337187768711651407),(627,59485184133954048623229245442920431620),(630,74357719601440902302195838),(631,864776896871931929),(632,15385039450176544382996),(635,1071984270166769830),(636,169880385495090),(637,1139536614571540648),(641,139102986289309),(654,1860038328989302806),(661,1265563178176593945),(662,139103590580412),(667,1612345298226110505),(674,129757876101284),(675,170428664815641),(676,257511174986999933356833144849),(677,8818584118607547416748),(679,30528586957994377926295593),(681,10330568516987066195975),(684,1013430876397346969),(689,93997672215712058747043860),(693,31435871731117794965897241),(695,7084410015749225414812),(716,1108011416911544489),(720,83023128215684),(722,140203236565190),(723,10330469431197724491796),(724,139103590580408),(732,96718677746132252401057824),(736,1013428677844263072),(737,14020088505352482988085),(741,115465033918153988346748953),(743,11363464594523139973161),(746,238050911698966),(748,13134545706772720951337),(753,140203706269886),(754,127557778972856),(755,31133418915269308292767769),(756,3481897),(757,216055242866692),(758,218254266122244),(759,257522057164172478927826354196),(760,4575283464424686755886),(761,222652312633348),(762,188022595969049),(763,1837521980522930254),(764,257506036793989633953746812936),(765,4612100396326377136148),(766,562996686222671901),(767,2287567419519688425480),(768,46733606690841),(769,33249260523574189116170278),(771,85772108210197),(773,11363649242107862130708),(774,8744783632614144254162),(775,3579060196456140087321),(778,9335165015762272690344),(779,9408979023550479794357),(780,3514649),(781,3547417),(783,3416349),(784,3514653),(788,3514655),(789,3547423),(790,1261055726567235604),(792,30829305680793252013326340),(793,10957937993567776972841),(795,702645111263600673),(796,3547433),(797,216060075294796),(798,1148557009710989532),(799,217707194990636),(800,222105241501740),(801,224854020571180),(802,222657145061452),(803,167679415926828),(804,121332028120386467543837097988),(806,169878909001766),(807,4612122914324849532953),(810,3547445),(811,423386198426787893),(813,3449143),(816,1612420065151197225),(817,139102919524565),(820,4686036001307006148633),(823,3547457),(824,1720444885033214017),(825,3689691126247949647876),(826,15503630489),(827,1783494178157273166),(828,3318085),(830,74357129233564152391467154),(831,31132238211055851418157078),(832,3252551),(833,3763487110841554223108),(834,140204712902876),(835,1878068121400131634),(836,217709342736460),(837,1896082519909613618),(838,1945622115810689074),(839,3252585),(840,14647975849153043628057),(843,3210102802481169088534),(844,1531274456545517588),(845,10330613578272711319569),(847,123160269340877),(848,29319919527919614859411478),(850,3449175),(852,3514711),(856,139103052759068),(861,3514721),(864,1134992872366907445),(867,9298230997419579277484),(869,3481957),(873,3449191),(874,3481959),(878,1148541614467260561),(880,4021840609816753848364),(884,4095636594410358423596),(885,127008694010009),(886,4685909891720541642777),(887,14131746243216962732054),(891,1013431976714764495),(892,1148541614803321039),(894,170432825565209),(896,15385147558010427047996),(898,1932114065640620064),(901,76472970675218802156044448),(933,170430141087763),(958,27808430166941764950343700),(967,864795044384989340),(987,1720444885033271358),(988,210015244755038),(989,1540282755446382614),(990,4021840617514677665836),(991,115465033918152339079282710),(992,3416421),(995,1387155418501259289),(996,9408812373322977894598),(997,3383639),(998,3383607),(999,154485544763414),(1000,2287634973514098982932),(1001,3136225744846726570006),(1002,210015244755041),(1003,3416445),(1004,37783433305411992103944221),(1005,140203706269907),(1007,15385147574503235821645),(1009,120960709206164),(1010,1544804497485185046),(1012,9335115471769868869780),(1013,170430141284405),(1014,140204713017564),(1015,12544348973408069525524),(1016,3383679),(1017,38388006895682650913644604),(1018,8523538517),(1019,101709120864280),(1021,1067469668241670228),(1022,139104798736604),(1023,14563876948),(1024,14563311640),(1025,14563876960),(1026,14563409944),(1027,140204712886460),(1029,139104999022653),(1031,14497022078),(1032,4095636601008770613294),(1035,8043753310768959438996),(1036,3121461),(1038,2548021),(1039,3416405),(1040,140204712829133),(1041,29319919527907518889558048),(1043,11400380605617169367072),(1044,68916889244808478203216004),(1046,140204713017532),(1047,17114661080),(1049,2629943),(1052,869298094323605664),(1054,1387155418031357977),(1055,117108257234996),(1056,139103590645948),(1057,3320765255823988736044),(1058,14497276088),(1059,14497022038),(1060,117110136283270),(1062,1013430876867567764),(1063,38387195238940657773453353),(1064,27808430103891370167156756),(1066,139105066664108),(1067,9335025395928627650708),(1068,105015844151461),(1069,3416373),(1070,139102986543292),(1071,139101979771037),(1072,1265544484197122068),(1073,4612068869480053645341),(1074,25692699239112873404039188),(1075,14563876950),(1077,3514709),(1078,17114661048),(1079,135255500955817),(1081,8560158546095726952584),(1083,139102985756733),(1084,3383655),(1085,1720444883154198590),(1086,139103053660317),(1087,15384967400829514850329),(1090,140203236507745),(1092,26296534932603932594405401),(1094,37783433305389451108917273),(1095,9076811514592278274246),(1096,37783433282875301464260644),(1097,38388006873149807557754918),(1098,954864831465685016),(1099,1396185707835703334),(1100,4685765761686709780512),(1101,4686035995257544867872),(1102,38386973733877892142907421),(1103,1585320401323089985),(1104,69827377684565),(1105,1724930340168548422),(1107,1441221704109391904),(1108,1261030437799796743),(1109,1148557009711120606),(1110,3137847),(1111,4686022485557972975654),(1112,1108013065977659545),(1113,31133160660864922755940356),(1114,2140029502323630850052),(1115,139100905971886),(1116,1720444885033271361),(1117,169328817643556),(1120,9335097462319832735908),(1121,170428463489062),(1124,38387896215219308503482400),(1125,14020088513049064480837),(1126,2810167),(1127,14130777969297078075414),(1128,1396185707835727910),(1129,1531278304836354068),(1130,9335160511064878760114),(1132,1531305793096949828),(1134,139104127500494),(1135,1711437685778513980),(1136,1589840493758890006),(1138,1531274456545656883),(1139,1148553159809417388),(1140,19647332235247982129479712),(1141,19647332235247982129446932),(1143,130857454665901),(1144,27808503967428858670661652),(1145,170430141308966),(1146,14430150840),(1147,170428664692761),(1149,9298230997419579539660),(1150,140203236565158),(1152,15503909077),(1153,138548934615101),(1154,3547447),(1156,972894631594008597),(1158,1711498158918287452),(1159,1148557009710989502),(1160,139652338819167),(1161,106115557138606),(1162,105565935485101),(1163,1139538264443338916),(1167,1391682108208332838),(1168,572003885477265433),(1169,1148557009711120574),(1171,170428463366169),(1174,1540278906014556182),(1175,153933775577096),(1176,10330415389651463372805),(1177,130307430326404),(1178,4611978786491584528416),(1179,1711436584052031539),(1182,170428664815654),(1183,9076811516241478590614),(1184,11806208974137992675345),(1185,1400667318371532822),(1186,1108013066178961561),(1187,16510656696),(1188,135255501217945),(1189,15571099863),(1190,9261373529272213880982),(1191,886471457437845056170932953120),(1193,15101255864),(1194,10330320812410021150725),(1195,1148524020201070752),(1196,4686035998006323879974),(1197,2878034374362090676251),(1198,135255031455928),(1199,17114652856),(1200,1892536),(1201,127008962560166),(1202,79167588868105),(1203,869295895300382880),(1204,38387490413869084560539692),(1205,15503917240),(1206,9334921797192333394068),(1207,2576138397908276708165766120521750),(1208,4021840609817492029444),(1209,1013431976446255264),(1210,139105000005820),(1211,1013430876934627488),(1212,1148553160883462334),(1214,140204511650014),(1215,13208364209916567396390),(1216,1148553160883183793),(1217,9335065929974743187604),(1218,139101174472878),(1219,12544348966810663952413),(1220,2941239),(1221,1823973793681547270),(1222,1585320401255964704),(1224,6287802010311379885769544899379204),(1225,1148538315999994054),(1226,4685909893919564873760),(1227,170430141284371),(1228,170428463259667),(1229,12987079838376621940768),(1230,1148557008100319422),(1231,1148540514956067020),(1232,103374594950228149008539670),(1233,3394583749617892139028),(1235,13208337187768711561257),(1236,13208337187768912887849),(1238,83572547723273),(1239,1720545490481061935),(1240,14020088513050138124341),(1242,12987070831176964505632),(1244,869298093987987519),(1245,1711436584052072507),(1246,1720444884831576111),(1247,1139534415213011140),(1248,405368501919383568),(1249,140204578554060),(1251,114859759342597481028755488),(1252,841829755485587614731245502468),(1253,14429888665),(1254,1148545463832150192),(1255,13134568226422474448964),(1258,115465402853036562720612384),(1259,11806488233050628382752),(1261,10920940888539839766533),(1262,1391629878721429524),(1263,9335065929974743072916),(1265,170427658059801),(1266,1148557009711014095),(1267,140204712566957),(1268,139105000005852),(1269,1819489987478298665),(1270,38387896201692564689485856),(1271,15827729787694776238094),(1272,139103590645979),(1274,1544804499364626494),(1276,170982581968993),(1277,572025878662660121),(1278,140203236270257),(1280,123709689569486),(1281,1540298698834763798),(1283,703177750449056501326776868884),(1284,609136020532996765652402487430),(1285,15369699512),(1286,1819489987679658030),(1287,1585320401323089945),(1289,1044961022799421613),(1290,436899747228983316),(1291,1585320400987488321),(1293,129757876101316),(1294,9076770979996407218326),(1295,17114636472),(1296,1148557007496118429),(1298,130857387728993),(1299,15504023736),(1300,139103590645944),(1301,115464222261428487545389103),(1302,1139540463198052540),(1303,1540278906820018201),(1304,169328817643540),(1306,990910679573217413),(1307,4686035998004109066262),(1309,1261037034869596185),(1310,10330613566177009647636),(1311,11843246591219194896409),(1312,12655038445049581412374),(1313,1535760461839351828),(1315,11363577191111095369757),(1318,1139548159443738781),(1321,2924853),(1322,122060220833942),(1323,4685909895569302102041),(1325,869298094323679380),(1326,1400686560898859058),(1327,170432825843750),(1328,562985691106295840),(1330,1878068121400131637),(1332,1892568),(1333,15504023768),(1334,16510656728),(1335,122060220833927),(1336,423374102456385561),(1337,15571026135),(1338,1013430876934611104),(1339,17114652898),(1341,139104127328388),(1342,14093884498192760496193),(1343,9335025395928627650713),(1344,139102986592444),(1345,8818611126460476784800),(1346,139101979516989),(1347,1130525566757953671),(1348,1441221704109490201),(1349,1873511190358032392),(1350,9408852908468806017232),(1351,1071986467646464175),(1352,140201759989950),(1353,14497022121),(1354,1396185707835727894),(1355,9076798003793396162695),(1356,140204712960188),(1357,990910129816969369),(1358,135255501054133),(1359,1008875041846894657),(1360,11806353092076257116189),(1362,9076798003793396162710),(1363,140204712960220),(1364,135254225887385),(1365,9335065929974743187652),(1368,463918595878305799),(1369,38386900045993434027507756),(1370,15369437310),(1372,9408911461862038323398),(1373,1148545463832068262),(1374,135255501316309),(1378,1783478785128718412),(1379,15385147560759206117436),(1380,1860038328989499417),(1384,1004350551364214837),(1385,15503728821),(1386,140202833543321),(1389,140204712763580),(1390,16510288041),(1392,140204712976574),(1393,572010484829167681),(1395,15101280465),(1396,77078319204407881946759340),(1399,1396163717401845785),(1400,9335065928323797557396),(1401,1008928926910300366),(1402,1945624866401779772),(1403,14430150825),(1404,135254427312281),(1405,4612122914324513988628),(1407,119311306506264),(1408,1139534415213011092),(1410,140203303379125),(1412,1148557009711014109),(1413,3763541157889266212870),(1414,1396172513494868009),(1415,1396172513494769689),(1416,140204511707326),(1417,4685936921012739637289),(1418,8302025743848535761041),(1419,1148555359906750654),(1420,1860038328989302809),(1423,71335183677961894102401192),(1425,6896247072506069346547120675676181),(1426,4685909891719535009814),(1428,1842007985816510510),(1429,31131795439656287464644612),(1430,11806353092076257017881),(1431,572025878662881333),(1432,4686035996358532931609),(1434,11363649245956354228265),(1435,1400675013476393001),(1436,170428463538214),(1437,14942047361034562379782),(1438,17531121683047830522052612),(1439,1711436585125765173),(1441,1071986468787191953),(1442,1787976882365546500),(1443,10330568516986596392967),(1445,14020088513049668362285),(1446,1013431426824650909),(1447,123709890871453),(1449,1720444884832075841),(1450,93091014645392451370721300),(1451,841829452995864751357164568580),(1453,11806208975238309740589),(1454,9408915961612703727773),(1457,309518561276394047220952432686),(1458,1261055728781828116),(1459,27808503967456346931142676),(1460,436899747228958785),(1461,15503655081),(1463,391859901187923993),(1465,1873550777474801729),(1466,140203236073625),(1467,135255299653801),(1468,14497095849),(1469,7121271971552024567961),(1470,15503655038),(1471,761165517469425729),(1472,12349063268),(1477,131406270963916),(1483,1855500640340590612)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754804,get4 s2754804 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754804 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ac00383c50b91 0x14940f1855c800f 0x216c59a878680cb 0x8ec3a98b0d0cb2) (w 0x5c1be813680fb 0x8ec03e877b0eba 0x8142af85090a26 0x112c55382d505f2)) (q (w 0xa6c148806505a6 0x4ac1c1858501e2 0x29c200bc0070a82 0x1caa03ac24300ea) (w 0x2dda03ec7410c1e 0x71c48a40ab8506 0x47630685c481bb 0x18e432a89db0c15))) (q (q (w 0x5bc03c84bd0d9a 0x1e60c5823b09fe 0x18fc10e80490bd9 0x7ac0ca81d505d6) (w 0x1e446181af0e96 0x18cc58984ff0136 0x1260b7823b0316 0x2440a189dd0c15)) (q (w 0x1e44058b348267 0x7d407441378476 0x8162258a4c83eb 0x147c51483c909a1) (w 0x88628e8b968417 0x15c42ba858f0239 0x2444308a3c823b 0xcaa124c23b054e)))) (q (q (q (w 0x286c29e83c913e2 0xa4e534851f144a 0x1a5c13885690831 0xf2c002817e857f) (w 0x81c45b8037032e 0x1614554872a806f 0xffc14080b482ff 0x2d40bf8738816b)) (q (w 0xb462c2840a82ff 0x42409480fd13d5 0x11c51e86291316 0x23dc2ff86110cbe) (w 0x62c22f82df06fa 0x133c27787530e82 0x5fc16880cb0ee6 0x9641e484d68213))) (q (q (w 0x147c2878975105e 0x20a2094c5ab154e 0xcfc1a78005086e 0x28f427b8081070e) (w 0x16042bf8611006e 0x29a4570853b06fa 0x1e24442850914ee 0x1dcc4f3882107ae)) (q (w 0x287a01bc2d10196 0x42401b41298252 0xafa01bc12902fe 0x1852084c56b0ada) (w 0xb1413d85970996 0x155400c81648253 0x7c2e384590a4a 0xc5c52d82650afa))))) (q (q (q (q (w 0x8c54e822f0796 0x133c38586150392 0xb1413d8129016a 0x251c2b9820a8033) (w 0x9ec09480190a1e 0xc4c0fb40198ee6 0x294c12a401f887e 0x8ec27c824e8047)) (q (w 0x72623a897c82ff 0x7de23781310679 0x99633188dd0fd1 0x198c1a788210f19) (w 0x10fc51a83a6857f 0x62c065810885a3 0x1ee03d80ba8213 0x1724291857b05a1))) (q (q (w 0x10fc00f82d3945a 0x24cc2bd8aaa803f 0x96c05c8a2d0b92 0x1d4c03c87648173) (w 0x1d2410c806285d7 0xbac3ae876d0e3e 0x54c07687e90a2a 0x10fc14482bb02ba)) (q (w 0xfec53482fb0992 0x741c6806e80c7 0x24cc010849f02c6 0x277c1ca89770aae) (w 0x57621f82650fd2 0x57205cc43f0171 0x15c455e415d859a 0x99621f850f13d2)))) (q (q (q (w 0xbe616f852b16c9 0xc4e36b8655026d 0x268219ec23b0a9d 0x13dc3e687cb0666) (w 0x17fc07381830c22 0xb7c19e43878196 0x4de25c8136867b 0xc2a1d1c4230921)) (q (w 0xe9e16e830b8422 0x34c3f286ef0f7d 0x1ad444f43c985e6 0xb9418543d386fa) (w 0xb241628b1e85cb 0x147c4f488410af2 0xc2e016878c8593 0x18b2205c2270399))) (q (q (w 0xb54078440d8286 0x108e02589548833 0xc3222cc04b1261 0x732155c2ab042a) (w 0x4c05241ed83da 0x12460678b448903 0xf7c1b884150689 0xd16247848d06aa)) (q (w 0xd1456283910745 0x17b42f5860500a2 0xa028c00d0106 0x340158051075a) (w 0x39c07183db07be 0x101c47087e50c22 0x146065845d05c2 0x1dcc1a2c3e10e81)))))) (q (q (q (q (q (w 0xe8e0658a9486e3 0xf7a1e4c46f0791 0x302064c0c9066e 0x5043a040c1875a) (w 0xbac3c343e18e56 0xb8409b42eb8f12 0x1e1c3a987650f1a 0x2be43b944158f12)) (q (w 0x14541b8448f8b0a 0x1d4c3c682eb0092 0xffc24787890f0e 0x106409b40498eca) (w 0x1e1c3a98765057e 0x17342d585850f12 0x11740d242bf87fe 0x10540c5823b05c2))) (q (q (w 0x1e143a987650f1a 0x12602482bf0f12 0x1cac28a85e70689 0x1e243c2877305d6) (w 0x6963b280490ea6 0x1f435a8ac90931 0x1044225845f091a 0x4fc078880705aa)) (q (w 0x16142d58007002e 0x694024878505f6 0x10542ce84e2800f 0x1e243c2872b0f1a) (w 0x1d9402481a5000e 0x5e323821a800f 0x132400f80630ee5 0x1e003878707f6)))) (q (q (q (w 0x2c9200fc0b50e49 0x173401b40498196 0x138c5208a02806f 0x1e34031c45d0196) (w 0x2d43958019006e 0x1f63c480070f0a 0x2e408e815d1579 0xfec26480b50252)) (q (w 0x1f421f8007099e 0xb9426e8306800f 0x5dc2488a4080fb 0xc1c2f9829f0c7e) (w 0x117417282ab00fa 0x534028407d828e 0x1f200fc24b003e 0x1844073802b0846))) (q (q (w 0x101c06580490cca 0x1d04395814705c2 0x133c00085b7003e 0x14242c38949011e) (w 0x1e3200fc785000e 0x23c00f8785006e 0x1c2c385091292 0x14244a4808e803f)) (q (w 0x1c00f85870032 0x6412f80068033 0x71414e824e800f 0x64c318862f02ea) (w 0x265c13780d502e6 0x8ec48286551186 0x7e284882e8033 0x1282015c3f5105d))))) (q (q (q (q (w 0x264071403782b2 0x1460c28b3c8093 0x1a2433b841b0149 0xadc117407d8bda) (w 0x27c52189868173 0x1554539878281e3 0x5762d684330b8a 0x127a0bbc0010f05)) (q (w 0x576000843302ba 0x1e020c9c81d0f8d 0x1c5a0aec15d0cc6 0x7da0d2c13b0272) (w 0x163445541c5818a 0x86e239815c83ef 0xf1a117c5711299 0x186c04b80e9001e))) (q (q (w 0xa7e35b881f0d7e 0xaae073800d01c5 0xade4e389bb0c7d 0x161c257850709e5) (w 0x169402188fc857f 0xbae15885ce8087 0x208a1a2c0b71099 0x4d609a845f084a)) (q (w 0x19421b8c51310e5 0x9d611d864b04ea 0xd12203c479127d 0xaa419c43458882) (w 0x25c2f944158476 0xfbc1e64419810e 0x123e23980408867 0x16c42d980351571)))) (q (q (q (w 0x25f429d850b0af2 0x12461cf8b14806b 0x2cd2085c0c30215 0x126642d87d7126e) (w 0x3c20a7c14f1281 0x13341e840f18566 0x12e60c589e287a3 0xd3a265c2a911d1)) (q (w 0x10c41a744398872 0x17ba266c43d0863 0x10f453a44dd8956 0x244159825489c7) (w 0x13760b784dc89df 0x19ca279c3f91289 0xf1c03b804706ba 0x38c21180e9022e))) (q (q (w 0x24c30c862110d6 0xdd427682be81d3 0x24447542bf895e 0x174a1aec23b0282) (w 0x1fc403e88b906fe 0x199400980890066 0x132c47583390856 0x8ec44c889b060e)) (q (w 0xabc170835d0b3e 0x1d2c1d68a5c8067 0x143c0f440898486 0x2b2435a8a0e86bb) (w 0xeb61fc828886eb 0xa3205dc0050175 0x6c2146c9050da6 0x25c2fc41b18432))))))) (q (q (q (q (q (q (w 0x55c253417182e2 0x129c2398ae689db 0x4ec45344f98942 0x1476287882e8a17) (w 0xfd4292c58914d9 0x170427184308a57 0xa5a218c3ef09f2 0x14214bc58512f2)) (q (w 0xbdc5bd44f98482 0xa3438742f782a2 0x1eda146c5d30e26 0x1174065854f919e) (w 0x8944c281fe8aab 0x89618487b683ff 0xc264c98a970681 0x10e2d28043067d))) (q (q (w 0xe141c087db0f91 0xe161a484828703 0x7de2a0847f03ed 0xcba241c2351685) (w 0x168452a4385870a 0x10f41a7456994de 0x2600480ba887b 0xfc451a85690fc5)) (q (w 0xa5426340bb8762 0x1d7c1438736852b 0xa440f184c68ad3 0x51e0a387d883c7) (w 0xe943dd82690d15 0x1a9422e859f1002 0x28a134c4ab0e1e 0x1cc1268325021e)))) (q (q (q (w 0xf0c34583c10b7e 0x9ac3dd841f066e 0x207c40084e9074a 0x1b4c352870d0fae) (w 0x12ac38886bb0e1e 0xe9420f846280e7 0x167c13480731002 0x1c343eb881f08ba)) (q (w 0x28e1db88d480e7 0x1e2c3c186710f19 0x1cb4000872e821f 0x1d540008756849b) (w 0x17f404f827684d3 0x108c2a985ec84ef 0xafe28382be8523 0x16f2203c58d080d))) (q (q (w 0xc16156830503aa 0xe94065894304e5 0x118e2c484f28847 0x254a15fc4d9057d) (w 0x11d40ae44c784f6 0xdc6141837082bb 0xe02247c3b7091d 0xacc13b438188fe)) (q (w 0x74e11d81d284ef 0x152223fc4ff09b9 0x8640a444dd8432 0x88606582208293) (w 0xdd209ac2af0269 0x12c0b8437588be 0x1cdc04c876e82e3 0x7262d881c889e7))))) (q (q (q (q (w 0x1e4a2a4c5131539 0x75a2a9c79d0002 0xacc1f641d7829a 0x3c00685ee8567) (w 0x18cc45d81af04ea 0x5bc255823b0316 0x19dc15a8740801b 0x17cc2f682790c82)) (q (w 0x13a408783370ee6 0x1b5438984c50482 0x14cc29a87c10d0e 0x25bc32c865d120a) (w 0xbcc069846f14be 0xe943c5859f0112 0x15dc27e84ab0002 0x166c3c3818b0f02))) (q (q (w 0x2d44e58597108e 0x10045498a0b0ea6 0x1e241408ad50f1a 0x100414085970b0e) (w 0x11e402040898eca 0x181c47840418b1a 0x43e39581070852 0xf6c21384170425)) (q (w 0xf0c0f58271145e 0x184440f87cd0f96 0x8ec06583a50c26 0x19dc4e441eb8132) (w 0x194c340878710d6 0x1e2441e833b12c6 0x62c0cf833306f2 0x9c451783db0306)))) (q (q (q (w 0x8ec1d287cd0f96 0x7ac072804b168e 0x26406580010f16 0x67c2b1874a8427) (w 0x1a5441e860b16ae 0x39402582130c96 0x8ec04c81eb168e 0x43c580cb074a)) (q (w 0xb7c569877283d7 0x9c40c5878904de 0x84e0f587650196 0x1e1400083bf0f15) (w 0x1d94097821e84f3 0xb043a080f1021e 0x87e000878b074a 0x87c15ac0ef0f19))) (q (q (w 0x9e416f87730506 0x37c13782130ea6 0x181c0e242138196 0x37c1d282c30e82) (w 0x9fc27e886d0f1a 0x137c4fa8a2e838b 0x25843c4427989c2 0xb8413982790583)) (q (w 0x21b43c681c50ee6 0xe9404e827f09fa 0x8ec3b285670196 0x25c545409d8426) (w 0x2c2c34187df0096 0x1f7c1828842838b 0x1aac351866f0fae 0x62c0c481c5145e)))))) (q (q (q (q (q (w 0x9cc2368467030a 0x32c1d282e11662 0x12c04b80e4830b 0x99c182805081cb) (w 0x71612182410ace 0xe94079818b0581 0x1d4c0f5876504f6 0x43c3a040f38ee6)) (q (w 0x84e4ab812f02b2 0x1aa434885f50d11 0x196432f83b50c32 0x1dcc47b813b04cf) (w 0x4243b283350426 0x1e1c27f81eb0316 0x37c4af8789143e 0x3142c2895d0f02))) (q (q (w 0x178a109c78b0ea6 0x15042af84d510b2 0xc8c1a785910f0e 0xf041a884a50642) (w 0x17d433b868908a6 0xe7c0ab86910f76 0x26b440f86190d52 0x17fc32c865f066a)) (q (w 0x1e240c58b0f0846 0x15e42d985b114ee 0x37c000878b074a 0x2d742ee42798196) (w 0x1a2422983510946 0x1aa434887bb0bea 0x197c19a89ad0c32 0x62c58784230bfe)))) (q (q (q (w 0xb0606580df0b0a 0x26b414a808100b5 0xe1c477842f069e 0x125423d855f0bbe) (w 0x25f4284853b08a6 0xb043c481c9003e 0x1dcc16f813b04f2 0x7ac3b2821304f6)) (q (w 0x1e342c280010ea6 0x4c4087405b81be 0x37c000878b018a 0x280202dc05b0e82) (w 0x11dc37b40c592ee 0x72617389ec821f 0xb8413781c504e5 0x9e61408596838b))) (q (q (w 0x194a14ac6010f2d 0xdc06e422d845a 0x1fc1068103039a 0x103c2ee85e10532) (w 0xd3c55283b70b62 0x11e424f83810b12 0xfd424f839907ea 0xd84252403788f2)) (q (w 0x8e4021407f8942 0x11ec23a843c8087 0x2540e94103894e 0x17a432c885b0c16) (w 0x9c411cc65d0daa 0xb0622788648533 0x676482866f0339 0x1ed2161c18b0c05))))) (q (q (q (q (w 0xcfc104433b8792 0xcfe19282748413 0x285a14bc53b052d 0x37c20143798d6a) (w 0xede20883d28703 0x19044f582e31659 0x7c41b5852e85c7 0xdae0a689b483e3)) (q (w 0xce21dfc45d1661 0x9ba120c2a10482 0xfb63e687cb125a 0x2322118c2310815) (w 0xb9e173813f08ca 0x144c417440b8b3e 0x8541f18b4a881f 0xb8455043e3855a))) (q (q (w 0xb9e20f82e6885f 0xb9a21ec4531109 0x109c5b142e78b3e 0xc720e1c1c31376) (w 0x12ea05cc3190172 0x25ca18cc7a11222 0x15c0ef444f88f6 0x14640ed816b042e)) (q (w 0x209c12840578f82 0x5ae04f823b054e 0x284a0edc3591195 0x44a0efc4af0a0a) (w 0x44e162896d0796 0x4c06680d10149 0x8ec26588eb0672 0x76c42140a585be)))) (q (q (q (w 0x174c09183c703fa 0x19543f8886b0e0e 0x3362cf864b0ca6 0x34632a819d1175) (w 0x1d4a091c24309f1 0x161411989810cc2 0x256c20488b2833b 0x12ac27289a700ae)) (q (w 0x1c643a984fd03e6 0x152458289130916 0xb1c097815b0116 0xbdc18e83170e82) (w 0x287c3c38323033a 0x1c443ea878d0b0a 0x1f2c35486d50d6a 0xa1406983db0d4e))) (q (q (w 0xf0c22f83c1002a 0x43c5841f103e 0x200c43387ff074a 0x260429882c28117) (w 0x257c17b8789041e 0xad414289470f0e 0x1e2c3a980f10e82 0x1ffc43383a50002)) (q (w 0xb1c50a40f18476 0x8cc3fa878d05ee 0x107c142876501e2 0x1ffc40180010f16) (w 0x15c03040f190ce 0x1a8c315808b076a 0x117c06983db0d56 0x56c0a887190e82)))))))) (q (q (q (q (q (q (q (w 0x43c583a51006 0x15243a988670ffe 0x14243c484ab09fa 0x251c3c380f1153a) (w 0x1cc3db4057850a 0x255c16a878d08ba 0x14243c480570172 0x251c3c380f1153a)) (q (w 0x1e2c401828501be 0x15e3ff88670002 0x1e2c02b85850151 0x15e3ff88670002) (w 0x544461809b0e81 0xa6c18b831f05aa 0x62c589820f001a 0x228442340618ea6))) (q (q (w 0x2d409487810f16 0x25ac3c480610eca 0x143c3c3851309fa 0xa1440782850b36) (w 0xbc3a9405780ae 0x16242a4894700c3 0x9ec3c2840307ae 0x83448940738e56)) (q (w 0x144c0dc88390d8e 0x1e0c00080f30466 0xbec3c08073098e 0x1e3439580b912ce) (w 0x482045c27b12ae 0x10442128741016e 0x167c51b88c901f2 0x1e14488878b027a)))) (q (q (q (w 0x22c1fd83f10226 0x30c4ab878d05aa 0x22e395827b0172 0x3840b3808104c1) (w 0x1c644d68139035e 0x1e04271852f0906 0x1aa43c285310f76 0x27ec4b785e90c32)) (q (w 0x1e2c255865d0cbe 0x4a43c38b0f0316 0x144c287846f0ea6 0x166c423857709fa) (w 0x1e34061808b0b2e 0x255c4b0872b0f12 0x9ec4b380b905aa 0x11fa045c0570eca))) (q (q (w 0x2d611d860b067e 0xf0a05bc04d0439 0x26457d40b9883e 0x248c541882c81e3) (w 0x1bf200dc01b0402 0xa6207cc64b0f9a 0x161400d41138316 0x65414580b68037)) (q (w 0x8e400681af03aa 0x13fc03c8b130c66 0x2de0c5823b02de 0x2c32090c28f0215) (w 0x2e2094c23b0472 0xac44c840b98ada 0x184442d87cd0f8e 0xba41d483250c26))))) (q (q (q (q (w 0x1df4428804905de 0x8ec09e80c31346 0x1e220a8c41f0132 0x21ea0adc7530cd2) (w 0xa8c32580cd0fe2 0x3c420f883d0562 0x15543c140cd8132 0x3343c081e901e3)) (q (w 0x1e040f48782819b 0x5bc17980cc832b 0x15440f0419d8a12 0x266459f816c8373) (w 0x151448287d70a2a 0x174c0b387130e1a 0x6e418d82d5019a 0x12bc298853f0572))) (q (q (w 0x6240ce8787144a 0x1d040ad850913f6 0x8ec125859f111a 0xafa066c7530116) (w 0x2a444e1415b8a76 0xd8c29082f51622 0x16144c0855b0abe 0x10340ca416d8a1e)) (q (w 0xacc329861901d2 0x1d040488143084a 0x62611d829b0572 0xc6c11a81210e31) (w 0x492090c7530476 0x20402c839d0872 0x38c3c089ad0e82 0x18643e985ff0566)))) (q (q (q (w 0x4f4061856110b6 0x2c3429086590cbe 0x48416a830f05ea 0x5b42a185410312) (w 0x143c0ad87890316 0x1d4c11d8787143e 0x26e409441218f1a 0x14ec2a187890572)) (q (w 0x17c229812c824b 0x4f4061806d110a 0xbd409480590f12 0x1e2202cc23505aa) (w 0xa6c53b8b3504ea 0x164588831b0af2 0x49411d80450096 0x4f44974045846a))) (q (q (w 0xb544934045808a 0x21404a80510636 0x182c175823d0536 0x189c42d865b166a) (w 0x1c6411a80450c4a 0x5bc3c6823b0216 0xe0c57981ee808b 0x2734442855b03d2)) (q (w 0x142429d89fd15d2 0x1e0404080a70f12 0x20f430582eb047a 0x184c308885b10f2) (w 0x16dc11d8485008a 0x1160b784b30f1a 0x1143a080c30265 0x8ec3a980cd0242)))))) (q (q (q (q (q (w 0x3c2022c08b00ae 0x16543c682d50b12 0x8cc2898203063a 0x1d02022c0450506) (w 0xa6c16587830c1e 0x8cc56e831f0b12 0x2e2c2b040518506 0x147c21b84490ab6)) (q (w 0x1c28782c903fe 0x1663a981eb0f02 0x1d04329814301d1 0x104414d82cb0f8e) (w 0x1d4c25982c90a5a 0x1643c181e90f02 0x1e1c07c860a80bf 0x1e0404c805f00db))) (q (q (w 0x6c3c6823b03d2 0x14402c87830ea6 0x33604580450f16 0x143c3c480b70f0d) (w 0x1d4c06680e98a12 0x1e2c00d878d00a2 0x6e04582fb008a 0x1160c5823913c5)) (q (w 0x1d4c028c7870476 0x29a4289850f0f12 0x22c3c0878303d2 0x15c00d872a819b) (w 0x32c141821e8037 0x1e341fa878300b6 0x2d45bc875281e3 0x7c53687890f0e)))) (q (q (q (w 0x1e3404c858501e2 0x8ec39587810f0a 0x1d4c065811281e3 0x103c06687890f0e) (w 0xfec534858514da 0x8ec39587850f1a 0x22c00d80f1077a 0x4e407040f180ae)) (q (w 0x1e0409387828217 0x42a090c3fb07ea 0xf3c38c89ad0102 0xacc3a084410922) (w 0x196432f885b0c32 0x1e243c5818b04e2 0x2af453480590aea 0x8ec06580f30f02))) (q (q (w 0x4845bc875301d2 0x6c39580f10f0a 0x3ce17d808b00ae 0x1e0c04c852b00d9) (w 0x2de43a980f3019a 0x22c395823b0242 0x6c3c280f100ae 0x1d4c0b784ee8037)) (q (w 0xc5c01d819880db 0x59c14d8371036e 0x136c11d825304a2 0x24428982330506) (w 0x194c30c8a3a8077 0x100a01dc12f0076 0x16542b88589040a 0x2df43c4408b8b36))))) (q (q (q (q (w 0x2ac3c381511242 0x166c3c084030b12 0x144c045878b0f0a 0xbcc2a740ab8506) (w 0x1e0c488878d0196 0x1e2c05581e90406 0x1d040ac87850116 0x4bc14185130076)) (q (w 0x1d040aa89ac8077 0x216c30c82b301ce 0x62c13886590cbe 0x1e24097823b0196) (w 0x1d4c47a89610f06 0x9dc3c0408b8076 0x2e430540ab8116 0x184c3c3885b103e))) (q (q (w 0x1c642c4814b128e 0x5640aa87850806 0x1e0404c80ab0e82 0x22e01d87530116) (w 0x1d4c17d80e9101d 0x166c02b801b0076 0x22e02b801b0116 0x143c3c480450f0d)) (q (w 0x6c01d87530a12 0x1e12022c23b00ae 0x7c14b89cd093a 0x2e64fc86fc8157) (w 0x5643a080f900d9 0x2ac3c680b90f0a 0x1d4c3c380510f12 0x30c11640518076)))) (q (q (q (w 0x1d044d680910566 0x8ec097815902c2 0x2444ee82b280db 0x652048c0c30476) (w 0x1e22055c0490d36 0x1bf43c6815b0972 0x1c6405586110f9a 0x30c048874102aa)) (q (w 0x1b43c2823b025e 0xc54188804500a2 0x6c01d87530116 0x13c43c3405180ae) (w 0x17c04c80490c26 0x252c0f487850f02 0x1643c1823b0ea6 0xec09780c3008a))) (q (q (w 0x1443c580570036 0x1164b486e88077 0xee02b803b0e55 0x273a024c18b0441) (w 0xd0c4e0851706a6 0x20c148848b0d26 0x1d040b2842500d2 0x1463c2845f025e)) (q (w 0x14434d81550e31 0xcd430886b50d8a 0x62c0848b190092 0x1e2c4b0878908be) (w 0x1e1c3a98b0509fa 0x80c1098785143e 0x1cac3c685850c2e 0x15c00d83c9025e))))))) (q (q (q (q (q (q (w 0x6e01d876504f6 0x211c26388f500e5 0x1d9400d827b0f06 0x44a00dc0570076) (w 0x22b43dc403b8476 0xd6c4b840498dfa 0xb94506822280a3 0x17e1fa821a80b3)) (q (w 0x129a034c8191361 0xab4321406d8736 0x5bc42d82f080e7 0x20c20884988107) (w 0x15940a380028107 0x1a8415580e30f76 0x1f2c06086bf0c36 0x22e0a6848d0d6a))) (q (q (w 0x2c5a017c02f0ec9 0x24653b853b0af2 0x166a055c13b0301 0x9fc5b540c187f2) (w 0x3a61fc8a6a819b 0x17ba078c44709d9 0x432079c23b02de 0xfc41e640f988aa)) (q (w 0x374363410b8762 0x4361548a3081bb 0xde2089c2d70481 0xa0c4af412186fa) (w 0x4941e98728824b 0x292092cb75083e 0x1d94154813f026a 0xa5c43787f705aa)))) (q (q (q (w 0x66c2c3812512be 0xaa418581258a1a 0x66c3fb827f0eca 0x40400f830a824f) (w 0x66c3fb82a9024e 0x2bfa093c27f0eca 0x49c2b48a69011e 0x23e13f872d0336)) (q (w 0x296154813f0149 0x2d4a047c287011d 0x60c3f884f50a62 0x167c46f88930dfe) (w 0x23c12f8730824f 0x23e5b582870e5a 0x57c06a80130be5 0x1d2c127825102e6))) (q (q (w 0x241432a88c304e2 0xa1c37540138476 0x62096c72f01ab 0x1a34333870d1456) (w 0xaa41d2823b14ca 0x22ea00cc2e10b3e 0x6425b84b500d2 0xd200cc2a90b3e)) (q (w 0x1c3445c403595a2 0x12b433b8a6508da 0x12bc36c868f024e 0x167c00c87330a02) (w 0x2dfc15480350f1a 0x161c26c80d50e52 0x1d9411d850d0336 0x4b404783a5019a))))) (q (q (q (q (w 0x257c05440198036 0x64398879b050e 0xb7c19c4019811e 0x93406a879a806b) (w 0xef400c878b0002 0x4943c64019811e 0x1e32054c7f300d3 0x258206ac95f0816)) (q (w 0x2c8c3f74125850e 0x1c34154881f06f6 0x107c1d28a7d0fe6 0x6c394810700d2) (w 0x49412687370e5e 0x1a600c808f077a 0x1a439182af0151 0x9343978737083e))) (q (q (w 0x6c00c81250e52 0x30200cc08f077a 0x64286872b050e 0x1a64028a688033) (w 0x23e137812304e5 0x6fc10883fd0a35 0xdfc32288110dbe 0x22e42e9840506be)) (q (w 0x1c1c38988df0b7a 0x291c3a340a981a2 0x167c05441078f26 0x1e32054c2a90476) (w 0x4964af81238792 0x48a093c01b0ee5 0x1a2096c3d70086 0x1e32099c127027e)))) (q (q (q (w 0xe3c47d4135887a 0x14ec442869f0242 0x49c03485b7090a 0x1cbc09185090e5e) (w 0x4b439941218966 0x2a2090c72f0242 0xa0409240a985c2 0x48e06984150eca)) (q (w 0x49c03482df027e 0x29dc18c41258242 0x12bc09382df027e 0x494080841f0f3a) (w 0x4842c3894500d2 0x4b6092879d0a0e 0x136453b80a90f19 0x1e74257812d0eca))) (q (q (w 0x49c00c81250eae 0x404173878c824b 0x161c140894512be 0x4b6284812700d2) (w 0x8ec09cc16f0995 0xb7c09f812d0eca 0x1d5c092812100d2 0x1e32092c1270032)) (q (w 0x1a416a82e1052e 0x49a096c509024e 0x4b409281210246 0x4860938069027e) (w 0x48428484630e55 0x7c1d6895e8247 0x48409382fb0032 0x48c3b282a90616)))))) (q (q (q (q (q (w 0x1cda090c12700d2 0x141c2578121085a 0xbec00c8a270512 0x16bc2a54123824e) (w 0x1a451281230b5a 0x64513828902f6 0x48439b812705f6 0xeba091c4af0a0e)) (q (w 0x14a44608a1b04b2 0x6451382890246 0x48439b812705f6 0x48e3998507095e) (w 0x29a41fc83ff0aa5 0x14f451287ad024b 0x4f609180690242 0x4843d681250245))) (q (q (w 0xd9433a84fa824b 0x1e2c1a785291436 0x4f409181210032 0x147c50d413d824a) (w 0x29a41ff878b065a 0x642c38209000a 0xd2c1a681230242 0x49428384af027a)) (q (w 0x3a6091812501d2 0x2582091c86714d1 0xf240914125912a 0x1e2c00081248247) (w 0x4960908a6907fe 0x23a414d83b7100d 0x8ec0b7812d0266 0x3a40938069024a)))) (q (q (q (w 0xffc3c5801904d2 0x1e340908a6907f2 0x29a41fc87830246 0x3940e240198e56) (w 0x199437f8611120a 0x32c51783ed0d56 0x1e2a034c3a505c2 0x1b2072c773077e)) (q (w 0xfd43c2406d82ae 0x22d2090ca6901d3 0xb944cc88a903f6 0x19bc482861b13ae) (w 0x26640c2412385c2 0x2d4c12e8713120a 0x496170859f074a 0x2acc01481f3032d))) (q (q (w 0x19940e183051616 0x19643e687d70fbe 0x14c427b818304e6 0x11b4170859f09b2) (w 0x1c4a014c33308ce 0xa45a981250baa 0xe0400c402980d2 0x16a034c12114d2)) (q (w 0x1eec3558905013a 0xa204ec0cb1662 0x1d4c02d859f05c2 0x274284896104fe) (w 0x1dcc00c80cb0eca 0x5dc3c540298f06 0x484034802900b7 0xfec3c240298f02))))) (q (q (q (q (w 0x1d945698a690052 0x1a606687648053 0x130a003c293000d 0x1994362808b0b72) (w 0xaf402381a9034e 0xb5422983871592 0xa5c44287870952 0x1e340218a770a76)) (q (w 0x32c00380e50f16 0x1e041f887530f06 0x142400c8029029a 0x29a400d877300d2) (w 0x1d940308018800f 0x14fc42a40618052 0x12bc51281df085a 0x14244b0827f00c2))) (q (q (w 0x1c01487650002 0xab4091871280d3 0xb842cf889b0ba6 0x4d40eb408b8f1a) (w 0x6420f83a50dda 0xa400380690f16 0x29dc298808a813b 0x1843a984af144a)) (q (w 0x1e2c00c814d083e 0x274014800700d2 0x18413f80d480c3 0x1a43c5841f0eca) (w 0x6c3b98029000e 0xa61f88782800f 0x186043809705b1 0x1dca014c0290f01)))) (q (q (q (w 0x794014801b0c02 0x1c00c80df0496 0x22e061824880d3 0x29a204bc47d11b9) (w 0x11bc024406980d2 0x1a43c540498f36 0x643278772813b 0x1e02066c09d000e)) (q (w 0x48400d80cd1202 0xb7c20a40cd8f06 0x8ec077878081ab 0x3343c68587157a) (w 0x2e402440e5800e 0x3341eb8019000e 0x1424072809d0f1a 0x136c0da80dc8093))) (q (q (w 0x257c1eb804300d2 0xf7c1998abb0a76 0xb54577865f0d52 0x25f422980070122) (w 0x3340658a770af2 0x27602485090032 0xe0c1d081f1007d 0x157c1b1855b092a)) (q (w 0xa240cb89fd0622 0xccc55d8207013a 0x2bbc32f86a907be 0x2444be82d508a6) (w 0x7c4af853b0af2 0x92c06f804314ee 0x32c1eb8069000e 0x142400c80cd0092))))))))) (q (q (q (q (q (q (q (q (w 0x6613f8764800f 0x127c252815308a1 0x2a2200fc34d0692 0xb8420a403f8cde) (w 0x1262c4888e8087 0x1d92034c44500d9 0x5d42f7406d84f6 0x40c2524091864a)) (q (w 0xd3c23a84a0813b 0x138c04e8395099a 0x2e61a28764813b 0x177a066c87f0c25) (w 0x15ba06ec543151e 0x3962d585df00ca 0xc22077c2a90bf5 0x1d92081c34d08fa))) (q (q (w 0x9843b241218502 0x49613187648247 0x1d92096c25b0ec9 0x5e43b2413384ae) (w 0x4f61258288826b 0x1d920a1c24b02f9 0xb3c3b2414784b2 0x54645b87648297)) (q (w 0x1d920aac3770ec9 0x21243b240ad815a 0x56e4e5876482b3 0x1d920b0ca9d0ec9) (w 0x9f43b24165859a 0x5b6267876482cf 0x1d920b9c24b0f1d 0x943b24175848a)))) (q (q (q (w 0x1ee125807a804b 0x1d920bbc4630ec9 0x92c2794179898e 0x26125800882f7) (w 0x3920bec2790ec9 0x1c3ca40e58496 0x60e1fb81028303 0x4762c9811d0b35)) (q (w 0x6160c080010f3d 0x128a039c2a100e5 0xc9a0c4c475086a 0x167c235419586b2) (w 0x16c423e85dc832f 0x29ec4df41998b1a 0x1e2a0ceca2d00ba 0x15dc09141a78002))) (q (q (w 0x8ec15383388247 0x6de0c58958836b 0x48e090812302f9 0x62c11d864d148d) (w 0x6bc00785d88373 0x62c170828c801f 0x48c2ba83d0835f 0x248c0f1855a8247)) (q (w 0x176400a81d2837f 0x14b200ac23b0c16 0xecc1a741c387ba 0x67c5958252838b) (w 0x18f42a083c4833f 0x722095c5850256 0x123c1a041d3825e 0xd342c483f50092))))) (q (q (q (q (w 0x28fc2174049800e 0x49646c812483ab 0xe94049814116cd 0x21720ebc1a70852) (w 0xf9c27541db8886 0x786003878883bf 0x1620f1c43f05a5 0x16fa0f2c4590be6)) (q (w 0x12c0fa41eb9212 0x25fc19441ef812a 0x19e420e886512d2 0xb6c10a81a90346) (w 0x266c11f80770752 0x794183830d00b2 0x21e40fa804703de 0x199c35d886b0c96))) (q (q (w 0x194c30c80e310b6 0x16a202cc14d04aa 0x47203bc52d028e 0xc840ea40e393d2) (w 0x4d609a8752828f 0x68e3c084210e81 0x1e420d4c989134d 0x16643a941d588be)) (q (w 0x14e029875283df 0x1d4a0f8c5130ea5 0x35c1dc41bd837a 0x28c206bc3f9000e) (w 0x7ae42d87d703d6 0xc3416d82150c85 0x7d61728b29060e 0x1fac06989ef0cbd)))) (q (q (q (w 0x2bdc3a940d388be 0x40e2c6810283f7 0x69a0fec40102f9 0x16340c141ff8fbe) (w 0x24605080908307 0x28aa006c4ff0019 0xa1c3a942018b3e 0x1d4a102c59b0407)) (q (w 0x1543a942078a22 0x6600c875280ab 0x8da0a1c19b0285 0x66c09e42098336) (w 0x66e0f8859a827b 0x16140be420d8406 0x5e4de80168427 0x170a10bc46514ad))) (q (q (w 0x7c44a5421d883e 0x1704024834e843f 0x43a03fc3f500fe 0xec4219410f87ea) (w 0x2dc17081288443 0x17a436a8014816f 0x196432e885b0f82 0x88e28e87a28253)) (q (w 0x2872116c821069d 0x32c01d42339412 0x20fc091859a8077 0x59a091c12102fa) (w 0x4f40f84167826a 0x8ca0beca73108a 0xf450e42338762 0x7c445840398072)))))) (q (q (q (q (q (w 0x59e1038166807b 0x8544f5815f1671 0x8d60f8886c82bf 0x17140a8836101b9) (w 0x3762d5852315b6 0x163423e843b0c79 0x194104855c846f 0x9c0a140658a9a)) (q (w 0x2a3437c8a00804f 0x7a0a1c3f70306 0x149c2ae401f872a 0x15400542098732) (w 0xe241f2400b80a6 0x17842f1857b150e 0x2c2431e40538b1a 0x8de11b88dc80ab))) (q (q (w 0x60c0a1801f1699 0x15200fc47907ee 0x49202ac58d08f2 0x135c26983210b02) (w 0x3740cc834e824b 0x14410e414383ee 0x3744cf405183b2 0x60e2c6899d03ee)) (q (w 0x1b820ccc35b0dc1 0x8e62df85bd084e 0x66211ec23b05d5 0x107c10e8ac71376) (w 0x5420ccc2a90fae 0x163454c81430a86 0x106405f8a3c843b 0xaa444840bf8be6)))) (q (q (q (w 0x34615480d08483 0x2cfa121c36f069d 0x1c620e0c1c10f7a 0xfcc3a241b18362) (w 0x91615482a70f4e 0x118424381f50bed 0x7dc11b87ec8493 0x217c1218842846f)) (q (w 0x17242d6829b054a 0x140c0f9829b053a 0x180439c4243805a 0x29cc1fc82370486) (w 0x1044209841d03e2 0x1c4c4ea894e846f 0x28f2125c6bf0dae 0xa42c9424d8f9e))) (q (q (w 0x162411b83d703e2 0x1fb404b86848053 0xa40d1409783ee 0x8de0f88a728053) (w 0x2603d80090465 0xd2014c1fb0051 0xaa411d80358186 0x81c2ca407b829a)) (q (w 0x1cb408082048467 0x7c41eb81fb00f6 0x7a414a4205883e 0x30439b424f83e2) (w 0x8140f8824f0ad2 0x8c2ec40298052 0x1ec052402382de 0x122203dc41f084a))))) (q (q (q (q (w 0x143c1c240a585be 0x42c1f88a3503d2 0x30604b83b10176 0x104c21082430e91) (w 0x104404b87b3083a 0x1ec40608181000e 0x1c03d84850822 0x25a410a8b5a8183)) (q (w 0x1c4c12482ed0bae 0x23443e689050cca 0x210a102c18b05c2 0x67c0c386550496) (w 0x5bc0b885f90c06 0x175a0b8c96909fe 0xbf422b83bb0e1a 0x5c410889eb0be2))) (q (q (w 0x164152829d12d2 0x16627f816f029a 0x5c63cb80970f31 0x1f8c47a80b30279) (w 0xd7c0d6417182e2 0x5c403c8b13001a 0x1e5c28181f305f6 0x61e20880810fc6)) (q (w 0x15e448b802709a1 0x1fec287802793d2 0x140c0e381870f26 0x104404087e30f2e) (w 0x2de05b8736830f 0x116411f819508fd 0x6340fa867b03ca 0x184c333816f029a)))) (q (q (q (w 0x2dc27f80710c6a 0x1ec0608171030e 0x2de20882fb0052 0x2dc1eb810102f9) (w 0x62c46840b785f6 0x2a6c3cb80710cb2 0xbec0b884ff016e 0x1ec06081870822)) (q (w 0x16a43c940b78052 0x1e2c0be813d07e2 0x2dc17d802900f6 0x2a6c292879282e3) (w 0x104405b817107f2 0x1f8c51a8008816f 0x1c004c3b107e2 0x79c0e641718b12))) (q (q (w 0x27a40b985790b5e 0x5c43c9852d0a1e 0x61c0048796830f 0x2272004c589000e) (w 0x1d1c3d7823b0316 0xfe404b8a730a1e 0x1e5c1ae87ac830f 0x61e17d8009030e)) (q (w 0x1f8c190808101e5 0x3ce25584ff0216 0x1e643a182a70019 0x8a079c09701e6) (w 0x42c3f183210102 0x61c07987970d82 0x1ec0148411016e 0x147c01340b78182))))))) (q (q (q (q (q (q (w 0x71c3c380278a1e 0x3ce3c584110a06 0x25c0c3c49b0f19 0x15b4160418d8822) (w 0x65627f816f08fe 0x3cc0c6817b0169 0x104412187ae816b 0x143c0c3841d0826)) (q (w 0xfe4208809714e6 0x8143da40f3816a 0xfe420e84130a3a 0x24f205ac0f3016a) (w 0x1eb40bdc18b0342 0xef40d180f3016a 0xa403d80c1016e 0x10c408c819c8053))) (q (q (w 0x1ee3d187931602 0xcbc0408a850045 0xfc43f18a350642 0x71c01383b10216) (w 0x9c03d87810a06 0x1e4203dc503038e 0x1ec0f881e91296 0xa420880070f12)) (q (w 0xaa4055873080f7 0x2ac39940b588a6 0x114c15480b50a56 0x2d611187a88157) (w 0x2d429584790f5d 0x1e22055c3f10156 0xc8404080ab0046 0x1c05d810b0fc6)))) (q (q (q (w 0x19ac28540ab8552 0x1340d987990bd2 0x1a438d8219151a 0x13fc024834f0732) (w 0xfd4087879302de 0x6043c8872d0a56 0x124500404d8156 0x1e44055c10f0ab2)) (q (w 0x30c02140b79536 0x1a454681a50f32 0x43c024834f0732 0x7ec3c8872d07ea) (w 0x10e17d80b7009a 0x1e2a026c0230f5d 0xa4208807b0086 0x9c24d87a28087))) (q (q (w 0x180439883f9046e 0x25c00387890f52 0x382013c503038e 0x2f43958099019a) (w 0xcc40028341045e 0x4bc08d836d0642 0xa6c2ac84a7135a 0x217c1cc80690b8a)) (q (w 0x17c11b834f0a46 0x9c29583f5021e 0xa42088007077a 0x180439840058086) (w 0x1ee0148043004f 0x167c23881c10471 0x2d411e88b90402 0x216c3eb86650e26))))) (q (q (q (q (w 0x19643e689050342 0x1e94154818b127a 0x83205bc3f9000e 0x1ec05b80c187f2) (w 0x143c58427082e 0x72203dc0430052 0x114c05bc2a90b3e 0x5bc04c84dc819b)) (q (w 0x1ebc390873909fe 0x129c09780cd0f66 0xe640348a8d093e 0x14ac0878049069e) (w 0x1e2c1fa80070822 0x2ac03d8043000a 0x151a066c07b0822 0x4bc05b87390326))) (q (q (w 0x2a3424f84a708a6 0x43c024834f0732 0x2ba05bc3f50552 0x2c07a80f701b2) (w 0x2dc0a9820301ae 0x1e2c03d83f5019a 0x162088043000a 0x5cc1b685af03d9)) (q (w 0xe640ed83210b8a 0x241a780230a46 0x1cb40dd805f021e 0x1d0c15382fb02e2) (w 0x1e441fa823702e2 0x263c581710302 0xe6454680330f31 0xfd40878049069e)))) (q (q (q (w 0x1e443a1872d0282 0x822004c1710012 0x16bc0e6854d0462 0x76c2e2817300ca) (w 0x43c1a785230732 0x2e02f8097000e 0x9c17d84110f16 0xcc21487408067)) (q (w 0xcc10f80268067 0x1401484110012 0x8c1ae87a28013 0xc8412280070f4a) (w 0x1624101803c804f 0x42c3f18081004e 0xbec00540278f22 0x129c22981d28067))) (q (q (w 0xd3c1cc803d893e 0x167c1fc810f0092 0x9c019878b0d82 0x204195804c8067) (w 0x1f8c23b84730642 0x1ecc15380bb0216 0x1c019874d0f32 0x9c0de8027006e)) (q (w 0xe642cf803c804f 0x2c1a7878b0d82 0xbec208810f0092 0x1eca005c78507f2) (w 0x1c005874d0372 0x6f42088785006e 0x1400480270f0a 0x1609380290822)))))) (q (q (q (q (q (w 0x2603c88770019 0x216c40f86990c15 0x25a400884e68017 0x462ec84ff0956) (w 0xaa446f803f0e0d 0x2c34382865e804f 0x3ec008402985e6 0x45c0ee80ff01fa)) (q (w 0x1b2c31084bd022a 0x1944329832310f2 0x27c12a80230c96 0x12fc0cc401182de) (w 0x24d4333818f03b2 0x4fc11d82df060e 0x62c53040238552 0x34457a4033827e))) (q (q (w 0x10ba01ec2e10552 0x266c02c403f854e 0xa9c00840438d6e 0x1b442d180a68023) (w 0x13624c82410a32 0x1e2a02cc1f70459 0x1e343c0864f0386 0x14ac3c281fb00bf)) (q (w 0x4f42f240658e56 0x19617d80650a1e 0x17a013c0270f15 0x14ac3c2405f80ca) (w 0x1e3202fc72b00be 0x193c3c54065842e 0x3a411b407b8f02 0x5f2032c72b00ca)))) (q (q (q (w 0x49c040c3f105f6 0x2c1918042813f 0x1e1c3c08099032a 0x17c00385b70f12) (w 0x27c0a6800500ca 0x27c093807b024e 0x504008400b8f1a 0x1e241cf80f10e82)) (q (w 0x461fa8787000e 0x216c0388b550d61 0x1c6410c81b30c6a 0x13fc04c8011135a) (w 0x1e143c3878102de 0x19402f80070f12 0x2c04f878d004e 0x205a005c127000a))) (q (q (w 0x2c395401187d6 0x21f404587428017 0x1ec0fb80970c02 0x9e093800b0102) (w 0x10e0f8802b0f09 0x1e141fa813d0b2d 0xbec2c480270086 0x2e395800b024e)) (q (w 0x1b5428780150ef1 0x29cc42d87c10bd2 0xbcc13686590cba 0x1c3bd823b0316) (w 0x15c1fc877f0182 0x10e05487b0804f 0x1d1a02fc0b10e91 0xa7415386d5014e))))) (q (q (q (q (w 0x2c3444c865d054a 0x19611d82e10316 0x24f2038c13f00be 0x1ebc3a6818b0136) (w 0x29cc28780710f66 0xec41fc800714fe 0x10c09f802880e3 0x1ecc01987b48053)) (q (w 0x9c00380710052 0x543c340298182 0x216c3e085e90daa 0xb8458686590cba) (w 0x2943d740718f12 0x143c03887b30f32 0xfe40038a7309fa 0x9e01480c1004e))) (q (q (w 0x257407580ed0021 0xfe42c480490862 0xa63c280118762 0x2aa038c0570ee5) (w 0x543d18107088e 0x216c3e085e90daa 0xb8458686590cba 0xfe4539850f0476)) (q (w 0xf43c5401583c2 0x9c0148071002a 0x4e200ac78d0182 0x1eac11d82df027e) (w 0x4a449e40278f62 0xcc014c18b0f5a 0x1640f88071004e 0x54081851d03d2)))) (q (q (q (w 0x91a013c00707f2 0x39429887870626 0xd3c1b0844d15b6 0x16240fb85ab012e) (w 0xce00381030a3a 0x8e3c980230f59 0x1e401482a90099 0x8ec019802302de)) (q (w 0x1474013807100ae 0x7841fc8015041a 0xaa459b8b0c8047 0x1e9405a877705be) (w 0x15c02c80110f16 0x83400381030b9a 0x1543c2401187f2 0x86416a816a804f))) (q (q (w 0x1c740298747028a 0x1e8c36e8479003e 0x83400887730f26 0x1c1fc80570a3a) (w 0x2443c0401f804e 0x12ac11d84c104ea 0x1e2c154801f09fe 0x443b981e1004e)) (q (w 0xfe400a820d0046 0x16002800b00ae 0x142005c8a30ba1 0xaa43eb8701097e) (w 0x4620f80ef0142 0x5623480ff0811 0x7e3bf80570e71 0x5a2011c0710e55)))))))) (q (q (q (q (q (q (w 0x53c08f815f009e 0x199c32c86350c0a 0x62c00885f30bd6 0xaa41d2823b1562) (w 0x46050808d0c9e 0x8ec0c5891f0219 0xa60028782804f 0x1e12019c0cb0fa1)) (q (w 0x241435487130b96 0xa409383a30cbe 0x13e14d8a20809b 0xb7c0da88890e92) (w 0x1ec40c287b3029a 0x32c00380050f4a 0xbfc1a740518052 0x17842a081cf0b62))) (q (q (w 0x115422d85e311ce 0xb5416b82dd08a6 0x32c0a680330726 0x13c3a040558052) (w 0x53416f81b51112 0x49c3c6878b0f0a 0x210a027c0290196 0x3e40e8845306aa)) (q (w 0x1f2c33686bf121e 0xb5416b82dd10b6 0x184430c861b066a 0x28f402a80330c26) (w 0x16140a680290196 0x192403580e68067 0xa9432b803103f2 0xd406982bd0c22)))) (q (q (q (w 0x2140ea82df06fa 0x1e640a68033012a 0x14402787970f22 0x134065823b024e) (w 0x53406a40318052 0x49c01480cb0f0a 0x7ac32c40318062 0xaa41d1859f0067)) (q (w 0x10fc2b880e2806b 0x1e2c0f883fb157a 0x1e32026c0310f02 0x2af44178575006a) (w 0x49c0f8802907f6 0x2dbc018804d0f02 0x2442018c029024e 0x18c014404d800a))) (q (q (w 0x1e12027c12703c2 0x69c3c587810992 0x25742ba803480a3 0x13c028878507f6) (w 0xc409382fb027a 0x1e0201ac02901be 0xa409380350452 0x13e50f8786806b)) (q (w 0xd4014803b1701 0x37c018801b027a 0xe741a7402983c2 0xd6287822a8063) (w 0xcd4005403b8f0e 0x1cfa005c46d0a66 0x82c2cd40558262 0x22ea02bc9470ae6))))) (q (q (q (q (w 0x16611d82510902 0xa6c42b844b1501 0x2cbc01680b30f62 0x1c39a805f07fe) (w 0xa4011402d8052 0xa4106872a80bf 0x1caa035c0291002 0xb43d940718052)) (q (w 0x112c3a3402d800e 0x16414d89750b92 0x167442d8665007e 0x22bc06786590f9a) (w 0xb840d58897066e 0x1e0c11d878d109e 0x1ac0c580050052 0xc042258064807f))) (q (q (w 0x12cc5898009001a 0x17c016803f0f1a 0x1e0c19d806b009a 0x10c3d94009800a) (w 0x18d4007400d800e 0x4c04182750d9a 0x6dc3c6400f8982 0x242db805f001a)) (q (w 0xb7c09b400980d6 0xaa400740138b56 0x5bc0c580130f16 0x78427e87730f0e) (w 0x1e0c004851d105e 0xa4400801b000a 0x1eaa004c78100d6 0x143c18007067a)))) (q (q (q (w 0x27940ae834e801f 0x6f439540139042 0x3a016c0290f0a 0x145414d803b00f2) (w 0x260c3f48af10aea 0x99402f82bb01da 0x1e2c0288071087e 0x143c283fb0f06)) (q (w 0xf2400f403f805a 0x10e00280290f06 0x167c44b85750065 0x8ec1fd878d0076) (w 0x340c582a90f0a 0xaa419e802d0b6e 0x1e0c016803f0086 0x5fa016c0050012))) (q (q (w 0x1dcc3c5816f0552 0x20bc009803b03e2 0xfec3c1802d0b0a 0x6c00280090f0a) (w 0x3142ac40098f02 0x100425084750802 0x54c2278b4f02a6 0x107c25f8b728027)) (q (w 0xaa4185402d834e 0x240028783034e 0xce0388203009e 0xcc077801103c1) (w 0x69c3c2841f00be 0xb400480050f06 0x143c180090f0a 0x4006401180be)))))) (q (q (q (q (q (w 0x6f400287830012 0x602f80710022 0x234050842700f9 0x8ec013803d1562) (w 0x2c0088071037a 0x69c2cf805f074a 0x1401487830012 0x6f2000c0010f1a)) (q (w 0x69c02f82a9001e 0x147400287830012 0x1c400884010002 0x3e2008012801b) (w 0x3c431817b0e8d 0x17c000851d001a 0x1c40088401037a 0x1e0c00481a7074a))) (q (q (w 0x69c3c04001800a 0x10ac50340058f06 0x36000815a8013 0x48a007c00102cd) (w 0x46395800107fe 0x1624000801903dd 0xe2c1e2401387e2 0x2a64553812b037e)) (q (w 0x9e2c2851f0a1e 0xa63c480630f09 0x143c02b806d0ee6 0x440008265000e) (w 0x463c5835d0f06 0x8ca013c0270f19 0x9a016c0010032 0x52008c78b0022)))) (q (q (q (w 0x1e0a00ac3ab0836 0x9e1de81010a4a 0x1c3c486690f09 0x4e29580110026) (w 0xfc4019c51d0f19 0x81c2cd40138026 0x1e0a01dc0010032 0x1caa009c0270026)) (q (w 0x6455a400f801e 0x4c00380290002 0x3e01d83fb001e 0xcc013c3c90025) (w 0xa41de88008053 0x1d40238b3a8053 0x9342ff845f13d6 0x62c06582df0cfe))) (q (q (w 0xd40a68113029a 0x1e342c280cb0022 0x4c00780270052 0x1f341ec400f83c2) (w 0x3e00781268023 0x243409240138f02 0x9e000881f0fae 0x26bc00b83910089)) (q (w 0x1c34453836b16a6 0x9c33386590d6e 0xab425d899508c2 0x226c170829b0542) (w 0x42cf8135029a 0x207c3eb8356802f 0x23dc4c686591382 0xb8a013c36b029a))))) (q (q (w 0x22a405f89bb138e 0xa7c337861b0fae 0xa60a686bf0d6e 0x1e2c00780190b51) (w 0x22542d440338002 0xd6000878b001e 0x199c44c881f11c9 0x18dc190818b0842)) (q (w 0x1ca439c8723085e 0xa6c0a584d70e6a 0x147c006807702c2 0x3c287852d043a) (w 0x1e2c0008589000e 0xd40d387830066 0x67 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53),(1,25389360799403214108672004),(2,14363033724),(3,231),(4,703187724087068322017468194836),(5,4686022490507453284431),(6,1761433),(7,1876181),(8,15237506058024617558038),(9,1876052),(10,1878069770197852189),(11,38552256864036349036169763853739294745),(12,12415565864),(13,193),(15,139646432968728),(16,108313439338637),(17,524312),(18,74659729681894428019818548),(19,7139717694814796757761952957276176),(20,874023450246424159439468961817),(21,140203303641303),(22,16510656552),(23,8412152194057900466201),(24,119860794867857),(25,125902403674136),(27,140202833838295),(28,9076770979996406718599),(32,9408852906269715611783),(36,15101288663),(41,9408875427566454497470),(42,864776894657339417),(45,14362312789),(46,1139534415213011077),(48,6896328780477671077391604264378374),(52,1013428677172764817),(57,1842040971433844782),(58,423374100778622995),(59,1139536614034546740),(63,123709958054048),(68,15100747828),(71,11437260573068826427396),(78,1148541614534860960),(81,9335160511064878801074),(86,1026939476591665204),(92,1013428127953821748),(99,218254736023556),(100,12618036868861837647879),(110,1148557009710850100),(130,96716463925149484414402589),(132,3837386685926659661849),(135,123709823836367),(136,11806335077677747380245),(137,562985691508899862),(142,9335097461769674358997),(144,12416393268),(147,64),(150,103916265185332),(153,101716839276596),(154,125905154768936),(161,9408979023553499947060),(163,487786762452263784792686043161),(164,2398355975300804952081),(165,139100905775156),(168,139100905914420),(170,139101979516980),(172,117107988676660),(176,135255501054004),(178,139102986281012),(182,139102516387892),(186,9408979010356273111092),(187,127557778481204),(188,123709488111668),(192,14227914836),(193,1148557007630352436),(196,1148541614735728785),(203,945824578020953225473837973548),(205,14497021992),(206,1139534415213011132),(210,105562780213273),(211,8322211925),(212,11474343244840013709353),(215,38387896273771601955659817),(216,89465823782185885405331464),(226,117112150016204),(235,391859901187727385),(239,7261652348774667575209982240800791),(240,102),(241,9335079445721628975292),(248,1908776),(251,140204712845519),(254,135255030964276),(255,1878068120661958733),(259,15638241320),(265,140202229309492),(269,1139534415481471191),(270,1148557008570081332),(271,15101255720),(272,1013430876867567812),(274,314474552378630200908149293088),(280,12483698833),(282,17114267688),(291,1612349146651205673),(307,51676273894861117776359177117981999129),(309,12987070831177568526368),(341,1261025489527685125),(347,980563370873363775201135149088),(360,76472970819351584565772492),(364,6896328780477671077391603794493444),(380,423386198090915860),(419,224306412503116),(437,106390084249001693230407705),(442,436899747228794905),(446,227055661408321),(467,1441187618040913952),(484,1040471),(496,85772108046369),(497,37783433323410446352719904),(515,1148541614467752086),(529,3210116313280856506393),(536,123709488275616),(610,107598235323386772274356229),(612,139103322153144),(661,15369773271),(662,139103590580412),(667,1612345298226110505),(689,93997672215712058747043860),(723,10330469431197724491796),(736,1013428677844263072),(753,140203706269886),(756,3481897),(767,2287567419519688425480),(780,3514649),(783,3416349),(797,216060075294796),(817,139102919524565),(830,74357129233564152391467154),(852,3514711),(874,3481959),(989,1540282755446382614),(992,3416421),(998,3383607),(1003,3416445),(1005,140203706269907),(1012,9335115471769868869780),(1018,8523538517),(1022,139104798736604),(1024,14563311640),(1025,14563876960),(1035,8043753310768959438996),(1039,3416405),(1049,2629943),(1084,3383655),(1126,2810167),(1129,1531278304836354068),(1145,170430141308966),(1153,138548934615101),(1154,3547447),(1177,130307430326404),(1189,15571099863),(1193,15101255864),(1202,79167588868105),(1221,1823973793681547270),(1236,13208337187768912887849),(1247,1139534415213011140),(1255,13134568226422474448964),(1285,15369699512),(1295,17114636472),(1348,1441221704109490201),(1359,1008875041846894657),(1393,572010484829167681),(1395,15101280465),(1408,1139534415213011092),(1415,1396172513494769689),(1460,436899747228958785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754804 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x7a011cae30045 0x107c50f802316d2 0x1e0c0198013074a 0x4090850f02ee) (w 0x51c3a0401f8e56 0xa6c0a584d70f1a 0x14b428f8077043a 0x1e0c287800f0f16)) (q (w 0x1dcc0098001034e 0x69c3c1858902c2 0x7c000850f0026 0xb7c0a480268047) (w 0x9ac1b583730186 0x62c0a6841f0052 0x107c00b878c804f 0x4c2878019046a))) (q (q (w 0x9c3c440178002 0x49c0098017000e 0x4b2009c01f0046 0x409940178002) (w 0x8e0008150803f 0x2b2013c00102a9 0x400140298002 0xbe000802e8007)) (q (w 0x5b2019c00102c9 0x40ba40358002 0x9600080248077 0x5e201ec0010171) (w 0x40ac403f8002 0x11600080888087 0x482023c00103f9 0x400c404d8002)))) (q (q (q (w 0x13e00081348033 0x372028c0010425 0x40c140578002 0x6000814280b3) (w 0xb2023c585008d 0x1e12012c019004a 0x134505402d8026 0x4e39580131006)) (q (w 0xb845448833161d 0x14d4299834700e6 0xb2026c427082e 0x3c002405f8a56) (w 0x207c0ff8060800b 0x9cc19b86590ac6 0x92030c0cb0846 0x96103804f001e))) (q (q (w 0xe94005818b00c1 0x3c25987810f06 0x2e2cf82e10026 0x2c3cf87f50301) (w 0x140078025000e 0x16cc118400b80be 0xd3c2a085dd0abe 0xb643dd835108a6)) (q (w 0x1aa4043839f0312 0xcdc4b2804b103e 0x196432f8563066a 0x4ec58784230bfe) (w 0x1e040eb874105be 0x32c00784b30316 0x1e0c3c685850f12 0x2c01280070a1e))))) (q (q (q (q (w 0xb4009805f000a 0x1143954005824e 0x21e40ef80108017 0x1bc1cb8030801f) (w 0xc9446984c48023 0x9600287868027 0x7c400c85890b29 0x34395402d8f06)) (q (w 0x36002802d005e 0x2f419981a904e5 0xb60c583e907ca 0x1e0c006c00d0f09) (w 0x640cd40318792 0x9c087834e808b 0xc2013c049088e 0xa433e404b8016))) (q (q (w 0x42027c0050762 0x1ff401c8067044e 0x24cc1b4804302c6 0x10fc21882d10046) (w 0x67402e89bf1602 0xfbc002821b0762 0x23c10a81048047 0x1f043e6866d0026)) (q (w 0x184c3088619103e 0x1e043a080930b4e 0x6c09d80c30046 0x1e2c170821f004e) (w 0x12c012803101be 0x252a009c01b0ee6 0x4c018802389fa 0x145c0cb40138f06)))) (q (q (q (w 0x1343eb87130b76 0x2c3c0d78659120a 0x30c08982e10b3e 0x49c3c0878907c6) (w 0x1c2cf804b004a 0x1704034834e804f 0xf4013812f034a 0x11401f80130096)) (q (w 0xe6018804907ea 0x49c48182e10449 0x15342ae820f0b6e 0x7c2c185b50396) (w 0xd3c40b822106ce 0x114c23b84970926 0x9c1d88431009e 0x16dc02580df0b9a))) (q (q (w 0x1144a985890026 0x12c4018804907ea 0x4e0028039000e 0xe400983e100a9) (w 0xc401f804b01be 0xf243c180310046 0x7400881628027 0x7141978021071a)) (q (w 0xf3c1ea85230aae 0x5c253849f0fd2 0x78c08e803315ce 0x132421f80350cc6) (w 0x28a008c00507f6 0x15c2ed834f0076 0x1634000805903ee 0xbe433281108003)))))) (q (q (q (q (w 0xb7c22f837506fa 0x1d41558002802f 0x5c1be82f90c22 0xe0a680cb08be) (w 0x64406488cd11e5 0x1e32001c00308be 0x6411a80178026 0x2004028872a8033)) (q (w 0xc017401d802e 0x7409380050032 0x36a001c1e10f0a 0xa41d884070082) (w 0x6c200fc00507f6 0x22010c01912ca 0x1b9c4e7863b1316 0x157429c85150dc6))) (q (q (w 0x54181820f0422 0xe7c0ab87411206 0x14dc19b85310042 0x1b5433289a9048e) (w 0x1f3430f87c10bd2 0x4ec47986590cba 0x1e1c0c584ff05be 0x27400280190026)) (q (w 0x7843c5801f0f06 0x37c17d83fb0022 0x49c0018017003a 0xe9c00c40038f02) (w 0x2c3c19a82668013 0x6400184ff0212 0x361eb800c8023 0x178c3ed82d50059)))) (q (q (q (w 0x31c39140138032 0xadc2628273055e 0x11144828009060e 0x1b5c33286ff0d8a) (w 0x1504123800f069e 0x12ac0c580130a62 0xc00c841108f2 0x11c2c4802503c2)) (q (w 0x4bc024802b09fa 0x14c16a803700fe 0x1e2c1fa8479000e 0x3400384b10002) (w 0x63b98005002e 0x402d8a9f0f05 0x1e0a002c7730006 0x4ec00840098002))) (q (w 0x94002800b05be 0xc000805b0012 0x6c3b980070f12 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h36 h44 h58 h59 h64 h91 h100 h120 h122 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have good : Claims4 f s2754804 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1145 21),(R u124 Z2268 124),Z3341⟩,⟨Z459,(R u124 Z1436 124),(R Z2430 u79 79),Z3645⟩,⟨(R Z643 u5 5),Z1620,(R (R Z2669 u56 56) u60 60),Z3874⟩,⟨(R Z934 u81 81),(R u101 Z1985 101),(R u121 Z2943 121),(R (R Z4103 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1215 120),Z2342,Z3456⟩,⟨Z479,Z1504,(R Z2484 u128 128),Z3716⟩,⟨Z720,Z1712,(R u120 Z2792 120),Z3917⟩,⟨Z993,(R Z2059 u100 100),(R u57 Z3111 57),Z4132⟩⟩,⟨⟨(R u65 Z129 65),(R u57 (R u27 Z1248 27) 57),Z2368,Z3524⟩,⟨Z516,Z1537,(R Z2562 u58 58),Z3767⟩,⟨Z789,(R (R Z1814 u97 97) u100 100),(R u120 Z2840 120),(R (R Z3949 u36 36) u100 100)⟩,⟨(R u21 Z1046 21),(R (R Z2138 u44 44) u58 58),(R Z3183 u58 58),(R u21 Z1046 21)⟩⟩,⟨⟨(R u15 Z308 15),(R Z1338 u122 122),Z2390,Z3579⟩,⟨(R Z586 u28 28),(R u27 Z1560 27),Z2604,Z3817⟩,⟨Z823,(R u101 Z1933 101),(R (R u120 Z2911 120) u128 128),Z4033⟩,⟨(R u85 Z1103 85),Z2198,(R Z3260 u128 128),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1168 85),Z2299,Z3388⟩,⟨Z465,(R Z1441 u91 91),(R (R Z2456 u44 44) u64 64),Z3665⟩,⟨Z677,(R Z1630 u64 64),(R u124 (R u120 Z2678 120) 124),Z3880⟩,⟨(R u27 Z944 27),(R u101 Z1996 101),(R u124 (R u121 Z3028 121) 124),(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨Z88,Z1219,Z2348,Z3465⟩,⟨Z488,Z1513,Z2488,Z3722⟩,⟨(R u15 Z747 15),(R (R Z1735 u33 33) u36 36),Z2796,Z3925⟩,⟨Z1008,(R u57 Z2074 57),(R u57 Z3124 57),Z4140⟩⟩,⟨⟨Z153,(R (R Z1282 u81 81) u91 91),Z2372,Z3547⟩,⟨Z521,Z1541,Z2579,Z3778⟩,⟨Z794,(R u101 Z1889 101),Z2850,Z3954⟩,⟨(R u85 Z1062 85),Z2154,(R (R Z3207 u122 122) u128 128),(R u85 Z1062 85)⟩⟩,⟨⟨Z353,(R u27 Z1355 27),(R u15 Z2395 15),Z3616⟩,⟨(R (R Z591 u28 28) u44 44),(R u27 (R u15 Z1565 15) 27),(R Z2618 u59 59),Z3825⟩,⟨Z894,(R u101 Z1938 101),(R u57 Z2926 57),Z4041⟩,⟨(R u85 Z1108 85),Z2219,Z3318,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1187,Z2329,Z3432⟩,⟨Z471,(R u85 Z1475 85),(R (R Z2461 u44 44) u64 64),Z3689⟩,⟨Z684,Z1638,(R u124 Z2688 124),Z3885⟩,⟨(R u27 Z956 27),Z2026,(R u124 Z3098 124),Z4115⟩⟩,⟨⟨(R u1 Z101 1),(R u120 Z1224 120),Z2356,Z3505⟩,⟨Z497,Z1518,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3746⟩,⟨(R u15 Z778 15),(R (R Z1762 u97 97) u100 100),Z2806,Z3931⟩,⟨(R Z1014 u28 28),(R u121 Z2093 121),(R u121 Z3143 121),Z4152⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1311 u28 28) u58 58),Z2380,Z3568⟩,⟨(R u27 (R u15 Z529 15) 27),Z1546,(R Z2588 u122 122),Z3786⟩,⟨Z815,Z1905,(R u120 Z2889 120),Z4019⟩,⟨(R u21 Z1077 21),(R Z2167 u122 122),(R (R Z3232 u59 59) u64 64),(R u21 Z1077 21)⟩⟩,⟨⟨Z405,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u15 Z2402 15),Z3620⟩,⟨Z614,(R u27 Z1571 27),Z2639,Z3837⟩,⟨Z899,(R u37 Z1959 37),(R u121 Z2935 121),Z4049⟩,⟨(R u85 Z1112 85),(R u124 Z2252 124),Z3323,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1199,Z2336,Z3437⟩,⟨Z475,(R u85 Z1493 85),Z2472,Z3710⟩,⟨Z709,(R Z1655 u128 128),Z2771,(R (R Z3906 u36 36) u100 100)⟩,⟨(R (R Z988 u81 81) u91 91),(R u120 Z2051 120),(R u124 (R Z3102 u122 122) 124),Z4123⟩⟩,⟨⟨(R u65 Z116 65),Z1235,Z2362,Z3515⟩,⟨Z505,Z1529,Z2551,Z3760⟩,⟨(R u15 Z782 15),(R (R Z1787 u33 33) u36 36),(R (R Z2830 u53 53) u56 56),Z3939⟩,⟨Z1039,(R u121 Z2106 121),Z3178,Z1039⟩⟩,⟨⟨Z287,Z1325,(R u15 Z2386 15),Z3574⟩,⟨Z547,(R u15 Z1556 15),Z2594,Z3794⟩,⟨Z819,(R u37 Z1910 37),(R (R u120 Z2906 120) u128 128),Z4025⟩,⟨(R u21 Z1083 21),(R (R Z2191 u44 44) u59 59),(R Z3237 u59 59),(R u21 Z1083 21)⟩⟩,⟨⟨Z429,Z1432,Z2414,Z3639⟩,⟨Z618,(R (R Z1600 u79 79) u91 91),Z2644,Z3861⟩,⟨Z924,(R u37 Z1969 37),(R u121 Z2939 121),Z4071⟩,⟨(R u21 Z1132 21),(R u124 Z2259 124),Z3331,(R u21 Z1132 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1156 85),(R Z2271 u100 100),Z3351⟩,⟨Z460,(R u124 Z1438 124),(R Z2432 u79 79),Z3651⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1627 u28 28),(R (R (R Z2672 u36 36) u56 56) u60 60),Z3875⟩,⟨Z936,(R u101 Z1986 101),(R (R u121 Z2945 121) u122 122),(R (R Z4104 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z69 65),Z1216,Z2344,Z3460⟩,⟨Z480,Z1507,(R Z2485 u128 128),Z3718⟩,⟨Z722,Z1729,(R u120 Z2793 120),Z3918⟩,⟨Z995,Z2064,(R u57 Z3112 57),Z4133⟩⟩,⟨⟨(R u65 Z130 65),(R u57 (R u27 Z1251 27) 57),Z2369,Z3525⟩,⟨(R u27 (R u15 Z518 15) 27),Z1538,(R Z2563 u58 58),Z3774⟩,⟨Z790,(R u37 Z1875 37),(R u120 Z2841 120),Z3950⟩,⟨(R u21 Z1050 21),(R (R Z2140 u44 44) u58 58),(R (R Z3184 u58 58) u64 64),(R u21 Z1050 21)⟩⟩,⟨⟨(R u15 Z309 15),(R Z1339 u122 122),(R u15 Z2391 15),Z3613⟩,⟨(R (R Z588 u28 28) u44 44),(R u15 Z1561 15),Z2613,Z3820⟩,⟨(R Z824 u79 79),(R u101 Z1934 101),(R u57 Z2923 57),Z4035⟩,⟨(R u85 Z1104 85),Z2201,(R Z3261 u128 128),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1169 85),(R u101 Z2304 101),Z3403⟩,⟨Z466,(R u21 Z1449 21),(R Z2457 u44 44),Z3666⟩,⟨Z678,(R (R Z1631 u28 28) u64 64),(R u120 Z2680 120),Z3881⟩,⟨(R u27 Z945 27),(R u101 Z1998 101),(R u121 Z3036 121),(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1221 120),Z2349,Z3467⟩,⟨Z492,Z1514,(R u57 Z2490 57),Z3724⟩,⟨(R u15 Z748 15),Z1755,Z2797,(R (R Z3928 u36 36) u100 100)⟩,⟨(R Z1010 u28 28),(R u57 Z2076 57),(R u121 Z3132 121),Z4141⟩⟩,⟨⟨Z155,Z1288,Z2374,Z3563⟩,⟨(R u27 Z522 27),Z1542,Z2580,Z3780⟩,⟨Z795,(R u101 Z1891 101),Z2851,Z3959⟩,⟨(R u85 Z1066 85),Z2156,(R (R Z3210 u122 122) u128 128),(R u85 Z1066 85)⟩⟩,⟨⟨Z359,(R u27 Z1358 27),(R u15 Z2398 15),Z3617⟩,⟨Z597,(R u27 Z1566 27),(R Z2619 u59 59),Z3830⟩,⟨Z896,(R u101 Z1941 101),(R u57 Z2927 57),Z4042⟩,⟨(R u85 Z1109 85),Z2220,Z3319,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1188,Z2330,Z3433⟩,⟨Z472,(R u85 Z1478 85),Z2465,Z3691⟩,⟨Z690,Z1644,(R u124 (R u120 Z2691 120) 124),Z3886⟩,⟨(R Z959 u17 17),(R (R Z2034 u36 36) u56 56),(R (R u124 (R Z3099 u122 122) 124) u128 128),Z4116⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1226 120),Z2358,Z3508⟩,⟨Z498,Z1519,Z2541,Z3756⟩,⟨(R u15 Z779 15),Z1765,Z2823,Z3932⟩,⟨(R Z1015 u28 28),(R u121 Z2096 121),(R u121 Z3144 121),Z4153⟩⟩,⟨⟨Z175,(R (R Z1312 u28 28) u58 58),Z2382,Z3569⟩,⟨(R u27 (R u15 Z531 15) 27),Z1547,(R Z2589 u122 122),Z3787⟩,⟨Z816,(R u37 Z1906 37),(R u120 Z2892 120),(R (R Z4022 u36 36) u100 100)⟩,⟨(R u21 Z1078 21),(R Z2168 u122 122),(R (R Z3233 u59 59) u64 64),(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R u27 Z1366 27) u28 28) u59 59),Z2409,Z3632⟩,⟨Z615,(R u27 (R u15 Z1572 15) 27),Z2641,Z3840⟩,⟨Z901,(R u37 Z1960 37),(R u121 Z2936 121),(R (R Z4067 u36 36) u100 100)⟩,⟨Z1129,Z2253,Z3325,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1205 u56 56),Z2339,Z3439⟩,⟨Z476,Z1500,Z2474,Z3712⟩,⟨Z711,(R Z1656 u128 128),(R (R Z2776 u53 53) u56 56),Z3907⟩,⟨Z989,Z2052,(R (R u124 (R Z3104 u122 122) 124) u128 128),Z4124⟩⟩,⟨⟨(R u65 Z117 65),(R u57 (R u27 Z1239 27) 57),Z2365,Z3517⟩,⟨Z506,Z1530,Z2553,Z3762⟩,⟨(R u15 Z783 15),(R (R Z1788 u33 33) u36 36),(R u120 Z2837 120),Z3943⟩,⟨Z1040,(R Z2112 u97 97),(R (R Z3179 u58 58) u64 64),Z1040⟩⟩,⟨⟨Z288,Z1326,Z2387,Z3575⟩,⟨(R (R Z559 u79 79) u91 91),Z1557,Z2598,Z3795⟩,⟨Z820,(R u37 Z1911 37),(R (R u120 Z2907 120) u128 128),Z4026⟩,⟨(R u21 Z1085 21),(R (R Z2193 u44 44) u59 59),Z3257,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z434 65),(R u124 Z1433 124),Z2416,Z3641⟩,⟨(R u15 Z619 15),Z1606,Z2645,Z3866⟩,⟨Z927,(R u37 Z1970 37),(R u121 Z2940 121),Z4072⟩,⟨(R u21 Z1133 21),(R u124 Z2261 124),Z3333,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1157 85),(R u37 Z2278 37),Z3352⟩,⟨Z462,(R u124 Z1439 124),Z2435,Z3661⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1628 u28 28) u64 64),(R u120 Z2674 120),Z3876⟩,⟨(R u27 Z941 27),(R u101 Z1987 101),(R u124 (R u121 Z3026 121) 124),(R (R Z4105 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z1217 120),Z2345,Z3462⟩,⟨Z481,Z1511,(R Z2486 u128 128),Z3719⟩,⟨Z723,Z1732,(R u120 Z2794 120),Z3922⟩,⟨Z999,(R u57 Z2067 57),(R u57 Z3117 57),Z4134⟩⟩,⟨⟨Z141,(R u121 Z1268 121),Z2370,Z3528⟩,⟨(R u15 Z519 15),Z1539,(R Z2565 u58 58),Z3775⟩,⟨Z791,(R u37 Z1879 37),(R u120 Z2842 120),Z3952⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2141 u44 44) u58 58),(R (R Z3205 u122 122) u128 128),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R Z323 u5 5),(R Z1340 u122 122),(R u15 Z2392 15),Z3614⟩,⟨(R (R Z589 u28 28) u44 44),Z1562,(R Z2615 u59 59),Z3823⟩,⟨(R Z825 u79 79),(R u101 Z1936 101),(R u57 Z2924 57),(R (R Z4038 u36 36) u100 100)⟩,⟨(R u85 Z1106 85),Z2217,(R Z3262 u128 128),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1170 85),(R u101 Z2313 101),Z3412⟩,⟨Z469,(R u21 Z1452 21),(R (R Z2458 u44 44) u64 64),Z3668⟩,⟨Z681,(R (R Z1632 u28 28) u64 64),(R u124 Z2682 124),Z3882⟩,⟨Z946,(R u101 Z1999 101),(R u121 Z3037 121),(R (R Z4113 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z99 1),Z1222,Z2353,Z3488⟩,⟨Z495,Z1515,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3735⟩,⟨(R u15 Z749 15),(R (R Z1760 u97 97) u100 100),Z2799,Z3929⟩,⟨(R Z1011 u28 28),(R u57 Z2080 57),(R u121 Z3137 121),Z4146⟩⟩,⟨⟨Z158,Z1294,Z2375,Z3564⟩,⟨(R u27 (R u15 Z524 15) 27),Z1544,Z2583,Z3783⟩,⟨Z796,(R u101 Z1895 101),(R Z2858 u117 117),Z3960⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2164 u122 122),Z3211,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z400,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2399,Z3618⟩,⟨Z603,(R u15 Z1569 15),Z2630,Z3833⟩,⟨Z897,Z1957,(R u57 Z2928 57),Z4043⟩,⟨(R u85 Z1110 85),Z2221,Z3321,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1193,Z2333,Z3434⟩,⟨Z473,(R u85 Z1487 85),Z2466,Z3707⟩,⟨Z694,Z1649,Z2753,Z3901⟩,⟨Z969,(R u120 Z2045 120),(R (R u124 (R Z3100 u122 122) 124) u128 128),Z4117⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1228 120),Z2359,Z3509⟩,⟨Z501,Z1520,Z2542,Z3758⟩,⟨(R u15 Z780 15),Z1782,Z2824,Z3933⟩,⟨Z1020,(R u121 Z2100 121),(R Z3155 u117 117),Z4167⟩⟩,⟨⟨Z181,(R (R Z1314 u28 28) u58 58),Z2383,Z3570⟩,⟨(R u27 Z532 27),Z1553,(R Z2591 u122 122),Z3789⟩,⟨Z817,(R u37 Z1907 37),(R u120 Z2897 120),Z4023⟩,⟨(R u21 Z1080 21),(R Z2169 u122 122),(R (R Z3234 u59 59) u64 64),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z411 1),(R (R u27 Z1367 27) u59 59),Z2411,Z3635⟩,⟨Z616,Z1583,Z2642,Z3841⟩,⟨Z903,(R u37 Z1961 37),(R u121 Z2937 121),Z4068⟩,⟨(R u21 Z1130 21),(R u124 Z2255 124),Z3327,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1206 u56 56),Z2340,Z3449⟩,⟨Z477,Z1501,Z2479,Z3713⟩,⟨Z714,(R Z1657 u128 128),(R (R Z2777 u53 53) u56 56),Z3910⟩,⟨Z990,(R u120 Z2053 120),Z3105,Z4125⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1242 57),Z2366,Z3519⟩,⟨Z512,Z1533,Z2557,Z3763⟩,⟨(R u15 Z784 15),Z1808,(R u120 Z2838 120),Z3944⟩,⟨Z1041,Z2117,(R (R Z3180 u58 58) u64 64),Z1041⟩⟩,⟨⟨(R Z298 u69 69),(R Z1336 u122 122),Z2388,Z3577⟩,⟨(R (R Z564 u79 79) u91 91),(R u27 Z1558 27),Z2600,Z3810⟩,⟨Z821,(R u37 Z1912 37),(R (R u120 Z2909 120) u128 128),Z4027⟩,⟨(R u21 Z1086 21),(R (R Z2194 u44 44) u59 59),(R Z3258 u128 128),(R u21 Z1086 21)⟩⟩,⟨⟨(R u65 Z440 65),Z1434,Z2420,Z3642⟩,⟨(R u15 Z621 15),Z1608,Z2647,Z3868⟩,⟨(R Z930 u81 81),(R u37 Z1971 37),(R u121 Z2941 121),Z4077⟩,⟨(R u21 Z1142 21),Z2262,Z3337,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1166 85),(R u37 Z2287 37),Z3359⟩,⟨Z463,(R u124 Z1440 124),Z2439,Z3663⟩,⟨Z671,(R (R Z1629 u28 28) u64 64),(R u124 Z2675 124),Z3879⟩,⟨Z943,(R u101 Z1995 101),(R u124 (R u121 Z3027 121) 124),(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1218 120),Z2346,Z3463⟩,⟨Z484,Z1512,(R Z2487 u128 128),Z3721⟩,⟨(R u15 Z734 15),(R (R Z1734 u33 33) u36 36),(R u120 Z2795 120),Z3923⟩,⟨Z1001,(R u57 Z2070 57),(R u57 Z3118 57),Z4139⟩⟩,⟨⟨Z149,(R u121 Z1271 121),Z2371,Z3545⟩,⟨(R u27 Z520 27),Z1540,(R Z2567 u58 58),Z3776⟩,⟨Z793,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2849,Z3953⟩,⟨(R u85 Z1060 85),(R (R Z2143 u44 44) u58 58),(R (R Z3206 u122 122) u128 128),(R u85 Z1060 85)⟩⟩,⟨⟨Z332,(R u27 Z1352 27),Z2394,Z3615⟩,⟨(R (R Z590 u28 28) u44 44),(R u15 Z1563 15),(R Z2616 u59 59),Z3824⟩,⟨Z883,(R u101 Z1937 101),(R u57 Z2925 57),Z4039⟩,⟨(R u85 Z1107 85),Z2218,Z3317,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1182,Z2325,Z3417⟩,⟨Z470,(R u21 Z1455 21),(R (R Z2460 u44 44) u64 64),Z3670⟩,⟨Z683,Z1637,(R u124 (R u120 Z2684 120) 124),Z3883⟩,⟨(R u27 Z954 27),Z2011,(R u124 Z3088 124),Z4114⟩⟩,⟨⟨(R u1 Z100 1),(R u120 Z1223 120),Z2354,Z3500⟩,⟨Z496,Z1516,(R u121 Z2516 121),Z3742⟩,⟨Z777,(R (R Z1761 u97 97) u100 100),(R Z2804 u117 117),Z3930⟩,⟨(R Z1013 u28 28),(R u57 Z2083 57),(R u121 Z3138 121),Z4147⟩⟩,⟨⟨(R Z163 u36 36),(R (R Z1310 u28 28) u58 58),Z2377,Z3566⟩,⟨(R u27 Z528 27),Z1545,Z2586,Z3784⟩,⟨Z797,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2886 120),Z4017⟩,⟨Z1076,(R Z2166 u122 122),Z3227,Z1076⟩⟩,⟨⟨Z402,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u15 Z2401 15),Z3619⟩,⟨Z604,(R u27 (R u15 Z1570 15) 27),Z2636,Z3835⟩,⟨Z898,Z1958,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4048⟩,⟨(R u85 Z1111 85),Z2250,Z3322,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1194,Z2335,Z3436⟩,⟨Z474,(R u85 Z1488 85),Z2470,Z3708⟩,⟨Z697,(R Z1654 u128 128),Z2770,Z3903⟩,⟨(R (R Z983 u81 81) u91 91),(R u120 Z2047 120),(R (R u124 (R Z3101 u122 122) 124) u128 128),Z4122⟩⟩,⟨⟨(R u1 Z104 1),Z1229,Z2361,Z3512⟩,⟨Z504,Z1527,Z2545,Z3759⟩,⟨(R u15 Z781 15),Z1785,(R (R Z2829 u53 53) u56 56),Z3938⟩,⟨Z1037,(R u121 Z2102 121),Z3158,Z1037⟩⟩,⟨⟨Z261,Z1317,Z2385,Z3572⟩,⟨Z542,(R u27 Z1554 27),(R Z2593 u122 122),Z3792⟩,⟨Z818,(R u37 Z1908 37),(R u120 Z2898 120),Z4024⟩,⟨(R u21 Z1081 21),Z2170,(R (R Z3236 u59 59) u64 64),(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z421 1),Z1431,Z2413,Z3637⟩,⟨Z617,Z1588,Z2643,Z3854⟩,⟨(R Z906 u17 17),(R u37 Z1962 37),(R u121 Z2938 121),Z4070⟩,⟨(R u21 Z1131 21),Z2256,Z3328,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1213,Z2341,Z3452⟩,⟨Z478,Z1503,(R Z2482 u128 128),Z3715⟩,⟨Z719,(R Z1658 u128 128),(R u120 Z2790 120),Z3911⟩,⟨Z992,(R u120 Z2057 120),(R u57 Z3106 57),Z4126⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1245 57),Z2367,Z3521⟩,⟨(R u27 Z515 27),Z1536,Z2560,Z3764⟩,⟨(R u15 Z787 15),(R (R Z1813 u97 97) u100 100),(R u120 Z2839 120),Z3946⟩,⟨(R u21 Z1044 21),Z2135,(R (R Z3181 u58 58) u64 64),(R u21 Z1044 21)⟩⟩,⟨⟨Z300,(R Z1337 u122 122),(R u15 Z2389 15),Z3578⟩,⟨Z565,(R u27 (R u15 Z1559 15) 27),Z2601,Z3816⟩,⟨Z822,(R u37 Z1913 37),(R (R u120 Z2910 120) u128 128),Z4032⟩,⟨Z1102,(R (R Z2195 u44 44) u59 59),(R Z3259 u128 128),Z1102⟩⟩,⟨⟨(R u65 Z443 65),(R u124 Z1435 124),Z2425,Z3644⟩,⟨(R u15 Z622 15),Z1609,Z2651,Z3873⟩,⟨(R Z932 u81 81),(R u37 Z1972 37),(R u121 Z2942 121),Z4078⟩,⟨(R u21 Z1144 21),(R u124 Z2265 124),Z3339,(R u21 Z1144 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
