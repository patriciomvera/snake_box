import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2516781 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659019165736) (lf 57349) (lf 57349)) (lf 127005875364007) (lf 98531217785703672605851654) (lf 128108608430249)) (node (node (lf 40134926016521) (lf 13422592072) (lf 40134926016521) (lf 40134926016521)) (lf 7449468967) (lf 1695823) (lf 9445818463007429755056)) (node (lf 1237015) (lf 34088551858198) (lf 1810629) (lf 3309861)) (node (lf 423372451980984334) (lf 140200686117039) (lf 6510338127) (lf 9664225296))) (node (node (node (lf 1597575) (lf 15435874356) (lf 1597575) (lf 1597575)) (lf 97318121808009) (lf 360328107062231048) (lf 7584194637)) (node (node (lf 1155085) (lf 15772418144) (lf 1155085) (lf 1155085)) (lf 35737416622097) (lf 16040714439) (lf 7315628093)) (node (lf 10805764245) (lf 4094124083) (lf 122060287959190) (lf 3350935)) (node (lf 123705863938193) (lf 106115691389105) (lf 1008928926708973774) (lf 105563585773596))) (node (node (node (lf 13221568645) (lf 139650191573046) (lf 13221568645) (lf 13221568645)) (lf 1433773) (lf 647235) (lf 110620845065368920025317422)) (node (node (lf 95667176464518) (lf 139654083887216) (lf 95667176464518) (lf 95667176464518)) (lf 106114751783081) (lf 53331750395921) (lf 1153061708313116862)) (node (lf 10404369013426366930962) (lf 4362575917) (lf 6376087635) (lf 3178833)) (node (lf 55528357437477) (lf 9445602264933327044768) (lf 141302345474257) (lf 12214255651))) (node (node (node (lf 10134560903) (lf 15033172035) (lf 10134560903) (lf 10134560903)) (lf 7315365933) (lf 6241787981) (lf 62129856716849)) (node (lf 3422740499) (lf 3691421747) (lf 114912724066449) (lf 3293443)) (node (lf 88521223348365) (lf 4362592311) (lf 15101305051) (lf 3342701)) (node (lf 30239724216359) (lf 112713432342661) (lf 1892455) (lf 15435874339)))) (node (node (node (node (lf 155655) (lf 11275165736) (lf 155655) (lf 155655)) (lf 8486285992611741450374) (lf 118210990497927) (lf 128108541313192)) (node (node (lf 11342520455) (lf 131954818023496) (lf 11342520455) (lf 11342520455)) (lf 11879702695) (lf 5436465167) (lf 811091)) (node (lf 3691175943) (lf 855785096552431766) (lf 1761367) (lf 3309863)) (node (lf 6509830173) (lf 1144019871287689390) (lf 8523604059) (lf 123154966773776))) (node (node (node (lf 1089541) (lf 17046683700) (lf 1089541) (lf 1089541)) (lf 128105521225897) (lf 114912455614661) (lf 7315693613)) (node (node (lf 95117487743109) (lf 876644) (lf 95117487743109) (lf 95117487743109)) (lf 26941055115281) (lf 16040714383) (lf 67077457805372)) (node (lf 14563860617) (lf 104466222637210) (lf 14564384969) (lf 3293509)) (node (lf 15101075617) (lf 141300197744801) (lf 53332690051153) (lf 117658213859356))) (node (node (node (lf 11074183301) (lf 117660629778496) (lf 11074183301) (lf 11074183301)) (lf 1433763) (lf 1695949) (lf 132507192058063)) (node (lf 26940249612297) (lf 106114751766697) (lf 62128917192721) (lf 141304358772929)) (node (lf 119857237680274) (lf 4094074909) (lf 14832853147) (lf 3227987)) (node (lf 29140078338053) (lf 581699) (lf 9445746397716005191840) (lf 548899))) (node (node (node (lf 11208351879) (lf 15435874371) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 7315628109) (lf 62129789599792)) (node (lf 84672462880915) (lf 3691405331) (lf 132506252353737) (lf 3211529)) (node (lf 8117414155484147122316) (lf 8523358271) (lf 15101304989) (lf 3309935)) (node (lf 56627600613383) (lf 1630279) (lf 60480052543526) (lf 1335403)))) (node (node (node (node (lf 548883) (lf 12214255668) (lf 548883) (lf 548883)) (lf 22542605918217) (lf 7896134315035445444742) (lf 909419)) (node (node (lf 92918464454789) (lf 126458199326806) (lf 92918464454789) (lf 92918464454789)) (lf 12819226791) (lf 7449862223) (lf 1040507)) (node (lf 12282159251) (lf 104465886920854) (lf 51682885648454) (lf 3244331)) (node (lf 35736342732817) (lf 292768064666468384) (lf 8523604047) (lf 15771762704))) (node (node (node (lf 2483134469) (lf 109963377180726) (lf 2483134469) (lf 2483134469)) (lf 8560118005452542083208) (lf 114912455598217) (lf 1957999)) (node (node (lf 918828891648401540) (lf 15435915366) (lf 918828891648401540) (lf 918828891648401540)) (lf 62125695672337) (lf 62127843434569) (lf 69827176546398)) (node (lf 972865490509791368) (lf 4362575931) (lf 14564384969) (lf 3227975)) (node (lf 303139) (lf 106115288670369) (lf 53332622934048) (lf 10469859356))) (node (node (node (lf 1105927) (lf 12885778496) (lf 1105927) (lf 1105927)) (lf 1925307) (lf 1695939) (lf 140203773452495)) (node (lf 7674566190327676371080) (lf 132504104607917) (lf 123709085573321) (lf 141304291655872)) (node (lf 33537319477275) (lf 106115557073053) (lf 6510321755) (lf 3277149)) (node (lf 88255274378863047984037892) (lf 1630403) (lf 6913040483) (lf 13422362659))) (node (node (node (lf 13356032135) (lf 1597547) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 14832771277) (lf 141303419314385)) (node (lf 1243008891726479364) (lf 32988906012692) (lf 8855446076609906966728) (lf 3227925)) (node (lf 6375612443) (lf 4228309039) (lf 1826911) (lf 3219847)) (node (lf 88859811084653856798556166) (lf 56630687899719) (lf 130857454854342) (lf 17046683683)))) (node (node (node (node (lf 1335429) (lf 13422362676) (lf 1335429) (lf 1335429)) (lf 22542538801160) (lf 44535120453701) (lf 1958123)) (node (node (lf 11342585993) (lf 139652339056726) (lf 11342585993) (lf 11342585993)) (lf 1450033) (lf 14966989007) (lf 8523833403)) (node (lf 14429905047) (lf 12953526441) (lf 423386199232135190) (lf 3211569)) (node (lf 10805813393) (lf 35738154827808) (lf 140202833862871) (lf 10940022812))) (node (node (node (lf 2508919334607006007301) (lf 126456051843126) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 483373) (lf 7969930299079227113608) (lf 69826572574799)) (node (node (lf 1140973575) (lf 16107044971) (lf 1140973575) (lf 1140973575)) (lf 62126769446929) (lf 53331750395977) (lf 141304358756543)) (node (lf 972878685320413320) (lf 35738221977645) (lf 15101272265) (lf 3244363)) (node (lf 1351843) (lf 7121298999747529801888) (lf 123710025212065) (lf 11274616867))) (node (node (node (lf 2617434119) (lf 13422362691) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 1925339) (lf 9372022478413690945710)) (node (lf 7674638256168252833928) (lf 132503030800529) (lf 123709085573265) (lf 3195139)) (node (lf 51131384569877) (lf 35738356244535) (lf 53332555702301) (lf 3309923)) (node (lf 774711505958748292) (lf 55530236715013) (lf 59380406698052) (lf 15033172003))) (node (node (node (lf 40133315338247) (lf 17046683715) (lf 40133315338247) (lf 40133315338247)) (lf 3288719375) (lf 13758931085) (lf 9445818464107210014896)) (node (lf 10537312389) (lf 1499191) (lf 5839151123) (lf 3178789)) (node (lf 4228079639) (lf 106115691405495) (lf 53332690001999) (lf 92368640737296)) (node (lf 127005338443943) (lf 47834057990151) (lf 1071984270166769830) (lf 105564391079976))))) (node (node (node (node (node (lf 155653) (lf 123156577386536) (lf 155653) (lf 155653)) (lf 127005875298439) (lf 118211393167559) (lf 132506789159081)) (node (node (lf 9740061023700435124228) (lf 126457259802696) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4228243471) (lf 5436465223) (lf 1007715)) (node (lf 3691175955) (lf 30239925518358) (lf 14832672917) (lf 3326245)) (node (lf 423372451980951566) (lf 140200551866551) (lf 8523620447) (lf 13087408144))) (node (node (node (lf 1335443) (lf 876596) (lf 1335443) (lf 1335443)) (lf 101716168319113) (lf 40136872591368) (lf 7584194605)) (node (node (lf 15944059559941) (lf 131956428636256) (lf 15944059559941) (lf 15944059559941)) (lf 62126769446959) (lf 13893165199) (lf 8188166236)) (node (lf 10134659209) (lf 4501284810151336230938) (lf 118761685827734) (lf 3178821)) (node (lf 123708011454621) (lf 106115691389089) (lf 1144037465621479630) (lf 10469531676))) (node (node (node (lf 10000375941) (lf 12885450816) (lf 10000375941) (lf 10000375941)) (lf 1417379) (lf 745551) (lf 110621361578709332567638062)) (node (lf 113261375774854) (lf 132503030849705) (lf 62128917192777) (lf 140203706269886)) (node (lf 102814874558611) (lf 4362575901) (lf 6376087579) (lf 3244369)) (node (lf 29139809902597) (lf 9445602263833815416992) (lf 123709890896033) (lf 12215148598))) (node (node (node (lf 11208302727) (lf 15033983072) (lf 11208302727) (lf 11208302727)) (lf 11879686309) (lf 7315529805) (lf 62129722499121)) (node (lf 10134659219) (lf 3959857203) (lf 132506252353741) (lf 3326211)) (node (lf 6936696433977169445004) (lf 69823350956087) (lf 123709890977949) (lf 3211631)) (node (lf 56628003282983) (lf 13490495621) (lf 61029808365607) (lf 15436374118)))) (node (node (node (node (lf 286727) (lf 15771959336) (lf 286727) (lf 286727)) (lf 8486322024707295297670) (lf 127007083520135) (lf 131957033337000)) (node (node (lf 13490004103) (lf 139651399532616) (lf 13490004103) (lf 13490004103)) (lf 12819243183) (lf 6375989319) (lf 811059)) (node (lf 5838659591) (lf 104465954168998) (lf 52232641470535) (lf 3326247)) (node (lf 4362346513) (lf 1144019321196298414) (lf 69825364418639) (lf 9664495632))) (node (node (node (lf 1409359877) (lf 105565330604086) (lf 1409359877) (lf 1409359877)) (lf 6789194545579406164104) (lf 128106595147973) (lf 110016382146554406048989228)) (node (node (lf 112709673787525) (lf 1925220) (lf 112709673787525) (lf 112709673787525)) (lf 62125695672361) (lf 8781650092566125265038) (lf 7248511036)) (node (lf 12416458901) (lf 1548349) (lf 1777879) (lf 3342661)) (node (lf 123708011454609) (lf 106115557171361) (lf 53332690051105) (lf 123155772080156))) (node (node (node (lf 13221666949) (lf 123158187999296) (lf 13221666949) (lf 13221666949)) (lf 1532079) (lf 1679555) (lf 132507192058031)) (node (lf 44533509398537) (lf 97318390276241) (lf 101553310987325458780586000) (lf 141303419248833)) (node (lf 119859250954395) (lf 4094009373) (lf 14967070875) (lf 3277139)) (node (lf 55528894341157) (lf 680003) (lf 9445746397716005126304) (lf 1597475))) (node (node (node (lf 13355835527) (lf 15436636262) (lf 13355835527) (lf 13355835527)) (lf 12684992677) (lf 7315496973) (lf 62129655382064)) (node (lf 1220629) (lf 33538661834789) (lf 123709085524113) (lf 3293449)) (node (lf 8117414157133615890572) (lf 4228341815) (lf 123709890863261) (lf 3342703)) (node (lf 56628540203047) (lf 47834058006599) (lf 56631426072614) (lf 1925283)))) (node (node (node (node (lf 9518817198302440767492) (lf 12885426228) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663433) (lf 8486430125394151096454) (lf 876643)) (node (node (lf 11342520453) (lf 14362173526) (lf 11342520453) (lf 11342520453)) (lf 16040452263) (lf 7449731087) (lf 1007707)) (node (lf 14429642899) (lf 106115288719529) (lf 51682885648406) (lf 3309867)) (node (lf 53328528777233) (lf 35738289143856) (lf 123710025195735) (lf 131951059927056))) (node (node (node (lf 2483200005) (lf 117659958689846) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123400) (lf 119310502109321) (lf 69826572574823)) (node (node (lf 918828892453732493) (lf 15772467302) (lf 918828892453732493) (lf 918828892453732493)) (lf 35737416572945) (lf 44535523123217) (lf 69827176546366)) (node (lf 972878685320429716) (lf 33539064504349) (lf 15101272265) (lf 3293511)) (node (lf 319523) (lf 141300197695665) (lf 436900847076114464) (lf 15771861020))) (node (node (node (lf 1543577607) (lf 15772155968) (lf 1543577607) (lf 1543577607)) (lf 1053944579064430754) (lf 1794255) (lf 140203773452463)) (node (lf 7674638247921714299016) (lf 132503030833297) (lf 132505178595529) (lf 141303352131776)) (node (lf 33537319477269) (lf 105565801365676) (lf 53332555816989) (lf 3342685)) (node (lf 88255274414894044026257412) (lf 1613893) (lf 106993846205060452603936802) (lf 13423108168))) (node (node (node (lf 7305658333200028598407) (lf 1925315) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 15906513101) (lf 141303419314353)) (node (lf 10537312403) (lf 29140413874196) (lf 8855378520966094717072) (lf 3277077)) (node (lf 4228128791) (lf 69823216672815) (lf 53332690034775) (lf 85771570872336)) (node (lf 88859811120685952352403462) (lf 47833655336967) (lf 130857454854310) (lf 17046986878)))) (node (node (node (node (lf 1597573) (lf 14362001460) (lf 1597573) (lf 1597573)) (lf 26391030841352) (lf 44535120453641) (lf 1941613)) (node (node (lf 13490069641) (lf 15033204832) (lf 13490069641) (lf 13490069641)) (lf 35737416622121) (lf 16040730831) (lf 8255283293)) (node (lf 118209782145171) (lf 105565532897448) (lf 122609976533143) (lf 3244337)) (node (lf 12953329821) (lf 106115691421881) (lf 140202833862863) (lf 92369446043676))) (node (node (node (lf 9463472261) (lf 12214689846) (lf 9463472261) (lf 9463472261)) (lf 385059) (lf 8560262138234951729288) (lf 69826572574767)) (node (node (lf 5301739535) (lf 16108052592) (lf 5301739535) (lf 5301739535)) (lf 91880723694654925561987088) (lf 62127843418185) (lf 140754603065566)) (node (lf 1269787) (lf 35738221977629) (lf 1794139) (lf 3260747)) (node (lf 1368227) (lf 9445602264933595545776) (lf 141302345490641) (lf 11275624488))) (node (node (node (lf 4764917767) (lf 13423370312) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 1053962173398220994) (lf 1974385)) (node (lf 1204243) (lf 132504104607889) (lf 132505178595473) (lf 3227907)) (node (lf 2213753419977885646860) (lf 4362592315) (lf 6510321693) (lf 3342691)) (node (lf 92370051022980) (lf 11953832472922519257092) (lf 59380406698020) (lf 15033720928))) (node (node (node (lf 40134925950983) (lf 17047249022) (lf 40134925950983) (lf 40134925950983)) (lf 7449485359) (lf 15906611405) (lf 8892402629997261095088)) (node (lf 1286293) (lf 34638307680295) (lf 12470404365078690807826) (lf 3195173)) (node (lf 6375858203) (lf 140200686117051) (lf 69825498701911) (lf 9664102416)) (node (lf 100616656707719) (lf 56630151012359) (lf 130857387475110) (lf 11274838056))))) (node (node (node (node (node (lf 286725) (lf 11275108392) (lf 286725) (lf 286725)) (lf 6715398561535624495238) (lf 127007486189767) (lf 131957033582792)) (node (node (lf 9740205138888510980100) (lf 13422649416) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7449600047) (lf 6376005711) (lf 1007699)) (node (lf 5838659603) (lf 34088551759894) (lf 1810581) (lf 3211559)) (node (lf 1318945) (lf 140200551833775) (lf 69825364451415) (lf 109960827043856))) (node (node (node (lf 1597587) (lf 1925172) (lf 1597587) (lf 1597587)) (lf 128105521160357) (lf 43985364631560) (lf 62129722466349)) (node (node (lf 42333143965709) (lf 139653010145376) (lf 42333143965709) (lf 42333143965709)) (lf 62125695688721) (lf 16040845519) (lf 8188166204)) (node (lf 10805764233) (lf 12819341499) (lf 122060220711062) (lf 3227973)) (node (lf 12953329809) (lf 141300197744825) (lf 1144036915530088654) (lf 13087506460))) (node (node (node (lf 11074117765) (lf 13087801408) (lf 11074117765) (lf 11074117765)) (lf 1532077) (lf 876635) (lf 110621361574202983892762670)) (node (lf 1187857) (lf 106114751783057) (lf 53331750363153) (lf 141304358904033)) (node (lf 120407060603027) (lf 33538661785629) (lf 4501428942933745877018) (lf 3293521)) (node (lf 55528894308389) (lf 1597507) (lf 9445746397716005191888) (lf 12885426211))) (node (node (node (lf 13355786375) (lf 819267) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 6241755205) (lf 62129789829200)) (node (lf 10403094675) (lf 3557187603) (lf 123709085556881) (lf 3350935)) (node (lf 8117288054694580748428) (lf 4362592303) (lf 14832853149) (lf 3244399)) (node (lf 30239321546759) (lf 13758931077) (lf 61029808136231) (lf 876579)))) (node (node (node (node (lf 548871) (lf 131952670539816) (lf 548871) (lf 548871)) (lf 1384489) (lf 127008023109831) (lf 1925227)) (node (node (lf 110512261111943) (lf 123159664394326) (lf 110512261111943) (lf 110512261111943)) (lf 11879702671) (lf 7449731143) (lf 679987)) (node (lf 5838921751) (lf 104465954168982) (lf 52232641470487) (lf 3162411)) (node (lf 6509830161) (lf 1581121) (lf 6376054863) (lf 126453501706256))) (node (node (node (lf 2483101701) (lf 12214362166) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034123428) (lf 110514274869385) (lf 132507057627309)) (node (node (lf 95118293082253) (lf 16107044964) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605713) (lf 1712209) (lf 2089087)) (node (lf 14564139145) (lf 35738222026805) (lf 123709622509769) (lf 3162439)) (node (lf 1008911880453062800) (lf 141300197728441) (lf 53332555735073) (lf 10469802012))) (node (node (node (lf 13221798021) (lf 12885721152) (lf 13221798021) (lf 13221798021)) (lf 1925295) (lf 1794253) (lf 140203907735759)) (node (lf 2951623176328392572936) (lf 132503030833321) (lf 101553901283135817486237712) (lf 141304291786976)) (node (lf 119859250946194) (lf 95507501207548606221221916) (lf 122060556427418) (lf 3293523)) (node (lf 55528894275589) (lf 811075) (lf 9445746397715736690848) (lf 1335363))) (node (node (node (lf 11208417415) (lf 876611) (lf 11208417415) (lf 11208417415)) (lf 11611185293) (lf 3984911095072614285324) (lf 132507192107241)) (node (lf 29139004465171) (lf 29140480991253) (lf 132505178546321) (lf 3211535)) (node (lf 2214813719) (lf 69823216705591) (lf 14832738461) (lf 3252619)) (node (lf 56628540137479) (lf 56630151028807) (lf 60480052314150) (lf 16107044899)))) (node (node (node (node (lf 1106053) (lf 548916) (lf 1106053) (lf 1106053)) (lf 26940786647049) (lf 8486466157489704943750) (lf 1007723)) (node (node (lf 13490004101) (lf 15772336214) (lf 13490004101) (lf 13490004101)) (lf 16040583343) (lf 4058707078566841466894) (lf 1007675)) (node (lf 12282159239) (lf 12953526455) (lf 47834259308566) (lf 3326251)) (node (lf 53330676293661) (lf 35738289143840) (lf 140202833862875) (lf 139647641436176))) (node (node (node (lf 4630683653) (lf 123157516910646) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034107016) (lf 128106595131529) (lf 62129856897103)) (node (node (lf 918828892453707908) (lf 131956831289446) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446953) (lf 62128917192783) (lf 69827176415294)) (node (lf 972878684649324680) (lf 4094124085) (lf 1843417) (lf 3162443)) (node (lf 417827) (lf 141300197695649) (lf 53332622835744) (lf 131951865233436))) (node (node (node (lf 2617319431) (lf 131954281152576) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 1925327) (lf 8855513644349823500462)) (node (lf 7674638256168252850316) (lf 106114751733905) (lf 114912858284177) (lf 3162371)) (node (lf 51129505521685) (lf 103916332482716) (lf 6241869853) (lf 3318163)) (node (lf 95119098552453) (lf 55530505183301) (lf 59930162520101) (lf 14362001443))) (node (node (node (lf 1122313) (lf 16107044931) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 14832738501) (lf 132506789224625)) (node (lf 1220755) (lf 270245118056103956) (lf 8855446076609906966672) (lf 3326229)) (node (lf 6375612439) (lf 8523341879) (lf 69825498701915) (lf 9663963152)) (node (lf 100617059377319) (lf 56629748359175) (lf 1071984270166769830) (lf 11274715176)))) (node (node (node (node (lf 1204359) (lf 15033172020) (lf 1204359) (lf 1204359)) (lf 26391030824968) (lf 44535120437257) (lf 7584194661)) (node (node (lf 13490266249) (lf 126458870415456) (lf 13490266249) (lf 13490266249)) (lf 26941189333009) (lf 14027448463) (lf 8255283261)) (node (lf 118209782145159) (lf 1531963) (lf 122060287959238) (lf 3260721)) (node (lf 15100813469) (lf 106115691421873) (lf 140202699612375) (lf 10469408796))) (node (node (node (lf 10000343173) (lf 15772074038) (lf 10000343173) (lf 10000343173)) (lf 876591) (lf 8560262142083443769480) (lf 69826438291535)) (node (node (lf 9961593105863934074886) (lf 17046683755) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 91882494582086001678942224) (lf 44535388905489) (lf 140754603065534)) (node (lf 3959660571) (lf 4362575925) (lf 6376104027) (lf 3293515)) (node (lf 1351717) (lf 9445602264933595545760) (lf 123710025113761) (lf 426019))) (node (node (node (lf 4765048839) (lf 14362001475) (lf 4765048839) (lf 4765048839)) (lf 4094009381) (lf 1679437) (lf 62129856946257)) (node (lf 1543675923) (lf 8855234388183685070992) (lf 123709085556937) (lf 3252619)) (node (lf 3394471143134332141580) (lf 69823350956091) (lf 6241755165) (lf 3178861)) (node (lf 94569074278532) (lf 11953940561512599404548) (lf 55531914428452) (lf 819235))) (node (node (node (lf 40133315338245) (lf 117661166649416) (lf 40133315338245) (lf 40133315338245)) (lf 4228243495) (lf 14832738445) (lf 9445818464107209818288)) (node (lf 1220741) (lf 34638307581975) (lf 1810649) (lf 3227941)) (node (lf 6375858199) (lf 106115691372719) (lf 6510338135) (lf 100065222246416)) (node (lf 127005875314855) (lf 56630687883271) (lf 132506789404873) (lf 13087604776))))) (node (node (node (node (node (lf 548869) (lf 126455112319016) (lf 548869) (lf 548869)) (lf 8486322024707362447522) (lf 127008023060679) (lf 131957033582760)) (node (node (lf 9731907719) (lf 15772221512) (lf 9731907719) (lf 9731907719)) (lf 4058562945784431820814) (lf 7449747535) (lf 1007667)) (node (lf 47832446984211) (lf 105015777091735) (lf 120960776175764) (lf 3227943)) (node (lf 4362346525) (lf 864796144299327662) (lf 6376087639) (lf 117657408552976))) (node (node (node (lf 873787397950718084) (lf 16107044916) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104447385737) (lf 43985364615176) (lf 7315693645)) (node (node (lf 86321394720901) (lf 15435874404) (lf 86321394720901) (lf 86321394720901)) (lf 35737416605737) (lf 14966972559) (lf 8188035132)) (node (lf 12416458903) (lf 12685107355) (lf 15101272279) (lf 3260741)) (node (lf 15100813457) (lf 106115691323553) (lf 1843297) (lf 109961632350236))) (node (node (node (lf 13221601413) (lf 109964048269376) (lf 13221601413) (lf 13221601413)) (lf 1925293) (lf 12175328519692063703106) (lf 140203907735783)) (node (lf 44533509398543) (lf 132504104607919) (lf 62127843385361) (lf 141304358904001)) (node (lf 120409073885339) (lf 4094074925) (lf 14967087323) (lf 3162451)) (node (lf 55528088969221) (lf 565315) (lf 8302034753247350751392) (lf 12886237248))) (node (node (node (lf 10134610055) (lf 1597540) (lf 10134610055) (lf 10134610055)) (lf 11879686285) (lf 7315497029) (lf 62129789829168)) (node (lf 10403111059) (lf 3959873587) (lf 132505178579089) (lf 3178761)) (node (lf 8117414157133615939732) (lf 69823350956079) (lf 15101305037) (lf 3285391)) (node (lf 56628540153895) (lf 918844288368394372) (lf 60480052543558) (lf 1925155)))) (node (node (node (node (lf 286739) (lf 139649252048936) (lf 286739) (lf 286739)) (lf 26940786663461) (lf 127008023044231) (lf 893035)) (node (node (lf 9731907717) (lf 14362116182) (lf 9731907717) (lf 9731907717)) (lf 16040468655) (lf 5302181903) (lf 67076786634802)) (node (lf 47832446984199) (lf 101167352037526) (lf 47834326425623) (lf 3195179)) (node (lf 6510092321) (lf 35738356260913) (lf 8523604055) (lf 9664552976))) (node (node (node (lf 4630585349) (lf 13087719478) (lf 4630585349) (lf 4630585349)) (lf 8560081976655523119240) (lf 128106595147913) (lf 130307833036972)) (node (node (lf 112710479126669) (lf 17046683748) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446957) (lf 53331750412361) (lf 69826438225983)) (node (lf 828750302433935496) (lf 35738222026781) (lf 15101272279) (lf 3211591)) (node (lf 1335331) (lf 106115557105825) (lf 53332622934096) (lf 126454307012636))) (node (node (node (lf 7231862348606289805445) (lf 126456722931776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532067) (lf 1925325) (lf 140203907735727)) (node (lf 6493974569610265067656) (lf 106114751766673) (lf 101553901350691461298487312) (lf 141304291786944)) (node (lf 1286173) (lf 106115557187741) (lf 1810525) (lf 3178845)) (node (lf 88253503491431971867082756) (lf 1614019) (lf 9445746396616225063072) (lf 1597603))) (node (node (node (lf 13355901063) (lf 1925187) (lf 13355901063) (lf 13355901063)) (lf 15906218149) (lf 14027432133) (lf 132507191877809)) (node (lf 29139004465157) (lf 32988906012708) (lf 132506252353681) (lf 3178773)) (node (lf 4228128795) (lf 8523341883) (lf 1008927827197264028) (lf 3187075)) (node (lf 88858040197222780681601030) (lf 43435608825863) (lf 131407277777095) (lf 16107462768)))) (node (node (node (node (lf 1204357) (lf 1597492) (lf 1204357) (lf 1204357)) (lf 26391030841380) (lf 1646665) (lf 1941739)) (node (node (lf 110512261111941) (lf 131955757547606) (lf 110512261111941) (lf 110512261111941)) (lf 8781505959783715618958) (lf 14027448519) (lf 8523833435)) (node (lf 14429642887) (lf 12416639145) (lf 51682885550102) (lf 3178801)) (node (lf 53330676293649) (lf 35738289045536) (lf 123710025162959) (lf 10469269532))) (node (node (node (lf 4630814725) (lf 12214632502) (lf 4630814725) (lf 4630814725)) (lf 368675) (lf 8560262142083443769540) (lf 62129856897071)) (node (node (lf 1171471) (lf 139653412798566) (lf 1171471) (lf 1171471)) (lf 62125695639569) (lf 53331750412305) (lf 69826371108926)) (node (lf 972878685320429704) (lf 4094124061) (lf 1777865) (lf 3195211)) (node (lf 811043) (lf 141300197630113) (lf 53332488618016) (lf 139648446742556))) (node (node (node (lf 4764803079) (lf 139650862661696) (lf 4764803079) (lf 4764803079)) (lf 3288703013) (lf 1794243) (lf 9372026984762365821102)) (node (lf 7674638256168252850312) (lf 132504104607913) (lf 132506252353743) (lf 3187075)) (node (lf 51131384602653) (lf 1564735) (lf 6510321741) (lf 3228003)) (node (lf 94569275629730) (lf 42336097181701) (lf 59930162274341) (lf 14362632278))) (node (node (node (lf 22541129293831) (lf 16107724912) (lf 22541129293831) (lf 22541129293831)) (lf 4228259887) (lf 15906480325) (lf 9445818464107210014928)) (node (lf 10537312403) (lf 32988905898004) (lf 6107619411) (lf 3293467)) (node (lf 6375858209) (lf 8523341871) (lf 6510338139) (lf 10939924496)) (node (lf 96218610196615) (lf 56630687948871) (lf 127558852591782) (lf 100066832859176)))) (node (node (node (node (lf 1335431) (lf 819252) (lf 1335431) (lf 1335431)) (lf 92919941079177) (lf 43985364631620) (lf 62129722662989)) (node (node (lf 7379454313395251101828) (lf 15033262176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62125695688745) (lf 14966972615) (lf 8255152189)) (node (lf 963870385950048390) (lf 4228358203) (lf 999917878962077846) (lf 3178813)) (node (lf 106113677893777) (lf 141300197744829) (lf 140202699579599) (lf 100066027552796))) (node (node (node (lf 11074084997) (lf 131953610063926) (lf 11074084997) (lf 11074084997)) (lf 10994736881380318609442) (lf 8560262142083443753096) (lf 69826438291503)) (node (node (lf 113809185431687) (lf 17047576702) (lf 113809185431687) (lf 113809185431687)) (lf 91882494649641645491191824) (lf 62128917192781) (lf 140754602934462)) (node (lf 6107144219) (lf 35738221912093) (lf 6241869907) (lf 3342667)) (node (lf 29140078370853) (lf 9445602264933595480224) (lf 141302345490593) (lf 1335348))) (node (node (node (lf 9597689991) (lf 14362894422) (lf 9597689991) (lf 9597689991)) (lf 7315234853) (lf 5436448837) (lf 62129856946225)) (node (lf 5570207763) (lf 8855301943827497320592) (lf 132505178579145) (lf 3260675)) (node (lf 88521223397517) (lf 35738356211759) (lf 12839366271999406604316) (lf 3309933)) (node (lf 1368103) (lf 13758963909) (lf 59380406452260) (lf 1335396))) (node (node (node (lf 40134925950981) (lf 123158724870216) (lf 40134925950981) (lf 40134925950981)) (lf 3154436111) (lf 8707854109071898083468) (lf 9445818464106941382832)) (node (lf 10537312389) (lf 34088551858214) (lf 14564237461) (lf 3260709)) (node (lf 279240770828025870) (lf 140200686117047) (lf 69825498701903) (lf 105562780467216)) (node (lf 127004935774343) (lf 98530627489893313900199942) (lf 132506789404841) (lf 109962437656616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x61c461c3610729 0x231e1f88510918b 0x23261fb85790a21 0xdd4465c6910d69) (w 0xdec1c08252919b 0x234636485ce919f 0x1472469c4790161 0x1a2c18148d58b3e)) (q (w 0xfc428b48d78bd6 0x236e2c188cc91b3 0xbfa46ec5570b61 0x74411f837303c2) (w 0x1b5c36e86f90e22 0x1be600986d50db6 0x53246fc6330d65 0x23860b2816b064e))) (q (q (w 0xc02471c68d0a25 0x239e08688e585c2 0x1452474c6910d4d 0x100c28f48eb821a) (w 0x17442f348ed8b2e 0x23c629b881891df 0x200a479c7710e6d 0x1b242e448f58a6a)) (q (w 0x14d429b887e91ef 0x1ce204807291f3 0x211a47dc6470d79 0xc5c41548fd8a6e) (w 0xc643fb48ff8ff2 0x17da47fc8ff062a 0x101c291490183fa 0x241634286b09207)))) (q (q (q (w 0x14e445249078a22 0x14dc41849099116 0x24361b186b49217 0xbfa487c2c904a5) (w 0x141a13fc28304fe 0x13a42e7428387be 0x244e17082f29223 0x245640983190fe9)) (q (w 0x111c38987550e79 0x7ec1874917847e 0x123c24989069233 0x124e2048026891f) (w 0x1c52483c3570619 0x4c238ac23f0dca 0x66c409491b81f6 0x247e34585dc923b))) (q (q (w 0x1e72490c357072d 0xc5c408492381f6 0x11bc21e49258fea 0x98c12949278876) (w 0x15b407b85069253 0x7d4184492b87be 0x24be1c18252925b 0x24c640e81a91025)) (q (w 0x2122249c3d10925 0x1f6a499c88d0352 0x66c42549358352 0x6ec1184937833a) (w 0x67409849398372 0x24f634b86b49277 0x173a389c713047d 0x18cc35b493f8a9e))))) (q (q (q (q (w 0xc94148838a9283 0x25162a485c89287 0xc3a4a3c4a10cb1 0x11d422d494983fa) (w 0x17342e7849f0a8e 0x25360a2854c9297 0x1f0a4a7c2d70781 0x9a4a8c1bb061e)) (q (w 0x8ca4a9c1150222 0x21024aac60305ae 0x21f24a9c87b12a6 0x1a9a4abc40d080a) (w 0x256e2ad89598692 0x4c24aec56d0505 0xd841c9495f8136 0x258e1b182fe92c3))) (q (q (w 0x1c324b2c0f90271 0x3c411f86ef0ede 0x25a61a482ee92cf 0x23ce22388f30ec5) (w 0xda41cb496b8c82 0x1b6a4b7c18f12db 0x25c600987110eda 0x1ce24b9c2e105dd)) (q (w 0x1a0c2ed49758eda 0x25e619586a492ef 0xbfa4bdc57b0a21 0x7142ee497d85c2) (w 0x1b8e37286e292ff 0x25f2372c1c5042d 0xde41de498186c6 0x20dc30e883e9307)))) (q (q (q (w 0x19fc1348676930b 0x262633b862f130f 0x1a924c5c33d0731 0x13242da498d8c46) (w 0x1b7436d8012931f 0xa4414483ba8db7 0x19fc239862e8dbb 0x187444449918cf2)) (q (w 0x1c543b549939102 0x265e23386a2932b 0x10924ccc1f904a5 0x25c411f499b8986) (w 0x2676261841e92e3 0xbfa388c711047d 0xd5c361499f8d16 0x268e34185d89343))) (q (q (w 0x1e5239cc739088d 0x13243c249a5898a 0x1a1c35a49a78986 0x1b5c36a80129353) (w 0xa6419583b88dab 0x26ae1bf86bc8daf 0xc124d6c5710b61 0xd744ca49af86c2)) (q (w 0x1ac435a82850c82 0x26ce17083029363 0x8624dac68d0a29 0x15c429049b7838a) (w 0x26ee05680d49373 0xbc44dec6870d4d 0x27060808302937f 0x1fe24e1c2d301a9)))))) (q (q (q (q (q (w 0xbc24e2c82b03fa 0x23c06849c78d0e 0x272e1b0897c9393 0x4e43ca8099101d) (w 0x273e0c485b0939b 0x1a924e8c61d0d45 0x27224e9c623068e 0xc9c1a949c9814e)) (q (w 0x275e159839893ab 0x14424ecc3490f41 0xf4c28349db8d0a 0x277e24b85c693bb) (w 0x163c4f0c3690d69 0xbcc34585da93c7 0x19fc239867893cb 0x27a60c280d893cf))) (q (q (w 0x27ae1f8858f0a2d 0x14544f6c6890bcd 0xf0c16788ce93df 0x18cc35849f1877a) (w 0x4f409f891693e7 0x10ec2748606827f 0x5aa4fac52d0872 0x194c12949f7815a)) (q (w 0xa3c13282dc93f3 0x147216ec3c1077a 0x68c1aa49fb8b2e 0x164c28e49fd8782) (w 0x280608d852293ff 0x280e1bf85990d7d 0x28161a7835104a5 0x58c0b585630299)))) (q (q (q (w 0x281e0d183c304ce 0xc3a504c5d10bd1 0x245a505c06f00e2 0x17aa506c63d0c7e) (w 0xa441044a0f8d12 0x284e03181369423 0xc3c1868a0b1421 0x2332508c1190a46)) (q (w 0xdf45024a158b1e 0x260a50bc3c10786 0xb441638253140a 0x1a0c2f34983942e) (w 0x286e26e85ce9433 0x1732354c6290d51 0x1a443584a1d8ae2 0x288626b85cc943f))) (q (q (w 0x2542354c34b0d51 0x284650889518232 0x288e26b85970b99 0x28962c985630b91) (w 0x82249fc4ad127d 0xc340dd8289022a 0x2544b24a278616 0x28ae30e86a49453)) (q (w 0x4ca516c3571195 0x141a517c137007a 0x1042834a318a9e 0xdf416882529467) (w 0x28d61de83c306f2 0x94a51bca0f0a29 0xdfc1854a3986f2 0x28f629385209477))))) (q (q (q (q (w 0x4da501c6c91405 0x28fe03680630a6a 0x24a2520c58f1195 0xe2c1dc49298516) (w 0x291626384269487 0x233c1e0828f0d79 0x1b8e3718012851f 0xef2523c081084d)) (q (w 0x20fa524c32b06ae 0xe144974a4b821a 0x24be149830a870b 0x47a526c5990a41) (w 0xc22527c017002a 0x199a528c1df06ae 0x18c43614a538c66 0xad4159879294ab))) (q (q (w 0x29661ab830a94af 0x17aa52dc4c70cd5 0x297e1f88a5d8ba2 0x298627485fd0879) (w 0x298e44482b70f09 0x299645682b70f15 0xd524a8c2f912a1 0x2152533c2410496)) (q (w 0x278a534c77f056e 0x1a443594a6b8d22 0x29be2058a6094db 0x25d622389750e49) (w 0x29c6022826d03b1 0x29c2469c04711a5 0x6ec1034a718372 0x196630c8658840f)))) (q (q (q (w 0x195220ac3d10829 0xf4420946558c32 0x10461e884108827 0x23b21f3c3cf07cd) (w 0x6ec10248ed8a5a 0x82e0dd820a840b 0x195a104c1bb0411 0x185c31746578c32)) (q (w 0x7660dc81d88c5f 0x7720edc1b903b5 0x6e40eb41dd8372 0x251e30c894683af) (w 0x18aa494c1b91251 0x6cc0f7462b8c1e 0x7ce0d981f283df 0x13ea0f8c1b303e1))) (q (q (w 0xf1c1ee44fb8796 0xffe1e483fe87bb 0x73a200c3c90801 0x184432141cf8362) (w 0xf6e1e383da8c87 0x1902322c6110c89 0x184c2e946418c22 0x7460d881d08ba7)) (q (w 0x254a0e9c1b103a5 0x6644e449538fe6 0x26be08689ae9393 0x123a4a5c3cf1295) (w 0x156c4e7448f8b16 0x28363088a0c94e7 0x2842503c245140d 0x6c437c4a1185f2))))))) (q (q (q (q (q (q (w 0x1b8637080128df3 0x4a36cc6d90025 0x1c3411f40138dbe 0x8fe387823e8dbf) (w 0x111a386c735088d 0x1cec223470f8e6e 0x1cde39e84468e6b 0x13ea223c73f088d)) (q (w 0x1d2427d473b8e9a 0x1cfe3a584fa8e7b 0x174a27dc74709f5 0x1d6c2e947478eae) (w 0x174e3ac85d28e93 0x1b7a396c76f0e59 0x1dbc38646df8ede 0x13ee3b784fa8e1b))) (q (q (w 0x1b6237dc7710df5 0x1dc411f46d98ee2 0x1c3e3b8870e847f 0x1bf2378c76d0de1) (w 0x1db438346fd8eda 0x1c963b687248e0f 0x1cf2398c76d0e61 0x1db43a3473d8eda)) (q (w 0x1bfe3b386fe8e8f 0x1c72393c7670e4d 0x1d9c009471d8ece 0x1cd63b387348027) (w 0x1bda375c7550dd5 0x1d5439446f78eaa 0x1cce3aa87328e53 0x1b823a2c7550e89)))) (q (q (q (w 0x1d5439b46e18eaa 0x1cee3aa873a8e6f 0x1c2a381c7210e05 0x1c8437a470b8e42) (w 0x1c8643980268deb 0x9a228c451004d 0x1f2c01343cf879e 0x1d3643880268e97)) (q (w 0x9a1e2c3c5004d 0x112c01343d187a2 0x115e22b80268897 0x9a3aac7fd004d) (w 0x216c013475790ce 0x1d6e42280268eb3 0x9a3b3c87b004d 0x217c013476d90ee))) (q (q (w 0x1dc641780268edf 0x9a3e5c86b004d 0x205c01347fd90c6 0x1e0e3c18026902f) (w 0x116a013c7a5004d 0x1f3c22d4025804a 0x6e00d845a8f4b 0x1e92010c02108b5)) (q (w 0x1fac390445b8fd6 0x1d2e0d7874a8e43 0xf123a6c7e90e99 0x6dc3a443c58f9a) (w 0x174e0db85d28e93 0x1d523a3c1b70e8d 0x1f7c3ab47558f76 0x1d663e987588eaf))))) (q (q (q (q (w 0x1d9a3adc7c70eb5 0x1fbc3b647678fe6 0x1dbe3eb876e8edb 0x1f2a3b8c7c30ee1) (w 0x1f6c3fe47a58fc6 0x1f3e3df88168f97 0x9a3bbc7770f05 0xd4450340278f32)) (q (w 0x1ff60e289e48f07 0x205e08a81110eb5 0x177a417c36111cd 0x247c1774845838a) (w 0x22c537485b838a 0xb94171897090bf 0xbdc17881c310c7 0x45408883ce90cf))) (q (q (w 0x21c6086830090d7 0x166c010487386c2 0xa2c16f48778b2a 0x21ee13181dc85bf) (w 0xbc2503c37511cd 0xe141864a6f85c2 0x29de1b4839494eb 0x1d5253cc33b0731)) (q (w 0x296a53dc0f501fa 0x180c21e4a7d8c3a 0xcec53b4a7f89d2 0x20641f888209503) (w 0x17fc32386789507 0x13e41f986da950b 0x11b2543c5130a2e 0x15741ea80a5097a)))) (q (q (q (w 0x161c39b40a58c4e 0x18cc410446d8b1a 0xd844204a89904e 0xae41cb4a8b86d2) (w 0x21ac1e8843a951b 0x1e72547c111022a 0x1712548c33d0686 0x20c2549c59b09ae)) (q (w 0xe0c4944a9586c2 0x17fc11982310616 0x4443aa4a9783fa 0xd0c4624a99822a) (w 0x45408887ce9537 0x2a7e0e282ee953b 0x28e2550c3810781 0xf0c1de82c5059e))) (q (q (w 0x28ac3438a9e9473 0x176c34186a29547 0x2a9e2618426954b 0x2aa60f181e912e1) (w 0x2aae16782c504a5 0x24f2556c3570771 0x12fc223493d8aea 0x79c5044aaf896a)) (q (w 0x2ace2bb85b09563 0x199a55ac2b50731 0x85a55bc60f0c22 0x1e7a55cc1b30362) (w 0x17ea55dc77d033e 0xba41804abd880e 0x2b063468300957f 0x17aa561c4790169)))))) (q (q (q (q (q (w 0x160c35b4ac583ce 0x100c46a4ac786ea 0x2b2e31985e69593 0x6c01080250eb5) (w 0x2b3e0f28302959b 0x22fc00d80210ecd 0x2b4e1b786b495a3 0x2b5630786110cc9)) (q (w 0x6c40db85db0fb9 0x2b6630e85d895af 0x2b6e1e383cd10ca 0x2b7630786150d49) (w 0xd3256fc6911455 0xdfc366434d8e3e 0x1b0a38fc3c30772 0x11c1f34ae186fe))) (q (q (w 0x18543514ae388f2 0x2b9e173868e95cb 0xcdc574c6950d4d 0x9dc13d86b295d7) (w 0x9dc13d86b695db 0xafc36f871695df 0x2bce01a85de95e3 0x133457ac70d0e81)) (q (w 0x2be6203851c95ef 0xd41ed86e30e55 0x14a42904afb878e 0x2bfe30985da95fb) (w 0xbfa580c68b0bd5 0x183c5724b0384ee 0x6cc0d8821895cb 0x2c1e12c86aa960b)))) (q (q (q (w 0x1a8a584c33115d1 0x2c2e313845f1346 0x17aa2eac5d50d1d 0x9d45044b0d80b6) (w 0x17442ed4b0f84f6 0x2c4e24885e69623 0x1645864b158916 0x2c5e22f83da961b)) (q (w 0x19fa58cc35705fd 0x17442ec4b1b8c8e 0x2bce0e38af2963b 0x2c7e23284690bbd) (w 0x13ee29f80df09f5 0x2c8630a86110d61 0x2c8e1ae86990d69 0x17f4592c4070be1))) (q (q (w 0x17445864b278c8e 0x16d424386b09653 0x183c57f4b2b8afe 0x18a412c86a495ff) (w 0x2cbe1ae8394965b 0x1a92598c69b0ba9 0x12bc21249a39346 0x2cd602683ce9667)) (q (w 0xe5259bc6a10bbd 0x109a59cc33106b6 0x25dc5964b3b898a 0xcc10c4b2d8c52) (w 0x940108756967b 0x96c5834b3f8036 0x1b0c32386d2960f 0x14a44814b418d7e))))) (q (q (q (q (w 0x2d162c188ca9687 0x232a5a3c6470bf1 0x80c1884b498ae2 0x2cd60dc8b349697) (w 0x2b325a6c5710a3d 0xfa45a64acd90a6 0x1df25a7c101169b 0x23025a8c83f05b6)) (q (w 0xe5a5a9c79505b6 0x1b1c3db4b5586ca 0x2d6601283d096af 0x2d6e39b875f0c55) (w 0x1af25aec76b0c81 0x1a4c3534b5f919e 0x2d8e32385f296c3 0xcc45974b658bfa))) (q (q (w 0xa6c1538712965f 0x6c010876e96cf 0x17c25b4c895004a 0x4742914b6b8c8e) (w 0x10e25b7c40916db 0x2c8c48b4b7187be 0x1b1c46786be96e7 0x1b1c1688b5e96eb)) (q (w 0x2dde1ec842296bf 0x17aa5bcc5d10bb9 0x79c2e88ab1091a 0x17f432389e696f7) (w 0x2df6363864716be 0x30a5bfc52915f1 0x101c21e4b81803a 0x16c25c2c5fd1707)))) (q (q (q (w 0x8459a4b878b06 0x15fc2ba8736966b 0x2e2e35085b09713 0x2e362bf85750e71) (w 0x17e632489570bf1 0x2b4645f802515a1 0x19aa5c7c6450ccd 0x153c2d84b918c3a)) (q (w 0x2e5624b84f09727 0x16c2260c4c10b6d 0x13142da4b978ab6 0x186435d88be9733) (w 0x100c2048b589737 0x94010876c96b3 0xf8421f4b9d9176 0x2e8634986a2973f))) (q (q (w 0x17dc2f882930409 0x10f402084369747 0x2e9e14a8654974b 0xf6a5d4c0610871) (w 0x83c3334bab88ca 0x26225d6c5db1412 0x2bc0b54baf8c9a 0x2ece32786bc9763)) (q (w 0x2eb62e886331759 0x73a5dac3870d85 0xa845aa47038e06 0x7ac4ca864296ab) (w 0x2ede5878396932b 0x1762589c3ed1625 0x14725dcc3d50c4e 0x11dc1f34bbb87d2)))))))) (q (q (q (q (q (q (q (w 0x10861f48420977b 0x8ba58acb150b69 0x7ac17f4bbf80ea 0x7b41814bc186be) (w 0x121c24185e69787 0x176258acb15178b 0x190a5e3c3c7079a 0x107c42c4bc98ec6)) (q (w 0x3525e5c3c9078e 0x16d25e6c0d70076 0x7b42f54bcf8b02 0x167428e43fb87f6) (w 0x191c2fe85f097a3 0x2f5634286a697a7 0x104a5ebc33d0d49 0x2f6e2f78bd98942))) (q (q (w 0x1bc24f851b0821 0x2f7e073814c97bb 0x35406b803b0169 0x2f8e080830897c3) (w 0x17325f2c0fd0271 0x18cc3324be789a2 0x2fae3198a1e97d3 0x1d545f6c0f50265)) (q (w 0x19c0614bef9532 0x127c20a4067894e 0x140e281843897e3 0x23a25f9c5710a21) (w 0x18744d14bf58a9e 0x2fe608c813297ef 0x104a5afc64716bd 0x148c2cb8bfb80ca)))) (q (q (q (w 0xcf45fb4bfd8a42 0x300608c852097ff 0x16d2601c58314e5 0x23c09c4c058986) (w 0x4642914c0781f2 0x302e2f786549813 0x2812606c4c90cd5 0x104a147c351051e)) (q (w 0x148c2908c0f893e 0x18d41f685e69823 0x4cc03081389827 0x305e2be85ae982b) (w 0x77c60cca0f118d 0x23641ab81010612 0x16d260dc3f11196 0x307e0c78c1d8afa))) (q (q (w 0x195214ac295125d 0x1b4104492f894a 0x308e261866a9843 0xfac247c48f0929) (w 0x174456c44958c72 0x309e2748680984b 0x30a62a885730b61 0x30ae1a08b070731)) (q (w 0x13442e283b50b8d 0x13a42e64c2d8b2e 0x6cc0da82fe985f 0x30ce34888789863) (w 0x30de2e48c358d92 0x259261cc33d1545 0x3941e24c3b8126 0xf2c170868e81cb))))) (q (q (q (q (w 0x3f40724c3d879a 0x263e0c6898e81cb 0x21d434786c71865 0xb841e683cb15b6) (w 0x179c4344c3f902a 0x21e435d86310c8e 0x2b6c43a868f0d22 0x31061e683cb0792)) (q (w 0x152c61f881505c2 0x310e2be89ce987f 0xf341e58c370d1d 0x30fe61f882c988b) (w 0x311e274852d0b89 0x312607f83e30a0d 0x312e1e383c91339 0x23ae1e583c911d5))) (q (q (w 0x313625684eb1795 0x28f2627c5350b8d 0x21cc180885d0202 0x18745e34c5186c2) (w 0x4041b088e4978f 0x152c29588150a42 0x3156475885c98a7 0x20b461f884318a6)) (q (w 0x314e20285f0987f 0x259a62bc6470d75 0x6542d58b0704ea 0xe541c982f10d2a) (w 0xb8419e897d0d1e 0x1c43687c90796 0x1e8a008c3cd0022 0x35c11f815f065e)))) (q (q (q (w 0x2f404c86ed01a6 0x16d425680c70f02 0x3443687c90882 0x2dc1ca82590532) (w 0xe5c09d818104f2 0x8fa063c18f06c2 0xacc05e86ed0662 0x96413c80c70ff6)) (q (w 0x11041ca83970302 0x4ec006886d0f92 0x205205ec18f06c2 0xd841ca80c7867a) (w 0x20b44218861031e 0x1a442cc887882bf 0xb843478c5104f3 0xcbe1e683cb102a))) (q (q (w 0x522376c59713bd 0x13442e34967833a 0x239c40a49df8b2e 0xcbc628c85d06c2) (w 0xf2c1e48514865f 0x316e03a842298b3 0x210a62ec3c70792 0x57e416815f065e)) (q (w 0x1934197c59b0d81 0x9400d83c498bf 0x1e8a631c4d718c3 0x310c42e4c659536) (w 0x153c29a852b10c2 0x26e64dc85b098cf 0x2174634c57d0b61 0x6a443089b99372)))))) (q (q (q (q (q (w 0x153c6338133030a 0x3152633c0e70f46 0x66c0998c6b8a56 0x20b2633c0e718ce) (w 0x66c0a448eb91d6 0x15a459d886098db 0x2543c088590292 0x14ac09c8075011e)) (q (w 0xf1463688eb10ba 0x57c07283c718ce 0x108a475c82d187e 0x25fa59dc3c70792) (w 0x1a3a633c3cd078e 0x319c4324c6f8d22 0x23ac18c87fb102a 0x39c63648eb82be))) (q (q (w 0x1d418c81350272 0x219463384230ff6 0x205407283c70792 0x31ce04e813498e3) (w 0x319c07387fb0632 0x21641f18865078a 0x394283881518e2 0x166461b40e598d6)) (q (w 0x30fc072882c986f 0x318a072c8eb02be 0x2974434415f89c6 0x30fe1ab830091d7) (w 0x148a631c34905e1 0x4ba638c521093e 0xb6406c4c758132 0x31e620688d498ef)))) (q (q (q (w 0xe5a63dc18f0b61 0x18c42f34c7d8566 0x57e437815e98ff 0x2432640c5690b91) (w 0x43428c490d8d22 0xf2c1e4859910ba 0x243443c45198ae2 0x14662b885191907)) (q (w 0x321628e806f0a41 0x321e1b0818f072d 0x148a644c69d0bb1 0x2e9c35f4c8b80da) (w 0x15ec4864ba78d76 0x323e07582f0991b 0x4d2648c33b05e1 0x5221dac131076a))) (q (q (w 0x1942a58c6d1236 0x7429585230a42 0x15c405e491b822e 0x210c29581170a42) (w 0x2f641680e51236 0x16c248dc08b10b1 0x2f462a4c6d830a 0x12b42d740bd905a)) (q (w 0x31ac5f985c89927 0x32125f9c3cb0792 0x31562a58c550a5e 0x45c20485190a3d) (w 0x2f44308c510a72 0x217228cc82d01ca 0x40408b8c5198b2 0x20545488a6e992b))))) (q (q (q (q (w 0x317409880eb01f6 0x14d400e8967192a 0x39462a851910b2 0x146605e8861105a) (w 0xbc407d83490f45 0x259e075881505c2 0x6a464a85350262 0xb846314c5598ba)) (q (w 0x25162a58944992b 0x23442e484dd10ed 0x1b244a281490ad2 0x45c42e8a1510f2) (w 0x7443789670262 0x216429c808b0352 0x13742e3494598aa 0x325e2b485ca98ab))) (q (q (w 0x218428c89451085 0x2f641680e5017a 0x1b2c3628c831085 0x3962e385cf0ae2) (w 0x210a0afc02102bd 0x2a6c421451998ca 0x3182632c1a9128b 0x6441cc4c618042)) (q (w 0x135c437815e9907 0x31864378c6082bf 0x392145c28b0cf9 0x258264cc4e30ad6) (w 0x318264dc7810572 0x144442e85930b2e 0x326c62685c70ae2 0xe4a626c3cb0792)))) (q (q (q (w 0x9e442e4c9b86c6 0x31142b88c3d0a22 0x15a417083cb0792 0xcac23c8c4c84f3) (w 0x3ec283816702ca 0x9e44218569017a 0x9e640a882d0a6a 0x210c15c8361072d)) (q (w 0x6140d081a30f02 0x217213cc82d04f2 0x15342b885930a22 0x57c05e83cb0792) (w 0x67464c856901ca 0x9e443a882d0a6a 0x126424d86c081cb 0x2fcc61b885c82bf))) (q (q (w 0x231213ccc330352 0x30ce4218bf38676 0x30ca13ccc3d04f2 0x1e8c29a8279186a) (w 0x20b440a8c3d01ca 0x12b42688bca84f3 0x173461a89449867 0x21e42cd8c651866)) (q (w 0x15842b38c610d22 0x3943d18c3d04f2 0x39640a882d0a6a 0x9e61e683cb18dd) (w 0x17324a2c0950871 0xd044c64c338352 0xb841b18300931b 0xae42638668986b))))))) (q (q (q (q (q (q (w 0x311607a83c4986f 0xbba626c2b50cd1 0x3f46224c61867a 0x139c05780d8988b) (w 0x31be269867e98cb 0x16d264cc0eb14dd 0x65453c4c9d8ae2 0x32861068608993f)) (q (w 0xf12651c1950729 0xf12652c1170226 0x329429180e90812 0x72c4ca40bd817a) (w 0x177434a8a5d0bce 0x11041e482790d1e 0xf1c43687c90796 0x20b41708bc7079a))) (q (q (w 0x2e142b88c9284f3 0x44421444196fe 0x310436186c706ae 0xb8407288610ae2) (w 0x21d413c88690c8e 0x30f43488879178e 0x15b44c44011905a 0x62442187a30d8e)) (q (w 0x16c42d784ad18f6 0x1fec2ff86470022 0x9e4633887510d2 0x394430886f178e) (w 0x30f434888790a9e 0x146213cc865105a 0x14664168199034a 0x147213cc2791029)))) (q (q (q (w 0x14dc09c486d8826 0xf8c05e4995813a 0x20b205ec2790a0e 0x44288496792ce) (w 0xf2443280bd10ba 0x4640a89670796 0xd8406c82db1085 0x316442e8ca5008e)) (q (w 0x146409881010602 0x1d425684c50f02 0x312c59d841f10ea 0xf24283801110b2) (w 0x21841708279078e 0x259c416881501ca 0xc42008c82d18d6 0x77c10d40bd86ae))) (q (q (w 0x9e607e813481cb 0x144228cc4e9087d 0x20b61e583c90afa 0x22c09b496790ba) (w 0xe4a5e3c115170b 0x4646284c3d86ae 0x1bac3844c418202 0x84c06581ef0106)) (q (w 0x4417c800d000e 0x361408642800f 0x23aa375c1df0bd5 0xc22475c1df03fa) (w 0x27421f4c4b86fe 0x1fec19e885a98a3 0x104025813498b3 0x31ae0328c088097))))) (q (q (q (q (w 0xc22649c44d0b45 0xae41cc4ca5987a 0x317662e8136994f 0xc5c4218c591029) (w 0x316600883c7062a 0x77c14080071949 0x2cec2f385eb1796 0x180c2ff885910d2)) (q (w 0x1e00883cd0792 0x21a600883c911d5 0x8b41ab82990725 0x17740de88690612) (w 0x1c00883cd078e 0x2b6c43a8c670ff6 0x1e421881518b2 0x4cc09b80891889))) (q (q (w 0x1e8a1e3c5350352 0x1e02434c0fb14e6 0x2640c288591732 0x21a409a8133013a) (w 0x217429585210ae2 0x31641e38861105a 0x156c0c289b8878f 0x6a4430819b0f46)) (q (w 0x246c6224007800e 0x1c099813718ba 0x259c430400798b2 0x1e00385350a56) (w 0x31ac21681a5013d 0x12e02581350266 0xf1c3fd8c671029 0x219400380c71086)))) (q (q (q (w 0x31e0c38a80800f 0x1e0088c41000d 0x1aea1e3c09d026d 0xf2456547818b32) (w 0x514074482d879a 0x180404b823090b3 0x21a619e839490cb 0x1b1422484d7175d)) (q (w 0x246e471830291d7 0xc0c1ac80dd12e1 0x243a4b3c2ff1782 0xb0c119490f8582) (w 0x19420a49b983f2 0x2a0621b843f0942 0x2b2e234853d088d 0x2b6e1b68373122d))) (q (q (w 0x179c2f5828103dd 0x1a8c232841e9677 0x825ccc6210976 0xc025d7c4d109ba) (w 0x6c5ce4bcb91c6 0x1b8c5654b9d9176 0x1a9c17886a50066 0x15945ce4acb85de)) (q (w 0x218c1784c418ada 0x3116348895a90c7 0x16d262cc3470d4d 0x74262ec4c5031a) (w 0x1b8437e810f159e 0x1aaa633c7130e22 0x32961a382ef04be 0xdfc364828f0779)))))) (q (q (q (q (q (w 0x92c1a9428f862a 0x17428a4ca98482 0x1002655c10f0606 0x6d46304cad8906) (w 0x32c63de8caf8362 0x145a659c1fd0615 0xfc42f54cb587d2 0x246265bc1b70366)) (q (w 0x61c1ca4919823a 0xc3a65dc3431973 0x1d2a65ec1fb022a 0x2a9265fc1150222) (w 0x4645a14cc18c3a 0x241648285129987 0xc0a662cc6b026d 0x1d2a663c1b50366))) (q (q (w 0x332600d8021004a 0x107a665c3751861 0x1cd439f4ccd88ce 0x334655c87b8999f) (w 0x334e31885710d81 0x1ac266ac1a90781 0x16da66bc6910af6 0x14ac28e4cd98ab6)) (q (w 0x1f7430e8ad699b7 0x1b1c323899099bb 0x338620c85ae99bf 0x3ec17a83490f2d) (w 0x1ef40d881b501d6 0x176c31383da99c7 0x6dc0d880050bba 0x339e18c899499cb)))) (q (q (q (w 0x3c4379872719c9 0x140da834905e6 0xbbc3de81b1001e 0x1ef40d881b50fba) (w 0x253e1bf894e99d3 0x33ae2f984a10821 0x33b608a8089025d 0x33be16b85ff0465)) (q (w 0x1f742ed861d0fda 0x15f446c87e103fa 0x6c40808cbf0126 0x4e429a87d9036e) (w 0x4346634cf18126 0x1d410c87b8998f 0x6c40d9812f1292 0x14d432d871e99e7))) (q (q (w 0x20414c8139057e 0x8dc5828ab900ea 0x8de3e283150476 0x32fc11b8cf10f71) (w 0x66c65b87e119e6 0x331c3e087c5062a 0x1e5c07886f30e3a 0xbcc177832b0692)) (q (w 0x146718ce9195e 0x6d43de81b1001e 0x2b5c30e87ec800b 0x159466442378fba) (w 0x17ca11dc7e70ada 0xafe66e87ed0c92 0x31ba11dc23b13b9 0x75411a471d8c9a))))) (q (q (q (q (w 0x1f64601879698df 0x2442657c1a90336 0x1cbc20049118a72 0x6c40da82f2996f) (w 0x3ac4ee4cbf8f7a 0x331e04e813093bb 0x25ea664c4990b9d 0x2cae59584830d0a)) (q (w 0x337618c80930271 0x1f02671c1131205 0x6cc08081190606 0x33a600287d5036a) (w 0x19e4340849b0cb1 0x1f140cd83be99e3 0xd5c1958299071e 0x69c27785cc871f))) (q (q (w 0x33d6571850699e7 0x30c43e04cf782d6 0xefc1e183570626 0x33e665887c505ae) (w 0x1f9c0d783151305 0x2ae20d7ccb10f8a 0x6bc3e08c31071e 0x1e5c6578cf90f72)) (q (w 0x6d4177832b0692 0x32c43e287bd0362 0x33e414c8cd0835f 0xbbc1ab832b077e) (w 0x1ef40d881b51862 0xc321c7ccb10f8a 0xc541bf87e78232 0x1f141c787c11573)))) (q (q (q (w 0x1f540d787f11962 0x25a43cb41af800a 0x6c40da81af0336 0x8dc65887c50f7a) (w 0xe3e1958cf6835f 0x3c2ba873d1719 0x3e00287e50f92 0x177400786a119c1)) (q (w 0x6dc0d88bb91622 0x1f842f587dd001f 0x1f2665887c48aeb 0x1f96002852b0fa9) (w 0x12341ff872d0e45 0x6cc5048a5d19ca 0x1d2a005c0050016 0x7f408d8955012e))) (q (q (w 0x1f7400587e11686 0xc4c3f287d116de 0x17721ffc0050faa 0x6dc0d882bf0476) (w 0x15d40fe87dd0fca 0x3ac34782ef07fe 0x1f644ad8cbf0f2e 0x6c40da81b30d96)) (q (w 0x1a443de81af036e 0x3c2f5423b846e 0x1f843ee868f05de 0x1b3430185ff0fa2) (w 0x6c40da81b30b4e 0x1ab40d787bd036e 0x1b2c11b400f8d22 0x8ec00787d9035e))))))))) (q (q (q (q (q (q (q (q (w 0x3c66587c0801f 0x1b1c11b400f8f92 0x1fc40d78cb10f8a 0x16fc098400f801e) (w 0x1f9400287d50a42 0xbcc0758b0500ea 0x6d400787b9035e 0x6ce67481b10f7a)) (q (w 0x1f140cc833b0f2d 0x1dd467483b50262 0x1d417787e50102 0x6bc17980eb160a) (w 0x1ef40da800f0f72 0x11043f641af8362 0x2c30e86a10fc2 0x6bc3e887dd15ae))) (q (q (w 0x6d458282ef00ea 0x1f9400287d50362 0x1f643de800f0f72 0xf342e940058366) (w 0x3e1e687468017 0x338a0d7c3cd0e91 0x14e442f41b18a62 0x6d63628a928367)) (q (w 0x26e20dbc52d13bd 0xc5c67642378bfe 0xafe0c58b548477 0x23aa1dac52d1859) (w 0x66c14743cd88aa 0xffe12b8b2c851f 0x12a220c58b0929 0x113c5be404b862a)))) (q (q (q (w 0x15d62308b0a892b 0x12a220c4b10881 0x38c291404b8232 0x1cb60e289128ba7) (w 0x2cd23a3c5d112fd 0x2c344b84749804a 0xbbc13b831f01ba 0x25f4181821705e6)) (q (w 0x1d2e00281e705c2 0x1d2c10b825905dd 0xbca3a5c1e705c2 0x44170874b0056) (w 0x79c3a5c21905f2 0x18443bac1c50ba2 0x1c941ed47979562 0xbca3dec7390f73))) (q (q (w 0x1d143af47c1839a 0x9dc4cf85e88f8b 0x187435547c984f6 0x1f561f885e68fa3) (w 0x22ac59f47d98ba2 0x13a429985c48fbb 0x1f9602a81ee8fc3 0x14cc2b481a30b9d)) (q (w 0x8c23f6c6cb09d2 0x1d9a3f8c08903f6 0x145242fc1170226 0x187c2ec48eb87e2) (w 0xc0a30fc68907aa 0x19124b4c10705d2 0x95c0e949718502 0xaac15484ce83a7))))) (q (q (q (q (w 0x14d40d4813892ff 0x26e623e80b2933f 0x156c26281930b6d 0x160c2be889893bf) (w 0x2b5e2be8c049527 0x2c42582c55b0d55 0x156c3b94b0b8c3a 0x2cd654985b0965b)) (q (w 0x226a59fc9771455 0x1dca5aac3f114ba 0x27e25bec189031a 0x22224fcc5fb0c32) (w 0x25225c6c4c9098a 0x943bb4c2d862e 0x30c63c880210036 0x19a2657ccc90b91))) (q (q (w 0x147a658c2750502 0x147a65fc06d00e2 0x1482664c06100ca 0x101c4ff4ccb8b2e) (w 0x1a5c2c286b099a3 0x16142c5891699c3 0x144d84ce3800a 0x4fe002813e9363)) (q (w 0x219a506c0051419 0x145544867800a 0x1b5600286d49553 0x1b62009c0050025) (w 0x1437146d9800a 0x1b6e00286da8dc7 0x1c4a370c0050dc1 0x1438a4713800a)))) (q (q (q (w 0x1c4600287108e2b 0x8fa36fc0050dbd 0x14543423f800a 0x2dce0028b72950f) (w 0x2d9a48bc005122d 0x145784b67800a 0x2bee0028afa95e3 0x2b6a4b3c00512cd)) (q (w 0x144314adb800a 0x2b2e0028aca90c7 0x1682002c00518cd 0x12bc48b4c678a8e) (w 0x245c1ea85d899cb 0x1b8438481f099d3 0x33e62a385a299db 0x63c1ca4cfb893e))) (q (q (w 0x1c4a67fc36919fb 0x1c240f74d018dc2 0x340e06e8b0d0dc2 0x245a682c6db0ec9) (w 0x144a683caf7055a 0x7144004d098216 0x77c1154d0b911e 0x1b9e36a86e69a1b)) (q (w 0x1c060e886e10e01 0x343e0cc8099026d 0x7be388870703dd 0x1f2a688c4c30cd1) (w 0x2284012801b0042 0x345637184469a27 0x345e25783eb083d 0xefa68cc195172d)))))) (q (q (q (q (q (w 0x46c2904d1b833e 0x347e0e282f29a3b 0x3486119803f0459 0x348e0d4852f0b9d) (w 0x4c24ccc1bb1331 0x1ca692c1171992 0x1ce08b8cbf1992 0x32fe386874f0abd)) (q (w 0xbbc17880330e01 0x2aac05480ce8e03 0x9a41df4aab811e 0xbc44144cc984e2) (w 0x349e35386870d22 0x18e435884850cc9 0x34ae1f585109a53 0x72c1774d2d8b16))) (q (q (w 0x257e298895e9a5f 0x34c62bc85730e71 0x1b0a699c27b0c81 0x2e6c00d4d35870a) (w 0x3f429b85069737 0xf421c4d3787c6 0x17ea69cc3e30a0e 0xdfc45f4d3b83be)) (q (w 0x34fe54988ca9a7b 0x14241ab837f117e 0x350e473883c9a83 0x22ea6a0c3571a82) (w 0x1314261879105b6 0x148444385710b5e 0xb8418081011686 0xdfc5a288be9a8b)))) (q (q (q (w 0x113c22a8d1306ae 0x3dc3904d4788b2 0x2d0c2078cf701fe 0xc040ef81010bf6) (w 0x153c2ad87b312fa 0x351c41e82e11a8a 0xd5c30c8d4116d2 0x1154689839d074e)) (q (w 0xe2a6a2c459089e 0xb841808101149a 0xd5c128824d107a 0x22fc5a48c009a8f) (w 0x351e1ab8d4706fe 0x22fa6a4c3490f65 0x22541ab837f1482 0x353603284109a97))) (q (q (w 0x351c44a8d4b1a85 0x22aa6a1cd4506ae 0x77c10b8d45838a 0xa0436f87229a8f) (w 0x19ac333802f162e 0xcd4372821d0bbe 0x71430e8aa3068e 0x352e30e88aa962f)) (q (w 0x14d444a8d411a25 0x116422a844f0a56 0x35460e2821c9a9f 0x17c26a1cd4f1a85) (w 0x354e30c85f300e2 0x10026a1cd431049 0xc3a6aac7390e62 0x35144894d578232))))) (q (q (q (q (w 0x356e60a8d5981d6 0x4dc6358a411129 0x20f41bf8115117e 0x20f26adc3571ab6) (w 0x40408a8d5d91ca 0x356c4058089026e 0x20941d383a106ae 0x3cc6a482f09ab7)) (q (w 0xc04080813301d6 0x4445f64d5f85c2 0xe841ab8d5f107a 0x356c3908825074e) (w 0x4dc071813897db 0x44408a87209ab7 0x25446c88869abf 0x28bc08080fd0272))) (q (q (w 0x46445f88950b1e 0x28bc6a188b306fe 0x35741d083a717da 0xd5c5f68a2f0202) (w 0x2fb641283a70742 0x20926a1c1e712f9 0x237a5f6cbed1a9e 0x160c68948df8d22)) (q (w 0x3586040821c9a9f 0x77c0f3830b1079 0x4dc08b87209ac7 0x188c48b4d659ab6) (w 0x35a607a87209acf 0x359609c80fd1ac9 0x85a6b5c1e70435 0xa6441281c51ac6)))) (q (q (q (w 0x358e455880b17da 0x20f441281e70dc9 0x22ac14c8d63062a 0x30841864d639016) (w 0x3f44cf4c218616 0x1af26b7c0951adb 0x19ac26488a10d92 0x30c414c86190c3a)) (q (w 0x113c22c845505aa 0x2fb46b182d71176 0x35c62d086c297db 0x107a5f6cbed1155) (w 0x352c5294d7387e2 0xb5c45d8bed117e 0xc2a529c2991ac6 0x77c2f94bed83be))) (q (q (w 0x358e34886a29a97 0x18743334d758a9e 0x1f740408d509aef 0x115422785fd110e) (w 0x18642f94d7988b2 0x351c52988b31af7 0x35f616b880b0532 0x30c46bfca7d110d)) (q (w 0x22ec3ee829905aa 0x115422784591afa 0xb8408683029afb 0x35ec0ef81fd107a) (w 0x22cc6be8b25112a 0x202a592c61914a6 0xa6459285f31a8e 0x2c9652988b30c32))))))) (q (q (q (q (q (q (w 0x18343058417162d 0x1a3a58bc65b1016 0x2c5c4554d4789f2 0x35e46184b178532) (w 0xa6458b88bb05b6 0x22cc22c8455089e 0x2c5e4058b2514a6 0x4046bcc3750601)) (q (w 0x35f66af830c9af7 0x16da6c0c1070a25 0x18046bf4d838a9e 0x22ec14c82d51862) (w 0x2c9458b87dd05ae 0x22cc22a844f08b2 0x812529c82514a6 0x1b45094b1780da))) (q (q (w 0x2c9618a8bf89427 0x4d24b6c18712d9 0x4da5fcc11301ea 0x43428b4d7f8232) (w 0x3e407983d09b0b 0xbfa6c3c1990262 0xcf41c94d899352 0x20926c6c2991b17)) (q (w 0x3f46b44d8f867a 0x364e1af89169b23 0x3656529833d10a5 0x365e30c85990d85) (w 0x22846cb8369117d 0xe4c1cc8357031e 0x294c42982991b2a 0x294c1b488529b2b)))) (q (q (q (w 0x1a140b985129b33 0x15c419e8a2b0732 0x1af436286c31176 0x18641ab8d99117e) (w 0x362c52988530532 0x366e52988530532 0x294e5298d8d10a5 0xd5c6cc8d71117d)) (q (w 0x365444a8d9b14a6 0x116422a86191156 0x97413085da94a7 0x294e52988249b1b) (w 0x2aa23c0c6190f01 0x21b26cac2e305ca 0x2c044b14d99990a 0x15c44f04b0183ce))) (q (q (w 0xd0448b49e19802 0xfc460c4d9b8662 0x21637380849833 0x1b9e1fe810f146d) (w 0x73c51bc6fd0e21 0x18641ab86bc839f 0x367e08c83109b3b 0x2fee2918bfb0261)) (q (w 0xe1a5f1c35717c5 0x9342cc8d971802 0x1c45b64d9784a2 0x322a103c209040e) (w 0x36861058c8b80e2 0x190c6d1c7150ed5 0x369e03884129b4b 0x245a6d4c1bd05dd))))) (q (q (q (q (w 0x7145884dab8c6e 0x1a443524dad8c3a 0x36c62a88a0c9b5f 0xeea6d9c19b0f65) (w 0x294c128824713fa 0x36d62bd85ae93fb 0x231a6dbc693122d 0x3ec0994db98d1a)) (q (w 0x36f625d866a9b77 0x28c26dfc087026d 0x1ac2094dc187a6 0x370e30c89aa80d7) (w 0xf046e2c3571689 0x37262a885ae9b8f 0x282260dc57b1835 0xb8c1774dcb83be))) (q (q (w 0x15fc31e86b09b9b 0x13dc2c285109b9f 0x1b7c3ae4dd187e2 0x133e57a84ce9ba7) (w 0x7a60f483fd14b9 0x2c4257ac5330b8d 0x171a6eaca09041e 0x79436d4dd789d6)) (q (w 0x14f43514dd98e22 0x1a546db4ddb8d26 0x1a5419a86a49b6f 0x1c426efc9171bbb) (w 0x96448b4de18c76 0x370e3648dc29bc7 0x245a6f2c8cb1a79 0x8fc3824de78546)))) (q (q (q (w 0x1a8c23086649bd3 0x122c20f4deb8c42 0x37a40f84ded890a 0x37be51588aa9bd3) (w 0x1c4a6f8cdeb122d 0x2b826f9c36706ba 0xd5c5204ae18c32 0x37de2b888cc9beb)) (q (w 0x37e621283f11165 0x214a6fdc5351141 0x14bc4f04dfd94d6 0x22843488dfd112a) (w 0x55465f49e190a6 0x1acc1ca84910a7a 0x20f41b1890d14de 0x1a94474846913c2))) (q (q (w 0x18344298691067a 0x35a2486c82510de 0xc2451781331426 0xcac6f788ba93c3) (w 0x37d44fe83b90d96 0xc5434881a914a6 0x4cc6358d6893fb 0x14bc08c8137145e)) (q (w 0x6a418a89fd112a 0x27f450a883c93fb 0x37dc6bd8a3c9ad3 0x20f41708d69112a) (w 0x2284412890d13fa 0x27f6023816a921b 0x19f26b4c35711cd 0x22ec3c886c509de)))))) (q (q (q (q (q (w 0x185c30c82b50566 0x30e44554def94a6 0xe4c6ce86c51176 0xe526f7c33d1bde) (w 0xd5c3c88dfd8316 0x30ec6af89e11a1e 0x30ee18b833d033a 0x357c0338bcd0f21)) (q (w 0x16ec45d89e10572 0x367436186c50b7e 0x61c1ca839906ae 0x202c18b8c3b0f66) (w 0x93430c833d1bde 0x16ee412885314a6 0x214c2dd882f1079 0x209448688bf1142))) (q (q (w 0x35a435e45bb9bf6 0x370c41e86c90c32 0x22fc45088250b76 0x1b246cb45bb921a) (w 0x16ec44a852f0f02 0x16ee450890d117e 0x13b42da81970f21 0x1e0633d85bb095a)) (q (w 0x17a2450c2b314f1 0x18cc4f9890d8d06 0x18643018780979b 0x245a3c0ca530c2e) (w 0x2bbc46e8c3b890e 0x307c35b893d0672 0xda467f896f031e 0x15ec437860d1646)))) (q (q (q (w 0x25be41285bb117e 0x14dc69b8d5f13c1 0xee419588e90a9e 0x1eca4f0c31514a6) (w 0x6140cd85b10ab6 0x27862dd88bf13c2 0x35f400b80a711c1 0xd54474854f01f6)) (q (w 0x1e440d283b90656 0x91c4f0888718ba 0x15ec529845904a2 0x16ec503883d062a) (w 0x25bc4298825117e 0x214c41285bb1a82 0x3ac4ca496f92de 0x1bc407849e194de))) (q (q (w 0x327c2dd46f18e22 0x17c46a98410993f 0x18641ab8d709a1f 0x25bc284845908aa) (w 0x21a26a0c5bb0b4e 0x16ec4128d41031e 0x16845704d4190a6 0x169c22c84551a82)) (q (w 0x2b864b785bb0a12 0x77c17e8cb513f1 0x32d612887eb048e 0x350608688e310e5) (w 0x155c2604d538afa 0x79c65a88b28983 0x43448d88e30602 0x1b6a6afc5bb0afa))))) (q (q (q (q (w 0x25a448d8d97821e 0x20f46af880a9b3b 0x1c4a6afc96f15c2 0xff437088ab0396) (w 0x144c28b88b309f2 0x21bc30682fd196a 0xbc4177803312de 0x2094570883d05c2)) (q (w 0x1bbc64f80f0996b 0x43c38886d5055e 0x32d44b4891b1b3a 0x21bc306835906be) (w 0xb8417882ef0066 0x327e4128ae1107a 0x1b5465ac6ef01e1 0x65408781071b3b))) (q (q (w 0x21bc64f83950602 0x16ec17882ef0066 0x2094570883d05c2 0x18642ff8d0e993f) (w 0x65c15e4d0f88aa 0xe4c1ca871904ae 0x236408382fd0db2 0x22cc5e08c1903da)) (q (w 0x22ec3c088871a1e 0xbc41778033193e 0x20f4170850910de 0x357c106882515c2) (w 0x1e06412833d0b76 0x37e2437c10d1235 0x1e4444389f90992 0x1d404c809d1a9a)))) (q (q (q (w 0x91c43781df0456 0x294c22a82510fd6 0x214c18c896f0a12 0xbbc0de8d5f0f02) (w 0x2b8441e82e10b76 0x168436047eb904a 0x169c22c84550c32 0x36cc1dc49f98b76)) (q (w 0x22ec3f5832b0692 0x35a418c89f90d8e 0x1424529878110a6 0x2094570883d12de) (w 0x7b437347819abe 0x9f414285e88dcf 0x16ec2be87808fd7 0x25be67e85ba8f03))) (q (q (w 0x33da4fcc3170619 0x14ac3c8819912be 0x153c3d982b301f6 0x63c63d8d190732) (w 0x944123880b06a6 0x16ec3c088950232 0x225408c89f910a6 0x214a123c3570f02)) (q (w 0x25ba123c24712de 0x214c123883d06c2 0x25f410782ee848f 0x14ac099496f8726) (w 0x46418a830c93f3 0x2b861238781112a 0x1b0c459851b0bf5 0x35ec18188bf03ce)))))))) (q (q (q (q (q (q (q (w 0x93430c8101162e 0xbba58bc83d1016 0x209464fc2e11a8a 0x202c1ab8ae1107a) (w 0x22541ab87e69a1f 0x91c68783190f02 0x3ac0c289f89a8b 0x357e2988c7293f3)) (q (w 0x31d63c881a518e9 0x16d46af8887098a 0x3ac18c85bb13f2 0x77c049822a93f3) (w 0x45c08983030e42 0x6f44fc8a530202 0x20f41708a6f05de 0xc643c088951a8a))) (q (q (w 0x343e41282471a1e 0x2b826a2c3e914b9 0x91c64f883d1bca 0x2b86412880b1a1e) (w 0x26a64d48d3d0619 0x35f263acc5d18e9 0x149264fc31901fa 0x26411581fd1b4e)) (q (w 0x2bf44438c5d0f22 0x115464f837f0b46 0x16ec2d38a5308b2 0x31d444345258632) (w 0xbd40de85251abe 0x26a418c85bb13f2 0x31743c842f58632 0x357c11588870132)))) (q (q (q (w 0xbbc07581df037a 0x20f41708a6f12fa 0x22542dd8a5305ea 0xc644128d0f0f02) (w 0x3572123c24715c2 0x225412381010232 0x91e4128d0f0f02 0x77c0f38abd1165)) (q (w 0x12dc48b42f58c32 0x214a3c8c2bf0a4b 0x10e2429c2471b1e 0xdfc2d149a9895a) (w 0x115418a8c010612 0x14ac2dd85a708b2 0x202c6ac882493f3 0x7142e8874a957b))) (q (q (w 0x27e441e82f51156 0x9345a188b3040e 0x225429588530c1a 0x81e412880b0f02) (w 0x12c0c28b930a0d 0x148c6458d910266 0x14ac2dd831513f2 0x183626185ae85eb)) (q (w 0x1b1c3a5c5a30a41 0x12b426188bb0cfa 0x66c67b854f0b5e 0x20f455e83490f66) (w 0x1864103888705ea 0x294c30b845908aa 0x91c19585bb0b4e 0x2254295882510a6))))) (q (q (q (q (w 0xd5c58b42078f02 0x46441e81010602 0x81c08c883d05c2 0x81e4128781112a) (w 0x36ea17ac531078d 0x14ac6a483c78336 0x20941238781112a 0x185e42982070632)) (q (w 0x14ac6b2819b1a91 0x45c08987210126 0x209410383190c2e 0x1e0444a824710a6) (w 0x91e0cb8c7c840f 0x81c2b886190d85 0x186629585208c2f 0x81c2b88781112a))) (q (q (w 0x160c30b88be8f67 0x16ec128824d070e 0x14c4663424d840e 0x141c0b1856e9017) (w 0x36446b280410076 0xe7c1d283a90a56 0x160c45f8b9b0c2e 0x44c5ef824d0e42)) (q (w 0x15c43d98119022e 0x9443c08895040e 0x169c22c8455089e 0x704389403b8b76) (w 0x17410d42078e6e 0x19a2126c40100ae 0x1b8a128c491090a 0x123450f444f821e)))) (q (q (q (w 0x11662c5851108ab 0x1a922ddccad0a21 0x9d40f946178c52 0x862390c219043a) (w 0x1a54352478180ba 0x209633288b88f67 0x86a41ec299077d 0x19aa0e9c21903a6)) (q (w 0xcec17b48538572 0x72c17b4887838a 0xd0430b48958672 0x17f427484369157) (w 0x22ee19887b29167 0x2ada45fc3151895 0xdfc18649f9856a 0x29444a04a53862a))) (q (q (w 0x6ec1294a51979a 0xc34187837906fa 0xac59e4ab78076 0xac019821c957b) (w 0x1854309868e95c3 0x2cf62fe8b46962f 0x2e4e241848d0cc9 0x358a5cdc29d0e21)) (q (w 0xce417b4c758c1e 0x1a645694c9f837e 0x32b612d821c95a7 0x71417081bf0df1) (w 0x1a6418f86b48df3 0x2e39b800a9a1f 0x6a469ec3150265 0x215c45288411212)))))) (q (q (q (q (q (w 0xdfc3e383849213 0xa7c3884d498076 0xaa45cd4d598556 0x9d404282189737) (w 0x1c36d87111736 0x357e19a8dcc9abb 0x35961ad83650e21 0x35a60b9816d0645)) (q (w 0x1c5548d5d042d 0x111c38581f29abb 0x1a8a6bec3eb07e2 0x14e46174d8f8d0e) (w 0x15e02b87809b23 0x145402c80530431 0xbac347405780ae 0x1e060dd830a85d7))) (q (q (w 0xbda6d9c0750435 0x14526ddc1bf068a 0x28342f64dc3820e 0x37961bf86be9b9b) (w 0x37be1f9807b0845 0x28ea6fcc1e70bd9 0x41c55f4dfb862a 0x5640aa8394957f)) (q (w 0x233e01d88ce82b3 0x252a129c03b04a5 0xec4c8494b8076 0x281601d8a049323) (w 0x285a4c4c03b1311 0xec4944a178076 0xe1601d83849253 0x29d251ac03b1469)))) (q (q (q (w 0xec54b4a758076 0x6e01d801a952f 0x27c251cc03b1471 0xec01049f18076) (w 0x9601d80248043 0x2dd243bc03b10ed 0xec5af4b758076 0x260e01d898296bf)) (q (w 0xa3a5acc03b16b1 0xec487428f8076 0x2ebe01d8bae921f 0x337a3a4c03b0e91) (w 0xec69a4cdf8076 0x2aae01d8aaa9a6b 0x19aa01dc03b1331 0x26663328645053e))) (q (q (w 0x1eaa573c69515cd 0x23aa6ffc19b0352 0x6c3e74e018202 0x381615a866a9c07) (w 0x1dc2703c35f0e25 0x66c3db4e099bf6 0xa0413e8a6c9c17 0xd3636f834c9c1b)) (q (w 0x1e92707c36b122d 0x384600d80250042 0x228a709c601086d 0x32aa70ac6c90d8e) (w 0x180c28c4e1785c2 0x193c5024e19813a 0x940108e029c37 0xf0c16488ce9c3b))))) (q (q (q (q (w 0x1e42124e1f877a 0x388e02984249c43 0x6400f81bb1c11 0x943aa4e098046) (w 0x243c1e04e258036 0xde44874e27919e 0x2cea714c3c3077a 0xcf43554b3b961a)) (q (w 0x38b634382ee9c57 0xe4a663c539198d 0x38be177870104ae 0x38c619683390e25) (w 0x1a9a719c3430f35 0x27453f4e359c5a 0x14e470c4a7f8a72 0x69c2778c769c33))) (q (q (w 0x38de3018c2698ef 0x177a71cc3310729 0xd4471345df8c3a 0x1f2a1a7ce1f069e) (w 0x1e82713c0f301f2 0x375a71dc1a9033a 0x128435d4dd78a72 0x9401080269c7b)) (q (w 0x1b1462b4e3f8036 0x248614c89209c83 0x390e27486030cfd 0x1dca697c3391a5d) (w 0x3892722c19d034e 0xde41294e258042 0xd7c151839686f3 0x392613e81f09c8f)))) (q (q (q (w 0xb5c3018a811c85 0xde61be83789503 0x7de0fb80890455 0x1aca721c539178d) (w 0x97c1774e4b8c76 0x1acc69983929c9b 0x393e36589829a67 0x199a728caed0725)) (q (w 0x1c1c39c4e538c76 0x331e0ce8cc69cab 0x2812230c461083d 0x66c7148a170582) (w 0x33ae67585f69c53 0x10e272bc035154d 0x209a72cc4dd07c2 0x9841a64e5b8c3a))) (q (q (w 0x15c452a4e5d850a 0x39861fb813e9cbf 0x107a731c4ef0b9d 0x18cc50c4e6588c6) (w 0x39a60cf83b89ccf 0x394a735c0890ecd 0x7ac2f44e6d95da 0x359a738c6371cdf)) (q (w 0x18a46714d678c42 0x158c2b580249ce7 0x39de14086b29ceb 0x39e633584870ccd) (w 0x3942176c2ed0bb9 0x125c20a4e5186ce 0x104273dc43b087e 0x282c1e84e7d8ca2))))))) (q (q (q (q (q (q (w 0x364e1ac8d929cff 0xc0a144c2890415 0x18e448b4e8183be 0x3a1625184389d07) (w 0x312a556c32b1559 0x374c3154c4b8626 0x29fc4a58e189ba7 0x16ec2d74e8789d2)) (q (w 0x3a2627185ce8b77 0xf0a745c4df0d01 0x34c2746c19b140a 0x24ba747cb3b0e0e) (w 0x28ec6f289ab03ea 0x6e40dd822c925f 0xd3e0cd834e9357 0x3a461fe83f71a29))) (q (q (w 0x17ca749c1ed1a01 0x28dc0e84e958c62 0x381e1ac8e06946f 0x294237cc1c30df1) (w 0x291a528c5130202 0x7142ed4e97898a 0x3a6e040899a9d33 0x1b7618586dd1841)) (q (w 0x17d2433cdbb10cd 0x10cc0974e9d8c92 0x243c11944338266 0x27449c490f9272) (w 0xec48749398fa6 0x1d6201dc319013a 0x243e012801b0042 0x2b4274ec4051d39)))) (q (q (q (w 0x153274fc6470c92 0x19246294ea1828e 0x314e25b85b48c93 0x37ca718c6e11c61) (w 0xb8c48b4ea38e6e 0x3a9e0cc812e9d4b 0xbba6d5c6351b55 0x1ec10d4ea9837e)) (q (w 0x2b0e0238ac29d57 0x3002668c52d19a1 0x17f474e4ead8a56 0x1fc618b87f09d3b) (w 0x2fe2039c53100e5 0x69c6eb4bf98a56 0x31de04c8c769baf 0x212324c5fd0c91))) (q (q (w 0x68c7274085800e 0x253e363894e9c9f 0x38a21a7c319069d 0x14e47434e29862a) (w 0xee300803a9d0f 0x3552555c0191555 0xc4c4974d558792 0x359e3078d66925f)) (q (w 0x36aa748c3c91d21 0x7ac3e44dab8c22 0x35f61f98d7c8f93 0x253a4d8cb211361) (w 0x694555494f8626 0x35f61e48d7c9557 0x108c25d807f1a29 0x8fc65b4eaf883e))))) (q (q (q (q (w 0x3ac66d18644996f 0x4c2281c5030271 0x947014eb3811e 0x166c701c59510ee) (w 0xabc15187149d6b 0x3ae6469816a9d6f 0x1fca75dc31714e9 0xc2a5b1c1bb16c6)) (q (w 0x3afe0fe8ebd870a 0x218a760c5951739 0x225644a82f7039a 0x141a0f9c05503e5) (w 0x2cac2da4ec38092 0x1c860e187209657 0x3b1605380ff02d5 0x19aa763c49901ad))) (q (q (w 0x772764c25f04ae 0x34861168d2104de 0x1512480c3d11201 0x3b2e2c284f70d2e) (w 0x3b3619983450e25 0x7343e083d9123d 0x13dc30f8738923f 0xf9a30fc513150e)) (q (w 0xb8c1784ecf88de 0xfa431885fa9da3 0xe62769c517120a 0x3b5619c82f704ae) (w 0x43c181805d0a2d 0x126e24d85fa9daf 0x216a76cc2b30439 0xf2c2884edb87a6)))) (q (q (q (w 0x1c8c1ee43c98792 0x7140df80049dbb 0x3b7e17c801105c2 0x3882740c2e11d01) (w 0x13dc2894e21898e 0x3672771c5851dc3 0x18946f04d9d800e 0x356425d866b0cd2)) (q (w 0x42c54346258e72 0xcc1774de18db6 0x13e46c04ee59b3a 0xdcc0f0897c9b03) (w 0xad415c87789dcf 0xc5c08889489dd3 0x3d407e87ca9dd7 0x2b3e0878ace9ddb))) (q (q (w 0x277642d89dd05ed 0xc325aec71516b9 0x3bc3704eef86f2 0x2a7a778cecd01da) (w 0x3bc3e04ef385c2 0xbdc1728afa8f83 0x3bd607a876c95f7 0x37a277bc1e71235)) (q (w 0x3bee76b8ef986e2 0xb8477ec1e70605 0x17f424f84109dff 0x7c0dd8b630bf6) (w 0xc6404e89549e03 0xb5c18c83ba9e07 0x3bde0868ef69e0b 0x1ffa783c6890a21)))))) (q (q (q (q (q (w 0x43428b8ef707e2 0xe1e14883869e13 0x3c2e12082450715 0x2112786c27515e1) (w 0x2042124f0f87a6 0x3c4e2ca8c569e23 0x177278ac1e714bd 0x20d278bc1c707b2)) (q (w 0x334c4f74f19905e 0x3c6e0d488d099a7 0x6a46574f1d8a6a 0x13dc68a4f1f8a6a) (w 0x3c8626885c49a2b 0x3c8e29984dd0b89 0x23aa6d9c2991b65 0x3c9608688730d1a))) (q (q (w 0x1c4a743c1a91d0d 0x15c3704f2786da 0xb8c172803516ce 0x2a7c42d82f70d1a) (w 0x16da57fc1c515fe 0x3ca625c85598ab2 0x1eda795c18f18d1 0x6243d04f2d8312)) (q (w 0x3cc60c4879c9e5f 0x36720f9c1f3042d 0x26c21c4f339b02 0x69418a83c09e6b) (w 0x27cc3428a509e6f 0x3ce60f38bcc94a3 0x3cee07680ef1dbd 0xe641ca82af1c0d)))) (q (q (q (w 0x156625f85589e7b 0x378654381051bc1 0x71454f8afb10b5 0xf246c0844e95f7) (w 0x18d41fb88ee889f 0x3d0659088bc9e7f 0xcfe19f82a70731 0x3d0e35882850c81)) (q (w 0x1444289805b1aa9 0x355607d850680b7 0x154e2b985530b61 0x3d160dd8f030fa5) (w 0x2743bb82d50455 0x6ec3f787d30992 0x8c00c801f0372 0x5545374f478632))) (q (q (w 0x3bc48f415782ae 0x3bd607e8ef4923f 0x4d2772cee514dd 0x187a7a4c50710d6) (w 0xa641cc461f87d6 0x3d36073811e9e97 0x31ca7a7c86b0a0d 0x41c6cb4c738a6e)) (q (w 0x18443ec88b09b2f 0x183c30888249ea3 0x1c3c1408bc8904b 0x2f267a887d914be) (w 0x109420f802f07b9 0x3d4e1ac823e9ea3 0x3d567a887251a61 0x36746e1c4f91b85))))) (q (q (q (q (w 0x1b627abc3f10dce 0xbc04186e91b86 0xfc4373841f084a 0x3b45374083800e) (w 0x370e1708ee48dd3 0x3b96344850b0bcd 0x23627acc5371aa9 0xe641c9817302ee)) (q (w 0x2b0656088ea9eb7 0x32e2330c6610105 0x15c446c4cb98676 0x1b846cb8bc29ebb) (w 0x3d7e1ac8e070e22 0x28bc09b80f51cd5 0x134c26f801a9cd7 0x20b641688749ec3))) (q (q (w 0x179436085711b09 0xbf42f64f638c62 0x166c7604f6593de 0x3d9e46288389d83) (w 0x17c42f980710821 0x187e30f85169ed3 0x171a7b5c3670725 0x3746ce4f6d830a)) (q (w 0x3dc649181389edf 0xe205ec1df0179 0xf6407780a300fa 0xcb41774039839a) (w 0x33b438281cd047e 0xc040878d2f03e2 0x3dce170897d157e 0x3dd62cc852d0a39)))) (q (q (q (w 0xdfc7bbc6c711f5 0x183c5eb88229ef3 0x3df64288f7b8c2a 0x28f2454ce991151) (w 0x130c4124e998b32 0x25413c48259172 0x3e062cc8eac9eff 0x21427c1c5270a39)) (q (w 0x22f408c8f7b14a6 0x141a7bdc8931076 0x1ec407f81a313fa 0x214419588230692) (w 0x153c08e874d06d2 0x1a9463a86b30a42 0x347430886150c1e 0x20ec4498f7b0a4e))) (q (q (w 0x27f42b88b2093fb 0x160c7a049fd9ef6 0x3dec4fe889f0d5a 0x2c860f08dd893fb) (w 0x1b6c39c85551b39 0x4f41914c75800e 0xb8476f82ee827b 0x2f142428f069bb3)) (q (w 0x17c403882049e0f 0x32142094f7b8be6 0x22860c888a09f0b 0x230e42b88c31081) (w 0x14727c3c5951bc9 0x165c7904f898806 0x165c2968f889e43 0xf3c5ac88b29f13)))))))))) (q (q (q (q (q (q (w 0x9400d8b9d1c22 0x104a708c52d0042 0x17c27c5c4970042 0xf3a7c6c651081a) (w 0x21527c7c11d0236 0x3e46423884b180a 0x3e4e3bd809b1031 0x3aa27cac3151c9d)) (q (w 0x64c5cb4ea9868e 0x3e5e2a884468327 0x3e6615082a315ed 0x14727cdc11b01d1) (w 0xd8467e4f9d87a2 0x33fe19e8cfe9f3f 0x1a9c7d0c6931acd 0x3e827d1c55b15d6))) (q (q (w 0x28141de4fa18d2a 0x2ee448b4fa58346 0x1fc404989009f4f 0x3bac18b81fd0462) (w 0x101c0dd85f68fe3 0x167470e49018fae 0xb5c4d54fa98b3e 0x1fbc31987a49357)) (q (w 0x8c1218f450076 0x105c127801f0032 0x3eb63498daa9f57 0x17327d7c31712a1) (w 0xd843b84fb18a5e 0x8c7d9c3571b3e 0x3ed60dd801f0032 0x1dc418082e10f7d)))) (q (q (q (w 0x166451e8ead0202 0x3ede00f80190046 0x109414c8bbf0f75 0x6e42618d11189a) (w 0x3edc3ed4bbf8376 0x7c00c8759177e 0x1d9c5b187ef0046 0xfa43188fb514da)) (q (w 0x640dd85f70be6 0x2efe3f18023003e 0x2efc0dd801f19d5 0x7c00c87e30eb6) (w 0x29ac3ad4bbf8046 0x313600f80190046 0xe52675c33d0f7d 0x1b0c1ab8fb582ea))) (q (q (w 0xfa45ea85110a2a 0x7c01187670bf6 0x3ede0dd87e30032 0x3ee627b853d0a21) (w 0x379a230c46508c1 0x17fc3ab87ef07fe 0x640118b670f76 0x1fa43e68737003e)) (q (w 0x18743318f509bcf 0x1d5457f87be8cc7 0x198c3b687df0bfe 0x33ac1c98de70f66) (w 0x1f3423087390e4a 0x1f8c2fd83e91f72 0x64011801f0376 0x5cc28b4aff8fd2))))) (q (q (q (q (w 0xd6c6f3839902ee 0x3edc7dc846115fe 0x6ec2fd83e9093e 0x31342408ceb0fc6) (w 0x8c3ad8bbf0eb2 0x17ea57fc01f0032 0x6ec3eb8aff0822 0x32fa57fc01f0fc6)) (q (w 0x236c2c48c4d88d2 0x1dc447486a5118a 0x232c2b884911d5a 0x1f34675869114da) (w 0x7c01180190fd2 0x16647568bb49f6f 0x1d9c6758cfd0fb6 0x1d6c12782491f6e))) (q (q (w 0x3ecc00f80230032 0x64011875b0376 0xd0c1ca4249803e 0x9261248afe976b) (w 0x1dc257fc5991f05 0x29b41ab83631b3e 0x6ec00f80190046 0x199430e87de9f67)) (q (w 0x1fbc3ed84c31f6f 0x3ecc3b3864715fe 0x18c400f80190046 0x8c00c87590eb6) (w 0x2efc124801f17b6 0x1a4c6f34aff8fc6 0x187451586670f66 0x3edc25d84b10eae)))) (q (q (q (w 0x6401186470fde 0x1fca5edc631003e 0x1f5c6758bdb14d6 0x1d645df824915fe) (w 0x7c00c80230eb6 0xad46bb42498fc6 0x18043ab87ef0eaa 0x7c00c80230bfa)) (q (w 0x12b462887ba95ff 0x199c33283d3056a 0x39ca5dfc61d1346 0xd741b386a508d2) (w 0x29b434888e9143e 0x1d5c5df876d16c6 0x2bfc4808ceb0a6e 0x1f3400f80190046))) (q (q (w 0x64011875b0fd2 0x18c412487e3003e 0x141c2a786aa95ff 0x1d5461c87be977f) (w 0x17f430087570fde 0x1f8c1248aff0be6 0x64011875b0376 0x180c3b64249803e)) (q (w 0x1d5c0e28a2b0f76 0x1f3c17882f70d0e 0x7c00c802301d6 0x1d540e287be95ff) (w 0x28ac2ee876d0c06 0x141c3ab83d30ba2 0x6401186a70a9e 0x1aaa5edc537003e)))))) (q (q (q (q (w 0x1fbc30e8bff1b82 0x1d5c54f87bb0c06 0x2bfc5ed86870f9e 0x1d6c1248ceb0a6e) (w 0x2bfe00f80190046 0x1a9c3438a9f0f9d 0x141c04e854f0eaa 0x33ac29b85091cf6)) (q (w 0x9243ad85e10eae 0x2f6e00c8023003e 0x1f6c6f3c56902d5 0x6140c881970f32) (w 0xb641cc877711a6 0x1eec04e822f0532 0x90c3e78353153e 0x1db4675824f0376))) (q (q (w 0x2f6c1e98b1d0c3a 0x6e43ab82490eb6 0x234e00f80190046 0x1eec3b883171271) (w 0x6401181c505c2 0x234c3df8939803e 0x17445ed83d30bba 0x6401182490eae)) (q (w 0x234e57f8417003e 0x1d5c178893905ed 0x234c0758ceb0f9e 0x64011875b15fe) (w 0x1eea469c417003e 0x109403a8213045e 0x6e414c867b095a 0x18743b68f5b0376)))) (q (q (q (w 0x18c467583f10c36 0x8c00f87d914be 0x365c59d49398032 0x245c39c87090382) (w 0x23ac28884910e6e 0x176c1ec86850d26 0x24e458e86a50f66 0x1f6452f8bb90502)) (q (w 0xfc43f487cd0ba2 0x38e249cc7df19d6 0x28346f985351eda 0x18a439b8bc90fb6) (w 0x1a942a78fb90b52 0x17843f487cd0d4e 0x17445dc87d919d6 0x15c41f88f07095a))) (q (q (w 0x1a443498bc895ff 0x2dcc5e44bdb8bc2 0x1a9457f8fb90c52 0x1f347838bdb0d4e) (w 0x33ac1f885e10fd2 0x297c14085d11772 0x1ecc3894aff8fb2 0x3b42eb81cb0dc2)) (q (w 0x107c0178f5712e6 0x109402a87cf112a 0x1784302865b15fe 0x33ac3f483f11272) (w 0x1f6452f82810f9a 0x92446987590fbe 0x7c00c80230eb6 0x17b7)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,67),(5,262474119626695511910847709250),(6,13503584177088541343783),(7,218259904036963),(8,1491011),(9,1805979735667294212),(13,119860593524869),(16,119860593524871),(18,119860593524883),(19,702641815212294172),(28,3726571094801131905029),(29,8523301091694270054569),(37,534855084076780021652710031508),(43,391858250309730311),(45,2150187986168168849249794175631432),(51,122607224676495),(53,1035941177416278159),(57,999917328266281095),(65,31133049948873632766033936),(66,2656412220204165152772),(82,454905898461274129),(94,100615380787239),(99,69823350874141),(114,91812442480648),(158,4501284810151336230941),(159,262466865186185465618499870747),(171,418865005472260125),(172,418870503634346005),(175,1153061706366836926),(201,53332622417937),(215,224307217989731),(216,127008023060627),(217,1085494518890438791),(218,9408924968811891458255),(219,8302025743298712903840),(231,262460819671553603842240454660),(232,10773348923201055662084),(233,88255274414892394825711620),(235,11544101029),(236,94569275629700),(237,11275640964),(238,11544076420),(244,463926292795170823),(247,262460819745340580137078677510),(248,10847144907794660253702),(249,727939572700668332718904606729),(251,6789194548878142374023),(258,819750800968704134),(259,17614319690372888063741565640026431525),(260,1035923583082487942),(261,1035927981531652230),(283,8892371076208741654664),(285,824251651279978631),(287,1769972931565568044),(291,436884902143926289),(292,12886237286),(294,98531217785703672605704233),(296,62128782958640),(297,102266259734690),(316,972878684649226373),(319,30239925592079),(321,990910679036272788),(324,1035927981732978822),(325,77380144857966262831538351),(327,9408852893623184015517),(330,131403989049519),(351,4362461201),(366,5192891141994123632034088530215056),(367,8855301951524280041616),(373,4501446951832683716645),(374,3726683693039764267029),(378,7933005276386621128854),(407,9445881514501254799550),(415,292758717542432797),(422,262462633392378466706752110620),(423,9445881489758484709533),(444,869299743725289634),(450,1148522920622260386),(451,864796144299327655),(455,66498889973052344076763197),(474,68010194889103056108527801),(482,80273342496835),(483,972883634733424790),(484,6308945987),(486,1148550411701723343),(487,887298196832829572),(488,896305396087570564),(493,1459208065542299652),(494,1459221259950268420),(499,112163609419908),(509,463924642990972935),(511,6778396717),(512,12027736546106405347334),(520,963883583378350214),(521,1035941177416278150),(522,1035945575865442438),(528,896260311211343880),(537,7416478427923640139924),(544,572019280922140745),(547,15053020595190753755202),(549,923326993851793540),(551,15089860038491833032708),(552,932334193106534532),(554,69825297244231),(555,986377388634980484),(556,69824827506767),(557,119860593524899),(560,51132458672198),(566,14942340133497879494722),(583,38387453479846891496267846),(585,7933005284632488460420),(586,77077913371520365246292130),(589,1040446426780844198),(608,53331481591825),(615,2271892347914856037619194541916176),(637,1751951388109856789),(641,547234787033148138533122474120),(652,72846340934460285912645768),(658,17614238560735380151424580822902341649),(681,436899197472735261),(684,508960089374457885),(698,6778658893),(733,6612318099878378303702498200322054),(745,972895730300788883),(746,4501496501875354517541),(751,62129185521700),(764,72846340961476933524832328),(774,508960090515800137),(779,67076987781165),(780,14899929238),(783,2292174759029812583532866251702276),(786,65799361937179488204363274760380432425),(789,13429734148748914294828),(791,15906472108),(800,13503521126143398363182),(801,13503584177088541343790),(802,13503584176538181550126),(804,132506654990537),(810,1080995317645164718),(811,1144046262788145326),(812,1144045712428351662),(816,2292187139034410029665606368034832),(817,97927160843879767234625585),(852,549494686050787357),(874,1751936540138848260),(875,7121298997546894991409),(876,1769950938648330244),(877,1787965337157812228),(878,633894820470041541673427067048),(879,1751958533056086060),(880,1823994134176776196),(881,1842008532686258180),(882,454892702644117542),(883,56630687752199),(884,270246217769000979),(885,91816133935174),(886,68010194893611054185111712),(888,262460819450183658961102848004),(890,3350805),(891,3318043),(892,21103644531929143198848045331077283846),(893,3219749),(894,3252517),(895,3285285),(896,2028404386586195586886435954900998),(897,15089670863666976956420),(899,3252519),(901,3350823),(902,14352044320389790793794),(903,14499618272979467206722),(904,1783483730447679532),(905,1819512527466643500),(906,1842030525603495980),(910,77380661380308926490812592),(911,594278925824170941534547869856),(912,727939572700690847966047551493),(914,3252549),(915,3285317),(916,3318085),(918,454893802491289620),(920,3252551),(921,3318087),(922,14794766178158820032578),(923,14942340130748496445506),(924,14610298737421724516418),(925,1824007332880343058),(926,1787978535861379090),(927,1801489334743490578),(930,3318097),(931,463926291520200745),(932,981897982156251301),(933,76775054668777454925627542),(934,80273342496875),(938,756685010740740136),(939,80273342496868),(940,900800198816596040),(941,864771401797632064),(947,1143994578694602878),(950,1080944183911415920),(951,963850593599782998),(952,819735405523927094),(954,3911173669917072728105),(955,657604719426961424),(960,104465954168995),(961,633893309312739993541045026962),(968,17614238560735380151424584671998345233),(971,463926290647785513),(978,1035908187637710950),(985,7248248891),(988,1787970838340345860),(990,262470492037476336092465086468),(992,454892702778236933),(994,2990417),(996,56628540219439),(997,1008886589873487968),(999,80273342496820),(1000,62129185718332),(1002,495452590436966473),(1004,495452590638293065),(1006,119860593524836),(1008,9445818456959444811977),(1010,10846928735012546469897),(1011,118210252177591),(1013,56631426015279),(1014,1085491218744877213),(1016,8560329682331811217570),(1022,486444288650321940),(1029,7933005268139679858836),(1035,864791743903596608),(1042,131948576776265),(1046,131949919002691),(1047,47833118335029),(1054,9445602264933595349041),(1058,486444289657053225),(1065,508966136890007569),(1068,986374640124461203),(1069,454900949786730537),(1071,1144032512986611838),(1073,2150098844208105591415719610859524),(1074,69822882502617717389164677),(1075,2150098844208105591414070947512326),(1076,35738289086496),(1077,887309742778802308),(1078,69521425955105635424600198),(1079,51682885427238),(1080,47832917008434),(1081,47833118335026),(1083,1148541615004549255),(1085,11879620740),(1091,3726535066004918345748),(1098,2150185501824687082370019671310342),(1104,292763115588919313),(1108,486447590205202473),(1109,67076987822125),(1113,72846304040972138493558980),(1117,7248289851),(1119,1148524020133838998),(1121,9371810780636921692192),(1122,35738154885149),(1123,463922444504809545),(1124,463924093772251215),(1125,8523595838),(1126,8523595831),(1127,1148524020670759074),(1128,77077323026176458423279776),(1129,110513804828759),(1130,1148536666665377990),(1131,463909248217432086),(1132,463922444504735766),(1133,8523620407),(1134,53332622811168),(1135,69826572509246),(1136,66498963579883003948712076),(1137,51682885394454),(1138,34088551882774),(1139,47832917008437),(1140,8523579452),(1141,463918595878494230),(1142,1013428127551529110),(1143,60480052568134),(1144,14563213364),(1145,13540387581146570522690),(1146,119308286689320),(1147,77077323035185857238147232),(1148,14563409992),(1149,1153061708514517182),(1150,119309897105472),(1151,101709120978984),(1152,1044962120633180246),(1153,1040450275608436886),(1154,572017632124526614),(1155,101167351906367),(1156,628918880136012480395273044022),(1157,119309226016822),(1158,67627347927078),(1159,981897982156275784),(1160,9445818456959310438560),(1161,30240126828564),(1162,101709120962600),(1163,262470492037476332793191841836),(1164,968375087236718727),(1165,423386197419933718),(1166,88521222651956),(1167,454903698095841285),(1168,105015239254048),(1169,9999646748),(1170,101708449873960),(1171,8560262140434176327816),(1172,105015844151461),(1173,972890232944042131),(1174,7010591510958125162646),(1175,77380661375804226412142761),(1176,88517129011252),(1177,963858837386477632),(1178,106113812144224),(1179,88521222914112),(1180,8560023393571181240385),(1181,8302007697010540576904),(1182,69825498669118),(1183,9445746394413442768977),(1184,572019281996005438),(1185,1144019321397624999),(1186,7969930299079227113605),(1187,1144045712428294318),(1188,1040432681274646678),(1189,77379554463061318557016224),(1190,999920078253432979),(1191,9408924951217222000800),(1192,118209849516195),(1193,1143997327339405366),(1194,72845197092194933510815880),(1195,1040445326731427912),(1196,67076383744029),(1197,67076719288349),(1198,972890232944042132),(1199,7933005263191206428817),(1200,35738154885168),(1201,571992890495352870),(1202,7969822190145429897349),(1203,144296838723723621971026709771024144056324),(1204,47832447107091),(1205,2271904730338006202848682145497134),(1206,69823350833181),(1207,19647332235249081842548777),(1208,13503584176538181550119),(1209,32989040255012),(1210,11990861078954968186946),(1211,67627213692964),(1212,12684574828),(1213,572010484829143110),(1214,34088551882790),(1215,831924723608170158329017245737),(1216,571992890495377446),(1217,633898145016018457555637633181),(1218,131953610039350),(1219,9445818464106941382829),(1220,9445818464106941382860),(1221,35737685065760),(1222,67077793128493),(1223,62128917299217),(1224,9445818464106941120684),(1225,131954817998920),(1226,905324691513933972),(1227,67076383940677),(1228,906210194089666827543739220009),(1229,508960089106333704),(1230,508960089106333764),(1231,1013416031379685512),(1232,140203706269759),(1233,59380406452284),(1234,9371594577066536345673),(1235,900799097895395409),(1236,7969898772232433369169),(1237,8892375584756775329955),(1238,122602056810528),(1239,47833118335014),(1240,314473646348514927369418973228),(1241,30240126844950),(1242,47833453846550),(1243,454892702174330888),(1244,995390086119030925),(1245,62870636653085369849487502),(1246,6174507059),(1247,50581561843732),(1248,83016819294246),(1249,72845455256526777146785932),(1250,8523260544995784310824),(1251,67623992074260),(1252,936835043887792261),(1253,35737819324454),(1254,628938828740354846062000013328),(1255,53332622934045),(1256,67077793423452),(1257,67077793030189),(1258,105565801250971),(1259,292766963879641105),(1260,864776894657568821),(1261,67626274054214),(1262,66498889527140998405496868),(1263,53331213131793),(1264,60755311598650543126798389),(1265,69827176357953),(1266,486444288650280980),(1267,9445818464106941358256),(1268,7674638247921580048417),(1269,572013783363952662),(1270,60480052420678),(1271,495452589698629654),(1272,633902376256405123706014400657),(1273,572024230469492830),(1274,569520428081633533429688893576),(1275,66497856833787026402869393),(1276,62129588150313),(1277,1013428677844263110),(1278,7181353014),(1279,1013430327178879174),(1280,972895730301067411),(1281,1148541614467588279),(1282,869298643609600157),(1283,69824827285557),(1284,60480052568102),(1285,109413756493959),(1286,314470321470415540720478142508),(1287,56630419439654),(1288,8486475169635755286696),(1289,972878685790273671),(1290,8523538487),(1291,633883637574137181230851162269),(1292,67627347927110),(1293,77379554481080115515695264),(1294,9445746394416664543327),(1295,8523726942),(1296,77380144799411771631329440),(1297,77380144799408473029337248),(1298,77379554476576516559077533),(1299,8486358059002946265256),(1300,7969898764533436227717),(1301,67077793423420),(1302,12818833502),(1303,972878685320429701),(1304,118760410349661),(1305,990910675210543237),(1306,633898145016036472505312231584),(1307,262473513614020486333089488900),(1308,633883637721715641268445642897),(1309,1148524020201087142),(1310,123709958054038),(1311,1013411082436608135),(1312,8523538494),(1313,5152209941009064983914102859874464),(1314,508946894630821896),(1315,360328106927792145),(1316,9445602261633180622909),(1317,1080963973643952151),(1318,1148541614534877334),(1319,117659959222405),(1320,55617339782623201728381015),(1321,140200686051478),(1322,140202632265839),(1323,1080943079768596521),(1324,101167352037439),(1325,508966136420106257),(1326,56631627399206),(1327,463926292795432998),(1328,72846304040972138493558920),(1329,8855337954475728314409),(1330,1080943082117406761),(1331,12685009052),(1332,8855301925678172479529),(1333,8523538497),(1334,8523726910),(1335,32989040254996),(1336,11275640973),(1337,6510329885),(1338,9408668240540165488790),(1339,69823350931488),(1340,292763116058705949),(1341,92368977051688),(1342,508962288129409041),(1343,1085491218744918185),(1344,348489191385925354324619846342153684394153),(1345,1035937871297044532),(1346,77380661380311127124476073),(1347,119989355976491107170304004),(1348,1080990362929848372),(1349,139650191073343),(1350,508942496181780497),(1351,574469467639091002962252726404),(1352,10469515325),(1353,139652338819167),(1354,900819985864597567),(1355,77077913371508819166044296),(1356,824251100920053800),(1357,4362526749),(1358,100615448461364),(1359,454896551270432809),(1360,77380661164109754017374368),(1361,508962287257034793),(1362,59380406648868),(1363,508960089106317320),(1364,2150190453584585897409895756611588),(1365,7121280977100065587333),(1366,7121271971551084273725),(1367,123314603042287727034376258),(1368,495452590638030889),(1369,53332488708128),(1370,508942496047636512),(1371,869295895434592406),(1372,140202162528439),(1373,7121262956098378498064),(1374,22542538678277),(1375,47832917008403),(1376,3800421132488084480022),(1377,108313439338637),(1378,463924642386993193),(1379,69826371133495),(1380,1148536666665377993),(1381,20272877106370138091793196425368715270),(1382,981897982156210240),(1383,391843407506776071),(1384,1144034165945630846),(1385,8523595835),(1386,7584178256),(1387,508960090045882400),(1388,62129185767492),(1389,2576128490155799620174094440783916),(1390,876604),(1391,69826572492860),(1392,26391030702085),(1393,13423386765),(1394,876636),(1395,53881573171255),(1396,6174507067),(1397,6174498845),(1398,69827176046639),(1399,69825296998447),(1400,277330607695589446404865884176),(1401,486444287844851717),(1402,8302034753246813823136),(1403,2271892346101135253292025345753104),(1404,1040453574210543817),(1405,30528181174660752589791238),(1406,122060220735638),(1407,403602306530467369814730547265),(1408,4685936903971114770473),(1409,247725470584791078),(1410,59380137951261),(1411,6174416941),(1412,6174548027),(1413,62129320009764),(1414,56631425687559),(1415,56631627227183),(1416,59380540940324),(1417,463924644064911433),(1418,463924644199129120),(1419,7181320242),(1420,105007051849766),(1421,77380661380308928101482672),(1422,59380540940356),(1423,55531578957860),(1424,2150098843603716459575852614696964),(1425,69825297129531),(1426,7969961819877565268116),(1427,1148550411634532553),(1428,56631627014151),(1429,4685909895568966672416),(1430,702640713217318928),(1431,69823350923296),(1432,4021845122763840700453),(1433,436892599463755784),(1434,1144031959606591520),(1435,454914694219014180),(1436,4362559520),(1437,88859848212345678522023959),(1438,9408924972109151125670),(1439,508966138299252772),(1440,9408879932265995960510),(1441,127008023060630),(1442,8523620414),(1443,9408924972660920205478),(1444,14966317118),(1445,1040435979809374343),(1446,972895727079120967),(1447,972895723387936791),(1448,7121262964898364047376),(1449,9371815281487770419216),(1450,8264605268565895487526),(1451,9482711927510247915548),(1452,65894390187793823386845316),(1453,2271899778577775274351287710793772),(1454,277332120402588641210264829996),(1455,9408924972108614082722),(1456,6174761020),(1457,1085495069048594558),(1458,1148550411634417830),(1459,14905446628855839596585),(1460,981902380337037398),(1461,1148550411701772486),(1462,972895730301067399),(1463,972895730502393991),(1464,7969930301278451712136),(1465,21103644601263457654040081686669410348),(1466,9408924967160811716770),(1467,454903699236519941),(1468,56631627382820),(1469,463926292258414633),(1470,85771571437601),(1471,127008492937417),(1472,113261375807631),(1473,70126220906306276918108296),(1474,7969898764533436170375),(1475,69825498677280),(1476,122408425186410819356295234),(1477,490945692006064160),(1478,1080973868241920017),(1479,906210194089666827543604756526),(1480,62129185620016),(1481,62129655373895),(1482,8855446076609772716231),(1483,53332622442525),(1484,549501282114150470),(1485,14610298719827592028177),(1486,1080983771162443888),(1487,70125667467949770584162437),(1488,7248511067),(1489,8560329690579020873862),(1490,8560262142083443769477),(1491,9445881515601102094542),(1492,65289669010057028514799751),(1493,1459217411391135748),(1494,4685981960860659916841),(1495,1013429776953188487),(1496,66498484090639526938181777),(1497,1153061708514181295),(1498,35738288914461),(1499,3800484178484821090336),(1500,55531914502217),(1501,122060287959111),(1502,130305551278212),(1503,972885281584545852),(1504,463906499438460975),(1505,463901001544548359),(1506,56631426162767),(1507,7969898764534979756167),(1508,313080715180081920597080500675855549800514),(1509,423386197889835030),(1510,572019281996005414),(1511,53331683303456),(1512,1148538315999994054),(1513,1148550411634417862),(1514,6174695484),(1515,67077457584181),(1516,1076486768202145926),(1517,105564055724087),(1518,122608969900183),(1519,119859250946199),(1520,515044718053547161499015979150),(1521,828762947890700311),(1522,972878685320315013),(1523,77379554490087314904653984),(1524,572019282331623504),(1525,69826572509278),(1526,104465954168871),(1527,534845714311251575383476174888),(1528,1035950524204638342),(1529,35737819324445),(1530,14832099388),(1531,62129185521724),(1532,118209849221256),(1533,569517707998561919609278218388),(1534,69521536635570077278847113),(1535,508962287794004021),(1536,122060287959223),(1537,8523620381),(1538,508960090515644448),(1539,7969822190145429971077),(1540,118761685827767),(1541,8855513643798457016494),(1542,508966138030718993),(1543,1035950523265114246),(1544,8486475169636828758150),(1545,508963389319012425),(1546,972878685320413319),(1547,53332488675408),(1548,463922444504735782),(1549,55617339782617703767531593),(1550,53332153073696),(1551,53332153073729),(1552,8486358059002946240680),(1553,508966138030923824),(1554,62129320009796),(1555,77380144848956865694474416),(1556,53332421566496),(1557,50581897322528),(1558,127005875314838),(1559,77380144799411771631280288),(1560,981897982155816976),(1561,9445746397715736690881),(1562,571992890495377430),(1563,508967235931873297),(1564,508962287592579113),(1565,2251609936497483573855380341899308),(1566,105007723020336),(1567,105007051849750),(1568,1080985420429500528),(1569,53332488675357),(1570,69825498357789),(1571,77380144799411771899830473),(1572,990910678767476869),(1573,9408708772936610529430),(1574,269902968640626434001976442908),(1575,1013431976714698912),(1576,8560262142083443753129),(1577,436900846203306001),(1578,68010268698602297154412704),(1579,1153061708514517214),(1580,67076383744045),(1581,75321446023236),(1582,53332622778385),(1583,9445881516150522241214),(1584,35737685082148),(1585,29140413816852),(1586,72845344589573134576918664),(1587,1008928926910300366),(1588,53332488675360),(1589,972895729294057607),(1590,88517196365916),(1591,70124486732196270763475077),(1592,118761685901462),(1593,905324691513852052),(1594,262471398731841019023376564228),(1595,1085491216597000332),(1596,1148544913069760719),(1597,53332622934081),(1598,292768063391268881),(1599,131398552535110),(1600,9445746397715736297629),(1601,292766964349378577),(1602,122060287959175),(1603,53330676473904),(1604,553998286080999485),(1605,118761685573767),(1606,572010484829003831),(1607,81917643235378),(1608,292763116192899092),(1609,1144037465621381325),(1610,30240126771220),(1611,9445746397715199426717),(1612,81917643251765),(1613,571992890830938160),(1614,122602056712224),(1615,292763115857453076),(1616,128108541313065),(1617,436884902144081949),(1618,50581092057133),(1619,508942496047562769),(1620,12886450351),(1621,391858251249369095),(1622,490917101146767368),(1623,9445746396616225054880),(1624,62127776063527),(1625,1040435979876753577),(1626,1747412049991974916),(1627,2150187981331801415933833607741446),(1628,35738289086493),(1629,4362584093),(1630,101167352062087),(1631,262472305979671133941301526556),(1632,62129185718308),(1633,127008023060663),(1634,65289927187904618030088327),(1635,8301940149613669564564),(1636,9445800424966601416864),(1637,1013428677844263062),(1638,490936345016475718),(1639,262470492332655769768214151186),(1640,1040455223679312073),(1641,633902376145341804362129260566),(1642,9445746381771073061040),(1643,69826371133527),(1644,53331682918429),(1645,14899929286),(1646,7969862727490079981701),(1647,77077913376038257987813548),(1648,69826371084375),(1649,2576128491667288936085707345477676),(1650,17614238560735380151456110419145769004),(1651,905329639316258964),(1652,147019596829555599771721415410340885545004),(1653,10939277373),(1654,252559716987521837668862312452),(1655,72846303896839356083912840),(1656,633902075796053850299794063534),(1657,9445818456959444779153),(1658,990910678700294285),(1659,66498889973067737440952468),(1660,1144037465621504206),(1661,1144037465621504199),(1662,53330676531260),(1663,69825498456117),(1664,262463237744553761983627837444),(1665,17115798285296357108853676720672382980),(1666,1652857348336697348),(1667,1248986025796747394734326425294449235749904430),(1668,51682885648391),(1669,963862685005815845),(1670,6789194545579271716903),(1671,69825297096763),(1672,508967237542551600),(1673,1008926177124515936),(1674,2150150844642001512495151921020932),(1675,436896997912944708),(1676,53332622712861),(1677,77378373754336014173970577),(1678,999917878961954963),(1679,454892702778335252),(1680,8744801627218759721126),(1681,9445746396616157954241),(1682,8191327264454791561351),(1683,139644151234580),(1684,572024230469533775),(1685,423386199232208969),(1686,572004986935435337),(1687,454899300049502253),(1688,119687567288493311217205314),(1689,7423676388582859890083266424193084),(1690,9408911456361258516642),(1691,14765596805),(1692,8117540284314414530693),(1693,130857387474983),(1694,7969862735186661392532),(1695,1144031961619898430),(1696,51682885509175),(1697,463904850171043881),(1698,109408320004134),(1699,549493036447842323),(1700,1148522920622260288),(1701,130857454854183),(1702,963883583378350217),(1703,8265123243004034801759),(1704,454892702644117512),(1705,53332152950839),(1706,120960776175773),(1707,118209849516198),(1708,14610330271413866733609),(1709,972878685320405128),(1710,17614360210620208143006427687684194308),(1711,3959857188),(1712,328789163828871185),(1713,8523710556),(1714,1783483730917580844),(1715,34156176199688194714189870),(1716,4501275802401721557015),(1717,463901001410486280),(1718,1013416031379587205),(1719,1013420430030471301),(1720,77077802659537873295491262),(1721,463918595744276548),(1722,14832099436),(1723,62129789771824),(1724,69822679760918),(1725,83021651173426),(1726,2150158273491089243907087965470759),(1727,7969961814929762943112),(1728,51682885427219),(1729,121502545084448),(1730,51682885550135),(1731,534850247008262334054359171206),(1732,572008833883758630),(1733,35738289086512),(1734,55531914371117),(1735,7248511027),(1736,9445818456959444656288),(1737,2150158270771006118245676999958572),(1738,2150190453584401461496005454520324),(1739,14647106643980540108804),(1740,8486502191785355886792),(1741,262470492037476332793661726766),(1742,126112335646474244),(1743,118210252169382),(1744,8486475169635620995239),(1745,1652879341253935148),(1746,311994743918519647700338982956),(1747,1035941177416278183),(1748,90713736257586),(1749,279808000370424893023302664236),(1750,508963389520125993),(1751,8523710524),(1752,2576140873485902440565880637571116),(1753,97315973308454),(1754,572010485164728400),(1755,37178380014216030353473580),(1756,463922444504735795),(1757,238715522013962260),(1758,508966136688746544),(1759,7969822190144960209031),(1760,118757188673605),(1761,2213857015963588902918),(1762,12818833505),(1763,77378373727307818265993313),(1764,53332622925904),(1765,91816603738213),(1766,2576121062515490093894552107974694),(1767,572024229798355023),(1768,572013783632502857),(1769,277331515939669825596911108140),(1770,4058770141607484596265),(1771,1013431976714641553),(1772,17614035662355989179312936250324959236),(1773,7248535643),(1774,7248240693),(1775,2190762707686417882119095995187244),(1776,14647138180724012105732),(1777,2150158270771006118243477641109550),(1778,1153061707239137463),(1779,8301881597870711406732),(1780,262474118076930293647676858374),(1781,67077793497165),(1782,52232104517700),(1783,391853304319385607),(1784,20273019120384028198309662186038214700),(1785,14905541226988472623148),(1786,12818833495),(1787,14966317111),(1788,495452588557656105),(1789,140200686051494),(1790,35738289143825),(1791,106113677393948),(1792,680100174420918345),(1793,9408852910117402279988),(1794,508966136890007593),(1795,14905446628856175190060),(1796,140200685887542),(1797,1144020419029745692),(1798,8523210791),(1799,2150158270771006118244576951386156),(1800,4564081967666118052877509807964262),(1801,69823436013043914066395305),(1802,1157565304919687264),(1803,391858251249393671),(1804,1085491218744901801),(1805,77077913407542564389929117),(1806,119860593524788),(1807,633902376256405123706484179104),(1808,508946894765039623),(1809,360328107061862407),(1810,981897982156013608),(1811,1008892638194090080),(1812,9445602261084029599901),(1813,59379802447925),(1814,67623992074276),(1815,16616688747296235092697038377055305734),(1816,2150098845719558045365482201071620),(1817,756690503667785768),(1818,50581561843748),(1819,77380144848953015792959657),(1821,123705863176220),(1822,1153061707239252167),(1823,981897982155915292),(1824,1148550411634614494),(1825,8301940157861751685255),(1826,123705862881296),(1827,508942495712141344),(1828,10847144917140509089798),(1829,572024230469156911),(1830,490925348289396781),(1831,72846082535910472508784797),(1832,572024227247915055),(1833,572019282331172911),(1834,10884056434532395089986),(1835,4169401049955797368837),(1836,68010047270111171421732997),(1837,131948711026740),(1838,2251617368972795316747496375877660),(1839,140200484135007),(1840,17614360247763850483992877236247306267),(1841,77380144799410672119316625),(1842,490934695480574020),(1843,572024780225306694),(1844,58337681405931764137042065),(1845,628938828740395385057327620222),(1846,572024230469533743),(1847,495452590436704303),(1848,508963389318815791),(1850,1013431426018943123),(1851,572024227046481959),(1852,62129655373872),(1853,574473699433001609407595872390),(1854,77077839584549018143350918),(1855,7342632904284024488068),(1856,91812912341014),(1857,21103786620225480697436294949256937516),(1858,65289669037080275546398856),(1859,9445818456958035304617),(1860,77380144799410672119685280),(1861,77380144848956864352297136),(1862,77378373727307819205804189),(1863,1182079708142305030480018038910642300788211735),(1864,262474421489161483201370275844),(1865,17614360195764928077432756408097587204),(1866,127558852329583),(1867,436889300593090577),(1868,140202833797270),(1869,4169401049959085973521),(1870,1085494517682479270),(1871,8892407130847169839230),(1872,999920078253678749),(1873,2576128490155799620174094575067180),(1874,2150158270771006118239079124811820),(1875,6789108966739917545608),(1876,29140413947945),(1877,328789163828887559),(1878,14899929271),(1879,153825243944818340661019213899207897399302),(1880,311994441502579288907440308268),(1881,7969714098256210960517),(1882,1148541615004549172),(1883,15089945617330784911409),(1884,544753163818933820264635596944),(1885,9408663730893022838934),(1886,9408668240540165521570),(1887,77077544224957611994587298),(1888,9408920465212465315952),(1889,990910678431998085),(1890,8117414157133615865989),(1891,67405252188283597323616392),(1892,62127776047141),(1893,572007736318550042),(1894,14905446626656480772125),(1895,114912388489348),(1896,32989308690452),(1897,8523143429417253658646),(1898,292763115857379348),(1899,423386197420032007),(1900,292756518183510024),(1901,887264655956156457),(1902,1747451636101980164),(1903,17614035657403322253988199937570127876),(1904,51683154124822),(1905,69825095983126),(1906,495452590235639891),(1907,571987392802971689),(1908,756683909819277361),(1909,127005875314835),(1910,123155302629472),(1911,7121271975400181088406),(1912,262463237855265752723526688774),(1913,454896551404675113),(1914,131951395651696),(1915,463922444504588329),(1916,2150187976797813011479619313131526),(1917,144296673138186089538664762078392423350311),(1918,463901001544704022),(1919,463901001746030614),(1920,72846562322414617354330238),(1921,1085478024068276390),(1922,9445818439365111021737),(1923,463918595811434566),(1924,7379454290852376666167),(1925,139650796011693),(1926,277330607695589446404731625488),(1927,887268506998317097),(1928,360328107062009873),(1929,9445881516150925041883),(1930,3800484190580187258921),(1931,454917443333464069),(1932,8264961052936457691189),(1933,9408852908468805959873),(1934,1148541614803255489),(1935,1153045214430617793),(1936,77379554481080116186833097),(1937,9445746397716005101769),(1938,463918595274448951),(1939,122106193731488467680346156),(1940,436891499951816733),(1941,53332488675393),(1942,1144000075715584033),(1943,864776896872185889),(1944,85768416952353),(1945,28412966742125985145077764),(1946,7969930299079227113617),(1947,9445602264933259935889),(1948,4685981958111276490793),(1949,17614035657403322253988199937570218005),(1950,122105677222655503660146720),(1951,508963389520404559),(1952,17046528094),(1953,906210496653181138927253831743),(1954,1085473624411103304),(1955,72542670381288156102795336),(1956,544758906069052577858347663492),(1957,97311141625888),(1958,963870386218524806),(1959,66498889896492249520439428),(1960,11953940563712092479558),(1961,118780872779649556926545964),(1962,17614299425299583302691257629165535298),(1964,120959769542813),(1966,1004359347591520278),(1967,1182079706313987707294388824990926874981056516),(1968,1085487370991116421),(1969,633902376145377837557194612775),(1970,4058747614811174461495),(1971,8486321985118030757917),(1972,8781695141207252517064),(1973,571992890830880815),(1975,126113435359428612),(1976,7969822190144019922972),(1977,144296673280162957671179105701973771796520),(1978,1148541614467653830),(1979,1148550411634352318),(1980,1148550411634352311),(1981,8781695141205104771240),(1982,1572971),(1983,972888032779878533),(1984,140202833797303),(1985,123709958054086),(1986,69521425955105635424600263),(1987,9445881507354026451127),(1988,123709488226505),(1989,8486484173537817460935),(1990,1148545463832207567),(1991,7932987261437885997188),(1992,72543814219048257260617760),(1993,75321378766864),(1994,8892344059559316570269),(1995,123314344747336098625716290),(1996,17614096561584327188257083269163917359),(1997,968374535534575763),(1998,67103352950414751847989380),(1999,53330676514871),(2000,4538408008819061309486),(2001,279807395686100108130711355421),(2002,633893309312767021187264168093),(2003,17614319710183555543584999817018196012),(2004,1148540514956050484),(2005,7416460405278994587759),(2006,304567405914248757810381144108),(2007,118209782292643),(2008,9445746397715669581984),(2010,427877702889340951),(2011,89617781866576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2516781,get4 s2516781 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2516781 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1428a84f90db1 0x22545ed87e51a06 0x107c01780550f9e 0x83432d8aff084a) (w 0x297c30486050502 0x24e43ef85d10fb2 0x234c3ac83f119d6 0x8c3ad87e90f9a)) (q (w 0x9242f0801f0032 0x3ab460785228fcb 0x2efa469c52b0232 0x1cd249cc3d30bae) (w 0x37c39f801307f6 0x1fa43e68b310a7e 0xfb420f40138ba2 0x1a4c48b83fb978a))) (q (q (w 0x2c740098b090d4e 0x72c0758939039a 0x33ac5dc897314de 0x174429587e90f9a) (w 0x234c3b882e11782 0x642f0876f082e 0x643ad8023003e 0x4e124801f0046)) (q (w 0x8bc29fc29912c1 0x2ffc04e876d0c06 0x25cc3ba89390f76 0x14ac3f481bb0372) (w 0x8c00c876f19d6 0xd46ca473f803e 0x1d1c54f83ff14ba 0x148c3aa839307d2)))) (q (q (q (w 0x367c08c8faf06ae 0x1f340dd873f0ee2 0x1dbc675852b0fd2 0x1cfe00f80230032) (w 0x1dc40e28faf0f75 0x640118a6f05ee 0x3ac39f4961803e 0x643b78ceb12c2)) (q (w 0x4c3e9801f0046 0x8c00c875b0492 0x4e3df87df003e 0xd8c5808b4d1b11) (w 0x167c22d473f83ce 0x15ac62a49618b3a 0x2c06245891695ff 0x7440f68b290605))) (q (q (w 0x1f3438886fd0db6 0x202c18d4b298fd2 0x1f940094b4d8266 0x1f9663180268027) (w 0x329457580ed1651 0xd242ad8a6f12e6 0x1092594c2e10f82 0xd240134bbf898a)) (q (w 0x3ac07d87e4978b 0x1f9600f80190046 0x8c18c8efd0ea9 0x2f6e009801f0032) (w 0x27bc1f88c730fa5 0x79c7b187e50f76 0x1d9c5ed830306ae 0x47c50a810d11ce))))) (q (q (q (q (w 0x6417082f90fae 0x9a607c01f0046 0x66c73887db1652 0x2744ca87ef133e) (w 0x1e5c3dd83191e8a 0x8c3e987570ba2 0x2ca6009801f0032 0x9c62ac4c319b1)) (q (w 0x6140cd87db0fde 0x8ac09c899f05ae 0x6e400f80190046 0x1f6a66cc0130376) (w 0x14742b8859918ba 0x14ac263842507d2 0x8c04c877700ea 0x3e0a675c01f0032))) (q (q (w 0x6a42cc8a230826 0x15c45dd4d038a56 0x1f6c2628c5d084a 0x1ddc675876d1a06) (w 0x8c66c80750132 0x1784009801f0032 0x1f7a5ddc4170a56 0x8c5dd87550f2e)) (q (w 0x2eee594801f0032 0x1484291859f0825 0x105c5dd8bdb0202 0xb842f087e51652) (w 0x2eee00f8c0f0a56 0x1f6c20984971865 0x23342b885830a3e 0x2f6e009801f082e)))) (q (q (q (w 0x3eac17a8ac71269 0x40418c8bdb0fa6 0xdd46a183010f76 0x303c2958bbb0fe6) (w 0xbd617085e10026 0x24d617087e51651 0x4c18c8ceb19b1 0x5cc6024b298a56)) (q (w 0x79c1818d4302fa 0x1fbc3f28b290eaa 0x4c36486c70fb6 0x6417a893505c2) (w 0x1fba3f2c01f0046 0x160c3ed86cb11be 0x1f943f98375119a 0x19923f2c2f50026))) (q (q (w 0x179427b8f471ace 0x15f46c2851311b2 0x79c3ed87ef0f76 0xdac1b886c90d8e) (w 0x43447387670606 0xbd43f287d7142a 0x6417080130f9a 0x16da3f2c01f0046)) (q (w 0x2b1a594c5af02ee 0x36240f387bb1f56 0x2b1e00983750b06 0x116a5ddc4970825) (w 0x17342b0856709a2 0x159c50d4bdb8b92 0x166c2ca845b1437 0x1e025edc6c917b6)))))) (q (q (q (q (q (w 0x1f5c70487f31bea 0x1dc4009831512a2 0x1e0600c8023003e 0x18cc46f8be313dd) (w 0x1f963f2878097c7 0x1efa607c32b17a9 0x2b1c3c047e58fca 0x24d43df47818fa6)) (q (w 0x8c3c087671c12 0x1e060098019003e 0x19a249ac5810b5d 0xa6416b87ef0c6a) (w 0x2b1e0dd81b90456 0x1db436382db0781 0x1ddc1ab8635034a 0x1d540408d431bf2))) (q (q (w 0x8c2128075158e 0xfb4257801f0032 0x4c70487e50f02 0x1a0c6e74ac78f7e) (w 0x18f43c083ed0bce 0x1e063f28ac70fe6 0x382436482f50f9d 0x6400987810fb6)) (q (w 0x287a17ac01f0046 0xbd43f9863d0b22 0x2dec3ef42f58fca 0x1dc418c87550fca) (w 0x8c00982f5062a 0x3ec217ac019003e 0x4a3c0c6c90b32 0xc544a847e5871a)))) (q (q (q (w 0x32410682ba92a3 0x1c642f984250c16 0x245c11f87e3091a 0x9ec3188ddd1b56) (w 0x1874335866507fe 0x196c3e785570aa2 0x105c3f487cd0376 0x8c3ab87e50986)) (q (w 0x30142d7801f0032 0x1f962be87198986 0x8c3f2852b0edd 0x1efa563c01f0032) (w 0x107c1ea89171bba 0x1f943b7851d07d2 0xffc248827b158e 0x18746ed866b0cca))) (q (q (w 0x7c00c80230eae 0x15c426187e90f9a 0x153c7ac47198e32 0x211455283d30f9b) (w 0x1f8c01d8755038a 0x93c121801305ea 0x1874011801f0032 0x1d5c3e783490f32)) (q (w 0x6401187190fa6 0x2a8c3df4799803e 0xec3aa87570f32 0x90c00982f50fc6) (w 0x6438c87d3049e 0x2e8201dc01f0046 0x15a4283424f8aa2 0x1e661ba8d428e33))))) (q (q (q (q (w 0x17223f2c5971f05 0xc2a3f4c5930ac2 0x2b1e0dd8df5062a 0x1dc25d0c0130fe6) (w 0x1fcc5d08cd9942a 0x2e8600c8023003e 0x3eda5edc53317b5 0x116a675c5fb0c62)) (q (w 0x1732681c5670ac2 0x3c74681859b09fa 0x126a6cfc1a90d92 0x33aa24dc1bb092e) (w 0x367c256849b0822 0x6a45ed82f50fc6 0x142401d87db0376 0x10465d08013003e))) (q (q (w 0x1f8c2e4849b1a05 0x1b2417a81a90f02 0x1f6c2cc85270026 0x64208876f0076) (w 0x35e224dc01f0046 0x4043b88ba185c2 0x1dc46fb8a3d1d5a 0x1f3c01d87db12a2)) (q (w 0x126c3f984110ede 0x4c00f80230032 0x104631086a28077 0x353a24dc54f0d4d) (w 0x114422b8f9d0a5e 0xdd43b84bdb8896 0xf442914ceb8232 0x353e2958ceb0076)))) (q (q (q (w 0x17dc2f882930cad 0x14ac5a48f9c8527 0x3cd232bcd4f0076 0x132448787770a62) (w 0xf3c22b84ad0986 0xec225845107a2 0x141c07d8e3e9a9f 0x16bc2da854f0312)) (q (w 0x344c6a78571079e 0x114432b87670b32 0x14ac01d84570896 0xec1e88cdb0caf) (w 0x2a940758a309a9f 0x1d5c30e81c50ffa 0x19aa518c03b079e 0x14dc5184d79856e))) (q (q (w 0x112c2288457121e 0x18743ee4a318076 0x15442bc89169b3f 0x16dc2da827b0aae) (w 0x38b2704c6650cd6 0x38e64e983470396 0x114422b8537121d 0x36aa739c03b0896)) (q (w 0x19940e586930aba 0x2c446ee8a2b0d56 0x24ba77ec3490c3a 0x3bf43d2492f8d92) (w 0x10ec01384ad0c02 0x39cc04e8f590872 0xf441e783c50eae 0x112c2288457121e))))))) (q (q (q (q (q (q (w 0x39ce51887550076 0x15a401383490d55 0x66c4ca4efd8a9e 0x38ac5668f358632) (w 0x1d5c30e8efd0ade 0x114422b890f0a0a 0x28c43aa803b0896 0x14163e78e730a9e)) (q (w 0xcdc1a58e6d122d 0x7c2518c55d0aaa 0x182a0f8c3eb1caa 0x2b362fd85f103fa) (w 0x39b627b8ddb0a21 0x344c71f85351aa9 0x35562a785510aaa 0x39ce26185730b5d))) (q (q (w 0x35543eec9d10fb9 0x112c22883cf0d26 0x1f7277ec03b08ae 0xec22b844b08a2) (w 0xf646cb87708fbb 0xfac68b8acd0a2e 0x1c4448b87a50b56 0x18c413d8dab1c12)) (q (w 0x1874332866b1bba 0x155c3e789d30eae 0x1d3432d84c30fba 0x2da420b83d1078a) (w 0x115c22584511a9e 0x1f7677e85050076 0x1d5c01383491455 0x14d43e7850701f6)))) (q (q (q (w 0x112c22887dd1a26 0x2b3601d83cf08ae 0x153c2b48bc50d4d 0x1f7468987cf159a) (w 0xec22b844b08a2 0xd246cf86aa8fbb 0x115c2258451004e 0x130c60b4acd8076)) (q (w 0x353c5b48505178b 0xec22b844b08a2 0x1c6629a87189b3f 0x2b3407d8d9f1a26) (w 0x115c2258451079e 0x34aa566c7cf0076 0x9ec70489170b56 0x176c332866b0396))) (q (q (w 0x344c3ab84c30aae 0xf143a685070a6a 0x1a5434286831dfa 0x153c3e787dd0d36) (w 0x353c5b48505159a 0xf3c22b844b08a2 0x1a7c3e78c8f0076 0x14163ee8687159a)) (q (w 0x321234dc3171979 0x164c64247dd8b2e 0x23de0d488f6959b 0x1a92647c6850a29) (w 0x32f638a8d670696 0x358c6948a311455 0x1dba518c61d0d22 0x1dba695c111022a))))) (q (q (q (q (w 0x1dba6a7c08f010e 0xe426cfc0890126 0xe462e887eb161e 0x2ede2e887eb176d) (w 0x275a4dec9bd153d 0x62c1cc4197832e 0x2cd277ec2b31c13 0x3d160c2855b0a12)) (q (w 0x86c1fe83f10109 0x22f44078aa90bd6 0x22ba042c8b710f2 0x14421fec80f038a) (w 0x22bc3138e911526 0x1a1428488bd116e 0x3b435586a70d26 0x156c1a48d2701de))) (q (q (w 0x1cbc68b85ba9e8f 0x1b6c36c87391a62 0x17fc3f888411956 0x18742eb86271182) (w 0x6f443c88bd0fe6 0xff47a388af0bc2 0x1a1434980ef01da 0x38d43558d270d0e)) (q (w 0xff62ad83490d4e 0x1cda36ccbb7122d 0x155c2db47f187d6 0x9bc6784d178972) (w 0x3b0a678c24104c6 0x12740674d27809a 0x3d1e0cf8ec381b2 0x13d2162c2c51409)))) (q (q (q (w 0xad46c54f5788e2 0x3d8e1708c609eb7 0x9ac5214f6d9082 0x38d2521c241048a) (w 0x14d40de8d270a9e 0x15947a3801a9f3b 0x159400d4fab8ada 0x2f7c0b14faf8ada)) (q (w 0x1edc42b85650336 0x9ac71a8349067a 0x153c41481d7048a 0x14ac42f8d270092) (w 0x27ea0ebca71037a 0x158400d4bdf881a 0x3ece69385671f63 0x240c7dbcb79116d))) (q (q (w 0x148c67d85209207 0x38d267dc52b1a4e 0x33ec0ed4fb98692 0x3eca67dc1d70b4e) (w 0x22940ed85271996 0x14820ebc1d719f6 0x7f41884ccb8b26 0x68c42b83891eda)) (q (w 0x104c074814b02d6 0x103c7db43898ece 0x9b43a483df0712 0x127c120824504d6) (w 0x148c290882903ba 0xf4c45781bd0a02 0x240a1c4cccb009a 0x1d261e988af037a)))))) (q (q (q (q (q (w 0xf9c224844d0e95 0xe2602683890e92 0x14ac1c4804d10bd 0x103c07a87668713) (w 0xe2427f804d0a46 0xf4c45781bd1f6e 0x3edc45744ff83ae 0x1d2e0de89128e93)) (q (w 0x20a2481c5df1181 0x13fc7c788410e96 0x1fcc026838901d6 0xc64368404d83ae) (w 0x7741318cf10466 0x3b343db438983be 0x153c2b287291c6a 0xa469383db1052))) (q (q (w 0x23bc23382810712 0x17442ee85db0bd6 0x101c26f88b715a2 0x10fc28c83e90806) (w 0x22f4301809d0876 0x75c02688af037a 0x153c6604389882e 0x384c24c829289ff)) (q (w 0x1b462038b7f0c02 0x13fe46084ff0a0d 0x1b4445b8b0b1181 0x13445781bd0712) (w 0x3ac4f2438983ae 0x2304414861d09fe 0x24643b344ff837a 0x1edc42b80f70626)))) (q (q (q (w 0x244c1a4833d1082 0x12441480eb05ee 0x16da368c1d7037a 0x1d2e0c2819f134a) (w 0x129433d82270271 0xa046d242278932 0x22dc2e885eb11de 0x120445e83e9081a)) (q (w 0x89c112867a9233 0x246428e8499094a 0xb5c4528ad10e96 0x215c2b4856d0aca) (w 0xd2419e83350f6e 0x20a430d86291c6a 0x1b44283854f154a 0x222c27f865b037a))) (q (q (w 0x22bc0eb804d0712 0x75e2b38e88809b 0x288c0eb87e915a1 0x98412d8398844b) (w 0x136295804c844f 0x34f21c4c35711c9 0x2cd445244a59cd6 0x38c073816289ff)) (q (w 0x5ac2a4814c8da3 0x11413681dc829b 0xcd4590474b82d6 0x269668286429233) (w 0x27961a586230d55 0x16d2585cf631051 0x31844144cf19526 0x11b41fb851099f7))))) (q (q (q (q (w 0x11a42aa8713122e 0x1a9435388b704b6 0x22f4343868d1966 0xc5c59c8cfb10f2) (w 0x9dc1ab81bd1082 0x22641a18399072a 0xbe44614cb3809a 0x230e6598343071a)) (q (w 0x6f407582f71051 0x203c55a88c09967 0x69c04d80d899f7 0xe6414c82b30f2a) (w 0x33ec40784e914e2 0x15e42318af69a0b 0x1a4c3558d190b6e 0x156c1cc86a70566))) (q (q (w 0x22f420b8d05114a 0x33ec32d880f10f2 0x121448b4d058686 0x3ca42a98d191612) (w 0x20a26d2c55b0b6e 0x2b0a709c1bd1c6a 0x2c2c6be4ac384da 0x36403a82190846)) (q (w 0x155428383d31586 0x13bc709854f0aba 0x36944528535034e 0xa6c15387951966) (w 0x222c1cc82990566 0x230c4078cfb1a0a 0x21e445e814f0686 0x230e0268899037a)))) (q (q (q (w 0x2b0e04c803f03b5 0x33ee03a8ed9101d 0x3d8c1ca8a591081 0x33c2682c829067a) (w 0x87c6824cf1898a 0x2b0c3ca8cfb0446 0x3d8c4a9421f837a 0x14d40ce81311052)) (q (w 0x88e07d8cf1114a 0x39c63983171ed9 0x774135826d02d2 0x5a607d81bd1052) (w 0x13fe2a7856909fd 0x6f4111888b02d2 0x254c6164169843e 0x88e3a48d531082))) (q (q (w 0x21ac3a4cf6d1051 0xf4c11188a5198e 0x88e07d87f31eb2 0x3ec0ce823b0e91) (w 0x22945498c5c8477 0x13fc111888b0476 0x22640de81690ece 0xa8437882f682d3)) (q (w 0xe6417182e5055a 0xa4414833d18c2 0x1340de88bd02d2 0x34220b4c8c30f6e) (w 0xb9417b8d9d1526 0x3e744528c610d1a 0x6f40148829067a 0x88e461804d1132)))))))) (q (q (q (q (q (q (q (w 0x21044a98317025d 0x88c27fcb0b0477 0x6f40b487950332 0x230c3db821f01f6) (w 0x141c435831a82d3 0x14d42b481390262 0x88e07d838d0fe6 0x5ac193826b06a5)) (q (w 0xe34538832782ca 0x153c795435381f6 0x226411188a506a6 0xd042a885248447) (w 0x3cac60f88dd057e 0x2a4c3ca8efd1672 0x22f40ce8199114a 0xc9a1a9c89910f2))) (q (q (w 0x1141c68f2b0a9e 0x14d42b48d26864f 0xd4c1118327114a 0x3ec10f8169101e) (w 0x13444c88c30f6e 0x87e0c788a482d3 0x87a111cd270a6a 0x76c111821f8ad2)) (q (w 0x61c3db422382d2 0x88e0b48223064f 0x3ec0c281bd09fd 0x27540b54353864e) (w 0x1140ea84ff82ca 0x3ec0c2838d06a6 0x87e193821f064e 0x87c04c818b0f29)))) (q (q (q (w 0x3620b4c1690446 0x12b43ca81850132 0x9b42d78c5d0b62 0x15f444581dd04c6) (w 0x12b44f48794843f 0x16bc62e85b116a6 0x1144578aa50c3a 0x15f40de821f007e)) (q (w 0x8dc45b40459116 0x24b4080812911b2 0x1b343a58a05073e 0x1edc07d8e290336) (w 0x222c022854f0ab6 0x210418c87f30a6e 0x1eda022c8a50afa 0xc641e384a51e8a))) (q (q (w 0x33747a28e0a843f 0x11410f89530092 0x3372022c841114a 0x254c25240498092) (w 0x77210fc3191082 0xc644cf82211486 0x6a4024821f05f2 0x244c41442218a6a)) (q (w 0x12410f822101d6 0x215c0de85350352 0x31743ca404982d2 0x4e410fc0991526) (w 0xc6407d89951116 0xcd477c42218336 0x236448d8ed7068e 0x2a4c170897311ce))))) (q (q (q (q (w 0x226410688bd0476 0xbe402242238202 0x4a41118899149e 0x3ec4ca888b037a) (w 0x1edc110819b0632 0x229444c882907fa 0x87c097404590ae 0x66c4ca888b008a)) (q (w 0x20a41fe87b701f6 0x226418c8049114a 0x1160b48857009a 0x15f46c0404983b6) (w 0x244c1708acf1b3a 0xc54414884107fa 0x124014803f025e 0x203c0b48857037a))) (q (q (w 0x13444c88a5008a 0x3ec1fe87b683b7 0x87e02688991052 0x3672110c2f9149d) (w 0x222c17983f309f2 0x14dc47185170a26 0x210418a81391526 0x124014803f0442)) (q (w 0x5a442b81bd07fa 0x13444c8101043e 0x229410f81db1052 0x1edc5498b968093) (w 0x229402481850336 0x1260b48857009a 0xee44a982f90715 0x379c3db404d8266)))) (q (q (q (w 0xc5442089730692 0x914131826b009a 0x14d40de81d90482 0x3e72026ca710352) (w 0x349c2b487b70692 0x32ca026c535009a 0x13407d87b70692 0x215c02280491052)) (q (w 0x284c187404582d2 0x29bc4208953062a 0x1d9c3db83490352 0x3ac41480f501f6) (w 0x254c48440498a6a 0xb8454f88ae809b 0x169c20b804d02d3 0x31d45b0404d901e))) (q (q (w 0x270409841d98e72 0xf720edc0750422 0xd240b4421f88be 0x254c69e4169901e) (w 0xe3c6e142219082 0x14d42e385711b02 0x15a42838ecf0ad2 0x105c56781690f6e)) (q (w 0x12411082e1101e 0x240a0b4c5350352 0x141c1e988af038a 0x88640785690fda) (w 0x8843db83490099 0xe3429a81691116 0x320a024c8290092 0x2284407404d8686)))))) (q (q (q (q (q (w 0x26f46e0885a82d3 0x20a419e8221915e 0x12442b880f0a6a 0x2141ab8b4a8447) (w 0x21044a9829b0726 0x70c34582e305ca 0x29bc028816910ce 0x1d9c3db82f705e2)) (q (w 0x3d407d8c9f067a 0x215c11180eb1052 0x203c43c88bd0092 0x1edc44388ae8093) (w 0x203c075882901f6 0x14d4110880e810b 0x20a2042c0851052 0x3312042c085067a))) (q (q (w 0x1b2c1124169862a 0x203c55188ae8443 0xed41ef8ad08447 0xf1c665850719ee) (w 0xd243db80fb0ad2 0x230441482230656 0x21442b81a90442 0x14d4024889910be)) (q (w 0x21620388b28093 0x3222110c0fb0f6d 0x13e468a42238d06 0x8962ee868f038e) (w 0x2bd211bc0fb0e31 0x62c63e423b8ad2 0xc9e3628b1a85e7 0x207a1a9c62d1d15)))) (q (q (q (w 0x18c471b8a8311de 0xe2e41084e30cfa 0x24421fec6470c11 0x159c1c583fd0352) (w 0x138c33e86470d02 0x56c1c88e6088bf 0x1e7454885e7067e 0x28407581610ba2)) (q (w 0x11fc2838185103e 0x159c29983df1222 0x117c3fa83fd1026 0x117441188150716) (w 0x191c41086810c62 0x148a050c4e30cfa 0x114c2b741618226 0x544353438b8892))) (q (q (w 0x16c427b86930a8a 0xe462ad8d310e72 0x6a1fec55b1885 0x387222fcb590806) (w 0x12962a3849908e2 0x3872378c5611c39 0x1af238cc4e509b2 0x159c70e42dd85ba)) (q (w 0x1d2e0d38e628e93 0x21e608b81130f9d 0x2722443cee90099 0x230e04a84d51d0a) (w 0x3872481ca151035 0x164c484c4d709c6 0x1d22496c5c90b9e 0x24b42b0892d1446))))) (q (q (q (q (w 0x18c42748988925b 0x208452e8a091506 0x15c46174953903e 0x27063ea8a1f1032) (w 0x13bc40c8f110ef5 0x17944c484ad09d2 0x75c4a989c10c62 0x208440f85d10fea)) (q (w 0x18745d649538a6a 0x254c4eac8271383 0x6a441087f5103e 0xd5c4bc83be92a7) (w 0x19fc30d863114da 0x254c16b86910d02 0x3f450987ce8d03 0x267c29a8d5b0466))) (q (q (w 0x2a0c2128075122a 0x1a0425684e91032 0x254c16b820d071a 0x2a242c78a1e8d03) (w 0x1a060d4868112a7 0x2f8a4bcc2c903b9 0x254a4f4c5ed03be 0x1a8a340c6810d96)) (q (w 0xdbc65e8d670abe 0x111c39a875106ee 0x149c49647358d22 0x24b60408d6a8ea3) (w 0x206c36581a90ea1 0x1fd440f89d50d02 0x103c5b649539042 0x290e0af85cc93ab)))) (q (q (q (w 0x29c60cd8aa11d19 0x151c2b3859b1c39 0x2b0e155866a9543 0xb1650b82c51471) (w 0x1e0251ccc3f077d 0x2bd61c6881d1262 0xb6c410892d0ef5 0x24b63df829916be)) (q (w 0x8dc2b480fb1d71 0x24c43a84b0b940a 0x2a446414b4b903a 0x248c0974b538f3a) (w 0x2d8669b887896b3 0x2f425d6cfa90a41 0x277c3bd4be39f0a 0x30fe1b488ca985f))) (q (q (w 0x10c41f34c7d8ae2 0x3002218c50708de 0x305c40e4c898a62 0x12b470e84d1193f) (w 0x2dfc40d84710a9e 0x158464f4cb3894a 0x12b45bf881b1966 0x1bc2659c4a50a9e)) (q (w 0xac47d346f188e2 0x1a0c3498695054a 0x207c30e89d10cd6 0x12042568823102a) (w 0x153c37884d90ef6 0x1bc66598819104e 0x153c662c4ad182d 0x206a663c6f1103a))))))) (q (q (q (q (q (q (w 0x1bc45ca8cc719b6 0x1bc66598471094a 0x1bc4484c5611211 0x315c36388129967) (w 0x236c2db8829031e 0x315a663cc011022 0x14ac6634cf18d8e 0x1bc425284ad0a9e)) (q (w 0x206a378ccb3103a 0x153c25686f1182e 0x1b0a378ccb3103a 0x4e41d28c7f98fe) (w 0xfa436980fd034a 0x2eb45e88ba710f2 0x18742e88be91052 0x209c27a809b103e))) (q (q (w 0x208423884a5095a 0x23121d2c4530de2 0x2a245364cb39522 0x20445e8882906ea) (w 0x187440f4c899912 0x2e9c4148be9198f 0x16da5f4c8271042 0x1dec40e8cfb831a)) (q (w 0x341625684ed09d2 0x117c68285310749 0xe962a784710f7e 0x34141d285c117d1) (w 0x12942a784ad092e 0x322470e43a58de2 0xe94682847109a2 0x153c37884a50a62)))) (q (q (q (w 0x2f4426a8e1c97d3 0x236c0c688290ef6 0x20445f4881d0b6e 0x14c41d2851f0232) (w 0x11c4252854f095a 0x38742b28f30874b 0x12b42db847109b6 0x6343bd44d58a9e)) (q (w 0x153c25685b709aa 0x17042e1875089ab 0x204a26ac4d5103a 0x30dc3348357107a) (w 0x23a454488df0656 0x3e2c3bd88d51052 0x170c2b08e1d0e32 0x11c42a784ad0b82))) (q (q (w 0xe9440c84d5104e 0x14723a8c6f11042 0x11c42528751172a 0xe9629583a509aa) (w 0x3872252c54f182d 0x20742e0856102be 0x11c4256837f094a 0x129640983a51036)) (q (w 0x24544758c0f1c3d 0x1094040810d0fea 0x13443bd88191506 0x170c2b08e1d0e32) (w 0x153c25687bf0b82 0x20841d2881b08e2 0x204464f88130de2 0x206c2a784ad094a))))) (q (q (q (q (w 0x331440d44a5874a 0x2d4a26ac54f074a 0x158438c877b0572 0x129426a881d0ad2) (w 0x209c4848c9e894b 0x206c2a784ad094a 0xa9467144a5874a 0x1dec4f986210cd2)) (q (w 0x1c644138a8915d6 0x15a42b089090f3a 0x358c1308db5103a 0x1294414869111d2) (w 0x1bc441083a51036 0x153c2568823102a 0x129624b88d4874b 0x381226ac3630d65))) (q (q (w 0x1c947a845c18c3a 0x2a441e982368b87 0x13ac429877a8de3 0x20f645d8daa8ea3) (w 0x207c3bd861d10a5 0x1c0a429c4ad09d6 0x19ac01b8447055e 0x2c745dc8c130b82)) (q (w 0x207c2e8861d1622 0xcac7628a908b83 0x30c04780ce8e07 0x3fc27f8ca904ca) (w 0xe3400a80a71d8a 0x33c1f38236819f 0x13cc27883a50342 0x33e32d844d08a6)))) (q (q (q (w 0x1992484c3e70a0d 0xd5c3618631198e 0x33c3ce8187176a 0x79c6c440cf895a) (w 0x2fa63018c50972b 0x1ada5e1cb0d1785 0x10e2607c58306d2 0x3cc42d84c178116)) (q (w 0x314607a87ce986f 0x2972644c4491925 0xb6c68d4c9383be 0x33167a186b4993f) (w 0x12bc358848d083d 0x12bc2d7448d8afe 0x397450f457f8afe 0x232c474831f0d46))) (q (q (w 0x24c451f4d058d22 0x28fe18c838d103a 0xd5c41385831281 0x3a341de882905ae) (w 0xc643df8a05069e 0x35c25680829283 0x206c4ef877b05aa 0x1a4106852b11e2)) (q (w 0x7ec40881ff1042 0xc645098089147e 0x1e740cd8b589a2b 0x1b603680890632) (w 0x1ca5acc9df1031 0x156c634881b135a 0x28fc68a818500d2 0x6943bd8b5900da)))))) (q (q (q (q (q (w 0x1a651f806d1a2a 0x250441482c11b8d 0x66c18c87bf069e 0xb040ee81f680db) (w 0x1ce18c80150482 0x7de11989790461 0x1b1c1dc8dc51051 0x540fb860505ae)) (q (w 0x66c03480890632 0x1cc502882100da 0x2652036c79d0f7e 0xc6403680739246) (w 0x187a036c79d0336 0x144c3448ad907b2 0x14ac40d881f0afa 0x4e409788190202))) (q (q (w 0x33bc413892300e6 0xc64411881500da 0x1e740cd80690112 0x207429a8f7080db) (w 0x2243ce819b00da 0xff440d406d8632 0x14ac09b41f780da 0xe942e44941822e)) (q (w 0x28ac40f49798b9a 0x209c2898685135b 0x25e42b8887703ae 0x20a43648e1f0656) (w 0x40454e8811142a 0x7dc40e8535026e 0x543df89411036 0x209a0fbc0890632)))) (q (q (q (w 0x156c4aa85b70992 0x22418c89df1032 0x24c40c2806d00d2 0x7dc0d2877b071a) (w 0x150406f8cce80d3 0xc24516882880db 0x1506207852283ef 0x117a4a0c11b061d)) (q (w 0x58457e80e90a96 0x141c1ef87bf16c2 0x45c29141618a52 0x255640c85290812) (w 0xe942b0845f0871 0x14ac3df8d3707c6 0x2d66665845e947f 0x1efc51f88790a3e))) (q (q (w 0x2d842904a3f8a56 0x160c40e8a3f0ace 0xdd45a4852b1196 0x10bc4a9881c947f) (w 0x1cfc28f85831026 0x2543fa8879172a 0x2dfc4108a3f013a 0x10be1ba852b1692)) (q (w 0x1b2c51fccb31025 0x1e7440f8a31104e 0x4940208979046e 0x3ab4408861910f2) (w 0x2e562958823102a 0x14ac43c81231465 0x28ce07e8a32999f 0x30b40258c3f1025))))) (q (q (q (q (w 0x148c5fe88cd1022 0x28cc3e780f50a0e 0x164c70e8567199e 0x14ac5ca85710b2e) (w 0x1cfc4a988128097 0x2db441088110c12 0x22403285410fea 0x12e295804b022e)) (q (w 0x15a43648a3f0f39 0x46466789791022 0x20a45268599024a 0x33ea025c52b0096) (w 0x153c3bd8819098a 0x21e4667808f012a 0x15c42b68c368e7f 0x236c4148521175a))) (q (q (w 0x204439f852b0a9e 0x204c1598b5292a7 0x284422f83150ada 0x254c7568a010a8e) (w 0x1f3c3fa80f502c2 0x3e4c04e80951686 0x14ac3df881912aa 0x294c63d88129423)) (q (w 0x10342b885470b46 0x254c4698ead1402 0x105c2d3852b0a9e 0xfa421145479422) (w 0x151c28383d30a46 0x1d429587cf01ea 0x19429145479422 0x148251fc52b12a7)))) (q (q (q (w 0x1dec262818d193a 0x284451f8547011e 0x159c22f45478a56 0x20440b08ccb1402) (w 0x20a43e7842f01ea 0x12c526808b012a 0x14ac3df8547103a 0x254025881c82c3)) (q (w 0x12e0b088790e7e 0x66406c83a502d5 0xcac5488299014e 0x5860c78cfd072e) (w 0x207a217ccb30f39 0x1c0c63b86a51cb6 0x4e418d8569014e 0x3f40b0881d034e))) (q (q (w 0x20442178361071a 0x5fc2a1814082c3 0x1bdc37080b90306 0xafc1ca83410e26) (w 0x53c0b0877b0316 0x1a1c17382e9085e 0x208c40a83610602 0x207a05cc8110052)) (q (w 0x2c84154821d0382 0xc0418282e705d2 0x2d2a0b0c823102a 0x74c36385d71d2e) (w 0xd3437e88270d4a 0x8641548b9b056e 0x208c34382fb0436 0x20a41b8836b029e))))))))) (q (q (q (q (q (q (q (q (w 0x2454040816106ea 0x2e4409819b0272 0xa4295804b01fa 0x464408810110f2) (w 0x17ec28d86c083a7 0x35e2154c6c70c8e 0xaa441384c70c3a 0x77c0f38821103e)) (q (w 0xdd441481d30606 0xa4040816106ae 0x204c0cd8139122a 0x21e407e81010172) (w 0x464408852b0096 0x12b42618af482c3 0x74c74a866483a7 0x207c413860b0c3a))) (q (q (w 0x77c0f388210552 0x24544098cdd082e 0x3f409c81010172 0xd5c295804b10f2) (w 0x46440883751052 0xaac1a689ac8553 0x19aa17dc14f1046 0x24540e982fb198e)) (q (w 0xdd4414837106d6 0x4e415483030d0e 0x40405c88130336 0x14ac025887901fa) (w 0x1afa0e9c1191022 0x24b406c84e71f52 0x20a40e988270d8e 0x4e448a835706ea)))) (q (q (q (w 0x40405c88130336 0x2044295804b01fa 0x5843bd80a70232 0x18a42ed416190f2) (w 0xba4590881f0382 0xc04182868b05ce 0x66c09c891502c2 0x3f40148823102a)) (q (w 0x46405c88131022 0x14ac025810110f2 0x1a94314881e82c3 0xb9c1748b210696) (w 0x205418083050d0e 0x24c20e9c8111046 0xba640981a5185e 0x166417dc6c912f1))) (q (q (w 0x151e2bb89168a87 0x16dc2d8834b095e 0x6242ad8f290d4e 0xc0c3438543103a) (w 0xdac1b882a91052 0x4e448a81d306ea 0x20540b0879d05d2 0x204407e80291046)) (q (w 0x21e408c80b91026 0x2e6295804b0202 0x5860d282db01b1 0x39c434a8d8d039d) (w 0x187455289d10d56 0x2b143fa8be9104e 0xfa420388210ba2 0x153c1d2881f0872))))) (q (q (q (q (w 0x2e440c8b6107c6 0x21e408c80291022 0x2e6025852b1046 0x36342a78db713a1) (w 0x73e1e989390a0e 0x195c0c48c0512a9 0x207407e892301ea 0x14ac2908571149a)) (q (w 0x73c58841d38172 0x18d40e9861d163a 0x2eb422e8823102a 0x73e2e8852b0172) (w 0x2bac584891d0f39 0x1a9c3518261047e 0x1d8c38786930aa2 0x2c5441188150c86))) (q (q (w 0x74e22e8131030a 0x73c0e98a731245 0x17444778a5d0502 0x20743568bad0096) (w 0xfa42908571149a 0x73e05c852b0a46 0x1dec6c38a730f39 0x101c207881918ba)) (q (w 0x12c3df81cf1042 0x15c4526881d0a46 0x207c05c852b0a42 0x73c4668828839f) (w 0x24ea0e9c5711022 0x74c29042a981f6 0x25520e9c0b90a56 0x3f449183d105d2)))) (q (q (q (w 0xc545fc8135026e 0x148c02587bf1026 0x20a2025c0b90a56 0x74c756804b18fa) (w 0x1fac359404b839e 0x73e64983108173 0x14820e9c6cb03ad 0x9641cb42e98202)) (q (w 0x175e50283b8881f 0x2c745db8227122d 0x6860d085c68caf 0x1d22381c4af179d) (w 0x120c783473f8ac2 0x21e62bd8b2a8e93 0x247627b84f91d5d 0x368a496c5e11791))) (q (q (w 0x232c6628d0f050a 0x24ee348858519c2 0x2cea4aac02f07b5 0x26b628b85110d12) (w 0x28461b2835b0dbd 0x1fba3b6c5050ed9 0x295c5344a3f8076 0x276619e89d894af)) (q (w 0x29a618a837f0771 0x25aa57ac18b0f11 0x9ec32f84910a7a 0x2b741c986b50d66) (w 0x23a43488bd708d2 0x3f422846b5867a 0x159c7124b2b81ea 0xcf44d14b3b8ac2)))))) (q (q (q (q (q (w 0x2d8629b8f7e9697 0xf3c3b685fd0875 0x137c21f4b9587a2 0x118c48b44df87be) (w 0xe641ca86ab04ee 0x209a5cdcc2b1612 0x23ca5d6c81f15b2 0x23a43528d3308d2)) (q (w 0x1a44353853d0d22 0x23ce53688cb0922 0x18a43448d8d0d49 0x390442a4bb78d0a) (w 0x17f45b14bc99096 0x33da5e7c03b0fde 0x9c4b0819b0ada 0x40419583490a42))) (q (q (w 0x244c180897301d6 0x1eec3b781c50a56 0x2f3c17085ff11ce 0x1f8c3ef87bf16c6) (w 0x8c1ab86ad05ea 0xec3f7801f0032 0xee1bf88cf0f86 0x3652e800d11dd)) (q (w 0x16c42da855119c9 0x392418147c391ba 0x1a0c63f47df8602 0x2586535881a8fdf) (w 0x1b846b183d71cc9 0x18fc506871308c2 0xe4c12d86a497d3 0x178c17f4bfd8682)))) (q (q (q (w 0x2fa428682e715ce 0x232c55f8ac10b0a 0xfc417c80110c22 0x13dc5f4450d8dce) (w 0xdb43578d81118e 0x18441f886e70a1a 0x107a286c2f90022 0x1104243862b07b2)) (q (w 0x3332357c6110e6e 0x2fa62308d6308c6 0x1abc2438e230db5 0x144427b84f9122e) (w 0x338c3b08a1f0a2e 0x1abe38987150e22 0x1d864658285143d 0x28fa5b1cb63147d))) (q (q (w 0x46469549ab9356 0x2aae1228aaa985b 0x3a1a617c5671e45 0x6a43c04c378d96) (w 0x31de2968f208f03 0xaa2042c52d0109 0x3c0451f42a98a6a 0x333608b8cea98f7)) (q (w 0x2d720b4c11502d1 0x116c7084b5d8c22 0x2a1e1e48a86999f 0x3e62672c3c91bc1) (w 0x68c5854ceb847a 0x2f6e2b88bda9617 0x2d325fdcc7117f5 0x33ac6834b4d8a62))))) (q (q (q (q (w 0xf261e4861e99d7 0xa0a30fcae51735 0xa340614b9b81ee 0x3642146c0d901a2) (w 0x3c4a677c6cb0352 0x4c1c24d078d8a 0x2d7c1934d158076 0x346e00d876c864f)) (q (w 0x2e58b800b0d1d 0xd1c6d7825f12e5 0x32f42af8d62962f 0x1d3c22386911ace) (w 0x30243b8474f8e1a 0x1d1c44e4c0987a2 0x14f43534cbd9136 0x1a444e84d2b8d26))) (q (q (w 0x2c0e58182169a63 0xa1432e848716b9 0x232c50f85af141a 0x44c08b87ca8cbb) (w 0x35e62cc8c849a67 0x104222ac48b08a9 0x554474441188ca 0x121450f415382a6)) (q (w 0xcf46fe4d87890e 0x13240c68c1c9b13 0x9f414285ec983b 0x109410f84229b23) (w 0xc0452482f09b47 0x11c42e64a4985c2 0x18c44c44da58b92 0x252c28c49899562)))) (q (q (q (w 0x36de2b48c489297 0x31ba6e0c1e711ad 0xc641e04c6f812e 0x2f047af4dc585ae) (w 0xb761bf82dc9b8f 0x244a6f0c1c30dc5 0x2c6a6f3c9731de2 0xda41794b1b8d8e)) (q (w 0x382e54387109bfb 0x2e12708c1850731 0x29325c2c1170a62 0x3d22709c52f0226) (w 0x354c3df8811124a 0x153c2ad8d371246 0x10c2711c7f5013a 0x381c1234e29874a))) (q (q (w 0x1b14363881d1026 0x208c0f489890dc2 0x2de40e381c1102a 0x1fd417c8ba31042) (w 0xbcc05e821a848f 0x2a7452988130566 0x10d421682471022 0x206c28383d307be)) (q (w 0x1fd47c980750096 0x38a404e881f01b6 0x25404587cf01ea 0x207205ec8f11032) (w 0xacc5a985691e56 0x204454e8a531026 0x1fd47c9804b1036 0x153c40c809d012a))))))) (q (q (q (q (q (q (w 0x77c5b240bd817a 0x1d46b5821b1042 0x2dec0e389a4848f 0x79c10c81e91562) (w 0x20842fe8b1a886b 0xacc14e8813086a 0x12c40d88150532 0x2f412386ad0cb6)) (q (w 0x36c07a881f1c52 0x22c7c987f50f9e 0x23c403a809d012a 0x3ec09c40bd9032) (w 0x283409f8eca848f 0x287c3b086a90c4e 0x166c41486911ac6 0x1cfc2b88aeb0902))) (q (q (w 0x24444bc879d0a9e 0x206c0d485330fda 0x205441186cb0096 0x36ba21ac5fd1042) (w 0x3412354c6291b1a 0x3b2c2d888e902a2 0x1d820a8c57b0aa2 0x12c40d49898af6)) (q (w 0x2ac62648cfa934b 0x2d962d78e5f0cd1 0x3d6434483d31759 0x156c2a8879d00b6) (w 0x12d425f88230a9e 0x2dee41384c31032 0x1a8c342869300b5 0x130c25f84b516f6)))) (q (q (q (w 0x12fe41388230cd6 0x204445f831503ed 0x7de0808813021a 0x1b140eb8eb512f1) (w 0x18241668eba96f7 0x186c318867d0cee 0x1a1434486a50bce 0xfc446c88c70202)) (q (w 0x105c36287bf0bc2 0x19de7a5867c8c13 0x19dc31683850d79 0x1efc30488210c8e) (w 0x16f42b881850d8a 0x206c2cd85951c3a 0x1e7465988111522 0x24c440e8599033a))) (q (q (w 0x16f64eb87f4870b 0xe1440c83df1c32 0x16542cd8e1d1522 0x1dec498819d030a) (w 0x1f521c2c81d034e 0x1a0c34986211b56 0xbea304c6a70d56 0xbee40e88131262)) (q (w 0xa8c3288c3d0d85 0x1aac3048fa11042 0x20544f28aeb0d4e 0xa141c946098902) (w 0x1d045a984cb0cd2 0x18847d0870d0546 0x208c35386ab0d26 0x12043048677902a))))) (q (q (q (q (w 0x206c0a7854f0e7e 0x25e436288270096 0x1f82304c81d0a6a 0xae402649d78d8a) (w 0x2e8e348898c96a7 0xe4c11185ad13a1 0x86c1428955072e 0x1da439189710c8a)) (q (w 0x93c26187370e1a 0xad430e88151046 0x88a322c575090e 0x1aac0e386930f7a) (w 0x1da630e8aa513a2 0x176a4b8c3431245 0x1a0c3498285040e 0x121c3d98a2b0726))) (q (q (w 0x38142ba82b51aee 0x61454642078c3a 0x1d0c11d82850996 0x1cbc398859b047e) (w 0x39b44ae824d1c3a 0xcc454884ad12e2 0x207440c85330682 0x81c1a18cbf0a76)) (q (w 0x121c35686450ed2 0x38142ba82b51aee 0x208c30e804b1036 0x3942fa44cb902a) (w 0x86a072c3e90836 0x27441408223083a 0x3947368cbf122e 0xd0426584170c16)))) (q (q (q (w 0x191410383430662 0x381431884870aea 0x208c025881b1aee 0x187432d820d102a) (w 0x39635682b51042 0x15d448b8ddb187d 0x22ec6948e051ca6 0x39441486911746)) (q (w 0xad430e88151046 0x132e5c9851081cb 0x2b7c5188d0f0699 0x2064275823a8c8b) (w 0x15d42088215084e 0x162c3ce8cbf163e 0x208c3488d631462 0x376c2b8881d102a))) (q (q (w 0x1cbe15b877b0c3a 0xbec2e38d751051 0x1d0e40e89310a6a 0x1d0c26185a90ed1) (w 0x187440a88230ae2 0x1d0e0728575095a 0x1a1411184190a21 0x18744e886ab0ed2)) (q (w 0xf4c2ef42238aea 0x1e741a682370382 0x2b7c5188e531a1e 0x88c2a788d11052) (w 0x12fc40e89310a6a 0x19ac24384ad0e86 0x196c40a88231aee 0x269407288130c3a)))))) (q (q (q (q (q (w 0x20446cb83028447 0x1a541958a691ab2 0x1aac0e3820f1052 0x2a946b189d11b1e) (w 0xa6430e88151046 0x88c15b877b034a 0x394409804b1036 0x2e4c4cd88f08833)) (q (w 0x176c48b8939042a 0x1a0c34a869f0bb2 0xaac14f88151046 0x155c30e824f0446) (w 0x85620c855b1246 0x69453488711021 0x20a42bd8d0e890f 0xd3418f8321090e))) (q (q (w 0x156c10a8a2b0656 0xaac14f82991046 0x206c11182b70ef6 0x106407288130096) (w 0x23dc2ca8718842b 0x1912190c1a511a2 0x14d419088290e5e 0x10642a78215103a)) (q (w 0x1dec0d2804b1036 0x88c15b829f0556 0x205441180e51026 0x85629a832081cb) (w 0xfc452f82111335 0x12c7ac881b1032 0x85440e855b0f3a 0x20a458e83d30a9e)))) (q (q (q (w 0x39430e8b111382 0x18746ea8d76842b 0x83c6a2843a8447 0x19ac40c88f11f26) (w 0x1a546d5857507aa 0x31410a89d10d26 0x17841068607102a 0x70458e83d30cb6)) (q (w 0x394111861d1622 0x150c0328bf0842b 0xbec21b843f1262 0x12b426385351032) (w 0xadc606866b103a 0xf4c41482150ef6 0xe343038b1d1382 0x178430e865b041a))) (q (q (w 0x8dc40e406581ca 0x88c2ba8dab049e 0x2a4419883411c0a 0x208c58e820707a6) (w 0x204c072861d102a 0x78c2f4406580ca 0x1f6441040e58c6e 0x2cca103c6310c8e)) (q (w 0x34ec10c421587d6 0x26d41804223838e 0xc861f285068557 0x2e7a14ac2951841) (w 0xd8c65143e5812e 0x121e32a86c28833 0x270a25fc1d510c9 0x28cc6b64543815a))))) (q (q (q (q (w 0x1a9c777854f153a 0x28d41e0832b05a2 0x24c41ab83150d96 0x1efc5358a411026) (w 0x206c4148691103a 0x19441385350096 0x232a2bac81d103e 0x15d440d857b120e)) (q (w 0x176618a88290096 0x145c66b83f916b9 0xddc27c87110db6 0x194465851306de) (w 0x15ec40a8823103e 0x191634485da87f3 0xfe428986290382 0x40454e8029103e))) (q (q (w 0x206c2bd85e10bb2 0x70602588290aea 0x1a440e089e31025 0x706414804b1036) (w 0x26942bd8a2d0615 0x1fd40fe82f9124a 0xc221fcc8290382 0x7f417c89251bea)) (q (w 0x12c40d81c10fea 0x29ac40945759052 0x2a7404980fd133e 0x2074025881b0aea) (w 0x24943fa882907f2 0x1dea0e0c2f90382 0x209c14c82cb14fa 0x207c0fe8a970456)))) (q (q (q (w 0x24c54e43f98382 0xfe64a4881907f2 0x25241fc81d51539 0xfe60e087bf1d7e) (w 0xfe475f84bf1539 0x7f40e087bf1292 0xfe610682f9124a 0x207225fc07f16ed)) (q (w 0x15d625684e9183e 0x3d4074854b0d85 0xf7c54e87cf1c3a 0x102c2ba843f07c6) (w 0x14dc05e8bd3080a 0x209c32384170bfa 0x206c3fa81c100ca 0xe14360440b87f2))) (q (q (w 0x207429a86c516f6 0x71c1ec8b368aeb 0x1ce45b38ce50732 0x23742a884af0e6e) (w 0x63c7958c1f1672 0xfa411145d98afa 0x2062111c4bf00fe 0x2054411840b0bb2)) (q (w 0x209c32385751036 0x7041fc87f500ca 0x102c7bc88128817 0x1fd40e08065104e) (w 0x1b247c3440b87f2 0x12c205881e897f 0x2b4491816a8817 0xd0c54881850ad2)))))))) (q (q (q (q (q (w 0xe4c1cb877b0656 0x1dea2bac2b505e6 0x18b405082d305e6 0x1b14720859b1c3a) (w 0x206c2ba88271a0e 0x60408281408143 0x1bdc57b84890306 0x237438987c30aa2)) (q (w 0x2ce42d88c1f1a32 0xe5c15a82b30536 0x28440e818f0afa 0x2054411804b1036) (w 0x345440987f504aa 0xfe4205835706fe 0x12bc2da40a18382 0x60607c8eb28283))) (q (q (w 0x207a0c1c04b12c1 0x206c40a84af125a 0x307c02585510aae 0x206c2be8c051e56) (w 0x195a0e0c18f0096 0x141c40f83d31672 0x153c2a887491246 0x3cac60f8d1911ba)) (q (w 0x206c2be88151046 0x704478818f0096 0x7060c180a11042 0x16da159c749088d) (w 0x156c1a183f98c3e 0x7060e0881c8817 0x207c1ab8a550fb1 0x206c11b879d176a)))) (q (q (q (w 0x32c3bd44898096 0x171c1a181a70732 0x37b421184ad197e 0x14d424483d3083e) (w 0x60c41488151046 0x153c2b881c10b4e 0x206c1f884610a7a 0x32e05088210096)) (q (w 0x171c41384ad0b81 0x122640a882316f6 0x14f406581850a6a 0x7040c188290a9e) (w 0x32e05088210ae2 0x122420f86f11a55 0x206c2e383f1095a 0x60c414804b0a6a))) (q (q (w 0x28441085710382 0x2a443044489830a 0x20a424485690f3a 0x15c40e085a70306) (w 0x3e0c40d4489830a 0x17b22e0c3e91506 0x322ecc27504f6 0xe5a006c5d11626)) (q (w 0x207a2f6cd910bb2 0x17b438a876b001a 0x365848c2b1046 0x23bc4e88bb91f59) (w 0x2054006881f0ba2 0x20842448c2b1612 0x15c420b85c10196 0x3605081830382))))) (q (q (q (q (w 0x323c0c3817d0729 0x1e74548881b0d4e 0x153c39f85691f12 0x32e0e0800d1032) (w 0x954647810b03dd 0x1ef469a881b0822 0x376c58880370096 0x18c414086351176)) (q (w 0x23bc0328ad90c3a 0x207c41385d114ba 0x205441180cb13ae 0x15c4006881905f2) (w 0x1efc0c188290382 0x10e2065c0a11042 0x214c3fa83d3013a 0x209c2e8806515b2))) (q (q (w 0x42e29989d7103e 0x1afc7d086c5104d 0xe641ca835704ee 0x1a9c3558187102a) (w 0x153c2b4879d1522 0x32c1f4848b0216 0x284410800d1032 0x60c41481c10ae2)) (q (w 0xf3430185bc801b 0x6743bd873f1522 0x2dec67989d7030a 0x19da065c8190d8a) (w 0x1a6c3e7410b9522 0x1fd44928c7301ea 0x34dc54e881f00ca 0x1046413881905f2)))) (q (q (q (w 0x1cfc2b484810215 0x169c41384110a9e 0x2f421c410b8382 0xfc41ef84dd0216) (w 0x28441083e91506 0x70429a81831052 0x2dea05ec04b1036 0xe1629a85a7070a)) (q (w 0xe14413861d1079 0x23bc34284f71156 0x117440f80bd0a22 0x20542ca859b1c3a) (w 0x60c41480a11042 0x12c40d81c1001a 0xcc46b48b38817b 0xd5c68a857503de))) (q (w 0x1f542f58c7f0c6e 0x1a143448b0d131a 0xfc446388d90d1a 0xbe441188270216) (w 0x340e081831052 0x28441080bd1036 0x10b8096 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,67),(5,2474706541639984282934696663859250),(6,100611689816116),(7,218259904036963),(8,1491011),(9,1573027),(13,119860593524869),(16,119860593524871),(18,119860593524883),(19,702641815212294172),(28,3726571094801131905029),(29,140200686117036),(34,17047003262),(36,1144038011685601406),(37,1761332),(38,35737349365777),(43,391858250309730311),(45,2150187986168168849249794175631432),(50,62129185390633),(51,122607224676495),(52,106114214584372),(53,1035941177416278159),(54,262472003489930288054682533909),(57,7416419872882146312220),(65,31133049948873632766033936),(66,8892371098751414640836),(80,15503646772),(82,454905898461274129),(92,4686022494356817854511),(94,122607827951668),(99,69823350874141),(101,631422266118210472644992049204),(103,631416523499147818683400200244),(114,508963389318750249),(133,131953676787764),(158,4501284810151336230941),(159,262466865186185465618499870747),(160,436900846203641888),(166,465521675725580317569332691084),(168,38387305919407300194861108),(169,69821203193877),(171,418865005472260125),(172,418870503634346005),(175,1153061706366836926),(176,8892267498363100954760),(180,7969961819877565268103),(192,7969714102104635875461),(193,8523358260),(201,53332622417937),(203,436884902009708561),(208,68010268698602297355378833),(215,224307217989731),(216,127008023060627),(217,1085494518890438791),(218,9408924968811891458255),(219,8302025743298712903840),(224,123157583765556),(231,7010586989211723538502),(232,10773348923201055662084),(233,8892344072205176938656),(235,9445818456959042035872),(236,65798935919912940940135833984479313924),(237,534838459464552835211485028361),(238,11544076420),(244,463926292795170823),(247,262460819745340580137078677510),(248,1182078345683406479799258878105598260983160838),(249,727939572700668332718904606729),(251,6124742418669595164695),(258,819750800968704134),(259,77077913407491980009218100),(260,1035923583082487942),(261,1035927981531652230),(266,436896997912944648),(271,1459221260285812740),(272,139647976980508),(273,8781690566129905639429),(274,1360489753617433827893051737927245455358763014),(275,59927746158624),(283,15101100189),(285,8302034746649273958557),(287,1769972931565568044),(291,972878685320487048),(292,12886237286),(294,98531217785703672605704233),(295,7248552027),(296,62128782958640),(297,102266259734690),(316,972878684649226373),(319,30239925592079),(321,990910679036272788),(324,1035927981732978822),(325,77380144857966262831538351),(326,62871743399174749788635270),(327,9408852893623184015517),(329,9372026980913873797318),(330,8818579599613415055528),(340,123705595445384),(341,391851654649405462),(345,1010191112391524742975638306882),(351,4362461201),(354,633883637574137173534135525521),(366,5192928280497533621323845277581456),(367,8855301951524280041616),(372,122060287959063),(373,4501446951832683716645),(374,3726683693039764267029),(377,35738288988177),(378,1335399),(381,9408839395462846349364),(400,990910679035838597),(403,631422266376505427030502285474),(407,9445881514501254799550),(415,292758717542432797),(422,262462633392378466706752110620),(423,9445881489758484709533),(425,77380144830927622167199917),(444,869299743725289634),(451,864796144299327655),(452,105007051874326),(453,123160135065756),(455,66498889973052344076763197),(456,980480551227301171746524643357),(466,14832771124),(474,68010194889103056108527801),(482,80273342496835),(483,972883634733424790),(484,279806489139381418888288976900),(486,1148550411701723343),(487,887298196832829572),(488,896305396087570564),(493,1459208065542299652),(494,1459221259950268420),(498,70125667467949770584432773),(499,112163609419908),(508,240188176235980160128348815392),(509,463924642991120452),(510,6510272541),(511,6778396717),(512,12027736546106405347334),(517,29319771890905084386869277),(519,292768064733552672),(521,1035941177416278150),(522,1035945575865442438),(524,4685909879624235933725),(528,896260311211343880),(535,85766269493300),(536,8117540284860613075076),(537,7416478427923640139924),(538,72846377827940186456891444),(544,572019280922140745),(547,15053020595190753755202),(549,923326993851793540),(551,15089860038491833032708),(552,932334193106534532),(554,8523472967),(555,986377388634980484),(556,69824827506767),(557,119860593524899),(559,8043748802220925706402),(560,51132458672198),(566,14942340133497879494722),(579,77077876473537964384174254),(582,4686022487208381456452),(583,38387453479846891496267846),(585,7933005284632488460420),(586,77077913371520365246292130),(589,14832058428),(594,1148536666665394383),(607,1148541614736023735),(608,53331481591825),(613,4169450601101000327247),(615,2271892347914856037619194541916176),(618,572024230267854903),(623,8892375597402568597640),(637,1751951388109856789),(639,66498004403236016451911820),(641,547234787033148138533122474120),(642,80273342496881),(646,38387490413867435091746860),(652,72846340934460285912645768),(658,17614238560735380151424580822902341649),(671,97311141625911),(672,1040450275608019079),(673,72845455256526777952116878),(675,2150175607069564678944540112306220),(681,436899197472735261),(684,508960089374457885),(703,572010485164662857),(733,6612318099878378303702498200322054),(737,14647165198473687015494),(745,972895730300788883),(746,4501496501875354517541),(747,477902285929783029324777259165),(748,56629546852399),(751,62129185521700),(758,463909248888594464),(764,72846340961476933524832328),(774,508960090515800137),(779,67076987781165),(780,14899929238),(786,65799361937179488204363274760380432425),(789,13429734148748914294828),(791,15906472108),(800,13503521126143398363182),(801,13503584177088541343790),(802,59380406575140),(804,132506654990537),(810,1080995317645164718),(812,1144045712428351662),(814,21103705455921118287155139763268698156),(816,2292187139034410029665606368034832),(817,97927160843879767234625585),(832,70126184053338426080682036),(852,69825767161901),(855,172881555277430151444359448653753261342764),(858,4685932398172464201781),(872,6936696433976968110220),(874,1751936540138848260),(875,7121298997546894991409),(876,144296839433669862053082236192911238987808),(877,1787965337157812228),(878,633894820470041541673427067048),(879,1751958533056086060),(880,1823994134176776196),(881,1842008532686258180),(882,454892702644117542),(883,56630687752199),(884,270246217769000979),(885,91816133935174),(886,68010194893611054185111712),(890,3350805),(892,21103644531929143198848045331077283846),(893,3219749),(894,3252517),(895,3285285),(896,2028404386586195586886435954900998),(897,53331616145440),(899,3252519),(901,3350823),(902,14352044320389790793794),(903,14499618272979467206722),(904,1783483730447679532),(905,1819512527466643500),(906,1842030525603495980),(908,1013429776952729652),(910,77380661380308926490812592),(911,594278925824170941534547869856),(912,727939572700690847966047551493),(914,3252549),(915,3285317),(916,3318085),(918,454893802491289620),(920,3252551),(921,3318087),(922,2576145826152717039800105996664895),(923,14942340130748496445506),(924,14610298737421724516418),(925,1824007332880343058),(926,1787978535861379090),(927,123709890871348),(930,3318097),(931,463926291520200745),(932,56630687965263),(933,9445818456959310561425),(934,80273342496875),(935,21103786607843057990042468324678778926),(936,557136191468596071847114055732),(938,756685010740740136),(939,80273342496868),(940,900800198816596040),(941,864771401797632064),(944,8523595823),(947,1143994578694602878),(950,131951194325124),(951,963850593599782998),(952,819735405523927094),(954,3911173669917072728105),(955,657604719426961424),(960,1148541614467711169),(961,633893309312739993541045026962),(968,17614238560735380151424584671998345233),(971,463926290647785513),(972,572013781216305193),(978,1035908187637710950),(988,1787970838340345860),(990,262470492037476336092465086468),(992,454892702778236933),(993,2150175606767148711559750597574688),(994,2990417),(996,56628540219439),(997,1008886589873487968),(998,110514073215069),(999,80273342496820),(1000,62129185718332),(1002,495452590436966473),(1004,495452590638293065),(1006,1013428677844263047),(1007,88859811125191751070040070),(1008,9445818456959444811977),(1010,123709488226502),(1011,118210252177591),(1012,9445746396066469306528),(1013,56631426015279),(1014,1085491218744877213),(1015,9408839381171007447110),(1016,1002763471676183598563062243394),(1022,486444288650321940),(1029,7933005268139679858836),(1035,864791743903596608),(1042,131948576776265),(1046,131949919002691),(1047,47833118335029),(1058,486444289657053225),(1068,986374640124461203),(1069,454900949786730537),(1071,1144032512986611838),(1073,2150098844208105591415719610859524),(1075,2150098844208105591414070947512326),(1076,35738289086496),(1077,887309742778802308),(1078,69521425955105635424600198),(1079,51682885427238),(1081,47833118335026),(1083,1148541615004549255),(1084,572010484829118496),(1085,11879620740),(1091,6198754589239519977489),(1098,2150185501824687082370019671310342),(1104,292763115588919313),(1108,486447590205202473),(1113,72846304040972138493558980),(1117,7248289851),(1119,1148524020133838998),(1121,65289632116567778966773893),(1122,35738154885149),(1123,463922444504809545),(1124,463924093772251215),(1125,8523595838),(1126,8523595831),(1127,1148524020670759074),(1128,77077323026176458423279776),(1129,1035946125218472070),(1130,1148536666665377990),(1131,463909248217432086),(1132,463922444504735766),(1133,8523620407),(1134,53332622811168),(1135,69826572509246),(1136,66498963579883003948712076),(1137,51682885394454),(1138,34088551882774),(1139,47832917008437),(1140,8523579452),(1141,463918595878494230),(1142,1013428127551529110),(1143,60480052568134),(1144,14563213364),(1145,314470623812604946517932359740),(1146,119308286689320),(1147,9408852909568586088641),(1148,14563409992),(1149,1153061708514517182),(1150,119309897105472),(1151,101709120978984),(1152,1044962120633180246),(1153,117656267448372),(1154,572017632124526614),(1156,8117540282115323756676),(1157,119309226016822),(1158,67627347927078),(1159,981897982156275784),(1160,9445818456959310438560),(1161,30240126828564),(1162,101709120962600),(1163,262470492037476332793191841836),(1164,17613609734229285804612571495567343620),(1165,423386197419933718),(1166,153825243883983492761725020421144304754694),(1167,454903698095841285),(1168,105015239254048),(1169,9999646748),(1170,101708449873960),(1171,8560262140434176327816),(1172,105015844151461),(1173,972890232944042131),(1174,20937612818534210775861838628795260994),(1175,77077876473539612779143337),(1176,88517129011252),(1177,963858837386477632),(1178,53332488618063),(1179,88521222914112),(1180,7969660028117345337381),(1181,2576143350272859834476988276908076),(1182,69825498669118),(1183,9445746394413442768977),(1184,968375087236694163),(1185,1144019321397624999),(1186,7969930299079227113605),(1187,1144045712428294318),(1189,42540184500303976261194066740095746184),(1190,999920078253432979),(1191,9408924951217222000800),(1192,118210453495971),(1193,972895727079465095),(1194,1459208065542299657),(1195,1040445326731427912),(1196,67076383744029),(1197,67076719288349),(1198,972890232944042132),(1199,7933005263191206428817),(1201,571992890495352870),(1202,7969822190145429897349),(1203,144296838723723621971026709771024144056324),(1204,47832447107091),(1205,2271904730338006202848682145497134),(1206,69823350833181),(1207,19647332235249081842548777),(1209,32989040255012),(1210,11990861078954968186946),(1211,67627213692964),(1212,9445746397715736297524),(1213,572010484829143110),(1214,34088551882790),(1215,831924723608170158329017245737),(1216,571992890495377446),(1217,633898145016018457555637633181),(1218,131953610039350),(1219,9445818464106941382829),(1220,69825498636335),(1221,35737685065760),(1223,62128917299217),(1224,9445818464106941120684),(1225,131954817998920),(1226,905324691513933972),(1227,67076383940677),(1228,906210194089666827543739220009),(1229,508960089106333704),(1230,508960089106333764),(1231,1013416031379685512),(1232,140203706269759),(1233,59380406452284),(1234,704564),(1235,900799097895395409),(1236,7969898772232433369169),(1237,1044941228771451043),(1238,88859848194340626935234600),(1239,47833118335014),(1240,314473646348514927369418973228),(1241,30240126844950),(1243,454892702174330888),(1244,995390086119030925),(1245,62870636653085369849487502),(1246,454914143926263849),(1247,50581561843732),(1250,8523260544995784310824),(1251,67623992074260),(1252,936835043887792261),(1253,35737819324454),(1254,628938828740354846062000013328),(1255,53332622934045),(1256,67077793423452),(1257,67077793030189),(1258,1040450275608289415),(1259,9408924968812025708745),(1260,105563585749045),(1261,67626274054214),(1262,66498889527140998405496868),(1263,53331213131793),(1264,60755311598650543126798389),(1265,69827176357953),(1266,62128581353501),(1267,9445818464106941358256),(1268,455617247499249272407791951942),(1269,572013783363952662),(1270,60480052420678),(1271,495452589698629654),(1272,633902376256405123706014400657),(1273,572024230469492830),(1274,569520428081633533429688893576),(1275,66497856833787026402869393),(1276,62129588150313),(1277,1013428677844263110),(1278,7181353014),(1279,1013430327178879174),(1280,972895730301067411),(1281,1148541614467588279),(1282,869298643609600157),(1283,69824827285557),(1284,60480052568102),(1285,109413756493959),(1286,314470321470415540720478142508),(1287,56630419439654),(1288,1751958533525987372),(1289,972878685790273671),(1290,8523538487),(1291,633883637574137181230851162269),(1292,67627347927110),(1293,9445746394416463552672),(1294,9445746394416664543327),(1295,8523726942),(1296,77380144799411771631329440),(1297,77380144799408473029337248),(1298,77379554476576516559077533),(1299,8486358059002946265256),(1300,7969898764533436227717),(1301,67077793423420),(1302,12818833502),(1303,972878685320429701),(1304,4685981959761013784605),(1305,120960775692421),(1306,633898145016036472505312231584),(1307,262473513614020486333089488900),(1308,633883637721679599819861409814),(1309,1148524020201087142),(1310,123709958054038),(1311,1966243),(1312,8523538494),(1313,633902377437149884405962490016),(1314,508946894630821896),(1315,360328106927792145),(1316,633883637574033531911652163604),(1317,1080963973643952151),(1318,1148541614534877334),(1319,117659959222405),(1320,55617339782623201728381015),(1321,140200686051478),(1323,1080969473349263401),(1324,101167352037439),(1325,508966136420106257),(1326,56631627399206),(1327,463926292795432998),(1328,72846304040972138493558920),(1329,8855337954475728314409),(1330,1080943082117406761),(1331,12685009052),(1332,9408708775686329204896),(1333,8523538497),(1334,8523726910),(1335,32989040254996),(1336,77380661164109754017267869),(1337,6510329885),(1338,9408668240540165488790),(1339,69823350931488),(1340,292763116058705949),(1341,92368977051688),(1343,1085491218744918185),(1344,348489191385925354324619846342153684394153),(1345,1035937871297044532),(1346,77380661380311127124476073),(1347,14647138180724011745284),(1348,1080990362929848372),(1349,139650191073343),(1350,508942496181780497),(1351,574469467639091002962252726404),(1353,139652338819167),(1354,900819985864597567),(1356,824251100920053800),(1357,4362526749),(1359,454896551270432809),(1360,1148541615004688436),(1361,508962287257034793),(1362,59380406648868),(1363,508960089106317320),(1364,2150190453584585897409895756611588),(1365,869289845570257029),(1366,7121271971551084273725),(1367,123314603042287727034376258),(1368,62128917282833),(1369,53332488708128),(1370,508942496047636512),(1371,869295895434592406),(1372,140202162528439),(1373,7121262956098378498064),(1374,22542538678277),(1375,47832917008403),(1376,3800421132488084480022),(1377,508966136889843753),(1378,463924642386993193),(1379,869295344336232535),(1380,1148536666665377993),(1381,20272877106370138091793196425368715270),(1382,1013430327178879111),(1383,391843407506776071),(1384,1144034165945630846),(1385,8523595835),(1386,7584178256),(1387,508960090045882400),(1388,62129185767492),(1389,2576128490155799620174094440783916),(1390,876604),(1391,69826572492860),(1392,26391030702085),(1393,13423386765),(1394,876636),(1395,53881573171255),(1396,6174507067),(1397,6174498845),(1398,69827176046639),(1399,69825296998447),(1400,277330607695589446404865884176),(1401,486444287844851717),(1402,1008885487811174433),(1404,1040453574210543817),(1405,30528181174660752589791238),(1406,122060220735638),(1407,68010268680581851062206621),(1408,2150170653798176453410861072367660),(1409,2029367053930694230052),(1410,59380137951261),(1411,6174416941),(1412,6174548027),(1413,68009198580256246999523472),(1414,56631425687559),(1415,56631627227183),(1416,59380540940324),(1418,463924644199129120),(1419,69822679785517),(1420,105007051849766),(1421,77077913376038258994585776),(1422,59380540940356),(1423,55531578957860),(1424,2150098843603716459575852614696964),(1425,69825297129531),(1426,7969961819877565268116),(1427,1148550411634532553),(1428,53332488618047),(1429,113810326331526),(1430,702640713217318928),(1431,69823350923296),(1432,4021845122763840700453),(1434,1144031959606591520),(1436,4362559520),(1437,1013431426019033128),(1438,9408924972109151125670),(1439,508966138299252772),(1440,9408879932265995960510),(1441,127008023060630),(1442,8523620414),(1443,9408924972660920205478),(1444,14966317118),(1445,486444289657151541),(1446,64987179260195144132116628),(1447,972895723387936791),(1448,7121262964898364047376),(1449,62126769283089),(1450,8264605268565895487526),(1451,9482711927510247915548),(1452,557138307605699110213405393046),(1453,2271899778577775274351287710793772),(1454,33854018585804027250196524),(1455,9408924972108614082722),(1456,110513267851397),(1457,127558852305022),(1458,77076031272140709898616880),(1459,14905446628855839596585),(1460,981902380337037398),(1461,1148550411701772486),(1462,972895730301067399),(1463,972895730502393991),(1464,7969930301278451712136),(1465,21103644601263457654040081686669410348),(1466,9408924967160811716770),(1468,56631627382820),(1469,9408924968811622563892),(1470,85771571437601),(1471,127008492937417),(1472,113261375807631),(1473,70126220906306276918108296),(1474,968384433152589959),(1475,69825498677280),(1476,122408425186410819356295234),(1477,490945692006064160),(1478,1080973868241920017),(1479,906210194089666827543604756526),(1480,62129185620016),(1481,62129655373895),(1482,571993587560425658023180025988),(1483,53332622442525),(1484,549501282114150470),(1485,8117540282665146753171),(1486,1080983771162443888),(1488,69822679785494),(1490,8560262142083443769477),(1491,9445881515601102094542),(1492,65289669010057028514799751),(1493,1459217411391135748),(1495,1013429776953188487),(1496,66498484090639526938181777),(1497,1153061708514181295),(1498,35738288914461),(1499,6778675245),(1500,55531914502217),(1501,1035942826683719814),(1502,130305551278212),(1503,436889300727111688),(1504,463906499438460975),(1505,463924641380319239),(1506,508960090381541449),(1507,7969898764534979756167),(1508,77077544396099341609861184),(1509,423386197889835030),(1510,572019281996005414),(1511,127007083225214),(1512,1148538315999994054),(1513,1148550411634417862),(1514,6174695484),(1515,67077457584181),(1516,1076486768202145926),(1517,64985740206965421769744479),(1518,122608969900183),(1519,1040455223477985487),(1520,515044718053547161499015979150),(1521,631418941461512557183219908808),(1522,972878685320315013),(1523,77379554490087314904653984),(1524,69824156344390),(1525,69826572509278),(1526,104465954168871),(1527,534845714311251575383476174888),(1528,1035950524204638342),(1529,35737819324445),(1530,14832099388),(1531,62129185521724),(1532,118209849221256),(1533,69521204589664901857984660),(1534,67074571878445),(1535,508962287794004021),(1536,122060287959223),(1537,8523620381),(1538,508960090515644448),(1539,7969822190145429971077),(1540,65289927088805083517845558),(1541,8855513643798457016494),(1542,508966138030718993),(1543,69826371133505),(1544,8486475169636828758150),(1545,508963389319012425),(1546,972878685320413319),(1547,7969930299079227113607),(1548,463922444504735782),(1549,55617339782617703767531593),(1550,62128917241873),(1551,53332153073729),(1552,8486358059002946240680),(1553,508966138030923824),(1554,62129320009796),(1555,77380144848956865694474416),(1556,53332421566496),(1558,100615448461398),(1559,1153045214564819145),(1560,981897982155816976),(1561,9445746397715736690881),(1562,571992890495377430),(1563,1085491218744877225),(1564,508962287592579113),(1565,2251609936497483573855380341899308),(1568,1080985420429500528),(1569,53332488675357),(1570,69825498357789),(1571,77380144799411771899830473),(1572,990910678767476869),(1573,9408708772936610529430),(1574,269902968640626434001976442908),(1575,1013431976714698912),(1576,81922609938484),(1577,436900846203306001),(1578,508960089106022429),(1579,1153061708514517214),(1580,67076383744045),(1581,75321446023236),(1582,53332622778385),(1583,9445881516150522241214),(1584,35737685082148),(1585,29140413816852),(1586,72845344589573134576918664),(1587,1008928926910300366),(1588,53332488675360),(1589,972895729294057607),(1590,88517196365916),(1591,70125113957525223443341445),(1592,118761685901462),(1593,905324691513852052),(1594,262471398731841019023376564228),(1595,9445746396616157946057),(1596,1148544913069760719),(1597,8781690633209578283134),(1598,14966317121),(1599,9408839381169665228870),(1600,9445746397715736297629),(1601,292766964349378577),(1602,122060287959175),(1603,53330676473904),(1604,139653010940109),(1605,118761685573767),(1606,572010484829003831),(1607,67625804152854),(1608,292763116192899092),(1609,91816133959750),(1610,30240126771220),(1611,9445746397715199426717),(1612,81917643251765),(1613,571992890830938160),(1614,122602056712224),(1615,77380144655278989489971345),(1616,128108541313065),(1617,436884902144081949),(1618,50581092057133),(1619,508942496047562769),(1620,12886450351),(1621,391858251249369095),(1622,490917101146767368),(1623,9445746396616225054880),(1624,62127776063527),(1625,85766269493277),(1626,1747412049991974916),(1627,2150187981331801415933833607741446),(1628,35738289086493),(1629,4362584093),(1630,8486511133004046704681),(1631,262472305979671133941301526556),(1632,62129185718308),(1633,127008023060663),(1634,110621398517234025747955790),(1635,7584194612),(1636,9445800424966601416864),(1637,1013430327178879126),(1638,7932780075512048377919),(1639,557138912068617926376648736870),(1640,1040455223679312073),(1641,633902376145341804362129260566),(1642,9445746381771073061040),(1643,69826371133527),(1644,6715272442052011352151),(1645,14899929286),(1646,7969862727490079981701),(1647,77077913376038257987813548),(1648,69826371084375),(1649,2576128491667288936085707345477676),(1650,1787980734951661572),(1651,905329639316258964),(1652,147019596829555599771721415410340885545004),(1653,152464114477142015958780081212701322723377),(1654,252559716987521837668862312452),(1655,1085491220154228929),(1656,1148550411634589889),(1657,9445818456959444779153),(1658,990910678700294285),(1659,66498889973067737440952468),(1660,1144037465621504206),(1662,53330676531260),(1663,69825498456117),(1664,262463237744553761983627837444),(1665,123709890871459),(1667,1148550411634614491),(1668,51682885648391),(1669,963862685005815845),(1670,6789194545579271716903),(1671,69825297096763),(1672,508967237542551600),(1673,1008926177124515936),(1674,140200551833772),(1675,53331481927712),(1676,53332622712861),(1677,8855419053362740609158),(1678,999917878961954963),(1679,454892702778335252),(1680,8744801627218759721126),(1681,9445746396616157954241),(1682,8191327264454791561351),(1683,120960775921797),(1684,572024230469533775),(1685,6376087612),(1686,572004986935435337),(1687,454899300049502253),(1688,69826572492892),(1689,1008924524165496928),(1690,9408911456361258516642),(1691,14765596805),(1692,8117540284314414530693),(1694,7969862735186661392532),(1695,1144031961619898430),(1696,51682885509175),(1697,463904850171043881),(1699,549493036447842323),(1700,1148522920622260288),(1701,130857454854183),(1702,963883583378350217),(1703,963850594338021462),(1704,454892702644117512),(1705,53332152950839),(1706,8043708269823942959195),(1707,118209849516198),(1709,972878685320405128),(1710,17614360210620208143006427687684194308),(1711,3959857188),(1712,328789163828871185),(1713,8523710556),(1714,1783483730917580844),(1715,34156176199688194714189870),(1718,1013416031379587205),(1719,1013420430030471301),(1720,77077802659537873295491262),(1721,463918595744276548),(1723,62129789771824),(1724,1148541614534877319),(1725,83021651173426),(1726,2150158273491089243907087965470759),(1727,7969961814929762943112),(1728,51682885427219),(1729,121502545084448),(1730,51682885550135),(1731,8523489359),(1732,35738289086481),(1733,35738289086512),(1734,55531914371117),(1735,7248511027),(1736,56629546967087),(1737,2150158270771006118245676999958572),(1738,2150190453584401461496005454520324),(1739,14647106643980540108804),(1740,8486502191785355886792),(1741,262470492037476332793661726766),(1742,126112335646474244),(1743,963863238788849750),(1744,8486475169635620995239),(1745,11953940559863398596612),(1746,9445746397715736666272),(1747,1035941177416278183),(1748,90713736257586),(1750,508963389520125993),(1751,8523710524),(1752,2576140873485902440565880637571116),(1753,97315973308454),(1754,572010485164728400),(1755,1013428676904329349),(1756,463922444504735795),(1757,238715522013962260),(1758,508966136688746544),(1759,7969822190144960209031),(1760,463909248217456662),(1761,2213857015963588902918),(1762,9445818439365110866080),(1763,144296839149656702550584573363150118862852),(1764,53332622925904),(1765,91816603738213),(1766,2576121062515490093894552107974694),(1767,572024229798355023),(1768,572013783632502857),(1769,277331515939669825596911108140),(1771,1013431976714641553),(1772,17614035662355989179312936250324959236),(1773,7248535643),(1774,7248240693),(1775,2190762707686417882119095995187244),(1776,123615100264526885496700934),(1777,2150158270771006118243477641109550),(1778,1153061707239137463),(1779,262463237633904823839481896966),(1780,262474118076930293647676858374),(1781,67077793497165),(1783,391853304319385607),(1784,20273019120384028198309662186038214700),(1785,14905541226988472623148),(1787,14966317111),(1788,495452588557656105),(1789,140200686051494),(1790,69823350775825),(1791,106113677393948),(1792,680100174420918345),(1793,9408852910117402279988),(1794,508966136890007593),(1795,14905446628856175190060),(1796,35738154827793),(1797,2150168177011292778917105923964932),(1798,8523210791),(1799,2150158270771006118244576951386156),(1800,88515048603696),(1801,140202833797267),(1802,1157565304919687264),(1803,391858251249393671),(1805,77077913407542564389929117),(1806,119860593524788),(1807,633902376256405123706484179104),(1808,508946894765039623),(1809,534850849072807146770567430184),(1810,981897982156013608),(1811,1008892638194090080),(1813,59379802447925),(1814,67623992074276),(1815,16616688747296235092697038377055305734),(1816,2150098845719558045365482201071620),(1817,756690503667785768),(1818,50581561843748),(1820,62129185398829),(1821,123705863176220),(1822,1153061707239252167),(1823,981897982155915292),(1825,8301940157861751685255),(1826,123705862881296),(1827,508942495712141344),(1829,572024230469156911),(1830,490925348289396781),(1831,72846082535910472508784797),(1832,572024227247915055),(1834,10884056434532395089986),(1835,4169401049955797368837),(1836,68010047270111171421732997),(1843,572024780225306694),(1844,58337681405931764137042065),(1846,59379735519302),(1847,495452590436704303),(1849,4169401060405856100425),(1850,1013431426018943123),(1851,572024227046481959),(1852,62129655373872),(1853,574473699433001609407595872390),(1854,77077839584549018143350918),(1855,7342632904284024488068),(1856,91812912341014),(1857,21103786620225480697436294949256937516),(1863,1182079708142305030480018038910642300788211735),(1864,262474421489161483201370275844),(1865,17614360195764928077432756408097587204),(1867,436889300593090577),(1868,140202833797270),(1869,4169401049959085973521),(1870,1085494517682479270),(1871,8892407130847169839230),(1872,999920078253678749),(1873,2576128490155799620174094575067180),(1874,2150158270771006118239079124811820),(1875,6789108966739917545608),(1876,29140413947945),(1877,328789163828887559),(1878,14899929271),(1879,153825243944818340661019213899207897399302),(1880,311994441502579288907440308268),(1882,1148541615004549172),(1883,15089945617330784911409),(1885,9408663730893022838934),(1886,9408668240540165521570),(1888,9408920465212465315952),(1889,7637744768020833730696),(1890,8117414157133615865989),(1891,67405252188283597323616392),(1892,62127776047141),(1893,572007736318550042),(1895,114912388489348),(1896,32989308690452),(1897,8523143429417253658646),(1898,292763115857379348),(1899,423386197420032007),(1901,887264655956156457),(1902,1747451636101980164),(1903,17614035657403322253988199937570127876),(1904,51683154124822),(1905,69825095983126),(1906,495452590235639891),(1907,571987392802971689),(1908,756683909819277361),(1909,127005875314835),(1910,123155302629472),(1913,454896551404675113),(1914,131951395651696),(1915,463922444504588329),(1916,2150187976797813011479619313131526),(1917,144296673138186089538664762078392423350311),(1918,35738154770449),(1919,463901001746030614),(1921,1085478024068276390),(1922,9445818439365111021737),(1924,7379454290852376666167),(1925,139650796011693),(1926,277330607695589446404731625488),(1927,887268506998317097),(1930,3800484190580187258921),(1931,454917443333464069),(1932,8264961052936457691189),(1933,9408852908468805959873),(1934,1148541614803255489),(1935,1153045214430617793),(1938,463918595274448951),(1939,122106193731488467680346156),(1940,436891499951816733),(1941,53332488675393),(1942,1144000075715584033),(1943,864776896872185889),(1945,28412966742125985145077764),(1946,905329639316234388),(1947,9445602264933259935889),(1948,4685981958111276490793),(1949,17614035657403322253988199937570218005),(1950,122105677222655503660146720),(1951,508963389520404559),(1952,17046528094),(1955,62569032400989367489888392),(1956,544758906069052577858347663492),(1958,963870386218524806),(1959,66498889896492249520439428),(1960,11953940563712092479558),(1961,118780872779649556926545964),(1962,17614299425299583302691257629165535298),(1963,8855446083207178076304),(1964,120959769542813),(1965,508942496181952553),(1966,1004359347591520278),(1968,1085487370991116421),(1969,35737819324452),(1970,4058747614811174461495),(1971,8486321985118030757917),(1972,8781695141207252517064),(1973,571992890830880815),(1975,126113435359428612),(1976,7969822190144019922972),(1977,144296673280162957671179105701973771796520),(1978,1148541614467653830),(1979,1148550411634352318),(1980,1148550411634352311),(1981,8781695141205104771240),(1982,1572971),(1984,140202833797303),(1985,123709958054086),(1987,9445881507354026451127),(1988,123709488226505),(1990,1148545463832207567),(1992,72543814219048257260617760),(1993,75321378766864),(1994,8892344059559316570269),(1995,123314344747336098625716290),(1997,968374535534575763),(1999,53330676514871),(2000,4538408008819061309486),(2001,279807395686100108130711355421),(2002,633893309312767021187264168093),(2005,547227834528895546174341185669),(2007,121509860581509),(2008,1013431426019328133),(2009,1013428677239939205),(2010,427877702889340951),(2012,50581091942429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2516781 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a245da835718fd 0x6741f888c70f3a 0x42c5bd80cb030a 0x20a40508821017a) (w 0x70429a800d0306 0x1e72006c04b1036 0xc544788391078e 0x144c08081050db6)) (q (w 0x208440a88231192 0x15f400688130142 0x2aa43508322817b 0x29742d7817302da) (w 0x3a443a48b150a2e 0x1a1427b84f9044a 0x18a40e380bd0d1a 0x7a458e8b790c4e))) (q (q (w 0x208c1e9881f0ba2 0x284410857d102a 0x118c35140bd882e 0x3dc2065c5570b5e) (w 0x62418a88f11f26 0x204c2d88185031a 0x1e72082c57d001a 0x2f4082855b0f9a)) (q (w 0x306c41440bd882e 0x4040ef8315117e 0x2f440c88d91832 0x3440980a11042) (w 0x312c41440bd8afa 0x306460d810103be 0x284410881911b2 0x42e00688130626)))) (q (q (q (w 0x5b66398b6118a1 0x156c3ce819b00e5 0xc4c0858417020a 0x3440980bd0fea) (w 0x7da05ec9a50afa 0x231c46c86890dd6 0x14d45bd41058b1e 0x3440981a90217)) (q (w 0x207a0e0c0bd103a 0x2a0c08241c7886a 0x20a434081c71032 0x204c05088210382) (w 0x269405e881d001a 0x299c32a86bc820b 0xa3c17d83bd0b36 0x2843df837f0d92))) (q (q (w 0x204c18a8105103a 0x70605e800d1262 0x7044148a8913d1 0x14d4025881b1506) (w 0x2f440e8821062a 0x414413800d1026 0x37ac3de41c18142 0x20a43488a8919c2)) (q (w 0x2c4479f892f006e 0x105c40a882315b2 0x20842e8804b1036 0x34409861d0142) (w 0x70440f80650fea 0x41441380bd103a 0xbc01b821c801b 0x2f63118ac28143))))) (q (q (q (q (w 0xfa441081df1679 0x15f428b8ef71236 0x206c0068811021a 0x41603288270096) (w 0x36041b58bb71641 0x15f45e5891b0a26 0x3c544108223021a 0x209c0828819040e)) (q (w 0x12c40d881f00ca 0x204440e88151046 0x196414800d0fea 0x41600688db1021) (w 0x2072032c81d00ca 0x1b1c6e24105820a 0x156c24185ae8383 0x29c4086879d0a2e))) (q (q (w 0x20443df82d70d8e 0x15e40828829001a 0x71e0328319103a 0x7de25a85790b5d) (w 0x852103c81d104e 0x145c080812f00ea 0x265440c821587d6 0x156c3ce89230336)) (q (w 0x19418c81c7040e 0x204a0e3c81d0af2 0x20440e382079aa6 0xd3a0e3c81d001a) (w 0x1efc10382258d8e 0x20a4032800d1022 0x20742ad879d020a 0x391c6cd8f3c840f)))) (q (q (q (w 0xa3e2a885570e6e 0x66c0398ad71031 0x209c1478813122a 0x8340068811040e) (w 0x20542ad879d00ca 0x1ce0e3881d1046 0x19410688e30fbd 0x3440887370e12)) (q (w 0x15442ab80730b56 0x20540e38823103a 0x340868810840f 0x81e1f983f1040e) (w 0x107c212802f089d 0x3440882070a2e 0x208c2a88557088e 0x16b42d581c7102a))) (q (q (w 0x24520e3c81d00e6 0x206447889951c46 0x156c4918065041a 0x71c0398185103a) (w 0x346a9881080e7 0x310c3ce41c7903a 0x20a403287bf044a 0x416039881d020a)) (q (w 0x41608281c71025 0x209c0398bc51039 0x31b46ad4105820a 0x14dc0b6811f0afa) (w 0x1a40828819013a 0x1cc0e38813122a 0x83440e800d0a12 0x17fc58d406580ca)))))) (q (q (q (q (q (w 0x1944d2407385ae 0x10ba082c10b00cb 0x344088105033a 0x60c414410b80ca) (w 0x240a085c8130216 0x20a400688110096 0x42c1c68931020a 0x141a082c0650b4e)) (q (w 0x3c7c701410b88de 0x5b603286c911ee 0x33a0c1ceb500c9 0x209c40f861d0ea2) (w 0x11bc0c184ad020a 0x33e03283a50a0e 0x206415c8cc714b5 0x387438c84d10ef6))) (q (q (w 0x11bc0b68813019e 0x41441380650a0e 0x10bc40840cf874a 0xe940b68813001a) (w 0x2c820b6c0cf01f6 0x2f45e580a106d6 0x20452382b70436 0x15c43fa8d81021a)) (q (w 0x2d4c40982fb00d2 0x137427288190ef6 0x3f449187cf02da 0x205441180cf01ea) (w 0x206c2d3800d1022 0x12b4082882700ca 0x2862b481a080d3 0x1940068811085e)))) (q (q (q (w 0x15c46a040cf80d2 0x206c0068811019e 0x25e455088d0819f 0x5b603286c90356) (w 0x1a40b680cf1025 0xd840c58a8c819f 0x209c006881102db 0x33e067877b020a)) (q (w 0x33c40980691e35 0x166c17d406980ca 0x169c06780690e7e 0x20a4032853500ca) (w 0x114c5d340658096 0x3450a881080d3 0x36025881b00ca 0x30ea025c4a300d5))) (q (q (w 0x2b4c46e85b504b2 0x29dc6078aef127a 0x1961b4818f072e 0x2882035c1e11605) (w 0x289c1e040cf8b36 0x165447b4105862a 0xc9a0d0c5610307 0x2a020e3c4e90bfa)) (q (w 0x11944cb420789d2 0x16542cd8b6884b3 0x158426b8b68851f 0xbee0eb85c90b9a) (w 0xc9e56687dd0041 0x1db21a7c5270fd1 0x399c4f943858a82 0xe9630e88448723))))) (q (q (q (q (w 0x1502208c5670641 0x116402d442f822e 0x3bd409c44358af6 0x285444b444f812a) (w 0x3b045f38b9c8913 0x15d62ce80688a83 0x18fc0f587c9050d 0x124a2d6c37304fe)) (q (w 0x2ba22dec59d129a 0x68c64045c1866a 0x203477988ac8c13 0x153c4de461f9016) (w 0x34dc456880d0cab 0x45c77a876d19ba 0x26f232bc5310226 0x1ed4456880d0ab6))) (q (q (w 0x117c77a895d1016 0x1484291859d0812 0x19de2988a3f0cae 0x26f4406831918e5) (w 0x148c2048ef5115a 0x99c4dc46818a62 0x6f40ef804f0456 0x1a6e1708e350606)) (q (w 0x34dc34d89bd1019 0x49c3b688ad07c6 0x4940908113022e 0x1ed42ad86810202) (w 0x49633b81a50336 0x26540cd8c430f69 0x19de4de880d0632 0x156c4068f350f69)))) (q (q (q (w 0x3ac4568677153e 0x2304092889705e2 0x496170888911b6 0x153c3508f0f0a0d) (w 0x1ccc23685ba8cef 0xb8456784f70b77 0x1a0456488968d03 0x21d44448481122e)) (q (w 0x16ea340c8b90e26 0x177444b80510d12 0x5141e98b7f0eda 0x34dc28381670a96) (w 0x23043408c41173a 0x19dc552862711b6 0x1ac3898775116a 0xb8443a88b9038a))) (q (q (w 0x25741a383350656 0x3ec673880d0a6e 0x4941a487b50336 0x1db2092c8ad1112) (w 0x14c40d88407182e 0xc0c13e8e928b77 0x1482340c2e111ca 0x15d45ce469b8b3a)) (q (w 0x228c3c08e1509ba 0x10a477a85068dd7 0x6a42c985610b8e 0x187a214c4090a72) (w 0x187e1a48ef50cae 0x187c3da8df715fd 0x1bac460842908be 0x28fc20384030812))))))) (q (q (q (q (q (q (w 0x10a645185390352 0x23da30fca151181 0x286c76085410ac2 0x10a444b861f1c2a) (w 0x10a645185390352 0x230450a851d112d 0x187e29c85610306 0x230430f85930911)) (q (w 0x122629c85610306 0x228c70a8a1b0a81 0x28544fd88968a83 0x22c77a461f8a72) (w 0x159c1ef84390a0e 0x230430f8b9d09ba 0x14e421484890a82 0x222409288a30352))) (q (q (w 0xa0e2b38282824b 0x32214c55b0f69 0x26f44564125824a 0x66c3da83490ab6) (w 0x122600688a3101a 0x228c44b857d0325 0x2d845b7876c8a83 0x14dc2a0811917f2)) (q (w 0x66c04e87930f6a 0x22242448313034a 0x3d3a244c125107e 0xf1c07d854f1452) (w 0x1e4c0c685b10a6e 0x1b3460187b5058a 0x228c51f86ad0b06 0x14dc2274541862a)))) (q (q (q (w 0xc5408a81110eda 0x22242a088c114a6 0x113e2448125107e 0x14dc5e38ef51a79) (w 0x15061728d468913 0x187e03880630871 0x195e08e811b0ed9 0x12246b781110ed9)) (q (w 0x113c0d483151c86 0x4964448125107e 0x309c1f28c6f0c5d 0x1b2c18982d70c06) (w 0xf420843e589d2 0x164c28d801b1cb2 0x113e55b852d0b2e 0xa52244c47b0c5d))) (q (q (w 0xebc613867d0bfa 0x2e9214ac4e90d96 0x19fa317c5fd080e 0x1bae2748f890cb2) (w 0x1bc632c89470fc9 0x12ae20185970955 0x6c2c985610b89 0x1bc433e862d0956)) (q (w 0xde41bf837d0182 0x28d436e81ab074e 0x18bc00c86cb002a 0xe9e29683e509d2) (w 0x9c4378c6f10cf9 0x1b2c1bc837d073a 0xb1c61046f789d2 0x1b2c14a83c08e13))))) (q (q (q (q (w 0x12242278c46852b 0xa52138c6cb04e2 0x1b7413886f70e12 0x13a43178a030032) (w 0x9c6365852d07ca 0x280c13886f7074d 0x13a4296862f0032 0x6c23d867c84e3)) (q (w 0x23b466585cf0cb2 0xc1c1be83a10746 0x13a4296862f0d96 0x3042558fb0852b) (w 0x122423d8cc90356 0xd246d740c1802a 0x18b4194825286fb 0x68c1d5801b0292))) (q (q (w 0x311c1da85cf0b26 0x6400b866d0182 0x14b413882950d96 0x1b2c37586f109d2) (w 0x306274852d0c5e 0x288c2e7856b0035 0x52636581a3144a 0x1b2c2dc8c2f1f61)) (q (w 0x203c3fe88ae8747 0x1e6c3fe87ac874f 0xe9e1d383ab86fa 0x10421dac0eb0821) (w 0xe9c30d847f0086 0x13a429683e1076a 0xe8c62385930036 0x299c1df800d07ca)))) (q (q (q (w 0x304274852d0292 0x30613882950d96 0x173c2c985670035 0x9c406083b10b9a) (w 0x1b2c274852d1f12 0x3e1c617801a8183 0x1b2c7c480c10b32 0x52616883528183)) (q (w 0x34e42d284950829 0x11342998c2f0ace 0x6427486cb0892 0x1462138c0c1002a) (w 0x141c20a803d0bfa 0x13a400d85611a72 0xf61f18533002a 0x33ba14ac4051165))) (q (q (w 0xf414a801517e2 0x3201ec53307c6 0xd4e47482958692 0x14cc1f1803d1289) (w 0x494060827109d2 0x81c0d48104807b 0x8401281c7079e 0xdfc7c38c5f08b6)) (q (w 0x18418440c18d96 0xc541de406380c6 0x232c1ab86a70656 0x17342a785710d22) (w 0x1b2c02481a91222 0x30461b853309d2 0x12601e81250a66 0x14b408d8b591401)))))) (q (q (q (q (q (w 0x2b3447680208183 0x30220e3c52d023a 0x71c17c852d0182 0x340c2c98c46838f) (w 0x1240e38f8908b6 0xf601e81250d96 0xa0a024c5fd1201 0x6a450d41c78a66)) (q (w 0x494365803d0a66 0x6a429a81d6807b 0x9c609282078d96 0xd5c1bf8a411115) (w 0x3e1c62f890e8507 0x2f742f843a38d96 0x19bc33a8105156e 0x169c47c85cf0b92))) (q (q (w 0xc541e082d11b8a 0x222c348849b0d96 0x28d419582830746 0x21f413881a9062a) (w 0xf43e981250d96 0x75c1a7890e84e3 0x9c40d485271446 0x9c601e81250d96)) (q (w 0x5361a8814d02c5 0xbda141c57d172d 0xd1c6d7825f84be 0x13343e2862a8747) (w 0xddc48b43a788c6 0x32c32e43b186de 0xd2c19b81511ac6 0x5462ad869111d2)))) (q (q (q (w 0xcde4658aad11d1 0x36c21a5c1bf0431 0x1a1c5eb43b58aae 0xf962ca86be87c3) (w 0x2a943fe80eb0ced 0xd0438a444f838a 0xf861f082f08683 0x11ee3d68c390f41)) (q (w 0x32fa244c4e51c49 0x7144ee449b963e 0x1f0a316c6550b73 0x2ce41cc82a70536) (w 0xe1232ac57d031e 0x19dc55243858cae 0x23c2824657838a 0x4cc09c8c150222))) (q (q (w 0x177c12c83da8cb3 0x197630e8b3e87b7 0x1aba336c4e91295 0x102a337c9b107d6) (w 0x15cc770440b9a56 0x19de1a48b048ceb 0xc8600d8faf0641 0x145a357c33d14dd)) (q (w 0x3dca375c10f07e6 0xcf47cf46f184ea 0x43c01986e08def 0xbbc1788d2f1c0e) (w 0x444be830312d2 0x377a087c2e105f2 0x45c3b6470993a6 0xcbe328832e8e33))))) (q (q (q (q (w 0x33a2328c2e112dd 0xcf4328472f9b1a 0x1c6638c85208e7f 0x12223a1cb3b0b91) (w 0x17242e78caf0b2a 0xd1c48c4489834e 0xbbc3a8c2f90022 0x1c6408985208ed3)) (q (w 0x1dd662287a08e33 0x18744d189390cb9 0x1e761b1873e8ef7 0x36723d9c97717ad) (w 0x38cc3fc47bd8ab6 0x34413380b48f8b 0x8468d40b581ae 0x15ac73a856301a3))) (q (q (w 0x34601280d08ac7 0x37a23e6cb8d0f25 0x137406847cf865a 0xb843b483028fa7) (w 0x1f761b088688ed3 0x3423f2c70d1db9 0x173c2e484e50b2a 0x393435247e98356)) (q (w 0x38f46cc480b868e 0xd8c43448118a3a 0x1de45a9880c9027 0x39ea275c4eb09d2) (w 0x164c712481587c6 0x2b242cc8ba69033 0x18743108f509037 0x20141e98c24903b)))) (q (q (q (w 0x156c2b889ce903f 0x341c486be9043 0x1f42411c5210202 0x203400688050692) (w 0x156c41088230d8e 0x189c39c47d1901e 0x3bc65586db0e02 0x1aac342869301da)) (q (w 0xd2465286a714de 0x120c4ed482185c2 0x208e1a488210d4e 0x1f44413c3fd1001) (w 0x1f4429588268fa3 0x239408086188fa3 0x1b1c35f8357001a 0x108c3ff4827901a))) (q (q (w 0x25741f483d300ea 0x3ec29185070262 0x66c712856d0a56 0x3ec4ae48298202) (w 0x214e70d86bc907b 0x14ac07d895d19ee 0xd5c0cd86c70ada 0x1eec006882911ca)) (q (w 0x209c2cf859d1c4a 0x2e6a413c79b101a 0x2392414c56d0a52 0x16bc2db8b2902ea) (w 0x21c63ff84c310cb 0x14ac5648faf1a6d 0x153c438800c90eb 0x130c20f83d30a0e)))))))) (q (q (q (q (q (q (q (w 0x44c3aa88750ffe 0x336c692852107d2 0x21c60cd852b01f6 0x33dc195877b1009) (w 0x14ac07d856d12ba 0x21c42cf859d1c4a 0x1f443cd88270336 0x3c240f84827901e)) (q (w 0x7c640487fb0ffe 0x1dec6c68b93122d 0x3ec29b88050c3a 0x245a438c8090ff6) (w 0x201c00683f71016 0x7c4438880d167a 0x77c1b583710196 0xc04342868907d2))) (q (q (w 0x144c33a85171236 0x15f408688e31dae 0x209c40088090ff6 0x7c640787d10f36) (w 0x1fdc2be8ab91001 0xa454c8a528fa3 0x200410a873919ca 0x203407d86590a56)) (q (w 0xb1436385510aae 0x6140c488ff0f36 0x1ffc1c688090ff6 0x8563e887bb0fee) (w 0x156c3cd8853193d 0x301440686c70f76 0xdfc62e8779042a 0x8563ff87f70fa2)))) (q (q (q (w 0x23fc29b80fb0cb1 0x263c3bc819f0fee 0x2a6421947d1871a 0x66c69b80fb1eb2) (w 0x1e6c3fb838d11fe 0x153c10a84338ab6 0x209e55c87f6842b 0x209c40082151885)) (q (w 0x339429b87fe90a7 0x32c04787390272 0x63434284830ef2 0x16c42d785130a2e) (w 0x2a6433a80290afa 0x294c40487fb0202 0xe3447f819b01f6 0x1e6c40082150fee))) (q (q (w 0x203c0f8882710a6 0x203c3648c9683e3 0x8560f888030346 0x166c2b188f511a1) (w 0x68c32d880f042a 0x8da10ac1f11006 0x16542cd8e2508de 0x120e0f88803101e)) (q (w 0x158e1f98cb11bd1 0x203c36488f50c11 0x85424181f11006 0x173c2cd8b3a842b) (w 0x1b2429a84838b9a 0x209e40781f11006 0x23d2429c61d1009 0x2cec0c1487183e2))))) (q (q (q (q (w 0x203c26e84d11c4a 0x1d0a43ac1f11006 0xb723a1c599094a 0x1fd464a87f711fe) (w 0x13cc237850701d6 0x1e6c1c68b3b0fd2 0x196c40786c9042a 0x21c443a81f11006)) (q (w 0x158c18248ab904e 0x1fdc08682ab1582 0xd5c1bf8aeb13ca 0x22ac78f815f0a9e) (w 0x21d43ff87431002 0x202441384ad10e2 0x203c0f888030d92 0x200c0d482150f36))) (q (q (w 0x16542e4415f83e2 0x120c26b8b3b1c4a 0x21c40d4821583ae 0x203c0f888030d92) (w 0x20020afc15f101a 0xf43fb815f142a 0x30ba0f8c65b082e 0x1fdc0af83751692)) (q (w 0x1b2c32d8417007a 0x158c40c87e08ac7 0x158e0f886cb1676 0x12ac09f80b702fd) (w 0x18c431f86270c52 0x20144038a6d1ac6 0xdd440487fb16fe 0xf43fb815f09d2)))) (q (q (q (w 0x165c240865b082e 0x40463b854f030a 0x288c0d1879b11da 0x7c429686cb0ac6) (w 0x2de465815e807b 0x153c05b83750865 0x57c01e88030b06 0x4045d088fe816f)) (q (w 0x26c00681310272 0x6343cd877901f6 0x2dc2d881850312 0x200c2c18537071a) (w 0x57a01ec15f007a 0x20342c187d1119a 0x57a05bc15f007a 0x1e6c2ad8189170e))) (q (q (w 0x35bc5f740b7816e 0xe3447f81a91c86 0x2dc40182f90a66 0x57c46f880682ff) (w 0x1845b841f1901a 0x2f7c5a18baf1c4a 0x10241ba81f119a2 0x200c299803d02be)) (q (w 0x10ce0bf87f7016e 0x59c3aa81451c49 0xcac3cd8d37036e 0x358c6d7837d0a9e) (w 0x71c00688050c3a 0x57c21981a914f6 0x2dc401803d101a 0x1fdc50a815e807b)))))) (q (q (q (q (q (w 0xf601e880102fe 0x26b2032c58300c9 0x2d2429040b787e2 0x3417083010202) (w 0x1e6a0bfc52b06ea 0x6740dbc7f91966 0x14ac28e86ed0352 0x1b2c51144338b2e)) (q (w 0x57c0d4837503e2 0x14ac2198569036e 0x1664466880e83e3 0x104c28e84338ae2) (w 0x3662255c52b03e2 0x35e440783751692 0x7c629784ab03e2 0x3ec1708c630f35))) (q (q (w 0x158e07584ab8fea 0x1fe4376c33d0019 0x193c14586bc8e87 0x5062bc81408517) (w 0x193e229859d17c5 0x9dc76a8ea505e1 0x16c23aac3950732 0x1a3440547d18aa2)) (q (w 0x14d408a8dbe8feb 0x20663fb88ff14f6 0x104629a80fd0821 0x71c3ff803919c9) (w 0x2a64006830d0256 0xab46b288050822 0x20041ca839906ae 0x17143bc85710b32)))) (q (q (q (w 0x202429a84830e96 0x1e6c46287f709c6 0x1f1453b880f0d8a 0x2bb43344039871a) (w 0x95c716412b8c76 0xce4113839917ae 0x1d3c26180bc8907 0x12ec213474b922e)) (q (w 0x38428a474f84b2 0x1b6c6c8891d0016 0x37ac6bb841b083a 0x2bb4725812b0c4a) (w 0x1104348823d0c76 0x386003807f00f6 0x12b42b88c4f113d 0x1e3c7a08825034a))) (q (q (w 0x196c4fc885115aa 0x6bc2a0423d8102 0x38141a68715108a 0x12ec2ae86331586) (w 0x1d2c36d82591bd6 0x358c2a7823d0c4a 0x1ab40708d671b5e 0x1fc03d84410d22)) (q (w 0x339438840e1800e 0x14443b0841b017a 0x38422284f70b0a 0x12943c040e180fe) (w 0xd3608b8b42847b 0x293220ec27f050d 0x37c65a444581c6 0x140c48844fb89f6))))) (q (q (q (q (w 0x140e0d484e90d96 0xec62c885890761 0x18ee1e08db3025d 0x1b841b583710e25) (w 0x225c3eb8f948dc3 0x20042dc888e8e97 0x15c446583571b8a 0x15840d4853505f6)) (q (w 0x2da47c388990692 0x2262413c6cb09ae 0x173c147854f11d2 0x1b2c0d4853505f6) (w 0x81c3d48349104e 0x81e00688970e96 0xbee2b2856d01a1 0x290a3a5cc231119))) (q (q (w 0x209e2cd837f0d92 0x34f41848a131655 0x3ec3d44871862a 0x223c6cf8a31133e) (w 0xc5442e88931dd6 0x21d610386331122 0x187456f844f0019 0x81c43a8801111e)) (q (w 0x378a43ac88d0a6a 0x199c6ed831f15da 0x287c5368daf1a52 0x1cd218fc6911bd6) (w 0x287c6f585890b22 0x224c348887514da 0x1cd6446820710ba 0x1fa46168ebb05b9)))) (q (q (q (w 0x99406885670822 0x209c1de83c11f0e 0x14d418a837f0d92 0xb7439a889885bb) (w 0xe3449982070cb6 0x223a16ec7d7111a 0x29bc07585350ef6 0x342d382dd1066)) (q (w 0x1fa62ad88208e6b 0x1fa42bc88230b5d 0x442ad86a70c2a 0x1e2a3f4c34905f2) (w 0x13443e9482196a6 0x208e2968b828fa7 0x16ea198c3310681 0x2b221a0c407128a))) (q (q (w 0x16644eb45bb8a52 0x3de07b844a90eb 0x155423f87a10086 0x1f1c6d789bf0c36) (w 0x312407b404381d6 0x10c0ef8dcc81ef 0xd5c1b786290622 0x215c42788cb06fa)) (q (w 0x11142b883e9080e 0x112c68e85d301c6 0x3dc3d083490822 0x2dbc42688430f8e) (w 0x340e384dd08ba 0x2f32021c52d07be 0x187418888a703be 0x9c4465837d06ae))))))) (q (q (q (q (q (q (w 0x15c4071800d082e 0x14b42e984071a3a 0x324c1874445838e 0xd24551880f0626) (w 0x111445788b704e2 0x38c501800d082e 0x14b42e9840707d2 0x187418f4445838e)) (q (w 0x1ebc3db82710c66 0x101c22287a30f5a 0x27f420b88290ba6 0x14b40e3850905f2) (w 0x34dc28244459406 0x14b45b7841704e2 0x34e44ff87d288ff 0x111406045d38a5a))) (q (q (w 0x73a222c47f0046 0x22dc0c3839506ae 0xcf463e87b7115e 0xfa420380431052) (w 0x280408d80c10b32 0x14b4011800d1a3a 0x4c6044043888a 0x14b45b782f91a6e)) (q (w 0x342021c043088a 0x213a060cccf0cb6 0x22dc36581851026 0x13a443a87e10b8e) (w 0x334441c85930a5a 0x7345d541cf8086 0x18746308bff1c56 0x22dc3648068888b)))) (q (q (q (w 0x1ca4222884f06ea 0x38e46ee827d0e26 0x22d430e88e50606 0x3408082e1039e) (w 0x22c429684170a42 0x334441c8593114e 0x37dc51e40698086 0x20e40e7cba10202)) (q (w 0x213a222c00d0086 0x1b243d78a6f0686 0x35e443a881b01ee 0x340758445116e) (w 0x10c41c852d038e 0x1a406040438fc6 0x10e02180699f12 0x38c21c80610ed9))) (q (q (w 0x2145a184070ba6 0x13741ef81c70086 0x148a021c52d00d2 0xf42034c4091752) (w 0x21669b80f505ea 0x34dc07a82f50895 0x13741ef81c700d2 0x27d2034c0430a5a)) (q (w 0xf3c2918a7f0246 0x14b419380850eda 0x3d469b80690bc2 0xf3a042c04305ea) (w 0x141c1f1804305ea 0x14b40348085064e 0x1484073854c8087 0x3e2402180250b26))))) (q (q (q (q (w 0x27ea021c52d00d2 0x14b4011802508be 0x1a602185670ac2 0x2b42042c12510a9) (w 0x38fc1e88f7506a6 0x3e240108d030036 0x15842b3856900d2 0x2d72021c0430a9e)) (q (w 0x238c48284551016 0x2b12034c6910a2e 0x1b0a060c2ff0d16 0x29b2071c6bb0752) (w 0x167435d40f795b6 0x85c12d8dae8247 0x30212dc1bf068e 0x1d8474140c183ce))) (q (q (w 0xc9e2c78a1f15a6 0xc0a0a6c2450299 0x32b21a9c1e50212 0x11c447b43a9837e) (w 0x30b2222c5990f02 0x1b5c779447f9452 0x2041ab888f1aa2 0x3a5c44644dd9002)) (q (w 0x367409980350a6a 0x342c3968de701d6 0x200442e8893111e 0x25f40f081e50206) (w 0x200426e88e50202 0x1376234862a83cb 0x153619e86a717ae 0x174e36382c70775)))) (q (q (q (w 0x66c49989df0f51 0x13c4146462b9092 0x29c4708453089a 0x66400b801501f2) (w 0x3e62ad8fb8802f 0x26c43e8e571b39 0x239455880590f0e 0x4bc03a891312fa)) (q (w 0x5ac06d86d10a9e 0x225c07c87a9029a 0xf0c36486c7111a 0xd5c0de892904da) (w 0x3e6006837b0076 0x79410e8aa715e1 0x14dc015803510fa 0x4040818d9d0266))) (q (q (w 0xd4c4898d5f03c2 0xe34449897d11ca 0x2ba20f2c80105c2 0x23940818b210ea2) (w 0x20040f281c312fa 0x1e1a0f2c85d1126 0x77c11580991562 0xb24112889712fa)) (q (w 0x9541ab87d703ca 0xc8a0f2c14f0076 0x32c438983350d2a 0x30144be85810e6e) (w 0xb8442e889310fa 0xf1c60a8f4c844b 0x225c26482250a6e 0x1e1c1e1818d0d8e)))))) (q (q (q (q (q (w 0x59c05682670276 0x153c2a8855702d6 0x9541ab82f903ca 0x3e607c800d0076) (w 0x14d40b380e7078d 0xec36485690f06 0x4ec07c888c8277 0x7846858de681f3)) (q (w 0x224c400897d06a6 0x4ee170835710ba 0x22320f2c18918a9 0x21f444b81e50d92) (w 0x4ec70f89950d8e 0x1f5c00680f90f52 0x3ec64a87a881f3 0x3e4075800d044b))) (q (q (w 0xd4409d87a881f3 0x4ee01d80f9001a 0x14d43c389df1119 0x40411581330132) (w 0x21f44be88e503be 0x1ea409d8c99132a 0x341a8839d04d6 0xd5c01d80f90656)) (q (w 0x1cd40f2888c81f3 0x1ea4075899510fa 0xcac0068a0514de 0xa144be413b8fae) (w 0x187444741e58502 0x22343c38897181a 0xee4364829905aa 0x70444b813b077a)))) (q (q (q (w 0x3209dc89901f2 0x28da133c32b13c2 0x329435586950c3a 0x34344d9426d8d4e) (w 0xdee06d80dd1b3e 0x1b7c34a8a2b03a1 0xe740e58f50873b 0x1c3437f872707de)) (q (w 0x370c07886ef0de6 0x9b42a8855706f6 0xbbc0a781bd0066 0x224c170835514de) (w 0x130c195820d10ba 0x34133887d111a 0xb041e083b90d92 0x4ec120824b04e6))) (q (q (w 0x226407c81c1112e 0xa7c0f286688277 0x89607582248383 0x1b2414c874b07b5) (w 0x1a0c1de83b90e52 0x176c1958af30e26 0x347c30e806b1abe 0x3aa444781c51546)) (q (w 0x200444c80f91126 0x18ea133c2e10276 0x79c07589b30202 0x2d7c195889114de) (w 0x1f5c36383c1077a 0x225a07cc80101f2 0x4ec44c80f904ce 0x136405a40f9801a))))) (q (q (q (q (w 0x71426e413b8892 0x99e11c8d5f1bba 0x9b63018d0b1f71 0x18c44478dcb117d) (w 0x319c69b86bd185a 0x1c747bc889106fe 0x341368de50d8e 0xebc315855b10fa)) (q (w 0x225c10382dd0d8e 0x6943c3819b0f52 0x3c1436e42079092 0x3de4103826d862a) (w 0x212444b86c706fe 0x81c4a78104840f 0x2124363837f1ef2 0x1e5c4474105912e))) (q (q (w 0x81c47d8890840f 0x21f2103c8010d8e 0x17f425685fb0842 0xd430d86790cfa) (w 0x379c6ce802b15e6 0x191c4478d0b1a3e 0x224408181df03c2 0x350c1a9830105fe)) (q (w 0x200410383570742 0x3407c82e10632 0x1b1c356885d1126 0x9047bd42079066) (w 0x18ac43e85fd1322 0x1b1c3eb8b5f0c8e 0x212410381a50f0e 0x6fc0e186e085ff)))) (q (q (q (w 0xd4c1b881031bce 0x341708d431366 0x224c17f889103ce 0x81c0cd87a910ba) (w 0x6fe41988011092 0x1b1c542861b0ced 0x1b8217fc00d05ae 0x72c4be89b30206)) (q (w 0x186c69085db03be 0xec360437b8cf2 0xe86315887c873b 0x1f045e1837b0c06) (w 0x2174449888f0ba2 0xc640d287870d8e 0x224400682e105ae 0x24cc0cd87a905fe))) (q (q (w 0xcac4b9437b9092 0x77c78183a0875f 0xdec318888f1412 0x1e1c0df82ff1122) (w 0x24cc0cd81a50f52 0x21240828833040e 0xc6c09c4105912e 0x203c19e88e8837f)) (q (w 0x15e420542078ff2 0x200c3e2879b0b62 0x1a1c35242ff9002 0xd243cf437b85e2) (w 0xf6e238856e8743 0xfbe1a4855b137d 0x10fc21b808b07a1 0x10863638bb28817))))))))) (q (q (q (q (q (q (q (q (w 0xd5c1bc8d3f10ad 0xfdc4f68510886f 0xbda264c5790c6a 0xbfa018c15b0062) (w 0x1fe43cd81950ff6 0x169c0a7855b1006 0x8ee274823a82b7 0x308408085e100d1)) (q (w 0xf0453382d1156e 0x1fdc47f800d146a 0x6a43658a1515a6 0xd5c3b0865b0f76) (w 0x1a63fc815f1196 0x1a44018c4502a1 0x1fec40487f902be 0x12cc06640698f36))) (q (q (w 0x12f421340bb8176 0x3363ff807d07ae 0x13dc34985550a89 0x2ec0668917027e) (w 0x1c44672807d0146 0x1de413b82ad1672 0x6140d38399072a 0x29ac40786c5042a)) (q (w 0xd0c68c880311ea 0x1ffc3fd880900d2 0x75c71240698f36 0x1fda051c5271446) (w 0x57c74c8119036e 0x164c05140bb901e 0x1fe475681a90d96 0x232c46683690fee)))) (q (q (q (w 0x30040bf87f68147 0x2ec051c0a30ae2 0x28e29380a28177 0x28c40786c50429) (w 0x28e29380bb033a 0x6fa05dc04303e1 0x2cec07e8a3302be 0x2ec5ef871902fe)) (q (w 0x28c21982f90a4e 0x2cec21885ce8177 0x29ec69e81310d9e 0x10441c8880713aa) (w 0x148c40780d107d2 0x15c42cc85970b26 0x2ec3fb8ead0232 0x2ee051880d0a4e))) (q (q (w 0x25b43fb8f81101d 0x1de43fc82b902da 0x6740d381a90f36 0x28e051880d0176) (w 0x2d205dc81f0a0d 0x3ec07e8087017e 0x11243dd8b2b034e 0x61c4c540cd89b2)) (q (w 0xbe400688ff027f 0xa643cd80a3149e 0x4c409d80d70272 0x4ee0d380cd09b2) (w 0x54650a815f036d 0x2f820b6ca990fee 0xe640a58299048a 0x249419d818701d2))))) (q (q (q (q (w 0x114c224815111fe 0x11440b681330f36 0x1eec09d8087011e 0x33426c80a31002) (w 0x91469a413b834e 0x3a4492814b040e 0x11440b681331a7a 0x5443fb84530f76)) (q (w 0x1b0c103417f9002 0x4e41838925062a 0x1fdc0bf808f0262 0x2fc2e3854f02a2) (w 0x200409d84a70952 0x69c06684d90146 0x1fdc54c8870817f 0x278c50a83570ff2))) (q (q (w 0x203c4e486911482 0x2fc050859b094e 0x28c40087bb034e 0x1b1462f40a189b2) (w 0x15742aa8ea2817f 0xd5c05f880f11d2 0x1341ca880d055a 0x1fe43e28b530322)) (q (w 0x1e6c24087fb1012 0x1b2c50e8068809b 0xf4051880109ae 0x15543118326819b) (w 0xa544748daf0aba 0x57c0d480cd101a 0x1fec404879b009a 0x2843bc80a31002)))) (q (q (q (w 0x23941b68de8809b 0x40447f89b313a6 0x1e4154899f001a 0xf4c6b98a4500ea) (w 0x1a441c680fb046e 0x131c09580cd898e 0x1a4465786cb101a 0xf40af81a30ffe)) (q (w 0x1de405188011012 0x4ee02685690142 0x320a8ca6b0ff1 0x214c335417f9316) (w 0x3ba40ce85c7095a 0x203c2cd81b5101a 0x15a409d87f902a2 0x28c40080a1009a))) (q (q (w 0x1fdc47f8e4e809b 0x57c2c78a1500d2 0x20043dd838d007a 0x278c3fc40a18146) (w 0x28c40086910142 0x1d0c24188628277 0x1e4283800d01d6 0x10942f683d3005e)) (q (w 0x341c40383f1083e 0x138c2778e250ef2 0x2cec3fd8809095a 0x61405087f9009a) (w 0x4ec40786c5042a 0x1a203cc0a31002 0x1e42e28571033a 0x2cec05188010ffe)))))) (q (q (q (q (q (w 0x203c3628215009a 0x3ec01c40698276 0x275c2ca8e25038e 0x1b1410a818500d2) (w 0x2843fc813b101e 0x3ba201cc04d1676 0x16fc3a183990912 0xe4406804d1676)) (q (w 0x1a60c2803d0ff2 0x375c3cd88870ef1 0x2ffc0064079833a 0x28628383d3100a) (w 0x4ee01e87f91676 0x1fe459d806900f1 0x13401c880d007a 0x5b430f831080d3))) (q (q (w 0x1fdc11b8d3714f6 0x1654068856307be 0x1a42e785c70d72 0xe4406813b1676) (w 0x1a60518801009a 0x1a440788531b5d 0xf401c880d0e86 0x1e607d879a80d3)) (q (w 0x1fe409d806909d6 0xe4406804d007a 0x3442983e080d3 0x2843fc80eb0e86) (w 0x1343fc880d1676 0x12ac40c40a18072 0xe402684f30356 0x3ac050838d00d2)))) (q (q (q (w 0x201430e83aa8277 0x1ffc404800d019a 0xe4406812b00d2 0x2004050815f0d22) (w 0x1de407584ad0146 0xa4a066c13b09ca 0x35cc1f488070c16 0x33428383d3083e)) (q (w 0x12b4050815f0d5a 0x1ffc01c804d1676 0x286051880100d2 0x18747b48631063d) (w 0x2ec40388050c16 0x2cec40687fb1012 0x1a40518039009a 0x28c403c40bb82be))) (q (q (w 0x20340af87fb1012 0x1e640280bb0072 0x20140b5832b0ef5 0x1b3c2ca80d108f2) (w 0x8dc0ce85cf0b8e 0x20340268b3b01f6 0x2ee03c80a10072 0xc4380817911c5)) (q (w 0xc000891f01de 0x9dc157871119ca 0x2ce45da8399001a 0x69c2e38571030e) (w 0x13459d87fb1012 0x1f1405080690ffe 0x2ec3cd8b530ef2 0x28c40080790ff2))))) (q (q (q (q (w 0xe29a8039101a 0xaf2018c0511bd1 0x1c5c48b84b7096a 0x1f4459c8a1104ee) (w 0x120c4c5839511ba 0x15f419e818f183e 0xb6c10085d68073 0xb1440386cd0616)) (q (w 0x23fc1ab87791836 0x236c5208c5d0fee 0x57c0cd87ff0d5a 0x15f401c87f9007a) (w 0x1fec3dd88090f36 0xe600680031006 0xe40ad8c4502bd 0xc4018509001a))) (q (q (w 0x16cc29282bc8073 0x7442b8861d0c4e 0x1fdc37e87171d5a 0x23141b28d651422) (w 0x1fec4048ca30732 0x6542ad80391002 0x329407780031006 0x156c19e83ef1c6a)) (q (w 0x1a1c34980031006 0x156c7158aeb0d4e 0x1fe419e80031006 0xffc3e1404d82be) (w 0x38944ae87ff100a 0x30042b8859f0b3a 0xe5413b83610fee 0x3ec0c78b390732)))) (q (q (q (w 0x200c3fd88090a56 0x1e6c01c88010006 0x57c3fc833d009a 0x160c569404d901e) (w 0xc401804d00d3 0x73427d8b3080f3 0x1a2c17640a185de 0x201428383d30142)) (q (w 0x14ac3cd80fb0a9e 0x1ffa050c0391002 0x201c4b58cc3091a 0x287c4658a0d050a) (w 0x29bc3fb8c010ae2 0x36bc56f86290142 0x1e434887fb1012 0x141c1e985510aae))) (q (q (w 0x1e6c07d854f100a 0xc401804d188a 0x1e601c88010a56 0x1fe401e819b19ed) (w 0x153c03c832b067a 0x3ec01c88010a56 0x200c0268c450f36 0x236c3fb403d8006)) (q (w 0xcf43fc819b164a 0x14ac07d803d0d4e 0x1e6c34880391002 0xc401804d188a) (w 0x15b45d84003801a 0xf602e81ee8073 0xe52026c25712e5 0x16442234079881e))))))) (q (q (q (q (q (q (w 0x9d448640a18b12 0x16447240a395da 0x1a1c652405992fa 0x33618c80028177) (w 0x33b2095c0591bd1 0xd7c7a9413b80b2 0x3743ef88e50e0a 0x23aa004c2e10012)) (q (w 0x446e382fd09f2 0x198415e415185f2 0x365c6ce871b0322 0xaac1ca8393157e) (w 0x1b9c1f887d902a2 0x54617c80111782 0x25f20adc36b11cd 0x170a0afc3731cee))) (q (q (w 0x123a0b6c739099e 0x6466c3863d0b16 0x6ae3e187030a8d 0x3c9a0dbc3630d69) (w 0x1c4a0dfc373162e 0x39f42fb41f19bba 0x358c42042078be6 0x212c2cc8bc8842b)) (q (w 0xaae2a789588527 0x20ca157c18d0f0d 0x3d8421c42ed81f2 0x8d611a800285fb) (w 0xbfe3cf88cd0f6d 0x222c3ca89df0f6d 0xc7e17a87e2860f 0xc9e5ca80490ed9)))) (q (q (q (w 0x1dda1b6c9a70f99 0x2f64361437393be 0xeae0d28dbe8723 0x20d21ebc57b1195) (w 0xfc3b6440f942a 0xc7a01fcc150272 0x7dc7d14431979e 0x144a219c55b0d56)) (q (w 0x187444d44818b1a 0x123e2c78bea8913 0x30a044c0890005 0xb3c55580d9093a) (w 0x127604781a50482 0x12a62b584e31a45 0x3022255cc5d1061 0x1df2259c77112a2))) (q (q (w 0x15c424988350956 0x6a464285231cfe 0x7c08b81370756 0x1dca255cbf90966) (w 0xd243d384bd98ba 0x37fa267c00d14de 0x124c00684cf192a 0x2fe464285230ae2)) (q (w 0xeac1e3801f0956 0x45c09a80eb026e 0x8c611880028757 0x133e3c68c5d1105) (w 0xc9a26cc1011365 0xc9e29885090362 0x12c410f850f1d5d 0x1d440e087231366))))) (q (q (q (q (w 0x70c0e28edf0daa 0x13dc27c82e1159e 0x1fc421141c1866a 0x1c4c03f80350e9e) (w 0x704489806b1b3a 0x13e427b8dc3066a 0x3aa456780070d0a 0x1a4c39b41c185c2)) (q (w 0x6bc1f584bb0d1e 0x79c21184270bbe 0x12c603f8abd006a 0x1a7439b84bb1331) (w 0x126a26ec6910d26 0x6bc30e89d11bb6 0x23ac24584dd0d1e 0x1b6c6cb8d810a2a))) (q (q (w 0x1c4c38a876b0962 0x1ac4b98d5f0e22 0xb847548acf1226 0x1a447d08b8e8937) (w 0x3c3b5820f0d1e 0x3b7c388871512d2 0x3e0e281c305c2 0x3c46ff81031471)) (q (w 0x357c1a486df0dde 0xb8468f81c5113e 0x1ac7548ef30656 0x88e0e282e10446) (w 0x17fc2398f8d1a25 0x1f6c5af8a8500e6 0x1ce32386c70246 0x32239c59f19e1)))) (q (q (q (w 0x3ddc1bf88350446 0x11cc689849510fe 0x1cc09180031136 0x1f6c5af86c70c8e) (w 0x2f2c2b88cf080e7 0x1cc446810d06ae 0x191c35e837f106a 0x9d467640738d8e)) (q (w 0x11ce378897c8447 0x279a258c1df135d 0x1eca26ec6bd1242 0x11c400d44e3838a) (w 0x58c7a380d90a92 0x29c1d683b302d6 0x1b1c46783be82c7 0x8f6297823c875b))) (q (q (w 0x3dba0f9c1f30439 0x239402c83b38066 0x13ae2998db689cb 0x454013886b046d) (w 0x63c57a44f18222 0x189c12c8b1c89f7 0x2294021888a8a1f 0x16742cf80d08a4b)) (q (w 0x14d40c18f0a8a8f 0x1b2c69141838ac2 0xf3c00985670eda 0x15260218ecf07ce) (w 0x158e2a48cd90edd 0x1dbc2b18ac70025 0xf3a2a4c3cf0a92 0x18c44f745638026)))))) (q (q (q (q (q (w 0x1fcc78e85628ad7 0xf3c23a846f0a92 0x6d42ca845a88df 0xf3c3b6850113ae) (w 0x1d9a0dac53308de 0x11bc1f381b50a92 0x11be69587d0836b 0x4c2ff83191355)) (q (w 0xa540134319863e 0x3ac3bb81a502d6 0x2a7c68f8e970656 0x11d423c83190006) (w 0x124170875907ce 0xc7c3df852b0966 0xf4c3b6876f0026 0x1d5c0da87cb079e))) (q (q (w 0x3a5c01c87768093 0x3ec195875907ce 0x216c1a480270336 0xc6400181b50f96) (w 0x1efc1e987570eda 0x24ea01cc3cf0026 0x105c218843508b2 0x98431386890072)) (q (w 0x71442d88450bba 0xbd418c87bf0006 0xf4c3a685050eda 0x1d5c0da87cb079e) (w 0x180c00140398092 0x6d627487d28093 0x3332130c599051d 0x6640c0428f8226)))) (q (q (q (w 0x3fe07f83208303 0x2be214ac5331435 0x14bc22243198b3e 0xf3e1c085d28643) (w 0xb12210c3810841 0x184475842c5833e 0xd0629883408863 0x127221ac60f1ba5)) (q (w 0xf2c0364445802a 0xf2e308896a80db 0x3eaa22cc60f16b5 0x9ec0514475814e) (w 0xf8619e83e08147 0x355223cc8cf0d7d 0x1a44728449d8a76 0x6461fb81908a03))) (q (q (w 0x198a2a4c1c31dbd 0x1c37045638c42 0x110e221893a8adf 0xa227c44f0c59) (w 0xb2c00142c98592 0xb3616680028597 0xa0eac1d50005 0xb5400142c18582)) (q (w 0xb5e16b800285ab 0xa2c9c5ff0005 0xc4c00145978c02 0xb6616c80028627) (w 0xa161c2c30005 0x26400142298452 0x27604e80028133 0xa049c0930005))))) (q (q (q (q (w 0x23400140918122 0xc5e18b8002811b 0xa0fac1f50005 0x7fc00141f983f2) (w 0x7f60fe800283ff 0xa04bc0970005 0x8b400141fb83f6 0x8ae1158002845b)) (q (w 0xa119c2330005 0x8341024003845e 0x8261068208840b 0x181a117c20d0c15) (w 0x83404f45b3841a 0x836106831a813f 0x1f0a18dcd49086d 0x5cc1b5817d06e2))) (q (q (w 0xb846a189b31d52 0xea46d7443783ce 0x154455943a9868e 0x170e16b82328b7f) (w 0x1716298809d0875 0x1d6a05cc63f0171 0x10ea2e9c82b03f6 0x8b221dc09d0092)) (q (w 0x92418f80cd0b26 0x6e60dc81bb05ea 0x1d6c1bf86c704d9 0xcac19e87710493) (w 0x3421d862d0f2e 0x2f4c3d285370eae 0xc7e1e880390eda 0x2aa4177869d0a81)))) (q (q (q (w 0x234c3b78a5f1b2a 0x2c446af87710c52 0xf140e28f170f2e 0x17442f087590e9a) (w 0x9b61bf826c8baf 0x1db4195833d0491 0x35c41ab8cfc8493 0x77c1248dfb0eb6)) (q (w 0x1dbc3ec8a5f0c62 0x1784228845711a6 0x9263e5831f0eb2 0x156c36d8aeb0e21) (w 0x7340e583b301ba 0x29c22ffc97314de 0x1b1c300c2d7019a 0xd243ad80270c07))) (q (q (w 0xfea303c76d067a 0x1a4c29589171272 0x23ac3478ae70ede 0x17445dc874d078a) (w 0x37c3de8bd487f7 0xf142ff83fa8c17 0x182c07581cb0e9a 0x2f0c5378973039a)) (q (w 0x39ba1fdc5d105c2 0x181c1fd85ff83ca 0x1d642eb82490ee2 0x342e887cb063e) (w 0xbd42d387570493 0x3d642eb875685eb 0x2044aa461f8072 0xa6416d821d0eee)))))))) (q (q (q (q (q (q (w 0x24f439483570772 0x1d1c05c89170e26 0xf142e8850f038a 0x1a446e7876d0e9a) (w 0x1d6c18a819b0eae 0x3164195833d066a 0x9c30f854f0d4e 0xbd43b38691188a)) (q (w 0xf04192835485eb 0x8dc0d486cb0786 0x66c2c183368a1f 0x9c3b380cd05ae) (w 0xcf41a486070eb6 0x2dac3d246078eda 0x187e1e8876d0492 0x335c3588bdb0edd))) (q (q (w 0x1a441e885f10c62 0x181c24e89168c57 0xe43a683c5066a 0x2e435484510896) (w 0x1a446e785d11772 0x169c3ab82490ece 0x306c469876e88a3 0x11441fd8771062e)) (q (w 0x9243b386910172 0x105c2d387a50ba2 0x18ac3b340b98eae 0x1db405c85930c3e) (w 0x6e205cc5a70eae 0x10ea009c01305ae 0x320c3bb41b98a6e 0xa6416b82d90eb6)))) (q (q (q (w 0x1f2c11b80270692 0xf440dc87590172 0x92601c876d0026 0xaf21fdca9b1811) (w 0x339438b846d014a 0x120c38987110dbe 0x61c1b2835b0732 0x247c1fd876f1976)) (q (w 0x1d5c282874d078a 0x14d411b80270692 0x6e43ac80b90f96 0x1db4009803907a2) (w 0xdfc520876687f7 0x10ee1ab88e70ee2 0xbe478582611f05 0xf0421d876f1812))) (q (q (w 0x3340d486cb0a1e 0x14d412483fb0eb6 0x6e43ac80b90f96 0x1db400983d10896) (w 0xdcc3e540b98072 0x66c0d481a5004e 0xb6c6b087768373 0x2e40e2876d0532)) (q (w 0x13140c68d828493 0x8dc07d87cb0a0e 0x2b461843738072 0xdcc0a685650ada) (w 0xefc0138c790076 0x175c19583490f4a 0x1cb4075862d0a0e 0x2e401c876d0d8e))))) (q (q (q (q (w 0x105c3b7852b0966 0x15fc5c48cc4829b 0x9c3b582370f96 0x1a8431387130e2a) (w 0x113c6af87970692 0x1a4458b806b0c5a 0x714124814d0ece 0xe4282874d078a)) (q (w 0x12cc0dc82e10172 0x5363ab876f0a56 0x2dfc593864919f1 0x1e5c07587a50a0e) (w 0x1d6402187571a3e 0x2e401c876d029a 0x1dbc29584b305c2 0xcf43168756829b))) (q (q (w 0x1dbc295814d0eb6 0x1ef43e5414d8172 0xb9429a803500ae 0x216c4de82f70d1a) (w 0x6e60e28a9f0c5a 0x2e43ad833d0eae 0x18b405c4249829a 0x9c1a485350eae)) (q (w 0x1dc21b9c039046e 0x1f2c3ab879705ea 0x116a17ac0b906e6 0x36d20ddc1bb1d3a) (w 0xc7c2058767095a 0x153c2b285fd0376 0x1db429b8f5912ba 0x81201cc0fb0072)))) (q (q (q (w 0x17ec1df8a690522 0x1d9c74f86c716be 0x115c22583d10eda 0x189c2bf83ca8377) (w 0x19146964205954a 0x110c1028b5d0d42 0xe72102c98919ae 0x1b1c323824318f6)) (q (w 0x1d6410287670376 0x66c17a87a50072 0xcac1a48347004e 0xdcc3e581b91abe) (w 0x1db4282874d078a 0x714124814d0a12 0x9e00680b90eae 0xe66fb85990ecd))) (q (q (w 0x191c5b183d10be1 0x3c3205cc7670eda 0x53610e821907fe 0x2e63b685930171) (w 0x15a0dcc3130781 0x6ee1778afb0d1a 0x16dc2428d2b07f1 0x24c4a08026840b)) (q (w 0xc4c2e14243862e 0x3ebc16c81ac8493 0x34dc11985190272 0x9241f183170a6e) (w 0xc5c04e823085eb 0xc2c0ea837886e7 0x355a1cec3130462 0xb0c12943c5862e)))))) (q (w 0x14dc40a42cd859a 0x12421e43d1802a 0xc4c51d43fb813a 0x11b4389440b83fa) (w 0x36402f80d48877 0xaec3108dbc80bf 0x1b7c3a987170abe 0xd58e2a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8560081975006121230376),(2,1182075622925584638699248678375628351238979588),(3,67),(4,2150187977402165231815292388286483),(5,2474706541639984282934696663859250),(6,52),(7,84566322315220473482344904067346069020934389115461669),(8,1491011),(9,16174571560),(11,594278926820349149864434663557),(13,119860593524869),(16,119860593524871),(18,119860593524883),(19,9798992004),(24,334275850904669487002749829159),(28,68010305569533958764396599),(29,140200686117036),(30,262464748901864310168371920935),(31,72543518999070644892762258),(33,15101255881),(34,17047003262),(36,132506789158952),(37,126457260597391),(38,270246217769164845),(43,391858250309730311),(44,34088551882759),(45,2150187986168168849249794175631432),(47,7674638256168252833927),(49,855785096552194183),(50,572015433302425665),(51,122607224676495),(52,8523620411),(53,247725470450524196),(54,32040039488516880866050069),(57,9408924972110694588512),(60,35738289020960),(65,31133049948873632766033936),(66,131948912115776),(68,9195020328),(70,110510113611816),(72,79723788017704),(73,9195003944),(75,110510113595432),(76,9731907624),(78,13490004008),(79,7379346223155702169641),(80,15053115179580162408514),(81,69825900978223),(82,454905898461274129),(90,515044717463179285298995593348),(91,88859848194340627136561192),(92,8523053361275547402280),(93,67626139557933),(94,62127776047145),(95,1148550411231813822),(96,463909248687333417),(99,69823350874141),(101,67076719624269),(102,12953526312),(103,77380661380305078804144288),(104,131956026753228),(106,10323037383828906981529018060424702212134383353872),(112,38387564128778438303883273),(113,1148548761762930849),(114,508963389318750249),(123,2576138398512259912545276376047660),(124,64684652621345413556518967),(127,981903479848280197),(130,1148535560240545856),(133,990910679304741012),(135,262473816915472123455556984870),(145,1153061708313092311),(146,131954348261448),(149,17614339903451804111510816558892253223),(157,16948995738812707946740435164724346884),(158,4501284810151336230941),(159,35737685065757),(160,436896997912944672),(164,77380144830927622167339181),(166,2271892349425053977842513034215432),(168,79328026404319143784295241426151738209552200276025348),(169,69821203193877),(171,418865005472260125),(172,418870503634346005),(173,47832715681845),(175,572024226576769071),(176,8892267498363100954760),(177,5213057168912366278167256118657157),(180,7969961819877565268103),(182,152464114680003253823326610698850307424272),(191,4362469408),(192,972863841242325125),(193,8302021227603383730349),(200,69825901289551),(201,53332622417937),(203,436884902009708561),(208,1148541614736212161),(213,2150175601326982523293919311396896),(215,224307217989731),(216,127008023060627),(217,1085494518890438791),(218,123709689569481),(219,4685932398172464144437),(220,77378373754333265394925608),(221,250090184876452825080101412900),(223,14905541226988338339893),(224,2292174754798166323451751269998620),(227,123708817088660),(231,1013428122181623861),(232,10773348923201055662084),(233,8892344072205176938656),(234,95118829854760),(235,9445818456959042035872),(236,65798935919912940940135833984479313924),(237,534838459464552835211485028361),(238,11544076420),(242,61026586763311),(244,463926292795170823),(247,262460819745340580137078677510),(248,14905455658594747138092),(249,88859811120687052333850660),(250,100617059360808),(251,508960090381541455),(252,127005338427432),(253,100616522227752),(254,127005875298344),(255,127004801294376),(258,29319956421396216265801760),(259,77077581330131986209357958),(260,1035923583015108649),(261,1035927981531652230),(262,105565532897321),(266,1144014368158744630),(271,1459221260285812740),(272,139647976980508),(273,252559717098202302111119622148),(274,963852239645368373),(275,59927746158624),(276,128105521225768),(277,6789194543930004275240),(278,8560118009300832780328),(279,131957033336873),(280,8560118003803140194344),(281,8560118009300832550952),(282,8560118009300698333224),(283,15101100189),(285,8892344075503443116189),(286,1148541614467702977),(287,1769972931565568044),(289,7932924201695576113192),(291,972878685320487048),(292,72846340790326953545629736),(294,98531217785703672605704233),(295,7248552027),(296,62128782958640),(297,102266259734690),(300,8187912261),(301,571986292754423846),(303,490925348289355796),(304,1148541615004549206),(307,13429734139950069620777),(310,77380661380307826039554231),(312,1013416031312281672),(316,972878684649226373),(319,30239925592079),(321,53332152680477),(324,1035927981732978822),(325,9445881516151260446895),(326,62871743399174749788635270),(327,968356941871964223),(329,77077544364574144218267712),(330,1153045213423935648),(340,123705595445384),(341,121504222584861),(343,963849491604750369),(345,1010191112391524742975638306882),(351,4362461201),(352,106114751782952),(353,132503030849576),(354,77378373727311666691154065),(356,106114751766568),(357,97318390079528),(358,1085469776657268776),(362,106114751537192),(363,132504104607784),(364,132503030603816),(366,963876435411075158),(367,8855301951524280041616),(372,122060287959063),(373,4501446951832683716645),(374,64684652621357510466453590),(377,35738288988177),(378,40047699402140689319033861716539645992),(381,131956228079773),(382,596752993362621062023832731781),(383,1144014371379986460),(387,9371846795141497995361),(393,106115288719400),(395,12416639016),(396,9408879927867479810249),(397,64684578829872118576717888),(399,9408744790187213635716),(400,1148541614467686593),(403,8523364146483743998084),(407,9445881510652964102334),(408,1842030526073380910),(411,58337459990946486665592924),(415,292758717542432797),(416,8855477605105967636676),(421,238715522014035976),(422,127008023060615),(423,1153045214363574432),(425,30239925542919),(438,1080973871396167761),(441,8560194574342788775976),(444,869299743725289634),(445,59377654865940),(446,69826236555293),(450,72544072545535533589348484),(451,864796144299327655),(452,105007051874326),(453,123160135065756),(455,66498889973052344076763197),(456,77077507502615598076510342),(462,574462515651468870996282351656),(464,819740898182479925),(465,69822545502228),(466,508962287793905705),(467,277331515718223329419927584784),(468,571986292754423816),(469,65289927228437562821501060),(470,631422264937465707556729274528),(471,103907540246564),(472,38387305910391853193617452),(473,166648580919173126),(474,314470321470447075263718572076),(482,118209782267944),(483,972883634733424790),(484,279806489139381418888288976900),(485,277332120254960645426268094510),(486,1148550411701723343),(487,9408924951217557668015),(488,8560325195776761331845),(491,69825498636350),(493,1008927827197304988),(494,1459221259950268420),(496,59377990410260),(498,1153061707440677054),(499,112163609419908),(503,53329870954516),(508,240188176235980160128348815392),(509,8892303535410215698472),(510,6510272541),(511,6778396717),(512,12027736546106405347334),(517,1148544911525994536),(519,1008906380612730967),(520,15101173893),(521,1035941177416278150),(522,1035945575865442438),(524,4685909879624235933725),(526,33247747683392912806502438),(528,140203907358895),(532,1080949679992873053),(535,127008090284167),(536,38085258954455229361668140),(537,34155733464313029330321437),(538,33853944789819433645621292),(539,262474421747352844339889217577),(541,262472003526792244406432153644),(544,572019280922140745),(546,869289845570240645),(547,15053020595190753755202),(551,972836899918356521),(554,8523472967),(556,277331515718263861816842534956),(559,8043748802220925706402),(560,51132458672198),(566,14942340133497879494722),(567,53332421345312),(569,144296673280162957671179105701973771821096),(570,66800272769640569601327237),(572,9445881505703014006946),(573,7084252347972301692956),(575,534850852282945979700841996374),(576,47834259382294),(577,35737685041184),(579,77077876473537964384174254),(580,123152886505568),(582,4686022487208381456452),(583,69826572509271),(585,7933005284632488460420),(586,77077913371520365246292130),(589,1260136399393055407504016497639028543906414620),(594,1148536666665394383),(596,77380144799407922602320029),(597,65289927228437562821476406),(600,91815059922999),(606,5756032722676344234012),(607,1148541614736023735),(608,53331481591825),(612,508963389251969103),(613,4169450601101000327247),(615,8486403073003550941278),(618,572024230267854903),(620,83016819318822),(622,633902378027517761154663850016),(623,8892375597402568597640),(625,486444289455726633),(626,2287643992259031171093),(629,123708548292741),(632,8301859080971683397660),(637,123154966519841),(639,66498004403236016451911820),(640,69823350931503),(641,596755108982805387624687534216),(646,38387490413867435091746860),(658,1144032511308595272),(671,97311141625911),(672,549493036447866899),(673,72845455256526777952116878),(675,1148549861341847756),(676,2150150837085366486082543937691666),(678,110016751094943378238251052),(681,436899197472735261),(684,508960089374457885),(689,11953999126449965547569),(693,1076416941629423638),(695,32038858757263130502414340),(698,9445881515601102069975),(713,132506789404712),(715,128108608430120),(726,572013781216280623),(729,131957033582633),(732,8117540225481078906921),(733,140202162643145),(734,5172559208745083154613084496306308),(735,6510305312),(736,6174498869),(738,8560257634635324358696),(745,58034601211620937035071528),(746,4501496501875354517541),(748,56629546852399),(751,62129185521700),(758,463909248888594464),(764,72846340961476933524832328),(767,463924641380343855),(768,77380661380287482993811496),(769,9408924951215812616232),(772,9445746397715736567965),(773,3579042182055482933252),(774,508960090515800137),(779,67076987781165),(780,14899929238),(783,631419545997952597125541953637),(786,65799361937179488204363274760380432425),(790,972833048876195881),(791,72846304000439192561197189),(800,13503521126143398363182),(801,13503584177088541343790),(804,132506654990537),(807,9408875425917187055816),(808,2398355985748178935849),(810,262472607989688540922607271977),(811,65287454981880082648703017),(812,65288783485255803221450865),(814,62129185456164),(822,5192893615759762727192692924874888),(823,778599036229872773792236449334848849067827431524943642668),(826,53332421566486),(827,59380137893917),(832,17614360195764928077464281604348329988),(845,1148538315999994006),(852,69825767161901),(855,35737819324436),(858,4685932398172464201781),(876,144296839433669862053082236192911238987808),(877,1787965337157812228),(879,1751958533056086060),(881,1842008532686258180),(882,454892702644117542),(883,56630687752199),(884,270246217769000979),(885,423386198628032519),(886,532541),(890,3350805),(891,53330676473909),(892,21103644531929143198848045331077283846),(893,3219749),(896,2028404386586195586886435954900998),(897,53331616145440),(899,3252519),(900,20273019115432268041168146584536784942),(901,3350823),(902,14352044320389790793794),(903,14499618272979467206722),(904,1783483730447679532),(905,1819512527466643500),(906,1842030525603495980),(908,1080985970856878212),(910,77380661380308926490812592),(911,594278925824170941534547869856),(912,727939572700690847966047551493),(914,3252549),(916,3318085),(918,454893802491289620),(919,147019596829555599771721415410341086969902),(920,3252551),(921,3318087),(922,8301998709600011599932),(923,14942340130748496445506),(924,14610298737421724516418),(925,1824007332880343058),(926,1787978535861379090),(927,292768064330965033),(930,3318097),(931,463926291520200745),(932,56630687965263),(935,549501282114150408),(936,262461726476630302804435681284),(938,17614096554156082120668584334258864148),(939,80273342496868),(944,8523595823),(948,262459913014059858620387049476),(950,131951194325124),(951,963850593599782998),(954,7084252355671836065845),(957,972858890956611644),(960,1148541614467711169),(968,17614238560735380151424584671998345233),(971,463926290647785513),(972,572013781216305193),(974,571992890495377449),(988,1787970838340345860),(992,454892702778236933),(993,2150175606767148711559750597574688),(996,56628540219439),(997,1008886589873487968),(999,17614339910880350967769306588158156806),(1000,53332622925856),(1002,495452590436966473),(1004,495452590638293065),(1006,35737819324448),(1010,262473514794756239832709087236),(1011,118210252177591),(1012,3579060193707361107997),(1013,56631426015279),(1014,1085491218744877213),(1015,9408839381171007447110),(1018,67075779764269),(1022,486444288650321940),(1029,67073766473773),(1032,77380661330763833635692744),(1035,864791743903596608),(1038,11953999126450435334214),(1040,648580475459739677),(1041,70126220946838673564442760),(1042,131948576776265),(1043,77077323008157111104757920),(1046,131949919002691),(1047,47833118335029),(1054,118761014763677),(1068,986374640124461203),(1069,454900949786730537),(1071,1144032512986611838),(1074,436899746758975541),(1075,2150098844208105591414070947512326),(1076,35738289086496),(1078,69521425955105635424600198),(1079,51682885427238),(1081,47833118335026),(1083,1148541615004549255),(1084,572010484829118496),(1085,11879620740),(1098,2150185501824687082370019671310342),(1104,292763115588919313),(1108,486447590205202473),(1117,7248289851),(1119,1148524020133838998),(1121,65289632116567778966773893),(1123,463922444504809545),(1125,8523595838),(1126,8523595831),(1129,1035946125218472070),(1130,1148536666665377990),(1131,463909248217432086),(1132,463922444504735766),(1133,8523620407),(1134,53332622811168),(1135,69826572509246),(1136,66498963579883003948712076),(1137,51682885394454),(1138,34088551882774),(1139,47832917008437),(1140,8523579452),(1141,463918595878494230),(1142,1013428127551529110),(1143,60480052568134),(1145,314470623812604946517932359740),(1147,9408852909568586088641),(1148,14563409992),(1149,1153061708514517182),(1150,119309897105472),(1151,101709120978984),(1156,8117540282115323756676),(1157,119309226016822),(1158,67627347927078),(1160,9445818456959310438560),(1161,30240126828564),(1163,262470492037476332793191841836),(1167,454903698095841285),(1171,8560262140434176327816),(1173,972890232944042131),(1174,20937612818534210775861838628795260994),(1177,963858837386477632),(1178,53332488618063),(1179,88521222914112),(1180,7969660028117345337381),(1183,9445746394413442768977),(1184,968375087236694163),(1185,1144019321397624999),(1193,972895727079465095),(1195,1040445326731427912),(1197,67076719288349),(1198,972890232944042132),(1199,7933005263191206428817),(1201,571992890495352870),(1202,7969822190145429897349),(1203,144296838723723621971026709771024144056324),(1209,32989040255012),(1210,11990861078954968186946),(1213,572010484829143110),(1214,34088551882790),(1215,831924723608170158329017245737),(1216,571992890495377446),(1217,633898145016018457555637633181),(1218,131953610039350),(1219,9445818464106941382829),(1220,69825498636335),(1221,35737685065760),(1224,9445818464106941120684),(1225,131954817998920),(1229,508960089106333704),(1230,508960089106333764),(1231,1013416031379685512),(1232,140203706269759),(1236,7969898772232433369169),(1238,88859848194340626935234600),(1241,30240126844950),(1243,454892702174330888),(1245,62870636653085369849487502),(1246,454914143926263849),(1247,50581561843732),(1250,8523260544995784310824),(1251,67623992074260),(1252,936835043887792261),(1253,35737819324454),(1254,628938828740354846062000013328),(1256,67077793423452),(1257,67077793030189),(1258,1040450275608289415),(1259,9408924968812025708745),(1260,105563585749045),(1263,53331213131793),(1265,69827176357953),(1267,9445818464106941358256),(1269,572013783363952662),(1271,495452589698629654),(1272,633902376256405123706014400657),(1273,572024230469492830),(1275,66497856833787026402869393),(1278,7181353014),(1280,972895730301067411),(1282,869298643609600157),(1283,69824827285557),(1284,60480052568102),(1285,109413756493959),(1286,314470321470415540720478142508),(1287,56630419439654),(1288,1751958533525987372),(1289,972878685790273671),(1290,8523538487),(1291,633883637574137181230851162269),(1292,67627347927110),(1295,8523726942),(1297,77380144799408473029337248),(1298,77379554476576516559077533),(1300,7969898764533436227717),(1301,67077793423420),(1302,12818833502),(1303,972878685320429701),(1304,4685981959761013784605),(1305,120960775692421),(1306,633898145016036472505312231584),(1311,1966243),(1312,8523538494),(1316,633883637574033531911652163604),(1317,1080963973643952151),(1319,117659959222405),(1320,55617339782623201728381015),(1321,140200686051478),(1323,1080969473349263401),(1324,101167352037439),(1325,508966136420106257),(1327,463926292795432998),(1328,72846304040972138493558920),(1329,8855337954475728314409),(1330,1080943082117406761),(1331,12685009052),(1332,9408708775686329204896),(1333,8523538497),(1334,8523726910),(1335,32989040254996),(1336,77380661164109754017267869),(1337,6510329885),(1338,9408668240540165488790),(1339,69823350931488),(1340,292763116058705949),(1347,14647138180724011745284),(1349,139650191073343),(1351,574469467639091002962252726404),(1353,139652338819167),(1354,900819985864597567),(1357,4362526749),(1359,454896551270432809),(1361,508962287257034793),(1363,508960089106317320),(1365,869289845570257029),(1366,7121271971551084273725),(1367,123314603042287727034376258),(1368,62128917282833),(1370,508942496047636512),(1372,140202162528439),(1373,7121262956098378498064),(1374,22542538678277),(1375,47832917008403),(1378,463924642386993193),(1381,20272877106370138091793196425368715270),(1383,391843407506776071),(1385,8523595835),(1386,7584178256),(1390,876604),(1391,69826572492860),(1392,26391030702085),(1393,13423386765),(1394,876636),(1397,6174498845),(1398,69827176046639),(1400,277330607695589446404865884176),(1401,486444287844851717),(1406,122060220735638),(1407,68010268680581851062206621),(1408,2150170653798176453410861072367660),(1411,6174416941),(1412,6174548027),(1413,68009198580256246999523472),(1414,56631425687559),(1415,56631627227183),(1419,69822679785517),(1420,105007051849766),(1421,77077913376038258994585776),(1422,59380540940356),(1423,55531578957860),(1424,2150098843603716459575852614696964),(1425,69825297129531),(1426,7969961819877565268116),(1428,53332488618047),(1429,113810326331526),(1430,702640713217318928),(1431,69823350923296),(1434,1144031959606591520),(1436,4362559520),(1440,9408879932265995960510),(1441,127008023060630),(1442,8523620414),(1443,9408924972660920205478),(1445,486444289657151541),(1446,64987179260195144132116628),(1447,972895723387936791),(1448,7121262964898364047376),(1450,8264605268565895487526),(1451,9482711927510247915548),(1454,33854018585804027250196524),(1456,110513267851397),(1458,77076031272140709898616880),(1459,14905446628855839596585),(1462,972895730301067399),(1463,972895730502393991),(1465,21103644601263457654040081686669410348),(1466,9408924967160811716770),(1468,56631627382820),(1470,85771571437601),(1471,127008492937417),(1472,113261375807631),(1474,968384433152589959),(1477,490945692006064160),(1480,62129185620016),(1481,62129655373895),(1483,53332622442525),(1484,549501282114150470),(1488,69822679785494),(1491,9445881515601102094542),(1496,66498484090639526938181777),(1500,55531914502217),(1501,1035942826683719814),(1502,130305551278212),(1503,436889300727111688),(1504,463906499438460975),(1505,463924641380319239),(1507,7969898764534979756167),(1512,1148538315999994054),(1513,1148550411634417862),(1514,6174695484),(1515,67077457584181),(1519,1040455223477985487),(1522,972878685320315013),(1524,69824156344390),(1525,69826572509278),(1526,104465954168871),(1528,1035950524204638342),(1529,35737819324445),(1530,14832099388),(1531,62129185521724),(1532,118209849221256),(1533,69521204589664901857984660),(1534,67074571878445),(1535,508962287794004021),(1536,122060287959223),(1537,8523620381),(1538,508960090515644448),(1539,7969822190145429971077),(1540,65289927088805083517845558),(1541,8855513643798457016494),(1542,508966138030718993),(1544,8486475169636828758150),(1545,508963389319012425),(1546,972878685320413319),(1549,55617339782617703767531593),(1550,62128917241873),(1551,53332153073729),(1554,62129320009796),(1556,53332421566496),(1558,100615448461398),(1561,9445746397715736690881),(1562,571992890495377430),(1564,508962287592579113),(1570,69825498357789),(1572,990910678767476869),(1574,269902968640626434001976442908),(1577,436900846203306001),(1579,1153061708514517214),(1580,67076383744045),(1581,75321446023236),(1582,53332622778385),(1584,35737685082148),(1586,72845344589573134576918664),(1587,1008928926910300366),(1588,53332488675360),(1589,972895729294057607),(1592,118761685901462),(1594,262471398731841019023376564228),(1596,1148544913069760719),(1602,122060287959175),(1603,53330676473904),(1604,139653010940109),(1605,118761685573767),(1606,572010484829003831),(1607,67625804152854),(1608,292763116192899092),(1610,30240126771220),(1613,571992890830938160),(1614,122602056712224),(1615,77380144655278989489971345),(1616,128108541313065),(1618,50581092057133),(1619,508942496047562769),(1620,12886450351),(1621,391858251249369095),(1624,62127776063527),(1627,2150187981331801415933833607741446),(1628,35738289086493),(1629,4362584093),(1630,8486511133004046704681),(1631,262472305979671133941301526556),(1632,62129185718308),(1633,127008023060663),(1637,1013430327178879126),(1640,1040455223679312073),(1641,633902376145341804362129260566),(1642,9445746381771073061040),(1643,69826371133527),(1645,14899929286),(1647,77077913376038257987813548),(1649,2576128491667288936085707345477676),(1650,1787980734951661572),(1653,152464114477142015958780081212701322723377),(1654,252559716987521837668862312452),(1655,1085491220154228929),(1657,9445818456959444779153),(1658,990910678700294285),(1659,66498889973067737440952468),(1660,1144037465621504206),(1662,53330676531260),(1663,69825498456117),(1664,262463237744553761983627837444),(1667,1148550411634614491),(1668,51682885648391),(1671,69825297096763),(1672,508967237542551600),(1673,1008926177124515936),(1674,140200551833772),(1675,53331481927712),(1676,53332622712861),(1679,454892702778335252),(1683,120960775921797),(1684,572024230469533775),(1685,6376087612),(1686,572004986935435337),(1687,454899300049502253),(1688,69826572492892),(1689,1008924524165496928),(1691,14765596805),(1694,7969862735186661392532),(1697,463904850171043881),(1701,130857454854183),(1702,963883583378350217),(1703,963850594338021462),(1704,454892702644117512),(1705,53332152950839),(1709,972878685320405128),(1710,17614360210620208143006427687684194308),(1711,3959857188),(1713,8523710556),(1714,1783483730917580844),(1715,34156176199688194714189870),(1718,1013416031379587205),(1723,62129789771824),(1724,1148541614534877319),(1725,83021651173426),(1726,2150158273491089243907087965470759),(1727,7969961814929762943112),(1728,51682885427219),(1730,51682885550135),(1731,8523489359),(1732,35738289086481),(1733,35738289086512),(1735,7248511027),(1736,56629546967087),(1737,2150158270771006118245676999958572),(1742,126112335646474244),(1744,8486475169635620995239),(1745,11953940559863398596612),(1746,9445746397715736666272),(1747,1035941177416278183),(1748,90713736257586),(1750,508963389520125993),(1751,8523710524),(1756,463922444504735795),(1757,238715522013962260),(1760,463909248217456662),(1764,53332622925904),(1767,572024229798355023),(1768,572013783632502857),(1772,17614035662355989179312936250324959236),(1773,7248535643),(1774,7248240693),(1776,123615100264526885496700934),(1779,262463237633904823839481896966),(1780,262474118076930293647676858374),(1781,67077793497165),(1783,391853304319385607),(1784,20273019120384028198309662186038214700),(1785,14905541226988472623148),(1787,14966317111),(1788,495452588557656105),(1790,69823350775825),(1791,106113677393948),(1792,680100174420918345),(1795,14905446628856175190060),(1796,35738154827793),(1797,2150168177011292778917105923964932),(1798,8523210791),(1799,2150158270771006118244576951386156),(1800,88515048603696),(1801,140202833797267),(1802,1157565304919687264),(1803,391858251249393671),(1808,508946894765039623),(1811,1008892638194090080),(1813,59379802447925),(1815,16616688747296235092697038377055305734),(1816,2150098845719558045365482201071620),(1818,50581561843748),(1820,62129185398829),(1821,123705863176220),(1826,123705862881296),(1834,10884056434532395089986),(1844,58337681405931764137042065),(1846,59379735519302),(1849,4169401060405856100425),(1852,62129655373872),(1853,574473699433001609407595872390),(1855,7342632904284024488068),(1856,91812912341014),(1863,1182079708142305030480018038910642300788211735),(1867,436889300593090577),(1868,140202833797270),(1869,4169401049959085973521),(1872,999920078253678749),(1875,6789108966739917545608),(1876,29140413947945),(1877,328789163828887559),(1878,14899929271),(1883,15089945617330784911409),(1886,9408668240540165521570),(1889,7637744768020833730696),(1890,8117414157133615865989),(1891,67405252188283597323616392),(1892,62127776047141),(1893,572007736318550042),(1895,114912388489348),(1896,32989308690452),(1897,8523143429417253658646),(1899,423386197420032007),(1901,887264655956156457),(1905,69825095983126),(1906,495452590235639891),(1907,571987392802971689),(1910,123155302629472),(1913,454896551404675113),(1916,2150187976797813011479619313131526),(1917,144296673138186089538664762078392423350311),(1918,35738154770449),(1919,463901001746030614),(1925,139650796011693),(1927,887268506998317097),(1932,8264961052936457691189),(1938,463918595274448951),(1940,436891499951816733),(1941,53332488675393),(1942,1144000075715584033),(1943,864776896872185889),(1945,28412966742125985145077764),(1947,9445602264933259935889),(1948,4685981958111276490793),(1949,17614035657403322253988199937570218005),(1951,508963389520404559),(1952,17046528094),(1955,62569032400989367489888392),(1956,544758906069052577858347663492),(1958,963870386218524806),(1960,11953940563712092479558),(1962,17614299425299583302691257629165535298),(1963,8855446083207178076304),(1964,120959769542813),(1965,508942496181952553),(1966,1004359347591520278),(1969,35737819324452),(1970,4058747614811174461495),(1971,8486321985118030757917),(1972,8781695141207252517064),(1973,571992890830880815),(1982,1572971),(1985,123709958054086),(1990,1148545463832207567),(1992,72543814219048257260617760),(1995,123314344747336098625716290),(1997,968374535534575763),(1999,53330676514871),(2000,4538408008819061309486),(2002,633893309312767021187264168093),(2007,121509860581509),(2009,1013428677239939205),(2010,427877702889340951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2516781 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2c44b83490e69 0x188c52d89cc8577 0x14d43bd800504ae 0x25cc6ec80cd117a) (w 0x3bc076836b06e2 0xd2453788e701d6 0x2854460888b117a 0xb840d480110576)) (q (w 0x1636486cb001a 0x1b2c460877b115d 0xe3c07d85350d92 0x1edc29a856901f6) (w 0x95e00286c90352 0x15a407d838f0e69 0x285444b87a90a6a 0x1b2c0d4800504ae))) (q (q (w 0x15a429a838e800b 0x26146d7425781f6 0x1b2442081a904ae 0x15546b342578d96) (w 0x110e1be88e90577 0xe846d782bb0d4d 0xdbc31c82570f3e 0x163c4658a1f06ee)) (q (w 0x210441f8691001a 0x1b2c00880051066 0x3d469e40058d92 0xaee0498d6c84af) (w 0x356c09b8115004d 0x95e08882568897 0x18e2258063004d 0x10411b8ce50f4d)))) (q (q (q (w 0x1c4403180291ada 0x163c5208ad306ae 0x6a429a8257062a 0x4e402084f088a3) (w 0x6a411b80fb078e 0x1812020c535062a 0x115e115823503fa 0x116e1f88a0f11d5)) (q (w 0x80c1298143004d 0x38439042018402 0x40418740e18002 0x12764e98710890b) (w 0x7f4259c4851da5 0x1f603e80d48a0b 0x3562258089004d 0x143e18b858f0a09))) (q (q (w 0x1c4438380e119c9 0x3d04348876113a6 0x386356858f15a6 0x3394000807f0e41) (w 0x38428745198e0e 0x1a5c24e40e185f2 0x12762c785190c4a 0x20d43cf8535078d)) (q (w 0x5cc7658c050aaa 0x163c771810102f2 0x32c03e874e82f3 0x359c39b86a306fa) (w 0x20ac3888ce502f2 0x29ac4e9871311fe 0x29043b0849d0d22 0x163c5038ad31e82))))) (q (q (q (q (w 0x1ab4003844101c2 0x32c228887e80fb 0x1c6b3873706fa 0x29ac4238a151062) (w 0x1d843898a1f0c72 0x1a444e9858f15a6 0x100428840e1910a 0x1cc407084f71a12)) (q (w 0x287c3b087110c72 0x163c44289d315a6 0x110a03ec07d0d22 0xb1426740e18692) (w 0x11443d7889d0d9a 0x1c51f86ad01c2 0xdbc1bb84411162 0x213c18a869113a6))) (q (q (w 0x163c44188cb06d2 0x1f450a88390cb6 0xcc0e8407d891e 0xcd41718d5f05e2) (w 0x9a070c6fb047e 0x2c94517816901e6 0x5e608c83150336 0x4641848c8b1821)) (q (w 0x9e6049827883a3 0x11064728101145d 0x113a125c24b0185 0xda435a44438c3a) (w 0x127604483aa88a3 0x20d2267c0f5004d 0x144608081191742 0x6e22afc4431145)))) (q (q (q (w 0x3ebc62441b986fe 0x2f442b285bc8aff 0x344a2dec5bb0afe 0x170e3ed85bd0b76) (w 0x1f741ab83111069 0x61449b833d072a 0x1be03780710262 0x17cc0b386531409)) (q (w 0x21cc0ef884b126e 0x20d417087db1366 0x51407481010222 0x10b4037861f082a) (w 0x223444d87db0856 0x3d64006857f0b86 0x3ec4ae8d130aca 0xcf449b816680df))) (q (q (w 0x2fdc45140718656 0x73434043119136 0x2c74314815b12e6 0x1c41888bd3113a) (w 0x3a40808111106a 0x227c43080db028a 0x272c41a41459136 0x33418b81df1096)) (q (w 0xb3402482350006 0x30945bc88a3037a 0x226c3ed889d197a 0x165c0ff85f68857) (w 0x10b65e988a30886 0xa6441a83170469 0x61449b8399105e 0x12427680b102ca)))))) (q (q (q (q (q (w 0x228c0de807107f6 0x30945bc8245028e 0x10b444e8cbd0856 0x5143e5808b1136) (w 0x15947ac83d300de 0x170c446800d1a26 0x1be2bf80fb12ba 0x212c49b80cd0271)) (q (w 0x45408880268117 0x4d40c287dd106a 0xc5c78c40b18272 0x2c604e808b0162) (w 0xbf402484051cf5 0x541f1877b1146 0x274045833d0162 0x114c446889b01f6))) (q (q (w 0x51619e862c8163 0x51442580730abd 0x20d418a8a34828f 0x1f6c31687970656) (w 0x110c45181451096 0x91618a898282cb 0x22742218e1502c9 0x5144258937028e)) (q (w 0x25742e1889b0162 0x3a2058c06f01f6 0x370441a41438286 0x2d04750838682cb) (w 0x1a6c2ce80730232 0x20d217ec64f0aca 0xfa4080889d11ae 0x23546388c791802)))) (q (q (q (w 0x77c17e8d130b3e 0x13ec434800c85fb 0xd5c06080930116 0x227441a89c90d86) (w 0xfa424b84a31a66 0x31c43268c791802 0x223407d859f11aa 0x226c0a285928117)) (q (w 0x191c006884b0be6 0x22c689864f00e6 0x2fea045c88d05fa 0x340a28147126e) (w 0x113422480ff1a66 0x19ea060c0fb1136 0x2e42c98143059a 0x2e63568647085e))) (q (q (w 0x61449b87dd1069 0x2e46d38bfb078a 0x2ef476785230182 0x3fc00685071a66) (w 0x22c224844d0ada 0x22e44680fb0fb6 0x30041f4810102c9 0x344c2cf88d518e2)) (q (w 0x2e6446889d0c9e 0x117c689859f0a3d 0x1b0a060c69b0fb6 0x2b14318868b1632) (w 0x320a1c1e71bf2 0x1dec51580eb138e 0x5960888e7e828f 0xbf608a81fb117d))))) (q (q (q (q (w 0x228c44d81bd0cb9 0xfee07a877a870f 0x10ae53780eb0ef5 0x10fc21c8c0b0d85) (w 0x319c05984f50482 0x13c0d2838b08fa 0x9c09c8d3707c6 0x20d41bf82fd1dda)) (q (w 0x228c1c383fb0856 0x1eac1a4809d019a 0x302059c89b001a 0xe041058149022e) (w 0x1b1c039837f0076 0x249c204820a8183 0x2dd42ce8d130fce 0x3041dd826b14ce))) (q (q (w 0x12438e8233046a 0xb5c03987db013a 0x226a060c0cd0d8e 0x46441a81498856) (w 0x228c1a48eed026a 0xe1e1ed84388417 0xc5400a8c6b0755 0x141c51983e68757)) (q (w 0x12721f3cc8919f2 0x7721fdc015019a 0x8cc11882c9073a 0x7721cec59703fa) (w 0x10b611982310592 0x3bb409a444d87a2 0x924229ca8f03f6 0x1276451804907a2)))) (q (q (q (w 0x38c2276cc910f55 0x2f94225451f8206 0x18603089528b87 0x822121c1fd0485) (w 0x46c4a0830d0522 0x4dc0448e268237 0xa2411842098266 0x3ec2764289846a)) (q (w 0x163c05b429181d6 0x37445f484470e16 0x64444f886107e2 0x114a186c40f05f2) (w 0x1272229c23307a2 0x23e404e858f17d6 0x334207830d10fe 0x212c28485e10fb6))) (q (q (w 0x95c013430d94d6 0x35746ff8029178e 0x1aa42a08d5f0692 0x17440f481c50c5a) (w 0x227c43f88f91136 0xc54006830d0d22 0x33920f4ca6b1096 0x2fa46e887390b1e)) (q (w 0x21840c881e907e2 0x25fc48b449d913e 0x864212821d03c6 0x1d040e1807f1abe) (w 0x1274430889f0e1a 0x7a41f88dd117d2 0x7a6006830d0322 0x87641a87971135))))))) (q (q (q (q (q (q (w 0x7a6006830d03d2 0xc360f4850f1139 0x4e431683491bfd 0x1c4403a851911f2) (w 0x80c12d82191dda 0x357c17c889f03be 0x163c3b0800d038a 0xc3434889e31096)) (q (w 0x163c25981e9113a 0x80e44d81e9113a 0x80c18a84511095 0x103c0f48861001a) (w 0x80e04c812e83d3 0x2afc5e084731c5d 0xb8432880590726 0x164c119430d86be))) (q (q (w 0x282444d440f83fa 0x103c24ec89d08e7 0xa8445187890132 0xa6413d82750546) (w 0xd941c9427b862e 0x9ee19e827b0543 0x20d413d829b0541 0x212c006833d061a)) (q (w 0x199a13dc89f10c2 0x229403988a30912 0xa1413b827b03d2 0x9f6142827d093a) (w 0x3429b80b10165 0x35dc14086e48167 0x2a42224285853e 0x228c142889a8153)))) (q (q (q (w 0x7a4452800d00e6 0x385435e42a184f6 0x111631886370547 0x25f441a837f08e6) (w 0x2294150889d03c6 0x9f413d800d03d2 0x11145f684728543 0x9ec0f488a5019a)) (q (w 0x25f2222c89d0542 0x127644e800d03d6 0x127441a837f0889 0x9f413d81e9114a) (w 0x1241e88a8e888b 0x27429b80b3026a 0xbf477680cd0fb6 0x102c4738834893b))) (q (q (w 0x3413e82a1088a 0x9ee0f488a504f6 0x9f601b80351225 0x21fc515858d0e5d) (w 0x1a1434484f70a2e 0x37a470b805d0166 0x56c44d861d1c72 0x227c430810d1366)) (q (w 0x1cc45185e104f6 0x340f488a50a12 0x29bc19a85488543 0x177c44d44459226) (w 0x12ce44f8769006a 0x12cc276c1c51135 0x357c24d8cb68967 0x13e428a848b09da))))) (q (q (q (q (w 0x218425980ed1b02 0x3aa4567827b113e 0x944007448b85c2 0x83c19a8d8109f2) (w 0x122c4898a6f088a 0xa84754810d1366 0x9ec44f886105c2 0x1cc45185e1001a)) (q (w 0xbaa007c1e9114a 0x199c0f981af1f42 0x37fc53482991aee 0x1c1c006832b0692) (w 0x7ce19a8ed0835f 0x2e4a128c4311bd5 0x228c2c685170912 0xa860f488a500e6))) (q (q (w 0xbae47c84431135 0x18846af8de1088d 0x94438444899ace 0x3aa41f984891bba) (w 0x145c34284f909ee 0x1992128c51311c6 0xd2a05ec0bd0862 0x12ec20d89171afa)) (q (w 0xd2e6ee8ddb017a 0x1c4421881af1a55 0x227c4308d670e2a 0x6be3118835114a) (w 0xcd41718d2b0015 0x3e8430e8621035e 0x227c430850b0696 0xbac00785e104f6)))) (q (q (q (w 0x7a445280731146 0x1c941ee400b801a 0x122439c80011bde 0x1c220d7c61d0c42) (w 0x13dc0d786a308c2 0x2c28a8c8f09f2 0x218415082eb04a2 0x1784006827b113e)) (q (w 0x7a445280731146 0x2c0808a528017 0x229400788350816 0x294c452400b83d2) (w 0x34080821d03d2 0xbaa007c00b113a 0x2c44e800d08b6 0x11cc31882a3001e))) (q (q (w 0x20d40f488a506fe 0x2c44e800f1dfe 0xc541bf8bed001a 0x22940078eff106a) (w 0x2c44e800d03d2 0x6be7ae86c2801f 0x21fc10ec3f10ad6 0xdfc45f849d0202)) (q (w 0x22740f488a50a12 0x1132128c00f0016 0x33404e80b30092 0x202c5cc8e0e8543) (w 0x15c424886c11c2a 0x145c64784f70c62 0xc041ab88eb1eca 0x7a4452889f10c2)))))) (q (q (q (q (q (w 0xfc400682e104f6 0x21fc086800b113a 0x142412888350542 0x3c00581e9114a) (w 0xd246d4425183be 0x20d43d5823505c2 0x127405882d70092 0x21fc04e88f90166)) (q (w 0x340f488a50a12 0x3e00780cd0016 0x2274007825116a9 0x444529400b8016) (w 0x7f45aa889c801f 0xc3a058c317061e 0x77c05840b383fa 0x2c618b8101090a))) (q (q (w 0x77c0fe845b1139 0x8fc2308b0884a3 0x34543b182550e1e 0x13dc24881af0c86) (w 0x27bc47588d90c62 0x24c0b241af87e2 0x164c20780b3168e 0x2c412881af113a)) (q (w 0x9ec44f87db10c2 0x229432d800b1096 0x114a058c31703d2 0x23e404e8049081e) (w 0x14243ed80b110fe 0x24e410f40b1862e 0x1b8c21284230e56 0x81c44e86e707e2)))) (q (q (q (w 0x4b443f802701b6 0x1d4044809d0126 0x7a445288610006 0x6f41708291067a) (w 0x347b186af0066 0x212c28480b1106a 0x34bc0a8412d8016 0x21fc44d889d021e)) (q (w 0xcc09680490b26 0xcf41708f630d5e 0x2c441a889f001a 0x2272096c00b1096) (w 0x1242c9887f1e4a 0x2c42580b1106a 0x6f47b1800c82cb 0x212c0968165045a))) (q (q (w 0x4b605888350016 0x4b400584b11095 0x5fa058c0b1106a 0xa64005884b09f6) (w 0x3ed2058c0b105b2 0x4b647588c702fa 0xb941ec86291a01 0x138c47c80571abe)) (q (w 0x5140e28a9f10b6 0xcf413d889f10c2 0x2c444d800b1096 0x1a3454f889a82cb) (w 0x212c19e80b102ca 0x37a2058c00d0016 0x22540878e3902a2 0x23e4655800d1872))))) (q (q (q (q (w 0x51c3438685006e 0x2184515865d0622 0x187445d827b113e 0x212c05888a31136) (w 0x2c42586ed0016 0x22740fe8484806f 0x1a4c48b8f3f0902 0x38e418b84650d0a)) (q (w 0x30e45ff8e2b17ae 0x9ec44f8861001a 0x228c44d861d1176 0x20d4005884b0162) (w 0x7ec187400b806e 0xd9c31f8a6c806f 0x287c3f58b008163 0x174450686b311de))) (q (q (w 0x72c2ed41518d22 0x1dc57841658c52 0x3b459086e50432 0x1ac1a283331bce) (w 0x1f0477981c51a3e 0x334115407785c2 0x3bfc04981df05ae 0xb840808d330606)) (q (w 0xfec608417d801a 0x281477980c18182 0x1f6c29584211136 0x5f4006832b00e6) (w 0x227417082ef037a 0x5f6006832b00e6 0x5f60be8ab91069 0x15bc0e18abd1225)))) (q (q (q (w 0x79c6a18ea902ff 0x6be081810905c2 0x22743ed889f0c02 0x6bc06041e980e6) (w 0x227c08081e90a56 0xeea060c073113a 0x3bfc1ab82d7019a 0x1cc44e80c111ca)) (q (w 0x9b441a40c1801a 0x1ce039817d0182 0x2dd416b81d50005 0x92204bc0970092) (w 0x236046804903f6 0x19fa060c26b03b9 0xc2a0bec64d094a 0x299c1e741e983ea))) (q (q (w 0x77c26c827883f7 0x14ac5fc822b004e 0x16646bc886c840f 0x13cc05484788433) (w 0x14bc3c083210e32 0x87e2cc8a3f047a 0x6a415d800f00c5 0x8f6189837f0a6a)) (q (w 0x209c031841101a1 0x14d418a81a9001e 0xf0a031c4bf06fe 0x34211fc0cd0352) (w 0x3352128c32f07ca 0x840134255819a 0x33c00dc01b004a 0x75c19283550306)))))))) (q (q (q (q (q (q (q (w 0x4c538823f04aa 0xb5c29a80cd0352 0x75c0d0801a8027 0x172a010c5350352) (w 0x6a012c5610b2a 0xb5c58d89e709ae 0x60e3238d070b26 0x6a0d0c5351865)) (q (w 0x158400d426d83ae 0x6840eb85c909ae 0x3520d0c5350352 0x6a412b83150576) (w 0xd3c13640d58a6a 0x6a136c5271446 0x6a45118a250952 0x8b44a1825484f7))) (q (q (w 0xb5c066823f01aa 0x15840da422d8b26 0x166c01042918b92 0x14cc14885cc8543) (w 0x166c2ca801a8523 0x9a148c2950522 0x8d2044c0890126 0x2212134c26904de)) (q (w 0x2c446426f904a 0xa8e75b8446852b 0x24d2175c0990469 0xc5c6bf4303895e) (w 0x2f5c6098d668623 0xd6c342868909ee 0xc861f88d91025a 0x362c5eb865f0fa9)))) (q (q (q (w 0x4b419086850d12 0x161c2c6892c8643 0xd160c485b6865f 0xfd408481ed11ad) (w 0xb4015891283db 0x2592015c27d154e 0xec7d2402d8336 0x1b2453882c90582)) (q (w 0x2e1418f434b819a 0xc7e2988a291ab6 0xd9e0f9843507c1 0x27418b8a290895) (w 0xaf21ddc539033a 0x44c01343c38e2e 0xf860ca8552879f 0x33404e819b063d))) (q (q (w 0xf9616a8e68863f 0x68c1e082c11f49 0xccc37486da8347 0x19da1e0c9170e72) (w 0x19b428143f58c3a 0x27406685390352 0x1e43e7441b8092 0x321c7cf827500b2)) (q (w 0x1e64e5818f06c2 0x2f4418c892701a1 0x101c2cb809d0a62 0x224166840e84eb) (w 0xc3c18581110706 0x315a166c1fd062e 0x17ca18cc6c50b32 0xe0e2c9864703fa))))) (q (q (q (q (w 0x1b1c0918f8d0035 0x9d410f41238c8e 0x8ca0c1c6c90306 0x87e2c982c303f2) (w 0x191c2c989e70245 0xa8a091c2d70d8e 0xd6c29e85810aae 0x33f460285b70732)) (q (w 0x33b213ac18f0986 0x21bc1b886eb1b02 0x3882161c8e70afa 0xba477f43f387e6) (w 0x10860cc8bb085d3 0x79414f83710839 0x194220ec2e103c2 0xd840f088e50a3e))) (q (q (w 0x112e17083531396 0x8343cf8c070ef9 0x2ca40ba8304889b 0x359c6c743058b5e) (w 0x5d4658830105ce 0xc1459485770b02 0xa6438f42e78b5e 0x114e68b81aa860b)) (q (w 0x1ae170806b1bcd 0x5fa0d7c1af1dfd 0x350c77f81e70206 0x1c220bfc2e106a6) (w 0x79e142861d1726 0x35f422dc5731b91 0x2e4a232c4c31962 0x25cc20088650d42)))) (q (q (q (w 0x15240e08731155e 0x360428987110e2a 0xff433a8eff1b0a 0x4342be841d02b6) (w 0x7061708ea9159e 0xb845678d9d0889 0x107657084448803 0xeba239c37f1e6d)) (q (w 0xd5c4d983bf041e 0xebe14c88e7021a 0x161c2188d670ccd 0x1b1c0cd824488f3) (w 0x1ca240c84f0f5e 0x121642580738d8e 0x1afa245c2e11d51 0x6aa24dc5990d8a))) (q (q (w 0x7140dd449d86b6 0x336c64283908377 0x2fcc3da43918a56 0xe260808388894b) (w 0x14ac60285711021 0x20d44158831031e 0x1482254c6d3107e 0x23921c4c6bf0712)) (q (w 0x7b43578f630766 0x2274258c3611972 0x13947b144b38dee 0x2a543578a9b0977) (w 0x44c47044b38966 0x12fe07d80af0262 0x1dfc3d0809905f6 0x211c62e81850312)))))) (q (q (q (q (q (w 0x167c2598f911096 0x193c1c485710a8e 0x3425486d30a56 0x12ce19e81468953) (w 0x20fc41584d7906e 0x13962dd8ba689b3 0x52c0d6824b01a5 0x2fe40748b4d0452)) (q (w 0x10fc24984090a36 0x11f41ed804f0872 0x25cc07581bd0a0e 0xf7c006809d14de) (w 0x20f44ec852b107a 0x34400684d909ca 0x12a42dd86d30aea 0x1aba027ca3f0a56))) (q (q (w 0xc5c0e840d38976 0x39fc5b640e98a56 0x14ac18b801d002a 0x760278a3f11a6) (w 0x2d842918bf90925 0x14a418b8119013a 0x28fc027801d0297 0x9dc68b849c803b)) (q (w 0x262c2418395152a 0x13e0c7833d0022 0x156c10241ad9efa 0x320e8c3431a32) (w 0xd5c1c84205835a 0x8a6290810111ca 0x92e415852b001a 0x22c1a1ca9b0f55)))) (q (q (q (w 0x81441a852b0117 0x81600e85090496 0x8c00c801f004d 0x20fc0a388368033) (w 0x2684472401f8a4e 0x40419e801f0047 0x3ab47c184a11d32 0x234c011882a803f)) (q (w 0x3a640808d79003e 0x3e0c29382190942 0x8e00e800d003f 0x14ac66d83fb0825) (w 0x4e2125c0230433 0x2cac089808901c6 0x336c1fd85210942 0x641c688ff0a56))) (q (q (w 0x38c295822881c7 0x121a011c0230496 0x38e16482c10076 0x8aa011c0230019) (w 0x19dc3cf41dd83ba 0x6418f8229930a 0xc7e00c831e8497 0x69455883490ee5)) (q (w 0x6f401f854f12e6 0x27410380fd1a6e 0x105c09285290eda 0x92c0668113063e) (w 0x16ec0718043003a 0x10c00e8529190a 0x52201fc02315fa 0x20d4071c7ab0692))))) (q (q (q (q (w 0x14a418f803f0497 0x105c021801d024a 0x8e0068ead0046 0x20ac01fc33d04e9) (w 0x2d0213ac01113fa 0x9d418fc8e506ae 0x215403c883e84eb 0x9d62f082751172)) (q (w 0x20c44238a9511c9 0xcf4215427584ea 0x228c42588351136 0x14ac290810104ea) (w 0x9d60118b7f0a12 0x1afa0e8c19503a1 0x23941038357076e 0x8a42db854f1a4e))) (q (q (w 0x4042178b7f06da 0x6940c2802d0a42 0x3f406680930272 0x81e29580230e32) (w 0xb4103820b0f55 0x10bc06687190126 0x81e13a80230a56 0x20ac4c28b4b106d)) (q (w 0xa4c27f84a48417 0x12b427986690596 0x8c414c81270b8e 0x1b0c31885ef0006) (w 0x23944d9835703be 0x141c1e980470416 0x3f47d980d10ac2 0x384c38c80890822)))) (q (q (q (w 0x3e0c2d38b7f0306 0x404011852717be 0x1afa011c2071d32 0x120c22940478d92) (w 0x34756802281a3 0x124c495845e8047 0x16ec294857f0b7a 0x1bdc3cf41278032)) (q (w 0x1fbc7b341838f42 0x63c1ca83570d4e 0x1a02103c55b0692 0x3bc0768ca515d6) (w 0x214442782e114de 0xd242ad82071056 0x212a0c1c0110306 0x60e0c188350686))) (q (q (w 0x147408083e9024e 0x816102852915fa 0x81e00c86030045 0x2640d280a90169) (w 0x1df40258bbb0892 0x14ac66d83fb0432 0x2dd4418879f13be 0x2d600c8023040e)) (q (w 0x1b1c05a852b0711 0x44c24940b58046 0x2bf428e8da1012e 0x1cc12080b50a52) (w 0x64011820516ea 0xd6c1b280d0812f 0xcf405ac18f19fa 0x444fe88311056))))))) (q (q (q (q (q (q (w 0x4046a589b281a3 0x344102c52b0a42 0x48c2c986470a12 0x20d2103cb7f0046) (w 0x164c3238207040a 0x25e0068023012e 0xe641ca82770939 0x3772103c33d0906)) (q (w 0x6e2105c23908b2 0x3ab404b41b98d8e 0xc643628810812f 0x8c04b85270086) (w 0x34436983888047 0x1df204bc52b0a12 0x2aac41f88311d36 0xe441ab803b11ca))) (q (q (w 0x9c08083e9012e 0x14ac64285210226 0x2e466d804b0046 0x8c28484130892) (w 0x12e2958c8519b6 0x110c4c28143114d 0xec36186310cca 0x12b423884f50152)) (q (w 0x16cc0c1843f024a 0x49c69b83e3012a 0x9c02584170b76 0x32141f481010226) (w 0x8c2958cdb0a42 0x25e18f80d08097 0x20fc05cc443106d 0x84e109899a8287)))) (q (q (q (w 0x86622188811a22 0x1ed40c282fb19ed 0x3bcc03b84530656 0x86444488ad06d6) (w 0x122c13781e10c62 0x50c47289b3040a 0x442848097071a 0x40466d83e918f2)) (q (w 0x1c6407e822f0a42 0x12c5bf80230a56 0x25e2af889a8097 0x3ab4011852b0096) (w 0x2d04027884e8097 0x3df417488e506ae 0x404011850901a2 0x5f2027c52b0a42))) (q (q (w 0xb4462b84131942 0x321402786c716ea 0x12c011852b19b6 0x23bc41b404f8032) (w 0x18c41ab88e51072 0x60c36386bb0d7e 0x147408083e9024e 0x13c2948b7f15fa)) (q (w 0x5143d0404f8096 0x3ab402741278f5a 0x5f61b0873e809f 0x212c0be8ead1069) (w 0x12c027802300e6 0x1bd4395404b801a 0xe5c1b28330809f 0x111c39b8b670732))))) (q (q (q (q (w 0x345c2df8b390e06 0x1b14304882a8307 0x18b441f83a1067a 0x81629388370886) (w 0x69c71d8a571315 0x15845198139030a 0x126c00f8bdf0036 0x384c013841101fa)) (q (w 0x149c6bc80430046 0xa4590401f8096 0x9c64a80ed06d6 0x8347be8e13003e) (w 0x122c00885271af2 0x81447283571366 0x8c0258e990202 0x8144728357008e))) (q (q (w 0x8c0258e990202 0x220200fcead001a 0x3ec2104023828a 0x12e07e8026808f) (w 0xc2207ecbf90272 0xc5c08c80e903fa 0x346068883481d3 0x34e0e8836101a5)) (q (w 0xcf406981491145 0x142420b80d10022 0x52600f85990a56 0x1dfc3d08099097d) (w 0x6140c681890a9e 0x21542618c0505ce 0x15c429581491096 0x442cf859d0036)))) (q (q (q (w 0x7c2cc841701a2 0x4406941498a12 0x166420b80d10116 0x462958509003e) (w 0x1e82045c19918c9 0xb6404c808b14e6 0x444258c5d0efe 0x167c00d81490ae2)) (q (w 0x4600f85990b3a 0x7c2cc8c9d1069 0x26407f84aa8117 0x6340c4877d0f3e) (w 0x23fc261852b0116 0x167c2cc8835107e 0x441c6801f0b3a 0xf1c07f83ce8117))) (q (q (w 0x26407e40d18a56 0x34e295818516fa 0x34c2d88c050851 0x228a07ec01f0ae2) (w 0x33406880fd01c6 0x16742cc852b07f6 0x44045801f0b3e 0x38e00c86028117)) (q (w 0x30440fd806701ad 0xfec0668099034a 0x16c42568b2d0a56 0x48c16b85710b6a) (w 0xfec06680d280cf 0x105c62e80670a56 0x22c00f857101c6 0x166403940678022)))))) (q (q (q (q (q (w 0x440458067003e 0x9e44a083848023 0x14ac18b811903fa 0x7600f8599003a) (w 0x105c00e837f01d1 0x47401b401d8022 0x234a033c011062e 0x105c0338019059a)) (q (w 0x1e82008c01d0022 0x3200ec207172e 0x60c42a40118022 0x105c1378007180a) (w 0x2154221884c80cf 0x15c42958067031e 0x19e0068011003e 0x141c1958edb1159))) (q (q (w 0x1ed429580fb008e 0x16c45cb836d0a9e 0x6c2b88c050b6a 0x105c00f859f0b3a) (w 0x2a9c456408b8022 0x25cc2dc82e103b6 0x141c195814307a6 0x5e417d80fb19ee)) (q (w 0x19c20b801f0b3e 0x14ac04581850022 0x35e22187ac80cf 0x62429580670f6a) (w 0x19e00680110116 0xcac045c62d1099 0x60c00e877f008e 0x153c2da84c508ba)))) (q (q (q (w 0x447be85710b62 0x7c2cf859d0036 0x281200ec0070a56 0x141c67b84770516) (w 0x6436380fb0336 0x7841b8897c808f 0x99c3cf848b0f86 0x1c3416d875d08e6)) (q (w 0x14ac02387b10ee6 0x167c2ce801b08ba 0x12b45cb865b082e 0x153c2da84af098a) (w 0x15c400885b10aa2 0x7403386c7003e 0x2e042a1401d800e 0x3ec27f88e10482))) (q (q (w 0x1e8427380af0ada 0x31740c4818f0efe 0x2be2b881850036 0x15b407d810b008d) (w 0x1eb430d844e808f 0x10dc3d786470cfa 0x11cc0c487b10f3e 0x11c5be84e705b6)) (q (w 0x167c2ce801b0a56 0x1b1c0088417003e 0x19c00e80af00ce 0x1c00f859f0b3a) (w 0x18b444d401d801a 0x34295884b067a 0x7c2cc801d0022 0x14ac039809680cf))))) (q (q (q (q (w 0x166400e8011001a 0xaf2008c067003e 0x284438a8717155e 0x1e441cc839506ca) (w 0x16fc19e8b390906 0x19e294883c803b 0x3df400e87a1108e 0x11742b885b5172e)) (q (w 0x7c2cf859d0036 0x137a00ec0070022 0xe1a039c049013a 0x25e5b08d370a36) (w 0x3443d38571172d 0x167429583fb019a 0x2be008801f0b3e 0x2745fc8097004d))) (q (q (w 0x33406880af07be 0x6c2cc852b07f6 0x7400f859f0b3a 0x25e5cb87a6803b) (w 0x211c29580110045 0x2e5c09340238022 0x14ac011883d0ae2 0x7c2cf859d0036)) (q (w 0x110c4404023803a 0x2be00881250a56 0x15c45518b970f59 0x167400d852b107a) (w 0x35a074c01f0b3e 0x2bc41e80e90692 0x6c2958011024a 0x35e00f859f0b3a)))) (q (q (q (w 0x6c2b88047012d 0x4400f859f0b3a 0x20da04bc0d70a56 0x18b456e88a7035e) (w 0x1eb43cb87ae81d3 0x2ae407483490742 0x35c04b883d092a 0x6c011852b003a)) (q (w 0x6400f859f0b3a 0x8e0c78f2e803b 0x8c033818f108d 0x33406880d280cf) (w 0x2ba04bc52b07f6 0x440c487a7008e 0x167c2ce801b0a56 0x2ac2674047803e))) (q (q (w 0x102428d828d0262 0x2df404d84e10872 0x14ac02383df107a 0x7c2cf859d0036) (w 0x740338097030a 0x7c2cf859d0036 0x10aa00ec00d0022 0x52c12540478692)) (q (w 0x4443f852900de 0x7c2cc88a30b3e 0x1ca033c019003a 0x4400e887f0a52) (w 0x167c2ce801b0b32 0x228a033c067003e 0x18b4221833d090a 0x4443f85291136))))))))) (q (q (q (q (q (q (q (q (w 0x19c00f8599003a 0x7f41e2401d801a 0x15602a8422803f 0x185430884d513f9) (w 0x66c06683b880cf 0x18f41f68a1880df 0xf7424640979b9e 0x1d7c0e184590e52)) (q (w 0xcd41338d5f153e 0x1a4411c82e31bba 0x257a055c5510aae 0x36ec48b40af8332) (w 0x7d4338824881a3 0x29c0488a0501b2 0xb5c0cf82c51d8a 0x3b1a048c0190626))) (q (q (w 0xb241bc40a7894e 0x8ca06bc019142e 0xaec26740d990f6 0x9b2074c52f07f6) (w 0x1b2c13d40fd8d96 0x159400d40ff8a5e 0xd1c388410b8ada 0x332c00d411d866a)) (q (w 0x94a091c52d11da 0x6450241278032 0x52600c8a168287 0x2a3a0bcc0191469) (w 0x644f841898032 0x76e00c8378833f 0x2c2a0f0c0191e91 0x6453841fb8032)))) (q (q (q (w 0x81e00c82c4840b 0xc6a10cc0191811 0x64249422f8032 0x90600c83ac8473) (w 0xd2a125c01909e1 0x6402042538032 0x68e00c81a28083 0xe72122c0190489)) (q (w 0x6410042678032 0x9b600c8a748403 0x120213ac0191d79 0x640a542798032) (w 0x52e07a80888033 0x3f2059c3170165 0x3cc04440fd8352 0x1b6a079c1370266))) (q (q (w 0x86a084c1090206 0x6a051c1e30146 0xcec20c427b8ace 0xa361a48ade8517) (w 0x185a149c2db0771 0x335c0348a0d068e 0x313435242bd8d22 0x382a162c69111d2)) (q (w 0x25d2166c1cb039a 0x19ac334881d0c6a 0xe7c4fb803a85b3 0xd440fc81dc85cf) (w 0x77616a83e50286 0x91e0cd8537048d 0x191c66f82690cf1 0x27da134c6c705ae))))) (q (q (q (q (w 0x11ca174c03b0736 0x28b41dc42fb85b6 0x1b3406b83bc8627 0xc6618b850481af) (w 0x115a025c0f50095 0xb2c04c831703aa 0x4d401b804a83ab 0x224509822a806f)) (q (w 0xea165c0f50096 0x95411f82cb04d6 0xa42135c5350352 0xb2401d42cb8d92) (w 0xc9478583548077 0x1b2c16b823f04aa 0xc7e08880888637 0xc960ce80f30b86))) (q (q (w 0x30a198c6cb0835 0x99405689bb00be 0x17e0b584ff1952 0x170a061c1a90595) (w 0x3452132c1a70132 0xd0e05f864d130e 0x364a1a5c5a91ea9 0x24b21a8c3010cea)) (q (w 0x1cda1b0c5730af2 0x1c4c2ab85511a52 0x1a4419a8d310c3a 0x7943e48d1086db) (w 0xe1634389d286f3 0x23620f4c1e90285 0x39ca1c3c3f119a6 0xffc0f843898aa2)))) (q (q (q (w 0x1f943928b0f0ac6 0xbc39c873705b2 0x20c0f7402f884a 0xdbc0b883228107) (w 0x1a4419a82e315a6 0x179c01e85e882e3 0x7be20b807c807b 0x5ce0b981751195)) (q (w 0x283448b8d9114d9 0x6446e88be90746 0x35920bac1f307e2 0x22620f8c1770a32) (w 0x7442041f3820a 0x7444842d99066 0xf347b44323916e 0x183c30988a88723))) (q (q (w 0xd1c3148dae872f 0xe76256841e8737 0x1a445768e0d0435 0x2ae05585c08747) (w 0xeb642b801d1091 0xede446801d1149 0x29b21e2c1c50299 0x33d21bbc63f06ee)) (q (w 0x7445e43cf8a4e 0x97c1bd43db9126 0x974489425f868e 0x1c228425d94de) (w 0xce40268c9a86f7 0x1a44671866e809b 0x245c2d58b2e8673 0x1a446e7855116e6)))))) (q (q (q (q (q (w 0xfa62e8816487bf 0x2fa40c8850d01ed 0x231a07bcdd107e2 0x1a1463a87d50922) (w 0x202c0e484610d06 0x9744b98107194a 0xd1c1f882e10dce 0x37cc0ac82c4820f)) (q (w 0x2c40ba873707be 0x6445f48dd111d2 0xd2a0acc33d07e2 0x23644758bd508c2) (w 0xd2c6dc41c987e2 0xfc44df82f104bb 0x1c0412e8e348697 0xd2c06e83f10766))) (q (q (w 0x1aaa1efc0070392 0x12e42ab841f08ce 0x1a443fa897a87db 0x5d40a982c487ff) (w 0x54e19e81911ba2 0xb840838c8f1015 0xe8c36f410787e2 0x3674078807b0dde)) (q (w 0xbdc42d82e5006a 0xd60e28d5f05de 0x145a03dc36911e5 0x1f0c5ae845502e6) (w 0x26242bd8cd70156 0x11a419c4173800e 0x36bc474850106ba 0x2ac389417591e6)))) (q (q (q (w 0x28c48b40ab9312 0x2fa40b6820b0102 0x7146af81508147 0x2fa439b80ab0146) (w 0x28e1f88dd10322 0x10d47a88e6d0565 0x2ae38a872b07e2 0xea41ff808102d9)) (q (w 0x6445f480a307d2 0x25f2051c3f11ba2 0x1754177413b8276 0xd8c095898082a3) (w 0x5b60da88228257 0x82e457801d111d 0xace44b801d1181 0x1ac2162c01d0a49))) (q (q (w 0xce631f81e3121a 0xd7643e801d1115 0xe8e3db801d0f51 0x16d21f4c5571f2d) (w 0x3162204c5790e92 0xec44f940bb8176 0x237c6f589d3105a 0xec6348865b0c66)) (q (w 0x275c1e6856104f5 0x110c447427b8092 0x2a8c142836c8827 0xd9a1b6c69113a6) (w 0x18b4105425f84be 0xe161c28ea886cf 0x138c4de84690375 0x2c7c0dd4419867a))))) (q (q (q (q (w 0x23920ddc1c5137a 0x33aa20dc3750202 0x16fc1cc8b390aae 0x63c7958c1f0812) (w 0x3bec4734421867a 0x108e170857d10de 0x10a62f286851be1 0x3ce477f8b4f1bf1)) (q (w 0x4842fc82f4886f 0x170c1878897185a 0xc5c20b809d1986 0x3f442742f583fa) (w 0x255c268843c887f 0x22401680268893 0xb60798113022e 0xe0c3d480c71131))) (q (q (w 0x114619888490776 0x226468380730035 0x21242288833036e 0x27419885390892) (w 0x22442c98007082e 0xe0c03d88988893 0x225c4488893000e 0x191c1c8407b867a)) (q (w 0x20cc0db88990723 0x22442c9800700f6 0x8b203dc8970892 0x1b2c15d823f0182) (w 0x8b606680c185ae 0x225c03d81051092 0x1ad203dc2951122 0x7c00e80071516)))) (q (q (q (w 0x1641118392820b 0x240e68a8b1396 0x1c19e86af12e6 0x88e1708d2f003a) (w 0xb621c9c2991c21 0x4141ed820b0446 0x3fc18d4105803e 0x20aa18dc01f003a)) (q (w 0x112600f831b039e 0x414224831b0759 0x2742cb816c820b 0xc6e1bd82b282db) (w 0xc460b482430621 0x23342b884410e31 0x334188883f06ea 0xacc18d88550352))) (q (q (w 0x41603d852f020a 0x22d421f837b0645 0x6da082c07b020a 0x7c41a83b7000e) (w 0x1cec0df41b7913a 0x23a40a8813b0aaa 0xd243e0837d01da 0xb8444f8007192a)) (q (w 0x4ee1db869102be 0x37fc29585110411 0xedc09d815f8f56 0x33444e801f106a) (w 0x41444d81b71096 0x27467b407b80f6 0x33429a80fb133e 0x38ec2a7832b1092))))))) (q (q (q (q (q (q (w 0x274456f8bd70f52 0x416348861d051a 0x3cc616809312c9 0x41414a413b862e) (w 0x14d42594105911e 0xbb20dbc295111e 0x2124499823d019a 0xa540828899036e)) (q (w 0x33440b6410580f6 0xcac0748cf682db 0x274456f879f0a9e 0x20ac41b81a9051a) (w 0x7c0b6852f11fe 0x334016416d8d22 0xdec0e7816c805b 0x9a0b6c07b020a))) (q (q (w 0x3cc08981170576 0x6a4297828d0f5e 0x5b4453884f019a 0x3ce082807b06f6) (w 0x7c16c83db0445 0x217c09941178646 0x6a429780e90576 0x45c1d680e9819a)) (q (w 0x41400e80f30416 0x45e19e8ade81e7 0x3cc1db889b00f6 0x1c518815e82db) (w 0x5b442580cd113e 0x41407983b71136 0x3ce535807b80f6 0x24dc69389d917e9)))) (q (q (q (w 0x205c04985c30462 0x23fc0fe80b301aa 0x24e2c9800b0a6a 0x2c04980c11055) (w 0x2152049c8ff0d5a 0x2c049883f01aa 0x1ec50a807b01e6 0x98c16f830a8127)) (q (w 0x35413283730466 0x165c04e853503fa 0x12c0ff842c8183 0x30441582bb133e) (w 0x23fc03e809d0b2e 0xdec503865b0016 0x8c2049c09300f6 0x2cc02281110112))) (q (q (w 0x164c18b81fd0706 0x75c0c284dc81e7 0x1b1432383cd0036 0x164c07988411a0e) (w 0x29641ca41058a6a 0x7f413287930316 0x41441f833d062e 0x2c049882f0a6a)) (q (w 0xcf41c9410580f6 0x38220afc5c30466 0xcf4259878b0572 0x5b629a831704ca) (w 0x135a0dbc0eb0d5d 0x14d4082816d105e 0x4a082c07b0016 0x20ac42080138d92))))) (q (q (q (q (w 0x8f4460416d81e6 0x33920dfc855107e 0xfac2c6841f07b2 0x377433287110862) (w 0x131c52d82a50562 0x21443bf88470c3a 0x35413280c1109a 0x5b40df88ff0a6a)) (q (w 0x1ec0058093020a 0xb5452d877c8183 0x20c43bd826b0532 0x1b244c282cb0742) (w 0x210441b81a904a6 0x5b40df80c11056 0x2c049853511fe 0x6a060c10500f6))) (q (q (w 0x1cc42b84051a0e 0x14d404e833114c2 0xe44116885682db 0x5b6284859302da) (w 0xf1c60a8f4d00e1 0xd243db82210ad2 0x215c21581a9019a 0x14d428488af1182)) (q (w 0x47a0dfc00b05f2 0x39c4d983710062 0xaa40b3810111ce 0x276471d856901f6) (w 0x38e46ee832b0692 0x2134428861d0856 0xbe400585350a12 0x214061809d00f6)))) (q (q (q (w 0xc603d800b082e 0x1c4c166845d08d9 0xd5c1b881cb04a2 0xd240ad88e712e6) (w 0x94c36487b51496 0x21442a88b9115a 0x5aa0b3c2f9000e 0x8dc07d81ff95c6)) (q (w 0xd244ec8e3b0ad2 0x14d4426842b0656 0x8fc01d83bc8413 0xee36480cd0352) (w 0xdc467683f30f15 0x43447380ed1366 0x1dec00388810f5a 0x3ac019899f0132))) (q (q (w 0xec1958a6f12e6 0x59c10480cd04a6 0x3040b681bf0062 0x2c0498535020a) (w 0x1f441f403180f6 0x4cc0a581368127 0x3ec64a87a08183 0x21dc20a410581d6)) (q (w 0x1b1413d843d0686 0x14d4274804900e6 0x329c45a4137813a 0x61453588b7026e) (w 0xc5c13285c30f1a 0xc419e800b0a6a 0x52e04e807b0a12 0x2fc20b3ca151071)))))) (q (q (q (q (q (w 0x59c45b827b10ee 0x13a40248073087a 0x2c28480310a6a 0x22d20b3c09d00f6) (w 0x52c41c81670856 0x1ec19e800b0a6a 0x33920a5c031114e 0x247c05281678876)) (q (w 0xc943d740a5800e 0x2ce42418d65014a 0x1e340c58d89057e 0x22c441c831704ca) (w 0x52c441800b0a6a 0x29601888a700f6 0x24676805d00a9 0xc3469781cd1272))) (q (q (w 0x6dc4b98a6f021e 0x52c44180a505c2 0x14d44588007114e 0x1ec018833d0016) (w 0xcac21588a68013 0x22dc009803b116a 0x213c06a8839142a 0x2c01885350012)) (q (w 0x12cc17a400980f6 0x165c67f820b05b2 0xf8c193400b8a6e 0x274203834d0b8a) (w 0x1c03240138b2e 0x4d201dc9fd0063 0x15618b81190486 0x3cc1598007007d)))) (q (q (q (w 0x2c01d82d906ba 0x2e2f0800913fa 0xe342f081ad0011 0x1c545578888807f) (w 0x11bc1ca8277093a 0xcf459c898b0906 0x307c46e818f000e 0xfc079818f0afa)) (q (w 0x2c2f080091efa 0x45c0ba403f871a 0x20dc418833d0736 0x1c01f857b0632) (w 0x2c2f080091efa 0x28441e1403f871a 0xe543c8827700bb 0x23744c5846f0906))) (q (q (w 0x63c2be8c1f1672 0x3df400384d7067a 0xe3400585e10012 0x57a005c03f0a6e) (w 0x14dc005831703fa 0x2e01f8597013a 0x178401fcd530011 0x1e400440a58016)) (q (w 0x2c2f080a507b6 0xbbc1d982f080f3 0x15c430c8a92814b 0xcb409582810d6e) (w 0x258c02c8067014a 0x2394080828b009a 0x1ab417085e10012 0x323403c800b06c6))))) (q (q (q (q (w 0x2c2f0800900f2 0xb5c17583068017 0x7cc15980110b26 0x38d40de820b0c3a) (w 0x53c2ad83490cee 0x2400583ad019a 0xb2008c35d0bc2 0x3340cd80f90a56)) (q (w 0x82c02381f2809b 0xe8c00885370026 0x4600583ad009a 0x4bc11581011d01) (w 0x11e066809905aa 0x1e600480070585 0xbbc0198ed71e65 0x15f4087c2e105e2))) (q (q (w 0x1e208bc0090fd2 0x211a095c0090056 0x2c2f0801100f2 0x239c77c89b280f3) (w 0x214403c8001021a 0x4408b8335068e 0x12f203cc5e10016 0x52e0cd81a50afa)) (q (w 0xd1c0afc4230011 0x17840088117066a 0x1ec4071882482db 0x1e40b68885117a) (w 0x178400480110fd2 0xd1c428815e80f3 0x8d20b6c117066a 0xb5c1348175808a)))) (q (q (q (w 0x57c12387b08317 0xd1c19a816d019a 0x27400487e9022e 0x17840088079022f) (w 0x5c40b40118016 0x16bc07d854f025e 0x1dfc0c280230132 0x130c2be8c1d180a)) (q (w 0x211c415838310aa 0x4447f85a710ae 0x1e62f080090016 0x57e07980e31081) (w 0x153c1f282e7033d 0x20fc62e860d0efa 0x15f40cd840b1062 0x21020b6c5e10012))) (q (q (w 0x57c0b680d781ae 0x23fc2d380fb0336 0x1784004800b0022 0x102c3db416d80f2) (w 0x293c097419f8f3e 0x31743be809903ba 0x102c1c088310afa 0x24284800b11fe)) (q (w 0x6b60cd80fb0bc2 0x6b442086cd0291 0x57c0b681430582 0x178400485a70336) (w 0x1e4005801111fe 0x2c6c25683448293 0x3cc2c982d71082 0xd12079c5e10012)))))))) (q (q (q (q (q (q (w 0x156c418883f0986 0x2cd20afc5e10012 0x3cc0af840b1e5a 0x1e40a4819f0ab6) (w 0x178400485090022 0x8c4131827480f3 0x215c4e2882b0466 0x3ce2cb809d11fe)) (q (w 0x99c123818b0451 0x1e404e859701e6 0x24005801111fe 0x7c44c40798bc2) (w 0x1e416c83ad0816 0x2854008c00b0022 0x15ec282882a80f3 0x23fc2f080090022))) (q (q (w 0xc4a079c00b00f2 0x178400480110af6 0x1e416b800b11fe 0x19fa0a4c0f30336) (w 0x128c24b8297073e 0x192c0fc85f51a9a 0x1e7c0a48143043e 0x2c03c88ff0a12)) (q (w 0x52607982d70b26 0x524059831f081d 0x2c03c88ff05ae 0x1414049414981e6) (w 0x24008857b0292 0x2c03c88ff0bc2 0x17840048011188a 0x526601879e8127)))) (q (q (q (w 0x24c04e8267048e 0x23fc2f080090022 0x1e6079800b00f2 0x442f088db0011) (w 0xb60cd802c8127 0x7e424801f1055 0x164c05981290491 0x81c15740b383fa)) (q (w 0x2cc44b86cd180a 0x300c3d4819b0276 0x169c419887d1526 0x4435685e10012) (w 0x1e4049801f11fe 0xb43cf40b38016 0xfec02580551806 0x178400480b30a56))) (q (q (w 0x1e4049801f0022 0x99c41940118016 0x7c0088013013a 0x2c03c809311fe) (w 0x2c01f884e8017 0x2645df877e8023 0x2364423401380ea 0x44439857d021a)) (q (w 0x3644143401f85c2 0x7ac13f87c903ca 0x2e64321403f85c2 0x27bc6478e0f0ed6) (w 0x239c2c685870e2a 0x41c003815b021a 0x36141f8803f1efa 0x24417884707e2))))) (q (q (q (q (w 0x38c45a401f803e 0x220c3f4812b0f5e 0x361201fc00b116e 0xfc1f880558afa) (w 0x19d41b8842880f3 0x239c02a851310de 0x1c0ad857d021a 0x38c44484c9110a)) (q (w 0x1e444587e90f4e 0x16a4764403f807e 0x32941a3810f12e6 0x1e9c0718889007e) (w 0xb843f480791116 0x72c440403f803e 0x36c0198681020e 0x22456e8973063a))) (q (q (w 0x267c164832b06aa 0x3ac0d18255077a 0x1c4728a4906ae 0x6a429a80c10202) (w 0x2414a8005019a 0x7e17c801f007e 0xc8c1ae84b11091 0x379a01fc00b003e)) (q (w 0x16040f683c11d92 0xac2bb83790ab2 0x6144998c050986 0x1340f980f90f52) (w 0xd7401f838d019a 0x1c00f88930646 0x1a14065401f8016 0x144c33a83f7088e)))) (q (q (q (w 0x15f408680550e2a 0x17442ff816502b6 0x3df4003884d0057 0x215201fc011105e) (w 0x8dc36283d3184a 0x213471d87a10522 0x1f04076868080ab 0x56c0868055192a)) (q (w 0x215c42685d102ca 0x20bc170800710a2 0x7c01f82950022 0x1eb43d8802a8023) (w 0x6fa015c0070fd2 0xa540d483310596 0xac008838d003e 0xe340668247022e))) (q (q (w 0x4600f809d0022 0x259c0ef853f0005 0xacc0de80330092 0xcf425986af12e6) (w 0x224c04e8537000e 0x212469785d11786 0xc8c00f820b05c2 0x24ca001c00b0022)) (q (w 0x7cc07c87a907ea 0xc1c680cd009a 0x1dfa001c0110416 0x236462e81011d4e) (w 0x2c42780fb0afa 0x23ac3418e8e8023 0xfb45ea86a7118e 0x443d089d90ab6)))))) (q (q (w 0x23fc42880070026 0x46005884f07e2 0x4e2e1831f0181 0x6f449c8c5b0455) (w 0x7e17882ef01d6 0x48446c877b065d 0x17445dc80070202 0x4c52f81df061e)) (w 0x4c49b89d9109a 0x211c00882950a6a 0x2c42788ff1056 0x118006)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,963839593181257768),(2,9482639881464035418294),(3,67),(4,56081535901736),(5,15502581800),(6,52),(7,140200686051475),(8,529898790189240714806128189480),(9,972878686864015400),(11,594278926820349149864434663557),(12,118210990366760),(13,14631420108),(14,2089175),(15,294034540833709002361239674438527996018728),(16,9445881516150522233025),(17,105563586043937),(18,9445881507354026573984),(19,9798992004),(22,972895729965309992),(23,1260136400556190746094380210590084365489291317),(24,69826102698049),(26,2576128493480161084608845437018140),(27,7969822202789343854632),(28,68010305569533958764396599),(29,572010484761894966),(30,2231327530823467925406092865404968),(32,1013416031312650268),(33,15101255881),(34,17047003262),(35,477894427026385701957416689704),(36,132506789158952),(37,1220742),(38,7121150346868388454440),(39,2662677),(43,391858250309730311),(44,34088551882759),(45,2150187986168168849249794175631432),(46,2271892338544684667293055712559120),(47,4462645158126474192002722259148940),(48,118761685328007),(49,1148549861475885239),(50,572015433302425665),(51,69826169716801),(52,8523620411),(53,262463237633904821090702827526),(54,32040039488516880866050069),(55,7121298999746992775208),(56,66496713050079462326509621),(57,1085486271211053096),(59,2271892349425127791848103359094813),(61,459419944321720360),(62,900789752046477365),(65,1182079706314271680834369087600010025010069510),(66,131948912115776),(68,9799016488),(69,7969858166159380488233),(70,8892235973168259457064),(72,596753596976899554611077095464),(75,572013784035090505),(78,13490004008),(79,7379346223155702169641),(80,15053115179580162408514),(81,2576143350272896709943039799762985),(82,2213848007115066761222),(83,8228180198765087563912),(84,106114483101829),(85,152464114740860385247827739810976556761132),(87,7933005261541938987153),(88,69825901109295),(90,32040113216937033827057717),(91,88859848194340627136561192),(92,7969813157100739010601),(93,6174449709),(94,2555863417153749595076360365522985),(95,1148550411231813822),(96,972878685320429608),(97,140202833682625),(99,69823350874141),(101,67076719624269),(102,12953526312),(103,77380661380305078804144288),(104,144294678971646624732258756920171603140628),(105,64986551908740658914197537),(106,123708011634728),(107,345766766175284679254416691481737087598632),(108,70124486687155874228633640),(112,118780872937270045722378280),(113,1148550409083920424),(114,508963389318750249),(116,9371959417571063611432),(123,314468810313127509985860182060),(126,132506252402881),(127,1085491219684401309),(130,864773046366822453),(131,32040334640920160744415277),(132,1787965339640979460),(133,14832746653),(135,3468379732014017191964),(141,69521167556555819269013545),(142,1783483730649063470),(145,1013428127350202518),(146,131954348261448),(147,12483674284),(150,3800421137436625084476),(155,631422266302691423090116059176),(158,4501284810151336230941),(159,35737685065757),(160,436896997912944672),(161,106115557081245),(162,972833049211740201),(163,118754839928892),(164,819740902612017206),(165,7121168345324046589980),(166,2271892349425053977842513034215432),(168,36876259343362904878915634),(169,21103644623548192081934231106505580577),(171,418865005472260125),(172,2576128494085140561804167282597932),(173,47832715681845),(176,8892267498363100954760),(177,5213057168912366278167256118657157),(178,55531914305581),(179,65965089441668976389667113787741011972),(180,7969961819877565268103),(184,69822948220961),(185,21103766325435267985396414099629637673),(186,76775349663538251413045288),(188,77380144655277889710121120),(190,35737819324457),(191,3911173644628170997801),(192,972863841242325125),(193,32040113216937033826902048),(196,70125667436412475209220228),(200,69825901289551),(201,53332622417937),(203,436884902009708561),(208,1153054010859307201),(213,2150175601326982523293919311396896),(215,477438189041524777),(216,127008023060627),(217,1085494518890438791),(218,123709689569481),(220,77077913200371483100315688),(221,3726634155643356225577),(224,279806488991775929555141173289),(227,123708817088660),(228,2150190463861894403844371061899286),(231,1013428122181623861),(232,53330743664669),(233,8892344072205176938656),(234,72542928698761083599495208),(235,9445818456959042035872),(236,65798935919912940940135833984479313924),(237,106115691372716),(240,66498889901007393818476676),(243,20273019110478996726743097250438094889),(244,58337681410435364234174504),(247,572019280922091573),(248,144296672996174560596650451209165811818529),(249,963839597006733376),(250,100617059360808),(251,508960090381541455),(253,8301904123566436360336),(255,66498299663746579853189268),(256,69822218365786768201179268),(257,6789122477538799657000),(258,9445881489759491457181),(259,9445602261634724896913),(261,8456536150),(262,105565532897321),(265,34155733401264832832151591),(266,1144014368158744630),(268,7969961794035753451574),(270,9408695218151759618070),(274,963852239645368373),(275,59927746158624),(279,7896066751693373317184),(283,15101100189),(284,968384434159108228),(285,8892344075503443116189),(286,1148541612991111208),(288,77077913200374231879483552),(290,9445818439364641030301),(291,905329640322867336),(293,1013410531606822940),(294,98531217785703672605704233),(295,7248552027),(296,77380661375804778315612350),(297,1148541612990898216),(299,972883634666340499),(300,8187912261),(301,571986292754423846),(302,144296839413404788143858258057688716427315),(303,33853612640333668167303188),(304,1148541615004549206),(306,8302007711856162119720),(310,1148519072331563158),(311,131954817982561),(312,1013416031312281672),(314,1148519072331563174),(316,77077913367004664346181660),(317,9408924968812025552936),(318,37936842579973),(321,53332152680477),(322,508962286787223593),(324,574473698252265853157117050920),(327,968356941871964223),(329,72844901930781155305717905),(330,15034138720),(336,9445881516150522372289),(337,2292174755704676234238833057022001),(340,123705595445384),(341,121504222584861),(345,131949851967574),(349,1013416031379562536),(350,2576121065840810951169416767225909),(351,4362461201),(354,118205956489288),(357,1148541613528064160),(362,106114751537192),(363,132504104607784),(364,100064014549046),(366,963876435411075158),(372,5172559200886179811323421951950993),(377,35738288988177),(381,9445881516148374560913),(382,1148524020133584936),(383,1144014371379986460),(385,53332488609865),(386,594278925824170941534547738673),(387,9371846795141497995361),(395,12416639016),(400,279805581928413286714957070389),(401,126452293746774),(408,1085491218744877096),(411,58337459990946486665592924),(412,572013783833501737),(415,292758717542432797),(416,8855477605105967636676),(421,144296839413404786330063686751475500228628),(422,127008023060615),(423,1153045214363574432),(424,144295842228689577749279474077870430978070),(425,30239925542919),(430,109959619199048),(432,20937612818534211034152289405550272578),(435,7969560940678601941033),(438,314470926044055363618095931433),(441,8560194574342788775976),(443,8523669551),(446,69826236555293),(450,62125964107817),(451,77380661150554418940813334),(452,508960090314432585),(453,123160135065756),(455,66498889973052344076763197),(459,7181082665),(461,69825766793261),(462,114903864623172),(464,819740898182479925),(465,85770363387932),(466,508962287793905705),(467,277331515718223329419927584784),(468,571986292754423816),(469,972895729965523079),(470,105561572687936),(471,633883636688261053600795861033),(472,572019282197405749),(473,166648580919173126),(474,314470321470447075263718572076),(475,123153758814294),(477,1013420429359161384),(482,2271892349425053977849110439526408),(484,279806489139381418888288976900),(485,277332120254960645426268094510),(487,8302025743298242707597),(488,8560325195776761331845),(491,69825498636350),(494,1459221259950268420),(495,9683596971824021582773303065321978685146599227398),(496,436899197473005597),(499,628941248031092346539631345801),(500,15053020599040051101762),(502,436891499952128060),(503,53329870954516),(506,508962289740062749),(508,240188176235980160128348815392),(509,972895729965129768),(510,6510272541),(511,4685909891719534911533),(512,2150150836178598302867330175221764),(516,463924093772226592),(520,15101173893),(521,7969957272290962350121),(522,1035945575865442438),(524,3726634155643691769897),(525,83021651173429),(526,2150150836178598311877279081447429),(528,2271892350030734503380126089617461),(535,127008090284167),(537,34155733464313029330321437),(538,33853944789819433645621292),(539,4381532826993217757468535107788841),(545,972839648697425961),(546,262469584494457800642984574994),(547,15053020595190753755202),(549,32038969482769618696478724),(550,4381475898375874747175822053048336),(551,972836899918356521),(553,262472607473148177262026522656),(557,53332421566544),(562,2292174757820628459961609578004519),(566,14942340133497879494722),(570,66800272769640569601327237),(572,171521090342634461999194739878335808389164),(573,7084252347972301692956),(575,534850852282945979700841996374),(577,35737685041184),(580,153825742729865025734850761737316367220742),(581,30240126902313),(583,69826572509271),(597,65289927228437562821476406),(600,463910898156101685),(601,972839648697524277),(608,53331481591825),(612,508963389251969103),(613,4169450601101000327247),(619,7969813157101477216309),(629,123708548292741),(640,69823350931503),(646,38387490413867435091746860),(652,982955222269371850474635305001),(676,2150150837085366486082543937691666),(678,110016751094943378238251052),(703,972890782699856005),(726,572013781216280623),(735,6510305312),(737,972878686864015496),(745,58034601211620937035071528),(748,56629546852399),(751,62129185521700),(758,463909248888594464),(773,3579042182055482933252),(780,14899929238),(790,972833048876195881),(791,72846304000439192561197189),(800,13503521126143398363182),(801,13503584177088541343790),(804,132506654990537),(810,262472607989688540922607271977),(811,65287454981880082648703017),(812,65288783485255803221450865),(826,53332421566486),(827,59380137893917),(855,35737819324436),(876,144296839433669862053082236192911238987808),(877,1787965337157812228),(879,1751958533056086060),(881,1842008532686258180),(891,53330676473909),(892,21103644531929143198848045331077283846),(900,20273019115432268041168146584536784942),(903,14499618272979467206722),(904,1783483730447679532),(905,1819512527466643500),(906,1842030525603495980),(911,594278925824170941534547869856),(914,3252549),(918,454893802491289620),(921,3318087),(922,8301998709600011599932),(924,14610298737421724516418),(926,1787978535861379090),(927,292768064330965033),(930,3318097),(931,463926291520200745),(932,56630687965263),(936,262461726476630302804435681284),(938,17614096554156082120668584334258864148),(939,80273342496868),(944,8523595823),(951,963850593599782998),(954,7084252355671836065845),(972,572013781216305193),(974,571992890495377449),(988,1787970838340345860),(1000,53332622925856),(1004,495452590638293065),(1014,1085491218744877213),(1022,486444288650321940),(1035,864791743903596608),(1040,648580475459739677),(1043,77077323008157111104757920),(1047,47833118335029),(1068,986374640124461203),(1069,454900949786730537),(1071,1144032512986611838),(1075,2150098844208105591414070947512326),(1083,1148541615004549255),(1084,572010484829118496),(1104,292763115588919313),(1121,65289632116567778966773893),(1123,463922444504809545),(1125,8523595838),(1126,8523595831),(1129,1035946125218472070),(1132,463922444504735766),(1133,8523620407),(1134,53332622811168),(1138,34088551882774),(1139,47832917008437),(1140,8523579452),(1141,463918595878494230),(1147,9408852909568586088641),(1149,1153061708514517182),(1150,119309897105472),(1151,101709120978984),(1156,8117540282115323756676),(1157,119309226016822),(1158,67627347927078),(1160,9445818456959310438560),(1161,30240126828564),(1163,262470492037476332793191841836),(1167,454903698095841285),(1177,963858837386477632),(1179,88521222914112),(1183,9445746394413442768977),(1197,67076719288349),(1214,34088551882790),(1218,131953610039350),(1220,69825498636335),(1221,35737685065760),(1224,9445818464106941120684),(1225,131954817998920),(1230,508960089106333764),(1236,7969898772232433369169),(1238,88859848194340626935234600),(1241,30240126844950),(1243,454892702174330888),(1246,454914143926263849),(1252,936835043887792261),(1258,1040450275608289415),(1260,105563585749045),(1263,53331213131793),(1269,572013783363952662),(1278,7181353014),(1280,972895730301067411),(1283,69824827285557),(1285,109413756493959),(1288,1751958533525987372),(1290,8523538487),(1295,8523726942),(1300,7969898764533436227717),(1305,120960775692421),(1320,55617339782623201728381015),(1321,140200686051478),(1327,463926292795432998),(1329,8855337954475728314409),(1330,1080943082117406761),(1333,8523538497),(1334,8523726910),(1335,32989040254996),(1337,6510329885),(1339,69823350931488),(1340,292763116058705949),(1347,14647138180724011745284),(1353,139652338819167),(1359,454896551270432809),(1361,508962287257034793),(1366,7121271971551084273725),(1370,508942496047636512),(1373,7121262956098378498064),(1381,20272877106370138091793196425368715270),(1383,391843407506776071),(1386,7584178256),(1390,876604),(1392,26391030702085),(1394,876636),(1400,277330607695589446404865884176),(1401,486444287844851717),(1407,68010268680581851062206621),(1411,6174416941),(1414,56631425687559),(1415,56631627227183),(1419,69822679785517),(1424,2150098843603716459575852614696964),(1425,69825297129531),(1428,53332488618047),(1431,69823350923296),(1434,1144031959606591520),(1436,4362559520),(1440,9408879932265995960510),(1441,127008023060630),(1442,8523620414),(1448,7121262964898364047376),(1451,9482711927510247915548),(1456,110513267851397),(1458,77076031272140709898616880),(1459,14905446628855839596585),(1463,972895730502393991),(1471,127008492937417),(1477,490945692006064160),(1480,62129185620016),(1483,53332622442525),(1484,549501282114150470),(1500,55531914502217),(1503,436889300727111688),(1507,7969898764534979756167),(1514,6174695484),(1515,67077457584181),(1519,1040455223477985487),(1524,69824156344390),(1525,69826572509278),(1526,104465954168871),(1528,1035950524204638342),(1533,69521204589664901857984660),(1534,67074571878445),(1542,508966138030718993),(1544,8486475169636828758150),(1546,972878685320413319),(1549,55617339782617703767531593),(1550,62128917241873),(1551,53332153073729),(1556,53332421566496),(1558,100615448461398),(1562,571992890495377430),(1564,508962287592579113),(1570,69825498357789),(1577,436900846203306001),(1580,67076383744045),(1582,53332622778385),(1584,35737685082148),(1588,53332488675360),(1592,118761685901462),(1604,139653010940109),(1606,572010484829003831),(1607,67625804152854),(1608,292763116192899092),(1610,30240126771220),(1615,77380144655278989489971345),(1616,128108541313065),(1624,62127776063527),(1628,35738289086493),(1629,4362584093),(1631,262472305979671133941301526556),(1632,62129185718308),(1637,1013430327178879126),(1640,1040455223679312073),(1643,69826371133527),(1650,1787980734951661572),(1653,152464114477142015958780081212701322723377),(1655,1085491220154228929),(1657,9445818456959444779153),(1660,1144037465621504206),(1663,69825498456117),(1671,69825297096763),(1675,53331481927712),(1686,572004986935435337),(1691,14765596805),(1694,7969862735186661392532),(1703,963850594338021462),(1704,454892702644117512),(1711,3959857188),(1713,8523710556),(1714,1783483730917580844),(1725,83021651173426),(1726,2150158273491089243907087965470759),(1728,51682885427219),(1731,8523489359),(1742,126112335646474244),(1745,11953940559863398596612),(1746,9445746397715736666272),(1750,508963389520125993),(1751,8523710524),(1768,572013783632502857),(1774,7248240693),(1783,391853304319385607),(1787,14966317111),(1790,69823350775825),(1792,680100174420918345),(1795,14905446628856175190060),(1813,59379802447925),(1821,123705863176220),(1826,123705862881296),(1834,10884056434532395089986),(1852,62129655373872),(1867,436889300593090577),(1869,4169401049959085973521),(1876,29140413947945),(1877,328789163828887559),(1878,14899929271),(1889,7637744768020833730696),(1895,114912388489348),(1906,495452590235639891),(1907,571987392802971689),(1913,454896551404675113),(1918,35738154770449),(1919,463901001746030614),(1927,887268506998317097),(1940,436891499951816733),(1947,9445602264933259935889),(1949,17614035657403322253988199937570218005),(1955,62569032400989367489888392),(1963,8855446083207178076304),(1964,120959769542813),(1965,508942496181952553),(1973,571992890830880815),(1982,1572971),(1997,968374535534575763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2516781 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x22c400480b51105 0xae19e800b000e 0x23743e884090db1 0x5942be818f1672) (w 0x3c2019c0070ba2 0x40298da3009e 0x97405d400181ba 0xd2c00083df014a)) (q (w 0x1c1f881c907da 0x10241518cea8003 0x2ce446e87d11316 0x42be818f183e) (w 0x1c0e8833d0066 0xce008802b1efa 0x15a41e9839d0b9d 0xfe29a8237033a))) (q (q (w 0x32e46b2835b02cd 0x1b1401f879f123e 0xfe0038841107e 0x7c184868d1c01) (w 0x262c1ca829906ae 0xfc18b8013030a 0x297c5dc81df0502 0x17440b281470fb2)) (q (w 0x7e1f88535067a 0x2f54241855d0155 0x4b40c38b3904ee 0x1c09f8cb90642) (w 0x7c41b403f867a 0x190c772404f9efa 0x1c190812d0b1a 0x1c143b180b7067a)))) (q (q (q (w 0x61424185ed01c2 0x7c02783170026 0x7e7be853507e2 0xf434185d10a99) (w 0x1b143ae86bd0c62 0xab4444804f9422 0xe541cc83570572 0x1e140c282bf1672)) (q (w 0x222c18b82650026 0xcf47be801f1062 0xac01982950a6a 0x782008c0030022) (w 0x1e842a780fb1a6e 0x6142be8b970b62 0x215200fc5370b86 0x24dc09b89d9028e))) (q (q (w 0x21342e1801f052a 0x2c42b88ff1056 0x4404e85370006 0x105c00384208067) (w 0x14e29b84d71076 0x13a443b8bf10879 0x1cc029829504f6 0x210426b883f0092)) (q (w 0x14dc001800b1072 0x14e0198011013a 0x34dc3aa80eb03c1 0x1c1fc854f0aae) (w 0x17202ac33d0a6e 0x15e42da84b5096e 0x120c7be827700aa 0x274614898b072a))))) (q (q (q (q (w 0x14dc0098185067a 0x4dc3da4055862e 0xeec72287b70572 0x12409b817480bb) (w 0x17aa039c317013a 0x1dac32183f717da 0xab42e8803d0e2a 0x6143c988ad1672)) (q (w 0xf42598820807b 0xa647be805d00e6 0xe541cc835704ee 0x4c0c2833d0006) (w 0x14dc18b82650012 0x440198055052a 0x4d2008c0530016 0x62401b40338096))) (q (q (w 0xc5c04e853707a2 0x38c1fe879e806f 0x17ac5868082807b 0x1a0c64780c90bb2) (w 0x2e646ee866b160e 0x109423385571a2e 0x130c264899d005e 0x1c01e883f0712)) (q (w 0x2c41c83f11076 0x2f542a788f6807b 0x40446c88eb0ae2 0x14d412980c10742) (w 0x20c401e82950352 0xc00588391082 0x1e3201ec011019a 0x14e44187af13be)))) (q (q (q (w 0x4041c382830f4d 0x3cdc0c2805314a6 0xdfc07186c70372 0x1e5202ec2d70016) (w 0x236462e81010406 0xa5406680fb1526 0x2c45b801101aa 0x231c1b088ae80e7)) (q (w 0x156c1a483ed17aa 0xfc432d80070f6e 0x1e600588b71116 0x222c03c819b00e5) (w 0xf406a829500ba 0xf24453405d8022 0xa400581010afa 0x7540cd805280e7))) (q (q (w 0x22d4039826d025e 0x9bc066800b1106 0x3c01380890096 0x11d400b405385fa) (w 0x1cc53987a680e7 0x15f460e878505aa 0x354080821d1112 0x3c013808906fe)) (q (w 0x14e529805305fa 0x19dc19580d70f6d 0x345c31083ed030a 0x130c264899d005e) (w 0x222c46083f10712 0x1741378053116e 0x334001800b000e 0x4401e80d5052a)))))) (q (q (q (q (q (w 0xf61fe8294805f 0x14e420879f0186 0xe2c2db84151351 0x9c1f18d370a9e) (w 0x91c00582fd001e 0x61406a8295013a 0x17606685370026 0x2a4c3db81930f29)) (q (w 0x14dc00981a500ba 0x91c02980d5052a 0xc017809d019a 0x1c05a40118022) (w 0xcf4008835d1126 0xab402782b2805f 0xe541cc83570572 0x1e1c0c282bf1672))) (q (q (w 0x223429a82650026 0x224c44c833d005e 0xc8c0018833062e 0x44424800b0022) (w 0x12425982b2805f 0xbc29b80370416 0x44419800b1092 0xb54039402f8006)) (q (w 0x37740b281aa806f 0x17445c8861d161e 0x1e1c0c684c10416 0x8f44498007006e) (w 0x3c04482fd0ede 0xd74261865b1132 0x7cc001883305ba 0x44191802f071a)))) (q (q (q (w 0xfd410540378016 0x20cc16e80370f52 0xbc1c681f30006 0x3d5c21c40378022) (w 0x4c0d2838b082a 0x14dc12383e31a6e 0x1dbc044865b006e 0xbf411e800f03e6)) (q (w 0x20cc18b802f071a 0x2c00180111132 0x211c58b850c8007 0x4666b884f1056) (w 0x6443148dd1122d 0x2f5c59188310002 0x44646833d0056 0x256c7be89890196))) (q (q (w 0x1a4400580070af6 0x41c07b40018006 0x1c428882b108e 0x16140ab8cbe8023) (w 0xe5430784690b16 0x1c6d788e91196 0x240088363067a 0x5640a98226805f)) (q (w 0xbc41d88311b5e 0x40048011067a 0x1c3a000c003000e 0x2fa44d687051ba2) (w 0x20c450f83f10c7a 0x15ec50a88391076 0x20c2008c00b000e 0x3040808a1513d6))))) (q (q (q (q (w 0x2414a81a90a6a 0x406680030022 0x4650a80028003 0xc0088a6b1055) (w 0xbe50a81488023 0xa54198848f0249 0x334123802f0012 0x27420b80030022)) (q (w 0xac42740018002 0x19442340118016 0xc5c0038c1b110a 0x64472a80b68057) (w 0x163c5f488e90aaa 0x21444238e3b07e2 0x6744ec82f9000e 0x29ac18b85350026))) (q (q (w 0xc008802b052a 0x15400f40118002 0xdca00fc317013a 0x4d407a85d301b2) (w 0x215402483d10312 0xc5c17c858f17d6 0x7c004809d0a6e 0x4008800b0006)) (q (w 0xee2004c00314d6 0x1f445a82d703d2 0xd5c622814b0f5e 0x2c441831707ae) (w 0xc240fa81428023 0xaf4440401f80de 0x1e9c0cd83370aa2 0x1a440038c450196)))) (q (q (q (w 0x15ec528812505ae 0x4618b80111836 0xca00fc317003d 0x12404683d10312) (w 0x2e5c3d78a51024a 0x2741238013030a 0x15ec00884170a6e 0x2c00480d5052a)) (q (w 0x600083170006 0x189c0a8849100d9 0x36bc53788cb14da 0x224c1708363111e) (w 0xc2004c33d0d22 0x4600080031126 0x14d4009818514ed 0xc5c19e8011111a))) (q (q (w 0x400180091066 0x4646d80028013 0x24cc29a8d7b0181 0x3340018011111a) (w 0xb8400080091092 0x30b42a780908023 0x225c16a801f066e 0x2d145f5878706ae)) (q (w 0x1ea40cd8a9318ba 0xc356887d188a 0xb74066800b1122 0x2442480111066) (w 0x31143d440138002 0xb74009809d048e 0x212406680111066 0x600080030012))))))) (q (q (q (q (q (q (w 0x2840b88bfd0e29 0x1a44003836914ee 0x1bdc1d64003867a 0x4284800985b2) (w 0x4425882c48023 0x142416c83ad116e 0x460058001003a 0xc2009c82b11b6)) (q (w 0x1424008801300ce 0x73c42540138002 0xc465401f9056 0x2f5c474846906d2) (w 0x1a440588003867a 0x4284806700f6 0x440008013003e 0x4e46d882a8023))) (q (q (w 0x2001c6910005 0xfd4159401f805a 0x114144820b0092 0x27400f83a307f6) (w 0x4406685090a62 0x2c000801d11b6 0xc1c0d280468057 0xfec02680450096)) (q (w 0x74284802b0a56 0xae46d80110002 0x1a3c565873d0239 0x162430885e30206) (w 0x25f418080590b22 0x1c1ba88cd14da 0x1a4417085ad0a12 0x4284807b0002)))) (q (q (q (w 0xb407483b6805b 0x400e85090056 0x160c5cb402b8022 0xfec00f80d30f3e) (w 0x210400880cd0a56 0x7e000801d0056 0xaec06081130431 0x440d480cd07f6)) (q (w 0xac00f88350a5e 0x400c80118002 0x234c50585228033 0x46418b800b0a56) (w 0x600c80010022 0x2e42580c70f55 0x34dc21c849919f1 0x462038b7f07c6))) (q (q (w 0x14240048cff0025 0xedc3ce884a8013 0x240008509106a 0x34dc7cd82388013) (w 0x3ab42d18cf90a96 0x745b7804b0027 0x6608c8c710a46 0xea00fc0fb1211)) (q (w 0xae004850905f2 0x34200cc0190011 0x8c3d080eb11ba 0x1a429d801f1212) (w 0x1c64485a319f2 0xce404b85710002 0x74608884f002a 0x428482f913fa))))) (q (q (q (q (w 0x3ab42b8811918e2 0xac00c88470012 0x1dfc0c08774802b 0x322467c8c5d1212) (w 0x275402588470ae2 0x31c40158019002a 0x2408c801d1d5a 0x1e2407d80ae802b)) (q (w 0x4641b4800b05e6 0x5442580010012 0x2164206801a8033 0x148410c8c891402) (w 0x740988bfb010e 0x66408c818105f2 0x2c179878901f6 0x212c000800906d2))) (q (q (w 0x3daa005c0150032 0xd7200ac0010536 0x148c63880130306 0x27f408c8001000e) (w 0x2294284818f05f2 0x6607d8013803a 0x1441ca836510cd 0x27f400080070096)) (q (w 0xcec075850905f2 0x63c00980190746 0xeb400e88a50a12 0x14ac004800b0a12) (w 0x30d46fe844c8013 0x112c16c400b8002 0x9c014800b117a 0x4cc60a81010226)))) (q (q (q (w 0x14240008007041a 0x6740a7852f003a 0x17c04f400b8012 0x31c41e78a331d9e) (w 0x10c2b4823700c2 0x67429781310002 0x2400580138232 0x54001400b81f6)) (q (w 0x1424001c067067a 0x664508000802b 0x14bc28483670001 0x5428483a30676) (w 0x1be2005c00b0012 0x29bc48985711a1e 0x40c09980eb0a42 0xdd41a983010202))) (q (q (w 0x1c106882b05c2 0x215c42880090a5e 0x4c000801d0016 0x2400585a7126e) (w 0xccc09e401381f6 0x1ac08186f90d32 0xb841ba83530602 0x22a00ac001000e)) (q (w 0x2c009800113b2 0x46a004c0090a5e 0x404a80270362 0x2540d880268017) (w 0x22743cc88348027 0x2011c001076e 0x254147402b8f32 0x100c2698c710872)))))) (q (q (q (q (q (w 0x14c47ac810b1196 0x31143cf402d8b06 0x20dc3a383d3005a 0x2016c0010056) (w 0xec2017c633086e 0xb4092802f1076 0xb629884170012 0x22f4018c1af05b1)) (q (w 0x400e8509005a 0x22dc46d8838805b 0x742848023005a 0x4c0088026805b) (w 0x14c401681b1069a 0xaac17f4011803a 0x33bc36585711222 0x440d4801d01fe))) (q (q (w 0x2bfc09140138012 0x1ebc47285710202 0x22c400a8375119a 0x4940d48531005e) (w 0x2400886910026 0xec441c402d882e 0x4c092802d1076 0xb600484170d22)) (q (w 0xb445e8031116d 0xb6000801d0a12 0x33bc0d9862f0071 0x6d40d885310012) (w 0x4045a1402f99a2 0xc6016837511ca 0xd0441b89851e1d 0x401886910026)))) (q (q (q (w 0x440168cd1036a 0x82c1e983a48027 0xb6401781250682 0xb466881b50026) (w 0x2428480010022 0x2c2554011882e 0xbe429883ab16c2 0x4408c8009062a)) (q (w 0x236c07e80228017 0x22da008c0090a12 0x122c00888bd02fe 0x7a008c001003a) (w 0x1d442a7845d0052 0x12245658d630e12 0x23942c885890206 0x23341a987af12fa))) (q (q (w 0x22c445a801506ea 0xb8400580070056 0x1a440008ee70022 0x22f40d740118a56) (w 0x4445b8001003a 0x10d410a4011803a 0x1c1d483c5076a 0x20ec1d88009071a)) (q (w 0x287c41c837700d2 0x42c180cb18ba 0x20c400e88410d22 0x2642009c00b0022) (w 0xa3c0b180a91942 0x4c03a81310272 0x3ec318877d16a2 0x1e7c50f8c5d0336))))) (q (q (q (q (w 0x246228b450b06 0xec441f800b1062 0x20ec000801d1082 0x20d2009c0111072) (w 0x20fc004801301fa 0x20ec00e88410762 0x4629580111072 0x31c430c83e70261)) (q (w 0x4e295842f0096 0x740cd81a5060d 0x245a00ac00b0012 0x1a8431385450606) (w 0x5dc0b780df0d3a 0x114c779872d089e 0xdc41b58b210416 0x217c47289b30052))) (q (q (w 0x222c00a80130202 0x142400388db117a 0x169c29580110016 0x56000801d0916) (w 0x7e20d8df70c31 0x82c0e984431181 0x14240008ccb0036 0x2f7c00481a9003a)) (q (w 0x1b2c15940238a56 0x82c00d8443069e 0x2f7c011885f0822 0x400f83b70352) (w 0x4400e80090a12 0x327a00ac0150a56 0x110c316883f0656 0x23c41b813902c6)))) (q (q (q (w 0x2aec07d8013051e 0x14ac3cf83570efa 0x31145a2858318ba 0x4400080090b4e) (w 0x2c418801d1082 0x3f40044011802a 0x14bc05c80008027 0x20d400a8013107e)) (q (w 0x4d2008c0150022 0x33e402589091466 0x3ab41d58c711912 0x7408c83150a56) (w 0x2e00480110016 0x14bc09981690095 0x2418a800b0352 0x2122004c0110232))) (q (q (w 0x2e000800902fa 0x118c1268467084d 0x83c10885151c56 0x26cc30583e906a2) (w 0x1c5439985791dfe 0x381c08783b30386 0x31840e8835f06b2 0x1c39f833d0d5e)) (q (w 0x41708acf0916 0x213413e85dc8023 0x144c20085490d12 0x15f41fe83711b02) (w 0x44473810d02b6 0x460008f7d0016 0x20cc0008419106d 0x15c6ce40138012)))))))) (q (q (q (q (q (q (q (w 0xbdc34682e507b2 0x40e28a9f10b6 0xcf432a8012802b 0x1c00888331056) (w 0x4600080091efa 0x213407380711de5 0x15a40998c15023e 0x410687a11c76)) (q (w 0x41400482950a6a 0x325479d806a8027 0x239c0ad83710026 0x20bc1708acf000e) (w 0x47be80110016 0x20ac0a288368017 0x4414a85350016 0x26ca005c0010012))) (q (q (w 0x21f40f38e790426 0x2bcc12c89170212 0x47434f8537049e 0xa142ef8cc11abe) (w 0x3bcc39684430c3a 0x42458007038a 0x7cc44780091126 0x104a008c00911b6)) (q (w 0x4e00480010a6e 0x314a008c38d0021 0x32c5788917031a 0x2c84342844515c2) (w 0x26cc33a85131b02 0x56c2be81c106e2 0x122c00388e7021a 0xd24219401d8002)))) (q (q (q (w 0xe3400e401f800e 0x4600083970022 0x225c03b87ed0f51 0x40038013111e) (w 0x224c0088295071a 0x37dc0d040138012 0x15a41c7401d8d96 0x225c39a83490f52)) (q (w 0xa5429a81a9003a 0x2400982250022 0x4c20981f28027 0xa5429a838d0002) (w 0x281c009c0090022 0x68415088ae803b 0x2a1a011c1250d96 0x1c440868d81083a))) (q (q (w 0x122c473837102b6 0x94445a40298002 0x15c40d08da51182 0x105c00283af0052) (w 0x4414a85350352 0x3bfc4738357003a 0x40058013021a 0xb2c3db402b8012)) (q (w 0xb4416381fb0f4e 0x1dc19583bf05b6 0x49401186cb1de6 0x1c47383570056) (w 0xa540d4838d0002 0x2c00e80130022 0x33c01040238012 0x22f445c86c90057))))) (q (q (q (q (w 0xa5429a81a90046 0x24005801d0022 0x22bc16588808047 0x163423c402d8352) (w 0x105c00283af0052 0x56c1b88eff005a 0x122c00388e7021a 0x110c00e80130352)) (q (w 0xa5429a80010046 0x16004800b0022 0x4e00386db03b1 0x2b9456a86c9127d) (w 0x740118005117a 0x4414a81a90a6a 0x35f2002c00b0012 0xffc12d8c590aa2))) (q (q (w 0x400380a302e6 0x1332008c9890d22 0x2cd43a28d87031a 0x357c35087131652) (w 0x7140dd839b089e 0x32c00888371216 0xa544c483d70af6 0x14419883b0002)) (q (w 0x7634886ad0012 0x1904754868d1a59 0x28c28c87650e22 0xdbc50f8761000e) (w 0x18b2011c0011196 0x20c441b87ed0742 0x1b2c0d085710046 0x2c000801d0a6a)))) (q (q (q (w 0x20fc00488331076 0x1441b401d800a 0x90405681608053 0x6343be8b510136) (w 0x15f42d785b1095a 0xcac1d086a10336 0x20c448581bb089e 0x20fc419800b0002)) (q (w 0x1414a801d1082 0x42a016c0290012 0x90417480ad1e8e 0x3ec102832b077e) (w 0x1b1c419879f002a 0xb441f801d1082 0x1d43be81a516a2 0x357c002883b078a))) (q (q (w 0x2c1c68029038a 0x317401e80010012 0x1414a88330afa 0xaa016c02d0012) (w 0x1b1c01681a90a6a 0x2c41f801d1082 0x146408e400b800a 0x36b455182851216)) (q (w 0x42be80290886 0xa5400588331076 0x2e200ec009000a 0x14005801d0a6a) (w 0x69432c40058002 0x65c000400b862a 0x60c43e401d867a 0x244498001000e)))))) (q (q (q (q (q (w 0x230c2bf4029831e 0x4c4616802b87c6 0x66407d85370136 0x1400e87870052) (w 0x34f200ec0090f52 0x66c18a853708fe 0xa4c3c3402981f6 0x2d141958c5d06ae)) (q (w 0xa443e80350b06 0x225c449888f0736 0x66c002831503e6 0x2400e87a91092) (w 0x7600482950002 0x240008c39111d 0x2d92017c01d005b 0x1cc00b82990a9e))) (q (q (w 0xdfc6a7812f185a 0x196c10386cd001e 0x130c0cd831501f6 0xa54002802910fa) (w 0x2e4444740318012 0x130c0188787056e 0xbc424802910fa 0xa543d480050002)) (q (w 0x200ec01d0012 0x212429a888f028a 0x1400e85a705ba 0x1c0e8401d8012) (w 0x75a017c01d0053 0x1b146798261034e 0x643c380031132 0xbc14a8535003a)))) (q (q (q (w 0xe0168009112e 0xb7400e8c4503e5 0xb600480051092 0xc0168aa3111d) (w 0x741a480090002 0x105c20c878a8007 0x4001833d032e 0x7432a8784803b)) (q (w 0xa5419e8197000e 0xc1c68f7d0012 0xac3ab401d8002 0x26c0988111022a) (w 0x420c88810a6e 0x66407d8003000a 0xa5419e80070caa 0xc1c68f7d0012))) (q (q (w 0x106200ec01d0002 0xcf40018001002a 0xb400e87ac805b 0x75c012801a803b) (w 0x1e2a012c6c5019e 0x14d40a2833d1dfa 0x22ba016c01d0002 0xb4277802514d6)) (q (w 0x5143d688ad033a 0x4001801d0a6a 0x419e8efc805b 0x26c12582a8805f) (w 0xc840f8403189d6 0xe1400282f9000e 0x419e8ab51eb6 0x1e2c01888810006))))) (q (q (q (q (w 0xe347be8005005e 0xb400e8535028a 0xe34016847b0002 0x179412d401d8002) (w 0x21e448b83cb07fe 0x1c0c680690b7e 0x15ec0658cd71312 0xb600186910002)) (q (w 0x52c3ca86c70489 0x1e3c3c9877f0046 0x1417c857d18ba 0x32c008402f8006) (w 0x1417c86910af6 0x2e2c32b40118006 0x1dfc47e81bb031a 0xc2be8001109a))) (q (q (w 0x305451480268063 0xc5407d853704ae 0xb444540338336 0x91436380330f0a) (w 0x21407d80310336 0xb60008397000a 0x26dc5df829d1af9 0x2041ea845b1aa2)) (q (w 0x1dfc4268e97098a 0xc1cb800505f2 0xbc01640358002 0xac40b402d803a) (w 0x211c47e809b0262 0xf5a015c19901f6 0x220444581bb155a 0x81c16d80330d8e)))) (q (q (q (w 0x4042802b062a 0xbe0cc8003000a 0x42a01bc1e314bd 0x2b4169816b1d86) (w 0x19cc10085f48073 0x129c24f80a71392 0x2d042a585a109b6 0x191c09388fb0652)) (q (w 0x474139803704f2 0xcac0cc857d19ca 0x4001822f002a 0xe40048005052a) (w 0xcac0a6807500fe 0x71400a88571abe 0x3ec42a884d0022 0x3140008003072e))) (q (q (w 0xa54016802f0332 0x76a01bc01d0012 0x5341dc80750072 0x71400a8d5f0656) (w 0x7416d86c7115e 0x4001839701f6 0xc541038199018a 0x77c13a4039800a)) (q (w 0x1c7c14c82cf042e 0x23040e280150656 0xc540088039115a 0xb40cc802f006e) (w 0x2414a801d000a 0xb60008003072e 0x3032017c0fb0061 0xcc3c28a631326))))))) (q (q (q (q (q (q (w 0x1432d8001005e 0x4742ab87b8805f 0x177c66087fd15e6 0x264c0e28aa3050a) (w 0xbc01580331102 0x196c0008397000a 0x1884232821a8057 0x29946068e9b0102)) (q (w 0xe5c00282f90f16 0xbe00080030cb6 0x2a8c5c8832b0609 0xd418a814b005e) (w 0x196c0008003000a 0xbe00482950986 0x2f434485790995 0xa146d68d5f0bb6))) (q (q (w 0x1c0e2836d0c3a 0xc626180030002 0x4540948017004d 0x1b3400784fd14a6) (w 0x213418a82070016 0xac20b802f0062 0x3ec1cb802d0cb6 0xa5400e8001000a)) (q (w 0x254013400b8012 0xc5412b85c3178e 0x614634400f8a6e 0x6ec22786a1001e) (w 0x143d385370f5a 0x2400182950002 0x5e00e800b0f42 0x1ed40088b5702f1)))) (q (q (q (w 0x1eb400a80310656 0x1ec418a80170296 0x2414a800b0f42 0x2e00e8003000a) (w 0x1924012854b0b49 0x21442784e90476 0x18b4221874700e2 0x4004884d108e)) (q (w 0x3ec71d85350b4e 0x10411b83d30ad2 0x4600e800b000a 0x213400a832b03fd) (w 0x1040088003082e 0x1407d82370ad2 0x4600e800b1c76 0x1edc00ac8270041))) (q (q (w 0x1b2c0d085710046 0x14d400182f90f6a 0x1e8400787a70f62 0x1400e800b1c76) (w 0x1f43db40178022 0x3c00b865b00c6 0x2c71d80110f42 0x2e0018005003a)) (q (w 0x1d241d340118052 0x15c40c985af0f1a 0xdfc17d86bf11f6 0x2ec457884d0d8e) (w 0x156c33b8c450376 0x400280850692 0x4600880030016 0x1a4c072857d00b5))))) (q (q (q (q (w 0x7dc5ea86210d06 0x19dc4ad801f15ba 0x400883490ab6 0xc00482950016) (w 0x2a7c1ee8dee8023 0x3bc07682e30dc6 0x1ce43aa89170e4a 0xcfc0a0829b088e)) (q (w 0x6547be8a791e52 0x1c1c683e10676 0x2414a800b0002 0x213200bc0110006) (w 0x2414a855b137a 0x4005814f13b2 0x3aac0094017802e 0x7dc3108cb1053e))) (q (q (w 0x1e2a009c4c3003e 0xd244de801113be 0x400482950ab6 0x1b1c17d401d8016) (w 0x5c002801d115e 0xd242ad89bd188a 0x2414a80010016 0x156c1a489bd115a)) (q (w 0x2c0008009052a 0x2b7407780ed0026 0xd242ad83ef0cee 0x400482950022) (w 0x10d2004c00b0006 0x97c0aa833f165e 0xdf447485010aba 0x220a008c3490002)))) (q (q (q (w 0x18c400d890d038e 0x1af4075820f0b2a 0x324417788fb0d7e 0x2fc3ae854d0d0e) (w 0xd5c1b282a70dbe 0x1b1465d813f06b6 0x213400888af1efa 0x2429a862d04e2)) (q (w 0x14000800b0692 0x41a4862d115a 0x4e00485350016 0x2c00982b5027d) (w 0x3c03e40178002 0x213403181a9115e 0x196c1a4862d002e 0x400180050026))) (q (q (w 0x3e00485350016 0x2429a862d115d 0x44000800b0692 0xd2400485350c5a) (w 0x92008c00b0002 0x1e2c29a81a709de 0x14d431680190022 0x400583490012)) (q (w 0xbe42c780228023 0x22bc009c003000a 0x2429a862d001e 0x4005834915ba) (w 0x14d40d48014802f 0x4400b884d0d8a 0x2429a862d000a 0x46000800b0692)))))) (q (q (q (w 0x15740ae846b1c55 0x1c4428c846d02f6 0xd6c1b282a716ce 0xfc65d813f030e) (w 0x3c00282f9000e 0x2b7400485350c5a 0xc000800b0692 0x18c00988c0800f)) (q (w 0x2b74008800710aa 0x2400580050692 0x7bc0074011801e 0x22ba001c0030022) (w 0x1c001884d00c6 0x4432d83490c5a 0x1400580090a6a 0xd0002))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h15 h28 h44 h52 h58 h59 h62 h64 h76 h79 h106 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2516781 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4024,(R u1 Z3 1),(R u1 Z3 1)⟩,Z980,Z1788,Z2683⟩,⟨⟨Z160,(R Z4106 u114 114),Z160,Z160⟩,(R u21 Z1142 21),Z1958,Z2911⟩,⟨Z512,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u122 (R u106 Z2160 106) 122),Z3495⟩,⟨(R (R u15 Z748 15) u143 143),Z1588,(R u15 Z2391 15),Z3904⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4043 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1027,(R (R Z1840 u44 44) u164 164),(R u62 Z2767 62)⟩,⟨⟨Z247,Z4136,Z247,Z247⟩,Z1190,(R u101 Z1996 101),(R u62 Z3178 62)⟩,⟨(R u76 Z592 76),(R u21 Z1452 21),(R (R Z2219 u105 105) u123 123),Z3613⟩,⟨Z818,Z1637,(R Z2430 u79 79),Z3946⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4064,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1060 85),(R u37 Z1878 37),Z2829⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4164,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1213,Z2026,(R Z3261 u125 125)⟩,⟨(R Z643 u5 5),(R u62 Z1515 62),(R u37 Z2287 37),Z3689⟩,⟨Z896,Z1657,Z2475,Z3985⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4085,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1085 21),(R u37 Z1907 37),Z2869⟩,⟨(R u1 Z420 1),(R u57 Z1239 57),Z2050,Z3325⟩,⟨Z708,(R u15 Z1559 15),(R u106 Z2356 106),Z3817⟩,⟨Z941,Z1751,Z2594,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4028,(R u1 Z9 1),(R u1 Z9 1)⟩,Z985,Z1800,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R u76 Z175 76),Z4110,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1156 85),(R u37 Z1962 37),(R u57 Z2926 57)⟩,⟨(R u15 Z529 15),(R Z1388 u89 89),Z2170,Z3505⟩,⟨(R u15 Z781 15),(R Z1603 u79 79),(R u15 Z2398 15),Z3909⟩⟩,⟨⟨⟨Z35,(R Z4049 u90 90),Z35,Z35⟩,Z1033,Z1845,(R u62 Z2771 62)⟩,⟨⟨Z285,(R Z4142 u114 114),Z285,Z285⟩,Z1194,(R u101 Z2000 101),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R u76 Z600 76),(R (R Z1496 u89 89) u125 125),(R u106 Z2251 106),Z3639⟩,⟨(R u76 Z822 76),Z1642,Z2437,Z3951⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4069,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1065 85),(R u101 Z1889 101),Z2838⟩,⟨Z370,Z1219,Z2031,Z3300⟩,⟨(R (R Z666 u69 69) u79 79),(R u62 Z1519 62),(R u101 Z2311 101),Z3701⟩,⟨Z900,(R u37 (R u1 Z1672 1) 37),Z2484,Z3989⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4089,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1106 85),(R u37 Z1913 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R (R Z455 u89 89) u105 105),(R u57 Z1251 57),Z2054,Z3352⟩,⟨Z722,(R u15 Z1563 15),(R u106 Z2368 106),Z3824⟩,⟨Z946,Z1765,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4034 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,Z992,Z1813,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z179,Z4126,Z179,Z179⟩,(R u85 Z1166 85),(R u37 Z1972 37),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u76 Z541 76),(R (R Z1393 u89 89) u123 123),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3521⟩,⟨Z791,(R (R Z1627 u28 28) u160 160),(R u15 Z2402 15),Z3913⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4053,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1039,Z1857,Z2806⟩,⟨⟨(R Z296 u69 69),Z4148,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1198,Z2017,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z613 76),(R u62 Z1504 62),(R u76 Z2258 76),Z3645⟩,⟨(R u21 (R u1 Z836 1) 21),Z1649,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3955⟩⟩,⟨⟨⟨Z88,Z4073,Z88,Z88⟩,(R u85 Z1073 85),(R u101 Z1894 101),Z2849⟩,⟨Z401,Z1223,Z2042,(R (R Z3313 u124 124) u126 126)⟩,⟨Z674,Z1540,(R u62 Z2332 62),Z3746⟩,⟨Z906,(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3993⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4093,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1111 85),(R u101 Z1933 101),Z2902⟩,⟨(R (R Z481 u12 12) u42 42),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2058,Z3415⟩,⟨(R u15 Z728 15),(R u15 Z1570 15),Z2382,Z3868⟩,⟨Z959,Z1773,(R (R Z2641 u113 113) u123 123),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4038 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1819,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u76 Z184 76),Z4132,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1182,(R u101 Z1986 101),(R u57 Z3118 57)⟩,⟨(R u76 Z548 76),(R u76 Z1437 76),(R (R Z2196 u59 59) u171 171),Z3546⟩,⟨(R u76 Z814 76),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2414,Z3942⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4058,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1046 21),Z1866,Z2814⟩,⟨⟨(R u15 Z305 15),Z4154,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1202,Z2022,Z3247⟩,⟨(R u76 Z617 76),Z1511,(R u76 Z2267 76),Z3665⟩,⟨(R u85 (R u65 Z862 65) 85),Z1653,Z2465,Z3981⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4079,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1078 21),(R u101 Z1901 101),Z2858⟩,⟨Z405,Z1227,Z2046,Z3319⟩,⟨Z690,Z1554,Z2344,Z3773⟩,⟨(R Z932 u114 114),Z1728,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3999⟩⟩,⟨⟨⟨Z148,Z4101,Z148,Z148⟩,(R u21 Z1132 21),(R u101 Z1938 101),Z2907⟩,⟨(R u76 Z496 76),Z1341,(R u57 Z2080 57),Z3488⟩,⟨(R u15 Z736 15),Z1580,Z2387,Z3900⟩,⟨Z969,Z1783,(R Z2645 u123 123),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4025,(R u1 Z5 1),(R u1 Z5 1)⟩,Z982,Z1796,Z2692⟩,⟨⟨(R Z162 u12 12),Z4107,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1143 21),(R u37 Z1959 37),(R u57 Z2923 57)⟩,⟨(R u15 Z524 15),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u106 Z2161 106),Z3496⟩,⟨(R (R u15 Z749 15) u143 143),Z1592,(R u15 Z2392 15),Z3905⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4044 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1029,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u62 Z2768 62)⟩,⟨⟨Z258,Z4137,Z258,Z258⟩,Z1191,(R u101 Z1997 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u76 Z593 76),(R Z1470 u157 157),(R (R Z2220 u105 105) u123 123),Z3632⟩,⟨Z819,Z1638,(R Z2432 u79 79),Z3947⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4065,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1061 85),(R u37 Z1879 37),Z2830⟩,⟨(R (R Z352 u69 69) u79 79),Z1215,Z2028,(R (R Z3263 u123 123) u125 125)⟩,⟨Z650,(R u62 Z1516 62),(R u37 Z2291 37),Z3691⟩,⟨Z897,Z1658,Z2476,Z3986⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4086,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1103 85),(R u37 Z1908 37),Z2875⟩,⟨(R u65 Z434 65),(R u57 Z1242 57),Z2051,Z3327⟩,⟨Z718,Z1560,Z2359,Z3820⟩,⟨Z943,(R u106 Z1753 106),Z2607,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4029,(R u1 Z10 1),(R u1 Z10 1)⟩,Z988,Z1801,(R (R Z2699 u114 114) u124 124)⟩,⟨⟨(R u76 Z176 76),Z4113,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1157 85),(R u37 Z1969 37),(R u57 Z2927 57)⟩,⟨(R u15 Z530 15),(R (R Z1389 u89 89) u123 123),Z2181,Z3506⟩,⟨(R u15 Z785 15),(R Z1605 u79 79),Z2399,(R Z3910 u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4050,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1036,Z1847,Z2776⟩,⟨⟨Z286,(R Z4143 u114 114),Z286,Z286⟩,Z1195,Z2009,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u76 Z603 76),Z1500,(R u106 (R u76 Z2253 76) 106),Z3641⟩,⟨Z823,Z1644,Z2439,Z3952⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4070,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1066 85),(R u101 Z1890 101),Z2839⟩,⟨Z372,Z1220,Z2033,Z3310⟩,⟨(R (R Z668 u69 69) u79 79),(R u62 Z1520 62),(R u101 Z2317 101),Z3703⟩,⟨Z901,(R u37 (R u1 Z1677 1) 37),Z2485,Z3990⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4090,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1107 85),(R u37 Z1915 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z459,Z1293,Z2055,Z3357⟩,⟨Z723,(R u15 Z1565 15),Z2370,Z3825⟩,⟨Z954,Z1770,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4035 u90 90),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z995,Z1814,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u76 Z181 76),Z4127,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1168 85),(R u37 Z1974 37),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u76 Z542 76),Z1425,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3524⟩,⟨Z792,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2409,Z3914⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4055,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1040,Z1859,Z2811⟩,⟨⟨(R Z297 u69 69),Z4149,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1199,Z2018,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z614 76),Z1506,(R u106 Z2260 106),Z3649⟩,⟨(R u21 (R u1 Z842 1) 21),Z1650,(R (R Z2459 u64 64) u176 176),Z3956⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4074,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1895 101),Z2850⟩,⟨Z402,Z1224,Z2043,(R (R Z3316 u124 124) u126 126)⟩,⟨Z683,(R (R Z1548 u90 90) u126 126),Z2333,Z3749⟩,⟨Z908,Z1712,Z2511,Z3994⟩⟩,⟨⟨⟨Z139,Z4094,Z139,Z139⟩,Z1129,(R u101 Z1934 101),Z2903⟩,⟨(R u76 Z486 76),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2060,Z3417⟩,⟨(R u15 Z730 15),Z1571,Z2383,Z3896⟩,⟨Z962,Z1774,(R (R Z2642 u113 113) u123 123),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4040 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1825,Z2753⟩,⟨⟨(R u76 Z185 76),(R Z4133 u114 114),(R u76 Z185 76),(R u76 Z185 76)⟩,Z1187,(R u101 Z1987 101),(R u62 Z3166 62)⟩,⟨Z554,(R (R Z1442 u90 90) u124 124),Z2214,Z3547⟩,⟨(R u76 Z815 76),Z1633,Z2416,Z3943⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4059,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1049 21),Z1868,Z2815⟩,⟨⟨(R u15 Z309 15),Z4155,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1203,Z2023,(R (R Z3258 u123 123) u125 125)⟩,⟨Z618,Z1512,Z2276,Z3666⟩,⟨(R u85 (R u65 Z868 65) 85),Z1654,Z2469,Z3982⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4080,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1080 21),(R u101 (R Z1904 u69 69) 101),Z2859⟩,⟨Z406,Z1228,Z2047,Z3321⟩,⟨(R Z692 u142 142),(R u15 Z1556 15),(R u62 Z2345 62),Z3774⟩,⟨(R (R Z933 u90 90) u114 114),(R Z1734 u42 42),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4000⟩⟩,⟨⟨⟨Z151,Z4102,Z151,Z151⟩,(R u21 Z1133 21),(R u101 Z1939 101),Z2908⟩,⟨(R u106 (R u76 Z498 76) 106),Z1352,(R Z2086 u42 42),Z3489⟩,⟨(R u15 Z740 15),Z1583,Z2388,(R Z3901 u90 90)⟩,⟨Z970,Z1784,(R (R Z2646 u113 113) u123 123),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4026 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,Z983,Z1797,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨(R Z163 u12 12),Z4108,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1144 21),(R u37 Z1960 37),(R u57 Z2924 57)⟩,⟨(R u15 Z525 15),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u122 (R u106 Z2162 106) 122),Z3500⟩,⟨Z777,Z1597,Z2394,Z3906⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4045 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1030,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2769⟩,⟨⟨Z262,Z4140,Z262,Z262⟩,Z1192,(R u101 Z1998 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u76 Z596 76),(R u85 Z1475 85),(R (R Z2222 u105 105) u123 123),Z3635⟩,⟨(R u76 Z820 76),Z1639,(R Z2434 u79 79),Z3948⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4066,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1062 85),(R u37 Z1885 37),Z2832⟩,⟨Z353,Z1216,Z2029,Z3298⟩,⟨Z651,Z1517,(R Z2299 u173 173),Z3694⟩,⟨Z898,Z1659,Z2482,Z3987⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4087 u114 114),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1104 85),(R u37 Z1910 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z437 65),(R u57 Z1245 57),Z2052,Z3328⟩,⟨Z719,(R u15 Z1561 15),(R u106 Z2362 106),Z3821⟩,⟨Z944,(R u106 Z1756 106),Z2613,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4030,(R u1 Z11 1),(R u1 Z11 1)⟩,Z989,Z1808,Z2700⟩,⟨⟨Z177,Z4124,Z177,Z177⟩,(R u85 Z1158 85),(R u37 Z1970 37),(R u57 Z2928 57)⟩,⟨(R u15 Z531 15),(R (R Z1390 u89 89) u123 123),Z2183,Z3517⟩,⟨(R u15 Z786 15),Z1606,(R u15 Z2400 15),Z3911⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4051,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1037,Z1848,Z2795⟩,⟨⟨Z287,(R Z4144 u114 114),Z287,Z287⟩,Z1196,Z2011,Z3211⟩,⟨(R u76 Z611 76),Z1501,Z2254,Z3642⟩,⟨(R Z827 u79 79),Z1645,Z2450,(R Z3953 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4071 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1068 85),(R u101 Z1891 101),Z2840⟩,⟨(R Z375 u136 136),Z1221,Z2034,(R (R Z3311 u124 124) u126 126)⟩,⟨(R (R Z670 u69 69) u79 79),Z1521,(R (R Z2325 u105 105) u125 125),Z3704⟩,⟨Z903,(R u37 (R u1 Z1678 1) 37),Z2486,Z3991⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4091,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1108 85),(R Z1931 u166 166),Z2886⟩,⟨Z465,Z1296,Z2056,Z3384⟩,⟨(R u15 Z725 15),Z1566,(R u106 Z2373 106),Z3854⟩,⟨Z956,Z1771,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4036 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1001,Z1817,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u76 Z182 76),Z4128,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1170 85),(R Z1983 u167 167),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u76 Z546 76),(R u76 Z1426 76),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3525⟩,⟨Z793,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2411,Z3917⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4056,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1041,Z1860,Z2812⟩,⟨⟨(R Z298 u69 69),Z4150,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1200,Z2019,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z615 76),(R u62 Z1507 62),(R u106 (R u76 Z2262 76) 106),Z3661⟩,⟨(R u21 (R u1 Z847 1) 21),Z1651,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3957⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4075,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,(R u101 Z1896 101),Z2855⟩,⟨Z403,Z1225,Z2044,Z3317⟩,⟨Z684,(R (R Z1551 u90 90) u126 126),(R u62 Z2339 62),Z3756⟩,⟨Z921,Z1724,Z2548,Z3997⟩⟩,⟨⟨⟨Z141,Z4095,Z141,Z141⟩,(R u21 Z1130 21),(R u101 Z1936 101),Z2904⟩,⟨(R u106 (R u76 Z489 76) 106),(R (R Z1313 u58 58) u154 154),Z2061,Z3420⟩,⟨(R u15 Z731 15),(R u15 Z1572 15),Z2385,Z3898⟩,⟨Z967,Z1775,(R Z2643 u113 113),(R Z4017 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4041 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1831,(R u62 Z2764 62)⟩,⟨⟨(R u76 Z187 76),Z4134,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1188,(R u101 Z1988 101),(R u62 Z3167 62)⟩,⟨Z558,Z1447,(R (R Z2217 u105 105) u123 123),Z3548⟩,⟨(R u76 Z816 76),Z1634,Z2420,(R Z3944 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4060,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1052 21),Z1869,Z2823⟩,⟨⟨(R Z323 u5 5),Z4160,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1205,Z2024,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u15 Z621 15),(R u62 Z1513 62),(R u37 Z2278 37),Z3668⟩,⟨Z883,Z1655,Z2470,(R Z3983 u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4083,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1081 21),Z1905,Z2862⟩,⟨(R u1 Z408 1),Z1231,Z2048,Z3322⟩,⟨(R Z695 u142 142),Z1557,(R u62 Z2349 62),Z3810⟩,⟨(R (R Z934 u90 90) u114 114),(R Z1737 u42 42),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z4001 u114 114)⟩⟩,⟨⟨⟨Z154,Z4104,Z154,Z154⟩,(R u21 Z1140 21),(R u101 Z1940 101),Z2909⟩,⟨(R u106 (R u76 Z500 76) 106),Z1358,(R u122 (R u106 Z2155 106) 122),Z3491⟩,⟨(R u15 Z743 15),Z1584,(R u15 Z2389 15),Z3902⟩,⟨Z971,Z1785,Z2679,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4027,(R u1 Z7 1),(R u1 Z7 1)⟩,Z984,Z1799,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨(R u76 Z172 76),Z4109,(R u76 Z172 76),(R u76 Z172 76)⟩,(R Z1154 u151 151),(R u37 Z1961 37),(R u57 Z2925 57)⟩,⟨Z528,Z1373,(R u106 (R Z2165 u105 105) 106),Z3501⟩,⟨(R u15 Z780 15),(R Z1600 u79 79),(R u15 Z2395 15),Z3908⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4046 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1031,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u62 Z2770 62)⟩,⟨⟨Z284,(R Z4141 u114 114),Z284,Z284⟩,Z1193,(R u101 Z1999 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u76 Z597 76),(R u85 Z1481 85),(R u106 Z2250 106),Z3637⟩,⟨(R u76 Z821 76),Z1640,Z2435,Z3949⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4067,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1064 85),(R u37 (R Z1888 u5 5) 37),Z2837⟩,⟨Z363,Z1217,Z2030,Z3299⟩,⟨Z654,(R u62 Z1518 62),(R u101 Z2304 101),Z3697⟩,⟨Z899,(R u37 (R u1 Z1666 1) 37),Z2483,Z3988⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4088 u114 114),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1105 85),(R u37 Z1911 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z443 65),(R u57 Z1248 57),Z2053,Z3351⟩,⟨Z720,Z1562,(R u106 Z2366 106),Z3823⟩,⟨Z945,(R Z1761 u114 114),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4033,(R u1 Z15 1),(R u1 Z15 1)⟩,Z990,Z1811,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u76 Z178 76),(R Z4125 u114 114),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1159 85),(R u37 Z1971 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z532,(R (R Z1391 u89 89) u123 123),Z2185,Z3519⟩,⟨(R u15 Z787 15),Z1608,(R u15 Z2401 15),Z3912⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4052,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1038,Z1854,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z288,(R Z4147 u114 114),Z288,Z288⟩,Z1197,Z2016,Z3231⟩,⟨(R u76 Z612 76),Z1503,(R u76 Z2256 76),Z3644⟩,⟨Z830,Z1646,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3954⟩⟩,⟨⟨⟨Z87,Z4072,Z87,Z87⟩,(R u85 Z1069 85),(R u101 Z1892 101),Z2841⟩,⟨Z400,Z1222,Z2035,(R (R Z3312 u124 124) u126 126)⟩,⟨Z671,Z1529,Z2329,Z3742⟩,⟨Z904,(R u101 (R u65 Z1692 65) 101),Z2487,Z3992⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4092,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1109 85),(R u101 Z1932 101),Z2895⟩,⟨Z476,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2057,Z3412⟩,⟨(R u15 Z727 15),(R u15 Z1569 15),(R Z2379 u126 126),Z3866⟩,⟨Z957,Z1772,Z2626,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4037 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1818,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z183,Z4129,Z183,Z183⟩,Z1180,(R u101 Z1985 101),(R u57 Z3117 57)⟩,⟨(R u76 Z547 76),(R u76 Z1428 76),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3545⟩,⟨Z797,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2413,Z3941⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4057 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1045 21),Z1865,Z2813⟩,⟨⟨Z300,Z4153,Z300,Z300⟩,Z1201,Z2020,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z616 76),(R u62 Z1510 62),(R u106 (R u76 Z2264 76) 106),Z3663⟩,⟨(R u21 (R u1 Z849 1) 21),Z1652,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3960⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4078,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1077 21),(R u101 Z1898 101),Z2856⟩,⟨Z404,Z1226,Z2045,Z3318⟩,⟨Z687,Z1553,(R u62 Z2343 62),Z3769⟩,⟨(R (R Z931 u90 90) u114 114),Z1725,Z2560,Z3998⟩⟩,⟨⟨⟨Z147,Z4096,Z147,Z147⟩,(R u21 Z1131 21),(R u101 Z1937 101),Z2906⟩,⟨(R u106 Z492 106),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2076 57),Z3447⟩,⟨(R u15 Z734 15),(R u15 Z1573 15),(R u15 Z2386 15),Z3899⟩,⟨Z968,Z1782,(R (R Z2644 u113 113) u123 123),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4042 u90 90) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1018,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2765⟩,⟨⟨Z190,Z4135,Z190,Z190⟩,Z1189,(R u101 Z1995 101),(R u62 Z3168 62)⟩,⟨(R Z564 u79 79),(R u21 Z1449 21),(R Z2218 u105 105),Z3598⟩,⟨Z817,Z1636,Z2425,Z3945⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4061,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1870,Z2824⟩,⟨⟨Z333,Z4161,Z333,Z333⟩,Z1206,Z2025,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u15 Z622 15),Z1514,(R u37 Z2281 37),Z3670⟩,⟨Z894,Z1656,Z2471,(R Z3984 u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4084,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1083 21),(R u37 Z1906 37),Z2863⟩,⟨(R u1 Z415 1),Z1232,Z2049,Z3323⟩,⟨Z699,Z1558,(R Z2351 u42 42),Z3816⟩,⟨Z936,(R u106 Z1749 106),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4002 u114 114)⟩⟩,⟨⟨⟨Z157,Z4105,Z157,Z157⟩,(R u21 Z1141 21),Z1957,Z2910⟩,⟨(R u106 Z503 106),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u106 Z2158 106),Z3493⟩,⟨(R (R u15 Z745 15) u143 143),Z1586,Z2390,Z3903⟩,⟨Z972,Z1787,Z2680,Z4022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
