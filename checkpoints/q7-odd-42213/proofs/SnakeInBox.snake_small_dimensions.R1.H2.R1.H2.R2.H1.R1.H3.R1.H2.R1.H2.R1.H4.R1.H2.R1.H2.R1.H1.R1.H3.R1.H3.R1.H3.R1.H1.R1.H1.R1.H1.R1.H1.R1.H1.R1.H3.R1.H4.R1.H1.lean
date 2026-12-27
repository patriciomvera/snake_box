import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2707304 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1736788) (lf 57349) (lf 57349)) (lf 15369281669) (lf 181425459019852) (lf 132507057823917)) (node (lf 9887797121271134789636) (lf 16040452263) (lf 132505178546321) (lf 16712016089)) (node (lf 7822230218758660702340) (lf 33539064504349) (lf 122060556427418) (lf 3260715)) (node (lf 6936696433977169445004) (lf 55531042054213) (lf 9445746396616225063072) (lf 98966247473176))) (node (node (node (lf 13221568645) (lf 1867876) (lf 13221568645) (lf 13221568645)) (lf 11879637157) (lf 15906513101) (lf 13503584176538181550126)) (node (lf 114910844690577) (lf 12953460909) (lf 46734747664404) (lf 140754603065566)) (node (lf 5838659591) (lf 1564735) (lf 123709890928845) (lf 3227975)) (node (lf 423372451980984342) (lf 1026937276964839556) (lf 495453140528414790) (lf 117658213859356))) (node (node (lf 9597689991) (lf 1417261) (lf 16040730831) (lf 62129722499121)) (node (lf 15944596496403) (lf 33538661834773) (lf 122060220711062) (lf 1157564758855909568)) (node (lf 13745371906056) (lf 8523341871) (lf 69825364451415) (lf 3277149)) (node (lf 35736342732825) (lf 127007083520135) (lf 57731273498697) (lf 109963377180726))) (node (node (lf 9740205138888510980100) (lf 1433647) (lf 62127843385361) (lf 9445818463007429755056)) (node (lf 83417800140907063963435012) (lf 12752183446) (lf 123709622395033) (lf 3178773)) (node (lf 1269787) (lf 35738289045536) (lf 53332690051153) (lf 3219847)) (node (lf 123705863905425) (lf 468414498119122952) (lf 15638257865) (lf 136352327729216)))) (node (node (node (node (lf 1204357) (lf 126458199326806) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 14631420108) (lf 130307430383788)) (node (lf 95118293082253) (lf 1450033) (lf 5839167571) (lf 8255135803)) (node (lf 30238247673875) (lf 33538661785629) (lf 51133398294557) (lf 3211569)) (node (lf 8117414157133615890572) (lf 55531042021381) (lf 59930162520101) (lf 123155503644696))) (node (node (node (lf 13221666949) (lf 139653412798566) (lf 13221666949) (lf 13221666949)) (lf 1044931881714614408) (lf 13758931085) (lf 140203907735759)) (node (lf 7674638256168252850316) (lf 132504104607917) (lf 1761367) (lf 140203706269886)) (node (lf 118207768879251) (lf 35738356211759) (lf 1008927827197264028) (lf 3195211)) (node (lf 1318945) (lf 56630687899719) (lf 131407277777095) (lf 131951865233436))) (node (node (lf 11208351879) (lf 7315267629) (lf 16040845519) (lf 508966138500743216)) (node (lf 46731190509587) (lf 32988906012692) (lf 123709622509769) (lf 3162371)) (node (lf 84122774184073) (lf 140200686117047) (lf 6376054863) (lf 3342691)) (node (lf 53330676293661) (lf 963883583378350214) (lf 66528037642341) (lf 125356540198966))) (node (node (lf 110511187370119) (lf 4228243495) (lf 123709085573321) (lf 811091)) (node (lf 117108257235091) (lf 4228358203) (lf 9150593986187843240088) (lf 3195173)) (node (lf 102814874558611) (lf 141300197744801) (lf 53332622934096) (lf 85771570872336)) (node (lf 1008894837687255184) (lf 128107132035271) (lf 15638241481) (lf 117661166649416)))) (node (node (node (node (lf 1409359877) (lf 125359358771296) (lf 1409359877) (lf 1409359877)) (lf 12282355879) (lf 5436448781) (lf 62129856897071)) (node (lf 1171471) (lf 62126769446957) (lf 5839151123) (lf 69826438225983)) (node (lf 5838675991) (lf 106115557187741) (lf 51132995575837) (lf 3309885)) (node (lf 4228128791) (lf 117111747322053) (lf 468429893160960036) (lf 136349643374616))) (node (node (node (lf 1006706695) (lf 139654620758136) (lf 1006706695) (lf 1006706695)) (lf 385069) (lf 6376005711) (lf 131407143362735)) (node (lf 1543675923) (lf 132504104607889) (lf 51682885550102) (lf 141304358904033)) (node (lf 118209782145171) (lf 69823350956079) (lf 69825498701915) (lf 3342667)) (node (lf 6509830173) (lf 56630687883271) (lf 130857454854310) (lf 105565196386356))) (node (node (lf 1122313) (lf 11879686309) (lf 62127843434569) (lf 141303419363505)) (node (lf 46731190542357) (lf 1499191) (lf 119311441666201) (lf 3252619)) (node (lf 119307280490633) (lf 1144019871287689390) (lf 140202833862875) (lf 3342701)) (node (lf 53330676293649) (lf 1646665) (lf 132506789404901) (lf 139650191573046))) (node (node (lf 10268778629) (lf 7449600047) (lf 123709085556937) (lf 2040037)) (node (lf 99516339658901) (lf 4501284810151336230938) (lf 6241869907) (lf 3162407)) (node (lf 119859250946194) (lf 1153027620231151792) (lf 141302345490641) (lf 117657408552976)) (node (lf 55528894275589) (lf 119310502109321) (lf 16712016073) (lf 131954818023496)))) (node (node (node (node (lf 4630683653) (lf 1835104) (lf 4630683653) (lf 4630683653)) (lf 15503515783) (lf 6241755149) (lf 69826438291503)) (node (lf 44533509398543) (lf 12953460911) (lf 46734814781461) (lf 69826371108926)) (node (lf 3691175955) (lf 106115557073053) (lf 12839366271999003951132) (lf 3227973)) (node (lf 6375563287) (lf 125907571875973) (lf 61029942616135) (lf 100066027552796))) (node (node (lf 1543626759) (lf 1433773) (lf 7449862223) (lf 1144046262788145326)) (node (lf 10134659219) (lf 3557187603) (lf 122060287959238) (lf 141303956250817)) (node (lf 963870385950048390) (lf 8523341883) (lf 6510338135) (lf 3277139)) (node (lf 4362346513) (lf 118211393167559) (lf 130857387475110) (lf 126455917625396))) (node (node (lf 13745036271621) (lf 11611185293) (lf 62128917192781) (lf 9445818464107210014928)) (node (lf 29139004465157) (lf 34088551759894) (lf 123709622493337) (lf 3178761)) (node (lf 972865490711134356) (lf 35738221944865) (lf 140202699612375) (lf 3309935)) (node (lf 106113677893777) (lf 44535120453641) (lf 136905372803303) (lf 123158187999296))) (node (node (lf 110511187435657) (lf 11879702671) (lf 123709085556881) (lf 1876149)) (node (lf 99516339626117) (lf 104466222637210) (lf 4501428942933745877018) (lf 3326247)) (node (lf 51131384602653) (lf 1153027620096835744) (lf 8302034753247350751392) (lf 131951059927056)) (node (lf 11611185285) (lf 8560262138234951729288) (lf 62129722662957) (lf 117661971955796))))) (node (node (node (node (node (lf 155653) (lf 139652204838996) (lf 155653) (lf 155653)) (lf 99517413499013) (lf 1695949) (lf 132507057627309)) (node (lf 86321394720901) (lf 12819226767) (lf 132506252353681) (lf 140754200363224)) (node (lf 7822230220957683957892) (lf 35738221977645) (lf 1810525) (lf 3309867)) (node (lf 8117288054694580748428) (lf 46734143692805) (lf 6913040483) (lf 100065759117336))) (node (node (node (lf 10000375941) (lf 139653278580836) (lf 10000375941) (lf 10000375941)) (lf 11208532105) (lf 14027432077) (lf 140203907735783)) (node (lf 6493974569610265067656) (lf 11879686289) (lf 50583239688212) (lf 140754603065534)) (node (lf 5838921751) (lf 35738356244535) (lf 123709890928797) (lf 3293511)) (node (lf 423372451980984334) (lf 1630279) (lf 495453140528414758) (lf 123155772080156))) (node (node (lf 10134560903) (lf 3288703013) (lf 14027448463) (lf 508967238281003088)) (node (lf 29138736029715) (lf 29140480991253) (lf 123709622509781) (lf 1157564758855778496)) (node (lf 17593863946248) (lf 106115691405495) (lf 6376087639) (lf 3342685)) (node (lf 53328528777241) (lf 127008023109831) (lf 66528037642343) (lf 116560447045686))) (node (node (lf 84122371432583) (lf 3288719399) (lf 62128917192721) (lf 1007715)) (node (lf 83418980732527781374738436) (lf 12282282134) (lf 136904298930329) (lf 3293467)) (node (lf 1946378259) (lf 35738154827808) (lf 53332690051105) (lf 3309947)) (node (lf 123708011454617) (lf 468418346611163144) (lf 132506789388489) (lf 1572928)))) (node (node (node (node (lf 1204359) (lf 131955757547606) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 5436448837) (lf 1957999)) (node (lf 112710479126669) (lf 35737416622097) (lf 6107603027) (lf 1702429936633724986)) (node (lf 47830433718291) (lf 11658630518499585654812) (lf 53332555767885) (lf 3244337)) (node (lf 2214813719) (lf 11953868503918762827780) (lf 55531981545509) (lf 125354526933016))) (node (node (node (lf 13221798021) (lf 1966192) (lf 13221798021) (lf 13221798021)) (lf 127554490237064) (lf 14832738445) (lf 140203907735727)) (node (lf 7674638256168252850312) (lf 12953460881) (lf 51682885648454) (lf 141304358969585)) (node (lf 100615582834823) (lf 4362592311) (lf 995415378645057692) (lf 3244363)) (node (lf 2214830105) (lf 47833655336967) (lf 128108608413863) (lf 1277980))) (node (node (lf 11208417415) (lf 4094009381) (lf 16040714383) (lf 132507192107241)) (node (lf 46732801122323) (lf 29140413874196) (lf 136904298930391) (lf 3187075)) (node (lf 88520954929289) (lf 140200686117039) (lf 8523604055) (lf 3178861)) (node (lf 35736342700049) (lf 1035941177416278150) (lf 62129454227529) (lf 126456051843126))) (node (node (lf 13490004103) (lf 3154436111) (lf 132505178595529) (lf 811059)) (node (lf 99516339626131) (lf 4094124083) (lf 9150562459341049888920) (lf 3227941)) (node (lf 120407060603027) (lf 106115557105825) (lf 53332622934048) (lf 100065222246416)) (node (lf 1008911880453062800) (lf 119310502125705) (lf 136905372803273) (lf 123158724870216)))) (node (node (node (node (lf 2483101701) (lf 126458870415456) (lf 2483101701) (lf 2483101701)) (lf 15503581351) (lf 6241755205) (lf 69826572574799)) (node (lf 1140973575) (lf 62126769446929) (lf 12470404365078758055954) (lf 69827176546398)) (node (lf 30238247673863) (lf 103916399665309) (lf 12839366271999406669852) (lf 3326269)) (node (lf 6375612439) (lf 125907840344261) (lf 486445941139210276) (lf 1245208))) (node (node (node (lf 1543577607) (lf 2080894) (lf 1543577607) (lf 1543577607)) (lf 483373) (lf 7449747535) (lf 1144046262788341966)) (node (lf 5570207763) (lf 8855301943827497320592) (lf 122610110881991) (lf 141304358904001)) (node (lf 118209782145159) (lf 8523358271) (lf 6510338139) (lf 3178833)) (node (lf 2214797329) (lf 12027664488512367419398) (lf 1071984270166769830) (lf 109963242962996))) (node (node (lf 13745036271623) (lf 12685025453) (lf 62128917192783) (lf 132507191877809)) (node (lf 29138736029701) (lf 34088551858214) (lf 136903762043033) (lf 3293443)) (node (lf 119307817394313) (lf 1144019321196298414) (lf 123710025162959) (lf 3211631)) (node (lf 88521223381137) (lf 44535120453701) (lf 136904835916005) (lf 109964048269376))) (node (node (lf 110511187370117) (lf 4058562945784431820814) (lf 132505178579145) (lf 2040021)) (node (lf 117108525703317) (lf 12819341499) (lf 8255152219) (lf 3211559)) (node (lf 1286173) (lf 1153027620231151776) (lf 141302345490593) (lf 123154966773776)) (node (lf 1315079681447600132) (lf 8560262142083443769540) (lf 9150666052579048063176) (lf 136352864600136)))) (node (node (node (node (lf 4630814725) (lf 139653010145376) (lf 4630814725) (lf 4630814725)) (lf 127005875364007) (lf 3984911095072614285324) (lf 69826438094895)) (node (lf 1771031555610981269512) (lf 16174686383) (lf 51132995510293) (lf 141304358887647)) (node (lf 5838659603) (lf 103915996946589) (lf 123709890978005) (lf 3260741)) (node (lf 6375858199) (lf 117111747289221) (lf 57731273252903) (lf 105563585773596))) (node (node (lf 2617434119) (lf 1532077) (lf 4058707078566841466894) (lf 1144045712428351662)) (node (lf 10403111059) (lf 3959873587) (lf 999917878962077846) (lf 141303956119745)) (node (lf 1253401) (lf 4228309039) (lf 69825498701903) (lf 3342675)) (node (lf 6509830161) (lf 127007486189767) (lf 1908841) (lf 131953475846196))) (node (node (lf 40133852209157) (lf 15906218149) (lf 62127843418129) (lf 9445818464107210014896)) (node (lf 46731190509573) (lf 105015642742935) (lf 136903762026697) (lf 3211529)) (node (lf 972861642219094152) (lf 35738289143856) (lf 140202699579599) (lf 3342703)) (node (lf 123705863938193) (lf 57729259986953) (lf 132506789404873) (lf 125357211287616))) (node (node (lf 13490069641) (lf 16040468655) (lf 132505178579089) (lf 1745077)) (node (lf 117108525670533) (lf 1548349) (lf 14967087323) (lf 3162411)) (node (lf 3394345040695296950284) (lf 1613893) (lf 9445746397716005191840) (lf 1179664)) (node (lf 15369347237) (lf 8560262142083443769480) (lf 1639371844329504812) (lf 123159530176596))))) (node (node (node (node (node (lf 141838207991812) (lf 123159664394326) (lf 141838207991812) (lf 141838207991812)) (lf 1026919682631049348) (lf 1794253) (lf 131957302001836)) (node (lf 95117487743109) (lf 16040583343) (lf 8855446076609906966728) (lf 8523833435)) (node (lf 1237015) (lf 35738221977629) (lf 53332555817045) (lf 3326251)) (node (lf 8117414157133615939732) (lf 55531042086981) (lf 194620404039779) (lf 105563317338136))) (node (node (node (lf 13221601413) (lf 131956831289446) (lf 13221601413) (lf 13221601413)) (lf 96768164659336) (lf 14832738501) (lf 132507192058063)) (node (lf 7674566190327676371080) (lf 16174686381) (lf 14832804037) (lf 140754602934462)) (node (lf 47832446984199) (lf 4362592315) (lf 123709890863261) (lf 3342663)) (node (lf 423372451980951566) (lf 47834058006599) (lf 468430992672604198) (lf 125354795368476))) (node (node (lf 11208302727) (lf 4094042157) (lf 14966972615) (lf 508967238281003056)) (node (lf 46730922074131) (lf 33538661720085) (lf 119311441764553) (lf 1157564758318907584)) (node (lf 17593863929864) (lf 140200686117051) (lf 8523604059) (lf 3318163)) (node (lf 35736342732817) (lf 118211393151111) (lf 62129454243913) (lf 117659958689846))) (node (node (lf 9731907719) (lf 4228259887) (lf 101553310987325458780586000) (lf 1007699)) (node (lf 86321931657363) (lf 104465886920854) (lf 136903761928345) (lf 3326235)) (node (lf 3959660571) (lf 106115691421857) (lf 53332689952801) (lf 3342715)) (node (lf 123708011454609) (lf 468418346611146760) (lf 16175145189) (lf 139650862661696)))) (node (node (node (node (lf 9798992004) (lf 1753174) (lf 9798992004) (lf 9798992004)) (lf 1324087980348203014) (lf 6241787981) (lf 69826572574823)) (node (lf 918828892453732493) (lf 62126769446959) (lf 5704933395) (lf 2089087)) (node (lf 1677910023) (lf 11658617006051033448476) (lf 53332555767837) (lf 3309873)) (node (lf 4228128795) (lf 11953940561512800755716) (lf 486445941139456068) (lf 126454038577176))) (node (node (node (lf 7231862348606289805445) (lf 139654083887216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127555161342088) (lf 8707854109071898083468) (lf 140203773452495)) (node (lf 7674638256168252833928) (lf 16174817457) (lf 51682885648406) (lf 141304358969569)) (node (lf 118207768879239) (lf 69823350956087) (lf 1826911) (lf 3260747)) (node (lf 2214830097) (lf 56629748359175) (lf 131407143297191) (lf 139648446742556))) (node (node (lf 13355901063) (lf 7315234853) (lf 1712209) (lf 132507192107217)) (node (lf 15944596496389) (lf 32988905898004) (lf 123709622509721) (lf 3195139)) (node (lf 88520954912905) (lf 140200551866551) (lf 8523604047) (lf 3244397)) (node (lf 53328528744465) (lf 1035945575462789254) (lf 66527500738633) (lf 131953610063926))) (node (node (lf 84122371432581) (lf 7449468967) (lf 132506252353743) (lf 679987)) (node (lf 117108525670547) (lf 8254890043) (lf 9150593986187708924056) (lf 3309861)) (node (lf 102265051635858) (lf 141300197630113) (lf 53332622835744) (lf 105562780467216)) (node (lf 1351717) (lf 128106595147913) (lf 16712081641) (lf 125357748158536)))) (node (node (node (node (lf 4630585349) (lf 131956428636256) (lf 4630585349) (lf 4630585349)) (lf 12282290311) (lf 7315497029) (lf 69826572574767)) (node (lf 3154255887) (lf 11215908654132681342992) (lf 1744981) (lf 69827176546366)) (node (lf 47830433718279) (lf 106115557138605) (lf 12839366271999406604316) (lf 3350935)) (node (lf 6375858209) (lf 112713432342661) (lf 1062977070777794724) (lf 139648178307096))) (node (node (lf 2617319431) (lf 483375) (lf 6375989319) (lf 1144046262788341934)) (node (lf 5570224147) (lf 3691421747) (lf 119311441649815) (lf 141304358772929)) (node (lf 819738705199775878) (lf 4228341815) (lf 53332690001999) (lf 3211601)) (node (lf 4362346521) (lf 12027736546106405347334) (lf 127558852591782) (lf 123157382692916))) (node (node (lf 40133315338247) (lf 15906250925) (lf 53331750395977) (lf 141303419314385)) (node (lf 46730922074117) (lf 34088551858198) (lf 123709622493385) (lf 3326211)) (node (lf 720660063086346376) (lf 1581121) (lf 140202833862871) (lf 3244399)) (node (lf 106113677893785) (lf 57729259987013) (lf 128108608659657) (lf 116561118134336))) (node (node (lf 13490004101) (lf 11879702695) (lf 114912724066449) (lf 2039989)) (node (lf 99516071190661) (lf 12685107355) (lf 6241869851) (lf 3227943)) (node (lf 51131384569883) (lf 9445602264933595480224) (lf 141302345441489) (lf 125353990062096)) (node (lf 1315106069726666756) (lf 7969930299079227113608) (lf 1941613) (lf 1638472)))) (node (node (node (node (lf 10000343173) (lf 126459138850916) (lf 10000343173) (lf 10000343173)) (lf 127005875298439) (lf 14027432133) (lf 13503521126143398363182)) (node (lf 2951623176328392572936) (lf 106114751783057) (lf 50583239802948) (lf 141304358887615)) (node (lf 47832446984211) (lf 864795044787617948) (lf 123709890977949) (lf 3293509)) (node (lf 279240770828025870) (lf 954875284611965060) (lf 56631493189671) (lf 109961632350236))) (node (node (lf 4764917767) (lf 1532079) (lf 14027448519) (lf 1974385)) (node (lf 84672462880915) (lf 3691405331) (lf 122060287959190) (lf 141303419248833)) (node (lf 18143619768341) (lf 69823216672815) (lf 6510338127) (lf 3178845)) (node (lf 6510092321) (lf 127008023060679) (lf 62129454243941) (lf 1474612))) (node (node (lf 40133852274697) (lf 12684992653) (lf 62128917192777) (lf 9445818464107209818288)) (node (lf 46732801187861) (lf 104465886920854) (lf 119311307448473) (lf 3326217)) (node (lf 972865490711134344) (lf 35738289143840) (lf 1144036915530088654) (lf 3252619)) (node (lf 123708011454621) (lf 57729259970569) (lf 16175145191) (lf 126456722931776))) (node (node (lf 13490135177) (lf 12819226791) (lf 132506252353737) (lf 2039929)) (node (lf 6641530511650192507012) (lf 35738222026805) (lf 14832853147) (lf 3195179)) (node (lf 103914654638235) (lf 46734412161093) (lf 9445746397716005126304) (lf 139647641436176)) (node (lf 12148056197) (lf 8560262142083443753096) (lf 1639370194458083372) (lf 126458065109076))))) (node (node (node (node (node (lf 1106053) (lf 125358687682646) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 1794255) (lf 131957301805228)) (node (lf 112709673787525) (lf 16040452239) (lf 8855378520966094717072) (lf 8523833403)) (node (lf 1677910035) (lf 35738221912093) (lf 53332555816989) (lf 3178801)) (node (lf 8117414157133615939724) (lf 46734412128261) (lf 1876069) (lf 109961363914776))) (node (node (node (lf 11074183301) (lf 1884262) (lf 11074183301) (lf 11074183301)) (lf 127555161342116) (lf 15906480325) (lf 132507192058031)) (node (lf 7674638247921714299016) (lf 106114751766673) (lf 990910679573102740) (lf 1153061708313116862)) (node (lf 100615582834835) (lf 69823350956091) (lf 121510330736797) (lf 3162443)) (node (lf 423372451578298382) (lf 56630151028807) (lf 495453140528185382) (lf 126454307012636))) (node (node (lf 13355786375) (lf 3288702989) (lf 16040714439) (lf 508967238012370992)) (node (lf 29139004465171) (lf 32988906012708) (lf 119311441764505) (lf 1157561459784024256)) (node (lf 88520954929301) (lf 106115691372719) (lf 69825364418639) (lf 3309923)) (node (lf 53328528777233) (lf 127008023044231) (lf 66527500755017) (lf 123157516910646))) (node (node (lf 10268778631) (lf 7449485359) (lf 101553901283135817486237712) (lf 1007667)) (node (lf 99516071190675) (lf 1531963) (lf 9150593986187843240136) (lf 3178789)) (node (lf 10404369013426366930962) (lf 141300197744829) (lf 53332555735073) (lf 83572547584016)) (node (lf 864779649611399312) (lf 110514274869385) (lf 16712016101) (lf 116561655005256)))) (node (node (node (node (lf 1089541) (lf 139652339056726) (lf 1089541) (lf 1089541)) (lf 1324114368627269638) (lf 7315529805) (lf 62129856897103)) (node (lf 918828892453707908) (lf 35737416605713) (lf 6107619411) (lf 69827243663423)) (node (lf 3691192343) (lf 106115557187765) (lf 53332555702301) (lf 3277117)) (node (lf 2214780943) (lf 11953940565911115702276) (lf 486445941139456036) (lf 131951596797976))) (node (node (node (lf 1105927) (lf 2031736) (lf 1105927) (lf 1105927)) (lf 127555161325704) (lf 5436465223) (lf 140203773452463)) (node (lf 1204243) (lf 16174686353) (lf 47834259308566) (lf 141304358969537)) (node (lf 118209782161559) (lf 4362592303) (lf 53332690034775) (lf 3293515)) (node (lf 4362346525) (lf 56630687948871) (lf 130857454854342) (lf 100067638165556))) (node (node (lf 13356032135) (lf 7315365933) (lf 53331750412361) (lf 132507192074417)) (node (lf 29139004497941) (lf 103366241058964) (lf 136903762043081) (lf 3227907)) (node (lf 119307817394325) (lf 140200551833775) (lf 123710025195735) (lf 3309933)) (node (lf 53330676293657) (lf 1035945575865442438) (lf 66528037642313) (lf 1490998))) (node (node (lf 9731907717) (lf 4228243471) (lf 123709085573265) (lf 67076786634802)) (node (lf 86321931657349) (lf 8254906427) (lf 6376104027) (lf 3326245)) (node (lf 119859250954395) (lf 869299194305052832) (lf 53332488618016) (lf 109960827043856)) (node (lf 55528894341157) (lf 114912455598217) (lf 16175145161) (lf 126457259802696)))) (node (node (node (node (lf 2483200005) (lf 136354475212896) (lf 2483200005) (lf 2483200005)) (lf 15503646887) (lf 7315628109) (lf 69826438291535)) (node (lf 113261375774854) (lf 11216124826914795126800) (lf 51132995625029) (lf 69827176415294)) (node (lf 47832447000599) (lf 106115557138589) (lf 12839352759550854397980) (lf 3178821)) (node (lf 4228079639) (lf 117111478853765) (lf 1892455) (lf 98966515908636))) (node (node (lf 4764803079) (lf 163831125229612) (lf 7449731143) (lf 1080995317645164718)) (node (lf 3025491222364862709779) (lf 3959857203) (lf 122609976533143) (lf 141303956250849)) (node (lf 963853893275631750) (lf 69823216705591) (lf 69825498701911) (lf 3342673)) (node (lf 6509830169) (lf 12027736550504854511622) (lf 1071984270166769830) (lf 125356405981236))) (node (node (lf 40133852209159) (lf 12684992677) (lf 62127843418185) (lf 141303419314353)) (node (lf 46732801155093) (lf 30239925518358) (lf 136904298930389) (lf 3350935)) (node (lf 7969714099905612644488) (lf 35738356260897) (lf 140202833862863) (lf 3285391)) (node (lf 123705863938201) (lf 40136939708425) (lf 15638257893) (lf 117660629778496))) (node (node (lf 10268844169) (lf 12819243183) (lf 132506252353741) (lf 1876181)) (node (lf 117108257235077) (lf 12819325083) (lf 6376087635) (lf 3309863)) (node (lf 51129505521685) (lf 1153027620231053472) (lf 9445746397716005191888) (lf 126453501706256)) (node (lf 12148121765) (lf 8560226109437932765320) (lf 62129722662989) (lf 139651399532616)))) (node (node (node (node (lf 11074084997) (lf 131956697071716) (lf 11074084997) (lf 11074084997)) (lf 1035927981531652230) (lf 14832771277) (lf 13503584177088541343790)) (node (lf 2951695242168969052168) (lf 132504104607919) (lf 50583239802900) (lf 141304358756543)) (node (lf 3691175943) (lf 851282596235411612) (lf 121510733455517) (lf 3211591)) (node (lf 423355958903881742) (lf 1026932878649892996) (lf 61029808136231) (lf 116558702215196))) (node (node (lf 4765048839) (lf 12483674284) (lf 14966989007) (lf 62129856716849)) (node (lf 1220629) (lf 1482805) (lf 118761685827734) (lf 1157564758855909600)) (node (lf 17593863946260) (lf 8523341879) (lf 8523620447) (lf 3244381)) (node (lf 18143888220177) (lf 118210990497927) (lf 66527500755045) (lf 105565330604086))) (node (node (lf 9739988966106397196292) (lf 15906349229) (lf 53331750363153) (lf 9445818464106941382832)) (node (lf 46732801122309) (lf 12752183462) (lf 136904298930377) (lf 3293453)) (node (lf 972865490711117960) (lf 292768064666468384) (lf 1843297) (lf 3187075)) (node (lf 106113677861009) (lf 468418346611163204) (lf 16712016103) (lf 131954281152576))) (node (node (lf 7379382255801213173892) (lf 11745419407) (lf 123709085524113) (lf 17249018089)) (node (lf 7822122132367603810436) (lf 35738222026781) (lf 14967070875) (lf 3244331)) (node (lf 103914386137229) (lf 55530505183301) (lf 9445746397715736690848) (lf 85772107743256)) (node (lf 15369412773) (lf 745549) (lf 132507057823949) (lf 131955623329876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20d60d7832b06b9 0x12aa41bc3a90955 0xb3a41cc3af0a6a 0x80e07c82030636) (w 0x20ee07c81fd059d 0x8fa41ec4890959 0x1a5a1a2c3450696 0x14e4258483f8cca)) (q (w 0x210e06b82c89083 0x156c25c4845856a 0x212606b813e908f 0x1b2c425c6e703e9) (w 0x4fa426c0050d92 0x183434a484f822e 0x62417a817090a3 0x199c16a41838306))) (q (q (w 0x19b425648538d2e 0x215e15a82d490ab 0x48c25748598246 0x12b242ec48910b7) (w 0x217e24481230a96 0x21862a983b90975 0x20ba431c1111081 0x1aec3f148658cea)) (q (w 0x160c2d048679032 0x139427187ea90d3 0x205c27087f290d7 0x137c3c447f390d6) (w 0x1fce3f987910f0e 0x20cc40bc6af0fc5 0x21b63b0872890d7 0x15ea437c4890955)))) (q (q (q (w 0x170c32348718d6a 0x1fac268880490e7 0x133427087e890eb 0x19a4255487590ea) (w 0x21e6435882e90ef 0x164243dc5f10d05 0x17a43ed487d8cd2 0x85c2da487f8fa6)) (q (w 0x220e1de85b49103 0x1a4a442c3bd097d 0x122425048878cca 0x1f4c27087d89113) (w 0x22361df84ba9117 0x2042447c32d0d2d 0x17ac34148918b7e 0x2256150823e9127))) (q (q (w 0xb4a44bc2b50595 0x129a135c26f04d6 0xc841b0426f8722 0x226e33a87bc9133) (w 0x1cba44ec6630b21 0x8dc20087030e8a 0x228610a82e2913f 0x32451c2ad06e1)) (q (w 0x7dc16748a5877e 0x22a619082e0914f 0x1c1611b86d70e09 0xb82455c3bf097d) (w 0x85416e48ad8692 0x22c63068698915f 0x22ce1fc841d07f5 0x129a45ac251047d))))) (q (q (q (q (w 0x22de1c8852701da 0x8fa45cc21105b9 0x78c3d848bb869a 0x7543ec47b18f6a) (w 0x153c44648bd83ae 0x22fe3428696911b 0x1282460c36905c1 0x1c0c11b48c38cda)) (q (w 0xbcc13e83528e07 0x231e223863a918b 0xb8a464c6bd0cbd 0x109420448cb842e) (w 0x15fc2c0844509f6 0x5ae0b58500884b 0xb2a27dc60b0d31 0xa9411748cd8cce))) (q (q (w 0x234641f84ac919f 0x8b2469c5370ad9 0x235e2f788d5855a 0x57246cc52704dd) (w 0xcb416948db80f2 0x41405f815a91bb 0x2386077815e91bf 0x1d4a471c66d0591)) (q (w 0x21b630e840110da 0x1b3a472c33306c1 0x1437f88e78eba 0x95412d822e91d3) (w 0x1caa303c60711d7 0x239e200800511ce 0x1caa476c2b5058d 0x14dc25548ef8eba)))) (q (q (q (w 0x23ce037822e91e3 0xb4a47ac53f0ad9 0xad416948f78cd6 0x9fe13f809691f3) (w 0x163236ac6d70da9 0x23e236bc49d0cd2 0x37424f48fb865a 0x7b416548fd8a1a)) (q (w 0x24061a1837291ff 0x12ce35084b30d05 0x240e3ed83810fa5 0x1962482c45d0add) (w 0x1824483c65f04aa 0x45c25849098cb2 0x243608281429217 0x1272487c4630ad9))) (q (q (w 0x3443cb49118702 0x1b4436780048f2f 0x1b46244849e8d9f 0x196c32f84210c11) (w 0x2456082813e9227 0x245e3e483810f81 0x8da48cc0d7112d 0x11741ef48e991d2)) (q (w 0x1bfe37f82369237 0x8fa395c72b0801 0xc4c11f430f861e 0x172c1ef43138636) (w 0x1aac415491d8702 0x2472490c833123f 0x4fa491c92108ba 0x230c1654925821e)))))) (q (q (q (q (q (w 0x24a606b82ca924f 0x1e5a495c10f1091 0x25c053479781ae 0x24be333888e925b) (w 0x1dba498c1b71255 0x1e6a499c45d08c6 0x1a5a49ac1cf0386 0x1b2400249378cce)) (q (w 0x19c441046c98d96 0x1f3c498889a8d97 0x127a49cc793042e 0x24f63d5893b8a1a) (w 0x15aa49fc50d0ad5 0x45c25749418386 0x25161a486a29287 0xb5a4a3c1050961))) (q (q (w 0xcac16c4949821e 0x253624488f09297 0x5124a7c50d0f31 0xad416b495180b6) (w 0x2556069814492a7 0x2b249cc9391001 0x218a4abc0890546 0x14e42b649598746)) (q (w 0x257608282e092b7 0x121249cc6731271 0x74c05180ab0116 0x37428686d092bf) (w 0x258e28687aa92c3 0x20ca4b2c32b11f1 0xf2422286a1129a 0x13c1d1868309ca)))) (q (q (q (w 0x203449c85ad0b56 0x1a0a4b3c6731002 0x134c341496989ca 0x24e42d5896712d7) (w 0x1ae447d87e29273 0x259e103845d1056 0x20aa4b6c20711f5 0x25b43f186b9123a)) (q (w 0x20043fa83a312ce 0x1f3c33888210ce6 0xe8c1de87f51246 0x19cc40086711042) (w 0x248e49c889b042e 0x12243e783a310b5 0x2004491880d10b7 0x57a491c2170ce6))) (q (q (w 0x259e272893980fa 0xc3a4b6c1bd0ad5 0x14fc2b5430f862a 0x25c6271868292df) (w 0x11141e449739036 0x1a0c25984e50d42 0x250a4b9c04f12e6 0x242c3e349758912)) (q (w 0x137c3f98805042e 0x14b422283c907a2 0x19f434184b30d42 0x16b42d5804f0746) (w 0x25d440144b39246 0x1a0c26584d7101e 0x1e5440d87d10746 0x16b449189730966))))) (q (q (q (q (w 0x129a259c2170b56 0x10f42bc44d786f6 0x20cc35688188b57 0x1a5a259c9230966) (w 0x163a3f9c54b0666 0x108432d480f8cd6 0x152c25844218cbe 0x19a42d049738752)) (q (w 0xc3a4bcc4af12ef 0x25ee1bb8373053a 0xdcc1bc82a70689 0x25fe23083e292fb) (w 0xd424c0c60d0d25 0x4da4c1c2390476 0x12e24c2c009000e 0xc4411f49878aa6))) (q (q (w 0x26261bb837304a6 0x12fa4c5c54f0971 0x944167498d8262 0x1554352498f86f2) (w 0xc6411f49918692 0x13c17143118622 0x14ac2bb4993809a 0x265622386388a57)) (q (w 0x265e30b8619113d 0x5724ccc6690b49 0xa7c1bb499b808a 0xde41a38310933b) (w 0xc44480499f86ee 0x267c154829f047e 0x268633185a09203 0x15fa4d1c4710b01)))) (q (q (q (w 0x154c2bf49a588da 0x14742bd49a788da 0x1cc47049a98a9e 0x24c04a88e89357) (w 0x6840d2816502c6 0xe8c2dc4093835a 0x152c41940958c16 0x4141714163901a)) (q (w 0x57400e815882cb 0x6962ec86828343 0x16d20d6c27506ed 0x86c16f45b98746) (w 0x26b61d484b08437 0xb7a4d7c343047d 0x130c25e49b18692 0x7400f82ce9367))) (q (q (w 0x264635a8990936b 0x22d24dbc3a9095d 0x11c2da48b584ee 0x26ee23083e49373) (w 0xd141bb827b0d45 0x178c23e865e937b 0x1b5636a8004937f 0x20324e0c5550975)) (q (w 0x4140978163107a 0x22ee1a788ba9387 0xb7a18ec23d0639 0x9f417149c58502) (w 0x160c2d149c785c2 0x272e2aa84bc9393 0x4e600480070271 0x81c4e6c32105b9))))))) (q (q (q (q (q (q (w 0x19124e8c699139f 0x182c35449d38c1a 0x275e19082de93ab 0xb824ecc27505b9) (w 0x160c2d249db9176 0xfea4efc3a913bb 0x28a4f0c47d0bb6 0x3fa4f1c0450092)) (q (w 0xc7a07fc00b000e 0xdda4f2c239047a 0x1a824ecc34713b2 0x137c44949e78b52) (w 0x1004477871893d3 0x48c3e74719871a 0xc54154837891df 0x1fd41c0882093d7))) (q (q (w 0x9fe024827e93db 0x27a2430c4c910c1 0x17044ef49e98d6e 0x25ce088897293bf) (w 0x124a5c1231295 0x1b3400246d38da6 0x1b3637d8236800b 0x8da37dc6fd046d)) (q (w 0x1c9c20042378e02 0x1c0639484008dfb 0x1002393c72d0801 0x1cc420047298e5e) (w 0x1cb639c84928803 0x1612249c73b0925 0x1d1c2c2472f8e92 0x1cc63b2868a8b0b)))) (q (q (q (w 0x1bc2345c7630d15 0x1d7c36646f18ebe 0x1bf63af86fc8d9b 0x12374c7610dd1) (w 0x1d8437d40058ec2 0x1c063b087008df7 0x1bd2375c75d0dd5 0x1d7439046f58eba)) (q (w 0x1c6e3ab871a8e43 0x1c9a11bc757046d 0x1d1436f47278eae 0x1b8e3a286e28dbf) (w 0x1c8a38ec7450e39 0x1d1436947238e8a 0x1ca63a287288da7 0x1b92377c7150ddd))) (q (q (w 0x1c5437c46e58e2a 0x1b7638a86dc8df3 0xb2a389c7150e25 0xc143d547158cd6) (w 0xae415b88e88e73 0x11f41cc83fc8e77 0x49c00647458bc6 0xb523a4c12b0e8f)) (q (w 0x10223abc32b0246 0x27223aec5510aae 0xaca3afc60d13a2 0x944102476184ee) (w 0xcfc42c47638456 0x274615a82c88ecb 0xd8a4f7c33306b9 0x37425049f1860a))))) (q (q (q (q (w 0x27d62f783fa93e7 0xc144f749f788fa 0x92420a889e93f3 0x1b3a4fdc58f0b22) (w 0x12b425884910756 0x27fe15a875693fb 0x32500c29306c1 0x17244164a038256)) (q (w 0x173c3f64a059046 0x17343e04a078b92 0x17244154a098f92 0x17244124a0b9042) (w 0x17343fa4a0d8b7e 0xd3445a4a0f9042 0x1774116822b05be 0x85c2d84a11842e))) (q (q (w 0x28561a583769427 0xdcc14e82a7135d 0x278c17149af86f2 0x73c48249e38266) (w 0x123424588e6942f 0x286e22e83e49433 0x19a416781ed0b21 0x2876251849d017e)) (q (w 0x8fa50fc8c30591 0x1b3a510c2a7053a 0x14c445f4a238212 0x114c22c8400944b) (w 0x28a62fb8642944f 0x214a515c5330ad5 0xb52516c33f021e 0x28be08482bd857a)))) (q (q (q (w 0x15aa518c5050939 0x28d62828a338a62 0x4fa515c5051455 0xb5251bc0c5020e) (w 0x8dc3874a398cda 0x28ca387c30d046f 0x14fc34c4a338a0e 0xee44234a3b867e)) (q (w 0x28fe06086d2947b 0x29062c1860d0b41 0x12f2521c66705a5 0x11642b74a45820a) (w 0x292619c8696948f 0xb52511c1131445 0x941cf4a4b821e 0x99c34a40258852))) (q (q (w 0x99c34c4a4d84ca 0x1d2c2fd4a4f84ca 0x924207874b8dfa 0x294e124874a94a3) (w 0x9941318a431499 0x119c37e87329487 0x29561de84b88e67 0x12f252bc2490bf5)) (q (w 0xd243524a59898a 0x3252ec6b314b7 0xb6252fc1330262 0x1692530c26504c6) (w 0x98c4e44a63807a 0x160c2c74a6584ce 0x128c1c28a1894cf 0x10e42d04a69893e)))))) (q (q (q (q (q (w 0xc5c3d54a6b886a 0x298e01d8a6294db 0x295a385c6cf0e15 0x188c32f4a6f881e) (w 0x29ce2c1858c94e3 0x145a53ac44f0e55 0x1b3c3a080c50182 0x294a060c72b0e4e)) (q (w 0x1c143a84a53882e 0x1a1c34b4a5794ae 0x1acc4194a77864e 0xb3a53cc82b0fc6) (w 0x105c2c64a7b94da 0x29fe33d880094fb 0x298a540c3bd0b5d 0xac0064a838b06))) (q (q (w 0x2a1e22f83e4950b 0x1b1a544c40b0939 0x2a2e35286a90c46 0x16da546c4c51109) (w 0xc8434b4a8f8c46 0x2a4e29684ba9523 0x1b5a54ac1ed0b25 0x2a4a54bc40b081e)) (q (w 0x1d5430e4a938746 0x2a6e19783609533 0x1a8254ec6870d29 0x17d43304a9f8c52) (w 0x2a8631185b08beb 0x188c2d74aa38bb6 0x2a9e09984be954b 0x22ec3524aa9877e)))) (q (q (q (w 0x2ab653b889e9557 0x5ea557c48b0939 0x24bc16a417b8822 0x24be1a286a48823) (w 0xd143514ab18d66 0x1082559c6b30552 0x188c55985db0c46 0x131452a4ab58d66)) (q (w 0x2ae61d184ba956f 0x15aa55dc3bd07f5 0x14fc4194abd8862 0x2b0631186a0957f) (w 0x2b0e29d85310e51 0x2b1629d85310e55 0x1302518c48b1461 0x2b260828ac78746))) (q (q (w 0x1632565c3b90811 0xe541fe4acd8816 0x22cc1d083f8959f 0x1046196841095a3) (w 0x2b4e1fd802107e5 0x18da56ac3a107e5 0x2b5e35286a1050a 0x272256cc04307e9)) (q (w 0x4cc25d4adb8c16 0x18a44844add877e 0x2b86045818895bf 0x1a62571c62b0d45) (w 0x2b9e29f8ae58666 0x2a1a574c4410c71 0x10d42b64a8780ba 0x2a6a575c44f07be))))) (q (q (q (q (w 0x29941b04aed8516 0x5c37581f295df 0x43c19582d495e3 0x29ae535856c95e7) (w 0x15ba57ac03f0765 0x8241694abd957a 0x82c16b4af78652 0x1bfc3698a2315f3)) (q (w 0x10bc2d04afb8e06 0x29ae5358afd8866 0x2bfe032806f0019 0xd8a577c32f15dd) (w 0x14f42b64b01851e 0x2c1610882de9607 0x7ca583c5590971 0x3542514b09849a))) (q (q (w 0x12cc2d84b0b8712 0xf2a586c68d0b5e 0x2c462d48b0f888e 0x13422284b70791) (w 0x2c5635c86829627 0x15b226dc4db1125 0x72449f489388be 0x2c663328836962f)) (q (w 0x1a8a58dc10505b9 0xc544c74b1d8c6e 0x26224c7c6b5068a 0x276635a834913b2) (w 0xf82559c6231565 0x11c1e54b1f8702 0x12f425f85531643 0x26e602289b89647)))) (q (q (q (w 0x56a592c5ff0cc1 0x12f2022c2e3008a 0x11742b64b27825e 0x2cae09784be9653) (w 0xc42596c6ab0d05 0xf2a4dec319137a 0x12fc25e8b2f888a 0xccc29f88b09663)) (q (w 0x2cd61a283729667 0x14e441e4b3793d6 0x2cee091883c9673 0x2cf60ac804302bd) (w 0x1c5e36487170719 0x2cfe0d8853f1651 0x20da5a0c31906dd 0x248c2d849999332))) (q (q (w 0x6f44ad49238b5e 0x3bc03681549687 0x271614289c4968b 0x248a5a3c4490c6d) (w 0x184c34945d38ba6 0x2d2e126874a9693 0x2d3608581150da9 0x1a925a7c3810b21)) (q (w 0x1744dd4b518d5e 0x2d4e23e86609377 0x128a4bfc05d12fd 0x16f42c74b558702) (w 0x13dc24f4b578b06 0xbdc45a4b5989de 0x12f245ac37906e6 0x1c44704b5b826a)))))))) (q (q (q (q (q (q (q (w 0x2d7e0db813e96bb 0x33c09f4b61821e 0x4fa5b2c1c316c7 0x14342514b67839e) (w 0x2c5a5b5c0d116d3 0x6ec4874b6d8a6e 0x11f4264857696df 0x3ec1cb84a696e3)) (q (w 0x2dd626684bc96e7 0x4145bbc32b10ad 0x2dee0ff82ce96f3 0x1a9a2d5c5530b55) (w 0xb225bec6290aae 0x1f40ad4b7f81ba 0x22d645a82ce9703 0x2bca56acad315a9))) (q (q (w 0x11bc2bf4af3856a 0x12f422284be88df 0x2e160f181589707 0x15aa5c3c2b51495) (w 0x1aec3414b89836e 0xcfc5c34b8b89c6 0x12e402684bc971b 0x2e4627f8170971f)) (q (w 0x2e4e19581bd06c1 0x16d402584cb097d 0x12c25f4b95878e 0x2e6602e8142972f) (w 0x243a5cdc3050591 0xe4c1fa490f839a 0xc5c0c24b9d88e2 0x6d41ae4b9f83ba)))) (q (q (q (w 0x10225d1c32b1743 0x1d12430c861111a 0x2e74430474580e6 0x2186034812d077e) (w 0xd6a446c05102ad 0x1f41fd4b9d865a 0x16de1de85b6974b 0xad45d3c32d05a9)) (q (w 0x2eae2f686829753 0x25ba5d6c08b0159 0x11ac32f4baf8386 0x2ece0e4835c9763) (w 0x6125dac3cb0971 0xd725dbc1d501e2 0x11f41fe4bb9837a 0x2ef610b822a9777))) (q (q (w 0x112034c06902b9 0x2fc0aa40458256 0x2f06136861e977f 0x1692548ca9105b9) (w 0x4bc1704bc3840e 0x2f1e03e83fc978b 0x2f26010802902b5 0x15e25e5c0471655)) (q (w 0x6bc4fc4bcd8a5a 0x2f4603e815c979f 0x15543504bd389c2 0x17ee12685fa97ab) (w 0xe825ebc0750455 0x2f661f98ad3084e 0x1ac4201846d15bd 0x2f6e42a82d695bf))))) (q (q (q (q (w 0x2f7607280ef0019 0x22525efc27b0c71 0x122425748958532 0x111c02383ce97c3) (w 0x227a5f1c3f307fa 0x8325f2c337067a 0x2f9e2d085a504da 0x2fa606580df0da9)) (q (w 0x11a623484710811 0x2fae2e385cf1049 0x2fb608b885505a9 0x8925f7c1ab16c5) (w 0xb225f8c027003a 0x6ec2b6473b8e76 0x4442564bf388be 0x175c4404bf58912))) (q (q (w 0xa1c225863697ef 0x1ad44de837297f3 0xfc2574bfb8692 0x23425fec12505ae) (w 0x26da5ffc54b0666 0x85c16f4c018912 0x301612982249807 0xf2a603c3471609)) (q (w 0x4cc4504c098aa6 0x85409582e29817 0x303e1a388b8981b 0x4da608c11117fd) (w 0xb7c17c82150176 0x30560d7835c9827 0x305e354852d0959 0x572443c8870959)))) (q (q (q (w 0x1c9c3964c199796 0x306e0fb82268e5b 0x3076305852d0d4d 0xdda60fc52d1301) (w 0x188c4894c2183c6 0x6fc0a24c238d66 0xc3c1a2899c984b 0xf224cecb3713d6)) (q (w 0x5524f5c5b1088e 0x2ec259bc12b00ce 0x7e41174bb18c52 0x30a60db856c984f) (w 0x24e2615c6231619 0x41459c493989c2 0x55403e84e6985b 0x142c5234c2f82b2))) (q (q (w 0x30c603e8156948f 0x145a21fc43f0b01 0x17646154c33881a 0x30d626586829857) (w 0x221261bc07102bd 0x110431d4c398252 0x221261dc65b0cc2 0x19dc0124c3d89a2)) (q (w 0xbec012c189094e 0x12f434f82e0987f 0x29ba621c12f1883 0x134461c4a6f8c82) (w 0x27762df89dc9873 0x2a0a622c5bf1391 0x13843a24a838b7e 0x2ede18b8bb68e8b)))))) (q (q (q (q (q (w 0x299a520c5bd1481 0x19045284a678b7e 0x29460058b308c83 0x2182576c1b915d9) (w 0x1acc4ce486189a2 0x2fee0ea8bfa933b 0x2a5a4ecc1dd13b1 0x14dc41b4a97881a)) (q (w 0xfe40148ad0988f 0x312e05c84be9893 0x3136282850b0801 0xb2a066c0cd147d) (w 0x2fa46264a3f83e2 0x12ba627c9110942 0x31461d484910216 0x15ec2be847d09d5))) (q (q (w 0x1c2e385829689d7 0x314e17482eb05a5 0x99c13288f70b45 0x160c1d485a091ef) (w 0x315e08b814098ab 0x316623e84d50aed 0x160262dc10b0959 0x11f426a852303ba)) (q (w 0x8541154c5d8d7a 0x4a40064c5f80ce 0x1c0814c61825a 0xebc4734c638016) (w 0x319e2fb858c98cb 0x1882634c66906fe 0x1b84070462184da 0x39c0ac40e18d92)))) (q (q (q (w 0x78c0af4c6b8252 0xa041124c6d89b2 0x31c60d88b2898df 0x281c40f85cd0fe1) (w 0x152c19f88d0940f 0x6ec3b448d18246 0x117c3f84c738362 0x17ec2c64c7588c6)) (q (w 0x15ea2fdc6690b22 0x1554260443f887e 0x98c136864698ef 0x2d263328b4898f3) (w 0x2c0263dc2171361 0x13c25d4b018396 0x17e444f4c7d8096 0x31fe2c8858f082a))) (q (q (w 0x1a4a640c3bd1315 0x221a641c6850a82 0x12b2642c1110a96 0xed2643c1110a86) (w 0x354644c6d50e4a 0x28dc0a1813f006e 0x3541c384a09917 0xed438f8701000a)) (q (w 0x65416c8a2f007e 0x20f42a189431916 0xf7a645c1110912 0xadc4214c8d8b9a) (w 0x4440da81429087 0x15b4206856a991f 0x2e861998ba09923 0x324e03382150459))))) (q (q (q (q (w 0x325636986f7041d 0x325e3e485bf0f95 0x30cc64cc7270e81 0x326e2ea8a809867) (w 0x227a64ec3331771 0x324464fc733051e 0x175c2d84ca18ada 0x117c3bd4ca3842e)) (q (w 0x2fa42004ca58fea 0x18342de85a2994f 0x1b2436c4ca98b06 0x1dc0ae4cab80c2) (w 0x1bfc37a820c995b 0x32c622e8646995f 0xf7a659c06702b9 0xdd265ac44f074a))) (q (q (w 0x4c425e437583b2 0x8b400f8226996f 0x78c26685809973 0xb2400b884c9977) (w 0x2140514cbd858e 0x12aa510c06d1442 0x1cba65fc547074a 0x33061d483ab17d2)) (q (w 0x330e0da8111027d 0x331610c83c70b69 0x1caa663c0b101c1 0x1aa2664c5350a5e) (w 0xc145bf4ccb9176 0x33361be88e696ff 0xe5c07b84dd094d 0x129c00e83f4999f)))) (q (q (q (w 0x45c16a4cd1872e 0x81c2d84cd3856a 0x335e2e885b099ab 0x33662d8804f0b5d) (w 0x336e39587210769 0x57a66ec12f05c5 0x15ba66fc15d0172 0x14342b74ce188c6)) (q (w 0x339606b814099c7 0x1a8a55ccab90b4d 0x3dc6364ce78d5e 0x33ae07b815e99d3) (w 0x251a676c11717b5 0x250a4a3c2e50746 0x552677c2d70cda 0x4742564cf181de))) (q (q (w 0x266e025899a99e7 0x33d609480e902b5 0x3267bc12f02b9 0x2f740ab4cf981ca) (w 0x6d44724cfb83a6 0x33fe21888e699fb 0x81c169c93705a5 0x45c51c89429a03)) (q (w 0x340e281849c9473 0x163a682c2c50945 0x330a683c24b049e 0xc0c3824d0981ae) (w 0x20fc41b4d0b85fa 0x1c40fe822a9a1b 0x34465c78bb49a1f 0x266258dc3211635))))))) (q (q (q (q (q (q (w 0x73c1b049998752 0x345637586fe9a27 0x2e5a68bc3a910dd 0x13c1e54b97809e) (w 0x245648a82e09a33 0xd8a68dc611113d 0x1b4c37b4d1d837a 0x35c50f4d1f97ce)) (q (w 0x17e42fb889e9a43 0x18e031815c9a47 0x1282692c34912b9 0x34a606b8d278702) (w 0x242a695c0c315f5 0x2c242c6490b8a6e 0x30c4734b098b22 0x35c1c08a1e9a5b))) (q (q (w 0x34c600b85909a5f 0x11541bf8a7d0add 0x34d61938a9c9a67 0xf2269bc47f0af1) (w 0xa441ad4d39809a 0x34f63068c849a77 0x34fe32382490c85 0x15ba6a0c37b1111)) (q (w 0xd46774d438a16 0x1b526a2c117006e 0x6cc0304d47807e 0x1bca030c4010dba) (w 0x103432446dd8df6 0x10c421a83de9a93 0x1b7636e820e9a97 0xc9e19883270e05)))) (q (q (q (w 0x1042198c9a110a1 0x1652428c54b0246 0x169a1f3c3ed07ce 0x30ba6a6c2dd040e) (w 0x198c2d14d4f81e2 0x354e30689811aa3 0x33c26aac433113d 0x21543ab4d5780e2)) (q (w 0x191a42ac5390246 0x48c59c4d5984e2 0x356e0918bda9673 0x2e026aec0f702b5) (w 0x93c3244d5f89a2 0x358e2688bd09ac3 0x23f243ec38110f9 0x1b3a6b2cb7f0cda))) (q (q (w 0x7b444b4d6781be 0x10e421886469ad3 0x1b541d884ae9ad7 0x29f424e4d6d969a) (w 0x13cc3374d6f870a 0x1c9c3a085149ae3 0x2d643a185148e4f 0x104c25784ab169a)) (q (w 0x1d0e244849f0942 0x35ce28e85250811 0x1d0c39e84350df9 0x12842098b590a2a) (w 0x1823a1c489093e 0x104c1c083891a8a 0x12844278c5716b2 0x12244a18435093e))))) (q (q (q (q (w 0x1a52030c117107a 0x1a2c3374d75865a 0x541eb87168d17 0x541eb87189aef) (w 0x2d642578141086a 0x127c2508413107a 0x2a242b743d78912 0x8de11b830a9513)) (q (w 0x35e618181ef0599 0xfca275c6b109d5 0x16ca6bdc5db08fa 0xe9447344fb89f6) (w 0xbb43374d7d8706 0x354c4e788b09aff 0x360636a8c4c9aa7 0x8fa10ec21d0b69))) (q (q (w 0xb846c1c343068e 0x142428888e69b0b 0xb8c3e748e781b6 0x10bc21b86429b0f) (w 0x362e1be84009b13 0x1002524c6871491 0x1a6434b84370d0a 0x1a1421b87269b1b)) (q (w 0x19ba6c7c6970d32 0xdf46be8cc10d0a 0x330606584890702 0x15b26c8c1b1127d) (w 0x364e6c6842f0322 0x365634382e90d2d 0x364e2858d931899 0xe32552c5d11549)))) (q (q (q (w 0x1d0437e871b074a 0x145620985150e7a 0xe941d487290b09 0x1614394868a8b0b) (w 0xcbc37f468b874a 0x62c17846fd864a 0x104c38b471b8322 0x1cc239ec49f0942)) (q (w 0x12723a0c4f305da 0x35fc1644d8b9b16 0x16146be82b90d16 0x31345f484a10912) (w 0xe9424485050a16 0xdf41d58d7c8b0b 0x12bc0908be88d17 0x12241be868b0802))) (q (q (w 0x15242a18d7d8196 0x1c9c20b8d489aff 0x12ba6a4cd6b09de 0x2fec3d541218242) (w 0x1f8c3c987cf1032 0x47405b4bfb9066 0x335e3118cd69ad7 0x2082090c3ab0241)) (q (w 0x36663de8d978cf2 0xaf2473c0c911cd 0x441f242bd823a 0x78c4c783729b37) (w 0x367e2068d9a9b3b 0x36741bb827b061d 0x1e8a13dc6b503c6 0x1a9a6cec1d503c6)))))) (q (q (q (q (q (w 0x1c0a13dc98f04f6 0x2714665498f8652 0x368e47384a09b43 0x3141c28d6d0801) (w 0x1224585849f093a 0x1f1c63d88131b4b 0x36a652d87ce9b4f 0x369e3c98da70d6a)) (q (w 0x12244888da51915 0x85c2ee8a8e9917 0x322c6d387e29b4b 0x152429c852d0f26) (w 0x127a645c8330a86 0x1ad43524da781ae 0x1b426d6c3491b57 0xad45fe4daf817e))) (q (q (w 0xd126d8cbe917fb 0xddc1bc8db3862a 0xa841878b349b6b 0x1fd26dacdb50532) (w 0x206405f89391222 0x122440c81e3093e 0x2eea645cc8b0a72 0x1f8a6dbc07d0bde)) (q (w 0x3445364c8b9916 0x2fc410879316f6 0xd12645c6d11916 0x36e61b983790542) (w 0x36ee3c980d70f79 0xf8a645c6d11916 0x78c13d405580aa 0x14e440c427b8d6a)))) (q (q (q (w 0x14b405f827b1b7b 0x1ec406e8d9c84f7 0x1fd46be849c8f63 0x15242a188191272) (w 0x14e43d887bd0912 0x9ee64580bf04f6 0x17940fd86010b29 0x1b4413d88328f63)) (q (w 0xd0c44a427b8fc6 0x1e0a1b9c37906e6 0x8fa3d7c7af01ae 0x36c2609c9db1826) (w 0x298c5f34c8b8912 0x1b5401b84ae9afb 0x12240628111191e 0x36fe03b876e9b63))) (q (q (w 0x252c15e8d47095d 0x150c200832b0246 0x9ec3e78d478a92 0x1b44244849d0032) (w 0x12741c28d969b83 0x83a6e0cdc10912 0xc0c381459d8b3a 0x27fc3de4dc385fa)) (q (w 0x370613d8dc10f9e 0x1ed26e2cdb10801 0x37123dac78901ae 0x2c2c1c285490a86) (w 0x9ec244849f093a 0x100c10b863684f7 0x23416f86b1138a 0x97445d8aab1996))))) (q (q (q (q (w 0x340fe802d059e 0x56c0f081d7024e 0x1f42708939008a 0x1161bd89ed1b5e) (w 0xe8c1d48da5104d 0x81c4ee8826811b 0x138403e89f68a87 0x1e4c022849c93ef)) (q (w 0x14b4244858704f6 0x370429c88191066 0x35fc3fa40459b2e 0x1e4c3d581d71272) (w 0x127405f80d701ba 0x206402287bd093e 0x12ba022c4890a72 0x13846db427b8756))) (q (q (w 0x36de2c185909aff 0x37063c780d70f75 0x1e5c3bf80dd0f01 0x1edc06b878a8f2f) (w 0x371630586a68f6f 0x57a13dc12504f5 0x17bc5a94dc780ee 0x78450087689b93)) (q (w 0x365a6e5c1a903ae 0x1f8c3ab866b1ade 0x2e7a6e6c48903ba 0x2e7e53686b5116a) (w 0x190c3ad859f0c41 0x2e7c3f1894b1b62 0x3546e684eb1056 0x103420984a1017e)))) (q (q (q (w 0x25d421a8727082e 0x1f3c3c988190f56 0x19f424484a9092a 0x11427785030a5a) (w 0x18860d5813e89d7 0x1f3c3c980d1022e 0xe2425044eb89d6 0x13ae29c84ea92eb)) (q (w 0x2e7e40c89390fe9 0x2edc18b86b51169 0x1ad46da48b581e2 0x36c60f187e2976f) (w 0x82444f83071069 0x36c250868b19b6 0x351c257803f0576 0xcac4a58757057a))) (q (q (w 0x1eac2888db11a8f 0x114277848903ae 0x1f8a6e6c1230a92 0x1fd245ac7ab116a) (w 0x2fc008893907ca 0x1284257803f01c2 0x22d4195894b057a 0x1224393840d0826)) (q (w 0x386091813b0a06 0x14446a38bb70fc5 0x1f3c0918dcd01c2 0x122427585491b7a) (w 0x38629c804509de 0x7dc45d8da11825 0x22ec58242bd859e 0xaf615e831b0626))))))))) (q (q (q (q (q (q (q (q (w 0xd3c45d8313114d 0x229e60282ce89d7 0xb7c0a588bb03ee 0x1c445348b585c6) (w 0x2fc15e48a783ee 0x12a46d687e31986 0x252e66187e2857b 0xaf43d580d11b5a)) (q (w 0x182c62242bd8f26 0x81c08282db182e 0x1f4270815a85b7 0x2edc4ef87f4976f) (w 0x81c10b882705b6 0xb6e6cc8489116a 0x3d40a388a10019 0x36f415e82db01ce))) (q (q (w 0x3216dc0e10a5a 0xb7c09388bb114e 0x277c41348a785c6 0x229c45ac207042e) (w 0x229e6cc8b37173e 0x3d44efcc0d0019 0xb6c4538b9f81ce 0x14e40708dbd057a)) (q (w 0x36e2070c7bd0a5a 0x50a15ec6b5137a 0xc9444f42db80a6 0x22be09588ae914f) (w 0x186030811707ad 0x35224dec11117dd 0xcbc44f4c058526 0xd8c1ae82b70486)))) (q (q (q (w 0xc1406e8b7f059a 0x77415e4c0d835e 0xf5c4ba8742857b 0x38424480d70222) (w 0x1d0e3c98dbd0abe 0x1e4c4bac1110c41 0x1d0e070874301ba 0x304e0f181d70f35)) (q (w 0x4ec6de855f17f5 0x75c3d54c178e86 0x234602882a9a8f 0xf9400286db00be) (w 0x24e43fa812107be 0x128405f80df0196 0x1524393840d0826 0x157c27784890f9e))) (q (q (w 0x1d0c60b8d470276 0x23602280e11b7a 0x1f8a090c5491819 0x36f429687cf1b5a) (w 0x13bc04685110242 0x19ba046c0e1008a 0x1439886f30b3a 0x128406f80cb1916)) (q (w 0x12bc19d83350826 0x48c42c872705ae 0x157c02284ef0a92 0xad42448bfd1b7a) (w 0x7d2090c0e1011a 0x1cc4373866f0b16 0xc246b586d50d92 0x128400d830102ea))))) (q (q (q (q (w 0x48406e88970592 0x3840468bfd056a 0x11602284ef0912 0x20ca046c58317cd) (w 0x41441e4045808a 0x4865fa879281c3 0xa845a04175808a 0x1cc607089da8b3b)) (q (w 0x1d0e2448da70f25 0xfda49cc3810b09 0xf4c3e9807d0bde 0x2d06226837b0746) (w 0x30ba602c4470d41 0x2fc2b58c0d8352 0x19f425484950da2 0x305e41e81050abe))) (q (q (w 0xd244ed81d50b39 0x20f408287cf0f56 0x15b4231876c8b3b 0x1f8a645c1a903a6) (w 0x2cec60b850d0b3a 0x19ba2cec04502ea 0x1d0636a858b0e82 0x16141d28939189d)) (q (w 0x24e630588688b0b 0x1d022c2c4890b09 0x128416582c9147e 0x3c427582e08e83) (w 0x4143e787ab0f7a 0x25b4286883d0246 0x313e02281750b3a 0x7ec3a58a671041)))) (q (q (q (w 0x209c117883903da 0x20ac50885ef054a 0x74c4ab48398482 0x2d0c22684630ef6) (w 0x1f43e789db1072 0x4143d587f50246 0x1614285850d0a0a 0x1224255883d007a)) (q (w 0x1142ce896d189e 0x4443c9458582ea 0x1dc33c87748b3b 0x226614488989073) (w 0x197a4abc6b11055 0x1f3a508c47d0bde 0x8540064a679406 0x361c45a87f4989f))) (q (q (w 0x4145db87cf1b32 0x1142c28819107a 0x313c6c348b582ea 0x22d407380f50f9e) (w 0x1140ba883d020a 0x368a45ac0451676 0x142424483a50d16 0x22d645a87bc9ad7)) (q (w 0x361e4098bf71021 0x20626d0c6fd06b9 0x7bc1634da38b0a 0x35c3c94da78606) (w 0x27b45fb88269b5b 0x2cec09d8bfa9b9b 0x22d42c2804501ba 0xa841bb458582ea)))))) (q (q (q (q (q (w 0x276c3f186b50692 0x36c43e7883d020a 0x92c3a0884c97f7 0xb2424f84a10036) (w 0x2ff441e811d112e 0x12242c28bfb056a 0x5d46d188b5008a 0xd7414786fc8b0b)) (q (w 0x1da25fdc1b906c6 0x1ea23b4c1d703c2 0xea46e587a71b4a 0x2edc120879d0dfa) (w 0xe8c0eb879913b6 0x2bb46e18bfa97fb 0x55403b877b17f7 0x37405f810517fa))) (q (q (w 0xf406f86cf0da6 0x11e42044bfd8196 0x12ac0918bfc9b4b 0x1614022883d0912) (w 0x2ff645a8da302ea 0x1b3c39e8d791b41 0xae4166868b0036 0x351c5bf83050a12)) (q (w 0x128424f803d0352 0x2f4c3fa4da18912 0x1f3a6e5c1051b63 0xf441d48dcd9b9a) (w 0x122425083a31b96 0x11441e84ab1b42 0x12245fe8da302ea 0x21320bac8b50b0a)))) (q (q (q (w 0xb243a0801b0606 0x5d415a811d112e 0xf45fe849f0942 0x22d42c2883d0956) (w 0x1eb2022c0450912 0x11441941758a1a 0xca41468360808b 0x1d0614989f08b0b)) (q (w 0xf8245ac269041d 0x152c0224bfd8706 0x362a6d1c1211b43 0x36c06488e70daa) (w 0x7544b18c168193 0x36846d181e31032 0x4146a787aa81b7 0x157c60b883d0a1a))) (q (q (w 0x239e33e84a9092a 0x1f3c59b87471b09 0x1d1e16781fd03ee 0x1d1a59bc8ef1079) (w 0x270c45c47479676 0x1d1c1878b37068e 0x368406d80450d1a 0x239c40c47479b46)) (q (w 0xea408e8dcc9173 0x57427087f50d16 0x1eac006850900ce 0x128425583a3020a) (w 0x22e4244883d0da2 0x2fc07880e701ea 0x36846d180db0e8e 0x333206dc7bd0fc6))))) (q (q (q (q (w 0x115c6cd47478706 0xe1c1da861d0942 0x1c0400287230eb6 0x83c37986f70df2) (w 0x1a1421b859f04da 0x223c08e869905a6 0x1224255803d065a 0x1b5208ec045107a)) (q (w 0xf5a1c3c0c501aa 0x1a521dac4a10702 0x2edc40843d78c2a 0x367c6c7475b8fda) (w 0x1d1c064849d198e 0xf43f983330d0a 0x32fc41e80b10956 0x368409d80450912))) (q (q (w 0x227441c40c981b6 0x5c2b6845f0fe6 0x331c24d815b0352 0x2db44b684e7185e) (w 0x12a424a80c90abe 0x12ac01e81050cfa 0xf4409d8da1107a 0x32602280db0912)) (q (w 0xccc08d8d6b1b1d 0x30342b644e7807a 0x104c1e984e70abe 0x125406486d10942) (w 0x1224255867d0952 0x36c6d0883d020a 0x139c25540c9808a 0x12242508413107a)))) (q (q (q (w 0x2d0c02280bf0da2 0x32405f84a107a6 0x36c2448da10956 0xf4e33c875a8193) (w 0x100436a80191a61 0x1a6421b83d31ade 0x1fcc19986630d0a 0x1224255803d020a)) (q (w 0x368441e80b10192 0x2082273c04501b6 0x1d6e1af82fb16f6 0x198c0d185910132) (w 0x1fcc199816708ce 0x336c37287351666 0x15b42178c4d0e02 0x331c24d81a9002e))) (q (q (w 0x25b42858505185e 0x2c4273855f16da 0x29dc33e84a9092a 0x1224255803d020a) (w 0x11406d8da1107a 0x363204cc0c90276 0xe24199811b0daa 0x12ac01e810507a6)) (q (w 0xd7a1e9c4130912 0x18644cb8ca11a0e 0x1d6a233c5830d32 0x1a6423386191942) (w 0x10bc66d8b330666 0x141461781a90ada 0x128420983d30abe 0x12a424a80990da2))))))) (q (q (q (q (q (q (w 0xf40828a770cfa 0x368441e84890956 0x266064804501b6 0x324a1e9cbd30f81) (w 0x1fac408800d0bd2 0x1dbc4fb877888cf 0x139e1d18db103c2 0xa3c27384670f8d)) (q (w 0x265c183835f0512 0x1b5466d83891162 0x363c6c68437035e 0xccc08d86850d32) (w 0xf40828a770fe6 0x11441e84890956 0x2db43d544678826 0x1b44250846709cf))) (q (q (w 0x2fc07880e701ea 0x12246d080c90132 0x1e4a04cc04501b6 0x26406d80451822) (w 0x26606d8da1023a 0x3265fb89951945 0x240204cc0990f79 0xc8445740db8d7a)) (q (w 0x119e35e87e2823b 0x1f1a39ac3211a99 0xf4e6ce82e107a6 0x10340aa83e51b7d) (w 0x2fec6c6805f0ed2 0x1d6e5db813b0666 0x1f4a3b4c217104d 0xb743b483a907a6)))) (q (q (q (w 0x36c21e9c55f0642 0xf4c6c6840d07ca 0x1d6c609815500a2 0x1b4c36786d50db6) (w 0x37c01e8bb7000a 0x12ac05f80cb01ba 0x122441e81050942 0xf4e6d08099008a)) (q (w 0x22f40e98bfb0ee5 0x1b3c36a8d930f46 0x37c01e8c2f0da6 0x12ac05f80cb01ba) (w 0x125441e81050942 0x11433e84890952 0x1f3c1e98da10132 0x12246d684a087a7))) (q (q (w 0x363a1e9c3d30132 0x157c2098bcf0666 0x2a423adc4890956 0x157c28a87690d0a) (w 0x145408d8d6a8a2b 0x4141c183810752 0x1d7c43f4515807a 0x232c1fc87df0fba)) (q (w 0x1f4c445807d13ee 0x1d6c28a8db103c6 0x20f408284ab0746 0x368404c80450912) (w 0x368c2af83d306f6 0x32e410282268a2b 0x1d7e2b688128eb7 0x361c282811b0d15))))) (q (q (q (q (w 0x14541e983810752 0x20f424484ab0746 0x265c34c411b9b42 0x32723b4c3270d17) (w 0x1c9c39487690606 0x1a143f947698826 0x1da61d787689073 0xb741ab82170ebd)) (q (w 0x1a6433383210592 0x336c21784370d26 0x29dc5e788390ed2 0xf408284130936) (w 0x1da646588268ebf 0xfdc24081bb0ed9 0x1f7c5a085ef0ada 0x1f41d1837b0fb2))) (q (q (w 0x9c67c87aa9073 0x11342b681a9185e 0x17bc1178c9307ee 0x265a43fc07d055a) (w 0x292434c823f0482 0x22bc1908343068e 0x30bc07780e5001a 0x1c9c43f87a903aa)) (q (w 0x21fc282881890ff 0x1da41d787f51072 0xdec33e84a9092a 0x20623b4c3a30826) (w 0x414244876911fa 0x1a6408e800c8ed3 0x30bc21b80ef01ca 0x1e9c28281d519b6)))) (q (q (q (w 0x125446587dd1026 0x23f44658812823b 0x1d7c3b48d53023a 0x414255803d0236) (w 0x19f424484a9107a 0x104c6d08099008a 0x3684090851507a6 0x1bd4395411b8f9e)) (q (w 0x199c0cb84f8823b 0x32fc66087471b1a 0x2fa4065849d06fa 0x122424f84ab007a) (w 0x1e740eb8db08243 0x20f40828bb70242 0x37405f8da1008a 0x26408d8489093e))) (q (q (w 0x1b3c3698bfa8243 0x74c45e803d0ee6 0x37c61787a30956 0x41405f80cb01ba) (w 0x125441e86d1182e 0x122404c867d0952 0x48608d8da10242 0x48404c811b0e85)) (q (w 0x48612581f48237 0x10341ef41978592 0x2643b2804487a7 0xa6418840458236) (w 0x75404cc373133e 0x177c4f585b48237 0x13e64ca85b086e7 0x56228ac4df10f5)))))) (q (q (q (q (q (w 0x1ef23a1c1d709c6 0x1da6022875f90ca 0x1c9a41ccc07061d 0x1ab428a487f8826) (w 0x223e2728bd09117 0x16c244ec3cf07ed 0x14e44b646278c4e 0x22e629b883c915f)) (q (w 0xdba473c60d1341 0x1adc341496d83b2 0x18bc58649a18bda 0x19c006462f8bbe) (w 0xb3a4f5c0711387 0xff2189c0f10626 0x2b44201843d0742 0x2cce1c384009523))) (q (q (w 0x1a525a0c03f1911 0x8242d14b438cce 0x812308c61116f7 0x8b41288373000e) (w 0x1d8c1164bd18456 0x2fee3318c7e8ec7 0x1912606cc791929 0x3252609c6490866)) (q (w 0x151c2554c17806a 0x138c4d04547875e 0x2660ee809898ff 0x17fe2ff83930b29) (w 0x328624489b70fe9 0x244a65fc4e510f5 0x330618883190c56 0x20ba663c1b5027d)))) (q (q (q (w 0x15c0a04ccd808a 0x2d743a4874299b7 0x2fc06e87ab03ae 0x1fcc4194d3189c6) (w 0xfe41d184aa9a9b 0x35ae69882c89a9f 0x35ac6c3c85f0f9d 0x20cc3b48d4d0cce)) (q (w 0x35ae07289ea9a9b 0x75c271815d0e86 0x362c3a48d869b17 0x353439c81d716ba) (w 0x3536419876909c6 0xfe41fe843d079d 0x1e4c68487689b17 0x33343568d4d1b1b))) (q (q (w 0x363e30585b29a9b 0xf226c9c04d0019 0xe642ca4d9b8c5a 0xdca6cec5e90402) (w 0x6c50f4d9f842e 0x368e5ae800c9b43 0x20f416b84351681 0x3825a0c489095e)) (q (w 0x264c00640e18a6e 0x312407780e51b7f 0x1fd4272807d02b6 0x125428687ab106e) (w 0x56a6e5c5370912 0x1fd4272807d1b5e 0x232c4138dcb1a2e 0x20cc2f6853701c2))))) (q (q (q (q (w 0x353440c83550d8a 0xea448e4daf999a 0x2f241fe4dcb88ba 0x264c1e78a91087a) (w 0x139403e815b1892 0x209c6e587f50be2 0x36bc48f8c2d1196 0x353440c84a9092a)) (q (w 0x22e248fcccd1042 0x32d462648b991de 0xe0413d84a117d2 0x1da4457827b8912) (w 0x14e41d184b09793 0x414254813915a2 0x1fd403e84e50be2 0x1f3c41084951792))) (q (q (w 0x1da413d87ce8273 0x23bc420427b915e 0x1f40ad8c490746 0x9ec3fa85f109ca) (w 0x206424a891f0272 0x4e666688211a9a 0x363213dc4891a4d 0xd42d241398272)) (q (w 0x9d410f484187c2 0x4e213ac22f0456 0x1f3a09ccccd0ce2 0x162c250491f93fe) (w 0x114433882e8b17 0x4e43f14bc98272 0x4e40708878985b 0x223a070cbc9008a)))) (q (q (q (w 0x209c62387f51182 0x23f43d54c479196 0x38462388b8996b 0x11424488790f26) (w 0x33346168bc90272 0x30b60e68ce081c3 0x21e4623c53717e9 0x4e45e480e1008a)) (q (w 0x4e608b883c81c3 0x11f44fb84251afd 0x2f2636786fc884b 0x19826a6c4770b01) (w 0x35c3684d8d88e6 0x2f665ec8b528da3 0x12826d7c5df0d05 0x14544f684891a62))) (q (q (w 0x34c627186830bce 0xea4698885d0f9d 0x1a0c3fa85df104e 0x1da43c984e30a2a) (w 0x2f4242ecccd01c2 0x177c10b8d9f1372 0x2f463068c549373 0x12824dcc6711371)) (q (w 0x1224338851513da 0x34c60da884898ab 0x1da442e80d718a9 0x266242ecccd01c2) (w 0x41417182070a72 0x1fd442e88191942 0xafc65f89b9104e 0x38466684a90ed2)))))))) (q (q (q (q (q (q (q (w 0x1da43f1891f0f26 0x32863b487e31a12 0xde2684c3111b71 0x34226e5c1d50622) (w 0xa641bb4d0983aa 0x2d1a684cd090696 0x26c452d89450422 0x339c5a38b509b9b)) (q (w 0x2d1e1508299068a 0x85c44083eb0459 0x373663d8dcc99cf 0x179c4138bd11041) (w 0x31fc5c5882b0bbe 0x46c3d545e78fea 0x179c40c88b912c2 0x3843b48793197e))) (q (q (w 0x31522f3cccd1942 0x179c06b8ccd01c2 0x45c5af48b98ed2 0x311c40c496181ae) (w 0x1eaa2f3c5e71172 0x19c415e89ed13e6 0x342245cccbf0912 0x22e440c8cb503aa)) (q (w 0xc443d548b98912 0x1b444e283710a1a 0xd246e68945055a 0x1b4641988b90f26) (w 0x206436889610f9d 0x20cc45c879310ba 0x3843b48ca10bce 0xec463240e1999a)))) (q (q (q (w 0x179e10588e88763 0x363a368cd6f0e4d 0x49c46547698746 0x22e60e88a0090bb) (w 0xb24165830303e9 0x128443f849e92c3 0x271606b8b6690ff 0x1c0a4f9c2931739)) (q (w 0xc8c4c74b6795da 0x2f4619988b0931f 0xba4623c24b046d 0x31964c2820498ab) (w 0x15fa393c4570e4d 0x4146a94c7f89c6 0x11243524ca1895a 0xa0431b4ccd8d46))) (q (q (w 0x35be31285b29a13 0x28ea1d0c3a107ed 0x213a1fbc5d30c16 0x189432f45d38352) (w 0x18543098bfa909f 0x2fee52486990d2e 0x8b26c7cd8305bd 0x85c6c74dcf912a)) (q (w 0x374e06e8d689ba3 0x373a27cc4f90b69 0x16ca6eac2df0686 0xae439e4dd78776) (w 0x246409088448e7b 0x207c2e1881c8243 0x376e0db8b289bb3 0x213a6b7c3bb1add))))) (q (q (q (q (w 0x81c3b4484f88d6 0x37763698dc28ed3 0x2dfa58ecccd1639 0xa346e14ccd856a) (w 0x346e3078d1a9bbf 0x1302640c4c91901 0x131c5934de18ab2 0x17fe2f185fe9bc7)) (q (w 0x31a26b7c5db1add 0x131c67a4c698b96 0x295e1248a5699eb 0x274a643c48f190d) (w 0x77406d49d38b86 0x37363578dcc81b7 0x2dba212c4e10849 0x6f44694b6f8a7e))) (q (q (w 0x339e2f08ce69bcb 0x34c25a3c2ad168d 0x82447b4d31821e 0x322e64588bc91ef) (w 0x35da660c6b31981 0x77c5104d77806e 0x25d606889749443 0x1d2a645c1d51915)) (q (w 0x17ac4b44de788aa 0x37a60bc84a292d3 0x72c6f5c05d0289 0x232c2238d389bdb) (w 0x191269ccca317ee 0x70409f4def849e 0x37ce06e87989be3 0x37d6148828d0e09)))) (q (q (q (w 0x23c416987690d31 0x166457247698a6e 0x2b96244853711e2 0x23c2448c8911025) (w 0x37c6ee45b98b72 0x233e03e88ce91e3 0x1e322ccc5990955 0x1fba6eec78b0b7e)) (q (w 0x20726fbc5cd0b7e 0x20766fb87ed0b8e 0xb7a6ecca0d1bb1 0x37e610b8df79176) (w 0x1e326fdc2850191 0x170c3dc4dfd81ae 0xbf465e47bb8f76 0x75c6314cbd8466))) (q (q (w 0xf3c5db8bd31bff 0x2f4e0828ba8879f 0x1fbe3f885c30fdd 0x35e416681f10e75) (w 0x380e01384a69c03 0x377e1ae8ddf06c1 0x3ec0c44e05864e 0x1344404e078106)) (q (w 0x8fa6cfc5df1b3e 0x2c6c1ae427784ee 0xc9a58dc1c11be2 0xc1458d4e098522) (w 0x182c4a385b29637 0x199441f86930642 0x328a2dcc5370b72 0x370c70049479bf6)))))) (q (q (q (q (q (w 0xbfc18387029bf7 0xd7470483629c17 0xdfc22b841a9c13 0xc24381437f8bee) (w 0x31a4395441b8602 0x383625689fd091e 0x370a2c8c0150b21 0x38167028e090462)) (q (w 0x221a704c2b70591 0x3252707c4b1012a 0xba436e4e118922 0x27441348d450496) (w 0x225c66982d718ae 0x384262bc117056a 0x2fb45ed84ad067a 0x90c1b14bed822e))) (q (q (w 0x1da2708c303059a 0x12c23b4c537107e 0x49416b8e13807e 0x385e10b85b89c2b) (w 0x221c4fe84371531 0x103c32249fd8962 0x2a6601b8c88881f 0xf824e7c105139d)) (q (w 0x9c441f4e198816 0x27f64fe8887095a 0x45c5ed8e1317d9 0x2fb60e58b9897b7) (w 0x12b425785351531 0x1562308054895b 0x38e36486e101c5 0x29d2257c49119e5)))) (q (q (q (w 0x1b86648856d1466 0x102253ac10517fd 0x1b4a54cc41d0882 0x2ffe20d80c701b2) (w 0x3661d880d9147d 0x12c2679c33b0db9 0x8ec1a94e138246 0x15445604e1b8472)) (q (w 0x387e23b85769c3b 0x25e25d2c5e11749 0x2fac3f74c1d983a 0x25e41908dc48fdf) (w 0x3f25f5c1171472 0x11c42bb40fd8172 0x19b44db4dc589aa 0xabc11647578eae))) (q (q (w 0x2fac29684b09c43 0x10541c54beb822e 0x10560f184248717 0x1154212c50f0add) (w 0x213e2ed884e9c47 0x1eb2173c2e7113d 0x19946504e258362 0x2c644c04ca19302)) (q (w 0xd74148898e9c4f 0x11642124e2986c6 0x145e64c8516884b 0x187634982710c39) (w 0x326629785070ad5 0x5de0bc817713a1 0x15b42b58507144d 0x38ae1a086988a0f))))) (q (q (q (q (w 0x38a716c1b10f31 0x16147054e2f802e 0x3832714c7291c52 0x2ca43ef43a5874a) (w 0x38a62128e289c1b 0x1b525f5c3a917d5 0x1642718c0d30186 0x1f6a2c8c95503e2)) (q (w 0xcb43b44e338cee 0x1e342e1878e8ed3 0x1f742df87da9c6b 0x1e9c2e187a89c6f) (w 0x1f742e387d29c73 0x123c2cc8c829c77 0x2c6e0678b1a8b33 0x320e41485c70fed))) (q (q (w 0x1ece3dc85c70f65 0x1ee63ef85c30fb9 0x38f63ef85c90fb5 0x1fce3f9854b1631) (w 0x305258ccbcf0f45 0x90c4e94c15860a 0x12462488c5a9c7f 0x316e1d48c511a3d)) (q (w 0x12c268fc1db1a6d 0x45c51c89790d22 0x28e615b8cbc8d23 0x25423abc1170ead) (w 0x1bcc37b8005019a 0x16c402783c8997b 0x341c3874d378b5e 0xe961d284b09a0f)))) (q (q (q (w 0x33606689510da5 0x1c1a058c0b101c5 0x2fea071c2970d9a 0xc1464e4707917e) (w 0x1a1c19b8696917f 0x2fee0978c3c92a3 0x30f62aa84c90971 0x18da720c0731ab9)) (q (w 0xd3c2238b1113d2 0x1a9435084b9171e 0x132c2aa86ad0d06 0x27a626184b8869f) (w 0xc84721c52d0d31 0x12e2722c2dd097a 0x16ba723c4c90772 0x66c09f4e498c4a))) (q (q (w 0x393634a8e4b832a 0x20aa471c8e3093d 0x21da727c8190d6e 0x15b2218cafd0862) (w 0x264c1e4487783a2 0x16d41718625096a 0x12241da46258b62 0x6b613e81ac876b)) (q (w 0x1cea728c2fb06c5 0x2e3c1e5441b8836 0x3741828a1e9ca7 0x50c56483e29cab) (w 0x41c08686d49593 0x6cc3b64e578802 0x13c1724e59836a 0x296e2a88a5a9cb7))))))) (q (q (q (q (q (q (w 0x3612723c5531c8d 0xe045394e5d8262 0x398602881409cbf 0x398e3068d510d29) (w 0x11ba732c34107ad 0x3744e8446f8aa6 0x39a600381349ccf 0x39ae29d86130d31)) (q (w 0x39b631683c30b5d 0x39be0a18011027d 0x38363e98e0d0fb1 0x4fc0a2803314d1) (w 0x13c66b4a699616 0x5450c404f954a 0x514251849f0066 0xdc2d24e71827e))) (q (q (w 0x39ce5418143006a 0xa2e145828d0e65 0x23a273aca6106c1 0x39bc0a182bb006a) (w 0x28bc73a82d505b2 0x39de02287d69ceb 0x17f638287510bf9 0x26e23a8c4591451)) (q (w 0x7744c449b98cea 0x28a62ef8bbc9313 0x8ac62f80710019 0x25a25dec85d042e) (w 0x13342bf4e798d56 0x123c27784aa9cf7 0xf4e20983d2891f 0x4bc6f18b2f097d)))) (q (q (q (w 0xe9c1ef4b2f898e 0x32c6b34afd95fa 0x291652288569acf 0x32c73ec48d093d) (w 0x15a40ca856e9cff 0x3a0e21e83ca9d03 0x25a24d1c5211345 0x155473d4e858d72)) (q (w 0x1c2414a4e7b8d6a 0xcdc54e4e878df6 0x168c57a85a09d13 0x7c44078a3e95eb) (w 0x3a3635d85149d17 0x2e1a747c5551365 0xd243534e918642 0x15541e58b5b088e))) (q (q (w 0xd40a046a78d6a 0x3a4e26584b896b7 0x3a5606280d50da5 0x16d42d782810c71) (w 0x1cac3908af49d2f 0x3a660db884895eb 0x2e3a6edc53f1bb5 0x153c5c74e9b8aa6)) (q (w 0x21c60f188709d3b 0x26c274fc6b11581 0x7d2750c8ad0096 0xadc16382c901be) (w 0x30c0024ea385fa 0x21f643e849c9d4b 0x316a753caef113d 0x392262dc05b00ae))))) (q (q (q (q (w 0x96c61d4e498786 0x380a61dc23904a2 0x110c0514e038056 0x3aae0ec8ea9815a) (w 0x12e214ec29d0621 0x1022756c5af0892 0x261a757c5270a3e 0x146c2044eb18786)) (q (w 0x15ba759ce030a42 0x14846a64eb58362 0x15c08981429a9b 0x3ae619088569d6f) (w 0x60275dc1b30285 0x5c275ec0b90176 0x65425844fd89fa 0x30de0138c369d7f))) (q (q (w 0x1c9a1c7c40b071d 0x153c25e472788a2 0x3b0e15682269d83 0x9d26bdc3bd1af5) (w 0x181a762c22b172e 0xe646ce83fd08e2 0x91412182cc8c0f 0x3b1e3588a709b3b)) (q (w 0x1ab41a789e70971 0x36321a7c5550996 0x4a425f49e78c06 0x100c20385289b1b) (w 0x3b2e07781569d93 0xd4a143c287012d 0x3943a1435385e6 0x3b3634289808e87)))) (q (q (q (w 0x1c7c3908701158a 0x291c5358af4958b 0x11b423b840895eb 0x3a4c741857e9d9f) (w 0x3a0e26585531d36 0x36ba35dc6bb17a9 0x2e3c5874bd58d5a 0x1aec2aa8bd50972)) (q (w 0x81235dce8d0996 0x90c5ab4b0f8542 0x23ca5abc5f913a6 0xf1c55348f38556) (w 0x75450a8dca97ab 0x3a4e267887a942b 0x1d6a0d2c6b90349 0x1ae45d5475b8472))) (q (q (w 0x267c14e89ae9da3 0x267e2398b24853b 0x2c1a592c1b911c9 0x112c1434e539ca6) (w 0x16c02b86ce850f 0xfbc33b839e8897 0x12e21cfc4a7083a 0x6f42b743ef898e)) (q (w 0x3b4e2688b26883b 0x13e552804f0791 0xb5c16a86f31169 0x211e21e8846954b) (w 0x2c9276ac2511bf1 0x18341984b258526 0x2f1e2f78bc68663 0x2eba57cca6315f1)))))) (q (q (q (q (q (w 0x14fc6144baf8a1a 0x3b5e1d185a09853 0x16d276cc6690972 0x18e41de85d50502) (w 0xfc65742818c66 0x3b6e29f8a2c8c67 0xdd257aca3515e9 0x29dc34543758562)) (q (w 0x17462e88e488d17 0x2ee230ec61d0d2d 0xdc1db4e498656 0x15a276ec3df07ca) (w 0x8aa76fc53b089e 0x3312587c22d161e 0x2cc3964ee18bae 0xf1c25f40b389ee))) (q (q (w 0x1cb609882e289ef 0x2b2023c047097d 0x164a771c1df0562 0x14fc5c44ee58496) (w 0x3b9e10389dc9713 0x2e62774c24506c1 0x91473a4b99839a 0x3bae0ed85789ceb)) (q (w 0x25a776c44f1605 0x74c04742838506 0x18e2047c0a70156 0x297c5464285850a) (w 0x116c0404639872e 0x2b42040c09f0136 0x26e03e83bd0bc2 0x10c204fc0d31d49)))) (q (q (q (w 0xa3c1af4431885e 0x9da183c68b060e 0x2c8213bc2f304a6 0xd7e5c184bf07da) (w 0x25540698013112d 0x16cc58982e487db 0x388222dc5dd042e 0x19c3b1468b80ee)) (q (w 0x134c33a8373000e 0x35f21b9c5df09ca 0x1d8e25884ab0cd2 0x2556083810d1791) (w 0x2c4e083810d0d9d 0x144e28c83ff0a25 0x16c21e0c3c10439 0x30443f14519850a))) (q (q (w 0x8725e4c8331643 0x3e4006421d878e 0x1ce43f14e2181d6 0x3bbe0dc87729d4b) (w 0x32778c3810dad 0x3bd60748ef381ee 0xff2720c4dd1c81 0x3bde1c8847388e6)) (q (w 0x21a277cc0cf1849 0xd725e0c9dd1782 0x22d416b4efb827a 0x123469348b585aa) (w 0x1b9c37686c91d2a 0x288277ec05700b6 0x14846e24a218476 0x105635e84149b8b))))) (q (q (q (q (w 0x267a73dc1e31cf5 0x13246bd499f8bc6 0x1a2e2f6868a9af7 0x3ab258fc5cd163d) (w 0x4ac60c4ead8786 0x21f61c0887c9833 0x562206c40d1865 0x1d43034c3389a2)) (q (w 0x3bfe02e8eba8c0f 0xf32145c28b193d 0x16fc73943cd8d4e 0x327e0e48e288d4f) (w 0x25a714c0ed04dd 0x29605680a504f2 0x1fd413cc5c7104d 0x209c2df88209ce7))) (q (q (w 0x360c44a8c1a9e03 0x225610b8c030686 0x306e3e085c70f95 0x340268d4107f1) (w 0x350605f80450b76 0x57c6a086071415 0x16ec03e815d19be 0x78c303c4e1008a)) (q (w 0x3c0e50580449a83 0x3c1641585c3104d 0x2f82781c6791e05 0x127c20981411aee) (w 0x1f3a6bbc8890912 0x3504030c79300c2 0xad40918b409e0f 0x170c3c080cb01be)))) (q (q (q (w 0x50a3c0c0451b82 0xfc01b82d9032a 0x4e44a184351912 0x1e0406a80c5022e) (w 0x1146e085c30912 0x35041e88f070f5e 0x251c16f41399e06 0x37f43dd4195842e)) (q (w 0x17242e187b7032a 0x1e063cb8dc1057a 0xc21a8b590e31 0x4445f08d77107a) (w 0x1224250849f0826 0x26c40ca47af8b0e 0x1ebc71a4195842e 0x4e43c083d1032a))) (q (q (w 0x282c0228d411e06 0x19e43de4139808a 0x1f3c0f68bbc832b 0x1ce406e89d1059a) (w 0x3c140ca87e30f56 0x16ec30381d71416 0x330a303c139008a 0x1e4c3f18f031b76)) (q (w 0x27da09cc1390c0e 0x1e4c303c13910b6 0x1e045de87928f03 0x181a3d7c0450b76) (w 0xf043c0460790ba 0x1e0602285bb001a 0x8043c086070f25 0x4445f046078f5e)))))))))) (q (q (q (q (q (q (w 0x1f3a3c0cbf70746 0x19e43de80d718ae 0x181c3c086070b2e 0x1e063588e1c8c0f) (w 0x20cc3d7c8d10f9d 0x15dc1bd8d028f6f 0x11f424484e11afe 0x216e33c8dba8f77)) (q (w 0x127c28185d30af9 0x12243dd879310b6 0x154409c86b108fa 0x2d4a2bec7cf0f6e) (w 0x174e45d8601054a 0x19e44fb8749079d 0x125425487930e8a 0x15f420386070272))) (q (q (w 0x2644ba87aa879f 0x1c5a04cc7e308ce 0x42c08a8413002a 0x37c424f84a1028a) (w 0x1c5e24480d10382 0x4e44198c110131 0x1a921e7c3cf0afa 0xf3c35885510ba6)) (q (w 0x4e402285bb0afa 0xe4c3d88aaa879f 0x15f635086290812 0x267c3d882211bed) (w 0x155c20483930bfe 0x36c2110c6b10afa 0x1f8c3a48bcf1a8e 0x1d1433c84150f7a)))) (q (q (q (w 0x15042cc457d87a2 0x216c2a3887e8a83 0x1e4c04c87170a82 0x157c11088330afa) (w 0x161c09c83d10912 0x1143038827079e 0x1d72110c7af0133 0x1ac46bf87bb0726)) (q (w 0xf3c42d8060879f 0x4e404c82211066 0x41405f8bb680c3 0xe8c1bd8be11112) (w 0x26609c89f71afe 0x18602280611e01 0x3b1a04cc0990f25 0x182c64242219566))) (q (q (w 0x4e435e82ad1422 0x2c8404c43cf8132 0x14b45fa43cf879e 0x26409c86b11582) (w 0x1861e7883300c2 0x188c3c08ecf120d 0x8ba04cc6b10b76 0x198423b839d0042)) (q (w 0xa9430087b103f6 0x1ac42dd8099103a 0x39cc311845a8043 0x843588aab1176) (w 0x26624a804500c2 0x1840228b3b1835 0x13c59d8a088273 0x12a429685570272))))) (q (q (q (q (w 0x13e04c804500c2 0x4e63ce85c70f4d 0x1eca1cec9ff0fc5 0x306c40e839d0cf2) (w 0xd140278e9f0132 0x11403084950042 0x8602786b10d4a 0x13e3fa85cf1055)) (q (w 0x8603080450042 0x217c2548d390f9d 0x283c010883300c2 0x1847398061008a) (w 0xe4c2044021808a 0x1866bd85d11902 0x350a04cc2390639 0x90c2c7431d88aa))) (q (q (w 0x8f431b8cca879f 0x843eb445b8476 0x276a2a0c7e10faa 0xba416a4547825e) (w 0x1754441457d85d6 0x174e2aa8b8e8b33 0x256a2eac0d71bd9 0x169a2ffc4630376)) (q (w 0xf82303c26904e2 0x20321c7c3e3071e 0x133440086298042 0xc144f9466189b2) (w 0x1ab44338e4f1066 0x34c440047178abe 0x19cc40047b18ce6 0x1a0c1f48b108f67)))) (q (q (q (w 0x10244c58b8f0d42 0x15ec63f841f108e 0x1e4c26585550d5a 0x1eac5bf87e287d3) (w 0xfa43dbc1d703c6 0xad43c986731002 0x1eee0878bee87d3 0xfa43e7834f0d05)) (q (w 0xfa635684cb1136 0x30d23f0c7b11135 0x1f8a1a7c34f0d5a 0xd3c3e786bb0fc2) (w 0x39543d5434f87d2 0x1dec0f281db0fc6 0x153c6d243e99376 0x20342bd843f0b02))) (q (q (w 0x349c25184890a06 0x35c410867f0d02 0x27b42f6882b07d2 0x16ec2f887f50ce2) (w 0x10fe44d86731002 0x16ec21f89bb0ef5 0x17b4415867113da 0x19cc40085f10fea)) (q (w 0x1aee088880c887f 0x16ec42dc0e11019 0x56a42fc6731002 0xd7c1e5815d1bfe) (w 0x219442f84bf1706 0x17c434086730cfa 0x217e21f87930bbe 0xd723dbc2b50f6d)))))) (q (q (q (q (q (w 0x241e19f81af0e72 0x1dec04985f91cbd 0x2fc448387e30556 0x12e429685a3040e) (w 0x57c5ae83cb0f56 0xcfc00787b71d06 0x27ac3e7800d0c1a 0x4a4097812d1066)) (q (w 0x19cc400889b069e 0x1fd433f86810b76 0x160c2f6882b0be2 0x19c441085df104e) (w 0x217c082843f0f26 0x19cc40085bb10b6 0x1f3c4ff880c8127 0x10fe4f587490252))) (q (q (w 0x75c3f1815f16ba 0x36ec3d584e31716 0x19f443280bf01ba 0x24c33988011136) (w 0x57c038843e8cff 0x226c2718b8b0fc6 0x23fc762443f8126 0x1a062cb82d1056a)) (q (w 0x10fe21f8cc70f25 0x132c21f88670d05 0x24c2af8c01101a 0x10fe33988010fea) (w 0x132c3dbcc011019 0x216e33988010fea 0x1ede3fa87b71001 0x1eac3bd87170f9d)))) (q (q (q (w 0x1e4c0eb81e1025e 0x226c2af8e4f07d2 0x1edc34186731002 0x27b42e0843f10b6) (w 0x200433888210fea 0xcc21f4c0930ce6 0x2b4a21fc3330b7a 0x10fc1d184b90ae2)) (q (w 0x1f3c6058131001a 0x19c4410889b0f62 0xd3c4198e8d0fc6 0x137c04986831c9e) (w 0x1a043e7443f8abe 0x10fc3c9812f00fa 0x19fc26f80931136 0x16f4727887a887f))) (q (q (w 0x19c4410855f01c2 0x203426f86731002 0x19fc1f4843f0ae3 0x362c097827487d3) (w 0x1340068029004e 0x10fe0a480b91892 0x4b400680271d89 0x52421f87b7025e)) (q (w 0x19cc338879309c6 0xfa405c85970126 0x81c30689c88293 0x10fe341822b1c9e) (w 0x17043db834f1066 0x20842af87f510b6 0x1a0604986730ce2 0x20ac41985bd087d))))) (q (w 0x137c2b88bbb069e 0xa400e80270d02 0x2e40a4813b0202 0x19f4432855f07d2) (w 0x24c33888210ce6 0x203 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,216055242866692),(16,123703179010133),(18,544758907139040309621623595156),(34,66527433515093),(35,972895727079465095),(39,131954818097257),(42,4169432575156477370375),(48,8892371100951109099721),(49,7969714099905612619911),(52,7969898751338826875015),(64,44531429889935437517165440723790659588),(70,88859885128368867582066694),(71,4219246330294658315468693994274948),(73,16712016097),(74,127004733988935),(76,105565801275548),(77,571997214891525551190487277700),(79,1769943792292634630),(82,62871743399174749788635270),(88,25388475337674377253666820),(89,28715161434176124608938005),(96,230284051016056423103342886916),(100,9372026980363983577262),(102,122406432604747098205863942),(108,17115859191956264694519286157690511378),(109,1085491218207924381),(112,6980034645),(113,4132331908230449299472),(126,6641530511650326749316),(127,954848893111279751),(128,1121520012407660566),(141,1153027619761135769),(142,162184005533772),(144,88255274563518880117104644),(156,8486403079601895841820),(177,17047404639),(178,12282282007),(181,999920078253432979),(186,9371648620262064889941),(187,418865005472260125),(189,27808282570471177405546516),(193,66498963579883003948712076),(202,1876020),(203,88255274419400942188396548),(208,972865490711134341),(210,1121528813870317761),(214,1153027619224346784),(257,99517413433477),(269,127006345191599),(270,1044962121572868231),(272,77077913376038260135559361),(283,2361457992901016780828),(309,30239925592079),(311,8117540287063462060180),(314,8560325178182092259462),(315,12819341489),(316,126451958227017),(317,454911396825079828),(319,13825794191),(320,76775645059170552631640265),(321,113262516625542),(322,1144046262788145343),(323,16040190086),(325,2271852729299684337516471925555249),(334,9445602261083425579153),(350,140202833617053),(361,572008833883758630),(365,144128933447737351),(371,6899487650419889782828),(387,21103583754034646625192291752938283025),(391,106115557138606),(392,106115557081245),(393,815247201072816281),(398,436895898267099168),(403,1819524072808636460),(408,4685981958661636407358),(418,140200686117036),(423,140204444491991),(425,1144019321397625006),(431,8597218685024631701641),(441,9187519005580168839321),(442,77380144655278989489971345),(447,4169419074803425943564),(451,1842018978516606982),(453,11953981098307493601284),(455,802216581217963555740656402436),(462,105558955188277),(463,66498890031626076663390340),(464,4706083592785844875715963922743428),(466,34155881069802362142638084),(472,31133160660864922755940356),(474,3210116314927640789012),(480,1044962120633344135),(486,42373807876991340385280623517013000326),(487,3984965149814423953453),(489,468425493705203782),(491,572024230469156911),(499,8707894637619850805385),(502,247727118711201797),(503,999917329072046233),(507,9187519006123884290103),(512,224306412503116),(518,3431499767861364768796),(519,4169459613797410512944),(520,572008834085085206),(522,1085491218744877209),(525,1000271571706995785064201109508),(526,53332488618049),(528,9445818464106941358256),(530,508960089374457885),(536,468430991934496847),(549,1787969185918369801),(557,77077876473537964384149687),(563,141303419248704),(564,123709689569481),(567,77379554463065167384281233),(569,72846340893921841952358536),(583,51133398310982),(584,51682885181459),(585,15052948535398095282194),(598,2069045966237253913933491984211972),(599,51682885427219),(601,1121523314164293758),(619,990910679572709445),(621,1153058409979486409),(627,5755956161482209271873),(629,9408699765738161021076),(635,1040450275608019079),(636,9372026980913873535142),(637,70126220825214540153864254),(638,121508518387858),(643,15053052124237509427229),(649,1567305453124878364),(650,140754200305865),(651,3431499767861163425820),(652,76775645027646454147571878),(661,5192853998655932791576339200704668),(672,9150598488138068787264),(673,1035919731637133382),(675,1148536114761793689),(702,33539064520726),(706,508942495712141344),(709,3726688205987186515988),(712,31435797993665150559920133),(716,1040457422434017446),(718,10201260055),(725,68010194893611054185111712),(731,8781695141207319584934),(732,70126220757660545743331415),(744,1085494519158989007),(745,1148541614534877319),(746,3136275291041106698257),(755,255033179546521786635035754500),(762,9445818460806795624557),(765,110016382124033657992216644),(766,4021840609816753848364),(767,62128917241873),(771,468430990793498671),(776,4169432591651031146543),(782,110621398517234025747955790),(784,15944596504596),(786,72846340961482433365467302),(787,1085495069048692902),(788,123709420413013),(791,140204444541103),(793,2619698896935045136423),(796,8523364153085176357047),(800,490941842843090993),(816,123709622001785),(831,136904298389525),(837,1121528809507725457),(840,38387232159450402956697625),(851,36573806527539157284364295),(861,14361501719),(868,213856219611140),(869,2039908),(870,213858904293420),(871,218254266122244),(872,17282012711239140517567363847633354780),(873,222652312633348),(874,224851335888900),(875,3984965149814021595204),(878,3763397025106856566790),(879,3318029),(880,119688342051743856322674717),(881,3318043),(882,3350811),(884,3219749),(885,3252517),(887,3350821),(888,3186983),(890,3252519),(892,3350823),(893,216057927548972),(894,217707664891948),(895,217707194990636),(896,216060075294796),(897,222105241501740),(898,224854020571180),(899,38387564205355027548061732),(901,277313379838514083846355468292),(903,2250764014361342476316),(905,3350845),(906,54429382639636),(908,30226466255621554296102916),(909,4501275802401721557015),(910,3318085),(912,3252551),(913,3318087),(915,34155696597859675224481820),(916,222657145061452),(917,217709342736460),(918,118209782268051),(919,224307217989731),(920,9408663730887989059669),(921,33853243727977340482420752),(922,55313890766044538136477759),(924,85766269542453),(925,18135842856281024290144260),(926,2028451434957481429006789376000004),(928,4169256923773343604753),(929,9187491944945446731923),(930,8892362091551219982469),(931,27203967239142594794635270),(932,100615582834820),(933,4132561614353581309996),(936,4169459613798752854093),(939,3800421132488285806617),(941,8560316169884131516582),(942,140202833862860),(943,983092),(944,8855301951524280041616),(945,88859885128365020432351286),(946,69824827285557),(948,70126220505421030774808631),(960,1148550411634614491),(971,810733705034899477),(983,12214853719),(984,1121432045034577945),(985,2039892),(986,8264952076524132671509),(988,8855473088856117289024),(989,30240126771225),(1008,136893560184857),(1015,1080990367828877417),(1017,572013783363952705),(1031,486445941139071012),(1035,141304358969408),(1038,1035953272043544681),(1050,35738154885149),(1051,463922444504809545),(1052,106115557154997),(1053,103366241001605),(1054,51682885672982),(1055,69825297276990),(1056,31435871780652443064893447),(1057,382838957635182617),(1058,382838957366747161),(1059,1148536666665394383),(1060,382835107532316694),(1061,1747451633954234372),(1062,3689546993467687747588),(1063,9445818460256972906672),(1064,69824827367479),(1065,572008833883758614),(1066,53332152950839),(1067,34088551882774),(1068,47832917008437),(1070,127005875183763),(1072,8449622213886123122823),(1073,53332152991769),(1074,1482872),(1075,141303955062848),(1076,495453140528439366),(1077,141303955308608),(1078,33854018585810625662386222),(1079,51682885673030),(1080,77077323035185857238147225),(1081,4464621033075656753200),(1082,977365238222078024),(1083,436900846270685201),(1084,141295700869184),(1085,140754200232137),(1086,3837377681477190885412),(1087,29017540467535421450190868),(1088,127558852591799),(1089,1044962121573015718),(1090,1040450275608436886),(1091,572017632124526614),(1092,47834460618772),(1093,140204444491977),(1094,7969714099905612644361),(1095,1121506818872516758),(1096,8486529217774857560160),(1097,436900845800652817),(1098,1044962120096473269),(1099,30240126828564),(1100,105015239254048),(1101,2039860),(1102,4706088545150464936051577227116678),(1103,3320765255823988736044),(1104,12282151047),(1105,1153054008711561404),(1106,968384434159108228),(1107,27203708975713965157236780),(1108,12282150975),(1109,972895730502123655),(1110,140200686051478),(1111,53332488675393),(1112,572019281996005438),(1113,8560262140434176327816),(1114,10847144912743133528070),(1115,7969952819276588228755),(1116,508960088569397265),(1117,140200551833772),(1118,725165861937872960),(1119,572010483352510493),(1120,1157531219388539030),(1121,46733808001044),(1122,1144019321397624999),(1123,1144045712428294318),(1124,72846562326919316090921136),(1125,15503646870),(1126,67623522172948),(1127,8892375589154083602585),(1128,8523538487),(1129,572010484829126688),(1130,1085495066498482312),(1131,1085478024068251784),(1132,7969952819276588228756),(1133,7969898751338826875025),(1134,571992890495352870),(1135,972861641278545941),(1136,7969714102104837128325),(1137,414377898989232148),(1138,69823350833184),(1139,4686026999605779816518),(1140,2140029502323630850052),(1141,130307698565256),(1142,32989040255012),(1143,12214525975),(1144,210469453973824877519932899334),(1145,1044941227429077125),(1146,69825498578976),(1147,468430989786751023),(1148,34088551882790),(1149,571992890495377446),(1150,436895898602479645),(1151,90713266470932),(1152,9445818439364641030301),(1153,8412616123095850721344),(1154,508960090381426720),(1155,5755956143887875481629),(1156,77380144857964065150599372),(1157,4685909891719534927897),(1158,83015275585544),(1159,508960090515251217),(1160,454914145604223049),(1161,77380144857964065150337196),(1162,855784536662024212),(1163,8412616117598292582454),(1164,382836208453320729),(1165,4169432588350818664516),(1166,4169419070955336572998),(1167,100061397131317),(1168,141303955308656),(1169,1121527164670107745),(1170,30238717452308),(1171,382843355278901268),(1172,382835108740366361),(1173,382836208453287961),(1174,515045322516465967765447049350),(1175,1153061707239137452),(1176,436895896790540313),(1177,900799097895395409),(1178,864776896871931929),(1179,69825297104947),(1180,1076417492459233350),(1181,436895898602283028),(1182,702614873888669716),(1183,436900846605959197),(1184,436900847075696665),(1185,391858252256043033),(1186,1153061708312879287),(1188,30239925518361),(1189,105558954942484),(1190,572010484829167686),(1191,6715317457704702353462),(1192,69825297080375),(1193,30240126844950),(1194,2398360480549699772420),(1195,141304358772848),(1196,109407917236249),(1198,12752183319),(1199,39881383643390443131807643919503704200),(1200,88255274473445787856699396),(1201,85768417288277),(1202,35737819324454),(1203,1121506818872516756),(1204,1153058409979388057),(1205,1153058409375522969),(1206,7121298999746992775313),(1207,69825498677280),(1208,1153058409375604889),(1209,572013783363952665),(1211,495453140528291910),(1212,4058752127208035762198),(1213,9445602264933125587089),(1214,9445881489759759761553),(1215,4169432575156477435921),(1216,572024230469492830),(1217,139650863194285),(1218,117657945956485),(1219,1013428677844263110),(1220,9445746381771072979101),(1221,1013430327178879174),(1222,972895730301067411),(1223,1819489987813892140),(1224,1148541614467588279),(1225,13356163207),(1226,1144046262788087982),(1227,38387490413869084560539692),(1228,3837386689776091471910),(1229,972869339471618183),(1230,1148550409084117152),(1231,9445818459157327061168),(1232,136905372737752),(1233,77379554463064067738771616),(1234,77380144799411771631329440),(1235,77380144799408473029337248),(1236,77379554476576516559077533),(1237,7969898751339095335045),(1238,463922444504735766),(1239,9445602263833748177041),(1240,140200686051494),(1241,1013431976379195542),(1242,103366240837765),(1243,463918595878494230),(1244,1121523315171197111),(1245,4169432575156343218193),(1246,47832312815641),(1247,77380144857962415681773744),(1248,9408852906269715513494),(1249,84122438541444),(1250,3579051192005664382998),(1251,12282355862),(1252,495453140528439334),(1253,1148541614534877334),(1254,100616455241791),(1255,100609542119447),(1256,32989040254996),(1257,4686017992406793510960),(1258,140202632265839),(1259,12282282047),(1260,9408852893623183974550),(1261,140200014872726),(1262,544992186539229222),(1263,100615582793860),(1264,72846304040972138493558920),(1265,64986515105338800915710087),(1266,103915929854108),(1267,77380144830927622167199917),(1268,1013431976379195590),(1269,10268852361),(1270,125357748035653),(1271,69823350931488),(1272,292763116058705949),(1274,8892303535410215698568),(1276,571992890360987677),(1277,2109620692289712716710386317246500),(1278,314470623664994976676645617668),(1279,47833118335029),(1280,508942496181780497),(1281,824242854582960260),(1282,9372026978707803414633),(1283,1080989268317249641),(1285,131956697145449),(1286,1080990362527146085),(1287,125357748330601),(1288,9445818464106471563440),(1289,130857454854327),(1290,9445881489758954430617),(1291,4169401060404647960601),(1292,3136320334185749331972),(1293,4169432588350818648072),(1294,56826191711672146827321412),(1295,382843355748802580),(1296,7121222419309793493125),(1297,1787959290313760772),(1298,69825498669118),(1299,1837530776884428881),(1300,1121523313090527368),(1301,53332421550112),(1302,69825297047577),(1303,34088551653395),(1304,53332421550148),(1305,572010485097168925),(1306,572010485097603104),(1307,46731391868947),(1308,3689641581156839342086),(1309,69826371133495),(1310,1148536666665377993),(1311,454892702778163205),(1312,572019281996062790),(1313,69822679752751),(1314,8191327264448214130741),(1315,508960089911697440),(1316,8523595835),(1317,34088551858201),(1318,69827176046639),(1319,69825296998447),(1320,8486475169636828758163),(1321,4132561616003654074417),(1322,1040453574210543817),(1323,4132561606655657517102),(1324,999917329072070806),(1325,9445881507354026451127),(1326,1148550411030372535),(1327,118209782145156),(1328,30239858483222),(1329,468430992672219143),(1330,468430992873758767),(1331,689133765914558518),(1332,30528771529027800646492180),(1333,3837386691975785865248),(1334,106115557138460),(1335,200118431785009),(1336,77380661380308928101482672),(1337,486445941273698372),(1338,83021651435585),(1339,69825297129531),(1340,141295700803648),(1341,869294244891885596),(1342,3837377684776262672452),(1343,1482836),(1344,1071984270166909129),(1345,544992186538844167),(1346,108312969494662),(1347,3837359656632179695633),(1348,3579082728200118837280),(1349,77078171625947843949756606),(1350,1040449725718405270),(1351,9408924972660920205478),(1352,574473094970082798192624205956),(1353,972895727079120967),(1354,743153319124181060),(1355,468429892288651341),(1356,131406270963909),(1357,35737349513248),(1358,69826370846779),(1359,1153061708514443471),(1360,1148550411701772454),(1361,1148550411634417830),(1362,14462706751190205644806),(1363,972895730301067399),(1364,972895730502393991),(1365,1153061707239055532),(1366,314465183056012789434441646124),(1367,50583642480708),(1368,1148550411030372524),(1369,1148550411634352305),(1370,9408924972109419585729),(1371,1040453574143418569),(1372,549710667369743584149977751590),(1373,70126220906306276918108296),(1374,53332488609824),(1375,17046446175),(1377,1824027674583752780),(1378,98834371735454046510235724),(1379,122060220317767),(1380,549710361042796223809450090504),(1381,981902929958609095),(1382,3984965149814424215629),(1383,70125667467949770584162437),(1384,574473094970082794893887996036),(1385,8560262142083443769477),(1386,574473094970082798742581878982),(1387,9445881515601102094542),(1388,65289669010057028514799751),(1389,1076417492459233318),(1390,8191327264457543311495),(1391,9408924972660719100111),(1392,66498484090639526938181777),(1393,1153061708514181295),(1394,38387269052944049075036225),(1395,69826371133505),(1396,1144046262788169902),(1397,3837359659931050475552),(1398,4362461201),(1399,3837386693622905561120),(1400,1787957642321502229),(1401,35737819324441),(1402,172882219972599780439410026393038251163680),(1403,463906499438460975),(1404,3837386691972967055367),(1405,2089231806845254059076751080964100),(1406,3837386691974577856580),(1407,9799082121),(1408,292766964148019217),(1409,53331683303456),(1410,12752183471),(1411,1148538315999994054),(1412,88255422209552704338296836),(1413,454914145603756037),(1414,1148554810150944999),(1415,70126110122239798958686340),(1417,218254736023556),(1418,1121528813937426625),(1419,436900846606229533),(1420,8264843976389180268597),(1421,6752255964253524303897),(1422,9445881515601101832366),(1423,4464566976134219612168),(1424,105561639804953),(1425,69521536635570077278847113),(1426,69826572197905),(1427,999917878961954969),(1428,508960090515644448),(1429,972895730301067417),(1430,1148554810352271576),(1431,69521167687169556727668870),(1432,8486475169636828758150),(1433,27203967239144241109311494),(1434,9445881489759759859872),(1435,100061867073621),(1436,53332153114679),(1438,972865490711117959),(1439,572019281593180189),(1441,69826370846771),(1442,5903665252851260727429),(1443,1148554809613754545),(1444,572019281391935567),(1445,4132561614353581309989),(1446,1842020078028251140),(1447,3837377684775725768740),(1448,1148554809076883646),(1449,77380144848956865694474416),(1450,454914145604149268),(1451,4686017992406457950253),(1453,175654130839355399),(1454,972865490979594373),(1455,53327991848980),(1456,53330005139476),(1457,238708374383042582),(1458,436878302859436054),(1459,1819489987478257681),(1460,436895897662758932),(1461,436895897662758937),(1462,4685909891720541642781),(1463,69826572460049),(1464,77380144799411771899830473),(1465,8117540287063193264261),(1466,1013431976378704022),(1467,35737819324438),(1468,83017490423861),(1469,4058752127208773836847),(1470,9445881516150522241214),(1471,382841706011574301),(1472,972888030699503764),(1473,118761685901462),(1474,8302007716801951219860),(1475,34088551882777),(1476,69825498677273),(1478,69822679785497),(1479,122060287959175),(1480,122608030015634),(1481,53330676473904),(1482,9187523510829600923783),(1483,118761685573767),(1484,436889297707253777),(1485,292763116192899092),(1486,571992890830938160),(1487,100617461899413),(1488,69823350931481),(1489,35738154885145),(1490,8523368653936024666265),(1491,571992890495352854),(1492,571992890495377430),(1493,140754200436952),(1494,62871706577752443885592712),(1495,572010484694491161),(1496,77380661380308926490812592),(1497,436884902144081949),(1498,69521425955105635424600198),(1500,53330676531260),(1501,72846340934460285912645768),(1502,1044962119425228953),(1503,720660063086247957),(1504,7423673912400549873440004898406470),(1505,752158319288533062),(1506,118210252169369),(1507,8892303535410215682201),(1508,139650862342169),(1509,7969961814377993674887),(1510,8302025743848535490655),(1511,69823350874141),(1512,572019281996005441),(1513,680113367083835445),(1514,1040450275608289415),(1515,1044945625609961605),(1516,348489191426497603892315798599155198771376),(1517,38387158331941710465277956),(1518,86321931657350),(1519,1144046262788145329),(1520,47834460635158),(1521,591805464962424588981524570308),(1522,38386715538020300621275180),(1523,88859885128367218314625030),(1524,1842018980395655174),(1525,633902372972501819285100224537),(1526,328798508603850769),(1527,29139004497942),(1528,96768164536453),(1529,53332622778385),(1530,51682885672985),(1531,127008962560183),(1532,131957436235919),(1533,1040449724912951449),(1534,3837305613436785328133),(1535,2250741493063529701382),(1537,15503704247),(1538,1153061707239252167),(1539,12953510063),(1540,69521536667095274670841990),(1541,14429905031),(1542,279805884713302022934367354884),(1543,106115154436246),(1544,69824827367449),(1545,508966138500735024),(1546,35738289086493),(1547,3763342978061292347396),(1548,7969961814378463568007),(1550,5192928265382676990855906528378902),(1551,1004372544080191591),(1552,9445746381771072995481),(1553,631422266376505428678762954924),(1554,130618134431408136),(1555,1044931882184147077),(1556,69825498578969),(1557,140204444623079),(1558,508960090381033489),(1559,614085967227608350223638904980),(1560,7969898751338826875028),(1561,7933005263191407771796),(1563,972868239959990405),(1564,1040449724912705683),(1565,77380624486820780614983845),(1566,1148541614467653830),(1567,544758907139040294228259405885),(1568,9482774990553374711958),(1569,9482774990553374711961),(1570,544996034964398118),(1571,2361457992901016723484),(1572,574473094970082794893888102536),(1573,972895730300788883),(1574,1837521980522930254),(1575,100616522317956),(1576,463918595274121235),(1577,33539064520742),(1578,2361467001749538906140),(1579,3763527634444456501268),(1580,77380144799411771899814089),(1581,257522661627167865630718369801),(1582,8892344070555641061533),(1583,1044935729871003783),(1584,118207768879236),(1585,954862087519248519),(1586,68916667735239912647229591),(1587,4169432590551519699012),(1588,508962288800735305),(1589,7969961813278951940243),(1590,8301994206003069091976),(1591,1076457079710187656),(1592,508960090515644445),(1593,85771571437601),(1594,1080973868241920017),(1595,1148541614467629206),(1596,508963937866604583),(1597,140203236270263),(1598,999917878961823879),(1600,1040455223679312073),(1601,9371981927318366920809),(1603,6107619353),(1605,5940558740996196384832),(1606,4464566973385440542788),(1607,47833118089224),(1608,53332622811168),(1609,1044935730676310151),(1610,3763342978061292322820),(1611,8486529194685113376822),(1612,436899197472735261),(1613,1071983720276877513),(1614,69825498456124),(1615,34155733477830425617817629),(1616,55313042229327946379411543),(1617,130857387729079),(1618,109960827248721),(1619,27203967239144242988359686),(1620,572019281996062758),(1621,2656412220204165152772),(1622,972865490711134353),(1623,2140065532221906542598),(1624,4169459613798484222000),(1625,972865490711134343),(1626,702614873888669749),(1627,999917878961954963),(1628,127555161342085),(1629,77379554481079565961142425),(1630,89160972565344795901444102),(1631,140754200109209),(1632,631422266376491898638158921885),(1633,47833118089236),(1634,127558852731015),(1635,35735805804564),(1636,1783478785128718412),(1638,382841706145816605),(1639,990909029500002437),(1640,66498890031625530464845957),(1641,391847256133115929),(1642,130857454854183),(1643,1148550411634647206),(1644,130857454854279),(1645,328776518169952263),(1646,118209782268057),(1647,972865490711109768),(1648,508960090381090833),(1649,436895898468089885),(1650,382835107062530056),(1651,1040450824424579248),(1652,8301994206003068993669),(1653,7969952794534355206277),(1654,423386197419933721),(1655,3210048751038498021398),(1656,5903665252851260653701),(1657,30829932951165349268873222),(1658,968391028141875336),(1659,7969961814378463568008),(1660,707149264137011332),(1661,65287787225962336325009542),(1662,69823350833177),(1663,28715308994614063085436932),(1664,752170963067977783),(1666,3394583752918373408805),(1667,257522057164140956479348129820),(1668,1080995317645164711),(1669,1842007985816510510),(1670,4685936917166730846270),(1671,1044934630493593733),(1672,8486502191785355886792),(1673,436884902143983641),(1674,161082346160172),(1675,463922444504834121),(1676,1035941177416278183),(1677,34156250045217882449068076),(1678,53330676514864),(1679,68010268698602296885616785),(1680,382843355748802585),(1681,34156176249234388490338350),(1682,140200686051351),(1683,454910297112125460),(1684,3726625153942532038681),(1685,17114986961677228093904426061900455940),(1686,222852783928994738480156295172),(1687,3726625148993857298457),(1688,382841706145816601),(1689,31435797993689342836023328),(1690,69826370871355),(1691,8781695141207252517064),(1693,508942496182009901),(1694,572019281995948057),(1695,508967238012370989),(1698,391843405828792327),(1700,34155991759278403043590172),(1701,468426593351049284),(1702,77380144799408472895103136),(1703,574469467639149535459931775058),(1704,554003234286264358),(1705,55313890842610679671480414),(1706,33551012273072582468943916),(1707,720662262310944901),(1708,4169432579004298559535),(1709,51682885427238),(1710,7969952790685863182469),(1711,968384431072133268),(1712,4169432579004164341805),(1713,968384431541919894),(1714,436895897461628957),(1715,1787975784867209222),(1716,90713400713236),(1717,86321931657353),(1718,123616465476733266517180420),(1719,1085494517682479270),(1720,441403896880578610),(1721,123709890871453),(1722,572024230267854903),(1724,454899300049461268),(1726,88859885128367218314625047),(1728,29319882602901317951209476),(1729,106115691372716),(1730,106115154411670),(1731,100064081666133),(1732,508966138500735047),(1733,574473699433001609407595872390),(1734,972895730300821651),(1735,106115154411686),(1736,53332622876701),(1737,109411541598340),(1738,69825297096763),(1739,1482852),(1740,819252),(1741,77077839584549018143350918),(1742,29140346839060),(1743,9187518997882446733463),(1744,3136216737647807332357),(1745,7969714102104837210246),(1747,454899300049502253),(1748,1153061707239137334),(1749,1148541614937350334),(1750,83568588398613),(1751,140754200355032),(1753,1148524020670898357),(1754,1153061705292882080),(1755,468430992873914404),(1756,1153061705292939424),(1757,98966247743509),(1758,15033163863),(1759,109413689081988),(1760,8855247886883912065045),(1761,1819489987679658030),(1762,9445746397715535339721),(1763,972865490711117969),(1764,9445818463006959935664),(1765,9445602257236074406041),(1766,1148554810284843191),(1767,1044941228905644168),(1768,127006546518188),(1769,743140671451734045),(1770,1044941228704317576),(1771,8781695141206782714022),(1772,1080990369707925609),(1773,572019281593180185),(1774,8486529178192438960152),(1775,14905478154053499658272),(1776,1148538315932745878),(1777,999917329071923353),(1778,572010484829126721),(1779,277331515607583399023986941996),(1780,3136252770842604445716),(1781,328780366661976081),(1782,328798508603834385),(1783,4169459613796068098093),(1784,292749920375586836),(1785,6715317451105015078933),(1786,1842034374364053553),(1788,140203236188332),(1789,122105234316143551899140102),(1792,30527775292244086690578438),(1793,990910679572848773),(1794,14905541230836763238432),(1795,66498779238544706290983045),(1796,32989308690452),(1797,1819489987679600669),(1798,72543814219048257260617760),(1799,8523143429417253658646),(1800,292763115857379348),(1801,51682885550135),(1802,423386197420032007),(1803,8560329682328992096343),(1804,3837287601237500936200),(1805,139650796011693),(1807,77380144799411771899838669),(1808,99516339626118),(1809,436891499951816733),(1810,1144000075715584033),(1811,4685981958111276752969),(1812,66498890031623881197068435),(1813,69826371108911),(1814,819740900598399009),(1815,25388807397082652290990086),(1816,1842001386330562566),(1817,117110874079296),(1819,8486529200182671515712),(1820,8855473069064907989020),(1821,8486403099393105141824),(1822,8855464081656862548032),(1823,38387859393796452441759781),(1824,959377231817392261),(1825,122604070223934),(1826,65289927183391671882604654),(1827,123709488226505),(1828,53330676514871),(1829,52231030382612),(1830,4686022494356280385556),(1831,141303955193952),(1832,103908211294240),(1833,631418941461512557183219908808),(1835,3320765255821773955076),(1836,105562780213273),(1837,896320791733518471),(1838,968380035039068307),(1839,3984965150914137202761),(1840,75318224404500),(1841,4685981958661636341798),(1842,69827176570927),(1843,382838957366747165),(1844,819738705199775877),(1845,572019281593229374),(1846,1148545463832207567),(1847,17593863946245),(1848,27808430148951556166459412),(1849,126457259958377),(1850,160950945708053964401347338262),(1851,7896071221203576725568),(1852,1148554810352017561),(1853,9408852905719489896601),(1854,50583239294995),(1855,50583239565331),(1856,53332488618047),(1858,1121528811856863385),(1859,2361444477154332344336),(1860,69826370822199),(1861,3984965149811403816965),(1862,136904298799297),(1863,1148541614467752086),(1864,105007051874329),(1865,140754200223945),(1866,1824004580007124998),(1867,9372026980913873797318),(1868,436895896656093206),(1869,1013428677844263047),(1870,1013430327178879111),(1871,1148550411634614494),(1872,140200686051463),(1873,88255274563524378078126124),(1874,105563585749045),(1875,17282053283484174114425687844971708448),(1876,7637744768020833730696),(1877,62569032400989367489888392),(1878,1044962121640239311),(1879,121510330744989),(1880,1040455223477985487),(1881,8302007727800624390277),(1882,53332488618013),(1883,328793011515498503),(1884,105007051874326),(1885,13745371881480),(1886,6936696433976968110220),(1887,391851654716334102),(1888,1013430327178879126),(1889,1085495066498482340),(1890,70126184012818127753871496),(1892,123160135065756),(1893,65287897924442826694787205),(1894,572019281996005467),(1896,136905372664001),(1897,999917328266616985),(1898,1148544910854856869),(1899,896276805966422114),(1900,67103352950386161726840915),(1901,69825498374169),(1902,807168341448901064183173947460),(1903,572010485164662857),(1904,127008962699399),(1905,72845455346594921403482248),(1906,3984965149812410785837),(1907,752167665137393734),(1908,292768064733552672),(1909,68010268698602297355378833),(1910,53331616145440),(1911,1008885487811174433),(1912,3984965149814021595209),(1913,959350843269857414),(1914,117108257235078),(1915,72846340893926240267346056),(1916,238706724847099912),(1917,2398355985746165424149),(1918,10810246937490304999433),(1919,40133852315665),(1920,126459139006569),(1922,131956831363177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2707304,get4 s2707304 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2707304 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x300c35686b70a31 0x52626f887b042e 0xe8c0a489430f9d 0x24c3388ad11522) (w 0x19cc400848909be 0x3984406813b130a 0x1ec40a487ce87d3 0x3a343f183e91c8e)) (q (w 0x36ba1f4c0931136 0x268428c443f90ce 0x1f843e782171806 0x132c1a78eb1087e) (w 0x203228cc0930abe 0xfa43fa851904f6 0x19cc40086711042 0x10fc5bc889a84f7))) (q (q (w 0x5221f4c55f09c6 0x1f3c4408d9f0776 0x1f3a0a4c09307d2 0x52409783e996f2) (w 0x9ec3c984e3087e 0x157c33f8101104e 0x10443e741019136 0x10fc25e852d1196)) (q (w 0xd3c419855f0996 0x32a472741498202 0x9ee1718683040e 0x10464338bd11c9d) (w 0x14b40a488270d06 0x132c1a784bd1066 0x52608080930abe 0x145228ccd310f9d)))) (q (q (q (w 0x17042de87f51c9e 0x19c441080e10abe 0x52440686731002 0x10fc5d488328a2b) (w 0x226c2af84df1116 0x38221fc8cb0f9e 0x19c44108e4f0b96 0xed226fc6731002)) (q (w 0x137c4b887931b76 0x19f4432855f0fea 0x203433988010126 0x52428a8827087e) (w 0x241c3d541018202 0x1e4c0d0800d0e86 0x2e5446587cf021e 0x15cc4338411104e))) (q (q (w 0x12f434188330a5a 0x4142af84cb069e 0x232c13d88268293 0x25c4356883311de) (w 0x2034082855f09c6 0x19c441080930292 0x524406859d1136 0x24e44d80930202)) (q (w 0xf92080c1e11b8d 0x1cc765414993da 0x9ee2918b7280e7 0x221a1a7c1cd0ef5) (w 0x225478043b58b3e 0x239441944118b76 0xacc32b864f0d46 0x894144825304ee))))) (q (q (q (q (w 0x7f416780991a1e 0xb6204cc35501ea 0x1f3c1958099040e 0x84406812f0fc6) (w 0x78c0f081a9020a 0x198407a815f03ae 0x94e03a8c268133 0x20f43fa8e931019)) (q (w 0x339c31242778b82 0x1aec3c942d9842e 0x9dc3fa8e851d26 0x200416c88270b82) (w 0x2c5415688210ce6 0x9de2dd86b90ce2 0x10fe41585bd0d95 0x1e4c0e6846311a5))) (q (q (w 0x203403d807d0ef6 0x32e42e58a5f0fea 0xd0c15088211b9e 0x300c6e888cb0192) (w 0x10fc4138217180e 0x16ec4158dcd1066 0x9da064c0931032 0x24c40c88330a6e)) (q (w 0x17043fa84cf101a 0x2c5416c8821104e 0x16ec0648671055a 0x2d44296883c84ef) (w 0x203408882770692 0x1fd474284cf0f26 0xb6440088270b82 0x2c5415688210ce6)))) (q (q (q (w 0x3262dd80c90ce2 0x9de0498021105d 0x1b3c3fa8cc91a9d 0x1441ee80150a16) (w 0x51424f810b022a 0x1224444837b027e 0x125409d84e90b76 0x206441780450952)) (q (w 0x141406043dd84ee 0x20f42b5803d085e 0x12242558c910ada 0x10fe06a82771032) (w 0x50c5f083db0959 0x1142448b4d1ada 0x3134544840087b7 0x10fc29a852f07b6))) (q (q (w 0x12241ee80d5018a 0x6dc41782771032 0x385a062c2771032 0x206441780450b76) (w 0x20621edc83304ee 0x20bc022827715ca 0xf6e41983db104e 0xb4c413859b10dd)) (q (w 0xf6c3e7832d0ed2 0x20cc29b80450b76 0xf6e13b8819105e 0x23f43de86790821) (w 0x1ebc08d87ab07bb 0x11424483db0fc6 0x20bc41980c50f26 0x23ba08dc2771032)))))) (q (q (q (q (q (w 0x20bc022848907ba 0x9dc08d86c31032 0x1eac4198537107a 0x23ba1edc2771032) (w 0x27ac006822d042a 0x4146ab8c2f01ca 0xab41ed81d5107a 0x14dc08d86c30d7e)) (q (w 0x206424a84a91066 0x20bc02285bb04ee 0x276a08dc0c50f26 0x299c62f8c9304a2) (w 0x20621edc2d1001a 0xf763f1827710aa 0x2ef473988cf1e09 0x217478044118b76))) (q (q (w 0x10440fc81fb07b6 0x14e439884118b76 0x9dc40c83dd0f9e 0x3143c9882f008a) (w 0x80411743dd8236 0x27ac1ed82ad087f 0x37e40938f051e02 0xf6e2dd841113b6)) (q (w 0x1f3c13b8b391031 0x1e4c08d83dd07b6 0x3164178045018a 0x46e05f80f11279) (w 0x32fc3fa85cb0d95 0x234c43c43db8f26 0x19f413b881906aa 0x337c6d143dd818a)))) (q (q (q (w 0x1a74601891e8823 0x20842de88271246 0xf7436287e30ce2 0x16ec31e82771032) (w 0xf6e06280e107b6 0x206424481d31969 0xa46c943dd84ee 0xf744b3888f19be)) (q (w 0x1dc27283fb07fa 0x118c22e877b0fea 0x3842dd83db089a 0x3143c982771032) (w 0x266c014800c87b7 0x259c2408bc719be 0x1e4c345807709ca 0x206407284e687bb))) (q (q (w 0x49c6c344ad84ee 0x132e3c984ad02aa 0x5542e0810513f9 0x3c10080271042) (w 0x2064490853701c2 0x1dc157822f04ee 0xf743fa85ed0f26 0x1f3a1eec0c51056)) (q (w 0xf74006821511f6 0x1dc34582070996 0x20ac35c87e30f26 0xf7606283db1242) (w 0x223c3fa85371125 0x9dc40c8ba9020a 0x32942b644cb818a 0x31413b8819111e))))) (q (q (q (q (w 0x32942728b5c89bf 0x15ac2868de50f56 0x1f3c26f812714ce 0x14dc1ee877b0996) (w 0x206435c89210fc6 0x20ac062879304ee 0x345c41343dd87b6 0x1fd406284a91372)) (q (w 0x12741ea894c8997 0x132c59b43d58912 0x25a413b88190a6e 0xf6c41580c507ba) (w 0x170407044898f26 0x30ac265c821104e 0x1fd424488330ce2 0x3143c983dd12d2))) (q (q (w 0x1fd21eec3db1056 0x39e43388c2b0996 0xf6c41580c50f26 0x1f8c6528de48913) (w 0x14343d581d503a6 0x9dc40c87f507aa 0x3bc4ef88ee87ab 0x56c2568b6d0f56)) (q (w 0x1e4c13b8819020a 0x3a1427287e3107a 0x14dc07083d500fa 0x20ac1ee84891066) (w 0x31413b881907b6 0xaac3bd43d58f26 0x8b40de81bb0fc6 0x1f40d484110096)))) (q (q (q (w 0x1f8c479877a87b7 0x40c0e481c7004e 0x223c66f83db0f56 0x1f42f884e512ce) (w 0x6c41ea41038352 0x20820e3c2771032 0x172c3e7882707ee 0x38443c80c90b8a)) (q (w 0x31433e82771032 0x6b46e540c986aa 0x1dc155822d0192 0x1fd40d481bb0ef6) (w 0x9dc40c80c50206 0x1f8a064c82b092a 0x20643c980c9037a 0x6f41ea40c984ee))) (q (q (w 0x1dea081c2771032 0x372c0d681bb0d16 0x40c3f186b9055a 0xafc13b88190192) (w 0xf540d480c50f26 0x382064c1c70f56 0x36f2064c0c90b76 0x2fd406440e184ee)) (q (w 0x31444d80c981c2 0x2e12070ca7f018b 0x2ffc44b41038cc2 0x1acc53841ad91da) (w 0x9de6648506838f 0x34344cc89cf0961 0x20321eac3a90a6e 0x379c2b740e181c2))))))) (q (q (q (q (q (q (w 0x14cc29e89051de2 0x19e44108a0f0ad6 0x1f8c0de85470482 0x19ec40080c5101a) (w 0x3c427543db87a2 0x4bc170850d0f56 0x19ec40080c5101a 0x4bc5cf8d5e87bb)) (q (w 0x19ec40080c5101a 0xf6e1ee83db0fea 0x3c441d8c611abd 0x19ec40080c5101a) (w 0xa2c54b8d9687bb 0x2c5c2b7853d193e 0xf743d5850d05fe 0x3924515836105f6))) (q (q (w 0x19ec40081bd0656 0x26c780428b8fea 0xa2411781fd03fe 0x1f40de832b06c2) (w 0x1fd4268828b0b76 0x19ec40080c5101a 0xf7633c8a0e8137 0x7b408f8db7041d)) (q (w 0xb3c11a857d18a6 0x1be438980f1061a 0x2bac2868c4d0f56 0xafc41089ed143a) (w 0xf441ee867b1002 0xd74122867905f6 0x83e0de832b06c2 0x1f8c1ed87cf0136)))) (q (q (q (w 0x83e10787e28137 0x329407881d30309 0x15ac2b687ab0a06 0xbcc33d8801162e) (w 0x271c4c1823f05ee 0x83c3e7812f05c2 0x2004062880d07a2 0x14fc3f181bd0cf6)) (q (w 0x320c2c09b1066 0x39c630820f9156 0x31440684d101ea 0x318217bc67b1002) (w 0xbdc6af82cf03fa 0x19ec40080c5101a 0x8bc3298a80861b 0xf6e2f7827515a6))) (q (q (w 0x1f8c23181df0ef5 0x6a4415828b0ade 0xf6c1de827487ef 0x29b43f143db8bde) (w 0xf6c1fb828b0a1a 0x2643e781fd1032 0x57c097812d18c2 0x203426883d11abe)) (q (w 0x1f433d8801018a 0x2840f5428b861a 0x84c5d2836b0626 0x343c11782cf077a) (w 0x2642dd81fd04ea 0xa2c097812d18c2 0x20bc17b8d5f02be 0x203433a84d100fa))))) (q (q (q (q (w 0x28633d8801018a 0x9d605081850fe9 0xd545368c7114f1 0x14b42aa881904ea) (w 0x2843fa86a30d52 0x2004062880d0d1a 0x1c404c428b8cf6 0x12f404d8c611032)) (q (w 0x314406869f06ce 0x36d217bc67b1002 0x155440c827506ca 0x203414582f70d42) (w 0xbde33d8801018a 0x9d4187836b18dd 0x56c0af80991032 0xb3c17b89eb001a))) (q (q (w 0x5ba17bc67b1002 0x12f417a817d09fe 0x4a405e8c6b02df 0x2004062880d05ee) (w 0x2f20bec2cf0cf6 0x20340ad89eb02de 0xb3c33d8801018a 0x2afc49f8a6c82df)) (q (w 0x26440c827505eb 0x6a40b78c610296 0x19ec40080c5101a 0x31ac4f54099859e) (w 0x20340be809902be 0x26633d8801018a 0x29e4286845d1d69 0x26c1aa8db514da)))) (q (q (q (w 0x200405087f51066 0x19e40a4414b8cf6 0xf740288077194a 0x19ec40080a10fea) (w 0x9d46c88a6c8293 0x20040a5868d157e 0xbd4400414b8cf6 0xa2a0b7c1a90cf6)) (q (w 0xd941b5816f18de 0xb3c0a58275061e 0x20640a5815302df 0x20341678099099a) (w 0x26633d8801018a 0x7546528ce30f55 0x1fd40c281a903be 0x52e33d88010142))) (q (q (w 0x31840a5814902a9 0x19ec40080c5101a 0x295a0a4c09903fa 0x2bb417f85930a22) (w 0x20d443e88e51402 0x1cb43d587cf0656 0x20cc11181a903ae 0x56c0ac87e30ef6)) (q (w 0x133408181011396 0x20844f681491032 0x7f40ff8c61001a 0x314406809903da) (w 0x200405087f507ba 0x7544b140998cf6 0x7fc410827510fa 0x1fd41ee816f03da)))))) (q (q (q (q (q (w 0x133440c81550142 0x264096806702b6 0x19ec40080c5101a 0x2414415409990ca) (w 0x77c0c241018fea 0x20bc3fa856f194a 0x143405081a90cea 0x3c43d5867b1002)) (q (w 0x174c40641038132 0x3d4073800d018a 0x19ec4008099029e 0x28620a4c1031032) (w 0xdf41c1883f0a9a 0x20cc19984a3093e 0x1fd401780bf0292 0x3433d88010142))) (q (q (w 0x1f8c04c80f501ce 0x526081881903c6 0x18643e78e0b1069 0x15344138b270e52) (w 0x20fc34a84f70a5a 0x20aa0a5c3330cca 0xe8c11583310bca 0xc1c29684bb18fa)) (q (w 0x20840ff8ee1104e 0x2fc199814b1a4e 0x27ac062880d18c2 0x6a433a882f07ba) (w 0x39c00680a10fea 0x78c3f1814f01ea 0x40c40c81e10ef6 0x1eac0a485090a22)))) (q (q (q (w 0x19ec400809901e2 0x20ac4ab8e1e8297 0xf14204832b1402 0x27042aa8ec10f9e) (w 0x140c0a58833173e 0x7843f1877b0292 0x53c081881903c6 0x3144068c610352)) (q (w 0x39c006867b1002 0x402081c09901ea 0x143404d899d0362 0x133440c80f10f56) (w 0x40c0ae84d3105e 0x39c4f580f518c2 0x2004062880d0132 0x1d1a04dc0a10cf6))) (q (q (w 0x3b7c080c48b091a 0x26c419811b0946 0x57426688190a1a 0x27ac006802f0206) (w 0x3d407387ab18c2 0x1fd404c80bf01e2 0x2004062880d0142 0x40424f40998cf6)) (q (w 0x1344034409b8946 0xcfc4294069825a 0x133409489ca8143 0x3c62df8a7281cf) (w 0x286207ac33f1495 0xe042518d27082e 0x40e10b8dd48203 0xa1a08dc0f302bd))))) (q (q (q (q (w 0x10605480ad0082 0xf8a054c3a910c5 0x1d54380844b1c32 0x31620a4c61f0ea6) (w 0x77c46d414b8d62 0x5f61cd84a682df 0x25ba0c2c075159d 0x1e467d41ff837a)) (q (w 0x1aa203cc4bb077e 0x34d444f42238c6e 0x3409988ca84eb 0x85c156872d1972) (w 0x19a4584428b8bba 0x514693805b1dfa 0xbde35a8a5a85eb 0xe1a17fc12f16e9))) (q (q (w 0x112c0a28143021a 0xc1e51b84010e56 0x1e2186c44f0ad9 0x3bb4183407989a2) (w 0x169a183ca2b063a 0x181c1b0826304ce 0xdae08884b08627 0x4442488e6f0761)) (q (w 0xdf629c81b710c6 0x10fa183c1b7060d 0xc4c366439b80ea 0xf1619486cc8763) (w 0x22e21edcac71239 0x70417a43dd8656 0xfde0898cda85eb 0x2802208c5231dd5)))) (q (q (q (w 0x7ca244c32b0372 0x101c56b41f39dfa 0x191c1248e868923 0x10cc5f244ad8c86) (w 0x274441f86930612 0x128c332848b0816 0x14342b480dd11fa 0x15b41228d548867)) (q (w 0x293c5128a491922 0x6f41b089ef15ce 0x155c4d244cb8666 0x138e4ce87bc89bf) (w 0x21c2272c3351a55 0xc3c3de44e78aa2 0x11f42ed822089d3 0x3a7474d84088443))) (q (q (w 0xaec19b82f089d7 0x143440042f18d0e 0x20fc5a48be4866f 0x142619d8c1689ff) (w 0x2602288c4f70019 0x14840be451591ce 0x13de09684f682fb 0x2034297c0c51001)) (q (w 0x155e062880a8a8f 0x322b8c5590921 0x3ee07d859b81da 0x87a26dc6b909b5) (w 0x133c2a3427d84fa 0x136c3fa85eb162a 0x9ca26dc82b0fea 0x9ac30c820911ee)))))))) (q (q (q (q (q (q (q (w 0xfb4511459d867a 0x82452182728b4f 0x82619e826b0c32 0x9ae2ac816b1149) (w 0x15ea139c3bd1879 0x311a2e2c1dd0a46 0xb5c16a857d04d2 0x18666b388968afb)) (q (w 0x215c16b82690bcd 0x156425e45e7856a 0x9be290826e8c3f 0x54205811319fd) (w 0x15bc0a2848d0916 0x24ec5b5893f027e 0x102e0e1850d01a2 0x24fa31bcabd14d1))) (q (q (w 0x358a327ced30a5a 0x22546ec4653825e 0x178408146618b76 0x61412986088207) (w 0xab42f78b530736 0x2aaa0c2c47d0d7a 0x13240c246798aaa 0x19fe15489e6830b)) (q (w 0x17bc03a81031139 0x11f41ca8403000e 0x26d43de4103830a 0x94c1cd8608830b) (w 0x1af415685ef1b92 0x1022081c82b0206 0x1af41a48a5b16fa 0x2f8c2528c5884a7)))) (q (q (q (w 0xab4508884f0892 0x135423e86bd0bde 0x3b0a1cac5470812 0x8e412d863b042e) (w 0x17bc5088dc90c12 0x101c33b86bd055a 0x20ac2a3839504a6 0x297c760840884a7)) (q (w 0x2b2a1cac4c91c8e 0x1324098898d1d82 0x40c1ca82528737 0x19744c8863a84a7) (w 0xaa44f386030bb6 0x11f435e8d850472 0x9ba154ca5f0806 0x3a8409b426f89aa))) (q (q (w 0x9bc0f180b90aba 0x1af426a8dc51346 0x4de2a384050806 0x284433f89db0c75) (w 0xab42f788cb181e 0xaa409b84030d7a 0x1fd4415810304a6 0x4de33d87bc8207)) (q (w 0x70c33d893f1001 0x36140fb8a7a84a7 0x20ec0068a5f01d6 0x94c3d58a6d1816) (w 0x1a343de80e1157e 0xaa604c879284a7 0x40c40c87bd04a6 0xc3e108830e84a7))))) (q (q (q (q (w 0xc3e18789b11065 0x20cc1a486b31145 0x1ef44158253061e 0xc3e648851684a7) (w 0x34b214fc29f06e1 0xbf4421439581a6 0x12162208484880b 0x28a2252c0931031)) (q (w 0x111c1f58bdf1daa 0x177c44085b119ce 0x1a74142455d842e 0x16c42ae844710f6) (w 0x85c2ef82df1102 0x12d434e86828abb 0x232c2238d9f050a 0x177c16f88810b62))) (q (q (w 0xa163e7855d042e 0x1602211c4230909 0x297c288447988f2 0x60627e8180890b) (w 0xfac1528c651451 0xb6431288cb077a 0x85c34183730b6a 0x17643e786750ce2)) (q (w 0x32e400642d9850a 0x1764491821d0ca2 0x1cb416c84a5050a 0x1f3c40682170f9e) (w 0xb663398546850b 0x2212142c2850952 0x41445a437394be 0x13f60878efe896b)))) (q (q (q (w 0x49609283ab0961 0xfe42d98a9907f5 0xcb472184b88a23 0xb2c08f88f08abb) (w 0x160615a8ba9058e 0x16ce5d481050981 0xb1a2ecc0091cd1 0xacc0af81d30e72)) (q (w 0x8ac0f681f9004e 0x4a400680711972 0x1a6c25c84bd0966 0x20cc6158b0d0c5e) (w 0x1a0c14282b506aa 0xace2ef8cc509a6 0x26545ef85ad0eb5 0x180e04986c48967))) (q (q (w 0x1a342ef868306aa 0x177c49184a48c13 0x4a472184bc8c4b 0x15742d68cb9001a) (w 0x1824312860b0ca2 0x1a0c66282b3065a 0x19d43de879309a6 0xace16c85df050a)) (q (w 0x1e4c26981a50fc5 0x3a5a0d2c2b305b2 0x248c0d288170966 0xacc33886830cea) (w 0x177c3c984d31d5a 0x4a425e41a585b2 0x6960d284a48567 0xacc25e812d0019)))))) (q (q (q (q (q (w 0x157650e87bc8967 0x16b64be8db312f5 0x177e2b684ef0a2d 0x12e021804b0a21) (w 0x11e2288c5f9101d 0x11bc204447983b6 0x11be0ed84791352 0x18da23ccc750ef1)) (q (w 0x1b72304c1c30a1a 0x98427c462585fa 0x18be2cb82070dba 0xa1231dc10f0281) (w 0x226c0d288011262 0x34420d2c4a50ce6 0x14aa142c4b9180a 0x2b5c35084030882))) (q (q (w 0x183457a44418922 0x3242c185bd036e 0x219c26d81a5104e 0x200444d87e310f6) (w 0x2302064c6711042 0x30da248c653025e 0x81c587822d06da 0x1f42488ec51952)) (q (w 0x209c2a387930552 0x19c42f881a51042 0x3243f1887b09b6 0xc8e19183c48193) (w 0x1ef21e2c3971b15 0x16b43de4317862e 0x28f42aa8ad68923 0x16b63068a3a8a57)))) (q (q (q (w 0x10ea328c3211489 0x3cc46c443b874e 0x7641588bac8ceb 0x149c2628e288563) (w 0x3a040c988568a4f 0x1a065308d588cf7 0x502345c12f1159 0x16da34dc05b01a6)) (q (w 0x162c49445b78bb6 0x162e06b866b0cd2 0x132a2edcb1317dd 0xea43b144cb8a7e) (w 0xc3629a830c8d3b 0x101e20385591ca5 0x1a7e30a8a4d0c8d 0x1a461d485c70d21))) (q (q (w 0x3842356c24d13a5 0x39ea35bc1c1019e 0x4b454646bb908e 0xc6e18d87bc8d97) (w 0x1ef20fbc1f70f79 0xc543de42038406 0xb3e16787bc862b 0x1ef207cc0f90f79)) (q (w 0x7f43de40eb81d6 0xc7e15f831e83fb 0x2792102c2bf0409 0x29fc3de4717857e) (w 0x1d0e53687bc8e63 0x1ed23aac2bf18c5 0x20e43de475b857e 0x1da615f87968ec7))))) (q (q (q (q (w 0x3f23cbc2bf1b81 0x38843de40fd857e 0x26604c87bc857f 0x1ef2154c2a90f79) (w 0x19843de40e181c2 0xe244618a3e8cc3 0x128433689288713 0x101a00ac0150026)) (q (w 0x1d5459e47b1899a 0x37c6d082cc8eab 0x188606886208f6b 0x14aa3dbc05d1df1) (w 0x132455d452b8992 0x1f862628a3c8f7b 0x20820a5c5550295 0x2dcc2cd480f8cee))) (q (q (w 0x209c52081028b37 0xe8c33b83d11042 0x9bc2648c4b077a 0x20a477382e29073) (w 0x19dc41c88311046 0xe8c05c89910ce6 0x9bc2648c4b077a 0x20ee4c888329073)) (q (w 0x1324668898b08d1 0xef45208826907b 0x2084081883d0746 0x2aa433b83d1001a) (w 0xe6a41dc83b0992 0x1e4241cc83b1072 0xb923c8c8311742 0x6bc1ae83211dce)))) (q (q (q (w 0x20c63d688231052 0x1e444188ba10f25 0x149c33980e90e72 0xe8c1de826f0fc6) (w 0x2634098839b0aaa 0x19dc2648137196e 0x954496439b9072 0x15e430281e70472)) (q (w 0x27e441985550296 0x8c3d5842d035e 0x342cd8ccf003a 0xe6c7238aa90cee) (w 0xe4409b826f08e2 0x95641c87e30992 0x29c32b845b0d81 0x15dc2bc83fd03ce))) (q (q (w 0x79c360857a885b 0x10b423e847f08b6 0x8c0b6823d012e 0x129c2a78501003a) (w 0x9ec66783970812 0x391c2648aa90ce6 0x3412a839b1072 0x5b61cd84c91552)) (q (w 0x9540b68c810811 0x3204413416d9c8e 0x320f3ce470812 0x20f405c83f50086) (w 0x9bc4138a8d077a 0x13240f384710722 0xefc56c84be83cf 0x346678134847b))))))) (q (q (q (q (q (q (w 0x8f4137816d0172 0x95626484710722 0x20bc6ec85151065 0x14b41d1882b0b2e) (w 0x95474789b3097e 0x132433981e70cee 0x20cc5c6879283cf 0x3a400642558f9e)) (q (w 0x952216cccf0737 0x79c0a5813702da 0x11c41c8823d085a 0x12fa0a5c26f0992) (w 0x4d40f3cec11596 0x52c0b684c909d6 0x132405c81e682db 0x3205cc16d0296))) (q (q (w 0x333c0a584c909d6 0x3205cc0b901d2 0x2e427584a7072e 0x140205cc4c90296) (w 0x10242a784bd0176 0x13240a58e470172 0x102456589868173 0x2e4290851b0992)) (q (w 0x52e12483ce8173 0x12e20b6c5590d41 0x5ea11ec3e707e2 0x6c44b7417b8aca) (w 0x6060c081888493 0x62e0c5818d05a9 0x155473d841f10e1 0x956359829e831b)))) (q (q (q (w 0x15ac22a85330e51 0xc8c425429f8ade 0xc8e06f8bb911da 0x9c6136827111f1) (w 0xd121e7ca191a51 0x148c40c43e783ee 0x107c29443f18e72 0x1dec2ff8818885b)) (q (w 0x24d222dc80d1056 0x1e4a238c1a906f2 0x13472d434f869e 0x242c1da8bda88ff) (w 0x34c29b811719da 0x13ae3598ae2876b 0xdf2280ca5f05c1 0x25dc255437d990e))) (q (q (w 0xebe29a860f075e 0x1b52255c4d51a3d 0x117c43b4515806e 0x149e58981428a43) (w 0x3822294c53f1491 0xf64189454f85fa 0x15de12188ec8acb 0x35422bcc5db0e55)) (q (w 0x17fe306869f18f2 0x238a302cee906b9 0x98c6a8465781ba 0x170c2d2469f949a) (w 0xdc02980350e66 0x2c4c24e81430cd2 0x39c406a83870e32 0x13021c3c4010e56))))) (q (q (q (q (w 0xec42b449d8262 0x307c76c403b91f2 0x2c7a350c60d0cca 0x117439346c18746) (w 0x352c290805e8e33 0x359c002872b0db6 0xd6432345218196 0x40450f843715d6)) (q (w 0xd662e5845d07be 0x28c41ac80d70a41 0xf7c01b85f70b96 0xe221acc5cb08ba) (w 0x7b46db438981be 0x93e1278ee48a43 0x2c7a2e5cd0510f9 0x10bc58f43b7876e))) (q (q (w 0x34417a442f87ca 0x172c53e83ce85eb 0x2bf41c0858b03e2 0x2be41c08d2f1232) (w 0x2c7a1e7c2b50b06 0x1b722e5c035007e 0xec64a46478076 0x1cce19a88588e4f)) (q (w 0xa7a3c8c2071951 0x155474f429f9dda 0x20e62e08e5e9063 0xf941ef80110a29) (w 0x42408986c88a2b 0x339401a88b49077 0x1b9c378883b12a6 0xcdc3d546f18242)))) (q (q (q (w 0x20f64a787c2866f 0x210e2d88d9b0b69 0x1f1c3e180210f89 0x1bc615a86f0908f) (w 0x11e2290c3810a41 0x11743e644799266 0x77c0aa812f0f82 0x14343ce484b88f2)) (q (w 0x77c031484f8fce 0x214e2e1804480c7 0xd7e094835f19bd 0x306452881a10019) (w 0x68626981a5025e 0x28840568443012d 0x1b40ef8239054e 0x25c38b836e80db))) (q (q (w 0x28c05684430506 0x149423b8cba812f 0xa9e0968cb28507 0x1f3a064c0c90fe9) (w 0x209c1e881a10b5a 0x31440684a5034a 0x134c24a83550192 0x15aa064c0c5101a)) (q (w 0x6a40ea8337157e 0x129424a868d0192 0x17c45aa87f48193 0x7543d5833701ba) (w 0x1a0c25284950132 0x19c4410835510d6 0x31440684d30192 0x57c13e8bf08887)))))) (q (q (q (q (q (w 0x2d1c4f5800d06ee 0x110c1af81a1054e 0x20cc1aa886b0d06 0x31440684d30192) (w 0x3244358e93034a 0x326062880d06aa 0x134c0648ed11055 0x3263d980c5101a)) (q (w 0x1f020d0cb3f1055 0x22943e3876b17e6 0x2e3c25f8dbf0a5a 0x4b40ae806303c6) (w 0x892031ccf5001a 0x225c41581ed055a 0x2640d487f51652 0x14b445281e31032))) (q (q (w 0x33d45c78b97097e 0x56c05f815d00c6 0x33d40068063825a 0x30e4006412d89a2) (w 0xe8c1038cee854f 0xd7e08b85af0b62 0x110e35188990841 0x10222d6c2e91539)) (q (w 0x44c65545af9166 0x44e09f81450212 0x1cea351c4cd0d75 0xcc1ae86b704ca) (w 0xc140a2813f06c6 0x5c0584265819e 0x1eac6f887e28163 0x9ee26a827a8d6f)))) (q (q (q (w 0xc6c0448ebd0301 0x6d43c441818476 0x6f4777423b837a 0x1aee0da82a88637) (w 0x1d9e3b381cf0ee5 0x7460e581d10f11 0x1dae2ac855b0811 0x342c44f8a271605)) (q (w 0x386a3d9c1bd0606 0x139e28d84d909ce 0x3a8a42ac3070f85 0x227c3778be91bf6) (w 0xdc6c48c4d0e52 0x14142858a1b07be 0x1924148864304ce 0x1bbc75143df88ba))) (q (q (w 0x14142858c4d113e 0x40608088388ddf 0x128242dc0bf112d 0x164c2fd835d058a) (w 0x1ca43a5874f131e 0xe04518831d15d6 0x1d9a2c9c2b51b4e 0x74c5a241d183a2)) (q (w 0x1d3e26a89a28bf7 0x12aa158c47b0561 0x156c52a447b8a46 0x636266818c8957) (w 0x13aa12ac34b04a9 0x76414e434b8696 0x13ae3588678853b 0x2a2a036c00700d9))))) (q (q (q (q (w 0x17347784679834a 0x217606f8a3e8ecf 0x5ea133c2670d3d 0x8cc751417b8ac2) (w 0x15862df8bc08467 0x3282217c5cd085d 0x35400a469f8b86 0x3562c186a6802b)) (q (w 0xd72304c0d10c11 0x112a353c3611cea 0x1f41fc485f820e 0x313c3df486389a2) (w 0x5360a6822e90cb 0x163a433c3491145 0x85c16e486b8cd2 0x21c6108831090df))) (q (q (w 0x2e42aa83cd13d1 0x293407143cd8986 0x21de156837881c7 0x325243ccc451041) (w 0x1a6e01f83a90d36 0x21ee10b85dd0451 0x58c0d34887855e 0x2d7c3f1881905ee)) (q (w 0x69e40681111986 0xb8a17bc5b51ce5 0x222633b85470266 0x3c02445c4cb0fc5) (w 0x222610a88890782 0xbdc026c04d05c5 0x1f8a444c2151112 0xa241568e5911ca)))) (q (q (q (w 0x1e4c1008229110e 0x20cc171812f14be 0x3aec3bd488799ae 0x4bc52f879300de) (w 0x89a447c051020a 0x224e1568d8503f6 0x7c44ac72d0019 0x1a6429689b29133)) (q (w 0x51440c8dad1002 0xccc3c981b50996 0x227603888949137 0x223c44987e31136) (w 0x111c1e4888700a2 0x335c41985b10c16 0x283c73982f7032a 0x1d444a42f7809e))) (q (q (w 0x223e33b8547110f 0xe3239ec66d0e79 0x321c6c4a10826 0x223c396822b0402) (w 0x223e17b86770a8e 0xb7c45d8c111065 0x81415482530fc6 0x206413d87aa9127)) (q (w 0x7aa2dcc5b91636 0x2eec0af8eaf055e 0xe5c26e8ccf045a 0x2a84419489591aa) (w 0x22543c987e30b72 0x7c0fe802711aa 0xd3c0a1401f9ade 0x2064028807b020a))))))))) (q (q (q (q (q (q (q (q (w 0x2f2408188d505c6 0x20341e8813b1546 0x1e4c03e822c804f 0x7c44982a5004e) (w 0x3c0450582f707a2 0x203444788210b92 0xbe2013c227003f 0x22ec17280bb1ca2)) (q (w 0xa2440681cb1792 0xabc3bd82ad0fc6 0x2ee152829b047e 0x32172c07d0455) (w 0xb943c980bb17ae 0x282c17b801f004e 0x1d452f401f911e 0x18e42628a8d07f2))) (q (q (w 0x3c0417b801f077a 0x11f43de401f911e 0x9c2658818804f 0x188c41988d50fc6) (w 0x51205dc5470b6e 0x221c05d41d183a2 0x282c780801f0a8e 0x151a00fc2f7111e)) (q (w 0xd467240bb9106 0xbf470040359506 0x21a41368035195e 0x40217bcd7913ba) (w 0x29ac7534101874e 0x73c31b850b0a0a 0x32f46be42f98b06 0x51433582b900ae)))) (q (q (q (w 0x1f8c35b81c116fe 0x16e60b9813b1b5a 0x354c30686631c99 0x1bcc419882b17ce) (w 0x206400289d901b6 0x18e61688307146e 0x258412583b10dcd 0xec633587150592)) (q (w 0x1ba400282b912c1 0x1bcc1d88be68dd3 0x1f8c20282f70dd2 0x41402d80570c72) (w 0x4ec6d6813f028a 0x16e43d581b505a2 0x2ff217bc7e30f9e 0x34544b043b1802a))) (q (q (w 0xad41e7830315ee 0xd5420282f7108a 0xbde1d8813b1b5a 0x4fc2be81791cf9) (w 0x16e61fb883b0d92 0x1a6431cc54d10fd 0x399430a86650d0a 0x14410b82248dd3)) (q (w 0x18340f68ce5104e 0x36542d689290326 0x35c3748237056e 0x20cc6c182410642) (w 0x206406d882b0692 0xaac1b781b70f56 0x1ba63f181a905f6 0x2442f98bd5034d))))) (q (q (q (q (w 0x2b405181fb0aea 0x19423d822d044a 0x5c40068b91042a 0x61c05f80ed02c2) (w 0x20042918e070312 0xd0c190829d0dd2 0x36c2528d830112 0xaac1b781b71032)) (q (w 0x1f8c3d581a905f6 0x3b615f82ce80cb 0x19407081f713c6 0xaac1b78d830112) (w 0x1f8c0d487ab05f6 0x1940d9877a80cb 0x5860688c2480cb 0x9940a280130599))) (q (q (w 0x7a0b8c0cf060a 0x61e10b801f9112 0x1b4a0b8c1c102e1 0x127a0c4ce951cfa) (w 0xa6c11f41a790d6 0x359c16541c1854a 0x82c11486ff03da 0xa2414882fd040e)) (q (w 0x2e4c1ae8af712ca 0x99619582b5037a 0x56c5ee83bf1655 0xa6e03e84d1025e) (w 0xefe00384dd0789 0xf221e2c07d13e9 0x11fe4408d8308fe 0x20343d786b51065)))) (q (q (q (w 0x17ce07481588aeb 0x572374c07119d1 0x17ca435ccdf1406 0x270c43545f3824e) (w 0x383a2f9c5f30dd2 0x152c0b2c21702ca 0x220e3b287ce90ff 0x1fd243fc82710fe)) (q (w 0x152e43f854b1c4e 0x89a43fc01703e9 0x2e5c59848878402 0x12ea444c12f05ba) (w 0x41429686631dae 0xcfc42b88b10d2a 0x19c031488f8c1a 0x85409982dc9127))) (q (q (w 0xb761818d3a8267 0x50244ac0df1929 0x2dca01ec037007a 0x147c13541419d5e) (w 0x9ae3f08141160e 0x1dca28fc12f1701 0x226e45e81d30912 0x228e3e38b791861)) (q (w 0x12ae2558b070b5d 0x170c03e8813077a 0x5a405e45af8b76 0x12fc4c983ca817b) (w 0x5a65c181a5025e 0x3422355c6ab1755 0x18f44a289b1147a 0xf440d284db0d5e)))))) (q (q (q (q (q (w 0x10242ad84ba9157 0x357225dc61f1596 0x10a405348b580e2 0xabc11683fd04fe) (w 0x29e23a84030bde 0x7aa201c8a906b9 0xabc11740a7814e 0x11d61a485008853)) (q (w 0x292a45cc42d07e9 0x2ae245ec33f1686 0x354c722852d040e 0x2f2c03148c18c1a) (w 0x1c4494063800e 0x8ac15082049127 0x178c23948c3845a 0x2e6c3d144738726))) (q (q (w 0x22c454983308bc7 0x2fc5ee85e29163 0x233e675886a8bc7 0x1a0a222c4451a31) (w 0x10c02346c58d8a 0x234e10b889c808f 0xcc630687350661 0x1cd610b85dd0459)) (q (w 0x225a036c08500d9 0x22b200cc01b0032 0x64c1ae4085824e 0x66e4db88370336) (w 0x2242214c06f0851 0xf2c26048378cee 0x236648184a2915b 0x1e1246dc0dd16d1)))) (q (q (q (w 0x2d2a473c7d51262 0x160c41c8db715fa 0x4bc1e58de091e3 0x238a479c5591da6) (w 0x143447148f785f6 0x1bfc1388b7a920f 0x238c73e83010d9e 0xad444b885d03de)) (q (w 0xe8242ec0dd0b06 0x378455880430c02 0x1c45284090ab2 0x10e326864b0016) (w 0x24921d0c3490265 0xaa4274847101a2 0xe0c42644718f56 0x238c2518e7d0612))) (q (q (w 0x11c406e885d112e 0xbc4138e730696 0xab43fa87ab066e 0x12542a383a10f9e) (w 0x188c2ee8cd88697 0x85446a434b8696 0xdd2238c06b0bde 0x95c10243758642)) (q (w 0x2ad40b684088c97 0x25745b2464d8c46 0x19dc780484d8f56 0xdc41f382ce9217) (w 0x248e38b8254923b 0xdc2496c4c70965 0x1eac06e834511ee 0x87a47bc2ad142a))))) (q (q (q (q (w 0x279c116840911e6 0x17bc03e8bb10c9a 0x35a411248f3855a 0xd2413e89338f9e) (w 0x17944f688da926b 0x24d41b88257045e 0x248c47987ab01ba 0x208212bc2ad142a)) (q (w 0x7b411385e516aa 0x2143e7821f112e 0x37412b8071001a 0x248c47987f50f56) (w 0x234a12bc2ad142a 0x32da46dc73500ce 0x34222c98d088a 0x19c0388153113a))) (q (q (w 0x22d4082895282a7 0x33d4112800d040e 0x84c31348b5898e 0x41466346278bba) (w 0x1972479c3a318ee 0x1ce432b465d8382 0x7cc1f246578f56 0x2abc12688f1152e)) (q (w 0x27b443e86d71616 0x2ed20f9c7f51042 0x322e9c5550ba6 0x30f236bc74510c2) (w 0x2dc4292851d1596 0x7600e807e8a3b 0x1fe2b8818d0811 0x14963c98b870f9d)))) (q (q (q (w 0x12cc243806d125d 0x1a8c2668e7b031a 0x794248406d8aaa 0x1fe351807e890f) (w 0x1022248c1e306f1 0x6360c686a30f62 0xc7c27384df0811 0x12446108d4d05e6)) (q (w 0x136404c81e3142a 0x11b420442f3855a 0x177415681c70842 0x1dea0e3c6230f02) (w 0x78c2f9431f89fa 0x10432e446d89b2 0xd0c6c1825f04ba 0x79424189af06ee))) (q (q (w 0x1eac3db877b0083 0x102212ec2ad01b6 0x78c4d389a90506 0x89c4628c2084bf) (w 0x1774156849108da 0x15ec28d84688507 0x1d3c3ae84d50afe 0x10c10f82268687)) (q (w 0x1554558867f04b6 0x18ac5d88b530442 0x17bc23e82ad0cbe 0x2ac21180a28087) (w 0x182c5fc88730512 0x4cc5ee87a28443 0x2804149832113e2 0x28a099c7730636))))))) (q (q (q (q (q (q (w 0x8b412c8ea904fe 0x28e03b82a3045e 0x7e617181f9189d 0x1e0a12cc52d158d) (w 0x96e3e387c110aa 0xa8e4aa86d31bbd 0xc6e3ea8e990f09 0x1fe2211c3a307a5)) (q (w 0x1b1a26ac7e9060e 0xc846ef44df8cfa 0x28ac29687290d4a 0x139e7768b29063a) (w 0x20aa28dc7291bbd 0x20040de87f509ce 0x139e40c84df0fc6 0xaa22bdce770fa9))) (q (q (w 0x10022f9c7f5060e 0x17cc400465d9bea 0x1eca273c4e71032 0x126c28a467f85fa) (w 0x4c50d46a38196 0x4643a7c6d50e8e 0x274444b857d023e 0x3bb42868c4d0d46)) (q (w 0x117415a856f1456 0x34fc30784008ebb 0x179c282850b0d46 0x11740c883351d02) (w 0x179e4e880cb0f6a 0x313421dc60f0875 0x63c0c98be90ad2 0x27442f388570076)))) (q (q (q (w 0x9146b045e788ba 0xcd419d82368f63 0x14143a78c4c8ff3 0x1d3c35189268e9f) (w 0x141421d8c4d0e8e 0x63c0c981190ad2 0x1ec43fc88570076 0x11743ae81b10bce)) (q (w 0x10ee33d856e831f 0x4c245871907c9 0x6444b84a30942 0x19041f245e781be) (w 0x20e41c0842f0d12 0x17c119871b06b6 0x1b9c37f8ddf1b86 0x1b2436786d30db2))) (q (q (w 0x82c42b82dd0232 0x2bdc4b2832b0912 0x8ce15a8b7f0bce 0x48609085b90dcd) (w 0xf96195810f0d4d 0x28a217c43510d1 0x1dec41081d30bca 0x3bb444f8aed14ca)) (q (w 0xd741b082fd1456 0x209c3d58bc50642 0x276c120831d1aca 0x1f3c3fa8547025e) (w 0x39cc0de84e70132 0xd8c1218322886b 0x1c52191c8ed13a2 0x29ac1c1849b03ea))))) (q (q (q (q (w 0x1bac14f86ef15d6 0xc0c17e8dc30dfe 0x209c2c98af70646 0x26431e82b50fea) (w 0x39cc0de843509ce 0x1fd41838792853f 0x35c214fc29f0647 0xa7c400438389e2)) (q (w 0x10d621d8568853f 0xa7e40c829f0fc5 0x10ee2aa82ff0f9d 0x20aa273c29f0a8e) (w 0x139c09d87ef0466 0x23ca119c8270fc6 0xbde3c982f71b5a 0x139e3c98d2f1041))) (q (q (w 0xa7c3f7823305ed 0x16e60b887aa8467 0x8cc41346418f26 0x8ce3fa87e30a8e) (w 0x1bf4170844b1219 0xd8c1908291146e 0x2e8c3e786bb06ba 0x1eaa33dc82b0f26)) (q (w 0x2d3c17a81ed01da 0x65441089ed0b06 0xf92076c7cf1816 0x1e4c07683e5836a) (w 0x1fbc04c867b05f6 0x3b61198547104e 0x5140a1810d1d29 0x1bf43818a370896)))) (q (q (q (w 0x1f8a119c1b5065e 0x3b640087f501da 0x155435884cd0509 0x19ec17b88268cf7) (w 0x1fd4739829f01da 0xc9411942f78a8e 0x2bf42458a528467 0x2fc2c188391a4e)) (q (w 0xb3c0f9882113da 0xd741b082fb032a 0xaa441387f50466 0x13ac35d824103ee) (w 0xaa20f9c63d0f9e 0x39cc0f9823387ca 0x151c17b80ed053e 0x15240a440ed9002))) (q (q (w 0xdac64389790626 0xea42e38111036a 0x3b43f1414998a2 0x7ce1508b3481db) (w 0xa7e076868b0f9d 0x20ac413818f0fe9 0x1fbc1aa829f1032 0x33c20c7c0ed0132)) (q (w 0x214097800d13d6 0x206214fc1d50742 0x23da0c7c18f0646 0x26419b834b04ae) (w 0x63c35982ad142a 0x8ba0c7c81901da 0x1e4a12bc9db03f2 0x63c19142f79262)))))) (q (q (q (q (q (w 0x15546d4418f9032 0xc5c6dc43138d6a 0x482191c6b503ba 0x48648c8845056a) (w 0x179c1a5c1770945 0xf3c09083ed0032 0xc7a1b5c7931b5a 0x209c3c9836b090e)) (q (w 0x1ad403f83551056 0xf3e74886a486d7 0x63c3f7836b0625 0x1f3a189c7f501da) (w 0xc4c35a879304ba 0x976076818f031a 0x9741e7818d0f25 0x3b40c785550d6a))) (q (q (w 0x9f400e822484bb 0x121c1b8891d01fe 0x2974191831503ee 0x3b415686b50132) (w 0x7412e87f4803b 0x63c2aa83131562 0x4444b401d81da 0x4600c8a1b0026)) (q (w 0x238200ec01d1001 0x171c3f540ed83aa 0x63e062880c81ff 0x262212ec1b10f3d) (w 0x28541508299068a 0x742a3427d8d6a 0x337c034800c803b 0x2b72189c4d11356)))) (q (q (q (w 0x3bc645800d0a5a 0x1e6a1b5c4d101ca 0x1f643ef836b0c9e 0x1344621436b8352) (w 0xd74146867e879f 0x2c741908a2b06c2 0xa6c3d48a47079e 0x1f467b81a91aca)) (q (w 0x276c11c801d09a2 0x74c09943cf825e 0x1e8c18284028267 0xdac1e788150266) (w 0x33dc0d4851f025e 0x4ce00e84d100fa 0x312407280a71595 0xa940a681fb03f2))) (q (q (w 0x276c30f81330bde 0x1f3c0978cf70a3e 0x29e00e84d100fa 0x51c07280ef041d) (w 0x2de40ad413389a2 0x51e18984d10266 0x227c107c60b1a7d 0xc8419d83350d52)) (q (w 0x4cc0ad810510ae 0x28ac296853d08c6 0x1f7c645876d148e 0xc4c0e981a909a2) (w 0x29c00e807d028e 0x291c33f835c8267 0x2bdc0de832b1456 0xad466687a90f4e))))) (q (q (q (q (w 0x184457c88e8828f 0x19a418483010032 0x23f47338e7d0946 0x1f7c3cd80dd0a1a) (w 0x4cc0a382b50fba 0x1a42f14133814e 0x33343d1889b1146 0x134409987d9102a)) (q (w 0x29c15a82d1003a 0x7b442d8c3080d3 0x215c1038229020a 0x2e4c19589650512) (w 0x1bfa099c4d100fa 0xbf40a3c1ed0c32 0xec1ae82070452 0xcac4b28289051e))) (q (q (w 0x6a40e9877b1726 0x1f44138af70266 0x4ce2f787e3056a 0x4cc3f18ccd0f55) (w 0x206403480a7003a 0x4ce0a3822880d3 0xec10381191472 0x2594147828910ae)) (q (w 0x2bdc3bc8b930656 0x51e2dd82b50b86 0x51c41283dd0eed 0x283403e831303a6) (w 0x51e3dc8ccd1c72 0x13440a385af1029 0x28e41818132828f 0xec1ae82070232)))) (q (q (q (w 0xcac4b2828910ae 0x16fc57b81bd1726 0x16ec15a807d104e 0x7405380690fc6) (w 0x11cc5bc84ba8267 0x51c09987d91122 0x1f426880a700d2 0x114c5814069803a)) (q (w 0x1ecc32e8362814f 0x1ca46ef832f064a 0x4ce5158a47014e 0x543698b671955) (w 0x28dc0a28e11021a 0x1e5c0a3c4051092 0x2c4a152c1330f1e 0x514395836b802a))) (q (q (w 0x6dc51580a7148e 0xc6e3c280d70636 0x2c4c6558aed0dfd 0x51a1e7ca37021a) (w 0x8ec3c9814781ae 0x1a400e87e307a2 0x51e0da814680d3 0x7d2152c1bd0549)) (q (w 0x1b9c6268439085e 0x20ec36a8c2d121e 0xfb401981090226 0x92c06b8145027e) (w 0x4fa084c8451232 0x41403c41138b4e 0xcac24488570ef6 0x15544e887391056)))))))) (q (q (q (q (q (q (w 0x75c5bc8c3280f3 0x333403c80bf0f56 0x75c32b40798876 0x1ac45b8857f0a06) (w 0x13242aa807908fa 0x51a034c01d00d2 0x74034879307a2 0xb6c36740698fc6)) (q (w 0x1a6034880080f3 0x202c0a3c1bd0265 0x1a6034854687bb 0x75c03e89ab10d5) (w 0x2c0437e440389c2 0xecc5f3442f86ba 0x366421cc58301aa 0x1ca439586f70e42))) (q (q (w 0x73c5238a2b014e 0x741e888190552 0x118e413804500d2 0x27ec37e8af105f1) (w 0xd741b183250296 0x160c5358aef1456 0x294c24b80f085f3 0x18dc24c855c892f)) (q (w 0xbb4689866f092e 0xbec68382eb05d2 0x160c5778a6b05f2 0x28ac0b981951042) (w 0xe1a174c6bb0552 0x15bc29e819902f6 0x3443048b170c42 0x28ac17487ab066e)))) (q (q (q (w 0xf4440c82a90d76 0x209c2318069003a 0x1a4119417b8fc6 0x28ac599417b82f6) (w 0x66606a8a6b16c2 0x1f8a119c38518cd 0x1a4154417b82f6 0x834307887885d3)) (q (w 0x1439286f30872 0x208406a8aef0daa 0x3451b800f032a 0x1f3c60586bb196e) (w 0x155402283d1104e 0x7417483e50992 0xbae3f1806902f6 0xbb62aa86b10a39))) (q (q (w 0x34435b81051395 0xba441582ed0f56 0x5ec00e84c905d6 0x5ee1d1893881a3) (w 0x3762068c0d10a8d 0x65478042e9832a 0x1eaa034c06901a2 0x34640c87cf0816)) (q (w 0x2002175c40b0f4d 0x72464c406980d2 0xbb619b856a8393 0xbe603e81d50625) (w 0xfec1cc82b31149 0x15ac226852d07fa 0x17a426883370ade 0x32159c01d00fa))))) (q (q (q (q (w 0x337c15580970046 0x6a4639875502be 0xbe440c82b30047 0x74034807d09a2) (w 0x209c4158853101a 0x225c08c857c812f 0x2be45f486cf13a2 0xe242c184010e56)) (q (w 0xad43d28a2b014e 0x346c76c42b3948e 0xc04184848b0a5a 0xacc73388fd127e) (w 0x13441aa8023148e 0x2064034801d00fa 0x25c6ec882b0f9e 0x209c00e806905f2))) (q (q (w 0x25c6ec8045101a 0x1ad403f85468047 0x1e4a011c0690046 0x4243c9407f836e) (w 0x1f3c03f882b0b86 0x25e00e83d10046 0x81c3b982ab0451 0x17a449289490366)) (q (w 0x1a43c482b5003a 0x8c3ad889703da 0x18ea084c0970f8e 0x1f1c3c4810900a2) (w 0x209c01180970eb6 0x29c5158e56812f 0x8cc084c1b71092 0x1f243c1858b0712)))) (q (q (q (w 0x43c2be42b38f8e 0x274444b831386aa 0x5cc17b875b0f12 0x2be442e4385856a) (w 0x1dfc3c5850d0b06 0x37645b08387856a 0x1e321fdc0230ed2 0xbae01183fb05d6)) (q (w 0xbac3d187bb0f11 0x25c6ec82b3070a 0x8e01180691056 0x8c35a852b0a8d) (w 0x532011c069003a 0x147c4ed81f90542 0x214268812f0ca6 0x536155896c812f))) (q (q (w 0x291c0a280150211 0x20ac3c980d7036e 0x534438822c8213 0x1dca0fcc2ab00f6) (w 0x1e2448a81f90366 0x25c1a481090eb6 0x70c03241098bd2 0x206419b88e3122a)) (q (w 0xd5408487690f26 0x8c2f480970692 0x206204bc01d00d2 0x3b4c0d4852d05da) (w 0x1a400e829f0ca6 0xe245358d808213 0x28dc08685830c6e 0x35c41081b716be)))))) (q (q (q (q (q (w 0x20643c988271bb2 0x264401180970212 0x8e2a3802300d2 0x25e155807b045d) (w 0x662084c0230329 0x20842c1823300fe 0x5320ccc8270f9e 0x6620fcc1f7068a)) (q (w 0x8c41582a90132 0x8c17481091032 0x14b456d86a88213 0x20843d5807f127e) (w 0x3e440c8099104e 0x7f41038661059e 0x1d8c23a82df032a 0x1a401181090692))) (q (q (w 0x209c43488208213 0x132422041998c16 0x42435a83230aaa 0x151c0348023003a) (w 0x2c4c03c40239002 0x1e60e680a70e56 0xad452584e516c1 0x8ce648837c8213)) (q (w 0x2ac214fc1c30849 0x11cc0fd84090ab2 0x1acc2f782ad1762 0x11342fa81a68567) (w 0xacc64b87c90ade 0x1e6441e81ed0362 0x2854268822f1be6 0x17bc3c187c700fa)))) (q (q (q (w 0x8c35982ad003a 0x8f42ca41a780d2 0x2ac40fd8601045e 0x2ec44cf84090ab2) (w 0x8f635985ef055a 0x8b430f83eb1bc1 0x279c10381050812 0xc841a288f910ae)) (q (w 0xab45d88cc106e2 0xace11e86b30bde 0x81c44b88df05ad 0x1344117822d03da) (w 0xe1a174c2b500fa 0xba43c4878d1bba 0xab42f7823d0566 0x1a4011801d034e))) (q (q (w 0x1ac10f418f831e 0x17bc12a822f044e 0x5cc189406b855a 0x211406b8897056a) (w 0x1e8c0878620834f 0x1a43e781a71262 0x4bc12b418f831e 0x17bc3c9807d010a)) (q (w 0x8c00e8547055a 0x2452042c069031e 0xddc0d4808501ae 0x1acc156818f0692) (w 0x10a042c0690046 0xf4404285470206 0x8c359863d003a 0x1aa021c80100d2))))) (q (q (q (w 0x1acc156837107ce 0x1ae1e8863d04a6 0x197c4df848103d1 0x138c274862b1226) (w 0xc5418b80990d66 0x10c2f782ad00d6 0x7600e80690046 0x286c1ac83df0ecd)) (q (w 0x1f1c3e489170712 0x8e3e087bf0f9a 0x10e099875d0fa5 0x32c2468119016d) (w 0xdc02f86db000a 0x323450d818b0376 0x240c3ed85e708ba 0xad402181470fa6))) (q (q (w 0x207c0de8592806f 0xde01b87f10fbe 0x3746b2850d11b1 0x17c22883b68087) (w 0x325439286d918f2 0x215c08c86d50d92 0x259419584890b96 0x1f6440888150712)) (w 0x10c01b405f8fd6 0x165c02f85bb0bae 0x8c2eb85bb0952 0x11c5bb0bae)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,216055242866692),(8,34155991763769905492959237),(10,382835107062423557),(12,37936842579973),(14,140203169316985),(15,1044935730004959337),(16,123703179010133),(17,2676406605375647262047568130188018466739888152),(18,544758907139040309621623595156),(19,72846340961486832418758792),(26,299612623073542241224168251399),(29,34088551882759),(30,39034340671495),(32,77380144799395826497880209),(34,66527433515093),(35,118761685328007),(37,574474001738252496559116836999),(38,109413689245831),(39,131954818097257),(42,4169432575156477370375),(48,8892371100951109099721),(49,65289927318514506325500039),(50,6751796594891167072281),(54,633902377990565716865905598617),(57,65289410570969868984828037),(60,279803768650377817469191593988),(63,10201341985),(64,44531429889935437517165440723790659588),(70,88859885128368867582066694),(71,4219246330294658315468693994274948),(73,2040033),(74,127004733988935),(75,1044945627421900945),(76,1253428),(77,3394583758416736583686),(79,1769943792292634630),(80,69825297047574),(81,1044930232044429457),(82,62871743399174749788635270),(83,62128917176352),(84,463924093772177433),(88,25388807397082652425232390),(89,28715161434176124608938005),(92,123709488275657),(93,1044962121371689126),(94,842259452048605331),(96,230284051016056423103342886916),(98,712789),(100,16711688345),(102,122406432604747098205863942),(104,1008906382558797849),(106,4464575992126815543303),(108,17115859191956264694519286157690511378),(109,1085491218207924381),(112,1753140),(113,38387896282753508818911248),(115,1148541614467260563),(117,86321663205428),(118,7969862720892540354693),(120,544994935452770372),(122,69822679760921),(124,86321663090740),(125,117108525670534),(126,5756068781163868618805),(127,8265042131474853978208),(128,255046176606008900353307754500),(129,1013416031312281672),(132,255044966573294555566727962628),(137,14646962521644095184916),(141,7969952794534623781000),(142,162184005533772),(144,2028451432237103195976993482113028),(146,423386198628032519),(150,64987622022591356651765892),(155,1744948),(156,8486403079601895841820),(160,7969952819826344042629),(163,508960089911599157),(164,311997464038493762913328177177),(165,468429893160804397),(166,869299194304897169),(169,69521167628613414246621321),(176,382821912922955784),(177,17047404639),(178,1040432127760121943),(180,75263602232834391981367446),(181,999920078253432979),(182,1153061708313092311),(183,7969898769480768733329),(184,35737684910105),(186,9371648620262064889941),(187,418865005472260125),(189,1076469719328677989),(190,8302007727800557142149),(192,52291945363584463420923956),(193,66498963579883003948712076),(194,103363288014900),(195,1044962119424876649),(196,14942277077601376845828),(197,30239925477403),(198,77077507516134643362963609),(202,1876020),(203,88255274419400942188396548),(204,1076486770080415814),(205,3800421137436625084476),(208,1080933736067440669),(210,2040039),(214,2029380564179484909574),(224,16174760113),(227,9445881516150925041857),(228,436899197473005597),(232,67705454357171723634376712),(243,8302007728900002095254),(249,9445881489759759900832),(251,11611185204),(252,77076142290412511966666804),(254,11074052148),(255,69825498677313),(257,95118292983860),(258,1026915284114505781),(260,572013781216280623),(263,1076422440328495149),(269,127006345191599),(270,1044962121572868231),(272,2676414771986299827947284596106957898243694672),(273,77077876473537964384174254),(281,3800466180030907809817),(283,2361457992901016780828),(285,123155503390753),(292,69825498677277),(295,468429891147636781),(300,118207567093831),(301,8265096218106259505206),(302,954848889419759649),(303,633898146196754211055391187097),(306,4705855781893828032078890674872373),(307,572014334193311791),(309,77077101647232625978974365),(311,1013427027905683604),(312,61026586763311),(313,1148544913673740489),(314,314470018759291247951140470828),(315,1010278759882413210262051225629),(316,126451958227017),(317,1013427027636887685),(318,1148541612990898329),(319,13825794191),(320,76775645059170552631640265),(321,5192925804921088642680633773293721),(322,77380661330763833635692744),(323,16040190086),(325,1085494518219284663),(333,968384433085456537),(334,1153027619761135761),(335,508960089374433305),(337,18776663928321117592314124711709687812),(338,72541157423972056117551157),(339,8523364146484884848772),(340,426008),(344,8892253987565024190600),(350,140202833617053),(351,86321663098932),(359,103365100077108),(361,572008833883758630),(364,2040022),(365,144128933447737351),(366,508942496181952557),(370,1044945625609961625),(371,6899487650419889782828),(376,571990141984759834),(377,633902378027459203913343221913),(378,2109620688360076568632187592876057),(379,684600475378966581),(380,968384433756545177),(383,1013431976378949785),(387,53332018798617),(390,436896997912944672),(391,240188780809624484977198759964),(392,106115557081245),(393,58332921546908320024199193),(395,106115556941876),(397,524944610704661897255229849653),(398,436895898267099168),(399,79169736597529),(403,1819524072808636460),(408,55313890842610679671480390),(411,116558702321757),(417,9445881507353623863456),(418,140200686117036),(421,25692182671732013239869460),(423,83572548182049),(425,1144019321397625006),(431,8781695141198728454169),(437,14647097629632446521353),(441,8523368657784315240580),(442,77380144655277887897870399),(447,4169419074803425943564),(449,53882311630898),(452,55531041890309),(453,11953981098307493601284),(454,802215372033894032627111985156),(455,802216581217963555740656402436),(458,27203708975707365537128454),(461,959350843269759108),(462,105558955188277),(463,66498890031626076663390340),(464,1148536115432972423),(466,34155881069802362142638084),(471,4169432591650964299855),(472,31435207585274148428128261),(474,38386973832958183657906197),(479,574473699359210129510244614277),(480,1044962120633344135),(482,8892303535410215698585),(486,5172583969359257645680422563233926),(487,14124507949655930224814929497445965828),(489,468425493705203782),(490,55313042188794999574552649),(491,572024230469156911),(493,549710362740045312775152074825),(494,72543444820237746730180661),(498,4362526745),(500,100065692098613),(502,247727118711201797),(503,999917329072046233),(504,8154420200081172439093),(507,328793011045695495),(512,224306412503116),(513,1013420429359161497),(514,382841706414252057),(515,9408875425917187055816),(518,3431499767861364768796),(519,4169459613797410512944),(520,68010268680586249578455185),(522,1085491218744877209),(525,1000271571706995785064201109508),(526,53332488618049),(528,9445818464106941358256),(529,896273506693128265),(530,508960089374457885),(532,1085495064552153221),(534,1008927827197304988),(535,14610114073341240483857),(536,468430991934496847),(537,38386973864499873858363421),(538,436899746758975541),(540,3635421659530673657595164001299102036666875929),(541,1148541614467260470),(543,1044961019443609733),(545,633902378027517761154663850016),(546,69521204589664903401627795),(549,1787969185918369801),(557,131956429471888),(563,141303419248704),(564,123709689569481),(566,1013427027100229785),(567,77379554481080116186423441),(568,1085478024068391047),(569,8892362086603686486152),(572,1080973871396167761),(573,8302034749398053003409),(575,574474001590633507423075623084),(578,8523368657783106977924),(579,9445881507352281227316),(580,62126769496081),(583,51133398310982),(584,9445746381770938777753),(585,15052948535398095282194),(590,999917328065290387),(594,2039904),(597,631419546256450246475001675912),(598,279807698175818434919547650064),(599,51682885427219),(601,999917878961709188),(602,10847365614963733708806),(613,8523620417),(618,7896161336626363678745),(619,990910679572709445),(621,136902150586440),(623,1157557060663509113),(627,8412399891489059471413),(635,1040450275608043655),(636,9372026980913873535142),(637,70126220825214540153864254),(638,40135865606161),(639,314470925601283958557255327788),(640,118210252169348),(643,15053052124237509427229),(644,30829932937645752548663300),(648,4169432590548365320228),(649,1567305453124878364),(650,123616502338691271628070930),(651,3431499767861163425820),(652,819701865788121113),(653,279801652587471656092292259872),(656,6087893975317026086985),(658,100065759182901),(659,1787946645929918468),(660,8523620411),(663,1736791),(672,9150598488138068787264),(673,1035919731637133382),(675,1753300),(677,900789752046477365),(679,35738087759892),(683,131955757547605),(686,56823350899569048402034740),(688,906210194384832747672766627910),(690,257522660999915512331294212105),(696,9445881515601102069975),(698,1157548813655220406),(699,270246217769164845),(700,27203708975707365805596676),(701,7896161332229927927872),(704,314462462050477857396232585234),(706,508942495712141344),(712,31435797993665150559920133),(716,1040457422434017446),(717,66498890031621679220957318),(718,4685941425712012869679),(725,68010194893611054185111712),(726,69826370838587),(729,67103315980346163873636405),(731,8892402627247341117606),(732,85766269476889),(738,77379554490087315307241629),(744,1085494519158989007),(745,77077507516135194125517000),(746,3136275291041106698257),(748,100065759912069),(749,1787958191070584836),(751,240188478246083148698190348316),(753,554643384510183891817174835250),(755,279805884086081208029293019141),(761,109957673033780),(765,707149264204210309),(766,4021840609816753848364),(767,4685981958661636489263),(769,1157564758923018432),(770,35738289020960),(771,468430990793498671),(782,110621398517234025747955790),(784,46731190542358),(786,252559415309527806868046798854),(787,16175128751),(788,123709420413013),(791,628946084066479671003182325766),(793,2619698896935045136423),(796,314465787703444085630595989524),(800,85772108046389),(803,252558508504491642501588156455),(805,1026924629963341877),(806,633902378027486226611491643585),(808,8191327264456871174197),(814,34155475169369098644045873),(826,7969952819276588228761),(828,9408879932265995960510),(832,34155991687203214269472790),(840,38387859348748909282779161),(845,1764750396223819852622052211212306),(846,88859885128365020432375862),(847,55313042265361691200700503),(848,65289926931160952604516435),(849,1012666387638228292889693560853),(853,140204444623064),(854,38387859393793699971702821),(861,4362502177),(864,7342349132422355427336),(866,76775977105069128902443200),(868,213856219611140),(869,8523364153085175996551),(870,213858904293420),(871,218254266122244),(872,17282012711239140517567363847633354780),(873,222652312633348),(875,72846230253995293899169938),(878,3763397025106856566790),(879,3318029),(880,119688342051743856322674717),(881,3318043),(882,3350811),(884,1013427027099984005),(885,3252517),(888,30831298131823994318561284),(890,3252519),(892,3350823),(893,216057927548972),(894,217707664891948),(895,217707194990636),(896,216060075294796),(897,222105241501740),(898,224854020571180),(899,38387564205355027548061732),(901,277313379838514083846355468292),(903,2250764014361342476316),(905,3350845),(907,103915594154037),(910,3318085),(913,3318087),(915,252558508393802167011315433476),(916,222657145061452),(917,217709342736460),(918,118209782268051),(919,224307217989731),(920,688180),(921,47832715681845),(922,1085494516071661704),(924,85766269542453),(925,18135842856281024290144260),(926,247613700187312731283102154756),(928,4169256923773343604753),(929,106115556081692),(930,8892362091551219982469),(932,100615582834820),(933,4132561614353581309996),(936,4169459613798752854093),(939,3800421132488285806617),(941,8264825944947502260245),(942,2292169806060397517948467385114656),(943,983092),(944,8855301951524280041616),(945,106115557154868),(946,69824827285557),(949,140202699579596),(960,1148550411634614491),(968,752170964343382117),(983,12214853719),(986,46733271146501),(987,328791911802544145),(988,8855473088856117289024),(989,30240126771225),(990,70126220946838673564442760),(1008,1148536116775346377),(1015,1080990367828877417),(1017,572013783363952705),(1031,1744996),(1035,141304358969408),(1038,1035953272043544681),(1048,1148550411634614487),(1050,35738154885149),(1051,8486511197329034125408),(1052,486445391383535689),(1054,7822239228153448603702),(1055,69825297276990),(1056,31435871780652443064893447),(1057,77077581330131986209357958),(1058,382838957366747161),(1059,7896161326732369723446),(1061,39881201086846613326574170358040633398),(1062,7010586992509855375385),(1063,7822320292946741272648),(1064,69824827367479),(1067,34088551882774),(1068,47832917008437),(1071,1787969185918410761),(1073,8560257634635324358809),(1074,7084301905715446415414),(1075,9445881516148374601911),(1078,33854018585810625662386222),(1079,127006345191574),(1082,977365238222078024),(1083,1153054008711544992),(1085,8892371075659052908680),(1086,3837377681477190885412),(1087,1315106069726666773),(1088,127558852591799),(1089,100064081666101),(1090,1040450275608436886),(1091,1044961019443855493),(1092,69521204589664903871520921),(1093,12885942369),(1094,7969714099905612644361),(1095,534855081420070523736198406197),(1097,7969961830873352577159),(1098,252565459643446445787341537286),(1099,30240126828564),(1100,7932924201697455186054),(1101,67705786457160229979947063),(1102,7932924201696649879686),(1103,3320765255823988736044),(1104,12282151047),(1106,968384434159108228),(1107,27203708975713965157236780),(1108,12282150975),(1109,77078208451877047746699447),(1110,69521425950597087591841926),(1111,53332488675393),(1112,534855082268683806469490794558),(1113,8560262140434176327816),(1114,4361245480440631997371145244827701),(1115,7969952819276588228755),(1116,4543806986609765380815212155994248),(1117,140200551833772),(1118,69826370789401),(1119,572010483352510493),(1120,534855083486272505822936105063),(1121,70126110122232100363993141),(1123,1144045712428294318),(1124,72846562326919316090921136),(1125,15503646870),(1126,67623522172948),(1127,7969952807179208827016),(1128,8523538487),(1129,8523364136589280223366),(1130,1085495066498482312),(1131,1085478024068251784),(1133,8892371093251708813465),(1134,571992890495352870),(1138,69823350833184),(1139,64080152673900124696928309),(1141,130307698565256),(1142,32989040255012),(1143,12214525975),(1146,69825498578976),(1148,34088551882790),(1149,571992890495377446),(1151,90713266470932),(1152,9445818439364641030301),(1154,508960090381426720),(1155,3579051189256885346324),(1156,77380144857964065150599372),(1157,126458132373609),(1158,83015275585544),(1159,508960090515251217),(1160,454914145604223049),(1164,382836208453320729),(1165,4169432588350818664516),(1167,100061397131317),(1168,141303955308656),(1170,30238717452308),(1171,382843355278901268),(1172,382835108740366361),(1173,382836208453287961),(1174,999917329071677572),(1176,436895896790540313),(1177,6715407567633286340628),(1179,69825297104947),(1183,436900846605959197),(1184,436900847075696665),(1188,30239925518361),(1189,105558954942484),(1192,69825297080375),(1193,30240126844950),(1194,2398360480549699772420),(1195,141304358772848),(1196,109407917236249),(1199,39881383643390443131807643919503704200),(1200,88255274473445787856699396),(1202,35737819324454),(1205,1153058409375522969),(1209,572013783363952665),(1212,4058752127208035762198),(1215,4169432575156477435921),(1221,1013430327178879174),(1222,972895730301067411),(1225,13356163207),(1226,1144046262788087982),(1227,38387490413869084560539692),(1238,463922444504735766),(1243,463918595878494230),(1245,4169432575156343218193),(1246,47832312815641),(1250,3579051192005664382998),(1252,495453140528439334),(1253,1148541614534877334),(1254,100616455241791),(1256,32989040254996),(1258,140202632265839),(1259,12282282047),(1261,140200014872726),(1262,544992186539229222),(1264,72846304040972138493558920),(1267,77380144830927622167199917),(1268,1013431976379195590),(1269,10268852361),(1270,125357748035653),(1271,69823350931488),(1272,292763116058705949),(1279,47833118335029),(1280,508942496181780497),(1282,9372026978707803414633),(1283,1080989268317249641),(1285,131956697145449),(1287,125357748330601),(1289,130857454854327),(1290,9445881489758954430617),(1291,4169401060404647960601),(1292,3136320334185749331972),(1293,4169432588350818648072),(1298,69825498669118),(1299,1837530776884428881),(1301,53332421550112),(1302,69825297047577),(1303,34088551653395),(1304,53332421550148),(1305,572010485097168925),(1306,572010485097603104),(1307,46731391868947),(1309,69826371133495),(1311,454892702778163205),(1313,69822679752751),(1315,508960089911697440),(1319,69825296998447),(1321,4132561616003654074417),(1322,1040453574210543817),(1324,999917329072070806),(1327,118209782145156),(1329,468430992672219143),(1332,30528771529027800646492180),(1333,3837386691975785865248),(1335,200118431785009),(1338,83021651435585),(1339,69825297129531),(1340,141295700803648),(1344,1071984270166909129),(1346,108312969494662),(1347,3837359656632179695633),(1350,1040449725718405270),(1351,9408924972660920205478),(1354,743153319124181060),(1357,35737349513248),(1358,69826370846779),(1359,1153061708514443471),(1361,1148550411634417830),(1362,14462706751190205644806),(1363,972895730301067399),(1364,972895730502393991),(1366,314465183056012789434441646124),(1368,1148550411030372524),(1369,1148550411634352305),(1371,1040453574143418569),(1375,17046446175),(1377,1824027674583752780),(1378,98834371735454046510235724),(1380,549710361042796223809450090504),(1381,981902929958609095),(1382,3984965149814424215629),(1384,574473094970082794893887996036),(1386,574473094970082798742581878982),(1387,9445881515601102094542),(1391,9408924972660719100111),(1392,66498484090639526938181777),(1395,69826371133505),(1396,1144046262788169902),(1399,3837386693622905561120),(1401,35737819324441),(1403,463906499438460975),(1405,2089231806845254059076751080964100),(1407,9799082121),(1410,12752183471),(1417,218254736023556),(1420,8264843976389180268597),(1423,4464566976134219612168),(1424,105561639804953),(1425,69521536635570077278847113),(1426,69826572197905),(1428,508960090515644448),(1429,972895730301067417),(1430,1148554810352271576),(1431,69521167687169556727668870),(1432,8486475169636828758150),(1446,1842020078028251140),(1447,3837377684775725768740),(1450,454914145604149268),(1451,4686017992406457950253),(1453,175654130839355399),(1454,972865490979594373),(1455,53327991848980),(1456,53330005139476),(1457,238708374383042582),(1458,436878302859436054),(1463,69826572460049),(1465,8117540287063193264261),(1467,35737819324438),(1471,382841706011574301),(1473,118761685901462),(1475,34088551882777),(1476,69825498677273),(1478,69822679785497),(1479,122060287959175),(1481,53330676473904),(1484,436889297707253777),(1486,571992890830938160),(1488,69823350931481),(1491,571992890495352854),(1492,571992890495377430),(1495,572010484694491161),(1497,436884902144081949),(1501,72846340934460285912645768),(1503,720660063086247957),(1505,752158319288533062),(1509,7969961814377993674887),(1510,8302025743848535490655),(1511,69823350874141),(1513,680113367083835445),(1514,1040450275608289415),(1516,348489191426497603892315798599155198771376),(1518,86321931657350),(1519,1144046262788145329),(1523,88859885128367218314625030),(1524,1842018980395655174),(1525,633902372972501819285100224537),(1526,328798508603850769),(1527,29139004497942),(1529,53332622778385),(1531,127008962560183),(1533,1040449724912951449),(1540,69521536667095274670841990),(1541,14429905031),(1542,279805884713302022934367354884),(1544,69824827367449),(1545,508966138500735024),(1546,35738289086493),(1550,5192928265382676990855906528378902),(1552,9445746381771072995481),(1553,631422266376505428678762954924),(1556,69825498578969),(1558,508960090381033489),(1561,7933005263191407771796),(1565,77380624486820780614983845),(1567,544758907139040294228259405885),(1568,9482774990553374711958),(1570,544996034964398118),(1571,2361457992901016723484),(1574,1837521980522930254),(1578,2361467001749538906140),(1579,3763527634444456501268),(1581,257522661627167865630718369801),(1582,8892344070555641061533),(1584,118207768879236),(1588,508962288800735305),(1590,8301994206003069091976),(1593,85771571437601),(1597,140203236270263),(1600,1040455223679312073),(1601,9371981927318366920809),(1603,6107619353),(1606,4464566973385440542788),(1607,47833118089224),(1608,53332622811168),(1610,3763342978061292322820),(1612,436899197472735261),(1613,1071983720276877513),(1614,69825498456124),(1617,130857387729079),(1618,109960827248721),(1619,27203967239144242988359686),(1621,2656412220204165152772),(1622,972865490711134353),(1623,2140065532221906542598),(1624,4169459613798484222000),(1627,999917878961954963),(1632,631422266376491898638158921885),(1633,47833118089236),(1638,382841706145816605),(1639,990909029500002437),(1641,391847256133115929),(1642,130857454854183),(1646,118209782268057),(1648,508960090381090833),(1650,382835107062530056),(1657,30829932951165349268873222),(1658,968391028141875336),(1659,7969961814378463568008),(1660,707149264137011332),(1662,69823350833177),(1664,752170963067977783),(1669,1842007985816510510),(1672,8486502191785355886792),(1676,1035941177416278183),(1678,53330676514864),(1680,382843355748802585),(1681,34156176249234388490338350),(1682,140200686051351),(1688,382841706145816601),(1689,31435797993689342836023328),(1690,69826370871355),(1691,8781695141207252517064),(1694,572019281995948057),(1698,391843405828792327),(1700,34155991759278403043590172),(1701,468426593351049284),(1702,77380144799408472895103136),(1705,55313890842610679671480414),(1709,51682885427238),(1714,436895897461628957),(1717,86321931657353),(1721,123709890871453),(1722,572024230267854903),(1724,454899300049461268),(1726,88859885128367218314625047),(1728,29319882602901317951209476),(1729,106115691372716),(1730,106115154411670),(1734,972895730300821651),(1735,106115154411686),(1742,29140346839060),(1747,454899300049502253),(1749,1148541614937350334),(1750,83568588398613),(1755,468430992873914404),(1759,109413689081988),(1761,1819489987679658030),(1768,127006546518188),(1769,743140671451734045),(1771,8781695141206782714022),(1772,1080990369707925609),(1773,572019281593180185),(1775,14905478154053499658272),(1777,999917329071923353),(1780,3136252770842604445716),(1781,328780366661976081),(1782,328798508603834385),(1783,4169459613796068098093),(1785,6715317451105015078933),(1793,990910679572848773),(1794,14905541230836763238432),(1795,66498779238544706290983045),(1798,72543814219048257260617760),(1800,292763115857379348),(1801,51682885550135),(1802,423386197420032007),(1803,8560329682328992096343),(1809,436891499951816733),(1810,1144000075715584033),(1813,69826371108911),(1814,819740900598399009),(1815,25388807397082652290990086),(1816,1842001386330562566),(1817,117110874079296),(1819,8486529200182671515712),(1821,8486403099393105141824),(1822,8855464081656862548032),(1823,38387859393796452441759781),(1824,959377231817392261),(1828,53330676514871),(1829,52231030382612),(1838,968380035039068307),(1841,4685981958661636341798),(1842,69827176570927),(1843,382838957366747165),(1845,572019281593229374),(1846,1148545463832207567),(1847,17593863946245),(1849,126457259958377),(1855,50583239565331),(1860,69826370822199),(1861,3984965149811403816965),(1863,1148541614467752086),(1865,140754200223945),(1874,105563585749045),(1877,62569032400989367489888392),(1879,121510330744989),(1880,1040455223477985487),(1881,8302007727800624390277),(1883,328793011515498503),(1884,105007051874326),(1887,391851654716334102),(1888,1013430327178879126),(1892,123160135065756),(1894,572019281996005467),(1896,136905372664001),(1897,999917328266616985),(1901,69825498374169),(1902,807168341448901064183173947460),(1903,572010485164662857),(1905,72845455346594921403482248),(1910,53331616145440),(1913,959350843269857414),(1914,117108257235078),(1915,72846340893926240267346056),(1917,2398355985746165424149),(1920,126459139006569),(1922,131956831363177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2707304 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde3e681470f8d 0xf1c14340438f7e 0x17e13f85b10b6a 0x1f8a034c07712bd) (w 0x1814312406b828e 0x2e4c72482630076 0x2164b281bd0656 0x10c03585970fbe)) (q (w 0x178c0aa406b803a 0x16d40828077078e 0x122410388570ee6 0x226c15a89650656) (w 0x1f6466687a3102a 0x8c021806b0f12 0x239c3ec4023803a 0x8c09d825b07ca))) (q (q (w 0x8c0a385568047 0x173c2bd40439032 0x10c035c7d30fbe 0x85c66e40238046) (w 0x10c0a3878e8087 0x33743c440b7803a 0x2de00e8217016e 0x85c05b8cdd0f09)) (q (w 0x20aa05bc01d0046 0x1f62065c819028e 0x2dc06587d3060e 0x16d40268842816f) (w 0xf72026c2170bae 0x20640268a07008a 0x7401180b700d6 0x4145bb843a8047)))) (q (q (q (w 0x8c3c984cd1396 0x1362a387e30a32 0xa8a035c0430f25 0x51409f8e1100ae) (w 0x2de06b81b5146e 0xe8c41585cf0762 0x1fd410b85d70b6a 0x1ae026801d00d6)) (q (w 0x32e168843b0f25 0x32c4108389016d 0x20ac011804d00d6 0x5141e7813e816f) (w 0x1fb41c48d79036a 0x32c06b8405016e 0x1f8c011804d00d6 0xe6415340238a8e))) (q (q (w 0x8641de85e110c6 0x1344255404d8b32 0x1ae1de85e100fa 0x1ac1e882a50f11) (w 0x14403d81d0816f 0xd5c08986fe8197 0x8ac10388f90652 0x225c12581ed0196)) (q (w 0x17842028037108a 0x220403580b701ae 0x1f6201bc3bd0bc2 0x1ac01b87df0636) (w 0xde2a3801d0046 0x7401182730a8d 0x21440c4023806e 0x742cb80430f9e))))) (q (q (q (q (w 0xc1c3e340378f26 0x17743118a130f82 0x7401180371a62 0x25943e740378fc6) (w 0xdc2db8217040e 0x1f8c00e80230c46 0x27ac0e08734806f 0xb8c16f8127069a)) (q (w 0xdc2a340b7842e 0x32e10b8aa2806f 0x3762ee86231425 0x8c01b88310c51) (w 0x20f42514023803a 0x31ec3e740379be6 0x63e011801d0267 0xbec19b81d506dd))) (q (q (w 0x8940f688ed10fa 0x17dc2fc82e6834f 0x192411f8271086e 0xa2415082991962) (w 0x28c450d8051034e 0x117441089ed191a 0x117460641a78046 0x6443ae41c18022)) (q (w 0x81c15a82d711f2 0x175c2dd8355034e 0x7020c8c023003a 0x23e401d88570232) (w 0x165c41581910642 0xbdc3fa85bb003a 0xaac0344191831e 0x10d40dd83370ef6)))) (q (q (q (w 0x11741aa805f0eba 0x63c0c88e6d0b9e 0x17e415801d0046 0x1fd402f82f7031d) (w 0x22043e7405f9032 0x17c2f083bd00d3 0x17c03582f7003a 0x1eec1894191803a)) (q (w 0x1d6c4228897056a 0x31ec0c887c70f12 0x8c00e805f00d6 0x39b4204405f8a8e) (w 0x64631186b302da 0x188c2ee84210a8e 0x7402f82ad0d66 0x1ac036405f8046))) (q (q (w 0xf6a036c6b5038e 0x1422886f3096a 0x28fc2468c691432 0xad44f688210942) (w 0xd2c1f641a78fea 0x161c090801b0bce 0x1fd402783f7034e 0x1e4c6d688971056)) (q (w 0x1ad40e38555031e 0x1b4139859706aa 0x74011805f0a8e 0xcda011c0990037) (w 0x1fd445d8a170406 0xb7c15487e31032 0x13b410b872d090a 0x7433e802304b6)))))) (q (q (q (q (q (w 0x2ea011c01b1056 0x17843e7805f842e 0x1dea011c01d0046 0x1fd454381fd0852) (w 0x16dc00f89ed14be 0x1f3c10b81951196 0x177431182a91032 0x8e00d801d0046)) (q (w 0xaa4036c3e50fc5 0x8e2a380230036 0x652090c3e50f8d 0x6c2f9418f8036) (w 0xb3c0fc877a834f 0x28dc73780bf00f2 0x1eac03f810f124a 0x1414286850b0e86))) (q (q (w 0x25a03cc2a90132 0x3443bd831703f2 0x1f3c03c8c2d0552 0x178400d8c7b0552) (w 0x8c0d3882b003a 0x1774210819080f3 0x26615686b30c46 0x8c04c80791031)) (q (w 0x22ea011c547003a 0xb8c16f82bf0302 0x1f3a03cc2171816 0x76c03c80d187ca) (w 0xbd44dd87ab0ef6 0x1fd44f682a91042 0x63c503882b0fc6 0x7400d802304e6)))) (q (q (q (w 0x20c42a340798a8e 0x1e6011801d00f2 0x1f3c3bd84fd0fe9 0x151c24382730552) (w 0x8c03c8c7b0d6a 0x6e400801d0036 0x763a8809507a5 0xcec09284af1929)) (q (w 0x8e42c85391ab6 0x8a02ac3ab00a9 0x142203cc5cf0022 0x252473781430186) (w 0x6dc5b08b87021e 0x50a04ac597056a 0x32546a2803f1d7e 0x30c4a98269024b))) (q (q (w 0x334c62b811701a6 0x63e0d789f08303 0x6463f183e50f25 0x2ca20d3c1d315c1) (w 0x304c23241af8476 0x74668e8818838f 0x7a63e783490fc5 0x131c594852d0509)) (q (w 0x1f040de81f98036 0x137c3e687c70f7e 0x87e32886a48407 0x20640de81f91055) (w 0x4a40c141f98fea 0x3abc079808b02ae 0x6c43b6879b00ee 0x1f643e98bf30352))))) (q (q (q (q (w 0x1dac2ad81f91c1a 0x131c203821f0a5a 0x4dc10184df0036 0x33d4452408b8036) (w 0x10b401683f502af 0x2fc0f684a70856 0x4dc03e89d111da 0x3a9426386750722)) (q (w 0x102409b87cf0cea 0x22c3f086c70ae2 0xb600d867d098e 0x424045c20f0d51) (w 0x43c5c386810642 0x1304211872a8213 0x13020c1c1051626 0x7e61d183d9121a))) (q (q (w 0xb43f180d10f25 0x80e2638888805b 0x6be3c781af0f0d 0x6c107cde30f25) (w 0x36fc553423d805a 0x2cbc263800b000e 0x14b40d780078036 0x1c3c4802d047a)) (q (w 0x370c39d4007805a 0x434083805b0da6 0x2e708813f028a 0x1b4c14886fd1bbd) (w 0x105c06186490896 0x60c0b88517027e 0x241459484ef014e 0x1174564805b00ae)))) (q (q (q (w 0x6c24a81af839e 0x20ac00d81370fea 0x2a11ec0070fde 0x1fd211fc1450aca) (w 0x73c29682539652 0x1e003823d1056 0x384409f81070545 0xc8404586fc847b)) (q (w 0x30c22586d31bbe 0x2b2402b805b047a 0x1e00388188117 0x514086805b0479) (w 0x3c4719423d827e 0x4fc0608413082e 0x1f7c48280a70306 0x15c02d8de30f0a))) (q (q (w 0x38344828ac909de 0x1f643ef87d308ba 0x6c6f187850fba 0x1e143ec81b70fde) (w 0x1c00d802d1bc6 0x5740d48e0c8183 0x2cbc263812f008e 0x3832023c01b0f0a)) (q (w 0x3042968047036e 0x1e01680070fb2 0x1f8433e86c715ad 0x55c25f40478036) (w 0x1314097807d1c82 0x129c2cd86408183 0x1314554856b0a06 0x30411d80c10722))))))) (q (q (q (q (q (q (w 0x1024023852d0fc6 0x19f43638571026e 0x6c01680070fc2 0x2ddc3e740079032) (w 0x131c1f484bc805b 0x1f8c15487930036 0xfa4747404781a2 0x1f8c00d820f0036)) (q (w 0xf2a068c0070552 0x1e4c26383ef1126 0x246c76484d681e3 0xe8c77a807101da) (w 0x131c1f78893125a 0x206441587f50f26 0x1fbc068801b01e2 0x63410f878281e3))) (q (q (w 0x6c07884c30d6a 0x111c35440d181a2 0x6c10780d081e3 0xa641a2822281a3) (w 0x34415441578542 0x2fb4208877a81a3 0x60e09d87e30c82 0x3443fa81050986)) (q (w 0x174c4f4843d1d1e 0x4dc003801b0986 0x1174084418d8036 0x1f3c40c88270022) (w 0x1fd441587ef01a2 0x17145f787988023 0x130c35a8105043e 0x63400d80111d1e)))) (q (q (q (w 0x884354401181a2 0x1dec3d5805103b2 0x11745cc8bef0286 0x4ec40c882700fe) (w 0x34445681050692 0x4260c680110742 0x14415580831d55 0x2d940a1877b0f56)) (q (w 0x34082807f1732 0x2064078849d0982 0xe841a480d10276 0x20ac084818d0022) (w 0xb8409883cd0fea 0x6c00883490742 0x460c680d10276 0x4600881370035))) (q (q (w 0x22d43d581ed0359 0x34600d807d05f2 0x14412082050449 0xfb40a18afb0cee) (w 0x17643c9807f015e 0xad400d80d1026a 0x254c1058269040e 0x1f3c0828857066a)) (q (w 0x55c2628b8f104e 0x296405c80070fc2 0x2e440c801b0022 0x1e4a057c0110036) (w 0x414068c7ab16ca 0x50405c8de31032 0x1f8452c80af14be 0x4dc00d8011098a))))) (q (q (q (q (w 0xc8433c40118036 0x12f408287cf10ae 0x2be00d8011098e 0x28bc47c803b0381) (w 0x1f3c04a801081e3 0x42605780958f26 0x1e4c08481210fb1 0x19dc00d40af815e)) (q (w 0xc841b686a48213 0x140c7018857116a 0x2adc23c87cf0ade 0x6a425e810509ee) (w 0x3dc038815f03be 0x6c26380110966 0x206404a80af1032 0x1aa42d4822a80e3))) (q (q (w 0x215c4a98321040e 0x12cc4f58eb30f9e 0x130c75889e901ce 0x1c474781050022) (w 0x1f8a04ac7930036 0x36ac3e7809515e6 0x4143e788570642 0x1c600d80711d1e)) (q (w 0x1fd204ac01b041e 0x125440c87e3035e 0x25400d8011156e 0x14411240959056) (w 0x39e2ef856e815f 0x1c40088c7b0129 0x6d4226808a812b 0x130c41587f50306)))) (q (q (q (w 0x2adc00d8e8f020a 0x25463d87e30f26 0x6c00880711bc6 0x6c0088ab7009e) (w 0x1f8a008c01b026e 0x22dc5654047808e 0x13140a0826b114a 0x1ce441a404f8fc2)) (q (w 0x1c63e787e30f56 0x1fd418f83750a49 0x285418c87cf0f26 0x4455886b3055a) (w 0x1e4c08780d08117 0x6c3e7821f098e 0x22e00886b30116 0x2b2c1d1819902d9))) (q (q (w 0x131433b89e70972 0x2ac440c808b0bde 0x4402382ad0d66 0x2143f140478036) (w 0x4404c85970f9e 0x6c09b80471032 0x22e00d890b008f 0x6c55b8677141d)) (q (w 0x1582023c0470116 0x39c04f81f90ea6 0x3545778d330016 0x5c408488210b06) (w 0x3bb431e84950d1a 0x6c6f180110f26 0x29e40f486a48117 0x209c3fa807f0116)))))) (q (q (q (q (q (w 0xb44008863d0d1a 0x2064023801b1bc6 0x13c06888188117 0x131452c84b9020a) (w 0x11c00d8de30116 0x22e023801101ba 0x61c045890b0035 0x4dc023808b0b76)) (q (w 0x2a7c2e940478036 0x1ac405c84c31062 0x4600d8011008e 0x11e00d84c70f25) (w 0x140c3c980f3034d 0x15ac17d87390ef6 0xcac0de835d17e6 0x6c3e788190fc6))) (q (q (w 0x156420485550a5a 0x57a045c0110ab6 0x77c04accf51de6 0x224c5f9877b00ee) (w 0x11c04588190f26 0x442aa852d0036 0x11c03687ce808f 0x1eac02882b080db)) (q (w 0x1dec5f781431056 0x1fc5f9810f1652 0x4ec3e7806d1032 0x10242aa852d008e) (w 0x11e008855b0ab2 0x1b6097886f0405 0x2dc25f8d1919b9 0x156c00d84c7025e)))) (q (q (q (w 0x14b40de8b291056 0xf4400885551032 0x29bc2c7408b808e 0xb04161874d03a2) (w 0x160c06a866f0d9e 0x13cc27886771042 0x8fc20680d30186 0x209c2b68eed0ad6)) (q (w 0xf4400d84951ce6 0x155440c852d037a 0x1e4c0b880dd0022 0x6f4594882b0116) (w 0x155402388190a5a 0xc44426408b8022 0x20ac53c8b0510ce 0x1b43c9807f1652))) (q (q (w 0x206404587e303d2 0x6c346804705a2 0xf4400885550a5a 0x252023c01b026e) (w 0x131c0d48c7300ee 0x22e33a87f480db 0x1ac04ac0470fe9 0x442aa80070f26)) (q (w 0x17bc03e8ef680d7 0x1e4c3fa84c70133 0x1564204801b00d6 0x1ae02380110ab6) (w 0x390466784b71171 0x1fd41c8807d025a 0x6c3c984c70116 0x156c2ac84090aaa))))) (q (q (q (q (w 0x1ae03580470022 0x6c3fa864d1215 0x1acc02380110ab6 0x37610b8a8e8117) (w 0x2a341fe85ef000d 0x4fc0a2810500a2 0x140c22684a7017e 0x1ac296856b0ada)) (q (w 0x10241c884c50aaa 0x6c008855b0ab2 0xe7c2cd80fc800f 0xfcc0258075083e) (w 0x13141de8a8d07f2 0x1c04a404b8722 0x23437c8506800f 0x209c41087ab16c2))) (q (q (w 0x20ac008806b0a5a 0xff41d1804f0bde 0xcc0288a8d097e 0x2fc09f8145020a) (w 0x140c2268677094e 0x1ac296856b0ada 0x102404a8391098a 0x6c008855b0ab2)) (q (w 0x12c0458f04809f 0x6c04a804f0b76 0x442ad85590812 0x4dc003806b0276) (w 0x1e00d806b036e 0x1c00885551031 0x1c55f8b28800f 0x5d440140119056)))) (q (q (q (w 0x13e1d681008097 0x20ca008c0110fe9 0x4bc0aa406b800e 0x23629f806a8117) (w 0x2ab41938a4f06c1 0xeb442040958e52 0xb1c333866b0c3a 0xd8c5f4849b0486)) (q (w 0x15ac04a83031c22 0x113c39487590802 0x25618e8a350ada 0x22c072886519b9) (w 0x3de0e980770f7e 0x3f644b8c4713a1 0x2840d1811902cd 0x20c04880f7067e))) (q (q (w 0x74c15780ad0156 0x14a40b9876d00ee 0x1246c189328123 0x3940bf800d029a) (w 0x2246308155017e 0x1dc77180ab0106 0x12615681d50ef6 0x15b42268a350122)) (q (w 0x100437280950f26 0x2342b6845f089e 0x4431e8a35063a 0x200a008c80100d6) (w 0x2002044c0070996 0x463fa8011060e 0x44046893f0f55 0x85466e40119002)))))))) (q (q (q (q (q (q (q (w 0x17ec67c808a811b 0x85c10a877700ee 0x26c017800c8123 0xbe05f80e501de) (w 0x1f7204ac1bd0021 0x4bc3ef8d530086 0x265c0488cdc8137 0x6ec04d8d830482)) (q (w 0x1a1c34c850b0a0a 0x4bc17083210d2e 0x443e785630352 0x39aa048c06b012a) (w 0x92c185409b867e 0x1c4c35189d1112e 0x1dc5df80fc8157 0x2843bc8271020a))) (q (q (w 0x6a404d81bb1476 0x158c4a880ab189a 0x1a6204dc1730ace 0x242077c33d04e2) (w 0x4403580950136 0x1db42fd80f68123 0x26e3df81bb025e 0x1dec6c186550145)) (q (w 0x4bc17089010092 0x6a404d87cf0376 0x2460488011012a 0xec08c889501f9) (w 0x284138861705a6 0x31344a88a3b067e 0x244051c9510156 0x1ac0b985670ac6)))) (q (q (q (w 0x212a048c0950022 0x2ae23c87df00ee 0x117405580490135 0x14fc2b4844d08be) (w 0xbe0358edf005e 0x3f4512803b194d 0x3bc024c455067e 0x5cc29f856912a2)) (q (w 0x244017806b1dbe 0x1fd43c980950022 0x8ba017c011036e 0xbc400409183f6) (w 0x26e0038e24805f 0x2ae008802f0a7e 0x2fc24f88a9107d 0x1e4c09780770116))) (q (q (w 0x38b419b81a918e6 0x44017809b0156 0x28a07bc011036e 0x213c0bb85670ac6) (w 0xbc07b809b012a 0x113c02440a38022 0x254407785690f3a 0x26c05180ab0866)) (q (w 0x4401780f7012a 0x46008802f04ba 0x320c3e880430f29 0x8545ee402f800e) (w 0xba024c2e30116 0x38ea045c0110996 0x234c73940958086 0x2540ea804900ce))))) (q (q (q (q (w 0x19e00887cf025e 0x1e4a04dc899044d 0x20ca033c08b00ce 0x1f4a045c0070996) (w 0xab404840a3860e 0x85c40e87ef1b0a 0x41402880a305c6 0x35c2dd813f028a)) (q (w 0x22c051c7cf036e 0x1dfa033c01100ce 0x359409c87990086 0x2543c2408b8b72) (w 0x2ae02187ee812b 0x2ac15688db1ce5 0x22c3e780950f26 0x22c051801100ce))) (q (q (w 0xb4a033c01100ce 0x28ec19f860b19aa 0x39cc2dd808b8a7e 0x19e033801100d6) (w 0x1f54156809b11a9 0x22610b821d0112 0x1ff4044808b0f85 0x1f9c2e785c70ffe)) (q (w 0x442dd80671006 0x16b411b4011800e 0x2264e6893680cf 0x22e1648c550595) (w 0x256269812f02d1 0x1bfc0a2885f16bd 0xd8416e81cf051a 0x26e06b81cf0a9e)))) (q (q (q (w 0x3c4ed824112a9 0xc844e28501020a 0x2543c9409b8136 0x20cc41587cf0136) (w 0x265c5734095905e 0x26e64e830305fa 0xd8a051c1cf0a35 0x114c513865d1a16)) (q (w 0x141428d40ab839e 0x3de19581bd0a16 0x1972080c07d04c9 0x1d44594121864a) (w 0x1a0c6208a5f096e 0x4b63b584cf0be2 0x3de0de80a701ed 0x6f407b88f50129))) (q (q (w 0x1fd422e86731002 0x4fa04ac82f1056 0x3b4c08287931b5a 0x1f3c09686831882) (w 0x3de41984cf0be2 0x4d633988011a62 0x3dc09a81010f25 0x200441581a5104e)) (q (w 0x1b1207bc5f10ce6 0x133c0de80f70d1a 0x157c1aa80950be2 0x3bb43a54095905e) (w 0x73c06b8e111072 0x69441386711042 0x200428585050fea 0x1e4a07bc63d0ce6)))))) (q (q (q (q (q (w 0x18f449080f712d6 0x141404d40f78bda 0x19cc400809b8a16 0x3de0d2882701ee) (w 0x1a0c400809b1241 0x209c07b84cf0ce6 0x69404a863d0bda 0xc940554095905e)) (q (w 0x26e22980a3065e 0x22c204ac0950949 0x8a2051c32d17a6 0x178454040ab8402) (w 0x25604a882e81ef 0x1f8a080c1e11959 0x1dea09ac0951da2 0x24ac3e7829d150e))) (q (q (w 0x20844f6807f0b82 0x69419b8793104e 0x129435c863d09b6 0x133c3f186711002) (w 0x4d604a8673026a 0x8b20a0c0950fc5 0x53603d82ab0f22 0x17c40a68b6f0ef5)) (q (w 0x19c4410807f04a6 0x14fc41581a5104e 0x4d609a8141094a 0x5361d383ad0729) (w 0x1f3c0d4892b1001 0x19c4660886706f2 0x1abc19b85ed055a 0x133c45541559066)))) (q (q (q (w 0x1dec2de89ba82af 0x20044f688210fea 0x209c19b829d02ae 0x19c40aa882b034a) (w 0x55633988330d5e 0x5543e789311001 0x2543c987e30ce6 0x25641784a5026a)) (q (w 0x2b4108865511a9 0x381c041806f0622 0x1be15681d9053a 0xf0c0068bdf110d) (w 0x220410e872d0b62 0x85c5914083842e 0x175c04140ad8e5a 0x224c374839a8107))) (q (q (w 0x1af412f4135899a 0x3240a04155899a 0x26a04ac095105e 0x73c523856f1456) (w 0x2bfc09880ac8137 0x13240f340ad8986 0x10635e80408263 0x1d41178a851775)) (q (w 0x2d5203ac5ef001a 0x3a44f5414181ae 0x2462f4809081d3 0x24da031c063165d) (w 0x35ac0ac41579152 0x27ac076415f82ba 0x5a60af812918c2 0xf120b6c45d0839))))) (q (q (q (q (w 0x5d6268846b0772 0x20ac04a81b71209 0x20ba0bfc7f50f26 0x5fe0bf8183894a) (w 0x6365978993097d 0x20ac064816d0fc5 0x5fc4178095094a 0x2e24419416d8fea)) (q (w 0x20bc04988190f26 0x205c749417f812a 0x19cc04d88008333 0x2540cc8793094a) (w 0x20ac417816d02fe 0x3a4c06486028137 0x4b60968ed28347 0x1f3a0ccc1990345))) (q (q (w 0x209c415880104ca 0x19cc03e81a5094a 0x6640d1812d0be2 0x26e417816d0136) (w 0x4b641081411001 0x1fd20a0c1ff1065 0x20bc3398671025a 0x5fa096c793012a)) (q (w 0x4b42f584cf165a 0x1f8a096c09b105e 0x1aac25281410192 0x20bc04d812d09a6) (w 0x15436e4095812a 0x8e4318847e8137 0x175c10b84f90b62 0x13e41a3821a8193)))) (q (q (q (w 0xb6a096c2170bc2 0x137408d4141839a 0x308c475865a8237 0x5b635982ad0c46) (w 0x3bd2055c5e50155 0xd0a0bfc15b1142 0x18b46eb41998d6a 0x49e09389ea8347)) (q (w 0x256417809505b1 0x42c5a686cf04ed 0x233a085c425022a 0x15aa08ac1e100ee) (w 0x38bc47641a5861e 0x315a0d3c2b50592 0x3bec16441ad876a 0x2bec1268e3e835f))) (q (q (w 0x23b416480170186 0x37ba0ddc095056a 0x14ec34941d1848a 0x328c3cc41d98c26) (w 0x5120f0c7a70f4a 0x2be16581ed015e 0x3220f3cddb1055 0x79c41940838106)) (q (w 0x79e02b83e28193 0x30c37f844b0a4d 0xb7417e828d01a6 0xccc4f788e5047a) (w 0x1e4c064881883f3 0x33c6f48d208193 0x70434d81e683f7 0x45c06182d70d02))))))) (q (q (q (q (q (q (w 0x203415a80f118ae 0x11742e780070f9e 0x145439240f1812a 0x16c08541c19dba) (w 0x42e0678b65028a 0xe8c0f3cbf71041 0x42c07383d3003a 0x11742e78905061a)) (q (w 0x203403f8217012a 0x6c24a80f1104e 0x20ac04a80c9000e 0x254003880c81e3) (w 0x42c1e980e683ff 0x11742e383a9075e 0x12540ff8095120a 0x25407880c90036))) (q (q (w 0x2a92064c82b036e 0x315c08b8eb7013e 0x1a6c75f409f856a 0x334c061895304d2) (w 0x2062073cc57022e 0x30744d640c98192 0x3243c940f18752 0x42e5c688328193)) (q (w 0x2fc0be8a5f0f9d 0x154c0828409027e 0x130c4c589e9097e 0x1214759822482fb) (w 0x3ac410b82ab0e5a 0x14441387cf0ef6 0x5f41d1897f07c6 0x130c04a85cf0216)))) (q (q (q (w 0x941b382de8403 0x85c0f28523053a 0x209c3e7877b0f56 0x130c09f8b63017e) (w 0x1cb404384848407 0x85c0f280ad014a 0x209c3e7877b078e 0x4147608b830812)) (q (w 0x1184085817d0406 0x130c1e88201089a 0x1f8c0fc8832810f 0xc646e84087810e) (w 0x1eac29180fb004a 0x209c3e781ab17aa 0x42c0d484c307a2 0x21c06481b50fc6))) (q (q (w 0xaac05740878192 0x37ac250877b0cda 0x85c04180d713da 0x1f8c41387cf1002) (w 0x29604383d10216 0x8f2056c1f91005 0x21c05280ad01ae 0x139c0d58064814b)) (q (w 0x209c3e788010106 0x6d41e8810b0fc6 0x1964068087014a 0x43402d80cd0835) (w 0x33c5f78145020e 0x15c02d873a810f 0x16ac688405b828a 0x148c0be88c1096e))))) (q (q (q (q (w 0x1f3c3d587e303ba 0x165c2e783d1010e 0x130c04a8b8d03f2 0x367435682cc814b) (w 0x2d5c40740ad812a 0x5340a240af812a 0x198c34285a107b2 0x173c2ff8e6508ae)) (q (w 0x16a066c60d012a 0x21c400806701ae 0x3340fc860d014a 0x2b406b880080b7) (w 0x173c02d81d1015e 0x324406860d012a 0x18cc2d1405b80ca 0x19ac15b80878b42))) (q (q (w 0xc2a052c0670592 0xb24057c7290e22 0x114422b86670d0a 0x29411a85ff1cca) (w 0x2545c6860d0b9e 0xc441b38b04819b 0x1dec291802508de 0x130c3e787ab0fc6)) (q (w 0x2b60e880ac81f7 0x183404a85cf019a 0x35c07d8800819b 0x2e3440680cd017e) (w 0x6a40da81b30356 0x19406483d100b6 0x1834056405b9066 0x16e0ff805a80cb)))) (q (q (q (w 0x316a056c6911065 0x152c41940cd8cd2 0x27a07dc3d100b6 0xaf44a5409f81ce) (w 0x3ec06489bd0f56 0x42404a40e780b6 0x1bf412386488213 0x144c22b85f706fe)) (q (w 0x1b4c39f84011bbe 0x15c22585491c62 0x4440da8c8f074a 0x1f8c0848821190e) (w 0x157c04f87cf18f6 0x30c06985cf008a 0x32404a8827019e 0x11607d805b01ce))) (q (q (w 0x44464780cd136d 0x11415e87e30eae 0x32407380cf0f56 0x25402d80fb0b9e) (w 0x33f4133800a808b 0x114415400b836a 0x64c07740458f26 0x62c1ae40578b0a)) (q (w 0x15c36e82fd05e2 0xcb45d382dd0076 0x18e202bc2b511ba 0x9d202dc6650d0a) (w 0x15340e084570c7e 0x202204fc28d0a8a 0x32604a88130022 0x1f3a066c4cb0f7d)))))) (q (q (q (q (q (w 0x1ac40640e7971a 0x1f4207dc09501df 0x3ea084c7c5000e 0x22447f410b81ce) (w 0x4fc028810510f6 0x2062044c217028a 0x209c145814d9116 0x38a0c5c10b008a)) (q (w 0x203202dc08900b6 0x120c20840e38316 0x37b4044877b0a5a 0x1741f040898986) (w 0x129c0ed837b0ef6 0xe8c04480bf004a 0x148c17d828902fa 0x19045d08cfd036a))) (q (q (w 0xb441e884c30fc6 0x22602288270516 0x33f40da830300b5 0x10143bd82af1742) (w 0x1f8c0b880d70baa 0x18f414580891002 0x38c413855f008a 0x16e07d880d0216)) (q (w 0x39a044c2790129 0x22404a85bb030e 0x11c406405b80b6 0x11e02d80951066) (w 0x209c0d68e170f9d 0x1043db877a80b7 0x22615680db0f56 0x16c40c87af1642)))) (q (q (q (w 0x11c02288270bba 0x328c1af87ce80b7 0x188c2ee835e81c7 0x256406e410b904e) (w 0x1774419810b0f9e 0x2b7c69b40dd904e 0x38c06e88190217 0x177402d88330c46)) (q (w 0xf4402384a9104e 0x1c3eb4047808a 0x1c40d405b8fca 0x112c37040dd900a) (w 0x25400884d481c7 0x33c071814482fb 0x6dc06887ab020e 0x22a451240d18a7e))) (q (q (w 0x5cc037840d14be 0x20343e78ca501a2 0x140c0db8eed008a 0x5f424a8c291712) (w 0x20643f183d1171a 0x22604487ce80df 0x1f8c0378045171a 0x2a037c09501de)) (q (w 0x11c03780950b8e 0xeb406a838e8017 0x1bfc38e86d30896 0xd82068c5c70e06) (w 0x171c06882670682 0x6d45d082fd012a 0x34606180d301ae 0x2c06883031741))))) (q (q (q (q (w 0x2e07d804700de 0x1be40c80890fc5 0x29e40378beb0159 0x52404a85c70c7a) (w 0x25cc04a863d0152 0x2e02380450016 0x1164e8824b112d 0x11e18185771739)) (q (w 0x2742005c00b0f25 0x1f22037c8ed10fe 0x1f043e587c51936 0x1ddc64d87748113) (w 0xa72054c76f0ee2 0x28cc0f080890d7e 0x157c346867d036e 0xe0c4a08236815b))) (q (q (w 0x2a405682b500de 0x19243228a270c16 0x17f4561890f052a 0x1cbc38180950c7a) (w 0x1bac37d87090e0a 0x116461440ad8dfe 0x1922056c529015a 0x12b2068c5fd038e)) (q (w 0x124c337868f081e 0x1b7447c80d107fe 0x400c82950946 0x7d40df81770006) (w 0x8dc06788970226 0x1cbc39b82b500de 0x1bac37d87090e0a 0x328c41340038dfe)))) (q (q (q (w 0x20a037c0891042 0x1f3c4108827025a 0x2b4001868d0c7a 0x182c19c8a9c8007) (w 0xe0018b8d00de 0x1854041c53f1c55 0x26540f387ce815b 0x9845c6806f0c6a)) (q (w 0xe346863d0006 0x1922037c72711f1 0xb22068cd23144e 0x141a071c2b70602) (w 0x38c38287031586 0x41e06781c3053e 0x6dc096c10d027d 0x8dc16681f10e76))) (q (q (w 0xc2948149820e 0x106401c809c82ef 0x73461680530282 0x227c51380d1052a) (w 0x27637d87090e0a 0x50c27a8031033d 0x14c40db8b89021a 0x27638186d3013a)) (q (w 0x5dc06980c30a52 0x34600580030c26 0x43616482b70291 0x30b414a85890c89) (w 0x2cc28b870d0cde 0xb1c34985311586 0x1d4404e82b70d0e 0x43406180d301ae))))))))) (q (q (q (q (q (q (q (q (w 0x12b204ec10700ce 0x39ac0ec890f05de 0x34404e853b08a6 0x348a04ec00b0006) (w 0x28fc74589370a8a 0x16443358a3e8167 0x38c37f81ab0bb6 0xc40a140d1819e)) (q (w 0x1fd2018cb13033a 0x2c305882701ee 0x392c349410d901a 0x19c16486670d2a) (w 0x2e440c40d181a2 0x34406b87f51002 0xc04e880d021a 0xc2c164409d8016))) (q (q (w 0x289439486670e22 0x34611a8e6b07ae 0x4362fb8acd0c85 0x28fc2a68579015d) (w 0x209a057c0030592 0x35c3fa8801156e 0x1a64296810d015e 0x203433386630d0a)) (q (w 0x8d430a8e650682 0x3ec0058003013a 0x191c47d40038fc6 0x11a43de409d865a) (w 0x20442f08c81015f 0x22465188070fda 0xccc0598b12821b 0x4fc0a28051021a)))) (q (q (q (w 0x184c305854f104e 0x328c03d87ec8167 0x226044810d0152 0x2332054c1b50165) (w 0xccc58986950026 0x2a40da813f028a 0x132c2a786ff013a 0x1be196806e8153)) (q (w 0x14c0a180390101 0x15140b340398526 0x1bfc38380318062 0x2e8419982fd058a) (w 0x1b8c36980390112 0x132c4138e050dbe 0x34c061806f02e2 0x1a6201cc1b50152))) (q (q (w 0x182c69a83330062 0x1bfc37186d3036a 0xe43058d350e06 0x5c405480d30186) (w 0x208c00388068063 0x25401880ee8073 0xa340da8a9a8063 0xe00580030062)) (q (w 0xc63e9828b0f81 0xa2c2968a2d0f9d 0x203440087e3156e 0x209c005882b0fea) (w 0xdac37f40538006 0x6dc294813f028a 0x546c0406f81ae 0x20c0a2812d0c36))))) (q (q (q (q (w 0x1bc0db8b89146e 0x1f1a029c05301ae 0x2f62037c7d90516 0x1f8c03082ad08ce) (w 0x1bc26480b908fa 0x209c2ee8031077a 0x20ac029880d171a 0x25407780030016)) (q (w 0x89c157877a8063 0x72c09e889703da 0xbf404e8a4306c2 0x23ec5d481af040e) (w 0x17a029c2b5065a 0x1fd440c87cf0172 0x14c406882b0bba 0x132c413882b0bba))) (q (q (w 0xe01880030016 0xc640580071059 0xe04a800301dd 0x128c285856309fd) (w 0x641f68a310942 0x2002029c0d70de2 0x1f3c2248053156e 0xef464d8bf70502)) (q (w 0x18f42e487f51416 0x39a029c095000e 0x14c41587e30516 0x132c413800b0006) (w 0x3394082888480a7 0x200423487bd00a2 0x206426480b91902 0x13ea02fc7f50b76)))) (q (q (q (w 0x23ec2d982070a5a 0x14c02f4061865a 0x3bc0058003104e 0x592001c80d012a) (w 0x1a3446887cf02c6 0xa029c4a9104e 0x20cc3f181330302 0x17e001882700a6)) (q (w 0x14b43bd847b1031 0x50c25881cb039e 0xca464a8d45007e 0x334c06980c312a6) (w 0x5c43d58c57022e 0x69201fc4a90a8e 0x20ac6438539014e 0x1be0e78171018a))) (q (q (w 0x15440b583c10019 0x2fc13781a30812 0x2064291827b1986 0x1f3c10b80cb00de) (w 0x17c0b887ab007e 0x151c2f080531066 0xc25488270fea 0x2e3407740038016)) (q (w 0xef403480950952 0x2c41387f50bc2 0x30c0928952807f 0x315c08b8cd301a6) (w 0x369a02fc80d0462 0x208441581ef0a22 0x31ec3f186770196 0x17c3e78217003e)))))) (q (q (q (q (q (w 0x20342a380531066 0xfc41387f50bc2 0xe04a800b0006 0x6ec0e8810700cd) (w 0xad42ce860d1d12 0x1940568106807f 0x14e04a85c3019e 0xfe04a85c3007d)) (q (w 0x2542e180650149 0xf41d9405f8c1a 0x114c0688ac50c0e 0x19402f85ff08b2) (w 0x19602980950b86 0x30a40538ecd0819 0x35c0db8b890a7e 0xc005805300ca))) (q (q (w 0x1be438f843880a7 0x29a42858c4d0e02 0x1962c18a3514d6 0x5e400c8e7f15f5) (w 0x211415a811303f6 0x19e06b80e30dfe 0x35c39e81971251 0x1a641a0820c80d3)) (q (w 0x10e430b854d1392 0x1bb437b871f00d2 0x5451b86d3000a 0x25406b8145025a) (w 0x2d41c640058356 0x1bb4364871d0312 0x1a606b80690dce 0x35c01e803513b9)))) (q (q (q (w 0x398c14b4035812a 0x51402c833319fa 0x2f9c30b83b280b3 0x6d402c406f810e) (w 0x1bec3848001195e 0x2d6c2d240018a9e 0xae4369803d14c6 0x1b9c00089610cd6)) (q (w 0x62a787030d9a 0x60008d9d19f9 0x1bcc381872300dd 0xe2c2c7403d8df6) (w 0x370c162871d1b6e 0x99c67e40598b06 0x153c6bc803c80df 0x1bc00080350b06))) (q (q (w 0x1fea000c0d715e6 0xcc0344035906e 0x35c09f8145002a 0xb8a019c1b5002b) (w 0x41425f83a31786 0x297c0ab403d96ca 0x694281838316e6 0x1fc5358abf1712)) (q (w 0x3b6c3e7803d0f56 0x19dc78088210b06 0x254001868d0b2e 0x200400587f5098a) (w 0x1a603f8232807b 0xc01e880d0a6e 0x31401f8052807b 0x51201fc03d0006))))) (q (q (q (q (w 0x8a4028807b069e 0x22c0f688f9040e 0x35c15a89190412 0xab401e8003175e) (w 0xfc41585ef0fc6 0x19201fc00b0fea 0xfc03f80150b7e 0xc06280d70016)) (q (w 0x56265803d012a 0x1fd405c89bd1019 0x34f4415403d9032 0x1f8c01e87ab18ba) (w 0x20643fa80b9101a 0x1fd405c880d1822 0x2c00188011032 0x824033403d802a))) (q (q (w 0xfe06b82b5008a 0x1f3c08185c30009 0x20640628095007e 0xd046a48698800b) (w 0x1a8402f849f04ce 0x1f3c08185c30c1a 0x35c3f18005171a 0x1fd424a85470992)) (q (w 0xca002c0951032 0x31400280010b7e 0xc00a803d012a 0x14e403440018016) (w 0x254001800101de 0x7744de87aa800b 0x6c3f186b50686 0x32aa00ac819012a)))) (q (q (q (w 0x2bbc02c86cf085e 0x30c33b882101aa 0x323c0da8cc31cde 0x1fd400280150222) (w 0x6c48580c50016 0x407785971066 0x1fda000c0950006 0x1e82001c7e9000e)) (q (w 0x200a002c7ad000e 0x10c42b6400b8036 0x40c3e040158a6a 0xab446440338fa6) (w 0xfe1de8bd8807b 0x201a000c0010f25 0x25402187e90b9a 0x1d141e440458002))) (q (q (w 0x202c46587490256 0x2fdc02184471032 0x1242029c0011946 0xab435e8c2106a6) (w 0x1a6423b8bcc80b3 0x75c6b9860b0812 0x4143d585b11d82 0x23ec5d48b7f040e)) (q (w 0x1f3c400832d056a 0x19dc02c87e301de 0x25400385d10c4e 0x3a2202fc001099a) (w 0x81c31785b10c16 0xcb402388fb0076 0x17e02f882a80cb 0x1ba4248864b0505))))))) (q (q (q (q (q (q (w 0x9a033c2ad0d7a 0x69a013c5dd00fa 0x30540eb8523187e 0x1c4196811f0232) (w 0x13dc77a87cf005a 0x4266813b092a 0x10c3e7402d86aa 0x2f7444640698002)) (q (w 0x20043d58b1f03ae 0xf1c5e787f51042 0x2ea403081050746 0x1774266802d00d2) (w 0x2540008043004e 0x1242013c09501de 0xab435e80590e2e 0x10c04a800702aa))) (q (q (w 0x9e01387e30002 0xb603e85e1015d 0x209c40680271055 0x2d743a440279032) (w 0x202cc00102be 0x320401640438086 0x20340348826805b 0x2002013c02700ae)) (q (w 0x27ac09a8d8d0d82 0x4140ae815900a2 0x1fd4410833f10ae 0x13343e787e303c6) (w 0x40168027012a 0x3bc413880d0086 0x17a013c819012a 0x203441385d700a6)))) (q (q (q (w 0x194034402d804e 0x1462eb8095000e 0x1f8a029c1690001 0xb431e880d00a2) (w 0x18bc47c4051804e 0xcfc18083090076 0x78c02987ab1cce 0x19dc3e7880100a2)) (q (w 0x18f401385d70086 0x20342668007005a 0x3bc41380950002 0x232a013c819012a) (w 0xb601387cf14ea 0x2064021c46d0fc5 0x19c3df40518002 0x4346881900a2))) (q (q (w 0x1f3423687de80a3 0x146000881900a2 0x85c465812711a9 0x1ffc42385410bba) (w 0x12a433e802d00a2 0x9c00088190042 0x2344013402d812a 0x15e033800080a3)) (q (w 0x9a016c0510059 0x2c943bd40518a5e 0x206426c87cf022a 0x17e01388510002) (w 0x8b4128876105bd 0x85c236811505ca 0x1862f0807d09b2 0x31b477a82191185))))) (q (q (q (q (w 0x178403087bf0dd2 0x440c854b00fa 0x9c02f87650c7a 0x20ca016c051005a) (w 0x110a02fc001016e 0x2b7c2048d4d0352 0x1f443c086b10c46 0x2c26c85dd00be)) (q (w 0x27fc41580950002 0x9c40c8021005a 0x275c5004061812a 0x85c08a877b0372) (w 0x4010800b09b2 0x1ce44e84065812a 0x19e00080bf01e6 0xb40308065123d))) (q (q (w 0xbca030c0271032 0x18402140658d6a 0xb404a80210016 0x1f3c00080271032) (w 0xeec3c084088087 0x10544f080990fca 0x1f92034c4d900fa 0x188c085405780ae)) (q (w 0x42ee806900ae 0x254010800b0952 0x1a60f1819880af 0x2545028a071c7a) (w 0x1a43f1406f8002 0x1242034c0011032 0x1c635a81e303e6 0xcec64a80550ee9)))) (q (q (q (w 0x48c42c80c712a6 0x26a02ac7ed0f4a 0x215c4a987330676 0x7bc082877b0fea) (w 0x31b40ac807700aa 0x274447680bf002e 0x78c13e807105f6 0x20cc034882b0fc6)) (q (w 0x184021805700de 0x84016800b09b2 0x25401380011032 0x564074815c8017) (w 0x19dc005402d8002 0xa9a005c82700a2 0xef43658863072e 0x4021c80d0bc2))) (q (q (w 0x4bc469815a80a3 0x3054090836280ab 0x14cc00e8517060a 0x6f4776856d0ade) (w 0xc422e82170072 0x7604a849500be 0x131c5ea8ef500a9 0xc022801c8073)) (q (w 0x25402884cb0212 0xe2cb800b0cee 0x14e43fa8b291055 0x2c3e7805f037a) (w 0x1f3a00ec0030b2e 0x7429b804582ca 0xe00185970016 0x68c1b18eaf0e71)))))) (q (q (q (q (q (w 0x1d244198289199e 0x233c171822d0352 0x1f426e87cf042e 0x132c00185e10002) (w 0x2a001c5970016 0xc2cb801d810a 0xb1c05882c88007 0x14a028c0010276)) (q (w 0x5c0114057898e 0x2c15a82c70592 0x2a00bc7f50b2e 0x3ae2011c09500f2) (w 0x29e4559837111de 0x5c17d80231056 0x1fd4419859705a2 0x5e07d80030fc6))) (q (q (w 0x48c42c8cf312a5 0x2c15a85391c2a 0x17e0b688328047 0x8a030c1d50235) (w 0x116a011c3090602 0x8c16381ed012e 0x1f8c02f80610f56 0x5c33b807d0bc2)) (q (w 0x415a80fb0952 0xc2cb800b0abe 0x1f3c63d87e2802f 0x5e00b80031066) (w 0x2c29b804511a2 0x14a011c0170b2e 0xc3f1404583aa 0x75402b880c80a7)))) (q (q (q (w 0x14c01187ab0002 0x17e011880c80af 0x3bb4034c26d10d9 0x6c447c8a250a1e) (w 0x1fa419f8a3b0492 0x23e2037c63d0016 0x388c19f8a3b00d2 0x18f451987f51dda)) (q (w 0x131c005889300da 0x15c03781730002 0x165c00b802300a6 0x14c0d087f480a7) (w 0x15c00b85970016 0x5e01180010086 0xe63eb80390f7d 0x224c77a80550f9d))) (q (q (w 0x5c01c805f098e 0xe00080030046 0x743f240178a8e 0x2542cb80030036) (w 0x41429680a0803b 0x4268888514aa 0x2c00180170022 0x7600e80950b2e)) (q (w 0x84c1568ae91501 0x2b44015822b045e 0xef44598ad510c6 0x1344026807d0bc2) (w 0x400e80170022 0xc00d85970016 0x75402c401d812a 0x3b401b40238002))))) (q (q (q (q (w 0x424431837b019a 0x2fec1de8ad10f86 0x1344026807d0bc2 0x7400b84a90022) (w 0x2542cb800b0006 0x5e41380038002 0xea400ec5391c25 0x320a015c0170fea)) (q (w 0x404a87ef00ca 0xc8407840378006 0xdc41987f510ae 0x136401681050aea) (w 0xac005881903c6 0x20341688001073a 0x78c0cc88328017 0xe74000800b1032))) (q (q (w 0x326464880d88057 0x14e400e81b1095e 0x5c015880f0f56 0x1f415a839d00c2) (w 0x2e40680010016 0x446781270059 0x123c186811c802f 0x22bc0de869d1922)) (q (w 0x3c200ec3a90a72 0x1bf44ab86f51afa 0xa3c14983210cd2 0x1ce40c78c150336) (w 0x5c3bd81d70f56 0x7440c84d9022a 0x1f8c41987f50752 0x473988270f9e)))) (q (q (q (w 0x7604a800b0006 0x5fa015cef502b5 0x1f426e83bf0e92 0x40e9845a805b) (w 0x10940a588a6806f 0x1ce40e489f11766 0x157c00a80370f56 0x209c0d48aef0b06)) (q (w 0x25441580031216 0x1eac3a0877a802b 0x5440c8403022a 0x6a401685ef1056) (w 0x1f8c3e7880f002e 0xc000801d09ba 0x14b44ea401d8016 0x34941d489ad12f2))) (q (q (w 0x1f3c41987f503d2 0x2c0018e73104e 0xde00e8355012a 0x77c01685ef08b5) (w 0x13743e7846d002e 0xc000801d006e 0x220c005c80d0016 0xefc3a4802a803b)) (q (w 0x2a015c5ef08e2 0xb600188270fe6 0x2641e2817b1211 0x54361844d0bde) (w 0x19f42af85370ada 0x242c413800b0d1a 0x6a440786770006 0xb43fa84dd002e)))))))) (q (q (q (q (q (w 0x400e80950fc6 0x100c5e787aa802b 0xb43fa80151032 0x7400580010fc6) (w 0x137403e802a802b 0x1a7c41583d50fea 0x5423688190a6e 0x400e88271216)) (q (w 0x203400580950006 0x254035800b8a8e 0x9200bc88b002b 0x19c3d583f103ae) (w 0x14417d88190172 0xcb45e78ba90076 0x42638495056a 0x5c3f187cf0016))) (q (q (w 0x7b44934017802a 0x1b4c114801901be 0x81c08c8dc30bde 0xec1ae80310512) (w 0x2e4c0de896505aa 0x1f4254832b028e 0x20a415a8af70002 0x254001800b000e)) (q (w 0x12a426588030212 0x5c0058011000e 0x6a4648401d812a 0x2fc5f48c330802) (w 0x10cc30b80fd020a 0x14a416a803b144a 0x419f853f1476 0x167400b87d50022)))) (q (q (q (w 0x1efc3ee87e5056a 0xc0058007003a 0x394452401d812a 0x11f46198073078a) (w 0x43d5882b03ae 0x134440c80258016 0x1344051800b0002 0x740138bcf0002)) (q (w 0x2c5d481050952 0x19942cf8d748057 0x6400984a107c2 0x4e6e182c50da6) (w 0x27bc1ad81b90e15 0x133405180130f6a 0x200440c87f50b02 0x167447d80470002))) (q (q (w 0xec2548027056a 0x2c5d48119065a 0x1f3c00e80170056 0x2c25480ef0fc6) (w 0x4a436b4013812a 0x20647808f05004a 0x171c43a85c30006 0x12a404a8013004e)) (q (w 0x1fd426580010016 0x12a426580270b8e 0x2f3c04a80130016 0x235a009c0150fc6) (w 0x223c47c882b040e 0x1f400584d1067e 0xc41380158002 0xb540828b30802f))))) (q (q (q (w 0x224c15a8003067e 0x2540058011098e 0x5e00980170002 0x20ac1568d010459) (w 0x1f42dd80950b86 0x6629f833f0002 0x7600580450001 0x39cc0018019104d)) (q (w 0x4c0018095002e 0x5e04a800b00d6 0x2c2548015004d 0xc4498b30802b) (w 0x21da00cc0010016 0x206441581e308ce 0x399c17d802586aa 0xb5408280191002))) (q (q (w 0x9c15a833f111e 0x743d580150952 0x206200ac0010016 0x2c0008015099a) (w 0x8bc6e98034802b 0x4001807d082a 0x170c41582ad0b76 0x25400584a9004e)) (q (w 0x6473980948033 0x21d400e80030f56 0x25401380150b8e 0x3bc000800b0952) (w 0x25400584a9002e 0x9c7cf0026 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1245237),(1,1892405),(2,702630819223224348),(3,17114521721),(5,1753141),(8,7933054824775393484853),(9,1490997),(13,17114497145),(15,1044935730004959337),(16,123703179010133),(17,972883634666315829),(18,869298092444090464),(19,56081536172085),(23,64987142069435882510139416),(24,1080933187922559062),(25,8301935614672255844406),(30,8892402627797768077505),(31,2854823456165929225745022443547449630180057264),(32,8892344059559316684945),(36,64986515033279558147293320),(37,9371900838335818244189),(39,31133566480225695843909636),(44,972878135564673077),(45,864760405808562240),(49,569517707998593444808884674713),(58,72846082639502609317249158),(67,272378244514564304673461092396),(70,118209782161543),(71,4219246330294658315468693994274948),(72,1031434827399012488),(73,2040033),(74,983093),(79,11601929379992173116547763704982294936773428682770),(85,8892362064610836152453),(92,123709488275657),(93,1044962121371689126),(94,842259452048605331),(96,968391031363395737),(98,712789),(100,69521499724059278435860533),(109,1085491218207924381),(110,1008875593884500054),(112,1753140),(117,86321663205428),(122,69822679760921),(123,130857387614409),(124,86321663090740),(127,8265042131474853978208),(128,1013428673683046545),(152,1013428127350202518),(155,1744948),(156,8486403079601895841820),(166,15033958527),(169,69521167628613414246621321),(176,382821912922955784),(183,7969898769480768733329),(186,1085485721589457049),(193,983136),(194,103363288014900),(198,569517707998593444808213340310),(200,12886147127),(202,1876020),(251,11611185204),(254,11074052148),(295,468429891147636781),(300,118207567093831),(319,13825794191),(333,968384433085456537),(340,426008),(359,103365100077108),(378,2109620688360076568632187592876057),(383,1013431976378949785),(395,106115556941876),(408,55313890842610679671480390),(411,116558702321757),(441,8523368657784315240580),(498,4362526745),(543,1044961019443609733),(546,69521204589664903401627795),(563,141303419248704),(564,123709689569481),(569,8892362086603686486152),(613,8523620417),(656,6087893975317026086985),(673,1035919731637133382),(686,56823350899569048402034740),(784,46731190542358),(861,4362502177),(872,17282012711239140517567363847633354780),(903,2250764014361342476316),(918,118209782268051),(920,688180),(943,983092),(945,106115557154868),(988,8855473088856117289024),(1082,977365238222078024),(1092,69521204589664903871520921),(1102,7932924201696649879686),(1104,12282151047),(1113,8560262140434176327816),(1118,69826370789401),(1119,572010483352510493),(1120,534855083486272505822936105063),(1123,1144045712428294318),(1138,69823350833184),(1155,3579051189256885346324),(1160,454914145604223049),(1183,436900846605959197),(1222,972895730301067411),(1262,544992186539229222),(1269,10268852361),(1270,125357748035653),(1285,131956697145449),(1302,69825297047577),(1307,46731391868947),(1319,69825296998447),(1321,4132561616003654074417),(1327,118209782145156),(1339,69825297129531),(1354,743153319124181060),(1399,3837386693622905561120),(1420,8264843976389180268597),(1425,69521536635570077278847113),(1429,972895730301067417),(1447,3837377684775725768740),(1451,4686017992406457950253),(1476,69825498677273),(1488,69823350931481),(1497,436884902144081949),(1509,7969961814377993674887),(1511,69823350874141),(1518,86321931657350),(1540,69521536667095274670841990),(1541,14429905031),(1565,77380624486820780614983845),(1570,544996034964398118),(1593,85771571437601),(1627,999917878961954963),(1648,508960090381090833),(1659,7969961814378463568008),(1662,69823350833177),(1681,34156176249234388490338350),(1690,69826370871355),(1701,468426593351049284),(1705,55313890842610679671480414),(1730,106115154411670),(1735,106115154411686),(1772,1080990369707925609),(1819,8486529200182671515712),(1821,8486403099393105141824),(1838,968380035039068307),(1888,1013430327178879126),(1901,69825498374169),(1920,126459139006569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2707304 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1eaa00ac4cb0f35 0x400580130536 0x5c5e787e2802f 0x44263818c802f) (w 0x4c09780950006 0x2f7200cc00b0002 0x1640a9815b1142 0x4009812f0006)) (q (w 0x12200ec0170016 0x2c0008013025e 0x404680128057 0x8441a8402d8016) (w 0xd639680bd05c2 0x2ac11285211021 0xe62f2843e806f 0x2d3c4ee82c5009d))) (q (q (w 0x81c01c88110b06 0xd4006800f006e 0x23941ae8289005a 0x4bc01581a9029e) (w 0x12a443a80270026 0x1f6419984c70ff6 0x5c00c8001099a 0x2540058007003a)) (q (w 0x27ac0a88034801f 0x4c0978095000e 0x354a015c00b0002 0x3c40a833104b2) (w 0x4bc00e84cd0056 0x6401380010026 0x3e00584a9002e 0x2caa00ecb190fb1)))) (q (q (q (w 0xc01682ff1812 0xae000800b0026 0x4c09780031645 0x72016c00b0002) (w 0x5c00c800f0056 0x4007801d099a 0x3e00b80190016 0x133400bc1d700b1)) (q (w 0x25414d801901ba 0x4c00584a90002 0x1df426681008057 0xd745d981c501ba) (w 0x1418282e10642 0x12a4007805b0056 0x4c0978095000e 0x1faa007c00b0002))) (q (q (w 0x9c2e38875002e 0x404a829b0032 0x3c009800b0952 0xe4048808e802f) (w 0x5d4157848104fe 0x22fc71b87b908e6 0xc04a801503d6 0x1f41718cf7002e)) (q (w 0x2c000812f0032 0x5c00e8013001e 0x19642b98cb6802b 0xa42138dd9001a) (w 0xff410888c70726 0x33dc171815b1166 0x1f409888a108d2 0x3b042dd80070006))))) (q (q (q (q (w 0x2c0098001025e 0x2f3c09c401d812a 0x25400a801d1c76 0x5600b800f0006) (w 0x1344064801901fd 0x404a84cd098e 0x3c00584a90006 0x206c05f89068033)) (q (w 0x74182815b1006 0xbc002807d0182 0x5c00c801500b6 0x1c254813b001e) (w 0x4c09782d1012a 0x30ea002c00b0002 0x8bc6c282e106d2 0x1f467b82ad0bde))) (q (q (w 0x23043d3400f825e 0x24fc46087fc802b 0x5bc639853f002a 0x304097800f1056) (w 0x25400380130046 0x1400080030016 0x5e0318010802b 0xc0008095002a)) (q (w 0x5600280130016 0x222467b83650049 0x2540038815001e 0x4c00580010006) (w 0x111444e4019800a 0x3c00c8bcb13d6 0x5401388c1102a 0x25400180070952)))) (q (q (q (w 0x2c0008013025e 0x1f40164015800a 0x2c00081e319ee 0xc200cc0050026) (w 0x12c3be8c7319c2 0xc060816f001e 0x4c0118001025e 0x5440d80050952)) (q (w 0x25400580070032 0x6400a881b002e 0x2c00380030002 0x560028013012a) (w 0x133426880111031 0x2c00a8001098e 0xa840484015812a 0x1f40078dd91b0a))) (q (q (w 0x254003800309a2 0x2c0008013025e 0x18a003c015000a 0x4407f400f898e) (w 0x254003800f0192 0x2c25480030002 0xe00a80050026 0x2c00184cd0031)) (q (w 0xe0ca80018002 0xaa2002c001026d 0x416740078002 0x3e000875e8017) (w 0x1572008c0010309 0x439840138002 0x5e000870e802b 0x3aa00cc00101c1)))))) (q (q (q (q (q (w 0x418b401d8002 0x9600080f88047 0x1aea013c00103f9 0x40fb40298002) (w 0xb600082f48057 0x1a5a000c0010ec5 0x32017c68509de 0x293c00b4025804a)) (q (w 0x89200bc24514ee 0x32018c2a10056 0x302c01580271cba 0x9e76d8006801b) (w 0x92015c3371711 0x34005801d803a 0xac01187cf1816 0x540138007092a))) (q (q (w 0x3600c8819029a 0x208200cc0c50029 0x17bc01e40238006 0xf94003402588fa) (w 0xdcc1d18542804f 0x1d4004898d0e5a 0x2626487cf1816 0x34004828919f9)) (q (w 0x294c54a800a8057 0x5c017801d1a96 0x27b401680130f56 0x1fd460580051002) (w 0xbec67e83330f9e 0xac00180231742 0x2e0118007004e 0x1f3c00f82171e01)))) (q (q (q (w 0x9c00580030b76 0x182c01281908017 0x1c09d800d117a 0x151436889108027) (w 0x1884335866d0a9a 0x157c08780f5145a 0x1c3fa8015001a 0x2002009c0130046)) (q (w 0x7600687f50172 0x1f8c78082ad007d 0x119c3fa84c908fa 0x7424a80030b76) (w 0x8c00680130b9a 0xab43f140138016 0x1740b040098012 0x36c02087ab0ef6))) (q (q (w 0xcc3f182ad0f9e 0x4c005800d0012 0x203400380150046 0x52004c00f1056) (w 0x3c004800d0042 0x2e01387ce8013 0x2ea009c3810059 0x21a00ac2170bc2)) (q (w 0x160c5778b571a6a 0x5a00ec0090c1a 0x4c127813f013e 0x41467e8ba1146e) (w 0x5417187f513da 0x200400e8827042e 0x18f400288211416 0xb4401480070012))))) (q (q (q (w 0x157c0c1800b0006 0x22f4003400b801a 0x4e3e780090c1a 0x1440080f713d9) (w 0xaec2a28d230b1a 0x182c30a86130cd6 0x1c45e80f5145a 0x209c01180090b92)) (q (w 0x1f3c009880d0006 0x440184003905e 0x297c3f180011b1e 0x1834622400185c6) (w 0x81c10b88270012 0x8c41780030002 0x34049800b101a 0x6c41940018032))) (w 0x78001000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h20 h28 h44 h58 h59 h62 h64 h79 h92 h122 h126 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u84 := (R (R (R Z4032 u20 20) u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2707304 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4122 u62 62) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u84 Z925 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2792⟩,⟨(R Z272 u5 5),(R u85 Z1168 85),Z2056,(R u122 Z3092 122)⟩,⟨Z509,Z1506,(R (R Z2325 u105 105) u125 125),Z3522⟩,⟨Z718,Z1726,Z2487,Z3923⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4146 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z1016 84),(R u101 Z1934 101),(R Z2832 u53 53)⟩,⟨Z399,(R u84 Z1219 84),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u15 Z530 15),Z1553,Z2366,Z3645⟩,⟨(R (R u15 Z747 15) u143 143),(R Z1763 u97 97),(R (R Z2615 u59 59) u179 179),Z3951⟩⟩,⟨⟨(R u65 Z115 65),Z1076,(R u101 Z1987 101),Z2875⟩,⟨Z460,Z1294,(R (R Z2222 u105 105) u123 123),(R Z3312 u126 126)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u15 Z1573 15),Z2394,Z3746⟩,⟨Z789,Z1801,Z2650,Z4053⟩⟩,⟨⟨(R Z164 u20 20),Z1129,Z2030,Z2911⟩,⟨Z480,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2267,Z3412⟩,⟨Z618,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2437,Z3868⟩,⟨Z821,(R (R Z1842 u44 44) u164 164),(R u84 Z2683 84),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4126,(R u65 Z21 65),(R u65 Z21 65)⟩,Z954,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2804 u117 117) u126 126)⟩,⟨Z287,Z1182,(R u57 Z2067 57),(R u57 Z3124 57)⟩,⟨Z515,Z1517,Z2336,Z3546⟩,⟨Z723,Z1732,Z2548,Z3931⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4153,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1038 84),(R u101 Z1938 101),Z2840⟩,⟨Z403,Z1223,Z2170,(R (R Z3263 u123 123) u125 125)⟩,⟨Z542,Z1558,(R Z2379 u126 126),Z3663⟩,⟨Z777,Z1773,Z2626,Z3957⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1080 21),(R u101 Z1998 101),(R (R Z2885 u64 64) u184 184)⟩,⟨Z466,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2254,Z3317⟩,⟨Z593,Z1586,(R u15 Z2400 15),Z3774⟩,⟨Z793,(R Z1813 u97 97),Z2658,Z4057⟩⟩,⟨⟨Z176,(R u21 Z1140 21),Z2042,(R u57 Z2926 57)⟩,⟨Z489,(R u21 Z1449 21),Z2272,Z3489⟩,⟨Z650,Z1642,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3896⟩,⟨(R Z825 u79 79),Z1850,(R u84 Z2689 84),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4133,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z967 84),(R u37 Z1909 37),Z2813⟩,⟨Z300,Z1197,(R u57 Z2080 57),Z3231⟩,⟨(R u15 Z519 15),Z1529,Z2347,Z3603⟩,⟨(R u15 Z730 15),Z1749,(R (R Z2565 u58 58) u178 178),Z3937⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4166,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1044 21),(R u37 Z1960 37),Z2851⟩,⟨(R u1 Z408 1),Z1228,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3298⟩,⟨Z554,Z1562,Z2385,Z3670⟩,⟨(R u15 Z781 15),Z1785,(R (R Z2642 u113 113) u123 123),Z4035⟩⟩,⟨⟨Z141,(R u85 Z1103 85),Z2017,Z2894⟩,⟨Z472,Z1341,Z2258,Z3322⟩,⟨Z606,(R Z1603 u79 79),Z2411,Z3817⟩,⟨Z797,Z1818,Z2674,Z4064⟩⟩,⟨⟨(R u84 Z181 84),(R u21 Z1144 21),Z2048,(R u122 (R u121 Z2974 121) 122)⟩,⟨Z497,(R Z1470 u157 157),(R u37 Z2281 37),Z3498⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1654 u92 92),Z2469,Z3908⟩,⟨Z903,Z1859,(R u84 Z2693 84),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4139 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z972 84),(R u37 Z1914 37),Z2824⟩,⟨Z363,(R u84 Z1213 84),Z2126,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z524 15),Z1540,(R Z2355 u62 62),Z3635⟩,⟨(R u15 Z737 15),Z1754,Z2600,Z3945⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1060 85),(R u37 Z1972 37),(R Z2856 u117 117)⟩,⟨(R u65 Z434 65),(R u57 Z1245 57),(R (R Z2217 u105 105) u123 123),Z3308⟩,⟨(R Z564 u79 79),(R u15 Z1569 15),(R u15 Z2389 15),Z3703⟩,⟨(R u15 Z785 15),Z1796,(R (R Z2646 u113 113) u123 123),Z4043⟩⟩,⟨⟨Z152,(R u85 Z1108 85),Z2025,Z2906⟩,⟨Z476,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2262,Z3351⟩,⟨(R Z614 u92 92),Z1620,Z2420,Z3824⟩,⟨Z817,Z1825,Z2678,Z4070⟩⟩,⟨⟨Z185,(R u85 Z1158 85),Z2052,(R u122 (R u121 Z2981 121) 122)⟩,⟨Z502,(R (R Z1496 u89 89) u125 125),(R Z2299 u173 173),Z3506⟩,⟨Z687,(R Z1658 u92 92),Z2483,Z3914⟩,⟨(R u84 Z921 84),Z1868,Z2766,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4123,(R u1 Z5 1),(R u1 Z5 1)⟩,Z926,(R u101 Z1889 101),Z2795⟩,⟨Z284,(R u85 Z1169 85),Z2057,(R (R Z3103 u92 92) u123 123)⟩,⟨Z510,Z1511,Z2329,Z3524⟩,⟨Z719,Z1727,(R u57 Z2490 57),Z3924⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4147,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1018 84),(R u101 Z1935 101),Z2837⟩,⟨Z400,(R u84 Z1220 84),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u15 Z531 15),Z1554,Z2368,Z3649⟩,⟨(R (R u15 Z748 15) u143 143),Z1765,(R (R Z2616 u59 59) u179 179),Z3952⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1077 21),(R u101 Z1988 101),(R (R Z2880 u64 64) u184 184)⟩,⟨Z462,Z1296,Z2250,(R Z3313 u126 126)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1580,(R u15 Z2395 15),Z3749⟩,⟨Z790,Z1808,Z2652,Z4054⟩⟩,⟨⟨Z172,(R u21 Z1130 21),Z2031,(R u57 Z2923 57)⟩,⟨Z481,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2268,Z3447⟩,⟨(R u15 Z619 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2439,Z3871⟩,⟨Z822,(R (R Z1843 u44 44) u164 164),Z2685,(R (R Z4077 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4129,(R u65 Z25 65),(R u65 Z25 65)⟩,Z956,(R u37 Z1906 37),Z2806⟩,⟨Z288,Z1190,(R u57 Z2070 57),(R (R Z3129 u53 53) u62 62)⟩,⟨Z516,(R Z1524 u62 62),Z2340,Z3547⟩,⟨(R u15 Z725 15),(R Z1734 u33 33),Z2551,Z3932⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4163 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R u84 Z1039 84) u92 92),(R u101 Z1940 101),Z2841⟩,⟨Z404,(R u84 Z1225 84),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3295⟩,⟨Z546,(R u15 Z1559 15),(R Z2380 u126 126),Z3665⟩,⟨(R u15 Z778 15),Z1774,Z2630,(R (R Z3959 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1081 21),(R u101 Z2000 101),Z2886⟩,⟨Z469,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2255,Z3318⟩,⟨Z596,Z1588,(R u15 Z2401 15),Z3810⟩,⟨Z794,(R Z1814 u97 97),Z2659,Z4058⟩⟩,⟨⟨(R u84 Z177 84),(R u21 Z1141 21),Z2043,(R u57 Z2927 57)⟩,⟨Z491,(R u21 Z1452 21),Z2273,Z3491⟩,⟨Z651,Z1646,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3902⟩,⟨(R Z827 u79 79),Z1853,Z2690,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4134,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z969 84),(R u37 Z1910 37),Z2814⟩,⟨(R u15 Z305 15),Z1202,(R Z2086 u33 33),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z520,Z1532,(R Z2352 u62 62),Z3604⟩,⟨(R u15 Z731 15),Z1750,(R (R Z2567 u58 58) u178 178),(R (R Z3938 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4167 u62 62) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1046 21),(R u37 Z1961 37),(R Z2853 u117 117)⟩,⟨(R u1 Z415 1),Z1232,Z2201,Z3299⟩,⟨Z558,(R u15 Z1563 15),(R u15 Z2386 15),Z3689⟩,⟨(R u15 Z782 15),(R Z1787 u33 33),(R Z2643 u113 113),Z4038⟩⟩,⟨⟨Z146,(R u85 Z1104 85),Z2019,Z2895⟩,⟨Z473,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2259,Z3325⟩,⟨Z609,(R Z1605 u79 79),Z2413,Z3820⟩,⟨Z814,Z1819,Z2675,Z4067⟩⟩,⟨⟨Z182,(R Z1154 u151 151),Z2049,(R u122 (R u121 Z2975 121) 122)⟩,⟨Z498,(R u85 Z1475 85),(R u37 Z2284 37),Z3500⟩,⟨Z671,(R Z1655 u92 92),Z2471,Z3909⟩,⟨(R (R Z904 u17 17) u20 20),Z1865,Z2694,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4140,(R u1 Z45 1),(R u1 Z45 1)⟩,Z980,(R Z1931 u166 166),Z2826⟩,⟨(R Z374 u136 136),(R u84 Z1215 84),Z2135,Z3245⟩,⟨(R u15 Z525 15),Z1543,Z2356,Z3637⟩,⟨(R u15 Z743 15),Z1756,Z2604,Z3946⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1062 85),(R Z1983 u167 167),(R Z2858 u117 117)⟩,⟨(R u65 Z443 65),(R u57 Z1248 57),(R Z2218 u105 105),Z3309⟩,⟨Z565,(R u15 Z1570 15),Z2390,Z3706⟩,⟨(R u15 Z786 15),Z1797,Z2647,Z4046⟩⟩,⟨⟨Z156,(R u85 Z1109 85),Z2027,Z2907⟩,⟨Z477,Z1384,Z2263,Z3352⟩,⟨(R Z615 u92 92),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2425,Z3825⟩,⟨Z818,Z1828,Z2679,Z4071⟩⟩,⟨⟨(R u84 Z186 84),(R u85 Z1159 85),Z2053,(R u122 (R u121 Z2982 121) 122)⟩,⟨Z503,Z1500,(R u101 Z2304 101),Z3517⟩,⟨(R Z693 u142 142),Z1712,Z2484,(R (R Z3916 u62 62) u126 126)⟩,⟨(R u84 Z922 84),Z1869,(R (R Z2777 u53 53) u62 62),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4124,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z934 u81 81),(R u101 Z1891 101),(R (R Z2801 u117 117) u126 126)⟩,⟨Z285,(R u85 Z1170 85),Z2058,(R u57 Z3117 57)⟩,⟨Z512,Z1512,Z2330,Z3525⟩,⟨Z720,Z1729,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3925⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4150,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u84 Z1036 84) u92 92),(R u101 Z1936 101),Z2838⟩,⟨Z401,(R u84 Z1221 84),(R u122 Z2160 122),(R (R Z3260 u123 123) u125 125)⟩,⟨Z532,(R u15 Z1556 15),Z2370,Z3651⟩,⟨(R (R u15 Z749 15) u143 143),Z1770,(R (R Z2618 u59 59) u179 179),Z3953⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1078 21),(R u101 Z1995 101),(R (R Z2881 u64 64) u184 184)⟩,⟨Z463,Z1305,Z2251,(R Z3314 u126 126)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1583,(R u15 Z2398 15),Z3756⟩,⟨Z791,Z1809,Z2653,Z4055⟩⟩,⟨⟨(R u84 Z173 84),(R u21 Z1131 21),Z2033,(R u57 Z2924 57)⟩,⟨Z486,(R (R Z1393 u89 89) u123 123),Z2269,Z3449⟩,⟨(R u15 Z621 15),Z1635,Z2444,Z3872⟩,⟨Z823,(R (R Z1844 u44 44) u164 164),(R u84 Z2686 84),Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z4131 u62 62) u126 126),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R Z957 u17 17) u20 20),(R u37 Z1907 37),Z2811⟩,⟨(R Z297 u69 69),Z1191,(R u57 Z2074 57),Z3211⟩,⟨(R u15 Z517 15),(R Z1525 u62 62),Z2342,Z3550⟩,⟨(R u15 Z727 15),(R Z1735 u33 33),(R (R Z2562 u58 58) u178 178),Z3933⟩⟩,⟨⟨⟨Z87,Z4164,Z87,Z87⟩,(R (R u84 Z1040 84) u92 92),Z1957,Z2849⟩,⟨Z405,(R u84 Z1226 84),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3296⟩,⟨Z547,Z1560,Z2382,Z3666⟩,⟨(R u15 Z779 15),Z1775,Z2639,Z3960⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1083 21),Z2011,Z2888⟩,⟨Z470,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2256,Z3319⟩,⟨Z602,Z1592,(R u15 Z2402 15),Z3813⟩,⟨Z795,(R Z1815 u97 97),Z2661,Z4061⟩⟩,⟨⟨Z178,(R u21 Z1142 21),Z2045,(R u57 Z2928 57)⟩,⟨Z492,(R u21 Z1456 21),Z2275,Z3495⟩,⟨(R (R Z665 u69 69) u79 79),Z1652,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3903⟩,⟨Z883,Z1854,(R u84 Z2691 84),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4137,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z970 84),(R u37 Z1911 37),Z2815⟩,⟨(R u15 Z308 15),(R Z1203 u20 20),Z2117,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z521,Z1537,(R Z2353 u62 62),Z3613⟩,⟨(R u15 Z734 15),Z1751,(R Z2590 u113 113),Z3939⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1050 21),(R u37 Z1969 37),(R Z2854 u117 117)⟩,⟨(R u1 Z421 1),(R u57 Z1239 57),Z2205,Z3300⟩,⟨(R Z559 u79 79),(R u15 Z1565 15),Z2387,Z3690⟩,⟨(R u15 Z783 15),(R Z1788 u33 33),(R (R Z2644 u113 113) u123 123),Z4041⟩⟩,⟨⟨Z148,(R u85 Z1106 85),Z2022,Z2902⟩,⟨Z474,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2260,Z3327⟩,⟨(R Z612 u92 92),Z1606,Z2414,Z3821⟩,⟨Z815,Z1821,Z2676,Z4068⟩⟩,⟨⟨(R u84 Z183 84),(R u85 Z1156 85),Z2050,(R u122 (R u121 Z2976 121) 122)⟩,⟨Z499,(R u85 Z1481 85),(R u37 Z2285 37),Z3501⟩,⟨Z681,Z1656,Z2478,Z3910⟩,⟨(R (R Z906 u17 17) u20 20),Z1866,Z2753,(R (R Z4112 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4141,(R u65 Z63 65),(R u65 Z63 65)⟩,Z982,(R u101 Z1932 101),(R Z2829 u53 53)⟩,⟨(R Z375 u136 136),Z1216,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3246⟩,⟨Z528,(R Z1550 u126 126),Z2359,Z3639⟩,⟨(R (R u15 Z745 15) u143 143),(R Z1760 u97 97),Z2610,Z3949⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1066 85),(R u101 Z1985 101),Z2859⟩,⟨(R (R Z455 u89 89) u105 105),(R u57 Z1251 57),(R (R Z2219 u105 105) u123 123),Z3310⟩,⟨Z566,Z1571,(R u15 Z2391 15),Z3742⟩,⟨(R u15 Z787 15),Z1799,Z2648,(R (R Z4048 u62 62) u126 126)⟩⟩,⟨⟨Z159,(R u85 Z1110 85),Z2028,Z2909⟩,⟨Z478,(R (R Z1388 u89 89) u92 92),Z2264,Z3359⟩,⟨(R Z616 u92 92),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2434 u79 79),Z3854⟩,⟨Z819,Z1834,(R u84 Z2680 84),Z4072⟩⟩,⟨⟨(R u84 Z187 84),(R u85 Z1166 85),Z2054,Z3052⟩,⟨Z506,Z1501,(R u101 Z2311 101),Z3519⟩,⟨Z700,Z1723,Z2485,Z3917⟩,⟨(R u84 Z923 84),Z1870,(R (R Z2778 u53 53) u62 62),Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4125,(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,(R u101 Z1895 101),(R (R Z2803 u117 117) u126 126)⟩,⟨Z286,(R u85 Z1171 85),Z2060,(R u57 Z3118 57)⟩,⟨(R u15 Z513 15),Z1514,Z2333,Z3545⟩,⟨Z721,Z1730,Z2541,Z3928⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4152 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u84 Z1037 84) u92 92),(R u101 Z1937 101),Z2839⟩,⟨Z402,Z1222,(R Z2165 u105 105),(R Z3261 u125 125)⟩,⟨Z541,Z1557,Z2373,Z3661⟩,⟨(R (R u15 Z750 15) u143 143),Z1771,(R (R Z2619 u59 59) u179 179),Z3954⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1079 21),(R u101 Z1996 101),(R (R Z2884 u64 64) u184 184)⟩,⟨Z465,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2253,(R Z3316 u126 126)⟩,⟨Z592,Z1584,Z2399,Z3773⟩,⟨Z792,Z1811,Z2655,Z4056⟩⟩,⟨⟨(R u84 Z175 84),(R u21 Z1133 21),Z2034,(R u57 Z2925 57)⟩,⟨Z488,Z1447,Z2270,Z3488⟩,⟨(R Z643 u5 5),Z1636,Z2450,Z3895⟩,⟨(R Z824 u79 79),Z1848,(R u84 Z2688 84),Z4103⟩⟩⟩,⟨⟨⟨⟨Z35,Z4132,Z35,Z35⟩,(R (R Z959 u17 17) u20 20),(R u37 Z1908 37),Z2812⟩,⟨(R Z298 u69 69),Z1196,(R u57 Z2076 57),Z3226⟩,⟨(R u15 Z518 15),Z1527,Z2344,Z3602⟩,⟨(R u15 Z729 15),(R Z1737 u33 33),(R (R Z2563 u58 58) u178 178),Z3936⟩⟩,⟨⟨⟨Z88,(R (R Z4165 u62 62) u126 126),Z88,Z88⟩,(R (R u84 Z1041 84) u92 92),(R u37 Z1959 37),Z2850⟩,⟨Z406,(R u84 Z1227 84),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3297⟩,⟨Z548,(R u15 Z1561 15),Z2383,Z3668⟩,⟨(R u15 Z780 15),Z1782,(R (R Z2641 u113 113) u123 123),Z4034⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1085 21),Z2016,Z2892⟩,⟨Z471,(R (R Z1335 u89 89) u92 92),Z2257,Z3321⟩,⟨Z604,Z1597,Z2409,Z3816⟩,⟨Z796,(R Z1817 u97 97),Z2664,(R (R Z4063 u62 62) u126 126)⟩⟩,⟨⟨(R u84 Z179 84),(R u21 Z1143 21),Z2046,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z496,(R u21 Z1462 21),(R u37 Z2278 37),Z3496⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1653 u92 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3906⟩,⟨Z901,Z1857,(R u84 Z2692 84),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4138,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z971 84),(R u37 Z1913 37),Z2823⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1205 u20 20),Z2122,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z522,Z1538,(R Z2354 u62 62),Z3632⟩,⟨(R u15 Z736 15),Z1753,Z2594,Z3944⟩⟩,⟨⟨(R u1 Z92 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1970 37),(R Z2855 u117 117)⟩,⟨(R Z429 u137 137),(R u57 Z1242 57),Z2214,Z3307⟩,⟨(R Z560 u79 79),Z1566,Z2388,Z3696⟩,⟨(R u15 Z784 15),(R Z1791 u33 33),(R Z2645 u123 123),Z4042⟩⟩,⟨⟨Z150,(R u85 Z1107 85),Z2023,Z2903⟩,⟨Z475,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2261,Z3328⟩,⟨Z613,Z1609,Z2416,Z3823⟩,⟨Z816,Z1822,(R u84 Z2677 84),Z4069⟩⟩,⟨⟨(R u84 Z184 84),(R u85 Z1157 85),Z2051,(R u122 (R u121 Z2980 121) 122)⟩,⟨Z500,(R u85 Z1487 85),(R u37 Z2287 37),Z3505⟩,⟨Z684,(R Z1657 u92 92),Z2482,Z3911⟩,⟨(R u84 Z920 84),Z1867,Z2765,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4144,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z988 u81 81),(R u101 Z1933 101),(R Z2830 u53 53)⟩,⟨(R Z378 u136 136),Z1217,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3247⟩,⟨(R u15 Z529 15),(R Z1551 u126 126),Z2362,Z3644⟩,⟨(R (R u15 Z746 15) u143 143),(R Z1761 u97 97),Z2613,Z3950⟩⟩,⟨⟨(R u1 Z104 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1986 101),Z2869⟩,⟨Z459,Z1288,(R (R Z2220 u105 105) u123 123),(R Z3311 u126 126)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u15 Z1572 15),(R u15 Z2392 15),Z3745⟩,⟨Z788,Z1800,Z2649,Z4050⟩⟩,⟨⟨(R Z162 u20 20),(R u85 Z1111 85),Z2029,Z2910⟩,⟨Z479,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2266,Z3378⟩,⟨(R Z617 u92 92),(R (R Z1630 u64 64) u160 160),Z2435,Z3866⟩,⟨Z820,(R (R Z1839 u44 44) u164 164),(R u84 Z2682 84),Z4075⟩⟩,⟨⟨Z189,(R u85 Z1167 85),Z2055,(R u122 Z3089 122)⟩,⟨Z507,Z1503,(R u101 Z2317 101),Z3521⟩,⟨Z714,Z1724,Z2486,Z3918⟩,⟨(R u84 Z924 84),(R u37 Z1875 37),Z2791,Z4120⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
