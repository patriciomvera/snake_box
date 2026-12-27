import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit344456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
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
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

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
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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
private def s2400952 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 126458199326806) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 136901614297241) (lf 14832853203) (lf 3506491)) (node (lf 14429905049) (lf 56630687883271) (lf 1908965) (lf 3408241)) (node (lf 127005338427527) (lf 114912858300615) (lf 1080994217999302828) (lf 10201374744)) (node (lf 35737416605713) (lf 14564368595) (lf 7315628093) (lf 15369355310))) (node (node (node (lf 13356032135) (lf 128657893703776) (lf 13356032135) (lf 13356032135)) (lf 499757) (lf 6510321741) (lf 3342667)) (node (lf 1794187) (lf 7047094345) (lf 127558852591782) (lf 3449251)) (node (lf 15637815465) (lf 62127843418129) (lf 1085497268139327664) (lf 119857237147676)) (node (lf 3691405331) (lf 1540282755513507922) (lf 8657969249) (lf 128655075131446))) (node (node (node (lf 95118293082253) (lf 133056342933606) (lf 95118293082253) (lf 95118293082253)) (lf 35738221944865) (lf 6510338127) (lf 3391835)) (node (lf 10625612834976674545680) (lf 50033081278475) (lf 136905372803241) (lf 3473791)) (node (lf 3288703019) (lf 132505178579089) (lf 66528306159669) (lf 1335363)) (node (lf 16443154611) (lf 66526426882073) (lf 3424537) (lf 13825065027))) (node (node (lf 96766755176584) (lf 11953940565911115726914) (lf 15101264080) (lf 3359079)) (node (lf 1482921) (lf 5436448781) (lf 129207851638955) (lf 128652524994576)) (node (lf 3288719403) (lf 120410953392339) (lf 13872528070710125199416) (lf 15704809578)) (node (lf 35737953558581) (lf 136904298930389) (lf 3359023) (lf 16241942642)))) (node (node (node (node (lf 1335435) (lf 136353804124246) (lf 1335435) (lf 1335435)) (lf 1116994424628641944) (lf 14698569931) (lf 3408193)) (node (lf 14429905031) (lf 127008023060679) (lf 57731273482279) (lf 3539313)) (node (lf 8486322021408760414342) (lf 13960339654) (lf 62129722499121) (lf 131951596797976)) (node (lf 97318524526737) (lf 14832836821) (lf 1711438234393477180) (lf 133052584837166))) (node (node (node (lf 900812294652502150) (lf 15435874405) (lf 900812294652502150) (lf 900812294652502150)) (lf 4362575901) (lf 123709890978005) (lf 3457359)) (node (lf 10478164998020239958028) (lf 15638012103) (lf 62129454243913) (lf 3219847)) (node (lf 3154485291) (lf 62128917192721) (lf 64329148424243) (lf 126454307012636)) (node (lf 133602945179827) (lf 14564384967) (lf 3187075) (lf 1597504))) (node (node (node (lf 5301739527) (lf 136355146301546) (lf 5301739527) (lf 5301739527)) (lf 96718788228421268288241696) (lf 1843297) (lf 3539291)) (node (lf 417827) (lf 129206509478091) (lf 9150666052578913616040) (lf 85771570872336)) (node (lf 7315267629) (lf 132506252353681) (lf 112434528969722038816768052) (lf 14362001443)) (node (lf 1499191) (lf 53332287234073) (lf 3490077) (lf 14630469699))) (node (node (lf 114361021636744) (lf 1679561) (lf 106994141352965631956762658) (lf 3539303)) (node (lf 1876149) (lf 14027432139) (lf 7584194667) (lf 85772107743256)) (node (lf 96768768688294) (lf 981902380739748034) (lf 136904835801273) (lf 16241680498)) (node (lf 66524816023607) (lf 123709622395033) (lf 3326259) (lf 119860592590926)))) (node (node (node (node (lf 319495) (lf 126458467762266) (lf 319495) (lf 319495)) (lf 172627486801962) (lf 53332555817045) (lf 3522881)) (node (lf 10330573028833030774804) (lf 7896134315035445444742) (lf 1612345848116068390) (lf 3506547)) (node (lf 7046832169) (lf 62127843434573) (lf 13577380161132188794928) (lf 10940022812)) (node (lf 132503030849681) (lf 14832803989) (lf 210015311609918) (lf 13087719478))) (node (node (node (lf 1155211) (lf 16107044965) (lf 1155211) (lf 1155211)) (lf 532543) (lf 123709890928797) (lf 3359063)) (node (lf 53328528777241) (lf 14027399305) (lf 66528037642281) (lf 3441021)) (node (lf 7181000715) (lf 123709085573321) (lf 1666395090623021106) (lf 136349911810076)) (node (lf 3825639475) (lf 53332287348821) (lf 3449251) (lf 15033172032))) (node (node (lf 1216014781417340934) (lf 581699) (lf 106390194929471084095537232) (lf 3440993)) (node (lf 1466531) (lf 129206509461643) (lf 1630362445917470794) (lf 9664200720)) (node (lf 11879686315) (lf 50033618231379) (lf 136905641074869) (lf 15033172003)) (node (lf 1396149973103861810) (lf 136903762043093) (lf 3178789) (lf 1597541))) (node (node (lf 46731190542357) (lf 1876173) (lf 8929260084949279064226) (lf 3359083)) (node (lf 56628540153895) (lf 14832771277) (lf 7584194637) (lf 100065759117336)) (node (lf 1450033) (lf 1744981) (lf 1121530463204868280) (lf 11677466670)) (node (lf 66524816023605) (lf 1794139) (lf 3473719) (lf 128656685744206)))) (node (node (node (node (lf 11208302727) (lf 136354072559706) (lf 11208302727) (lf 11208302727)) (lf 4362575917) (lf 6241869909) (lf 3293509)) (node (lf 14563877001) (lf 5436416071) (lf 127008828350631) (lf 3252619)) (node (lf 11342766217) (lf 53331750412305) (lf 132506990739664) (lf 10469531676)) (node (lf 1080961228892078224) (lf 48934106587207) (lf 1056833) (lf 123157516910646))) (node (node (node (lf 24740957921293) (lf 16643981413) (lf 24740957921293) (lf 24740957921293)) (lf 516143) (lf 1008927827197264028) (lf 3490135)) (node (lf 35736342700049) (lf 1663051) (lf 132506789404873) (lf 3359103)) (node (lf 783720904639398026) (lf 123709085573265) (lf 1099011914909499570) (lf 12215148598)) (node (lf 3825639445) (lf 66526963769431) (lf 3383707) (lf 15704342592))) (node (node (lf 5436088337) (lf 1630403) (lf 123709890961617) (lf 3162467)) (node (lf 1384611) (lf 5436448843) (lf 15906726115) (lf 119856431841296)) (node (lf 12685025453) (lf 50033618214931) (lf 66528306077753) (lf 1876131)) (node (lf 12416639143) (lf 123709622509721) (lf 3309861) (lf 15704342595))) (node (node (lf 1499289) (lf 47834058006599) (lf 860261) (lf 3244397)) (node (lf 100617059377319) (lf 14832738445) (lf 132507057873101) (lf 113259898847256)) (node (lf 62125695688745) (lf 7852466261) (lf 1925339) (lf 117659421818926)) (node (lf 66524816023577) (lf 1558297154291458122) (lf 3359035) (lf 119861129461846))))) (node (node (node (node (node (lf 1138823) (lf 128657222615126) (lf 1138823) (lf 1138823)) (lf 136901614280857) (lf 14832853195) (lf 3522875)) (node (lf 1499271) (lf 98530627489893313900199942) (lf 1941733) (lf 3441009)) (node (lf 127005875298439) (lf 114363102478534) (lf 1974385) (lf 15369175064)) (node (lf 62126769446957) (lf 14832804051) (lf 1711438234930479196) (lf 126455514972206))) (node (node (node (lf 13745036271623) (lf 131956428636256) (lf 13745036271623) (lf 13745036271623)) (lf 499741) (lf 6510321693) (lf 3359055)) (node (lf 14631010442) (lf 7047159881) (lf 127008761233574) (lf 3473785)) (node (lf 15637881001) (lf 62128917192777) (lf 1990771) (lf 123155772080156)) (node (lf 7717969971) (lf 1540282755513507910) (lf 8657969217) (lf 131953610063926))) (node (node (node (lf 918828891648401546) (lf 136354877866086) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737953509409) (lf 6376087639) (lf 3440987)) (node (lf 1335331) (lf 99740291179273090748661770) (lf 136904835670185) (lf 3506559)) (node (lf 7315234859) (lf 132506252353737) (lf 7852679221) (lf 1597603)) (node (lf 16443187381) (lf 66526963769429) (lf 3490073) (lf 13826023502))) (node (node (lf 114358941221000) (lf 1646787) (lf 1859683) (lf 3408231)) (node (lf 1876137) (lf 7315628109) (lf 15772246187) (lf 131951059927056)) (node (lf 11142112670088899674150) (lf 133605092925651) (lf 13872528070710125068344) (lf 16107044899)) (node (lf 66524279136309) (lf 123709622493337) (lf 3440943) (lf 16643981379)))) (node (node (node (node (lf 1597579) (lf 123159932829786) (lf 1597579) (lf 1597579)) (lf 1116994424494424216) (lf 1794259) (lf 3440961)) (node (lf 117659959230598) (lf 127008023109831) (lf 57731273252903) (lf 3359091)) (node (lf 8486322024707295297670) (lf 13893189830) (lf 62129454063665) (lf 133051108442136)) (node (lf 132503030849709) (lf 16443449557) (lf 1056863) (lf 136351119769646))) (node (node (node (lf 1138699) (lf 15436914790) (lf 1138699) (lf 1138699)) (lf 12685050028) (lf 123709890977997) (lf 3490127)) (node (lf 990895282651824268) (lf 13490512009) (lf 66527500755017) (lf 3375485)) (node (lf 7181017131) (lf 123709085573325) (lf 1666395641519816786) (lf 128653330300956)) (node (lf 100067639189666) (lf 14430134471) (lf 3195139) (lf 13825065024))) (node (node (node (lf 5301985297) (lf 133057014022256) (lf 5301985297) (lf 5301985297)) (lf 96718788228421268288176160) (lf 53332555800609) (lf 3318163)) (node (lf 811043) (lf 113813212455051) (lf 1925227) (lf 10939924496)) (node (lf 7315365933) (lf 8265082710607389065360) (lf 136905641320661) (lf 14362632278)) (node (lf 31339772796967) (lf 66526963769369) (lf 3522845) (lf 14631329882))) (node (node (lf 5570453523) (lf 1745097) (lf 106994141370980030466244642) (lf 3211625)) (node (lf 1026919682631073954) (lf 14832738507) (lf 62129722712141) (lf 10200834072)) (node (lf 11812593834) (lf 1089988771796639938) (lf 136905574121688) (lf 16643981347)) (node (lf 66524279136297) (lf 136904298930329) (lf 3359031) (lf 123159127523406)))) (node (node (node (node (lf 581639) (lf 128657491050586) (lf 581639) (lf 581639)) (lf 172627486720042) (lf 53332555817037) (lf 3547567)) (node (lf 10330573028833030774792) (lf 8486430125394151096454) (lf 1612345298024710182) (lf 3277173)) (node (lf 7046897705) (lf 53331750412361) (lf 13577380161131920359472) (lf 95667980976156)) (node (lf 132503030833297) (lf 9003002018649834406036) (lf 1056889) (lf 113261912113206))) (node (node (node (lf 1400971) (lf 16108003440) (lf 1400971) (lf 1400971)) (lf 4362592311) (lf 123709890863261) (lf 3408215)) (node (lf 35736342732817) (lf 15638143177) (lf 108807456308923179341512744) (lf 3473789)) (node (lf 96218878664843) (lf 132505178595529) (lf 16443662547) (lf 11677319203)) (node (lf 4094074931) (lf 66526426882133) (lf 3482023) (lf 827456))) (node (node (lf 1187857) (lf 614467) (lf 106390194929471084095537184) (lf 3490145)) (node (lf 1859747) (lf 8043708269824413548682) (lf 1630362445917470762) (lf 13087408144)) (node (lf 12684992683) (lf 63227757764691) (lf 1103514964915290292) (lf 15033720928)) (node (lf 1396149973103861798) (lf 119311441764505) (lf 3195173) (lf 1876163))) (node (node (lf 117108525703317) (lf 1876181) (lf 8929278099347788546210) (lf 3391851)) (node (lf 30239724199943) (lf 15906513101) (lf 7584194605) (lf 10201071640)) (node (lf 35737416622125) (lf 5973385299) (lf 136904768684216) (lf 11677491246)) (node (lf 66524279119897) (lf 52233044189267) (lf 3506487) (lf 131955220676686)))) (node (node (node (node (lf 13355786375) (lf 15033213024) (lf 13355786375) (lf 13355786375)) (lf 4362575901) (lf 6241869901) (lf 3342661)) (node (lf 972878684850651272) (lf 5973286983) (lf 127558852821190) (lf 3375481)) (node (lf 15637749927) (lf 62127843434513) (lf 132506990739632) (lf 13087506460)) (node (lf 1466419) (lf 52232775721031) (lf 8658034801) (lf 12214640694))) (node (node (node (lf 9887797121270329483274) (lf 16644874360) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 4228309039) (lf 995415378645057692) (lf 3539287)) (node (lf 53328528744465) (lf 50033081294923) (lf 136904835915977) (lf 3383707)) (node (lf 1053936882281627786) (lf 132505178595473) (lf 2007157) (lf 524323)) (node (lf 7852204085) (lf 53332287348761) (lf 3326221) (lf 16107044928))) (node (node (lf 5436219409) (lf 1663171) (lf 123709823844560) (lf 3260771)) (node (lf 1417379) (lf 6241755211) (lf 15906726091) (lf 123154966773776)) (node (lf 15906250925) (lf 63227757748243) (lf 66528305946681) (lf 15435874339)) (node (lf 12282388647) (lf 136903762043081) (lf 3326245) (lf 15705071722))) (node (node (lf 1761433) (lf 56630687899719) (lf 893029) (lf 3309933)) (node (lf 127005875314855) (lf 1695823) (lf 132507057873069) (lf 117657945423896)) (node (lf 35737416622097) (lf 5973385237) (lf 16242262234) (lf 119858445107246)) (node (lf 94298575369917379513745432) (lf 1558296054712647754) (lf 3391803) (lf 123159664394326))))) (node (node (node (node (node (lf 1335431) (lf 131955757547606) (lf 1335431) (lf 1335431)) (lf 833265998702641304) (lf 14832853195) (lf 3350935)) (node (lf 1761415) (lf 118211393167559) (lf 2007269) (lf 3457393)) (node (lf 6715398561535624495238) (lf 114363102478534) (lf 62129722695761) (lf 126454038577176)) (node (lf 62126769446953) (lf 16443416787) (lf 1711438234930479164) (lf 128654538260526))) (node (node (node (lf 22541666230281) (lf 133055940280416) (lf 22541666230281) (lf 22541666230281)) (lf 4362575925) (lf 6241820701) (lf 3408207)) (node (lf 1286173) (lf 14027399367) (lf 1908841) (lf 3539321)) (node (lf 15637749897) (lf 53331750363153) (lf 64329148555347) (lf 10469810204)) (node (lf 7717937171) (lf 1540282755446358086) (lf 8657838145) (lf 133053121708086))) (node (node (node (lf 5301739531) (lf 131957099724906) (lf 5301739531) (lf 5301739531)) (lf 70922862469153) (lf 6376087631) (lf 3473755)) (node (lf 319523) (lf 99740291233316286277107722) (lf 8855486620552901755048) (lf 3539327)) (node (lf 4094042157) (lf 123709085524113) (lf 8121131093) (lf 13825064995)) (node (lf 16443154581) (lf 53332287332377) (lf 3522841) (lf 14362001475))) (node (node (lf 936845489248239752) (lf 1679555) (lf 63229100089443) (lf 3424615)) (node (lf 1482925) (lf 6241755149) (lf 1062978719843958954) (lf 133050571571216)) (node (lf 97318524510375) (lf 133605361361107) (lf 13872528070709319761976) (lf 16107462768)) (node (lf 35737953558569) (lf 136903762026649) (lf 3522863) (lf 16644595832)))) (node (node (node (node (lf 106663500660870) (lf 14630559834) (lf 106663500660870) (lf 106663500660870)) (lf 1414164371881738282) (lf 1794251) (lf 3473729)) (node (lf 1253401) (lf 118211393151111) (lf 1612345848116297798) (lf 3391859)) (node (lf 3825541159) (lf 1712209) (lf 13577380161132188991568) (lf 136349643374616)) (node (lf 97318524493969) (lf 14564368533) (lf 1056831) (lf 12214337590))) (node (node (node (lf 2885787659) (lf 15704342629) (lf 2885787659) (lf 2885787659)) (lf 12685050012) (lf 123709890977949) (lf 3162451)) (node (lf 18143888220177) (lf 14564335817) (lf 66527500754985) (lf 3391869)) (node (lf 3154468875) (lf 132505178595533) (lf 1666395641519816754) (lf 131951865233436)) (node (lf 133052988022946) (lf 118761685926086) (lf 3326211) (lf 14362001472))) (node (node (node (lf 5301985291) (lf 136355548954736) (lf 5301985291) (lf 5301985291)) (lf 96718788228421268019740704) (lf 53332555735073) (lf 3375457)) (node (lf 1368227) (lf 129207314800843) (lf 59930565173291) (lf 95667175669776)) (node (lf 7315234829) (lf 8855378520966094717072) (lf 136905641320629) (lf 14630469667)) (node (lf 11437260579666835947558) (lf 103972048106303450790821912) (lf 3211553) (lf 15033983072))) (node (node (lf 15944596496403) (lf 1876169) (lf 133606435250403) (lf 3309929)) (node (lf 1368103) (lf 15906480331) (lf 7315742797) (lf 10939990040)) (node (lf 11812593830) (lf 1089990970819895490) (lf 136905574121656) (lf 16644333688)) (node (lf 66524279136281) (lf 136903761928345) (lf 3408183) (lf 15369617486)))) (node (node (node (node (lf 4765048839) (lf 131956025983066) (lf 4765048839) (lf 4765048839)) (lf 1548349) (lf 6510321755) (lf 3178821)) (node (lf 14563877013) (lf 8486466154191170060422) (lf 128108608643271) (lf 3309941)) (node (lf 11879653543) (lf 62127843434569) (lf 132507057856721) (lf 100066027552796)) (node (lf 797232803100295312) (lf 1761367) (lf 1056881) (lf 117659958689846))) (node (node (node (lf 1663115) (lf 16241279077) (lf 1663115) (lf 1663115)) (lf 4362592303) (lf 1008927827197329612) (lf 3424599)) (node (lf 53328528777233) (lf 14564270217) (lf 108807751488355205353373736) (lf 3506557)) (node (lf 129204361732267) (lf 114912858284177) (lf 134706483716307) (lf 11678277678)) (node (lf 7852171315) (lf 48934106603545) (lf 3514795) (lf 1876032))) (node (node (lf 5435957261) (lf 680003) (lf 106390194929471084095471648) (lf 3514795)) (node (lf 434221) (lf 8634058123378647646346) (lf 1630362445917274154) (lf 113259361976336)) (node (lf 11611234445) (lf 63228026200147) (lf 1117027413064843444) (lf 1876003)) (node (lf 1396149973036711974) (lf 123709622509769) (lf 3227941) (lf 15435874371))) (node (node (lf 116560313385109) (lf 1026937276964864194) (lf 1876069) (lf 3457387)) (node (lf 56628540203047) (lf 14027432077) (lf 62129722466349) (lf 10201096216)) (node (lf 62125695688749) (lf 6241820755) (lf 1990891) (lf 13087653934)) (node (lf 35737953443865) (lf 12765570287955625001034) (lf 3522871) (lf 133054732320846)))) (node (node (node (node (lf 1368199) (lf 15369764960) (lf 1368199) (lf 1368199)) (lf 532541) (lf 6241869853) (lf 3211591)) (node (lf 1286283) (lf 7047028807) (lf 127558852821158) (lf 3408249)) (node (lf 12416589993) (lf 62128917192781) (lf 132506990543024) (lf 113260167282716)) (node (lf 3691421747) (lf 52232641470535) (lf 8658034785) (lf 15369420854))) (node (node (node (lf 86321394720907) (lf 128658296356966) (lf 86321394720907) (lf 86321394720907)) (lf 35738222010417) (lf 6510338139) (lf 3211609)) (node (lf 53330676293657) (lf 58829979623499) (lf 136904835915945) (lf 3408255)) (node (lf 1053937981793255562) (lf 132506252353741) (lf 8121131123) (lf 1335360)) (node (lf 7852236853) (lf 66526426882121) (lf 3211535) (lf 16241279040))) (node (node (lf 82209907429036952849055752) (lf 1728707) (lf 15101296856) (lf 3309923)) (node (lf 1482915) (lf 6241787981) (lf 15906726059) (lf 15369109520)) (node (lf 1433647) (lf 102157552558725185994768402) (lf 66527500640313) (lf 15436374118)) (node (lf 101167352135846) (lf 119311441666201) (lf 3162407) (lf 16107724912))) (node (node (lf 12282175623) (lf 56630687948871) (lf 958565) (lf 3285391)) (node (lf 100617059360903) (lf 44535523139655) (lf 132507057627309) (lf 119856968712216)) (node (lf 62126769446959) (lf 7852499029) (lf 7852630109) (lf 123156980039726)) (node (lf 136901614297269) (lf 1558297154224275530) (lf 3440955) (lf 14362124374))))) (node (node (node (node (node (lf 1597575) (lf 133055269191766) (lf 1597575) (lf 1597575)) (lf 1116994424628740248) (lf 1810651) (lf 3375425)) (node (lf 1761463) (lf 127007486189767) (lf 1892455) (lf 3482023)) (node (lf 8486285992611741450374) (lf 13960339658) (lf 62129722695729) (lf 128653061865496)) (node (lf 62126769446929) (lf 14295916693) (lf 1711438234930348092) (lf 131953073193006))) (node (node (node (lf 40133852274697) (lf 136354475212896) (lf 40133852274697) (lf 40133852274697)) (lf 4362575917) (lf 6241755165) (lf 3440975)) (node (lf 10478164998020239958036) (lf 14564270279) (lf 66528037642343) (lf 3187075)) (node (lf 1400875) (lf 62127843385361) (lf 64329148555315) (lf 15369207836)) (node (lf 92487031301390908245950482) (lf 14564384979) (lf 3162371) (lf 136351656640566))) (node (node (node (lf 3154255879) (lf 133056611369066) (lf 3154255879) (lf 3154255879)) (lf 96718788228421268288241712) (lf 6376054863) (lf 3490139)) (node (lf 352291) (lf 120410416455883) (lf 9150634525732254580904) (lf 83572547584016)) (node (lf 3288702989) (lf 132505178546321) (lf 8121131061) (lf 13825761358)) (node (lf 9002857885867424759956) (lf 66526963769417) (lf 3391773) (lf 14362894422))) (node (node (lf 114361021636748) (lf 1745091) (lf 106993846205060452603936802) (lf 3457383)) (node (lf 1876141) (lf 7315496973) (lf 1941613) (lf 136349106503696)) (node (lf 96768768688294) (lf 133605361377491) (lf 136905641107641) (lf 16241279011)) (node (lf 35737953558553) (lf 136904298930377) (lf 3162419) (lf 117661569302606)))) (node (node (node (node (lf 1105927) (lf 15369715802) (lf 1105927) (lf 1105927)) (lf 172627486801970) (lf 1810525) (lf 3506497)) (node (lf 48932092846089) (lf 127007486173319) (lf 1612345848116297766) (lf 3424627)) (node (lf 3825606697) (lf 53331750412365) (lf 13577380161132188991536) (lf 10469269532)) (node (lf 132503030849705) (lf 16443482325) (lf 778303) (lf 12214362166))) (node (node (node (lf 614411) (lf 15705350250) (lf 614411) (lf 614411)) (lf 12684984476) (lf 121510733455517) (lf 3342675)) (node (lf 35736342732825) (lf 15638077641) (lf 66528037642313) (lf 3416479)) (node (lf 7181033515) (lf 114912858316945) (lf 1666395641519685682) (lf 133051376877596)) (node (lf 1482805) (lf 1777753) (lf 3350935) (lf 14630469696))) (node (node (node (lf 5301985287) (lf 136355683172466) (lf 5301985287) (lf 5301985287)) (lf 1597507) (lf 53332287299617) (lf 3408225)) (node (lf 1400995) (lf 120410416439435) (lf 59930564976683) (lf 100065222246416)) (node (lf 90673421238059478307651596) (lf 1728595) (lf 134706483601589) (lf 14631067738)) (node (lf 11437260579666835947558) (lf 123709622509781) (lf 3293473) (lf 1876035))) (node (node (lf 29139004497941) (lf 1745101) (lf 8634112179769926238370) (lf 3342697)) (node (lf 30239724216359) (lf 13758980237) (lf 7315742765) (lf 95667712540696)) (node (lf 11745444006) (lf 1089990970954113218) (lf 136905573990584) (lf 100067235512366)) (node (lf 35737953542169) (lf 9150562459341049888920) (lf 3424567) (lf 126457662455886)))) (node (node (node (node (lf 1122439) (lf 133055537627226) (lf 1122439) (lf 1122439)) (lf 4362575925) (lf 53332555816989) (lf 3195205)) (node (lf 12416393353) (lf 1646665) (lf 128108608413863) (lf 3342709)) (node (lf 12416524455) (lf 62128917192783) (lf 132506789224625) (lf 10469507100)) (node (lf 1080961229026328744) (lf 52232775721043) (lf 1056865) (lf 119858981978166))) (node (node (node (lf 13624500363) (lf 16242221170) (lf 13624500363) (lf 13624500363)) (lf 516151) (lf 1008927827197329564) (lf 3473751)) (node (lf 53330676293661) (lf 15638012041) (lf 136905372803303) (lf 3539325)) (node (lf 129204361715851) (lf 132506252353743) (lf 16309313715) (lf 12214255651)) (node (lf 4094107701) (lf 53332287348809) (lf 3547567) (lf 15435874368))) (node (node (lf 3288604689) (lf 811075) (lf 106390194929471083827036192) (lf 3539297)) (node (lf 10773348927599370633250) (lf 1679437) (lf 1630361895557480490) (lf 117657408552976)) (node (lf 15906218155) (lf 63228026216531) (lf 2039929) (lf 1335397)) (node (lf 12416639155) (lf 136904298930391) (lf 3260709) (lf 15436636262))) (node (node (lf 1253511) (lf 1630279) (lf 827491) (lf 3539307)) (node (lf 88859811120682653817520134) (lf 15906611405) (lf 110016382146554406048989228) (lf 13087473688)) (node (lf 35737416622121) (lf 7852433491) (lf 1990875) (lf 113261375242286)) (node (lf 66524816023593) (lf 1558297154291458130) (lf 3211577) (lf 136353267253326)))) (node (node (node (node (lf 1630343) (lf 126458870415456) (lf 1630343) (lf 1630343)) (lf 499765) (lf 6510321749) (lf 3162443)) (node (lf 1794205) (lf 5973352521) (lf 1044962122311188646) (lf 3424633)) (node (lf 11879653513) (lf 53331750395921) (lf 132506722107568) (lf 117658213859356)) (node (lf 7717953587) (lf 12617996333166656897094) (lf 8658034753) (lf 126456051843126))) (node (node (node (lf 112709673787531) (lf 131956831289446) (lf 112709673787531) (lf 112709673787531)) (lf 35738222010401) (lf 6510338135) (lf 3359067)) (node (lf 53330676293649) (lf 58829979639883) (lf 136905372803273) (lf 3441023)) (node (lf 1417261) (lf 123709085556881) (lf 66528306159701) (lf 1597475)) (node (lf 12416622771) (lf 48934106505241) (lf 3490065) (lf 16643981376))) (node (node (lf 114910844559501) (lf 1859779) (lf 15101296848) (lf 3342691)) (node (lf 1417385) (lf 7315529805) (lf 15772442827) (lf 126453501706256)) (node (lf 26941189349415) (lf 102158438002440724053245970) (lf 13872528070710125199448) (lf 15704342563)) (node (lf 1515577) (lf 136903762043033) (lf 3457325) (lf 16241279043))) (node (node (lf 14429659271) (lf 47834057990151) (lf 1876195) (lf 3375473)) (node (lf 127005875364007) (lf 12322848423588720623686) (lf 1067481769849749676) (lf 123155503644696)) (node (lf 62125695688721) (lf 7852433429) (lf 7852499005) (lf 11677769774)) (node (lf 136901614297257) (lf 121510733439179) (lf 3473723) (lf 15369683030))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dc2428c3670759 0x1b42429c17f030e 0x214e42986cd02fa 0xc1a42ac2ad04e9) (w 0x198242bc30b054a 0x129c41348598d76 0xf2c382485b903e 0x217e35d860690bb)) (q (w 0x207a308c5b70c21 0x1a7a42ec84310ba 0x218e30588618d42 0x1a0e34f86a10d05) (w 0x61c126469f8a26 0x219e236849a90cb 0x157a1eec3dd04e9 0x1ae42c84869894e))) (q (q (w 0x1aec34d486b8b72 0x21be35d864c90db 0x1934438c6bb0d71 0x21d622b88738b22) (w 0x21a424688590d35 0x1aec2fc4877894e 0x186432585d890f3 0x21f6130887b81ae)) (q (w 0x124c43fc5b30ccd 0x21c6438869a9103 0x221643488838b22 0x17aa2f0c85f0bc1) (w 0x9dc185486d90da 0x222608d84c8910f 0x222e18482e910a9 0x19fa446c2e90611)))) (q (q (q (w 0x224635c888f8d76 0xcbe197833504e9 0x16fa19ac2cb04e9 0x3d40b145bf8caa) (w 0x1a7e34f88689127 0x164244ac30d0611 0x16dc36248978d86 0x86c39648998b22)) (q (w 0x227613b83089137 0x8e43b8489f873e 0x10f421f87f89143 0x1fec221880a9147) (w 0x222c18548a39146 0x22962ae85129117 0x193433f824d08ae 0x34400648a78c0e))) (q (q (w 0x174435385e69153 0x91a2f3c0d7034e 0x58c2f088ab843a 0x1612456c23902fa) (w 0x22be2c98547043e 0x22c628f82f30a35 0x22ce0bc84b10a1d 0x198245ac0190051)) (q (w 0x62c0b5488f911e 0x6aa45cc135116f 0x21e430341bf837e 0x22f607f849c9177) (w 0x193a45fc3e908c1 0x1182460c6ad0d5e 0x1d2c00648c3866e 0x8c412548c58f8e))))) (q (q (q (q (w 0x232632a8652918f 0x233622a88cb8c1e 0x1182314c6870c51 0x195431548cf8686) (w 0x23462d885ee8c57 0x234e35686af0c11 0x193446ac6bb0c7d 0x16d62da860091af)) (q (w 0x191a2fdc6af0bf5 0x1d3c00645b58b6a 0x235435546018f96 0x1ea439e800c8e9f) (w 0x1d4c3e6800c91b3 0x236e19882748ea7 0x236a46ec28b0605 0x1afc2c848db8856))) (q (q (w 0x226644c85f48d7f 0x1fe21e9c3d307b9 0x1fea1eec445088e 0x9d246fc441088e) (w 0x1ed43d588e18656 0x1e54221879691c7 0x1ffc221880e91cb 0x1d663ac800c91cf)) (q (w 0x28400648e984ea 0x1f1c3a587f911d7 0x17aa476c445088e 0x218c2b148ef8d76) (w 0x23ce477860691e3 0x1a8431a48f583a6 0x18c635d86308c6b 0x1ce63c887390019)))) (q (q (q (w 0x179247bc6870d81 0x18d431345e58b6e 0x202247cc3a30c4f 0x23ee3d6879503d2) (w 0x1e643ca83b90f4d 0x23fe318864c91fb 0x3aa480c6af0d59 0x2843d749038236)) (q (w 0xd3c1fb890591b2 0x1ec40f48826920f 0x1d2c07549098f32 0x1854130474b8ffe) (w 0x35c2d785da9217 0x9840dc887a8b5f 0x12142a689028373 0x176e066856f0ae6))) (q (q (w 0x17b243dc8cb0495 0x75410789038bf6 0x243e07f816c921b 0x1902311c6bb0c45) (w 0x244631986418d5e 0x164c3df491387ee 0xa2c18449158b32 0x24661428308922f)) (q (w 0x246e40284b71001 0x24762cb8593104d 0x247e2cd85a1104d 0xa52490c1df0add) (w 0xbac13a492384b2 0x249622f830304b6 0x249e165832b060d 0xdc494c0ff02dd)))))) (q (q (q (q (q (w 0xa561848307052a 0x1ae2495c3571021 0x24b62c8824b10be 0x86c394492f8452) (w 0x24ce10d872e9263 0x24d63d783570f79 0x128a49bc2290e25 0x24d249cc25904be)) (q (w 0x124249dc5790aea 0x1dd4006493d894e 0x1d1c006493f8e6a 0x119441047478f86) (w 0x41e06681069283 0x147428d82af098d 0x1b0e32a86c29287 0x247c411859d1099))) (q (q (w 0x1204242856c923f 0xab4159851e928b 0x25262d98684928f 0x252e3bc83b90f15) (w 0x2536391841d1015 0x253e24182f30a01 0x1a6c4a8c6bb0ce1 0x1434341856492a7)) (q (w 0x255e147830892ab 0x17e62dc85f90421 0x88c4acc12f0421 0x824070820692b7) (w 0x8260bd824c840f 0x1a3a4aec17102d9 0x1aec345468f8d42 0xa3614683088d17)))) (q (q (q (w 0x922338c85f0ce1 0x19fa35dc58711a6 0x1abc2f6485f8d16 0x21e434d495f8d1a) (w 0x258e042800c92c3 0x25524b2c48309fd 0x25562c584e9094e 0x221a4b3c9010d39)) (q (w 0x22ec10749698572 0x1fac222880a92d7 0x25be35385a692db 0x25c606b80010ba2) (w 0x7424b9c6af0d19 0x158a4afc58f12be 0xe5c4bac1d110da 0x163c2c5895f0a5e))) (q (q (w 0x1a34357866292bf 0x16a42d380008d1b 0x16a615289228b4f 0x16244bbc9010d01) (w 0x25ee00f830892f3 0x25f60e9886d0ac9 0x16a618585a9060d 0x54409d497f859e)) (q (w 0x79c0f4870c9303 0x22ee45d82109307 0x163c2c5821d0492 0x261e097878a930b) (w 0x25b421e84410fd1 0x2626199827492db 0x161a2dbc5b70c05 0x11fc23846038a7a))))) (q (q (q (q (w 0x21e4355447181a6 0x2636168830a9317 0x257a4c7c2cd0615 0x10fc3f3495f8a7a) (w 0x228c16689918fd6 0x129c2b2499391be 0x1a142d9860c932b 0x265e48181ce8d0b)) (q (w 0x26663d481e90fc9 0x26424cdc1a30a61 0x23cc0e848df91be 0x1a1c33a49918492) (w 0x267608a816a8ceb 0x13524cfc1a3041d 0x1abc33949a1825e 0x1d4c22087468ce7))) (q (q (w 0x26962db820c9347 0x20424d3c4e70a31 0x18b24d4c81f087a 0x26ae30a862d8d4e) (w 0x187a4d6c26106ba 0x1f94006461f8d4e 0x236e21488da935f 0x116a4d8c45d08c2)) (q (w 0x162c43249b3866e 0x5ec37148658b1e 0x5740be89b58f0e 0x26d642989b4936f) (w 0x74a4dcc58b1329 0x13a42c449bb81da 0x26fe05088d8937b 0x27063d684431209)))) (q (q (q (w 0x27024e1c4a50ad5 0x7b43df49c1803a 0x271e1438308938b 0x14424e4c01d11d5) (w 0x1a8433249cb89d2 0x2736145830a8ccb 0x238a4e7c0871381 0x238e3d587a90662)) (q (w 0x1c5a4e8c42b04e9 0xf3c22e49d38446 0x275e019816a93ab 0x42c08480331339) (w 0x1ea44b183ad0516 0x27041e789cf0e7a 0x42e00e82fb11c6 0x1eba4e7c38904e9))) (q (q (w 0x1ec421e89c99392 0x1cf43d4810b13b3 0x11144e4410b860e 0x1cf43d4810b0f56) (w 0xc1a205c40b0217 0x1ebc22287ab11c6 0xeac185440b8816 0xd843d784450f56)) (q (w 0x276408589c10816 0x1efa085c73d0f52 0x102e29d853d0ad6 0x42e085803511b1) (w 0x58c24784cd0a1d 0x42e00e810a899b 0x131a4e0c04b0f55 0x272628c851d0242))))))) (q (q (q (q (q (q (w 0x27661e783d504e9 0x1eaa4edc3e704e9 0xe0c13a49dd8616 0x15cc0e1855293bf) (w 0x10a44e849e18ad6 0x1ea4050896293c7 0xffc18249e58e7a 0x7421ffc285075a)) (q (w 0x1ea44b149039206 0x217c28849e78e7a 0x162c20584e90a56 0x27ae01a830693d3) (w 0x160c252853b0ad5 0x162c33f86ab0a1e 0x77c252857293db 0x19840e9849113df))) (q (q (w 0x163c4f685b90bd6 0x178c33384cc8cc3 0x16e42d885b30cfe 0x74c2f585ef0be2) (w 0x163c2c581ed094e 0x11843d844cd81ea 0x16c64f287af087a 0xea44ec82cb0609)) (q (w 0x1ec43d587b50b62 0x1cf43d48963087a 0x16c64f287af088a 0x15ac2b781230989) (w 0x1edc26687bf0b67 0x11cc3b888530946 0xdc168816f0f72 0x42c39e87b50f52)))) (q (q (q (w 0xcdc3dd83390662 0xeb41b183850616 0x1e3439e87a912c6 0xf3c03d86f3010e) (w 0x11143d585b111c6 0x27943d7843d0f62 0x144c44784908bc7 0xfcc4f445eb8b16)) (q (w 0x1ef423284e90cc2 0x17ac252856b0a96 0x47409085728bdf 0x5b40b781330332) (w 0x214c07a85ee8be3 0x1eec08585f10ee2 0x13360bf84cc8bdf 0x1dc42f8c03302dd))) (q (q (w 0x42c2f787bf099a 0x1b44471830d0de6 0x1eac19b87bb0672 0x133621e87b1088a) (w 0x11722f7c13702dd 0x1efc2b58661871e 0x3d42f584a5094e 0x1ee42f7877110a6)) (q (w 0x9dc14587b7099a 0xcdc1e787bb0bc6 0x16c418688e30672 0x21c4b1807b0f1a) (w 0x111421e87ab0f62 0x1cf43d489e50f5e 0x19d426a410b8216 0x16c61538308899b))))) (q (q (q (q (w 0x10343d745e388c2 0x17ae08587ad0886 0x1ebc4df801f13b9 0x1eb422384430bd6) (w 0xcc4470410b8216 0x1cf612c830a8bd7 0xc0a447c3390609 0x110c46248e1866e)) (q (w 0x1bb400648e38c02 0x96c39e46ed8dee 0x1fb4222880e8e7b 0x16e4355858893bb) (w 0x44b786148b73 0x9c011896f84c2 0x244049807100da 0x6844b84027815a))) (q (q (w 0x111440c4071833a 0xe0c22e49e58fee 0x36606c800c93d3 0x27b630084450e8d) (w 0x27824f8c34304e9 0x23a24f9c56b090a 0x11143c949f58142 0x111437e49f78f2e)) (q (w 0xbc422e49f98df2 0x9bc1f789fb88c2 0x110c3f349fd84d2 0x7724ffc3dd0fd2) (w 0x111c3f64a0183be 0x111c4624a038ffe 0x25844dc4a058e8e 0x117c156845c92c3)))) (q (q (q (w 0x1f1c22387c29373 0x1fc42238802940f 0x1b5c22386d49413 0x1ddc22387789417) (w 0x201422387f2941b 0x28461578460941f 0x284e40084431021 0x28563bc84430ef5)) (q (w 0x285e37d84430df9 0x162c274841d0b11 0x201422188149433 0x11be23f846e9437) (w 0x28763bb84410ef9 0x114a50fc2a70521 0x9bc21c487b90f6 0x48c2b74437886e))) (q (q (w 0x23cc12644398ad6 0xcfc22f48f383a2 0x164443885629443 0x114a511c53d10e3) (w 0x190435e4a2590e6 0x28a62c883f5144f 0x28ae21e8597082a 0x1664516c2290491)) (q (w 0x167c4788248945f 0x13fe17b84fe91e3 0x16e61fa85b90c7d 0xa231fc4e909a1) (w 0x147a155c01b0556 0xd444b74a31896e 0xf8c13a435986b2 0x129428f43e987d2)))))) (q (q (q (q (q (w 0x9342b281711467 0xf844ed4a3583f2 0x27c619e89f093b7 0x147c28c815b09fd) (w 0x146c27e8274946f 0x10541fc4a39928e 0x26764ce816e9477 0x114a51ec2b9060d)) (q (w 0x188251fc3f711ae 0x416185ad0c0a 0x12a4191850c9483 0x226644c81d08953) (w 0x1c4a521c3170a19 0x115a522c0b1013a 0x103c5124a478626 0x292e08a81069493))) (q (q (w 0x1b0e2c886c30c71 0x2892526c6bd0b21 0x1abc5264a4f8846 0x294e2c18a518d5a) (w 0x1af252ac4151449 0x982356c6ad0d5e 0x8424e461b8c36 0x164447b86668d7b)) (q (w 0x199e3c384a7091a 0x162247bc30d08b5 0x2f41248a5791a6 0xc3422a4a59843a) (w 0x297619b830694b7 0x114228ac5150ad5 0x18e235cc6b910de 0x1ab42c446398caa)))) (q (q (q (w 0xe2c33046ad8b22 0x21be2db86c48cc3 0x23aa109c5910426 0x1432475c7350eea) (w 0x129c341c8690d06 0x17d252fc7830f0e 0x7b444c45f58c26 0x298e111871294c3)) (q (w 0x1432532c3370611 0x7c1d64a67861a 0x29ae111820e94d3 0xc2a536c3070eed) (w 0x1ad42c44a6f803e 0x117a329c6530caa 0xebc22e4a71861a 0x29a414983ac94e7))) (q (q (w 0x29d60ff85728527 0x116a53bc3d70b65 0x740834a7987ae 0x22442c84a7b83ba) (w 0x196435386149123 0xe044f4461584c2 0x127408b857293d3 0x1ec3774a7d897a)) (q (w 0x1272540c0bd14ff 0x25dc2c14a8381f6 0x841484a858a1a 0x1294543c49b093a) (w 0x2a2e14784a29513 0x222624d88890945 0xc1a546c4b70ad5 0x8dc3b74a8f85a2))))) (q (q (q (q (w 0x1cd44b14a91810e 0xb2418347358eea 0x2a4e13a85eb12c7 0x131254ac40f08b9) (w 0x2a662b98a978236 0x98254dc53b0b0d 0x1b042c846198c32 0xb2419683068d83)) (q (w 0x2a7e1eb8292953b 0x164254eca9d04e9 0x26ac13046b98d72 0x2a861f2856e9357) (w 0x1642323c6550c8d 0x22143c3486f90de 0x199e33387829547 0x1142551caa30f05))) (q (q (w 0xcdc4e44895912a 0x1ce0398392954b 0x287450683cf0525 0x21bc10743938eea) (w 0x21ce439845490df 0x28762c88a2707ed 0x289e22f838908c1 0xbfa553c30d0d71)) (q (w 0x12942af4aa984fa 0x2ab614583ac9557 0x1dc2557c4b70a31 0x7e44784ab18462) (w 0x2ad64fd82749567 0x11c255bc3a713f5 0x46445a447184be 0x11be069846e916b)))) (q (q (q (w 0x4120d6c0d10359 0x9741b44105819a 0x154e242855286d3 0xa42239c0d308e5) (w 0x9741b6429184b2 0x4e6067813886db 0xb4a09dc0cf0275 0x9741b542d384b6)) (q (w 0xdbe12e836e86d7 0x6aa084c0cd0211 0x12142aa41ab81a2 0x4f6067813c8aab) (w 0x131216ac25b05a9 0x120426444c58902 0x140624185008993 0x6fa263c481098d))) (q (q (w 0x33c4c040d181a2 0x260612c8a1e837f 0x12ca434c59b10d1 0x94c16244b388f2) (w 0xb0e12982c2858b 0x152225ac4790969 0x3240d3454988fa 0x13de23d84f6834f)) (q (w 0xd7a1aec25506b9 0x31407b435f84aa 0xa0e128828281ef 0x119a234c0cb08d1) (w 0x32c23544678196 0x287e21e8a3a88d7 0x22aa459c59b1165 0x166c43b48ab8462)))))))) (q (q (q (q (q (q (q (w 0x1db63b689ae90ef 0x11722f3c0c90bcd 0x94c52049af8862 0x22b62d188ac9477) (w 0x243214ac00b0529 0x169443d490d846e 0x290621e8a5490f7 0x28fa1acc25506b1)) (q (w 0x42c4834a3f887a 0x29561188a58920f 0x2453c59f114d 0x16ac00045ad8b5a) (w 0x16ae2e880d68003 0x35a2e8c5d301ad 0x175c06b45d38baa 0x35e2ec80d68bab))) (q (q (w 0x9820a7c5df029d 0x1b142c842618c2e 0x171e35785c68b23 0x53a2e0c6a10b81) (w 0x19542e1414f8d0e 0x172632a85c88b87 0x172a2e2c6130b89 0x1a9c32c45cb8c26)) (q (w 0x176635385dc8baf 0x1742000c6a90001 0x1aa413045d18d52 0x174e34c85d284c3) (w 0x17522eec67d0cb5 0x192c2e745d58cfa 0x177e32586188b9f 0x17a22ddc6050b75)))) (q (q (q (w 0x18142d645e98c0a 0x336066800c8b5b 0x3206ec0dd0019 0x30c00640d381a6) (w 0x33e067800c8187 0x3206dc0db0019 0x1d5c00646058e82 0x185e3ae800c8c27)) (q (w 0x3230cc7690019 0x1c44006464b8eca 0x19663b0800c8cab 0x3aa006c6cb0019) (w 0x240754005800a 0x3ae3a180ea8013 0x119a234c25708d1 0x95c235446784ae))) (q (q (w 0x11a623b846888d7 0x11aa233c47708cd 0x1f4c3ac446b88ee 0x19f612f846e8cb7) (w 0x34a239c47f08e5 0x1cfc06140d384be 0x93e12786048187 0x3aa302c7d10c25)) (q (w 0x1f5c30b40eb8fa6 0x185e3f086188c27 0x195230cc7dd0c95 0x1f6c32c464b8e36) (w 0x36369800c8cab 0x256a32cc5991155 0xc14a46878472 0x1a662cb8a40852b))))) (q (q (q (q (w 0x1ddc350c2bf1551 0x1aa6274850c8d4f 0x1abe2ba8785094e 0x1e1435784e912f1) (w 0x190431246c58aea 0x1ddc15f86a107f2 0xc343628787066e 0x88c23085750f0a)) (q (w 0x103c1c484310e26 0x9f447c86a08d8b 0x1c4653886ae8d97 0x1d0618683370d4d) (w 0x56c06f84c70a3d 0x1d5e4e4874392ca 0x252438887870e82 0x1b1455886c10c52))) (q (q (w 0x1dd43c082750f16 0x28542ba87850ef6 0x1c4a362c7830ef2 0x1d0422d843114d6) (w 0x1b0452686290bf6 0x1b141f085b31562 0x9d43c18779142a 0x1e143bd87750f02)) (q (w 0x2a92362c19b0aea 0x28642c4878709ce 0x17ec43c8a4d0d56 0x10c43898223041e) (w 0x1e1422e8781081e 0x342388c19b0aea 0x1c442b7874183ae 0x1b141e782931522)))) (q (q (q (w 0x14e43bd878104ea 0x1b162ba877508de 0x1b14388c5990ee1 0x1dd43c082750cc2) (w 0x1dd43c0827513d2 0x6408346618aee 0x2400288a88033 0xcf43578786820f)) (q (w 0x1c4c219845f061a 0x29344a485fb14d6 0x1b1650a86af8d82 0x24fa3acc2cb060d) (w 0x1dd45348293124e 0xcac1d489248ebb 0x1e0435784450eee 0x1b143ae819b04de))) (q (q (w 0x1dd423785390336 0x2ac42ba877b0cc2 0x103c22f46af8f06 0x9bc55b83688d8b) (w 0xfda357c6af0cc2 0xeac184475d881e 0x1abe357878a8ec3 0x117c186832b0d4d)) (q (w 0x29ac38984330d4f 0x1b0452686290bf6 0x27ec1eb8779142a 0x11bc3c185390336) (w 0x1e143bd86610eea 0x1d963578ab10aea 0x28a23b4c6411499 0x27ec33048ab857e)))))) (q (q (q (q (q (w 0x23e41eb836891f3 0x198413786af0eca 0xa7c43e46af8e22 0x2a8c22287768ecb) (w 0x21a2492c33d0656 0x88c50c892792ce 0x28dc38987871546 0x24943c187810866)) (q (w 0x12b443e495b8f0a 0x256c22f44ab8956 0x3842638ab1124a 0x1e2c47c83af0aaa) (w 0x15d43bd866104de 0x292a256c6af0a76 0x161a4adc1dd0106 0x103c219896794c6))) (q (q (w 0x1b0435586290d4e 0x1de450a8ab110d6 0x1e0c25688f907ae 0x15d43c2877b0cc2) (w 0x181a256c6af0a76 0x2244288466190d6 0x12b638884ac8d4f 0x117a357c2cb127d)) (q (w 0x15dc25648f985d2 0xcf42ca8786895b 0x2866163830692f3 0x28a644b864707f1) (w 0x2ab43bb4a41857e 0x29662228a151497 0x146428f815b12c9 0x18fc33a86c094c7)))) (q (q (q (w 0x2852552c7850f0e 0x1442554c36506c6 0x2ade186833910a6 0x1bba113c2270b5d) (w 0xd6403c83a10782 0x1b3413f8279008a 0x1dbc186834905fe 0x1de4526823708c2)) (q (w 0x2ae63c587330efe 0xbfc55dc30d08c1 0x2a3455c83ad04ee 0x162427484ed0f0e) (w 0x235431486350d56 0xfe432286430c82 0xe0c1c787130446 0xafc20783890862))) (q (q (w 0x16243a783f89573 0x222255ec223083a 0x18ac23182ff04ee 0x2afe3c08897154a) (w 0x29c44d789db1562 0x1e1c2748abd0e26 0x1dec3bb8ab9057e 0x1dd43c082750aee)) (q (w 0x26be2ba8785095a 0x34a560c54b1519 0x106c1ac4ac38106 0x9e402283f907fa) (w 0xd2417f86cd04fe 0x1ccc3bf845f061a 0x293444b86410c56 0x11741e787791562))))) (q (q (q (q (w 0x1ddc15f8ab9135e 0x9d425685750f0a 0x15dc3bd87750f02 0x24045588a4c935f) (w 0x88c3c384e90b12 0x1c4c20788c30f0a 0x21f255cc45d0862 0xe403784b1095e)) (q (w 0x252405480a70a1a 0x162435b86b30b96 0xe6111841d015a 0x2b0c444828f127d) (w 0x1dbc2568781013a 0xaf401c45cb846e 0x1b342e58713157a 0x1dfc22f830d0672))) (q (q (w 0x15dc3bd87330ee6 0x1e143c384e90f16 0x2adc22f40398aea 0x13a401c886b0cfe) (w 0xe62ba87850f0e 0xe42e5c33708bd 0xe241f189db0dde 0xdc42ba89af1572)) (q (w 0xe63ba878104ea 0x285422283cf1495 0x15dc3bd80391552 0x1dd43c08275095a) (w 0x2246448850c8073 0x92a4d7c2eb060d 0x118c5444a4b94ae 0x2aa615f83f89513)))) (q (q (q (w 0x10cc5104ab78f0a 0x2b0e4bb85849573 0x29b2562c6610499 0x218c2b24ac7857e) (w 0x14640b884a5049a 0x1449f48638a3a 0x3b42504ac98012 0x2b3613c83589597)) (q (w 0x11413c835907f9 0x190431582ff0026 0x1ddc5268897057e 0xc3419f832b0d9a) (w 0x1e1416b87330efe 0x2b3e095887c8027 0x1dbc043807913f9 0x2b4e01c8ad1846e))) (q (q (w 0x1e1c356c4e90d59 0x2b1c3c24ad58f0a 0xe417882eb0aea 0x28a62078ad31452) (w 0xcac3bb82bf157d 0xe4256830d067a 0x117c56985750f0a 0x4c3bc4a299452)) (q (w 0x28a455889fb07ae 0x28da009c5750072 0x2b1c55e4abf896e 0x1c4c55f878709d2) (w 0x1e0422f82eb0866 0x5c45254ac78f0a 0x12dc28c851f09ce 0x2b4e27487869497))))))) (q (q (q (q (q (q (w 0x15d45148013158d 0xe82009c039095a 0x1a9a514c8970c72 0x15dc3bd46a789d2) (w 0x1c4a009c013158f 0xcac48b4ad7813e 0x1dec50a84450eee 0x12b401c80130aee)) (q (w 0xe61f08ac08027 0x16542c987870f16 0x4c3ba878104ea 0x2afc3c54ad9895a) (w 0x1e042ca87870b26 0x2b644bc84ad0aea 0x2b644bc845f0026 0x1d3c1fb40138026))) (q (q (w 0x25e65288586895b 0x92252cca590ef5 0x139c28e4ad98cc2 0x161a56dc1710b12) (w 0xd5c256c223095a 0x2b7e3c5853d15bb 0x161c3558a9110d5 0x2b7c3bc8a918446)) (q (w 0x1e243c5853d081e 0x88c2c34adf8026 0x1dbc0f6856095c3 0x1ec04384a70dde) (w 0x2b7c50a8a590f06 0x1e1c57086b110c2 0x1c4c1c18389081e 0x14f4214877b0862)))) (q (q (q (w 0x9d400987890f16 0x131a358c7750f02 0x272453184ff01be 0x13fc26d830689ff) (w 0x1de226dc3371392 0x10c4389840f15ba 0x1e2c29e84290ef6 0x1e0413a80130f12)) (q (w 0x14f454844ff8eea 0x10c4389840f09fe 0x9d400987890f16 0xe4a27fc7750f02) (w 0x1ac427f8a5909b6 0x9d421483830712 0xc2226dc7750f02 0x1ac600184ff9246))) (q (q (w 0x161c535852907ed 0x1aac2fd86411523 0x2b76111886b149a 0x1c4c00987891562) (w 0x2b8e294858695bf 0x1dec218840f15bd 0x1dd43c082750852 0xe4c46185b295bf)) (q (w 0xe3c26d8adf14b2 0x9d41c484290706 0x11741c9c7750f02 0x14f42748a5e89b7) (w 0x1dc40fc8a2294b3 0x28a61ab8a2894bf 0x14aa56fc779075e 0x2a242af4ae58a76))))) (q (q (q (q (w 0x177c33d4a898a56 0x19ac259467b89ee 0x29643c34ae78ba2 0x21a44a9863e94b3) (w 0xe8a4a9c53d08ca 0x24fa574c635113a 0x1fc49f4aeb94d2 0x12b620e84ac80ff)) (q (w 0x21f2576c3570741 0x1dc2577c4f309e2 0x14f4558887103f2 0x2ac63c580130f12) (w 0x2964444828f11d5 0x1bbc1d78ab091d7 0x1e0413a84db07c6 0x24042c24a598eea))) (q (q (w 0x7e410e88f09563 0x1e1423988ea95e3 0x28545068579066e 0x117c1d783cf061a) (w 0x9d4009878908ba 0x1e2c1c987750f02 0xf8426d439394b2 0x1dd43c082750726)) (q (w 0x23ae25b8a8689b7 0x161c0ef853b0add 0x24b252cca2f141b 0x10745484af3843a) (w 0x93434285129523 0x2bde1f0845c95eb 0x2aa57cc9fb09b5 0xd5c2564afb80ea)))) (q (q (q (w 0x2bf63c4853d0ef2 0x2872568cad109b5 0xd5c5444aff881e 0xebc49287750ef2) (w 0x136c35f88610d1e 0x1c4a492c0130f12 0x249422f843315fa 0x4c3c4853d09b6)) (q (w 0xf6452f86ee924b 0x4c3c4878b124a 0x2be43bd8ad1075e 0x9dc1a783ac924b) (w 0x1e045644a5f87ea 0x2b2651487789513 0xe7c1fa82fd08a1 0x225c31a86411192))) (q (q (w 0x114217ec6bf149a 0xc5c35c4ad19192 0x12ce08984b28d73 0x29fa17ec35705f9) (w 0x2bf64a58a7f8796 0x252c5144b018f16 0x2f41244b038ef2 0x144c0878560960b)) (q (w 0x129c2334b078962 0x6cc0db852d0ac2 0x177c32e8b0701ae 0x160c2c384f309e2) (w 0x24044a483c70786 0x1b0435c868f10c2 0xc5c29e86bf149a 0x2c262748582960f)))))) (q (q (q (q (q (w 0x240420a853d160e 0x1dcc399878b149a 0xdb41d64b078efe 0x13da585c28906db) (w 0x12944d344f78cf2 0x218429e855f0b06 0xc3452689010d7e 0x2c0444b88c908a2)) (q (w 0x19e658387870f16 0x4124d3c34f07ed 0x2c1e00e8b018102 0x126a33cc4150cf1) (w 0x29043c242898512 0x2a065408770961b 0x2c3433c85750f11 0x2c3613f83a28cf3))) (q (q (w 0x19e2587c1711259 0x12cc2b14679882a 0x1ac1ae44b38abe 0xb121aec52d0a56) (w 0x2b5a162c2ff005e 0x19e4588c77b0846 0x2c5610e87709627 0x2c5e17182db09a1)) (q (w 0x1dc258cc2770745 0x24044388587047e 0x15dc3c44b1b949a 0x1e2c5128b1b0a7a) (w 0x19e633c877b1626 0x232e12488cb08a5 0x19e24d5c9ab06b9 0x2c2233cc78b15fa)))) (q (q (q (w 0xaa424e4afd8a7a 0x181c1264b138946 0x2c764f8845e9637 0x1df43c0877504de) (w 0x10b44b34b1f8cf2 0xacc5314967881e 0x2c7c1c9834308b6 0xe4e2bc86790efa)) (q (w 0x1e1c2748b150b09 0x1e2c3c4853d0726 0x15e43c28a4d1202 0x293448089670727) (w 0x1e2429e86790efa 0x2bfc4dc49678f16 0x259c3bd8357124a 0x19e43be82fb0f12))) (q (q (w 0x7dc32c4b1f8ef2 0x15dc58f4b21830a 0x2adc2ba8b1e9647 0x29343208b230ef6) (w 0x2adc20789b8956f 0x19e43be8b1f0026 0x2c7e2738520956f 0x1e0a591c27d073d)) (q (w 0x6141234b2590ce 0x151c2a28aef03ee 0x1432593c5890b0e 0xc461888b2989e2) (w 0x136a595c9d51639 0x2cb622d8343067a 0x2cbe13582a506d9 0x1182585c26b1615))))) (q (q (q (q (w 0x12e45314b31965e 0xd3c2974b3384d2 0xbec1c98924966b 0x24921c9c6790efa) (w 0xbec26d83930856 0x14aa1c9c6790efa 0x259c598492588ce 0x1df455b839307aa)) (q (w 0x2bfc3bd43938cf2 0xa941d6834f06ce 0x4c1ea845d08c2 0x19e43be8ab70726) (w 0xe4e1ab8a1c86cf 0x1dc233cc5af0d2d 0x15b24b3cad7016e 0x9242c381df0a76))) (q (q (w 0x195c32786111202 0x12dc525830d08aa 0xb1430f890a9497 0x2ade2bc877a8c3f) (w 0x2934480893714b1 0x1dc438985910c22 0x2c4451283af013e 0x115249bc3670ef6)) (q (w 0x194e21182230ca6 0x1dec4b389370ef9 0x8408249378efa 0x15ba4b3c49d0936) (w 0x28940ef8a59875e 0x12fc13a4aff8492 0xf6c1e882749663 0xa2625d8288966f)))) (q (q (q (w 0x12ee20f83b108a1 0x2ce624d82a7150d 0x2cee1f683e504e9 0x2a3459ec38f13c1) (w 0xbc442a4b3f896e 0x12fc4f048558712 0x13e428c4b4184d6 0x2d1610e82489687)) (q (w 0x27825a3c21d118d 0x24da5a4c26b055e 0x2d242304b4b88ba 0x2d2c21584db0f02) (w 0x2d2e1b389370ef6 0x2d3635f868f0a55 0x1e0c28684a50935 0x1e1c13b827d09d2))) (q (q (w 0x117c18689f10746 0xf843ba8781075e 0x225c31c886b0cfe 0xd9c1eb87790f0a) (w 0x276c2bc84730856 0x2d2c3bd87750f02 0xe4a49bc93706ce 0x1df43c48937082a)) (q (w 0x2d3e0fe856e9697 0x2baa1c9c3930f11 0x2741fb8aeb869e 0x225c56e86470e26) (w 0x24dc3c48779082a 0xe9256ec77d1696 0x1d745964b4b84fa 0xd5c56e88970c8e))))))))) (q (q (q (q (q (q (q (q (w 0x136a3aec9370f12 0xe92596c26b04de 0x2d4632e85df04f2 0x14ac5a88b4b08cd) (w 0x106447b850d0afa 0xd5c3b9877f081e 0x191c34783f70622 0x225c35f867f0c72)) (q (w 0x27843c384a510d6 0xd9c26587810eba 0x1e241ab8add165a 0xaa457c475d926e) (w 0xfc41b6878113c2 0xd9c3ae8779165a 0x287a3aec93715ba 0xafc44b8af98c8e))) (q (q (w 0x103c47b4b4b8f0a 0x22ac292858291ef 0x19fc355850d11ee 0xafc3c4886b154a) (w 0x1e1c2748add126e 0x129425b875d0f0a 0x2cb41b3878113c2 0xdb43bc48f795ba)) (q (w 0x27ca5a8c27704fa 0x19945a8848d094a 0x23dc3c184650d7e 0x1d743c2878907e2) (w 0x2b745968367126e 0x21ee10e887a8ebb 0xf7c37780bd0ee1 0x105434c82fd0ef2)))) (q (q (q (w 0x1df43ae83af06ce 0x2c8a17ec789126e 0xf5c56f48f786ae 0x1e243ae836705fa) (w 0x27c45a142fd926e 0x24de36188f68ebb 0x259a56ec54d169d 0x8745254a7d94fa)) (q (w 0x2c8e1568b3295bf 0x115a544c4fd1511 0x1bbc3b883bb017a 0x15d45a54b438402) (w 0xbf4563877d05fa 0x2d2e18b86a8958f 0x287a5a7c38106d1 0x9f45924b51857e))) (q (q (w 0xf9c5084b2584ee 0xd9c17e8ac70026 0x2d4e1ac83a49423 0xeb25aac2a508c1) (w 0xd9c00983e7134e 0xbf444b86470ef6 0x4c1f38b55158e 0x269e1b38ac705fa)) (q (w 0xd14366804916a5 0xa5c399877f08c2 0x2c9417f82c10026 0x13a43c289a70ef2) (w 0x18ac31c858309e2 0x1dec43588970d56 0xf9c508856b0a76 0xd9c17e8ac70026))))) (q (q (q (q (w 0x1182024c2fd0aee 0x2b1c00984f187ce 0x124186836705fa 0x12446787868093) (w 0x2b1c17e801307ce 0x4c1f38a9506ce 0x1261b38ac705fa 0xbf623585d70b55)) (q (w 0x227a1b3c2231521 0xc1a321c6430c6a 0x2c456b489f859a 0xf9450c8274934f) (w 0x2a4627c82749423 0x126a536c04914d9 0x291439a4a958516 0xf7c3778699148b))) (q (q (w 0x2b1e1d78ac9075e 0x269c37783ed1421 0x1243bb87810eea 0x1934228830d144a) (w 0x1e24563877b10d6 0x12321f6c77d075e 0x284613b878308ca 0xeb2563c30311ba)) (q (w 0x28ac1a78aad1422 0x28aa508cac70572 0x29b415c82d115d6 0x2b263c280490eee) (w 0x129402487771422 0x28463c486bf0cca 0x14643c384e91591 0x21ac355858309ce)))) (q (q (q (w 0x2846508856b0a76 0x1934564ca8108a9 0xfb4508830d10d6 0x2c1c2514a118efa) (w 0x12f61458a95097a 0x129425b86a90f0d 0x15cc5a18a7c95af 0x68c3b74ad795ae)) (q (w 0x14ec2b78b43160f 0x1dc2592c52b0a62 0xe4c3bc4b53817e 0x263c3bb43939422) (w 0x296c5634a118092 0x193433289a7058e 0x1afc3778275094a 0x12f41448a9510d6))) (q (q (w 0xd84508878508e6 0x1dd43bc8aad0516 0x1243bb87890f02 0xd861dd83a08513) (w 0x2b5225ec393156d 0x80453e4a11962a 0x6143b84a7d8ae6 0x186c0a285430b5e)) (q (w 0x13a418e850f0b06 0x129425b878715aa 0xec41dd86ef14fa 0x1ccc3b9877f076e) (w 0x193433f8ad70d56 0x1dc2399c78510d6 0x2b54274850f0482 0x29f425284b70f0e)))))) (q (q (q (q (q (w 0x1ccc51289a70dde 0x11cc3c2886b0cfe 0x1df43ba8289097a 0xe4c3bd83ed0f12) (w 0x160c5318ad28513 0x15ac4f0853b04de 0x24fa25ec7850f02 0x1cce1468ac7059e)) (q (w 0x1e1439984a50979 0x2b243bc47338f12 0x269c1868732934f 0x1afc32686ab0cca) (w 0x1ddc3bc857910d6 0x1232399c77b0092 0x1ddc25e84a5113a 0x21ac35584650092))) (q (q (w 0x1e243c286bf0cca 0x12f63bd87830af2 0x14ec5a18b070a59 0x1234252856b0ae6) (w 0xc342288b250732 0x1934332868f097a 0x1e14232886b0d7e 0xa243c187330af2)) (q (w 0x1e243be83930ef6 0x77c2b8428987da 0x258c1e943938a76 0xc343bc8a450dde) (w 0xebc2288a29144a 0x1243bb87810eea 0xf4e3c488971192 0xae41688aeb07e9)))) (q (q (q (w 0x191c024877714da 0xc3456443ed912e 0x2c0c44b88c907da 0x1e24144877d07a6) (w 0xa141b643d38ef6 0x15e41e9436d84d6 0xf2c03f86ee87a7 0x1bbc0018b0080ff)) (q (w 0x157a03fc3cb00fe 0x114432888610a7a 0x46c03f8917061a 0xa2c54a84a3094a) (w 0x1e24144878b0efa 0x1ddc3ba83d308e6 0x190c1fa407f8092 0x1ddc18383570572))) (q (q (w 0xfd21f6c77b0092 0x18c446a839f12d2 0xfb418684510c9a 0x1243bb877b06ae) (w 0x21ac3558afc87db 0x161a25ec7850f0e 0x157c34e8901162a 0x12f4531853d094a)) (q (w 0x1243bb8a6d058e 0x2a9c3c4877907da 0x1e2c3be807f1296 0xa0a03fc3d30512) (w 0x123c13080150c3a 0x129c191831d0a7e 0x1dfc3c386671546 0x19943c180490ee6))))) (q (q (q (q (w 0x28f426843ed8d7e 0xc2414289c909ce 0x1ddc22883ed0f02 0x21ac32684650092) (w 0x1e2c3c18a4d0ce6 0x1e243c58a7f072a 0xc3453f8450850b 0x1e2c435864d050a)) (q (w 0x252c58c8894850b 0x1243bb82850ef2 0x225c31c886b0c9a 0x98430e42858f0a) (w 0xf4c03f828487db 0x16ba03fc2890efa 0x15220c1c183030a 0x273a142c5df0d2a))) (q (q (w 0x15d4508428985d6 0x2c6418143d380fe 0x128225ec451061a 0x19e42a4453f894a) (w 0x190e17685188c3b 0x194619684b711ba 0xfe2333c2ed060d 0x191c18386798572)) (q (w 0x19342288897061a 0x1ddc2bb886b0ef6 0xb2418146958092 0x1dce19689888e67) (w 0x1a5603f86950ef9 0x2a3455685351529 0x75c29c4535896e 0x1dfe1b1854b0ade)))) (q (q (q (w 0x9d419984bf14c5 0xc1c16587348f0f 0x153408e8a888e6b 0x15cc28c851f14c6) (w 0xb5244ac4b7151a 0x9ac18386b10aee 0x1d643c349698f0e 0x11bc3c0877f127e)) (q (w 0x1e2c2ba85350eea 0x1243bb83af051a 0x12439a8776851b 0x15bc06885388e6b) (w 0x1e1c1b1854b01a3 0x11bc3c0828d0e6a 0xebc29a87750aea 0xa3602487770f16))) (q (q (w 0xd8c2a5877f01a1 0xa34196878701a3 0x1dd429a857508de 0x1e2c02487770f02) (w 0x19e43bd428d875e 0x191c4b48a19060e 0x1dd42ba8895112e 0x1e2c1d7828d0f02)) (q (w 0x21ca146c0490eee 0xc3419d86cd16a6 0x1fc3be8695051a 0xa361e980490eee) (w 0xc2a237c11d0a3d 0xae45364535806a 0x190422a830d07f2 0x21ac3268a81149a))))))) (q (q (q (q (q (q (w 0x1d0a33cc5770ef6 0x2724183869585da 0xa3c35783068d9b 0x27ac16a46af8612) (w 0x1243bb86af060e 0x298a357c5770aea 0x1a544e446438c86 0x1e0435786cc8d2b)) (q (w 0x15d42ab80490eee 0x1abe2ab894b154e 0x1cd618482a914c5 0x1d0e19982690aea) (w 0x1fc3be86790d5e 0xa34024877707a6 0xa3617589de80ff 0x26421e9c28f0615))) (q (q (w 0x105458846798346 0x2a9203fc77d00fe 0x2222357c3070572 0xb523acc49b0566) (w 0xbcc13a477f806a 0x1594285824c912b 0x2324430860708ae 0x252e44b86bf10d6)) (q (w 0xe7a4b4c9c704e9 0x220c2b2498986ae 0x269e29e8aa29107 0x117a4e7c53d11e1) (w 0x1ddc03f8b2d0bd6 0x27863ba87810092 0x1ddc59685eb0bc5 0x136c3ba87810092)))) (q (q (q (w 0x178e03f89e10866 0x24461fa89110749 0xc2413b86c31311 0x1e2c4e489a68d87) (w 0x2cb42f583d70516 0x1e04024877700fe 0x10ea4d3c3af0eea 0x139c52949af935e)) (q (w 0x1e2c29e8309134e 0x2cb42f583d707aa 0x1e04024877700fe 0x1c4c3bd841d0eea) (w 0x1b0c3bc47138bc6 0x2cb42f583af0e26 0x1e04024877700fe 0x842361c77b0eea))) (q (q (w 0x26bc22d47138b6a 0x1e0459685eb0d86 0x1fc02487770eea 0x100c18146c38bc6) (w 0x10ac26d82a7134f 0x1ddc03f8b2d0bd6 0x1b0c3ba87810092 0x1fc59685eb08be)) (q (w 0x1dd43c080490eee 0x2cb42f58918935f 0x1dd43c080490eee 0x278603f842b09b6) (w 0x15e43c284650d5d 0x1e0459685eb0f06 0x1fc02487770eea 0xa1c4d346af8d86))))) (q (q (q (q (w 0x116c21584db0d5e 0x1e0459685eb135e 0x1b0c02487770eea 0x227c3c346af80fe) (w 0x227a3c3c7810eea 0x1dd43c08b2d0bd6 0x14ac1cc855e9423 0x19943478861091a)) (q (w 0x1e0c25284650d7e 0x28443c28b33146e 0x1de43c3878b0a7a 0x10ac26d86af13c2) (w 0x17ac36189af08b6 0x1243bb807f165a 0x116a357c7750f02 0x2cb42f5843b0b62))) (q (q (w 0x1dd43c080490eee 0x1e2400982690bc6 0x1e242bb807f0d5e 0x66c0ee40138d5e) (w 0x1fe1c782748093 0x842009c7110025 0xbdc28c45e38b6e 0x12dc24d46af84ea)) (q (w 0x1c4619589da8d87 0x7723bac38b0aa5 0x129c34f4781835a 0xacc09084c88d3f) (w 0x151c2a28aee8f07 0x1e1e48485608f0b 0x21ea4d7c01d0199 0xdec0dc487b882a)))) (q (q (q (w 0x29c087814705c2 0x7e43d341478152 0xb8603d86f08373 0x33a1bdc04b0edd) (w 0x23345a3476f8066 0xf2c17048cd882a 0x278622487a711fa 0x1622508c6610cb1)) (q (w 0x12c45774a298446 0x27439c4a45895e 0x29f652b8b4694db 0x232a53fc6851395) (w 0x922465c3cb03f2 0x161a540c1f1044a 0x2a2611282490376 0x2a8e0b981770b55))) (q (q (w 0x87445dc8bb168d 0x10cc2188274954b 0x85c0f78248954f 0x5cc0bb80d6956f) (w 0x1e740048738958f 0x2b4e20b8a3e9593 0x5aa564c0051591 0x145c0b64ad58322)) (q (w 0x2674084816e95af 0x26241ab891295d7 0x27461c489d09227 0x6fe0b681bf02dd) (w 0x2bf61f0875d13b5 0xfd2174c2e905a9 0x2b22580c45311ae 0xce422f4ac98f3a)))))) (q (q (q (q (q (w 0x19c08f82aa9607 0x46c0844b0780c6 0x2c5602587929623 0x1bfa58cc28704e9) (w 0x24260f3890907be 0x26f2592c0ed02dd 0x2d0e11186871316 0x143259ecb3d0ad5)) (q (w 0x1a34295485f90be 0x2d4e27385108d1b 0x128c25280ed12f9 0x55c0b5497d8936) (w 0x123c0af84d296ab 0x252443f86750a1e 0x6fa359c6b30b16 0x268c00e8b578af2))) (q (q (w 0x26425acc96d0142 0x163c2c5899183ce 0x28404289a296b7 0x2d6a4d1c96d11be) (w 0x79c4794b5b8336 0x2d7647a824c91e7 0x1d4a5afc0850ea5 0x264c0df4b618142)) (q (w 0x21400f801d0616 0x37c09d49938006 0x2d8e0df8aeb0212 0x2d965ac899316c1) (w 0x2d8e575803316c5 0xba618582e90611 0x2d9e0b78033037d 0x9225b4c4ef0b09)))) (q (q (q (w 0x162c10d81e711ea 0xa2c57548f58b1e 0x2dae01a80330616 0x228c4c980870ea6) (w 0x59a5accb5916ca 0x162c4794b6582e2 0x29fc5a348f38b1e 0x3340b74a7f830e)) (q (w 0x2844c98b6d819e 0x2d724c9c9a30e7a 0x2dac3004b6f83ce 0x264c3fc8085010e) (w 0x2d6421f843d1346 0x2d6604286009327 0x228c4b6828b0a6a 0x128c08d810496d7))) (q (q (w 0xcec36c41058936 0x2dc60be817b102a 0x1bf404e88f50e41 0x1bf25b9c07b16b2) (w 0x1ec5b98b75817a 0x1dec40588a301ea 0x2dae5b589a91326 0x42a5b9c0871145)) (q (w 0x2dae5b9879716d6 0x25b4145853516bd 0x25b65b5843d1146 0x3d439180af11e9) (w 0x1d4c37f8799013a 0x228c042807b010e 0x264c5b5843d0efa 0x1df64b689a90216))))) (q (q (q (q (w 0x228e10d80b3118d 0x219247ac9090f31 0xcec36d49098172 0x25b60be817b1046) (w 0x268a4cbc997041d 0x1df45b0801f0616 0x23ca4d4c77d081a 0xa2c2514b6b82f6)) (q (w 0x2dde111890c96e7 0x27c3258b798346 0x103453788c496f7 0x26a421f88df0142) (w 0xa2c08248df8efa 0x2dec07a86129353 0xc2c39c86170516 0x10340438085127e))) (q (q (w 0x15dc46f89a30142 0x14aa3bec9930efa 0x2b0c28748df88ca 0x15cc2b784a50a76) (w 0x264e4a2883a927f 0xa0e12883ed0505 0x58a1f6c9730a5d 0x68c0e7452f8bca)) (q (w 0x120454a882a9347 0x17840b14a6f88fe 0x95c23b89708bc3 0x2b0e093898492e3) (w 0x2dee0bd821d0495 0x14425bec0831189 0xc0454b7f861a 0x257e0d1895e9703)))) (q (q (q (w 0x58c10680ed0091 0x22a2024c5e50b6e 0x2e160ee8b838106 0x127239ac3330e69) (w 0xccc4914b87896e 0x28ce1868a329713 0x8dc0ce821f0419 0x163c2c58b6e843f)) (q (w 0x10c42f54b8b8172 0x18025c6c45d08c2 0x2e2c37e8b8f80ee 0x25ec3004b8b8886) (w 0x2e2c36c833913fe 0x2e2e22189ff0efa 0x1a418481250555 0x1b6450d8b8f0a3e))) (q (q (w 0x5c40bd817d16e2 0x2dc622189ff1716 0x1eba147c28f11c5 0x27fa5b8c44316e2) (w 0x137c16a428f851e 0xa3c25189ff0616 0x284c4ff877d0656 0xa3e5b880ed01ea)) (q (w 0xa1c230828908bd 0xa3c3be83070612 0x110c3e589ff11ce 0xa3e5b880f51426) (w 0x1e5c5c2801d0c01 0xa3e22187cb051e 0x205a26fc08311c5 0x68c40b48e38a7a)))))))) (q (q (q (q (q (q (q (w 0x4bc5524b718aea 0x2e45b58b711026 0x162c0bd8b8f142e 0x137c47284430b1e) (w 0x2c1c1824b8b8216 0x81c4ed82eb05f2 0xce45c7846108be 0x239c3be8b8b0db2)) (q (w 0xa3c22187cb13fe 0x251c548428f89be 0x117a5c5c51d1523 0x2e463be845d0e22) (w 0x14442d384f50b55 0xc84011806f00da 0x162c01380930122 0x1be15489228047))) (q (q (w 0x17ac289838f1385 0x20645c88461061a 0x1df42c583af0782 0x27fc22187cb11ce) (w 0x13d643287ae8123 0x24401185c30c1e 0xac3e4874d101a 0x5fc0568443051e)) (q (w 0x1c441c7856e8047 0x1a2430884f490cb 0x8e05684430046 0x276a27ac8650bd5) (w 0x13d423083070596 0x27fc473877d1722 0x20640fc87ae8597 0x1f2c01181df0596)))) (q (q (q (w 0xcd2011c28f0886 0x117c1838389054e 0x1df419b830908c2 0x25240488092866b) (w 0x7d4305860d0b82 0x5fc056858b1146 0xcd450d8023004a 0x27fc22187cb051e)) (q (w 0x8e22187af11ce 0x1b6419c8b07111d 0x23401a80310046 0x27fc14784430efa) (w 0x77c16588188047 0x234435581d10c06 0x68c10785fd10f2 0x2d0c4098575102e))) (q (q (w 0x103c03c88e50446 0x286c2c7858b08ba 0x1f2c19583e9066a 0xc1c47389ff0efa) (w 0x110c01186fd006a 0x1c82011c9ff051e 0x110c1478023013a 0x2dc429c857a8047)) (q (w 0x1264111890d0336 0x1c841c7838301da 0x239422e892302de 0xfa429a8033013a) (w 0x28545c7807700f2 0x1f2c2f5832b0046 0x1df419888e70886 0x24a4491402593fe))))) (q (q (q (q (w 0xc29a80331702 0x284c4b082108123 0x2ac24f81ed042a 0xebc1c687831032) (w 0x10c218845d1722 0x49c09a84e10146 0x5bc0b6830b05d2 0x1804472801d003e)) (q (w 0x9450b809109be 0xce40118a150b1e 0x110c3e585eb0656 0xcdc50d833111ce) (w 0x1802011c9ff0efa 0x8c18489eb003e 0x29a011c9ff0886 0x1194296402580da))) (q (q (w 0x1b625f85188087 0x2463f9804b0dc5 0x1432049c03505a5 0x1ec102428f8b2a) (w 0xc5c0be87aa8597 0x290a169c50d0a1e 0x26942c843358b42 0x185a270c21d093f)) (q (w 0x13d641b8009000a 0x1406780cd02d1 0x28fa2e0c0eb0012 0x2446c478386ae) (w 0x2592432c7b5000a 0x146c28f888f85e6 0x8de11b878c9147 0x1dc46c48e580f2)))) (q (q (q (w 0x270e0c5816c92c3 0x128a509cb130521 0x9f43d64a1588da 0x45c0b64a1b8f6e) (w 0x8c44724117823a 0x28fe15f8abc91cb 0x290e39883cb0dd1 0x2c1e40c83cb0df9)) (q (w 0x8da450c2311141 0x2dc604382378462 0x11a25c7c26b0875 0xbfa5c9c5af0cbe) (w 0xbd40554b95857e 0x4ea5cbc43308be 0x2c543674b998066 0x10542118720962b))) (q (q (w 0x1b6402587e89737 0x2e7e29e87f4973b 0x10ea5d0c53d0dc9 0x1e7a5d1c45d13f6) (w 0xaec1ac4ba588ca 0x9a45c74ba78582 0x25365cd894c971f 0x29ca5d4cb8f1371)) (q (w 0x4040b64bab881e 0xcfc1a28274975b 0x2ec600e816c975f 0x2ece272857508e1) (w 0x15b42b782b3152d 0xe2c1358a98952f 0x1d9254cca970aa6 0x51408781b705ba)))))) (q (q (q (q (q (w 0x143c2c285830a1a 0x9bc1a547658b2a 0x2ed618b84548697 0x5f45dbc4a70a1d) (w 0xe7c31382fe9773 0x98c4f88b328c4f 0x12dc28d4b3384d6 0x293433984d29777)) (q (w 0xd1c13a4bbd825e 0x11741c78ba2977f 0x2f0e29d89789783 0x2242346c68d0919) (w 0x21ea448c59509d2 0x132243dc4490efa 0x2f162b481230566 0x134a2fcc12f0bf1))) (q (q (w 0xce41834bc7825e 0x8b4072822e9793 0x165c2cc87b0845b 0x16940f38ac4845f) (w 0x22043604bcb817a 0xd5c488488188ca 0x1e9c1e086f09223 0x2f3e15784c8979b)) (q (w 0x2f4637683c10ed9 0x1bfa5e9c0cd1709 0x209a5eac3b90782 0x2f5e5ea870d0776) (w 0x2f663fd83cb0df5 0x29d42a584c31569 0xeec3df87b10ade 0x21c0d687ad0782)))) (q (q (q (w 0x1ea43da83af03ba 0xf043df44c381c2 0x130c5b881ff0f5a 0x4cc0b744c381f2) (w 0x21940ec808311b2 0x1eb41e087bf03fa 0xabc03f4bdb96e2 0x27ee23089fb08ba)) (q (w 0x1efc3d8856f0ae6 0x21c3d683c10776 0x1ea437984c317b6 0x8dc11883af0f6a) (w 0x131428b816a8987 0x9bc1a644c5855e 0x2d5428d4bdb84d6 0x2840664b558316))) (q (q (w 0x2f5c5ec880897bb 0x1be41dd87e697bf 0x2f8e0e081dc97c3 0xaa61d682a90525) (w 0x2f9638583bb1049 0x130e47284c31141 0x5aa472c13502d5 0xfa44674be7826e)) (q (w 0xe2c5484be984d2 0x2a462b988a30ada 0x2fae090811b02d9 0x215a39ac2690e69) (w 0x228a5f6c26905aa 0x1cf43a34bef8982 0xc5c3c94bf1819a 0x27642304bf38f46))))) (q (q (q (q (w 0x1e541ea89d097eb 0x1e4417d844713ee 0x1ce24e8c77d0f3a 0x97c2394bf780ee) (w 0x8e1ca802288e7 0x2d3a4d7c25d135d 0x21c5be43a7874e 0x2f565ea8bd896fb)) (q (w 0xa32144c25b0511 0x1e45fb428d84ba 0x2d1e2cc8b4697b3 0x1b24e5c5951395) (w 0x164c301406d8666 0x180e2ca89bc8667 0x1a824dec44315d9 0x10fc25d46a1888a))) (q (q (w 0x2bb61568b2e8977 0x2d0247bc44511ed 0x164c5404b2f84da 0x2ade1188ab69503) (w 0x2ed24b8c0cb12e1 0x166c5dc4b418b42 0x2c162d28b04976b 0xa1252ac59714a9)) (q (w 0x16845a5428588fa 0x24de22289369697 0x2d0a552c2311549 0x8d45bd4b438b2a) (w 0x29fe2d18a7e96f7 0x27ea5b5c0b916d5 0x251454b49fb8902 0x2ee606f8bee952f)))) (q (q (q (w 0x288a442c59b1109 0x39c51c4a238b26 0x2a162ca8a849473 0x1ae2586c4471619) (w 0x166435d46b98b42 0x2bbe23d8aee8d77 0x232a466c43d1199 0x11e452248cb8b3a)) (q (w 0x2a262cc8a88948b 0xb4a3c2c47b0f09 0x8c457942d38b42 0x2dbe1198b6e95e7) (w 0x12aa270c23109c1 0x111c31344ab88f2 0x2f2e1198bca8c4f 0x24fa431c59f10c5))) (q (q (w 0x8e4024493f8b2a 0x8e62cf8a348093 0x41a51ac23115bd 0x1684254410781d6) (w 0x12ee2cb84ba8953 0xd82188c5950621 0x110c4c44361887e 0xdb61ed836c887f)) (q (w 0x2a924c4c4411681 0x16645bd4aa58b32 0x1ae622086b895bf 0x194a455c4451155) (w 0x169446646538b2e 0x232e05e88ca919b 0x2bca489c4431225 0x16642704af38b32))))))) (q (q (q (q (q (q (w 0x2446221891089c3 0x292a51ac5a51469 0x101416a4a4b8b4a 0xb345e44405806a) (w 0x2dee11486ba9683 0x219c23686bd0521 0x1af6232848e8523 0x2c42433c0030145)) (q (w 0x1c7224bc021092e 0x25925f7c6c90632 0x3e42e0496584d2 0x2c46c4bf782da) (w 0x2fee09d816a97f3 0x5b407e89d711b1 0x2ff611888a1046e 0x5b25ffc27d0921))) (q (q (w 0x2e241854c0181da 0x120c28d4b89860e 0x3e44a14c038902 0x131a602c16d01fe) (w 0x3fc54b44c792ca 0xba45f6892292cb 0x2fb604188d8952f 0x30263d78c078142)) (q (w 0x1322605c0b10e2d 0x7ea264c49d1626 0x117a0fdc5d10bee 0x10403345f78512) (w 0x303e25b856c981b 0x2e1213dc27b06b1 0x304601a808317e2 0x304e5c280fd0199)))) (q (q (q (w 0x236460ac083046d 0x30664f58c178462 0x1eaa60dc08316d9 0xc3418b82311832) (w 0xad615a84609833 0x1b440c680630052 0x1e418387ab0636 0xc18680350062)) (q (w 0x2ff411b82310f62 0x305e60b88a11832 0x77260cc2230665 0x30760d4854d12ca) (w 0x1a7a60fc00916d9 0x2ff40b884c30b1a 0x243b6469f982e 0x5ba610c83b000a))) (q (q (w 0x21940a888a103b2 0x8c408e823703fa 0x284c2514c2397fa 0x8c461187be9427) (w 0xc16885a89847 0x309e39e8c12984b 0xc0438c110b51 0x8dc3d5873d184e)) (q (w 0x1b2a608c2311142 0x1b2e60b84c30b1e 0x4dc5c2808317f1 0x25245a9416582ca) (w 0xe7c15c863709ca 0x15d449d84710c4e 0x9f436587b902ca 0x121c6088b710f5a))))) (q (q (q (q (w 0x8dc261858f0b1a 0x305c4508bfd02e2 0x24a20b2c2310f5e 0x3fc49c8b850066) (w 0x8dc11881650f6e 0x2fe45e941659142 0x11c40038c1288e3 0x8dc11881650142)) (q (w 0xff20b2cc231142 0x17c44504471857e 0x8c411b808311b2 0x118c29c87bc8c4f) (w 0xe84247834f0a4a 0x144c33f863110b2 0x1edc34f84a70a76 0x189c07680ff03b6))) (q (q (w 0x130c2c7858d0f5a 0x22845fe81710462 0x8dc0438165182e 0x149629e880682cb) (w 0x62c4328c1501b9 0x22840b287bb031e 0x135a313c23117fa 0x17c4313469f857e)) (q (w 0x228411b80ff1272 0x153e2a785388be3 0x2284185803516d9 0x2e22313c23117f2) (w 0x17c411b8301010e 0x189c11881650f76 0x5944f58b6c82cb 0x8c45fc88a10f56)))) (q (q (q (w 0x130c20e891282cb 0x241c29d85388c4f 0x118c111841d0b0e 0x21fc32089010926) (w 0x18cc07681db0f7a 0x1ebc38b86270c6e 0x27413e83a302de 0x306c3d680330142)) (q (w 0x163c2c68165010e 0x17c43db82370986 0x30541188bf91142 0x130e09a816882cb) (w 0x14aa15bc2b70051 0x10cc4ec45f186ae 0x20ec29e88368c4f 0x1db429e84f48c6f))) (q (q (w 0x1b2e31b80050012 0x11fc002800901a5 0x241e29e884a9143 0x244e398841d1031) (w 0xe1e1c38385038d 0x1e525a9c53d0f4d 0x129c2b04b71979a 0x2f3601083089713)) (q (w 0x25de30189771395 0x186a5fcc9491395 0xc6c4e54bfd8306 0x30561e089bc9823) (w 0x305e15782ad0ae5 0x228a611c0f902d9 0x3fc0ee44c7898e 0x164c52883329853)))))) (q (q (q (q (q (w 0x114c46083329857 0x1dd63ba85729183 0x2bbc52283bd0abd 0x1acc2c24c2d8b26) (w 0x13a42ca853d094e 0x30be0d181d08d67 0x30c60fe81ff1141 0xf54619c289060d)) (q (w 0x116438189f9142e 0x111c18486f8986b 0x2ab450b4c378df6 0x17ac46d88550706) (w 0x30e63be86f70e06 0x10ac4b44c3b922e 0x30e461d8a170852 0x25a63be86f70e06))) (q (q (w 0x30da61cc4610ef9 0x10a413a8c39054e 0x1df421586f70e06 0x30dc4ec83fe986f) (w 0x1c0c214842b04ea 0x11821ffc77d0dee 0x30d42304c3787ae 0x2d721ffc3ff0efa)) (q (w 0x1c2a5aec58f0b16 0x25dc19987070aea 0x144c34089010446 0xcc5f846818b16) (w 0x1bbc0b5816d003a 0x129c340817102fe 0x285c53b86e90e1a 0x1c241c784310d8e)))) (q (q (q (w 0xcdc2f5833911b6 0x1c141ff830d0662 0x1bdc38182fb12d2 0x1bb20bfc77d081e) (w 0x27e437d80850142 0x5fe0bf86f9088e 0xffe12588d30665 0x1bb2340c0850dd9)) (q (w 0x1406749698106 0x1fbc07a8792942f 0x30d6025874697e3 0x259a61dc1650025) (w 0x277c5344c3d896e 0x4bc3d049df800e 0x30fe2ce887294d3 0x1c2c2ce83cb1449))) (q (q (w 0x21d2620c77d104a 0x5944d14c438b3a 0x2fee0018bfa9347 0x184a622c0090019) (w 0x311e4158009000a 0x29ea624c2b909a9 0x14bc2c84c4b8336 0x1e9c07a88428a5f)) (q (w 0x313e19d851e989b 0x214615282ad10a1 0x31460b285950d81 0x92a437c16510dd) (w 0x6840ea4c5382fa 0x15242f4869698ab 0x19e20d3c1b5034e 0x17a62cc821d02ca))))) (q (q (q (q (w 0xfac2b789fb0ae5 0x296629d8a5898af 0x316624284810ad5 0x214e4db88530f75) (w 0x1ee262dc0f51079 0x166452b4c5d8cb2 0x16645084a578cb2 0x168c2cf884c98bf)) (q (w 0x318e2748bc698c3 0xfba562c1e91589 0x1c4c1fc4c658716 0x14f42a382fc8e27) (w 0x319e20f85de85fb 0x227a634c1f91609 0x8941134c6b861a 0x1dc04e88c4844f))) (q (q (w 0x2ca618e8b2898db 0x1a5a44ec89d0921 0x11343014c6f8306 0x1aac303821d168e) (w 0x186a638c67f1396 0x1522639c421083e 0x291a637c1bb18de 0x10846334a47878e)) (q (w 0x31d6291878098cf 0x161429e85471725 0x2a2e0808a8a98ef 0x460b1801101ed) (w 0x3de0f581e30b5d 0x15642c24c7989e6 0x17640084c7b8a1e 0xdd44d640118b56)))) (q (q (q (w 0x19d426945d987e6 0x31f620a8454935b 0x26ba558cab10c11 0x1a2c4d54c7f859e) (w 0xf0c1e384150842 0x9244e786bb0c0e 0x320616783069357 0x21aa641c0790df5)) (q (w 0xfac2b74c8582ca 0x13de2e984f6990f 0x174e27489ad18a1 0x1b5c644c3490a39) (w 0x1642646c4e71917 0x5c432c45e38bc6 0x324619c8460991f 0x324e22e8431175d))) (q (q (w 0x2ae41f48c9588c2 0x326634b8548992f 0x1aec1d7840f1365 0x326e4038525139e) (w 0xba2525ca4b1009 0x5bc57580030042 0x327610881270043 0x1bea64fc0331189)) (q (w 0x32744ff4ca180ee 0x32760b2887910d6 0x105434c8a590b0d 0x79c37d8c570ff6) (w 0x1f1c12481df11f6 0x328e3d685990f2a 0x327e0b58bb1193d 0x231405b809d0e3d)))))))))) (q (q (q (q (w 0x1bec62b80770ff6 0x19640ef88fb03ce 0x1aac6518c9f02e2 0x5943e38c9d0c0e) (w 0x1eb410e85990f2a 0x32762ba85770ff2 0x261409389bb02dd 0x92430388ef10d6)) (q (w 0x26ee10e81650b32 0x292e20a86031495 0x133e2c484cf07f1 0x292a4ddc9bb0f29) (w 0x315c3be87fb14a2 0x77c47d81e70df6 0x1e540b287c71376 0x1fe43d6821d0b32))) (q (q (w 0x32742ba88030aee 0x1bec636871e9377 0x294605c80b31497 0x25243fd8a711395) (w 0x295c306840f082a 0x295e274821d0cb2 0x71c462809d0459 0x153437d809500ee)) (q (w 0x77c47d81e7127e 0x20143a584e914ae 0x1b5c0c88189031a 0x26ec64f817114a2) (w 0x15dc2ba87f91006 0x2563d6821d0f2a 0xcc0f38ca11189 0x3b4468816f185e)))) (q (q (w 0x68c107890d0bfa 0x1eb410e8095100e 0x27c204ac79502ca 0xcac50c493f8072) (w 0x16541948c7c9377 0x295e0f381d09433 0x231a538cbaf08c1 0x181c0b58c6d82e2)) (q (w 0x83c46288790066 0x2540cd816500ee 0x31f63d6821d0b32 0x59463e89910df5) (w 0x166404a819b0f2a 0x4c8c7ad043a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(2,1026919682631073927),(4,1026919682631073931),(6,79174099320848),(8,3367551376800435427685103380448792050972033058),(9,95663820357678),(12,1035923583082487945),(16,70730646931628243549544618),(17,14630510679),(18,85837127663781805736271891),(19,381132868086438622484051445136945460682762),(28,9187573055923462873301),(33,13651113095330943262770),(36,130873009199294453656182826),(54,1121528814205788361),(55,1049465171377447046),(56,2028404385074964498368057458114566),(57,73752592536779443454320793),(63,9039931538342447481026),(72,1080977169931173935),(73,119860593524939),(74,963870387762225238),(97,9262120995),(102,106663836205190),(103,106664104640646),(104,9187573047676118950101),(105,15234842758),(107,14905419600110310195234),(108,106663970422918),(109,106664238858374),(110,106664775729286),(117,107214464712872),(123,123617129618052973334986786),(130,8523413684433464967302),(131,1026919683100868776),(132,1035927981128999046),(133,778304),(139,12416573609),(156,95669055742090),(157,128654404575370),(158,128654538793098),(163,25942769225122153660684405521167855167062856171549),(167,128452353101016640017219596),(178,63),(191,121506236194840),(193,123616834470152191827386402),(211,36272091640008663909163026),(213,12215287987),(214,16241819827),(220,9150404751430072582169),(223,128654605861002),(253,2028399433919380983149711151349784),(259,136351858475160),(260,792320313167227027617648738321),(265,576512433511088170),(271,172627016982570),(275,15089887047995372142626),(278,1548444),(279,1835137),(283,1491007),(284,62480206769714182103696266515259326489),(295,9262121027),(304,14499591248083033849922),(317,17115838912022541379696567684838801414),(321,247614002861602096447494873094),(322,297140974714950986839901093940),(324,1026942225639629000),(326,1026942225236975816),(327,1657386792527921232),(328,73450914556265487358607560),(329,69521204589670402503540930),(330,64685206127272410331078795),(340,70428415467721786926940354),(341,109412682498185),(346,123709018415241),(347,1049431082355728518),(353,12175328513094859710474),(354,6775141880085588885621298107613254),(357,968375636925513896),(361,111228775972070390909116463),(362,1053962173263995018),(368,118209714241560),(372,1053962173465280650),(382,299616854498445912446888902690),(392,1657386792259280973),(407,8412670175645416308881),(409,1711434386572542012),(410,13577312604388730871887),(421,8265100726655300206736),(428,2028466291749516060052333485178886),(430,916177787583101432530488442964),(431,12470512451469814947858),(432,1540284404713799705),(435,7708172398800219968447085843824669),(436,119861130461395),(437,133055269994707),(438,9187568539678377894089),(439,133055538446547),(445,819750794995089425),(451,7859263338288086687922),(457,1121523865060548665),(467,14631510227),(489,127007486197895),(494,119861129502799),(500,8412728726838417309849),(502,1878064824006098994),(511,2596448045516932683889989749440544),(514,128657693180107),(517,1044953868658434112),(539,123160135155868),(540,136905573990569),(543,12618090910408166268998),(563,194620672491619),(564,194621209362531),(565,194621209395299),(567,1085495067505270953),(568,12765628835850292445263),(569,16242262243),(587,128106460790951),(591,4722789855323505442858),(596,13577312604388663763017),(597,2454431560583041301546289728946210),(598,4722888952109574275101),(601,7627077366491404415415201427030088),(602,13282196226605859799080),(605,1585320400987529296),(606,58492968911188979019893856910556463191),(609,1058442681200779430),(610,8597218681173656813736),(611,614091106010991057464523587752),(612,9150666051479267508390),(614,1914089222441615402),(615,7708172342584394498539041732395051),(621,8301953677456122576942),(623,981902378792992863),(624,51681408991274),(632,136904298856649),(634,1089970077414260850),(635,2271899778577775211286597128749090),(639,8486466158589753491590),(640,131957301805228),(650,9187577559523492823249),(658,1089988765688963158),(663,38689094494803559316799526),(666,13893157003),(671,127006881923177),(676,13724918087124272185396),(679,8966135550450710519986),(681,134706416484532),(682,136355885252788),(712,237503102304318),(723,14351864145614343323654),(724,1035945575932575878),(725,14315123789751604543522),(726,15089733908562725388294),(727,15089887040847405711394),(728,119310971953353),(729,75264635363109006095352008),(730,2842939),(731,3547451),(732,316945294522589212418289254460),(733,3350797),(735,3514641),(736,8412526042313250930856),(737,3514649),(738,3547417),(739,3416349),(740,3514653),(741,132506252443855),(743,3318049),(744,14499591230488700059682),(745,508965588342390826),(746,14794739135668052885538),(747,3187043),(748,2028476197083329784508317662986258),(749,9187573042176412975271),(750,3285347),(751,14942313105852063088706),(752,11843088944889862635558),(753,576512433511170090),(754,3547439),(755,282280554095039643588122443794),(756,517949695034056736),(757,8412728724089973891266),(759,129204361674891),(760,13651113095330339184727),(762,3547447),(763,8412728726838685819080),(764,1860045474137341999),(765,3416379),(768,119856029548634),(769,1711429987989159996),(770,9262121061),(776,3547457),(777,126453099315302),(778,13097638698481107927106),(779,133050169081970),(780,131950657454192),(781,15052993570294320398402),(782,2434178864865468816020628893401122),(783,3724368744495445259213762556098501381221564482),(785,3383631),(787,68917073748281861346967709),(788,3481935),(789,3514703),(790,3187027),(792,3383639),(794,3449175),(795,136355684065397),(796,3514711),(799,1630365194696540234),(800,3416411),(801,1085496168627699915),(803,3514715),(805,85771169087516),(808,9187564043225576104141),(809,3984933620767533563933),(810,128652122570858),(812,175926222979120),(813,15369060486),(816,176480206962750),(818,3449191),(819,130306088231117),(824,2974017),(825,3416427),(826,3481963),(828,316947409072727256711194664992),(829,2271899778577775247328590166507564),(830,15705358563),(832,118207701663768),(833,2596448045819939095722619451408464),(834,3023169),(835,172630506594333),(837,3383667),(838,35063091988392191936053318),(839,3449203),(842,614091105900292577526392905928),(844,436899197540089888),(847,13355924648408021327914),(848,100949254004974105169363023),(851,38689795673765634493628464),(852,13577380161132121882704),(854,38689795673765635298934844),(855,596757225045801650684908077250),(856,8486466158589753491595),(857,2454456322406990230030536298430511),(860,4169401060405654708286),(861,35062243262501873290510368),(862,13208386729564038815782),(863,230906032537662),(864,233105055793214),(865,1121528813870399686),(866,15101198429),(869,9150675030637351862389),(870,614091105900292577526392938696),(886,83572145831960),(904,75264044999737504878420162),(905,28413151371721600345276458),(921,1058460275534569670),(922,132506856317129),(924,100064820248630),(926,1695939),(928,1515699),(929,133606837706953),(931,113258959781966),(933,963869287847886934),(935,3121499),(937,123154564431968),(939,614091105900292577526392914120),(940,74962256293719262833090758),(942,596758131887771846590951170242),(944,118211661660367),(946,4237642502641024136902981601790237691821367330),(948,190773858123838),(950,136348703965304),(951,13020520582),(953,8892357580805304344770),(954,9187582063672540201140),(958,1835103),(959,128657491853515),(960,1089972277175812262),(961,316947410253454002462005059616),(962,299616854756740847033538379810),(963,7626800096939074717809861051875424),(1064,1094495120404390089),(1065,1080959577744613423),(1066,1026942225639678146),(1067,13893189833),(1068,3383655),(1069,9150621011627119288416),(1070,9150621011629736509529),(1071,13688060625574446301264),(1072,3449209),(1073,4888645085047202400040100240490528),(1074,98967590600768),(1075,14631010439),(1076,13872496542763753201752),(1077,227057741840446),(1078,3088695),(1079,70375052902450),(1080,38690090862203211029659704),(1081,38689205319407381120532512),(1082,38689205319405182097276960),(1083,36574286196931022469922886),(1084,3383611),(1085,29319808829428678122668064),(1086,2028448957264014187371642338213922),(1087,3481959),(1088,316947410622438425180156444710),(1089,38690090808160015501213752),(1090,36574286196931022201487422),(1091,13893189703),(1092,74962256293719262832951494),(1093,8412692695292820635842),(1094,113813212455110),(1095,130307833077932),(1096,4169446102999400841278),(1097,91277699689437103546294314),(1098,8744783628215627874498),(1099,235304079048766),(1100,4722789855323237048370),(1101,1080949679992610877),(1102,13208805619304965660710),(1103,129207314809039),(1104,124806650757288),(1105,1085496168627437740),(1106,911162559004888571988586995760),(1107,68457696234288978104637167672406442016),(1108,106664641511558),(1109,38689574245281106435366974),(1110,4169256925423617785894),(1111,208915330334773),(1112,132506722082992),(1113,13577348635934796931113),(1114,109962371203209),(1115,132502896615594),(1116,132506923163821),(1117,38688024583653881299681312),(1118,1044962122311065775),(1119,123709018415257),(1120,2596448045517117281951610592264224),(1121,132506252411087),(1122,117657006293078),(1123,11806492703664571285536),(1124,3514721),(1125,299610809426589934044477620249),(1126,3579078221850571309088),(1127,132506252411081),(1128,3449143),(1129,3121473),(1130,3383643),(1131,2892123),(1132,9262121024),(1133,68917073748282960456048834),(1134,1040449725382910154),(1135,13651113095330943262802),(1136,1085491219147604166),(1137,1089990964712218714),(1138,129204428857517),(1139,125908712865887),(1140,7822338331541016494214),(1141,616566985868164851538708725954),(1142,117656737538127),(1143,3383607),(1144,299616551602750575809202159648),(1145,28714386540302495658541081),(1146,67707852753721205614714937),(1147,103367400792108542938767439),(1148,123709823754443),(1149,1117010367546572857),(1150,9150593984536427307062),(1151,2892119),(1152,3416445),(1153,1418667971240714290),(1154,8993325120),(1155,1090003059340124272),(1156,96718234961208694821560337),(1157,14315123807345938333762),(1158,32989040230438),(1159,127005875372207),(1160,4243165518152533098566),(1161,1117012564825276509),(1162,2031745),(1163,127008023118031),(1164,118211460325577),(1165,9187528005075795230806),(1166,16644833409),(1167,136355549806721),(1168,136905573990457),(1169,1035945575462789254),(1170,111838699131638170830815314),(1171,14056963983500848717912),(1172,127005875364010),(1173,8486484121853924925523),(1174,38689094508322055652769824),(1175,38689094508322054847332381),(1176,1035913683047817277),(1177,1089956879381569597),(1178,1089990962430238784),(1179,316947410474810426097557692478),(1180,15503745190),(1181,129198455414848),(1182,13208413754460270542886),(1183,616567590700032066023480500418),(1184,8634085096041432768608),(1185,74962293209726508034556072),(1186,16711983288),(1187,132505715417264),(1188,3481969),(1189,21270102383924464616588045829473239072),(1190,123159933321309),(1191,131957301846188),(1192,3383659),(1193,36574249303445074409619530),(1194,299615645609533294567945273400),(1195,127007553347719),(1196,1414189111027662895),(1197,8486331036855090684078),(1198,11745411121),(1199,4464630032027500347447),(1200,10268786752),(1201,129206576603341),(1202,75264635363083714307678375),(1203,8560329705972183711912),(1204,100615515619352),(1205,176475777499186),(1206,67707557569739948162424879),(1207,2028448957264014187361744988487686),(1208,29922832695026112912244742),(1209,3416435),(1210,316949224343141668863154249778),(1211,4169446096401391386672),(1212,4722888952109641220156),(1213,13960339591),(1214,4685796227187843842207020829048887),(1215,8486488679886424727686),(1216,977398780709625990),(1217,1116976274834137143),(1218,427877702486540320),(1219,1116988373153439787),(1220,12987016787981905813536),(1221,3121467),(1222,129206509420683),(1223,129207314800838),(1224,963870387560169504),(1225,15369437304),(1226,113643749955255696299327544),(1227,2287666511907643605030),(1228,136352528539703),(1229,1666395090623021111),(1230,11745444009),(1231,1414193509074174007),(1232,1630362445917274159),(1233,1396179110161997862),(1234,1950092727538827306),(1235,995415928132460742),(1236,69823804979453883109982342),(1237,95792025203850136621613242104674789747139659994431520),(1238,1914089222441812010),(1239,14161338506),(1240,8412728727938734350530),(1241,1085491220020134095),(1242,1080959577744744497),(1243,1080943079768596527),(1244,15101296841),(1245,123709756661965),(1246,1540294300586934359),(1247,14697939008),(1248,113253993013265),(1249,132502896615590),(1250,1116927895785627673),(1251,127007553347785),(1252,74962293209726508034818248),(1253,1657386792460615728),(1254,127008023109834),(1255,299616249371295672151908483104),(1256,8154438261760695328822),(1257,10469507133),(1258,123709823836373),(1259,11812593803),(1260,8412728726839155589314),(1261,9187505493132019597506),(1262,125908712800351),(1263,68916926151810173283926151),(1264,1116992769656299574),(1265,8412728729038447247554),(1266,1117012568180719711),(1267,14429536320),(1268,15101239507),(1269,13960339595),(1270,981897977726550111),(1271,136903694032953),(1272,8892357587952331268290),(1273,1121529363693240532),(1274,8080628779569395548294),(1275,981897980679020598),(1276,981897978665754648),(1277,1103510016911671490),(1278,1117016417008984216),(1279,119861130412127),(1280,100617260679225),(1281,125908444364895),(1282,963883579217068127),(1283,117661570195551),(1284,1053959974374162527),(1285,963883579619401744),(1286,114857140314786373384503353),(1287,1080981572138434655),(1288,4722789856972907151408),(1289,8523413693231168536710),(1290,1094503917571063974),(1291,68915929865476964667949194),(1292,106389641527148872741421073),(1293,1035945567341568064),(1294,4722789871818260496446),(1295,190222021910602),(1296,123709823754385),(1297,4464630031477811691576),(1298,38689205319407381657403424),(1299,15101239504),(1300,1711438234393477149),(1301,436899197137535038),(1302,96718788228421268019609629),(1303,11806208975238510936093),(1304,1121528813870252208),(1305,132502963167313),(1306,616566985867583821208428748832),(1307,8892384613399460028624),(1308,72846340898429289400500397),(1309,262466865186225991416331452422),(1310,13960339531),(1311,38689611206324898136449053),(1312,38689574254288856049901630),(1313,9150287705671201398812),(1314,299615645683329272013247643682),(1315,871548477747684348346489184288),(1316,66797874337091978355261472),(1317,117653515763736),(1318,228707009282110),(1319,38689205319405180889071645),(1320,963817603619627025),(1321,4722888959806357078078),(1322,3984933619667015499801),(1323,11437274093764252942361),(1324,136901546647641),(1325,106393183441624262893076512),(1326,132506252337354),(1327,856719797112265680849350508615),(1328,38690090763106424826773529),(1329,1085496168627699916),(1330,132506252337350),(1331,13577744960948678787176),(1332,1053942371987087403),(1333,172627486720029),(1334,100066095317046),(1335,125908511481958),(1336,8412728726289198366865),(1337,15101296729),(1338,1121523865061089449),(1339,616567892894588977933727752392),(1340,1121520017039089872),(1341,8486331036855090659496),(1342,38689611138754958726660128),(1343,4169446089803314757649),(1344,11806461178467313950752),(1345,1044962122311065769),(1346,4280153591239116816464),(1347,70126220951341723301773506),(1348,114859759193963849717293088),(1349,1040455772629491847),(1350,1121530463808970968),(1351,129206576603275),(1352,5050916750045616617199726799225004),(1353,71032804631083553853604034),(1354,1044962122311327951),(1355,70730646931632093517660294),(1356,616567288431679170616388649127),(1357,1711502557165879356),(1358,72846451628433328431497410),(1359,616563661100750440629039333570),(1360,1121530461929537689),(1361,117269494144196338226946082),(1362,35737349472288),(1363,8412728729037172129949),(1364,12765628835850359627855),(1365,13873000952519625441368),(1366,1040450275608510671),(1367,1121528814205984976),(1368,1445725856915619900),(1369,299616551602750575809201963033),(1370,8412728726289198416066),(1371,11806492703664101392409),(1372,123708816728209),(1373,15101263953),(1374,4722852923312555245597),(1375,75264524655623515829674192),(1376,9187573055923462799573),(1377,770167767445209120),(1378,316949223531381346828437291040),(1379,122105197422654854925770786),(1380,819754099772031030),(1381,127558852591655),(1382,16617195862012035674647215093927985158),(1383,17780452892580513814275791073520713762),(1384,129662016957052695708631120),(1385,38689205305894383349137437),(1386,132502896590993),(1387,1085495617328111782),(1388,38689094508322055652835360),(1389,114856845130852397012713521),(1390,1121529912375042229),(1391,1441187618040840209),(1392,1711438234930348061),(1393,114852675747837181495312435),(1394,1666466560019808338),(1395,2271889873848535090615370251567138),(1396,15533095372591697952855),(1397,1035927981598785670),(1398,1089990971021205705),(1399,279807395206457740615961870370),(1400,36574286084320138648354841),(1401,51681408974880),(1402,2596428235151315392007591835336736),(1403,136904298954965),(1404,235851754463306),(1405,66498742345067553988214924),(1406,616566986015765833424005963970),(1407,435602806829394924000647797208436915535904),(1408,2596388618048186549767876863672352),(1409,123709823770769),(1410,96717644530288698296041497),(1411,9150566928848098377817),(1412,14020102020550821240924),(1413,8929264583050610270409),(1414,1540279456911450119),(1415,53499690307804313887932448),(1416,1049465169229701254),(1417,127008761258150),(1418,927841588460568623),(1419,1630361895557636173),(1420,69823878752919380542677186),(1421,124524082079557739037982752),(1422,8892357587952868163778),(1423,1085495067505197165),(1424,1441218408795873321),(1425,1085496168560664777),(1426,11745443879),(1427,34714232180085387936156801666207128058939528675362),(1428,13577380161131920498765),(1429,8892357587952868188354),(1430,1013427025824710702),(1431,1121529364297220297),(1432,75264524651118265860980930),(1433,8892384612849704247497),(1434,1666447868389384242),(1435,9187505488733838868674),(1436,70126220951343373106135234),(1437,9187505488733100589209),(1438,9187568547375831818456),(1439,75264561580636860640370904),(1440,1058469622188728465),(1441,508965587939352605),(1442,11806492703664705568800),(1443,175926222913568),(1444,9187568545176003158217),(1445,13577312603838975057999),(1446,38689906390261073732845630),(1447,119861331804371),(1448,1558304301452582991),(1449,1116992770998689846),(1450,132506721837229),(1451,120408268652682),(1452,119861196963930),(1453,54102935601895625202073625),(1454,28714386544808844065030176),(1455,123159731847264),(1456,123160000249952),(1457,1053968768857137286),(1458,96218677297201),(1459,15704907942),(1460,14020102020550418202669),(1461,28714386540302495591374865),(1462,106664373076102),(1463,38688024552122086167150617),(1464,9150548930945954291766),(1465,1040455773166624934),(1466,8043465016613079097377),(1467,30239925518365),(1468,63225609895965),(1469,35062243262501873021878301),(1470,12282052694),(1471,13577744960948678787120),(1472,117659959230603),(1473,106664910282890),(1474,873799495061913738),(1475,1121528813870399654),(1476,113643749955257346237980728),(1477,596758131740148347258279575728),(1478,8412728726288862822557),(1479,121510666248348),(1480,9187505490382569357407),(1481,282281160255261575416230772770),(1482,100949253964441708053258310),(1483,1013422628717961364),(1484,15704883371),(1485,119857237205085),(1486,981897978128842799),(1487,1089984367642452046),(1488,1089950282781990928),(1489,1013429777423040668),(1490,8486321992267675230262),(1491,2028466291749516073564784185065478),(1492,123709689503900),(1493,15100256345),(1494,127005405601927),(1495,8412728724089973784721),(1496,11812593799),(1497,1062978720112394410),(1498,111225640025577860217970735),(1499,111225898316026438285582384),(1500,1121528814071316649),(1501,1121528814205984944),(1502,38689611206327097360891951),(1503,72846193301957052991029393),(1504,1103505618395398300),(1505,9039481108553204744252),(1506,131957033476281),(1507,1630362445917470767),(1508,123708951314577),(1509,3579091724402445123609),(1510,114363102191751),(1511,1117024664621293736),(1512,9150269683578593550423),(1513,873799495061684358),(1514,1008923974476701785),(1515,1117015863091470423),(1516,10268786742),(1517,1080981022584717456),(1518,120409543729286),(1519,1117015867252736089),(1520,7896134288640320413774),(1521,1103483076057931942),(1522,8929233021562488823895),(1523,129204428857483),(1524,8892357587951592947865),(1525,15637799081),(1526,12282052672),(1527,7600761199081552486428),(1528,8486430115490425069607),(1529,8855364996965891448886),(1530,8412728725739174199490),(1531,8412539555311223431340),(1532,1914091971220734000),(1533,1053939081573400711),(1534,18777373889419200718953653516160606242),(1535,13208337187767973437478),(1536,11812593703),(1537,16175112368),(1538,74962293209725405503029423),(1539,14698340416),(1540,12281659456),(1541,702614872478982169),(1542,936845491127427217),(1543,1121530463808970936),(1544,13577312603837296934929),(1545,873799495061987466),(1546,12618117945200271351833),(1547,136903225057464),(1548,1711434386572541981),(1549,106664910250122),(1550,75264598469595566888624303),(1551,68915929865478614002499718),(1552,1116991675178483832),(1553,100617126535337),(1554,1058472370632253579),(1555,932346290217803914),(1556,1040432681274720431),(1557,4464630031478080127036),(1558,511804786775567017320404041085301027045410),(1559,1396179110564659255),(1560,1121521114201645228),(1561,8412710712440176369864),(1562,927817398533611537),(1563,136904298914000),(1564,14497218655),(1565,11677712430),(1566,75264524642109965081100456),(1567,36573585135081780064796704),(1568,599230684468377668925912498208),(1569,36573585135079581041541152),(1570,68915413320611902946066448),(1571,1035926881885814886),(1572,1630414672786972714),(1573,8486331036854822174771),(1574,9150620988537844391975),(1575,1085495067438088337),(1576,28455084126),(1577,792320314938127972792055226400),(1578,1396149973036613651),(1579,1121520015294005401),(1580,16711983320),(1581,8634112112688173015079),(1582,1441280530733006896),(1583,423374103261937712),(1584,136355549028417),(1585,1630365194696540207),(1586,9150688561780017922200),(1587,14942313113000029519938),(1588,96718530118121073832067097),(1589,129207314800721),(1590,11806713414681264357408),(1591,19940793260981850140194676532354359330),(1592,15200626082324945575984),(1593,15052993577442286829634),(1594,828762948831068275),(1595,517250467822198011039931822523385060327458),(1596,1012671526310939515397167570978),(1597,7708226811946639649682388093968432),(1599,986404330764066983),(1600,120410483581067),(1601,117660025798680),(1602,27717009502),(1603,1121530462734844057),(1604,1085497267669303441),(1605,72846488508411774398808080),(1606,72846082630481661670375440),(1607,175933739245624),(1608,123709555335313),(1609,68917073725759463754014865),(1610,8412728726287990104209),(1611,8412728714190879137937),(1612,15053083660431359901748),(1613,2698718238612795514454290430325839332421074976),(1615,117659556765782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400952,get4 s2400952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bec03b809d1151 0x1f1c05b80bd0e3e 0x31f64c887ad012a 0x2845e489ff10dd) (w 0x1f1c03b88a9006a 0x295c37d4c9d8336 0x83c2fe88d1193a 0x31f43fd8a510dae)) (q (w 0x66c3ca81651322 0x1eb410e8599012a 0x26466428606812b 0x5a2528c31d17f9) (w 0xfda0b4c12701da 0x5944964a57882e 0x2cd629d8b3498fb 0x32760b2877d10d5))) (q (q (w 0x2c72587c165161d 0x25ac1234ca195ee 0x328e617880692d7 0x181a652c21b18f9) (w 0x117c3be4c9d993a 0x267e0b2899e994f 0x117422f83e3175d 0x32ae4cf88069953)) (q (w 0x28a656c1a310dd 0x5945124caf9702 0x181c43c899e9963 0x296e52d851c9967) (w 0x21ca65ac59b1711 0x2a3265bc165082e 0x28e265cc53b075e 0x303c54885730716)))) (q (q (q (w 0x1ffc402891b1776 0x2bca48dc8010f8e 0x108430a4a3982fa 0x1aec1e383c308ce) (w 0x18562cc89cf1356 0x26ae05b80bd1495 0x15d440385250c2a 0x185640187fd0f8a)) (q (w 0x594525c0f503a5 0x87426586149977 0x200a30ac1650ff6 0x16dc30a895992b2) (w 0x16442fa821d1976 0x23ec3be81650b32 0x2543bc87ad1012 0x1dc49146158f2a))) (q (q (w 0xcec37d84bf0612 0x5c436b81e7189e 0x8745798adf0492 0x5942cc85910c22) (w 0x248c0be88049247 0x12d2491c9ab15e6 0x1fe424786990546 0x155c291857708d6)) (q (w 0x68c0b084e08547 0x175c33782a3100e 0x5cc0f08aa30b5e 0x1ff4579824902ee) (w 0x184407a821d0e92 0x166435f86650b22 0x68443742a382ca 0x4a402785ab0b4e))))) (q (q (q (q (w 0x58c0f281e1025a 0x1d243fe87c518be 0x16442f280f5043a 0x32ea62fc1650b32) (w 0x16442fa8c5f0486 0xa8a62fc1650b32 0x1f9c62f8af302fa 0x256440084cb1246)) (q (w 0x16642c885b7043a 0x184457f42a382ca 0xa7425a49238b22 0x246a25ac48f0926) (w 0x9240b8817d03be 0x1644308821d15e6 0x19624acc1650b32 0x26ac4ac4aff82fa))) (q (q (w 0x1fec30a82a3090e 0x2543bc87950efa 0x2e2c23042a38f5a 0x201436b8349144e) (w 0x1ffc0b8817d02f6 0x59465146158f8e 0x196430388ef0aea 0x1eb447d82a30c2a)) (q (w 0x25663ca80950ef2 0x17860b285e10cb1 0x251c5c5c2f704e9 0x2c7423089478a3a) (w 0x317e36b8349144e 0x20142f0817102f6 0x1f1c3ff80f5115a 0x181a2f0c803025e)))) (q (q (q (w 0x17e60b286590bf2 0x2e2c58e48ad843a 0x2ccc1a4851d144e 0x5f40bd88050dae) (w 0x178440088ad02e2 0x1ffc47d89591006 0xa8c3bc87950f8e 0x8422f0c0950f5a)) (q (w 0x256610e88fb82ca 0x181c43c85751955 0x2e2e10e87950cb2 0x77c0f38c570df5) (w 0x1f1c30a8b8b1947 0xbe40334b8b8f2a 0xd24230845f13b6 0x5f40bd88050dae))) (q (q (w 0x32ae3e387ff02e2 0x200c6558ca31159 0x1eb415185e11716 0x2543bc87950f8e) (w 0x7ac07781ce812b 0x14641d78aaa8547 0x161420784e71366 0x21e443086ab0666)) (q (w 0xcdc0b2820d0bfa 0x17f6235848e8bc3 0x4b407980ef00e1 0x17dc18348ad8252) (w 0x2e2e2ba88029557 0x127e0b2812f093d 0x11824cbc165132d 0x10c421985eb13b6)))))) (q (q (q (q (q (w 0x10cc4ed4ca39722 0x1fe265ec45f08c2 0xd242304cbf8af2 0x119c2a0852c9983) (w 0x58a2a0c65d01ae 0x5941094cc38252 0x33161a4845e8427 0x251a2e5c5cb13fd)) (q (w 0x240c10749478712 0x331e0938aa49207 0x21ac3038c691905 0x1fec2d2877d02ca) (w 0x31a64048095043a 0x31c2664c46d1425 0x1e404a4c7190d6 0x240426782109997))) (q (q (w 0x181c304887911aa 0x64428e4ccd82ca 0xc3418c84e70dae 0x262422a8589100a) (w 0x183c46486091202 0x7f40ff874a999f 0x98431e83cc99a3 0x147c27e8b3084c3)) (q (w 0xd045df43cd8a3a 0x2f9c60943cd879a 0x18f62738a5a89fb 0x62c3078a551192) (w 0x80466882490df6 0x1df404a816503be 0x31a410e87fb0b4a 0x1d2c1d78adc94ab)))) (q (q (q (w 0x5c40c5818f10f6 0x14e252dc09502ca 0x15340ed8b31874e 0x5ac099874b0bb6) (w 0x296c0b68bb903b7 0x15d433e8a551826 0x1fe420a8a350f8e 0x1df43fd80950aee)) (q (w 0x4bc10645db98d2 0x3540da867b14ab 0x161c16f8379050a 0xa7c43c89010b12) (w 0x233443d86070c12 0x8742d28165118e 0x18f42c440d5882a 0x182430789011192))) (q (q (w 0x1d2c0d48a7a836b 0x147428f84fb0982 0x161c544861c85bf 0x9d432783711202) (w 0xc341a0834708aa 0x66c4d243418b4a 0x162453d812f0d6e 0xb7c27384c11006)) (q (w 0xd040ef851d0a3e 0x5cc36b81b50492 0x3540b8817b02ee 0x105451a85db0ef2) (w 0x1ff43e285770ff2 0x5943e387490ffe 0x8743fd85a50efa 0x2542918c690aae))))) (q (q (q (q (w 0x1df457940d58a06 0xb7e05e8c82836b 0x35604a87fb01aa 0x182448086031715) (w 0x5ac099874a8683 0x30740b68c1301f2 0x9245a381df02e2 0x16940b287c70682)) (q (w 0x105406a8805043a 0x25463485770ff2 0x28e43bc43418ff6 0x354402877d0682) (w 0x77c04e8c1281ab 0x1fec16f80d48683 0x1df458740d5812a 0xb7e10e87fb0b4a))) (q (q (w 0x176e3fd85a51939 0x18762d28a9b1245 0x12d414e8c670cd9 0x30042328881091e) (w 0x1afc35586650c3a 0x77c087891b10d6 0xb7c2ed8249168e 0x334427e45db9006)) (q (w 0x31a43e382df11ca 0x77c56c42df812a 0x1fec2d2877d02ca 0xb7c2ed463d843a) (w 0x5943fe87c50a06 0x8743fd85a50efa 0x3544038c690aae 0x62460642df8ef2)))) (q (q (q (w 0x115436b871f061a 0x24044648a1906ce 0x1824307887911aa 0x77c66882490c0e) (w 0x16943be809502ca 0x3544038c69043a 0x309a2edc7fb082a 0xc343f3830705a2)) (q (w 0x1df446388cd199e 0x1fe420a821d0b4a 0x183e3fd80950af2 0x5c40b68bc312c9) (w 0x1fe420a85db0c1e 0x16943be81650af2 0x254634821d0ff6 0x176e16f88050ef2))) (q (q (w 0x16943be816518e1 0x20142ed88030ff6 0x11942e9460f85be 0x5ac07f81271002) (w 0x200c307817102da 0x1de416f88050bb6 0x354403877d012a 0x121c625849e81ab)) (q (w 0x6d40b88bb91236 0x16943be88050c7a 0x254634821d0ff6 0x18720dac80302ba) (w 0x16940b2886b0d56 0x15e43fc8415043a 0x6d4634877d0ff6 0x1df406a8a3901aa))))))) (q (q (q (q (q (q (w 0x1fec3d689ab0f5a 0x48e0918a8281ab 0x231c303887911f5 0xd1c28f41b5825e) (w 0x5f463e42df8972 0x12e60b285e2868f 0x327a2edc1f91905 0x178e3d68af302e2)) (q (w 0x2d1c307c171121d 0x1eb466389288c3b 0xfc42e5463d812a 0x103c06a8cbf07e3) (w 0x87430489010666 0x15d440388090f5a 0x176e2ed82488b97 0x8742cc81650b96))) (q (q (w 0x172e04a88090f5a 0x21841998bab10d1 0x193e304860b1202 0x14942e588050bb6) (w 0x3540b28575100e 0x20243d6821d0b32 0x19b640085e3012a 0x27fc19b87430d99)) (q (w 0x157a33dc7ff0aee 0x12ac2ec848d0536 0x1ac0cf8b1709de 0x10c199858506ea) (w 0x1a2c480886111be 0x1824305885912a2 0x176c021c4650c0e 0x1f1433d88070a4a)))) (q (q (q (w 0x3540b287490ffa 0x20243d6821d0b32 0x200c40085e3012a 0x5c45db45d98cda) (w 0x49c306816b1292 0x1bec0fc89850492 0x8742cc816500f2 0x201427480950f5a)) (q (w 0x200433688030bb2 0x17663bc85e31012 0x1bec49481f91585 0x176404a87ad00f2) (w 0x176640487790bc6 0x4bc0af82fd091d 0x139c252858511f6 0x1b5c1a4851d0a3e))) (q (q (w 0x5dc0b98665100a 0x16dc0b8817d02f6 0x164457986bf0d56 0x1d243fe880110d6) (w 0x8742cc80d502ca 0x322a17ec8090f5a 0x139c0da817102f6 0x1eb410e859901aa)) (q (w 0x1aac63b8bc6836b 0x21e40bb81730cea 0x5941088aa50bfe 0x6d4097821d0b32) (w 0x200c1a38805036b 0x16643a487fd0aea 0x121c40487ad043a 0x161217ec5d905fa))))) (q (q (q (q (w 0x1aac0b8817b191a 0x28e4402886b15e6 0x3540b282fd0a4a 0x20243d6821d0b32) (w 0x1a145da42fd8bb2 0x20140be84e9168e 0x3543d688010cf6 0x200c17e85d91012)) (q (w 0x1ff40da43478aea 0x2a920dac7ad0e92 0x121c0da880502fa 0x15d4401812f068e) (w 0x6d62ec88090f5a 0x20140be864f168d 0x87406a88010b96 0x201c17e85d90f5a))) (q (q (w 0xd1e40481b50a4a 0x18541ff840f07e1 0x5942bc85990ff2 0x201c3d6821d01aa) (w 0x1394180888887e3 0x118c09389b908be 0x27fc1f9852b0422 0xffc20787ff0ff2)) (q (w 0x1a2c43c81651012 0x24042c284e70c0e 0x166410e8b470c12 0xfc4402817d0af2) (w 0x17643d680d5068e 0x6d4292880705fa 0x5c462f42119012 0x1acc5a38adf100a)))) (q (q (q (w 0x1ff43e284650086 0x16643e387490ffe 0x32044624043843a 0x77c0cd81dd0206) (w 0x59419b8c9b0bc2 0x1eb410e859901aa 0x23b21a3c095100e 0x15ec1a387e70106)) (q (w 0x200c0218801025e 0x6d440385250422 0x35440485d905fa 0x2d1a021c0950f5a) (w 0x20140be84e91562 0x149410888030086 0x166440485d9036a 0x137a021c7ad043a))) (q (q (w 0x178c2bc89ff184a 0x257431e41b5812a 0x6d604a81b501fe 0x1eb406a8cab15e5) (w 0x8460da87790086 0x18842dd80470075 0x14a41fd8a3b0586 0x694173802d029a)) (q (w 0x2a455285870b12 0x328c38f841d14d6 0x21e446a85c71202 0x32ac5a386070c12) (w 0x15e43fc89ff07ba 0x1d243ff8575100e 0x166406a81650f8e 0x132c02187ad043a)))))) (q (q (q (q (q (w 0xb610881b50ef2 0xd7a01dc4e91009 0x61c4e540478c5e 0xcf419f88050dae) (w 0x32f422e830d13b6 0x2524207841d0e3e 0x1f1c3ff860d199a 0x76a054c21d0b32)) (q (w 0x19f40b68c1301f2 0x92430e817103be 0x1f1c2bd80a9168e 0x8742cc80d502ca) (w 0x200c04a80430f5a 0x2a92054c7f9005a 0x5363bc812f1956 0x10c06a87ad0152))) (q (q (w 0x2642054c02d1006 0x6d63d681a58b32 0x14ec458803b0b09 0x12942b9856d13b6) (w 0x1afc3558665091e 0x5b42328c8501da 0x18740b881df1002 0x201c0da8b470492)) (q (w 0x1f1c3ff87790aee 0x8742cc80d502ca 0x200c04a80430f5a 0x2ef201dc0a9005a) (w 0x246c28e846509ce 0x1b5c0ef88050692 0x2b7c124817102fa 0x59440381a5168e)))) (q (q (q (w 0x1eb410e859901aa 0x15dc01688030086 0x69a01dc0a90076 0x94053858706fe) (w 0x21e42e38901041e 0x10740b286070c12 0x5ac0198c26804b 0x2d1c124817103be)) (q (w 0x1bec291871f004a 0x27fc03c857b1946 0x5943e387ff0ff2 0x8742cc80d50392) (w 0xec01685570f5a 0x2df2012c0950086 0x9404a803b8142 0x10c0168803029a))) (q (q (w 0x2682012c0d50f5a 0x3e43c0402d857e 0x29e2db88fa8087 0x276c64940a9825e) (w 0x117206acab9197a 0x276a0a6c33f13b6 0x53422f41a5867e 0x10c44f88cbc829b)) (q (w 0x6d65fc860c834f 0x2df20edc345117d 0x1bec057871f013a 0x943d680951996) (w 0x846548851a804b 0x2062161c6990f5d 0x6240b542e7882a 0x21ac303820885fb))))) (q (q (q (q (w 0x105418c87e8868f 0x25e21afc45308ae 0x6e4378437f882a 0x271437941b99306) (w 0x270436843dd9306 0xfce0be892c87e3 0xfee0758009142d 0x1b3a1ffc31710e9)) (q (w 0x5ec28dc6e703d2 0x1b62292c24b0492 0x22ac3ec452b882a 0x1e022ddc2550f92) (w 0xa641d145c781f6 0x176625b85728b97 0x176e12f82590935 0x21cc32082d907f1))) (q (q (w 0x311216cc413149a 0x261c42445e1800a 0x1c12c81048bc7 0xa84142410584be) (w 0x167c0be8ac48bff 0xfce2d183f28c1b 0x185605b80bf0d91 0x124a30ec0f517fd)) (q (w 0x13a43f9462f84fa 0x7a4610463d8fe2 0x14325464f9592 0x2dc497466d8012) (w 0x2400286188cf7 0x68c1ab85308d0b 0x19ee2d2867a8d17 0x20343a687c910f9)))) (q (q (q (w 0x1b3604e86548d67 0x204a00cc1190031 0x15346074119882a 0x1d260cd89968daf) (w 0xe8a3bcc35312dd 0x160a13dc3a104f6 0x5441fd474f8e9e 0x1f9e097884882a3)) (q (w 0x1fe642486870e61 0x180a3fdc12f1089 0x2f43dd47ff8d56 0x20cc34248598e12) (w 0x1be41e587f68d0b 0x1b9c1e586c690fb 0x114c22a887d0632 0x178636e85e09157))) (q (q (w 0x1c72458c4230e61 0x108c39648cd8846 0x23b620a88aa91cb 0x1c7248dc3bb0e09) (w 0x1bf2491c6f90162 0x2c4396492f882a 0x248e49186b90e12 0x16224a8c3f91739)) (q (w 0x2ba435f495d8c7a 0xd7a4b2c875061a 0x22ac476852b160e 0x14ae097852e86bf) (w 0x2ab45858c7f11b9 0x2a543ac8889179e 0x1324243828b14de 0x171e07085c69157)))))))) (q (q (q (q (q (q (q (w 0x33246ec4810935 0x23b600480eb000a 0x222a4b7c4a71105 0x222e14589cd04b6) (w 0x1e024bcc4a70fdd 0x29ea3c0c9451532 0xebc5244987835a 0x265e2748a529323)) (q (w 0x3ee07d81210939 0x182090c7270cd9 0x108c5f7466d8062 0x1c241dd88049343) (w 0x26ae3018814934b 0x270637483bb0e3d 0x2e124e2c08317a5 0x2892081cbd30206))) (q (q (w 0xd42d449239246 0x19c1588028942f 0x59444142b180c2 0x184c3b68619094e) (w 0x28ee0b286989433 0x2926373804b0fed 0xada202c2eb0809 0x5744294125824a)) (q (w 0x1a0603d8680856f 0x83a429c07912d1 0x594106420f82ca 0x25a60b28a6a841b) (w 0x2df252dc26d1665 0x11145ca4a6b8016 0x295e21e8a569507 0x2fa23aec2710eb9)))) (q (q (q (w 0x16545944a8984c6 0x11062208a469523 0x822523c59b176d 0x300c4a14209846a) (w 0x2a661368b489287 0x1c4a43dc16510f5 0x11ec27b471382ca 0x22b606488ac89ef)) (q (w 0x2b12306c23b0c19 0x32403842338466 0xf3607383cc80e3 0xd9a1bfc59706fd) (w 0x165c512436782ca 0x84660182109537 0x2c9a13dc44304f5 0x9943ae44438b46))) (q (q (w 0x2a261368a888ebb 0x1102558c165185d 0x8ec15144418b3a 0x2aa62228aa88547) (w 0x2a6252ac16514a9 0x167c1194a99855a 0x167e2ca86a68467 0xf32353cc03128d)) (q (w 0x10f41bf43cd8326 0xd2e135834a86ff 0x2f7a21ec083019d 0x13a4410494780f2) (w 0x2b162db86869587 0x1c8c564c09d0ea5 0x118451383ee95b3 0x2c2e04e810295d3))))) (q (q (q (q (w 0x372587cbd11431 0x11741f782670142 0x11741f18b1c964f 0x16c62d88ae89653) (w 0xe8c4de827d1021 0x16c62d884609667 0x22cc45784771725 0x284a457c4e918c6)) (q (w 0x3ac0028009019a 0x200c1e087069167 0x2d2607f84c89007 0x200640083c10e09) (w 0x1db2263c4c71285 0x2df604189438142 0x311a193c3270bbd 0x1a143658561094e))) (q (q (w 0x2e2e0978048970b 0x1c8a190c321064d 0x66c29c43279486 0x2ea442884609487) (w 0x3840214b9387aa 0x1d9657787648087 0x2a545b9811b1155 0x22ae1458a648237)) (q (w 0x9d2532c41d1831 0x15e4214842b14b6 0x235e46b8aa8952b 0x2dce46c81f90dd9) (w 0x2c3a05dc0bb0da1 0x12f44914b0f96e6 0x18e404e8b9b006a 0x2f7c43588970c9a)))) (q (q (q (w 0x59458780a10892 0x253a25ec087004a 0x5ac5d9830702b6 0x12f2491c13705a2) (w 0x27439644bd80f2 0x2e5601b8306961f 0x319c1138ac71259 0x23ea5cdca2518e6)) (q (w 0xf403341438286 0x2eae39e8b6c807b 0x1bca05dc0bb0de5 0x27438b80790162) (w 0x27403c86e8976f 0x2f403c86ec977b 0x2dc05e86e8977f 0x2ede03c8bb7013a))) (q (q (w 0x1ee43d784710f55 0x2f0e03c870888e3 0xc8c1b981b117f9 0x92451282d910de) (w 0x105c33d8cb714ae 0x191c43586070436 0x1cc216cc165112e 0x1dac40c82d9013a)) (q (w 0x1efc05088390fc6 0x12f43b684bd109a 0x295e04e876c86e7 0x1efc1b980b70e62) (w 0x9f43fa4373897a 0xd1e11a8346897b 0x2f3e06480cb0a61 0x26f41d184bd1081)))))) (q (q (q (q (q (w 0x28f651e87aa897b 0x2f9e06380c90425 0x1a625f4c18f1845 0x5242554bef8772) (w 0x2bcc540855f0b0a 0x181c20f853d043a 0xb7443586ab0d36 0x2fe60b28875144a)) (q (w 0x18e459989650fd1 0xee440b8165112e 0x172c5cd4965804a 0x21d45798a8102ee) (w 0x18e443586070772 0x20343e48165112e 0xa6424845cb8e9a 0x1d343e484ab0d66))) (q (q (w 0x60401e86d88d67 0xc340b680ed0d66 0x9240fb860102e2 0x2534210841f1502) (w 0x21d457986070cca 0x112443586bf144a 0x172c61d821d02ca 0x20443d780250772)) (q (w 0x172e50d87aa807b 0x2fe2359c4230e2d 0x236412786130186 0xea127c0a10c2e) (w 0xee2bd824f0772 0x5940128bef12c9 0xee01d8579010e 0x94127c3b91475)))) (q (q (q (w 0xea01ec087007a 0x1b1a01dc03d0aee 0x236201ec0bf017a 0xee01d8bb7177e) (w 0x1a7a4b2c33b151d 0x1b4234fc7ab08ca 0x2d630a8717016a 0x2d5a1adc35b0ef1)) (q (w 0x26c43be46158006 0x26c616389da8ef3 0xe5e1cb839b0d19 0x1fba1cdc0fd037d) (w 0x1fca346c811088a 0x1b6250dc815088a 0x11144714b57888a 0x28432d48e3973e))) (q (q (w 0x20c50b84de9737 0xc0a5cfc9ff09bf 0x1df41b183ab0bd6 0x129c0fc8af4976f) (w 0x153e0d4854e95eb 0x2bd62c7858b15e9 0x2e7a5dfc54b14ed 0x31625cfc577010e)) (q (w 0x25245334bef87ae 0x21a415c86a3060e 0x13a42c583af12a6 0x96c1814869894e) (w 0x13a4341495384b2 0x129c2c5882f0c6e 0x97412c83ac8d07 0x13a442f88de94cf))))) (q (q (q (q (w 0x284502485f8b16 0x202422387f691bf 0x237e04188de9013 0x184c30b853d10d1) (w 0x21a630c876d0caa 0x3645e980790415 0xe7442f420b81ba 0x116c1cb8877061a)) (q (w 0x21a429e84a708ca 0x1db432a86130c2e 0x25fc3be8619118a 0xe765cf85790106) (w 0x129c2328397124d 0x185c29e84e90b06 0x23143b686550c26 0x20c050858b0c32))) (q (q (w 0xe742078b9f0af2 0xe7620185a8872f 0x21c46f8087072d 0x196c39e8b90872f) (w 0xe7405083970106 0xd321cbc0870106 0xe5c46f439d9532 0x21c26f8397810e)) (q (w 0x160c04389fe8b07 0x12043214397872e 0x12043ab45838d2a 0xacc32145a994c6) (w 0x276c18382cd0b06 0xc0c12d84031366 0x15e4531848100de 0x1df419b80831376)))) (q (q (q (w 0x1462181c4df072e 0xc0a1cbc4810906 0x237c4ff4303810e 0x23c2181c30309bf) (w 0x2c50246958452 0x1c7420e8a288eaf 0x21c181485f8fd2 0x1d6646e87588607)) (q (w 0xc1a434c25b1361 0x96444448778806 0x34c32d820b04c6 0x21de43b8ca6918b) (w 0x23763be80790b61 0x117c46e83e71865 0x1df443b88e708c2 0x11844c0875890ef))) (q (q (w 0xc0c2bb857908e6 0x1df4041887713fe 0x10ac214827509e2 0x280c4ff877d194e) (w 0x13c604188770eae 0x1d5c2788a9508bd 0x1df443b89ff1406 0x143a278c3030106)) (q (w 0xc6c36c475782fa 0x11143bd4877888a 0x2d5c36a47778eee 0x217e31e885e8ef7) (w 0x1c82278c08709e1 0x2bc246ec71d088a 0x21c26f48df8b1e 0x249e22e877c89bf))))))) (q (q (q (q (q (q (w 0x2f740ee8bc50939 0xf8c1f08b27035a 0xcdc043808313ea 0x137c19583310606) (w 0x1df4278857908e6 0x171a181c4df0e7a 0xc0c22e41238246 0x92181c4070efa)) (q (w 0x21c18184df8046 0x21c01243038aee 0xc0e181802309e3 0x19e62c7858b0cf1) (w 0x1a0e41586831065 0x1e8c3788af50f3d 0x7a4085497f8606 0x1f9413a498192be))) (q (q (w 0x26c61eb83d51076 0xfa42b181ed02fd 0x26ee3be858b075e 0x218a436c86d1561) (w 0xdec3674a0583f2 0xc6c53f437b8f26 0x1e8c3c987a10d9e 0x29fe61a800c94c7)) (q (w 0x1a562c788e30d29 0x2a56003800b13d9 0x27b2578c0b30d8d 0x15d434a4b27813a) (w 0xf644fc81ed075e 0x279418189f70efa 0x1df41ec89f9015e 0xc0c4e887928d2b)))) (q (q (q (w 0x2d5e222881293a3 0x2e7e50d863d09d2 0x2b8634e890115c1 0x1f025e2c58b0aca) (w 0x16ee2c7858b0b76 0x3145e2847d004d 0x17142c7802b03a6 0x162c2b286a50bea)) (q (w 0x11143a645c583da 0x170c480802710be 0x3b40e985f30bda 0x162c23c84a50942) (w 0x1a34013c8dd0b1e 0xebc1d485c5094e 0x2a544ec82d703da 0x16ec46e877d13ba))) (q (q (w 0x1286015877b1436 0x111443b86a91025 0x1a8c480894910be 0x286c2c585650d3a) (w 0x128404289ec8b87 0x2914301875e8943 0x17144318a1a8b8b 0x151c2a282f70b76)) (q (w 0x1824480858911e2 0x21842b28229081e 0x163c0578a2f0c16 0x42c4ec843311ba) (w 0x162c1d789dd152a 0x5fc20389e503da 0x329c4e8877d07b2 0x10cc46e810b0d2a))))) (q (q (q (q (w 0x1df44ee8a9513b2 0x1fc2203cca7080e 0x101c61c45bb96ae 0x171603d89f8880f) (w 0x281c2f6c9e308bd 0x27fc3be85f39406 0xf0437c4407880e 0x2bc05c86c88c17)) (q (w 0x11841d483088d2b 0x1182351c4070efa 0x101e203877d1556 0x1ba2202c405060d) (w 0x2e438446a995e2 0x239c203474d8dc6 0x1dc5cd47c18d46 0x1f04203827307de))) (q (q (w 0x1322203c6a31872 0x205a351c0cd01b2 0x1182222c7f5088a 0x101c4ff87c187aa) (w 0x101c48c88638efa 0x101c3be88bf0b62 0x31345ae45b190c6 0x1e2e18187a70f16)) (q (w 0x1f0620387c10ef9 0x2bd2431c18712ed 0x111c38e4877830e 0x111c3fa471f8e3e) (w 0x26ec4e84919900e 0x26ee136826904c6 0x26ea4e8c5770b61 0x274448c853d15c2)))) (q (q (q (w 0x26e4207842d0e3e 0x101c3be858b1872 0x1f063e088090b62 0x26e43e089a70b61) (w 0x101c3be8461054e 0x77c29d86ba880f 0x1e4a2d8c5730ad6 0x1aee1818795088e)) (q (w 0x1e5637c84470df5 0x3a407182051289 0x1e8434387148f83 0x26ee25b8b38934f) (w 0x12dc24e81151771 0x239c6194115987a 0x117c1f383d713fe 0x239e203877d08c2))) (q (q (w 0x11841f383d70be5 0x117a203c77d080e 0x239c203877d080a 0x239c44f8406880b) (w 0x290c4864405880a 0x5bc11180ed0932 0xc0c4fb80330af6 0xa4c1c78aa711ba)) (q (w 0x9d41c189ed075a 0x11644ff89df152a 0x101417889dd0efa 0x4bc4c2810a880f) (w 0xc0c4fb81ed0b76 0xd243bd80ad13ca 0x23744fc84050efa 0x239e2c78b7a8be7)))))) (q (q (q (q (q (w 0x2a5403d8aa70be5 0x1ddc4ee877d13fe 0x2d0c50d45f3880e 0x237420785bb0be6) (w 0x27743be8a95154e 0x2e4a2f9c4070eee 0x2bb404289ed013a 0x10143be89ff0be6)) (q (w 0x6d60da89088be7 0x21de202830d10ed 0x2e7c2868ac50d11 0x1ddc54684a51436) (w 0xe3c2038a9f0ad6 0x2a9c13a88dd0706 0x27742dd830d0b16 0xbc43be8459152a))) (q (q (w 0x101e4ff85f3080a 0xa942b585330759 0x101c5768689855e 0x10143be84590be6) (w 0x2cac3be440793fe 0x17ce54a89dd13fe 0x101418681870369 0x23740428b26836b)) (q (w 0x24365ac89fe8eef 0xc0c4fb83a9004d 0x1dec4ec82d7075e 0x27744ff83cf175e) (w 0xac3be8405152a 0x170c20e87c9121a 0x255434680a50942 0x7b418685bb075e)))) (q (q (q (w 0x2ebc50d830313ee 0x27fc203845d079e 0x1df42028a9513ba 0x17cc4f289ff0eee) (w 0x9e4ff85c5080e 0xea63be83d908b9 0xf5c5608363153d 0x16ee1eb845c8943)) (q (w 0x101c4ff877d004e 0x29bc1468bb6804f 0x1cf41988487155a 0xa36202877d08b2) (w 0x2cb40da8b6b0f45 0xe3c29c819b16c6 0xc0c2c585eb0706 0x1df4042873d066e))) (q (q (w 0x101e146867d080a 0x20ec53788771065 0x1df419b80b9080e 0xc0c04681b9080a) (w 0x14e41148b5a880f 0xe0c1c786950d92 0x1b3c36e85eb154e 0x1df419883390606)) (q (w 0x20f22e1c73d080a 0x101c424884510ee 0x1df419b85c30172 0xa36146867d080a) (w 0x101e1c1838f0a71 0x42a2e1c09d11d1 0xa362bd8027051a 0xa36146807b02fd))))) (q (q (q (q (w 0x101419589d9124d 0x9c146873d0efa 0x7b453989548b8b 0x1e74537882f1066) (w 0xc3418185c51076 0x10143be8027066e 0x1c0c4ec45c5851a 0xcac2e283a908ba)) (q (w 0x9c39e877d080a 0x8c1818095051a 0x1716553845c851b 0xe0c1c78aad14ed) (w 0x17ac22e83d718b2 0xcc42f9c73d18b2 0xf5c0138405066e 0x9e26f877d051a))) (q (q (w 0x278c595428d8aee 0x137e202877d0686 0x1862346c0b311cd 0x137e26f80a1010a) (w 0x343bbc0b911bd 0xebc340853d0692 0x299c3f287e10fba 0xa3426f80070016)) (q (w 0x137e01384050efa 0x103c216868d0e4d 0x1ddc381468d8efa 0x1a3422e83a9075e) (w 0x15dc1a486370dba 0x39c41d88330c9e 0x1df426f80e901c6 0x137e01384050606)))) (q (q (q (w 0x14f40d181ed12e9 0x1f8439c83af0d02 0x1c0058a670fca 0x18de181858f0b16) (w 0x278c20082a50759 0x1006202877d08b2 0x42a346c0a10c31 0x6d438544df89be)) (q (w 0x16123bdc6e5108e 0x158c34e8901043a 0x1a76274858b0a7a 0x1a7437381b50e19) (w 0x1dda34ec3030372 0x212438386e10a7a 0xf3c5d7877b0d3a 0xea422e81b9075e))) (q (q (w 0xc0c3be86370802 0xa3426f8027080a 0xea62fa8ab0851b 0x1db2200c86d0ac5) (w 0xa3408544df810a 0x284042865a851b 0x278a146c027051a 0x10143be83310e7a)) (q (w 0x278c4288a988ac7 0xf5c5338c59080a 0xa341eb845d0efa 0x218a146c0270efa) (w 0x25e454246378452 0x25424d853d088e 0xc0c2bb84731232 0x13a44f182a5055e))))))))) (q (q (q (q (q (q (q (q (w 0x281c50189f1141e 0x1df41468a090852 0x1014186840f004e 0x9d2223c28d1012) (w 0x111a32dc8330fba 0x18dc08547778e7a 0x20bc36e87270c6f 0x103c186877711b6)) (q (w 0xcc432d8339085a 0x9c2148447066e 0x111e20282f10efa 0x15dc48c89810129) (w 0xa3435d80270606 0x1c223bbc28d1012 0x212c1f4895f03da 0x20cc19585770ef2))) (q (q (w 0x1df419b87a30fba 0x20140138303080a 0x1ddc19b884d051a 0x1dea3bcc77d080a) (w 0x1df43bb833912be 0xa3404a8779080a 0x2fea3bdc1e90606 0x1a0c4fa89670332)) (q (w 0xfa407180e70902 0xcdc195830d0606 0x10143bb83310672 0xf8c1d7857708e6) (w 0x9c223877d08ba 0x1a0e39e877687c7 0x9c2bb83e30ef5 0x42a1f1c10b0d06)))) (q (q (q (w 0x1e9434ec3e90d3a 0xc0c1f1879d0f42 0x10143bb83390656 0xebc01385770ef2) (w 0x1a0c223877d08ba 0x212434e884e87c7 0xce419583e31076 0x15dc3bc84050eee)) (q (w 0x1df422e83af004e 0x282a1f1c683088e 0x19e405c845d034a 0x24644f181e7043a) (w 0xa3450386bb0f2a 0x15dc54c83030f82 0x10143be83e3004e 0x1ce40f381b4834b))) (q (q (w 0x1f6c3ee86f7001a 0x158c5c880070016 0x1f040d283370672 0xf8c01384050606) (w 0x31642b141a58efa 0x1df422c83e3004e 0x69408541b5880a 0x283c31b8a0a834b)) (q (w 0x280c38f89f1175e 0x10141868a071412 0x10b4214840f051a 0x6941f183eb08ba) (w 0x11740da80270efa 0x1df40d283e307d6 0x1ada0d2c575004f 0x88c22283330752))))) (q (q (q (q (w 0x27dc20788dd034a 0x69457641b58606 0x27940f681b5154e 0x27fc4ee8a9513ee) (w 0x15e4202877d0606 0x240a0dac17f004e 0x2a9c49088dd0446 0x2cf457681a313f6)) (q (w 0x2a544fb81a5088a 0xc0c2c789ff13ba 0x15e4202877d08b2 0x10020dac027036a) (w 0x11144718927075e 0x162c4f281ed034a 0xc0c4fb89f9036a 0x6d43be89ff0b76))) (q (q (w 0x6d42bc8026836b 0x20a43ea8070836b 0x2dbc07a80f301de 0xa362c5869511e6) (w 0x1a54146897f0f15 0xadc085813f0372 0x248c5d984db129e 0xc0405180330056)) (q (w 0x2a9c1c18aad075a 0x9c186858b0bd6 0xcc419c83370656 0xc0c01180950e7a) (w 0x10143be8459036a 0x170c5d1413f82fe 0x1164042813f04e6 0x10143be83310656)))) (q (q (q (w 0xc0c01180950e7a 0x2424085413f836a 0x46c5c286a50c22 0x1e7438186dd03da) (w 0x3a423f80e301ce 0xf3c4ec89b10cb6 0x162c39e813f08ba 0xcc419c83370656)) (q (w 0x694202877d036a 0x42e1818023012a 0x25408583d70be5 0xcc419b83030046) (w 0x15e4202877d036a 0xc0c04a807b004e 0x42c2bc80228217 0x178c5524023804e))) (q (q (w 0x25dc34240278466 0xd0c1a2821d136a 0x2db406e80db0caa 0xc3404288e901b2) (w 0xbc420780a30862 0x4fe48a824c8217 0x21e40e689690e29 0x66c09f860711de)) (q (w 0x5bc00480ed038e 0x8b401988b7133a 0xdea09fc231013a 0x8c1a4813f004e) (w 0x4bc10e8712804f 0x1b5437086d9057e 0x5c40b5801302f6 0x1a54354413f8046)))))) (q (q (q (q (q (w 0xd2409f802702ff 0x8c4019809d081e 0x12e2013c1b9040e 0x4c0be889b0ff6) (w 0x3184118817102d6 0x8744b5413f8046 0x318409f8a10834b 0x21c11881b9004e)) (q (w 0x2f0403d82730722 0x42c04e80331746 0x9e01184610aea 0x8b40e382230e91) (w 0x3b438b82070f1a 0x22dc4ce816f0012 0x21aa085c033013a 0x20b4456413f8046))) (q (q (w 0x234409781d30fb2 0x8c35f84b910de 0x292458a8593036b 0x16b402383f6838f) (w 0x25440798253173a 0x234432081a103a6 0x2f9c35f8a4d1132 0x17ec4d340478046)) (q (w 0xd242078a4d008e 0x88c39840478046 0xd240e380470b26 0x274015810b0026) (w 0x1e32023c02302ca 0x11e023810b87ba 0x1ee43dd822312ed 0x71e0b581710e2e)))) (q (q (q (w 0x21244268b430e61 0x1c545a187a2839b 0x1c6403842078f42 0x3bc11182210e4a) (w 0x23440da889903a6 0x6d601181650d7e 0x1c1c3848b430dd1 0x217c02781b503da)) (q (w 0x81c2c9813f0d56 0x11c0e38013039a 0xdc41c8808702ca 0x2e8c5e0807b04e6) (w 0x279c015809d0066 0x148c2078395004e 0x8c230830d0aea 0xeb424a80d0804f))) (q (q (w 0xe0c2508bbf0ad6 0x1a2455382751782 0x1184178802718b2 0x22a40698406804f) (w 0x1eac2c98a40808f 0x8dc3df87af0f72 0x166412440d18046 0x23ec43c8607036b)) (q (w 0x7364d58812838f 0x1eac2748595147d 0x1eec38b87af0f72 0x165442642078046) (w 0x260c12442318b26 0xa36118821d14c6 0x139c3088c8f0a39 0x8741fa85b90c92))))) (q (q (q (q (w 0x2b6c32c43018046 0xc0e10e86070d56 0x1bcc3d883cb1105 0xdee011810b0f7e) (w 0x6e4181c86b0605 0x21c1bdc07b06f6 0x28dc2528165081e 0x9c1178575072e)) (q (w 0x26bc0df43a98046 0xf8e0728195013a 0x14741f180870595 0x14cc21a856f05ee) (w 0x2afc26082a90706 0x28dc01384370752 0x1a02165c575072e 0x1eac3fb821d1196))) (q (q (w 0xea601181650fd6 0x8c48e816506f5 0x14aa1bdc4a5010e 0x8c0b287f117e2) (w 0x180415f830087c7 0x30ec1f188d90caa 0x77c28e8ad502e2 0xf342b782f70276)) (q (w 0xe0c2998087086a 0xdec55f82a9069e 0x28dc165809d045e 0x10dc2ba840f072e) (w 0xb2e0118085004e 0xbc421a809d008d 0x9c21b80850596 0x235452f8a82808f)))) (q (q (q (w 0xb2e01182bf0c46 0x1ffa180c09d11b1 0x195418b821d0596 0x180430c88d90ea6) (w 0x103c042809d0e8e 0x9c02384370aea 0x11e0b28b44804f 0x133a165c09d0c01)) (q (w 0x181c30488d51202 0x1be40fc81c7008e 0xf6410e85990fee 0x1fc43f487ab07ae) (w 0x8c0b2840f0fd6 0xdee46a8aa8838f 0x3441f1c02315e5 0xf5c3538171010e))) (q (q (w 0x9c2ba840f08b2 0x2d1c1bd86068803 0x1ec417886a702e2 0xe242078401086a) (w 0x10062ba8027038e 0x5c411980870f2d 0x11641eb86a71032 0x9c200880b0f5e)) (q (w 0xbdc50242338046 0xf644ec88490e0e 0x20bc3dc845907ae 0x8cc1d785751042) (w 0xa32119c02702ca 0x2aa43248611010e 0xf8c0b8806702ca 0x103c21d820705f2))))))) (q (q (q (q (q (q (w 0x10064698046851b 0x13a40fc821d0b12 0x196c4d887b50e06 0x24541468433154e) (w 0xf5c22c8389081e 0x28a2146c3d507b2 0x13a40fc87210802 0x206437e8aa7122a)) (q (w 0xa3440788150f5e 0xf541ec83d7081e 0x7e43308046851b 0x1ee44248707122a) (w 0x9c1eb83d9051a 0xa36011857502ca 0x1844023808711e9 0x208c10e86030d6e))) (q (q (w 0xa34410822f0f62 0x15d401381c7081e 0x2bc38e41c78466 0xf641ea8aa70df2) (w 0x8ce3f587ed0f56 0x8c0b289150605 0x1006057872a851b 0x6e414644058e0e)) (q (w 0xf5c1ec808701a2 0x9c2ba840f08b2 0x21c47a830281a3 0x10d411787b105e2) (w 0x5941c4840f01a2 0x1da2068c023004e 0x594554828d8046 0x2bc390430398c2)))) (q (q (q (w 0xc0e18184298dfa 0xc0c21986ad0cb5 0x5941c4840f043a 0xf5c63083d507b2) (w 0x1ed455343038046 0x2a9c2004445840e 0x1114181882f0e0e 0x1aaa181c3d907aa)) (q (w 0x8741bdc60306f6 0x202c41087b11046 0x15d420780d10606 0x34601381c70466) (w 0x71e01182230e25 0x191c5544233857e 0x16540b28a408607 0xf7c1d444018046))) (q (q (w 0x21ec05e809d0df2 0x11241d787e90f56 0x5944c843a982e2 0x1eba222c0230b2e) (w 0x2f4383444796ea 0x111c55484a18f72 0x111403d88970c8e 0x8c2cb8165081e)) (q (w 0x15d420786a70752 0x112421a82f1086e 0xea606880270712 0x114c05e809d0d01) (w 0x8744ae86b51192 0x111601185970f56 0x111e3d7821d0399 0x136e01183af1961))))) (q (q (q (q (w 0x216418b88d708a1 0x1ad2295c02300f6 0x2054223831715a2 0x1ec38344478046) (w 0x111c29587b9017a 0xea422283af09b6 0x10dc1d78575081e 0x3442cb80270892)) (q (w 0x3460118a9a804f 0x28621d4c1ed12f9 0x1ce40f683a90b52 0xf642c986f7010e) (w 0xebc0b2845907ae 0x99453384351362 0x98c12c82670016 0x15d4013825f000e))) (q (q (w 0x233c55340278046 0x10d609782328753 0xf437f80b90db5 0xbc417b89c8807b) (w 0x10de2608a7485e3 0x74a222c34508c1 0x2aa2078c1eb01e2 0x16ca223c4e90e9e)) (q (w 0x16643dd44db98b2 0x8c642452b8b2a 0x158e05386b68a67 0x162e14983831569) (w 0x208a2c7c02310e5 0x8c51c45a99586 0x16e6274802c8b67 0x16ee3f483171029)))) (q (q (q (w 0xfda2f1c2bf0c7d 0x17ce32083f78046 0xb7a250c4a11041 0x1ec37942df8322) (w 0x18de05986d88c47 0x1ec231fc17d048d 0x1eea05dc03d0176 0x8c49646619136)) (q (w 0x1a0e23185e28cf3 0x292a342c23518a5 0x16641f8468983da 0x1a962cc87ae8d3b) (w 0x1182354c005183d 0x8c50e46ad87b2 0x1aee04e86ec8d6b 0xe0e1c183890525))) (q (q (w 0x1c7e41f80f50f45 0x208a35fc0230d7d 0x22623a4c72d016e 0x262c4b4474f8046) (w 0x8c1cf476994ca 0x115e0118456873f 0xfe2229c02308a5 0x8c1fa43f98046)) (q (w 0x1156011845487eb 0xe8a228c02308a1 0x8c1d243a38046 0xe8601183a0874b) (w 0x229a1fec02307f9 0x8c17f47778046 0x1de60118a2485ff 0x29823bdc0231445)))))) (q (q (q (q (q (w 0x8c256477d8046 0x1e2e0118870895b 0x29322c8c0230b21 0x8c44b47958046) (w 0x1b0601186c08fab 0x84a162c0230589 0x8c1b342138046 0x1f660118abc86cf)) (q (w 0x194a3ffc0231469 0x8c30f46538046 0x4e01180128c3f 0x1382402c02310e9) (w 0x8c44844e18046 0x20b601188809013 0x2f2a42fc0231699 0x8c65248638046))) (q (q (w 0x21b6011888490d7 0x30ea438c02314a5 0x8c61548738046 0x21be011886e90eb) (w 0x310a389c0230e25 0x8c61f48778046 0x22060118c5090f7 0x133a2e9c0230ba5)) (q (w 0x8c24f44cf8046 0x167e011859e893f 0x12e2297c0230a5d 0x8c33d44b98046) (w 0x1836011860c8cf7 0x32b21f9c02307e5 0x8c4b748858046 0x225e01189969123)))) (q (q (q (w 0x286244cc0231665 0x8c1af489b8046 0x220e011888286bf 0x2302453c023149d) (w 0x8c01d48ad8046 0xd1e01183468077 0x12f2238c02308e1 0x8c1b944bd8046)) (q (w 0xffe01183fe86e7 0xb62460c0231295 0x8c58042d98046 0x303c25b87748047) (w 0x232e2cc87bc8eeb 0x12c469c16b0025 0x236e31c83a291af 0x21a246ec5990f59))) (q (q (w 0x21a619b8307072e 0x1eda46fc5990f19 0x11fc4f848e38b32 0x16643da48e784be) (w 0x23a62cc87a88f6b 0xc1a0e3c41d038d 0x23a458e48ef8c86 0x16643d548f38f6a)) (q (w 0x23ce57b88f291eb 0x1ee438b822314a9 0x71c1198a3c9207 0x21fc5928490838f) (w 0x4c2e58aa90c8a 0x1c5c0e38127025e 0x23d4471858d0f72 0x146425286a50aea))))) (q (q (q (q (w 0x232c2078aa7060e 0xbdc55783e70512 0x23cc3da88e913b6 0x71e61b859908c2) (w 0x15d433e8741080d 0x27c42a580390ade 0x23cc46581c708b2 0xe920e3c7b511d2)) (q (w 0xf9c467440784fa 0x1ed40e3845993c6 0x311a0e3c8f311d2 0x278c22d464584fa) (w 0x19242db89688e83 0x24260ef8c8691e7 0x24361e283c90c35 0x4a48cc1c30409))) (q (q (w 0x92c3428171121e 0x24863538460923b 0x19fc22a82e30a21 0x1152491c31d0c9a) (w 0x24a2493c30f0826 0x474021492d826e 0x7f45f18c0e9297 0x2556086816292a3)) (q (w 0x56e557815b1461 0x424aec4fb1775 0x27430b401192aa 0x1cbc4afc07712ab) (w 0x2f405b870b12cf 0x1f54464845092d7 0x185a4b7c59d0772 0x25ac3de497580ee)))) (q (q (q (w 0x25de13b83a292d7 0x162202fc05f0155 0x6743558545148a 0x1d3c09f88830f16) (w 0x4fc35540ab8b36 0x110a4bfc58912f3 0x164409f86110d56 0x26062cc8165043a)) (q (w 0x103c3b387df106a 0x2a9c544884b052e 0x1f8441b80b30e5e 0x26163de896b104a) (w 0xcc44c2839d109d 0x2a9c5448433117e 0x1f8441b80b30e5e 0x1b943de896b104a))) (q (q (w 0x7a41de80aa873b 0x60c12340ab9302 0x1524643869703be 0x161c29d80ab109e) (w 0x1ad430886ab06a2 0x21bc0ce8591027e 0x201c03c87a502ca 0x20d4050807b102e)) (q (w 0x25ac41287670fbe 0x1cbc1148599081e 0x2ae4ba87bd12be 0x213c0f480790f49) (w 0x212c1a4846107d6 0x1ef44b588250156 0x4fc3034351873a 0x1e2411a82470867)))))))) (q (q (q (q (q (q (q (w 0xd4428e81710322 0x1cbc1f4822905ee 0x212c1a48c9708c2 0x20dc2cc839d0156) (w 0x1ef44b588250fc2 0x1f8441b8ca88157 0x2ae055896b104a 0x2ac37280b312cd)) (q (w 0x49c25c40ab8f7a 0x5c430b801d02ce 0x9163de8241048a 0xd2466286a70751) (w 0x1e240be884b05ef 0x1f8441b8171048a 0x2e4372896b104a 0x2ac38580af0e5e))) (q (q (w 0x181c32c42458f7a 0x16640b2813f06a3 0x213c0fc839d8f7a 0x10c45d78cbd0c2f) (w 0x25ac41287e1106e 0x2bc39780b90dca 0x259e3de80ab0e16 0x259c22e89db0c2d)) (q (w 0x209455c87e1106e 0x1cbc05c86e512d6 0x1ef4055870b015e 0x2bc397809d048a) (w 0x2ae3de80ab0e16 0x84a122c23507e5 0x5142d743f3825e 0x259e01d87be8c2f)))) (q (q (q (w 0x128a4b5c6310745 0x3b45b2497581fe 0x26161ab86b49303 0x262e25b8afd1519) (w 0x18cc32086c507ed 0x1edc54988f511ee 0x2bf435284b706ae 0xf9c1d781c70af2)) (q (w 0xcf41eb88dd07c2 0x1ed448a88e913b6 0x23de2cc822f0a56 0x172a4c8c33d0611) (w 0xe7c13b89911376 0x1ed447489db075e 0x148c47b84730b32 0x71c1eb88dd06ae))) (q (q (w 0x264611789150a56 0xae415f83070f55 0x2644319864107ea 0x23a44ed833d0d8a) (w 0x23dc2cc87b90f6a 0x71c1eb88dd06ae 0xfd611789150a56 0xf9c1fa85ed0d49)) (q (w 0x1ed447489db067a 0xcf611789150a56 0xcf43da8b3d1365 0x245429581c70a46) (w 0x9dc48843f5845e 0x278c15c86a5081e 0x1ed44d988e9060e 0x8bc19b833d038e))))) (q (q (q (q (w 0x245446e83f5097e 0x8bc19b83090a56 0x118411743f58a56 0x16643dc45ed867a) (w 0x18962f986248d8b 0xfec0fe88670211 0x4c5d988b902da 0x189417f869d0572)) (q (w 0x10e428a856f0a2e 0xd24186858d167a 0x27c41c78aa7081e 0x148c59f88e304fa) (w 0xd5c1fa88f5067a 0x1ed447489e30d4a 0x71c46e85ed0686 0x42611789150a56))) (q (q (w 0x11721c7c5990da1 0x426117833d0212 0x9dc13e86c311c5 0x23d446e89150a56) (w 0xd2434e443987ea 0x17b41fa822f0a56 0x45c5aa86a88a2b 0x15442c685150026)) (q (w 0x27c448a833d0ad6 0x1ed4474852b0bda 0x76446f4625845e 0x17d40b680ed1346) (w 0x129428b848d0cd2 0x77c28a80130c4a 0x238c23284390b1a 0xd0c291847311d6)))) (q (q (q (w 0x1b1447483f50bda 0x245429581c70212 0x304c46f4515845e 0x4c1fd81a30266) (w 0x25cc296869d11ae 0x14ec2a8848d0cc6 0x15bc25284c10a2e 0x238c23285150ae6)) (q (w 0xcf42c6843911d6 0x27c41a183f511ea 0xd241c787b511d2 0x71c29184730bda) (w 0x1b1411789150a56 0x2cfc1c141098212 0x23a419b89f11656 0x148c0848b2f0f6a))) (q (q (w 0x245419e822f038e 0xcf411784610a56 0x1b60368a9c8213 0x1c4a0e3c003142d) (w 0x176a117c12f057e 0x52c0a1433d896e 0x42e0dc810a8287 0x18ca1c1cbaf08bd)) (q (w 0x1f1a1c7c3a50be6 0x176c54343f594ce 0x3221cc4b707f7 0x4fc58d45158016) (w 0x15461ab83f68a57 0x9222c6c3570749 0x4fc33f44338866 0x7e437c45ed8a26)))))) (q (q (q (q (q (w 0x2a1c152849a8be7 0x126e0c38510854b 0x1b0429589491149 0xbf609a82fc8c4b) (w 0x1612319c6390749 0x5f4295466392f2 0xfb61f687948cd3 0x19e234ec33b0a39)) (q (w 0x133436046a582f6 0x2a245538b28899b 0x1b1620a84528d87 0x65e07080e5032d) (w 0x1ed62b589190ae5 0x198a3e3c6750d81 0x2c62331c4e90b2a 0xcbc1838309058e))) (q (q (w 0x22962d1866890cf 0x1f5246ec11115cd 0xafc26648df8c56 0x238e20a858e899b) (w 0xff2238c93508e1 0x186a474c357057e 0x1e7a475c3b1076e 0x23d63d3859b132a)) (q (w 0x8e2350c8df0d41 0x163a11cc6070d36 0x12e247bc5970846 0x61c33c49118436) (w 0x24660848678922b 0x12b249ac0b30436 0x236c3ea49738a7a 0xf8a4c8c27d12f3)))) (q (q (q (w 0x27c38a4995830e 0x269e0b28804932f 0x21c24bfc21d12fd 0xd641cf49ab8a7a) (w 0xc24153828893a3 0xf5c2c542a7860e 0x1f1c26b49dd94f2 0xb8e17184f689af)) (q (w 0x58a109c1a30425 0x16543ea47c782fa 0x27ac01984c493bf 0x279607081fd184e) (w 0xc5ca8b1115ad 0x27b439e80ce93db 0x103427182d493ef 0x145c0b684970616))) (q (q (w 0x27b44fb897b065a 0x125e24b8308881b 0x2794206816f098a 0x1b2206c0e1096e) (w 0xdf42a4406d89f2 0x1aac10e897f0b0a 0x23fc1d044c5827e 0x27b60c38b7e93cb)) (q (w 0x41a353c8550d4d 0xc5c2cf41078316 0x25064a0881e93ef 0x16324fcc3bb0d8d) (w 0x5943ea458d84fa 0x16a43ab49fb8212 0x1d5e08487b11046 0x20224d2c9a51045))))) (q (q (q (q (w 0x236c4fd49ff861a 0x280e44c87e891b7 0x1c8a502c4170b1d 0x202c41087eb086a) (w 0x254c3e14435929a 0x281e62c8a7092a7 0x812504c9f10a31 0x152c5608c0f07ca)) (q (w 0xf3606f80e5079a 0x24fe073893f02b5 0x1e443c985eb1979 0x1b5e0fe86d69417) (w 0x6a42a68b3115b9 0x8041f58572941f 0x286619e87dc9423 0xa6614c829d0a19))) (q (q (w 0x3092286c3bb0745 0x1cf40438c1b125a 0xcc4948a16925b 0xc2a50dcc1b142f) (w 0x212a446c275111a 0xee42294a1d8cd2 0x147e260851e9447 0x26c23aec26f0eb9)) (q (w 0xcc44e349b1879e 0x28965de8852938f 0x1a12023c599008d 0x4cc45b46858b46) (w 0x8ee11d8892916f 0x24fa362c5970d89 0x167401d4893867a 0x8ce20e82328077)))) (q (q (q (w 0x248a49fc33d1315 0x59451649238b42 0x1f1e11a87c69317 0x1a9a4b9c59312e5) (w 0xe5c51b46a79806 0x27261cb89c8945b 0xaa2149ca670525 0x59433d42a994ce)) (q (w 0x185607e86148cf7 0xa92178c26905e1 0x4244b342a58bb6 0x3ae07586a892cf) (w 0x2372354c1651269 0x5942c848dd88f2 0x25fe0b2897e926b 0x225a1e6c33d0799))) (q (q (w 0x165c45348978b2a 0x22b62c988ac914f 0x14922d1c5a31239 0x9541ad4235846a) (w 0x14963ce8a0a86b7 0x692460c5a51181 0x299c2c541a582ca 0xb6605b82d88b17)) (q (w 0x2242125c1090495 0x9c417848918b36 0x1dd6072877485e3 0x25fa48ec5931355) (w 0xc50b45998b32 0xffe2d083fe92ff 0x111a2d0c33d1375 0x169416c44478b2a))))))) (q (q (q (q (w 0x28c41e6888e85b3 0x225418343cd9776 0x8845b4459590ae 0x223e04e89c490af) (w 0x194e18b84e90ca5 0x225640288f71381 0x268640289a10ef1 0x115c22a83bb125d)) (q (w 0x158e2b18588925f 0x208c413885b0f0d 0x7a44264787923e 0x213248fc7a30f76) (w 0x7a402349ab87fe 0x270620a87e89377 0x23724e2c4150f5d 0x63c0834a0b8956))) (q (q (w 0x60c0fa824c820f 0x9842ef861b01ae 0x285e10e8a7c84c3 0xce45e485f71921) (w 0x9dc24845f79752 0x8ec07a850b060a 0xcdc5ca4305861a 0x27241ea845a8a17)) (q (w 0x7c4c781be946b 0x28de4df80a1003a 0x236400e84e302dd 0x1ef251cc30b0a6a) (w 0x15d438b80ed16f2 0x7c46c809d0bde 0x28e6496878d1472 0x2bf44e3807f08b5)))) (q (q (q (w 0x12dc19b875d127e 0xe2442a86ae80ff 0x1ec405986da8713 0x1eaa05ac0b50e46) (w 0x147a357c7bb062e 0x94c30f451f831e 0x19e216dc2ff05b6 0xc4c639461f936a)) (q (w 0x51a49fc45308ae 0xe4404d4147853e 0x2fd44ec8c928137 0x21a43a0429f9572) (w 0x12dc1c48b3e8723 0x1da60d187688e83 0xe3a4e3c201190d 0x86c3d5438f86ae))) (q (q (w 0x4bc3f84a3d8e3a 0x4241468470947f 0x11c609784b8851b 0x4241248685123d) (w 0x1b0433a84d08493 0x4243d787b9057e 0x126e18d849a89a3 0x1c5a520c17d0a21)) (q (w 0xadc6084a4383f2 0x209a525c7bb0da2 0x1b9a4d5c7f71356 0x1ba2526c827017e) (w 0x148c5974a439486 0x2a8c66185aa949f 0x529c1e103ca 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(2,1026919682631073927),(4,1026919682631073931),(6,79174099320848),(8,3367551376800435435113348226649338853659590690),(9,11677450286),(12,126455515504777),(16,70730646931628243549544618),(17,316941969902793790644325793824),(18,1753174),(19,1094496220117393614),(22,13355929156955451023407),(28,9187573055923462873301),(29,1035928528602734689),(30,1008889889078911009),(33,1089972277175771305),(35,175926222979104),(36,130873009199294453656182826),(47,66498631664601462463430801),(54,616566986015747810228195401922),(55,1049465171377447046),(56,247607957162471252242194317318),(57,73752592536779443454320793),(63,616566986015761329824378511554),(72,1080977169931173935),(73,119860593524939),(74,14362787926),(77,8154433775209471484040),(83,29058629674),(84,238051448553519),(85,16241279009),(90,123155772473377),(93,123155504037921),(97,9262120995),(102,106663836205190),(103,106664104640646),(104,436899747295903776),(105,15234842758),(106,9187505493130475708561),(107,14905419600110310195234),(108,106663970422918),(109,106664238858374),(110,106664775729286),(117,1026919682832433320),(120,11437526317883843862569),(123,123617129618052973334986786),(125,1040455771018895529),(129,1040438178900009098),(130,127006680727726),(131,8892357563211104788655),(132,129),(133,136351656902713),(138,75264524655623515695136942),(139,12416573609),(140,1053962166686457949),(141,74962330121229603585056975),(144,810742502202245148),(145,1089998118584770729),(146,128103306305670),(156,95669055742090),(157,128654404575370),(158,128654538793098),(159,27717009470),(161,21073076269),(163,3166841946426044148030950735741819418986151965),(166,9187505493132220842129),(167,128452353101016640017219596),(168,1026919682966642856),(173,1121528813870252205),(178,63),(180,96768767647783),(191,702645114417717281),(193,123616834470152191827386402),(203,131953543487662),(210,576496490189832240),(211,75264524628598619060584605),(213,12215287987),(214,16241819827),(218,11806208975238779568160),(220,1116992773347090489),(223,128654605861002),(227,126458200187019),(230,114856808354507317928738876),(237,123708548259985),(253,2028399433919380983149711151349784),(259,8855491117553982603328),(260,96718788228417968880746513),(261,1116999372497830022),(262,172627352502314),(263,21072674866),(264,75264524646595972656660652),(265,70376462147626),(271,172627016982570),(275,15089887047995372142626),(278,1548444),(279,3948017612972643287087),(280,16644964481),(281,481935193209651229),(282,6490985146439458115534816635379744),(283,1491007),(284,8356949506672030896337829201444889),(285,11142297321521979711530),(290,508942496047685664),(292,6490985163970284168768115802759200),(293,11806208975238779502624),(295,544988887333396512),(304,131646793073555944723233504734770078373673784334724770425716621344),(317,56826586155609843855182518111602556934),(321,247614002861602096447494873094),(322,297140974714950986839901093940),(324,1026942225639629000),(326,73148646144809535443304510),(327,1657386792527921232),(328,73450914556265487358607560),(329,8486475169637500305608),(330,64685206127272410331078795),(332,13577380161132188737607),(335,8412728725738234290321),(337,11437526291494759424041),(338,8560329705974331482318),(339,1026942225639669967),(340,8597218685024632193230),(341,109412682498185),(344,6494010602255776055430),(346,123709018415241),(347,131951059410991),(353,8043217313684026540064),(354,827043686533867342118183862342),(357,119857304617050),(361,111228775972070390909116463),(362,1053962173263995018),(364,279804675603064522010559528989),(365,55497419007054343473973257905663180870),(367,1085494517279613073),(368,118209714241560),(369,277331515939638287204440408098),(371,1117012562409168989),(372,1053962173465280650),(376,1117025214175879373),(379,72846193360495599930286225),(382,129204361732241),(383,1504246261309063238),(384,10537189440),(385,1932103070188789839),(386,59489078611643519304379446552884011050),(392,1657386792259280973),(400,122407908650548009959440401),(403,9150593952648576835612),(407,8412670175645416308881),(409,1711434386572542012),(410,13577312604388730871887),(414,136905372786883),(416,873798944769155129),(419,4722659247634904252433),(421,1008923428546789520),(424,226503757856816),(428,2028466291749516060052333485178886),(429,2332724718724998253256490438705158),(430,916177787583101432530488442964),(431,7140022264638931450027757563289632),(432,1540284404713799705),(435,114860719424489438063583261),(436,119861130461395),(437,133055269994707),(438,9187568539678377894089),(439,133055538446547),(441,74962256289190918019350625),(445,4169446096402129739836),(447,522470889196339260),(449,8412728728488221622417),(451,7859263338288086687922),(452,72846340947973834647601346),(455,517964540790104134),(456,5050916747325275228125080701173954),(457,1121523865060548665),(459,16175112400),(461,1053942929863819399),(462,133048557830192),(463,1540279456911474758),(464,188022394642514),(465,188022394642502),(466,188022327492678),(467,14631510227),(468,72846193360510446021918877),(486,616567590700045578468744102033),(489,127007486197895),(494,136349642858551),(497,4362469408),(500,8412728726838417309849),(502,4722888963653842223154),(504,113259361861679),(505,70375925235759),(506,14497112150),(507,190221686366290),(508,190221686366282),(509,8560329705974331457736),(510,190221619183690),(511,4169401058206027333664),(512,508965587939713103),(514,8633778871607937736737),(515,1540287703248683087),(517,1044953868658434112),(518,9187564044324550647983),(532,8043483061248158343201),(537,4722659250934311747616),(538,70730425570698807533633583),(539,1121528812863414441),(540,75264524642109967228846280),(542,106664910217354),(543,12618090910408166268998),(544,12987052816778052313120),(545,4237577169257342794272900615284300554296590370),(546,123709555286161),(547,4280153590688555688015),(552,12987084341976316444752),(553,12987084341976316444704),(554,12987084341976316379168),(555,12987084341976047943712),(556,75264524628598619060789442),(563,194620672491619),(564,194621209362531),(565,194621209395299),(567,1085495067505270953),(568,70375925317679),(569,16242262243),(587,1049453076279640231),(589,111225898279994890541080593),(591,576519580202450991),(592,1053965468308422689),(596,13577312604388663763017),(597,2454431560583041301546289728946210),(598,576524530085412893),(601,7627077366491404415415201427030088),(602,891425031574052344718489354278),(604,8590426154),(605,1585320400987529296),(606,103372086837123639960862807),(609,1058442681200779430),(610,921066079282282640084342128692),(611,74962293200719305290121384),(612,9150666051479267508390),(614,38689611206323248063561770),(615,940939006663134092960362627115),(616,70730203714314585212715070),(619,4722848421910810181674),(621,9187577558973267247304),(623,136353871380600),(624,4362485802),(632,1499222),(634,1089970077414260850),(635,277331515939561726010775109666),(638,8670843514138551255215),(639,8486466158589753491590),(640,131957301805228),(645,1085491219147350155),(646,1540284404713701401),(650,107212048482320),(653,9150404794861318774800),(655,1121528812326477993),(658,75263934260707022521090102),(661,4722659250934043246624),(663,4722645732437975711782),(665,3383424),(666,13893157003),(671,127006881923177),(672,549957784193497929607120731413282958934050),(676,13724918087124272185396),(679,8966135550450710536373),(680,1558308699163549783),(681,134706416484532),(682,136355885252788),(689,576520132105830442),(705,74962293200719307437859016),(709,569521335145023207765188395208),(710,12618090917005437362255),(711,4722803382616404246560),(712,28992077886),(714,8744783628215493673154),(716,7248511041),(719,508965587134169136),(720,75264524642109967430238414),(721,792351447360743394244156686368),(723,14351864145614343323654),(724,1080992568462647392),(725,14315123789751604543522),(726,15089733908562725388294),(727,15089887040847405711394),(728,616564265231064832138430349344),(729,62126769430560),(730,2842939),(731,3547451),(732,13355951674953587875887),(733,8855419053355559501905),(735,3514641),(736,8412526042313250930856),(737,7822338331541016649862),(738,8412728726288393060509),(739,1089998115766198441),(740,3514653),(741,1035945575864393792),(743,3318049),(744,14499591230488700059682),(745,62129588420650),(746,14794739135668052885538),(747,3187043),(748,1121528813870317752),(749,15571148995),(750,3285347),(751,14942313105852063088706),(752,810742502202146832),(753,13355951674954057736271),(754,3547439),(755,282280554095039643588122443794),(756,517949695034056736),(757,8412728724089973891266),(758,4722875446807511941168),(759,129204361674891),(760,13651113095330339184727),(761,7600743172037384085561),(762,3547447),(763,8412728727388374139025),(764,3947895998738730450991),(765,3416379),(766,108211921663782136115421222),(767,2434178864865653283477311055216692),(768,119856029548634),(769,1711429987989159996),(770,9262121061),(773,7600743172038122463310),(774,4464621008333423632416),(775,127005875363889),(776,3547457),(777,126453099315302),(778,120408805597319),(779,123616354679158742884614178),(780,131950657454192),(781,15052993570294320398402),(782,108202698242195238399959087),(783,594263812443374558039622778912),(785,14428930072),(786,2596448044912359161173876716994592),(787,68917073748281861346967709),(788,3481935),(789,3514703),(790,3187027),(791,13208332681419566997542),(792,3383639),(793,235851083300934),(794,3449175),(795,8043428983966091452445),(796,3514711),(798,1080992567254687822),(799,792320314938127972792055300143),(800,3416411),(801,1085496168627699915),(802,69519876230419213707763783),(803,3514715),(805,85771169087516),(807,74960116241692341310070841),(808,9187564043225576104141),(809,4169446099150103117853),(810,128652122570858),(812,175926222979120),(813,1080980472493310064),(816,131951865233469),(817,522479686363103292),(818,3449191),(819,130306088231117),(820,38689795484596856347287584),(822,96766755168392),(824,2974017),(825,3416427),(826,3481963),(828,4722659250934311682080),(829,53330676416541),(830,15705358563),(832,14429536280),(833,13356465088610716835919),(834,11806425149670160719904),(835,172630506594333),(836,93696215596104448922214425),(837,13651108582384393183287),(838,131956093272176),(839,3449203),(842,702640711069343769),(844,436899197540089888),(846,1085497266461343889),(847,896330852365558551173745082410),(848,316944992623171196288982704190),(849,74962256293718161173332102),(850,38688024583653881232490513),(851,1085489020795371696),(852,35737349365777),(854,123709488234649),(855,1080977166776803392),(856,8486466158589753491595),(857,85768417288256),(858,576511335945879614),(860,4169401060405654708286),(861,86321864425496),(862,13208386729564038815782),(863,28186771518),(864,28455206974),(865,8892357587951122882713),(866,1585320401255989280),(869,9150675030637351862389),(870,128653397639274),(875,9187573055923462529205),(886,83572145831960),(904,75264044999737504878420162),(905,414381198463696938),(911,8855473083357954695207),(921,1058460275534569670),(922,132506856317129),(924,100064820248630),(926,1695939),(928,616567288468577162365918314690),(929,133606837706953),(931,113258959781966),(932,8855446047466539458593),(933,963869287847886934),(934,8855121781696299016225),(935,576494840922431538),(937,123154564431968),(939,111230030895666729744859183),(940,9150666051479267909830),(942,1085496718383653069),(944,118211661660367),(946,284383374390356128959444418741978210379772631227629602),(948,544998782937784349),(950,136348703965304),(951,13020520582),(953,8892357580805304344770),(954,9187568552323835166893),(955,8356652372349728709480075435048992),(956,4722803382616941117472),(957,544998782736515128),(958,4722911452513108901913),(959,128657491853515),(960,75264561576132708304085172),(961,316947410253454002462005059616),(962,299616854756740847033538379810),(963,931005871798895180185370263648),(965,4722911482202137542712),(970,27918336062),(986,9187523502580377649304),(992,136904567079064),(995,11142342363015744405542),(1002,28723642430),(1004,576520132038836253),(1011,1117021358501781547),(1020,11585672299650516713519),(1021,1080992560945946667),(1023,75264524642039040540418080),(1024,8486466127797655748697),(1025,8634040080387332194393),(1026,4722803380417380991008),(1028,508965588744929342),(1046,38689869460746876463071270),(1064,1094495120404390089),(1065,12282052632),(1066,1026942225639678146),(1067,1711438234930470957),(1068,1080947480969617441),(1069,9150621011627119288416),(1070,9150621011629736509529),(1071,4722888963654916128830),(1072,3449209),(1073,436884901674221593),(1074,98967590600768),(1075,69823878784447326914625681),(1076,9187564039927309738191),(1077,576496489652813853),(1078,4464634545523806371902),(1079,8590426162),(1080,576524531226345534),(1081,1425454),(1082,544998783004950588),(1083,4464548963385447268384),(1084,3383611),(1085,4464548965584470523936),(1086,9150512885652569923662),(1087,3481959),(1088,3473521),(1089,4722911475605067776056),(1090,70376462188599),(1091,13893189703),(1092,74962256293719262832951494),(1093,8523422702080295076047),(1094,8412670174545434951874),(1095,106664977424541),(1096,4464621029226359275576),(1097,9187573055923462873261),(1098,529885490529494440686328987680),(1099,522479686363349054),(1100,103371644061172647422779471),(1101,614090803520849338431288574008),(1102,13208805619304965660710),(1103,129207314809039),(1104,124806650757288),(1105,1085496168627437740),(1106,4169256928722756689952),(1107,436897546527571997),(1108,106664641511558),(1109,1085494518890553551),(1110,36574249231379233027620896),(1111,517290349550164463064450039035319344791586),(1112,1116978477548707933),(1113,571997215260455925765106925736),(1114,109962371203209),(1115,132502896615563),(1116,132506923163821),(1117,38688024583653881299681312),(1118,1044962122311065775),(1119,123709018415257),(1120,299615645240530842604924239904),(1121,132506252411087),(1122,9150666051476381581446),(1123,11806492703664571285536),(1124,3514721),(1125,16241401970),(1126,927827291655610446),(1127,132506252411081),(1128,3449143),(1129,96768432259118),(1130,3383643),(1131,792726998207676433),(1132,9262121024),(1133,5906292806),(1134,277330306866150144393750085666),(1135,22482518078),(1136,1085491219147604166),(1137,4722803382066648432672),(1138,1080949679992873053),(1139,1085492319867273425),(1140,12765664871794137030735),(1141,123314123386405015691821122),(1142,1026919682631073959),(1143,1085496168627699919),(1144,299616551602750575809202159648),(1145,23287185437),(1146,931005871429744064899861381174),(1147,436893148481060893),(1148,123709823754443),(1149,21072674858),(1150,9150593984536427307062),(1151,2892119),(1152,3416445),(1153,11585609206368605454383),(1154,8993325120),(1155,1090003059340124272),(1156,1121530462734590009),(1157,14315123807345938333762),(1158,123314123386405014953541657),(1159,127005875372207),(1160,70373106597917),(1161,1117012564825276509),(1162,38689795484596856615600145),(1163,127008023118031),(1164,292768064666468384),(1165,8486186877131357364311),(1166,544998784078938174),(1167,1117024661197946937),(1168,8892344074954157342896),(1169,15200626076826045120544),(1170,111838699131638170830815314),(1171,106390194929469433955590176),(1172,127005875364010),(1173,8486484121853924925523),(1174,129206509297839),(1175,871575679722463423311165128736),(1176,1035913683047817277),(1177,1089956879381569597),(1178,3539072),(1179,316947410474810426097557692478),(1180,15503745190),(1181,129198455414848),(1182,13208413754460270542886),(1183,8276094666766854454064430677770272),(1184,8634112177563386011744),(1185,136354139783288),(1186,16711983288),(1187,1117015867252990041),(1188,3481969),(1189,1089971727017304233),(1190,123159933321309),(1191,131957301846188),(1192,9187564043223428407462),(1193,13960241230),(1194,133051444150386),(1195,127007553347719),(1196,21072715818),(1197,8486331036855090684078),(1198,9187564045425672847533),(1199,133051444306034),(1200,10268786752),(1201,129206576603341),(1202,1085496716705276043),(1203,9150620989088540139584),(1204,21072592925),(1205,227055057428550),(1206,67707557569739948162424879),(1207,4464548965584940433470),(1208,29922832695026112912244742),(1209,544998782938005533),(1210,1040455772025577647),(1211,188029843734615),(1212,576509136654090302),(1213,13960339591),(1214,4685796227187843842207020829048887),(1215,963884131993116811),(1216,96218676338727),(1217,1116976274834137143),(1218,4722884447410435317822),(1219,73148498417721920294600872),(1220,12987016787981905813536),(1221,11806492703664302719005),(1222,129206509420683),(1223,129207314800838),(1224,4722830402015615115326),(1225,15369437304),(1226,62126769307665),(1227,120408737497116),(1228,136352528539703),(1229,1666395090623021111),(1230,11745444009),(1231,172631043571767),(1232,510078449605780451109127045152),(1233,1396179110161997862),(1234,8855446079355061403737),(1235,576514084523606048),(1236,69823804979453883109982342),(1237,614090803299794646622169186336),(1238,1914089222441812010),(1239,14161338506),(1240,1013429227600052344),(1241,1085491220020134095),(1242,1080959577744744497),(1243,1080943079768596527),(1244,15101296841),(1245,1441218405574565920),(1246,1540294300586934359),(1247,14697939008),(1248,981897974974750798),(1249,132502896615590),(1250,119853277749312),(1251,1121530462734835865),(1252,9150670557827942711496),(1253,1657386792460615728),(1254,127008023109834),(1255,299616249371295672151908483104),(1256,465522895143708307142464802077541291606022),(1257,10469507133),(1258,123709823836373),(1259,11812593803),(1260,8412728726839155589314),(1261,9187505493132019597506),(1262,5050889512644410931744634343850178),(1263,28723519550),(1264,1116992769656299574),(1265,8412728729038447247554),(1266,194069708595282),(1267,14429536320),(1268,15101239507),(1269,13960339595),(1270,111228886720091576624226321),(1271,136903694032953),(1272,8892357587952331268290),(1273,1121529363693240532),(1274,8080628779569395548294),(1275,4169446099150103363632),(1276,5608458770086332391440),(1277,428),(1278,1117016417008984216),(1279,941314451708903486),(1280,100617260679225),(1281,846820508149536170097108516951),(1282,38689205305889983960449053),(1283,9187491977384999534737),(1284,72846488539944671661162690),(1285,164715276911536210420766502787198669389858),(1286,114857140314786373384503353),(1287,9187573047676252905653),(1288,1121523865665069209),(1289,8523413693231168536710),(1290,1094503917571063974),(1291,4722852922211298574368),(1292,136904701403248),(1293,7896138815335464034438),(1294,4908937373992393603212190157234208),(1295,190222021910602),(1296,123709823754385),(1297,106390195037559124419862560),(1298,12281151512),(1299,15101239504),(1300,1711438234393477149),(1301,436899197137535038),(1302,1085496168627806416),(1303,11806208975238510936093),(1304,1121528813870252208),(1305,132502963167313),(1306,614091105974079552172769075408),(1307,120410416209984),(1308,129206509232192),(1309,53332421574688),(1310,113260167282749),(1311,1053955567737233451),(1312,111225898279994890608189487),(1313,702645112874147868),(1314,299615645683329272013247643682),(1315,13577348635934797389872),(1316,1117005966950203439),(1317,111230030490278440173305903),(1318,9150593946049359388705),(1319,1121528812863561843),(1320,153824247165813226898073070772647151149090),(1321,64473683330876377829600467755867619362),(1323,136349979033720),(1324,136901546647641),(1325,1085496168560730313),(1326,132506252337354),(1330,1711434386572533789),(1331,14497276099),(1332,1053942371987087403),(1333,13087727702),(1334,100066095317046),(1335,125908511481958),(1337,15101296729),(1340,1121520017039089872),(1341,8486331036855090659496),(1343,927820697337643055),(1344,11806461178467313950752),(1345,12322906976431257542726),(1348,132506252288153),(1349,1040455772629491847),(1350,1121530463808970968),(1351,129206576603275),(1352,1657386792259428429),(1355,70730646931632093517660294),(1356,136905439715529),(1360,1121530461929537689),(1361,117269494144196338226946082),(1363,8412728729037172129949),(1364,1558304301117038671),(1366,1040450275608510671),(1367,1121528814205984976),(1368,170432020283447),(1369,299616551602750575809201963033),(1371,11806492703664101392409),(1372,123708816728209),(1373,15101263953),(1375,75264524655623515829674192),(1376,9187573055923462799573),(1379,122105197422654854925770786),(1380,123155839500384),(1381,127558852591655),(1382,16617195862012035674647215093927985158),(1383,17780452892580513814275791073520713762),(1385,38689205305894383349137437),(1386,132502896590993),(1388,123154295685148),(1391,1441187618040840209),(1393,114852675747837181495312435),(1394,1666466560019808338),(1396,9150598488137800417432),(1397,1035927981598785670),(1399,279807395206457740615961870370),(1404,235851754463306),(1405,66498742345067553988214924),(1407,1441214007528063023),(1409,123709823770769),(1410,96717644530288698296041497),(1411,9150566928848098377817),(1412,14020102020550821240924),(1413,1040438178900009117),(1414,1540279456911450119),(1415,131950724382748),(1417,127008761258150),(1419,1630361895557636173),(1422,8892357587952868163778),(1423,1085495067505197165),(1424,1441218408795873321),(1425,1085496168560664777),(1426,11745443879),(1428,8892357587952868016281),(1429,8892357587952868188354),(1434,1666466566462398514),(1435,9187505488733838868674),(1437,9187505488733100589209),(1439,75264561580636860640370904),(1440,1058469622188728465),(1443,175926222913568),(1444,74962256293718160435437736),(1445,13577312603838975057999),(1447,119861331804371),(1448,1558304301452582991),(1449,1116992770998689846),(1452,119861196963930),(1455,123159731847264),(1456,123160000249952),(1459,15704907942),(1462,106664373076102),(1464,9150548930945954291766),(1465,684623018656211001),(1467,30239925518365),(1470,136354140184696),(1472,117659959230603),(1473,106664910282890),(1475,1121528813870399654),(1476,113643749955257346237980728),(1477,130873009199320292984750127),(1478,8412728726288862822557),(1479,121510666248348),(1483,1013422628717961364),(1484,15704883371),(1488,1089950282781990928),(1489,1013429777423040668),(1490,8486321992267675230262),(1491,2028466291749516073564784185065478),(1492,123709689503900),(1493,113811198656646),(1494,127005405601927),(1495,8412728724089973784721),(1496,11812593799),(1497,1062978720112394410),(1498,111225640025577860217970735),(1501,1121528814205984944),(1505,131953677172760),(1507,1630362445917470767),(1508,123708951314577),(1510,114363102191751),(1511,203417369329699),(1512,9150269683578593550423),(1513,873799495061684358),(1514,1008923974476701785),(1515,1117015863091470423),(1516,10268786742),(1517,1080981022584717456),(1518,120409543729286),(1519,1117015867252736089),(1520,7896134288640320413774),(1522,8929233021562488823895),(1524,132503433502889),(1525,15637799081),(1526,12282052672),(1527,136904567431383),(1529,8855364996965891448886),(1531,8412539555311223431340),(1537,16175112368),(1538,74962293209725405503029423),(1539,14698340416),(1540,12281659456),(1541,702614872478982169),(1543,1121530463808970936),(1545,873799495061987466),(1546,12618117945200271351833),(1547,136903225057464),(1549,106664910250122),(1554,1058472370632253579),(1556,1040432681274720431),(1558,511804786775567017320404041085301027045410),(1560,1121521114201645228),(1566,75264524642109965081100456),(1568,599230684468377668925912498208),(1571,1035926881885814886),(1572,1630414672786972714),(1574,9150620988537844391975),(1575,1085495067438088337),(1578,1396149973036613651),(1579,1121520015294005401),(1580,16711983320),(1581,8634112112688173015079),(1582,1441280530733006896),(1585,1630365194696540207),(1586,9150688561780017922200),(1587,14942313113000029519938),(1589,129207314800721),(1590,11806713414681264357408),(1591,19940793260981850140194676532354359330),(1593,15052993577442286829634),(1594,828762948831068275),(1596,1012671526310939515397167570978),(1597,7708226811946639649682388093968432),(1604,1085497267669303441),(1610,8412728726287990104209),(1611,8412728714190879137937),(1612,15053083660431359901748),(1616,9187564041576979857602),(1620,8412728728487013326993),(1623,981902378726031512),(1625,176479334268983),(1626,13872496542763753201720),(1628,1121528813869506649),(1629,1396172513092231215),(1630,9187505493131415535773),(1632,132506252411025),(1634,132506252443793),(1636,73450914551752541345202310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400952 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x436089810d091d 0xbce5dd82f31461 0x2c12036c26f00d9 0xf7638687bf07ba) (w 0x14bc30381cb0cb1 0x874097813f093e 0x21c62cb887094ab 0x1ba437f80b70de5)) (q (w 0x2986057872294bf 0x8ea531cba50f41 0x2a9c22f423b825e 0x2b5403b876e94e3) (w 0x76e0ed89e28edf 0x11ac32f80f703a5 0x17d4360887f091e 0x27c05a448f8b22))) (q (q (w 0x29de20a896e94eb 0x272a4e2c5771389 0x1ff253ec7bb056e 0x11dc40688350be2) (w 0x26d429545f188fa 0x20362d988228ffb 0x1aa24dac6390741 0x5842704a85830e)) (q (w 0x1b1c10e86a4950f 0x24d2352c0250776 0xc1cd4a938212 0x2a565ea8ab28737) (w 0x118465482f907d1 0xfa65908c2c85f3 0x166217cc2f900c5 0x2a6e1f1858f0a12)))) (q (q (q (w 0xfe254ec0bd1449 0x189443b4a9f8c8e 0xdfa312c17d02ca 0x156e21987790ab6) (w 0x7c40fb855d0ec9 0x2aae041864a954b 0x16140db82210b5d 0x44c38787250a0a)) (q (w 0x14440db86168a0b 0x6c42a046178b0a 0x13a42798a450363 0x31cc63385050c2e) (w 0x21b42af8113095e 0x14f438c870f0e4a 0x1aac34d867f083e 0x166c35f868f027e))) (q (q (w 0xf1c55287168a0b 0x4fc33f86ab0a0a 0x166c38c870f0e4a 0x1c5a282c41f0a7a) (w 0x1dec3984541843a 0x198c11387168c2f 0x1afc347835d08ce 0x1a6c2b08b890962)) (q (w 0x242c32e862d027e 0xee41e38c7318ce 0x107c21085050c2e 0x1c643878725082a) (w 0x1c8c398853d0b36 0x1cc42a0887486bb 0x1b221aec35d0a0b 0x1c9c654845f13da))))) (q (q (q (q (w 0x19fc20785810e36 0x29122a0c59b027e 0x15e40f887210832 0x11741d7877b0abe) (w 0x150433185850e56 0x1a6c20787190e1e 0x14142cd813f0d56 0x1c5c398853d06ba)) (q (w 0x290c539877a8a83 0x103c1ae87310a82 0x17d4078435d8a0a 0x1f62078c59b0b22) (w 0x61c3dc450589d2 0xe447345418dc2 0x23b44508b868c2f 0x1c3e48b80268c5b))) (q (q (w 0x11be260846f0ae5 0x130630c85b311b1 0x223238cc09d16d9 0x207a392c28b14de) (w 0x7c509488d9236 0x8a473c0ff12ea 0x165c47140238776 0x1a5c262459782ca)) (q (w 0x13840c18527098b 0x19d4274821f09a6 0x198c2c885b71102 0x131234bc165043a) (w 0x143a262c1650306 0x138434b85270bfe 0x19d44a4821f09a6 0xdf42c885b71102)))) (q (q (q (w 0xb740b2821d0cc6 0x2b3a2ffc4e90b32 0x79416e85ff0542 0x252432c859f0a1e) (w 0xdf42c886111102 0x16640b2821d0cc6 0x267c26242dd89d2 0x20e43f1876b05ba)) (q (w 0x140c11885910b6e 0x21242748165043a 0x7840ce81d08b33 0x8c42c885f50b32) (w 0x11820e8c1650a06 0x278c5944231854e 0x116465042a79512 0xa841878a0a88b3))) (q (q (w 0x20140de814506fa 0x3104295878b1106 0x5943ef87670866 0x7e405e84490212) (w 0x6f638583cb0f7a 0x211c3de812f12b1 0x1e2408489350b6e 0x6cc0e745998af2)) (q (w 0x186c42085af01ea 0x5c40b981771462 0xf24468830d061e 0x218c219884f078a) (w 0x6f43bc86bf0b1e 0x212c41a87df0ece 0x5943c481e70cd2 0x4243de870b017a)))))) (q (q (q (q (q (w 0x21c41128c98837b 0x5dc34e84e7044e 0x218c21983c502e2 0x20d43b38c410ef2) (w 0x79c334884b0892 0x1ef405e81650f12 0x10540de87f50212 0x6f62cc870b102e)) (q (w 0x105c397808312a9 0x2f408481650ef2 0x982112c8170f7a 0x7bc30389230432) (w 0x5f43348245027e 0x59441a87df0ece 0x1ef405e81090f12 0x9861e583c9078a))) (q (q (w 0x29ec2b781c10359 0x10403241ad8bb2 0x93451781710e5e 0x1063de810902ca) (w 0x13d402086111525 0xa40d681df03fa 0x984425833b08de 0x201c427836d0112)) (q (w 0x8941d78be50796 0x1ef438580bd0892 0x1060de87a50b32 0x186a032c2190f79) (w 0x1de440284110626 0x1f544648927121a 0x5cc03286788113 0x4240b287bd0f12)))) (q (q (q (w 0x7bc1138b0480cb 0x4fc30387670b5e 0x1943ef88350112 0x1fd440b810902ca) (w 0x1c2c05e85990082 0x7d429540418f7a 0x59402081ad82ee 0x1c2c05e81090f12)) (q (w 0xb9402e40418f7a 0x163c402808f121a 0x1de202ec7d50b7e 0xc9448685df083e) (w 0x16bc06b805d063e 0x1d9c1a381ef00ca 0x4240b288350fbe 0x1ef4372817b017a))) (q (q (w 0x176020870b0f12 0x7d405e83470dc9 0x1e24385804100ba 0x1ef2020c1090f7a) (w 0x1e240bd805d87c6 0x1ef438586e50172 0x23e084853280cb 0x6f608481650a55)) (q (w 0x1f840fac92108bd 0x8960b88041104a 0x1044128349073a 0x1e240b28a1d00ca) (w 0x9863de80ab0212 0x212c33c83490449 0x213c06a8933048a 0x20dc032826103f2))))) (q (q (q (q (w 0x4243c481650fc2 0x1c2c02088250156 0x325c39740418f7a 0x82421986e50452) (w 0x1ef43c487e1106e 0x59409f86070082 0x102032c0ab0212 0x213c0f487a500f2)) (q (w 0x1ef2032c0650f7a 0x2ac02e4225968e 0x212c66086e480bb 0x1e2402e817d02f6) (w 0x10403283eb0f7a 0x9f41dc83a280cb 0x1064af804084c3 0x51a172c21d0f79))) (q (q (w 0x229c47b84330b92 0x1cbc02e84230faa 0x1f7c3b382e50082 0x20940848165106a) (w 0x10603287bd0156 0x11a02ec1ed03a5 0xc5c47b406583f2 0xb961e083a283db)) (q (w 0x232c3de821d0971 0xc9605b8a04863f 0xba6185803705d1 0x89c33181bb0865) (w 0x49c18f43478306 0x892020c04102d6 0x181c055804102e2 0x3fc01d4041827e)))) (q (q (q (w 0x125c0b640ab81fa 0xc7e1958732844b 0x102195c6a70751 0x41a020c1650212) (w 0x41e614890f0352 0x24a401987a90879 0xf0446d41a98ee2 0x1bdc4b189d8873b)) (q (w 0x1b1a1d4c6f90e06 0x50406b83211442 0x13540dd8545021e 0x21b444888090a1e) (w 0x1bd437584a709d2 0x4fc33f83af0e02 0x1c1c2c986c10cea 0xae41eb870d02ca))) (q (q (w 0x1c0c37b89d905d6 0x6ec4e487088377 0x27641ea83d705da 0x1c0c37b86f90bd6) (w 0xc1a0ddc705079e 0x1c0c37b86f90bd6 0xf3c44581bb079e 0x17ac1d487030df2)) (q (w 0xf3c38186f70df2 0x14f40b2886c8377 0x15d4386804105d7 0xbb61eb8705075e) (w 0x27c417884f91469 0x27641eb82ed0e12 0xbb61e787030dee 0x164c2af85330d35))))))) (q (q (q (q (q (q (w 0xebc2ba80410a7a 0x1d7425283d70e1a 0xbc638186f713b2 0x16ac1aa85d71249) (w 0x52e29e814b148a 0x106430d82270de5 0x1bac0db814b123a 0x1afc34787010dea)) (q (w 0x52e25781130b36 0x13cc52285df0361 0x52c2c385850832 0x14f438086f50dd6) (w 0x1afc347813f0d56 0x52e25781130b36 0x157c0a585790df9 0x14f43bd813f0d36))) (q (q (w 0x276416b83af0082 0x121c26587030dee 0xf5c386859b05da 0x5942ba82f10e12) (w 0x1c242738a088297 0x157c3318585094a 0x1020d8c6f70e06 0x6c429e81b78aee)) (q (w 0xf5c38683cf075e 0x59409f86ab0d36 0x1bca0d8c14b0e0e 0x1c342c981b1043a) (w 0x18a454141b187ae 0xc6c44486c104ee 0x31b2113c5030b36 0x139c324851d0c22)))) (q (q (q (w 0x87420e87d907f2 0x1c0c37b8b2a85db 0xc86111887485e3 0x2a9c38786e90082) (w 0x1c0c4f882f1081e 0x1c341e783d50dee 0xbc60d8816507ae 0x1b0411386750d05)) (q (w 0x1ba414f86c70b26 0xbc438484e90fb2 0x6c437e82bf0b26 0x1c341ea86f70e06) (w 0x6ec0a5870707ae 0x14f433141b182ca 0x15dc0138a20844f 0x2764404831b0d8e))) (q (q (w 0x1c1c17d87030dee 0x1c34253814b0376 0x1c240d8870507ae 0xebc17542f182ca) (w 0x1041eb870d0e12 0xbae0d8870505e2 0x12ac10e83750b0d 0x14b40d1819f03f6)) (q (w 0x1a3c2af8857021a 0x217c34d86ab0cca 0x1dec29e813f0d7e 0x1bac02084650b26) (w 0x1c1416b87010dea 0x2caa086c1650e1a 0x43417d8577004e 0x1c1c0dd81b105d6))))) (q (q (q (q (w 0x1c0c37b89d90296 0x1b1a086c3af07ae 0x15d4020414b82f6 0x6ee467858a8363) (w 0x1c0c0dd810d08b9 0x6ee08688c3021a 0x2a0a0fdc10d08c1 0xc8437442eb91be)) (q (w 0x1c34595840f0862 0x7ec38186f713e2 0x1172178c1650082 0x6ec38182f1167e) (w 0xbac37e42f1821a 0x164c37c87070aee 0xeb413b81650aea 0xbc456083630e1a))) (q (q (w 0x22ac0fd830d13e2 0x43437b87030376 0x6ee42889e2821b 0x1be438382bf0a09) (w 0x43438489cd0aea 0x7ee57586e90dfa 0x11c4178c5750e0d 0x1bbc379821b0212)) (q (w 0x86c442804103f6 0xd4019809d0dd2 0x1bcc08486f10142 0x7ee34080870006) (w 0xc6e10e8a0d008d 0x8320ddc1bb004d 0x17d42db89a302d2 0x64462741698346)))) (q (q (q (w 0xd8e04e80ce86ab 0xedc2278ba705fd 0x18ac13e8991074a 0x59400787d50c72) (w 0x1c04375809d0dda 0xdd637f8a5f0b4a 0x1bec1d4c0850d75 0x297a1baca5f06ea)) (q (w 0xc3c22843c58752 0x28540df43c98826 0x13437786ed003a 0x9fc1cc83c906b2) (w 0x1c04375827704f2 0x9fe1ab80410b4a 0xb0417f844d07f1 0x113c58689d08583))) (q (q (w 0xbfe17f8313061e 0xb0417f82bf05e1 0x18e43238b8104fe 0x4fc3ea864d0c56) (w 0x169438086eb02ca 0x1041ba87050dfe 0x9fe1e286fb06ae 0x1bea160c0830d75)) (q (w 0x18e422583a90742 0x5942d287d50d6a 0x1bfc52f82c104fe 0xc2c15c8a1e84ff) (w 0x191c04e86ed003e 0x169413f86f90faa 0x7e37f8a5f02ca 0x7c37e809f14bd)))))) (q (q (q (q (q (w 0xb062ce845684ff 0xd5c37e83c11031 0x15ea178c3a3074a 0x23843e142ff8a46) (w 0x832189c25904b6 0xf5c149435980e2 0xfda1bac25d04c6 0xe5c4ed439991e6)) (q (w 0xe5e19b88c312c6 0x10ea1e2c34903e9 0x17dc581827104e6 0xfe608485908793) (w 0x21bc35a86ab15c5 0x220a208c109027e 0x12bc18a85130486 0xc56084813f0cfe))) (q (q (w 0x7c40fb8aef18f5 0x186c0c18109048e 0x10ee13f86f28827 0x17b221ec1090c7d) (w 0x14f442f444b8212 0x130a227c10906ae 0x4243a744978316 0x13ce2a680408987)) (q (w 0x10227ac5390081 0x148c2a9446d88da 0x11ce291847289f3 0x932282c5370081) (w 0x424123424d8212 0x115e0848456848f 0x1592229c10908a5 0x4242af45138212)))) (q (q (q (w 0x14ce08485608a57 0xdaa1b2c3650081 0x148c1b7436b8a46 0x1446084851086df) (w 0x143a29bc1090b11 0x4242c2450f8212 0x115608484548a73 0x161a228c10908a1)) (q (w 0x152c020454d8212 0x154e08488c68a97 0x1df22afc52313e5 0x2b0402045618212) (w 0xe601c80408acb 0x12b209fc109027d 0x4243c544ad8212 0x12ce08484b28aeb))) (q (q (w 0x1e522bbc1090d7d 0x4243ea457b8212 0x161e08486c08b0b 0x2cfa1b3c10906cd) (w 0x148c54c45898a46 0x164e08489368b23 0x2ada1b6c52306d9 0x1d0c02045998212)) (q (w 0x167608487828b37 0x25f22d2c1091009 0x42441645bf8212 0x17fe084885e8bdb) (w 0x21aa31fc5231741 0xa4402046498212 0x163e084858e8523 0x1b2a334c523120d))))) (q (q (q (q (w 0x42443746798a46 0x133e08484ce8d07 0x14ba24fc109093d 0x424104452f8212) (w 0x12e608484b88413 0x1e0234bc1091109 0x148c08d46a78a46 0x1ad629189868237)) (q (w 0x2b4a35dc1091135 0x4241af46bf8212 0x1b06084888286bf 0x171a365c1091451) (w 0x148c02145c78a46 0x12f629184bc8087 0x48a1b9c10906e5 0x153c02041238a46))) (q (q (w 0x9e01380408a9f 0x1dd20d2c1090349 0x4244c246e58a46 0x1bd6291894a8ddf) (w 0x262a109c1090425 0x42411a46fb8212 0x1c2e0848990846b 0x133226bc10909ad)) (q (w 0x4244d344cd8212 0x1a8608486a08e1f 0x25e2397c1091445 0x42449747338212) (w 0x1b5e36b80408e87 0x1021e6c3cd0081 0x42414c474f9126 0x1d7608488948533)))) (q (q (q (w 0xfb23b3c1091341 0x42442b43ed8212 0x1dd650780408ee3 0x187a146c5230519) (w 0x424488461f8212 0x1df608489148ef3 0x285a219c1090865 0x42424d47818212)) (q (w 0xfce08483f28937 0x158a3c1c1091611 0x42449f45638212 0x6b608481ac8f13) (w 0x1d02352c1090d49 0x42423847418a46 0x1e2e08487fc88e3 0xb723cac1091535))) (q (q (w 0x271402042dd8212 0x189608486248f4b 0x17c22adc1090ab5 0x42404445238a46) (w 0x17c630b80408113 0x8a30bc1091481 0x42452a40238212 0x131608484c48f7b)) (q (w 0x22ea247c109091d 0x42419247d58212 0xd1e0848346864b 0x102083c1070081) (w 0x42417647d99992 0xbae08482ea85db 0x102084c1090635 0x76c65440418376)))))))) (q (q (q (q (q (q (q (w 0x76e40687b08377 0x2054409812f0f8d 0x1f7e10d84328637 0x1a7e3db869f0f5d) (w 0x16123f0c13f0d55 0xc0e0b2841d0606 0x15c23f1c1e70865 0x133c47d47f5875e)) (q (w 0x1c5a267c41d0446 0x17ec26787fd813a 0x16142bd86ab0c8e 0x1ee43d78237027e) (w 0x2211bc003137e 0x163a0c6c18d0312 0x8dc4f348058632 0x2745bb8716846f))) (q (q (w 0x279c2f780ed0346 0x2baa11bc2370362 0x1eaa403c003026e 0x7ec52f4805900a) (w 0x2ebc02089d4901b 0xa40d280630346 0x2ea42fb899d02e2 0x284018803313ae)) (q (w 0x1c9c325871b0e46 0x2bc34a81e7017a 0x106042807b101a 0x299c1d785bf1361) (w 0x1d4c38c825904ca 0x1a0406981e7017a 0x1060428041013a 0x130a0d2c07b03f5)))) (q (q (q (w 0xd9c38a45bf8346 0x28404e86958f2e 0x203626687928e33 0x205e2c384651359) (w 0x55e0ab84dd1731 0x1c5a26ec21d0a71 0x8ce3dc87ab0466 0x1dd2406c80d0f41)) (q (w 0x181a36bc6d70cfa 0x17b43944825827e 0x129c35e45ed8e56 0x1ebc18d88728d7b) (w 0x161218dc0ed01fe 0x2942416c357136a 0x2f400f48358646 0x20de0428ac8803f))) (q (q (w 0x1c521f9c1a307e5 0x59420787a70642 0x1e6405880d09083 0x21041ef83d70de2) (w 0x1c540b283af081e 0x2c605888a69083 0x14ac21281f31489 0x2d4c190877b0a72)) (q (w 0xebc3c787370446 0x1a6c3d381650e2a 0x2c743d1808f0d56 0xf5c1ec81fb079e) (w 0xf663c8879d1082 0x2c2212c3ff0f45 0xf643cc8165075e 0x108c19043d98e2a))))) (q (q (q (q (w 0xb861ec82e09083 0x1ce21ecc13f0c99 0x211e37880770142 0x1e444ed842b11f1) (w 0x9e43c9442b8f3a 0x4c4007830b06b6 0x1e6c38c88fb0e72 0x88c3d082770e6e)) (q (w 0xb5c2bc842b0e2a 0x1aac3c8879d13b6 0xfe42db8647027e 0x18e44de87970742) (w 0x5941d787330b0a 0x211a098c2e1012a 0x1e5c09887990162 0x18e438a83af137a))) (q (q (w 0x59417080950b0a 0x1e8411387a28163 0x10743cb8579054e 0x4c63c8879d0666) (w 0x1e9c0b288410e29 0x1aac09842798162 0x1e6438a8223027e 0x2c40b287a704f2)) (q (w 0x7cc0a185ae8263 0x109c30d81310de2 0x1e6c11183330a72 0x1aac38a878f0e6e) (w 0x1dec08983f90b6e 0x1e9c2958733053a 0x2c45a9813f0d36 0x161431c83a106a6)))) (q (q (q (w 0xb8404a83af02ca 0x21441680948163 0x59404f879714da 0x252058c3af0162) (w 0xd9c0d8411380f6 0x50e0d887a08263 0x5c40f9c825048d 0x1e3411481df02ca)) (q (w 0x19b45ec42798e2a 0x2cc36780af0de2 0x25c13c87150f1a 0x1c543c680af0de2) (w 0x1bbc1bd8142812f 0x1ec1a480950f46 0x103c1148165144e 0x17dc3c987971952))) (q (q (w 0x2dc3cc87910376 0x1bc405986cf0f3a 0x8a638a878d015e 0x6ec11480991745) (w 0x1b3c3c880b70f32 0x2bc378879d0166 0x2eba04cc7150f1a 0x26417c88550136)) (q (w 0x1bc43678ca9012e 0x2dc05780b30f32 0x1e443ce87150f1a 0x2665ec809d012f) (w 0x5e04b801714d9 0x203430b812711a5 0x19fc25887850362 0xc5409f86c10aea)))))) (q (q (q (q (q (w 0x1e34085809f0f2e 0x2640b2878f0e6e 0x1e4c18680b1075e 0x1e9c1a487a30672) (w 0x25c3ce879101aa 0x8aa00bc01700d2 0x117c1c6805f02b2 0x1e443ce80170706)) (q (w 0x2c7c3d14017812e 0x5c412084430a6e 0x1e6c3c6810b0cb2 0x2640b2878f0e6e) (w 0x4fc30386ab0f4e 0x215414b82b307ce 0x1e7400b840f154e 0x5e04b81650f22))) (q (q (w 0x1e3202fc1650b3d 0x5c04dc6cf0172 0x171200bc0990de2 0x325404d41598b22) (w 0x1bc404b87910f3a 0x1e3200bc0170132 0x5c3cc809b817a 0x1bc200bc0990de2)) (q (w 0x26e3cc80990136 0x42c0ddc13f06a1 0x1e3405c86cf01aa 0x5943c8879d02e2) (w 0x26c04c86f1012e 0x104c20d84428453 0x90417b87a3095e 0x19fc35585450cb2)))) (q (q (q (w 0x1b0409f85750c0e 0x3545b887a70216 0x1e3405c86cf053e 0x1e743c787370f36) (w 0x1bc404b81650f22 0x26c00b81af0132 0x25c04f82290f2e 0x1a6c08588f4802f)) (q (w 0x222204bc165027e 0xbac2f1827708c6 0x2640db87968133 0x19d404b81b10f42) (w 0x2c40b2879d1102 0xd2419c87930f46 0x325c5b8830d055a 0x1e4464a829f01aa))) (q (q (w 0x59438540978f3a 0x1e8a04dc79f0133 0x1e4c04d84011646 0x2dc45c082d51792) (w 0x1e5c0d887a1012a 0x117c2078ae9085a 0x2ae464a80b1012e 0x1e4464b829f01aa)) (q (w 0x8740da40978f3a 0x181c00b878d0216 0x29b204dc165027e 0xe8a04dc09b00ee) (w 0x18e402283a1159a 0x59439b879b0b0a 0x149404a8a6d001e 0xf5c4ed83e105ae))))) (q (q (q (q (w 0x26c04b86cf075e 0x1e743c8809f0f2e 0x6c422387a0808b 0x149404f8797081e) (w 0x14ec0d387a30862 0x117455382af0ad6 0x1143ce8791197a 0x2c40ac40458136)) (q (w 0x1e7404d8cbd008a 0x240429c40458f22 0x1c445c640978c12 0x10b4013409b997a) (w 0x8a652687be82b3 0x1ea438d80af0ded 0x2eec0c58c3c8457 0x1f7c38e424181be))) (q (q (w 0x49c10942798f56 0xa5e0b88bba8427 0x114214fc8c908a9 0x2744f342ad863a) (w 0xb8605e8a6085af 0x10ec1708c0b0f61 0x1c0c057872685c3 0x1784059812085ef)) (q (w 0x2cc39842f990ca 0xdf42ff431d8dce 0x2fac075435186a6 0x9b424083fa86a7) (w 0x1e4c212879886b7 0x1a643cc437b802e 0xe3655887988707 0x2362212c68f0aed)))) (q (q (q (w 0x10ae0068753017e 0x1cb214fc29f0d21 0x11fc1ad44318d7e 0x110e5f087ea86b7) (w 0x1aa2223c9f90db5 0x70c31644b182f6 0x63c0c585d9151a 0x7f461888b28387)) (q (w 0x6d2292c35b03fe 0x18cc2c2459f83d2 0x10e42d08a4e8b8b 0x168610e89d28873) (w 0xfb22f1c41d0aa1 0xd5c34b86ef0afe 0x1f8430145f78346 0x185e416880e8bff))) (q (q (w 0x38c074821d10c9 0x78c3b2463381ce 0x21b465a83b3077a 0x129c3e7875508ea) (w 0x25242bd890110c2 0x3c62bb80f10b0e 0xbda1d9c1650c2d 0x9cc138826d0b86)) (q (w 0xecc3a545c38fa6 0xebc07180e901ce 0x2745c143b398b2 0x121423f836909ea) (w 0x133a30bc7d304e6 0x182443c88d51202 0x1c9c17b8a2f0c0e 0x39c07480e310ca))))))) (q (q (q (q (q (q (w 0x6c4417861702ca 0x271c4a281df0766 0xbaa1d9c80f090a 0xc343f6835b0c8a) (w 0x120c2408519066e 0x38c07480e70e96 0x117c25789fe85d7 0x252448086070826)) (q (w 0x106c2a3857b027e 0x198c440840f06fa 0x20bc17588330bfe 0x1f3c3aa84750362) (w 0x219410e880f02ca 0xbae07380e901c6 0x14e21adc07907dd 0x181c20c819f07d2))) (q (q (w 0x21d41f688611202 0x1d542bb857b027e 0x3a407188650f9e 0xfa61ab816501ce) (w 0x5c40ca834103e5 0x20cc28c8c030692 0x19e44b9872707d2 0x5943e984830902)) (q (w 0xbac1ab8865043a 0x39c3a583b31076 0xd0640780e301d2 0x17821d9c1df03e5) (w 0x5c40bd85210692 0x120407380e301d2 0x21c1a043e98906 0x5f41f488328683)))) (q (q (q (w 0xfbe0b88c0287d3 0x3a40ef89450c9d 0x316220cc0e701c6 0x20ea20dc7c107d6) (w 0xbae1a0841b05d6 0xbac257c21d0d2d 0x39c07480e310ca 0x5aa175c3410f3a)) (q (w 0xfa4009808506c6 0x1f4c10e81f302e2 0x38c432841902ca 0xbac1a080e701d2) (w 0x219420c8a2e8a43 0x184407380e901c6 0x1c9c0b2834107f2 0x1ec17b43418a42))) (q (q (w 0x219417585210682 0xbae07480e301ce 0xbde0b2821d0865 0x2fbc41d834183d2) (w 0x39c07480e310ca 0x1484043879c8a43 0x72420c82f68a43 0x39c07480e310ca)) (q (w 0x9f45a087ec8c13 0x264c35e893d105e 0x20cc07681870bc2 0x77c33283ef18ea) (w 0x311c21985771232 0x594240847f117a 0x874304879d05d6 0x39c290874b10ca))))) (q (q (q (q (w 0x2462290c0e301d2 0x594290801307d2 0x3a40718865043a 0x148617581b701ce) (w 0x14aa2f0c21d0d05 0x67c22e84ab075e 0x14b42078b1706a2 0x20ec33c83330ee2)) (q (w 0x119410e85c31422 0x15e40db8615105e 0x21943e787550902 0x1a3c430852105d6) (w 0x15ec48086730aee 0x3a4073874b02ca 0xd2417c419f81c6 0x20cc22e8461085a))) (q (q (w 0x14f43bd80f1075e 0x59407380e301d2 0x20ec0db852105d6 0x67c3ce84190836) (w 0x39c3a582eb10ca 0x268a078c0e301d2 0x106424e81b701da 0x3c441588bd0f3a)) (q (w 0x38c432848108fe 0x234417580e701d2 0x20aa078c1650aee 0x21943ce85210082) (w 0x3a407380e302ca 0xfbc3198246833f 0x10640cf8cb51066 0x181c2bb886110ca)))) (q (q (q (w 0x6dc33c8165027e 0x38c17580e701d2 0x21c0788bef1076 0x10640dd40f181e2) (w 0x594078801307d2 0x39c07480e310ca 0x9b404189f481e3 0xbac3e9827304e2)) (q (w 0x2fc1f140f181e2 0x300c0b881910dba 0x38c078881d10ca 0x203a0cfc0e901ce) (w 0xdfc0ddc727013e 0x59441d86791082 0x219410e80f1103a 0x9b607480e701c6))) (q (q (w 0x59413683b31289 0x39c0718865043a 0x1054117426d81d2 0x6dc0d8880f105e) (w 0x874078881d04da 0x3a407380e310ca 0x5c40ca833b0fda 0x120c24085191806)) (q (w 0x67c00980e701c6 0x11c4009419582ca 0x27c393419f82ca 0x3a40718865016e) (w 0x8be078881d01ce 0x13a41a384a918e5 0x5943e7875508ea 0x21940c280f1103a)))))) (q (q (q (q (q (w 0x20cc07380e901c6 0x15e4417426d832a 0x2d1c20a880f04da 0x3c440e88650f2a) (w 0x39c07181951066 0x1042136c16501d2 0x27c138c80f082a 0x2dc393821d02ca)) (q (w 0x23c303867f04da 0x2194078881d188e 0x9b607480e701c6 0x20740b2857904e1) (w 0x38c432821d01e2 0x115a138c0e701d2 0x8bc41a81df0fea 0x3b40d182dd039e))) (q (q (w 0x11fc45e849d0f3a 0x1d542408475090a 0x1614464826d0f9e 0x150c20f82271076) (w 0x203c1fc85f50cc6 0x9c441785ff082a 0x20cc0b28865043a 0x38c078881d032a)) (q (w 0x20bc0cf80e901ce 0x38c432821d04e2 0x6ea0cfc0e701d2 0x5942ff84150846) (w 0x65441980f1103a 0x3a40718865043a 0x6c441740e381ce 0x2292071c19f01c6)))) (q (q (q (w 0x5942e240e783be 0x3c6174816e81d3 0x9740cac9e90bd5 0x278c5a7419f81c6) (w 0x22c45f846108be 0x25ec3b080e304ba 0xdac0db408b833e 0x21c2308b4f0702)) (q (w 0xe743df408b8116 0x654045419f8de6 0x286a045c0e304ba 0x656043808304ba) (w 0x25b44d284311029 0x6ee0b2824b0d0a 0x23540dd83f70f5d 0xb8432b864d0c22))) (q (q (w 0x25b409787d48377 0x6ec3a187b11042 0xdbc0d885a1129a 0xd3c04e82e10142) (w 0x4c27880790116 0x21c1868165032a 0xeec05e85a48377 0x22c4298bed0ea6)) (q (w 0x6ec0b284f10106 0x23fc1cf41bb861a 0xe1426d41cf88ae 0x89e1d3836904d6) (w 0x2f4a0ddc1bb13d5 0x186405e816501ce 0x6ec4298bed0ea6 0x9740b281950026))))) (q (q (q (q (w 0x32073c0830116 0x934104817100d2 0xaac1cf863b0c22 0x36403c834f04ee) (w 0xeec0b28bab0026 0x22a450080bd09e2 0x26bc4298bed04ba 0x8220cac3090106)) (q (w 0x115c00686570c22 0x28040ca830d0676 0x22a400983bb017a 0x2eac4d7885317da) (w 0x13c4041825d02ca 0x1a9422b419581ce 0x2fc0298165061a 0x6ee0b289eb07b2))) (q (q (w 0x2ec22389e508ad 0x27ac1a7830d0676 0x39c27880790116 0x25fc00940e7832a) (w 0x65403c81650376 0x8a009c0e7010e 0xae416787af082a 0x9dc0e74023869e)) (q (w 0x8c183830b061a 0x4c05d86f30776 0xd3c0ca80e700a6 0x4e27880790116) (w 0x13c4011c34f01d1 0x4c3a9853504ee 0xb52009c08b0106 0x28ac5ac40e78812)))) (q (q (q (w 0x9bc1638368832b 0xb341b781b08377 0x2e040dd80e7039f 0x6545af40e78026) (w 0xae4045834f02ca 0x22e07380350812 0x39e045807b039d 0x22c03d81bb0efd)) (q (w 0x8a045c40901ce 0x4c1d5809504ee 0x13d2009c08b0616 0x9d2011c1b10cfa) (w 0x38c4ec408b81c6 0x656071888881cf 0x276a0ddc0e313e1 0x38c55f41cf81c6))) (q (q (w 0x2607180088413 0x1622002c0e30009 0x38c59b422f81c6 0x9ae0718b2a8497) (w 0x2eba136c0e31675 0x38c3b9427181c6 0x9d6071828884e7 0x32a2144c0e30b81)) (q (w 0x38c65e42ab81c6 0xb36071888a858f 0x189a16ac0e313c5 0x38c55342eb81c6) (w 0x3ae07180ea85f3 0x162a1a8c0e31929 0x38c361436981c6 0x546071815086d7))))))))) (q (q (q (q (q (q (q (q (w 0xcba1b7c0e313b9 0x38c5fb432f81c6 0xe760718594870b 0xe221c8c0e30721) (w 0x38c03f438981c6 0x35607180d480ff 0x1b21cfc0e310cd 0x38c118406d81c6)) (q (w 0xe9e07187408463 0x30121d5c0e30c59 0x38c53843b381c6 0xa9e07182a687d3) (w 0x5321f7c0e308b1 0x38c650414d81c6 0xcae071832a87ef 0x69a083c0e3020d))) (q (q (w 0x38c0c641a781c6 0x26e071809a831b 0x70a1a9c0e306a5 0x49c25c40e381c6) (w 0x24641be8c6e8387 0xdf633185ff0866 0x92c009c0131559 0x8742cf44098ca2)) (q (w 0x106e10e899e8833 0x109412a82571335 0x10961eb801284af 0x39a12bc16504ad) (w 0x94c1fe431f863e 0x6dc3e4425384aa 0x95c4fd864704a6 0x94c043878e84a7)))) (q (q (q (w 0x95e1d7810884a7 0x94412985c50f89 0xc02128c16504aa 0xbec11982538106) (w 0x25c212ac12f0996 0x1eb430e8c550222 0x132c119821f05ae 0xbec15f84d7009a)) (q (w 0xfe42db85f5009e 0x13340a485770cca 0x1e3409780f50a5e 0x4460b287b704aa) (w 0xbec265812f0465 0x1ea405f86d28293 0x6cc2d742338f9a 0x130c21981ad02e6))) (q (q (w 0x2f40f388630112 0x2bc37d408984a2 0x1e8c20c884c8367 0x181c12443018f76) (w 0x169a09fc165027e 0x926128804f009a 0x314065862f0eb5 0xf660b283d887f3)) (q (w 0x1d743b38319088d 0xee4160441982ca 0x10b61dc870e8583 0x22b2218c3bb08ad) (w 0x1d62223c4230446 0x198421944598516 0x1cba23ac1650f76 0x59426143d987b2))))) (q (q (q (q (w 0x12060b287e288ff 0x1bba068c16501a1 0x79c0d9448382ca 0x12760b28688890b) (w 0x9320b1c16502c5 0x594123424d82ca 0x74e0b281d2848f 0x1dda0dac1650369)) (q (w 0x5940ea44c382ca 0x14660b288f083ab 0x1582290c1650ef5 0x5942ba453582ca) (w 0x15860b286b88a87 0x15ea2bac1650aed 0x5942c3457782ca 0x161612885ac8af7))) (q (q (w 0x186a2c3c2510bbd 0x944000458984a2 0xa1612882848003 0x2a022c5c1650b25) (w 0x5944e7459382ca 0x167e12887848b2b 0x2022255c2510955 0x5942c745a582ca)) (q (w 0x169e1288c668b1f 0x31ca2d6c16510e9 0x59443b45c184a2 0x17160b2887a8b87) (w 0x1c22efc1651231 0x594297407184a2 0xdfe0b2837e8a5f 0x225a2f5c1651121)))) (q (q (q (w 0x594360460982ca 0x185e0b288a68c2b 0x23021ffc16507fd 0x94416c461b82ca) (w 0xb0e0b282c285b3 0x422d8c1650b61 0x59446b401182ca 0x168e0b285a28c3b)) (q (w 0x2432313c16512dd 0x59411c462d84a2 0x18ce0b2891c8473 0x23aa31dc1650cc5) (w 0x59426b464584a2 0x13360b284cc89af 0x23da327c16513bd 0x594350465182ca))) (q (q (w 0x19b60b2875c8cc7 0xfb233cc1650ecd 0x5944d543ed82ca 0xa360b2828c8d0b) (w 0x1df230fc1650c3d 0x594219468982ca 0x51e12881468867 0x3152268c16509a1)) (q (w 0x9443c4469182ca 0x1a860b28a528d33 0x22920d6c1650359 0x5943c546a582ca) (w 0x1b060b287948d73 0x156a16ec25105b9 0x59453b455b82ca 0xf760b283dc8d87)))))) (q (q (q (q (q (w 0xd72225c1650895 0x59454a435d82ca 0x1b760b287bc8da7 0x7b2247c165091d) (w 0x59419241ed82ca 0x10460b28410864b 0xd1a377c16513ed 0x9441ac434782ca)) (q (w 0x9440b2841286b3 0x104e0b2844e84a3 0xc5221ec1650879 0x5942f6431582ca) (w 0x1060b28040889f 0x210213cc16504f1 0x59440245ed82ca 0xc860b283208e07))) (q (q (w 0x20b22dfc1650b7d 0x5942ff470b82ca 0x1c460b288168bff 0xdea0f9c16503e5) (w 0x5942fb437b82ca 0x1760b2805c8bef 0xe0a1bec16506f9 0x594044438382ca)) (q (w 0x5960b283008113 0x74a166c3d10599 0x1c7c180ca930bea 0x1cb238cc7a310e6) (w 0x112400f471f8166 0xdbe1ba836e803f 0x8da0d3c1a707ed 0x290c39843758392)))) (q (q (q (w 0x1bd637a81988e4f 0x146a397c6970f19 0x18442ef81b5030e 0x26ec424451b9526) (w 0x1c8a399c7a10f72 0x21ca3a0c5a90d96 0x3fc4a8474b837e 0x1d760ef84328eab)) (q (w 0x143a118c23108bd 0x23c297867f0912 0x1d9604e85a08ec3 0x154a3b3c0770c31) (w 0x4bc3dc47739966 0x1dee00e8baa8eef 0x1df604e80771755 0x155450c84e90999))) (q (q (w 0x1cf40d5874709ea 0x4ec32a860101ca 0x34c09381b1036e 0x4ee067826704ba) (w 0x1074325807915f5 0x15420d5c267081e 0x8740d588fb0b6a 0x15e43008a6b11b2)) (q (w 0x4e4072815502a6 0x84c3c88975027a 0x33c12c80d3024e 0x25d40d8813c8273) (w 0x96406981390276 0x87405340cf819e 0x4ee10e84b88273 0x21ca09ec12711b2))))) (q (q (q (q (w 0x122429641539172 0x12dc372821082ab 0x60c2c441ab867a 0x97617e88728423) (w 0x32ea133c4150c65 0x66c01142fd8bea 0x13360d181d48913 0x4b403844f581ea)) (q (w 0x16dc10784b90252 0x26c41fa40719526 0x1cb21cac265072a 0x20e4038435d86ba) (w 0x1c60f4823f03ca 0x5fc36880ad0e2d 0x5bc08e8150815b 0x2bc340411d82da))) (q (q (w 0x28404f89bf0c96 0x5243dc43f5810a 0x15562d086968aa3 0x20dc2dac07b05c1) (w 0x2d6400f89e68c67 0x27431983f500f6 0x47c014401f8b6a 0x7ea014c06300ce)) (q (w 0x692033c07b015a 0x21446c800d0172 0x19e00f8067013a 0x117a08fcad510e5) (w 0x2bc325852102b2 0x21c4f384df0216 0xf5c1d781fb010a 0x1efa0acc07b08c2)))) (q (q (q (w 0xa20d2c7170642 0x2141ea80e705de 0x5645e4846104b6 0xd44090415980f6) (w 0x37406d80d9015e 0x7ec533808511b2 0x17ac3ac861281b3 0x196c12f825916e6)) (q (w 0xf5c1e780e71362 0xcfc1a280d9075e 0x21403d81590692 0x117206cc067003e) (w 0x5c11b804106d2 0x21c19f80e7068a 0x5f436e40418016 0x2bc396872b0243))) (q (q (w 0x5f40f94159840e 0x8de05781e70e5a 0x56411b872f0361 0x7ec1a4801707ea) (w 0x21cc043809d0b42 0x7c03380d90082 0xfc014404180f6 0x1ab423083d501ce)) (q (w 0x10201fc00b010a 0x19c06c803f0672 0x8fc2df401f803e 0x59c439403f8d2e) (w 0x14e410e87b08083 0x1ec2033c53d04ce 0x36625382d3176a 0xc02073c19110e5))))))) (q (q (q (q (q (q (w 0x184c34080f503ce 0x1ce45d589a910e6 0x18020acc08501a6 0x181404f86810112) (w 0xb5c0ac87470186 0x21404e80870e72 0x26040e9408990e6 0x2a4c0f388630bea)) (q (w 0xb5c044807b0752 0x20dc04e8739027a 0x1442044c087010a 0xac2061c08f0cfe) (w 0x14da070c0e1032e 0x143c06b844d028a 0x2a442cf8587051e 0x15f414741458a8a))) (q (q (w 0x14ac0a283230c4e 0x19fc34d81eb03c6 0x15dc04786151202 0x1dc36641458772) (w 0x4a40e5820c82b3 0x8fc12485ab0d42 0x59e2f281e503c2 0x128405b81590e55)) (q (w 0x185205bc4490f72 0x21ca0acc70f1466 0x62c439416d82da 0x65e10e84808317) (w 0x1e7a11bc58b103d 0x99e3c987970b16 0x42169c21d0b29 0x122c40f40118432)))) (q (q (q (w 0x1eac04c87b68433 0xbbe10e85a285af 0x21ca19fc0ed03a5 0x10542b0434589fa) (w 0xd4605e88590f56 0x15d431a870b1405 0xea628f887286d3 0x267a1e7c1710379)) (q (w 0x48c5a4423d847a 0xd5625b835487ab 0x1c3a11bc2371015 0xd5c25643238646) (w 0x12061ab897287eb 0x1d02002c0051425 0x8741be448b929a 0x206c411882106fb))) (q (q (w 0x129c0a244a18ea2 0x12b610d8432828b 0x1c543d086530f45 0xdf43d144df8f26) (w 0x1e343cd87370f42 0x144626282dc89fb 0x21ca28fc21d08e1 0x7e40d9416b82d6)) (q (w 0x14862d084328367 0x6a4083853783be 0x106c3d3456182ba 0x26ec3c9441b8f7e) (w 0x21f22bec7ab0fee 0x5842ef40818102 0xba449441618ef2 0xca426142e98516))))) (q (q (q (q (w 0x4c01244c3830e 0xc7a2c3c3af0772 0x21ca145c0130516 0x1164009431f8c1e) (w 0x12b6256871488b3 0xb943794595808a 0xc3c21084548b3f 0x16bc3168698861f)) (q (w 0x1be20f7c30f03de 0x77c0fc8bd300fa 0xee4040802480fb 0x17bc03e40818fee) (w 0x1fcc07f80810c36 0xaac0dc407d8fee 0x1e8c10d851b0866 0x6e602280818e2a))) (q (q (w 0x6fa155c97510e5 0xcd201bc929006e 0x1a620dfc47908f6 0xc3c22085890786) (w 0xa143b885ae866b 0x3143e387628787 0xece1d98872818b 0x115654987fb0271)) (q (w 0x11e648f81e903a1 0x16ae20b821b0e25 0xa0a078c0f110e5 0x17141b883c7162e) (w 0xc34197870f085a 0x14f426e428385f6 0x4ac27784d2865f 0x1ca41b587048257)))) (q (q (q (w 0x157404c43718fae 0x1196232827d091a 0x25e27380970369 0x11d20dac1df0369) (w 0x21ca26ec70903f2 0x31ac160439b8736 0x1cd42c18a5c8583 0x11ec29c44ef866e)) (q (w 0x163440c447b88fa 0xef418a455d9086 0xe4a18ac01f004a 0x169431d8047094a) (w 0x55c28e4393843a 0x5c40ef81aa877b 0x293a2c1cb47008e 0x7fc02143db87b6))) (q (q (w 0x14ec04b8bba8087 0x2a34071821d03be 0x123204bc0b10bb2 0xd3c57245b593de) (w 0x1d7a26dc29309b6 0x32e06380cb0ba6 0x64416f82910799 0x111416a4191896e)) (q (w 0x133c38e429188ba 0x1b142dd42df8fe2 0xf4439243cd88ae 0xf4639e84870026) (w 0x1852222c54b1541 0x1fda22bc0ed0a7e 0x9640ca453f8c16 0xb7a2ddc25f04c6)))))) (q (q (q (q (q (w 0xb7e48086410bf6 0x10221b6c36d07a1 0x10741cc43d1867a 0xb52204c3570733) (w 0x536148814d07ce 0xa4622f89b90699 0xc8a05bc0b71041 0x5140124323878e)) (q (w 0xacc5164145803e 0xb7e16f87e88567 0x16f2118c3370461 0x2d9a000c0510002) (w 0x16c11d40518ef6 0x840198050869b 0x88402a814e8043 0x1dc3b64055915e))) (q (q (w 0xf1e4038baa829f 0x16f63b6824f0c01 0x262413e81bf05b5 0xb6e1db83b1062e) (w 0x184a302c0770e11 0xee41ff460b80ee 0x186e2c680248c1f 0x119c32f80f71561)) (q (w 0x14f434b852d0442 0x2a4c2fa81a3090e 0x1692233c5750d1e 0x1dc3a9462d894a) (w 0x53e403814e8c67 0x1a3231ac09f1199 0x1cb2320c31700ee 0x165c3cb464b899e)))) (q (q (q (w 0xdee4f0837a8ca7 0x196e1d7801310b9 0x1a0627484230d95 0x88c30b8a590a99) (w 0x1a6604786ab0846 0x1ab637483670df9 0x110e33c84190885 0x19e636484cf0db1)) (q (w 0x14ca32dc65b17bd 0x68c29e89a302aa 0xbf617e8a9282ab 0x13320a7c14f10e5) (w 0x2a4c2fa83f318b6 0x1b161098b248a67 0xebc22e840f0905 0x212417287068d97))) (q (q (w 0xda61d783688d9b 0x21ca372c3671031 0x17d429984cd0d8a 0x233c17c45339526) (w 0x1a8a175c26b05d6 0x1b1604e86a381a6 0x21ca07cc0f910e5 0x4d44394137826e)) (q (w 0x3f607e8872826b 0x21ca080c10110e5 0x5bc439418f831e 0x3fe07f887282df) (w 0x21ca0c4c18910e5 0xa5443941338266 0x17be2f78872852b 0x21ca389caeb10e5))))) (q (q (q (q (w 0x270c439472596da 0x45e08b88728e6b 0x21ca144c28910e5 0x306c43947419826) (w 0x1d7e5d888728eb3 0x21ca3bdc92910e5 0x57453d477f917a 0x1e264ce88728f0b)) (q (w 0x256a35ac15d0d69 0x2fa4439478b82ba 0x660ae80188f1f 0x21ca08ac15d0229) (w 0x3ac4394795975a 0x1e764eb887281d7 0x21ca3dec8b710e5 0xe14439440d881a))) (q (q (w 0x1f066148872870b 0x21ca3e2c92d10e5 0x57430f47c9946e 0x1f3e51c88728c3f) (w 0x21ca35cc15d0d71 0x1dbc43947d391ce 0x89611288728edf 0x21ca0b4c16910e5)) (q (w 0x125c4394107820e 0x2ae0558872892f 0x21ca1a9c35310e5 0x2a2c43940e381c6) (w 0x6360c688728fab 0x21ca1bac37510e5 0x2eac43947df900e 0x1f8e5b388728fc3)))) (q (q (q (w 0x1c6237ac6f510e5 0x1d54439471982ba 0xd561aa88728eab 0x38208ec11d10e5) (w 0x1df443940e182ba 0x4160ae81048efb 0x21ca0aec56110e5 0xdc43940438086)) (q (w 0x1460288872806f 0x21ca1e3c3c710e5 0x8443941918322 0xba617488728043) (w 0x21ca03ec07d10e5 0x25c43943d587aa 0x1c005813c812f 0x158600f8024827b))) (q (q (w 0x1ba25fc4bf0115 0x2f5a00dc0690036 0x1584392809900ee 0x1c09e871280df) (w 0x8405080508fdb 0x1fd6076874a8043 0x201645782210c05 0x12403c4150905)) (q (w 0x1a2c23640059142 0x10440d8446d88c6 0xeec00980948823 0x9dc22b468b875e) (w 0x1872404c05d08af 0x2024172461d82e2 0x27ec31c80951006 0x20263838a930bea)))))))) (q (q (q (q (q (q (q (w 0x1042135c02704d5 0x88c2bc8797083a 0x1d7a208c0450e2a 0x2036303824d02e2) (w 0x58a407c0f503a9 0x123c2f2812902ea 0x123e07a84a71526 0x7a4047880d0fc1)) (q (w 0x2036047880c902f 0x1aea037c06f0f55 0x1dc392481d80ee 0x5aa412c0bd04fe) (w 0x20b6093882b82e2 0xee41e586230f59 0x165a311c7c90586 0x20ce3d7882f861a))) (q (q (w 0x124413b898f0612 0x129c43f862301ea 0x1edc3d887bb1102 0x7243ef88170923) (w 0x72410e813e902f 0x55209fc491102e 0x170414781b118f2 0x252434d85f50d1e)) (q (w 0x2a4c2ba83230b8a 0x1abc2538881011e 0x1ecc3db87b10f76 0x4fe1a0813f0e76) (w 0x1edc3d881450f75 0x18520a2c73b0f66 0x74c1d180bd0432 0xf1c03b827f17aa)))) (q (q (q (w 0x7a42b0801f0392 0x27ec31c8a930bea 0x87421e871882ab 0x181c0f481c90433) (w 0x4fc0a28155011e 0x8643ef881c82ab 0x72405e83b904fe 0x4fc0a281e90ac2)) (q (w 0x94210cc08f0c0e 0xc4410e85450a8e 0x1fac42d8787062a 0x8643a8881b1046) (w 0x181c33f869b0d56 0x4fc0a281c9011e 0x12bc0d8413f82aa 0x4fe09f81558f7e))) (q (q (w 0xee410cc9e70f59 0x9463ef87c90586 0x72417e807b0215 0xee416082c284ff) (w 0x1934128827f012a 0x1ec43db81c9011e 0x9fe3ef89e684a3 0x2542e583b911b5)) (q (w 0x9443d881c904fe 0x13c0d0858484ff 0x3dc0948221041a 0xcd413f804d05fa) (w 0x23c549864d0b6e 0x1edc3d882510f56 0x1361a0873b0f66 0x7243ef87cf00dd))))) (q (q (q (q (w 0x29d2027c7b70f52 0x2272037c89f0676 0x1b0c1bf830d0ab2 0x3d42b0806f0f5e) (w 0x1be3db85750cca 0x10842bf84ab0a55 0x30402c86270976 0x88411185d10b9a)) (q (w 0x1a6c32685610772 0x2643d540f7811e 0x7ac0f180f700de 0x2a4c2fa849d05fa) (w 0x1cec3d987b7009e 0x1342b083b9027e 0x4f408f8232809f 0x3de3ef806f904a))) (q (q (w 0xe8a094c1e905f9 0x4a43ad88dd053a 0x7cc31c854702e6 0xee44fd86150a86) (w 0x140c0f1c21d03d2 0x13402780f70ac2 0x2f32027c1c9027e 0x1fac0b683630676)) (q (w 0x2f5404c811f01ce 0x1f7c319803d05c2 0x1ec42b0801f0392 0x207c094881f0f9a) (w 0x4fc026804f0f62 0x13e0e4814e809b 0x28ec398809f1031 0x13c4c1414f8c2e)))) (q (q (q (w 0x4fc0e480f705ee 0x13e02687bf104e 0x12d423581a3150d 0x5cc2eb85d10cd6) (w 0xf8c0f281e10d42 0x87441c876b0866 0x15d43328a930bca 0x4007876c81ef)) (q (w 0x14bc3fb812d184a 0x1a44180824302ce 0x16dc07b801f017e 0x13c6268a930bea) (w 0x209c3b588391086 0x4fc281804d0f7e 0x862000c4cb0392 0x3e4b086f30782))) (q (q (w 0x2584085404d8bd6 0x7243ef87b7009a 0x7240b289bb009b 0x167a027c08f0c0e) (w 0xdac3e780950b96 0x2fe3d481c905d6 0x2fc2d0899f0361 0x27ec31c8a930b6e)) (q (w 0x402789bb017f 0x1332027c08f0c0e 0x3d42478a930bea 0x1cec3d987b701ef) (w 0x4b602784cb0c1a 0x1c5c3d787690361 0xc04085836b054e 0x7243d487b701ea)))))) (q (q (q (q (q (w 0x5944dd813f8002 0x23c303804f025a 0x1343dd404f8392 0x13401f804e809b) (w 0x16fc0d8404d8362 0xdc405986de809f 0x13a046c08d0ede 0x402680bf03d2)) (q (w 0x1edc07b87ba809b 0x4a4027c73b0f66 0x20fa05fc04d0996 0x13c0f480bf15fe) (w 0x134265808f0c0e 0x13c09f804c809f 0x7a417e804c817f 0xd2436f40f7817e))) (q (q (w 0x1f5c0b8817b03ea 0x3dc10e81f3025b 0x13c02680bf03d2 0xdac18e40018002) (w 0x60008154809b 0xaa2027c1710789 0x2fe2b9856f166a 0x2a4c2fa84f50f6d)) (q (w 0x11f423b852c81ef 0x2fe1eb80be827f 0x1eba0aac4af0f9d 0x25843794167813e) (w 0x49c38941eb8a1a 0x8662c687ae841b 0x1eac4f380950af2 0x18e40e487df0f9e)))) (q (q (q (w 0x12bc3db87bb0c9e 0x88e2fb87ca8443 0x6c425780f70441 0x1abc2cb87ae8443) (w 0x68c40787ce8467 0x94654985f50f6e 0x181c20a82571475 0x94212bc08f0d56)) (q (w 0x1672128c1b1095e 0x1c5c3be86f30776 0x111425f857284ff 0xc4c1cb426d84da) (w 0x79c2f4428f85f6 0x47c3af8362853b 0x1c0c38b86d101ce 0x1ec43d7841506ce))) (q (q (w 0x16dc04786ab0f52 0x12bc4fd86471526 0xaa611082510af2 0x7c3d885cb03d5) (w 0x79c1c641eb8ac2 0x7ac03786330876 0x2a4c4fd85f50c72 0x7243ef82a90392)) (q (w 0x3dc0d882510442 0xf8c0af81d483d7 0x2a4c2fa81a309c2 0x6c425781ea82bf) (w 0x102c28b816c83d7 0xd3c4d183ed01da 0xf6c14981df06de 0x7ac11083d7017e))))) (q (q (q (q (w 0x1a3c54985f50346 0x2fe00082510aea 0x8843d483ef03d5 0x2fc04a82190002) (w 0x1edc3d589fb0c72 0x2fe25782510392 0x6c405f815f01ed 0x3de2fb87ae817f)) (q (w 0x15842aa8223034d 0x40f580bf0af2 0x2582000c1b10442 0x1c5c37980bf813a) (w 0x1eec30787aa82bf 0x23620f5c7bf0f62 0x1dc0ea80ed0bde 0x2a4c29a85f50de6))) (q (q (w 0x88625787bf0346 0x295a111c01f195d 0x18dc390425180ee 0x5a40b882468527) (w 0x132c23341698c22 0x43df87b30e76 0x16dc1a0841a848f 0xaa612381c91526)) (q (w 0x16fa160c0f303a9 0x2a4c2fa82c100e2 0x68c1548221048e 0x5f428740718362) (w 0x423687ae8443 0x15c424a83ac848f 0x14c40ef853b069e 0x118c0d18ab10a5a)))) (q (q (q (w 0x15d43478a930bea 0xb063ea87e08553 0x26342f7849909c9 0x1392188c13705a2) (w 0xc5612f825b027a 0xaa2119c2330f61 0x12bc123424b8496 0x40e4824b012a)) (q (w 0x92e03885750d1e 0x92c049821309c9 0x5542bc8501062a 0x55604e87248127) (w 0x84e038836d0001 0x9bc1ce83110fc1 0x24c16483d304ca 0x12bc11940938002))) (q (q (w 0x15842f080f68497 0x24c12582658346 0x255c46c40938af2 0x1ebc2cb830d151e) (w 0x99400081db095e 0x24c132824b04df 0x10543ff40938af2 0xb2607b80948553)) (q (w 0x17641d582030f69 0x28ec18683af08de 0x12dc3d887af0b2e 0x23c30385828407) (w 0x1c400081c90406 0x15e413280930af2 0x80e2bc82128127 0x2541ab839904fd))))))) (q (q (q (q (q (q (w 0x1ebc0d184150406 0x80e2bc81c90f62 0x5ac10e81710ee5 0x4d604981350406) (w 0x4d609a857904dd 0x1ebc1238415053d 0x8743b942038f62 0x9040b880950406)) (q (w 0x13ec4ae83d1061a 0x72409a857902b6 0x4d6049800100e2 0x18842c4829b0589) (w 0x7b404f87168427 0x12bc3d887bb0f56 0x7b609a824b026a 0xf7c04a81bd0405))) (q (q (w 0x13e460781df040a 0x64c1a585790abe 0x2574186824102e2 0x7b425b815b09f6) (w 0x403881c9026a 0x24e04980df01ca 0x72404f85a10e5d 0x24a06fc093007e)) (q (w 0x1c5a049c0df04ca 0x37e3d7893b0732 0x315c37e84090dd1 0x37c14e85e903be) (w 0x2540d1873d0136 0x1c40498579084a 0x15e413281c90002 0x177c2db823c8003)))) (q (q (q (w 0xb2206fca930b7e 0x3960e483750af2 0x25a438b80d507e1 0x68c54985b701ca) (w 0x403880930f52 0x410e80de8003 0x60d88001007e 0x1c600081c90041)) (q (w 0x1caa049c09f0aa9 0x1b7a06fc707090a 0x94439840e5932a 0x7a434b89830436) (w 0x315c0fd41358b7e 0x24c17f415b872a 0x18b415241938002 0x3da0f6c2c7061a))) (q (q (w 0xfe2b0803f0126 0x29f2049c0c70189 0x3163dd86d10652 0x26c06a8a4b0f55) (w 0x14342e780c0818f 0x7ee1bc854881ef 0x4a101c60901a2 0xcfc3f14205859a)) (q (w 0x90604e8766847b 0x91e3d886230f7d 0x181c125c479008d 0x40e48251811e) (w 0x129c5a5857c84cb 0x1edc3d887bf048e 0x19fc0b2873304ca 0x40e4808f0c0e))))) (q (q (q (q (w 0x1f242c382c2848f 0x72412887b10f7e 0x252123c2470002 0x92c0e481eb06ea) (w 0x724123808f0c0e 0xae418241eb8002 0x13a42d280d909aa 0x9943db87bf094e)) (q (w 0x199454985e50cfe 0x5942bb86730aea 0x23c3038733025e 0x3660f581c90002) (w 0x91e3df87a51009 0x121c12384790d49 0x59439980cb01b2 0x181c33f86ab0ce6))) (q (q (w 0x7ac0ed808f0aee 0x36600081930392 0xd420f5c4790479 0x2743d7843b00a2) (w 0xee438b81b7017e 0x1eec3d887bf0d02 0x23c35580b70ac2 0x946000823c8497)) (q (w 0x2a4c2fa81eb0495 0x36400081930392 0x3640a287be8497 0x4840f1884c828b) (w 0x208c42d87568243 0x2dc2b081450242 0x92c047867f01b2 0x91c3d841218002)))) (q (q (q (w 0x121c28f873b0f76 0x1aac2bb86730242 0x36405b808f0cfe 0x36612580010326) (w 0x10c416187c90d5d 0xdd437980950776 0x1aac3408717017e 0x1eec0e4808f0c9a)) (q (w 0x4863d880010f72 0x8421d83bb05ad 0x1a0438b8561017e 0x724090808f0d56) (w 0x1eec3d880010f72 0xf941b280728243 0x1ce1cf854b085e 0x2743a581010199))) (q (q (w 0x1aac34087170242 0x1ee43dd87a9011e 0x80a080c7b10002 0x35c2ea85a70d26) (w 0x12a410f817902ea 0x174c33f85b70ec2 0x64c3db808f1526 0x1ecc39d80d90aae)) (q (w 0x4bc3dd84e90f62 0x48600087b90202 0x1a4c101841502cd 0x1a0410f85dd0e2e) (w 0x174c35585b708d2 0x121c097808f1526 0x3642ab81930242 0x1ec400087b90f76)))))) (w 0x1218202 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1925175),(2,69823362217048873356296358),(4,98967590600843),(6,79174099320848),(7,75874423218240),(8,3367551376800496292246586264113355109792301090),(9,127008090284239),(11,12214255649),(12,126455045496879),(13,70428415458710738643058833),(15,1761313),(16,1053968770534916142),(17,1099004767009914994),(18,1753174),(19,995415378846400626),(20,7674746338161263214726),(22,13355929156955451023407),(27,8634116669622705242158),(28,9187564043226247241842),(29,1035928528602734689),(30,1008889889078911009),(31,7717969953),(32,96768433111086),(33,1121496923871535150),(34,123707273224246),(35,175926222979104),(36,130873009199294453656182826),(38,5030634336813785197584825958539297),(39,1085491218274721841),(40,128656753115182),(42,21344475568940191071340676689132027746498839878021561696141329),(46,1396182408629633049),(47,62129588273200),(50,1441218405574377497),(51,14020534368863962103899),(54,9187564045424062472386),(55,72846045394676508908699681),(56,126457729179694),(57,5050891985803742230981981676642418),(62,2765619114740799493365637047622001335285956640),(63,75264524660127115255603394),(64,41210936204776784217576136015971008544),(68,15034146973),(69,116561924391106),(70,4888630234907359226228053983477793),(71,413),(72,1080977169931173935),(73,1360219033223684131),(74,14362787926),(75,5050916748230382704392726963929120),(76,56630755123279),(77,1121520016166502557),(83,29058629674),(84,238051448553519),(85,824250549150687278),(86,702645114417455129),(88,119309226369078),(90,123155772473377),(91,128657893703713),(93,123155504037921),(95,10537345088),(97,62129655382064),(98,111230030490278441381265455),(99,7464543300827229920885054571544623),(101,15704399907),(102,106663836205190),(103,127005069754502),(104,53332488683552),(105,15234842758),(106,1121520015293784209),(107,14905419600110310195234),(108,136355549806647),(109,106664238858374),(110,106664775729286),(111,96722699348041941914230839),(112,72542227582859300689723439),(113,9187564043225642967086),(114,8486150854381987700768),(115,132503030603822),(116,5839142982),(117,98967590600750),(120,8634058125027579314222),(123,8215222669785458896217411223257104),(124,100616656707630),(125,1040455771018895529),(126,100616522227758),(127,127005875298350),(128,1080987060166647854),(129,1040438178900009098),(130,127006680727599),(131,8892371076209278074926),(132,114859759901112006355722272),(133,136351656902713),(134,1085491219684065304),(136,8485984209099603574831),(137,12215066710),(138,75264524655623515695136815),(139,12416524334),(140,1053962166686457949),(141,74962256293718162583183475),(142,101716906524718),(143,132502560841774),(144,1080987060166647840),(145,1040455771018829939),(146,128103306305670),(148,544992184123187247),(149,199018786078765),(150,72846267147421309783646255),(152,14021083914129426309149),(153,95119232557102),(154,136347159896119),(155,129204093018158),(156,29058670634),(157,532522),(158,1597611),(159,203417369485362),(161,100063209406518),(163,386577386038335467288713041540026365902877),(164,5755866086190589935663),(165,5608458752491461664792),(166,1121520016971808913),(167,1116958684795830304),(168,98967926169768),(169,132506923147310),(170,106663165083694),(171,1941675),(172,72844274430684240670031904),(173,9187491976833364066328),(174,72846303851787962955448352),(175,4295196696),(176,292766964282294301),(177,1360113478899417126),(178,11807033231835310981152),(180,130870463017187526245277742),(181,11812552750),(182,11812519982),(183,11409866798),(191,702645114417717281),(193,123616834470152191827386402),(196,97318390079534),(197,132503030833198),(198,810745249437671470),(199,132503030800430),(200,5050916748231563705905338003636270),(201,942135),(202,9150666051479267770566),(203,35737819152409),(207,1116976276310638656),(210,1116978477213122624),(211,1121528813467484317),(212,127005874454574),(213,9187564043223495475315),(214,292759817054060569),(216,1925234),(217,1441218405574352921),(218,1441253589946695712),(219,1794162),(220,5030631860934666042184580809015328),(221,1085491219483205826),(222,35737886392352),(223,1657386792058101839),(225,1400892),(227,126458200187019),(230,114856808354507317928738876),(231,1121520016837673154),(232,9150638968851023798327),(233,170428060852262),(234,170427993702438),(237,1080987062314065952),(245,767597786613242975199598927918),(246,41376907165040857810478445445845491819),(247,479134189942218013732409561801003679088665),(249,35738154893360),(250,1085491219214647472),(253,13724918087124272226356),(258,136904701567183),(259,8855491117553982603328),(260,9187564044875917402320),(261,1116999372497830022),(262,1035927978846306347),(263,21072674866),(264,2292159898610742275262346529480738),(265,67797402372311843970821542283622080588),(268,103371200875437519637438528),(271,172627016982570),(272,13577312604388730609711),(273,981884784795123745),(274,8597119600882812846126),(275,9187559539076394303699),(276,1117015862554853409),(277,107212853936161),(278,1548444),(279,9187564043225978830963),(280,16175079631),(281,8855446081557708144672),(282,792356585258722879859044245536),(283,569520125960471728564357226575),(284,1020135437826175646525613670425),(285,11142315362309238030383),(286,1396244531103850542),(288,131951932678256),(290,508942496047685664),(292,1751943688910815250),(294,1441187618644951072),(295,544988887333396512),(296,170428060852270),(297,12282208320),(298,6751990266170905722927),(299,1121449639636639776),(302,129204227285038),(304,12618117938603604238415),(306,1117024653345742880),(307,569518312129322200471960215606),(309,72846082648517507167043698),(310,75264524520495183090098290),(312,1013426478418247825),(313,1085484072456282306),(314,121510599155912),(316,927827290380238880),(317,56826586155609843855182518111602556934),(321,33068805254270961505160498141812225759252645675014),(322,36272091640008665385730100),(324,810744701494034478),(325,8671010169866900070594),(326,8634058124472252817472),(327,1121528814138826959),(328,8855450586256848289936),(329,8043483056850111832097),(330,64685206127272410330783790),(331,1121528814205984817),(332,1657386792527667271),(337,11437526291494759424041),(338,8560329705974331482318),(339,1085491219952844953),(340,75264524642039040473309216),(341,1040455772025577518),(342,12987016787981905887309),(344,6494010602255776055430),(345,8892384607351407771849),(346,123709018415241),(347,131951059410991),(352,1040455772629188654),(353,981838050986819616),(355,1121520016233611421),(357,119857304617050),(361,4464630028177733255200),(362,1013431426891710658),(364,34155844189827212092129309),(365,4103816289599820338179000673535831432927764512),(366,2434168959229534263086085529010210),(367,15385638519647163875406),(368,123155772538913),(369,277331515939638287204440408098),(370,1540297598853234713),(371,1117012562409168989),(372,70730683825120790692945966),(373,1085491219684409501),(374,72845454887184323332800541),(375,11806956639300933394464),(376,103372308143979643743690822),(377,1121528813870227632),(379,4362534944),(380,1013431425616593053),(382,56628607377455),(383,15705260147),(384,3758546982),(385,58829979639837),(391,1585320400450592800),(393,132506252238926),(394,15839617219),(397,747788327911663241658595860570),(398,9150287701274698194977),(399,127005874331694),(400,66528171753501),(402,436899197003243549),(403,9150593952648576835612),(405,8892344074953217671325),(407,1711434386572673089),(409,1711434386572542012),(410,123323420653510604347793440),(414,136905372786883),(416,66524816007200),(418,8670843514138551255086),(419,8295785334684867015603541810364448),(422,91277847448051572065820689),(425,128105185640494),(426,9187564043225038725166),(428,6368924221690398223423438432845830),(429,9150562459341049888951),(430,1117024659453141020),(431,871584749101432061770966245408),(432,1540284404713799705),(435,14021083914121373245469),(436,8486484177935997493335),(437,1085491218274820249),(441,9150666050926625734753),(442,118201795403822),(445,74962256262181967859818550),(446,297140067983796383705699991584),(447,63778184716348),(449,8264961050187745640480),(450,824257699667869742),(451,7859263338288086687922),(452,8892375600152152965314),(455,517964540790104134),(456,616566985646772394158334738626),(457,792356888744416792031225454624),(461,128655142477870),(462,1067469673812541634),(464,188022394642514),(465,188022394642502),(466,188022327492678),(467,75264524642107217510154355),(468,1121528812326428718),(473,9150670557824788332590),(478,132505111232683),(481,4561019642237964655326467752102384205079838754),(484,1013429776818602129),(486,106394327545140722933628960),(487,97311141593120),(488,1121528813870309583),(490,74962256293718160434946094),(492,544988887400505376),(494,96723215838844014482128951),(497,4362469408),(500,1013424278791012509),(503,1121528813467689154),(504,113259361861679),(505,63229099696175),(506,522480784801194013),(507,1121528813467697346),(508,1612415116274950179),(509,8560329705974331457736),(510,190221619183690),(511,508960090113040416),(512,508965587939713103),(514,8633778871607937736737),(515,1540287703248683087),(518,9187564044324550647854),(520,129207717249078),(521,544998783407841367),(524,37222724827711275799777736282075684896),(530,1121523315909517519),(532,8043483061248158343201),(533,1008885490630311969),(534,544988887064903712),(537,35738154893344),(538,70730425570698807533633583),(539,1121528812863414441),(540,75264524642109967228846195),(541,123155503128600),(542,11806425149670160793647),(543,12618090910408166268998),(544,12987052816778052313120),(545,4543789651820224096652555698495520),(546,1121513417552896114),(547,4464630033127078887453),(549,62129386946608),(551,70730646652354481600380956),(552,1585320401323098192),(553,1585320401323098144),(554,1080992560946094127),(555,8522940745992001486887),(556,9150666051479267893455),(562,886401642377608698104321269817),(564,194621209362531),(568,7181140015),(569,15705333875),(570,1080949679992537120),(572,74962256307204762141925431),(573,25502195772),(575,3758546994),(576,544998782938046493),(577,63228093358167),(580,1099004767009390643),(581,114856808354510624919879776),(587,1085496714423746606),(589,13577312604387052888081),(591,58827899027503),(592,594281949282111827414069288992),(598,6715317440110033027104),(600,35737282256913),(601,931039717331005828323848421448),(604,491562),(606,103371644007129452095668311),(608,1080939785864208416),(609,124523824041332731275378705),(610,2434171436923296868805242958258210),(611,74962293200719305290121384),(612,9150666051479267508390),(615,14021083914120836374557),(616,8634058070595042140224),(619,58830449360938),(621,61481845719324408449308839558192717922),(622,72541305245642419192995872),(623,594281948618308287027233603616),(631,9150670556728431222991),(632,1499222),(633,136905640812658),(635,277331515939561726010775109666),(638,72544183072825357082476576),(639,8486466158589753491590),(640,131957301805228),(642,15235178610),(645,1085491219147350155),(646,1540284404713701401),(648,19940732411275648207664600480171327522),(649,1693419987324829752),(650,107212048482320),(652,36574286084320138514333728),(653,74960116079530312219459616),(655,7181180975),(656,85766269501472),(657,1666451723256750181),(658,75264155630656302309892268),(661,1693419988130267224),(663,26391433527334),(665,128658296430647),(667,101715295084576),(668,208914994790460),(671,9150512885652033036366),(672,1053921485226065969),(677,136905641074802),(678,208914994659388),(679,8338887703498350567538),(680,8633778838071021142063),(681,1441187618913386528),(685,36573585126074030047592480),(686,846825948758500339643409162319),(688,704545),(689,59379802406954),(690,9187564043225643262066),(698,420),(699,416),(701,424),(702,11807033213143613030432),(707,1040445321497026649),(709,4243215057748501389391),(710,12618090917005437362255),(711,53332488618016),(712,136903225057395),(713,1441218405574549536),(714,8301854524039366098976),(715,53332421509152),(716,1441187618443493401),(717,132505044328562),(718,34760196396652087829258272),(720,1278013),(721,96722588789153246367678496),(723,1824012831176761416),(724,1080992568462647392),(725,3579078218552036376605),(726,66528171753532),(727,15089887040847405711394),(728,75264192533088968766881824),(729,62126769430560),(730,108208048306892169431007289),(731,3547451),(732,13355951674953587875887),(733,136355549864131),(734,74961444218093568562749472),(735,7717978167),(736,1837523630058872904),(737,544988887132012576),(739,1040432681274646643),(740,3514653),(743,3318049),(745,62129588420650),(746,14794739135668052885538),(747,3187043),(748,1121528813870317752),(749,15571148995),(751,35738154827808),(753,1558308699096408093),(754,3547439),(755,282280554095039643588122443794),(757,544997684231733304),(758,66528171794461),(759,129203757473838),(760,75264524642110517722882162),(761,7600743172037384085561),(762,3547447),(764,3947895998738730450991),(765,3416379),(766,108211921663782136115421222),(767,62129588371516),(768,119856029548634),(769,1711429987989159996),(770,131950455947288),(772,63779258589276),(773,126454105981030),(774,4464621008333423632416),(776,3547457),(777,126453099315302),(778,66527433523256),(779,53332219789341),(780,131950657454192),(781,12618536779966422147151),(782,93463790362641),(783,8855085709465080946720),(786,36574175444396339576037408),(788,3481935),(789,3514703),(791,13208332681419566997542),(792,3383639),(793,123155571097696),(794,986401574602121294),(796,3514711),(797,63779258589244),(798,1080992567254687822),(799,648584874647511056),(800,8855423527818128662607),(801,1085496168627699915),(802,15052993577442018517068),(803,3514715),(804,35737349390365),(805,940939013525921902316537864283),(808,53331682918429),(809,8043600124601229033504),(810,128652122570858),(812,175926222979120),(813,9150593980686123450457),(816,131951865233469),(817,3948067152569081397327),(818,3449191),(819,130306088231117),(820,1080930438875078768),(822,7895909108658951815200),(824,2974017),(825,3416427),(826,3481963),(828,940939013525822823126883196944),(829,53330676416541),(830,15705358563),(832,1711429987989200925),(833,491570),(834,74962256262181963698995232),(835,172630506594333),(836,508942496047562769),(837,8523328107238746955801),(838,131956093272176),(839,3449203),(840,170427993604115),(842,940939013525822837421339729974),(844,1121497468794830877),(846,1085497266461343889),(847,896338109720951381094214139946),(849,9150666051477119778950),(850,508942495779250208),(851,75264487744095128357601395),(852,35737349365777),(854,940939013525822823127420133400),(855,1080977166776803392),(856,8486466158589753491595),(857,85768417288256),(858,69520023853918001791131695),(860,8855085709464812511264),(861,74962256289166179007397944),(862,108203325485551235583762470),(863,3579078226249758539805),(864,508960090381361184),(866,9150666051477119934598),(869,1013373144184594519),(870,103372308216037237177638982),(873,4543789635498434097596882393235481),(875,75264524655616365983866994),(878,481920897947926575),(882,940939013525957965198954225693),(886,83572145831960),(887,508965588275159088),(890,72542301482440429887447086),(893,1441187618644819997),(897,7600495458114020311057),(901,63228026224727),(903,53332220182560),(904,517973337956999210),(905,1035927981262946350),(911,8855139778499468075025),(914,106661890015278),(915,1116978479695863836),(921,11807033228536776048672),(922,132502762340398),(924,100064820248630),(926,1695939),(928,873799495061684270),(929,106393515591103980252037152),(931,113258959781966),(932,8855446047466539458593),(933,128654001651758),(934,8855121781696299016225),(935,9187564043226246914162),(937,123154564431968),(938,9187564043223428407342),(940,106664909946926),(942,101709188136992),(944,34156139364758386114945066),(946,1138749),(950,136348703965304),(951,1085474173093027886),(952,208914994782253),(954,9187496482082192269426),(955,128647155802155),(956,4362420253),(957,127005875322926),(958,113809990819886),(959,1044962122311065646),(960,486439341653360672),(961,1711431637659377756),(962,8486331036855090610223),(964,11409891374),(965,8486331036855090683951),(967,132503433453614),(970,127005405274158),(974,11812298798),(978,62678673104960),(986,9187523502580377649304),(990,132502762119214),(992,1040432681274720302),(994,129206509297710),(995,11142342363015744405542),(996,120410415300654),(1001,8523413693231168675886),(1002,1040455772629164078),(1004,71032915262005098922950770),(1009,15704834094),(1011,1117021358501781547),(1014,126456924913710),(1018,128652121849895),(1020,11585672299650516713519),(1021,1080992560945946667),(1022,9328656412),(1023,75264524642039040540418080),(1024,8486466127797655748697),(1025,8634040080387332194393),(1027,63228428902487),(1028,4746655840236887373729822247682103),(1030,608021687581392928),(1045,11408908334),(1046,3288711211),(1047,114905475407904),(1049,981899624241954848),(1065,12282052632),(1069,9150621011627119288416),(1074,98967590600768),(1076,9187564039927309738191),(1087,3481959),(1091,13893189703),(1094,8486511163792654278743),(1095,106664977424541),(1100,103371644061172647422779471),(1104,124806650757288),(1105,1085496168627437740),(1108,106664641511558),(1110,36574249231379233027620896),(1112,1116978477548707933),(1114,109962371203209),(1121,132506252411087),(1122,9150666051476381581446),(1124,3514721),(1132,9262121024),(1133,5906292806),(1138,1080949679992873053),(1140,12765664871794137030735),(1143,1085496168627699919),(1149,21072674858),(1150,9150593984536427307062),(1152,3416445),(1153,11585609206368605454383),(1154,8993325120),(1156,1121530462734590009),(1161,1117012564825276509),(1163,127008023118031),(1173,8486484121853924925523),(1176,1035913683047817277),(1180,15503745190),(1184,8634112177563386011744),(1185,136354139783288),(1187,1117015867252990041),(1190,123159933321309),(1191,131957301846188),(1193,13960241230),(1195,127007553347719),(1202,1085496716705276043),(1203,9150620989088540139584),(1205,227055057428550),(1208,29922832695026112912244742),(1209,544998782938005533),(1211,188029843734615),(1213,13960339591),(1217,1116976274834137143),(1220,12987016787981905813536),(1227,120408737497116),(1228,136352528539703),(1233,1396179110161997862),(1234,8855446079355061403737),(1241,1085491220020134095),(1243,1080943079768596527),(1245,1441218405574565920),(1247,14697939008),(1248,981897974974750798),(1253,1657386792460615728),(1254,127008023109834),(1264,1116992769656299574),(1271,136903694032953),(1277,428),(1278,1117016417008984216),(1280,100617260679225),(1283,9187491977384999534737),(1289,8523413693231168536710),(1292,136904701403248),(1298,12281151512),(1299,15101239504),(1302,1085496168627806416),(1304,1121528813870252208),(1309,53332421574688),(1310,113260167282749),(1311,1053955567737233451),(1313,702645112874147868),(1315,13577348635934797389872),(1316,1117005966950203439),(1319,1121528812863561843),(1323,136349979033720),(1325,1085496168560730313),(1326,132506252337354),(1329,8634112154473641828406),(1330,1711434386572533789),(1332,1053942371987087403),(1333,13087727702),(1334,100066095317046),(1340,1121520017039089872),(1342,111230030490278440240414767),(1343,927820697337643055),(1345,12322906976431257542726),(1346,62126769283089),(1351,129206576603275),(1353,432),(1355,70730646931632093517660294),(1358,824212062485094428),(1359,235851418918986),(1361,117269494144196338226946082),(1364,1558304301117038671),(1365,100615784054812),(1367,1121528814205984976),(1373,15101263953),(1379,122105197422654854925770786),(1380,123155839500384),(1381,127558852591655),(1388,123154295685148),(1391,1441187618040840209),(1396,9150598488137800417432),(1404,235851754463306),(1405,66498742345067553988214924),(1407,1441214007528063023),(1411,9150566928848098377817),(1413,1040438178900009117),(1415,131950724382748),(1417,127008761258150),(1425,1085496168560664777),(1443,175926222913568),(1448,1558304301452582991),(1456,123160000249952),(1470,136354140184696),(1472,117659959230603),(1475,1121528813870399654),(1477,130873009199320292984750127),(1479,121510666248348),(1483,1013422628717961364),(1492,123709689503900),(1497,1062978720112394410),(1501,1121528814205984944),(1505,131953677172760),(1507,1630362445917470767),(1508,123708951314577),(1511,203417369329699),(1512,9150269683578593550423),(1513,873799495061684358),(1514,1008923974476701785),(1515,1117015863091470423),(1517,1080981022584717456),(1518,120409543729286),(1519,1117015867252736089),(1520,7896134288640320413774),(1526,12282052672),(1529,8855364996965891448886),(1539,14698340416),(1540,12281659456),(1543,1121530463808970936),(1546,12618117945200271351833),(1547,136903225057464),(1554,1058472370632253579),(1560,1121521114201645228),(1572,1630414672786972714),(1575,1085495067438088337),(1579,1121520015294005401),(1582,1441280530733006896),(1585,1630365194696540207),(1586,9150688561780017922200),(1604,1085497267669303441),(1628,1121528813869506649),(1632,132506252411025),(1634,132506252443793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400952 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c406b828101ed 0x1a44017817902ea 0x17d42b080f50ec2 0x35e4fd86391526) (w 0x182415683770509 0xd8428682990b4e 0x19742e780c10776 0x135402980d708d2)) (q (w 0x19cc0628681043e 0x19fc35585b70c72 0x27ec2bb85d30c9a 0x4842b0808f1526) (w 0x1ec42748101025e 0x1cec3d987bb0f72 0x3642ab80010326 0x20f40e585fc80a7))) (q (q (w 0xdf410785070cbe 0x16dc06584c50306 0xf8c2ba86651526 0x784355821d08f6) (w 0x3060478607008e 0x19141db83b10785 0x25413e88db018b 0x1c43f9830f00f6)) (q (w 0x1d8c41f88450e12 0x11ec0f081e50182 0x1aac10e8197008e 0x72404786070c9a) (w 0x3642ab80010326 0x84c31e407180a6 0x1c1c370870f00e6 0x14243ed81190e56)))) (q (q (q (w 0x108c20f84150842 0x1a24262818306fa 0xf8c2ab80cb0d82 0x1aac23d89fb0c56) (w 0x732039c21d011e 0x1cb447280a1099e 0x5ac3be8795019e 0x2a4c2db808f0d56)) (q (w 0xf8c0b889fb0c8e 0x7840398709108a 0x364038821d0866 0x402981970326) (w 0x1c3c32083cc8183 0xc3c03d8095018a 0x211438480c10fe6 0x79423d80730ec6))) (q (q (w 0x10cc32686ab03c2 0x64c0e4808f032e 0x1c406c85570002 0x64c2508053043a) (w 0x14c06c85570002 0x1c42d9805280e3 0x4038805308aa 0x1ce0ce847e80e3)) (q (w 0x113402f8243098a 0x11ec06584e90bfe 0x17e04786ab043a 0x10ec02f82410e91) (w 0x1ca02fc0b7017a 0x208c2d4851103c2 0x2dc02f87511036 0x40c980d90aae))))) (q (q (q (q (w 0x81a029c07100a6 0x2fc03b8021137e 0x3a02fc0010392 0x1ebc2678717013a) (w 0x17c08585eb036e 0x1ee43dd81930f6e 0x16dc04786ab0f7e 0x7244fd86471526)) (q (w 0x133c482405f8002 0x1ee405f80770e2e 0xf0422b82e480e3 0x1c4379810b00ba) (w 0x1c61ba809500bb 0x16dc31c864700be 0x2a4c4fd86ab0bea 0x40e487bf011e))) (q (q (w 0x1ebc267871680bf 0x1ea43e4809b00e7 0xf5c331809480f7 0x103c163845d061a) (w 0x6dc3d782070802 0x7243db807b0f56 0x64c3dc87bb0f52 0x23c355805300be)) (q (w 0x27ec3238a930b6e 0x118c0f640c18002 0x6dc3d5820709a2 0x191c060807b06ea) (w 0x2a4c4fd86ab0b6e 0x1eec27487a9011e 0x17c0c980010f72 0x306132807b80a6)))) (q (q (q (w 0xdf2062c09d00a1 0x11ec38387090dd6 0x422067c21d032e 0xfac22e80d7881e) (w 0x36604786ab0c0e 0x33e04786ab019d 0x403d805301b2 0x3060c980c10aae)) (q (w 0x1b4453e8a4700a9 0x156274812f056e 0x16e407bc1b70f5d 0x1545e4857d0203) (w 0x1efc27484d50572 0x19fc2bd80530326 0x32c2bb86730d56 0x181c399812f02ca))) (q (q (w 0x3040e48001011e 0x42430681d08213 0x724047860702ca 0x11c2084c0010182) (w 0x48604d81198b42 0x4243dc87a900a6 0x1eaa0a2c0010182 0x1ee40a281018202)) (q (w 0x15dc33981930f76 0x21120a2c0010182 0x111450341658b66 0x5d61f581df02cf) (w 0x87406780470c3e 0x181c02981930aae 0x40608109011e 0xdf43ee40cf828a)))))) (q (q (q (q (q (w 0x24c0b280cf0fa2 0x155c54985e5028a 0x406081930212 0x1b84059872a8183) (w 0x1b7c33186d4819f 0x1c7433187288213 0x2ce2b081090166 0x454985f50479)) (q (w 0x17c0e481ea8213 0x17e0008a930bea 0x1c7a0a2c0351791 0x5963a686e30482) (w 0x59a0bcc14500a1 0x1c0416e416787d6 0x7840f3816701be 0x35408481df0486))) (q (q (w 0x17c2ab80530326 0x32c047860700f6 0x31720c1c0c10002 0x14ec48441cb8a82) (w 0x8742ff854d0396 0x181c1f5845d081e 0x67426241cd8d56 0x72c32c847f09d2)) (q (w 0x87423d80cb0c0e 0x1c1a0cec08f0d56 0x67412181e71396 0x7340bf82c7061a) (w 0x17c2ab80530306 0x23c33f807b0326 0x3aa0c1c0010182 0x5ac3c481af0312)))) (q (q (q (w 0x13a424d85110a2a 0x4f439e87db0f86 0x32c0c180070fa2 0x1ec0c9805f0aae) (w 0x32e000808f0cfe 0x77c0f381670e11 0x32c3ee81650212 0x17c06080530326)) (q (w 0x2f24080405f80f6 0x15ec39d87bf00aa 0xae404786ab0cfe 0x4bc3dd84e909aa) (w 0x46203dc5770ce6 0x23c33f807b018e 0x14c0c987a90f72 0x1cb203dc00100be))) (q (q (w 0x2bfa060c709015e 0x1ec02f808f0c0e 0x72423c8455018f 0x32e03d805f0002) (w 0x3ae62b86dd0e0d 0x3ac3e882dd0fb5 0x31c0ef81e103ce 0x1794049805302fa)) (q (w 0x1ec02f80011526 0x1cb2049c0cb0aae 0x1b744db80d50d0e 0x32c04987dd108a) (w 0x17c03d8a930b6e 0x26fa029c00100a6 0x6c184405f92ae 0xb0200dcc4f0676))))) (q (q (q (q (w 0x22400d407b8142 0x31e3bc87308127 0x127c55181a10491 0x182a065c1e10bbe) (w 0x69c06740eb813a 0x429941018fb6 0x5961de816a8213 0x9b419686670a39)) (q (w 0xf2c267815e8307 0x4240db82c30f5e 0x2a4c2db808f0d56 0x43dc89fb0c8e) (w 0x1b44206870282bf 0x62c07387b510ca 0x1c5c1d48165017e 0x163c1d784cf061a))) (q (q (w 0x6dc3d282c30f5e 0x1ee43d8815f0f7e 0x23c35581090392 0x27ec3238a930b6e) (w 0x5aa0afc0530002 0x6261f181710386 0x2620afc15f043a 0x4240db418b8782)) (q (w 0x2540078098833b 0x314175809d0f56 0x6743d784cf0e2e 0x1ee43d480530392) (w 0x1aac54985b70f6e 0x44fd8647011e 0x69c0db8072801f 0x1ea43dc800f0f7e)))) (q (q (q (w 0x16dc04786ab0212 0x44fd86471526 0x133c40c400f80a6 0x1c341b582a70e62) (w 0x40e487330fca 0x198c37c407380a6 0x1c1c37e830d066e 0x6dc0b280950e0a)) (q (w 0x77c039815b01b2 0x65c1f1804702e2 0x7240af800f1376 0x1aac303810900a6) (w 0x191c54985b7011e 0x1b42062c00113f6 0xd343d587170126 0x1ebc2cb81110d0e))) (q (q (w 0x16dc02987b1033a 0x1ee43db823b02e2 0x454985e5018a 0xb5415a80688127) (w 0x4441a48cc50f5e 0x1a63d487ab07e2 0x24c034812109dd 0x1ee43db823b02e2)) (q (w 0x2a4c2f280530f52 0x147c049c0c50002 0x404786070e66 0x1c1a06cc0c50392) (w 0x87423887db0306 0x77c1f18171032e 0x56e0478607008e 0x57e41082571025))))))) (q (q (q (q (q (q (w 0x32c3f582570fd1 0x56c0af849f0192 0x87423d8047033a 0x181c084805301b2) (w 0x314000808f0d56 0x65c03940c98126 0x23c35586071376 0x27ec3238a930b6e)) (q (w 0x1b840b3870680e7 0x2b7c0ef84710fb6 0x36410e8197008e 0x42406280930192) (w 0x24e000808f0c0e 0x1e943d78aa90f55 0x191c0e481b70042 0x24c00080b713f6))) (q (q (w 0x3da062c1090f62 0x1b4400d87ab0222 0x31411d817100ae 0x179408480530f6e) (w 0x405b801f1526 0x1dbc11440c58126 0x9440f489831332 0x7410688fa8193)) (q (w 0x724128823f0fc6 0x454985b70bea 0xc0200ec0c50126 0x3de07a80d98486) (w 0x2dc062851f0039 0x3c00ec0930002 0xdac3b780ce801f 0x20f43f8827d0d9a)))) (q (q (q (w 0x31611885610fb6 0x56e1a480e703e9 0x11fc63283810911 0xd0c1b5832b08ba) (w 0xa4a0b2c1f50376 0x42c0b240b38166 0xc340db80b306d6 0x8c400f81c903ea)) (q (w 0x56c4fd8639018a 0x7a402689828167 0x56c05981710cb2 0x7243f6808f0c0e) (w 0x7400780010212 0x198a026c0530126 0x33c1f5808d1576 0x56c111829305be))) (q (q (w 0x42bb81c9034e 0x24c118800f0ac2 0x74084804d036e 0x3e0e487ed00a6) (w 0x8ec0b884ef00d1 0x179402987b90f6e 0x3c00e80011526 0x1a60948848809b)) (q (w 0x3d403480d90475 0x20f409686dc80d3 0x13454985e500d2 0x74049800100a6) (w 0x69c08c404d801e 0x402987a90f72 0x37c0ba82fc80d3 0x11c40d3883d0202))))) (q (q (q (q (w 0x42402981a70b42 0x1a4000808f0c0e 0x24c00e800f009a 0x1f5c07b86dc811b) (w 0x134034808d0fb6 0x4049801d001e 0x7604f86b2801f 0x1aac00780710f7d)) (q (w 0x18e454985b70bea 0x404789fb0c8e 0x6dc40c404d8392 0x6042ea406986fe) (w 0x1dbc0fd86e70d26 0x7940a780690fca 0x209c3b583dd03c2 0x11ec4dd83e3008e))) (q (q (w 0x23c3558607043a 0x1a6026813500a6 0x13603480730099 0x170c29582a10965) (w 0x19bc19a87ab0b0e 0x14f415187710b5e 0x121c02985030346 0x1aac34d864d001e)) (q (w 0x1ecc39d85f5011e 0x2a4c2db812f043e 0x170c186805e80d3 0x17e00785870586) (w 0x1eac0db8b510f5d 0x27ec323806900be 0x42c1b5890280bf 0x40e485bf0346)))) (q (q (q (w 0x462034c7a900a6 0x296c3d4833707d2 0x1c60298001001e 0x5241f4834907e1) (w 0x1c43d581b70f5e 0x17c3d88a5b00d2 0x16dc00787a90f7e 0x23c30387331526)) (q (w 0x1340e4800100a6 0x181c1f9873280bf 0x1340e48001011e 0xc1c15c84d680d3) (w 0x15f42eb833b08d2 0x87c11a80cb1546 0x1dac10e83e3008e 0x4bc03483411072))) (q (q (w 0x2a4c2db800f090e 0x14c04786070e66 0x17c02681c90002 0x72402e87be809b) (w 0x17d404786ab001e 0x191c31c8a930b6e 0x1342b0800113f6 0x17e064805280bb)) (q (w 0x724067836b1011 0x19e2034c1e9003e 0x1fd40e9405780ae 0x1a402b836b1702) (w 0x16dc35581c902b6 0x196400f89fb0c8e 0x5a40db808f0c0e 0x17d402f821d03d2)))))) (q (q (q (q (q (w 0x14c549804d00ba 0x5aa02bc00f0002 0x19640b88057027a 0x174047860703d2) (w 0x2e41b5870c80af 0x1f940ad86e7063a 0x17d402e805f00ae 0x15e02680531526)) (q (w 0x405b805d0a3e 0x11c4034405f809a 0x19640b881f50692 0x7240f48105043a) (w 0x15c026808f0c0e 0x4007805f00ba 0xd24373404d80a6 0x1b740b8817b03ea))) (q (q (w 0x17c02687e51092 0x14c000805700ba 0x190c1ce87aa809b 0x1b441868319155e) (w 0xebc1c580e70e1e 0x77c2ec8c0f0356 0x11cc5c380ed1346 0x17d425b85031432)) (q (w 0x32e429c40579526 0x2eec18684e70e1e 0x17604786ab1462 0x38c1d781b70585) (w 0xb0a02ec7b100ba 0x2fc0db86f30776 0x1742d08375012a 0x3c02681c900ae)))) (q (q (q (w 0x15e3d8800100a6 0xd540c8403f807e 0x2d405f80ba80bb 0x15c00f803f00ba) (w 0x13400780530392 0x2e1c07681d4807f 0x74a02bc4730346 0xe8c0ef82771596)) (q (w 0xebc04a84f3181e 0x38c1048a7910ca 0xe445181bb031e 0x72401f80570e9e) (w 0x13425b85031432 0x18e454985f5001e 0xe6000805313f6 0x163c22886450ac1))) (q (q (w 0x3cc2d783590b02 0x1ec40b1802f01de 0x2eec18685f102e2 0x135c27384ed155e) (w 0x11cc10f812b178e 0xe408a812f08c6 0x19342f285b70ce6 0x1ee40478a930aee)) (q (w 0x14c0e4873b0f66 0xbe026800f0002 0xe60478607008e 0xbcc01fc17107c5) (w 0x303c591854b0116 0xe402bc1df0bb2 0x140c0268a190002 0x64c017800f00a6))))) (q (q (q (q (w 0x27403786328073 0x7c02e803d016a 0x3c0e481930072 0xf6017804d00a6) (w 0x140c50c805705ed 0xf408a8473005e 0x1340e4800f00a6 0x5c436e40578002)) (q (w 0x19cc5e384e71776 0x118c02b80b70aee 0x14c0e4803d022a 0xbc026800f0002) (w 0x17c419b82a4805f 0x7c1fb8209074e 0x12dc0178a5b0072 0x140c000804d1432))) (q (q (w 0x1c1a000c053001e 0x1592007c6e10172 0xc34139874307ca 0x2e1a017c5031432) (w 0xf60698039819a 0x1e643cb84150d81 0x136000878d0f46 0xc22029c5790f8a)) (q (w 0x1b3c00a82770506 0x130c35e84a7091a 0x1e9c3cf87a114c6 0x1e343cd87a30f32) (w 0x15d4332808f0002 0x14c39e85770ce6 0xc2c16780f0802b 0x3b413b80578e96)))) (q (q (q (w 0x208442d86bd091a 0x208c40f88271282 0x199400a839b06e6 0x6c400ac0530aea) (w 0x17e0db804c80bb 0x21c0fc8bd50c29 0x1a63d8877d0dfe 0x1aac03481b70915)) (q (w 0x208c413885b011e 0x17402f839b06e6 0x93c3cb4015802a 0x2c40098579012a) (w 0x17600087990f4e 0x1e5a02fc0150f8a 0x23f4385806980f6 0x11cc1ea811b012a))) (q (q (w 0x17e00a800100be 0x161c0db83830f2d 0x5402f87990f4e 0x3fc3f1406f8002) (w 0x17c0d8806f00e3 0x15e40264015802a 0x17e0298020809b 0x2a5a037c54107c5)) (q (w 0x2360438073838e 0x24e39e80a10eb1 0x14c02f809585fe 0x24c0d8808c80a7) (w 0x14c02f808d8106 0x5440fe8bd280a7 0x10c3bd816d026e 0x1bc202fc0ff1272)))))))) (q (q (q (q (q (q (q (w 0x2ce38a868b0efa 0x15e405ac2570f2d 0xb64059870a816f 0x11cc034879b0e6e) (w 0x1e343d18799016e 0x5410280250002 0x17c3f1406980a6 0x14c034808301fe)) (q (w 0x49c0534015802a 0x1e0435b817102d6 0x87427484150c06 0x6c43d081b70f2e) (w 0x43c687a30f32 0x6c43f1405f802a 0x5402f806981fe 0x1f1400b401580a6))) (q (q (w 0x142029c001002a 0x14c028c01f038e 0x1f143f14053802a 0x5400b805301fe) (w 0x420840158002 0x17e3e28053802a 0x1cc04380a78042 0x17c053839b0126)) (q (w 0x1e8c0bc851a80e7 0x1e3402287150436 0x24e00a800100a6 0x15cc36783390449) (w 0x177c0ef8171030e 0x86c3d180b10b2a 0x1e3400a80450e2a 0x1e02049c0930002)))) (q (q (q (w 0x13a420e8563105a 0x1e8404981b70f2e 0x11438a821b00a6 0x54000878d0f46) (w 0x1f02049c7c500a7 0x3ec08b80a78a0a 0x4cc5e486f50332 0x5bc3a5816d006e)) (q (w 0x5402980ff0126 0x17c3f1401580e6 0x1cc00a801701fe 0x278445640158002) (w 0x43c6821d0f4e 0x10341a94037882a 0x5420a80370b62 0x43c6821d0162))) (q (q (w 0x25ec2718712806f 0xdc3cc833714ba 0x15e40d8879702a6 0x6c201bc0150002) (w 0x43c68015012e 0x230c02e4053806e 0xdc02981b10162 0x8401bc001002a)) (q (w 0x1afc53687148043 0x23f403d879706ae 0x2c400980250f32 0x543c680970faa) (w 0xdc23980210002 0x26cc20182fe8027 0x54058801314ba 0x28ea009c001006e))))) (q (q (q (q (w 0x43d387990b0e 0x1c5415c82ec806f 0x14e19b804514ba 0x14c3cc82a9006d) (w 0x8400981b70f2e 0x4e00a80010f1a 0x8600980950f8a 0xa5201bc013011a)) (q (w 0x2c4c3a5816d0a2e 0x9344b5860680a7 0x1e40b8827717be 0x5b402b874b0a16) (w 0x6dc174802502de 0x77c07f81a90362 0x5401b8021020e 0x1d5408e40578026))) (q (q (w 0x3fc010810700ae 0x4e00a8013006e 0x4c00b87c500a1 0x14c3bf40218002) (w 0x8407f87c508e6 0x4c00b801f002a 0x1a401040158002 0x540008013002e)) (q (w 0x562d987a28027 0x4c000878d002e 0xde04183728043 0x1460438c2511b1) (w 0x84028800317d9 0x4c2d986188007 0x840018087184a 0x14e01080038106)))) (q (q (q (w 0x1db202bc09d0415 0x20c4298601182a 0x27ec31c85610af2 0x14c00f8c250042) (w 0x17e041820a80bb 0x135202ec05d0361 0x1ebc13d84eb057a 0xa0401580a10782)) (q (w 0x1e40cf88d90de6 0x1ecc39d8087004a 0x1efc3db87b90f76 0x27ec31c805d0eee) (w 0x8400985770ce6 0x1152015c0210106 0x17401580698b66 0x51432a40738026))) (q (q (w 0x3e4108079001e 0x295c04e83c10d75 0x5fc0a28aaa80f7 0x86c5128ad900f6) (w 0x158403c8471047e 0x4c0158373001e 0x20c02e802100e6 0x51c22940218042)) (q (w 0x19ec37d8417064a 0x27ec46485c90436 0x44a015c08f0c0e 0x8e413b86f10746) (w 0x27842e1830d0612 0x27ec31c808f0f4e 0x174118879880bb 0x176000878d0042)))))) (q (q (q (q (q (w 0x259c3d884ef00a2 0x1cc2028c05d0042 0x1dac40c8a570056 0xb8a039c03b1072) (w 0x19c2d681f702e6 0x8740238b470b26 0x1d4441384cb0a06 0x181c009880b0362)) (q (w 0x15e4039808f0d56 0x8c402e80510042 0x250c03940678042 0x4bc09c407b8076) (w 0x13bc5498821011b 0x144033807b0042 0x172028c01300ba 0x1db2028c0510106))) (q (q (w 0x20c3a9403b8076 0x20c01d823100bb 0x5c00f8021184a 0x9d2033c00100a2) (w 0x230c22f83070566 0x71c01d805d066e 0x7c00b80670106 0x86000802100a2)) (q (w 0x1a942f282170021 0x460be8a93048a 0x4c00085b30f19 0x1e5a01dc0010f46) (w 0x842c385791476 0x43cc80010f4e 0x161c2bc82c280a3 0x2a3c10540678042)))) (q (q (q (w 0x77c585872080f7 0x9422382d3049e 0x842c38579010e 0x16f2033c05100ce) (w 0x15e404180670016 0x19e0288087004a 0x14f403c86d30dfd 0x21c03387b1043a)) (q (w 0x1e432d406780a2 0x206441382e70b3a 0x15e4043802500ce 0x6c40108051090e) (w 0x20c2dd86a280a3 0x42033c0a10042 0x20843d88823025e 0x24e000881b0ea2))) (q (q (w 0x245c01289770611 0x27ec3878639061a 0x1ec204ac0210b0e 0x4ea059c8210a3e) (w 0x2cc04a87bf0fce 0x7d2028c0510026 0x2de19b809582e2 0x86c12287a30c92)) (q (w 0x1e343c880450e2a 0x2e602880130002 0x48c264809d0199 0x104c4b984630e2e) (w 0x16ec04187af06ae 0xf0428c40bb8042 0x19a45e1821d03f2 0x15e401280bb0b66))))) (q (q (q (q (w 0x14400985bb0516 0x1ba205fc0b90042 0x1ea062c6fd0902 0x20c05f83370626) (w 0x6c405c805105f6 0x9403380ba80f7 0x2fe010847308b2 0xf0409780111785)) (q (w 0xcc418440c99006 0x1e406440cb832a 0x2fc0658277087e 0xc6c2918357179e) (w 0x9431c85e50d1e 0x13244fd8a930aea 0x4c000806708b2 0x11cc0918051090e))) (q (q (w 0x19e05c802100f6 0x32604180a10415 0x19c17f82fb0626 0x19e02880b900f6) (w 0x1542748c491791 0x1cec3dd87b90eee 0x19cc03480558026 0x15dc2bd867f0d56)) (q (w 0x19c03d8013011e 0x2542ef406780a2 0x1a423887b880d3 0xc4c52d83e90b42) (w 0xbec03d8067066e 0x19e02880210026 0xcdc0418a8f0ed9 0x14400985b3109a)))) (q (q (q (w 0x403387a70f7e 0xa1c1f480c680d3 0xcdc18483370fca 0x1a43f38011109a) (w 0x19c41c87bf0ed6 0x8424380130002 0x1e4170405180a2 0x1b12034c25300cf)) (q (w 0xcec4a9407b8106 0x27421588c50416 0x25604182fb00ce 0x2bc05cc0790189) (w 0x6c41ae85610176 0x5c2dd807b0af2 0x2ee010800100a2 0x2ec40c89130905))) (q (q (w 0x6c42b085bb00f6 0x14400080170af2 0x5c04a82310042 0x2ee01080510002) (w 0x4bc3bc87c70e59 0x132407680bf001e 0x112404184730246 0x842dd807b012a)) (q (w 0x2ec0098a930bca 0x2fe0008051002e 0x168402a8471001d 0x19fc3558673017e) (w 0x20c04785770af6 0x2ec00980950892 0x400b85bb00f6 0x1c3202ac02100a2))))))) (q (q (q (q (q (q (w 0x1efc39880af00f2 0x5c2dd807b00aa 0x8c4010800100a2 0x840288017012a) (w 0x86c12240218002 0x32028c0450e2a 0x139c34e400d95be 0x341f1871102e2)) (q (w 0x4bc04786070c26 0x21a4527839080ab 0xc026407b866e 0x25612987168007) (w 0x5600080150f19 0x1eec3dc86810129 0x20c3b284c0812b 0x25422a80bb848a))) (q (q (w 0x4c0ed808f0d56 0x2a3a001c0030076 0x20c46c85791066 0x18640ef86a4817f) (w 0x1e44d240c58206 0x16cc40a84150b3a 0xb4405089cd004a 0x20c39e80bf018a)) (q (w 0xc026801303b6 0x29a4008404d8362 0x1e3439b879b0f46 0x13400184870002) (w 0x1e437940038026 0x1de458740118776 0x1aac05d8094817f 0xc00981db011e)))) (q (q (q (w 0x1fec05f40bb809a 0x23c35580950176 0xc04184c103b6 0x1b3a001c013009a) (w 0xf8c0b8817b0036 0x1ce405080b48037 0x265c3cb404d810a 0x6c3ff82a90846)) (q (w 0x43c68799009a 0x6e01080030026 0x201c012404d810e 0x6c42bc87af009a) (w 0x20c12b8600809b 0x6c2bc8087184a 0x253204ac04d0042 0x2543ff82a90596))) (q (q (w 0x6c2bc8083009a 0xe92026c0210006 0x9dc56f86070c62 0xb444b2830b0db6) (w 0x1ec440583570ea6 0x6c40438025009a 0x20c00180130af2 0x301c17f404d8036)) (q (w 0x195204ac01b009a 0x4c050808300aa 0xc00d804d05fe 0xcf401c4055812a) (w 0x11cc17f80a100aa 0x84001801b0106 0x20bc3584039809a 0x57a02ac7af11b2))))) (q (q (q (q (w 0x154046ca93011a 0x166c0268013010e 0x6c0418039036e 0x1ff202ac0030042) (w 0xbc32b85b70d0e 0x1ee446c88ef036e 0xe425b80830026 0xf44012801b009a)) (q (w 0x6e010800300aa 0x6d201ec33d0079 0x195c10e8c0f0c22 0x23bc139802f0a96) (w 0xe40db804d0036 0xf44012833d096e 0x2cc010800300aa 0xd9a001c04d0026))) (q (q (w 0x1e8a00dc5b70c8e 0xbe000878d00a2 0xe63d481210f71 0x32026c0210026) (w 0x26c005825b1792 0x13422a82450b42 0x20c009808f0c0e 0xec006c0210006)) (q (w 0x2c4461404d80a6 0x14602680030002 0x1b40e78a4f09fd 0xc4c0418337010e) (w 0x134010805105f6 0xc4c03d82ff0006 0xc026802105f6 0xbec18980b680a3)))) (q (q (q (w 0x1e3438a821b0bbe 0xbec18981a70002 0x14e02680030042 0x20c2cd808709fd) (w 0x13419b805100a6 0xd9c3d7404d8006 0x318a029c57900a3 0x1684481863b0a4e)) (q (w 0x16dc33980530f72 0x15dc38b86ab0c8e 0x26c04789fb1526 0xc00987a90f76) (w 0x221c1c740538042 0x1cb430c841d05a2 0x4c2d08245102a 0xec2bc80530106))) (q (q (w 0xc0268425004a 0x16cc3ee40558042 0x4c02a809b00db 0x15602980210006) (w 0x168417f82450d19 0x14c02a873d0136 0xc009803b0106 0x6c400640538042)) (q (w 0x23ba006c0530076 0xc4c19b84b700fe 0xbec001804d001a 0x2a7402e40038042) (w 0x19c03480a5013a 0x1c5c355801a801b 0x26c04789fb1526 0x315a00dc7a90f5e)))))) (q (q (q (q (q (w 0xf240bf803b8402 0xc34061404d8136 0xc544a9817d09ce 0x15e400d804d0fba) (w 0x6e00682fb0362 0x400b800d0072 0xe600980210006 0x20c01c851f001d)) (q (w 0x5c006801b0892 0x4c01080030002 0xf9c10484fe801f 0xc4c19b88c307ee) (w 0x20c006800f051e 0x84001801f002e 0x8ca001c00105f6 0x1abc2c78003003a))) (q (q (w 0x41bd400f8006 0x1dc2f940138006 0xee43f783730bd6 0xc3fb87c300fa) (w 0x3c0098087004a 0x6c4a383fe8037 0xda00dc013010e 0x7600184730fa6)) (q (w 0x186440681f90c09 0x6c42680ab0bde 0x3c0098087003a 0x42bc86528027) (w 0x23c30383928037 0x6c3d080b10026 0x3c3d1800317e6 0x22426f40138002)))) (q (q (q (w 0x4a00dc0030002 0x1e45f0401d810e 0x1ca4075888c8043 0x842cb865105b6) (w 0x23c33f864d0e1e 0x270201cc9fb0c56 0xc18b86c10c6a 0x1341778038809b)) (q (w 0x94001808f0c0e 0x4c00784cb003a 0xc010870e80a7 0x74009800f009a) (w 0x17040c283468043 0x6fc1db80390dde 0xc5c1fc83ff1312 0x193433f86650042))) (q (q (w 0x943e9808f0aea 0xc0298473003a 0xd1200ec013001e 0x262010c17103be) (w 0x20fc029c079134a 0x21c01280030fe6 0x11ca02ac013003a 0x20c3e986190bde)) (q (w 0x74043805501fe 0x1e62009c0030026 0x144a00ec001010e 0x1e45eb86ff03f2) (w 0x11a02ac82710b6 0x1763e683e30042 0x20c2c68b611015 0x18e400187eb103e))))) (q (q (q (q (w 0x1a6000879913f6 0x17403484730fa5 0x74012808f0c0e 0x400987990f62) (w 0x27bc22540138006 0x1e9c058817d0d4a 0xc0098bf30c4a 0x7600087a30f1a)) (q (w 0xc51f4069810e 0x1eac00883fe80f7 0x1a4012801d0006 0x442d980128023) (w 0x1a6041868c8023 0x2c3a03ec011003a 0x186403e88150056 0x1d8c41887bb0106))) (q (q (w 0x1bfa008c01d0022 0x440ed401d80f2 0x6c400d40118026 0xdf2009c0870022) (w 0x1e84216879b0e6e 0xc0008bf30362 0x4c012800f0022 0x17ca01bc0370037)) (q (w 0x5c40de868507fe 0x3fc03c8bd702da 0x940078003006e 0x47201bc01b0026) (w 0x184c3a080fd03fa 0x1fe00881b080fb 0x1c3c01c83af0725 0x3c047804d0c0e)))) (q (q (q (w 0x4c01b8003004a 0x30c4053400f8036 0x284c3a5877b0266 0x3c07f81b10106) (w 0xc009801b006e 0x9543d5400f8022 0x4e000878d0006 0x4c00dc1b10f71)) (q (w 0x1e34604800f0022 0x3e00785b30002 0x20fc04380530049 0xc00087a30fe6) (w 0x1e8c03f8071001e 0x242009c001001e 0x1a43d140378006 0x16aa01cc00f0002))) (q (q (w 0x1cb401c8815057e 0x6c442287fb013a 0x1fcc00980830c32 0x400787a30f76) (w 0x13c2007c0110006 0x1e64047869b00aa 0x2082009c7b10002 0x2a4c1be861100ba)) (q (w 0x155c3d887511036 0x43cc80110026 0x76a01cc00f1046 0x134a01cc039001e) (w 0x49c2d48b470ce2 0x2084231877b02e2 0x21c3ec8a1302da 0xc3d880ff0106))))))))) (q (q (q (q (q (q (q (q (w 0x44000800f0f32 0x3c049404d8072 0x6c40268039090e 0x86c199400f8022) (w 0x6e438a86ab081e 0x1e4402287a7011e 0x4600780010f1a 0x184c3a38bd10131)) (q (w 0x9403c80830142 0xe60088003010e 0x1eda026c0870021 0x18e400187ab0432) (w 0x12f2029c02513f6 0x226202ac7e90a7e 0x15413e855d1002 0x134012807905e2))) (q (q (w 0xc01c89fb0c72 0x21c30d40118022 0x136c2c8845a8073 0x1362ba868f07ae) (w 0x13430386ab01ad 0x15e43c68a63011e 0xc00083d7010e 0x16d2026c00f0022)) (q (w 0x9f42bc86fb14c6 0x11405887930e2a 0x21fc00180010f1a 0x15654986110af6) (w 0x1a0c31d852901d1 0x1d1c32a85a104fa 0xc041809f0142 0x9400780550af2)))) (q (q (q (w 0x184a026c011009a 0x1343cf80830142 0x11434a404d8002 0x16dc04786ab0002) (w 0x1564fd86471526 0x17600182190f55 0x1a6300858d0e8d 0x1a4018803f0561)) (q (w 0x20c043802500ba 0xc4fd863900f2 0x1a201fc0110086 0x28f43444071813a) (w 0x1b6203fc0030daa 0x1fc2c68721150a 0x9402e808300e2 0x18e402a803f010e))) (q (q (w 0x134007800313f6 0x4043879e807f 0x177c15d821080ab 0xff42cc83b5077e) (w 0x35438289310742 0x1f5c000879f00f2 0x1fbc414875b0f6e 0x18e454986110006)) (q (w 0x24ac07289fb0c8e 0x20443db8055004a 0x44007804d007e 0x163405088148023) (w 0x20c01286390c32 0x1fcc41f808713f6 0xc00080110f46 0xfe1be87da8023))))) (q (q (q (q (w 0x13f2026c011036d 0x2a7a02ac5570002 0x2044fd82bf081e 0x1e4c0d887970f42) (w 0x43c68791008a 0x1340088003001e 0xc129820680bb 0x17e04e805e8103)) (q (w 0xcc2d0882b0aa5 0x17c54986110146 0x154c0c386788113 0x16dc30885a100de) (w 0x191c04786ab1526 0x224040406f93f6 0x17402680110362 0x24e03c8ae88113))) (q (q (w 0x1f6c0438663061a 0x29ac3e187d70f96 0x3c0d8808904c6 0x4402e804d0006) (w 0x440d8805480bb 0x1e0c30c405580ba 0x15ac041853b0caa 0x22c14882af081e)) (q (w 0x1d410a8b97039e 0x2f6c0ef82010866 0x94c04e82c70e82 0x3c0d8800301aa) (w 0x10203ac08f0d56 0xcc5d48061116a 0x2112019c0790062 0xcc03788150c96)))) (q (q (q (w 0x10cc0b881df0e82 0x1d410385a10bbe 0x3c0d8867d0eea 0x16dc02a804d0022) (w 0x191c04786ab1526 0x10602e800313f6 0x1f443d4803f0fb9 0x6c42ab80410e7e)) (q (w 0x92008c05d0022 0x18043a386130cc6 0xc340418655010e 0xfe001809d058e) (w 0x42019c18d0065 0x1a92017c00f005e 0x33445486191402 0x4460380a10106))) (q (q (w 0x4c438b4041805e 0x191c2fd890104a6 0x4444fd85770f72 0x13600187ab0f5e) (w 0x914352821b0e4d 0x15426e884c80ab 0x20c105809d00f2 0x440178041009a)) (q (w 0x1b24025807e805f 0x4441b3801a80bb 0xc3d587af0e2e 0x24042fd89fb0c8e) (w 0x1684122401b8aee 0x584396406f81aa 0x35400d806f0cc2 0xbc0208011001e)))))) (q (q (q (q (q (w 0x1d600183f08083 0xbd457d81c50ad9 0x22c17c84a5172e 0xc345ed8c170896) (w 0x17403fc2c718ae 0x77c15b800f0436 0x1d430f82150d72 0xc008802f0082)) (q (w 0x4400180410122 0xbc03687a8805f 0x1e7439240118022 0x86c2ef81710f2a) (w 0x43c680450e2a 0x552017c011001e 0x181c2d185a10106 0x4401781a9011e))) (q (q (w 0x1762f787e28083 0x3fc02080830c32 0x54017c011005e 0x1c5c53287ae802b) (w 0x1efc12980c90083 0x15dc480801500db 0x1ebc0d885508113 0x224048c2530192)) (q (w 0xc3d5802f002a 0x1e458580548113 0x5400886a503be 0x1c2202ac02f0112) (w 0x27439680790366 0x23c30380830c32 0x5402a884d0f76 0x301c028871680ab)))) (q (q (q (w 0x3c1f8805181aa 0x17ec4fd8647002a 0xbc02a85771202 0x5243d740898006) (w 0x12c36880d5180e 0x1eac04481b10f72 0xc0178055001e 0x1fc2d04089802a)) (q (w 0x1a9410a81df00de 0x3c044817d048a 0x1be001802f00aa 0xc40d885c70561) (w 0x77c0b887fb00f2 0x11d430c85df0ef2 0x35404186610e5a 0x15403787bb006e))) (q (q (w 0x44007802f002a 0x9642d982aa801f 0x1e443d487dd04be 0x3e0008011001e) (w 0x5c04183730025 0xa2008c001001e 0x2ecc280894f04d2 0x1d6401a81370062)) (q (w 0x4e03c808304ba 0x5c00f8c0700a5 0xd9c21440158002 0x17ec480801506ba) (w 0x1e44fd85770c8e 0x3c00b80c900be 0xe1c2a740158002 0x2ea43f1808b03b2))))) (q (q (q (q (w 0x83c0cd89fd0066 0x15dc2fd85a1045a 0x17c10580c9002a 0x7c03c80130cfa) (w 0x3c00b80830022 0x301c02640118002 0xbe0078001002e 0x1e2c0ee801900c1)) (q (w 0x10f434181df0336 0xc404786070eca 0x3c00b80830416 0x46008802f0002) (w 0x3c00cc079002d 0x7e462e402f8002 0x6c2019c8490e0e 0x301c0404015802a))) (q (q (w 0xd60078001002e 0xd401bc07902fd 0x400b801500be 0x19a008c011001e) (w 0x5600b808300ae 0xd607f805d0eb1 0xd7405780b90dc9 0x191c2fd890100da)) (q (w 0x15840d889fb0aee 0x5c064808300ae 0x1de2026c001001e 0x1e4019835d025e) (w 0x2404303806d02fa 0x20c02b8577011e 0x5c008804d006a 0x1eaa029c001001e)))) (q (q (q (w 0x15601a80030122 0x181c0ef8b8b0065 0x16840478a9303e6 0x14c017805502fa) (w 0x20c02b8035009a 0x400780170022 0x1e405787088023 0x1eec04180570e5a)) (q (w 0x400780170022 0x400680168023 0x4c07086a6801b 0x20c5e9803100f2) (w 0x3c00080170022 0x10a4365870a8027 0x1584009828d005f 0x1e400680d5029a))) (q (q (w 0x3c00080170022 0x163449840138006 0x6c21e8429147a 0x181c4fd86390006) (w 0xac200dc561011e 0x6c0518031031a 0x4c0ef81ff03fa 0x1e400680d5029a)) (q (w 0x400b80110106 0x3043dd4013801e 0xf8413880628037 0xce2b6856f024a) (w 0x152c1388ba90051 0x5345e980310066 0xa6041807901aa 0xc62a58567140d))))))) (q (q (q (q (q (q (w 0xc411381d70045 0x53400f80130052 0x400b80790036 0x3c008800d01aa) (w 0x240401780508027 0x27ec2bb86470bf6 0x5c03c814d0ac2 0x8e00680d50002)) (q (w 0x77c0be85f90809 0x8c0d88029040e 0x6c00980350b42 0xc0a680d500f2) (w 0x440068001002e 0x1c403e4013801e 0x5c2b08003013a 0x196403a401b8002))) (q (q (w 0x5c44781df056e 0x23c30380130002 0x20c00d4023801e 0x400b809f0046) (w 0x4400789fb0c72 0x6c0d8803e8037 0x5c008800d013e 0x149200dc001001e)) (q (w 0x6c041809d01b6 0x4400f8003111e 0x6e0078001002e 0x8e0bf80ad0de5) (w 0x34009803b0036 0x400780170022 0x11841868a828023 0x1f2c0d883af0fb6)))) (q (q (q (w 0x1c04f80690132 0x18e43e1827d0016 0x1f5c2bd89fb0c52 0x4e05e87cd0ac2) (w 0x139c2ed84a50441 0x23a43ed401b862a 0x27ec33f86470036 0x12433b401b811e)) (q (w 0x4bc2fc85b903be 0x6c0d887db043a 0x1f2c00982ab02fa 0x1f0c12c825f013e) (w 0x1f7400180790dee 0x1ea42b08001002e 0x1e41158011001e 0x400780170022))) (q (q (w 0xccc2d38ac6801f 0x461f18593043a 0x86c009c31f0bbd 0x11c0b981ee8037) (w 0x125c450403187c6 0x40d4878c8067 0x10c0198472806b 0xce3bf875501fe)) (q (w 0xd40078001012d 0xce00784b70066 0x42c37883cb02b1 0x3c00087990f4e) (w 0x3c0ab83b2807f 0x1363de84c68093 0x3c08f80e70091 0x3c3b780e7007e))))) (q (q (q (q (w 0xc644f085c2807f 0x1e643c987a70d9e 0x1e4024c0030002 0x87429e86d280a3) (w 0x14e3d888270dfe 0x94029809f0885 0x1440248003010e 0x209c03286fe8093)) (q (w 0x181c326835f0f62 0x144024808f0006 0x1104008403f807e 0x1b84258872a8023) (w 0x1460018a488093 0x4202ec08300e5 0x1aac30389fb1192 0xfc0018793011e))) (q (q (w 0x1cdc3cd878d0f32 0x692008c0010f4e 0x10ca01fc7b10d66 0x34445885ed1486) (w 0x1e40438bdf00a6 0x20c02b85a1007e 0x28f425c40118022 0xaa01fc00300f6)) (q (w 0x2c1c19386eb0e02 0xcca029c0790796 0x17c355840f0b42 0x11840588cc5011e) (w 0x44000800f0692 0x15c372873080af 0x1aac2db864700be 0x3240478a9313f6)))) (q (q (q (w 0x41a484610162 0x12b202bc011001e 0x43c680450216 0x1edc0c5802480c3) (w 0xc3d58035010e 0x1efc00782a70de6 0xc3d586d10096 0x3c153806100ae)) (q (w 0x119427b40358022 0x14f41908539084e 0x1be436380250302 0x290c04387050dd6) (w 0x4c0f881f703f2 0x21fc2d084330bbe 0xc047857b0d56 0x17c01a80570a06))) (q (q (w 0x4400782a700c2 0x177c0fc814a80c7 0xd402b85a10866 0x3c1538063013e) (w 0x2df403040358022 0xd4008800f054e 0x1c543558a64806b 0x1143d38797011e)) (q (w 0x2f442c540618002 0x9430087470c26 0xdac1758083013a 0xd4008800f0006) (w 0x7e403c86ac80c7 0x2a4c2db85a10866 0x27ec32380630082 0xd4030808f0d56)))))) (q (q (q (q (q (w 0x17c2d040658022 0x18403281a90026 0x1872009c011006a 0x1cc43bc86a9024e) (w 0x1efc008806100c6 0x1b9c01a80030fee 0x1cc2031c0570026 0x1efc031805f0036)) (q (w 0x4401a80610026 0x18fc1fa86c88027 0x16842ef817b0db2 0xd402f80608037) (w 0x1de436440638022 0x1e4086404b8096 0x6c17b802503f2 0x23c35580630082))) (q (q (w 0x1840098057001e 0x142008c011006a 0x46009801100ae 0x44009c05f002d) (w 0x19c00b401b8002 0xd600d80110002 0x6600080190021 0x331420785a10b59)) (q (w 0x4400c8023001e 0x1b9200cc0350036 0x191c2db870d054e 0x27ec54980af0d56) (w 0x643df8731011e 0x3c008801b006a 0x660008a6c8023 0x27c01283bb04cd)))) (q (q (q (w 0x1dc3788003010a 0x43cc80190002 0x28041e7401b8066 0x33445480dd0512) (w 0x10c04e88d901b6 0x69c006801b0106 0x6200dc011001e 0x1934018401980ee)) (q (w 0x1bc404781ad0c0e 0x1e6c3cc87930032 0xc000878d0e6e 0x4400781a7001a) (w 0xeec04c40198036 0x6e3a386ed0c26 0x2b240128003013a 0x27401e4031810e))) (q (q (w 0x3c0d380790062 0x6404180190022 0x1c5410d81888033 0xc6000878d002e) (w 0x1a6201ac01900f2 0x1c7413c803d83be 0x39c1de40418006 0x19b420c830d023e)) (q (w 0x94224800f0006 0x112400680870082 0xd400880190062 0x4dc4a084928083) (w 0x5c40b6816b01da 0x9f42bd85df10fe 0x207c01287530436 0x21c3d887eb0e46))))) (q (q (q (q (w 0xc40418003001a 0xc2020c0410032 0x3a028c019010e 0x10402bc01107de) (w 0x1c5c2f187ae80c3 0x177c010843280c7 0x191c01285a100c6 0xc4030805113f6)) (q (w 0x8603082ff0032 0x104010815b0045 0x8601a8019001e 0x1d5400f87350009) (w 0x10c010803301fe 0x4400780030062 0xf421940058032 0x4400c87150436))) (q (q (w 0x86000878d002e 0x1b3c0108cc10f31 0x1c5410d85df02f6 0x43c680170162) (w 0x860028019001e 0x1d1438e802b0fd1 0x1ad2011c0030fd6 0x10dc2b787850382)) (q (w 0x34411b402b801e 0x77c011802b075e 0x148c01280630866 0x15e44a685a1010e) (w 0x15d434789fb0c8e 0x1ee4603869e8047 0xc2bd86750eee 0xce04380208063)))) (q (q (q (w 0xd640f89410c5d 0xf63f586170e39 0x1c1409f81ef103d 0x77403c819b0132) (w 0x9f4227404183be 0x185c01a40438e52 0xfe402080ed0086 0x77c01583af007a)) (q (w 0x177c219817702e6 0x193401980250b42 0x1a3c2bd887f011e 0x8c01880030aea) (w 0x4400c80050042 0xc1b4802a8047 0x15c011402b8a6e 0xc603180248047))) (q (q (w 0x8c04380250056 0x1400c89fb0c8e 0xc2002c0210022 0xfbc4fd8647005e) (w 0x7c2b0800d0076 0x3c0088021000a 0x1d742ec40058032 0x1e3405887150436)) (q (w 0x2e1a010c00f0002 0x20c2bc847317ba 0x8e00780050022 0x10e42ef84d9052d) (w 0xc01885a105fe 0x21c4fd8647001e 0x6400280210046 0x2e3c1c440218022)))))))) (q (q (q (q (w 0x341fb83ef045e 0x6400284b70042 0x156a002c00f0022 0x6dc3cb8415043a) (w 0x1e64000878d000a 0x10ca008c0010f4e 0x86c00782a70216 0x1e3400880450e2a)) (q (w 0x101c01240198002 0x7c42f3826b00d6 0x1a0c31c8141021e 0x1de44fd85df0866) (w 0x11438a821b0032 0x1e4c3d3879f0022 0xc000878d0f36 0x21c010c005001e))) (q (q (w 0x1ec413087b68047 0x9400187ab0f7e 0x6da015c9fb0c72 0x6cc00e402f800a) (w 0x8c015401d8e46 0x84017805c8047 0x17c010402b8046 0xac413801d0063)) (q (w 0x8404786070046 0x8e0648020803b 0x1ebc38b83030f71 0xae0d880030f56) (w 0x5b43a080f90099 0x177c219817103be 0xac00781b10b42 0x1401080230062)))) (q (q (w 0x124097804a8067 0x2e3c1ad4035807e 0xd240138461144e 0xac0198035198a) (w 0x6c400180230062 0x3c0028021003a 0x1ec435983d8803b 0x17c00840218f7e)) (w 0x74002815c8047 0x9e0118011001e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,55),(1,207),(2,1589363),(4,98967590600843),(6,1835041),(7,240),(8,1117015865910804512),(9,1116999370752311329),(10,1117015865909755937),(11,12214255649),(12,1117013117131735072),(13,69520835371022564536885335),(14,136354878472224),(15,1761313),(16,9150593952644214554656),(17,1117015865910599712),(18,1753174),(19,1117015865909690400),(20,75263934179643330485428338),(21,119857237344320),(22,13355929156955451023407),(23,1794242),(26,1053928084375871535),(27,824244503379976225),(28,12618397168377973661775),(34,123707273224246),(35,175926222979104),(36,8633778867209891225647),(39,1085491218274721841),(41,41210611668880781274795292078318821408),(42,9150625498738769936448),(47,136352462463133),(70,75264266356163329856495648),(71,413),(73,9150598488137800417463),(84,238051448553519),(100,136354140274871),(104,53332488683552),(143,132502560841774),(158,1597611),(161,100063209406518),(173,1085491218274721838),(174,72846303851787962955448352),(191,702645114417717281),(211,1121528813467484317),(216,1925234),(219,1794162),(299,1121449639636639776),(341,1040455772025577518),(385,58829979639837),(394,15839617219),(407,1711434386572673089),(414,136905372786883),(450,824257699667869742),(497,4362469408),(507,1121528813467697346),(509,8560329705974331457736),(537,35738154893344),(538,70730425570698807533633583),(568,7181140015),(632,1499222),(650,107212048482320),(655,7181180975),(656,85766269501472),(663,26391433527334),(680,8633778838071021142063),(701,424),(710,12618090917005437362255),(720,1278013),(731,3547451),(751,35738154827808),(778,66527433523256),(782,93463790362641),(796,3514711),(817,3948067152569081397327),(826,3481963),(835,172630506594333),(852,35737349365777),(875,75264524655616365983866994),(928,873799495061684270),(956,4362420253),(967,132503433453614),(990,132502762119214),(1020,11585672299650516713519),(1046,3288711211),(1065,12282052632),(1190,123159933321309),(1277,428),(1302,1085496168627806416),(1343,927820697337643055),(1353,432),(1404,235851754463306),(1492,123709689503900),(1604,1085497267669303441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400952 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x8c008802109e1 0xc600281b08043 0x10d43fc805301a1 0xc54985b70062) (w 0xbc0088023129a 0x1c52008c021004e 0x1e5c0a180450606 0xc00087930032)) (q (w 0x15400cc011000a 0x62010c005003a 0x140ae802380be 0x6600c800f003a) (w 0x6401a804f0bbd 0x6c401080230b42 0x46002800f0022 0x400880c9002d))) (q (q (w 0x4400080128033 0x400a80108027 0x56c01b802a802b 0x4400b80150032) (w 0x4c00780050002 0x1eac2a887ae803b 0xd2404940218006 0x2ea40008017003e)) (q (w 0x5400c80110026 0x740108037001e 0x5c00c81b10026 0x4600280010022) (w 0x1e6400b878d04ae 0x4e000802f0f2e 0x1de42ef84711059 0x1c543c6821b002e)))) (q (q (q (w 0x3c0088013034e 0x4e00080310f42 0x1ebc15f8af913f5 0x140d887b9036e) (w 0x563d880030f56 0x77c1c287bd0e81 0x341f1804702e2 0x6c401786d7002a)) (q (w 0x181c0078013000a 0x6c40468011011e 0x54008800d000a 0x1e3c004400d805e) (w 0x1401540098f7a 0x3c008800d034e 0x77c0d38520802b 0x6c436b80090e82))) (q (q (w 0x4c0db8015001a 0x5e0078011000a 0x5400b815b02fd 0x1d04100800d034e) (w 0x6c40db86d70012 0x440098005001e 0x2a4c05480488013 0x540ef8028802b)) (q (w 0x15a451640158866 0xdc1a4802908c2 0x6c4010801507ee 0x168400280090026) (w 0x4400681a7005e 0x1e400d4005801e 0x2c04380250006 0x140008791000e))))) (q (q (q (q (w 0x214a004c0050f9a 0x12941dc861503f2 0x2419e83fb0fca 0x97c0078087004a) (w 0x43c8800b04c6 0x143e680030f52 0x1c6c30e86a88013 0x1f0c3d4813d013e)) (q (w 0x47c28a80050006 0x14003800f027a 0x942c681b0801b 0x1f5c4fd8639010e) (w 0x43c880030f86 0x46002800d0f96 0x198c02d805907c5 0x343e580110fb6))) (q (q (w 0x4f4007811f0a2a 0x1e4404380250f52 0x1f0c3eb80070002 0x1c6a006c003000a) (w 0x15e404f87db0d0e 0x14008ca930b6e 0xe43c84013801a 0x1f5c4fd86390002)) (q (w 0x4c3e580030f86 0x147c3ed4013800a 0x1ea400680130362 0x44155400d800a) (w 0x43c8825904be 0xcba008c005001a 0x1ea418a81b109ce 0xcf43f2808f0d56)))) (q (q (w 0x4e002800f001a 0x139c53f81711911 0x1f6c097802d0a5e 0x19d400887cb0026) (w 0xaac25180ed0af6 0x1e443e18009001a 0x97c00382590016 0x4001800f000a)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h29 h55 h59 h61 h62 h79 h80 h95 h96 h111 h119 h123 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u77 := (R (R (R (R u79 (R Z774 u71 71) 79) u80 80) u95 95) u111 111)
  have u75 := (R (R (R (R u79 (R Z775 u71 71) 79) u80 80) u95 95) u111 111)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2400952 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4118,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1430,(R u125 Z2308 125),Z3595⟩,⟨(R u75 Z548 75),Z1766,(R u98 (R u82 Z2583 82) 98),Z3827⟩,⟨Z962,Z1985,(R Z2805 u126 126),Z3932⟩,⟨Z1196,(R u98 Z2145 98),(R u62 Z3197 62),Z4027⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4136,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u62 (R u29 Z1509 29) 62),(R u62 Z2343 62),Z3670⟩,⟨(R u79 (R u77 Z659 77) 79),(R u34 Z1811 34),(R (R Z2645 u119 119) u123 123),Z3861⟩,⟨(R u82 Z1009 82),Z2027,(R Z2911 u128 128),Z3951⟩,⟨(R u29 Z1247 29),(R (R Z2193 u11 11) u59 59),(R u63 Z3272 63),Z4045⟩⟩,⟨⟨⟨Z287,Z4155,Z287,Z287⟩,Z1620,(R u63 Z2390 63),Z3735⟩,⟨(R Z798 u15 15),Z1867,Z2691,Z3884⟩,⟨(R u18 Z1077 18),Z2053,Z2969,Z3991⟩,⟨(R u82 Z1323 82),Z2233,Z3434,Z4079⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),(R u34 (R Z1729 u2 2) 34),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3784⟩,⟨(R u82 Z907 82),(R u34 Z1918 34),Z2745,Z3913⟩,⟨(R u7 Z1132 7),Z2091,(R Z3093 u59 59),Z4008⟩,⟨Z1395,Z2261,Z3536,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4122,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1445 u96 96),(R u77 Z2320 77),Z3615⟩,⟨(R u75 Z558 75),Z1780,Z2598,Z3832⟩,⟨Z967,(R (R (R Z2009 u71 71) u111 111) u119 119),Z2875,Z3936⟩,⟨Z1211,(R u98 Z2154 98),(R u62 (R Z3201 u61 61) 62),Z4031⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4141,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u62 Z1516 62),Z2356,Z3684⟩,⟨(R Z695 u13 13),(R u98 Z1828 98),Z2653,Z3868⟩,⟨(R u29 Z1025 29),Z2031,Z2922,Z3955⟩,⟨Z1265,(R u75 Z2205 75),Z3318,(R Z4066 u96 96)⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4160,(R u7 Z307 7),(R u7 Z307 7)⟩,Z1629,Z2435,Z3741⟩,⟨(R u18 (R u1 Z838 1) 18),Z1881,Z2699,Z3896⟩,⟨(R u18 Z1089 18),Z2057,Z2989,Z3995⟩,⟨Z1341,Z2241,Z3456,Z4083⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),(R u98 Z1735 98),Z2512,Z3792⟩,⟨(R u82 Z914 82),(R u98 Z1932 98),(R u62 Z2755 62),Z3918⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2112 u73 73),Z3117,Z4012⟩,⟨Z1401,Z2267,Z3561,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4127,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u29 (R Z1471 u13 13) 29) u61 61),Z2330,Z3619⟩,⟨(R Z588 u11 11),Z1794,(R (R Z2619 u55 55) u59 59),Z3840⟩,⟨(R u18 Z983 18),Z2014,(R Z2883 u55 55),Z3942⟩,⟨Z1218,(R u98 Z2161 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4037⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4145,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,(R u63 (R u29 Z1557 29) 63),Z2368,Z3716⟩,⟨Z790,(R u98 Z1838 98),Z2665,Z3876⟩,⟨(R u29 Z1043 29),Z2042,(R (R Z2938 u59 59) u61 61),Z3959⟩,⟨(R u18 Z1290 18),Z2224,Z3333,(R Z4070 u96 96)⟩⟩,⟨⟨(R (R u7 Z322 7) u15 15),(R u34 (R u1 Z1663 1) 34),Z2456,Z3760⟩,⟨(R u82 (R u65 Z864 65) 82),Z1894,(R (R Z2721 u55 55) u61 61),(R Z3903 u96 96)⟩,⟨(R u82 Z1103 82),Z2065,Z3007,Z3999⟩,⟨(R (R Z1364 u11 11) u59 59),Z2252,Z3488,Z4089⟩⟩,⟨⟨Z472,(R u98 Z1740 98),Z2538,Z3801⟩,⟨Z926,(R u98 Z1942 98),(R u62 Z2767 62),Z3923⟩,⟨Z1182,Z2117,(R Z3121 u123 123),(R Z4019 u96 96)⟩,⟨Z1407,Z2276,Z3577,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4131,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u29 Z1502 29),(R u62 Z2335 62),Z3639⟩,⟨(R u75 Z600 75),(R u34 Z1800 34),Z2636,Z3854⟩,⟨(R u82 Z999 82),Z2020,(R (R Z2906 u119 119) u128 128),Z3947⟩,⟨(R Z1234 u96 96),Z2172,(R u63 (R u62 Z3268 62) 63),Z4041⟩⟩,⟨⟨⟨Z261,Z4149,Z261,Z261⟩,(R u63 (R u29 Z1568 29) 63),(R Z2379 u126 126),Z3722⟩,⟨Z794,Z1852,Z2679,Z3880⟩,⟨(R Z1070 u93 93),Z2046,(R Z2962 u123 123),Z3984⟩,⟨(R u18 Z1302 18),Z2229,Z3341,(R Z4074 u96 96)⟩⟩,⟨⟨(R u7 Z362 7),(R u98 (R u65 Z1689 65) 98),Z2472,Z3765⟩,⟨(R u82 Z901 82),(R u34 Z1906 34),(R u125 Z2731 125),Z3908⟩,⟨(R u82 Z1113 82),Z2077,Z3086,Z4004⟩,⟨(R u75 Z1375 75),Z2256,Z3495,Z4093⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z1751,(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨Z948,(R u98 Z1949 98),Z2782,Z3928⟩,⟨Z1189,(R u34 Z2131 34),(R u127 (R u125 Z3164 125) 127),Z4023⟩,⟨Z1413,(R (R Z2300 u13 13) u61 61),Z3589,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4119,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1436,(R u125 Z2310 125),Z3596⟩,⟨(R u79 (R u75 Z555 75) 79),Z1768,(R u98 (R u82 Z2586 82) 98),Z3828⟩,⟨Z963,(R (R Z2005 u111 111) u119 119),Z2859,Z3933⟩,⟨Z1197,(R u98 Z2148 98),(R u62 (R Z3198 u61 61) 62),Z4028⟩⟩,⟨⟨⟨Z146,Z4137,Z146,Z146⟩,(R u62 (R u29 Z1510 29) 62),(R u62 Z2345 62),Z3680⟩,⟨(R (R u77 (R Z669 u73 73) 77) u93 93),(R u34 Z1813 34),(R (R Z2646 u119 119) u123 123),Z3862⟩,⟨(R u82 Z1011 82),Z2028,Z2912,Z3952⟩,⟨(R u29 Z1248 29),(R (R Z2195 u11 11) u59 59),(R u63 Z3273 63),Z4046⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4156,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1623,(R u63 Z2394 63),Z3737⟩,⟨Z830,Z1875,Z2693,Z3885⟩,⟨(R u18 Z1083 18),Z2054,(R u62 Z2972 62),Z3992⟩,⟨(R u82 Z1329 82),Z2235,Z3437,Z4080⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),(R u98 Z1730 98),Z2488,Z3786⟩,⟨(R u82 Z909 82),(R u34 Z1922 34),(R u125 Z2746 125),Z3914⟩,⟨(R Z1151 u55 55),Z2093,(R Z3094 u59 59),Z4009⟩,⟨Z1398,Z2262,Z3539,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4124,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1446 u96 96),(R u125 (R u77 Z2321 77) 125),Z3616⟩,⟨(R u75 (R Z562 u73 73) 75),Z1789,Z2604,Z3833⟩,⟨Z969,(R (R (R Z2010 u71 71) u111 111) u119 119),Z2878,Z3937⟩,⟨Z1212,(R u98 Z2157 98),(R u63 Z3235 63),Z4032⟩⟩,⟨⟨⟨Z194,Z4142,Z194,Z194⟩,(R (R (R Z1548 u93 93) u96 96) u126 126),Z2357,Z3686⟩,⟨(R Z723 u80 80),(R u98 Z1829 98),Z2655,Z3873⟩,⟨(R u29 Z1032 29),Z2039,(R (R Z2933 u59 59) u61 61),Z3956⟩,⟨(R (R Z1282 u73 73) u93 93),(R u75 Z2211 75),Z3319,(R Z4067 u96 96)⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4162,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1630,Z2448,Z3756⟩,⟨(R u18 (R u1 Z840 1) 18),Z1882,Z2700,Z3899⟩,⟨(R u18 Z1094 18),Z2059,Z2994,Z3996⟩,⟨Z1343,Z2242,Z3458,Z4084⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1736 98),Z2513,Z3794⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1936 98),Z2756,Z3920⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z2114 u73 73),(R (R Z3118 u123 123) u128 128),Z4013⟩,⟨Z1403,Z2268,Z3572,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4128,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R u29 (R Z1473 u13 13) 29) u61 61),Z2331,Z3620⟩,⟨(R Z590 u11 11),Z1795,(R (R Z2620 u55 55) u59 59),Z3847⟩,⟨(R u18 Z985 18),Z2016,(R Z2884 u55 55),Z3943⟩,⟨Z1224,Z2166,(R u63 (R u62 Z3265 62) 63),Z4038⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4146,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,(R u63 Z1560 63),Z2370,Z3718⟩,⟨Z791,(R u98 Z1839 98),Z2670,Z3877⟩,⟨Z1052,Z2043,(R u125 Z2944 125),Z3981⟩,⟨(R u18 Z1293 18),Z2226,Z3335,(R Z4071 u96 96)⟩⟩,⟨⟨Z353,(R u34 (R u1 Z1666 1) 34),Z2458,Z3762⟩,⟨(R u82 (R u65 Z866 65) 82),Z1900,(R (R Z2722 u55 55) u61 61),Z3905⟩,⟨(R u82 Z1107 82),Z2067,(R Z3016 u126 126),Z4000⟩,⟨(R (R Z1366 u11 11) u59 59),Z2253,Z3489,Z4090⟩⟩,⟨⟨Z498,(R u98 Z1742 98),Z2539,Z3803⟩,⟨Z934,(R u98 Z1943 98),(R u62 Z2768 62),(R Z3925 u96 96)⟩,⟨Z1184,(R u34 Z2119 34),(R (R Z3122 u123 123) u128 128),Z4020⟩,⟨Z1410,Z2277,Z3578,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4133,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u29 Z1503 29),(R u62 Z2337 62),Z3641⟩,⟨(R Z617 u80 80),(R u34 Z1801 34),(R (R Z2641 u119 119) u123 123),Z3858⟩,⟨(R u82 Z1000 82),Z2021,(R (R Z2907 u119 119) u128 128),Z3948⟩,⟨Z1235,Z2175,(R u63 Z3269 63),Z4042⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4150,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u63 Z1571 63),(R Z2380 u126 126),Z3724⟩,⟨Z795,Z1854,Z2681,Z3881⟩,⟨(R Z1074 u93 93),Z2047,Z2965,(R Z3987 u96 96)⟩,⟨(R u18 Z1303 18),Z2230,Z3380,(R Z4075 u96 96)⟩⟩,⟨⟨(R u7 Z363 7),(R u98 (R u65 Z1692 65) 98),(R (R Z2482 u111 111) u128 128),Z3771⟩,⟨(R u82 Z902 82),(R u34 Z1910 34),(R u125 Z2734 125),Z3909⟩,⟨(R u82 Z1115 82),Z2080,Z3087,Z4005⟩,⟨(R u75 Z1381 75),Z2257,Z3496,Z4094⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z1754,(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨Z952,Z1958,Z2783,Z3929⟩,⟨Z1190,(R u34 Z2132 34),(R (R u125 (R Z3175 u93 93) 125) u126 126),Z4024⟩,⟨Z1415,(R (R Z2301 u13 13) u61 61),Z3591,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4120,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1441 u96 96),(R u77 Z2311 77),Z3613⟩,⟨(R u79 (R u75 Z556 75) 79),Z1777,(R u98 (R u82 Z2587 82) 98),Z3829⟩,⟨Z964,(R (R Z2006 u71 71) u111 111),Z2871,Z3934⟩,⟨Z1200,(R u98 Z2151 98),(R u62 (R Z3199 u61 61) 62),Z4029⟩⟩,⟨⟨⟨Z158,Z4138,Z158,Z158⟩,(R u62 Z1513 62),(R u62 Z2348 62),Z3682⟩,⟨Z671,(R u98 Z1826 98),Z2647,Z3864⟩,⟨(R u82 Z1012 82),Z2029,Z2920,Z3953⟩,⟨(R u29 Z1254 29),(R (R Z2196 u11 11) u59 59),(R u63 Z3274 63),Z4047⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4158,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1626,(R u63 Z2396 63),Z3738⟩,⟨(R u18 (R u1 Z833 1) 18),Z1877,Z2696,Z3886⟩,⟨(R u18 Z1087 18),Z2055,(R u62 Z2977 62),Z3993⟩,⟨(R u82 Z1334 82),Z2236,Z3439,Z4081⟩⟩,⟨⟨(R Z402 u71 71),(R u98 Z1731 98),Z2499,Z3787⟩,⟨(R u82 Z910 82),(R u34 Z1923 34),(R Z2749 u119 119),Z3915⟩,⟨Z1156,Z2096,(R Z3096 u59 59),Z4010⟩,⟨Z1399,Z2265,Z3543,Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4125,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,(R (R u29 Z1469 29) u61 61),(R u125 (R u77 Z2322 77) 125),Z3617⟩,⟨Z565,Z1790,(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨(R u18 Z972 18),Z2011,(R Z2880 u55 55),Z3938⟩,⟨Z1214,(R u98 Z2158 98),(R u63 Z3236 63),(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4143,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R (R Z1549 u93 93) u96 96) u126 126),Z2359,Z3697⟩,⟨Z788,(R u98 Z1836 98),Z2656,Z3874⟩,⟨(R u29 Z1037 29),Z2040,(R (R Z2934 u59 59) u61 61),Z3957⟩,⟨(R (R Z1286 u73 73) u93 93),(R (R Z2217 u111 111) u123 123),Z3327,(R Z4068 u96 96)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4163,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1631,Z2450,Z3758⟩,⟨(R u82 (R u65 Z859 65) 82),Z1892,Z2707,Z3900⟩,⟨(R u18 Z1095 18),Z2060,Z2995,Z3997⟩,⟨(R Z1362 u11 11),Z2247,Z3470,Z4086⟩⟩,⟨⟨Z460,(R u98 Z1737 98),Z2525,Z3799⟩,⟨Z917,(R u98 Z1937 98),(R u62 Z2761 62),Z3921⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2115 u73 73),(R (R Z3119 u123 123) u128 128),Z4014⟩,⟨Z1404,Z2269,Z3574,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4129,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1500,(R u62 Z2332 62),Z3632⟩,⟨(R u75 Z595 75),Z1796,Z2623,Z3848⟩,⟨(R u82 Z997 82),Z2017,Z2897,Z3944⟩,⟨(R Z1229 u96 96),Z2170,(R u63 (R u62 Z3266 62) 63),Z4039⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4147,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,(R u63 Z1562 63),(R Z2376 u126 126),Z3719⟩,⟨Z792,(R u98 Z1840 98),Z2673,Z3878⟩,⟨Z1053,Z2044,Z2946,Z3982⟩,⟨(R u18 Z1297 18),Z2227,Z3337,(R Z4072 u96 96)⟩⟩,⟨⟨(R u7 Z357 7),(R u34 (R u1 Z1668 1) 34),Z2459,Z3763⟩,⟨(R u18 Z894 18),Z1903,(R (R Z2724 u55 55) u61 61),Z3906⟩,⟨(R u82 Z1108 82),Z2070,(R Z3017 u126 126),Z4002⟩,⟨(R (R Z1367 u11 11) u59 59),Z2254,Z3491,Z4091⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u98 (R Z1745 u66 66) 98),Z2541,Z3806⟩,⟨Z935,(R u98 Z1944 98),Z2769,Z3926⟩,⟨Z1186,(R u34 Z2122 34),(R u127 (R u125 Z3161 125) 127),Z4021⟩,⟨Z1411,(R Z2297 u61 61),Z3579,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4134,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u62 (R u29 Z1504 29) 62),(R u62 Z2339 62),Z3644⟩,⟨(R u79 (R u77 Z646 77) 79),(R u34 Z1802 34),(R (R Z2642 u119 119) u123 123),Z3859⟩,⟨(R u82 Z1007 82),Z2025,(R (R Z2909 u119 119) u128 128),Z3949⟩,⟨(R u29 Z1236 29),Z2181,(R u63 Z3270 63),Z4043⟩⟩,⟨⟨⟨Z275,Z4153,Z275,Z275⟩,Z1617,(R u63 Z2385 63),Z3726⟩,⟨Z796,Z1860,Z2682,Z3882⟩,⟨(R Z1075 u93 93),Z2051,(R u62 Z2966 62),(R Z3988 u96 96)⟩,⟨(R u18 Z1306 18),Z2231,Z3384,(R Z4076 u96 96)⟩⟩,⟨⟨Z379,(R u98 (R u65 Z1694 65) 98),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3773⟩,⟨(R u82 Z903 82),(R u34 Z1916 34),(R u125 Z2735 125),Z3911⟩,⟨Z1129,Z2086,Z3091,Z4006⟩,⟨(R (R Z1389 u95 95) u123 123),Z2258,Z3498,Z4096⟩⟩,⟨⟨(R u75 Z546 75),Z1763,(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨Z960,Z1959,Z2795,Z3930⟩,⟨Z1191,(R u34 Z2134 34),(R u62 Z3194 62),Z4025⟩,⟨Z1424,(R (R Z2302 u13 13) u61 61),Z3593,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4121,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1443 u96 96),(R u125 (R u77 Z2312 77) 125),Z3614⟩,⟨(R u79 (R u75 Z557 75) 79),Z1778,Z2594,Z3830⟩,⟨Z966,(R (R (R Z2008 u71 71) u111 111) u119 119),Z2872,Z3935⟩,⟨Z1202,(R u98 Z2152 98),(R u62 (R Z3200 u61 61) 62),Z4030⟩⟩,⟨⟨⟨Z159,Z4139,Z159,Z159⟩,(R u62 Z1515 62),(R u62 Z2349 62),Z3683⟩,⟨(R Z694 u13 13),(R u98 Z1827 98),Z2652,Z3866⟩,⟨Z1023,Z2030,Z2921,Z3954⟩,⟨Z1259,(R u75 Z2200 75),Z3317,Z4048⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4159,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1628,(R u63 Z2399 63),Z3739⟩,⟨(R u18 (R u1 Z836 1) 18),Z1880,Z2697,Z3895⟩,⟨(R u18 Z1088 18),Z2056,(R u62 Z2978 62),Z3994⟩,⟨Z1337,Z2240,Z3452,Z4082⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),(R u98 Z1732 98),Z2511,Z3789⟩,⟨(R u82 Z912 82),(R u34 Z1924 34),Z2753,Z3916⟩,⟨(R (R Z1176 u71 71) u95 95),Z2102,Z3113,Z4011⟩,⟨Z1400,Z2266,Z3553,Z4103⟩⟩⟩,⟨⟨⟨⟨Z88,Z4126,Z88,Z88⟩,(R (R u29 (R Z1470 u13 13) 29) u61 61),Z2329,Z3618⟩,⟨Z585,Z1791,(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨(R u18 Z981 18),Z2013,(R Z2881 u55 55),Z3941⟩,⟨Z1215,(R u98 Z2160 98),(R u63 Z3246 63),Z4036⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4144,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R Z1550 u93 93) u96 96) u126 126),Z2362,Z3706⟩,⟨Z789,(R u98 Z1837 98),Z2664,Z3875⟩,⟨(R u29 Z1038 29),Z2041,(R (R Z2935 u59 59) u61 61),Z3958⟩,⟨Z1288,Z2223,Z3328,(R Z4069 u96 96)⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4165,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1659,Z2453,Z3759⟩,⟨(R u82 (R u65 Z862 65) 82),Z1893,Z2710,Z3901⟩,⟨Z1100,Z2064,Z3001,Z3998⟩,⟨(R Z1363 u59 59),Z2250,Z3473,Z4088⟩⟩,⟨⟨Z471,(R u98 Z1739 98),Z2537,Z3800⟩,⟨Z922,(R u98 Z1938 98),(R u62 Z2762 62),Z3922⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2116 u73 73),(R (R Z3120 u123 123) u128 128),Z4017⟩,⟨Z1406,Z2273,Z3575,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4130,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u29 Z1501 29),Z2333,Z3633⟩,⟨(R u75 Z599 75),Z1799,Z2630,Z3849⟩,⟨(R u82 Z998 82),Z2019,Z2904,(R Z3946 u96 96)⟩,⟨(R Z1230 u96 96),Z2171,(R u63 (R u62 Z3267 62) 63),Z4040⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4148,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u63 (R u29 Z1566 29) 63),(R Z2378 u126 126),Z3721⟩,⟨Z793,(R u98 Z1841 98),Z2678,Z3879⟩,⟨Z1065,Z2045,(R u125 Z2956 125),Z3983⟩,⟨(R u18 Z1299 18),Z2228,Z3339,(R Z4073 u96 96)⟩⟩,⟨⟨(R u7 Z361 7),(R u34 (R u1 Z1669 1) 34),Z2460,Z3764⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,(R (R Z2726 u55 55) u61 61),Z3907⟩,⟨(R u82 Z1109 82),Z2076,Z3071,Z4003⟩,⟨(R u75 Z1370 75),Z2255,Z3493,Z4092⟩⟩,⟨⟨(R u79 (R u75 Z543 75) 79),Z1746,(R u34 (R u18 Z2551 18) 34),Z3809⟩,⟨Z941,(R u98 Z1948 98),Z2776,Z3927⟩,⟨Z1187,(R u34 Z2125 34),(R u127 (R u125 Z3162 125) 127),Z4022⟩,⟨Z1412,(R (R Z2299 u13 13) u61 61),Z3582,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4135,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u62 (R u29 Z1507 29) 62),(R u62 Z2341 62),Z3661⟩,⟨(R u79 (R u77 Z648 77) 79),(R u34 Z1810 34),(R Z2643 u119 119),Z3860⟩,⟨(R u82 Z1008 82),Z2026,(R (R Z2910 u119 119) u128 128),Z3950⟩,⟨(R u29 Z1242 29),(R Z2191 u59 59),(R u63 Z3271 63),Z4044⟩⟩,⟨⟨⟨Z277,Z4154,Z277,Z277⟩,Z1618,(R u63 Z2388 63),Z3733⟩,⟨Z797,Z1866,Z2690,Z3883⟩,⟨Z1076,Z2052,Z2968,Z3990⟩,⟨(R u82 Z1316 82),Z2232,Z3397,(R Z4077 u96 96)⟩⟩,⟨⟨Z395,(R u98 (R u65 Z1695 65) 98),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3774⟩,⟨(R u82 Z906 82),(R u34 Z1917 34),(R u125 Z2743 125),Z3912⟩,⟨Z1130,Z2088,(R Z3092 u59 59),Z4007⟩,⟨Z1394,Z2259,Z3531,Z4097⟩⟩,⟨⟨(R u75 Z547 75),Z1764,(R u98 (R u82 Z2577 82) 98),Z3826⟩,⟨Z961,(R Z1979 u55 55),(R Z2804 u126 126),Z3931⟩,⟨Z1192,(R u34 Z2137 34),(R u62 Z3196 62),Z4026⟩,⟨Z1429,Z2307,Z3594,Z4117⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
