import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2521806 : Store4 := (node (node (node (node (node (lf 155659) (lf 26941189333009) (lf 1810525) (lf 3359063)) (node (lf 783705509597364358) (lf 12550815898) (lf 1876195) (lf 3473791)) (node (lf 981886983818403986) (lf 99740291233316286277107722) (lf 132506990543024) (lf 15704342563)) (node (lf 7046766631) (lf 132506252353681) (lf 3522833) (lf 131956025983066))) (node (node (lf 9597689991) (lf 16174686377) (lf 139103053766869) (lf 3490145)) (node (lf 1812127763) (lf 12349472928) (lf 16175145129) (lf 9664610320)) (node (lf 1288081172622163990) (lf 7315628109) (lf 2007257) (lf 11677777966)) (node (lf 58827831877675) (lf 14228807826) (lf 3162411) (lf 933989))) (node (node (lf 10403029131) (lf 1482805) (lf 6376087639) (lf 3441003)) (node (lf 204823) (lf 56630687899719) (lf 62129722712141) (lf 16107044888)) (node (lf 15100813469) (lf 114912858300559) (lf 14020102025498824769596) (lf 138550948364346)) (node (lf 6862972516324592599178) (lf 47834326425623) (lf 3522871) (lf 6862972516324592599178))) (node (node (lf 1140973575) (lf 1515577) (lf 123709622460577) (lf 3506547)) (node (lf 3959660571) (lf 14027399367) (lf 9298240007367613317292) (lf 10469916700)) (node (lf 1876137) (lf 62127843418129) (lf 3195139) (lf 13825359950)) (node (lf 1433647) (lf 123159866671304) (lf 3260741) (lf 1433647)))) (node (node (node (lf 1335431) (lf 11216124826914660876304) (lf 68725718605853) (lf 3490135)) (node (lf 82209907429036952849072140) (lf 68723570860085) (lf 57731273482311) (lf 85771570872336)) (node (lf 85837127663781805736280084) (lf 129207314800843) (lf 1666395641519816786) (lf 933923)) (node (lf 11879653543) (lf 1728595) (lf 3408159) (lf 15369764960))) (node (node (lf 7305658333200028598407) (lf 1466419) (lf 123709890928797) (lf 3309923)) (node (lf 5570256915) (lf 811075) (lf 58830516477995) (lf 1335320)) (node (lf 1318945) (lf 13758980237) (lf 1777849) (lf 138550143057966)) (node (lf 58827831861259) (lf 7852433491) (lf 3522861) (lf 15704342630))) (node (node (lf 13624270987) (lf 7852204085) (lf 778327) (lf 3178861)) (node (lf 5838659603) (lf 56630687883271) (lf 110016824868412175078228012) (lf 10940022812)) (node (lf 352291) (lf 114363102478478) (lf 139104597410012) (lf 15704342595)) (node (lf 1417261) (lf 12617996332616565440534) (lf 3326265) (lf 1417261))) (node (node (lf 5301739535) (lf 1515701) (lf 123709555343520) (lf 3342709)) (node (lf 6107127827) (lf 15638077641) (lf 62129722695729) (lf 12482723875)) (node (lf 1026919682631073954) (lf 123709085573325) (lf 3326211) (lf 827478)) (node (lf 1360113478899384334) (lf 50033349713947) (lf 3211591) (lf 1360113478899384334)))) (node (node (node (lf 89070240874630) (lf 11879702697) (lf 53332555702301) (lf 3440987)) (node (lf 97317584773263) (lf 68723570810909) (lf 1612345848116297766) (lf 113259361976336)) (node (lf 990879889489084564) (lf 981897982156300426) (lf 2007157) (lf 102266258800686)) (node (lf 12416589993) (lf 63227623530515) (lf 3522847) (lf 15033319520))) (node (node (lf 2885787659) (lf 63225475784723) (lf 139103053717661) (lf 3457383)) (node (lf 14161240211) (lf 1876169) (lf 1630361895557480490) (lf 13825064984)) (node (lf 2214797329) (lf 1695823) (lf 2072701) (lf 119859250413626)) (node (lf 102816082665643) (lf 16443416787) (lf 3506479) (lf 131957099724906))) (node (node (lf 15944059559947) (lf 16443187381) (lf 53332287299617) (lf 3375473)) (node (lf 712727) (lf 13826064583) (lf 132507057873069) (lf 10469687324)) (node (lf 1400995) (lf 53331750412365) (lf 139104597410012) (lf 13825130574)) (node (lf 4094042157) (lf 53332287348809) (lf 3506491) (lf 4094042157))) (node (node (lf 3154239495) (lf 33539064422427) (lf 106994141370980030466244642) (lf 3219847)) (node (lf 85232590957988797898440714) (lf 1663051) (lf 13577380161132188794928) (lf 704547)) (node (lf 3154436103) (lf 132505178595529) (lf 3514795) (lf 16107044950)) (node (lf 792729753094504590) (lf 12765570287405265141786) (lf 3342667) (lf 792729753094504590)))) (node (node (node (lf 4764852231) (lf 11879686289) (lf 123709890978005) (lf 3244381)) (node (lf 114910844690577) (lf 12349472928) (lf 62129454243913) (lf 15369109520)) (node (lf 2214813711) (lf 6241755211) (lf 16980549845) (lf 119858445107246)) (node (lf 15637749897) (lf 63228026183699) (lf 3260709) (lf 15704342629))) (node (node (lf 2885902347) (lf 92487031319405306755432466) (lf 9298167940976408625308) (lf 3309929)) (node (lf 46731190542357) (lf 125358554317000) (lf 129758144315562) (lf 827416)) (node (lf 53328528777241) (lf 100948774286038799349235726) (lf 70926889492541) (lf 12483084346)) (node (lf 102816082649227) (lf 14564368533) (lf 3408183) (lf 138554572243056))) (node (node (lf 918828891648401546) (lf 170428060811302) (lf 106390194929471083827036192) (lf 3359091)) (node (lf 48932092846089) (lf 5973286983) (lf 139104396091565) (lf 15369207836)) (node (lf 10773348927599370633250) (lf 53331750412305) (lf 8658067553) (lf 15369617486)) (node (lf 11611234445) (lf 53332287234073) (lf 3547567) (lf 11611234445))) (node (node (lf 113809185431691) (lf 1414163272302936090) (lf 827491) (lf 3359103)) (node (lf 120409073868947) (lf 58829979639883) (lf 132507057660081) (lf 15033172003)) (node (lf 96218610196615) (lf 132506252353741) (lf 3522823) (lf 14630559834)) (node (lf 96218677297294) (lf 120960977617050) (lf 3490127) (lf 96218677297294))))) (node (node (node (node (lf 9518817198302440800262) (lf 62125695688745) (lf 53332555817045) (lf 3408215)) (node (lf 927820697673220230) (lf 12550750362) (lf 1908965) (lf 3506559)) (node (lf 981886983818403978) (lf 120410416455883) (lf 132506722107568) (lf 15704809578)) (node (lf 3825606697) (lf 8265082710607389065360) (lf 3244315) (lf 14630666330))) (node (node (lf 11208351879) (lf 132503030800529) (lf 139103053766861) (lf 3514795)) (node (lf 3422740499) (lf 581699) (lf 132506789159081) (lf 138548129792016)) (node (lf 1288081172622163982) (lf 14027432139) (lf 2007225) (lf 128654538260526)) (node (lf 32438747488267) (lf 1744981) (lf 3244331) (lf 1876082))) (node (node (lf 13624254603) (lf 3825639475) (lf 6376087631) (lf 3457387)) (node (lf 5838675991) (lf 56630687948871) (lf 62129722712109) (lf 933912)) (node (lf 15100813457) (lf 114363102478534) (lf 14020102025498287898684) (lf 704579)) (node (lf 8633913991695816810658) (lf 12617996333166656897094) (lf 3178809) (lf 8633913991695816810658))) (node (node (lf 25839664226311) (lf 3825639449) (lf 123709823844560) (lf 3539315)) (node (lf 6107144219) (lf 14564270279) (lf 1974385) (lf 138548935098396)) (node (lf 1482925) (lf 62128917192777) (lf 3227907) (lf 138552290541646)) (node (lf 25841409253391) (lf 1794139) (lf 3293509) (lf 25841409253391)))) (node (node (node (lf 1204363) (lf 11879702701) (lf 68725987057749) (lf 3539287)) (node (lf 82209907429036952849072136) (lf 33539064438813) (lf 57731273482279) (lf 10939924496)) (node (lf 85837127663781805736280076) (lf 120410416439435) (lf 1666395641519816754) (lf 1335410)) (node (lf 12416524455) (lf 50033618231379) (lf 3440927) (lf 15033221216))) (node (node (lf 13745036271623) (lf 3959857203) (lf 139103322218701) (lf 3342691)) (node (lf 10403094675) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 11677319192)) (node (lf 2214830105) (lf 14832771277) (lf 16443580633) (lf 12482797626)) (node (lf 90067113590792198824411146) (lf 6241853525) (lf 3408175) (lf 16107044966))) (node (node (lf 11476885643) (lf 12416622771) (lf 778319) (lf 3244397)) (node (lf 5838659603) (lf 98530627489893313900199942) (lf 110016824881924623227781164) (lf 95667980976156)) (node (lf 417827) (lf 114363102445710) (lf 16980541676) (lf 16107044931)) (node (lf 3288703019) (lf 1777753) (lf 3391803) (lf 3288703019))) (node (node (lf 43433863553039) (lf 1515689) (lf 63229100089443) (lf 3252619)) (node (lf 3959644171) (lf 15638143177) (lf 13577380161132188991568) (lf 12483584058)) (node (lf 1368103) (lf 132505178595533) (lf 3350935) (lf 1876054)) (node (lf 1360112928808026126) (lf 12765570287955625001034) (lf 3293511) (lf 1360112928808026126)))) (node (node (node (lf 1105927) (lf 11879702673) (lf 68725987057693) (lf 3473755)) (node (lf 114909770817679) (lf 68723570745373) (lf 1612345848116068390) (lf 9664380944)) (node (lf 990879889489084556) (lf 1053955576194228362) (lf 68727329415253) (lf 11677491246)) (node (lf 11879653513) (lf 63228026216531) (lf 3178789) (lf 138553498501216))) (node (node (lf 1812062219) (lf 3959840787) (lf 139103053652125) (lf 3539303)) (node (lf 14161436819) (lf 1745101) (lf 130307900137643) (lf 704536)) (node (lf 6509830169) (lf 44535523139599) (lf 70926889558109) (lf 123157785346106)) (node (lf 96218878664843) (lf 14295916693) (lf 3522863) (lf 15704408170))) (node (node (lf 24740957921293) (lf 1098979476296319124) (lf 106389051217826615441096736) (lf 3457393)) (node (lf 1237138) (lf 13423403142) (lf 139104127639757) (lf 119857237147676)) (node (lf 1466531) (lf 44535523155985) (lf 1056863) (lf 119860592590926)) (node (lf 7315267629) (lf 53332287348761) (lf 3522875) (lf 7315267629))) (node (node (lf 5301723143) (lf 32439015923739) (lf 128658163130530) (lf 3375485)) (node (lf 120407060603027) (lf 50033081294923) (lf 13577380161131920359472) (lf 1335382)) (node (lf 6912598055) (lf 132506252353743) (lf 3547567) (lf 933974)) (node (lf 96768768688294) (lf 121510733373595) (lf 3408207) (lf 96768768688294)))) (node (node (node (lf 4764917767) (lf 16174686381) (lf 123709890977997) (lf 3342685)) (node (lf 7674638247921714299016) (lf 1507504) (lf 62129454243881) (lf 9664512016)) (node (lf 1812127759) (lf 7315497035) (lf 16980549813) (lf 123156980039726)) (node (lf 1400875) (lf 102157552558725185994768402) (lf 3309861) (lf 15705350250))) (node (node (lf 5033385995) (lf 102816485367955) (lf 6510338139) (lf 3342697)) (node (lf 98966516703378) (lf 1630279) (lf 129207784521898) (lf 1875992)) (node (lf 53328528744465) (lf 12322848423588720623630) (lf 68726792364093) (lf 128655343566906)) (node (lf 129205167055019) (lf 16443482325) (lf 3424567) (lf 16912449650))) (node (node (lf 918828892453707914) (lf 170428060811286) (lf 123709890961617) (lf 3391859)) (node (lf 1269787) (lf 7047028807) (lf 139104127393965) (lf 10469818396)) (node (lf 1482915) (lf 62127843434513) (lf 8657969249) (lf 13825261646)) (node (lf 15906218155) (lf 12691792317210438565960) (lf 3178821) (lf 15906218155))) (node (node (lf 113811198713999) (lf 1414162721943142426) (lf 860261) (lf 3383707)) (node (lf 120409073868939) (lf 50033081278475) (lf 132506789224625) (lf 15033720928)) (node (lf 95668787273890) (lf 123709085556881) (lf 3457291) (lf 15369715802)) (node (lf 1450033) (lf 120960977551514) (lf 3539279) (lf 1450033))))) (node (node (node (node (lf 1138823) (lf 62125695688721) (lf 53332555817037) (lf 3424599)) (node (lf 927837190414786698) (lf 102816283967642) (lf 1941733) (lf 3539327)) (node (lf 1286173) (lf 129206509478091) (lf 64329148424243) (lf 16107044899)) (node (lf 7046832169) (lf 8855378520966094717072) (lf 3391773) (lf 138553095848026))) (node (node (lf 13355835527) (lf 16174686353) (lf 139103053766813) (lf 3539297)) (node (lf 5570224147) (lf 614467) (lf 1080992018976014504) (lf 10469212184)) (node (lf 1288081172622131214) (lf 14832738507) (lf 1908953) (lf 131953073193006)) (node (lf 58827831894059) (lf 5973385299) (lf 3309867) (lf 16912449637))) (node (node (lf 10403045515) (lf 7852171315) (lf 778331) (lf 3506539)) (node (lf 5838675991) (lf 47834057990151) (lf 68726792478765) (lf 16912449560)) (node (lf 123156108116112) (lf 936862535504150670) (lf 14020088509751603462204) (lf 14630469699)) (node (lf 8633859947400709554314) (lf 12617996333166656897046) (lf 3211577) (lf 8633859947400709554314))) (node (node (lf 43431850270727) (lf 3825541145) (lf 123709823844512) (lf 3178869)) (node (lf 50031738724379) (lf 15638012103) (lf 70926084186217) (lf 11677319203)) (node (lf 1876141) (lf 62127843385361) (lf 3260675) (lf 14630469718)) (node (lf 1360113478899417126) (lf 51133398278171) (lf 3342661) (lf 1360113478899417126)))) (node (node (node (lf 1335435) (lf 97318524526737) (lf 53332555767837) (lf 3277145)) (node (lf 82209907429036952849055752) (lf 68723570860077) (lf 56631493189671) (lf 95667175669776)) (node (lf 121506840682651) (lf 129206509461643) (lf 1666395641519685682) (lf 16912449571)) (node (lf 11342766217) (lf 63227757764691) (lf 3473695) (lf 128657893703776))) (node (node (lf 109962438189190) (lf 7717953587) (lf 123709890863261) (lf 3359079)) (node (lf 12013707411) (lf 1679561) (lf 1630362445917470762) (lf 12482723864)) (node (lf 2214830097) (lf 15906513101) (lf 16443449529) (lf 113262180548666)) (node (lf 90068884478223274941366282) (lf 14564368595) (lf 3440943) (lf 933990))) (node (node (lf 13624369291) (lf 16443154611) (lf 1843297) (lf 3342701)) (node (lf 188423) (lf 98531217785703672605851654) (lf 139104396091627) (lf 102265050841116)) (node (lf 811043) (lf 113813011087502) (lf 16980541660) (lf 933955)) (node (lf 4094009387) (lf 53332287348821) (lf 3440955) (lf 4094009387))) (node (node (lf 3154239499) (lf 1531963) (lf 106993846205060452603936802) (lf 3449251)) (node (lf 6107127819) (lf 15638012041) (lf 13577380161132188991536) (lf 13825064995)) (node (lf 3154452519) (lf 114912858316945) (lf 3449251) (lf 835670)) (node (lf 97318524510351) (lf 12765570287955625000986) (lf 3342663) (lf 97318524510351)))) (node (node (node (lf 1543626759) (lf 16174686383) (lf 68725718491165) (lf 3490139)) (node (lf 114910844559501) (lf 11658617006051033448476) (lf 1612345298024710182) (lf 119856431841296)) (node (lf 990878240020267148) (lf 1053962173263995018) (lf 68727329415221) (lf 113261375242286)) (node (lf 15637815465) (lf 50033618214931) (lf 3195173) (lf 835685))) (node (node (lf 2885804043) (lf 7718002739) (lf 8265136760400524181660) (lf 3178857)) (node (lf 15944596496403) (lf 1876173) (lf 129758144512202) (lf 14630469656)) (node (lf 6509830161) (lf 44535523106831) (lf 70926889558077) (lf 12483076154)) (node (lf 129204361732267) (lf 14832836821) (lf 3178801) (lf 138554169589866))) (node (node (lf 95118293082253) (lf 3825623079) (lf 106390194929471084095537184) (lf 3482023)) (node (lf 1237126) (lf 1646665) (lf 139104127639725) (lf 123155772080156)) (node (lf 1859747) (lf 53331750412361) (lf 25636634718) (lf 123159127523406)) (node (lf 90673421238059478307651596) (lf 48934106505241) (lf 3244349) (lf 90673421238059478307651596))) (node (node (lf 5301985295) (lf 1414163272303001642) (lf 15302680738) (lf 3391869)) (node (lf 120407060603019) (lf 58829174317131) (lf 132507057856721) (lf 14630469667)) (node (lf 6912532487) (lf 123709085573265) (lf 3383707) (lf 16912449622)) (node (lf 96768768688270) (lf 120410684874907) (lf 3440975) (lf 96768768688270)))) (node (node (node (lf 4765048839) (lf 132503030833297) (lf 139103322218715) (lf 3318163)) (node (lf 7674638256168252850316) (lf 1507488) (lf 13282160193960214593576) (lf 128652524994576)) (node (lf 1288047087359016974) (lf 6241787981) (lf 16443416757) (lf 11677769774)) (node (lf 32438747504683) (lf 102158438020455122562727954) (lf 3326245) (lf 16107044965))) (node (node (lf 5033517067) (lf 102266662445218) (lf 6510338127) (lf 3359083)) (node (lf 116558702747794) (lf 56630151028807) (lf 1941613) (lf 835608)) (node (lf 10805813393) (lf 12322848423588720590862) (lf 14020102025498824900700) (lf 131953878499386)) (node (lf 129204361715851) (lf 14832803989) (lf 3473719) (lf 129204361715851))) (node (node (lf 1171471) (lf 170428060712982) (lf 123709890961569) (lf 3424627)) (node (lf 1946378259) (lf 5973352521) (lf 8855504637150434525356) (lf 128653330300956)) (node (lf 1417385) (lf 62128917192781) (lf 3162371) (lf 128656685744206)) (node (lf 15906250925) (lf 15101272277) (lf 3195205) (lf 15906250925))) (node (node (lf 113811198697611) (lf 102816351084699) (lf 893029) (lf 3408255)) (node (lf 837755303000948874) (lf 58829174300683) (lf 132506990739664) (lf 835619)) (node (lf 92370185240710) (lf 132506252353737) (lf 3244303) (lf 14630568026)) (node (lf 26941189365777) (lf 990912328639266970) (lf 3277139) (lf 26941189365777))))) (node (node (node (node (lf 1204359) (lf 62125695672337) (lf 68725987057755) (lf 3473751)) (node (lf 927837190414786694) (lf 33539064504349) (lf 2007269) (lf 9663873040)) (node (lf 85837127537679366701088780) (lf 129207314784459) (lf 63228563054643) (lf 16107462768)) (node (lf 7046897705) (lf 8855446076609772716176) (lf 3359007) (lf 15033213024))) (node (node (lf 13356032135) (lf 8855234388183685070992) (lf 139103322218709) (lf 3162467)) (node (lf 3422773267) (lf 680003) (lf 1925227) (lf 286744)) (node (lf 1288081172219478030) (lf 15906480331) (lf 1908921) (lf 11677876270)) (node (lf 58827026554891) (lf 6241820755) (lf 3326251) (lf 16913309820))) (node (node (lf 11476787339) (lf 4094107701) (lf 6376054863) (lf 3539307)) (node (lf 188435) (lf 56630151012359) (lf 68727060930605) (lf 10469269532)) (node (lf 319523) (lf 936862535504150670) (lf 139104664527069) (lf 15033172035)) (node (lf 8633913990596238000266) (lf 12617996333166656798742) (lf 3277113) (lf 8633913990596238000266))) (node (node (lf 3154255887) (lf 1405154423310975000) (lf 123709823778976) (lf 3309941)) (node (lf 3959644179) (lf 14564335817) (lf 62129722695761) (lf 11678277678)) (node (lf 1876149) (lf 62128917192721) (lf 3293443) (lf 15033172054)) (node (lf 1360113478899417102) (lf 51133398212635) (lf 3162439) (lf 1360113478899417102)))) (node (node (node (lf 1335443) (lf 132503030849709) (lf 68725987057741) (lf 3391835)) (node (lf 88520417992845) (lf 68723570860061) (lf 1612345848116297798) (lf 102264245534736)) (node (lf 121506840682637) (lf 129207314768011) (lf 1666395090623021106) (lf 16912769148)) (node (lf 15637749927) (lf 63228026200147) (lf 3490079) (lf 131956428636256))) (node (node (lf 109962438246537) (lf 63225878454323) (lf 139103322218653) (lf 3424615)) (node (lf 12013756563) (lf 1745097) (lf 1630362445917274154) (lf 548888)) (node (lf 6509830173) (lf 15906611405) (lf 134155989614776) (lf 12482953274)) (node (lf 90068884532266470469812234) (lf 14832804051) (lf 3457327) (lf 16912449638))) (node (node (lf 13624500363) (lf 12416622741) (lf 53332555800657) (lf 3285391)) (node (lf 5838659591) (lf 113812943986823) (lf 132507057873101) (lf 113260167282716)) (node (lf 1368227) (lf 1712209) (lf 16980476124) (lf 16912449603)) (node (lf 7315234859) (lf 48934106603545) (lf 3473723) (lf 7315234859))) (node (node (lf 5301723147) (lf 33539064487963) (lf 106994141352965631956762658) (lf 3187075)) (node (lf 6107389979) (lf 8560262142083443769480) (lf 13577312604388730732592) (lf 13825761358)) (node (lf 6912548903) (lf 123709085573321) (lf 3482023) (lf 15704342614)) (node (lf 96218744414351) (lf 12765570287955624935450) (lf 3162443) (lf 96218744414351)))) (node (node (node (lf 2617368583) (lf 132503030849681) (lf 105181121517887267174711324) (lf 3539291)) (node (lf 97317584773257) (lf 12416589985) (lf 1908841) (lf 123154966773776)) (node (lf 990879889489035404) (lf 1679437) (lf 13724936101521842143284) (lf 11677646894)) (node (lf 15637881001) (lf 63227757748243) (lf 3227941) (lf 1876070))) (node (node (lf 5033287691) (lf 7717937171) (lf 9298154428528259072156) (lf 3211625)) (node (lf 29139004497941) (lf 1876181) (lf 129758144512170) (lf 15033171992)) (node (lf 18143888220177) (lf 12322848423588720623686) (lf 70926889492573) (lf 15369453626)) (node (lf 129205167038635) (lf 16443449557) (lf 3309875) (lf 16107061360))) (node (node (lf 918820095555379338) (lf 3422871575) (lf 106390194929471084095471648) (lf 3539313)) (node (lf 48932092846103) (lf 5436416071) (lf 139104396091597) (lf 10469810204)) (node (lf 434221) (lf 62128917192783) (lf 8658067569) (lf 13825253454)) (node (lf 11879686315) (lf 53332287332377) (lf 3350935) (lf 11879686315))) (node (node (lf 81605370723237347941498886) (lf 1414163272303001626) (lf 1876069) (lf 3416479)) (node (lf 120409073885339) (lf 58829979623499) (lf 132507057856689) (lf 14631067738)) (node (lf 88859811084653856798556166) (lf 132505178595473) (lf 3424519) (lf 123159932829786)) (node (lf 96768768655502) (lf 120960977617098) (lf 3457359) (lf 96768768655502)))) (node (node (node (lf 79187223900077411688054791) (lf 11879653521) (lf 123709890977949) (lf 3375457)) (node (lf 7674638256168252833928) (lf 1441952) (lf 16175145161) (lf 131951059927056)) (node (lf 10551960966120767406094) (lf 7315529805) (lf 1135041811574325428) (lf 15369355310)) (node (lf 58827026571307) (lf 120410819158163) (lf 3309863) (lf 16108003440))) (node (node (lf 80396297311661228071944203) (lf 98968060313746) (lf 794719) (lf 3391851)) (node (lf 1677910035) (lf 43435608825863) (lf 68727060930667) (lf 15704342552)) (node (lf 123705863938193) (lf 12322848423038629232654) (lf 14020102025498824900668) (lf 12483182650)) (node (lf 129205167022219) (lf 9003002018649834406036) (lf 3506487) (lf 129205167022219))) (node (node (lf 1140973579) (lf 170427658059798) (lf 123709890896033) (lf 3473779)) (node (lf 1946378251) (lf 7047159881) (lf 9298226494919463764140) (lf 131951865233436)) (node (lf 1482921) (lf 53331750395921) (lf 3187075) (lf 131955220676686)) (node (lf 1062946280693907596) (lf 15101272265) (lf 3227973) (lf 1062946280693907596))) (node (node (lf 113811198697607) (lf 12550815914) (lf 958565) (lf 3441023)) (node (lf 981870491076804746) (lf 58829979607051) (lf 132506990739632) (lf 1335398)) (node (lf 3825541159) (lf 123709085524113) (lf 3457297) (lf 128657491050586)) (node (lf 62125695688749) (lf 120410617757850) (lf 3342675) (lf 62125695688749))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ef634b82050e35 0xcda264c47d0991 0xae23dfc357087a 0xb841a447c185ce) (w 0x19c0f347c3869a 0x18b633d862c8f8b 0x16b22c3c67b0b0d 0x3bc09047c78cda)) (q (w 0x1f2e02380808f93 0xa021b6c36d0691 0x3bc39947cd81b6 0x1f4621f84588f9f) (w 0x1f4e3be80ef0e71 0x15522c3c5870c3d 0x19e23eac5750cf2 0x155433cc61f0cf6))) (q (q (w 0x1a6a3ecc4590faf 0x18c23edc7ab06ce 0x1f7e24a87dd8ade 0xfda3f0c0670d35) (w 0xc8c3e047e38612 0x1f9e33d86508fcb 0x7e22c8c5730b21 0x5cc0f247e98376)) (q (w 0x1fb60cd82828fd7 0x15c43f7c6830aa9 0x19542c647f18b1e 0xaec1a647f38b5e) (w 0x1fde07781228feb 0x12e23fcc1a503cd 0x48a3fdc1f50092 0x30409247fd8fe6)))) (q (q (q (w 0x76c2a547ff8266 0x200e26684fc9003 0x119423383ad0fc9 0x11a2402c3fb07f2) (w 0x1bcc008480786e6 0x15d62ba86729013 0x17da310c6230c41 0xdf4234480b8caa)) (q (w 0x17e631185f8901b 0x15b42dd480f8b62 0x161e2c384568adb 0x1624408c6770b95) (w 0x1bde37b80109027 0x4240ac70f0021 0x1bac00846fb8df6 0xaac2b585e48dd7))) (q (q (w 0xdbc15c48178b3a 0x11a421584271033 0x106c40c481b88ca 0x19fe33f85549033) (w 0x207621584270571 0x207e211830307f5 0x402410c56f0b5d 0xae2080c1030016)) (q (w 0x11243ba410386d2 0x112c22487509047 0x209e2b885be904b 0x1522414c58f04ba) (w 0x1812415c485090e 0x20b62c586058cda 0x19ec300482f878e 0x20c62b6858a8c03))))) (q (q (q (q (w 0x8d42c7882704bd 0x16bc32a8680904f 0x20ce0f485af8aaa 0x17d22d9c5730b65) (w 0x82c14f45f58c0a 0x20de21182b8906b 0xf1c41cc6010c3d 0x20f633b86749077)) (q (w 0x165241fc5710b1d 0x17160ac85c50ce2 0x163c0f485710b61 0x1dac37981688ae3) (w 0x21062ed82aa8de7 0x210e24284870a95 0x1c3e3d3870f02d1 0x15ae0ac856b0b39))) (q (q (w 0x16e22cec2150535 0x19dc30747a79022 0x1ee2423c603108b 0x1632424c729042a) (w 0x213619e884b9016 0x16ea427c7dd0c0d 0x86c14f45bb8f8e 0x1b142ab86c08f8f)) (q (w 0x2136426812490a3 0x213438a48538ebe 0x21562248716909b 0xae242bc4490ed5) (w 0x21662338343064a 0x1c5c42dc82f0249 0x21661b4885890bb 0x1d9242fc44b0e29)))) (q (q (q (w 0x1df2430c449088a 0x1b9c00848638726 0x1bbe37780108dcf 0x2196224843f0ecd) (w 0x1dda433c46b0f19 0x492434c6d501c6 0x1b6a435c1e90fe6 0x1a0a436c73901c2)) (q (w 0x163e2c786838c46 0x140a437c7f10249 0x194a438c2e705d6 0x19ec31e48738ade) (w 0xa3c0d2827890eb 0xbc41c483fe90ef 0x21ee336865c90f3 0xd2c1a683230629))) (q (q (w 0x18f63f3863c90fb 0x13fa33dc67b0cb1 0xcb426f47e7897a 0x5840cb850309fe) (w 0xffc192831290ff 0x62c0bd488187f2 0x22160b9877c9107 0x221e25588750ce5)) (q (w 0x66c444c22904fd 0x15d62ba86589117 0x8d4147850b0a82 0x121426f45418aa6) (w 0x223612582808cb3 0x1572447c5bb03d5 0xc2c988918cde 0x67c0d3889382b2)))))) (q (q (q (q (q (w 0x225e33b865a912b 0x12aa44cc1a503d5 0x1574001489b85e2 0xb84169455d8abe) (w 0x97c11a87728abf 0xd342af8348913b 0x227e0eb81c68abf 0x172c450c6770b55)) (q (w 0x7e444f81f69147 0x53c0a881f8913f 0x53c0bd489f913e 0x2296110829a82f7) (w 0x9ea453c3710571 0x15cc2e948a9846a 0x174e0b984948ae7 0x22ae0aa848108e9))) (q (q (w 0x12ea2b7c56f0b79 0xd32456c04b009a 0x12425d48af8612 0x133425b48b1808e) (w 0x8d414087309167 0x14442a448b58452 0x22e601381f6916f 0x152245dc5110a99)) (q (w 0x108441b48bd899a 0x22fe126854c906f 0x9fa32dc8a10cb5 0x12f445b48a18336) (w 0x3e41fc48b78a12 0x190e32a86429183 0x7e20c4c18903e9 0x18c2461c89f0096)))) (q (q (q (w 0x8d413b456f8ade 0x18fe33b863e8c63 0xec41d048c58b72 0x23261b8834a918f) (w 0x1dca465c4f909b9 0x1902466c76d08d6 0x1976258865d0cda 0x17ba467c57304e9)) (q (w 0x106440c45ef8cde 0x234623284691033 0xffa469c37308c5 0x117c1fd48d58612) (w 0x14642a648d78692 0x236e0fd84f091b3 0x13c246ec4bf0a85 0x19b431748df897e))) (q (q (w 0x238620d82b88c5f 0xae2471c41b07ed 0xc941fc48e5876a 0x16ee2dd81e491cf) (w 0xae2474c3df0571 0x106447048eb85c6 0x23b6114828491c3 0x12aa477c7a704b5)) (q (w 0x15bc12e48b7916e 0x150a478c4930adf 0x12ba443c553110e 0xdbc08148f38c86) (w 0x23d641081e68207 0x4247bc3730685 0x7ec15046a98d52 0x22a411a88ee91f3))))) (q (q (q (q (w 0xc44885da91df 0x8cc44945db8556 0xdf415c48918456 0x11a4195846491f7) (w 0x22a645188a891fb 0x119240bc81702b1 0x152247fc46705ce 0x6541134901876e)) (q (w 0x1d9407286d09207 0x1c5c2208718920b 0x11ce2408472920f 0xd0a484c36708b1) (w 0x10742a6490b8612 0x239e47383fe921b 0x243e22480c30241 0x119a488c6770b11))) (q (q (w 0x1152489c14306f6 0x211433e49158fae 0xbcc17d85da922f 0x243c409827885f7) (w 0x134189491981c2 0x49248dc3f907ee 0x137a48ec25b1062 0x88427f44df865e)) (q (w 0x248625f84aa923f 0x1f24488c9110c1d 0x176a491c0ef07de 0x15521c5c3950716) (w 0x1a0632a83958d02 0x23ea474c3dd11d1 0x38c1f748fb86f2 0x77426f492585f2)))) (q (q (q (w 0x9fa26fc50309fa 0x3840904927849a 0x1a1c09686a49253 0x274010802c9257) (w 0x101c1f74021813e 0x2760c481f8805b 0x62602680450691 0x163e2aa858f0245)) (q (w 0x24b624c836309d5 0x96a497c1330d55 0x24c609088319062 0x492499c0c50d55) (w 0x482416c3c5105a 0x24d6068882f905e 0x155249bc7f10241 0x24ee33b89398cfa))) (q (q (w 0x1a0e2aa86830c11 0x1fc43e4493d878e 0x25062098914927f 0x24524a1c4071229) (w 0x19dc33e4945925e 0x179415546758cea 0x251e1e986aa8bcb 0x24f2304c6230c11)) (q (w 0x19d42a1493d81a2 0x15cc34246758aaa 0x17024a4c55504f6 0x96c34285c18bb2) (w 0x941a1494b8aaa 0x251c38b40258692 0x253e13082a0929b 0x92329c6810ca5))))))) (q (q (q (q (q (q (w 0x88414f468186e6 0x254e2e0825e92a3 0x25561a1802505a5 0x118a4abc0d10241) (w 0x12ea4acc32f065a 0x177c155495b85e2 0x172e49d85ca8bbf 0x24cc1e2493b84f2)) (q (w 0x2576077827a9267 0x25524afc92f08ad 0x258615c8103060a 0xfba471c30711c5) (w 0x178c155496381de 0x259622285548bc7 0x123c24a81810939 0x1f5e3eb845692cf))) (q (q (w 0x17dc32a858d0245 0x25a6034833d0bef 0xffa30ac6230c29 0x34412d462381f6) (w 0x12d4027831092d7 0x172c13b496d896e 0x25be21385488b97 0x115a4b8c2610539)) (q (w 0x19e620389650cf2 0x245e2aa891707d9 0xcda0cbc1970535 0xb0c3df49658586) (w 0x183c07183ec8f7f 0x183e2aa867d0cee 0x1a3233ec06910dd 0x25d603489738286)))) (q (q (q (w 0x11ca4bbc0690245 0x121c28f447382aa 0x8fe0a9823e8a3f 0x70a0e0c1510381) (w 0x5440e341c382a2 0x7160a881c4838f 0x8f20bec14f02f9 0x121426e423d82a6)) (q (w 0x129624184a489bb 0x220a270c48509c1 0x55423a4883829e 0x6b60a481ac88eb) (w 0x6ba180c2a50601 0x11ec24e41af8292 0x145e23f8516893b 0x132a11cc14b0471))) (q (q (w 0xa9c1ce44cb88fa 0xe6e153839a873b 0x5da0d5c1490355 0xa8c1664177828e) (w 0xb2e15182ca859b 0x11b2237c14d08dd 0x534238446d829a 0x1ffe21f87fe88e3)) (q (w 0x1f22465c4851195 0x10ec01647c9888a 0x24262ad8908805b 0xbea44ac1491129) (w 0x10ec4a142fb854a 0xe2e153838a9287 0x21624b4c44b12d1 0x10fc33c4859855a))))) (q (q (q (q (w 0x19e642f884c887f 0x1f22426c85510b9 0x159c001485d8262 0x15a62b480028acf) (w 0xa2b0c5610005 0x159400145638ac6 0x15962bb801e8007 0xfa00fc579003d)) (q (w 0x164c0ac403f8af6 0x15e62ca81588aef 0x5622bdc59702b1 0x166c0ac45938b32) (w 0x7562d481d482b3 0xaaa2cac5dd0555 0x1a142aa42ab8bc2 0x161633b85848aab))) (q (q (w 0x15fa2b2c66d0ac9 0x195401f457f8caa 0x16062ec8580807f 0x75200fc5d9003d) (w 0x19bc31341d58bb2 0x166633785e68b2f 0x15822cdc66f0b41 0x19c42bc45618ce2)) (q (w 0x165633885948af3 0x15ea2b1c66b0ac5 0x19ac2ef457b8cd6 0xe32780028b43) (w 0xaaa2c9c64f0b25 0x18742f542ab8c9e 0x159e30e85668b53 0x169a2ecc61d0bc5)))) (q (q (q (w 0x175c2e445a78bae 0x15a62eb85688b93 0x420a7c14f0021 0x554008415b82b6) (w 0x5460a8801082ab 0x420a9c1530021 0x1c2c00845d78dfe 0x177e38380108bbb)) (q (w 0x422f0c6c90021 0x1a2c00845e38e06 0x2600481688023 0x5a2006c00d02d1) (w 0xaa4237400f801e 0x11b6154846c82d3 0x5a2154c2a908e1 0x11e4236416988f2))) (q (q (w 0xaa623c82a888db 0x255a237c32d1195 0x111449144718892 0x17ae09589188bcf) (w 0x24f230ec5591285 0xad442c46278892 0x10fe2ac843e8c9f 0xd0a32ac84f091d)) (q (w 0xbe44b2466b8576 0x17ca337c7150cdb 0xdcc33745f3908a 0x240a9466f869e) (w 0x12c0e24671801a 0x1a1605882808cef 0x16da329c65309e1 0x30c1e245b78ace)))))) (q (q (q (q (q (w 0x2552364c6830d17 0x170412d46ff8606 0x1c1e07184708e07 0xd2c1a180490629) (w 0x140c0ee86588e17 0x190c1ca484f89fa 0x216639187251242 0x119a42fc4091249)) (q (w 0x10b41bd88cb827e 0x248e02381c49233 0x1b9a49ec5690bfd 0x250e006800f0012) (w 0x1a41ad85f70675 0x255e02e81228bef 0x1b2c4b2c0e3121d 0x25e609481410d56))) (q (q (w 0x1c8c39284bf0ce9 0x17de09885f68ceb 0xa6a4bdc0c31099 0x12fc329497d84c2) (w 0x25fe19183f68ca7 0xcf24c0c1fb053d 0xbea4c1c065058e 0x110c1f683ef0732)) (q (w 0x261e2f983ea930b 0xbe422183930cde 0x183a337c3730e2a 0x1004307c7170726) (w 0x106438c84290d96 0x241c393871f0572 0x241e38f82b90832 0x1c7c134826b1285)))) (q (q (q (w 0x243c48883ec9313 0x262e09486ab01c6 0x262414b84d10a01 0x44c04a829e931b) (w 0x236e25e88da812b 0x24c24c7c3b10a99 0x76c2704931846a 0x264e25a84bb1323)) (q (w 0x18e24cac023029d 0x241c23249978bb2 0x266e44b85089333 0x181a2c7c0690b1d) (w 0x11ac1e184ab0c86 0x26761c982f90586 0xfd40c480250dcd 0xae41ee89988313))) (q (q (w 0x10244c546e78e3e 0x21ba4ccc1410d96 0x3141e4499f8186 0x268633f86ab0c0a) (w 0x1c5c2aa859112f1 0xfe24d1c6e70e32 0xbc41fb49a581b6 0x17e41e483370712)) (q (w 0x269e33f87ef0c0a 0x1c5416186ab018a 0x1c841ee8463069e 0xc244c949a98e2e) (w 0xfec06d84709327 0x1c8c235885905e2 0x14c42aa85911326 0x236439449ab8252))))) (q (q (q (q (w 0x1c5c4d488d31356 0x1b9c4d184750e42 0xae41ee89070e4e 0x134427f46e78e3e) (w 0x268e11a894a920f 0xfb2373c8550dcd 0xa024d4c0e30812 0x18424d5c0db0452)) (q (w 0x1c7c4a1461190f6 0x26b6200854e9287 0x12aa4d7c0730bb5 0x133439182f908d6) (w 0x10cc15c49b1897a 0x15ac32644318862 0x19361da89008867 0x1a34480c225053d))) (q (q (w 0x13fa4d9c1290276 0x140a4dac50105d2 0x26cc35549b7844a 0xf1c00a833e9373) (w 0x4f414f42c5858a 0x26f6094829c9377 0x186420b49bf84c2 0xc1c25a46198b42)) (q (w 0x89415049c1899e 0xcdc01b83009387 0xc6425549c5867a 0x1bc2ed49c78642) (w 0x161e2c381209393 0x272e17382eb1005 0x27361fd80b10741 0xacc20d830711c6)))) (q (q (q (w 0x238e47d8466860f 0x1a124e7c2c30785 0x75c33b46858166 0xde437349d18502) (w 0x14321bec46306fa 0xc4c1fd49d38712 0xe8400580b113ab 0x22ac4b649d79236)) (q (w 0x212c19d49d9899a 0x12ec197899093b7 0x168c0d64991896a 0x17bc42045a38af6) (w 0xbc445b49c5938a 0x22de1fc83fb0712 0x3261cb80c90791 0xe341aa83511391))) (q (q (w 0x3241e18337067e 0x11c2162c2c3058a 0x11444d2c389134a 0x34431389a70792) (w 0x19fc30287190586 0x1c6c38b87ef107e 0x1bc4d749a78e42 0x324162833f079a)) (q (w 0x3261a883550586 0xb161da832b0f81 0xf1c199845110dd 0x1c5c06882c30192) (w 0x1c9c37287130e3a 0xe54405867f0c0a 0x1884200895f0e42 0x133c27e40c98fde)))))))) (q (q (q (q (q (q (q (w 0x269c064871a88a3 0x1f064e683f68193 0x6ac28a822f0a15 0x1b9438e85a70ad6) (w 0x257e28d854c8a2b 0x9fc14180af047d 0xabc17887c0934f 0xc1c16186e7066e)) (q (w 0x1c843f785f90e2e 0x1c644d7c463069e 0x144c28449c98192 0x72c28a83890bca) (w 0x12b41fb84990936 0xbf417a84f109d6 0x194443d863f05e2 0x1f5433f893910b2))) (q (q (w 0x1c4c38e872108d6 0x12fc231834f0e4e 0x1c9439489c90e46 0xdf6064871906fa) (w 0x21ba289c35b12e5 0x1456406812912ea 0xcdc1a7851308d1 0x1454392899105e2)) (q (w 0x22ac38b80d10586 0x1b9c39087ef0bf2 0x32438c837d0836 0x15dc2cd81aa8a27) (w 0xa4c17a881692e7 0x19d442c838d0522 0x60406885150792 0x1c74161848f092a)))) (q (q (q (w 0x100439486e50e26 0x182416a841f0d96 0x11ac33f862f0fde 0x1b9c39087270e46) (w 0x32438c837d0836 0x26ba0c0c5130e2e 0x32438c8181083a 0xacc19187c08523)) (q (w 0x1c640c0841d08c6 0xabc4eb42f58192 0x107414882f50dce 0x1c6406483310302) (w 0x36c1c488e68303 0x4a40618121078a 0xf2c3e087e508ce 0x20fc355841b07ba))) (q (q (w 0x1c7c47487ef0c12 0x3240c087170e32 0x60628d89428193 0xa4615782b30dcd) (w 0xe4c39082c31341 0x32638b87270192 0x26b217ac3930e2d 0x1c5a1bec4ab097a)) (q (w 0xe4c4e745138586 0x114647d84508a2b 0x1c5c35583930d91 0x239e06081208d93) (w 0x19aa4bac32b0571 0xacc3e0466b85e2 0x25524d0c9931322 0x1f8a4d7c34305c6))))) (q (q (q (q (w 0xc0c3e049c9875a 0x273e0ed81c0939b 0x142428782450a2d 0x277628c82b8848b) (w 0x1f8a4efc4d50a95 0x25121d8c3bb0762 0x236415c4945928e 0x278615989cc91b3)) (q (w 0x2024d0c3091341 0x36c4ab49e3936e 0x127c02389e293cb 0x255425d8349004a) (w 0x1c6c4a2871693c7 0x12ec0238348928b 0xed44e4430d861a 0x62605881889393))) (q (q (w 0x279e18487e307f6 0x36c1e189570fe9 0xc243f183fb0712 0x255e2ca85e88feb) (w 0x4924f4c2af0869 0xbc41a449eb81a2 0x27be09e829c93db 0xd0a472c32511c9)) (q (w 0xc141b649f185ca 0xdb619384fc860b 0x213a453c36b114d 0x27ce15c8371093e) (w 0x13344e5864d0571 0x27d606887c88c9b 0x1fd24fbc5d90ccd 0x189430f85910c02)))) (q (q (q (w 0x279c1a7871b08b2 0x32438a89450802 0x18244d289328feb 0x1c6438b87ef107e) (w 0x100438d8729080e 0x1c6c38b8947128a 0x1743ff86aa9267 0x26b626689ac934b)) (q (w 0xfc405080ed0ad1 0x17944d2834705e2 0xd3c1b1801b0576 0x185422c83c50786) (w 0x1fbc30f883f0c12 0x1c744d687250faa 0x32438a86e50e26 0x251420184051266))) (q (q (w 0x1c9c38b83930e36 0xbfc2b440a18e32 0xb0405185e506fa 0xf141e1850f0036) (w 0x24e4304863f112e 0x1c8c390846b0fde 0x1b94389871d0142 0x251420184051266)) (q (w 0x1c9c38b83930e36 0x1c6c38b89470e32 0x139c27e87248037 0x12f415d848f092e) (w 0x2794255834f0696 0x20fc31f862f08b2 0x1fbc49c867f0c3e 0xbc4391846b0faa)))))) (q (q (q (q (q (w 0x1c6c1fb83f90fc6 0x32438a89450802 0x28639387210036 0x116445b834f0311) (w 0x24e430f863f112e 0x28e391846b0faa 0x28c00d87f50e2d 0x2514200871b0142)) (q (w 0x32438a801b1266 0x1c6a00dc7270e42 0xfda00dc01b129a 0x286181881f0312) (w 0x6a051c2cf0695 0xf1200dc71b125e 0xe4c1e141898726 0xdf64cf8716868f))) (q (q (w 0x40c234891911d1 0x1c7c06487150522 0x20b21e1c01b027e 0x213222cc0c30726) (w 0x1c5c1a180c30576 0xf2c38f88e90606 0x20b60a084668feb 0x1c5400d82910206)) (q (w 0x1aaa45bc71f0192 0xb8c1a5805d06fa 0x22dc21686e708d2 0x1c5400d82910206) (w 0x1aac098871f0192 0xf221bec3c30d1a 0xdf21e1c3eb108e 0xd1a1bec01b0282)))) (q (q (q (w 0x193c15d87170d06 0x11a423383cb086e 0x1c5400d82910206 0xdf438c871f0192) (w 0x1a0e1c9898a886f 0x1a0c21b48b78e2e 0x1b2c39487190812 0x23a221bc37d0e2e)) (q (w 0x1c7c00d892f8836 0x1743fa4933886e 0x23a418186ab0692 0x1c5400d82910206) (w 0x119c094871f0192 0x6c14881031266 0x10dc38f80c90e2a 0x4a43fa86aa9267))) (q (q (w 0xd2402e841b08ce 0x279414147f58606 0x1c44178819b0692 0x11ac1478859095a) (w 0x26843918675097e 0x155449c85910c7e 0xdf436587211156 0x118c39284010252)) (q (w 0x1c7c148810308d2 0x24cc00d80c90e2a 0x278a1bec729086e 0x19d64f988ab0612) (w 0x118c20d837d0e3e 0xa4408184371266 0x1c7c06487150036 0x30c092437d8e4e))))) (q (q (q (q (w 0x106c3e044378252 0xf2c364485991d2 0x24ce171870a8d93 0x1b2639386c90e31) (w 0x1c9c200860f0e31 0x1b24231842f0d96 0x1c5438f82910206 0x183e1be801b0192)) (q (w 0x1936156864d1265 0x1aac38b8129133d 0x1b9c171834b00ba 0x107423384630142) (w 0xa44081837d0c1e 0x6c06487150e3e 0x1334295854a8037 0x14ac2a640a19006))) (q (q (w 0x8844af89428193 0x32427e850309b2 0xae4197854a8193 0xed438f82eb0a56) (w 0x1c5c4ce87208523 0x32414884fd097a 0x1c941e580a10e46 0xdf62ac87290ab6)) (q (w 0x153c2a684d713b9 0x14ba307c71f093e 0x8844c489430a36 0x1b2627e850309b2) (w 0x6062a5821b0301 0x262414d46e78a02 0x1b9c26c84f71267 0x1c9a364c6c90942)))) (q (q (q (w 0x156c39286c906fa 0xae21bec5590e52 0x183c195854b0776 0x183e38f82e909ea) (w 0x60627f891f0301 0x60427c84d91265 0x1c9438a837d0c1e 0x1c6c2ac87290ab6)) (q (w 0x25e414e437d8e32 0x1c5c28a860b0b22 0x262439387210796 0x6c2ab87250436) (w 0x100445b86ca89f3 0x13e423484630282 0x267439144f98e4e 0xf2c47484cf0e2e))) (q (q (w 0x12f42ab87250e3e 0x211417a83ec899f 0x1a3407189770b12 0x5040a184010d96) (w 0x133c23484630252 0x1c8439384f90a02 0x6c2ab87250e2a 0x6c394837d0e32)) (q (w 0xaf4422898485eb 0x25dc4b48589058e 0x504365840901c6 0xaf6372871d0252) (w 0x25b4391866f0e2d 0x22ac15e84650802 0x1c5438c84f50e42 0x23ec1ee83a3069e))))))) (q (q (q (q (q (q (w 0x1c9c1c0868d0e3e 0x1c941be82f506f2 0x133e00d87290aae 0x1c8c4c484d112d9) (w 0x10041dd866f0a5e 0x1c8438b82bd08ca 0x1a3439384cf08ea 0xde41c083a307ba)) (q (w 0x1c9417a834f11f6 0x1c6438f87290aae 0xaf600d837d0e2a 0x1b2c34680e30bed) (w 0xbd60a081430d56 0x119c267c3df1039 0x134c2a444f588d2 0x13e6474852b08ba))) (q (q (w 0x14ae4b485130e41 0x1b2c34680e306b6 0x13d409481410286 0xdf438a87190e3e) (w 0x1522337c01b057a 0x23a4162832d0a42 0x11d425a46e78e3e 0xbc417c89590e46)) (q (w 0x11940a182f5070a 0x1b9c38a871f103a 0x38c29542f58e4a 0x14ae09481410d96) (w 0x19b245bc0c11239 0x14ba48fc2f9130e 0x1354499c5471312 0xe4c48f872312da)))) (q (q (q (w 0x11d439387210e2e 0x1a3429584650802 0xbd415682e906fe 0x1c94337834f0dce) (w 0xdf438a87190e3e 0x195217ac2bd0036 0x1c8c161851508d6 0x13f424b84f90e42)) (q (w 0x23a426b87170e4e 0xf0a23ac71f0796 0x1c5c1c986ab0186 0xbe439085130e4e) (w 0x207424f88030e46 0x13d423a84630802 0xdf438a87190e3e 0x11d617a82bd0036))) (q (q (w 0x191227cc3b70a99 0x26c4391866d0bf2 0x1c842a488bd0e2e 0x109c1a787150a32) (w 0x11d4393871f11f6 0xdf438c82bd05ea 0xcbc27e42bd8036 0x1c7c32682910572)) (q (w 0x156439480c9076a 0x236217ac55b0e4a 0xbd41b58371058a 0x1c942ac87290e3e) (w 0x13644c442f58ab6 0x146430781810a5e 0x1b241b583710572 0x1564392872905ea))))) (q (q (q (q (w 0xaf400d871f0ab6 0x1c5c1c9899885eb 0xc944d7437d8e4e 0x1c7c474837d08ce) (w 0x155c39283730e32 0xbd438d82bd0036 0x50434186ca86fb 0x100438c84758e2e)) (q (w 0xdcc1be846911a6 0x1ca415e85570e4a 0x1c9c17a871b0036 0x162c302868a86fb) (w 0x1c9c233839312f2 0x20741b487170d56 0x1c6438f83df11d2 0xdf417a871b057a))) (q (q (w 0x11d439345138796 0xaf4289881b0e32 0x1c6c38f837d0802 0x1c6c289846305ea) (w 0x117c2a6447585ea 0x206c23a81030a32 0xaf41be871f0a26 0x20ea15ec2f50e36)) (q (w 0x1c8422982c3018a 0xf2c4db868d06b2 0x1c9435589b30e2e 0x32420082910ab6) (w 0x1564394855b0e4a 0xae41d6891a85eb 0x183c0c084d7099a 0x1ca417a82e7058a)))) (q (q (q (w 0x1c7c2ad85590e4a 0xbd638a82bd0036 0x30c42682c30e41 0x238c346812900d2) (w 0x106c48987170d56 0x155c39288e907ba 0x25ea1bec3cb0e3e 0xe8223ac71700d2)) (q (w 0xc9c2a745138166 0x1c7c47483dd0f82 0x1c541be8729083a 0xbd438d801b057a) (w 0x1c6c3fa88e885eb 0x27da1bec71f0ab2 0x114c1c6851706be 0x21ec31083c50a16))) (q (q (w 0x12ac32086450c0a 0x1c4423580c5046a 0xa0c39387210482 0xbc41f981c51286) (w 0x26e425e868d0092 0x1aac38b81dd0442 0x13f44db834b0686 0xa4416a82e310e2)) (q (w 0x3243918401106e 0x1c7c2ad87250142 0x1ca41e587130e3a 0xf7420e89cc8143) (w 0x1ca4050871b11d2 0xaf400d871f06fa 0xda447440a185ea 0xdac27c82b88193)))))) (q (q (q (q (q (w 0x156c2ac87250e52 0xb9c16280c90e36 0xbd400d871f0142 0x1c9436487288143) (w 0x2472148c55b0ab2 0x259c2b5850704ca 0x15141e486370526 0x181431785950bca)) (q (w 0x14441208353107a 0x19e42c4858b079e 0x10dc23a852f1286 0x134425e82210186) (w 0x140c38b82c3131a 0x1c9c39084df09fa 0x1b94389871d0e3e 0x127c16a81290802))) (q (q (w 0x1a435585570e4a 0x1ca40a1868d0e2a 0x1b2c00d82910e36 0x106420f841b0572) (w 0x1c6c2318469083a 0xaf400d871f0522 0xb0c33c42f58142 0x1c5c39087150186)) (q (w 0x4a4355835f80d2 0xe0420c868d08ca 0x155c38d872511f6 0x6c38f87290ab2) (w 0xd3c38a80a1057a 0x13344eb437d85ea 0x153428c854f09ae 0x60426c8932886f)))) (q (q (q (w 0x156c392860f086e 0xbd4050801b0e36 0x1a320c0c2bd06fa 0x1c540a186ab06be) (w 0x119409482f5069e 0x28415e837d083a 0x159c33341818302 0xdc441b88d885eb)) (q (w 0xa44392872906d6 0xa4638f855b0ab2 0x1ca42ab86750e49 0x118c20e84190836) (w 0xd7e148871b0e3e 0x1c942ab88d90e51 0x40c1b783730832 0xa4438d835f06d2))) (q (q (w 0xaf405081810e3e 0x7742a5401b8036 0x6060fd829a8143 0xfb2148c32900b1) (w 0x6e414142bd81ca 0xdae147854286bf 0x15a21bec3770691 0x159a21bc0e701d6)) (q (w 0xae223ac0e901da 0x118c27cc42d0852 0x150e07b82828a57 0xa0a307c21503e5) (w 0x5f40fc46458376 0x2c41fb409d813a 0x30c42d464d87f6 0xf7422888e88cab))))) (q (q (q (q (w 0x85e10b81f688a3 0x19be1da83ad07f1 0x12ec25b83270621 0x19e61ba84668ceb) (w 0x23aa341c219053d 0x1a2e1a4834b064a 0x82346c07b03ed 0x8604f819905da)) (q (w 0x5f204fc1dd0a9d 0x2bc13f418f831e 0x111409141998506 0x20dc1fc42ed81c6) (w 0x1b26462825c8d57 0x2ea365c24d047d 0x16cc0f340bb849e 0x1b964908792849f))) (q (q (w 0xffc1fd83af12e9 0x224a170c2e10dcf 0x53c0fc4711839a 0x6943c6471382a2) (w 0x228c13a47158e66 0x22a40f3471983ce 0x89c0c8829c8e3b 0x12ec4e784b48e3f)) (q (w 0x1c8e1b386928e43 0xd22394c2bb0929 0x12ea170c34d05c2 0x11ac28447f58612) (w 0x2136102868e9077 0x23b242dc2350a19 0x228e0f2825f0336 0x22a615189570595)))) (q (q (q (w 0x14321c3c32b070d 0x16cc0f2450d912e 0x23ae11a8258917b 0x143a476c21b0535) (w 0x18fc44b84b110f2 0x247e1b387b690f3 0x188c1d083af07f5 0x24ce1d783a08c47)) (q (w 0x23224a2c1730f15 0xb941a548c9859e 0x1aaa4a3c371109e 0x10861578421131e) (w 0xa26115828904e9 0x13d24a6c8e508cd 0x32423349578192 0x25e6432846512eb))) (q (q (w 0x14602880531125 0x12ea029c46b0a15 0x1a42449c4b7064e 0xcf24bdc07500ce) (w 0x16bc0f549858586 0x261e03a886e8b5f 0xf12419c1731065 0x384367498b81a2)) (q (w 0x38436f498d8e5a 0x134425b498f8e7a 0x2676068891c9333 0x15524cfc3570675) (w 0x159c2d248cf919e 0x84c35049a58356 0x3400485dc935b 0x82c00449b18f46))))))))) (q (q (q (q (q (q (q (q (w 0x2437549b38422 0xcea4dcc737001a 0x53c0f945f38be6 0x2736006800902a2) (w 0x7d40f980451329 0x26e600789b8932b 0x27324e7c1991329 0x273c14149cd801e)) (q (w 0x140c1968658939f 0x2cc1ff432d89fe 0x7e40da889e93bb 0x6d426a84b693c7) (w 0x279e0d8828293cb 0x1d7a4fbc24b04fd 0x140a4fcc35906ce 0x62c0be49fb91f6))) (q (q (w 0x27f631581688317 0x224ffc2f9066d 0x1372500c26904d6 0x152c0dd8a03865e) (w 0x281612889f70a9a 0xa72503c1bb0ce9 0x6ec25d49f793ee 0x282e13582a09413)) (q (w 0x280e2a58a030a99 0x2482502ca050539 0xdfc15c4a0d8c7e 0x20dc21a437b86f6) (w 0xeec218832b103a 0x10c60da89988657 0x115a1c1c2b30705 0x11c0e3443586ae)))) (q (q (q (w 0xcac2a74a0f83ee 0x1740fa432b8a96 0x284e02680fc9423 0x118a50ac26b0535) (w 0xbe41f74a1791f6 0x286e0d284ac9433 0xd2250ec80f03d1 0x1f7c1ca4a1f8612)) (q (w 0xe4c1e147df88d6 0xabc15983848787 0x288e17c87b49443 0x289635883d30ea1) (w 0x289e3c683d30d7d 0x28a636183d30f21 0x7ca515c20b0535 0x6f43fd4047808e))) (q (q (w 0x11e02381f68ff7 0x28b61b9838112f5 0x1f0a4a3c2ad128d 0xcb218ac2ad062a) (w 0x4ac473432d8942 0x3400785e291cf 0x9ac134879b1402 0x137c212870a945f)) (q (w 0x1a72518c2eb055a 0x187c4db845306b2 0x1ea43d985150c02 0x16a175c2eb0796) (w 0x107c40245158086 0x11be0ee846e9467 0x5f2021c0430521 0x11144b14291804e))))) (q (q (q (q (w 0x237e2ab88de92c7 0x2372338c00f0ce1 0x11244c548dd8aae 0x62622081889317) (w 0x19b2492c4431249 0x11144d4466d8886 0x25de22589769353 0x1fda42fc44310bd)) (q (w 0x4ac4b247f7888a 0x27ae22489ea92cb 0x193a21ac55b0869 0xed4345464f8566) (w 0x26960a489a48d17 0x2812210c2b70841 0x5741964a0582c6 0x1bfe15686fe865b))) (q (q (w 0x1952222c44508b1 0xf7442c44598892 0x21400280868cab 0x34c00380d4810b) (w 0x34e2ad892c810f 0x267a06ac441068d 0x10f421a4347887a 0x10f6162868a886b)) (q (w 0x17da04ac13d0129 0xab44ec45f78896 0xf0e22083c290b3 0x1da220c1db09b9) (w 0x26e2496c5630afa 0x304356499f8e6e 0x276620e864c9373 0x124251ac40107f1)))) (q (q (q (w 0x9c0c74a3788d6 0x11c0ed81c69473 0xb0c249404783e6 0x1740b581f69477) (w 0xad4242896c947b 0x121427f4a3f8902 0xb0c3d74a418906 0xc541694a438ec6)) (q (w 0xc56027855e85a7 0x232522c04b1329 0x13c0e0408d80a2 0x22a027c4b7096a) (w 0xd6c3aa406580ca 0x224c270408b8d2e 0x3c38941c1896e 0x82c10889b3001a))) (q (q (w 0x1ddc0c487669127 0xbe425849b38f22 0x29260dd89ce948f 0x47e08f82f913b5) (w 0xa0204dc07b0135 0xe4c28446778cee 0x276e0a1829c8a13 0x24006800f02a9)) (q (w 0xd6c3b04a4b8902 0x7344b94a4d8d42 0x294624b852e949f 0x22e603f88b90699) (w 0x294e13582110535 0x664141804d01fd 0x129417489f0809b 0x3e44ee828093e3)))))) (q (q (q (q (q (w 0x2d405b805093bb 0x15a205ac10b0212 0x13205bc0df01ba 0x77425b410987e6) (w 0xbc41ff410b8382 0x28d61c48a3494ab 0x20a52bc3730a05 0x20e25d88b10682)) (q (w 0x96a4cac0f91329 0x3c3544a59846a 0x1aec00486bb001a 0x3400485e294b7) (w 0x5422f1c79b001e 0x1bba52ec00f0012 0x1d64007800d0012 0x8840bc81f294bf))) (q (q (w 0x298e0b9875a94c3 0x2332532c0e10da5 0x20fc09284ad01a2 0x79c2d585b10c7e) (w 0xbac3b748cd90ca 0x21943c6877f0eba 0x1cbc22286ac85d7 0x694141873f0e62)) (q (w 0x25ec17588cd0336 0x10940868a310036 0xed415c82e3028a 0x23a42a688650802) (w 0x11bc27b852f0796 0x121425e84cd09ae 0x167414e81290a96 0xbae14d822503f6)))) (q (q (q (w 0x5cc285865b03c9 0x6942eb823508d6 0x22cc2f1827f0dd6 0x244a189b102a2) (w 0x292c338800f001a 0xbac28884870a36 0x86c0fd88a50b3a 0x21ec2c542eb8536)) (q (w 0x1df226bc50b088b 0x3bc532465b88d6 0x286c0b986c88dd7 0x11ac13f8989133e) (w 0x175c0a880c50c1e 0x296c4d886f3029e 0x19c400780090bc6 0x12f426684d9001a))) (q (q (w 0x9ac1348261090a 0xbac291854b05d6 0x286c4628258829f 0xbae11a846b02e6) (w 0x127418d83a9132d 0x143c28582db030a 0x79424884950962 0x208423581a505d6)) (q (w 0x225c2de86430fba 0x5cc11a82590b72 0x1366035876085d7 0x1b2606880c10d65) (w 0x1bea452c17311e1 0x2316006800f0012 0x45c088804100b1 0x8c0e381f48083))))) (q (q (q (q (w 0x38c3664117800a 0x23c606086bc919b 0x250e09881330d2d 0x1fde0f387f30fed) (w 0x2312008c00d0021 0x242eb48c58f12 0x26263cb800d001e 0x21aa4cbc00f1361)) (q (w 0x1ce4060806702e6 0xcea4d8c6ad0d1e 0x12ba407c1e7101e 0x1fda518c4bd05e2) (w 0x22f42aa47f780ce 0x29961bb8502917b 0xcfa533c5570729 0x972534c2c300ea))) (q (q (w 0xd43884a6b81a2 0x239a388c1e903ca 0x16ec12c4a6d81c2 0x16ee0cd81e484b3) (w 0x97a12cc17304b1 0x9240ac4a6f8466 0x1d52538c47f02fe 0x24444d44a7380ea)) (q (w 0x26ce30489b294eb 0x286a42dc39310b5 0x84c14f4a1b897e 0x24c6364893094ef) (w 0x1fda0bcc17903ed 0x102c2ec47f7834a 0x21844d0882494f3 0x29f61ae85e494f7)))) (q (q (q (w 0x29fe207840b0bc9 0x29e2187c30f0975 0x18a40b44a79881e 0xd740e784c89503) (w 0x258a264c4f309da 0x1744f64a8385e2 0x13c429d845693db 0x2a1632184ac8a77)) (q (w 0x1932543c40708ad 0xc240124a898612 0x2a36075855c9517 0x299a547c3090d01) (w 0xb2548c4bf150a 0xbc4184876501de 0x1f9e24b87e6805b 0x2a4e412830910c1))) (q (q (w 0xdea54ac37508d1 0x2a5e23484650852 0x17342b686c914b1 0x218407785ca9533) (w 0x1b2412e4a9b8eca 0x2a7e10a829e953b 0x1b4420f81411009 0x2a863b580db01c2)) (q (w 0x2272551c3690dfd 0x66c0b582790f4e 0xa7a3d3c1f503ee 0x16743b84aa58282) (w 0x24c449b82610aae 0x1d9443080ef0d92 0x17942d381ac954f 0xeac20782df098e))))))) (q (q (q (q (q (q (w 0x237c27984f104ea 0x21cc2b987d90fae 0x299c2aa836701d6 0x1d0c43287670b96) (w 0x235a0d6c5570ed2 0x23440e388c30616 0x7e445588e914f6 0x227408e816b00ba)) (q (w 0x20fc2b68aa30d92 0x172c2e885cd104a 0x155c0d68aa104ee 0x84c10587710d26) (w 0x7843b581fb042a 0x1dcc55382350a62 0x5ac0f841ad8e5e 0x1b243ff825f00ba))) (q (q (w 0x15cc13a819b0d66 0x15642aa85910b82 0x1dcc11a88650ece 0x1e9c02e811c83e3) (w 0x9dc2e8883f0d92 0x8d40d681f11542 0x6b63978773154e 0xd9c43986210a75)) (q (w 0x21943b38a670fde 0x9a414e41f18aae 0x1bcc0f8814105bf 0x84c10587710d26) (w 0x1b440fd82150422 0x15644a541f1851e 0x50413088650ece 0x1b240f8829f0536)))) (q (q (q (w 0x8d40d6828f0da2 0xa720d6c72f0ee6 0x4cc35941f18282 0x1a4c09886b2898f) (w 0x1d922d3c2130a77 0xa7a2e6c0ef1542 0x6b60d681290b4e 0x169e2ab8367150d)) (q (w 0x26ea310c0cd0ab9 0x92c37947a78426 0xa7c14e82110416 0x26ee364825a9187) (w 0x63a533c9111249 0x40c231418f8046 0x145e1d4851694f7 0x2a1e432841d10c1))) (q (q (w 0x1192550c49f13f5 0x172a471c8e307ba 0x21743b24aa7846a 0x2aa621286b30d92) (w 0xe1e3e183870691 0x844105895f0de5 0x1dcc36489a29557 0x1cbc555829b04c2)) (q (w 0x1dc43b3855b10ca 0x268e0d68775029e 0x24c443085231219 0xa6c09482610ee6) (w 0x2a9436880e1053e 0x6b43ba8aab1346 0x2aa40a249a38e5e 0x115c14e86250b22))))) (q (q (q (q (w 0x1a4c379836704d2 0x100410882130416 0x53c3b8855b150e 0x161a312c767098e) (w 0x1d9434980ef06ce 0x2a1c2008425027a 0x24c43b945878ab6 0x161c36880e11263)) (q (w 0xa7c14d82610d92 0x1cbc3b384c70c4a 0x268c543814f0ee2 0x1d42263c1ad0eea) (w 0xe644f8817505f6 0x1dcc3b6889d071e 0x1da428d82690a5e 0xf7c16a814f0de2))) (q (q (w 0x10743b2876b103a 0x98449842fb85e2 0xaf417d86f31456 0x16242c588450ada) (w 0x1b240958a6d0bce 0x1d944828a530d66 0x131c217841d0da2 0x6b43ba872f150e)) (q (w 0x12720d6c9a30802 0xbee248849505b6 0xae21c7c49714c9 0xe662808871065e) (w 0x1aca1c7c225071d 0x894532449d8ffe 0x7ac08d825e898f 0x18960d2876e8b0f)))) (q (q (q (w 0x1d43a8802d05c1 0x1d9406d876b00ba 0x2a32016c49d01de 0x22762bb887181ce) (w 0x161c146817102da 0x16cc4a482750512 0x24162aa85730b82 0x185441f802d0c61)) (q (w 0x1dbc2aa85730fde 0x156411a8905034a 0xb63a187690de2 0x1a4c475813d12e1) (w 0x1b4424e806703c6 0x1704482802d051e 0x8d43f78555107e 0x21943b385590ee6))) (q (q (w 0x1c5c37887690e86 0xb63978775035a 0x49a24ec0c70c41 0x24bc4bc46218d92) (w 0x25e2498c143152a 0x22424d1c141083e 0x6740d1817102da 0xc144748a9494cb)) (q (w 0x19c3a886930286 0xc163b5805d00ea 0x7ac546c1730ed9 0xd222e7c5cf1042) (w 0x251c0a18a95129a 0xc1451687510d26 0x173c02e807500ce 0x1dac3b885cd04f6)))))) (q (q (q (q (q (w 0x81438c45cf846a 0x1b44349828f00ce 0x209443089a31262 0x1d0c2e78557120a) (w 0x1dd4378876b0ed2 0x29622e7c773046a 0x504364871992e2 0x15b413b828f0da2)) (q (w 0x18842c4858b1022 0x1dcc11a87750b9a 0x173c0d2876f060a 0x22ac25d46218e2e) (w 0x6943b786211526 0x1cbc01685cf0336 0x1bca016c1ad0e2e 0x69446745cf85be))) (q (q (w 0x233e474880c8c43 0x40c498c8e908d1 0x23a2214c429085a 0x10b62338469085a) (w 0x145e28585170a1d 0x15ac2cb866908da 0xd1c3a849478aee 0x2a6c25d82f10612)) (q (w 0x97c08d876f0336 0x8d4318862104ea 0x20442e087731156 0x1fbc49c85550bf2) (w 0x53c3b8855b02e6 0x253641b854c8c43 0x219439786210ed9 0x1d9c01681ad0e2e)))) (q (q (q (w 0x1c403685668c43 0x7440ce81e49347 0x252408d81ea9527 0xb2a554c5550b66) (w 0xd5c1b186490b32 0x156c24984f30992 0x171c05f82668993 0x132424d85930e22)) (q (w 0x91c0b981e9002a 0x98455481a50302 0x194454988eb04be 0x1f542d985c10c5e) (w 0x1dc42ad85550cfe 0x5cc3b98235029e 0x1cbc37887690e86 0xb429881ad0e2e))) (q (q (w 0x1db4310876710ca 0x13262668500817f 0x2a72279c3811195 0x50c33c45938b82) (w 0xe661da83988b33 0x49a1dac0670239 0x15da2e3c8250fe2 0x171c0d1819d093a)) (q (w 0x1bc43b487431292 0x171e3a88075104a 0x1dba310c42f1009 0x4a40d2811d060a) (w 0x2a1c4bc88ef107e 0x29644a585bf104a 0x173411a876b0d92 0x1b241da86928cf3))))) (q (q (q (q (w 0x1664094883f076b 0x107441289790ba2 0x1dac54d85cb0c62 0x251a2e5c5cd046a) (w 0x6940ce825f02e6 0x162c38e88970ada 0x4c4102811d0b12 0x13d238ec23500ce)) (q (w 0x1a4c3f8c14306ea 0x1b2413285c70e3a 0x19e42e582470d66 0x14c4378876b0ed2) (w 0x173411a814f0ee2 0x173454c86308b8f 0x1b244de81208b97 0x174441f85cb04c2))) (q (q (w 0x171c2a985cd0c62 0x9ec18286248b97 0x16e441f8811024e 0x1fe44a343058b7e) (w 0x81414588971042 0x1b442c4858d00ce 0x50c0a081210d26 0xa7437887690252)) (q (w 0x984123826502e6 0x1b241828a5904be 0x171c2a985cb0d66 0x53c3b885310b9a) (w 0x14b42324305846a 0x1cbc18287728b8f 0x2fc01681ad0e2e 0x22c402582e0805b)))) (q (q (q (w 0x77425c404b8976 0x6b60d28274817f 0xd12182c4330995 0x146c501443385e2) (w 0x24e431f84b08b97 0x18ec17d45cd88d6 0x128e25182b88c4b 0x119233cc9ed095d)) (q (w 0xdfc40e471d91d2 0x8e62db8238900b 0x3c62b1858301e1 0x160e09287f303d5) (w 0x8e22dbc07f03ed 0x11c211cc14b014e 0x174a3f9c0d11062 0x1fc0fc48318586))) (q (q (w 0x232e03386889163 0x27e434883570d3d 0x25e62ab878e91df 0xddc25082230a05) (w 0x12860db89988447 0x29724ccc0750249 0x3407f49ed801a 0x19c34f4a5d801e)) (q (w 0x1a7c266869c950f 0x18241f283c49527 0x2a663f78915126e 0x265a33bc67704fd) (w 0x101c34a49978f46 0x38c3c04a9b8d46 0x1de430c4a9d8dbe 0x27b452e82848c33)))))))) (q (q (q (q (q (q (q (w 0x104420685e4850b 0x10462c882ec881b 0x28760b98a1d1309 0x1d9252ec27103cd) (w 0xb641664aa981a2 0x15602a8112859b 0x44e002800701fd 0x42142c6710509)) (q (w 0x19c2008c009001e 0x223c12f4aab849a 0x28ee0b98a3a911f 0x2ab63ae84bf0ebd) (w 0x34004800f0bc1 0x2400785de8bc3 0x1d1440b4aaf801a 0x99a40bc7790dea))) (q (q (w 0x8a412f45c58b8a 0xe342ed4ab184fe 0x25760d2895c9567 0x28da55ac1d713d9) (w 0x104430b4ab782e6 0x1ed40a787b08823 0x2aee0b18a029573 0x2af62ad85590f71)) (q (w 0x2afe39e81a50f61 0x2b060af8163044d 0x1cf2561c0750e59 0x814348484d909a) (w 0x121402746918ebe 0x1a3c0708688958b 0xf4c0618a98958f 0x3400486f69533)))) (q (q (q (w 0x86452d4009801e 0x1bde09a81330d0e 0x4be099812f0d49 0x24da557c79f155d) (w 0xb0c3d54ac9931a 0x2b361ab87d89597 0x22567c9ed04fd 0x1a6400840098ef6)) (q (w 0x2b46033868e8023 0x2b4e36283d30ee9 0x2b5610f813d1415 0x1b8c3b1807505d9) (w 0x4d4099868695af 0x2b6e1e986bc95b3 0x2b763a9806b0d29 0xa62556caad0ec5))) (q (q (w 0xc243904adf8432 0x2b264c38ac88e43 0x1e12570c4cd009d 0x1a0a571c74101de) (w 0x6943da4ae5827a 0x2845014ae78e82 0x2ba607782768143 0x1cc2575c1dd044d)) (q (w 0x2bbe3668aed81c6 0x2bc649487c90da5 0x79a579c1510975 0x1b642f047fd8ffa) (w 0x1b041e987708bc3 0x289e513876e95eb 0x2bde35283d30da1 0x29c226cc4d90d41))))) (q (q (q (q (w 0x111c4c24a71828e 0x27fe22189fe930b 0x169a223c44714d1 0x5244b9443b8876) (w 0x25ce0a48a4e8b4f 0x2a824cec4491339 0x52c5324a4f855e 0x24d6224893494cb)) (q (w 0xc1230cc7450c31 0x52c448430588fa 0x1d16225898688fb 0x163a084c1090505) (w 0x4dc05a444b8896 0x110e2218a18816b 0xe622c7c5570ca5 0xabc1c143999482))) (q (q (w 0xebc15989d48707 0x27b21d7c8810742 0x19c4567465383b6 0x22460eb81c48ce3) (w 0xa024c3c4bf0f19 0x30c49449d581ee 0x29a640589849433 0x2a8634a81310d69)) (q (w 0xbb2567c1310d11 0x1b8c57cc067025a 0x1b8257dc6a30f0a 0x2be6350878315f2) (w 0x1f0257ec12b0dbd 0x24a257fc4670fca 0x4ac5674b018256 0xb0c3be492b9256)))) (q (q (q (w 0x2612567c3c70312 0x10742334b0386b6 0x2c1e070890e960b 0x1d8c521806908b1) (w 0x2c263ba86a30d8a 0x1b6a585ca9f0035 0x1db439c86bd1432 0xd961b285d89433)) (q (w 0x22a257ecafd0d81 0x1b5200ec491003a 0x38c08f48a98256 0x2c3601e85a6823f) (w 0xd9254dc3671535 0x25dc34f436586c2 0x25de0948143131e 0x2c3e14780e104ed))) (q (q (w 0x2c46361812b0dc1 0x227a507ca0f03e5 0x5044bb4b1382d6 0xa7c237854e92ef) (w 0x242258ac42f08ce 0x24fc3a94909826a 0x6f41874b178e5a 0x2c6621283f8861f)) (q (w 0xf1c3d682c30ec1 0xd041884b1b8312 0x2c762358a468623 0x2aca58fc3770695) (w 0xaec58f4ab3872e 0x2c86224876e963f 0xb82591c30311d1 0x50458a4b258612)))))) (q (q (q (q (q (w 0x20b620f882c962b 0x921d8c3b11219 0x2b12593c8650206 0x2022562c48102ca) (w 0x11243b64b298892 0x2cb622487709657 0x188e00580fb0c45 0x154c29e85751075)) (q (w 0x12ac31e84ea8aeb 0xc9c3e0463d8aa6 0x121427e43278566 0x204c08e4b2f8906) (w 0x1b3c396898d10ee 0x2cc62248692823b 0x1cba599cb2d040a 0x1124016472f8892))) (q (q (w 0x2a8c42b88e8966b 0x21942318865104a 0x12fc235863c966f 0x2ce618586228c7b) (w 0x17642ea84150529 0x8b410381590af6 0x14fc29e82a70296 0x19cc41d805311be)) (q (w 0x190443a887b0ca2 0x248423d849b0932 0x12fc2a9846b0c7a 0x81e224877280a7) (w 0x144429780bb077d 0x81c31e8053092e 0x2cd413680f71182 0xd3c1fc83f705e2)))) (q (q (q (w 0x40c1d18373165a 0x32441183751662 0x219442b8825166e 0x2942029cb2b1642) (w 0x21cc12d84eb04c2 0x198c32f80d10b82 0xb439782350a1e 0x215205dc4bf0aa6)) (q (w 0xa560fd8b331172 0x19ec256888b0a1d 0x12fc46f865110ea 0x2804252852e877f) (w 0xd041fa89e702f2 0x7ec599829510aa 0x2ec59c8b29077e 0xe7c463820708d6))) (q (q (w 0x2c8459580530712 0xdcc596836f069e 0x32441183750206 0x219442b8825166e) (w 0x14c45589a080a7 0x20944328b3706e6 0xdbc1b4885711b2 0x21844328825166e)) (q (w 0x107c22486d080a7 0x20205dc05310ca 0x12ec048817983da 0xc2450f8b27061a) (w 0x206420e89f3149e 0x234445584190572 0x2094029841b11d2 0xd0a14ac86510ae))))) (q (q (q (q (w 0x142c17882550e52 0x18b443a867b1242 0x11ac2a9853d0ce6 0x6042764255897e) (w 0xbc449088750ca2 0x14bc24b82e50686 0x154c13082550a22 0x2ca212ac4bf08d6)) (q (w 0xbc401283ff01f2 0xe2459c88751242 0x14f42ba872f0ce6 0x206420085530a82) (w 0x81c23580bb10ae 0x268459084bf1656 0xa5459688ab104a 0x14c432841d1046))) (q (q (w 0x2ce44ee8b28873f 0x10042a9836b0e5e 0x268459084bf0176 0xa5459688ab104a) (w 0x14c432841d1046 0xa5c0f98854877f 0x12b40b581730336 0x19cc3168875092a)) (q (w 0x2c8425f846b11a2 0xa5459688ab1342 0x107441182071656 0xb9429782bb104a) (w 0x106c47484190572 0x144442b886500a6 0x1b24381439f873e 0x248414086470452)))) (q (q (q (w 0xefc39782f107e6 0x154c167839f06d6 0x2c8412a84bf08d6 0xa5459688ab1342) (w 0x2ec10388e91656 0x206420c841b0572 0x219420e882310ae 0xdae0298401104a)) (q (w 0x1cbc14082291375 0x221c323828f0b82 0xd0c17883f31242 0x11ac25f825506d6) (w 0xa5459689a11642 0x81c47488ab1656 0x206420e88230802 0x106c42b82b9104a))) (q (q (w 0x2ec43280530832 0xc340bc84ba80a7 0x5e602684ba8177 0x272029c05310c1) (w 0xc8c18942078372 0xa5602987d484ab 0x1ed43b184430f09 0x11e0238500861b)) (q (w 0x24fc43780690d29 0xc4e0298b1700a6 0xdae02980ef07d9 0xdaa1cfc0690d45) (w 0x1fba1dfc7c91222 0x250c35b43f580a6 0x14c48a441595b2 0x11264c088de8887))))))) (q (q (q (q (q (q (w 0x126602981730b5d 0x25443e382df1189 0x15061bf84688a7b 0x1f5a2a9c1410859) (w 0x261c3c7457580a6 0x16be1088a0a8af7 0x175602988290241 0x27a22ecc4cd1369)) (q (w 0x204c13d462d855a 0x15060a185408c7b 0x282a320c0c10ba9 0x299c56b465f843e) (w 0x198e3b186e30f6a 0x1ac2208c4111351 0x1b3a33dc6cf0256 0x26a436e47039352))) (q (q (w 0x14c1f5870305f2 0x1cbe03a84988e53 0x1d123eac1730d35 0x15643b147d78182) (w 0x15ec3c947ef8eaa 0x208e06086c08af7 0x1eaa2ddc1fb0b75 0x1cbc3d5482582e6)) (q (w 0x2af44bc87928e5f 0x215609986ac9077 0x266233fc0530cfd 0x245a414c0531052) (w 0x17cc1f5485780a6 0x4822f9c05305f2 0x14c092412180a6 0x11560298454824b)))) (q (q (q (w 0x49a091c0530245 0x14c1f7412780a6 0xfb602983ec87df 0x115a1f5c05307d5) (w 0x14c229445780a6 0xf1e02983c688a7 0xf121e4c0530791 0x14c1f843c580a6)) (q (w 0xcee029833a87e3 0xce219ec0530679 0x14c19b433980a6 0xcfe029833e866f) (w 0x214a430c05310dd 0x14c435485380a6 0x21ae029891c90cb 0x252a437c0531251))) (q (q (w 0x14c2aa487580a6 0x221e02989388aab 0x25221cac0530729 0x14c49b488b80a6) (w 0x231e02989829183 0x6a468c0531389 0x14c3ec401b80a6 0xaf602982bc8fb3)) (q (w 0x239a3efc0530fbd 0x14c40748d980a6 0x239e02989b0901f 0x2a4248ac05314d9) (w 0x14c2c7491780a6 0x241602989048b1f 0x22f22e6c0530b99 0x14c41948bd80a6))))) (q (q (q (q (w 0x24760298a1c9067 0x19f2494c0531275 0x14c54c467d80a6 0x22de02988b6926f) (w 0x1ff249cc053154d 0x14c08f47fd80a6 0x160e0298582823f 0x2bc249dc053159d)) (q (w 0x14c50c494980a6 0x25e60298b009297 0x2b224c0c0531615 0x14c4a0498380a6) (w 0x261e0298b1a9283 0x20ba4ccc0531599 0x14c49f482f80a6 0x14e0298908927f))) (q (q (w 0x1edc484c14f0f75 0x21924d8c55b0ab2 0x271603389b582e6 0x85435086c90e4e) (w 0x201c0fd8129044a 0x1eb43d183df149e 0x1c1c48883ee93cf 0x201c3c1812901c6)) (q (w 0x13e447288e10dc2 0x27a617887a30802 0xdcc474852506d9 0xdb44f488d286db) (w 0x1e8c3b989e712aa 0x30c41749e786e6 0x27a616187ac905f 0x217c15489670f59)))) (q (q (q (w 0x1d843dd87a109c6 0x129c4274a198c5e 0x238420d8301093e 0x1e0c1ce83f70002) (w 0x17f42cb85ef1432 0x165415588410c6e 0xcf4178838906a6 0xf3c4f4833f0792)) (q (w 0x1d343d087a307aa 0x1d840a186a100d2 0x53c36180c313ce 0x27a422c40018c0a) (w 0x1634422880b0002 0x30c09285890b16 0x50c35080690d86 0x1dcc09489e70ec2))) (q (q (w 0xcbc29284fc8003 0x1e8c234846711d2 0xb7c4cb40018002 0x5044a887c7065f) (w 0x1c9a000c0010dc2 0xcfe0fd8215123a 0xa7c2c8812913d5 0x1eb44c2833f0bf6)) (q (w 0xd3c4f387610ee6 0xe0435080690002 0x64f387610002 0x2c8a19fc609078d) (w 0xd4e1b989af165e 0x1db21e7ca6304bd 0xa3c39c43d5933a 0x4743ae44598db6)))))) (q (q (q (q (q (w 0x165647088e2823b 0x262452f891d0de5 0x118c28e897b069e 0x8840fd8a1711a6) (w 0x228422c451d8436 0x20f4410854503ce 0x1ebc09285890b1a 0x1516531886488b3)) (q (w 0x11664bd89b508b1 0xc2450f86810175 0x137c12684bd08b2 0x106422f851f09fa) (w 0x14bc288851d0802 0x50409488ab029e 0x6c14d81fb0286 0x2ee14e86c90b3a))) (q (q (w 0x13ec22cc8e108c5 0x2ee14d80bb093e 0x14762fd85910249 0x261208ec11d0ec5) (w 0xf7c2ca451d8a3a 0x13f419388e88a3f 0x149428f846108ba 0x5cc41440bb8176)) (q (w 0x9ac1308a5f1312 0x1ea2193c6c904d2 0x1b6c436873910ee 0x202c1e489851486) (w 0x162c2c688110c0a 0x4741c481250b12 0x28b419384d11236 0x1b240a08129029e)))) (q (q (q (w 0xde41a78a5709fe 0x149c14b850308be 0x8c0be411d805a 0xde6307832783ea) (w 0x66413f80fb02a5 0x220c08e80290506 0xb441bc801b010a 0x13fc52b802f0ca6)) (q (w 0x50c14b8087149e 0x2ec293826904d6 0x238c40688e0805f 0xbe05d8529005e) (w 0x6c3ac806b1239 0x8541a783730d32 0x2cbc3b581fb044a 0xbe01787971482))) (q (q (w 0x76c14d852709fd 0x214500859c810b 0x29040be802303ea 0x167205dc14f065a) (w 0x7cc04289cd04d2 0x29040a7832d0176 0x162442283ec810b 0x9ac13489cc8177)) (q (w 0x29040bec59d023b 0x7cc0c781f486f3 0x13440da84ff031f 0x1c0a042c08506f2) (w 0x1d443b187530726 0x1df451d876486f3 0x1b4442f876e8a3f 0x165633187290726))))) (q (q (q (q (w 0xa3c2c488110c61 0x1b4c3c286b5160e 0x50400086eb029e 0x23322f7c02f0252) (w 0x1b6a2fdc1210f92 0xde452182c31352 0xbc41f543798726 0xde446988f70802)) (q (w 0x6241e483cb0576 0x16242c588450c0a 0xbc0a783930bf6 0xde609481410002) (w 0x17be01785ef0e61 0xb42f786c906f1 0x18bc2ca851e86f3 0x4942c4858b108a))) (q (q (w 0x16564da876c8a3f 0x162c30281891109 0x17be2ca812510ca 0x29d2307c0670d25) (w 0x147a331c7070726 0x125c27d84630802 0x15142f783cb0a5e 0x1142af84bb12f6)) (q (w 0x13412680ff0226 0x9fc4d381990506 0x53c0a181410252 0x7ec00086c9005e) (w 0x492026c3790536 0x44e0f385b1107e 0x10041e180670d29 0xaec178836d11a6)))) (q (q (q (w 0x28b41a58b2f0692 0x66c089805d12f6 0x4a414d81fb009a 0x4364802f0286) (w 0x141c17d404d9156 0x15e44d4825f0c6e 0x21142b6862f04c6 0x17542c181cb0402)) (q (w 0x5cc2ca85890b16 0x1db430780e305da 0x1d9436886930d66 0x1343ba86f10ed2) (w 0x138c0a181410252 0x4364802f029e 0x194c27f404d8036 0xa5c29389a71482))) (q (q (w 0xde4026826b04d2 0x13410a8084809b 0x2abc2ab870e809b 0xbb61358269010b) (w 0x1b7c3b883930821 0x269a1b6c5570f02 0x104614d837984d2 0x269a28fc2ed0535)) (q (w 0x198c3b8454582c6 0x17be2ab87810dbe 0x198e14d88430239 0x13420881b10a3e) (w 0x10440d886628a3f 0x2934034851c8cc7 0x1dcc3db87610f5a 0x6c4379451d8d42)))))))))) (q (q (q (w 0xa6c50a841104d2 0x1a0603481248823 0x17be2ab85ef0f6d 0xe4c235899b0b11) (w 0x1e143d787b5121e 0x146c3dd86c50eea 0x3fc05582530a22 0x9fc06d81bb0372)) (q (w 0x12341e440ff8502 0x15b4302850f04be 0x25942c4858b112e 0x1dd43c287af0726) (w 0x1b243dd86e30d8a 0x5e60dd8178891b 0x210c501851b0509 0x123411480fe850b))) (q (w 0x22ac0bc82850e1e 0xd9402f808881ff 0x199c334856900a2 0x143c28b838d072e) (w 0x163400988970afe 0x243c40a82650b12 0x1c3406d80fb0fe6 0x2fc7a50e9e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16175079538),(1,14794586003383372562438),(4,981883686357368922),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(13,1425454),(14,487301631484064890391735115939970007236679),(15,130868802688602808906743815),(16,8597119583838905966732),(18,114363102478471),(22,1523798),(23,16175079643),(31,128451098641342737766514699),(32,66498447125093785481150608),(33,111611974123661),(35,72846414644858892733243558),(37,71032804635591001771688075),(38,16175079585),(39,8707921672960638042284),(40,16616688715103144019930474951534026758),(41,1585329197751664657),(42,8117346603139205382289),(47,103677785739899040795669988707278906589341889934886739282512519185),(50,673463562802440916150167601159),(65,71032730772026571004960902),(66,9298239976027773534337),(67,151),(69,8265069165717538734161),(70,203543699298603833271004418297796624095009789439967238),(74,990906827523965073),(77,62871780364736984255660168),(78,96218677100678),(79,139102986313901),(80,1139544862251368625),(81,936862535436583047),(90,3166841946425577600608726120151796729356886022),(91,15089733908563463725062),(93,1292583676697788442),(95,1058456974986158250),(100,1026944424662933711),(105,13577312604388663763017),(106,12618090910408166268998),(120,1825580289944514897476308764278790),(127,39881261901886263988836265367197155360),(128,119859250954395),(129,1026944424327389391),(132,995407130629849244),(133,9298240006267967250602),(137,1771099123350495215630),(139,70729023428980979902242951),(142,1026922431678636204),(143,264946674421302465400360058894),(144,157232310468630),(145,157232310468622),(146,157232310435854),(147,157231907782670),(151,10469777441),(167,2072817),(168,94018043199622),(169,98416089710726),(170,124804368777350),(172,14905419600110310195234),(173,99515601338502),(180,194621209362531),(187,10847144907794660253702),(189,11678318759),(190,1085492866334449836),(192,1507377),(196,12618090910408166268950),(197,12416508038),(199,128104917229738),(203,15637807273),(204,12550750355),(213,10994520702001000833034),(214,11585037196439035723823),(215,10994736881380184383498),(224,9298240006267967209642),(225,1053944579064430763),(226,1053937981860438154),(227,1053944578930204810),(234,130870204740245898366631948),(248,15101001885),(259,842269347116310662),(267,1085463728604979342),(273,132505044066449),(284,282270278373146871828672757766),(286,12483723443),(287,12081062034),(290,112443752373284640605765714),(295,1950085030084952078),(298,1053957225595887754),(300,3800281508254312685610),(324,1414199006430928938),(328,13356040359),(330,3383424),(340,194621209395299),(341,14794739153262386675778),(350,12765561280206010277917),(354,125359158403281),(357,12027664488512367419398),(358,12027736552154121953286),(361,70730204160226477888061574),(367,1482912),(368,8412701699742960402574),(373,2332754435331308178302276473389103),(374,1135039059909247105),(378,13761568335255637671942),(381,108816532138533191453835302),(384,12175328519691929477130),(386,307042983687456028022492430370),(387,129207717552333),(390,856730678146176996341057290266),(391,1058470171944280203),(392,8043721780623295242378),(393,539804123670973337397513945110),(394,932339140640465030),(403,792729753094520999),(405,1139540463399346376),(406,1135039612953428137),(407,94569275588722),(411,1504246261309063238),(412,12322785372643846045710),(413,1504246261309063182),(414,1504246261309030414),(415,1932092624492609558),(419,12322934001327489499150),(425,1085491219953033423),(431,102816082509963),(437,1558296054712647739),(438,594277111070116713318106529806),(444,12550873258),(445,1026944424327389329),(446,1085481323206942862),(449,1008923428546789520),(451,72543814313632103021019278),(453,2028466291749516060052333485178886),(455,132505043869801),(458,3473536),(460,1085489020795486384),(461,12470404365078758055954),(462,12470512453668838203410),(463,1134986279256711183),(471,8634062628074497917066),(472,9335110970919221895375),(474,10552186175790359248922),(479,3394610782212584636438),(481,34760011924705551143452694),(482,1540279456911474710),(483,1540279456911376406),(484,1540278906820018198),(487,11437909110107469635606),(490,459397951673073678),(501,1558296054712647754),(502,1558296054712647706),(503,1558296054712582170),(504,1558295504352788506),(506,3506304),(518,123314123386407213708361757),(520,102816149790806),(522,15033565217),(528,139102919499930),(532,8412728729037641613469),(534,1026944424058552477),(536,1085496717980590253),(537,936862535235256395),(538,12987016787981905813536),(539,15089733922307694616582),(541,106390084321065885076029457),(542,1026942225639661710),(543,563003285842821152),(544,1080994218401956011),(545,576514084792107040),(546,3039519),(547,12322888959833657655343),(548,13577524282917670182992),(549,576504185160417297),(552,8892389116999087431897),(553,12986944727638820388896),(554,12987084341976316444704),(555,12987084341976316379168),(556,8412728727938734358728),(566,194620672491619),(567,130307833077937),(568,157236001505306),(569,1917155),(570,14942272563556993163270),(574,247607957310045204831870730246),(588,576517380306714638),(590,1751936541212729354),(592,1085496717980688557),(593,8892380107599735521449),(594,131957033337000),(611,132506722099345),(612,1139543212648169648),(613,13429788193594314162220),(615,1139536065151607001),(619,1292596872448065586),(620,927820695726317583),(622,1080994218401956012),(623,76171219020335037466517712),(624,1135039063399170220),(633,1085491220019650705),(634,1139536065151500448),(636,1026944424931295389),(644,13651113095330339184727),(646,1878064824006098994),(649,14228807859),(650,918845935957803149),(651,112443752373284640605503538),(654,8855364976076310970390),(655,8301877103068385124481),(661,8412728726288929980573),(669,9664380961),(670,132506184843360),(672,123709555286161),(673,120409073991837),(674,12550774954),(681,125359426764957),(682,3539072),(686,14351864145614343323654),(687,113813010628742),(688,14499438098204019736582),(689,14647012050793696149510),(690,127242025229758921382625287),(691,14942159955973048975366),(692,15089733908562725388294),(693,15089887040847405711394),(694,3449143),(695,197366095593494),(696,1292559484488826894),(697,3547451),(698,576514084792041504),(699,14315123789751604543522),(700,14499591230488700059682),(701,9298240005718076661856),(704,3547409),(705,1734183115005916004366),(706,3416349),(707,93702893078760104319565851),(711,563012083009585200),(712,3547423),(713,29058596902),(714,3173056179300827578382),(715,3187043),(716,123709823770769),(717,3186987),(718,16174743727),(720,14647165200672710262850),(721,2150183021712667094620374800023562),(723,247605539200129040543652315146),(724,3318087),(727,11745435808),(729,3547439),(731,932341891634348167),(733,1360184405720948774),(736,3547447),(738,30225248653401504820248600),(739,1103505618529362080),(740,3350841),(741,1139542662825025708),(742,4722884455657577725994),(743,94569275588694),(745,1612345298024710191),(746,252222472001372182),(747,80273610948710),(748,1139543212648112304),(749,2028448957264014187361744988487686),(750,80273610948722),(751,1080944184179867760),(752,810742502202245148),(753,1053941280395296874),(754,15052993570294320398402),(755,3394610777814538125334),(757,3210003717241516040217),(759,8855419025869916577824),(761,32342160285473544417697806),(762,2810191),(763,4169319985712596197393),(764,3514703),(765,10552375365460568571926),(768,3383639),(770,3449175),(772,3514711),(775,79170608947215),(776,3039579),(778,3514715),(780,539779337260333621221463228444),(782,563003285842886688),(784,76472970819353230276010138),(785,120410080764043),(786,123323641973908741550309414),(787,70374650470470),(790,1008927827197239452),(791,3449191),(792,1414193508939948058),(798,1292565532004139034),(799,3416427),(800,252222472001372185),(801,3481963),(802,129205167055002),(806,120960977551507),(807,1013423729370775712),(809,1067478468093370536),(810,1026944424797216970),(812,1135037413930401964),(813,981847947866824794),(814,1670894292203814954),(815,11342708881),(817,139100771713199),(821,114363101438023),(822,100949254004974105169363023),(823,120411087610010),(824,1026923531458674856),(826,8670987648019868237962),(827,1053945129088696492),(828,109415461452963107158966287),(829,113260167282721),(830,576504185160384529),(831,3440768),(832,1288072926284922897),(833,11611144337),(834,14161502355),(837,8412710712440176369806),(838,932341891634348177),(840,8855364976073895190575),(852,80273610948632),(853,9335079442422691332250),(868,23),(869,16443138194),(882,896344759033901351275193958474),(883,8412701700842472407194),(885,119857236893723),(887,927821796849270862),(889,98967590600790),(891,810745250980831265),(893,1008886590141939808),(895,120410483581133),(901,8634058125577939419334),(903,1135006073687965820),(904,3367548648892260790728930442054176270729756678),(905,788210208669253766),(906,8634085135073625366571),(908,1396203853133078550),(910,1026944424864219296),(911,8855234388183685005456),(912,71032730817082911062605962),(913,648580475258585169),(919,8855013677710841339946),(930,576504186167099414),(979,11745337489),(990,8264925050529462878257),(991,100949475365906288218857546),(992,120960977633482),(993,113813011112078),(994,1360113478899417105),(995,16174653600),(996,1288079525166710806),(997,783720353071489158),(998,12550815771),(999,1008908577555570715),(1000,12987084341976047943712),(1001,119859250511899),(1002,79167991635984),(1003,576504186167099417),(1004,576514084523606048),(1005,1080943082252017745),(1006,3481959),(1007,4722884455657577693222),(1008,79171682689039),(1009,1058466873409683663),(1010,1026940026280878283),(1011,132502963200105),(1012,1058448728514674830),(1013,1360143715536330794),(1014,12550619179),(1015,1135030265225158734),(1016,1139536065151492241),(1017,391843957262516250),(1018,1058470171944542378),(1019,32342123247851515010088977),(1020,11142315338119512449038),(1021,1062978716488294539),(1022,1771099123350495248398),(1023,157236672536590),(1024,139104596893867),(1025,1139543212648366288),(1026,9335079445721964486801),(1027,1085491219751624864),(1028,80273610948694),(1029,3481935),(1030,1085491219751575712),(1031,24181431311148993462222862),(1032,3416379),(1033,2580767),(1034,1134987379708313724),(1035,539769061058762446553242501160),(1036,8412728729038447321295),(1037,9335079445721628926112),(1038,1139536065151606984),(1039,1139531116141191322),(1040,3481903),(1041,16107044887),(1042,131948911910951),(1043,1292596318933663766),(1045,16980418780),(1046,123709756670109),(1047,3247018808625516986393),(1048,13208332681419566997551),(1049,576517380373864462),(1050,11745468576),(1051,1139536064883155144),(1052,2892119),(1053,138554573062273),(1054,3416445),(1055,3514655),(1056,14315123807345938333762),(1057,2072805),(1058,3416411),(1059,2842967),(1060,1135004421198839854),(1061,2744607),(1062,8855274904080005603375),(1064,138554572283928),(1065,594273482669123684320260833294),(1066,102261091418145),(1067,576511335945879578),(1068,9335137998014477091017),(1069,13651113095329869389883),(1070,10551947470165225160721),(1072,70370891841550),(1073,981847947531182163),(1074,1771099121151471960078),(1075,8634085096041432768608),(1076,1008926173768187931),(1077,252229069071106062),(1078,102265051201563),(1079,1288061931168702486),(1080,14351864159359312551942),(1081,3481969),(1082,70372502683670),(1084,1032508187134746197703323435050),(1085,3449203),(1086,8634058125027579117706),(1087,76171219020309195453202601),(1088,8634062630277010899082),(1090,119852807610407),(1091,3408000),(1092,12550750259),(1093,576493191252230170),(1094,102816753819802),(1095,1844886099645736075278),(1096,1053939631262097546),(1097,1026919682966675598),(1098,2170465435547780508135207559380998),(1099,3416435),(1100,11142315338119445266446),(1101,1630414672786972770),(1102,2028404386283927211470834052063238),(1103,8633913992245169733770),(1104,12550815787),(1105,767614105156092539241568190486),(1106,3837386676579871350806),(1107,1085492868750647503),(1108,1008892084880678937),(1109,227),(1110,129207784136843),(1111,1058466322848465038),(1112,932341341542989959),(1113,1139543212648317098),(1114,981869388880363571),(1115,252229069071130638),(1116,932356185352691847),(1117,16980344949),(1118,576487143736950822),(1119,139102986346675),(1120,70370891874326),(1121,98418036047958),(1122,1008905284121591904),(1123,12322888955985366491143),(1124,1085481323139809415),(1125,702640709861343247),(1127,8892357587951794331808),(1128,454634856505781752285016908601761049657410),(1130,1058466323049865370),(1131,68010157959583360206717070),(1132,157232109142041),(1133,13577871088677286715472),(1134,14020088508102268911676),(1135,13577366650333239574576),(1136,1026944424931451080),(1137,1085492869623152800),(1138,1026942225639629000),(1139,6862837345655353368608),(1140,125359426838732),(1141,1396179110363332646),(1142,16174743725),(1143,1080977169931051089),(1144,835607),(1145,1914089222441615402),(1146,1914056233065988110),(1147,1085491219147604166),(1148,12349341745),(1149,1085492869623087313),(1150,123709555318944),(1151,123709823721632),(1152,16174547089),(1153,8855486591412219510928),(1154,2596457944502815885657300934148130),(1155,1085496718383251629),(1156,16174252146),(1157,1058466322915647686),(1158,139104597319899),(1159,1288077324331466777),(1160,2842911),(1161,123709823754385),(1162,157234122432537),(1163,563012083009732650),(1164,123708816728209),(1166,31133049948876930831212558),(1167,1080926589241925649),(1168,13356005721448725102666),(1169,1053937981860438159),(1170,12765628834750780792861),(1171,134702725243050),(1172,576493741612023834),(1173,10470162465),(1174,1582191371073917348503010435743750),(1175,1026944424931451097),(1176,1026944424058912928),(1177,14832787602),(1178,396364600662294554),(1179,4722803382067117948953),(1180,576523978249035802),(1181,103371200875429273300230166),(1182,12507189738243388162054),(1183,576510784042172438),(1184,4722929486155286315037),(1185,123154966257689),(1186,123151745146919),(1187,503638508409663170661393010583121042931746),(1188,10552519480646496944150),(1189,1288131758479163424),(1190,1139544861445939400),(1191,11812470841),(1192,16174620832),(1193,238047623168022),(1194,114363102478536),(1195,9335079445721696034976),(1196,130307229155533),(1197,129207784259659),(1198,11585037213481465954351),(1199,16980345013),(1200,8670996659067816632520),(1201,1558296054712582203),(1203,891425031278863905493223014470),(1204,2951834874649145196561),(1205,170430141235250),(1206,8707921672962785788108),(1207,1139544861982859477),(1208,1310777),(1209,247606446115881703097323814922),(1210,8412728728488557273248),(1211,86447051553013548121456719),(1212,1288061930967343126),(1213,113259361722383),(1214,1441849),(1215,990912328639324365),(1216,16174546990),(1217,62266542601580736218923030),(1218,12322888959833724805134),(1219,12618500737974256984086),(1220,98967590600806),(1221,188022394642514),(1222,927843788289327131),(1223,1080966175620202523),(1224,9298240006267967611082),(1225,76171182131347190535807180),(1226,8080516174183870578843),(1227,98967590600818),(1228,4722875442959758254112),(1230,391843957262516238),(1231,837768498281513018),(1232,9298240006267967594703),(1233,14942159963120948363279),(1234,163425616307353245215308726278),(1235,12550832298),(1237,12549775387),(1238,97318524043280),(1239,119310971953354),(1240,8657977441),(1241,15828315341412536877078),(1242,3800245477806952333326),(1243,132506722107537),(1244,12482723863),(1245,20804206642),(1246,1507361),(1247,466977),(1248,1085496717980950733),(1249,132503500488849),(1250,3800245477806952333329),(1251,1630361895557636173),(1252,1058466323519676623),(1253,1139543212648243401),(1255,102816149790890),(1256,8633918497494803005611),(1257,1666447868389384242),(1258,120409074057373),(1259,8634067138824843673804),(1260,1139534415481356435),(1261,15101001873),(1262,120410080764051),(1263,139104597401773),(1264,120960977592525),(1265,6862977020473640075402),(1266,1139539913509036205),(1269,157236001505294),(1270,1026919682631098536),(1271,12349317265),(1272,1080992017566744744),(1273,76171219020332837369405644),(1274,1288079527045980192),(1275,102816485294240),(1276,1080977166776803345),(1277,8892375604000980631728),(1278,224308023312483),(1279,12322906976431257542726),(1281,1139544862251368620),(1282,9335133468024087371936),(1283,71032730812578761746538634),(1284,1058470170803527855),(1285,11812544672),(1286,15385147569556775780426),(1287,8633913992795529773222),(1288,96768768688143),(1289,914332989407846546),(1290,1441961),(1291,8892357587952868196564),(1293,109412398870107956040917039),(1295,1058466322915647630),(1296,1080981022584717456),(1297,9298212923638247186507),(1298,113256207949902),(1299,128657893703769),(1300,123152953450583),(1301,12349464749),(1303,128655276998762),(1304,1630433370859986986),(1305,8412728727934975844506),(1306,120406858768467),(1307,13208386729564038815782),(1308,15637995687),(1310,96768767614991),(1311,129207985979598),(1312,16175112368),(1313,1135020364117237831),(1314,792729752087707787),(1315,13355924648408021327914),(1316,129205167063215),(1317,124806650757288),(1318,927820695726858321),(1319,1085492869622997168),(1321,1433769),(1322,120410617364555),(1323,1085495068646301872),(1324,1396179110363332630),(1325,98967590600728),(1326,91276150149420264703877134),(1327,927840490828922958),(1328,1085463728873611399),(1329,113254932537383),(1330,30225580726323877744304167),(1332,15680196381248863199246),(1333,170430141235238),(1335,1396148322628190227),(1336,1819518574713471015),(1337,1008919572671488015),(1339,11745362065),(1340,122408351372412926619615298),(1341,8412728728488490205391),(1342,1010193227901060127682560852034),(1343,123315045737123898500644930),(1344,222109000056931),(1345,1558357077675171899),(1346,1914089222441812010),(1347,1080943082922696719),(1348,1058466873409659027),(1349,1058466322915647623),(1350,5771747367),(1351,8892389113150192607367),(1353,9335119933581074186256),(1354,1013428677307007121),(1355,8412728726285708402833),(1357,76170370064718250629636177),(1358,1080983767806246939),(1359,16174669984),(1360,119856431841313),(1361,123709756661965),(1362,15100936349),(1364,14630469655),(1365,1103507265045233832),(1366,9298240005716868702286),(1367,1080962878159519856),(1368,1396218700230869014),(1369,19109680895795185690677187267669344262),(1370,1026919682966642856),(1371,13208386729564038815791),(1372,128651182866538),(1373,1139544862251368629),(1375,8855491099955487432747),(1376,1080963428250927248),(1377,927843781712404495),(1378,129207985717422),(1379,837755302261776400),(1381,1080925489059192903),(1384,837748699420811279),(1385,138546787393625),(1386,11342684305),(1389,56081603305559),(1390,8043708236831480209423),(1391,101166680899729),(1392,76473450479738993033724076),(1393,1135026965348057115),(1394,11611119761),(1395,9298212957725321977899),(1396,1414180314800414770),(1397,8855504605810728960144),(1398,981886977240703003),(1399,981886983817609243),(1401,8670987639219748421766),(1402,131948912320601),(1403,85768417255452),(1404,10552519480652201869359),(1405,86447494243329625943932975),(1406,131951865233441),(1407,68917073743779361365590176),(1409,100949475365900790123339790),(1410,1139534415481405600),(1411,10551929455767185498137),(1412,9298086833846011756576),(1414,247610677356250354299502420008),(1415,1414199006430904349),(1416,10469916705),(1417,8633913992243559088167),(1418,139103926231197),(1420,1139531116342124698),(1422,109412029908202684592807978),(1423,1085481319381712967),(1425,8412728727938801459403),(1426,8670996655768945770638),(1431,16175112400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521806,get4 s2521806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a4178865d0a2d 0x243c3b180b711ae 0x4c43c85890d02 0xa0c40a819b03da) (w 0x8a411d805f06be 0x1c343dd81fb0252 0x290a02fc2410e9e 0x139424782bb069a)) (q (w 0x18bc25884ad05e2 0x243c2c4858b0c7e 0x9fc06d819b03da 0x4a4235805f0502) (w 0x42a02fc7af0f76 0x1dd402f87b50376 0x212437186c50d46 0x7840a181410e1e))) (q (q (w 0x17e108820b0d92 0x210c486851b0ce1 0x50409480ff00be 0x8441058297009a) (w 0x2d202fc8ab0a3e 0x225c28585350a66 0x9942c480130b0a 0x1fcc487815308d6)) (q (w 0x8a406d80fb0f62 0x9fc0cc82830216 0x1e743a587050a62 0x75432340898aae) (w 0x5642588293098a 0x235c2b3805105e2 0x1d7c01980dd04ca 0x1a04487812504b6)))) (q (q (q (w 0x21e400985890b72 0x8a411d827d02a6 0x1e743a587050252 0x3ee0cd82410aae) (w 0x2d40b782650ba9 0x18fc25685370a72 0x1c4c2c480130b0a 0xa0406d80f9121e)) (q (w 0x6e43d8846b01f6 0x2240cd81ed0376 0x1a7c3b88aaf0f56 0x1b7c3a5879d0d82) (w 0x155c2f787b70e0a 0x50409488ab00be 0x7ec364804d0286 0x17e28f82110416))) (q (q (w 0x2261eb83d90bc9 0x2d617c81a5101d 0x13c207dc39908d1 0x187c32884570642) (w 0x212c19e40ff86ba 0x5e607081228217 0x176a0dcc0670225 0x265a0eac3a70152)) (q (w 0x4cc3614285843e 0xa1614282a08643 0x2a5a1aec39908cd 0x1e4448c812911d2) (w 0x1552190c7a30642 0xe3609383658b22 0x1b0c19081310d41 0x29940f443219622))))) (q (q (q (q (w 0x123641e888687b3 0x222a272c00b1489 0xc8c18844f1834a 0xb9c171890a8623) (w 0x147e2ad893685cf 0x1b0a299c2050f89 0xe4c42b45378182 0x8d407087f28a73)) (q (w 0x111e223801a8aff 0xe2a2edc39307e1 0x1a020d4c3f10352 0xc52085c0690216) (w 0x70c0e3800500fa 0x248c00283148387 0x27c429741c7838a 0xc9e19381f2862b))) (q (q (w 0x17be42d86110579 0x97a308c41d13ad 0x30c0854647846a 0x197628c896e8217) (w 0x1c0e20e88591039 0xfb2085c2c30215 0x17443047078726 0x1ca61c983c88e27)) (q (w 0x1d2e4a485fb0e61 0x25b2266c4cd0655 0x1d8a191c4b50646 0x18241e447978aae) (w 0x1236246853e8f8b 0x221a407c0d11181 0x534258450d8a1a 0x1d409348158292)))) (q (q (q (w 0x20f634086889053 0xe52424c0e311b1 0xddc280484b9016 0x6ec10a89ce909f) (w 0x1f1c11085ce90af 0x216622f85cf853e 0x1bca42fc12905bd 0x4a4341885f0cbe)) (q (w 0x21de479839490bf 0x269a29dc85f0a75 0xb43b58269156a 0x82c4e7485f8322) (w 0x9a414d48798362 0x233632183949107 0x123625f85570919 0x2182469c3670ae9))) (q (q (w 0x77452448d78d92 0x243e3ee839491e7 0x1704451491b8922 0x37446048a38b66) (w 0x1552491c53b018e 0x228445e49378b82 0x7fc49b825f0452 0x99449189a302b2)) (q (w 0x1d0c378876904c6 0x1acc09e86d102e6 0x16ec14148a1853a 0x36c2de88210536) (w 0x1b2445085d504ba 0x14ec016855b0c1e 0x183a450c71702e6 0x22843b3871713b6)))))) (q (q (q (q (q (w 0x1d9c2ad88d69143 0x235e450853b13b6 0x81429d86c90b29 0x228438b88d70d26) (w 0x2dc53e48a18eda 0xb7616e83d700e2 0x16521ebc36708ad 0x1a4c102860f0a76)) (q (w 0xb7422145958e2e 0x156c43088c10aea 0x50c20086d10ece 0x27b414f854f15ca) (w 0x9ac1348ab50ca6 0x1da435986c90b2a 0x1dac29d87430de2 0xb445083790e2e))) (q (q (w 0x164e2c9855485bb 0x1dd42ab88a104c2 0x2a3438b42dd85ba 0x146408142dd85ba) (w 0x1bca2cac4630a9a 0xa6c50182110a36 0x1bc61308a2b09c6 0x7ec109872311bd)) (q (w 0x1dbc37887750536 0x26ac12f46f184c2 0x1acc36486d111b2 0x1d9c016829d0282) (w 0x20fc2c982610de2 0xe541fa856d10e6 0xa722c9c2dd0cfe 0x1d9c208805f10be)))) (q (q (q (w 0x104601682dd0ab6 0x22ac0e045938b26 0xb742c981bb10f2 0x12ea359c02d09c6) (w 0x22fc08688ab0212 0x9fc4d388c30d66 0xb742c981bb0c8a 0x112c3a84593805a)) (q (w 0x11440484111162 0x19140cc869301b6 0x6ec3f481f30426 0x5ac01682dd0a76) (w 0x1b24460444b8b26 0x164e06d853b0822 0x280c1268a5313d9 0x11ac3b646b38362))) (q (q (w 0x1acc3ba84bf095a 0x1dcc20883950c86 0x164c14082830336 0xb416e84e30ed6) (w 0x172a16ec44b0ede 0x53c3b8441182c6 0x8543b8444b85ba 0x20a2c9c9cf05ba)) (q (w 0x47414d45cb8126 0x1dac378c1b10d67 0x172c2814723842a 0x7d41968a611416) (w 0x8543918327031e 0x112c16e8771005a 0x11cc0dd85928897 0xed2225c02d0896))))) (q (q (q (q (w 0x269c01643b581b6 0x1b4407b809488e7 0x1dd420384130eca 0x1d9c2ba8401029e) (w 0x1dc429d802d0702 0xff204ac34f05ba 0x1b4407b82810a26 0x100420384130eca)) (q (w 0x14ec3b383830aea 0xed41fd4383869e 0x18341ed43fd8a76 0xff43b282f30556) (w 0x113447d88590746 0x1d0c3b487750706 0x15542c887710ed6 0xcf416c833b05e2))) (q (q (w 0xfd42fc869300d6 0x1dc40a78751069e 0x66c24c876c8557 0x1d9417c876f0976) (w 0x1a4c035885907fa 0x1f62179c2f10ea2 0xcec17987670556 0x17e404a869300d6)) (q (w 0x1d442aa83f50b22 0xb743b8853b005a 0xd3c455844b0e2e 0x14ec1da86e6812b) (w 0x53c3ba42ab8ed6 0xdcc3b3840705e7 0xe8e29d83b48707 0x10c0b181d908e5)))) (q (q (q (w 0xecc20986d1022a 0xe8c21083f90eea 0x10041c187650556 0x14ec2aa85750b22) (w 0x229c1a7844b0e2e 0x1d9c1bb83710ed6 0xb743b8809506e6 0x65c44186f28087)) (q (w 0x20cc3b6409589ee 0x7ec112869300d6 0x112c38b82dd0ee2 0x58c0ed89a6832f) (w 0x65c2818501012a 0x1d4402182dd0ee2 0x183c4194197805a 0x65c38b84c70eda))) (q (q (w 0xb743b8850303f6 0x2ada0cbc44b0086 0x7663b9876f121e 0x12da04ac4d10129) (w 0x16cc04a85010b76 0x1db40b981d90aaa 0x1dc40218197092e 0x22ac225871705ba)) (q (w 0x1d9c02685ce8087 0x1dc402182f30ab2 0xbe443b404385ba 0x65e1b28122812b) (w 0x17920ecc2150035 0x2ad2155c3cd07a2 0xb7614f829d0322 0xbce2ac84130ae9))))))) (q (q (q (q (q (q (w 0x117c40e845d05dd 0xcfe19f83f485df 0xb8c47243718586 0x1a7c53b87248707) (w 0x11a21d1c06900ea 0xd241a584670706 0x1743cf83a30ebe 0xa3c20e87b88707)) (q (w 0x66c2f385eb0f02 0x30c02f809d0e7a 0x1b7c09482cf0ee2 0xa3e20086c10282) (w 0x17c36485e70e79 0x100414788e10f02 0xa3e17881290f3e 0x2a74181866f0571))) (q (q (w 0x1dc2167c79f01b6 0xf2c17182cf105e 0xd2c15d828f08c6 0x1a4392875f0692) (w 0x50434f86c100ce 0xd3c1c181290286 0x1e7c216428f80ba 0xc0e3cf892e859f)) (q (w 0x1eda1c1c79f09e9 0x11a41818afd06da 0xa3c1c187b908ce 0xd3c167428f869e) (w 0xfe2147c78f051e 0xa6a167c3f71426 0x5d42b243039582 0x2334258436d8056)))) (q (q (q (w 0x1b4c4b186cc8707 0x1e04077873c8747 0xed64a985548767 0x2c3a1edc2351115) (w 0xff611a89151026 0xe72209c55707e9 0x10861e383c9074a 0x155c225c0010f6d)) (q (w 0x13de48a86c288e7 0x2202025c3090095 0x144e00580f90d0a 0x159610d8221132d) (w 0x265a2c9c0c1127d 0xa7c14e819104a2 0x16ee0a186a084a3 0xa7a2e5c0670ff9))) (q (q (w 0x109c22f837b0e3e 0x179651487728b9f 0xc422f5c8ab096d 0x19c43240498092) (w 0xb1616283988623 0x1af21ccc3570b1d 0x1e2a306c78b0266 0x1d143aa460f90ce)) (q (w 0x1a161e986868cdf 0x18142218a350789 0x4fc38e46938cfe 0x1ca209fc4f91232) (w 0xca428a47178586 0x14564ab881a8653 0x1d4a38ecaf50f1d 0x22c3c7471f9276))))) (q (q (q (q (w 0x6e434d472391de 0x1ca60dd84b68e4b 0x4923a8c2151481 0x105418847658186) (w 0x21923b3c6970f7a 0x84c150476b92f6 0x3141e347e98286 0x1bc40fa480987a6)) (q (w 0xf0e15d83c28de3 0x422013c02710f9 0x9fc14188bf021a 0x1e3c3de88648213) (w 0x1b4403387648f7b 0x1daa368c6890d4a 0x1d7a348c1290d22 0xa1c57447658f2e))) (q (q (w 0x1dae44b88110a2e 0x172a239c4730f75 0x1fdc3d945cb81c2 0x204e03d834a8f2f) (w 0x278240dc373165d 0x128c4fd44238846 0xabc28c894c8947 0x11941db8afe905f)) (q (w 0x194e2428652876f 0x2c1a42cc2b1149d 0x156c1eb485f8256 0x20be15b882e87af) (w 0x1ca207fc55b01fd 0x2904162486791e6 0x137e59784de858b 0x42a195c8430655)))) (q (q (q (w 0x5242d1410b8262 0x21de2ac89408b47 0x2aca0eac2a703a9 0x24ac36848a1854e) (w 0x22c62ad89988da3 0x119228fc1330a3d 0x15c409348c38282 0x19c642186708ae3)) (q (w 0x2bb2466c12d0da5 0x66c4ad48d78dd6 0x1b8c2ab86de91bf 0x2c0c2fa83c691e7) (w 0x1dd43d7806b1486 0x1dd619885570d46 0x1f6456982f315ed 0x1d4070857091f7))) (q (q (w 0x243e0a189c28ae3 0x1e2c3c8860f1235 0x2b4c20386b49233 0x246e3e8845707a6) (w 0x4be09788a90d6d 0x22a61f689110245 0x1b12488c0c10d61 0x3bc39649238182)) (q (w 0x6d4193492f8ea6 0x4cc0608582926f 0x1bbc354817300ea 0x1e122ebc6fb0bae) (w 0x30446046a99446 0x218237dc6b70ddf 0x2506099893b8182 0x97c12e82430471)))))) (q (q (q (q (q (w 0x153c46d829a9293 0xcec1a3808a91b7 0x254e03a875e929b 0x250e4a186810d2d) (w 0x24ce1fd893307fd 0x1f62249c2bb0925 0x19ac06a49578276 0x162c422860507e2)) (q (w 0xe1a335c3930b12 0x1af21c3c7e311c2 0x2b2c3af47e3818a 0xd6e1ad891c92b7) (w 0x23424b1c3570e79 0x1eaa152c319054a 0x29fa468c75f123a 0x115622a87d106aa))) (q (q (w 0x4fa4b2c0f71465 0x116209fc42d06fe 0x35c1e4442d86a6 0x247206ac39301aa) (w 0x154206bc06b040a 0x13ec25244598b8e 0xefc47342e985d2 0x82c00d86c90a8a)) (q (w 0xe4c0eb81fb0286 0x27c20084690252 0x6a1dfc15d05d2 0x2aa434a8aa1138a) (w 0x1df40fd82190416 0x27c20e83bf09f7 0x15462a2873e877f 0x171e30983ef01ca)))) (q (q (q (w 0x19b4526820d088d 0xcc417c85c71016 0x1e0c3db840103ae 0x27c21786e1083a) (w 0x8343858760841b 0x1ecc04f841d0856 0x127c17483bf0f5a 0x27c0ae881d05ca)) (q (w 0x17ba106c04302ca 0x1cb436782e98726 0x17ac10643bf8ea6 0x2be2106c1dd03ae) (w 0xfbc30b82190b22 0x111e3c186e101ca 0x1a8417884b90f2d 0x82c3938219088e))) (q (q (w 0x10040eb81fb0642 0x27c217841d0f06 0x111e0eb855103ba 0x1df456e835b0d29) (w 0xba619882e90f02 0xd6e0ee85230a95 0xe4c15e88470791 0xefc38582bb09f6)) (q (w 0xaf613681fb05d2 0x1a2436987f70db9 0x4a422f86c9057a 0x14bc28885eb053a) (w 0x864105801b06b6 0x10040eb81fb029e 0x111c106842b085e 0x77604f841d03ba))))) (q (q (q (q (w 0x1512106c5450d99 0x19c45442bd83ae 0x6c356813701c6 0x100410c820b0d1e) (w 0x10bc1068393057a 0x1cc2106c1d7013e 0x111c0ee820d0a8a 0x10c04f841d03ae)) (q (w 0x77617c833a813f 0x83607180ef0d99 0xaf621786d91039 0x482174c6eb15dd) (w 0x25f452c40bb8176 0x216a1adc58b0ada 0x25e21dfc8971176 0x26ac2864447904e))) (q (q (w 0x23ca27dc3930a72 0x742474551809a 0xb240ba8494803b 0x32e0658a6e891f) (w 0x30c3e480ef0cd5 0x23044d588748187 0xf741ef89608b8f 0x61c0bf84908bd7)) (q (w 0x1cec23587388bdf 0x185e48a86e08c27 0xae2335c1a50fd5 0x6ba173c9c905ce) (w 0xd644ab41af8b4a 0x1e3430786e486b3 0x14243b445a58f1e 0x11fc23c87790f42)))) (q (q (q (w 0x10a406484648a13 0xfd43ec89b28193 0x183e2ac8ab88853 0x1f6002807d040d) (w 0xfb2103c8670381 0x268c54043ed908e 0x1b960d287f90fd6 0x165c4d1849902d1)) (q (w 0x7fc101857702b2 0x165e0d28a1b0dca 0x1e2a372c0c10f91 0xac032476995b6) (w 0x81e0dd820680cb 0x1e444d885e50885 0x1f2606081b88f2f 0x81414186c30336))) (q (q (w 0x1a8405787270ff3 0x25f445b48278252 0x1edc2b286c30252 0x19c11d8229104e) (w 0x1b0a413c7270d42 0x15941508261116e 0xc8403387f90f6e 0x1fe60b987ac8acb)) (q (w 0x211e2c5856d04be 0x1c9c35088270ac9 0x159611d80af0452 0x265a142cadf0509) (w 0xa16142868304d6 0x1e0c1fc84010f2d 0x26c41b286c31092 0x50c09e86e10f22)))))))) (q (q (q (q (q (q (q (w 0x2cc2b282850252 0x1c9a142c0af0476 0x1fe44514565908e 0xa6c0fd80c10aaa) (w 0xa1411f824b0e4e 0x19c2dd87908f2f 0x15943cb81251362 0x1c9c060829d0252)) (q (w 0xa1411f824b0452 0x159409045bb8d86 0x27dc09486c30182 0x36c142823f0452) (w 0x2362142c5bb04fa 0x1b0a2b2c0c1108e 0x244c47445bb9276 0xb7c16e479788ca))) (q (q (w 0x211e10281b8904f 0x209c0a186a10182 0x26c43c8827f0336 0x1b0c14287a30b76) (w 0x16ee19087270f6e 0xa143e6c7cd1181 0x219e36183210182 0x155c3c885150f75)) (q (w 0x219c451c7a31362 0x16ec03a87610f6e 0x26c43e648a98e4e 0xc8445481430f22) (w 0x16ec03380c10d42 0xa1636182850e4e 0x128a2ddc1430f21 0x53c23944a38442)))) (q (q (q (w 0x219c3e6c9b10f22 0x9442a64285850a 0x22a6000879090cf 0x27c14d82610c81) (w 0x1b84072804f0d86 0x153c215842f11d2 0x22ac190873f0f46 0x1c9c14287ad02e6)) (q (w 0x1a8406083108c83 0xa7414d814303f6 0x9ac13489969177 0x1b0c32084d51176) (w 0x1c9c3d681730642 0x81406085708c83 0x1a822b8c1430d42 0xa6c0a181fb0fee))) (q (q (w 0x8143fb48bb853a 0x2d23fbc1430d42 0x1d8426c8a4d03f6 0x1fdc451829f0d06) (w 0x22ec1358269132e 0x1f343db86410f66 0x26c43c884730642 0x1e0c142873f0e4e)) (q (w 0x164e2c986c2816b 0xa1439f80b50642 0x26c44a040b58f06 0x190639386c300ea) (w 0x1e8c20e83b71219 0x106c46788e0876f 0x11cc3eb47cd91c6 0x1e443618321076e))))) (q (q (q (q (w 0xede39380b50c82 0x15c42998a650ac9 0x38435087a10e9a 0xc840bc858d1042) (w 0x50c26c81410dc2 0xf642e544d98662 0xf660bc858d1042 0x1b0c1db84d90895)) (q (w 0x1cfc39386410f22 0x1fe40f543b7850a 0x112e03387b3034a 0x22ac025c04b0e41) (w 0x4942c688210896 0x1c9c3d180c100ce 0x1d8419082850e7e 0x219a225c0b5076e))) (q (q (w 0x1366212813d15ca 0x15964d885bb1145 0x13643dd82890b2d 0x204407080e70dc2) (w 0x221c46088210c86 0x1edc0608565072a 0xc843d0874d0e12 0x19e226cc7b3034a)) (q (w 0x15c61ca88610c86 0x1e44239841d0b31 0x240426c45979362 0x1743708b25027a) (w 0x484092891501b6 0x3041b283210f46 0x1c9c22586a10b2e 0x1d8405a82850e7e)))) (q (q (q (w 0x201a05ac6c3076e 0x3ec233428586ba 0x230405283f081f7 0x2961fa861501d2) (w 0x28244d381091409 0x2c407e435d8376 0x2c617087c3070e 0x177414f89d90289)) (q (w 0x1e8c058807f03da 0x62a058c0b5037a 0x84c346829b1172 0x22ac25d835d0162) (w 0x84c35940b1816a 0x1dca0dec0b50f46 0x1a8452689690586 0x2c40708761037a))) (q (q (w 0x1eb419087b70dc2 0x2c605a88ab13ca 0x23040a089b10f21 0xfec060825101b6) (w 0x2c421286c30a9a 0x2d445589e50642 0x9a418a851c8163 0x3444cb81430a36)) (q (w 0x1dcc52988e9104e 0x2d43d189b10f22 0x2c43c185930642 0x134c25d89e50642) (w 0x2c645580b5096a 0x304460826f04b5 0x1b0a0dec5550b82 0x11cc3c842519092)))))) (q (q (q (q (q (w 0x164427b426f9362 0x1cfc370826f0aaa 0xd961ab82f2862b 0x11a218ac1410629) (w 0x1bbc36143878d16 0x13321dbc53104de 0x6f436143f18bb2 0xedc484444b84c2)) (q (w 0xfc61f884c8899b 0x265c1db851b0f75 0x2aec05a82110416 0x2d4108820b132e) (w 0x136626683b70f76 0x82c27bc95f132d 0xedc3dd85938422 0x10044694597816a))) (q (q (w 0x1edc3c889b10b2e 0x165e05a89ad099a 0xbc43c184010bcd 0x314058890d0a9a) (w 0x165c36187730a36 0x82c108899709b2 0x13341db87bb016a 0xa6c13081bc8163)) (q (w 0x6f605886c31252 0xbc417f89d90f05 0x14402e85dd007e 0x1ecc0fb85b708fa) (w 0x6cc0b5817502de 0x474193825d036a 0x8cc14d8a5304c2 0x9e413d828b050e)))) (q (q (q (w 0x162c2c688110ada 0x1b0c06089150b12 0x1e440a086a10dc2 0x6f44d888a30aca) (w 0x1e8c3d0874d0e12 0x1edc1db87bb016a 0xfe3d680b1099a 0x1ecc17e816f08f9)) (q (w 0x279446385f704ba 0x1a84526828b0182 0x50c37086c3132e 0x294c552826104d2) (w 0x26c43c8829b053e 0x15b440583f504f2 0x162c2c6883f1022 0x2d43d0874d0b12))) (q (q (w 0x1b0a028c7610f6e 0xa7c3c881410c2e 0xa6a13cc9b1037b 0x14405882790896) (w 0x2c43d688ab007e 0xbf61db87bb099a 0x14417e82791251 0x13343d688ab0162)) (q (w 0xfe1db87bb007e 0x17444d8883f0379 0x2c401f827b1116 0x7dc0b58948807f) (w 0x218402e803300c2 0x19fc2b680b50e9a 0x26b410a891e80a3 0x11342f240b1816a))))) (q (q (q (q (w 0x6f64d883210fb2 0x1374220815d064d 0x1d8440986a084f3 0xd3c05a835706ce) (w 0x63c0ed817c85fb 0x1e8c0bec5030a02 0xca404d43b7816a 0xa440ae818d15aa)) (q (w 0x1d8403d834903ee 0xedc3db835705fa 0x2c41a780b50d42 0x5f43db409b837a) (w 0x2d43d1809b06ce 0x26e0de80b1069e 0x140c0fb8a390695 0xb1440684f88163))) (q (q (w 0x1e4402f80b482fb 0xcac3dd418d8136 0x11bc10a87b70b1e 0xd3c3d980b503f6) (w 0x23040708050837b 0x198c05a42918642 0xfec27280fc858b 0xcec3c182f10c9a)) (q (w 0xc8405a8069023e 0x1cfc4bc858d1016 0x197208fc6e10d86 0x40c1b9836904f2) (w 0x11cc162811f0ec2 0x1b0c35080c10522 0x5040a1845f0dc2 0x26c3c880b50f46)))) (q (q (q (w 0xa7c0de834f0f66 0x14dc389411f837a 0x26c45441bd8642 0x104c41f8250858b) (w 0x238437087bb0f06 0x1e8c231852b103a 0x1edc08f809b0f22 0x6f41a44251858a)) (q (w 0x194453b8449149a 0x23943dd826f052a 0x2d43d1881d08ba 0x47c3d9809b0f22) (w 0x6f612882c50f6e 0x1743c18b230691 0x2304430876101c6 0xc843d1826f0cfa))) (q (q (w 0x9be08f809b0f22 0xa4605a85930521 0x211416082c90351 0x162449a803f05e2) (w 0x1e0c3a588d712aa 0x147418b84230e7e 0xa444748773031a 0x1a8437080c104de)) (q (w 0x1c240a181410d86 0x1eb419087a30f42 0x9441e582c50f66 0x1e4408f81bd08ce) (w 0x85442c411f8136 0x1d844d28570831b 0x19f401980dd00c2 0x30446c829310c2))))))) (q (q (q (q (q (q (w 0x1a84370826d11ba 0x15040a083150802 0x7843a6846908c6 0x164414a86730642) (w 0x6343db84bf0aaa 0x1b0c3dd87b3016a 0x23a404d8791023e 0x26c3c8811f055a)) (q (w 0x1a44c2418d8f46 0xdfc3b086a10ee6 0x1e440c6834f06de 0x17e408f87ad0136) (w 0x19b43b9418d87ea 0x1ecc30887ad0f06 0xfd42fc82af055a 0xdbc3b0834f031a))) (q (q (w 0x6a604d8791023e 0x107437088490f05 0x26c3c886c3085e 0x1a8414886e0837b) (w 0x119c0a181410d92 0x26c3c881a9031a 0x15542c8818d037a 0x1dcc1b6838a831b)) (q (w 0xd0c3e182bb00ba 0x1d8417882ff05ee 0x2ec422892507de 0x212407185890b16) (w 0x1c240a186a10182 0x26c3c883210f42 0x13d20d4c2d50f5a 0x26c3c884730f46)))) (q (q (q (w 0x1dcc3858986837b 0x118c30283cb05c6 0x6a442484010b16 0x50437087b307c6) (w 0x1e4415686c30182 0xf7c23141a98136 0x6f40d48783083a 0x6a604d879108e6)) (q (w 0xd3c3d6810b0ee5 0xdfc350836f0ec2 0x47c0d4810b8d86 0x47e04d8791031a) (w 0x42e04d810b0f21 0x1e4405a82070629 0x2d20c6c8ab0136 0x47c0c688ab06ba))) (q (q (w 0x12ec54187828353 0x118c0cd8401083a 0x162442288e9007e 0x1b0c370891501c2) (w 0x6340d4873f0282 0x26c3c883210f46 0x42c156811f1156 0x285c1a58702807f)) (q (w 0x200c4e581ed05ca 0x6a615784c91166 0x6f604d83150f21 0xab410a84a3064d) (w 0x6a40de81bb055e 0x26c3c887a3007e 0x42c05a811f1156 0x1e8c156810b1262))))) (q (q (q (q (w 0x236201fc09b0f22 0x1a8413680c100a2 0x50c0de86c30dc2 0x26c3c883210282) (w 0x15542c880b5042a 0x1cfc42f86e080a3 0x1b0c05a8663154a 0x13da085c09b0f22)) (q (w 0x1dcc08581a98422 0x2d43d189e5103a 0x42e04d87911156 0x844105818d065d) (w 0x6f608f80b5042a 0xa6c19381b50239 0x632128c0b50f46 0x6f41288a0b00a2))) (q (q (w 0x47c2aa85910216 0x294c1284051807e 0x279440e81a9016a 0x2d43d1805108e6) (w 0x1e4401f811f1156 0xe44287403f8136 0x192c2ae85a10462 0x13a426583050c92)) (q (w 0xdc00c81d3030a 0x28dc0f588bd05b6 0xe543ee85550b66 0xe0c18d8887112e) (w 0x212c4ff405188d6 0x2d607186b48137 0x42e20184051081 0x1b0208fc1a51209)))) (q (q (q (w 0x1564362855b029e 0x280c455835c831b 0x844338851b042a 0x1d9a0d4c8790cc6) (w 0x6f600d855b128a 0x6f45438825111d 0x63435b41bd8036 0x8c6291880083a7)) (q (w 0x9462a281d70536 0x9be3c088470d29 0x9bc11481bd09f5 0x51408684250502) (w 0x4a400d8401007e 0xbbc1e1826e8523 0x12d41788291083a 0x100401f814f0086))) (q (q (w 0x6a400d86c91156 0x64c0ca85470a22 0x19c450a821f0336 0x269c16e812904a2) (w 0x8fa0c9c51b1086 0x64c33b81c50016 0x9440d4851b134e 0x6f439184288327)) (q (w 0xf2c22e843d13ba 0x87c29781290102 0xb7425981bf000e 0x28540c881950336) (w 0x210c33889a7047e 0x280c2a586c90352 0x8a40a782510326 0xb4401485d6837b)))))) (q (q (q (q (q (w 0x9f449983490c5a 0x21c0cd84b3037e 0xa408484ba8053 0x264048809702f6) (w 0xa745758143027a 0x57c125823b0536 0x6a400d88ab037a 0x9440c98a030a96)) (q (w 0x2ac05e4029829e 0x9a41294087877a 0x14bc22e81448123 0x28540c88195043e) (w 0x43404380910ce2 0xa4140827f104e 0xa612888430326 0x21e3c0855b0eed))) (q (q (w 0x1a7a048c1b90d2d 0x9bc0dc86870a3e 0x16544bd87fc812f 0x153404b80910a42) (w 0x210c16e81290336 0x6c4af89a701b6 0x12cc36487c1029e 0x6a402182810cee)) (q (w 0x269c2a685190a9e 0x19c450a821f03f6 0x246128802912be 0x1a5c3c780d70ea9) (w 0x25e391871b0f16 0x29ec364897b0225 0x4540a2801b11d2 0x2b40e284d300b2)))) (q (q (q (w 0x244365827d0016 0x66c09481fb043e 0x19c44d382dd142a 0x15342a7895f0a32) (w 0x9440d488430052 0x66c2b68ab08053 0x5cc09285830b16 0x24606286c080b3)) (q (w 0x14ba04cc4010175 0x19c3de40ab8a8e 0x2b64a2869701a2 0x230443080e115a1) (w 0x1c5205ec8611196 0x6c0a78abf0ab6 0x1b74310877e8213 0x36c07080ef0252))) (q (q (w 0x4363cd8127024a 0x19c3ae87f10d39 0xfa08ac79b00ea 0x162444b8173128e) (w 0x15dc43881e3024e 0x5c40a4819d02da 0x6943a4879914ca 0x142c00041458036)) (q (w 0x155c29a878d157e 0x225c13b81450ab2 0x11b409385891022 0x15ac2bb862b10e2) (w 0x5b40f1819d0292 0x1e64532817302e2 0x6c13681a50e92 0x57e2ad860e828b))))) (q (q (q (q (w 0x1f1c0bdca2f0539 0x57c3c687b1009a 0x51613181448327 0x1cec0d4c235007d) (w 0x64c2ab87b50052 0x97c0a2825a837b 0x4342c5856d037a 0x1cec0f081150182)) (q (w 0x64c2ab87b50052 0x43635f815f0f1a 0x424399855915cd 0x42608681a503c2) (w 0xfc02183930be5 0x1cc41bd868f00d6 0x1cdc200841d084e 0x17d40c44115869e))) (q (q (w 0xfc3e0873103ba 0x1ac02186ad018a 0x1a3c51083cb0fca 0xd3c08a879708ca) (w 0x53c28a84f50e5a 0x45608681a50e6e 0x66c08a83790539 0x516294829c822b)) (q (w 0x23420c9c9750ec9 0x6f6198869f00d6 0x155c3ba80c50d89 0xa3c0de41c58086) (w 0xa820e2c043038a 0x20c20eec22110fe 0x11ac0b980c50ade 0x984134898914b6)))) (q (q (q (w 0x94600087c7053a 0x77412882df14bd 0x201c3e38115021a 0xa720a2c043028a) (w 0x9462a281dd85da 0x94e35185570d3d 0x5c411b822d1129 0x9f612e825b02da)) (q (w 0x4540a2819b04a1 0x1cb41e58806828b 0x1f7430488310312 0x18ca147c5bd0b7e) (w 0xac24782c9003e 0x243c44a868f00c6 0x9841318265046e 0x314147825d04be))) (q (q (w 0x5cc0d2872b0e6a 0x1cdc3e687310d5a 0x10c0d287390002 0x155c39e80010c26) (w 0x69408a814515ce 0x1564387401f821a 0x254416f802b918a 0x269a031c7c7029e)) (q (w 0x424031883b0822 0x20ea00fc19b003e 0x9a418140638052 0x4560cd81e1134e) (w 0x5163ce85570f49 0x1ee43d782051369 0x11ac01f426380ce 0x18c0a18114851f))))))))) (q (q (q (q (q (q (q (q (w 0x21344734115803e 0x45408481430523 0x7c094810d034a 0x7c0268108822b) (w 0x222445b4109822a 0x4a403381090336 0x15643d742c1803e 0x21940b982c58f16)) (q (w 0x53c026829b03f6 0x7c09482c104c2 0x1d1a160c067022a 0x53c026874f0ab2) (w 0x1e942ac878685a3 0x18dc121857885bb 0x7c02686b685c7 0xb8c17d42ef822a))) (q (q (w 0x2adc235825f030e 0xfc13e87af02e6 0x138c086819f0292 0x53c00f804d05ba) (w 0x634177410d822a 0x156434b418d8582 0xa6c086822504fb 0x15b400f811505a2)) (q (w 0x96a086c18d0c5e 0x15b408682611112 0x1a8a086c19b0212 0x36c3f6418d84fa) (w 0x4a4086858b0242 0x7c026801f0212 0x1e3200fc6c9022a 0xf04021410982be)))) (q (q (q (w 0x225c235850f092a 0x15b412f862f0b56 0x4360b987eb0b5a 0xfa08ac0c503a5) (w 0x7ec11482c5021a 0x57e00f8109029e 0x262213ec4871555 0x7c130824b04b2)) (q (w 0x86c11081fb0452 0x964026829c84b3 0x155c362415f82be 0x16b42b689ba84b3) (w 0x94c160c06703ce 0xa7413082ed0432 0x57c00f81fb0452 0x94c36481b885c7))) (q (q (w 0x20ec17181290286 0xb8e0af81fb003e 0x269c365800b1121 0x8f2177c0a10822) (w 0x57c0f082ef0822 0xa411e415f85c6 0xb8e0af829b0496 0x19c10288b70d81)) (q (w 0x50c02682530582 0xaec21942c18252 0x12f416288a5095e 0x131c4278643092e) (w 0x1fbc0c685bd06ee 0x17403a806704b6 0x74c41d88b70182 0x4a413082c10212))))) (q (q (q (q (w 0x8a400f829f0536 0x1eaa0afc2e302be 0xfe2160c7af0aae 0x15643a042e3883a) (w 0x194c4d342ef8e66 0x149c17584ff05de 0xfc168826104d2 0x138c196829f0536)) (q (w 0x2192168c2dd0212 0x19c0e984150182 0xb440fd8225031a 0xa12168c2c502e6) (w 0x13414f428586e6 0xb7c4c442dd85a2 0xb74026821b0442 0xbde0b982eb85a2))) (q (q (w 0xb7c52f8a470011 0xbc415d88f7005e 0x423584b1092a 0x16b431785ab0c7e) (w 0xbdc0bd82eb03ca 0x7ec026821b0442 0x600f82dd05a2 0x20bdc1e10ced)) (q (w 0x1b242c14001829e 0xb464e8827e83cb 0xb7639e855b0e65 0xbae36f855b0da9) (w 0x8d412d89bf0249 0x1b34352803f0182 0x1ed42ab87b085ef 0x4a400f81e485fb)))) (q (q (q (w 0xbfe2ab878083cb 0x962181c507007d 0x231212cc091018a 0x2092182caaf0ab6) (w 0x7ac0f387d5040a 0xc5e0338252862b 0x19c34b855b150d 0x43611a810c8637)) (q (w 0xc863c5855b0f55 0xca63aa855b0ebd 0xc82195c0010141 0x7ec00f82dd021a) (w 0x57c1688001007e 0x4343f0432f83c2 0x89a1a1c12911ce 0xa740c8852d013e))) (q (q (w 0x7ec00f832b0686 0xcbc0af82d1007e 0x27a195c1e10002 0x89c22c8165099e) (w 0x64614b819115d6 0x504473817905ed 0x20fc0c8829d0252 0x79c2d685b10ada)) (q (w 0x40fd801f0656 0xcbc0f0815f05a2 0x267c086898882f3 0x86410f829d04d2) (w 0xb4419781790286 0x7c0f081fb007e 0x1fcc021415f82be 0x814086417981c2)))))) (q (q (q (q (q (w 0x5e436f86db0d12 0x4a4000801f046a 0x5040a1829b04c2 0x6e2086c15f053e) (w 0x7c347884d1372 0x50c094810d0002 0xa401f815f053e 0x3041ad86e4821b)) (q (w 0x2044070827a82f3 0x31411a8a590b72 0xbac09e831a8323 0xfc11a819110d6) (w 0xa416e8043018a 0x4a4130810d03a6 0x7c0af829f0536 0x38431e410d8002))) (q (q (w 0x81409b87c882bf 0x23a436e85410d3a 0x7c215842f103a 0x1afc00087b10f36) (w 0x6e20c8c10d0212 0x1e5a0dcc2050262 0x3040dc869d0286 0x4243d886bf0322)) (q (w 0x400f810d0f36 0x13d44028796821b 0x5cc16041918286 0x20ec0a1831703ca) (w 0xa7c0dcc001021a 0x77610c81dc83cb 0x94c09687c90d89 0x4086801f03ba)))) (q (q (q (w 0x87e0f281fb0372 0x94c09687c90d81 0x7c10f855703ba 0x7ec0dc8001021a) (w 0x4c43e4421f83ca 0x400f86c105a3 0x94a17bc1e503f6 0x20ec3cf82f7027e)) (q (w 0x410f88f30372 0xb44362421f821a 0x87c2ab81dd04a6 0x43400f81e503f6) (w 0x212000c1b90002 0x7e0b3816102ca 0x43639e85570e81 0xa7a0dcc2ff0f09))) (q (q (w 0x9ec178819b017e 0x204407782350bb6 0x96c2df85b90c2a 0x8d414e826105da) (w 0x6e401f82590002 0x796293829c817f 0x6dc1dd82ed0a5d 0x119423482510206)) (q (w 0x25c412e421f803e 0xb0c1e4860b0b82 0x10c0f2821f0eca 0x7120f2c1730002) (w 0x98415081fb03ba 0x182c3b285c104ba 0xf741ef818912c2 0xb040b981e50796))))) (q (q (q (q (w 0xfc1c98259089a 0x6e4000801f0086 0x2fe02180bf021a 0x134c47485cf08c9) (w 0x13d428a832309aa 0x2fc00088ab03c2 0x1214338804e838b 0x7140b3816102ca)) (q (w 0x40f080bf1156 0x7c20e8548817f 0x19520e2c487090a 0x14542328a210fca) (w 0x71420e8b050322 0x1ac534860683bb 0xd3c1618253078e 0x119c0c987970796))) (q (q (w 0x35c429419388ca 0x4dc3b282c300d6 0x24c4129834f0206 0x106447983df0a82) (w 0x64c20f88e10836 0x774160804304b2 0x19d205fc0bf038a 0x9a42688653001a)) (q (w 0x201c47e829d12da 0x4de455802f12a2 0x4de09b852508a1 0x4dc5978373147d) (w 0xbe00080bf005e 0xbc00086bb026d 0x1a1c06b86b0817f 0x64428a86bd069e)))) (q (q (q (w 0x2fc360885109ea 0xbe01786bb0086 0x9dc01f8247128d 0x3841ec819d04b6) (w 0x1ab440888970ada 0x5b40b985890b16 0x21944f585570052 0x1b2403382050226)) (q (w 0x1a9436088510086 0x1abc35c86a70d0e 0x50c0948001094e 0x2fe017804d0282) (w 0x11e428584451229 0x43206bc23508fe 0xbec154823500b2 0x90c2b5862b0c76))) (q (q (w 0x15b4317825f04ba 0x162c382820103fa 0x5cc092855710ca 0xc5c16080c104c6) (w 0x4253814504a6 0x44e130899c80b3 0x1d6c34d886d0bed 0x247434841378f56)) (q (w 0x237c09b419182e6 0x7ec1a781910e4a 0x148c290829b08c6 0x22ac02181410a9a) (w 0x4094804d00b2 0xa6a09bc14312f6 0x151c089852f1206 0x107422e896d09aa))))))) (q (q (q (q (q (q (w 0x7844bd81370856 0x445586c90086 0xa4148803f046a 0x50c02680bf00b2) (w 0x2aa089c02f0252 0x89c2ca804f032a 0x1340a18297013e 0x13e00081e1158a)) (q (w 0x12c027835b0e95 0x22ac01f81130bd6 0x5040f08ac50d92 0x16401482910002) (w 0x4a40a1804d017e 0x8bc13b402f805e 0x92c14d404f850e 0x27e134830480b3))) (q (q (w 0xaa055c21b120d 0x632015c26b04d2 0x7ec11281290622 0x10c14d8115053a) (w 0x53c01582c502e6 0x149c47680bf805e 0x2ae00080bf0156 0x1d7a04fc26b013d)) (q (w 0x1c8c04b855b037a 0xbc0f081fb0432 0x15fa04bc0430156 0xa6c14f82610252) (w 0x784455804b012e 0x59401482dd0086 0x153c21282eb007e 0xbc41d800109aa)))) (q (q (q (w 0x18541b540978156 0x21c1c9885b0cc2 0x153c01f8401012e 0x44ef84d50a22) (w 0x20ec01482dd0086 0xefa000c0ab005e 0x3bc06883930132 0xbaa04bc9f50b12)) (q (w 0x27ac437831b13de 0x27c41d802905ba 0xbc05580d10002 0x16fc41f89bd0086) (w 0x27c02180d104be 0xb7401f82350002 0xbc055883b0052 0xbc055832102e6))) (q (q (w 0x12a42ed876c8003 0x15ac334876b08d6 0xa2c027884501ae 0x204413d81490c62) (w 0x29640bf80e30b12 0x1d2c2c5856d04be 0x8d408283e304da 0xbc35c85c4805f)) (q (w 0x97c145814902fe 0x18c413d804f14b2 0x16242c588110ada 0x24ac07183e30e96) (w 0xbe11a826d020a 0x13e1e581890085 0x267a04cc14f0821 0x14c401780990ce2))))) (q (q (q (q (w 0xfc109820b14a6 0xbe000801b0d92 0x2642f0842f1185 0x266000801b14a6) (w 0x296c008885d133d 0xa430585910822 0x1b240178099009e 0xfc109820b14a6)) (q (w 0xbe000801b029e 0x294c01784110bc5 0x53c000801b0416 0x294c2088304805f) (w 0xbc000801b0416 0x198c16e402f829e 0x53c000801b02f2 0xa7c09481d3007e))) (q (q (w 0x8c40f94099805e 0x17541ad816b133e 0x98452986c90bf6 0x83401f812904d2) (w 0x2640a0829b0cc6 0x400d802f053e 0x28426d8278805f 0x6c291854b1406)) (q (w 0x274a04cc14f0002 0x16241718235112e 0x245428880fd007e 0x280c006800f0012) (w 0x19c452d85e1133e 0x104458a80991456 0xbc0a78a531086 0xfa006c0010036)))) (q (q (q (w 0x82c16e891506b6 0x104418281d30182 0x34000801b14a6 0x284445b4099829e) (w 0x153c01f81db046a 0xb7404c82eb084a 0x4a413081d300c6 0xc1441a820b1456)) (q (w 0xbc00680870822 0x53c000801b14a6 0x13d40ee8048801b 0x224c4f682970976) (w 0x9a408e809f1496 0x400d814f14a6 0x10a017c00d1086 0x244cf8049812e))) (q (q (w 0xa740948a530ce2 0xbc000801b007e 0xe4c17480ba80c7 0x2e408340978252) (w 0xd842d188170062 0x9ec31884ef039a 0x9942c2881110e6 0x217c2bf85890b1a)) (q (w 0x1ad436988b50dd6 0x1cc43bc87810d2a 0x84c0fd84a7012e 0xa6c01f829d0252) (w 0x340a780010036 0x125c25282d50202 0x10c01486c90a5e 0xa74529814108ba)))))) (q (q (q (q (q (w 0x12f40a780010036 0xc62a684010a96 0xfc14e81290091 0xa416e814f010e) (w 0x18c120851b0062 0x232018c02f029e 0xf1c132839701b2 0x18040328a590792)) (q (w 0x195c32885810b82 0x1d1c3c7869709de 0x12606287870df2 0x2bd422988391011) (w 0x74c024855b00c7 0x156c34b40498086 0x18c0e940879526 0x18e094855b0086))) (q (q (w 0x256c3fa81ed115d 0x7b450f408d8576 0xd3c47780978fea 0x84c2ad808d00c6) (w 0x22ac02180010036 0xd3c04b808a80c7 0xc240f687c28117 0xe5c17a408d8fea)) (q (w 0x122c01b850f0a2e 0x19412f8b03066e 0x16042e0880b112e 0xf1c30586070c06) (w 0x31424b852f0796 0xca416181d30092 0x1d1c3c7808b011a 0xc8404380630df2)))) (q (q (q (w 0xa416e82351156 0x109441b82eb0086 0x152c2a684bd0802 0x14c4120851b121a) (w 0x84c0fd8843094e 0xa6c01f829d0252 0x53c01780010036 0xb3a024c031001a)) (q (w 0x3c0a0841d0742 0x20bc02483050ce2 0x294c017829d0062 0x210c000801b029e) (w 0x23c1928056801f 0x1fec25c854f021e 0x6d426a81f503be 0x3400788350416))) (q (q (w 0x2c0a006c0010036 0x9842ce400f80d2 0x24c4558082805f 0x63c1938503065a) (w 0x7d40f98023001a 0xa7c000801b042a 0x8e000801b042a 0x400d826b064d)) (q (w 0x7c441d40318536 0x8c006820b05da 0x126000801b0062 0x2c2406186ff0371) (w 0x17c230810d07fa 0x23a40218851053a 0xbb400f883b0796 0x124479812d0416))))) (q (q (q (q (w 0x6c018821304a6 0xfc00680230002 0x8d426b897880af 0x434068885108d6) (w 0x704493804305fa 0x214176852f0a22 0x6c01882110416 0xb0402488f30002)) (q (w 0x22ac01f800d0046 0x12dc3da405780ae 0x15ac334851708d6 0x204444b86310516) (w 0xff42c4814702de 0x8d44bc80e1088e 0x23cc0428241028a 0x22ac01f82c10092))) (q (q (w 0x15c25282ad09c2 0x6c018820b0422 0x8c36488510002 0x17c0864049801a) (w 0x20ec14e804900af 0xc4006820b05da 0x8e01180010036 0x66c11a815f12f1)) (q (w 0x214401f80570046 0x209c36481410aa2 0x6c41d8023003e 0x11f200fc00d0002) (w 0x2602018c16f02ea 0x5ac4f140498002 0x22dc3ee805d146e 0x4a452c82350b7a)))) (q (q (q (w 0x4240d882ef0366 0x13fc24b8261036a 0x30410a81db058a 0x6c011859d03a6) (w 0x34024804d0002 0xa6a011c01f007e 0x85400680230056 0x12402680010036)) (q (w 0x36c4074001803e 0x42aa400d8002 0x97c011c5c1003f 0x403a81968057) (w 0x13609488348093 0x223a02bc00107e9 0x17e0a4814b028e 0xf6c11a81e30769))) (q (q (w 0x1ac53140638002 0x43e840658faa 0x20e00084ea80d7 0x14fa042c00109d9) (w 0x422b40878002 0x23600088608117 0x21d2047c0010885 0x431340938002)) (q (w 0x2660008294812f 0x221a04fc0010cfd 0x41ca40a18002 0x2e600088c08157) (w 0x1f7a05dc0010fb1 0x42ba40bf8002 0x35e00089048187 0x22f206cc0010b99)))))))) (q (q (q (q (q (q (w 0x441940fd8002 0x41600087448203 0x24e2083c0011251 0x44c141098002) (w 0x43e000893e821b 0xc4a089c0010931 0x439741158002 0x4de0008538825b)) (q (w 0xe0a0a2c00106e1 0x404a415f8002 0x5e60008692812b 0xcfa0c6c0010719) (w 0x448d41918002 0x656000866e8327 0x24620cbc00111f5 0x428641b38002))) (q (q (w 0x6e600085c6836b 0x11520dec00109e1 0x437d41c58002 0x74e00088da839b) (w 0x10a20edc00106b1 0x42b841dd8002 0x29600080a483bf 0x26a028c00100a1)) (q (w 0x408f409b8002 0x600080bc823f 0x24a05ec0990ce5 0x11ac54241e3846a) (w 0x1d6c3ae81e58156 0x25432d84ac83db 0x1ce204ac0ab0c86 0x1ce20f8c73b017e)))) (q (q (q (w 0x1cb20f9c73b156e 0x7f639e87331162 0x4da100c2350379 0x4e443b40e581ca) (w 0x8160cd815e8273 0x1f02106c6c90171 0x27a10dc3f7075a 0x89e0c4821f8c0a)) (q (w 0x232117c7a70035 0x154a118c05d0d92 0x2aa064c1410192 0xc9a123c4910fba) (w 0x74a128c15d0362 0x2ac06188730802 0x18e031818c83a7 0x1e2435d813b0d31))) (q (q (w 0xe4c1f681888277 0x11b4538850a84a7 0x98e512875484b3 0x15a132c6850d2d) (w 0x2f446e42798f8a 0xf4c0a28988817b 0x5940b081670f12 0xa0439b427b8d76)) (q (w 0x4dc114823501b6 0xa1e3bd84010126 0x24841498b0d03c9 0x28431f80bd097e) (w 0x1d443cf40bd88d6 0x6c394879b017a 0x8b412e817302de 0x1cdc00f80930b82))))) (q (q (q (q (w 0x120420f86d903c6 0x1c3c4c4848508ee 0x10040b2816102ce 0xd3c09d80ba817b) (w 0x121424184fd098e 0x275439b413b8f12 0x10e40498229046a 0x98415b82b5017a)) (q (w 0x14bc35d80c5007e 0x283205ec4870906 0x1e7c3cd80a108d6 0xf4c3ac813b0612) (w 0x1c3c4c4878904f6 0x5940b08167007e 0x1cda09dc2f10d76 0x119409481e30372))) (q (q (w 0x31405e87c10276 0x14bc13082b70d76 0x2f601f84870906 0x1cdc23281290371) (w 0x1aec0628a59050e 0x10c00f85c1017a 0x121c241852f04c2 0xa439b413b807e)) (q (w 0x100420e877b01ca 0xac409d882b057a 0x1dea072c043007e 0x1074415413b844e) (w 0xfdc22d89548373 0x12fc23584ab05e2 0x264c1c4879f0f36 0x18fc3ac83c51036)))) (q (q (q (w 0x27c05081450c0a 0x31409d81b90e1e 0x10c07283cb0d76 0x12040b3803f1312) (w 0xad40b281610562 0x6e625f81e481cb 0x3141e980bd0275 0xfc37986bb07c2)) (q (w 0x58415881671086 0x3943c482b702ca 0x7c032824e817b 0x2f415c406581fa) (w 0x40e05e810281cb 0x27ca09dc0bd11d1 0x2f432a4161817a 0x59e05e86e682cb))) (q (q (w 0x1aaa0f1c0bd05c1 0x2f440c424f817a 0xa1e05e88a684f7 0x27b2145c0bd1125) (w 0x2f44704291817a 0x47605e811c8527 0x1bc214ac0bd1465 0x2f421642ad817a)) (q (w 0xad605e89648563 0x2c9209fc0bd027d 0x2f41c342b7817a 0xaf605e8a7a8573) (w 0x1f32025c0bd0095 0x2f417342c1817a 0xb3e05e8796858b 0xfc20bec0bd02f9)))))) (q (q (q (q (w 0x2f406442d1817a 0xc6018825c817b 0x9a413588351189 0x3ac01840c9853a) (w 0x27c04980b90ada 0x1d1c3c582510e66 0x1adc06081c90f0e 0x3240948261023a)) (q (w 0x472018c59d042a 0xa5c12880c9052e 0xa5e14d81c98192 0x123428889af0a5d) (w 0x6e4178803d12e6 0x125c24d803f0b4a 0x163c042834f0e46 0x9b43c387930af6))) (q (q (w 0x26432882410f16 0x1e343c780a10c7e 0x84410988c50052 0x724515829703f6) (w 0x2532018c03103c2 0xf63aa869700d2 0x5ac51581c303f1 0x8d452c825f04c2)) (q (w 0x1d5402e809f0ada 0x15c41f86b71286 0x23407086d5027a 0x4a402180d10172) (w 0xfc01887330192 0x2a449e839c8063 0xb0c0a28279074a 0x23405c803300e6)))) (q (q (q (w 0x2a606286ae810b 0x1d0c15382a304f1 0x48a054c7430152 0x1b12064c06f01da) (w 0x22fc11f41c391b2 0x5760ae89368393 0x1ee20fcc1d50789 0x1ac30e808f1536)) (q (w 0x992108c0990c3e 0x8440c9871d06ce 0x96a0c9c0990c3e 0x26942d380cd0bde) (w 0xfa40af84ab039e 0x28431f846b0a0a 0x3b404f862f0ada 0x1db2108c0a901d2))) (q (q (w 0xf4c035425b8ed2 0x42c16c809a80d7 0x812132c0a9089e 0x66601f819908d6) (w 0x15c41f88d90d81 0x3ce07986df01b6 0x8160c883350175 0x27c2b6882504bd)) (w 0x1dc404882290036 0x123 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6862891436129814577174),(1,14794586003383372562438),(4,981883686357368922),(6,10402586656),(7,12322934004626561294353),(8,810742502202146832),(13,1425454),(14,59485062437019639940397353020015870024),(15,432),(16,8597119583838905966732),(17,311),(18,114363102478471),(19,70730204160208885702017159),(20,2072763),(21,3355754518),(22,1523798),(23,16174669881),(24,128657894269024),(30,100953571006987253626699850),(31,114),(32,66498447125093785481150608),(33,86),(35,72846414644858892733243558),(36,43433863675930),(37,8670987648569691291822),(38,11745468449),(39,1540350377290588182),(40,1382802750310584181911351040286974821047517218),(41,1585329197751664657),(42,8117346603139205382289),(43,428),(44,12148170928),(47,25840872243214),(49,517946395894956054),(50,927820691297132586),(53,12986944724889504055321),(62,113812004266123),(65,1657386792527921232),(66,2312449737668424247285254487015446),(67,1711436585663037500),(68,123314123386405014953541657),(69,1585320401323032608),(70,2147663886),(71,53332488683552),(72,131953409245296),(73,3758506006),(74,8043298389475321307178),(75,5906292806),(76,413),(77,481935193277063238),(78,96218677100678),(79,420),(80,416),(81,936862535436583047),(82,50032745381907),(84,67),(85,424),(86,594278925122996459965025476640),(88,8892267506061763010702),(90,119848713805848),(91,15089733908563463725062),(92,2147696662),(93,53332220182560),(94,15101190301),(95,517972787932479526),(97,53332488618016),(100,1288079526508888075),(101,1396163717200396307),(105,13577312604388663763017),(106,103367400738063147178860569),(107,309515235402071392052769538082),(108,517972787932512298),(114,14228750536),(120,1825580289944514897476308764278790),(121,1080984317495238768),(125,1085491219214500000),(126,26391433527334),(127,15200626076826045120544),(128,56628070440974),(129,123709286916303),(130,43433863675926),(131,32989308600346),(132,63225945612314),(133,117269494288334069109948482),(134,7600896313664087523350),(135,50031738748950),(137,56628003291150),(138,65894058065304357844549654),(139,70729023428980979902242951),(142,101716638163116),(143,309517352276665844811470069794),(144,157232310468630),(145,157232310468622),(146,157232310435854),(147,157231907782670),(150,1080925488522059818),(151,15033663521),(155,517964540790104090),(156,563003285641076761),(157,15101272268),(159,123705796829329),(162,463919145969901590),(167,2072817),(168,94018043199622),(169,98416089710726),(170,124804368777350),(172,14905419600110310195234),(173,99515601338502),(174,129204428857517),(175,58830449360938),(176,9298244509316899528908),(178,123709756743882),(179,986403230916870298),(180,194621209362531),(187,10847144907794660253702),(188,66194370657973198062354454),(189,1053945129088679983),(190,8892344074952009580701),(192,1507377),(196,12618090910408166268950),(197,12416508038),(198,1745010702),(199,128104917229738),(200,48384350666774),(201,5111761499046967256773708814671904),(202,8265069139324829958166),(203,1134992874514546720),(204,842253951604416586),(212,483379),(213,10994520702001000833034),(214,11585037196439035723823),(215,14905446625006609326090),(217,1053965465087115302),(218,63779392602162),(220,4612203994514123972650),(222,481917599077490714),(224,9298240006267967209642),(225,1288168040214798362),(226,8276094665860160089353458796740640),(227,1053956123936522411),(228,139102986330258),(230,123151745024026),(233,9334881225757386473504),(234,2028471242300489109506482273075206),(236,16174686254),(237,436897547668365329),(238,8265123178124526485526),(239,62871780058454819286024214),(241,986402131404865678),(242,517973337956999210),(246,8634004031248475471914),(248,8633913959253377761318),(249,108207494769468566795665455),(252,3813563557349565451057300626683036591835922438),(254,72543814246066556087255072),(256,517972784979501082),(258,29319698144468330805903375),(259,9298240006267967332527),(262,262170),(264,159271257541911482531857003821347065151515),(267,1085463728604979342),(269,120960977674442),(271,343),(273,132505044066449),(275,517963990832963606),(279,10537279534),(280,1171488),(284,282270278373146871828672757766),(286,12483723443),(287,12081062034),(290,112443752373284640605765714),(291,57181517660198),(295,1139531116342476954),(296,102816149790893),(297,34760011924706101771321366),(298,1053957225595887754),(300,67133519155187911042231414372339908647),(301,15033221209),(305,123159127466062),(306,960673812940915499691307376719),(311,594277110627219172277757411350),(316,47834259308566),(317,1013431426891784399),(318,134702188298408),(322,1085491219147391136),(323,132505379938511),(324,1414199006430928938),(325,98967926202510),(327,7181492323),(328,98967590625448),(329,123709890977992),(330,1013430323420307610),(338,454634856505789181738788928763192979030086),(340,194621209395299),(341,123314123386405015691821122),(342,102816149790862),(344,8892344073854645821640),(346,1013430325232271517),(347,1058466322848104590),(348,8302030243050049241230),(350,1013430876934668495),(352,132506252435616),(354,1058466323519627468),(357,12027664488512367419398),(358,12027736552154121953286),(359,123709823385745),(360,139104396075184),(361,70730204160226477888061574),(367,1482912),(369,1139534415481421978),(372,119859250954267),(377,563003285104230429),(381,108816532138533191453835302),(384,12175328519691929477130),(385,6644457523),(387,129207717552333),(390,856730678146176996341057290266),(391,1058470171944280203),(394,11142914363599129755662),(411,1504246261309063238),(412,12322785372643846045710),(413,1504246261309063182),(414,1504246261309030414),(419,12322934001327489499150),(425,1085491219953033423),(431,102816082509963),(434,4612194978516896579613),(446,1085481323206942862),(455,132505043869801),(460,4612194984015663063088),(461,12470404365078758055954),(463,1134986279256711183),(465,104580127014836859749089308),(471,8634062628074497917066),(472,9335110970919221895375),(473,1080983769819512859),(482,1540279456911474710),(483,1540279456911376406),(484,1540278906820018198),(487,11437909110107469635606),(490,459397951673073678),(491,12987016787981905428497),(501,1558296054712647754),(503,1558296054712582170),(518,123314123386407213708361757),(522,15033565217),(528,846853145309220564801958363154),(536,1085496717980590253),(538,12987016787981905813536),(539,15089733922307694616582),(541,106390084321065885076029457),(543,563003285842821152),(548,13577524282917670182992),(566,194620672491619),(568,157236001505306),(570,14942272563556993163270),(574,247607957310045204831870730246),(585,1612398074985766950),(590,1751936541212729354),(592,1085496717980688557),(594,131957033337000),(611,132506722099345),(622,1080994218401956012),(623,9298244509318241820880),(633,1085491220019650705),(644,24832065637),(649,1053962723153895571),(655,508960090314432537),(665,1360149213027319825),(669,704545),(670,132506184843360),(672,123709555286161),(673,120409073991837),(686,14351864145614343323654),(687,113813010628742),(688,14499438098204019736582),(689,14647012050793696149510),(691,14942159955973048975366),(692,15089733908562725388294),(694,3449143),(697,3547451),(699,14315123789751604543522),(707,93702893078760104319565851),(712,3547423),(716,123709823770769),(717,3186987),(718,16174743727),(724,3318087),(727,11745435808),(729,3547439),(731,932341891634348167),(736,3547447),(740,3350841),(745,1612345298024710191),(751,1080944184179867760),(759,1612345298024603689),(764,3514703),(770,3449175),(772,3514711),(774,15033221153),(777,1053944575104409658),(778,3514715),(780,539779337260333621221463228444),(785,120410080764043),(786,123323641973908741550309414),(791,3449191),(799,3416427),(801,3481963),(802,129205167055002),(803,1396179110363185174),(806,120960977551507),(807,1013423729370775712),(809,130304208887976),(812,1135037413930401964),(815,11342708881),(821,11142315362309506465839),(829,113260167282721),(832,1288072926284922897),(833,11611144337),(852,9298212975317508284491),(868,23),(872,1288115264998989852),(891,810745250980831265),(895,120410483581133),(899,12765664863547799822362),(904,3367548648892260790728930442054176270729756678),(907,103367400792108542871592982),(908,1396203853133078550),(910,131956428636249),(911,846816880928945627130434871318),(933,10552519497145680920598),(979,11745337489),(991,100949475365906288218857546),(995,16174653600),(997,783720353071489158),(999,1008908577555570715),(1001,119859250511899),(1005,1080943082252017745),(1006,3481959),(1009,6845816855),(1011,132502963200105),(1012,123707407589521),(1013,1360143715536330794),(1023,157236672536590),(1027,1085491219751624864),(1029,3481935),(1034,199018785882147),(1039,1139531116141191322),(1040,3481903),(1041,16107044887),(1042,131948911910951),(1044,1288072927291588630),(1046,123709756670109),(1047,16980336853),(1050,11745468576),(1054,86443952135158762569957398),(1055,3514655),(1056,14315123807345938333762),(1066,102261091418145),(1067,132506923262127),(1073,981847947531182163),(1076,1008926173768187931),(1078,102265051201563),(1080,14351864159359312551942),(1085,3449203),(1086,8634058125027579117706),(1088,8634062630277010899082),(1089,1482928),(1090,119852807610407),(1094,102816753819802),(1098,2170465435547780508135207559380998),(1099,3416435),(1100,11142315338119445266446),(1101,1630414672786972770),(1102,2028404386283927211470834052063238),(1103,8633913992245169733770),(1104,2332724718724998253256490438705158),(1109,227),(1110,129207784136843),(1112,508960090113040416),(1113,1139543212648317098),(1122,1008905284121591904),(1124,1085481323139809415),(1126,981870486713802769),(1130,1058466323049865370),(1132,157232109142041),(1141,1396179110363332646),(1142,16174743725),(1144,835607),(1146,1914056233065988110),(1148,12349341745),(1151,123709823721632),(1152,16174547089),(1157,1058466322915647686),(1160,13825064983),(1161,123709823754385),(1163,563012083009732650),(1169,16912449559),(1173,10470162465),(1174,1582191371073917348503010435743750),(1175,981897980947316763),(1177,120410080493714),(1186,123151745146919),(1189,1288131758479163424),(1191,11812470841),(1192,16174620832),(1193,1080977167783157775),(1196,130307229155533),(1198,11585037213481465954351),(1201,8855274878243026100282),(1203,891425031278863905493223014470),(1205,170430141235250),(1208,1310777),(1211,86447051553013548121456719),(1213,113259361722383),(1215,990912328639324365),(1220,98967590600806),(1221,188022394642514),(1222,927843788289327131),(1223,1080966175620202523),(1224,9298240006267967611082),(1225,76171182131347190535807180),(1226,8080516174183870578843),(1232,9298240006267967594703),(1233,14942159963120948363279),(1234,163425616307353245215308726278),(1243,132506722107537),(1244,12482723863),(1248,1085496717980950733),(1251,1630361895557636173),(1258,120409074057373),(1269,157236001505294),(1276,1080977166776803345),(1278,224308023312483),(1283,71032730812578761746538634),(1287,8633913992795529773222),(1295,1058466322915647630),(1299,128657893703769),(1304,1630433370859986986),(1307,13208386729564038815782),(1310,96768767614991),(1315,13355924648408021327914),(1321,1433769),(1322,120410617364555),(1323,1085495068646301872),(1324,1396179110363332630),(1325,98967590600728),(1326,91276150149420264703877134),(1327,927840490828922958),(1329,113254932537383),(1333,170430141235238),(1336,1819518574713471015),(1337,1008919572671488015),(1339,11745362065),(1340,122408351372412926619615298),(1343,123315045737123898500644930),(1348,1058466873409659027),(1349,1058466322915647623),(1351,8892389113150192607367),(1354,1013428677307007121),(1358,1080983767806246939),(1359,16174669984),(1360,119856431841313),(1361,123709756661965),(1364,14630469655),(1366,9298240005716868702286),(1371,13208386729564038815791),(1373,1139544862251368629),(1375,8855491099955487432747),(1376,1080963428250927248),(1377,927843781712404495),(1379,837755302261776400),(1386,11342684305),(1392,76473450479738993033724076),(1393,1135026965348057115),(1401,8670987639219748421766),(1403,85768417255452),(1405,86447494243329625943932975),(1417,8633913992243559088167),(1420,1139531116342124698),(1422,109412029908202684592807978),(1423,1085481319381712967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e3c38e81db0d3d 0xa7414d89770426 0x1d7c3608057107e 0x24611e824b0122) (w 0x49c2f781751139 0x25ac120805d04be 0x1c1411e809d01a2 0x11ac3b882290f3a)) (q (w 0x20fc39e81a10336 0x15b405587dd00ae 0x36455f801b013e 0x1ec41ff82f10f56) (w 0x159a04ec0a911aa 0x25ac12f8a7102ea 0x272093c0a901a2 0x3cc059803f000e))) (q (q (w 0x6643d540918122 0xbc407988d50f62 0x2cc079809107fe 0x98409488f8813b) (w 0x254c4b589eb03ce 0x27c41f88210ada 0x6ec00d80570156 0x2c44082290336)) (q (w 0x3cc14180f30166 0xa043b88091013a 0x11ac3d8400b81e6 0x27615d864e8123) (w 0x158a079c0a91129 0x2a400141998152 0x76e05485668007 0x210211ec0a90ad1)))) (q (q (q (w 0x2a42ae42978152 0xa9e05485608547 0x10da16ec0a908e9 0x2a44d242e18152) (w 0x2de05480b685cf 0x1c42175c0a914f1 0x2a453f42ed8152 0x35e05480d685df)) (q (w 0x127217ac0a91345 0x2a423e42f78152 0xbfe054887085fb 0x3c2182c0a90819) (w 0x2a411c40f18152 0x22605480888473 0x24b2155c0a90555 0x2a40e243118152))) (q (q (w 0x1460548050838b 0x47a085c0a90215 0x2a4042411f8152 0x2a61148092810b) (w 0x45208bc117141d 0x1c411e411584da 0xc5e18581e28627 0x1052056c0ad0035)) (q (w 0x24ac05e831700f2 0x24aa03cc31700f2 0x1e4118431b883e 0x142af4079862e) (w 0x1603c80450616 0x2bca022c0db0419 0x140aa80051512 0x73c17340798c9a))))) (q (q (q (q (w 0xbe452384ab02ab 0x119413d8468839f 0xb5c18e81d48463 0x23c019801903ab) (w 0x4cc3ff847100d6 0xf1441f80990c3e 0x1ae02b8609018a 0x9da102c2050119)) (q (w 0x15da13dc2750072 0xc2403c430b8546 0x1440f240799516 0x1fa40c581f680a3) (w 0xc64061418b8426 0x15c2fc83510676 0xb64151810a862f 0xf9c19b833b0032))) (q (q (w 0x412085c0c901d2 0x25c404943198182 0x68c17e4321846a 0x15cc13b8107033a) (w 0x25140154107803e 0x68e15385e88057 0x9de02e81010035 0xb82191c44d144d)) (q (w 0x2c4c12f432580e6 0x7c04685c100ba 0x1c040358190864f 0x1afc06283230f32) (w 0x3a405c406b8ede 0x5c00c80be818b 0xe401d815e8647 0x6c60d8801a8653)))) (q (q (q (w 0x6a195c4250da9 0xc740fc432d8c8a 0x182416b80190066 0x64405c808d011e) (w 0x1de40ee877700ae 0x7520eec2270dea 0x23c05d87570dda 0x2340198019040a)) (q (w 0x15c30483c50172 0xf1a0fcc19103ab 0x514304875503aa 0x8143c541d580ae) (w 0xc420eac1d50eb6 0x89c38f40198032 0x576105815c85af 0x5de0bb81db0b3d))) (q (q (w 0x1a3a105c7cf0eed 0x344323432f8d02 0xf341e882a4866b 0x1efc161843506ae) (w 0x1ce4396873503fa 0x83c12842a58e7a 0x1d6c45887aa841f 0x75606881d484a3)) (q (w 0x7aa161c0ff1141 0x21a0f5c149028e 0x8f431540878492 0xbdc2bb42a98552) (w 0xcee5548a58866f 0x22a0efc34f03bd 0xce2045c351081e 0xbac0398355057e)))))) (q (q (q (q (q (w 0x143c236862903b6 0xfe41fd838905e2 0xaaa15fc4a70802 0x1cc30f82e10116) (w 0x23410280990172 0x10741d882bc840b 0x71615581c4857b 0x5e2155c0cd0249)) (q (w 0x2e2175c0b901b6 0x8f2192c08d064a 0xc9619280cd018e 0x95219cc27304bd) (w 0x119414a821b01ea 0x7b207ac41f08ce 0x13142564095812a 0x42c21a421b8342))) (q (q (w 0x2c6436a410b86ae 0x1074195425585c6 0xcae4dc80b885c7 0x20e260831d0105) (w 0xc7630d8317082d 0xaaa19fc9630e59 0x324151407380e6 0x20fc13282c7014a)) (q (w 0x2ec04d80c305f2 0x1cb419f873b00ae 0x26e39a86e90e72 0x712064c99107f5) (w 0x81404580cf05c2 0x33e382879d0f72 0x22cc57081d705a1 0x8161d5831c838b)))) (q (q (q (w 0x53438089170e19 0x9843f442658292 0x27c2b6811514b2 0x5fc0a381768547) (w 0x11942a0829282ef 0xa560a082948557 0xb1e05c810d01b6 0x6a155c1430555)) (q (w 0x5dc12f42d18062 0x5de11a8a5901ce 0x20540af823d13f9 0xbe6050863f034a) (w 0x14ec06881290641 0xc1c1628230863b 0x84c20a43078252 0xae21a1c1290542))) (q (q (w 0x1ec1a4c59906ea 0x1a3c09886ac80f7 0xd4605e82e88263 0xd5634a80bd1199) (w 0xa4a1acc5110369 0xb3e15582cf07be 0xd6e23388ff0709 0x6740ed862b04b1)) (q (w 0x9ec13a80e705c2 0x21ec11a8109035a 0x51c00f8573013e 0x46452e410982e2) (w 0x4a447c810900c6 0x24c130801f0b66 0x15b419a823501a2 0x94a031c53b013e))))) (q (q (q (q (w 0x8942008aa101de 0x201c14284670796 0x14ec068812906e6 0x4c411282848213) (w 0x253c04941ad8252 0x94e4a7825c8127 0x19ea12cc3cb1529 0x1e3213dc2e91052)) (q (w 0x47c3d7406b80d6 0x161c0a381730f2a 0x15b40d282350402 0xa1600f85b3013e) (w 0x13721aec4250a9d 0x10941ae869b00aa 0x5cc40f86db0a66 0x161c06d80e1104a))) (q (q (w 0x15b40d282350402 0xa1400f85b3013e 0x14cc09e869a80ab 0x38441281730db6) (w 0x15411a82010b0e 0x27c2b6806b034a 0x81202ac01f0b66 0xc94128843500ea)) (q (w 0x2514412817314c6 0x161c07080eb028e 0x69402a82350402 0x27c2b680990c3e) (w 0xa14298801f0b66 0xcd202ac3e300d6 0x18e29d806302e6 0x8044ae88850b0d)))) (q (q (q (w 0x15cc0318055046a 0x27c00f856d0b66 0xfea02ac06b034a 0x816212835d1462) (w 0x7fe10181ff05f9 0x19ac0b981fb04a5 0x6c02a803e8407 0x142c1d4839a80ab)) (q (w 0x1af423582518a1e 0x33406082e10bfe 0x3bc04f887b01a2 0x94e132823501ce) (w 0x29c426181a103c9 0x76c0bb846b0a16 0x23452c825f002e 0x15b40f0826504a6))) (q (q (w 0x39c075809f10f6 0x49c0164177846a 0x1ee4235821b0a16 0x8d40bb87ab0e0a) (w 0x18fc04f887b0ada 0xfc07380eb0142 0x1da016c05500d6 0x15f4177843507ae)) (q (w 0x10a03bc199047a 0x20fc016817788e2 0x6d401f402d80ae 0x9cc1c4854d0a22) (w 0x6661028b19084a 0x36c050863f10da 0x139c093801c84a7 0x30c21a81a1063e))))))) (q (q (q (q (q (q (w 0xbc420084b10956 0xffc1fc86c705aa 0x11fc1d48b19049e 0x11ac287850b0712) (w 0x15b404c861f046a 0x18fc04f887b0c5e 0x1224041401d8142 0xf5c2108417138e)) (q (w 0xb8418885ff0c36 0x182404c86510c3e 0x384050863f00ae 0x3bc04280e701d6) (w 0x125418182788107 0x15b40ba82c904be 0x1b1a061c09f0c5e 0x20a093c149040a))) (q (q (w 0x27ac0bc80c3079a 0x20fc00e804301a2 0x39c075853100ae 0x18fc06d80e1024e) (w 0x6644c7401d8142 0x18fc0f08253003a 0x271a00ec0db0142 0x12f40698619051e)) (q (w 0x14c20083ab0a9e 0xba43d3869507ae 0x3bc00e87d30766 0x264328861f01c2) (w 0x5dc29880a10c7e 0x1ac02b883f005a 0xc8200ec0550062 0x13452d402d81a2)))) (q (q (q (w 0x1361a1826b04d2 0x15400e80310266 0x1d6c15f8434803b 0x22ac11a80c90612) (w 0x1e5407380eb01b6 0x26430f87ab0dfa 0x27c43d80570bf2 0xe241ac40538f5e)) (q (w 0x109458c80558a9a 0x36c01f823500a6 0x743c587d310da 0x1d5c1e8807680a7) (w 0x7540a380170ec6 0x10c4f583350f7e 0x14c07380eb03c2 0x17e441f80990c3e))) (q (q (w 0xbc404f856d00ae 0x22ac06d80c90612 0x33c0214083803a 0x32418480830ebe) (w 0x187c45580db003a 0x5c03b40838132 0x7744f5833507a2 0x1bd43bc80431552)) (q (w 0x78404183b315c6 0x187c07380eb01de 0x15b402b883f0132 0x99a041c03f013e) (w 0xbfc14585c30482 0x5c0bf83d303ee 0xbac02e816b028e 0x3444f5833512d6))))) (q (q (q (q (w 0x15c41f82350086 0xcea00bc09f0ada 0x1a541b381d304c2 0x5c1d982e90f4e) (w 0x20c04f856d01de 0x5bc4754017807e 0xa6417f857704c2 0x84c09e8073051a)) (q (w 0xf43aa828904ea 0x70417883090336 0x1e1c06d87930192 0x38436a878f0df2) (w 0x15412a403d846a 0x22ac11a803d05c6 0x20fc07080db02ba 0x27c2b680570bf2))) (q (q (w 0x1d5201ec01f0ae6 0x27ac042805d056e 0x20fc01e804301a2 0x5c37c820b00ae) (w 0x14c07780db003a 0xd1c3604017841a 0xc5c17085f10602 0x334060891103d6)) (q (w 0x16cc02b85f90236 0xf3a01ec0eb003e 0x129c01e4053820a 0x22ac025805307c6) (w 0x27c2b68235003a 0x1ac201ec0170036 0x14c060803d0092 0x15b400d801d0096)))) (q (q (q (w 0x8d44558017013e 0x2214554825e807b 0x27c2b6801b01de 0xf40bb8049846a) (w 0xf600b8057107e 0x15613981ff0fd5 0x14c3ad87570ebe 0x41402e8071056e)) (q (w 0x36c07586c9011a 0x7c2d9809f0ada 0x30e0778aa88107 0x23412f807100a9) (w 0xecc44287790186 0x15b407780eb0fa6 0x15600f85b3013e 0xfa061c14d0551))) (q (q (w 0x20c02a403d807a 0x6c00e803d039a 0x8c0314017802e 0xce4089401d8036) (w 0x464306802382e6 0x15b400d853b01a2 0x464011403d813e 0xfa011c53b01a2)) (q (w 0xbb200bc017063a 0x11ec08382fd03a2 0x8ac06182470bde 0x97c12e80cb0296) (w 0x1c4036860d02e6 0x5ac017825c80ab 0x23402e81f7005f 0x18e10a809f0ada)))))) (q (q (q (q (q (w 0x792041c0170d92 0xbc10b40c98fce 0x27c046856d00ba 0x47c10287ae805f) (w 0x22140b9879510da 0x36c0778587028e 0x15b40d28201046a 0x18fc00f85b3013e)) (q (w 0x6c01f80cb8142 0x97a067c06b0106 0x27c2b6808d147a 0xe941d3808e820f) (w 0x56412481b50736 0x404475819d0306 0x11e423681730226 0x76c31585ff04a2))) (q (q (w 0x33408d81eb05c2 0x39c07580ef046a 0x16cc04f887b0ada 0x12c442408f803e) (w 0x14e00d805304be 0x15b402980d1011d 0x6c25380ef013e 0x33c10682351156)) (q (w 0xe3c24840538106 0x1f4c49788850d2a 0xadc1318178811f 0x23402e8043020a) (w 0x1c403380c3011e 0x129c04f808d0c5e 0x3ac07380db020a 0x14c364801b01de)))) (q (q (q (w 0x2e400b80cf0106 0x32c00d40538d92 0x41a018c06b0062 0x20e10a86b70182) (w 0x12dc2bb84bd010d 0x9c40ce88eb0306 0x19cc2b681010336 0x27c53982f701ae)) (q (w 0xac4a287930132 0x20c00d81c50096 0x1be43c380eb0416 0xc411a88ab0f16) (w 0x14c0e6801700a6 0x854049402b807e 0x7429d80d10252 0x5c015801d846a))) (q (q (w 0x12e0948a9e8063 0x18ac10481690435 0xbfc17087af0b6a 0x1f4c0b68171040a) (w 0x17c0f3889910da 0x34406d81190046 0x27c2b681a50a76 0x28431f801f0b66)) (q (w 0x1d6c178837c80a7 0x1b410182f90d36 0x20a4119805d00e2 0x16cc02981bd031a) (w 0x27c00f883f0ada 0x1ac025801b00ae 0x344094801709c6 0xc401581350a76))))) (q (q (q (q (w 0x4cc026803c8097 0x16cc02a403d8056 0x7c0c6856d0c5e 0xf429d80d1013e) (w 0x12c253804d0036 0xc601581330062 0xc4094853d002d 0xb6418240178056)) (q (w 0x7f421a80f1067a 0x1cd4396809b067e 0x17e404c861f0e66 0x8f408d873d00ae) (w 0x184c19480c7019a 0xb2a015c6e90e76 0x1ce40f88a3705b6 0xb9c0af40318e76))) (q (q (w 0x94410883e902ae 0xc412b850b0a1e 0x17f42f4802b0662 0x3340638003054e) (w 0x1ce4374873501a2 0xca404f887b0c5e 0x552001c73b0c26 0x143c0af84ab046e)) (q (w 0xfe41fd838905e2 0x26c21a87310802 0x26430f87330e5a 0x28431f809f10f6) (w 0x23419186130e7a 0xae00b87390e76 0x28dc1eb82db0609 0xc4411e80f103e2)))) (q (q (q (w 0xc9c44f823702d6 0x1ba439a83e3000a 0x27c31780990c3e 0x174309832903c2) (w 0x1ce439d808d0646 0x100c12240318662 0xc441eb843b07ca 0x1cc416e80c50cce)) (q (w 0xc8c01583310062 0x184c1948003011a 0x1cec39987390dd2 0x27c43d80990c3e) (w 0x36c0f080170e7a 0xae00b89b88007 0x5c1958003007d 0x31c0d182ca8007))) (q (q (w 0x142018c0d1019a 0x8b4079403d8372 0x23412f8071046e 0xf44dc809f0ada) (w 0x1cd40f981f10936 0x27c317873b0dd2 0x8e201ec73902e6 0x1c4036804b8486)) (q (w 0x2e4046825f04ba 0x5cc01e80518056 0x15b439c80030036 0x215400b873d013e) (w 0x142001c0170e66 0x27c2b6873902e6 0x12c12e403d802e 0x1a3c0b580610097)))))))) (q (q (q (q (q (q (q (w 0x174019802f03ee 0xac05c808d020e 0x15b401e801b042a 0xbe0018017013e) (w 0x19c24b84c70d1d 0x28da01ec1f31586 0x7d40b5819b0192 0xf400d821503ee)) (q (w 0xbc015808d00ba 0x27c317873b0e72 0x1ccc42a8003002e 0x12c12f4003802e) (w 0xbe019817300e2 0xe40e581db035d 0x33408d81130202 0xec1a34039818e))) (q (q (w 0x10a01dc06f0246 0xadc39886ad0a3e 0x36c39e80030e66 0xac05c808d00ba) (w 0xa94021403d802e 0xf439681fd0216 0x1ba439a802b0172 0x1cf400184a70e66)) (q (w 0x17e441f80990c3e 0x1ccc42a801700ae 0xac0314003802e 0x124c1a5403d8006) (w 0x1a3c2638377092e 0x6c0b98ac300ce 0xac046805d007a 0x5c39c809f0c5e)))) (q (q (q (w 0x5c39988550006 0x48401781248007 0x1d2a00bc5910b82 0x36c02e82b7017a) (w 0xc4dc80b9011a 0x29da015c057107e 0x1a0400d868f0286 0xac39689b9020a)) (q (w 0xae0018057107e 0x12d415e89591325 0xc18481650612 0xd4405c402f9156) (w 0xbe364802f0006 0xa740a0883d0d9d 0x41c52c821304c2 0x15b402b883f046a))) (q (q (w 0xf605c80e1013e 0x12e00182c70036 0x252c36786c70109 0x36c0708043052a) (w 0xf8c02b80b9107e 0x122025c04b0006 0xc024c0b90546 0xac01786c90096)) (q (w 0x1bd4042804280a3 0x2e408787d3125e 0x1b24025805100a7 0x295a017c02b005e) (w 0x15041728081042a 0x1e420d8293058a 0x145478a1f1216 0x844db405186e6))))) (q (q (q (q (w 0x1a3c02d83810286 0x854218830f052a 0x23400d80db00d2 0x1cb436483190172) (w 0x270400180510d5a 0x12a010c02f1156 0xbc02880210d92 0x167400d40218006)) (q (w 0x7ec13b82b88097 0x50407d8467153e 0xc17487d306e6 0x1460178021041a) (w 0xc02180d10091 0xae01580510042 0x1a3c10a817d09e5 0x1d2c340801b0282))) (q (q (w 0x7c364883f002e 0xc39c872d00ae 0x5c3648052802f 0xac0288021005e) (w 0x4c412c8226802f 0xc8429d81290e62 0x3440948003060e 0x1a3a010c0170a76)) (q (w 0x51400783cb0556 0xc39c873d0e5a 0x15c2fc853b01a2 0x3440948719001f) (w 0x8400f85c10a76 0x1c5c396402b802e 0xb4017c7390e62 0x8402b86090056)))) (q (q (q (w 0x5c29d80d10252 0xc1c08481ac8043 0xa015c0170006 0x8400b81290582) (w 0x7410f802e8093 0x344010802b0092 0x5e01f80170a76 0x7609482cf0005)) (q (w 0x38401182950db5 0x744bd818d01b6 0x3c29d80d10006 0x442007c01f0b82) (w 0x1b241dc80b901b6 0x107c23384650206 0x10a00ec0030282 0x7439686c9028a))) (q (q (w 0x50420f84650796 0x226a010c7390006 0xaec0ac834d0986 0x8e430981f10bde) (w 0x1fa4347806103b6 0x5ac12e82610486 0x29c06f805d113e 0x1b2419380b9011a)) (q (w 0x18bc00f85c1000a 0xc050863f013e 0x1cec39c86e90e6a 0x20d408b4023802e) (w 0x1740a182130316 0x1b24340808d0d1e 0x8436680230e5a 0x5c02b883f0e7a)))))) (q (q (q (q (q (w 0x50c03d40218006 0x1b240d483268047 0xae0108005002e 0xc364803d007d) (w 0x102010c02b0042 0x24ac08188350772 0x8c4551831b08ce 0xd6a011c1290046)) (q (w 0x262c1c48a7712fe 0x182423284670796 0x29dc495402b80ae 0x14ec011802b083e) (w 0x8600180210252 0x234000805d0691 0x8e00e86c90006 0x8c0a186c90001))) (q (q (w 0x600d8003003a 0x2a8c09d401d8042 0x7409480238462 0x1b24163401d8006) (w 0x74010801b0006 0x8400d801d001e 0x2c40f7818e801f 0x5c10a804714ae)) (q (w 0x3c000800306e6 0x20b416081431256 0x6001800f06e6 0x4001814101e9) (w 0x1b240864017802e 0x40078a9f0036 0x1a04563401d802e 0x15c41f80b9131a)))) (q (q (q (w 0x400e81430d92 0x24aa000c0170006 0x5c00081291202 0x2f40014001801e) (w 0x5e174820c801f 0x1ad200ec00f0002 0xbc41f783a30256 0x100404b82bb068a)) (q (w 0xdd454a85990796 0xba40c6805d0252 0x185429d80d10002 0x74495800300ae) (w 0x50409f400f801e 0xcbc497401d8006 0x743648121022a 0x15c41f800f0002))) (q (q (w 0x4c4016803e8043 0x504010853b003a 0x400b80038006 0x9ec53b801a802f) (w 0x15c41f8129001e 0x4001853b01a2 0xc00b892b002e 0x96c3ed80ba8003)) (q (w 0x3e236850e8007 0x143c1c48a5502bd 0x137a00bc09f10f6 0xd4c1588463093e) (w 0x6ec00d401d86e6 0xae03f801a8043 0x6a016c1e10f95 0x281c00d402f86be))))) (q (q (q (q (w 0x106529801a807b 0x2b02023c9950035 0x7840e3404983c2 0x14e08e801a80a3) (w 0x6a02ac8570035 0x1f400d405b855a 0x186103801a80bf 0x6a031c5b70035)) (q (w 0x7840564069841e 0x136026801a80df 0x6a03cc07b0035 0x11e4285401b8b5e) (w 0xc24499407b88fe 0x1fe04887aa80fb 0x20614386ff02c1 0x1192041c2d310f9))) (q (q (w 0x182416b40858802 0x9b4000408780ae 0x2bc1f981c8811f 0x12ec000828304fe) (w 0x401088ab00c2 0x2462a180008043 0x8a4001846b002d 0x407b89d5045e)) (q (w 0x36c02e81e28007 0x364178847113d6 0x77c17940178086 0x1ebc3f186db097e) (w 0x7c2c88003002e 0x10c01082d100d6 0x13200bc0010052 0xbc4012404d8266)))) (q (q (q (w 0x177c17980d9069e 0x1b7c00587ab0f72 0x1340358003002e 0xa4002802105a2) (w 0x36c141400b8002 0x2c0cd800108e2 0x13400f85910086 0x2005c02105a2)) (q (w 0xc03540178052 0x70a001c19b05a2 0x57c17883fb01b6 0x1b8c21a846b0802) (w 0x26430f87630f5e 0x960cd801f0b22 0x6e43ad83650db5 0x960cd80250053))) (q (q (w 0xbcc19987ff0d81 0x1ee403f86df02be 0x5c00180250ebe 0x1ac00f85910336) (w 0x2c01082d1009a 0x91417b86648007 0xfdc06d83890172 0xeac0af82f107f6)) (q (w 0x10d401d846b0802 0x1c343b187af1162 0x7c2c880990c3e 0x27c43d80ab1016) (w 0xa0c00040258052 0x1de06380768053 0x1da03fc0150dae 0x5403f83650eae))))))) (q (q (q (q (q (q (w 0xd8c17986da802b 0xd425f801501a6 0x194430f80250292 0x2e449188230132) (w 0x5c01480db0246 0x13400580030122 0x7c2c8806b05a2 0x8ec00040038042)) (q (w 0x560db80008017 0x2010c1bf0001 0x3dc000402581f2 0x1ae1408000806b) (w 0x203bc08f0355 0x2234000407f8362 0xbe01780008123 0x201ec03d0001))) (q (q (w 0x188c0004047808e 0x25e19680008127 0x202ac0550001 0x144c000409b82f6) (w 0x16e02d80008143 0x2056c4a10001 0x17c00040af856a 0x186030800080bf)) (q (w 0x73a000c0690001 0x23c01c4069811e 0xe001803e8073 0x392047c04d05a1) (w 0xac14388c90dfe 0x11e0ec80468163 0x6ca02ac0550005 0xd0402d40bb832e)))) (q (q (q (w 0x19640ec850102ce 0x53c04082af0566 0x16e00180550002 0xd3c24b816b0175) (w 0x76428084ff00c6 0x2c4159882f0cb2 0xc02a800102a2 0x16c0128035000a)) (q (w 0x23c001805b008e 0x2cc035400380aa 0xc01783af1102 0x23c021800d00aa) (w 0x9c031400380aa 0x2c743af40058056 0xf2006c7ab0f02 0xb0c3c04025915a))) (q (q (w 0x7ec13c83930dea 0x21f400980050576 0x17401983d10106 0x26406889eb03ba) (w 0x21ec284801f0b22 0xbc01e4005813e 0x18d44b34025804a 0x832013c2f70062)) (q (w 0x18402f8043000a 0xfc00b80031156 0x1cc0528068800b 0x1d8c354846b0076) (w 0x1ee43c287af0f6a 0x7c2c888ab00c2 0x2ac32180570bf2 0xa5c2cd80768057))))) (q (q (q (q (w 0xe6420580d30396 0x10d401d81b9097e 0x1e043be877f0116 0x7c2c887530ef2) (w 0x17e404c86510c3e 0x2ab40f6403180ae 0xd5c00687b08077 0xccc00c400d8076)) (q (w 0x3a407683eb0792 0x11c41c980d113d6 0x27e400681490086 0xac018843f080e) (w 0x164430486150c86 0x18400f80570156 0x5c002803f1156 0x1aa001c04d0006))) (q (q (w 0x22ac03040058452 0xe00182d1002e 0x12a006c8ab0049 0x400cc1d900a6) (w 0x392001c0030003 0x1dfa00fc1030146 0x963be87850372 0x1e02015c0910535)) (q (w 0x16411f4025804a 0x1a740dc869a8063 0x24aa01ec39f0d3e 0xabc252404780f2) (w 0x2c0ad852f003e 0x1ac148827d0496 0x4ec046805d0082 0x1b2400b8aa3003a)))) (q (q (q (w 0xa4200ec07f0006 0x6e03f82df0036 0x1b2404686810079 0x6401d801b0286) (w 0x7402b883f002e 0x25c001819b00fe 0x1b7200ec029005e 0x38c37186db0372)) (q (w 0x9436480b9153a 0x6c00b81410032 0xa4001819b00fe 0x11401f8097003a) (w 0x760cd80288033 0x1194149837f1255 0x7e09480af08d2 0x4ec14989131255))) (q (q (w 0x4a4057801f07be 0x4a405e8046803f 0xa2012c0030032 0x11243bf401b8036) (w 0x36c09b830d0f02 0xd3c29d80170036 0x4a4232840108d2 0x26432880570c2a)) (q (w 0x7c012800d0002 0x642000c0030032 0x4ec3648087013a 0xc000801f0796) (w 0xfc00c853b0252 0x20844bd83148003 0x8fc03540038156 0x2bdc1e980b4801b)))))) (q (q (q (q (q (w 0x50c0ee80b910d2 0x2b5432f86c90252 0x64c03740198086 0x2f4364841504de) (w 0xfaa00dc0430002 0x1b4413783930812 0x6c57d892b0d92 0x1c016855f05e2)) (q (w 0x20fc30a8019001a 0x22ac4d0804300ae 0xa4400b819b0002 0x98c0fc4007802a) (w 0x10c3648195020a 0xc32f81430252 0x400a8291000e 0x98405440038336))) (q (q (w 0x3440eb829b00d6 0x4001804300a2 0x28404983ae800f 0x12fc257809505e2) (w 0x1d408987a90f5e 0x190c003803b025a 0x66c00b80030156 0x48a001c0290002)) (q (w 0x232003c08d0072 0x53c001400d91e2 0x20fc0f58006802b 0x1e055882100ae) (w 0x6140d3823d0c49 0x40408980c7019a 0x1f740b98491011a 0xdc18540198156)))) (q (q (q (w 0x7940af8323098a 0x1412f401b8226 0x15b40b9804301a2 0x1b2412f4005813e) (w 0x404f856d02e6 0xb2c0c38a6a803f 0x174c24882fb05b6 0x9e4021402582e6)) (q (w 0x160028000805b 0x19c3ad82230d35 0x2624006802f80ea 0xc0568001000a) (w 0x11ac00c40059156 0x2ac41081eb000e 0x1a7458f802c800f 0x17b4012846b0a0e))) (q (q (w 0x8dc17a823d0c72 0x138c364801f0296 0x27c2b680ab0fba 0x1b403a807100ba) (w 0x6a00cc00100ce 0x29c12185ef01e6 0x9c05c825d04be 0x11ac55b80bf05b6)) (q (w 0x1d743b187570dda 0x1c403a806d0032 0x1f742718173000e 0x404f856d0156) (w 0xa2006c00d000f 0xddc10e85010ca6 0xbc3ad869b1312 0x1c006807500ce))))) (q (q (q (q (w 0xc00a80050002 0x4a447c8100800b 0x884008400784c2 0x19c47682a1044a) (w 0x5cc12e8261000e 0x15b429d80d10252 0x2622003c001013e 0xc00387c712a2)) (q (w 0x1faa001c0050252 0x1605588210302 0x4e407f80b70111 0x1af43c586db11b2) (w 0x220c0a1813d03f6 0x1ebc299869b05be 0x26400286fd0f56 0x2ac4108057107e))) (q (q (w 0x4c04f887b00f6 0x8a40058153002e 0x244035819b0042 0x1600080030052) (w 0x58c04d824d1575 0x7ec00e87ea800f 0xc4c044400d9106 0x3fc3ff803301ba)) (q (w 0x1e2c36d88d90272 0x1e543d587af0d7a 0x50c09e800d0dfa 0xb7c44181fb0092) (w 0x15c41f8099000e 0x400280ab1042 0x5cc07e40058006 0x3647a80aa800f)))) (q (q (q (w 0x172413382cd01a9 0x3c314862b0b52 0x1f43be88630312 0x15b4302825f02da) (w 0x3442c4858b112e 0x19c3b683d513d6 0x19419880070d36 0x54c0fd82250026)) (q (w 0x84114800b0062 0x4014806b0336 0x1425380030482 0x3e0fd802a8017) (w 0x67c0d3816d066d 0x208400681e9011a 0x894015400d8156 0x90400680670d36))) (q (q (w 0x1ea400787950dfa 0x400580050006 0x3c00e8006800b 0x160008003000a) (w 0x1409480910539 0x1602280038006 0xb7c32f868314bd 0x86437b88c4800f)) (q (w 0x4a416f829f082a 0x25ec03a80068017 0x14ec0688129031a 0xc06d8001000a) (w 0x4a432f800a8003 0xd4011812e800f 0x400281290006 0xd5434180088017))))))))) (q (w 0x1052004c12905be 0x197c0044007800e 0x212004c12906aa 0x4a40048707009e) (w 0x36c003853b01a2 0x15c30486150006 0xfc00080050016 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h27 h31 h55 h59 h61 h76 h79 h94 h95 h96 h97 h123 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have good : Claims4 f s2521806 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1188,Z2329,Z3716⟩,⟨(R Z347 u79 79),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3884⟩,⟨(R Z667 u79 79),Z1877,(R (R Z2909 u119 119) u128 128),Z4007⟩,⟨(R u18 Z974 18),Z2057,Z3399,Z4129⟩⟩,⟨⟨(R u65 Z115 65),(R u96 Z1226 96),Z2361,Z3762⟩,⟨(R u1 Z417 1),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R u124 Z2691 124),(R Z3915 u121 121)⟩,⟨(R (R u15 Z747 15) u31 31),(R u34 Z1922 34),(R u124 (R u123 Z3100 123) 124),(R Z4028 u115 115)⟩,⟨Z1032,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3517,(R Z4147 u121 121)⟩⟩,⟨⟨(R u65 Z225 65),Z1288,(R u63 Z2394 63),Z3805⟩,⟨(R u27 (R u15 Z518 15) 27),Z1754,Z2756,(R Z3936 u76 76)⟩,⟨(R u96 Z819 96),Z1988,(R Z3200 u61 61),Z4064⟩,⟨Z1070,Z2185,Z3579,Z1070⟩⟩,⟨⟨(R u15 Z305 15),Z1394,Z2479,Z3840⟩,⟨(R u15 Z621 15),(R u98 Z1826 98),Z2805,(R Z3958 u121 121)⟩,⟨(R u82 Z909 82),Z2027,Z3319,(R Z4111 u121 121)⟩,⟨Z1129,(R (R Z2271 u76 76) u107 107),Z3637,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1208 u32 32),Z2339,Z3722⟩,⟨Z377,Z1507,Z2597,Z3896⟩,⟨Z694,Z1892,(R (R Z2933 u59 59) u61 61),(R Z4011 u121 121)⟩,⟨(R u82 Z997 82),Z2064,Z3462,Z4134⟩⟩,⟨⟨Z139,Z1235,Z2368,Z3773⟩,⟨(R u1 Z424 1),(R u34 (R u1 Z1669 1) 34),Z2719,(R Z3921 u76 76)⟩,⟨Z777,(R u98 Z1938 98),(R u124 (R u123 Z3107 123) 124),Z4033⟩,⟨Z1043,(R u34 Z2125 34),Z3534,(R Z4153 u115 115)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1303 18),(R u63 (R u15 Z2401 15) 63),Z3810⟩,⟨(R u15 Z525 15),Z1766,Z2778,Z3942⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2008 u111 111) u119 119),(R (R Z3224 u125 125) u128 128),Z4093⟩,⟨Z1076,(R Z2196 u59 59),Z3587,Z1076⟩⟩,⟨⟨(R u15 Z309 15),(R u124 (R u96 Z1433 96) 124),(R (R Z2486 u111 111) u128 128),Z3849⟩,⟨(R u15 Z631 15),(R u98 Z1837 98),Z2872,Z3985⟩,⟨(R u82 (R Z916 u66 66) 82),Z2039,Z3327,(R Z4116 u107 107)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2294,Z3644,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u96 Z1213 96),Z2344,Z3737⟩,⟨Z387,Z1519,(R (R Z2616 u55 55) u59 59),Z3906⟩,⟨(R Z720 u94 94),(R Z1900 u97 97),Z2965,Z4018⟩,⟨(R u82 Z1007 82),Z2074,Z3467,(R Z4138 u121 121)⟩⟩,⟨⟨(R u1 Z200 1),Z1245,Z2374,Z3789⟩,⟨(R u65 Z450 65),(R u98 Z1737 98),(R (R Z2726 u55 55) u61 61),(R Z3928 u76 76)⟩,⟨(R u15 Z782 15),Z1958,Z3177,Z4055⟩,⟨Z1051,(R u98 Z2151 98),Z3542,Z4158⟩⟩,⟨⟨Z249,(R u82 Z1329 82),Z2453,Z3826⟩,⟨(R u27 (R u15 Z531 15) 27),(R (R (R Z1793 u97 97) u107 107) u115 115),Z2783,(R Z3950 u107 107)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2013,(R (R Z3229 u94 94) u128 128),(R Z4103 u107 107)⟩,⟨(R u18 Z1087 18),Z2228,Z3595,(R u18 Z1087 18)⟩⟩,⟨⟨(R u15 Z317 15),Z1455,Z2513,Z3868⟩,⟨Z643,Z1852,(R Z2883 u55 55),(R Z3995 u107 107)⟩,⟨(R u27 Z934 27),Z2043,Z3337,(R Z4120 u107 107)⟩,⟨(R Z1176 u95 95),(R Z2302 u61 61),Z3670,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 Z1222 96),Z2356,Z3745⟩,⟨Z399,(R u96 (R (R Z1653 u94 94) u95 95) 96),Z2653,Z3911⟩,⟨(R u15 Z726 15),(R u34 Z1910 34),(R u124 Z3003 124),Z4024⟩,⟨(R u82 Z1012 82),Z2083,Z3493,Z4143⟩⟩,⟨⟨(R u1 Z211 1),Z1260,Z2381,Z3799⟩,⟨Z472,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2750 u119 119) u125 125),(R Z3932 u76 76)⟩,⟨Z790,Z1980,Z3192,(R Z4059 u115 115)⟩,⟨Z1063,(R u98 Z2158 98),Z3574,Z4164⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R u27 Z1363 27) u31 31) u59 59),Z2460,Z3833⟩,⟨Z585,(R u34 Z1801 34),Z2794,Z3954⟩,⟨(R u18 (R Z900 u2 2) 18),Z2020,(R u63 Z3267 63),Z4107⟩,⟨(R u82 Z1108 82),Z2241,Z3620,(R u82 Z1108 82)⟩⟩,⟨⟨Z330,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3880⟩,⟨Z663,Z1866,Z2901,Z3999⟩,⟨Z949,Z2051,Z3349,Z4125⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2325 u111 111) u125 125),Z3686,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1189,Z2330,Z3718⟩,⟨(R Z348 u79 79),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3885⟩,⟨(R Z668 u79 79),Z1880,(R (R Z2910 u119 119) u128 128),Z4008⟩,⟨(R u18 Z981 18),Z2059,Z3445,(R Z4130 u121 121)⟩⟩,⟨⟨(R u65 Z126 65),Z1227,Z2363,Z3763⟩,⟨(R u1 Z420 1),(R u34 (R u1 Z1663 1) 34),Z2692,Z3917⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 Z1932 98),(R u124 (R u123 Z3101 123) 124),Z4029⟩,⟨Z1037,Z2117,Z3521,(R Z4148 u121 121)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1290 18),(R u63 Z2396 63),Z3806⟩,⟨(R u15 Z519 15),Z1763,Z2757,(R (R Z3937 u76 76) u121 121)⟩,⟨(R u96 Z823 96),(R (R Z2005 u111 111) u119 119),(R Z3201 u61 61),(R Z4081 u107 107)⟩,⟨Z1071,(R Z2191 u59 59),Z3581,Z1071⟩⟩,⟨⟨Z306,(R u27 Z1397 27),(R (R Z2482 u111 111) u128 128),Z3841⟩,⟨(R u15 Z622 15),(R u98 Z1827 98),Z2859,Z3960⟩,⟨(R u82 Z910 82),Z2028,Z3321,Z4113⟩,⟨Z1141,Z2276,Z3639,Z1141⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1210 96),Z2341,Z3724⟩,⟨Z378,Z1508,Z2598,Z3899⟩,⟨Z695,Z1893,(R (R Z2934 u59 59) u61 61),(R Z4012 u121 121)⟩,⟨(R u82 Z998 82),Z2065,Z3463,(R Z4135 u115 115)⟩⟩,⟨⟨Z146,(R u27 Z1236 27),Z2369,Z3774⟩,⟨(R u65 Z437 65),(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),(R Z3922 u76 76)⟩,⟨(R u15 Z778 15),(R u98 Z1942 98),(R u124 Z3111 124),Z4051⟩,⟨Z1044,(R u34 Z2128 34),Z3538,(R Z4154 u115 115)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1316 82),(R u63 (R u15 Z2402 15) 63),Z3813⟩,⟨(R u27 Z528 27),Z1768,Z2779,Z3943⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2009 u111 111) u119 119),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4095⟩,⟨(R u18 Z1077 18),Z2223,Z3591,(R u18 Z1077 18)⟩⟩,⟨⟨Z310,(R u124 (R u96 Z1438 96) 124),Z2499,Z3854⟩,⟨(R u15 Z632 15),(R u98 Z1839 98),(R Z2880 u55 55),Z3986⟩,⟨Z917,Z2040,Z3328,(R Z4117 u107 107)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2297 u61 61),Z3649,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1216 96),Z2345,Z3738⟩,⟨Z388,Z1520,(R (R Z2619 u55 55) u59 59),(R Z3907 u107 107)⟩,⟨(R Z721 u94 94),(R Z1901 u97 97),Z2971,Z4020⟩,⟨(R u82 Z1008 82),Z2076,Z3488,Z4140⟩⟩,⟨⟨(R u1 Z205 1),(R u27 Z1247 27),Z2375,Z3792⟩,⟨(R u65 Z452 65),(R u98 Z1739 98),Z2736,(R (R Z3929 u76 76) u107 107)⟩,⟨(R u15 Z784 15),Z1962,Z3189,Z4056⟩,⟨Z1052,(R u98 Z2152 98),Z3543,(R Z4159 u121 121)⟩⟩,⟨⟨Z261,(R Z1337 u94 94),Z2457,Z3829⟩,⟨(R (R (R (R Z561 u76 76) u79 79) u91 91) u107 107),(R (R (R Z1796 u97 97) u107 107) u115 115),Z2787,Z3951⟩,⟨(R u82 (R u65 Z864 65) 82),Z2015,(R u63 Z3235 63),Z4104⟩,⟨(R u18 Z1089 18),Z2230,Z3596,(R u18 Z1089 18)⟩⟩,⟨⟨(R u15 Z318 15),Z1464,(R (R Z2537 u97 97) u115 115),Z3873⟩,⟨Z651,Z1854,(R Z2884 u55 55),(R Z3996 u107 107)⟩,⟨(R u27 Z935 27),Z2045,Z3339,(R (R Z4121 u107 107) u121 121)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2311,Z3682,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u96 Z1223 96),Z2357,Z3749⟩,⟨Z402,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z2654,(R Z3912 u115 115)⟩,⟨(R u15 Z735 15),(R u34 Z1911 34),(R u124 Z3004 124),Z4025⟩,⟨Z1023,Z2086,Z3495,Z4144⟩⟩,⟨⟨(R u1 Z212 1),Z1267,(R u63 Z2385 63),Z3800⟩,⟨(R (R Z506 u66 66) u76 76),Z1746,(R (R Z2752 u119 119) u125 125),(R Z3933 u76 76)⟩,⟨Z795,(R Z1982 u55 55),Z3197,Z4060⟩,⟨Z1064,(R u98 Z2160 98),Z3575,(R Z4166 u121 121)⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R u27 Z1364 27) u31 31) u59 59),Z2472,Z3835⟩,⟨Z618,(R u34 Z1802 34),Z2799,(R Z3955 u115 115)⟩,⟨(R u82 Z903 82),Z2021,(R u63 Z3272 63),(R Z4108 u115 115)⟩,⟨(R u82 Z1109 82),(R Z2244 u60 60),Z3632,(R u82 Z1109 82)⟩⟩,⟨⟨Z336,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3881⟩,⟨Z664,Z1867,Z2904,Z4000⟩,⟨(R (R Z965 u91 91) u115 115),Z2052,Z3366,Z4126⟩,⟨Z1182,(R (R Z2326 u111 111) u125 125),Z3688,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1192,Z2331,Z3719⟩,⟨(R Z350 u79 79),(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3886⟩,⟨Z671,Z1881,Z2922,Z4009⟩,⟨(R u18 Z983 18),Z2060,Z3452,Z4132⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1228 96),Z2365,Z3764⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1666 1) 34),(R Z2696 u115 115),(R Z3918 u76 76)⟩,⟨(R (R u15 Z749 15) u31 31),(R u98 Z1936 98),(R u124 (R u123 Z3105 123) 124),Z4030⟩,⟨Z1038,(R u34 Z2119 34),Z3524,Z4151⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1297 18),(R u63 (R u15 Z2398 15) 63),Z3808⟩,⟨(R u27 Z522 27),Z1764,Z2762,(R Z3939 u76 76)⟩,⟨(R (R Z825 u76 76) u79 79),(R Z2006 u111 111),(R Z3202 u61 61),Z4083⟩,⟨Z1072,(R Z2193 u59 59),Z3582,Z1072⟩⟩,⟨⟨Z307,(R u27 Z1402 27),(R (R Z2484 u111 111) u128 128),Z3842⟩,⟨Z628,(R u98 Z1828 98),Z2870,Z3981⟩,⟨(R u82 Z912 82),Z2030,Z3323,(R Z4114 u107 107)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2283,Z3641,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1211,Z2342,Z3729⟩,⟨Z379,Z1509,Z2610,Z3900⟩,⟨Z701,Z1894,(R (R Z2935 u59 59) u61 61),Z4015⟩,⟨(R u82 Z999 82),Z2067,Z3464,Z4136⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u27 Z1239 27),Z2370,Z3784⟩,⟨(R u65 Z440 65),(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),(R Z3924 u76 76)⟩,⟨(R u15 Z779 15),(R u98 Z1943 98),(R u124 Z3113 124),Z4053⟩,⟨Z1046,(R u98 Z2145 98),Z3539,(R (R Z4155 u115 115) u121 121)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1323 82),Z2435,Z3817⟩,⟨(R u27 (R u15 Z529 15) 27),Z1769,Z2781,Z3945⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2010 u111 111) u119 119),(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z4097 u121 121)⟩,⟨(R u18 Z1081 18),Z2224,Z3593,(R u18 Z1081 18)⟩⟩,⟨⟨(R u15 Z314 15),Z1447,Z2511,Z3861⟩,⟨(R u15 Z633 15),(R u98 Z1841 98),(R Z2881 u55 55),Z3993⟩,⟨(R u27 Z922 27),Z2041,Z3333,(R (R Z4118 u107 107) u115 115)⟩,⟨Z1158,(R Z2299 u61 61),Z3651,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1217 96),Z2349,Z3739⟩,⟨Z395,(R Z1521 u32 32),(R (R Z2620 u55 55) u59 59),Z3908⟩,⟨(R Z722 u94 94),(R Z1903 u97 97),Z2972,Z4022⟩,⟨(R u82 Z1009 82),Z2077,Z3489,(R Z4141 u115 115)⟩⟩,⟨⟨(R u1 Z206 1),(R u27 Z1248 27),Z2377,Z3793⟩,⟨Z460,(R u98 Z1740 98),(R (R Z2747 u119 119) u125 125),(R Z3930 u76 76)⟩,⟨(R u15 Z786 15),Z1965,Z3190,Z4057⟩,⟨Z1053,(R u98 Z2154 98),Z3545,Z4161⟩⟩,⟨⟨Z287,(R u27 Z1343 27),Z2458,Z3830⟩,⟨(R (R (R (R Z563 u76 76) u79 79) u91 91) u107 107),Z1799,Z2788,Z3952⟩,⟨(R u82 (R u65 Z866 65) 82),Z2016,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4105⟩,⟨Z1100,Z2232,Z3601,Z1100⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1469 u31 31) u61 61),(R (R (R Z2538 u97 97) u115 115) u121 121),Z3874⟩,⟨Z653,Z1855,Z2897,Z3997⟩,⟨(R u27 Z937 27),Z2046,Z3341,(R Z4123 u107 107)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2320,Z3683,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1224,Z2358,Z3756⟩,⟨Z403,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R Z2673 u60 60),Z3913⟩,⟨(R (R u15 Z745 15) u31 31),(R u34 Z1916 34),(R u124 Z3007 124),Z4026⟩,⟨Z1025,Z2089,Z3496,Z4145⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1283 u91 91) u121 121),(R u63 Z2390 63),Z3801⟩,⟨(R (R Z507 u66 66) u76 76),Z1752,Z2753,(R (R Z3934 u76 76) u115 115)⟩,⟨(R u96 Z817 96),(R Z1983 u55 55),(R Z3198 u61 61),Z4061⟩,⟨Z1065,(R u98 Z2161 98),Z3577,Z1065⟩⟩,⟨⟨Z300,(R (R (R u27 Z1366 27) u31 31) u59 59),Z2474,Z3837⟩,⟨(R u15 Z619 15),(R u34 Z1810 34),Z2802,Z3956⟩,⟨(R u82 Z906 82),Z2025,Z3317,Z4109⟩,⟨(R u82 Z1115 82),(R u124 Z2261 124),Z3633,(R u82 Z1115 82)⟩⟩,⟨⟨Z342,Z1490,(R u34 (R u18 Z2560 18) 34),Z3882⟩,⟨(R Z665 u79 79),Z1868,(R (R Z2906 u119 119) u128 128),(R Z4005 u115 115)⟩,⟨(R (R Z967 u91 91) u115 115),Z2054,Z3385,(R Z4127 u115 115)⟩,⟨Z1185,(R Z2327 u125 125),Z3703,Z1185⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1198,Z2332,Z3721⟩,⟨(R Z351 u79 79),Z1506,(R u98 (R u82 Z2587 82) 98),(R Z3895 u76 76)⟩,⟨Z693,Z1886,Z2932,Z4010⟩,⟨(R u18 Z985 18),Z2063,Z3460,Z4133⟩⟩,⟨⟨(R u65 Z130 65),Z1231,Z2367,Z3765⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1668 1) 34),Z2700,(R Z3920 u76 76)⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1937 98),(R u124 (R u123 Z3106 123) 124),(R Z4031 u121 121)⟩,⟨Z1039,(R u34 Z2122 34),Z3525,Z4152⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1299 18),(R u63 Z2399 63),Z3809⟩,⟨(R u27 (R u15 Z524 15) 27),Z1765,Z2768,Z3941⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2007 u119 119),Z3220,Z4085⟩,⟨Z1074,(R Z2195 u59 59),Z3585,Z1074⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1420 u32 32) u60 60),(R (R Z2485 u111 111) u128 128),Z3848⟩,⟨(R u15 Z630 15),(R u98 Z1836 98),Z2871,Z3982⟩,⟨(R u82 Z914 82),Z2031,Z3325,(R Z4115 u107 107)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2285,Z3642,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1212,Z2343,Z3735⟩,⟨Z381,Z1510,(R (R Z2615 u55 55) u59 59),Z3902⟩,⟨Z712,Z1898,(R (R Z2938 u59 59) u61 61),Z4016⟩,⟨(R u82 Z1000 82),Z2070,Z3465,Z4137⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),Z1242,Z2371,Z3787⟩,⟨(R u65 Z449 65),(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),(R Z3926 u76 76)⟩,⟨(R u15 Z781 15),(R u98 Z1948 98),(R (R u124 Z3123 124) u128 128),(R Z4054 u107 107)⟩,⟨Z1048,(R u98 Z2148 98),Z3540,(R Z4157 u115 115)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1328 82),Z2446,Z3823⟩,⟨(R u15 Z530 15),Z1779,Z2782,Z3949⟩,⟨(R u82 (R u65 Z859 65) 82),Z2011,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4101⟩,⟨(R u18 Z1083 18),Z2227,Z3594,(R u18 Z1083 18)⟩⟩,⟨⟨(R u15 Z315 15),Z1453,Z2512,Z3866⟩,⟨(R u15 Z634 15),Z1850,(R Z2882 u55 55),Z3994⟩,⟨(R u27 Z926 27),Z2042,Z3335,(R Z4119 u107 107)⟩,⟨Z1167,(R Z2300 u61 61),Z3661,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1218,Z2354,Z3741⟩,⟨Z396,(R u96 Z1649 96),Z2647,Z3909⟩,⟨(R Z723 u94 94),Z1905,(R Z2991 u60 60),(R Z4023 u107 107)⟩,⟨(R u82 Z1011 82),Z2080,Z3491,(R Z4142 u115 115)⟩⟩,⟨⟨(R u1 Z207 1),(R u27 Z1251 27),Z2380,Z3794⟩,⟨Z471,(R u98 Z1742 98),(R (R Z2748 u119 119) u125 125),(R Z3931 u76 76)⟩,⟨Z788,(R Z1979 u55 55),Z3191,Z4058⟩,⟨Z1058,(R u98 Z2157 98),Z3560,(R Z4162 u121 121)⟩⟩,⟨⟨(R Z295 u66 66),(R u27 Z1355 27),Z2459,Z3832⟩,⟨Z575,(R u34 Z1800 34),Z2793,Z3953⟩,⟨(R u18 Z894 18),Z2019,(R u63 Z3266 63),Z4106⟩,⟨(R u82 Z1103 82),Z2236,Z3613,(R u82 Z1103 82)⟩⟩,⟨⟨Z323,(R (R Z1470 u31 31) u61 61),Z2541,Z3875⟩,⟨Z654,Z1860,Z2898,Z3998⟩,⟨Z940,Z2047,Z3343,Z4124⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2323 u111 111) u125 125),Z3684,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z113,(R u96 Z1225 96),Z2359,Z3758⟩,⟨Z405,(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R u124 Z2690 124),Z3914⟩,⟨(R u15 Z746 15),(R u34 Z1917 34),(R Z3016 u121 121),Z4027⟩,⟨Z1027,Z2097,Z3505,Z4146⟩⟩,⟨⟨Z218,(R (R Z1285 u91 91) u121 121),(R u63 (R u15 Z2392 15) 63),Z3803⟩,⟨(R u27 Z515 27),Z1753,Z2755,(R Z3935 u76 76)⟩,⟨Z818,(R Z1984 u55 55),(R Z3199 u61 61),(R Z4062 u121 121)⟩,⟨Z1069,Z2166,Z3578,Z1069⟩⟩,⟨⟨(R u15 Z302 15),(R (R (R u27 Z1367 27) u31 31) u59 59),Z2476,Z3839⟩,⟨(R u15 Z620 15),(R u34 Z1813 34),Z2804,Z3957⟩,⟨(R u82 Z907 82),Z2026,Z3318,Z4110⟩,⟨(R Z1126 u94 94),(R u124 Z2266 124),Z3635,(R Z1126 u94 94)⟩⟩,⟨⟨Z345,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3883⟩,⟨(R Z666 u79 79),Z1872,(R (R Z2907 u119 119) u128 128),(R Z4006 u115 115)⟩,⟨(R u18 Z972 18),Z2055,Z3395,Z4128⟩,⟨Z1186,(R (R Z2328 u111 111) u125 125),Z3706,Z1186⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
