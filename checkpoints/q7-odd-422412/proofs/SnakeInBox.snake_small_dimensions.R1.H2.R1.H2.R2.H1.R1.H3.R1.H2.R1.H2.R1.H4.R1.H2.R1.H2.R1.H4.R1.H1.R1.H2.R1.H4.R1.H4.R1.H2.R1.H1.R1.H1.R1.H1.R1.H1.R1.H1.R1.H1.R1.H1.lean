import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2441957 : Store4 := (node (node (node (node (node (lf 2113554) (lf 1466419) (lf 16443416787) (lf 2072701)) (node (lf 86321931657363) (lf 66524279119897) (lf 999920078253801626) (lf 3424567)) (node (lf 120409073868939) (lf 139100906021021) (lf 136905372803241) (lf 3309941)) (node (lf 15637815465) (lf 6107537483) (lf 1085498367919587504) (lf 133053792796736))) (node (node (lf 13490135177) (lf 133603213631667) (lf 122610110881943) (lf 3129472)) (node (lf 100615582834835) (lf 106115288604825) (lf 139103053652125) (lf 3547567)) (node (lf 8117288054694580748428) (lf 11806208974138999439392) (lf 130307900334251) (lf 3473791)) (node (lf 15771984011) (lf 14832738507) (lf 133605898215603) (lf 1917034))) (node (node (lf 13758603405) (lf 16443154611) (lf 48934106505241) (lf 3449251)) (node (lf 84628054252200188107210772) (lf 1414163272302936090) (lf 1892455) (lf 3211609)) (node (lf 12953329821) (lf 1745097) (lf 13429734148749316948012) (lf 119857237147676)) (node (lf 15906349229) (lf 7583965261) (lf 13724936101522781667380) (lf 136355683172466))) (node (node (lf 3422773267) (lf 100617327796375) (lf 50033349713947) (lf 3178789)) (node (lf 7969822186296669536392) (lf 68723570860085) (lf 1908841) (lf 3342697)) (node (lf 12282290311) (lf 5973352521) (lf 1135039063399170220) (lf 138550679928886)) (node (lf 12953460909) (lf 133605361361107) (lf 66528306077753) (lf 12953460909)))) (node (node (node (lf 9799024774) (lf 32439284424723) (lf 14832803989) (lf 14020102025498824769596)) (node (lf 954862087250813074) (lf 106115288719541) (lf 68725718605909) (lf 3359035)) (node (lf 981886983818403978) (lf 139101174472877) (lf 1080992019110232232) (lf 3424633)) (node (lf 8560118009301034123400) (lf 120410282221707) (lf 1990771) (lf 126458199326806))) (node (node (lf 11476770955) (lf 1089973376620331187) (lf 118211661586583) (lf 8658067569)) (node (lf 118209782161559) (lf 7084382990303170461848) (lf 1135028616763637916) (lf 3293509)) (node (lf 8117414157133615890572) (lf 11806492703664302850080) (lf 1071986469458690218) (lf 100065759117336)) (node (lf 3288703019) (lf 15906513101) (lf 1099011914909499570) (lf 2064508))) (node (node (lf 14027202701) (lf 12685058197) (lf 12691760790363645214744) (lf 3383707)) (node (lf 119307280507029) (lf 103916399583387) (lf 1612345298024710182) (lf 3490139)) (node (lf 1417385) (lf 5839069255) (lf 132507057873069) (lf 131951865233436)) (node (lf 16040468651) (lf 131955422757064) (lf 136905641320629) (lf 16040468651))) (node (node (lf 12013707411) (lf 101167352037526) (lf 1558295504352788506) (lf 3309861)) (node (lf 3959660571) (lf 68723839311925) (lf 66527500755017) (lf 3178861)) (node (lf 1035927981128999046) (lf 14027399367) (lf 16040943847) (lf 1523770)) (node (lf 1450153) (lf 133605361344659) (lf 13872528070710125199416) (lf 1450153)))) (node (node (node (lf 13355901063) (lf 11289920815357093109778) (lf 48934106587159) (lf 139104664395965)) (node (lf 1677910035) (lf 106115288719513) (lf 12839352759550854397980) (lf 3506491)) (node (lf 121506840682651) (lf 7084401006900703232156) (lf 59930564976683) (lf 3375485)) (node (lf 163834346438699) (lf 119860459298954) (lf 63228563054643) (lf 138552827412566))) (node (node (lf 13624500363) (lf 3825639475) (lf 999917878962176150) (lf 8657969217)) (node (lf 963853893275631750) (lf 1531963) (lf 1859683) (lf 3162451)) (node (lf 157232310468630) (lf 106115288670369) (lf 1941613) (lf 1245208)) (node (lf 7315267629) (lf 15906480269) (lf 68727597867123) (lf 136354877866086))) (node (node (lf 114361021595784) (lf 31339772796967) (lf 119311441666201) (lf 3490073)) (node (lf 119307280507017) (lf 103366643826842) (lf 128108608413863) (lf 3514795)) (node (lf 1368103) (lf 118210990497927) (lf 139104396091597) (lf 102266795671606)) (node (lf 130853696258214) (lf 63228026200147) (lf 139104933028021) (lf 130853696258214))) (node (node (lf 14161207443) (lf 66524279136309) (lf 121510733439179) (lf 3244331)) (node (lf 6107127827) (lf 106115557187765) (lf 13282196226605859799080) (lf 3457393)) (node (lf 3825606697) (lf 14564335817) (lf 13577380161132188991568) (lf 133053390143546)) (node (lf 1974449) (lf 5973385299) (lf 136905641238713) (lf 1974449)))) (node (node (node (lf 10268778631) (lf 102816485367955) (lf 1540278906820018198) (lf 139104597278908)) (node (lf 3691175955) (lf 136901614297241) (lf 139103053766861) (lf 3408193)) (node (lf 121508719763613) (lf 1581121) (lf 1630361895557480490) (lf 3359103)) (node (lf 102815948431499) (lf 6241755211) (lf 1666395090623021106) (lf 131956025983066))) (node (node (lf 13758472331) (lf 7852236853) (lf 1777753) (lf 3260675)) (node (lf 1253401) (lf 32439015923739) (lf 133606435250403) (lf 3359063)) (node (lf 4362346521) (lf 106115489988768) (lf 68726792478797) (lf 138548666662936)) (node (lf 15906218155) (lf 663623) (lf 68727329415221) (lf 138554169589866))) (node (node (lf 1204243) (lf 1396146674501730326) (lf 977398781112287384) (lf 3408159)) (node (lf 119309428007049) (lf 35738222026805) (lf 1071984270166999206) (lf 3342691)) (node (lf 11342766215) (lf 126457260597382) (lf 1135039063399416012) (lf 1490998)) (node (lf 1450033) (lf 12470512451469814947858) (lf 1135041812513849524) (lf 1450033))) (node (node (lf 7748434236364146507923) (lf 66524279136297) (lf 122610245001371) (lf 3277107)) (node (lf 102814874558603) (lf 103916399665309) (lf 136904835915977) (lf 3473779)) (node (lf 11342766217) (lf 14564270217) (lf 132507192074449) (lf 1572928)) (node (lf 12953460905) (lf 7852466261) (lf 136905573990584) (lf 12953460905))))) (node (node (node (node (lf 1138823) (lf 32439284441139) (lf 14832836821) (lf 68727329366109)) (node (lf 117108257235091) (lf 35737953443865) (lf 990912328639266970) (lf 3473719)) (node (lf 837755303000948874) (lf 106115557138589) (lf 132506789159081) (lf 3342709)) (node (lf 12416524425) (lf 7181279307) (lf 1085498367919390896) (lf 136352327729216))) (node (node (lf 13490266249) (lf 133602945163411) (lf 119311441649815) (lf 1958111)) (node (lf 118207768879251) (lf 136902151184553) (lf 1135028616763703500) (lf 3178821)) (node (lf 8117414157133615939732) (lf 11806492703664571351088) (lf 130307900137643) (lf 3506559)) (node (lf 129205167022219) (lf 15906480331) (lf 134156727894226) (lf 1966192))) (node (node (lf 112711552966797) (lf 12685090997) (lf 66526426882073) (lf 3482023)) (node (lf 84628054252200188107210760) (lf 1414162721943142426) (lf 1612345848116297798) (lf 3359067)) (node (lf 12953329817) (lf 1745101) (lf 13429788191944845393964) (lf 1277980)) (node (lf 15906218125) (lf 7583965257) (lf 13724936103172250435636) (lf 138554706460786))) (node (node (lf 5570256915) (lf 828762948696850582) (lf 1558296054712647754) (lf 3195173)) (node (lf 7969822190145161576584) (lf 68723570860077) (lf 66528037642343) (lf 3391851)) (node (lf 15503646887) (lf 7047094345) (lf 16175194347) (lf 105565599039546)) (node (lf 1450157) (lf 133605361377491) (lf 66528305946681) (lf 1450157)))) (node (node (node (lf 11208302727) (lf 63225878470707) (lf 16443416725) (lf 14020102025498287898684)) (node (lf 954862087519248530) (lf 101717107974297) (lf 68725718605901) (lf 3391803)) (node (lf 981886983751221386) (lf 139101174472861) (lf 1117020816129196200) (lf 3449251)) (node (lf 1400875) (lf 129206375243915) (lf 64329148555347) (lf 131955757547606))) (node (node (lf 13624254603) (lf 1089971177462849682) (lf 122609976533143) (lf 8658067521)) (node (lf 118209782145171) (lf 9150449853405433594024) (lf 1135028616360984732) (lf 3342661)) (node (lf 270363) (lf 106115557171377) (lf 1071986469458493610) (lf 102264782405656)) (node (lf 4094009387) (lf 14027432077) (lf 1099011914909499570) (lf 128658296356966))) (node (node (lf 14027202697) (lf 16443220149) (lf 136903762043093) (lf 3211529)) (node (lf 101715631349911) (lf 102816351084699) (lf 131407277777123) (lf 3539291)) (node (lf 1482921) (lf 6912811079) (lf 139104127639757) (lf 133051376877596)) (node (lf 16040468647) (lf 1728595) (lf 139104664576213) (lf 16040468647))) (node (node (lf 14161191059) (lf 100617260679318) (lf 122610379350227) (lf 3326245)) (node (lf 6107144219) (lf 35738221912093) (lf 66527500754985) (lf 3244397)) (node (lf 1384489) (lf 14564270279) (lf 1958123) (lf 126456320278586)) (node (lf 16174686377) (lf 1089990970954121427) (lf 13872528070710125068344) (lf 16174686377)))) (node (node (node (lf 13356032135) (lf 102816619602099) (lf 1540279456911474758) (lf 139104127525053)) (node (lf 3691192343) (lf 136902151184567) (lf 12839492372788570325020) (lf 3522875)) (node (lf 103914386186389) (lf 9298023808194401697964) (lf 1630362445917470794) (lf 3391869)) (node (lf 12550774955) (lf 128656552321162) (lf 1666395641519816786) (lf 1785946))) (node (node (lf 909820593553113227) (lf 3825639445) (lf 972895731106496662) (lf 3162371)) (node (lf 963870386017198226) (lf 33539064487979) (lf 63229100089443) (lf 3277139)) (node (lf 1318945) (lf 869298094524989600) (lf 68727060930667) (lf 126454038577176)) (node (lf 11879686315) (lf 8707854109071898132620) (lf 66528306159701) (lf 138553901154406))) (node (node (lf 114361021759628) (lf 31339772796951) (lf 136903762043033) (lf 3375389)) (node (lf 119309428007063) (lf 103366643761306) (lf 131407143526599) (lf 3162467)) (node (lf 56628540153895) (lf 127008023044231) (lf 139104396091565) (lf 105565330604086)) (node (lf 15973351594) (lf 63228026216531) (lf 136905641074869) (lf 15973351594))) (node (node (lf 12013756563) (lf 35737953558569) (lf 121510733439131) (lf 3309867)) (node (lf 6107389979) (lf 106115557187757) (lf 136905372803303) (lf 3482023)) (node (lf 3288670217) (lf 15638077641) (lf 13577380161132188991536) (lf 136351925076026)) (node (lf 12953460909) (lf 6241820755) (lf 136904835801273) (lf 12953460909)))) (node (node (node (lf 92919001325703) (lf 133603213615283) (lf 122610110882003) (lf 139104060407996)) (node (lf 5838659603) (lf 106115288703129) (lf 121510733389981) (lf 3440961)) (node (lf 103914386137229) (lf 35738222010417) (lf 131407546245323) (lf 3383707)) (node (lf 129205167038635) (lf 6241787981) (lf 134706483716307) (lf 136354072559706))) (node (node (lf 95118293049483) (lf 12416622771) (lf 66526426882133) (lf 3293443)) (node (lf 31337759285257) (lf 11584825526706189451290) (lf 15705358563) (lf 3424599)) (node (lf 35736342732825) (lf 106115221553312) (lf 68726792478765) (lf 100066027552796)) (node (lf 12685025453) (lf 614471) (lf 68727597867093) (lf 133057014022256))) (node (node (lf 1812111379) (lf 1396146124410372118) (lf 1117012018828214424) (lf 3440927)) (node (lf 6789122479188201341064) (lf 35738222026797) (lf 1044962122311188646) (lf 3424615)) (node (lf 15503532199) (lf 126458200121478) (lf 1135039063399415980) (lf 126456051843126)) (node (lf 62126769446957) (lf 12470512453668838203410) (lf 1135043461982617780) (lf 62126769446957))) (node (node (lf 29139004497941) (lf 66524279136281) (lf 999920078253867210) (lf 3309875)) (node (lf 120407060603019) (lf 139100906021045) (lf 136904835915945) (lf 3539315)) (node (lf 15637749927) (lf 15638012041) (lf 132507057856721) (lf 126456722931776)) (node (lf 132504104607913) (lf 7852499029) (lf 1121530463204868280) (lf 132504104607913))))) (node (node (node (node (lf 1204359) (lf 63225610018867) (lf 16443449557) (lf 14020102025498824900700)) (node (lf 99516339658901) (lf 66524816023593) (lf 999919527894007962) (lf 3506487)) (node (lf 981870491076804746) (lf 139101174472885) (lf 136904835670185) (lf 3252619)) (node (lf 15637881001) (lf 7181393995) (lf 1085498367650955440) (lf 138551351017536))) (node (node (lf 900812294652502150) (lf 133603213598867) (lf 122609976631495) (lf 1949918)) (node (lf 100615582834823) (lf 136902151184537) (lf 995415378645057692) (lf 3195205)) (node (lf 8117414157133615939724) (lf 11806492703664571351072) (lf 129207851638955) (lf 3539327)) (node (lf 1053944578930204810) (lf 13758980237) (lf 134156727894194) (lf 1982578))) (node (node (lf 918828892453707914) (lf 12416622741) (lf 66526426865689) (lf 3514795)) (node (lf 84122774184073) (lf 103916399648939) (lf 1612345848116297766) (lf 3391835)) (node (lf 105563922071704) (lf 14228750536) (lf 139104396091627) (lf 126454307012636)) (node (lf 8707709976289488486540) (lf 16174948557) (lf 139104933028083) (lf 138555109113976))) (node (node (lf 5570453523) (lf 101167352135846) (lf 1558296054712647706) (lf 3227941)) (node (lf 7969822190145161560200) (lf 68723570860061) (lf 62129454243913) (lf 3457387)) (node (lf 15503515783) (lf 7047159881) (lf 16175194343) (lf 117660227125306)) (node (lf 16174686381) (lf 120410953375891) (lf 70926621024313) (lf 16174686381)))) (node (node (node (lf 13355786375) (lf 63225878437907) (lf 9003002018649834406036) (lf 139104664527069)) (node (lf 954862087519273109) (lf 136901614297269) (lf 68725718605853) (lf 3440955)) (node (lf 1286173) (lf 139100905971869) (lf 1117024664621220008) (lf 3187075)) (node (lf 58827831877675) (lf 129207314768011) (lf 64329148555315) (lf 133055269191766))) (node (node (lf 11476885643) (lf 1089973376486105234) (lf 999917878962176198) (lf 8658034801)) (node (lf 118209782145159) (lf 9150418326558640242840) (lf 14967070935) (lf 3375433)) (node (lf 270359) (lf 106115557171361) (lf 1062978719843958954) (lf 105563317338136)) (node (lf 7315234859) (lf 15906611405) (lf 133605831098546) (lf 131956831289446))) (node (node (lf 96767761809544) (lf 16443154581) (lf 119311441764505) (lf 3277077)) (node (lf 119307817394327) (lf 846779546229620890) (lf 128108608643271) (lf 3244381)) (node (lf 1482925) (lf 6912925767) (lf 139104127639725) (lf 136349911810076)) (node (lf 16040419495) (lf 50033618231379) (lf 139104664576181) (lf 16040419495))) (node (node (lf 10403111059) (lf 1515577) (lf 122610379350219) (lf 3309863)) (node (lf 50031738724379) (lf 68723839311901) (lf 66528037642313) (lf 3285391)) (node (lf 3288670247) (lf 15638012103) (lf 1958119) (lf 128655343566906)) (node (lf 1581233) (lf 981902380739747986) (lf 13872528070709319761976) (lf 1581233)))) (node (node (node (lf 891803995751907463) (lf 100617462112403) (lf 1540279456911474710) (lf 139104597410012)) (node (lf 5838675991) (lf 101717107875993) (lf 139103053766869) (lf 3350935)) (node (lf 103914386186381) (lf 9298010295745849426076) (lf 1630362445917470762) (lf 3416479)) (node (lf 11611234443) (lf 128657491845258) (lf 1666395641519816754) (lf 126458467762266))) (node (node (lf 10537246859) (lf 7852204085) (lf 999917878962077846) (lf 3187075)) (node (lf 963870386017198214) (lf 33539064487963) (lf 194621209362531) (lf 3293523)) (node (lf 2214830105) (lf 106115490054320) (lf 62129722712141) (lf 131951596797976)) (node (lf 12684992683) (lf 5436432455) (lf 66528306159669) (lf 131957099724906))) (node (node (lf 114361021759624) (lf 1396146674501828646) (lf 136903762026649) (lf 3391773)) (node (lf 119307280490633) (lf 102816283967642) (lf 127008828350631) (lf 3260771)) (node (lf 161635054714919) (lf 126458200129735) (lf 132507057627309) (lf 117659958689846)) (node (lf 15973351590) (lf 50033618214931) (lf 1135043461982863540) (lf 15973351590))) (node (node (lf 14161240211) (lf 35737953558553) (lf 122610245066955) (lf 3211569)) (node (lf 102814874558611) (lf 106115557187741) (lf 132506789404873) (lf 3391859)) (node (lf 11879653543) (lf 14027399305) (lf 13577380161132188794928) (lf 138550948364346)) (node (lf 132504104607917) (lf 7852433491) (lf 136905574121688) (lf 132504104607917)))) (node (node (node (lf 110511187370119) (lf 133602810945683) (lf 119311441748119) (lf 1139544861982818492)) (node (lf 5838921751) (lf 136902151184565) (lf 139103053766813) (lf 3506497)) (node (lf 121508719730837) (lf 35738222010401) (lf 131407546245291) (lf 3408255)) (node (lf 12550758539) (lf 7315628109) (lf 134706483716275) (lf 138553095848026))) (node (node (lf 112710479093899) (lf 12685058227) (lf 48934106603545) (lf 3326211)) (node (lf 48932092911641) (lf 1414163272303001642) (lf 16242229475) (lf 3490135)) (node (lf 10805813401) (lf 178126521466952) (lf 68727060930637) (lf 102265050841116)) (node (lf 15906250925) (lf 183623811153990) (lf 68727597867061) (lf 136355548954736))) (node (node (lf 3422740499) (lf 101717107957927) (lf 1794139) (lf 3490079)) (node (lf 7969714099905612644488) (lf 35738222026781) (lf 1071984270166769830) (lf 3457383)) (node (lf 100616656707719) (lf 5973286983) (lf 1080994218401956012) (lf 128655075131446)) (node (lf 62126769446953) (lf 133605092925651) (lf 2039929) (lf 62126769446953))) (node (node (lf 46731190542357) (lf 35737953542169) (lf 8191345281055680184474) (lf 3359031)) (node (lf 120409073885339) (lf 103916399599773) (lf 128108608430249) (lf 3228021)) (node (lf 12416589993) (lf 8560262142083443769480) (lf 132506789224625) (lf 128655746220096)) (node (lf 16174686377) (lf 14564368595) (lf 136904768684216) (lf 16174686377))))) (node (node (node (node (lf 1204363) (lf 63225878454323) (lf 16443482325) (lf 14020102025498824900668)) (node (lf 117108525703317) (lf 66524816023577) (lf 1810525) (lf 3522871)) (node (lf 981886983818403986) (lf 106115557073053) (lf 1117024664621465768) (lf 3375481)) (node (lf 15637749897) (lf 129207314784459) (lf 1085497268139327664) (lf 1753174))) (node (node (lf 10403029131) (lf 837769598330101906) (lf 122609976631447) (lf 8658067577)) (node (lf 118207768879239) (lf 136901614182553) (lf 1135028616763703452) (lf 3227973)) (node (lf 8117414155484147122316) (lf 11806492703664571285536) (lf 1071986469458690250) (lf 85772107743256)) (node (lf 1417261) (lf 14832771277) (lf 134156727763122) (lf 2031736))) (node (node (lf 11879424137) (lf 16443187381) (lf 66526426767385) (lf 3547567)) (node (lf 101715094462613) (lf 103916399648923) (lf 1612345848116068390) (lf 3473755)) (node (lf 160532187676712) (lf 1630279) (lf 132507057873101) (lf 128653330300956)) (node (lf 11879669927) (lf 16174948553) (lf 136905641320661) (lf 11879669927))) (node (node (lf 10403094675) (lf 101167352135830) (lf 1558296054712582170) (lf 3260709)) (node (lf 1269787) (lf 35738221977629) (lf 62129454243881) (lf 3539307)) (node (lf 127005875298439) (lf 99135754527527676485877768) (lf 1974511) (lf 119859250413626)) (node (lf 12953460905) (lf 133605092909203) (lf 13872528070710125199448) (lf 12953460905)))) (node (node (node (lf 11208417415) (lf 11289920813158069854226) (lf 1761367) (lf 139104664527037)) (node (lf 1237015) (lf 106115288719529) (lf 68725718556701) (lf 3473723)) (node (lf 85837127663781805736280084) (lf 139100905906333) (lf 1925227) (lf 3219847)) (node (lf 163831125213227) (lf 128657491853515) (lf 64329148424243) (lf 136353804124246))) (node (node (lf 13624369291) (lf 1482805) (lf 8191327264458147414166) (lf 8658034753)) (node (lf 819738705199775878) (lf 9150449853405299277976) (lf 14967062742) (lf 3490127)) (node (lf 221207) (lf 106115557105825) (lf 1071985919098699946) (lf 117657945423896)) (node (lf 4094042157) (lf 14832738445) (lf 2007157) (lf 133056342933606))) (node (node (lf 114359947853960) (lf 1499191) (lf 136903762043081) (lf 3211543)) (node (lf 101715094462601) (lf 103366643826858) (lf 128108608643239) (lf 3318163)) (node (lf 12081004712) (lf 127008023060679) (lf 130307900154029) (lf 138548935098396)) (node (lf 11812552870) (lf 63227757764691) (lf 139104933028053) (lf 11812552870))) (node (node (lf 12013723795) (lf 35737953558581) (lf 122610379350171) (lf 3162411)) (node (lf 3959644179) (lf 68723570745373) (lf 66528037642281) (lf 3375473)) (node (lf 3825541159) (lf 13490512009) (lf 1974385) (lf 131953878499386)) (node (lf 16174817457) (lf 1089990970819895442) (lf 136905641238745) (lf 16174817457)))) (node (node (node (lf 145140367032329) (lf 133602945179827) (lf 1540279456911376406) (lf 139104597409980)) (node (lf 47832447000599) (lf 136901614297257) (lf 121510733455517) (lf 3375425)) (node (lf 121508719730843) (lf 9298023808193998979228) (lf 1630362445917274154) (lf 3539325)) (node (lf 15772000427) (lf 1679437) (lf 1666395641519685682) (lf 128657491050586))) (node (node (lf 11610988683) (lf 4094074901) (lf 999917328870719638) (lf 3195139)) (node (lf 963870385950048390) (lf 33539064422427) (lf 194621209395299) (lf 3342675)) (node (lf 4362346525) (lf 106115490054304) (lf 62129722712109) (lf 136349643374616)) (node (lf 11611234445) (lf 663627) (lf 68727329415253) (lf 136355146301546))) (node (node (lf 936845490254872712) (lf 1396146674501828630) (lf 136903761928345) (lf 3359007)) (node (lf 119309428072601) (lf 1548349) (lf 1071984270166999238) (lf 3309923)) (node (lf 12282306727) (lf 117661167575174) (lf 139104127393965) (lf 119858981978166)) (node (lf 15973302438) (lf 63227757748243) (lf 1117027414004367540) (lf 15973302438))) (node (node (lf 14161436819) (lf 66524816023607) (lf 122610245066907) (lf 3162419)) (node (lf 120407060603027) (lf 139101174472891) (lf 132506789404841) (lf 3424627)) (node (lf 12416524455) (lf 15638143177) (lf 13577380161131920359472) (lf 119859653066816)) (node (lf 16174686381) (lf 6241853525) (lf 136905574121656) (lf 16174686381)))) (node (node (node (lf 11342651529) (lf 102816619585683) (lf 122610110881991) (lf 1139544861982818492)) (node (lf 10256777044238889312274) (lf 136901614280857) (lf 139103053717661) (lf 3522881)) (node (lf 6936696433977169445004) (lf 35737953509409) (lf 130307900334283) (lf 3441023)) (node (lf 15772115115) (lf 14027432139) (lf 134706483585203) (lf 1884262))) (node (node (lf 11611119757) (lf 12148170901) (lf 66526426882121) (lf 3350935)) (node (lf 84628054144109948558278664) (lf 1414163272303001626) (lf 16242262243) (lf 3539287)) (node (lf 106113677893785) (lf 1679561) (lf 68727060930605) (lf 105563585773596)) (node (lf 12684992653) (lf 1712209) (lf 13724918087124272185396) (lf 138554572243056))) (node (node (lf 5570224147) (lf 101717107957911) (lf 51133398278219) (lf 3522847)) (node (lf 7969822190145161576596) (lf 68723839311931) (lf 1071983720075411622) (lf 3539303)) (node (lf 127005875314855) (lf 7047028807) (lf 1135037413930401964) (lf 136351656640566)) (node (lf 1369155862660481064) (lf 118211795902611) (lf 70926621122617) (lf 1369155862660481064))) (node (node (lf 10182981059645553156114) (lf 66524816023605) (lf 999920078253867162) (lf 3408183)) (node (lf 120409073868947) (lf 139100906021037) (lf 136905372803273) (lf 3277173)) (node (lf 11879653513) (lf 1663051) (lf 1085498367919587536) (lf 131954281152576)) (node (lf 16174817457) (lf 14832804051) (lf 1121530463204868280) (lf 16174817457))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd123e3c3e30859 0x1c6c32b47c986e2 0x4c43e5c6970caf 0x1e7c27187a68f9b) (w 0x1f4638d86968f9f 0x1a7a3e9c0f30261 0x39c168469f8c8e 0x1c2638587088fab)) (q (w 0x3cc3b4469b8d36 0x1f6625c84d68faf 0x179a3edc4510689 0x1c6431047dd89c6) (w 0x1c6c38347df8c92 0x1f8e38d87188fc3 0x19a2344c71b0d11 0xcf40a386a90d9e))) (q (q (w 0x1b7632186dc8fcb 0x5dc13347e78992 0x1f8e3f187068fd3 0x1fb63ee87eb8c42) (w 0xb3a33ec7e10cf9 0x9b413347e1833e 0x1fc60bd850c8fdf 0x197a3f9c39f0f91)) (q (w 0x67c0eb47f58c8e 0x2940b082688fef 0x1fee39186208ff3 0x1ff631086470e49) (w 0x23c133465f8cbe 0x13240a8826a8fff 0x200e05384349003 0x19da402c2250011)))) (q (q (q (w 0x51c10786610e1a 0x201e16f83228cef 0x181a404c2470bb5 0x202e31385bd05c2) (w 0x10d2406c00b0049 0x1602407c36906e2 0x7940e9481183ca 0x1f5616b87d49027)) (q (w 0x185a40ac23b044d 0x1a5a40bc1b50372 0x15142bf48198d12 0x1b3438286a69037) (w 0x17f2248c491067a 0x17142d3481d88a6 0x208614d814e903f 0x1aba411c1fb0675))) (q (q (w 0x190434046af8da2 0x1c4c38a86988c83 0x209638d86c28d03 0x1964345c7150d15) (w 0x1da418087a8904f 0x20ae31587a89053 0x1882416c8250e21 0x1ff4343471f8e3e)) (q (w 0x186c0de83388ffb 0xa84410482f8612 0x1f6e22687da9043 0x41a418c16303a1) (w 0x962083c109000e 0x191434241098cfa 0x20ce32e82590d0b 0x196c35dc70b0d75))))) (q (q (q (q (w 0x1c6c35c4835882e 0x1c6e320865a8d73 0xce241bc19503a5 0x20ee184883983c2) (w 0xd1241ec16304d5 0x1c54389483f8932 0x1916322865c9083 0x1e9a32ec4530bf1)) (q (w 0x210e3ac877904ee 0x53a422c1e7029d 0xcf2423c1e703c2 0xa840a748498d46) (w 0x213618483389097 0x18fe0a3863f0cd5 0x17e2335c19d03ad 0x6cc167484f8b8a))) (q (q (w 0xb42428c2f3066a 0xb4167485385ee 0x674004485585a2 0x21660cf81d090af) (w 0xcd242dc19f0a55 0x1a2c33f485d83de 0x218612d82bf10bf 0x14a2431c5c50b49)) (q (w 0x58c0ea48658972 0x1b12434c1ef10cf 0x189c3c1486b8e2a 0x17142fa486d8c56) (w 0x18b4318878290df 0x21ce31387a690e3 0x1e9a43ac62d0f4d 0x213243bc7790c5e)))) (q (q (q (w 0x21363d4814f108e 0xc2443cc1f50671 0x102408e808a90f7 0x8f4132487d8492) (w 0x220642381cb10ff 0x211a441c1070065 0x75a43fc16310fe 0xb743a7488582c6)) (q (w 0x1f4438c488785be 0x131a38cc621064e 0x188c33547d189c6 0x222625987a08cd7) (w 0x1e4a445c23f0115 0x74a446c74301d6 0xf7c218488f833a 0xdcc2854891889a))) (q (q (w 0x752449c5830b02 0x1c8a44ac15703ce 0x21d43d147238da2 0xbc410982ce912f) (w 0xdc41bb85849133 0x190e32186f09137 0x1d0c3d4848d0f25 0x6d40e0852a913b)) (q (w 0x22861d48560913f 0x228e0a4814d0559 0x1bda452c1d903a9 0xa402646f78e16) (w 0x22a61d4855e914f 0x614455c5850b02 0x22be0c2837c915b 0x22c611d824305a1)))))) (q (q (q (q (q (w 0xc92459c19303a5 0x206415f48b58d2e 0x53a45cc325116f 0x1c3431948bb82fa) (w 0x51c0008661117b 0x1bd638a86f4917f 0x23063db82770ef9 0x2131c20104c5)) (q (w 0x96a319c6350c66 0x18d610582bd10be 0x19f612c867d0bd9 0x1cda461c1b30349) (w 0xb02462c27504ee 0xc5419a48199032 0x231e0a4814b03f6 0x1822323c6470d25))) (q (q (w 0x1a2438846938b62 0xb4017852e9193 0x23362a285289197 0x75a467c5af0c29) (w 0x1da2468c1510316 0x217c12a48d38416 0x235e2a2861491ab 0x11ec41fc495107d)) (q (w 0x3fc1f2848491b3 0x237620285d691b7 0x233e2c98531119d 0x186246fc47305a5) (w 0x1bcc37248e18b5e 0x239628c868f11c7 0x239e30d824b0c29 0x74a474c1bd03a5)))) (q (q (q (w 0x23b60da88eb8376 0x5d40e948ef8c36 0x23ce10582be91e3 0xcd2371c7150dc5) (w 0x7e402648f5851e 0x23e60f481d491ef 0x15fa47dc6470579 0x101c30d48fd89ea)) (q (w 0x1a8c38686b091ff 0x240627084c28d63 0x182a481c2f70c31 0x9ec3c149058a66) (w 0x24261f18484920f 0x1cfa36dc70b0db5 0x4242f4470b85ca 0x3c00984368213))) (q (q (w 0x243620183449217 0x15fc2c181810a15 0x24461ff8344921f 0x17d42fe82470bb1) (w 0x1dec259877c9227 0x233e4678512922b 0x142248bc23b0551 0x24662fa85f9030a)) (q (w 0x75a48dc1810bf9 0x238c28b491d8342 0xcec1218338923f 0x1924388860a9243) (w 0x445e86a28c93 0x15ac25d48bd867a 0x82445f49238ada 0x92c2ed49258406))))) (q (q (q (q (w 0x47a494c611124f 0xab201dc03b060e 0x24ae19c833702fa 0xb52496c22104d5) (w 0xbcc169492f8442 0xcec0dd83369263 0x24d616b861a9267 0x17d249bc4050c29)) (q (w 0x8c1a249398a0a 0x24ee1b583568047 0x129e25383430951 0x200a254c3e30861) (w 0x101c2d148038fb6 0x22de45b8326927b 0x24fe282844f0be9 0x25062fa81850bf1))) (q (q (w 0x250e21b836b0861 0x11fa432c56910c9 0x4c24a2c4850742 0x8842d64947812a) (w 0x252e10a82669293 0x17aa4a6c7150cb1 0x16c43f1c6210fc6 0x2546435871c929f)) (q (w 0x22f24a9c62108c6 0x12e42d149558702 0x209e41382c092af 0xe4a4acc0e9128e) (w 0x256e23f847b005e 0x257631582ed0649 0x257e120859f0bad 0x16624b0c3ad0abd)))) (q (q (q (w 0x1b0a15cc5190572 0x1032324c4630c92 0x1602214c4290846 0x14cc28946c383f6) (w 0x2596279858492c7 0x1b124b3c13f066d 0x119c3e986c5929a 0xf3445e494d81e6)) (q (w 0x1c84310496987aa 0x119a4b5c6f30e43 0x1b1a4b6c38501d6 0x146423186e50de6) (w 0x92c16746e5870a 0x3a409846f38482 0x23c647881d692df 0x169a4b8c2210b49))) (q (q (w 0x1ff412b49738402 0x95c34286bc8ffb 0x91c11d85a68d0b 0x25ce2d7897292eb) (w 0x95a4bbc65f0261 0x20d4098471b8e36 0x25e601a8032906b 0x1c544bdc71d0c41)) (q (w 0x1c8c35e497d8e26 0x25fe20b87238c42 0x18124c0c65f0fa5 0xa54134498392fa) (w 0x259a4c3c15d130b 0x1c5438e498985ea 0x1aac19e47138e26 0x1c7618589668d57))))))) (q (q (q (q (q (q (w 0x182a4c5c09d12fd 0x15ec2fa46818d02 0x1af636886bc931b 0x1c4e31087130c15) (w 0xb0c4c7c6470e49 0x1a8434349918c42 0x10b400884308d0f 0x264e0c2833a8d43)) (q (w 0x265635083590859 0x1bc24cbc2970bf9 0x25ae2b886f192d6 0x4c24ccc5630c49) (w 0x1fac2f6499b813a 0x1b4c38686a2933b 0x138c26146a3867a 0x9a24cfc4b10da7))) (q (q (w 0xa3c13249a182fa 0x269603882669347 0x17f24d3c5690c49 0x26a627d84d902ee) (w 0x26ae2e482170b49 0xd5a353c6a70679 0x26b626b84d90026 0x1fc626b87f109bd)) (q (w 0x17d24d7c24b05a1 0x171430a49b189e6 0x26d60bd85089367 0x85c2d349b78bfa) (w 0x12c426149b98b92 0x26f607984669377 0x2672354c6a90679 0x12c42d149bf84f6)))) (q (q (q (w 0x16b412085da9383 0xf142c149c38b46 0x1ac6358833c938b 0x1882364c6d10d91) (w 0x27412b498f931e 0x27262b1890e938f 0x1852206c0870819 0xc41c84495892a)) (q (w 0xafa4e5c5290a4e 0x23c219498f931e 0xb5c19a49cd868e 0x18844a88464939f) (w 0x16024e8c0ed12a3 0xd341de49d389c2 0x275e0a884c493ab 0x2766133800f04c9))) (q (q (w 0x20324edc2930bf1 0x1a4445480d82f2 0x242625689089117 0x1e8a494c4071251) (w 0x18b43ee49dd8c62 0x224605188908fbb 0x21fa4c3c0a5130d 0x18ec000487f8656)) (q (w 0x18f631e80008c77 0x231bc6370001 0x19840a340018c72 0x198633181468c73) (w 0x51a331c665028d 0x19a40a346658cce 0xcf6352833c828f 0x18821b3c6ad06cd))))) (q (q (q (q (w 0x1c5432a46218e4a 0x194636886508cab 0x18da333c70d0cdd 0x1c3c33046378e1e) (w 0xcf6387833c8cc3 0x198a334c7050df9 0x1c1435346638e0a 0x1a9637686d48cdf)) (q (w 0x1992000c6ed0001 0x1b3c35a46658dda 0x18ee367863a8d4f 0x18f2354c6cf0d51) (w 0x10044af463d8d2a 0x1ab62b5891c8d2b 0x220235ac62b100d 0x4d44ac432b8656))) (q (q (w 0x10fc21d86a88d9f 0x11a409784188da3 0x25ec38f886b0d76 0x1bb61c289d48dab) (w 0x17a237ec25f1029 0x15cc30387058636 0x1f7c32188410e0e 0xc92386c72112f6)) (q (w 0x21ac4bd470f85ba 0x1c961c289528e2b 0x1692403c3ad0b05 0x1f92440c3ed00ee) (w 0x41248ec4e909d6 0x25661688953805a 0x15d24afc7df0d2d 0x18ec33d45758de2)))) (q (q (q (w 0x2756075899a8cf7 0x16b249ec3ff1279 0x18924efc5a50802 0x7042ae49e18aca) (w 0x20b423349e38c32 0xb9424680ed0c16 0x26c62e389b093cb 0x25b24f3c3070671)) (q (w 0xf2c4e049e9891a 0x27ae03883ec9383 0xca24f6c16704d1 0x18f435b49ef92be) (w 0x27ce1e585a693e3 0xa1433b49f58402 0x27e60c687e493ef 0x186a3f7c2010fdd))) (q (q (w 0x9b44e749fb85ee 0x15d62998574939f 0x19224fec2d70671 0x1ffa324c533070a) (w 0x16bc2c947ff8402 0x14fc29e87e493ff 0x280616b83368a7f 0x280e0fa82f30671)) (q (w 0x18524f1c9e30c29 0x16bc2fc4a058b9e 0x1c62503c60904da 0xa4c2fe4a0985be) (w 0x2836125861a9417 0x10da507c24b0bad 0x283c30d4a11868e 0xe842934a0f8c2a)))))) (q (q (q (q (q (w 0x1ac635883d89427 0x285624f84a10689 0x6ec30d4a178c36 0x172c1ee840c9433) (w 0x26160af8984881b 0x1fc249bc403126d 0x1c41f74a1b884a 0x150250ec435085a)) (q (w 0x13d426b45418dd6 0xb42375c34f0aca 0x7fc19c4a1f8482 0x288e1a784d69443) (w 0x28961b683690afd 0x289e2c183730b01 0x12d41ec86a70dad 0x1f662b487d88d4f))) (q (q (w 0x15a4514c4b90a4d 0x17b411a85c09457 0x172c1ee85a2945b 0x28b651685e6945f) (w 0x1692518c0a90869 0xe641de4a338b9a 0xe8c1c94a358736 0x28e60a08338946f)) (q (w 0x28ee2a383870a4d 0x53a51ec4ad0c49 0x29c21b4a3f8606 0x290e1d2804e9483) (w 0x13a40dc5631035 0xd1c21a4a4581b2 0xe741cc8512948f 0x292e1a7842c9493)))) (q (q (q (w 0x1362526c0fb1211 0xb4a527c4df06da 0x167c1684a5185ee 0x3f41684a538c32) (w 0x28a41d089ca94ab 0x8f41154a298972 0x10b252bc2d505a6 0xddc40d4a25944a)) (q (w 0x80412b4a5986e2 0x151452c8a2494b7 0x3e41694a258ac6 0x297e040807894bb) (w 0x104a530c34d0825 0x7741914a638796 0x16f42dd853f050a 0x1582532c60b0c12))) (q (q (w 0x299e29785270336 0x14f61e0853d0ae1 0x29a61a0834f1439 0xd12535c22104c9) (w 0x642536c49b092e 0xcd20c8c6630ce2 0x6fc02946718526 0xf2c1bf88ce94df)) (q (w 0x8b2467c47f0902 0x29c613582690476 0x29ce1eb809b0831 0xd1253ac4ff0689) (w 0x288a53bc44f0896 0xdac4d64a2389f2 0x11541a249ad89ae 0xa9419d4a7988ae))))) (q (q (q (q (w 0x244e203891294f7 0x1f2620183a70f91 0x17f253ec54b0689 0xb7c1924a7f854a) (w 0x10d426882689503 0x2a1607b847e9507 0x98a543c2df064d 0xa342fb426384da)) (q (w 0xbec30c4a898ba2 0x1cc1154a8b8ba2 0x12f2546c2cf05a6 0x199c0c74a8f8ad2) (w 0x1bdc2c946678c72 0xa342fc45938e3e 0x2a4e1e584329523 0x2a5617c821305a1))) (q (q (w 0x25da54bc24b0bb1 0xc3c30d4a9981ce 0x7c0714a9b8a9a 0x2a7e099804e953b) (w 0x135a550c0111275 0xf4c5304aa3883e 0x172454847238e46 0x8840cd82ce9523)) (q (w 0x2a9e1f485ac954b 0x1862554c1f70b0d 0x14c430b4aab8382 0x2abe0498130955b) (w 0x2ac61d683a308f5 0x12d2559c4991365 0x2944f646a38d46 0x12b45588a7693db)))) (q (q (q (w 0x8841684ab587c6 0x298e53185a2956f 0x2ae62e4821b0b4d 0x2ace53b8ab51565) (w 0x129255ac03f0099 0x17144d986170602 0x2af62a986169577 0xcd2440c8810b45)) (q (w 0xc0574abf85e6 0x2b0e0c085089583 0x19d2562c5470689 0x24620efc1df0cc2) (w 0x185a330c3410b9e 0x28141a246758a9a 0x9044d74a05907e 0x2b1e5368480935f))) (q (q (w 0x1e234ac6950c39 0xd0425240838106 0x76c0ee863e9593 0x13ac0a984c49597) (w 0x2b362c7825689d7 0x15ca567c2310ced 0x17dc19a84e103b2 0x1aa438085be95a3)) (q (w 0x2b562e385a295a7 0x3fc2424ad787ba 0x24dc1a24ad987d2 0x89a49bc54514b2) (w 0x89416a4adb847a 0x24461d0891095bb 0x2a12380c6a90e01 0xff41f74a8587d2)))))))) (q (q (q (q (q (q (q (w 0x135c1bb87f095bf 0xd0c2a88a0e95c3 0x13ec15385fc95c7 0x2b9e1a1855c95cb) (w 0x17e2574c80505a1 0x174430c4aeb8ba2 0x2536049894c95db 0x2bbe30a87c90be9)) (q (w 0x17f2578c6470581 0x6f430b4af38546 0x2bde0ec833495eb 0x17dc57cc4050bb1) (w 0x2bf6076846495f7 0x2257fc8430bd1 0x14aa580c00f00e2 0x6741694b038342))) (q (q (w 0x2c1e143875e960b 0x14ba584c19f05a9 0x7b40ea4b0b8972 0x2c3e172860a961b) (w 0xb04588c18b03a5 0x13b4277853e9627 0x1a063408a86962b 0xc92543c0ef0c79)) (q (w 0xc9258bc27f05d2 0xb5258cc2d904fa 0xb4a58dc2d3047a 0x14840e94b1d81fa) (w 0x10141fe85a2963f 0x2c8e0d080329643 0x2c82592c1f103a5 0x8f430c4b278972)))) (q (q (q (w 0x2cae03286769653 0x230e0ea88c303ad 0x1362596c1f103a9 0xff44f54b2f82b6) (w 0x2cc610d82ce93d7 0x14bc29483a30721 0x1c063808a2c9667 0x7e459ac2a10675)) (q (w 0x2ce614d8336966f 0x7cc4f34b3b8606 0x2cf611282d093cf 0x4a259fc307147d) (w 0x5a2033c12500ce 0xddc1a24b4182f6 0x86c2e485a49687 0x27064e08962968b))) (q (q (w 0xb3a5a3c15b03a1 0x160a5a4c2d300e6 0xeb44874b4b8376 0x210c2298730969b) (w 0x5440eb4b4f84ea 0x244e48985f496a3 0x74a5a9c2410455 0x7944494b558372)) (q (w 0x258c3d44b578292 0x168c120822696b3 0x14ec3034b5b8b5a 0x10c41b5835896bb) (w 0x2d861f28b5f886e 0x16b25b1c1d9039d 0x9042d64b6587c6 0x16b25b3c3e30b46))))) (q (q (q (q (w 0x2da61f18b67044e 0x74a52bc19d14ad 0x58c1344b6b8ace 0x2dbe04080de96db) (w 0xafa5a7cb4f0eb1 0xeb42b048d591aa 0x185c1d684a496e3 0x14c42954b738c32)) (q (w 0x1bd42cb4b7586fe 0x2de6105825496ef 0x2dee1bb836d0869 0x158254bc611152d) (w 0x10e45234b7d8382 0x1c242d885e8948f 0x80c17082bc96ff 0x2e062ab861a85c3))) (q (q (w 0x1e5a562c89b1589 0x14cc3034b838966 0x2e1e2598594970b 0x17da5c4c5c512e1) (w 0x89a5c5c8151686 0xe8411e852d058a 0x2e362a586150c2e 0x185c23882c50a59)) (q (w 0x184c46f44718c2a 0x14bc311848091bf 0x146c23a8624971f 0x18641638b8e8a37) (w 0x11ac30c42c791be 0xb1c28e82c50c4a 0x17dc40a84710a36 0xd1453b83771102)))) (q (q (q (w 0x16942d18077171a 0x185a163cb210b8a 0x8ec0a7854d05fe 0xb1c2fc8941102a) (w 0x17142d285a300ee 0x14a41d1852e858f 0x52c0cf82268747 0x168c03b83770a12)) (q (w 0xbb43a144718b4a 0x11c42b583a28a3b 0x11c65908377068a 0x53c2a7819b0a59) (w 0xcfc1c38459054e 0x15ac312454f8476 0x299a5c6c47511bf 0xf8c2a78b8d0ad6))) (q (q (w 0x17dc40a8b21058e 0x16942d1807708e2 0x220420d88de88e3 0x11c659085a308e2) (w 0x262a2a7c0e90e85 0x1e8c3d487870c52 0x59426f83470eb2 0x11d429781a10012)) (q (w 0x269c2b4841b1102 0x16942d18077058e 0x11c62388b210872 0x141444d817d0bed) (w 0x2d140cd814f068a 0x28ec23a8b8b0a5e 0x26642b1841b1102 0x168c03b8b2108e2)))))) (q (q (q (q (q (w 0x152429444718b4a 0xbc1c84b8b8ac6 0x7042978b8d85a6 0xe8c1a283e10a52) (w 0x250411d814f0336 0x169403b85f9102a 0x22025c7c5a308e2 0x1efa28dc5a30a36)) (q (w 0xf8c5c64b918c62 0x7045c783410a36 0x66c1d1852f0a52 0x17e411d814f102a) (w 0x168c03b84711282 0xb4a238c56b0b4a 0x146e1d1852916fa 0x23ee16f88fb0c41))) (q (q (w 0x63e0c7863b0ce5 0x256a339c1b50349 0x188c4764b7d8c46 0x11cc1ff83ee971b) (w 0x2e4e0b081d6971f 0x186c30b84070bad 0x204e2b38812972b 0x2e5e0b080a504d5)) (q (w 0x2e662d289df1011 0x7425cdc56b03a5 0x23b41694b9d8ace 0xb540da82d0973f) (w 0xd5e52783569743 0x169a5d1c243059d 0x5dc0e84ba580ea 0xbfc5464ba782fa)))) (q (q (q (w 0x2eae1ff83ec9753 0x157247fc8ff0bad 0x186430b83ad0ace 0x2aac30a4bad902e) (w 0x75c0cb88c29557 0x2d5e2b38b56975f 0x15342944bb18aa6 0x2e7a5d9c56b032e)) (q (w 0x5dc0ea4b9f8326 0x2e8a5dbc17d176b 0x5dc0e74ba38476 0x23fc2ea4bb982fa) (w 0x23fe49185a48bab 0x16024f2c38513c9 0x1b6425a4bbb8a8a 0xe141de44b58c7e))) (q (q (w 0x2ef61f38b5e8db3 0x121624289450725 0x53a5dfc16104d5 0x2cca5e0c29d0546) (w 0x15a426e4bc38ad6 0x158c2b284ba978b 0x2f262e28616978f 0x13402a83ab0089)) (q (w 0x2f3617883369797 0x15723f0c21b0fc1 0x185c0cf8bcf875a 0x91c5d18bd18c32) (w 0x2f560ac81d497a7 0x1fda5e1c19f1785 0x67c29747f78ad6 0x27ce2d789f297af))))) (q (q (q (q (w 0xcea5ecc19f174d 0x2e9459e4bdb8546 0x185c5e78618974b 0xbc45e98336979f) (w 0x10c435080ae97a7 0x2f7e0b281d497bb 0x2f860f48159039d 0x12925f1c00f03a9)) (q (w 0x101c50a83a7107e 0x23ae47582ce97cb 0x26d25c5c1971715 0x17dc2fc8be786ee) (w 0x10141a089b697d3 0x12024dbcbe90bb2 0x2fb61c68beb81f6 0xb425f7c1c704c9))) (q (q (w 0x90412586f3005a 0x6e40de81d097e3 0x138c2b94bf38c46 0x2fde01080dc97eb) (w 0xcd258ec3011639 0x283446b4bf985ee 0x159447e4a0d8a8a 0x185c5f2861a91fb)) (q (w 0x13cc2b2858097cb 0x159c0da81d297f7 0x40e017810297fb 0x160c2c385650a15) (w 0x174417d861697ff 0x300e1518bf89803 0x119a602c2a30bed 0xf1c1a24c07870a)))) (q (q (q (w 0x287400283589813 0x14cc4b54c0b87de 0xc3430c496b8c52 0xddc1b587d8981b) (w 0x303e27d84d88fb3 0x13e4527825d0bf9 0x304e017810a9823 0x1440a080290089)) (q (w 0x305619f836f00aa 0x1de260bc8730f51 0xc3c30f482b9056 0xa4c1324c19942a) (w 0x12cc3f387209837 0x30760f081d28fcf 0x1cc2195c32b0c49 0x30863d38c1f8886))) (q (q (w 0x308e0f3828f0675 0x9042cf80770459 0x14242be8b6a984b 0x2d542c0457d86e6) (w 0x30843c34c2783ca 0x30ae12082649853 0x1892442c56d1109 0x15b43124c2d8396)) (q (w 0x18940e58334985f 0x10b41b689949863 0x78418483349867 0x30de4768334986b) (w 0x9a4132806f0459 0x30ee0c581ce9873 0x30f61e586c915f9 0x74a61fc19703a5))))))) (q (q (q (q (q (q (w 0x10145624c418342 0x2b162fe88ab0bee 0x604621c17b03a9 0x311e28088aa988b) (w 0x30a2557c135155d 0x53a624c4390bfa 0x392625c4bb02b6 0xd0c22c4c4d810a)) (q (w 0x10744f54c4f867e 0x2a5e2038a9693d7 0x1f1a5c7c075171d 0x158c51d47c7895a) (w 0x216e2b5885a9477 0x2cda59dc13f1675 0x307c3c34c518286 0x12562e58494983f))) (q (q (w 0x2412349c6270d25 0x15b45a349058c52 0x2eee2b18bba968f 0x10325dfc0ad177d) (w 0x189c58b440d889a 0x2d3e18c8b4e962f 0x2f4a620c56b1881 0x15ac5be4bd3829a)) (q (w 0x311e0a48c4696fb 0x253a3f6c62d0fd9 0x189c386494f8c4e 0x2cc00280b48e1b) (w 0x2d624f840c8167 0x2e92206c6290a79 0x1c52b453d844a 0x28a62b48a2894af)))) (q (q (q (w 0x23ea504c62b1411 0x189c4df48fb8c56 0x2e960dc855c937f 0x1692629c8a3157d) (w 0x29c262ac9df0bb6 0x17cc2c04c5782c2 0x19ce33981ce8be7 0x53a62cc4b30989)) (q (w 0xc1419a4c5b8382 0x22540a78c5d8512 0x3186144833498bf 0xcfc2af4c63829e) (w 0x31962b386248abf 0x754633c157029d 0x31ae0d281d298d3 0x2d7a636c15103a9))) (q (q (w 0xd6421a4c6f8796 0x58c0ab889298e3 0x31d60ea8c738ace 0x2fa22afc55f0a15) (w 0x1d42d64c7782c6 0x31ee0ca800898f3 0x143263ecc7704d1 0xce263fc4d9149e)) (q (w 0x138c3e24c8191da 0x13cc2fb4c838f66 0x321e10b84be990b 0x1582644c6ad097d) (w 0x1f02645c5290746 0x1eda646c7af09c6 0x211a647c7ab09c6 0xa240a74c918512))))) (q (q (q (q (w 0xd5e1ab84de9927 0x1e363c685b10f21 0x204a3c8c3850a31 0xdec0124c958326) (w 0x325e44a814e86f7 0x326617982f1029d 0x23d264dc06d05a1 0x2a413348f583f6)) (q (w 0x2e661108b98993b 0x2af264fc5530c35 0xb3a650c5530baa 0x9741674ca38372) (w 0xbcc0c98ca5839e 0x84c0a74ca783c2 0x2afe0f08abe9953 0x32ae3df85b10f75))) (q (q (w 0x32b63a6848d0f35 0xbc444c81c70669 0x6ae0d58666995f 0xa8c658c1e70669) (w 0x32d661784ba9967 0x2d24169802f0209 0x32e627185e8996f 0x2e6a65dc84703a5)) (q (w 0xf8c2d14b9b833e 0x32fe1f186a0997b 0x32f2660c0fd0901 0x159c5924cc38b5e) (w 0xb4c17e8ca8964b 0x2a3c2964cc585aa 0x7e46544a8f8a56 0x8841674cc783e6)))) (q (q (q (w 0x29ac00782669993 0x32a41334ccb8442 0x752666c00f02ba 0xdac4864ccf82c2) (w 0xfb2668c431086e 0x2b9c2eb4cd388e6 0x13722ebcbcf172a 0x2b9e25d892306a6)) (q (w 0x14ba66ac2470bad 0x6f45ca4cd78ad6 0x6f429445d78bae 0x55c0ea4cd99916) (w 0x157e2af88aa99b7 0x99266ec0ab04cd 0xb1419a4cdf82c6 0x189c4be869299c3))) (q (q (w 0x11944f9860899c7 0x1f7c364871113e7 0x79c5a34ce58ff6 0x17dc57c85fc99cf) (w 0x339a57cc2a309f6 0x10fc2f34ce7833e 0x33a6313853f162a 0x9ec22180970cf9)) (q (w 0x33ae10582568cfb 0x17dc602829d029d 0xa3414b814e980b 0xb4018890899db) (w 0x33c615485f899df 0x33ce14a815704d1 0x1d0210ac21504c9 0xc240a74cf581d2)))))) (q (q (q (q (q (w 0x217467cc30519ef 0x183c2b386c299f7 0x33ec42e85010bee 0x33f62e285f699f7) (w 0xd1267fc3850f25 0x3cc67a4d01878a 0xa742a9814e99eb 0xb3a681ccfb0546)) (q (w 0x158c4664d0585ee 0x341e17b8616919b 0x2af2684cbc119f5 0x7d467d85810be2) (w 0x159c6818d090612 0x274049872e99f7 0x31ae0018c6a8e5f 0x5a2681c0eb0e79))) (q (q (w 0x2543b24c6b98d6 0x2543aa4d098e56 0xcda397c72f0e52 0x334423f4755860a) (w 0x342e25683e3128a 0x34361b483710f8d 0x962687c6290e41 0x3a45574d11813a)) (q (w 0x34560ba81d69a27 0x28ca68bc19f11e1 0x4e41924d198436 0x33640e94d1b84ea) (w 0x347e1d885609a3b 0x5be0b78235028d 0x348605180a70011 0x2ba691c4fb15e5)))) (q (q (q (w 0x1c001829f051a 0x20ac2e888769a4b 0x2fc464d80089a4f 0x994133800f0496) (w 0x1e1a5f8c241048e 0x1d0a64dc4ad013a 0x127430c495d92ba 0x18c431787bc9a53)) (q (w 0x34b600382269a57 0xce2697c27713dd 0x9740e84d3183da 0x8842d34d33859e) (w 0x34de03784309a6b 0x34e60e181bd00a5 0x17a269dc4870249 0x67c58e47eb8fd6))) (q (q (w 0x34fe0c585169a7b 0x2b2c3814d4183a6 0x351611a85bf1a87 0x30e26a3c38d0a5d) (w 0x8641684d498b12 0x13646228c7e9a97 0x23ae0ce88ea9a9b 0x181a6a7c0f50011)) (q (w 0x16b22f0c5730bc2 0x2c8a6a8c223134a 0x3ec591c38d006a 0x355647185149aa7) (w 0x1502607c15b181d 0x6e445545418cc6 0x3554687466397f6 0x2bc43104d578a66))))) (q (q (q (q (w 0x7ac0f2814e95e3 0x356e48e84c49ab3 0x14aa6aec1d903a5 0x263a6afc547070e) (w 0x277c1f64d6181e6 0x62c6ae4d638b5a 0x182c28884669acb 0x210443589f28a23)) (q (w 0x359e183814e93e7 0xce419d83071095 0x752425c13f1676 0x5440e84d6982b6) (w 0x212c59d88469ad7 0x35b63218d0e9097 0x35be2e4829d0bf1 0x28e26b8c0410099))) (q (q (w 0x8ec42e4a3983da 0xc3c0a74d73847a 0x7a40a74d75861a 0x257e4af83249aef) (w 0x34ba6bcc081016d 0x5445ce4d2f8c5e 0xfd42e14d7b8316 0x35fe53c85fc9afb)) (q (w 0x18ca6c0c1b90c35 0x35ac5bc40998132 0x18626b5c6870316 0x82c4c74d838b8a) (w 0x361e2b38bb69b0b 0x16bc6c4c62d1971 0x17fe28285fe9b17 0x1314264835f09e1)))) (q (q (q (w 0x226c1d6834486bf 0x3bc31944f18b06 0x363e14e83369b1b 0x35f62ca8d7d0b31) (w 0x30126c8c4b9058d 0x20fc30c4c0589f6 0x365603b82269b27 0x365e2a285630b05)) (q (w 0x136a278c40309e1 0x26f25e2cbc5097e 0x6f42954d99870a 0x155453a4d9b8366) (w 0x302253ac5830b0a 0x29d653a8c09878a 0xb0415e8061159d 0x1f4c3ff82be959f))) (q (q (w 0xc9c34b86570d12 0x90c30b47ff81e6 0x367e6398b9c9b3b 0x12ea6cec2471b39) (w 0x2f926d0c1d502c6 0x27ba6d1c583144e 0x2840044da583b2 0x33f41bb8ac29b4f)) (q (w 0xddc50a4ac3909e 0x36a64278cfd1b06 0x174428483770bf1 0x8f45e74a899512) (w 0x28ca6d5c14d0ba2 0xf1c47e4dad842e 0x17b41fc85c091fb 0xf1c2c245c18bd2))))))))) (q (q (q (q (q (q (q (q (w 0x17445e745ed89ea 0x23f647e8a169b5f 0x285e4bd86e30a31 0x90c1324db18966) (w 0xd2c2614db3847a 0x2cae1188b2a9b6b 0x18bc271870517e9 0x36de0ab8c388e0b)) (q (w 0x53a562cac50b01 0x36ee59f8db99072 0xcdc19d81f9167d 0x1d2c2d8874e9b7b) (w 0x1cee13b873a8e97 0x22aa108c67b0421 0x67452e467b8326 0x36fe07c8cc494bb))) (q (q (w 0xb4a6e0c1e31165 0x31b26e1c1c10372 0x1841084dc583b2 0x8460cf8c4680c3) (w 0x266a54cc1331531 0xe8a38dc09d0e36 0x78c0e94dc78972 0x372e2808ac49b93)) (q (w 0x2f526e6c26f0c71 0x14142fe4dcf83d2 0x7040dd8bfa9ba3 0x37560cf8b249ba7) (w 0x13726e5c1fb1b95 0x4441684dd789f6 0x18a43d14dd98232 0x100c1bb84589bb7)))) (q (q (q (w 0x1ca26eec5f90bee 0x1cb2394c8c5160e 0x336a462c8c5120e 0x26840ea490783d2) (w 0xa7c2fc4b0782ae 0x25040a74ddf8ba2 0xbec0a74de18b8a 0x18dc3274de385fe)) (q (w 0xa2c0a7409f813e 0xbfc651464f852a 0x193e32782669947 0x16126f2c2ff193d) (w 0x148c51b4de78a06 0xe3429545238062 0x222e205888a946f 0x10ca50fc2f9143d))) (q (q (w 0x32a43274de986b2 0x37b607489769bd7 0x327a6f7c201131d 0x57c61c4c9f861e) (w 0x37ce0ba85809be3 0x13a50fca1f0bf1 0x6641694df58082 0x37de07c8d4e8333)) (q (w 0x4126fcc03f0249 0x6626fdc003000a 0x9040a74dfd85fa 0x380607987509bff) (w 0x17f26fcc30f1bf1 0x19c6094e038a02 0x21c0904e058766 0x21406d4e07892e))))) (q (q (q (q (w 0xc3c2508b809c13 0x213c0bd8c389703 0x3dc0044e0b8bfa 0xc1ac4e0d81f6) (w 0x2a92707c3910866 0xa5454e4e1185fe 0x193e110864e953b 0x384e14582171939)) (q (w 0x13270ac08501bd 0xd8c5694e1783b2 0x386601a804e95a7 0x66c2a683910a55) (w 0x386e25686231702 0x188c0c2817709b1 0x381670281249c3b 0x193a599c6231665))) (q (q (w 0xa9c701464f954a 0xa7c2e485f8954b 0x188c2a389c49c07 0x387e10d82d0938b) (w 0x53a480c9010bf9 0x1cec3a64e2185f2 0x82c1e985988e77 0x16040e088aa9c47)) (q (w 0xc4c0df81209c4b 0x169403b8814837f 0x36542d248158b46 0xe40264e278b46) (w 0x185a01cc0d114f2 0x14a2714c2cf0b3a 0x121c2414e2b8382 0x17242fb4e2d86fe)))) (q (q (q (w 0x38c61e788bc9c5f 0x1812719c46d0c35 0x6cc0a74605905a 0x328271bc1811c6b) (w 0xc140a74e398612 0x5341828bce9c77 0x38fe0a183389c7b 0x390611e824b0b49)) (q (w 0x390e02580470765 0x369a59cc3051671 0x2f3a4ecc26713b2 0x296a6d3c14d0b9a) (w 0xbcc41c4e45813a 0x188c55189a89073 0x391e1468aea9547 0x392658581b91455))) (q (q (w 0x392e0fc814117b5 0x208a00bc017017d 0x36cc61c40bf851e 0x39360f983329047) (w 0x2882499c1411265 0x53471c4e4f8282 0x10dc0098b5e9c73 0x2c844e14e5184d2)) (q (w 0xd0c203895a9ca7 0x5044f348099012 0x2ac05680089cab 0x1e243c687ec9caf) (w 0x1e363c78c290f16 0x39663df894f0f75 0x1d2e3a587dd0e89 0x1ef26f8c14b1be1)))))) (q (q (q (q (q (w 0x28bc22d4e599cb2 0x10c421b836b09a6 0x2bd657a8bce89a7 0x171442789eb0b45) (w 0x19d618486749cb7 0x10c421b836b08b5 0x397e2e28be89cbb 0x8b2730c4e31339)) (q (w 0x175433a4e638482 0x22aa2eac3090a9a 0x5240fd8e6589ee 0x44211893a9ccf) (w 0x108e050894a8023 0x2e1a49dc9b71871 0x252e3dd87b51956 0x1ebc3d585b11709))) (q (q (w 0x1d023d7c7ad0f66 0x260a3a0c96f0fa6 0x24143cc4b858a66 0x15641d48d389cd3) (w 0xdd401245598ab6 0x21e21bac04d00a6 0x61c1bd4879860e 0xdee0e18d1e830f)) (q (w 0x2c2a65fc4ad197d 0x3e46fe4b0b8ad2 0x34e62b48e489a3f 0x2c1a2f6c5650bd9) (w 0x188c6674b078c46 0x2a8e27d8aa2999f 0x17526feccfb1c71 0x52c57c45d5829a)))) (q (q (q (w 0x219e2b6886695f3 0x7525fac62d17e9 0x347c70d4e398c46 0x30561b48c149c37) (w 0x382a650c14d1941 0x33ec6e54e0b852e 0x29963188a649b97 0x32ba705c14b1c15)) (q (w 0x18a42ba4caf8512 0x29d60fb8a748aeb 0x53a01cc0cd0071 0x252c3d64e499132) (w 0x6e40a747ad8f7a 0x1d5614487549297 0x1e82735cb8f19a1 0x2c543034e6d8a66))) (q (q (w 0x1c24420848f0bce 0x1c7c4bd8ce30502 0xa062d882e5129e 0x22247c09512dd) (w 0x2c564988b4901f2 0x39be4ce894f1905 0x1e943d4889d19c5 0xa3c0a74e718f4e)) (q (w 0x39d609a896e9ce7 0x9b460f87cf1339 0x1d140768794983f 0x99416281ce9cef) (w 0x52c0ab8c391cf3 0x39ee14781e7066a 0x39f60ab856b10b1 0xb3a73fc21f0011))))) (q (q (q (q (w 0x7b419a4bef97de 0x1ea44a787a49d03 0x1e9c1488c2904da 0x15b463f4e839d02) (w 0x3922743c1631d0b 0x39bc6464e49833e 0x2546f64c8d933a 0x1e3c39b87730e9a)) (q (w 0x1ae41a684169bdb 0x110c2d887dd0e0e 0x1dc43b7876b1a12 0x1dcc39587650eea) (w 0x1ce424787748887 0x1d2c3f687a50b62 0x1c1c614878d0f46 0x1c443d787fb0c8a))) (q (q (w 0x2cfc09981430fbe 0x1cae3d382d71932 0x15ac179819f1915 0x1e9414087308ecb) (w 0xa0424787388503 0x1fec38386450e96 0x1e3422187a30fbe 0x5040a181331852)) (q (w 0x12f439587650f4e 0xa067418e7b185e 0x110e39a848f0e91 0xa244498b55029d) (w 0x23d442e81ef0ace 0x1594434472b8502 0x3262395c2810e56 0x1cac1408567112a)))) (q (q (q (w 0x157e2af88928e6b 0xcbc44981c11332 0xcb439a88c70ace 0x325a39ac2810e56) (w 0x159c39a8303060e 0xa06140872b13c2 0xcda395cb5518e5 0x32640f081e71926)) (q (w 0xbcc739473583ce 0x1cd449083390676 0xa2419b47358502 0x7840f3814f10fe) (w 0x396464687a68e97 0x15b40e847659852 0xa440da876502c6 0xce419d831504da))) (q (q (w 0xcda3b2c1ed1242 0x79c3b28c91147e 0xc1c739477183c2 0x1dc449083390676) (w 0x1cd614087350eca 0x53a3b2c56b0a51 0x2fe05f81ef1242 0xce40e081b51b3d)) (q (w 0xa0439a80bf03ea 0x31546578a6a8503 0x189411089231732 0x1ccc24787448e6b) (w 0x1dba399c7890ed6 0x1d32221c78b0886 0x1e3c39b8773091e 0x191424787308ee3))))))) (q (q (q (q (q (q (w 0x1da43c387430ff6 0xa0439a81410266 0x1d2c43342818286 0xa040f6833a8e6b) (w 0x1d2e3d187a7183e 0xa4419d832b066d 0xa0614087350e96 0x22ac195cc430abd)) (q (w 0x2d545ab47358ace 0x26640f785670e6a 0xa0614089e10502 0x1faa3a5c9d704c9) (w 0x1e263d485b10f9e 0x1e9a3c5c1350e85 0x1e263d287a30f12 0xcda3c6c157039d))) (q (q (w 0x71c17882cd1532 0x84c1338265011e 0x319c73c42cd908e 0x2afc166833505e2) (w 0xa24653814e859b 0x319a166c2cd051e 0x131a3c7c213157e 0x54413080771422)) (q (w 0x1fae11e8c39045a 0x53c4b783070e8d 0xee44b548698eda 0x25bc181874692d7) (w 0x131c4b5876d10d2 0x994047815102ae 0x1fd427187eb04ce 0x21a638f86db0c42)))) (q (q (q (w 0x9941f981511ab5 0x12cc10082070b26 0x338c30385390a76 0x32ac3da87ad0ede) (w 0x1b6c3d788690f76 0x25ec38f87110dea 0x1d2a3d6c2d70fbe 0x12cc38f86db0fd6)) (q (w 0x1efc3dc87b31906 0x13943f2474b8f86 0x208c0a884c509ce 0x16e42db8a49031a) (w 0x238c303860b0a2a 0x14cc25987110dba 0x1dcc3db87df1a1e 0x1eb43e087bd0f62))) (q (q (w 0xcd409982d70e96 0x7b414082cd0676 0x16dc13687888b6f 0xb5c44e89048b6f) (w 0x181c2d78cbd0282 0x76419d833505ae 0x1e84140853317ea 0x1f7c37787110f52)) (q (w 0x1e8c3cf85b70976 0x1da23a5cc910b73 0x2c3c3a14789859a 0x1eb62998141113a) (w 0xb5c4828d671139 0x16bc65e87ad0672 0x1f7c38387110bd2 0x16dc25d82810f12))))) (q (q (q (q (w 0x16e4147828904da 0x1ea43d084e30e96 0xf8c404474b8f3e 0x14445784789997a) (w 0x1e243cc848d01da 0x1c443da87bf05ca 0x14464bd886b0fbe 0x53c2888e550e91)) (q (w 0xa24147874b0ede 0xb3425d82810b72 0x330c65645118b6e 0x1d341728b0f0c0e) (w 0x1d260a08dbc8b73 0xa3c3a5ce55029d 0x1c442dc87490512 0x14cc3b982810fbe))) (q (q (w 0x14443e287bd0f6e 0x237c16684bb0b6e 0xb360f08c3e8503 0x209415f89f515f9) (w 0x52c6db45118d12 0x16e60f083348b6f 0x11ea344c28f1be1 0x3a415f478987c6)) (q (w 0x292c1a247ad85ca 0x1eee0f388668f5f 0xa066328c2f0501 0x1cd64498b550e69) (w 0x22623e0c28f0b6d 0x175e17b85d70392 0xa3c5ca894b1949 0x39f23e1cbf918c2)))) (q (q (q (w 0x17562ea8e4903ce 0xbdc31285d70f85 0x318a2eac2810baa 0x175e47a81ef1762) (w 0x7340c989a3029d 0x88466484bb1466 0x175c2ea88df0c4a 0x53a2eac28105ee)) (q (w 0x2ab45fa45d78cea 0x72c6158bce8f87 0x72e18283350c4a 0x16dc0a783051d01) (w 0x1fae2ea8281186a 0x110c3b88e610e65 0x19140998c290282 0x1fac13682910ff6))) (q (q (w 0x16bc53144438baa 0x37b439987ed069a 0x191425d81330282 0x1e1c0a187fb0d7a) (w 0x30ec15e47338f46 0xb5c3b486210c8e 0x55c4d183350402 0xa4461a814f03ce)) (q (w 0x12ec6d687331852 0x1754140844311be 0x20ec611814e8887 0x110e14084430eaa) (w 0x53c730826d1869 0x5340e547338f3e 0x1f043d387330512 0x237c3d182810baa)))))) (q (q (q (q (q (w 0x1cc473a87428397 0xc2c04780a90ed2 0x79c0ab833504d2 0x1ccc3fd8645051e) (w 0x72c25d8dad0f4e 0xa042ea844311be 0x308c42641cb8f46 0x5443e847338eaa)) (q (w 0xa4421a8269068e 0x127446747718152 0x25dc3a1879301ce 0x10d40478e750fa6) (w 0x1dc42618731068e 0x191437186f50db6 0x12cc3fd897b0e3e 0x1e7c3d087cf0f4a))) (q (q (w 0x4cc0e584390ed2 0x1754140844311be 0xf041de47eb8f4e 0xf8c1a3884919fe) (w 0x24421884350c66 0x1d0a404c96f011e 0x111c40488238282 0x1b6c3b88731088a)) (q (w 0x1fec38f86450d5e 0x10e446f87690f42 0x30d40a747718266 0x1e7c3b887a69013) (w 0x72c22185d50fd6 0xa0430087a30e66 0x159c5d88c5e8397 0xa040e5844383de)))) (q (q (q (w 0x87c66e41cb985e 0x17560c9814e8503 0x74a399cca917dd 0x101c2d3477199de) (w 0x9ac03b8a708fd7 0x55c5dc8a6a904b 0x332417d82ff029e 0x39fc1684869833a)) (q (w 0x20409e80da9133 0x48c186814e919f 0x7c0108a151bf2 0x350c2e048f58102) (w 0x25ae05c8e5c8b83 0x15ac4ccc1a11a8d 0x275e1ee85a69347 0xb524fac13d023d))) (q (q (w 0x11fa10fc19f043e 0x5141ba4a11893a 0x28ce1118aa686eb 0xfbc1a083fd18e1) (w 0x298e0f581d29497 0x2d7a10fc21f0011 0x7ac66d4a4b9496 0x29c60ab81d094d7)) (q (w 0x2d5a54cc28b04cd 0x2c1444c4aa78a92 0x269603b89a49133 0x382556c2411651) (w 0xdf21b5c36b06de 0x19da011c5030046 0x1cc63c46778352 0x2c3e2598790960b))))) (q (q (q (q (w 0x3402594c93d0945 0x229c70380530042 0x2c960f88b25006a 0x342a5abc3d71c61) (w 0x1fbc15f4b998156 0x1a7634e8691064a 0x7540eb817d0ba9 0x2fbe0ce82d48fdf)) (q (w 0x53a4ebc5cb13ad 0x307e4238837906e 0x88c611c3e70b59 0x2d860558b6098bf) (w 0xca631c38908f5 0x4042404c7181f2 0xdb41ac4c738712 0x318e631895a98f3))) (q (q (w 0x169257bcaf70ae5 0x245e2fc8941122e 0x320e1ff84070b51 0x272a035c06b0111) (w 0x217c4794c8d8a8a 0x23143a9485f99d6 0x18b431387be9923 0x1ee4603879c8f7f)) (q (w 0x324e38a8c068f3b 0x1e742328e690f2d 0x27923cbc84110d6 0x1df43c285330c52) (w 0x1e763bf873f0eee 0x1ef23cbc7970d31 0x7523dec6270c52 0x3cc23244d589aa)))) (q (q (q (w 0x325e3e986c513cb 0x253238ac71513c9 0x1d643d0873119fe 0x1de409c8730929b) (w 0x329e1818d8e994b 0x1cb639f81350e59 0x2412393c1390e4d 0x1c4428b8c07056e)) (q (w 0x1fec3ef88e30d92 0xade29986291a1e 0xada655c0931301 0x36643cc42b7870a) (w 0x32b66f78ce48f33 0x1f3668d80930f99 0x32be19f83410945 0x32b2661c1fb17b5))) (q (q (w 0x20ac2438cdd81e6 0xeb45944ce585be 0x1de2594ca290972 0xe9c4034ce599ca) (w 0x33966728792900f 0x1c52649cc930f41 0xeb44e44cef8796 0x264c2c04d01874e)) (q (w 0x32b416b8e4e9327 0x366c4034d0981e6 0x121c6844d438742 0x129a684cce5094e) (w 0x329c0a74d478282 0x351c6618879194f 0x33946848873094e 0x140378de890e7)))))))) (q (q (q (q (q (q (q (w 0x21ce439879290f3 0x1ea24cbc501132d 0xb7c3be487390e6 0x25ec4358cad180e) (w 0x32b2661c48701e6 0x1e62172c2e501da 0x25ec43587a1056e 0x1e4c43984870f7a)) (q (w 0x1e6616f8778856f 0x21cc24387bd19ba 0x34261f3822699bb 0x9e613c815304b1) (w 0x26546a3c3cb13c9 0x25ec4358caf090e 0x21cc3de82b71652 0x5f44ba814e9ab7))) (q (q (w 0x50419c83371b36 0x119c16b83cb06fe 0x129c2438cad08ca 0x25d63de897b10d6) (w 0x25d2656c3bb0da5 0x33746ad862301e6 0xade3c98873056e 0x18224bacb291985)) (q (w 0x32bc48c85af0f32 0x121c4ba897b1082 0x1bf24bac2b710e6 0x18146034cc380de) (w 0xa6464e46058a66 0x24144168c0699bb 0x18a4315877e905b 0x25d643989751ab7)))) (q (q (q (w 0x359e2fa84cd0b45 0x53c26781e103a9 0x17e42fa829d102a 0x188c69182b113b6) (w 0x363c2e4874a9b1f 0x25d469184a7185e 0xa74684474b856e 0x276c2fc85a30b4a)) (q (w 0xa8c48d8bda9a47 0x5046c7cdbb1237 0x129c65789190b92 0xadc4ba88730e96) (w 0x1f1215bc7a90f26 0x2cec0a7474b8f7e 0x1c9e09b87268f7f 0x2f6a439ce6d0f45))) (q (q (w 0x7b4029497583ce 0x128c1d783a70282 0x339415b8403094e 0xebe1c28962856f) (w 0x1d1a15bc2b70f51 0x25ec435872515fa 0x21c4695877e95fb 0x200e1a8880290e3)) (q (w 0x1d0a672c7250f41 0x25ec43587a112da 0x1d0a6ccc8771a57 0x1e4a6cfc779026e) (w 0x26f26ccc4871b32 0x16b26d6c7a119fe 0x10c46dbcb5b00de 0x25ec4358dac9b77))))) (q (q (q (q (w 0x37a643b84871b5b 0x35941604ded8f26 0x20ce41981309acb 0x289a2f6c1f10bd9) (w 0x3726f8c62303e2 0x27da6fcc0810146 0x158c51349f784ee 0x1f3c2e04e318a8a)) (q (w 0xb640ec8e310f46 0x1e9c30083250652 0xeb451784a48b83 0x27da724ca290972) (w 0x6a408783250466 0x1c6432a869f00ba 0x18844bb898f15e2 0x121c3a182dd12f6))) (q (q (w 0x33bc4ab42338b12 0xadc2438a290c1a 0x9dc143809e8cab 0x1c1c4f285c100be) (w 0x1f7c4bb886b0d3e 0x285432a897b0c42 0x1e9c3bc80f30466 0x1624243840f10ee)) (q (w 0x8ce3c98ded056e 0x27922e0c33f1591 0x2604364808f1526 0x17340a749578ff6) (w 0x27464e8874293ef 0x170424389950796 0x28a66f682b71c92 0x36ea512cd471449)))) (q (q (q (w 0x10b405483471376 0x4e41e587310862 0x28943d187cf13ca 0x1fec38f86c90db6) (w 0x1de450a89a70f3e 0xadc15884871452 0x21dc3c982331bda 0x28962a28df09377)) (q (w 0x34841a881510029 0x12c40d08009098a 0x28a601089cb0a56 0x15c42d183b5133d) (w 0x1f3c51485310c1a 0xf2c1bf8a250f46 0x1b2436d89e5137a 0x1c7c0108df90dde))) (q (q (w 0x1e7c39887df0ff6 0x1e9c3bc86550272 0x21dc09984870f26 0x127c3118ded068a) (w 0x26ec1198d9f0942 0x32d44314233856e 0x1b2c32382bf0402 0x1d0c07682dd180e)) (q (w 0x121c3d087930ef2 0x1bf21dac2b70466 0x12ec61985a507ce 0xed450a84f916f6) (w 0x17142fa884f0562 0xc421dac2b70466 0x24441218563113e 0xac42e08b731232)))))) (q (q (q (q (q (w 0xffc42789a70b8a 0x1e8c31887148c1b 0x13fc32ac7930ef2 0x30cc1e5860d142a) (w 0x17d424383b5134e 0xed615b82330b8a 0xb7428886311169 0x1de43a187a301e6)) (q (w 0x207a306cd9f0f26 0x10ca37ec4271986 0x13cc30648b59ace 0x9b42e285f5090e) (w 0x6ec403460d909e 0x12945b9823b029e 0x12ec48c8a2f0b4a 0x250442785c10c1a))) (q (q (w 0x742306c6230b8a 0x53c187881715ea 0x169440a825d0476 0x285427f84f90976) (w 0x213c4a082b10c1a 0xadc11985c50bea 0x383a306c3b50c46 0x53c44f83a11222)) (q (w 0x24642a28bc91b3a 0x250442785c11c92 0x1952488c6230b8a 0x13fc1b684330796) (w 0x1bf43068911142a 0x171442785f5076a 0xadc15884870466 0x23fc68485a28467)))) (q (q (q (w 0xdb661786250976 0xdb21dac7af0975 0x319471e88970396 0xdb61588233056e) (w 0x2bf2306cc2f1329 0x18341e58793112e 0x36ea306cc65090e 0x170430643b5876a)) (q (w 0x1e4c44b87148c1b 0x121c1da83cb18ca 0x183425085cb0562 0x225a1b6c36d056e) (w 0x8cc1b681cb18ca 0x1354219436d91be 0x275c6b9822700de 0x7bc40384a5127a))) (q (q (w 0x16b21dac2b10c46 0xed425d8b5b10f2 0x201a1dac5c10562 0xffc26ac4a503fe) (w 0xadc3118233076a 0x21e411343b586da 0x2f941ff89d7060a 0x151468089c9094a)) (q (w 0x8cc15883b51c92 0x53a1dac5c1056e 0x2ce441d860d98a2 0x36b238ac1330cab) (w 0x24463c987af912e 0x1d0c3ac8aaf0e61 0x2ce4426499f81e6 0x267c300814318a2))))) (q (q (q (q (w 0xadc44b87fb0c8a 0xed611983b50f26 0x8cc1da830b1c9d 0x4cc698499f856e) (w 0x121c4cf89109377 0x7ec0fa89f69223 0x267e2a28e310c2e 0x225c3ac8cab0e61)) (q (w 0x28544cf884b1376 0x24443c982b70616 0x24f21dac233076a 0x7bc40384a51b42) (w 0x5ec71c49118c46 0x7fc67c899f9776 0x39242a289c917ca 0x24462e082b71222))) (q (q (w 0x20223d7c4870f5d 0x2a41488e1319e6 0x27963d787929393 0x255c1ac80131619) (w 0x225c3a18731026a 0x170431184871392 0xed448889e51c92 0x1e4c1b682b70466)) (q (w 0xadc1858a38826b 0x10ca09ac233026a 0xd141ff842d0dfa 0x12ec1d684f9099a) (w 0x53c67c86751792 0x17d44a08d23053a 0x8cc09a85c5109e 0x340209ac2b70562)))) (q (q (q (w 0x263a119c5c11c92 0xb741e587ed12e6 0x1e8c4e8879f01da 0x21c43d387790e86) (w 0xed6730879e86db 0x37a4724823306d9 0x129421c82b7090e 0xdb63c981350806)) (q (w 0x29643ec83b50f45 0x1de439882871b5a 0x121c43b84390f4e 0xdb425087db142a) (w 0xdb63c98135056e 0x100c632862309a9 0x226a1dac36d026a 0xd14632862303fe))) (q (q (w 0x4d420183b50942 0xed63d782b706da 0x8ce49b84a10465 0x168c38084b11b69) (w 0x16bc1fa87070db6 0xf2c3f687df0e3e 0x27443cf87cf072e 0x16242438e49094a)) (q (w 0x1e9c20184390c02 0xed411987a3112e 0x2bda266c2b7026a 0x9b437786170a62) (w 0x1fb473087df0b5e 0x28543ec879f0f9e 0x225c3d184cd0616 0x10e41da87a70466))))))) (q (q (q (q (q (q (w 0x1e4c15b836d026a 0x12ec20d8c2e8467 0xafc10088630b4e 0x3b460386cb0c8e) (w 0xdb62e287a10e86 0xdb21dac0ed0a21 0x100c5b982d7090e 0x4d411982b70b8a)) (q (w 0x113c15b8a150f26 0x1a421b6c1350466 0x8f416085a7187a 0x14ac44f814f0316) (w 0x171440d85630a02 0xd9a266c0ed05ae 0x1aac1e1834b09ca 0xc9c1928acb0176))) (q (q (w 0x1f426687a313ba 0x1a5c329810f00f6 0x1de4076813b0a22 0x10e439887430f3e) (w 0x1ee16b84530b8a 0xa8c67e856b1889 0xc142e28675029e 0xeb41d0879300f6)) (q (w 0x12945b98397074e 0x171420184871c92 0xdb409a8233056e 0x4d4119844f142a) (w 0x18bc3c2407b856e 0x1cb203ec86d0f8a 0x16bc4e040bb8e4e 0x25ec5c287250dc6)))) (q (q (q (w 0x1ef43a5410f870a 0x4ee10d85d4826b 0x44408c8dd905a6 0xade69b8bdc8467) (w 0xd9e2b281491cc9 0x1faa1b6ca5d15d1 0x1ec3b444cd87fe 0xb4c09d82d089ab)) (q (w 0x14466b4814e8277 0x37dc1b682fd05f2 0x13542b281f117be 0x2b4496462f894e) (w 0xb46a7465382ce 0x2d3233accc9156e 0x159c65784a3074e 0x1bf631784bb127a))) (q (q (w 0x2d142518d59100d 0x12ec49e856709aa 0xce2317c6fd0c5e 0x311428642338466) (w 0x14362b6816515ce 0xdb652e8d4f06d9 0x7a46b4450d8a1a 0xbe417e814f0dfb)) (q (w 0x14363b4856d0a1a 0x143449e8a1b1385 0x1ec657856d185e 0x75a286c62f094e) (w 0x1374380c4fb0baa 0x1c9e2b6835302ca 0x10ac0ce80790011 0x17f426e859d174e))))) (q (q (q (q (w 0x53c0ad84fb1282 0xdb408b811d05fa 0x45e2b68ab90e4e 0xb3c0c586e50f41) (w 0xbf40a7411d8962 0x166c4a0811d05f2 0x121c08b83cb0b42 0x5943808ae6822f)) (q (w 0x375a08ec56d06da 0x472372c56d02b6 0x2ae4372814f05fa 0x30bc08b841b083e) (w 0x59426f41178ed2 0x303a08ec56d06a6 0xbf40a787018ada 0x45c5a2811d06da))) (q (q (w 0x129c286807b0ed2 0xb4c07c8804822f 0x21cc3d4450d859e 0x33b40af82648e4f) (w 0x347c0a7472d8442 0x45e08b87928e97 0xf2c09a848719c9 0x12ec49e862f1386)) (q (w 0x43a09ac793022e 0x1dbc314876d090e 0x2e443c247af8eea 0x43c3d147bd9ab6) (w 0x18bc3d087a90f7a 0x44419c410f890e 0x32cc42382328f7b 0x1ebc5a2810f05ea)))) (q (q (q (w 0x12ec31784a700f6 0x43e3c98135022e 0x45e1d683a110b5 0x15ac5538a63029d) (w 0x1b4c4e68256826b 0x19043cf87591086 0x1e9c03e871f0db6 0x86c09a8cbb0f46)) (q (w 0x34d42d384b10402 0xffc203893d0806 0x15ac59481170946 0x1f626a810f033e) (w 0x4d61ff84031329 0x8ce1ff84071a69 0x53a253cddb0f51 0x101c55c89411026))) (q (q (w 0x45c2518a7707fe 0x2504678462f833e 0x1ebe1ff84071572 0x43c03e862f0ed1) (w 0x101c48c462f80f6 0x45c65784a314ee 0x1f403d87690c5e 0x350a03dc10f1652)) (q (w 0xc5d7407d8ac6 0x128e0b08008821f 0x16b4343808f14b5 0x1c941e5862119a2) (w 0x392403d462f890e 0x1fae46f8d988f8b 0x74a436cd5d0651 0x275c10d8dc11aee)))))) (q (q (q (q (q (w 0x1ec0cf8117094a 0x366426a87eb0c46 0x1e4c31787a08fd7 0x18be25d8877118a) (w 0x1284317880306d9 0x1fac26a8301142a 0x237c3ac8c2f00f6 0x64c5f98e288c5f)) (q (w 0x13d427e8da7029e 0xdb40b2811d15ce 0x373c0a744fd8602 0x13f425d8dc11a32) (w 0x2854180862306da 0x1ec3f584d50c5e 0x86c68a814e90e3 0xc040cf81d3059e))) (q (q (w 0x18bc31188711c36 0x18be03d87eb09aa 0x167c3f5c9591a09 0xce2438c2f707ce) (w 0x116c4238bf901ae 0x34645b98871132a 0x18946178923026a 0x1ec26a862f05ee)) (q (w 0x2f3c57a8c5290e3 0x34ac3c948c585ee 0x1fae17b87ea9223 0x136a438c5c110e1) (w 0xadc05783771216 0xb442ce859f09a6 0x17344958111167a 0xd3c31282f7118a)))) (q (q (q (w 0x6cc28642b793c2 0x262440183391042 0x285425082b7027e 0x50449542b785ee) (w 0x12ec68c82f709a7 0x1ec3178871056e 0x6cc58a42b789aa 0x262440183391042)) (q (w 0xada26dc2f7027e 0x128450a84db11be 0x1ec26a862f10e2 0x136e5da814e856f) (w 0x201c25289d70436 0xbdc42e88a30662 0x143631182f71442 0x121c28688971221))) (q (q (w 0xadc03d84d50c5e 0x21c645988208a1b 0x231617b885d03de 0x369c423887117f1) (w 0x18bc17b850d118a 0xadc311807b09aa 0x34645ea814e8a1b 0x13f40f784bb1762)) (q (w 0x285415b862306da 0x135431782f70a1a 0x369c26944fd80f6 0x18bc17b850d09fa) (w 0x2082269c07b09aa 0x134c09f898913ce 0x134e31784d50a1a 0x34140e9821b108d))))) (q (q (q (q (w 0x13543178623033e 0xade26982b700f6 0x34140e9821b1089 0x14846ce44d3833e) (w 0x5f456144fd9a32 0x2ee472f81ce8a1b 0xbfc162814f0a1a 0x23fc5178b4516e6)) (q (w 0x319461786250976 0x1ec15b85c509aa 0x1ebe20187ae8c5f 0x107c2d186e50975) (w 0xbfc0a789410836 0x17143d78b7305f6 0x64c4748bc88f5f 0x377c4a0814f05fe))) (q (q (w 0x18bc31187af08a6 0x1ec15b85c509aa 0x207a3d7c8df0c5f 0xb144a088718836) (w 0xbfc1d0852b029e 0x2dcc252861305f6 0x2af21d0c6230b8a 0x250448c814f05fe)) (q (w 0xe841ff84031572 0x18bc3e287af0b82 0x1ec15b85c509aa 0x22d46fd80ae8743) (w 0x17045b9891907fe 0xa944a58a511692 0x29dc4278941053a 0x33ec17b8d07075a)))) (q (q (q (w 0xadc2e284d50742 0x3e408f43a180f6 0x200c06380cb0012 0x188c0e9440396f6) (w 0x245c11284030a57 0x2e9425d81c310c6 0x13fc6d48bcf15ea 0xc0453b85f509f2)) (q (w 0x2e8c0a744038b8a 0x100c163854d0a42 0x17142508da9127e 0x2942201c301142a) (w 0x175c4a58af50f7a 0x17d427f8403053a 0x285453b8da9127e 0x128424f83011576))) (q (q (w 0x135415b85c50742 0x254c66442b780f6 0x317c4b88929156e 0x2adc0168cc88743) (w 0x21a472b892c8807 0x12ec1d045d782c6 0xadc26a807b0bae 0x175e5df86748743)) (q (w 0x135411083a10602 0x12921d0c2b700f6 0x45e15b8233022e 0x193c0ae84fd055d) (w 0x33240568ccb125a 0x135408b83010cea 0x45e15b807b0742 0x884682819f0741)))))))))) (q (q (q (q (q (q (w 0xadc03d811709aa 0xbfc396814e822f 0x194c004840305f6 0x8ce2e28d3507ce) (w 0x213c157c9eb04cd 0x8cc25d8e1119da 0x17145c482211a6a 0x1ec15b811709aa)) (q (w 0x265409a8c0a80f7 0x2324349411780f6 0x25441a4233857e 0xbee2808af2856f) (w 0x52c28082a315f6 0x1a1420a43a199f6 0x13f610b814e89ab 0x752157c2af0b51))) (q (q (w 0x171c4a045a998d6 0x193e47686708c5f 0x194e09887d31a05 0x2fe417b829d1519) (w 0x19d414e85d48ceb 0x335a2eacbf91806 0x71233ac19f196e 0xd409041c58326)) (q (w 0x1cb612382a88d0b 0x1ebe1468c2b0bf1 0x7441ab8197097d 0x1ef62b681e317be) (w 0x7123e2c4bf09bd 0x24120e2c2fd007e 0x70c0934835890e 0x22d62568b608387)))) (q (q (q (w 0x16da462c0fd1989 0x1c058490b82fa 0x15944b240b18006 0x245e2a98b4a9223) (w 0x244060805b0261 0x4843e480e480b7 0x3743e480569257 0x254e1d48a8e926f)) (q (w 0x255e09480d5009d 0x924acc56b1a2d 0x188c66d402586f2 0x366c0dd8e3292cb) (w 0x10524b9c6230a9a 0x5fc00a49c18d72 0x273663b81ce9393 0x137a41ac2d71069))) (q (q (w 0x2acc42749d182c6 0x3fc25749d79cb6 0x239c3e485f893bb 0x12ba4f2c24b0486) (w 0x7c43d149eb8842 0x1e8c31185830c62 0x16024fbc7790c62 0x302250dc50103d6)) (q (w 0x279430b4a258b9e 0x27dc41588771a4e 0x1e8c3118a1a93cb 0x28943d14a1b8c62) (w 0x21dc41589f70c62 0x205c40949f78ef2 0x279450d814f13ee 0x21dc3bc86310f46))))) (q (q (q (q (w 0x188c3f749e59056 0xd3426e879e93ef 0xc8250dc623068e 0x1a1c12c8dc50272) (w 0x286c20b86bf0d3e 0xb5c13684390c46 0xa5c3ac809702ee 0x1f2430c8243029e)) (q (w 0x1e1c2bd85f70aa6 0x263453c873114ee 0x1de431887a30aa2 0x289443b89e51056) (w 0x1de431887a310ee 0x377c0a743219056 0x2aba2bdca79154a 0x1d0c446896d0d8a))) (q (q (w 0x20fc50a84870f26 0xa3427f86190eb2 0x1afe2fc85f50486 0x82c38dc0e90e35) (w 0x169c3b487a5131b 0x11bc235874305a2 0xa3430c8759093a 0x4e413682430476)) (q (w 0x154c2a8857b0e62 0x20ac4f286310f46 0x286e693877910ee 0xc343b4854f056d) (w 0x1e7c30c8a8b069a 0x12bc50d8c851bba 0x1afc21c8a770f0e 0x151409c87a11a4e)))) (q (q (q (w 0x154c2a8857b0e62 0x20ac4f286310f46 0x161215bc77910ee 0xadc0a7850103d6) (w 0x1e8c2a983210c46 0x20ac4f287790c62 0x29e455242b790ee 0x153e1e984688643)) (q (w 0x17e42bdc2430c31 0x1b1423445858ba2 0x1e8c31887788d7f 0x1b160da814e8c63) (w 0x20ae153829f029d 0xb4a43bcba31519 0x80416149e585fe 0x286e2b388ec8587))) (q (q (w 0x3242512c18b16d5 0x82c26a47298e52 0x132e26584ba89ab 0x256a1c8c0070721) (w 0xfaa514c5510a8a 0xadc63243eb9816 0x3c6bc42b78c62 0x20740c480e501c6)) (q (w 0x265c0fe82a7003e 0x1c3c3a1400f8a02 0x18c615b87790ed2 0x194e3a086530ecd) (w 0x1d64398888d0f99 0x2f923a0c2b70ef2 0xe7c4e549978a8a 0x6d430d4a598a4e)))))) (q (q (q (q (q (w 0x1f62a988cd00fa 0x2a4e2ca86f70e3d 0x15da3e6c1390f99 0xcfc4e54aa58de2) (w 0xb9624682e49577 0x3722246c48d13e5 0x211c0ea49f3832e 0x188c6e34ac98c46)) (q (w 0x251e09c894695cf 0x1a7c3fa83250faa 0x1af420c47d58272 0x25f64be860695d3) (w 0x25ea579c6231821 0x8f42d34af596ee 0x65c7154af78496 0xa3c6584afb8c46))) (q (q (w 0x2bf4399833495fb 0x188c44a4733957e 0x1cce178873295fb 0x2c3623483bb0831) (w 0x28e258ac0eb155d 0x2a842fe4b2985ea 0x2cd464c4aa184d2 0x247e48f8720966b)) (q (w 0x1efa54fc019153d 0x188c6e047bf9caa 0x1041e280569673 0x2d2e0c98c1c967b) (w 0x17f25a6c29d1c5d 0x25f2396c5f50e5a 0x2e6a4bec5330c52 0x397c0e84b61837a)))) (q (q (q (w 0xb5c2d78bce96e7 0x2dee03b822a96ef 0x20e641081431071 0x21b60cf856b10d9) (w 0x216e2a5838710b5 0xe143c8859108d1 0x2e160a68dae8b23 0x1c162d785310e09)) (q (w 0xd7a5c8c1ef16d5 0x1abc3fd435f84a2 0x2e9613d87e29747 0x334a48fc385123d) (w 0x2f7616885ad160a 0xffc239807507d9 0x300e6228c9887db 0x19ee2b3867b16d5))) (q (q (w 0x11a2605c29b10b9 0x1b4c3bd4c0f870a 0x1bb65d186ec9823 0x30761e183c10d55) (w 0xcdc615c17d1c69 0x23c40b44c3d8672 0x31ae1a6897e98a7 0x5cc0d78237117d)) (q (w 0x30c194805b0182 0x30616f871280b7 0x2cca061c5b11305 0x40c23f41738972) (w 0x4dc387410388f6 0x16e02d8324835f 0x240211bc19d1771 0x1c7c63586db0872))))) (q (q (q (w 0x53a389c34d0966 0xadc4bd49018496 0x1dcc13b87629307 0x15061ce85409773) (w 0x184e0e0861312c1 0x25860a485531125 0x1de431882dd1031 0x264240cc7430562)) (q (w 0x18a43fd4c778416 0x1cce14487329923 0x7840c982f31a65 0x1422657c623157e) (w 0xfc41ed4cb186ee 0x16fa65ac4170832 0xb7c060860707f6 0x18e22dfc7df0e22))) (q (w 0x4bc04c82bf05b2 0x1ff46c68dcc996f 0x191c4928cb712ee 0x32de18c82b70c42) (w 0x32da0d8c1b10a81 0xc9c19482db04e6 0xc6415b87df0d2e 0xa83))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3285010),(7,75264524574524633112617113),(8,14564253847),(11,5679728347962234942320412075409428),(17,596752388752168830615831494825),(18,977373488317800582),(28,9187455926593788240011),(29,58337054090517623562469515),(45,53174921293828390166853875139315179542),(48,513442246847520795),(51,8117414157133615882380),(53,954879131560116373),(61,133605495619799),(62,9335137998015013953709),(65,64383048328715367900954771),(76,26105798679),(79,387339256378613778),(88,117657945956491),(89,117659959230615),(90,9335146994218279608473),(93,105563586494497),(95,1085473625350701216),(96,4722929492202868973627),(97,4722929499351238410332),(129,67103500542408130997485714),(131,119859250954395),(132,316949224343213723158590046230),(135,1071958977506754695),(139,69521425977625283500105928),(142,127008761372807),(154,8486502194534135013576),(157,1094478076094775450),(163,222104838832168),(183,1819518574713471015),(185,73450914551757489952866442),(195,128103306305670),(199,31888790347794),(200,477410150756737064),(204,846779545893945483),(213,274751466596818984),(215,11806492703664504242205),(216,33853944816850376856051752),(223,41875144472763757057525538908229812372),(225,71636972226331059042861204),(226,1062952328209211549),(229,1117014766332076160),(239,504431748856512552),(264,623997044324505272270751883433),(266,828762948898177171),(271,8670811988389457379462),(281,309521584070553912365539541018),(283,102816753721483),(305,824250001340702771),(316,11437526317883373985814),(320,968376736571383955),(343,604188189753717388217981264050),(347,1572993),(348,7505387856700126030729720984199195),(353,1414228693244788762),(355,9335174031210683580598),(358,130857655869613),(368,11585118260682304167978),(370,8965694149300729634845),(381,1121528812863496361),(400,1121528812057993369),(405,5111781311226268831381972158120108),(414,216059672625224),(427,8781690634858845749382),(431,59822521210098784730594229708680224808),(435,9298244509318174343337),(437,7416487435122425118868),(438,1094478076094685318),(442,58034933352106655654969478),(445,138554573168781),(456,119860459298963),(464,1121529364297031849),(465,1071985919098724522),(471,13356005721448725102683),(474,1022612225890252600466699935773),(501,599232500440088166436014022856),(502,121510397894811),(513,1094478076094898315),(518,1657393389933232205),(529,828762948898070675),(532,73752592532275843088703636),(545,9335169526511208767671),(568,9187577560622870315190),(578,8634076146023963771018),(582,8458366497383761163933457907425306),(583,10551929455767185498137),(584,3431499767861029175324),(586,1139544312226996437),(593,100616522317962),(595,16913399937),(596,8966117539351138853014),(602,4206317070397085155368),(613,131407344902371),(614,133605495578802),(617,76473524280231035026235564),(618,284752808613771781502900035606),(621,1071958428220784812),(629,13208413748962376736809),(632,8892402621749917253808),(638,1094475326778867880),(646,76473745663680668939722921),(648,1071983716988223660),(653,623994324130717185555184304282),(654,85770296107069),(657,15906463915),(661,14966718634),(670,1099011912359174291),(671,37783101318056363772248104),(672,292766415063482400),(679,12765664862997775466522),(684,1135039063399415968),(687,5111781311226268831380319266767016),(698,563012083009585200),(701,1139544860908789941),(702,1049465171041665192),(706,1139547609688113333),(712,896373164769245056595105497114),(713,576524531696156754),(724,589330189346628510163158794408),(731,1089973376754573481),(732,106115490054317),(735,7545373322991838050063339166851124),(736,121510666248348),(746,76473745659151227903459504),(747,73450176488319964035825821),(752,63145794043468081231188187460934246448),(758,16175128777),(761,75264524673640662379733168),(767,9187577545777181294761),(770,316950433269073898224441057306),(774,106114953085081),(777,130307833176253),(784,3539072),(791,1121529912375287977),(792,11806781000567618994208),(793,3186706),(794,34758831188952051322503190),(795,3219474),(796,213308745809960),(797,3317778),(798,3350546),(799,224853617901608),(800,3449143),(801,3481969),(802,3514655),(803,3547451),(804,316950433158366403938015133756),(807,9187550511533825327277),(808,3514649),(809,10552519497145680920598),(810,139101174235289),(811,3383583),(814,1121530462063755417),(815,2351232),(816,9335174029561080512725),(817,5111783787106347402141972267663531),(818,220455571390504),(819,261237368642953256),(820,3252597),(821,122608097214603),(823,218258695880776),(824,1121502422705299632),(825,8633927509092037083274),(826,8670987648018660417692),(827,282266651374322594358569009170),(829,9298244509318241542320),(830,38690090808156164995727385),(832,2596457946921626782605488307961888),(834,8117288054694580748427),(835,3547447),(836,8929264569304701395113),(837,3416379),(841,14020088512500852293692),(842,76473708738656327737770163),(845,3088705),(846,8681324441756734285428465414176794),(847,3547457),(848,999917878962176135),(849,4206317070399232901192),(850,3285347),(851,34458149440711615975153682),(852,222656742391880),(853,224306009833544),(854,15771943051),(855,3514703),(856,34457559077345613054541842),(858,11806479192865622130736),(860,3383639),(861,3449175),(862,3514711),(863,1292583126337929242),(865,8892402629997260972201),(866,103915929821352),(868,3514715),(871,3210003717241516040217),(872,1824024375511933004),(873,13208413754460270772294),(874,4722776358269995270214),(876,1504261105521393734),(877,3449191),(878,3481959),(881,3416427),(882,136904701427881),(885,1085494518957662409),(886,4722848424660730306640),(888,3022976),(889,134702725243050),(890,3416435),(891,3449203),(894,15973802153),(896,136904701657257),(898,7627097208897392872371151748735037),(900,3449209),(901,7084252354570109820987),(902,37783396497502685851615297),(903,96718788228419618752167965),(905,616549754874706105499378180118),(906,139101174177825),(908,576496490458251296),(909,26296313544650701335167005),(910,1139516820946133145),(911,3440768),(912,3473536),(913,4722884453457749278807),(914,576519582350270546),(915,138554573144173),(916,1116998272919207993),(917,74962293218707865276358823),(918,75264192533143952200892568),(919,117659959230487),(921,106115422937269),(922,623996742093050394455605379240),(925,9150404801458388541468),(928,65893541538462498778742816),(932,12953518237),(933,842272097640358027),(938,1139516820879220896),(946,129758144512170),(952,8966189596945109352587),(964,8966117539901095993546),(965,10469253145),(966,100617126494377),(967,7121285486749557350567),(968,1630361895557619754),(971,6511277477096169272685165179011098),(972,105561505374267),(974,623994323983066653078063677499),(982,1414199006430904349),(983,1121515066753458342),(989,127006546518185),(990,1089998117779382438),(991,106114147655833),(992,1089977225179488425),(993,911200342474988358849300062256),(994,8929296117045101379750),(995,1094495120471548102),(996,14832836817),(997,2629919),(998,4722659249834464329753),(999,136354877808745),(1000,13208413754460270542886),(1001,1288079525166710806),(1002,1072112597870823700802581233689),(1003,12482994203),(1004,1094503917571219657),(1005,119311441690777),(1006,13872496542763753201752),(1007,3383424),(1008,1094503914685292725),(1009,576527280542253112),(1010,3099395317540793450536),(1011,4722884455657577693222),(1012,824256599686439062),(1013,76472601740338977031028882),(1014,544999334170386520),(1015,1071959528067989670),(1016,74962256325246109491986630),(1017,119311240405195),(1018,3547423),(1019,15772115110),(1020,101167351931015),(1021,3506304),(1022,576491542320398358),(1023,3732416491815269635043421132816416),(1024,108205613165563492789141574),(1025,8191322754810601742471),(1026,1094477525801844870),(1027,1085498366912733360),(1028,1139516820946321576),(1029,14020088512500382261301),(1030,109962371203209),(1031,999917328803635350),(1032,1085498367919587501),(1033,16174653610),(1034,9003105606937009922230),(1035,139104596893867),(1036,58034194991396364925272090),(1037,1139543212648366288),(1038,1121523864993988761),(1039,1139547611231568050),(1040,106115288629401),(1041,12953329692),(1042,8929174493463661822102),(1043,1292566082363932698),(1044,103914385932346),(1045,136901614207129),(1046,37783101309053563839152154),(1047,1139531664957218976),(1048,1071983717189550250),(1049,2066283055127843782678),(1050,14020520895449146466411),(1051,1071955679173214347),(1052,106115422953625),(1053,139101174341792),(1054,127005875388566),(1055,139103053766856),(1056,3416445),(1057,136352328237113),(1058,106114953126060),(1059,12953485489),(1060,213310893555784),(1061,12953297049),(1062,869293695404605564),(1063,1139547611231617208),(1064,869297544769192109),(1065,1139516821147631770),(1066,103366643826827),(1067,102815814008966),(1068,1071985916481241254),(1069,1139539913039519931),(1070,132504104698040),(1071,34758831188952601950634006),(1072,18136064257745605194104854),(1073,1139547611231699122),(1074,1094504467595583658),(1075,15503646896),(1076,1139544308938367115),(1077,3416411),(1078,96722736381128480890748960),(1079,1139547611231748312),(1080,76473745663671322218782898),(1081,131957099831405),(1082,16644055153),(1083,8929070911222122463402),(1084,69521204589670402100715667),(1085,1139543209829310624),(1086,121508719665298),(1087,1040437629479739569),(1088,9003105606939157643476),(1089,65893910491366068329742475),(1090,15503646890),(1091,1134992872366907451),(1092,128650578813027),(1093,134702188167317),(1094,14631010331),(1095,130854434504843),(1096,999917329071677587),(1097,74962293218737005958398120),(1098,130854837215401),(1099,16644964481),(1100,846779546565034118),(1101,1085498366644265136),(1102,138553096110173),(1103,1071985917487980717),(1104,1135039063399211180),(1105,1116994424628682904),(1106,15973269553),(1107,792727553399939208),(1108,1135037413930442924),(1109,76171219038350535755694252),(1110,623994626362167563072124059817),(1111,65289669010057027776749704),(1112,102816753819802),(1113,130854434504877),(1114,8486488680434569994374),(1115,316932297315501116812438011930),(1116,316932297315501120111107112986),(1117,101716906614956),(1118,46184589230098),(1119,28590255439890),(1120,9150639008432972570679),(1121,1071985366658236554),(1122,8080516178031825715357),(1123,76171218835662161023672476),(1124,3121467),(1125,1071985919098314891),(1126,1139543212648317098),(1127,6789108968389319221384),(1128,15972261927),(1129,102262299353139),(1130,18136064262251954405949466),(1131,1139544862318485724),(1132,9335052420824927125704),(1133,8191340775256492564627),(1134,1117027414004408500),(1135,1925342),(1136,139102986403957),(1137,3481963),(1138,1418692713071067178),(1139,139104060407989),(1140,130857789923498),(1141,1071959527598170251),(1142,15973458093),(1143,1139541563447935149),(1144,15973302441),(1145,11585073225236054728730),(1146,76470461755878696518049929),(1147,869287647553618056),(1148,15973294246),(1149,562985691509047338),(1150,9335137998565105172637),(1151,134156728000690),(1152,134702859387048),(1153,1139544860908855483),(1154,14020088508102268911676),(1155,15973408937),(1156,1094495120404332698),(1157,1089973376687415465),(1158,121510599164104),(1159,74962293218737005958660296),(1160,1121528813870252208),(1161,9298280542513307295960),(1162,8634112159971199967296),(1163,9335137999663073304749),(1164,9187577558973267247304),(1165,1121515067424448672),(1166,36573880323514957748928556),(1167,576520133112717354),(1168,106115020226720),(1169,1958115),(1170,265742618007535656),(1171,1135043461982617789),(1172,136355885326525),(1173,4239479217460481894408915371786376),(1174,1094477526070509718),(1175,1094477526070542490),(1176,869297544030929050),(1177,106115221528733),(1178,139104060407869),(1179,547222696003848361992449523848),(1180,1121530462131003561),(1181,5111783787408652625982233968566452),(1182,133605831188693),(1183,1121530462063894697),(1184,136905573990569),(1185,999917328870744214),(1186,999919527894032538),(1187,1288077326546059289),(1188,1094498968359362743),(1189,130304208887976),(1190,579421831558026406500090994720),(1191,563016481593032760),(1192,576511335945879578),(1193,8929282592500579123370),(1194,409873750612836370),(1195,544759209185973713952929161356),(1196,15772115113),(1197,8634076146574324023500),(1198,11806618837439822102560),(1199,576496490458316832),(1200,76473708761184222754242733),(1201,13356005721448725102666),(1202,122607828861097),(1203,869298094524833945),(1204,409875400417181768),(1205,74961592138866218083991577),(1206,1558304301117038621),(1207,1288061931168702486),(1208,1099011914909311159),(1209,9335110969819709972653),(1210,136902151053472),(1211,70370891874326),(1212,909820593754554507),(1213,3408000),(1214,563013732679901244),(1215,576509136654090262),(1216,576510784042172438),(1217,3408064),(1218,1040432130579177622),(1219,100616656593031),(1220,869297544769020057),(1221,576509136654090295),(1222,34759827313132582266470429),(1223,576493741612089370),(1224,576493191252230170),(1225,72846562344916120266678432),(1226,8486502191785355919560),(1227,9335137998013873062076),(1228,1071985919098839179),(1229,1288077325875019802),(1230,576527279736946744),(1231,9335137998014812389545),(1232,824256049930616982),(1233,129207784661131),(1234,116010826260627),(1235,15772475614),(1236,9187550532427432263849),(1237,1121529913046130869),(1238,8781695141208057913558),(1239,134702725243034),(1240,9187573055923462799573),(1241,1139547611231781084),(1242,1080992019110232231),(1243,623997044361407791257462669479),(1244,1121529911972389045),(1245,12953550881),(1246,1558296054712582203),(1247,4612231011162810408985),(1248,1860035030454779926),(1249,9298276039463033012434),(1250,1085496717779509424),(1251,1396163716999209010),(1252,7305707883242900865159),(1253,8781713157805590659276),(1254,75264635363083714307686570),(1255,106114683740217),(1256,1071983720075411639),(1257,1085498367919128681),(1258,10551947485560401297437),(1259,76473745663672971351752855),(1260,828762948696744074),(1261,1121530462130938039),(1262,1004420377198420115),(1263,133605831123122),(1264,16175128798),(1265,9335151511563212128460),(1266,1139513521673158810),(1267,106114483224733),(1268,1558314197728321565),(1269,122610178007191),(1270,1040432681274515591),(1271,576496490189815840),(1272,2777106),(1273,15973834925),(1274,6936682921528952782988),(1275,1004405533657432230),(1276,264944558653512676857186967592),(1277,1139540462862344379),(1278,106114684551229),(1279,1666466560019808338),(1280,106115221422141),(1281,1085473625619144864),(1282,9335174027361318961352),(1283,940909693458729988909940834361),(1284,562985691509030944),(1285,1121523865061171383),(1286,1139543212648267957),(1287,9335169527061367455956),(1288,9335052420824926757018),(1289,8781713157805590683853),(1290,139103053611165),(1291,576519582752784426),(1292,1139540462862213293),(1293,16174784685),(1294,73148203422957272563351750),(1295,75263602106724806187786394),(1296,132504104698016),(1297,9187550532427432255689),(1298,16174678059),(1299,1085498367919333552),(1300,76473450488743995547279570),(1301,1094504467595583690),(1302,7627107077052457967525339046019156),(1303,1139544311555875029),(1304,8191327264457341984921),(1305,1094498968963309715),(1306,183624683593798),(1307,8781713157805120503947),(1308,12953551005),(1309,1085496717980950733),(1310,15973703895),(1311,869298643475431581),(1312,8191322758108935299207),(1313,936861436059320456),(1314,8006823778428002705548),(1315,999917324843294791),(1316,1630361895557636173),(1317,599232500440088165882096926854),(1318,8966104026352293486731),(1319,1071983720075436198),(1320,1139516821147566234),(1321,76473524199153047258488986),(1322,986391685037965469),(1323,1089973926375932043),(1324,8781713157805590659281),(1325,1396214294534086678),(1326,103366643654795),(1327,63475173277808086433841299),(1328,1540287703315832914),(1329,132507124449449),(1330,7708107968796173888456230609363004),(1331,623994324130717185556325417147),(1332,73148535482366097423524041),(1333,132507124555945),(1334,121510733349021),(1335,936852638154465440),(1336,1071957328440672425),(1337,1540294300318351379),(1338,1121528814340047021),(1339,136903762043084),(1340,136903761952921),(1341,1121502421899804825),(1342,1139541013624946888),(1343,1121523865061171353),(1344,96718788498638895130804256),(1345,576949881964397217394233630870),(1346,8966117539901095518355),(1347,27448008731),(1348,626472924366146514227314466984),(1349,1139547609687875765),(1350,8929070911221921120426),(1351,1090000867967975594),(1352,1121529912375042229),(1353,576524531696156722),(1354,842273747780214938),(1355,134706416558269),(1356,824258249557745814),(1357,1139539913106366621),(1358,7969817691493806317718),(1359,936832844528934945),(1360,75264192524140601371189414),(1361,9187519004481060266153),(1362,576522881690370096),(1363,1117025214511497389),(1364,1085497268139327661),(1365,139104597278893),(1366,139102986346675),(1367,1288059731944095769),(1368,1067475172176052429),(1369,9335174031209609765079),(1370,792728652911714440),(1371,1094478076094898330),(1372,1121529911972421813),(1373,8781713157805590659273),(1374,1139544862318100653),(1375,106115422945453),(1376,819738705199775883),(1377,76473745663680668939780273),(1378,623997044324505297010300420268),(1379,8191340768109532520602),(1380,122608499982502),(1381,1842034374364004401),(1382,93696068076206599713513494),(1383,6368958884011645846577117779017768),(1384,7464543302034975121872213387386988),(1385,297140974715045566830726447156),(1386,1121529913046376658),(1387,1121529913046393045),(1388,8966117539350199099539),(1389,851282596369686674),(1390,1094477525197996179),(1391,1089990971155439762),(1392,74962256325246109492125894),(1393,9335169527061703000269),(1394,1121523315305160857),(1395,8966176092743834116266),(1396,1932092074401251350),(1397,1139547609419415733),(1398,1139547609687883957),(1399,9335174031760506552529),(1400,576493741612023834),(1401,616563963369134864528970277043),(1402,576524531696025650),(1403,133604757184693),(1404,9298280542513239957673),(1405,1058470172212830381),(1406,122608500007081),(1407,931005870027791523546487750760),(1408,116009685147786),(1409,1071986469458493579),(1410,133605830647955),(1411,122607828803734),(1412,129205167079578),(1413,1094503917571096746),(1414,104584701379487241295052822),(1415,13355960682153648021546),(1416,15973351467),(1417,11585627231761962852378),(1418,1288079524898250777),(1419,11806479223652350337056),(1420,96718788228419618550841369),(1421,102816485294234),(1422,1139531114798727325),(1423,1071987019214512304),(1424,133605831155925),(1425,1058466319492661387),(1426,72845861026347954937733259),(1427,1094503917571219669),(1428,12953542813),(1429,34457448275268036261675048),(1430,16175186086),(1431,1071984270166999209),(1432,1094478076094881962),(1433,8670987650769452613770),(1434,7121294495597609615513),(1435,106114214789273),(1436,14966808749),(1437,106115020071065),(1438,8892253978219376779400),(1439,106115557032093),(1440,1049465169229701254),(1441,128107668996300),(1442,1121529913046163637),(1443,127005405561001),(1444,103366643761299),(1445,130854837248173),(1446,1121529913448865973),(1447,977399328853729337),(1448,15973302311),(1449,1103514961828012178),(1450,130857789948077),(1451,517961791474073672),(1452,13356577678601401155658),(1453,8966135548799832473746),(1454,114852675792886373519163437),(1455,8486502191235264069766),(1456,130307900006573),(1457,11409866801),(1458,1094498968963571890),(1459,1094498968963571893),(1460,73450582456316567458594962),(1461,16174678186),(1462,127005942538390),(1463,65288783381671362860073107),(1464,1135039063399309484),(1465,5132066197314535787362824788246698),(1466,1071985915339841611),(1467,9335133493862006169661),(1468,11437499272096421175334),(1469,1089987120515678387),(1470,1076481271919165644),(1471,127244165443939071876202552),(1472,139101979648157),(1473,8634058074443668545626),(1474,9335174029561348718773),(1475,13651113095330943262770),(1476,9335174031210079281335),(1477,132506923581613),(1478,14966825133),(1479,133055739748507),(1480,16174817450),(1481,130854166020231),(1482,9335169527061367193780),(1483,100617260572807),(1484,8966104026351018393747),(1485,15772115120),(1486,132502963699878),(1487,130854434480282),(1488,102816283992218),(1489,2744448),(1490,4722911482202137485337),(1491,130854300237993),(1492,76473487157030168680571050),(1493,995415378779332754),(1494,9335151511013456052395),(1495,1071958977506754698),(1496,1139547061341700269),(1497,139103993348269),(1498,130854300287145),(1499,15973425321),(1500,9150449853946866901047),(1501,1139543212648366256),(1502,73450730043779953600913542),(1503,118209782366343),(1504,136902151184556),(1505,1058470171877269642),(1506,1089998668676251814),(1507,16175194339),(1508,1139547611231781052),(1509,6494028621053070229640),(1510,869297544769216672),(1511,9335151511563211866284),(1512,76473561182700542774050987),(1513,9335133471323024957600),(1514,130853696249991),(1515,1071985919098699963),(1516,1071985916481314985),(1517,1121502421899878560),(1518,601707171555927807610074914994),(1519,130857387294855),(1520,11409891463),(1521,130853696102535),(1522,1139540462124204220),(1523,1080992019110371495),(1524,9187577558973266985127),(1525,8191345281055142944907),(1526,8670969634721742692491),(1527,102816283836555),(1528,134702725259445),(1529,130307094585510),(1530,13577348635934797389872),(1531,7969898751338826875028),(1532,1139516821147680944),(1533,1121528814205984944),(1534,132503836164269),(1535,74962293209714411527602344),(1536,1139547610761617589),(1537,1071984817372373179),(1538,9187577554022981533865),(1539,1558304301117038618),(1540,16174973137),(1541,1085473625686319257),(1542,1139544860908757149),(1543,1558304301049856026),(1544,886434588447054839993682411584),(1545,981896331680506002),(1546,7416487440071771127979),(1547,16913465473),(1548,9335151509361906786461),(1549,1121502422369714342),(1550,224307956056145),(1551,1071962826267230347),(1552,136349643120727),(1553,1094498968694833299),(1554,134704335896755),(1555,132507124957357),(1556,136353804386393),(1557,101716906614955),(1558,14899617959),(1559,1892574),(1560,999905232766304423),(1561,8597218688323234226386),(1562,139101174431917),(1563,1071962826535731373),(1564,8929061902373466046630),(1565,11812519979),(1566,869298094256513184),(1567,130857655730349),(1568,15772024971),(1569,130857521512617),(1570,15973818537),(1571,76171514199768713148104873),(1572,1044952773643403353),(1573,1053967119455453351),(1574,65288783476248604570755208),(1575,119311374590104),(1576,12953395353),(1577,8781686107067009785990),(1578,9298276039463032750258),(1579,8929061901821495361671),(1580,13208386729564038815782),(1581,130304812941480),(1582,1139516820879220912),(1583,1094498968694874259),(1584,869298094457921712),(1585,8634076146574324023435),(1586,1974494),(1587,100617394946215),(1588,1071957328709157036),(1589,576517383058546710),(1590,15973351463),(1591,8486502191231237406803),(1592,7453326872378002735243),(1593,8191345281055344517259),(1594,9150670558927856787632),(1595,4722884429266077171738),(1596,128108541304966),(1597,95119232614534),(1598,9187577558970179969174),(1599,74962256325246109491724454),(1600,1071962825998835872),(1601,1094498969097773234),(1602,1121530463808970936),(1603,1053967119656853683),(1604,133056142033035),(1605,76171182144862937689718954),(1606,76473450493254742402875596),(1607,9150639029324163661929),(1608,28723617905),(1609,1053912687723634714),(1610,16174768301),(1611,3394610782212584636438),(1612,106115557187752),(1613,122610243788823),(1614,968375087236792473),(1615,1139543211641249949),(1616,9335169527061702738093),(1617,1139541010403442861),(1618,12886147105),(1619,9187347838004714799261),(1620,842273747646120104),(1621,4722776342875020197913),(1622,13208413754460270772299),(1623,1004408832326557869),(1624,1080992019110371496),(1625,136902151209129),(1626,846853145309220564801958363154),(1627,2398342472199779450912),(1628,113643749955257346237980728),(1630,1099011914909573335),(1631,1094495120471548039),(1632,8191345281055143190685),(1635,869297544702091441),(1636,1094478076094898346),(1638,6899911046515666509959),(1639,122607828861063),(1640,8191349782456284315798),(1642,5132063722038993922395282962063532),(1644,76171182144862937689759914),(1645,130854166069417),(1646,1121514516997619865),(1647,127005942538418),(1648,7121285486749288890539),(1649,563016481593065532),(1651,1058472918978617513),(1652,62476251402708055010567876863376916520),(1653,11437499272096421175318),(1657,100616656593046),(1658,119857236893723),(1659,1139516821281865896),(1660,139101174472872),(1661,139104932995265),(1662,1139547611231748280),(1663,14630608971),(1666,1139516821147631786),(1669,1094495120403939478),(1670,1094495120404390089),(1671,28455182449),(1672,1396163716999208998),(1673,1288061932712206361),(1676,1139544311555645621),(1677,11806492703664571342873),(1678,9298240007917839073450),(1680,118207768879242),(1682,1121498024188764299),(1684,1139544860841705629),(1686,837769598330101899),(1687,544971292731113504),(1688,12953551008),(1692,1094503917571096749),(1693,6936696433977169379421),(1694,1139539913039372445),(1695,1630397080600928330),(1696,13356514662841301426250),(1698,297140974715081595626671513649),(1700,6863017558368784269427),(1701,846779546430816403),(1702,9150666055327894225062),(1704,1094498966614499475),(1705,129207314391179),(1706,1914089222441812010),(1707,563012083009732650),(1711,8892402629446632841386),(1712,576510784109502514),(1713,8966135553199758000274),(1714,11585627167990221250586),(1716,130857387294889),(1717,1072128011601178248840797937707),(1718,24764194929),(1719,1121529912375124149),(1720,923334691372900488),(1721,132504104640691),(1722,139100905865373),(1723,12081045676),(1725,132502962659367),(1726,921139219441970303187357696050),(1727,1121523864255791257),(1728,1139531664621674667),(1729,1139547611231649980),(1730,4722884429816101527578),(1731,16174751913),(1732,13872496542763753201720),(1733,13873054991866326212664),(1735,9187451432341821718685),(1736,9335174031210683621558),(1737,1139544860841803964),(1738,950361788171845811),(1739,1139543212648169648),(1741,1071985917487882413),(1743,12886179873),(1745,9335137999664952344752),(1746,797207507151290400),(1747,9335147007963584495797),(1749,9335174029561348661427),(1752,4722884455657577725994),(1753,103916131229862),(1755,8966135548799832473751),(1756,869298094256488608),(1758,106115221422237),(1759,6899906535768945041547),(1760,15973441709),(1761,130304678666394),(1762,15972311079),(1765,75264524673617020665036969),(1767,15973294215),(1768,1121515067961442473),(1769,1121528813870096557),(1770,16175161531),(1775,1139547609419391129),(1776,9335174031209408135340),(1777,139100906021032),(1778,1139543211641364653),(1779,8892402614602017669289),(1781,6899906536868456636566),(1783,806214706070511642),(1785,8892402629997260775591),(1786,936861433173614728),(1787,102814874558598),(1788,65289927079803932852248712),(1789,119857237680263),(1790,1139543762806513837),(1791,134702188298408),(1792,837769592356388891),(1793,1121529912375025817),(1794,39216688545572550453213186462837874828),(1795,66196547657538609962229900),(1796,55617266144289887205113992),(1797,9335174016363987919017),(1798,120407060603014),(1801,1094492919233421465),(1802,65288783476248604570755222),(1803,87970326577201),(1804,936836693960515720),(1806,1040455773703315625),(1807,1094478076094881946),(1808,851283145454321821),(1809,111829881506892948957519927),(1810,76171219038350535755800752),(1811,9003105606937009897652),(1814,986403777450582091),(1816,1139543212648112304),(1818,98967926169768),(1819,128105185681579),(1820,14966718630),(1821,1139516821281800360),(1822,9335151511563211907253),(1823,106115489988761),(1824,133605830926517),(1825,8707854107422429159561),(1826,1396214296614469687),(1827,1139547609419407541),(1829,136902151053469),(1830,869298094524965024),(1832,69521425950599285541626006),(1833,9298276039463033053394),(1834,12953428125),(1839,76473745663680668939780263),(1840,4722911480553876947000),(1841,1103514962096447634),(1843,76171219038350535688724649),(1845,73148203436467520950984854),(1848,9298276038912739868732),(1849,869296445190471852),(1851,8486484144393913065499),(1855,842273747645841542),(1858,9150666051479267508390),(1859,9150666051479267631272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441957,get4 s2441957 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441957 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c412a82b30649 0x32ee18c82b702da 0x382521c39f1485 0x4f45fb401d803a) (w 0x365c0c0881a97ef 0x37c1bc890c9037 0x3d408f437981b6 0x33160a180569987)) (q (w 0x61e0c3857d00a1 0x2f5a278c7c909e1 0x12cc549457d8ad6 0x2e4c4838e349527) (w 0x188c73f8213199e 0x2f5e23784ae9727 0x228631188a114b1 0x1e7a09cc1390ef1))) (q (q (w 0x1c4c3d048899112 0x15b43cf87a50f0e 0x23c15b87f70c4a 0x39fc056825f04c2) (w 0x73a389c2211726 0x984389884719c2 0x254a389c21304be 0x2e1c3a34953873e)) (q (w 0x7a40f1814e970f 0x98410981cf1727 0xfba389c713033a 0x10ac26f44018802) (w 0x333e31183571997 0x100656f84010bf1 0x1a12547c38b151d 0x2b7e0998d9f01f2)))) (q (q (q (w 0x13228ec51d0ef1 0x3e444e4cd38266 0x232c28d4cd78202 0xcd228dc6230346) (w 0x79c5384cc7998e 0xb141098623029e 0x1d92538ccaf198e 0x39cc5384cc7833e)) (q (w 0x319a109ccaf0426 0x99442887338e66 0x32bc0a742138426 0x84e109828f0512) (w 0xa3e3118a3d00f5 0x2202428c1631591 0x220649e85a308d6 0x2a62378c6f117e9))) (q (q (w 0x188c61b4a71842e 0x188c3274c3783c2 0x1cac564464f83c2 0x111422388488e57) (w 0x247c29a899d0c66 0x62c0cb87930f42 0x1e1c04881d3095a 0x1da4311848f12de)) (q (w 0x24472a87428123 0x1cc43d387cf0cbe 0x21440f083390266 0x30dc1368291171a) (w 0x84c0a688970f46 0x188c39540918c9e 0x193c04881e1029a 0x11d45818b008123))))) (q (q (q (q (w 0x188c7208af70976 0x1fd409981308523 0x132425386df017e 0x1e7c3d088890fce) (w 0x27643678730891f 0x123c29489990316 0xd3414887a5097a 0x188c256878701d2)) (q (w 0x1d0c18282d70ed2 0x1e7c6d981510606 0x8f4133808f19be 0x84c57e814f0512) (w 0x27ac4ed42918122 0x305c1728e70891f 0x99c1488793091e 0x8f412587a90e86))) (q (q (w 0x1da416b83050606 0x84c57e814f0512 0x7b463042918122 0x24457e814f0522) (w 0xb0e0c582c28523 0x25bc32c868b1625 0xcd43a182d701d2 0x188c09981ed0282)) (q (w 0x53c14482130ed2 0x123e047809115fa 0x1e7c3d38d6d17e9 0x36cc125887f17d2) (w 0xcdc3d487a303b2 0x14c43aa80bf0676 0x2bf40a782890522 0x76437840bf8122)))) (q (q (q (w 0x31f463087a710ea 0x90411e879f0f46 0x123c1338b6d1ae6 0x2bf40a78289017e) (w 0x24604882910a62 0x2fe0ba850d1871 0xa260478def04cd 0x26c464284550551)) (q (w 0x5342b28a750b8e 0x22c40a742918292 0xabc548445582ee 0xabe14682170b92) (w 0x58c2b6810f06ad 0x64c5e08334821f 0x99a247c1d31932 0x482264c2690f1e))) (q (q (w 0x174471e450d81ce 0x2d345f38c1a8c9f 0x72a367c2171ade 0xa244bb46df982e) (w 0x1c4c39982648513 0x13261498abf0992 0x306c378c71304d1 0x6d422a47138526)) (q (w 0x99c1358ab7125e 0x2a4c3c0426b8442 0x1cae15b877d0ef6 0x293a399c14d1751) (w 0x17f23aac56d02ca 0x364a3c0c2a7188a 0x9923c7c3410b9e 0x126473546f18de2)))))) (q (q (q (q (q (w 0x57414b86f09093 0x172c1f085a682bb 0x21d65088d9e90a3 0xcca43fc19503ad) (w 0x29524ccc1f90542 0x24415b49b18602 0x1e26256878893d7 0x220252ac5c50b45)) (q (w 0x50c4cc4881851e 0x2a4e2b28e669333 0x22d2211c28b0845 0x18ac54048b5800a) (w 0x2ade2b68bde9503 0x2cba564c5631abd 0xcfc4014afd8ada 0x2c0e5b08cc69007))) (q (q (w 0x1922589c2a31b95 0xd0409a46498c52 0x21e603b8878826b 0x3a011c3410045) (w 0x320c5ee400f827a 0x11be2378848965f 0x1e4a424c13d1649 0xadc193494d929a)) (q (w 0x52458943278632 0x18b63168e609627 0x30a592c5631919 0x18ac06040c38c4e) (w 0x189e1468a888183 0x1812011c3c70045 0x15ac26946058c52 0x18a607d884889a7)))) (q (q (q (w 0x22a2315c453197d 0xa465fd89110522 0x212634b84391381 0xb4448183ed0b4d) (w 0x4045f748a985ee 0x6e00d80149223 0x1824e0cde30c31 0xc944cd89c705ce)) (q (w 0xb9e34f87f50d0e 0x38d2544cdc51a21 0x13409481e9010a 0x1f6c06e4b61827a) (w 0x4fc61e4ba98082 0xb8c5ae4bdd9676 0x1b7c4f0844285c7 0x2440e544438122))) (q (q (w 0x32020e5c443112e 0x39c69d444383c2 0x2fa36fc46908c6 0x2fe0a581cb0526) (w 0xa4c27d8cfd0d11 0x2fe05f86898396 0x3341bb89d708b1 0x213c67e8b2104d2)) (q (w 0x1a243e081570976 0xa4c61a88df029e 0x15b43e246898396 0x2bac31382170022) (w 0xa4c1348c1b0296 0x189c40447c58396 0x20260e58293017e 0x31745fc80910d11))))) (q (q (q (q (w 0x1a260e582930676 0x24446f87c5029d 0x72c1498c3502c6 0x2fe3448809017e) (w 0x2fc37882131859 0x2fe0e582930d12 0x17da109c09111bd 0x1f0412087af1962)) (q (w 0x30bc05f82931276 0x72c3898c1b0122 0x211c33986708d13 0x1a2436787130426) (w 0x84e0e58091185e 0x240e582931aa1 0x30bc25d821302c2 0x92c61846738122))) (q (q (w 0x30bc33989b717d2 0xa4c05f82130122 0x84e04888df0396 0x220a264c4c90395) (w 0x1f243f984590f12 0x282c012805106e2 0x171c0e68037030e 0x92c49d8c1f029e)) (q (w 0xc05f8be902ae 0x50433882130992 0xa4c0f6833b0286 0x65418a41878396) (w 0x5040c38db3039e 0xa4c0f686710676 0x132410980bf0396 0x4464484de817f)))) (q (q (q (w 0x78442384fd0f5e 0x9a4433856d0f76 0x84c0e582931836 0x4605f8163017e) (w 0xa4c05fca1b10b9 0x1420c3c0110396 0x2c40148a77078a 0xa446f81a48053)) (q (w 0x99c4ed80cd004a 0x5840a78d730496 0x61c0ea81d3112a 0xcec42e85670122) (w 0xa4c00884c903de 0xe7c1c740118396 0xa63c58730804b 0x2bf2048cc451775))) (q (q (w 0x2c65c5814f09ee 0x2ecc0b98d2d18a9 0x53c74381971606 0x35a2066c4b90162) (w 0x2f0a0c3c62303d6 0x38dc2bf41cb8a36 0xe8c2a38a590b06 0x15840a480cc839b)) (q (w 0x272c5178ad70162 0x2c63118343095a 0x28bc2b081bd16a9 0x188c1a184ad1396) (w 0x1524535814e8427 0x188c1a189cb0426 0x48c05d4293895a 0x232c16943718266))))))) (q (q (q (q (q (q (w 0x2d6a1c7c6231666 0x15240a7829312b2 0x272c05888790426 0xd0c1a084ad0c46) (w 0x2c61ee89df1642 0x1e9c13d80930ff9 0xa4e3ac82138e62 0x3400987ef01c1)) (q (w 0x19aa006c0a70866 0xe7e0ce862318a6 0x22264cdc51a5d 0x21e4311800d073e) (w 0x305c1008b5b0526 0xf742d1840b15ae 0xd044ef8879145e 0xb7c6b044fd9642))) (q (q (w 0x1ea43c987690ef2 0x44110851b982e 0x277c1008ad709fa 0x4a227eca2f095a) (w 0x9e0858107004e 0x48a0dfc1bf0245 0x263c3a182d7027e 0x1d64582821305ca)) (q (w 0x1da4079801116b6 0x1de416f898e8427 0x1e4c3b480f30426 0x277c100828f0f52) (w 0x168c2058ad7182e 0x84e51784ad07ba 0xb5c0c3897d0f45 0x243a1836d0e96)))) (q (q (q (w 0x1fec364811d13d2 0x305c3d487a10f26 0xf742d185af15ae 0x89427e84ad0162) (w 0x2c651789df0426 0x64c17f88e90c35 0xd3c57084328427 0x188c4f183450b3e)) (q (w 0xc041b644fd851e 0x168c2f784328ac3 0x2bf40c08b468aff 0x17bc6e0814e8bdf) (w 0x8940048623033a 0x328c30d411d823a 0x66c0b945ef85fe 0xb3a0cdc6231196))) (q (q (w 0x1b1c17e88e31a7e 0xe143028469113a 0x1ea43d188730f42 0x176c279819b0f26) (w 0x53c5d080e70bde 0x16bc26b84df02f6 0x16b42d283cb084a 0xa3c2568623023a)) (q (w 0x65c573411d8162 0xebc1e186a28337 0x1b1c32188e30ae2 0x33fc30284690912) (w 0x3cc0cd88730f42 0x1e4c3b487a90f46 0x13cc1a284a7072e 0x12b42c48a2310c6))))) (q (q (q (q (w 0xf2c08e84c10162 0x53c27085a50b5e 0x109426f84d702f6 0x245a0cdc6230b5a) (w 0x17be30d83af9812 0x188c19f85570fe2 0x13d444b897a8cd7 0x19ac234834510d6)) (q (w 0x1da43d080f319fe 0x13d631184d70f26 0x53a335c0f3181d 0x137c26b817b09ea) (w 0x12b41e584250c46 0x5ec0cd8c55019a 0x16b421284d709be 0x2c414784ad0c46))) (q (q (w 0x274411340cd823a 0x474066842507ce 0x98427e419b8c46 0x154c2ab854d18fe) (w 0x20c227ac1490c46 0x13d430d81b50376 0x13d614786230b8a 0x137c2f8842b04d1)) (q (w 0x17f2215c62309b2 0x135a338c41f09a2 0x97433884d78afe 0x168c311842b04c2) (w 0x57c66582688857 0x176c27a814f1c3a 0x33405886230856 0x53a215c19b0b46)))) (q (q (q (w 0x136626c84f5988a 0x5242ab85ef18fd 0x293c1a285c509b2 0x168c058828f0c46) (w 0x23b40a744d98336 0x15fc27b8df28aff 0x1bac1a285510c36 0x13f42ab88ee89ef)) (q (w 0x13dc0ad814f1766 0xa3c31185c509b2 0x2d6c03785a30162 0x33408e819b0856) (w 0x135e31184d689b3 0x1dbc39e80eb0c09 0x3ae3b387750eda 0x6dc093889d129a))) (q (q (w 0x12b4147862303a6 0xaa40f08b8d1376 0x1e7444388b88553 0x22746cf80eb19ea) (w 0x23b409344f7894e 0xaa453f84f70086 0x9b414784ad0c46 0x5ce0cb81728087)) (q (w 0x5cc02185551021 0x12b431184d10ce2 0x188c4614043883e 0xd1426b804302e6) (w 0x270c5518a23029e 0x2c14034806f09b2 0x16bc2158b5b000e 0x334100819b0b46)))))) (q (q (q (q (q (w 0x2c42568623023a 0x1041bd89ca8087 0x1cc46558768819b 0x53a08ec7930eb2) (w 0x38dc66c4173987e 0x188c0b9419b8c46 0x222c611808a82e7 0x66c62281728553)) (q (w 0xe94293419b8c46 0x1421bdc6230762 0x53c450837b03d2 0x17f453b83a3032e) (w 0x33621bdc4ad0c46 0x5ca1d2c6231856 0xe9631183a5176a 0x7540cb817f029d))) (q (q (w 0x29dc227880d0746 0xe942fe881d06f6 0x5d44e4437b8c46 0x66e0cd837a874b) (w 0x66c2ed81cb1c4d 0x197a0cdc0b1095a 0x65c68e437b894e 0x23c58383b1829e)) (q (w 0x66c311837b0ca6 0x42a1bdc4ad0396 0x2bec189442b9196 0x3360668126889f) (w 0x224066837106f5 0x317c21580b1051e 0x12b40e5844f0c46 0xec2066c19b0022)))) (q (q (q (w 0x66c06680a919e6 0x8942d640cd8c46 0x2ed42fe419b87ce 0xd142ed85031136) (w 0x25640f580b11c4e 0x7344e58549029e 0x336c31184ad019a 0x272c2a4814f03d6)) (q (w 0x12b431180cd039a 0x72e0ba89a0819b 0xdc60a4862318d1 0x270c12f85fd0302) (w 0x2c421084270b5a 0x97c0e5837084bf 0x6cc31181d684bf 0x6ce12f8e39029e))) (q (q (w 0x16b21b8c87f1185 0x1e5a1bdc261084e 0x1e7467a8329110e 0x204c0e980eb03b2) (w 0x440b08009032a 0x53c1e585af04da 0x188c2d685a504ce 0xdec12f8c5f13d6)) (q (w 0x367c256889d0366 0x146a1d8c0cd0022 0x12b420d8c250bf2 0x10ae12e82010022) (w 0x1e7467a8887116d 0x204c0e980eb03b2 0x16bc008816118f6 0x80421585a3029e))))) (q (q (q (q (w 0x27ac06686230762 0x22740d9825f18be 0xec60088d9f095a 0x1974215c2010a35) (w 0x4425685a504ba 0x31e4219425d8366 0x3374229881d0b3e 0x58412e85db0532)) (q (w 0x6cc1bd80430162 0x49c0ca810a84bb 0xfc0f188ed03a6 0xa3c2568623029e) (w 0x97404483b104be 0x128a044cc5f0162 0x23ac082425d8e96 0x884135814f04ba))) (q (q (w 0x97c0d9837b0112 0x226256862318be 0x22740758cf51031 0x62c0db8cd316c2) (w 0x3ae47681e303a6 0x1cb20d9c623184d 0x17f4136814901d6 0x3ac152811c81d7)) (q (w 0x74c0db804d0266 0x17f40d984a703c6 0x3ae256828f0c46 0x188c0e981b700a1) (w 0x106c07589b506e6 0x16bc2ed800516b6 0x5a40058b391c4e 0x10c06680890292)))) (q (q (q (w 0x176c53a81e30162 0x2c43118b391c4e 0x188c1b8400b8112 0x2e00580cd0113) (w 0x7840e881b50669 0x1d02075c623054a 0x24c4bb41b785ae 0x2a0e8c7590e62)) (q (w 0x1c9c48f400b9672 0x97625387930f42 0x23e212fc8f9029d 0x8c403043718c46) (w 0x129c5898c168463 0x97a1b9c623056e 0x14aa12fc00b0c46 0x22ac12e818b02ea))) (q (q (w 0x188c0a7817b02ea 0x2c066825f095a 0x1c0d28a628017 0xb5c51282c0819b) (w 0x21ac323898310ba 0x2d6c1e584690d96 0xe145db81eb019a 0x1e4c3d0876901e6)) (q (w 0x3362568623029e 0x3344b085531431 0xa3c3118e270b8a 0x224a066c00b0086) (w 0x5242a981e51366 0x2c021828f0c46 0x5ee3118c6902eb 0x97e1a28c091bcd)))))))) (q (q (q (q (q (q (q (w 0x5ec066437b8c46 0x3340f5814e819b 0x7a463440cd82ea 0x33ca0bac1490c46) (w 0x106c705417b8152 0x360c62d89b28763 0x6f44a5852a889f 0xa3c0a78b8d0c36)) (q (w 0x5d600581750947 0x2bfa268c4271b6d 0x225c3d187a70f9e 0x13665dc875089af) (w 0x1c7c38485af09ad 0x389c2e288970086 0x13de066800b02ea 0x1c243cf8cb90f4d))) (q (q (w 0x13f644b87a30e3e 0x1c74445836b10f1 0x1cc42d68b5b0866 0x1fb413d83cb0872) (w 0x1e843ac87690cd6 0x1e8c26887930f3e 0x25ec43584fd04da 0x12b42d785c5112e)) (q (w 0x171402184f70f4e 0x2c06681751c4e 0x1cc45d9860c819b 0x1c2465c84d704f6) (w 0x1d643d187a70e3e 0x33400588970f3e 0x5d671385af0086 0x2c1a0e6c1cd1649)))) (q (q (q (w 0x1cc409c8981011e 0x5ec00887930ed2 0x225c4e5854d029e 0x4e631184ad039a) (w 0x53c00480ad160d 0x186c29381b50716 0x317c09c83a30a96 0x3340e6828f02ea)) (q (w 0x4e631184ad0016 0x295416383b1089d 0x2c14780cd0272 0x113c20d8940819b) (w 0x2c14785c514aa 0x367c25687408273 0x2e9c00f80e082eb 0xc04162808b02ea))) (q (q (w 0x25c430c890305ae 0x2c414786230b4a 0x109c066819b0016 0x6e0ac801a8117) (w 0x188c478819d0012 0x109421380cd0336 0x4140db82d081c3 0x1fac6cf88f1033a)) (q (w 0x66c256800b0c46 0xadc0e84175819a 0xc0416880e7194a 0x5dc0c18014836f) (w 0x240db83a5066a 0x3840ba830110aa 0x109c066819b0016 0x386045859f084a))))) (q (q (q (q (w 0x167c07087e91259 0x22e06684270116 0xcfc2ae81a3071d 0x332070c00306b2) (w 0x188c5f1417593ee 0x5d60bb81748347 0x6de2d688050199 0x252402180a7073e)) (q (w 0x2ba163c0cd0116 0x22c4a482c70346 0x68e0f480cd0336 0x3860708dcf1009) (w 0xb1e30d86230292 0x97e2a881eb04bd 0xb1e311861b058e 0xc0417b8d9f0e81))) (q (q (w 0x2c14782c705ae 0x3344a485ad095a 0x22c0d184330086 0x97c07042c78162) (w 0x10c0a4828f0c36 0x16b40d184330c46 0x12b400580cd0116 0x341ac40e18162)) (q (w 0x38418082a906d6 0x5d40d18433058e 0x2c4311808b0b46 0x36066800b0086) (w 0x16b431182c511e1 0x22e066800d0836 0x3860828dfb073d 0x6e00d841b036d)))) (q (q (q (w 0xb4c0ce841f0842 0x3420d894901c2 0x22c25680430336 0x297400d4043819a) (w 0x3420f84210086 0x226a00dc0cd0116 0x116c19f855d03d6 0x2c431189590036)) (q (w 0x340a48139019a 0xa3c005808b0c36 0x34109814e801b 0xa3c311800b019a) (w 0x3659c814e8017 0x3ac15284cf0bf9 0x305c4bd401b88a6 0x25344de801b10d6))) (q (q (w 0x1e8467f8e55113a 0x5cc25d87930ed2 0x44005814f03c2 0xce200dc00d095a) (w 0x6c09981f3171a 0x32c219401b829e 0xd1415680d7069e 0x166c2e584bb066a)) (q (w 0x360c2a68557037a 0xc24417861b0c32 0x53c14780110036 0x7044d9401b8016) (w 0x239416040439b06 0xb7c07981d30316 0x1da43d08779070a 0x12c40f187930f52)))))) (q (q (q (q (q (w 0x1e6c13b8a808117 0x128c311808a8163 0x2c0a7800d0036 0x78c0b9400d895a) (w 0x1f32006c14f001a 0x329408e401b85be 0x2260b180888117 0x241a065c1e31881)) (q (w 0x35e00680cd8c46 0x3860f4862317a9 0x233a075c3710019 0xadc04541058146) (w 0xc4458f861a8273 0x12b43118139020a 0x3840048149051e 0x2c075817702f2))) (q (q (w 0x340f48c4101ae 0x3ae00681e91736 0x12b415b81050115 0x22e006817902ee) (w 0xd0c2ed842b0b4d 0xda41e44139895a 0x1143ed80510866 0x514051881d0272)) (q (w 0x5dc0bc808b1796 0x188c6228b9b03aa 0x241f380d70292 0x340f48c4101c2) (w 0x1f6c6fc404581d6 0x22e225862e80a3 0x1b46528b090239 0x12b443c84330146)))) (q (q (q (w 0xd6400483e7056e 0x27141bd80e10682 0x35c00584b9008a 0x3ae00681e91882) (w 0x32942d382250239 0xdec075844d080a 0xadc2568045138a 0x38400483e701ae)) (q (w 0x11600681e91882 0x26cc045893f14f9 0x22e006828f0b8a 0x1bf206bc1eb12c9) (w 0x12ec00680eb8c46 0x11600580450273 0x2c00681870975 0x4cc5d3833a828b))) (q (q (w 0x114311800d03f6 0x5ce0a2800b0a42 0x264a0bac0110239 0xbd40ba813302e6) (w 0x11431181fb095a 0x7420b9c00d06e6 0xdcc0b98029111a 0x12b400680450022)) (q (w 0x1b0c2908b9c82e7 0x5cc19a8177030a 0x2c006814503f6 0x30220b9c0450c46) (w 0x5cc40d88d70b96 0x5ce0a2800d051e 0x340fd899f0289 0x25644634175808a))))) (q (q (q (q (w 0x5cc150884b02ea 0x516022800d028a 0x5ce0228c510019 0x194c046808f00f1) (w 0x18542ce865f0b96 0x241f381d30a42 0x4cc0838c4101c2 0x188c19a833b0616)) (q (w 0x225c0b9828f095a 0x134c0f3808b028a 0x340a480450016 0x3431181e7176a) (w 0x22e0058139008a 0x11a2046c1390015 0x3cc10489550d62 0x10343b48447088a))) (q (q (w 0xa4c3e782f5137e 0x392c0a083390f4e 0x1b2458a874303f2 0x1f7c3fd86ef0c8a) (w 0x1d643d187310f52 0xdcc04684b90f26 0x440a281730116 0x103c005800d008a)) (q (w 0x28e2005c4ad0b12 0x3294264400d8606 0x9643a1800d0ef2 0x1cc413d8093162a) (w 0x1c7c32087fb0c8a 0x1da40cf825c801b 0x75c35a81f10316 0x5443d48dc503aa)))) (q (q (q (w 0x2572022c77904b2 0x2ea2045c7791b3e 0xbe41b681290032 0x4f40058085051e) (w 0xb7c0798d64811b 0x191c04687690d6a 0x11404787790c42 0x1d6438f8641001a)) (q (w 0x1a5c04586230016 0x1ea425687930fbe 0x11660b87a71086 0xf2c3b48af70fc1) (w 0x301c23282e50f42 0x2cec44e8743111a 0x1fec364800d008a 0x1e9c00586230eb2))) (q (q (w 0x12b43c987a9182e 0xb5c2eb8768801b 0x1a5c192808b1502 0x32943bc82170fbe) (w 0xa1c0058e130022 0x4470987790e62 0x2c60b87a9001a 0x1a5c318400d8f4e)) (q (w 0xadc13388430fbe 0xc1412184271b3e 0x270430c85a7061a 0xa3c00685cd155a) (w 0x1612006c00b0296 0x2c1478aad10e2 0x25dc03087fc808b 0x1cc465280931956))))))) (q (q (q (q (q (q (w 0xadc136829f0eb2 0x106c6b785f91522 0x172411785890b4e 0x12b43c9800d0016) (w 0xadc00d87788117 0x4746b984a68037 0x1cc400d83370266 0x1da43ac865d01e6)) (q (w 0x86c10b823b047a 0x172402287a90116 0x2c2568793001a 0x3605180788017) (w 0x221c39e82ed0ee9 0x1162e68c0c8037 0x1a02013c0270245 0x252c297407985be))) (q (q (w 0x1fe4004408b8a4e 0x1d6a046c28b0846 0xe345264107813a 0x516100871a8273) (w 0x5ce2a6889f1791 0x5d625c89a90115 0x5e62e489ab08e1 0x1054209834d020d)) (q (w 0xaf40d48190820f 0x68e1ce8490830f 0x2ad20dbc0811985 0x21044c141c18032) (w 0x2a414c8a8283d7 0xd3425986d283e7 0x38c12280dc83f7 0x8962e289408427)))) (q (q (q (w 0x1a2c67589cf11e5 0x91632d86410cb2 0x311212fce010ead 0xa644f6428f8c46) (w 0xab6123857a8553 0x2ef2163c90900f5 0x37aa172c0050016 0xa745e6431199e6)) (q (w 0x894121814e869f 0x2c12112cd83109e 0x20542fc436b8972 0x1db4259876a86e3) (w 0xffc23984a486e7 0x2c221bdc6190b46 0x10c112438f900a 0x15145098b24844b))) (q (q (w 0xbc470f439f8ac6 0xec61788b30874b 0x104e59387d90689 0x170a20dc56718e9) (w 0x22245ac44258e06 0x1d12213c7a30f42 0x1052215c7b305da 0x1f2c3e944458d7a)) (q (w 0x1462b44479502 0x11961458e0888b7 0x358c03a807104d5 0x752038c2211292) (w 0x69456280031682 0x21740f781d3036a 0xeb42c341a58ace 0x446cf4473874e))))) (q (q (q (q (w 0x132672986a08947 0x322a052c0a508b5 0xf4c26a44d19606 0x2b6c49485a689a7) (w 0x13de005862489ab 0xd0422583dd1329 0x24c3e9444b8016 0x69627981a489fb)) (q (w 0x53a281cb350671 0xcec4908a03030a 0x196c5bf87a48a37 0x223442b8aaf0a7a) (w 0x1d0c3ac87310f4e 0x20ca297c601182e 0x14bc0498b9d02a2 0x2adc3ac8731111a))) (q (q (w 0x2f040a7855f048e 0x2ca409984e10022 0xcb413681430ace 0x117433d81850a36) (w 0x64c5b541858c02 0x21720c2c1850a37 0x180433d81851806 0x19f43d341858ace)) (q (w 0x16fa297c7590e62 0x2b2c2c6853d8e06 0x14cc170851511f6 0x18843238d0f11c6) (w 0x14f22a4c2df12fa 0x2b4c2b9453d9596 0x145447d85490b1a 0x343c471864305c2)))) (q (q (q (w 0x25f41fd86210c8e 0x14cc060839b05be 0x15241b189f88a93 0x15d42b982730736) (w 0x1a7c68786430d6a 0xb7c4be83fb0c42 0x1342060c5330182 0x33021b1c19f0ad6)) (q (w 0x17c23444d1893a 0x1fec36480f112ee 0x6160f781848a93 0x35fa25ac4ef0969) (w 0x67c379454d853e 0x15ee71889968aab 0xf561ea809b1619 0x198a2bfc23b1079))) (q (q (w 0x102c0e144f389e6 0x16162bd8d968817 0x25dc4af82b50ff9 0x32d22c6c319056e) (w 0x443bc459b8d6e 0x12041bf82b88b3b 0xae6508849d0796 0x62c240883505a5)) (q (w 0x14cc4b1851506fe 0x16fe2d8897c8b3f 0x1f0a2e1cba30db1 0x15da2ebc2d70636) (w 0x2a022f7c5e9063e 0xaf2302c2df140e 0x1a1c3238b791af6 0x2d943d2462f8416)))))) (q (q (q (q (q (w 0x194e66a8bce8c87 0xb2c0a785cd1151 0x13dc0ea845502ee 0xbdc19a8b4b03a6) (w 0x157419f835488ab 0x2cbc00489fb002a 0x157617b82cb160a 0x201400a8c1506a9)) (q (w 0x44059855d10a6 0x53c0c181771042 0x67417b83351a32 0xcd40a78177039e) (w 0x34642b382f71736 0x2952059c56d1246 0x228a1aacd8307da 0x64c49883551072))) (q (q (w 0xcd400889230166 0x2f42059c45505ee 0x7840a783b10b9a 0xbdc05981ef03ce) (w 0x22c45eb82ac8167 0x194c2b38c6509b6 0xcd42ea8877033e 0x2cc17b801103da)) (q (w 0xd540c9873286ab 0x21ba059c0110166 0x44453b837b0996 0x17145e48d83075a) (w 0x29445c28a8d09ee 0x129c44b82f70166 0xada088c2b70022 0x443ac43559932)))) (q (q (q (w 0x30140a7437b856e 0x171452a83ad8976 0xc2456d822900ee 0x4444b84a705ee) (w 0x344a03bc23d056e 0x1da43a180e9104e 0xdec15b82f10606 0x16b43d2422985ae)) (q (w 0x136e67c82b68997 0x157615b84f70165 0xadc5ed8cf70671 0x91427e45ad894e) (w 0x197e15b809301e6 0xeb643185c50759 0x1112331c5cd1c79 0x152c48646718796))) (q (q (w 0x17dc30b861906ee 0xadc14e83050ba2 0x17465e082b686ef 0x7bc339c5671b45) (w 0x1e9233dc2b7112e 0x169c04b876909a6 0x1d643c380b31852 0x134e39882b70022)) (q (w 0x214c0738c6d1065 0x1e9432f80930ed2 0xffc3c984d309ee 0x443ac8345107e) (w 0xce4099826d0ace 0x91c6b9855103de 0x53c605873110ba 0x19ec44b82b70aa6))))) (q (q (q (q (w 0x91c30c88970bda 0x19ec2a9814f10ba 0x16a2269c897056e 0x10ca2a8c2b70022) (w 0x440b48be30026 0x2cb42b382b703de 0x214c4818b8f09e2 0x134c2a880b30aba)) (q (w 0x21740a78d73048e 0x159c15b81ef0b0a 0x361c44b867b0aa6 0x4e15b889710ba) (w 0x7846598b85029d 0x10ce15b801319f6 0x162432f85d50ed1 0x134e15b80110eb2))) (q (q (w 0xf2c3208a5b103d 0x1da427e8c970cb6 0x360c40b84870222 0x24c26987a50b8a) (w 0x440a787590e62 0xa741368cfb1966 0x4cc0098335054a 0x10ce15b84330672)) (q (w 0x171410088ff03a9 0x19043d2815104ae 0x3a432d82451066 0x4cc0f087691a26) (w 0x1cc4049826d1076 0x193c0a78c35054a 0x4c67d87591966 0x442122c2b70022)))) (q (q (q (w 0xf2c5be41118326 0x19fc37a81d30b2e 0x155c0dc820b19d6 0x186430d87a50b5e) (w 0x9143a1849d0086 0x1cc404981110ed2 0x78461a826d054a 0x1e4c327814f1076)) (q (w 0x32cc00884330eb2 0x44615b801319f6 0x91615b8bc10025 0x2baa12bca7715d5) (w 0x914088801306ee 0xadc0098cb3029e 0xadc088856b059a 0x53c04888968027))) (q (q (w 0xadc00983050612 0x311453f40918ad6 0x266c398878708a6 0x4cc32282b71a26) (w 0x3a4008875917b6 0xbdc3b4830b0e86 0x2dca088c2b70026 0xb043d2818b1b22)) (q (w 0x3a4088869111e6 0x2f043ac87690e86 0x440a7809119f6 0xc14185830905ae) (w 0x15ac15b801305ee 0x4c1828309108a 0xc244224091856e 0x44615b8013060a))))))))) (q (q (q (q (q (q (q (q (w 0x63402f8235117d 0x1bdc28a85990b2a 0x2184347868d11c6 0x5ac16b88f311aa) (w 0x12cc10581510a62 0x7540ad879f0f42 0x225c2b38c430b02 0x4c26d81110122)) (q (w 0x1794074874c848b 0x4c18586dd18b2 0x18fc21242c1856e 0x6341fa85df046a) (w 0x1be415e85990b2a 0xb5c30082c10d1e 0x1e4a11ac4b30026 0xdfc23083cb0906))) (q (q (w 0x1b9c37d85130b32 0x91407382350c5e 0x1e8416b820b0966 0x544309853102d6) (w 0x16040ea815b0f3e 0x24444b85671886 0x5ae00984db0222 0x5ac11ace270f49)) (q (w 0x16040ea8c4b0c1e 0x225c2b384db1886 0xbdc04883090222 0xadc0098011060a) (w 0x1e1c32e873082d7 0x16542d7899b1a26 0x12cc105868d0dee 0x1e8425f87010f3e)))) (q (q (q (w 0x1e9447986910c8a 0xb5c0488077075a 0xc2c3a185ad0266 0x5ac67d814f0ba2) (w 0xadc00983050612 0xc2c3a180e90222 0x1da41bd82b70026 0x4e15b801305ee)) (q (w 0x2e4415b4077982e 0x129a048c013094e 0x54c49241118026 0xce40da8bc082a7) (w 0x7bc04880770676 0xdc43d2416b856e 0x64c0088370848b 0x21742b385810be2))) (q (q (w 0x6e45fd84bb036a 0x1dc08882b703de 0x2eba160c091032e 0x1a0c36e8c5902a2) (w 0x64c3b4819519d6 0x138413681970f42 0x2fec3cf85670b02 0x1cc404981ef0372)) (q (w 0x2440da885d054a 0x65603b837b056e 0x4440ca82c10f49 0x17e417d8900832b) (w 0x7bc03b85d1066a 0x18d2160c2b70222 0x7bc048818b18da 0xdec04e8567056e))))) (q (q (q (q (w 0x8461088354859b 0x8420cac1950581 0xadc0f780910026 0x2172108c0770ace) (w 0xadc0da81b90be6 0x6e60ca809100ee 0xcd42808af7029d 0xff40dc85d1158a)) (q (w 0x4c15b889b08b2 0x25ba160c077032a 0x8443b480e9104e 0x27419a874305ae) (w 0x4cc1bd85d1027e 0x4440b581b90582 0x1e1c048818b00ee 0x7bc2534111856e))) (q (q (w 0xb0600982b702d7 0xb040888567094d 0x319425341118026 0x44600981110016) (w 0xe843988229029d 0x62c088819508a6 0x6e42e883350122 0x24603b82b70ace)) (q (w 0x1da404882cd0f0d 0x174419a82d70422 0x1dc15b85670372 0x4c25381110f4a) (w 0x4e15b801302d6 0xf044b440778c42 0x53a088c3c30123 0x38b44b1416b92b2)))) (q (q (q (w 0x180c2c94195920a 0x1c8447185130e4a 0x1e920dcc013070a 0xb943d2421195ba) (w 0x1df42df877e8453 0xc7c4ce42b78f0a 0x1bbc27683c30aee 0x1782160c0130fbe)) (q (w 0xc8c13f82850a7e 0xb363558acb0026 0xa2172c1f11389 0xbee099877913ce) (w 0x211c2218bdb029d 0x188c58843558c46 0xdde311883086e3 0x1ed21bdc0131549))) (q (q (w 0xb7c15f43a1991e 0x3c41ea43ad81e6 0xf56608877e81e3 0x61a1fac1d906e1) (w 0xff60b8820b04de 0x5e2212c8650f49 0x152c12b41798972 0xa743278c010166)) (q (w 0xf8e1f187a48867 0x1e92116c5890459 0x86c3d24217842e 0x87610e87a48437) (w 0x1e9222cc5c90f49 0x16943d244618b9a 0x134e2d187a4894f 0x1e9226dc5a70f49)))))) (q (q (q (q (q (w 0x12e43d244ed8b56 0x13f62c485d88973 0x12fa280c8050f49 0x16843d244bf8b12) (w 0xca600983288a7f 0x8aa191c0130645 0x16241f7422b8b12 0x15462e287a487df)) (q (w 0x17aa2abc5cb0f49 0x4c2f3455d8026 0x168600985e88b2f 0x1e921eec3dd0f49) (w 0xfa43d243e187c2 0xf9e1f387a487d3 0x182a2b8c0130ae1 0x4c2b945a38026))) (q (q (w 0x169600986068ae7 0x1e922d3c0130c11 0x171c3d242218442 0x88e11187a48b53) (w 0x15da192c0130649 0x24243d245778026 0x12f62c484bc8b57 0x1e922d6c58911b9)) (q (w 0x270c3d245c59292 0x172600987fc8b8f 0x262a2e5c9b90f49 0x162450745cd8026) (w 0x17562c48a1c8ba3 0x1b522ecca2f0f49 0x4c3ef45df8026 0x179600987e28bc3)))) (q (q (q (w 0x1c7a05ac0b50f49 0x4c4bd45e78026 0x17ae00987fa8bd3 0x1c922f6c0130e41) (w 0x4c51645f18026 0x180e00989908be7 0x1e92303c93d0f49 0x12543d2460993be)) (q (w 0x182e0098976892b 0x29a2309ca2b0f49 0x1f1c3d246218b12 0x193e55987a48c6b) (w 0x1e9232dca910f49 0x294c3d2465f95b2 0x19f600987228cf7 0x2c6233fc58915c5))) (q (q (w 0x2a143d246818026 0x1a265b487a48d07 0x1e92346cb670f49 0x11c43d2468f9712) (w 0x1a465a287a488e3 0x244a351c58914ad 0x162454b46b18b12 0x1b1e00987e68d87)) (q (w 0x1e922c9c0130b25 0x23fc3d246cb90c6 0x1b5662a87a48d9f 0x1e9236cccbf0f49) (w 0x162465046e7997a 0x1bce4b887a48dd7 0x1e9237cccc90f49 0x16245ca46fb9792))))) (q (q (q (q (w 0x1c4e2c48af88dfb 0x1e9238dcab90f49 0x4c4c7471d96b6 0x1c860098d1a8e3f) (w 0x1e92391cd0d0f49 0x4c3ff47259a16 0x1c6600987188e5b 0x1e9239ec84f0f49)) (q (w 0x26ac3d247419586 0x1d6e6c887a48e97 0x36c23bfcb0b0f49 0x4c578478b8026) (w 0x1e6e2c48a8c8f2f 0x1e923cece410f49 0x4c6c247b39a72 0x1f066d387a48f77))) (q (q (w 0x37f23e1c5891275 0x397c3d247c58b12 0x16de2c485b68f8f 0x1a723e6ca330f49) (w 0x4c4c0469d8026 0x1f7e2c488248fb3 0x1e923f0c5891495 0x1dc43d247e390d2)) (q (w 0x1f9e5cc87a48ee3 0x1e923f4cb050f49 0xdb43d2407b80f6 0x1e263c487a486db) (w 0x1e92201c4030f49 0x4ec3d243b5876a 0x1fae00989508277 0x1e923f7c5891789)))) (q (q (q (w 0x162448547f1925e 0x1ff62c488768ff7 0xfaa3ffc01313dd 0x29543d243eb8b12) (w 0x202643787a4900b 0x1ef2406cd6f0f49 0x16245a947bd8b12 0x6be00981ae9023)) (q (w 0x1c3a40ac01318ed 0x4c02d470f8026 0x205e0098c6a80b7 0x1e923eac0130fa9) (w 0x4c0844819969a 0x206e0098a168213 0x21b240fc013123d 0x4c56848258026))) (q (q (w 0x1bb600986ec905f 0x1e92418c01312fd 0x22043d242918522 0xb9e00982e6906b) (w 0xa22200c5890801 0x162439542898026 0x1e94009848c8e57 0x9ae13587a4891b)) (q (w 0x2a3a41cc58912a5 0x18ac3d248458b12 0x211e0098af48c57 0xb8a427c8510f49) (w 0xabc3d242e38026 0x11be2c4846e855f 0x1e92399c5890e65 0x10c3d2485195aa))))))) (q (q (q (q (q (q (w 0x15862b087a48087 0x1e920b9c1730f49 0xb1c3d248559bc2 0x5d60ba87a4858f) (w 0x1e92022c0450f49 0x4c4af444f889e 0x1e6009807890c3 0xa4a431c0131749)) (q (w 0x2c3d242938026 0x4e609c87a48017 0x74208ec0130239 0x66c3d241d18026) (w 0x13de27b87a48337 0x1e92432c0131b49 0xec43d243a5874a 0xdae1b587a48763))) (q (q (w 0x1e92209c4130f49 0x4c29744d589aa 0x21a60098c928a5f 0x116a060c0130181) (w 0x1624052445b8b12 0x89611287a4814b 0x1e921c7c38f0f49 0x162473144a98952)) (q (w 0x21be2c48b7a90db 0x14f2264c4c90f49 0x112c3d2453d8026 0x1c603887a48897) (w 0x1e922a4c0130a91 0x4c2e144cd899a 0x17be00985ee8b87 0x194a009c0130c09)))) (q (q (q (w 0x11543d245898b12 0x181633187a488ab 0x1e92329ce030f49 0x5e43d2466394e2) (w 0xaec0d4832682f3 0x9bc129863905b6 0xaee323869f04e6 0x1c423d2c1491159)) (q (w 0x28845e948718bc2 0xf8c242487385ee 0x21e62d885a090ef 0x17ea43fc27510c1) (w 0x15b46a645fb8872 0x220e10585c89103 0x221e2f684b31aa9 0x1a5a445c8c90b49))) (q (q (w 0x42c09248958bc2 0x138c62c410b80ce 0x189e0a58626912f 0x1cae3a9820b0e55) (w 0x16c434981a30b49 0x1a4e08d804c8347 0xde2191c8950645 0xc4a1bcc3430812)) (q (w 0x80426d43138376 0x1d4e25c88348813 0x1e2244ac3cb09a5 0x21042d2489b870e) (w 0x1bbc2b946998d32 0x210c43087789083 0x7dc2b38a26913f 0xeba450c83f0aa6))))) (q (q (q (q (w 0x186c24a8bb10aca 0x161a1d7c5531142 0x281427f88a195de 0x154437d84990376) (w 0xebe2a983af0086 0xf1e27f83c71551 0x1652454c553107e 0x173c53a425184a2)) (q (w 0x173e2b388a91556 0x1bac16b81bb0c5d 0x18be1d780770b9e 0x1eec31780e90e75) (w 0x1bac18782d7049e 0x1eea317c3af0b9e 0x18bc39f88a981d2 0x1bac18782d70f8a))) (q (q (w 0xbfc3b483af0b9e 0xebe1d785cf0dd6 0x17022e7c8d30b91 0x154c37585d1061e) (w 0x7dc5ff462f8682 0x211e10588468f8b 0x17942e787690822 0x367a2e7c7870f4e)) (q (w 0x4cc43d85531832 0xebc31785cf0b5e 0x53417f86fc8b9f 0x1bf667587688c5f) (w 0x173e2a9862f0b9d 0x2ffa456c30f1b3d 0xf1625285c1078a 0x7dc1e288fd1761)))) (q (q (q (w 0x155c30d83af0292 0xf162e785530c2e 0x2ea45bc1bb14dd 0x135426d806f06f2) (w 0x30242ab861507fe 0xc3c18482ab116e 0x93c2e783c505fe 0x4cc2a98149029a)) (q (w 0xaae18488ac8177 0x154c375807b0c35 0x210c1d780bb0556 0x2ee127813310f6) (w 0xaae05d8cfb1b3d 0x154c1e38a15193d 0xaae05d82ab06f3 0x2ec20f2c1e517f5))) (q (q (w 0x154c47e437986f2 0x2ffa1bcc379061e 0x52430d85c117ca 0xc240fa8cfb0aa6) (w 0x1eea0fac379075e 0xd7c6be430985ba 0x199431f86ff0dc2 0x19ca1afc26f04e6)) (q (w 0xd7c432886105ae 0x154c0d386010ade 0x179c37b86db0556 0x1f603e8b24878b) (w 0x17741e28c9506e5 0xdce1d784bd00fa 0x1df43c8818b0f35 0x1d8c3be82ff0966)))))) (q (q (q (q (q (w 0x93c03e83730eee 0x17b447184bd029a 0x1d8a1b9c3af03ea 0x18bc26c82d710c2) (w 0x1e521e2c5530dd6 0xbfc30d848712da 0xdcc3b587ab0e8a 0x17a443583c500fa)) (q (w 0xde41558553049e 0xdce25e83af03ea 0x39dc3a283090ef5 0x23345c1835e8613) (w 0xaf413b80ed0316 0x15bc16e870f11e6 0x12f415581a70c02 0x1dc323869f0416))) (q (q (w 0xc242f386f70db6 0xebc1bc81f506e6 0x185c2d7872a878b 0x1eec0c582d7119a) (w 0xf143bb80ed102a 0xebc0fa8553049e 0x1d1a076c373097a 0x1f45c343c58966)) (q (w 0x1f62a986170b5e 0x233413b83c506bd 0x1f416b81b510c2 0x1bdc18480ed0e7e) (w 0xdcc10585e70db6 0x69c300856f097a 0xebc0fa83790556 0x154c0f286ea80fb)))) (q (q (q (w 0xc26421863081db 0x210c03b869f0c61 0x3b46e9835f849e 0x1f41bc82ab0562) (w 0x154c0f240ed83ea 0x168434d832483cb 0x18bc076876886e7 0x1f62a9807d03ca)) (q (w 0x1de4076c27706e5 0x15942c084e10f4e 0x7d415585531762 0x1bec2b3891683cb) (w 0xe4411343738aa6 0x129425d84cd02e6 0x15e43e483a7048a 0x10c2a888a106e6))) (q (q (w 0x53412781e517f6 0x1f41bc83af0aa6 0x1c620b9c1f70562 0x129423981e583b2) (w 0x7de2e086070a16 0x7dc6f284d910c1 0x93c2b28bc70ef2 0xde415583af0292)) (q (w 0x7de0b9807d03ea 0x1dcc0dd89d301d9 0xaac2a98de50c36 0x3b443289d2844f) (w 0xe46127877309b2 0x101c25281e5100d 0x154c1c882ff0c2e 0x7d41bc82ab075e))))) (q (q (q (q (w 0x1de40b981f7044e 0xbfc3b441f783ea 0x5cc0fb86fb044f 0xd7a0b9c07d0aa6) (w 0x16bc55e837905fe 0x7de15581f502e6 0x1f24318826d0e79 0x1d0c1da83730d2e)) (q (w 0x185424382270f26 0x7dc55e82ff0aa6 0xaac1d781730b5e 0x5ce03e81f506f2) (w 0x170425283a70f89 0x186c30b86fb080e 0xde403e817305ae 0x1f60a48553075e))) (q (q (w 0x136a0aac15504a9 0x208419d4173843a 0x7fc3ac80bb0052 0x4cc6cf801119f6) (w 0xc2c0998a208177 0x4cc02a41f58176 0x30240f88ca50042 0x2ec24f84a1068a)) (q (w 0x13e440440bb83ea 0x329418589ba83eb 0x1c546cf41f78052 0x1bc39241f783ee) (w 0x1be34486430fd2 0x164a0ffc5af0811 0x221a10ec3cf07f6 0x2d4412a42278316)))) (q (q (q (w 0x23cc40a831d0316 0x17a434585e70c82 0x1a411542ab8416 0x8fe1688123047e) (w 0x1d643b4809719d5 0xd7e0b18e3885ff 0x241ab81a1097d 0xde613b832486e7)) (q (w 0x1e121c8cae90bd5 0x24121d7c01b0e16 0x14cc44343b590e2 0xa261368288878b) (w 0xce21e3c0ad08b5 0x3cc35f440785ea 0x11ce14388608813 0x482204c4090fa5))) (q (q (w 0xe42015c02b005e 0x4f434244a58796 0xebc00d8762899b 0x4cc0158d9e8037) (w 0x13560628e18875f 0xe9c0fc8a3f004d 0xf4499804f009a 0x1f6c09f80f901f6)) (q (w 0x53c0fc8cc4874f 0x47c4958303060e 0x3443ed803d074e 0x4fc05b80c901a6) (w 0xf60088003015e 0x33c09f817f0675 0x34e0088003015e 0x259a0bfc3ef00f5)))))))) (q (q (q (q (q (q (q (w 0x2bc06780d3167e 0x2082067c0110006 0x4fc06780e50076 0xf40088003015e) (w 0x33e09f8e4c8077 0x31c0678999029d 0xc057803b010a 0x46c47b40c78022)) (q (w 0xec06280c7167e 0x4400180af027e 0x208400f80e48077 0x4fc1838b3f0226) (w 0x31c4cc87be818f 0xc057803d0076 0x126c0bf403b8022 0x12c46ab403d8686))) (q (q (w 0x33e0a98258818f 0xcec19b81e71c75 0x178437740d3986a 0x46e07481d08227) (w 0xce43a182f30ed2 0x53c0f089e705f6 0xc6414e82a50546 0x22a43b4413f8022)) (q (w 0x53c27082f11032 0x78416b87430ae6 0xcdc6de81d903ce 0x1c9c089813f0676) (w 0x44e3d180110eb2 0x44c069883b1781 0x181443988d28227 0x1e7a09fc0110eb2)))) (q (q (q (w 0x12fc2d88d891d0a 0x2fd4440879e82a7 0x24843d387a303b2 0x75c0c585150962) (w 0x1ea439381530d9e 0x1b8c12c8151027e 0xa4c38486410dde 0x24c2f385e10bd2)) (q (w 0xa6c123823b0e62 0x443d087a30eb2 0x4fe13681130f4e 0x4fc0a9c443029d) (w 0x8043d687688477 0x279c36a82f30e86 0x78411d89230672 0x20ec03b86470f52))) (q (q (w 0x8ee089813f029e 0x1ea411d89fd0b7d 0x4fc0a781e11076 0x44c3d387a10f46) (w 0x8dc2038bca827f 0x44c149820b0ed2 0xa840c1817d0292 0x5260088759027e)) (q (w 0x8043cf8d8b094d 0xa4c2b689230e12 0xa840a48bb70bce 0x443d1826d027e) (w 0x1d0a09fc1130f4e 0x12d42b941499b7a 0xacc0ec8d5717ea 0x92c171897d0666))))) (q (q (q (q (w 0x1bbc25386d50b5e 0x60e2f087111016 0x62c0f6892303a5 0x1b8c0c184b10a2a) (w 0x1c9c3d487a70bd2 0x44c09f80d30ed2 0x5220c1c7a10f46 0x1ea40c181498f5a)) (q (w 0x34c3b480770c8e 0x8040a44183827e 0x191c3d487690306 0x52609f80d300ee) (w 0x71c28a84b118fd 0x1e7c1d8856d0316 0x79c0f08bf5029e 0xcec3d387a303b2))) (q (q (w 0x178437787270292 0x4fc06985e90dc6 0x16fa0a4c7a10226 0x34c3d481491402) (w 0x1e8c08987a7027e 0x2edc0a940d38f42 0x7bc49085670676 0x190406740d381a6)) (q (w 0x146c3b485e70b92 0x33e0d387590f3e 0x24c06784f31025 0x9b45e082a50e62) (w 0x7bc2b380110eb2 0x32640d240cf99f6 0x311c067885d1c4a 0x7bc2b3801119f6)))) (q (q (q (w 0x159c1958e24819f 0x1e1a089c0cf03de 0x19144cd87bb09ee 0x1da43a185eb01d2) (w 0x443ac8bf90616 0x2ff4089413f85ae 0x159c0698133027e 0x1e5a089c85d03de)) (q (w 0x1d0c0748b6b0316 0x32640a787690606 0x217416b81ef1526 0x144209fc0bf0226) (w 0x44c05f813f060a 0x2fe0f7856710ba 0x3cc3a18d290f25 0x7540a8883301d2))) (q (q (w 0x302c12387310126 0x4cc3b48bb7029e 0xcb413681ef0ace 0x1d6403e80d3017e) (w 0x207c3c941138022 0x1ff425685310316 0x2cc22a8c2f1b46 0x7bc2b387a10226)) (q (w 0x34c05f832d0022 0x3fc55b8856827f 0x22cc0e9814f1162 0x1e943d481850f26) (w 0x159c05f81ef027e 0x16c403787928293 0x1e1c419810901e6 0x133c398852f0126)))))) (q (q (q (q (q (w 0x7542708c0b02a2 0x4cc3ac88ab029e 0x9b406787a70022 0x1e943d480d3065a) (w 0x159c05f81ef027e 0x228a084c1490ed2 0x33c06981090286 0x1cd2084c0bf0022)) (q (w 0x7bc2b38bb70226 0x44e08480bf019e 0x89a09fc7a50abd 0x11546d181d30a62) (w 0x1e7c089851b027e 0x33c05f832d0212 0x34c3d0856703de 0x2f042c48454817f))) (q (q (w 0xa4c03081d0819f 0x36242de85b11042 0x33c3d485e70e12 0x1e8c0998bc10f4e) (w 0x443cf82b1017e 0x34c196833104da 0x42606983311166 0x215c1e283e909d9)) (q (w 0x74c5ea818b058a 0x25f41da85af113a 0xb5c64c82f50f52 0x2fc3d1833517f2) (w 0x4243cf84bb0f42 0x25f42d7882e8227 0x139c34883c50356 0x1c9c5fa85730f4e)))) (q (q (q (w 0x1e7c25d82b10f52 0x1e8c2f086ef045e 0x9446c4413f8f42 0x1e9c2d78889112e) (w 0x4fc2198bcf0c0a 0x179c38486db0dee 0x7640f3832f029e 0x1d640848abf0226)) (q (w 0x1e8405f87a301a6 0x1d0a084c0110f3e 0x8140a382ef1652 0xe64354866d02aa) (w 0x1d642f386410982 0xfdc2778d410022 0x16fc4a785a106ca 0x179c38485b10186))) (q (q (w 0x9b43d185e90dc6 0xa8c24740c3866a 0x30e19a80c30f4e 0x32642df87010f4d) (w 0x1e8425f80c305ae 0x1c9c3d481090f46 0xe9428840c3817e 0x2c3c3899b01ce)) (q (w 0x4cc06186251696 0x17ac322810901a6 0x30e0f680110eb2 0x2d2c0f680cf17f1) (w 0x30e05f80c305ee 0x27430580e91045 0x4cc00887590f0e 0x33e06980c30ed2))))) (q (q (q (q (w 0x4cc3ec8a3d0f25 0x50c39841098ed2 0x443ac81090126 0x30e06980c3019e) (w 0x5040a1811b0e85 0x33e3b481330022 0x1ea42cc820110a5 0x2224242859f0796)) (q (w 0x34c06786230d46 0x178438885e70dee 0x30c2b685e90dc6 0x1e8405f87a30022) (w 0x1c9456088768213 0x39c44681090336 0x248c311813303a2 0x50400880c3019e))) (q (q (w 0xf6a089c0d30286 0x223435989d50212 0x39c0a080010e86 0x182c1f880630c8a) (w 0x1ea440b83911922 0x1e1c059809d069a 0x15b43cf80cf0226 0x4cc05f87a30186)) (q (w 0x2fe008875901a6 0xfc403189f107b5 0x182c1a688170722 0xc7472282d080c7) (w 0x78c0e240c385ae 0x1c641fd8d44819f 0x34e4be83b510c2 0x2740d787cb12dd)))) (q (q (q (w 0x7b42474109826e 0xa3466686f08227 0xad44e3411b829a 0x4fe13a8721128e) (w 0xde40ec82d70b09 0x7da0a4c2770652 0x2c46f414d893a 0x1a7c452832882a7)) (q (w 0x87c07f800882ab 0x1de20c1c1611346 0x53a0c2c7a90166 0x299a08dc11b02ba) (w 0x12e42b486130752 0x696255895a82bb 0x6c3bc8d9f10c1 0x74617c8d4a838b))) (q (q (w 0x206a0f0ce210275 0x160a0f3c50f122a 0x127c30e41f79812 0x24c3054205880a) (w 0x2c257421f8e62 0x8de0f181ce844f 0xd120c1c1830fed 0x59425e423b8ba6)) (q (w 0x5963fb80090afa 0x25645cf8b1b029d 0x20a123c56b033e 0x2484362408387be) (w 0x4c2128c33903a6 0x8c46884293904e 0x1fd4343899b04b6 0xa763118bd88463))))))) (q (q (w 0x1472151c62310b1 0xace16b87a906da 0xa5c0af8aa109b9 0x26a20afc4fb0c46) (w 0x2c4d342b58972 0x130c1ae859685df 0xe7c50642fb89d2 0x118c51a88bc8607)) (q (w 0xf4c21f843b12aa 0x14a40e181c4860f 0x65c57d826d00d2 0x37fc2fe85010012) (w 0xd1426584f90eaa 0x11b423a84790b52 0x5d423889a3070e 0x1a6311875b0972))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3285010),(5,14967038066),(6,64987511238522682488291475),(7,9187564034976151478425),(8,1581239),(9,7708108006276379231926934898696224),(11,5679728347962234942320412075409428),(13,1135012671697158205),(14,65289410679054060817121415),(17,8892303533211192443049),(18,128657491894475),(19,544759510679549847462585991314),(20,10470228001),(21,8117481711128026448011),(28,9187455926593788240011),(29,869281049879920779),(30,8154429270511741804690),(33,1139547609687761010),(34,1139531664151781490),(40,64987289796530653948436616),(45,6491079259499060065926142073446422),(48,513442246847520795),(49,4206321569051258912790),(51,8117414157133615882380),(52,338960288211419697411003288000842865901682),(53,954879131560116373),(55,8338914727845095194738),(56,8338910223695779127410),(59,432),(60,37782916774043986778521632),(61,121510666362994),(62,139104395567159),(65,64987621918987124745617555),(68,8634116680618022985901),(69,8781708649256550039720),(70,100617461899402),(72,4169374036058775887944),(76,26105798679),(79,387339256378613778),(82,837770146273615987),(88,6490985157319089344654892337651744),(89,139102583791803),(90,9335020892325443477618),(93,139104395960353),(95,1917121),(96,2535598340221989594370845293576240),(97,767579347320991777959719657505),(99,1022385842474016810),(101,15772000395),(102,14966775977),(103,129754922852509),(105,309521281802300121991927529504),(107,132506117922985),(112,14966661255),(117,15503974569),(118,36574286156377732552253472),(120,1558433493666160659),(129,67103500542408130997485714),(130,7932928700348475007112),(131,12618608874393092939858),(132,3210026235240592629789),(133,544759510679549847462585925770),(135,8523413693229826498733),(136,508956791511081041),(137,1121527162052501672),(139,69521425977625283500105928),(141,1121499123834781831),(142,981886985563209760),(154,1035949974918717653),(156,8670956121169920614514),(157,846779545558401138),(159,792375327445592968764011765785),(162,54102640426966649061769245),(163,222104838832168),(164,792358098593123057195991621664),(166,139103053766689),(169,15772344434),(170,15975952315807613517856),(174,623994324020018697369575448690),(175,9187519002831188582569),(178,8670879544582354321523),(181,129205167095980),(183,1819518574713471015),(185,1098993769947226226),(188,1121525515335147634),(189,118209782292633),(191,8154442783510117376146),(193,1058470171944378551),(194,117660294545472),(195,777458383419313630123598946344),(199,31888790347794),(200,477410150756737064),(202,63145672574341237362310819491322019900),(204,846779545893945483),(205,1017931725836279922),(209,7707625170971705306018316785516572),(210,623992510151619887963641053340),(213,274751466596818984),(215,1441187618846343197),(216,33853944816850376856051752),(217,132506722230445),(219,56826413324833400894414988),(220,4612203991214985011282),(223,5111711971772808855189187672096916),(224,6494033124652764831879),(229,100617193595030),(230,76473450493254742402875572),(232,842272646657949843),(239,504431748856512552),(240,6899856995072794116210),(242,97311141625888),(243,69520318695538267999698986),(245,3121344),(249,616564568016507608981965299865),(250,9335174024612338540658),(251,1085498367919423664),(253,108203325485551235583762519),(255,115456573587507),(258,9335115470120399896733),(264,842266599142613106),(265,7969808679346279465096),(266,828762948898177171),(267,100617462112370),(269,102816485367922),(270,517967839459205205),(271,83566574960666),(272,102816619585650),(273,100617327632498),(274,1139547609688113266),(275,14967062642),(276,1035946121862733938),(277,819754100241612915),(278,837768498751094899),(280,1072090531616993042837090336790),(281,309521584070553912365539541018),(282,9003029023752843591794),(283,11611226278),(285,1121531011081502901),(287,544750443698991235197847158899),(290,75264635300050911911919730),(291,15772115098),(296,1071962825998794912),(299,9335174015815440072885),(302,1135039063197958186),(303,981886985562406939),(305,824250001340702771),(309,842273745968218226),(316,11437526317883373985814),(320,968376736571383955),(324,6751778579394756608026),(327,15638192297),(328,5111783787106199814656590188249202),(329,2213875024315052933142),(334,1058468520529436841),(337,1058468520529363110),(340,1121523313090437255),(341,71935329310973804155248666),(342,139102986379445),(343,9187496482082192269426),(345,9298023807091399868477),(346,75264413979662672394002546),(347,623994323982949520452337795132),(348,4126130632636805403974371225820104741190328347),(349,8783244019498880289936320820887575),(352,4464621020979015458849),(353,1414228700761120794),(355,995413728706117746),(358,4237642536536581450522740695042061408007585844),(368,11585118260682304167978),(369,14020088509751536082989),(370,132506923557069),(371,8782565635006665274859172003053597),(375,129208120172658),(381,113652235457531251960594505),(383,93698614028647540931887129),(385,9335137998015014060213),(387,7018540703383969805065367488872466),(388,96723216019024289165705248),(392,842273747176202390),(393,9298023808194401697969),(400,1121528812057993369),(401,35738154893360),(402,1441187618913452064),(403,1441187618913386528),(404,1441187618644951072),(414,216059672625224),(423,1121502422638174368),(426,1121518915715236000),(427,8781690634858845749382),(431,127008559784112),(433,1135039063265132731),(435,9298244509318174343337),(437,1058472916428152946),(438,846779544820039794),(440,14966718507),(441,589329282061900426040054956147),(442,58034933352106655654969478),(443,1040454121751445674),(444,11806461178467179749408),(445,62129386946608),(455,8670811972445465002098),(456,47834259308566),(464,9150666053128802877545),(465,1071985919098724522),(470,11585118278275161350194),(471,8117481728719608438817),(474,563012083009683516),(482,4612203994514123972650),(483,968376186748067955),(490,886437612163876186140134916160),(494,118211795902578),(496,120410819158130),(497,120410953375858),(499,118211661160562),(500,120410684416114),(501,569519521498016848592064020595),(502,121510397894811),(503,981901281160478835),(506,14965678123),(510,6368961373794592717348336134709297),(512,9187460449436949430387),(513,846779546564911218),(515,869297544232173725),(516,3357676757270472687638),(517,606662256222175263997708968090),(518,1657393389933232205),(521,1058472920589369458),(525,1117025214578221232),(529,100617461899411),(530,1062978720179241074),(531,109417084915129658790273098),(532,73752592532275843088703636),(533,9298194926832661831741),(546,1932092624492707862),(547,37782289463144991978422294),(549,1121522765482598514),(551,9335174018562608398450),(556,136905640812658),(557,837770146072289395),(560,139104664068210),(562,55315034689386229911437448),(567,76472712537912401219207283),(569,544971293066526745),(578,8634076146023963771018),(582,1032495794575179479080858001434),(584,3431499767861029175324),(586,1139540462795399282),(593,12282200097),(594,116004315774998),(596,8191340775807120490610),(604,129208120270962),(606,15436898419),(607,15705333875),(612,623996741539576004203577925746),(613,124258908258418),(614,8117274542246364086411),(616,9335052420824390131869),(617,134155586912370),(618,62870046285213568412590219),(619,113648177709826069652488308),(620,9150449853955188408377),(621,134154512908402),(629,13208413748962376736809),(632,1085498366912831664),(633,623997044324505298112966164651),(634,130857521545388),(638,1135041810500321395),(640,842271545871089778),(641,869297544232173721),(646,8117288054694178029595),(654,105563586273341),(657,15906463915),(661,14966718634),(670,2535598340524442603861469882122289),(671,124808731189362),(672,292766415063482400),(676,50032745381907),(678,1121523864255766681),(679,12765664862997775466522),(680,139104933027954),(682,134705946517685),(683,139104664330354),(684,1135039063399415968),(686,1693419988130136120),(688,1139513520599122034),(696,1657386792527921232),(698,563012083009585200),(699,1657386792259289136),(701,9335137998013872963760),(702,129207784521915),(703,1040433231030558870),(708,626472622134709627167687671923),(710,2398342472750273396758),(712,896373164769245056595105497114),(713,63779392733266),(715,1693419988130267224),(717,1010262439420710375717817466898),(718,1499200),(719,63145672581771598898732953907856498786),(720,1693419988130267192),(721,1711436585126035516),(722,1711436585663037500),(723,1711436585662906428),(725,986406529451376754),(726,1117027412326383731),(731,837770698042974323),(732,106115490054317),(735,4612231017211802509372),(737,58829979648070),(738,1017928977057505394),(739,9298276030116244635762),(740,30790016974870),(741,1121511768218574962),(742,48384350666807),(744,9335169523761758765171),(746,67103426741923787801411699),(747,7464553205552632735953291902951481),(748,1139534964968824946),(751,409875400350056518),(752,413),(754,66528238829624),(755,420),(756,416),(757,428),(758,424),(759,7627097171416228316218063256559649),(760,58830046847058),(761,931043344219167655751412547668),(765,1121530463204606041),(767,9187577545777181294761),(769,32438948806682),(771,124259646742642),(772,124259109585010),(773,2147696662),(774,106114953085081),(784,69823657419017042332819571),(787,9335174029561080242357),(788,1085487917256876171),(789,9187464955233519591538),(790,544997684231733304),(793,3186706),(794,986407080079966322),(795,3219474),(796,213308745809960),(797,3317778),(798,3350546),(799,224853617901608),(800,3449143),(801,1017933926738837618),(802,3514655),(803,3547451),(804,37783101309053563839332412),(807,9335174018015335997554),(808,3514649),(809,1121515066619011186),(810,139101174235289),(811,3383583),(813,1121515066753458290),(814,1121530462063755417),(815,8191340768108660023410),(816,9335174029561080512725),(817,824258247879999602),(819,261237368642953256),(820,3252597),(821,1558304301049856059),(823,218258695880776),(824,1932160244524965910),(826,8670987648018660417692),(827,282266651374322594358569009170),(829,76472675608380615521681522),(830,517970588104065111),(831,9335169526510537777267),(832,11806208973589042167833),(833,8191345281052122964082),(835,3547447),(837,3416379),(838,1017933926738862194),(839,9335174021861613166706),(840,1121520564580032626),(841,6973661981368095252616),(842,76473708738656327737770163),(844,1445724207648178236),(846,1059731987518848873676346228762),(847,3547457),(848,999917878962176135),(849,842273196212314227),(850,3285347),(851,34458149440711615975153682),(853,224306009833544),(854,15771943051),(855,3514703),(856,9298280537015010918515),(858,11806479192865622130736),(860,3383639),(861,3449175),(862,3514711),(865,134705007009907),(866,103915929821352),(867,517972787932479526),(868,3514715),(869,1139547610090455154),(872,1824024375511933004),(873,13208413754460270772294),(876,986407080079450226),(877,3449191),(878,3481959),(879,856711332602670283501880361034),(881,3416427),(882,136904701427881),(883,1099002568590942322),(886,481941791085092944),(888,1121499123901980838),(889,1099002566443196530),(890,3416435),(891,3449203),(892,846779546565165170),(894,11437819058456290058262),(898,7627097208897392872371151748735037),(900,3449209),(902,37783396497502685851615297),(905,9298280536463375671411),(908,35738154827808),(909,1121511768487010418),(910,8338874179505261527154),(911,32989308665882),(913,986406529921523826),(914,986406526230118514),(915,138554573144173),(916,1116998272919207993),(918,455617246170867498827846647840),(919,117659959230487),(921,9334894774494520754291),(925,9150404801458388541468),(926,1139547609419415666),(928,76473745650164369412464754),(932,12953518237),(933,1121520564311597170),(937,9003069580891253350514),(946,129758144512170),(952,8781636585613452992626),(959,1058472919582457970),(960,1121527163595858073),(964,990912328974811250),(965,517972787932512298),(966,100617126494377),(967,1139547609620979900),(968,1630361895557619754),(971,32989308600346),(972,105561505374267),(973,6936818044912748806259),(974,124257498996850),(983,1121515066753458342),(985,1058472919582482546),(989,517946946456313882),(990,1040449173277950067),(992,9335133493863080435826),(993,5111783786803820583133962007117939),(995,76473745650164369412382834),(996,14832836817),(998,1017933924591100018),(999,136354877808745),(1000,13208413754460270542886),(1001,1288079525166710806),(1002,130873119857255742324539417),(1003,12482994203),(1004,50031738748950),(1005,119311441690777),(1006,13872496542763753201752),(1007,7785363769252576936051),(1008,569519521498012310903213572211),(1009,1139513522343993458),(1010,3099395317540793450536),(1011,8080642278820318175346),(1012,124255217016946),(1013,50583642456090),(1014,544999334170386520),(1015,1044962120431878259),(1016,842273747041992818),(1017,119311240405195),(1018,3547423),(1019,15772115110),(1020,101167351931015),(1021,837770147884507251),(1022,6936818046562150465651),(1023,35737886392352),(1024,108205613165563492789141574),(1025,999917328266371207),(1026,1139547610090717298),(1030,1121515067424546930),(1031,999917328803635350),(1032,1103481976277581939),(1034,517946396431958042),(1035,56630755123222),(1037,58830449360938),(1038,1121523864993988761),(1039,59380809293866),(1042,11806974655895244832800),(1044,103914385932346),(1045,136901614207129),(1046,37783101309053563839152154),(1048,48384350666774),(1050,1099002568859426930),(1051,1071955679173214347),(1052,1058460825155879027),(1053,139101174341792),(1054,127005875388566),(1055,139103053766856),(1056,1855545176132223024),(1057,136352328237113),(1058,8707921661414691922035),(1059,522480784196984887),(1060,1445774783236685846),(1061,12953297049),(1062,869293695404605564),(1063,1139531116543623282),(1064,1121520566325100658),(1066,9335174016363585175666),(1067,102815814008966),(1069,1139539913039519931),(1071,34758831188952601950634006),(1072,35738154893344),(1073,544999332492271641),(1075,15503646896),(1076,128649035210778),(1078,1103484175300837491),(1079,950359589014364275),(1080,381),(1082,76472749431397802342301729),(1083,70730351788231059991249010),(1084,13872514559911175979064),(1086,121508719665298),(1087,292766964819165209),(1089,517946396499173398),(1090,15503646890),(1091,517973337956999210),(1092,128658296430691),(1093,1418702609883955260),(1094,14631010331),(1095,130854434504843),(1096,999917329071677587),(1097,74962293218737005958398120),(1098,134155586125907),(1099,108203325485551235583762470),(1100,846779546565034118),(1101,8670960626972464095346),(1102,138553096110173),(1103,1116998272918454304),(1107,792727553399939208),(1111,65289669010057027776749704),(1112,102816753819802),(1113,130854434504877),(1114,1035948325248360595),(1117,101716906614956),(1119,28590255439890),(1120,9150639008432972570679),(1122,8080516178031825715357),(1125,1071985919098314891),(1128,15972261927),(1131,1139544862318485724),(1132,9335052420824927125704),(1133,8191340775256492564627),(1135,1925342),(1136,139102986403957),(1137,3481963),(1139,139104060407989),(1140,130857789923498),(1146,76470461755878696518049929),(1149,562985691509047338),(1154,14020088508102268911676),(1155,15973408937),(1159,74962293218737005958660296),(1160,120409074057355),(1162,8634112159971199967296),(1164,9187577558973267247304),(1165,1121515067424448672),(1166,36573880323514957748928556),(1168,106115020226720),(1169,1958115),(1171,1135043461982617789),(1178,139104060407869),(1179,547222696003848361992449523848),(1180,1121530462131003561),(1184,136905573990569),(1185,999917328870744214),(1186,999919527894032538),(1189,130304208887976),(1191,563016481593032760),(1194,409873750612836370),(1195,544759209185973713952929161356),(1196,15772115113),(1197,8634076146574324023500),(1204,409875400417181768),(1205,74961592138866218083991577),(1209,9335110969819709972653),(1210,136902151053472),(1212,909820593754554507),(1214,563013732679901244),(1217,3408064),(1218,1040432130579177622),(1219,100616656593031),(1220,869297544769020057),(1222,34759827313132582266470429),(1226,8486502191785355919560),(1228,106115489931417),(1229,1288077325875019802),(1233,129207784661131),(1234,116010826260627),(1235,15772475614),(1238,8781695141208057913558),(1239,134702725243034),(1240,1139531114798792861),(1251,1396163716999209010),(1253,8781713157805590659276),(1254,75264635363083714307686570),(1260,828762948696744074),(1262,1004420377198420115),(1265,9335151511563212128460),(1266,1139513521673158810),(1270,1040432681274515591),(1272,2777106),(1273,15973834925),(1274,6936682921528952782988),(1279,1666466560019808338),(1284,562985691509030944),(1288,9335052420824926757018),(1290,139103053611165),(1295,75263602106724806187786394),(1300,76473450488743995547279570),(1304,8191327264457341984921),(1306,183624683593798),(1307,8781713157805120503947),(1309,1085496717980950733),(1312,8191322758108935299207),(1313,112713566257288),(1314,8006823778428002705548),(1315,999917324843294791),(1316,1630361895557636173),(1320,1139516821147566234),(1326,103366643654795),(1327,63475173277808086433841299),(1328,1540287703315832914),(1330,7708107968796173888456230609363004),(1334,121510733349021),(1337,1540294300318351379),(1339,136903762043084),(1340,136903761952921),(1341,1121502421899804825),(1344,11806479192865622130720),(1347,27448008731),(1348,11438053230243750535217),(1349,1139547609687875765),(1354,842273747780214938),(1356,824258249557745814),(1357,1139539913106366621),(1358,7969817691493806317718),(1359,936832844528934945),(1363,1117025214511497389),(1366,139102986346675),(1368,1067475172176052429),(1371,15503589511),(1373,8781713157805590659273),(1379,8191340768109532520602),(1380,1085496717511073962),(1381,1842034374364004401),(1382,93696068076206599713513494),(1383,6368958884011645846577117779017768),(1391,8117432186374928293921),(1394,1121523315305160857),(1398,1139547609687883957),(1401,616563963369134864528970277043),(1405,1058470172212830381),(1408,116009685147786),(1409,129207784399021),(1415,13355960682153648021546),(1419,11806479223652350337056),(1421,102816485294234),(1422,1139531114798727325),(1425,1058466319492661387),(1426,9335137998015014060236),(1429,34457448275268036261675048),(1430,16175186086),(1433,8670987650769452613770),(1435,106114214789273),(1436,14966808749),(1438,8892253978219376779400),(1439,106115557032093),(1441,128107668996300),(1443,127005405561001),(1444,103366643761299),(1445,130854837248173),(1447,977399328853729337),(1451,517961791474073672),(1455,8486502191235264069766),(1457,11409866801),(1462,127005942538390),(1463,65288783381671362860073107),(1464,1135039063399309484),(1466,1071985915339841611),(1467,9335133493862006169661),(1472,139101979648157),(1477,132506923581613),(1481,1474737),(1483,100617260572807),(1485,15772115120),(1487,130854434480282),(1488,102816283992218),(1493,995415378779332754),(1494,9335151511013456052395),(1497,139103993348269),(1503,118209782366343),(1505,1058470171877269642),(1510,869297544769216672),(1511,9335151511563211866284),(1518,869298093652418713),(1520,11409891463),(1524,9187577558973266985127),(1525,8191345281055142944907),(1526,8670969634721742692491),(1528,134702725259445),(1529,130307094585510),(1530,13577348635934797389872),(1531,7969898749689559433364),(1532,1139516821147680944),(1536,1139547610761617589),(1539,1558304301117038618),(1540,16174973137),(1545,981896331680506002),(1550,224307956056145),(1552,136349643120727),(1556,136353804386393),(1557,101716906614955),(1559,1892574),(1561,8597218688323234226386),(1565,11812519979),(1567,130857655730349),(1568,15772024971),(1572,1044952773643403353),(1574,65288783476248604570755208),(1575,119311374590104),(1576,12953395353),(1585,8634076146574324023435),(1586,1974494),(1587,100617394946215),(1588,1071957328709157036),(1590,15973351463),(1591,8486502191231237406803),(1592,7453326872378002735243),(1593,8191345281055344517259),(1596,128108541304966),(1602,1121530463808970936),(1603,1053967119656853683),(1613,122610243788823),(1614,968375087236792473),(1615,1139543211641249949),(1618,12886147105),(1619,9187347838004714799261),(1620,842273747646120104),(1622,13208413754460270772299),(1627,2398342472199779450912),(1629,6491138615640113003696900110884896),(1632,8191345281055143190685),(1639,8523413698176286384262),(1640,8191349782456284315798),(1641,96766419599393),(1643,1135009920837574749),(1646,1121514516997619865),(1647,127005942538418),(1649,563016481593065532),(1651,1058472918978617513),(1652,62476251402708055010567876863376916520),(1653,11437499272096421175318),(1657,100616656593046),(1660,139101174472872),(1663,14630608971),(1666,1139516821147631786),(1672,1396163716999208998),(1680,118207768879242),(1682,1121498024188764299),(1687,544971292731113504),(1688,12953551008),(1694,1139539913039372445),(1700,6863017558368784269427),(1705,129207314391179),(1717,1072128011601178248840797937707),(1720,923334691372900488),(1722,139100905865373),(1723,12081045676),(1726,921139219441970303187357696050),(1728,1139531664621674667),(1732,13872496542763753201720),(1735,9187451432341821718685),(1738,950361788171845811),(1741,1071985917487882413),(1743,12886179873),(1749,9335174029561348661427),(1756,869298094256488608),(1758,106115221422237),(1759,6899906535768945041547),(1760,15973441709),(1761,130304678666394),(1762,15972311079),(1768,1121515067961442473),(1770,16175161531),(1775,1139547609419391129),(1781,6899906536868456636566),(1786,936861433173614728),(1787,102814874558598),(1788,65289927079803932852248712),(1791,134702188298408),(1794,39216688545572550453213186462837874828),(1795,66196547657538609962229900),(1798,120407060603014),(1802,65288783476248604570755222),(1803,87970326577201),(1804,936836693960515720),(1809,111829881506892948957519927),(1818,98967926169768),(1820,14966718630),(1823,106115489988761),(1825,8707854107422429159561),(1827,1139547609419407541),(1829,136902151053469),(1832,69521425950599285541626006),(1834,12953428125),(1855,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2441957 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21820bac7fb06bd 0xfd43cb41c38512 0x71616e80e90e32 0x188c6e08907029d) (w 0x73618181cc8513 0x91a181c2151a91 0x1ff2185c99b01ce 0x44005898917ba)) (q (w 0x1b4114400b85ea 0xc940b88ace80db 0xbd634f8647064e 0xdfc29285190f69) (w 0x238c2d384870906 0x12c42f085ed0e22 0x18ec0b743198316 0x5be04e89c704b6))) (q (q (w 0x1d22195c0a319a1 0x117c530432d84da 0x2841118266865f 0xcce4a588e88663) (w 0x172219ac3e70019 0x12a20ffc5e503fe 0x1c01d435d895a 0xd7e2b589f28077)) (q (w 0x236a0bfc17f1755 0x15942794365895a 0xe7e2b58c3e8733 0x13a1d2c4ad10ed) (w 0xdcc10b43a786de 0x219c66f80a11c6a 0x58c0af82a916da 0x12b43118299110a)))) (q (q (q (w 0xec61f1847e8553 0x171a0cdc19b00dd 0x291c3e843df8976 0x6b40c743e78c5a) (w 0x63e1c287910a26 0x17242f5858f0889 0x6b613d809710c6 0xfc613b8acd0ab9)) (q (w 0x98e1928263057d 0x1f3411184b11001 0x29842d7889487eb 0x94c30543fb8fba) (w 0x2144fa42538e3e 0x29e407244059726 0xc7415e4433854e 0x1dc320864719d6))) (q (q (w 0x28da221c20b0bce 0x128412b44458342 0x2db212bc30d15da 0x58c66784558afe) (w 0x182c0738ba088c7 0x352421087ae88e3 0x89c0b18b6d0de2 0x371412d4421895a)) (q (w 0x1dc343820b0a82 0x37c09e889c891f 0x197427a824d1bbe 0x9362568623103a) (w 0x205224fc09f0fa5 0x7b43bc44a186e2 0x3cc25081d90a82 0x37fc2eb87a68943))))) (q (q (q (q (w 0x115413382570f3e 0x23c3a187a904da 0x70c50487ff0dde 0x3cc2f087d9038a) (w 0x12843ac80110ef2 0x53c25682270f26 0x1fec0f881e30f46 0x1da4250875903b2)) (q (w 0x95e25682270f26 0x18e43ff81dd0f45 0x1e84319826d039a 0x8042c8820d04ce) (w 0x1ea40b18603097a 0xb6416f81d50316 0x238c295808f05b6 0x17b43ec81c30d92))) (q (q (w 0x1de407986230bd6 0x1e4c25087590022 0x1da412b84ad044e 0x1e9c14387fe839b) (w 0xe14444881a84af 0x67c0ea87a102c6 0x89c311852b0316 0x12860e684ad0f26)) (q (w 0x239c421839904b9 0x21a42c8848704aa 0x62c3d0881f0a62 0x223212ac7590f26) (w 0x53c12a80e703a2 0x222455b815b0012 0x2fc3d083851036 0x62c0c9819d02a2)))) (q (q (q (w 0x188c29581d51736 0x1a1c2f586c90f26 0x9562f688e300ee 0x73425682270942) (w 0x19d458787a08733 0x36fc47182d70356 0x71c00485ed0e32 0x12f43cf815702c2)) (q (w 0x9f414084210de2 0xac4113826d0506 0x1de41cc81d9039a 0x1ffc25687930022) (w 0x443bc839903b2 0x1de41cc81d904ae 0x78c18842578022 0x73412b87310152))) (q (q (w 0x155443442578732 0x9b45a7824d0cba 0x1de469787ff0f4e 0x23c0f681e31726) (w 0x7640e687930262 0x1d642f586450732 0x38d2126c4ad04ae 0xb4432e81810482)) (q (w 0xb5c136881d05a6 0x34bc38c87ff0f4e 0x39c446800b0ef2 0xe640ec81cd049a) (w 0x2e25682570eb2 0x7b43bc82750ffd 0x95c3ac800b0e62 0x217a005c39903b2)))))) (q (q (q (q (q (w 0xb5c3b4826d01e6 0x7b419c84070676 0x1cc400887590126 0x6060998ca50052) (w 0x8cc72a883b1139 0x53c42680f30416 0x24843b482d70f4e 0x140c59b833914f6)) (q (w 0x1eea0e6c7930266 0x35ac40a423385ae 0x3cc3dd831d00ee 0x6040e687790c46) (w 0x12b4113800b0f26 0x1da412a8226839b 0x736256824f039a 0x9363cf8371161d))) (q (q (w 0x9561bb82c31079 0x53a126c24d0f41 0x3104599808d032e 0x238c12a84bd049a) (w 0x60403b85ed0c8e 0x1e4c0798759044e 0x1da44598310849b 0x1d64054817b049a)) (q (w 0x1e4c0c08623039a 0x73625682270016 0x1c7c50a82df0f51 0x80411e80270042) (w 0x2a64042846501e6 0x37ac0a787690846 0x2a40bd877903c6 0x60409980110946)))) (q (q (q (w 0x12b4113800b0f26 0xaac3bc417b839a 0x1d640e6862303da 0x1e4c079800b02f6) (w 0x52126c4ad044e 0x84c3fe841f038e 0x5ec099801901b6 0xbe452e8d21010a)) (q (w 0x7b46cf824d0ed2 0x7340f181e9029e 0x89c00587930302 0x7440044015895a) (w 0xbe452e80151bee 0x7b46cf824d0ed2 0x7340f181e9029e 0x64109400b8016))) (q (q (w 0x338c3d34015814e 0x54e0a980be82f7 0x54c441826d1b79 0x7b40498b9b0ed2) (w 0x1d640998029017e 0x220a9c7310022 0x1f6a01dc0a70076 0x36a0c0c01f1ae2)) (q (w 0xa84082803b0d26 0x54c0fc8999003e 0x38fc0a9403b8266 0x132a01dc03b167e) (w 0x7b401d41c78796 0x4cc4cc8db88077 0xe7c18a41cd82a6 0x7340f680bf0caa))))) (q (q (q (q (w 0x74609981530076 0x54c0e882f30c19 0xf8c3c941cd839a 0x17a43dd848d09b6) (w 0x1d643a1876901d2 0x8f43d482d70022 0xec0e683050496 0x54c0e6829b066e)) (q (w 0x73414d8bcd0266 0x366a01dc1530266 0x29b444d41538716 0x74646f80be839b) (w 0x7e602a83ab0099 0xd140a78351115d 0x3292109c041007e 0x3292126c03b153e))) (q (q (w 0x21c10942558076 0x6400a80e301ba 0x4cc1268255014e 0x37d2109c03b1b3e) (w 0x4cc3ed8d9f0032 0xec65282130076 0xec00c8ca48427 0x75461581d6849b)) (q (w 0x14fc167810a84af 0x1e8441c852d0db2 0xc30d87a90aea 0xeac52186a1077e) (w 0x6ec71a81d90752 0x54071817d029e 0x1e8c401834503f2 0x29c06e80871812)))) (q (q (q (w 0x84c6cf8ca5049a 0xf4099803b0016 0x2c40186a1068a 0x29c06e8087000a) (w 0x367c652824d0266 0x2146bb40158076 0x367c652813301b6 0xf412188ba807b)) (q (w 0x93409981f90376 0x329400a87db014e 0x2904652403d8076 0x1de206dc00b0076) (w 0x18b41bd80dd863e 0x1b2436f41f989c6 0x5743d083850bd6 0xd4c21b83cb07de))) (q (q (w 0x33043c981f90f3e 0x29c1df80050c36 0x1fcc22987a70872 0x2c60487a30752) (w 0x4cc3e4803d089a 0x367c10987db0756 0x1601d8ca5002a 0xf2c3ac884709b1)) (q (w 0xd4c3f780db02ce 0x7e42cb879f09c2 0x1ea4383894f0b62 0x1e242d6861f0bc2) (w 0x4a404280050216 0xeac1d487a3007a 0x1f6c3d38c090fe6 0x10e43e48453089a))))))) (q (q (q (q (q (q (w 0xefc6528d9f002a 0xec09980030426 0x49416b85be800b 0xd45f680fb0f42) (w 0x11f200acd9f0266 0xf600583e501ee 0x2c01e8beb0011 0xf601d8d9f000a)) (q (w 0x229c15e82d70809 0x1dc32389790316 0xd43b481330416 0x846cf80050012) (w 0x13a053c03b194a 0x29c3ac80a9101e 0x8401a81330016 0xf41638ca514da))) (q (q (w 0x367c002800901f6 0x1f6c5fb40a78076 0x29c051808114da 0x367c652803d0936) (w 0x21d43d4403d8076 0x367c00583e501ee 0x2e4c02640a78076 0x21c1a2802101b7)) (q (w 0xd41d78389010a 0x29c3d48009093a 0x367c65280050266 0xc4a053c03d0076) (w 0xd42668125010a 0x7642ba87a28217 0x13c02683bf1812 0x381c3d083450042)))) (q (q (q (w 0x4cc01a838d0712 0x57601d8d9f194a 0x126c536802100a1 0x48c11e81be82cf) (w 0x2041f2800d02ce 0x14099815d0012 0x180401d8d9f194a 0x367c01e80a71c1a)) (q (w 0xd12006c0050076 0x220a01ec00b1286 0x23d2053c7bb063a 0x269a0aecdf900ea) (w 0xd1c2e187a10016 0x141ac8793077e 0xb320b3c00d06d2 0x16ec34b86ef0e22))) (q (q (w 0x17942f082c10b7a 0x114c3d3843904ee 0x84e16f803b194a 0x15b40b18b9303a9) (w 0x1e7c109875908aa 0x10e43d487a303f2 0xec65284530f4e 0xc8c00f8e1683f3)) (q (w 0x16bc30f82d71aea 0x329409982770bca 0xc7c1bd423d9b3e 0x1e7c3d1862d0f9e) (w 0x329422987a70872 0x26146ba424d8076 0x8f43ac824d0c36 0x10e46cf83bf03f2))))) (q (q (q (q (w 0x30243e484530f4e 0xea41d58397089a 0x7e601d8ca50fb6 0xb5c19181d919a5) (w 0x3243ac802704ee 0x7e406880a90146 0x1da46cf800d0266 0xeac3e484530f4e)) (q (w 0x32601d8ca50fb6 0x7e600583dd0859 0x29a11ec00b1461 0x10b404783ff0a1a) (w 0x7e4099800b086a 0x1d6460480a7810e 0x367c01a8ca5047a 0x2d8c191424d8076))) (q (q (w 0x9c09082d7005a 0x21406280da84fb 0xd4652813304fa 0x9dc12c81511b3e) (w 0x1a1c3ac808f0f4e 0x349462640db80ee 0x1e82025cb930096 0x73c1c28169084a)) (q (w 0xea4073802d08d2 0x8406283c90242 0x4cc025804d003e 0x36c6cf8035194a) (w 0x8f43c985eb0d92 0x14004824d194a 0x17541e584350ed2 0xec064842d02fe)))) (q (q (q (w 0x29c00681670016 0x367c0028009006a 0x32411e87590ed2 0x12e01d8ca502ce) (w 0x32402580a30869 0xec652800b02ce 0x210a025c03b0ef2 0x1de2053c26d193a)) (q (w 0x2dba064c5b10e1a 0x272c1c580091a42 0x324298856b0a4e 0x4cc2718d8904da) (w 0x367c25e8255000a 0x1e7c00685e10e0e 0x32601d87a70b62 0x36e2b18abb121d))) (q (q (w 0x59e2d887990b49 0x12c06480db0f45 0x1ea40b38531097a 0x343d385e10e22) (w 0x1682064c03b0ed2 0x804103891d014e 0x14ec0dc859507a2 0x1bd43d084b30a72)) (q (w 0xec3d385b11306 0x1e8c0f88586814f 0x10e42cb87ed09c2 0x14c42d8804b0192) (w 0x1e9c3888167014e 0x1e7c2f087070f52 0xec3b4800d0f26 0x16cc3f240a784aa)))))) (q (q (q (q (q (w 0x82c27585950b6a 0xd1c1a5823d0eb2 0x12cc29a85370da6 0x10ba064c5e70db6) (w 0x24690835902ba 0x149c4e5838b067e 0x367c00281330016 0x32428940db8076)) (q (w 0x1b02064c4b3070a 0x16841fc8449067a 0xc7c1e083c30c5a 0x14c45fa85710ef2) (w 0x3243d0856b01b6 0x12f405c840f09c6 0x1c1c37787a70f26 0x260c37a86e30bc2))) (q (q (w 0xec3b480a70f3e 0x3263d1800d04aa 0x17442b38341121d 0x12cc1c285130a62) (w 0x2ec33f8b250f42 0x260c3718793097a 0x2e4c02940db8f3e 0x144c2988e05061a)) (q (w 0x4cc3d084b3070a 0x5766cf80410f26 0x28540ae854b0ba1 0x32422684510fb6) (w 0x260c37180a701b6 0x3401d8d9f0f3e 0x8a2053c2550096 0x3745fa40c98146)))) (q (q (q (w 0x14c42a387a30c5a 0x1784377838b0766 0x19ac3d040db8f4e 0x1b2421c87db01b6) (w 0xec01a879f0bd6 0x10d41d3835881b7 0x2c5af83cb01b6 0x1da403d804b0266)) (q (w 0x2401a800d0f26 0x367c00282550192 0x13a06dc03b014e 0xedc2b840dd818a) (w 0x14c42a387a30f9e 0xe143d083450766 0x1e4c1e583dd08d2 0x178437785eb0d92))) (q (q (w 0x574068899482bb 0xac073804f0042 0xd406d84d50242 0x14099800b0012) (w 0x1ec01d8d9f0096 0x95405380c9001a 0x9b444187588057 0x1f842fe808f0152)) (q (w 0x842ea805118f2 0x1ec08b8135067e 0x114c6cf80050016 0x29e01d8133194a) (w 0x9b42008c331039 0x23c05487591106 0x114c002800b0fc2 0x2d7c5fb83ea81b7))))) (q (q (q (q (w 0x36c05180811122 0x114c6cf80050016 0xac3b4803b194a 0x390c1a240db801a) (w 0x4a460981bd010e 0x84189810b029e 0xd470c8053003e 0x367c65281330012)) (q (w 0x45e18980528217 0x42a09ac035004e 0x36c11286530192 0x1da40068005014e) (w 0xec0258ca508a6 0x90c08b402b8056 0x10c406f8075023e 0x28c02581330016))) (q (q (w 0x291203ac03b0102 0x84c3bc40a78266 0x7c427840c98076 0x2db43ac80c90f46) (w 0x29c064c7a90ada 0x1da41cb804100ea 0x28c0258a15068a 0x1d6005802b1122)) (q (w 0x1a9a053c45117ed 0x119c234851307e6 0x17ac4c186c90dc6 0xe541c283b30a62) (w 0x1c260836b0f42 0x1663c980e700b2 0x36e3dd883d0eb1 0x162085c7bb0eb1)))) (q (q (q (w 0x1cc16b876901b6 0x104090812901ce 0x103c053834500ea 0x12c006803b0266) (w 0x2c01588910146 0x16601d8d9f0102 0x2c35881f30215 0x121c3c980f302f6)) (q (w 0x28543d4876905be 0x2c006807b0c42 0x1de401d8d9f0056 0x31421840738076) (w 0x1d604383ef1c32 0x9c1218d750269 0x10c41f7808701be 0x4cc00580a9153a))) (q (q (w 0x246cf804b001a 0x1cc01d800500b2 0x9c0738232814f 0x4cc00580750242) (w 0xd43b4804b001a 0x367c00280590012 0x29c3ac80730076 0x29e21481f880eb)) (q (w 0xd141d981f10ab1 0x92c12180df014e 0x840dd8d75029e 0x13c029877f003e) (w 0x4841d78027005a 0xac006804b0266 0x1402c8009006a 0x1d4039803b1b3e)))))))) (q (q (q (q (q (q (q (w 0x12c09980dc804f 0x1402c8009006a 0xb601d8d9f004e 0x7c02b817d01c5) (w 0x15c6ba811680af 0xd40258133005a 0x21400280590012 0xb601d8d9f004e)) (q (w 0x53c1a281bd1c09 0x13c029801f0042 0x9c0428087005a 0x367c004803500e6) (w 0x34002803b0266 0x255a013c0590096 0x322016cd9f0266 0xd141cb80d101b2))) (q (q (w 0x367c2288a15089a 0x4cc016804f0076 0xd43b4802b0096 0x367c00280590012) (w 0x156a016c03b004e 0xbbc1d783b303e2 0xec6cf803500f6 0x14c40f5816680e7)) (q (w 0xebc1d940758076 0x1d40648d9f006a 0x6ec6ba87a900e6 0x7c06880d501b2) (w 0xe5c016804f00a6 0x241a287a7006a 0x11442298d9f0ed2 0x4cc02c8027089a)))) (q (q (q (w 0x12c00680050076 0x3601d8ca50056 0x2401087231c31 0xec44a2832b14da) (w 0x4cc00580fd07c6 0xec6cf8ca5000a 0x1ec0924021801a 0x4cc07c8035004f)) (q (w 0x20419a402b801a 0x14004850101ea 0xec6cf8ca5001a 0xbf417c816a805b) (w 0x367c01680210056 0x32015c00d0076 0x367c016803518e2 0xbe408f404b8076))) (q (q (w 0x6740164053810a 0x940274059801a 0xbf40134025803e 0x1640258025029e) (w 0x3e401a802b00a6 0x340998021005a 0x8601d8d9f194a 0x6dc00480f90331)) (q (w 0x14099803f05fa 0xec6cf8ca5001a 0x9e169800c804b 0x4cc05481cb0301) (w 0xae01d8ca51b3e 0x1de2016c1fd1679 0xac21c894f169e 0x53c01084530f4e))))) (q (q (q (q (w 0xc043d48ca5004a 0xae01d8d9f001a 0x211429888710b49 0x12e2d885bf0f42) (w 0x8402589410f4d 0x329400f802d0f46 0x4cc6cf8025029e 0x2a454e402d8076)) (q (w 0xd0c27e802c8097 0x2b7a016c0210f52 0x329436184fd010e 0x334a027cd9f0602) (w 0x7c09980e502fa 0x135402b4059994a 0x164043834506d2 0xb5c180802b005a))) (q (q (w 0x14c012814f004e 0x346528d9f01f2 0x135a02bc03b0266 0x17742d880150c42) (w 0xec3d180210016 0x1e9c15385fe802b 0x8c2f08707002a 0x21c43e834500ae)) (q (w 0x12c016804f00b2 0xb5c18087a90056 0x53c0038021004e 0x32946cf80f900a6) (w 0x94099800d0076 0x24da003c00d033a 0x53c00f810502fa 0x28c04080530242)))) (q (q (q (w 0x4cc003800901ea 0x367c652800d000a 0x20a003c0250076 0x7c1a2814f0432) (w 0x3d4051808117ee 0x10400487db00a2 0x367c0128007006a 0x1401d8133194a)) (q (w 0x16343b44005801a 0x95a003c7790eb2 0x188c1478c4902ee 0x37441a2400d8016) (w 0x12ba00ac85b053a 0x22c450f40218016 0xa345f885f88047 0x11dc45885f8804b))) (q (q (w 0x14aa013c71b08b2 0x53c5c9830f1b02 0x1e7a015ce47093a 0x76451a8867069a) (w 0xac3d48a090026 0x1d0c077863d0d56 0x182c35786970e22 0x1da42f585e1038a)) (q (w 0x10f42208c290872 0x1cc404a80110ef2 0xa22009c00b0f0e 0x30a40108013004a) (w 0x1f52012c4390016 0x2c3c3818504ea 0xcb43bc402b8eb2 0x3a424785c90e86)))))) (q (q (q (q (q (w 0x188c3b4821f0416 0xb60058787012e 0x1dc2e482010055 0x61413a8787012e) (w 0x21fa015c7590016 0x53c3bc80230a3a 0x39c1858b9f017e 0xac2f5821f0c8a)) (q (w 0x188c0128759005a 0x1e1c3988c290872 0x52c00640238016 0xd3c0a740238046) (w 0x4472a891b05fe 0x1dc3438ca50052 0x2f40998c290872 0x2c01187870e62))) (q (q (w 0x4c012c2270047 0x20340a083548027 0x1a1c3a1813f0ef2 0x1dc07486450d2e) (w 0x1e1c10f85eb0bc2 0x4a015c7690016 0xac3ac865b001a 0x1cc40118c290872)) (q (w 0x39c5cf40138016 0x53c015c6230c16 0x9c3c38731012a 0x30a401280230026) (w 0xad201dc4390016 0x3401d404b8c46 0x10e40128013004e 0x3600580231852)))) (q (q (q (w 0x3294014880d1b1d 0x10e4011800d0266 0x17e2006c00b1852 0x1e1a009c8b1135e) (w 0xa1c02d40238016 0x1a5c2f586450ca2 0x2543d3859d0bc2 0x1d62012c00d0046)) (q (w 0x1e1c013c7a7035a 0xee005800d004a 0x1e1c6528011004d 0x9e005800d0076) (w 0x9201dc49d0e85 0x7fa012c011194a 0x9ec027c5eb0ce2 0x78417e813a80a3))) (q (q (w 0x1d6402887a680af 0x1e1c013800d0e5e 0x1052012c00b004a 0x1c2432086bb07e2) (w 0x960128730804f 0x192c141807f002d 0xd240e286810c9a 0x1da4000863700b6)) (q (w 0x10541eb83cf0ef2 0x194432286bd0d2e 0x2542f585e11062 0x118a00bc00d0046) (w 0x91c3cf811b097e 0x39c40b802b0512 0x9400680170c16 0x16a00bc023012a))))) (q (q (q (q (w 0x1a5c3bc875904ea 0x17ac2f086510c8a 0x340118095002e 0x17dc1f08b42802f) (w 0x11642e5828d189e 0x94005814f0cb6 0x166579834480a3 0x11d420984cb10a2)) (q (w 0x22425c87b3070e 0x214202dc017004a 0x205c3cf407387c2 0x2c028815f00eb) (w 0x2541138025001a 0x1d2028c0170046 0x254113800d00b6 0x16e02880170046))) (q (q (w 0x14402d822108e1 0x1460118095002e 0x1de43ac8275000d 0x1c6c0a74007812a) (w 0x17ac35e84150796 0x1fe012800d00b7 0x13743ac81510461 0x1af427d8417068e)) (q (w 0x188c2f5807700ea 0x12a041c025001a 0x188c27d84b9135a 0x20c03f404b8016) (w 0x1c1588095002e 0xaa00bc02300a2 0x1440038017012a 0x16403440078046)))) (q (q (q (w 0x11d420988510996 0x12c25c808b070e 0x329400340178c46 0x33e441f88e0800f) (w 0x12c427d84f90b2a 0x96c0a884df09ba 0xd1c37a86870416 0x17a403b87690eb2)) (q (w 0x3431180b31062 0x2c0088787004a 0x1d64089802c8097 0x94311804b0e26) (w 0x1c008800b0e5e 0x5e40a7402d8042 0xd1c05f86e506be 0x9400687590b9a))) (q (q (w 0x1c008800b0f0e 0x3403a402d805a 0x44005872f0f0e 0x329a006c007005a) (w 0x940148e551c96 0x1cc40068133000e 0x2db40508372800f 0x554136888513da)) (q (w 0x58c003800b0c46 0x2a243ff400d8b3a 0x1a1c31188430ef2 0x34012c75900ee) (w 0x2092014c02300ee 0xc2c32b86971086 0x360068076805b 0x12e0098b9f029d))))))) (q (q (q (q (q (q (w 0x1da2009c013029d 0x266c24780e70096 0x188c3bc8759013a 0x343c385eb0c8a) (w 0xa421c8ae50016 0x188c0254051800e 0x1663eb87928097 0x1da41cb8a790095)) (q (w 0xd2424786e516ae 0x39c3bc8759068e 0x188c3058831082a 0x17ac35e8029000e) (w 0x144005800d0f0e 0x14604e87588053 0x2c00687870052 0xa61548006801b))) (q (q (w 0x1a6675831b07f9 0xd5c0468d53097d 0x188c0ba80a5029e 0x1c0b187bd095e) (w 0x2a545c940758016 0x58c03a80fd1c72 0x68a03ac00b095e 0x26c407e87a90186)) (q (w 0x8043b4843f0876 0x2742e48ceb004e 0x1de403a87591086 0x1c442f38d9f021a) (w 0x1e1c03b86870bc2 0x1e9c00584af08ba 0x234412d4027801a 0x1a1c311820b0886)))) (q (q (q (w 0x2c3c3809d00ee 0x20e6e180ce80ff 0x4e0038ae50025 0xd1c02986e5029d) (w 0x10e453c85cd0082 0x1da407e80830026 0x1d43ac877900fe 0x367c3c38133000e)) (q (w 0x9c00584af001a 0x4e14f8e14801b 0x53a013c54b11cd 0x106003808d01ae) (w 0x2a9c01180251346 0x3425e800b095e 0x12f40c187688047 0x1d62029c00b095e))) (q (q (w 0x1e1c3bc8769005a 0xb6006800b00a6 0x53c5f981970ec9 0x2843e88cf302a2) (w 0x1e7c004808d069a 0x268c05287a30f4e 0x1b6c00384bd095e 0x1e1c012800b0bce)) (q (w 0x34011802d0562 0x13fc11d40238016 0x53c14f854d0bf2 0xb6003832114f2) (w 0x12bc0118b8b1476 0x14e00684bd0016 0x16dc3e18bb3029d 0x12f40038299011a))))) (q (q (q (q (w 0x274034854080eb 0x1a2c3bc87690eb2 0x1d403b86870bd2 0x268c011850f0f0e) (w 0x14c25e800b095e 0x540a74069801a 0x11b45458a790cc2 0x2c0c2be83630746)) (q (w 0x8c0298069033e 0x1c0058623095e 0x16da00ac00d097a 0x6ca011c007052a) (w 0x14e1a684c709c2 0x544034c6231659 0x1e843cf834d0d8e 0x2c3c38015001a))) (q (q (w 0x1e4c64d848e80eb 0x22242f486f51c46 0x188c3bc87690eb2 0x2163c38015001a) (w 0x191409880e70095 0x9046a4404b8bd6 0x138414c82650bee 0x1b1c26187a702a2)) (q (w 0x1e1c003834d03f6 0x179c36d80878016 0x54414c86f0812f 0xd340fd86c70f4e) (w 0x1e8c44480970147 0x1c3c387a10f3e 0x3403a85e70db6 0x21404bc0150016)))) (q (q (q (w 0x1e0402540858016 0x12e0038623013a 0x1e9c053c5cd0872 0x179c36d81fb069a) (w 0x1e84042800b0f0e 0x1e8c006879f002a 0x5604b875900ea 0x11b457d803f00cd)) (q (w 0x8c045814f0012 0x268c0c1808d014a 0x3425e80070c46 0x12bc00a8d9f0266) (w 0x1a43d140238016 0x10201fc7a1010e 0x3f43d180830c52 0x1b1c0a8803f0146))) (q (q (w 0x1e1c00384af069a 0x546cf87a10016 0x1b6c01188890f3e 0x1bf2011c00d0bce) (w 0x28ec0168dd51086 0x27425784bd1716 0x1e1c00680230eb2 0x1fc3bc402d8016)) (q (w 0xfe00a80230eb2 0x12f40168d3d06c5 0x12bc00a8d9f001a 0x127411f402d8016) (w 0x1e8c0ca87a91052 0x2224363815100d2 0x3f401680c30f42 0xe441e5803f0ed2)))))) (q (q (q (q (q (w 0x1de409984af069a 0x1b8c2f087110f3e 0x3403b86870bd2 0x2c3c3809d1b3e) (w 0x3600a80230eb2 0x1d0c3ac898d0ed1 0x7b40a1833b04da 0x340088787000e)) (q (w 0x212c00340158016 0x11e408081648047 0x53c1788b1b1692 0x540cf8b4b19ce) (w 0x3431180210046 0xb61af814e8047 0x1c59b81ed1242 0x8e00680230266))) (q (q (w 0x8e01180bf0019 0x6d444982a50b71 0x188c295814f1296 0x50c490800703de) (w 0x3400381ef18a2 0x212c00a403f8046 0x14aa00ac007001a 0x7b469889210d8a)) (q (w 0x1060038133166e 0x2cc01f8363017d 0x2c0068041002a 0x992006c023097a) (w 0x1c0b1828b042e 0x11646424015801a 0x8e0068007053e 0x1d6442181090e85)))) (q (q (q (w 0x11843a987c0807f 0x1060068045061a 0x2e0450a8a7903e9 0x10e00680070086) (w 0x1ea43d082df01a5 0x118441a861880cf 0x7da034c00d0f3a 0x15a03ac62303e2)) (q (w 0x1d202bc00d0296 0x840068553092a 0x78c433800d0522 0x1de46cf81c480eb) (w 0x11203fc7430ed2 0x1043d44083893a 0x7540ec81f10d6a 0x1a7c3438d1102a2))) (q (q (w 0x1fc311884300ee 0x543ac87690ef2 0x210200ac00b0f0e 0x178427087a90a7a) (w 0x17dc02087a30e4e 0x5e422c8023053e 0x1de43b480150bba 0x1fc003800d045e)) (q (w 0x11b420585da802b 0x2bec5d9852908f2 0x22c0cb810f046a 0x3400586230972) (w 0x53a011c021029e 0x1fc00a80230112 0xc3c199861a8083 0x2160108623093a))))) (q (q (q (q (w 0x7041ab80c703bd 0xdc40a8816d0406 0x271c35a813303c6 0x210c01287a91a22) (w 0x1a1c02080850eb2 0x1de43b480770d3e 0x1c31180230f42 0x69c03f800b0f0e)) (q (w 0x82011c015029e 0x14f406040298052 0x1e8c39382e10083 0x191c0f1807506e2) (w 0x1da43d0875900ee 0xa402187a90ef2 0x53c01185dd002e 0x1fc010800d002a))) (q (q (w 0x7c4449401581d6 0xc9a00bc6230a8a 0x11c16b837d1092 0xcc30c83450092) (w 0x11dc235854b03b2 0x111462081a10796 0x213c26d835b071a 0x11843fc8009011e)) (q (w 0xa2c2118663042e 0x1c006800b0c46 0x5c283802d0042 0x2c3c38d9f0ef2) (w 0x2a6c0a74017802a 0x3400b849d008a 0x310400440178042 0x33cc4c380a103d2)))) (q (q (q (w 0x5e00380170047 0x1c04681e51881 0x367c3bc801b005a 0x38345914017802e) (w 0x1c145808d0ff2 0x3dc52f401b8042 0x241f482230142 0x53c0f180cb0382)) (q (w 0x1c00b813d0036 0x1c011800d0042 0x241f48172802f 0x8400684610d5a) (w 0x844b9839e8037 0x53c0b4801a8047 0x1ae4083401b8046 0x7419384390d2e))) (q (q (w 0xd141e58b0103b2 0xb5c12481d303ae 0x1864290884f09b6 0x239c01382ad155a) (w 0x3423080070c46 0x84011814f00d2 0x210c0a2401d8006 0x136c3b487430eb2)) (q (w 0x367c3bc801d08d6 0x53c230800b0f0e 0x3400d80210046 0x53c0418015002e) (w 0x6e0118021001a 0x1e1c3bc803f0ed1 0x39200ec0170016 0x75402a81770fe6))))))))) (q (q (q (q (q (q (q (q (w 0x840068623092a 0x1c09e801f03d2 0x183c28f82348047 0xfa42418023001a) (w 0x3dc040813d0246 0x340f48c410012 0x52c24e800701c2 0x8400e80170036)) (q (w 0x1adc54387968037 0x76421d83db06e2 0xc8c02783910412 0xb7c028834d0b92) (w 0x1e7c3d387591086 0x6c3d487790ed2 0x8422e800d002e 0x5e00a800b0f0e))) (q (q (w 0x6842fb8ac90a11 0x23422c845714f2 0x84006814b0cb6 0x276200dc0070532) (w 0x3406580090446 0x53a00ec0070ff2 0xa6400d801d019a 0x6e00b8015000e)) (q (w 0x29e42fb82e50a11 0x194c22c829f08ae 0x7600680070296 0x3104004808101c9) (w 0x7a4070801f054e 0x10e400e835f029e 0x18c40b81331b3e 0x5c00d879f00a2)))) (q (q (q (w 0x8422e8007001a 0x5e00a800b0f0e 0x7c46348c6d00a5 0x6e00587870c46) (w 0x78c3d18c6d0fa1 0x33cc331814f0036 0x18c2f3808f0db6 0x188c3cf87a7069a)) (q (w 0x2c3c3845d000e 0x76010800d002a 0x1f440a88b931c71 0x132c10b801b0f46) (w 0x1e1c1a6800d0976 0x4b41c8401b8016 0x179c36d801b0796 0x743d3879f069a))) (q (q (w 0x5400580170f0e 0x7601287868037 0x17241c88201038d 0x1e7c1a688431936) (w 0x1e1c006801b0eb2 0x8400b84bb0016 0x241c41b401b802a 0x1fe400486231726)) (q (w 0x3414c874b0f9a 0x5c25d8023800e 0x9600d80150042 0x1e7c3ac8c9b00c5) (w 0x11740068025004f 0x54010800b0f0e 0x8e0118020804b 0x342a880690469))))) (q (q (q (q (w 0x169c24381be8053 0x1c742d787e90102 0x10e41e58653048a 0x326c16f85cd0722) (w 0x1d6401487a90ef2 0xd342f087110046 0x4cc6cf87690f3e 0x5c25d801b004a)) (q (w 0x1c0058787002a 0x9aa00ac021001a 0x2e5c00480a113ba 0x3400582211222) (w 0x7400bc021000e 0x1e1a00dc00b002a 0x16a00ec00b0096 0xac21c83470dca))) (q (q (w 0x1d6464d801d014e 0x1e1c010800d0036 0x9c0058015002e 0x1e1c010845d001a) (w 0x5e0058015002e 0xb5c2d7897d0631 0xfa426d87a906ce 0x14042b0836d0f42)) (q (w 0xa8c5a3800906ae 0x56c0f480e1111e 0x2ce40058623029e 0x5c6cf80fd00ae) (w 0x2e00a800d0042 0xe3c1f484bb0995 0x38444780090a02 0x15c005814f03d2)))) (q (q (q (w 0x5c6cf80fd1672 0x840068623002a 0x31440a182508017 0x2c003862303da) (w 0x3192005c8df000f 0x77465b400d800e 0x5e0038c2e802b 0x5200dc0070c49)) (q (w 0x220a00ac54103b6 0x1e1c3ac8843013a 0x6ba00ec0050ed2 0x1a5c07482dd04a6) (w 0x543d140218bc2 0x9643487928047 0x9e3c98cff0a9d 0x39c07482b90e85))) (q (q (w 0x9b41f34029800e 0x1f843ef89a502a2 0xae00383c716be 0xf4c530834d060d) (w 0x32ec0c8402d8136 0x205469785b50352 0x1e1c015875909ae 0x1e8c3ec808f005a)) (q (w 0x1e4c02c87a70f3e 0x17843838697001a 0x17ac36486bd0d5e 0x5c2f386db0c82) (w 0x22015c7690a1e 0xe42016c8b5078e 0x1d0c50883cb025e 0x1c1a680e701d2)))))) (q (q (q (q (q (w 0x1ba41e085428067 0x18cc1bd8bf505b6 0x182c0478dc504c6 0x29cc3e881510066) (w 0x268c0168787069a 0x143c30084bd0ad6 0x1bbc34b879f09c6 0x17ac35e87690bc2)) (q (w 0x1dc32385e70db6 0x14c460e8570807f 0x16cc16b861d1596 0xde424e85af0b6a) (w 0x1d6418484d71a5e 0x1e9c3cf84e3007e 0x1a5c00687a30056 0x5c2f087070dde))) (q (q (w 0x14640ec8c3a8057 0x1bbc1dc83bb0aee 0x1f3c01fc1510bc2 0x1e7c3d186d3112e) (w 0x1b8c44487a10f4e 0xac2f389830db6 0x6c2015c017001a 0x2c5c2d385a5050a)) (q (w 0x16c416f8a811412 0x1c443b487a70f52 0x143c01585e10d2e 0x32743c340438ade) (w 0x61c67487310402 0xfdc136827f050e 0x1d64383864703ba 0x1dc5048ce310c2)))) (q (q (q (w 0xb7c38680ed0bc2 0x1ea42d887ed09c6 0x1da43d3879f0f46 0xac00b850f0086) (w 0x63429d85148087 0x29241f987e4808f 0x2c5c17d82e302e2 0x1b6c371886119c6)) (q (w 0x164c34b87070e22 0x179c4c182df1412 0x1e7c3d485b10bc2 0x22243d087690f4e) (w 0xae00b802b0086 0x1c0c6be820d0c75 0xb6416d863f028e 0x15c2021c5e70dee))) (q (q (w 0x1a6419240498a6a 0xae01587788097 0xb5c30d87050c31 0x1bc0a484ba809f) (w 0x28443a140518eb2 0x2742c64053800e 0x1e7a02bc8430eb2 0xf8c3c380170066)) (q (w 0x39c07480530056 0x18a029c0590ed2 0x14c3d4405b825e 0x9a410b825680a7) (w 0x2b42b58161177e 0x1d64cd875880d3 0x25ac04f407f8f0e 0xe1433585490796))))) (q (q (q (q (w 0x1b2420787a10f26 0x1764003808f0bd6 0xac127860b0976 0x14c3b4800b002e) (w 0x19ac20883fa8103 0x1e843d1879f0f26 0x1af4364800b0976 0x17842f5860b0e0e)) (q (w 0xac00b80810f0e 0x14c3b487a7001a 0x1e8c027879e8103 0x1a5c1bc87070dde) (w 0x1fc03d87590bc2 0x5c04085eb0c8a 0x14c3d3800d0056 0x2064f883d8809f))) (q (q (w 0x2d7a027c04f0f51 0x182c04783e300d2 0x24d438f4083800e 0xe4c3218ab10402) (w 0xbc41f80830976 0x1c941f1894311b2 0xbe003860b011e 0x10ec60e80490d55)) (q (w 0x1e841fd863d087e 0x12ec3d1879f0f9e 0x1c1c377800b0f4e 0x26c2f586bd0bc2) (w 0x182c006802f0f0e 0xac00b87690f52 0x18b2017c04f00a6 0x1441ae876f0872)))) (q (q (q (w 0x1d4426c809d0f0e 0xac00b87730ed6 0xe1c25d4049811e 0xf8c0378789007a) (w 0x1e1c39b849d016a 0x8404e80930e9a 0xf2028c08f0ebe 0x40c1c3851f040a)) (q (w 0x12ec41f88d905ae 0xd744a1806d06f2 0xf8c3ac806f0e4a 0x124028807f000e) (w 0x178434b802b009e 0x182c2f58645011e 0xf60298017005e 0x250c25d81cd0fb5))) (q (q (w 0x1ce41f1806f06ba 0x274049874f0f0e 0xf43ba87610042 0x5c017860b011e) (w 0x1c02780530056 0x266c03089c6805f 0xf6015875109b2 0x152423484890101)) (q (w 0x17ac3648385180e 0xbc3b3876d00b2 0x126207802b0016 0x1da416f80590385) (w 0x3cc058404f805e 0x127c3ab405184be 0x182c38f825300ba 0x2a0439480b900a2))))))) (q (q (q (q (q (q (w 0x1914207804905be 0xbc2f086970bd6 0x2c5c01e4049809e 0x14403a403d8ee6) (w 0x19040248787007a 0x17ac2f386970c8a 0xf6017804f0bc2 0xf7a024c45d00b5)) (q (w 0x1d340048497071a 0x13c2398730809f 0x16ac1d880a9015a 0x39c1f187e70e4a) (w 0x16c3d8404f800e 0x3a4027878708ba 0x51a027c60105be 0x19e410788fb0352))) (q (q (w 0x28240b880010c76 0x93c16f886104fe 0xac00b804f01de 0x60178769007a) (w 0x5c413f805d0ced 0x2184305871f0f2e 0xb7c12787a71412 0xbc01587690002)) (q (w 0x4e469087248003 0x94c25d873b01ce 0x21843ac806f0042 0x15c3c3404f85be) (w 0xb7c4308729009e 0xbc01e80010ed2 0x319a000c0170056 0xae1338269042e)))) (q (q (q (w 0xc1a000c0010ef1 0x1abc33e834d01e2 0xbe2f586c90d7a 0x1e1c3d380170f3e) (w 0xf63c98001000a 0x1bb42ab88d70f41 0x7c02a83bf1812 0x327c022814f03fa)) (q (w 0x143c381330176 0x13e65287931b3e 0x1462338b750b45 0x4b440b843f12d1) (w 0x143c3846900a7 0x298421f895480af 0x122c244805708be 0x17ac36486bd01e2))) (q (q (w 0x14202dc0050f0e 0x62c02d80250ac6 0x13c3d482df0f2e 0x1b242f087110f26) (w 0x1b442f940258bd6 0x1fac23383cd0702 0x17ac36485e10e0e 0x13e35286ff0dae)) (q (w 0x28d402b86d1065d 0x1af435786d7009e 0x1e1c1a685eb0d92 0x28d402b404f800a) (w 0x1e1c1a68c07070a 0x1b441604051800a 0xb7c02d840d14ca 0x14425b86d7009e))))) (q (q (q (q (w 0x943d184e30da6 0x1e4c0028787069a 0x178438886ef0d2e 0x1b6c2f586c90d5e) (w 0x10fc2f940258bce 0x124c36686690cde 0x14d41cd8570809f 0x11a423383f3009e)) (q (w 0x1b242f087070dde 0xf4012404f8bd6 0x1e9c3b480170f3e 0xb02012c00100b2) (w 0xf60028787087e 0x143c3840d00a5 0x1fac27185e10dde 0x7c4514841a80a3))) (q (q (w 0x1c35e84190796 0xec2f5801d025a 0x1e7c1a68025026e 0x40028787002e) (w 0x21d408a857a803b 0xf2c02a804d12b6 0x1af400287870832 0x4b40038133167a)) (q (w 0x1140a7801f03fa 0x32942f58c9f003a 0x9409b803b1b3e 0x1e1c00b879f069a) (w 0x17ba00ec001000a 0x10645ab858b0782 0x1c1c37780050f0e 0xf42f586bd0bc2)))) (q (q (q (w 0x1b6c36984e3025a 0x1e1c3cf834d0bce 0x143c25b403d800a 0x290c368895b0dae) (w 0x241de80190782 0x21d423d80fb06fe 0x4cc40b84190796 0x32942f586bd0d5e)) (q (w 0xd342f386db0da6 0x367c34180050f0e 0x1e8c01e812d000e 0x5c3d3879f003a) (w 0x9400081370076 0x10fc5ab40198f52 0x4b41a688170832 0x16c467185a5073a))) (q (q (w 0x178438880050f0e 0x763cf85eb0d7a 0x1064032863d0b35 0xd3400e812d0d7a) (w 0x1e7c2f580050f0e 0x4ac00c82df0e3e 0x9422e87690f4e 0x63bc80170002)) (q (w 0xca200cc05b00a1 0x1e1a00ec27303ba 0x8a2012c45b18de 0x1074134403d8156) (w 0x113c402829702ae 0x943354045844a 0x182c364808f004e 0x1643c987690bd6)))))) (q (q (q (q (q (w 0x2caa012c0070f42 0x1a2c39683ad03ba 0x102432c826d031a 0x93c3e984470526) (w 0x17c040402785be 0x23c34e86c90cd6 0xb7c4168489004e 0x1ec20780450f52)) (q (w 0x9e1578cff0f26 0xd3437681110bbd 0x343d180270f0e 0x12ec3d08cff004a) (w 0x1e7c3c980590016 0x9600b80010ed2 0x2a040a7807d0f51 0x4f415d800f0026))) (q (q (w 0x5404c84530f46 0x23c04e87430f0e 0x1dc3ec80210d2e 0x1643ac811d0bc2) (w 0x401287690f26 0xc43c68d74801f 0x3ec01a8481024e 0xa5c2db4013800e)) (q (w 0x4e0358012802b 0x16bc073888b057d 0x132c269847f0402 0x30cc2fa4021800e) (w 0x1c1f185510c9e 0x1e3c01d8012804b 0xb5c16e837516be 0x70c01b8cdd011e)))) (q (q (q (w 0x53c1168b930c16 0x179c37b86270052 0x22243d08015116a 0xf1c25e802d1346) (w 0x3c4c186e3001a 0x1c00080170ed2 0x62c2d789cc8027 0xf142d281d904da)) (q (w 0x1c9c16f8a091502 0x268c3d080130f52 0x3c00687a3005a 0x17843888697097a) (w 0x400b879f0ed2 0x130c27380428027 0x2c01988890386 0x179c36d85dd0c02))) (q (q (w 0x124200ac79f069a 0x130c1c1821d09ca 0x1e844448427120a 0xb7c0e180e90016) (w 0x343d180150f52 0x1b8c0098787069a 0x1c442f389830db6 0x117400b879f0bc2)) (q (w 0x4e3b48001001e 0x40c255815316e1 0x2409c8771088a 0x1c1f180690ad6) (w 0xbd41308c3a802b 0x9b40ec81db1ca2 0x169402580790e2e 0x190c01085af090e))))) (q (q (q (q (w 0x5425d87270dce 0xf41f187a3049e 0x943d482df0896 0x5600b80070ed2) (w 0x1f1c00480cb00cd 0xfd4134802b02c2 0x23c04a87310532 0xd342f380630db6)) (q (w 0x343d180150f0e 0x1da400980170f3e 0x3c22e80010bba 0x24641e589fe801f) (w 0x1852009c007132a 0x16bc1e589e31562 0x74200ac5950b32 0x1c00a4021800e))) (q (q (w 0x1b2c6ca8804802b 0xa60038480804f 0x197a015c0071289 0x1c242402d800e) (w 0xce0038ac68063 0x318a01ac0071421 0x1c6394037800e 0x10e00388028077)) (q (w 0x167a022c0070991 0x1c0d2404b800e 0x14600384d0809b 0x1e1a003c0070761) (w 0x843bc4053800a 0x6010800080ab 0x843b480230ef1 0x1dc343816e8047)))) (q (q (q (w 0x1b8c023820b00a6 0x16641eb85950bd2 0x82c2f386f70966 0x53400a404780a6) (w 0x388c3c980470f52 0x1e7c3b484b30416 0x1bdc01180530f42 0x6aa00ac00b0bce)) (q (w 0x5c00a404785d2 0x1b2c6d58026802b 0x9e00a800b049e 0x401389230035) (w 0x9bc10189c6804f 0x1e8c39387a90082 0x14c3d080770d0e 0x1da401380010bba))) (q (q (w 0x8c02a800b002a 0x8e3ac8015801a 0x84011800f00a9 0x21b42fd8816801f) (w 0x99418184e1011e 0x12cc0a884c304d2 0xa6400587a10d8e 0x17b436e834d194a)) (q (w 0x402980210f3e 0x8e00a800f0eb2 0x1cf43e3803904d1 0x543ac82990e82) (w 0x23ec5c98c3a804f 0x2fa41328201042e 0x1ea416f897d0b5e 0x1fe43b48009004e)))))))) (q (q (w 0x2c3d08ca50532 0x8400780150eb2 0xa6402a80230662 0x3c3ac8021194a) (w 0x321a011c001002a 0x284004814f0d5a 0x1fe41ab81e303d2 0x58c4338b6d19be)) (q (w 0x1e8c01180050ada 0x1d640108ca50532 0x340008015001e 0x2007c2b10003) (w 0x72400d4015848e 0xbdc0c9858917f2 0x238002 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,186),(2,1761313),(3,990912328974418034),(5,235),(6,241),(7,59),(8,1581239),(9,7505108120034717828284770050531426),(10,1925274),(11,231),(12,37783396483986388269932570),(13,238),(14,11806425149669825126432),(16,193),(17,76473708756678421620547699),(18,9335174024062784168050),(20,120960977551514),(21,120410617782426),(22,986399381619105906),(23,544998783743385687),(24,1053962723422060682),(25,986399382491603098),(26,1139531116342124698),(27,1053963273782313099),(29,990912328303599755),(30,1035946124077326450),(31,109411956121226939980111911),(33,118210990121095),(34,76171477238713925323776114),(35,4611978785942164299816),(36,8080187371272991408155),(37,7708211984171665776226566818062434),(38,76170960698353014797861020),(39,168800160878696226338183406974119444709402),(40,1139531115805499549),(41,704545),(56,8338910223695779127410),(57,1121520566727778418),(59,432),(72,4169374036058775887944),(89,139102583791803),(95,1917121),(105,309521281802300121991927529504),(131,12618608874393092939858),(141,1121499123834781831),(194,117660294545472),(199,13355924648408021155858),(205,8338914727844826472562),(243,69520318695538267999698986),(253,108203325485551235583762519),(264,842266599142613106),(266,828762948898177171),(269,102816485367922),(271,83566574960666),(272,102816619585650),(274,1139547609688113266),(277,819754100241612915),(283,11611226278),(302,1135039063197958186),(316,11437526317883373985814),(345,9298023807091399868477),(347,623994323982949520452337795132),(371,8782565635006665274859172003053597),(404,1441187618644951072),(431,1925293),(434,986406529451647123),(444,11806461178467179749408),(464,9150666053128802877545),(466,8634062633022300176498),(474,563012083009683516),(482,4612203994514123972650),(490,886437612163876186140134916160),(497,120410953375858),(502,121510397894811),(513,846779546564911218),(533,9298194926832661831741),(537,75263159303789047847223432),(567,76472712537912401219207283),(594,116004315774998),(606,15436898419),(619,113648177709826069652488308),(640,842271545871089778),(657,15906463915),(676,50032745381907),(680,139104933027954),(722,1711436585663037500),(735,4612231017211802509372),(738,1017928977057505394),(740,30790016974870),(751,409875400350056518),(752,413),(755,420),(757,428),(758,424),(760,58830046847058),(771,124259646742642),(772,124259109585010),(773,2147696662),(789,9187464955233519591538),(794,986407080079966322),(801,1017933926738837618),(804,37783101309053563839332412),(819,261237368642953256),(829,76472675608380615521681522),(835,3547447),(838,1017933926738862194),(839,9335174021861613166706),(840,1121520564580032626),(842,76473708738656327737770163),(847,3547457),(849,842273196212314227),(862,3514711),(868,3514715),(869,1139547610090455154),(873,13208413754460270772294),(878,3481959),(883,1099002568590942322),(886,481941791085092944),(888,1121499123901980838),(889,1099002566443196530),(891,3449203),(892,846779546565165170),(914,986406526230118514),(915,138554573144173),(921,9334894774494520754291),(933,1121520564311597170),(965,517972787932512298),(973,6936818044912748806259),(998,1017933924591100018),(999,136354877808745),(1009,1139513522343993458),(1016,842273747041992818),(1018,3547423),(1019,15772115110),(1026,1139547610090717298),(1032,1103481976277581939),(1035,56630755123222),(1037,58830449360938),(1039,59380809293866),(1044,103914385932346),(1045,136901614207129),(1055,139103053766856),(1057,136352328237113),(1066,9335174016363585175666),(1067,102815814008966),(1079,950359589014364275),(1084,13872514559911175979064),(1086,121508719665298),(1091,517973337956999210),(1092,128658296430691),(1094,14631010331),(1099,108203325485551235583762470),(1100,846779546565034118),(1103,1116998272918454304),(1119,28590255439890),(1120,9150639008432972570679),(1122,8080516178031825715357),(1125,1071985919098314891),(1137,3481963),(1160,120409074057355),(1162,8634112159971199967296),(1171,1135043461982617789),(1180,1121530462131003561),(1196,15772115113),(1210,136902151053472),(1229,1288077325875019802),(1240,1139531114798792861),(1251,1396163716999209010),(1266,1139513521673158810),(1320,1139516821147566234),(1328,1540287703315832914),(1339,136903762043084),(1340,136903761952921),(1421,102816485294234),(1422,1139531114798727325),(1444,103366643761299),(1467,9335133493862006169661),(1483,100617260572807),(1494,9335151511013456052395),(1503,118209782366343),(1505,1058470171877269642),(1511,9335151511563211866284),(1520,11409891463),(1524,9187577558973266985127),(1536,1139547610761617589),(1552,136349643120727),(1618,12886147105),(1620,842273747646120104),(1622,13208413754460270772299),(1643,1135009920837574749),(1652,62476251402708055010567876863376916520),(1663,14630608971),(1666,1139516821147631786),(1743,12886179873),(1855,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2441957 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x34145a48811179d 0x417b80230e66 0x79c1dd83d48047 0x17b436e8783122a) (w 0x135c5bb8378804f 0x1c1c34b87590f4e 0x62c2f080270073 0x148c34a40278f42)) (q (w 0x1444d8849d006a 0xd600080fd0602 0x64c0058023004d 0xd46cf40278002) (w 0x9e0058023004e 0x1de439985e10071 0x9c0008b1d1b3e 0x21e2011c00b0046))) (q (q (w 0x1edc3dc83a11182 0x9e2f087070eba 0x1b742598cad1035 0x1c9c44340358bda) (w 0x2fc01380398f3e 0xde43b040418316 0x199a02ac5bf056e 0x10ac3b08035003a)) (q (w 0x1d0c3bc82eb05da 0xb4c3cd80fd045e 0x178434b805505ae 0x400780270082) (w 0x14c0fd879e806b 0x9c2f686dd006a 0x8c01087a30f4e 0x21bc01840238016)))) (q (q (q (w 0x458d82d50d46 0xd601c87a0804f 0x201cc21b0001 0x14040004041833e) (w 0x15e080800080ab 0x202cc0ff0001 0xb2c000405b81fa 0x17e167800080bb)) (q (w 0x2030c2d30001 0xc04000406385a2 0x19e16a800080cb 0x2034c2210001) (w 0x674000406b8326 0x1be162800080db 0x203ac2fd0001 0x3c41440798592))) (q (q (w 0x1f62e2800080f7 0x2016c02d0001 0x844000407f8cf6 0x20e34780008103) (w 0x2042c6910001 0x2f0c000408794a2 0x22e3fb80008113 0x2046cc010001)) (q (w 0x32a40004093963a 0x25e3798000812b 0x204cc6f90001 0xec000409b9132) (w 0x27e20180008077 0x2050c7f10001 0x256400040a3918a 0x29e4888000814b))))) (q (q (q (q (w 0x2054c00f05cd 0x335c00040ab8de2 0x1c60388000815b 0x2058c0b30001) (w 0x1f8c000404b8096 0x2d642b80008167 0x205cce7f0001 0x46c00040bb830a)) (q (w 0x3061b28000817b 0x2028c0510001 0x279400040c38566 0x316007818e8003) (w 0x1e82007c00f008d 0x29dc49c40478016 0x18c24c883f0c22 0x23c23740298052))) (q (q (w 0x39c03c860b0c36 0x234060822b0052 0x10641e580308053 0x266c04e834d01ce) (w 0x2340a780290f0e 0x221c40d853106fe 0x1fd43ac879f1112 0x2c2f586bd00ee)) (q (w 0x1b4035818b0046 0x62c0058035008e 0xdfc02887a88053 0x367c3cf878b078a) (w 0x62c01487a30f42 0x4a014c0210016 0x266c3c384530086 0x1d644448009043e)))) (q (q (q (w 0x179c37b80770fea 0x9c02c805701ce 0x9e0498d9f0027 0x2c01180290025) (w 0x16c259804a8027 0x1e846cf879f0f52 0xa401380130f46 0x1c4447180230042)) (q (w 0x4e00585e10bda 0x16bc05486e70f0d 0x1de442184d70e86 0x1741d240238eb2) (w 0x1c1c01140278c86 0x266a011c5e100ee 0x1d643fa879f0092 0x9c014c78700ee))) (q (q (w 0x2c00984bb00da 0x1b2c0378bce804f 0x11400440358aa2 0x135a021c3e30336) (w 0x16bc2f08707017e 0x9625d86e7004a 0x89442a83ed0001 0x1af41e581070872)) (q (w 0x8c2f58085100a 0x12ec01287870162 0x9c04980130016 0x176c30380368047) (w 0x1a3437383e30086 0x53c1b78432804b 0xd1403a81190c6a 0x2bc43e804d14ee)))))) (q (q (q (q (q (w 0x1c94003802b0006 0xe1f18061074a 0x15c02a862b043d 0x94039800301ce) (w 0x1d640cd86430d1a 0x9c009800b0976 0xe00980290046 0xd34018809d0949)) (q (w 0x846cf879f00b6 0x2c3ac805300da 0x9dc2e440078006 0x19c04e82010ef2) (w 0x2fc3d38d9f00b6 0x2c3ac8053000e 0x5640c440078006 0xb401980090a0a))) (q (q (w 0x17b4471851706fe 0x20ac0f4801f0a66 0x367c65287a300b6 0x53c01a89750f52) (w 0x4cc0c5806b00da 0x38a010c0850f42 0x15405b803b14f2 0xa9c00f8be1090e)) (q (w 0xb5c03a814f076a 0x1ea403080670102 0x32943d1805b0126 0x21401080bf1b3e) (w 0x4cc00287a1000e 0x2c25d80130006 0x225c01f86d28007 0x1e7c3d087cf1112)))) (q (q (q (w 0x17b436e88e30f4e 0x2e5c61040078f46 0x1e7c004878714c2 0x190c1e585eb0d7a) (w 0x1a43e6807d014e 0x2c00184bb000e 0xa5c0ab80aa800f 0x8541258be88027)) (q (w 0x16404d814f051a 0x4c03580bd016a 0x8da00fc003000e 0x2405e802182c2) (w 0x8e03380a700b2 0x6000804b0f51 0x402b80210171 0x1c444718023012a))) (q (q (w 0x1e8444485e10bda 0x7c009800b0f46 0x73a000c003000e 0xc5c00481bb02c2) (w 0x1f3404c874b014e 0x28c00080690106 0x12ec0038013003e 0x3400180110016)) (q (w 0xe05f889e8003 0x152400e8239117d 0x2fc3bc87590006 0x2eb2003c0770d3e) (w 0x1c6cf801b00ca 0x14dc38384d70b5e 0x1e4c67f881f0bc2 0x10405f87a30f42))))) (q (q (q (q (w 0x227a00dc0010316 0x18416b80651b3e 0x97200dc01b010e 0xa00fc18b0082) (w 0xe03082d7002a 0x178c21d8ce90b49 0x271c13c881704e2 0x8040018053013a)) (q (w 0x7c030806705ae 0x178434387070e22 0x1e9c3cf87a900ee 0x400d87590f46) (w 0x15ac46580888007 0x135c0ed8006802b 0x1de434f87070652 0x33fc03b85e11086))) (q (q (w 0x1e4c3d187a1017e 0x13140a8808a800f 0x5425885ed0dba 0x1e8c3e7879f000e) (w 0x12f401c814e800f 0x541af80a500be 0xbc02740158082 0x19400a87a119fe)) (q (w 0x2c405d8d9f026e 0x1e4c3cf80e70c02 0x1ea2002c053000a 0x1e4c00380050032) (w 0x1e8c3d3879f0f9e 0xe000800301ce 0x1fa002c5490189 0x39c446848700f6)))) (q (q (q (w 0x20141e584690be2 0x34a003c7930c02 0x1c3d4825d001e 0x33fc2a480c51112) (w 0x1a7c36488e3003a 0x1dc2f585ed0ef2 0x2c25d87a1017e 0x1e8c3ac80030bba)) (q (w 0x242001c0010f26 0x1bb440b85df06c2 0x2c3d08cff069a 0x1e4c0018053013a) (w 0x43ac87a30f3e 0x14c0024003801a 0x1e9c4448cff005e 0x238c3cf87930f42))) (q (q (w 0x16000800b0bda 0x2404f80b3124d 0x25c3048bbf007a 0x12ec002806900e2) (w 0x1600180010016 0x177a003c4b30189 0x1e4c1a683d3070a 0x3e02987a10f3e)) (q (w 0x15242f688e3000d 0x1e7c3c987a119fe 0x1e000800b001e 0x30c05080ad0c91) (w 0x2efc1e5806b0012 0x1f40a787a9007a 0x1e8404286cb00e2 0x43c9800b0976))))))) (w 0x1e8c03480130022 0xc0028007001a 0x2e 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h31 h48 h55 h59 h61 h79 h95 h103 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u72 := (R (R (R Z3909 u8 8) u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have good : Claims4 f s2441957 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33),Z1235,(R u98 Z2151 98),Z3177⟩,⟨Z486,Z1410,(R Z2326 u125 125),Z3575⟩,⟨Z664,Z1536,Z2691,Z3848⟩,⟨(R u82 Z1009 82),(R u39 Z1854 39),(R Z2907 u128 128),Z4076⟩⟩,⟨⟨(R u72 Z185 72),Z1274,Z2203,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z541,Z1437,Z2375,Z3620⟩,⟨Z719,(R Z1627 u31 31),Z2733,Z3884⟩,⟨(R u87 Z1065 87),(R u98 Z1936 98),Z2958,(R (R Z4136 u48 48) u112 112)⟩⟩,⟨⟨(R u72 Z288 72),(R u82 Z1323 82),Z2232,Z3333⟩,⟨Z588,(R (R Z1471 u31 31) u61 61),Z2594,Z3726⟩,⟨(R u72 Z817 72),(R u98 Z1736 98),(R Z2776 u50 50),Z3951⟩,⟨(R u82 Z1120 82),(R u39 Z2014 39),(R Z2990 u50 50),Z4165⟩⟩,⟨⟨(R u1 Z423 1),Z1381,Z2294,Z3488⟩,⟨Z615,Z1507,Z2647,Z3800⟩,⟨(R u87 Z960 87),(R u34 Z1810 34),(R Z2805 u114 114),Z4049⟩,⟨(R u87 Z1210 87),Z2096,Z3086,(R u87 Z1210 87)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1247,(R u98 Z2161 98),(R Z3200 u61 61)⟩,⟨(R Z509 u66 66),Z1421,Z2335,Z3589⟩,⟨(R Z668 u79 79),Z1541,(R Z2696 u114 114),Z3860⟩,⟨Z1021,Z1887,Z2912,Z4118⟩⟩,⟨⟨(R u65 Z226 65),(R Z1283 u81 81),Z2211,(R u63 Z3266 63)⟩,⟨Z548,Z1441,(R Z2379 u112 112),Z3639⟩,⟨Z723,(R Z1631 u31 31),(R Z2748 u125 125),Z3923⟩,⟨(R u18 Z1077 18),(R u98 Z1943 98),(R Z2962 u123 123),(R (R Z4140 u48 48) u112 112)⟩⟩,⟨⟨(R u72 Z395 72),(R u82 Z1331 82),(R Z2245 u48 48),Z3341⟩,⟨Z595,Z1481,(R (R Z2620 u55 55) u59 59),Z3739⟩,⟨(R u82 Z906 82),(R u39 Z1751 39),Z2783,Z3957⟩,⟨(R u87 Z1159 87),(R (R Z2058 u103 103) u112 112),Z2995,(R u87 Z1159 87)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1392 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3495⟩,⟨(R u15 Z621 15),Z1513,Z2655,Z3810⟩,⟨(R Z967 u81 81),(R u98 Z1826 98),(R u127 Z2843 127),(R (R Z4056 u48 48) u112 112)⟩,⟨(R u87 (R u72 Z1214 72) 87),Z2109,(R Z3093 u59 59),(R u87 (R u72 Z1214 72) 87)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1260 u17 17),Z2174,Z3222⟩,⟨(R u15 Z513 15),Z1426,(R Z2351 u48 48),Z3595⟩,⟨Z701,Z1547,Z2710,Z3873⟩,⟨(R (R (R Z1046 u5 5) u17 17) u23 23),(R (R Z1900 u97 97) u103 103),Z2932,Z4123⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1290 18),(R Z2219 u123 123),(R u63 Z3273 63)⟩,⟨(R Z560 u79 79),Z1447,Z2488,Z3697⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1649,Z2753,(R (R Z3931 u48 48) u112 112)⟩,⟨(R u18 Z1089 18),(R u98 Z1950 98),Z2966,Z4156⟩⟩,⟨⟨(R u72 (R Z402 u71 71) 72),Z1343,Z2258,Z3437⟩,⟨Z600,(R (R Z1496 u95 95) u125 125),Z2630,Z3763⟩,⟨Z917,Z1781,Z2793,Z4034⟩,⟨(R (R u87 Z1177 87) u95 95),Z2070,Z3004,(R (R u87 Z1177 87) u95 95)⟩⟩,⟨⟨(R u65 Z447 65),Z1398,Z2307,Z3521⟩,⟨(R u15 Z631 15),Z1527,(R Z2673 u50 50),Z3829⟩,⟨(R u18 Z981 18),(R u98 Z1836 98),(R Z2880 u55 55),Z4062⟩,⟨(R u87 (R u72 Z1218 72) 87),(R u34 Z2119 34),Z3112,(R u87 (R u72 Z1218 72) 87)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z1267,(R (R Z2196 u47 47) u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u15 Z524 15),Z1430,Z2363,Z3615⟩,⟨Z713,Z1606,(R (R Z2726 u55 55) u61 61),Z3880⟩,⟨Z1057,(R u34 Z1910 34),(R (R Z2938 u59 59) u61 61),Z4129⟩⟩,⟨⟨(R u72 Z277 72),(R u18 Z1306 18),Z2223,Z3323⟩,⟨Z565,Z1464,Z2525,Z3716⟩,⟨(R u15 Z783 15),(R (R Z1656 u95 95) u128 128),Z2761,Z3939⟩,⟨(R u82 Z1109 82),(R u39 (R u7 Z1965 7) 39),Z2972,Z4161⟩⟩,⟨⟨Z406,(R (R Z1366 u31 31) u59 59),(R Z2271 u112 112),Z3462⟩,⟨Z611,Z1501,(R Z2642 u123 123),Z3774⟩,⟨(R u87 Z949 87),(R (R Z1795 u97 97) u103 103),(R Z2800 u114 114),(R (R Z4041 u48 48) u112 112)⟩,⟨Z1182,(R Z2088 u33 33),(R Z3016 u114 114),Z1182⟩⟩,⟨⟨Z455,Z1403,Z2317,Z3559⟩,⟨Z652,Z1532,Z2681,Z3839⟩,⟨(R u82 Z999 82),(R u98 Z1840 98),Z2891,(R (R Z4070 u48 48) u112 112)⟩,⟨(R u72 Z1225 72),(R u34 Z2131 34),(R (R Z3120 u123 123) u128 128),(R u72 Z1225 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1236,(R u98 Z2154 98),Z3194⟩,⟨Z489,Z1411,(R Z2327 u125 125),Z3577⟩,⟨(R Z665 u79 79),Z1538,Z2692,Z3849⟩,⟨(R u82 Z1010 82),(R u39 Z1855 39),(R Z2909 u128 128),Z4077⟩⟩,⟨⟨(R u72 Z186 72),Z1277,Z2205,(R u127 Z3260 127)⟩,⟨Z542,Z1438,(R Z2376 u112 112),Z3632⟩,⟨Z720,(R Z1628 u31 31),Z2736,Z3885⟩,⟨Z1069,(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125),(R (R Z4137 u48 48) u112 112)⟩⟩,⟨⟨Z293,(R u82 Z1325 82),Z2233,Z3335⟩,⟨Z590,(R (R Z1473 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3733⟩,⟨(R u72 Z820 72),(R u98 Z1739 98),(R Z2778 u50 50),(R (R Z3952 u48 48) u112 112)⟩,⟨(R u82 Z1121 82),(R u39 Z2017 39),(R Z2991 u50 50),Z4166⟩⟩,⟨⟨(R u1 Z424 1),(R Z1388 u95 95),(R (R Z2297 u47 47) u61 61),Z3489⟩,⟨Z616,Z1509,Z2652,Z3803⟩,⟨(R u87 Z961 87),(R u34 Z1811 34),(R u127 Z2834 127),Z4050⟩,⟨(R u87 (R u72 Z1211 72) 87),Z2102,Z3087,(R u87 (R u72 Z1211 72) 87)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1248,(R u98 Z2163 98),(R Z3201 u61 61)⟩,⟨(R Z510 u66 66),Z1423,Z2337,Z3591⟩,⟨(R Z670 u79 79),Z1542,(R Z2697 u114 114),Z3861⟩,⟨Z1023,Z1888,Z2920,Z4120⟩⟩,⟨⟨(R u65 Z227 65),(R Z1285 u81 81),Z2214,(R u63 Z3268 63)⟩,⟨Z554,Z1442,(R Z2381 u112 112),Z3641⟩,⟨(R u15 (R u7 Z726 7) 15),Z1643,(R Z2750 u125 125),Z3924⟩,⟨(R u18 Z1081 18),(R u98 Z1944 98),(R Z2963 u125 125),Z4153⟩⟩,⟨⟨(R u72 Z398 72),(R u82 Z1332 82),Z2252,Z3352⟩,⟨Z597,Z1490,Z2621,Z3741⟩,⟨(R u82 Z907 82),(R u39 Z1752 39),Z2787,Z3958⟩,⟨(R u87 Z1162 87),Z2064,Z2997,(R u87 Z1162 87)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z1393 u95 95) u123 123),Z2303,Z3496⟩,⟨(R u15 Z622 15),Z1514,Z2656,Z3813⟩,⟨Z970,(R u98 Z1827 98),(R u127 (R u87 Z2847 87) 127),Z4059⟩,⟨(R u87 Z1215 87),(R Z2111 u97 97),(R Z3094 u59 59),(R u87 Z1215 87)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1262,(R (R Z2191 u47 47) u59 59),Z3223⟩,⟨(R u15 Z518 15),Z1427,(R Z2355 u48 48),Z3596⟩,⟨Z703,Z1548,(R (R Z2721 u55 55) u61 61),Z3874⟩,⟨(R u87 Z1051 87),(R (R Z1901 u97 97) u103 103),(R (R Z2933 u59 59) u61 61),(R (R Z4124 u48 48) u112 112)⟩⟩,⟨⟨(R Z244 u71 71),(R u18 Z1302 18),(R Z2220 u123 123),Z3317⟩,⟨(R Z561 u79 79),Z1452,Z2499,Z3703⟩,⟨Z777,(R Z1653 u95 95),Z2755,Z3934⟩,⟨(R u82 Z1103 82),Z1955,Z2968,Z4157⟩⟩,⟨⟨(R u72 (R Z403 u71 71) 72),Z1344,Z2259,Z3451⟩,⟨Z601,(R (R Z1497 u95 95) u125 125),Z2632,Z3765⟩,⟨Z926,Z1792,Z2794,Z4035⟩,⟨(R (R u87 (R Z1179 u71 71) 87) u95 95),Z2076,Z3007,(R (R u87 (R Z1179 u71 71) 87) u95 95)⟩⟩,⟨⟨(R u65 Z449 65),Z1399,Z2309,Z3524⟩,⟨(R u15 Z634 15),Z1528,Z2678,Z3830⟩,⟨(R u18 Z982 18),(R u98 Z1837 98),(R Z2881 u55 55),Z4063⟩,⟨(R u72 Z1222 72),(R u34 Z2122 34),Z3117,(R u72 Z1222 72)⟩⟩⟩,⟨⟨⟨Z175,Z1268,Z2197,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u15 Z525 15),Z1432,Z2364,Z3616⟩,⟨Z714,Z1617,Z2729,Z3881⟩,⟨Z1058,(R u34 Z1916 34),Z2946,Z4131⟩⟩,⟨⟨Z281,(R u82 Z1316 82),Z2226,Z3325⟩,⟨Z579,(R Z1468 u31 31),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3719⟩,⟨Z789,(R (R Z1657 u95 95) u128 128),Z2762,Z3944⟩,⟨(R u82 Z1113 82),(R u39 (R u7 Z1971 7) 39),Z2977,Z4162⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1367 u31 31) u59 59),(R Z2275 u112 112),Z3463⟩,⟨Z612,Z1502,(R Z2644 u123 123),Z3787⟩,⟨(R u87 Z950 87),(R (R Z1798 u97 97) u103 103),(R Z2801 u114 114),Z4044⟩,⟨Z1197,(R Z2089 u33 33),(R Z3017 u114 114),Z1197⟩⟩,⟨⟨Z471,Z1404,(R Z2323 u125 125),Z3560⟩,⟨Z653,Z1533,Z2682,Z3841⟩,⟨(R u82 Z1000 82),(R u98 Z1841 98),Z2897,Z4073⟩,⟨Z1226,(R u34 Z2134 34),(R Z3121 u123 123),Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1239,(R u98 Z2157 98),(R Z3198 u61 61)⟩,⟨Z497,Z1412,(R Z2328 u125 125),Z3578⟩,⟨(R Z666 u79 79),Z1539,Z2693,Z3854⟩,⟨(R u82 Z1011 82),(R u39 Z1866 39),(R Z2910 u128 128),Z4078⟩⟩,⟨⟨(R Z191 u66 66),Z1280,Z2207,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z546,Z1439,(R Z2377 u112 112),Z3633⟩,⟨Z721,(R Z1629 u31 31),Z2745,Z3886⟩,⟨(R Z1074 u81 81),(R u98 Z1938 98),(R (R Z2960 u123 123) u125 125),(R (R Z4138 u48 48) u112 112)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1328 82),Z2239,Z3337⟩,⟨Z593,Z1478,(R (R Z2616 u55 55) u59 59),Z3735⟩,⟨(R (R Z826 u79 79) u112 112),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2781,Z3955⟩,⟨Z1126,(R u72 Z2053 72),Z2992,Z4167⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1389 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3491⟩,⟨Z617,Z1510,Z2653,Z3806⟩,⟨(R u87 Z962 87),(R u34 Z1813 34),(R u127 Z2837 127),Z4054⟩,⟨(R u87 Z1212 87),Z2103,Z3089,(R u87 Z1212 87)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1254,Z2166,Z3220⟩,⟨(R Z511 u66 66),Z1424,Z2339,Z3593⟩,⟨Z671,Z1545,(R Z2699 u114 114),Z3866⟩,⟨Z1032,Z1898,Z2921,Z4121⟩⟩,⟨⟨(R u65 Z237 65),(R Z1286 u81 81),(R Z2217 u123 123),(R u63 Z3269 63)⟩,⟨Z558,Z1444,(R u127 Z2420 127),Z3652⟩,⟨(R u15 (R u7 Z729 7) 15),Z1644,(R Z2751 u125 125),Z3925⟩,⟨(R u18 Z1083 18),(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125),Z4154⟩⟩,⟨⟨(R u72 (R Z400 u71 71) 72),(R u82 Z1334 82),Z2253,Z3417⟩,⟨Z598,(R Z1494 u95 95),Z2623,Z3745⟩,⟨(R u82 Z910 82),(R u39 Z1763 39),Z2788,Z3959⟩,⟨(R u87 Z1168 87),Z2065,Z2998,(R u87 Z1168 87)⟩⟩,⟨⟨(R u65 Z443 65),Z1394,Z2304,Z3505⟩,⟨Z628,Z1516,Z2664,Z3823⟩,⟨(R u18 Z971 18),(R u98 Z1828 98),(R u127 (R u87 Z2850 87) 127),Z4060⟩,⟨(R u87 (R u72 Z1216 72) 87),(R Z2112 u97 97),(R Z3096 u59 59),(R u87 (R u72 Z1216 72) 87)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z1264,(R (R Z2193 u47 47) u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u15 Z519 15),Z1428,Z2361,Z3613⟩,⟨Z705,Z1551,(R (R Z2722 u55 55) u61 61),Z3875⟩,⟨(R u87 Z1052 87),(R (R Z1904 u97 97) u103 103),(R (R Z2934 u59 59) u61 61),Z4127⟩⟩,⟨⟨(R u72 Z275 72),(R u18 Z1303 18),(R Z2221 u123 123),Z3318⟩,⟨(R Z563 u79 79),Z1453,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3704⟩,⟨(R u15 Z778 15),(R (R Z1654 u95 95) u128 128),Z2756,Z3936⟩,⟨(R u82 Z1107 82),(R u39 Z1959 39),Z2969,Z4158⟩⟩,⟨⟨(R u72 (R Z404 u71 71) 72),(R (R Z1363 u31 31) u59 59),Z2265,Z3452⟩,⟨Z606,(R (R Z1499 u95 95) u125 125),Z2636,Z3771⟩,⟨(R (R (R Z940 u3 3) u17 17) u23 23),(R (R Z1793 u97 97) u103 103),Z2795,Z4039⟩,⟨(R (R u87 (R Z1180 u71 71) 87) u95 95),Z2077,(R Z3013 u114 114),(R (R u87 (R Z1180 u71 71) 87) u95 95)⟩⟩,⟨⟨(R u65 Z450 65),Z1400,Z2313,Z3546⟩,⟨Z650,Z1529,Z2679,Z3835⟩,⟨(R u82 Z997 82),(R u98 Z1838 98),(R Z2883 u55 55),Z4064⟩,⟨Z1223,(R u34 Z2125 34),(R (R Z3118 u123 123) u128 128),Z1223⟩⟩⟩,⟨⟨⟨Z176,Z1271,Z2200,(R Z3228 u125 125)⟩,⟨(R u15 Z531 15),Z1433,Z2365,Z3618⟩,⟨Z716,Z1618,Z2730,Z3882⟩,⟨(R u87 Z1063 87),(R u34 Z1922 34),Z2947,Z4132⟩⟩,⟨⟨Z282,(R u82 Z1319 82),Z2227,Z3327⟩,⟨Z584,(R (R Z1469 u31 31) u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3722⟩,⟨(R u72 Z814 72),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2767,Z3945⟩,⟨(R u82 Z1115 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2978,Z4163⟩⟩,⟨⟨(R u1 Z420 1),Z1369,Z2276,Z3465⟩,⟨Z613,Z1503,(R Z2645 u123 123),Z3789⟩,⟨Z951,(R u34 Z1801 34),(R Z2802 u114 114),Z4045⟩,⟨Z1200,Z2093,Z3071,Z1200⟩⟩,⟨⟨Z472,Z1406,Z2324,Z3572⟩,⟨Z654,Z1534,Z2683,Z3845⟩,⟨(R u82 Z1007 82),Z1850,Z2904,Z4074⟩,⟨(R u72 Z1227 72),(R u98 Z2145 98),(R (R Z3122 u123 123) u128 128),(R u72 Z1227 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1242,(R u98 Z2160 98),(R Z3199 u61 61)⟩,⟨Z498,Z1413,Z2329,Z3579⟩,⟨(R Z667 u79 79),Z1540,(R Z2695 u114 114),Z3858⟩,⟨(R u82 Z1012 82),Z1886,(R Z2911 u128 128),(R (R Z4115 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1282 u81 81),Z2209,(R u63 Z3265 63)⟩,⟨Z547,Z1440,(R Z2378 u112 112),Z3635⟩,⟨Z722,(R Z1630 u31 31),(R Z2747 u125 125),Z3918⟩,⟨Z1076,(R u98 Z1942 98),(R (R Z2961 u123 123) u125 125),(R (R Z4139 u48 48) u112 112)⟩⟩,⟨⟨(R u72 Z391 72),(R u82 Z1329 82),Z2243,Z3339⟩,⟨Z594,Z1479,(R (R Z2619 u55 55) u59 59),Z3738⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1746,Z2782,Z3956⟩,⟨(R u87 Z1156 87),(R u72 Z2056 72),Z2994,(R u87 Z1156 87)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1390 u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3493⟩,⟨Z618,Z1512,Z2654,Z3809⟩,⟨Z963,Z1824,(R u127 (R u87 Z2841 87) 127),Z4055⟩,⟨(R u87 Z1213 87),Z2106,(R Z3092 u59 59),(R u87 Z1213 87)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1259 u17 17),Z2170,Z3221⟩,⟨Z512,Z1425,Z2348,Z3594⟩,⟨Z694,Z1546,Z2700,Z3868⟩,⟨(R (R (R Z1044 u5 5) u17 17) u23 23),(R (R Z1899 u97 97) u103 103),Z2922,Z4122⟩⟩,⟨⟨(R u65 Z238 65),Z1288,Z2218,(R u63 Z3271 63)⟩,⟨(R Z559 u79 79),Z1446,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3686⟩,⟨(R u15 (R u7 Z735 7) 15),Z1646,(R Z2752 u125 125),Z3929⟩,⟨(R u18 Z1087 18),(R u98 Z1949 98),Z2965,Z4155⟩⟩,⟨⟨(R u72 (R Z401 u71 71) 72),Z1341,Z2257,Z3424⟩,⟨Z599,(R (R Z1495 u95 95) u125 125),Z2624,Z3756⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1780,Z2789,Z3960⟩,⟨(R (R u87 (R Z1176 u71 71) 87) u95 95),Z2067,Z3003,(R (R u87 (R Z1176 u71 71) 87) u95 95)⟩⟩,⟨⟨(R u65 Z446 65),Z1395,Z2306,Z3517⟩,⟨(R u15 Z630 15),Z1520,Z2665,Z3826⟩,⟨(R u18 Z972 18),(R u98 Z1829 98),Z2859,Z4061⟩,⟨(R u87 Z1217 87),(R Z2115 u97 97),Z3111,(R u87 Z1217 87)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1265,(R (R Z2195 u47 47) u59 59),(R (R Z3225 u125 125) u128 128)⟩,⟨Z522,Z1429,Z2362,Z3614⟩,⟨Z707,Z1552,(R (R Z2724 u55 55) u61 61),Z3879⟩,⟨(R u87 Z1053 87),Z1905,(R (R Z2935 u59 59) u61 61),Z4128⟩⟩,⟨⟨(R u72 Z276 72),(R u18 Z1305 18),(R Z2222 u123 123),Z3319⟩,⟨(R Z564 u79 79),Z1455,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3706⟩,⟨(R u15 Z780 15),(R (R Z1655 u95 95) u128 128),Z2757,Z3938⟩,⟨(R u82 Z1108 82),(R u39 (R u7 Z1962 7) 39),Z2971,Z4160⟩⟩,⟨⟨(R u72 Z405 72),(R (R Z1364 u31 31) u59 59),Z2269,Z3460⟩,⟨Z610,Z1500,(R Z2641 u123 123),Z3773⟩,⟨(R u87 Z948 87),(R (R Z1794 u97 97) u103 103),Z2799,Z4040⟩,⟨(R (R u87 (R Z1181 u71 71) 87) u95 95),Z2080,(R Z3015 u114 114),(R (R u87 (R Z1181 u71 71) 87) u95 95)⟩⟩,⟨⟨(R u65 Z452 65),Z1401,Z2315,Z3553⟩,⟨Z651,Z1530,Z2680,Z3837⟩,⟨(R u82 Z998 82),(R u98 Z1839 98),(R Z2884 u55 55),Z4069⟩,⟨(R u72 Z1224 72),(R u34 Z2128 34),(R (R Z3119 u123 123) u128 128),(R u72 Z1224 72)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z1273,Z2201,(R Z3229 u128 128)⟩,⟨(R Z536 u3 3),Z1436,Z2374,Z3619⟩,⟨Z718,Z1623,Z2732,Z3883⟩,⟨(R u87 Z1064 87),(R u98 Z1932 98),Z2948,(R (R Z4135 u48 48) u112 112)⟩⟩,⟨⟨(R u72 Z287 72),(R u82 Z1322 82),Z2231,Z3328⟩,⟨Z587,(R (R Z1470 u31 31) u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3724⟩,⟨Z815,(R u98 Z1735 98),Z2768,Z3946⟩,⟨(R u82 Z1119 82),Z2011,(R Z2989 u50 50),Z4164⟩⟩,⟨⟨(R u1 Z421 1),Z1370,Z2281,Z3467⟩,⟨Z614,Z1504,(R Z2646 u123 123),Z3792⟩,⟨Z952,(R u34 Z1802 34),(R Z2804 u114 114),Z4048⟩,⟨(R (R Z1205 u8 8) u23 23),Z2094,Z3084,(R (R Z1205 u8 8) u23 23)⟩⟩,⟨⟨(R Z484 u2 2),Z1407,(R Z2325 u125 125),Z3574⟩,⟨Z663,Z1535,Z2690,Z3847⟩,⟨(R u82 Z1008 82),Z1852,(R Z2906 u128 128),Z4075⟩,⟨(R u72 Z1228 72),(R u98 Z2148 98),(R Z3123 u128 128),(R u72 Z1228 72)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
