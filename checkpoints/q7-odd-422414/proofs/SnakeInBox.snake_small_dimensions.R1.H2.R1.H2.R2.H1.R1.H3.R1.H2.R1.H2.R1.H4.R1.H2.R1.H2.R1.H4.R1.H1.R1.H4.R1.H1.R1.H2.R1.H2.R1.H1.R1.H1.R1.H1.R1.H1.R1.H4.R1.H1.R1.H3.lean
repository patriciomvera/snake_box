import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s1872409 : Store4 := (node (node (node (node (node (lf 548871) (lf 15906349229) (lf 47834326425623) (lf 3490127)) (node (lf 13892706439) (lf 3691307031) (lf 193520221224992) (lf 100065222246416)) (node (lf 10537361547) (lf 1876181) (lf 130307900137643) (lf 126455514972206)) (node (lf 1384611) (lf 1504246261309030414) (lf 16443662517) (lf 136353804124246))) (node (node (lf 13355786375) (lf 1071952929991475342) (lf 66526426882073) (lf 3375457)) (node (lf 7674638256168252850312) (lf 136901614280857) (lf 1908965) (lf 10201071640)) (node (lf 88521223397517) (lf 963883583378350214) (lf 130307900154029) (lf 133053121708086)) (node (lf 127005875314855) (lf 5436465169) (lf 136905573990584) (lf 133057014022256))) (node (node (lf 2885902347) (lf 1080961228892078224) (lf 1558296054712647706) (lf 3391851)) (node (lf 46731190542357) (lf 102816283967642) (lf 1071984270166999238) (lf 15369207836)) (node (lf 14966546575) (lf 1663051) (lf 8855513644349823500462) (lf 14362001472)) (node (lf 11879653513) (lf 63227757748243) (lf 3293443) (lf 11879653513))) (node (node (lf 1171471) (lf 3825639475) (lf 14832853205) (lf 3277173)) (node (lf 84628054252200188107210760) (lf 1432179869768663086) (lf 136905372803241) (lf 14630469667)) (node (lf 4362346513) (lf 6241755211) (lf 1666395090623021106) (lf 16241279043)) (node (lf 129204361715851) (lf 1089990970954113170) (lf 3162411) (lf 129204361715851)))) (node (node (node (lf 1204359) (lf 131403519221931) (lf 1540278906820018198) (lf 3408215)) (node (lf 1187857) (lf 12349530290) (lf 1859683) (lf 113259361976336)) (node (lf 102814874558603) (lf 56630151028807) (lf 8781713157805590528170) (lf 136351119769646)) (node (lf 1482921) (lf 122609573945543) (lf 16443416757) (lf 128657491050586))) (node (node (lf 891803995215036551) (lf 62125695688721) (lf 136903762043081) (lf 3490145)) (node (lf 3422740499) (lf 1116994424628740248) (lf 1612345848116297798) (lf 15369175064)) (node (lf 103914386186381) (lf 7047028745) (lf 15906480301) (lf 113262180548666)) (node (lf 127005338427527) (lf 7583965201) (lf 15906611389) (lf 127005338427527))) (node (node (lf 10403045515) (lf 100617462112403) (lf 122610379350219) (lf 3285391)) (node (lf 954862087250813074) (lf 103916399599773) (lf 1071984270166769830) (lf 11677319203)) (node (lf 122056529363086) (lf 58829174300683) (lf 1657386792527724592) (lf 15435874368)) (node (lf 15637749897) (lf 133605092925651) (lf 3211535) (lf 15637749897))) (node (node (lf 9961448974183116652550) (lf 12685058227) (lf 14832853149) (lf 3424633)) (node (lf 119309428007049) (lf 614467) (lf 8855486620552901755048) (lf 16107462768)) (node (lf 88521223381137) (lf 100344827939109294114947084) (lf 134156727894194) (lf 15369617486)) (node (lf 8633859947400709554314) (lf 14564368595) (lf 3350935) (lf 8633859947400709554314)))) (node (node (node (lf 1335443) (lf 96218744414351) (lf 122060287959238) (lf 3539287)) (node (lf 88520417992841) (lf 66524279136281) (lf 133606435250403) (lf 128652524994576)) (node (lf 14698111115) (lf 118211393167559) (lf 1941613) (lf 113261912113206)) (node (lf 1876149) (lf 8781650092566125265038) (lf 1693419988130267192) (lf 16108003440))) (node (node (lf 92919001391241) (lf 97318524493969) (lf 136903761928345) (lf 3309923)) (node (lf 12013707411) (lf 103916399648939) (lf 1612345298024710182) (lf 10940022812)) (node (lf 6936696433977169445004) (lf 13490512009) (lf 16175194319) (lf 15369453626)) (node (lf 8486322021408760414342) (lf 941365585509941392) (lf 15839494332) (lf 8486322021408760414342))) (node (node (lf 13624369291) (lf 102816619585683) (lf 999920078253867162) (lf 3482023)) (node (lf 47830433718279) (lf 12684992669) (lf 62129454243913) (lf 12482723875)) (node (lf 18143888220177) (lf 129206509461643) (lf 132506789224625) (lf 16643981376)) (node (lf 102816082665643) (lf 133605361377491) (lf 3244315) (lf 102816082665643))) (node (node (lf 96216999387271) (lf 12416622741) (lf 14967070935) (lf 3187075)) (node (lf 972878684850651272) (lf 630851) (lf 1630362445917470794) (lf 102266258800686)) (node (lf 352291) (lf 14832771277) (lf 2007157) (lf 133054732320846)) (node (lf 7315267629) (lf 14832836821) (lf 3195205) (lf 7315267629)))) (node (node (node (lf 4764852231) (lf 792729753094504590) (lf 5973401673) (lf 3473755)) (node (lf 6493974569610265067656) (lf 136901614297269) (lf 827491) (lf 10939990040)) (node (lf 8043618171440365453450) (lf 118211393151111) (lf 132507057873101) (lf 15369420854)) (node (lf 100617059377319) (lf 44535523155985) (lf 136905641238713) (lf 128658296356966))) (node (node (lf 900812294652559497) (lf 132503030800529) (lf 1117012018962432152) (lf 3424615)) (node (lf 14161436819) (lf 846779546229620890) (lf 128108608413863) (lf 10469507100)) (node (lf 8117414155484147122316) (lf 15638143177) (lf 16040943791) (lf 133053390143546)) (node (lf 12416524455) (lf 50033618231379) (lf 3162371) (lf 12416524455))) (node (node (lf 95118293082253) (lf 6863008549520194945170) (lf 6241869909) (lf 3424627)) (node (lf 1253401) (lf 532527) (lf 132506789404841) (lf 548899)) (node (lf 2214830097) (lf 1053962173263995018) (lf 1085498367650955440) (lf 827459)) (node (lf 129205167038635) (lf 1089990970954121427) (lf 3309861) (lf 129205167038635))) (node (node (lf 11745222795) (lf 16443154581) (lf 1827031) (lf 83572547584016)) (node (lf 50029725442059) (lf 1745097) (lf 131407546245347) (lf 117659421818926)) (node (lf 1400995) (lf 8707854109071898132620) (lf 16712114419) (lf 15369683030)) (node (lf 15906218155) (lf 14832803989) (lf 3359055) (lf 15906218155))))) (node (node (node (node (lf 548875) (lf 1433647) (lf 1540279456911474758) (lf 3342675)) (node (lf 113811198697607) (lf 101717107957927) (lf 193520221159456) (lf 102264245534736)) (node (lf 12550643867) (lf 125358554317000) (lf 129207851638955) (lf 128654538260526)) (node (lf 1417379) (lf 1504245711217672206) (lf 134706483601589) (lf 14630559834))) (node (node (lf 11208351879) (lf 1450033) (lf 8120901657) (lf 3408225)) (node (lf 7674638256168252833928) (lf 136901614182553) (lf 1941733) (lf 10201096216)) (node (lf 121506840682651) (lf 1035941177416278150) (lf 16175177933) (lf 136351656640566)) (node (lf 127004935774343) (lf 62127843434513) (lf 136904768684216) (lf 127004935774343))) (node (node (lf 9597722763) (lf 1466419) (lf 1558296054712582170) (lf 3457387)) (node (lf 86321931657363) (lf 1548349) (lf 1071984270166999206) (lf 126454307012636)) (node (lf 10738679950) (lf 50033081294923) (lf 1974385) (lf 14630469696)) (node (lf 15637815465) (lf 63228026183699) (lf 3326211) (lf 15637815465))) (node (node (lf 43431850270731) (lf 7852171315) (lf 121510733455517) (lf 3309941)) (node (lf 101715631349909) (lf 4362477601) (lf 136904835670185) (lf 14631067738)) (node (lf 10805813401) (lf 7315497035) (lf 134706483585203) (lf 16643981379)) (node (lf 129205167022219) (lf 1744981) (lf 3277107) (lf 129205167022219)))) (node (node (node (lf 1335431) (lf 97318524477583) (lf 122609976631495) (lf 3424599)) (node (lf 44531361898509) (lf 12349530278) (lf 63229100089443) (lf 117657408552976)) (node (lf 12550627475) (lf 56630687948871) (lf 1071986469458493610) (lf 102266795671606)) (node (lf 1876137) (lf 113813078204559) (lf 9150688575524852891828) (lf 131956025983066))) (node (node (lf 84122371432583) (lf 62126769446929) (lf 119311441666201) (lf 3514795)) (node (lf 5570224147) (lf 1116994424628641944) (lf 1612345848116297766) (lf 126454038577176)) (node (lf 121506572230797) (lf 14027399367) (lf 8855504637150434525356) (lf 117660227125306)) (node (lf 127005875298439) (lf 132505178595533) (lf 16376496348) (lf 127005875298439))) (node (node (lf 11476787339) (lf 133602945179827) (lf 121510733439131) (lf 3375473)) (node (lf 954862087519248530) (lf 12685107373) (lf 1071983720075411622) (lf 11678277678)) (node (lf 14899478670) (lf 129207314784459) (lf 1657386792259289136) (lf 15704342592)) (node (lf 8560118009301034123400) (lf 118211795902611) (lf 3244303) (lf 8560118009301034123400))) (node (node (lf 9731956875) (lf 12148170901) (lf 14832803997) (lf 3449251)) (node (lf 828750302635262088) (lf 680003) (lf 9150634525732254580904) (lf 16241680498)) (node (lf 88521156264080) (lf 14027432139) (lf 134156727763122) (lf 126457662455886)) (node (lf 8633913990596238000266) (lf 14832804051) (lf 3522881) (lf 8633913990596238000266)))) (node (node (node (lf 89070240874630) (lf 131403384971431) (lf 122060220809414) (lf 3359067)) (node (lf 97317584773257) (lf 66524816023593) (lf 1053968771944571042) (lf 131951059927056)) (node (lf 14698373275) (lf 127008023060679) (lf 59930564993069) (lf 117659958689846)) (node (lf 1026919682631073954) (lf 8781650092016033906830) (lf 1693419988130136120) (lf 16241279077))) (node (node (lf 110511187435657) (lf 132503030849705) (lf 1117012018962530504) (lf 3342691)) (node (lf 14161191059) (lf 103916399648923) (lf 128108608643239) (lf 95667980976156)) (node (lf 8117288054694580748428) (lf 14564335817) (lf 16175194287) (lf 126456320278586)) (node (lf 7046766631) (lf 1080978823360086160) (lf 134156258083004) (lf 7046766631))) (node (node (lf 13624500363) (lf 133603213631667) (lf 999920078253801626) (lf 3506545)) (node (lf 47832447000599) (lf 851282596235411612) (lf 66527500755017) (lf 12483584058)) (node (lf 35736342732825) (lf 129207314768011) (lf 1085498367919587536) (lf 13825065027)) (node (lf 96218878664843) (lf 120410953375891) (lf 3277083) (lf 96218878664843))) (node (node (lf 113809185431687) (lf 16443187381) (lf 14967070927) (lf 3219847)) (node (lf 972878685320454280) (lf 696387) (lf 1630362445917470762) (lf 11677466670)) (node (lf 417827) (lf 15906513101) (lf 66528306159701) (lf 136353267253326)) (node (lf 11879686315) (lf 16443449557) (lf 3260741) (lf 11879686315)))) (node (node (node (lf 2617434119) (lf 1071953480082866342) (lf 8120901719) (lf 3490139)) (node (lf 7674566190327676371080) (lf 101717107875993) (lf 860261) (lf 95667712540696)) (node (lf 1286173) (lf 127007486173319) (lf 132507057873069) (lf 126456051843126)) (node (lf 96218610196615) (lf 5436465225) (lf 136905641107641) (lf 131956831289446))) (node (node (lf 1812062219) (lf 797232803100295312) (lf 1117012018828214424) (lf 3457383)) (node (lf 945853788618653843) (lf 103366643826858) (lf 131407143526599) (lf 10469531676)) (node (lf 10805797007) (lf 14564270217) (lf 16040911055) (lf 136351925076026)) (node (lf 11342766217) (lf 63228026200147) (lf 3195139) (lf 11342766217))) (node (node (lf 112711552966797) (lf 8929043885775664726162) (lf 6241869901) (lf 3473779)) (node (lf 48929945346069) (lf 483383) (lf 136904835915977) (lf 1335363)) (node (lf 4362346525) (lf 1053962173398212746) (lf 1990771) (lf 15435874371)) (node (lf 129204227498123) (lf 981902380739747986) (lf 3162407) (lf 129204227498123))) (node (node (lf 13892706443) (lf 9002857885867424759956) (lf 1827023) (lf 85771570872336)) (node (lf 50031738724379) (lf 1876169) (lf 131407546245323) (lf 119858445107246)) (node (lf 1466531) (lf 1695823) (lf 136905641320661) (lf 126458199326806)) (node (lf 12685025453) (lf 16443416725) (lf 3408207) (lf 12685025453))))) (node (node (node (node (lf 9518817198302440800262) (lf 97318524510375) (lf 1540279456911474710) (lf 3424597)) (node (lf 13892968591) (lf 101167352135846) (lf 193519952724000) (lf 9664200720)) (node (lf 14698127515) (lf 1630279) (lf 1071986469458690250) (lf 131953073193006)) (node (lf 1482915) (lf 114912858300615) (lf 16712114389) (lf 15369715802))) (node (node (lf 13355835527) (lf 35737416622097) (lf 136903762043093) (lf 3440993)) (node (lf 1204243) (lf 833265998702641304) (lf 2007269) (lf 117657945423896)) (node (lf 86322065875085) (lf 1035945575462789254) (lf 16175177901) (lf 12482773050)) (node (lf 100617059360903) (lf 7583965261) (lf 16443613373) (lf 100617059360903))) (node (node (lf 10403029131) (lf 92484965266054652776169490) (lf 1558295504352788506) (lf 3506539)) (node (lf 99516339658901) (lf 103916399665309) (lf 8781695141208057757862) (lf 128653330300956)) (node (lf 122056529363086) (lf 58829979639883) (lf 62129722695761) (lf 827456)) (node (lf 12416524425) (lf 102158438020455122562727954) (lf 3482023) (lf 12416524425))) (node (node (lf 43431850270727) (lf 7852204085) (lf 14832853197) (lf 3252619)) (node (lf 101715631349897) (lf 11806208974138999439392) (lf 9150666052579048063176) (lf 15436374118)) (node (lf 10805813393) (lf 6241787981) (lf 133605898215603) (lf 117661569302606)) (node (lf 6862972516324592599178) (lf 7852433491) (lf 3309875) (lf 6862972516324592599178)))) (node (node (node (lf 1204363) (lf 131403519221927) (lf 122060287959250) (lf 3473751)) (node (lf 26940249612303) (lf 12282380454) (lf 106994141352965631956762658) (lf 119856431841296)) (node (lf 14698111123) (lf 47834057990151) (lf 1062978719843958954) (lf 12214337590)) (node (lf 1482925) (lf 8781650092566125297862) (lf 2039929) (lf 15436914790))) (node (node (lf 92918464454791) (lf 97318524526737) (lf 136903762043033) (lf 3539297)) (node (lf 5570256915) (lf 1116994424494424216) (lf 13208337187768711561254) (lf 128653061865496)) (node (lf 121508719763613) (lf 14564270279) (lf 16175194347) (lf 119859250413626)) (node (lf 6715398561535624495238) (lf 132505178595529) (lf 16376496316) (lf 6715398561535624495238))) (node (node (lf 13624270987) (lf 102816485367955) (lf 121510733373595) (lf 3441009)) (node (lf 954862087519273109) (lf 12685107357) (lf 1908841) (lf 12214255651)) (node (lf 14899429518) (lf 129207314800843) (lf 132507057856689) (lf 16107044928)) (node (lf 1400875) (lf 133605361361107) (lf 3277079) (lf 1400875))) (node (node (lf 96216999387275) (lf 16443154611) (lf 14832738461) (lf 3473785)) (node (lf 972865490711117960) (lf 811075) (lf 9150666052578913616040) (lf 16644333688)) (node (lf 1335331) (lf 14832738507) (lf 1099011914909499570) (lf 128656685744206)) (node (lf 8633913991695749628042) (lf 16443416787) (lf 3547567) (lf 8633913991695749628042)))) (node (node (node (lf 1105927) (lf 131403384971407) (lf 1777753) (lf 3391835)) (node (lf 114909770817673) (lf 66524816023577) (lf 1089997568963535010) (lf 136349106503696)) (node (lf 120409073868947) (lf 118210990497927) (lf 13429720636300764741676) (lf 119858981978166)) (node (lf 1368103) (lf 1712209) (lf 1693419987324829752) (lf 16242221170))) (node (node (lf 900812294115631238) (lf 132503030849681) (lf 977398781112287384) (lf 3359079)) (node (lf 12013756563) (lf 103916399583387) (lf 131407277777095) (lf 100066027552796)) (node (lf 8117414157133615939732) (lf 15638077641) (lf 16040943847) (lf 128655343566906)) (node (lf 7046766601) (lf 1080978823225868432) (lf 1958111) (lf 7046766601))) (node (node (lf 7453250302387237781643) (lf 133602945163411) (lf 999919527894007962) (lf 3359091)) (node (lf 47832446984211) (lf 532539) (lf 66527500754985) (lf 524323)) (node (lf 2214830105) (lf 981897982156300426) (lf 1085498367919587504) (lf 14362001475)) (node (lf 129204361732267) (lf 133605092909203) (lf 3522845) (lf 129204361732267))) (node (node (lf 11745239183) (lf 12685058197) (lf 1827035) (lf 3416479)) (node (lf 1269787) (lf 11953940565911115726914) (lf 1630362445917274154) (lf 11677491246)) (node (lf 811043) (lf 15906611405) (lf 13724904574675183108148) (lf 119861129461846)) (node (lf 12684992683) (lf 14564368533) (lf 3293509) (lf 12684992683)))) (node (node (node (lf 9597689991) (lf 1071953480082866318) (lf 5973401625) (lf 3539291)) (node (lf 7674638247921714299016) (lf 136901614297257) (lf 958565) (lf 100065759117336)) (node (lf 85837127537679366701088780) (lf 127008023044231) (lf 15906726093) (lf 128655075131446)) (node (lf 127005338443943) (lf 44535523123217) (lf 136905574121688) (lf 136354877866086))) (node (node (lf 2885804043) (lf 1080961229026328720) (lf 1794139) (lf 3506535)) (node (lf 15944596496403) (lf 103366643826842) (lf 131407143526567) (lf 117658213859356)) (node (lf 14966595739) (lf 15638012041) (lf 16040911023) (lf 548928)) (node (lf 15637749927) (lf 63228026216531) (lf 3227907) (lf 15637749927))) (node (node (lf 918828891648401546) (lf 8929061900174174208146) (lf 6241869853) (lf 3506547)) (node (lf 31338296188951) (lf 483375) (lf 136904835915945) (lf 13825761358)) (node (lf 2214797329) (lf 1679437) (lf 1666395641519816786) (lf 15704342595)) (node (lf 102816082649227) (lf 1089988771796639890) (lf 3211559) (lf 102816082649227))) (node (node (lf 113811198697611) (lf 1499191) (lf 6241853521) (lf 10939924496)) (node (lf 10404224881745549475850) (lf 1745101) (lf 130307900334283) (lf 11677769774)) (node (lf 1859747) (lf 1504246261309063238) (lf 136905641320629) (lf 128657222615126)) (node (lf 11879686285) (lf 1761367) (lf 3440975) (lf 11879686285))))) (node (node (node (node (lf 1138823) (lf 97318524510351) (lf 1540279456911376406) (lf 3359063)) (node (lf 7600842263877932630150) (lf 101167352135846) (lf 1585317652275527712) (lf 9664225296)) (node (lf 102814874558611) (lf 47834058006599) (lf 1071986469458690218) (lf 133052584837166)) (node (lf 1417385) (lf 114912858300559) (lf 16712114357) (lf 126458467762266))) (node (node (lf 13356032135) (lf 62126769446959) (lf 119311441764505) (lf 3473761)) (node (lf 1812127763) (lf 1116994424628740264) (lf 1892455) (lf 119856968712216)) (node (lf 121506572230805) (lf 1646665) (lf 132507057627309) (lf 12482797626)) (node (lf 127005875364007) (lf 7583965257) (lf 16443482301) (lf 127005875364007))) (node (node (lf 11476770955) (lf 102816619602099) (lf 122610379350227) (lf 3178861)) (node (lf 117110136316053) (lf 12685107381) (lf 1044962122311188646) (lf 136349911810076)) (node (lf 14899478682) (lf 50033081278475) (lf 1657386792527921232) (lf 1876032)) (node (lf 15637881001) (lf 120410953392339) (lf 3547567) (lf 15637881001))) (node (node (lf 43433863553039) (lf 12416622771) (lf 121510733389981) (lf 3375481)) (node (lf 119309428072601) (lf 581699) (lf 9150666052579048063144) (lf 15704809578)) (node (lf 10805780625) (lf 7315529805) (lf 134156727894226) (lf 119860592590926)) (node (lf 8633913991695816810658) (lf 102762974726248130400632852) (lf 3309887) (lf 8633913991695816810658)))) (node (node (node (lf 1335435) (lf 131403519221903) (lf 118761685926086) (lf 3490135)) (node (lf 114908697059469) (lf 1515577) (lf 106994141370980030466244642) (lf 15369109520)) (node (lf 12550627467) (lf 56630151012359) (lf 1071985919098699946) (lf 12214362166)) (node (lf 1876141) (lf 8781650092566125297806) (lf 1693419988130267224) (lf 15705350250))) (node (node (lf 92919001325703) (lf 132503030849709) (lf 136903762026649) (lf 3162467)) (node (lf 10403094675) (lf 1531963) (lf 1612345848116068390) (lf 136349643374616)) (node (lf 121508719730837) (lf 15638012103) (lf 16175194343) (lf 12483076154)) (node (lf 8486285992611741450374) (lf 1080978823360118984) (lf 16376365244) (lf 8486285992611741450374))) (node (node (lf 11476885643) (lf 133603213615283) (lf 999920078253867210) (lf 3457393)) (node (lf 47830433718291) (lf 12685058205) (lf 66528037642343) (lf 12215148598)) (node (lf 1318945) (lf 120410416439435) (lf 132507057660081) (lf 16241279040)) (node (lf 90067113590792198824411146) (lf 133604958691475) (lf 3522841) (lf 90067113590792198824411146))) (node (node (lf 9731956871) (lf 12685090997) (lf 995415378645057692) (lf 3506553)) (node (lf 972878685320454292) (lf 598083) (lf 1925227) (lf 100067235512366)) (node (lf 319523) (lf 15906480331) (lf 133605831098546) (lf 131955220676686)) (node (lf 7315234859) (lf 14295916693) (lf 3178821) (lf 7315234859)))) (node (node (node (lf 1543626759) (lf 131403384938639) (lf 48934106603545) (lf 3440987)) (node (lf 114910844690577) (lf 101717107974297) (lf 1089999767986790562) (lf 85772107743256)) (node (lf 120409073868939) (lf 127008023109831) (lf 16175177963) (lf 12214640694)) (node (lf 88858040197222780681601030) (lf 5436465229) (lf 136905641238745) (lf 16644874360))) (node (node (lf 900812294652502150) (lf 132503030833297) (lf 1117012018962530456) (lf 3408231)) (node (lf 14161240211) (lf 102816351084699) (lf 131407277777063) (lf 102265050841116)) (node (lf 8117414157133615939724) (lf 14027399305) (lf 16040943823) (lf 131953878499386)) (node (lf 11879653543) (lf 1728595) (lf 1949918) (lf 11879653543))) (node (node (lf 24740957888523) (lf 133603213598867) (lf 1810525) (lf 3391859)) (node (lf 10256632912558071889926) (lf 532535) (lf 136905372803303) (lf 1335360)) (node (lf 35736342732817) (lf 1053955576194228362) (lf 1085498367919390896) (lf 14630469699)) (node (lf 102815948431499) (lf 133605361344659) (lf 3195173) (lf 102815948431499))) (node (node (lf 13892722831) (lf 16443220149) (lf 14967038159) (lf 3383707)) (node (lf 50029725442067) (lf 1679561) (lf 1630361895557480490) (lf 113261375242286)) (node (lf 1368227) (lf 15906480269) (lf 13724918087123332661300) (lf 14362124374)) (node (lf 11611234445) (lf 16443482325) (lf 3440973) (lf 11611234445)))) (node (node (node (lf 11208302727) (lf 1071953480082833550) (lf 48934106505241) (lf 3318163)) (node (lf 7674638256168252850316) (lf 136901614297241) (lf 1876195) (lf 102264782405656)) (node (lf 85837127663781805736280084) (lf 1035945575865450695) (lf 15906726061) (lf 131953610063926)) (node (lf 100616656707719) (lf 7583965263) (lf 136905574121656) (lf 131957099724906))) (node (node (lf 5033287691) (lf 1080961229026295952) (lf 1558296054712647754) (lf 3359083)) (node (lf 29139004497941) (lf 103366643761306) (lf 131407143297191) (lf 119857237147676)) (node (lf 14966595727) (lf 8560262142083443769480) (lf 16040714415) (lf 13825065024)) (node (lf 12416589993) (lf 50033618214931) (lf 3260675) (lf 12416589993))) (node (node (lf 918828892453707914) (lf 1482805) (lf 6241820701) (lf 3178869)) (node (lf 84628054252200188107210772) (lf 450607) (lf 136905372803273) (lf 14362632278)) (node (lf 4362346521) (lf 5436448843) (lf 1666395641519685682) (lf 16107044931)) (node (lf 129205167055019) (lf 1089990970819895442) (lf 3309863) (lf 129205167055019))) (node (node (lf 11745222791) (lf 31339772796951) (lf 193520221225040) (lf 95667175669776)) (node (lf 10537361555) (lf 1876173) (lf 130307900334251) (lf 15369355310)) (node (lf 10773348927599370633250) (lf 1504246261309063182) (lf 16443662549) (lf 131955757547606)) (node (lf 15906250925) (lf 48934106587159) (lf 3457359) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8e114822b0de5 0x1e8c33f82270d09 0x1e961cf837c8f47 0xe3a3d3c3330605) (w 0x12a23d4c3930656 0x19dc31a47ab860a 0x171e2e385ea8f5b 0x19322f5c66b0cd1)) (q (w 0x13023d7c6690cd6 0x10ac18147b18922 0xb6416b86ee8f67 0x1ede33586248f6b) (w 0x1eee24287b98cd2 0x133c2c747bd8b26 0x1f0633b86208f7f 0x12a43e1c7ad0ccd))) (q (q (w 0x17623e2c4cf0f7e 0xbd40bf85f50c3e 0x18ee2e2863a8bb3 0x6e414447c78962) (w 0x6f427647c9851a 0x1f361b587a68f97 0x19dc32547cf8722 0xde61bc83028fa3)) (q (w 0xaea3e9c1df0441 0x57424247d584a6 0xb7437947d78752 0xb5416b870a8fb3) (w 0xb5404286f08fb7 0x1f3c1c947dd85b2 0xb6416a86f08f9f 0x11740b186bc8fbf)))) (q (q (q (w 0x106c21187750d4a 0x1f860a784850906 0x1f8e0bd82570025 0x1f9619784b909d5) (w 0x10423f3c01f006d 0x142a3f4c32b0666 0x8bc28d821d009a 0x7e42d647eb83aa)) (q (w 0x145c2a947ed83ea 0x1f361f487cc8fdf 0x168a3f8c1a70985 0x15e42b547f3885a) (w 0x1fde16687248feb 0x4a3fcc2cd0579 0x21438847fb8dbe 0x1e400947fd8dde))) (q (q (w 0x18a23ffc6ef0d9e 0x19442ff48018c56 0x180631586008bff 0x1884401c6770c25) (w 0x1b8e3718012900b 0x4a36bc6d70025 0x3fc08086d38da6 0x109e21387b2900f)) (q (w 0x4a3d9c1a70435 0x14fc379480980f6 0x19ac305480b8e7e 0x203e33b8606901b) (w 0x17f2408c6cf0025 0x69c1464813901a 0x205e2328302902b 0x2066389841b0e45))))) (q (q (q (q (w 0x64a40dc80f0c41 0x70c2cf481d837a 0x208614f8288903f 0x1b7e3bc86df0325) (w 0x16b23bcc5ef05e9 0x882411c4a3094a 0x1e40a448258092 0x1b5c16f810f0de6)) (q (w 0x51a413c7250e1a 0x1c9441388298216 0x20ae2bc85a0904f 0x168c252857d1039) (w 0x15a240ec1770b42 0x12c160482d894a 0x1b3c4148012905f 0x44c0a646cf8e16))) (q (q (w 0x20ce03d86d69063 0x20d603d80790ded 0x20de0bb817b0519 0x44c087810b0dc5) (w 0x20ee0ef821a9073 0x43c41ec0790299 0x20ce419873e907f 0x21416fc2df0de5)) (q (w 0x1ff2420c73f0e1a 0x210642082d905ae 0x210e36b82d71021 0x532422c1df0a15) (w 0x2126042884788f6 0x15a2425c53f0b6d 0x1244283484d8af2 0x214633b85f8909f)))) (q (q (q (w 0x21561c088538c42 0x182430ac6750c29 0x167242cc44110af 0x18ec306485b8af2) (w 0xfe409780ca90bb 0x19ac2fe412f84ea 0x69c29e84c890bf 0x218e0d3822090c3)) (q (w 0xafa432c4cf095d 0x20962da81dd104a 0x4a433c6cb0025 0x1b740094837906e) (w 0x21a613580ca8dbb 0x4e2435c1dd0439 0x6ba436c46d05a2 0xcd427541af82ee))) (q (q (w 0x167a437c5570aaa 0xa22438c4a1094a 0xce42ac487384a2 0x171432748758666) (w 0x1be420d87088b8b 0x7d4100850a90ef 0xbe417e83b490f3 0x18fe33b863e90f7)) (q (w 0xe4243ec7af0b29 0x624154487f8636 0x19ac32c42a98556 0x11c02580988557) (w 0x195633b86548cb3 0x51a440c5110aa9 0xdb41ab488382c6 0x214442c45108aa)))))) (q (q (q (q (q (w 0x222612882bc910f 0x222e133826f0579 0x164a2dcc6710b71 0x19d432b488d8ae6) (w 0x195c33a8636911f 0x22462b084b10caf 0xd2449c3f50195 0x3bc0e088958676)) (q (w 0xcac192489781d6 0x7aa44cc393071e 0x44c228489b83e6 0x5f424f8494913b) (w 0x227e040814a892b 0x2286025804d0a1d 0x121e24387b90b29 0x17e2451c5170a0d))) (q (q (w 0x15c42d547d18fa2 0x21f643e854a914b 0x205a453c5170b55 0xfcc2c5446188c2) (w 0x22a613685ae902f 0x22ae22b85710b5d 0x190a456c11508a1 0x7ec10e48af8ca2)) (q (w 0x6dc10e48b183ea 0x190633a86409167 0x5aa2a7c54f0a55 0x44c160467580ee) (w 0x22de1fb85b0916b 0x121e1d484cf090d 0x219a45cc5710b25 0x1b4a45dc081010a)))) (q (q (q (w 0x15643a648bd821a 0x1c141128692917f 0x23061018227044b 0x192a112c7a30449) (w 0x2040a648c3901e 0x9c41fa80cc918b 0xf4422a40cd8176 0x231e335863884e3)) (q (w 0xc0a464c0270825 0x122c25848cb87e2 0x21429f838e919b 0x1cfc0408832919f) (w 0x2346086814c9067 0x1042469c18d0481 0x70c27547cd8f9a 0x1c3246ac5530aae))) (q (q (w 0xa4614782910516 0xab246bc3190825 0x142c3a548d9830e 0x23761f5830291b7) (w 0x8f246fc2bd0e49 0x13a211ec23f030e 0x8fe2ce85a1038e 0xe4a470c1e10441)) (q (w 0x6ba471c53f010a 0xa34472c2890372 0x23a60a380b511cf 0x152a34cc6990025) (w 0x16e42f748eb8c9a 0x124a2dcc2f5000a 0x4a2f7c53d0a72 0x1ac0a441818302))))) (q (q (q (q (w 0x23be129828c91db 0x16aa478c2530581 0x127c24948f387e6 0x23d619683208927) (w 0x194a47bc3a90909 0x109c20848f98c56 0x23f61fb856691f7 0x23fe2ce81c70b41)) (q (w 0x15ba427c535109d 0x924144490184a6 0xd0c1a385b89207 0x9bc1008192920b) (w 0x241e2d088ff0b56 0x242613685630b15 0x11e438a83bd0e25 0xcc401b490b88ea))) (q (q (w 0x1562486c1c50042 0x206c242490f89ae 0xee42dc4911880e 0x194430c45b9877e) (w 0x13dc21f86438c86 0x9b413b82ba9227 0x108c3dd8594922b 0xf1c1aa4917899e)) (q (w 0x7401b49198606 0x104a00ec0a3013e 0x88201bc477062e 0x246e29f88b39166) (w 0x24760288049071d 0x110448fc8050901 0x248e28e85049243 0x18a2492c1670295)))) (q (q (q (w 0x94c2b448f991f2 0x13441d38546924f 0x1ac0b381429253 0x1214429837c9257) (w 0x24be0ad86f2925b 0x1bbc498c2d70de5 0x182c3db84809267 0x24d616d86f08f6f)) (q (w 0x24be080892f0d65 0x159a49bc1e311e1 0x24ee24889398afe 0x15aa49ec4230901) (w 0x1f7c379493f8afe 0x250e49989371283 0x1bea4a2c3a10cfd 0x123c254494788ea))) (q (q (w 0x94c4a049498c62 0x25362bd894b8ad6 0x110c00d84d31209 0x184c25884a9080e) (w 0x18ac33b863d0c0e 0x24843148621077e 0x1bec359845d0902 0x1bd443b84750202)) (q (w 0xc2c07a86fd0d92 0x184e38486f90dee 0x65c2e0861f0bbd 0x12c425480050366) (w 0x12241f186128367 0x1c042da804f0a1e 0x11ec4a6892f1276 0x177e49984791286))))))) (q (q (q (q (q (q (w 0x177c27ec4fd1271 0x15bc27f82c08bbf 0x24fa309c9350fc6 0x177c0098613016a) (w 0x95449f46138d96 0x177c00986130dde 0xb3435945df8d96 0x252c499461388ba)) (q (w 0x24ce077869a925f 0xaec2c188790325 0x23bc27f856b033e 0x24ca2c1c90104a6) (w 0x250206ec0dd029e 0x16d437f86cb0b06 0xa0420345838dde 0x19dc31e86070962))) (q (q (w 0x24ce31486210c56 0x13f42ef89310b05 0x160e29b85b689fb 0x133c25487c30b29) (w 0x8fa2efc7010e0a 0x53c0a349318dfe 0x183e315860e926b 0x151a49cc1e30fc5)) (q (w 0x1c1426787bf0f5e 0x941c6493f8e02 0x13e42db4943871e 0x13e627e857f0ace) (w 0x13f6382839f127d 0x24fe2a388f908fd 0x19fa4a5c2b703c9 0x2340a78223013e)))) (q (q (q (w 0x250c192408d80c2 0x250c404494d871a 0x792404c6cb071e 0x252a4a7c04b1272) (w 0x1474181494b809e 0x13e637f84f912a3 0x8fa4a9c8050905 0x147418183e907da)) (q (w 0x100a4aac4f90dfe 0xe7c18585471186 0x121414780dc9187 0x18343138595080a) (w 0x151c32786510cda 0x14dc4a6839501bb 0x1be443b88c30dee 0xc0c1e483ef07d2))) (q (q (w 0x255438484cf0a3a 0xedc28886ff0e0a 0x19b628b870109f2 0x13e41f683e91261) (w 0x177c13285749263 0x198c182848f0f8a 0x1cc30f83910c62 0xe9417a867f0bea)) (q (w 0x1bd41ca83a70752 0x1c1438086fd0d92 0x1bdc1a8801301ba 0x1c2443b84cf1186) (w 0x156c36587051262 0x13ec1db851109de 0xfa41f783cf07c6 0xdbc18183c90df2))))) (q (q (q (q (w 0x145c38084f90dfe 0x2341c040738cda 0x192c2fe84850a92 0x182c33b866b0c42) (w 0x2361cf84030c0e 0x13e437f83c912a1 0x230c23d86f681bb 0x8fc3848877099e)) (q (w 0x147418183e907da 0x144437f80dd0df2 0x1cc38084f9076e 0x133c25440738e0a) (w 0xe960df828a81bb 0x130a039c51700e5 0x92c2b443a78342 0x241c2d744fb8afa))) (q (q (w 0x15e418183e907d6 0x252c22945df8a3a 0xdbc1ba85210a1e 0x14d424883cd0606) (w 0x1bfc2ef84f88c17 0x24e412c45df8d96 0x1bfc4a842598342 0x4c1a883208cc7)) (q (w 0x143c26084c3004e 0x14d40c381f909da 0x92c18d81ac8cdb 0x13b40c984c10986) (w 0x130c18d82589187 0x62429a84910982 0xe54310847e84b3 0x100c30388090cee)))) (q (q (q (w 0x9640de84cb060a 0x143c37f86cb1186 0xc82404c4910a6a 0x241e26084c3004e) (w 0xe7c49f8931899a 0xc6c26549398dee 0x68e1a880130346 0x144449c88c31012)) (q (w 0x1be43828535076e 0x19b41f6856910ee 0x13e433183cf0792 0x1bfc03984910bbe) (w 0x53c24248098d96 0xe5409986211273 0xe3c02780470cee 0x100c4a780130c0e))) (q (q (w 0x6f426583050636 0x14d4248850f04b2 0x14d424888c30346 0x194430684028347) (w 0x151c265864f060a 0x241c26684ed037a 0x1acc0d186f7073e 0x15a4336880908ba)) (q (w 0xfb41f586f910ee 0x198c1e783c907de 0xedc28886ff0d96 0x1cc29a849109f2) (w 0x132a0d1c5df0e0a 0x151a12cc4c10f96 0x1bdc483839f099a 0x181c33b864b08f6)))))) (q (q (q (q (q (w 0x102c37c88770806 0x13e41db85110346 0x177c12c83050e0a 0x1bfc03984910a6a) (w 0x163c4a189308347 0x15a402785710026 0xf5c1e8860b08a6 0xdbc287837306ea)) (q (w 0x124429a83cd0606 0x11cc04686f6879f 0x181c33b8667079e 0xc0c201837306ee) (w 0xf441e686f910ee 0x144436581a30df6 0x1c2438284f9076e 0x14d42ef8259060a))) (q (q (w 0x145c37f80730922 0x2362bc856680e7 0x16aa0d1c579125d 0xd0428542598af2) (w 0xf3e2cd8288879b 0x1704268861f1291 0xefc00b80050b72 0xe042018407068e)) (q (w 0x18f42fc86070f4a 0x18a4310862b0cee 0x102e1cf830b08fe 0x15aa268c1bd09d1) (w 0x11fa27cc57d0496 0xbd22a3c4071036 0x7c447545df8bea 0x191c33485150cd6)))) (q (q (q (w 0x15c4338858f09fa 0x122424785670c5e 0x156c37e86c90dea 0xe7c38084cf09de) (w 0x115c2d541f18e0a 0x19dc310847f09fb 0x12a43e286350ae2 0x1c141cf8701099e)) (q (w 0x145418284128a2b 0x1bdc206841503e2 0xc0c1ae80730b06 0x17d60d187090dfe) (w 0x1bdc18581f10a29 0x1cc43b858303e3 0x1be4384835d0e02 0x182e06c80d68b07))) (q (q (w 0x1bfc18185f50b05 0x11ec0f845838346 0x1c241ae870110ee 0x68c2c184790df2) (w 0x68e03986ff0606 0x21e42a984e10325 0x16b41b6837104d2 0x14b42bc82590ad6)) (q (w 0xd7629685b683e3 0x214c24145838346 0x7c2317c37f0beb 0x1bfc18180730d96) (w 0xee448241f18346 0x100c269801b077e 0x181c25484b106fa 0x18ac33b863d0bf2))))) (q (q (q (q (w 0x11fc2a386290c42 0xb344a0401b8616 0x6c22e86b30b62 0x122423c86f910ee) (w 0xdac1b886f70a0a 0x1c2446a83950756 0x1b2437a858303e2 0xc0c38080730dfa)) (q (w 0x68e0d1852d0dfe 0x160a0f8c8550909 0x68e0d186fb08ea 0x11522c1c62b0c35) (w 0xb2c4a045f9822e 0xfc413488ff0326 0x1bfc36582590b5a 0x68c2bd856b00e6))) (q (q (w 0x186e29688d48c0f 0x16aa314c57f0345 0x18a40d1807307e2 0x1c2443b85148c57) (w 0xc2c29685670912 0x1c0429b86f70df2 0x18a43038073081a 0xd52314c5b70c56)) (q (w 0x18ae283850500a6 0x18e2323c1130fbd 0x122428a463990be 0x1456380830b0ace) (w 0x1b2437a84fd0035 0x1f0431a401b8dfa 0xe5400d894689fb 0x1bdc43b851511aa)))) (q (q (q (w 0x16d438487010dfe 0x11ec2b384890df2 0x15fc03986070c52 0x6e31484790346) (w 0xdf20d1c5030725 0xc2c3d245158616 0xac40fa81e48c0f 0x18d649d801a8c53)) (q (w 0x15bc02986290b61 0xc0c1b686cb109e 0x124428286ff0c6a 0x6e00d853500e6) (w 0x154a039c36d0b61 0x1240a5462989ae 0x10fa31ac5b5028e 0xc141c0464f8c2a))) (q (q (w 0x198e0dd87e68ca3 0x124a334c0b110d1 0x5ec12e449382fa 0x6b60bb81ac84bb) (w 0x125a2c5c4a50b15 0x5ec12d449782fa 0x7960bc81e484b7 0x7aa0f3c17903cd)) (q (w 0x5e40f441eb82f2 0x6c60bb81b083d3 0x7b2336c4a10fc9 0x128c29541ed82f2) (w 0x139e25084e68a57 0x13a2272c4a109c9 0x128427644e98942 0x13ae25084ea89db)))))))) (q (q (q (q (q (q (q (w 0x233a138c47104e1 0x1ec45d467788f6 0x1f0625288168d97 0x238a3e2c1791135) (w 0x5f42f747cb88f6 0x1f9625289088bdf 0x15da2bac49d0ae9 0x5cc1224577893a)) (q (w 0x65e0b7819682e7 0x73a122c2eb0789 0x5d4246417182e2 0x5d60ba848e839f) (w 0x235a02dc05b10d9 0x11ec46243c588ee 0x123e251854e891b 0x1faa2a7c07911c1))) (q (q (w 0xa5414847e78a66 0x1fae17489048523 0x122dcc2eb0b71 0x170c00245c18b82) (w 0x16ee2dd80048b87 0x122dec5bd0009 0x175c0bf40058b7e 0xb862f382e082ff)) (q (w 0xbd22dfc5f105e9 0x17dc1b442f58be6 0x19ac30283e686d3 0x173e2f685ce87cf) (w 0x176a2eac5ed0ba9 0x19c42f045d78ce2 0x16ee33985ba8bb7 0x16fa0bfc67302fd)))) (q (q (q (w 0x19942de45bf8ce6 0x1632480048b7b 0x170217ac64905e9 0x187c2ef45c18c3e) (w 0x170e2f485c28bbf 0x4a0bbc1770025 0x5f40094185830a 0x5b60b6801282fb)) (q (w 0x4a0bcc1790025 0x60c009417b82f6 0x178636d80128307 0x4a2f3c6e50025) (w 0x1ba400945e98dd6 0x17c635880128bdb 0x4a2f9c6ed0025 0x19f400945f78dce))) (q (q (w 0x2e00581928027 0x64a007c00f0325 0xbb40e740118022 0x5d617681748327) (w 0x5d20c9c4990325 0x127c24b41758932 0x125e0de866c839f 0x1f922f7c49f0bdd)) (q (w 0xdcc247460587da 0x153e29c854e891f 0x145230fc85d0951 0x18542fd4515868a) (w 0x199600f81ae8c93 0x5ea335c0230519 0x1762336c00f0016 0x7a2269c4d309aa))))) (q (q (q (q (w 0x7d40f444d5809e 0x19c616085d9857a 0xe0a339c00d016e 0x148c46a467d9026) (w 0x1b6e1f588fc8d63 0x1b962b483ed0add 0x16da373c8570889 0x1341ac46e98a5e)) (q (w 0x14aa1c6c391071a 0xaf2375c5af0402 0x2e41ed46ed8206 0x4400588668fcb) (w 0x3d42224809801e 0x213e12a8288902f 0x176612985d911e1 0x104a42ac3d50825))) (q (q (w 0xaac2fe485f863a 0xf0c3f548698aba 0x1926324843e90db 0x1faa44dc02302ed) (w 0x230e18688bb860e 0x1832462c5170c55 0x122c20184f1115e 0x233e1de83450616)) (q (w 0x1faa46bc06f0295 0x1bac2d548e1819e 0x16c2471c5850dd7 0xaac30b48eb84ee) (w 0x2416012841291fb 0x2022484c36d0a09 0x184c2d848098dfe 0x11e42db492f88ae)))) (q (q (q (w 0x24ee23c840c9263 0x11ae235846d0605 0x23ca49fc3451259 0x9b415e48f387e2) (w 0x251e1a287029287 0x25262ab83350aa9 0x14123d8c5350f61 0x9942ba494b8922)) (q (w 0xf242b342658b2a 0x9942c745758afe 0x92c2c0856884cb 0xd941b0837c8b1f) (w 0xfc00b85c286c3 0x180c1b2c38106fa 0x100c20380ab048a 0x91613f81728157))) (q (q (w 0x104213fc52d0fdd 0x14d42db43138626 0x180e33480f08b87 0x130a3f7c34106fd) (w 0x1efa4a6c4cb065e 0x17ac055840307ca 0x18843128851101e 0xf96185839f08fe)) (q (w 0x12444a5836d0c55 0x175e2eb81969297 0x96a18ec31d0821 0x253e16082bf04d2) (w 0x9fe199833904fd 0x25462c0824f0ad1 0x78c4aac109057d 0x256605a828892af)))))) (q (q (q (q (q (w 0x19ca4adc30b0805 0x1bc43346738172 0x257e0ec82be92bb 0xa1a4b0c35708a5) (w 0xb2c404496384a6 0x119c231830292cb 0x119e18a841088c7 0x51a3e8c7d10a91)) (q (w 0x148c2d5496782ca 0x25ae030814c92d3 0xa34145826704b9 0x19424b7c1ab12db) (w 0x25c60a6841100c2 0xc0a26fc4df0605 0x241a4b9c429084a 0xc0a4bac4c1065a))) (q (q (w 0x1e9a4bbc431085e 0x16c23d3c3f106e2 0x167a4bcc51f10f2 0x248a4bdc5870532) (w 0xb2c2d849238696 0xb1c2d7497d8a3e 0x11c42db497f8b0e 0xafc05a825a9303)) (q (w 0x14d424a49838576 0x261e128828c930b 0xa2c1f684b9081d 0x262614f85a30b42) (w 0xb144c5c2470579 0x147c16885b0931b 0x264614e85a2931f 0x14a42d8499389ba)))) (q (q (q (w 0xeee1dd886c932b 0x110a436c1a10515 0x50a4cbc481100a 0xef44ad499981ea) (w 0xf3e1e785689337 0x120a4cec2010b5d 0xdbc227499f91f2 0x119412c444f86ea)) (q (w 0xf442388973089e 0x26861b88302889f 0xaf24d1c29f0b41 0x93c2b549a584a6) (w 0x18ec25449a78afa 0x26ae08982be9353 0x2624d6c879057d 0x14942d6409980b2))) (q (q (w 0x25961378964935f 0x1f962b387e50ad1 0x10424d8c1c309d1 0x161411f49b38632) (w 0x98c2bb423f85f2 0xc0a2bbc55d0ac2 0x56424148e391c6 0x23e42a449b58752)) (q (w 0x26e64078402936f 0x104a3dcc7b90901 0x14c42db49bb876e 0x26fe17c846e937b) (w 0x232a4e0c6cb0299 0x53c0a548cb86da 0x27161ea840c9387 0x271e1e4857b0acd))))) (q (q (q (q (w 0x4561eb811508a9 0x145c13f88f30605 0xbdc17e843284ff 0xc46188838c9393) (w 0x23721c6c2570581 0x178c0b948dd86da 0x178e1f483de82e7 0x168a4e5c4770b6d)) (q (w 0x6b24e6c4dd0546 0x11ec2db41ad836e 0x274617e852a939f 0x23dc47cc8f90a95) (w 0xef420249d38752 0x27561de8402880b 0x10224ebc7e30579 0x16824ecc43f10ae))) (q (q (w 0x192428a49db8b0e 0x180432249dd868a 0x27860ff85ac93bf 0x26de1d489b711ed) (w 0x124a4f1c41d0df1 0x27960ef821f0352 0x1ad24f3c09702d5 0xafa4f4c45d059a)) (q (w 0x3fc40849eb83ba 0x27be2b5872093db 0x1f3a4f8c1df0581 0xf1418c841107d2) (w 0x27b608089ec8f9f 0xe7c34082350e3d 0xafc13482c093e7 0x44007881093eb)))) (q (q (q (w 0xe8434049f78e32 0x8c10581ac93f3 0x27ee22e8920835b 0x159a4fec00b13ed) (w 0xafa1f9c3f307d2 0x1c410f49ff859a 0x280e0ef82be9403 0x872502c49107e5)) (q (w 0x1f41c94a07845e 0x282e1f483da9413 0x283622b85710b65 0x21664ea83bd10b1) (w 0x1f1610f87c50441 0xe42507c235043d 0xdac1ac4a11810a 0x28561d0892c9427))) (q (q (w 0x20162408805087d 0x19f6185867d1335 0x1b9e1de86e71335 0x215e22288570805) (w 0x285e087810b1021 0x143c283836f06a9 0x10dc17c84389433 0x214428a80aa886f)) (q (w 0x1c644fe40ab901e 0x27f612b82bc8873 0x286e16681070269 0x1f0e2ca87c3095d) (w 0x287e14a8a1d899e 0x28c0e4833d0039 0x288e0de81b09443 0x28962f588b90ad1))))))) (q (q (q (q (q (q (w 0xaea513c19d0435 0x27e2514c2bf016a 0x1ff637787fd00ea 0xd5c1c58387067d) (w 0x1144230846508aa 0x3a40e2803886af 0x12c432b855c8073 0xe1e136825a81d3)) (q (w 0xe2e32585110a91 0x195e0c3822f10dd 0xe424fcc5e30821 0x5aa509c7cb1426) (w 0x13c3e24a2b853e 0x1f341c84a2d8442 0x1f3618c83c50f96 0x1034517c32d0645))) (q (q (w 0x4440a64a318826 0x28d60ee894e9467 0x87251bc5ef0441 0x69c1454a398a66) (w 0x5e40bb82209477 0x14fc04287cc947b 0x28fe073816a8f9b 0xc641e283e90821)) (q (w 0x21fe29d887e9483 0x12c2521c3390991 0x9741444a45860a 0x25b40d781890372) (w 0x16b41ba846e948f 0x15a41598a498b5e 0x293643887969497 0x293e19c832f0821)))) (q (q (q (w 0x12c427b86410c6d 0x22a613488a88c6f 0x104c2068025145d 0x8c01284ca945f) (w 0x139652784e494a3 0xc4617b87e90621 0x17e41ee83eb08a5 0x294e2bc825c8bf3)) (q (w 0x132a52ac4930ad1 0x135c2614a57839e 0xeb61d6832494b3 0x28a243fc08110fd) (w 0x12e40d74a5b839a 0xcbe19783248973 0x47e07b80bd023d 0x143a52ec579124d))) (q (q (w 0xe021b7c50706de 0xe7c3444a5f8616 0x298e1d1854a94c3 0xb7e3da82df0e19) (w 0x141a532c1bf0b3d 0x1e92533c52d0a36 0x141c1a085110fa2 0x110a3e8c39f0a1e)) (q (w 0x17a24a9c45d12a6 0x29a63ca800f0016 0x94c1db88170579 0x2c36948179202) (w 0x52a535c731001e 0x5dc10d4a6d80fe 0x29be007800b02f2 0x2482538c8010cb9))))) (q (q (q (q (w 0x12444d4a738836 0x194244dc21d0436 0xef4490465190a2 0x29de0088a6a94eb) (w 0x127c25283010fc9 0x29ee1a2895294f3 0x227a53ec4570b61 0x43c15f489f88f6)) (q (w 0x2a060e9889a94ff 0x29ba541ca291135 0x2a0c15f4a6f8022 0xf7a543c1d1150b) (w 0x162a544c44b07d6 0x16c4545c5ad07ee 0x2a3e00886d6951b 0x1d1c0e881dd0016))) (q (q (w 0x2c0078a8e9523 0x8bc44d4a8f8e8e 0x6941464a938a66 0x2a5e03f86d6952b) (w 0x53254cc5330435 0xe844a94a9b8216 0x1fc0c24a9d868a 0x1e454b4a9f80f2)) (q (w 0x2a8603f8178952f 0x2a64299821f03a6 0x7cc10f4aa3845e 0x2a5c0a685b50442) (w 0x1cfc1d087e0954b 0x11e423d84750d0a 0x2a9e0a1814d02ce 0x11e4554c41b0e81)))) (q (q (q (w 0x2ab6073814a9557 0x1cfa557c4791276 0x1a143a18a13153a 0x59c07a81130d72) (w 0x29b40a6814f02c6 0x2ac603f800709de 0x3a618583bd01d1 0x1ae434280fb1539)) (q (w 0x2ace0a7816302ce 0x6ba55ac7b90b25 0x52c44f8ab7810a 0x2ade0118ab69573) (w 0x1b5c16e81a50de5 0x53408981110e4a 0x56454e4abb91a2 0x42c08786d6957b))) (q (q (w 0x99c13788de957f 0x237e38682a705b6 0x2b0616081f50579 0x6e41338283054d) (w 0x2afc16e87249587 0x2b160d381ab0de6 0x6a416d8abf0e49 0x2b1656282df0e1a)) (q (w 0x18be1d083450c5d 0x73a3ecc7d90e49 0x2a5c265828d04aa 0xb7438686f30a7a) (w 0x25341904ac785b6 0x1d2418587409593 0x22c415f87249597 0x1c3454782db03aa)))))) (q (q (q (q (q (w 0x14e414f82a10546 0xb6c14b870c959b 0x6fc567c725151e 0x88410f81df03aa) (w 0x7545674ad18a72 0xc2c39f4acf83be 0x2b4e23c847b0e82 0x237a56acac50e91)) (q (w 0x2b3656881b9159a 0xaec2d6857904b5 0x2a3c16581ff15af 0x9bc15d4ad98542) (w 0x2b6456182a715b7 0xb6c3928acd0216 0x6e4567821d0e1a 0x15aa561c53915a2))) (q (q (w 0x1442b886d7016e 0x20043338aa70b22 0x1254255863d0f5a 0x141c28584cf0912) (w 0x1d2411781ff0e9a 0xa0c0d38a8f0ea2 0x2b0c14b829f034a 0x6540dc8acf043a)) (q (w 0x2a9e29c828f15a2 0xd542c9836d1149 0x17ac2db84751556 0x1cfc1d1837f0bfa) (w 0x1ecc32b48a58682 0x142c452874d045e 0x2a3c3a88acf0a3e 0xa3c14b829f0536)))) (q (q (q (w 0x1e403085390e8e 0x2a9c03a8685010a 0x6fc0dc821a914b 0x9bc1658a8f1587) (w 0xb6c39281df1452 0x2a9c54b88a50e1a 0x2a2c4be48a58a72 0xaec12982cb0a3e)) (q (w 0x1c9454781d90596 0xb7414b829f0536 0x229645286f305be 0x205a545c16711ad) (w 0xd1433384931006 0x1cfc3a18593158a 0x11ec23a8aab057a 0x162c47785b704a6))) (q (q (w 0x16c42d6857107ee 0x1d44452874b051e 0xa6c54782cb053e 0xc142654817852e) (w 0x233c1a288570e92 0x2aac3a0873f077a 0x267a553c47908f6 0x5642a48acd88ba)) (q (w 0x2a2c34287a30752 0x1ae43a781cf154e 0x2a0c12982830e86 0x3d455f81130206) (w 0x7fc3a682bf0576 0x205c288852503f2 0x1d44452874b0596 0xa5c14d8a8f053e))))) (q (q (q (q (w 0x2b3e3d684aa902f 0x28b654b8a2d1549 0x19f43a48ac9158d 0x2aac3a08743068a) (w 0x1d3c0e7847908ea 0x1d443a582550b6e 0x1cfc0308009053e 0x28b400687c5010a)) (q (w 0x229414b829b151e 0x205c39282dd0de6 0x17ac45c4a2d851a 0x1d3c51285fc954b) (w 0x1d3a512c67d0706 0x215c37383b70ade 0x1840a180f515a3 0x1d0c5598345144a))) (q (q (w 0x2aac56987410e7e 0x124c23c847b08ea 0xa0c0d385b70e92 0x1c9416e86f3145a) (w 0x22943a5828f102e 0x29ca40bc29f0ea2 0x1f1c30c4a25877a 0x18431788408f8f)) (q (w 0x1cfc18c8740945b 0x4f454e8a251562 0xaf43a880f5157e 0x1d2c13382a104de) (w 0xb6c39282df114a 0x1a140a788170e1a 0x58c35c845d02ce 0x87c0df8a9094e7)))) (q (q (q (w 0xb2c4c14ab18442 0x6e45478a911307 0x28b45398ad99562 0x59c35c868508ba) (w 0x22943a5814f02c6 0x1c3416d872505be 0x96a539c74f102e 0x4d415e80c3018a)) (q (w 0x117435c82cd0206 0xef43274add88ae 0x11e41bf87410bf6 0x209c34283450742) (w 0x18403f80751082 0x2b7e38682db05be 0x14443738ad5154d 0x1cfc2d68741068a))) (q (q (w 0x29b444f84791556 0x1d4446f80f5157e 0x62413982a104de 0xb6c39282df0e96) (w 0x73c3a788170e1a 0x2b7a553ca73114a 0x29cc5538ad915ba 0xb7c452874b0e9e)) (q (w 0x205c38682db0e4a 0x2a9e22e8a2c94e7 0xaf43fb86b902b2 0x1d455f87e30d0a) (w 0x1c9416f807f00f2 0x87256ac70d05b6 0x2a44165857913c2 0x2ac40dc8a8f054e))))))))) (q (q (q (q (q (q (q (q (w 0x8144f285689563 0x2b761f583da93cb 0x2b7e23c85af0ad6 0xdd424783590ced) (w 0x2a742d785ad0e7e 0x52c545814f0d0a 0x1ae44f2821f15be 0x3d455f810b0206)) (q (w 0x9bc15d88df03ba 0x63413382730542 0x29cc56a8ab10312 0xb7c452874b0e86) (w 0x205c38682db0e4a 0x95c54b8ab091bf 0x38c05d49e584ce 0x1fc54b882707ae))) (q (q (w 0x279415e826f1562 0x237c089847505be 0x205c38682db0e4a 0xc2c262874893cb) (w 0x18844288381060a 0xf4c3a0841b090a 0x38c15880bb0742 0x1a1410d8751029e)) (q (w 0xa8c0e381b9104e 0x2a5c03a8841037e 0x2b64547806100fe 0x11d416f826f0596) (w 0xb6c39288df0226 0x27940e788170e1a 0x221c56c4827914a 0x774133825b0172)))) (q (q (q (w 0x279441382bf057a 0x1c9446f84750226 0x205c16f870d05b6 0x85416f4817914a) (w 0x209e2da82511536 0x7e445bc8b70b15 0xa7c14d8a8f0fda 0xafc15e882704b6)) (q (w 0x14ec3a44827902e 0x16441a284cf0e7e 0x19542c18667088a 0x14942af874d0cba) (w 0xfdc3a085b1077a 0x18142c587c11276 0x1d44121874f0ae2 0x1d040ac8a248f83))) (q (q (w 0x11bc22b83f11276 0x16bc2d68a890a52 0xa6c3a88a8f0f82 0x1d2c147825b053e) (w 0x1d0c07a874f114a 0x16d454586850d72 0x14cc2954529902e 0x16bc2d681e906ea)) (q (w 0x14cc0f447c18fda 0xfdc2d881f90a56 0xb7a46fc7c105fa 0x162c14f82a31522) (w 0x14a415d87c111be 0x43c089810b0206 0x205c4528827157e 0xaec08787c08a53))))) (q (q (q (q (w 0x14a41338273057a 0x862294c817114a 0x209e55f82b500fe 0x1d0c1de845d13b9) (w 0x28c41d183570e82 0x20a405c868501ce 0x96c03f807900ea 0x1d2c3a382c10432)) (q (w 0x1ae43a785b5114a 0x7140e382af0fee 0x1d24101880b0a7e 0x205c299874d0a7a) (w 0x6e414d82df104e 0x9bc1658a8f037e 0x8540a649e58a52 0xb7c41389e514e7))) (q (q (w 0x2a3c0df829b0372 0x16d4294826f0596 0x16d45394529902e 0x1764025814c904f) (w 0x17662da882705be 0x23c416f8a970299 0x16d445285d9071a 0x2a722ecc529102e)) (q (w 0x80c536880b029e 0x209e2da8a8b0d0a 0x1b94073841107b5 0x8c249814b1202) (w 0x94c4778ac5004e 0x1d0c35c882705be 0x2afc089810b0206 0x1d2c29485d901ea)))) (q (q (q (w 0x14a640b85b5114a 0x112c2ecc99d0b55 0x106c3dd48278c0a 0x24ec2b887410b22) (w 0x25b414688270ace 0x1d0c1d1810d1576 0x39c559813b0d0a 0x1d2c147814f02ce)) (q (w 0x17bc40585b5114a 0x133c14b829b151e 0x14f43a485330e9a 0x1d4440b82dd0de6) (w 0x1c9416d870d053e 0x2d414647bb8a52 0x52c36b8217104f 0x16d43dd863514da))) (q (q (w 0x1c3416e86f3102e 0x18d6294872505b6 0x1d0c14680b906ad 0x2acc03c8a97042e) (w 0x51c0a680e701ca 0x14f429984e70c6a 0x1bcc405829f0536 0x1c9416d82dd0e1a)) (q (w 0x1d2c40b85b50a52 0x1cca1abc747114a 0xc1418584cd10c2 0x21442f583810b2a) (w 0x106c24286210c4a 0x24ec39483a10e56 0x39c03080850d06 0x51c0a6814f02ce)))))) (q (q (q (q (q (w 0xb5414f873b051e 0x1f12273c3570fbe 0x230a294c22103aa 0x17ac1c0837f111a) (w 0x1214310862510a2 0x1d434181610742 0x1cb420d852900c2 0x11ec23a872b0e52)) (q (w 0x4427385b508f2 0x1b4439d87df0e72 0x95405c87310e5e 0xd5c16a828f04a2) (w 0x3414d829f052e 0x19ca31ac28d014a 0x2022339c2c103b2 0xd5c16c87df1582))) (q (q (w 0x18d4141829b052e 0x128c23785aa8f77 0x205e25282ff0602 0x50c008847502c6) (w 0xb0410881d11536 0x230e22e862e914b 0x188420d830b1371 0xf5c1ea87e10e56)) (q (w 0x14cc32b499d876e 0x147c28346578a4a 0x279629c81d51373 0x1eb4255848b0e6a) (w 0x133c115854b0c96 0x125439c86570e6e 0x1cec39883a1133a 0x5324cec2d50e66)))) (q (q (q (w 0x2ea3eec47b0fba 0x59c0718683133a 0xb543ee87290286 0x5840f840e386ae) (w 0x106c539c30b0742 0x2a6e16a84790e56 0x2a6c0a3899d09cd 0x38c03080750d06)) (q (w 0x1ccc00887dd0e52 0x69c45287310e76 0x18d40ca82830f76 0xa7c14b835705aa) (w 0x121c39b40e38536 0x1adc117841b08ba 0x58c10e872b0e5a 0x16d423c8475029e))) (q (q (w 0x24ac0a681430d06 0x14a2273c07903a6 0x69403f814d0b6a 0x16d443146358da6) (w 0x74c273814d0e66 0x1cec535863500f2 0x74445882be89cf 0xb0414182208c6b)) (q (w 0x1284261831e8f77 0x2c014849f05f6 0x1eec0ee8a3d034a 0x11e423d80e50c6a) (w 0xa5c0a681430b6a 0x1e441b40e58536 0xa3c27380e500fe 0xa7c14b835705aa))))) (q (q (q (q (w 0x73a072c0e30536 0x139e26484c70a6a 0x18942f58595099a 0x1c2418e8877090a) (w 0x21dc18581f08fbb 0x1c0420888a58df2 0x8c01288ef0fba 0x114c37d47dd80c2)) (q (w 0xafa4cec45708ba 0x219c0eb8ab192ca 0xb6414b88090fbe 0x1f74559c29b06ae) (w 0x59c073867f0742 0x1f7c1478147029e 0x38c36586f7053e 0x39e072835705b2))) (q (q (w 0x133426481ab1565 0x17ac1c08595060a 0x1c04310862510a2 0x18414788a5090a) (w 0x1be420d86cb0dee 0xd5c16c829f0e12 0x2576495895c914b 0x19fc1d081611149)) (q (w 0x39c2da847912ba 0xd5c16c86cb0dee 0x2ac2071c0e501c6 0x17ac2c985710fda) (w 0x11741d084830c4a 0x1bec359867f0836 0x58c0b386f90dee 0x11e423d8475029e)))) (q (q (q (w 0x1c24071814d0286 0xa6c07287df1012 0xb641478297053e 0x58431740e386ae) (w 0x18403a871d0d02 0x6e410d821f03be 0xb5438587b5037e 0x1c5423d87110b6a)) (q (w 0x3961ab82d708ea 0x188442288510fdd 0x58451684830e3a 0x1d43fe82010d02) (w 0x74431a82bf00c2 0x1ed416c80e50872 0x1c5423d87110b6a 0xb5c385888b08ea))) (q (q (w 0x172073c35705aa 0x4dc1bb814300ea 0x7440ee85b102c6 0x27a422e82bf0d6a) (w 0x11d438a80e708ae 0xb5c071870b0f6a 0x16da073c35705aa 0x28b438e83778a72)) (q (w 0xd5c16b87b508ba 0x1c6c0e384c48b27 0x84418581cf0872 0x1c4c0ef81d1042a) (w 0x45405c83d30582 0xdfc182834108aa 0x45644580610702 0x20640e882a30871))))))) (q (q (q (q (q (q (w 0x114405c83d30582 0x1884241848508ae 0x1c54445811510a2 0x1ad434087ff0b26) (w 0x59c03f88410ffa 0x51c0a6814f02c6 0x1c2c3da82d901ce 0xd5c16a82d701c6)) (q (w 0x39e1338ada81c7 0x2a744a983cd0e39 0x8b438f86810746 0x39c21c8a9303fe) (w 0x42c3da80f51136 0x56c23d87110b6a 0x40c35a845d01ca 0xb5438581130e2a))) (q (q (w 0x4561ab82d701c6 0xa842218819123d 0x74438e8439068a 0x56c072811503be) (w 0x11e423d871108ba 0x44c38a87b501ea 0xb5438581030d6a 0x3961ab82d701c6)) (q (w 0x1c4208ac3b71241 0x77c38e8a9d1096 0x2a2c340814f01ea 0x285c3da80e514da) (w 0x44c38a81030d6a 0xb5c07182d50e16 0x39c38543cd86ae 0xf341ab82d705aa)))) (q (q (q (w 0x6fc0dc82188b27 0xb0c2888ad68fdf 0x171c2e282e50a92 0xea4241862d0c4e) (w 0xa9c549871f0456 0xf342c987ef0872 0x2a2c0a7868108ba 0x1c5435a80e514da)) (q (w 0x44c085810300fe 0xa3c3da870b142e 0x38c1ab82d705aa 0xe841d4876e81cb) (w 0xf364778a8c85cb 0x17ac2418a0d0b21 0x152c329864d1002 0x1ccc34184cf0752))) (q (q (w 0x53c1e6873b0e6e 0x7ec0ff822d14da 0x8642da853d0446 0x240d28a930442) (w 0x38c1ab82d5051e 0xf36072829f052e 0x1a0c35b8a9d0e59 0x4442c8c7350e52)) (q (w 0x16422c9c0f5021e 0x164607a810b021a 0x17c43698a9d1071 0x164400985f70dba) (w 0x59c2c8c0f50b26 0x14fc0a5814f02c6 0x152a2c9c5b50a72 0xea40b0845d133e))))) (q (q (q (q (w 0x1a0c35b872d099e 0x43439d87370e66 0x171e16a810b01fe 0x152c35b8acd0e59) (w 0xea40b081010222 0x1ccc34186d3099e 0x171c16a873b0e6e 0x19340878a3c8c9b)) (q (w 0x8bc11681a70b8e 0x164c10e82210446 0x38c1ab82d5079a 0x1caa1e6c0e5053e) (w 0x28bc18783090b72 0x69c1c084410e66 0x188414688511006 0x254c2418343068e))) (q (q (w 0x1cb40b083a108ba 0x1b4434187290d6e 0x2d408680b70e5e 0xb540c1810b01fe) (w 0x1e403f806101ea 0xf340a0808500ea 0xf3607280e306ae 0x105408a885f145d)) (q (w 0xe8451287dd0df2 0x23bc0ab870708ba 0x1bc01186f70cfe 0x3d414780810282) (w 0x1bec072829f0e12 0x42c08788670c8e 0x38c3ef81030d66 0x4561e6835705b2)))) (q (q (q (w 0x188454589450905 0x110443b880308f2 0x2a942b545c79242 0x1204383862504a6) (w 0x2abc37c8877077a 0xa7c384828f076e 0x56c32386fb08ba 0x1f7c08186b301ca)) (q (w 0x1ed61ab82d901c6 0x21dc37b84791365 0x1ed449085c7082a 0x1acc08a845d02b6) (w 0x43c085810310ce 0xf3432387df0df6 0x38c07a835705b2 0x90208ac0e5053e))) (q (q (w 0x69411082190a66 0x59c535810f106e 0xa5c557814b016e 0x421e6c4790536) (w 0x20da2e3c10b0e62 0x43c1e687dd80fe 0xa5c14d85c714d6 0x11740ad8a24879b)) (q (w 0x1e5c36087850f2a 0x20240d2800b11de 0x5dc14647fd85b2 0x1b7c3fe88369097) (w 0x43c0898103079a 0x45440485c714d6 0x3d41ab82d905aa 0xa6c14f829701c6)))))) (q (q (q (q (q (w 0x40c3fe411581ca 0x1b7c0bc8a6b0226 0x13c07a82d50b8e 0x56c43b8920879b) (w 0x1bec07a87b508ba 0xb6408186b30226 0xa6c08a83cd03a2 0x38c0728297053e)) (q (w 0x55c54e47b586ae 0x20403786f70cfe 0x1bec35987030f6a 0x44c08181d903a2) (w 0x4541e680f505b2 0x39414b829f0536 0x18823dac35701c6 0x121435b845f0156))) (q (q (w 0x1a0c18584870746 0x1ca420d814f02c6 0x156c5368a8b0e66 0x1cdc2da853d0a7e) (w 0x1cd4551821f12da 0x1cac0ea81a500fe 0x1c9c368873b0fbe 0xb5414780090f6a)) (q (w 0xa7c14d83cd03e6 0xd5c07180e5052e 0x22e42b640ab822a 0x124c31287390bd6) (w 0x56c0d38481144a 0x164c294841b08ba 0x1cac39d80f5051e 0xa6c1e687df03aa)))) (q (q (q (w 0x2d40728297053e 0x1cb407f86b7016e 0x13c05586d3021a 0xd5c16a80e3022a) (w 0x117c108828c88bf 0xb543ef86d3016a 0xd5c07180e5009e 0x219a22fc0ab022a)) (q (w 0x2ac22f810b03a2 0xa5c1ab82d9079a 0x13c072829b053e 0x1042055c0e3022a) (w 0xa340138023155a 0x13c08582b702f2 0xf4408c43cd88f2 0x1fc12e8163155e))) (q (q (w 0xa5c0048a9514da 0x844557445f88f2 0x20dc05a80b7051a 0x2ac1e687df08be) (w 0x38c0728115009e 0x170c47340ab86ae 0x11e441b80b503da 0xa341098930822b)) (q (w 0x45641b80b5022a 0x1cdc0f6c235147d 0x171c14c873b143e 0x2ac16a869f0e66) (w 0x10540dc819501fe 0xa340d3814b060a 0x2dc209840d016a 0x7b4206445f88f2))))) (q (q (q (q (w 0x7b450e874c83db 0x1d2454782990ea2 0x65407f828f08be 0xc1420684150372) (w 0xa340d380b70826 0x7b623c814b016a 0x7b422fc22d02d5 0x69c191853f043a)) (q (w 0x2d414680ff0156 0x2dc209840d065a 0x11e40a58115106e 0x23dc5308484822b) (w 0x239c25f85b683db 0x104c05a828d022a 0x45623c8837016e 0x121e51781a7010d))) (q (q (w 0x2b1201bc037156d 0xdc51781a70fbe 0x2dc14681b9022a 0x45623c8837016a) (w 0x12fe3ef8ac511cd 0x27ea2c9c5ef0ad1 0xedc0a785c7882a 0x2a3a3dac7430d72)) (q (w 0x8b43a887fd8532 0x5ac4fd809d0846 0x104448683230656 0x1a8435c87430f6a) (w 0x11408080f50156 0x1240a5814f0222 0x28c41db81b9022a 0x11e414184bf034e)))) (q (q (q (w 0x8b414c8a6a8f6b 0x5ac211809d0e76 0x2ac34f814f13f6 0x2434191832b0d6e) (w 0x3407a80ab0822 0x1240a580450202 0x69c51883b70372 0x1cb423c8283097e)) (q (w 0x45408887b505aa 0xb5435b872d0b8e 0x3d451883b70f6a 0x52c0a781110202) (w 0x69c23c81150092 0x226a022c283097e 0x11429f891d13ce 0x13c00680ab097e))) (q (q (w 0x454024814b0202 0x27ea022c28308f2 0x1f7c3ec44bf8846 0x1acc25f869a8b8f) (w 0x2a3a25fc7090df6 0x7ec4f047b588be 0x158c3da82d514d6 0x86429e853f1462)) (q (w 0x99c2e387ef0442 0x52c022828d12da 0x34024804f0202 0x11623c80ab022a) (w 0x51a08ac3a3122d 0x53403a80ab02d6 0x7c23dac479008a 0x229618287d98742)))))))) (q (q (q (q (q (q (q (w 0x22e62068413082a 0x1840d3828d0172 0x2143948147029e 0x11e40a680750d06) (w 0x174c07e892091ef 0xd1c3f5800508b2 0xc3c184885106fe 0xe8424287d90c42)) (q (w 0x1cd428f85088613 0x441aa84b10916 0x17f414c82f7118e 0x25c439d83050646) (w 0xc2420a84230822 0x6e410882170742 0x125439c828d032a 0xf5405c811b0e5a))) (q (q (w 0x1ccc3da83b707a6 0x1ca434188f7145e 0x1cc439786d10d3e 0x53c03080ab0e4e) (w 0x2940428075028e 0x1140a68079106e 0x263c008430988f2 0x1d4424582990e96)) (q (w 0x1a843a484230962 0x5ac22b80ab0e9e 0x214446386210906 0xe843ec89710bfa) (w 0x53c0a680610156 0x104418289c5028e 0x2e414681b9032a 0x1a1439f8479081a)))) (q (q (q (w 0xa340d3832305f6 0x1d420684110172 0x53403c8837010a 0x1a12187c2d508f2) (w 0xb5423c814d00ea 0x1cfa284c0450612 0x2e420983050fb2 0x10540a781a7051a)) (q (w 0x45443a874c8ba7 0x1a8439f87490ea2 0x53c055828f0876 0x28bc1e582d5028e) (w 0xc0a08ac479029a 0x5ac3a38a8f00b6 0x82c08a82990852 0x2cc14681b9042e))) (q (q (w 0x174c51783cb0172 0x1d40a380610156 0xb5423c814d010a 0x1e441b830f0a12) (w 0xc2423c8045029a 0x16e29e85b6808b 0x21d2059c3a9122d 0x1142e341158a5e)) (q (w 0xc26133828c808b 0x2ac2e382ad034a 0x87c29c81ea861f 0x6e42e3807f0432) (w 0xf2e0038187037e 0x1c14059c15d0165 0x1c2434d867f0e02 0xc3e1e5830e8a13))))) (q (q (q (q (w 0x10a401c45d3808a 0xde201cc4110052 0xd6c0c781f90766 0x17bc29f89c703d6) (w 0x86410f85330a72 0x271c1ad83788e5f 0x7fc29485390bde 0x1cbc12083b3031e)) (q (w 0x29ac16a8a8e86b7 0x48418a835a86f3 0x5ac01c8123020a 0x1fc0a5814d000e) (w 0x166c2b3403988f2 0x59401c4121881a 0x17bc09083d10232 0x63c55185290f9a))) (q (q (w 0x25b40a6814b06f2 0xa642e381a500fe 0x1c00483cb0ba6 0xe623c80ab008a) (w 0x1f6c39282db0e19 0x48622e86b6808b 0xdfa1adc2150b6d 0x14f4518437990a2)) (q (w 0xf2e28b85548767 0x51a2e9c34506f9 0xe4022472f81fe 0x1f6e23c88288f6b) (w 0x1fc03a80790025 0x11e43ed814b11ef 0x9c4fc490d8f6a 0xe7c53d491f9192)))) (q (q (q (w 0x1ae439f874b128b 0x25760a7874d0e86 0x39c0ef87c10b6d 0x534087827304de) (w 0x1f063da88f708f2 0x1c5438e89450e3d 0x257416b87110d6a 0x1f3410f81df0a66)) (q (w 0x62c0df81b90fde 0x53c05587c1054a 0x210c081811301ea 0x23dc23c814d021e) (w 0x19b23e0c90d0f6a 0x1a463c78691045a 0x1e1436089450f21 0x53c116866d0ed2))) (q (q (w 0x14e429f869102d6 0x1fbc10c82210a66 0x6941468267056e 0x44c08187c1106e) (w 0x23dc0a680f5021e 0x24343da84790156 0x1b0616480108d23 0x84415c826f02d6)) (q (w 0x1f06128828d0372 0x1a12066c0cd0819 0x1f043e6c68105ae 0x42c0a680750d1e) (w 0x11e4055890d0d22 0x1fc0a646918f6a 0x2342421c4790f83 0x210c0bc83d3110e)))))) (q (q (q (q (q (w 0x77c0ee84790226 0x1d2c16b871c910f 0x224055816a921b 0x1eb425849458d22) (w 0x122c31b495d8c42 0x267e23c814c92e3 0x11e44a2810306b6 0xb5c3ff49b38f6a)) (q (w 0x271e101807f152e 0x27863ed84790296 0x1f7623c87dd0295 0x52c0ee87db1541) (w 0x26ce3da84791366 0x51a4f3c5391431 0x27843ee8a0d821e 0x1f763da84790fb6))) (q (q (w 0xa9251fc479107d 0x26cc4e387ef01ce 0x5aa530c0ab0f6a 0x298441b88430206) (w 0x1f7451f86910112 0x2102530c0ab0f6a 0x22e603084791172 0x22e40048487130d)) (q (w 0x28fc0a786910112 0x42c0a680850fba 0x1a4653084790f6a 0x1a443eec0b90581) (w 0x1ed44d98a610216 0x2a3c16c88088d23 0x1bec30989209173 0x29864fd86b89367)))) (q (q (q (w 0x26cc16c8a6b8e86 0xedc208814f082a 0x8c46480270296 0x44c0858103106e) (w 0xb0415d80f5021e 0xb7c3da84790506 0xb340b549b38d22 0x1ac037883694f7)) (q (w 0x2a4c53d81469527 0x11e414682b3029a 0xb7c3da80ab130e 0x71c1564a7b8d22) (w 0x1444494874c9543 0xeec3a5850d0a5a 0x17142218341068a 0x120431086271006))) (q (q (w 0x1d3c3a4845d13f6 0x1b543a186b90e7e 0xe02494c4950e8a 0x16f41cd85cb00d2) (w 0x200c22183470776 0xf0c240862110a2 0x1bdc35989fb08ba 0x1bd436486fb0e0e)) (q (w 0x24a42db43c38dfa 0x105418283c305b2 0x1034209885f078a 0x14b428743c3802a) (w 0xe7c3a5874d1253 0x18842b084830916 0x110430b88030556 0x1cfc3a7874908ba))))) (q (q (q (q (w 0x2a9624a87430d72 0xe7c38189290e09 0x18842b084830916 0x110430b88030556) (w 0x1c1c37b86b308ba 0x2a9416c87010df6 0x290448c831d092a 0xbe418082fd07d2)) (q (w 0x2241e183b707be 0x44c081883702d6 0x5340a780f5021e 0x261c47784790296) (w 0x26cc14682430f6a 0xf0e34882df0156 0x10c0a3813902d5 0x10440128837021e))) (q (q (w 0x11e41f483ef07d6 0x20da021c3df1526 0x10c209802514fe 0x261c53d83c31356) (w 0x2ac3da89b311de 0x10e34882df08f2 0xf0e0258025106d 0xadc41b88c90519)) (q (w 0x104c1e1814d021e 0x594243491988f2 0x3340a681b9006e 0x42c3ed8251130e) (w 0x11e448c8009001a 0x19cc44588b8806f 0x261c0dc82df04a2 0xb7c02180370216)))) (q (q (q (w 0x33605587b50d22 0x63c0fb84630271 0xab445c816b0852 0x14d426444298156) (w 0x174234813888c7 0xa740b5843b05ee 0x99c0648429030e 0x23bc1468a7b07be)) (q (w 0x20dc208802307d2 0x5340258a930786 0x10c01b8479028e 0x2ac3da869105be) (w 0xb6425f405d819a 0x53c20a80ab14d6 0x22e40ec84928273 0xf7c09c8299079e))) (q (q (w 0x8c208814b07d2 0xa340d581b9004e 0x44c08182b7106e 0x33402e80f5021e) (w 0xb7c0218037076e 0x1a443da84790156 0x10e043814c806f 0xafa02ec6490705)) (q (w 0x14bc24940cd83ae 0x24cc24041398a5a 0xf3e2bc85ac8787 0x1c6a214c7b70809) (w 0x224c07544878916 0xbe01784bf81e6 0xd0e1a383430b71 0xbe004802f151d))))))) (q (q (q (q (w 0x14aa324c20901cd 0x2724077467386ea 0x162413c846f0d23 0x14442d685b10b0e) (w 0x110c30c88af09ea 0x11741ab8345005e 0x1ae43a1873f0e96 0x77c0e882b50d42)) (q (w 0x11ec23c8475039a 0xaea017ca6d01ea 0xfd40658669058e 0x1a841ab80f301d6) (w 0x240178221003e 0xb5c53685b500fe 0xb7c03f814305be 0x3ac13a8438805f))) (q (q (w 0xad4110801f0336 0x1fc0a180e51162 0xd5e16f8a6d0b6a 0x814075826b0575) (w 0x27cc4a947b5803e 0x12fa3dbc345153a 0x77c110801f0f6a 0x39400487b7121a)) (q (w 0x1c440a180f50b6a 0x29b423a8715113e 0x1fc35a870d02b6 0x27ba25fc35705be) (w 0x105450582790dce 0x3cc075871b068a 0x66c0d4871d0872 0x77c0e882b7003e)))) (q (q (w 0xd5c25f8a83043e 0x3d438887150e26 0x227c2da847508f2 0x1a740728a6d0286) (w 0x2416f807f005e 0x55c5538714805f 0x1d4367868108ea 0xabc16f870d00f2)) (q (w 0xd5e50b814282af 0x3ac0778a271129 0xe344f380b1092a 0x16d423a81df0582) (w 0x2140ab86cf121a 0xd5c03c80750ffe 0xb7c1018a1701c6 0x157855e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(13,8966176081197418266670),(14,515043509127709532471063355532),(23,6899902026670954045464),(27,1761465),(28,118209983750327),(33,67102983830881294754070662),(34,1523894),(45,15503966383),(46,27808651527896491276943374),(57,129756131057852),(70,136905506963666),(76,53199119357155448965939336),(85,1515673),(89,4464621029224211488785),(102,846779545893945483),(110,13208413754460270772294),(113,12416401561),(114,12416630937),(115,102816753819818),(116,287236849531992826346637746214),(138,1085494518353567920),(143,703177750965524787600633831443),(144,837755298839748666),(151,121508719665298),(156,16175194339),(171,463044587311499262447495594013),(182,80273610948643),(184,10994520702001000833034),(185,14757656497436332810258),(186,194621209395299),(187,91819019944070),(188,94018043199622),(189,98416089710726),(190,124804368777350),(191,14499591230488700059682),(192,92918531571846),(193,95117554827398),(194,99515601338502),(201,194621209362531),(203,10846928735012546469894),(209,589330491467565092710152233102),(214,100067437764751),(215,1035923583082487942),(216,1035927981128999046),(217,487301465229079083184048208329127470645254),(231,16242262243),(242,837765199746654346),(243,1053944579064430763),(244,1053937981860438154),(245,1053944578930204810),(246,12987435648587183882272),(248,3246987288378477903886),(274,1080959577744744497),(286,131953275027600),(287,9187559539077065408725),(290,92484965279565451658190866),(300,136905507045596),(301,1089971177462849682),(302,1089973376486105234),(306,113652751966364216383438932),(312,1094495120404332698),(319,1085496718115152076),(328,91267585744921),(340,136351858475160),(341,3449203),(367,1491118),(368,1819489437722525742),(370,131955220422673),(378,14794739153262386675778),(388,101717107974310),(391,1116994974585905287),(392,71939720343215910438953161),(393,1040453574210543817),(398,1040453574210543751),(407,1049465171377447046),(417,2028466291749516073564784185065478),(429,122057536135311),(430,16175161566),(432,1504253408134668358),(434,8296332496021207130562548075782162),(436,126941195970631135958482956),(439,1071985919098724522),(443,15772401839),(444,1860030631871332366),(451,1103514961828012178),(453,1855613346188492848),(454,1094477525197996179),(466,100617193595046),(467,8781695141208057634985),(470,72846267097940547285344390),(473,72241509044732202661044358),(477,2332724719933924086383570313297926),(481,255045270169966169207219871776),(482,118211594543239),(485,1085498367852478640),(486,64986662719836433367130265),(487,136905507045564),(498,164715609380841480036808396924593428250658),(499,127243722573444371188432916),(505,133605831155925),(514,12618090910408166268950),(517,10414459302383239685801159340225358626141002809378),(531,1026940026482163865),(532,34760011924706101771370518),(539,136354006220952),(540,819754099772031030),(551,9187573048775831920855),(559,6530935627146532716696),(560,125359158419656),(561,1058473471284658342),(563,999917878962102407),(565,125359158263965),(579,8486321992267675230262),(582,13892796551),(583,1067481768574460076),(585,15705358563),(586,16242229475),(587,136355079839911),(604,8597079050343285055622),(616,8855486620552901755047),(617,20106703344301110340738612848971055138),(618,1053937981860438171),(623,9187564044325960188108),(626,9150666052579048014039),(627,1089998668676251814),(628,1080992019110232232),(629,1117020816129196200),(630,1117024664621220008),(636,1121529911972389045),(637,1121529913046130869),(638,2941281),(644,614090803521011477914552041518),(650,100949254004974105169363023),(660,71937949244090909535092874),(661,1080994218401956012),(675,3394597274163891191830),(679,129204361674891),(698,133605831139541),(699,112443752355270242096283730),(705,3514715),(709,1117027414004367540),(711,133605830877365),(712,579418203821350410168740298784),(713,1099011915781652655),(732,2028466291749516060052333485178886),(733,14499438098204019736582),(734,14647012050793696149510),(735,14499591248083033849922),(736,14942159955973048975366),(737,15772475614),(738,3481969),(739,1523886),(743,3547417),(745,12322906976431257542726),(746,3547421),(747,14351810109017361276934),(748,16376365229),(749,3186987),(751,14942313105852063088706),(752,80273610948675),(753,1089990971155439762),(755,1035908187906162790),(756,1089951383434608754),(757,3449209),(758,1080944184179867760),(759,16040878255),(760,702641815480746012),(761,1116972981198831736),(762,184174372323360),(763,1053922586415644778),(764,4908892835657731691631724427624587),(767,3481935),(768,3514703),(769,65289816507437976481112200),(770,136355885244595),(771,12322934004626561294410),(773,10257078785413855985670),(775,3514711),(777,6973711528656282279982),(778,3416411),(781,614091105974102072920221810888),(783,1544791853705740358),(788,9187564047075276284112),(789,71939794188743398680805580),(791,32342160285471891928522766),(794,8781492448434943377550),(795,32342566145363964701524006),(796,2941263),(797,3481959),(799,3383659),(800,3416427),(801,2974043),(803,120408201453633),(804,8818385942080457679023),(806,5030631862444568762444583470112816),(807,1878051628255952970),(808,1860096052880334862),(810,3383667),(811,9150670554529273340077),(812,6494024117452704669832),(817,109962371203209),(818,1035923583082487945),(820,116560246309013),(821,100617260490887),(822,8412526043962317013138),(824,8633918497494601515146),(825,1080994218402095276),(826,932333644021956751),(827,114363102478511),(830,284757342233196325944452268046),(840,74961296945909645939253396),(844,684627416971264024),(856,614091106047866530116069335240),(864,68915745429565822809120915),(869,113809252540462),(873,837749804301860922),(875,80273610948672),(877,133605831188693),(878,927821796849270862),(879,963869287847886934),(881,981864992377716826),(882,133605831123122),(883,284757342233196325944452268058),(884,16175128798),(885,1099010266179010764),(886,103366643826845),(919,122056529387667),(956,14315123807345938333762),(977,95667176218673),(978,1504264403250921542),(979,125359158403281),(980,8781650092016033931406),(981,1612398074985767010),(982,3383655),(983,3088753),(984,1094503917638443206),(985,8781690611216795689130),(988,207264116572192),(989,589315982808027556988920742030),(990,4464634531778367258656),(991,13872496542763753201752),(992,122057535996039),(993,36573843430029008950460454),(994,71939720181062681064751242),(995,1562805702123634726),(996,12282380457),(997,113813011087535),(998,12214992912),(999,71939498982285376119488647),(1000,589330491430437365697076576304),(1001,8781708627814261244046),(1002,1094478076094898346),(1003,1585329197147168785),(1004,3246982779828497948686),(1005,118210050654355),(1006,950362337122140307),(1007,12483674177),(1008,12987489730268840796240),(1009,1094477525801844870),(1010,9003105606939157643476),(1011,1085496714558021771),(1012,122060220801225),(1013,2028466290842674116885172300431366),(1014,16375980203),(1015,833262149740863630),(1016,8781695141208057634991),(1017,1121523864993988761),(1018,136905506832562),(1019,103914385440826),(1020,102816283861146),(1021,963850593868234838),(1022,9187311815255278288960),(1023,6715272446999947296814),(1024,3514721),(1025,3383643),(1026,3394610785512663367712),(1027,837755852756664378),(1028,810743601982406702),(1029,131396874534958),(1030,3449175),(1031,3383639),(1032,819735405792378934),(1033,2810191),(1034,127005875388591),(1035,15369715868),(1036,1117010367546597430),(1037,2892119),(1038,9187573042176412975271),(1039,1121530459983323305),(1040,136901480038553),(1041,1876156),(1042,8228094636420488282251),(1043,100616455282835),(1044,122058341351571),(1045,136905506881720),(1046,133606032556210),(1047,842270997189091467),(1048,122060489056398),(1049,80273946034240),(1050,78624410157102),(1051,100615112966278),(1052,102814740168794),(1053,8781708627814328426662),(1054,122057535996043),(1055,122058341474443),(1056,12214984782),(1057,118209245298823),(1058,8781713157803979792559),(1059,13892796558),(1060,13892968602),(1061,824256598142697606),(1062,136905506963634),(1063,133603012305043),(1064,3383631),(1065,2892111),(1066,1094496769671741587),(1067,27506309415048039130251290),(1068,34760011924706101771681818),(1069,136905507012824),(1070,2941271),(1071,1040453574143393927),(1072,1044962120432017583),(1073,8781690611216728539278),(1074,13208413754460270542886),(1075,783706608773414958),(1076,1508769654561849426),(1077,8781492448984833310859),(1078,127005942538409),(1079,614091106047893552814687125672),(1080,16711983288),(1081,102816686727315),(1082,1085498366644265136),(1083,1117010367009726510),(1084,1071985917487980717),(1085,131955691233424),(1086,36574175475925936020848688),(1087,1040453573673607303),(1088,1085498367650693229),(1089,122056328036505),(1090,70730351788228314701971594),(1091,986406528444915883),(1092,846779546565034131),(1093,102816753819802),(1094,13872496542212319518776),(1095,3416435),(1096,34760417784597621097512998),(1099,55617118570335098169852038),(1100,589328980125787104889837568134),(1101,8781442908838840983698),(1102,999920078253867195),(1103,13892845703),(1104,1071985919098216587),(1105,1085498367852429482),(1106,7342200501536467066894),(1107,134156593750236),(1108,14765433011),(1109,12617424989),(1110,8191345281055680061587),(1111,3481963),(1112,1071960626908471438),(1113,1071952929991499918),(1114,120409074057386),(1115,9150688575525389566132),(1116,98967724851368),(1117,16617195862012337906097615151594356742),(1118,8080511659036887793722),(1119,8781695128560317890624),(1120,1080943079768596527),(1121,32342123337914710256394254),(1122,72846562340430665400041676),(1123,3449191),(1124,999917328870465671),(1125,1026942225639629000),(1126,13208386729563971436582),(1127,284758853980834210783664201807),(1128,122060488728718),(1129,1080963428250878096),(1130,614091106047893552814687387848),(1131,122056529289351),(1132,1116994424494465176),(1133,8781713139659889786944),(1134,1026942225236975816),(1135,8818597626656576594058),(1136,136128068501605072126751667825461067702278),(1137,75264487762133718606119112),(1138,8486326530506415726726),(1139,1035928531555958918),(1140,69521425806464304645562502),(1141,134706013896885),(1142,999887088542425227),(1143,133603213631654),(1144,1094477526070542490),(1145,15839469781),(1146,977398780709625990),(1147,96217066496016),(1148,1589832797848731696),(1149,8412715214940023603353),(1150,3039579),(1151,136905573990569),(1152,1094498968359362743),(1153,101167352160403),(1154,999917328870269063),(1155,71939646596776410226475208),(1156,8781713157805590683853),(1157,1004402780179947574),(1158,15704965226),(1159,9187564047074940551344),(1160,3247018814125625311254),(1161,32342381650910976496189482),(1162,134702725243050),(1163,36574175471417936736157721),(1165,932341341543014542),(1166,8781650092566124912779),(1167,73148203422956719585771655),(1168,3394610785512663023642),(1169,1071985919098839245),(1170,122056059527310),(1171,1099011914909311159),(1173,84672664182923),(1174,3246987288378746650656),(1175,8707705471584980131886),(1176,1949911),(1178,14899429409),(1179,8966176068551893532811),(1180,193524851736656),(1181,14497276114),(1182,1585333595462172697),(1183,32342123378473498537672736),(1184,12483674158),(1185,1103485275349622938),(1186,968375636455596188),(1187,8633859902864313901102),(1188,1085498367919333552),(1189,601710798886883559748635672782),(1190,1071983720075436198),(1191,8929066404872709161106),(1192,133605830910133),(1193,3357667750069405982746),(1194,846779545692643467),(1195,1058449279075721355),(1196,101167351947411),(1197,12618036865563303231567),(1198,1589827299887857702),(1199,1058449279075852442),(1200,579423041886100374585972310154),(1201,1094477526137757862),(1202,6973711534709032681518),(1203,122056328036497),(1204,134156593627341),(1205,14899429391),(1206,1089973376687325330),(1207,8929264565456209068167),(1208,34760565381063810864201766),(1209,1121521666105204940),(1210,71939646596776410427867342),(1211,1121521666105114777),(1212,1071985918696046765),(1213,136904768413877),(1214,129207381745837),(1215,136903963140277),(1216,15973703895),(1217,8929066404873380405418),(1218,133056947904739),(1219,102816619479187),(1220,75264155639668451246006425),(1221,846779546565255322),(1222,842273747780214938),(1223,129207381631133),(1224,1121523865061089449),(1225,1121523315305275561),(1226,120960037912749),(1227,3394610785512126152730),(1228,10738581531),(1229,103367400792108542938767439),(1230,67102836256928701654351901),(1231,14429667470),(1232,1026942225304133832),(1233,1121530462130856089),(1234,1094478076094898330),(1235,1121529911972421813),(1236,1914087023150121030),(1237,120409141239978),(1238,71939757146615020061540506),(1239,134156593365165),(1240,1080992019110232241),(1242,1585329197415637009),(1243,4169450597799847788561),(1244,1071985919098462378),(1245,122060220710995),(1246,16175055055),(1247,995415378108162204),(1248,999912927065686062),(1249,14899331105),(1250,1094496769738989715),(1251,100067303374991),(1253,15973671119),(1254,1121523315305160857),(1255,1949903),(1256,1080994218402029740),(1257,4169432583401338306577),(1258,12618090910408166268998),(1259,8965964399367460831366),(1260,27808651550416138681237526),(1261,136903694680245),(1262,264950301641537240492568870991),(1263,2974031),(1264,968376736437100704),(1265,963865983741968409),(1266,129207784300717),(1267,71032730812578760941191306),(1268,6973711533054328791094),(1269,846779546028163211),(1270,819741454247182390),(1272,1058448728716075162),(1274,102816485294234),(1275,6715425585332478853174),(1276,73148203422956722538987666),(1277,3357703783264471457818),(1278,1094478076094660755),(1279,102815746990234),(1280,8781442908838572466311),(1281,1058449279075868826),(1282,1094503917571219669),(1283,8892402596458196713614),(1284,71939277553795349765021835),(1285,981904030141407378),(1286,122058341351563),(1287,8892402596457726746766),(1288,8781650092566125265071),(1289,4827792908710909820250141418963082),(1290,3246982782030071463953),(1291,842273196279382070),(1292,71939757254718455763255434),(1293,8117409653533988520083),(1294,36574175471422335722389542),(1295,299615645461891774238419107865),(1296,70427603630808318149271692),(1297,1049465169229701254),(1298,36574249208860685067616282),(1299,8781690607368437842089),(1300,103366643761299),(1301,9187311815254539993232),(1302,55011401043206452151582737),(1303,8486502191235264528527),(1304,8486502191235264528518),(1305,122060488687755),(1306,73146911988719982226849931),(1307,1022413334090399886),(1308,1085464278964977806),(1309,127005942538415),(1310,8781438389294415822982),(1311,118210050777227),(1313,8781690629910171271334),(1314,1612398074918617126),(1315,73148498426729119146459270),(1316,1098998170074448028),(1317,604188189753717385469403299995),(1318,15369437304),(1319,128108004565193),(1320,1071983720074961031),(1321,9187582032882724921490),(1322,1099011915446534322),(1323,8929296117045101379750),(1324,9187564047074940698790),(1325,103366643572779),(1326,1121529913046163639),(1327,12322888959833724805134),(1328,47151464668753804432506906),(1329,13577312602188029493265),(1330,1121530463204548777),(1331,1085496717980573866),(1332,8929034874177625145458),(1333,65892212949510138882162714),(1334,122057536045191),(1335,71939498793112749145948328),(1336,3039585),(1337,31133086873890276782514190),(1338,34760011924706101771370522),(1339,8412553066109837049914),(1340,133606032490710),(1342,15839232093),(1343,103366643761291),(1344,71937580309209434605895819),(1346,8781496958631842013354),(1347,8781496958631842013357),(1348,1089992620019769490),(1349,122056059527303),(1350,1117025764334076084),(1351,98967590600768),(1352,6899893027719043416128),(1353,100615113023631),(1354,100617260753031),(1355,96217066496064),(1356,1085464278964977830),(1357,552177477036467662896035405838),(1359,99517547561103),(1360,1117020813109133464),(1361,1085463729074913426),(1364,117655865073728),(1365,122603667398720),(1366,999918426704257166),(1367,968389381021966478),(1370,4464634533977927385120),(1372,8486502186834399125664),(1374,3948013102772590428177),(1375,102814740168768),(1376,102816283992218),(1377,1071958427885191337),(1378,127004801458240),(1379,70730683735021855814713403),(1380,589329282504815960586850713734),(1381,1035945567341568064),(1383,1860043827621675046),(1384,307644837108748106211912868517732720050202),(1385,122602459291712),(1386,8965937353577286295616),(1390,995415378779332754),(1391,73753441118534778788135058)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872409,get4 s1872409 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872409 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27dc0e0c1c101d5 0x7ec16082690162 0x80c10387ff1452 0x50c50b80e305be) (w 0x1ad450b869d02ae 0x29e433640e3805e 0x8741108269036e 0x28d415f82c10c6a)) (q (w 0x5242da847508f2 0x1b5c16f810f03ba 0xd5e085814282af 0x271c16f415782ae) (w 0xb040588896897f 0xeec2b04207840e 0xc1c186874f0486 0xe041c682c10912))) (q (q (w 0x19540ef89e706fe 0x18bc310890d10a2 0x5641d0845d0906 0x1d043a1873f0d0a) (w 0x11d435c86d50e8a 0x12fc08587db1052 0x18403c8075010a 0x18ba0abc2df02ae)) (q (w 0x56446143bb82b2 0x38c16b81568d9f 0xb5c350402f805e 0x2b543a740e38d3a) (w 0x1d0c3a483450cfa 0x55e42080610e82 0x1c6a3dac30b0fb1 0xb5c340871314e6)))) (q (q (q (w 0x13240ef890d02ae 0x21040dd81c90436 0xcec20a88f5006a 0x11d407580ef040e) (w 0x1f6c41480c30b6a 0x40c03080e301ca 0x21403a807f005e 0x39616f89c705be)) (q (w 0xbc07281030285 0xb7c4e38142805f 0x279a0abc10301cb 0xb5c38d420783be) (w 0xb5c21c47b78e92 0xb5c35c47db951e 0x12c43db47ff8d6a 0x8842448491032a))) (q (q (w 0x243418381df0a1e 0x110c1a083450fd6 0x188439088030f5a 0x120448583bf0772) (w 0x1c4420e845d1242 0x1c5c36685b508f6 0x1f4a1dcc70d02a6 0xee40a547178a72)) (q (w 0x1c4c0898715002a 0x285c01780f513c2 0xd144cb43b985be 0x1cfc0aa841d08ba) (w 0x3d4017814b08f6 0x1d0c16f89e10e82 0x1f4e08983b905ae 0x55420e845d0785))))) (q (q (q (q (w 0x1edc4f38ad30912 0x1c5c0d4814b113e 0x1b5c3e9890d03be 0xee416b87410e86) (w 0xb7c4f089c70ffe 0x44c0878157005e 0x9cc2b540e581ca 0xbec250890682af)) (q (w 0x1c5416b87428773 0x1f4e1ab80e48787 0x1fe6072810b0ff1 0x51a449c45d0ffd) (w 0x224c1dd489588ea 0x77c48688950786 0x184072810b0582 0x1f4c03a87cd1082))) (q (q (w 0xeee3fc87ff05be 0x120c23186510c41 0x674513845d0386 0xb2c16680110ffe) (w 0x279c15f849f092a 0x19461e1800d03be 0x115c22e8a1b0ffd 0x574328890d145a)) (q (w 0x16d423a83c30742 0x9340588257028e 0xbc42087cd0776 0x1d403080e50216) (w 0xbe16f87d3010a 0x16ba072c1df1585 0x9cc1ddc5ad0ce6 0x29440d4821e8ca3)))) (q (q (q (w 0x1f4e0cd8a008ce7 0x8c40cd80710431 0x1fe61fb89a080e3 0x299a449c2cb0575) (w 0x924008849503aa 0xce4268489584aa 0xec244bc59f0b42 0x7fc10d48c385fa)) (q (w 0x120a485c5b503f2 0x12c0f54919873e 0x61c5618929843e 0x3b2499c1bf0372) (w 0x204c1be49a18066 0x2a412249b38806 0x23ac453424584c2 0x1fe42d842618a2e))) (q (q (w 0x14bc2aa47f98b5a 0x145c2d648eb89ae 0x110e1a28442938f 0xf7c20880090645) (w 0xce419687b09393 0x278626e84c28f63 0x17a4f3c34d071d 0xb442d949ef808e)) (q (w 0xef44ec45b388d6 0x27ce05580ee93b3 0x27de39d84210d3d 0xb6e16d82d50e19) (w 0x293250bc1770515 0x10743574a1b8836 0x108c35246af8836 0x290620e8740945b)))))) (q (q (q (q (q (w 0x972526c827028d 0x9b42b18a678172 0x9b41578a5294e7 0x13a42a88a3894a7) (w 0x21a428a4551866a 0x5da434c48b077a 0x1a8251cc10d0222 0x1d42520c2d51482)) (q (w 0xa2453985a10846 0x290401c8479081a 0xb5415784150d42 0x28b43c0403985b6) (w 0x9b414346af8d5e 0x218e29e8862945b 0x20da520c41d0d59 0x103414480790172))) (q (q (w 0x210e23c814d1086 0x86a53cc4930add 0x18410c4a7b8096 0x2c403c81769507) (w 0x1d0254ec9f30296 0x1d44555841b11f6 0xbdc19e83310b46 0xa2c0cc81a5006a)) (q (w 0x1d42552c747082a 0xfec49d85a11552 0x2a94078866907de 0xa2420a816702c6) (w 0x24ac1168a80954f 0x2a942da8a8f0dae 0x3cc54e826b0162 0x6640d28aa713e6)))) (q (q (q (w 0x1054022828b0512 0xb5415785c70156 0x29ec10f40398072 0x70c0de821e9257) (w 0x43c085883693e7 0x109c0b54a7b829a 0xd643d44a81812e 0x8441604a9d85ee)) (q (w 0x21ae03c886a954b 0x2a9e085824d0579 0x2442554c10f13d5 0xee45374ab18616) (w 0x6745374ab3833a 0x5da55bc49f0926 0x50c55dc10f0216 0x25c61a28970959b))) (q (q (w 0x1c4c38887210616 0x1d3c4b8873e95ab 0x243456a82d715a6 0x8743db81cd03be) (w 0x9343ed81b7033a 0x11e42da81950fc6 0x11d41e1817708f6 0x100c23e843e92e3)) (q (w 0x180430785830a2a 0x115c12c4ad7868a 0xe7c26789dd0ea2 0x12bc28885550e9a) (w 0x2b5c322863d09ea 0x122c3a7856f076e 0x1edc5118ad30c6e 0x11e43a085b5032a))))) (q (q (q (q (w 0xf0c23d873f068a 0xb1c55944f588ea 0x11ec23c85b509ea 0x243410281cd057a) (w 0x13d643982c103be 0x168431088190901 0xf6421f83e91006 0x9d42b480bb076e)) (q (w 0x156438f40bb84ee 0xedc4ee8395073e 0x6f43db8ad50ade 0xd1405d87db1566) (w 0xb5c4f487130e22 0x11e42da819509ea 0xaf423a83c308f6 0x77c4868205039a))) (q (q (w 0x1c4205dc8730582 0xb1c55b427585ae 0xb040ef82050176 0x5dc4398971057a) (w 0x2b3409e8635029e 0x217425840bb8b6a 0x1e3c185899b0916 0x94c283878d14d2)) (q (w 0x1e143b48a1b034e 0x1b7c3ed849f0946 0xb0413481b70cda 0x340ee8aa910d6) (w 0x11ec09e86350176 0x6542da847508f2 0x1f1c22240bb959a 0x167227ac3450916)))) (q (q (q (w 0x129418084a1086a 0x81453782fb85f6 0x222c3ed82ad0f76 0x2ec31a80ab0372) (w 0x2aec0a685b508f2 0x202c29f82748177 0xb5c3a042758406 0xbf421a46df8e26)) (q (w 0x7fc247471385ee 0x1e3605b8a88891f 0x2112268c4a109a1 0x14bc314478f8a72) (w 0x1eee23d887e8c53 0x19b23e3c47511a1 0x14f4513466d8022 0x195e0c78656908b))) (q (q (w 0xeca1e5c52d0795 0xc0411f43b38b6a 0x2176004896e847f 0xc4243fc47911f5) (w 0x11ec55c431188ee 0x225e438889691a3 0x26222d9c18f0b65 0x11ec5094425884a)) (q (w 0x126e24d84d292df 0x28d21d9c53f0765 0x11e453d44d3801a 0x252e29a894a92e3) (w 0x1f3a4b7c08512dd 0x11d456f447788ee 0x14ae0fc852a8f9f 0xc2c1d080670701))))))) (q (q (q (q (q (q (w 0x14422683589313 0x11363988a7686b3 0x27ea50dc1a512d9 0x25ac3ec4a23877a) (w 0x289e23a85b692d7 0x15642aa83730761 0x28d629985b686e7 0x1c46388853f139d)) (q (w 0x273e01c80fb14e9 0x29a633f83a10ded 0x7aa4dec47b1379 0x14040298a7783f2) (w 0x14060428677043a 0x29de10d892b14ed 0x27c19e81670cc5 0x8740f58047013a))) (q (q (w 0x1cfc1d0868500ea 0x15642808a770a4a 0x14cc1ca82d50aae 0x1a12023c2af0b8e) (w 0x140639f809f8742 0xbdc0fb816513dd 0x13ac19e80a1013a 0xe843428075043a)) (q (w 0x66424b8a110e7e 0x140224bc395034e 0x125c10f808500ea 0xabc2e3853305b6) (w 0x59402f449785aa 0x13ac19e80a1013a 0x8744f981a703c2 0xe843428075043e)))) (q (q (q (w 0x155c39f851b0a32 0xb6c16a849708f6 0xabc2e38533072a 0x78436b405f808e) (w 0x2a5c10f821d034a 0x69c0cc8894813b 0x11a24bc28b0512 0x146c3fe44eb8796)) (q (w 0x17c2708557092e 0x14cc023809d09d6 0xabc1ca87470b8e 0xf2a023c2db05aa) (w 0x7541338a8f038e 0xb5410d828b051a 0xb6c15785c70a66 0x12c4319817480bf))) (q (q (w 0x203c3d683651336 0x11fc2a3862110a2 0xf2c2cc886e82eb 0x5d422b8517114e) (w 0x11d4569873f0e86 0x1b54023803908f6 0x13bc29987470e7a 0x69c3a48199032a)) (q (w 0x1d0415785c705b6 0x5d61ae82d5006e 0xa221b2c36b06a9 0x69c0cc8175112a) (w 0x171c16a874700be 0x17e16d80a5055e 0x1d0c0bac3450cf9 0x184042873f110a))))) (q (q (q (q (w 0x1cfa24bc74b029a 0x13ae030808502ea 0x18f439f86010a29 0x133419784ab12de) (w 0x1d0c3a483fd0e96 0x34004848b0aaa 0x14cc10f81950e96 0x16642b4432f8e92)) (q (w 0x95405582ad0aaa 0x28e40a644ab909e 0x1d3c19784750a03 0x124c0c681f90956) (w 0x8740d3819903d6 0x14cc02382d5043e 0x3400482af0b8e 0x2212197c05f05b6))) (q (q (w 0x13ac3a18475021a 0xedc02f874b001a 0xe042fe880d0806 0x1cfc185804700c2) (w 0xabc2e3832f010a 0x15ba255c03905aa 0xedc255874f04aa 0xe042fe880d0806)) (q (w 0xe43a484930616 0x18402f804705b6 0x171c19780850e7e 0x2532255c2d5055e) (w 0xa341908255039e 0x21425581a7158e 0x14cc16a83fd065e 0xb6c00482af0b8e)))) (q (q (q (w 0x214518405f80be 0x2e405a81a7029a 0xdc23c82890516 0xb54004805f0e82) (w 0x17e15785c705b6 0x11d40a7893f0e85 0xb5401c814d0286 0x1d2c023830b065f)) (q (w 0x1d040d38749013a 0x69436b804f133e 0xb6c299821d043e 0xabc2e3805f152e) (w 0xeb43e5404785aa 0x11c39f43ad8cee 0x13c029899f075a 0x8740d381a50dae))) (q (q (w 0x14cc02f8a97043e 0xb6c16a82af0b8e 0x17e1348288808f 0xbfe17f84a30c55) (w 0x2e451844ab893e 0x13ae01b8289106e 0x151e12e8009035d 0x18ce25084a30aa9)) (q (w 0x21ba331c3230821 0x1ff629981a70332 0x225a437c5790b3d 0xd8c20548958af2) (w 0x102e0d3889686c7 0x1b5c2be81d3151d 0x8740cc81a50816 0x225e4278a97043e)))))) (q (q (q (q (q (w 0x2a5c453c2550519 0x12242b6493f843e 0x231c20184b1076e 0xe8c1c085fd101a) (w 0x1d439f86850616 0xb5401c8061010a 0x29522b6c2af0b8e 0x15e42b6821d03aa)) (q (w 0xa743a08a8f0506 0x1d3444b80370532 0x69c3a48195008e 0xb6c15785c7127e) (w 0x18843eb456d85aa 0x1d04185838110a2 0x2ac01b87490d42 0xe41468289034e))) (q (q (w 0x1a141d182db00c2 0x171c042873f00ea 0x2a3a3ebc2d5055e 0x86c145829d0fda) (w 0x11c3a687d70492 0xb6c15785c7152e 0xa0c205489785aa 0xabc2e382db112e)) (q (w 0x11c16a874d0fae 0xe0440989d4912f 0x2b4c3a089ef8e86 0xb5401c847908ea) (w 0x29de434874a94ab 0x69c3a48a550b6d 0x1d434283a300c2 0x1d3c16d80850e7e)))) (q (q (q (w 0xb5415785c70e9a 0x1d2452a849694f7 0x2a3c0ea81cf0986 0xdc14e85990e82) (w 0x18401c821b0516 0x1d434283a300f2 0xb6c12480850e7e 0x1d3c3eb80b9016a)) (q (w 0x2a5c023874d0ada 0x225c16a82af0b8e 0x225e185896a8faf 0x15b40238a7b0fad) (w 0xa640ea8a8e8faf 0xef427a82890e96 0x28e436b8743016a 0x6540a680f5009e))) (q (q (w 0x1d2418581a50332 0xabc2e382db034e 0x8742b6874f05aa 0xabc2e387d7043e) (w 0x13c275496b85aa 0xdec4b58741133e 0x6940d3821d05aa 0x171c16d87d7043e)) (q (w 0x2a74192496b855e 0xa6454781d512de 0x2d407f8289128a 0x5340278a390dae) (w 0x6940cc81a70296 0xb5415785c705b6 0x29ee0298898928b 0xb544b589450e7d))))) (q (q (q (q (w 0x171c3eb821f043a 0x25ec0084945855e 0x1d2c266809d03aa 0x26cc31d8345095e) (w 0x27541cf83bd0c1a 0x2b4c3a0873f0e86 0x251423c847b08ea 0x6540d381990e92)) (q (w 0x1d3c3eb821f043a 0xabc3a3874d0b8e 0x11c16d82d50072 0x11744e7409d8ada) (w 0x7b417286928adb 0x1b9c3a741ed890a 0x28e43a18579068a 0x85c0d2814d01ea))) (q (q (w 0x1d2c29e87490b6a 0x125c3a747d78a72 0x1e412a8497816a 0x2a3c0fa8219152e) (w 0xa2c146829d14e6 0x1d2429c85b50fae 0xeca3ebc2770a7a 0xa241458a73034a)) (q (w 0xe43eb8741006e 0x202c15785c705b6 0x1f5e04e82d505ba 0x13d24a2c40b0515) (w 0x28e43a78743077a 0xa0c0a6856901ea 0xb6c0ca8217034a 0x14e43a585ef0b6a)))) (q (q (q (w 0x1d2401b87410616 0x202c15785c70a7a 0x125a4b5c2d505ba 0x2a5c03c82550172) (w 0x25ac1468219092f 0xa743a08a8f03ea 0x1f5c4a280370532 0x16d416d80470072)) (q (w 0x171c29e87490a72 0x1f5e16a809d055e 0xa3424b87ed0431 0xa744b58741151e) (w 0xe44a280370532 0x1d2402385b505b6 0xabc2e385390a7a 0x9724b5c2d5013a))) (q (q (w 0x86405a81f9079e 0x1d045478497029a 0xa3401b8299053a 0x16d416d80390516) (w 0x171c29c853d0e92 0x1f5c16a809d055e 0x273e05a8a528faf 0xdc3a0830b15a1)) (q (w 0x1d0c1a289cf0512 0x6940a680f51472 0xe44b587d7042e 0xb7440585b505b6) (w 0x1d2c29e87490bde 0x27415785c70a72 0x122c1f2409d85aa 0x100c306863b0952)))))))) (q (q (q (q (q (q (q (w 0x115422983b708ae 0x16d439e86d50072 0x14f43a4830b099e 0x1d2c1a287430682) (w 0x202c15785c70a72 0xa2a1f2c2d505ba 0x43436b81a5061e 0x1d0c1f2830f8222)) (q (w 0x202c3a882db068a 0x171c29c874b05ba 0xc3a1f2c2d5055e 0xabc2e382db05aa) (w 0x199c4288606861f 0xedc2b385710f7e 0x1d0c37388570e9e 0x1d4401c80f5061e))) (q (q (w 0x14f43a4830b0bde 0xb7440582af0b8e 0xa321f2c3e505aa 0xf940a68217092e) (w 0x14e42da82db0072 0xabc2e3853d0e92 0xedc53543e585aa 0x3d4187814f0202)) (q (w 0x5340a584eb0766 0xdc1458217034a 0x14f429f83e50e82 0x171c16d80390b6a) (w 0x20da1f2c2d5055e 0x2d40d2889b009e 0x125e01b82890516 0x8740d2804f02f5)))) (q (q (q (w 0x1efe05a8a97043e 0x284446883950fc1 0x12bc182830b0e7e 0x199c33787ad1002) (w 0xa3c3a484cf0b2a 0xa240ca8ac50332 0x1d4401c830f051a 0xf9424b87410f7e)) (q (w 0x171c04e80470e9a 0xc3e16a82db055e 0x245c07f81550d71 0xe7c3a486a10dae) (w 0x69414780ab009e 0xa2410e873f158a 0xc3c0a0847b051a 0x1d341f287bf0ea2))) (q (q (w 0xabc2e3809d008e 0x226a187c2d505b6 0x13f42574497809e 0xe7c267830b090a) (w 0x53c0ca81a70e92 0x267c0a1821f0e82 0xf943a882db0072 0x1cfc04e80470e9a)) (q (w 0xabc2e3830f1092 0x18e41c044fd85aa 0x1d24267830b095e 0xb6c16a8195034e) (w 0x2182337c2af0b8e 0x1d240ae81c7114a 0x99c52a86a1055a 0xa2c146874f0156))))) (q (q (q (q (w 0x11e43a0866f127e 0xf943a882db0072 0x1a141d18061013a 0x212439f84fd00ea) (w 0x1d3415785c7061e 0x27ba337c04705aa 0x2184281830508aa 0xab40e389330986)) (q (w 0xdc13380b90e82 0xa2c146874f0156 0x18416d8039127e 0x1d434283a3152e) (w 0xc3c424873f09fa 0x1d341f2821b0cde 0x171c04e804705aa 0x225c3a04047855e))) (q (q (w 0xb6c01c874909d6 0xabc2e388490e7e 0x2760a3814f05aa 0x19bc04e81a7008d) (w 0x1d403f80790d0a 0xabc2e3830f09fa 0x13b2023c2db05aa 0x1a5204ec4c3129a)) (q (w 0x1fc2f6430f8f6a 0x13b61cf8ab087cb 0x51a27ec9030021 0x267c192466f92b2) (w 0x14c02783930f52 0x11e4275432588f6 0xf7c51c899e8727 0x104427583e900f2)))) (q (q (q (w 0x69c0d284791462 0x1ed636d87e489d7 0x7922b2c5650929 0x796283850500a6) (w 0x1bca3dfc3fb0191 0xa123ebc2dd05aa 0x6940bb48978492 0x11744cb489b8516)) (q (w 0xd3c3a180fb114b 0x53c0b286b91136 0xb6c01c89030296 0x8b4547873f00ea) (w 0xb5402387d70462 0x28743a448d18682 0xe4146805b032a 0x1d4414787d705b6))) (q (q (w 0xb6c14c826705aa 0x11c118822d151e 0x11ec508830505aa 0x11ec33b88d10fae) (w 0xb74342880b0e7e 0xea41cf87d705aa 0x9dc2cf43a9872a 0x240e1de885691a3)) (q (w 0x92c2be840b050d 0x24fe0088a3c8817 0x21f24a6c1a50509 0xea402382230072) (w 0x25ae1e7896c90fb 0x1cfc3a1857114ed 0x11ec23a85ad0a0e 0xf3c3a784950b6e)))))) (q (q (q (q (q (w 0x7ec01b87410752 0x2a5c431874903fe 0x6fc14c8a8f03e6 0xb5416d80470fae) (w 0x265c106896a932f 0x7fc0fd87d7055e 0x6fc16d8299151e 0x5324b5c04705aa)) (q (w 0x16d4107820d104e 0x83e56484ca841b 0x11c3eb820d0b6d 0x1ae24cbc96b05b6) (w 0x1d0c098815d0ada 0x1d3c4cb8475027e 0xa3412a80b50162 0xdc3a082af0a52))) (q (q (w 0x7f40fd80ab0d42 0xa64547822d0d0a 0x83400682d5037e 0xb6c02387d712d6) (w 0xd041a288da8adb 0x1cfc3a1815d125a 0xe423d847515a6 0x28aa46dc3a905aa)) (q (w 0x236c0a6814b01fe 0x15b410581a70e92 0x7fc342896b041a 0xa6454781f3045a) (w 0x2ac0df87510d42 0x1f5c02382db05aa 0x226c4ac8848841b 0x15444bd866c8adb)))) (q (q (q (w 0x142c33b828903fe 0x1c192891b06a2 0x10b43014351810a 0x25c0b5887b006a) (w 0xc440a5891d0202 0x246c23d8289133e 0xd440428007064a 0x1440a643118ada)) (q (w 0x15b400383111132 0x202c39f847b010a 0x1f5c02382db05ba 0xb7616a87470a86) (w 0xef43a785791289 0xb5401c830b1366 0xea42a187d705b6 0xedc5304311868a))) (q (q (w 0x28c407a814f0202 0x6944cf814b0726 0xe423c828b0416 0x1f5c02382db05aa) (w 0x27541b18548864b 0x214440785c50c0e 0xe423f86210c4e 0x1b541d480470446)) (q (w 0xc2c16a87450e7a 0x15e440f8a8e86a3 0x81414543638816 0x1f441b184948817) (w 0x115c22e86b9131e 0xc2c2a1822306a2 0xc443a5840b0a72 0x129c1bd83250e82))))) (q (q (q (q (w 0xb5416d80470fae 0xb543a184a705ba 0xb7451d874885bb 0xb763eb82db05aa) (w 0x11d43eb80791465 0xa2c10585008623 0x2444d432588ea 0x11c16e8311064a)) (q (w 0x53216ec7d705b6 0xb743a8431188ea 0x1112106c20d05aa 0x24e40a542dd868a) (w 0x1eb4400886515a6 0x133c2a5864b0ca6 0xa2c3a481950416 0xb6c16a80391476))) (q (q (w 0xea43eb80470446 0x69c3a44325841a 0x21f413384cf051a 0xa3c05581bf055a) (w 0x11c16d82d5064a 0x836106858d0fae 0x2a3c16d83090515 0x8343a68233045e)) (q (w 0xc9616a80470fae 0xc921a8c34509ed 0xd8e16d87d7034e 0x2a3c1d4c24b0511) (w 0x1f5c0238233045e 0xb5416d820d0e9a 0x78444b8a3c8817 0x8bc547850f040a)))) (q (q (q (w 0x1f5c16d80470466 0x125416a820d0e9a 0xcba205c3630816 0x102c3a5832f8742) (w 0xc2c02382350d0a 0x1d343eb83ad0e7e 0x1d041b18749041a 0x1a12205c2d5133e)) (q (w 0x8343a68235065e 0x1d2c16a80470fae 0x1d241d6873f0616 0x1d344cf874106c6) (w 0xcbe16a87d7041a 0x143c3f0848912b9 0xa340ca82050742 0xcbc0a6814308ea))) (q (q (w 0x102c13382990ea2 0x1d241d6873f0616 0x2a3c11a868506c6 0x8343a68233045e) (w 0x267c3a080470fae 0x2852197c2d505b6 0x50c39f8ad3029e 0x1a1401c8849029a)) (q (w 0x1f5c106874d046a 0xcbc1a082d5008e 0xcbe16a83630e92 0x1d0c35c814f12a5) (w 0x28f408680ff0296 0x28441a08051072a 0x3d416a87d70f96 0x3c2205c47b065e))))))) (q (q (q (q (q (q (w 0x9ac080816b1502 0xdc144856d0296 0xcac1d583ad006a 0x1d1c1b182db070a) (w 0x8cc1178a8f046a 0x11c3eb820d0e9a 0x102c23d832f05aa 0xe1601b828884d7)) (q (w 0x1d0c35c814f1149 0xd0408680ff0296 0x9ac48e8677147a 0x1f5c01c873f08f6) (w 0x9ae19780f505aa 0xd1422b82610e95 0x2a3c01c890310b2 0x8343a68233045e))) (q (q (w 0xeb616a80470fae 0xeb43a78157109d 0x2dc3a087430616 0x28f41c98249021a) (w 0x2a3c1b1874905b6 0x8343a68233045e 0x3d416a80470fae 0x55e135837b065e)) (q (w 0xe42b583b713f5 0x8bc54782db0496 0x1f5c106874d0466 0x1a840a882d5008e) (w 0x92c14480ab04e6 0x2a3c11a868505b6 0x8343a68233045e 0xb5435c80470fae)))) (q (q (q (w 0x13ac17c83228073 0x1f5c16d83e107be 0xeb618583ac8727 0xeb43a084791461) (w 0x1d0c01c874f0726 0x13c08881010442 0x1d243eb8157001a 0xcbc07a82d506c6)) (q (w 0xa3201cc26b06f6 0xe454b820b0492 0x8cc1178a8f05b6 0x11c3eb820d0e9a) (w 0x694192403985aa 0xe63eb82db0072 0xb5401c85330e99 0x165201cc20d0fae))) (q (q (w 0x135415e40478f72 0x82e27f855482af 0x26ba106c3bd0ab9 0xaea135c525116e) (w 0x5f216dc2190506 0x127c005800f0022 0xcbe123866c864b 0x2a121b1c01102ed)) (q (w 0x11521c9c1df0a72 0x8d410e43ad88e6 0xae2205c53307c3 0x143215cc2c5048e) (w 0xa22275c50b130a 0xcbc144450184a6 0x634328450d833e 0x18143c685ae8a93))))) (q (q (q (q (w 0x2a344e8858a8aa3 0x8c145458b8776 0xcd419985a28c0b 0xae608482b88667) (w 0x143a328c1fb1255 0x7fc54646538a72 0x68419747b98b16 0x83a3e8c2890516)) (q (w 0xa7419247d78342 0xb1c15e481f8532 0x13c029827090f7 0x3c008869890fb) (w 0x225e354800b0d52 0xa2a45bc5b50ce5 0x74451448db8332 0x4400581789273))) (q (q (w 0xa2413781b9128b 0x2c36e4959851a 0x25763b48011001e 0x1ccc39681750e55) (w 0x228a0bac7350e72 0x117437148a38a5a 0x14bc261496b8be2 0x263e03f8220930b)) (q (w 0x1f524cbc1d91371 0x143414549b983b2 0x1294250859c939f 0x23043d1874c93a3) (w 0x27be129856a9183 0x21ac50ec8731135 0xf8603a83e09467 0x279a46cc18d11b1)))) (q (q (q (w 0x242a239c53708e6 0x6ac145490b834e 0x130c4f9809c93cf 0x2956528820e94a7) (w 0xa22476c10111d9 0x2ac46c4a618156 0x27860ce89e094d7 0x53253bc5390922)) (q (w 0x8ac5314a8181ea 0x2a2607f8142950b 0x1b962b786e507b5 0x1562558c1950a9d) (w 0x16ba19bc33d066e 0xe43954ab38af2 0x14cc1e58932956f 0xe7c48b4ab9838e))) (q (q (w 0x289e29c8a26958f 0x2b2628b852d0aad 0x2b360f981ff0a15 0x155c2ac852709bd) (w 0x50c080889a89bf 0x16b2293c0751512 0x8cc55c4a8984de 0x2a261398a889573)) (q (w 0x1fe2568c48b0ac1 0xce44d84ad39292 0x16824d8c82b10de 0x25ec2c384e90672) (w 0xe9e0e383a695ab 0x168a56bc5870775 0x2b6614f84db0862 0xa1a56dc29d11b5)))))) (q (q (q (q (q (w 0x155256fc26904de 0xb2421c4ae1838e 0xef42af4ae3858a 0x25560ee895495cb) (w 0x44005800f1095 0x7e415f484b865e 0x10544904ae78402 0x246e03e891a95d3)) (q (w 0x23aa290c5210a15 0x2442575c20103f6 0x106618384190736 0x882488c40b0e99) (w 0xe7c34940838106 0x1322172c2e50d12 0x1074350468989ba 0xfc419c84348d27))) (q (q (w 0x872576c5a10b3e 0x1a6a577c1d1045a 0x22ea578c6a105b2 0x66410f48bb81a2) (w 0xe9410f4af38462 0x3c4a24af58332 0x161c15085a0928b 0x2be62bc87e495ef)) (q (w 0x188257dc0cb01e1 0x115c55a4acf959e 0x2ad62d685b10ae2 0x141a0abc1570575) (w 0x2bf62da8325128a 0x137a4afc2cb12bd 0x26bc0f9858515a6 0x16d41658ae7057e)))) (q (q (q (w 0xa7c43889ce89bf 0x1cfc0338684939f 0xbe443a8afa95a7 0x1f4424a487586e6) (w 0x94c5738a8c95f7 0x2bfe41182bd0cda 0x2c0e4258b018596 0x1bdc38185150e01)) (q (w 0x14543a44b058df6 0xb6439f87430e96 0x7b43108851160a 0x3c420a8b0585ca) (w 0x137c0bd801f0356 0x16b40eb83f70196 0x2b9c4af82bf0b62 0x11d440b88730596))) (q (q (w 0x2ac14482470516 0xb6436b4b0785be 0xdbc4bb4b0990ce 0xdcc5828b0903c6) (w 0x12542d184150862 0x273c3e881b7037a 0x21cc2da8b071172 0x94c1458475102e)) (q (w 0xb7c0558289048e 0x273e0c38b0086e7 0x162a43ac5b510e9 0x1d42580c2bf03c6) (w 0xff420d887705b2 0x1c1c4cd8700960f 0x1d22585c6fb0dee 0xb6439f874d0c0e))))) (q (q (q (q (w 0xd04428880f1616 0x2c140f6850f0c42 0x21d458082b1160e 0x6dc0de84951612) (w 0x22e43e8850d0376 0x94c1238373139e 0x59c40b82890516 0x21cc0b18475027a)) (q (w 0x53c2da80ab05be 0xfec065437388f6 0x23e448c40af815e 0x24643a643fb873e) (w 0x181e16289428a1f 0x21d633689450581 0x11e437c82d90e81 0xdce2e3837311f3))) (q (q (w 0x3324a1c4d70b45 0x16409b40cd8596 0x3ac1fa8668826f 0xcbc43d43f581e6) (w 0x7dc0984669801e 0x21d2098c2c9057e 0x19b20fbc2c70596 0x7c1fa487584da)) (q (w 0x4da1fac2890516 0x19b4144413785a2 0x2c1606280ea9603 0x1614181833d01e5) (w 0x21c44bb85a30b42 0x11b44ca4b0d853e 0x6f4145499585a2 0x3141678134961f)))) (q (q (q (w 0x2c4e00383229623 0x103a4dcc2cb1371 0x29cc0de801f0972 0xa242d0828b01e6) (w 0xf3a079c29f0fe6 0x3ca207c51f05a2 0x12443eb40f3885a 0x6e426144b98b6a)) (q (w 0x219a539c5b5038e 0x21cc081810f07ea 0x21e457d88a0962b 0x584309862f0e06) (w 0x12c026867f057e 0x1843028b0900d6 0x1bec1298b150286 0x11d443982890dee))) (q (q (w 0x1bfc05582df08f6 0x1d9a309c5b51282 0x172257dc47b08ea 0x174407e45c98b76) (w 0x2b605680fd8b7a 0x28622e8c5b514a9 0x58433d4a198b6a 0x13fc3da467b82b6)) (q (w 0x12c23dac5ad0b5e 0xb643094a558912 0x5f450c461386e6 0x40c08782b707ea) (w 0xa24439847508f6 0x145c19a87f887eb 0x286219ac3cb1592 0x11ec4a2800f064a))))))))) (q (q (q (q (q (q (q (q (w 0xb3c2264ac988ea 0xd0456642d185a2 0x2c00885ec962b 0x2b643fc4b17801e) (w 0x6ec3324b198c52 0x141c0fa81e48ccb 0x12cc3f24b1b8b6a 0x2c762d0859f085e)) (q (w 0x141258fc36f0605 0x2c6e58d862b00e6 0x6844bd8aeb1601 0xa7c14584d71632) (w 0xc2c24588909603 0x2c662da8b1a9123 0x16bc58dc7f70d71 0x265a590c45708ba))) (q (q (w 0xb2c54749978b6a 0x155c11b86849647 0x8de2da83950742 0x22424cbc9971631) (w 0xa2c1de8243032a 0x11d43a087430512 0x94c2e34b2588f2 0x2ac5924b278512)) (q (w 0x2ac5934b258e7e 0x1d2416f8b250e9e 0x2c9623d86130e96 0x2282224c4490b61) (w 0x8c1298b09092a 0x21cc0a182890516 0x16d42e380ab07ea 0x22861b982df164a)))) (q (q (q (w 0x1f4443980cd0dad 0x16d410785c7158a 0xb7c14f89e70e8e 0x32a066c6131142) (w 0x3bc3e88873132a 0x10b4079830315ee 0x32e56c829f084a 0x228406581cf0199)) (q (w 0xdcc309874705be 0x3342bc8b1c819b 0x1d1c1b980cb0516 0xb7c14f88a10c26) (w 0x265c19740cd88ea 0x117435c40f39632 0x200423f8995084b 0x25ec32e84151592))) (q (q (w 0x122425985610b46 0x2c043a6839f01e6 0x1cfc3a38b0d0a3a 0x68414482430e86) (w 0x1d041de829f0516 0x33416f88a106e6 0x3ce309874f0e86 0x2c740ed857b163d)) (q (w 0x13ec10786d71592 0x3cc24884b9109e 0xa7c4f38ad90b6a 0x1d1c16f88a10196) (w 0x32e06683730c26 0x3ce2da89231619 0x2a3a0edc29f0515 0x12cc1a5897b12f2))))) (q (q (q (q (w 0x3cc0ed81a1161a 0x2b643a385b508c2 0xdcc30980cd0196 0x32e23d82df1142) (w 0x2c0a066c5230c51 0xa242e38ac5048e 0x32c45082df0e8e 0x73c3eb820f0c26)) (q (w 0xb7c45089e70b6a 0x32c59382de8197 0x149411b40cb8156 0x32a079c39f0e9a) (w 0x13aa065c47b08f2 0x134025893715ce 0x279c0a18b090fa2 0x171c05583f510e6))) (q (q (w 0x1d1c16f88a10196 0x2512065c61306e6 0xd2e0e1823783e6 0xdce33680110dc9) (w 0xdca1fac66d0dc9 0x15a21b9c47508f2 0xdca13bc26904ee 0x180c1444373864a)) (q (w 0x2b2419282fe8967 0x286417f89448973 0x12ca17fc3250b6a 0xccc1d744fb85f2) (w 0x288419d85a28667 0x59402c801d0146 0x166081888a803b 0x28e008832507e9)))) (q (q (q (w 0x44007800b0dc5 0xfd63c88b16875f 0x1cea1d7c785075d 0xe7c45f45698846) (w 0x276a2bdc5b5072a 0x40c57f46038532 0x15e412987ce8c27 0x3262c280c88dc7)) (q (w 0x1a1411c8b0f0af5 0x1cfc1cf83a10e9a 0x9443df423988f6 0x4d608182bd026a) (w 0x1ed43c2ca230e9d 0x39c0ab86b901ea 0xcbc13980591116 0x1d0c3a388d9055a))) (q (q (w 0x1d04350841d08ea 0x2b920abc5c708f2 0x94c3f6874f0ae2 0x1ed615e82bf0486) (w 0x40c37187850d71 0x19543da80f50216 0x22e407984850c42 0x11ec39f81570532)) (q (w 0x1a8420e84750e86 0x171c23c87410196 0x1fb4064813082af 0xaf415f88b904a2) (w 0x1ae408180590c26 0x1a840ab814f02aa 0x22e202cc5c70196 0x16413780c98596)))))) (q (q (q (q (q (w 0x34447040598b8e 0xef4214888d087e 0xaf419382530e9e 0x11ec39f810308d6) (w 0x1d0c3a286d50e8e 0x11e43a0841d08ea 0x55e45d843e8263 0xef421489d501ee)) (q (w 0xfac4f7874f144a 0x4c435c846f07c6 0x203c40185eb06ea 0x188431285af1642) (w 0x2ad43de84850ae2 0x1d1436a847b0e7e 0x1d0420e84750e86 0x2c22098c03908f2))) (q (q (w 0x94432c814300de 0x1a1408182bd057e 0x53c0aa815d0d72 0x171c06586a10262) (w 0xa743a881c5051e 0x1640df81c70af6 0x2752098c47b0e7e 0xef4214888d02ae)) (q (w 0x17ac08f88ef0e9e 0x18942ea880f1006 0x1174242862d0c42 0xb0c16686b902aa) (w 0x71c3a8857b0262 0x16414e81bf0372 0x1b5423d873f051e 0x107423a87430e8a)))) (q (q (q (w 0x11e43a080cb0d42 0x29c424240598b8e 0x263445c80f30f6a 0x1d0c23d873f0206) (w 0x32c350841d08ea 0x3ce2e384790e82 0x1d2407a87b50fa1 0x203c32a899b1446)) (q (w 0x1ae422e84810c42 0x1d1c23d873f01e6 0x1a8420e84750e86 0x1d3c23c87410196) (w 0x3ce2e380590a02 0x265426f83330039 0xafc45c861303e6 0x1ae43428103131a))) (q (q (w 0x11ec079815502ba 0x171c3a380cb0d42 0xb1c45c401d80b2 0x762e3801d0596) (w 0x203c4cd886d0e91 0x4d435c40f38c42 0x53c0aa84571642 0x1d3c079848508fe)) (q (w 0x1d0c23d873f0a02 0x1d04350841d08ea 0x47e11c818908f2 0x121407985010e9d) (w 0x47c16686b902aa 0x171c02c801d0472 0x1d0c3a0841d0072 0x11e423d873f0d42))))) (q (q (q (q (w 0x7610180cb08ea 0x1aaa02cc5690d3d 0x40c4c640f3883a 0x4c6336884c823f) (w 0x20ac1f984e30869 0x145c0f2413590de 0x9c51841578a5a 0x26ea0e2c28b0826)) (q (w 0xe841bc41e5860a 0x2c1b141f38c42 0xcb421d4239801e 0x1a0a161c40d0826) (w 0x1cec39987370166 0x486090872c864f 0xcce14485470515 0xc8a114c22913a5))) (q (q (w 0x29043be436389f6 0x1a7c20e872a86f3 0x137e20e86a687c7 0x285a271c605142d) (w 0xc9c34f44fb93ce 0x151e01c86d2864f 0xd622b4c07b0299 0x9e4057435986da)) (q (w 0x9d613a82de815f 0xb422bdc2031181 0xe417042d1859a 0x184e23d8a1085c3) (w 0xf82316c53d0fe1 0x9bc2a443e18a66 0x20e29f80828a93 0x23b232cc5b515e9)))) (q (q (q (w 0x14fc4b746e382ca 0x1ed60c689ce8f0b 0x9aa02fc26f00bd 0x7d44ac426b831a) (w 0x149e0b385268f7f 0x184a2c8c0390b21 0xe841bf46138a7e 0x1f5e02685f88f9f)) (q (w 0x25823f8c2f91185 0x22141ee83eb05fa 0x1d844ea875490db 0x247c4b8476185ce) (w 0x27e2450c13b0226 0x251245dc905004a 0x29d42f441f983f2 0x3d441c896b0ff6))) (q (q (w 0x3ec4fd48bf821e 0x230626789d281f7 0x712114c4cf0451 0x138a0e2c28914ce) (w 0x51c0a580490cde 0x230e00687d689c7 0x13ac283853706a9 0x24164fb872a91c3)) (q (w 0x101c202830b0f0d 0x440bb820e923f 0x5ea491c00b001e 0x2304341495984a2) (w 0x230601c87370e66 0x5ca395c41b0e55 0xcdc01a4173800a 0x141e29c8506866f))))))) (q (q (q (q (q (q (w 0x25c2023c0470e75 0xa2c44d81a500f2 0x25861c2803704a2 0x1cea494c9290435) (w 0xdc271472b8e56 0x25ae0e8894489c7 0x1a624b7c1991255 0x1a124bcc6d7052a)) (q (w 0xb643a4874d0452 0x1bcc14a85088453 0x6ba284caf10452 0x57434249958376) (w 0x22fe08188be932f 0x26ee54b816111ed 0x43c55f815f0d31 0x20a40a789bb0292))) (q (q (w 0x57c34f49cf829e 0x239447749e78e4a 0x94447348e584a6 0x21cc41f85ec93ef) (w 0x26ec0a549f98156 0xb643824a11829e 0x59c4144a178e9a 0x53c4148a109433)) (q (w 0x288603a89249053 0x2306341822b1181 0x1ac520c9f71611 0x2afc2848a67829a) (w 0x1a140358b0894e3 0x53c0ae88e90292 0x5765788abf14e2 0x51c0a781670451)))) (q (q (q (w 0x57655f86f302ba 0x58c03d899506c5 0xdc27188370516 0x1a844fb89710822) (w 0x105420d84230e82 0x42c45f415d82ba 0x1dc4b8814d0c8e 0x142448b839f0dee)) (q (w 0x1c04578815f052a 0x19fa114c15d05b2 0x2c221b1c7a313a6 0x142650c8167141a) (w 0x142433f816106c5 0xb6438084cf0452 0x2674359422982ba 0x53c0b187a307f6))) (q (q (w 0x142441a8049009a 0x27dc4b884e3106e 0x8a4211887715e2 0x57416c8701099e) (w 0x1b942d3845282bb 0xb042498053124e 0x572114c937057a 0x2b1c39f415d91ca)) (q (w 0xa460cc891b0522 0xd8e15f82cb0cd1 0x188420987ad0f55 0x24f43a083b70916) (w 0x117451189fb0e96 0x14435c87430ca6 0xd8c07a8109022e 0x133c3a381dd0522))))) (q (q (q (q (w 0x8441c8873e8523 0xc141ca839f0426 0xab43e1891701ce 0xa240ca8199051e) (w 0xa4436b8251130e 0xa464e786a1099e 0x2a421c8c45d0851 0x1d22284c2c110f6)) (q (w 0x122c56742918522 0x194c22e874b0902 0x45c02886b90e86 0x6540cc83630212) (w 0x42614581dd0e8e 0x1d2408488730dad 0x1d2426782910156 0xd8c16585508213))) (q (q (w 0x5ec0cc8a91001e 0xa241458873048e 0x1d04350840d0156 0x1d1c20a841b0846) (w 0xa4441481088523 0x28f2084c4950e9e 0x23dc1cf86dd0a7e 0x25e42f380b3122e)) (q (w 0x1d40b540b38d32 0x5340a382cd0523 0x1546128810b057a 0x274a059c83f0166) (w 0x179c00984cf0456 0x2ac439883f1442 0x20fc3fd46478166 0x106c35780ab10e6)))) (q (q (q (w 0x20a4323465392c2 0x298405946478ca6 0x191c084882904a6 0x3fc09040b382ba) (w 0x5e40f5884908e6 0x87c110822d00a6 0x19dc1828a1f032a 0xe7c394853f0c26)) (q (w 0x11c48b8075072a 0x133c34f8295064e 0x2302084c0390e66 0x1c942e381091442) (w 0x1932084c0390166 0x210c51086830456 0x105402c872b0156 0x3fc35b40598072))) (q (q (w 0x53c0ad81471422 0x171c39280590212 0x17b202cc0390166 0x1c144fc883f0aa2) (w 0x1643a6873705b2 0x94c11440598072 0x2afc035814c8167 0x109c09780f08213)) (q (w 0x8a6275874a82bb 0xc9e1b181d70cd1 0x5aa059c00d0165 0x51c035804b13fe) (w 0x11ce0878363829a 0x17b22a8c9590579 0x1a82323c10f0216 0x103455b464d932e)))))) (q (q (q (q (q (w 0x270a329c4150836 0x43441b46698092 0x77c12882c08f47 0x5ec0bc82c08f57) (w 0x210e16685509053 0x1d2c3a182dd0e7d 0x1d4416c870885bb 0x230641f88bf80b2)) (q (w 0x1dcc0308075061d 0x2ac424814d0d5e 0x17cc4b088730f02 0x22fc02c879d1182) (w 0x1dce03c899e861f 0xc3c3c0c0390e75 0x1e04087830f80b2 0x42c2f9479d80b2))) (q (q (w 0x1e0418780590f3a 0x1b8c2f9430f80b2 0x58436386950e5e 0x1d44187814f02b6) (w 0x2624585405980b2 0x203c342807b1066 0x4240a6883f10a2 0x3422e84810c42)) (q (w 0x26ca187c7430e92 0x1cfc56583a1068a 0x1a143a083bd0ad2 0x1fdc4ab45f38dc6) (w 0x17cc3a54695855e 0x106c18786b90d2a 0xc3e3a787430e82 0x1be4240881b1615)))) (q (q (q (w 0x17ce2b482d910ee 0x1a5622e82d90d65 0x1a54363c2d90df5 0x17ce41f80b30be6) (w 0x285234ac1e31145 0x1bdc33f830b068a 0x1c0443b87030df2 0x1b8c2b4883f05b2)) (q (w 0x1a54059830f0be6 0x15a602c80b3092a 0x22cc15c822f075d 0x14cc0ee807910d6) (w 0xc3c2f985690d8e 0x198a15cc0b300b2 0xc3e1ef82f907d2 0x1dcc03d88e5145e))) (q (q (w 0xae615c800d133e 0x2b42036c06d0815 0xae452043af877a 0x28c215cc059146a) (w 0xd7402c430f861e 0x3c414b800e8ad3 0x1b410e8035045e 0x262434242978a66)) (q (w 0x20cc4cf45f38e7e 0xae615c85c68cc7 0xae234ac6b10605 0x25ba15cc059146a) (w 0x7d413546b18466 0x1a520abc1571146 0x86a135c2fd0756 0x1a5629982330332))))) (q (q (q (q (w 0x1544029800d0bf1 0x27ac2a840539356 0xd4e1a985f88d8f 0x222c05581b90559) (w 0xd4e00683528bf3 0xa2c1e389950965 0x21dc01b88831276 0x1b8e20a82d915e2)) (q (w 0x1cbe00687d70299 0x1dce33882510dad 0x114c4ca846502b9 0x1341458363057e) (w 0x1cbc01b899f0096 0x5763a38773001a 0x1dce33882511611 0x1f64232830510fd))) (q (q (w 0x20d4026867f08a6 0x267c533836300c2 0xb6437f87730e5e 0xae402c835d02ba) (w 0x12cc198832282bb 0x24ec1e384110a62 0x1d042db80ab1106 0xd8e20a86e315e2)) (q (w 0xd8a1e3c04b133d 0xae40ae841b0846 0x171c02c8a3500b2 0x3c20aec059146a) (w 0x1cfa198c32d0662 0x21f405943639596 0x94c478835d0ce2 0xae40ae80590b8e)))) (q (q (q (w 0x22f2059c059146a 0x43c41b415d8072 0x2cc08580b30573 0x28243d68a4488cb) (w 0x12042c881950c42 0x14cc03682210916 0x1ccc39c87350242 0x12402880390b8e)) (q (w 0x1640598119009e 0x40441b44b388ca 0x5aa259c0b30966 0x52c18083ef052e) (w 0x66429887a900da 0x124027810107be 0x25b41878a4700a2 0x2adc20a88370ca6))) (q (q (w 0x16405984b30836 0x14cc473406d88ca 0x16403680b50b6e 0xddc0ab406d8166) (w 0x119402c849500da 0x2cc088815c80db 0x2262036c46500da 0x1e8a024c0510092)) (q (w 0x2dc15c41578222 0x124c03680b31202 0x15a402c8a350b8e 0x5840af867880db) (w 0x57649a806c8167 0x53c33488e9106d 0x17c2036c06d02ba 0x122c1a8415d82b6)))))))) (q (q (q (q (q (q (w 0x1d3c3a1874b0e7e 0x16451a806c852f 0x1ae40ac868480db 0xf1c4d542b98cf6) (w 0x6fc4b5430180a6 0x10421e3c21f0442 0x2445d43ef804e 0x14fc0428a3c88cb)) (q (w 0x9541ea856e8967 0x16463f782ac8ad3 0x114c1e9804d106d 0xf4e0ab8a31029a) (w 0x114e25084a30aa5 0x17c60e7885502f9 0x25c4129810f105d 0x19a644382c08ca7))) (q (q (w 0x6440c582a510e1 0x22cc0fe82408ce3 0x104202ac055043a 0x267c2088323004a) (w 0x1a9c0a986be83fb 0x7ce0f984828647 0x186a033c3a100ce 0x264230dc37106ea)) (q (w 0x11e418e467989c2 0x1d9c1cf878a863b 0x1b8e18a88fa8cf7 0x7f408c8b130821) (w 0xdd42ba846e83fb 0x26fa2bac94b0922 0x2cc326472f85ee 0x16dc25a84108c9b)))) (q (q (q (w 0x27140fe85790b3a 0x1cbc2ba861a83fb 0x186e13f846d096b 0xfbe47783ef11c9) (w 0x19a329c653106d 0x7443364067868a 0x25544eb4773849e 0xec03280ac8f03)) (q (w 0x200c1bf843f0886 0xe84241862110a2 0x1dcc15e40ad868a 0x6a45004773857e) (w 0x1d2c03386848f3b 0x6ac47740678e7e 0x1ea623c88828f47 0x1a22417c2c90649))) (q (q (w 0xaea344c53d033a 0x1e043f1810702f2 0x14f44f0410792aa 0x207c0d082868f03) (w 0x89c1fd428784a6 0x1f8e08187c0844f 0x1e3a43bc1dd02f1 0x103243ec37506da)) (q (w 0x27ba43fc3eb07e2 0x10fa443c3eb07ee 0x200c2e981e583ca 0xe7c48c862110a2) (w 0x1d3245dc34508f2 0x9d445d871f05ae 0x11e40a785b7146a 0x24341e182df005e))))) (q (q (q (q (w 0x89a45dc04508ae 0x21fc2374227899e 0x22ec16f887d08f2 0x11e43f148bb808a) (w 0xb3416f81070fc7 0x532083c0451176 0x26c2148c1470522 0xc9409848bb837e)) (q (w 0x22f651a85c68263 0x214440181e50f49 0x22f439b89190c42 0x56c394834508ae) (w 0x1cb435b84790e4a 0x1b20f2c0390e6a 0xc4e39d84670626 0xb64399805b1281))) (q (q (w 0x1a7c4f38295122e 0x1cdc1cf83130856 0x11e4392873b117a 0x1cc439481e508d6) (w 0x23620f2c1070072 0x13c0f48501079a 0x249c2d389a50faa 0x4e62db8a350272)) (q (w 0x13e4d2804f0fa9 0x41c0f287a30ca5 0x169c02788368627 0x124c2a08927152a) (w 0x4e42db82530626 0x28c209cc10703ca 0xf542b485f10976 0x16dc09c8009001a)))) (q (q (q (w 0x1cda09cc479020e 0x21fc23784b5044e 0x25042ba815b0e66 0x1cc409c845706ee) (w 0x1adc392873b0e52 0x133c02341e58072 0x1a7c4f38737052a 0x119c37184150c36)) (q (w 0x11ac2e1806d0e66 0x41c22b81e508da 0x1cec39287310272 0x10ea023c4790072) (w 0xfbc1448023155a 0x21f412988ef11ca 0x221c397857508de 0x4e608380470272))) (q (q (w 0x4e416681031349 0x11e23c8107008e 0xe4392805b0fbd 0x201420a81fc8273) (w 0x4e42498567076e 0x115c35b872f02b6 0x1cd41a287250af2 0xe402387290e5a)) (q (w 0x25cc527859c83cb 0x15e40f2846d08d6 0x11e401c8731008e 0x7941bb85c683cb) (w 0xa1c19241e588f2 0x5f402782c70596 0x27bc1ea8a5d0f46 0x207c14441fd8af2)))))) (q (q (q (q (q (w 0x94c0fe84931372 0x41c02381e514ba 0xcbc0738288808f 0x2b0c14541079096) (w 0x41e2da81070332 0x7962da86511049 0x66415782d1102d 0x7f60fd810708ea)) (q (w 0xe6403180650b71 0xc2c1a285150706 0xa1e013828a844f 0x23aa157c3450e39) (w 0x28b42d043138a46 0x7540e743998532 0x8b43ce821b041e 0x293c27443cd8a7a))) (q (q (w 0x10ee2998a0687df 0x7fc233c52f121d 0x40c4b3446d8c52 0x4ae095809a896b) (w 0x10ea25dc07f043d 0x3424b44e980f2 0x7c61cf81f0892f 0x147c56681fb0891)) (q (w 0x2bc2d044498b6a 0x1d04511841501e2 0x3d455f88a1003e 0xa2c419814d0296) (w 0x1ae401c872510e6 0x19d40a3401f8156 0x7bc0b84541829a 0xb7414b88cf0082)))) (q (q (q (w 0x22bc1de80390e96 0x266c30486150c1a 0x10639f87430e9e 0xba0b8c4b50849) (w 0x32c05581670a4e 0x107422e86a10d72 0x1c944d989dd02e2 0x1cfc1a2830b0072)) (q (w 0x94c00e804085bb 0xb340b282bd005e 0x1de435c80f50bb6 0x11f422c845d10ae) (w 0xe4392873d0e8a 0xd14277843d0616 0xdec16e839b072e 0x8d4519802e8083))) (q (q (w 0x1a8406580ab02ce 0x185c4068403083a 0xe7c3a68041087e 0xd1418580390e4a) (w 0x1062da837b05ba 0x19040e68ab3052d 0x106c2fd82bf0ea2 0x26cc28a82cd0206)) (q (w 0x1c9422e83a10d72 0x13bc1a2837b0072 0xb7622b830b087a 0xb74342804102e1) (w 0x1a4a0b8c0390e4a 0x184020814b02ce 0x185c406840300ba 0xc2c1a28171087e))))) (q (q (w 0x1060b889dd013e 0x47402e808b06f9 0x102406780db0fd6 0x185c2ea85ff101a) (w 0x105c220861d0c32 0x11d41a9405d883e 0x1d342bd838a8117 0xd7427583a110a2)) (w 0x13437986850be6 0x4243a4807b1066 0x1c2e1814d107e 0x3649b81e3001a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(6,581898920747023868092689866816),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(13,8966176081197418266670),(14,122607827943471),(15,338961451103275268533477919083600582017056),(23,12550848672),(27,1761465),(28,59),(32,32342566113845914941120576),(33,67102983830881294754070662),(34,1523894),(35,1094496220117393614),(36,589328980125787104886683426950),(39,1094478076094898315),(41,4908892835657731628581331590660230),(42,4868367625392311759419372670664843),(44,9150666050929243381894),(45,15503966383),(46,613067067232763442107132715170801010763579150991936856070),(47,12685074613),(51,579418203378344796481430872096),(54,9150621010532305518713),(56,788223404620783751),(57,129756131057852),(65,932341341542989959),(69,73148683042805687247913099),(70,136905506963666),(76,53199119357155448965939336),(78,74962256325246109491724454),(81,73450656238788712510881960),(85,1515673),(86,17780290650635751623875466738102665233),(87,134700644655253),(89,83572547919905),(93,842269348794056838),(100,851283145991241896),(101,14966702233),(102,1121528813870252237),(110,13208413754460270772294),(113,12215058456),(114,8781708627814932406441),(115,102816753819818),(116,287236849531992826346637746214),(121,1035911484024758359),(125,3357703783266283421725),(126,163425615864559321056148537350),(131,68916999808164484795957418),(138,1085494518353567920),(143,102816619602077),(144,981886983817895994),(149,547232367410423296172934414472),(151,121508719665298),(152,9187573048773214306472),(154,75264598406561664846864536),(155,8117346603139205382289),(156,15503966394),(171,120408805433478),(174,5756041752418271633441),(182,80273610948643),(185,1338782651207984607975840436797446),(186,40213893525859272070707472436092682254),(187,91819019944070),(188,94018043199622),(189,98416089710726),(190,124804368777350),(191,14499591230488700059682),(192,92918531571846),(193,95117554827398),(194,99515601338502),(201,194621209362531),(203,10846928735012546469894),(209,589330491467565092710152233102),(214,100067437764751),(215,1035923583082487942),(216,1035927981128999046),(217,487301465229079083184048208329127470645254),(224,6789199049178630791316),(226,4908912643605091533929092880982196),(231,16242262243),(237,136901479940249),(242,8228090126223656927371),(243,1053944579064430763),(244,1053937981860438154),(245,1053944578930204810),(246,12987588805061455314976),(248,4169360520860974448654),(249,27808245686013319186620430),(251,1026924631440031898),(252,1067478468093370536),(254,552178386166162933451219878055),(259,71032730812578761746538634),(261,72846562340433964538658987),(262,13651113095330339184727),(263,71939609680763667063554182),(274,1080959577744744497),(275,454635022720153215127120197213664087130129),(276,8929287092249566199872),(283,1026919682966642856),(284,1026919682631073959),(286,131953275027600),(287,1121528264047395029),(290,1378133375638200343),(300,136905507045596),(301,1089971177462849682),(302,1089973376486105234),(304,132506923532469),(306,113652751966364216383438932),(309,614091106047866530116002226376),(312,1094495120404332698),(314,16040509518),(315,133605830926517),(319,1085496718115152076),(323,109413756493959),(328,999895335013925016),(331,896341737088760128563482984490),(340,136351858475160),(341,3449203),(343,8633895931661332865078),(348,10470162465),(353,9150584977888942637208),(360,103915124400186),(365,465521978879489530049099808910),(367,1491118),(368,222105644220462),(370,131955220938833),(378,14794739153262386675778),(381,136904567341208),(383,581899224122280501407271682186),(384,4908892835656772393383698097070214),(388,101717107974310),(391,599232500440088165885855023238),(392,14698102926),(393,1121528813870227632),(398,127008090284167),(401,8043483061248158343201),(402,124806650757288),(403,8412557571358463312011),(407,8412557571359201657000),(408,905332938857717908),(409,599232499111769452597506064552),(410,1085496718114914480),(411,72846562074686396581355654),(417,2028466291749516073564784185065478),(421,1049464069583937707),(424,13355924648408021327914),(427,102815075819662),(428,128657693171867),(429,122057536135311),(430,16175161566),(432,1504253408134668358),(433,1035945575864393792),(434,981899631557959818),(436,126941195970631135958482956),(439,1071985919098724522),(441,8966144563145510060200),(443,15772401839),(444,1053959970750283865),(450,14429905074),(451,1103514961828012178),(454,1094477525197996179),(456,34759975017706602023329814),(457,1058449279075877039),(460,1121515066753458342),(466,100617193595046),(467,8781690634856899731625),(468,133603012305077),(470,986403781008244890),(471,111829881547431942942285874),(473,1076478522535829638),(476,8781690636508918890702),(477,1099010266178748588),(481,14631223386),(482,118211594543239),(483,589328374371474593181169139854),(485,132506923630768),(486,599232802376341099175820443793),(487,136905507045564),(489,569519521571817337334716096646),(496,132502896590993),(497,963872585039945786),(498,8855225365589321138288),(499,127243722573444371188432916),(503,8855486620552499224744),(505,133605831155925),(506,1080962878159519856),(509,4169432585602442068000),(514,12618090910408166268950),(517,1085463728873414798),(519,1121529913650028701),(524,391856603189739542),(531,1026940026482163865),(532,34760011924706101771370518),(539,136354006220952),(540,819754099772031030),(541,1085463729074946190),(545,12765628834750780792858),(548,1058468522676854957),(550,837768498281513018),(551,9187573048775831920855),(553,132507124932816),(559,6530935627146532716696),(560,125359158419656),(561,1058473471284658342),(562,8929224050653896237191),(563,1121528813870252208),(565,125359158263965),(566,1121528813870252205),(569,122058341286027),(571,8781677118012179726471),(579,8486321992267675230262),(582,13892796551),(583,130307833077937),(585,15705358563),(586,16242229475),(587,1071953480082743435),(589,2454431560583041301546289728946210),(597,1071985919300157646),(601,932341339932147846),(602,122058341326993),(604,589330491319973125171002572968),(605,1071953480082833543),(607,12215009423),(616,1080992019110232231),(617,8929066404873044705419),(618,1053937981860438171),(623,981868287691006039),(625,122060220588192),(626,9150666052579048014039),(627,1089998668676251814),(628,1085463729074946187),(629,1090000867967975594),(630,34155954829757059619356694),(634,2332742054721546701969483549163546),(636,1121529911972389045),(637,1040432681274458250),(638,8412544060559849750675),(640,133603213639863),(643,1062978719843737770),(644,6899884020519587233856),(646,68915671629080378624761991),(647,12987588742384930258976),(650,100949254004974105169363023),(656,8781708637711677890730),(660,71937949244090909535092874),(661,1080994218401956011),(672,999912927199969432),(675,102264380407942),(676,131957100322997),(679,129204361674891),(680,6936818045460759527558),(690,126459072635059),(694,932346290217803914),(699,112443752355270242096283730),(701,131951059410991),(705,3514715),(709,74962330121231250302075052),(711,133605830877365),(712,74960226922158432969752718),(713,1099011915781652655),(729,1099008064873668765),(732,2028466291749516060052333485178886),(733,14499438098204019736582),(734,14647012050793696149510),(735,14499591248083033849922),(736,14942159955973048975366),(737,15772475614),(738,3481969),(739,1523886),(740,9998432544218889142278),(743,3547417),(744,69823805015486530030190735),(745,12322906976431257542726),(747,14351810109017361276934),(748,16376365229),(751,14942313105852063088706),(752,80273610948675),(753,1089990971155439762),(755,1035908187906162790),(756,1089951383434608754),(757,3449209),(758,1080944184179867760),(759,16040878255),(762,184174372323360),(763,1053922586415644778),(764,1116995524341588122),(767,3481935),(768,3514703),(769,136903694672053),(770,101167351849095),(771,1103484725190959258),(773,10257078785413855985670),(775,3514711),(777,114363102445743),(778,3416411),(783,1544791853705740358),(789,71939794188743398680805580),(790,1044962122311065775),(791,32342160285471891928522766),(793,132507124932784),(794,8781492448434943377550),(795,32342566145363964701524006),(796,2941263),(797,3481959),(799,3383659),(800,3416427),(801,2974043),(803,1080966725309087856),(804,8818385942080457679023),(806,10201727009),(807,1878051628255952970),(809,8966085996559346057350),(810,3383667),(811,1117025214175502509),(812,1004403333962997902),(817,968358592078528576),(818,126455515504777),(820,8080642281020952273050),(821,100617260490887),(822,1026919683100868776),(823,999900284628238483),(824,136904567079064),(825,8781690634856295686279),(827,114363102478511),(828,1121528812863414441),(829,1080983771161509969),(830,284757342233196325944452268046),(836,1121523314097250473),(840,74961296945909645939253396),(841,83568857112640),(842,1085468127255675049),(844,684627416971264024),(855,136353804386393),(856,8892402600856377434251),(864,68915745429565822809120915),(867,6936818045462168944774),(869,113809252540462),(871,3948013102772590354446),(873,837749804301860922),(875,80273610948672),(877,133605831188693),(878,927821796849270862),(879,14362787926),(882,8966135553199758000274),(883,284757342233196325944452268058),(884,16175128798),(885,1099010266179010764),(886,103366643826845),(904,100067302817846),(905,119311374590104),(907,1058448728514674830),(917,1117010367815032890),(919,121510666248348),(944,12618662935181008764995),(953,73450656103665879947215002),(960,1121523315976298665),(962,8634058125027579388042),(966,133055739748507),(967,1062978718233223343),(978,1504264403250921542),(979,125359158403281),(980,118208037339289),(981,8670811988390866796691),(982,3383655),(983,3088753),(984,1094503917571219657),(985,8781690611216795689130),(986,1116995524207419546),(987,15436529766),(988,74962330121231250302075057),(989,127007553347719),(990,4464634531778367258656),(991,8412566578558389280906),(992,122057535996039),(993,36573843430029008950460454),(994,71939720181062681064751242),(995,14698045582),(996,12282380457),(997,113813011087535),(998,12214992912),(999,1504245711217238030),(1000,8523422685585540047020),(1001,8781442908838773792903),(1002,1094478076094898346),(1003,4908892835657731624059587538313355),(1004,3246982779828497948686),(1005,100067639132328),(1006,950362337122140307),(1007,12483674177),(1008,12987489730268840796240),(1009,968376735967191175),(1010,9003105606939157643476),(1011,1085496714558021771),(1012,122060220801225),(1013,2028466290842674116885172300431366),(1014,16375980203),(1015,833262149740863630),(1016,117112015798416),(1017,1121523864993988761),(1018,136905506832562),(1019,103914385440826),(1020,1062974870412394684),(1021,963850593868234838),(1022,614091105974070521880817033383),(1023,12215091228),(1024,3514721),(1025,3383643),(1026,3394610785512663367712),(1027,837755852756664378),(1028,810743601982406702),(1029,131396874534958),(1030,3449175),(1031,3383639),(1032,819735405792378934),(1033,2810191),(1034,127005875388591),(1035,15369715868),(1036,1117010367546597430),(1037,2892119),(1038,9187573042176412975271),(1039,1121521114201645228),(1040,136901480038553),(1041,1876156),(1043,100616455282835),(1044,842257802512646278),(1045,136905506881720),(1046,133606032556210),(1047,8375673092610127626397),(1048,122060489056398),(1049,80273946034240),(1050,78624410157102),(1051,100615112966278),(1052,102814740168794),(1053,8781708627814328426662),(1054,122057535996043),(1055,122058341474443),(1056,12214984782),(1057,6899906528621179781254),(1058,1040428282691272873),(1059,13892796558),(1060,13892968602),(1062,136905506963634),(1063,133603012305043),(1064,3383631),(1065,2892111),(1066,1094496769671741587),(1068,34760011924706101771681818),(1069,136905507012824),(1070,1089998115900416135),(1071,1040453574143393927),(1072,1044962120432017583),(1073,1040432130981970062),(1074,13208413754460270542886),(1075,783706608773414958),(1076,287236849679589296934451019855),(1077,1071959527463968907),(1078,4908922547125553426963671872061578),(1079,136905507012792),(1080,16711983288),(1081,102816686727315),(1082,1103507265045233832),(1083,842269349062525062),(1084,1071985917487980717),(1085,102816485359770),(1086,1058467422225785007),(1088,1085498367650693229),(1089,122056328036505),(1090,70730351788228314701971594),(1092,846779546565034131),(1093,102816753819802),(1094,13872496542212319518776),(1095,3416435),(1096,284758551601733291994249576486),(1097,102816283992234),(1098,9187573055373639614631),(1099,810742502202212376),(1100,589328980125787104889837568134),(1101,828762948495360138),(1102,999920078253867195),(1103,13892845703),(1104,4908892834447809662257727370649746),(1105,132506923581610),(1106,3357703778866424946714),(1107,133602945056915),(1108,14765433011),(1109,12617424989),(1110,8191345281055680061587),(1111,3481963),(1112,1071960626908471438),(1113,1071952929991499918),(1114,120409074057386),(1115,8523413698176957669511),(1116,98967724851368),(1117,9187573055373639557289),(1121,599230082477750442390086344843),(1122,72846562340430665400041676),(1123,3449191),(1124,999917328870465671),(1125,1026942225639629000),(1126,13208386729563971436582),(1127,284758853980834210783664201807),(1128,1121523863249158325),(1129,1080963428250878096),(1130,614091106047893552814687387848),(1131,122056529289351),(1132,136351858401432),(1133,101167352111273),(1134,1026942225236975816),(1135,8818597626656576594058),(1136,599234314308468964192217809034),(1137,75264487762133718606119112),(1139,1035928531555958918),(1142,999887088743751819),(1143,133603213631654),(1144,1094477526070542490),(1145,15839469781),(1146,977398780709625990),(1147,96217066496016),(1148,14966702166),(1150,3039579),(1151,136905573990569),(1152,1094498968359362743),(1153,34759975017706604842237978),(1154,9150548933144977547322),(1155,71939646596776410226475208),(1156,8781713157805590683853),(1157,8744797145060078903469),(1158,15704965226),(1160,6457126117459119439936),(1161,32342381650910976496189482),(1162,134702725243050),(1166,8781650092566124912779),(1167,846820508149126327687409426454),(1168,3394610785512663023642),(1169,4827785482884358016825210912997544),(1170,122056059527310),(1172,71939720181063231424790694),(1173,1071953480082833547),(1174,3246987288378746650656),(1175,8707705471584980131886),(1176,1949911),(1177,8781704123665549222057),(1180,846779546028318867),(1182,1585333595462172697),(1183,4827778040735130712100415426609286),(1184,12483674158),(1185,1121528813870317752),(1186,1026919682631098536),(1187,8633859902864313901102),(1188,1085498367919333552),(1190,828762948696924295),(1191,8929066404872709161106),(1192,133605830910133),(1193,3357667750069405982746),(1196,842273747645841542),(1197,12618036865563303231567),(1198,927840490828922958),(1199,129205167038618),(1200,118210050842799),(1201,1094477526137757862),(1202,6973711534709032681518),(1204,134156593627341),(1206,1089973376687325330),(1209,1121521666105204940),(1210,71939646596776410427867342),(1211,1121521666105114777),(1213,136904768413877),(1214,129207381745837),(1215,136903963140277),(1216,15973703895),(1217,8929066404873380405418),(1218,1085495069049110694),(1219,102816619479187),(1220,12322888959833657434129),(1221,846779546565255322),(1222,842273747780214938),(1223,1071952929991475335),(1225,1121523315305275561),(1228,10738581531),(1229,103367400792108542938767439),(1231,14429667470),(1232,7969898751338826858641),(1233,1121530462130856089),(1234,1094478076094898330),(1235,1121529911972421813),(1236,1914087023150121030),(1237,120409141239978),(1238,71939757146615020061540506),(1239,134156593365165),(1241,26599578134329822517215302),(1242,1585329197415637009),(1243,4169450597799847788561),(1244,1094503914618151085),(1245,96217066496033),(1246,1974479),(1248,999912927065686062),(1251,134156593750204),(1252,40213812376413816909377341111314006216),(1253,15973671119),(1254,1121523315305160857),(1256,16711983320),(1257,4169432583401338306577),(1258,12618090910408166268998),(1260,34760011924705551143452694),(1261,136903694680245),(1263,2974031),(1265,963865983741968409),(1266,129207784300717),(1267,102264782405665),(1268,6973711533054328791094),(1270,819741454247182390),(1271,1099011913835569335),(1272,1058448728716075162),(1273,1071984816164249742),(1274,102816485294234),(1275,8486344547653704114310),(1277,3357703783264471457818),(1278,1094478076094660755),(1281,1058449279075868826),(1282,1094503917571219669),(1285,981904030141407378),(1287,8892402596457726746766),(1289,4827792908710909820250141418963082),(1291,16107552880),(1293,8929061901823173083271),(1294,842274297670393994),(1295,299615645461891774238419107865),(1296,122057535987857),(1297,34759975017706602023329818),(1298,36574249208860685067616282),(1299,15772377263),(1300,103366643761299),(1301,9187311815254539993232),(1306,16175055023),(1307,1022413334090399886),(1308,120407731691654),(1309,127005942538415),(1310,8781438389294415822982),(1311,118210050777227),(1313,8781690629910171271334),(1316,1098998170074448028),(1317,604188189753717385469403299995),(1318,999899733731573907),(1320,1071983720074961031),(1321,614090803816416128956676489358),(1322,1612413468081176614),(1323,8929296117045101379750),(1324,9187564047074940698790),(1325,103366643572779),(1327,12322888959833724805134),(1328,12282380441),(1329,13577312602188029493265),(1330,1121530463204548777),(1332,927837190414278702),(1333,16644513965),(1334,122057536045191),(1335,71939498793112749145948328),(1337,1040455773703315625),(1339,9187573052624927580329),(1340,1094503367748239538),(1341,4827783005190447963240506927964294),(1342,15839232093),(1343,103366643761291),(1344,14899331099),(1345,792729753094504463),(1346,13577312602188029632529),(1347,8781496958631842013357),(1348,15839207605),(1349,122056059527303),(1350,1117025764334076084),(1351,98967590600768),(1353,100615113023631),(1354,100617260753031),(1355,96217066496064),(1356,1085464278964977830),(1357,552177477036467662896035405838),(1358,589330189051624733917454647434),(1359,99517547561103),(1360,1117020813109133464),(1361,1085463729074913426),(1362,6899884020519520125071),(1363,103366643851411),(1364,103366643802251),(1365,122603667398720),(1367,968389381021966478),(1368,129204361453607),(1369,136905506914492),(1371,14362820694),(1372,1085469777194246313),(1373,102815545647238),(1374,3948013102772590428177),(1375,102814740168768),(1376,102816283992218),(1377,1071958427885191337),(1378,127004801458240),(1379,36574175471417386980343833),(1381,1035945567341568064),(1382,1071985917487882413),(1385,927820692370874383),(1386,75264487744095128357609640),(1387,9187559541273404022956),(1389,136901480013993),(1390,995415378779332754),(1391,103916131229862),(1392,8892402629994106716329),(1393,6973711533059362496566),(1395,130304678666394),(1396,8006301309188945739802),(1397,1121528813870096557),(1398,9187577548526832779416),(1399,8781492448434943303822),(1400,11678187544),(1401,8781474434036165386382),(1403,136903694655641),(1404,9187573047676253159636),(1405,14966014030),(1406,71335294353921087464898728),(1410,6789217058629136621704),(1411,136351119515735),(1412,95667310641286),(1413,6937183316949163745137512682283054),(1416,8117382631936224346265),(1418,1071985915810127947),(1421,103908144267292),(1425,851283145991192640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872409 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bcc2a781fd10d5 0xafc00685b5003a 0x2a5c31a400d83c6 0x1bcc0ef87ab020e) (w 0x27e3a385b5003a 0x107435080ab0c09 0x1bc56586850fb2 0xff4128817b1066)) (q (w 0x19ac47340db80c2 0x36c16081df0213 0x170c0a68147029e 0x1d3a006c00d013e) (w 0x248451183b713de 0x22e420e815504e6 0xa3405581b90d42 0xadc1c287410512))) (q (q (w 0x117407a81df03b2 0x44c3a181030d72 0x6e40d280c881b7 0xaec144828d01ce) (w 0x7c310850e8193 0x1d44350880306ba 0xef4512841d0882 0x324129874f1446)) (q (w 0x1ae422e8abf01ea 0x36c08987430206 0x56446b86848193 0x140445040db829e) (w 0x138c01b811d8516 0x36c08580c90e82 0x32655f81030d72 0x50437981a50e2d)))) (q (q (q (w 0x32655f80c9003a 0x1761de805d10b1 0x120a0aac0d902d5 0x188439f814f0742) (w 0x1d3c1de84411006 0x5663a180f50e82 0x5c6350841d1445 0x1d3c0ac868502ce)) (q (w 0x1d0c3a080f5029e 0x34c064870c82b3 0xd0c1a284190e96 0x1d0c20e8921114a) (w 0x53c36a87450226 0x5407a80390e4a 0x34c0b386a081a7 0x7f6036875081a7))) (q (q (w 0x1c9415d82c71645 0x23f422242dd8072 0xef402043438ac2 0x104103874a86a7) (w 0xe4392843d077a 0x22cc007437d8e7e 0x18221c5c1dd0c6a 0x7d445c439b8c9e)) (q (w 0x26940d381a100be 0x118a20bc8ef11e2 0xdec36b886d004a 0x71c4c388330fae) (w 0x1f444458a8f0342 0x53420b83fd0e8e 0xe4392811308ea 0x2042e1886c8833))))) (q (q (q (q (w 0x44c23a80070012 0x9443eb817a883f 0x5ee02981f50582 0xff420b8419083e) (w 0x1c940898475029a 0x11d40bd44198072 0x257c436417b8226 0x5ec00380090102)) (q (w 0x44c23a814d07fa 0x21b20bdc0390e4a 0x1c0a68081001a 0x11d401c87250226) (w 0x1b5a20fc3fd0012 0xa7414444258fae 0x94402f8a8f03fa 0x5ec20f8053084a))) (q (q (w 0x44c23a814d07fa 0x14e20c80390e4a 0x23bc47882110211 0x53420c805304a6) (w 0xe4392811308ea 0xb7c1ad82c080a7 0x44c23a814d00a6 0x141a02fc0390e4a)) (q (w 0x22140ef8a030b52 0x95c05c8495115a 0x53403c84bf00be 0x14c16f884908ea) (w 0x17e01c87250226 0xd040bdc3a103e5 0x2e4456845508ae 0x51c0a7806113e2)))) (q (q (q (w 0x1d43428841097e 0x11d40a6805305be 0x1d0c01c87250226 0x73c108820e83e7) (w 0x221405c83d70582 0x212402f853d03e6 0xb7c25f807f00f2 0x11d4089814d00a6)) (q (w 0xff401c87250e86 0x214431087e080a7 0x14c21e83fd06fe 0x17e1a081470742) (w 0x111430c85ff0f9d 0x14c1de805f01ea 0x74170405f8682 0x116c01785df04fa))) (q (q (w 0x188421f87e108b2 0x17ec42883070c2a 0x2aac1d087cf1366 0x1d141a0805f03e7) (w 0xff401c87250e7a 0x17e02983bd087a 0x1c9439e874503e5 0x14c21e83fd0072)) (q (w 0x3d43f0814683e7 0x214430a8621088a 0x10f41fe837f0bf6 0xe8402983bd03e6) (w 0x297c409899a83e7 0xbc064814684fb 0x1a82170c0390e4a 0x1ae43f58883019e)))))) (q (q (q (q (q (w 0x1b543a2845d08b2 0x14c1a2874b0192 0x157a1adc0390e4a 0x22342b985e5048a) (w 0xd1c01c87eb0b82 0x1c341ad8440848b 0x101412280d5014e 0xc1c186880f0bd6)) (q (w 0x1f843ec86210c4a 0x1d1420d82e1029e 0x10f41fe873d0daa 0x14c1a2874b077a) (w 0x223c30a81f30742 0x1c94064809e814f 0x9a417f409f8072 0x2b9c28b88b300aa))) (q (q (w 0x4fc09e82c1057e 0xb7c01781df0f1e 0x10f405385b5013e 0x1d2c02f808906f6) (w 0x1c9402981f3068a 0x1f8401740558072 0xe4392809f00bf 0x29e029843d07fa)) (q (w 0xff401c805f0e49 0x1f8202fc053087a 0x356029843d07fa 0x118c05582671541) (w 0x43c56284fb051a 0x17c06a81470216 0xe041828363014e 0xe8402a86230bf6)))) (q (q (q (w 0x1c940f983450e96 0x163402983fd0072 0x235c55f405586f6 0x17e01c8725028e) (w 0xd8c053c1a70995 0x1d44cc40d5860a 0xd1437980d51206 0x27c3a581cf003a)) (q (w 0xff402f85b51556 0x17e1bd855b00a6 0x17ac4ea83070489 0x1884312880f0caa) (w 0x3dc06888050902 0x1ae41c88a2308ba 0x59c0b286a10836 0x1cf436a8745029e))) (q (q (w 0xba04fc053077a 0xe4392809f00be 0x1d2c05d854e80bf 0x12541a9837d000e) (w 0x14c01c87250e92 0x2ea04fc37b0ab6 0xff410740d58352 0x2aac1d089b283e7)) (q (w 0xd1426583050b6e 0x35438b874b039e 0x2b4c379809f0a7a 0x17c342805500c2) (w 0x156c01c872506f6 0x1e1202ac053077a 0x21406a831b0e2e 0x27ea122c47b107e))))) (q (q (q (q (w 0x1ae40a782698836 0x21407a81030296 0xef401c87251092 0x1ae2170c47b00a6) (w 0x53c07a810304d2 0x1c94040889f029a 0x9a623d80530072 0x684055888b0559)) (q (w 0x20cc12889870512 0x9a455f81fd029a 0x1cfc23d82e105be 0xe4392858d00aa) (w 0x5aa02ac053077a 0x94414480ab1086 0x20cc040807b00ee 0xe43928147029a))) (q (q (w 0xdec16f86f3003a 0x2b1418d8a5680ef 0x14ec03b8abf0192 0xb7c2ad80390e4a) (w 0x2ac06d817080f7 0x2afc08184fb0d72 0x1c9407a810b021e 0x24820b8c0530072)) (q (w 0xd1c1ad80cf01fa 0x2144407837f080a 0x12143ec8621060e 0x5ac1d0841d0236) (w 0x1bc05586850d42 0x1cf436a80150c0a 0x53c02983bd0072 0x11cc043426980c2)))) (q (q (q (w 0xe439284b51106 0xb7c379801d029a 0xd142e1874a85c3 0x53c350841d100a) (w 0xb7c379801d028e 0xbfe02986b908ba 0x76402685351359 0x59c3e8808700ce)) (q (w 0x1ae422e82ff0156 0x5340a7826905c2 0x1ec39f8171028e 0xef401c87250e8e) (w 0xb7c379801d00a6 0xd4c006874a80cf 0xe439280770e7e 0x19c3a482df00a6))) (q (q (w 0x10400f8692801b 0x1ae43a580db1446 0x3d455f81030192 0x740338749001a) (w 0xe439286f305be 0x3602983bd0ab6 0x80c29e809f1015 0xa3415b822080cf)) (q (w 0x56406a802f00ef 0x10f41fe837b013e 0x40c35c855b00a6 0x1c940858a9700ce) (w 0x23343a540678072 0x1c344ec87170502 0x7c18280270682 0xe5435086130cee))))))) (q (q (q (q (q (q (w 0x1d245118483083a 0x11ec44f8245029e 0x18ec31080670e7e 0x117422086191006) (w 0x2afc0818a970d72 0xe439280f50216 0x14c1de855b087a 0x1e41be401f801a)) (q (w 0x14c3a48495013e 0x28a2033c73f0ab6 0x1d2c36786b90fee 0x1c9410782070422) (w 0x14c21e83fd0072 0x1fc54b80610a7a 0x1cfc03a868500f2 0xbc09f85c280f7))) (q (q (w 0x2a5c03d81cf0f56 0x19c2ad80390e4a 0x1ee006801f1092 0x73c3c0897f151d) (w 0x1ec06a87170c6a 0x7c42480670a7a 0x156c01c8725001a 0x105a006c0550ea2)) (q (w 0x23bc1298109158a 0x15601c872505be 0x2b1406484930dc9 0x740a6810b010f) (w 0xb7c12988ef00aa 0x14c21e83fd0de6 0x2ea04fc0390e4a 0x42647780db834a)))) (q (q (q (w 0x188410387ad14a9 0xe8455e84830e96 0x1ae422e80d30d0a 0xe439280f50206) (w 0x53c1bd8053087a 0x27c42494171800e 0x22c41b9824f04ee 0x5c40a687730b6a)) (q (w 0x2ec3a48acb0336 0xff43a3819501aa 0xe43928109005e 0x1b941588ab282e3) (w 0x14c21e83fd0926 0x88401c87250e2e 0x27c0b8814d0b6a 0x1dca13bc00d0e9e))) (q (q (w 0xa0637287810562 0x6fc2d1841503d9 0x7b64f982330462 0x15f44458a0b0b41) (w 0x20040f68373134e 0xa0424483510c8a 0x18d411081cd04ee 0x1d1c0a685b5043e)) (q (w 0x53c029843d07fa 0x1c5c3a58109005e 0x1d3c1bd809f02e2 0x7b601c8725001a) (w 0x9de55e80d30d09 0x3d408186b908ba 0xbc029800903da 0x5c438b874b0212))))) (q (q (q (q (w 0x1c94006874f013e 0x64c1a842818072 0x214431f86310a2a 0x19401d86210b82) (w 0x2b43178483157a 0x2c6a01dc3a10072 0x1422032c03908ba 0x19401d86850462)) (q (w 0xe344fe821f039a 0x7b42da80a504ae 0x1d2c1408abf029a 0xbc0a781710e2e) (w 0x1c9439e86d50212 0x1d3c04f80530072 0x19401d4193801a 0x1d2c477802f029e))) (q (q (w 0x27f44f881cd0422 0x2940858257071a 0x64c03a8a970d0a 0xe4392873d0daa) (w 0x343a7809f00a6 0x2afc0d281e8813f 0xab444580e7021e 0x23bc14488d90372)) (q (w 0x29601c872504a6 0x51c4778023157d 0xe4392802f0296 0x1c940b887168327) (w 0x4ec1c641ed8072 0xb7c0ef81ed097e 0x17e20f6c0390e4a 0x94c47782890192)))) (q (q (q (w 0xba140c0390e4a 0xe4392828103da 0x12fc108838c8503 0xb7c01c872502e2) (w 0x27f4032862e82e3 0x18403a84bf0d0a 0xb7c0a780390e4a 0x159c136837285c3)) (q (w 0x1a1424482310ade 0xefc31f803b06a2 0x12044028621076e 0x1d3c39e86d50e8e) (w 0x1d3201dc053068a 0x8cc2888685136e 0x1ae43b985b102ca 0x88c01d845d00ca))) (q (q (w 0x88431a821f039a 0x5c4170814d0b6a 0xe439280530e8e 0xa043a587510836) (w 0x53c006874f013e 0x229435c426d85be 0xe439280f50206 0xa2405580a485ff)) (q (w 0x29601c872504a6 0xbc136814f05fd 0xa043a58345014a 0x1c9404f87510836) (w 0x343a780530072 0x20c15b86e4813f 0xff45098493004e 0x64c09d810f0216)))))) (q (q (q (q (q (w 0x9d4006874f08f6 0x27c39f82df048a 0x1c94029843d157e 0xe544a940a58072) (w 0x1f2c30982458682 0xb7c0528717004e 0x2afc07a814f00a6 0x1cfc23d81930276)) (q (w 0x1ae4006874f013e 0x29601c87250206 0x294129808711dd 0x14c21e83fd0216) (w 0x343a780390e4a 0x212402a814c810f 0x27c39f847b010e 0x2a3a006c00d0e9e))) (q (q (w 0xa240fa826f0372 0x23bc47889a500ab 0x21e01c872504a6 0x1c9416080550579) (w 0xd4c39f40558072 0x13ec36b8749091a 0x1c940ec81d70e96 0x21c3a780530072)) (q (w 0x12c00e814c813f 0x14340cc85510de6 0x1d1c158809f065e 0xa0c01c872504a2) (w 0x16a4114409f80aa 0x534419804d0082 0x1d2437986d7003a 0x340d08199033e)))) (q (q (q (w 0x14c043874f077a 0x29601c8725057e 0x2940c9c2cb065d 0x154128809f057e) (w 0x15601c87250e8e 0xe439287470325 0x1d4402f816a813f 0x34096809f053a)) (q (w 0x1b5a04fc0ab0e9e 0x27c15f804b04d2 0x1d3c0a3814d1066 0xe43928987010e) (w 0x21e02a828b051a 0x743798a97078d 0xa3413380870b6a 0x1d1c02a89870516))) (q (q (w 0x201200ec0390e4a 0x1c5c555874b068a 0x115c03f81a9029a 0x1c94017814f001a) (w 0x14c1de873f0072 0x7416f884900ce 0x1c5c0e781f280ab 0x14f401c87250176)) (q (w 0xb7c424874f00ce 0x115c3174087803a 0x1c94017814f001a 0x17c34280530072) (w 0x7416f88490e7e 0xd542d4878e813f 0x29643e84d31406 0x21c030809f0e96))))) (q (q (q (q (w 0x34029843d00aa 0x21243a780390e4a 0x29202ac01d05be 0x1c940068053087a) (w 0x7416f88490072 0x135c3d2874c813f 0x6a426584c3060a 0x29629e88490e7e)) (q (w 0x17fc052807b010d 0x73c1a2843f0c32 0x1543a8809f0e96 0x14c3a783bd00ce) (w 0x212439f800d08ae 0x14a02ac01d05be 0x212439f802f05c2 0x1c9402a801d05be))) (q (q (w 0x73401d407b8072 0x16d410f86350442 0x106c0b882e1029a 0x3422b80530ea2) (w 0x212439f802f029e 0x1542ad801d05be 0x20aa043c0390e4a 0x105420e86a10156)) (q (w 0x87c11081cd0076 0x5342da863502e2 0x3422b808700f6 0x212439f802f029e) (w 0x1542ad801d05be 0x1d2a01dc0390e4a 0x1cfc02a803b03da 0x7416f802f1092)))) (q (q (q (w 0xed200ec0390e4a 0x184c54789af012e 0x15fc39f824f0566 0x1cbc23781ed05ba) (w 0x22cc10e802f004e 0x21f429c81090e2e 0x14c21e8a9703be 0x40c55f810b001a)) (q (w 0xee01c8725003a 0x1c9401d80c905bd 0x124a01dc01d0072 0x94c47786e5158a) (w 0x42c029843d07fa 0xec01c8725003a 0x14541ce822680ab 0x10430c86850bfe))) (q (q (w 0x1e1439f844301a6 0x1d1456280270e92 0x115c029843d0daa 0x2afc08780f5001a) (w 0x1d2c00e81030d72 0x15401782df0076 0x1fe2020c0390e4a 0x20c10f848f056a)) (q (w 0x1cfc13a8a9d071e 0x43c029843d0e8e 0x3401d8359157e 0x4f408584bf05be) (w 0xe43928055005e 0xbc13b8041003a 0x14c01d874b00aa 0x2afc07a800d08ae)))))))) (q (q (q (q (q (q (q (w 0x1c9400e81030d72 0x15ec531403b8072 0x14bc26686f30e9a 0xc1426584c70a7a) (w 0x15840a8848900ba 0xa3405582430d42 0x1b543a28ac509f6 0x171400a810f0216)) (q (w 0x110430b82ab0c32 0xbc07a874f077a 0x115c55f837b02b2 0x7408186b9001a) (w 0xec1fe8053087a 0x10634280390e4a 0x1d2403389890de5 0x18642ff86850082))) (q (q (w 0xec3a783bd0882 0x3422b801d01ea 0x1d42020c37b00a6 0x74020805f003e) (w 0x1d42020c03b0e9e 0x115c029801f144a 0xec3a780f5001a 0x10439f889f029e)) (q (w 0xe4392801d157e 0x184c08e82de801b 0xc64085803708f2 0x42c23c811c803b) (w 0x11e4271802e803f 0x10441db8ae88077 0x7f2020c0271192 0xc9c0d081bd0fe6)))) (q (q (q (w 0x2a4c1bd804308e6 0x22840a686630c0a 0x258443982530516 0xec01b84790e8e) (w 0xe4392800d0e82 0x81c1a2874a8087 0x20fc1a084550e86 0x2e402d84951092)) (q (w 0x12fc12b82df1082 0x343a08479029a 0x14e01c87250086 0x81c0328a5b052d) (w 0x17ec44e86410e86 0x14c0bd837f08ae 0xe8402d8749092a 0x1d412b80b90d0a))) (q (q (w 0x212403084bf1082 0x20fc01d814f029a 0x1d0423c804305be 0x14e01c8725001a) (w 0x254c342839f1221 0xb7c0a78345157a 0xec09d80f50086 0x1ae415b800d0e82)) (q (w 0x14c08987430206 0x232202ac0390e4a 0x81c38b8ac50aca 0x20fc1bd80550e96) (w 0x2afc23c804305be 0xec029813b0226 0xe4392800d0e82 0x17612287ca80ab))))) (q (q (q (q (w 0x15439f8319003a 0x40c08986b90e86 0xb7c02980f5157e 0x1d0401d814f0086) (w 0x10e01c8725001a 0x7435c805d0e85 0x2afc08181130632 0x1c9401d814f01ea)) (q (w 0x10c1c282df0072 0x21040a6800d0e82 0x10c1c284790e7e 0xaf200ec00d0e82) (w 0x1cf436a80ad00ca 0x27c43a5801d029e 0x46c021838505be 0x1d0401d81650d0a))) (q (q (w 0x14e01c8725001a 0x18403a86cf0d09 0x1ae44f8874b003a 0xb7c334874300a6) (w 0x343a08043070a 0x11e40a680390e4a 0xa5a029c00d0e82 0x2bbc0e6821f103a)) (q (w 0x14cc1f082350ea2 0xc743a6893d0e92 0xe7c45786210d42 0x18644018925082a) (w 0x110c34282ff12a6 0x11e42778abd068a 0xe1416f814f006e 0x3d400e837b0086)))) (q (q (q (w 0x1d0401d813b157e 0x40c35c845d001a 0x1c9402981130e86 0x10438b401d8072) (w 0x1d0c22e801d0e96 0x40c089813b0d72 0xb7c02980f5157e 0xec0a78043070a)) (q (w 0x1c94006874108f2 0x6ac146400d8072 0x13845328558803b 0x183c4ea403b8b6a) (w 0x10e1de84448083 0xf72029c26f0b5d 0xdb41aa40558f8e 0x3c005893e80bb))) (q (q (w 0x1c03e8a7a801f 0x110a02fc1e703d6 0x2a02032c6450b06 0x19e33e86e700c2) (w 0x1ee2c289c907b1 0x1f627986430881 0xc9a043c2d90ded 0xef4204409f821e)) (q (w 0x14141b5862a814b 0x14cc1178a86815b 0xe439482cb010e 0x1cfc33c860312ba) (w 0xcac2604087937a 0x14402e40c9920e 0x16d4566897d12be 0x17444f984c281a7)))))) (q (q (q (q (q (w 0x168a04ec5b5013a 0xd341d6410989a2 0x4ee03a8142823b 0x5462cd8273054d) (w 0x56626c852f0ab1 0x2342099c0c30265 0x94190417184de 0x20ac4bb8aec82f7)) (q (w 0x75e05c825a8327 0x8820f5c39f0909 0x63456b41ed81aa 0x7f62a684c283e7) (w 0x87c262832b02f5 0x14cc26c819d02b2 0x89e06a821e82f7 0x39c445851709a9))) (q (q (w 0x2dc1ed42299512 0x29ba122c3eb0896 0x1c2a127c2c9058a 0x1012134c039005e) (w 0x9b620e84851036 0x6c611088b30361 0x11fa13ac9ed028d 0x100a13bc51510a6)) (q (w 0x14f402c42818b72 0x69402c42978b6a 0x1b1a02cca3b0516 0xfd2153c1a50c8e) (w 0x66415382c70596 0xfd216ec28b054f 0x9bc10d8ac303f6 0xb842da883e85c3)))) (q (q (q (w 0xa9c0ee82dd1552 0xb864c383e485bb 0xfd40fd81f50432 0xbfe13782dd054e) (w 0xb7415382e10fdd 0x19e1a2806685c3 0xbfc17082b10f7d 0xb7450e82dd0f22)) (q (w 0xd14245834285c3 0x1dbc3cd80f50f3e 0x20c431814d0e2e 0x90c12885ed00fe) (w 0x26ac3c583bd05ba 0x1e844b0877f05c2 0x263a170c2a711de 0x94417085ed0b6a))) (q (q (w 0xb8616e82a7051a 0x17b4123807f078d 0x16d41458987051a 0xbfe16e82a70f22) (w 0x94415b87c10bd9 0xb8414682ff05ba 0x294443142a7854e 0x15242c542dd8a7a)) (q (w 0x27541de839a85c3 0xc6e05a845485ff 0x4a18ec2331089 0xf1c0ee807f130e) (w 0x1a3c2da88db1586 0x2682009c1990312 0x6dc38b416982d2 0xc860ef8539043a))))) (q (q (q (q (w 0xc9e1668103057d 0x246078809101dd 0x29fa195c2cd0dd9 0x31c524434383c6) (w 0x48c09540af815e 0x48e117866c818f 0x4ae12386951532 0x1db43b583af0ec9)) (q (w 0x2921a9c7670ee2 0x14bc52c40a58616 0xd6e16c800c86b3 0x22721b1caf113c6) (w 0xfb41ef436b88ea 0x21c414f82fa86db 0x26044e5804686e7 0x111c3f2437d8b6a))) (q (q (w 0xe021c7c6db0ace 0x222c4a243918746 0xa641d4439b8372 0x1c5288528873b) (w 0xea60d3853d041e 0x321d6c0d50e2d 0x288c35943b585ae 0xe437880f50206)) (q (w 0xaf412889c0877f 0x1bea1edc47b07af 0x57c1ed8113077e 0xdc34d83630df2) (w 0x3401c86f10156 0x1c144da867e87b7 0x200c04381670c42 0x110420a8b0706c6)))) (q (q (q (w 0x7c37c83bd077e 0x1acc44f815b08ba 0x42c08186fb1612 0x1bc407a8113021e) (w 0x7e37b800d0072 0x1bc423d83db07ae 0x21e37b87070072 0x21ca1ebc47b0a81)) (q (w 0x11ec0a686cb0156 0xe437882cd07ae 0x1be41b183be87af 0x7c37d83850156) (w 0x56c1eb81130566 0x3404382cd0d66 0x1c1c37b80390de2 0x1b2c20b89f6803f))) (q (q (w 0x1bc437b88470102 0x1f52040c01f0072 0x124c4b285370346 0xa240d58027033e) (w 0x1b9443386cb11de 0x204089810f0216 0x1bc400f8253070a 0x1bbc37b847b0072)) (q (w 0x2061ad801f876a 0x21e04083b50e21 0x12206dc0db0e2d 0x2ac51d856d000e) (w 0x12623d88490a7e 0x1f120d1c5170e6d 0x3fc51e81a506ee 0x14fc024816b0202))))))) (q (q (q (q (q (q (w 0x11ec042814b1092 0x10b41d580588093 0x11041db840d084e 0xe5424186211006) (w 0x2474396812102d6 0x11dc2b681570202 0xe43988049006e 0x53c42480f50a7e)) (q (w 0x12623d80850296 0x20c05582b71299 0x40c51e816b034a 0x52c024883f0216) (w 0x21423d80871092 0x2472024c0810a7e 0x16629f8497012e 0x2d4452838507c5))) (q (q (w 0x5dc51c86b70e5a 0x3d401c81a50176 0xeae4138a3c8107 0x53c1a080830519) (w 0x214424847b0296 0x17c1a6811887af 0x17c15b83d680bf 0x20c1d580090442)) (q (w 0x21240a5814f0682 0xc6423d80850a7e 0xd04041853f0756 0x212423d814b029e) (w 0x2d451e405f810a 0x184c02f87bb102a 0x14fc11680970cee 0x52c02c81651442)))) (q (q (q (w 0x17e23d8849010a 0x2d41a083851131 0x69c0d281770106 0x59402c805f043e) (w 0x2124510814b029e 0x11ec042853f0092 0x1f2024c0870102 0x16bc54484570a22)) (q (w 0xf1c3b582730916 0x1dc44a68815077a 0x23bc0e682b7056a 0x1d9c51e81a50442) (w 0x1da407a81130216 0x36c3b689610eca 0x20404380390e52 0x222c4ae40598092))) (q (q (w 0x53432c8635143a 0x1ca4043808100b2 0x20202cc0390092 0x12401c8729154a) (w 0x1b740858251051a 0x124394805900fe 0x16604380810072 0x1fc10b89870db9)) (q (w 0x7fc53e844080bf 0x1fbc32e895d0b06 0xacc1de835305b6 0x1dc412182b7048e) (w 0x1b740d288ef051a 0x3d4089810b0ece 0x14f450e805f029a 0x1d9402c85b50a72))))) (q (q (q (q (w 0x20401c872912c2 0x41a02cc049010e 0x20fc0ee80bb03ca 0x80c02c8007106a) (w 0x1ca43b480870102 0x2152024c0390092 0xc944164059862e 0x94c47881f50736)) (q (w 0xa344d2826f0372 0x260a02fc2530512 0x106c240407d831a 0x20e08987c08103) (w 0x21e0cf829d0515 0x1ac204bc4a303f1 0xdf41c741198a66 0x7964b28940833f))) (q (q (w 0x27da0fcc47909c5 0x74c27441ff8012 0xb6e55e8048842f 0x22a18bc7d90091) (w 0x1541ec408b8226 0x34e22480d280ab 0x235214bc533052d 0x24bc4a0431988a6)) (q (w 0x3a60748048869b 0x1221a9c8690091 0x634114437d89da 0xe3e54d80488453) (w 0x22821cdc4f50091 0x11c41e943ab88f2 0x9ae298826a87a7 0xe2a180c10f0601)))) (q (q (q (w 0x8cc0bd438b821e 0x1ee2cb807a82f7 0xf5e0ef85390439 0x2312036c58d00d9) (w 0xa6456a43d98a5a 0x45e08b88c287b7 0xc021d5c10b0755 0x1e41c5430188ea)) (q (w 0x1ee2bc807a8717 0xc921eec4dd0925 0xf3a1f2c2cb058e 0xf9418185af06ea) (w 0xdd62bc84dd09b6 0x128c3ca80470b55 0x16d425c43ed894a 0x105e454866c880b))) (q (q (w 0x8bc2ab83650a15 0x106628d81d50fce 0x2b42ab834b0aa5 0xd2e1ec836f0a32) (w 0xdbe34f82950e75 0x95e1ea82570add 0x8820dbc1b70749 0xe962da87c503a6)) (q (w 0x806559820104b1 0x96611885b50fa5 0x1a5414584ff15c1 0x107e11985b50332) (w 0x10961a889df0705 0x48a029c27300a5 0x18e443241238466 0x90c40a44278702)))))) (q (q (q (q (q (w 0x156c24484950ac2 0x110e0b28682885b 0xf3e28f8879079d 0xa219ec33d01e1) (w 0x59c076402980fe 0x206c4ad40ed8056 0x7a43ea416783d6 0x16453c4447809e)) (q (w 0x16623c825507aa 0xf56185848b01b9 0x23fa02ec04d00b9 0x112e09884498af2) (w 0x174c00c85c900d1 0x3dc310885106fe 0xd144a9848301f2 0xd7c1b384f08033))) (q (q (w 0x2744137813081ef 0x3e6559882b0892 0x4c634b815b0d41 0xd7e39a848b0e65) (w 0x3e21b3c4870e39 0x24241ec40f98402 0x64a1bfc52d0a2e 0x1ec418141938af2)) (q (w 0x1bc0a243d9940a 0x11561bd804888a7 0x1e0c3c9820d0eed 0x5ca106c49d0932) (w 0x100a054c2630152 0x71c19744638836 0x11c6250828b051a 0x17a239c0091435)))) (q (q (q (w 0x94c48086e5016e 0x11f60c488d288ef 0x294a243c51b09d5 0x532246ca510352) (w 0x1de03f81a500ee 0xd6611c832506b1 0x2172053c53d014d 0x14f40d3820f00ee)) (q (w 0x2514125881480ef 0xea414382dd074e 0x14f4024837b041e 0x18b425080a7034e) (w 0x126601b8a3a891f 0xb744f98267046d 0x174445b801d050e 0x126403b84a1041e))) (q (q (w 0x14f40d380a70c5a 0x7b200ec04906f6 0x14f40ef8377027e 0x760e7801c814f) (w 0x7b60be807f0f89 0x3f2143c491091d 0x248406780d1068e 0x3461de8429100a)) (q (w 0x1bd4024803906c6 0xd6c37c869b0d92 0x16d405d822081fb 0xb760ee8079000e) (w 0xab2068c41d01a1 0x196405583c705f6 0x240d2807f1136 0x201217dc5b512c2))))) (q (q (q (q (w 0x69455d4347883a 0xb7441e4429851a 0x17c38342dd821e 0x123e2e3835b05be) (w 0x7fc1878465133d 0x1241bd86f911f2 0x156c2e3835b05be 0x262c17d4465891e)) (q (w 0x1c843638007029a 0xbea247c74f05ae 0x1c0d2814d15be 0x2ec4c385e88933) (w 0x664146449d85ba 0xd6c16b87070e42 0x7d443d89450e9e 0x1ce43ca82bd0582))) (q (q (w 0x1fc24744b58072 0xb5c38387210d8e 0xe439c874f06b6 0x12d401c87390562) (w 0x1fc03c85e88973 0x130424c849c8983 0xb5c383872104a2 0x12e415f874f06b6)) (q (w 0x126625a80390e72 0x76c043845f0015 0x36c0a582190f72 0x130412381a505f6) (w 0x43c38387210bd2 0x1d3c1ad82d70206 0x1e5405a82b70566 0x12642a180390e72)))) (q (q (q (w 0x1c1c2148720810f 0x1ce43a7835b05ae 0x21c0edc4990072 0x19622b8064810f) (w 0x1c1c39081a50255 0x17a43a7835b05ae 0x1e54087810b056e 0x21c3d080390e72)) (q (w 0xac410e412b83b6 0x91c2608123091e 0xe439c879504a2 0x1e84299812b03b6) (w 0xb5c3a74087810e 0x1c1a043c0870e42 0x283a043c08706b6 0x283c0b541238a66))) (q (q (w 0x61c0de89288257 0xcbc56d858a83b7 0xac61dd82bb122a 0x82a16bc45700a5) (w 0x16d40bd831d09b2 0x73c10289848417 0x322102ca03057e 0x82a18ec46d09ae)) (q (w 0x69c036420b8466 0x40c501445f834a 0x93443d448f858a 0xbdc29183188933) (w 0xfdc1f5856a8633 0x40c01c89e687d7 0x1d40a781430262 0x11fa059caf10166))))))))) (q (q (q (q (q (q (q (q (w 0x1a82098c45b072e 0x15cc1f343978166 0x33c20087eb0182 0x21d2186c30d060e) (w 0x160404343e7894a 0x10062ad8a8c87ef 0x53223fc7f5010d 0x1d4188449d8b6a)) (q (w 0x221405c88b48623 0x45c43644b588ea 0xe361c680868973 0x16d4118822d001d) (w 0x13162da87b28983 0x9721e8c3d1010d 0x92c043425d8ab6 0x131e2b580868497))) (q (q (w 0x73a248c491010d 0x156c12d41cf8ab6 0xf7e2ad83de84b7 0x21a268c579010d) (w 0x158c04343c98792 0x94e129808689ab 0x21a12ac255010d 0x156c24a427184e2)) (q (w 0x13664778086892b 0x21a26dc4f9010d 0x6c04344e1909e 0x138e2ad885c8037) (w 0x21a227c44f010d 0xfcc04344e98fca 0x13b62ad896c87e7 0x21a269c55b09a5)))) (q (q (q (w 0x156c3c644ef9496 0x13ce426808689e3 0x21a27ac593010d 0x258c04344f98a02) (w 0x141643780868a03 0x21a0bac55b02e9 0x156c275450792a2 0x1426415808689d7)) (q (w 0x21a287c58f010d 0x156c585451594ee 0xcce2ad83328a33 0x23820e2c55b0389) (w 0x156c3b0451b8ab6 0x4d609a80868a4f 0x45a294c895010d 0x156c1d541178ab6))) (q (q (w 0xc3e2ad830e8757 0x21a180c55b0601 0x13c0434047808e 0x14b63b98086809f) (w 0x21a207c40f010d 0x194c043452f9372 0x14d645d80868a63 0x139a045c55b0115)) (q (w 0x23c404344e78ab6 0x14ee2ad886c8a6f 0x21a051c0a3010d 0x234043454195f2) (w 0x152642d8086811b 0xf3202ac55b00a9 0x156c1c343cd8ab6 0x67e0cf8086870f))))) (q (q (q (q (w 0x21a1bac375010d 0x156c4a7405f80be 0x154e2ad85e28aa3 0x21a1b6c55b06d9) (w 0x156c03e439d873a 0x806100808680fb 0x21a1e7c3cf010d 0x111c043444b8896)) (q (w 0x11262248086888f 0x21a02cc059010d 0x64c043425784ae 0xa1e14380868327) (w 0x721ecc3d9010d 0x156c106401d8ab6 0x11ce2ad8472841b 0x21a03bc55b00ed))) (q (q (w 0x156c24340f981f2 0x75e2ad81d6890f 0x21a23bc477010d 0x156c158455f914e) (w 0x8162ad82048563 0xb82043c3eb010d 0x156c25c42e18ab6 0xc9425084c287d7)) (q (w 0x42225cc5b50cda 0x92410980970aae 0x422261c1a70506 0x2440d384c30816) (w 0x6ec01a8093012a 0x2c407780f10012 0x12dc2d140358506 0x32c19982830b6e)))) (q (q (q (w 0x2c407881bb006a 0x944141824904aa 0xd4058833c806b 0xa7c30185a304ba) (w 0x13544498238806b 0x17bc28384ef07da 0x1f8c1e482130a7e 0x2446485530336)) (q (w 0x9c20887c10226 0xf7c27a409188f2 0x16bc37582b305fa 0xf0a049c5390a66) (w 0x24343ff87cd05b6 0x24a04ac53901ea 0x136455784f106da 0x240b580950516))) (q (q (w 0x44c03f814b0fc6 0x24e04884790f82 0x2a5413382b70b21 0xf9c1dd40958516) (w 0xadc10c8071045a 0xb1c3ed40f18566 0x86415d8071045a 0xb0c1ef85068213)) (q (w 0x1c41188df0016 0xb40e5419b8012 0x8240e882b50336 0x25415480f10212) (w 0x14f429985ef09ca 0x2443e081130a72 0x11e403f80931442 0x165c03d840c812b)))))) (q (q (q (q (q (w 0x72c2cd840c80f7 0xeec279807b06da 0x104c01683150012 0x13cc0f9836d0016) (w 0x8240e882b50776 0x14e429985ef0012 0x2a016c53f0a7a 0x1c411683ef02e2)) (q (w 0x44c01682190576 0x24429e85330f82 0x288404a807f0ce2 0x167a016c4790126) (w 0xfbc1f3800b0c92 0xadc10c8071045a 0x14cc3e08671005a 0x24c51080910a7a))) (q (q (w 0x258404a847900fe 0x7bc24d402d9262 0x61429887da80e3 0x43c01681830302) (w 0x12cc187407b8216 0x42c087807b0226 0x11e402d802d08f2 0x246016882900f7)) (q (w 0x16dc10a87dd0765 0x1ec0488479029a 0x20dc408402d805a 0xb651f802c80f7) (w 0x1c03c81e10361 0x20f40bb40918a72 0x294a049c4790f82 0x42c24c40958a7a)))) (q (q (q (w 0x77c01c870a81e3 0x244c10283668213 0x105c2d684570a9a 0xaf410f8aa7070e) (w 0x28d4163813d027e 0x124134870b068a 0x634084871d0072 0x73429987190312)) (q (w 0x1f6a084c6df077a 0x14cc084821f0466 0x28d409f81d1005a 0x42613480390e16) (w 0xd9c38d830b0c6d 0xd14084819501aa 0x77c36f813f0e3a 0x9a4385802d146a))) (q (q (w 0x4260e680390092 0x106c040881b13a9 0x183c4cd408188ba 0xd7c2ae80490cba) (w 0x26a20b8c3bd0e66 0xc2c4d9860d0a8a 0x60e467834512b6 0x24b2059c15f0165)) (q (w 0x1cdc1a2819b873e 0x6c601c80490e6a 0xb7a0ddc15b0e19 0xe438581cb805a) (w 0x21f4157843e83c3 0x12438a846f077a 0x7be22b80390e16 0x11d408984310521))))) (q (q (q (q (w 0x1b7c16f81ef08c2 0x1204310880303c2 0x105438c845707e2 0xe43858269029e) (w 0x15410a88b483df 0x11d41f481d70b6e 0xd9c0c141d786d6 0x1c7c29e871d0e36)) (q (w 0x105451a85b706ee 0x20120c1c3bd0092 0x3c190845d055e 0x16d409e813f0c6a) (w 0x75c38a83bd0306 0x105438c86df05be 0x1c2c134814f0092 0x7bc4bf81cb0072))) (q (q (w 0x75e01c870b0d6a 0x1540f7c2150969 0x16dc442853b07d2 0x11d4089837709a6) (w 0x1c6c1d6890c80ab 0x1174402830b068a 0xef40c1813f0102 0x1c2c20a80550e2a)) (q (w 0x53c024837b0072 0xb7c36f872304d2 0xe438581d70396 0x74403e41838d6a) (w 0x87a0ebc43900fb 0x67429e823100ea 0x1a740af870c840b 0x5860b0870c8413)))) (q (q (q (w 0x23b40b480c31021 0x5a2109c71908d6 0x84c2298127824e 0x31a0b4c71908d6) (w 0x1e9c13a845300de 0x1c64235803302d2 0x31e063814282d3 0x31c3d381270275)) (q (w 0xcc0b480cb00ea 0x584340871908d6 0x53c10481bb0d6a 0x27b409988108067) (w 0x524047806b00de 0x23c54589ec811f 0x16bc0df8150811f 0x49409480ed01d6))) (q (q (w 0x28404d814513da 0x1bc13a408f811e 0x2c4421c408f811e 0xac01889ed026e) (w 0x130404c84388057 0x14c58240318e32 0x4ec4f682590062 0xac04780cb00ea)) (q (w 0x1ad2015c033029e 0xae104802b0376 0xae01581610d01 0x1ada018c26302e5) (w 0x290a019c72502b6 0x72c21b408f865a 0xe4385826902c6 0x14ac53e40998306))))))) (q (q (q (q (q (q (w 0xc9c0688a030212 0x1b7c34e82df0206 0xb3404c897312ee 0x1b3401c80490e16) (w 0x46c38c802b0e1e 0xb7a04cc7150306 0x1c2c1bd81e100aa 0x15604c80390092)) (q (w 0x1c2c0b1802d0869 0xbdc0c1803904d2 0x15616f805505fa 0x27204cc9f3001d) (w 0xeb406a81cf0256 0x4fc23d84790b6a 0x286055869e8137 0xcd423381cf0191))) (q (q (w 0x7540e740c789ae 0x16d410f821b0ba2 0x31c57583588193 0x32425c40c78c66) (w 0x282068c1a7102a 0x77c0e740a18072 0x3b60df8a73108a 0x241c43b854d0ce5)) (q (w 0xb840298a890e5e 0x42c137818d0b6a 0x39c0ef81cf1116 0x11e4150888b0206) (w 0x39e065847508f6 0x49640a82b710c5 0x49440b807d001d 0x11d42da81030282)))) (q (q (q (w 0x49e07380cb01da 0x11d4094c81703ed 0x49c06580ed057e 0xc941dc80108257) (w 0x16d412d812b0592 0x32c076847b08f2 0x49c15f82c101ce 0x13140fd84b88023)) (q (w 0xb0415f8011034e 0x49c07380cb01da 0xc941dc89448023 0x3b4073801103a2) (w 0x11ec23c85b50196 0x1abc14c802e8023 0x3d409e82d71242 0x2bc2073c4791116))) (q (q (w 0xd94243412781da 0x2bac0e7834303b2 0x11d42da846d063a 0xe4a095c47b08f2) (w 0x2bc400e82cb01a6 0x39c09382a5112e 0xe5c35386a5077a 0x11ec23c80a10022)) (q (w 0x24e444d401188ea 0xed4578869d0716 0x16d4165818d0d52 0x1f4407140a18022) (w 0x28600880a10d52 0x1f6c1da805513b5 0x203c4ea83050d12 0x8e2071c4810c42))))) (q (q (q (q (w 0x15dc24484cb12fe 0xc1c34482f50cc2 0x2754293820d060a 0xef42c6880f0caa) (w 0x116c22c84570dbe 0xc9410282e481cf 0x168c4bb8975019a 0x32c23d84790b6a)) (q (w 0xfd2066c39510e2 0x25fc06684d709ba 0x39c31081eb090a 0x11d42da80e308ae) (w 0x11e40658a3b0dbe 0x32c51d807d10e2 0x32c51d84750786 0xed42c381d680fb))) (q (q (w 0x1f420a85a1139a 0xc8203ec0cb1476 0x1e0447a81cf00fe 0x11ec23c89cd0d12) (w 0x1f402440cd8196 0x82c0e7817a80fb 0x3bc19d843281c7 0x162443d813d01d6)) (q (w 0x63423c83e704f2 0x9ec1fc8a4881cf 0xb1c2d784750656 0x49e08784d281df) (w 0x6140d481fd116d 0x39c2d680ef049a 0x28ec09385b5058e 0x11ec06580e300fa)))) (q (q (q (w 0x2a8a073c1cf08f2 0x26004800b0352 0x2b042a880b101d5 0x10ec19b8141027e) (w 0x8e40e8822f07c2 0xee40738009041e 0x38c51d85b5039e 0x2623c847b0196)) (q (w 0x42c51e81a90e2d 0x77c20289f50282 0x16d407180090832 0x49c23d847908ea) (w 0x73a004c0cb1476 0x1fc24681a90e2e 0x70412040e78b6a 0x86c03a813f03f6))) (q (q (w 0x32c0ef85b50e2e 0xd5409f869081df 0x67411c88790c6a 0x27d416080b101de) (w 0x81c0be810b1452 0x11d42da84ab03be 0x2c6065847b08f2 0x844077c1f71451)) (q (w 0x3a099c10b0196 0x42c099863501e2 0xee404e819d02ee 0x2407380b1039e) (w 0x11e423d85b500fa 0x260658a3b024e 0x32c093835702ed 0x93c514407d829e)))))) (q (q (q (q (q (w 0x8440d689bb0572 0x6740d4807d00ea 0x16d40e783b90196 0x2ba03ec47b08f2) (w 0x8dc0758103056a 0x88406680210286 0x274265820f043e 0x73c1dc807d0ba2)) (q (w 0x28ec23d84750b6a 0x240a784790196 0x280c066882e8043 0x50405882b908fa) (w 0x1c5c10d807f00ea 0x81c0ef80090b6a 0x49c23d84750042 0x3ba03ec0cb1476))) (q (q (w 0x6740d481770216 0x8425581df00fa 0x49c23d84750b6a 0xae2010c0cb1476) (w 0x77c20283e1091e 0x11ec23a85b50832 0x27d436082be80fb 0xf8415c81030aa2)) (q (w 0x9344dd8142815f 0x181c06282c504f6 0x2c60a780cb0206 0xd5c339815d0dad) (w 0x2c415c8075046a 0xee405781d1128a 0x84071807d039e 0x28ec0938009029e)))) (q (q (q (w 0x11e42da80a10196 0x112004c01108f6 0x2400880cb1476 0x127c1dc400981b2) (w 0x10cc18983028023 0x1140b5802e8043 0xa64063407d8012 0x2512050c9931286)) (q (w 0x69c26283990192 0x44357899306c6 0x257c4a340af8b6a 0x11741de83bf068e) (w 0x250434d86b30df6 0x11ec23c80d11172 0xd6c024800908ea 0x3164c986030163))) (q (q (w 0x69c063c3091475 0x91c1df887a819b 0x2c406689410df6 0xd1a058c35b08ea) (w 0x2041de8625061a 0x1bf4242826d08ba 0x1acc38486fb0d92 0xc1418b40818d36)) (q (w 0x87c0e3806110c2 0x2c40d080811476 0x2423a85b50746 0x1cda058c35b0092) (w 0x77c0668a6f1572 0x28ec262801d0192 0x11e423d8011034e 0x20206cc0390b6a))))) (q (q (q (q (w 0x11d405880d90742 0x2061ad80490012 0x19fc066801301a1 0xd6c06280810d06) (w 0x1f4057864d0072 0x4e23c847b0012 0x13fc07682d30801 0x17440668a6f039e)) (q (w 0x28ec262821f0192 0x11e423d8011034e 0xb6437c40818b6a 0x168c13980d10163) (w 0x1dfc54284cd0b3a 0x1a2c2da89930142 0x20405840a18eca 0x120c31385c50142))) (q (q (w 0x1a2c3b2845d0742 0x3400986bd0eea 0x11ec23c847500fa 0x342009c0090c9a) (w 0x47c47c8a3b01da 0x4c23d8479156e 0x11e406680d080fb 0x564534808188f6)) (q (w 0x1ef2050c47b072a 0x3f416682951156 0x1f7c57886fb0e12 0x11d423c80d90163) (w 0x284006811b0012 0x286004864d0a86 0xc141de838115f5 0x71c0308861085a)))) (q (q (q (w 0x28ec10f8081013a 0x11ec23c85b5034e 0x188442886550162 0x11e405082e5090a) (w 0x24326847508f6 0xd32050c00d0236 0x3f41938603012e 0x264c04086fb1282)) (q (w 0x1f4057835b0142 0x193423a847b08f2 0x4e009811b0012 0x114017813f044d) (w 0xb7c009802f8b6a 0x119c17240138026 0xed402a407d872a 0x1fc401040558026))) (q (q (w 0x202010c11508ce 0x8e2040ca3b053a 0x139c0e781a112be 0xc14266897512f6) (w 0x1c144ea83bf13a6 0xd6c3ef86fb0cfe 0x84040822508ea 0x15400685b50022)) (q (w 0x19342428621101e 0x4c21b807d082a 0x23e423d800908f2 0x4c00484370102) (w 0x41a009c05508f2 0x1be400e81df01a6 0x11ec00886df156e 0xd6c00985b508f2)))))))) (q (q (q (q (q (q (w 0x2b3402e85b08043 0x19b4431890b03f6 0x6fc40a8267046e 0x11d400e81a70516) (w 0x16d423c847b0022 0x4ac3da401d8026 0x1bec1df81b70476 0x7411e83630fbe)) (q (w 0x24326847908ea 0x84006835b0026 0x2743c08240803b 0x88431a81cf0212) (w 0x4fc09e80a701aa 0xb7c02283c304d2 0x16d400983b5003a 0x4e23d847908ea))) (q (q (w 0x8d40fb81f30135 0xeb409e81650982 0xed40228269005e 0x16d423c847b0022) (w 0x4c10280750012 0x2bb42ec401d85be 0xa6440f89228043 0x3a02ac011053a)) (q (w 0x1d410283cd018e 0x11e423d8011034e 0x17600e80130b6a 0x1c0c1cf801901f9) (w 0x2b9c4af8705069a 0x1f7c00980890256 0xefc36486f50092 0xd6c47c84750df6)))) (q (q (q (w 0x2bc40af847906c6 0x4e006800900ba 0x4400980550fa1 0x1f7c2da847908f6) (w 0x4e02e801d001a 0x158418280410cb9 0x1f2424484c90486 0x22e40d08a73038e)) (q (w 0x4c3da87d11116 0x57c37d83bd077e 0x23e43ef8af106b6 0x74006805d06c6) (w 0x11e423d80110012 0x1bea004c5b508ea 0x203c0a689d50226 0x7ac0f8862100c2))) (q (q (w 0x1084182801f02be 0x6840e3870909ce 0x1c1437c86f3053a 0x2bc400482df0dd2) (w 0x6ac58440118156 0x27c445810b051a 0x1bfc0088809065e 0xb7c37f87d105be)) (q (w 0x14f400485b68023 0x254042820e8027 0x4c00840198a7a 0x17dc1a286dc8023) (w 0x3d408588390086 0x43408886d28027 0x7e2718836803b 0x62c40b82d10b59))))) (q (q (q (q (w 0x10601c84a3094a 0x20c03683730f2d 0x1cc44b0804108ea 0x127c250862d0072) (w 0x6440c587db1172 0x14e42854041831e 0x17623a883080ab 0x118203ec41501f1)) (q (w 0x10400540818082 0x20e02088e28017 0x113a042c04104fd 0x1044bb40958082) (w 0x26e020846a812f 0x237204ec0411195 0x10453740a18082 0x2be02084fc814f))) (q (q (w 0x1432058c0410ff9 0x1043e840c58082 0x3260208afc818f 0xf1a066c04104d5) (w 0x10429640d18082 0x3e020800e81a7 0x27a051c0410145 0x10411c409f8082)) (q (w 0x38e020837481b3 0xd2a073c0410895 0x1040c940ed8082 0x3c602083d881df) (w 0x26207ec0410561 0x38c24940418082 0x38e01c87268133 0x41e31e86010f49)))) (q (q (q (w 0x43617582e708c5 0x17d2083c10701b9 0x1aec3d2839f02b6 0xba4173845708d2) (w 0x46e1ad86f4822b 0x106c35188210ec5 0xb9c1cf89b3083a 0xed438782eb05d2)) (q (w 0x94c024811f8eaa 0x1d7c07183b50e1e 0x25408a80f8824f 0x2563af81270e7a) (w 0x1cf408a815708a1 0x1d8c06e875b10be 0x1e942fe88c7012a 0xbb43af82e705d2))) (q (q (w 0xf441da870f08f2 0xf140ab4095824e 0xf441da870f023a 0x37604a8753024e) (w 0x17841a7815704e1 0x1d4c06e8059078a 0x1c3c09383d1012a 0x28d408d4059876a)) (q (w 0x16602c8475012b 0x46a06ec233043d 0xed43878253102a 0x9bc063411581c6) (w 0x63440a81e7088e 0xa4c2eb411d8496 0x12b413285950cbe 0x1834407863b0cce)))))) (w 0xbb4173841b021a 0xed439e82f30002 0x21b 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14794586003383372562438),(4,15503974515),(5,98967590600839),(6,64),(7,8781460923237484789902),(8,8523359635189950996526),(9,7018293141068443015225189143044183),(12,614090803558139187329536147590),(13,8670915580528077717550),(14,986390583378493498),(15,8523233532199616725107),(16,9187577544676528726168),(20,891808944627974279),(21,12214255649),(22,14429937839),(23,1040454121684336815),(24,2373205349243847972272472651284486),(25,102265050841121),(26,616559428421391619444459118707),(27,1761465),(28,59),(29,9187577559522553233577),(32,8781699616766715854990),(33,12765664862997775466522),(34,1523894),(35,995415378846400626),(36,78),(39,846779546564911218),(41,14765465781),(42,1062978718233125034),(44,14697775171),(45,15503966383),(46,14698373262),(47,102816619380850),(50,13393331551860762992666),(51,549680138008089915213132521551),(54,1035949972367917177),(56,20106784478892191798926540709453717538),(57,129756131057852),(59,571996610649972165861044510835),(61,80273610948662),(62,136903962542169),(64,14832853192),(65,9187559541275551695048),(66,132506923507916),(67,121510330515570),(69,8670956120622178066547),(70,136904365981810),(71,1071983719471456422),(72,1058472368484507787),(73,968370138360529042),(74,16175054915),(75,136903761952921),(76,75264266396700684171305074),(77,14832697501),(78,121510599155912),(79,102816619495563),(80,121510196502728),(81,8043744285425212391538),(82,103367400792108542871592982),(83,8781460923787441963176),(84,2373205349243847972272472986828806),(85,1515673),(86,71939794188743398680830158),(87,828762948294213779),(88,74962293209700666021634215),(89,10201079841),(93,842269348794056838),(98,6899911046515666509959),(99,1040434330609311916),(100,8707921671310967931048),(101,14966702233),(102,9150670554527864299720),(104,71937986182618902122774670),(105,6936818041063652671602),(106,1040434330005201038),(108,98967590600871),(109,1058448729051619470),(110,8892402596457928245390),(113,1523779),(114,8781708627814932406441),(115,1121515066552057970),(116,35063091983885843059892262),(118,72846562340430665400041652),(119,9187473961886441472114),(120,1058472920589369458),(121,1035911484024758359),(123,1630361895557537869),(124,136903963377778),(125,3357703783266283421725),(126,4868357717641199888142082302623859),(131,36574175471427833884655686),(132,72844496034848188805111862),(134,36574212369422330247012398),(138,15503081539),(139,67103463626389338171990131),(140,1085468127255666827),(141,1425475),(142,8634116658627454787698),(143,963868184376107075),(144,981886983817895994),(145,1085463728604979342),(146,8523238035801190391950),(148,8043631699282550292634),(151,121508719665298),(152,1585317102519705677),(154,75263971163203469512474738),(156,15503966394),(170,88521156198425),(179,34155954829757059821068320),(182,80273610948643),(184,4746653355891892928799458470846522),(186,38884584370724170689115804658775310350),(187,91819019944070),(188,94018043199622),(190,124804368777350),(191,14499591230488700059682),(192,92918531571846),(203,10846928735012546469894),(205,4169360520861243195424),(207,1099002568859426930),(209,1067482316786237498),(215,1035923583082487942),(216,72544183090823810928656416),(217,487301465229079083184048208329127470645254),(226,4665503919204690606965307525726323),(237,71939720392737911536476329),(242,851282046076911662),(244,1053937981860438154),(246,589330189235948041871939485834),(247,39715433000201619980457651565413654666),(248,4169360520860974448654),(252,14429905056),(255,1035930730914758803),(256,136903963025522),(258,127005338443921),(259,71032730812578761746538634),(267,132502896615563),(276,1085470326950109358),(287,1121528264047395029),(290,121510397894811),(293,100617462112370),(297,102816619585650),(298,100617327632498),(299,1017931725836279922),(300,1004398935513636999),(304,132506923532469),(308,12215124022),(315,264950301641537241042660229199),(318,284757342233196325944519417870),(320,465522895143708307142464802077541291606022),(323,71032915261994104947859570),(331,1117024111509758086),(339,1080966727188471920),(341,3449203),(366,12550791307),(367,1491118),(370,131955220938833),(381,67404514350056843462656135),(383,34760011924706101771714630),(384,66195625441946407068024947),(391,569519521498012341689539149939),(392,120408268554385),(395,396355252263198734),(396,9150670558927454339277),(397,8191340772507713429651),(400,1058448728514699406),(401,8043483061248158343201),(402,124806650757288),(403,12550750365),(408,905332938857717908),(417,129205234262155),(424,13355924648408021327914),(425,35063092001902990348443728),(429,47),(430,16175161566),(431,8634112156672665083962),(432,1504253408134668358),(433,117659422359641),(436,126941195970631135958482956),(439,9150422813657874776121),(443,15772401839),(444,1053959970750283865),(446,4169428079804328181782),(447,8892389113700082729166),(450,14429905074),(454,842266599142613106),(455,67404477177303180565946382),(456,12322933991431280402446),(461,284758551601751306392154980378),(462,136901480063090),(466,70730388533078430749868174),(467,8781690634856899731625),(468,571996610354788220889556443309),(469,64986662710820437348278387),(471,111829881547431942942285874),(474,55),(485,132506923630768),(487,9187550534624844554354),(489,69521352181640139468365958),(490,886401642377635721902182555727),(491,1058448728581857422),(493,9187559539074045223080),(494,1121524965713928361),(496,132502896590993),(497,963872585039945786),(498,124807254859944),(501,38884422113923222292517232040496717939),(505,124259378307186),(507,16443154546),(509,4169432585602442068000),(519,1121525511442636914),(524,72846562340426266547970221),(527,72846451623935774507262121),(530,264948790447315183715521740814),(531,299615645461855750389538013198),(532,842273747579035803),(534,13651613032277540233298),(545,837758051913515024),(548,136903694557298),(550,837768498281513018),(554,207),(559,999899734335611001),(562,1035947772740845654),(568,1049441529796853926),(569,837770147750010995),(571,8338910223695779127410),(575,136903291977842),(584,129208120270962),(585,15705358563),(586,15436898419),(587,1071953480082743435),(590,16040280206),(605,1071953480082833543),(607,12215009423),(611,134154512908402),(616,16712114290),(620,102816619479154),(621,1121511768218574962),(623,981868287691006039),(624,101167351881842),(627,1044962120431878259),(628,9003029041347177382002),(629,1062978718233084019),(630,837770147146121331),(633,136904365719666),(636,102816686727282),(637,1040432681274458250),(640,842274297670320242),(642,136904768422002),(643,124257364779122),(644,136903694680178),(647,124257096343666),(650,9187537021625127215218),(652,6937153602761000571161634881069102),(653,584378731273512067413480390771),(656,8781708637711677890730),(660,9187559539074112217202),(663,1058448729051603058),(666,9187559539073642471538),(667,842273747041992818),(672,9187496482084272898162),(675,102264380407942),(676,136904768684146),(679,129204361674891),(681,981904029939548275),(687,100616455217266),(729,1099008064873668765),(733,14499438098204019736582),(734,14647012050793696149510),(735,14499591248083033849922),(738,3481969),(743,3547417),(752,80273610948675),(755,1035908187906162790),(759,16040878255),(763,1053922586415644778),(767,3481935),(769,136903694672053),(770,101167351849095),(773,10257078785413855985670),(778,3416411),(783,1544791853705740358),(794,8781492448434943377550),(797,3481959),(800,3416427),(811,1117025214175502509),(812,1004403333962997902),(818,126455515504777),(823,999900284628238483),(829,1080983771161509969),(842,1085468127255675049),(844,684627416971264024),(873,837749804301860922),(879,14362787926),(905,119311374590104),(917,1117010367815032890),(919,121510666248348),(980,118208037339289),(982,3383655),(983,3088753),(987,15436529766),(993,36573843430029008950460454),(998,12214992912),(1007,12483674177),(1012,122060220801225),(1014,16375980203),(1015,833262149740863630),(1021,963850593868234838),(1027,837755852756664378),(1030,3449175),(1031,3383639),(1034,127005875388591),(1036,1117010367546597430),(1039,1121521114201645228),(1040,136901480038553),(1048,122060489056398),(1052,102814740168794),(1053,8781708627814328426662),(1055,122058341474443),(1064,3383631),(1073,1040432130981970062),(1075,783706608773414958),(1081,102816686727315),(1088,1085498367650693229),(1092,846779546565034131),(1093,102816753819802),(1096,284758551601733291994249576486),(1101,828762948495360138),(1105,132506923581610),(1106,3357703778866424946714),(1111,3481963),(1116,98967724851368),(1124,999917328870465671),(1127,284758853980834210783664201807),(1133,101167352111273),(1139,1035928531555958918),(1145,15839469781),(1147,96217066496016),(1154,9150548933144977547322),(1158,15704965226),(1167,846820508149126327687409426454),(1173,1071953480082833547),(1174,3246987288378746650656),(1176,1949911),(1177,8781704123665549222057),(1188,1085498367919333552),(1196,842273747645841542),(1197,12618036865563303231567),(1200,118210050842799),(1204,134156593627341),(1213,136904768413877),(1219,102816619479187),(1222,842273747780214938),(1229,103367400792108542938767439),(1231,14429667470),(1233,1121530462130856089),(1241,26599578134329822517215302),(1251,134156593750204),(1266,129207784300717),(1267,102264782405665),(1268,6973711533054328791094),(1273,1071984816164249742),(1274,102816485294234),(1285,981904030141407378),(1287,8892402596457726746766),(1291,16107552880),(1294,842274297670393994),(1295,299615645461891774238419107865),(1297,34759975017706602023329818),(1299,15772377263),(1301,9187311815254539993232),(1306,16175055023),(1307,1022413334090399886),(1309,127005942538415),(1318,999899733731573907),(1328,12282380441),(1329,13577312602188029493265),(1333,16644513965),(1334,122057536045191),(1345,792729753094504463),(1346,13577312602188029632529),(1348,15839207605),(1353,100615113023631),(1359,99517547561103),(1361,1085463729074913426),(1362,6899884020519520125071),(1368,129204361453607),(1371,14362820694),(1372,1085469777194246313),(1377,1071958427885191337),(1379,36574175471417386980343833),(1382,1071985917487882413),(1389,136901480013993),(1390,995415378779332754),(1391,103916131229862),(1393,6973711533059362496566),(1400,11678187544),(1401,8781474434036165386382),(1403,136903694655641),(1412,95667310641286),(1418,1071985915810127947)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1872409 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x49e17682e70c3d 0x105420e89a30d45 0xa02095c3b50e1e 0x1d8c268812b024e) (w 0xbc417384cd021a 0xc00086d90eb2 0x1d6c02c875705de 0xfcc2744001822a)) (q (w 0x152426880850926 0x124c23b80e28007 0x43602c83b50e1e 0x92c167808708dd) (w 0x3241fb85ab0b5a 0x4341e585170466 0x16400080030cae 0x16dc1018755022a))) (q (q (w 0x61da870f0a66 0x1c9c095815b01f5 0x107c1f283190d76 0x16b41b8809b0926) (w 0x1cf4175896909d2 0x1d5408a80590eae 0xed438785330b6e 0x429182fd05ee)) (q (w 0x43420f80ac8007 0x195c18c80cd0146 0x148c00184d107ee 0x1642db800105ee) (w 0x14cc1da870f022a 0x11e404a40018236 0x1f449640018002 0x2084023839f0166)))) (q (q (q (w 0x1d7c39e82e905ce 0x1241bd82530002 0xe02c83b50e1e 0xe7c059841d1259) (w 0x1d7c39e82e905ce 0xa7c023c6a30002 0x11dc24984bd0a02 0x12402c80030eaa)) (q (w 0x1c3a02cc3b50e1e 0x36203ec3b509f2 0xa6414e80590a5e 0xa341da870f00fa) (w 0x16dc1da870f04a6 0x94c410804680b3 0xed438780030eaa 0xc23d87528007))) (q (q (w 0x12f4498400380b2 0xb2c027404789b2 0x95c28785e101b2 0xa240dc81ab008e) (w 0xed438784d904a6 0x11c083875a808f 0x1d8c17682e905ce 0x47c000875f0006)) (q (w 0x1c3c12980010ebe 0x60718049076a 0x298c26680370b45 0x2144325873d0456) (w 0x105417482e70706 0xc9c16a87268007 0xbb417484f7039a 0x1d7c1ae875d0e7a))))) (q (q (q (q (w 0x19043b184790006 0xba417383830bf6 0x59434383a1125a 0x267c0a38061029e) (w 0xe23c82e905ce 0x232401385530821 0x40407f84ed0bc2 0x11e400081050206)) (q (w 0x24b2000c3b50e1e 0xb9c00183a10846 0x53c3d486a305d2 0x40a381650d0e) (w 0x2872000c04908f2 0x1a8c055800385ba 0x1bd401c8727083a 0xed4387873d05b2))) (q (q (w 0x7444c680a6804f 0xf8411a807515e6 0xe843af86870a66 0x40c01389b3073e) (w 0xe416c87270dea 0x43aa84550ea6 0x1cf417582e905ce 0x1d72000c3b50e1e)) (q (w 0xf840e681df09ee 0x18343af8687115e 0x26cc201819b0742 0x1bd44b08755004e) (w 0xe402482d90e4e 0xbac17682e905ce 0x56c1da870f0e7a 0x639e80010d76)))) (q (q (q (w 0x9e29e819d01b9 0x532023c2a70e6d 0x27d4007404f80de 0x14e40ef83210c6a) (w 0x1662da80e4801f 0x5da037c5b51075 0x77c03f8141071a 0xb4a037c3d700de)) (q (w 0x60407585ad0186 0x1bc014813f0a3a 0x6f44f9831f012e 0x141421881c90386) (w 0x1454048844909a2 0x61c0c484790b6a 0xa8c06588db08f6 0x70c04c81da8053))) (q (q (w 0x1344282842f09d2 0xa8c23c85b50892 0x1412014c0cb0052 0xb7a037c13507ba) (w 0xec1c483b1040a 0x23c21a83f10106 0x112438985b50992 0x6e40e3829d09a2)) (q (w 0xee23c802900de 0x1be23c83f30a81 0x1124037803b0925 0xa7456182de8077) (w 0xec47984ff0b6a 0x6a03ec44900de 0x1f4294821b06b6 0xbe41f488f309fe)))))) (q (q (q (q (q (w 0x3c429a806f0b6a 0xa4389803b010a 0x11200dc44908f2 0x141414e82df00b2) (w 0xec00d84350672 0x6e01484790892 0xa601c8047142d 0xee10082450119)) (q (w 0x2ac01c89e706f9 0xe438581f9156e 0x1c2c0fc83e3076a 0x11605583b50072) (w 0x29341ff81950735 0x7436981750e5a 0x18403f80790076 0x52c07a87350926))) (q (q (w 0x343ef814706ee 0x7e455b830b094e 0x1241da80390e16 0x147c1a08054808f) (w 0xf8c0d8892d03aa 0x11d439689e7073e 0x1f7c2a18045008e 0x2adc18580ab001a)) (q (w 0xed401c870b03f2 0xf8c13b40458092 0x1cb420c81210e6a 0x1241bd803908ea) (w 0x343ef8533156e 0xe542cc85b3146a 0x14944a485570aaa 0x11439b8533045e)))) (q (q (q (w 0x1c2c0fc800d0fbe 0x11601c80ab076a 0x157c0f680790749 0x69c09c8009050e) (w 0x1241bd853d0752 0xe4385800d0fbe 0x2742904047876a 0x1fb407784930672)) (q (w 0x8040cf85050a12 0x8202ac5b509a2 0x3a4121857114c2 0x279439a835f1122) (w 0xa2c24a83bd032a 0x12423a872d00aa 0x1c2c55b800d0fbe 0xe40238733076a))) (q (q (w 0x6541de839a8043 0xec088828b0e5a 0x3d439a84931136 0x840a383770cde) (w 0x11c399830b008a 0x343ef8049089a 0xe438581f9156e 0x2ac41af4021876a)) (q (w 0x183431d84a9095e 0xef4399895b0616 0x1cb450584db0012 0x226c54f814b08ea) (w 0xa6405784cd082a 0x840c6897b0c06 0x2adc00687df0092 0xed401c870b03f2))))) (q (q (q (q (w 0x51c536801c8043 0x343ef803908ea 0x2d440a806c8077 0x52c03f80790da6) (w 0x1c2c00687df028e 0x11601c873b076a 0x145c50782350161 0x7c41a287370e6a)) (q (w 0x12435b8033114a 0x1d401c83b50e16 0xab202ac00d0fbe 0x16614680ab04ce) (w 0x40407f81a51136 0x1f7c07a8055100e 0x1cac2da872d001a 0x7e401d8021008a))) (q (q (w 0x50c01c83b50e16 0x1f7c1c7868300ea 0x84022873b001a 0x1c2c0fc8ab70616) (w 0x15602483b50072 0x124c144826f138d 0x11341fb850f0496 0xed401c870b0cae)) (q (w 0x1b6010800d0fbe 0x131c02980b715b9 0x14e1fb824b0512 0x1be53082ad0511) (w 0x125c0198acd0361 0x29ac44d810100a2 0x14c226806f04aa 0x154030814300da)))) (q (q (q (w 0x1f7c02487330616 0x16d43968ab7001a 0xec01080450e56 0xe41da870b03f2) (w 0x1c2c535828a8067 0x131a028c3b50072 0x92c56f85af15ba 0x157c028844d07ee)) (q (w 0x343ef8033034e 0xed401c870b03f2 0x1c2019c03b0042 0x233c25483510ae6) (w 0x1b4439a835f02e2 0x1834457863b0616 0x1ccc02483bd12b6 0x982028c0010072))) (q (q (w 0xb8c0b3405386fe 0x341cf84cf0a96 0x1244ad860d0b8a 0x97c029805080ab) (w 0x15439b8657089a 0x256c40786210262 0x241de84950e66 0x1cec022872b0066)) (q (w 0x2adc01d872d0042 0x1c2c024837b03f2 0x343ef83b50072 0xe8422181208043) (w 0x203c31084850902 0x53c024843d1336 0xce01c87330042 0x654258835d06bd))))))) (q (q (q (q (q (q (w 0xe843418075141e 0x203c31d8621090a 0xe439980490c1a 0x343ef853308ea) (w 0xc440d2801c80a3 0xe43858075141e 0x343ef8533076a 0x1734305816a803b)) (q (w 0x5c0a68005020a 0x1a0c18b806300c2 0x100c20383c1003a 0x53c36883b500a2) (w 0x12401c87330616 0xe4396800108ea 0x16543d78a84803b 0xe439d836f099e))) (q (q (w 0x552028c00d0092 0x41403480d70112 0x140a685cb0b9a 0x18400b803f0b7a) (w 0x7c41be819b0782 0x11d400e802902ce 0x12418580330e5a 0x1b441da870b06b6)) (q (w 0xe43998021029e 0x44404940058002 0x924145807b061e 0xdc23c8473038a) (w 0x1c2c024837b070a 0x343ef83b50072 0xfe01c872a8067 0x298414f80350515)))) (q (q (q (w 0x1401f841507c6 0xe43858033156e 0x88c5414005876a 0xa41fd830b03e2) (w 0x1fb422b8ab707c6 0x133401b80ab1546 0x180c07384d101f2 0x1f7c02485490a12)) (q (w 0xe4385855f001a 0xe742264033876a 0x157c00687df1546 0xd61da80390e16) (w 0xedc3f68a370119 0x7c40b3844d00c2 0x134401a802907b6 0x1f7c0248ab70616))) (q (q (w 0x10541da870b001a 0xe439980050066 0xa2a019c021029e 0xe43858033006e) (w 0x85c2944033876a 0x226c144824b089a 0xe4385800509c2 0xd600687df076a)) (q (w 0x289c1e7872f0141 0x124c2f7847f081e 0xa0c22684f30402 0x1f7c01980350532) (w 0xed43858005001a 0x68c24940338072 0x1f0c2878a89099e 0x1c2c14780ab055a))))) (q (q (q (q (w 0x1cec0028733076a 0x2c540cd40358072 0x74c01481b1043a 0xa24125844d0cae) (w 0xc2c01a84e11136 0x4fc55b872b0e5a 0x117c14b847908ea 0x1f7c0248195034a)) (q (w 0x1ccc010814f001a 0x1cec1da870b000a 0xa2a002c0390066 0x1c2c019800500b2) (w 0x218a002c3b50072 0xa1c09f844d023a 0x1c2c4988139008e 0x14f401083b50072))) (q (q (w 0x8600687df000a 0x1401080090271 0x14f44998a3a800b 0x343ef83b50e16) (w 0x1cb2010c039000a 0xef400f88150636 0x124455b85030012 0xa2c1d380371586)) (q (w 0x140cc80210a9e 0x1c2c00687df0a7a 0x1200fc3b50072 0x1f7c1da870b15b6) (w 0x12010c039001a 0x1f7c1da870b11b6 0xa2019c039001a 0xec0a7801d158e)))) (q (q (q (w 0x1ccc02483bd0e5a 0x241434f828f0e76 0x141da870b0536 0xcc01b8ab70072) (w 0x1cec5638048803b 0xd60a780390d3e 0x46429984bb02f1 0x1c2c00281990d2a)) (q (w 0x343ef83b50072 0x23dc32c80448077 0xec0148051006a 0x6fc482801d0abe) (w 0xcc147829b006e 0x66400f87330042 0xed401c870b000a 0x1cca00ec00d0fbe))) (q (q (w 0x16d429e8045006a 0xa6c147800d0fbe 0x141da870b053a 0x157c2a3401f8072) (w 0x7c10f807f1256 0x140cc81bf0052 0x1f7c1da80390e16 0x17fc1c84021801a)) (q (w 0x139c21683050cb6 0x1a0c02887330032 0x18403f80750042 0x71c482801f043e) (w 0xa7414d8037037e 0x1f7c00281990092 0xe43858029001a 0x7400cc033076a)))))) (q (q (q (q (q (w 0x7455c8032803b 0x76002800d0fbe 0xec05c8ab90509 0x1c2c00281990466) (w 0x343ef83b50072 0x741db8019003a 0x13ec0c3809e800b 0x660028873018e)) (q (w 0x10ac3f48331067d 0x4bc096808102d6 0x6bc1e98301037a 0x11940118a9310ce) (w 0x13e41d58665133e 0xb423c88730516 0x1241bd83fd03f2 0x7600c800506b6))) (q (q (w 0x1423a81171061 0x167c2138708803f 0x19fc27583a30b4a 0x124030806b009a) (w 0x141a181e306b6 0x32c1b181668043 0x840a1814d029e 0x1c0c0f188a30052)) (q (w 0x7c37d83bd1122 0x1c0400e86f90616 0x43c24a804906b6 0x644738243000a) (w 0x1c0d781bd000e 0x1200fc1950032 0x1cc275402180ba 0x1c0c0ec851f0a36)))) (q (q (q (w 0x1bec16583bd1122 0x181406282430042 0x65400f8b090512 0x7437c80050092) (w 0x6424a835b0e02 0x13e4002401d8516 0x1bec4578350803f 0x19c37d40238c1a)) (q (w 0x7fc00e801e8067 0x140018019000a 0xf406780308007 0x10241d7855d002e) (w 0x2034155838306a2 0x186430b85ff115e 0x4c1de83450916 0x20e40b686990bee))) (q (q (w 0x43c1da837b0072 0x12418580050216 0xf405440138002 0xd441d783830aba) (w 0xed401c83450916 0x41de80490616 0x2ac01b8378802f 0xaac00b40198006)) (q (w 0x186430b85ff115e 0xd141cd804302de 0x5e1de80490616 0x6400ec1531445) (w 0x3400b86ad0d8a 0x4c00a810301ea 0x43c2538495040e 0x1241bd80050226))))) (q (q (q (q (w 0x1b1200bc0030156 0x1114220834508ba 0x5c05286090c2a 0x81c08180f5077a) (w 0x44c08784a7092a 0x5e024837b000a 0xd8407b851306d1 0x16fc0bf80570692)) (q (w 0xca40cb85dd0b76 0x6d405f80c1017a 0x38406f84b10952 0x173c2ff863b115e) (w 0x247c308860d101a 0xc2c253835b076a 0x66000848b0092 0x44c00180ab09bd))) (q (q (w 0x1eb40d9401f800a 0x121449686210692 0x541ad83b50092 0x43c4848b0dc2) (w 0x19ec091868c8003 0x4024837b0742 0x6406781a500fe 0x1a9c1918789003e)) (q (w 0x5c37087830d7e 0x12541038013002a 0x2ac147800d06f6 0x40c089810f0006) (w 0x12418584a7000a 0x412984288003 0x108450f4001800a 0x207c11487090052)))) (q (q (q (w 0x6e4249852f064a 0x3426c8477032a 0x12418584a7006e 0xd6c00180ab15e2) (w 0x745784013800a 0x5600680030156 0xc055803706c5 0x1acc0098015002f)) (q (w 0x3d41ad80010df6 0x600281030226 0x1bec35980170039 0x2ac006835b15e2) (w 0x40c08980f50006 0x54c4524013800a 0x1aac3c386c3068a 0x1fc06d81250f32))) (q (q (w 0xc055800d0092 0x14081811301ea 0x179c0048076801b 0xdc024837b02fa) (w 0x14085810f0006 0x3409280f2802b 0x14009801500fe 0x3600080030156)) (q (w 0x136421481ab0e01 0x34129847702fa 0xc01b835b0002 0x140858113021e) (w 0x16bc03283508003 0x8841638273039a 0x36002804901a2 0x3f4156822d1455)))))))) (q (q (q (q (q (q (w 0xadc15987ef0432 0x14cc0a58429048e 0x1dec245800d0b6a 0x36c09284d90efa) (w 0x1fec3ba807f034a 0x42c08180010df2 0xd6c07a810f0226 0xc0558037000a)) (q (w 0x53444582fa8003 0xc002800700fe 0x261c3fd40078002 0x1416e80bb001b) (w 0xdc1ad86f9000e 0x1e400640138006 0xd6c37c80070026 0x360018037000a))) (q (q (w 0x1e44ac80010581 0x1be400380050026 0x56001803706b6 0x4c00a82110019) (w 0xc01b835b0df2 0x1241a28424801b 0x5e44c380048027 0x5600281dd000e)) (q (w 0xf5200bc0010939 0x165402f86670f5a 0xa3c0028049099e 0x3421080010006) (w 0x146424580228033 0x1241bd805f0042 0x1c040068001000a 0x3b4381401d86b6)))) (q (q (q (w 0x12540b3801d0052 0x53c1de83630e02 0x50c44586fb0012 0x5c02f8021029a) (w 0x141ad804906f6 0x400180ab006e 0x5e00a81cd001a 0xa433384cf0b29)) (q (w 0xdec28c83cb101e 0x34001828f0092 0x12200ec35b0e02 0xa200fc14f03e2) (w 0x11d40a3801f0796 0x6fc0e38709003a 0xc0ec88b9053a 0xc2c000800500be))) (q (q (w 0x124006835b0e02 0x1bec23a83ea803f 0x122c0fa80131112 0xdc1bd870303d2) (w 0x17c03081cd0006 0x541ad80170096 0x341858001000a 0xa7438440138092)) (q (w 0x76400f88b90842 0x3400287010026 0x18400180ab15e2 0x4e00a835b002e) (w 0x943f6859909cd 0x444c38a6b02f2 0x12c02f8003006e 0x4002835b002e))))) (q (q (q (q (w 0x544458012802b 0x4e0008003000a 0x53c02783170cfd 0x20c40a3895900c2) (w 0x108400e84750116 0x11c414e81bf0e12 0x2bc429b80371172 0xd6c380830b0156)) (q (w 0xb044458049001a 0xc00280010026 0x1400982bf0596 0xb2c15f40158002) (w 0x760008005002f 0x1241bd83eb0065 0x40018037000a 0x7e1ad8703001a))) (q (q (w 0x156437d839504f9 0x18400f85b508ea 0x7e006835b0092 0x1bec2da8881119d) (w 0xa400f8021029a 0x6fc38484210032 0x7445c8471053a 0x1244c3828d048e)) (q (w 0x40098537001a 0xc0558af1000a 0xd6c00a87030e02 0x3400b8010801b) (w 0x4c29b803706b6 0x3600280030002 0x4c16082dd12b1 0x340038001000a)))) (q (q (q (w 0x1c55280ba801b 0x14001800d0506 0x79415e40078002 0x6e4000800506b6) (w 0x1c001800d0506 0x20c40f784be8003 0x44c024837b107e 0x11d400285b7144e)) (q (w 0x4a2001c00105be 0x4f4003c0d315c6 0x1400182df00b6 0x361da800104d2) (w 0x1409e801b000d 0x4001826905be 0xed440c4007876a 0x1400082df005a))) (q (q (w 0x1edc185819a8027 0x243438f853d068a 0x561bb8a350b6e 0xb436f802b0092) (w 0x14001871505be 0x5e00983b50002 0x2ec28382590015 0x1f341f08a0f0212)) (q (w 0x66c496871f0742 0xac3db84930616 0x18d4009802d0dbe 0x3c48683450b6a) (w 0x9a400b813d027e 0x1c54024800505be 0x2e00083b50006 0x132417283051259)))))) (q (q (q (w 0x3544f98231004e 0x2c008800d005e 0x3c31a890d068a 0x5c2da813f027a) (w 0xd6c024837b0026 0xb7c01682690056 0xed400080030e2a 0x27a42d8400b800a)) (q (w 0xc2c17f851108ae 0x24343db8345119e 0x4f4003800f0012 0x1b7c1348049027e) (w 0xc38a82df005a 0x2c00283b50002 0x1b7c0158049002a 0xc38a82df005a))) (q (q (w 0x1e00283b50002 0x1a742b880ab0b41 0x15041cf841d06a6 0x17bc29e87b7047e) (w 0x28d42db890d0e3e 0xb436f804906ee 0x4001871505be 0x10540058005076a)) (q (w 0x1042d14003800e 0x107434e80ab15ee 0x16d409f813d0c6a 0x2c00384150006) (w 0xb7c134802d0dbe 0x1da80050002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h31 h48 h55 h59 h61 h75 h79 h95 h96 h97 h112 h123 h125 h126 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872409 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u82 Z1120 82),Z2185,Z3686⟩,⟨(R u79 Z344 79),(R u31 Z1358 31),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3901⟩,⟨(R u79 Z646 79),(R u98 Z1742 98),Z2736,Z4028⟩,⟨(R u82 Z901 82),(R (R Z1983 u47 47) u55 55),(R u126 Z2998 126),Z4122⟩⟩,⟨⟨(R u65 Z118 65),(R Z1181 u95 95),Z2233,Z3758⟩,⟨Z404,Z1436,(R u98 (R u82 Z2583 82) 98),(R Z3925 u96 96)⟩,⟨Z699,(R Z1794 u97 97),Z2789,Z4047⟩,⟨Z952,(R u48 Z2020 48),(R (R Z3120 u123 123) u128 128),Z4162⟩⟩,⟨⟨(R u1 Z211 1),(R Z1234 u96 96),(R (R Z2299 u47 47) u61 61),Z3803⟩,⟨Z472,(R (R Z1499 u95 95) u125 125),(R Z2641 u123 123),Z3954⟩,⟨(R u79 Z765 79),Z1852,Z2855,(R Z4068 u96 96)⟩,⟨(R u82 Z1008 82),Z2080,Z3325,(R u82 Z1008 82)⟩⟩,⟨⟨Z300,(R u18 Z1290 18),(R u126 Z2361 126),Z3847⟩,⟨Z590,(R u31 (R Z1574 u15 15) 31),Z2691,Z3997⟩,⟨(R u48 Z797 48),(R u34 Z1910 34),(R (R Z2938 u59 59) u61 61),Z4097⟩,⟨Z1065,(R Z2116 u97 97),Z3517,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1159,(R (R Z2196 u47 47) u59 59),Z3718⟩,⟨Z353,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2488,Z3906⟩,⟨Z652,Z1752,Z2749,Z4032⟩,⟨(R u82 Z907 82),Z1989,(R u126 Z3010 126),Z4128⟩⟩,⟨⟨(R Z139 u75 75),Z1192,Z2257,Z3762⟩,⟨(R u1 Z420 1),(R Z1443 u96 96),(R (R Z2615 u55 55) u59 59),Z3933⟩,⟨Z705,(R u34 Z1815 34),(R u126 Z2799 126),Z4053⟩,⟨Z962,(R u48 Z2031 48),(R u126 Z3223 126),Z962⟩⟩,⟨⟨(R u65 Z231 65),Z1264,Z2304,Z3823⟩,⟨(R Z509 u66 66),Z1534,(R Z2645 u123 123),Z3981⟩,⟨(R (R u79 Z774 79) u95 95),Z1868,(R (R Z2883 u55 55) u64 64),(R Z4073 u96 96)⟩,⟨(R u82 Z1012 82),Z2093,Z3384,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z321 u15 15),(R u82 Z1319 82),(R u126 Z2365 126),Z3860⟩,⟨Z611,(R u34 (R u1 Z1666 1) 34),Z2696,Z4010⟩,⟨Z814,Z1929,(R (R Z2960 u123 123) u125 125),Z4107⟩,⟨Z1072,(R u98 Z2145 98),Z3613,Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1167,(R (R Z2221 u75 75) u123 123),Z3724⟩,⟨Z384,Z1404,Z2525,Z3913⟩,⟨(R u79 Z659 79),Z1777,Z2753,Z4038⟩,⟨(R u82 Z914 82),Z2009,(R (R Z3093 u59 59) u64 64),Z4146⟩⟩,⟨⟨Z184,Z1214,Z2269,Z3773⟩,⟨(R u65 Z440 65),Z1478,(R (R Z2620 u55 55) u59 59),Z3942⟩,⟨Z718,(R u98 Z1829 98),(R u127 Z2840 127),Z4058⟩,⟨Z967,(R Z2059 u112 112),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z967⟩⟩,⟨⟨(R u65 Z238 65),Z1273,(R Z2325 u125 125),Z3830⟩,⟨Z521,(R u126 Z1546 126),Z2653,Z3985⟩,⟨Z788,Z1894,Z2904,(R Z4077 u96 96)⟩,⟨Z1051,Z2102,Z3445,Z1051⟩⟩,⟨⟨Z332,(R u82 Z1328 82),(R u127 Z2420 127),Z3866⟩,⟨(R Z615 u75 75),(R u34 Z1715 34),(R (R Z2721 u55 55) u61 61),Z4018⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1942 98),Z2965,Z4111⟩,⟨(R u18 Z1089 18),(R u98 Z2154 98),Z3633,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1176 u95 95),(R u48 Z2228 48),Z3738⟩,⟨Z400,Z1424,(R u34 (R u18 Z2551 18) 34),Z3921⟩,⟨Z669,Z1790,Z2782,Z4043⟩,⟨Z948,Z2015,Z3112,Z4153⟩⟩,⟨⟨(R Z193 u66 66),Z1227,(R Z2274 u112 112),Z3787⟩,⟨(R u65 Z452 65),(R Z1494 u95 95),Z2630,(R Z3946 u96 96)⟩,⟨Z722,(R u98 Z1839 98),(R u127 Z2847 127),Z4062⟩,⟨(R u82 Z998 82),Z2065,Z3317,(R u82 Z998 82)⟩⟩,⟨⟨Z287,Z1282,(R u48 Z2330 48),Z3837⟩,⟨Z565,(R u63 (R u31 Z1562 31) 63),Z2680,Z3989⟩,⟨(R u48 Z792 48),(R Z1903 u97 97),(R Z2910 u128 128),Z4087⟩,⟨Z1058,(R Z2111 u97 97),Z3495,Z1058⟩⟩,⟨⟨(R u79 Z340 79),(R u82 Z1334 82),(R u127 (R u79 Z2427 79) 127),Z3895⟩,⟨Z627,(R u98 Z1736 98),Z2727,Z4023⟩,⟨(R u82 (R u65 Z862 65) 82),Z1955,(R u126 Z2992 126),Z4117⟩,⟨(R u82 Z1109 82),(R u98 Z2161 98),Z3680,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1129,(R (R Z2191 u47 47) u59 59),Z3706⟩,⟨Z345,Z1369,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3902⟩,⟨(R u79 Z647 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2745,Z4029⟩,⟨(R u82 Z902 82),(R (R Z1984 u47 47) u55 55),Z3001,Z4125⟩⟩,⟨⟨(R u65 Z126 65),Z1182,(R u48 Z2242 48),Z3759⟩,⟨Z405,Z1440,(R u98 (R u82 Z2586 82) 98),Z3926⟩,⟨Z701,(R Z1795 u97 97),(R u126 Z2793 126),Z4048⟩,⟨Z953,Z2021,(R (R Z3122 u123 123) u128 128),Z953⟩⟩,⟨⟨(R u65 Z221 65),Z1235,(R (R Z2300 u47 47) u61 61),Z3806⟩,⟨Z486,Z1500,(R Z2642 u123 123),Z3955⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),Z1854,Z2859,(R Z4069 u96 96)⟩,⟨(R u82 Z1009 82),Z2083,Z3327,(R u82 Z1009 82)⟩⟩,⟨⟨Z304,(R u18 Z1297 18),Z2362,Z3848⟩,⟨Z603,(R u31 Z1614 31),Z2693,Z3998⟩,⟨(R u79 Z804 79),(R u34 Z1911 34),Z2948,Z4099⟩,⟨Z1069,Z2117,Z3559,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1161,Z2207,Z3719⟩,⟨Z357,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2499,Z3907⟩,⟨(R u79 Z656 79),Z1763,(R Z2750 u125 125),Z4034⟩,⟨(R u82 Z909 82),Z1997,Z3015,Z4129⟩⟩,⟨⟨Z172,Z1202,Z2258,Z3763⟩,⟨(R u1 Z421 1),(R Z1445 u96 96),(R (R Z2616 u55 55) u59 59),Z3934⟩,⟨Z706,(R u98 Z1826 98),Z2802,Z4054⟩,⟨Z963,Z2040,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z963⟩⟩,⟨⟨(R u65 Z232 65),Z1265,Z2309,Z3826⟩,⟨(R Z510 u66 66),(R u126 Z1535 126),(R Z2646 u123 123),Z3982⟩,⟨(R (R u79 (R Z775 u75 75) 79) u95 95),Z1886,(R (R Z2884 u55 55) u64 64),(R Z4074 u96 96)⟩,⟨Z1021,Z2094,Z3385,Z1021⟩⟩,⟨⟨(R u79 Z328 79),(R u82 Z1322 82),(R u126 Z2374 126),Z3861⟩,⟨(R Z612 u75 75),(R u34 (R u1 Z1668 1) 34),Z2697,Z4012⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125),Z4108⟩,⟨Z1074,(R u98 Z2148 98),Z3619,Z1074⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1168,(R (R Z2222 u75 75) u123 123),Z3733⟩,⟨Z396,Z1412,(R Z2537 u97 97),Z3914⟩,⟨(R u79 Z660 79),Z1780,Z2763,Z4039⟩,⟨(R u82 (R Z916 u66 66) 82),Z2010,(R (R Z3094 u59 59) u64 64),Z4147⟩⟩,⟨⟨Z185,Z1215,(R Z2270 u112 112),Z3774⟩,⟨(R u65 Z441 65),Z1479,Z2624,Z3943⟩,⟨Z719,(R u98 Z1836 98),(R u127 Z2841 127),Z4059⟩,⟨(R u18 Z974 18),(R Z2062 u112 112),(R (R u126 Z3229 126) u128 128),(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1274,(R Z2326 u125 125),Z3831⟩,⟨Z522,(R Z1547 u96 96),Z2655,Z3986⟩,⟨Z789,Z1898,(R Z2906 u128 128),Z4079⟩,⟨Z1052,Z2103,Z3446,Z1052⟩⟩,⟨⟨Z333,(R u82 Z1329 82),(R u127 Z2422 127),Z3868⟩,⟨(R Z616 u75 75),(R u34 Z1716 34),(R (R Z2722 u55 55) u61 61),(R Z4019 u96 96)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1943 98),Z2968,Z4112⟩,⟨(R u82 Z1103 82),(R u98 Z2157 98),Z3637,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1177 u95 95),(R u48 Z2229 48),Z3739⟩,⟨Z401,Z1428,(R u34 (R u18 Z2557 18) 34),Z3922⟩,⟨Z671,Z1791,Z2783,Z4044⟩,⟨Z949,(R u48 Z2016 48),Z3113,Z4154⟩⟩,⟨⟨(R u1 Z205 1),(R Z1229 u96 96),(R Z2275 u112 112),Z3789⟩,⟨(R Z455 u75 75),(R (R Z1495 u95 95) u125 125),Z2632,Z3947⟩,⟨(R u79 Z752 79),(R u98 Z1840 98),(R u127 Z2849 127),Z4063⟩,⟨(R u82 Z999 82),Z2070,Z3319,(R u82 Z999 82)⟩⟩,⟨⟨Z293,Z1285,(R u48 Z2331 48),Z3839⟩,⟨Z569,(R u63 (R u31 Z1566 31) 63),Z2681,Z3991⟩,⟨(R u48 Z793 48),(R Z1904 u97 97),Z2912,Z4091⟩,⟨Z1059,(R Z2112 u97 97),Z3498,Z1059⟩⟩,⟨⟨(R u79 Z341 79),Z1337,(R u127 (R u79 Z2428 79) 127),Z3896⟩,⟨Z628,(R u98 Z1737 98),Z2729,Z4024⟩,⟨(R u82 (R u65 Z864 65) 82),Z1958,Z2994,Z4118⟩,⟨(R u82 Z1113 82),(R u98 Z2163 98),Z3682,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1156,(R (R Z2193 u47 47) u59 59),Z3710⟩,⟨(R u79 Z346 79),(R (R Z1388 u75 75) u95 95),(R (R u48 (R Z2460 u47 47) 48) u64 64),(R Z3903 u96 96)⟩,⟨(R u79 Z648 79),Z1746,(R Z2747 u125 125),Z4030⟩,⟨(R u82 Z903 82),Z1985,(R u126 Z3003 126),Z4126⟩⟩,⟨⟨(R u65 Z127 65),Z1190,Z2252,Z3760⟩,⟨Z406,(R Z1441 u96 96),(R u98 (R u82 Z2587 82) 98),Z3929⟩,⟨Z702,(R Z1796 u97 97),(R u126 Z2794 126),(R Z4050 u96 96)⟩,⟨Z960,(R u48 Z2025 48),(R u126 Z3221 126),Z960⟩⟩,⟨⟨(R u65 Z225 65),Z1256,(R (R Z2302 u47 47) u61 61),Z3808⟩,⟨Z497,Z1532,Z2643,Z3956⟩,⟨(R u79 (R Z772 u75 75) 79),Z1866,Z2871,(R Z4071 u96 96)⟩,⟨(R u82 Z1010 82),Z2089,Z3335,(R u82 Z1010 82)⟩⟩,⟨⟨Z307,(R u18 Z1303 18),(R u126 Z2363 126),Z3854⟩,⟨Z608,(R Z1632 u64 64),Z2694,Z4006⟩,⟨(R u79 Z805 79),(R u34 Z1916 34),Z2958,Z4103⟩,⟨Z1070,(R u34 Z2125 34),Z3560,Z1070⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1162,(R (R Z2219 u75 75) u123 123),Z3721⟩,⟨Z361,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2512,Z3908⟩,⟨(R u79 Z657 79),Z1764,(R Z2751 u125 125),(R Z4035 u96 96)⟩,⟨(R u82 Z910 82),Z2005,Z3071,Z4142⟩⟩,⟨⟨Z173,Z1211,Z2259,Z3764⟩,⟨(R u1 Z424 1),(R Z1446 u96 96),(R Z2618 u59 59),Z3935⟩,⟨Z713,(R u98 Z1827 98),(R u127 Z2834 127),Z4055⟩,⟨Z964,Z2043,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z964⟩⟩,⟨⟨(R u65 Z233 65),Z1267,Z2311,Z3828⟩,⟨(R Z511 u66 66),(R u126 Z1536 126),Z2647,Z3983⟩,⟨(R (R u79 (R Z776 u75 75) 79) u95 95),Z1892,Z2898,(R Z4075 u96 96)⟩,⟨Z1023,Z2096,Z3427,Z1023⟩⟩,⟨⟨Z329,(R u82 Z1323 82),(R u126 Z2375 126),Z3862⟩,⟨(R Z613 u75 75),(R u34 (R u1 Z1669 1) 34),Z2699,Z4014⟩,⟨Z830,(R u98 Z1936 98),(R Z2962 u123 123),Z4109⟩,⟨Z1075,(R u98 Z2151 98),Z3620,Z1075⟩⟩⟩,⟨⟨⟨Z88,Z1171,Z2223,Z3735⟩,⟨Z397,Z1413,(R Z2538 u97 97),Z3916⟩,⟨Z663,Z1781,(R Z2778 u62 62),Z4040⟩,⟨Z917,Z2011,(R (R Z3096 u59 59) u64 64),Z4148⟩⟩,⟨⟨(R Z190 u66 66),Z1218,(R Z2271 u112 112),Z3784⟩,⟨(R u65 Z449 65),Z1481,Z2626,Z3944⟩,⟨Z720,(R u98 Z1837 98),(R u127 Z2843 127),Z4060⟩,⟨(R u18 Z986 18),(R Z2063 u112 112),(R u127 Z3260 127),(R u18 Z986 18)⟩⟩,⟨⟨Z244,Z1277,(R Z2328 u125 125),Z3833⟩,⟨Z528,(R u63 (R u31 Z1557 31) 63),Z2656,(R Z3987 u96 96)⟩,⟨(R u48 Z790 48),(R Z1900 u97 97),(R Z2907 u128 128),Z4081⟩,⟨Z1053,Z2106,Z3458,Z1053⟩⟩,⟨⟨(R u79 Z334 79),(R u82 Z1331 82),(R u127 (R u79 Z2424 79) 127),Z3875⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),(R (R Z2724 u55 55) u61 61),Z4020⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1948 98),(R Z2990 u62 62),Z4114⟩,⟨(R u82 Z1107 82),(R u98 Z2158 98),Z3639,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1179 u95 95),(R u48 Z2230 48),Z3741⟩,⟨Z402,Z1429,(R u34 (R u18 Z2561 18) 34),Z3923⟩,⟨Z693,Z1792,(R u126 Z2787 126),Z4045⟩,⟨Z950,Z2018,(R (R Z3118 u123 123) u128 128),Z4156⟩⟩,⟨⟨(R u1 Z206 1),(R Z1232 u96 96),Z2276,Z3791⟩,⟨Z460,(R (R Z1496 u95 95) u125 125),Z2633,Z3950⟩,⟨(R u79 Z754 79),(R u98 Z1841 98),(R u127 Z2850 127),(R Z4065 u96 96)⟩,⟨(R u82 Z1000 82),Z2076,Z3321,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1286,(R u48 Z2333 48),Z3840⟩,⟨Z571,(R u63 (R u31 Z1568 31) 63),Z2682,Z3994⟩,⟨(R u48 Z795 48),Z1905,(R (R Z2933 u59 59) u61 61),Z4093⟩,⟨Z1063,(R Z2114 u97 97),Z3500,Z1063⟩⟩,⟨⟨Z342,Z1341,(R u48 Z2446 48),Z3899⟩,⟨(R Z639 u15 15),(R u98 Z1739 98),Z2732,Z4026⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1979 u47 47) u55 55),Z2995,Z4119⟩,⟨(R u82 Z1114 82),Z2170,Z3683,(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1158,(R (R Z2195 u47 47) u59 59),Z3716⟩,⟨Z349,(R (R Z1389 u95 95) u123 123),(R (R u48 Z2461 48) u64 64),Z3904⟩,⟨Z650,Z1751,(R Z2748 u125 125),Z4031⟩,⟨(R u82 Z906 82),Z1988,(R u126 Z3004 126),Z4127⟩⟩,⟨⟨(R u65 Z130 65),Z1191,Z2253,Z3761⟩,⟨(R u1 Z417 1),(R Z1442 u96 96),Z2594,Z3930⟩,⟨Z704,Z1799,Z2795,Z4051⟩,⟨Z961,(R u48 Z2028 48),(R u126 Z3222 126),Z961⟩⟩,⟨⟨(R u65 Z226 65),Z1262,Z2303,Z3810⟩,⟨Z501,(R u126 Z1533 126),(R Z2644 u123 123),Z3959⟩,⟨(R (R u79 (R Z773 u75 75) 79) u95 95),Z1867,(R (R Z2880 u55 55) u64 64),(R Z4072 u96 96)⟩,⟨(R u82 Z1011 82),Z2091,Z3339,(R u82 Z1011 82)⟩⟩,⟨⟨Z310,(R u82 Z1316 82),Z2364,Z3858⟩,⟨Z610,(R u34 (R u1 Z1663 1) 34),Z2695,Z4008⟩,⟨(R u79 Z808 79),(R u34 Z1917 34),(R (R Z2959 u123 123) u125 125),Z4104⟩,⟨Z1071,Z2140,Z3611,Z1071⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1165,(R (R Z2220 u75 75) u123 123),Z3722⟩,⟨Z383,Z1394,Z2513,Z3911⟩,⟨(R u79 Z658 79),Z1765,(R Z2752 u125 125),Z4036⟩,⟨(R u82 Z912 82),Z2008,(R (R Z3092 u59 59) u64 64),Z4144⟩⟩,⟨⟨Z175,Z1212,Z2265,Z3765⟩,⟨(R u65 Z437 65),Z1447,(R (R Z2619 u55 55) u59 59),Z3938⟩,⟨Z716,(R u98 Z1828 98),(R u127 Z2837 127),Z4057⟩,⟨Z966,(R Z2058 u112 112),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z966⟩⟩,⟨⟨(R u65 Z237 65),Z1268,(R Z2323 u125 125),Z3829⟩,⟨Z516,(R u126 Z1545 126),Z2652,Z3984⟩,⟨Z777,Z1893,Z2901,(R Z4076 u96 96)⟩,⟨Z1044,Z2100,Z3439,Z1044⟩⟩,⟨⟨(R u79 Z331 79),(R u82 Z1325 82),(R Z2377 u112 112),Z3863⟩,⟨(R Z614 u75 75),(R u34 Z1714 34),Z2700,Z4017⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125),Z4110⟩,⟨(R u18 Z1083 18),(R u98 Z2152 98),Z3632,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1174,Z2227,Z3737⟩,⟨Z399,Z1423,(R Z2539 u97 97),Z3918⟩,⟨Z664,Z1789,(R u126 Z2781 126),Z4042⟩,⟨Z938,(R u48 Z2013 48),Z3111,Z4150⟩⟩,⟨⟨(R Z191 u66 66),Z1224,(R Z2272 u112 112),Z3786⟩,⟨(R u65 Z450 65),Z1490,Z2627,Z3945⟩,⟨Z721,(R u98 Z1838 98),(R u127 Z2846 127),Z4061⟩,⟨(R u82 Z997 82),Z2064,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u82 Z997 82)⟩⟩,⟨⟨Z255,Z1280,Z2329,Z3835⟩,⟨(R Z533 u15 15),(R u63 (R u31 Z1560 31) 63),Z2678,(R Z3988 u96 96)⟩,⟨Z791,(R Z1901 u97 97),(R Z2909 u128 128),Z4083⟩,⟨Z1057,Z2109,Z3489,Z1057⟩⟩,⟨⟨(R u79 Z335 79),(R u82 Z1332 82),(R u127 Z2425 127),Z3881⟩,⟨Z625,(R u98 Z1735 98),(R (R Z2726 u55 55) u61 61),Z4022⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1950 98),(R Z2991 u62 62),Z4116⟩,⟨(R u82 Z1108 82),(R u98 Z2160 98),Z3674,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1180 u95 95),Z2232,Z3756⟩,⟨Z403,Z1430,(R u98 (R u82 Z2577 82) 98),Z3924⟩,⟨Z694,(R Z1793 u97 97),(R u126 Z2788 126),Z4046⟩,⟨Z951,(R u48 Z2019 48),(R (R Z3119 u123 123) u128 128),Z4158⟩⟩,⟨⟨(R u1 Z207 1),(R Z1233 u96 96),(R (R Z2297 u47 47) u61 61),Z3801⟩,⟨Z471,(R (R Z1497 u95 95) u125 125),Z2639,Z3951⟩,⟨(R u79 Z759 79),Z1850,(R u127 Z2852 127),(R Z4067 u96 96)⟩,⟨(R u82 Z1007 82),Z2077,Z3323,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1288,(R u48 Z2342 48),Z3842⟩,⟨Z588,(R u63 (R u31 Z1571 31) 63),Z2690,Z3996⟩,⟨(R u48 Z796 48),(R u34 Z1906 34),(R (R Z2935 u59 59) u61 61),Z4095⟩,⟨Z1064,(R Z2115 u97 97),Z3505,Z1064⟩⟩,⟨⟨(R u79 Z343 79),Z1344,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3900⟩,⟨(R u79 Z645 79),(R u98 Z1740 98),Z2733,Z4027⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1982 u47 47) u55 55),(R u126 Z2997 126),Z4120⟩,⟨(R u82 Z1115 82),Z2174,Z3684,(R u82 Z1115 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
