import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2082451 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12282380454) (lf 139104127639757) (lf 141838208024582)) (node (lf 14161207443) (lf 1581121) (lf 68726792364093) (lf 14161207443)) (node (lf 88521156264080) (lf 131955422757008) (lf 3375457) (lf 88521156264080)) (node (lf 11142112669538808283150) (lf 6241787937) (lf 138548935098396) (lf 11142112669538808283150))) (node (node (lf 13356032135) (lf 11584834533905444192282) (lf 132506990739664) (lf 13356032135)) (node (lf 88520954929301) (lf 6912811079) (lf 3326211) (lf 88520954929301)) (node (lf 100617059360903) (lf 14832836821) (lf 3457387) (lf 100617059360903)) (node (lf 12953428113) (lf 57731273252903) (lf 126456320278586) (lf 12953428113))) (node (node (lf 13624500363) (lf 35738221912093) (lf 68727597867061) (lf 13624500363)) (node (lf 12550643867) (lf 7181279307) (lf 3457327) (lf 12550643867)) (node (lf 32438747504683) (lf 729113) (lf 3375481) (lf 32438747504683)) (node (lf 11289668611578937106450) (lf 13282196222757367775272) (lf 138554572243056) (lf 11289668611578937106450))) (node (node (lf 79174434898054) (lf 106115557073053) (lf 2039929) (lf 79174434898054)) (node (lf 8117414155484147122316) (lf 14832738445) (lf 3178821) (lf 8117414155484147122316)) (node (lf 837765199746654346) (lf 1663131) (lf 1179664) (lf 837765199746654346)) (node (lf 12148170901) (lf 130307900334251) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 9799024774) (lf 35737953558581) (lf 139104396091565) (lf 9799024774)) (node (lf 99516339658901) (lf 11806208975238779568160) (lf 1711436585126035516) (lf 99516339658901)) (node (lf 1482921) (lf 63227623530515) (lf 3490145) (lf 1482921)) (node (lf 11745452199) (lf 193520221159456) (lf 1572928) (lf 11745452199))) (node (node (lf 900812294115631238) (lf 846779546229620890) (lf 1666395641519816786) (lf 900812294115631238)) (node (lf 720660063086346376) (lf 13423403142) (lf 3514795) (lf 720660063086346376)) (node (lf 819750800968704134) (lf 16443416725) (lf 3441009) (lf 819750800968704134)) (node (lf 16174817449) (lf 1612345298024710182) (lf 126456722931776) (lf 16174817449))) (node (node (lf 112710479093899) (lf 68723570745373) (lf 136905641320661) (lf 112710479093899)) (node (lf 51129237069837) (lf 15772246155) (lf 3359031) (lf 51129237069837)) (node (lf 58827831894059) (lf 8120901657) (lf 3219847) (lf 58827831894059)) (node (lf 102816485367955) (lf 136904835915977) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 10035389081661512728584) (lf 139100905906333) (lf 1693419988130267192) (lf 10035389081661512728584)) (node (lf 2214830105) (lf 183623811153990) (lf 3342667) (lf 2214830105)) (node (lf 1417261) (lf 6241820701) (lf 126453501706256) (lf 1417261)) (node (lf 16443154581) (lf 129758144315562) (lf 16443154581) (lf 16443154581)))) (node (node (node (lf 9597689991) (lf 66524279136281) (lf 1135039063399170220) (lf 9597689991)) (node (lf 3691192343) (lf 12953551008) (lf 139104597410012) (lf 3691192343)) (node (lf 56628540203047) (lf 16309182611) (lf 3342691) (lf 56628540203047)) (node (lf 11745468561) (lf 63229100089443) (lf 1982578) (lf 11745468561))) (node (node (lf 5033517067) (lf 102816283967642) (lf 134706483585203) (lf 5033517067)) (node (lf 972865490711117960) (lf 14564270279) (lf 3522833) (lf 972865490711117960)) (node (lf 2751782921) (lf 188022394601542) (lf 3539313) (lf 2751782921)) (node (lf 1080959579624636560) (lf 1044962122311188646) (lf 138551351017536) (lf 1080959579624636560))) (node (node (lf 1171471) (lf 139101174472891) (lf 134706483601589) (lf 1171471)) (node (lf 121506840682645) (lf 5167996941) (lf 3522875) (lf 121506840682645)) (node (lf 129204361732267) (lf 119311240331416) (lf 3473789) (lf 129204361732267)) (node (lf 133603213631667) (lf 136904835670185) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 7674566190327676371080) (lf 9298010295745849426076) (lf 136905574121688) (lf 7674566190327676371080)) (node (lf 35736342700049) (lf 663629) (lf 3490127) (lf 35736342700049)) (node (lf 11611234445) (lf 16980353237) (lf 138548129792016) (lf 11611234445)) (node (lf 31339772698647) (lf 68727060930667) (lf 31339772698647) (lf 31339772698647)))) (node (node (node (lf 11208351879) (lf 66524816023577) (lf 202317723697232) (lf 11208351879)) (node (lf 100615582834823) (lf 1745101) (lf 3129406) (lf 100615582834823)) (node (lf 127005338443943) (lf 7852433491) (lf 3457383) (lf 127005338443943)) (node (lf 16174669993) (lf 16242229475) (lf 105564793733166) (lf 16174669993))) (node (node (lf 11476787339) (lf 33539064504349) (lf 133605831098546) (lf 11476787339)) (node (lf 102814874558611) (lf 15638143177) (lf 3309861) (lf 102814874558611)) (node (lf 15637749927) (lf 1777753) (lf 3473779) (lf 15637749927)) (node (lf 63225878454323) (lf 66528037642343) (lf 131957099724906) (lf 63225878454323))) (node (node (lf 3154239499) (lf 139100906021037) (lf 139104664330421) (lf 3154239499)) (node (lf 6936696433977169445004) (lf 15906480331) (lf 3473729) (lf 6936696433977169445004)) (node (lf 102816082649227) (lf 14832787611) (lf 3441023) (lf 102816082649227)) (node (lf 1089971177462849682) (lf 1925227) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 10134659219) (lf 4362592303) (lf 2072701) (lf 10134659219)) (node (lf 88521223381137) (lf 7583965201) (lf 3424599) (lf 88521223381137)) (node (lf 1941677) (lf 16980353181) (lf 136349643374616) (lf 1941677)) (node (lf 11437260579666835947542) (lf 13429788191944845393964) (lf 11437260579666835947542) (lf 11437260579666835947542))))) (node (node (node (node (lf 1138823) (lf 12282380438) (lf 139104127639725) (lf 1138823)) (node (lf 12013756563) (lf 35738356260897) (lf 1711436585663037532) (lf 12013756563)) (node (lf 105563922071696) (lf 131955422724240) (lf 3408225) (lf 105563922071696)) (node (lf 1360121175480811558) (lf 5973352481) (lf 1425454) (lf 1360121175480811558))) (node (node (lf 84122371432583) (lf 103916399648939) (lf 1990771) (lf 84122371432583)) (node (lf 119307280507029) (lf 843847) (lf 3350935) (lf 119307280507029)) (node (lf 127005875364007) (lf 16443449557) (lf 3244397) (lf 127005875364007)) (node (lf 16174817453) (lf 1612345848116297798) (lf 131953878499386) (lf 16174817453))) (node (node (lf 7453250302387237781643) (lf 68723839311917) (lf 13724918087124272185396) (lf 7453250302387237781643)) (node (lf 12550627475) (lf 7181262859) (lf 3506479) (lf 12550627475)) (node (lf 58827026571307) (lf 8120901705) (lf 3424633) (lf 58827026571307)) (node (lf 102816619602099) (lf 136905372803303) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 95667176464522) (lf 139101174472877) (lf 66528306077785) (lf 95667176464522)) (node (lf 8117414157133615890572) (lf 15906480269) (lf 3293509) (lf 8117414157133615890572)) (node (lf 1053944579064430763) (lf 120960373571738) (lf 100065222246416) (lf 1053944579064430763)) (node (lf 16443154611) (lf 130307900137643) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 1543626759) (lf 35737953558569) (lf 139104127393965) (lf 1543626759)) (node (lf 117108525703317) (lf 1441187619047702560) (lf 139104664527069) (lf 117108525703317)) (node (lf 1482925) (lf 7718199315) (lf 3514795) (lf 1482925)) (node (lf 11745452175) (lf 193519952724000) (lf 1884262) (lf 11745452175))) (node (node (lf 1138699) (lf 103366643826858) (lf 1666395641519816754) (lf 1138699)) (node (lf 972865490711134356) (lf 15436669062) (lf 3547567) (lf 972865490711134356)) (node (lf 1035923583082487942) (lf 5973368855) (lf 3457393) (lf 1035923583082487942)) (node (lf 16174620817) (lf 128108608643239) (lf 128655746220096) (lf 16174620817))) (node (node (lf 95118293082253) (lf 106115557187765) (lf 136905641320629) (lf 95118293082253)) (node (lf 51131384569869) (lf 128656552321162) (lf 3424567) (lf 51131384569869)) (node (lf 58827026554891) (lf 136903762026649) (lf 3375485) (lf 58827026554891)) (node (lf 133603213615283) (lf 136904835915945) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 9731940489) (lf 9298023808194401697964) (lf 1693419988130136120) (lf 9731940489)) (node (lf 35736342732817) (lf 183623811153934) (lf 3359055) (lf 35736342732817)) (node (lf 3020251149) (lf 8389369933) (lf 128652524994576) (lf 3020251149)) (node (lf 1098981675319574676) (lf 1062978719843958954) (lf 1098981675319574676) (lf 1098981675319574676)))) (node (node (node (lf 11208302727) (lf 66524816023605) (lf 1974385) (lf 11208302727)) (node (lf 3691175955) (lf 178126521466952) (lf 139104597409980) (lf 3691175955)) (node (lf 56628540137479) (lf 133055135768722) (lf 3359079) (lf 56628540137479)) (node (lf 16174669997) (lf 194620672491619) (lf 2031736) (lf 16174669997))) (node (node (lf 10403029131) (lf 1548349) (lf 134156727894226) (lf 10403029131)) (node (lf 1269787) (lf 15638012103) (lf 3162395) (lf 1269787)) (node (lf 7046766631) (lf 188022394601494) (lf 3359091) (lf 7046766631)) (node (lf 1080969475229286544) (lf 127558852591782) (lf 128658296356966) (lf 1080969475229286544))) (node (node (lf 1140973579) (lf 103916399665309) (lf 139104933028053) (lf 1140973579)) (node (lf 121508719763613) (lf 6241787981) (lf 3350935) (lf 121508719763613)) (node (lf 102815948431499) (lf 1810643) (lf 3359103) (lf 102815948431499)) (node (lf 133602945163411) (lf 1117024664621465768) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 1812127763) (lf 9298023808193998979228) (lf 16712106216) (lf 1812127763)) (node (lf 2214797329) (lf 663625) (lf 3162451) (lf 2214797329)) (node (lf 15906218155) (lf 14832803997) (lf 1245208) (lf 15906218155)) (node (lf 34638307680295) (lf 68727060930637) (lf 34638307680295) (lf 34638307680295)))) (node (node (node (lf 13355835527) (lf 1531963) (lf 202317723664464) (lf 13355835527)) (node (lf 83573018345606) (lf 14228750536) (lf 3162371) (lf 83573018345606)) (node (lf 100616656707719) (lf 7852499029) (lf 3309929) (lf 100616656707719)) (node (lf 12953444497) (lf 16242262243) (lf 128655075131446) (lf 12953444497))) (node (node (lf 13624270987) (lf 68723570860085) (lf 2007157) (lf 13624270987)) (node (lf 10537361555) (lf 15638012041) (lf 3326245) (lf 10537361555)) (node (lf 1384585) (lf 729173) (lf 3506547) (lf 1384585)) (node (lf 32439284424723) (lf 62129454243913) (lf 136355146301546) (lf 32439284424723))) (node (node (lf 3154239495) (lf 139100906021021) (lf 1117027414004367540) (lf 3154239495)) (node (lf 8117288054694580748428) (lf 14832771277) (lf 3506497) (lf 8117288054694580748428)) (node (lf 129205167055019) (lf 14832722075) (lf 3473791) (lf 129205167055019)) (node (lf 1089973376486105234) (lf 59930564976683) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 12013707411) (lf 4228341815) (lf 68727329366109) (lf 12013707411)) (node (lf 106113677893785) (lf 7583965257) (lf 3473751) (lf 106113677893785)) (node (lf 15906349229) (lf 139103053717661) (lf 1277980) (lf 15906349229)) (node (lf 11437260579116744491030) (lf 139104396091627) (lf 11437260579116744491030) (lf 11437260579116744491030))))) (node (node (node (node (lf 1204359) (lf 12282282134) (lf 130307900154029) (lf 1204359)) (node (lf 14161436819) (lf 35738222010401) (lf 1711436585663037500) (lf 14161436819)) (node (lf 160532187676712) (lf 1728595) (lf 3440993) (lf 160532187676712)) (node (lf 1360121175480811534) (lf 193520221225040) (lf 1490998) (lf 1360121175480811534))) (node (node (lf 92919001391241) (lf 103916399648923) (lf 64329148555315) (lf 92919001391241)) (node (lf 119307817394327) (lf 581639) (lf 3449251) (lf 119307817394327)) (node (lf 127005338427527) (lf 16443482325) (lf 3375473) (lf 127005338427527)) (node (lf 16174653585) (lf 1612345848116297766) (lf 136351925076026) (lf 16174653585))) (node (node (lf 9887797121271134789642) (lf 68723839311901) (lf 13724936103172250435636) (lf 9887797121271134789642)) (node (lf 12550627467) (lf 1486246156249423882) (lf 3522863) (lf 12550627467)) (node (lf 58827831877675) (lf 8120901657) (lf 3449251) (lf 58827831877675)) (node (lf 100617462112403) (lf 132506789404873) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 95667176464518) (lf 139101174472861) (lf 66527500640313) (lf 95667176464518)) (node (lf 1318945) (lf 8707854109071898132620) (lf 3342661) (lf 1318945)) (node (lf 1053937981860438154) (lf 1810525) (lf 102264245534736) (lf 1053937981860438154)) (node (lf 12685058197) (lf 129758144512202) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 4764852231) (lf 35737953558553) (lf 1135039063399415980) (lf 4764852231)) (node (lf 954862087519248530) (lf 1441187619047669792) (lf 139104664527037) (lf 954862087519248530)) (node (lf 12081004712) (lf 1522279351851835410) (lf 3539297) (lf 12081004712)) (node (lf 96218677297294) (lf 1585317652275527712) (lf 1917034) (lf 96218677297294))) (node (node (lf 5033287691) (lf 103366643826842) (lf 1666395641519685682) (lf 5033287691)) (node (lf 972861642219094152) (lf 7047094345) (lf 3383707) (lf 972861642219094152)) (node (lf 1035927981128999046) (lf 5973270551) (lf 3482023) (lf 1035927981128999046)) (node (lf 16174817425) (lf 127558852821190) (lf 131954281152576) (lf 16174817425))) (node (node (lf 112710479126669) (lf 106115557187757) (lf 139104664576213) (lf 112710479126669)) (node (lf 121506840682651) (lf 1679437) (lf 3522871) (lf 121506840682651)) (node (lf 102816082665643) (lf 136903761928345) (lf 3391869) (lf 102816082665643)) (node (lf 133602810945683) (lf 136905372803273) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 14026940557) (lf 9298023808194401697948) (lf 1693419987324829752) (lf 14026940557)) (node (lf 2214830097) (lf 183623811121166) (lf 3440975) (lf 2214830097)) (node (lf 1417387) (lf 6241755165) (lf 131951059927056) (lf 1417387)) (node (lf 34638441930803) (lf 129207784521898) (lf 34638441930803) (lf 34638441930803)))) (node (node (node (lf 13355786375) (lf 35737953443865) (lf 1657386792527921232) (lf 13355786375)) (node (lf 3691175943) (lf 1679561) (lf 139104597278908) (lf 3691175943)) (node (lf 10847144907794660253702) (lf 1744981) (lf 3408231) (lf 10847144907794660253702)) (node (lf 12953444521) (lf 133606435250403) (lf 2064508) (lf 12953444521))) (node (node (lf 11476770955) (lf 35738222026781) (lf 134156727894194) (lf 11476770955)) (node (lf 32437539397651) (lf 14564335817) (lf 3178789) (lf 32437539397651)) (node (lf 1384615) (lf 188022394503190) (lf 3391859) (lf 1384615)) (node (lf 1466419) (lf 127008761233574) (lf 131956831289446) (lf 1466419))) (node (node (lf 1140973575) (lf 139100906021045) (lf 139104933028021) (lf 1140973575)) (node (lf 103914386137229) (lf 7315628109) (lf 3375425) (lf 103914386137229)) (node (lf 129205167038635) (lf 1810635) (lf 3383707) (lf 129205167038635)) (node (lf 133603213598867) (lf 1080992019110232232) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 5570224147) (lf 4362592315) (lf 16712106200) (lf 5570224147)) (node (lf 4362346521) (lf 925777) (lf 3342675) (lf 4362346521)) (node (lf 1548461) (lf 16980353229) (lf 102264782405656) (lf 1548461)) (node (lf 30239992635415) (lf 68727060930605) (lf 30239992635415) (lf 30239992635415)))) (node (node (node (lf 11208417415) (lf 11584834534455804051498) (lf 16175177961) (lf 11208417415)) (node (lf 100065692762246) (lf 1630279) (lf 3187075) (lf 100065692762246)) (node (lf 127005875314855) (lf 14564368595) (lf 3359083) (lf 127005875314855)) (node (lf 16174817455) (lf 1892455) (lf 131953610063926) (lf 16174817455))) (node (node (lf 11476885643) (lf 68723570860061) (lf 68727597867123) (lf 11476885643)) (node (lf 102814874558603) (lf 8560262142083443769480) (lf 3211559) (lf 102814874558603)) (node (lf 1908905) (lf 729161) (lf 3309941) (lf 1908905)) (node (lf 63225878470707) (lf 66528037642313) (lf 133057014022256) (lf 63225878470707))) (node (node (lf 96216999387275) (lf 106115557138589) (lf 1135041812513849524) (lf 96216999387275)) (node (lf 8117414157133615939732) (lf 15906513101) (lf 3522881) (lf 8117414157133615939732)) (node (lf 129204361715851) (lf 1728715) (lf 3506559) (lf 129204361715851)) (node (lf 1482805) (lf 1630362445917470762) (lf 1482805) (lf 1482805))) (node (node (lf 10403111059) (lf 4228341807) (lf 68727329366077) (lf 10403111059)) (node (lf 106113677893777) (lf 7583965201) (lf 3490135) (lf 106113677893777)) (node (lf 15906218125) (lf 139103053652125) (lf 102265050841116) (lf 15906218125)) (node (lf 100617327796375) (lf 132507057873101) (lf 100617327796375) (lf 100617327796375))))) (node (node (node (node (lf 1204363) (lf 100617260679318) (lf 139104396091597) (lf 1204363)) (node (lf 86321931657363) (lf 1441187619047702584) (lf 1711436585662906428) (lf 86321931657363)) (node (lf 1417385) (lf 7718215763) (lf 3473761) (lf 1417385)) (node (lf 1360121175480778766) (lf 193520221224992) (lf 1523770) (lf 1360121175480778766))) (node (node (lf 110511187435657) (lf 102816351084699) (lf 64329148424243) (lf 110511187435657)) (node (lf 119307817394325) (lf 127007083520135) (lf 3482023) (lf 119307817394325)) (node (lf 127005875298439) (lf 14832803989) (lf 3408241) (lf 127005875298439)) (node (lf 12953395345) (lf 1612345848116068390) (lf 138550948364346) (lf 12953395345))) (node (node (lf 86321394720907) (lf 68723570810909) (lf 139104933028083) (lf 86321394720907)) (node (lf 1286173) (lf 15772262603) (lf 3162419) (lf 1286173)) (node (lf 32438747488267) (lf 8120901705) (lf 3187075) (lf 32438747488267)) (node (lf 133602945179827) (lf 132506789404841) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 10035389081661512728588) (lf 139100905971869) (lf 1693419988130267224) (lf 10035389081661512728588)) (node (lf 35736342732825) (lf 5436432399) (lf 3162443) (lf 35736342732825)) (node (lf 1053944578930204810) (lf 8389369941) (lf 105562780467216) (lf 1053944578930204810)) (node (lf 16443220149) (lf 129758144512170) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 2617434119) (lf 66524816023607) (lf 1080994218401956012) (lf 2617434119)) (node (lf 1237015) (lf 12953559201) (lf 139104127525053) (lf 1237015)) (node (lf 1368103) (lf 16309199059) (lf 3162467) (lf 1368103)) (node (lf 12953444525) (lf 1859683) (lf 1966192) (lf 12953444525))) (node (node (lf 2885902347) (lf 103366643761306) (lf 1666395090623021106) (lf 2885902347)) (node (lf 972865490711134344) (lf 14027399367) (lf 3293453) (lf 972865490711134344)) (node (lf 1384489) (lf 5570617367) (lf 3506545) (lf 1384489)) (node (lf 1080969475363537064) (lf 127558852821158) (lf 136352327729216) (lf 1080969475363537064))) (node (node (lf 918828891648401546) (lf 106115557187741) (lf 139104664576181) (lf 918828891648401546)) (node (lf 103914386186389) (lf 6241755211) (lf 3391803) (lf 103914386186389)) (node (lf 96218878664843) (lf 136354006204616) (lf 3416479) (lf 96218878664843)) (node (lf 102816619585683) (lf 136905372803241) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 14026940553) (lf 9298023808194401632412) (lf 136905641238745) (lf 14026940553)) (node (lf 4362346525) (lf 1712209) (lf 3457359) (lf 4362346525)) (node (lf 12684992683) (lf 8389369885) (lf 133050571571216) (lf 12684992683)) (node (lf 31339772796967) (lf 1941613) (lf 31339772796967) (lf 31339772796967)))) (node (node (node (lf 10134610055) (lf 66524816023593) (lf 202317723697256) (lf 10134610055)) (node (lf 100615582834835) (lf 1745097) (lf 139104060407996) (lf 100615582834835)) (node (lf 100617059377319) (lf 6241820755) (lf 3424615) (lf 100617059377319)) (node (lf 11745435793) (lf 15705358563) (lf 102266258800686) (lf 11745435793))) (node (node (lf 10403045515) (lf 68723839311931) (lf 134156727763122) (lf 10403045515)) (node (lf 1270030489893355530) (lf 15638077641) (lf 3227941) (lf 1270030489893355530)) (node (lf 11342766217) (lf 188021991850006) (lf 3424627) (lf 11342766217)) (node (lf 32439284441139) (lf 1908841) (lf 138553901154406) (lf 32439284441139))) (node (node (lf 3154255887) (lf 103916399599773) (lf 136905641074869) (lf 3154255887)) (node (lf 121508719730837) (lf 14832738507) (lf 3440961) (lf 121508719730837)) (node (lf 129204227498123) (lf 1810587) (lf 3408255) (lf 129204227498123)) (node (lf 837769598330101906) (lf 1117024664621220008) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 5570256915) (lf 4362592311) (lf 16712007896) (lf 5570256915)) (node (lf 4362346513) (lf 663569) (lf 3359063) (lf 4362346513)) (node (lf 1417357) (lf 14832738461) (lf 131951596797976) (lf 1417357)) (node (lf 11437260579666835947558) (lf 13429734148749316948012) (lf 11437260579666835947558) (lf 11437260579666835947558)))) (node (node (node (lf 13355901063) (lf 11584834534455804051482) (lf 16175177937) (lf 13355901063)) (node (lf 1253401) (lf 598087) (lf 3195139) (lf 1253401)) (node (lf 127004935774343) (lf 16443416787) (lf 3391851) (lf 127004935774343)) (node (lf 16174669969) (lf 57731273482279) (lf 105565599039546) (lf 16174669969))) (node (node (lf 13624369291) (lf 68723839311925) (lf 68727597867093) (lf 13624369291)) (node (lf 10537361547) (lf 1663051) (lf 3359023) (lf 10537361547)) (node (lf 1400875) (lf 991321) (lf 3252619) (lf 1400875)) (node (lf 63225878437907) (lf 66528037642281) (lf 136355548954736) (lf 63225878437907))) (node (node (lf 96216999387271) (lf 139101174472885) (lf 1135043461982617780) (lf 96216999387271)) (node (lf 8117414157133615939724) (lf 15906611405) (lf 3547567) (lf 8117414157133615939724)) (node (lf 129205167022219) (lf 1728667) (lf 3539327) (lf 129205167022219)) (node (lf 12685058227) (lf 1630362445917274154) (lf 12685058227) (lf 12685058227))) (node (node (lf 12013723795) (lf 4228309039) (lf 68727329235005) (lf 12013723795)) (node (lf 106113677861009) (lf 114912656949392) (lf 3318163) (lf 106113677861009)) (node (lf 1433647) (lf 6241853521) (lf 105563585773596) (lf 1433647)) (node (lf 100617260679318) (lf 132507057873069) (lf 100617260679318) (lf 100617260679318))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6a2e1c2f505d1 0x155428945c5856a 0x17262aa84d48b8f 0x13722e5c15f0011) (w 0x173614684dd8956 0x135c2e7c5450a85 0x150c2a285288ba3 0x17561ca83ac8ba7)) (q (w 0x141225fc555097d 0xe2c2a1c5430a8a 0xee423345d788d6 0x12b42a984988bb3) (w 0x17762aa85008bb7 0x14042efc5550aa5 0x178e1c585e18932 0x15a62da82fd0ad1))) (q (q (w 0x163c2f2c2fd0ac1 0x138c27f84b88bcf 0x14622f4c293020a 0x17ae1d48519894e) (w 0x15022f6c1d30011 0x176424c85df8bbe 0x5c01d80088bdf 0x17ce2aa85248be3)) (q (w 0x56c0c645f58aa6 0x26409082048bef 0x17ee2ae84988bf3 0x17f62c1815b0b0d) (w 0x6122ccc27d0b31 0x160c2c385ff8292 0x9e413a85968c03 0x180e19f85e28b2f)))) (q (q (q (w 0xa341c584650835 0x119626a85010a4a 0x131a0eac1d50011 0x8dc14344c78a8e) (w 0x144e2f985128c0b 0x181e0b781730925 0xeba304c3fb0841 0x153c281460b8246)) (q (w 0x12b42a5460d8a9a 0x183e13a828a895b 0x136c308c50b0a11 0x13be29684ee8c27) (w 0x142c27846158ab6 0x129625284ca89e3 0x22265c27b0b0d 0x2ee05d8617817e))) (q (q (w 0x1262267c54f099d 0x5e424b45598ab2 0x186e309860e8c33 0xb2430ec3110011) (w 0x188625384c08c3f 0x11aa264c5550991 0x151427c46238ba2 0x13de2aa84f689f3)) (q (w 0x156a312c2750b11 0x130624c84c10a5a 0x12ac2624627830e 0xcd427c84ec898b) (w 0xdd414d44ed85da 0x18ae19f85928c53 0x1532316c4f70a01 0x4e4086462f8a9e))))) (q (q (q (q (w 0x12a428483888c63 0x18ce0ca810c8953 0xa4a31ac18f0219 0x9fc2c2463789c2) (w 0x128c25d427f8b06 0xdc0c644a3820a 0x18e613b85848977 0x18d231dc44708e9)) (q (w 0x5b4115463d832a 0xf4115463f849a 0x184c1454641845a 0x19160ad83e88c87) (w 0x13aa323c39507cd 0x192e28086498aaa 0x13ea238c44708e1 0x13ee19a83a70a32))) (q (q (w 0x232326c13d0219 0x35e0f2832701ae 0x161a193c1df0401 0x18f2327c58304fa) (w 0xeca328c123064e 0x48c0c646538246 0x8dc11a85808cab 0xa2c2e485528b03)) (q (w 0x195e12285c98932 0x19662c482790b05 0x162c2c783b9074d 0x196c289841a8cb7) (w 0x196e2c5858f0772 0x12ee0ac84bb045d 0x19762c883910b19 0x36a32fc1e10119)))) (q (q (q (w 0x196c2c9466186ee 0x1576285855c8cb7 0x92c331c1c30455 0x25c0e782028ccb) (w 0x129e253852a8ccf 0x14ae01f83e90735 0x19a60b7817b07d1 0x76228ec5550a39)) (q (w 0x8ac335c22f0106 0x14de2a285368cdb 0x14942aac5550a65 0x12b625685328cdf) (w 0x126a299c16d0219 0x425a86718a8e 0x50c0a58673820a 0x52e21e85928287))) (q (q (w 0x150229ac54f0a69 0x165233ac42b0aaa 0x126c000414b8296 0x5b40b2449b893a) (w 0x149e3178526893b 0x59a33bc43b0909 0x163a33cc18d02da 0x1f4004467b87e2)) (q (w 0x12ae25584d08cfb 0xfb2268c3ef0909 0xa3201cc0390076 0x10ec215467f841e) (w 0x13ae2f984ea8d03 0x17ce21d82330929 0x1242341c2fd0835 0x83c2c4468587f6)))))) (q (q (q (q (q (w 0x97c0d3810c8d0f 0xdc61b886288d13 0x1252314c19d0b1d 0x1482345c3650876) (w 0x6f410f45218a5a 0x147e2a7851e8a5b 0x125a346c31f0625 0x1a46119868f87de)) (q (w 0x1082349c4ab0439 0x151c2794695878a 0x151c27344f389c2 0x1a5e128849489cf) (w 0x106234cc3f10911 0x151428b469b87e2 0x151611e857e8a2f 0x11da2bfc10b0365))) (q (q (w 0x4f423b469d876e 0x433884e08d3f 0x74411844e18526 0x1a86126822e8ce3) (w 0xaa2351c3230921 0x190c1c346a58562 0x1a9e17e838a8c87 0x80a354c50b0a5d)) (q (w 0x177c23546ab838a 0x1ab621e85df8932 0xeca357c5e1070d 0x116a157c2b7055e) (w 0xa22218c1e30862 0x18b41c546238c46 0x3ec14846b1866a 0x78c0f3822a8d67)))) (q (q (q (w 0x1ade09a818c8d6b 0x8ba284c6a90a11 0x11c02146a98466 0x19c60af86708d73) (w 0xe2a1e3c3c7075d 0xd241c346bb85e6 0x12642ae84fc8d7b 0x126235fc3350abb)) (q (w 0x5cc0b046c18aae 0x1b161b786ae8d87 0x1aca363c11b0409 0x153c2ab46c9849e) (w 0x153e24c854d8a9a 0x1aca272c4e50525 0x152c242455784ca 0x104408f83c68d97))) (q (q (w 0x5cc1f6411f821a 0x3d435843c78822 0x17741c246cd8122 0x144c1d145538aa6) (w 0x142c27e4513882a 0x12642a6848889fb 0x15360af81d48a17 0x13322eec4ab0abd)) (q (w 0x7e42af84cd89be 0xbd420c46cf8932 0x80c00e812a8da3 0x17d424c412b8402) (w 0x1964128864e8beb 0x1b561dc83a28da7 0x1b5e28284f90665 0xeba36cc3cb08ed))))) (q (q (q (q (w 0x10d236dc3cb023a 0xaa236ec44b038e 0x1b7e1d683af0042 0x75a370c0e50715) (w 0x111c24846e38446 0x4fc15f83e88dcb 0x1ba609c83d48dcf 0x10da375c43b090d)) (q (w 0xe12376c44b038e 0xa4a316c3350c5a 0x78c22f44e389c6 0x119a377c4330872) (w 0x154c24c46f18a86 0xa4e27982928aa7 0xe8a279c5dd0931 0x13cc10f45dd876e))) (q (q (w 0x1bce1b2838489e7 0x2237ac2a30b85 0xf0c21046f780fe 0x185630a84988df3) (w 0x1bee101801d0401 0x1b1a32fc07b0cbd 0x9d430246c78132 0x180632786008c0b)) (q (w 0x2366c3410d99 0x127c00044a18942 0x127e25a81048003 0x41225ac4b70209) (w 0x157c24c41058972 0x12662ad8498896f 0x143a258c4df0961 0x151c25944b98a8e)))) (q (q (q (w 0x62a480008967 0x12ba25ac53f0969 0x13fc27144af89fe 0x128626984a089bf) (w 0x14aa218c31f0861 0x5d408644d3807a 0x13fe01e816489c7 0x1062287c5db09a9)) (q (w 0x6a4086452b8bea 0x10e22a3c1a30a7f 0x128a18fc435063e 0x149c24245498486) (w 0xa322afc4190ab7 0x5142f446fd8a1e 0x1c0612884968dff 0x1452381c3f10a55))) (q (q (w 0x143c14445158c5e 0x1c1e1f784188e0b 0x146a384c0910665 0x264004451b89be) (w 0x1c3612e810c8e17 0x17a2387c1a30352 0x6c2388c3f507e6 0x1052389c29102ea)) (q (w 0x10ec23a471587e2 0x1c6615183a28e2f 0xa6a2a9c2f50aa5 0x1a8a1bdc37b06fa) (w 0x69408646a38642 0xfc4241471b8356 0xfde29183f68e3b 0x10aa38fc1e30459))))))) (q (q (q (q (q (q (w 0x1bba390c1bd071e 0xe541f24723872a 0xb4c16782e88e4b 0xb400584a08e4f) (w 0xc32005c2ed05d2 0x1ca6198833500ea 0x1d4186800b09e9 0xb2a03ac331066a)) (q (w 0x4d4086430d85b2 0x1cae153800889eb 0x1cb61fe82c707c9 0xbb4174802d0589) (w 0x1cbe3068386805b 0x10f438e4731890e 0x31416483628e3b 0x1cd627b83328e67))) (q (q (w 0x1cde1da82b3075d 0x8b236bc6d7070d 0xae430447398182 0x2f4117473b856a) (w 0x183a39fc15f0e7b 0xcc23a0c2370a1e 0x55411747438546 0x8023a3c24d0e8b)) (q (w 0x17cc144474983a2 0xdbc1c445f38bbe 0xddc1b9829a8e97 0x1d3621d847286ef) (w 0x1d3e01684e70c6d 0xbd43a8c4a90bf5 0xf0628d83c08ea7 0x122228dc4eb0831)))) (q (q (q (w 0x84094460d8c1a 0xe2a3aac3af075a 0xce423a47578672 0xe123adc6af0eb3) (w 0x1b7a3aec3670676 0xa6a3afc3ad0562 0x11da3b0c34d0696 0xb6c2e247638786)) (q (w 0xf3423b42db8642 0x1d9622a84728b8b 0x1d9e22a82550929 0x8b23b4c0c30011) (w 0x4323b5c2530386 0x9a424b476d8db2 0xf3c23b476f8806 0x1dce01280ae8ee3))) (q (q (w 0x4323bac3d10219 0x7c35247778386 0x1dee29b85588ef3 0x10e23bec44b08e9) (w 0xdc4372477f8622 0x1e0e0bd84948f03 0x1c323c2c5090711 0xbd438a470d84c2)) (q (w 0x1e1e09e83d48e2b 0xa6a121c2430ce5 0xd04384467388a6 0xbf407683888e13) (w 0x1e2e28484188f13 0x1a8c1a7478d8712 0x121a1a7c3fb0e76 0x150c1c346a3887a))))) (q (q (q (q (w 0x1cee12f810c8a87 0x1a2614881a10d11 0x7e23c7c2630e75 0x3140044791884e) (w 0x110a3cac0c30f27 0xa42221c4df0a7a 0x1124219479784a2 0x1054284838a8f33)) (q (w 0x1bc6378838a8f37 0x106a3cec299081d 0xbf4353879f8a12 0x1e8e130810c8f43) (w 0x11d23d2c1b50401 0x11bc21047a788aa 0xe1a3d4c4070922 0x432306c36f0c1a))) (q (q (w 0xc8c22e47ab8496 0x1a9a3d7c4730f5b 0x4323c5c2fd0f16 0x1cc23d8c1a70342) (w 0x3b439847b386de 0x7b40e0473186de 0xe4c214842b0612 0x128c24f8511098e)) (q (w 0x4f41eb41c18e22 0x110421f87108613 0xefc1de81c08853 0x17641248247047a) (w 0x1c74241846b08ce 0x14042aa843d090e 0x14142e785030c5e 0xbec1de841a8383)))) (q (q (q (w 0x129c1db841a848f 0x7404080088493 0x9141b7864285f7 0x131e0ad8230887f) (w 0x1c42282c50f0c09 0x4321dec3bd077e 0x8c21dfc25704a6 0x8ba321c22f03be)) (q (w 0xc7421947b58182 0x57402147b78646 0x1eee0ad822e8f73 0x12523dec3950f6d) (w 0xd941c347bf83be 0x1f0e0e5822a8f83 0xf1a3e2c25d0521 0xa6a1e3c725072a))) (q (q (w 0x1ef43af87c78572 0x112c21a47bd872a 0x9343d547c98396 0x8bc041822a8f57) (w 0x1f3601b80088f97 0x15ea3e7c2df07d1 0x8f42bd47d181da 0x1f4e21c8590847b)) (q (w 0x4a23eac1230409 0xeb61d683b50272 0x183e11a80eb0c1d 0x1b0e1f686c307c9) (w 0xe3634d85090719 0xedc21d855b082d 0x7da2adc47708ea 0x5ec20847d7837a)))))) (q (q (q (q (q (w 0x6400d83b48fb3 0x87408787a48037 0x1e9626284ab0306 0x9ec0db823b0439) (w 0x8ee2058496836f 0x11ca13dc3910855 0x1b8c1f547db8f8e 0x124424982d703be)) (q (w 0x10cc04287db0802 0x11d43db8447086a 0xb641f642d7888e 0x15c2b043eb87ce) (w 0x1f7615182ec8dc7 0x1e6a3c3c2b90f0d 0x1e1c239479b85ea 0xc35283ac8fbf))) (q (q (w 0x1e6c2c747e182c2 0x2a4072879b876e 0x4941da801f002a 0x7843f0815d0012) (w 0xf2c1a8810d0396 0x1d7c1f78405052a 0xd7439283c707da 0x10d4219808505ae)) (q (w 0x563ef87b70672 0x1edc00a872d0fb5 0xffe1ff83e6802b 0x15ea00ac01508e9) (w 0x1f6e2c4840581de 0xfac1f387d9045d 0x1a4e34984b68fb3 0x5740c647df846e)))) (q (q (q (w 0xfbc1b287008fc3 0x132e26585848fc7 0x43231cc6390b11 0xc9422d47e5829a) (w 0x16543f3c4970926 0x19d633a84688fd3 0x7442c8865d0296 0x144a3f5c593036a)) (q (w 0x26410345138546 0x150c23542078242 0x16662cc859e8a87 0x16a23f6c7370551) (w 0x171c1d245a98546 0x1fc612c866c8fdf 0x19e23c1c7830921 0xf9a3f9c18d02a2))) (q (q (w 0x106a3fac1510806 0x165c2cc47858f0a 0x16660c8810c8b2f 0x15ba3fbc2f70715) (w 0x124a2b7c571087a 0x15c27647f9888e 0xa42276c2a305f2 0xb7c20747fb8496)) (q (w 0x1254249815b0ffb 0x18e43fd863c8fff 0x1fec086480184fe 0x20160ad83ec9007) (w 0x1ff624987fd0929 0x15ea403c2fd0831 0x3cc3c5480986de 0x174004480b8692))))) (q (q (q (q (w 0xfa42c6480d80be 0x20460b9810c901f 0x664409c1930219 0x205e0ba822a902b) (w 0x5441ff481983a2 0x11d415c86e89037 0x1ba423b481d88e6 0x207422e8323052e)) (q (w 0xc0414a83028dd3 0x1ad40c482008603 0x19642c3881503c6 0xc0e14082750c72) (w 0x79c35a803d0459 0x48c25d481f83c6 0x208e17a83889043 0x1ed2412c3b9082d))) (q (q (w 0x1a4420c482784b6 0x141c26e84a70516 0x13d2348c38b0a1a 0x125a414c4210812) (w 0x954249482b86e2 0x10743b2482d88aa 0x122c210441d905a 0xf3c3b882db08e6)) (q (w 0x20be1e7847285b7 0x20c610680f50df9 0x161420387610ae6 0x1722419c2810c72) (w 0x96c41ac57b01de 0x20cc41bc4970466 0x10aa419c2810c72 0x6d441cc65d0ef6)))) (q (q (q (w 0x4d41d782010b16 0x16441e783fb0736 0x111c419843b106e 0x196216dc2db105e) (w 0xb6e14082db0332 0x11dc16d81a90b11 0xb6e20e810d079e 0x43220ec8390b21)) (q (w 0x17a2417c7710f4e 0xe8c0a282150542 0x135428c83dd0512 0x126435782d30a3e) (w 0x39c2f186c10bb6 0x97c32e857b0b12 0x12543db823304ce 0x1d8414d8573062a))) (q (q (w 0xce424883ef080e 0xe5c1e681dd076e 0x162c23786850b1a 0x67431241458786) (w 0x10cc2c842158c9e 0x162407786ae8543 0xa6c203849304be 0xd941bd83210af6)) (q (w 0x11bc0868215028a 0xb6c2c383cf079a 0xf720a2c82f0672 0x19740a486c10a3e) (w 0x20542c585830c9e 0x108441483af07de 0x163423984470736 0xe2a10ac5870c12)))))))) (q (q (q (q (q (q (q (w 0x20ac11980f70c36 0x162415a82ef0672 0x1c6c0d4841f0ac2 0xb6c08682150b0e) (w 0x5143b28145105e 0x70c0ce827e828b 0xc5632e858a842b 0x121a20fc3650d5d)) (q (w 0x99c24a44218a9e 0x18260a483dc8a9f 0x4640eb80070d85 0x112c2a6810d023a) (w 0x186e1ca84330872 0xeba342c135075d 0x4643f64765827a 0x1041ca810d02c2))) (q (q (w 0x1d5415982a88f6f 0x74c3db810702a2 0x7361ca8005039a 0x8f2159c20503ad) (w 0x1144159423d81c2 0xb1c14d830f0866 0x241538021003e 0x7360208395039a)) (q (w 0xa9c086813d0dbd 0x7340e581d502aa 0xa6a0e6c041072a 0xa9c30e42b3858e) (w 0x73421c831f0566 0x220e6c3950082 0x100c27a461d8592 0x10cc21c86ef03c6)))) (q (q (q (w 0xa5c15387370c3e 0x1ede1ca81cd07ce 0xf5a414c0050551 0x47c36f810707fe) (w 0x114422688290012 0xf9c164830f0866 0x7341f587b70536 0x5e408641cd872a)) (q (w 0x20a60e382028f6f 0x10cc228844d023d 0xc2208fc299061e 0xaa408f829b0e5a) (w 0xfb439281730dbe 0x60a08fc395039a 0x160c32783098982 0xfb409f815d02be))) (q (q (w 0x47c39b810f039a 0x122c1b144c1872a 0x10cc21c86ef0106 0xa9c26080090622) (w 0x734392811f052e 0x5cc3b6411f872a 0xa9c30f872507da 0x47c22583950562)) (q (w 0x1c941e58810839b 0xa6c15986df07d6 0x112c2248395039a 0x8430d41cd823e) (w 0x5cc08683cb075e 0xace08f83950e4a 0xebc3aa80210bd9 0xfac16382b28983))))) (q (q (q (q (w 0x47c22584490536 0xd9411e42b3872a 0x5ec2a58483090a 0xf9c2ed83ef02fa) (w 0xe5408384c102a2 0x1ec2c384cb0eda 0x240ea81d30106 0xacc15883c9054e)) (q (w 0x10ec22581cd0872 0x20e2ca811f072a 0x73621a81c70029 0xd7436141d5872a) (w 0x8f61ca84330fe6 0x43411e81d10029 0x8436f83cb03aa 0x21400482a70036))) (q (q (w 0xe540418433086a 0x181c3234021823e 0x71c36d810d0806 0xe5422382d7086a) (w 0x75616483ec8107 0x47c041802102ae 0xf2423b423d872a 0x1b6c11e810c854f)) (q (w 0x8f61ca811f038e 0xa6c15886d90f6d 0x75c2a683e707d6 0xc1ca84490896) (w 0x47c0418021000e 0xe5411e8015047a 0x187c1f6423d823e 0x47c04180210006)))) (q (q (q (w 0xace1ca823d0872 0x55c08683cb0d09 0x8f421a844b0566 0xe5408f80830042) (w 0xff41e2829a8043 0xf5c14a83c68107 0x112c08fc44f0106 0x4340e38435063e)) (q (w 0x5740ab8725075a 0xed409c80030082 0x55e01085d5072a 0x58404281250011) (w 0x112c3e48433086a 0x240928160847b 0x10cc21a80850396 0xacc228811e8567))) (q (q (w 0x5cc1f1810d047a 0x17541ca83b50272 0xc2208fc1570042 0x4fc087858304fe) (w 0x114437782fb0406 0x8f415981e3089e 0x841da81570216 0x49430f42d7872a)) (q (w 0x114422786ef05ae 0xed4085823d0566 0x1c940ab8021072a 0xd9424b411f823e) (w 0x4e408f853282af 0x842ea8395076a 0x176c2928416823f 0x10d40e381cb0996)))))) (q (q (q (q (q (w 0x100c2c7810d089e 0xed409c83b707f6 0xf9c1f780210baa 0x104211ec395023e) (w 0xf9c11e83eb02f2 0x10ca11ec395023e 0x20c0868451061e 0xed409c823d07fe)) (q (w 0x47c1f380210baa 0x11dc2c94021872a 0xce408fc33f0107 0x9b4085826e847b) (w 0xe442f5849884db 0xace10d84ca84df 0xb5e19f83410af1 0x8021d6c19b0ac1))) (q (q (w 0xd042b943c583c6 0xffe2928414878f 0xe9220ac4ad0909 0xe5c21c44498a2a) (w 0x158417e87848873 0x120e0ce858f0336 0x814100807f03b5 0x130608b810c895b)) (q (w 0x26401482bb023d 0x4340f280ab0162 0xa440ca818f0336 0x11542ca411f8672) (w 0x120c0c7836f021a 0x164c1db8475032a 0x3ec2bd833f047a 0xf1c19c811f01ca)))) (q (q (q (w 0x193c13a85890996 0xbf43a5411f8436 0x3fc07d85610af6 0x4f411e451581ca) (w 0xa44130825d021a 0x15e6171804e8a9b 0x37407184970066 0xbac373858c8067)) (q (w 0x1b8c17b8601030a 0x175632785830ac2 0x17ae2c580210b21 0xb5a2f6c2a30d61) (w 0x612303c33908ee 0x126416286210062 0x17843ae863709ce 0xa7c2fa841907e6))) (q (q (w 0xbd430a82eb05da 0xf0614f83c0858b 0x158230ac24f0521 0x93c0eb40f781ee) (w 0xb1230dc07b0cbe 0x1062162c2f50e06 0x154c29283650d1e 0xa6a30fc2f50bb6)) (q (w 0x224058445788ae 0x116622c829a8c43 0xd42310c7610c41 0x1a1614a86378532) (w 0x1f12361c0f70b11 0x78430d46db81f6 0x10fe077843e8c37 0x1d021e0c2a30781))))) (q (q (q (q (w 0x9d43ef46df84ea 0x1b9e13b883084eb 0x19213ec27d0f49 0x1722031c0630006) (w 0x15c1764065846a 0x10d2377c2a305ee 0xbfa18fc31f08be 0xc2c27042ff8c6e)) (q (w 0x1c9600b82048c6f 0x20723a0c62f0d31 0x86c327474b8246 0x1e963a582048edb) (w 0xf5e1d7873707ad 0x58239bc2f50bd9 0x1ede1f383e50082 0x1db417e83ad0c49))) (q (q (w 0x1f260e28200875b 0x1f7e23981e30405 0x43c0f1881d0cb5 0xeb420982050406) (w 0x6540c7810d0faa 0x196e159876d0c4a 0xa7415186530b15 0x184437082909057)) (q (w 0x162c151865a8dc3 0x196e159876d0faa 0x37404b80990c2d 0x15ec2b9870d0112) (w 0x39407680f306ca 0xacc08f86b10c5a 0x63c086819b0ac2 0x23c3b68625032a)))) (q (q (q (w 0x106c370852e8c2f 0x20ac2c583b70ca2 0x47c32d86170546 0x1894159876d075a) (w 0xf9c1f58410823f 0xeb63f683b48567 0x1db408f86290c49 0xfae03e822c823f)) (q (w 0x199427fc4ff0459 0x26a30bc24b0216 0x80c1f58201003a 0x193c10a824b04fe) (w 0x207c0f54625833a 0x7400486250142 0x854101820107d6 0x9fc327824b0522))) (q (q (w 0x1eca10ac547033a 0x15ec2c8814b067e 0x125a312c5950b26 0x4741cb46298812) (w 0xc7e0e88749063e 0x1212316c1730455 0x11261f883910892 0x196e2e0843d0b79)) (q (w 0x105a370c1890cc9 0xe441dc842b0cde 0x4340f187388edb 0x164c19c819508ea) (w 0x15cc2b0880b0f16 0x8542c780e504fe 0x200431c80fb01fa 0x56c3da47ed8996))))))) (q (q (q (q (q (q (w 0x129c34d880b8b1a 0x39413f83890a0e 0x3f42b082fd0466 0x163c26588010af6) (w 0x1fb2415c639042a 0x1204060822f029a 0x132c13f857b1056 0x1642415c36f0466)) (q (w 0xbd42c7482f8296 0x18e4419c2151063 0x20be23c882e906f 0x1c6241cc6b508e9) (w 0x164238cc58b0cba 0xe3c31e842b0396 0x56c11583e7036a 0xfbc1f8847d0b1a))) (q (q (w 0x14042aa823304fe 0x132c40080e51046 0x18e410a858f1056 0x208c28384a70832) (w 0x132c40080e505ea 0x20ac31c82150b1e 0x20ae17e878c88fb 0x200241dc1250731)) (q (w 0x20f62658639051e 0x191441e8361045d 0xfbc1f8858d02b6 0x8542c784cb04fe) (w 0x1d5c2ad483d8c72 0x132c23e880101ca 0x20f420c852f0c22 0x20bc31c82150b1e)))) (q (q (q (w 0x20dc086855f0396 0x8542c7818f032a 0x9fc41e847d0c72 0x18e414784cb0456) (w 0x1fb22adc4cb1002 0xa3c13f818f107a 0x1d5e31c84cb1002 0x20023dac24f0f69)) (q (w 0x8542c784cb0a2a 0x39441147ed8c72 0x8542c784cb1002 0xbf41c4482f8c72) (w 0x15ec1b7882e906f 0xc1438447578eae 0xdbc2bd80c106c6 0xf7c34c82bf06ca))) (q (q (w 0x140c27b851d0c5e 0x8542c787570a02 0x4fc41e847d0c72 0x132c2ad815b0b1a) (w 0x1d0228ec58504fe 0x1fb42bd850306de 0x163428e857301f6 0x163c23e855b02b6)) (q (w 0x18e413f8801042a 0x1ddc30b447d8996 0x69c0d084cb821a 0x3fc148451d8336) (w 0x9142c488070ac2 0x129c31786990466 0x156e1f885070a06 0x1c260d381a11005))))) (q (q (q (q (w 0x39407787418b12 0x161c28a87088eaf 0xedc11e47ed823e 0x154425384171007) (w 0x1fb42c482450d32 0x1e242b08757070e 0x47c2c383f10ab6 0x156e0bc87768aa3)) (q (w 0x5e4091839907cd 0x4741cc47578cb2 0x1fb60e887770566 0x5e401f84d307c9) (w 0x11e43f687570e8e 0x161c0af847d03a2 0x104c2c68757823e 0x14541dc879e8fdb))) (q (q (w 0x162c37480af0b26 0x48409380130cb2 0x11e40fe87ed0012 0x15cc33383390826) (w 0x161c23e81c303a2 0xc94399479f823e 0x161c23a845d0d1a 0xcfc2c987ed823e)) (q (w 0x1e7c10280990012 0xce423c81d10386 0x47c2c3847d0cce 0x15cc2a8858d05ea) (w 0x20be06282308f3f 0x80c04c800902be 0x163423e86670f3e 0x47c2c385730aa2)))) (q (q (q (w 0x3bc3a085608f3f 0x161c3d9873101ca 0x1c242b04731823e 0x1642076c0e501da) (w 0x3b42c44741886e 0x46c0ff40ed81de 0x2407f80990362 0x55401e80c30522)) (q (w 0x8ac116858902b6 0x161c23e8233048a 0x18dc2c841ff823e 0x10ec1828319086e) (w 0xa7c152802b0dae 0x23c04c83350012 0x18341f986670406 0x140427b81ff0e62))) (q (q (w 0x163420980ed070e 0x15cc08f85870aa2 0x49c374402b88fa 0x1d820ffc099040a) (w 0xb2439987ed0f9e 0x81404786d7060a 0x7fc004815f0eae 0x3b41c381c10b26)) (q (w 0x7440e181cf0b22 0x15442c6879f0056 0x161c23e84790826 0x2052015c573023e) (w 0x161c10a86590386 0x564417847d023e 0x47c2c382150cb2 0x164c18184748383)))))) (q (q (q (q (q (w 0xce410a8589067e 0xc662fc800883ff 0x19640e084138cce 0x11f4015858f042a) (w 0xae2b9811f0b0e 0x164c31786eb08e9 0xce4411833f0a06 0x95c11745518b1e)) (q (w 0x7fc2a846378eee 0x161c0ac80bd0d52 0x149c34d41ff823e 0xe643ec45278d32) (w 0x163c293858d0ce2 0xa0c02e8655033e 0xe0c2a685890d86 0x11e40ac81ff01ca))) (q (q (w 0x47c2c380bd08fa 0x15320ffc02b0af6 0x15cc0ff865901f6 0x161a0ffc02b0af6) (w 0xe62141c11f0d92 0x19c43ec803b0caa 0xe341f7858d0c8a 0x158436182fd0f16)) (q (w 0x19640ac847d08f2 0xe0e2c7811f0b0e 0x65c1c6c6370461 0x8a2293c159017a) (w 0xe0a114c2530386 0x19640ac8229102a 0x11f408f8587017a 0x7fc14186590a4e)))) (q (q (q (w 0x15cc08f858708fa 0x63205ec02b0af6 0x104c23e405f80be 0x2f42b9811f0b0e) (w 0x2f43648658817b 0x161c2b9802b0af6 0x1ed432c402b823e 0x1dda05ec11f0b0e)) (q (w 0x11f40ffc1a1034e 0x164a114c11f0b0e 0x8cc35184870e9a 0x106c1db82910507) (w 0x141c28184a70c5e 0x1584080878905fa 0x27c05e857b0452 0x196410a858f0056))) (q (q (w 0x161c23e81d10b22 0x46c100409f823e 0x8ac125824d021a 0x2408f858708fa) (w 0x1cf204fc659013e 0x47c2c380bd849e 0xfc1f442298cb2 0x10642c683ef045e)) (q (w 0xbf428384a70d36 0x11f40ff85610f12 0x8542c7811f0b0e 0x196408f85870456) (w 0xfe04f82290af6 0x1644281862f0505 0x4f42b087490f12 0xa3c0868709026a))))) (q (q (q (q (w 0x15ec01f824b049a 0x47c2c3847d0452 0x27c32c82150b1e 0x10a42538246807f) (w 0xd241c387b30a0e 0x43409780e90466 0x8542c7824d0496 0x27e08f85870cb2)) (q (w 0x8c2114c1d10455 0x91e0e7820300fa 0x47c2c3847d007e 0x164c21b86e8807f) (w 0x18343d9809f0876 0x804040811d0682 0x15ec08680e90406 0x8cc127824b049a))) (q (q (w 0x73c32c821508f2 0x20608f858708fa 0x8b403e820308f9 0x47c2c3847d039e) (w 0x1c72040c02b0102 0x15ea04fc3490e5e 0x161c07280e90c2a 0x13d2141c659023e)) (q (w 0x11f410086170c7e 0xe0e32c811f0b0e 0x4f43c5833908ed 0x14742c987770ac2) (w 0x7442c8809f02da 0xfc408f858708fa 0xe0c10a858f0b1a 0xac01f82830cb2)))) (q (q (q (w 0xecc00f8204813f 0x119c2c583b7024e 0x7410143838bb2 0x80a214c1d10e92) (w 0x149e00e811b0eee 0xecc17e85ed0b15 0x69c09e83410ac2 0x8143bb808f003e)) (q (w 0x55400485270402 0x161c23e809f02be 0xfc0408283023e 0x196410a858f0056) (w 0xfe284869a8057 0xe643ea85f10ca9 0x5e432283e71032 0x20608f858702b6))) (q (q (w 0xe6a04fc7770401 0xa7415f83b50c8a 0x5e402882ed05d6 0x1662141c14d031a) (w 0x80423981c30796 0x142617c85610246 0x163c2a6c3c308e5 0x161c41986590a12)) (q (w 0x13ac1414509823e 0x6442b085090d06 0x53409181750452 0x432141c11f0b0e) (w 0x47c2c386170c7e 0x14261b083e889d7 0x14242c683f10f15 0x8bc07281790672))))))))) (q (q (q (q (q (q (q (q (w 0x5b408f858702ea 0x85440a86588aa3 0xa442a885608bdb 0xf54141865903fe) (w 0x124c2ca85ed0b1e 0x4f404f817502f2 0xedc08f85870386 0xa0e10084750572)) (q (w 0x15ea2a8c3450ae5 0x1e7422d45f18182 0x1fba22dc7fd0fce 0x11a433a854103e6) (w 0x163c2c283b90cba 0x1ff422785910876 0x63c086819d04a2 0x161c23e8595032a))) (q (q (w 0x7ce31c827f023e 0x164c0f983d70b15 0x1ff4227839b0312 0x6540c7810d04a2) (w 0x161c23e859502b6 0x18e413f819d023e 0xe6c0c483d683e7 0x43412887fd089e)) (q (w 0x16540ad8195031e 0x67408f858708fa 0x10aa234c63904fe 0xee432e841b0cde) (w 0x7cc0f684690b16 0x10ec227859105fa 0x163c2c2815b0ffa 0x63c0868251033a)))) (q (q (q (w 0x16540cd8561032a 0x18e408f858708fa 0x1e220f6c59304fe 0x6742c7853b0c22) (w 0x120a0f9c63904fe 0x7cc215878b08c6 0x15ec1ad83ed071e 0xfbc1b280cd0b22)) (q (w 0x12543fe81b50396 0x1ad4117822b0926 0x6742c7859303da 0x434128880101ca) (w 0x66c2b08195031e 0x47c2c3847d0b2a 0x20aa0f6c27f0c72 0x20b43b383ef06ca))) (q (q (w 0x654086856103da 0x3942ca818f0336 0x200423e819d0b1e 0x47c2c3863904fe) (w 0x7ce18a842a83db 0x161c18ac357045d 0x7fc080435b823e 0x11a61e8855a88c7)) (q (w 0x102c23ec13d0eed 0x120e0f6811f0b0e 0x11dc24184690535 0x1254229822b03da) (w 0x47c2c3835b092e 0x5e41f6840e88d3 0x8bc2c4830306c2 0xa42181c11f0b0e))))) (q (q (q (q (w 0xa541a6830308c6 0x125c24a81ed0456 0xc0e08f858706b6 0x1844231c2f50715) (w 0x163c32e842b0a76 0xc0c14d84070802 0x8ac0da859101da 0x125c24a84530876)) (q (w 0x8a41cc858b06b6 0x15ec08f858703da 0x1c92181c4690672 0xad423b40198032) (w 0x209c18142b5856e 0x158215bc11f0b0e 0x163c07281ff0f16 0x194c32c82150522))) (q (q (w 0xf2423b83390562 0x7b408f85870536 0xec400f82a88563 0xe6c1e5811d040a) (w 0xa5420584010eee 0x114c1f782b70562 0x8ac1ad8495092e 0x47c2c381ed0452)) (q (w 0x5c35283b2852b 0x81432a83cb0db2 0x96408686d3022e 0x47c2c3829504aa) (w 0x1a7c08642a983da 0xa5412a82590563 0x193215bc11f0b0e 0x161c14a825504b2)))) (q (q (q (w 0x18443534303823e 0x1974075842b0a76 0x17432280eb8ac2 0x164408f85870076) (w 0x65c075435b8672 0x1624004835b0bee 0x163c12d857b04a2 0x1fc3a4859105b6)) (q (w 0x45c10081b5040a 0x95412c810d0da6 0xaa42c5811f0b0e 0x123421d82b70672) (w 0xa540f6830308e6 0x7b400c818c81d7 0x1b4c086811701d6 0x161c14a825504b2))) (q (q (w 0x1eba075c1ed023e 0x161c3a482010386 0xa5607581ed023e 0xac1b780bd0af5) (w 0xae32c811f0b0e 0x2f600480eb0b2a 0xaa60e881c308b9 0x3ac3d688190219)) (q (w 0x1ad408f858703da 0xa5405e811708e6 0xa5608f858703da 0x80215bc1210319) (w 0x1eb4154810b0a4e 0xa5421484730646 0x3ac0f6811f0b0e 0x207410a8658852b)))))) (q (q (q (q (q (w 0x11bc1418121024e 0xa0a16dc29503da 0xa0e0f6829508de 0x165205ec2db0179) (w 0x11bc3a580eb0382 0xa5416d8009017a 0x161a05ec28303da 0x2f423a811f0d6a)) (q (w 0x6415b41c1902a 0x5d4410428383da 0x205c154829707aa 0x24075811f0b0e) (w 0x11dc0f681c10506 0x70605e8475017a 0x161c0e088390219 0x1a7a0e0c0bd023e))) (q (q (w 0x7060e08283817a 0x7c015c02b0011 0xa560e080eb0b2a 0xa541da85090735) (w 0x5e43a482050d42 0xaa414b83d5013e 0x161c07584750402 0x2f40f68477023e)) (q (w 0xa0c0e08659042a 0x1ba4093802a813f 0x1994086824d0452 0x165408f8587013e) (w 0x196410a81ed01d6 0x161c12382830382 0x7b2015c1ed023e 0x27e08f8587048e)))) (q (q (q (w 0x13d205ec0170f99 0x743c940eb8496 0x161c118809f0406 0x7060f68201023e) (w 0x1c6201cc0390bed 0x158434185250b8e 0x161c01c818d00ba 0xe640f68117023e)) (q (w 0xac2c9858b0772 0x2400c86b6848f 0x91e0f6809f048e 0x191417683ef0a35) (w 0xec1cd829d05f2 0x2430586530ac2 0x14400b813d032e 0x161c10282470caa))) (q (q (w 0x7b408b809f023e 0x9643bb88150b1e 0x7040f681c303a2 0x203a123c11f0b0e) (w 0xbe42af83ef07e2 0xa0e01d805d0ac2 0x8cc14180190011 0x1644123814b0b2a)) (q (w 0x20542c7802b03a2 0x161c0f681c10386 0x1db2141c09f023e 0x17dc2c5858d07e2) (w 0x20542c782830caa 0x16540e181b50b26 0x7442c882470296 0x47c2c381ed0382))))) (q (q (q (q (w 0x64c2c742838056 0x14e428c83a50772 0x162c040865d0856 0x43c08b81230eee) (w 0x164c123814b0506 0x16440da809f0056 0x161c0f681c103a2 0xacc2c64081823e)) (q (w 0x162c1cc83b90892 0x164c0f6810f023a 0xac2c8814b0b2a 0x91e32c82150b1e) (w 0x15542a5836f0d45 0x161c3ec838f0856 0x196410a8593023e 0xac2c8814b0b2a))) (q (q (w 0x1d942c542838af6 0x152c2aa842b0cba 0x16341cd83f1090a 0x163c3bb82470506) (w 0x93c12685950296 0x20432c86d3042a 0x6d40e882250b22 0x7b408f85870382)) (q (w 0x1122040c2330056 0x43408e858b0772 0x854126824b0b1e 0x8cc0f6811f0b0e) (w 0x161a123c43d021e 0x2040f6811f0cc6 0x163c14ac5ed0507 0xa5e01585930772)))) (q (q (q (w 0xb6e22d81790fcd 0x14e425387150b2a 0xac2c6865d0856 0x7b404082290b22) (w 0x6d4141811f0b0e 0xa5c14a858f0382 0x173c19f85d88383 0x1f9c1f784170a52)) (q (w 0x204114802b0b26 0xa0c08f858703da 0xa0e14b82950b1e 0xa5e159817907cd) (w 0x204114839d0732 0xa5408f858703da 0x1f520e0c2830382 0x27c0f68655017a))) (q (q (w 0x81400f83b4817b 0x7b40e0858b024e 0xfbc1f887e88507 0x8bc1418792852b) (w 0x70c1004283813e 0x85432c8123102a 0xbe60f6811f0b0e 0x20408f82830b0d)) (q (w 0x2642a883828507 0x201c2b0430383da 0x7b408f858703fe 0x2f432c84d307de) (w 0x10ac29c84a7045e 0x8a42c88283071e 0x163c11581b503da 0x2040e0858b05f2))))))) (q (q (q (q (q (q (w 0x81205ec11f0b0e 0x2f400481270606 0xe3c21585550a82 0x163c11581b50506) (w 0x164c0e0858b05f2 0x8a42c8809f0056 0x47c2c381ed0102 0x10ec1ab8494813f)) (q (w 0x164404f814b045e 0xac0f680810452 0x19f2015c11f0b0e 0x89c1008203003a) (w 0x7b408f8587007a 0x11f410040818056 0x73c116409f8242 0x7b404f8009017b))) (q (q (w 0x161c32c8159029a 0x27e040802b023e 0x47c2c380bd03d9 0xce41c340bd8102) (w 0x165424b847706ca 0x18441ee83ef07e2 0x4fc29c853b0a42 0x1d3421541c18056)) (q (w 0x161c0ad858d0382 0x7062c7802b023e 0xee410c82db0fd5 0x158407881c10b26) (w 0x1ddc2f681970b1e 0x48410081b50386 0x162c32e80bd0012 0x104c2b9809f0c16)))) (q (q (q (w 0x5640a6858903da 0x19640ad839b0b22 0x27e015811f0b0e 0xedc19c82a309f5) (w 0x39c312847308ea 0x9540f382530af6 0x43c08b808f021a 0x104c10082030ae6)) (q (w 0x5640a6858903da 0x196404f82230466 0x2f6015811f0b0e 0x162c073c1230401) (w 0x7b404f8223017a 0x47c2c3802b0cb2 0x48c17d8438813f 0x27c0e887490406))) (q (q (w 0x161c32c815902b6 0x27e01581ed023e 0x204116816f01d5 0x27c015811f0b0e) (w 0x1272040c1ed0402 0x27c3bb814d0e8e 0x7b4040802b044e 0x27a05ec11f0b0e)) (q (w 0x7b404081c30c7a 0x13b2075c11f0b0e 0x160c10a858f0aa2 0x27c0ff856101d6) (w 0xecc2c5808f0d8e 0x2408d8205003e 0x161c0f68081039e 0x3c605e813d023e))))) (q (q (q (q (w 0x164c23b833909d9 0x7c1d9858b01e2 0x8542c78205011e 0x160c0e780090236) (w 0x158405e813d01d6 0x161c040809f03fe 0x163a040c1ed023e 0x2f604f821505fa)) (q (w 0x57c04f851d03d9 0xac040811f0b0e 0x80205ec0bd0ac2 0x165418f8591048e) (w 0x8b430b8251021a 0x54c0ac809f03da 0x2040af858d007a 0x1184015811f0b0e))) (q (q (w 0x3c608e83ac81d7 0x162c1dc865d0a25 0xe6c3bb80bd01e2 0x163c11181c3052a) (w 0x3ac0af858d03a2 0x854040800302a6 0x161c0f6802b013e 0x26a05ec461023e)) (q (w 0x4d423b8205014a 0x8b41488777027a 0x80409a84ea81d7 0x2f42c980eb0446) (w 0x57c0ac8153007a 0x27c0408003000e 0x47c2c381ed0056 0xf9c2a584d08057)))) (q (q (q (w 0x206015841d0bb6 0x15ea05ec7af08ed 0x1d2076c24f01da 0x92c29f40758546) (w 0xac3a940f1849a 0x70621d84208237 0x16541b780ed0235 0x163c127857b04a2)) (q (w 0x842c640ed81e2 0xf2c05e40f18b22 0xef41a184668237 0x6f40fc42158e22) (w 0x91e20a842a8453 0x512126c2550459 0x111c23942838346 0xbe608f87d6852b))) (q (q (w 0xa4217dc25f0521 0x68c39d43038e76 0x47c24c431f8352 0xd6e08f84f28687) (w 0x7ea1c1c5270409 0x1ce08f80730376 0x221d2c2e30821 0x740f3881f07d6)) (q (w 0xec60f182010406 0x6ba1f5c3f10c11 0x1bf2038c0710276 0x1b841004413841e) (w 0x63c0ca810d0eee 0x10761b384de882b 0xa1a11fc23f0a91 0x22210c46d0ba2)))))) (q (q (q (q (q (w 0x1a62214c7770d8e 0x65c08644398702 0xd9c27244498322 0xd1c35d445d86d6) (w 0x10761b5841c868f 0x49e09380990409 0x452233c4230959 0x4f41eb400f801e)) (q (w 0xb541fc4115875e 0x17402387b885ab 0xeb2023c0bf0592 0x12d41fb43af8036) (w 0xff416383e887ef 0x11a617b875087f3 0x55a237c36f0ea1 0x10641c4815787de))) (q (q (w 0x136426d84a70c22 0x120e3b0847688fb 0x1346203849d879e 0x1252269c11f0a59) (w 0xfbc33b44eb888e 0xd6a00ac647002a 0x12dc26681bb00e6 0x7bc0c14073823e)) (q (w 0x47c25b84c50a0a 0xe5400a418384ea 0x47c0a48692802b 0x1d8420087808377) (w 0x2140eb44ed869a 0x13ce1c7868083af 0xfa2123c3ef048d 0x46a27dc16d02f2)))) (q (q (q (w 0x46e27d81af0212 0xa520d7c0970011 0xdea284c63b0f0e 0x18ec14a84eb0572) (w 0x146e19c869c8a27 0x11da28ec10f074d 0x106a294c3c9069a 0x149419c852d8d3a)) (q (w 0xbd42ed861f0a73 0x74e0e9877e8a77 0x178a08bc1170959 0x15e4070454985ee) (w 0x15560ac873c8aa3 0x18ac2adc02b0a91 0x3822afc56101ca 0x5c612b838d02e2))) (q (q (w 0xcfc01586c50af5 0x171e0b9822e8af3 0x3942c985790b29 0x157e2af857981f2) (w 0xa32189c31306c5 0x8fc14545d18416 0x178c3a8833d08ba 0x176c26a85d105ee)) (q (w 0x158407285d18056 0x16542c280f90bdb 0x4e40b887768bef 0x11cc05280a7040a) (w 0x5c408640a788ea 0xd407041718d8e 0xe640404035845e 0x88c08683cb0b16))))) (q (q (q (q (w 0x2401a823304ae 0x1eb4045847702e2 0x70c053843b0552 0xd633381b503a2) (w 0x294086813908ed 0x80c100825304ae 0x17dc0608035045a 0x1d6a01ac5950abe)) (q (w 0xac040c1c10056 0x29e2bd824506de 0xd42af80e50b2a 0x17e0ad805e806b) (w 0x3942bd82450101 0xbcc358417184ee 0x1d820e0c29f067a 0x3940534223858e))) (q (q (w 0xd601a8588814f 0x165440484690ac1 0x3fc07d80e508d3 0x2b415d802881f7) (w 0x7b407d4029827a 0x157e0b686a083db 0x151c2c782fd0ea1 0x3ec01a45f78386)) (q (w 0xf2c1d940358056 0x17462e885608c17 0x17b62c485ed0b29 0xd942f680f902e1) (w 0x16142c48595006a 0xe1c2e6850c82e3 0x164c19f820f0b9b 0x18e42c4858502e2)))) (q (q (q (w 0x5c601a836501ca 0x34e06980cd0459 0x15822f6c3250551 0x156e07c80e50ab6) (w 0x27c1b280e50eb5 0x27e01a81710bda 0x1a8c122855b0af5 0xcfc1c385030c5e)) (q (w 0x7442c8809f0b26 0x16540b8836501ca 0x15e204fc0350b12 0x27c0698103014e) (w 0x27e01a85950b12 0x39401585f70ac1 0x7b401a80ff06ca 0x3b411640a7813e))) (q (q (w 0xd404f8357014e 0x27e15c8350806b 0x29e23a84730642 0x13a069c0910ae5) (w 0x21c0b280e10802 0x125c0ec8173000e 0x1fc056417189d6 0x18ec22981d90cbe)) (q (w 0x4343d3802508ea 0x107c24b41ed8f4e 0xc8611985c88573 0x10b220fc5f50835) (w 0x1904004442d8ef6 0x44431345038df6 0x11ac34583868ab7 0x135c26d85cf0c22)))))))) (q (q (q (q (q (q (q (w 0x15e612c862c89af 0x125c21d83650a85 0x5c411645438926 0xde412d80c10ece) (w 0x13aa0b8c103104e 0x13741b8828b0466 0xedc1a684170a62 0x111c1f784730c76)) (q (w 0x5cc18a87828bdb 0x5cc335431584b2 0x5943e541738216 0x1ff422a81d9000e) (w 0x2141b145f782e6 0x123c20781d905b2 0x17dc12c8255044a 0x444151826e810b))) (q (q (w 0xdd43b081ec85b3 0x123e3fc86e504b2 0x8b227fc4ff0455 0x1d122fbc49706ae) (w 0x17b42c7460d84b2 0x3942238315028a 0x5ce12c81728bdb 0x5143b084010109)) (q (w 0x3e42f6817303da 0x5ce0b6822e810b 0xbd434845ed84b2 0xce41a6858f06e2) (w 0x30c2f681ed028a 0x214416848f03b2 0x17a2042c0f901ca 0x90419e833b06da)))) (q (q (q (w 0xe2c41182090416 0x1374308828d0516 0xbd420c85310a5e 0xfbc2bc81450b1e) (w 0x106c401838a83db 0x136426d84a70c22 0x5142c782f50516 0x7b42fb823304b2)) (q (w 0x16242c2857b010a 0xd4072817101f2 0x5c612c85c6810b 0x17b41ab82590c51) (w 0x1e9c1a68370891f 0xf8c0b2452f8ece 0x10c40b883630082 0x30424a822d092e))) (q (q (w 0x15e6413837904b6 0xa322e3c20f0e09 0x83c2c782f508fa 0x11f62c983210b0a) (w 0x17a62ef868b0d5d 0x89c24a86b50e35 0x10c41b1422786ae 0xd942e64431892a)) (q (w 0x8bc0b280410862 0x13fc19f820f044e 0x95438d41658b0a 0xfec2c98165044f) (w 0x150a0b2c47d0812 0x161419f820f044e 0x3940b2847d0b26 0x2142bc81030b12))))) (q (q (q (q (w 0xf8c1864085806a 0x125c34683630082 0x96c060849509d6 0x163a0b2c82706f2) (w 0xf4433942278a76 0x1e9c23b8475021a 0x6ac086430d8ec2 0xfec20484ff0386)) (q (w 0x18c410243e3844e 0x123423a8473014a 0x9561f1825904aa 0x1ddc04c81530ded) (w 0x11dc01383d1015a 0x8bc04687610536 0x17dc1ab8375064a 0x199c0b284970926))) (q (q (w 0xb241f4408d905a 0x106c28d838a86eb 0x136426d84a70c22 0x2321e8c2f50516) (w 0x23607282550642 0x162212ac0990705 0x199c0b28103011a 0x1f9a046c035010a)) (q (w 0x8b408681d102e2 0x814293800882cb 0xd5c06286190e16 0x172c22d43838cce) (w 0x5940b886c70356 0x8b40e881c30fce 0x5963338383045e 0xc820b8c2a30d7d)))) (q (q (q (w 0x162401a816501ca 0xd404685790206 0x57c22d4085810a 0x1964042408d845e) (w 0x59617a8784810b 0x1c7a0b9c25702e5 0xda4272432184a6 0x171c2c9436986da)) (q (w 0xd941c443838b0a 0x1026223859087c7 0x161a1b4c4a306d1 0x8cc0ab4431810a) (w 0xbf42e4852b0ea2 0x116e31d859082af 0x11f607c80650af5 0x123607286df0b29))) (q (q (w 0x163c0a282690c51 0x40c2b0837902ae 0x165c218848d01ca 0x6940a24103810a) (w 0x8d41e8858f02af 0x123408180f90af6 0x2142cb80e50862 0x158419f85488207)) (q (w 0x40c07283d18b26 0x39423e80850b2e 0x21604285970b0e 0x1622081c4ed0c75) (w 0xfec24b4085810a 0xce41bf852c8863 0x11f60e584fe86ff 0x36423a82e10ec1)))))) (q (q (q (q (q (w 0x224129832101ba 0x101c16e807081b3 0x1d843c0840b05c6 0x8ba038c63b069a) (w 0x93216ec25902a6 0xe32170c10d0eee 0x95c27a42e382da 0x1dac0e88749045a)) (q (w 0x1b1c171810c8643 0x8fc22e42e38ed6 0xe360f1810c847f 0x43405ec13d0179) (w 0x115c23a440b82a6 0x12363108761004e 0x99c246837d0929 0x171414d44d988aa))) (q (q (w 0xc9406e44ed8ec2 0x11d43ba829b0116 0x12343b0826b08ee 0xdcc04580da81bb) (w 0xc9604480a884d7 0xaec09581fd015d 0x11d4229829b0a52 0x8ea057c76108ee)) (q (w 0x12b211dc26906fa 0xaee23b863b0272 0xce04482670065 0xa521b9c2bb0219) (w 0x80c10281db0272 0x2402480db0146 0xdf41b9810d0d8e 0x81409b80a88093)))) (q (q (q (w 0x1240438097021a 0x2bc28984ac8093 0x42c08382690476 0x43400983248147) (w 0x2be04c86c7040a 0x2ec02484d90065 0xde4051830d015e 0x12626b828c8067)) (q (w 0x110a051c0890155 0x13406e40ab855a 0x6f41ad404b8096 0x824049814281b7) (w 0xbd438140dd8416 0xf0c3af8762826f 0x50e07786568273 0x163c38d81a508f9))) (q (q (w 0xfb214ac58d026e 0x4fc1c7822f06c2 0x44415183090752 0x146414a80210b16) (w 0x4e42c540218932 0xe6c09b82d90b1e 0x2a214ac5910b1a 0x21c03f810d004a)) (q (w 0x8b411781d902aa 0x15ea06cc0c101b2 0x8414a80d90286 0x1b8c010c58504f2) (w 0xa1a06cc5870b2a 0x137422080930486 0x83c25b85df0d9e 0x6d40e5810d025e))))) (q (q (q (q (w 0x15ec060822d02e6 0xcfc356843f0b22 0x16142ca8593041e 0x16402d80d90b0e) (w 0x1b0c2e8405984f2 0x161c2c285950042 0x1012010c0850b06 0x164c11784130182)) (q (w 0x61409f85870b0a 0x8413c84b7098a 0x86042858300b2 0x7ec0fb809501b9) (w 0xc2409f822b036a 0x16613c84b7099a 0x125c07781d903d9 0xd5c061857b09d6))) (q (q (w 0x43202dc2790182 0x1fe418a87fd09a2 0xeb2061c52f088e 0x30c1cd81d9000a) (w 0x43c297805b045a 0x104a002c1110b16 0x142c98579080a 0x162c6827900b2)) (q (w 0x83c2bd80ef0091 0x1662c98579067e 0x76403d807f0151 0x1834086802500e2) (w 0x14bc02d822d000a 0x160c13c86e300b2 0xbd420d402580a2 0x96042802480e3)))) (q (q (q (w 0xfbc11e86f3092d 0x149420d86d1076e 0x130c25f82f50c22 0x4fc0a281850b1e) (w 0x14bc02d822f0c1a 0x161413c800500b2 0x161c2c18585004a 0x102c00440058042)) (q (w 0xc2408782050132 0x15ec060822f027e 0x140c0e881c30286 0x8633382790b2a) (w 0x162a012c1d10b21 0x10ac171865d075a 0xe6c184843d021e 0x6d40e8813f0b22))) (q (q (w 0x14dc060822d045e 0xcfc21f857b0ab2 0x165413c80210b26 0x73c0aa842880b3) (w 0x1cfc060822d045e 0xcfc21f857b00b2 0x8413c85950b26 0x89c24781448043)) (q (w 0x9041b4405984f2 0x1abc1a38213042e 0x15ec07785e90b92 0xcfc2ed85010af2) (w 0x8413c80590b26 0x1600285870b06 0x86107833f08d9 0x10e202cc5dd08ed))))))) (q (q (q (q (q (w 0x1c0c2ed85c90a96 0x13a4016405b84f2 0xfd41f983c10946 0x1b4420d820b0412) (w 0x1374292875d050e 0x12dc2ed84f10c22 0xbd402d82790bf6 0x1ee119859508c2)) (q (w 0x108435683b90bd5 0x164a03fc20f067e 0x16c2c6807f00f6 0x8cc2c182790b1e) (w 0x94c38d407b8b2a 0x17240a180f70af6 0x160c13c807f8466 0x1ee2c2807b0b2a))) (q (q (w 0x202061c50f050d 0x3662bd880901de 0x1ec2c340dd8b2a 0x9e441a407b800a) (w 0x160c0a1c25b0466 0x176c29c855282ab 0x5542c3417385ea 0x36203dc07b000a)) (q (w 0x1654119827904ae 0xb2408d839881b3 0x1634190840b0566 0x1654119858f00b6) (w 0x199c06c82550012 0x160c002825300f6 0x4d415482008237 0xf3c3b884730696)))) (q (q (q (w 0x141df80c10236 0xec43ac411b80f6 0x46c2bd8273087e 0x1ec06c859504f2) (w 0x91a06cc583000a 0xdd41c7814b036a 0x57c15985910462 0x163c02d858d0ce2)) (q (w 0x304004807f0b2a 0x95c1df86c70cce 0x8cc13c843f0af6 0x3642c9833f0b2a) (w 0x50c03d80050b06 0x162c380050b06 0x16e2c881d10405 0x341d388030669))) (q (q (w 0x82424f849b012a 0xc2428281470416 0x14642fd84fd0ab6 0x44403982790932) (w 0x1dc05b400d846e 0xe4c0de80db085e 0x5425c84b30b22 0x8242c5858d093e)) (q (w 0x4fc0a381490416 0x16140c18505001a 0x14dc2ed854b046e 0x60c0a082790ab2) (w 0x362ca80c70b0a 0x562c9820f0a09 0x16542c28279001a 0x3bc040838280e7))))) (q (q (w 0x8dc03988090af6 0x1c2039c2790b2a 0x13b42ed858f0a4a 0x11d423b8453076e) (w 0x9e411d80718ec2 0xfbc29286d080f7 0x1c41be84970bb6 0x1ec0a2858f04f2)) (q (w 0x196077806480e3 0x9e4038807b8af6 0x11ac2e986d080e3 0x125424b843b07de) (w 0x1fe19f820f06f2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(2,864786796234940474),(5,15090940898555117887506),(6,76171513934011793569964079),(7,10847144907794660253719),(10,9150148046251648049207),(12,12282093703),(13,127008760782983),(16,1693419987324641335),(18,102816619585650),(20,70427898675125208245993606),(21,63),(22,12323911287394498347078),(25,626472922373686479585094639769),(26,138551015776409),(28,8670987630975357599883),(31,1589839395522699344),(35,1058442130236776587),(36,626454483856432725013377253408),(37,41875732662641355302268844483506479245),(44,13208990271837423026246),(45,102816619348082),(47,8670811983992216232071),(49,11678122127),(50,35738289135645),(56,76473745415934849604608047),(57,1135007166018052143),(58,103375480515559020693192784),(61,85766269550651),(63,76471494773528679626055735),(65,15571026040),(66,105564794527897),(70,42041866003515191594967011814043500683),(79,128107668996248),(81,7969808679346547925142),(83,136905574031512),(85,297140974715045566830726447156),(87,6752283038085071184007),(93,10537361542),(94,1135044011536842921),(97,35738289143864),(105,10200997911),(107,121508719665298),(109,517946946456313882),(110,9298280495223098818620),(115,127005875388591),(117,5050797892990843520773415360413830),(118,12953559227),(120,15503081578),(123,9664208929),(125,1135013219775225918),(129,1139547611231772825),(130,222104838832168),(138,1117024664487215270),(139,8929061901823508865193),(143,516155),(147,127005875183751),(149,1035928531555958952),(155,68727060914238),(156,136905372786914),(162,139104932995244),(165,138555109056627),(171,139104932995217),(178,62129387044896),(184,56630754918422),(185,136896781713470),(215,824242854582894726),(219,11585118260682304167978),(221,481918149437308975),(224,4899209238),(230,9187577560622870315189),(233,133605830877331),(234,129207784259723),(235,950361788171845811),(249,111834567592453638510764082),(255,869297544702091409),(259,824256600088977543),(266,7626495532557135621407211329585192),(273,1121525514395803801),(276,93695994050526330485137430),(285,139101979648157),(286,1900633),(287,4612104892779514535976),(292,233661858193488),(294,1139513522210095258),(309,7859033637662647066764),(310,1135012671898730652),(311,4243233078742872473638),(314,562985691509047338),(317,13651113095330943262770),(318,15975704559553589141546),(319,12215238719),(321,139104932995265),(329,186372858675272),(331,1135039063265132714),(336,134155586912370),(339,136904701575369),(343,127007620407462),(344,136903694647468),(345,9298240006267967209642),(346,16711819465),(347,824254950485901447),(348,9335115454169091653664),(349,76473745542053789032677545),(354,563012079989415950),(362,13429788191944845533228),(363,16644243545),(365,76473708765688922161774772),(366,1139513521673027723),(368,9334894775044209442970),(380,11437499272096421175334),(381,139101174407328),(383,977396031527518352),(384,16107839632),(385,1139516820140916896),(388,34088014921766),(393,8929215040155234287762),(396,824254949345083530),(399,139104395731133),(403,103916131229862),(417,3473467),(423,1139547061341741273),(440,16980353224),(442,129758144053387),(443,14832697501),(445,139103053611165),(447,1657461559654064217),(449,9150404751430408175648),(454,134702188298408),(466,1135039063398908045),(470,127008760971398),(471,127008760971407),(478,37783396483989687744757812),(479,103916399558813),(482,134702456807590),(483,1245273),(488,136349106028576),(491,9150666051479267508390),(497,193528878202912),(501,109412398870107956040917039),(507,33853944816841031007174696),(508,132506923409578),(511,1855545176132223056),(516,139104933027954),(521,544971293200932896),(522,106115422937263),(526,222659493994568),(527,62129386946622),(534,522480784197009458),(536,1139543212648267964),(540,114852565058373786186252321),(548,12081029265),(555,1121531011081502901),(556,1139545409590984885),(557,139104932790386),(558,224308761436232),(561,193521630511136),(562,124523824041323385426788384),(563,837770148085809267),(564,1134992877668515872),(567,562993938047434781),(568,1139547611231748312),(574,73450877464594764864536748),(577,136904768585881),(588,3473470),(590,1121528812057993369),(591,213308745809960),(592,224851335921670),(593,224853617901608),(594,3449143),(595,3481969),(596,235851418828832),(597,3547451),(599,3318029),(600,3547409),(602,218256548134952),(603,3539006),(605,846779546028261515),(608,824257699600760999),(610,3547439),(611,1058448728716075162),(612,3383607),(613,70729281732942005917810856),(614,3547447),(615,3416379),(617,11585073225236054728730),(622,3547457),(623,222656742391880),(624,3099395317538511470598),(625,12685050024),(626,224306009833544),(627,3187019),(629,1139547611231649980),(630,1121528812595151001),(631,3481935),(632,3514703),(633,1666466567536140338),(635,3383639),(636,3449175),(637,15772237997),(638,3514711),(639,8633923006042299809964),(641,846779546565230738),(642,562985691710447672),(644,1139547611231813862),(645,563009333223735356),(650,12987377111140561559665),(651,3449191),(654,1612380482799722566),(655,3416427),(656,3481963),(665,12080996520),(666,3416435),(667,3449203),(671,132504104632492),(674,7084252354570109820987),(675,16174817460),(678,136905574195431),(679,1139544860908757149),(680,4807475826508591366795195292188810),(681,62128581705790),(682,846779546028187787),(683,139101174210713),(684,3440702),(685,463904850170994702),(686,2809918),(687,106115422855322),(692,1080990364070625361),(695,9298248963432396005392),(700,1139547057717362845),(703,1080969475833266320),(704,1134992872366907451),(716,98967791927441),(724,126456722677824),(737,183626025746502),(740,35738289143840),(743,3449209),(746,12323785258080302121104),(747,4464634531778367258656),(748,13872496542763753201752),(749,3383358),(751,544999332492329016),(752,2891838),(753,48383880839200),(754,9664602193),(755,16107307089),(759,4464634545523806371902),(760,12550627356),(761,6490997537323797525305167186427936),(762,3022910),(763,1139540460714811570),(764,100617059246215),(765,3506238),(766,129204092354606),(767,11142315339769518088206),(768,1360189353725091854),(769,66525822697504),(770,1441220604597854264),(771,15570501721),(772,13355929156955920621615),(773,1121523314097201318),(775,1441187618846122001),(776,3514721),(777,2892097),(780,139102986404013),(781,7822288785896996495509),(782,129206240559238),(783,1139514067401769022),(785,299616551602750575809202159648),(789,2031705),(791,3416445),(793,106114953109676),(794,106114953109672),(797,139104933011672),(798,12953485487),(801,102816485294234),(804,3383631),(805,2892111),(806,15637840044),(807,12483674175),(808,1040437629479739567),(809,1044962120432017583),(810,1040432130981970062),(813,9298249016208954138736),(816,7563885732483294199948),(819,102816619372691),(820,129206173802669),(822,8929070911221921120426),(828,8633913992245169733770),(829,131949784834155),(831,11806461178467313967136),(833,202317723664401),(834,14564303000),(835,105561236906039),(836,139101174235281),(839,139102986403949),(842,1085497268072218825),(843,1139544860908855483),(845,1657393389933256784),(848,869297544030929050),(853,100617461874835),(855,50583440965664),(857,106115489833113),(860,61057026490673648194666635),(862,1585333595462172697),(863,48383209750550),(864,3407934),(865,12886081569),(866,562998336093945885),(867,100616656593031),(868,106115422724249),(869,1855551773738893372),(870,360326457459138585),(871,279253966913945622),(872,24696987756),(874,13208413754460270772294),(876,136904701575337),(877,106115020071065),(878,1121529913046130869),(879,68723839295520),(881,9664061455),(882,1139547611231781084),(883,4362526745),(886,1121529911972389045),(887,183625354436625),(888,4464634540574997348384),(890,183626025984074),(891,98416425255046),(892,1121528814205984976),(893,12282380423),(894,35738289111072),(895,264944558653512676857186967592),(896,1139540462862344379),(897,563012083009585214),(898,292768064666533920),(899,202326045237328),(902,106115557032093),(903,132504104706205),(905,8855306445777454497936),(906,1657393389933256808),(907,16711876725),(909,16174710929),(912,13651612995439873712183),(913,76171477315286115515269330),(915,183624683593798),(916,12619095225769453584454),(917,1040442028197036170),(918,132506923581645),(922,227055057387542),(923,508963388647538710),(924,103366643826845),(925,1139516821281800360),(927,1058449279075721355),(928,134154512908402),(929,188023401283666),(931,1058452027854921882),(932,133603213631654),(935,100949217025911516778004550),(936,50582904094752),(938,8560329705972183711912),(942,193522435792976),(943,127558852821209),(944,136903761952921),(945,136905372786904),(947,1139547609687875765),(948,102814740201606),(951,1139539913106366621),(952,136905372663977),(953,7969754636150751019153),(955,842273747646120104),(956,14564253847),(958,136905506881717),(960,1139547611231781064),(965,508966137426608145),(966,508966137695436832),(967,139101174472872),(968,767558189680284468151704805398),(970,12550627462),(971,139101174456480),(972,1121529913046376658),(973,1080992010922033184),(976,508963938403352593),(977,869298644012302493),(978,9187577558970112794774),(979,139104932790453),(980,76473745654662473696542925),(981,106115557187752),(984,12953485457),(987,8707921672960638042284),(989,1058449279075868826),(990,1094503917571219660),(991,1139544860908757171),(992,193528878268448),(993,1094478076094881962),(994,106115020095645),(995,128107668996300),(996,100617462005907),(997,103366643761299),(1000,10469253137),(1001,124258908258418),(1002,127005875363990),(1005,12886179873),(1006,183625354706958),(1007,1121523862846480534),(1008,1058442130840731787),(1009,1139516821147066461),(1010,842272098110234792),(1016,76473487157030168680571050),(1017,6862977020473640075402),(1018,1139539913509036205),(1019,193519952330769),(1021,106115422920864),(1022,9335151511563211866284),(1023,626471413208682846405227020459),(1025,860249),(1026,1058470170803527855),(1028,10470006877),(1029,846779546028187754),(1030,96217066512527),(1032,130304208887976),(1033,132503232176296),(1034,16174710959),(1037,1085496717980590253),(1038,1121530463741853863),(1041,193521630543904),(1042,1657391190910009447),(1044,133602945179798),(1048,1966161),(1051,1585329197415661585),(1053,1089995916138832007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082451,get4 s2082451 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082451 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe3c1cf87550b15 0x16340a486090612 0x124c1db83ef07f6 0x148421d81ab0042) (w 0x176c24c85df0a82 0xcfc2c2820f04f2 0x12407b807f0b1e 0xcfc2c2820f04f2)) (q (w 0x1f0424a40498b26 0x188c26d843b0c22 0x15ec07782350512 0x164c107833f0092) (w 0x9e42c2807300e2 0x11da024c0050b06 0xfbc1db83e90446 0x1c617a86d10836))) (q (q (w 0xfbc23a822307d1 0x1ce24384890876 0xff424287610e2d 0x12c06f407f87de) (w 0xd9403f83e906c2 0x1634038858f00e6 0x9f407b813f0292 0x8dc06e821b0dbe)) (q (w 0x176c2a58525096e 0x160c13c80050b2a 0x852039c049010a 0x154c368875d08f6) (w 0x20619f827905ea 0xe1424482f107ed 0xe0414f802c816f 0x20405b836b083a)))) (q (q (q (w 0x50424f810509ce 0x84c10b827d0292 0x12dc19f85050dbe 0x14942fd861109e2) (w 0x8dc2ed854b0a82 0xb62c9859504f2 0x124002858300e6 0x9e4019807a80e7)) (q (w 0xb9c2f140338436 0xa140a4860107be 0xfbc1fd85df0b1a 0x163c24a84970876) (w 0xcfc10d861f06f2 0x12dc26280330b26 0x1942bd84990a42 0x10c42c7407b84f2))) (q (q (w 0x5242c6861f06f2 0x1942bd807b04fa 0x12dc0198593067e 0x14042858304f2) (w 0x9b2024c0730092 0x161400a821b001a 0x13b2006c59504f2 0xd84163804b04d6)) (q (w 0x1c42c7807f07d2 0x3dc09f81490b1a 0x12dc10d85c904fa 0x9e42ed854b0a4a) (w 0x142ca80850b06 0x8cc2c1800d005a 0x124002821b04da 0x6ec0f78308801b))))) (q (q (q (q (w 0x1c842c840158292 0x124437287b70876 0x5cc368836507de 0x5142c780150b1a) (w 0x14dc2bd828704d2 0x156403284dd0a4a 0x86c13c84b70bb6 0x1402485850466)) (q (w 0x164200ac583001a 0xcc00a402d8206 0x2142c18005001a 0x83c13c80c2802b) (w 0x154a019c5930b0a 0x12e13c86d105aa 0xd3c1ba81af0ee5 0x148c025858f07f6))) (q (q (w 0x2bc086858d096a 0x99c09f81490282 0x15ec07b827d04d2 0x1942e48213042e) (w 0x164c19f8479050e 0x12dc26e82330066 0x5413c85db0a4a 0x12400280850b06)) (q (w 0x5bc3db4005801a 0x75c21a400d87ce 0x5ec1f340158866 0x12622584728067) (w 0x1622025c30506c5 0xc1c2704005800a 0x1c61aa849680cb 0xc0a006c3e5001a)))) (q (q (q (w 0x1d9c336407384c6 0x6143a8813f06ca 0x39407f86e30bce 0x131414182510522) (w 0xbdc2b0407b896e 0x3fc37185fe80ff 0x6f40dd82330522 0x1314002858d0b0e)) (q (w 0x2062c28583096e 0x39407f807b07a1 0x2042c180050f2e 0x216076829080f7) (w 0x20403d8035000a 0xc7c148407b8b22 0x39407f83d08103 0x2be00282830102))) (q (q (w 0xf4431d83390bc5 0x2de07280ff0bce 0x16340d386e30c01 0x12dc26280050f1e) (w 0x2bc05b82910b06 0x151a057c00500f6 0x94405bc1a308fa 0xfbc20c858e8187)) (q (w 0x1d4429283650e02 0x30c2f380e50bb6 0x1ec057879701fe 0x79c21a40af800a) (w 0x18042c640c383be 0x36637184b7098a 0x140d680dd8b06 0x131427785d481bf)))))) (q (q (q (q (q (w 0x10343d884b70932 0x2bc06f829102ea 0xb92077c0050db6 0xcca037c06f00d6) (w 0x1bc054808f0aba 0xc143b0835d06a6 0x1c4c23a84370672 0x42422581df03ca)) (q (w 0x103403d80ef04e2 0x37c002829102ea 0xc8c058406f815e 0x2a2077c45f0652) (w 0xa6a081c0b10ef2 0xd7417280430e56 0x35c06a861b086e 0x40c0458087019e))) (q (q (w 0x1b6c00a83970766 0xc0403180ef0522 0x69c09d813d026a 0x9840b1840d0f46) (w 0x21e00286db0522 0x161c2c783eb0b29 0x160c360851f0b1a 0xa4413880c3071e)) (q (w 0x1404380dd0342 0x2bc06f806f00f6 0x168c0a485b880df 0xe841d985b2810f) (w 0x106420d83db076e 0xbac176829d010e 0x13bc0c38185021e 0x12dc24c8525098a)))) (q (q (q (w 0x21e37185e70bb6 0x1406f806f01fe 0x92c05b406f8b06 0x1ec00281a30a7e) (w 0x4dc2c7406f80de 0x2bc037858d0b2a 0x1ce039829080df 0x20403981a7010d)) (q (w 0x1cc07f80d880e7 0x6c2039c0050b06 0x125a03dc1090216 0x1f442b0408b87c6) (w 0xbd434d8594815f 0x52413e85310b1e 0xa44119858d0b0e 0x14037858301fe))) (q (q (w 0x168a039c0df00e6 0x1cc04340b78d06 0x132a039c58301be 0x1403781a30352) (w 0xb74075408780e6 0x140c04c86f7018a 0xb6a067c66704a2 0x199c28180cf03a2)) (q (w 0x208c2c740cf84a2 0x5e4308870106ca 0x4d40c387770986 0x33c1018205021e) (w 0x39407f807b0dc6 0x1bc2c182510522 0x1be0438073000a 0x21e00280ed00e5))))) (q (q (q (q (w 0xe24067c8090b29 0x35e01a829081ab 0x14039806f010e 0x2bc234406f8056) (w 0x20413f81ad0e1e 0x12039c0050522 0x8f42f140818d12 0x4f42ab80af0bce)) (q (w 0x9fc03980810e26 0x10642da4081800a 0x4fc1f483b307de 0xbb40c282bf053a) (w 0x131425386ef05d6 0x17ec25b849909e2 0xef42c9405780ae 0x1d74244841b02e6))) (q (q (w 0x18442ca858f1012 0x152c24c84a70bf6 0x77411980878bb6 0x15b206cc6db1062) (w 0x1b8c02b8571058a 0x69c09e81350bce 0x5d403780d9021a 0x1413f85830522)) (q (w 0x16d2039c08100e6 0xfbc20c859d0ab6 0xa7409f83b307d2 0xbac1768185057e) (w 0x126427884c5094e 0xaba040c5fb096e 0x58434a80030252 0xdc422783e90732)))) (q (q (q (w 0x125c249810d06aa 0x3414781a90346 0x9fc03980fb07f6 0x163a06cc00500de) (w 0x1d442f184a706fe 0x3642f383d10932 0x9fc03980ff01ca 0x1b8c0404073800a)) (q (w 0x78c2fb40818bce 0x9441fd8493021a 0x1bc03981a90346 0x3b406b40d9800a) (w 0x35e002807301b2 0x3663a3836109f5 0x3b414880ff0362 0x35c039800500de))) (q (q (w 0x4f409a808080e7 0x160c06b8073034e 0x1ce002806f04fe 0x2ba040c1df09c5) (w 0x15341e840d78e1a 0x6b406b810d03ce 0x25c00482c90cd2 0x204101812b0df6)) (q (w 0x1403780730c9e 0x163c17a80868103 0x4340ee86db0c9e 0x20411980050e76) (w 0x192c28a408182ea 0x179c2ca858f05d6 0x21e07f86e301fe 0x60417784a90985))))))) (q (q (q (q (q (q (w 0x80409f8695021e 0x113c0f183e90732 0x4341b2835506e2 0xfec00684970926) (w 0x68c14880e50b06 0x394359864f08d2 0x20414880ff0dc6 0x160c002806f00e6)) (q (w 0xd5424b8086801b 0x6c40bc84fb057e 0x20414880ff001a 0x36002806f0b06) (w 0x20637d87950459 0x1eac04080d90eed 0x14039806f001a 0x179c02b8560801b))) (q (q (w 0x69c0d4813d026a 0x193c2c1800d00de 0xe940214057800a 0x24062815f06ea) (w 0x187408382510352 0x232040c6c70cce 0x11dc01a8009018a 0x4d43a48205014a)) (q (w 0x20414881a9027a 0x69c03180570cce 0x3408481070d8e 0x16002806f00e6) (w 0x1ff2006c5e50ea1 0x9c201ac10b089e 0x342c7405781da 0x18e0538494801b)))) (q (q (q (w 0x3d42b9406f88aa 0x206072829080e7 0x21e2b980e90af5 0x23614881ad0201) (w 0x129c20c83ef0571 0x15cc1a4838b0a0e 0x1bc2c940d7800a 0x6840d3810d01ae)) (q (w 0xa442c7810105ea 0x178a037c005011a 0xac2c780d785ea 0xac037825f0a8e) (w 0x142b985930692 0xce406b40d982fe 0xa0c15d80dd8b1e 0x3b412f878f01b2))) (q (q (w 0x21c0bf802b00de 0x125a037c17f000a 0x4340bc855f019a 0x22a06cc2650522) (w 0x9940d181790bce 0x131432485d48117 0x5e4045850d0a02 0xa4407e810d01b2)) (q (w 0xee43d0408b84ca 0xde4347878a81b3 0x163c045813d0c0e 0x3f42b080050a8e) (w 0x412045c2650522 0x4c41688045095e 0x19c175803102d6 0x19240c3818500d2))))) (q (q (q (q (w 0x143428084c50962 0xa0c2c983490716 0xbdc04581dd00f6 0xa4407e86e30ac2) (w 0x1bc13280c70056 0x2040bf80050ae6 0xc62c4806f04ca 0x1fda022c0cf070d)) (q (w 0x15cc2b080698682 0x3f42f0817f000a 0x154a037c29101ca 0x15cc2c788090682) (w 0x2340bf80050b2a 0x1be0bf800500de 0x1e2a03dc5e70715 0x15842c785d507de))) (q (q (w 0xb2a040c4c502fe 0x1f420883630f6e 0x29c14c831d000e 0x15341e483510136) (w 0x1bec23a84730756 0x79c19382030256 0x14271810b03be 0x112045c06f02fe)) (q (w 0x17840bf800505ae 0x236037825d008b 0x23408682610089 0x1bc3d5806f0116) (w 0x1143868086808b 0x116037817f000a 0x20203dc1a900f5 0x143428086490352)))) (q (q (q (w 0x69c037824f00f6 0x5fc00283c7008a 0x41c084806f00ae 0x3cc2b94057808a) (w 0x15c0d3806f8ac2 0xac0bf8005008a 0x1632018c0310b12 0x78c0ed40458cf6)) (q (w 0x176c23d83fe80af 0xbd41dc85ef0aa6 0x2060bc81b080f7 0x2092045c0970d55) (w 0x15c42b5856d07e2 0x16e432d827a811b 0x15a434d40c78b7a 0xc61408030819f))) (q (q (w 0x15d206fc3410aed 0x47c10f40e98682 0x3be08f822081d7 0xa3207ac11f0439) (w 0x9dc20940fb84f2 0x40e015838281fb 0x8a2082c3950865 0x31c2da4111823e)) (q (w 0xa8c2c540c78b7e 0x4a60e780088237 0x1592095c12307ad 0x47c2d185a101b2) (w 0x4d60ce85828263 0x80c10281c30981 0x45e08481168277 0x3662c980d90ac1)))))) (q (q (q (q (q (w 0x4c20a0c33f0b49 0x1a0c04641318336 0x33c2d9408d8772 0x1622046c08d0b6e) (w 0x964170407380e6 0x54c17040cf845e 0x5740ea40cf819e 0x56c0e782308287)) (q (w 0x13542f941478012 0x78c3df41498bb6 0x196185806482a7 0x8c20aac0170cf1) (w 0x16042c3415982b2 0x9142f8822c82bf 0x1a0c2ce41618466 0x8dc08141638ac6))) (q (q (w 0x16220b7c58902d7 0x67c00241738dbe 0x60e0d685608303 0x18f20c2c7c50219) (w 0xc42c141878db6 0x8b40e587e48353 0x46430541ab845e 0x6be0cc810c8233)) (q (w 0xada07ec0fd0b25 0x5d425d4017802e 0x34e06985848363 0x38a0ddc3c508e9) (w 0x5f407041d586f6 0xc003809a82fb 0xc5c03b84e083af 0x7660bc86f880ef)))) (q (q (q (w 0x1c20edc76f0219 0x1c620184fb02ea 0x16b200bc0170135 0x1bf42c441758b86) (w 0x7b627e833683cb 0x10da0f7c02b0d81 0xca0efc1e703be 0x72c41d403382a2)) (q (w 0x1de423b421380be 0x176c3654215840a 0x1f8c20c421787e2 0x1ff210ec2fd106e) (w 0x139210fc10b08aa 0x752110c33b067a 0x142a013c02700d6 0xce402c41d5846e))) (q (q (w 0xe442ac81710a2e 0x1de408c40598546 0xac0f242238db2 0x70c0e880bc83cb) (w 0x89e2e48588817b 0x7f40e181b10219 0x14d40f940bd817a 0x16320d8c59103de)) (q (w 0xac2c8858b00b2 0x1bc0ff807283e7 0x15cc1a0817083ff 0x162c0158099011e) (w 0x37423a42298252 0x14dc2c8842b0876 0xe3c1e1802b0ab2 0x7fc11483b50766))))) (q (q (q (q (w 0x2640fe81d1036a 0x165206ec129003e 0x4a62c6858f0e2a 0x160c06e81fd0975) (w 0x2f605e80dc83ff 0x88c1cc803903e5 0x7440ff8225019e 0x2f406e81fd011e)) (q (w 0x1404d40398b06 0x37401c817f0006 0x2f61028039839e 0xc601884150b05) (w 0x4c2067c15b07cd 0xc407380dd8282 0x6740f18131823e 0x63c08682fb01ca))) (q (q (w 0x320a0c493032a 0xbec072819d0336 0x50431a849706ca 0xd4c2194141832a) (w 0x98c12f863282b7 0x1e320a0c141039f 0x3941f781d18bce 0x5040ce82fb0336)) (q (w 0x163c100815306ca 0x122c2a841f3833a 0x40403e807903d6 0x240e2808b0406) (w 0x106409885f480f3 0x39416f81530bce 0x4340ce819b05f6 0x1f60a083ef032a)))) (q (q (q (w 0x125422783990285 0x34405081008263 0x80c098848b03d6 0x54c1b281d08143) (w 0x39403e840f0142 0x4840ce80790246 0x43417d819b03e6 0x5040e783ef032a)) (q (w 0x164c0c7819d0b1e 0x1f60cd80ae80f3 0x4aa050c1df0b21 0x6ec3f081c70736) (w 0x31a068c12301ce 0x15642538537011a 0x47c06e408d8932 0x624159808d018f))) (q (q (w 0xe6403c85930336 0x6740f181c70f4a 0x81410187d5036a 0x31a046c18f0062) (w 0x179c20d40c7833a 0x1264253858f0772 0xc42c980c70b16 0x27a063c19b033a)) (q (w 0x1df4024830f014a 0x1cdc2d140498dda 0xd0a04fc5e3023e 0x37c07486070492) (w 0x129c20d85b881bb 0x179c2c8849900b2 0x15f41b7816480b3 0x16408f85a30b4e)))))))) (q (q (q (q (q (q (q (w 0x11dc15986db076e 0xce40dd818901ba 0x179c0248399013e 0x6740cd818f0062) (w 0x394046808f018e 0x115405280628093 0x1242c540598f4e 0x23414780c700b2)) (q (w 0xb7c189404981ca 0xe6c1f484110532 0x1e4095818b0076 0x240dd80d1006e) (w 0x4240c785f9014a 0x6743e480e5011a 0x12407381c70246 0x15bc3d0865a806f))) (q (q (w 0x164c16b85e70de2 0x2dc2b24059876e 0x141c25584a701de 0x179c059838b0a1a) (w 0xd4414c804f01c2 0x11d405383c90672 0xedc1f0849300b2 0x19e409f8653076a)) (q (w 0x75c00b8019003e 0x19440c780310136 0x78c0da819d0f92 0x40407381c703c2) (w 0x66c072808d006e 0x31a00bc0490246 0xc9c0f38651103a 0x1f1409a829100fa)))) (q (q (q (w 0x6a431e817f002e 0xc00d87f2802f 0x80200cc123075a 0x42c3f8401b817a) (w 0x11341878436803f 0xde07380048063 0x33a024c4470865 0x47c0ea405982f2)) (q (w 0x1e615f85c280c7 0x23626a83390e69 0x8b434b8359086d 0x3140ac409b84a2) (w 0x2963438584813f 0x178a05bc11b0661 0x67c2b040bd8056 0x31e35e8592818b))) (q (q (w 0x1612067c02b0bb5 0x83438240d1802e 0x37e10885de81bb 0x1ba074c1970009) (w 0xac11340ef800a 0x29605285928257 0x3be0d0818f01dd 0x4c6275817b0dc9)) (q (w 0x165409ac1730b0d 0x54e227854e8283 0x56603786db015d 0x5961f2881107d9) (w 0x1b0a0b9c08b0631 0x112c0e6417b832a 0x62e1db851c8313 0x6a617482cf0e9d))))) (q (q (q (q (w 0x716039824f010d 0x1ca0e6c1090891 0x66c3ed41cf8336 0x24109829683a3) (w 0x1f2c0cf84490456 0x86c0bf85fd0e7e 0xa1421c870283ab 0x1294054808f03f2)) (q (w 0x1b042ac80230c5e 0x70c0e485850012 0x162401580e5036a 0x66c2c787390112) (w 0x15540ea858d0b2a 0x73c0e881cd077e 0x177a011c449033e 0x10ec19c8099014a))) (q (q (w 0xac0f580b10152 0x1b3a058c21f0b26 0x161405280a9011e 0x2c40e1c1b50386) (w 0x155401580b90012 0x2c61df821f0112 0x87c05881c30499 0x2c604483bf0056)) (q (w 0x24054801d00bd 0x86c0bf85fd0f96 0x66c0cf80270162 0x112404483bf0aaa) (w 0x73c0e681d10046 0x19fc2dd402381ca 0x1b52013c5ab0b36 0x1862054c2a30722)))) (q (q (q (w 0x1e4419940b184d2 0x1f0a05cc4f70992 0x3cc2f141c38496 0x5c2c440f385ee) (w 0x73627e83328393 0x4520e8c1090afd 0x184c2314115824a 0x2ac20b40fb81f6)) (q (w 0x6dc1ee8275084a 0x12ac1a18521094e 0x8dc10b831b096e 0xfc403182d3023e) (w 0x2ac15686fe8157 0x1c0c20b820b05a6 0x13741a184a70c0a 0x8dc10b831b096e))) (q (q (w 0x18e1f88063023e 0x2ae151833f0669 0x5f208fc6f7098d 0xd140a441258652) (w 0x6840c2417d8432 0x140410e4185834e 0x33408041b78a4a 0x70c22787fe819b)) (q (w 0x6740ca818f021a 0x6dc2c7418f84a2 0x39401585db0ac2 0x6540cd810d0ff6) (w 0x53400f4195833a 0x7e00b818f032a 0x20608380810e01 0x5e438083650019)))))) (q (q (q (q (q (w 0x1e5c07280ff0346 0x3600f801704fe 0x68c0d080cd0101 0x5b43508797003e) (w 0xce4357400d801a 0x7c13f836508ee 0x394006810d027a 0x115412880170522)) (q (w 0xd043c54081814e 0xfbc2b085730b1e 0x94414880e50e02 0x1d9c08681a70506) (w 0x26a040c00d0102 0x140204dc44f0396 0x20c42eb838b0172 0x9fc2b985930422))) (q (q (w 0x69c086809b0b22 0x34407282d701a6 0x3400b801f0102 0x15e4080400d835a) (w 0xa44040800d003e 0x3600f800504a2 0x7e11c81b901d5 0xa42040c0a503c9)) (q (w 0x1cc00280e5038a 0x73c037409b800a 0x33601186c28173 0x26e0e5809b0c7a) (w 0x2e406686c900f9 0x2e6002807280fb 0x21c12780ef09fd 0x26c03e80050172)))) (q (q (q (w 0x21c0c2806e80fb 0x1cc00280e500df 0x71c2244087800a 0x1b74224409b81ce) (w 0x1b0c043809b072e 0x3bc086409b802e 0x21c361815902f6 0x1614031858e8173)) (q (w 0x16242c685950b0e 0x11840cf844903ba 0x2e40cd809b00fa 0x1142ca4063810e) (w 0x1c8c2288104808b 0x21e02e86b880fb 0x164204dc3950311 0x112c2c840b9838e))) (q (q (w 0x3fe227859081df 0xe6a083c3950b21 0xc3c2c8413d8846 0x5b61888590829b) (w 0x16420bcc4230731 0x1df42c8417b8dda 0x6263c08590830b 0x16420c7c6dd0b21)) (q (w 0x30c2c84015802a 0xd601a85908187 0x45a082c1050b21 0x74c2c841178846) (w 0x6860d58590832b 0x16420d1c5090b21 0x11c42c840498092 0x56e0ad8590834f))))) (q (q (q (q (w 0x16420d5c4230361 0x1e642c840318062 0x4c60988590835b 0x16420a9c1530b21) (w 0x108c02b41b18f7a 0x6de414859080af 0x1642031c0630b21 0x26c2c8407d80fa)) (q (w 0x6e607c86608137 0x125c24a840708b1 0x71601585fa8387 0x71e2c785e70831) (w 0x56a0e5c1b50e81 0xc1415041cf820e 0x7e400781f683a7 0x5660ac86c2801f))) (q (q (w 0x72a0d3c3c9034d 0x15340e841cb8876 0xeb40ae813c83a3 0x83c14441d58012) (w 0x57c2a285b083af 0x77e0f685fa83bb 0x167a0f0c6030b5d 0x16120afc1dd02be)) (q (w 0x40404241dd8422 0xac381880a810b 0x342c785e70b2a 0x66c0768085033a) (w 0x342378594810b 0x6740cd80e50bce 0x61c2bd80ed0522 0x3da006c02b010a)))) (q (q (q (w 0x6640d040858046 0x6d40e387630356 0x584240847f0f76 0xce404285c90466) (w 0x14941b7857b0182 0xe2c3a8802b0bb6 0x17ec308815905ee 0x5142ca85610056)) (q (w 0x67c0ce85890326 0x200c06b40ed902a 0x3de015858f0252 0x51a080c1f10df9) (w 0x48609081430ed2 0x12da094c2a70535 0x31c2b941478056 0x23c10280d2818f))) (q (q (w 0x47410a83b282b3 0xac2ac411d8796 0x1f407f810482c3 0x82c11f85c080fb) (w 0x11dc1db81630836 0x179c3a886fd0b92 0x4160158499094e 0x13bc08285a902e9)) (q (w 0x64c36182bf0932 0xac038819109f6 0x208c005845c820b 0x165440a858f1062) (w 0x58e19e832d0126 0xf3411082cd0535 0x82423b80f70946 0x6b40da86cf0416))))))) (q (q (q (q (q (q (w 0x46c0ef83050fa6 0x126425383970672 0x140b1802b00c6 0x13bc0b48339030a) (w 0x18c2ed85010932 0x4142c485850056 0x116c19c833d000a 0xce40c282b10672)) (q (w 0x5443fa829681ef 0x5b415087d3071a 0x41c08a81430012 0x58e08b8004820b) (w 0x5a601586030b25 0xac2c980af0c05 0x1e9c409417580fe 0x1fc06a419d8ee2))) (q (q (w 0x324033407f815e 0x162426980d08193 0x324033860f0196 0x10b2033c58708b6) (w 0x2d40df801f088a 0x14c02a84a100ca 0x88426f853d00ce 0x15ec1b685870ac2)) (q (w 0xce419e833b08b6 0x1184057838b0712 0x12ac25884dd02ea 0xac03f8479028e) (w 0x1d841b887a8803f 0xbbc2f3819d069a 0x5d4002807f003e 0x178a00fc02b0bc2)))) (q (q (q (w 0x2bc2b982f70682 0xe2a029c02b003e 0x1a42b940558682 0x14e029856080cf) (w 0x1a641881570b29 0xac13781f5066d 0x2be01580dc80ff 0x7e205ac02b0515)) (q (w 0xac23240c98056 0x34601581fa8197 0x1b3a06ac02b0d5d 0xac2ef40dd8056) (w 0x5d6015849882af 0x1d420cec02b04dd 0xac03d41a18056 0x6ae01586c480f7))) (q (q (w 0x52206bc02b01ad 0xac0b841498056 0x6d601586be82e3 0x37a0dfc02b0e09) (w 0xac01340df8056 0x71e015841e804f 0x5f2079c02b01e5 0xac09b417d8056)) (q (w 0x77e01581e0826f 0x3a0ebc02b03ad 0xac080400f8056 0x55c0e580dc8057) (w 0x53c0bb80428203 0x14cc0ea80b8829f 0x49c3ea8037012e 0x1432a8123023a))))) (q (q (q (q (w 0x71421381cc806f 0x84404880df01ba 0x11ac21380c88123 0x57c09540c9841e) (w 0x1d0c21d81d281bb 0xbc07540df8bb2 0x21c0d9402f81ea 0x3d2043c15d09f6)) (q (w 0x12942558111050a 0x3ae0de8161028e 0xdd207ac10f0339 0x764418412782ba) (w 0x1b9c2c2412b85de 0xce41db808282ef 0x33c06b81c70196 0x99c1bd81c28107))) (q (q (w 0x5261b281488197 0x2ce059823301b5 0x137424a823303ad 0xe2c2eb850d0876) (w 0x46608c85828367 0x16540be8365018d 0x164c10c846b087a 0x71430883c70392)) (q (w 0x352063c0cf0a82 0x2442c241498292 0xf1c06380918b26 0x1cc00b8090818f) (w 0x6fa048c3c7018e 0x86406a815708fe 0x31c0a48594818f 0x164c2c483c70432)))) (q (q (q (w 0x5e00b8073002e 0xccc18281010b09 0x71427e83c701a6 0x164c00b809103ba) (w 0x2460b8858a802f 0x129427c80c90665 0x5c2b940c78b9e 0x1d9c22a80a6802f)) (q (w 0x5343e340a7802e 0x3bc0bd868508e6 0x32600b810d030a 0x6943b182b505fd) (w 0x1b62080c01703b2 0x5261e581070ebe 0xd740d881ad0251 0x5240838165058e))) (q (q (w 0x158436f80688253 0xf1c2c380bd01e6 0xf8409e4149802e 0x30409c86f90c86) (w 0x2f42bd82ef1062 0x52405385950356 0x2f2053c017078e 0x30600b83c70256)) (q (w 0x2be06a823f015d 0x1b3407d829d0231 0x16540a288310b1e 0x34c10681c1015e) (w 0x434097811d0b0a 0x29c00b83c70182 0x62c3ef40a78b12 0x145c0478159015f)))))) (q (q (q (q (q (w 0x5c1e3816102e2 0x162c08d817101a6 0x20c2053c0a7078e 0x3cc05e85610e36) (w 0x352053c0a7078e 0x5c1e3813106ca 0x163c01f80548183 0x3042ca81011062)) (q (w 0x5c078811d0192 0xfe053858902ee 0xd9c17982930e51 0x2f427c84ef0e4e) (w 0x1560b0817501aa 0x5e00b81450345 0x5c064c0550b29 0x32200bc11b078e))) (q (q (w 0xf1c08d80170182 0x5e039803f014e 0x184441880670305 0x5c1e381c5017a) (w 0x19e08d8054807f 0xfc072806f002d 0x31441840178ae6 0x1405e803f85ee)) (q (w 0x1ce315806f802e 0x15c233880d03a1 0x1f54073801b012e 0x6e00b8123006e) (w 0xde2c788310105 0xce403985890ec6 0x5c002803f0716 0x4f202bc0cf0a02)))) (q (q (q (w 0xeb40868173008e 0x48c0b185f90322 0x8cc0174047802e 0xde425e84950002) (w 0x25421d814b001e 0xbe40ab81330126 0x29401080c7037a 0xcfc2c380470b0a)) (q (w 0x5fc2c98589010a 0x1f6c1ce8017000a 0x33c2a081610d86 0x51c26681ef099e) (w 0x13cc1d7400180ae 0x4fc0878475031a 0x7bc29a80eb01a2 0x3e0de8147099a))) (q (q (w 0x144411082c10725 0x24c005842f05d2 0xce4007832b065a 0x14d40e284f1073a) (w 0x1da005c1bd03de 0xa7c06d802f059a 0xccc1428761054a 0x5c088800f036a)) (q (w 0x7bc26781c509fa 0x3e0de8147099a 0x39400b80a30891 0x38c05981b88043) (w 0x224224402f809a 0x23c0108761005e 0x2c1c28365001e 0x6c01f85870b0a))))) (q (q (q (q (w 0x140008589010a 0x1b0c3ed80e5002e 0x602b80cf0a02 0x6ba005c181002d) (w 0x3e0a1801702e6 0x4ec1b0805f023d 0x50c02c88050242 0x3e40d800e8037)) (q (w 0x120c23a83cd08ad 0x5c24e8761021a 0x5c00780048043 0xbe040800102f2) (w 0x206c017872d0041 0x5c002800102f2 0xcf427881a88043 0x35c0e281a10676))) (q (q (w 0xf642c7811b1062 0x812010c0010042 0x2ac047858d01ea 0x71427e82a30b26) (w 0xbe00080210b16 0xfe23b818b0375 0x24404780af0409 0x58428b803f0672)) (q (w 0xbc086858b0236 0x400b8005022e 0xbe00b80050326 0x164c01c809f0011) (w 0x25c04c8091067e 0x5c002813b011e 0xbc00b80050326 0x7a4014402f8002)))) (q (q (q (w 0x43423a8477033e 0xce419f85930ee2 0x1c04e8017000a 0x12a01cc003005e) (w 0xe406a80b706ca 0x71427e803d0082 0xa423b40398002 0x164c3b8810d0112)) (q (w 0x1c04e8339067e 0x67c0298003005e 0x4b2003c017000a 0xd8c01d818d0332) (w 0x35405b8365060a 0x67c02980bf000e 0x5c00280030072 0x40e284fd005e))) (q (q (w 0x4b403086788007 0x7600e8154800f 0x2b400880130319 0x434044801d0023) (w 0x1dc40cf8053000e 0x1419c833f0b26 0x59c0178001002e 0x1a009c0210006)) (q (w 0xac2c24007833e 0x1354013819d0b12 0x32c0a0401d819e 0x740088017069a) (w 0x67c08680530112 0x23c1978199000e 0x59c0098091016e 0x5c002858b0006))))))))) (q (q (q (q (q (q (w 0x40e284fd005e 0x5c00281930042 0x3b401780808007 0xe0018017000a) (w 0xe00180370b11 0x80423981e308cd 0x45c03c8164800f 0x6c0b982a30b1e)) (q (w 0x162c3618143001e 0x40bc8017000a 0x1c2c9400f8006 0x140cf858f0152) (w 0x67408786c3002e 0x1634000858b0546 0xe8c1db80230006 0x162c36183910546))) (q (q (w 0x16340008017000a 0x13c428b800f0006 0x1b0a003c1c502c2 0xf92007c0030016) (w 0x1bd417a82bf0e0e 0x14940bc800f0b1e 0x162c0e284f1019e 0x1fc217400f8002)) (q (w 0xeec16082c300ca 0x44c0cf858f0dea 0x14151819d0746 0x13c40038585002e) (w 0x7bc29a81c509fa 0xe4436181610a2e 0x3c2c680010b16 0x61c00b40018006)))) (q (q (q (w 0x61c0cd801e8007 0x3400b80050002 0x60008017000a 0x409180b90401) (w 0x4077854c800f 0x3fc0e78034801f 0x46000815304ce 0x8ec1bd8761034d)) (q (w 0x4e00080170262 0x30c07f815b0929 0x179c05e401b8002 0x240cf8114803b) (w 0x41c03e814302da 0x8600b80050002 0x8e2c487db0205 0x60400f402782be))) (q (q (w 0x8cc0114029802e 0x8c01a80268047 0x7c00080210052 0x8e00b8005000e) (w 0x1e6c1f781890089 0x3c19c834d08e6 0x8c04d818501de 0x8e00087db002e)) (q (w 0x16243ed80fd0b09 0x7c2cc8004804f 0x5a011c023002e 0x7c011802981d2) (w 0x1cb40274023802e 0xd7c1a9810501c2 0x1f401080c30286 0x42c0028001020e))))) (q (q (q (q (w 0x54a010c0170112 0xbe000802b86f2 0x1c361816f0b0d 0xbc2ca8017000a) (w 0x5c002819f0046 0x163409b858e800f 0x1c0088595005f 0x282003c0230042)) (q (w 0x1340dc80e306be 0xddc031801d01f2 0xce41a687610022 0x1c04d8185001e) (w 0x400b80230112 0xd54092845e800f 0xcc3fa83e706c2 0x5940a88019002a))) (q (q (w 0x5c0028001020e 0x64c002400f821a 0xde40584011802e 0x860b585868033) (w 0x842b382f703bd 0x1654008802e8043 0x1c007810d0032 0x18c09a400f8046)) (q (w 0x400985950252 0x3c003810d0046 0x6642f38168800f 0x1b0c0148017000a) (w 0x72007c0070052 0x3c36c81990672 0x1400380290d86 0x23405a4007802e)))) (q (q (q (w 0x1b40358233057a 0x100402184950536 0x574182835f06a6 0xaac164812700ba) (w 0x2404780310e82 0x6dc05c80ff0bf2 0x5c00280010116 0x16240cf83d30b32)) (q (w 0x5c002801f0fb6 0x54c0ed400f800e 0x3e000800f06f2 0x162c2c7833f01b1) (w 0x66401486c30b26 0x5c002800f0023 0x1f6c06e400f800e 0xcfc0334013801e))) (q (q (w 0x1b0c00380010b26 0x21a007c00f0b2a 0x5cc2fc80bb0592 0x67c2cc8017000a) (w 0x5c0028013001e 0x1c00b80050022 0x5c0cc8004801f 0xde40a9876f021a)) (q (w 0x6ca008c00100a6 0x164c2c280a5067e 0xde4361800f0b12 0x4600885e700a6) (w 0x434015800f004d 0x42009c0710002 0x4c00b8005032e 0x1b0c01085948023)))))) (q (q (q (q (w 0x163a007c011001e 0xcfc03d8013833e 0x1400785930b16 0x442ca8007002e) (w 0x40168016801f 0x11cc1fc83d48023 0x3bc1a6876102ba 0x4084818502e6)) (q (w 0x142248017000a 0x1b0c09a4019802e 0x1c00885950032 0x1d7403a4019801e) (w 0x154361800b1062 0x3dc27884fd0c22 0x5c2c5811b038a 0x6400885950002))) (q (q (w 0x4a005c007001e 0x5c002833f01be 0x164c3618001072e 0x15040e284fd0b16) (w 0x1bc003800b019e 0x1932007c593067e 0x8f402882bf029e 0xbdc05e87dd05d2)) (q (w 0x13c402985610176 0x46c00481c50892 0xe5c0ca818f0b16 0x17e400080070016) (w 0x4600b8005001e 0xc1402480670b29 0x400b80f7016e 0x440e284fd072e)))) (q (q (q (w 0x4600780070016 0x14000818f0891 0x6c00a4013802e 0x4c03180010812) (w 0xe5c00780110d86 0x1e00080070016 0x81c004809700b5 0x140008025013e)) (q (w 0x1c0408009802e 0xbdc03485608017 0x46c07b80bd00aa 0x2402b8001002e) (w 0x1c066800b000e 0x14a000c017000a 0x14001819b001a 0x1002e))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h55 h59 h61 h64 h79 h88 h92 h95 h109 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u39 := (R (R (R Z3969 u15 15) u79 79) u103 103)
  have u43 := (R (R (R Z3970 u15 15) u79 79) u107 107)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have good : Claims4 f s2082451 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2787,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z447 65),Z1606,Z3197,(R u65 Z447 65)⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z2061 u103 103) u112 112),Z3758,(R (R Z825 u79 79) u112 112)⟩,⟨(R Z1150 u24 24),(R u48 Z2450 48),Z3960,(R Z1150 u24 24)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1473 u61 61),(R (R Z2906 u119 119) u128 128),(R u65 Z130 65)⟩,⟨Z592,(R u43 Z1754 43),Z3327,Z592⟩,⟨Z960,(R u98 Z2154 98),Z3806,Z960⟩,⟨(R u88 Z1222 88),Z2604,Z4059,(R u88 Z1222 88)⟩⟩,⟨⟨(R u65 Z239 65),Z1514,Z2978,(R u65 Z239 65)⟩,⟨(R u109 Z654 109),(R u39 Z1855 39),Z3540,(R u109 Z654 109)⟩,⟨Z1025,(R u48 (R u43 Z2230 43) 48),Z3858,Z1025⟩,⟨(R Z1256 u17 17),(R Z2671 u50 50),Z4164,(R Z1256 u17 17)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1540,Z3071,(R (R Z348 u79 79) u103 103)⟩,⟨Z722,(R u98 Z1949 98),Z3632,Z722⟩,⟨(R Z1070 u81 81),(R u111 (R u109 Z2317 109) 111),(R (R Z3897 u15 15) u79 79),(R Z1070 u81 81)⟩,⟨(R u82 Z1322 82),Z2733,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1395,Z2794,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z497,(R Z1629 u64 64),(R (R Z3201 u61 61) u64 64),Z497⟩,⟨(R u82 Z907 82),Z2074,Z3762,(R u82 Z907 82)⟩,⟨(R u88 Z1156 88),(R (R u48 (R Z2459 u47 47) 48) u64 64),(R (R Z3966 u15 15) u79 79),(R u88 Z1156 88)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1494 u95 95),(R (R Z2933 u59 59) u61 61),(R Z190 u66 66)⟩,⟨(R Z612 u92 92),(R (R (R Z1794 u97 97) u103 103) u107 107),Z3337,(R Z612 u92 92)⟩,⟨(R Z964 u81 81),(R u98 Z2163 98),Z3828,(R Z964 u81 81)⟩,⟨(R u88 Z1226 88),(R (R Z2620 u55 55) u59 59),Z4073,(R u88 Z1226 88)⟩⟩,⟨⟨Z282,Z1520,Z2994,Z282⟩,⟨Z680,(R u109 Z1898 109),Z3572,Z680⟩,⟨Z1038,(R u48 Z2242 48),Z3868,Z1038⟩,⟨Z1267,Z2681,Z1267,Z1267⟩⟩,⟨⟨(R Z378 u24 24),Z1546,(R (R Z3093 u59 59) u64 64),(R Z378 u24 24)⟩,⟨(R u48 Z790 48),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3670,(R u48 Z790 48)⟩,⟨Z1076,(R u48 Z2342 48),Z3912,Z1076⟩,⟨(R u82 Z1334 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1404,(R Z2805 u114 114),(R u65 Z115 65)⟩,⟨(R u43 Z522 43),(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z3224 u125 125) u128 128),(R u43 Z522 43)⟩,⟨Z935,(R u109 Z2109 109),Z3774,Z935⟩,⟨(R u88 Z1211 88),Z2499,(R (R Z3978 u15 15) u79 79),(R u88 Z1211 88)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1499 u95 95) u125 125),Z2948,(R u1 Z213 1)⟩,⟨(R Z617 u92 92),(R u98 Z1827 98),Z3399,(R Z617 u92 92)⟩,⟨(R u18 Z973 18),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3832,(R u18 Z973 18)⟩,⟨(R u88 Z1231 88),(R Z2644 u123 123),Z4078,(R u88 Z1231 88)⟩⟩,⟨⟨Z300,Z1530,Z3001,Z300⟩,⟨Z710,(R u34 Z1912 34),Z3596,Z710⟩,⟨Z1053,(R (R Z2271 u107 107) u112 112),Z3877,Z1053⟩,⟨Z1274,Z2693,Z1274,Z1274⟩⟩,⟨⟨Z401,Z1551,(R (R Z3118 u123 123) u128 128),Z401⟩,⟨Z794,(R u48 (R u39 Z2013 39) 48),Z3686,Z794⟩,⟨(R u82 Z1108 82),(R u109 Z2361 109),Z3917,(R u82 Z1108 82)⟩,⟨Z1349,Z2755,Z1349,Z1349⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1413,(R (R (R Z2883 u24 24) u55 55) u64 64),(R u65 Z126 65)⟩,⟨Z546,(R u98 Z1739 98),(R (R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63) u64 64),Z546⟩,⟨Z950,(R u34 Z2125 34),Z3789,Z950⟩,⟨(R u88 Z1215 88),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4019,(R u88 Z1215 88)⟩⟩,⟨⟨(R u65 Z232 65),Z1506,(R (R Z2964 u123 123) u125 125),(R u65 Z232 65)⟩,⟨Z650,(R u98 Z1839 98),Z3495,Z650⟩,⟨(R u82 Z1000 82),Z2223,Z3839,(R u82 Z1000 82)⟩,⟨Z1242,Z2652,Z4158,Z1242⟩⟩,⟨⟨(R u39 Z316 39),Z1535,Z3010,(R u39 Z316 39)⟩,⟨Z718,(R u98 Z1937 98),Z3617,Z718⟩,⟨Z1063,(R u109 Z2309 109),Z3883,Z1063⟩,⟨(R Z1285 u81 81),Z2700,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u65 Z434 65),(R u63 Z1562 63),Z3177,(R u65 Z434 65)⟩,⟨Z814,(R u39 Z2021 39),Z3719,Z814⟩,⟨(R u88 (R u82 Z1115 82) 88),(R u109 Z2365 109),Z3938,(R u88 (R u82 Z1115 82) 88)⟩,⟨(R Z1364 u59 59),(R Z2778 u50 50),(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2788,(R u65 Z24 65)⟩,⟨(R u65 Z449 65),Z1609,(R (R Z3198 u61 61) u64 64),(R u65 Z449 65)⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z2062 u103 103) u112 112),Z3759,(R (R Z827 u79 79) u112 112)⟩,⟨(R (R Z1151 u24 24) u55 55),(R u48 Z2453 48),(R (R Z3963 u15 15) u79 79),(R (R Z1151 u24 24) u55 55)⟩⟩,⟨⟨Z172,Z1478,Z2912,Z172⟩,⟨Z595,(R u43 (R u39 Z1763 39) 43),Z3328,Z595⟩,⟨Z961,(R u98 Z2157 98),Z3813,Z961⟩,⟨(R u88 Z1223 88),(R (R Z2615 u55 55) u59 59),Z4061,(R u88 Z1223 88)⟩⟩,⟨⟨Z244,Z1515,(R Z2989 u50 50),Z244⟩,⟨(R u109 Z663 109),(R u39 Z1868 39),Z3542,(R u109 Z663 109)⟩,⟨Z1027,(R u43 Z2231 43),Z3860,Z1027⟩,⟨Z1262,Z2678,Z1262,Z1262⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1541,Z3085,(R (R Z350 u79 79) u103 103)⟩,⟨Z723,(R u98 Z1950 98),Z3639,Z723⟩,⟨(R Z1071 u81 81),(R (R u109 Z2327 109) u125 125),Z3901,(R Z1071 u81 81)⟩,⟨(R u82 Z1323 82),Z2736,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1399,Z2799,(R u1 Z99 1)⟩,⟨Z498,(R (R Z1630 u24 24) u64 64),Z3220,Z498⟩,⟨(R u82 Z910 82),(R u43 Z2080 43),Z3763,(R u82 Z910 82)⟩,⟨(R u88 Z1158 88),(R (R u48 (R Z2460 u47 47) 48) u64 64),(R (R Z3975 u15 15) u79 79),(R u88 Z1158 88)⟩⟩,⟨⟨Z194,(R (R Z1495 u95 95) u125 125),(R (R Z2934 u59 59) u61 61),Z194⟩,⟨(R Z614 u92 92),(R (R (R Z1798 u97 97) u103 103) u107 107),Z3339,(R Z614 u92 92)⟩,⟨(R Z966 u81 81),(R u43 Z2174 43),Z3829,(R Z966 u81 81)⟩,⟨(R u88 Z1227 88),Z2624,Z4074,(R u88 Z1227 88)⟩⟩,⟨⟨Z287,Z1527,Z2995,Z287⟩,⟨Z691,(R (R Z1901 u97 97) u103 103),Z3575,Z691⟩,⟨Z1039,Z2265,Z3873,Z1039⟩,⟨Z1268,Z2682,Z1268,Z1268⟩⟩,⟨⟨(R u88 Z391 88),Z1548,(R (R Z3094 u59 59) u64 64),(R u88 Z391 88)⟩,⟨Z791,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3680,Z791⟩,⟨(R u18 Z1082 18),(R u48 Z2343 48),Z3913,(R u18 Z1082 18)⟩,⟨(R Z1337 u92 92),(R Z2751 u125 125),(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1407,Z2859,(R u65 Z117 65)⟩,⟨(R u43 Z528 43),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3225 u125 125) u128 128),(R u43 Z528 43)⟩,⟨Z937,(R (R Z2114 u97 97) u107 107),Z3784,Z937⟩,⟨(R u88 Z1212 88),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z3979 u15 15) u79 79),(R u88 Z1212 88)⟩⟩,⟨⟨(R u65 Z225 65),Z1500,(R (R Z2959 u123 123) u125 125),(R u65 Z225 65)⟩,⟨Z618,(R u98 Z1828 98),Z3441,Z618⟩,⟨(R u18 Z974 18),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3833,(R u18 Z974 18)⟩,⟨(R u88 Z1234 88),(R (R Z2645 u119 119) u123 123),Z4153,(R u88 Z1234 88)⟩⟩,⟨⟨(R u39 Z304 39),Z1532,Z3003,(R u39 Z304 39)⟩,⟨Z713,(R u34 Z1916 34),Z3613,Z713⟩,⟨Z1057,(R u111 (R u109 Z2303 109) 111),Z3880,Z1057⟩,⟨Z1277,(R Z2695 u114 114),Z1277,Z1277⟩⟩,⟨⟨(R u1 Z417 1),Z1552,(R (R (R Z3119 u92 92) u123 123) u128 128),(R u1 Z417 1)⟩,⟨(R u48 Z795 48),(R u48 (R u39 Z2016 39) 48),Z3697,(R u48 Z795 48)⟩,⟨(R u82 Z1109 82),(R u109 Z2362 109),(R (R Z3919 u15 15) u79 79),(R u82 Z1109 82)⟩,⟨Z1352,Z2767,Z1352,Z1352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1447,(R (R (R Z2884 u24 24) u55 55) u64 64),(R u65 Z127 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3317,(R (R Z560 u79 79) u107 107)⟩,⟨Z951,(R u34 Z2134 34),Z3799,Z951⟩,⟨(R u88 Z1216 88),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4045,(R u88 Z1216 88)⟩⟩,⟨⟨(R u65 Z233 65),Z1507,Z2965,(R u65 Z233 65)⟩,⟨(R u109 Z651 109),(R u98 Z1841 98),Z3496,(R u109 Z651 109)⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u48 (R u43 Z2224 43) 48),Z3840,(R u88 (R u82 Z1008 82) 88)⟩,⟨Z1247,Z2653,Z4160,Z1247⟩⟩,⟨⟨(R u39 Z319 39),Z1536,(R Z3015 u114 114),(R u39 Z319 39)⟩,⟨Z719,(R u98 Z1942 98),Z3618,Z719⟩,⟨Z1064,(R u109 Z2311 109),Z3884,Z1064⟩,⟨(R Z1286 u81 81),Z2710,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u65 Z440 65),(R u63 Z1566 63),Z3194,(R u65 Z440 65)⟩,⟨Z815,(R u48 Z2028 48),Z3721,Z815⟩,⟨(R u82 Z1120 82),Z2374,(R (R Z3940 u15 15) u79 79),(R u82 Z1120 82)⟩,⟨(R Z1367 u59 59),Z2781,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2789,(R u65 Z25 65)⟩,⟨(R u65 Z452 65),Z1618,(R (R Z3199 u61 61) u64 64),(R u65 Z452 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2064,Z3760,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1153 u24 24) u55 55),(R (R u48 (R Z2456 u47 47) 48) u64 64),(R (R Z3964 u15 15) u79 79),(R (R Z1153 u24 24) u55 55)⟩⟩,⟨⟨Z184,Z1479,Z2921,Z184⟩,⟨Z598,(R u43 (R u39 Z1764 39) 43),Z3333,Z598⟩,⟨Z962,(R u98 Z2160 98),Z3826,Z962⟩,⟨(R u88 Z1224 88),(R (R Z2616 u55 55) u59 59),Z4063,(R u88 Z1224 88)⟩⟩,⟨⟨(R Z272 u2 2),Z1516,(R Z2991 u50 50),(R Z272 u2 2)⟩,⟨(R u109 Z664 109),(R (R Z1877 u33 33) u45 45),Z3543,(R u109 Z664 109)⟩,⟨Z1032,(R u43 Z2233 43),Z3861,Z1032⟩,⟨Z1264,Z2679,Z1264,Z1264⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1542,Z3091,(R (R Z351 u79 79) u103 103)⟩,⟨Z777,Z1955,Z3641,Z777⟩,⟨(R Z1072 u81 81),Z2329,Z3902,(R Z1072 u81 81)⟩,⟨(R u82 Z1331 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1400,(R Z2801 u114 114),(R u1 Z101 1)⟩,⟨(R Z510 u66 66),(R (R Z1631 u24 24) u64 64),Z3221,(R Z510 u66 66)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2089 u33 33) u45 45),Z3764,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R u48 Z2461 48) u64 64),(R (R Z3976 u15 15) u79 79),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1496 u95 95) u125 125),(R (R Z2935 u59 59) u61 61),(R u1 Z207 1)⟩,⟨(R Z615 u92 92),(R u34 Z1811 34),Z3341,(R Z615 u92 92)⟩,⟨(R Z967 u81 81),(R u43 Z2179 43),Z3830,(R Z967 u81 81)⟩,⟨(R u88 Z1228 88),(R (R Z2641 u119 119) u123 123),Z4075,(R u88 Z1228 88)⟩⟩,⟨⟨Z288,Z1528,Z2997,Z288⟩,⟨Z701,Z1905,Z3579,Z701⟩,⟨Z1051,Z2269,Z3874,Z1051⟩,⟨Z1271,Z2690,Z1271,Z1271⟩⟩,⟨⟨(R u88 Z395 88),Z1549,(R (R Z3096 u59 59) u64 64),(R u88 Z395 88)⟩,⟨(R u48 Z792 48),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3683,(R u48 Z792 48)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R u48 Z2344 48),Z3914,(R u88 (R u82 Z1103 82) 88)⟩,⟨Z1342,(R (R Z2752 u119 119) u125 125),Z1342,Z1342⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1411,(R (R Z2880 u55 55) u64 64),(R u65 Z118 65)⟩,⟨(R u43 Z532 43),(R u98 Z1735 98),(R (R Z3226 u125 125) u128 128),(R u43 Z532 43)⟩,⟨(R Z940 u17 17),Z2117,Z3786,(R Z940 u17 17)⟩,⟨(R u88 Z1213 88),Z2525,(R (R Z3980 u15 15) u79 79),(R u88 Z1213 88)⟩⟩,⟨⟨(R u65 Z226 65),Z1503,(R (R Z2960 u123 123) u125 125),(R u65 Z226 65)⟩,⟨Z624,(R u98 Z1836 98),Z3488,Z624⟩,⟨(R u88 (R u82 Z997 82) 88),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3835,(R u88 (R u82 Z997 82) 88)⟩,⟨Z1235,(R (R Z2646 u119 119) u123 123),Z4154,Z1235⟩⟩,⟨⟨(R u39 Z307 39),Z1533,Z3004,(R u39 Z307 39)⟩,⟨Z714,(R u34 Z1922 34),Z3614,Z714⟩,⟨Z1058,(R u111 (R u109 Z2304 109) 111),Z3881,Z1058⟩,⟨Z1280,(R Z2696 u114 114),Z1280,Z1280⟩⟩,⟨⟨(R u1 Z421 1),(R u63 Z1557 63),(R (R (R Z3120 u92 92) u123 123) u128 128),(R u1 Z421 1)⟩,⟨(R u48 Z796 48),(R u48 (R u39 Z2019 39) 48),Z3706,(R u48 Z796 48)⟩,⟨(R u88 (R u82 Z1113 82) 88),(R u109 Z2363 109),Z3924,(R u88 (R u82 Z1113 82) 88)⟩,⟨Z1355,Z2768,Z1355,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1469 u61 61),(R u88 Z2898 88),(R u65 Z128 65)⟩,⟨(R (R Z564 u79 79) u107 107),Z1746,Z3318,(R (R Z564 u79 79) u107 107)⟩,⟨Z952,(R u98 Z2145 98),Z3801,Z952⟩,⟨(R u88 Z1217 88),Z2594,Z4046,(R u88 Z1217 88)⟩⟩,⟨⟨(R u65 Z237 65),Z1510,Z2966,(R u65 Z237 65)⟩,⟨Z652,Z1850,Z3500,Z652⟩,⟨(R u88 (R u82 Z1009 82) 88),(R u48 (R u43 Z2228 43) 48),Z3848,(R u88 (R u82 Z1009 82) 88)⟩,⟨Z1248,Z2664,Z4162,Z1248⟩⟩,⟨⟨Z329,Z1538,(R Z3016 u114 114),Z329⟩,⟨Z720,(R u98 Z1943 98),Z3619,Z720⟩,⟨Z1065,(R u111 (R u109 Z2313 109) 111),Z3885,Z1065⟩,⟨Z1288,(R (R Z2722 u55 55) u61 61),Z1288,Z1288⟩⟩,⟨⟨(R u65 Z443 65),(R u63 Z1568 63),Z3195,(R u65 Z443 65)⟩,⟨Z817,(R u48 Z2031 48),Z3722,Z817⟩,⟨(R u82 Z1121 82),Z2375,Z3945,(R u82 Z1121 82)⟩,⟨Z1381,Z2782,Z1381,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1393 u95 95) u123 123),Z2793,(R u65 Z28 65)⟩,⟨Z486,(R (R Z1628 u24 24) u64 64),(R (R Z3200 u61 61) u64 64),Z486⟩,⟨(R u82 Z906 82),(R u43 Z2067 43),Z3761,(R u82 Z906 82)⟩,⟨(R (R Z1154 u24 24) u55 55),(R (R u48 (R Z2458 u47 47) 48) u64 64),(R (R Z3965 u15 15) u79 79),(R (R Z1154 u24 24) u55 55)⟩⟩,⟨⟨Z185,Z1490,Z2922,Z185⟩,⟨Z604,Z1782,Z3335,Z604⟩,⟨Z963,(R u98 Z2161 98),Z3827,Z963⟩,⟨(R u88 Z1225 88),(R (R Z2619 u55 55) u59 59),Z4064,(R u88 Z1225 88)⟩⟩,⟨⟨Z275,Z1519,Z2992,Z275⟩,⟨Z671,(R u109 Z1886 109),Z3553,Z671⟩,⟨Z1037,(R u48 Z2240 48),Z3866,Z1037⟩,⟨Z1265,Z2680,Z1265,Z1265⟩⟩,⟨⟨(R Z377 u24 24),Z1545,(R (R Z3092 u59 59) u64 64),(R Z377 u24 24)⟩,⟨Z789,(R u39 Z1962 39),Z3661,Z789⟩,⟨(R Z1074 u81 81),(R u48 Z2341 48),Z3903,(R Z1074 u81 81)⟩,⟨(R u82 Z1332 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1401,(R Z2802 u114 114),(R u1 Z102 1)⟩,⟨Z512,(R u88 Z1646 88),Z3223,Z512⟩,⟨Z917,(R u109 Z2096 109),Z3765,Z917⟩,⟨(R u88 Z1210 88),Z2488,(R (R Z3977 u15 15) u79 79),(R u88 Z1210 88)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1497 u95 95) u125 125),(R (R Z2938 u59 59) u61 61),(R u1 Z211 1)⟩,⟨(R Z616 u92 92),(R u98 Z1826 98),Z3378,(R Z616 u92 92)⟩,⟨Z970,(R u43 Z2185 43),Z3831,Z970⟩,⟨(R u88 Z1230 88),(R (R Z2642 u119 119) u123 123),Z4077,(R u88 Z1230 88)⟩⟩,⟨⟨(R Z296 u66 66),Z1529,Z2998,(R Z296 u66 66)⟩,⟨Z703,(R u34 Z1910 34),Z3591,Z703⟩,⟨Z1052,(R (R Z2270 u107 107) u112 112),Z3875,Z1052⟩,⟨Z1273,Z2691,Z1273,Z1273⟩⟩,⟨⟨(R u88 Z398 88),Z1550,Z3111,(R u88 Z398 88)⟩,⟨(R u48 Z793 48),Z2011,Z3684,(R u48 Z793 48)⟩,⟨(R u82 Z1107 82),(R u48 Z2345 48),Z3915,(R u82 Z1107 82)⟩,⟨Z1343,Z2753,Z1343,Z1343⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1412,(R (R (R Z2881 u24 24) u55 55) u64 64),(R u65 Z125 65)⟩,⟨Z541,(R u98 Z1736 98),(R (R Z3227 u125 125) u128 128),Z541⟩,⟨Z948,(R u34 Z2122 34),Z3787,Z948⟩,⟨(R u88 Z1214 88),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4018,(R u88 Z1214 88)⟩⟩,⟨⟨(R u65 Z231 65),Z1504,(R (R Z2961 u123 123) u125 125),(R u65 Z231 65)⟩,⟨(R (R Z640 u15 15) u45 45),(R u98 Z1837 98),Z3491,(R (R Z640 u15 15) u45 45)⟩,⟨(R u82 Z999 82),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3837,(R u82 Z999 82)⟩,⟨Z1236,Z2647,Z4157,Z1236⟩⟩,⟨⟨(R u39 Z310 39),Z1534,Z3007,(R u39 Z310 39)⟩,⟨Z716,(R u98 Z1936 98),Z3616,Z716⟩,⟨Z1059,(R u111 (R u109 Z2306 109) 111),Z3882,Z1059⟩,⟨(R Z1282 u81 81),(R Z2699 u114 114),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u1 Z424 1),(R u63 Z1560 63),(R (R (R Z3122 u92 92) u123 123) u128 128),(R u1 Z424 1)⟩,⟨(R u48 Z797 48),(R u48 (R u39 Z2020 39) 48),Z3716,(R u48 Z797 48)⟩,⟨(R u88 (R u82 Z1114 82) 88),(R u109 Z2364 109),Z3936,(R u88 (R u82 Z1114 82) 88)⟩,⟨(R Z1363 u59 59),(R Z2776 u50 50),(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1470 u61 61),(R u88 Z2901 88),(R u65 Z129 65)⟩,⟨Z565,(R u43 (R u39 Z1751 39) 43),Z3319,Z565⟩,⟨Z953,(R u98 Z2151 98),Z3803,Z953⟩,⟨(R u88 Z1218 88),Z2598,Z4050,(R u88 Z1218 88)⟩⟩,⟨⟨(R u65 Z238 65),Z1513,Z2977,(R u65 Z238 65)⟩,⟨(R u109 Z653 109),Z1852,Z3536,(R u109 Z653 109)⟩,⟨Z1023,(R u48 (R u43 Z2229 43) 48),Z3854,Z1023⟩,⟨Z1254,Z2665,Z4163,Z1254⟩⟩,⟨⟨Z332,Z1539,(R Z3017 u114 114),Z332⟩,⟨Z721,(R u98 Z1948 98),Z3620,Z721⟩,⟨Z1069,(R u111 (R u109 Z2315 109) 111),Z3886,Z1069⟩,⟨(R u82 Z1319 82),(R (R Z2724 u55 55) u61 61),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z446 65),(R u63 Z1571 63),Z3196,(R u65 Z446 65)⟩,⟨Z820,(R (R Z2059 u103 103) u112 112),Z3756,Z820⟩,⟨Z1129,(R u48 Z2446 48),Z3946,Z1129⟩,⟨(R (R Z1388 u92 92) u95 95),Z2783,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
