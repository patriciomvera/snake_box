import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2570702 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 128652524994576) (lf 141838208024582) (lf 141838208024582)) (lf 1053944578930204810) (lf 13758980237) (lf 131957100691630)) (node (node (lf 95667176464522) (lf 119859653066816) (lf 95667176464522) (lf 95667176464522)) (lf 63225610002451) (lf 7852499029) (lf 136904835801273)) (node (lf 119307280507017) (lf 94300641436780481642561560) (lf 120960977551514) (lf 3309867)) (node (lf 105563922071704) (lf 106115221553312) (lf 62129454243913) (lf 3473761))) (node (node (node (lf 11208351879) (lf 138548666662936) (lf 11208351879) (lf 11208351879)) (lf 26941189349391) (lf 1712209) (lf 64329148424243)) (node (node (lf 5570453523) (lf 131956025983066) (lf 5570453523) (lf 5570453523)) (lf 1089971177462849682) (lf 1540279456911474710) (lf 16980541676)) (node (lf 50031738707987) (lf 136901614182553) (lf 121510733455517) (lf 3277113)) (node (lf 100617059377319) (lf 12027736550504451858438) (lf 1080992019110232232) (lf 3391851))) (node (node (node (lf 1812062219) (lf 1753174) (lf 1812062219) (lf 1812062219)) (lf 35737416622121) (lf 50033618231379) (lf 68727597867123)) (node (node (lf 99516339658901) (lf 136355683172466) (lf 99516339658901) (lf 99516339658901)) (lf 31339772796967) (lf 5973401625) (lf 3162371)) (node (lf 1286173) (lf 102816283967642) (lf 1585317652275527712) (lf 3260741)) (node (lf 7046832169) (lf 13490512009) (lf 15772442795) (lf 3424627))) (node (node (node (lf 86321394720907) (lf 119858981978166) (lf 86321394720907) (lf 86321394720907)) (lf 106114751766673) (lf 120410819158163) (lf 1135043461982863540)) (node (lf 118209782145171) (lf 1515577) (lf 1117012018962530504) (lf 3211543)) (node (lf 990879889489084556) (lf 68723570810909) (lf 57731273482279) (lf 3408215)) (node (lf 58827831877675) (lf 120410282221707) (lf 139104127639757) (lf 3383707)))) (node (node (node (node (lf 9799024774) (lf 138548129792016) (lf 9799024774) (lf 9799024774)) (lf 7315234859) (lf 15906611405) (lf 62129722499121)) (node (node (lf 6493974569610265067656) (lf 133053792796736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11289920815357093109778) (lf 14295916693) (lf 1121530463204868280)) (node (lf 119309428072601) (lf 106115288719529) (lf 6241869901) (lf 3457327)) (node (lf 1482925) (lf 1679561) (lf 66528037642313) (lf 3162467))) (node (node (node (lf 13356032135) (lf 117658213859356) (lf 13356032135) (lf 13356032135)) (lf 1360113478899417102) (lf 925777) (lf 1666395641519685682)) (node (node (lf 10403111059) (lf 128658296356966) (lf 10403111059) (lf 10403111059)) (lf 4094074931) (lf 119311441748119) (lf 139104597410012)) (node (lf 102814874558611) (lf 1531963) (lf 139103053717661) (lf 3277117)) (node (lf 100617059360903) (lf 117661167575174) (lf 59930565173323) (lf 3178861))) (node (node (node (lf 5033385995) (lf 1966192) (lf 5033385995) (lf 5033385995)) (lf 62125695688721) (lf 63227623530515) (lf 68727597867093)) (node (lf 954862087519248530) (lf 1396146674501730326) (lf 5973385241) (lf 3260675)) (node (lf 51131384602653) (lf 35738222026781) (lf 12987084339227268874272) (lf 3211591)) (node (lf 12416524455) (lf 14564270217) (lf 68727060930667) (lf 3252619))) (node (node (node (lf 95118293082253) (lf 136351656640566) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607913) (lf 133605361344659) (lf 2039929)) (node (lf 963870385950048390) (lf 35737953558553) (lf 51133398278219) (lf 3277083)) (node (lf 18143888220177) (lf 35738222010401) (lf 1612345298024710182) (lf 3539287)) (node (lf 58827831861259) (lf 128657491845258) (lf 139104396091565) (lf 3506559)))) (node (node (node (node (lf 4764852231) (lf 102264782405656) (lf 4764852231) (lf 4764852231)) (lf 11879686315) (lf 5436432455) (lf 13577380161132188794928)) (node (node (lf 7674638256168252850312) (lf 126458199326806) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 102816485367955) (lf 16443482325) (lf 68727329366077)) (node (lf 7969822186296669536392) (lf 136901614297257) (lf 68725718605853) (lf 3277107)) (node (lf 56628003282983) (lf 1630279) (lf 13282196226605859799080) (lf 3424615))) (node (node (node (lf 92918464454791) (lf 131951865233436) (lf 92918464454791) (lf 92918464454791)) (lf 11879702699) (lf 7583965257) (lf 134706483585203)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (lf 7852236853) (lf 118761685926038) (lf 1056893)) (node (lf 120409073885339) (lf 1414163272303001626) (lf 1135028616763703452) (lf 3440961)) (node (lf 1035923583082487942) (lf 5973286983) (lf 1630362445917274154) (lf 3375473))) (node (node (node (lf 13624254603) (lf 100067235512366) (lf 13624254603) (lf 13624254603)) (lf 62126769446929) (lf 63228026183699) (lf 13724936103172250435636)) (node (lf 47832446984211) (lf 101717107859607) (lf 103972048106303450790821912) (lf 3350935)) (node (lf 121506840682651) (lf 33539064438813) (lf 194621209362531) (lf 3359055)) (node (lf 11879653513) (lf 6107537483) (lf 68726792478765) (lf 3506553))) (node (node (node (lf 918828892453707914) (lf 119859250413626) (lf 918828892453707914) (lf 918828892453707914)) (lf 8855234388183685070992) (lf 1089990970819895442) (lf 66527500640313)) (node (lf 84628054252200188107210772) (lf 35737953542169) (lf 1558296054712647706) (lf 3227941)) (node (lf 2214797329) (lf 11806492703664571351072) (lf 15638257831) (lf 3473755)) (node (lf 102816082665643) (lf 7315497035) (lf 1080994218401956012) (lf 1179664)))) (node (node (node (node (lf 10134560903) (lf 128653061865496) (lf 10134560903) (lf 10134560903)) (lf 15906218125) (lf 183623811153990) (lf 1085497268139327664)) (node (node (lf 3422740499) (lf 136353804124246) (lf 3422740499) (lf 3422740499)) (lf 133603213631667) (lf 48934106587207) (lf 14020102025498824769596)) (node (lf 32437539397651) (lf 136901614280857) (lf 6241755165) (lf 3424567)) (node (lf 56628003266567) (lf 6912925767) (lf 136905372803273) (lf 3211625))) (node (node (node (lf 110511187435657) (lf 1425454) (lf 110511187435657) (lf 110511187435657)) (lf 792729753094504590) (lf 131955422757064) (lf 134156727763122)) (node (node (lf 29139004497941) (lf 138554169589866) (lf 29139004497941) (lf 29139004497941)) (lf 12416622741) (lf 1777753) (lf 8658034753)) (node (lf 981870491076804746) (lf 102816283967642) (lf 6241853473) (lf 3547567)) (node (lf 3288670247) (lf 7047159881) (lf 15906726059) (lf 3482023))) (node (node (node (lf 11476885643) (lf 131953073193006) (lf 11476885643) (lf 11476885643)) (lf 97318524493969) (lf 120410953392339) (lf 139104664576213)) (node (lf 118207768879251) (lf 101167352135830) (lf 119311441666201) (lf 3547567)) (node (lf 121506572181645) (lf 68723839311925) (lf 16242229475) (lf 3162451)) (node (lf 8560118009301034123400) (lf 7181262859) (lf 13429788191944845393964) (lf 3391869))) (node (node (node (lf 3154239499) (lf 133053390143546) (lf 3154239499) (lf 3154239499)) (lf 63225878454323) (lf 6241820755) (lf 13872528070709319761976)) (node (lf 119307280507029) (lf 66524816023593) (lf 121510733373595) (lf 3162407)) (node (lf 106113677893785) (lf 106115221553312) (lf 127008828350631) (lf 3318163)) (node (lf 129205167055019) (lf 7315628109) (lf 1974447) (lf 105562780467216))))) (node (node (node (node (node (lf 1138823) (lf 131951059927056) (lf 1138823) (lf 1138823)) (lf 1417261) (lf 14832771277) (lf 1974385)) (node (node (lf 95667109314694) (lf 126456722931776) (lf 95667109314694) (lf 95667109314694)) (lf 63225878437907) (lf 14564368595) (lf 136905574121688)) (node (lf 119307817394325) (lf 106115288719541) (lf 120410617757850) (lf 3359023)) (node (lf 160532187676712) (lf 696393) (lf 62129454243881) (lf 3490145))) (node (node (node (lf 13355835527) (lf 1277980) (lf 13355835527) (lf 13355835527)) (lf 26941189316623) (lf 663629) (lf 63228563054643)) (node (node (lf 10403094675) (lf 133055537627226) (lf 10403094675) (lf 10403094675)) (lf 1089973376486105234) (lf 1540279456911376406) (lf 16980541660)) (node (lf 50031738707979) (lf 7084382990303170461848) (lf 139103053766861) (lf 3359035)) (node (lf 96218610196615) (lf 127008023060679) (lf 1117020816129196200) (lf 3457387))) (node (node (node (lf 2885804043) (lf 1785946) (lf 2885804043) (lf 2885804043)) (lf 62125695688745) (lf 63227757764691) (lf 66528306159701)) (node (node (lf 117108525703317) (lf 138554706460786) (lf 117108525703317) (lf 117108525703317)) (lf 31339772796951) (lf 66526426882121) (lf 3187075)) (node (lf 33537319477275) (lf 102816283967642) (lf 1585337443753328672) (lf 3293509)) (node (lf 7046897705) (lf 14564335817) (lf 15772246187) (lf 3277173))) (node (node (node (lf 112709673787531) (lf 126456051843126) (lf 112709673787531) (lf 112709673787531)) (lf 132504104607917) (lf 133605361377491) (lf 1117027414004367540)) (node (lf 118209782145159) (lf 35737953558581) (lf 977398781112287384) (lf 3277079)) (node (lf 990878240020267148) (lf 95509714816837451367415836) (lf 1612345848116297798) (lf 3424599)) (node (lf 32438747488267) (lf 129206375243915) (lf 139104127639725) (lf 3408255)))) (node (node (node (node (lf 1105927) (lf 85772107743256) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 14832738445) (lf 62129454063665)) (node (node (lf 7674566190327676371080) (lf 136352327729216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 102816619602099) (lf 14832836821) (lf 136904768684216)) (node (lf 6789122479188201341064) (lf 106115288719513) (lf 8389369947) (lf 3506479)) (node (lf 12081004712) (lf 1745097) (lf 66528037642281) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 119857237147676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1360113478899384334) (lf 663569) (lf 1666395090623021106)) (node (node (lf 12013723795) (lf 131956831289446) (lf 12013723795) (lf 12013723795)) (lf 7852171315) (lf 119311441649815) (lf 3129472)) (node (lf 120407060603027) (lf 33539064487979) (lf 139103053652125) (lf 3350935)) (node (lf 127005875364007) (lf 126457260597382) (lf 58830516477995) (lf 3244397))) (node (node (node (lf 5033517067) (lf 1982578) (lf 5033517067) (lf 5033517067)) (lf 62126769446957) (lf 63228026216531) (lf 68727597867061)) (node (lf 1237015) (lf 1396146124410372118) (lf 8120901705) (lf 3285391)) (node (lf 85837127663781805736280084) (lf 68723839311931) (lf 1859683) (lf 3162443)) (node (lf 11342766217) (lf 15638012041) (lf 62129722712141) (lf 3375481))) (node (node (node (lf 112710479126669) (lf 138550679928886) (lf 112710479126669) (lf 112710479126669)) (lf 132503030800529) (lf 1089990970954121427) (lf 66528306077785)) (node (lf 1253401) (lf 66524816023607) (lf 51133398212635) (lf 3391773)) (node (lf 2214830105) (lf 35738221944865) (lf 15638257891) (lf 3211609)) (node (lf 10994520702001000833034) (lf 1679437) (lf 139104127393965) (lf 3539327)))) (node (node (node (node (lf 2617434119) (lf 105563317338136) (lf 2617434119) (lf 2617434119)) (lf 15906218155) (lf 5436432399) (lf 13577380161131920359472)) (node (node (lf 7674638256168252833928) (lf 128657222615126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133603213615283) (lf 14832803989) (lf 68727329235005)) (node (lf 7969822190145161576584) (lf 136901614297241) (lf 8389369941) (lf 3309875)) (node (lf 56628540153895) (lf 5839069255) (lf 136905372803303) (lf 3457383))) (node (node (node (lf 92919001325703) (lf 133051376877596) (lf 92919001325703) (lf 92919001325703)) (lf 11879702695) (lf 7583965201) (lf 133605898215603)) (node (node (lf 14161436819) (lf 131957099724906) (lf 14161436819) (lf 14161436819)) (lf 12416622771) (lf 972895731106496662) (lf 8658067521)) (node (lf 120409073868947) (lf 1414163272302936090) (lf 1135028616763637916) (lf 3473729)) (node (lf 1035927981128999046) (lf 7047028807) (lf 1630361895557480490) (lf 3408241))) (node (node (node (lf 10403045515) (lf 105564793733166) (lf 10403045515) (lf 10403045515)) (lf 106114751783085) (lf 12470404365078758055954) (lf 139104933028083)) (node (lf 47832446984199) (lf 100617327796375) (lf 136903762043093) (lf 3449251)) (node (lf 121506572230805) (lf 68723570860077) (lf 194621209395299) (lf 3408207)) (node (lf 15637815465) (lf 7181279307) (lf 68727060930637) (lf 3187075))) (node (node (node (lf 1171471) (lf 126456320278586) (lf 1171471) (lf 1171471)) (lf 1466419) (lf 1089990970954113170) (lf 13872528070710125199448)) (node (lf 84628054252200188107210760) (lf 66524816023605) (lf 1558296054712582170) (lf 3260709)) (node (lf 4362346521) (lf 11806492703664571285536) (lf 128108608413863) (lf 3490139)) (node (lf 102815948431499) (lf 6241787981) (lf 1135039063399170220) (lf 95667175669776)))) (node (node (node (node (lf 11208302727) (lf 131951596797976) (lf 11208302727) (lf 11208302727)) (lf 1062946280693907596) (lf 183623811153934) (lf 1990771)) (node (node (lf 5570224147) (lf 138552827412566) (lf 5570224147) (lf 5570224147)) (lf 133602945163411) (lf 48934106587159) (lf 14020102025498287898684)) (node (lf 50029725442067) (lf 106115288604825) (lf 8389369885) (lf 3506487)) (node (lf 56628540137479) (lf 5839052807) (lf 136905372803241) (lf 3309929))) (node (node (node (lf 900812294115631238) (lf 1490998) (lf 900812294115631238) (lf 900812294115631238)) (lf 1450033) (lf 131955422757008) (lf 1099011914909499570)) (node (node (lf 46731190542357) (lf 133057014022256) (lf 46731190542357) (lf 46731190542357)) (lf 16443187381) (lf 5973401685) (lf 1056881)) (node (lf 981886983818403986) (lf 12550815914) (lf 6241787937) (lf 3178821)) (node (lf 3825541159) (lf 14027399367) (lf 130307900334251) (lf 3506545))) (node (node (node (lf 13624369291) (lf 136351119769646) (lf 13624369291) (lf 13624369291)) (lf 106114751783057) (lf 133605092925651) (lf 139104664576181)) (node (lf 100615582834823) (lf 828762948696850582) (lf 136903762043033) (lf 3383707)) (node (lf 720662262378037388) (lf 35738221912093) (lf 16242262243) (lf 3293523)) (node (lf 1400875) (lf 58829979607051) (lf 13429788193594314162220) (lf 3416479))) (node (node (node (lf 3154239495) (lf 136351925076026) (lf 3154239495) (lf 3154239495)) (lf 63225475784723) (lf 7852433491) (lf 136905641238745)) (node (lf 101715631349911) (lf 66524816023577) (lf 120410684874907) (lf 3326247)) (node (lf 106113677893777) (lf 12953518256) (lf 1044962122311188646) (lf 3375457)) (node (lf 129205167022219) (lf 14027432139) (lf 1925351) (lf 117657408552976))))) (node (node (node (node (node (lf 1204359) (lf 133050571571216) (lf 1204359) (lf 1204359)) (lf 3288703019) (lf 15906513101) (lf 62129722695761)) (node (node (lf 82209907429036952849072136) (lf 128655746220096) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11289668611578937106450) (lf 14832804051) (lf 136905574121656)) (node (lf 119307280490633) (lf 101717107974297) (lf 1810525) (lf 3408175)) (node (lf 1417385) (lf 696397) (lf 66527500755017) (lf 3514795))) (node (node (node (lf 11208417415) (lf 102265050841116) (lf 11208417415) (lf 11208417415)) (lf 25841409253391) (lf 663625) (lf 1666395641519816786)) (node (node (lf 12013707411) (lf 136354072559706) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 1540278906820018198) (lf 16980476124)) (node (lf 10404224881745549475850) (lf 9150418326558640242840) (lf 121510733389981) (lf 3391803)) (node (lf 100616656707719) (lf 118210990497927) (lf 1117024664621220008) (lf 3506539))) (node (node (node (lf 5033287691) (lf 1884262) (lf 5033287691) (lf 5033287691)) (lf 35737416622097) (lf 47834460741651) (lf 66528306159669)) (node (node (lf 954848893111279762) (lf 138555109113976) (lf 954848893111279762) (lf 954848893111279762)) (lf 1396146674501828646) (lf 66526426882073) (lf 3195139)) (node (lf 51129505521691) (lf 35738222026805) (lf 1585337443753263136) (lf 3342661)) (node (lf 7046766601) (lf 15638077641) (lf 1062978719843958954) (lf 3309941))) (node (node (node (lf 95118293049483) (lf 128655075131446) (lf 95118293049483) (lf 95118293049483)) (lf 132503030833297) (lf 120410953375891) (lf 1135041812513849524)) (node (lf 819738705199775878) (lf 66524279136309) (lf 1117012018828214424) (lf 3522841)) (node (lf 990879889489035404) (lf 1581121) (lf 1612345848116297766) (lf 3473751)) (node (lf 58827831894059) (lf 129207314768011) (lf 130307900154029) (lf 3441023)))) (node (node (node (node (lf 1543626759) (lf 1245208) (lf 1543626759) (lf 1543626759)) (lf 7315267629) (lf 15906480269) (lf 13577380161132188991568)) (node (node (lf 7674638247921714299016) (lf 138551351017536) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 100617462112403) (lf 16443449557) (lf 2072701)) (node (lf 7969714099905612644488) (lf 136902151184567) (lf 6241869853) (lf 3522863)) (node (lf 1368103) (lf 1745101) (lf 13282160193960348811304) (lf 3342691))) (node (node (node (lf 13745036271623) (lf 126454307012636) (lf 13745036271623) (lf 13745036271623)) (lf 1360112928808026126) (lf 7583965201) (lf 134706483716307)) (node (node (lf 14161207443) (lf 133056342933606) (lf 14161207443) (lf 14161207443)) (lf 4094107701) (lf 118761685926086) (lf 8658067577)) (node (lf 102814874558603) (lf 33539064422427) (lf 1135028616763703500) (lf 3375425)) (node (lf 127005875298439) (lf 1646665) (lf 1630362445917470794) (lf 3342701))) (node (node (node (lf 10403029131) (lf 2031736) (lf 10403029131) (lf 10403029131)) (lf 35737416572945) (lf 50033618214931) (lf 13724918087124272185396)) (node (lf 30238247673875) (lf 101717107957927) (lf 5973286937) (lf 3293443)) (node (lf 85837127663781805736280076) (lf 33539064504349) (lf 63229100089443) (lf 3195211)) (node (lf 15637749927) (lf 8560262142083443769480) (lf 62129722712109) (lf 3424633))) (node (node (node (lf 112711552966797) (lf 105565599039546) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607889) (lf 981902380739747986) (lf 66528306077753)) (node (lf 31338296188951) (lf 66524279136297) (lf 50033349713947) (lf 3178789)) (node (lf 2214830097) (lf 35737953509409) (lf 128108608643271) (lf 3359067)) (node (lf 10994736874783114616842) (lf 5436448843) (lf 1135039063399416012) (lf 83572547584016)))) (node (node (node (node (lf 4764917767) (lf 117657945423896) (lf 4764917767) (lf 4764917767)) (lf 11879686285) (lf 5436399631) (lf 16175177905)) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (lf 133602810945683) (lf 16443416725) (lf 14020102025498824900700)) (node (lf 7969822190145161560200) (lf 106115288703129) (lf 6241820701) (lf 3326259)) (node (lf 30239724199943) (lf 6912811079) (lf 136904835915977) (lf 3506535))) (node (node (node (lf 110511187370119) (lf 136349911810076) (lf 110511187370119) (lf 110511187370119)) (lf 11745452199) (lf 132505178579089) (lf 134156727894226)) (node (node (lf 7748434236364146507923) (lf 133056611369066) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170901) (lf 118761685827734) (lf 8658034801)) (node (lf 120409073868939) (lf 1414162721943142426) (lf 1135028616360984732) (lf 3506497)) (node (lf 1035927981531652230) (lf 5973352521) (lf 15906726115) (lf 3441009))) (node (node (node (lf 11476787339) (lf 119858445107246) (lf 11476787339) (lf 11476787339)) (lf 97318524526737) (lf 12470512451469814947858) (lf 136905641320661)) (node (lf 10256632912558071889926) (lf 828762948696850582) (lf 119311441764505) (lf 3482023)) (node (lf 121506572230797) (lf 68723570860061) (lf 133606435250403) (lf 3457359)) (node (lf 15637881001) (lf 7181393995) (lf 68727060930605) (lf 3219847))) (node (node (node (lf 1140973575) (lf 128655343566906) (lf 1140973575) (lf 1140973575)) (lf 32439284441139) (lf 1744981) (lf 13872528070710125199416)) (node (lf 84122774184073) (lf 66524279119897) (lf 1558295504352788506) (lf 3309861)) (node (lf 4362346513) (lf 11806492703664302850080) (lf 15504007367) (lf 3539291)) (node (lf 129205167038635) (lf 7315529805) (lf 1974507) (lf 100065222246416)))) (node (node (node (node (lf 13355786375) (lf 133051108442136) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 183623811121166) (lf 64329148555347)) (node (node (lf 3422773267) (lf 126458467762266) (lf 3422773267) (lf 3422773267)) (lf 133603213598867) (lf 48934106488855) (lf 139104664527069)) (node (lf 32437539397643) (lf 136902151184553) (lf 105181121517887267174711324) (lf 3522871)) (node (lf 10847144907794660253702) (lf 6912794631) (lf 136904835670185) (lf 3342697))) (node (node (node (lf 900812294652502150) (lf 1523770) (lf 900812294652502150) (lf 900812294652502150)) (lf 35737416622125) (lf 131955422724240) (lf 133605831098546)) (node (node (lf 86321931657363) (lf 136355548954736) (lf 86321931657363) (lf 86321931657363)) (lf 1098979476296319124) (lf 5973401673) (lf 8657969217)) (node (lf 981886983818403978) (lf 12550815898) (lf 5973352481) (lf 3195205)) (node (lf 7046766631) (lf 14564270279) (lf 130307900137643) (lf 3539313))) (node (node (node (lf 13624500363) (lf 102266795671606) (lf 13624500363) (lf 13624500363)) (lf 132504104607919) (lf 118211795902611) (lf 139104933028053)) (node (lf 118207768879239) (lf 101167352037526) (lf 136903762026649) (lf 3490065)) (node (lf 8117288054694580748428) (lf 68723839311917) (lf 1892455) (lf 3342675)) (node (lf 32438747504683) (lf 12175328519691929477130) (lf 139104396091627) (lf 3473789))) (node (node (node (lf 96216999387275) (lf 138550948364346) (lf 96216999387275) (lf 96216999387275)) (lf 32439284424723) (lf 6241853525) (lf 136905641238713)) (node (lf 119307817394327) (lf 66524279021593) (lf 120960977617098) (lf 3162411)) (node (lf 106113677861009) (lf 12953518240) (lf 1908841) (lf 3408225)) (node (lf 1053944579064430763) (lf 14832738507) (lf 1925295) (lf 119856431841296))))) (node (node (node (node (node (lf 1204363) (lf 136349106503696) (lf 1204363) (lf 1204363)) (lf 4094009387) (lf 14027432077) (lf 62129722695729)) (node (node (lf 114910844559497) (lf 131954281152576) (lf 114910844559497) (lf 114910844559497)) (lf 11289920813158069854226) (lf 16443416787) (lf 136905573990584)) (node (lf 119309428007061) (lf 136901614297269) (lf 6241869909) (lf 3440943)) (node (lf 1482921) (lf 178126521466952) (lf 66527500754985) (lf 3539297))) (node (node (node (lf 13355901063) (lf 105563585773596) (lf 13355901063) (lf 13355901063)) (lf 1360113478899417126) (lf 7583965257) (lf 1666395641519816754)) (node (node (lf 14161191059) (lf 138553095848026) (lf 14161191059) (lf 14161191059)) (lf 3825639475) (lf 119311441748167) (lf 139104597410012)) (node (lf 10404368996933625331722) (lf 9150449853405299277976) (lf 139103053766813) (lf 3522875)) (node (lf 127005875314855) (lf 127008023044231) (lf 1925227) (lf 3539307))) (node (node (node (lf 2885902347) (lf 1917034) (lf 2885902347) (lf 2885902347)) (lf 62126769446959) (lf 63228026200147) (lf 68727329415221)) (node (lf 954862087250813074) (lf 1396146674501828630) (lf 8120901717) (lf 3227907)) (node (lf 51131384569883) (lf 35738222026797) (lf 1585337443484827680) (lf 3162439)) (node (lf 11879653543) (lf 15638143177) (lf 1941613) (lf 3342709))) (node (node (node (lf 112710479093899) (lf 131953610063926) (lf 112710479093899) (lf 112710479093899)) (lf 106114751733905) (lf 133605092909203) (lf 1135043461982617780)) (node (lf 963853893275631750) (lf 35737953558569) (lf 1794139) (lf 3244315)) (node (lf 1318945) (lf 35738222010417) (lf 1612345848116068390) (lf 3490135)) (node (lf 58827026554891) (lf 128656552321162) (lf 139104396091597) (lf 3473791)))) (node (node (node (node (lf 2617368583) (lf 100065759117336) (lf 2617368583) (lf 2617368583)) (lf 7315365933) (lf 8707854109071898132620) (lf 13577380161132188991536)) (node (node (lf 7674638256168252850316) (lf 119861129461846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133602945179827) (lf 14564368533) (lf 68727329366109)) (node (lf 7969822190145161576596) (lf 101717107875993) (lf 68725718605909) (lf 3162419)) (node (lf 30239724216359) (lf 14228750536) (lf 13282196222757367775272) (lf 3359079))) (node (node (node (lf 84122371432583) (lf 128653330300956) (lf 84122371432583) (lf 84122371432583)) (lf 97318524510375) (lf 7583965261) (lf 134706483716275)) (node (node (lf 12013756563) (lf 136354877866086) (lf 12013756563) (lf 12013756563)) (lf 7852204085) (lf 972895731106496662) (lf 8658067569)) (node (lf 120407060603019) (lf 1414163272303001642) (lf 995415378645057692) (lf 3408193)) (node (lf 819750800968704134) (lf 5436416071) (lf 1630362445917470762) (lf 3285391))) (node (node (node (lf 11476770955) (lf 2064508) (lf 11476770955) (lf 11476770955)) (lf 62126769446953) (lf 63227757748243) (lf 13724936101522781667380)) (node (lf 47832447000599) (lf 101717107957911) (lf 8120901657) (lf 3326211)) (node (lf 88521223397517) (lf 68723570860085) (lf 194620672491619) (lf 3342667)) (node (lf 12416589993) (lf 1663051) (lf 68726792478797) (lf 3449251))) (node (node (node (lf 918828891648401546) (lf 117660227125306) (lf 918828891648401546) (lf 918828891648401546)) (lf 8855301943827497320616) (lf 1089988771796639890) (lf 66528305946681)) (node (lf 48932092846089) (lf 66524279136281) (lf 1558296054712647754) (lf 3195173)) (node (lf 4362346525) (lf 11806492703664571351088) (lf 15638257863) (lf 3391835)) (node (lf 10994736881380184383498) (lf 6241755211) (lf 1135039063399415980) (lf 85771570872336)))) (node (node (node (node (lf 9597689991) (lf 126454038577176) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 5033746447) (lf 132507057856689)) (node (node (lf 1812127763) (lf 133055269191766) (lf 1812127763) (lf 1812127763)) (lf 102816619585683) (lf 1761367) (lf 14020102025498824900668)) (node (lf 1269787) (lf 136902151184565) (lf 8389369933) (lf 3359031)) (node (lf 56628540203047) (lf 56630687899719) (lf 136904835915945) (lf 3539303))) (node (node (node (lf 92919001391241) (lf 138548935098396) (lf 92919001391241) (lf 92919001391241)) (lf 11745452175) (lf 132505178546321) (lf 134156727894194)) (node (node (lf 15944596496403) (lf 136355146301546) (lf 15944596496403) (lf 15944596496403)) (lf 16443154611) (lf 118211594469526) (lf 1056889)) (node (lf 837755303000948874) (lf 102816351084699) (lf 6241853521) (lf 3522881)) (node (lf 1384489) (lf 7047094345) (lf 15906726091) (lf 3457393))) (node (node (node (lf 13624270987) (lf 126455514972206) (lf 13624270987) (lf 13624270987)) (lf 106114751783081) (lf 12470512453668838203410) (lf 136905641320629)) (node (lf 100615582834835) (lf 101167352135846) (lf 136903762043081) (lf 3514795)) (node (lf 121506840682645) (lf 35738221977629) (lf 15705358563) (lf 3490127)) (node (lf 15637749897) (lf 6107521035) (lf 68726792233005) (lf 3375485))) (node (node (node (lf 3154255887) (lf 131953878499386) (lf 3154255887) (lf 3154255887)) (lf 63225610018867) (lf 5973385299) (lf 13872528070710125068344)) (node (lf 101715094462613) (lf 35737953443865) (lf 121510733439131) (lf 3326245)) (node (lf 88521223381137) (lf 106115288670369) (lf 15504007335) (lf 3244381)) (node (lf 102816082649227) (lf 5436448781) (lf 1974503) (lf 102264245534736)))) (node (node (node (node (lf 10134610055) (lf 136349643374616) (lf 10134610055) (lf 10134610055)) (lf 26941189349415) (lf 183623408467982) (lf 64329148555315)) (node (node (lf 5570256915) (lf 128657491050586) (lf 5570256915) (lf 5570256915)) (lf 837769598330101906) (lf 1540279456911474758) (lf 139104597410012)) (node (lf 50031738724379) (lf 136902151184537) (lf 139103053766869) (lf 3211577)) (node (lf 10847144912192706764806) (lf 56630687883271) (lf 1117024664621465800) (lf 3359083))) (node (node (node (lf 1138699) (lf 1572928) (lf 1138699) (lf 1138699)) (lf 62125695688749) (lf 1728595) (lf 2007157)) (node (node (lf 117108257235091) (lf 138554572243056) (lf 117108257235091) (lf 117108257235091)) (lf 1499191) (lf 8120901719) (lf 1056833)) (node (lf 981886983751221386) (lf 12550750362) (lf 1585337443753328720) (lf 3227973)) (node (lf 3825606697) (lf 15638012103) (lf 15772442827) (lf 3391859))) (node (node (node (lf 7453250302387237781643) (lf 105565330604086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030849681) (lf 133605361361107) (lf 139104933028021)) (node (lf 118209782161559) (lf 100617260679318) (lf 136903761928345) (lf 3522833)) (node (lf 990879889489084564) (lf 68723839311901) (lf 57731273482311) (lf 3359063)) (node (lf 58827026571307) (lf 129207314784459) (lf 132507057873101) (lf 3359103))) (node (node (node (lf 96216999387271) (lf 117660629778496) (lf 96216999387271) (lf 96216999387271)) (lf 63225878470707) (lf 7852466261) (lf 136905641107641)) (node (lf 101715094462601) (lf 94298575369917379513745432) (lf 120960977617050) (lf 3244331)) (node (lf 88521156264080) (lf 12953452704) (lf 66528037642343) (lf 3440993)) (node (lf 1053937981860438154) (lf 15906480331) (lf 1892527) (lf 126453501706256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x214a463c4630959 0x1fe2429c24904a2 0x1fce42987f3048e 0xe3a429c4290831) (w 0x1f843c748c98786 0x1c1a465c72d0f1f 0x133c40b47078f9e 0x1cb2467c57f119b)) (q (w 0x133c40d48d18fc2 0x1b6439b48d3917a 0x233646688ae8e6f 0x1f3246ac1170679) (w 0x13641c748d78f9e 0x1c0e3f0870291b3 0x1f363e687cf0efd 0x237633b88db8a8e))) (q (q (w 0x1aaa46fc57f0ce5 0x1f2a470c6db0fbe 0x1f843ef48e38fc2 0x239e355877b11cb) (w 0x1f8439148e98a8e 0x22ac21987fe8e47 0x212421987f091d7 0x1e4e36a879291db)) (q (w 0x23943e548ef8ad2 0x1c5a478c6ab11cb 0xb8416c48e391c6 0x23d61fd88c891e7) (w 0x184c3ef87e10f61 0x1f3433b48f78d56 0x23ee3bd854691f3 0x1bc447ec7c90f55)))) (q (q (q (w 0x23f439f48ff8bb2 0x1b722ecc3870bb2 0x65c11346dd8f0a 0x24060ed833e91fb) (w 0x1ec2481c229022e 0xa6419d49058e06 0x24261238374920f 0x242e450850d1061)) (q (w 0x1faa486c7e90d55 0x12d2487c6ab0db2 0x794114491181ba 0x245641c883d1227) (w 0xdd42a386710c25 0x245e396877b0f62 0x1c3a48cc29d0011 0xa1c376870f8fa6))) (q (q (w 0xbac162491b8306 0x247e1a5836e923b 0x1a5a490c2bb0ccd 0x248e356864b069e) (w 0x2496121858b0c1d 0x249e1dd83c30969 0x1a82494c2b3053d 0x136c345492b8426)) (q (w 0x24be3298638925b 0x1df2498c3150315 0x1e0a499c7d90fb6 0x24de39a89358f0a) (w 0xe0249cc7b90ea9 0x1afc41f493b84d2 0x1d5e3c28756927b 0x1b4c38c493f8e16))))) (q (q (q (q (w 0x250609780088da7 0x4b400449438256 0x1db24a3c129128b 0x252e3bd89498fc2) (w 0x21c24a6c7db0e49 0x1d124a7c9471286 0x254637b83870da2 0x1c723f2c7e50d55)) (q (w 0x85c1bf490f921e 0xc6c49849538d4a 0x236626a88d892ab 0x4ea4abc6d50e11) (w 0x1c5a09dc13d000e 0x1c5e396813d8fc2 0x1d8a36bc6d70e35 0x1f843af47638f9e))) (q (q (w 0x1c243dc87e68ebf 0x256611587098d56 0xdfa386c6d90e19 0x148c1c7495b84a6) (w 0x257e3af877a92bb 0x1a1a4b0c7db0fb1 0x74c342496389b6 0x1c7c3ea86ee92cb)) (q (w 0x94c0c5471f8306 0xa24365871092cf 0x1cec1c346cb8de6 0x60c36886f68e23) (w 0x1bde32986868da3 0xcea4b3c25712cd 0x224b4c33d00b2 0x1194258496b83ee)))) (q (q (q (w 0x25be12e837a92db 0x18da47fc8ff0305 0x1f843a849718ca6 0x10744b9c77b0ea3) (w 0x1dbe3ed876e92eb 0x1ab444547618ec2 0x1ae442649778d66 0x194c3414979907e)) (q (w 0x1ad435e888a92f7 0x25fe35b884c92fb 0x21a24c0c44b1085 0x1c1c38c49838d6e) (w 0x1c66131837e8e0f 0x22724c2c4a31081 0x20da4c3c8ad0896 0x1f7a4c4c34b0692))) (q (q (w 0x1f7e355837311a2 0x15fc2b348d186be 0x26362a688469317 0xad4064498f9096) (w 0x135422e84b08193 0x1fa63c287e89323 0x264e35d86b71179 0xb624cac28b0675)) (q (w 0x1eda4cbc0d7052e 0x1f843cf49998daa 0x6140c483248f3f 0x266e12283748fc3) (w 0x1f024cec9050c1d 0x15404447c18f9e 0x7541e6499f809e 0x268e159833c9343)))))) (q (q (q (q (q (w 0x8b24d2c2110315 0x1f4c36049a78e0e 0x60c00086ed1353 0x26b60ef81e71357) (w 0x19da4d7c6430ced 0x190442649b1899e 0x1efe3ed87be9367 0x22124dac1e50459)) (q (w 0x213a4dbc8b705d6 0x1b0400049b39366 0x25843d946c18d86 0x1ece32086288d87) (w 0x238e16488e30cf1 0x26e617482eb103d 0x216a4ddc26906f5 0x20324dec87b03ca))) (q (q (w 0x1b6439349bf85de 0x1c9e17789b08db3 0x1a524d8c1970ad1 0xbac1ba49c18a36) (w 0x1b5636a87329387 0x1eda399c63f0d3d 0x18fc35146d58daa 0x271e2198612938b)) (q (w 0x25724e4c2eb107d 0x272e27e895d8a3e 0x140a4cec99d0451 0x198a4e6c13308ca) (w 0x1c5c16349cf891a 0x236406c84ae8e2f 0x274615b86a2895f 0x1cce31285c70e65)))) (q (q (q (w 0x27124e9c4f7067d 0x1ee43d149d58a0a 0x275e13f83308f47 0x1e824ecc1e50b61) (w 0x121c23747a18fb6 0x2776184837a93b7 0x1a924efc54d0b65 0x1b6419749e18b8e)) (q (w 0x2416482822893c7 0x1a924f2c1970589 0x1f4c3ac49e78922 0x158a4f4c73b0eb3) (w 0x1f4c3a549eb8afa 0x27b611d86108e97 0x216642c82451005 0x21624f7c21d048e))) (q (q (w 0x172434d48598fe6 0x27ce3af87b093e3 0x140a4fac2ef1115 0x172430849f788c6) (w 0x1e463e7879093f3 0x1f3e0128029096d 0x12c24fdc48b071d 0xf241c749fd877a)) (q (w 0x9cc16f49ff891a 0xc9e0c283269403 0x1a0c34582bb0cc9 0x1cce39985ac9407) (w 0xb84502c57d0d15 0x28261598322940f 0x1a0c34381d50b41 0x28360e9868a9417))))) (q (q (q (q (w 0x8a2507c7a30b61 0x7240d84a1192ae 0xb7c50ac2d91427 0x286611d8380942f) (w 0x1b6e36d87d70d35 0xe1c00089a90e75 0x17fc2fe85569353 0x9d413e89aa9437)) (q (w 0x287e032815a943b 0xc92510ca1b0c6d 0x288e1bf837d039e 0x18da512c3c5071d) (w 0xa6416f4a278a96 0xd0e14c83429453 0x22324a8c9510305 0xea2515c6b10d7e))) (q (q (w 0xe342994a2d877a 0x10cc2a345318a62 0x1eee3c287ba8a67 0x2442517c4630961) (w 0x124431a4a3191b2 0x167426b86829467 0x1a0c0ea8686946b 0x27f64fe84b6946f)) (q (w 0x232365c6cb0305 0x2251cc4030816 0x13fa51dc0e101c6 0x18f251ec50307fa) (w 0xa3416c4a3f8532 0x1aac47286769483 0x150a521c64111cb 0x1dbc3f14a4591ce)))) (q (q (q (w 0x292635584ef148f 0x26a2525c6b10a16 0xf9a1e8c3d107ae 0xf5e27f84fd00b6) (w 0x2936359835f06e1 0x293e15b86310cc5 0x1b6e27786db0ed9 0x151a3b6c5c90b59)) (q (w 0xdf2528c4a312be 0x11044d44a5382f2 0x1f9c3554a55889a 0xcea3dcc7b90fcf) (w 0x236c33c4a57856e 0xf246dc57f099e 0x5e049808f002e 0x183a3c1c7bb0f05))) (q (q (w 0xa6431b47bb849e 0x1604218860c94b3 0x2976214861094b7 0x15123ddc58b0f75) (w 0x243c1634a5f8852 0xb1c36b8766921f 0x1d563dc87548daf 0x1832530c31d0315)) (q (w 0x18402f4a638852 0xd0e0fd834294cb 0x150a533c4250a8d 0x99c1c04a69899e) (w 0x29b62828a4494d7 0x1aaa537c1c70361 0x29ce3ed8a718fc6 0x1fa43b34a758fb2))))))) (q (q (q (q (q (q (w 0x146c52247e98d56 0x29e61d584b294ef 0xb7253dc0a9142d 0x291253ec1a5061e) (w 0x1f6c3f14a7f8a16 0x29d434a47e38fb2 0x1d163a283869503 0x1d9a541c7d70d2d)) (q (w 0x1f8c34d47678f0a 0x7ec48c47e38d56 0xcd436c87ea950b 0xeac2564a878d56) (w 0x1c7639c871c9513 0x2a2e25680270961 0x14fa546c1731489 0xe02547c60d0f06))) (q (q (w 0x2a2c5444a9183aa 0x2a4e188868a9513 0x18343dbc7b90f6d 0x2a5647888de8f73) (w 0xb6454bc0250361 0x61c54b4a9985ae 0x282a54bc2d705b2 0x27cc24f4a9b890e)) (q (w 0x1aec21483990c1a 0x2a761cc849e93e7 0x1cea478c8f10cf1 0x1cee1c387890fa6) (w 0x128254fc57f0ac5 0xb5a550c77f0ec6 0x1fa424f4aa38612 0x2a9e214853e954b)))) (q (q (q (w 0x2a9a39fc73f070d 0x1f663ec87db0efa 0xccc392ca730e49 0x2a9e2c9868294e7) (w 0x1a7a554c8e70a7d 0xe442594aab8ca6 0x2abe017808a955b 0x1a2c558c1cd0b41)) (q (w 0x128c4af853e9567 0x1d0e3a18386956b 0x18d255bc3df09f9 0xadc3334ab98a96) (w 0x176255dc6350c7a 0x239c2a245d9841a 0x113422083d0957b 0x27a64f48386957f))) (q (q (w 0x1a1a560c4d31511 0x1e143b94ac389ba 0x1e1609a85028ee7 0x2af2392c7250661) (w 0x291c2784ac58a0a 0x7541bd4a478d56 0x2b261cc8418958f 0x22565c39910a5)) (q (w 0xe645524acd8156 0x2b3e50982de954b 0xb5a568c2e906e9 0x1a1a569c2d9004a) (w 0x2940644ad5861a 0x21661b288588193 0x264246fc6b511bd 0x1adc393499181b2))))) (q (q (q (q (w 0x29f606d8a7c8e4f 0x14ca492c6b51249 0x1aec54745338d76 0x234635988d0951f) (w 0x245a46dc6b711b5 0x1b3400049178d72 0x1b3e36780008d9b 0x2362c6c50001)) (q (w 0x1b2400046c78d8e 0x1b2637681828003 0x60a376c6ef0305 0x1bcc0c146ef8de2) (w 0x60e37a81828de3 0xe1a379c73d070d 0x1fac35543878e82 0x1bae3ed86ea8d57))) (q (q (w 0x1b9236fc7390dbd 0x1f4c3c446e58e72 0x1ce63e987468deb 0x1bf237cc7d30df1) (w 0x1f543a646fd8fa6 0x1b163ea86c48e7b 0x1bca376c7d50dd9 0x1f2436346f38faa)) (q (w 0x1bbe3e486ee8d8f 0x239fc7c90e7d 0x1ebc37840018f5e 0xe1e3d783868de3) (w 0x1b323a0c7790eb5 0x1de43a146cd8ef2 0x1bee39586fa8e87 0x1b3a38ac72b0e29)))) (q (q (q (w 0x121c52746cf8e56 0x1d1e359891e8e57 0x2b223a6c6b114fd 0xb3c494475b87aa) (w 0x1a5c1b386748ef3 0x26644b087cb0c1e 0x1e263f38a7111c2 0x13d23d7c01b0361)) (q (w 0xd241b847c987aa 0x1f561ea8a488fa7 0x1f6e23680b30c6d 0x25423f5c3b512a1) (w 0x7fa48fc5850b0e 0x2b450b4a4980b2 0x2c419e4a4f800a 0x2b26470872c94ff))) (q (q (w 0x29c43b788d509e1 0x2b5e3db861091ab 0x62a56cc6d50c21 0x1b343894adb84d2) (w 0x2b761318ada8e27 0x18f2519c4851465 0x12b256fc637090e 0xd743684ae18aea)) (q (w 0x2ae621f8ab895c7 0xb72572c0ad08d9 0x1b3c3c64ae7835a 0x2b6656c837295d3) (w 0x62a575cac906e9 0xc6c18a8aed84c6 0x2bc621f863895df 0x2542579c42d0c21)))))) (q (q (q (q (q (w 0x9cc5134af583c2 0x2bde2e487e2944f 0x1a9256bc5c915ad 0x10fc27f4af987fe) (w 0xa6419e4afb822e 0x2bfe23384b695fb 0x1a62580c45f07ad 0xb841be4b0394ea)) (q (w 0x17241ea86da960b 0x2c1e18b8a608db7 0x1a52564cac906e1 0x258427786250b52) (w 0x2c2e2258a469613 0x1282586c5c713d9 0x18fc3124b0f819e 0x1e6e3a1879a9623))) (q (q (w 0x2c4e37687990b19 0x127c2d687a30ec9 0x112c1ea83990a9a 0x2c5e0548008962b) (w 0x254258cc4b11516 0x183258dc5d50ba6 0x19743514b1d8b92 0xdd436a8612963f)) (q (w 0x293e0598a4e8dab 0x2c8608b82730679 0x12da591c30b14a5 0x27a422a4b258046) (w 0x2c9e00883a088ab 0x1632594c4291551 0x14ac1c74b2b8386 0x1b443d64b2d8a52)))) (q (q (q (w 0x9ac132818a965f 0x2cce0b983709663 0x162c30981bf0ce9 0x2cde2e48694966b) (w 0xe4459cc43f0959 0x11c259dc85309de 0x2cf625a84ad015a 0x1d0a59fc43f09e1)) (q (w 0x9b41bf4b4187d6 0x106c59384189687 0x2d162088562964f 0x107a488c3a71221) (w 0x2d1e1cd84a3001a 0x2d2633c82af0c9d 0x2d2e32c845b0c69 0x12d25a4cb490ce5))) (q (q (w 0x196c31b4b4d81be 0xfcc1f78418969f 0x11400686ce96a3 0x115a5a9c41d0832) (w 0x2d5624f84a30136 0x26c22b8b530eb9 0xf9a22bc49f0946 0x2cac33b475d87fe)) (q (w 0x5ec1bf4b2b8ce6 0x2d66133818a96af 0x147639f87770a39 0x189c31280a108a5) (w 0x1404232894088a7 0x37425b477789fa 0x2d6e13683809283 0x107420c804507b9))))) (q (q (q (q (w 0x2d7e200808a96bb 0x17625b0c4650011 0x15fc306861307f2 0x2d961c884b496c7) (w 0x2d9e1fc83ef0b59 0x12b25b4c6d10f39 0x28cc55d4b6b8746 0x2dbe3208b3696db)) (q (w 0x150a5b8c0c90221 0x248454b4aa19542 0x4c419e4a978cce 0x2dd631786a096e7) (w 0xb1a5bbc3a70969 0x4b419f4b7984e6 0x225bec1fb16f7 0x2d25bfc0dd01b2))) (q (q (w 0x2c42374b81817a 0xbe43a34b838a02 0xd2c3ef4b85849e 0x2e262ab8aba970f) (w 0x127a5c5c43f1575 0x2cc53f4b8d887e 0xcf41088a4894ff 0xbe4127836e971f)) (q (w 0x1a6432586491636 0x7d419f4b918d36 0x2e562e9860c9727 0x2e5e1c583a31679) (w 0x9cc5ccc43f0c51 0x2e762f386a49737 0x2c45cfc3e70a01 0x2e861eb846f000e)))) (q (q (q (w 0x23925d1c29905ad 0x146c2a24ba5938a 0x1494290838e974f 0x1bbc37f81ec9753) (w 0x2eae2148abc83db 0x2eb65ae874b0e21 0x163a5d7c31f06f9 0xc341bd4bb18f36)) (q (w 0x1514499869a9767 0x1cca499c51b06aa 0x13fc280843f079e 0xb7415982a28e67) (w 0x12e43434bb585be 0xb841ba4bb785c2 0x135c269838e9773 0x144c25d853e89a7))) (q (q (w 0x137c26e838e9777 0x2efe18f8380977b 0x280a5e0c4b91489 0x100c4644bc38922) (w 0x166450148c98916 0x19943434bc58716 0x2e0e5c184fc978f 0x62a5e4c5e30d49)) (q (w 0xc7c3454bcb8642 0x2f3e1a58370979b 0x15ce25a857305b9 0xdca5e8c12b09fd) (w 0xb440d74bd38696 0x12d42bd80250392 0x197c1838684835f 0xe8c0d7868a85a3)))))))) (q (q (q (q (q (q (q (w 0x2f5632f86a2835f 0xa825ebc5e10d49 0x2f6619d833f015e 0x1d3a5edc5fb0ab1) (w 0x1f043124bdd8d9e 0x2f862a68bdf8fca 0xcf25f1c29705bd 0xc440c54be58516)) (q (w 0x2a4e2cb8a9297cf 0x62a5f4c0370225 0x61c3324beb8cbe 0xf3c2e24bed8b42) (w 0x2fc62258a9c97df 0x1f043f24bf38fd2 0xa640fa833a97eb 0x2fe6234863c97ef))) (q (q (w 0x18625fdc95d1555 0x252459d4bfd84ca 0xffc27e4b3b8ea2 0x148c5554bff8812) (w 0x1cee39d85509803 0x134a573c0db15cd 0xe3a601c46317fe 0x10a458e4c058806)) (q (w 0x2e365c68634963b 0x301e32b82930c71 0x30062698c031801 0xf72601c2730589) (w 0x341c2844517ba 0x107422b849f008a 0x1dec3a8875f10a6 0xe16214853f156a)))) (q (q (q (w 0x1a82222c0690111 0x17a43504ab58ca6 0xe3c2f38aaa97bb 0x1f6e3ed86349813) (w 0x392605c2991531 0x74c2d04c0d8006 0x30460dc8950981f 0x56a609c5e30d41)) (q (w 0x2c3a60ac17700d2 0x2c7c1c74b0f8982 0x305e3c18610963f 0x189a60ccba90a01) (w 0x1a9a60dc64704ee 0x2fc05a46a78e56 0x307e3208698983b 0x14ba3e6c7cd0a85))) (q (q (w 0x93c3684c218716 0x64c2b24c238496 0x188416341938b0e 0x3096153891a8b0f) (w 0x183a613c3910ac5 0x1a141bd857d0476 0x30ae0bd837c9853 0x1932616c30d06f9)) (q (w 0x2552617c7430f8a 0x30c61be837f04c2 0x30ce158847f185d 0x12c261ac1350685) (w 0x18d261bc46701c2 0x30cc34a4c398caa 0x4cc2814c338d36 0xe342704c3b88d2))))) (q (q (q (q (w 0x196435144e18712 0x30fe3a187c4987b 0x310630687830a8d 0x158a621c4bf0a8d) (w 0x11a45e84c45876e 0x311e241847097a3 0x1a2a624c5e90315 0x17c2625c5970642)) (q (w 0x182c1ba4c4d871a 0x235c39685470cf2 0x24343f288e1126a 0x31463c18612989f) (w 0x1282629c4330a66 0x112c24f4c558896 0x316648c833c98af 0xb5a62dc0cf0591))) (q (q (w 0x1c543a24c5d84e6 0x31861558c5f850a 0x1a8a631c65f0d0d 0x196c3504c658cb6) (w 0x31a638e82c898cf 0x1a82635c17f06fd 0x8ec1bd4c6d842e 0x31c6246866498df)) (q (w 0x305c2994c738d0a 0x152c2b24c178866 0x10a43094c75831a 0x1a6a63cc99918ef) (w 0x16923ecc5c90fb2 0x2c6a2d2c3c703a6 0x184a63dc64b0c92 0x47c2784a05940a)))) (q (q (q (w 0x1b2437e81ee98fb 0x32060fb833e98ff 0x22641c2fb10d1 0x133c3a64c8580b2) (w 0x32261aa869a990f 0x21a2645c3d509e5 0x10ac2a24c8d899e 0x16242c58b1a991f)) (q (w 0x324e04e891a9923 0x3256179835906e1 0x325e11e82410d91 0x32661a282f106e1) (w 0x326e11e82410305 0x18d264ec131067d 0x155464fc48d0906 0x328e241846c9943))) (q (q (w 0x2b92652c16706fd 0xf542d94ae58906 0x32a6149833a994f 0x2d224b9c9730835) (w 0xc6c1c04b49987e 0xc541be4c3f84ce 0x32b6130837e9957 0x57a657c29d0679)) (q (w 0x28c0b24cb18252 0xf2c00b4cb382c2 0x18da65ac09303ae 0x1a5265bc2930cae) (w 0x2ae43b64cb98cd6 0xcfc057833a9573 0x32f60b688229977 0x282a5e1cbc30d05)))))) (q (q (q (q (q (w 0xa82501ca0317da 0x171c3084bed856e 0x33063868228997f 0x24164fc81e51209) (w 0x3012661cc470969 0x30162818501090a 0x18f431a82b7053d 0x331e2e88696998b)) (q (w 0x12c4664c3bd0755 0x33362328ccb896e 0x18f2667c4630c79 0x33462318635056e) (w 0x18f2669c2071355 0x33562318cd1053e 0xb6266bc5a10d09 0x6c40c381c90546))) (q (q (w 0x6444d54cd9976a 0x1e0c2a44cdb8332 0x1024297454993f2 0x337e35186a119bb) (w 0x1fda670c54d0c49 0x9fc3144ce38492 0x339e37e86c899cb 0xb12674c70d044d)) (q (w 0x91c5684ceb84fe 0x33b6131837a95a3 0x33be1e383bf0969 0x12dc25880231991) (w 0x33640108bb49993 0x2d9625c8b6499e3 0xcf42dc872b0d41 0x190433a4cf3867e)))) (q (q (q (w 0x33de13987b299eb 0x140267cc4e50961 0x33ee3c2846f090a 0x89c197818d18b9) (w 0x11ba62ec70d0db2 0xd3c1974cfd890a 0x6345004cff84ea 0x34062a6889e9403)) (q (w 0x52a681c54d1145 0x189a05bc11b016e 0x194c52c411b8a9a 0x341e2f086a09a0b) (w 0x1a842dc89d30d45 0xf1c3ed86851252 0x2cc683838f09a6 0x327c32986370c6a))) (q (q (w 0x341e609818a93a7 0x274c3438a370566 0x26724e9c6530c6e 0x220a4cec6bd048e) (w 0x26764ce887f13e6 0x602684c0770fe1 0x140403587db09b6 0x327c51c808d0122)) (q (w 0x23a2685c0731a12 0x209c515842902d6 0x1ec463b4d0d9026 0x1afc12382290e06) (w 0x20fa687c4b91a1a 0x1c341148d11848e 0x141451585430f0e 0x1ac0ad840f02ce))))) (q (q (q (q (w 0x12e426d80c71a1e 0x34561cc841c9a27 0x91c304887f1106 0x1dec38687510452) (w 0x59c51585430f0e 0x1414205899d0126 0x10fc68987db0a02 0x15f425c86370166)) (q (w 0x75c0e98d0b030e 0x327c1e3838f0b42 0x28ac63b499d8c6a 0x8a438187b118ef) (w 0x342c2be899d0fe6 0x16840eb81d31072 0x267664f83c7071e 0x1acc384c7090459))) (q (q (w 0x221c45588bf032e 0x20e4685899d10ce 0x74c0eb8c9f071e 0x170c2dc83c70b42) (w 0x76c0fc833706f6 0xa7c0e9868113a6 0x2cc1e385a1030e 0x31024cec6370c6a)) (q (w 0x2282620c6bb0852 0x3104685c8bf0e9a 0x25660cb89589a27 0x1aec21489730a8d) (w 0x61c19f829e92e7 0xf1c31b80b30b42 0xf3c4b94d178c6a 0x342c68985c70b8a)))) (q (q (q (w 0x6024b9c4b900e6 0x25cc015800916fa 0x1f6c26d84a9094e 0x61c14f8c9f13a6) (w 0x25ce31b86350166 0x310445f8a771061 0x1af45684d0b9456 0x17142e38d0a9a33)) (q (w 0x274c4b983df0262 0x2cc0c3829f0972 0x21224b9c6370c6a 0x17142e38c419882) (w 0x267425c87db07be 0x15f41e38c9f071e 0xf8c0b281389a17 0x171c2e283fd0802))) (q (q (w 0x136c23180c71a26 0x12e44e989731a16 0xdec0eb8ab10afa 0x18dc05981871a2e) (w 0x267434085a103a6 0x18d464f83c7071e 0x25ce68688868803 0x2274458850b09e1)) (q (w 0x1c344a4822b032e 0x24a685c7bd0f62 0x14c040813900d6 0x342c63b408182ce) (w 0x342442c88491076 0xac0048b7d12e6 0x12a425380810122 0x10fc4e987db09b6))))))) (q (q (q (q (q (q (w 0xa7c08b8c9f0972 0x18dc31a80b3030e 0x2112040c1671072 0x171c424884113e6) (w 0x2041ef84630b8a 0x15f425c843f0802 0x345c1bd81d71562 0x17f434085a103a6)) (q (w 0x327c1e3838f133a 0x7d42e240818c6a 0x138c190818b0bca 0xe3c159838907be) (w 0x2c3a200c0b31252 0x218c40b80cf0dae 0x279441c45e59122 0x2eec28b8bac8d03))) (q (q (w 0x21ac35d8429070a 0x24e43bd868110ce 0x1da43b2875f0e3a 0x210425c8399093e) (w 0xeb426f85fd0bca 0x169c27384630802 0x10fc13989d30c36 0x20434282e1193e)) (q (w 0x213a1c2c6370c6a 0x1d9642186d78a16 0x216635d84290a7e 0x216445f86b10fc9) (w 0x1a0438d86d3126a 0x2e4c53049738972 0x5cc1ba499d8566 0x45c4ce885f048e)))) (q (q (q (w 0x1dec39b894909e2 0x142c35d88590f0e 0x219c428880f10d6 0x214649482e110c2) (w 0x2674441817315a1 0x1cdc4a484f1022e 0x1aec42c87870ef6 0x22ac45888170a16)) (q (w 0x21444b9889d10ae 0xe143ed84db0bfa 0x20434282e11252 0x2cc21f827313a6) (w 0x327c25c86370c6a 0xe1628d85428103 0x17140c38337053d 0xf7c20285a1180a))) (q (q (w 0x2cc20084390d0a 0x18dc31a84630786 0x10062fd8081193e 0xb8442889731089) (w 0x214626d84b904e6 0x206c44382e912e5 0x1cc68788671156 0x2ac40e9802b06f6)) (q (w 0xc442886850afa 0x7d40c580c702c6 0x274c65b8a85066e 0x18dc059843f04e6) (w 0x129c25484db0bfa 0x101c201843d0c6a 0x10141fd85c503b6 0x327c20087db0872))))) (q (q (q (q (w 0xae2fd80810786 0xa7c494818719ad 0xc401588388063 0x17ec04083c30bfa) (w 0x17d431b86350166 0xc635e88be8057 0x243a040c6af0c19 0x212441d884f0d5e)) (q (w 0x274c13980cb05c2 0x17d42fd8a0b19de 0xac34186370d0e 0x129e27d833e8803) (w 0x21460fa82190b8a 0x129a42bc4290835 0x24a4159818b03ea 0x293441144a78166))) (q (q (w 0x1ef439b884f107e 0x2166515884914c6 0x25ce41f816f1045 0x1aec531485990b2) (w 0x10741cc8840933b 0x10a44ce87b10ea2 0x216418f85e51092 0x23468445e585c2)) (q (w 0x4c441c85e500e6 0x17142e38217067e 0x10043ed8851094e 0x282c1c583cb078a) (w 0x7d42fa85fd0bf6 0x24a4159857d0316 0xac3438a370d06 0x2cc21f827313a6)))) (q (q (q (w 0x1aaa015c6370c6a 0x10061a583cb93c6 0x7ac253c6cd0e01 0x1c0628286a48bcb) (w 0xe6442248518b8e 0x13dc242847090b3 0x1a84248866293c7 0xb7a530c6a513e7)) (q (w 0x2482531c1a901b6 0x19da568c63715be 0xe6443f47cd8f9a 0x27cc5e44b0f9106) (w 0x121423649f38bc6 0x140c51e83e6980b 0x279e4f3866287cf 0x17c201ac0350219))) (q (q (w 0x1a840ff84090bf2 0x7fa63bc92b0d46 0x1a9410985f10bf2 0x335e63b838d0922) (w 0xcea685c4bf1539 0x279c3304d0d8566 0x142c28688368cc3 0x20d4267880a93cf)) (q (w 0x344e2e286009a1f 0x154268bc7510835 0x10623c6c6d10f1a 0x119c6654d1b87aa) (w 0x347e0d482de9a3b 0xe241c6847119f1 0x20ac28d88a699f3 0x247c458482b93ce)))))) (q (q (q (q (q (w 0x22d24f3c6410c8a 0x19044024d218c82 0x17dc2ab48059012 0x101c0384d238bea) (w 0x17c2692c0890122 0x1a840fc8d278812 0xaec6868d298d46 0x2bc631f8af09a57)) (q (w 0x211a696c31d0701 0x349c3514d2f8b92 0x34ac1be4d278d42 0x34c628d88229a57) (w 0x34ce2588a8b01c9 0x34d603f807d0011 0x68c69bc07f0471 0x84c0c54d3984b2))) (q (q (w 0x100c4ae852e9a77 0x2ac269ec491165a 0x1a143438ab1878e 0x12341c58ab29a7f) (w 0x1faa559cd3f0cca 0x82c0df82ad07e6 0x183c34b86950c1a 0xe2421e47eb8d5e)) (q (w 0x1afc575443b8876 0x35062bf860e887b 0x1a926a1c0390219 0x34f43524d458bba) (w 0x112c4204d3d8d42 0x10fc55a84ad1096 0x1dbc3f384ef12fe 0xf5420d87531272)))) (q (q (q (w 0x17d441c88471a12 0xeec1e184210bf2 0x17a43528505086e 0x20fc5e68c6a8ea7) (w 0x5b455e86bf12fe 0x2af2635c7f11046 0x31ac131883f0d7e 0x210c293882302da)) (q (w 0x17a435285050ea6 0x1fc41e283c30842 0x16c09b4753886e 0x17a43a98d3c826f) (w 0x18642fb85a28ea7 0x31ae32f86a08b47 0x16b410583ed1821 0xdd41b885450aca))) (q (q (w 0x1cdc3bd87930f46 0x1aac47087e7099a 0x20340b786bf148a 0xb8418b8319107e) (w 0xa9465b8687131e 0x155c341857d108e 0x11d42458aa7108a 0x50428284e70a5e)) (q (w 0x343452489a288eb 0x208a608c5f90d0a 0x2574596884308ea 0x102432f8c110b32) (w 0x31ac2ee85c717aa 0x2a3635f8a8c88eb 0x2af258acb151085 0x186435f81730842))))) (q (q (q (q (w 0xc840e7883f101a 0x28dc345869d063a 0x316a608c5050b36 0x1e1c42081970e3a) (w 0x150c2698839108a 0x5cc2f385f90bee 0x203441d86190d7e 0xc8418881cf107e)) (q (w 0x14142cd82e1063a 0x23a262dc8c90972 0x20fc0ba842b0d7e 0x186459882690fe2) (w 0x232462d86850d3a 0x30462cd8c110972 0x2c5262dc31d06f5 0x12e42fb88451742))) (q (q (w 0x2c5642088471096 0x2c526a3cbf50c4d 0x171c2ee85e709a6 0x194c32e86a51822) (w 0x210258acc110d46 0xe441cc843f095a 0x263c0cb85690c4a 0x20e442287930f7e)) (q (w 0x17e42fb87e714e2 0x20fc41d86bf1096 0x18fc329831d0622 0x35262fa8a370d16) (w 0x2c560c5859b162a 0x166c6a4447588ea 0x352e32f86829a93 0x2ec1da84c108a9)))) (q (q (q (w 0x15142a1827f07ee 0x31f405b814d0296 0x252437589350662 0x1cb439787350e46) (w 0x208c1a4811f06e2 0x14144ae8b2d1086 0x20ec35f81730d46 0xc64183883f101a)) (q (w 0x166432f82e1062e 0x2ee2ee86a0816f 0x197c6a580b70d0d 0x11d441e8d490316) (w 0x52e33d86a2816f 0x122c1c785e70d41 0x2dc2cc867b0296 0x141425c8a8c8297))) (q (q (w 0xc644068317107e 0x62a0a6c65f0d0a 0x52c05b814d1822 0x2dc5ea8b14816f) (w 0x52e1ea8842816f 0xe3a0a6c98f1089 0x4c427f43f7886e 0x2cf400283aa88eb)) (q (w 0x17243dc46eb88e2 0x7942d747238d5e 0x1ee61f280088e5f 0x4fa58ac93f0455) (w 0x1a2c4264c1180b6 0x352e25c84bf1a93 0x353635886b71189 0x2baa6a7c30d05ad))))))))) (q (q (q (q (q (q (q (q (w 0x35460b986bf05d2 0x23be2a688ef0fcd 0x207a6a9c30d0d15 0x20526aac4bf0982) (w 0x133c4064815899e 0x18c405982a29aaf 0xe642b34d59856e 0x11c41c583aa9ab7)) (q (w 0x355440a88989abb 0x357e15b82d6902b 0x2a226b0c7b10c19 0xdea6b1c4ad077e) (w 0x2ac1514d6584a6 0x12d26b3c2dd05ae 0x10cc5d34d698756 0x5f40bc87f11046))) (q (q (w 0x37c4204ba782ce 0xcc06e81129ad7 0x12e434588149adb 0xcfc0fb8acc9adf) (w 0x1aec3aa4d71867a 0x255c02582289ae7 0x142c3a587e707ba 0x239c5dd853f0e22)) (q (w 0x1edc35d86110ba6 0x35cc20d841d0726 0x2ec2025c4290d76 0xf0401d43dd8726) (w 0x2ec60ba87f08e97 0x12e2148ad70095 0x35ce28289e10c21 0x10a44708b290f62)))) (q (q (q (w 0x35de1308b589aeb 0xc646bcc0c10229 0x12a45724d7b977a 0x278e05889e28953) (w 0x32aa572cbb1107d 0x5f461f4d7d82f2 0x36060bc8bae9aff 0x27e25e9c6b317a5)) (q (w 0x1ab460f49f98d5e 0x27c635789f0983f 0x325268fc0e31a3d 0x1aec52f4c958d5a) (w 0x27ce0c489f294bf 0x2c72599c6bf1665 0x6246954b1d8d76 0xf761cc83dc9a57))) (q (q (w 0x290a54ac6b51529 0x1aec5944a438d5a 0x2cd635a8b349653 0x152260bc6bb182d) (w 0x190c4f345498d5e 0x2e9e35d8ba693cf 0x12a3c4c6ad0f11 0x1aec52d404b8d5e)) (q (w 0x2eee3588bba94b7 0x24ca5b7c6b516dd 0x1acc5c349338d62 0x10063598400970f) (w 0x2d8a482c6af1209 0x1aec6ba4b638d6a 0x360e1a487de9aeb 0xe6421580770839))))) (q (q (q (q (w 0x361e3f0837a9b0b 0x362656f86670c6d 0x2ed2592c01f1649 0xc5c1be4d8b8352) (w 0x363e10789509b1b 0xdea6c8c54d0ac9 0x10ac4044d938606 0x365e21587ee9b2b)) (q (w 0x366618483030315 0x366e15180050361 0x27c26cec01f05b9 0x18f26cfc77d12c2) (w 0x15fc4624da18162 0x1d40424da39162 0x2da42c7402d805a 0x36962c986848b1f))) (q (q (w 0x15f42bf86851099 0x22b42bf88c09b4f 0x22a42bf88b69b53 0x36b618189669b57) (w 0x36be44b86411135 0x5fa6d8c0a901c9 0x98c5d94db382a2 0x36de054833c9b6b)) (q (w 0x26546dcca490679 0x9a44ee4dbb8312 0x36fe06f82d89b7b 0x2b426e0cd6b1019) (w 0x17a43524ad18532 0x37160bd88229b87 0x19862f4866117b9 0xb3611c82cd0675)))) (q (q (q (w 0x19926e3c28b0315 0x190445d4dc9890e 0x14444524dcb917e 0x8bc1bd4511906a) (w 0x1bc4394422f932a 0xc7412b837a8e53 0xcfc02d81389b9b 0x15fc33a4dcf9976)) (q (w 0x374e23186349ba3 0x297a6eac4631515 0x4c42804d9f9b3e 0x24401b818a9baf) (w 0x1b1437080d49bb3 0x1b861f287848d8b 0x1b0e4f886c313f1 0x371a5edcbdb0b89))) (q (q (w 0xce26edc26104ce 0x9416c43398252 0xb626eec2991746 0x9601281a51b8e) (w 0x1d126efc78313f1 0x1fc0044de19846 0x1cac4f186a29bc7 0x12dc1de89fa9bcb)) (q (w 0x241c4f94de78962 0x31343314de983ea 0xaec626cd2714c2 0x373e27c8dce9bd7) (w 0x37b632e848b0d0d 0x36720a6c14d0c4d 0xa2c3324d9d8042 0x37c4064def8532)))))) (q (q (q (q (q (w 0x313410b8a609be3 0x37d612487f09be7 0xb626fbc3cf0a05 0x29d460f4df981c2) (w 0x2bc434c4a758d5a 0x23843b987d709e2 0x15fc2b24af1921a 0x1fa462a4c1f931e)) (q (w 0x31cc6a947e99086 0x115a6fdc59b18e7 0x17ec42344578732 0x1a14638868a9bfb) (w 0x131406788e29bff 0x9fc16348e385de 0x2f9e1838be69c03 0x380e02c805d13ed))) (q (q (w 0x32ea191c3230d0d 0x7240c54e0583e2 0x1a8430b86849c0f 0xa3614682d69c13) (w 0x26ec5f58e0906f5 0x1a125f5c37b04c6 0x1e6c2c84e098ca6 0x382e2a6889c8f37)) (q (w 0x2fac18e83171891 0x38365838bea9893 0x20e2707c67d17b9 0x1d4c30c4e118bf2) (w 0x98c5f586a10cfa 0x2af233ecc491c1a 0x1adc4744c498d6e 0x23a2709c4cf1c1b)))) (q (q (q (w 0x47c4114e1582ce 0x133c35b853e9c2f 0x171c1e785b09c33 0x387668489129c37) (w 0x13fa674cce90d55 0x387e2318a3d1bce 0x38861df83c7118d 0x388e1dd83c3118d)) (q (w 0x334a712c6af0fcd 0x334e11582270086 0x24742b2863f144d 0x235c36987910cea) (w 0x389e1498b4e944f 0xb2a714c24706e5 0xc1c0724e2b84fa 0x38b600380030632))) (q (q (w 0x1f1a672c44b19c9 0xaac143864d0e2a 0xe641ea88a8850f 0x221a155c41d0836) (w 0x22a238ac9ef0fe6 0x8ac4898865032e 0x9be0e7826e8fe7 0x27be35e86b91179)) (q (w 0x2baa717c5c90e5d 0x96c1bf4e3185d6 0x38d60f989069c67 0x12c271bc2990c71) (w 0x17040ff4e398156 0x6241934e3b9436 0x1abc2168ad6864f 0x86410b808e9c7b))))) (q (q (q (q (w 0x390628281609c7f 0x1d0a721c57f1339 0xbec5994e458a26 0x2b8e1ac8ae29667) (w 0x363a63ccc790fcd 0x11526c7c60f085e 0x10bc5ca4e478c92 0x392661187c6972b)) (q (w 0x7ba725c517123d 0x9640c54e4d8086 0x144c3a24e4f84aa 0x266458e4e518a2e) (w 0xabc724864c9ca7 0x89c726822a9cab 0x299e2658a669c9b 0x359a722c5171c89))) (q (q (w 0x1e2c2a84e578c36 0x1904325878c9cb3 0x39762c487449cb7 0x89c114800f033d) (w 0x39667228e58833f 0x245a0cec0130339 0x32e429f4e5f8852 0x398609480089973)) (q (w 0xcf2731c06102b5 0x1be40cf4e658252 0xbe458d419f8d92 0x399e3d185ae8df3) (w 0x23a2734c50b0a89 0x399c7124e6b8852 0x1f1c3264e6d8b92 0x18f456f846c9cdf)))) (q (q (q (w 0x39c62158abc95bf 0x259a739c17906fd 0x8e2739ce731afa 0x146c55e4e75831a) (w 0x1a1a73cc4331cef 0x39a273dc657062e 0x39e2734c6af0866 0x8540ad4e798d5e)) (q (w 0x39fe2178de09cfb 0x31f2740c4c70e89 0x11ec3284e838a1a 0x2e6631f8b989d0b) (w 0x1c92743c6530d45 0xd443644e8984fe 0x14342148c489d17 0x236e21488da9d1b))) (q (q (w 0x2af2747c6b51ba1 0x143455e4e918866 0x3a561238b869d27 0x15942b483b30b21) (w 0xbb40c782c49d2f 0x3a6e265853e9d33 0x1a6274ecd8d0315 0x7941e54e9f8a16)) (q (w 0x189c742862a8797 0x1bd43e3854f1d0b 0x274a750c6c90da2 0x77411345558aaa) (w 0x3a96059829e9d47 0x3a9e2fd855b0af5 0x1342754ce451935 0x89a268c6f30ed6))))))) (q (q (q (q (q (q (w 0x1dae48d8cdb0482 0xcba1fbc43507ed 0x274612491b83ca 0x23a612c333065e) (w 0x15347364eab80d2 0x3abe2858a5e9d5b 0x245a758c2bb0d41 0x35c0044eb391c2)) (q (w 0x38241e38c0e9d6b 0xf1c5964c0f8dee 0x3ade37b8e091d0e 0x197c2d083c70d0d) (w 0xa3c5a742d185a2 0x19e423f864e9d73 0x2cbc2ed4ebb8cea 0x3af61f885da965f))) (q (q (w 0x297a75fc2470fbd 0x15fc47b4ec18a0a 0x165426f868a9d87 0x1e842d94ec58626) (w 0x3b262a68ec794e2 0x3b2e368879d1d2d 0x35d43d884b91409 0x2762502c42911c2)) (q (w 0x6846b349d987aa 0x3b3632f8d669aeb 0x3b3e32e85b71705 0x62a768c3051af1) (w 0x190441b4ed3995a 0x10ac47d48339066 0x23ee12289c2906f 0xdd24e1c1f716f5)))) (q (q (q (w 0xd8a126c2e7049a 0xe644d843638e52 0x29425bdc7910e53 0xe4e1c984bd084a) (w 0x39c25e0cbc10d0d 0x213c69887f10d62 0x150c25f88069a63 0x365c6214c8f991e)) (q (w 0x36546214d97906a 0x323c6cb851b118a 0xdec108833e9887 0x36567488848991f) (w 0x150c21984bf1179 0x54419e4d978a8a 0x3b562488dee9d23 0x3b5e470872d1335))) (q (q (w 0x1a1424583c709c5 0x142c58144e38d0e 0x26e4641880e9607 0x26e44fa88129907) (w 0x3b66067880c93eb 0x2ad276dc6530fb5 0x62a66ece8719ba 0x18a276ec653146e)) (q (w 0x2e741c74bf597ea 0x17744004edf965a 0xc140c54ee19006 0xe644774ee3861e) (w 0x36e419d4ee5832e 0x12e473588489b73 0x3ba647688e89dcf 0x1fd2775c8ed1579))))) (q (q (q (q (w 0xdc4122880705d6 0xbac5644eed86e6 0x27564ea8a449ddf 0x16f602e85bd0eb9) (w 0x221a3aec24714b9 0x940044a5d8852 0x3bce06d80089de3 0x297a77ac50b0fa9)) (q (w 0x297a77bc75d0f06 0x322628c42918a2 0x14c09c4ef9892a 0x297c49b89089df7) (w 0x2f2e18c8bca926f 0x1d1277ec59d071d 0x1b4228ac5190a2a 0x3bbc4264eff86ae))) (q (q (w 0x27c3604eef9076 0x1e420984f309de 0x624330441380f6 0x65c58a8d148cc3) (w 0x3c060c68d5a962b 0x2a1a781c2730e49 0x69c6b34f0583ca 0x3c261d78b549e0f)) (q (w 0xb72785c1e514e5 0x8ac1ba818d05c2 0x171c4ec8ee09e1b 0x3c3e2c9868a9dc3) (w 0x13ca755c2651d55 0x29c455e876f07da 0x377400444f38a12 0x3c4e0f9833e9e23)))) (q (q (q (w 0x58278acdc71531 0x1409c4f1780d2 0x371c19e4f198006 0x3c765718e509e37) (w 0x3c7e0018005027d 0x3c861c785990d15 0x30462078cb31821 0x3c8e29080c302b9)) (q (w 0x359a792c0c10215 0x3040af4f27839a 0x26f64de88b69e53 0x2fa2795c59b1259) (w 0x178c55a4be9861e 0xc141478dbe9e5b 0x30be1db8c2e9e5f 0x3cc635c82471c61))) (q (q (w 0xb2a732c2971cc9 0xf2459649a7934e 0x22a799c10f0216 0x1af475f4f3580c2) (w 0x3cde6f786869d7f 0x492608cc1102c1 0x27c092c6c70dce 0x3ce6205808a8d8f)) (q (w 0x5d60b781750fdd 0x3ad279dc399153d 0x65c4224f3d81b6 0x3a6a7a0c2c51e7f) (w 0x25c0924e9b884a 0xc6432b86869e87 0x356e0cb8d5a9e8b 0x19e27a3c9e10b61)))))) (q (q (q (q (q (w 0x3d2635f82eb097e 0x1a2a7a5c2930679 0x1ca445549eb93d6 0x3d3e79183f69e9b) (w 0x360a7a8c0c3021d 0x10944744d8382de 0x112c3154f53897a 0x1afc6c14f5584fe)) (q (w 0x1ebe0e587ae9b07 0x3d5e45c850b113d 0x2227acc0610011 0x18e0808bbd00c6) (w 0xc025bacb750675 0x195c342471f8e3e 0x3d7622189a89eb7 0x1b127afc62f0d09))) (q (q (w 0x1b16251849f0136 0x20f21edc3db09e9 0x322c42347f38fe6 0x3d8e0cb8d909ec3) (w 0x212256dcadb1899 0x2fc44544f658d76 0x65c675883c9ecf 0x3dae358884e9ed3)) (q (w 0xdea70ec23b1c39 0x12fc4724f6d92aa 0x3dc656e837e9edf 0x36143fb4f73862a) (w 0x374445b4f7590e6 0x24527bbc8a91166 0x62469349159a12 0x2b1656286a49ef3)))) (q (q (q (w 0x8ac6facdf51091 0x10fc3ea4f7b8e1a 0x3dfe38c818a9efb 0x3e0635d86b1117d) (w 0x22ca498c93106f9 0x294a7c1c87703ca 0x2dc46df4f8592aa 0x6241384b7181be)) (q (w 0x5f45ad4f87830e 0x32f665e87f09f13 0xdf27c5c9f9109d 0x3e3e1858f8d82fa) (w 0x20f442789051091 0x338e67188769f23 0x208a7c9c4291091 0x2af47cac8430a1a))) (q (q (w 0x30fc6558f7e9f2f 0x3dfe28d8a5e987f 0x20a444d8e790ff5 0x2b4c75a4e79912a) (w 0x23b47cb4ad385b2 0x12fc6294eb59326 0x21243f88841109a 0x196c6934f979bea)) (q (w 0x25a409c4f998312 0x3f416e4969867a 0x206c0b988869f37 0x3e7e0b9880c9f3b) (w 0x5ae406816b1045 0xdf41bd826d02fd 0x3e8e53686a49f43 0x21247d2c4291c19))))) (q (q (q (q (w 0x3ea625c8e6a9f4f 0x21ea7d5c17b1959 0xc1c6314fad899e 0x3ec67d587f09f5f) (w 0x3ece41084cf1189 0x20427dac82b1489 0x146c41a4fad9f5a 0x22fc28d88309f6f)) (q (w 0x2084260889a9f73 0x3ede7db88c49f77 0x206a643cc871099 0x34b2405c80b1efe) (w 0xe027bfc26702f6 0x10a44694fbd82f6 0x20327dfc5430a8a 0x3f063f8817182e2))) (q (q (w 0x1ff27e1c3091275 0x36bc34c4fc580ee 0x31a7e3c89b1132 0x3f260ad81610926) (w 0x3f2e130826311d9 0x208c0bd8b5b1091 0x146c21584290fe2 0x3f2c5ab4b5b8a8e)) (q (w 0x10ac411818b0fe2 0x146c2a38b5b0606 0x9841bc4b5791ce 0xdf41818ed296b7) (w 0x2d5c0b381710fe2 0x3f2e5228b5781d6 0x2d0c7e6cb291091 0x3f2c0b381710fe2)))) (q (q (q (w 0x2d5e42780eb16ae 0x2bf27e5c17b1685 0x3a1a7e7c0e70152 0x2d227e8c65309c6) (w 0x348c5684fd38902 0x28a2605c5f71816 0x376c54c4fd5803e 0xdf40a88fa09faf)) (q (w 0x62c1818dbb1a8a 0x19f43308dc7067a 0x12dc0148cca9a8b 0x15dc31e4fa185ba) (w 0x15ac7af4fd99a9e 0x354c2b788c69ebf 0xb4c255857a8adf 0x3d7c6e9856f0cf6))) (q (q (w 0x2aea2b7c4631fb2 0x12441eb48c7993e 0x5fa64fc921071a 0xdf41bd8f5f84ce) (w 0x39f61bb8e7c9fb3 0x3f627edc579096d 0x13927ecc2671f7a 0x290c45d4fdd871a)) (q (w 0x146c6d14fdf917e 0x235c47286791066 0x79445c48338fca 0x20cc7ef4fe190fa) (w 0x22f2419c5431f6e 0x22bc45b89bd1d5a 0x33627f1c8c51182 0x3f965278bb50052)))))))) (q (q (q (q (q (q (q (w 0x3c52783c1871e0d 0x36ea7f3c30d1b6a 0x33e42f64dbb8516 0x3fa67ef88bc99f3) (w 0x16841c583c7178d 0xc3454c828b18e6 0x200c40288de978f 0x37ea402c80711d6)) (q (w 0x345a639c309030e 0x3c6268bc77b0856 0x35126fdc15109ee 0x15bc2544d459b7a) (w 0x15ac7e882dd0c6a 0x194c70486f70ae2 0x15d45a584e48adf 0x36f625884b7077a))) (q (q (w 0x1392636cc6d1a4d 0xef625884b7077a 0x23c27e8c6531a7d 0x15c47664feb8afe) (w 0x15c625c8d530d0e 0xa8a766c2b70545 0x7340d88a99000a 0x354c343865f1ace)) (q (w 0x293c1848f10839b 0x170475c8a3f0316 0xcf402c860117ee 0x22788c9070532) (w 0x37ee352837f1bf6 0x2e4a7ebc2671fad 0x371c0bf8bc902a2 0x354c0e98a991bb6)))) (q (q (q (w 0x3fb61868bb3185a 0xb6416e81c71b8d 0x1d344214fef86f6 0x1fc41848fd89fe3) (w 0x239c2a3842b16ae 0x162472c4b5781d6 0x10a43918b291cda 0x15742fd884703ca)) (q (w 0x21345a18849109e 0x358272cc61b185a 0x2a5459488e10d1e 0x21126b0c4290afe) (w 0x30b44268d611cb2 0x213c41e8b431092 0x32444f683789cb3 0x144c3d887cb0ce6))) (q (q (w 0x2ca447082e105ea 0x396442589b31486 0x21242148c2d109a 0x59c0b887f11686) (w 0xbd642780eb16ae 0x164c54c8d591511 0x21224f6c59b0b32 0x1a1c4f68b579756)) (q (w 0x133c426830d1aa6 0xbd425c84c11082 0x5ec6164c91843a 0x30b46fa88f6985b) (w 0x213c648851b1046 0x27b442484290afa 0x21341868d530d0e 0x12e42608841099e))))) (q (q (q (q (w 0x1fc24f6c21d05ea 0x32460b58171185a 0xbd4267884d13da 0x305c3f842f581d6) (w 0x62a4f6c8491bea 0x15ba72cca99051e 0x37d448a456f861a 0x32447354915843a)) (q (w 0xbd41868beb1092 0x3ac2b7857101d6 0x2eca2b7c30d05ea 0x39b61868beb181e) (w 0x15bc7368fa90399 0xc345f58c911092 0x15be17a80eb043a 0x10a42b78e131099))) (q (q (w 0xdf2648c5f71092 0x39b66488e1382ce 0x3ea60b581711f61 0xc0c184818b1922) (w 0x3962648c0eb1cda 0x26ee10e8ced1376 0x1f2c21784311fa5 0x23847068a45152a)) (q (w 0x133c3468e6d8afe 0xbd44dd88490c36 0x15bc4268c91108a 0x17a47d149bb9c26) (w 0x3e8c46d88489f47 0x62c7d4818b099e 0x26ec17083030612 0x15bc42682f501d6)))) (q (q (q (w 0x2a624ddcc91108a 0x3e8e676818b13a2 0x61c1348f270c31 0x263c39785c71f46) (w 0x20f410e85f5108e 0xd4462e4f27908a 0x60c41181dd047e 0x1fc417e87431856)) (q (w 0x10c447886430c8a 0x21242bf8a950a66 0x108428283f31e4e 0x133c17a8e0d148a) (w 0x1e84470877b0d56 0x20f44dd884b14e2 0x15bc4268c91108a 0x2f7442442fd9c26))) (q (q (w 0x23940c5857f0c7e 0xb84181830911e2 0x133c648884505fa 0xbd617a856f109a) (w 0xcec16c80a91909 0xbf614c8ddd067a 0x258434a863f1851 0x150c3c0877d1332)) (q (w 0x172461688230a36 0xd447d2884c86a3 0x17dc42485c913da 0xd462fd8847109e) (w 0x11d46dd84590cc9 0x270428287651046 0x15be31f884f0d2a 0x17242b78e530fb9)))))) (q (q (q (q (q (w 0x1a1c2be85931092 0x133c420884d1aa6 0x211c1a884b90982 0xbf4427821d0bf6) (w 0x21221a8ce1305ea 0xa2c3f88add0866 0xdf41bd833d02f6 0x210c28d88230262)) (q (w 0x24d43a68a450a8e 0x31cc7f3456f921a 0x2f1c0e98bb28ccb 0x133c4268d530cca) (w 0x384c2b746658972 0x87417e83510cca 0x3e9a1a8c84f05ea 0x874521884b1816))) (q (q (w 0xc34426830905c2 0x213426782f5109e 0x3ac7d48351061a 0xd4418483030316) (w 0x15be5028df286a3 0xdec11d85fb1b76 0xd4417e8d451092 0x199610e80eb05ea)) (q (w 0x2f543f8821716b1 0x23a428284330d4a 0xdf40b3837b148a 0x1f7617e8d451092) (w 0x15fc6298fd70fe1 0xdec11d87dd109a 0x3514424837d02ce 0x3ac17a835105fa)))) (q (q (q (w 0x1f763328845043a 0x133c4268fed0c01 0x351433287dd0972 0xbd4075821d05fa) (w 0x59c46e466586a2 0x31dc108863f06fe 0x37a44268e35120e 0x1f762fb88490852)) (q (w 0x1f746f98e1506fd 0x37a42fb88490852 0x84c0588dfa8fbb 0x241c51f833d0422) (w 0x21224ddc2991c6a 0x155c4dd8d451fd6 0x133c6f487dd108a 0xc34184884d0316))) (q (q (w 0xd4433282e10606 0xbd610e80eb05ea 0xd4601384ab1459 0x2902332c21704e1) (w 0x122406447dd81ae 0x37c6df84b1021e 0x28165598d669377 0x15fc21982490c25)) (q (w 0xa40598cd8945b 0x36fc25a84b105ba 0x37c7d04a4181be 0x2d6601481b09567) (w 0xb7422d81cb16e1 0x8a25b8c0df0962 0x175452d4bc79a12 0xbfc39086f1070e))))) (q (q (q (q (w 0x237c47886490c96 0x1ec42bf8b950f96 0x366c6b342ff91c2 0x356434345d59532) (w 0x296e54c84db1566 0x22ec4598dcb0235 0x302e2e48d209567 0x30a617a8a531019)) (q (w 0xd542fb8af71091 0x211c61488230a36 0x2bde41e884f0bf6 0x296e26d8b7114b5) (w 0x352c139859b1531 0x296c4208a450796 0x17d4423883d043a 0xbd44068f89197a))) (q (q (w 0x9cc6df884094b7 0x213452283cb097e 0x3e244238cbd14b6 0x20f417a880d0bea) (w 0x1dec5d3837c94b7 0xd5452d884911c2 0x203461488230a36 0x2bdc41e884f05ea)) (q (w 0x3e2453585a094b7 0x137c2a18167197a 0x18fc56a86850972 0xd5453a8699109a) (w 0x1f5c61488230a36 0x296c42588e10ef6 0x203441e884f15ee 0xd547854a5b85ea)))) (q (q (q (w 0x296c185880c95ef 0x2c8c4064a5b85ea 0xbd44064b2385ea 0x30b666d8ce89853) (w 0x303c7e88f9b177d 0x3a1a62ec30b0dee 0x137426d87db12ba 0x194c62e85950ad6)) (q (w 0x13761858e090dee 0x42c133802f0361 0x32475a817d0702 0xb747d0845b08c6) (w 0xc2c10e80df1b7e 0x15ae2a687328193 0x13761858beb09b9 0x2124214857111d1))) (q (q (w 0x30a418584dd17d6 0x26ec420457194b6 0x5f470684b9097e 0x212418589150852) (w 0x2134355870d0bee 0x30a42fd88470ae2 0x2dc442045719646 0x10ac70684b9097e)) (q (w 0x3e2467687f11cb2 0x1cce26e884d0616 0x213425f80c91081 0x213439988491cda) (w 0x1a3410e861b09ba 0x21146148b2314b6 0x3b9c0e640c98ae2 0x29020e6c30b17d6))))))) (q (q (q (q (q (q (w 0x361470688410972 0x1fc4422821d0856 0x24343ab830b1f12 0x15c406481cd109a) (w 0x137610e8a5b1852 0x7343d88a2d1099 0x1374422884911c2 0x1fc465e85710192)) (q (w 0x2c8c614830b1f1a 0x2a02064c21d14b6 0x3edc52f41cd8b92 0x15c628d8b6e89bb) (w 0x23a440284331f71 0x1cce47087cb148a 0x19a439984bf1cf1 0x24560bc83788e67))) (q (q (w 0x22f24ddcced1e29 0x3c52520c80715e6 0x8742fb837b04d2 0xbd4406830b19da) (w 0x208c28d8d950192 0xc2c4278a53197a 0x296e3f882f5101a 0xdec2fb82691375)) (q (w 0x8ec2fd856e9377 0x26ec424837b1f0e 0xc2c17e8f8f14b6 0x87406482f5101a) (w 0x32f43328ac485fb 0x15be3f888490866 0xdf46a980fd1fdd 0x37c7f74ac58616)))) (q (q (q (w 0x2b14426857f1f2e 0x21142b7818503a6 0x32f44dd884905fa 0x3e3c52d837b14a6) (w 0xbd4064880d0616 0x3dd443740c9843a 0x130444a42f58ea2 0x101471f42fd9036)) (q (w 0x2a522b7c5ef0bda 0x327c6e945ed8c82 0x118c59249bb88c6 0x2b1603b880694b7) (w 0x3c4a38ac21d0e29 0x19f43304af3825a 0x2dc60558db69647 0x2e52484c6bd1211))) (q (q (w 0x1ac44e04b958d5e 0x2fae35a8d409383 0x31ca614c6b71d35 0x1ad45164c5d8cfa) (w 0x237635b88dc945b 0x2c0a629c6bb18a5 0x1afc49b4b038d62 0x31ce6e7833e926f)) (q (w 0x32e2642c6b11489 0x1af45c84c918d6e 0x299e35b8a669723 0x314264fc6b11d3d) (w 0x1af43ae4c518d76 0x23ee35c88fa8ebb 0x38c2117c303045d 0x1abc56b4cb98d72))))) (q (q (q (q (w 0x348635e8ef695af 0x22aa031c0fd00c5 0x201207ec8bd1566 0xe345cf48058866) (w 0x2ace1f3846f090a 0x2e7e59280231985 0x1fbe3fe850d0fdd 0x20da629c57f18a5)) (q (w 0x254217ac7f705ea 0x87430047f78c86 0x330e10881fe906f 0x2c226a0c30306f9) (w 0x19ca584c76f0f7e 0x15f430c4d458abe 0x110c13c891e9aa7 0x2f7c31385cf0ba2))) (q (q (w 0x1e8c320854d0e5e 0x110e3f287c10fce 0x356642084c51019 0x34ec1098adb13b9) (w 0x4da4eeca61067e 0x18f427f84fd0536 0x3e0c124880095b7 0x1edc5f54d9583ca)) (q (w 0x35040c54d9b8b92 0x373e4cc8bea9b6f 0x251619f8cbb1289 0x368a19cc2970671) (w 0x1e326f4c8f11486 0x172471789251246 0x241621689048f1b 0x350448389a506fd)))) (q (q (q (w 0x20b408f889c924b 0x384e12b88389bf7 0x2270ac5ff1071 0x10cc6ef4e31852e) (w 0x22f445b88071b2e 0x3ba26cbc899118a 0x96c6efc167102a 0x38d452987329c6b)) (q (w 0x20e41bd825b02ce 0x5e46aa47338192 0x365c2e48fb7182e 0x231445e88b7100e) (w 0x8ec12d87331132 0x32441c816706f6 0x3f7c3e588048e67 0xb840b388e111d2))) (q (q (w 0x1dec4194d97902a 0x59c6cb817b11c2 0x20ce185881505c2 0x4c4004807f02fd) (w 0x3814166833f026a 0x5ec4024d9783e2 0x291447487cb1f6e 0x205441988bd11c2)) (q (w 0x17fc0b387330616 0x21ba399c0c91072 0x17f43994805897e 0x36a2399c0c91072) (w 0x20e2419c8f11bd2 0x37a6064886f8bfa 0x22f271ac7eb0ce9 0x32470844dd89ba)))))) (q (q (q (q (q (w 0x36da399c7331c7f 0x20e26dbc25304ae 0x36dc41c4e538192 0x3fa26dbc7330192) (w 0x36dc1bf48339066 0x9741bf47338e66 0xa3c11982d69b6f 0x1ccc41c837712ce)) (q (w 0x5ec41647338192 0x39664748a7711d6 0x23c40b3857f1b46 0x392c5224e79902a) (w 0x62c32586490406 0x239473c88bf1156 0x392e40a816711e2 0x14cc7db817b100d))) (q (q (w 0x1dec72588bd148a 0xc240b3881511c2 0xdec6c982e10616 0x29dc41247338e66) (w 0x39644584e4b90fa 0x12fc44d4e5982ce 0x20e42ff87329cf3 0x36b41bf47338192)) (q (w 0x32441c8e9b86fa 0x1cce71f87331d3f 0x21144278d9b108d 0x366e11d884d1092) (w 0x19d275ac57f1089 0x1ec475a860f1816 0x202275ac8e10f96 0x1ec475a8da3138e)))) (q (q (q (w 0x3bc339480991c2 0x1b7c46b80850cea 0x10b44e387bd0f6a 0x155c6dd8d88810b) (w 0x15fc04240ef8532 0xb3c67c821a810b 0xcfc19d814f0262 0x7c41bf817f0672)) (q (w 0x212460f8844829f 0x259c14582d7031a 0x21341bd87e50f22 0x5ec40543399ca6) (w 0x1dec399814f099e 0x62c1bf81671066 0xc0c4b382e10612 0x213c72988e10672))) (q (q (w 0x26546c4414f909a 0x2b4414c8ba3046a 0x394c2fe8557029e 0xce66cd837a829f) (w 0x53e6f4814f0616 0x212236fc8cd1cb1 0xb840c582611012 0xce411d83090606)) (q (w 0x20246d68fe29013 0x2072404c339029e 0x19d44198641099e 0x230a405c8e10f96) (w 0x15fc33a880b1366 0xb8447087cb0616 0x20cc46688d30672 0x202e19c830b05c2))))) (q (q (q (q (w 0x2d9c240864712a1 0x271e1aa8c890d2e 0x60c3ac864708a5 0x2af45b38e450e22) (w 0x14cc73484330992 0x3eac1bf880702ce 0x160c2c089c7106a 0x1dec101854d0b92)) (q (w 0x38943d188e10fae 0x1c8a229ca710f7e 0x1e8c2d68453168a 0x38942e4854d0f26) (w 0x207c43d88b70316 0x230446288bd115e 0xc2c18488091016 0x1ccc24b83390606))) (q (q (w 0x31bc5f54339829e 0x1ec442788470b92 0x374a229c84511c2 0x114c42445338c7e) (w 0xc0c4b38e5288a7 0x53c41e475988a6 0x133c21987ec9013 0x322468747ed82f6)) (q (w 0x1c8c2e487ed1056 0x19d431f8dd306fe 0x23847f587cb0fae 0xce42ab87331012) (w 0x1d64229830b05c2 0x1fb642788470afe 0xc2c3f686df06fd 0x114e424875908a6)))) (q (q (q (w 0x322434b85330a21 0x29021aac83506aa 0x17241be817b18de 0x144645e8e251332) (w 0x59c73489bb1149 0x3eac40388c50e66 0x14ce18183090316 0x38bc2b0c56119d1)) (q (w 0x94c3078839137a 0x62c299837f0476 0xd5428883030612 0x26643d1877b0fae) (w 0x21ec3998e2511c2 0x231445e88b70b92 0x155c19c8453115e 0x35d20a7cde9029e))) (q (q (w 0x2c6c3f54303830e 0xd5612489048673 0x13f2229c3091e0d 0x17fc729451188c6) (w 0xe3a0a7c14f0a67 0x2db456d46df96d6 0x38741bf473388c6 0x38fc0a747599686)) (q (w 0x1fb61848302829f 0x20266f982311329 0x21244268a951089 0x3bcc636863f102a) (w 0xb54054899503ee 0x37cc19e8377045e 0x394c12b82531b8e 0xaac452422f829e)))))))))) (q (q (q (q (q (q (w 0x1dec46e87511132 0x23b435185470c7e 0x1fc6cb817f02a2 0xb840b388150012) (w 0xb3402980731c0a 0x29840c589dd1a76 0xdec6c9830b0612 0x8be729814f045e)) (q (w 0xb341678de51991 0x29844ee8d3b0676 0x20241bd8d930612 0x35046f942ab8bfa) (w 0x17f4155822f06fe 0x62a117c14f1ca6 0x2d3c11a81f11546 0x17f414c89070aae))) (q (q (w 0x53c72985f9045e 0x203404287f0845f 0x37d4424884d108a 0x1fc2042c63f1a12) (w 0x5a6406882302d2 0x349a155c54d1e75 0x62c1bd82331abe 0x394c0a78d650606)) (q (w 0x3fac42242cd845e 0x21346ac8849109a 0xb3616682e10616 0x394c0bf825b06f5) (w 0xc0c6158dde8607 0x53c16689f31b32 0x213462987f08607 0xc0c0be8ee89013)))) (q (q (q (w 0x2d8c624480b82ce 0x12fc44887fb0866 0x266442684c70996 0x22523fdc1670fce) (w 0x1fec40fc8bd097e 0x1a34181817d1016 0xb36166814f0b4e 0x2a541cc863f1719)) (q (w 0xdea181c84d108a 0x155c18147fb92ce 0x2242181c90d0ece 0x1a3418188991cda) (w 0xc0e424861b02ce 0x1fea402c80510f5 0x3ae418188150616 0x53c16685fd0aae))) (q (q (w 0x95c1c042cd9ca6 0xb361668e9e8607 0x247a405c1671cd5 0x23c447289af0c8a) (w 0x22561018d6505c2 0x62c6c9825b1dd1 0x23a43e583f3112a 0x22ac45d88e1148a)) (q (w 0x8bc3f6880b117a 0x2b6a44ac1671ca6 0x23b40bd890b08c6 0x202c52288e90a0a) (w 0x155c1178167112a 0x3a6c72982cd0bfa 0x6344c5422f9ca6 0x12d416e880b8722))))) (q (q (q (q (w 0x12e440680df0616 0x22563f28791099e 0x12c46b2872b1a4d 0x233406f830b1b7e) (w 0x17f411784b9112a 0x22560a78e53059a 0xe443158a010ad1 0x226625884b5087e)) (q (w 0x322a44ac8951099 0x47c2868a5f1296 0x62c75c88ba9183 0xe440c681a111de) (w 0xc2c25a8d6505ba 0x22ac45988d301be 0x8bc44a84b90aae 0x53c72982cd0bfa))) (q (q (w 0x8be70b8842829f 0x24920a7ce3f029d 0xdfc1be8df30612 0x14cc0a742cd9a82) (w 0xc2614b8df8829f 0x33d2299c54d1131 0x234c3e5881d0afe 0x238426788cd1f66)) (q (w 0x12341de48959066 0x30dc14d80e10c72 0x3844b6448d88ce 0x242e2148d14920b) (w 0x6c24a5cf9f107d 0x17b444441b18396 0x344411341cb911a 0x220c0e5888692db)))) (q (q (q (w 0x205c2f6881c8397 0x72c17d881b1042 0x20540a781cb9066 0x21b40b988109067) (w 0x2e8c11a8a5682e7 0x286c5108ad11b12 0x2f946c442358532 0xd0e14c83430aae)) (q (w 0x265614c8a151451 0x20ce41982351f9e 0x21dc40d834b1665 0x1cb47358887117e) (w 0x53c41989af91c2 0x20ce0a7894b102a 0x26ee14b80e1142d 0x22543c482ad0df1))) (q (q (w 0x207440986411d7e 0x132c7d988d3119e 0x20e40e584cf098e 0x17243f546f9829e) (w 0x131c7d988d31032 0x1f5c338866f099e 0x238444a81cb0f62 0x17f44a586f88397)) (q (w 0x213a0e5c14f0396 0x241a181351fe2 0x72c4a5848d1aae 0x26ba0e5c833029e) (w 0x1be60e5814f1296 0x14e45c38c951845 0x1f5c5ca8b910e8a 0xd2c47089990e5a)))))) (q (q (q (w 0x234c46788131c4a 0x131c2658fad1f66 0x53c0e586f9099e 0x265c5098be28397) (w 0x17b442746f981ae 0x17b642488451096 0x39145718c9b0fbd 0x285a3f5ca451ca2)) (q (w 0x20ce06f84b11736 0x2234444887f0c82 0x22541238e5e912b 0x238441c84bf0972) (w 0x1d12467ca710f7e 0x162c2e98a7515c6 0x184c3088da91b46 0x12e444a48d3848e))) (q (q (w 0x14f44694895897e 0x132c26388cf0a72 0x225447087b11072 0x233e0a78a710f7e) (w 0x372c45d8833103d 0x72c53887bf119e 0x38d2419c5ed0972 0x22142bf86410b92)) (q (w 0x233e441888d1112 0x2e544568de117d5 0x131c33586411816 0x17243c448d38996) (w 0x2244449857f0f13 0x135f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(11,515043509127709532471063355532),(18,6899911046515666509959),(21,9187577560622870315190),(22,82209907429036953385967623),(24,1135039056150757441),(26,65289410570967669760229511),(37,37783101223482419254255630),(49,616559730283776518244101374091),(64,13577366650333306880080),(66,5030644244868899465251592553750560),(91,139104932995244),(93,139104597450987),(100,106115154051119),(119,623996742166819354150025224366),(126,7505115550093248009750285254524978),(141,13651113095330943262770),(146,2139948428184489377798),(155,914332989407846546),(157,119859250954395),(158,3383607),(165,14630608971),(166,111834567592453638510764082),(167,136352395354240),(180,85772108693537),(181,10470228001),(184,10200817681),(185,864793393237540897),(186,85771571175457),(193,222104838832168),(201,13208413748962376736809),(206,10847144907794660253719),(207,6125540256393235927987932551790632),(215,616564265785070719723181252782),(216,1035923583015133318),(229,5111781310923741998845017851953273),(230,4722929496602325114972),(246,32038452888361113923944458),(279,119857236893723),(282,9298276039460415529135),(294,96718788228417418722279441),(311,8855301948225745174700),(323,36272091640008663909163026),(326,828762948898177171),(341,108203325485551235583762519),(358,626472622134709629916601049248),(360,626472924366146514227314466984),(378,4665484103397062191148144303398944),(382,1080981568514555993),(383,21270183533374755887155677310042308632),(385,869295894897696928),(388,968376736571383955),(401,616567892008974100318041473176),(403,1116998273120706712),(412,4237642504136466491769222900821201007961079848),(417,623996742166801316111747072139),(424,14564253847),(426,37783101309035418944151566),(433,37478951172067865624117276),(450,12987084357369210339357),(451,220457719136328),(457,576508585958440982),(478,9150553451042148909206),(485,4722848401019082522671),(488,3357685765020355543046),(491,1053963273782313164),(493,12765628834200420565003),(494,36271648796553706417479720),(499,1053962723422060682),(507,132505379938449),(512,562985691509047338),(521,117580801518802893183246351),(541,16107839632),(542,35737886392352),(545,21270183533375360497716019850662862895),(546,53199119357155448965939336),(553,8929264569304701395113),(554,34457559077345613054541842),(555,6937411062853300212682059015684176),(570,990912328639144093),(582,9150679553479170785427),(595,164378196393990),(596,119861331779735),(599,7933045819780329840787),(616,36271058496239748084465688),(617,136903762043084),(622,106394770402125176441339936),(624,136354006221005),(625,9187577548526832779416),(633,576510785250131994),(648,1094495670428688586),(650,224306613780509),(654,37480131907821365445066780),(664,138553297944732),(665,7505377983709173572520184189378663),(676,309519165923766793322409361440),(682,9335174031210683621558),(688,38689500507848803262783530),(693,7505387898412236316570225952514151),(695,76171182140358783877128334),(696,114852565094406983399596061),(697,70428452361209932601024662),(707,93696068076206599713513494),(711,36271648864101102147436584),(721,74962293209714411527602344),(722,1117024664621359281),(734,15906463915),(746,599232499111769452597506064552),(748,37480722275689318188646449),(754,17531121683048928624328710),(758,9298249016216269037656),(816,1139547061408899245),(818,8855504605810728960144),(830,139104932995265),(832,11437765008663691845682),(851,9335169523761758757043),(853,3539072),(864,213856219643910),(865,37783101309053563100954672),(866,846777586449280380360647065606),(867,3062420740409147867142),(868,213308745809960),(869,34456525915544702910005266),(870,222652312666118),(871,224851335921670),(872,224853617901608),(873,3449143),(874,316946806048744554688024018976),(875,16912195675),(876,3547451),(877,316950433158366403938015133756),(878,3514641),(879,8523368657785053659340),(880,1058466323049701515),(882,3547417),(885,599232500292505206097327055048),(886,216057524879400),(887,218256548134952),(888,220455571390504),(889,216059672625224),(890,3187043),(891,1139547611231617208),(892,69520134534379144507187334),(893,3350823),(894,3186987),(896,16980475997),(897,3383599),(899,2548015),(900,576486593645559822),(902,3547439),(903,3186995),(904,213310893555784),(905,168776242905094),(906,1080969473349263407),(907,1445686270402904086),(908,132504104575136),(910,3547447),(911,36270136028414079079350296),(913,563012083009781840),(914,576493741612089370),(915,1693419988129865753),(916,13208332681419566800943),(917,136355885244595),(919,13355929156955920621615),(921,5111781311830288951767624748294300),(923,3547457),(924,3187015),(925,4206317070399232901192),(926,3219787),(927,218258695880776),(928,3318099),(929,222656742391880),(930,224306009833544),(931,11806479192865622130736),(933,896308694488260742),(934,68725584363552),(936,3383631),(937,139104395862189),(938,2744448),(939,3514703),(940,91282791580830726888054831),(941,12322906983029065572432),(942,1657386792527601711),(943,3383639),(944,2842967),(945,3449175),(946,16913219677),(947,3514711),(949,3367567710852568978379504140460612707462299658),(950,13356005721448725102666),(951,3416411),(953,3514715),(955,8117553798961654112390),(956,837771247530205330),(961,3023201),(962,986403780672577675),(964,37783396497502685784506433),(966,4237642543515028428393852329292736487647207468),(967,3383655),(968,3449191),(969,3481959),(973,36271907132035531643879464),(975,3383659),(976,3416427),(977,3481963),(983,126455515504777),(985,13651153631026661179442),(987,3022976),(988,1058466322579603590),(989,111225898316026438285271081),(991,3416435),(992,3449203),(996,1558304301049856026),(998,38690090862202111517982752),(999,118211594215559),(1001,96718788228419618752167965),(1002,576519582350270546),(1004,38690238422652148918190140),(1005,9003105606939157643476),(1006,828762948898070675),(1007,576496490458251296),(1008,1116994424628682904),(1009,576529479028670524),(1010,3440768),(1011,3473536),(1012,8043356940117492817942),(1013,2596457940876259814764995200483360),(1014,8929093428670369226921),(1015,981870490338172944),(1017,747786514375157185341655736334),(1019,299616854830379204539733868584),(1021,106115221586095),(1026,1117010367815032890),(1028,74958713987363625830318112),(1029,13208765064919227703399),(1034,136353804386393),(1039,1117024663345430617),(1045,138553096110173),(1049,41875712504042078660362520423516078201),(1051,131957100691503),(1064,16979435613),(1065,183626025746502),(1067,183626025746446),(1068,15435751495),(1079,1925166),(1098,4125980906567833889282113863571366457557852224),(1100,7505377983709173572520184189345890),(1120,4169446095850226057245),(1123,9298276039463033053394),(1124,14832836817),(1125,2941249),(1126,1117019161626460249),(1127,284384107951257909353671197512002980474086326635495488),(1128,562985690770702365),(1129,500935858001147249379201418439530889355316),(1130,6899883994675963191378),(1131,3449209),(1132,119311441690777),(1133,4464621029224211546137),(1134,4464634531778367258656),(1135,13872496542763753201752),(1136,3383424),(1137,38690090808156164995727385),(1138,576527280542253112),(1139,2891904),(1140,70374650413088),(1141,1080990364070625361),(1142,16107307089),(1143,4722884455657577693222),(1144,576527279736946744),(1145,100617260548153),(1146,119311240405195),(1147,576522881690370096),(1148,13023977843319485694008),(1149,96718529974000387191210001),(1150,11142297321521979711530),(1151,37480722275684918531293224),(1152,12550619179),(1153,11142675620042320863246),(1154,986407080079843475),(1155,133603213631658),(1156,11806425149669892284448),(1157,1504264404861640718),(1158,3506304),(1159,576491542320398358),(1160,1040450275608043655),(1161,11142315338119512449038),(1162,869295894964707481),(1163,124523824041323385426673696),(1164,1094477525801844870),(1165,11585037196439035723823),(1166,11437526296992653131814),(1167,36573880323514957748928556),(1168,1135043461982617785),(1169,14020088512500382261301),(1170,8965986917367544086688),(1171,118211527385238),(1172,837771247731761298),(1173,139104596893867),(1174,1121523864993988761),(1175,1139547611231568050),(1176,869289297358094489),(1177,4612172451171568713757),(1178,3514721),(1179,4169378527561963135008),(1180,3481935),(1181,1085473625417785504),(1182,1572993),(1183,2744623),(1184,968389381894381703),(1185,120407060603014),(1186,102815746990214),(1187,102814874558598),(1188,3383643),(1189,12886147105),(1190,3416379),(1191,707150362641645626),(1192,3099395317540793450536),(1193,1139531664957218976),(1194,106115288629401),(1195,3481903),(1196,4722830383871055749134),(1197,106114617548960),(1198,139103053766856),(1199,2892119),(1200,3416445),(1201,1121530462063755417),(1202,1121530459983323305),(1203,106114953126063),(1204,981887535050621074),(1205,842269349062525062),(1206,11142698173774585741350),(1207,132504104665263),(1208,1139547611231699122),(1209,12886179873),(1210,194069171585038),(1211,136352327803005),(1212,16644571265),(1213,1139547611231748312),(1214,136352327802993),(1215,2031745),(1216,119854485659731),(1217,136351656714294),(1218,1540348726211035158),(1219,8929260079443331440723),(1220,1134992872366907451),(1221,13208413754460270542886),(1222,128650578813027),(1223,133056611278947),(1224,118211795427475),(1225,16644964481),(1226,73450729886136376067539078),(1227,842274297670213779),(1228,3481969),(1229,96718788228417968880746513),(1230,202317723697256),(1231,6494024117452704669832),(1232,65289669010057027776749704),(1233,102816753819802),(1234,98967926169768),(1235,16624574905800796888285198),(1236,3099395317538511470598),(1237,1918659564040838266886),(1238,32340684347767820887670790),(1239,4746653364354705734530532803002433),(1240,13208332681418425950255),(1241,138555109056627),(1242,11142315338119445266446),(1243,9150639008432972570679),(1244,1116976274834137143),(1245,69521167570066619963170950),(1247,83571004350519),(1248,1711436585663037469),(1249,102816082534539),(1250,16980344949),(1252,105561236906039),(1253,1139531116342493384),(1254,986406529451647123),(1255,1117027414004408500),(1256,139102986346675),(1257,9335174031210683580598),(1258,1139481082321371168),(1259,11585073225236054728730),(1260,13355929156955450859567),(1261,1103514963975757970),(1263,13355960682153647882282),(1264,16980344941),(1265,133055739748507),(1266,11437445227251558137903),(1267,623991297499098549949783703596),(1268,186372858675272),(1269,108208048306936699987705926),(1270,8855085733106459992096),(1271,136355549028417),(1272,14020088508102268911676),(1274,1116998270905163831),(1275,1094495120404332698),(1276,13577366650333239574576),(1277,121510599164104),(1278,118211594494102),(1279,134704738697353),(1281,623997044361407791259610415304),(1282,5111783787408652625982233968566452),(1283,136903694032953),(1284,7084382990303103352984),(1285,9187577558973267247304),(1286,1121515066820534441),(1287,1914089222441615402),(1288,1914056233065988110),(1291,8486326530506415587462),(1292,106115221422129),(1293,1859759),(1294,17833685210871661313736710),(1295,6383294111765882896523),(1297,9150454355355659141272),(1298,128107333427404),(1299,69955552220664109067963232467118645286),(1300,1094477526070509718),(1301,16913006721),(1302,13577348635934461386769),(1303,1094495120471548054),(1304,968386083359498375),(1305,133605831188693),(1306,1121530462063894697),(1307,136905573990569),(1308,8154384215269987958920),(1309,118209782145162),(1310,120410617782426),(1311,1094498968359362743),(1313,563016481593032760),(1314,70374918914080),(1315,576511335945879578),(1316,1053937981860438171),(1317,68725584314442),(1318,11806479192865420607517),(1319,1035943925054292115),(1320,38688873246482259215908886),(1321,106115221397657),(1322,27506272503542194532073478),(1323,134702725243050),(1324,1099011914909311159),(1325,1094495120403849351),(1326,131954280898624),(1327,193521630543904),(1328,1139547061408858292),(1329,824256600088977543),(1330,61057026490673648194666635),(1331,193522167259168),(1332,12987084355170455519257),(1333,869295894494970001),(1334,121504625524768),(1335,1035925232752582790),(1336,3408000),(1337,576493741612023834),(1338,563016481593065532),(1339,576529477686001693),(1340,69521204589670402100478086),(1341,69519986937908556828139654),(1342,100616656593031),(1343,14161502355),(1344,576529479565672540),(1345,15200693646216236204092),(1346,8966176068551625236614),(1347,576493191252230170),(1348,1035946675981140168),(1349,118761685926023),(1350,50583440990233),(1351,4169450606598894059600),(1352,1049444827861950624),(1353,1121523315305275561),(1354,544999334170386520),(1355,623996742240588306150480822446),(1356,8486331036855090659496),(1357,75264487744112722557165768),(1358,1540287703315832914),(1359,13208413754460270772294),(1360,38689020824942297615695894),(1362,576517383058546770),(1363,1121530463808970968),(1364,70374918914128),(1365,1139547611231781084),(1366,972895731106103367),(1367,62870046267194771252543623),(1368,1080992019110371495),(1369,73148646149317537614151818),(1370,139104933011692),(1371,1058466873409683661),(1372,896342341883292443312474710090),(1373,9298276039463033012434),(1374,70374918848544),(1375,3357699280217485934598),(1376,9187514494833447813320),(1377,1121530461929537689),(1378,1116971880478531599),(1379,128106058088617),(1380,576496490458316832),(1381,1504264404861640778),(1382,98416425255046),(1383,69520060747405050101547142),(1385,828762948696744074),(1386,1121530462130938039),(1387,563012083009585200),(1388,316946806196318507277968867360),(1390,132504104632497),(1391,8966135553199758000274),(1392,1040456322989613266),(1393,1842040971433844776),(1394,12886081569),(1395,1040432681274515591),(1396,195164521971718),(1397,576496490189815840),(1398,1085473625149415592),(1399,1085473625484959897),(1400,601692661014597148005957599258),(1401,102815948316811),(1402,264944558653512676857186967592),(1403,38690238395604159854518298),(1404,139102986543307),(1405,120960976576539),(1406,133603213631642),(1407,1094492920239800467),(1408,8966171583096624423116),(1409,68727262109756),(1410,12953321529),(1411,136902151184556),(1412,8458081755156015649691427482067026),(1413,4722884447410435317786),(1414,13577871088677286715472),(1415,1035945574924869696),(1416,1666466560019808338),(1417,33853797224871843798024232),(1418,31133049948863736691679246),(1419,85222285721734),(1420,972895731106144394),(1421,37783101318056363772248104),(1422,1657393389933256808),(1423,1139547609688015048),(1424,12549775387),(1425,1139543762806513837),(1426,118211594018951),(1427,100957333674372041076719688),(1428,7584055384),(1429,7627077366491404415415201427030088),(1430,139103053611165),(1431,37480832969660159670714408),(1432,132503232192657),(1433,1441218405574606873),(1434,113652604392412726822567977),(1435,114852675792886373922201692),(1436,118761685827667),(1437,124829560836986353281097802),(1438,8929206035155875692742),(1439,1558361475721682970),(1440,222664862629960),(1441,132504104468625),(1443,12619077197077225750535),(1444,62476312257366017395436919340032163912),(1445,1139544311555875029),(1446,972895730301067417),(1448,183624683593798),(1449,15090940898555117887506),(1450,846853145309220565352855535686),(1451,131949986021408),(1452,1035937327380496551),(1453,869295894763405457),(1454,100957481266341228285886534),(1455,62871706699349633019265160),(1456,986406530055225478),(1457,61147003124512628533347499552801423432),(1458,118207567044679),(1459,1630361895557636173),(1460,198465338834984),(1462,9298276039463033086162),(1463,114852565094406983399596124),(1464,12550594707),(1465,120409074057373),(1466,9335147005764091469994),(1467,1040450275608019079),(1468,1396214294534086678),(1469,15532622434706970304559),(1470,129205166907531),(1471,118207768879242),(1472,63475173277808086433841299),(1473,8929215044004330766538),(1474,96718677800186443045756969),(1475,562985691509030944),(1476,76171477315285565692346578),(1477,9298276039463033012307),(1479,8633918497494803005611),(1481,129205167038618),(1482,1657393389933232205),(1483,8929264583050610270409),(1484,1666466566462398514),(1486,139104395952333),(1487,73148055835457595490033799),(1488,73148646153823890047664332),(1489,1094477526137757862),(1490,9335043363591919697976),(1491,12987377111140561559665),(1492,121510733349021),(1493,70376328232992),(1494,826975986097646090927729082438),(1495,136902150979737),(1496,9664208929),(1497,136902151168176),(1498,8929061901822569136274),(1499,136905572950073),(1500,11806749443478283223072),(1501,1585335794150318160),(1502,136903761952921),(1503,1121502421899804825),(1504,9187577528180095549472),(1505,9298280542513307295960),(1506,9298280542513911234761),(1507,1360166255524700202),(1508,139103993299117),(1509,136901614207129),(1510,1121523865061171353),(1511,96718788498638895130804256),(1512,1094495670428213395),(1513,11806479192865622065184),(1514,139104932823221),(1515,139103993299149),(1516,1089973926376145066),(1517,1090000867967975594),(1518,139104597450925),(1519,576524531696156754),(1520,4722888963655520280658),(1521,842273746773524627),(1523,136901614297260),(1524,65288746528717261354746001),(1525,13577348635934797389872),(1526,1103514961828012178),(1527,1062978719843696715),(1528,12618090917005437370455),(1529,4722884453457749278807),(1530,576524531696025650),(1531,1094503914618151085),(1532,1094498968963268755),(1533,9335174031210750632136),(1534,8892393620597372199057),(1535,130306826453197),(1536,9335174031209609765079),(1537,1396214294534086694),(1538,995415378779332754),(1539,1121529911972421813),(1540,76473745663681218024734920),(1542,819738705199775883),(1543,76473745663680668939780273),(1544,4787193425973211725244649044156556),(1545,139104597401773),(1546,6383280599317666234513),(1547,4169450597799847788561),(1548,986399382491603098),(1549,13651153627726985224245),(1550,64383048328715367900954771),(1552,995415378108162204),(1553,1842034374364004401),(1554,6368958884011645846577117779017768),(1555,1612398074985767010),(1556,193522167414857),(1558,2596403460633313356716507333279754),(1559,297140974715045566830726447156),(1560,106113610752145),(1561,63140926257734053179022696360545189960),(1562,8966176086144348250251),(1563,1094493471136735379),(1564,1121529913046376658),(1565,1094495119531794579),(1566,139104530170069),(1567,1085473623807041681),(1568,1080923291176861728),(1569,871585959133831136442225188896),(1570,13208332681419164295238),(1571,1089990971155439762),(1572,66526628151328),(1573,1121523315305160857),(1574,76473708765688922161709228),(1575,38690090848689112069111840),(1576,508963938671919136),(1578,12618090910408166268950),(1579,12618090910408166268998),(1580,1094477524124123270),(1581,136902151110825),(1582,9187568552321285021865),(1583,207996898847108949220239237138),(1584,289703359439220281805547921426),(1585,1139547609419415733),(1586,139104530170037),(1587,139104530301109),(1588,1950089428668301334),(1589,139104932954293),(1590,1139544862251368625),(1591,12953518129),(1592,1135041812513890484),(1593,995407130629849244),(1594,1612413472376422503),(1595,1139544861848199306),(1596,70376328331312),(1597,37783396502006285545832488),(1598,12765561280206010277917),(1599,32038674276311596202786826),(1600,102816082509963),(1601,1116992773347090489),(1602,68725651472416),(1603,1116961433171787801),(1604,114852675792881974466011165),(1605,1558304301117038618),(1606,1116992769119141913),(1607,869297544769151130),(1608,940940819941246109653683372112),(1609,34456378341592113233592347),(1610,11806479223652350337056),(1611,1747432393037717551),(1612,96718788228419618550841369),(1613,1819489987075645487),(1614,120409073991837),(1615,1711436585662898236),(1616,1094503917571219669),(1617,981904030141407378),(1618,12953452577),(1619,1630361895557619754),(1620,133603213615274),(1621,106115020095641),(1622,106114483224721),(1623,133603213394067),(1624,8117409653533988520083),(1625,990879889489027212),(1626,70427603630808318149271692),(1627,1121529913046163637),(1628,544971292731113504),(1629,12550750355),(1630,10470162465),(1631,13577871061738244931632),(1632,1950085030084952078),(1633,1053939631262097546),(1634,8966135548799832473746),(1635,114852675792886373519163437),(1637,1035946125889290374),(1638,8486488680432355401862),(1639,1094498968963571890),(1640,1094498968963571893),(1641,6125438744705404038538038238920710),(1642,73450582456316567458594962),(1643,1139539362880774282),(1644,599232499111764944048062873734),(1645,31131758528153741401669642),(1646,9335174031209542615196),(1647,1139544860774793372),(1648,13651113095330943262802),(1649,8855274904080005603375),(1650,111829918476942290041921591),(1651,164380478373928),(1652,576487143736950822),(1653,11437499272096421175334),(1654,132504104665261),(1655,128107534688406),(1656,599232499111764944048062873743),(1657,9335169523211398766746),(1659,13651396827605965365330),(1661,599229175598864247485581377675),(1662,1089992620221554834),(1663,11585118260682304167978),(1664,8634058074443668545626),(1665,8929205975224974860378),(1666,9335174031210079281335),(1667,1139544861915381928),(1668,9664061455),(1669,1540297599927115858),(1670,102816753819818),(1671,1116978479696125980),(1672,105560699969583),(1673,72544257076032714057302186),(1675,194068768497678),(1676,96718234826095207838384153),(1677,1504261105521393734),(1678,8966153565944704819334),(1679,968374537145409671),(1680,4169450600000012017696),(1681,1974499),(1682,435806883542358030672054009992),(1683,1139544862251368620),(1684,76473561182699992212930731),(1685,76473413397078220452782240),(1686,1121502421899878560),(1687,128651249983597),(1688,138548935262240),(1689,7969961829223346929810),(1690,96217066512527),(1691,6494042137350181625991),(1692,788223404620783751),(1693,130304208887976),(1694,139104060317896),(1695,9187577558973266985127),(1697,65289410570967669760229521),(1698,930969599633468174883711811655),(1699,576524531696156722),(1700,127557845844088),(1701,127555697582167),(1702,16913465473),(1703,1121502422369714342),(1704,35737819283481),(1705,1085497266528452713),(1706,136349643120727),(1707,10201538649),(1709,13208337187767973240879),(1710,73148498570859702062825606),(1711,1103483076057931942),(1712,4722929499351104151640),(1713,1049465171511795922),(1714,106115221545133),(1715,8929061902373466046630),(1716,8486475169636828758150),(1717,100615582834774),(1718,65289927187896921448718471),(1719,1044952773643403353),(1720,842269347921715334),(1721,111230510033570062058258480),(1723,106114953126033),(1724,65288783476248604570755208),(1725,75263159357832243644145800),(1726,106115020071065),(1727,106114214731921),(1728,136902150955161),(1729,35738087718941),(1730,1504258906229432337),(1731,9150454355355390812312),(1732,9298276039463032750258),(1733,73146875099735434166681735),(1734,136902151151776),(1735,500916914047723779003294908795611087503400),(1736,13208386729564038815782),(1738,594281947880267333963476230187),(1742,101167351849095),(1743,4612194984015327363104),(1744,1094498966211616915),(1746,1121530463808970936),(1747,1098979471732318311),(1748,9150675058121249792105),(1749,9150639029324163661929),(1751,9298249001915302977622),(1752,819740354534367366),(1753,995384038738034832),(1754,1121528811319910573),(1755,132504104591520),(1756,1053945129088696492),(1758,626472622245376595656147402902),(1759,968375087236792473),(1760,100615448084504),(1761,139104395952301),(1762,106113677795356),(1763,842273747646120104),(1764,1135041812513841332),(1765,9298249016208954138736),(1766,136902151102633),(1767,15680277460337686274096),(1768,113643749955257346237980728),(1769,1099011914909573335),(1770,1094495120471548039),(1771,990912328102273181),(1772,515037464498629473723766415502),(1773,7121285486199533084817),(1774,1094477526137757831),(1777,788210208870621322),(1779,995413729243398294),(1781,626472622319213125292392915116),(1782,1139547609755197624),(1783,9298262511619103187123),(1784,118209782145048),(1785,76473708765688922161709233),(1786,131951059410991),(1787,120410617364555),(1788,968375087236792467),(1789,8486484144393913065499),(1790,1892458),(1791,9298280542513306992820),(1792,11437499272096421175318),(1793,1094495120404078731),(1794,102816082665619),(1795,101716906573991),(1796,1139547611231748280),(1797,8486484121854260568154),(1798,66526359715872),(1799,9335174030111037399213),(1800,1974318),(1801,106114751733806),(1802,1892398),(1803,85768014356507),(1804,1585333595462565913),(1805,1630433370859986986),(1807,1094495120403939478),(1808,1094502817254269129),(1809,1094495120404390089),(1810,28455182449),(1811,1139544311555645621),(1812,96718788444595699669393440),(1813,11437247068317056942099),(1814,1121498024188764299),(1815,109412398870107956040917039),(1816,842273747645841542),(1817,106114617442449),(1819,1099011913835569335),(1820,972895731106341011),(1821,124806113878154),(1822,563012083009323025),(1824,720662262377971805),(1825,1657391190910009447),(1826,222659493994568),(1827,2535600817311252333751843924017170),(1828,1679904787778666545),(1829,76169189527148974479720480),(1830,747805852612901954708832616486),(1831,98967926202513),(1832,224308761436232),(1833,106115154428032),(1834,297140974715081595626671513649),(1835,6863017558368784269427),(1837,37783396502000237560561704),(1838,15053088161831360036940),(1840,842259452384067718),(1841,5903665253400882323595),(1842,102816619405459),(1843,1914089222441812010),(1844,12987070839973459787793),(1845,70376328200224),(1846,316950131222090942203143323680),(1847,15053083660431359901748),(1848,70374918455313),(1849,106114617417881),(1850,792729753094307879),(1851,576529477149130781),(1852,1135024762164027481),(1853,1121529912375124149),(1854,58337496888945382551404692),(1855,34155253821948813988233265),(1856,1837535174393954376),(1857,1558295504352665629),(1858,921139219441970303187357696050),(1859,139104933011676),(1860,4722884429816101527578),(1861,14314948153214964662301),(1862,544997683425968157),(1863,13872496542763753201720),(1864,995398333932773533),(1865,576510785451458589),(1866,4612194960923368480800),(1867,891425031574052344718489354278),(1868,11437526291494759424041),(1870,1121502421631434912),(1872,61479310120983581885907971940762877992),(1873,11142099159290017587238),(1874,950361788171845811),(1875,1089998668676251814),(1876,37782363281649782474809391),(1877,72845455256526777952116878),(1878,4612203994514123972650),(1879,1585335795895197728),(1880,139104060121269),(1881,38690090848684714022535200),(1883,1139547611231355037),(1885,7627107077052457967525339045756980),(1886,13429788193594314154028),(1887,508942496047685664),(1888,193528878473248),(1889,4722911480553876881456),(1890,1121523314298642585),(1891,576519582752784426),(1892,4722884455657577725994),(1893,7261399777570449922909246547361830),(1894,1103514962096447634),(1895,5132066197919072479645585781776598),(1896,65288746582760457151651976),(1897,869293695404605585),(1898,9298262516566905512115),(1899,4722659247634904252433),(1900,83568722632727),(1901,76473745663672971553325268),(1902,9335174031209408135340),(1903,1139543211104600221),(1904,7342858745815951074801200878968848),(1905,101717107900569),(1906,38689869460746877603864623),(1909,1080943083996807200),(1910,6490985146439458115534816635379744),(1911,9150404786065225777184),(1912,56524071293056340049674378),(1913,824242854582960266),(1914,576529478961553490),(1916,134702188167317),(1917,981870491076804751),(1918,1121524414548639913),(1919,15089729419808250069021),(1920,1612380482799722583),(1921,806214706070511642),(1922,4722848400468722704410),(1924,6937420966373134871370592548429897),(1925,4722848401019082498074),(1926,53175245572228331539964286925090848782),(1927,1121528813870317752),(1928,626471110977417097231623184558),(1929,102815948292235),(1931,8117346603139205382289),(1932,119857237680263),(1933,842273747176325274),(1934,4612104892779514535976),(1935,119859250946183),(1936,9187564034979037544632),(1937,66196547657538609962229900),(1938,55617266144289887205113992),(1940,8117382631936224346265),(1941,9187564034427402395801),(1942,1139547611231772845),(1943,1094492919233421465),(1944,4464621008333423632416),(1945,626464459819058608748285313172),(1946,62870046285209169762017416),(1947,623997043402050974995499638963),(1948,66800826302568819349110920),(1950,100615582834826),(1951,126447528566823),(1952,11438017184404234190895),(1953,2139948428184824922118),(1954,1121529912375025817),(1955,13356582241024900415530),(1956,13872496536164938293303),(1957,133603213615258),(1958,886437612163515885524823236655),(1959,4888602995389537308849468972605580),(1960,65289853400915678606860438),(1961,70374583246880),(1962,111829881506892948957519927),(1963,1135035763588415581),(1964,707145415577936006),(1965,1121529913448792245),(1966,284752506234715910802440798214),(1967,7121240442505469853848),(1968,1558374120105402394),(1969,108203104088588605979025455),(1970,1966209),(1971,846821717517667809981486530647),(1972,93698613726899766747914287),(1973,2064513),(1974,106114684649625),(1975,576527280542244920),(1976,132504104632480),(1977,1085473625484820633),(1979,7626800101776696917023053826572344),(1980,1139544862251368629),(1981,15975961310911032246286),(1982,950329897300754523),(1983,1121502421430018193),(1984,16913399937),(1986,106114416091289),(1987,1080963428250927248),(1989,13577938607485915627568),(1990,106115221364881),(1992,623994322211679260863409545230),(1993,1966161),(1994,14631010397),(1996,1139544312495554741),(1998,1080969473886650401),(1999,10201079841),(2005,106114483200145),(2006,1116994972370542650),(2007,1139547609419407541),(2010,9298140883638878404640),(2013,1135024764043100249),(2014,869295894964707473),(2015,106394622792095409355063328),(2016,10201727009),(2017,1085473625350676640),(2018,981863889644150799),(2019,7707939646129764596837884078243900),(2020,54407565547911714012545164),(2021,132504104444049),(2022,16106881112),(2024,76473745663680668939780263),(2026,8965959893569615552647),(2029,8523418197380820164758),(2030,1117012018358452376),(2032,9298212957725321977899),(2034,599232500034174211926862971030),(2036,76171477310785256679997496),(2037,4722911480553876947000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570702,get4 s2570702 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570702 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e266d487891169 0x3ddc6118e5116dd 0x9cc6df82e106ea 0x12c421f87890c52) (w 0x325446989af01be 0x1cb426584bf0972 0x23843eb87cb0f62 0x14ca3c4ca710f7e)) (q (w 0x230c73c88b901be 0x17f446787891162 0x1ec426384b9029e 0x1efc47087d70f96) (w 0x14ce3f2879114e2 0x2c6a3c4c64b11a5 0x2cd434c8f77055a 0x131c3c481cd0d2a))) (q (q (w 0x1f5c3e587b10996 0x131c467884f11c2 0x1f2c3d8853d0a72 0x14cc2fe88e10fae) (w 0x10fc5f04533829e 0x17f406f84b11166 0x22ac6e588bb103e 0x17b425c88330a66)) (q (w 0x4b41a145338396 0x20fc0b780091046 0x4b409a8fb48bdb 0x35ac25f80090686) (w 0x8d44ca86f90bda 0x8d60e5814f0a66 0xbe41798d8f122d 0x1cb44848ebf0ce2)))) (q (q (q (w 0x132c26388e10f62 0x37c4c245ed848e 0xd2c43c47898196 0x20ce337864106e2) (w 0x22d616f80b31769 0x22ee4418d611119 0x2114467c57f18f1 0x53c45d88d3848e)) (q (w 0x6fc6e748bb9072 0xbfc7f58e250b92 0xbfe441888d110a 0x21147f5836d119d) (w 0x22ec2fe82ff1cd6 0x53c0e580eb057e 0x22ee0978c1885ff 0x1b0217fc2ff1091))) (q (q (w 0x13c438881990242 0x1e4c3b98b951316 0xfc285890d1332 0x24440857f1c4a) (w 0x233e441888d10da 0x91c29e8ec31089 0x131c41c88cf0bda 0xe4421f8c370996)) (q (w 0x37c2588463096a 0xbfc25c84bf1082 0x53c0e582350a66 0x220477a88848bdb) (w 0x308c5dc48cf911a 0x2e540c6874505ba 0x261664a857f1316 0x22a41a5850b13e1))))) (q (q (q (q (w 0x211a4d7c873113a 0x15fc4c2853d0e46 0x1ec43eb8791135e 0x131c47087e50e5a) (w 0x12e425a83910996 0x261625f884101be 0x24343ab84291a35 0x233c4c288b9114e)) (q (w 0xe4421f85ed0bfa 0x37c2588463096a 0xbfc25c84bf1082 0x53c0e582350a66) (w 0xfc40c889508bdb 0x1a6c2b38747041a 0x1e44335866f0c96 0x1f94581872d0fae))) (q (q (w 0x131c41c8a4b11c2 0x21dc1a588ab0996 0x16a42b148cf8a16 0x1f5c3c8866b0d36) (w 0x292c47087e51606 0x142c46785fd1166 0x22ac43b88a10696 0xe442f68887117e)) (q (w 0x12c425a843f08c6 0x12e425f884101be 0x72c11a853305fe 0x399400441cb829e) (w 0x7cc78d42359386 0x53c41f42ff867e 0x212c3f488408a67 0x1fa6718833c8bdb)))) (q (q (q (w 0x140421f85051541 0x2cb478b48cf8a06 0x26be1238eb2930b 0x234c41f49bd8852) (w 0x57a469c14f1072 0x42a4e3c039165a 0x2d8a4eec0bd02ee 0x13c429b860d0b52)) (q (w 0x132c263857f09ea 0x2806258884093e7 0x39ac509c4b9097e 0x285600480a90162) (w 0x288653781b10119 0x2122520c4a11081 0x143452f48d391a6 0x2faa414c88f1052))) (q (q (w 0x308c36887df041e 0xbe417984810e8a 0x23843d88feb152a 0xac47248eba94df) (w 0xb8433a837106ea 0x6345da82dd0c36 0x2114550c57f1316 0x21046f884b50722)) (q (w 0x39ac25c84bf099e 0x23843e5872d000e 0x20fc34687e50f22 0x234c0e58c81029e) (w 0x1f2c3c88aa09547 0x2a8647087e50e5a 0x4b44138e8d1101 0x10c45374ad1826a)))))) (q (q (q (q (q (w 0x29be7068a45085e 0x17f45148d03113d 0x262c54f818d13e6 0x12c425a843f0722) (w 0x12fc2678dc11052 0x1dcc3c88a6f0972 0x24343f2877b0f62 0x3a3444e482991c2)) (q (w 0x4d45688829105a 0x45c346814f025a 0x12d41c88aa09053 0x12fc26788411b82) (w 0x20fc4228a6f0972 0x23a4f9c14f000e 0x27ca537c3ab124e 0x234c0e5868d1052))) (q (q (w 0x202c45a48299546 0x38461b8a13096a 0x39ac25c84bf1082 0x202e3f287910012) (w 0x1ffa4f9c17702b5 0x62c4168251182a 0xb841828e8306ea 0x37e444e872d0ee6)) (q (w 0x1194470890d0342 0x22d421f80a70166 0x210406f8c371426 0x39ac25c84bf119a) (w 0x202c441800910e6 0x20a4469814f0fd2 0x25ca053c829142a 0x398c4b94235846a)))) (q (q (q (w 0x202e15182b502ce 0xb522f6c4bf0bd9 0x149c27f48299e02 0x12842f6843f142b) (w 0x2b9440588290196 0x2a8642084bf12e6 0x152c29f8b6716c5 0x11ec5a48635085e)) (q (w 0x1e242508397087e 0x18fc25f857f0196 0x328c7a843978c36 0xb723c4c6350fb6) (w 0x1a3455083971e02 0x1f2c3d8877b1296 0x1e84486876711c2 0x15fc3f2879114e2))) (q (q (w 0x12fc54a8feb05c2 0x2d947f54aa19082 0xb640c682e10ace 0x1e442bf880b176a) (w 0x26140c54aa38fca 0xe4425a898589b2 0x59c0c681a10ace 0x252c06f897315ca)) (q (w 0x184c11d8a6e95a3 0x3fac25c853d096a 0x3cbc56882dd05c2 0x1e4455080df1546) (w 0x15fc47087e50f62 0x18403e894b046a 0x21140b38ae512e6 0x271c4ee42358012))))) (q (q (q (q (w 0x210425f8feb05c2 0x2b4416e4a6f817a 0x1f764a580d70fba 0x12e45098c371169) (w 0xb841828feb15a2 0x1f943c88a6f0fba 0x35c4b98ae50afe 0x21140a781671296)) (q (w 0x53c11a80070fd2 0x8d605388d30396 0x17b23eec12d12e5 0x252c34680cb072e) (w 0x23843e587b10ef6 0x29c43d0890d0ece 0xe5e42084bf152a 0xa8c15a8f3302c9))) (q (q (w 0x252c00381671052 0x1e222f6c84112e6 0xe5c2f682dd18ea 0x3fac54a82e10c7e) (w 0x1c0b38841097e 0x1e442bf89731296 0x1f2444043978fca 0x1c9441e45ed910a)) (q (w 0x17f421f85ed06d2 0x6342b38391096e 0xb846df82dd04e6 0x159a2f6c94b01be) (w 0x184c1c8823b1cea 0x3fac25c853d096a 0x1e441cb80df0bda 0x24343f287b10ee6)))) (q (q (q (w 0x21144a5857f11c2 0x1643ee8973025e 0xe5e08b804d00a6 0x3faa2f6ce6112e5) (w 0x2c4509884511e6 0xe5c00480af0152 0x234c0e5814f046a 0xd1c48f40a7814e)) (q (w 0xbec5998c9911e2 0x21220e5c8e10e5a 0x332a053c84d014e 0xa6c5fc4235967e) (w 0x1e2625f8bf2872f 0x13c24ac49502c5 0x1e2442546638cc6 0x1e2642288431082))) (q (q (w 0x120c6b447dd95fa 0x263a414c4710716 0x203406f88990bea 0x1e443e084b9099e) (w 0x211405387e5148a 0x61c33148b59096 0x208c17f833f0d46 0x22d4282850d0eca)) (q (w 0x198e57e87dd1086 0x189c22883f518bd 0x36bc1ac8b091502 0x1f045388fc71cf2) (w 0x225c47087d70fca 0x234e6ae84b48fbb 0x225626788951025 0x2244449854d0fb9))))))) (q (q (q (q (q (q (w 0x2af425f84c70996 0x223eec82b148a 0x198c3f448939376 0x2224521888c8cc7) (w 0xdd4105837094df 0x1cb428488c313ce 0x29143a688f111ca 0x1faa4f3ca6f11c2)) (q (w 0x325433982f90b0a 0x1f9446b86411486 0x29ca537c8e10e5a 0x16cc597820f09d6) (w 0xbcc17c854d0e5e 0x279c7ab888d1162 0x1e8443e8fe11186 0x2914284874d14e2))) (q (q (w 0x20340e5883c93cf 0x141c06f81cb907e 0x284a550ca450a12 0x12e42678df111a6) (w 0x20a64148cca91a7 0x2fc44254aa39be2 0x2114486876715a3 0x211256dc841097e)) (q (w 0x142428380df0396 0x1c0e5c829148a 0x2b6c00388d315b6 0x213a469c14f0cc6) (w 0x2d1c52a4adb8e9a 0x128c25083af09d2 0x3b843524a559082 0x2d22584c913048a)))) (q (q (q (w 0xd1c1a28f53123e 0x1d343f288d70796 0x12fc52285090a0e 0x9cc41e883f108e) (w 0x155c30d800715be 0x26a259fc8391082 0x3d4c1ea8b470242 0x79456f8273150e)) (q (w 0x1c59f88731152 0x1d9c3ab8557007e 0x29142848507121a 0x2cfe41c8841097e) (w 0x79454384eb1e8d 0x53c59f44eb8a0a 0x1cae39586a2967f 0x2a845a2ca171996))) (q (q (w 0x2914282874d10fa 0x13ac4234b49829e 0x2a8450b827309d7 0x1d345228b49109e) (w 0x198c41c8a710f42 0x14dc68d4aa1829e 0x1d5c43a8b498faa 0x1f544234b4f921a)) (q (w 0x2d9236bc6d716cb 0xe445a786d709d6 0x285c25a843f04e6 0x12e42678df11426) (w 0x29c43d088d3167e 0x2112275c6631072 0x234c59f84eb1542 0x1d5c5a444eb8cc6))))) (q (q (q (q (w 0x12e425a8391121a 0x29c2fc84ea8daf 0x234e2fa80a689d7 0xebc63044eb89d6) (w 0x112c62b862b17be 0x1f943e0890d0ece 0x2cfe5278cca9543 0x2a844208b4981c2)) (q (w 0x150c2a385070a12 0x254470877b057e 0x2a8643988750a9a 0x133c4028df11131) (w 0x1f043c88aa10972 0x21d42a680090fca 0x2102402c87910e6 0x2266486876715a2))) (q (q (w 0x1c44360812307b5 0x315462b8015075e 0x22b44c388a9012a 0x1d9c42088990012) (w 0x13ac402890d0ee6 0x150c28485070a8e 0xf6e33188e10ef6 0x13ac1ed8b490011)) (q (w 0x12d47f28a1287b7 0x12fc26788411be2 0xf6e33183db0972 0x2414d8a4f0c79) (w 0x17d427583db0aae 0x17e405343db814e 0x16ba1edc3db09d7 0x14140f2854d13c2)))) (q (q (q (w 0x29c4522889f0f42 0x227453788a70bea 0x384425f88a310e2 0x29c0a788811082) (w 0x29d42658ea88cc7 0xd2c5378b87192a 0x20a2402c8e10e5a 0xf6c421489981be)) (q (w 0x1fac3a08f0887b7 0x144c64a82411936 0x12fc4748a45170e 0x24343b388e10e5a) (w 0x1cbc1b385608fd7 0x18fc2e38f6f0ce6 0x1f2c25f86a30d4a 0x79453887a111c2))) (q (q (w 0xbe411e8c9286cf 0x1f7c1e5833305e6 0x227c0f283671592 0x14143f588a70bea) (w 0x21c43558a450db2 0x210470884bf0c36 0xcce44e8881057e 0x326c3378e450d31)) (q (w 0xd2c5c38c9506e2 0x132c47087d70e5a 0x1740038cfa86cf 0x22b664087e88ac3) (w 0x224444b8a6f1135 0x158419f48918942 0x141445a45618fd2 0x158419f805d0a02)))))) (q (q (q (q (q (w 0xf6c2b0889307b6 0x15ac44247e9915a 0x17d428287c10f42 0x222452287e514e2) (w 0x2d84420489b9106 0x157c442849f07ca 0x140421f8bdf0a9a 0x2914339850509fe)) (q (w 0x1d9c47087cb0c82 0x22244468895121a 0x157e44187e50f82 0x1d9c44880cb19b1) (w 0x224621f8839121a 0x2ccc4728693109d 0x23843968a4505f6 0x205c402881c912b))) (q (q (w 0x37c44a88111042 0x157c003889119b2 0x53c3f4883907b6 0x3f8476488b89023) (w 0x3254754489194de 0x225643988b117a6 0x224443c87eb1185 0x210424f83af112a)) (q (w 0x1d9c39688e9148a 0x20445b088e1121a 0x13fc280843f079e 0x20e42738a450a0a) (w 0xf6c0a787e90abe 0xebc1cc88948fd7 0x141427f843f093e 0x2914474872d0ece)))) (q (q (q (w 0x20e442088e1121a 0x140423287b89023 0x1fac4088a6d09fe 0x53c1ed87e90abe) (w 0x21e467088748f73 0x20cc34c834b10e6 0x12d43358c268fd7 0x20842a680df17be)) (q (w 0x1fac45888c31172 0x140c280843f0a0a 0x23843eb872d0972 0x20463f287c10f22) (w 0x18942a6880510e9 0xd9e1b388788c4b 0x1fac1b386251129 0x1f5c39684cb1066))) (q (q (w 0x18963f287c111c2 0x230c7f089df1171 0xd2c7d647eb9162 0x284c28280df14ea) (w 0xd9c312843f09fe 0x1e8440883cf0fd6 0x12fc42084cf14e2 0x157c41c87b90bea)) (q (w 0x53c05383db0fd2 0x20621b3c0a70bf2 0x157e40b881d0ad6 0x1ee606580df1481) (w 0x157c3dc8a4f19b1 0x13fc5d2843f05f6 0xf6c44d8a450a0a 0x1f943e0890d0ece))))) (q (q (q (q (w 0xd9c2fa8a710f42 0xd9e0a787e9014e 0x12e44828df119b1 0x133c6f88a128abf) (w 0x21023dcc4bf1082 0xd9c25f84cf0abe 0x29c2fc83db0fd2 0xd0e1a1800886cf)) (q (w 0x21041cc8895161d 0x1cb43b3849f075e 0x23844868a4511d2 0x13ac41c8841097e) (w 0x10fc23484630686 0xf6c1b3814f09fe 0x118c6f884b08687 0x12e425f84cf1082))) (q (q (w 0xf6c1b384eb948a 0xb621a1c3430a0a 0x2e9417084ff0e56 0x1d9c42084a10196) (w 0x13fc21f8463121a 0x13fc2318841097e 0xd0e1ed83670686 0xd9c1a1850509d5)) (q (w 0x1ee4522434387b6 0x3ed21b3c12d1056 0x225a1edc0090252 0x251c43f888f0fba) (w 0xafc44983db097e 0xf6e1948343029e 0xd9c41588b508e5 0xd0c1ed8007025a)))) (q (q (q (w 0x228c53788a686cf 0xf6e4f38881113a 0x1ee442080b11545 0x20e41ed84bf099e) (w 0x29c301814f06ce 0xd9e05385f90686 0x12fc2678aa31081 0x11ce09a800887b7)) (q (w 0x146c41344eb8266 0x29dc417455f911a 0x262453981e51fc2 0x38447258a450abe) (w 0x1fa608b812f0fbb 0x1fa4004812b0fb9 0x209a3eec4eb022e 0x21b4446888515ee))) (q (q (w 0x3f844c48a728fd7 0x38443f5862510fa 0x45c6e08a13087e 0x4bc0a784bf099e) (w 0x12fc42089050012 0xd9c27587dd0972 0x17d41a180a7029e 0x3e545224367814e)) (q (w 0xd0c004812d0c4b 0x1f7409486248fbb 0x1f761ed86258686 0x1f7405480b11401) (w 0x189425f84b90686 0x3d9a275c34309d6 0x1896425844b0f92 0xd0c08b88410cc6)))))))) (q (q (q (q (q (q (q (w 0x13ac48687730ece 0x13ac0a781ca8cc7 0x72e1ed86631086 0x18921edc5f9142d) (w 0x210c48687730ece 0x2a40588a13022e 0x332c42083430396 0xd0c0e580a90162)) (q (w 0x1a8a0e5c0a70bea 0x2e745d083d7090e 0x72c0538a450a0a 0xbec5d2462586ce) (w 0x3364331cdc1107e 0x1f262fc8497029e 0x14143e480af14f5 0x17e42758343148a))) (q (q (w 0xd9e05383670c4a 0x24142fc8dc119b1 0x12e425f84cf1082 0x72c27580a706ce) (w 0x241a0e5c0a70bea 0x2c4004836780b2 0x155c0e58343147e 0xbd4584884689d7)) (q (w 0x180c16e8a211a12 0x20fc5d282e11072 0x1340298a550196 0x1d344278009007e) (w 0x1c343b1811709e6 0x24e453887a10d56 0x141447484210fce 0x12fc3f28333148a)))) (q (q (q (w 0x23cc7b742f59082 0x2a4058863b0c7e 0x21042ab82f5015e 0xd0c053814f0bf2) (w 0x2d1217ac4eb0396 0x2b6c52285050cc6 0xbd40a784971086 0x10fc36b88468667)) (q (w 0x210c17a87b91be2 0x29c2fc8333099e 0xcce0578da085eb 0x11ce17a84730685) (w 0x13ae25f87e90011 0x1284065872b07b5 0x2402d84fd087e 0x1f9452287630a0a))) (q (q (w 0xd0c17a84eb097e 0x11cc420814f014e 0x343c6c1881287b7 0x8ec52284cf1f5a) (w 0x3884711861901be 0x148c4ae869d1bce 0x4bc27e87330a0a 0x374c51f800900b6)) (q (w 0x29c0a783db08c6 0x72c2ab82f50666 0x332a0e5c8d30686 0x122c54442f58162) (w 0x26cc1a58b028687 0x212c41f884f107a 0x22644a543db9086 0xc14187898488e7))))) (q (q (q (q (w 0x37c4e389dd021a 0x11cc4dd83db017a 0x252c57289730f12 0xf6e0e58167029e) (w 0x13ae4b9812d0bd9 0x1e2406f82f508e5 0x72c0a783db1296 0xd1c1a28c2c85eb)) (q (w 0x2a1c1e5812106d6 0x211c56f81e504e6 0x20f42fa88430aae 0xfc0a78845107e) (w 0x8d6285823487b7 0x7941e585d10ed5 0x17d442344738696 0x484325847309e7))) (q (q (w 0xd2c11a8b030d36 0x1f5c30d8765109e 0x1dbc355870d11c2 0x8d6421803f14e2) (w 0x1a7c20c863f1a89 0x171c28285390a76 0xf544ec87d50b66 0x211c0f28ccb087e)) (q (w 0x29c43d088e10f96 0x17d442187e71272 0x37c41f883d046a 0x29c15f800907b6) (w 0x72c11ac8451296 0x342c42043db829e 0x2f405a843f08ce 0x1d8c1ed829b01ae)))) (q (q (q (w 0x25cc4228afd0fca 0x72c0a788391296 0x13ac11a43db85ea 0x42a11ac14f0396) (w 0x28c56782db0362 0x20e411a80af0152 0x53c17a83db1296 0x30620d8c1cb02ce)) (q (w 0x136446c823587c2 0x2fa4789818a85b7 0x37c50b828b05b6 0x252c57280090ac2) (w 0x285a16dc97302ce 0x187433b42f581be 0x664115856906da 0x128c24f86c5001a))) (q (q (w 0xf6e01f84bf0732 0x1c341ed82f51081 0x1aac3e587630f22 0x14cc42588e10fca) (w 0xafc00482db1016 0x21144a580eb15ca 0x53c0e581b11072 0xbd637c894a85b7)) (q (w 0x213c339844309e5 0x20e447087cb1366 0x211a1edc4bf107a 0x212c29385f50ad6) (w 0xf6c66688408887 0x29c43e087a10886 0x35c17a884b0fca 0x25cc4a580a705b6)))))) (q (q (q (q (q (w 0x53c0e581b1108a 0x149c1f28b8885b7 0x2a9217ac4ff0a06 0x10fc2318841097e) (w 0x59c0308f2305ea 0x21144b98ae51296 0xa6c06b8b8085eb 0xb6c17a800908d2)) (q (w 0x72c0d889731296 0x6c44b98943029e 0x329a0d8c1cb029e 0x17e40d841cb8a9a) (w 0x5b43fc41b1814e 0x3d720b6c175104e 0xa425a4175889e 0xb6e0028b9e8053))) (q (q (w 0xbd614d84670c79 0xf6e003813519f5 0x2e0a221c3e109f9 0xeaa1ffc38d07fe) (w 0x28ec57f43bf877e 0xf5a234c55b0012 0x3b6442044438886 0xd5603b835488e7)) (q (w 0x18da279c38d1601 0x14ce3438a371412 0x22fa2b5c9f510bd 0x12d22f6c6b50d5a) (w 0x22f230ec023003e 0x210a312c6ad0d5e 0x198e21f863b96ca 0x27c2362cbab1141)))) (q (q (q (w 0x1f5c2d88c8b065a 0x243447087a30ee6 0xf542e486af1c4a 0xd2c3ec8848865b) (w 0x2bc236bc847107e 0xe2c29646f99e06 0x345c2a2472b8712 0x2a22399c42b00ee)) (q (w 0x1dae2fb86638cc6 0x1152384c1970e11 0x1daa2e7cc290b9e 0x1a6a3b5c72b0a0a) (w 0x24d409086490b9e 0x18ec37c8b0312c2 0x211c30d8a71121a 0x1be62a58b6c8b9f))) (q (q (w 0x155c31d8a331715 0x1f2628285f70f13 0x3f023b5c6b10ed5 0x1f661bf837d15de) (w 0x29e23b5c5f50ed5 0x32d23eec0050156 0x9b40bd8619177e 0x1fa620584090806)) (q (w 0x2b5434387dd1251 0x1f7624284910c72 0x211a3b5c76b109d 0x1dac2828849065a) (w 0x201621f86de8fd7 0x1c8a196c32d1091 0x10a459481cd0cd6 0x2284452889f1017))))) (q (q (q (q (w 0x189428287eb1023 0x1dac42448178ed6 0x20861a5883e903b 0x262a413cc2918f5) (w 0x2e1441f419b8336 0x1a6c34c8849104e 0x29c44b086ab0e6e 0x2cd2413c90d126a)) (q (w 0x26742638b1b0d22 0x15fc2148b291852 0xd2c1a788871106 0x24d43d887cb104e) (w 0x2134312890d11c2 0x205c3b585050bf6 0xa7e233829e904f 0x131c1e8839d0335))) (q (q (w 0x211441d8d611852 0x13c427781211092 0x14140a78a89087e 0x29c43b7872b104e) (w 0x1f943c8890d126a 0x1dac31288170bf6 0x205e1ce83d08337 0x66e421819b1099)) (q (w 0x1a623f5c5fb0fd5 0x1cac505863f1042 0x14143f58a7112c2 0x36fa413c19b0ed6) (w 0x1acc44348338626 0x1dac41388798d5e 0x1a0c2b68634904f 0x224e69788489123)))) (q (q (q (w 0x18d431b8317053d 0x89a14fcad50d0e 0x1e4420b85670c0e 0x292c0cb87090e1a) (w 0x20ec35587e51502 0x20e442288490192 0x18ec2e281db0bfa 0x18fc544843f0c5a)) (q (w 0x283469648959416 0x59c55e4897863a 0xff444a48998a0a 0x1cac3ee838f0812) (w 0x1dac19485050fd6 0x20720cdc19b104e 0x12b20cdc19b0d5e 0x66c421476b9122))) (q (q (w 0x1f7630e8aae8337 0x23120cdc19b109d 0xd2c2e745ed8bda 0x1b5a2e7c83f109a) (w 0x28ac25c85050bee 0x173a36bc19b0bf6 0x173e24b88431456 0x17d44228d611091)) (q (w 0x173c25c8a2b109a 0x173e36b819b0a0a 0x291236bcb291f39 0x173c26d87eb9296) (w 0x66c25c85051456 0x207612b8d2c8b9f 0x22ca3e4c6b10f91 0x1f24196cb29065a))))))) (q (q (q (q (q (q (w 0x210c282819b0972 0x209e2e489d88f93 0x14143f48fc11489 0x14c425c8505065a) (w 0x136c358848b0a5a 0x173c0cd87c91086 0x12e42fa8fcc865b 0x66e196819b0a0a)) (q (w 0x62c181c31b0605 0x173e1ea876c865b 0x213a3e4cf7d1575 0x385c7b0419b8336) (w 0x1dbc44dc843112b 0x22d628288a394e2 0x2256538876f1129 0x230e4be89ef110d))) (q (q (w 0x2062469c3a51461 0x1f5449a88b714d2 0x25e444a48f3921a 0x14bc1c48662920b) (w 0x14142fb85571696 0x1b12494c9790336 0x14144948973120a 0x2ac31e46c592f2)) (q (w 0x2132482c4b1198a 0x18ec21f89050f72 0x141452285f70aae 0x24123dcc9790652) (w 0x24a621f84b101be 0x252c2fb85570c76 0x1ee44bc83290a0a 0x37c2ab89048f73)))) (q (q (q (w 0x18ec21f84b10dbe 0xca448689351f7e 0x66c294852b0a0a 0x1b7c21f8b6492fb) (w 0x14a429589790a0a 0x18ec494894a930b 0x25f44c285570652 0x1b144bc819b0a0a)) (q (w 0x432362c8430f72 0x30823dcc0bd01b2 0x17d47c949298712 0x1b144bc8505157a) (w 0x26742ec861292fb 0x10a4594857f098e 0x20d4418882d1852 0x1dec3d8877318fa))) (q (q (w 0xdba2ecc8e1121a 0x18fc3504985848e 0x184c2e3836d0cea 0x15fc3d887cb133a) (w 0x21344248f9311c2 0x17ec4bc883f108a 0x66c362897d0bea 0x211c46088488d8b)) (q (w 0x1a0c2c988431046 0x164e0cd86c50ca6 0x164c2ab8b4b19bd 0x25cc0cd86c50ca6) (w 0x18dc23387788b27 0x165467785571ac6 0x1bdc1948593165a 0x66c36286530d06))))) (q (q (q (q (w 0x1de62428cdc8b27 0x20fc424893710dd 0x3cb40c5497d85c2 0x16644be894b0632) (w 0x17ec6b18779165a 0x28dc37b85050b26 0x66c36286530d06 0x164e2428cde8633)) (q (w 0x53a362c8910965 0x79419a477992fe 0x13c43ba86d9108e 0x9cc21f88431c2e) (w 0x17dc2ab86370c6a 0xcd628285f91072 0xcd619a89931169 0x18d436fc6df0aad))) (q (q (w 0x18ea3bac38b0712 0x10fc282889192fe 0xcd40cd8b2d0eea 0x168c5638618866b) (w 0x2a242ba89048eeb 0x10fc44848b5895a 0xca428288b51123 0x1de418c48b59252)) (q (w 0x1b7c48248b5916a 0x196419485051122 0xcd40cd88b50a56 0x1b7e1318618866b) (w 0xcd618c87790669 0xfac42189930bb1 0x2a2421f84850a5e 0x14142fa89290bf6)))) (q (q (q (w 0x66c19a85a70d1a 0x212454f88448bb3 0x152c3f28791109a 0xca425689050722) (w 0xcd42fd85f51326 0x131c40b8566916b 0x484594857f032e 0x213442488451076)) (q (w 0x1dcc3c884ef09e2 0x210c4c9890d0fca 0xeb42fd88b5087e 0x14ac29485f5071e) (w 0x17f441c85050bb2 0x264a2ecc19b066a 0xcd42ec814f0bea 0x25fc451414f8632))) (q (q (w 0x225219ac5f50a0a 0x38cc7e045d99326 0x1214256481782ce 0x10242ca856d071e) (w 0x62c6098ab50aae 0x1a0c51b829f062e 0xc640a786530dee 0x29120a7c19b0652)) (q (w 0x53c4bc84b912e6 0x23643f5429f8a0a 0x25e429584b90a0a 0xa7e14f814f0336) (w 0x2ca4443816f1061 0x236436b4319948a 0xdd22b6c4b9148a 0x17a436f46d79906)))))) (q (q (q (q (q (w 0x1fae5a18cbc8dbf 0xcd628283350bb1 0x17660b38b431f81 0x25fc25c8505148a) (w 0x14ac46c829f029e 0x3f340a783350336 0xa7e0a784b90a0a 0x243449a8f930a7d)) (q (w 0x12e428285f51326 0xa7e421829f029e 0x66c329848b19bd 0x66c596814f053e) (w 0x53e0a7829f09ae 0x22320cdc2671a59 0xa7e4bb88c50d72 0xcd652c8299152d))) (q (q (w 0x1f543d0863f1571 0x7361ea8a71039a 0x265244ac14f1079 0x291a014ca290052) (w 0x2a4430c48a3822e 0x15d45b648b58b46 0x18942f64905895a 0x211c0e688488bdb)) (q (w 0xd9c09c4625909e 0x1ffc0cb87f48273 0x25f671c8d3292ef 0x1b1a4c3c9c318b1) (w 0x13bc645804100ea 0x1dec3a889490836 0x1fc41ea842b0a8a 0x251c4c34075908e)))) (q (q (q (w 0x261e51580748d8f 0x28a24ddc43f1559 0x39824e3c1ad01c6 0x27664838afd00b2) (w 0xfc20f800f0249 0x36400483910592 0x12c454584ad0196 0xfac72349df9296)) (q (w 0x277c25c88d911ca 0x10fc6458c29013e 0x1dbc3bd86d31272 0x23843f287e70faa) (w 0x20ec1ea82eb14e2 0x125c4278847109a 0x271c4ec409f9296 0x17dc14f878893bf))) (q (q (w 0x12e433147898a0a 0x141451589e7948a 0x198a4f7c5f70e56 0x14144f7894b09b6) (w 0x17dc3c48a2b0e56 0x155c51987c88cc7 0x21f443d86ad0bee 0x1e260a7850510ea)) (q (w 0x1dbc4ab890309e1 0x20e46848a710fce 0x10243ba823b04da 0x1cac6a6852d0806) (w 0x155c5198abb087e 0x17e428287890bee 0x3f0403a47898cc6 0x5042828f6b0f93))))) (q (q (q (q (w 0x28cc29687e91b02 0x1e240a785f70aae 0x25623c4c6630a62 0x1dd411d826d1f8a) (w 0x1cac29684030812 0x17e442a80ef10c2 0x17dc2ab889d1466 0x21c445388a50d5a)) (q (w 0x3be331814f0f12 0x1fa43fe81711ce1 0x155c519852d0d62 0x229c0778d810bee) (w 0x14c428286630f12 0x1a543dd8e5a81df 0x26643d187d70b9e 0x13bc1ae87711292))) (q (q (w 0x5c62e483d50db6 0x1ec43eb8c911639 0x17243d2879f126a 0x1be42e746638852) (w 0x21ec0b8843f0cc6 0x21d443e886d10ee 0x5c614f855d0a0a 0x5a331cae5130d)) (q (w 0x2dfc33181850422 0xcec09681511c76 0x102c0a08505067a 0x18cc25a852d0806) (w 0x1cac4828575090a 0x53c29880ef02e2 0x22140e68886802f 0x2912331c29f111a)))) (q (q (q (w 0x5c25c8663013e 0xa7c0a0861b0a0a 0x277c0a7853101de 0x53c29880ef02e2) (w 0x1be621488b2802f 0x198c04f8abd0faa 0x277c0a0829f0c36 0x5c5198abb087e)) (q (w 0x14c40a7850502e2 0xdac4fc401781de 0x1e7c49a87b114be 0x1d204fc4290f4a) (w 0x27c361407595ca 0x20e42e782470852 0x21d443e886d10ee 0xcfc0968918813f))) (q (q (w 0x346440c41718676 0x329c44288651166 0x1e1c3bd87370f3e 0x3f240ed81670a86) (w 0x28ac004812d067e 0x32ba14fc4b90a96 0x1be214fc29f0252 0x198e20f841d07aa)) (q (w 0x198e331893f0451 0x14144ec829f1071 0x134c20584db180e 0x5440458074853f) (w 0x28ac03ac1410a0a 0x211c2e788488d87 0x150c3bd879f109e 0x643618fc902ce))))))))) (q (q (q (q (q (q (q (q (w 0x141d38b25096e 0x134c464840b053e 0x301c57084b909b6 0x17fc2a5809f1456) (w 0x53c0778531002e 0x251c19e429f8a0a 0x6403a833c8d87 0x1be65158b770c3a)) (q (w 0x25243bd894b0a85 0xcf4515811709e2 0x1b0c37c84b909b6 0x18cc29684030816) (w 0x27c14f843f090a 0x14c400b85ff0a96 0x27e282814f01de 0x2cea14fc97d0679))) (q (q (w 0x34843d8817309b6 0x91c21485c913f2 0x21b443b883907aa 0x14ca0b9c87510fa) (w 0x312c69986c38c62 0xcfc48c81f30316 0x32dc4a38caf067a 0x1dc61238c508df3)) (q (w 0x1be628286f902e5 0x6403a86c30679 0x2a2c5bb861d01ba 0x102c2018a2b0df2) (w 0x5cc4ef850502e6 0x251c62c40198a0a 0x5ce25c8fcc80eb 0x28cc29680190a0a)))) (q (q (q (w 0x53c00b85ff013e 0x5e42180ef0a62 0x21d443e81cd10ed 0x7cc0c540198bda) (w 0x251c62c833f1346 0x27e1bf837d039e 0x8ec1338d090cc5 0x12b418d8391122a)) (q (w 0x20e419f81db053e 0x34241c88662839b 0x3e411d8267096e 0x5e418d815b122a) (w 0x18cc0e6848b09ca 0x20e419f81db067a 0x59c0bc88f2839b 0x28cc55d843f013e))) (q (q (w 0x13c2f68505039a 0x27644a38075067e 0x1d419f81f30316 0x1d64a3833d0526) (w 0x6204fc17b0f91 0x3bc39585ff00ea 0x14c400b8505029e 0x122c06e84e480eb)) (q (w 0x228a0e6ca8b096e 0x73421f85050bda 0xc9214fc72b074e 0xdfc647866382f2) (w 0x7fc14981850422 0xc14f833f067a 0x14140a78019138e 0x3bc00b85310bfe))))) (q (q (q (q (w 0x2044453401980ea 0x3bc28285ed0032 0x504282809e8033 0x3e046bb87c880eb) (w 0x1d41bf837d062e 0x36040a085051f02 0x5c00c884300eb 0x5e0778531029e)) (q (w 0x10fc2f685050c75 0x5c2ab8a331576 0xc6c48a401781de 0x21e4018888c8033) (w 0x2a243188a0a8063 0x3bc0188624813f 0x5441bf40318a0a 0x53c03a8030853f))) (q (q (w 0x210c00b80ef0a62 0x289a018c5fd002f 0x12141a1407585d6 0xd0e2fa801681df) (w 0x1f942f6c6d31e81 0x203c6468a8c8c4b 0x2792361cc830c4a 0x1b0c441885f0ad6)) (q (w 0x3d0a2b5c7e50da6 0x1b4c48782c50026 0x170455d40138fca 0x45c278833b087e) (w 0x4a361c505067a 0x55c08840138282 0xcc00982e11ada 0x7d4542818b16fe)))) (q (q (q (w 0x13c42e2804903f6 0x2a2421f863309de 0x9cc538876f0a0a 0x1a0442240138526) (w 0xbac59488bc82af 0x1b4c00984b902ae 0x20e4139856b0fca 0x29c43b786c30a0a)) (q (w 0x20fc0778d4d1076 0x3bc296840907fa 0x1cac44a8531029e 0xc41a180170bf6) (w 0x74255810a8027 0x18e40e684e51242 0x251c278843f1512 0xcf408b815102a6))) (q (q (w 0x3efa0a9c0ef0a0a 0x243449a8a2302ce 0x219c516886282af 0x98431287f510d2) (w 0xdfc170831b0316 0xa4c0ab817914a6 0x1dbc3d8815304e6 0x35342828a7111c2)) (q (w 0x17ec1a1872b1072 0x14c444a8013002e 0x170448340138062 0x17ec39580ef066a) (w 0x124471b4153802e 0x54c0094157890a 0x2352009c8950062 0x28ac544809f087e)))))) (q (q (q (q (q (w 0x22ac0cb88668063 0x14140b9803082a7 0x17ec44a80130bea 0x3f22018c0170e56) (w 0x13c408b837d063e 0x282c21f84670cae 0x12e43b781671512 0x10a45948a71157a)) (q (w 0x21f435885f510ee 0x102c298814f0a0a 0x1cac2fd80ef0a5a 0x53e00b80310026) (w 0x7d40a888970315 0x27c32b833b067a 0x17d40b985f51416 0x14c42828031029e))) (q (q (w 0x5c2fd872b0026 0x301c51b83228027 0x2ca200bc4850922 0x4c42140318972) (w 0x184c03a87b48027 0x2de204fc57f048e 0x379c31e871d0196 0x14143ea843f0d56)) (q (w 0x5ce4be863c829f 0x17dc4bc897316ad 0x131c4d441cd8a0a 0x150c03d80790132) (w 0x8ac48e82c90b0a 0x1c0c09e8075126a 0xdd439687310e6a 0x279a03ac2eb032e)))) (q (q (q (w 0x1414494897912e6 0x131c4a841cd839a 0xc8a19ac4cb0647 0xdc42a18c2906ae) (w 0x28e2191c7310efe 0x12d41d5801d0c3a 0xc6625c8318803b 0x1b4c16480cb003a)) (q (w 0x1c54120823d0646 0xbac0cb80750476 0x141445e88311156 0x24da00ec97907d6) (w 0x74426807585d6 0x1dc200ec9290a0a 0xc8e43188670afe 0x20e42fa801d10d2))) (q (q (w 0x141407785fd0a5e 0x25cc49481cd0bf6 0x15b459c401d907e 0x24dc45088b30faa) (w 0x2eac45e41cd85d6 0x14142fb81cd0687 0x2cb41d189790a56 0x17fc41c8013003a)) (q (w 0x17dc4de8866839b 0x17fc41c81cd10d2 0x53c42141cd92f2 0x14ac175840b908e) (w 0x12ae2ab801312f2 0x358c34e8b310c31 0x108425c88070c6a 0x2af45228733087e))))) (q (q (q (q (w 0x229445b83d50faa 0x14142fc88390956 0x155c713801d12f2 0x12ae44a8013039a) (w 0x1414296c8e71f7d 0x53c459453192f2 0x141417580751142 0x1b1c41c83430aae)) (q (w 0x1414255853111a6 0x225459689790a56 0x20ec0e68013003a 0x141403a8848829f) (w 0x20e42fd884d0646 0x14140a785f50bfa 0x18ec26c880480eb 0x14a429585051296))) (q (q (w 0x7403a8b2d12f2 0x155c20540758026 0xbac4bc852b00ea 0x4c00e884d1076) (w 0x21240cb809e803b 0x20e42fd88451f26 0x20ec00e85f50bfa 0x7641f8979109a)) (q (w 0x2f1a03ac9350a85 0x3c64004409f8e06 0x18c419d833d03ee 0x4241bf414f88ce) (w 0x2a24272896706f6 0x3bc7138cdf029e 0x225400e85ff1436 0x31b46c341098026)))) (q (q (q (w 0x264c296414f9a4e 0x102456e8774839b 0x1804713852f0806 0xc8e009855701de) (w 0x196c51181670399 0x264c5ab41cd829e 0x59c6188cbc8687 0xc8c2fb81cd0686)) (q (w 0x225400e85050212 0x2dd2084c9290026 0x25a20e6c5c10b6a 0x1c2a191c4670c62) (w 0x59c684822900ea 0xdec1be823b04ce 0x2a2425c84e512aa 0x76c0fa818b0646))) (q (q (w 0x337c20483fd0b8a 0x2d2c49489930a5e 0x17d441c81cd1c4e 0x141408485fb0bfa) (w 0x1d6009801d112a 0x3941e387cf0af5 0x18bc3188dbd12fa 0x288c0a88caf067a)) (q (w 0x17dc1d1814f0cb6 0x255410881708213 0x5e452988d306fe 0x426596852b0212) (w 0x5c62ab889102e5 0x5c425c897f1489 0x155c7138a2302ce 0x7444a80750212))))))) (q (q (q (q (q (q (w 0x2512084c5050026 0x234c1bf89550422 0x18d20b8c17914a6 0x5440bd8cf3010a) (w 0x264c7138a2302ce 0x17f42fa81cd1072 0x2cb40b881090bf6 0x225400e80750a56)) (q (w 0x52c423401d8026 0x21621c808c80eb 0x5a084c1cf181d 0x194c44a8cdf0916) (w 0x337a00bc013003a 0x4c00e865301de 0x164c3b5414b9252 0x194c00b84db0296))) (q (q (w 0x39200bc013003a 0x282c24286c51e32 0xcfc65d892919be 0x28dc18b831f1a76) (w 0x1a8420484d30dee 0x194c44a80170cfa 0x56a00bc013003a 0x3dc07d8009025a)) (q (w 0x14cc14e8cef11a6 0x349c2ab821912e2 0x1a0c2ca85991d6e 0x62a07dc65309a6) (w 0x274c2f185bb1a1a 0x14ac75b8a3501f6 0xcfa07dcb2d0ca6 0x341c69d8c6d053e)))) (q (q (q (w 0x1a0c2cc80fb062e 0x2cb42698eb7146a 0x194c00b852b156a 0x5e0098895003a) (w 0x348c17a813915f9 0x3ee1b38afc803b 0x52e4e381398012 0x4e20b8c017112a)) (q (w 0xa640b886011a3e 0x7600b8895003a 0xbd423485751995 0x1c246846701ae) (w 0x7600b801d000a 0xe3c0ff88d3064d 0x241c07d8d1f1bba 0x55c00e852b13b2))) (q (q (w 0x5c00988950532 0xa407180a6803b 0x62a09cc8c309ca 0x4e47978dbf061e) (w 0xa6449485fb0bfa 0x742fa8bf702ae 0x212209cc017112a 0x2b9438a88451012)) (q (w 0x6c01084b90112 0x20e4514802904de 0x5440aa80e31bba 0x17f44ef8afd13b2) (w 0x22545fb85f50272 0x12ca00dc017003a 0xc2c2ab857909ca 0xc2407082f517c6))))) (q (q (q (q (w 0x337c49489690646 0x249200ec1570532 0x7474882cd1f86 0x225414c80130036) (w 0x17ec788401d802e 0xa6419d81f90bea 0x4c00d8895003a 0x119c0a5401b802e)) (q (w 0xb6200ec6531c6e 0x2fdc5f386f70952 0xa6471b801d0aae 0x6c44a86531a0a) (w 0x1baa009c013002e 0x5e0098a8901de 0x20ea00dc7670945 0x2b741bd401d88e6))) (q (q (w 0x945b880e68053 0x31746e382d91a9e 0x2f6209cc30d1b6a 0xdea0a5c37b062e) (w 0x63474b4155960e 0x52c0f8815482af 0x55600f82da8297 0x1d120b8c1f10435)) (q (w 0x1a1a0b9c4c9099a 0x18420e6c3071abe 0x1dec3d8854507f2 0x1a40b8426f885e) (w 0xa7e214854682e3 0x163a166c005167d 0x1c3478642db8386 0xd141b742f58e6e)))) (q (q (q (w 0x78c366818305c6 0x8a40c7819503ba 0xc2639b870d0456 0xc2e35b84bf1551) (w 0xc8e0ae88c90229 0xc9e08688c90125 0x31a1a1c40517b5 0x58424782b50206)) (q (w 0xcfc19e804f02c6 0x151a027c12d000e 0x2e921b3c42912ea 0xd7c714440b8d72) (w 0x11ce6398bda88d3 0x123614b83371565 0x12ae09980ad07cd 0xb7416c81a91c61))) (q (q (w 0x1326320888c8967 0x13d2272c30505b1 0x2dc426452d8896 0x14ce6868bd88a63) (w 0xf6a2b5c27f10ed 0x1a0a1edc1ff00ba 0x15d6553856d9ac6 0x1974235c6eb08d5)) (q (w 0x7f61ed81fc8af3 0x20fa1edc44b0949 0x1d9c252458595d6 0x17061238aea8b27) (w 0x178e03f802f0121 0x2432312ca0f0fcd 0x7c0864657927a 0x1b0e2fc80828d73)))))) (q (q (q (q (q (w 0x2240ec806b1449 0x1bae17089368d8b 0x212442188c1108d 0x3d6a37cc823107a) (w 0xc5c1bd4703862e 0x1abc4708a828e17 0x10a456b472b8b92 0x6d601081b48e63)) (q (w 0xa82399cbbd0ded 0x10cc2a240b38166 0x170635e85c08ed7 0x32b23b8c5c70eb9) (w 0x14ca3bac95502fa 0x1dfe1088217156a 0x1b2a3c4c0990d95 0x35cc3b547a58552))) (q (q (w 0x37340c5476b8866 0x62432f8d268f6b 0x1f2652b86a08f77 0x3a5a3e7c1c11625) (w 0x1ce459347e98582 0x201617788e48e73 0x20266d28c711e1d 0x34344d185dd1491)) (q (w 0xf54312480f9d62 0x20461fb86188c4b 0x121427b80b108d9 0x20662858abc89ef) (w 0xa4c0c485f51b71 0x8b46ca8ce290ab 0x12f43a248718456 0x1d543ad48798976)))) (q (q (q (w 0xd9e35d83668eb7 0xdfc1be81cf1349 0x151c4af8c549123 0x1ac473b48958982) (w 0xe6400d890c912f 0x153465388609147 0x1f8e1a587e290c3 0x15a2460c6411501)) (q (w 0x13fa0ccc5530332 0x27aa27ec4fd026e 0x1f9445187910972 0x29c2461c3990a9a) (w 0xbac43648d5927a 0x24f42c2487b90f6 0x239e0ed84008b0b 0x89a479c27f150d))) (q (q (w 0x16e463b4227848e 0x1c346fa82289207 0x24561e385a0920b 0x1f8c34b84810c99) (w 0x193647087d70696 0xf9a34bc3fb16bd 0x2496003813314fe 0x3bea49bc1771a85)) (q (w 0xacc448493f815e 0xf244fd494586fa 0x56a1e4c10b021e 0x5f404949498252) (w 0x14c00f8d7092bf 0xe2c1e38f3692d3 0xa2c14c8dff0b42 0x25d62a68d468b43))))) (q (q (q (q (w 0x25e641c8f650191 0x241668489050d55 0x53646a87bf0299 0x230c42349879096) (w 0x24f44258841108a 0x252c6ed83809187 0x138a4dec1671f82 0x2c7442749c79daa)) (q (w 0x1a1a4efc8471092 0x120e6e4846f0906 0x213c41184c114ed 0x26f47c0880d1082) (w 0xa5c145848308ea 0x36c07189c70532 0x230a4e3c2cf1c62 0x27962fb85f50272))) (q (q (w 0x38c0658299138e 0x271e1678e3101b6 0x14044ed85b70d3d 0x170c28145b789fe) (w 0x16dc6f6846f067e 0x1a7427c8bda8b6f 0x3b3c35144f989c6 0x16dc19b84f90d4a)) (q (w 0x2c7c1ff86a489f3 0x156c2bd859512ba 0x271c4f284f9106e 0xb4c06582970532) (w 0x9c07180db059e 0x91c4fc43ff9c62 0x259c246823889f3 0x20e414582990bfa)))) (q (q (q (w 0x38c1678d9d05a6 0x230a246c3ff1c62 0x16de06582990bfe 0x123441c85fd01c6) (w 0xffe1678e3107fe 0x2204409889510fd 0x15f430982471112 0x24f42a38d6f05fa)) (q (w 0x24d446185f51f26 0x24f43f3890d1332 0x203444a884085fb 0x17dc7c988431096) (w 0x36c4de893d05fa 0xb3c71880e307fe 0x3d5a17ec2990196 0x171c3528fbb0e46))) (q (q (w 0x14146b7857d0c1a 0x24d42148a5f1cd6 0x21243f3890d1332 0xbf441c85fd0bf2) (w 0x36c167893d137a 0xbf61ff8e3101c6 0x38c14c813912f1 0x38c417e87fb01b6)) (q (w 0xf6a09cc28b059e 0xfec1a142fd8732 0xe545a081828687 0x10fc0c884ad09a6) (w 0x230c1d5847b0c8e 0x189c31585630aca 0x1efc3c985f5131e 0x24f441c88d50fce)))))))) (q (q (q (q (q (q (w 0x62c1018ced0bf2 0x15f42cc859b108a 0x9cc6ff8809109e 0x4e400180cb0516) (w 0x64614c884b059e 0x16c31f8bdb0299 0x7cc17f85f70d42 0x19f405b81850bd2)) (q (w 0xa64139884b0322 0x2ef4073414d8272 0x46c417419189a6 0x3b5424a8dee8237) (w 0xfee2be8d6e87b7 0x4e400181351159 0x12e449e8e6a87ff 0x2a22246c1d30d16))) (q (q (w 0x14144f189290632 0x62c2d082170d4a 0x24f46b889c3091a 0xa2c3fd85ff0472) (w 0x2124167800305a6 0xa641ff813903ee 0x26f409c8969029a 0x4e400180e7059e)) (q (w 0x121c23840e7852e 0x39e07388388633 0xb3c14587fb1071 0x37c16785b687ff) (w 0xffc41c85fd01ce 0x18fc4c0862881cf 0x3e446a86870f7e 0x184425856102b6)))) (q (q (q (w 0x2b9406f812d1082 0x59c1be89bd12e6 0x4e4001829904e6 0x2a4c30043ff859e) (w 0x644295804e890f 0x2df409682ff090e 0x7ec5ed404f8006 0x337c33d8ea70c02)) (q (w 0xe3429183fd0812 0x17847538600890f 0x121c35186a50cf6 0x646001819106a2) (w 0x2a4c0e9837b130d 0x9cc2f5818b06a3 0x1a1c31f828b0532 0x261a243c2cf0d16))) (q (q (w 0xe3c10b85951766 0x18fc13984870be2 0x64434586870cba 0x534073821d009e) (w 0xa6414b82d30272 0x3bf40c54487859e 0x1a942438bc90bc2 0x644343865d0d16)) (q (w 0x39c10e828b009e 0xa5c1698139029a 0x11ca243c2cf0532 0xd44345447383f6) (w 0x21221a8c6870c7e 0x86c11d848d98a2 0xcfc02683510316 0x1a2c2be83ff04e6))))) (q (q (q (q (w 0x1a1c34e84730a0a 0x13c24382d30322 0xb3c0a680e7043a 0xa6409c82970516) (w 0x28e449e890486a3 0x16740eb837b071e 0x15419b82ff03a6 0x1974243835103b6)) (q (w 0x13c0c886870d16 0x4e416982970532 0x534073821d059e 0x6467c08bc0809f) (w 0x6420ebc1f30435 0xb3c1ff85051daa 0x31a0c8c04f029a 0x5843438103091e))) (q (q (w 0xa2c14b83db02c6 0x8742cb8600818f 0xb3c6ff814d01ce 0x40e14c804f0516) (w 0x75c0c0856f0e29 0x20ac246823b06f6 0xcfc0298135009a 0x58e0f9857d01be)) (q (w 0x120c221882b16ad 0x58e7c08dff02c6 0x58c0968065018d 0xa640c881030316) (w 0x53409c828b052e 0x13c1ff80e7059e 0x280c25c8c40818f 0x6142ce85f3071a)))) (q (q (q (w 0x2f6c2e385fb0b42 0x31c0fd833f00b6 0xa640278dff0afa 0x53416781390516) (w 0xc64343404f87fe 0x2dc400440c7988e 0x40e35b87cc81cf 0x359a09cc28f09c9)) (q (w 0x2d6a0a6c1c70212 0x10b420e416382ce 0x6461db82da8303 0x75e26080cf0945) (w 0x353a14bc11702b9 0xa3c73d87031562 0xb4e02782dc859f 0x3f5218cc30d1a9e))) (q (q (w 0x15dc4ca43518042 0xb7c57e83331436 0xb7e14c800516e2 0x221444189751111) (w 0x6245ec43db927a 0x11ce25f854287ff 0x2002169c2d305ad 0x91c12288b31022)) (q (w 0x69418782d48907 0xc44169448781b6 0x3f6c2ab41a5834a 0x25ca246cccf08c6) (w 0x194c31a448f942a 0x13962fc8854892b 0x2e721c2c6b10709 0x1acc5e745618a46)))))) (q (q (q (w 0x166e35e8e288aef 0xa7a073c0fb01cd 0x1adc0d8429f8d76 0x16861c488d28363) (w 0x9ba234c6bd08d1 0x1c255426f8d76 0x16de35786da8957 0x203a077c38b01dd)) (q (w 0x1ac453b45f38312 0x1a7e35e86d48c53 0x3582357c6b51d85 0x1afc62746bd8d76) (w 0x120e11d84828d7f 0x15e236ac6b71015 0x24f41b945798cf6 0x19a40d8437386ca))) (q (q (w 0x1ad635a8fea8363 0x1f8a356c6ad1181 0xc1c16846b38d66 0x1b6e35d8e6a85a3) (w 0x15e2166c0e10599 0x136c6ea45798ca6 0x1cd449a829e8e07 0x15fc47147159212)) (w 0x13dc31c47cd832e 0x3f1c33d0d46 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(9,133605495619799),(11,8486497689285307326664),(12,869291496448434329),(13,1932092624492609558),(14,117659959230487),(18,6899911046515666509959),(20,132504104665268),(21,9187577560622870315190),(22,82209907429036953385967623),(24,14563549276),(26,65289410570967669760229511),(37,37783101223482419254255630),(39,1121499123834839191),(49,616559730283776518244101374091),(58,15705260107),(64,13577366650333306880080),(66,594272881453273220781851115656),(79,1860065814162825258),(83,9150666050926625734784),(89,1089987120515678387),(91,139104932995244),(93,139104597450987),(99,9187568539678109270162),(100,106115154051119),(115,1094477526070386822),(119,126458670014677),(125,133603213631627),(126,7505115550093248009750285254524978),(129,4464634533977927385120),(132,76473745663680668939722921),(141,916146356987535491015058538524),(146,2139948428184489377798),(155,914332989407846546),(156,1094475326912929942),(157,119859250954395),(158,3383607),(165,75264561364439886183399599),(166,42041886280970012701146392644845707433),(167,626472622282310626644432699544),(169,8855473083357954695207),(170,1089990971020664967),(171,891425033308082321392344514600),(177,869295894763282465),(180,85772108693537),(181,10470228001),(182,105563586428961),(184,71333523232276441975726225),(185,224306345377817),(186,34759827421229969580310534),(192,1504264402646474766),(193,222104838832168),(200,36271648864106050285371436),(201,13208413748962376736809),(204,886472062269703258505560317959),(205,1121502421430042769),(206,10847144907794660253719),(207,6125540256393235927987932551790632),(210,1121499123834757255),(215,616564265785070719723181252782),(216,126456119214201),(218,1035927981531652239),(229,13355960682153648021546),(230,1121515066753458342),(235,1540278906014588953),(246,32038452888361113923944458),(254,73148646149317538956542123),(275,11142342363015744405542),(279,119857236893723),(282,8080597252170094690443),(294,96718788228417418722279441),(311,1855545174051389472),(323,36272091640008663909163026),(326,828762948898177171),(331,8117288054694178029595),(335,193521630511136),(341,108203325485551235583762519),(358,1035946124077547667),(359,75264598469620856327168181),(360,76473745650164369345388712),(361,1121499123901980838),(365,36271648864101102483046444),(367,133603213631635),(378,8782736489774992637541603795533838),(382,12618090917005437362198),(383,842273746907775115),(385,869290946692645017),(388,8782600290678451883182326737420302),(389,66526628208720),(396,1121502422638190758),(401,4239479217460481894408915371786376),(403,4482848325663525781442146834940040),(406,7121253956603625078937),(409,133605830647955),(410,4464512927989479342120),(412,4237642504136466491769222900821201007961079848),(417,1090000316467355818),(424,1094477526070321287),(426,4612194984013112664081),(433,37478951172067865624117276),(435,508955141102370830),(441,1441187618913386528),(450,1585335794216992797),(451,220457719136328),(457,576508585958440982),(459,1094498968963309715),(478,9150553451042148909206),(479,128108541304966),(484,66800678634040638034854036),(485,4722848401019082522671),(488,3357685765020355543046),(491,1053963273782313164),(493,73148646198845036336513074),(494,36271648796553706417479720),(499,1053962723422060682),(507,132505379938449),(509,963871485528449113),(511,1089973926376087722),(512,562985691509047338),(517,9335043359741414219832),(521,117580801518802893183246351),(541,16107839632),(542,35737886392352),(545,1053963273782313099),(546,53199119357155448965939336),(553,8929264569304701395113),(554,34457559077345613054541842),(555,6937411062853300212682059015684176),(564,96718677764131256539545629),(565,73148498570862451714842824),(569,12987084355170455969824),(570,990912328639144093),(577,584378429263391017159820189743),(579,824256599686324359),(582,73450877604221746274427030),(583,9335038905077034336289),(586,1139547611231699154),(595,164378196393990),(596,119861331779735),(597,1053962721878532243),(599,7933045819780329840787),(601,6899911046515867697290),(612,9298023770806375309376),(616,36271058496239748084465688),(617,136903762043084),(622,106394770402125176441339936),(624,136354006221005),(625,9187577548526832779416),(626,133606837543093),(629,864793943195303969),(633,1094503367077224661),(635,121510397894811),(636,111225787599529898595065903),(638,8117553796211801292946),(648,1094495670428688586),(650,224306613780509),(654,37480131907821365445066780),(662,12765664862997775466522),(664,139104395559032),(665,1089973926577488042),(676,309519165923766793322409361440),(682,9335174031210683621558),(687,1135012669683376192),(688,139104395944141),(693,8855274888140710928435),(694,9187577553474769576146),(695,76171182140358783877128334),(696,114852565094406983399596061),(697,70428452361209932601024662),(698,9187577559522083528914),(699,11806479192865622130720),(700,626472924550627491054408589512),(706,105556874756128),(707,93696068076206599713513494),(711,36271648864101102147436584),(713,1932092074401251350),(717,11806425149670160719904),(720,118210990121095),(721,74962293209714411527602344),(722,1117024664621359281),(731,37783101309053563839332412),(734,15906463915),(736,508942495779250208),(743,13356005721448725102683),(746,599232499111769452597506064552),(748,132504104402977),(753,62870636662092568835793031),(754,17531121683048928624328710),(758,15533194368767754649647),(761,9335137971623983227054),(782,118761685377159),(786,576520133112717354),(788,68725382578205),(797,1053962168162811986),(806,7545373322991838050063339166851124),(811,3506368),(816,1139547061408899245),(817,614076596982460083579682824349),(818,8855504605810728960144),(830,139104932995265),(832,11437765008663691845682),(843,7564079388915934544008),(847,34155991687204313848217632),(851,9335169523761758757043),(853,3539072),(854,563016481593196636),(855,544997684231667760),(857,563009333223759931),(858,544997684231733304),(860,65287897906425678936473735),(862,563016481458937944),(863,4464621020978478514208),(864,213856219643910),(865,132500748845190),(866,288594176962744870993098009337463972151432),(867,1094477525533565062),(868,213308745809960),(869,34456525915544702910005266),(870,222652312666118),(871,224851335921670),(872,224853617901608),(873,3449143),(874,563016481458970716),(875,792356585258758943291015036960),(876,3547451),(877,7584022560),(878,3514641),(879,9335137996364538454189),(880,1058466323049701515),(882,3547417),(885,6825804264612324302880),(886,216057524879400),(887,218256548134952),(888,220455571390504),(889,216059672625224),(890,3187043),(891,1139547611231617208),(892,8855491117552640426016),(893,3350823),(894,3186987),(896,16980475997),(897,9187573043827760636039),(899,2548015),(900,4722830383870988599310),(901,136902151151792),(902,3547439),(903,3186995),(904,213310893555784),(905,168776242905094),(906,4169360513163453653024),(907,1445686270402904086),(908,132504104575136),(910,3547447),(911,36270136028414079079350296),(913,563012083009781840),(914,576493741612089370),(915,1693419988129865753),(916,13208332681419566800943),(917,563013732679901244),(919,13355929156955920621615),(920,68727060914224),(921,9335174031208602861721),(923,3547457),(924,117580358841978371581755464),(925,4206317070399232901192),(926,3219787),(927,218258695880776),(928,3318099),(929,222656742391880),(930,224306009833544),(931,11806479192865622130736),(933,896308694488260742),(934,68725584363552),(936,3383631),(937,139104395862189),(938,2744448),(939,3514703),(940,91282791580830726888054831),(941,4722848424660730306640),(942,1657386792527601711),(943,3383639),(944,2842967),(945,3449175),(946,16913219677),(947,3514711),(949,911230263720794993868094570513),(950,13356005721448725102666),(951,3416411),(952,1657454962584068143),(953,3514715),(954,106115288473745),(955,8117553798961654112390),(956,16644579511),(959,76473745411448850015985837),(961,3023201),(962,986403780672577675),(964,34456525915544702910005271),(966,4237642543515028428393852329292736487647207468),(967,3383655),(968,3449191),(969,3481959),(973,36271907132035531643879464),(975,3383659),(976,3416427),(977,3481963),(978,34456636623030742931537938),(983,126455515504777),(985,13651153631026661179442),(986,1121502422168363180),(987,3022976),(988,65289927079803932852248712),(989,1139547611030438069),(991,3416435),(992,3449203),(996,1139540460647653546),(998,316949224232528772159135670297),(999,33853797224871843798065196),(1001,96718788228419618752167965),(1002,576519582350270546),(1004,1085473623806967841),(1005,9003105606939157643476),(1006,534855084408654759800486330503),(1007,576496490458251296),(1008,1116994424628682904),(1009,9335151513211137122482),(1010,3440768),(1011,3473536),(1012,59822521210098784730594229708680224808),(1013,1085473623807066145),(1014,8929093428670369226921),(1015,981870490338172944),(1017,747786514375157185341655736334),(1019,299616854830379204539733868584),(1026,4722911482202137485337),(1034,136353804386393),(1035,106114617376801),(1036,576529477887721504),(1038,1121502421832769696),(1039,1117024663345430617),(1040,105561505374267),(1043,109412398870107955571154991),(1044,73148498570861897797746822),(1049,1121514516997619865),(1051,131957100691503),(1064,16979435613),(1065,183626025746502),(1067,183626025746446),(1068,15435751495),(1072,896334481614917131935196561450),(1079,1925166),(1080,747788327911460538984306098190),(1084,224306345467980),(1085,9150449853946866901047),(1096,106114953076896),(1097,131957099831405),(1099,68724845707293),(1100,121506840445008),(1101,12766200861177051578427),(1105,576517383058546710),(1110,842273747377537158),(1114,614091105973980459235259318432),(1117,986399382491603083),(1123,9298276039463033053394),(1124,14832836817),(1125,2941249),(1126,1117019161626460249),(1127,542278793643060783018334748694),(1128,562985690770702365),(1130,3408064),(1131,3449209),(1132,119311441690777),(1133,4464621029224211546137),(1134,4464634531778367258656),(1135,13872496542763753201752),(1136,3383424),(1138,576527280542253112),(1139,770184260119650354),(1140,70374650413088),(1141,1080990364070625361),(1142,16107307089),(1143,4722884455657577693222),(1144,576527279736946744),(1145,4722884429266077171738),(1146,119311240405195),(1147,576522881690370096),(1148,13023977843319485694008),(1149,96718529974000387191210001),(1150,11142297321521979711530),(1151,37480722275684918531293224),(1152,12550619179),(1153,1139544862049525898),(1155,133603213631658),(1156,11806425149669892284448),(1157,1504264404861640718),(1158,3506304),(1159,576491542320398358),(1160,1040450275608043655),(1161,11142315338119512449038),(1162,1080992019110371496),(1163,124523824041323385426673696),(1164,1094477525801844870),(1165,11585037196439035723823),(1166,11437526296992653131814),(1167,36573880323514957748928556),(1168,1135043461982617785),(1169,14020088512500382261301),(1170,128657558823059),(1171,118211527385238),(1172,121510666248348),(1173,139104596893867),(1174,1121523864993988761),(1175,1139547611231568050),(1176,869289297358094489),(1177,4612172451171568713757),(1178,3514721),(1179,65289410557456870878118033),(1180,3481935),(1181,1085473625417785504),(1182,1572993),(1183,981883135527706767),(1184,968389381894381703),(1185,120407060603014),(1186,106114885968032),(1187,102814874558598),(1188,6899802945829347680396),(1189,12886147105),(1190,3416379),(1191,707150362641645626),(1192,3099395317540793450536),(1193,1139531664957218976),(1194,106115288629401),(1195,3481903),(1196,4722830383871055749134),(1197,106114617548960),(1198,139103053766856),(1199,62871263855890825760309384),(1200,3416445),(1201,1121530462063755417),(1202,1121530459983323305),(1203,106114953126063),(1205,842269349062525062),(1206,11142698173774585741350),(1207,132504104665263),(1208,1139547611231699122),(1209,12886179873),(1211,8486322008206566809616),(1212,131954348843182),(1213,1139547611231748312),(1214,7969961829223347151000),(1215,2031745),(1217,136351656714294),(1218,96718788444595699669467183),(1219,8929278100444950724658),(1220,1134992872366907451),(1221,13208413754460270542886),(1222,128650578813027),(1224,118211795427475),(1225,16644964481),(1227,842274297670213779),(1228,3481969),(1229,96718788228417968880746513),(1230,202317723697256),(1231,6494024117452704669832),(1232,65289669010057027776749704),(1233,102816753819802),(1234,98967926169768),(1235,16624574905800796888285198),(1236,3099395317538511470598),(1237,1918659564040838266886),(1238,32340684347767820887670790),(1239,38690090848684714022527008),(1240,13208332681418425950255),(1241,138555109056627),(1242,11142315338119445266446),(1243,9150639008432972570679),(1244,1116976274834137143),(1245,972895727079022663),(1247,83571004350519),(1248,1711436585663037469),(1249,102816082534539),(1250,16980344949),(1252,105561236906039),(1253,1139531116342493384),(1254,986406529451647123),(1255,1117027414004408500),(1256,139102986346675),(1257,9335174031210683580598),(1258,1139481082321371168),(1259,11585073225236054728730),(1260,1094477526070435974),(1262,55616380669045303061651592),(1263,1657463217445486696),(1264,16980344941),(1268,186372858675272),(1270,8855085733106459992096),(1272,14020088508102268911676),(1273,5792971277609987088524),(1275,1094495120404332698),(1276,13577366650333239574576),(1278,118211594494102),(1279,134704738697353),(1282,5111783787408652625982233968566452),(1283,136903694032953),(1285,9187577558973267247304),(1288,1914056233065988110),(1290,1139531116342124698),(1292,106115221422129),(1293,1859759),(1294,17833685210871661313736710),(1295,6383294111765882896523),(1297,9150454355355659141272),(1300,1094477526070509718),(1303,1094495120471548054),(1305,133605831188693),(1310,120410617782426),(1311,1094498968359362743),(1313,563016481593032760),(1314,70374918914080),(1317,68725584314442),(1318,11806479192865420607517),(1320,38688873246482259215908886),(1321,106115221397657),(1325,1094495120403849351),(1326,131954280898624),(1327,193521630543904),(1328,1139547061408858292),(1329,824256600088977543),(1330,61057026490673648194666635),(1331,193522167259168),(1332,12987084355170455519257),(1333,869295894494970001),(1336,3408000),(1337,576493741612023834),(1338,563016481593065532),(1342,100616656593031),(1348,1035946675981140168),(1349,118761685926023),(1350,50583440990233),(1351,4169450606598894059600),(1354,544999334170386520),(1356,8486331036855090659496),(1357,75264487744112722557165768),(1358,1540287703315832914),(1359,13208413754460270772294),(1365,1139547611231781084),(1369,73148646149317537614151818),(1370,139104933011692),(1371,1058466873409683661),(1374,70374918848544),(1375,3357699280217485934598),(1376,9187514494833447813320),(1377,1121530461929537689),(1378,1116971880478531599),(1380,576496490458316832),(1381,1504264404861640778),(1382,98416425255046),(1385,828762948696744074),(1387,563012083009585200),(1388,316946806196318507277968867360),(1390,132504104632497),(1391,8966135553199758000274),(1393,1842040971433844776),(1394,12886081569),(1395,1040432681274515591),(1396,195164521971718),(1397,576496490189815840),(1398,1085473625149415592),(1401,102815948316811),(1402,264944558653512676857186967592),(1404,139102986543307),(1405,120960976576539),(1406,133603213631642),(1409,68727262109756),(1410,12953321529),(1411,136902151184556),(1413,4722884447410435317786),(1414,13577871088677286715472),(1416,1666466560019808338),(1418,31133049948863736691679246),(1419,85222285721734),(1420,972895731106144394),(1422,1657393389933256808),(1424,12549775387),(1425,1139543762806513837),(1426,118211594018951),(1428,7584055384),(1429,7627077366491404415415201427030088),(1430,139103053611165),(1431,37480832969660159670714408),(1432,132503232192657),(1435,114852675792886373922201692),(1438,8929206035155875692742),(1441,132504104468625),(1443,12619077197077225750535),(1445,1139544311555875029),(1446,972895730301067417),(1448,183624683593798),(1449,15090940898555117887506),(1450,846853145309220565352855535686),(1451,131949986021408),(1452,1035937327380496551),(1454,100957481266341228285886534),(1457,61147003124512628533347499552801423432),(1459,1630361895557636173),(1460,198465338834984),(1464,12550594707),(1465,120409074057373),(1469,15532622434706970304559),(1471,118207768879242),(1473,8929215044004330766538),(1475,562985691509030944),(1479,8633918497494803005611),(1481,129205167038618),(1482,1657393389933232205),(1483,8929264583050610270409),(1484,1666466566462398514),(1489,1094477526137757862),(1491,12987377111140561559665),(1492,121510733349021),(1494,826975986097646090927729082438),(1495,136902150979737),(1496,9664208929),(1497,136902151168176),(1499,136905572950073),(1501,1585335794150318160),(1502,136903761952921),(1503,1121502421899804825),(1505,9298280542513307295960),(1506,9298280542513911234761),(1508,139103993299117),(1509,136901614207129),(1510,1121523865061171353),(1512,1094495670428213395),(1513,11806479192865622065184),(1514,139104932823221),(1515,139103993299149),(1516,1089973926376145066),(1517,1090000867967975594),(1518,139104597450925),(1519,576524531696156754),(1524,65288746528717261354746001),(1526,1103514961828012178),(1527,1062978719843696715),(1529,4722884453457749278807),(1530,576524531696025650),(1531,1094503914618151085),(1533,9335174031210750632136),(1534,8892393620597372199057),(1535,130306826453197),(1536,9335174031209609765079),(1537,1396214294534086694),(1538,995415378779332754),(1539,1121529911972421813),(1540,76473745663681218024734920),(1542,819738705199775883),(1543,76473745663680668939780273),(1544,4787193425973211725244649044156556),(1545,139104597401773),(1547,4169450597799847788561),(1548,986399382491603098),(1549,13651153627726985224245),(1550,64383048328715367900954771),(1553,1842034374364004401),(1554,6368958884011645846577117779017768),(1559,297140974715045566830726447156),(1560,106113610752145),(1561,63140926257734053179022696360545189960),(1562,8966176086144348250251),(1564,1121529913046376658),(1565,1094495119531794579),(1566,139104530170069),(1567,1085473623807041681),(1569,871585959133831136442225188896),(1570,13208332681419164295238),(1572,66526628151328),(1574,76473708765688922161709228),(1578,12618090910408166268950),(1579,12618090910408166268998),(1581,136902151110825),(1585,1139547609419415733),(1586,139104530170037),(1587,139104530301109),(1588,1950089428668301334),(1589,139104932954293),(1590,1139544862251368625),(1591,12953518129),(1593,995407130629849244),(1597,37783396502006285545832488),(1598,12765561280206010277917),(1599,32038674276311596202786826),(1602,68725651472416),(1603,1116961433171787801),(1604,114852675792881974466011165),(1605,1558304301117038618),(1610,11806479223652350337056),(1611,1747432393037717551),(1612,96718788228419618550841369),(1613,1819489987075645487),(1614,120409073991837),(1615,1711436585662898236),(1616,1094503917571219669),(1618,12953452577),(1619,1630361895557619754),(1620,133603213615274),(1621,106115020095641),(1622,106114483224721),(1623,133603213394067),(1624,8117409653533988520083),(1625,990879889489027212),(1627,1121529913046163637),(1628,544971292731113504),(1629,12550750355),(1630,10470162465),(1631,13577871061738244931632),(1632,1950085030084952078),(1633,1053939631262097546),(1634,8966135548799832473746),(1635,114852675792886373519163437),(1637,1035946125889290374),(1639,1094498968963571890),(1640,1094498968963571893),(1641,6125438744705404038538038238920710),(1642,73450582456316567458594962),(1643,1139539362880774282),(1644,599232499111764944048062873734),(1645,31131758528153741401669642),(1650,111829918476942290041921591),(1651,164380478373928),(1652,576487143736950822),(1653,11437499272096421175334),(1654,132504104665261),(1656,599232499111764944048062873743),(1659,13651396827605965365330),(1662,1089992620221554834),(1663,11585118260682304167978),(1664,8634058074443668545626),(1668,9664061455),(1670,102816753819818),(1672,105560699969583),(1673,72544257076032714057302186),(1676,96718234826095207838384153),(1677,1504261105521393734),(1678,8966153565944704819334),(1679,968374537145409671),(1680,4169450600000012017696),(1681,1974499),(1682,435806883542358030672054009992),(1683,1139544862251368620),(1684,76473561182699992212930731),(1685,76473413397078220452782240),(1688,138548935262240),(1689,7969961829223346929810),(1690,96217066512527),(1691,6494042137350181625991),(1692,788223404620783751),(1693,130304208887976),(1694,139104060317896),(1695,9187577558973266985127),(1700,127557845844088),(1701,127555697582167),(1703,1121502422369714342),(1704,35737819283481),(1705,1085497266528452713),(1706,136349643120727),(1707,10201538649),(1709,13208337187767973240879),(1713,1049465171511795922),(1714,106115221545133),(1723,106114953126033),(1724,65288783476248604570755208),(1725,75263159357832243644145800),(1726,106115020071065),(1727,106114214731921),(1728,136902150955161),(1730,1504258906229432337),(1731,9150454355355390812312),(1732,9298276039463032750258),(1733,73146875099735434166681735),(1734,136902151151776),(1736,13208386729564038815782),(1742,101167351849095),(1743,4612194984015327363104),(1747,1098979471732318311),(1749,9150639029324163661929),(1752,819740354534367366),(1753,995384038738034832),(1755,132504104591520),(1756,1053945129088696492),(1759,968375087236792473),(1761,139104395952301),(1762,106113677795356),(1763,842273747646120104),(1765,9298249016208954138736),(1766,136902151102633),(1768,113643749955257346237980728),(1769,1099011914909573335),(1770,1094495120471548039),(1771,990912328102273181),(1772,515037464498629473723766415502),(1774,1094477526137757831),(1777,788210208870621322),(1779,995413729243398294),(1781,626472622319213125292392915116),(1784,118209782145048),(1785,76473708765688922161709233),(1786,131951059410991),(1787,120410617364555),(1789,8486484144393913065499),(1790,1892458),(1792,11437499272096421175318),(1793,1094495120404078731),(1794,102816082665619),(1795,101716906573991),(1796,1139547611231748280),(1797,8486484121854260568154),(1798,66526359715872),(1799,9335174030111037399213),(1800,1974318),(1801,106114751733806),(1802,1892398),(1804,1585333595462565913),(1805,1630433370859986986),(1807,1094495120403939478),(1808,1094502817254269129),(1809,1094495120404390089),(1810,28455182449),(1811,1139544311555645621),(1813,11437247068317056942099),(1814,1121498024188764299),(1815,109412398870107956040917039),(1816,842273747645841542),(1817,106114617442449),(1822,563012083009323025),(1824,720662262377971805),(1825,1657391190910009447),(1826,222659493994568),(1830,747805852612901954708832616486),(1831,98967926202513),(1832,224308761436232),(1833,106115154428032),(1834,297140974715081595626671513649),(1835,6863017558368784269427),(1838,15053088161831360036940),(1843,1914089222441812010),(1844,12987070839973459787793),(1846,316950131222090942203143323680),(1847,15053083660431359901748),(1849,106114617417881),(1852,1135024762164027481),(1854,58337496888945382551404692),(1855,34155253821948813988233265),(1856,1837535174393954376),(1858,921139219441970303187357696050),(1859,139104933011676),(1860,4722884429816101527578),(1861,14314948153214964662301),(1863,13872496542763753201720),(1865,576510785451458589),(1866,4612194960923368480800),(1867,891425031574052344718489354278),(1868,11437526291494759424041),(1870,1121502421631434912),(1872,61479310120983581885907971940762877992),(1873,11142099159290017587238),(1874,950361788171845811),(1875,1089998668676251814),(1877,72845455256526777952116878),(1878,4612203994514123972650),(1879,1585335795895197728),(1880,139104060121269),(1883,1139547611231355037),(1885,7627107077052457967525339045756980),(1886,13429788193594314154028),(1887,508942496047685664),(1888,193528878473248),(1890,1121523314298642585),(1891,576519582752784426),(1892,4722884455657577725994),(1893,7261399777570449922909246547361830),(1894,1103514962096447634),(1896,65288746582760457151651976),(1897,869293695404605585),(1899,4722659247634904252433),(1900,83568722632727),(1901,76473745663672971553325268),(1902,9335174031209408135340),(1903,1139543211104600221),(1905,101717107900569),(1906,38689869460746877603864623),(1909,1080943083996807200),(1910,6490985146439458115534816635379744),(1911,9150404786065225777184),(1912,56524071293056340049674378),(1913,824242854582960266),(1916,134702188167317),(1919,15089729419808250069021),(1922,4722848400468722704410),(1925,4722848401019082498074),(1931,8117346603139205382289),(1932,119857237680263),(1934,4612104892779514535976),(1935,119859250946183),(1936,9187564034979037544632),(1937,66196547657538609962229900),(1938,55617266144289887205113992),(1940,8117382631936224346265),(1941,9187564034427402395801),(1942,1139547611231772845),(1943,1094492919233421465),(1944,4464621008333423632416),(1946,62870046285209169762017416),(1948,66800826302568819349110920),(1950,100615582834826),(1951,126447528566823),(1954,1121529912375025817),(1956,13872496536164938293303),(1957,133603213615258),(1958,886437612163515885524823236655),(1959,4888602995389537308849468972605580),(1962,111829881506892948957519927),(1964,707145415577936006),(1967,7121240442505469853848),(1968,1558374120105402394),(1969,108203104088588605979025455),(1970,1966209),(1972,93698613726899766747914287),(1973,2064513),(1974,106114684649625),(1976,132504104632480),(1977,1085473625484820633),(1980,1139544862251368629),(1981,15975961310911032246286),(1983,1121502421430018193),(1986,106114416091289),(1987,1080963428250927248),(1989,13577938607485915627568),(1990,106115221364881),(1992,623994322211679260863409545230),(1993,1966161),(1996,1139544312495554741),(1999,10201079841),(2005,106114483200145),(2007,1139547609419407541),(2014,869295894964707473),(2016,10201727009),(2021,132504104444049),(2022,16106881112),(2024,76473745663680668939780263),(2030,1117012018358452376),(2036,76171477310785256679997496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570702 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ad2081c4bf0205 0x16541c786a30812 0x272441d44098ca6 0x200611e87ce8ff7) (w 0x331a404c1a30011 0x21644c5480b86a6 0x21044268849108a 0x13bc08b8e40901f)) (q (w 0x1abc422481189ea 0x1de4186814c9057 0x68441c414d830e 0x165c70484528343) (w 0xdea229c779061a 0x114c0a6459784ce 0x114e5d98778829b 0xb42401c0771005))) (q (q (w 0x62c3bc81870bfe 0x5343bc830d1aca 0x5367b28e5308a6 0xc34169823312f1) (w 0x5360a6877908a6 0xadc0e689150d09 0x5341868a050fda 0xc646a789790bfe)) (q (w 0x259c5d9414d8ef2 0x25e42ff814d059e 0x1724499414d8ef2 0x25e4119837a839b) (w 0x5363bc830d029a 0x1de40a6867d109d 0x8cc35880c88467 0x106a064c14d1c22)))) (q (q (q (w 0x216424f414d8eae 0x25fc534884c8467 0xc36064883a859f 0x213a18cc9d10315) (w 0x114e4068843190e 0x4fc09d804d02c9 0x43c0be803a8277 0x5e44ad410f8222)) (q (w 0x1a1608b8f60893f 0x18f23bcc1a50315 0x57a14ec467053a 0x14c09f413b8276) (w 0x21563b28abc8fdb 0x21fe0b3816112e5 0x2172444c7fb1099 0xbac45e485d90f6))) (q (q (w 0x213243dc867110e 0x235c44ac8451ba2 0x2c341bd48c18fca 0x1b6a3dbc7b70d4a) (w 0x211a461c8ab119a 0x22f2466c8430c4a 0x9443f848d38db6 0x235e41f82519092)) (q (w 0x1ee2471c0d913b9 0x25fc47447b991b2 0x213426786da920b 0x236a48ac849101a) (w 0x36405a48db85de 0x20941af887c816b 0x33f4281435f9312 0x35f465e48258a02))))) (q (q (q (q (w 0xe4400d487d9f82 0x2c5c27f401b8e36 0x118c54583e50962 0xfbc5d6471b8a22) (w 0x2bc49749338832 0x109472849678162 0x7b24b4c5430a8e 0xcc41978047040a)) (q (w 0x203417d884c92eb 0x26061708dbf12f3 0x262607d81ff120d 0x12e425f8dd51081) (w 0x59c719894a931f 0x2104225863a932b 0x149c29588d91086 0x32c4086884b0a0a))) (q (q (w 0x1405e8b710d8e 0xc8446046c78bfa 0x335c362863f05c2 0x68c2f188491a4e) (w 0x17e42ff807f1a72 0x270c2fe86c70012 0xdc727893d12e6 0x3db40b38185132a)) (q (w 0x1b1e0c28e4f132a 0x14e46118e5d11e1 0x1cb44f8836f0a2e 0x2384325864912c2) (w 0x24f4423872b11aa 0x17e42fe8849107e 0x213c1708321109a 0x13ac11b833e8643)))) (q (q (q (w 0x8de0b3830300fe 0x213c190836b15ad 0x2f44044321907e 0xf0c19081150d8a) (w 0x17e442484390716 0x224210840700c2 0x17f442382370122 0xc0c01b86c712e6)) (q (w 0x252a11bc1671c9e 0x8dc727816706fe 0x7426288a2846f 0x61c11b43039082) (w 0x59c7198972846f 0x2b5c29d89f08643 0x32c163836d06d2 0xbc4b086d30216))) (q (q (w 0x20ec0048a710fca 0x9cc14582910566 0x30441f893d02ce 0x76c09888cc8873) (w 0x224c21c833b067a 0x59c719893d1092 0x270c2fe8847109e 0x10e62fc89950642)) (q (w 0x38142fc8de30add 0x62c0f880690436 0x59c4e184391c9e 0x10e619082370bfa) (w 0x23922b7c0bd1291 0x18fc25c80db1112 0x24f415e81150216 0xcf44a3802f109a)))))) (q (q (q (q (q (w 0x1eec06082b70576 0x6246938e330bfa 0x1112362c5f90bfa 0x202603f86c7805e) (w 0x393c0c58e050012 0xc8421c89c30d8a 0x8de0b38995046e 0x15ca181c3031019)) (q (w 0x3b6a190c0df0626 0x213221cc84b0aae 0x1ffa2b9c9930606 0x2c52362c7f5162a) (w 0x212a3fac0770492 0xf5420d47ff956a 0x2062e480809183 0xae608982b90219))) (q (q (w 0x62a466c0c91445 0xaac44e49499792 0x223e452889f111e 0x112c5858b2117e9) (w 0x270e1898ae6937b 0x112c62a876118f9 0x271e4fb80128ec3 0x2f124e4c0051a39)) (q (w 0xa4c44849db8c36 0x1b224f1c33d067e 0xb8c1738c971d46 0x78c03c870893cb) (w 0x27ae0688e2a93cf 0x1d7c09e85870941 0xfb41fa85ac8b0f 0x70c0dd856487db)))) (q (q (q (w 0x116c26a84b08377 0x27d62948c3c93df 0x33a439682c10e8d 0xd2c0f288e10796) (w 0x21d42a6887293f7 0x280625f88e890eb 0x39b2501c841109a 0x23ac4268849097e)) (q (w 0x186c4c988411406 0x79447e48eb8542 0x28163ab841e9407 0x1c243f285ab16f5) (w 0x16ae1cc8755083e 0x329c023839d1351 0xfb41d78451088e 0x1f542a68c8b083e))) (q (q (w 0x1e8c49c83d51182 0x111e48687730fce 0x32a40c5810918b5 0x194c39984e28213) (w 0x26a6285830a8e67 0x2252504c06102c1 0x91c41548959366 0x1282415c849109a)) (q (w 0x146c54a0d8ece 0xdd411d821a941f 0x284e1828f248437 0x28fc56f80b115f9) (w 0x2d6425a4a178532 0x289603f88389443 0x2e1c55e86090d65 0xd7e07d835e944f))))) (q (q (q (q (w 0x1a52463c8c71515 0x1d1432488e508fa 0x1f5c396836f15c6 0x1ec4307858911c2) (w 0x1c8c424469591c2 0x1ac440c4a2b909e 0x19363e3864c8d63 0x16bc2008c230c3e)) (q (w 0x38943d185c919fe 0xd2c39586ab0db2 0x1936611864c9033 0x206430f8c2f0c1d) (w 0x266467f85af0802 0x1aac36c8e250f46 0xfcc1a5872b0902 0x2bd230fc5c90d66))) (q (q (w 0xb9c1f9861f076e 0x26643a38ad70c1e 0x120435587371c4a 0x1724359834b0e56) (w 0x143c22087d487e7 0x187e0e883808a1f 0x375a3a3cd8d1121 0x383c30c47d58a4e)) (q (w 0xbdc57548198bd2 0x19c43cd42f78482 0x23fa338c1c30772 0x10a444b43f587ea) (w 0x23fe18982d88f37 0x102a20cc4e90831 0x5bc74944e98a0a 0x28c60ed8238945b)))) (q (q (q (w 0x2b8c39582af1591 0x6ac0d84a359846 0x131420541ab8352 0x1a4431342fb85f6) (w 0x172448085ae8817 0x9ec224862a898b 0x1ea43d586c10e7e 0x70430385db165e)) (q (w 0xecc0228011041a 0x1c346c8822d19d2 0x1efc3f387930d56 0x153476383f114e2) (w 0x53e064814e841b 0x346a13dc6410e55 0x15342e744498eaa 0x176e064801c8b9f))) (q (q (w 0x13c629c849b09e1 0xf4403d839b0839 0x14f425d853909de 0x1424388439b897a) (w 0x25c27843d18a0e 0xe6454e839b094a 0x106620c853e8737 0x107c1ea8199157d)) (q (w 0x14ec38886f50826 0x1e4c20c84250846 0x195c3f38773126a 0x6661cc84410896) (w 0x212a209c9d31095 0x2bec5fa4419999e 0x3a7220fc27f11e6 0x1daa278cf7f1f56))))))) (q (q (q (q (q (q (w 0x349a283c7b10ef6 0x15cc42245099bd6 0x349c32989550192 0x17fc2fc85fd06f6) (w 0x3a1c27b84948a7b 0x13dc31886a28ae7 0x1f843ba88ea8ed7 0x381419f833b0ae6)) (q (w 0x286c713853d03e2 0x1a3406485ff0bf2 0x14f61bf816706f6 0x62c654865b1a51) (w 0x14f412e825704a6 0x9742fe8d268a7b 0x24143db881e8ae7 0x96c47689931132))) (q (q (w 0x197c695837702ce 0x95c0c5857304ba 0x7e42fc850884bb 0x9741bd814b0a66) (w 0xffa0a5c53d0192 0x32429e814b03e2 0x219c0a989a68297 0x97641c86bb1006)) (q (w 0x59c5918f6516ad 0x84c35285051122 0x14f606483ff0312 0x24ac10886531b0d) (w 0x1dfc51142118192 0x624064837d06fe 0x3a1c3328d868ae7 0x19960c280c90d4a)))) (q (q (q (w 0x14fa3bac1031099 0x213447684bf11f2 0x14144c986a10c7e 0x254c170831f042e) (w 0xdf41bf8719195a 0x370c476477f9082 0x1dd425f850511ba 0x1dfc0be81671082)) (q (w 0x21223bac31f05c2 0x12fc4f647a9982e 0x18fc3508bdd0b8e 0x52c41c88410eea) (w 0x21343bf817d02ce 0x264c7754775863e 0x85c3528ab50a0a 0x5f43ba837b19da))) (q (q (w 0x1dd629e877f02ce 0x33b41308db30cc9 0xcfc2b9814b06f6 0x199629e87750422) (w 0x3c6449f803d0109 0x17ac10c83771252 0x3a1c0a8817f156a 0x6140c483250cfa)) (q (w 0xcec2b98665067e 0x32429e87750422 0x2e40e2858e807b 0x3c4079899d1046) (w 0x1e0437289991092 0x12e42a1880d0f0e 0x257420483ad0d06 0x19a4101803d0a3e))))) (q (q (q (q (w 0x157455a85c70a0a 0x155c7b28151003a 0x1dac24a86531826 0x624192867d1d0e) (w 0x1994170833f030a 0x84419d857302ce 0xf6064853d0eea 0x15544e985bb0211)) (q (w 0x3243298ab51a4e 0x2912042c67d007a 0x17ec19e827304ba 0x1a2c25c817f02a2) (w 0x52c00e85050cfa 0x99c0ed81d3039e 0x59c01e818b18b6 0x2140648bd91122))) (q (q (w 0x1c15040b98cbe 0x2f6405c8db903fe 0xf40a580c90cbe 0x73c4b240b9810a) (w 0xf405c818b18b6 0x3c415984e281e3 0x28c06240f18172 0xc5c15e40a38926)) (q (w 0x62c7af8c5a818b 0x1d1c0a880a3018a 0x2e4078833d0676 0x16e46dc40a3807a) (w 0x3245ec86a50296 0xf40518bd5010a 0x1c2dc81fe8173 0x2f545ec80b917da)))) (q (q (q (w 0x21405186a30d4a 0x28e01e814b0192 0x21344c987cd1089 0x20e4406883b1092) (w 0x324051814b1082 0x196c14987e28173 0xb241778530818b 0xe6425187690e3a)) (q (w 0x20e401e8845032e 0x210405188150172 0x2e640685db0296 0x176c42088151145) (w 0x2e443180a31306 0x1adc2a340b98192 0xb1c00d857a81e3 0x349c28482730c5e))) (q (q (w 0x17dc2fd82e11b72 0x99c1bd81c903aa 0x151c2c3877a8037 0x21341778f9311ba) (w 0x3144258993101a 0x205400e801b0316 0x28c05c830d02ce 0xf406488410296)) (q (w 0x9b42f9837a81e7 0x7400d818b01e6 0xf40a58841102a 0xc3405c80c90146) (w 0x2e62fb80b88037 0x59c42688ed1c19 0x2e405188150036 0x268c02c89028037)))))) (q (q (q (q (q (w 0x288c15d8eb11a1a 0x6c1be80a30192 0x255c4bf87e68037 0x9c433e8d090456) (w 0x8ec41c818d038e 0x25541be817d06f6 0x28e00d814b007a 0xe3c1e684b90f51)) (q (w 0x342431a86c50cb2 0x16d42f088ed0876 0x2e62e388390bf6 0x2ffc0888f1901d1) (w 0x349c2f88ef909c2 0x344a05cc8410172 0x1a84639862f0af6 0x8ec7c280b90d4a))) (q (q (w 0x7440e980a302ce 0xcec3b58cbb04e2 0x3e1c0648bd9010a 0xdf40be837b0296) (w 0x21600d803d12aa 0x34244248d4b06cd 0x20e442080850722 0x5f413881d302ce)) (q (w 0x25541bd814b06fa 0x1502042c03d0036 0x330428287871a96 0x16e435288ed1a12) (w 0x2140ed80591986 0x20e4420827103a6 0x59c1bd823b0296 0xf44aa837d02fa)))) (q (q (q (w 0xcdc3e440858036 0x17d430a818b1b72 0x25541bd808504d2 0x21600d814b007a) (w 0x212435d809f0a0d 0x20e419f81db0fe2 0x122c087409f8476 0xc297892901d2)) (q (w 0x2ec2f38cc303fa 0xadc14882b50d42 0x9a456e8319018a 0x21419f833d013e) (w 0xdec1be816702fa 0xf400d8f8512aa 0x25fa00dc0c90296 0xf67b2893d0cfa))) (q (q (w 0x1c62042c63d1095 0x6240c28ced0cc6 0x36e204fc67d0192 0x2e3c19d40a39646) (w 0x2ee535818a8173 0x10fc2a586230109 0x25dc1248152810b 0xdea062c22d0452)) (q (w 0x356c42040f38566 0x43e497884a8213 0x318a088c7b51071 0xf642d9414b89a6) (w 0x362442541c583d2 0x75631b884a8393 0x228c01ec03d1ed5 0x7f621687f483d3))))) (q (q (q (q (w 0xe7439f8c450891 0x3b1c0f585e50dfe 0xf43f2879107aa 0x8664e4884a8423) (w 0x2234442827b110d 0x20fc128858484bb 0x184c1b688f084a3 0x23843d88589084e)) (q (w 0x3e7c4094269807a 0xaf64ca8fc084e3 0xc360b584f11f81 0x107218cc07d1071) (w 0xf44c243678eaa 0xf6601e88f686ef 0x2432032c06502c1 0xf41b34409807a))) (q (q (w 0x109e6d588b286cf 0x6fc13f82e312e9 0x124e03e8a64885b 0x112c22085cb0e75) (w 0x1dcc76384ef0b62 0xf43f387a3121a 0x138e6bb8d0889c3 0x342203bc07712ed)) (q (w 0x3e4c65f426184c2 0xf4424865f0d42 0x23843d8879b109e 0x5ec411884902ce) (w 0x17840a544ef807a 0xc5c3dd8c6b0036 0x9b42778d8c8297 0x2012277cd090476)))) (q (q (q (w 0x141e01e84cf13aa 0x245229ecd571099 0x9b4277816702fa 0x118c42545419a12) (w 0xa8e30d82a288c7 0x212a147c28f1095 0xa5442542938526 0x155631c884a852b)) (q (w 0x156a2c2c9191095 0x18cc425455b8c36 0x16ee316884a8b0f 0xdba1bac03d06e9) (w 0x186c150436f807a 0x11c630d84708543 0x150a2a3c03d0a8d 0x194c4254543807a))) (q (q (w 0x17ae32c884a8bb7 0x19e22f9c03d0ced 0xf43394623807a 0x18be01e86748c5b) (w 0x212a22dc45b1095 0x186c237445f88be 0x119e233884a88df 0x1842318c6311095)) (q (w 0xf43064611807a 0x18ce01e869a8c1b 0x1512307c03d0c1d 0xf429f4545807a) (w 0x18d601e86988a7f 0x212a14cc2991095 0xa6c42546378caa 0xdc601e83708537)))))))) (q (q (q (q (q (q (q (w 0x212a309c03d0c25 0x186c2ac463993ee 0x18f630d89ce8ab3 0x2912329c03d14a1) (w 0xf44874655807a 0x196e555884a8cb3 0x2cf232fca291095 0x2d2c42546638c36)) (q (w 0x19ce01e88e08ccb 0x2caa33ac03d11c9 0xf43554677807a 0x1a0e01e87e48cf3) (w 0x1f9a34cc03d14e1 0x28cc425469b807a 0x1ade30d8b968d57 0x212a35dc03d1865))) (q (q (w 0x186c5c146c59802 0x1bfe3ed884a8dcb 0x2fca39dcc3b1095 0x3284425473f807a) (w 0x1da601e8c988eab 0x212a3b5cbd11095 0x186c66c477599aa 0x1e1e668884a8eff)) (q (w 0x23a2015c02b1095 0x32dc42547a9807a 0x1ed630d8cf08f57 0x23ba3dbc61b1785) (w 0x32bc42547bb807a 0x1f6e01e8bde8f9b 0x212a3f0c9711095 0x374c42547e39baa)))) (q (q (q (w 0x1f9e01e8abc8fcb 0x372a330c61b0cc1 0x377442547f58c36 0x207e483884a9027) (w 0x298244ccba31095 0x186c62648a38c36 0x238630d8df291bb 0x212a472ce091095)) (q (w 0x331442548e9980e 0x23be701884a91d7 0x1c92479cbfb1095 0x2fdc4254725807a) (w 0x23e6711884a91ef 0x2f6a480ce1f1095 0x388442549038c36 0xf2e01e83ca920f))) (q (q (w 0x212a3efc03d0fbd 0x1bdc425490d9d0e 0x243e75b884a8def 0x3aea48ccc0f1095) (w 0xf4749492b807a 0x24f601e8ec8925f 0x212a49fc03d19d1 0xf477749659e5e)) (q (w 0x25fe01e899a92e3 0x29ca4acc03d12b1 0xf41264983807a 0xe4e01e8392849b) (w 0x3b924c2c03d1885 0xf47444993807a 0x266e7cc884a932b 0x3fa24d3c03d1cd9))))) (q (q (q (q (w 0x186c2ea49c98c36 0x273e30d8b228bab 0x212a07ec61b01f9 0xf447849d39fa2) (w 0x275601e8c8891e3 0x29a4f6c03d1dad 0xe5c42540a7807a 0x233e01e88ce872f)) (q (w 0x20a20aac61b02a9 0xccc42548298c36 0x4e009884a8667 0x1b5a384c03d0e11) (w 0x13cc42546d7807a 0x1446288884a89e7 0x212a07dc0fb1095 0x3cb442549d993b2))) (q (q (w 0x18ee01e863a93ef 0x3a9a511c03d1615 0x186c5594a298c36 0x14ce30d85329467) (w 0xbd251bc61b17b1 0xf418442f5807a 0x11ae30d846a8613 0x212a24ac4951095)) (q (w 0x3024425497b92f6 0x28ee30d8bec9473 0x3bb23e9c03d0fa5 0xf47634a3f807a) (w 0x291657e884a9483 0x212a312c03d0c49 0xf43ad44e589ca 0x11ce01e84728eb7)))) (q (q (q (w 0xf6a063c61b018d 0x39c42543db8c36 0xd0e30d834281cf 0x212a246c48d1095) (w 0x186c4c347038e06 0xb7e16f884a930f 0x212a523c03d17e9 0xf4405435186a2)) (q (w 0xffe30d83fe9017 0x2092524cc391095 0x259c42548258c36 0x293e76e884a92cf) (w 0x212a38dc71b1095 0x319442549c7938e 0x278e4f1884a94a3 0x2b224c4c9891095))) (q (q (w 0xf41814a55807a 0x295e01e8ad88607 0x2cda52cc03d1e09 0xf44024a61807a) (w 0x25a601e8968900b 0x21524c7c98f1095 0xa744254855807a 0x26f601e89bc853b)) (q (w 0x212a4f3c03d13cd 0x27d4425435f86be 0xbde01e82f693eb 0x212a399c7331095) (w 0x32a44254a659e96 0x29ae01e8f0a94d3 0x289a223c03d088d 0xf42d54a27807a)))))) (q (q (q (q (q (w 0xfce01e83f28b57 0x283a4d7c03d135d 0xf444a4a0f8c36 0x29b661a884a912b) (w 0x212a517ca2f1095 0xf434a49ef93de 0x86e01e821a8d2b 0x2ca537c61b1d99)) (q (w 0x231c42540b38c36 0x27ee01e89fa918f 0x212a326c03d0c99 0xf42874a17942e) (w 0x296e52d884a8a1f 0x28d2516c03d1459 0xf45004a35807a 0x83601e820c9403))) (q (q (w 0x662224c03d0891 0xf420f4199807a 0x107e30d8508807b 0x28a284cc671095) (w 0x3d1442540a38c36 0x4e609c884a8c37 0x1a0a425cd0910e1 0x72c44048718da6)) (q (w 0x19cc3eb4a719106 0x29de23183e694e7 0x295253cc6410c5d 0x12e43444a7b85d2) (w 0x2a0613f865894ff 0x2a0e34d854d1ccd 0x1e8c3128e0b0b5d 0x19cc3964a858d36)))) (q (q (q (w 0x211c4c6872e950f 0x4fc0b04a91908a 0x3642549ccb3027f 0x6443074a978afe) (w 0x61c16841918c22 0xb463b38408830f 0x1952550c4311cfd 0x9fc1ed4aa38a0a)) (q (w 0x1f0c742485f90be 0x2a9e13f8a58954b 0x1952554c3891fb9 0x1da46114aab82de) (w 0x2ab61688c548ed3 0x17c2082c1050115 0x2a1c1b7440d881a 0x2a1e05785548be3))) (q (q (w 0x1552557c95506f1 0xf7c6eb4ab184e6 0x2ad6175884c9567 0x21e41b9824d1dfd) (w 0x12fc41a888b100e 0x5b433986550e5a 0x213425f86549573 0x1414132826302da)) (q (w 0x91458a4abb8a4e 0x2af64038ac50856 0x356c55fc7930d35 0x2af421b86190afa) (w 0x5f46844abd9116 0x1c6467683250b56 0x22dc42d88af157a 0xafc42081850312))))) (q (q (q (q (w 0x17a42fb85f90bea 0xb8431f8102864b 0x1c6467681670d42 0x159a081c8410bd2) (w 0xc2c3c884211aa6 0x65c28283990d06 0x216e2f485f91072 0x216c4168aab1105)) (q (w 0x17dc1928103097e 0x149c28288411576 0x1c5c36b410392ba 0x20fc00485a11372) (w 0x269419f816d026a 0x9cc475823b04ca 0x32c05586df0c32 0x379c48388f90832))) (q (q (w 0x2574691810308c6 0x17a40c28189057e 0x20fa081c5230a4e 0x40c352432592e2) (w 0x40e2f487ff0bd2 0x1a2c3fc82e10435 0x186413289a5042a 0x6243f384210856)) (q (w 0x19e439b8599030a 0x17a4282895d0437 0x150a36bc103139e 0x1dec28286d70972) (w 0x10dc5fe45438ce6 0x10dc0b68542886f 0x149c2f4895d0b32 0x17a43528103139e)))) (q (q (q (w 0x291a081c1030cc2 0x12fc33a416d84fe 0x1a84426863f1082 0x4c35245438bd2) (w 0x40c2a185e90cc2 0x1b5e2a88a408a87 0x59c38c88890a85 0x19f44b94543857e)) (q (w 0x166421b46df8a86 0x1c5c5968dc28e2f 0x1b7c57287198bd2 0x86a36fc5430cfa) (w 0x1b7c596867d0bd2 0x195210dcdc30a0a 0x370c282821b0972 0x112c523421b8dbe))) (q (q (w 0x216e10d86608ff3 0x1dec23980131081 0x216c35285050ce6 0x241e08186df0bd2) (w 0x10dc009857d0211 0xb8c50183628213 0x201c4bf8245049a 0x1c343c88109147e)) (q (w 0x3b7c33c86830e6e 0x241c44588b7115e 0xafc34685f91072 0x50436f81030406) (w 0x216c35289f50436 0x27c2fa85f70bd2 0x24a469e85a2813f 0x19f42f481850d4a))))))) (q (q (q (q (q (q (w 0x42604f810304c6 0x24fa10dc3491329 0x1fa4742424d832e 0x1bc436887c30f3a) (w 0x3b2a21bc2e305ce 0x20e40cb87e98482 0x80c301843d0bf2 0x9dc21b86830f22)) (q (w 0x180c350863f0c4e 0x1b7c2f482030d1a 0x201e34187c10f22 0x166433d85791ac5) (w 0x76c420893f0906 0x20e40cb83ff137a 0x17e4282863f0cba 0x21d444f86a50d42))) (q (q (w 0x17a415f88070a9a 0x120e08185f50cd2 0x221465381db146d 0x220443688850a9a) (w 0x62415f85f50906 0x40c084869b0f46 0x220a241c661108a 0x86e6fd882d0436)) (q (w 0x47c2fa8d01086d 0xd243e989d705d6 0x1b7c101868d0c06 0x1e4433c86d90e6e) (w 0x120c10d86830f82 0x47e081809f0212 0x17d4350863f10bd 0x4242f482bf023e)))) (q (q (q (w 0x17d408d411f8906 0x47c2f486a10c7e 0x9fc34187c10436 0x40c084809f0906) (w 0x2ae4420411b8bee 0x24d42a2411f8026 0x80c08f421b8e6a 0x99411d83eb0a0a)) (q (w 0x14bc20185a30212 0x24a40c286a10922 0x1ffc04f86a50206 0x18ca04fc11b0bd2) (w 0x67416241038bae 0x21f45724109858e 0x12e40658aac8237 0x238c6bc89dd1082))) (q (q (w 0xe40b38eb10a12 0x112c14a8554823f 0x177434e863b087e 0x149c4218505023e) (w 0x2cb401c87b91082 0x14ac4a5816715ca 0x9940348092823f 0x9ac3618090833b)) (q (w 0xe408f819d0316 0x2b944a58b2d07ee 0x14a4003800502ce 0xa564aa83c8823f) (w 0x1bc05e815b0152 0x20ec2a18b431f82 0x14ac08f80c90cfa 0x257a037c00702ce))))) (q (q (q (q (w 0x9b41fb838f0072 0x179c20188b48153 0x47e136867d0712 0x20f425f87610aa9) (w 0x2b3406c88410036 0x147c14a88430196 0x2a405f84850922 0x1c4298882302d6)) (q (w 0x19f441d8543023e 0x1bc4b98cbd0192 0x14140b38005000e 0x9b4557816a80df) (w 0x19f42a18167197a 0x2a64b980c91076 0x3a416483a31e7d 0xf3433c80270e3a))) (q (q (w 0x9e75880cb0c2e 0x1e643e2864f0ced 0x11040cc86f30e86 0x18ec3e584230896) (w 0x195c339830b0eae 0x97c5988839054a 0xeb442186030d1a 0x21042fa84b915ca)) (q (w 0x1bfa05fc94b09b2 0x155c422869d0e7e 0x210405f85f70c32 0x12e42fa84d9078e) (w 0x14c429388430a0a 0xe3c4a58039033a 0x2b9429483f70a56 0x20a05fc1670152)))) (q (q (q (w 0x5640308d350d72 0x9a041c0930122 0xae46bc883b1112 0x97c59888391da2) (w 0x67405b80bf0106 0x2b944a583f70072 0x14ac1c7806f02ce 0x2b72013c0a90a52)) (q (w 0x20ec2a18aaf1afa 0x9c064867d0bb2 0x379a013c0a902ce 0x291c0658841087e) (w 0xb8431f865919ca 0x59c1bf837d18da 0x1f0413f88430a56 0x9c064883b0d06))) (q (q (w 0x1d4270406f8a4e 0x14140cb80131082 0x20e42383ad1086 0x3450e81231ec1) (w 0x8fc4da82c50592 0x1c3438e87730486 0x210c33c8409127e 0xde4170884703ca)) (q (w 0x211c0f2893f0476 0x256c19688168153 0x20c05440bf82ce 0x211c0f2850502ce) (w 0x1bc4cd80bf1072 0x2124064883b107a 0x149c294852b071e 0x18c458c406f804e)))))) (q (q (q (q (q (w 0x2e41ff84d9025a 0x2fc4488573067e 0x31b40e782bb0316 0x1bc00d837f06fa) (w 0xe3c064802702ce 0x1ad2037c5290a56 0x27dc5834083897e 0x4c4208083109a)) (q (w 0x149c0b3837d05c2 0x2a642485fb108a 0x20e4719811b017d 0x2c1467540b982ce) (w 0x19e438e80bf832e 0xc4331411f82ce 0x141408f88450746 0x2112018c849071e))) (q (q (w 0x112c1cd811f8bf6 0x210c41e80311082 0x10243b987670eae 0x22442dc8eb08063) (w 0x2e4018837d0a66 0x9c0b3806f0152 0x149c29480c91076 0x45c0ad40318a56)) (q (w 0x5ac018894a80df 0x25cc18a8f8c8153 0x35fc76980a9197a 0x32f4054816712e6) (w 0x220c0b7882c8173 0xccc05589008247 0x2ac20acc7750832 0x11e454e41998c7e)))) (q (q (q (w 0x178c7ac808e852b 0xad405282a08577 0x42a052c33d02be 0xbac1b840338066) (w 0xb1e53989f0856b 0x1f9a18ac0e3141d 0xb44250432d9542 0xcce420884d097e)) (q (w 0x21b21cdc57d0c25 0x57221bc8770b82 0x1022028c05100b6 0x39e4462405b8b26) (w 0x21242198a2a8883 0x25ca23cc8470fe2 0x1702028c16700a2 0x120e424883f1112))) (q (q (w 0x12a4236838b1535 0x1e0c73440ad815a 0x4ea1c5c43313f2 0x14c033808b0806) (w 0x14fa029c12d025e 0x102449a813b0a0a 0x4b409784b911da 0x56c46c817900a6)) (q (w 0x3e408088d900ce 0xc072817901d2 0x34241b340538192 0x406238801280cf) (w 0xc07280ff14a5 0x287c4aa43678192 0x3940bc8367022a 0x14e02980c90006))))) (q (q (q (q (w 0x39402980f714a5 0x1022029c0c90006 0x20f208ac3cf029a 0x4ec009865904fe) (w 0x294c06582e101ee 0x14c097812d02f2 0x32400180e901ca 0x24ea029c0c91076)) (q (w 0x3dcc52940e98636 0x3940bc805301ef 0x402029c0c90006 0x3302072c38d0a4a) (w 0x1de49f867900ee 0x5361c683df0dc9 0x3a2a1b3c0c102b5 0x4641e586c1069a))) (q (q (w 0x654553827f023a 0xfec3914119831e 0x9540b8411d83d2 0x1f7c2408e5482e3) (w 0xd3639582c714aa 0x9cc250843f021d 0x33c20486590ece 0xfee5718370871b)) (q (w 0xb12219c5051219 0x9cc11c818d10e2 0x7c4702833b1a6a 0x96c1bd82e1160e) (w 0x2152236c0c91076 0x28dc0988151121a 0x2c1c0bf81f1067e 0x3241bd837f062e)))) (q (q (q (w 0x213a0a8c46d057a 0x94c71e818b0296 0x212442381510476 0x10ac6e685f90bfa) (w 0x213a0a8c46d0fe2 0x23b40a582bd912e 0x25bc0c5825b02ce 0x208c6e6837b06fa)) (q (w 0x54418f8e731aca 0x8dc5d84151907a 0xc1c01282d2862f 0x10b45e940258312) (w 0x31fa183c34b0aee 0x4c486442d840e 0x96012877888db 0x1964556863f176d))) (q (q (w 0x95469b4471948e 0x158c4dd862a84ab 0x128621185448923 0x12a60fd81f51de1) (w 0x3072270c2ef1099 0xb3c406445d88ba 0x12c424583bc859f 0xcb61b5832c8917)) (q (w 0x142603d80790d81 0x3c228fcabf0ac9 0x280442640f1897e 0x14be26085468a53) (w 0x14dc1e883b10891 0xa361468e568a67 0x309229bc1f5146d 0x1b641b98371037e))))))))) (q (q (q (q (q (q (q (q (w 0x1e742c645438e6e 0x15ce43d89c88acb 0x22ca2bcc0d91bcd 0x11841c7458d8a9a) (w 0x5365d484ff029a 0x2b4a230c8c11165 0x12c214dc29b000e 0x119c05a459381b2)) (q (w 0x16666348678816b 0x19622d1c4031e71 0xd7448f45d784e6 0x19d40cc86588bb3) (w 0x14e00380528333 0x14da080c1011809 0x11a441145378312 0x3e2a234c83f109e))) (q (q (w 0x21244238df511da 0xaf615e88228bbb 0x56227fc46309fd 0xbc34b45e3853a) (w 0x197655f8d908bf3 0xa6440980e705b1 0x2d4c5a8887881cf 0x283233bc0d1093a)) (q (w 0x201432c84090c42 0x1b22067c2ef019e 0x1f7c21e835d05f2 0x1886339872d192a) (w 0xcc619780470661 0x19ee72780c113e5 0x25cc4a581670575 0x2b941fb8ae51a6a)))) (q (q (q (w 0x38041b4832e8577 0x1a0c33c86d30db2 0x171c312469d84fe 0x1ae61068a828d6b) (w 0x102229cc5391445 0x219a361c399140a 0x1a943b2456b8ad6 0x24b440646df8a0a)) (q (w 0x1bfe1dc84d08dcb 0xb8425c857d1a91 0x10f436d83d9122e 0xee416d47238ce6) (w 0xdcc1ba829f055a 0x1c8a16dc72d0ef6 0x278430847359f26 0x1f9c33985050f62))) (q (q (w 0x20323b0c8491f26 0xfbc3f347758a0e 0x10243ab84230836 0x184410782da87df) (w 0xbc15c441b8c26 0x97c15d42b981ba 0x2a44e2880484bf 0x20ec1778a43109e)) (q (w 0x294446640a98192 0x2a40b581670062 0x13ca15dc84d0a7a 0xef424588450eaa) (w 0x9cc4be80cb0d02 0x20ec23185550332 0x3e4a0ccc6790e3a 0x6643b28e191686))))) (q (q (q (q (w 0x19cc402877b0c7e 0x3f040b388170576 0x213429e80a905de 0xb2a054c0c91076) (w 0x3b613f8ceb01da 0x20340b3830d0151 0x23f438382c88153 0x14e02980088333)) (q (w 0x2a40b3831b1da5 0x2ea0b1c1630577 0x32ac15d816302ce 0x2a205dc1670152) (w 0x58e05d8cbd1afa 0x3744aa80330315 0x2a406c80528067 0xdfa029c0bb197a))) (q (q (w 0x42a15dc033042a 0x12ba177c31b0c3e 0x62c03687b90e96 0x14c00480b105de) (w 0x57c0b2804d0576 0x2ec65e80a902ce 0x250c65e404d82c6 0x136406e803480db)) (q (w 0xdfc73e8954806b 0xd4029806d0792 0x2a40b38ba90a4a 0x1b602680bb197a) (w 0xaee26c83c10969 0x59c15d82ef0075 0xee02980bb0152 0x12e46528aed1f99)))) (q (q (q (w 0xec085810d0636 0x58c054816700a6 0x224a01dc04d0a0a 0x141400986ad0a6e) (w 0x56c78f8d81109a 0x1b4064821504c6 0x2cb442781630066 0x32f40268167006a)) (q (w 0xdfc054803b0176 0x2b74652403382ce 0x374029403582c6 0x294c65e403b8152) (w 0x19a026c0bb0152 0xec25a839111da 0x127c41c8035020e 0xcc026831b0316))) (q (q (w 0x2ec65e81630152 0xd62338a868067 0xee04884070111 0x252c57285f911b1) (w 0x1f8c01981670a22 0x13644a5404d94b6 0x25cc3f1804d1752 0x16845d4404d8066)) (q (w 0x14e019894b12e6 0x103c2e384290c21 0x62a033cb2509f6 0x17d413587f31426) (w 0x37451480671092 0x19cc3d880230042 0x2c9427d840f042e 0x4c402686790e1a)))))) (q (q (q (q (q (w 0x1cc11d807f1072 0x1ac04980530116 0xbc0b3897311b2 0x1360198ae51296) (w 0x103c02686170b49 0x136c0298b2509f6 0x2364035808b0126 0x252c017816712e6)) (q (w 0x1ac0b0803315ca 0x25cc029816711b2 0x136019894b15ca 0xe3c0c583a51341) (w 0x22a029c06b00d2 0x44c06180530c3a 0xbc02682b9021a 0x252c4b98ae501ba))) (q (q (w 0x1f72026c03302ce 0x252c0198ae502ce 0xcc4a540678066 0x434061805280db) (w 0x2b9401782b90226 0x59c033806d01ba 0x14e01989730066 0x9ac0c580c102c9)) (q (w 0x59c0178093033a 0x2b944b988d900d6 0x4fa033c03300a6 0x22c002800306a2) (w 0x2b944b9806b02ce 0x2ee03989588153 0x103c10b86a30bdd 0x17ec2bd83e90b76)))) (q (q (q (w 0x2a441d80bb108a 0x55407280670b4a 0x1340028003164a 0x8ec011802109b6) (w 0x22c03f88390126 0x23640358167005e 0x14c0198ae512e6 0x2b92010c0331296)) (q (w 0xbc4a540238066 0x2a4a011c0330046 0x17143f185870676 0x213c56b88470686) (w 0x2a2c21080030d4a 0x8ec20284070d2e 0xae408981cf134a 0x18742d0838f0076))) (q (q (w 0x43406183f71092 0x25cc4a5802301ba 0x59c0198ae50042 0x1684545838f01ca) (w 0x37408680c3000a 0x25cc4a5802302ce 0x20ac41f40238066 0xcc4a0894a8077)) (q (w 0x10243b98810809b 0x10fc2fd884707aa 0x1af442283a7096e 0x1a946eb884f1086) (w 0x136c42684b901ba 0xfdc424840511ea 0x59c4648ae509aa 0x25cc01088d9080e))))) (q (q (q (q (w 0x14e019894b0046 0x10fc41d816d10b9 0xe9c514804d035a 0x1af431688450afa) (w 0x213c3e58a430c82 0x144431e86a90ce6 0x59406080531526 0x23d420384051092)) (q (w 0x135446c884d07ee 0x8c25c88c909b6 0x844a5897315ca 0x8601981670006) (w 0x8e01989730eee 0x244c026cdfd1089 0x20e4039823b12b2 0xfdc12f808b0126))) (q (q (w 0x84004806102ce 0x2b944a5803912e6 0x1cc402640538066 0x239c02f404d92b2) (w 0x34440268073107e 0xcc572897300c2 0x124c33d899e809b 0x14c424804d1072)) (q (w 0x59c13f86790e1a 0x840048061107a 0x2b944a5803912e6 0x674053404d8066) (w 0x249c0c583a30626 0x284c5f484b50226 0x59c026883b01be 0xe429288d90a42)))) (q (q (q (w 0x271c572894b1752 0x84004812f0046 0x24da026c03312e6 0x36405e8ba911b2) (w 0x252c0118525009a 0x8e0198ae512e6 0x1194095848f109d 0x1402026c03312e6)) (q (w 0x24097884f0a4e 0x25cc0108023009a 0x28a430040238066 0xf141dd8e4f038e) (w 0xe4045808907ee 0x30c78b838f0316 0x15c1f084ff0182 0x184028812f07ca))) (q (q (w 0x13442780090a4e 0x25cc4a5802102ce 0x136011803315ca 0xfdc11d8ad71091) (w 0xe404580890842 0xf847918847071e 0x59c03083e500ae 0xcc57289731296)) (q (w 0x2ea401c87b880a3 0x2405e815f0a4a 0x252c010816700a2 0x250c0198ae512e6) (w 0xcc4b98023009a 0x27f41c740238042 0x20f45358846809b 0x26541b48a8080a3))))))) (q (q (q (q (q (q (w 0xe442248dfc80a7 0x841d588430842 0x16da02fc0230776 0x210c2fd88470eca) (w 0x1af4422884f087e 0x12e4427834b1092 0xcc4a584db109a 0xfdc46484b70d4a)) (q (w 0x236420284d515ca 0x4ea033c0331296 0x59c03380d901f2 0x17c41e89730046) (w 0x19e019894b1192 0x14a03fc45b0959 0x12b40658485052e 0x30c03f8167096a))) (q (q (w 0x2d3441d83f700a7 0x2b944b980611296 0x8e441c407f8066 0xd1c0ca8a1c8153) (w 0xf641b78839037a 0x2ee01f823b1c9e 0x20e442385fb1055 0x224039807d1182)) (q (w 0x4ec06080f50176 0x20f44a581671092 0x2b944b980611086 0x10243ab86730e5a) (w 0x213417582c90cb2 0x19e438e883b0196 0x38b46bc40bb8842 0x6ca043ce4f010e)))) (q (q (q (w 0x13d411c83d51bfa 0x3d40ae811700b2 0x1f40438089006e 0x25cc030894b02ce) (w 0x11fc37f405995ca 0x91c1ec853f0ba6 0x21243b2875d1606 0x213c1a580591072)) (q (w 0x1dcc05d8669121a 0x19cc204877b0f62 0x3ac4218421092e 0x2403f894b169a) (w 0x10fc25a883d0042 0x19c25681010cc6 0x14c011805f0066 0x25cc010800900c2))) (q (q (w 0x2d3441d883d15ca 0xcc4a5805f00ce 0x14c06c84b480a7 0xcc4a5805f00ce) (w 0x1dfa029c033107e 0xbac41d80df059a 0xcc01085fd107e 0x19cc3e5806d1d1e)) (q (w 0x1664268641108a 0x16402fc5f51091 0xcac5814059909e 0x211c2a681cb0c4e) (w 0x190446a87bf0f42 0x213c02c8033109a 0x20f40118843108a 0x189c32287f680b3))))) (q (q (q (q (w 0x2d3441d827f0326 0x173454f8391072a 0x1a0c3c8854d0b96 0x19e2a683d50b5a) (w 0x17f441c84290075 0x210c03388470066 0x23543df87a1109a 0x1b4019883d108a)) (q (w 0x16b201dc8490046 0x211c2a683d513c2 0x1e8442180270bea 0x3042033c84511aa) (w 0x15341ea85ad0b8e 0x1ac4218167108e 0x2cb45eb897315ca 0x19c01d84d911b2))) (q (q (w 0x211446a87a100b2 0x14c011803312e6 0x36410c403b80da 0x213c35e884880b3) (w 0xf8c20785e10bbe 0xf544084067909a 0x12e446c8067108e 0x2114204877302ce)) (q (w 0x19e0198ae500c2 0xf0404587ed1411 0x19c03ec4b50756 0x14c0b38ccb087e) (w 0x18401188430026 0x8403680590012 0xcc572803b12e6 0x1cc4ac883880cf)))) (q (q (q (w 0x24c045823b1c9e 0x1fe03080c101ea 0x19c06f883b02ca 0x2b94422800900c2) (w 0x25cc029802102ce 0x16401180130066 0x20ea01dc06d0076 0x32c06f82e11502)) (q (w 0x1ee41df88290d16 0x3bc1c480390cc6 0x25cc0108013002e 0x59c4a584db15ca) (w 0x358c49640178066 0x20ec54082e1018e 0x8441480cb01be 0x24dc235406789b6))) (q (q (w 0x36405e89911996 0x2b944b9802100ce 0x20f4019894b09b6 0x20ea033c0230076) (w 0x1f40b380df00fe 0x16400480610276 0x8c010801700ce 0x211441e8ae512e6)) (q (w 0x59c029894b09b6 0x56a00bc03b0066 0x3640b384b10162 0x208453a403b817a) (w 0xec26d884d00cf 0x20f4427806b0026 0x8c0198b2d071e 0x24da01dc5051322)))))) (q (q (q (q (q (w 0x1ac0b2406d89b2 0x59c036838f0076 0x2b9405e899101b2 0xee01989730066) (w 0x191c123824f03d9 0xb1c1ec84010412 0x20ec13f86b31606 0x14143db857d0642)) (q (w 0x17dc4248f930696 0x20f41a58a75109a 0xec004803f1086 0x2cb442785050042) (w 0x5c01180130d6e 0xcc41f803312e6 0x8c0b3813a802f 0x5c01989730076))) (q (q (w 0xe3c10b8c10807f 0x23c01b80390316 0x30c43f87ed0116 0x18400b803f0182) (w 0x59c4b98ae50012 0x14c01180210066 0x1fb408240178076 0x25cc0b3887f02ca)) (q (w 0x19c009403f95ca 0xfc2828b2d109e 0x8c41e84d900a6 0x2403084db109a) (w 0x2b944b980210076 0xcc4a58033002e 0x23e402b8f34802f 0x15e45d480090072)))) (q (q (q (w 0x118c27f8639147a 0x252c01081670262 0x5c0198ae512e6 0x18400981608047) (w 0xee00b8167025a 0x161409480bd0169 0x252c00b80210012 0xea01fc03312e6)) (q (w 0x25cc01f8ae50046 0x2bcc00440238066 0x840b380690ade 0x2b944b9894b002e) (w 0xcfc00b403b8066 0x14e06f8be8807f 0xcc4b9812d007d 0x1f5435b403f802e))) (q (q (w 0x2b5c0cb884f108a 0xf0c029883b127e 0x25cc4a5801702ce 0x1084011803315ca) (w 0xe3c201887e8047 0xc8c42480c30046 0x22c11d826b039e 0x1544cf8839108e)) (q (w 0x76c0fb81fb00ba 0xd9c0c58037007e 0x252c00b8167025a 0xec0198ae512e6) (w 0x238c0e783268047 0xd9c0ae818b006e 0x2409480d9017a 0x5c01081670046))))) (q (q (q (q (w 0xcc57289731296 0xa4422e40238076 0x24dc01b838f0316 0x1ee409480d9017a) (w 0x184035800911b2 0x25cc572803b0046 0x8401981671296 0x1b6c40d4017802e)) (q (w 0x5c345892d0972 0x82c319402185c2 0x183430781830a76 0x19245ca8c7b0e86) (w 0xc2c347860c8047 0xb9431680230862 0x25843d887cb05da 0x12fc34c867311e2))) (q (q (w 0x774160832e8047 0xc2428486c913ca 0xdb417382e306d2 0x40c1c340338e1a) (w 0xc0438f872106a6 0xab415786348077 0xebc2a3403b8076 0x145c72888790946)) (q (w 0x3c00887ba807f 0x11c0248a40801f 0x11e0f888388023 0x2572029c509192d) (w 0x156486897b0b2a 0x1ca416582730109 0x13a432a4057832e 0x1b61a3837280cf)))) (q (q (q (w 0x292203ecabf0e51 0x1cfc421407f88be 0x2d52042c841108a 0x2d44289842513d2) (w 0x19543d487631272 0x1db2043c6830d36 0x1afc4244089882e 0x22e41f884d1112)) (q (w 0x1ea2047c6db1155 0x325c31040938862 0x19cc39683068163 0x269a05ac699129a) (w 0xd2c1a640bb897e 0x31e2bf80228187 0x22bc45b84290eb5 0xaf206cc8a5117a))) (q (q (w 0x23b429440e59f26 0x2ef42f088f281df 0x8f42a140f589be 0x406574855281f3) (w 0x2e1a081c197101d 0x184a07cc67901f2 0x1512082c42905b6 0x25a2083c4230a2e)) (q (w 0xbc4368810b82e6 0x3d3c755410d820e 0x412034c17700d2 0x1cb403681058f62) (w 0x14541ab8c2280db 0x4ee22180088253 0x4fe23185270ed6 0x18fc2d7854b03a9)))))))) (q (q (q (q (q (q (q (w 0x5560f0880b0ba2 0xf20adc3150361 0x1454250403d8c7e 0xd5c0c186d10e86) (w 0x58e518883882bb 0x1ec426384cb16c5 0x299c2638b6282cb 0x5b621486db14be)) (q (w 0x20e20d9c28319b5 0x17442d7415b82b6 0x3af452041bd83c2 0x1f1c742832b0b5e) (w 0xd141a386d10f5a 0x19720e3c6830f82 0x10f40e381c10372 0xfd20dcc54d14aa))) (q (q (w 0x141453a41cf841e 0x78607181b083ab 0x7b636887c71255 0x297c25c85050e35) (w 0xd743ef41f1853e 0x1b6c0b28c488413 0x130c13441658ce6 0xdd2107c0171082)) (q (w 0x2045ae4239849e 0x1cf437983b10772 0x8e617382388103 0x6ba070c0e10431) (w 0x1b1402a41af89ae 0x8d609782348433 0x4ea12fc4591581 0x7c425c85050fc6)))) (q (q (q (w 0x98e23186db14be 0x118c2ed86c50ae9 0x176c362856c84d3 0x106c3ef426b88c6) (w 0x2c42141c6730f62 0xa5e5448a0b087e 0x2b0a15cc9c50c4d 0x244c42342bb8c6e)) (q (w 0x94c08d818a8583 0x59c1c0825704b6 0x2e629380b88237 0x28a2129c63f148d) (w 0x149c35242578722 0x96c70d850084b7 0x10fc12942cd8a4e 0x24e265809284a7))) (q (q (w 0x31e00b80c71081 0x9e613c834f0795 0xb6e32c82e11431 0xbbe42785f71125) (w 0x102a178c5c70dbd 0xc064228a910a9a 0x37d43f388510c21 0x19cc3d888ed1092)) (q (w 0x65c10689b0860f 0x1e444228a910a9a 0x79434c87a10d06 0x2124734884e841b) (w 0xe2a184c8430fe2 0x2fc41c430d8476 0x19e438e883d0bfa 0xe6449940bf908a))))) (q (q (q (q (w 0x12f425d842914be 0x2fe2fd80be862b 0x215218dcf930a51 0x11942c943219f26) (w 0x2f3416d839a8647 0x1d5c2608677101a 0x12e433987b10812 0x19142e686d085b7)) (q (w 0x189c23e899d0e8a 0x15fc049819316ce 0x9fc4c686db14be 0x20f44228849109a) (w 0x19cc3d88409126a 0x1e8434187c10f22 0xcae42383278d32 0x3c0ba4343817e))) (q (q (w 0x15b4420890b097a 0x189c315863f087e 0x263425c81c516ce 0x212413f86db14be) (w 0x24d43ab883d108a 0x1e8434187c10812 0x211c1a181758d32 0x5d41934343817e)) (q (w 0x208c0328954864f 0x2a9c0a3811706fa 0x242ff88391236 0x9fc33c86d90646) (w 0x14ca032c9110a0a 0x1d5c42180750e72 0x14f4032834f8812 0x1b6c52f80930972)))) (q (q (q (w 0x24d44248f93109a 0x20f424b855d0812 0x19605f88470686 0x196032831b1081) (w 0x2c1c16682611f21 0xdfc1be88230476 0x7945538147022e 0x211c2ff88391236)) (q (w 0x1a643d086790db2 0x297c7c9883d04fe 0x51e20489351092 0x210c1a783b11a35) (w 0x3e4c36d8a5f028e 0x24d43ab88471092 0x297a0a3c55d0812 0x3e4c0a386db05b6))) (q (q (w 0x19441e827f1092 0xd0c05f8409126a 0x36dc3ac883880cb 0x211c41e86790e1a) (w 0x832032c065017e 0x1f0413f83cb0602 0x2fe34c87a10d06 0x7c442141478bee)) (q (w 0x280449a850b1082 0x211420487e702ca 0x3e4c42485a71bfa 0x7c418a884084c3) (w 0x213c19086b105b7 0x1d5c49a8505121a 0x213420486db0fce 0x21144248f9304c2)))))) (q (q (q (q (q (w 0x194130c5a71bfa 0xc5436d43018bea 0x34c02b805a8687 0x1ca44f389eb0202) (w 0x1c742d381970732 0xd4634187910cf2 0x144409f8323026d 0x263c282884109fe)) (q (w 0x1f9c50084b90a7a 0x1d8209bc84d0db6 0x60a09fc37f0476 0x19ac72289231016) (w 0x299c52f85c90b16 0x213442789df0db6 0x102449a883d1092 0xd9e33987d70f62))) (q (q (w 0xc0409f836f908e 0x7408e884086e7 0x39cc4228159160e 0x20e42ff8a1b12b6) (w 0x208c27887f106aa 0x21247c9884f039a 0x1941b980c9107a 0x476180813f108e)) (q (w 0x13c43f8830d06fd 0x212442186f9109e 0xc0408e836f108e 0x3a4498411d827e) (w 0x32442688450606 0x3240ac80e98cfa 0x4fe2fb8557013e 0x3a40098a511ee1)))) (q (q (q (w 0x3a604f813f0bee 0x21345df861b15b9 0x75c25c84bf101a 0x5644208859010e) (w 0x32427385f70aae 0x213209fc4090ece 0x1fc422a84f108e6 0xed421584770242)) (q (w 0x1d3444d863b1ec2 0x4fc42187650d62 0x10243b98935020e 0x474074883d109e) (w 0x1f9a032c0650602 0x47609b80e98866 0x90c11f8cff12a1 0x1b6428b847d0772))) (q (q (w 0x1b6c3f38a2b0e62 0x213c42481e50cf2 0x212441e811d0243 0x1f9c1788624823b) (w 0x7947c9811d1086 0x1b5a08ec83d108e 0x391420883990f16 0x280425f8473010e)) (q (w 0x4fe204893514ce 0x19606480651075 0x2752043c74d010d 0xbc62e4823f8a36) (w 0x21244268165023d 0x47e34685a71f26 0xc8c4b1825309f9 0x12642a7862a84a7))))) (q (q (q (q (w 0x12f43a18bad0f16 0xc7c1298841062a 0x24bc28c8843023e 0x1d5c25c81791046) (w 0x1a0c3e08409126a 0x3e4c3f3847d0a0a 0x47e2d388490db6 0x5ec28e8df504dd)) (q (w 0x1942129c8490282 0x32c5238e01055e 0xe4425684b5087e 0x14641c38bad0f86) (w 0x19cc13f82531046 0x1c7420487570972 0x1b6c3f3847d0cf2 0x371418342539092))) (q (q (w 0x17f441c8253125e 0x130426684cf1082 0x3e4c346811f101a 0x212436d883d04fe) (w 0x25641d0411f8b4e 0x20e46fa8d09005a 0x13342fe8749175a 0x203404087f10982)) (q (w 0x2e9c358851702f6 0x169c08f884f057a 0x24d43ab86dd00ca 0x11f433987b10812) (w 0x212436d8f930fce 0x385408c884a805b 0x1940be81791046 0xc9c33c870d107a)))) (q (q (q (w 0xf2040c02d108e 0x17fc41c86a303ca 0x1304266834f007b 0xc9c2ae8081101a) (w 0x141442486db107a 0xb44238f930fce 0x1bec17081088103 0x20340b9868b0aba)) (q (w 0x145c2be81c102ea 0xd9c0908731174e 0x211c040884f13be 0x24d438e87b1005a) (w 0x19e433987e70972 0x3e4c13f86db0812 0xb6032883d1092 0x3e4c482408184c2))) (q (q (w 0x5640bc86f88213 0x2ec4d388410a7a 0xb403280c90d1a 0x213404088490aae) (w 0xbc46e240bb908a 0x1f5c05d884f08f2 0x213442286730afe 0x211c032883d1092)) (q (w 0x20408e40bb8102 0xb405d85ff1072 0x1f8475284948177 0x17fc08e88388233) (w 0x3244cd81190aae 0x2ee01680bb0102 0x14bc08ec1591081 0x5ec4768309023f))))))) (w 0xbc45d38823101a 0x32441e8849109e 0x102433989350fae 0x1218aae))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(7,517972787932028935),(8,58830448975883),(9,121510666362994),(11,1761313),(12,869291496448434329),(13,139102583791803),(14,117659959230487),(16,9187559540175703318552),(17,37783396483986937757491233),(18,1121499123834781831),(19,139104395960353),(20,132504104665268),(21,9187577556224219463794),(22,8855306452370966634528),(24,1139532214712901665),(25,8783060804373066053655636757192722),(26,1098996516981465202),(29,517249969341377562570371317442498569502744),(30,626467483462038907913492717623),(31,1010265470147132339188943552534),(35,102815948431406),(37,37783101223482419254255630),(38,968390482211733654),(39,1121499123834839191),(40,1053944571412996122),(41,2398310943704054120463),(42,9335174024612539990130),(43,886458763679773548573985464342),(44,1035946122064060530),(45,47834259308566),(47,1925232),(49,616559730283776518244101374091),(50,106115355639840),(51,9334597485234819104800),(52,596753294007457792766359249038),(54,1020098864315165348950557720608),(55,720662261975318555),(58,15705260107),(59,8486322008206633984042),(62,463924643527843887),(63,1121520566727778418),(64,8855495607408371621920),(65,544997684231725112),(66,1035947775424880728),(67,4612199477169258807328),(68,109412398870107956041015311),(69,9150666030035837321248),(71,1080990361251938336),(73,66528037380128),(79,139104395567159),(81,626470506292979724547169566835),(82,66497819980831275630149747),(83,1117024664419754118),(84,792727004046802990),(86,75264487744113822135902359),(88,117270416733608749864181792),(89,950359589014364275),(90,309519770349661499355042267168),(91,139104932995244),(92,139103053766689),(93,9335133471322956816416),(95,70730646467702498093621295),(97,309521281802300121991927521312),(98,747788327763868571996120236046),(99,4612231016111619366945),(100,1581239),(103,4464630028179209642009),(108,74962256307231160689164375),(112,1035946124077326450),(114,138554572505120),(115,102816686727282),(116,1139547602573459488),(118,93695994037013331371630617),(119,1117024658647605280),(120,1585333595127021600),(121,106115020251312),(122,76473745627640326176055410),(123,1085473623807074457),(124,2535583470432674313464720629514272),(125,102816619257970),(126,7505115550093174195750185911320626),(128,4206335084793312657414),(129,886440030384621484786141552687),(130,1020098864315165348949819490336),(131,193522435727392),(132,136355548692512),(133,15054128499940405805081),(134,871547568987104129643635277849),(135,1139547609016713330),(136,1121502422168338478),(138,13623754766),(140,76473745587089785239273586),(141,106115221544993),(142,8338914711901907599446),(143,7139967795578696613527863838375961),(144,41875550224955185138838450070390399008),(145,1035933477881298977),(146,2139948428184489377798),(148,34155585822805895554670621),(155,5132063718713599124967306482548768),(156,824258247879999602),(157,8634067138824708964486),(158,3383607),(159,309521584033727994707084394528),(163,72846414225980688825770031),(165,9335174029558597247157),(166,581898015048859899945064489075),(167,76473708774696121416556696),(168,136902151102522),(169,8855473083357954695207),(170,940943844211168035737010921517),(171,891425033308082321392344514600),(172,8338914727845095194738),(173,69521167565563016778768430),(174,7139616176175051037652292101996573),(177,792724803412148267),(178,37481165029084381049389088),(180,85772108693537),(181,10470228001),(182,911230258961503497657531555872),(184,8707705472140105195665),(186,5050914273258769705557290054508576),(192,1504264402646474766),(193,222104838832168),(195,9335174029561080242357),(200,7464223873909382567510261274902572),(201,13208413748962376736809),(204,255032575083620988169172074518),(205,1121502421430042769),(206,72845455256526777952116872),(207,6125540256393235927987932551790632),(208,100616656707630),(210,1121499123834757255),(213,100617059360889),(215,75264192600716640523985070),(216,126456119214201),(217,2332732137901609417499431710023690),(218,1035927981531652239),(220,492749472769627473792103545255422111186976),(221,1612345298024603689),(222,13356005718149585920045),(226,1630361895557357579),(227,492749472769627473792103522737424108576808),(228,9298276030114096889970),(229,13355960682153648021546),(230,37783101309046964621672477),(231,37480722275687667914407976),(234,995364245246730300),(235,1540278906014588953),(240,1035946124077359225),(244,56630755123222),(246,7626493056676983223108830841110568),(248,106394143082208534408863776),(254,4169428079252425007121),(260,562985690770808864),(262,579425456195496312895284109359),(263,544997682218278945),(264,145657968840508864789447987494046799118346),(268,9335174024612539981938),(269,176477790928928),(275,11142342363015744405542),(279,119857236893723),(281,1540357522304196690),(282,986401031759044747),(283,102816082436129),(284,11806425149669825126432),(287,1711436585125765149),(294,463901001410535466),(296,1080969473349320736),(298,6457139642003507781767),(299,1044962118283976775),(301,139104060399773),(302,623994323982949520452337795132),(303,9187514497032605311176),(305,106393552768345844042571808),(308,9335174030110098120818),(309,9335174024062784168050),(312,105563317084184),(316,4612203991212367454255),(317,4612231017211802509372),(321,36271944012010680419221536),(323,36272091640008663909163026),(326,6863017558367844589683),(327,100617462112370),(329,102816485367922),(330,12618036868312149450837),(331,7505108120034717828284770050531426),(332,102816619585650),(333,828762947018973298),(334,1017931725836279922),(335,193521630511136),(336,819754100241612915),(337,837768498751094899),(341,108203325485551235583762519),(346,11806461178467179749408),(348,13651730146204790308914),(349,1121513417552896114),(350,138548934737952),(352,11142887295272188502030),(355,563012083009683516),(358,109417121713999877736587306),(359,1585403418477559840),(360,343),(361,1121499123901980838),(365,479173072660413885848030028012487443161120),(367,102816619323506),(375,138554170466413),(378,1072111387911702669827462397966),(379,292759817054060569),(381,9335043359741347110937),(382,12618090917005437362198),(383,842273746907775115),(385,963870386016952423),(389,66526628208720),(395,102816081780769),(396,79724190720046),(397,136355548684320),(400,138554573013024),(401,986407080079597715),(402,1116998272918454304),(405,614090803668837650773112709152),(406,34155548983360943664037937),(408,1414163272303001611),(409,136353803812886),(410,4464512927989479342120),(412,4237642504136466491769222900821201007961079848),(417,871610737132287133914820698144),(422,309521281802300121991927529504),(423,4746623621454148534369579375919176),(424,71028598223926864126599215),(426,4612194984013112664081),(431,76169078846690581281251389),(433,37478951172067865624117276),(440,1441187618913452064),(442,1441187618644951072),(443,11806425149670160793647),(450,1585335794216992797),(454,626472919716927443170583044121),(457,47833655017494),(459,1017933924591100018),(478,9150553451042148909206),(485,481918149437308975),(488,213311497658440),(491,1053963273782313164),(492,62129386946608),(493,70730646814484620961644594),(494,36271648796553706417479720),(499,1053962723422060682),(502,1630361895557537869),(503,5167644686),(505,2535598340221989594370845293576240),(507,132505379938449),(509,123624471534788698534379552),(511,842273197487636595),(512,562985691509047338),(516,428),(518,1080994218401693837),(521,9335174026812032729202),(524,1017933926738837618),(527,76473708756678421083684979),(531,9150666053128802877545),(534,32038784983802034270830602),(539,72542633564303475236790304),(540,626472924144785604036578148466),(541,16107839632),(542,35737886392352),(544,1135043459901522009),(545,1053963273782313099),(546,53199119357155448965939336),(547,4243233078744349106190),(553,1135043460170186784),(555,6937411062853300212682059015684176),(560,100954161428880808236154894),(561,120410953375858),(564,96723363592960381536296992),(566,1139547609553887346),(567,963886882650996851),(568,616528899539132577154924429334),(570,990912328639144093),(577,9150666030035836985376),(579,824256599686324359),(582,70730241089731879131857010),(584,61484056442545548688442607980019204146),(586,1139547610090717298),(595,164378196393990),(596,71031291813405979613388946),(597,1053962721878532243),(601,6899911046515867697290),(610,109414686451030577359183970),(612,9298023770806375309376),(616,36271058496239748084465688),(617,136903762043084),(622,106394770402125176441339936),(624,136343267500057),(625,869293696007659535),(626,132503701987442),(629,864793943195303969),(631,9187347842953120178191),(632,1121502420826038417),(635,121510397894811),(636,111225787599529898595065903),(643,1139477229869465625),(644,213858165866511),(647,563008783401017429),(650,224306613780509),(654,37480131907821365445066780),(655,57181517660198),(660,136345280970784),(662,12765664862997775466522),(663,1585314902959194137),(664,139104395559032),(665,1747455485533708377),(668,4243161013453393764378),(670,16644243545),(671,193520221225040),(672,7121258461302024953871),(674,193520221159456),(676,309519165923766793322409361440),(684,15436898419),(685,15705333875),(687,1135012669683376192),(688,139104395944141),(690,15053047625036465766440),(693,8855274924974552252467),(696,114852565094406983399596061),(697,623996742055949712130306867288),(699,11806479192865622130720),(706,842271545871089778),(710,8855491060922825105507),(711,36271648864101102147436584),(715,106115221495953),(716,30790016876566),(717,11806425149670160719904),(721,8154384206473894936712),(725,3948067150367910387726),(734,15906463915),(736,508942495779250208),(743,109412398879118454434881627),(746,569508639911113083534869594227),(747,98410049232918),(748,2535600813684069037527286506037300),(749,139104933027954),(750,13577938677313427341359),(753,8338914727844826472562),(754,17531121683048928624328710),(757,139104664330354),(758,15533194368767754649647),(760,35738154893360),(761,1693419988130136120),(774,1657386792527921232),(775,1657386792527921200),(776,1657386792527724592),(781,1121515066619011186),(785,1693419987324829752),(786,59380809293866),(788,68725382578205),(791,1693419988130267192),(792,134704335839346),(797,128657490935890),(806,2535598340524442603861469882122289),(809,3247018814125625311254),(810,6174736416),(811,3506368),(812,30790016974870),(813,1139547610761887858),(815,842273746773524594),(816,1139547061341233267),(818,1139534964968824946),(824,4132543599405718667321),(825,413),(826,66528238829624),(827,100948737433087447025508375),(828,432),(830,139104932995265),(833,420),(834,1558374124333269083),(842,2535600816102105108162437013962792),(843,7564079388915934544008),(844,416),(845,424),(846,34759015656392788417978390),(847,34155991687204313848217632),(851,9335169523761758757043),(853,124259646742642),(854,563016481593196636),(855,544997684231667760),(856,68725584298016),(858,130299309285418),(860,307043890308155370335036063782),(861,7707625170669437038695704552898632),(864,213856219643910),(865,56630687907854),(867,435807185773817442327222927495),(868,213308745809960),(869,34456525915544702910005266),(870,222652312666118),(871,224851335921670),(872,224853617901608),(873,3449143),(874,563016481458970716),(876,3547451),(877,7584022560),(880,1058466323049701515),(882,1121523864993988632),(885,6825804264612324302880),(886,216057524879400),(887,218256548134952),(888,220455571390504),(890,3187043),(891,1139547609419415666),(894,3186987),(896,16980475997),(897,9187464955233519591538),(900,463901001343385614),(901,136902151151792),(902,3547439),(903,3186995),(904,213310893555784),(905,168776242905094),(906,4169360513163453653024),(907,9187564045973415370897),(908,9335174030107010637969),(909,8670960626972531286130),(910,3547447),(913,508950742720446496),(914,32989308665882),(915,1693419988129865753),(916,13208332681419566800943),(917,563013732679901244),(919,13355929156955920621615),(920,68727060914224),(921,76473745564587181741637746),(922,1080926037338357792),(923,3547457),(925,986399381619105906),(928,3318099),(929,222656742391880),(930,224306009833544),(931,136902151069856),(934,68725584363552),(936,3383631),(937,139104395862189),(939,3514703),(942,1657386792527601711),(943,3383639),(945,3449175),(946,16913219677),(947,3514711),(948,1012731670370267162274479472665),(950,13356005721448725102666),(951,3416411),(952,1657454962584068143),(953,3514715),(954,1139494276729069600),(959,569508639874179046496250413171),(962,986403780672577675),(963,1017933926738862194),(964,34456525915544702910005271),(966,4237642543515028428393852329292736487647207468),(967,3383655),(968,3449191),(969,3481959),(973,68727060299805),(975,3383659),(976,3416427),(977,3481963),(978,34456636623030742931537938),(980,5906235424),(981,1121520564580032626),(983,126455515504777),(985,13651153631026661179442),(986,569508639874179046496250486899),(989,517972787932479526),(991,3416435),(992,3449203),(996,1139540460647653546),(998,102814673166450),(999,33853797224871843798065196),(1001,11806208973589243494429),(1002,1139531115805499549),(1004,1085473623806967841),(1005,63779392733266),(1007,35738154827808),(1009,986407080079450226),(1010,1099002568590942322),(1011,6174670880),(1012,487304290122605574295806762269036482232358),(1013,1085473623807066145),(1015,981870490338172944),(1018,9298239943588489093232),(1020,522480784801194034),(1021,105565331071033),(1023,139104932954226),(1024,277330306866150151540777033775),(1025,1080943082922696719),(1028,435807790716356108556700885127),(1029,14020088509751536082989),(1033,842274297670066290),(1034,136353804386393),(1036,76473745654655874479030445),(1038,1121502421832769696),(1039,102816619511922),(1040,105561505374267),(1042,8080637785666051260531),(1043,109412398870107955571154991),(1045,9150666050919712956463),(1049,1121514516997619865),(1051,131957100691503),(1064,16979435613),(1065,183626025746502),(1066,138553095487520),(1067,183626025746446),(1068,15435751495),(1072,896334481614917131935196561450),(1079,1925166),(1084,224306345467980),(1085,9150666030035837517881),(1087,990897481473687585),(1092,136352328237113),(1095,7261716727097430492021553269448794),(1096,106114953076896),(1097,131957099831405),(1098,113648325319807451179917368),(1099,68724845707293),(1100,842274297670320242),(1101,12766200861177051578427),(1105,1139547061005746291),(1110,842273747377537158),(1117,986399382491603083),(1120,1504261105521393678),(1121,9150666050924545097760),(1123,76171477238713925323776114),(1125,2941249),(1126,1116998822540869784),(1127,66196141802109452939427862),(1128,562985690770702365),(1129,1117024657037000736),(1130,3408064),(1131,131954281414705),(1132,119311441690777),(1133,4464621029224144437273),(1134,76473708756678420748140659),(1135,13872496542763753201752),(1136,76473708756678420748181619),(1138,1139547610493157490),(1140,1121511768487010418),(1141,8338874179505261527154),(1142,16107307089),(1143,986406527370879090),(1144,66527433523256),(1145,9335174027361318928498),(1147,1058448729051603058),(1149,96718529974000387191210001),(1150,11142297321521979711530),(1151,1121496924475826326),(1152,986406526230118514),(1153,1062978718233084019),(1154,136345348079648),(1156,11806425149669892284448),(1157,1504264404861640718),(1158,139104932823154),(1159,1139547607271710834),(1161,11142315338119512449038),(1162,136355549216800),(1164,76473745650164369412464754),(1165,11585037196439035723823),(1166,11437526296992653131814),(1167,36573880323514957748928556),(1168,1135043461982617785),(1169,14020088512500382261301),(1170,128657558823059),(1175,50033148035101),(1178,3514721),(1180,3481935),(1182,517972787932512298),(1183,26391433527334),(1186,106114885968032),(1187,102814874558598),(1188,1139539913106423976),(1189,12886147105),(1191,707150362641645626),(1192,3099395317540793450536),(1193,1139531664957218976),(1194,106115288629401),(1195,3481903),(1196,463901001410535438),(1197,106114617548960),(1198,139103053766856),(1200,3416445),(1202,968374537346556018),(1203,1139547605325471858),(1205,842269349062525062),(1206,11142698173774585741350),(1208,1116992767508578336),(1209,12886179873),(1210,6368939076971017257972522568499240),(1211,8486322008206566809616),(1212,136349642924089),(1213,1139547610493419634),(1214,7969961829223347151000),(1216,9150553435097082110009),(1217,32989308600346),(1218,106394770402078996147396640),(1219,8634112159971267207218),(1220,8633918500243380732018),(1221,13208413754460270542886),(1222,128650578813027),(1225,4243233078744013266991),(1227,842274297670213779),(1228,3481969),(1229,1139542662825025650),(1230,202317723697256),(1231,6494024117452704669832),(1233,102816753819802),(1236,563016479982411856),(1237,1918659564040838266886),(1238,32340684347767820887670790),(1239,4464621016580431929376),(1240,13208332681418425950255),(1241,138555109056627),(1243,9150639008432972570679),(1247,83571004350519),(1248,1711436585663037469),(1249,1121523313090437255),(1250,16980344949),(1251,995413728706117746),(1253,1139531116342493384),(1254,986406529451647123),(1255,1139543209829310579),(1256,139102986346675),(1257,76473745650164369412382834),(1260,842273746169413746),(1261,9298280541962477576307),(1262,55616380669045303061651592),(1263,1657463217445486696),(1265,869297543158382706),(1266,960732746783178471124440047654),(1267,463903200903553035),(1269,11437373171306787553299),(1270,292764765259038737),(1271,968391028141899890),(1272,14020088508102268911676),(1274,139102516387954),(1275,1139547610694393970),(1276,13577366650333239574576),(1277,37782879758955350617096239),(1278,118211594494102),(1279,134704738697353),(1280,66526292607008),(1281,91277847448039477437923375),(1283,136903694032953),(1288,1914056233065988110),(1289,55315034689386229911437448),(1290,1139531116342124698),(1291,8338910223695779127410),(1292,106115221422129),(1296,69521204589650608743833750),(1298,79724190687278),(1299,4612194975767178207264),(1301,1135039054674198608),(1302,50033148305437),(1303,986407080079573106),(1305,70730241085215083955568755),(1306,1012672735236750103585097056288),(1307,842273197957398643),(1308,76473745654662473360932978),(1309,1103481976277581939),(1312,58830449360938),(1313,563016481593032760),(1314,102816619380850),(1317,68725584314442),(1318,11806479192865420607517),(1319,9335174016363585175666),(1320,139102986346610),(1322,35738154893344),(1323,34156139261156903793066016),(1324,481917599077490714),(1325,986406525491798130),(1326,131954280898624),(1327,193521630543904),(1328,14020088509751939129436),(1329,824256600088977543),(1330,102816485163122),(1331,193522167259168),(1332,102816485294194),(1333,481918149437284378),(1334,8670956105778502656114),(1335,1103484175300837491),(1336,896338109720888330699430953002),(1339,8634062633022300176498),(1340,13872514559911175979064),(1341,292766964819165209),(1342,100616656593031),(1343,1121530463204606041),(1345,517973337956999210),(1346,8486484121854327742506),(1350,50583440990233),(1351,4169450606598894059600),(1352,109416420787241579843117103),(1354,544999334170386520),(1355,108203325485551235583762470),(1356,8486331036855090659496),(1358,1540287703315832914),(1361,14831779872),(1362,990463861641951598581708652594),(1363,4243233054552609906714),(1364,136354006147224),(1366,517963990832963606),(1369,8670960626971792859293),(1370,136343804387383),(1371,1058466873409683661),(1381,1504264404861640778),(1387,563012083009585200),(1390,132504104632497),(1393,1842040971433844776),(1394,12886081569),(1404,139102986543307),(1410,12953321529),(1411,136902151184556),(1418,31133049948863736691679246),(1422,1657393389933256808),(1428,7584055384),(1430,139103053611165),(1431,37480832969660159670714408),(1432,132503232192657),(1443,12619077197077225750535),(1446,972895730301067417),(1450,846853145309220565352855535686),(1454,100957481266341228285886534),(1459,1630361895557636173),(1460,198465338834984),(1465,120409074057373),(1471,118207768879242),(1475,562985691509030944),(1481,129205167038618),(1484,1666466566462398514),(1495,136902150979737),(1501,1585335794150318160),(1502,136903761952921),(1508,139103993299117),(1509,136901614207129),(1514,139104932823221),(1518,139104597450925),(1527,1062978719843696715),(1537,1396214294534086694),(1538,995415378779332754),(1542,819738705199775883),(1548,986399382491603098),(1549,13651153627726985224245),(1553,1842034374364004401),(1560,106113610752145),(1567,1085473623807041681),(1572,66526628151328),(1579,12618090910408166268998),(1581,136902151110825),(1591,12953518129),(1602,68725651472416),(1605,1558304301117038618),(1610,11806479223652350337056),(1611,1747432393037717551),(1613,1819489987075645487),(1614,120409073991837),(1615,1711436585662898236),(1621,106115020095641),(1622,106114483224721),(1628,544971292731113504),(1629,12550750355),(1630,10470162465),(1633,1053939631262097546),(1637,1035946125889290374),(1641,6125438744705404038538038238920710),(1650,111829918476942290041921591),(1651,164380478373928),(1653,11437499272096421175334),(1659,13651396827605965365330),(1663,11585118260682304167978),(1668,9664061455),(1676,96718234826095207838384153),(1677,1504261105521393734),(1679,968374537145409671),(1680,4169450600000012017696),(1682,435806883542358030672054009992),(1683,1139544862251368620),(1688,138548935262240),(1689,7969961829223346929810),(1690,96217066512527),(1693,130304208887976),(1695,9187577558973266985127),(1704,35737819283481),(1706,136349643120727),(1709,13208337187767973240879),(1713,1049465171511795922),(1723,106114953126033),(1725,75263159357832243644145800),(1727,106114214731921),(1728,136902150955161),(1730,1504258906229432337),(1734,136902151151776),(1736,13208386729564038815782),(1742,101167351849095),(1743,4612194984015327363104),(1747,1098979471732318311),(1752,819740354534367366),(1756,1053945129088696492),(1759,968375087236792473),(1761,139104395952301),(1763,842273747646120104),(1771,990912328102273181),(1772,515037464498629473723766415502),(1784,118209782145048),(1786,131951059410991),(1787,120410617364555),(1790,1892458),(1795,101716906573991),(1800,1974318),(1801,106114751733806),(1802,1892398),(1810,28455182449),(1815,109412398870107956040917039),(1816,842273747645841542),(1817,106114617442449),(1825,1657391190910009447),(1826,222659493994568),(1830,747805852612901954708832616486),(1831,98967926202513),(1832,224308761436232),(1835,6863017558368784269427),(1847,15053083660431359901748),(1856,1837535174393954376),(1866,4612194960923368480800),(1867,891425031574052344718489354278),(1868,11437526291494759424041),(1872,61479310120983581885907971940762877992),(1878,4612203994514123972650),(1879,1585335795895197728),(1887,508942496047685664),(1888,193528878473248),(1890,1121523314298642585),(1897,869293695404605585),(1900,83568722632727),(1903,1139543211104600221),(1905,101717107900569),(1913,824242854582960266),(1934,4612104892779514535976),(1936,9187564034979037544632),(1940,8117382631936224346265),(1941,9187564034427402395801),(1944,4464621008333423632416),(1950,100615582834826),(1956,13872496536164938293303),(1958,886437612163515885524823236655),(1962,111829881506892948957519927),(1968,1558374120105402394),(1969,108203104088588605979025455),(1972,93698613726899766747914287),(1980,1139544862251368629),(1981,15975961310911032246286),(1990,106115221364881),(1993,1966161),(1999,10201079841),(2007,1139547609419407541),(2014,869295894964707473),(2016,10201727009),(2021,132504104444049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570702 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ce4248f930399 0x213c42483551c29 0xe0c73741cd8fe2 0x208c0bd81cc84a7) (w 0x48441e884f02e6 0x211c01680650176 0x2062fa802d8102 0x18ac21f8df71481)) (q (w 0x384205dc6830f82 0x21044218159028e 0x208c2158529125e 0x3240be81790fe2) (w 0x20f42ab884700ca 0x1dd4016867d0102 0x486016809f0a62 0x51e0be81791a61))) (q (q (w 0x215205fc0bf1c21 0x226a08fc0c9023e 0x18a428d84c1023a 0x10ac3f8817b1046) (w 0x51c40680bf023e 0x1dcc49a8121109e 0x194064883d0812 0x2042ab8847005a)) (q (w 0x2562016c02d0bee 0x2fba032cdf51a12 0x7e441c40818b8e 0x4760d48838817f) (w 0x7fa08fc1a31071 0x7dc41c4121843a 0x56612c8838828f 0x1dfa0b9c2311071)))) (q (q (q (w 0x8743da41a3843a 0x73653188388353 0x2a620fbcd1f1071 0x8742ea41f9843a) (w 0x8c64ad883883ff 0x1eba12cc8ad1071 0x38cc41c4261843a 0xabe259883884df)) (q (w 0x6d2178c21d1b71 0x87466141b5843a 0x8de11b88388603 0x20e2183c21d1311) (w 0x202441c43099a6a 0xc567278838861b 0x28a193c21d1441 0x6ac41c40a3843a))) (q (q (w 0xd564b588388357 0x20e20b8c1711071 0xc5c41c415182a2 0x95612a8838862f) (w 0x20e20d7c21d035d 0x207441c411b8236 0xd9e00b8840843b 0x46a1b7c0c7109d)) (q (w 0x20c3c882e10206 0x211400b88490d06 0x40e0168367109a 0xc0c0b380f70fd5) (w 0x40c42688450192 0x339207bc02d002e 0x17d408143739366 0x8c4583811a8207))))) (q (q (q (q (w 0x3e34406423182ce 0x33ac076806505c2 0x1964228197107a 0x152c5838da70a3d) (w 0x1942ed841313ee 0x21140648231032e 0x40c01686790e3a 0x394401d40659092)) (q (w 0x27ac2c185810d9e 0x65c6ad807b19d6 0x114406831f0236 0x242c56581d71776) (w 0x21141b288591f26 0x19cc3eb877b0cd2 0x1e443b186790e3a 0xd9c20487570d06))) (q (q (w 0x21ba01dc84f1092 0x20f4032803b06a2 0x40c0168367108a 0x266c08c403b8bea) (w 0x280a076c0c900cb 0x203418f811b1432 0x1d8c07b885903ae 0x211c33c86830e1a)) (q (w 0x59c41e88450076 0x11c201dc02d06ce 0x17ec01d40f78896 0x46670a803a8207) (w 0x49c11d80411225 0x113c17086e706f2 0x202c3d98a430dde 0xb3442789b304f2)))) (q (q (q (w 0x19cc3eb81e509ce 0x1a0c3e086790e1a 0x45c42686990f42 0x854206411b9046) (w 0x584354837f15ba 0x1fe4018863f1e52 0x208c08d884306e6 0x3a6408b880d0286)) (q (w 0x9fc55380cf0796 0x19e438e884702ce 0x213425f86830f82 0x10fc19940cf86ce) (w 0x19d42a582c311d6 0x171c52c863f0e5e 0x96c08b812b0d46 0x5c06482cd0062))) (q (q (w 0x1a643d0884703ca 0x33c1b3884d097e 0xb408c883d0206 0x5240a280508237) (w 0xc2c2fb8f9280a3 0xd9c08d882300a2 0x464081884d0076 0x9cc1e54051805a)) (q (w 0x212208dc35302aa 0x46c3c6812b8bee 0x211c2ae8051109e 0x1e8433987d70f62) (w 0x40c067884d0d32 0xec0168119107a 0xc435a86a480a3 0x1434645403183ca)))))) (q (q (q (q (q (w 0x1dbc4238823045e 0x27c208dc8430d32 0x1d94095878d06a6 0x210c08d8031109e) (w 0x157442680cf00a2 0x1ec4423883d0076 0x1a643d086730fae 0xc601681030232)) (q (w 0x5aa01ec0b90079 0x171c479825b09be 0x3b402a854b0e5e 0x20f401d867d007a) (w 0xb434c87a1108e 0x17dc27885dc807b 0x213c177823f1046 0x1ec441e8167007a))) (q (q (w 0x40c08c86730fae 0xf601d8031005a 0x3dc1178d811db1 0x210c1b3827f154e) (w 0x1cbc2e387fe80a3 0x144076854b00ab 0x1e8441e88470cfa 0xb408181190d32)) (q (w 0x1892016c03d0062 0xf4421802d05de 0x20f4081884703ca 0x1542016c1190076) (w 0x60c0de880b1366 0x1e2c6fe85c91246 0x16242c587d71c8a 0x389401186730f46)))) (q (q (q (w 0x213c424855d1652 0x8e1b3884d097e 0xb6064802d1075 0xc6041836702c9) (w 0x14fc1b3829508ad 0x1d443af8935053e 0x15fc31187cb0fa2 0x21247c980308077)) (q (w 0x2224422884d0b4e 0x17d434682bf005a 0xd2c1b78a548063 0xb441f883d109e) (w 0x2114444803100be 0xc601682bf109a 0x93c125834503d9 0x19cc65c8a550f96))) (q (q (w 0x32c25b403d85d6 0x27ac01940518722 0xb2402889b0819f 0x1460cb813d0f1e) (w 0x1a2c3438b991ac5 0x27dc30d8a4e81db 0x2434135801281ef 0x27ac0698cd28207)) (q (w 0x10b208cc1970596 0x21cc4ac88fd0086 0xd1c08c8ea08237 0x1704156811b04fe) (w 0x1cb41238ebf0472 0x19e438e870d0ce6 0x243208cc6830f82 0x4ae2e082e10e66))))) (q (q (q (q (w 0x19dc17080ed1081 0x297c16282cb0972 0x297413f81970db6 0xb44368883110e) (w 0x19e438e86730ef6 0x1a0c3e084090eae 0xf640e7860e827b 0x1ec434680210afa)) (q (w 0x8615682470ce6 0x170401081191081 0x19a468c8ebf0472 0x4f4339872d0d1a) (w 0x3b626d80ec8043 0x21044f580d30d81 0xb84174881b01da 0x33ac16589e513ce))) (q (q (w 0x22ac43b81530ad6 0x1c3415f813d0042 0x1a0c3e086790e3a 0x21b41a888828043) (w 0x17843ff4119805a 0x210408c8f4d0256 0x84209854b0206 0x1a0c3c885a7057e)) (q (w 0x2112010c03110de 0x264253412b9ed2 0x10c006820703de 0x23f467582c50592) (w 0x3a82006c19712b2 0xd1c6758345031e 0xddc006887304fe 0x774750400d848e)))) (q (q (q (w 0xe34138413d865e 0x239425c8bbd05c2 0x20fa0a1c36712f6 0x2045654145805a) (w 0x156447e81db0eba 0xb8c09e4081848e 0x9fc006836905ce 0x19a42d3808110e6)) (q (w 0x361b3868d0062 0x21dc0a980cf19d5 0x1cb415f8145001a 0x1c7438686730f62) (w 0x10243ab86790db2 0xd9c43786830f82 0x1f41b3400d8042 0x196c26f8b2c80fb))) (q (q (w 0x1d747cf85c701ee 0x1ec4016807d0246 0x152c1b381190ce6 0x3d3401882bf0826) (w 0xd9c00684130a96 0x21bc34187910042 0x46a006c031057e 0x91c75f823905c6)) (q (w 0xb44368877086e 0x19e438686730e5a 0x51405a884e8043 0xc641e800d0b4e) (w 0x5144248e95109d 0xc4010800d00fb 0xcc0a240218b4e 0x20f4095819713d6))))))) (q (q (q (q (q (q (w 0x1c740108367108a 0x8643786790db2 0x22c445f82db0db5 0x1d5c339877b0b4e) (w 0x2102018c4e70812 0x308c51381f1007e 0xb8c4ba82c31092 0xd2c5c38577037e)) (q (w 0x1dec39685a70062 0x1d9c33c86d90ce6 0x8400683210812 0x20f2018c83d028a) (w 0x36006803100fa 0x8442283511079 0x36437800d06ce 0x3c82010c0990591))) (q (q (w 0xe3a018cbbd0576 0xce26989db04be 0x34c09380010dd1 0x1964392833101a2) (w 0x3201fc6790db2 0x12fc045400d8bea 0x17ec006407d909a 0x34c0ca82ca801b)) (q (w 0x1d141d88b5c8103 0x63412b40b58e9e 0x466006832a819f 0x4640068175108d) (w 0x46e26d83228233 0xd2c1f9836d007d 0x1904323883f1092 0x1f042a686271eaa)))) (q (q (q (w 0x48e1b3827f0d06 0x48c42780b90571 0x9fc0a08f551086 0x211441e89730a9a) (w 0xb408c8367108e 0x2e600686830f82 0x22cc45b816d1151 0x46633987b10ef6)) (q (w 0x1aa2091c58d1155 0x4464581278a0a 0x11ec228863f0422 0x10243b9862b0c4e) (w 0x17342e386830f82 0x1e841ea85ad0b96 0x173c44240118d32 0x220c44688871102))) (q (q (w 0x1bc41408aa48257 0x385405c413d935a 0x54e1dc8e508293 0x1b20aac02d0905) (w 0x514339855d048e 0x2e40a481550cd2 0x1b6424883d057e 0x11ba05cc80308c1)) (q (w 0x28540af8489017a 0x63c4d540bd8a4e 0x89c1a2834701a2 0x2a9c1e580410d3a) (w 0x1c3442382c103ca 0x19e438e827f0102 0x21241238367001a 0x1b40a48145107a))))) (q (q (q (q (w 0x3415f80648083 0x38542ab40658082 0x171c690406d80ca 0x20648687ff0a0a) (w 0xb8c1ae87b10321 0x91c2e08ebf0ce6 0x1aec64241499e62 0x10bc17387d71e3a)) (q (w 0x170475f86730862 0x1724798824715ae 0xd8c1018d2682ab 0x10bc34a415f8d1a) (w 0x14ac2ca814282c3 0xf20a1c90d165a 0x20fc422884d0afe 0xb4020868d107a))) (q (q (w 0x120448f403d9092 0x2134444808282cb 0xafc041c367108a 0xf6424803d005a) (w 0xd3a041c0831091 0x10f47c9832d026e 0x213404984c7068a 0x211c04589711112)) (q (w 0x20f4006883f00fa 0xafc01e855d005a 0x385401e408b8082 0x22e0458848826f) (w 0x1cbc24086050615 0x1bd43e185510c9e 0xd141a386c90de2 0x12fc1bb858b0cea)))) (q (q (q (w 0x20fc42688891e92 0x1f2c3968367057e 0x4dc34c87a10ce6 0x1574016868d107a) (w 0x22c4238041007a 0x1b201ec849001a 0x2122036c03d001a 0x152040c83f0102)) (q (w 0x1b442386990f42 0x3401e80650a96 0x213a01ec83d0082 0x1cb441f8ab50aee) (w 0xb401e883d0ce6 0x15415f808280ab 0xf441e8023005a 0xf4427402380aa))) (q (q (w 0x182405a87a880ab 0x30c289850b0a2e 0x19a4513864d1846 0x21242048757170e) (w 0x8c0208a5505c6 0x51441e80550696 0x193413a803e80ab 0x14ec2858ad706da)) (q (w 0xd2c0b785c9058e 0x211c427884906ce 0x20f401e80230cd2 0x1540a2800d0082) (w 0x212406188468047 0x2e4450403d909e 0x1067088022807f 0x20f434685f70419)))))) (q (q (q (q (q (w 0x1040068023108e 0x5dc039809080ab 0x211429e80390e12 0x17dc0338edf07ee) (w 0x208c11d805513ea 0x23ec3e9843d0fe2 0x213415f8889028a 0x19cc396883d03ca)) (q (w 0xb40118041108e 0x271433a4039801a 0xe41b38027097e 0x8c42682bf1112) (w 0x12fc0334039805a 0x1965b4859080ab 0x1b60ef823d11f9 0x2da041c26908d9))) (q (q (w 0xe4011808b813e 0x222c26483da8073 0xd6412087888123 0xdc421e82c50592) (w 0x19e438e86730e5a 0x1c2413e8052816b 0x21144fd840119fe 0x79433c86d9109e)) (q (w 0x211c0a2883d0082 0x24fa006c00d0072 0xbb40c788f10382 0x1d041d98b548073) (w 0x10611e8c9b0f9e 0x32029cae30ac9 0x2432006c0230bee 0xc4c4874023980a)))) (q (q (q (w 0x30e1a580f88173 0x20ea07cc5d112a1 0x33c20e4137801a 0x91c39140cf8456) (w 0x514424842902db 0x16540d7416f90de 0x38540ad884082eb 0x1d120adc84d0636)) (q (w 0xa5c1d684d10ed2 0x2124422898d16ce 0x1cb424b8669108e 0x385423e84b90ce6) (w 0x1f9c39187a10f7e 0x10a401688d50db6 0x51441e815b1092 0x395a0c8c16f026e))) (q (q (w 0x216418987bb031a 0x3ebc70a880d108a 0x210436d84b90982 0x56c42388490322) (w 0x54a0adc13702de 0x10a436d8a2b146a 0x295c424824f109e 0x213c449834b1b3e)) (q (w 0x10a4423883d02b6 0x5b40b781451092 0x54e0a288490852 0x28bc1c88d1b1085) (w 0x133c29e8df1169a 0x102436d87570972 0x21040adc84d0852 0x54c09b884d1402))))) (q (q (q (q (w 0x2124214816f108e 0x10a4074803c826f 0x20fc09b86691092 0x54c0b7802d107a) (w 0x170450383d8807b 0x26bc1414137848e 0x5b63dd884682a7 0xc3443782010151)) (q (w 0xc18483150356 0x36c0178a13000a 0x20ac0b3800d1076 0x25cc5728f93014e) (w 0xf4006883b1296 0x5be016884d107e 0x67c17983450be1 0x7941ec85cd0b16))) (q (q (w 0x255c70a82470eba 0x17ec423869b1332 0x20f4426800d1f26 0x5bc2ae802d107e) (w 0x29fc0f4416f9092 0xa342be80cb14de 0x6342b182dd05ae 0x21bc42387bb0a9a)) (q (w 0x1e4c1cc894b0626 0xd9c01688450d36 0x3401e883b02de 0x36c08e82dc8323) (w 0x274c03182dc832b 0x20ec18989190dee 0xc540b14063801a 0xb5c139828f0802)))) (q (q (q (w 0x1cac31f8d3f0632 0xc64031884f0696 0xc4c0ca883d0012 0x20ec43788471296) (w 0xa6c016803d001a 0x252c18981450322 0x3401e883b005a 0x4bc281406382de)) (q (w 0x16c421843f07ca 0x68c00480cb05fa 0xe644b9800d1076 0xb442284090ece) (w 0x284c0ff416386ce 0x59c06d802f14fa 0x213a0c8c00d1076 0x210c756812f017a))) (q (q (w 0x32c42382fd03ca 0x59c0d1800902c6 0x252c41e8973002e 0x10243b3800d1076) (w 0x58e1b3802d108a 0xa3406b826113b9 0xc4c4b9819102c6 0x3441d802d1296)) (q (w 0x58e031816f007a 0x45c27685031085 0x1bdc427834b0e4a 0x7a402d84b9087e) (w 0xb7416b80cb04e6 0xd9c1cc894b0626 0x1dc42e2405b879e 0x76c0f2854b108e)))))))) (q (q (q (q (q (q (q (w 0xe6441e896d0ad2 0x16a0c8c367005a 0x2b2c1e78191031a 0x1e4c0318163028a) (w 0x1a6c4cc89571272 0xd9c016883d108a 0x5bc006803d1076 0x18e0168ae480b7)) (q (w 0x385402d4145807a 0x16a0b1c1451092 0x64642481450bf6 0x9cc030806f14b1) (w 0xb5c14680c10012 0x7944b6818d1cae 0x59c4e18191108e 0x20f44b9814500b6))) (q (q (w 0x3441d894b0626 0x212434d895702c6 0x1860b7802d007a 0x1e9c36c88211235) (w 0x2e4427854b0e5e 0x3441d894b12e6 0x9cc016883d108e 0x1e7c3d88b1c80df)) (q (w 0x8d42be8843104e 0xaec1d4838f0af6 0x35c004806f1d8a 0x20f400b82dd05ae) (w 0x17244e181630626 0x2e44278191108e 0x212402d897300c2 0x3441d894b028a)))) (q (q (q (w 0x1be01e802d02de 0x1414344863f14c1 0x22ec280859509be 0xf3c1cb8009025e) (w 0x209c2d8854b1086 0x1c143d089611c5e 0x1724037818d12da 0x270c0c8884703ca)) (q (w 0x213c0b18313107a 0x16c4b980610172 0x20ec4a581451092 0xf4016816f001a) (w 0x62c0d48444807b 0xa8c01e8b31090e 0xbc06d8a13000a 0x6c4708800d1076))) (q (q (w 0x213401e800d1076 0x28044f7884080b7 0x18601e842107ee 0x1840ce8a7d0315) (w 0xbc06d8a1300b6 0x20ec426803d0362 0x17dc01e405b801a 0x59202dc05b00c3)) (q (w 0x23c411e83450846 0x295448286550cea 0x1be708884d087a 0x20f401e88450a7a) (w 0xb441f805b12f2 0x211202dc03d0bee 0x25e441e803d00de 0x5dc016853d107e))))) (q (q (q (q (w 0x16e01e85f700b6 0xcd2037ce110079 0x241417982f9068e 0x21344f683ef0fbe) (w 0x1fc4684842b048a 0x1bc016883f107a 0x108c740405b80b6 0x299c28a8c490caa)) (q (w 0xbcc17c823d0da2 0x195c52a87df126a 0x20f441f8349109a 0x1bc02d8823005a) (w 0xdac024898280b7 0x78c03c82290d86 0x26c06a86e30002 0x7a43b3870d153a))) (q (q (w 0x3401686570cf2 0x6c425f800b06ce 0x20f4006883b109a 0x1bc02d8367107e) (w 0x252c075802d108a 0x6030802d00b6 0x136c795832705b9 0xa9c597400b8626)) (q (w 0x16cc0e383d30796 0x2a440f281b90376 0x17d41018847131a 0xf4301868d016e) (w 0x211441f883d0cd2 0x1e4c01688d50f42 0x37c400540498d36 0x8f4086400b901a)))) (q (q (q (w 0x20a02dcb870aee 0x1cb402d884f0092 0x195c33982f7126a 0x2c016883f107a) (w 0x4006883b00de 0x7140d9400b807a 0x9e41e587bb00b7 0x8f42fa8847131a)) (q (w 0x124427834b170e 0x1e8441f883d007a 0x2164037802d11aa 0x2c42088450002) (w 0x17d44ae889a8093 0x17a438c85050e2e 0x401e80b7121a 0x19c42b340b9907a))) (q (q (w 0x15dc083821f0976 0x213c5c380c3010e 0x36143f880490172 0xf4301800d00de) (w 0x2164422883f107a 0x19cc3bd872d1082 0x24e401688d50ede 0x2e005869b0f26)) (q (w 0x2a024c1070215 0x17d401e400b80c2 0x2e638c80b680c3 0x9e40de805b0795) (w 0x184423898d0f76 0x2b9405c884f0696 0x20fc41e803d12e6 0x23543d08859108a)))))) (q (q (q (q (q (w 0x40058367005a 0x16e01e85f700de 0x21fa037c0271471 0x18c4b9806b0a4a) (w 0x143c1434063805a 0x2740318843193e 0x211c53583cb022e 0x19cc1a587d700c2)) (q (w 0x1bc4278e11107e 0xc4c01882bb0712 0x20ec02d894b107a 0x4334800b06ce) (w 0x601e800d005a 0x2005c7431935 0x5cc1bd400d8652 0xb60008047083e))) (q (q (w 0x32ec01eca3b1a4d 0x401683ff0676 0x149c4e888dc80b7 0x2cba030c00116e6) (w 0xd6c52083f106ae 0x48c0c98a83056a 0x22ac45e88311166 0x1e4c339872d10ce)) (q (w 0x3b0435240638d36 0x1dec035ca830b8e 0x4a452f406f8ce6 0x32e415a8a67013b) (w 0x1bc43188af105a 0x18c339877b0e5a 0x18634681db00c2 0x20fa031c07d1081)))) (q (q (q (w 0x186346811900c2 0x149c50a85bd0d4d 0x409887d516e6 0x1f604e8cb880df) (w 0x11c437805b00c1 0x1bc4b940618002 0x186437805b00c2 0x42e387c9146d)) (q (w 0x19cc3d8857f133a 0x20b403e82b4813b 0x2134049809d10c6 0x3274339877b0e5a) (w 0x131c0ae407d8002 0x64c533806706b6 0x20c443d8123056a 0x1f443388ab117a))) (q (q (w 0x1e4c339877b0e5a 0x32744b9883f0d36 0x21bc02d80610002 0x14141e78dd680b7) (w 0x22c42e486ad0b62 0x3f405d854d115e 0x1e8c0988b7304e6 0x434187c10d36)) (q (w 0x22bc75688c480c3 0x109c4db8a7880fb 0x1f2c43288b71172 0x3ab4427409d8ce6) (w 0x2ee3cd88b08173 0x22f2060c8490172 0x8dc65e40c380fa 0x18441180c101ab))))) (q (q (q (q (w 0x18600081db108e 0x277a06bcc9d0001 0x2ec33987b10afe 0x35606a80008177) (w 0x9dc4e084c701f1 0x41c53383850326 0x22fc09180fd0fea 0x1dec05d88671156)) (q (w 0x1a6c3c986730fae 0x35426e86830f82 0x1dec42380d71046 0x21bc02d80610ce6) (w 0x97415a886a80b7 0x52c088406184f6 0xcfc00040bb8002 0x340a8805a81d7))) (q (q (w 0x212405c884481f3 0x4be14580008253 0x20a2c2910001 0x7d4000415d8526) (w 0x5960fd800082c7 0x205fc0bf0001 0x4d4000416f8b0a 0x4ce0998000826b)) (q (w 0x2098c1310001 0x4b40004173866e 0x5de19d8000825b 0x20c8c3410001) (w 0x34144419d867a 0x68e0068284833f 0x20d4c00d03d5 0x11c00041ab8532)))) (q (q (q (w 0x51e0a38000808f 0x253a0d7c1f30001 0x265c00041b3801a 0x6f632f80008373) (w 0x20dfc73b0001 0x32ec00041c59726 0x73e3c28000838f 0x17920ebc7ab0001)) (q (w 0x1f3400041dd801a 0x79623a800083c7 0x20f4c9a30001 0x1b8400041eb9b8e) (w 0x7be40f800083db 0x39320f9c8990001 0x23a400041f5801a 0x7fe47b800083f7))) (q (q (w 0x492100c00d06c5 0xbfc0004125801a 0x83612c80008407 0x2108c4eb0001) (w 0x3ec0004215928e 0x8be4ec800081f7 0x2118cdd70001 0x28dc0004235855e)) (q (w 0x9162558000847f 0x2125c2f10001 0x2494000424f948a 0x966272800084af) (w 0x212dcb730001 0xb4c00041a5834a 0x13e027800084bb 0x212fc00d0d95))))))) (q (q (q (q (q (q (w 0x8dc000426187fe 0x9a61838000846f 0x2135c29d0001 0x29a4000427194ca) (w 0x9e6536800084eb 0x213dca170001 0x28c000401b8036 0x9f626280008147)) (q (w 0x20a5c14b0001 0xd54000427f9026 0x29605280008507 0x2142c9e30001) (w 0x5c400042879566 0x546006815082e3 0x2144c3170001 0x94000428b9c62))) (q (q (w 0xa362548000804b 0x2147c9cd0001 0xb7c00042918faa 0x607380008527) (w 0x42073c00d0f49 0x340af4011801a 0x3600680b482bf 0x211205ac86f108d)) (q (w 0x76c339877b00d6 0x8c2035c849016a 0x4a2118c3cf0a0a 0x1ae0ed80b500d6) (w 0x3ab41e78291109d 0x211c4b98845127a 0x21bc0ed806b1092 0x1f7c52e406b81f2)))) (q (q (q (w 0x173410282070c22 0x8fa094c6730f62 0x212452f850517aa 0x19cc3bd80d712e6) (w 0x22e43cd882e840b 0x77602181dc8523 0x3ac072c13101c9 0x3e40358205052b)) (q (w 0x153413e429780b6 0x25cc422884f0262 0x81414b8849108e 0x1e8c02d80f900d6) (w 0x29da02dc86f0d36 0x18a035c41902e6 0x16c0a3806b0036 0x211a07cc86f0aae))) (q (q (w 0x139c426884f027e 0x51c035884103b6 0x21bc02d80f90aae 0x8162ed8d2681f3) (w 0x155c02381d70221 0x297c2c08f1c8223 0x211c4ef883f069a 0x1dec4248845109e)) (q (w 0x19a408886730f62 0x8140eb818b036e 0x21bc07c8557008e 0x231c00440f980b6) (w 0x98a088c4630bc6 0x21242f186730ef6 0x13dc07542638aae 0x6c0318495121a))))) (q (q (q (q (w 0x16c437855704c6 0x2be44e5406381f2 0x98e4fe804d12ba 0x3e4c44484bf0075) (w 0xee4248845109a 0x44433386ab0885 0x9f63c387e508c6 0x18e07c80630529)) (q (w 0x355425f80191069 0x10fc0c582331c26 0x51c02383e704e2 0x4c41378cbc81f3) (w 0x3e61b3816701f2 0x3e206ac14101a9 0x18c43780d505a2 0x8dc57240f980b6))) (q (q (w 0x3e603180f90467 0x213c41a80c71059 0x6c06b80d51092 0x20ec07c8233002e) (w 0x47c0ec40d580c6 0x6fc60c80090b3a 0x1a6c3d185b1079e 0x2f2c0ac80370b92)) (q (w 0x252c57288490262 0x81410e884f12e6 0x76c02381470316 0xde0eb884702ce) (w 0xdc0a880d712e5 0x155c02d806301aa 0x1534461403790de 0x9cc0f5862b061e)))) (q (q (q (w 0x7dc071843f05ba 0x51c0238a3307ce 0x1f04053811d000a 0x107c16a405b8d06) (w 0x36c40a810880c7 0x16c0b981f700c6 0x474023868d0232 0x33dc45b4063814e)) (q (w 0x16c0fb843f0232 0x140a38a3307ce 0x16e34187c1014e 0xa44220857100f9) (w 0x4c40fb88230db6 0x1f5c031805b02e6 0x29c0ed88490ce6 0x73440a87a880b7))) (q (q (w 0x6ac03580638852 0x21242ab80a700b6 0x16e01b886f028e 0x942035c8e10151) (w 0xdd4048407d944a 0x1f4054806b0476 0x110206ac6730e5a 0x1b6c04880e311a2)) (q (w 0x1ac16e823b1046 0x3541708d9d0152 0x9cc09780eb0262 0x324053811d02ee) (w 0x18c053406b9092 0x1ac0d584191092 0x21bc01b855700b6 0xc440d0825c80b7)))))) (q (q (q (q (q (w 0xa0c099820c80c7 0xdc02d8047004a 0x157a048c17700d7 0x8ec10b83750d4a) (w 0x1f43f380a90a0a 0x47412a82e111da 0x3ac09a828b046a 0x35c06486730e5a)) (q (w 0x2440f5804f00d6 0x13e01b805b00c6 0x16e064825b12e5 0x213402d82ab0355) (w 0x1a6c3c988471092 0xdc027884506ce 0x654141405b90de 0x16c18980d70372))) (q (q (w 0x324027894b12e6 0x210a01bce11006e 0x13e42388450396 0x16e03082b510cd) (w 0x18bc26383ed0bb1 0x48c45f86b104ee 0x1fd443d80fd0ae6 0x1f2c45588a110ce)) (q (w 0x1f0434d87a30ce6 0x1cdc04e805b0d06 0x72c45840618cf2 0x131c1fc85c90a3a) (w 0x1b6c52f8093150a 0x1e8c339877b01fa 0x30c34187c10d36 0x21ac11c820080d7)))) (q (q (q (w 0x1ac15485c90b9a 0x1cdc060805b00c2 0x1a6c3d1812b0cf2 0x16e04e8a850186) (w 0x2fc01b802d0641 0x1864308862805b 0x18bc624863f024d 0x19cc3e586070c12)) (q (w 0x72c450406b8b8e 0xbac035407d9156 0x72c452406b9972 0x18403e806b115e) (w 0x1a3408c8a8514e2 0x76c05f802d00b6 0xb601b869b0f46 0x16e41d8cb9107d))) (q (q (w 0x9840e3803d02ed 0xc84437802d007b 0x390c422402d806e 0x171c33987b11092) (w 0xdc00d80130d4a 0x1832016c84d005a 0x21147c9806b0afe 0x19cc3d8883f1076)) (q (w 0xc84016884d1092 0xdbc422402d806e 0xd9c43780d91092 0x5c41d82330036) (w 0x2ea016c037005a 0x6a2030c0eb008e 0x1bf446080430252 0x14cc3ab87a30396))))) (q (q (q (q (w 0x1f9c204869b01d2 0x3e4c42388430f52 0x21bc0308849108a 0x772030c037005a) (w 0x4400780a10b9a 0x215c27a85ad1482 0x21144238843131a 0x1dcc3d1884900ea)) (q (w 0x21bc204869b0eae 0x11b4011406b822e 0x184035849512ce 0xb401b886f0aae) (w 0x20fa011c0370642 0x8c030c28902a2 0x1242011ce11005a 0x7840fb84b904e6))) (q (q (w 0x223c36d854d0afe 0x1a6c3c988a5113a 0x29c42486830f82 0x210413981f6805b) (w 0x21344c682ab0022 0x1a3408c802d108a 0x2124053869b0f26 0xaac42640118642)) (q (w 0x441b38847108a 0x384434d87931092 0x464378023006e 0x7dc07080fb0011) (w 0x155c00881ab04f6 0x46011803710de 0x9602380250505 0x235c41185c702e1)))) (q (q (q (w 0x1c8c0c58a2d0b5a 0x3e4c4c6883f00ea 0x2d442187a3108a 0x212443780c90d36) (w 0xdc1908063030e 0x18470880230022 0x940f7402d8022 0x21bc2ab827b01c2)) (q (w 0x8c008802d006e 0x211405c88468023 0x3cc15040239092 0xb602d884c804b) (w 0x261a01bc1db01d5 0x385400840479366 0x255c68480c48023 0x1466540618d36))) (q (q (w 0x6c15080b30156 0x5ec4484005833a 0x672031c1db00c2 0x74467406b8542) (w 0x114c1478841102a 0x35fc035806302d6 0x58c2e1818b00c2 0x20dc00281db0022)) (q (w 0x165c03040638022 0x440b1818b063a 0x175a030c06303b6 0x184011406385c2) (w 0x1611f81db000a 0x1a0a030c31d0b2d 0x84c46e406b8bda 0x23f4422407d9146))))))))) (q (q (q (q (q (q (q (q (w 0x255c41d8849048e 0x246008883f0d36 0x20fa049c2730321 0x339c0fa4005800a) (w 0x23f2054c207013b 0x91c422883b006e 0x4434d8957000a 0xb8c16240059092)) (q (w 0x1c09040ab84ee 0x6744e782a10bea 0x17d4002400781d6 0x2a0c2e388a28167) (w 0x24e0ed8092816b 0x1fec0cb80b5058a 0x211441d884d108e 0x1c05986830da6))) (q (q (w 0x14c2003c011000a 0x1c334883b013e 0x14243844007800a 0x9cc140819103b6) (w 0x9dc17282c48173 0x174402289aa8177 0x1c245418a41001e 0x1141ce89ac808b)) (q (w 0x26c431380bb0502 0x213c4c681970326 0x21144d9884d108e 0x1f04369869b0f26) (w 0x2cc41d80110d06 0x77c0324045800e 0x1964ac87090382 0x186421a803310a9)))) (q (q (q (w 0x105442085ad0b8e 0x342442c8b31082e 0x15f41d98c1b00ca 0x213c4c68f631362) (w 0x1e8c3e08845108e 0x2cc34d86830f26 0x19a400386030022 0x1e41d8005008a)) (q (w 0x12744d68a430d71 0x64c3fd82c901a2 0x1b4c34d87930176 0x65c3dd839f0d06) (w 0x17d44c988468067 0x1c1b3883b108a 0x23f2002c0050022 0x7a40ed884518de))) (q (q (w 0x1a6c4ab800501d6 0x2a411340078022 0x91c75f890905ce 0x212441f8197008b) (w 0x141528007108a 0x1a6c4ab86730e5a 0x1e41d85a70022 0x62412582b71ef1)) (q (w 0x8ec27789588153 0x26c31540b38e16 0x3c4d682810596 0x20fc123822712b2) (w 0x2a5c2c1884d0166 0x211c4c681971ec6 0x255c15288451092 0x1f04369869b0f26))))) (q (q (q (q (w 0x44003883b0d06 0x284434d4007800a 0x8ec13680768137 0x6740ed8145004a) (w 0x1c002801101d6 0xde01b824c800f 0x3b440640778022 0x34406682e11082)) (q (w 0x142414082cb058a 0x325c07581db0e12 0x65c00282a500ee 0x211434187c10da6) (w 0x1de003883f0022 0xb448e80b9192d 0xa9441f8077109a 0x1b4c0cb8007000a))) (q (q (w 0x20ec00888450d06 0xb8417486e4800f 0x7a41be4077887a 0x4401b88448173) (w 0x59c05c40379076 0x1b401987e88177 0x211c4c6883f032e 0x255c3c980bb108a)) (q (w 0x4401b85f50d36 0x20ec1b38005054a 0x242019c603000e 0x1407581db0172) (w 0x16019800702ce 0x2a541d884c70671 0x22542bf898b05da 0x65c059884d1366)))) (q (q (q (w 0x211441d884f1092 0x1ec43e587d70f26 0x442fa86730d36 0x26fc44a4007854a) (w 0x37d40308d7f109a 0x76c0b1824d0316 0x19cc3e58849108a 0x17d4003883b047e)) (q (w 0x15c25240078022 0x8e41ae809c8067 0x65c055859b048e 0x2114427883f1092) (w 0x19cc39680070b4e 0x1a0c369869b12ae 0x1e41d80110bea 0x5da01bc17d1861))) (q (q (w 0x8b411d81db004a 0x76c0e340578456 0x15e0cb870900ae 0x14140a580611291) (w 0x21242838a5f109a 0x342401b880d0bea 0x1a6c49a895700ae 0x1c00888450812)) (q (w 0x2ac022805e800f 0x1a0c39689570da6 0x1162d386730d36 0x1863ab89350685) (w 0x65c0038045107d 0x1e41d8011108a 0x64c31382811359 0x306c38480650c82)))))) (q (q (q (q (q (w 0x1eec1d986830f82 0x1a6c3c98f63032e 0x182c7228544808b 0xecc204893512b2) (w 0x77c0c181970f76 0x213c4c68c1b0046 0x21242c186830f82 0x1a6c3c988471ec6)) (q (w 0x8e0088845000e 0x10547e588971045 0xe7430180451a12 0x24600881970f76) (w 0x24442480890045 0x213c4c6869b0f46 0x65c00388470f76 0xb22011c011108a))) (q (q (w 0x19402287fb002a 0x1a0c3e08c1b0da6 0x3d8c0cb87bb0766 0xb2022c69b0f26) (w 0x21042d9822100ee 0x180c0228859082e 0x15f4427898d0f46 0x1eec34d87931ec6)) (q (w 0x20fc4228197108e 0x1db420b8958805b 0x20fc0168849048e 0x213c0cb87bb0046) (w 0x1e8c4228847131a 0x8e00880070d36 0xacc012854106f9 0xb605180af0542)))) (q (q (q (w 0x4f2022c6b90f75 0x88465c843d0386 0x1e447b187c1001e 0x2ac02281df0d06) (w 0x3e33c871d032e 0xb2414080150d99 0x326c03282eb123a 0x2ac007822b048e)) (q (w 0x79c33c871d0e1a 0x1e447b183b3008a 0x3e0cb87bb0d06 0x20fc02b802d0079) (w 0x65c02281db001e 0x1a344228847131a 0x19e438680050046 0x1e41d80070022))) (q (q (w 0x3cc411481df0209 0x1a92007c011048e 0x316c4218d3b12ba 0x10a40ba823b1182) (w 0x8fc0ed807d0136 0x3c41f801b0152 0x19cc2ad80070aba 0x10243ab86790e1a)) (q (w 0x3e4248011108e 0x3c00ac5f7000d 0x20fc1238734801f 0x1a92011c0111092) (w 0x297c62d85051a76 0x2a411f84e300fa 0x44339877b0046 0x20ec00a8849001e))))) (q (q (q (q (w 0x3c2007c0070bf6 0x59448140159f26 0x17ec003402387ca 0x8ec012819c805b) (w 0x95c07581db0136 0xf603a8856804b 0x1d5c01e80e50049 0x3c00888490812)) (q (w 0x21244498149107e 0xb400880070aba 0x1c2fb800f109e 0x5ec09880a4804b) (w 0x297c19082bd0a0a 0x52441f88491f26 0x1c2ae88491126 0x213c0168409126a))) (q (q (w 0x440128d09001e 0x1e41d80070bee 0x972007c06f01ad 0x42a012c311034e) (w 0xd5c1b8402d95c6 0x4dc426405785e6 0x211436d86af0972 0x20fc42482470bf6)) (q (w 0x3e4c00880070192 0x91c7c9815280cb 0x212400380c9107e 0x19441b855d0022) (w 0x1be2fb80658022 0x41c086802d14a9 0xfea016c409126a 0x12411e8241021a)))) (q (q (q (w 0x55a024c72d0ef6 0x6ec376825d0f32 0x10f41ae835905c2 0x1a0c3c886690fbe) (w 0x1914321800a80ef 0x1f62fa80648017 0x11611082230089 0x1fc40fc82651031)) (q (w 0x1f9c4c3842b04e6 0x370c5ee85050c7e 0x32405b81850ea6 0x1740c840898bea) (w 0x7e202ec3e70a06 0x208c0d28a4d05c2 0x17409a81310012 0x246064883f04ae))) (q (q (w 0x2444218765088d 0x261c3ed8273087e 0x213c33c8737108e 0x1bc422898d0112) (w 0x32400880650bea 0x1a4452a409d800e 0x87c12e8a8305c2 0x1bb43cc8e97031a)) (q (w 0x1a0c3c886690c8e 0x28e03b8241047a 0x10fc1108091009d 0x261c3ed809d04e6) (w 0x22442780770146 0x19e434c87370f42 0x180c2fa8847131a 0x1c064883f00ca))))))) (q (q (q (q (q (q (w 0x13e03788450022 0xb3c64b8f3d05e9 0x68c09a85050e1e 0x10fc050805d07ae) (w 0xafc4c387db04e6 0x21142048935131a 0x1cdc007882300ae 0x32441f884d0cf2)) (q (w 0x299c1f7800a80af 0x24d442680c9107e 0x1942b080570812 0x1c037804f00fa) (w 0x2a8c351400b8022 0x18fc005843d0cde 0x32441f856100ae 0x21340378011000e))) (q (q (w 0x2e032807d009e 0x1d422388510b59 0x2634423800b1086 0x211403e86990f42) (w 0x8946c8400b80de 0x4bc4c380b50cda 0x10f4330824b04e6 0x194427800b008a)) (q (w 0x213400380c9107e 0x1a0c3c88847009e 0x1bc422801100fa 0x68c38780b08017) (w 0x325402387db0142 0x1cdc005868d0c82 0x213403e8679131a 0x20fc0378845009e)))) (q (q (q (w 0x1c06482bf0022 0x2e09880bc800f 0x11612d894501ad 0x59c4b9800b1295) (w 0x32f2005c007002e 0x972023c1671da6 0x58c0c8404f8626 0x176096830080af)) (q (w 0x227445080c71149 0x14241d6871080cb 0x1be0988095029a 0xf7402b81b70315) (w 0x1a5c6bd88530542 0x24412802f079e 0x19a4067807300de 0x1c1b3801702ce))) (q (q (w 0x15e2be81310022 0x213444484bf1485 0x171c2e9802300ae 0x1c343d88bbb0eba) (w 0xf644238757126a 0x1cc420486790ce6 0x2b941b3800b109e 0x91c003894b12e6)) (q (w 0x213a011c011107e 0x17ec449863b0e02 0x1d742e388430896 0x3e4c01186730f62) (w 0x20fc008800706ce 0x80c00440239092 0xc4c4e181b90422 0x37f2012c94b004a))))) (q (q (q (q (w 0x15e424884f0e62 0x142420b80970a59 0x15f41e88c57019e 0x1d5c3b387730e1a) (w 0x2ab41ec820f0616 0x2c42184090cf2 0x9442684bf00ae 0x91c00383670046)) (q (w 0x3e4c008883f1092 0x210c29c80848047 0xd9c00b81170262 0x211c14680ea804b) (w 0x13c0dc818d0f76 0x20ac00288450626 0xd9c7c98859004a 0x1c4a58973107e))) (q (q (w 0x1a8a011c0230022 0x213c31f8027804e 0x8a02bca430be6 0x6340b6406f8bee) (w 0x792027c04f0bea 0x2c21f884f03aa 0x15c0428a9d06d2 0x14027884d097e)) (q (w 0x20fc00b8859004a 0x1d9c011894b12e6 0x211433987cb0812 0x16003836700de) (w 0x363465e819b008d 0x36047e0400b82ce 0x2e0b3800b09e2 0x12fc4268b051485)))) (q (q (q (w 0xd9c0b3800b109a 0x1c00b801b109e 0x13043294005800a 0x8e1cc8032800f) (w 0x1c52012c2e104fd 0x8f400640338a7a 0x76c0f7400d887a 0x15e03c8100809f)) (q (w 0x3032037c0050431 0x1de4808a77048a 0x17dc04080331091 0xba44a580050022) (w 0xce406883f1076 0x213c33980491aa1 0x2034174859880fb 0x1ac11e80e6810b))) (q (q (w 0x33417b8a7b1aa2 0xcc4228197010a 0x252c008800500fa 0x203441f883b05d2) (w 0x4404180808067 0x14f4033407d800a 0x6ac03e8981109a 0xcc4a5883f000a)) (q (w 0x370c17d85308067 0x14bc5468f930a0a 0x24d401988410982 0x252c204883f101a) (w 0x124104802c8067 0x20fc17b8033109e 0x252c0088673101a 0x16c411089f8805b)))))) (q (q (q (q (q (w 0x1964065804c8067 0x92c2f382730c62 0x27c33286a50d46 0x17c2024c0050022) (w 0x16d43f2404d80a6 0x2032033c01b0d42 0xef406582c909c2 0x19c42285eb032e)) (q (w 0x1c7400884631076 0x17ec00d81030cf2 0x19e01680050192 0x12e404788df11a5) (w 0x18fc0bb863112fa 0x4c35286a30b72 0x40c33987cb00ce 0x3242fa85fb1092))) (q (q (w 0x19e01680050036 0x14486806f0025 0x2134393880c80df 0x18fc41d86730f96) (w 0x3242fb806f029e 0x1be033802d0036 0x27fc0388a5b0119 0x2cc40b783f71552)) (q (w 0x4d40bf8d33013e 0x118c41d87e50832 0x9ac0648077001e 0x19f4466801b0cca) (w 0x3e002802d04b2 0x12e403585f310d1 0x9cc318897d05c2 0x185431f824b06f6)))) (q (q (q (w 0x1a943518dc30f96 0x19f400780130ce6 0x4403788370aae 0xb4002801b0192) (w 0x16fc135400f80ce 0x1c6c6998db1138e 0xb40648a2f0fc6 0x5fa033c00508c6)) (q (w 0x1be1be837b1aee 0x19fc028854b0055 0x7c43bd806f05c2 0x212442281fb0192) (w 0x149400885fb0bea 0xb403384d3156e 0x3c190800508c6 0xb4064883b0bea))) (q (q (w 0x211446d884c8057 0x17d442485fb101a 0xb4064883b0056 0x21647c980068057) (w 0x7442085f5101a 0x17ec01680c90056 0x8e0118010800f 0x163c368825314c1)) (q (w 0x82c1b0824312c2 0x2a3c6cf85490efa 0x208c25c851b053e 0x1dc23181311a66) (w 0x4401680c904ae 0x213c42380050cd2 0xae2148007001e 0x1e7c4cc80330079))))) (q (q (q (q (w 0x3abc3bd87810ea2 0x44015884300ea 0x1c007884f108e 0x130436d402b8852) (w 0x2124406802b1082 0x1574003800f05de 0x1d94342402b8bee 0x7420c819d1086)) (q (w 0xb8403582c904e6 0x65c2ab800506f6 0x1a643b786830da6 0xb4064883b108a) (w 0x20dc12c8add0022 0x3c01680050056 0x2452015c011000e 0x114a019c02b0bee))) (q (q (w 0x2114426830304fa 0x1c01580330aae 0xb40648005001e 0x3e13a818a800f) (w 0xdea015c1af01d5 0x1a94024861505c2 0xdf403181768067 0x1ff41248ad6807b)) (q (w 0x1d1c01e4049914e 0x5c00e883b02ce 0x14601680c9000e 0x8ec0ed82e10331) (w 0x141bf827506fa 0x65c00b801d02ce 0xb406480071076 0x17ec46688450022)))) (q (q (q (w 0x144016800702ce 0x19e0ae824a80c7 0x1c0b388cd0059 0x5a4656806700a2) (w 0x1c0b380050022 0xf2028c063005a 0x144142837f00ba 0x20ec0b380050022)) (q (w 0x3240038017003a 0x3da003c063005a 0x1407a8007000a 0x7b45bf401d800e) (w 0x1c26d8463145e 0x232c4d8402d800a 0x146c10d403d88d2 0x213c41184691f26))) (q (q (w 0x14600e80111092 0x1baa02ec0610f29 0x15f43c5868b1c8a 0x1743948d5b0aa6) (w 0x20fc42788450726 0x4400284e70b4e 0x17ec00e802d1082 0x2c5402b8728803b)) (q (w 0x20fc7c9824700ba 0x7442280d101a6 0x4427385a7000a 0x7601688410bf6) (w 0x212202bc525050d 0x14402b8bbd003a 0x3bca00ec83b000e 0x6ac47f82790526)))))))) (q (q (q (q (q (w 0x72028c005000e 0x28ba00ec0510bea 0x118c0f6800716fe 0xe4401e4051800a) (w 0x242a580dd096e 0xf7c02b89cb0222 0x211402888d909b2 0x118c424805903da)) (q (w 0x4400e8007000a 0xec420403d8bf6 0x17ec2738005007a 0x762fa883b003a) (w 0x29f418281ff0315 0x9e4149800904fe 0x760038005003a 0x14446c8523156d))) (q (q (w 0xee003800508c6 0xf600280810021 0x120c01e801d0641 0x2b408740578022) (w 0x1c47f88330bf6 0x6c2030c0050356 0x1445e8ee304fe 0xb8434f4063800e)) (q (w 0x91c053857f04fe 0x20fc422884d1f26 0x7fc03085fb00c6 0x440028057003a) (w 0x247200ec01d0642 0x7202bc19701ce 0x344080401d8bea 0x44011872900f6)))) (q (q (q (w 0x89c4ac8043000a 0x440cb8367048e 0x1d8c3c8895700be 0x169c341869b0da6) (w 0x211441f801d1076 0x3cf4003401d8bf6 0xb6409c8e068087 0x5940b18043037a)) (q (w 0x1c00281ab03de 0xff429a401d803a 0x10640b7813b039e 0x1c38184630236) (w 0x3aa02fc00500fe 0x6cc0b7806191de 0x1c381841900be 0x17e002855709ce))) (q (q (w 0x213a031c5271219 0x44424803d02aa 0x20ec01ec83f000a 0x19e2fb801d108e) (w 0xf600e803d108d 0x210443c8859010d 0x22c427800500be 0x11dc525405f9076)) (q (w 0xed435d87430b52 0x210c3b288550e9a 0xfac3ce8e9700be 0x1b401881830da2) (w 0x255c17082e705c6 0x1a6c00689610f22 0x22c42788d50d06 0x21140cb803d0c06))))) (q (q (q (w 0x20fc41d884700ce 0x1c00280110cd2 0x15c008400d803a 0x2472018c6d3000a) (w 0x21140cb80310042 0x8f412086d30bee 0x120c02d83250d06 0x20fc41d8889109a)) (q (w 0x6f2006c011001a 0x6ac00380df091a 0xd7c0044021800a 0x6b410a803506e2) (w 0x27bc17089210aae 0x36fc0e481bd049e 0x6ac003896501be 0xc4c0004031800a))) (q (q (w 0x6c2000c005000e 0x962fb8055004a 0x94427804f027d 0x844208a011f26) (w 0x2134423800509ce 0x21246e1818a8043 0x36fc009815b061e 0x140d5800712ca)) (w 0x21040128014806b 0x14339877b006a 0x15909a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2039991),(2,115),(3,152),(5,16711688225),(6,12886392864),(7,94569409871986),(8,46),(9,121510666362994),(10,76473708657571186499657760),(11,1761313),(12,869291496448434329),(13,16980295873),(14,1925312),(16,9150639023281546993696),(17,108211479824628243642114070),(19,139104597450785),(20,132504104665268),(21,11611095179),(22,136904970035415),(24,792357796619918118655969730592),(25,626470506293128361479297835063),(27,12953264273),(28,4464508412844644319273),(29,139103993290967),(31,827016490425868991770288324655),(32,31240868792888314689176574866795672119724833382447),(33,12282159242),(34,120409476563101),(35,869293695404572705),(36,623987671570171914655336366127),(37,37783101223482419254255630),(38,2535578530763324953144947456213032),(40,129207314874583),(41,309518863618569940569451634728),(44,1035946122064060530),(46,108505261752011818179158048),(48,986406526230028402),(49,1139547609620521074),(50,614090803521209621451125481505),(52,596753294007457792766359249038),(54,91277847448042775972798509),(63,1121520566727778418),(73,10335182891),(77,26391433527310),(100,1581239),(107,14698234013),(119,1117024658647605280),(125,12282060914),(136,623996741539562493402816790642),(138,13623754766),(144,1053936882281431087),(146,126115634181390342),(152,14698127515),(154,14698111115),(161,626472924033933969266663940129),(174,12148170866),(175,626471413208889942710598041628),(176,2535600816102105130680435150815272),(177,15772000427),(183,98415552807026),(192,1504264402646474766),(200,11946770586),(207,1378164161628233746),(218,1035927981061693487),(222,100616455241842),(226,15772000410),(231,120410617757835),(235,136904365744242),(241,10335969394),(246,129207314825355),(247,12282314866),(249,101167352037490),(254,4169428079252425007121),(275,11142342363015744405542),(279,100615851130994),(280,120407060095051),(299,15705268371),(301,14698299549),(303,4206091864026900660242),(305,9335038907827156041878),(308,1053942929662296111),(312,12147966066),(318,623996741834741925980799418482),(350,138548934737952),(355,563012083009683516),(384,1053939631060500527),(389,66526628208720),(400,138554573013024),(435,704545),(443,11806425149670160793647),(507,132505379938449),(516,428),(524,1017933926738837618),(540,626472924144785604036578148466),(541,16107839632),(561,120410953375858),(636,111225787599529898595065903),(721,8154384206473894936712),(725,3948067150367910387726),(757,139104664330354),(760,35738154893360),(776,1657386792527724592),(797,128657490935890),(818,1139534964968824946),(825,413),(826,66528238829624),(833,420),(845,424),(867,435807185773817442327222927495),(873,3449143),(874,563016481458970716),(905,168776242905094),(934,68725584363552),(936,3383631),(939,3514703),(945,3449175),(946,16913219677),(951,3416411),(968,3449191),(1004,1085473623806967841),(1011,6174670880),(1015,981870490338172944),(1024,277330306866150151540777033775),(1051,131957100691503),(1066,138553095487520),(1067,183626025746446),(1068,15435751495),(1092,136352328237113),(1097,131957099831405),(1130,3408064),(1132,119311441690777),(1142,16107307089),(1144,66527433523256),(1166,11437526296992653131814),(1180,3481935),(1193,1139531664957218976),(1194,106115288629401),(1195,3481903),(1209,12886179873),(1211,8486322008206566809616),(1218,106394770402078996147396640),(1228,3481969),(1231,6494024117452704669832),(1236,563016479982411856),(1240,13208332681418425950255),(1274,139102516387954),(1320,139102986346610),(1325,986406525491798130),(1371,1058466873409683661),(1394,12886081569),(1432,132503232192657),(1443,12619077197077225750535),(1495,136902150979737),(1508,139103993299117),(1537,1396214294534086694),(1567,1085473623807041681),(1621,106115020095641),(1622,106114483224721),(1630,10470162465),(1668,9664061455),(1682,435806883542358030672054009992),(1727,106114214731921),(1728,136902150955161),(1772,515037464498629473723766415502),(1868,11437526291494759424041),(1968,1558374120105402394),(1981,15975961310911032246286),(1993,1966161),(2014,869295894964707473),(2021,132504104444049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570702 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1cb425f80311081 0x210c42686730e9a 0x211c0108015109e 0x74006883f0002) (w 0x27d40a184388003 0x144b9801700c6 0x13e2006c01d0002 0x20fc2fb88491f26)) (q (w 0x3442786730f62 0x4441d801d108e 0xda46018190802b 0x89c29d81db058e) (w 0x4433987b109f2 0x1cc0348dd88043 0x21241fb8b310b56 0x75c03f81970042))) (q (q (w 0x4c400a8557108a 0x144b98167000e 0x213c41f8ae5108e 0x1a6c4ab86830da6) (w 0x41b3883b001a 0x492010c01d0022 0x113424d8b4700f2 0x3d841ea80230b56)) (q (w 0x25cc0a088470c76 0x1d8c36988d50ede 0x1a6c49c86830f22 0x210c00e801106ce) (w 0x211400687650002 0x3641d8021002a 0xddc2c582b102bd 0x20fc4b981411092)))) (q (q (q (w 0x19d431f86730e5a 0x74008888911e2 0xd9c006884d097e 0x19d431f80270002) (w 0x3442684bf1112 0x58200ac00106ce 0x224c12384f90b16 0x12fc478883f1092)) (q (w 0x211c33987b106ce 0x3a6404980388043 0x1a4c18583b700a6 0x139c09880410be2) (w 0x1b4c47880050022 0x192c32486830ec6 0x1c4a011c4bf0cea 0x2640cf81e701a6))) (q (q (w 0x63c74c80390592 0x1a0c36980050022 0xedc400804c804b 0x25cc01188431352) (w 0x8430188f1107e 0x213c33a864b004a 0x213444484bf002a 0x211c008883b001a)) (q (w 0x860008367003a 0x2474164809904bd 0x94010819700da 0x19d436989570c96) (w 0x5442786830d36 0x213441f8889097e 0xd9c002883b001a 0x740088001108e))))) (q (q (q (q (w 0x3fc4cf8042801b 0x63411d81bd03e6 0x14008822d0136 0x1a6c4ab81db000e) (w 0x8bc18086c6802b 0x1c00880fb04d2 0x54039800503de 0x25cc572800d03de)) (q (w 0x74002800102ce 0x1409a80608003 0x12da006c0010036 0x2400ac0dd074e) (w 0x1c12b8463001a 0x400d80050bf6 0xdf44a98954803b 0x1f9a010c001000e))) (q (q (w 0x266430882490fde 0x171c01081790d36 0x212400e80130d4a 0xdc00885f711da) (w 0x6c00b8005000e 0x6044bb40178002 0x1ef43d88f7b0ea2 0x8ec1e686110722)) (q (w 0xe3c1bd81d303a2 0x17844aa818b11b2 0x2f2452885eb0b8e 0xec00986a30d4a) (w 0x17d4476843b1092 0x342400d80050192 0x1c00080370022 0x3740b7401d802e)))) (q (q (q (w 0x118c006841904c6 0x6c0028665000e 0xcc41d400d8002 0x155c41b800d0026) (w 0x3240088017003a 0x3600080050036 0x1c000817d175d 0x4d4138818a8027)) (q (w 0x4840074017800a 0x446bf8cad002e 0x1c000817d000a 0xac6bf8016801f) (w 0x1c0008009026a 0x6e2fd800e802f 0x2c476800d0579 0x17dc00d80071b02))) (q (q (w 0x4540e7401d8002 0x1c23180150012 0x4468485fb04ae 0x142fb801b11da) (w 0x860778840802b 0x2124185823110ad 0x213465e84090eae 0x7400a88410042)) (q (w 0x17dc00d8d0911da 0x168c55b40158022 0x14452d802f11b2 0x118c02c81ed0012) (w 0x40be8015000a 0x140f1401b800e 0x44c1e3859e803b 0x440da801f03b2)))))) (q (q (q (q (w 0x7e00080c9000e 0x99c00f8fbd1a49 0xc01789550316 0xe003800102fa) (w 0x9c4001801d002d 0x159a001c005038a 0x21640cb857f00ba 0x20ec422884d1092)) (q (w 0x32400a801109ce 0x4c00bc5a70002 0x5f461f801b1082 0x11a00dc001000e) (w 0x40be8d7f1956 0xc098801d800e 0xe00d80150026 0x6c0018fcb0039))) (q (q (w 0x2122001c00f0002 0x20ec3f8884503fa 0x3242fa802d1082 0x4400180150002) (w 0x3dec3cb89b0801f 0x152c06e84b70722 0x21140888009032e 0x20ec231805903da)) (q (w 0x34240068007000a 0x5400780110006 0x5a004c0010192 0x4e0048841001e) (w 0x58c0c5823b0031 0x96c06b804b02ba 0x213465e8849097e 0x244208013109e)))) (q (q (q (w 0x34240068007000a 0x400780110006 0x1c0bc80448013 0x17d4004400f8002) (w 0x20dc01480008013 0x1c002831f03ae 0x2400a85570022 0x3c4c240138002)) (q (w 0x210400186730ef6 0x542ab801304fa 0x3240068009000a 0x11465e40058002) (w 0x4001800502ce 0x1c01b80008007 0xc0068320800b 0x40058320800f))) (q (q (w 0x192004c003001a 0x20ec427884d1352 0x17ec004800706ce 0x3400080c911da) (w 0x1e2fa80050006 0xc3f8842b10a9 0x1b52004c005001a 0x23b401f80490a16)) (q (w 0x211c002884f109a 0x2400584090eae 0xc00380110002 0x240b387d9001a) (w 0x1000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h39 h55 h59 h61 h79 h94 h95 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2570702 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3913,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1074 u81 81),(R u98 Z1938 98),(R u119 (R Z2855 u103 103) 119)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4069,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1251,(R u34 Z2134 34),Z3117⟩,⟨Z600,Z1420,(R (R Z2326 u111 111) u125 125),Z3524⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1657 u95 95) u128 128),Z2653,Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3939,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1132,Z2011,Z2922⟩,⟨⟨(R u1 Z426 1),Z4129,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1285 u81 81),(R (R Z2193 u47 47) u59 59),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z637,Z1440,Z2362,Z3585⟩,⟨Z948,(R Z1770 u33 33),(R Z2696 u114 114),Z3803⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z3970 u15 15) u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1187,Z2065,Z2966⟩,⟨⟨Z497,Z4165,Z497,Z497⟩,Z1343,(R u48 Z2230 48),Z3317⟩,⟨Z671,(R (R Z1498 u94 94) u125 125),(R u48 (R Z2457 u47 47) 48),Z3637⟩,⟨(R u18 Z983 18),(R u98 Z1829 98),(R u119 Z2739 119),Z3837⟩⟩,⟨⟨⟨Z275,Z4040,Z275,Z275⟩,Z1222,Z2097,(R Z3013 u114 114)⟩,⟨Z554,Z1394,(R Z2270 u112 112),Z3424⟩,⟨(R Z721 u94 94),Z1519,Z2598,Z3718⟩,⟨Z1032,Z1887,Z2787,Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3917,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1083 18),(R u98 Z1948 98),Z2875⟩,⟨⟨Z400,Z4076,Z400,Z400⟩,(R Z1260 u17 17),(R u98 Z2152 98),(R Z3121 u123 123)⟩,⟨Z610,Z1425,(R u48 Z2331 48),Z3540⟩,⟨(R u82 Z910 82),(R u98 Z1735 98),Z2664,Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3950,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1153 u31 31) u55 55),(R u48 (R u39 Z2019 39) 48),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4153,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1293 18),Z2200,(R (R Z3229 u94 94) u128 128)⟩,⟨Z650,Z1447,Z2374,Z3602⟩,⟨Z960,(R (R Z1794 u97 97) u103 103),Z2706,Z3810⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z3977 u15 15) u79 79),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1192,Z2074,Z2977⟩,⟨(R Z510 u66 66),(R (R Z1366 u31 31) u59 59),(R u48 Z2236 48),Z3323⟩,⟨Z687,Z1503,(R u48 Z2461 48),Z3644⟩,⟨(R u82 Z998 82),(R u98 Z1840 98),Z2755,Z3854⟩⟩,⟨⟨⟨Z287,Z4048,Z287,Z287⟩,Z1226,Z2109,Z3071⟩,⟨(R Z564 u79 79),Z1400,Z2281,Z3446⟩,⟨Z788,Z1618,(R (R Z2620 u55 55) u59 59),Z3724⟩,⟨Z1043,(R (R Z1904 u97 97) u103 103),Z2794,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3924,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1103 82),(R u39 Z1959 39),(R Z2883 u55 55)⟩,⟨⟨Z404,Z4118,Z404,Z404⟩,Z1267,(R u98 Z2160 98),Z3195⟩,⟨Z615,Z1429,Z2339,Z3559⟩,⟨Z924,Z1746,(R Z2673 u50 50),Z3787⟩⟩,⟨⟨⟨Z173,Z3957,Z173,Z173⟩,(R u119 Z1159 119),(R u48 Z2028 48),Z2948⟩,⟨⟨(R u65 Z450 65),Z4157,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1306 18),(R (R Z2219 u111 111) u123 123),(R u63 (R u48 Z3267 48) 63)⟩,⟨Z654,(R (R Z1470 u31 31) u61 61),(R Z2378 u112 112),Z3616⟩,⟨(R Z966 u81 81),(R u34 Z1801 34),(R (R Z2724 u55 55) u61 61),Z3826⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4017,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1202,Z2083,(R Z2991 u50 50)⟩,⟨Z528,Z1375,Z2247,Z3328⟩,⟨Z701,Z1508,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3680⟩,⟨(R u82 Z1008 82),(R u39 Z1854 39),Z2762,Z3863⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4055,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1231,(R Z2115 u97 97),Z3091⟩,⟨Z588,Z1406,(R (R Z2299 u47 47) u61 61),Z3491⟩,⟨(R u48 Z795 48),(R Z1629 u31 31),(R u119 Z2627 119),Z3738⟩,⟨Z1051,(R u34 Z1911 34),(R Z2802 u114 114),(R (R Z3897 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3935,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1121 82),(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z420 1),Z4122,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1274,Z2172,(R Z3200 u61 61)⟩,⟨Z624,Z1436,(R u48 Z2344 48),Z3575⟩,⟨Z936,(R u39 Z1763 39),Z2690,Z3794⟩⟩,⟨⟨⟨Z185,(R (R Z3963 u15 15) u79 79),Z185,Z185⟩,(R Z1176 u95 95),(R (R Z2058 u103 103) u112 112),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z471,Z4161,Z471,Z471⟩,(R u82 Z1328 82),Z2223,(R u63 Z3271 63)⟩,⟨(R Z666 u79 79),(R (R Z1494 u94 94) u95 95),(R u48 Z2448 48),Z3620⟩,⟨(R u18 Z971 18),(R u34 Z1813 34),(R u119 Z2730 119),Z3830⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4030,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1214,Z2091,Z2997⟩,⟨Z542,(R (R Z1390 u95 95) u123 123),Z2258,Z3339⟩,⟨Z715,Z1513,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3697⟩,⟨Z1021,(R u39 Z1868 39),(R Z2778 u50 50),Z3874⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4062,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1242,(R u34 Z2122 34),(R Z3096 u59 59)⟩,⟨Z595,Z1412,Z2311,Z3498⟩,⟨Z815,(R (R Z1653 u94 94) u95 95),Z2636,Z3756⟩,⟨Z1064,(R u34 Z1922 34),(R u127 (R u119 Z2841 119) 127),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3914,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1076,(R u98 Z1942 98),Z2859⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4073,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1254,(R u98 Z2145 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z604,Z1421,(R (R Z2328 u111 111) u125 125),Z3536⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1720 34),Z2654,Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3940 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1135,(R u48 (R u39 Z2013 39) 48),Z2932⟩,⟨⟨(R u65 Z437 65),Z4130,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1286 u81 81),(R (R Z2195 u47 47) u59 59),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z638,Z1441,Z2363,Z3589⟩,⟨Z949,Z1780,(R Z2697 u114 114),Z3806⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z3971 u15 15) u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1189,Z2067,Z2968⟩,⟨⟨Z498,Z4166,Z498,Z498⟩,Z1344,Z2231,Z3318⟩,⟨Z674,(R (R Z1499 u95 95) u125 125),(R u48 (R Z2458 u47 47) 48),Z3639⟩,⟨(R u18 Z985 18),(R u98 Z1836 98),(R u119 Z2742 119),Z3847⟩⟩,⟨⟨⟨Z277,Z4044,Z277,Z277⟩,Z1223,Z2102,(R Z3015 u114 114)⟩,⟨Z558,Z1395,(R Z2271 u112 112),Z3427⟩,⟨(R Z722 u94 94),Z1525,(R (R Z2615 u55 55) u59 59),Z3719⟩,⟨Z1037,Z1888,Z2788,Z3882⟩⟩⟩,⟨⟨⟨⟨Z88,Z3918,Z88,Z88⟩,(R u18 Z1087 18),(R u98 Z1949 98),Z2878⟩,⟨⟨Z401,Z4077,Z401,Z401⟩,Z1262,(R u98 Z2154 98),(R (R Z3122 u123 123) u128 128)⟩,⟨Z612,Z1426,(R u48 Z2332 48),Z3542⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1736 98),Z2665,Z3773⟩⟩,⟨⟨⟨Z139,Z3951,Z139,Z139⟩,(R (R Z1154 u31 31) u55 55),(R u48 (R u39 Z2020 39) 48),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),Z4154,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1297 18),Z2205,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z651,Z1452,Z2375,Z3613⟩,⟨Z961,(R (R Z1795 u97 97) u103 103),Z2719,Z3813⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z3978 u15 15) u79 79),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1197,Z2076,Z2978⟩,⟨Z512,(R (R Z1367 u31 31) u59 59),(R u48 Z2240 48),Z3324⟩,⟨Z694,Z1504,Z2488,Z3661⟩,⟨(R u82 Z999 82),(R u98 Z1841 98),Z2756,Z3858⟩⟩,⟨⟨⟨Z288,Z4049,Z288,Z288⟩,Z1227,(R Z2111 u97 97),Z3085⟩,⟨Z565,Z1401,Z2285,Z3452⟩,⟨(R u48 Z790 48),Z1620,(R u119 Z2621 119),Z3726⟩,⟨(R Z1044 u17 17),Z1905,Z2799,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3925,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1109 82),(R u39 Z1962 39),(R Z2884 u55 55)⟩,⟨⟨Z405,Z4119,Z405,Z405⟩,Z1268,(R u98 Z2161 98),Z3196⟩,⟨Z616,Z1430,(R u48 Z2341 48),Z3560⟩,⟨Z926,(R u39 Z1751 39),Z2678,Z3789⟩⟩,⟨⟨⟨Z175,Z3958,Z175,Z175⟩,(R u119 Z1162 119),(R u48 Z2031 48),Z2958⟩,⟨⟨(R u65 Z452 65),Z4158,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1316 82),(R Z2220 u123 123),(R u63 Z3268 63)⟩,⟨Z663,(R (R Z1471 u31 31) u61 61),(R Z2379 u112 112),Z3617⟩,⟨(R Z967 u81 81),(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61),Z3827⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4019,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1210,(R Z2086 u33 33),Z2992⟩,⟨Z532,Z1381,Z2252,Z3333⟩,⟨Z704,Z1509,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3682⟩,⟨(R u82 Z1009 82),(R u39 Z1855 39),Z2767,Z3866⟩⟩,⟨⟨⟨Z300,Z4059,Z300,Z300⟩,Z1235,(R Z2116 u97 97),(R Z3092 u59 59)⟩,⟨Z590,Z1407,(R (R Z2300 u47 47) u61 61),Z3493⟩,⟨(R u48 Z796 48),(R Z1630 u31 31),Z2630,Z3739⟩,⟨Z1057,(R u34 Z1916 34),(R Z2805 u114 114),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3936,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1126 u94 94),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2912⟩,⟨⟨(R u1 Z421 1),Z4123,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1277,Z2174,(R Z3201 u61 61)⟩,⟨Z625,Z1437,(R u48 Z2345 48),Z3578⟩,⟨Z937,(R u39 Z1764 39),Z2691,Z3799⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z3964 u15 15) u79 79),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1182,(R (R Z2061 u103 103) u112 112),(R Z2962 u123 123)⟩,⟨⟨Z472,Z4162,Z472,Z472⟩,(R u82 Z1329 82),(R u48 Z2224 48),(R u63 (R u48 Z3272 48) 63)⟩,⟨(R Z667 u79 79),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u48 Z2450 48),Z3632⟩,⟨(R u18 Z972 18),(R u98 Z1826 98),Z2733,Z3831⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4032,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1216,Z2093,Z2998⟩,⟨Z546,(R Z1391 u123 123),Z2259,Z3341⟩,⟨(R Z718 u94 94),Z1514,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3704⟩,⟨Z1023,Z1872,(R Z2779 u50 50),Z3875⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4063,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1245,(R u34 Z2125 34),Z3111⟩,⟨Z597,Z1413,Z2320,Z3506⟩,⟨Z817,(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2644 u123 123),Z3758⟩,⟨Z1069,(R u98 Z1932 98),(R u127 (R u119 Z2843 119) 127),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1077 18),(R u98 Z1943 98),Z2871⟩,⟨⟨Z378,Z4074,Z378,Z378⟩,(R Z1256 u17 17),(R u98 Z2148 98),(R (R Z3119 u123 123) u128 128)⟩,⟨Z606,Z1423,Z2329,Z3538⟩,⟨(R u82 Z906 82),(R u34 Z1723 34),Z2655,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3945,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1141,(R u48 (R u39 Z2016 39) 48),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4131,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,(R (R Z2196 u47 47) u59 59),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R Z639 u15 15),Z1444,Z2364,Z3591⟩,⟨Z951,Z1781,(R Z2699 u114 114),Z3808⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z3975 u15 15) u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1190,Z2068,Z2969⟩,⟨⟨(R Z507 u66 66),Z4167,(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1363 u31 31) u59 59),Z2233,Z3319⟩,⟨Z675,Z1501,(R u48 (R Z2459 u47 47) 48),Z3641⟩,⟨(R u18 Z986 18),(R u98 Z1837 98),(R Z2751 u125 125),Z3848⟩⟩,⟨⟨⟨Z281,Z4045,Z281,Z281⟩,Z1224,Z2103,(R Z3016 u114 114)⟩,⟨(R Z559 u79 79),Z1398,(R Z2275 u112 112),Z3439⟩,⟨(R Z723 u94 94),Z1606,(R (R Z2616 u55 55) u59 59),Z3721⟩,⟨Z1038,Z1898,Z2789,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z3919 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1089 18),(R u98 Z1950 98),(R Z2880 u55 55)⟩,⟨⟨Z402,Z4078,Z402,Z402⟩,Z1264,(R u98 Z2157 98),Z3177⟩,⟨Z613,Z1427,(R u48 Z2333 48),Z3543⟩,⟨Z917,(R u98 Z1739 98),(R Z2670 u50 50),Z3774⟩⟩,⟨⟨⟨Z146,Z3955,Z146,Z146⟩,(R (R Z1155 u31 31) u55 55),(R u39 Z2021 39),Z2946⟩,⟨⟨(R u65 Z447 65),Z4155,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),(R u63 Z3265 63)⟩,⟨Z652,Z1455,(R Z2376 u112 112),Z3614⟩,⟨Z963,Z1799,(R (R Z2721 u55 55) u61 61),Z3817⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z3979 u15 15) u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1199,Z2077,(R Z2989 u50 50)⟩,⟨Z515,Z1369,(R u48 Z2241 48),Z3325⟩,⟨Z695,Z1506,Z2499,Z3663⟩,⟨(R u82 Z1000 82),Z1850,Z2757,Z3860⟩⟩,⟨⟨⟨Z293,Z4050,Z293,Z293⟩,Z1228,(R Z2112 u97 97),Z3086⟩,⟨Z571,Z1403,Z2294,Z3488⟩,⟨(R u48 Z792 48),Z1623,Z2623,Z3733⟩,⟨(R Z1046 u17 17),(R u34 Z1906 34),(R Z2800 u114 114),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3929,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1114 82),(R u39 Z1965 39),(R u119 Z2889 119)⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,Z1271,(R u98 Z2163 98),(R Z3198 u61 61)⟩,⟨Z617,Z1432,(R u48 Z2342 48),Z3561⟩,⟨Z934,(R u39 Z1752 39),Z2681,Z3791⟩⟩,⟨⟨⟨Z176,Z3959,Z176,Z176⟩,(R u119 Z1168 119),Z2053,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z455,Z4159,Z455,Z455⟩,(R u82 Z1322 82),(R (R Z2221 u111 111) u123 123),(R u63 Z3269 63)⟩,⟨Z664,(R (R Z1473 u31 31) u61 61),(R Z2381 u112 112),Z3618⟩,⟨(R Z969 u81 81),(R u34 Z1810 34),(R u119 Z2727 119),Z3828⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4024,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1211,(R Z2088 u33 33),Z2994⟩,⟨(R Z533 u15 15),(R Z1388 u95 95),Z2253,Z3335⟩,⟨Z706,Z1510,Z2525,Z3684⟩,⟨(R u82 Z1011 82),(R u39 Z1866 39),Z2768,Z3868⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4060,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1236,Z2117,(R Z3093 u59 59)⟩,⟨Z593,Z1410,(R (R Z2302 u47 47) u61 61),Z3495⟩,⟨(R u48 Z797 48),(R Z1631 u31 31),(R u119 Z2632 119),Z3741⟩,⟨Z1058,(R u34 Z1917 34),(R u127 (R u119 Z2834 119) 127),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3937,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,(R (R (R u39 Z1983 39) u47 47) u55 55),Z2920⟩,⟨⟨(R u1 Z423 1),Z4127,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1280,Z2179,Z3220⟩,⟨Z626,Z1438,Z2354,Z3579⟩,⟨(R Z940 u17 17),(R u39 Z1765 39),Z2693,Z3800⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z3965 u15 15) u79 79),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1184,(R (R Z2062 u103 103) u112 112),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z486,Z4163,Z486,Z486⟩,(R Z1337 u94 94),(R u48 Z2228 48),(R u63 Z3273 63)⟩,⟨(R Z668 u79 79),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u48 Z2453 48),Z3633⟩,⟨(R u18 Z974 18),(R u98 Z1827 98),Z2736,Z3832⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4034,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1217,Z2094,Z3003⟩,⟨Z547,(R (R Z1392 u95 95) u123 123),Z2265,Z3397⟩,⟨Z719,Z1515,Z2594,Z3706⟩,⟨Z1025,(R Z1877 u33 33),Z2781,Z3877⟩⟩,⟨⟨⟨Z329,Z4064,Z329,Z329⟩,Z1247,(R u34 Z2128 34),Z3112⟩,⟨Z598,Z1414,(R (R Z2323 u111 111) u125 125),Z3517⟩,⟨Z820,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2647,Z3759⟩,⟨(R Z1071 u81 81),(R u98 Z1936 98),(R u127 (R u119 Z2847 119) 127),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3916,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1081 18),(R u98 Z1944 98),Z2872⟩,⟨⟨Z398,Z4075,Z398,Z398⟩,(R Z1259 u17 17),(R u98 Z2151 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z607,Z1424,(R u48 Z2330 48),Z3539⟩,⟨(R u82 Z907 82),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2656,Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3946,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1151 u31 31) u55 55),(R u39 Z2017 39),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4132,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1290 18),Z2198,(R (R Z3228 u94 94) u125 125)⟩,⟨(R Z640 u15 15),Z1446,Z2365,Z3596⟩,⟨Z952,Z1792,Z2700,Z3809⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z3976 u15 15) u79 79),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1191,Z2070,Z2972⟩,⟨(R Z509 u66 66),(R (R Z1364 u31 31) u59 59),(R u48 Z2235 48),Z3321⟩,⟨Z681,Z1502,(R u48 (R Z2460 u47 47) 48),Z3642⟩,⟨(R u82 Z997 82),(R u98 Z1839 98),Z2753,Z3849⟩⟩,⟨⟨⟨Z282,Z4046,Z282,Z282⟩,Z1225,Z2106,(R Z3017 u114 114)⟩,⟨(R Z560 u79 79),Z1399,Z2276,Z3445⟩,⟨Z777,Z1617,(R (R Z2619 u55 55) u59 59),Z3722⟩,⟨Z1039,(R (R Z1901 u97 97) u103 103),Z2793,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3923,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1094 18),Z1955,(R Z2881 u55 55)⟩,⟨⟨Z403,Z4114,Z403,Z403⟩,Z1265,(R u98 Z2158 98),Z3194⟩,⟨Z614,Z1428,Z2335,Z3553⟩,⟨Z922,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2671 u50 50),Z3784⟩⟩,⟨⟨⟨Z172,Z3956,Z172,Z172⟩,Z1156,(R u48 Z2025 48),Z2947⟩,⟨⟨(R u65 Z449 65),Z4156,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1303 18),(R Z2218 u111 111),(R u63 Z3266 63)⟩,⟨Z653,(R (R Z1469 u31 31) u61 61),(R Z2377 u112 112),Z3615⟩,⟨(R Z964 u81 81),(R u34 Z1800 34),(R (R Z2722 u55 55) u61 61),Z3823⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z3980 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1200,Z2080,(R Z2990 u50 50)⟩,⟨Z522,Z1370,(R u48 Z2242 48),Z3327⟩,⟨Z699,Z1507,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3670⟩,⟨(R u82 Z1007 82),Z1852,Z2761,Z3861⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4054,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1230,(R Z2114 u97 97),Z3087⟩,⟨Z585,Z1404,(R (R Z2297 u47 47) u61 61),Z3489⟩,⟨(R u48 Z793 48),(R Z1628 u31 31),(R u119 Z2626 119),Z3735⟩,⟨(R Z1048 u17 17),(R u34 Z1910 34),(R Z2801 u114 114),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3934,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1115 82),(R u39 Z1971 39),Z2898⟩,⟨⟨(R u1 Z417 1),Z4121,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1273,Z2170,(R Z3199 u61 61)⟩,⟨Z618,Z1433,(R u48 Z2343 48),Z3572⟩,⟨Z935,Z1754,Z2682,Z3792⟩⟩,⟨⟨⟨Z184,Z3960,Z184,Z184⟩,(R u119 Z1171 119),Z2056,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z460,Z4160,Z460,Z460⟩,(R u82 Z1323 82),(R (R Z2222 u111 111) u123 123),(R u63 (R u48 Z3270 48) 63)⟩,⟨(R Z665 u79 79),Z1490,(R u48 Z2446 48),Z3619⟩,⟨Z970,(R u34 Z1811 34),(R u119 Z2729 119),Z3829⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4028,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1213,(R Z2089 u33 33),Z2995⟩,⟨Z541,(R (R Z1389 u95 95) u123 123),Z2257,Z3337⟩,⟨Z710,Z1512,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3686⟩,⟨(R u82 Z1012 82),(R u39 Z1867 39),Z2773,Z3873⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4061,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1239,(R u34 Z2119 34),(R Z3094 u59 59)⟩,⟨Z594,Z1411,Z2309,Z3496⟩,⟨Z814,Z1649,(R u119 Z2633 119),Z3745⟩,⟨Z1063,(R u34 Z1918 34),(R u127 (R u119 Z2837 119) 127),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3938,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1130,(R (R (R u39 Z1984 39) u47 47) u55 55),Z2921⟩,⟨⟨(R u1 Z424 1),Z4128,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1282 u81 81),(R (R Z2191 u47 47) u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨Z628,Z1439,Z2361,Z3582⟩,⟨(R Z941 u17 17),Z1766,(R Z2694 u114 114),Z3801⟩⟩,⟨⟨⟨Z194,(R (R Z3966 u15 15) u79 79),Z194,Z194⟩,Z1186,Z2064,Z2965⟩,⟨⟨Z489,Z4164,Z489,Z489⟩,Z1341,(R u48 Z2229 48),(R u63 (R u48 Z3274 48) 63)⟩,⟨(R Z670 u79 79),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u48 (R Z2456 u47 47) 48),Z3635⟩,⟨(R u18 Z981 18),(R u98 Z1828 98),(R u119 Z2738 119),Z3835⟩⟩,⟨⟨⟨Z244,Z4035,Z244,Z244⟩,Z1218,Z2096,Z3004⟩,⟨Z548,(R (R Z1393 u95 95) u123 123),Z2269,Z3399⟩,⟨(R Z720 u94 94),Z1516,Z2597,Z3716⟩,⟨Z1027,Z1886,Z2782,Z3880⟩⟩,⟨⟨⟨Z332,Z4068,Z332,Z332⟩,Z1248,(R u34 Z2131 34),Z3113⟩,⟨Z599,Z1415,(R (R Z2325 u111 111) u125 125),Z3521⟩,⟨(R (R Z825 u79 79) u112 112),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2652,Z3760⟩,⟨(R Z1072 u81 81),(R u98 Z1937 98),(R u127 (R u119 Z2850 119) 127),Z3912⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
