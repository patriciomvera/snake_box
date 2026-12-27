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
private def s2573788 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 136351656640566) (lf 141838208024582) (lf 141838208024582)) (lf 25841409253391) (lf 62127843418129) (lf 134156727763122)) (node (lf 95667176464518) (lf 133603213615283) (lf 2040009) (lf 3326211)) (node (lf 50031738724379) (lf 101717107875993) (lf 194621209362531) (lf 3359055)) (node (lf 100617059360903) (lf 6912794631) (lf 1941613) (lf 3359103))) (node (node (node (lf 10134610055) (lf 138551351017536) (lf 10134610055) (lf 10134610055)) (lf 35737416622125) (lf 50033618214931) (lf 139104664576213)) (node (lf 5570224147) (lf 93091568025198314593337364) (lf 120410684874907) (lf 3293473)) (node (lf 33537319477275) (lf 1414163272303001642) (lf 131407143526599) (lf 3539291)) (node (lf 11342766217) (lf 15638077641) (lf 139104396091565) (lf 128652524994576))) (node (node (node (lf 2885804043) (lf 136354877866086) (lf 2885804043) (lf 2885804043)) (lf 132503030849709) (lf 7852499029) (lf 16712114409)) (node (lf 46731190542357) (lf 101717107957927) (lf 14832853149) (lf 3440943)) (node (lf 88521223381137) (lf 68723570860085) (lf 13282196222757367775272) (lf 3441003)) (node (lf 10994736874783114616842) (lf 128656552321162) (lf 62129722695729) (lf 1277980))) (node (node (lf 86321394720907) (lf 1466419) (lf 12617996332616565440534) (lf 16980476124)) (node (lf 963853893275631750) (lf 31339772715033) (lf 1827035) (lf 3440955)) (node (lf 1368103) (lf 11806492703664302850080) (lf 1630362445917470794) (lf 3506547)) (node (lf 4094009387) (lf 15906611405) (lf 1085498367650955440) (lf 1884262)))) (node (node (node (node (lf 9799024774) (lf 126456320278586) (lf 9799024774) (lf 9799024774)) (lf 1360112928808026126) (lf 132505178579089) (lf 68727597867123)) (node (lf 44533509398543) (lf 133602945163411) (lf 1794139) (lf 3482023)) (node (lf 120407060603027) (lf 136902151184565) (lf 16242229475) (lf 3539279)) (node (lf 819750800968704134) (lf 127008023044231) (lf 68726792478765) (lf 3473791))) (node (node (node (lf 13355901063) (lf 131955757547606) (lf 13355901063) (lf 13355901063)) (lf 26941189333009) (lf 133605092925651) (lf 139104933028021)) (node (lf 82814444134824463330082835) (lf 12416622741) (lf 990912328639266970) (lf 3227941)) (node (lf 8117288054694580748428) (lf 102816351084699) (lf 8781695141208057757862) (lf 3162467)) (node (lf 12416524425) (lf 15638012041) (lf 1135039063399415980) (lf 138548129792016))) (node (node (node (lf 10403029131) (lf 136355146301546) (lf 10403029131) (lf 10403029131)) (lf 106114751783057) (lf 14295916693) (lf 136905574121656)) (node (lf 1237015) (lf 101167352135846) (lf 16980353237) (lf 3162419)) (node (lf 10805813393) (lf 68723839311917) (lf 132506789404841) (lf 3178861)) (node (lf 102815948431499) (lf 6241755211) (lf 13577380161132188991568) (lf 119857237147676))) (node (node (lf 112711552868493) (lf 63225475784723) (lf 14430036119) (lf 1958111)) (node (lf 31338296188951) (lf 66524816023605) (lf 14967087313) (lf 3277117)) (node (lf 30239724199943) (lf 12953452704) (lf 131407546245323) (lf 3252619)) (node (lf 90673421238059478307651596) (lf 5436432455) (lf 64329148555315) (lf 2031736)))) (node (node (node (node (lf 4764852231) (lf 138550948364346) (lf 4764852231) (lf 4764852231)) (lf 96218744414351) (lf 16174948497) (lf 64329148440629)) (node (lf 6493974569610265067656) (lf 1089971177462849682) (lf 12765570287955624935450) (lf 3522823)) (node (lf 120409073868947) (lf 7084382990303170461848) (lf 57731273252903) (lf 3473751)) (node (lf 3288670247) (lf 1646665) (lf 13429788193594314162220) (lf 1179664))) (node (node (node (lf 22541666230281) (lf 128657491050586) (lf 22541666230281) (lf 22541666230281)) (lf 62125695688721) (lf 133605092909203) (lf 1135041812513849524)) (node (lf 10403111059) (lf 1499191) (lf 68725718605901) (lf 3162407)) (node (lf 990879889489035404) (lf 12550750362) (lf 1908841) (lf 3424615)) (node (lf 1400875) (lf 7181393995) (lf 16175194347) (lf 102264782405656))) (node (node (node (lf 11476787339) (lf 138554572243056) (lf 11476787339) (lf 11476787339)) (lf 132504104607917) (lf 16443482325) (lf 14020102025498824900700)) (node (lf 47832447000599) (lf 100617260679318) (lf 16980353181) (lf 3359031)) (node (lf 12953329817) (lf 95509714816837451367415836) (lf 136905372803241) (lf 3375473)) (node (lf 129205167055019) (lf 7315628109) (lf 132507192107185) (lf 136349911810076))) (node (node (lf 25839664226311) (lf 63225878437907) (lf 16711868629) (lf 8658067521)) (node (lf 10805780631) (lf 66524816023577) (lf 14966988961) (lf 3440961)) (node (lf 10847144907794660253702) (lf 1745097) (lf 131407411962027) (lf 3449251)) (node (lf 11879686285) (lf 1504253957957566478) (lf 1666395641519816754) (lf 131953073193006)))) (node (node (node (node (lf 9597689991) (lf 128655746220096) (lf 9597689991) (lf 9597689991)) (lf 1071953480082866318) (lf 63227757764691) (lf 13724936103172250435636)) (node (lf 7674638256168252850312) (lf 4094074931) (lf 121510733439131) (lf 3408153)) (node (lf 981886983818403986) (lf 33539064487979) (lf 1612345848116068390) (lf 3391835)) (node (lf 7046832169) (lf 14027399367) (lf 139104127639757) (lf 105562780467216))) (node (node (node (lf 110511187435657) (lf 138553095848026) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446953) (lf 1089990970819895442) (lf 1693423836756607080)) (node (lf 14161240211) (lf 1396146674501828646) (lf 12839492372788570325020) (lf 3309867)) (node (lf 35736342732817) (lf 35738222026797) (lf 66527500755017) (lf 3211625)) (node (lf 32438747488267) (lf 120410282221707) (lf 16040943791) (lf 131951596797976))) (node (node (lf 13624500363) (lf 132503030800529) (lf 47834326425623) (lf 139104664527069)) (node (lf 100615582834823) (lf 66524279136309) (lf 1826911) (lf 3506487)) (node (lf 1417385) (lf 35737953509409) (lf 1117020816129196200) (lf 3539313)) (node (lf 1053937981860438154) (lf 13758980237) (lf 132507057660081) (lf 1523770))) (node (node (lf 96216999387275) (lf 102816619602099) (lf 16711868617) (lf 3162371)) (node (lf 6789122479188201341064) (lf 136901614297269) (lf 122060556337312) (lf 3178821)) (node (lf 127005338443943) (lf 5839069255) (lf 8781713157805590528170) (lf 3219847)) (node (lf 1433647) (lf 7583965261) (lf 134706483585203) (lf 119858981978166))))) (node (node (node (node (node (lf 1138823) (lf 138550679928886) (lf 1138823) (lf 1138823)) (lf 1360113478899417126) (lf 62127843385361) (lf 1099011914909499570)) (node (lf 95667109314694) (lf 133602810945683) (lf 1646745) (lf 3350935)) (node (lf 50031738707987) (lf 136901614297257) (lf 194621209395299) (lf 3440975)) (node (lf 127005875364007) (lf 56630687883271) (lf 68727060930667) (lf 3383707))) (node (node (node (lf 11208351879) (lf 119861129461846) (lf 11208351879) (lf 11208351879)) (lf 26941189365777) (lf 63227757748243) (lf 139104664576181)) (node (lf 3422773267) (lf 12416622771) (lf 999920078253867210) (lf 3326241)) (node (lf 51129505521691) (lf 1414163272303001626) (lf 131407143526567) (lf 3178845)) (node (lf 15637749927) (lf 14027399305) (lf 132507057627309) (lf 131951059927056))) (node (node (node (lf 5033287691) (lf 138553901154406) (lf 5033287691) (lf 5033287691)) (lf 106114751783081) (lf 1745107) (lf 136905641238713)) (node (lf 86321931657363) (lf 101717107957911) (lf 139103053766869) (lf 3457327)) (node (lf 106113677893785) (lf 68723570860077) (lf 13282196226605859799080) (lf 3457387)) (node (lf 10994736881380184383498) (lf 128657491845258) (lf 62129722499121) (lf 100066027552796))) (node (node (lf 95117487743115) (lf 32439284441139) (lf 14967038163) (lf 139104597410012)) (node (lf 963870386017198226) (lf 66524279136297) (lf 1827031) (lf 3473723)) (node (lf 30239724216359) (lf 106115288670369) (lf 1630362445917470762) (lf 3277173)) (node (lf 7315234859) (lf 14832738445) (lf 1085497268139327664) (lf 1917034)))) (node (node (node (node (lf 1105927) (lf 128655343566906) (lf 1105927) (lf 1105927)) (lf 97318524510375) (lf 16174948553) (lf 66528306159669)) (node (lf 82209907429036952849072140) (lf 133603213598867) (lf 51133398278171) (lf 3514795)) (node (lf 102814874558603) (lf 106115288604825) (lf 16242262243) (lf 3359063)) (node (lf 1035927981531660455) (lf 126458200129735) (lf 68727060930637) (lf 3506559))) (node (node (node (lf 13356032135) (lf 136353804124246) (lf 13356032135) (lf 13356032135)) (lf 62125695688745) (lf 133605361361107) (lf 139104664330421)) (node (lf 10403094675) (lf 16443187381) (lf 999919527894007962) (lf 3260709)) (node (lf 990879889489084564) (lf 102816283967642) (lf 1044962122311188646) (lf 3309923)) (node (lf 15637881001) (lf 1663051) (lf 1080994218401956012) (lf 85772107743256))) (node (node (node (lf 11476770955) (lf 138554169589866) (lf 11476770955) (lf 11476770955)) (lf 132504104607919) (lf 1810645) (lf 2072701)) (node (lf 30238247673875) (lf 101167352135830) (lf 14832803997) (lf 3277107)) (node (lf 12953329821) (lf 68723839311901) (lf 136904835915977) (lf 3244397)) (node (lf 129205167038635) (lf 7315497035) (lf 13577380161132188991536) (lf 126454307012636))) (node (node (lf 918828891648401546) (lf 32439284424723) (lf 118211661586583) (lf 1949918)) (node (lf 10330428900450345598996) (lf 66524279119897) (lf 14967087265) (lf 3350935)) (node (lf 56628540203047) (lf 106115221553312) (lf 131407546245291) (lf 3375481)) (node (lf 11879686315) (lf 6375956551) (lf 64329148424243) (lf 2064508)))) (node (node (node (node (lf 2617434119) (lf 117660629778496) (lf 2617434119) (lf 2617434119)) (lf 131403384971431) (lf 1080978823225868432) (lf 68727597867093)) (node (lf 7674566190327676371080) (lf 1089973376486105234) (lf 12765570287405265141786) (lf 3490065)) (node (lf 120409073868939) (lf 9150418326558640242840) (lf 56631493189671) (lf 3490135)) (node (lf 3825541159) (lf 5436416071) (lf 139104396091627) (lf 95667175669776))) (node (node (node (lf 40133852274697) (lf 131956025983066) (lf 40133852274697) (lf 40133852274697)) (lf 35737416605713) (lf 133605361344659) (lf 1135043461982617780)) (node (lf 12013723795) (lf 31339772796967) (lf 68725718605853) (lf 3326247)) (node (lf 1318945) (lf 102816283967642) (lf 66528037642343) (lf 3457383)) (node (lf 32438747504683) (lf 6107521035) (lf 16175194343) (lf 105563317338136))) (node (node (node (lf 13624270987) (lf 136355683172466) (lf 13624270987) (lf 13624270987)) (lf 132503030833297) (lf 14832803989) (lf 14020102025498824900668)) (node (lf 47832446984211) (lf 1515577) (lf 139103053717661) (lf 3408183)) (node (lf 12953329809) (lf 1581121) (lf 132506789159081) (lf 3441009)) (node (lf 129204361715851) (lf 14027432139) (lf 132507192074417) (lf 138548935098396))) (node (node (lf 3154255887) (lf 11289668611578937106450) (lf 1761481) (lf 8658034801)) (node (lf 10268876937) (lf 66524279021593) (lf 1810641) (lf 3473729)) (node (lf 10847144912192706764806) (lf 1745101) (lf 131407411765419) (lf 3473785)) (node (lf 15906250925) (lf 1504253957957533710) (lf 1666395641519685682) (lf 136351119769646)))) (node (node (node (node (lf 10134560903) (lf 131954281152576) (lf 10134560903) (lf 10134560903)) (lf 1071953480082833550) (lf 63228026200147) (lf 139104933028083)) (node (lf 7674638256168252833928) (lf 7852171315) (lf 121510733373595) (lf 3490073)) (node (lf 981886983818403978) (lf 33539064487963) (lf 1612345298024710182) (lf 3440987)) (node (lf 7046897705) (lf 1646791) (lf 139104127639725) (lf 117657408552976))) (node (node (node (lf 900812294652502150) (lf 128658296356966) (lf 900812294652502150) (lf 900812294652502150)) (lf 62126769446929) (lf 1744981) (lf 13872528070710125199416)) (node (lf 14161436819) (lf 1396146674501828630) (lf 14832853205) (lf 3457325)) (node (lf 35736342700049) (lf 35738222026781) (lf 66527500754985) (lf 3342697)) (node (lf 58827831894059) (lf 129206375243915) (lf 16040911023) (lf 133051108442136))) (node (node (lf 15944059559947) (lf 132504104607889) (lf 1540282755446358086) (lf 139104597410012)) (node (lf 118209782161559) (lf 35737953558569) (lf 6376087639) (lf 3522871)) (node (lf 1482921) (lf 11806492703664571351088) (lf 1117024664621220008) (lf 3359091)) (node (lf 1053944578930204810) (lf 14832771277) (lf 1085498367919587536) (lf 1572928))) (node (node (lf 96216999387271) (lf 100617462112403) (lf 16711868569) (lf 3187075)) (node (lf 1269787) (lf 106115288719529) (lf 1859683) (lf 3227973)) (node (lf 100616656707719) (lf 6912811079) (lf 1071986469458493610) (lf 3375485)) (node (lf 26941189349415) (lf 5436448785) (lf 133605898215603) (lf 126456051843126))))) (node (node (node (node (node (lf 1204359) (lf 105565599039546) (lf 1204359) (lf 1204359)) (lf 1360113478899417102) (lf 16174948557) (lf 133605831098546)) (node (lf 44531361898509) (lf 102816619585683) (lf 2039961) (lf 3416479)) (node (lf 50031738707979) (lf 136901614297241) (lf 133606435250403) (lf 3457359)) (node (lf 127005338427527) (lf 127008023060679) (lf 62129722712141) (lf 3408255))) (node (node (node (lf 13355835527) (lf 126458199326806) (lf 13355835527) (lf 13355835527)) (lf 62125695688749) (lf 63228026183699) (lf 134706483601589)) (node (lf 5570256915) (lf 12148170901) (lf 999920078253867162) (lf 3178789)) (node (lf 121506840682651) (lf 1414163272302936090) (lf 1071984270166999238) (lf 3318163)) (node (lf 12416589993) (lf 1908937) (lf 139104127393965) (lf 133050571571216))) (node (node (node (lf 2885902347) (lf 131957099724906) (lf 2885902347) (lf 2885902347)) (lf 97318524493969) (lf 14832804051) (lf 16712114361)) (node (lf 99516339658901) (lf 100617327796375) (lf 139103053766861) (lf 3506479)) (node (lf 10805813401) (lf 68723570860061) (lf 136905372803303) (lf 3506539)) (node (lf 102816082665643) (lf 1679437) (lf 70926084153425) (lf 102265050841116))) (node (node (lf 95118293082253) (lf 63225610018867) (lf 14430134471) (lf 1056863)) (node (lf 963870386017198214) (lf 66524279136281) (lf 14967070935) (lf 3506491)) (node (lf 56628003282983) (lf 12953518256) (lf 1630362445917274154) (lf 3309941)) (node (lf 7315267629) (lf 15906480269) (lf 1990771) (lf 1966192)))) (node (node (node (node (lf 1543626759) (lf 131953878499386) (lf 1543626759) (lf 1543626759)) (lf 131403519221931) (lf 14027399313) (lf 68727329415253)) (node (lf 82209907429036952849072136) (lf 837769598330101906) (lf 12765570287955625001034) (lf 3547567)) (node (lf 120407060603019) (lf 136902151184553) (lf 1892455) (lf 3408215)) (node (lf 1035923583082487942) (lf 117661167575174) (lf 68727060930605) (lf 3539327))) (node (node (node (lf 7305658333200028598407) (lf 138552827412566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622097) (lf 133605361377491) (lf 1135043461982863540)) (node (lf 12013707411) (lf 16443154581) (lf 1810525) (lf 3309861)) (node (lf 990879889489084556) (lf 12550815914) (lf 1071984270166769830) (lf 3342691)) (node (lf 15637749897) (lf 6107537483) (lf 1135037413930401964) (lf 1245208))) (node (node (node (lf 13624254603) (lf 133057014022256) (lf 13624254603) (lf 13624254603)) (lf 132503030849681) (lf 2007253) (lf 68727329366109)) (node (lf 47830433718291) (lf 828762948696850582) (lf 16980353229) (lf 3309875)) (node (lf 106113677861009) (lf 68723570810909) (lf 136904835915945) (lf 3342701)) (node (lf 129204227498123) (lf 6241787981) (lf 13577380161132188794928) (lf 128653330300956))) (node (node (lf 918828892453707914) (lf 63225878470707) (lf 999917328870719638) (lf 8658067577)) (node (lf 10330428900450345598984) (lf 35737953443865) (lf 1827025) (lf 3375425)) (node (lf 56628003266567) (lf 178126521466952) (lf 130307900334251) (lf 3408249)) (node (lf 11611234445) (lf 5033746447) (lf 63228563054643) (lf 105564793733166)))) (node (node (node (node (lf 4764917767) (lf 119859653066816) (lf 4764917767) (lf 4764917767)) (lf 792729753094504590) (lf 1728595) (lf 68727597867061)) (node (lf 7674638247921714299016) (lf 1482805) (lf 122610379350227) (lf 3391763)) (node (lf 837755303000948874) (lf 9150449853405299277976) (lf 1612345848116297798) (lf 3539287)) (node (lf 7046766631) (lf 7047028807) (lf 132507057873101) (lf 100065222246416))) (node (node (node (lf 84122371432583) (lf 133055537627226) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446957) (lf 981902380739747986) (lf 2039929)) (node (lf 14161207443) (lf 31339772796951) (lf 68725718556701) (lf 3162411)) (node (lf 18143888220177) (lf 102816283967642) (lf 62129454243913) (lf 3506535)) (node (lf 58827026571307) (lf 7181262859) (lf 16175194287) (lf 119856968712216))) (node (node (node (lf 11476885643) (lf 138554706460786) (lf 11476885643) (lf 11476885643)) (lf 106114751733905) (lf 16443416725) (lf 14020102025498824769596)) (node (lf 47832446984199) (lf 35737953558581) (lf 139103053652125) (lf 3424567)) (node (lf 864779649611399312) (lf 35738222010417) (lf 136904835670185) (lf 3457393)) (node (lf 129205167022219) (lf 14832738507) (lf 132507057856721) (lf 1425454))) (node (node (lf 3154239499) (lf 11289920813158069854226) (lf 2040023) (lf 8658034753)) (node (lf 12416393365) (lf 106115288719541) (lf 1810593) (lf 3522881)) (node (lf 100617059377319) (lf 14228750536) (lf 1071986469458690250) (lf 3539321)) (node (lf 15906218125) (lf 1504253957554880526) (lf 1666395090623021106) (lf 102266795671606)))) (node (node (node (node (lf 11208302727) (lf 133053792796736) (lf 11208302727) (lf 11208302727)) (lf 1071952929991475342) (lf 63227623530515) (lf 136905641320661)) (node (lf 1204243) (lf 4094107701) (lf 122610245066955) (lf 3178785)) (node (lf 981886983751221386) (lf 33539064422427) (lf 128108608643239) (lf 3473755)) (node (lf 11879653543) (lf 15638012103) (lf 130307900154029) (lf 119856431841296))) (node (node (node (lf 900812294652559497) (lf 131956831289446) (lf 900812294652559497) (lf 900812294652559497)) (lf 106114751783085) (lf 6241820755) (lf 1693423836756607032)) (node (lf 15944596496403) (lf 1396146674501730326) (lf 14832853197) (lf 3359023)) (node (lf 1297054836503805968) (lf 68723839311931) (lf 66528037642313) (lf 3359083)) (node (lf 58827026554891) (lf 129207314768011) (lf 1080995317913796782) (lf 136349643374616))) (node (node (lf 24740957921293) (lf 8855301943827497320616) (lf 1540282755446358038) (lf 16980541676)) (node (lf 118209782145171) (lf 35737953558553) (lf 778331) (lf 3359035)) (node (lf 1482925) (lf 11806492703664571351072) (lf 1925227) (lf 3391859)) (node (lf 1417261) (lf 15906513101) (lf 1085498367919587504) (lf 1753174))) (node (node (lf 79174434898054) (lf 133602945179827) (lf 2040021) (lf 3285391)) (node (lf 32437539397651) (lf 106115288719513) (lf 63229100089443) (lf 3293509)) (node (lf 127005875314855) (lf 6912925767) (lf 1062978719843958954) (lf 3391869)) (node (lf 26941189349391) (lf 7583965257) (lf 134156727894226) (lf 128655075131446))))) (node (node (node (node (node (lf 1204363) (lf 119859250413626) (lf 1204363) (lf 1204363)) (lf 1360113478899384334) (lf 14027432081) (lf 2007157)) (node (lf 44532435656719) (lf 133603213631667) (lf 1117010369560772760) (lf 3449251)) (node (lf 102814874558611) (lf 106115288703129) (lf 15705358563) (lf 3490127)) (node (lf 127005875298439) (lf 127007083520135) (lf 62129722712109) (lf 3441023))) (node (node (node (lf 11208417415) (lf 128657222615126) (lf 11208417415) (lf 11208417415)) (lf 35737416622121) (lf 120410953392339) (lf 139104933028053)) (node (lf 5570453523) (lf 16443154611) (lf 999920078253801626) (lf 3195173)) (node (lf 720662262378037388) (lf 1414162721943142426) (lf 1071984270166999206) (lf 3514795)) (node (lf 15637815465) (lf 1646729) (lf 1135039063399416012) (lf 136349106503696))) (node (node (node (lf 5033517067) (lf 133056611369066) (lf 5033517067) (lf 5033517067)) (lf 132503030849705) (lf 16443416787) (lf 16712016057)) (node (lf 954862087250813074) (lf 828762948696850582) (lf 139103053766813) (lf 3522863)) (node (lf 106113677893777) (lf 68723839311925) (lf 132506789404873) (lf 3539307)) (node (lf 129204361732267) (lf 5436448843) (lf 70926084153393) (lf 105563585773596))) (node (node (lf 112710479126669) (lf 63225878454323) (lf 14430134423) (lf 25636634718)) (node (lf 1253401) (lf 35737953542169) (lf 1827037) (lf 3522875)) (node (lf 56628540153895) (lf 12953518240) (lf 1630361895557480490) (lf 3342709)) (node (lf 7315365933) (lf 8707854109071898132620) (lf 64329148555347) (lf 1982578)))) (node (node (node (node (lf 2617368583) (lf 136351925076026) (lf 2617368583) (lf 2617368583)) (lf 131403519221927) (lf 132505178546321) (lf 68727329415221)) (node (lf 97316510998665) (lf 1089973376620331187) (lf 12765570287955625000986) (lf 3383707)) (node (lf 120409073885339) (lf 136902151184537) (lf 57731273482279) (lf 3424599)) (node (lf 1035927981128999046) (lf 126457260597382) (lf 13429788191944845393964) (lf 85771570872336))) (node (node (node (lf 13745036271623) (lf 126458467762266) (lf 13745036271623) (lf 13745036271623)) (lf 62126769446959) (lf 120410953375891) (lf 1117027414004367540)) (node (lf 14161191059) (lf 1098979476296319124) (lf 68725718605909) (lf 3326245)) (node (lf 990878240020267148) (lf 12550815898) (lf 1071983720075411622) (lf 3359079)) (node (lf 8560118009301034123400) (lf 7181279307) (lf 1135039063399170220) (lf 100065759117336))) (node (node (node (lf 10403045515) (lf 136355548954736) (lf 10403045515) (lf 10403045515)) (lf 106114751766673) (lf 1745045) (lf 68727329366077)) (node (lf 47830433718279) (lf 101167352037526) (lf 14832738461) (lf 3391797)) (node (lf 10805780625) (lf 68723570745373) (lf 128108608430249) (lf 3285391)) (node (lf 102816082649227) (lf 7315529805) (lf 13577380161131920359472) (lf 131951865233436))) (node (node (lf 1171471) (lf 63225610002451) (lf 1761493) (lf 8658067569)) (node (lf 10268893333) (lf 66524816023593) (lf 1826977) (lf 3408193)) (node (lf 56628540137479) (lf 1679561) (lf 130307900137643) (lf 3424633)) (node (lf 15906218155) (lf 1504253957957566534) (lf 1666395641519816786) (lf 128654538260526)))) (node (node (node (node (lf 79187223900077411688054791) (lf 126456722931776) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1071953480082866342) (lf 50033618231379) (lf 13724918087124272185396)) (node (lf 7674638256168252850316) (lf 3825639475) (lf 121510733439179) (lf 3375385)) (node (lf 981870491076804746) (lf 1531963) (lf 1612345848116297766) (lf 3359067)) (node (lf 3825606697) (lf 7047094345) (lf 132507057873069) (lf 102264245534736))) (node (node (node (lf 92919001391241) (lf 136354072559706) (lf 92919001391241) (lf 92919001391241)) (lf 35737416572945) (lf 1089988771796639890) (lf 66528306077753)) (node (lf 12013756563) (lf 30239992635415) (lf 68725718491165) (lf 3244331)) (node (lf 35736342732825) (lf 35738222026805) (lf 62129454243881) (lf 3539303)) (node (lf 58827831877675) (lf 129207314784459) (lf 16040943847) (lf 128653061865496))) (node (node (node (lf 13624369291) (lf 138555109113976) (lf 13624369291) (lf 13624369291)) (lf 132504104607913) (lf 1761367) (lf 14020102025498287898684)) (node (lf 100615582834835) (lf 31339772813337) (lf 9298154428528259072156) (lf 3473719)) (node (lf 160532187676712) (lf 35738222010401) (lf 1080992019110232232) (lf 3482023)) (node (lf 837765199746654346) (lf 15906480331) (lf 132507057856689) (lf 1490998))) (node (node (lf 3154239495) (lf 11289920815357093109778) (lf 1761433) (lf 8657969217)) (node (lf 12416393353) (lf 101717107974297) (lf 14832771233) (lf 3547567)) (node (lf 96218610196615) (lf 1630279) (lf 1071986469458690218) (lf 3187075)) (node (lf 1062946280693907596) (lf 1712209) (lf 134706483716275) (lf 105565330604086)))) (node (node (node (node (lf 13355786375) (lf 136352327729216) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 63228026216531) (lf 136905641320629)) (node (lf 3422740499) (lf 7852204085) (lf 122610245066907) (lf 3244321)) (node (lf 1286173) (lf 32439015923739) (lf 128108608413863) (lf 3490139)) (node (lf 12416524455) (lf 1712329) (lf 139104396091597) (lf 126453501706256))) (node (node (node (lf 1812062219) (lf 133056342933606) (lf 1812062219) (lf 1812062219)) (lf 97318524526737) (lf 7852433491) (lf 1693423836756508728)) (node (lf 29139004497941) (lf 1396146124410372118) (lf 16980353243) (lf 3408175)) (node (lf 1297071879269613592) (lf 33539064504349) (lf 66528037642281) (lf 3391851)) (node (lf 58827831861259) (lf 119860459298954) (lf 1974385) (lf 138548666662936))) (node (node (lf 42333143965709) (lf 8855234388183685070992) (lf 1540282755446259734) (lf 16980541660)) (node (lf 118209782145159) (lf 66524816023607) (lf 778327) (lf 3391803)) (node (lf 12081004712) (lf 11806492703664571285536) (lf 59930564976683) (lf 3424627)) (node (lf 3288703019) (lf 14027432077) (lf 1085498367919390896) (lf 1785946))) (node (node (lf 95667176464522) (lf 102816485367955) (lf 1745049) (lf 3293443)) (node (lf 50029725442059) (lf 136902151184567) (lf 194620672491619) (lf 3342661)) (node (lf 127004935774343) (lf 5839052807) (lf 1071985919098699946) (lf 3416479)) (node (lf 26941189316623) (lf 7583965201) (lf 134156727894194) (lf 131953610063926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fb6118823b0fd9 0x1fb43c9822f0f31 0x1fb61cf83748f27 0x1b02397c7830e5d) (w 0x1e0c37648598ee2 0x1bd634686f490b7 0x1dba42ec0fb065d 0x2186378885f8ee2)) (q (w 0x1dbe3b787710ea5 0x1af2431c5050a49 0x21963b586bd8f06 0x199a433c5330c71) (w 0x1e02347c68f0f02 0x1e0c36e48698f06 0x1cce34487328dbb 0x67c165486b8a36))) (q (q (w 0x21a43b5486d85a2 0x156a437c66710d3 0xf4c3f648718346 0x21d63c1875090e7) (w 0x21de33385cf0f02 0x163c35487690e95 0x1a4e393869290f3 0x80a43dc1d10439)) (q (w 0x6c4198487d82d6 0x3640c082ce90ff 0x220e35e87509103 0xd82442c2870659) (w 0x1e2c3334887845e 0x199c346878c9113 0x1f540e887d89117 0x223e0dd8204911b)))) (q (q (q (w 0x22448c7d50fb2 0x1ddc36448938516 0x55c13a86a50d93 0x225616f82b884eb) (w 0x18ca44bc33d06b5 0xd0432948998556 0x172a44dc66d0c2a 0xea115c22b0a7e)) (q (w 0x1dbc2e5489d803a 0x14c2bd489f8c7e 0x71c12085970432 0x228e151828c9143) (w 0x176a452c1ef0cb9 0x110c43948a78b26 0x138425384a509f2 0x22ae30d86009153))) (q (q (w 0x1c12456c30702bd 0xfcc3c487058eae 0x95c1b548af8cce 0x1c1e39387069163) (w 0x1a1c36a48b38d8a 0x1df43bf86ee916b 0x42408680088ddf 0x41c0858008916f)) (q (w 0x1c5e3c187169173 0x1b7a372c68b0dc9 0x1b9438f48bb8efe 0x22e445b88068dcb) (w 0x1c5e38b877a916f 0xdb445ec6830dfd 0x1e1c33348bf8d5e 0x222e44586da8f0f))))) (q (q (q (q (w 0x230626684c906e9 0x230e33081f306d1 0x85a462c30b1159 0x137c41148c78306) (w 0x1a2436148c989ba 0x233637982071197 0x46608d80070231 0x1b4208dc4df0fb9)) (q (w 0x218431e46d18f06 0xaf436886ec919f 0x1a2e34586d891a3 0x1c2a469c7710e1d) (w 0x23563b5870b8f06 0x199c36187570f11 0x1b1a46bc2070d87 0x234c38146c78d1a))) (q (q (w 0x236e11e836891b3 0xdd246ec18305a1 0x1dfc3be48df898a 0x238e121815e91c3) (w 0x1b2a472c23d02bd 0x19f635582770cfa 0x1a0e0ab86830d5d 0x19aa357c04f0439)) (q (w 0x90c47246cb89c6 0xd940f5832c91cb 0xcbc02a832c91cf 0x23ae0e7800891d3) (w 0x15ea476c1d1042d 0x92c1b248ef83a2 0x21e643c815691e3 0x15da479c61b0bfd)))) (q (q (q (w 0x1e0c38048f58a0a 0x23e620588c091ef 0x1c3438cc77f0e31 0x19c4336881e91f7) (w 0x23fe33a87e891fb 0x19d441549018fb6 0x24162cf85de9207 0x1c42483c41f0fbd)) (q (w 0x242e28c89098e66 0xda236ac8590da9 0x5441b3485984a2 0x1f72487c2fd121b) (w 0x1b04343870f08be 0x60c2dd852c8e1f 0x244e0c1821c9223 0x245641f841f105d))) (q (q (w 0x245e19e833b0fa5 0x199c1af885b0f01 0x146242dc34b0f03 0x1abc19849198a66) (w 0x1f8a357c669039e 0x24763f3891b89fa 0x156248fc1cf0431 0x24862ef85dd0742)) (q (w 0xcb23c5c7270f15 0xa14165492384f2 0xe942f0492581ae 0x1a243aa4927873e) (w 0x24ae1ee85ae9253 0x1dac39ec7830e79 0xd140dd8324925b 0x5640ae8312925f)))))) (q (q (q (q (q (w 0x24ce11683609263 0x199411688cd06c1 0x24d644185ca919b 0x1d6a3afc7710ebd) (w 0xf742d6475b8f06 0x6ac3c1c5e10bba 0x1bbe377835c926f 0x57a49cc2a3065d)) (q (w 0x1b5415c493b83d6 0x1b54104493d8412 0x24fe3bb86788dab 0x25060ab80010d4a) (w 0x1fa24a1c1b5037a 0x1dfc3ae49458c12 0x251e3ad876a8ebb 0x252642482df1031))) (q (q (w 0x24a2c9450fd5 0x17ca33cc67b0cf2 0x7ac0ed467b8c12 0x25363bf86be9297) (w 0x253e16e82df0f79 0x1fca4a8c25706c9 0x1eb23f9c80f0376 0x9b4193495385ca)) (q (w 0x1a3634686e692ab 0x1dea373c16b0a35 0x15c2bf49578dba 0x14c2bf495980aa) (w 0xb7c1b0495b80a2 0x257e299863e92bb 0x1c024b0c5930aed 0x1a24379470190ea)))) (q (q (q (w 0x181c32f46898eaa 0x258e16f87da90eb 0x237a4b2c8650c7d 0x113431748df8986) (w 0x25a6153865e92cf 0x12924b5c4990661 0x1d5c3a1496d8222 0x25be0ce82188e87)) (q (w 0x15924b8c26d0645 0x1dfc39f49738376 0x10da369c6d312eb 0xbec1b24977888e) (w 0x25ee2ec85aa92f3 0x19824bec4fd0acd 0x1a34190497f8b02 0x260e2a385da9303))) (q (q (w 0x1cfa441c8830409 0x5ac15c494d929a 0x261e2288660930b 0x1e8a4c4c3a70135) (w 0x8bc3f8c7f1045a 0x1e4c3f8498b83f2 0x257e332895e8fe3 0x207a4c6c5830cad)) (q (w 0xfac28d498f85ca 0x1a1c39f87310ace 0x82435f86c10d0a 0x12aa342c4fd0376) (w 0x160c2e64687885a 0x1cc63b887308e7f 0xdd23b8c935040d 0xd143e34935897a))))) (q (q (q (q (w 0x9c015846c9323 0x265622583749327 0x176c2ef81a70ab1 0x26662268374932f) (w 0x266e237847306e9 0x18f24cec48106e9 0x56418a499f928e 0x18f44a385f29343)) (q (w 0x12ec49a49a38c12 0x205c27e8818926b 0xc461518310934b 0x172a4d3c7430ac9) (w 0x232c10249a98a1e 0xb2c0cf818c9357 0x17324d7c2d1135b 0x24fc37c49b18ea2))) (q (q (w 0xbc37cc36d0002 0x3b406080bd0066 0x141a019c13501d6 0x2502060c5bb0b72) (w 0xc4a075c26304d6 0x3b61b48367034a 0xb4249fc40b06e9 0xdcc24349b3850e)) (q (w 0xa1c19a49b586de 0x26e617d8366936f 0x13e245fc8bf02ad 0x113432d49bb873e) (w 0x26fe1cd838c937b 0x12944e0c4510bf9 0x12fc32f49c38856 0x19f633e8156938b)))) (q (q (q (w 0x2247ac5b711e9 0x12924e3c0dd01be 0x18124e4c4ab07aa 0x9ec16549cb850e) (w 0x54c20384f884f7 0x199c434863c939b 0x1e124e7c60910d3 0x199c24689d18e32)) (q (w 0xeb41d986f893a7 0x128c02b83c093ab 0xd2c1ae49d7894a 0x17e431749d98ce2) (w 0x233c1ae49db854e 0xf842d648cf8cea 0x159c18f85f493bb 0x277e12b85dc863f))) (q (q (w 0x17824f0c5830ac1 0x50c1b349e38a8a 0x108420b86f893cb 0x1e263c4866693cf) (w 0x11fc1ba49e98eae 0x14c42f049eb8906 0xd8431f89ed843e 0x11f44ce49ef85e2)) (q (w 0x24fe202893e933b 0x17842ed81f313b9 0xdd41ee857893e3 0xcb22bcc39f10e6) (w 0x6401d49f3854e 0x8724fac09b012e 0x16642ba496f92de 0x27e614385fe93ef))))))) (q (q (q (q (q (q (w 0x27ee0af859b0c65 0x1c4a445c88b0575 0x165c0af468b8d16 0x27fe186815e93fb) (w 0x5f4500c5490a4d 0x28160ce818c9407 0x1dfc503c7850ccd 0x1c4a505c77d1413)) (q (w 0x75a3c5c6670f16 0xc041674a0d83de 0x1dfc3c24a0f82f6 0x282c328477d8efa) (w 0x1bfe37f836c8f0b 0xdaa508c17b02bd 0x1dec3294a138352 0x285e1b983be942b))) (q (q (w 0x57c2d7817f1401 0x1c4e393871282ff 0x1df6333877d0cad 0x75a500c1d51125) (w 0x1a343c64a19800e 0x1b6a50dc667064e 0xb9444546db8dee 0xd143be4a1d81a2)) (q (w 0x287e1a283228efb 0x28860158029059d 0x17243aac9e90ea9 0x288e437886693d3) (w 0xb2c512c0270319 0x56c5124a278592 0x116a512c2c90596 0x21bc31f4a2986fa)))) (q (q (q (w 0x19aa515c2e510df 0x14cc28a4a2d8b62 0x28c60d282ce945f 0xb2a519c2fb0591) (w 0xeac2bf4a35816a 0x28e60be8526946f 0x9f42ff4a3b8a9a 0x16dc3354a3d8c3e)) (q (w 0x1bee37d836c947f 0x2906293802b0719 0x21c42974a438a4a 0x282436f48718a4a) (w 0x196a504c3250dbf 0x12f42514a458c36 0x68c2ab4a47876e 0x187c13e86009493))) (q (q (w 0x1bf637e836c9497 0x18ca526c4fb0bf9 0x293e2fe8605054e 0xdb61b688bd0d65) (w 0x1c7a359c4ef06cd 0x16c44cb471f8e4e 0x15d402c83be917b 0x1b7c1914a518aee)) (q (w 0x1884264865a8dbf 0x199c4e8848e94a7 0x295622584f893a3 0xfba52bc8c10cb5) (w 0x13843354a5986fa 0x11d43208a4294b7 0x297e298863894bb 0x176a530c0b30011))))) (q (q (q (q (w 0xb741b04a638a8a 0xb2c01382c894cb 0x22760d0889c94cf 0x1fc2343c4e50d0d) (w 0x19cc43347f186a6 0x283e06c8a0e90cf 0x8aa450c5b51141 0x19c442d422b8ce6)) (q (w 0x19fe33f800090b7 0x5a000c6810001 0x1a5405440178d22 0x1a0635281568153) (w 0x55a348c6a702ad 0x1aac0ab46958d52 0x55e35681568d4b 0xa820f4c6bb03d1))) (q (q (w 0x1e3433342a18d9e 0x2a63bf80a88ccf 0x7a2150c77f0541 0x1c9c34d41e98eae) (w 0x5e37b80168d37 0x1ac2353c7770e51 0x1ddc35a46a98eee 0x1a463bc86908d57)) (q (w 0x1bea34ac7690d29 0x1d3c35246ad8ed2 0x1a8639286a08d4b 0x1bf233fc7250cfd) (w 0x1bac35146b18e4a 0x637580008d47 0x25ea35ac44713b5 0x19c444b46bb87ba)))) (q (q (q (w 0x1bae48485148d9f 0x10d237bc1870519 0x1bee05d80090712 0x178237ec3b114b1) (w 0x16b40f981590ab2 0x1c9e0808a1e8e4b 0x632394c3550c75 0xec4249474f803a)) (q (w 0x1da619d835c8eaf 0x274a3bbc719140d 0xf842ef47798762 0x10d405d85fe8eff) (w 0x14e429d88be8f1b 0x242602a81d8912f 0x25ee00280b5135d 0x1bb24e9c0b9065d))) (q (q (w 0x1d542e649db8d1e 0x296612b815e943f 0x235631e88d508b9 0x265a534c25114b1) (w 0x11144e04a6b8b3e 0x17fc22386049383 0x29be2d9866a94db 0x176c2f081f30b59)) (q (w 0x29ce1a4868294e3 0x40432b87170921 0x1be238bc3450966 0x293253ac37f06f2) (w 0x2d421a4a4d882a 0x29e60c382ce94ef 0x13e253dc0010e59 0x133c2038a7d8292)))))) (q (q (q (q (q (w 0x2a064ed836094ff 0xd84430c8610c7d 0x2a16128815e9507 0x1732543c4150c01) (w 0x6dc45f4a8987fe 0x192428e82c89517 0x287e2c18a1e951b 0xcba547c19d0591)) (q (w 0xf4c2514a91850e 0x2a561c4846c9527 0xda254bc42b13ad 0x282c32a4a99843e) (w 0x2a7637a835c9537 0xd9a46ac0d111a9 0xc244ff4a9f85a6 0x2a864ed835c93ff))) (q (q (w 0x195439385eb091d 0x2a962c085749547 0x15fc553c1ef0b5d 0x2aae01180089553) (w 0x1c4246ac2e511a9 0x13f422d85610e86 0x2ab620f83b106fa 0x13f4433892d13c1)) (q (w 0x16c452d492d8c12 0x16342c588be955f 0x22be1be88ae8b1b 0x2a8a558c6270cbd) (w 0x173a551c4b30202 0x25ea344c3610d12 0x984197497b8176 0x1c6a55ac0fb1567)))) (q (q (q (w 0x2ac0634ab78ebe 0x11b255cc131025a 0x13541ba4abb804a 0x1a0c3a64abd89a6) (w 0x26f622589bc957f 0x2b0612c825302bd 0xda2561c5830ca1 0xdbc5284ac584b6)) (q (w 0x177c1d085dc958f 0x2b2e1f485149593 0x293a431c5b710c5 0x341fa4acd8a0a) (w 0x15d2567c37f08be 0x2b4e2db8ad18a0a 0x2b5631084290bf9 0xfba56bc6230bfd))) (q (q (w 0xf0256cc3cd0792 0xad41394adb87ae 0x2b7612a815e856b 0x2b7e2ca83b70ae9) (w 0xdaa570c4e50cd5 0xf640494ae384b6 0x229e2d888a695cb 0x1582573c0df1529)) (q (w 0x1cea1e4c3d10792 0x27045274ae98d06 0x2b0e3048ac295d7 0x2bb608983bd094d) (w 0x149a0d7c037035d 0x2892577c52f073a 0x2942512c6331132 0x2bc62828ad107aa))))) (q (q (q (q (w 0x2bce1cf83a5114d 0x75457ac10b0661 0x2be6376836095ef 0x2bee25380b9086d) (w 0xdcc25e83b7148e 0x24fc27c4afd89c2 0x8e417786ce95ff 0x2c0e19e87809603)) (q (w 0x2c161df80070869 0x24224e9c0bb13a5 0xd6a583c32f03d6 0x184c2c682ef0472) (w 0x2c2632b86550c2a 0x2c2e271846f15fd 0xdbc2d9854714e1 0x2c3e1ee8660961b))) (q (q (w 0x129a588c59f0cc1 0x1c05c8b138782 0x142258ac9d7086e 0x16c44538a510a8e) (w 0xa1c16448a78b26 0x15fc1f08aa6962f 0x1adc0e04aa78aea 0xbfc1b241c18d2a)) (q (w 0x149401581888d2b 0xa8c14946b78a4e 0xdd258cc2d1059e 0x290a238c47908e2) (w 0xdaa58dc5250736 0xf6c3f64b1d861e 0x16542ed4b1f8896 0x2c8e0d2815e9643)))) (q (q (q (w 0x198257dcafb0945 0x16641ba4b258b36 0x2ca619e835c964f 0xd7a595c1090949) (w 0xbe43244b2d867a 0xedc4fb4b2f8c52 0x2cc6314865e93ef 0xa42599c5990cc1)) (q (w 0x2cd61968331016e 0x17ba59bc5b70a11 0x2a9259cc7870ebe 0xc0c0af4aa58756) (w 0x2cf6314815e9677 0x2c82514c41f1451 0x1e2c5144b21927e 0x1bbe37786548f17))) (q (q (w 0x2cfe14381cb0659 0x178a5a0c4330c09 0x2d162d18b4384a6 0x19aa586c39f1619) (w 0x160432e4b478b7a 0xf841eb84a29693 0x2d362628a449697 0x11c253cc0d914f1)) (q (w 0x2d3e21684e51696 0x2d4630f82810c01 0x2d325a9c7330a29 0x2425a6c471169e) (w 0x186c32e4b4f80ca 0x2d5e2d0865c96ab 0x29161ba859f1489 0x289a3c6c78d0bf9)))))))) (q (q (q (q (q (q (q (w 0x1a9c3404b59850e 0xd145514b5b8a06 0x2d760d385569547 0x177a5afc59b0cb9) (w 0xdd25b0c59704a6 0x9942f84ab19562 0x2ccc1ba4b638c1e 0x2d9e304865496cb)) (q (w 0x1a0a45bc8b70949 0x145a5b4c2350472 0x9d25b5c53b02ce 0xbfc1b34b6d852e) (w 0x1ac43b2861696df 0x10a430e85fc8ecb 0x2bcc4de837496e3 0xf5c3924b738b26))) (q (q (w 0x15244ef4725932e 0x2dd6310865e93bf 0x21c2595c4331655 0x1d825bbc525074a) (w 0x16840af47618e26 0x2dee1b985aa96f3 0x116a5bec41f08b9 0x18244674b7f883e)) (q (w 0x2e06449832e919f 0x2d92372c6e50649 0x9841644b839182 0x2e1e4ff8648970b) (w 0x13e45c4c4811181 0x2e362cc865a9717 0x19725c7c6230cbd 0x1c1c3a24b918c46)))) (q (q (q (w 0x2e4e36d82bc8e8b 0x2e561ba83e10bb5 0x176a5cbc2710cf1 0x2e662cf865b0c82) (w 0xd925cdc1f30cb9 0x11343184b9d843e 0x22fa5d0c649173f 0x69c2ad4ba3869e)) (q (w 0x184c2c64ba5874a 0x4042474ba78c2a 0x2eae28288709753 0x2d601380b50011) (w 0x2eb634086ab0385 0x20025d7c1cf0661 0xd2c4014bb185e2 0x2ed61a286569767))) (q (q (w 0x16325dbc3b10921 0x17325dcc53d0a7e 0xd1c1ae458b8b16 0xa7c32a4bbb85d2) (w 0x1a025dec34706ba 0xdd25dfc221044e 0xd725e0c4cf0996 0x2412173c33705ce)) (q (w 0x89c0ab49058812 0x2ecc3e14bc38442 0xcc25d9c4cf099a 0x110c2fe4bc5821e) (w 0x1ec10d4bc7889a 0x2f2e27d85249793 0x8625e6c1d10661 0x17660e888ef0bb2))))) (q (q (q (q (w 0x8625e7c505178d 0x110c21a4bd18482 0x86c4a5821c97a7 0x129c05c84a29297) (w 0x11f4590899c97ab 0x2f660bc852697af 0x159a53bc44314ed 0xa041964bdb8762)) (q (w 0x15dc1eb83be97bb 0xc2c1b54bdf8afe 0xc1c1b34be184aa 0x2f96127836897c7) (w 0x4aa5f3c28b065d 0x14cc5414be9820e 0x2ac0984a83845e 0x68c0c74beb825a))) (q (q (w 0x2b442828aa897db 0x2fbe1d283749553 0x2fc6140861f0bfd 0x85a526ca4d13c1) (w 0x2dc1964bf382f2 0x8c41024bf58662 0x2fe6080892e97ef 0xa425fdc3450f81)) (q (w 0x9044904bfd854e 0x251c2f74bff82b2 0x1b1c102494790ce 0x1cfc0dd88829803) (w 0xdd422584a49107 0x301626c866a9807 0xa32468c8d106c1 0x301e30285fd054e)))) (q (q (q (w 0xe3a604c5890ca5 0x302e236838f8736 0x10b43024c0d885e 0x17f41538604981f) (w 0x7844a04c11885a 0x304414686049827 0x27246014c15885a 0x305e0c182ce9807)) (q (w 0x622468c2dd11a1 0x626292852f0346 0x28362bf8a0d0ae9 0x81460cc94d0ac9) (w 0x67c14982ca9837 0x307658c818d02b6 0x5960b681651281 0x1e5a0b6c4fd0bdd))) (q (q (w 0x9b42f94c1f8462 0x308e2c0857a9843 0x17ca355c6ab0d01 0x1b1c1014c258eba) (w 0x30a613682b8984f 0xd92532c22f14c9 0x7ec1904c2b84a2 0x30be2d88a0c985b)) (q (w 0xe3e2368025071d 0x30c601180250a5d 0x300e23683851805 0x308a619c22d1659) (w 0x7cc2d54c238362 0xc840b08b84986b 0x2e16363868d0406 0xc8261bc5450a4d)))))) (q (q (q (q (q (w 0xca1a0c2630682 0x1694330469b8d36 0x30ee27e88309873 0x17602d805d1281) (w 0x192261ec4fd0be1 0x19725f7c8a317de 0x25ac32f4c3f8b32 0x19ac24a865e92d7)) (q (w 0x228c32e896b0ad6 0x11c41d2878d0c92 0x17f405d8c3f06ea 0x25ae5e3861b0bfe) (w 0x31062bb83d70afd 0xedc33584630f19 0x15ce5e385fd0ae6 0x1e32621c0730f21))) (q (q (w 0x19ac622c46309c2 0x1e32623c5fd178e 0x11d408d4c4988ea 0x313611787da9897) (w 0x129a627c37d07e5 0x11d43c68c51897a 0x314e5e383a506ea 0x82262ac3ff0b9d)) (q (w 0x19a46294c578d86 0xdd41948573188e 0x155c0ad828d178e 0x17fc2fe80bb074a) (w 0x235e0b588d68ae7 0x56c623c3310519 0xe942ff80bb0aae 0x2f1c6244c538bfa)))) (q (q (q (w 0x299633b8a6498b3 0x19dc117816b11a1 0x1f6c3f087ad01a2 0x23463f287d70fba) (w 0x316421687d5090a 0x316e62085b90bfa 0x316a62ec49909f1 0x69c2b9864706ca)) (q (w 0xe945e383750aae 0x4cc62e8c5898b7 0x3104629866918b6 0x2f1c1d283750ae6) (w 0xedc62845738bfa 0xc344684c5189c2 0x4cc2be859d02be 0xedc62884f90652))) (q (q (w 0x16e43ea899d126a 0x120427084850cd6 0x15cc32488a30546 0x17f421685ff0176) (w 0x228e4c287d48ae7 0x15ce5e385731891 0x2f1c2fe8c45147d 0xa340ae81d691a3)) (q (w 0x129c2be80550652 0x13cc4ce887307ba 0x2f1c2ff85fd0176 0x15cc276866b0b72) (w 0x15ce5e38c4911a2 0x155449381a50c91 0x2fc40e5815f06ea 0x2b7c24e8bef0afe))))) (q (q (q (q (w 0x28b42d884630f1a 0x17f405d8bc70ae6 0x165c2bb44638bfe 0xe340c445558b62) (w 0x1f022b9c3bf0006 0x23463f587db13b2 0x199a4c2c37d0fb9 0x2fbe19e89819302)) (q (w 0x198235cc67f0d71 0x63a622c581095a 0x312610c82150b76 0x86410b804f1555) (w 0x314e1988bf51557 0x316e0af8c59838a 0x10e262ec37d0fc1 0x18ba62fc499088a))) (q (q (w 0x1984630c65d08a2 0x31961ff879098c7 0x2aaa633c1c502bd 0xb42634c5b50482) (w 0x2ffa635c18101b2 0x29b444c4bff8b6a 0x16d410b4c6d8bfe 0x1604280856098df)) (q (w 0x31ce05d84aa98e3 0x14ba63acaef0719 0xdf44094c778a0a 0x2e43004c79902e) (w 0x6940cf821698f7 0x166c6308b2498fb 0x31fe1bb852e98c3 0xf02640c4450869)))) (q (q (q (w 0x18ba641c4ab1392 0x16d42d54987930e 0x197c32e81d907c2 0x71c4a54c85914a) (w 0x16845ff4c87843a 0x71c2cd85769913 0x16e43354c8b8b72 0x323e151832c991b)) (q (w 0x1972316c9870c59 0xe942ac49878b4a 0x324e49f85e09923 0x140264ac5930bb9) (w 0x32663418c978e5a 0xfc264dc3b107dd 0xf7c0984c9d8762 0xb4264fc4cf09f2))) (q (q (w 0x16e45ef4ca18302 0x32962db852c9947 0x1972653c609108d 0x16cc2834ca98ba2) (w 0xf7c0364cab8b62 0x16aa1efc0910132 0x19740e88cad87c2 0xaac6478caf8cbe)) (q (w 0x32ce0cf821a9963 0x21ea651c1d11945 0x323c1b3487b8b72 0x2a1e3038a86996b) (w 0x32de1b7837109ad 0xc341b54cb99376 0x32f629387e09977 0x1f8a63dcc7b17cd))))))) (q (q (q (q (q (q (w 0x32b432f4cbf8b06 0x32c41b34cad8cba 0x138427184349963 0x30c40c2821a9983) (w 0x33160bb8bc89987 0x7140e7800902be 0x1ec03c8008998f 0x331e66382191993)) (q (w 0x5dc665c07b0429 0x10341ba4177848a 0x9c10d4407880e 0x333e3348ccd8042) (w 0x2982668c1ef02bd 0x334e16782c9199e 0x3356123824102bd 0x335e0f985b918b1))) (q (q (w 0x292266cc1c70aa9 0x2e7c524c649074a 0x2f2e1bb8bca99b7 0x19a40f781f3042d) (w 0x86c02881da99bb 0x67c0ac8c7d19bf 0x14cc2e54ce1834a 0xad2672c22f19c7)) (q (w 0x198215ac297013e 0x16cc4c14ce78b26 0x33a646086609307 0x33ae2a285b30bb9) (w 0x452676c4e113ad 0x102c6744cef80ae 0x16cc2ac4cf18b42 0xd92679c5df0bc6)))) (q (q (q (w 0x2c444ce4cf5861a 0x164c32e4cf79712 0x33ee1d887de99f3 0xdd267ec91d0fc1) (w 0x160c4f44cff881e 0x11c45e949e98cde 0x34061d2855a88e3 0x158a681c6470356)) (q (w 0xe6c4314d058376 0x11dc3d64d07874a 0x1f5c43482e51a13 0xeec26e80090512) (w 0x16644fb8ad10fbe 0x2f3c3f48a4f0ce6 0x16dc30285fd0c0e 0x4bc3e04d0b8a0a))) (q (q (w 0xa340038c2e9a1b 0x1524293817d02f2 0x2aa40f78a0102be 0x14142db8ad30afe) (w 0x1c5c0fa8d0c985f 0x343e3f585810b5e 0x342e2448d0b077d 0x1f7c601c4e51805)) (q (w 0x15241c687e51a16 0x75c0bc852715de 0x16428285b702be 0x19841b98a4e9a17) (w 0xe346018af1077e 0x5640e386b7073a 0xa2405b80b31a16 0x16dc00280bb0506))))) (q (q (q (q (w 0x342e02c856f0a0a 0x293a688c1ab059d 0xefc1b986fb0cc2 0x1642b786fb95e2) (w 0x2fea689c5b70a0a 0x22ec07d8321025e 0x57c0f68a071436 0xa343f5866d1a22)) (q (w 0x17f431284550c42 0xedc1ba89c10856 0xa4521811b1a26 0x241c483870056) (w 0x14142db87d91a16 0x98402c81b10fd2 0xdd427089c29a17 0xe1c37d8505076e))) (q (q (w 0x16dc68588930652 0x1bee02c856f0a0a 0x270e1c680050869 0x342e1c484310011) (w 0x344e1ba83b71385 0xe1c52884330011 0x29b46858d1306de 0x15bc02c86fb0c0a)) (q (w 0x2237dc5050b6e 0x2c1468ac433077a 0x345e4598206960b 0x311e0038057188d) (w 0x2dc68cc4e10949 0x5f462383bf0012 0xa9c2cd865902be 0x2c142fe8605149e)))) (q (q (q (w 0xdc41c2838715de 0x16dc37d8c410aee 0x300c1c64c478a0a 0x300e00280b70166) (w 0x290c0ac85550ab5 0x300c004838902fe 0x10ac2fe86250c42 0xdd45368577077a)) (q (w 0x16dc37d8c41188e 0x12cc6864c038a0a 0x19b4347877b0ca2 0x17f43f5860708aa) (w 0x15c1c6842915aa 0xefc26e8003009a 0xdd44e08c030fbe 0x15dc6208581188e))) (q (q (w 0x1fa428285b70df6 0x17f43128c2e8ca3 0xdcc536842915aa 0x31b416546fb8a0a) (w 0x56c2ad86b704fa 0x5f468885269807 0x18cc0af85ff051a 0x1664527846b1806)) (q (w 0xe3437d83750b2a 0xc00381d303aa 0x19442bf8ad303de 0x293a235c5050b6e) (w 0xe2468586fb164e 0x1bee3288ad30a0a 0xdd44e18599149d 0x11ac37d8bcf0a0a)))))) (q (q (q (q (q (w 0x5fa235c65115a6 0x10ac2fe86250c42 0x1c2c22d417f86e6 0x1e441ff85c90ea2) (w 0x19cc0d38415012a 0x16643f2855b149e 0xdd456f83e507ba 0x14c4618801f02fe)) (q (w 0x1f7408d8a43071a 0x7bc2c087e906ee 0x16dc328857f15a6 0x1bea0bfc46b0a0a) (w 0x11ac0bf868700aa 0x14142db86510afe 0x310c10f809482ff 0x5fa235c2090406))) (q (q (w 0x1534668417f8736 0x344c5218c4115a6 0x16dc685839b06ea 0x5fc30f861d0a0a) (w 0x5e450081d68ca3 0x57c2a685270056 0x1a1e0bf85050b6e 0x1adc01582890011)) (q (w 0x11d41c646fb8a4e 0xa4167828c8e17 0x147c321870b000a 0x5640e581c70df6) (w 0x16dc1ba8c410d0e 0x18140bf861f0c3a 0x1946328839b0a0a 0x1a1e2ff827d08c5)))) (q (q (q (w 0x127450b46fb8a0a 0x321c51f8a0d1a26 0x1c2e28285fd0b6e 0x57c385828708c5) (w 0xac521854d0df6 0x2ec00483871862 0x19442fe85ff1a16 0x19460bf85050b6e)) (q (w 0x57c2cd88a511e9 0x25ac2ff827d1476 0x1bee28285b70c36 0x310400384710bf9) (w 0x7342db857f077a 0x11c6282817f0ca2 0x1874385c39b06e9 0x57c0e68c4108e2))) (q (q (w 0x5fc328827d1476 0x1c2a238c5050b6e 0x187c1468a011882 0xc28285b70c3a) (w 0x11c40bf8651000e 0x5fc282847108c6 0xdd41c28b0488e3 0xc2db857f1882)) (q (w 0x11c453686050ca2 0xdbc52e470b8a0a 0x194438580591552 0x5fc23885ff0df6) (w 0xdd247ac5b70a0a 0x23d42ca8a01924e 0x57c2a68527033a 0x1c2c02c81cd15a6))))) (q (q (q (q (w 0x11c42ff8a6d0c3e 0x14142db817f0ca2 0x16542a3837482ff 0x156c1b78aa888e3) (w 0x187c328c62308e2 0x57c13e85ff14da 0x74c0e68ad30312 0x14bc0d1800300b2)) (q (w 0x5fc43185050b6e 0x2ec0c28008839b 0x2fc42fe85ff03ae 0x6140eb470b8c3e) (w 0x17fc05d82810012 0x189432848f58bfa 0x15bc0af870b11ea 0x16dc29781a303de))) (q (q (w 0x7340bf88630a0a 0x11ac26e86c28ca3 0x151c1ba83d307b2 0xcbc25087df16ee) (w 0x6240eb8c31003a 0x6c40b088630faa 0x1fac336865115a2 0x293c05a82cb0fd2)) (q (w 0xa9c15586230c4a 0x7340ae870b11ea 0x14142db817f0a5e 0x1f040a2812a88d7) (w 0x124c2468101095a 0x285e42f86388943 0x23543d684a10e36 0x2e43ef87dd1192)))) (q (q (q (w 0x22340048d150862 0x1f5c23581f9030a 0x105405a866d0596 0xab43118a4f0fd6) (w 0x181c31282a70556 0x57438588f50fd2 0x218c29885050a5e 0x2b441d581cd02fe)) (q (w 0x622156c5b70ca2 0x18cc00286430596 0x71c22385f9086a 0x218c0d182ad02be) (w 0x16dc0bf852f016a 0x2205ac1cd0a0a 0x11ae05d84318dee 0xdd41db84750169))) (q (q (w 0x17fc53686330a96 0x194456881cd08d6 0xab40af864b0396 0x14142db852f0346) (w 0x62205ac17f10c6 0x14bc21880050512 0x1944563855a8863 0x17fc05a87eb0c36)) (q (w 0x71c21886050866 0xab40af81cb039a 0x14142db852f0346 0x177a219c17f10c6) (w 0x1d4462a446b99e2 0x1e4411882030d7a 0xea40048c31012a 0x156c21986730742))))))))) (q (q (q (q (q (q (q (q (w 0x186c3f4846b0fca 0x17fc30280b50fd6 0x71c0e587d50862 0xab40af81eb03da) (w 0x14c40d881cd0ca2 0x16dc29781a302c2 0x2d60bf88630a0a 0x5fc37d859316ed)) (q (w 0x16dc28280b50aee 0x60c66b828c839b 0x8c43b842ad82ba 0x256c04a87911886) (w 0x58443185310862 0x15dc2c0817f0a5e 0x1f542db8505016a 0xb6417186aa8867))) (q (q (w 0x81c15c80410386 0x1d6436386db0406 0x2543c882310b96 0xa1c3eb81891862) (w 0xab43ea8433062e 0xea431985ff04c2 0x1fa42ad83710742 0x68c0b085310aba)) (q (w 0x16040bf88630a5e 0x5743f587e50cde 0x16bc0fa81f303ba 0x2d42bb81cd1882) (w 0x118a1d4c5b70a0a 0x218c2a583750c3a 0x16dc05a8c4102fe 0x15c68744338a0a)))) (q (q (q (w 0x10cc14387d90862 0x10ac22488c90fbe 0x29b45b885fd055a 0x152c1ba861d1382) (w 0x16bc337815d0752 0x5fc29788630fca 0x15fc1d58c410aee 0x1fac28285b7016a)) (q (w 0x15c09742ad839a 0x15cc0c28009009a 0x1f7c46487170f82 0x17f43ec84290856) (w 0x19b413e8281054a 0x57c4e08a6d0c4a 0x151c2aa84710fd2 0x7343f582ad0a8a))) (q (q (w 0x5fc431852f0346 0x16042bf83ab1882 0x16dc28280b50aee 0x57c1418a6c839b) (w 0x14bc0d1855508e2 0x2d42bb817f10c6 0xab60e685b70a0a 0x16dc1b8861d1755)) (q (w 0x293c2a583748753 0x17f40af859b0752 0x14bc0d180bb0506 0x31042bb817f10c6) (w 0x73428285b7016a 0x188c2d741cd855a 0xdd42a589fb02ba 0xab40e685ff14da))))) (q (q (q (q (w 0x68c05a85771882 0x14140bf88630a5e 0xbfc16440b58b6e 0x13f4435878882ff) (w 0xab617d836a839b 0xdf428c43a98486 0xdc41b984128853 0x10c615382c88857)) (q (w 0x22219c5bb1225 0x8f41b244a181ba 0x189602882168ae7 0xb3c16480b30525) (w 0x13242d586628ca3 0x189410d46f786e6 0x1241f2806a8c4b 0x1bee09581310cc2))) (q (q (w 0x310a385c36f13d5 0x2d43f347598822 0x2df43b085f48ee3 0x68c10d4761883e) (w 0x15443c1486b834e 0x2356187890c9193 0x23d6283817902bd 0xcbc19881cf14c1)) (q (w 0x27ee2dd866a9227 0x2b7252ec04d00d9 0x13044544ac7849e 0x2b4623989349153) (w 0x29da35dc1f30d75 0x2e462f4a7788ce 0x2b762d88ade95a7 0x298a477c5b911dd)))) (q (q (q (w 0x50c5f14a638b66 0x2c160a68be095bf 0x2cb24efc5b313bd 0x10245a24b2d8ce2) (w 0x1cfe337873e968b 0x26325b3c66d16cd 0x136c5be498d8cde 0x2df62dd8bf296e3)) (q (w 0x32825f0c5b11929 0x137437e4bf381be 0x28a626e8a288dfb 0x31825ddc66d1775) (w 0x19cc6724c0382ba 0x1e2e26e878a985f 0x17625ebc5b117ad 0x57465845d98b62))) (q (q (w 0x23260ac88c8988f 0x273a511c6731445 0x137c56749cf8cda 0x1bbe33886ee959f) (w 0x2ef2590c5b11641 0x130c5ba4bbd8ce2 0x162e337858a8987 0x2024f7c67513dd)) (q (w 0x39203fc07f0006 0x291a040c0e3000a 0x136c5bf40e389c2 0xa2e1458c7a81cb) (w 0x30ca523c6731585 0x16dc5544ac38ce2 0x1de626e87789553 0x229a578c5b715e1)))))) (q (q (q (q (q (w 0x16dc5d548a786de 0x2c0e3388b0296ff 0x2ab25d5c67117dd 0x19dc5414aad89be) (w 0x220e33788829507 0x16aa5f7c33b0f01 0x24c41b24c3383de 0x29b431985fe98bf)) (q (w 0x2aee0108aba98c3 0x45263dc1811631 0x1bba08ac003000a 0x67c29646ef8696) (w 0x32861848366992b 0x290643185051481 0x2fb2658c4fd0a2d 0xd9228fc02b0a3e))) (q (q (w 0x7bc0ed4ce585ea 0x57a685c2170c4a 0xbd40af4d0d99ca 0x16b2688c2fb1a1f) (w 0xf4c1df45ad86de 0xa4c002818c9a27 0x346e1be88429a2b 0x156268ec021059d)) (q (w 0x28a43ee45ad8b5a 0x34860c18a489a3f 0xb3a691c0b90c09 0x2bbc2ad4d259a42) (w 0x54c3c84d278a4e 0x1f8a695c3ff1a53 0x14cc42b4d2d838e 0x27043c64d2f9086)))) (q (q (q (w 0x15d402c81d69a63 0x2ba42a04d338aee 0x34d622a80c68a83 0x192269bc50b0a49) (w 0xa9c1654d398a8a 0x19243f44d3b8c92 0x15dc62085ae9a7b 0x20fc29988529a7f)) (q (w 0x20ec2998848907f 0x350e17a88e49a83 0x29c263acc750a5d 0x19aa538c5db07ca) (w 0x16842354d4589e2 0x351e27089fa88d7 0x31ba6a4c0b1022d 0x13842534d4b838e))) (q (q (w 0x353e1f2806c9a9b 0xcba6a8c2510d29 0x24241974d538162 0x35560ae89231213) (w 0x25e26abc4bf0cc1 0x36c1654d5984ae 0x35762b685dc9ab7 0x19826afc28718d9)) (q (w 0x5f42834d618b42 0xa1c58b8d6398c2 0x359e2718a6e9acb 0x18b62d0862d16ad) (w 0x266a6b4c1ef0659 0xffc39f4d6b899e 0x35be0a983669adb 0x55a201c4030b19))))) (q (q (q (q (w 0x67458b4d71869e 0xb041964d7396b2 0x9e40af4d75842a 0x35e61ff87a49aef) (w 0x35ee42886091099 0x35f63e884b3106d 0x35fe491820b06c9 0x1f9a374c6a50dd1)) (q (w 0x2ec1974d81928a 0xd926c1c11112da 0x361e1868d858486 0x2fd41988057022d) (w 0x362e299863a9b13 0x31ce0888c73065d 0x36360e885b918a5 0x17f26c7c1850a11))) (q (q (w 0x43c2534d91885a 0x365644080089b27 0x15f26cbc07b0439 0xeac2bec57b166e) (w 0x93c12a8d76966f 0x2c5c01382ca9b33 0x35dc1654d9b850e 0x226cec02702f6)) (q (w 0x33340044d9f80f6 0x1ad4569865e9b43 0x11b41cd89948d6b 0x72c4428c028737) (w 0x12865f984a095a7 0x45a6d1c4990869 0x2dec3174da589a2 0xaac5bdccad18c6)))) (q (q (q (w 0x126e24d8d889b4f 0x347267eccfd0be1 0x12140704d1d8046 0x9e43184da988ea) (w 0x60410e4631850e 0xcd405882ca9b57 0x16e42bf4335850a 0x36be06d87ac9b5b)) (q (w 0x36c65bd81f318c5 0x36ce69f81f30aed 0x173a6dac2310f21 0x16b43c14c6598ca) (w 0x36de1d584aa8b5b 0xb2a6dcc4e10fbd 0x60c1644dbb81ba 0xb3c0be8d769b7b))) (q (q (w 0x5f463a4dbf8596 0x370e2598db89b83 0x37163368a0b16cd 0x1dec2478a870ca9) (w 0x2a1e444868f0e3e 0x371e48e85330a2d 0x2df26e4c5511741 0x4445554dcb8486)) (q (w 0x373605a87e29557 0x7446e54dcf8fce 0xc2c0a8836a9b97 0x374e0c18c749ba3) (w 0x2cea6eac26d0575 0x5d41674dd785f2 0x7145fa4dd98602 0x37760cf815e9bb7))))))) (q (q (q (q (q (q (w 0x19226efc2fb02bd 0x223a6f0c65d0bae 0x30644474de380e6 0x37841b24c198376) (w 0xd941288951167a 0x378630d8648967b 0x2de26f2c4fd105d 0x2de659e830d0612)) (q (w 0x5ac68286d30571 0x1ada369c26d09fa 0x16c44b04de78b66 0x37a64ff8b3c92c3) (w 0x1f526f3c5451bcd 0x33c42f14deb8b6a 0x94459e865d0c86 0x1ff2321cb791bd2))) (q (q (w 0x1aa59ec7f50376 0x1ae098812b0092 0x326a5bcc1010f81 0x13743ab4c9b89ba) (w 0x81445983f08eaf 0x232c621888e9167 0x309e613866699e3 0x37a6400816b1081)) (q (w 0x12926f6c5b30a4d 0x139421689c90736 0x37c633787889bdf 0x81c10180411825) (w 0x37ce13088949827 0xd7a6fac28115ad 0x36741674df7845e 0x9ae13582be9bf3)))) (q (q (q (w 0x30826fdc3e50b5d 0xec441d4c21883e 0x37f61f983f106fa 0x37fe4c587931035) (w 0x223c3fe816b1075 0x69412e4e01840e 0x38162c18d049c07 0x2a02703c0070519)) (q (w 0x9241b44a8185be 0x2212705c1531c13 0xa1c3004e0d8392 0x384622684869c1f) (w 0x287a4d0c15d1341 0x1242709c66f07fe 0x7cc04b46e58dca 0xd1c5394e1583ea))) (q (q (w 0x385e5b4876694e7 0x10d270cc0410385 0x9140af4e1b92f6 0x385c30b4e1d847e) (w 0xef42bf4e17853e 0x80c70c82069c3f 0x38862f286509c33 0x3262711c72b0a01)) (q (w 0x5ca712c6090c2a 0x5ce1018205001e 0x1a0a009c01302e1 0x57a0b8c2e305b2) (w 0x73c19642e382ea 0x38a608380089c4f 0x38ae2e586370ca5 0x38b631d864f0b95))))) (q (q (q (q (w 0x38be34086a902e5 0xe32718c1d30431 0x30c6577852f1862 0x158a48fc079123d) (w 0x60410d4e338e86 0x11c623885de9c6b 0x38de2c18e331be1 0x27aa71cc4110bbd)) (q (w 0x8ec62a4e3b94fe 0x181453684349c7b 0x39060b082be9c7f 0x390e32b855f0921) (w 0xda2722c47d127d 0x16d433541438286 0x392666f8b7c9c8f 0x2392725c2a900d5))) (q (q (w 0x2fb20a1c14315be 0x10fc30c4bed8046 0x1aa635486808c33 0x4c2726c47d15fd) (w 0x11fc203444f889e 0x197a728c4f91c9f 0x9b436f4e538c36 0xc1e183890c9cab)) (q (w 0x395e1b282ab0cbd 0x2c0a72cc6731b15 0xe542a14e5b845e 0xdd272ec5170a36) (w 0x249e2ef892707c2 0x267272fc5830b95 0x32840af4e61897a 0x26060dd89809cc7)))) (q (q (q (w 0x2672732c2310e7d 0x17d2733c4f9099e 0x13fc30cc5f10c32 0x1a0434186a70ece) (w 0x39ae282896a9cd3 0xa32736c1b30405 0x16c42ef4e6f8176 0x29f2739c5931ce3)) (q (w 0x13443304a7d8822 0x249e22589269ceb 0xc1c1b4830b1509 0x14aa73bc15106ce) (w 0x31d273ccca50a16 0x71c2bd4e7b8a0a 0x7ac0f9857a9cfb 0x33fe2048cfe9cff))) (q (q (w 0x2db2740c1bb0641 0x28e19283210146 0x29825b6c065012d 0x305c1648625199a) (w 0x13f471b4a618306 0x29241538cda9c6f 0x3a16155865c9d07 0x17d2669c62519a5)) (q (w 0x2b246744e8789fa 0x3a2e06b80089d13 0x2d766f083a516b9 0x2cbc746c3a50aad) (w 0x28e60d58a38965f 0x1642747c27d15ad 0xf2c2c84abf957e 0x3a4e11787809d23)))))) (q (q (q (q (q (w 0x397243bc53310ed 0x29ba74ac6830e76 0x154c1ba4e9789c2 0x14cc3948ce29d33) (w 0xec44b947298cea 0x3a6e0ba865092e7 0x3942206c40d1181 0x24fc7334e51829e)) (q (w 0x2f940af4e9d8996 0x15141258a269d3f 0x1cc1024ea185fe 0x2572752c22d1d47) (w 0x604669495d845a 0x2bd60e78af49d4f 0xcc2754cc67042d 0x86c3ea4eab83de))) (q (q (w 0x87c037816103fe 0x3abe2a885e09d5b 0x9da1a8c6e906a1 0x1b9a13bc6b10d9a) (w 0x7446cb46cd86fa 0x17e42fd84628dd3 0xd940f583309b2f 0x1a3c37689329d63)) (q (w 0x253c5d887ae9267 0x253c4c787b28f5f 0x263e06887ac929f 0x86a2aac1cb0aa9) (w 0x86a5d8c24502ea 0x1e32759c1751462 0x21d42f94eb58c36 0x7645fa4eb7895a)))) (q (q (q (w 0x73275cc291000e 0x24241964ebb86fa 0x2a8616f8aa09213 0x2b6e02c856f15b5) (w 0x1f9c3f08ebb0fc5 0x1f3c1a588509d77 0xcc45fa81169d7b 0x1f5c55087e89d7f)) (q (w 0x18b60ae862c9543 0x345e0b58d17189d 0x1942760c2610dbd 0xb4c1674ec382fa) (w 0x3b16103836102c2 0x24225b6c25316d9 0x366c0044ec78502 0x3b2e0e483309d93))) (q (q (w 0x24a766cd77144d 0x1408b4ecf80ca 0x221c75e4ed18006 0x35dc1974ed386ba) (w 0xcbc57b88929dab 0x3b66153815e9daf 0x3b6e3e8834b10ad 0x3b7600180050239)) (q (w 0x30e276fc0670251 0x1fcc42444d589aa 0x241633489048fe7 0x2a023b2c3970ec9) (w 0x2d82770c675045e 0x2ee42e74b618cd2 0x1b5636a82be9773 0x3b8e16580d71c7d))))) (q (q (q (q (w 0x3702749c6771d25 0x149a6e0c6690a0a 0x3b9633481ab033e 0x2f7a618c6691861) (w 0xdf45174bdf8cd2 0x3ba606c8e8a9dcf 0x3bae15c816b0fc1 0xcba214c16b0851)) (q (w 0xe846744eed8502 0xe865f08e730b26 0x1f925f0ce0f0fcd 0xdf44044eef845e) (w 0x3bce0dd8bda9de3 0x9b477ac41f0be9 0x6860d0874e9def 0x30a23a7ca6d0fcd))) (q (q (w 0x17fa616c26d185a 0x370277cc5fd1cde 0x9b43f34dc1941e 0x3bf630f8d389df7) (w 0x40e08181050cfd 0x12a277fc61f0c91 0xdbc5bf44a9882a 0x31fe0b08c7e9e03)) (q (w 0x32c2781c4190df1 0x29645bd4f0582d6 0x9b44a285f094b3 0x3c2653483689e0f) (w 0x20ec4228d8b1091 0x20346c5880e9e17 0x310c4484f0d9012 0x69c0ce85269e1f)))) (q (q (q (w 0x3c46334830b06d6 0x1f92789c15d1959 0x1b1c1038db59b6a 0x3c5e44887e29e2b) (w 0x1f5462186670d8e 0x3c6e42c815e9e33 0x3c663ea8db51e31 0x2112456c8ad06cd)) (q (w 0x57a78ec80d0376 0x57412f4f1f849e 0x220c3f24f2182b6 0x2032791c7d90fd6) (w 0x2de45044c1f983e 0xb2c5338e8a9e4b 0x1c9e39387d89d17 0xd92793c8e90011))) (q (q (w 0x188c6564f29833a 0x23a408b4f2b82ba 0x9546874f2d865e 0x3cbe1b48367049e) (w 0x31a798c14717c9 0x95c7574f33815a 0x3cd66e687e09d5f 0x31a79bc2fb1161)) (q (w 0x3ce6093812d08a6 0xb2c07080b11521 0x34ca79dc2871b36 0x26ca699c5b10b26) (w 0x36645134f3d8042 0x11b40158c0a9e7f 0x2f1c527402b859e 0x56c6b18a329e83)))))))) (q (q (q (q (q (q (q (w 0x3d0e29185069ac7 0xb2c4d982ff1abe 0x273c4264f45850e 0x6ec4254f4790a2) (w 0x38dc4274f499022 0x214c42088490fe6 0x56c7614e3790ae 0xbfc6a88ecc9d87)) (q (w 0x355613c8d549e97 0x37227a3cf47109d 0x2d5a7a6c2fb02b6 0x12647684b578c0e) (w 0x2e6c6564125824a 0x186c53b85fc9737 0x3d46299886e9e9f 0x3ca61648f29144d))) (q (q (w 0x18bc2d2844713ad 0x3b227a9c65f0cc2 0x272c0af897b05f6 0x16f459f85711d1e) (w 0x2214143832f00aa 0xda40928008967f 0xe6c32f41258cc2 0x95479f439b92ce)) (q (w 0xb3c0ce8d769d93 0x1e0a79fc3650596 0x3d560ac82570a92 0x3d5e513827d02bd) (w 0x3c3e0fc8db51e1d 0x3d5a7accb790645 0x3d5e0fc8c2b12a2 0x4927a5cf4d1e95)))) (q (q (q (w 0xcbc0f581ef0172 0xa1c70688851396 0xa423489be824b 0x26fe0f9825e88d3) (w 0x173213dc0d704f5 0x3c8434a4bb99772 0x8c43aa8c549c1b 0x3d7666d86509eb7)) (q (w 0x19427afcc430409 0x30f268aca271a2a 0x213642688451af6 0x1e12653c583194d) (w 0x2a9c57d4f618b06 0x3b327b1c373076e 0x38345d04ecd9856 0x39964948e649ecb))) (q (q (w 0x16a42d383dd1c29 0x1f244b987cc8b4f 0xb442918c6c8b53 0x2aee2168aba9c2b) (w 0x24404b83a30075 0xe8e03987a68077 0x37ea6a7c1f51a9d 0x7e46ff4dfb83ea)) (q (w 0x280e2d98a029bff 0x313a765c10b1d95 0x19dc71e4c4f89be 0x3ace3348eb29c7b) (w 0x18b2753c6691d4d 0xbe469d4f678c86 0x29062db8a409a77 0x221a6a9c0b31aa5))))) (q (q (q (q (w 0x16ec53048878cee 0x3a862a88ea094c3 0x334a671c67319c5 0x190c7a64cd38cd2) (w 0x3da6264865e9e9b 0x2e826fec4db1bf9 0x126c1984f6b85fe 0x35960ad8d648937)) (q (w 0x2ee226fc4df1d75 0x19dc5844bb98cda 0x1ba62dc86e89613 0x3da25dbc4dd176d) (w 0x19d44ae4ebb8c42 0x35fe17a8d7e92bb 0x2a0226dc4db0ec1 0x19bc50f47618cea))) (q (q (w 0x2a0656e8f62943f 0x20f27b1c92302bd 0x2c4a426c84f109a 0x320c21b844506e6) (w 0x2c4e7908ce4886f 0x7627b4c1f90b79 0x9541564f6d83d6 0x3dbe17a8366855b)) (q (w 0x185430982f30805 0x18e431f85cb0b9e 0xfdc29885e28807 0x223c6278515043e) (w 0x313a7b8c07306fa 0x12d45d14f738e02 0x291c1758653096e 0x1eb43f587c10b06)))) (q (q (q (w 0x66c3f2853d0fc6 0x1dec4a288690c72 0x1f82523c68f0ed6 0x25143f28a23147e) (w 0x291e3f487e7148e 0x984164816109bd 0x1d7c3f0891d0be2 0x21a41698a6f0f0e)) (q (w 0x1f9c5238945145a 0x52c0a887e90fba 0x1f946da8e1289bf 0x29bc62e4a478f22) (w 0x2d462e4a47948e 0x2262523ca470fc6 0x129416586010976 0xc8407d87df04c2))) (q (q (w 0x6ec4978bf9068a 0x1f8c3358f450fb2 0x14cc201492f8fd6 0x28b43f087e51b6a) (w 0x32420a892f016a 0x1dac523845f08b6 0x1a3c389868d0ea2 0x1e443f588890cce)) (q (w 0x1f743e087e90f5a 0x5440a9814b09be 0x181c4e287de925f 0x9842fa85f1083e) (w 0x291e2b181b1065a 0x36d43f28d2b0b99 0x291c48e87e114de 0x7e46aa8c630b02)))))) (q (q (q (q (q (w 0x291e3f187e702a6 0x2e8e3c88f711b69 0x247468285811d46 0x222438387dd0f22) (w 0x1d0c39986670d8e 0x3a8e3f181bb0f12 0x1f847a2ca6f1e1d 0x54c52387d91d46)) (q (w 0x199c363868f0ea2 0x1e1c3af87890e86 0x291e3ee892f0fc6 0x1f94631858119c5) (w 0x1fa40fc8b131b6a 0x28fc3f08a2d0eaa 0x291e4978a4702a6 0x36d43ba8c431801))) (q (q (w 0x4941698cab0c7a 0x32140ec860711ce 0x221419781b100aa 0x1e32642c1f9050e) (w 0x181c529865b097e 0x1f946718a230b02 0x2d5c0af465b9b6a 0x3d5c16982fb10d2)) (q (w 0x141c3f08e8f0cb6 0x54c523868f0ea2 0x1b1c7a2892f0fd2 0x1fa43f18c850cce) (w 0x24bc523866b02a6 0x34ac7b98c548cb7 0x36d43f28c430a66 0x196c05a8a2d0fc2)))) (q (q (q (w 0x1fa40a98791148e 0x29644bc465b8fba 0x318c1988cd103de 0x4947a182d0925f) (w 0x198425f81170162 0xcbc02a81d903de 0x33ba4bcc287110a 0x181425284a30512)) (q (w 0x1e446da8c54948f 0x1e2449487e514a7 0x7e47a58f650a62 0x296632d815305fe) (w 0x34145c285811745 0x2d5e3f1891d0376 0x2d5c5168e0d1eb9 0x1c143998743068a))) (q (q (w 0x1f643f087c11196 0x29643c486670fd6 0x54c0a582ff03f2 0x14c472f4a598cb6) (w 0x7e47b28db50fca 0x1f8c53787eb05fe 0x54c51f87891252 0x29663ee8a590cb6)) (q (w 0x1f946218d2b115d 0x190c3ee87e102a6 0xfc2457ca590cb6 0x17343828c010abe) (w 0x34ac3c486670ea2 0x310c3f287e30d1e 0x54c17f8365043e 0x196c4578a3f0c86))))) (q (q (q (q (w 0xbfc79d48af94b2 0x2d5e4a88a2694b3 0xc845c282611b6a 0x1f8c3ec81bb068a) (w 0x199c34687eb0f82 0x313a5d1c2ff03f2 0x1f946f88d2b0e0a 0x310c3ee87eb0fc2)) (q (w 0x54c0a58ba3145a 0x196c48788af14b2 0x2e145378db49747 0x1f8c3ec81bb068a) (w 0x28fc33387eb0f82 0x54c0a582ff1746 0x196c48788af14b2 0x2e1627a8e5294b3))) (q (q (w 0x196e32d88af14b2 0x6ec78e82310f41 0x160c3aa8ce2915f 0x29667b7815e8eab) (w 0x321679b8ba390b2 0x397e07d82610655 0x104c751ca55090d 0xefc2be4f1d936a)) (q (w 0x21bc4e78d2e9e77 0xb4c6c088689e87 0x132c2274d8186ce 0x196c6c087e8889f) (w 0x13e44398afa9b03 0x3d2e23f8afe9e8b 0x3d5e0ad81a71ed5 0x360632d8b6f1b01)))) (q (q (q (w 0x117c5b8837d105d 0x3d9632d83669ebb 0x36c42cd8cd11ec5 0x259c32f4f6b98c6) (w 0x3dce3178b9a9ee3 0x3dc40af8c030992 0x3dbc7b282fb06d2 0x3dbc7848d810cb6)) (q (w 0x360632d8b6f0cb6 0x34424dcc65b1371 0xdb2688c88503d6 0x1cfc2b28173078e) (w 0x22fa0b9c5830376 0x184c29f853d0802 0x18f42018a1f0c2a 0x204440687971016))) (q (q (w 0x1dac3a887b1101e 0x184c0b9436d8d1e 0x34bc29f85330a7a 0x1a3c3a8886f10d2) (w 0x1e244658a0712ea 0x160c4d48e048807 0x309c20188571082 0x25d434787510376)) (q (w 0x3d4441d49a9940e 0x32624d4c9a91092 0x160c702822b1136 0x226c03987a89137) (w 0x25d4347877b0ea2 0x232c447850d140e 0x232c44783a30f12 0x10043584c998f12))))))) (q (q (q (q (q (q (w 0x14fc29e81571772 0x18f443786150c26 0x3264424884b0f42 0x1dac3a882b11352) (w 0x378c42244018d1e 0x232c1b684010f46 0xffc5dc436d8f12 0x14cc30a86130f3e)) (q (w 0x1a3c3a8886f10d2 0x313a200c86f1a5e 0x21041d189a987fe 0x10044158bb98f4e) (w 0x22fa200c7890e0a 0x18543098c4f07f6 0x21bc43487050a76 0x1e8c41e80730f12))) (q (q (w 0x100442788511052 0xdb451f8f1d0722 0x179468781dd049e 0xb4c17e8d11043e) (w 0x26e432d836906ce 0xffc44142fd9b02 0x26e45d182fc86db 0x26244fa42fd8cb6)) (q (w 0x55c25b86b08723 0x24ec1b443fb976a 0x3272200cf6f110a 0x23dc40383ff00e6) (w 0x230c3b58797097e 0x202c0af863d049e 0x181c169880f101a 0x26e420083691736)))) (q (q (q (w 0xbf41b38d811ede 0x33c43c444b78cb6 0x220c43488489107 0x3dbc25b815f049e) (w 0x87c1b382d31372 0x196c1b48b9b0c0e 0x40441744b785fa 0x2ee442748838f96)) (q (w 0x362c41248f78c7a 0x1c1447b882b1052 0x181c34787890ed6 0x20960fc825f16be) (w 0x2092414c4bf09f1 0xd9c1b482d31e3e 0x12dc51f865b1ede 0x3dbc78489b905fa))) (q (q (w 0x90c3ea42fd8cb6 0x196e2dd87d4896f 0x1dbe671876f10cd 0x20960ba85b911d9) (w 0x251a415c2850011 0x16ec69348ed89fa 0x7447b148f78306 0x45c05882c6928f)) (q (w 0xcb4197820b039e 0x21bc7a1883e9313 0x26e653087d4907f 0x1f522d6c5ad1241) (w 0x29625afc2fd1c8e 0x15da5d1c23d0486 0xbf43ea45778b72 0xbf45d187d49773))))) (q (q (q (q (w 0x20fc7a34ba389be 0x137c5d18368907f 0x2e8e125836889bf 0x23943ea4c998faa) (w 0xb24107866a993b 0x1f541b188e504fa 0x1fa226fc2fd09be 0x33c63f087e51ea2)) (q (w 0x27ec26f836505a6 0xda226fc2fd0faa 0x34463ea83671a86 0x289a26fc4df05fa) (w 0xa1c6af85b51ac6 0x358e51685070cd6 0x294a26fcb5f09bd 0x1d543f14b5f8ea2))) (q (q (w 0x1fa43f287e10fd6 0x14cc3f04755843e 0x172c653863a9b03 0x1a3c3b587511b02) (w 0x34bc62a87a8994f 0x329e3478751194e 0x1fa4347853316bd 0x54c5afc7e50fc2)) (q (w 0x294a6c0c3671a5f 0x1f943f487e10a66 0xd8c7978b5e94a7 0x34bc1b44d819b02) (w 0x285c3a94d819b02 0x36043ea475398aa 0x20f4118879e942f 0xb3c13c82e29b03)))) (q (q (q (w 0x1d4a78ec5730596 0x371c3f047538a66 0x9e416481610fca 0xd943c3873111ca) (w 0x20fa6e3ca170fd2 0x1fa46e3883f85a6 0x84c4918c609b8f 0x357c3358287162e)) (q (w 0x285c64685071b8e 0x1d563aa8364942f 0x57c1278ca70fc9 0x87c17d82f505a6) (w 0x350c71b4ca78eaa 0x329e3aa8a17194e 0x22fa41fc83f0ea9 0x194c1e484410c1e))) (q (q (w 0xda26a1c345176a 0x350c3e88dc78296 0x13f42c185370a6a 0x1d0c347877b03ba) (w 0x2b2c4f44d439be2 0x1ccc3a185611a86 0x57c6f8858309fa 0x213c420880f1092)) (q (w 0x329c41f885310ae 0x285c3aa82f505f6 0x160c5ce8ce28eab 0x214e0a987a8907f) (w 0x1d443f5883f0fc5 0x364241fc7e10d1e 0x194c4178acb8c0e 0x329e1a28bb50966)))))) (q (q (q (q (q (w 0x20ea41fc83f0fc9 0x1f547a888090806 0xb4c50b82b111ca 0x100e41f821f05ea) (w 0x20fe41f82d31ea1 0x1dec6538dc70f95 0x202441d85830d1e 0x141c26f883f1086)) (q (w 0x1f942018755142e 0x194c5658d7c8807 0x20fe3e88345176a 0x309a565c14b06cd) (w 0x1f543f98e050a1e 0xda410f823d0b96 0xbd417d815f0296 0x1d0c3bd883f1596))) (q (q (w 0x137c6f8868f1252 0x213c4248583101e 0x1d54201884110ae 0x294a201ca170a0e) (w 0x37c4494875582a6 0x32343ea83670fca 0x202241fc7eb0806 0xfea529c2d31ea2)) (q (w 0x14f43098615174e 0x1dec43788690a7e 0x1f2c0af81dd0d1e 0x38c4cd43fb9ea2) (w 0x294a6a1c42d194f 0xbec17a82d307f6 0x1fac3f28a17107e 0x20fe0ad8e9a87f7)))) (q (q (q (w 0xbec0af8f3116bd 0x1f541fd8acb05ea 0xfee3f48403191a 0x1f8c6da8e130f21) (w 0x285e758815e8807 0xfec51f81530805 0x294e3f287eb0faa 0xdb2201c4030fd5)) (q (w 0xbec761436d8462 0x2d7e21684a29597 0x36d43c883ff1e45 0x294a6becc430fc6) (w 0xd9c529c3fb13f6 0x1f5420187e49b8f 0x294c74f83fb147e 0x27ec6e382fb05ea))) (q (q (w 0x35f43f243fb87f6 0x2d5c16988688807 0x251448e85f104c2 0x281c3ae87e10fce) (w 0x2962529c3fb145a 0x294c3f44a599e6e 0x3c92529c3fb14de 0x1f8c3ef83450376)) (q (w 0x2d5e3ec87c10fd6 0x2bae2168aeb148d 0x137c516850716ae 0x294c1fd8d630faa) (w 0x29bc1fd8c850296 0x1c7c5db44df87f6 0xfec72384de94a7 0xb0c35a839a87f7))))) (q (q (q (q (w 0xd942d28cd1065a 0x2dec6318db102b2 0x221cdcd55125e 0x16644cd44df95ee) (w 0x3b245898c6316af 0xfec5dc839b06c6 0xd946728dde9ac7 0x2ee41cd8c031ac6)) (q (w 0xbec7b54d6387f6 0x358c1b48f6f06ce 0x2cfc3354d6387f6 0x3b3259fc3fb1ac6) (w 0x3564316815f05ea 0x15409281d89ac7 0xa1c4428507065e 0xfec59f8d63145a))) (q (q (w 0x36c41068922824b 0x358e5a58660967f 0x52c4c484bf162a 0x18ac16380b112ee) (w 0x2e6c6bb832f1afe 0xd8c11e82431b62 0x3d4a163c3fb024a 0x13c0a58117097e)) (q (w 0x24bc6688ddb1aea 0x339417d8c6302be 0x4941fd82c706ca 0x251c1218824858f) (w 0x1ad41c748259806 0x33441968d750586 0x339417d8c63125e 0x20943358b3f06ca)))) (q (q (q (w 0xda47b78db0871f 0x494412838f058e 0x322468642c787f6 0x57a1c7cd590496) (w 0x2b5c10981c51466 0x19ac14388850a0e 0x4941c782c7191a 0x377c1b3412587f6)) (q (w 0x291a1c7cf6f058f 0x2a3c5134825897e 0x20962168824925f 0x1fa43f087530f21) (w 0x1e423a9cdb50fca 0x4d63d687c1026a 0x338a4a3c4fd1dcd 0x85a4c4c21f1692))) (q (q (w 0x16043b74a3399be 0xd923b7c6070cc2 0x219c16986071312 0x24a467887e90fc2) (w 0x1f943c3878910be 0x23941b2498987f6 0x2a3e121836a948f 0xea67b783a902bd)) (q (w 0xa8259fcb790fbd 0x99c19f82eb017e 0x159c1e58abf0c16 0x88c11481bb1a0a) (w 0x1f8c3d68791123a 0x310c78b87c10fce 0x52c3ea85bf0c96 0x25d4516815302a2)))))))))) (q (q (q (q (q (q (w 0x1b1c3ec87e10fd2 0x2eda05fc667140e 0x1f7c4b98101188a 0x25d43f187d90f82) (w 0x52c4448a070e3e 0x141c0a580bf104a 0x26241fd82fd145a 0x262464281250faa)) (q (w 0x100205fc9891c8e 0xda41b38db105f6 0xe6c5dc41259ede 0x2fc51f866b12f2) (w 0x3c62111c14b07f6 0x88c0a980bf147e 0x15c4e3846c8447 0x209425284a30a42))) (q (q (w 0x3dc2114c42d097e 0x2f9478c42a189a2 0x4947b78acb02be 0xfec05f8a3f0446) (w 0xcfe1568e9e85d7 0x1f7c1ff83b11165 0x310c3f287911b6a 0x1f6411487e30376)) (q (w 0x4943ea82fd0cd6 0xbac05f8a3f0446 0x1aec33042eb87f6 0xbf626884f906d2) (w 0x3dbc17e833f05d5 0xfec05f8a3f0446 0x2fc53780bf13f6 0x3840588912817f)))) (q (q (q (w 0xb24105832c8447 0xcfe1608ea885d7 0x36ea175cd7705d5 0x1e471844018512) (w 0x1486626820288db 0x1aee14389ad1365 0x22ce16880bb1631 0x72619881c91da9)) (q (w 0x387a489c82b065d 0xcba4bcc5b903a6 0x5040934989850a 0x271e1448b40935b) (w 0x10e2236c5b908d9 0x107c7434b418886 0x2d065a08c0a9693 0xdd25dcc7790fc5))) (q (q (w 0x25ec3024c8594d6 0x18b46994cdf8512 0x34361ea83be99e3 0x212a699c2f10c79) (w 0x210c42a8f4912fa 0x28d605d8a3492fb 0x26ba4bdc97b1839 0x111c32f4d7d8b6a)) (q (w 0x35fe5888b1513ae 0x22126d8cb1113ad 0x2dc6914dbb80aa 0x371e5db87e29a47) (w 0x3c0a6efc4fd17b5 0x13743ef4e058846 0x1dbe3b7865e89bb 0x366a17ec14b05f9))))) (q (q (q (q (w 0x358c3194d5f9abe 0x11bc239899b126a 0x13642168c111b22 0x2d1a608c11b1896) (w 0x1ad45f98b4789b2 0x19845a583d71a9a 0x312c26c84bf1336 0x387e2838c110236)) (q (w 0x19946bd899f1099 0x1f8c4a28c3c933f 0x1dac3ad8d7b8fce 0x984169899f12be) (w 0x2d1c0c08bf3059e 0x1f8462587e901be 0x8740d28c66933f 0x387c4cf4b478436))) (q (q (w 0x267e2838c110236 0x1afc130875d1af5 0x87c1b182070596 0x4546a683d70bc6) (w 0x1f844e6814b1886 0x2c441b98aff080a 0x5844cf899b097a 0x2c64625817b1922)) (q (w 0x1406f85071822 0x211a6bdc11b09b2 0x18f43ec86090376 0x1cf442f820312fa) (w 0xd8437686f10d7a 0xeac1eb85e3043e 0x1e5a4bec4050cca 0x23343d287a10d0a)))) (q (q (q (w 0x353408a81491886 0x2bfc09987e112fa 0xbc426c8373097a 0x2c443f48d7b0fb6) (w 0x266c25e84770f5a 0x5ec6488161133e 0x142838c111632 0x1f5408d8c4b01be)) (q (w 0x33cc2d1815e8d0b 0x1e961b7836305f6 0x35543d28c2b1bf1 0xd2c46747a581be) (w 0x43c3f387eb0f82 0x6942f183d71a9a 0xb3c13c83150356 0x12f4588840505a2))) (q (q (w 0x1fa43d687db05e2 0x7c4087812e919b 0x2d1406385e302aa 0xb2c6ce82790b46) (w 0x233e1b980df000a 0x268418a81d9191d 0x23340bd8c91119e 0x312c00186850f4a)) (q (w 0x11dc20285071822 0xdcc25e8aff0266 0x136408d80df1336 0x13644cf8e47133e) (w 0x16cc68182ce8d0b 0x10b4285852f0a56 0x1a140c38ae70712 0x1a1608d80df09b2)))))) (q (q (q (w 0x52c7b780c7193d 0x81a3d2c37309b2 0x1f6c6ff82f112ca 0x14cc62187ad0f4a) (w 0x1fa43ea816108ee 0x2c6453f87e10fca 0x13644cd8c51022a 0x350c62580050cca)) (q (w 0x45608d80df0d0a 0x57c2cec59d0af9 0xb4417a82fb0652 0xca42ce47a5859e) (w 0x233606f82cb1b3a 0x23322cec1cb0b39 0x31443d2817b1a1e 0x37c6a183b70b3a))) (q (q (w 0x227a3d2c6850236 0xca4169857d0b02 0x227e33282d1059e 0x6c431f88650405) (w 0x23340af82d3191e 0x8bc44f816102f6 0x14cc2ce87a50fb6 0x1f843f287e90faa)) (q (w 0x4544cd8c51076e 0x1a146a18c4b0cca 0x310208ac11b01be 0x16e44cd8b1903a2) (w 0x142400281150302 0x46c06f86851a86 0x22b 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(9,10847144907794660253719),(11,130868802688602808906743815),(21,69521425950599285541626006),(25,693269393656551586287864389642),(29,435805674616520401644369838214),(46,15717511525130361974661126),(53,66498447125093785481150608),(63,11678122127),(64,117659959230615),(81,6368958884011645846577117779017768),(84,126033542186047456325828627),(90,16309379303),(95,9150584965792367902814),(96,16040878255),(113,129207314825421),(114,1540294300586926150),(117,17833685210871661313736710),(118,9150454355355659141272),(129,1824007880823758854),(138,8855473103703685259359),(140,119859250954395),(141,1753183),(146,626472622134709629916601049248),(154,85772108693537),(161,106114617417881),(171,222104838832168),(178,31131758528153741401669642),(182,13651113095330943262802),(184,1842038771873669164),(185,275403362341466700853890314268722080336439429663416360),(187,788223404620783751),(191,1121502422369714342),(196,71939609680754869359984774),(208,126455515504777),(215,70124486732194071539032209),(224,32038452888361113923944458),(228,842273746907775115),(230,38689869460746878073749542),(244,128452353101016640017219596),(273,7896048732895475589254),(276,42041764584036814272331208955467849884),(277,13577348635934796931113),(309,11437247068317056942099),(314,34456378341592113233592338),(315,282275719203508000156018958354),(317,828762948898070675),(325,134156727574675),(336,1139547061408399517),(342,869295344739156113),(346,1378133375638200343),(355,869295345477451936),(369,824257699600760999),(371,96718788228419618550841369),(373,56524071293059089365827752),(382,1139539363484934301),(387,12953493657),(392,7084382990303103352984),(399,7505387856700126030729720984199195),(410,842274297670353043),(415,4827676531163361769376186134552744),(416,11585118260682304167978),(424,37478951172067865624117276),(438,37783101309035418944151566),(455,106115154411680),(456,62870636630567371377090700),(461,344406966300796463449908116071573580341422),(464,139104396075184),(465,1116971880478531599),(468,869295345141907616),(484,1630361895557636173),(495,435806883542358030672054009992),(509,76171477220687430374391902),(512,1094492919300546707),(513,9298240005715526811695),(515,14228791441),(518,139103053684881),(532,13208337187767973240879),(533,131955691233424),(536,1103483076057931942),(537,1040432130981970062),(539,599233709365912283561411625098),(551,117108727062668),(561,9187577560622870315190),(564,1630359),(565,1139543212849234093),(566,1058442681200550027),(568,596759038692839543301761269936),(589,995407130629849244),(592,7932924208295196156042),(596,990912328102002771),(603,106114751733806),(609,139104530161877),(618,139101979648157),(621,4243192539750297124886),(622,1785951),(623,1058448727306551430),(655,128106460790951),(656,11142698173774585741350),(672,36271648864101102147436584),(682,1085496717980688557),(697,106115221545133),(699,1062978719843737770),(700,8781708649257221365930),(702,1090000867967975594),(709,13577366650331427610672),(710,37783101318056363772248104),(723,76171182140358783877128334),(724,896339318646545811890508259356),(726,5111781311226268831380319266767016),(748,72846451542859436610936974),(780,921139219441970303187357696050),(786,1071953480082833547),(790,1139547061408899245),(792,9298262511619103187123),(801,139104932995265),(808,8929061902373466046630),(813,16040910894),(819,28992077918),(828,213856219643910),(829,13651153631026661179442),(830,34456525915544702910005266),(831,222652312666118),(832,213308745809960),(833,224853617901608),(834,1053962721609965663),(835,9187577560622870315189),(836,316946806048744554688024018976),(837,2810167),(838,3547451),(839,27717009502),(840,216057524879400),(841,3514641),(842,136902151168176),(845,1062175525363594908207803408394),(848,3318049),(849,3350817),(850,220455571390504),(851,3187043),(852,162181455118376),(853,164380478373928),(854,218258695880776),(855,1004405532986228875),(856,222656742391880),(857,14966857912),(858,9335169527059689398427),(859,71939646596776408078729384),(860,164378196393990),(861,73450729886136376067539078),(862,3383599),(865,20335034462),(867,3547439),(868,3186995),(869,1949911),(870,13208332681419566800943),(871,11806479192865622130736),(872,3383607),(873,284758853980834193189330411567),(874,16624574905800796888285198),(877,3547447),(878,3383611),(879,4722789854223926706202),(882,232760536037143348928926007322),(883,13208332681418425950255),(884,8670811983992216232071),(885,1544791853705740358),(887,37783211921949165929889821),(890,3547457),(891,9335151511563212071084),(892,3099395317538511470598),(893,76472675432724834878128272),(894,12322906983029065572432),(895,224306009833544),(896,3023183),(898,3481935),(899,3514703),(901,1646745),(903,1364708341146238998),(905,3514711),(907,316950432973840415854866948125),(908,3416411),(911,3514715),(914,5111781311226268831380321414504648),(915,11585393016545873379357),(916,7627097171416228316220263823319101),(919,3383655),(920,3449191),(921,3481959),(926,3383659),(927,13577366650333239574576),(929,3481963),(930,2974031),(935,124259109585010),(937,74962256289169477139857455),(938,911198831170329078743144857647),(939,1558304301049856026),(940,132505177284623),(941,3383667),(942,3416435),(943,3449203),(944,4464535439940503601184),(946,297140974715045566830726447156),(948,96718788228419618752167965),(951,9335043359743092252720),(952,15772475506),(955,23287824478),(956,576519582350270546),(958,38690238400127003955519517),(959,8892402621749313249456),(960,4722789856972772868128),(961,76171219038350535755694252),(962,4722929496601989464156),(963,28186771550),(964,28455207006),(965,576523981134979159),(966,9003105606939157643476),(969,864786795631353905),(983,1116992773347090489),(1014,14228791500),(1016,1080959577744744497),(1017,9150639005139001606187),(1042,5132051336895465461074059339423900),(1044,1139532766213963936),(1045,842273747645841542),(1055,8929061902373466005673),(1062,7505115550093248009750285254524978),(1065,1135013219774988304),(1068,132504104575136),(1069,4612109392529710120989),(1070,12550815771),(1071,3449209),(1072,1445725857251131448),(1073,1094503917638443206),(1075,1693419988130340967),(1076,576527280542302264),(1077,1071984816164249742),(1078,100617260703894),(1079,576527279736995896),(1080,74962256325246109491986630),(1081,14228791499),(1082,16980344949),(1083,38690090848697360352673840),(1084,37480722275684918531293224),(1085,1058448728514674830),(1086,11142297321521979711530),(1087,12550619179),(1088,828762948495417479),(1089,8486484144393913065499),(1090,133603213631658),(1091,11806425149669892284448),(1092,28723642462),(1093,4722789852024635015190),(1094,129204092354606),(1095,11142315338119512449038),(1096,11142671185715952746510),(1097,1094477525801844870),(1098,11437526296992653131814),(1099,36573880323514957748928556),(1100,1135043461982617785),(1101,4237642543515028428393852329292736487647207468),(1102,109962371203209),(1104,1085496714558021771),(1105,11437765008663691845682),(1106,139104596893867),(1107,76473487400253688167137481),(1108,120407261946010),(1109,1139547611231568050),(1110,869289297358094489),(1111,594281947880267333963476230187),(1112,1085473625417785504),(1113,8929174493463661822102),(1114,3449143),(1115,549711876443407393187007512634),(1116,102814874558598),(1117,3416379),(1118,74962293209729256948105416),(1119,3099395317540793450536),(1120,16980353224),(1121,1139531664957218976),(1122,106115288629401),(1123,8781690611216795689130),(1124,76171514199768713148104873),(1125,3481903),(1128,11807051219843796107296),(1129,3449175),(1130,16711688345),(1131,38689426680315922522431502),(1132,2810191),(1133,106114617548960),(1134,1040432131183337622),(1135,139103053766856),(1136,3416445),(1137,869293696008708268),(1138,106114953126063),(1139,869297544769192109),(1140,12550815883),(1141,842269349062525062),(1142,36574286205943719886905426),(1143,1062978718233223343),(1144,132504104665263),(1145,1139547611231699122),(1146,8634098642579275219111),(1147,74962256293718160435437736),(1148,139104395960529),(1149,2842967),(1150,136352327803005),(1151,16644055105),(1152,16644571265),(1153,1117010363989803073),(1154,9335137991416534663313),(1155,119854485659731),(1156,1053945129088696492),(1157,1544791853705510950),(1158,12953518233),(1159,12953510041),(1160,1044962120432017583),(1161,842273745968119942),(1162,8929260079443331440723),(1163,1134992872366907451),(1164,13208413754460270542886),(1165,128650578813027),(1166,133056611278947),(1167,8781492448984833335435),(1168,74962293218737005958398120),(1169,102816619602090),(1170,842274297670213779),(1171,1085498366912757936),(1172,3481969),(1173,1135039063399211180),(1174,37783396492999086157127754),(1175,8486331036855090684078),(1176,1116994424628682904),(1177,38689094508318756245340177),(1178,14832853192),(1179,623994626362167563072124059817),(1180,102816753819802),(1181,98967926169768),(1182,16926990841658739207225358),(1183,16174973137),(1184,1918659564040838266886),(1185,32340684347767820887670790),(1186,138555109056627),(1187,108203325485551235583762519),(1188,9150639008432972570679),(1189,71939720181062681064751242),(1190,2973999),(1191,1116998270905163831),(1192,132504104665257),(1193,83571004350519),(1194,11585073224686030372890),(1195,3121467),(1196,1071985919098314891),(1197,1071985919098216587),(1198,96718529974000387191210001),(1199,13872496541113814605880),(1200,1139543212648317098),(1201,105561236906039),(1203,136355885498548),(1204,139102986346675),(1205,9335174031210683580598),(1206,8191345281055680061587),(1207,1071952929991499918),(1208,11585073225236054728730),(1209,13355929156955450859567),(1210,3416427),(1211,1103514963975757970),(1212,1058470171944280203),(1213,599232500034115663481835536518),(1215,16980344941),(1216,38689574254271261716135983),(1217,1085497268072218825),(1218,14362140743),(1219,139104597156013),(1220,102816619380883),(1221,1080943079768596527),(1222,14020088508102268911676),(1223,83568722632727),(1224,7084252354570109820987),(1225,999917328870465671),(1226,14832730312),(1227,74962293218737005958660296),(1228,16443343048),(1229,1761484),(1230,2040012),(1232,1116998273120706712),(1233,38690238458685343312314418),(1234,8634112159971199967296),(1235,1914089222441615402),(1236,12322934004626560786446),(1237,1914056233065988110),(1238,5792971277609987088524),(1239,8486326530506415587462),(1240,15200693639618629337136),(1241,1094477526070509718),(1242,136353804820632),(1243,1094477526070542490),(1244,1040432681274703918),(1245,122060556279968),(1246,16980476117),(1247,8855504605810728960144),(1248,133605831188693),(1249,8043744303020015943879),(1250,16980541659),(1251,1094498968963309715),(1252,999919527894032538),(1253,1094498968359362743),(1254,999920077314203793),(1255,563016481593081912),(1256,4722789871818260496410),(1257,14161502355),(1258,3357685765020355543046),(1259,8634076146574324023500),(1260,11806479192865420607517),(1261,21542994014),(1262,1135037413930541228),(1263,1085497268072095913),(1264,13356005721448725102666),(1265,9187564047074940551344),(1266,106115221397657),(1267,27506272503542194532073478),(1268,4612194984016132948048),(1269,1671321),(1270,1085498366039498801),(1271,7626978365444732941555842754543641),(1272,76171219038350535756062928),(1273,134702725243050),(1274,515043509127709532471063355532),(1275,9335124487216131956941),(1276,1099011914909311159),(1277,15503966383),(1278,1085497818096238760),(1279,136902151184556),(1280,1085498366308745392),(1281,1085494518957400233),(1282,1035925232752582790),(1283,27918336094),(1284,4722789854223926640666),(1285,25569525854),(1286,71939757254709658328088714),(1287,100616656593031),(1288,824257699399393415),(1289,869291496448458889),(1290,15200693646216236204092),(1291,7121285486749355933850),(1292,837765199746654355),(1293,4722789853673566847002),(1294,38690090763120168722120729),(1295,4612194984015461744688),(1296,109413756493959),(1297,544999334170386526),(1298,623996742240588306150480822446),(1299,8486331036855090659496),(1300,1540294301392265303),(1301,4722911475605470371865),(1302,16175161566),(1303,13208413754460270772294),(1304,824256049930616982),(1305,71939720181063231424790694),(1306,116010826260627),(1307,1071985919098437707),(1308,8781690634856899731625),(1309,9187550532427431993513),(1310,1121529913046130869),(1311,15772475614),(1312,8966176093294126874824),(1313,8781695141208057888968),(1314,76473745663681218024734920),(1315,106115221586095),(1316,9187577558973266985127),(1317,1121529911972389045),(1318,896342341883292443312474710090),(1319,9298276039463033012434),(1320,8781713157805590659276),(1321,1932103070188789786),(1322,122060086575264),(1323,139104597409992),(1324,1085473625350701216),(1325,1949915),(1326,918845935957803149),(1327,1693481561586868340),(1328,1040432681274704047),(1329,1121528814205984976),(1330,96718234826095207838384153),(1331,101167352135815),(1332,132504104632497),(1333,626472622171621152804904214728),(1334,133605831123122),(1335,16175128798),(1336,76171219038350535755956365),(1337,1842040971433844776),(1338,3210111812980367835146),(1339,14631461015),(1340,1040432681274515591),(1341,195164521971718),(1342,1085489570752209041),(1343,122059549286545),(1344,5111766455038992325608414159487181),(1345,36574175471409690399072288),(1346,1085473625149415592),(1347,4929066279031579845472555744329754),(1348,13577380161132188532753),(1349,264944558653512676857186967592),(1350,75264635322574957228515506),(1351,869295894897696928),(1352,133603213631642),(1353,8191345281055680241869),(1354,8523395679382683172999),(1355,73450877617735296687448268),(1356,12953321521),(1357,4722929496601049923644),(1358,15975456864322930016288),(1359,12953321529),(1360,74960116007462272821067808),(1361,63145348290971402350547985950191345693),(1362,1071985919097937995),(1363,76171182144862937690120394),(1364,76171292834334579537576138),(1365,71939166783244619765596315),(1366,4243237584543737929815),(1367,16175161563),(1368,1139547609688015048),(1369,12550619187),(1370,12549775387),(1371,3039579),(1372,66498742309027761852973196),(1373,8966117539351071154311),(1374,139103053611165),(1375,37480832969660159670714408),(1376,132503232192657),(1377,96718677547955175890878481),(1378,132504104468625),(1379,106114953126033),(1380,1085498367919333552),(1381,8929264569304701395113),(1382,76171477315286115515269330),(1383,1540414696841625607),(1384,14832853207),(1385,9335169523209788121261),(1386,1139544311555875029),(1387,1139544311555596466),(1388,1504253958830006342),(1389,15906463915),(1390,1085496717980950733),(1391,106115020071065),(1392,15973703895),(1393,1085473625417711761),(1394,62871706699349633019265160),(1396,198465338834984),(1397,41875712506513727203578876721913847964),(1398,8670969634721742938251),(1399,1071983720075436198),(1400,8966180598543021744346),(1401,139104396075209),(1402,102816082534539),(1403,129205166907531),(1404,15200693613226860347424),(1405,73148203431966121018425546),(1406,1090000317138518221),(1407,1085489570752659616),(1408,96718677800186443045756969),(1409,4612109392530448449568),(1410,106114214731921),(1411,8633918497494803005611),(1412,7708107968796173888456230609363004),(1413,132505916858528),(1414,1135039612953878729),(1415,139102986576077),(1416,139104395952333),(1417,8855306450726129352848),(1418,599233709365916789913845137612),(1419,1094477526137757862),(1420,8929061901822569136274),(1421,1071984270166999254),(1422,1121502421899804825),(1423,1810641),(1424,1085496718383546573),(1425,101716906614956),(1426,139103993299117),(1427,1139541013624946888),(1428,96718788498638895130804256),(1429,8966117539901095518355),(1430,11806479192865622065184),(1431,76473745650164369345388712),(1432,139104932823221),(1433,139103993299149),(1434,1089973926376145066),(1435,1090000867967713355),(1436,4722888963654916227154),(1437,1121498024323219628),(1438,8633913996085943459883),(1439,119857236893723),(1440,599232500440088165882096926854),(1441,8892393620597372199057),(1443,71937986182618902122774670),(1444,111829881547431942942285874),(1445,1067475172176052429),(1446,1139547611231641815),(1447,53199119357155448965939336),(1448,1121529911972421813),(1449,1914087023150121030),(1450,139104933011692),(1451,139104127639767),(1452,73450729886136926427529384),(1453,4206335084795594637352),(1454,76473745663680668939780273),(1455,8966117539901095993546),(1456,8892389112049942503569),(1457,13651153627726985224245),(1458,1139539913106686152),(1459,14020088512500852293692),(1460,1842034374364004401),(1461,13208413748962376736809),(1462,72845455256526777952116878),(1463,136902151168160),(1464,1540294300586926102),(1465,139104396075212),(1466,139104530170069),(1467,9150666055327894225094),(1468,85768014356507),(1469,76473708765688922161709228),(1470,1040428282691272873),(1471,74962367014719950362837190),(1472,1094477524124123270),(1473,139103993233608),(1474,139104933011617),(1475,1121530463204679852),(1476,16980582621),(1477,1139547609822265504),(1478,1139544861915709645),(1479,139104530170037),(1480,139104530301109),(1481,1950089428668301334),(1482,72846562326917117336223944),(1483,14352084835742194417670),(1484,76473745654672369502519501),(1485,1139544862251368625),(1486,12953518129),(1487,138554908754100),(1488,9298280542513306992820),(1489,132504104591520),(1490,136355549880497),(1491,37783396502006285545832488),(1492,104575551798932480008347677),(1493,4612109392530448465962),(1494,32038674276311596202786826),(1495,102816082509963),(1496,8781474434036165386382),(1497,8154384218563153469494),(1498,114852675792881974466011165),(1499,1558304301117038618),(1500,1053912687723634770),(1501,11806479223652350337056),(1502,114859759342597481028821024),(1503,1747432393037717551),(1504,14832697501),(1505,1819489987075645487),(1506,120409073991837),(1507,16309305557),(1508,8781442908838572466311),(1509,1071984270165958727),(1510,129205167055002),(1511,133606435250389),(1512,8892402596458196713614),(1513,119861130453138),(1514,999920078253801619),(1515,136905372819688),(1516,8781695141208057569449),(1517,1630361895557619754),(1518,133603213615274),(1519,8670987650769452613770),(1520,1098993770350174322),(1521,106115020095641),(1522,106114483224721),(1523,133603213394067),(1524,8117409653533988520083),(1525,990879889489027212),(1526,1049465169229701263),(1527,38689094508320405579890717),(1528,1121529913046163637),(1529,968374537145409671),(1530,12550750355),(1531,11142342353119804006414),(1532,94905289007702009469853725),(1533,85770296074299),(1534,1103514961828012178),(1535,9150670557827942441133),(1536,1950085030084952078),(1537,1139547061408850093),(1538,1949791),(1539,8966135548799832473746),(1540,114852675792886373519163437),(1541,8486502191235264069766),(1542,69521425968616430548181126),(1543,1094498968963571890),(1545,6125438744705404038538038238920710),(1546,73450582456316567458594962),(1547,1040432681274695830),(1548,32644945066125572801159182),(1549,32644945066119525420056590),(1550,599232499111764944048062873734),(1551,8855274904080005603375),(1552,111829918476942290041921591),(1553,1071985917487325227),(1554,1878064824006098994),(1555,4722789847626051567654),(1556,11437499272096421175334),(1557,132504104665261),(1558,6369444173129812637842476311650351),(1559,111225640025577860217970735),(1560,8523413698179507732623),(1561,1080994218401956011),(1562,1080994218401956017),(1563,9187564047074940698790),(1564,139102986543277),(1565,8634058074443668545626),(1566,13651113095330943262770),(1567,139104597401805),(1568,1071985919098724522),(1569,9664061455),(1570,16979435613),(1571,76473413397078220452782240),(1572,55012618834602977764950150),(1573,2039903),(1574,105560699969583),(1575,1504258906229702670),(1577,1071959527463968938),(1578,13577380161131920097297),(1579,4722789847075960176654),(1580,1071959527463968941),(1581,8781492451183923945640),(1582,15435751495),(1583,9150454355355390812312),(1584,9298276039463032750258),(1585,1139547061408858292),(1586,13577452226972899672112),(1587,842272098110234792),(1588,8892118868581959295122),(1589,824256600088977543),(1590,9298276039463032791218),(1591,1085464278964977830),(1592,109420848037343917704527946),(1593,999919527357014163),(1594,8781690634858845749382),(1595,8966189605742276296870),(1596,1035945574924869696),(1597,73146875099735434166681735),(1598,1071958427885191337),(1599,1071983720074371111),(1600,995415378779332754),(1601,8634076146023963771018),(1602,626472622171621152805172674760),(1603,71937949244090909535092874),(1604,9335169526511208620205),(1605,1139539913509036205),(1606,15772401839),(1607,102816753819818),(1609,1085498367650988208),(1610,8781695141206178603177),(1611,224308023312483),(1612,132504104468526),(1613,1504261105521393734),(1614,106114953125934),(1615,999911827956801684),(1616,136902151151776),(1617,8670987648018593210506),(1618,1058473471284658342),(1619,129207314866386),(1620,1139544862318518449),(1621,16175194339),(1622,1139544862251368620),(1623,76473561182699992212930731),(1624,13208386729564038815782),(1625,8781483441785578791054),(1626,869297544567799968),(1627,1135028616763613340),(1628,9298158932127147884700),(1629,1121502421899878560),(1630,1071984269830963302),(1631,128651249983597),(1632,122609775304850),(1633,8781690634856295686279),(1634,8781442908838773792903),(1635,71937986160098704962502801),(1636,96217066512527),(1637,6494042137350181625991),(1638,1071953480082710663),(1639,1004399485672153223),(1640,130304208887976),(1641,8228076619823022727334),(1642,132503232192687),(1643,1067482316853862573),(1644,1085496717980590253),(1645,623997044361407791257462669479),(1646,1067475718978773158),(1647,8966153571994233585811),(1648,8781704123665549222057),(1649,13577348635934797389872),(1650,106115154485424),(1651,139104396075228),(1652,16980476104),(1653,1121528814205984944),(1654,1053963273782313164),(1655,914332989407846546),(1656,626472622208528154501192302766),(1658,136902151110825),(1659,16980582641),(1660,139104597450987),(1661,14630608971),(1662,111834567592453638510764082),(1663,132505379938449),(1664,136355549880488),(1665,16108036281),(1666,13355929156955920621615),(1667,133606435250377),(1668,1761304),(1669,71939831077705953421156518),(1670,121510666264714),(1672,106115154313262),(1673,119860794843274),(1674,599232499111769452597506064552),(1675,255044061059643067450268180494),(1676,120960977617050),(1677,1135033558256771143),(1678,101167351849095),(1679,1540348728023244891),(1680,75264635363083714307678375),(1681,133605830647955),(1682,75264635363083714307678358),(1683,74962256325246109491724454),(1684,12953329680),(1685,106113677533265),(1686,96218878664810),(1687,614090803521097051254200975407),(1688,9003105606939359002838),(1689,13872528070710124879897),(1690,1103480874954039442),(1691,8929296117045168758982),(1692,1121530463808970936),(1693,1121523862846480534),(1694,134155989352568),(1695,76171182144862937689718954),(1696,9150639029324163661929),(1697,133606435152087),(1698,15973621921),(1699,15503941807),(1700,981870491076845706),(1701,8892389086209204658342),(1702,120960977551514),(1703,130302598029450),(1704,1121528811319910573),(1705,12550594707),(1706,1053945129424298158),(1707,16980476123),(1708,132504104657065),(1709,968375087236792473),(1710,72846562340433964538658987),(1711,76171477315281164759916679),(1712,139104395952301),(1713,9335052421375286984909),(1714,623996742166819330510323900585),(1715,16175128791),(1716,130304678707373),(1717,14832820381),(1718,13577366650333239312401),(1719,12953518225),(1720,14905532195049333653533),(1721,73450729886136926427553966),(1722,56524108186546687029100686),(1723,842273747646120104),(1724,1089950282312196177),(1726,72846599211377172497481862),(1727,626470808782873712065391583446),(1728,8855473062466562695215),(1729,999920078253678739),(1730,106115221545129),(1731,136902151102633),(1732,981896331747737756),(1733,113643749955257346237980728),(1734,129205167063215),(1735,1089995916138832007),(1736,1099011914909573335),(1737,8191345281055143190685),(1738,6789226074074460078218),(1739,9187573052623585460403),(1740,7121285486199533084817),(1741,1094477526137757831),(1742,6899911046515666509959),(1743,788210208870621322),(1744,8781442908837565841546),(1745,8154424767462272884882),(1746,9335047916671852494986),(1747,626472622319213125292392915116),(1748,136899332292742),(1749,8781474434036232470663),(1750,1058470170803429546),(1751,118209782145048),(1752,76473450475233196665168082),(1753,76171182144862937689759914),(1754,131951059410991),(1755,999919527893614667),(1756,1826906),(1757,1094477526070419595),(1758,1040432681274720431),(1759,8523238036351483216022),(1760,601709892007997355495731306649),(1761,122603935866909),(1762,4612231017210527318076),(1763,1558374120105402394),(1764,76171514204273958687506601),(1765,8671010152272834715817),(1766,16309346410),(1767,15503081578),(1768,106114684625049),(1769,71939609680763665520124038),(1770,11437499272096421175318),(1771,136901614297260),(1772,824254950418882710),(1773,102816082665619),(1774,101716906573991),(1775,13355960682153648021546),(1776,1139547611231748280),(1777,11142315338119512449041),(1778,8486484121854260568154),(1779,75264524642109965081100456),(1780,9150620988537844391975),(1781,16175194158),(1782,1085495069049110694),(1783,1094495120403939478),(1784,233104854622302),(1785,11437787536558037327910),(1786,1139544311555645621),(1787,96718788444595699669393440),(1789,138554573168781),(1790,100953940049925980071526414),(1791,1080969473349263407),(1792,747786514375139103323181146126),(1793,8855301948225745174700),(1794,34759827421229969580310534),(1795,837769598330101899),(1796,106114617442449),(1797,12953444497),(1798,75264487577461392254812304),(1799,1099011913835569335),(1800,1117027412125221016),(1801,4612194984015461482513),(1802,5111781311830768621140243849298070),(1803,297140974715081595626671513649),(1804,747805852612901954708832616486),(1805,69521278372144197561409710),(1806,98967926202513),(1808,6863017558368784269427),(1809,222109000056931),(1810,37783396502000237560561704),(1811,102816284008587),(1812,842259452384067718),(1813,63145794043468081231188187460934246448),(1814,62481180045575623294736281731837919280),(1815,6125540256393235927987932551790632),(1817,1914089222441812010),(1818,8781474434586323828871),(1820,1085498367919128721),(1821,122056328028305),(1822,1657386792259166225),(1823,8966135553199758000274),(1824,1396207697397170198),(1825,517286689427102108695301729244003095109658),(1826,16712081617),(1827,16175055023),(1828,4827792911429812183138106617438374),(1829,544755279328478220417351524496),(1830,1121528813266370720),(1831,14027006097),(1832,122060555886737),(1833,139104933011676),(1834,38689869402176441069002778),(1835,1139531664957284528),(1836,13872496542763753201720),(1837,37783101250491923128770592),(1838,891425031574052344718489354278),(1839,102815746121755),(1840,16711917787),(1841,1121502421631434912),(1842,128452980529038364334481425),(1843,1121518366965891229),(1844,61479310120983581885907971940762877992),(1845,9335174031210683621558),(1846,11142099159290017587238),(1847,950361788171845811),(1848,1085497268340654256),(1849,1139543212648169648),(1850,16980476061),(1851,16174817433),(1852,1089998668676251814),(1853,73451025250240728497700998),(1854,8781713157803979694253),(1855,1071985917487882413),(1856,11585037196439035723823),(1857,623997044361407791257462661287),(1858,139104060121269),(1860,1139543212849725616),(1861,828762948696744074),(1862,131957033582760),(1863,1139544311555612853),(1864,13429788193594314154028),(1865,4169387534761486311456),(1866,7261399777570449922909246547361830),(1867,16175128795),(1868,1085495617529675945),(1870,9187564038278176047261),(1871,869293695404605585),(1872,75264524651099022461124785),(1873,74961592134360418762358936),(1874,1360122824748253201),(1875,8228076619823022727303),(1877,130304678666394),(1878,130845172359183),(1879,9187564047073396924585),(1881,8228072111824878878862),(1882,76473745663672971553325268),(1883,13651730088478953324594),(1884,599233708074473546525510582444),(1885,16980533461),(1886,9298239962829606625341),(1887,981887534513750154),(1888,6604510890821396422682),(1889,8929264565456276480169),(1890,53175245572228331539964286925090848782),(1891,8966171564952132108460),(1893,102815948316811),(1895,62870525914072482363588744),(1896,119857237680263),(1897,6490995067489639504846907622416416),(1899,8966176068550148702342),(1900,134702188298408),(1901,9298275991627162460221),(1902,119859250946183),(1903,66498483964537087903039633),(1904,36574175430877293685628960),(1905,601707171445247327774319198361),(1906,1040455773703315625),(1907,13208413754460270772311),(1908,100615582834826),(1909,11438017184404234190895),(1910,133603213615258),(1911,131945757810735),(1912,1035930174715650106),(1913,13355924648408021164079),(1914,13651108582384393183282),(1915,111829881506892948957519927),(1916,9003105606937009897652),(1917,133044866834483),(1918,9187573055923462537397),(1919,1121529913448792245),(1920,74962367014719950362878150),(1922,108203104088588605979025455),(1923,111834936590322284357967927),(1924,132504104632480),(1925,7626800101776696917023053826572344),(1926,7626800101776549144912080545464376),(1927,11142914386695384031279),(1928,69823805015474982675021977),(1929,1139544862251368629),(1930,15975961310911032246286),(1931,11142887365099632590862),(1933,1085473625149341856),(1934,7121285486749557317782),(1936,1080963428250927248),(1939,102816283771014),(1940,8486371569801828384942),(1941,1139544312495554741),(1942,981887535050621074),(1943,106115154313361),(1945,954862089062776981),(1946,16308322406),(1948,54407565547911714012545164),(1949,73148720008353628869181578),(1950,8965959893569615552647),(1951,7121285486749557293206),(1952,1135043461848514770),(1954,73148203431966121018425504),(1956,9298212957725321977899),(1957,1085489570752233625),(1958,9187568552321285021865),(1959,9335174031210079535255),(1960,4722911480553876996152),(1961,5132063721132004328706643934478509),(1962,76171219038350535688724649),(1963,76171514204247570341306537),(1964,11585257889863274291250),(1965,4722875446808451342353),(1966,103371644061172647825432598),(1967,1360166255524700202),(1968,38690238436166247341867100),(1971,1139543762806513837),(1972,1080995317913796655),(1974,1053939631262097546),(1975,106115154485408),(1977,626472622208523650350869545137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573788,get4 s2573788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a1408a85b11809 0xb346df8292822b 0x156c681815b02b2 0xe246528473145a) (w 0x1a146a18115030e 0x1426c811b01be 0xdd208ac4dd1896 0x27244cd429388f2)) (q (w 0x2baa166c42d09b2 0x209425e84bb0526 0xb3402b810d0946 0x13644e389cb0012) (w 0x141a149c42d022a 0x46c2168293194e 0x45400442cd89ba 0x1a1606e8c0c8b3b))) (q (q (w 0x46c08a84d90b3a 0x12fc2d7459d89ba 0x119c6b1899a8f4b 0x3d4a412c4bf09b2) (w 0x136433085ab02ba 0x209408d4865897e 0x2546728154904b 0x5d4107889d02be)) (q (w 0x454602897b1166 0x43426c84bf09f2 0x353423b8113009e 0xee42d283e507ba) (w 0x12fc432866106de 0x45426c88251816 0x312c08d82cd0b3a 0x83e1dc84a2821b)))) (q (q (q (w 0x169626c84671336 0x1d4439e891d13c1 0x209633285830b92 0x128c3ad841502d9) (w 0x20942e483ab0ea2 0x199426c85330c12 0x17263f387e30b06 0x20962ce85a50235)) (q (w 0x11d43f4860911d9 0x2094605841510cb 0x1f9408d811509b2 0xb343f3810d0fd6) (w 0x46c56887e10fc6 0x36b42d2897a821b 0x2bb42518d4d00aa 0xef4284811509b2))) (q (q (w 0x46c2ce810d059a 0x97612e8094821b 0x137408d8ad10219 0x5744b389c4821b) (w 0xdcc1eb8afa859b 0xee408984a6877b 0x16944cd8c1d0b3b 0x45426c86850012)) (q (w 0x43465582930b6a 0x1374568811b09ba 0x3852086cc050236 0x44405b84010452) (w 0x128c02b800901ba 0x45426c842d094a 0x57a06ec11b021a 0xb34589839b1596))))) (q (q (q (q (w 0x46c08685b70b76 0x13e40a580dd02a6 0x10bc4b6422989b2 0xa4e26c859d0012) (w 0x16dc0a982290805 0x13e408685bb0faa 0x46c26c899b0526 0x22dc06e4229822a)) (q (w 0x184c3f38173085a 0x14f44e287eb0c12 0x18f431f86070a7e 0x1af439e885f1252) (w 0xd8437686f10de6 0x8a43ed822f05e2 0x13e423b81330f5a 0x454158866509b2))) (q (q (w 0x1f94244811b0a1a 0x1f8c2dd87d50fd2 0x21c206ec10d0b6e 0x5ce21684650a16) (w 0x275a06ec0dd1809 0x2b4408d420f841e 0x137408d847501ba 0x8a626c8a6e81bb)) (q (w 0x37606e839b821a 0x266c20382930805 0x27ec2db87d508de 0x37408684d90cd6) (w 0x45426e811b0736 0x456587899a821b 0x43608d80dd021a 0x43425e84bb0fd9)))) (q (q (q (w 0x3b0a06ec0dd09ba 0x3743eb410d9472 0x1f640848bfa81bb 0x272410782930012) (w 0x136443881730712 0x2384329899b08e6 0x1eb4172863d0eda 0x160c06e811b08ee)) (q (w 0x182433287e50fc6 0x58429541098fd2 0x172c10383890a62 0x310c20182310526) (w 0x29943ed81530f22 0x24a408485bb0faa 0x1dd43b986f50d8e 0x1fac30485830c7a))) (q (q (w 0xb94099899b0cca 0x1fa408d84770f5a 0x4263f287e301ba 0x3c3c53281530fb5) (w 0x1b8c36e88cb0dda 0x37418b81bb12aa 0xcb2107c7e50266 0x1f642ce81d90d6a)) (q (w 0x3ec2dd87d5041e 0xf5c5a584a702e6 0x8a408482cd0cc2 0x13e43f387e30a16) (w 0x11dc3d6899b08e6 0x42608d847509b2 0x17bc27d8add16ed 0x182431e876b0eb6)))))) (q (q (q (q (q (w 0x38c3f5841508ca 0x199408485b71706 0x266c239846f0fce 0x1fa423b87ad05ca) (w 0x42606e811b08ea 0x159c2da89430fa9 0xa4c1d587250016 0x9bc20a87d90946)) (q (w 0x30f40b6826504da 0x1cbc39e875b16d6 0x1fac304863d0ed6 0x266c23986651622) (w 0x136423b87ad05ca 0x37408d84750fd2 0x1f843f387e309fa 0x17241f4892c8017))) (q (q (w 0x257c3b5872f145e 0x46c23b87ad05ca 0x1f9c3f184fd01ba 0x16041f5856082db) (w 0x28bc0b687eb0cc2 0x257c3b5872f0e7a 0x1f8c27e800b0fca 0x11dc3d682e50fce)) (q (w 0x37408d84750fd2 0x1f6a005c1090fc2 0x16e43ea8a830eaa 0x257c3b989290cd6) (w 0x14240058add0fca 0x1eb417281090fc2 0x13e423b899b0266 0x1fa406e866509b2)))) (q (q (q (w 0x1faa005c11b08ea 0x128c33084151346 0x1eb443983dd05ca 0x11dc237899b0fd2) (w 0x46c33284d908ea 0x33b2084c0dd0fce 0x1dca0b6c4d91526 0x16ec31e87d51cca)) (q (w 0x1f845bb860905ca 0x219423287e90f5a 0x46c332847508ee 0x1f9c3f2841501ba) (w 0x24fc28587e307ee 0x5b421384070f22 0x1faa0b6c00b0236 0x46c0b68173822a))) (q (q (w 0x310c5fb416d8016 0x7443ba87d50d8e 0x15f43ec863d0362 0x182417287e50f22) (w 0x24fc20383dd04da 0x42443987e90f5a 0x11d423b846f1336 0x3743f3811b0cca)) (q (w 0x2c0b9816d0016 0x2a52005c4dd0236 0x2dc15d80090192 0x18f4303860104c2) (w 0x1d1c3a086db10be 0x1eb4172866509b2 0x1f9206ec0dd08ee 0xeac06e89e10452))))) (q (q (q (q (w 0x10b425284a300ae 0x13ec28384d90016 0x1fac4eb8373149e 0x2c21687e30fd2) (w 0x275a02bc11b09b2 0x2c21680571ac6 0x263c3ee405789b2 0x312c02b811a81bb)) (q (w 0x15c6a1800a80af 0x310a005c4dd0236 0x2b44005405782a6 0xdb2005c4dd0236) (w 0x11bc5c1410980e6 0x5b61b98a968237 0x26320b9c23b1511 0x151458d420f8696))) (q (q (w 0x37b40ce88c88453 0x5b2149cde70a8a 0x27fc1b342cd926a 0xe6e2c98a5086db) (w 0xfa63d881370f89 0x1fda1f5c00b0d1d 0x19b44284401929e 0x342c2ef44038ce6)) (q (w 0x10be0058aa0884f 0x213a25dcc430fa9 0x1f7a25ec66d0cde 0x137620a84d99772) (w 0x2c0a295c00b1111 0x276c594459d8016 0x2edc00587768b4b 0x4041a286e48b93)))) (q (q (q (w 0x28ac3e146658016 0x1ad600587d10f56 0x1fe2332c3b10cc9 0x199441b87b51456) (w 0x1f4236ec00b0d6a 0x1b7433688370cca 0x1f242c1877c8dbb 0x1b9600584bd1066)) (q (w 0x15945db831d1319 0x1a3c3a1871f0ef6 0x160c3378df11112 0x1cfa18ec3b10016) (w 0x3b0454346f39532 0x270426b47258016 0x1cbe578850507c2 0x315a39ec2571975))) (q (q (w 0x27f23a3c00b02d6 0x16c42f085df0aa2 0x1d6e1ed877e8eab 0xf6e1ed83e11179) (w 0x1d6e1ea8e7f0eb5 0x1db63e7831d0f99 0x1dce1a281010e49 0x1c9619e8b790e49)) (q (w 0x1f923bac4e3147d 0x16e43ea4777997e 0x100e20188568efb 0x1c9447e87730f8d) (w 0x1692392c47511fa 0x20543e482f1026e 0x12b439288370f6a 0x2c23a88fd08ee))))))) (q (q (q (q (q (q (w 0x1dcc3b645a59ad6 0x27c2392ca6f097a 0x1b9436e85b30a62 0x20c433681bb017e) (w 0x12b43978725106e 0x1f5423b847509e6 0x1b7600585a513f6 0x1f543e685890b51)) (q (w 0x184c72388bd112e 0x14cc31e87cf0c2a 0x1ad44ba876b05ca 0x1f443e587ab0f86) (w 0x2fc3b98a070d1e 0x199442445a98016 0x391c45e87f30fa2 0xc5c2d484bd0cda))) (q (q (w 0x22f42c488308b53 0x14ec29c8833117e 0x18fc7a886150c26 0x1dac1728bb50caa) (w 0x281c34787f911c2 0x20bc3368345017e 0x16a441b87b50f92 0x266c36e83c507c2)) (q (w 0x11dc23985a51ad6 0x2c25684f308ea 0x16961218cba8a77 0x2a3a2d4c58312e5) (w 0x1ad60af86658616 0x14ea36ec3b113c1 0x371a29dc7eb09ce 0x1c64372c7df16f2)))) (q (q (q (w 0x20dc33a88148e4b 0x1dfe117835a8edb 0x1a343f181bb064d 0x19cc42247c38e42) (w 0x19cc41947c99092 0x19cc3f247ed906e 0x9442f148258fd2 0x2104339883c90cb)) (q (w 0x222651787e090e7 0x230244bc1471c11 0x1684432489d88e6 0x14ee44e853a913f) (w 0x1e0245bc2551975 0x19d441047818016 0x289245fc8fd10ae 0x293a466c9f9050e))) (q (q (w 0x112c537850709ba 0x137645f84e3095a 0x3b6a467c4fb0db9 0x2c75e8bb31dc2) (w 0x1eb409b87c091db 0xd2c3f548fd8fb6 0x1f94505820e925b 0x257e00587eb0fc6)) (q (w 0x1de44ba86071499 0x25961d88a071ec2 0x257c3e987cd0f9e 0x12b400588bf0fb6) (w 0xf6c4cd44dd89ba 0x25b629d87d892bf 0x23b647687af06b9 0x206c40b84011ea1))))) (q (q (q (q (w 0x199c37a88ed103e 0x26ba45fc00b117e 0x18044db8a771da2 0xa1c4668a250ae2) (w 0x138c23b88bf0cd6 0x25b447787d512be 0x11bc26b83e107aa 0x137665b84dd0e5e)) (q (w 0x1f7c26e847711f9 0x105446785fc89bb 0x22fe00589648ae3 0x1364466c66d0fd1) (w 0x23343f548cf8fd6 0x293c20a88ce919b 0x19ac2568cab08de 0x12f420148cf89c6))) (q (q (w 0x1f8c45f87e48807 0x233c25684030fd6 0x184c13b48bf8fbe 0xaf429c829b013e) (w 0x5ac43788a310d2 0x1ee441e87ff05ca 0x2c33386db109e 0x1ac46b8865684ef)) (q (w 0x14fc30a8613174e 0x21bc43487cb0a7a 0x2c347877b1ea2 0x179413b84ad153e) (w 0x100c697427791de 0x9dc3f5429b8016 0x14ec14d84770fd2 0xf8447787d5078a)))) (q (q (q (w 0x100c1fd84d707aa 0x14ec3ec800b09c6 0x137465b895f08de 0x1f6a13bc8bf0e5e) (w 0x205214dc7eb0ce2 0x1f921fdc8390ce2 0x5ac3ca44dd8cde 0x2c54d453b8f3e)) (q (w 0x9de23a82768d1f 0x2e02358c28118cd 0x2c361472f95ea 0x1e562718e468d87) (w 0x1ac619886b1065d 0x1cba45fc1851791 0x37c4d9472f9172 0x15471448cf830e))) (q (q (w 0x27ea476c8851522 0x35ac13b495f89c6 0xe240c2852e84ef 0x1b743f243898b76) (w 0x57a4b2c7eb0fc6 0x87c629496d9d96 0xf841ea88ee92f7 0x25f645a8eea91df)) (q (w 0x267e22284511c1d 0x268e41e816b0ffd 0x1d6a4d7c2571cc5 0x2c3c3475b8b62) (w 0x9de44e82768f0f 0x2f6a3b0c00b0ec1 0x341c1ba49b78362 0x1f0409c8790938f)))))) (q (q (q (q (q (w 0x25ee4bd83609393 0x275e6568b9b18bd 0x27424edced1065d 0x33ec3f149d18016) (w 0x27f61258ec693e3 0xcb4629828111c5 0x6945ae48e383a2 0x28966dd8a909417)) (q (w 0x116a250c4a105a1 0x2c248445b8016 0x123e005848e8923 0x117a246c00b0919) (w 0x2c230445f8016 0x1176005845c88c3 0xfc2249c00b0925 0x2c1f943f18016))) (q (q (w 0xfbe00583ee87e7 0x1c3a1fac00b07e9 0x2c42d470f8016 0x273e00589ce90b7) (w 0x2872445c00b1115 0x2c4344a1d8016 0x199e005866690d3 0x1e22503c00b140d)) (q (w 0x2c50d47898016 0x28ae0058aa29437 0x2b6238bc00b0e2d 0x2c5d54a398016) (w 0x293e0058ba8949b 0x7324f4c00b13d1 0x2c59c41cd8016 0x2a260058bee950f)))) (q (q (q (w 0x1e12511c00b1445 0x2c6e247858016 0x1b7e00586de951f 0x37c2549c00b1c25) (w 0x2c7214a958016 0x26060058980952f 0x396a50fc00b143d 0x2c6134a998016)) (q (w 0x235e00588d69537 0x282254fc00b1a2d 0x2c7704a098016 0x2a8e0058e929543) (w 0x3d4256cc00b1ca9 0x2c7b04add8016 0x2bae0058f5a95cf 0x21ba576c00b1eb9))) (q (q (w 0x2c05f486f8016 0x24ce0058932817f 0xb2a005c00b10ed 0x21de0af8d77191e) (w 0x21dc0ba8c7d059d 0x846d54af18cd2 0x2ce65cc899c9607 0x1cc5a2c2190fa9)) (q (w 0xc345d04b7780de 0x2e06321815b0aa2 0x2e1c6eb81a50621 0x141c2a28d390bc2) (w 0xc4665585a30b2a 0x2e662408a450535 0x1cd45d4c71308bd 0xf9c025857a8e6b))))) (q (q (q (q (w 0x20401680090776 0x9f4141818b00fe 0x92c128803d02be 0x15441c58b9904b6) (w 0x177c53185db0a0e 0x24fc4ce8cab0622 0x120423a86010bfa 0x3743eb402d890a)) (q (w 0xeac62e83f4807b 0x1c1410281b10af6 0x117438a87110d8e 0x1f5401e87dd1886) (w 0x11d412d824b1d42 0x204a025c21f090a 0x116a040c82d0ce2 0x346c42180dd8dd6))) (q (q (w 0x31e406e88168317 0x12c040818b0ce2 0x2f5c2ca85310bbe 0x32ac27d84750a0e) (w 0xfea025c99d127e 0x1d0c2b083b11d2e 0x376068845d0e22 0x62e3d988190fee)) (q (w 0x212c3df80dd1005 0x375c040818b0ce2 0x14142c085a3170e 0x12c53185451a72) (w 0x13ec2fd893f133a 0x1204522848508ea 0x8a2025c02d082a 0x1e3206ec4750b66)))) (q (q (q (w 0x62e23a804b14b6 0xd8c4ff85a30bc5 0x1b6c15d87d68623 0x20401e845d0e2a) (w 0x24fc27c899d0622 0x98424282d30c8e 0x1fda188c47509c2 0x205a1c5c8030ce2)) (q (w 0x116a1ddc8430ce2 0x19c463c43e79216 0xeec0b583e71a36 0x174c1b280810716) (w 0x11d418886490a62 0xc4638283f48103 0xbfc32485d30d29 0x16d43ea80810536))) (q (q (w 0x17fc3c680dd0316 0x11d401684150096 0x1f52016c481148a 0x5ac36a404b8496) (w 0x37653483648103 0x3720c5c5a310c9 0x1204522829b0c3e 0x1f9c23e802d0c8a)) (q (w 0x6944ee85e2805b 0x2e4c38a40dd82b2 0x31743eb846102d6 0x52c42c438b8fc2) (w 0x1e3432283668777 0x2e2414d866b1956 0x13d423a847d0fce 0xb4730802d09ce)))))))) (q (q (q (q (q (q (q (w 0x380462e870e805b 0x3ca43ee803d0fb2 0x19245cf82a713e6 0x178c0ec821f06c6) (w 0x1f5462186430316 0x191c2e983648317 0x10144e68f450316 0x2bec58a83d70772)) (q (w 0x2354730847d08ea 0x17942d885b30b6a 0x62e52d84e1005a 0x1b321dcc023031d) (w 0x26721f3c37d0e6a 0x151467585e107ba 0xda46a285de87f7 0x27fc47845a383de))) (q (q (w 0x8c10c85a30bf7 0x190c46483fb031e 0x57c18488f0831f 0x23240c782170b46) (w 0x1754528418f8c86 0x2fb410c45a3880a 0x71c2ee85d598de 0xfec0c785fb0b2e)) (q (w 0x177428485a2831f 0x209a1fdc5df19d6 0x208a2d1c3b11bfa 0xe2a2eec82f189e) (w 0x17ee3ee87df083e 0xbfc16580c908b9 0xc8c4b882610fae 0x1c8438d868d11a6)))) (q (q (q (w 0x2de42598345149e 0x1f043f587d9083e 0xb40a586430fbe 0x1b5623a87dd0316) (w 0x382375c4750fb9 0xb2c0bf8d9d1aa6 0xbfc6a88f4d1aee 0x1c460ec89f28e1f)) (q (w 0x1c422e9c5d30cd5 0x13bc2e9864917ae 0x17945c0815f06ca 0x1c36a8c2b005a) (w 0x52c4ed86d51e4e 0x1922388c6d50316 0x57c15384ef0ba6 0x2e0461583650e22))) (q (q (w 0x17ea2e9c02d0bca 0xf40168cd119d6 0xc241b18b3505a6 0x62c3ea85d3061a) (w 0x179436a84750e1e 0x63a0c5c151005a 0x1c3c0c5824b0b6a 0xb42f286d508ea)) (q (w 0xc2459a418b82a2 0x27fc1b2418f86ca 0x17ee26e87ea8ba7 0x174a36ac1611cb9) (w 0x1faa0c7c18f038a 0x36246d645d38cde 0x87c4dc471183a2 0x8c44dc473585a6))))) (q (q (q (q (w 0x1cd41ae4865843e 0x14ba39ac35f1bee 0x2af4098490b8a16 0x1a16272868493b7) (w 0x20fa522c5b517a1 0x10c469c483f834a 0x1c0704a5b85f2 0x29437c40e18006)) (q (w 0x64c10140a5887a 0x278e2d989e2887b 0x5f42a48301035d 0x298c0f989e2835f) (w 0x6ec596858e8603 0x15060cd85408b1f 0x3b1221ec43d1c5d 0xd6a55ec6f50d8e))) (q (q (w 0x19fc0ab82d5066e 0x58c0b481b30372 0x1bd43638207040a 0x2e1e1f5877a9703) (w 0xf742be4b938cae 0x2eae1f586ec9733 0x19c09480f30135 0x16041f589b081e7)) (q (w 0x16e40e8896e8253 0x26c60dd8a1a92df 0x15f25d9c34b1bed 0x2dc440a4bb98936) (w 0x1abc1608e269793 0x2fb6304882097a3 0x28a25f7c3030595 0x14ba5fbcc4f11b2)))) (q (q (q (w 0x182431e4bfb8306 0x303620f89d0980b 0x1c42608c2f70595 0x30762708ca315ea) (w 0x1182613c8b91dad 0x22d446982bf18fe 0x19a41fd4c4b8cd2 0x13b459c43fb89c2)) (q (w 0x124a59cc66909ce 0x19dc3f24c51883e 0x33dc3f44c578fb6 0x31f627e884898cf) (w 0x1f943ed8b3911fd 0x19c43f587db0cee 0x81c3ea48ff8fb6 0x31fe6478b349673))) (q (q (w 0x2062648c3ab18a1 0x204a653c8490cea 0x267442049039206 0x1fda33ac8170cea) (w 0x24023d9c7b301a2 0xaac2184cb788fa 0x79c0f183248863 0x10063d784009977)) (q (w 0xdd44cd83a51635 0x2c5625f8b148f5f 0x1c6433084ad0919 0x2ab420f870d0b02) (w 0x2c543b683b11452 0x23fc4cd86751206 0x2c4233acca70536 0x16cc3d7476d899a)))))) (q (q (q (q (q (w 0x1db45b986750a16 0x26743f38cb70536 0x240214dc29b0eda 0x315c14d85e5005a) (w 0x230427b88a68537 0x12fc13b4675897e 0x23fe1f58af88f5f 0x1182480c41f091d)) (q (w 0x164c6744903883e 0x2ab609d89329453 0x2be62ba83d314a1 0x315e2da824118b1) (w 0x1d6e2d0875b0cc1 0x31662f8875f0f0d 0x1e22653c8ff0fb5 0x54c1b44cb79252))) (q (q (w 0x19407b809a997f 0x33a60a9836a81ef 0x18dc5438bcb01c9 0x1c4c49485cf0a62) (w 0x19a420f852b0f12 0x1dce25987729797 0x149a60ec5051839 0x19a46938c3110d6)) (q (w 0x33ce0d88bde90d7 0x239633488e50435 0x1182674c25519d1 0x2e344ce4cfb8e26) (w 0x5842904b8d89ce 0x2f6c4d988450fde 0x6c40e281251a92 0x2d5419684eb09a2)))) (q (q (q (w 0x13844748d690cc2 0x1c843638287065e 0x13ec3f5871d0e86 0x1fbe5d587348e43) (w 0x35a433084ad1b8d 0xcbc07d87210fd6 0x8bc47f4721850e 0x1c846918e3e9757)) (q (w 0x1384143832f1b72 0x37fc54d472189c6 0xbfc04b829b0faa 0x6c40f581ed0106) (w 0x376c63184e909d6 0x146b4866117ea 0xb440b082cb000e 0x2c63f5832f0162))) (q (q (w 0xa6c20182ff11cd 0x107c2498719140e 0x20b442588550762 0x215619780fb09c6) (w 0x23a46b48da50cc1 0x1c8427080b110aa 0x2c627087df065e 0x2156268814b1185)) (q (w 0x1f52092cb6f0249 0xcfc69388250ea6 0x7cc1b286950582 0x54c32f86610c0e) (w 0x142c334812509d6 0x1362058c0b10e42 0x281c20f875d1d6e 0x49614d87dd0fce))))) (q (q (q (q (w 0x2edc4138c0d108d 0x1c861308124867f 0x281a2d1c5a307e1 0x309620f88e9984a) (w 0x192c05881251b71 0x5640ae84e309c2 0x49617d8d848163 0x7444f988e31669)) (q (w 0x238e32f8669164a 0x15cc09282eb06c9 0xbae0a58f6e824b 0x341e37482811b1d) (w 0x1e22687c29b0f01 0x2a743334d178e0a 0x34be5c3898c953b 0x351603d80350131))) (q (q (w 0x27aa4d3c9a70f11 0x3b7a6a4c4e71dbe 0x2f047a54d51899e 0xa6c2954d638e16) (w 0x15242d985e09ae3 0x19c204809a9af7 0x71411e8c528813 0x363e1848efe9b0b)) (q (w 0xd926d2c0250719 0x1d0c3c44dab8612 0x19bc1f58a149b5b 0x127c21a4a158b06) (w 0xcbc3028a6d0172 0xf4445449f8502 0x8641dc82169b77 0x2eae33b8baa8773)))) (q (q (q (w 0x39446e2c4831181 0x31fc0f78c629bdb 0x7cc5aa8c7e9be3 0x1b6c3334df983d6) (w 0x27c33e4dfd8572 0xa6614c867c9c03 0x19f60e885b912f5 0xdd2709cab5057d)) (q (w 0x54c4e6816d1376 0x5743148cac9c2b 0x181c2c087289c3f 0x389e4f9865c8e53) (w 0x230426485471925 0x14a41cc8da48a8f 0x15240bc8d7b0436 0x5146b143998b6a))) (q (q (w 0x358e1598e5c8a53 0xdee341837b0dfd 0x34e26d2c2e510d1 0x392c0764b9f973e) (w 0xeee0a583bb06ce 0x38a642c873d1cc5 0x368a4d3c3b1134d 0x368e19786051a46)) (q (w 0x10d2718ccff0bc5 0x38de22284990172 0x390e19681d10a0d 0xfc26fec2dd1bf9) (w 0x16c44844e4b8756 0x1d5a72ac28102ba 0x1f7c3f187e7083e 0x8244578c1e8eaf))))))) (q (q (q (q (q (q (w 0x345c37e48af840e 0x1bb43b589ee8dfb 0xff41fc86fe93df 0x396e5b887f887f3) (w 0xd9c732c1a51275 0xcec6874e8786d2 0x14aa687c3530272 0x276a749c37d1752)) (q (w 0x2e4a047c039011e 0x18243c249db867a 0x3a5e1b3829a8f0b 0x46a74dc50517bd) (w 0x33bc252411b88e6 0xd3c3404cef8946 0xbfc201434d869a 0x87c47f434f8536))) (q (q (w 0x239e473815e9d53 0x159a758c29b140d 0xb7c4024dad9b5a 0xa6c6534eb7901e) (w 0x3af63618206994f 0x24b43e04ec182c2 0xc1c0af492d8f02 0x3b1639986cc9d87)) (q (w 0x80a50dc26d1435 0x36d41024ec7845e 0x19bc2954ec98d8e 0x3b561238b7c9d9b) (w 0x3752092c2f50249 0x3b5e068845f0d16 0x276c32984410c2d 0x185e1f5877b067a)))) (q (q (q (w 0x320a572c3d315c9 0x274e003811113a6 0xcbc7b686950521 0x11240974edb8662) (w 0x3b7e08b83308893 0x3b86268814509f1 0x3bae32f89f31669 0x328a04ec09d0001)) (q (w 0x91403c8b7d0a12 0x265277fc96f03a2 0x2e0a1d3c0f9074e 0x249a4cac47f0906) (w 0x13c1984f03963e 0xa1c7468ba09e1f 0x13f462c4e8d84f2 0x3c661d88dac98b3))) (q (q (w 0x230433083ff0251 0x1e445d087e50902 0xa6c5d881a7048e 0x2394581821f1276) (w 0xb1413c82871d4e 0xb0c334882b1a3a 0x3ac43ae8cfc91cb 0xdbc4ce4bb18fce)) (q (w 0x2c946b080b099fb 0x1f7474987e08163 0x28ec78fc29b1d4f 0x189c5b24a3b8a16) (w 0x57c3598a3b171a 0x9e413088c10162 0xb0c33480df0192 0x37fc7af4a3b850e))))) (q (q (q (q (w 0x19a44958af896cb 0x24ac27780989257 0x199c0d886c716ca 0x15342a8850917be) (w 0x2e842708159034e 0x1f5414d8279050e 0x24ae63287e48aa3 0x37fc14d87891252)) (q (w 0x7d42be4af98a62 0x13bc04c80911a26 0x2f7c2848b9f15f2 0x6c2a8815f0396) (w 0x28ec5d087d51a3a 0x138413c88e519fa 0x246143882b0586 0xefc6c4814915c9))) (q (q (w 0x2e7c57c80911cfe 0x57c0e58bdf0a12 0x6c68e87d50aa2 0x28ec5d084e10cd2) (w 0xa1c41588e519fa 0x2dba048c2790586 0x2a4a048c09109de 0x210c41e879f1b02)) (q (w 0x174c57545519076 0x54c3ea87910fca 0x14bc78f870f16de 0x2e8429880910a16) (w 0x32413c82871476 0xa406f80d9058a 0x239416186691056 0x16ec78f409199fa)))) (q (q (q (w 0x28ee27a866091cb 0x19ac1988edb0ad6 0x7cc2b485aa95cb 0x128e33084a307ae) (w 0x1f8a2b4c2c306c9 0x1f943f587911526 0x1c3c7ab8e8d147e 0xa1c41580d901be)) (q (w 0x15a41618d99043e 0x25dc2514af98122 0x19ac57c89c5097e 0xa1c3878091050a) (w 0x15a441580d901be 0x2b947ab8a168947 0x2dbc0a584a3022e 0xa141438a470ad2))) (q (q (w 0x128e161809104f2 0x172a2b4ca7f1339 0x1c3e3f287eb0eee 0x29724bbc37d1205) (w 0x7b40ec4a1787b2 0x23943ea41ed812a 0x1ddc49485cb045e 0x1f943ed87eb0f12)) (q (w 0x128c14d80df0192 0xa1c5d085311056 0x24433582790586 0x20745e4881291cb) (w 0x230461c8ab094bb 0x39e42a6854b02be 0x2b962668c389563 0xa1c4728ab11e3d)))))) (q (q (q (q (q (w 0x37c16280c904f2 0x239641584a30052 0x267457cc4cd1665 0xa6c6ff892a9667) (w 0x37ec1ec857c9793 0x2f2604a8bc89873 0x30e45e483d31731 0x1f6c777892c87a7)) (q (w 0x6c45b2856911fa 0x1e24363892907a6 0x14c43ea829b0cce 0x2ccc5d08e8d034e) (w 0x2394162887b147e 0x36400d80910946 0xb0c143882b1a3a 0x32dc2e7409184f2))) (q (q (w 0x246048899c87a7 0x9e41438b9f1e3d 0x128c16180df0192 0x24467b80911056) (w 0xb0e2d98c368123 0x1172251cc3d0f99 0x1f52472ce93122a 0x7545dc4915948e)) (q (w 0xc1428da8925b 0x256419840918122 0x2e6633481d5148f 0xee00180630075) (w 0x2e7e1678b9f0319 0xd743f5834b0f1d 0x24cc10f86ed0076 0x372201dc8ff07d6)))) (q (q (q (w 0x144787478f8606 0x55401d87da80a3 0x191c2f0403b84a6 0x23f4722803b0cd2) (w 0x1f54028815f12da 0xb4c18282ff0536 0x1e3c0018091173e 0x177a01dc28704f2)) (q (w 0x31a41208eab1c8a 0xa1401d81cf15e2 0x336a01dc6690122 0xa1c3578bd10306) (w 0x2cec167405184f2 0x3a0a0aac09104f2 0xa1c0aa82c11b7e 0x8bc38741558122))) (q (q (w 0x1f6c3ea829b0fca 0xa6c29883eb0ea2 0xa1613c82871742 0x3c543f584dd0ccd) (w 0xd946cc87d51886 0x2e8428e8b99050a 0xa1c0b082c1031a 0x5540ac800304f2)) (q (w 0x1f6a0c6c03b00a2 0xa161f586ed1da6 0x3b2c47e834f05a6 0xb3c18282ff0faa) (w 0xec0288155031a 0x35640af403b8122 0x5560e8857680a3 0x22092c12505c5))))) (q (q (q (q (w 0x2b8413b418d9aa6 0x12543c6434f8cd2 0x334a24ac9c10bfa 0x1376121817505f6) (w 0x19422bbc27d1821 0x3ce2357c19d1416 0x1e3e003810b00c2 0xa6c47e82850fa9)) (q (w 0xc067228300850b 0x15024b6c3ff07e5 0x52404c4541872e 0x67c49c815e95c3) (w 0x2cee17c8efc95e3 0x28ca5ccc0d108bd 0x2e6a5cfc15f02ea 0x52c5b74ba18c36))) (q (q (w 0x2f260a98f2e9773 0x1f8a5e8c24f0d29 0x1f0c2484c119832 0x13ac67347c396f2) (w 0x3d5c7464c379ede 0xbfc34a8f291ae6 0x24409282c89873 0x49617f85731e3a)) (q (w 0x5fc048c091059d 0x126413b4c3d85fe 0x16843308a911b46 0x12661438a6d1396) (w 0x1faa632c0231e79 0x1aea634cdcd143e 0x2a4469180c10a46 0xa1c0028d5305a2)))) (q (q (q (w 0x20745a48814996f 0x204e40c88171026 0x206440b8c591039 0x91c1cc481d8536) (w 0x31660ae8b348733 0x16aa66dce991925 0xb22619cc3318b2 0x38c43d040918122)) (q (w 0x33f6117822d108a 0x2426b9c4e11bd9 0x3d126c0c17b0606 0x456414844d022a) (w 0x3b2078c0f11051 0x27243ed4d898556 0x2c861b98b209b33 0x17f25afc4e516bd))) (q (q (w 0x62c14d4da38c36 0x37262da8e548317 0x3d521a7c34f0929 0xbdc13d44958b66) (w 0x35f62d98d7c84f7 0x1a12262c4c51621 0x19c45944685800a 0x37de33b8df69653)) (q (w 0x6ba45fc5bb117d 0x138441441af84b2 0x20a60a48d5084b3 0x2f620c6ca250319) (w 0x13840784bd98b76 0xef61f083bc81e3 0x30125d9c6771765 0x335c0aa4c058cda))))))))) (q (q (q (q (q (q (q (q (w 0x27de4fb8a8099af 0x17521edc36f07b5 0x6ac06e45d58b6a 0x151e2d9854681bb) (w 0x2b9a540c2e51dad 0x19dc3444ae78cde 0x2e339800a8d13 0x1cd2213c5b5084d)) (q (w 0x50407946778cee 0x78e0f1858e81e7 0x33f22c7caf71259 0x19cc7164735843e) (w 0x1d4e4128752925b 0x33f61a9829b06bd 0xe6a56ec67315b9 0x19b43c2439b8b62))) (q (q (w 0x276e33889da8f0b 0xa4a6a8c7c91e15 0x138458a42938b66 0x38562708e14962b) (w 0x3da6f8c15d1be1 0x38dc30040f78282 0x3b420a0c32f0cbe 0xf845aa4e2d897e)) (q (w 0x186c2a583750cbe 0x258e4b187d69c63 0x302264acc951bc1 0x12fc6bf4c098686) (w 0x12626bfc4c51336 0x12663168ad30a0e 0x2332569c8cd017d 0x395627080bf097e)))) (q (q (q (w 0x33b2569c4e115a5 0x2bfc202844316e6 0xe3a12cc25909c2 0xe3e72a8ad31186) (w 0x121c1d2889f00a1 0x3a3c0b6842d127e 0x2abc2838d7f1b62 0xe3c0a8882514de)) (q (w 0x138405f8e5515a6 0xe3e588899a82db 0x1405d8d7d0cd5 0x29dc221838f086a) (w 0xe3e05f88cd02da 0x16d46448ce5173d 0x266c68f43a58496 0x24745ed874111a6))) (q (q (w 0x15744668b110fce 0x144c5ed47418376 0x1c143a1820907ea 0x98419386e31196) (w 0x1cc0dd87410c0a 0xc5c08083a50faa 0xec43f080bf119a 0x1574283816d0fbe)) (q (w 0x92c67243a594de 0x35646bb815f1212 0x15741d287d90932 0xe9653780bf119a) (w 0xe3c1d28a2d0fc5 0xe3e0a587c11a52 0xe9661b8a691ce5 0xb2449182610e4d))))) (q (q (q (q (w 0x81c10281610362 0x1cc33386c70d1a 0xd8c1258a690faa 0x33940284513843e) (w 0x1fac2898e710b2e 0x5b43ef83a5119a 0x13c40a587c11a52 0x19e4179834c874b)) (q (w 0x160407f886f0cae 0x2edc56784210a62 0x1c4c26c85e10bbe 0x144c38c88e10e0a) (w 0x281c3c4852b0966 0x1f0469488cd0fd6 0x1f7427886690296 0x5443d687e909c6))) (q (q (w 0x1f7c1d287e30762 0x11ac02842f382da 0x1f62210c66919ca 0x35542c080731832) (w 0x92c53486610faa 0xec41798421043e 0x1f7c1c783a50fc6 0x1f62179cd2902da)) (q (w 0x1f8c6aa83b11822 0x1f543ef85810b26 0x1974153892e871f 0x23340b68a6f071e) (w 0x87c17984eb017e 0x1f540398a6906c6 0x38fa1c7cd290496 0x1f0c13b8cdf04c2)))) (q (q (q (w 0x57c24c862d0fb2 0x178c2da85530faa 0x2304256814b0bbe 0xec42a3850719ca) (w 0x1f7c27b8e730fc6 0x2fc466838f02da 0x1421d2c2f309d6 0xe3c67283a50b42)) (q (w 0xbcc27580bf119a 0xb4c303886880a3 0x2fc27583650cbe 0xbce3f48051104a) (w 0xbcc10f81290cc1 0x2fc27587e51a56 0x1f9a094c051104a 0x1f844348c691796))) (q (q (w 0x14fc299853d174e 0x1f743f485cd18aa 0xbce3f587891252 0x57c10b86dd1a59) (w 0x23dc0c182f509f6 0x25d433487e510ca 0x87c0b687df140e 0xbd641280bf09ba)) (q (w 0x31744d48ead1231 0x36d43ea82f50fc2 0x1e24382873305e6 0x138c3ee81290fd6) (w 0x1f9405f8d2b0cd2 0x1f7c6948051104a 0x1460a9816d0fd2 0x4a641b866d1071)))))) (q (q (q (q (q (w 0xbce3d4866d0f4d 0x296217ac5a30bb9 0xe3e028885900a2 0x1f943f08c5d1231) (w 0x1f521d2c7dd0fd2 0x236c0288c430752 0xea60288c430faa 0xab474f80511edd)) (q (w 0xea602883a9055b 0x1086407866d1021 0xeac1d8857d1091 0x11ae20f84930cf6) (w 0x1fac2358c05106d 0x1d7442f87dd0fce 0x98450387870e32 0x138c198832d01f6))) (q (q (w 0xb4c6318403017e 0xda41b3888503e6 0x3dbc1c7816d1d0e 0x1447b782c700a2) (w 0x11ae0288366858f 0x217c3f489450c79 0xe3c25e864b0f0e 0x12663f3846b05a6)) (q (w 0x1f8225ec9a9105d 0x36d41ff800b18d2 0x12643c887e90fca 0x20ca24cc64b071e) (w 0x12f6411879d097a 0xab402884991a21 0x13763f5849980a2 0x57a17dc2fb08d5)))) (q (q (q (w 0x1c64527446b9806 0x230c503841f095a 0x20c440587cd104e 0x11ac0af87c9108e) (w 0xe3c02884dd1ede 0xbec271816d058e 0x13247b9836888d7 0x14426e815f1186)) (q (w 0x11ac7b7855d071e 0x25ca17dc05105f6 0x1f643f288910b86 0x1f7c0fc83b107e2) (w 0xb1c1c783a902da 0x1c144658a0712ea 0x1f3a0b6c7e30f12 0x5b2163c7d10ce6))) (q (q (w 0x28da0b6c38f104a 0x2c3f043a98362 0x1f946e68db507fe 0x157417d838f0fd2) (w 0xab2005c79102da 0x144688800b00a2 0xda459183668017 0x126402887eb10aa)) (q (w 0x203a005c00b05d6 0x2092028c80d0ce6 0x2e00580bf071e 0x81c68a81610121) (w 0xd943ea821f16ba 0x57400582ff0ae6 0x1b1c3f580bf82b2 0x3d3c429416d8cde))))) (q (q (q (q (w 0x58461e82cf0ca2 0x171428a851909f6 0x1c2439b8c4f1352 0x1434337848902da) (w 0xbfc74b815d06fa 0x355c25e416d8016 0xd944df86c50e0e 0x174c5e88573017e)) (q (w 0x2c17f815902da 0x97a05fc50d08ae 0x3cfc6ce819d0446 0x2c17f809106ca) (w 0x2c597815e82db 0xbfc35742238a1a 0x117a156c15b0016 0x2c17f82cf0192))) (q (q (w 0x1f542e3820685d7 0xbac0b081750a32 0x1b1c46987310446 0x34ac62787090e06) (w 0x174c0058b6f06fa 0x5d43ea40bf817e 0x15346f08aca8447 0x5b40af87e105d7)) (q (w 0xbaa0b6c00b05fe 0x5b2175c00b05fe 0x57c674890f08ae 0x28fa0b6c00b05fe) (w 0x9f4297850b171a 0x34842dd8dbd08d2 0x2cbc0a98b131a4a 0xbfc0b6815b0c52)))) (q (q (q (w 0xbac156416d8016 0xdac7b7815f055b 0x174c0b68b6e85d7 0x1d5a05fc0bf0016) (w 0xfc41d5857d097e 0x1b1438c87071a56 0x58407d82070d7e 0xbfc04886610662)) (q (w 0x18442f9416d8016 0x402e86ff04ce 0x2a2000c05b00be 0x33407e80bd04e2) (w 0x17c02d8e050002 0x22c1bf83790062 0x34a43f383f3011a 0x243c3ec87ad1a56))) (q (q (w 0x1b143ae86930e0e 0x19440b082070d7e 0x87c0f58b5502da 0x15cc1b287d5137e) (w 0x4cc0ac815d17a2 0x2c17f80bf1d2e 0x2672000c66f0fd6 0x11d4005403195ca)) (q (w 0x2a000c0010fba 0x2dbc005405b8d2a 0x15cc5e884ba80bb 0x16a02fc00b05fe) (w 0x13d44b4408b855a 0x57c3ea8b2f1b7a 0xbfc0a9808b1886 0x22e3f5805f0016))))))) (q (q (q (q (q (q (w 0x23600582ff05d5 0x2c17f808b1d2d 0x354c6d4408b8cde 0x24402f8f3f1b3a) (w 0x2c17f80010116 0x17e03987a28003 0x1f3a000c0010fc9 0x3a5a045c7d30cde)) (q (w 0x1f02054c00b05fe 0x605480010296 0x19441b289bf16a9 0x5740ac857317a2) (w 0x2a60058c3d05fe 0x9f423485bb1215 0xb3c0bf815b165e 0x117a05ec00b05fe))) (q (q (w 0x1cc68d89a911b2 0x19bc3d4882d1086 0x11d40008ea6817f 0x1dcc3ef40fd8016) (w 0x17e467787c10fd6 0xb3c7418a490512 0x13bc07e80c90596 0x2c00082ff09ea)) (q (w 0x3f63ec805d0296 0x1f8a0b6c4ef147d 0x1fac432816d143e 0x3f402e800b05fe) (w 0x17469487e507fe 0x5fe694805c81fb 0x239a0f5c1cb17bd 0x19242268e0d0c62)))) (q (q (q (w 0xbfc048818302fa 0x31543f242eb8016 0x410386bd0ea2 0xbac298817f02c2) (w 0x2440c187d51886 0x54c00582ff01fa 0x5fe02d821f00ba 0x3f400581251871)) (q (w 0x15cc68a40fd82fe 0x2d741568b2f02be 0x1982092c00b05fe 0x7cc1988a051c5a) (w 0x18a40af893b0ae6 0x4940488a49033a 0x3f45dc82ff00b6 0x26fc51d405b8016))) (q (q (w 0x2dbc0ce818302a6 0x3f400582ff0122 0x310c75e412580b6 0x1f5410f800102a6) (w 0x2c17f816106ce 0x2a45e4825e8003 0x3f409282ad0002 0x57c0b680bc8003)) (q (w 0x42b98183011a 0x2c17f8125055a 0x2c34a805b01fa 0x16e68b89a88003) (w 0x34da046cd1705e9 0x3a842d98b3b08d2 0x2c17f82cb125e 0x4128825702be))))) (q (q (q (q (w 0x2f60a98ae28153 0x2c7508bd70151 0x3a9a054c0010496 0x3241628a5b08ea) (w 0x9440af800b0316 0x2a4000805d04ae 0x2a476082ce8153 0x87c12587d51886)) (q (w 0x2c0c582ff017a 0x177a000c00100ba 0x1a5202ec66909e2 0x1e42000c00b0002) (w 0x317422d400b9586 0x3f613b878c8153 0x57a092c95b12dd 0x494651416d92d2))) (q (q (w 0x57c2a48bd8824b 0x381c630417f99b2 0x71c66b8c8b1d36 0x14140bf815f11ee) (w 0x177c689857a82ff 0x165c0e388a10482 0xbae2d78a50855b 0xbee099812b11f9)) (q (w 0x19a417fca4717bd 0x464024813086ff 0x35a43304049823a 0xe3e0e38e9a8233) (w 0x15d222bc1c70771 0xf6633483e507b2 0x28c2234cd8102bd 0x12417d446b833a)))) (q (q (q (w 0x12409544998266 0x476027811c8093 0x1f2029c0530785 0x25ca03ec005000e) (w 0x1e043ed43c392fe 0x13764b187e88977 0x1fa2289ceb70fe9 0x217c29fc7e11b16)) (q (w 0x28222a9c7e50f0e 0x269c3f145a396f2 0xcb22e1c7df0b5f 0x113431945c59d0e) (w 0x171e16f8b28889b 0x37322e9c74507e1 0x17763ef87d91de6 0x1e422f9c23f08d9))) (q (q (w 0x1f6c11dc7e50476 0x9143348cc48c23 0x17842b685d48c63 0x176a2eac6691ce2) (w 0x194633485df034e 0x1a4e3ef8f191b99 0x1a5632f85f71211 0x1782357c2570741)) (q (w 0x23d472446bd8356 0x1b160ac86690a0e 0x245c3e2834b1021 0x1c0e1be845a8dc7) (w 0x1c262ba8cd10afd 0x14242fa826111b9 0x3652393c5e509f6 0x2e5213dc2f704f6)))))) (q (q (q (q (q (w 0x11723a0c44b163e 0x187c3434745882a 0xa6c74988168d0f 0x2ef40f286808f87) (w 0xd7c1ae81970cae 0x1140ef81c086bf 0x1fa20efc3230642 0x356c3e2c7ad05e2)) (q (w 0xcec7ac47c985a6 0x76444247cd8f82 0x366c47647f5944a 0x1f8428085dc90a7) (w 0x366c35d45018bca 0x224608788a890cb 0x4ac19784551e65 0x16d453f85aa88ab))) (q (q (w 0x11540838cc70cd2 0x23f4268865f0cc2 0x38740998d8d1c12 0x26c6a7866088ab) (w 0xdc08384e709da 0x2f9c390489f800e 0x1c863ef8d8d065e 0x19a42718cc7113e)) (q (w 0x38746e88d731bda 0x1f7420f84d8913f 0x227c22a48a98fbe 0x83a22ac13302b2) (w 0x1f8c25687c1170e 0x16e47288e3b0fca 0x11543f586690b6a 0x4cc33287db0536)))) (q (q (q (w 0x41c0618d48913f 0x370c45448d99c76 0x22a63f384e309c2 0x12b454784850fd1) (w 0x1fac3f388a91ca2 0x121444c48a98f82 0x354c05580f908fe 0xd2c4548be70516)) (q (w 0x1fac6c688d90f82 0x19943ed829b006e 0x4cc44f8e1d198e 0x266c6dd40ab88aa) (w 0x2b43eb882905ba 0x1eb4197891304c2 0x41c3ed829b000e 0x140998e0911fa))) (q (q (w 0x20a617889ce815b 0x1f7c0bb81b1134d 0x23f43c788910012 0x16d470487770536) (w 0x1fac09980ad198e 0x36343f180ab08aa 0x38942b140ab9c3a 0x1f7401e8e9282ef)) (q (w 0x1e3e4d387de88ab 0x2aa44fc8910eee 0x19a42b440ab82b6 0x26dc62948a9998e) (w 0x281c4ba85690cd2 0x1f7c4548bf1123a 0x1f8c70488910536 0x1f92454c5070fc2))))) (q (q (q (q (w 0x104417288d995ba 0x740c080990fae 0x227a00ec07b0266 0x86c10a85b50362) (w 0x22a43f488cd003a 0x4cc056800900f6 0x2bd43f087e30f5a 0x2b743f4401d8fd6)) (q (w 0x1fa41788868913f 0x197c45488e78c0e 0xa6c3ed84d1015a 0x1eb4099801d1c12) (w 0x247c0568008803b 0x7600e85bb117e 0x18419582a5024d 0x1f82085c10b039e))) (q (q (w 0xe242b4832b913e 0xb74445803d09c6 0x9e414087d70a16 0x9343f287ad04c2) (w 0x2412487db0536 0x4cc00e8e1d0216 0x39d43f540ad815a 0x32f2085c5810eee)) (q (w 0x158c2e5891d0a62 0x281c3c489751252 0x1e3a1c4c7e30a16 0x42c1c486b1021e) (w 0xcb40d8820b041a 0x9243f2829b015a 0x1f8c00e821f049a 0x5846fe401d8156)))) (q (q (q (w 0x98413c86e90fae 0xcb4004829b0fb6 0x2bdc1248e1d020e 0x744468d8d179a) (w 0x763d6831703f2 0x4cc00e8e0911f9 0x1f8c2568d2e803b 0x16d42dc8e510fca)) (q (w 0x18c1e040ad8cd2 0x360a031ca1700d2 0x14c49a800909c2 0x26c04b803900f2) (w 0x18c7278d8d1a8a 0x12cc69740399b1a 0x38e42c08b9280a7 0x12cc69787e50b6a))) (q (q (w 0x36343ef87e30696 0x1c7c24f875680c7 0x36b407d852b09f6 0x1f7400481b10e42) (w 0x138c48f8c5b18a6 0x18c3f58ded0cd2 0x1f6c14d87df0762 0x35146c687e31c12)) (q (w 0x2b448f40639c9e 0x31cc3f580090696 0x35140318d7309c2 0x1f6c14d80391c9e) (w 0x4cc00e8e090f82 0x120c49a84f88073 0x14c3ef8e4f09c2 0xd2c3f2829b0fc6)))))))) (q (q (q (q (q (q (w 0x14e70487db0fd6 0x17c4031c4851289 0xa043f38a070eba 0x34fc19684fb04c2) (w 0x7e4029888d0b72 0x14e704829b062e 0x22344f98dc50cbd 0x269a034c31703f2)) (q (w 0x37140d886610b02 0x1a43f18b9b13e6 0xa6c0298d730fbe 0x387411f824d1c12) (w 0x12b46e18e5080a7 0x1f04029803880d3 0xe60558133003a 0xcb40048d071b65))) (q (q (w 0x2bdc5fa824d1c3a 0x7e444685b91b1a 0x121426e4053862e 0x3e406482bb012f) (w 0x243c38035116a 0x9e413f82a30fae 0x31414d813304c2 0x6c408785c2815b)) (q (w 0x1ddc056832d065e 0x1fac0998e090536 0x7401c8af500a6 0x22e42088d44815b) (w 0x36841d3410b849a 0x24e4095806704fe 0x9340858127065e 0x4cc06280ad0b6a)))) (q (q (q (w 0x2b601c8af5003a 0x376c62b8d9f0b4d 0x57c0e2806503ee 0x4cc57a80ad1c3a) (w 0x14e01c80ab00a6 0x181c06c84dd10d1 0x1fa414d82af01f2 0xd4448e8b6a815b)) (q (w 0x16bc69385870fc2 0x1fa43f187e50a16 0x13ec34985068217 0x1bb41ad810b1bea) (w 0x1f5c3c483eb0e66 0x82c05682d305ee 0xa6c18b832d0362 0x87c14a864b0fb6))) (q (q (w 0x222a085c7df1c3e 0x1f5c26e80f90192 0x98413c82a303ef 0x43c08380090216) (w 0x31457a811f0536 0x9e40fb41079c3e 0x41c197893904c2 0x41e062829b1c3e)) (q (w 0x2407c80270dd1 0x7e44468bf5191e 0x27cc65640f9862e 0x23c07c8107041a) (w 0x57457a8e09049a 0xd4056408f818a 0xa9c155832f1172 0x38246c68e1f018a))))) (q (q (q (q (w 0x2b66c6815d195a 0x351207cc5b51e05 0x2fa4315800919fe 0x23c05680f90cbe) (w 0x2d3a047caf5018a 0x376c004807b006a 0x2bd40478e1d02be 0x74055803900a6)) (q (w 0x29fc4cd401d8266 0x13444dd8998806b 0xdc20489ea8073 0x1ee11d878080a7) (w 0x2762047c02d1199 0x2ae3ed87c111fa 0x1f9410788e11d61 0x1f0446087eb095a))) (q (q (w 0x1d02056c7db1782 0x1fba07cc5450b66 0xd2c14d848511fa 0x2f043e080010fb6) (w 0x230407c87e50fd6 0x1f6c1a58a8e820f 0x1f040fbc0010217 0x3352106c7e90fd6)) (q (w 0x9265308dbd04fa 0x267c14387c90869 0x181c3ec828b1c1e 0x1dec45d865517f2) (w 0x9243ea83eb1d62 0xd2c14d87df05a6 0x2b43f587c10fb6 0x41c10687e71b9a)))) (q (q (q (w 0x12b449a88c11782 0x38e44e4428b8002 0xd6c1ae8581043e 0xfac47086ed0cae) (w 0xd2c1a8c29b1d62 0x16cc3f587c10fb6 0x8343f38dcd015a 0x12b44608bc1020e)) (q (w 0x34e2083c28b0002 0xb4c26e86550c0e 0x16cc758835111c2 0xd4c338834b015a) (w 0x1f0446087eb095a 0x2b66e681071782 0x27740af89fd0bbd 0x19ac27584e910b2))) (q (q (w 0x1dec38c8a96841b 0x2de41f58a070b46 0x125410687d9068a 0x1f7c25685b3011e) (w 0x1f0446087eb126a 0x2d46e685e51782 0x1362056c0ad0fb6 0x281c30389750ae2)) (q (w 0x2b43f2866f15ce 0x1f7c2568dcd016a 0x2b646087eb126a 0x1f7c26c85e70db9) (w 0x281c4ba87e30cde 0x24d425687e315ce 0x1f9433780ad0fce 0x1f72106c8c10fd6)))))) (q (q (q (q (q (w 0x13ec2f7841f0d96 0x16042c78d0d154e 0x12b43f489450f0a 0x28ac3ec875d0b6e) (w 0x1dec3f38a070e32 0x1a3449a87df07d6 0x1fac3f2866f0cce 0x2f043e080ad1182)) (q (w 0x2acc2fa428b841a 0x3ec1d58aa709f6 0x1d742db89d1091a 0x281c38c8a2b0fb2) (w 0x199c34689350fbe 0x1dec3f38bc10f82 0x19bc056820d07d6 0x12b446087eb0fca))) (q (q (w 0x83420f86ea841b 0x1f9c49a87df0516 0x24343d6420d815a 0x1f5c16984dd05ca) (w 0x273c3f4428b8fd2 0x1f9c10680f90516 0x23043f58107015a 0x1f5462188d6815b)) (q (w 0xda412d821f0496 0x233405687e109ea 0x1bba07cc7d71182 0x41e3e087db11fa) (w 0xb9408380f90aa5 0x1fac5e084ad0f5a 0x251446687e9015a 0x3e63eb87e71182)))) (q (q (q (w 0x18ec3ed82d31219 0xfac547876b0696 0x42a083c7e70a66 0x3e408387e51cee) (w 0x2f043e087eb095a 0x23343f480ad0fc2 0x7dc3f388c1128a 0x23043f584ad0fd2)) (q (w 0x3e63f38bc10f82 0x1f7c23a878b0fb9 0x1f9c05687e1126a 0x414d810781f2) (w 0x12340d88b368217 0x1f5420f822f10fa 0x160423a81550fba 0xd2c10786570fc6))) (q (q (w 0x28ac3ec86c70a12 0x1dec3f38ecd0e3e 0x19bc333868d07d6 0x30320aac7e10fca) (w 0x1f5c3ee803d1c26 0x1c443ea816b08ea 0x1f6c28488d50db6 0x3e408587d702aa)) (q (w 0x1c7c51587d9095a 0xfac3bd87e71d9a 0x199c34689350fbe 0x23043f587e50cde) (w 0x2f043e080ad0fc2 0x303472f8b488217 0x158c0d884750fba 0x42c3f18777123a))))) (q (q (q (q (w 0x25d43ae8a2b0fb2 0x281c38f877b0d1a 0x19bc76683eb0cce 0x24d43ef84ad0fca) (w 0x2f043e088c10fd6 0x3e405687e10fce 0x41c0c58e288217 0x1232083c10b01f2)) (q (w 0x1c642d88657154a 0xfac50384d90ef6 0x12b423a87dd083e 0x14243f389350fbe) (w 0x42c14d80f9015a 0x1f0408387db0696 0x41e46087eb1782 0x1e22085c5070f19))) (q (q (w 0x14c462e84fb16a6 0x42c2d88b210aea 0x24d41b983e107aa 0x1794460808f0fc2) (w 0x2b423a87dd020e 0x3c243ed410b933a 0x187c34781558696 0x12b427a810b0c0e)) (q (w 0x23c5e087c10fd6 0x42e08385e51182 0xd142d18c231769 0x16c43ea85d90fb2) (w 0x1f8c03780730756 0x1bf462783ef0f22 0x7de3e083f70822 0x18043ec828102a9)))) (q (q (q (w 0x16042228bb50cae 0x1f041ed88bd06ea 0x1e243828c5d03ee 0x9dc3ee83eb0ef6) (w 0x41c2f2808f0216 0x23043f580ad0fc2 0x12b45e089350fbe 0xf1429c89e682ab)) (q (w 0x27e4145886f159e 0x3fc52a87d906ea 0x371c1d8834f16f2 0x5543f1850709b2) (w 0x1c143898c5d03ee 0x14ac3ee877b0e32 0x9dc1f58a070f12 0x1fac49a87df095a))) (q (q (w 0x23c3f08bc10f82 0x1fa408385e51182 0x115207fc0ad0216 0xd2c4cf87db02a2) (w 0x2ed432b83750fb2 0x1fac256858107c2 0x3fc3f08bc10f82 0xfac3bd893504ee)) (q (w 0x41c2f288c1011e 0x32ac6984155815a 0x13dc13b8155132e 0x41c056893501fe) (w 0xff8216 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581239),(5,96719378794449253836382240),(9,10847144907794660253719),(11,130868802688602808906743815),(14,102816082436129),(21,69521425950599285541626006),(22,136905371951218),(24,16980582573),(25,693269393656551586287864389642),(26,122060220375185),(28,9335156005265221091485),(29,76171514118675878886400139),(30,117659959230487),(36,66498963696978244131782802),(37,132504104607790),(40,1117024661466521658),(41,72844274646891662031397009),(43,106113676992527),(45,4722875446258225520654),(46,1085497267535085729),(47,1080943082922696719),(49,138548733714547),(52,689130465970069533),(53,66498447125093785481150608),(61,8855085744100032872480),(62,9866182799),(63,11678122127),(64,31131869222130632009891854),(69,1135039057962737692),(70,70730646931632088215584782),(71,138554639392882),(72,1121499123901980838),(75,105565331333177),(78,224859992965126),(81,6368958884011645846577117779017768),(82,28110587807869520008265734),(84,188031924101202),(85,11806780984074676707384),(86,15503958216),(88,626470808118727855773127647282),(90,16309379303),(94,132504104665233),(95,623991300930314552546817335318),(96,16040878255),(110,76171219020328988810092713),(112,117657945956491),(113,129207314825421),(114,1540294300586926150),(117,17833685210871661313736710),(118,9150454355355659141272),(120,1139531116207874199),(121,544756488992145071750031548561),(123,62870968707996642329174161),(124,136355683999944),(126,9003105606939359002836),(127,134156593635528),(129,1824007880823758854),(131,16242155720),(132,4612194984013112664081),(133,136905372704968),(134,73148793777319922036564137),(138,76473598085214583360544928),(140,1139531664554606765),(141,16980467927),(142,981886983751221391),(146,71939757254718454488228009),(148,1135043460169998426),(154,85772108693537),(160,9335151513211137122482),(161,106114617417881),(171,222104838832168),(178,31131758528153741401669642),(182,1139531664017686696),(184,1842038771873669164),(185,13577380161132188672017),(187,60150102410084754279964678472482504744),(191,5030639291597622262496612872216744),(196,71939609680754869359984774),(197,136905372213377),(198,1094477526070386822),(199,75264561364439886183399599),(208,126455515504777),(215,8892371075658583056529),(224,32038452888361113923944458),(228,842273746907775115),(230,4722884455657577693222),(239,6368939076971017257972522568499240),(241,60486364449180741304786930597185806368),(244,128452353101016640017219596),(245,71032730835103356953141386),(246,4746598883509989897574609851596936),(273,100616656707630),(276,9187564047074940698838),(277,13577348635934796931113),(285,131951059542065),(292,8966203114338980913327),(300,1139543211641626784),(302,39881059090166605439738300584648867976),(309,11437247068317056942099),(314,34456378341592113233592338),(315,133605495619799),(317,824258249356419210),(322,76171181937663815028244536),(325,16644489273),(329,623997044324487282064853745838),(332,34456636623030742931537938),(333,1572993),(336,1139547061408399517),(342,8892402629446565486765),(346,1378133375638200343),(353,1121528813870399654),(355,1117024659453255708),(358,8966171584196136050888),(369,824257699600760999),(371,96718788228419618550841369),(373,623994324130717185557264957612),(377,1135043455203942416),(378,100953940049995807582715918),(381,8117432168233254944801),(382,1139539363484934301),(383,71939757254721205347770538),(384,136905372786861),(387,12953493657),(392,233651187531790),(398,4612194984015327617083),(399,7505387856700126030729720984199195),(405,136354877808696),(410,842274297670353043),(415,856727655831609902486510067738),(416,11585118260682304167978),(422,1747465378990456861),(423,1099011914909606109),(424,4888650031972947701835872627818552),(431,7870515857365493512154195773849632),(438,136902151078048),(445,31132939250393692286320680),(447,8670987650769452753066),(453,69519949634542259138846742),(455,601709892007997357694217724042),(456,62870636630567371377090700),(460,8892371099301103132841),(461,9335137998015014060236),(464,139104396075184),(465,1116971880478531599),(466,13208985781440458965030),(468,1071985919097659435),(476,71939572589096243238879400),(477,5030634335302997038112891980677264),(478,8929291606847599067341),(481,109417121718475985345011759),(484,1630361895557636173),(489,576522881690370096),(492,1058470172212961421),(495,435806883542358030672054009992),(499,3800470679780097122326),(500,6862891440529069260833),(501,3383424),(504,183623811153934),(505,183623811121166),(506,183623408467982),(508,224307956056145),(509,75264561580639609889218736),(512,1116998272919207993),(513,138555110064257),(515,14228791441),(518,139103053684881),(528,1135043458022514746),(531,72846414644858892733243558),(532,13208337187767973240879),(533,131955691233424),(535,9150404786065225777184),(536,134702456807590),(537,1040432130981970062),(539,599233709365912283561411625098),(542,6125540257300004097690147737665578),(548,8117526775161846710412),(550,138555110105268),(551,117108727062668),(554,963870386017009767),(555,589330491578065396123341004968),(557,188022327492678),(558,188022327492630),(559,188022327394326),(560,1540278906820018198),(561,9187577560622870315190),(564,9187320822455069933703),(565,100617193595030),(566,1058442681200550027),(568,596759038692839543301761269936),(582,1558296054712647754),(583,1558296054712647706),(584,1558296054712582170),(585,1558295504352788506),(586,9298244509318174482601),(588,544759510827123795653611896865),(589,995407130629849244),(591,8966135555948537143477),(592,7932924208295196278922),(593,916146356987535491015058538524),(596,990912328102002771),(603,106114751733806),(605,864761501226237984),(606,827016490278295077665666449422),(609,139104530161877),(610,139104395944141),(618,139101979648157),(620,1053962168162811986),(621,4243192539750297124886),(622,136352328237113),(623,1058448727306551430),(640,109420848064422695374995503),(649,9150449853955188408377),(655,128106460790951),(656,11142698173774585741350),(660,132506050601113),(661,3506304),(669,8486322008206566809616),(671,113648177664733993184927800),(672,36271648864106050285371436),(675,1139543212379840688),(680,76171182126845784897667119),(682,1085496717980688557),(692,136904097112209),(697,106115221545133),(699,1094475326912929942),(700,8781708649257221365930),(702,1090000867967975594),(709,13577366650331427610672),(710,37783101318056363772248104),(711,8929287110394931273867),(718,562985691509030944),(721,5755960661781489606698),(722,1121502421832769696),(724,109412398870107955571154991),(726,5111781311226268831380319266767016),(727,1053912688797376554),(738,869297544500756640),(739,96718677800160054364004384),(740,576519582350270490),(745,199566729756686),(746,4888642615820127154968210158518447),(750,109416752833195136326058031),(761,1058442131310518411),(765,16913399937),(776,131954281414705),(779,7545373322991838050063339166851124),(780,921139219441970303187357696050),(786,1071953480082833547),(790,1139547061408899245),(792,1004398935513636999),(801,139104932995265),(808,1085497267535347881),(813,16040910894),(818,869290946692645017),(819,3539072),(826,9335142504913780318369),(827,96722588789153246367678496),(828,213856219643910),(829,13651153631026661179442),(830,792352656434416219274722344992),(831,222652312666118),(832,213308745809960),(833,224853617901608),(834,1035948325248360595),(835,1121529913650462901),(836,34155991687204313848217632),(837,2810167),(838,3547451),(840,216057524879400),(842,626471110756042672391633354924),(845,1062175525363594908207803408394),(848,3318049),(849,3350817),(850,220455571390504),(851,3187043),(852,162181455118376),(853,164380478373928),(854,218258695880776),(855,1139543212648046761),(856,1094477525533655194),(857,14966857912),(858,7121253956603625078937),(859,71939646596776408078729384),(860,164378196393990),(861,73450729886136376067539078),(862,8892402614600943927465),(865,2482304),(866,579424553153906724231464738985),(867,3547439),(868,3186995),(869,1949911),(870,13208332681419566800943),(871,11806479192865622130736),(872,3383607),(873,284758853980834193189330411567),(874,891425033308082321392344514600),(877,3547447),(878,13356005721448725102683),(879,576493741612089370),(881,1135009371148263485),(882,12766200861177051578427),(883,13208332681418425950255),(885,2039894),(889,111228296568403003400085584),(890,3547457),(891,9335151511563212071084),(892,3099395317538511470598),(893,76472675432724834878128272),(894,4722848424660730306640),(895,224306009833544),(896,3023183),(897,188023401275474),(898,3481935),(899,3514703),(900,8781708649256550039720),(901,1646745),(903,111230473644551595707138096),(905,3514711),(907,38690238400125353480118301),(908,3416411),(911,3514715),(914,15385638519643807907899),(915,111834013960417611940257874),(916,7627097208897392872371151748735037),(919,1094477525533565062),(920,3449191),(921,3481959),(922,584378429263391017159820189743),(926,1121528811319795872),(927,13577366650333239574576),(929,3481963),(930,188030649032726),(931,4722830383870988599310),(935,124259109585010),(937,9150666050924008341551),(938,9187564045424129376432),(939,12766236898774324273178),(940,132505177284623),(941,1139543212648145069),(942,3416435),(943,3449203),(944,544971292731113504),(946,297140974715045566830726447156),(948,96718788228419618752167965),(950,16980517069),(951,9335043359743092252720),(952,15772475506),(953,8965694149300729634845),(954,15772475607),(955,131957099831405),(956,576519582350270546),(958,16040943662),(959,96718788444595699669467183),(960,576496490458251296),(961,76171219038350535755694252),(963,3440768),(964,3473536),(965,576523981134979159),(966,9003105606939157643476),(969,864786795631353905),(970,16174997679),(978,8855504630003004965036),(983,139104530178263),(985,7084369463005371957271),(993,1035933473250476054),(994,136349642924089),(998,11585257889863609835570),(1014,1117024663614005338),(1016,1080959577744744497),(1017,9150639005139001606187),(1018,8966171564952266326188),(1033,7505090787060779112545626662371378),(1038,73148646198845036336513074),(1042,16644964481),(1044,563016481592844313),(1045,842273747645841542),(1055,8929061901823307538601),(1062,7505115550093248009750285254524978),(1065,1094477526137757853),(1066,139101174341789),(1068,132504104575136),(1069,562985690770702365),(1070,12550815771),(1071,3449209),(1072,1445725857251131448),(1073,1094503917638443206),(1074,73450729886136926427529366),(1075,1693419988130340967),(1076,70376865300536),(1077,614090803558139192279955792038),(1078,100617260703894),(1079,70376865202232),(1080,74962256325246109491986630),(1081,1117024664419311718),(1082,16980344949),(1083,6899906536868590977174),(1084,37480722275684918531293224),(1085,1058448728514674830),(1086,11142297321521979711530),(1087,12550619179),(1088,828762948495417479),(1089,8486484144393913065499),(1090,133603213631658),(1091,11806425149669892284448),(1092,13208904651218371756102),(1093,576491542320398358),(1095,11142315338119512449038),(1096,120409073909917),(1097,1094477525801844870),(1098,11437526296992653131814),(1099,106114617417873),(1100,1135043461982617785),(1101,4237642543515028428393852329292736487647207468),(1102,16980353239),(1104,1085496714558021771),(1105,11437765008663691845682),(1106,139104596893867),(1107,76473487400253688167137481),(1109,1139547611231568050),(1110,869289297358094489),(1111,747788327911460538984306098190),(1112,1085473625417785504),(1113,8929174493463661822102),(1114,3449143),(1115,1121502421430042769),(1117,3416379),(1118,74962293209729256948105416),(1119,1040428282691068039),(1120,16980353224),(1121,1139531664957218976),(1122,106115288629401),(1123,8781690611216795689130),(1124,76171514199768713148104873),(1125,3481903),(1126,16913465473),(1127,8966158069546815512711),(1128,11807051219843796107296),(1129,3449175),(1130,16711688345),(1131,4722830383871055749134),(1132,131949516349496),(1133,106114617548960),(1134,1040432131183337622),(1135,139103053766856),(1136,3416445),(1137,626468692498543533470875304111),(1138,103372086837130239513649174),(1139,1117027406352752665),(1140,576524531696025650),(1141,842269349062525062),(1142,1094477526070435974),(1143,1058467422225785007),(1144,132504104665263),(1145,1139547611231699122),(1147,74962256293718160435437736),(1148,139104395960529),(1149,2842967),(1150,105563586494497),(1151,576496490189815840),(1152,12765664863547799822362),(1153,12618090910408099020822),(1154,9335137991416534663313),(1155,119854485659731),(1156,1053945129088696492),(1158,12953518233),(1160,1044962120432017583),(1162,106115221585966),(1164,13208413754460270542886),(1165,128650578813027),(1168,74962293218737005958398120),(1170,842274297670213779),(1171,1085498366912757936),(1172,3481969),(1173,13577884581334226894896),(1174,7627097172625338603273428251639856),(1176,1116994424628682904),(1177,4722659247634904252433),(1178,14832853192),(1179,623994626362167563072124059817),(1180,102816753819802),(1181,98967926169768),(1182,16926990841658739207225358),(1183,16174973137),(1184,1918659564040838266886),(1185,32340684347767820887670790),(1186,138555109056627),(1187,108203325485551235583762519),(1188,9150639008432972570679),(1189,71939720181062681064751242),(1190,2973999),(1191,1116998270905163831),(1192,132504104665257),(1193,83571004350519),(1194,11585073224686030372890),(1195,3121467),(1196,1071985919098314891),(1197,1071985919098216587),(1198,96718529974000387191210001),(1199,15503909039),(1200,1139543212648317098),(1201,105565331071033),(1202,13356577748428912345179),(1203,136355885498548),(1204,139102986346675),(1205,9335174031210683580598),(1206,1504264402646474766),(1207,1058448728514699406),(1208,11585073225236054728730),(1209,13355929156955450859567),(1210,3416427),(1211,12618090917005437362198),(1212,1058470171944280203),(1213,6490960389150973569765994414932000),(1214,15533194368767754649647),(1216,4722848401019082522671),(1217,1085497268072218825),(1218,14362140743),(1219,139104597156013),(1220,102816619380883),(1221,1080943079768596527),(1222,14020088508102268911676),(1223,83568722632727),(1224,7084252354570109820987),(1225,999917328870465671),(1226,16980467865),(1227,74962293218737005958660296),(1229,1761484),(1230,2040012),(1231,1094496219781619895),(1232,1116998273120706712),(1233,8855473083357954695207),(1234,8634112159971199967296),(1235,576520133112717354),(1236,12322934004626560786446),(1237,1914056233065988110),(1238,5792971277609987088524),(1239,9187564022332304752800),(1240,4722848400468722704410),(1241,1094477526070509718),(1242,136353804820632),(1244,1040432681274703918),(1245,122060556279968),(1246,16980476117),(1247,8855504605810728960144),(1248,133605831188693),(1249,8043744303020015943879),(1250,16980541659),(1251,1094503917571178700),(1253,1094498968359362743),(1254,999920077314203793),(1255,68727597850680),(1257,1053964373293752467),(1258,3357685765020355543046),(1259,626472622282310626644432699544),(1260,11806479192865420607517),(1261,563009333223759931),(1263,1085497268072095913),(1264,13356005721448725102666),(1265,1121528813870252208),(1266,106115221397657),(1268,563012083009781840),(1269,1671321),(1270,1085498366039498801),(1271,1020135438933372122257709858841),(1272,15705260107),(1273,134702725243050),(1274,515043509127709532471063355532),(1275,599234918771378773706835411149),(1276,1099011914909311159),(1277,15503966383),(1279,136902151184556),(1280,1085498366308745392),(1281,1085494518957400233),(1283,3408000),(1284,576493741612023834),(1285,76473745663680668939722921),(1286,71939757254709658328088714),(1287,100616656593031),(1288,824257699399393415),(1289,869291496448458889),(1290,563013732679901244),(1292,837765199746654355),(1293,4722884429266077171738),(1294,4722911466257004249113),(1295,563012083009585200),(1296,109413756493959),(1297,66528239034471),(1298,133603213631627),(1299,8486331036855090659496),(1300,139104396075208),(1301,7708172398800220013494626989596701),(1302,16175161566),(1303,13208413754460270772294),(1305,71939720181063231424790694),(1306,116010826260627),(1308,183624683593798),(1309,16980476065),(1310,1121529913046130869),(1311,15772475614),(1312,8966176093294126874824),(1313,8781695141208057888968),(1314,1085463729074946190),(1317,1121529911972389045),(1318,562985691509047338),(1319,12765561280206010277917),(1320,8781713157805590659276),(1321,1932103070188789786),(1323,139104597409992),(1326,103372086783084849256726550),(1327,1693481561586868340),(1328,1040432681274704047),(1329,1121528814205984976),(1330,96718234826095207838384153),(1331,101167352135815),(1332,132504104632497),(1333,626472622171621152804904214728),(1334,133605831123122),(1335,16175128798),(1336,76171219038350535755956365),(1337,1842040971433844776),(1338,3210111812980367835146),(1339,14631461015),(1340,1040432681274515591),(1341,195164521971718),(1342,1085489570752209041),(1343,122059549286545),(1344,36574249186331140179812377),(1345,36574175471409690399072288),(1346,1085473625149415592),(1347,576524531696156754),(1348,4722659249284238802973),(1349,264944558653512676857186967592),(1350,75264635322574957228515506),(1351,563016481593065532),(1352,133603213631642),(1353,563012083009323025),(1354,28455182449),(1355,63145347830456800377835441619514777626),(1356,4612194960923368480800),(1357,576487143736950822),(1358,576496490458316832),(1359,31133049948863736691679246),(1360,4464621008333423632416),(1361,508942496047685664),(1364,76171292834334579537576138),(1365,71939166783244619765596315),(1366,4722659247634904195089),(1368,76473745659172119362568358),(1370,12549775387),(1371,3039579),(1372,66498742309027761852973196),(1373,8966117539351071154311),(1374,8782736489774992637541603795533838),(1375,37480832969660159670714408),(1376,132503232192657),(1377,96718677547955175890878481),(1378,132504104468625),(1379,106114953126033),(1380,1085498367919333552),(1382,76171477315286115515269330),(1383,1540414696841625607),(1384,14832853207),(1386,1139544311555875029),(1387,1139544311555596466),(1388,4722884429816101527578),(1389,15906463915),(1390,66528037625912),(1391,106115020071065),(1392,7674638254518985408648),(1394,16980222125),(1395,563013732679901276),(1396,198465338834984),(1397,576522881690099729),(1398,12618608894186114179094),(1399,1071983720075436198),(1400,842274846687944858),(1401,139104396075209),(1403,129205166907531),(1404,16980467917),(1405,73148203431966121018425546),(1406,1090000317138518221),(1407,1085489570752659616),(1408,96718677800186443045756969),(1409,8781474434036232544391),(1410,106114214731921),(1411,8633918497494803005611),(1412,7708107968796173888456230609363004),(1413,132505916858528),(1414,1135039612953878729),(1415,139102986576077),(1416,139104395952333),(1418,76473487368719694414119116),(1419,1094477526137757862),(1420,8929061901822569136274),(1421,1071984270166999254),(1422,1121502421899804825),(1424,132506923630797),(1426,139103993299117),(1427,1139541013624946888),(1428,11806479192865622130720),(1429,8966117539901095518355),(1430,11806479192865622065184),(1431,76473745650164369345388712),(1432,139104932823221),(1433,16980582635),(1434,1089973926376145066),(1436,1360182748199043086),(1438,8633913996085943459883),(1439,119857236893723),(1440,599232500440088165882096926854),(1441,8892393620597372199057),(1442,1071953479747092526),(1443,71937986182618902122774670),(1444,111829881547431942942285874),(1445,1067475172176052429),(1446,1139547611231641815),(1448,1121529911972421813),(1450,139104933011692),(1451,139104127639767),(1452,73450729886136926427529384),(1453,4206335084795594637352),(1455,1094495670428688586),(1456,8892389112049942503569),(1457,13651153627726985224245),(1458,11142914389993918423082),(1459,14020088512500852293692),(1460,1842034374364004401),(1461,13208413748962376736809),(1462,72845455256526777952116878),(1464,1540294300586926102),(1465,139104396075212),(1466,139104530170069),(1467,1071953479746068495),(1468,85768014356507),(1469,76473708765688922161709228),(1470,1040428282691272873),(1471,74962367014719950362837190),(1472,8782600290678451883182326737420302),(1473,139103993233608),(1474,139104933011617),(1476,16980582621),(1477,1139547609822265504),(1478,1139547611298881759),(1479,139104530170037),(1480,139104530301109),(1483,14352084835742194417670),(1484,1540278906014588953),(1486,12953518129),(1488,9335174031211019190449),(1489,132504104591520),(1490,136355549880497),(1492,235851083202582),(1493,508942495779250208),(1494,32038674276311596202786826),(1495,102816082509963),(1496,8929278100444950724658),(1497,96718677764131256539545629),(1498,114852675792881974466011165),(1499,1558304301117038618),(1501,11806479223652350337056),(1503,1747432393037717551),(1504,14832697501),(1505,1819489987075645487),(1506,120409073991837),(1507,16309305557),(1511,133606435250389),(1513,119861130453138),(1514,999920078253801619),(1517,1630361895557619754),(1518,133603213615274),(1519,8670987650769452613770),(1520,1098993770350174322),(1521,106115020095641),(1522,106114483224721),(1523,133603213394067),(1525,990879889489027212),(1526,9298023770806375309376),(1527,1121496924475957398),(1529,968374537145409671),(1530,12550750355),(1531,4243215057748434223118),(1532,94905289007702009469853725),(1533,8781690634857772146863),(1534,1103514961828012178),(1535,9150670557827942441133),(1536,1950085030084952078),(1538,1693422187489157176),(1539,8966135548799832473746),(1540,114852675792886373519155245),(1541,8486502191235264069766),(1542,4722884447410435317786),(1543,1094498968963571890),(1545,6125438744705404038538038238920710),(1546,73450582456316567458594962),(1547,1040432681274695830),(1549,32644945066119525420056590),(1550,8966176092743833968815),(1551,8855274904080005603375),(1552,111829918476942290041921591),(1554,4722888963654446407730),(1555,1094503914617938054),(1556,11437499272096421175334),(1557,132504104665261),(1558,6369444173129812637842476311650351),(1559,111225640025577860217970735),(1560,8523413698179507732623),(1561,73148867591322213893497014),(1562,1080994218401956017),(1565,8634058074443668545626),(1567,139104597401805),(1568,1071985919098724522),(1569,9664061455),(1570,16979435613),(1571,76473413397078220452782240),(1572,55012618834602977764950150),(1573,8539466439748039542110470267093014),(1574,105560699969583),(1575,1504258906229702670),(1576,12765664862997775466522),(1577,1071959527463968938),(1578,13577380161131920097297),(1579,132503701938349),(1580,1089973926376087722),(1581,8781492451183923945640),(1582,15435751495),(1583,9150454355355390812312),(1584,9298276039463032750258),(1585,1139547061408858292),(1586,1094477526070321287),(1587,16980516984),(1589,824256600088977543),(1590,9298276039463032791218),(1591,1085464278964977830),(1592,109420848037343917704527946),(1594,8781690634858845749382),(1595,8966189605742276296870),(1596,1035945574924869696),(1597,73146875099735434166681735),(1598,9150638968851158327395),(1599,1089973926577488042),(1600,995415378779332754),(1601,8634076146023963771018),(1602,626472622171621152805172674760),(1603,71937949244090909535092874),(1604,9335169526511208620205),(1606,15772401839),(1607,102816753819818),(1608,12766061192959392145434),(1609,1085498367650988208),(1610,626472924476863033858091172009),(1611,224308023312483),(1612,132504104468526),(1613,1504261105521393734),(1614,106114953125934),(1615,999911827956801684),(1616,136902151151776),(1617,8670987648018593210506),(1618,1058473471284658342),(1619,105556874756128),(1620,1139544862318518449),(1621,16175194339),(1622,1139544862251368620),(1623,76473561182699992212930731),(1624,13208386729564038815782),(1625,8781483441785578791054),(1626,869297544567799968),(1627,1094506113641406611),(1628,9298158932127147884700),(1629,1414190210337841178),(1631,12953452689),(1632,122609775304850),(1633,8781690634856295686279),(1634,8781442908838773792903),(1636,96217066512527),(1637,6494042137350181625991),(1638,1071953480082710663),(1639,1004399485672153223),(1640,130304208887976),(1641,8228076619823022727334),(1642,132503232192687),(1644,1085496717980590253),(1645,8892402616801242251433),(1646,1067475718978773158),(1648,8781704123665549222057),(1649,13577348635934797389872),(1651,139104396075228),(1652,106115221495953),(1653,1121528814205984944),(1654,1053963273782313164),(1656,626472622208528154501192302766),(1657,8670987650769452351531),(1658,136902151110825),(1659,16980582641),(1660,139104597450987),(1661,1932092074401251350),(1662,1441187618913386528),(1664,136355549880488),(1665,16108036281),(1666,13355929156955920621615),(1668,1761304),(1669,71939831077705953421156518),(1670,121510666264714),(1671,292766414593564689),(1675,2744448),(1676,120960977617050),(1678,101167351849095),(1680,75264635363083714307678375),(1681,133605830647955),(1683,74962256325246109491724454),(1684,12953329680),(1685,106113677533265),(1689,13872528070710124879897),(1690,1103480874954039442),(1693,1121523862846480534),(1694,134155989352568),(1696,9150639029324163661929),(1697,133606435152087),(1699,15503941807),(1701,8892389086209204658342),(1702,120960977551514),(1704,931005871798913197877985361976),(1705,12550594707),(1707,16980476123),(1710,72846562340433964538658987),(1711,76171477315281164759916679),(1712,139104395952301),(1713,59822521210098784730594229708680224808),(1714,623996742166819330510323900585),(1715,16175128791),(1717,14832820381),(1718,13577366650333239312401),(1719,12953518225),(1720,3506368),(1722,56524108186546687029100686),(1723,842273747646120104),(1724,1089950282312196177),(1725,1085494517749383337),(1728,1121499123834757255),(1730,1071962826737049773),(1731,136902151102633),(1732,74962440589999571635273880),(1734,129205167063215),(1735,1121529913448865973),(1736,1099011914909573335),(1737,8191345281055143190685),(1739,9187573052623585460403),(1740,105563586428961),(1741,1094477526137757831),(1742,6899911046515666509959),(1745,1139547611231699154),(1746,576527280541982745),(1747,626472622319213125292392915116),(1748,136899332292742),(1749,136902151151792),(1750,576519582752784426),(1751,118209782145048),(1753,76171182144862937689759914),(1754,131951059410991),(1755,999919527893614667),(1756,1826906),(1758,1040432681274720431),(1759,8523238036351483216022),(1760,601709892007997355495731306649),(1763,1558374120105402394),(1764,1094507216642728117),(1765,8671010152272834715817),(1766,16309346410),(1767,15503081578),(1768,106114684625049),(1769,71939609680763665520124038),(1770,11437499272096421175318),(1771,136901614297260),(1772,824254950418882710),(1774,101716906573991),(1775,13355960682153648021546),(1776,1139547611231748280),(1777,11142315338119512449041),(1778,8486484121854260568154),(1779,75264524642109965081100456),(1780,9150620988537844391975),(1781,16175194158),(1782,139103120334993),(1783,1094495120403939478),(1784,76473708765659781815255213),(1785,11437787536558037327910),(1787,11806425149670160719904),(1788,76473745411448850015985837),(1789,138554573168781),(1791,1080969473349263407),(1792,34456525915544702910005271),(1793,8855301948225745174700),(1796,106114617442449),(1797,12953444497),(1799,1099011913835569335),(1800,1117027412125221016),(1802,8966171583096624259217),(1803,297140974715081595626671513649),(1804,747805852612901954708832616486),(1805,69521278372144197561409710),(1806,98967926202513),(1807,1139547611030438069),(1808,6863017558368784269427),(1809,222109000056931),(1810,37783396502000237560561704),(1811,1139540460647653546),(1813,63145794043468081231188187460934246448),(1815,6125540256393235927987932551790632),(1816,9335174031210549403860),(1817,1914089222441812010),(1818,8781474434586323828871),(1819,121510397894811),(1820,1085498367919128721),(1821,122056328028305),(1822,1657386792259166225),(1823,8966135553199758000274),(1824,1396207697397170198),(1825,1035952721415782575),(1826,16712081617),(1827,16175055023),(1829,183632065593358),(1830,1121528813266370720),(1832,122060555886737),(1833,139104933011676),(1835,1139531664957284528),(1836,13872496542763753201720),(1837,103371201177185291740823574),(1838,891425031574052344718489354278),(1840,16711917787),(1841,1121502421631434912),(1842,101716906614955),(1843,1121518366965891229),(1844,61479310120983581885907971940762877992),(1845,9335174031210683621558),(1846,11142099159290017587238),(1847,950361788171845811),(1850,16980476061),(1851,16174817433),(1852,1089998668676251814),(1853,73451025250240728497700998),(1854,8781713157803979694253),(1855,1071985917487882413),(1856,11585037196439035723823),(1857,623997044361407791257462661287),(1858,139104060121269),(1859,106114953076896),(1860,1139543212849725616),(1861,828762948696744074),(1863,1139544311555612853),(1864,13429788193594314154028),(1865,70375657103382),(1866,7261399777570449922909246547361830),(1867,12349341825),(1870,9187564038278176047261),(1871,869293695404605585),(1873,74961592134360418762358936),(1874,1360122824748253201),(1876,797207507151290400),(1878,130845172359183),(1879,9187564047073396924585),(1880,3408064),(1881,8228072111824878878862),(1882,76473745663672971553325268),(1884,599233708074473546525510582444),(1885,16980533461),(1887,981887534513750154),(1889,106114416181401),(1890,15680196387296646717487),(1891,11142342363015744405542),(1892,15975961310911032279054),(1894,28723617905),(1895,62870525914072482363588744),(1898,1085494515534741673),(1900,134702188298408),(1902,119859250946183),(1903,8043622682736641327242),(1904,1139532765475348633),(1905,601707171445247327774319198361),(1906,1040455773703315625),(1907,13208413754460270772311),(1908,100615582834826),(1909,9335142493365686681770),(1910,133603213615258),(1911,131945757810735),(1912,1035930174715650106),(1913,13355924648408021164079),(1914,13651108582384393183282),(1915,111829881506892948957519927),(1916,9003105606937009897652),(1917,133044866834483),(1919,73148683038287243408384145),(1920,74962367014719950362878150),(1922,108203104088588605979025455),(1923,111834936590322284357967927),(1926,7626800101776549144912080545464376),(1927,102815746875531),(1928,69823805015474982675021977),(1929,1139544862251368629),(1930,15975961310911032246286),(1931,11142887365099632590862),(1933,1085473625149341856),(1936,1080963428250927248),(1941,1139544312495554741),(1942,981887535050621074),(1946,16308322406),(1948,54407565547911714012545164),(1949,73148720008353628869181578),(1952,1135043461848514770),(1956,9298212957725321977899),(1957,1085489570752233625),(1964,11585257889863274291250),(1971,1139543762806513837),(1972,1080995317913796655),(1974,1053939631262097546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37240aac7730fb1 0xdd449f83e1132e 0x42c07f84510c66 0x1fac49a87df011e) (w 0x2b45e087c11182 0xd32047c1070bca 0x10a428185370d4e 0x179413b87dd0d9a)) (q (w 0xd2c3ed80010fae 0xd143ec88ef0faa 0x2b9c32a83750fc6 0x24d4256860708a2) (w 0x2b43f08bc10f82 0x1e2439983eb0ef6 0x23043f587e50cde 0x9da07fc107011e))) (q (q (w 0x118a085c107126a 0x246428d87e909f6 0x836158816b03ef 0x554707899f1c35) (w 0x1f7c0fc820d0fae 0x1f845e087c1126a 0x19bc3c48733015a 0x23c46087eb0fca)) (q (w 0xdd20aac10701fe 0x1dcc3ec88ef133e 0xecc04e8cc8841b 0xfcc1fa879107f2) (w 0xdd4037843b00b6 0x3aa02dc8ef10f6 0x2ed465d8491008e 0xd145bc85a31eb2)))) (q (q (q (w 0x59c0b7805b0fb2 0x8343eb81f702c2 0x1f7462e81550faa 0x24d43ef84ad0216) (w 0x1c7c3838bc10f82 0x1dec05687e11d9a 0x1ccc333868d07d6 0x1fac3f2866f0f12)) (q (w 0x3fc083808f1182 0x141c1a7866a808f 0x3fc08380ad008e 0x141c4e080fc808f) (w 0x41c49a80ff015a 0x1f7462e815480b7 0x16c2dc82770faa 0x11c08380ad126a))) (q (q (w 0x1f9c2838eb4808f 0x11f44ce80e50b32 0x115202dc7dd0fbe 0x1994761408f904a) (w 0xffc3f2409d91b6 0x8c454f40ad8f22 0x191433140eb80e6 0x3fe5aa87e681fb)) (q (w 0xfc2085c3110f11 0x54446141558762 0x7de6a98f2c82cf 0x1d5a106c4550fc1) (w 0x20da107c52b0e3e 0x343a188c82f1dce 0x10ba1a6c791045a 0x6c410b8cf70306))))) (q (q (q (q (w 0x2a24504821f0476 0xd343ea833b0cd2 0x2de46cc829b0fb2 0x1f6c3ec84e10fbe) (w 0xec40e043898f82 0x319c17483f50766 0x1bd40d8835d16ee 0x8ec11982370e0e)) (q (w 0x14ac3338a09043e 0xd341c48c5d1a1e 0x1f743348d990f22 0x1f7c5bc829b09c6) (w 0x1f043ec833b09c2 0xfac4f741c18fb6 0x319c4f588fd0f5a 0x1f6c14d8669120a))) (q (q (w 0x2822119c1c10822 0x339c3f182378376 0x139c119824d0faa 0x13843ef8b790536) (w 0x1f6c3e087d90676 0x2e5c3f342338382 0x3a4c103850100ee 0x1a0406481610d4e)) (q (w 0x137417782cb0592 0xb4c14b84850fd2 0x9840dc81b306b6 0x23f437a86c70e86) (w 0x199c3c486df1412 0xa6c27187dd1546 0xcec27087df16f2 0x1f6c11787c10fb2)))) (q (q (q (w 0xaf214bc2330fca 0x1f5c26e83f508b2 0x8640b0818300de 0x18043118e1d042e) (w 0xec424984151156 0x1c7c38386691b9a 0xa6c33386db0a56 0x85c56b8e1c8433)) (q (w 0xe94517816109f6 0x394c3f087e50fd2 0x1f74334821918ba 0x1e1c39882330382) (w 0x28240d886df04c2 0x1f6419d87df16f2 0x1f5414d87db0f82 0x138c27084e7052e))) (q (q (w 0x23f403c8ee88433 0x142439386770866 0x124c3eb83ab0afe 0x1f9c3ab841f15b2) (w 0x1d7c0d887d50432 0x282414b871f0dea 0x1f9429586670f0e 0xa6c3ee86690466)) (q (w 0x1f6419d87df16f2 0x13840e087db0f82 0x39dc01e407989c6 0x1d5c285871b1896) (w 0x1f7c20f84e719ce 0x9b427187dd09c2 0x43eb87d90fce 0xf446a88248383)))))) (q (q (q (q (q (w 0x1c6c38c8c4b140e 0x1f7c20f87570a16 0x9b427187dd09c2 0x43eb87d90fce) (w 0x59c788815e8433 0x8ce2738151060e 0x1c6c19383a90925 0x8cc01e8c4b0dc2)) (q (w 0x1f7420f80010cd2 0x2672119c26d09c6 0x209414bc6610b32 0x13ec77b875d140e) (w 0x139c0e082190466 0x138c3ee84e10fbe 0x43eb87d90fce 0x30843038b8c8383))) (q (q (w 0x11843f4870d0eba 0x107c3d6803d1502 0x138c3ee84e10fbe 0x44ca87d70fb2) (w 0x2de40e08c5d0fce 0x1e427087df0fb2 0x2d2210cc4e30fba 0x1f7c3f18757156e)) (q (w 0x7043f082190fce 0x138c3ee87e704da 0x2de403c80010fae 0x70627087df0fb2) (w 0x288a10cc4e719cd 0x27ac3f48c3f0c0e 0x1f9405a87e1090a 0x394c04742338432)))) (q (q (q (w 0x427384e30466 0x86610c80b50fc2 0x19a41218ce106c9 0x29a42cf8cda8467) (w 0x1f540dd89a7104a 0x1f643ef86690466 0x19842c087e309c2 0x7cc62f423389ce)) (q (w 0x8cc0af816782ce 0x197c30d86210cc2 0x139c0e08b8f0432 0x59a03cc0790002) (w 0x59e27386610002 0x1e2c0e0c4ff150d 0x1c8c39584b90882 0xeb41d986790cfe))) (q (q (w 0x33420f8493091e 0x21d42f74219819e 0xa6c20f878b09fe 0x864081872b0002) (w 0x1e408f84e70c96 0x33c14d84e10fbe 0x1c7c27187dd0f5a 0x8660008eb10eba)) (q (w 0xddc4b98bfb0fa9 0xd6a119ca3907a2 0x237416987d51786 0x98418d82670596) (w 0x8cc25c844111d2 0x13f433c87e10e46 0x142c18f81050206 0x15741d887790eae))))) (q (q (q (q (w 0x25d43ae86f50432 0x19a43258eb10cce 0x1f7c20f8079023e 0x1f6c14d87e709c2) (w 0x33c06680c90002 0x1c1c27187dd0f5a 0x1c4c5b842198e3e 0x414d852b0432)) (q (w 0x13843ef87d70fce 0x239a10cc4e30fba 0xa6c3ed865f1ca6 0x8643eb87ad0002) (w 0x4076421989ce 0x139c5c7814b1ca6 0x99e31e88488467 0x99c4b9863d106d))) (q (q (w 0xaf40b08cdd0faa 0x16044ba86db10be 0x198475886670f0e 0x394c5928607129e) (w 0x263c27384e10cbe 0xa6c27187dd0432 0x1fa2133c0790466 0x253c3c3885f0c7a)) (q (w 0x3252183c8750536 0x141c22f854d06ee 0x1c4c183861b1df2 0x263c15886690a56) (w 0xa6c10643078536 0x86403c82330562 0x57c18380b509c6 0x139c5c7823304ce)))) (q (q (q (w 0x138c3ee821900f2 0xa6c77d888a841b 0x8644c7894f0467 0x99e10684e30fba) (w 0x52c1b38d890cbd 0xac403c84e704ce 0x52c1b642678432 0xb743dd430790aa)) (q (w 0x1ed416e88148637 0x29745b8831a863f 0x14ac1198713063e 0x83413383070536) (w 0x1f742708219131e 0x8363ec807909c6 0x8344f288551189 0x19c4f5421980f2))) (q (q (w 0x139c09886fb0467 0x99e03c820d028a 0xc1e106815901ea 0x57c0fa80f50261) (w 0x8340a28661060e 0x27aa07ac4e700f2 0xc1e03c820d09aa 0x5843f98a5f0a59)) (q (w 0x1b1c42f820716ca 0x3b741c686670f0e 0x37fc1b783e5025a 0x138427186690b56) (w 0x7e4303829b028a 0x167c4f5431b9886 0x197c33082190636 0xc6e03c84e7041a))))))) (q (q (q (q (q (q (w 0xe341f28edd0259 0x91c29685ab0906 0x1f540bc8d0b034e 0x138427186690636) (w 0x198403c820d028a 0x3704603431b89ce 0x3304271831b0a0a 0x8340a286fb0186)) (q (w 0x139c32f862100f2 0xc7e0778dd88637 0x167c1678161115d 0x310c10689eb01de) (w 0x141c603831f0faa 0x188437d80c31982 0xa6c18d86670d8e 0x3d4183815f0432))) (q (q (w 0x514330865f12ce 0x30e2738079041a 0x27aa077c1610749 0x198406180f58b32) (w 0x472061c4e7041a 0xf94049812d17d6 0x30c01b89eb07ba 0x1384330830702be)) (q (w 0x1e4106814509ce 0x5546278f348187 0x5740628266823b 0x83203cc079041a) (w 0x1e603c80c3090a 0x240a061cb27041d 0x8363ef87e718ba 0x197a10cc30d0d65)))) (q (q (q (w 0x141a133c4e70c8a 0x3ad46f08b8d1c62 0xc1e27084e30c36 0x1f7401e871311c9) (w 0x15340d180910a56 0x1f7462e805a8637 0x86414d852b0e26 0x142a02dc4e309c2)) (q (w 0x16c521899d0b32 0xc1c18d84810cd2 0xa6c242826708fa 0x138c27080790432) (w 0x2cc40af84e70cc2 0x25b43c8405b89ce 0x39e438383770fca 0x2df414d81a70a56))) (q (q (w 0x14240378dcb02f2 0x74477f812512de 0x6ac65241258cd2 0x3c3c0418d1d004a) (w 0xeac2bf850902fa 0x35c4383866907ea 0x138403c812500de 0x6ac73c85088433)) (q (w 0xc68e817b17be 0x99c787808284cf 0x1e4092821906ee 0x11fc070421989c2) (w 0x6ac2a78dbf1706 0x197a133c4e300f2 0x139c1c683710c5e 0xcd4004430789c6))))) (q (q (q (q (w 0x5f465281ab04ce 0x142417f426780f2 0x16c334830704ce 0x99e270807902be) (w 0xbfe14d8c4d0b99 0x25404c814900d9 0x1e6c77a879c80db 0x11ac130806d1af2)) (q (w 0x138c00f802910da 0xc1e1fb800309c2 0x6b42e5806d1bfd 0xc1c6528531034e) (w 0x160417f83f707fe 0xa6c33483bf0af6 0x13ec0bd8eb10eba 0x13840018bdf0a12))) (q (q (w 0x1f5410c826715f2 0x1d4403c815f024a 0x3bac270829b07d6 0x6b63f2807909ce) (w 0x6b410cc0011dd5 0x1b20d6c07909ce 0xbfc00f81a707ee 0x21c45218c3118ea)) (q (w 0xa6c1f587510cd2 0x30bc3f0401f89c6 0x99e6f487db00db 0x7c3ed806d0fd1) (w 0xfac3a8852102c2 0xa6c33386c716ca 0x15b431783710fca 0x198432f85810b32)))) (q (q (q (w 0x57c09287d503aa 0x6b40d8807909ce 0x199a00fc4e100b6 0x54c6218ec9104a) (w 0x6c400f8e870faa 0x1e40af8125035a 0x97a00fc05b09c2 0x1b61b2836702a6)) (q (w 0x58469382c904cd 0x1d4436387e50a42 0xa6c1f586670faa 0x6c40e8856d00da) (w 0x160432f832d0556 0x7c0ad866112d2 0x16c03c84e70cd2 0x20cc4d38844803f))) (q (q (w 0x49614d85ae80db 0x20d41888de51061 0x1b409281ad9046 0xdbc0d8855b1486) (w 0x16042d589f302b6 0x19a4330865f16f6 0xa6c3c387310a16 0xa6c03d87da80db)) (q (w 0x1384036807880f7 0x139c02d801f09c6 0x3ec41280c280db 0xdbc1b98969065e) (w 0x19843ee8c3316f6 0x138400f806d0002 0x138c02d807909ce 0xaac6598312803f)))))) (q (q (q (q (q (w 0x382c478824b00fa 0x138433489091e5a 0x13c435e406d8002 0x25a412b8e8706ca) (w 0x1f6273866902da 0x403688970775 0x242447888c51212 0x2c4403c821900fa)) (q (w 0x139c32f805b003e 0x3ec3ab87dc80db 0x3ac438c8079065e 0x1f627184e100da) (w 0x269c4138c25108d 0x2ec2061c29b0fbe 0x30c0d88b351406 0x1f4130816d12d2))) (q (q (w 0x19842c0850b00f2 0x1b4273865f0c0e 0x1b6271801f09c2 0x205441b8d330f69) (w 0x339c036407d8536 0x158200fc4e7003e 0x20641d887890e86 0x2222036c29b102a)) (q (w 0x1f943f480c398ba 0x5b612a8cbe824b 0x324c10cc8251b49 0x37441b287ad0356) (w 0x149c3a9425f8fd2 0x90c0ce86950faa 0x19a412f81a704ae 0x5b4310860700b6)))) (q (q (q (w 0x7c32f862302be 0x43eb84e700f2 0x1f546e6875284bf 0x97c2ae8ce711c6) (w 0x181c02d800102da 0x7c32f862302be 0x21b20b6c4e700f2 0x1dba0fbc28703ee)) (q (w 0x37343f287e1045e 0x164c0e887d50fd2 0x19840b687db0aba 0x139c03c805b003e) (w 0xcb42fb837e84bf 0x1e4270825f04cf 0x97e00f84e70cbe 0xa6c3f4896310d1))) (q (q (w 0x139c32f860705ff 0x333202dc05b02da 0x7dc42988ed034a 0x16c143886d0fea) (w 0x197c311815f04be 0x139c2708669003e 0xa1c058401f80f2 0x1e400f811904c2)) (q (w 0x59c17f405b89ce 0x181c5728c331ca6 0x19845928d610cbe 0x16c03c801f09ce) (w 0x16e11785cc803f 0x197c0ae803112cd 0x72c2c78f3a80f3 0x1e425f8ae50b36))))) (q (q (q (q (w 0x5740188c628163 0x208c4a3882e8063 0x6b208cc8371062 0x1e1c38c8731067e) (w 0xb140158d211d62 0x16f43f282151aea 0xcb4256829b0cd6 0x3afc198804f01f6)) (q (w 0x7bc2648bf50872 0x2c4018865903e6 0x7c03c84d1097e 0x2ad447440318002) (w 0xa6c256841f181a 0x1f7403c86070002 0xa6c2e48826809f 0xcc407d8c0d0002))) (q (q (w 0x2c4256804f114a 0x1f9c03c80010536 0xe1c5588c62809f 0x262400481ef030e) (w 0x5640ae83310392 0xc603c88c10062 0x1c7c01880fb0ead 0x12fc02788231ae2)) (q (w 0x266c00080790162 0x2674316403195ca 0x45a018cae50062 0x7bc33084d1097e) (w 0x22145128a91196e 0xc600f80310cd6 0x35b2027c30514f1 0x1e640d87991bfe)))) (q (q (q (w 0x2c61c1816f0a35 0x107c5b888fb149d 0x1ef46f687a682cf 0x282209cc1370272) (w 0x1a020b6c1010676 0xb5416d8bbf1cda 0x6e403a8746835b 0x726069826a8373)) (q (w 0x7ce1e383cf0ac1 0x7de0cd81930a2d 0x1b3a12fc4d316e9 0x260454d86ed0566) (w 0x9ae19e81bb07d6 0xb1640584fd1011 0xfd217fc1bb10f9 0x31e408543078e0e))) (q (q (w 0x16dc63b410b8536 0xc6e2728aba8623 0x42a18fc4831269 0x42e40a88190762) (w 0x2f6c02283810df1 0x7cc1c984250836 0x1de427e8bb707ea 0x1d0c38283b102aa)) (q (w 0xcd6295871f0f12 0x140c396817110dd 0xcfe3c487330a2e 0x2f740af8a0b19e9) (w 0xdfe5e789c6869b 0xe1e40d8dff0e7d 0x14fa0f6cf6d03d9 0x2d243d04389928a)))))))) (q (q (q (q (q (q (q (w 0x2d243f1438d8f3e 0xe9e3f087df0727 0xb3c16881ab1aed 0xeb6389845c8753) (w 0x221a1ddc00518f5 0x2a421e0c2f110c2 0xa1c4e58e3f0172 0x7141208c6e8173)) (q (w 0x7c6f643c78302 0x149c0d58d2687a3 0x1bfc309886887ab 0xfac376835b14e6) (w 0xfac3a885cb0a7a 0xd6c2e0865287b7 0x1fac4f487e487c3 0x1cac30681c087cb))) (q (q (w 0xecc1d8867f13aa 0xece13e8e3e8383 0x185a1f7c70118a9 0x2da42f484098ece) (w 0x160c1a08563149a 0x199c3468a950e86 0x102220dc33d142a 0x1d942e5440996d2)) (q (w 0x158c526841b0bd2 0x2a543a189290682 0x285422086670d1a 0x160c4ed83cd067a) (w 0xd041cb8a8a8683 0x287c2e582db079a 0x1bd454a89290d9e 0xcf450a84410cce)))) (q (q (q (w 0x1bda1a0c58313b6 0x101c01c844f00ca 0x134400f84f914fe 0xe5e0db8e248073) (w 0xf3625784170ef1 0x3a1a20bc9cd1339 0x24d47a5441b9942 0x3932212c4e10e16)) (q (w 0x364a21cc4e11cc2 0xbb447f443b898e 0x249c27c4445844e 0x11661e78878889f) (w 0x21ea23fcadb0cc1 0xaf2247c0270042 0x27cc324449185ca 0x27ca25cc1d1191e))) (q (q (w 0x7c64644d383a2 0x7140188c5889ab 0x3b542a48d5c89d3 0x13ae12386690732) (w 0x29aa278c2a311b9 0x18dc54e44f786de 0x1f6a280c3530536 0x193c2f845398002)) (q (w 0x2406b89a08a9f 0x25b206bc00103b6 0x16dc73d41db87de 0x9a420e85f487df) (w 0x1d243a586790d5a 0x6642e08591157e 0xe54021801103ca 0x1b1c65882091536))))) (q (q (q (q (w 0x1d743c487330cce 0x13f46d683cb140e 0x48c0908b6683cb 0x9a600089d68243) (w 0x2a3a1e5c54902bd 0x35945ac441d868a 0x156e68b8c9a8aa7 0x25ca2b8c4fd0db9)) (q (w 0x122c474458f8b02 0x18241368a8f15b2 0xc4618887e68b23 0x1c743a1858f0cb9) (w 0x303c3f34599976e 0x16be00f866a8b4f 0x324a2decda71959 0xaac31083130356))) (q (q (w 0x27fc00086cb0282 0x314c19483651b0a 0x16ac1b784868b87 0x1fa441288688b93) (w 0x181c1b289ff05a6 0x36146c685c3195a 0x117c2968c5c8b87 0x1f5c15d86d90e26)) (q (w 0x98444981ab004a 0x8442e1832f0d62 0x1f7462981cf05a6 0x1b2c000803d06ca) (w 0x57c31181408423 0x506578819f0652 0x1b2c0a082110435 0x5061b28d8518a6)))) (q (q (q (w 0x2314000808f0fc1 0x36341b28cad0c36 0x368a047c5bb0b6a 0x24c20cfce531c6e) (w 0x714198819f02a2 0xd9400080c1011e 0x23140a0408f86d2 0x23e1b2808f1b0a)) (q (w 0x57c5ee8623195d 0x23c1258243047a 0x92c26a8cac811f 0x355c412820e8183) (w 0x1f7404781510b92 0x18ac269824b188e 0xa9c19780fb0c52 0x306121815f0182))) (q (q (w 0x7442de801f1c8d 0x3041b2818f18fe 0x3162060c08f0002 0x404780c1038a) (w 0x7bc51d8e86811f 0x3060ae800118b2 0x1eb43f482190fad 0xda46fc80ec8283)) (q (w 0x63e0ae800106ce 0x198472989bf18bd 0x54c27a81590002 0x30604780c1031e) (w 0x30aa0cfcae513d5 0x67c06086431262 0x15b41a640c18002 0x2d546568e6b12d6)))))) (q (q (q (q (q (w 0x190c06080010c36 0x2cd427a8e86833f 0x18a4107c19f0002 0xd9c0a989be8423) (w 0x83c0ad82a306ca 0x190c108865d011e 0xcb427a841a841f 0x1c54106420f841e)) (q (w 0x2cd40d88c431d92 0x190c00087d51662 0x83400f8afa841b 0x15bc2b6803d0a4e) (w 0x23c3ee89090ad6 0x2cd432f86270cc2 0x6740d3819f0002 0x2cc40af8cf504aa))) (q (q (w 0x1f5a106c0c1041e 0xf43f08c430102 0x15ac2b685270faa 0x9845fe800703b2) (w 0x6740d88255041a 0x57c59a8cf5034e 0x83c32f86611662 0x3040478001033e)) (q (w 0x1c4c62e845e8103 0xa2c0b582bd0db2 0x1f5401e87d70fc2 0x4040808f0fba) (w 0x1ee406887fe811f 0x23c00f8a6e833f 0x32b43038140841b 0x410680810182)))) (q (q (q (w 0x20600f808f147e 0x57c48483291c4d 0x23e12b85b10ba2 0x30404088c51219) (w 0x30644e8b0a8103 0x394a0a0c4bf04b1 0x20470f8b350f5e 0x6ec3ec420d8002)) (q (w 0x11dc0c7420f8fc6 0x31fc14081a502be 0x204196836706d2 0x6c414d8001041e) (w 0x364413b8b0a831f 0x2f7453786330a0e 0x2c2a107c40309c6 0x11bc201820f01f2))) (q (q (w 0x63c0d8847508e6 0x83e65a829a81f3 0x57c12b80dd06d5 0xa6c2018859041e) (w 0x29a414d40dd89e6 0x34405f88508423 0xa6c00088030fba 0xdac10885fa817f)) (q (w 0x1a6210cc18f0536 0x3ec0198bb70e32 0x3443e983c50f52 0x399c4ce8be50662) (w 0x200c0af87bf1072 0x13cc27384ad0002 0xa6c18682d3090a 0x19bc53787e484b3))))) (q (q (q (q (w 0x1f743f181bd04b2 0x63c07c80dd09ce 0x1a5a12cc2190362 0x22c01982bd0da2) (w 0x1ee43d1819f1346 0x84414d80010ffe 0x1f8c0de83c5099e 0x3e406e84850fba)) (q (w 0x86416981b1031e 0x112c1ba829b158e 0x6c40c780dd0902 0x1efc5f280be8067) (w 0xcc2df866f02be 0x864186848504b2 0x63c07c80dd0536 0x37424089350362))) (q (q (w 0xa6c1b481b1031e 0x6c414d80dd1942 0x1cc5fb4033831e 0x210205fc3f71086) (w 0x2fc33683a317ee 0xbcc67687e70252 0xfdc2088443178e 0x19a427c8aff136a)) (q (w 0xc2c0d585070f06 0x21640af849504ae 0x2fe14d87dd0806 0xa6a06ecec50dad) (w 0x1a6c04541299e36 0x31c15d81310db2 0xf141968bf504c2 0x1ee43d1819f0117)))) (q (q (q (w 0xa6c00083750ffe 0x344045413185a6 0x200c3df87a9133a 0xda40f881310cde) (w 0xc34094815f17ca 0x2fc242848108fa 0x83c3f181bd05a6 0x407c87dd0066)) (q (w 0xce0d8818f0536 0x63c1078a690bf5 0xa6c019836b0362 0xe0c00b87368067) (w 0x1e5c038802f0162 0xb8413780bd1286 0xaf415f82d305ae 0x6ec14d80d101ba))) (q (q (w 0xc3c74b401782d6 0xb414d80170f62 0x1bac0dd88090842 0x17942858293058a) (w 0x1084337880d005a 0x63c0198b3d1e92 0x6ec0fc829b0002 0x83414d40178fc6)) (q (w 0x2002017c1b10bf6 0xa6c00087ff0ce6 0x1f6401788248067 0xd92017c7e30376) (w 0x266a038cc2b011e 0x24fc2f1808b8b3e 0x1b2c0d58cab15aa 0xd8c6478c7f0626))))))) (q (q (q (q (q (q (w 0x2040c581510002 0x1c4365408f8536 0x23340408331011e 0xbc14d818b0fb2) (w 0x6c43f181bb002e 0x32a4335401783f2 0x95c1288ed9003e 0xa8c534402f8536)) (q (w 0x19b440040718536 0x62c466408f9006 0xbc03883670163 0x1c62fd802f8536) (w 0xa3c1848d6f1e41 0x209414d80011742 0x2f6038802f03f2 0x2f404084751049))) (q (q (w 0xbe038802f0536 0x41478df11d71 0x202038c2a30536 0x4147807108ea) (w 0x2092038c2a30536 0x5ac49e40bd970a 0x310c3eb80bf8fc2 0x54c03880bd14de)) (q (w 0xda41b282d3003e 0x5c0fc829b0002 0x17ea038c02f04c2 0xa6c1b488cd0316) (w 0x23a017c071005e 0x3462038c29b0002 0x31b43f3408f897e 0x210c3368840817b)))) (q (q (q (w 0xa6c058836881bb 0x2c412889ae81f3 0x1f9a058c29b01f2 0x2c446640f98c0a) (w 0x4c67b389088253 0x158a0c7c5d30ac9 0x5ac27e8209129a 0x83672b829a833f)) (q (w 0xd94107c1510625 0x84614d800106d2 0x2e4410cc29b0c86 0x96614d8b91150a) (w 0xf41698a6f0715 0x10d44f580af055e 0x9dc3ee8601082a 0x188c5c789c50992))) (q (q (w 0xa6c017800102be 0x9642cf85a1003e 0x86409442598252 0x83610681288433) (w 0x4a45bc85990fc5 0x1ed417286d2851f 0x1fe44188837105e 0x4a43218001051e)) (q (w 0x1f62147c5810536 0x27ac14782af9212 0x12fc26886590a8e 0xbc0fc820d095a) (w 0x864094859f0b42 0x1f7a106c2590fce 0x1afc4ba87e312e6 0x160400b8c43040a))))) (q (q (q (q (w 0xa6c106825b043e 0x266c3158b148433 0x1cc60d428f938a 0x202c40387970762) (w 0x24240af828f0432 0x167c106821f04b6 0x7e414d85810b42 0x964094802f002e)) (q (w 0x7e47b382ae841b 0x964094829b005e 0xa6c0a98ac48433 0x81439286be851f) (w 0x3a141b2821f1886 0xbf425684bf0c5e 0x5c33089bd0cba 0x4a4147801f0c86))) (q (q (w 0x96410682190536 0x1d6469484f8841b 0x27c210cc29b00e6 0x197c0c7844719da) (w 0x324c2c0859f07ee 0x15244ef8d7b0a8e 0x63e14d82570fc6 0xdc43ef82cd0fcd)) (q (w 0x160466d8973033e 0x2424744876d0fb2 0x56400f802f03f2 0x82435f89750fc6) (w 0x4a40c787e102d6 0x410682570fae 0x8620c7c0170536 0x1db40c78cdb0992)))) (q (q (q (w 0x83414d8257003e 0x163c3ef41298252 0xf449f8c0f0bc6 0x22d43f382bd14da) (w 0x1afc360826d12ea 0x5ac6218209017e 0x1f8416981ab02a6 0x32ac6e8836506d2)) (q (w 0x24243ec81290b66 0x56412b87d70fc6 0x7e414d8001041a 0x209205fc02f002e) (w 0xa6c1b280bf061a 0x229432289308253 0xa6c000832d1212 0xaac3228210831f))) (q (q (w 0x67e14d8365138a 0x1afc3f388bb12a9 0x1f040808205170a 0x1f7c3eb88251b6a) (w 0x54c0c7819f0fb2 0x7e400082fd02a2 0x19a405f802f002e 0x4a414d836906ca)) (q (w 0x63e583832c8253 0x129c33083d71869 0x3ec5bc87df097e 0x2e843f3419f8cd2) (w 0xc9c3eb882504da 0xa6c17e8001033e 0x22ec05f87d90cd2 0x5c10f82050d7e)))))) (q (q (q (q (q (w 0x7e40178129031e 0x5c05f85fa802f 0x13ec2f680f8802f 0x8c44d1402f882a) (w 0x4a610482050a76 0x310a0c7c0bf1049 0x67e14d801704aa 0xc340cf805706d5)) (q (w 0x67e0c780170536 0x2fc106ce1f02bd 0x2fc2fd819f031e 0xa6c5f28c42831f) (w 0x5c0c7829b00ae 0x26fc5c480fc802f 0x5c2d740fd834a 0x2e2c2068416802f))) (q (q (w 0x17ea0c7c01f02a6 0xda200bc0bf002e 0x63c0fc836701fa 0x28b205fc29b0bf6) (w 0x165c1fd40fd89ce 0x1cf400b8e6304a2 0xb601685e50536 0x2fc01680fd1c99)) (q (w 0xa5c00b402d802e 0xb40c585fb09ea 0x2fe1518364805b 0x3f6016801f1199) (w 0x20920c5c02d1199 0x67e01680170742 0x12fc460893f114d 0x164c6738b91137a)))) (q (q (q (w 0x8660c58211802e 0x1b6412cc4150759 0xb4c15182bd0c06 0xa3e14d87dd06ce) (w 0x21cc14784fb07cd 0x59c3f3862306fe 0x1f7404080d100a2 0x13443f682c71336)) (q (w 0x5c25684cd097e 0x54c01680330f5a 0x67c0fc82191e42 0x3842028c29b0316) (w 0x27344dd865f1336 0x54c07e802d00a2 0x67c0fc82191e42 0x28fa028c29b0316))) (q (q (w 0x113a0cfc01701fa 0x37210cc25b0822 0x144038816b033e 0x21ca038c211005a) (w 0x144019816b147e 0xb4038801701fa 0x14601688248067 0x1440af82510741)) (q (w 0x233401980170536 0x1abc028402d805a 0x5c14d802d0316 0xce00f8a3e805b) (w 0x5447a54051802e 0x14602888cc80e3 0x27aa06ec2571ba1 0x5c38585591642))))) (q (q (q (q (w 0xb441280dd00a2 0xa6c01688d50536 0xb621487dc802f 0x2092028c4e51459) (w 0x5c3ea85af0b6a 0x62e720852e81fb 0x3f44ce8645130d 0xa6c00b87d50ae6)) (q (w 0x190c6c3820c833f 0xa6c00b87d501fa 0x13543ea40fd833e 0x159a00bc0fd002e) (w 0x1f9a07ec1bf076a 0x17fc3f3419f98c2 0x84600b88cc837f 0x5c05880170bf5))) (q (q (w 0x2c674980178422 0x2a1a075c3ff01d5 0x1d0c2b087790c9a 0x84600b83b10f12) (w 0x329a128c3ff0d11 0x137412bc7db0476 0xa5e24288fc851f 0xff42e7835910dd)) (q (w 0x1dec584829b8a7a 0xd2c1f586ed0ea2 0x1fa41e887eb00d2 0x36643e087db0fca) (w 0xaae00b829711fa 0x5c1f587510535 0xbbc2c68e2a8537 0xabe00b835b05d2)))) (q (q (q (w 0x3942163c6ff16d2 0x2d62166c70b008e 0x93405c8b170a3a 0x176c3ec82d309ba) (w 0x19443b983511c72 0xfac3bd86570b02 0x10943ef84770822 0xf443f5834b00d2)) (q (w 0xaac16686690f82 0x5c0998d9911fa 0x1a63ed88fd090a 0x177c7078e45085d) (w 0x19543f285810c0e 0x87c20a898d0cae 0x1e043bc87d90ef6 0xd2c259877307d6))) (q (q (w 0x1f043ef87eb0fc6 0x13843ed866900d2 0x34f2155c017003e 0x140c28a85310a02) (w 0xd7c32a86a70c0e 0x1cc4376877b05a6 0x31743c383eb153a 0x2d41a584b30fc2)) (q (w 0x1f043ee87df0fd6 0x1f6c27180690bca 0xaac2ae801f09c2 0x175c62440b5802e) (w 0x74c4ad887114a2 0x1e34004837106e6 0x19a40bf82a70506 0xfbc28f81790a0a))))))))) (q (q (q (q (q (q (q (q (w 0x3c04175417989c6 0xf2a0bfc5050cd2 0x1414271849f0aaa 0xb5e3348d8483a7) (w 0x36f4530827d1c39 0x1fac36787d885c3 0xfac37682eb8fb6 0x19a446342f3802e)) (q (w 0xc4e00b877e861f 0x99a193c01707a5 0x2ae2133c4e10396 0x5c295434d83e2) (w 0x31e063804886a3 0x4ee3c8813b0f59 0x2a1a1afcd411089 0xd8e00b841f0c12))) (q (q (w 0x65c13682d503bd 0xe2e1208d4a83bf 0x1a1a1d1c0730a75 0x54c65043b58a0a) (w 0x181c67c43c59886 0xf4e21687e68797 0x1f9a13ec27d0fcd 0xa0c3f342818502)) (q (w 0xf9e30f87e68507 0x1f9a1f7c5fd0fcd 0x14143f343fb8c02 0x100e44987e687fb) (w 0x1f9a206c5e50a15 0x5c1b044218bee 0xd6e00b835a86c3 0x1f9a148c5e50521)))) (q (q (q (w 0x18843f3442d8c36 0x110e00b863c886b 0x18e2223c0170c7d 0x5c31d44a7802e) (w 0x133e2fc87e68993 0x172a269c0170b99 0x5c32944d5802e 0x13d600b865489e7)) (q (w 0x1f9a143c2870fcd 0xa243f345018c3a 0xd7600b835c8513 0x1422282c0170b9d) (w 0x272c3f345098bca 0x147600b888a8a17 0x287228fc9b30fcd 0x292c3f3452b802e))) (q (q (w 0x151e75d87e68a77 0x1f9a2a4cacd0fcd 0x5c1f5455590c6 0x159600b886887d7) (w 0x1e1a2b5c0170ccd 0x5c5034573802e 0x163e00b87888b1b 0x28aa2ccc9c10fcd)) (q (w 0x5c38b459f802e 0x16f65a687e68b5f 0x2bf22e1c78d0fcd 0x5c3c545c98bca) (w 0x17365bf87e68b97 0xb9a2e7cbc70fcd 0x130c3f342e7802e 0x174659587e68987))))) (q (q (q (q (w 0x2c622e9cc150fcd 0x118c3f345d78bca 0x176655487e688c7 0x1f9a0e6c0170399) (w 0x5c54345e797ce 0x17b647987e68bd3 0x18b22fbca410fcd 0x366c3f345f98bca)) (q (w 0x17f64fc87e68bf7 0x1f9a2ffc8850fcd 0x17946314601962e 0x18162f28b7a8c07) (w 0x1f9a306cb510fcd 0x37bc3f34613980e 0x15f62f2857c8c2f 0x260230dc017152d))) (q (q (w 0x5c3c0461d802e 0x188672987e68c3f 0x1f9a311ce8f0fcd 0x38fc3f34629947a) (w 0x18b62f28e828c57 0x10ba317c0171535 0x5c46b442f802e 0x18ee00b8a088c73)) (q (w 0x1f9a31ec0171e19 0x5c56c463f9dc6 0x193679587e68c8b 0x1f9a328c01715d5) (w 0x17947b346539a86 0x195e2f2884c8cab 0x2ed232cc01710dd 0x17944fb4663802e)))) (q (q (q (w 0x19b600b89328ccf 0x33c2337c6bb0fcd 0x17941de46718bca 0x19ce2f288b2877b) (w 0x1f9a33bc5e51681 0x179415046879abe 0x4362f2810c8543 0x1f9a344cd230fcd)) (q (w 0x233c3f3427784ee 0x1a4e39787e68d1f 0x1f9a34ac0170e8d 0x28943f3469796be) (w 0x1a6e47687e68d33 0x1362357c01712f5 0x5c3b944d9802e 0x365c3f346b18fce))) (q (q (w 0x1af62f28e788d77 0x10da35fc5e5107d 0x179459a44378bca 0x1b2e61387e68d83) (w 0x2af2368c01711fd 0x5c5c046d3802e 0x1b7675a87e68daf 0x2ab236fcda30fcd)) (q (w 0x179433a46e1802e 0x1ba62f28bfc8ceb 0x1f9a24fc49f0fcd 0x38543f346ef983a) (w 0x1b0e00b86c28def 0x1da237cc0171435 0x363c3f346fb802e 0x1c3600b8dac8e03)))))) (q (q (q (q (q (w 0x269a388ca910fcd 0x37243f34715802e 0x19f600b867c8e2f 0x1bf238dc5e50ead) (w 0x179461946fd802e 0x1c862f288128e3b 0x20721a7c34f0fcd 0x6343f347238bca)) (q (w 0x1c9600b892a831b 0x452387c0170e1d 0x17945d841158bca 0x1cbe65b87e68e4f) (w 0x1f9a39bc01711d1 0x5c604473f98ca 0x1d1e2f28c588e83 0x1f9a046c0170119))) (q (q (w 0x17743f3438f871e 0x1d265c787e68bbb 0x2a720b6c01702d9 0x5c22a474b802e) (w 0x5ce00b817288ab 0x14fa3a9c0171361 0x5c6d2453f802e 0x12ee00b84ba8eaf)) (q (w 0x41a08ec11d0fcd 0x21943f341078bca 0x168e00b85a28ecb 0x3aa20dcc0170371) (w 0x97c3f34769802e 0x111600b844484bf 0x1f9a1e0c0170781 0x2f743f3476f9dda)))) (q (q (q (w 0xece1d987e68ee7 0x1f9a11bc017046d 0x5c19a437f86fe 0xd0600b8340866b) (w 0xe221ddc5e50775 0x5c1f04389802e 0x16e00b805a87c3 0x7021edc01707b5)) (q (w 0x3d043f341c1802e 0x9ae00b826a8ef3 0x1f9a204c0170811 0x5c1e640b98172) (w 0xc6e18d87e6879b 0x13a219fc017067d 0x5c0ed44e98bca 0x92612487e683b7))) (q (q (w 0x1f9a0f2c01703c9 0x5c2ad45538aa6 0x1dfe00b8e2a8ab7 0x4c200bc0170b21) (w 0x15dc3f341318bca 0x1a603487e68aef 0x1f9a155c2ab0fcd 0x5fc3f3417982f2)) (q (w 0x74e0e987e682ff 0x1f9a05ac0b50fcd 0x99c3f342e185c2 0xed61da87e684cf) (w 0x39422c8c7931671 0x56449b431f863e 0x179c47583308bcb 0x1e061f5877a8bcf))))) (q (q (q (q (w 0x1e0e2598a5306a1 0x124c3c2c7190b19 0xf4c6414787882a 0x1e2e30484c88f13) (w 0xc923c6c2dd0e95 0x40425983450c36 0x163c27e8e32864b 0x1e3e4ab84f28c37)) (q (w 0x20223c9c3eb0dd9 0x34123cdc80b039a 0x1e763f087e31236 0x13523cfc5331961) (w 0x2cba2a0c4d30a82 0x1c4c1a847a182b6 0x1fdc13687228f47 0x1ebe3b186188f53))) (q (q (w 0x15923a9c26d0ea5 0xf23d8c3fb0c0e 0x1e8c5b847b5890a 0xd6e3c9835a8f77) (w 0xdc119c2330125 0x1ef613083fa806f 0x1d2a3dfc41507dd 0x3d433047c9867a)) (q (w 0x7c0a582fd01da 0x2c3c77040ed89a2 0xb7c3f440f5803e 0x1f4e00f89fa85fb) (w 0x1f6a3f3c7330b1d 0x16846ab47ed885e 0x1fce03986388fdf 0x1f42207c40f1685)))) (q (q (q (w 0x13442b2881f0272 0x198432e860710b2 0x137400f81330b42 0x4e6158813310b2) (w 0x4cc72688f91715 0x379a09cc139003e 0x1f460ac8ceb0482 0xb23fac41f0e6d)) (q (w 0xb620782770a62 0x30aa207c5a11ce9 0x190c0ac815d041e 0x1912107c2b110b2) (w 0x5ac31747f78676 0x1cec6b186188ff3 0xb6c35286830ec6 0x7f419a473b85aa))) (q (q (w 0x12b42da87d517b6 0x1da436886611d12 0x16fc40588070e76 0x4e42d081dd0c96) (w 0x1d0c2b9875f0e62 0x3a523b1c7ef0b1e 0xee23ffc16b044e 0x20060ac85b5038a)) (q (w 0x1da440087ff0fa9 0x77415885bf0da2 0x99439d85730e62 0x1d8c32e86070be2) (w 0x16840ee864b0b7e 0x15cc3af87310272 0xe6e3ad839a8ec7 0x6c431786410e69))))))) (q (q (q (q (q (q (w 0x189c3ea816b0e8e 0x13f4162865d18ae 0x18d42d082b10ec6 0x189e3f785090736) (w 0x20645ed81b10d81 0x2054402881909fa 0x574158839b0c4e 0x83c2c787430a12)) (q (w 0x189e2fc87e10fde 0x220c3e587f7102d 0x258461d873a8e6b 0xc8416f81010362) (w 0x16fc19d86fb12e2 0x142409c81dd0c96 0x15ac34686f504da 0x1cd42b9875f0e62))) (q (q (w 0x1fbc207820f0c4e 0x197430387a88eb7 0x40437c81b112c2 0x1684158875b102a) (w 0x189c28487ef041e 0x181c1cd84a28203 0x1cd408085a10cba 0x189c13685730ebe)) (q (w 0x1fbc107840f0a12 0x10342058a288203 0x17e42d087d114c6 0x1882080c2b10202) (w 0x19b43d3439b9712 0x1cc440f8841005a 0x4e43f785650ae6 0x260c64487d50c0e)))) (q (q (q (w 0x1974228893f1182 0x4042d080ff0cc2 0x83c15884dd041e 0xb62d0810101fe) (w 0x4e15d80130571 0x3fe12980650135 0x59a080c4d111f9 0x1f7404087d901a2)) (q (w 0x1eb43ef87c11336 0x134425684bf099a 0x27ac08080010fae 0x16042be4101899a) (w 0x2be05780f88273 0x169c34480b30c2d 0x181c3de40b38ba6 0x83e17289ce82cf))) (q (q (w 0x3443dd8839106e 0x2df40e8840c84a7 0x103215dc1a51dca 0x10341cc440f8972) (w 0x1034618439989d6 0x19a410b821b03a2 0x128e16f835c88a3 0x12e637189911041)) (q (w 0x2632275c4b31201 0x160c30d45a18f02 0x37e06f83ba8ba7 0x185e4068bab1009) (w 0x2012313ccfb06a1 0x2eaa25cc4b90dc6 0x19763f287db09ba 0x22c224bc4971901))))) (q (q (q (q (w 0xe8c600430b8616 0x1f821d1c62f0ad6 0x31409346e38162 0x49e0688490818b) (w 0x385a248c5e50b59 0x16843a5861f0882 0x14b43f046f9942a 0x5841bb85110a62)) (q (w 0xb940938b990cb2 0x1c4c2b586db0f5a 0x184467e473586a2 0x1cd43ee475b8fb6) (w 0x1ad656f86b48e6b 0x1c6a3b1c0fb0f0d 0x27c43b1860d0f0a 0x242244c48901f6))) (q (q (w 0x1d8e0ae82f91b3a 0xcf459481df1659 0xd8410f83a083bf 0x7845d6476985be) (w 0x1e162cb8e7c8f03 0x2c723c3c5cf0b85 0x1d8c234414d829a 0x13e4294841288d3)) (q (w 0x7c4dd83d101ea 0x99c14640f589a2 0x2832133c2a71db2 0xdcc2e683bf03a6) (w 0x18ac13385c306e2 0xff42db866b09c6 0x6140c385550346 0x61600180050622)))) (q (q (q (w 0xff40c2864108c5 0x61618881870aaa 0x16dc1fe89fb0311 0x99e27181d3830a) (w 0x184c31586bb02f1 0x11c40bf417987fa 0x82c14183b50e9e 0x1c1c78bdf02be)) (q (w 0x13b400f86ef02f2 0x16dc0c4826703a6 0xc442aa81a307fa 0x2bc0974179830a) (w 0x241ec82890d12 0x2e450683bf1a1a 0x125c22440af89c6 0x51469a417f9982))) (q (q (w 0x18ca097c12d025e 0x4bc2cc8bc10a96 0x1c24026817f07de 0x2bc00389590766) (w 0x16dc271801f016a 0x6142aa81a307fa 0xc440bc81830002 0x31041bf404d947e)) (q (w 0x270a057c3fd0b6e 0x19042fb412f88ca 0x4bc1f7854908ea 0x4be019804d07fa) (w 0xff42db8a5106de 0x5e41b98a5082f3 0x173a0bcc3fd0b6e 0x4be097817f87fa)))))) (q (q (q (q (q (w 0x1adc31580b91431 0x170c0ce820b1db2 0xe741c285d91926 0xff42db836f15de) (w 0x7bc2b78033009a 0x4bc0bf80af02f2 0xd627180348067 0xa42026c23f1995)) (q (w 0x56422b40af92d2 0x5e609d87da825f 0x5fe06482cf0079 0x31a0c2c6110e49) (w 0xf443682890172 0x2d40ad84e30192 0x13bc27386e3018f 0x121428387dd0b9e))) (q (q (w 0x25d44b2418989c6 0x82e27d81d38b1a 0x19a400f88c91636 0x1f7c0c484e30a9a) (w 0xc34277836a84cf 0x15443ea426784ce 0x1f7412a85a50162 0x6740bf801f0312)) (q (w 0x69427784e3090a 0x82c293418984ce 0x19a400f87df0312 0x62613381a7033a) (w 0x1cf45388ab90169 0x13bc273847d0312 0x56c3348267034e 0x626276801f090a)))) (q (q (q (w 0x31a0cec6e30fb9 0x1924273847d0842 0x2fbc181817f0346 0x121437180c9007a) (w 0x13bc27181890066 0x1e42063c4e30fba 0x1c143f087e51352 0x1f547578c430b1e)) (q (w 0xc3467487dd1b0e 0x13b40c48033018e 0x1e1a063c4e30cd2 0x1384646417f89c6) (w 0x68e09b86fa8313 0x1d603b80750cf1 0x9045228cd10bbd 0x181c0df41a78cd2))) (q (q (w 0x2241b0420b84c2 0xec42ad83f5010e 0x15ac37a858f0e0a 0x99e33482ac8113) (w 0xa241ba850107f5 0x244908ac90a12 0xedc24e81830302 0x33641c5824104ce)) (q (w 0x165c0ac88a10f0a 0x138418f42678cd2 0xd740cb80a2851b 0x28e37a868d19fa) (w 0x223a0cbc4e50f11 0x49a188c8450d86 0x10540b3412782d6 0xdae397866a863f))))) (q (q (q (q (w 0x7c4cd84cd09f1 0x15940b3851c86eb 0xdfe271849e82cf 0x2e2a1c2c01f1375) (w 0x190c70f438b803e 0x56e0ad86c4871f 0xd321cec5bb1985 0x3a74726434d82ba)) (q (w 0x4be2dc812e8763 0x141a1d9c4e30c7d 0x16d415643b58baa 0xede0c385d6855b) (w 0x1f643f5822d0b39 0xff63ea83f58f22 0x1f6c3f58bb30f81 0x202c2e388488843))) (q (q (w 0x112642587fd1032 0x129222bc5e512a1 0x28d45e9446387a6 0x32c2232c53b05f2) (w 0x63416544718fce 0xeb20c6c2870bf6 0x1d5c28e83510bd6 0x203a1d6c2e501a2)) (q (w 0x1d443b5833d125a 0x14b224bc3eb06b6 0x347401286691a06 0x904213449d8046) (w 0x51424e80ff00fe 0xa8c00c84ed062a 0x175c05a8d1d05a2 0x400280210046)))) (q (q (q (w 0x141c296864702b2 0x8c68e80250cd2 0x3fe0bc82568033 0x19424ec1491e71) (w 0x87c21380fe893f 0x1fc0bc87db0da2 0xd3a07fc4ed093e 0x26b409684531132)) (q (w 0x2b4046434f80ca 0xd3c03f8cdd17fe 0x14bc07f8145060a 0x7c27186690032) (w 0x9403784e11dba 0x347416882a305a6 0x8401185d7016a 0x12f200cc001000a))) (q (q (w 0x1c1c3ee80ad023a 0x343473f408d86a2 0xc03280f7025a 0x51427684e10cd2) (w 0x1fc133808c815b 0x138c18a80ad00ff 0xb44151806f1dba 0xcc0ac80b51a3a)) (q (w 0x8c2eb801909c2 0x2b600080050042 0x2b4182849f00fd 0x3b7427180190066) (w 0xb44151806f09c2 0x8c2eb80b51a3a 0x6600080050042 0x81429984971e91)))))))) (q (q (q (q (q (q (w 0x42c11787e90fc2 0x19c6fd83bf0af6 0x5243ea81d71e72 0x232c3f2808d0c62) (w 0x31c29685e10b1e 0x57c0d281ab141e 0xb4c15180b50032 0x8468e82d10bae)) (q (w 0x40378023004a 0x13b433480050006 0x138c2708edd003e 0x9656e87e08033) (w 0x8ca033c32b0fc9 0x38d43ea407f8292 0x4179821f045e 0x205c56e881e811b))) (q (q (w 0xb4c00087e5011a 0x23600f80190cd2 0x138c06c80ef059d 0x19e3e28066815b) (w 0x2342c78733015a 0xca046c0010fb6 0x21ac4a584fb06c6 0x138c3ee84e10cd2)) (q (w 0xb4c53c87c4815b 0x2b437687d50626 0x1f7c3f2833d07d6 0x14e43f587d90fd2) (w 0x1384001808d030e 0x1f52046c019003e 0x373c13081a71d02 0xbdc1db82d102be)))) (q (q (q (w 0x145078a7901b2 0x2b60c3801909da 0x1f1432c89ed0d9d 0x1bb445d80ad01df) (w 0x19a43f483eb0b1a 0x1fac19e808d09da 0x2b63ec801f0a72 0xfac37680ef0fd1)) (q (w 0x182427d85c281df 0x13cc28a83710c0e 0x17842c085310ab2 0x1ccc1f5877b1242) (w 0x1fc62140f78b1e 0x6843ea87cd040e 0xb3c440826102c2 0x87c17582d314ce))) (q (q (w 0x3bc50780d901ee 0x163437688cb1176 0x1f8419e83eb0b1e 0x1f6c62e87e90fbe) (w 0x13b433480010fd6 0x138c3ee801f09c2 0x1fe056808d0032 0x1b441a482ef0d01)) (q (w 0xfac3768bbb0c3e 0x1fe03f87d8811b 0x5e400540ad890a 0x14c469d815f093e) (w 0x1fac62e87e10a32 0x138c3ee8edd000a 0x1ccc1f586ed00fe 0x40b0817b0b1e))))) (q (q (q (q (w 0x2e056801f09c2 0x142438d8cf30c75 0xc05a84b9167e 0x46b887d90e3e) (w 0x138c3ee801f09c2 0x3fc00587d881ff 0x2db40bc400b8faa 0xc4c59487e50266)) (q (w 0x57c085c7eb067a 0xb3c169830305f2 0x1bb43ec80ff0016 0x13b400087d507d6) (w 0x2b403f8019003e 0xb4413e815e8017 0x6046438eb30776 0x1f6208ec6690006))) (q (q (w 0x375c1f586ed0216 0xedc16780b505a6 0x4743ea800b030e 0x7c27680050002) (w 0x2e056807f0032 0x163c3a187bb0bb9 0x1f7427087d51b72 0x14bc27d80c909c6)) (q (w 0x2c01380290cd2 0x98426d87de8217 0x321c0198dd714ce 0x14bc27d810b1296) (w 0x1f7427086690006 0x32403f801909c6 0x42e00580270052 0x12417d84b90975)))) (q (q (q (w 0x13bc53384e7054a 0x7c002800105f2 0x2b403f84e11dba 0x57c35f80c68093) (w 0x321c667821f0092 0x6427086690006 0x388200cc02700fe 0x13840af80c70606)) (q (w 0xa94095404980fe 0xbe42778a6709ce 0x1fe03f84e11dba 0x12424f817907f9) (w 0x42c00c80ff00fe 0x14000800b004e 0x2b42708edd003e 0x574002849e8017))) (q (q (w 0x400587da8033 0x1264a287f48017 0x3641688261003e 0x3b3a027c187009e) (w 0x1fa43c884690292 0x8460286e10156 0xb2416882d30036 0x61c00584ed0002)) (q (w 0x1bb400f85390fd6 0x1fe3d683eb0ed6 0x24427d86470a4d 0x1fc13080490bea) (w 0x2c33485730ebe 0x7c027841f030e 0x13843ef84e30fba 0x123c206852e8093)))))) (q (q (q (q (q (w 0x61c60b8a21009f 0x61c014804e80ff 0x1f7464887de8053 0x3ec1a88e7f0e3e) (w 0x24ec6188331081a 0xb4413c8d77168e 0x114403f82bb0052 0x138433480490faa)) (q (w 0xa60c3800b09c6 0x2d1c2188a7707f5 0x147c39f82870cd2 0x2c27081870c02) (w 0x5e436840498052 0x7b44d089e30fe2 0xb4c02481d91eda 0xcc2ff801b01b2))) (q (q (w 0xa428f86010e7e 0xc00081870a72 0xa600584ed09c2 0x1c4c024caed0fb9) (w 0x141c05c804f86a2 0x13e064804e80ff 0x10c41b88cc107f5 0x380c0d2893b117a)) (q (w 0x15aa055c4ed0002 0x177c5708c431d92 0x72c2b684690156 0x2e405a85ff0362) (w 0x1fc0278601050e 0x32400d80270042 0x138433480050002 0x7e400584e309da)))) (q (q (q (w 0x177c3f2401b8052 0x18bc363821f0a42 0x141c0d8856d0ad6 0x147c05c85ff02c2) (w 0x13b427086690002 0x6c014800b09c6 0x5ec011825c804f 0xa12027c0010342)) (q (w 0x6a4507809b0292 0xb441698e031aee 0x265c5b2804f059e 0x4528836f07b2) (w 0x2c276801f0cd2 0x15ac363801b03f2 0x9c2848bdf0362 0x13e00184e10052))) (q (q (w 0xa145b28dfb0939 0xca42358a0f0bc2 0xea416982791aee 0x1400082cf05a2) (w 0x2c276801f0cd2 0x15ac363801b03f2 0x2b84621407f8362 0x80c1048117043e)) (q (w 0x6846ce802315e2 0x6c4027807f02c2 0x13b4002800317be 0x1b1c28481f90016) (w 0xa427080270ad6 0x12441c48656809f 0x21b4167826105a6 0x76443b846b02f6))))) (q (q (w 0x7c3348003009e 0x1dac00d81f90016 0xa42b9875f07d6 0xe9c3ee404f804e) (w 0x6c168826100ff 0x26e27185730ebe 0x2ae01484e1004e 0x310c08b81490125)) (q (w 0x3db40f882070662 0x13b40028003043e 0x15ac36381f90016 0x2b8476f409389c2) (w 0x81c0d88c43015b 0x13b400280030406 0x13842b586c70016 0x1b3)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(5,122608030244999),(9,767611684168065468537604784168),(11,37783396492986988374745143),(12,6383280599317599101063),(13,1004403332352106543),(14,102816082436129),(15,2072799),(18,126451958292536),(19,1004403331278192687),(20,127008559784071),(21,69521425950599285541626006),(22,139104395567159),(23,97863179329587),(24,139100771770541),(25,129208120197234),(26,14429692049),(27,62870378340119893224071310),(28,9335133493861201191057),(29,76171514118675878886400139),(30,117659959230487),(35,1810632),(36,12618608894192758186006),(37,132504104607790),(38,6457139642003507781767),(39,9150589463893698994223),(40,132506923524311),(41,72844274646891662031397009),(43,106113676992527),(45,13577312604387119996975),(46,1085497267535085729),(47,1080943082922696719),(49,138548733714547),(51,1117024664419500097),(52,105563586183201),(53,66498447125093785481150608),(54,8634058116775201751104),(56,1085489570752503961),(58,213858165866511),(60,911196411547415071453704880175),(61,1080969473349353504),(62,113648177610725984444514394),(63,111834272426527470155358258),(64,139102583791803),(68,3948013097827204268049),(69,139104396091607),(70,14315236417676849315872),(71,139102919475354),(72,1121499123901980838),(73,38884442307189959334121060130739314726),(75,105565331333177),(77,4746653367078220202311824586989615),(78,106114617442457),(81,8782565628357388804040473824280608),(82,28110587807869520008265734),(84,188031924101202),(85,8634080629829428895791),(86,36225682089379290785422780247833657480),(87,9335043393282626437235),(88,6912925718),(89,8338914727845095194738),(90,122608432676978),(92,8338910223695779127410),(94,9298276030114432434290),(95,106115020251312),(96,139104395911328),(97,13208904651218371756119),(98,6678442016945235763340),(99,1121518917392867442),(107,5030616993865876554747850454548614),(108,4523430480866676504645236894851110),(110,132504104542361),(111,7932937721842857205875),(112,117657945956491),(113,129207314825421),(114,1540294300586926150),(117,4169428079252425007121),(118,9335169500119708369053),(119,614091106047767409137254146107),(120,1139531116207874199),(121,544756488992145071750031548561),(122,139098959618201),(123,185597648424242800295551781381306592350537897361326140),(124,124258908258418),(126,1630361895557357579),(128,139103052914721),(129,1824007880823758854),(131,14832697459),(132,4612194984013112664081),(134,71939609680748272357286003),(138,76473597995141491233914995),(140,7261716727097430492021553269448794),(141,16980467927),(144,114852565094406978030247963),(146,13208985781440458014807),(147,93696215596118192817561625),(148,747788327763868571996120236046),(151,8671005642625155195053),(152,626470506292979724547169566835),(154,85772108693537),(156,1058456974515921005),(157,83572547919905),(160,139104395944096),(161,106114617417881),(166,1121502421899747473),(170,1504261105521393678),(171,222104838832168),(173,70730536273670254154342569),(178,31131758528153741401669642),(179,7748177509188844838934),(182,409863304178384925),(184,1842038771873669164),(185,1657386792527601681),(187,60150102410084754279964678472482504744),(188,105563317993505),(191,1099002568859402354),(194,1657456617153757288),(196,15772377263),(197,767594763966616525298293162006),(198,102816686727282),(199,139104932602001),(203,8634062633022300176498),(206,15436791830),(207,9298276030114096889970),(208,126455515504777),(209,11806208973589243469849),(214,960732746783178471124440047654),(215,8892371075658583056529),(220,463903200903553035),(223,134155586650226),(224,2535585957496460517387498265133062),(228,11437373171306787553299),(230,517972787932479526),(233,1135039063196975195),(237,4169432573505733533710),(239,53175488817531951890326901203159859232),(241,60486364449180741304786930597185806368),(242,2515303550009019421672902249234470),(244,128452353101016640017219596),(245,71032730835103356953141386),(246,579418808948415062281202778248),(249,1630361895557537869),(251,1612345298024603689),(261,124252666609715),(262,9335174029561348587688),(263,563016481592762393),(264,4612203991214985011282),(268,8892402622298062061713),(273,100616656707630),(276,9187564047074940698838),(277,13577348635934796931113),(283,481918149437284378),(285,131951059542065),(292,8892371076209278574706),(296,34155991619645371098333201),(297,76171477202630144468377625),(299,1080969473349320736),(300,235859404840982),(303,139102516387954),(308,76473708774696121416556696),(309,37782879758955350617096239),(314,34456378341592113233592338),(315,121510666362994),(317,824258249356419210),(318,100617462112370),(320,102816485367922),(321,99517816004722),(322,76171181937663815028244536),(323,102816619585650),(324,100617327632498),(325,16644489273),(326,14698094737),(327,9150666030035837780000),(328,819754100241612915),(329,623997044324487282064853745838),(331,136902083837985),(332,34456636623030742931537938),(333,544997682218278945),(336,1139547057247461491),(341,1053964921237373042),(342,1085496717443719341),(343,517290348698313165347014244998052143661104),(346,1378133375638200343),(353,1121528813870399654),(354,8634112156672665083962),(355,4237642536536581450522740695042061408007585844),(358,14899421329),(363,1004408832326492333),(368,8523224525002308198514),(369,824257699600760999),(371,11806208973589042167833),(373,11807051219845809373232),(378,100953940049995807582715918),(382,136343804387383),(383,91277847448039477437923375),(384,136905372786861),(387,235850210787342),(389,1085473624411078809),(391,8523400165387843002538),(392,72544182757539843632652302),(393,11806425149670160793647),(397,986406525491798130),(398,4612194984015327617083),(399,64329081315379),(402,940939013525403961419945697309),(403,62129386946608),(410,4243233078744349106190),(415,299615947804099218073278840870),(416,2535598340221989594370845293576240),(422,66498742295524109997809816),(424,428),(429,35738154893360),(430,1441187618913452064),(431,9150666053128802877545),(432,1441187618644951072),(433,4612231017210795745367),(437,999901933895573618),(438,136902151078048),(442,139102651023520),(445,31132939250393692286320680),(447,1017936123883069554),(450,139102986510496),(451,7464521003396424265348751452274735),(452,113648325319807451179917368),(453,139104932724896),(454,7505070978808051422927532427984912),(455,1139547610627449013),(456,62870636630567371377090700),(457,111834271908550282834534450),(459,2535600817310994151401200980156456),(460,72846304031963837982122099),(461,16980582514),(462,1040455770549117063),(464,139104396075184),(465,8486322008206633984042),(466,13208985781440458965030),(467,111834272426527463511351346),(470,544998782669348889),(472,1121528813265879197),(473,559616303415044578916955267186),(474,596756620546007360221388079279),(476,71939572589096243238879400),(478,8744756610466489933939),(480,36574175475913289422340121),(481,109417121718475985345011759),(482,1121502422234423311),(483,8892172917275381571719),(484,1630361895557636173),(485,139104396075125),(486,563008783401017429),(488,16979796113),(489,120410953375858),(490,74962256325246109491863718),(493,2535600816102105108162437013962792),(495,435806883542358030672054009992),(496,7708107968795989421022639869624376),(498,1135039054674198608),(499,136905640812658),(500,6862891440529069260833),(501,413),(503,134155586912370),(504,183623811153934),(505,183623811121166),(506,9297996761849504587808),(508,224307956056145),(509,134154512908402),(510,9297996778347480752160),(512,1116998272919207993),(513,842271545871089778),(515,14228791441),(516,2535598340524442603861469882122289),(518,15705333875),(519,75264192582680799255847027),(523,1121518367771467921),(525,136902151069856),(526,4612231017210392829981),(528,96723363592960381536296992),(530,132505849299097),(531,72846414644858892733243558),(532,13208337187767973240879),(533,131955691233424),(534,139104933027954),(535,1116992767508578336),(537,1040432130981970062),(538,139104664330354),(539,579423041849184339849221587059),(540,136905372688544),(541,9335052420824390131869),(542,6125540257300004097690147737665578),(545,206716307144760),(546,292759817054060569),(547,206716307046456),(548,6490995069910369124448569723273248),(550,138555110105268),(551,8892402622299068825760),(554,117659959230567),(555,76171219038350533138448553),(556,37480722275687667310362664),(557,188022327492678),(558,188022327492630),(559,188022327394326),(560,1540278906820018198),(561,8191345281056015335538),(562,9187460451086150049906),(564,1121499123834781831),(566,1058442681200550027),(568,517972787999858726),(575,139102986526891),(580,75264266189509808718831703),(582,1558296054712647754),(584,5111781311226268831380319870779564),(585,1558295504352788506),(586,9298244509318174482601),(588,544759510827123795653611896865),(589,995407130629849244),(592,7932924208295196278922),(593,11806461178467179749408),(595,206716307144808),(596,990912328102002771),(603,106114751733806),(604,1135012671697158205),(606,827016490278295077665666449422),(609,139102919499890),(610,139104395944141),(612,1693419988130267192),(615,134704335839346),(617,1657386792527724592),(618,1657386792527921200),(620,128657490935890),(622,136352328237113),(623,1058448727306551430),(628,1139513521807401075),(629,104576695600647841765367834),(632,8523229028602338467990),(634,1711436585662906428),(635,76473708761184222754504909),(642,1657386792259289136),(644,15436898419),(645,1017928977057505394),(649,9150449853955188408377),(654,30790016974870),(655,842273746773524594),(660,132506050601113),(661,544983387359035417),(668,1499200),(671,13873068562588793446456),(672,7464223873909382567510261274902572),(675,16980287602),(679,111830250518345513156714546),(681,5111781309110353287455068074131570),(690,8121122872),(692,136904097112209),(693,432),(696,109412398879118454434881627),(697,420),(699,824258247879999602),(700,8781708649257221365930),(702,1062978718233084019),(709,13577366650331427610672),(710,416),(711,424),(712,91280983714334314741415950),(718,562985691509030944),(719,940939013525403965817992208413),(720,563012083009683516),(721,702611573675876394),(722,1121502421832769696),(723,1017933926738837618),(724,109412398870107955571154991),(726,5111781311226268831380319266767016),(727,4612172457219889520669),(734,1139547609620996210),(737,9003029041347177382002),(738,869297544500756640),(740,1058466323318284403),(741,63228831555671),(744,8191345281052122964082),(745,4612203994514123972650),(747,6863013045421294633075),(750,109416310052772975123120175),(755,842269347921576050),(756,63779392733266),(758,1139547610090455154),(761,1058442131310518411),(764,1139547061341233267),(765,842274297670066290),(766,1099002566443196530),(767,102816619511922),(768,842274297670320242),(769,1139547061005746291),(770,76473708756678420748140659),(774,1121511768487010418),(776,131954281414705),(779,72542633564303475236790304),(780,921139219441970303187357696050),(781,517973337956999210),(782,481918149437308975),(783,35738154827808),(784,139104932823154),(785,1139534962821079154),(786,1071953480082833547),(787,47834259308566),(788,1121520564311597170),(790,623997044287575753677247668339),(791,26391433527334),(796,463901001410535438),(798,931005871798895159290219675704),(801,139104932995265),(802,517946946456313882),(806,1139542662825025650),(808,62129386676241),(809,129207314866290),(810,1139543209829310579),(812,8121024568),(813,16040910894),(814,9150666030035836985376),(817,14020088505352482938909),(818,869290946692645017),(819,589330491430671611160876916851),(822,292764765259038737),(823,69520134534379144305754226),(824,626472622171607639805522198643),(825,7785363769252576936051),(826,9335137998014678048883),(827,569519521498012310903213572211),(828,213856219643910),(829,13651153631026661179442),(830,96722736381154319414001696),(831,222652312666118),(832,213308745809960),(833,224853617901608),(834,1035948325248360595),(835,76171477238698530349047922),(836,124255217016946),(837,2810167),(838,3547451),(839,8523364138790316728434),(840,216057524879400),(841,842269348122902642),(842,463901001343385614),(843,990912328974811250),(844,102816619257970),(845,842273746169413746),(848,3318049),(849,3350817),(850,220455571390504),(851,3187043),(852,162181455118376),(853,164380478373928),(854,218258695880776),(855,792353563128780953336347557920),(856,563012631691485213),(857,14966857912),(858,7121231436955415453849),(859,71939646596776408078729384),(860,164378196393990),(862,1044962120431878259),(864,842273197957398643),(865,303),(867,3547439),(868,3186995),(869,1058448727306453106),(870,13208332681419566800943),(871,11806479192865622130736),(872,35737886392352),(873,1072111387911702669827462397966),(874,891425033308082321392344514600),(875,1072075721242671580855396352014),(877,3547447),(878,76473745587107379573063794),(879,1139547610090717298),(881,15435751446),(882,12766200861177051578427),(883,13208332681418425950255),(884,1103481976277581939),(885,2039894),(889,111228296568403003400085584),(890,3547457),(891,8634067138823568105586),(892,309521281802300121991927529504),(893,11806208973589243494429),(894,481941791085092944),(895,224306009833544),(896,1121523863517569138),(897,188023401275474),(898,3481935),(899,3514703),(901,1646745),(902,58830449360938),(903,13577938677313427013680),(904,102816619380850),(905,3514711),(906,59380809293866),(907,1085498914386649202),(908,3416411),(909,12766200861174300074010),(910,72544293987523164351414387),(911,3514715),(912,7505070978810781986962331767668786),(913,70730646814484620961644594),(914,1657456613932204080),(915,8634112159971267207218),(916,7627097208897392872371151748735037),(920,3449191),(921,3481959),(922,1071974369259888695),(923,63779392602162),(925,4126125166683064173642484422395012804478689324),(927,842273745229897842),(928,14020088509751536082989),(929,3481963),(930,188030649032726),(931,842273197487636595),(932,139102986346610),(933,35738154893344),(935,124259109585010),(937,4243233054552609906714),(938,9187564045424129376432),(939,66528238559257),(940,132505177284623),(941,11806997176647462387744),(942,3416435),(943,3449203),(944,544971292731113504),(946,69520134538887693346193522),(948,792358098593123057195991621664),(950,16980517069),(951,102816485163122),(952,15772475506),(953,102816485294194),(954,15772475607),(955,131957099831405),(956,1135043460707532914),(958,16040943662),(959,7708226811039945284971416212938800),(960,32038784983802034270830602),(961,563008783400542234),(965,13872514559911175979064),(966,292766964819165209),(967,1418702609883955260),(969,321),(970,16174997679),(973,70730646787462470421659686),(974,109416420787241579843117103),(975,108203325485551235583762470),(976,9335174029561080242357),(977,343),(978,8855504630003004965036),(980,579425458704555253046377447483),(983,990463861641951598581708652594),(984,945853786403782712),(985,7084369463005371957271),(986,136903560445975),(989,63228026216470),(991,134155586125907),(993,1035933473250476054),(994,136349642924089),(996,562985691509096480),(1001,16980435119),(1014,1116998272918454304),(1017,463901001410535441),(1018,522480784801194034),(1020,463901001410535466),(1024,72846266976328511858794669),(1044,563016481592844313),(1045,842273747645841542),(1069,562985690770702365),(1070,12550815771),(1071,3449209),(1075,1693419988130340967),(1082,16980344949),(1085,1058448728514674830),(1086,11142297321521979711530),(1087,12550619179),(1088,828762948495417479),(1091,11806425149669892284448),(1095,11142315338119512449038),(1096,120409073909917),(1098,11437526296992653131814),(1101,4237642543515028428393852329292736487647207468),(1105,11437765008663691845682),(1110,869289297358094489),(1114,3449143),(1115,1121502421430042769),(1117,3416379),(1119,1040428282691068039),(1124,76171514199768713148104873),(1125,3481903),(1128,11807051219843796107296),(1129,3449175),(1130,16711688345),(1132,131949516349496),(1133,106114617548960),(1134,1040432131183337622),(1135,139103053766856),(1136,3416445),(1141,842269349062525062),(1144,132504104665263),(1147,74962256293718160435437736),(1150,105563586494497),(1155,119854485659731),(1156,1053945129088696492),(1160,1044962120432017583),(1162,106115221585966),(1165,128650578813027),(1170,842274297670213779),(1172,3481969),(1178,14832853192),(1180,102816753819802),(1183,16174973137),(1184,1918659564040838266886),(1185,32340684347767820887670790),(1186,138555109056627),(1187,108203325485551235583762519),(1188,9150639008432972570679),(1189,71939720181062681064751242),(1193,83571004350519),(1196,1071985919098314891),(1198,96718529974000387191210001),(1199,15503909039),(1201,105565331071033),(1202,13356577748428912345179),(1206,1504264402646474766),(1210,3416427),(1211,12618090917005437362198),(1212,1058470171944280203),(1214,15533194368767754649647),(1218,14362140743),(1221,1080943079768596527),(1222,14020088508102268911676),(1225,999917328870465671),(1226,16980467865),(1227,74962293218737005958660296),(1229,1761484),(1230,2040012),(1233,8855473083357954695207),(1234,8634112159971199967296),(1236,12322934004626560786446),(1237,1914056233065988110),(1244,1040432681274703918),(1245,122060556279968),(1246,16980476117),(1250,16980541659),(1254,999920077314203793),(1255,68727597850680),(1257,1053964373293752467),(1260,11806479192865420607517),(1261,563009333223759931),(1264,13356005721448725102666),(1265,1121528813870252208),(1269,1671321),(1271,1020135438933372122257709858841),(1272,15705260107),(1274,515043509127709532471063355532),(1277,15503966383),(1280,1085498366308745392),(1288,824257699399393415),(1289,869291496448458889),(1290,563013732679901244),(1295,563012083009585200),(1299,8486331036855090659496),(1302,16175161566),(1303,13208413754460270772294),(1305,71939720181063231424790694),(1306,116010826260627),(1311,15772475614),(1313,8781695141208057888968),(1318,562985691509047338),(1323,139104597409992),(1330,96718234826095207838384153),(1332,132504104632497),(1335,16175128798),(1337,1842040971433844776),(1338,3210111812980367835146),(1341,195164521971718),(1342,1085489570752209041),(1343,122059549286545),(1345,36574175471409690399072288),(1350,75264635322574957228515506),(1353,563012083009323025),(1354,28455182449),(1356,4612194960923368480800),(1360,4464621008333423632416),(1361,508942496047685664),(1365,71939166783244619765596315),(1376,132503232192657),(1377,96718677547955175890878481),(1383,1540414696841625607),(1384,14832853207),(1390,66528037625912),(1391,106115020071065),(1394,16980222125),(1396,198465338834984),(1401,139104396075209),(1403,129205166907531),(1408,96718677800186443045756969),(1409,8781474434036232544391),(1410,106114214731921),(1413,132505916858528),(1414,1135039612953878729),(1421,1071984270166999254),(1426,139103993299117),(1428,11806479192865622130720),(1430,11806479192865622065184),(1433,16980582635),(1439,119857236893723),(1442,1071953479747092526),(1444,111829881547431942942285874),(1445,1067475172176052429),(1451,139104127639767),(1453,4206335084795594637352),(1456,8892389112049942503569),(1457,13651153627726985224245),(1458,11142914389993918423082),(1460,1842034374364004401),(1461,13208413748962376736809),(1462,72845455256526777952116878),(1465,139104396075212),(1468,85768014356507),(1473,139103993233608),(1484,1540278906014588953),(1486,12953518129),(1489,132504104591520),(1490,136355549880497),(1492,235851083202582),(1493,508942495779250208),(1495,102816082509963),(1501,11806479223652350337056),(1503,1747432393037717551),(1505,1819489987075645487),(1506,120409073991837),(1514,999920078253801619),(1517,1630361895557619754),(1520,1098993770350174322),(1521,106115020095641),(1526,9298023770806375309376),(1529,968374537145409671),(1530,12550750355),(1532,94905289007702009469853725),(1538,1693422187489157176),(1541,8486502191235264069766),(1545,6125438744705404038538038238920710),(1547,1040432681274695830),(1551,8855274904080005603375),(1552,111829918476942290041921591),(1556,11437499272096421175334),(1558,6369444173129812637842476311650351),(1567,139104597401805),(1569,9664061455),(1570,16979435613),(1575,1504258906229702670),(1576,12765664862997775466522),(1581,8781492451183923945640),(1582,15435751495),(1587,16980516984),(1589,824256600088977543),(1592,109420848037343917704527946),(1594,8781690634858845749382),(1596,1035945574924869696),(1598,9150638968851158327395),(1601,8634076146023963771018),(1602,626472622171621152805172674760),(1606,15772401839),(1607,102816753819818),(1611,224308023312483),(1612,132504104468526),(1614,106114953125934),(1615,999911827956801684),(1616,136902151151776),(1617,8670987648018593210506),(1621,16175194339),(1622,1139544862251368620),(1624,13208386729564038815782),(1628,9298158932127147884700),(1634,8781442908838773792903),(1636,96217066512527),(1640,130304208887976),(1641,8228076619823022727334),(1642,132503232192687),(1649,13577348635934797389872),(1652,106115221495953),(1654,1053963273782313164),(1658,136902151110825),(1659,16980582641),(1664,136355549880488),(1666,13355929156955920621615),(1668,1761304),(1678,101167351849095),(1684,12953329680),(1685,106113677533265),(1699,15503941807),(1702,120960977551514),(1704,931005871798913197877985361976),(1707,16980476123),(1715,16175128791),(1717,14832820381),(1720,3506368),(1723,842273747646120104),(1728,1121499123834757255),(1740,105563586428961),(1748,136899332292742),(1749,136902151151792),(1751,118209782145048),(1753,76171182144862937689759914),(1754,131951059410991),(1755,999919527893614667),(1756,1826906),(1763,1558374120105402394),(1767,15503081578),(1768,106114684625049),(1769,71939609680763665520124038),(1770,11437499272096421175318),(1771,136901614297260),(1774,101716906573991),(1775,13355960682153648021546),(1777,11142315338119512449041),(1781,16175194158),(1785,11437787536558037327910),(1787,11806425149670160719904),(1791,1080969473349263407),(1792,34456525915544702910005271),(1796,106114617442449),(1804,747805852612901954708832616486),(1806,98967926202513),(1808,6863017558368784269427),(1809,222109000056931),(1810,37783396502000237560561704),(1815,6125540256393235927987932551790632),(1821,122056328028305),(1822,1657386792259166225),(1825,1035952721415782575),(1827,16175055023),(1829,183632065593358),(1830,1121528813266370720),(1836,13872496542763753201720),(1837,103371201177185291740823574),(1838,891425031574052344718489354278),(1840,16711917787),(1841,1121502421631434912),(1842,101716906614955),(1843,1121518366965891229),(1844,61479310120983581885907971940762877992),(1847,950361788171845811),(1851,16174817433),(1859,106114953076896),(1861,828762948696744074),(1864,13429788193594314154028),(1871,869293695404605585),(1873,74961592134360418762358936),(1874,1360122824748253201),(1878,130845172359183),(1880,3408064),(1889,106114416181401),(1891,11142342363015744405542),(1894,28723617905),(1908,100615582834826),(1911,131945757810735),(1912,1035930174715650106),(1913,13355924648408021164079),(1922,108203104088588605979025455),(1923,111834936590322284357967927),(1928,69823805015474982675021977),(1929,1139544862251368629),(1930,15975961310911032246286),(1931,11142887365099632590862),(1933,1085473625149341856),(1972,1080995317913796655),(1974,1053939631262097546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26477781f500b9 0x13b462187db012a 0x1400180ac80bb 0x25600584ed09c2) (w 0x178429884710fc5 0x8240d880951bfe 0x8c04980d900ba 0x1f8405581610342)) (q (w 0x7e427686690002 0xa4013856b0d8e 0xc02781eb009e 0x9c284800b09c2) (w 0x8c0f6404f8052 0xa1202ec0030342 0xb4c18283290032 0x2d9402e82cf05a2))) (q (q (w 0x6c47b681ef0bbe 0x13b400f86690002 0x15ac363801b03f2 0x1424027846903d6) (w 0x13840058029004e 0x7ac04d40198006 0x9c284804f08d2 0xc270800b0052)) (q (w 0x14c44c285188037 0x36404a8dff0bc2 0x5840d080230126 0x7ac3f080190036) (w 0x163c399804f08d2 0x40fc80270a12 0x13b427086690006 0x66014800b09c6)))) (q (q (q (w 0x9841ff838d0fb9 0x1bc16884bd05ea 0x1f9410e8b03009a 0x60433483c7038a) (w 0xd4438380190faa 0x141c05c85730ebe 0x138401484e30016 0xb4413083928037)) (q (w 0x8e0c089770192 0x8c4168571104d 0x643ea87e50232 0x1ccc1a887130fc2) (w 0x15cc3af858f0e86 0xa427185070172 0x6c234801f09c2 0x32402440238016))) (q (q (w 0x86c1238d7705a2 0x6041a887130cd2 0x124413c8cd4804f 0x9c0108d1d05a2) (w 0x2e400d84690046 0x138400f86690a0e 0x604014800b09c6 0x1cfa00dc0190faa)) (q (w 0x6c651887b0a12 0xa400c87d50302 0x2e00184e10016 0x85a00cc5b90cd6) (w 0x1efa00dc5b91b66 0x8643387030c0e 0x8e19080450645 0x1a346ea83570641))))) (q (q (q (q (w 0x9b42b9856b116a 0xa614080f8804f 0xd42022c1e50c35 0x1eb2027c37d060e) (w 0x143c2f8405d88f6 0x2562788c168127 0x26616981610571 0x26e10f8bc31371)) (q (w 0xfea055ccab033d 0x3822056c28307ce 0x35ac03540d98266 0x90c0af82a9193e) (w 0x236c271836906ce 0x4cc06c813500d7 0x266c02389cc81b3 0x4d207fc4e308e6))) (q (q (w 0x373a085c0ff1ad6 0x1f840b0855f0d7a 0x81c26983f106ee 0x36d44b68add040a) (w 0x1c1c36387910fca 0xd442b585310ea2 0xb94621865907d6 0x2c2c23a83f70fd2)) (q (w 0x1f5407f810b09f2 0x4cc27187ad01b2 0x36623b80010fae 0x5e2085c41501f1) (w 0x36423b88fd006a 0x45e1c487e481b3 0x46610d8e650439 0x1f5208ecb3f0c89)))) (q (q (q (w 0x9343ea412b842a 0xbc429c8400825b 0x5ee1f084c882b3 0x6b40d982b30641) (w 0xd5c36b80750d02 0x1b1c1ac82db05aa 0x3c00881cc8303 0x4613687f4801f)) (q (w 0x1f5201dc03b1055 0x138c3ee4187838a 0x69619e878c8343 0xafc017c261005d) (w 0x396a0d3c16b0d9a 0x1c4c3f4803d075a 0xce421e41a986a2 0x1f5427d8ef28357))) (q (q (w 0x71633489110a4a 0x59e1a8825902cd 0x7ae3f481d785ca 0x20e43b5860900f9) (w 0x6a43dd83eb0002 0x1f6c3e289ce80fb 0x1fa43eb80010fd6 0x2c43fd41ed803e)) (q (w 0x117c5948ef083e3 0xfac38986ed0fd6 0x1b2c178801f06a2 0x43e180b50016) (w 0xcc0f884e10066 0xbc446c41f189c2 0x41f587db13de 0x1fa40f8803d0fc2)))))) (q (q (q (q (q (w 0x138c33481ed0066 0x7b60d084ed09c2 0x7b400f84e104a5 0x7b406881eb0342) (w 0x40d441eb8342 0x1f407489ce8353 0x138c3ee801f0fd6 0x1f6203ec7e909c2)) (q (w 0x1f9407781ed8d36 0x3a43f087db15ba 0x2c03487eb0dc6 0x1fa427686690002) (w 0x7ac3ee807d0066 0x3a6270801f09c6 0x138c0cec03d0339 0xf40eb87d683e3))) (q (q (w 0x1f7403e87e901d2 0x1f6a03ec4e303d6 0x6a43f487eb1052 0x68400f84e109c6) (w 0x6a60b387d681d3 0x1f620acc1590fd1 0xddc20a81c517c2 0x14c4303845f08ba)) (q (w 0x19642b2871312ea 0x6843f183510b1a 0x1f7c37181590352 0x6843f480e909c2) (w 0x2ca40f6415980fa 0x6a61f586ed007a 0x276c14d84b1058d 0xcf407787770fca)))) (q (q (q (w 0x1f8c1e684ed0cd2 0x1dec3a886ed0fbe 0x6a42b2861507d6 0x1f6c01e800b05e2) (w 0x1fa415581590fd6 0x7c03e80e90342 0x2c0f684e309c2 0x138c1558159007a)) (q (w 0x1f5a03ec0e900fa 0x427186690e6a 0x1f63d687e900fa 0xf9c314827d1519) (w 0x1192074cdd702be 0x103c114415989c6 0x71627186690a8a 0x26c0e0810318a1))) (q (q (w 0xf4067837905a6 0xb9c5948b2d019a 0x1eec00f87eb01ca 0x1c4c38f86ed083e) (w 0x13841a883eb0fbe 0x138c3ee850d0fb2 0xec42e8c508137 0x1fac1bc800b0382)) (q (w 0x116c066803d019e 0x1eec00f87130e3e 0x1f43ef8351083e 0xee27187dd0a1a) (w 0x26e3ed809b09c2 0x1f743f085cb0fbd 0x1384271809b03af 0x984244832e8137))))) (q (q (q (q (w 0xb740d2851d0fb2 0x1f40ac87d7007a 0x1fac3ef84e30fba 0xb7428e41eb803e) (w 0xcb43eb803d04c2 0xcf40d887d90bfe 0x1f943bb86f90e2a 0x1fac0f5815f0602)) (q (w 0x373c3ed87df003e 0x31c31a84e30ee2 0x7ae270807d0136 0x55c13a80230cfd) (w 0x22ec19e82e705da 0x33406781a90dda 0x2c41f5858d0fb2 0x2d400587eb0d36))) (q (q (w 0x1f743ed87e1003e 0x57c0ee82b103d6 0x1f406384e302b2 0x7c204dc4e10136) (w 0x1f6204dc09b03d6 0x12bc53a81050076 0x704628848d0962 0x234c3f580e506f2)) (q (w 0x334067801f0e32 0x107c3dd858d0ae6 0x1f7c28684e30fba 0xa9427384988077) (w 0x105430680ad07f6 0xf42b988d308ba 0x1f740af80e907ce 0x2b603e80c709c6)))) (q (q (q (w 0x120423e834d13e9 0x2b4032c4e700ca 0x4cc47e817909da 0x1f401d80c70136) (w 0x1940af403b89c2 0x5e40eb80c702b2 0x1f427681f111fa 0x26c27084e30266)) (q (w 0xc24359403b8076 0x13ec017818a80cb 0xfb44f0402f8cd2 0xbc0e987de8137) (w 0x1940af83010fae 0x234c22f845d06ee 0xcc2b585730db6 0x138c01e801f0fba))) (q (q (w 0xbe063803b0002 0x36e2032c23d025d 0x1f743eb80d10f76 0x2b6271803b0002) (w 0xba032c00100c9 0x7c403e84e1015a 0xbe3d6803b0002 0x200201dc10d11ed)) (q (w 0x18c2f4407d8482 0x31d427d801f005e 0x138c00586690306 0x2b627081a1120e) (w 0x1fac3c88ac30fb1 0x2bdc77440c78fb6 0x8b442d86d30f82 0x31c3ed87eb0f22))))))) (q (q (q (q (q (q (w 0x1bb42b5801f005e 0x2b43ea8c4307d6 0x2365df808c818f 0x107c2f484ff0d4e) (w 0x1f7c3f589450fd2 0xa5424280cd8fb6 0x31c5b081af02be 0x157400f84ed005e)) (q (w 0x138405687d50a1a 0x249426f40c78342 0x2a6421082d30fb2 0x1f6c3f587e51756) (w 0x1f541f586ed018e 0x2c00f802f015a 0x2b627084e303ae 0x1dac4a284a70fd1))) (q (q (w 0x8a4521853107d6 0x7c2718669161a 0x842063c0ad081a 0x1f7c3f587e3083e) (w 0x1f84067c7dd1236 0x7c27180c701a3 0x1f62063c0ad09c2 0x2a6476380fb10fe)) (q (w 0x1f7438d87eb0fca 0x15ac38f86c70fb6 0x5840c187d506a2 0x7c271866918ea) (w 0x2b4206800b09c2 0x138c05680d1018e 0x77a056c4e1003e 0x163445d83eb0dda)))) (q (q (q (w 0x714145867c818f 0xab40af80c70fb2 0xfac37681f90732 0x1f5c2ae84e309c2) (w 0x332072c01f0fd6 0xd841a3821f13c6 0x3943ea809706ba 0xbc2ae87db0fd6)) (q (w 0xfac376801f09da 0x138c05687dd09c2 0x251426440cd8a1a 0x290c3f48531012e) (w 0x3342068b0d0452 0x1dac00f802f0cd2 0x75c27180ad07d6 0x31a066c4e309c2))) (q (q (w 0x25c33e40e59532 0x1972074c7db005e 0x1f6407487d5090a 0x1bb4017855d01ca) (w 0x2b43eb87db07d6 0x3343f2801f0fd6 0x12145d28b1a815b 0x1f043c889eb01e6)) (q (w 0x12cc07d87e102e6 0x1c6c0678777095a 0x107c056840d09b2 0x1f6c3ef87eb0fca) (w 0xd443a8871f019a 0x138c33487dd07d6 0x138400f84ed005e 0x33609084ea815b))))) (q (q (q (q (w 0x1f54039822d040d 0x2c63a81610306 0x273a072c4e30cd2 0x33409e80e509ba) (w 0x13ec27f872b0d42 0x143424287e906c6 0xfac3bd802f01ce 0x15ac36383510e3e)) (q (w 0x1f6c27180ad0fba 0x7c3f584e10fbe 0x138427181d70aba 0x336242802e815b) (w 0x1fa44a28531094d 0x33c3f080cd1636 0xfac3b580ad081a 0x138400f84e30cd2))) (q (q (w 0x19a40058dd2815b 0x37478d40cf89c6 0x372072c02f01bb 0xba06ec02f02a2) (w 0x1f72031c01f00c6 0x13843ef84e30022 0x18c05680010fae 0x1cdc13085c48023)) (q (w 0x18c00887d917c6 0x13840a887df083e 0xbc27180ad0fba 0xbdc13e82c88023) (w 0x18e008802f0306 0x1be2056c119182d 0xa0472140e9867a 0x2372079c01106fe)))) (q (q (q (w 0x22fc00480d70512 0x8fc3128cd3061e 0x44334818302be 0x41619e842e81af) (w 0x1f643ed84dd1651 0x4362b586f50fd6 0x3a2a08cc4090681 0x442f980090512)) (q (w 0x42a090c02f1102 0x1aa4009410b84c2 0x1ec16982488027 0x1f643f5833d0e96) (w 0x1ee29c8011003e 0x1ec06b824502b5 0x138401980cf00c6 0x4143f5407b8022))) (q (q (w 0x35e00f810c819f 0x884051407b80f6 0x16740dd856b0147 0x1fac3ec8dcf067a) (w 0x1f543ed801f0562 0x121406b801100f6 0x29ec281407b805e 0x48413d82e2820b)) (q (w 0x87c169846d19a6 0x436017859d1652 0x334c3ad817501ed 0x13842718669021a) (w 0x1bd43f087e909da 0xb4c2ce821f0ad6 0x7c3f5833d0e96 0x14c07b410d8fb6)))))) (q (q (q (q (q (w 0x1f541fe8a990fca 0xcf42ce821f021a 0x1fa43f08c5d0fd6 0x13b433487d90fb6) (w 0xbc05a81450fba 0x7c27084e300f6 0x2f41d940538022 0x7c2708011005e)) (q (w 0x87c0378b4481ef 0x167402781b10376 0x1fac3f189f1149a 0x9843ec87db0fc2) (w 0x19a4029850701ee 0x7c271807b0fba 0xbc24280d709c2 0x373c2d487e480a7))) (q (q (w 0xbc0a8801101ca 0x7c3f584e10fbe 0x19a453485e080f7 0x12141d240d789da) (w 0x5ac29880d701cb 0x1f5403d87e10852 0x1ac43e08adf0286 0x1f7c3ec87d70fd6)) (q (w 0x16342b989750e62 0x138c3ee80530002 0x7c2708011005e 0x44005869a80a7) (w 0xed4123815e8017 0x3b0a03ec4ed00fa 0xbc0a8866505ae 0x1f6079807c81af)))) (q (q (q (w 0x1a4c5ed84fb0739 0x1d84357821f0362 0x1f6c33487e909ba 0x25d405a800b0fae) (w 0x14c2b586f51d62 0x446e784e10fbe 0x1a9c63885de821b 0x1f5410f8bbf0cba)) (q (w 0x1fa408687611776 0xcc6e789f1019a 0x1f6c27686690a1a 0x25d405a800b0fae) (w 0x1fac2b586f51d62 0x44270801f00a6 0x2246628790819b 0x87c3f1869318b6))) (q (q (w 0x1fa426e87610cfa 0x2c3eb87db0cd2 0x13843ef856b0dea 0x3cc27187dd18ba) (w 0x3340298011016a 0x67a044c02f090a 0x7c00887e91be6 0x1b3427d837f090a)) (q (w 0x1f8404487d502d6 0x1f5c36d8731019a 0x1f6c005856b0ae6 0x44029802f016a) (w 0x3402044c4e30fba 0x13ec78886b7090a 0x1f7c334803312ca 0x5445f180dd01ae))))) (q (q (q (q (w 0x16344ba8053005e 0x138400f80890002 0x5ac07240cd8022 0x37439880cd0fc2) (w 0x1f5c5f187d50ae6 0x224000815101ae 0x14e01784e300a6 0x13b43348595132d)) (q (w 0x226017848313d6 0x9f4066c44d02fd 0x7c270801101ee 0x441bf80cc81cb) (w 0x1372066c01f09c2 0x87c66a82eb00c6 0x18e00f856b0dea 0x14c40c184dd0cb1))) (q (q (w 0x19a403185e1084e 0x4427080330fd2 0x40c711406389da 0x18c3ea82370bba) (w 0x25d43ef87dd159e 0xd4438987071d62 0x1fac3ec833d09c6 0x373c28687db003e)) (q (w 0x1384008803313e2 0x28541cb871480c7 0x1f944b287771602 0x14340198dcf00c6) (w 0x3ac44ba87e90fbe 0x1384008856b0dea 0x7c3f587d9067a 0x22604480638fb6)))) (q (q (q (w 0x87c01b8b6d0b59 0x1bc04382eb0f22 0x39437e804f09ba 0x22428387e313e2) (w 0x4cc276802f0cd2 0x1f7c05a80530fba 0x44271856b0dea 0x18c3f084e1003e)) (q (w 0x49427d8020806f 0x1f8401b87e50043 0x1c4c3f487dd00c6 0x1cc41f5876b06a2) (w 0xde00884e30ae6 0x16042ed85310cb1 0x373c4f889650ac2 0x4427686690066))) (q (q (w 0x18e270801f0fbe 0x494366807d0fa9 0x137427d80630fc2 0xdc00580cd0fae) (w 0x3ac42b989750e62 0x2d427187dd0fd2 0x2e01784850022 0x1ec2d485030185)) (q (w 0x3743ea86a70fca 0x4fc56f81430d3a 0x1fa43ec86b10f82 0x25d439887df0fd6) (w 0xbc073858d0ae6 0xd4c00f84e10022 0x138c02987dd0016 0x3c4468086b6806f)))))))) (q (q (q (q (q (q (q (w 0x19a4019896509f6 0x2f8c06e80d70022 0x1f7c099802f006e 0x138400f858d12ea) (w 0x46029800b0002 0x443f0816b0749 0x1f5406e85730e62 0xbc01b80d717c6)) (q (w 0x2c00087d70266 0x2c46a84e300a6 0x254056400b805e 0xbc40d140118306) (w 0xbe0058a6e803f 0x391a019c00b1919 0x14e3ea80378016 0x1672031c00b1459))) (q (q (w 0x42037c56b0146 0x2c51f40118b76 0x18406280e080f7 0x10cc0088e1d00aa) (w 0x60c2dd821b1296 0x15601987d48023 0x1f52030c00b0cd5 0x8e4009403b8076)) (q (w 0x1f62518339066e 0x27ea043c1b70641 0x2563ea80898016 0x181c2b184fb037d) (w 0x28e0db87410b12 0x2c25f81150cbd 0x2d63c98768815b 0x28d4061c2d315b9)))) (q (q (q (w 0x2c06f8c0b0cee 0x3361388164818b 0x1d8416f8aa100f9 0x1bb441e87fb04da) (w 0x1f62b988b507d6 0x35e0db85890ac5 0xc642b18e910e19 0x1a0c3a687670c32)) (q (w 0x15cc3af83370672 0x6640c8847081bb 0x13f43a586d101ba 0x3860058a7c81bf) (w 0x338c28281e708b1 0x14cc17482ef06aa 0xe60a4803881cb 0xd74378885f088d))) (q (q (w 0x1ca432f40f38a66 0xe1475140f78cc2 0xf4401a8149080e 0xaa081c00b09a2) (w 0xae00583d30186 0x30e174861502f5 0xfdc56e83590a09 0x14cc09984d109f2)) (q (w 0x8e41b0410d8016 0x1e3c191411585b6 0x1294130860701f6 0x48600580f907de) (w 0x210a097c0c71095 0x21d42f8413f949a 0x55e0a884248293 0x2c2a0acc1890fa9))))) (q (q (q (q (w 0x223c3f1415b8296 0x14c41bb86bc82cb 0x398420b417582c2 0x26ec209417b8016) (w 0x3b20bfc00b09f2 0x3b600084d10e92 0x1e8c4048977100d 0x62e00582188313)) (q (w 0x1f843ce84fd0a9d 0x6860f286e6833f 0x1f843ce84fd02d6 0x16344ba85730e62) (w 0x2140f441a38376 0x21644d888f0686 0x6a63218ba30ce1 0x13fc3968171139d))) (q (q (w 0x182400b85f10686 0x15cc3af826d0a1a 0x13ec1e585f0802f 0x68468241718352) (w 0x18740cf81a28343 0x25d42b9875f04da 0x69c313419f8b1a 0x6e40e4810501aa)) (q (w 0x15740b5837d0d9a 0x15cc398856b0db6 0x49c3458b988353 0x115418588ac835f) (w 0x1b7a0dbc0010fc2 0x30a20dcc5ed1cde 0x28cc0b08cb10c6e 0x9b43ea85f10496)))) (q (q (q (w 0x1f843ec81a31236 0x1d7c398856b0db6 0xb4633864b0ae6 0x10546db870c8347) (w 0x2c2b9875f0bea 0x67e0cf8dea8383 0x12aa0e2c00b09f1 0x2c4c941d38016)) (q (w 0x77e00589cc83bb 0x2d2a0f2c00b14fd 0x2c2e841e78016 0x7ae0058bd483d3) (w 0x320a0f6c00b1971 0x2c73341f18016 0x8160058e3a83eb 0xef2108c00b0ccd))) (q (q (w 0x2c21b42158016 0x86e00585288433 0x15a210ec00b13a5 0x2c20b42298016) (w 0x8e60058e4c8467 0xb32038c00b00e1 0x2c227423d8016 0x90600583b0847f)) (q (w 0xdaa121c00b0875 0x2c23142458016 0x422b83b88017 0x6ec3ea85b50496) (w 0x26447842478362 0x103413682930586 0x24c26440998002 0x24e13686091852)))))) (q (q (q (q (q (w 0x1e44328809d0fa9 0xb9456e409d87a2 0x14cc04e82498f5a 0x544124409d8fc2) (w 0x1f943f087e9013a 0x36d46218638813b 0x1f840c780550493 0x246c13681488497)) (q (w 0x425f838f0372 0x1bf4375424d8fb2 0x1e4412687df07fe 0x1f943f087e3031e) (w 0x92c2b9875f0a0e 0x219a126c09d0497 0x1dac129c7e9128a 0x9663f287e107d6))) (q (q (w 0x1c942dc8ead1351 0x10a414687d50f22 0x43ee8455074a 0x1f943f087e90a66) (w 0x1c1449482590ca6 0x1f943f58a950e66 0xb9468487dc84b3 0x1f644a281171842)) (q (w 0x1d7c1f5876b0fd2 0xd4124425d8ae6 0xcc35887d50f82 0x1f041a285a284cf) (w 0x19400d86b50362 0x5440b084fb0faa 0x11541d281250852 0x1f7c12e82670fba)))) (q (q (q (w 0x2a54299873304b2 0x1f943f087eb0fd2 0x6e12680010fb2 0x1f643f0891b1e0d) (w 0x3fc2418454824b 0xffc0e28791008e 0x14cc1f283f71a56 0x1f943f087e90fc6)) (q (w 0x93400d82598002 0x1f7c08e86b08037 0x566124815884bb 0xdb2138c7e102f6) (w 0x8a412487d500ca 0x1fac3f0859f0f82 0x1f52032c2710fbe 0x99c01987dd0352))) (q (q (w 0x1f6413887df00ca 0x1a343f58ecd0e3e 0x1f841f5877b0ad6 0xd1412e40338fca) (w 0x54c0ac80658f82 0x1f843f580330296 0x307c3f940338fb2 0x93c1c841598f2e)) (q (w 0x135c38083e302be 0x7b42258557080e 0x12141148233116e 0x1e441ff86f2849f) (w 0x12b4372425d8fca 0x974114823302f6 0x12a212ec7eb0fc6 0x27842fa80fb0756))))) (q (q (q (q (w 0x1d7c48d826d0c8a 0x1f8c2c689750ae6 0x1f7420a80a884cf 0x12b413380b30242) (w 0xc941a286630fbe 0x1ddc12e814b0f82 0x1f943f087eb0fc6 0x1c4c28380010fb2)) (q (w 0x15ac34683510e3e 0xcc1f5877b0ea2 0x6e126801b0067 0x68a060c0c1036d) (w 0x4863f187d9033e 0xdc249810b1145 0x2cc3ef89f1167e 0x1eb422a82e50242))) (q (q (w 0x1b6c06081510296 0x1fa41a8856b0e3e 0x401687d90fc2 0xb600d80630a0e) (w 0x313c0238b0b0fb9 0x87c11f83f70816 0x2e8c3ea8c430c72 0x1c1c3f085b10316)) (q (w 0x1ac43ef40c186a2 0x1f04172809300a2 0x5440a587ad08aa 0x1b6c3b5875f0182) (w 0x1fa42b583eb0ae6 0x43ec87e10fd6 0x1152028c02d0036 0x30600081570166)))) (q (q (q (w 0x86c22a827702b5 0x3043ef83250f82 0x1a343bd875f024a 0x15ac1f585730e3e) (w 0x1f843f587e306a2 0x14428380010fb2 0x11a016c02d0036 0x90411c843903da)) (q (w 0x9b41238320808f 0xd142b5868d0fc6 0x1463f587d90f82 0x317431381a70fa9) (w 0x2cc3ee803d006e 0x1f0419287df00a2 0x1b6c346877b0e62 0x15cc0a8814b0e3e))) (q (q (w 0x11c1a8856b07d6 0x1f643f087eb0fc6 0x18c28386430002 0x6e00d802d006f) (w 0x3fc1cf842b1705 0x265439a402d86ea 0xb62db87e9005a 0x12b4260841d0f81)) (q (w 0x14ac3d6828d02fe 0x1054071899b0fba 0x1f643b8826d0e6e 0x14400b87de80a3) (w 0x1f6401687eb128a 0xb63b8855d0fd2 0x9b429587750fb9 0x5443d687d90ee2))))))) (q (q (q (q (q (q (w 0x6c016c7e9005a 0x36d46218f1680a3 0x351c37b80b38faa 0x1f52060c0ad097e) (w 0x1d5a071c1091a8e 0x14ac1d6845d063e 0xa343ee803d0f5a 0x1fac071879101fe)) (q (w 0x1fa43f287d90182 0x1b1c1a887130fc6 0x1f52060c0010ad6 0xfdc0aa8c4312be) (w 0x1c1c3f1837501fe 0xa82085c7df06a2 0x14ac59f87ad15be 0x1c7c3f4826d0e36))) (q (q (w 0x12b41e1412186a2 0x3b404486e50faa 0x25d408587dd0242 0x1c7c06087df0b1a) (w 0x2263ec87e306a2 0x1cd4237840700d5 0x12b42dd8143038a 0xc9418e87d50f82)) (q (w 0x1f7c04487eb0b52 0x1fa43f287d90182 0x1a341a8871f0fc6 0x25d41f5877b0ad6) (w 0x351c059406b8b1a 0x1ac0a9856b0d8e 0x1fac3e980b28113 0x1f0404487df064a)))) (q (q (q (w 0x1dec035814b02a6 0xfac38f86c70d1a 0x1443f183510ad6 0x1f52028c01b0fb2) (w 0x7443ea406b838e 0x30610b87d48113 0x1f52076c1f903b1 0x60c3ea410b839e)) (q (w 0x20e0fc80828243 0x1f520a1c2130fa9 0x328c3ea414b975e 0x56e63587d482a3) (w 0x289a0c1cbf30fa9 0x2aac3ea418b83f2 0x68e46d87d4833f 0x1f520dbc1f90cdd))) (q (q (w 0x1e543ea41c792f2 0x74625087d4839f 0x1f520ecc1f91211 0x743ea41ed8772) (w 0x84e66487d4803b 0x1f5210bc1f90ec9 0x7e4098423989d2 0x91e0fc85528263)) (q (w 0x1642126c2e10fa9 0x23ac3ea425d83f2 0x9c62f387d484cf 0x1f5213ac7d30fa9) (w 0x643ea404d809a 0x31606287d48033 0x1f52008c0110fa9 0x7e4059427b8b4a))))) (q (q (q (q (w 0x7e606c87dc8167 0x18720dcc64d0371 0x226c1a180a304c2 0x276031809c8147) (w 0x164c0b886750cc1 0x9b42b9875f005a 0x2763ec809d0ee2 0x1f7c0ab820f0f59)) (q (w 0x6c3b8802d002e 0x15743f4809d0fd6 0x1ec12540178fb2 0xca016c0170c86) (w 0xb400b807b006e 0xb63b68a00802f 0x6e00d802f00a1 0x9d400b86c30165))) (q (q (w 0x14600d818f0496 0x2760bd80e30f21 0x42413d81a31cc5 0x16bc3e082290f22) (w 0x1f8c04e87df13e2 0x2763f587770fca 0x27469481090129 0x1f643f187e50fd6)) (q (w 0x6c0288033002e 0xc04380815e8067 0x2643ec40518a8a 0x1254028856b0db6) (w 0x5c01980370c86 0x5e00087d70036 0x1b1c0d982250405 0x5ac299856b067e)))) (q (q (q (w 0xce0e481808037 0x1f6c3f080b511b1 0x1f6406782b109ba 0xde15880170fb6) (w 0x40c3c8823b04a1 0xcec4e287c1086a 0x1463f2853301e6 0x2dcc4de84051909)) (q (w 0x2b743f2859315e6 0x86c09d40998fc2 0x24c11f80690822 0x1d743b586db043e) (w 0x3ac41f5856b06b6 0x1f94049c33d0266 0x1f8404c87eb004a 0x1df415884dd0fb6))) (q (q (w 0x26600b87d9006e 0x6c034821b0fc9 0x1b6c15e8c29007a 0x3640b582b10ad6) (w 0x1f8426e8099006e 0x5c2ae82b10fb2 0xde10582b88037 0xfac3b58e591852)) (q (w 0x145c27d856b0db6 0x15cc398853302d6 0x2044304863c8133 0x6e00d87e8813b) (w 0x2d631085bd04ed 0xafc0e480d51825 0x38e18c80cf82d6 0x18e443e80410f01)))))) (q (q (q (q (q (w 0x33c73440f39012 0xa74079826d0672 0x8bc55181151756 0x1b6c36383eb0dda) (w 0x33e2b9875f0ad6 0x7840e1809f0d71 0xae415e8041001a 0x5ac31c887d1852)) (q (w 0xcdc0b18e68813f 0x202413683391852 0x27e1178313013e 0x30a2084c0170fb5) (w 0x1eb2019c9a30066 0x79447e413b890a 0x12140b8c99d02f2 0x157406786ea831f))) (q (q (w 0x1f9400d864b0c6a 0x33e02a80170fb6 0x2a8c08a82d501e5 0x20144068617045e) (w 0x1b1c1f586ed002e 0xf443cc40f38ad6 0x11d43ee80eb0f66 0x205c40d816b057e)) (q (w 0x9b42b586db0562 0x70e23e84068347 0x154404838b02b2 0x56606781330036) (w 0x72415f800d0cf1 0x39a4340816b0c72 0xb5401183210366 0x8bc04f835705b6)))) (q (q (q (w 0xcc006c26d03f2 0x33c0fc81590346 0x18d42ae82b1002e 0x1b1c1f586ed0c96) (w 0x1d7c2b5868d0db6 0xce00d80550ae6 0xcc2168c3f1339 0x31c3f540338036)) (q (w 0x1f64019855d0212 0x1f9454c87ea813f 0x27c07980330212 0x17244ce40c78aba) (w 0x10ac2bc40cf81b2 0x4740d8822903ea 0x33c3f5833d149a 0x142401987d904da))) (q (q (w 0x4cc084877d0036 0x34c024409f813e 0x8bc19e835b0302 0x33c3ec87db001a) (w 0x18d42ae80170fca 0x1b6c36383eb0dda 0xd44389856b0d1a 0x6c04f85730ebe)) (q (w 0x3606381f901b2 0x6943ad828d0f59 0x1f6c00dc7eb067a 0xfac3768033002e) (w 0x8143d6409f8fb2 0x19419e81a50eb6 0x1f6404f87db0fd6 0xcc00b83eb0dda))))) (q (q (q (q (w 0x1f840d487d88067 0x15401981f9001a 0xa7416d80e2801b 0x1b1c30f86d110fa) (w 0x2022019c56b0db6 0x18c00640658d9a 0x27e10d87ac801b 0x4a006c07b0019)) (q (w 0x30a419c83370322 0x15ac36d874b0da2 0x30b4367401384da 0xcf437a86db0d1a) (w 0x3540b482be818f 0x159436d8036819f 0x8bc26a40378ad6 0x81c0ba83f281c7))) (q (q (w 0x1f603e884081e7 0x343f184fd0fc1 0x15cc3af84bf0292 0x1d6a08ec7d904da) (w 0x6a0a4c7eb067a 0x5c3ed83eb0dda 0xdea00dc11d0fb2 0x207c5178b6b0c16)) (q (w 0x161c2c2843f08ea 0x1ea403687210bea 0x205c40d8819134a 0x1d7c13687310562) (w 0x137446c406d8ae6 0x47615880170fd2 0x15cc3af826d00fd 0xac408e807c80ff)))) (q (q (q (w 0x1f423a807e80fb 0x3400d87d900da 0xadc3cd401b802e 0x201c0c4837d1692) (w 0x1b600688091016 0x15cc3af83a703f1 0x2b4036826d001a 0x7e409985730ebe)) (q (w 0x144c04e406d8036 0xfa203ec017101e 0x5cc3cb84850452 0x2034408858300fa) (w 0xac400b880b100a 0x341f5876b0ea2 0x250203ec06d0036 0x1454211819502de))) (q (q (w 0x3f42fa860f039a 0x26943d48c7901ae 0xac440b88211032 0x9b42c689750e62) (w 0x29203fc5730ebe 0x26341d7816f0a6a 0x27840e685150c8a 0x1fac62e80fd067a)) (q (w 0xfac3bd84fd0bea 0x7e42c689750e62 0x1f942b9875f04da 0x7e403f87e30fc2) (w 0x6c036807d01b2 0x1eba00dc017001a 0x1b64a186a504de 0x5ac17f83551851))))))))) (q (q (q (q (q (q (q (q (w 0x4fc03ec26d0c3a 0x6a04ec26d0376 0x5c32e401b812a 0x1bb4532813a814b) (w 0xac405287e507d6 0x2b600d80a58212 0x35e2c183490a81 0x250203cc22900f1)) (q (w 0xcdc19c80d302c6 0x187401f80271d8e 0x1f8c0b281bb0ea6 0x1b6c13680cf0d8e) (w 0x8bc0fc800d0ad6 0x6c08487d90fca 0xac40dc401b815a 0x141a013c01b001a))) (q (q (w 0x1502013c027012a 0xfac16a83490ea2 0x2a841178bab1546 0xffc2af83f0807f) (w 0x2b6752817300e6 0x378a08ec1e913e1 0x1704253413f8462 0x13ec303862f1a0a)) (q (w 0x1ec407c83fb0566 0x16344ba83eb0ed6 0x9a07cc2610376 0xcec3e04159801a) (w 0x5c147842f0206 0x6c2a381090fb2 0x9e00680270562 0xbf40b2c7c90fd5)))) (q (q (q (w 0x1f64084802702d3 0x1f9407487e282df 0x5bc31a80e98fd6 0x6c3ec8109004e) (w 0x1e62013c0a5001a 0x4fe1e880a5827e 0x1e641c38ce30109 0x2162c181bb1bfe)) (q (w 0xa3420080990145 0x21604285a9102a 0x5fc30383dd14ad 0x40c2b28385038a) (w 0x1a426e87e909a2 0x6c2a380270266 0x26600b81590562 0xf2437f853d0cb1))) (q (q (w 0x28545b484411c4a 0x30c4c6850d046a 0x941758b01067a 0x1f6c3f287e30fd6) (w 0x1f6415884dd0fd2 0x5c75888e112ea 0x341f5876b0dda 0x98c3da851c804b)) (q (w 0x160c50a8119053e 0x1f6c3f587e3067a 0x5c01286350fca 0x3643ec801b0562) (w 0x2660068099004e 0x1ecc28e874501f1 0xac440f813f0802 0x1c4c40c881b0fb2))))) (q (q (q (q (w 0x5c2b586c71ae2 0x3404c802703f2 0x101c05240a38036 0x6c2a380a30716) (w 0x206440d81330fb2 0x9c00b856b0d8e 0x207a051c00d0132 0x1d442c782b1010a)) (q (w 0x15ac36383eb0ef6 0x2162c689751036 0x1f1c11b81230b41 0x1e400b88210972) (w 0x1d440518821010a 0x5c40d881907d6 0x26401387d90036 0x40c0344079801a))) (q (q (w 0x5c00d80b30a8e 0x34013856b0d8e 0x160452b40858132 0xe2c1fb805b0902) (w 0x4cc00d8085085a 0x9c1f5875100f2 0x4dc3e7405b8132 0x2161e881030f72)) (q (w 0x17e6ff805f0621 0x17c203838b0109 0x3400b854700b6 0x9c09987d90036) (w 0x9400dc0790132 0x1fac13587e2804b 0x3400d87d9045e 0x20ca02dc0790132)))) (q (q (q (w 0x4dc5fc87b9051a 0x9ac4c582290f9e 0x9402d8851108a 0x1e400d856b0d1a) (w 0x343ec80270132 0x382012c0530037 0x9e3c887c109a2 0x9a02dc95d0df6)) (q (w 0x5043ef816d1d4a 0x1bb4363805b0266 0x1f8c0dd83eb0ad6 0xac43ec84dd0fd2) (w 0x42400d8017001a 0xb140324025804a 0x16e5748542804f 0x13f406e80870e75))) (q (q (w 0x25d4398856b0d1a 0x15cc3af826d0b1a 0x5ac0d0405f85b6 0x206440b89a50376) (w 0x15cc2c689750e62 0x9467b801a80cb 0x19e41aa8022804b 0x1f7406a81c90066)) (q (w 0xafc3db81ad08f6 0x1b6c363816b00fa 0xb74136856b0d1a 0x207c5f687228067) (w 0x17e02f884280f3 0x87c0d888c903d9 0x17e02f859d149a 0x1bb459480df0025)))))) (q (q (q (q (q (w 0x17c2c6897507d6 0x18743278d048027 0x206439189a500ca 0x17e136858d12ea) (w 0xce41d8033018d 0x1e423a807f0fb9 0x9400b880504da 0x940924065801a)) (q (w 0x18d40094079801a 0x37ac2df82b100f2 0x9b4032812f0036 0x942b9875f0fb2) (w 0x11c03c4013801a 0x942b9875f0036 0x1122009c0130266 0x17c04e884b0066))) (q (q (w 0x1bb415880170fb2 0x15ac36d86c707d6 0xce009800d004a 0x342b98731004d) (w 0x9e01981f90026 0x6b401181c90cf1 0x20ec063833d02d6 0x17c067809d1096)) (q (w 0xcc0fc802704da 0x1b1c36d868d0026 0x3401280170ad6 0xd1c1138e00801b) (w 0xd7436882b9057a 0x15ac36d83eb0dda 0x8e01281688027 0x8c3f581a50275)))) (q (q (q (w 0x8e3ec80250212 0x1fa43f580930fc1 0x94158801709ba 0x1f64084801b1bd6) (w 0x5c03482410046 0x6c0118133001a 0x1044096823e804b 0x49c04f40279bd6)) (q (w 0x1b6c00d87e90fc2 0x1a401281f90ad6 0x90400680170046 0x3400d801700d2) (w 0x3662006c0230266 0xbc00640238436 0x434387400d8036 0x14cc3ed8d990c22))) (q (q (w 0x103401d401b8fca 0xce07787ea804b 0x38c19383cf03c5 0x1d3427f85f10c6e) (w 0x38bc34183190e5a 0x1bb43a886c70ebe 0x15cc19b833905de 0x2a8c5d583eb0ad6)) (q (w 0xcdc0d5403b845e 0x15ac5518bab0d8e 0xa7406b4047845e 0x19619e806e80bf) (w 0x3882037c00d0fad 0x1e940f5407982c2 0x13c03583ab0aea 0x1df410f8ead0182))))) (q (q (q (q (w 0x394368404f82c2 0x1724027859d0c3e 0x2434287dd074a 0x14242ae8019038e) (w 0x1d443f287db0fd2 0x5c3ec87e107d6 0x66037858f0e66 0x1f740b086850bad)) (q (w 0x643f1894708e2 0x1f943f087e90a66 0x13e037858f0e66 0x1bc02780c503ad) (w 0x13e3f287e10fd2 0x45c3a584bf01ed 0x251c3ee8daf05e2 0x1f6c3f480190fc6))) (q (q (w 0xfac3b587510fca 0x163c39980170fc2 0x1f0200cc04f00de 0x1246d7801f006a) (w 0x1e4402780c90032 0x1bb43a887131c7a 0x1f941f583510a66 0x1f843f487d90fb6)) (q (w 0x11d400cc06f002e 0x1d2c04784b8803f 0x19cc16882d3016e 0xd600b85d7059e) (w 0x58401a80c90161 0x8a43f1837d039a 0x1e201ac06f00aa 0x31740e687a105a6)))) (q (q (q (w 0x5c3f1814904ae 0xd4024c56b0dea 0x7c3ee81090fb2 0x1f8400c806f00aa) (w 0x2de402a871a806b 0x1c7c3ee87df0452 0xd400c801f06a2 0x1f6c02a8048806b)) (q (w 0x1bc00b87d9006a 0x1f8400c801f0fba 0x1f1402881648033 0x7e3f4802b01b6) (w 0x1c4c00f80210fb9 0xfac1a887330ed6 0x1fa43ec87db0b1e 0x7e00c806f002e))) (q (q (w 0x1f6407484bf0c41 0x7c02a81090c6a 0x7e3f287e10032 0x863f487c515b9) (w 0x38f43c8802b847a 0x1f942c785331252 0xd600b87e90fb6 0x1f62024c5470db9)) (q (w 0x124084863501d2 0xd402a850708ea 0x663f08019003e 0x1f1400fc23d0f21) (w 0x1f942998bab0ca2 0x5c3f487e10fb6 0x14444b640358032 0x310c3c8872504ba))))))) (q (q (q (q (q (q (w 0x2a8c19d87c10452 0x1f643f087e5045e 0x24a446587050212 0x6400b80350b1e) (w 0x12e40e1838a8033 0xd611480171546 0x373a024c0950031 0x143402381bb0076)) (q (w 0x343f487d90fb6 0x1f9400c8049002e 0xd40a787aa8077 0x64c1038c430452) (w 0x8bc2c788cb088a 0x39a46e740359756 0xce40dd8319006a 0x167402383370676))) (q (q (w 0x42411787d91546 0x18d400c850d001a 0x12401d85730ebe 0x76c3c840198fca) (w 0x1f8401587da806b 0x1d440c2402b802e 0x1f8429983eb0056 0xd2015c0170fd2)) (q (w 0x1ec01540359886 0x1584256811c8077 0x1ddc19e898d09f6 0x443f583d50426) (w 0x940348275049a 0x1f64099865b0242 0x1f8c00687d70fb6 0x1634470858f0e86)))) (q (q (q (w 0x4600b801901b2 0x23f43e2803905d5 0x641f586ed0fb6 0xcf43bf4025802e) (w 0xf443f582eb0eee 0x1bb4008822f004a 0x16341f5892911c2 0x1f643f4803b0b1e)) (q (w 0x4601580170fb6 0x163c46580b30129 0x1f9401580110076 0x9611482968023) (w 0x4400b848502f1 0x4400b80250032 0x6610d80118032 0x592012c02f0021))) (q (q (w 0x1f6400880e109a2 0x643e280170fb6 0x4200cc0170fb6 0x1f14336402b80a6) (w 0x1f6c008802b0436 0x6600b80190f22 0xcec30f822d003d 0x1f1400b87d90fb6)) (q (w 0x643e0833b0e96 0x5c01587d90fb6 0x4411e80228033 0x170a01dc019002e) (w 0x159407786071956 0x132c26881d70fd6 0x1f1407084110982 0x4401d817911fa))))) (q (q (q (q (w 0x3643ed87d90fd2 0xca023c0170032 0x23f4070841109a2 0x11c2d9803b02f2) (w 0x5c3ec87db0032 0x33dc00840198022 0xee23a80188067 0x18740e680fd0199)) (q (w 0x16c4108899c808f 0x1f8c48d80468093 0x167c17387df0092 0x8a411e87c10f5a) (w 0x167456182210f22 0x142401987eb067a 0x1f843ed87d90022 0x1dec37687dd18ba))) (q (q (w 0x1c642b5868d07d6 0x5c01d8eb112ea 0x146a008c02b0032 0x6ec0fd82e716b6) (w 0x1943d68221044e 0xfd43f5823d0b3a 0x1ccc01580110736 0x31741f5858f0dda)) (q (w 0x1f6c3f0803b0fba 0x6400680170fb2 0x5c0c7400d804a 0xc5c006c00d0032) (w 0x5e3748cac8023 0x6642085d310ad 0x212c1af89490f15 0xfac3b587fd1092)))) (q (q (q (w 0xae2e987ea804b 0x3200cc019109d 0xcc40064033978a 0x11e27e88428077) (w 0x32024c2790019 0x72c006404f84fe 0x1960ea800c80a3 0x32035c0890019)) (q (w 0x44c006406f8806 0x1f6088800c80f3 0x3203fc10f0019 0xcb400640858652) (w 0x226199800c810f 0x9ca047c32f0019 0xa1c00640938022 0x2760c3800c8133))) (q (q (w 0x3204fc10b0019 0x147c00640a38a16 0x2ce5fa800c814b 0x32060c14b0019) (w 0x4415a40c382a2 0x31e49c800c818b 0x32066cc8f0019 0x17f400640cf9aee)) (q (w 0x35e2ff800c81ab 0x386206dc6010019 0x67c00640dd8022 0x38624d800c81bf) (w 0x32071c1b70019 0x1a3c00640e98d0e 0x3e634c800c81df 0x3207ec6c10019)))))) (q (q (q (q (q (w 0x1c44006410983b2 0x43610e800c8217 0x32087c7170019 0x360400641118e3a) (w 0x246048800c8227 0x3208cc7470019 0xc4006401d803a 0x476448800c8063)) (q (w 0x32090c2170019 0x1dcc00641238ede 0x2e605c800c824b 0x32040c0810019) (w 0x4c400641278472 0x4be2fd800c825b 0x32098c2470019 0x9c4006413784ce))) (q (q (w 0x4fe415800c8277 0x320a0c4690019 0x91400641498486 0x53e0c6800c8297) (w 0xa62006c0290019 0x4400940298022 0x524263847e8023 0x169c04281968027)) (q (w 0x5461e987788293 0x1bc18d81dd0255 0xf4c01d8c9d00f2 0xc0c111809080df) (w 0x56631680908257 0x59610f84dd06c1 0x1f7a0b4cc7d1081 0x5b63f187e11bbe)))) (q (q (q (w 0x5be2c787430362 0x5ce3be89590185 0x5d63eb87610fb5 0x5e0598017010d) (w 0x30406141198232 0x22061c50902e6 0x50409b40f981f2 0x4c0194173813a)) (q (w 0xce4b181168027 0x4dc0f880bb011d 0x2ee01d80c100d6 0x45e25f847f1a99) (w 0x9840e0867b008d 0x1d7c0128019011e 0x45c0e782590ae6 0x1ac0f88219082a))) (q (q (w 0x2ec002803b0362 0x2b4400540198182 0x9600c813a8017 0x1f741a887130151) (w 0x2c00181f1082a 0xe00c8055004a 0x1f943f0802b0fc5 0x6605f82908017)) (q (w 0xc012c0c302dd 0x159441b402b8076 0x19846a885810e2a 0x9a413b82d30c0e) (w 0x1dac0d8808106ca 0x12dc6e8806b07d6 0x96404e812302be 0x11e035802b0006))))) (q (q (q (q (w 0x3dc1e8827708a9 0x258c3f287db0e96 0x1d443f087e9051e 0xc054c3eb0ed6) (w 0x1fa2015c02b008e 0x1ddc38a404782ea 0x2ee3f187eb0fbe 0x1ac0d880030056)) (q (w 0x5a2001c03b00a6 0x11dc2f787ad0eae 0x8540f384150fae 0x32b433086070222) (w 0x2c2b9875f097e 0x1ac04e81b100a6 0x1ac2c7874302da 0x2bc043402b8362))) (q (q (w 0xc015807d097e 0x96401987e880d7 0xfac3b5806b0067 0x12c0ba406b80aa) (w 0x37ac06f87e9043e 0x12e015800300d6 0x30c0158127002d 0xfac3b580330096)) (q (w 0x5e029804b0186 0x962015c9630a7d 0xac3f240338102 0x1dac4e286070fd2) (w 0x258c468402b87d6 0xcc015804b8fd2 0x5c0a4856b0dea 0x1e403f80550a0e)))) (q (q (q (w 0x1bc2d3402b8006 0x141c0158033024a 0x33b2035c01700aa 0x12fc330869707ae) (w 0x33b2037c3d302a2 0x198426780af83ce 0x2fe04384bf138a 0x1fac3e0834b0e95)) (q (w 0x2fc3f489630fb6 0x15403f802b00d6 0xb2015c003002e 0x1f6c02581650986) (w 0x1bd43f0845502ae 0x141c037807f0ad6 0x37ac001801700aa 0x245426e402b8056))) (q (q (w 0xfbc303853f05a6 0x27c42498415001a 0x5c0e787e50fbe 0x1dac1a8871f0a0e) (w 0xc07d802b07d6 0x37ac27b400d80aa 0x5c04080a913d6 0x1f8437e83f708aa)) (q (w 0x15401587e30fbe 0x71200bc00d0fba 0x1fac3c187c1028a 0x115425683f7002e) (w 0x1f8c3ef8dc70dfa 0x1c7c00687dd0fc2 0x3ec02a802b06a2 0x326401940038006)))))))) (q (q (q (q (q (w 0x5e2006c0d90266 0x5e09980270046 0x4cc07a803902f1 0x1fa400e801a8047) (w 0x5c1f587510fc2 0xe02a8003001a 0x1f72006c4750079 0x343f084750162)) (q (w 0xe0018485001b 0xea00bc47501a1 0x77c09a401b8362 0x12144ce893511fa) (w 0x76099811d0902 0x262013c15b090d 0xc04780490c0a 0x2a015c09d00aa))) (q (q (w 0xac016c1b100aa 0xae01d80030216 0x57c0a587a10015 0x1540d8809d02e6) (w 0xec019c0030256 0x9a015c0530056 0x16ac0c1836f06e6 0xc03e8d57026e)) (q (w 0xac042809d00aa 0x742012c025004f 0x9405c80610286 0x1542838003004e) (w 0x960158085013e 0x1a240044027805a 0xc012802701d2 0xac04f80550a0e)))) (q (q (q (w 0x9e043802580a6 0x9404380490c09 0xb6001803100aa 0x1dac06d82d30a7d) (w 0x88c0af403987d6 0x6fc31186070072 0x141c018802d0132 0xb602a80030fca)) (q (w 0x98401cc9450e4d 0x1540018001004e 0x9400180d7005a 0x9e019802580a6) (w 0x13412b402d810e 0x403c801d027e 0xb04169802b004e 0x4ac067803102b2))) (q (q (w 0xb400180250132 0x2640678031002e 0x940958055005a 0xe04a80530006) (w 0x1f7c3e084b31b8d 0x310c09440178fd6 0x3a1a00ec58f1196 0x960d8801d028e)) (q (w 0x9e0a98a1307bd 0x9a015c291011d 0xac00280250106 0x1440af801d04aa) (w 0x3da40d8800300ca 0x1607e800300c2 0x15ca00ec30d19d1 0x7bc302402592fa))))) (q (q (q (q (w 0x98404440278c06 0x1600287da8057 0x784016c6ab01b9 0x1f5c00d887c8067) (w 0x232c002822f0fc2 0x163f280030b1e 0x12e13282d50571 0xa441d0800701d9)) (q (w 0xec047865514d2 0x1360318004800f 0x14e30d85810c05 0x14c15c81b10055) (w 0x1fa43f1896302d6 0x15cc45a87e10fae 0xc0028007009a 0x110a003c00519ee))) (q (q (w 0x1a52015c2df0ed6 0x9bc04481b100ea 0xb6415c405584c2 0x10c4a0406b84ca) (w 0x186c386800f0b12 0xe044a140438d2a 0x17c4035826f0086 0x246c0b58b6b0dce)) (q (w 0x25143f487e30fd6 0x22d42c787330fc2 0x1f5c00185730ebe 0x392a021c007009a) (w 0x6c43aa857f07ee 0x16c431c8695043e 0x1d643aa404d8fc2 0x1c1c0268c431582)))) (q (q (q (w 0x1424002804306a2 0x6d402d404d8006 0x16e31c86950332 0x15842c087590bc5) (w 0x16c6218ac107da 0x1b9c298839516c6 0x1f8c3f5891b1e0a 0x1ccc3a1875f0fc2)) (q (w 0xc026858f0ae6 0x10c31a80070b7e 0x3012002c7d7000a 0x2e7443e400785a6) (w 0xec06381b10fc2 0xc2c788cb000a 0xb6c0198ec68087 0xce1178aa3110e))) (q (q (w 0x1f843f287db02d6 0x1bb400282950086 0xc2c788cb07d6 0x3c4a021c7d70aba) (w 0x1360ae8109054e 0x36ac10f83c50c71 0xafc05085f480d7 0x18e4007894304de)) (q (w 0x1ac3ed822f1d8e 0x3c143cf85370fd2 0x1f943f1891b02d6 0x1ccc46582950fc2) (w 0x15cc3af88b50b1e 0x1400180430fae 0x87 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581239),(1,46),(2,1035927981934198899),(3,1693455173106475123),(5,9298240005718479364138),(6,136904634187928),(7,517972787932028935),(8,2535583470432526721493883951562784),(9,16980336797),(11,12766281934770598543386),(12,7121262966002171396211),(13,1261611),(14,136902151053457),(15,1253392),(16,1116976278055739457),(17,9335133493863348674593),(18,1035858704312188975),(19,76473708756678420748132467),(20,4206132396423546994706),(21,1855549574715285559),(22,747747822181267056001584267302),(23,1974503),(24,16980041901),(25,53175245398903425531660500433637785632),(26,5313171257165546389551),(27,8338473319547550490662),(28,76171477274750967471824946),(29,1392794),(30,117659959230487),(31,309519165960705304820040720416),(33,8855473083360773824544),(34,307043890308155370335036063782),(35,1116998272918356000),(36,12282405043),(37,11437499275394888933414),(38,1139542662825025583),(39,12148170899),(40,15772000427),(41,76473708486397017264545834),(42,117573718072667975469916207),(43,106113676992527),(45,19940691831600253590834419437995941902),(46,16711868440),(47,61147023404446352143336132103339712560),(48,238),(49,1974507),(50,15771984011),(51,1117024664419500097),(52,105563586183201),(54,33798608172834084827045338062267115496124772057094),(56,132505916678297),(58,213858165866511),(60,14698111115),(61,1925351),(62,14698111123),(63,14698127515),(64,16980295873),(67,1458346),(68,11946770586),(69,139104396091607),(70,117270416733608749864181792),(71,1458330),(72,136901547188390),(73,1378131176279400466),(75,105565331333177),(76,12282388594),(77,109412398870107956041015311),(81,124258908299378),(82,100616455241842),(85,76171477306281111860953202),(86,911224825362320089968539983889),(87,1067481769313001682),(89,1392787),(90,139104932782194),(92,1017933376915955826),(93,1135039063197958186),(94,9298276030114432434290),(98,168229104672791),(99,12416622746),(102,12416622762),(106,134155586691186),(107,12282314866),(108,1761313),(112,121509659361436),(113,8486326515110568149039),(114,7464233779847732975262144062267449),(117,4169428079252425007121),(119,1040449723704598642),(120,1139531116207874199),(121,6775072593223095598088153597337614),(122,139098959618201),(124,100615112933490),(126,100067639115891),(127,14429986961),(128,139103052914721),(129,1139547059394945169),(130,4206335084793312657414),(131,14832697459),(132,128654807236655),(133,12282183794),(134,15705268371),(135,132507191648370),(137,136901479964807),(138,11806425149669825126432),(140,9335133493862677692531),(141,16980467927),(144,8486331036853211119663),(150,76473450475217250927140911),(151,101167351783538),(152,623996741834759921135707373615),(156,1058456974515921005),(159,100617327558790),(160,136901479989383),(165,12282126450),(166,1121502421899747473),(167,12349530226),(170,1504261105521393678),(179,4464625524027746082838),(182,13356496678136987934762),(184,136902083805217),(186,864791192133828640),(187,60150102410084754279964678472482504744),(188,105563317993505),(189,136903896080529),(197,8486331036855090610223),(206,126458199982232),(211,886458763679773548573985464342),(215,36573806464473370882072601),(230,517972787932479526),(233,120410617757850),(235,126458468679795),(248,1053962723422060682),(249,1630361895557537869),(250,136903157612701),(251,1612345298024603689),(252,704545),(262,9335174029561348587688),(269,16174522521),(276,16711393425),(277,13577348635934796931113),(281,136903963189393),(286,1253521),(288,136905372205213),(292,1080943082318782511),(295,5111783786803820727254096341508210),(297,13873086586882840469607),(302,91280983579209279060885518),(303,139102516387954),(308,76473708774696121416556696),(315,121510666362994),(328,819754100241612915),(333,544997682218278945),(343,517290348698313165347014244998052143661104),(410,4243233078744349106190),(424,428),(429,35738154893360),(452,113648325319807451179917368),(465,8486322008206633984042),(470,544998782669348889),(480,36574175475913289422340121),(488,16979796113),(489,120410953375858),(493,2535600816102105108162437013962792),(501,413),(504,183623811153934),(508,224307956056145),(509,134154512908402),(512,1116998272919207993),(525,136902151069856),(545,206716307144760),(546,292759817054060569),(557,188022327492678),(558,188022327492630),(560,1540278906820018198),(610,139104395944141),(617,1657386792527724592),(620,128657490935890),(622,136352328237113),(634,1711436585662906428),(661,544983387359035417),(690,8121122872),(693,432),(697,420),(699,824258247879999602),(702,1062978718233084019),(709,13577366650331427610672),(710,416),(711,424),(756,63779392733266),(764,1139547061341233267),(781,517973337956999210),(783,35738154827808),(796,463901001410535438),(808,62129386676241),(809,129207314866290),(831,222652312666118),(840,216057524879400),(842,463901001343385614),(849,3350817),(854,218258695880776),(867,3547439),(868,3186995),(870,13208332681419566800943),(872,35737886392352),(873,1072111387911702669827462397966),(874,891425033308082321392344514600),(877,3547447),(890,3547457),(899,3514703),(901,1646745),(903,13577938677313427013680),(905,3514711),(911,3514715),(914,1657456613932204080),(915,8634112159971267207218),(920,3449191),(921,3481959),(923,63779392602162),(929,3481963),(930,188030649032726),(933,35738154893344),(935,124259109585010),(939,66528238559257),(943,3449203),(944,544971292731113504),(948,792358098593123057195991621664),(952,15772475506),(955,131957099831405),(966,292766964819165209),(975,108203325485551235583762470),(984,945853786403782712),(994,136349642924089),(1014,1116998272918454304),(1020,463901001410535466),(1069,562985690770702365),(1098,11437526296992653131814),(1114,3449143),(1115,1121502421430042769),(1125,3481903),(1129,3449175),(1135,139103053766856),(1150,105563586494497),(1165,128650578813027),(1183,16174973137),(1185,32340684347767820887670790),(1186,138555109056627),(1193,83571004350519),(1201,105565331071033),(1210,3416427),(1229,1761484),(1237,1914056233065988110),(1250,16980541659),(1255,68727597850680),(1260,11806479192865420607517),(1264,13356005721448725102666),(1272,15705260107),(1288,824257699399393415),(1295,563012083009585200),(1330,96718234826095207838384153),(1332,132504104632497),(1337,1842040971433844776),(1345,36574175471409690399072288),(1353,563012083009323025),(1361,508942496047685664),(1394,16980222125),(1410,106114214731921),(1426,139103993299117),(1433,16980582635),(1451,139104127639767),(1457,13651153627726985224245),(1461,13208413748962376736809),(1492,235851083202582),(1493,508942495779250208),(1501,11806479223652350337056),(1503,1747432393037717551),(1505,1819489987075645487),(1538,1693422187489157176),(1569,9664061455),(1570,16979435613),(1582,15435751495),(1587,16980516984),(1611,224308023312483),(1616,136902151151776),(1621,16175194339),(1624,13208386729564038815782),(1640,130304208887976),(1654,1053963273782313164),(1658,136902151110825),(1659,16980582641),(1684,12953329680),(1685,106113677533265),(1707,16980476123),(1715,16175128791),(1740,105563586428961),(1748,136899332292742),(1749,136902151151792),(1754,131951059410991),(1767,15503081578),(1774,101716906573991),(1787,11806425149670160719904),(1822,1657386792259166225),(1838,891425031574052344718489354278),(1851,16174817433),(1859,106114953076896),(1871,869293695404605585),(1880,3408064),(1891,11142342363015744405542),(1908,100615582834826),(1922,108203104088588605979025455),(1930,15975961310911032246286),(1972,1080995317913796655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573788 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xe8a035c9ab0b1d 0x13c00c821f04b6 0xc01d808f0362 0x1fe2021c043000a) (w 0x13e001801b8036 0x34c065805d0fb9 0x1a5403a826f057e 0x13c5df803b0362)) (q (w 0x22d40b58005052a 0x1f6c00187e10ae6 0x1545df404f8086 0x13c3f48047112a) (w 0x10c00282950fb6 0x1f842b988b502d6 0x172021c7d70006 0xd9a027c6d105ba))) (q (q (w 0x6c3f04055818e 0xf200dc7d70006 0x1e4445a82bd047a 0x5ac11683590ae6) (w 0xc02a87e10fb6 0x1f5c06c8133000a 0xd9a002c01b0086 0x6c4066801b80ae)) (q (w 0x10e00187f90c72 0xb4c3f489450ac9 0x10c10f83651b56 0x1a52021c7d70fc2) (w 0x3f41b481b100ae 0xc3f08a690fae 0x254c1c440558086 0x36d400e8b050fd2)))) (q (q (q (w 0x6c402887f902be 0xfac3b587e50fc2 0x15402187d701fa 0x69c230401d8006) (w 0x4541a4802c8087 0x5ac0258df7045e 0x1f843f587db0fca 0xfac376801d0aba)) (q (w 0x15cc45a858f1196 0x763eb800300c6 0x87c0d88019010d 0x2ca00cc2070412) (w 0x5ac34a80190362 0xb607f8c428033 0x1f842c788cb0032 0x15600e80810006))) (q (q (w 0xcc3f2876918cd 0x1bb446588b50096 0x15741f5858f0ae6 0x1f840b580550fb6) (w 0x763eb801d0006 0x17c4019c26f1285 0x1a5402d860916d6 0xe542b9875f16c6)) (q (w 0x1ccc782816b039a 0xcc15f40558b1e 0x7343ee803d0706 0x87c0a680ff02d6) (w 0x22d42b586391e2a 0x2c0b5879f0fd2 0x1d7c3f5891b16c6 0x3c143f285370ae6))))) (q (q (q (q (w 0x742c787330fc6 0x152005c0030fc2 0x7341c085bf005a 0x2a016c00302d6) (w 0x1f7401687e50136 0x246c2c7874318ba 0x743f181cd0fd6 0x2e00187e102d6)) (q (w 0x1544b180150579 0x1d7c5b188b500b6 0x5ac0e683950ae6 0xb62c787331e0a) (w 0x159c0fe804f008d 0xb462e83ed0fba 0x1fac48d87430b7e 0x5ac3f181cd0b1e))) (q (q (w 0x18e2016c7db0fc2 0x1f9411789e107da 0x73400587db005a 0x1f8c48d87eb02d6) (w 0x742c787430fc2 0xa8c00d400b8006 0x6e09680b70522 0x1b2016c0450399)) (q (w 0x7f43b086d10336 0x1cc4782875f001e 0x12c01681b50ae6 0x3e2b586db02d6) (w 0xaf413780150cfd 0x2f0c02d82df112a 0x12c0078207045e 0x6f42b586db0d8e)))) (q (q (q (w 0x1cc47828395005a 0x3e0b581cd0ae6 0x1f6c00c801b0231 0x5ac01681b1001e) (w 0x192c3f087e31236 0x15ac36380050016 0x163eb801d0006 0x2b43d683d10f21)) (q (w 0x1d44376800314ca 0x334446f86608017 0x87c0aa8cf50fbe 0x9c0358d2b08f2) (w 0x13407e81b11d0e 0xfac00587db0102 0xd44383856b0d8e 0x2e3f280030fc6))) (q (q (w 0x2c007c02f0009 0x29941e887ac8017 0x1f941f586ed0fb6 0x20200ac0031886) (w 0xc621801501fe 0x1ec3eb800f0016 0x1ec002400b800a 0x54c0038366801f)) (q (w 0x1c43858106800f 0x1e446da8a92802b 0x1fac07f80198fca 0x6e00580030fc6) (w 0x107c26c84ad0465 0x1f8c3f580190fbe 0x6c3ee817b0006 0x1f8c00587eb0032)))))) (q (q (q (q (q (w 0x1c3f4401b8006 0xfc3ed80190036 0x1428687e50eee 0x1f8c00183eb0ed6) (w 0xbc00587eb001e 0x242002c7d7000a 0xea005c30302fa 0x15f2007c06500f2)) (q (w 0x1442cd8b2501c2 0x4fc03e808e8037 0x4c00d81410012 0x8f401a400f801e) (w 0x1f741e08c5d0f5a 0x3c3f4811b0a66 0x1f94117807b0fc2 0xc00280010fb6))) (q (q (w 0x1fa423a81d6801f 0x2eac551875101ca 0xc325800f07d6 0x1400087db0aba) (w 0x3e03d87e10fca 0x8a40b08c4304b9 0x4e00080030122 0x1b1c3b582d304a6)) (q (w 0x15ac1f58bab0f82 0x8bc00787eb10b6 0x1ec3f087db0fca 0x3e00180050002) (w 0x2eac551875100bd 0x3da4030401b87d6 0x9e018820c803b 0x2c013801b0fd5)))) (q (q (q (w 0x3c3f186350017 0x1f9400087db045e 0x6e002850d0006 0x1d443e280ad003d) (w 0xfac5d586c70e0e 0x1f8c00d856b06a2 0x1400087db001e 0x3c00e80030fca)) (q (w 0x6e017800f8006 0x1a4404887390da9 0xd241a382d303ee 0x1cc431a861f0da2) (w 0x18c007401d8ae6 0x7f40ff802c803f 0x74c02c8088804f 0x122c19a402d83e2))) (q (q (w 0x1f8c07d802d0fbe 0xb4c0c54031882a 0x243e0811313b2 0x434016807900fe) (w 0x5a004c0010fb6 0x105401880090452 0x1c7c39385e904c2 0x1e442b586f506a2)) (q (w 0x33dc3f5801d045a 0x18c00d87e11236 0x1f6c001800f0b7e 0x1d2a00bc0050002) (w 0x24430d82d30c9e 0x1ce472e816103f6 0x1cc431a860f0d22 0x7411382210ae6))))) (q (q (q (q (w 0x7f4004816c805b 0x17a400b8261082a 0x1fac00e802d0e4e 0x163437a897519ee) (w 0x18c3f1891b0ad6 0x43ed800f0b7e 0x6c3f08003000a 0x105425f8cec8013)) (q (w 0x5e3f0891b0bd2 0x131400b86071389 0x5e007801f0036 0x27c419a8c450ac1) (w 0x246c3f180170fbe 0x1f8400f858d12ea 0x80465840178036 0x12439380530c6e))) (q (q (w 0x1b442fc810904c2 0x3c3f58017004e 0x1fa400280010fb6 0x15cc39887e30012) (w 0x6c3f08003003e 0x24c364808c801f 0x2eec01c85e9014e 0x1bd4007864b0c12)) (q (w 0x1fa400f856b1236 0x1f6c00d87e10012 0x1400082b10006 0x403d8022800b) (w 0x4c18281788013 0x3e00087e50452 0x1fac30381010cbd 0xfac3b589cf0886)))) (q (q (q (w 0x23f411e8d988027 0x1c941fb80f2802f 0x5c11481f51886 0x1c1c3ed822f0266) (w 0x1d442b586c706a2 0x1400187e507d6 0x13d425a82ae8037 0xf443f589450696)) (q (w 0x8bc47e8d990f82 0x1d442b586f50fb6 0x1400183eb0ef6 0x273c3f5401d8fd2) (w 0x13741d687ad01ea 0xa6c00e81330fae 0x140fc87db0fd2 0x1fa43e28c04803f))) (q (q (w 0x1ab41fc858a8047 0x1172013c6a30d3e 0x10644e78737018a 0x1c4c34e86c9004e) (w 0x9e1f5875106a2 0x1cc1ff80f31c79 0x8c0738027027a 0x7c00487eb128a)) (q (w 0x1fa414d801d023e 0x1c1c3ed822f0036 0x1d442b586c706a2 0xc3f283eb0ed6) (w 0x1f5a004c00503f2 0x5c114800f0492 0x9c09e400f8006 0xf4408f87eb128a))))))) (q (q (q (q (q (q (w 0x39c3928651003a 0x1fa401085330536 0x1b1c3ed822f001e 0x1f941f587510ad6) (w 0x1f8400281f90006 0x1f1400940098012 0x5c120821b0fd2 0x1409987db0012)) (q (w 0x328420d80fc8013 0x2400280010266 0x6c41d58138801f 0x1ac1f887e309a6) (w 0x1c1c621801907fe 0x1f941f5875106a2 0x1dac0038db50f22 0x36404087eb07d6))) (q (q (w 0x1fa40048003000a 0x540044007801e 0xeb43d64007800e 0x1f5c00787e9000e) (w 0x140fc80090002 0x1e1be8042800b 0x1a40bc825f0205 0x1f145414009800a)) (q (w 0x1f6c3f287e10fd2 0x2ccc031807b0012 0xb743eb40098006 0x884008400f8f5a) (w 0x5ac009c6d10023 0x143eb87e10fd6 0x1ec3ed80030012 0x1b62004c7db001e)))) (q (q (q (w 0x5ac1be82bd1752 0xf411484010fc2 0x7e403487d702f2 0xc03d800901b2) (w 0x2eac0014009800a 0x5603187e4801f 0xb4c0a7400f801e 0x4bc0a58da8802f)) (q (w 0x3c16987c50242 0x2403d80030fb6 0x19c3ed4009800a 0x2403481790452) (w 0x26002807b00c6 0x5ac01480cb0579 0x8846b387e1004a 0x1b443c686db0fca))) (q (q (w 0x142b584451756 0x1f5c3d682dd0006 0x1f94017819c801f 0xb74001800f1756) (w 0x1ec2007c7d70f5a 0xd4413087130e8a 0xf411487e90a56 0x3640fc806902f2)) (q (w 0x1f6c3eb82dd001e 0x38a007c0050f5a 0x2ac57280a51422 0x28c23a899b08ce) (w 0x1840178cab021e 0x6e00280990006 0x52c7b480ef01f1 0xc002801b00c2))))) (q (q (q (q (w 0x2a00ec009001e 0x1f947b4822f0a1a 0x18431a87e30006 0x1054389845a8017) (w 0x32ac62e80a306a2 0x1840b8800b005e 0x1f6c004800f000a 0x182005c01d0fba)) (q (w 0x117406480a50a46 0xfec06a84150a0e 0x15941a886070e26 0x1f7400587e90f8a) (w 0x3c04c801d0fb6 0x5d2004c0050012 0x1f5c00280030022 0x9dc5ab86608017))) (q (q (w 0x1400480810ca6 0x4600280b4801f 0x355c1e984bf015d 0x1d5c3eb401d8102) (w 0x4413486070fd2 0x2043d680610b66 0x3da2008c0090002 0x9dc33080110116)) (q (w 0x184040800f003a 0x3e00480050006 0xc3f080ff0491 0x2400080630fae) (w 0x1c001401180f6 0x34a40bd824e800f 0x1f843f280eb0f22 0x1f7403d800f0006)))) (q (q (q (w 0x2400280630022 0x7600480010fae 0x31743f081af0fd1 0x1f7403d80030f5a) (w 0x43eb801d0022 0x328474f40118012 0x1fac00c8153116e 0x4400780030fc6)) (q (w 0x3400480610b66 0x59a006c0090002 0x6407f87dd007a 0x1fa43f187eb05ca) (w 0x1401787ad0fae 0x4400780090002 0xda007c00d0006 0x1f843f4816b05ca))) (q (q (w 0x3c28387ad0fae 0x140018011001a 0x1214004c0090002 0x1e441168047001b) (w 0xc3ed800907a2 0x1fac04b8012801f 0x1dc43f0816b001e 0x1400187db0fae)) (q (w 0x5c36840118012 0x1f6c3f28013845e 0x14001801100c6 0x1dc06981048023) (w 0x1400180070d9a 0x8bc76386390082 0x54001816b03f2 0x22d446987311196)))))) (q (q (q (q (w 0x1f5c2ae85730b1e 0x1dc43f087db0022 0x3ba40044007800a 0xb2c2bb8ddc8023) (w 0x1940288011014a 0x24002809901ae 0x193c0bb4007800e 0x7ec11089750056)) (q (w 0x3ac41f5816302d6 0x1fac00581750fda 0x13743eb87db0006 0x2e00387e30fd2) (w 0xf6c5398c9703e5 0x3c006800a8023 0x8ac008835a8017 0x7d43f484dd0a66))) (q (q (w 0x25d43a883f70e1e 0x8bc75883eb143e 0x1f8c3f587e50eee 0x1a410d80f50fb6) (w 0x14001800b0266 0x42a005c0070012 0x4c001400f80fe 0x3c05d4011800a)) (q (w 0x1a407a80d70362 0xbc3f280110266 0x1c00580050012 0x3c4369400f8fb6) (w 0x2e408780ab045a 0x6c03087911886 0x443f2823d127e 0x15ac04c874f0012)))) (q (q (w 0x4c2008c003000a 0x4cc03480f5017a 0x1f6c00785070022 0x1c0058099001a) (w 0x1e00480050006 0x1a005c23d0011 0x373a006c0091cee 0x11dc04087eb1526)) (q (w 0x1f940038009000a 0x1e44001800d1b6a 0x9243f040058016 0x400187d7000a) (w 0x680070016 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  intro h15 h31 h39 h55 h59 h61 h79 h94 h95 h108 h112 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2573788 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4048,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1141,Z2027,(R (R Z2961 u123 123) u125 125)⟩,⟨(R (R Z351 u79 79) u103 103),Z1268,(R u112 (R u108 Z2266 108) 112),Z3327⟩,⟨Z628,Z1428,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3680⟩,⟨Z960,(R u39 Z1765 39),Z2753,Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4078,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1184,Z2077,Z2997⟩,⟨(R u1 Z421 1),Z1311,Z2320,Z3473⟩,⟨Z674,(R (R Z1469 u31 31) u61 61),Z2632,Z3741⟩,⟨(R u82 Z999 82),(R u98 Z1837 98),Z2794,Z3913⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4156,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1212,(R u34 Z2134 34),(R u108 Z3111 108)⟩,⟨Z472,Z1369,(R u112 Z2359 112),Z3539⟩,⟨Z814,Z1507,(R Z2671 u50 50),Z3805⟩,⟨(R Z1046 u17 17),(R (R Z1901 u97 97) u103 103),Z2872,(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨Z275,Z1235,(R Z2196 u59 59),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R Z560 u79 79),Z1402,(R u127 (R u112 Z2411 112) 127),Z3593⟩,⟨Z917,(R Z1631 u31 31),(R (R Z2721 u55 55) u61 61),Z3840⟩,⟨(R u18 Z1081 18),(R u98 Z1948 98),(R Z2910 u128 128),(R (R Z3975 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4059,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1155 u31 31) u55 55),Z2053,Z2966⟩,⟨Z363,Z1277,Z2276,Z3335⟩,⟨Z651,Z1433,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3688⟩,⟨(R Z964 u81 81),Z1792,Z2762,Z3884⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4120,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1188,Z2093,Z3004⟩,⟨Z429,(R u82 Z1328 82),(R Z2327 u125 125),Z3491⟩,⟨Z719,Z1490,Z2643,Z3765⟩,⟨(R u82 Z1010 82),(R u98 Z1841 98),(R Z2801 u114 114),Z3917⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4160,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1216,(R u98 Z2152 98),(R (R Z3119 u123 123) u128 128)⟩,⟨Z512,(R (R Z1389 u95 95) u123 123),(R u112 Z2367 112),Z3553⟩,⟨(R u112 Z818 112),Z1515,Z2680,Z3810⟩,⟨Z1057,(R u34 Z1910 34),(R Z2880 u55 55),Z3951⟩⟩,⟨⟨Z289,Z1245,(R u108 Z2205 108),(R u127 Z3260 127)⟩,⟨Z571,Z1407,(R u112 Z2463 112),Z3602⟩,⟨Z934,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2729,Z3854⟩,⟨Z1100,(R u39 Z1959 39),Z2921,(R (R Z3979 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4064,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1167,(R u112 Z2057 112),Z2975⟩,⟨Z400,(R Z1285 u81 81),(R Z2300 u61 61),Z3349⟩,⟨Z663,Z1441,Z2604,Z3721⟩,⟨(R u18 Z971 18),Z1799,(R Z2779 u50 50),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z158,Z4128,Z158,Z158⟩,Z1192,Z2106,(R Z3016 u114 114)⟩,⟨(R u65 Z443 65),Z1341,Z2337,Z3498⟩,⟨(R Z723 u94 94),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2647,Z3787⟩,⟨Z1023,(R u39 Z1866 39),(R u127 Z2834 127),Z3924⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4164,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1223,(R u98 Z2160 98),(R Z3198 u61 61)⟩,⟨Z522,(R (R Z1393 u95 95) u123 123),(R u112 Z2371 112),Z3572⟩,⟨(R u112 Z822 112),Z1525,Z2691,Z3826⟩,⟨Z1064,(R u34 Z1922 34),Z2889,Z3959⟩⟩,⟨⟨Z306,Z1254,(R u108 Z2252 108),(R u63 Z3268 63)⟩,⟨(R u108 Z598 108),Z1413,(R u112 Z2470 112),Z3616⟩,⟨(R Z940 u17 17),(R u98 Z1736 98),Z2739,Z3861⟩,⟨(R u82 Z1114 82),(R (R u39 Z1982 39) u55 55),(R (R Z2934 u59 59) u61 61),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4074,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1179 u95 95),Z2067,(R Z2991 u50 50)⟩,⟨Z404,(R u18 Z1293 18),Z2309,Z3433⟩,⟨(R Z667 u79 79),Z1452,(R (R Z2619 u55 55) u59 59),Z3735⟩,⟨(R u18 Z983 18),(R u98 Z1826 98),Z2787,Z3903⟩⟩,⟨⟨⟨Z185,Z4132,Z185,Z185⟩,Z1200,(R Z2115 u97 97),(R (R Z3092 u44 44) u59 59)⟩,⟨(R u65 Z450 65),(R (R Z1363 u31 31) u59 59),(R Z2355 u48 48),Z3524⟩,⟨Z791,Z1502,Z2655,Z3794⟩,⟨Z1037,Z1887,(R u127 Z2847 127),Z3936⟩⟩,⟨⟨(R u65 Z239 65),Z1227,Z2185,Z3220⟩,⟨Z546,Z1398,Z2382,Z3578⟩,⟨(R u82 Z906 82),Z1623,(R Z2697 u114 114),Z3832⟩,⟨(R Z1072 u81 81),(R u98 Z1938 98),Z2901,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨Z329,Z1262,(R u108 Z2257 108),Z3317⟩,⟨Z612,Z1424,(R (R u112 Z2485 112) u128 128),Z3632⟩,⟨Z950,(R u39 Z1751 39),Z2749,Z3868⟩,⟨Z1129,(R u39 Z2014 39),Z2948,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4049,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1151 u31 31) u55 55),Z2030,(R Z2963 u125 125)⟩,⟨(R (R Z352 u79 79) u103 103),Z1271,(R u112 (R u108 Z2267 108) 112),Z3328⟩,⟨Z637,Z1429,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3683⟩,⟨Z961,Z1766,Z2755,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4114,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1185,Z2080,Z2998⟩,⟨(R u1 Z423 1),(R u82 Z1316 82),(R Z2323 u125 125),Z3475⟩,⟨Z675,(R (R Z1470 u31 31) u61 61),Z2633,Z3742⟩,⟨(R u82 Z1000 82),(R u98 Z1838 98),Z2795,Z3914⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4157,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1213,(R u108 (R u98 Z2145 98) 108),Z3112⟩,⟨Z486,Z1370,Z2361,Z3540⟩,⟨Z815,Z1509,(R Z2673 u50 50),Z3806⟩,⟨(R Z1048 u17 17),(R (R Z1904 u97 97) u103 103),Z2875,Z3944⟩⟩,⟨⟨Z276,Z1236,(R u108 Z2197 108),(R (R Z3229 u94 94) u128 128)⟩,⟨(R Z561 u79 79),Z1403,(R u127 (R u112 Z2414 112) 127),Z3594⟩,⟨Z922,Z1649,(R (R Z2722 u55 55) u61 61),Z3847⟩,⟨(R u18 Z1083 18),(R u98 Z1949 98),(R Z2911 u128 128),(R (R Z3976 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4060,Z88,Z88⟩,Z1156,(R u112 Z2054 112),Z2969⟩,⟨Z377,Z1280,Z2283,Z3337⟩,⟨Z652,Z1437,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3716⟩,⟨(R Z965 u81 81),(R (R Z1793 u97 97) u103 103),Z2767,Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4122,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1189,Z2096,Z3010⟩,⟨(R u65 Z437 65),(R u82 Z1329 82),(R Z2328 u125 125),Z3493⟩,⟨(R Z720 u94 94),(R (R Z1494 u94 94) u95 95),(R Z2644 u123 123),Z3773⟩,⟨(R u82 Z1011 82),Z1852,(R Z2802 u114 114),Z3918⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4161,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1217,(R u108 (R u98 Z2154 98) 108),Z3177⟩,⟨Z515,(R (R Z1390 u95 95) u123 123),(R u112 Z2368 112),Z3559⟩,⟨(R u112 Z819 112),Z1516,Z2681,Z3813⟩,⟨Z1058,(R u34 Z1911 34),(R Z2881 u55 55),Z3955⟩⟩,⟨⟨(R Z296 u66 66),Z1247,Z2211,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R Z588 u44 44),Z1410,(R u112 Z2465 112),Z3613⟩,⟨Z935,(R (R Z1657 u95 95) u128 128),Z2730,Z3858⟩,⟨(R u82 Z1103 82),(R u39 Z1969 39),Z2922,(R (R Z3980 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4068,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1168,(R Z2060 u103 103),Z2977⟩,⟨Z401,(R Z1286 u81 81),(R Z2302 u61 61),Z3397⟩,⟨Z664,Z1444,Z2610,Z3722⟩,⟨(R u18 Z972 18),(R u34 Z1800 34),Z2781,Z3900⟩⟩,⟨⟨⟨Z159,Z4129,Z159,Z159⟩,Z1196,Z2109,(R Z3017 u114 114)⟩,⟨(R u65 Z446 65),Z1343,Z2339,Z3506⟩,⟨Z777,(R (R Z1498 u94 94) u125 125),Z2652,Z3789⟩,⟨Z1025,(R u39 Z1867 39),(R u127 Z2837 127),Z3925⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4165,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1224,(R u98 Z2161 98),(R Z3199 u61 61)⟩,⟨Z528,Z1394,Z2374,Z3574⟩,⟨(R u112 Z823 112),Z1606,Z2692,Z3828⟩,⟨Z1065,(R u98 Z1932 98),Z2892,Z3960⟩⟩,⟨⟨(R u39 Z310 39),(R Z1256 u17 17),(R u112 (R u108 Z2254 108) 112),(R u63 Z3269 63)⟩,⟨(R u108 Z606 108),Z1414,(R u112 (R u108 Z2472 108) 112),Z3617⟩,⟨(R Z941 u17 17),(R u98 Z1739 98),Z2742,Z3862⟩,⟨(R u82 Z1115 82),(R (R u39 Z1983 39) u55 55),(R (R Z2935 u59 59) u61 61),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4075,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1180 u95 95),Z2070,Z2992⟩,⟨Z405,(R u18 Z1297 18),Z2311,Z3437⟩,⟨(R Z668 u79 79),Z1453,(R (R Z2620 u55 55) u59 59),Z3737⟩,⟨(R u18 Z985 18),(R u108 (R u98 Z1827 98) 108),Z2788,Z3907⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4153,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1202,Z2117,(R Z3093 u59 59)⟩,⟨(R u65 Z452 65),(R (R Z1364 u31 31) u59 59),(R u112 Z2356 112),Z3531⟩,⟨Z794,Z1503,Z2656,Z3800⟩,⟨Z1038,Z1888,(R u127 Z2850 127),Z3937⟩⟩,⟨⟨Z249,Z1228,(R (R Z2191 u44 44) u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨Z548,Z1399,(R u63 Z2394 63),Z3579⟩,⟨(R u82 Z907 82),(R Z1628 u31 31),(R Z2699 u114 114),Z3833⟩,⟨(R Z1074 u81 81),(R u98 Z1942 98),(R Z2906 u128 128),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨Z332,Z1264,(R u108 Z2259 108),Z3318⟩,⟨Z618,Z1425,Z2488,Z3635⟩,⟨Z951,(R u39 Z1752 39),(R Z2750 u125 125),Z3873⟩,⟨Z1130,(R u39 Z2015 39),Z2958,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4050,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1153 u31 31) u55 55),(R u112 Z2051 112),(R (R Z2964 u123 123) u125 125)⟩,⟨Z357,Z1273,(R u112 (R u108 Z2268 108) 112),Z3331⟩,⟨Z638,Z1430,Z2525,Z3684⟩,⟨Z962,Z1780,Z2756,Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4118,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1186,Z2083,Z3001⟩,⟨(R u1 Z424 1),(R u82 Z1322 82),(R Z2325 u125 125),Z3488⟩,⟨Z701,(R (R Z1471 u31 31) u61 61),(R Z2641 u123 123),Z3756⟩,⟨(R u82 Z1007 82),(R u108 (R u98 Z1839 98) 108),Z2799,Z3915⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4158,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1214,(R u98 Z2148 98),(R u108 Z3113 108)⟩,⟨Z497,Z1381,Z2363,Z3542⟩,⟨(R u112 Z816 112),Z1510,Z2678,Z3808⟩,⟨Z1051,Z1905,Z2876,Z3945⟩⟩,⟨⟨Z287,Z1239,(R u108 Z2198 108),(R u63 Z3235 63)⟩,⟨(R Z563 u79 79),Z1404,(R u127 Z2420 127),Z3595⟩,⟨Z924,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2724 u55 55) u61 61),Z3848⟩,⟨(R u18 Z1089 18),(R u98 Z1950 98),Z2912,(R (R Z3977 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4061,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1159,(R u112 Z2055 112),Z2971⟩,⟨Z378,(R Z1282 u81 81),(R Z2297 u61 61),Z3339⟩,⟨Z653,Z1438,Z2594,Z3718⟩,⟨(R Z966 u81 81),(R (R Z1794 u97 97) u103 103),Z2768,Z3886⟩⟩,⟨⟨⟨Z139,Z4123,Z139,Z139⟩,Z1190,Z2102,(R Z3013 u114 114)⟩,⟨(R u65 Z440 65),(R u82 Z1334 82),Z2329,Z3495⟩,⟨(R Z721 u94 94),(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2645 u123 123),Z3774⟩,⟨(R u82 Z1012 82),(R u39 Z1854 39),(R Z2804 u114 114),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4162,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1218,(R u108 (R u98 Z2157 98) 108),Z3194⟩,⟨Z516,(R Z1391 u123 123),(R u112 Z2369 112),Z3560⟩,⟨Z820,Z1519,Z2682,Z3817⟩,⟨Z1059,(R u34 Z1916 34),(R Z2883 u55 55),Z3956⟩⟩,⟨⟨(R Z298 u66 66),Z1248,(R Z2222 u123 123),(R u63 Z3265 63)⟩,⟨(R Z590 u44 44),Z1411,(R u112 (R u108 Z2466 108) 112),Z3614⟩,⟨Z936,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2733,Z3859⟩,⟨(R u82 Z1108 82),(R u39 Z1971 39),Z2932,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4069,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1176 u95 95),Z2064,Z2978⟩,⟨Z402,Z1288,Z2303,Z3403⟩,⟨(R Z665 u79 79),Z1446,(R (R Z2615 u55 55) u59 59),Z3724⟩,⟨(R u18 Z974 18),(R u34 Z1802 34),Z2782,Z3901⟩⟩,⟨⟨⟨Z172,Z4130,Z172,Z172⟩,Z1197,(R Z2112 u97 97),Z3071⟩,⟨(R u65 Z447 65),Z1344,Z2348,Z3517⟩,⟨Z788,(R (R Z1499 u95 95) u125 125),Z2653,Z3791⟩,⟨Z1027,(R u39 Z1868 39),(R u127 Z2841 127),Z3930⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4166,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1225,(R u98 Z2163 98),(R Z3200 u61 61)⟩,⟨Z532,Z1395,Z2375,Z3575⟩,⟨(R Z824 u79 79),Z1617,Z2693,Z3829⟩,⟨Z1069,(R u98 Z1936 98),Z2897,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R u39 Z316 39),(R Z1259 u17 17),(R u112 (R u108 Z2255 108) 112),(R u63 Z3271 63)⟩,⟨(R u108 Z607 108),Z1421,(R u112 (R u108 Z2474 108) 112),Z3619⟩,⟨Z948,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2747 u125 125),Z3864⟩,⟨(R u82 Z1121 82),(R (R u39 Z1984 39) u55 55),(R (R Z2938 u59 59) u61 61),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4076,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1181 u95 95),Z2074,Z2994⟩,⟨Z406,(R u18 Z1299 18),Z2313,Z3469⟩,⟨(R Z670 u79 79),Z1455,Z2624,Z3738⟩,⟨(R u82 Z997 82),(R u98 Z1828 98),Z2789,Z3908⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4154,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1210,(R u34 Z2122 34),(R (R Z3094 u44 44) u59 59)⟩,⟨Z460,(R (R Z1366 u31 31) u59 59),(R u112 Z2357 112),Z3536⟩,⟨(R (R Z799 u15 15) u48 48),Z1504,Z2664,Z3801⟩,⟨Z1039,Z1898,(R Z2855 u103 103),Z3938⟩⟩,⟨⟨Z261,Z1230,(R (R Z2193 u44 44) u59 59),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z554,Z1400,(R u63 (R u39 Z2396 39) 63),Z3589⟩,⟨(R u82 Z910 82),(R Z1629 u31 31),Z2700,Z3835⟩,⟨Z1076,(R u98 Z1943 98),(R Z2907 u128 128),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1265,(R u112 (R u108 Z2261 108) 112),Z3324⟩,⟨Z624,Z1426,Z2499,Z3639⟩,⟨Z952,(R u39 Z1763 39),(R Z2751 u125 125),Z3874⟩,⟨Z1132,(R u39 Z2017 39),(R (R Z2959 u123 123) u125 125),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4055,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1154 u31 31) u55 55),(R u112 Z2052 112),Z2965⟩,⟨Z362,Z1274,(R u108 Z2273 108),Z3333⟩,⟨Z650,Z1432,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3686⟩,⟨Z963,Z1782,Z2757,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4119,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1187,Z2091,Z3003⟩,⟨(R u1 Z426 1),(R u82 Z1323 82),(R Z2326 u125 125),Z3489⟩,⟨(R Z718 u94 94),(R (R Z1473 u31 31) u61 61),(R Z2642 u123 123),Z3763⟩,⟨(R u82 Z1009 82),(R u108 (R u98 Z1840 98) 108),(R Z2800 u114 114),Z3916⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4159,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1215,(R u98 Z2151 98),(R u108 Z3117 108)⟩,⟨(R Z509 u66 66),(R Z1388 u95 95),Z2365,Z3543⟩,⟨Z817,Z1513,Z2679,Z3809⟩,⟨Z1053,(R u34 Z1906 34),Z2877,Z3946⟩⟩,⟨⟨Z288,Z1242,(R u108 Z2200 108),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z565,Z1406,(R u112 (R u108 Z2462 108) 112),Z3596⟩,⟨Z926,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2726 u55 55) u61 61),Z3849⟩,⟨(R u18 Z1094 18),Z1955,Z2920,(R (R Z3978 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4063,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1162,Z2056,Z2972⟩,⟨Z391,(R Z1283 u81 81),(R Z2299 u61 61),Z3341⟩,⟨Z654,Z1439,Z2598,Z3719⟩,⟨(R Z967 u81 81),(R (R Z1795 u97 97) u103 103),(R Z2778 u50 50),Z3896⟩⟩,⟨⟨⟨Z146,Z4127,Z146,Z146⟩,Z1191,Z2103,(R Z3015 u114 114)⟩,⟨(R u65 Z441 65),(R Z1337 u94 94),Z2335,Z3496⟩,⟨(R Z722 u94 94),(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2646 u123 123),Z3784⟩,⟨Z1021,(R u39 Z1855 39),(R Z2805 u114 114),Z3923⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4163,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1222,(R u108 (R u98 Z2158 98) 108),Z3195⟩,⟨Z521,(R (R Z1392 u95 95) u123 123),(R u112 Z2370 112),Z3564⟩,⟨(R u112 Z821 112),Z1520,Z2683,Z3823⟩,⟨Z1063,(R u34 Z1917 34),(R Z2884 u55 55),Z3957⟩⟩,⟨⟨Z300,Z1251,(R u112 (R u108 Z2250 108) 112),(R u63 Z3266 63)⟩,⟨(R u108 Z595 108),Z1412,(R u112 (R u108 Z2468 108) 112),Z3615⟩,⟨Z937,(R u98 Z1735 98),Z2736,Z3860⟩,⟨(R u82 Z1109 82),(R (R u39 Z1979 39) u55 55),(R (R Z2933 u59 59) u61 61),Z4029⟩⟩⟩,⟨⟨⟨⟨Z113,Z4073,Z113,Z113⟩,(R Z1177 u95 95),Z2065,(R Z2989 u50 50)⟩,⟨Z403,(R u18 Z1290 18),Z2307,Z3432⟩,⟨(R Z666 u79 79),Z1447,(R (R Z2616 u55 55) u59 59),Z3733⟩,⟨(R u18 Z981 18),(R u34 Z1811 34),Z2783,Z3902⟩⟩,⟨⟨⟨Z184,Z4131,Z184,Z184⟩,Z1199,(R Z2114 u97 97),Z3086⟩,⟨(R u65 Z449 65),Z1355,Z2349,Z3521⟩,⟨Z789,Z1501,Z2654,Z3792⟩,⟨Z1032,Z1886,(R u127 Z2843 127),Z3935⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4167,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1226,Z2170,(R Z3201 u61 61)⟩,⟨Z541,Z1397,Z2380,Z3577⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1618,(R Z2696 u114 114),Z3830⟩,⟨(R Z1070 u81 81),(R u98 Z1937 98),Z2898,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u39 Z319 39),(R Z1260 u17 17),(R u112 (R u108 Z2256 108) 112),(R u63 Z3273 63)⟩,⟨(R u108 Z611 108),Z1423,(R u112 Z2476 112),Z3620⟩,⟨Z949,Z1746,(R Z2748 u125 125),Z3866⟩,⟨(R Z1126 u94 94),Z2011,Z2947,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4077,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,Z2076,Z2995⟩,⟨(R u1 Z420 1),(R u18 Z1303 18),Z2315,Z3471⟩,⟨Z671,Z1464,Z2630,Z3739⟩,⟨(R u82 Z998 82),(R u108 (R u98 Z1836 98) 108),Z2793,Z3912⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4155,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1211,(R u34 Z2125 34),(R (R Z3096 u44 44) u59 59)⟩,⟨Z471,(R (R Z1367 u31 31) u59 59),(R u112 Z2358 112),Z3538⟩,⟨(R (R Z800 u15 15) u48 48),Z1506,Z2665,Z3803⟩,⟨Z1043,(R (R Z1900 u97 97) u103 103),Z2859,Z3939⟩⟩,⟨⟨Z262,Z1231,(R (R Z2195 u44 44) u59 59),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z558,Z1401,(R u63 (R u39 Z2399 39) 63),Z3591⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1630 u31 31),Z2710,Z3837⟩,⟨(R u18 Z1077 18),(R u98 Z1944 98),(R Z2909 u128 128),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1267,(R u112 (R u108 Z2262 108) 112),Z3325⟩,⟨Z627,Z1427,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3641⟩,⟨Z953,(R u39 Z1764 39),(R Z2752 u125 125),Z3875⟩,⟨Z1135,(R u39 Z2021 39),(R (R Z2960 u123 123) u125 125),Z4046⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
