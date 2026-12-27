import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 9150449853405299277976) (lf 106993846205060452603936802) (lf 3375481)) (node (lf 954862087250813074) (lf 6107537483) (lf 68727060930637) (lf 15033172014)) (node (lf 53328528777241) (lf 8929206032956583854226) (lf 9298276040563618513076) (lf 53328528777241)) (node (lf 3288719399) (lf 1558296054712647706) (lf 3244351) (lf 3288719399))) (node (node (lf 11208417415) (lf 1432179869500162078) (lf 1612345848116297766) (lf 9663922192)) (node (lf 48929945346057) (lf 14832738507) (lf 9298226494919463764140) (lf 136354475212896)) (node (lf 811043) (lf 1761367) (lf 136905573990584) (lf 811043)) (node (lf 132504104607889) (lf 53332555816989) (lf 3391829) (lf 132504104607889))) (node (node (lf 15944059559947) (lf 1859779) (lf 66527500754985) (lf 10469228572)) (node (lf 10537361555) (lf 6510223377) (lf 1085498367919587536) (lf 10537361555)) (node (lf 127005875298439) (lf 999917328870719638) (lf 3162371) (lf 127005875298439)) (node (lf 1098979476296319124) (lf 139103322218701) (lf 3473761) (lf 1098979476296319124))) (node (node (lf 82209907429036952849072136) (lf 127008023044231) (lf 1630362445917470762) (lf 16107044894)) (node (lf 990879889489084556) (lf 50033618231379) (lf 134156727894194) (lf 990879889489084556)) (node (lf 10994466657705893576714) (lf 136904298930391) (lf 3408159) (lf 10994466657705893576714)) (node (lf 66524279021593) (lf 1585320401054597152) (lf 3309933) (lf 66524279021593)))) (node (node (node (lf 1597575) (lf 1392794) (lf 8634112179769926238370) (lf 3473785)) (node (lf 47830836387863) (lf 7181393995) (lf 139104396091627) (lf 15704342574)) (node (lf 53330676293657) (lf 7852433491) (lf 2039929) (lf 53330676293657)) (node (lf 62125695688745) (lf 122610379350171) (lf 3195205) (lf 62125695688745))) (node (node (lf 22541666230281) (lf 106115221553312) (lf 131407277777063) (lf 13087408144)) (node (lf 84628054252200188107194376) (lf 15906611405) (lf 16040943847) (lf 84628054252200188107194376)) (node (lf 1859747) (lf 1540278906820018198) (lf 68726792364093) (lf 1859747)) (node (lf 12282405043) (lf 68725987057741) (lf 3473751) (lf 12282405043))) (node (node (lf 95118293082253) (lf 1745097) (lf 132506789404841) (lf 376862)) (node (lf 14698111115) (lf 62128917192777) (lf 1085498367650955440) (lf 14698111115)) (node (lf 3288670247) (lf 66526963769431) (lf 3449251) (lf 3288670247)) (node (lf 101717107957927) (lf 139103053652125) (lf 3309923) (lf 101717107957927))) (node (node (lf 7674638256168252850316) (lf 5436416071) (lf 131407546245291) (lf 376867)) (node (lf 2080595991) (lf 63228026216531) (lf 68727597867123) (lf 2080595991)) (node (lf 1053936882281627786) (lf 123709622493337) (lf 3178789) (lf 1053936882281627786)) (node (lf 106115288719513) (lf 123710025113761) (lf 3441009) (lf 106115288719513)))) (node (node (node (lf 1335443) (lf 68723570745373) (lf 860261) (lf 3219847)) (node (lf 100615582834823) (lf 129207314768011) (lf 139104127639725) (lf 16912449582)) (node (lf 123708011454621) (lf 14832804051) (lf 1693419988130136120) (lf 123708011454621)) (node (lf 62126769446929) (lf 122610245001371) (lf 3211591) (lf 62126769446929))) (node (node (lf 5033287691) (lf 106115221553312) (lf 1044962122311188646) (lf 10200924184)) (node (lf 7969822190145161576596) (lf 183623811153934) (lf 62129454063665) (lf 7969822190145161576596)) (node (lf 1482925) (lf 122610110881943) (lf 1711436585126035516) (lf 1482925)) (node (lf 16308953267) (lf 123709890978005) (lf 3391835) (lf 16308953267))) (node (node (lf 2080514063) (lf 1630279) (lf 136904835670185) (lf 1597470)) (node (lf 51131384569883) (lf 123709085556881) (lf 1666395641519816786) (lf 51131384569883)) (node (lf 11879653543) (lf 66526963769429) (lf 3490059) (lf 11879653543)) (node (lf 828762948696850582) (lf 15101321435) (lf 3506535) (lf 828762948696850582))) (node (node (lf 12013723795) (lf 14564270279) (lf 131407411765419) (lf 16107462768)) (node (lf 18144022470673) (lf 120410953392339) (lf 68727597867061) (lf 18144022470673)) (node (lf 7315365933) (lf 136903761928345) (lf 3309861) (lf 7315365933)) (node (lf 136901614297241) (lf 123709622460577) (lf 3539313) (lf 136901614297241)))) (node (node (node (lf 1543626759) (lf 532511) (lf 1941733) (lf 3441021)) (node (lf 819738705199775878) (lf 5167996941) (lf 132507057627309) (lf 16107724912)) (node (lf 123708011454609) (lf 16443449557) (lf 136905641107641) (lf 123708011454609)) (node (lf 132503030833297) (lf 990912328639266970) (lf 3408207) (lf 132503030833297))) (node (node (lf 11476770955) (lf 811075) (lf 66528037642343) (lf 119856968712216)) (node (lf 1269787) (lf 7583965261) (lf 1657386792259289136) (lf 1269787)) (node (lf 88858040197222780681601030) (lf 122609976533143) (lf 16980541660) (lf 88858040197222780681601030)) (node (lf 12416622771) (lf 139103053766861) (lf 3318163) (lf 12416622771))) (node (node (lf 1187857) (lf 5839052807) (lf 9150634525732254580904) (lf 827422)) (node (lf 121506840682651) (lf 132506252353681) (lf 134706483716275) (lf 121506840682651)) (node (lf 12416589993) (lf 66526426767385) (lf 3522833) (lf 12416589993)) (node (lf 100617260679318) (lf 1843297) (lf 3457387) (lf 100617260679318))) (node (node (lf 14161436819) (lf 15638143177) (lf 1062978719843958954) (lf 548910)) (node (lf 53328528793625) (lf 133605092909203) (lf 139104664576181) (lf 53328528793625)) (node (lf 11879686285) (lf 9150593986187843141784) (lf 3309867) (lf 11879686285)) (node (lf 106115288604825) (lf 1013431976446263456) (lf 3473779) (lf 106115288604825))))) (node (node (node (node (lf 1138823) (lf 12013887643) (lf 106994141352965631956762658) (lf 3408249)) (node (lf 954862087519248530) (lf 7181279307) (lf 68727060930605) (lf 827438)) (node (lf 53328528777233) (lf 1744981) (lf 9150688575524852891828) (lf 53328528777233)) (node (lf 3288719375) (lf 1558296054712582170) (lf 3350935) (lf 3288719375))) (node (node (lf 13355901063) (lf 1581121) (lf 1612345848116068390) (lf 10939924496)) (node (lf 48932092846089) (lf 15906480331) (lf 9298240007367613317292) (lf 16644874360)) (node (lf 1368227) (lf 1540279456911474758) (lf 136904768684216) (lf 1368227)) (node (lf 1080961228892078224) (lf 68725718605901) (lf 3359063) (lf 1080961228892078224))) (node (node (lf 24740957921293) (lf 11953940565911115726914) (lf 66528037642313) (lf 10469359644)) (node (lf 10537361547) (lf 7583965201) (lf 1085498367919587504) (lf 10537361547)) (node (lf 819747502366670982) (lf 1777753) (lf 3187075) (lf 819747502366670982)) (node (lf 1499191) (lf 123709890863261) (lf 3490145) (lf 1499191))) (node (node (lf 82209907429036952849055752) (lf 963880284776317062) (lf 1630362445917274154) (lf 16241279006)) (node (lf 990878240020267148) (lf 63227757764691) (lf 134156727763122) (lf 990878240020267148)) (node (lf 11611234443) (lf 136903762043081) (lf 3440927) (lf 11611234443)) (node (lf 106115288719541) (lf 123710025212113) (lf 3285391) (lf 106115288719541)))) (node (node (node (lf 1204363) (lf 11946770586) (lf 8929260084949279064226) (lf 3506553)) (node (lf 47830836371475) (lf 6107521035) (lf 132507057873101) (lf 16107044910)) (node (lf 106113677893785) (lf 6241853525) (lf 66528306077785) (lf 106113677893785)) (node (lf 62126769446959) (lf 121510733439131) (lf 3227973) (lf 62126769446959))) (node (node (lf 40133852274697) (lf 12953518256) (lf 131407143526567) (lf 123154966773776)) (node (lf 88520954929301) (lf 15906480269) (lf 131957436268774) (lf 88520954929301)) (node (lf 10773348927599370633250) (lf 122610110882003) (lf 1711436585663037532) (lf 10773348927599370633250)) (node (lf 133602945179827) (lf 68725987057693) (lf 3490135) (lf 133602945179827))) (node (node (lf 918820095555379338) (lf 1745101) (lf 136904835915977) (lf 12214255646)) (node (lf 981870491076804746) (lf 62127843385361) (lf 1085497268139327664) (lf 981870491076804746)) (node (lf 3825606697) (lf 53332287348761) (lf 3482023) (lf 3825606697)) (node (lf 101717107957911) (lf 8265136760400524181660) (lf 3342691) (lf 101717107957911))) (node (node (lf 7674638256168252833928) (lf 4899528713) (lf 130307900334251) (lf 1335342)) (node (lf 2080595983) (lf 50033618214931) (lf 66528306159701) (lf 2080595983)) (node (lf 1417261) (lf 136903762026649) (lf 3195173) (lf 1417261)) (node (lf 136902151184567) (lf 123709890961617) (lf 3457393) (lf 136902151184567)))) (node (node (node (lf 1597587) (lf 11658630518499183001628) (lf 893029) (lf 3375485)) (node (lf 118209782161559) (lf 981896882577490058) (lf 130307900154029) (lf 123158187999296)) (node (lf 106113677861009) (lf 16443416787) (lf 1693419987324829752) (lf 106113677861009)) (node (lf 91880723694654925561987088) (lf 999920078253867210) (lf 3162443) (lf 91880723694654925561987088))) (node (node (lf 5033517067) (lf 581699) (lf 1071984270166769830) (lf 105563317338136)) (node (lf 7969822186296669536392) (lf 183623811121166) (lf 1657386792527921232) (lf 7969822186296669536392)) (node (lf 1876141) (lf 119311441649815) (lf 139104664527069) (lf 1876141)) (node (lf 8929043885775664726162) (lf 123709890977997) (lf 3440987) (lf 8929043885775664726162))) (node (node (lf 3154255887) (lf 5839069255) (lf 9150666052579048063176) (lf 14362001438)) (node (lf 51131384602653) (lf 132505178579089) (lf 1666395641519816754) (lf 51131384602653)) (node (lf 12416524455) (lf 66526426865689) (lf 3326221) (lf 12416524455)) (node (lf 101167352135846) (lf 15101321431) (lf 3359083) (lf 101167352135846))) (node (node (lf 14161207443) (lf 15638012103) (lf 1071986469458690250) (lf 16644333688)) (node (lf 53328528793629) (lf 133605092925651) (lf 139104933028083) (lf 53328528793629)) (node (lf 11879686315) (lf 8265118743802991411352) (lf 3326245) (lf 11879686315)) (node (lf 106115288703129) (lf 1013431976714764496) (lf 3359091) (lf 106115288703129)))) (node (node (node (lf 2617434119) (lf 450607) (lf 2007269) (lf 3473789)) (node (lf 963853893275631750) (lf 6241787981) (lf 139104127393965) (lf 16644595832)) (node (lf 1008894837687255184) (lf 16443482325) (lf 136904835801273) (lf 1008894837687255184)) (node (lf 106114751733905) (lf 999919527894007962) (lf 3440975) (lf 106114751733905))) (node (node (lf 11476885643) (lf 1630403) (lf 62129454243913) (lf 123155503644696)) (node (lf 17044376608787) (lf 6510223433) (lf 132507192107217) (lf 17044376608787)) (node (lf 100616656707719) (lf 999917878962176198) (lf 16980476124) (lf 100616656707719)) (node (lf 12148170901) (lf 139103053766813) (lf 3375457) (lf 12148170901))) (node (node (lf 26940249612303) (lf 6912794631) (lf 9150666052578913616040) (lf 1875998)) (node (lf 121506572230805) (lf 1008921229187940496) (lf 134706483585203) (lf 121506572230805)) (node (lf 15637815465) (lf 123709622509781) (lf 3473689) (lf 15637815465)) (node (lf 1515577) (lf 1585320401323098192) (lf 3506539) (lf 1515577))) (node (node (lf 15944596496403) (lf 15638012041) (lf 1071985919098699946) (lf 1597486)) (node (lf 53328528793617) (lf 133605361344659) (lf 134706483601589) (lf 53328528793617)) (node (lf 15906250925) (lf 9150593986187708924056) (lf 3211569) (lf 15906250925)) (node (lf 136902151184553) (lf 1013430876934635680) (lf 3506547) (lf 136902151184553))))) (node (node (node (node (lf 1204359) (lf 1458346) (lf 106994141370980030466244642) (lf 3424633)) (node (lf 1237015) (lf 58829979623499) (lf 110016382146554406048989228) (lf 1876014)) (node (lf 53330676293661) (lf 5973385299) (lf 9298262528114529304756) (lf 53330676293661)) (node (lf 3154436111) (lf 1558295504352788506) (lf 3547567) (lf 3154436111))) (node (node (lf 13356032135) (lf 4362543153) (lf 1612345298024710182) (lf 9664053264)) (node (lf 84628054252200188107210772) (lf 14832771277) (lf 16175194347) (lf 84628054252200188107210772)) (node (lf 1400995) (lf 1540279456911474710) (lf 2072701) (lf 1400995)) (node (lf 1466419) (lf 68725718605853) (lf 3408215) (lf 1466419))) (node (node (lf 42333143965709) (lf 1745091) (lf 66528037642281) (lf 286750)) (node (lf 14698127515) (lf 62128917192781) (lf 8892402629997261095088) (lf 14698127515)) (node (lf 1035920284480454790) (lf 53332287348821) (lf 3293443) (lf 1035920284480454790)) (node (lf 3825655859) (lf 139103322218653) (lf 3514795) (lf 3825655859))) (node (node (lf 114910844559501) (lf 1035937878814244998) (lf 1630361895557480490) (lf 16643981342)) (node (lf 990879889489035404) (lf 63228026200147) (lf 133605831098546) (lf 990879889489035404)) (node (lf 15772000427) (lf 136903762043033) (lf 3473695) (lf 15772000427)) (node (lf 136901614297269) (lf 123710025212065) (lf 3375473) (lf 136901614297269)))) (node (node (node (lf 1335435) (lf 68723839311901) (lf 8929278099347788546210) (lf 3539321)) (node (lf 47830836371463) (lf 99740291233316286277107722) (lf 132507057873069) (lf 16241279022)) (node (lf 106113677893777) (lf 102762974726248130400632852) (lf 1693419988130267224) (lf 106113677893777)) (node (lf 62125695688721) (lf 121510733373595) (lf 3293509) (lf 62125695688721))) (node (node (lf 756688309946753158) (lf 12953518240) (lf 1071984270166999238) (lf 10200793112)) (node (lf 119307817394327) (lf 5436432455) (lf 1974385) (lf 119307817394327)) (node (lf 1417385) (lf 119311441748167) (lf 1711436585663037500) (lf 1417385)) (node (lf 16308936883) (lf 68725718556701) (lf 3539287) (lf 16308936883))) (node (node (lf 1171471) (lf 1876173) (lf 136904835915945) (lf 12885426206)) (node (lf 1286173) (lf 62128917192721) (lf 1990771) (lf 1286173)) (node (lf 7046832169) (lf 66526426882121) (lf 3547567) (lf 7046832169)) (node (lf 101717107859607) (lf 9298154428528259072156) (lf 3359079) (lf 101717107859607))) (node (node (lf 10403094675) (lf 5973352521) (lf 130307900137643) (lf 1597603)) (node (lf 10551681742394114621454) (lf 63227757748243) (lf 66528306159669) (lf 10551681742394114621454)) (node (lf 4094042157) (lf 136904298930377) (lf 3227941) (lf 4094042157)) (node (lf 101717107875993) (lf 123709890961569) (lf 3482023) (lf 101717107875993)))) (node (node (node (lf 873787397950750854) (lf 532535) (lf 1876195) (lf 3391869)) (node (lf 118209782145171) (lf 1053954476615417994) (lf 139104396091597) (lf 15033983072)) (node (lf 123705863905425) (lf 14295916693) (lf 136905641238745) (lf 123705863905425)) (node (lf 106114751766673) (lf 999920078253867162) (lf 3457357) (lf 106114751766673))) (node (node (lf 80396297311661228071944203) (lf 614467) (lf 1071983720075411622) (lf 13087473688)) (node (lf 7969822190145161576584) (lf 1712209) (lf 1657386792527921200) (lf 7969822190145161576584)) (node (lf 1026919682631073954) (lf 122609976631495) (lf 139104597410012) (lf 1026919682631073954)) (node (lf 1482805) (lf 139103322218715) (lf 3473755) (lf 1482805))) (node (node (lf 2080497675) (lf 6912811079) (lf 9150666052579048063144) (lf 14630469662)) (node (lf 51131384569877) (lf 132506252353737) (lf 1666395641519685682) (lf 51131384569877)) (node (lf 11342766217) (lf 66526963769417) (lf 3457297) (lf 11342766217)) (node (lf 101167352135830) (lf 14967070935) (lf 3391851) (lf 101167352135830))) (node (node (lf 12013756563) (lf 14564335817) (lf 1071986469458690218) (lf 12214255662)) (node (lf 18144022437905) (lf 133605361361107) (lf 136905641320629) (lf 18144022437905)) (node (lf 11611234445) (lf 9150593986187843240088) (lf 3309863) (lf 11611234445)) (node (lf 136902151184565) (lf 1013431976714764448) (lf 3391859) (lf 136902151184565)))) (node (node (node (lf 10134560903) (lf 450591) (lf 1892455) (lf 3383707)) (node (lf 1253401) (lf 100344827939109294114947084) (lf 9298240007368016167116) (lf 123159664394326)) (node (lf 352291) (lf 14832803989) (lf 136905574121688) (lf 352291)) (node (lf 132504104607913) (lf 1810525) (lf 3457359) (lf 132504104607913))) (node (node (lf 13624369291) (lf 1663171) (lf 62129454243881) (lf 136349643374616)) (node (lf 50029859676187) (lf 7583965257) (lf 132507192074449) (lf 50029859676187)) (node (lf 127005875314855) (lf 999917878962176150) (lf 1958111) (lf 127005875314855)) (node (lf 16443154611) (lf 139103322218709) (lf 3408225) (lf 16443154611))) (node (node (lf 82209907356971112272592904) (lf 98531217821732469624815622) (lf 1925227) (lf 15435874334)) (node (lf 8117288054694580748428) (lf 1080978823225868432) (lf 133605898215603) (lf 8117288054694580748428)) (node (lf 15637881001) (lf 136903762043093) (lf 3522841) (lf 15637881001)) (node (lf 66524279119897) (lf 1585320401323098144) (lf 3178861) (lf 66524279119897))) (node (node (lf 29139004497941) (lf 8560262142083443769480) (lf 1941613) (lf 14362001454)) (node (lf 53330676293663) (lf 8043744303020015894674) (lf 139104933028053) (lf 53330676293663)) (node (lf 1062946280693907596) (lf 1794139) (lf 3162419) (lf 1062946280693907596)) (node (lf 136902151184537) (lf 1859683) (lf 3539315) (lf 136902151184537))))) (node (node (node (node (lf 1335431) (lf 1458330) (lf 133606435250403) (lf 3449251)) (node (lf 17044108140563) (lf 58829040082955) (lf 110016824868412175078228012) (lf 15435874350)) (node (lf 53328528744465) (lf 6241820755) (lf 9298276040562678857908) (lf 53328528744465)) (node (lf 1450033) (lf 122610379350227) (lf 3178821) (lf 1450033))) (node (node (lf 13745036271623) (lf 106115288670369) (lf 128108608643239) (lf 105562780467216)) (node (lf 84628054252200188107210760) (lf 15906513101) (lf 16175194343) (lf 84628054252200188107210760)) (node (lf 1466531) (lf 1540279456911376406) (lf 68727329366109) (lf 1466531)) (node (lf 11289650596080848748562) (lf 68725987057749) (lf 3424599) (lf 11289650596080848748562))) (node (node (lf 9887797121271134814221) (lf 1679561) (lf 136905372803303) (lf 1335326)) (node (lf 14698111123) (lf 62127843418129) (lf 1085498367919390896) (lf 14698111123)) (node (lf 1384489) (lf 53332287348809) (lf 3350935) (lf 1384489)) (node (lf 3691405335) (lf 139103053717661) (lf 3162467) (lf 3691405335))) (node (node (lf 114910844559497) (lf 1035945575395639430) (lf 131407546245323) (lf 16912449566)) (node (lf 2214846491) (lf 63227623530515) (lf 2007157) (lf 2214846491)) (node (lf 15771984011) (lf 136904298930389) (lf 3522847) (lf 15771984011)) (node (lf 106115288719529) (lf 123710025179297) (lf 3408241) (lf 106115288719529)))) (node (node (node (lf 1597579) (lf 68723570810909) (lf 827491) (lf 3187075)) (node (lf 100615582834835) (lf 129207314784459) (lf 139104127639757) (lf 16643981358)) (node (lf 123705863938193) (lf 14564368595) (lf 1693419988130267192) (lf 123705863938193)) (node (lf 62125695639569) (lf 122610245066907) (lf 3342661) (lf 62125695639569))) (node (node (lf 1138699) (lf 12953452704) (lf 1071984270166999206) (lf 10939990040)) (node (lf 119309428072601) (lf 183623811153990) (lf 62129722695729) (lf 119309428072601)) (node (lf 1482921) (lf 119311441748119) (lf 1711436585662906428) (lf 1482921)) (node (lf 12282388627) (lf 68725718491165) (lf 3359067) (lf 12282388627))) (node (node (lf 1140973575) (lf 1026937276964864194) (lf 136905372803241) (lf 548894)) (node (lf 33537319477275) (lf 132506252353741) (lf 64329148555347) (lf 33537319477275)) (node (lf 7046897705) (lf 66526426882073) (lf 3383707) (lf 7046897705)) (node (lf 100617327796375) (lf 9298167940976408625308) (lf 3457383) (lf 100617327796375))) (node (node (lf 10403111059) (lf 14027399367) (lf 131407411962027) (lf 15033720928)) (node (lf 1318945) (lf 63228026183699) (lf 68727597867093) (lf 1318945)) (node (lf 7315267629) (lf 136904298930329) (lf 3260709) (lf 7315267629)) (node (lf 136901614297257) (lf 123709890896033) (lf 3506545) (lf 136901614297257)))) (node (node (node (lf 1105927) (lf 532527) (lf 1908965) (lf 3416479)) (node (lf 118209782145159) (lf 1679437) (lf 139104396091565) (lf 1876163)) (node (lf 123708011454617) (lf 14832836821) (lf 136905641238713) (lf 123708011454617)) (node (lf 132504104607917) (lf 999920078253801626) (lf 3359055) (lf 132504104607917))) (node (node (lf 10403029131) (lf 680003) (lf 1908841) (lf 117657945423896)) (node (lf 7969822190145161560200) (lf 6510223437) (lf 1657386792527724592) (lf 7969822190145161560200)) (node (lf 1368103) (lf 118211661586583) (lf 16980541676) (lf 1368103)) (node (lf 4094107701) (lf 139103053766869) (lf 3490139) (lf 4094107701))) (node (node (lf 3154370575) (lf 6912925767) (lf 8855486620552901755048) (lf 15033171998)) (node (lf 51131384569869) (lf 132505178546321) (lf 1666395090623021106) (lf 51131384569869)) (node (lf 15637749927) (lf 66526963769369) (lf 3490065) (lf 15637749927)) (node (lf 101167352037526) (lf 123160269373654) (lf 3441003) (lf 101167352037526))) (node (node (lf 14161240211) (lf 15638077641) (lf 1071986469458493610) (lf 12885426222)) (node (lf 35736342749209) (lf 133605361377491) (lf 139104664576213) (lf 35736342749209)) (node (lf 15906218155) (lf 9150562459341049888920) (lf 3162411) (lf 15906218155)) (node (lf 136901614280857) (lf 1013431976714698912) (lf 3424627) (lf 136901614280857)))) (node (node (node (lf 11208302727) (lf 385055) (lf 1612345848116297798) (lf 83572547584016)) (node (lf 31338296188951) (lf 14027432139) (lf 8855504637150434525356) (lf 136353804124246)) (node (lf 417827) (lf 16443416725) (lf 136905574121656) (lf 417827)) (node (lf 132503030800529) (lf 68725987057755) (lf 3490127) (lf 132503030800529))) (node (node (lf 13624500363) (lf 1728707) (lf 66527500755017) (lf 138548666662936)) (node (lf 50029859659795) (lf 7584096337) (lf 132507057660081) (lf 50029859659795)) (node (lf 127004935774343) (lf 999917878962077846) (lf 1949918) (lf 127004935774343)) (node (lf 16443187381) (lf 123709890928797) (lf 3440993) (lf 16443187381))) (node (node (lf 82209907429036952849072140) (lf 127007083520135) (lf 1630362445917470794) (lf 15704342558)) (node (lf 990879889489084564) (lf 1728595) (lf 134156727894226) (lf 990879889489084564)) (node (lf 1400875) (lf 123709622509769) (lf 3359007) (lf 1400875)) (node (lf 66524816023577) (lf 1585320401323032608) (lf 3244397) (lf 66524816023577))) (node (node (lf 46731190542357) (lf 1663051) (lf 68727060930667) (lf 14630469678)) (node (lf 18143888220177) (lf 8929188018558074372242) (lf 139104933028021) (lf 18143888220177)) (node (lf 3288719403) (lf 1558296054712647754) (lf 3277117) (lf 3288719403)) (node (lf 136901614182553) (lf 63229100089443) (lf 3252619) (lf 136901614182553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6460c681910ced 0x644312818b0c4d 0x64615f82ae8317 0x12e2313c275049d) (w 0x18742e6418b8316 0x1a9e30386048d4b 0x1814354c6070bd1 0x10b2356c4b90d57)) (q (w 0x85433a46af880e 0x181c2df4215842e 0xf84359c6050d63 0x143235bc5110d6b) (w 0x187430046b98872 0x152430285108d77 0x1af630e85ba8a93 0x1ae420f86a50c01))) (q (q (w 0x152c2e746bf8872 0x1b0e0ab845a8d83 0x1792313c29f0c4d 0x15342b346c58c3a) (w 0x162c2ff85de8a9b 0x155a2b3c243090e 0x4dc0ec45578b8a 0xb3408383e08b17)) (q (w 0x62e21c818a8bbf 0x141a2bec60f0af9 0x111425a46c7837e 0x9d419f41898312) (w 0x1b142e6426f84de 0x144c35584b48d93 0x1b360bb85368d97 0x16f2367c1f30269)))) (q (q (q (w 0x184a368c6150c2e 0x17142e146d38a9e 0x1b5e2f6859c8dab 0x16ba36cc5c50b3d) (w 0x1b762dd86db8c3a 0x5236fc6db0c25 0x163a337c66f0d2a 0x1a562b982430a8e)) (q (w 0x1b861e083bd049d 0x14ec371c17b045d 0x1b3e0fc86ce8dcb 0x1b9e11e823f0725) (w 0x158c374c6070b4d 0x168a376c3270dd7 0x1bc630086ef8c3a 0x1b142af46f3864e))) (q (q (w 0x1bd6374859a8abf 0x93a37bc2b3064e 0x1bbc2dd43b98772 0x1bee30b86148df3) (w 0x3b237ec1570269 0x161c12146ed8dda 0x106420d85368dff 0x1c0e10e86488e03)) (q (w 0x86c32547058cea 0x15ca325c705043e 0x14fa2a3c12b0a8e 0x5cc102457387a6) (w 0x13d437e47078456 0x48c29085230836 0x81c01d82048dfb 0x8ec11f83408e13))))) (q (q (q (q (w 0x1c3637483268e17 0x11d2387c6d30b2d 0x18742cb4711880e 0xacc38ac5bb0e27) (w 0x1c6630b85b08e2f 0x1c761c0871b8b4a 0x8b22b2c6d70ac9 0x1c860f4871f822e)) (q (w 0x1a4237ac6f50565 0x1922391c643041a 0x19da10bc64d042e 0x85e10b8219043e) (w 0x5210cc4390845 0x20a392c66b0cf6 0x1b6036831d01b6 0x20e33183ff0cbd))) (q (q (w 0x116206dc1230289 0x1c9e26384c304ee 0x147a394c1a90409 0x752395c4170836) (w 0x1322047c08f035e 0x17aa13ac27504f2 0x11dc206454b8a96 0x1a3a396c00f007a)) (q (w 0x128a397c67d0692 0x174a398c419054e 0x181c2fb47338c3a 0x1cd6062811a8bef) (w 0x17ca2e9c6c50ba5 0x174c23047378c3a 0x1b4c2f945d38966 0x1ce620c84a08da7)))) (q (q (q (w 0x150239dc6fb0c05 0x42b4873d8c1e 0x13a4332473f8256 0x17d630b85f48e83) (w 0x134c3a1c7370c01 0x153c2f984d28e8b 0x17ce3a086668a9f 0x23a0c27f08bd)) (q (w 0x18622a0c5430a82 0x5cc11545438a92 0x1bec2f3454982d2 0x4a420a840a8e8f) (w 0x1b1636285968817 0x140a1dcc3b70771 0x17b42ec47498632 0x175630b85d48e97))) (q (q (w 0x8aa3a6c31305fd 0xc6c29d474f83ce 0x8f411f839a8ea3 0x164e30785928ea7) (w 0x17923aac47f0a61 0x11fc25b47578dde 0xd6c1d883f28eb3 0x8401283408eb7)) (q (w 0x1d7e18b824e8ebb 0x1d86152826f067a 0x116235dc6bb0b2d 0x1d8e26084c702b6) (w 0xd7e1ad835f049d 0x13523b2c36d049d 0x16923a1c5110e86 0x57422b47678c2e)))))) (q (q (q (q (q (w 0x1cc23b4c51d0a42 0x54c06d46e38dc6 0x52398c1d903aa 0x12e2317c6350c5e) (w 0x1cf42c346358bd2 0x9c39ec2430002 0x29c03f807b0056 0x93a03dc0ff014a)) (q (w 0x6c40ec40ff85aa 0xfe415283f48ed7 0xc6424f85348edb 0x189c1fa476f849e) (w 0x1a54095462787ee 0x1dc627884ef0d2b 0x12ec12783190a69 0x10542044773859e))) (q (q (w 0x1dd613882628813 0x17ba3bbc2cd07c1 0x6c410347798b8a 0x1df618d84de8ef7) (w 0x14823bfc3b50a71 0x1a423c0c51d02ba 0x12a438847838a72 0x25404b80148e23)) (q (w 0x1e1e0d884e48f0b 0xfda3c4c6170ac1 0x29a3c5c11905a2 0x1cf23c6c02903c2) (w 0xa523c7c2810516 0x1e461ca8393007a 0x1e4e0de84db0a05 0x130a250c2a90941)))) (q (q (q (w 0x11fc22f4795833a 0x14f422384c88f2f 0xc9c37c83e08f33 0x1e76085822c8f37) (w 0x189a2d8c7890b61 0xb8439e46278a7a 0xc9c191808b0f13 0x1e2617587888f3f)) (q (w 0x109420f843d0271 0x16d407483808273 0x15d409c85cf0bda 0x1e3c2a2830b0b72) (w 0x2343c4879f0002 0x236140828b04ae 0x3fa09cc3670ec9 0x2f41c140ff859e))) (q (q (w 0x5ec25042818512 0x16d2250c4c90982 0xdfc2bac5d90bda 0x6f410245d988ca) (w 0xd5c35a85128ecb 0x1e7e1cf83828d6b 0x1e861c086dd07b9 0x16dc26885c50bf5)) (q (w 0x1de63bc85c28f47 0x12da3d2c1b109c1 0xafc1ef47a7857e 0x11ec01e82088f53) (w 0xaba3d5c4070a7a 0x1a2a3d6c3e10e2a 0x14f415a82c30992 0x1ec624486908f5f))))) (q (q (q (q (w 0x6e43d9c48d0269 0x1ed629087810ed2 0xf723d8c7b10d15 0x10ba358c5a70d62) (w 0x6c427147b78892 0x1eee0d882048f73 0x107a3dec15101b5 0x190a3dfc5c9080a)) (q (w 0xe7c3c147c181c6 0x1ee63dc87048f87 0x6c43e2c46b0409 0x7b40eb47c78f0e) (w 0xe743e141ed8276 0x1f2610e86748f87 0x90a3e3c6490f8e 0x2c4318458f8b1e))) (q (q (w 0x76c04f80ef0163 0x169428883dd064e 0x185430b86030b7a 0xc7c348839f0a56) (w 0x1f2e273831909ee 0xf841cf82bf0f61 0x1d9c19347b187ba 0x1f2c29580850c2a)) (q (w 0x139c27b8691073e 0x128c09f87b68ecf 0x94217413f826a 0x1e043d987688f6f) (w 0x12cc364841e8f03 0x1ece21c82bf0d93 0xb723e5c5c50b55 0x12941f983f5022a)))) (q (q (q (w 0x1f3e08b82168f9b 0xcea3e8c6cf0461 0x1aac25947d384ca 0x1a2c21c86b90fab) (w 0x8c19e47d78d0e 0xafc3eb47d98676 0x17b42d447d78d16 0x1de41ed47db864e)) (q (w 0x1f7e15f87dd8966 0x16ca10ac2150ced 0x1f4a3f0c6050c0e 0x1a431247d38fb2) (w 0x13402d80ef030e 0x16e01181d6809b 0x1c12034c1ef0a45 0xd841f947d98362))) (q (q (w 0x1f9601080da8fc7 0x173a3f3c1d303aa 0x21421283430fb6 0x74c0ea81370dfa) (w 0x7be27a813503de 0x1da23edc4370d91 0x1d5c19147e98626 0x1d5e15f82570966)) (q (w 0x190a04fc09f0161 0x3bc05c80cf01be 0x16cc3d885310702 0x187430385bb0c26) (w 0x95c19185a30b4e 0x10e43ab40b18e5e 0xc8a067c68f0e5e 0x13415940df84ae))))))) (q (q (q (q (q (q (w 0x17942cd83e1096e 0x169c30e86070b76 0x13615f83230b46 0x172429184050fb5) (w 0x163409a85b903fe 0x1da4318824309ea 0x7fe1a3834b068a 0xd1615482a707e5)) (q (w 0x1eec3824347849e 0x4e43f445c988d2 0x172429f4757849e 0x1a143b285068b93) (w 0x1f6e3ec84e08f63 0x161a3d8c24b0f62 0x101412185c70c1e 0x1ae420f82bd09de))) (q (q (w 0x179430085d10966 0x168c2d5861d0b8a 0xaf612b84390646 0xe022c3c4a50a7d) (w 0x16bc073c3df01ce 0x184c30b861d0b7a 0x170407347e98c2a 0x12cc2f585ed0b6a)) (q (w 0x139c3b4868f0872 0x1a441cf87e90a56 0x19fc12782bf091e 0xf54179832b0c92) (w 0xb7c23e867b0d0a 0x1a2c2e486870f8e 0x8743bd867481cf 0x374321432b8c92)))) (q (q (q (w 0x1cba06ec0ef01e6 0x95c026834303fe 0xa9c24982ab057e 0x19ac3348679052e) (w 0x117426686850d06 0x1a1c3e382df08fa 0x7fe073867d0d16 0xc3c1898769019d)) (q (w 0x39c33e81ff049e 0xb7c23e867b0d0a 0x33e34586870f8e 0xcaa073c439083d) (w 0x92c0ffc2fd00ee 0xf4c1e887c70cf6 0x17ae2e480cf0d02 0xae42d386a90965))) (q (q (w 0x10e412b82bd0646 0xfec08a86248573 0xaba08ac2b50f5e 0x187423d859704fe) (w 0x12cc36485e507fa 0xae41a78631022a 0x1494251817b02ee 0x1a1434186690cf2)) (q (w 0x95c29e847d08ba 0x1a2c21c83d30cfa 0xc4434784530f06 0x93c3ab830f0626) (w 0x133433d86850bd6 0x33c34087c705be 0x1382067c6870b92 0xc3c33587b50f8a))))) (q (q (q (q (w 0x33c245824f0626 0x4563e386850cf6 0x189431881a10fa1 0x3f407d80f90cee) (w 0xae6342866b01de 0x16fc15ec6e90649 0xe7c08a80b088a7 0xc4418a82df08fa)) (q (w 0x122434882f50cfe 0x122c12782f30cfa 0x1f1c342867b019e 0x7d410b40b18d0e) (w 0x74a08ac5210f02 0x1ca409b813503ce 0x13841fe846b084a 0x17142e882170362))) (q (q (w 0x87419186750b56 0x4de32486850cd6 0x45c1fd84bf0461 0xd3c31882170d9e) (w 0x95c08a868f026e 0xb7c33580b10d02 0xc44189830f091a 0x122c12782f30cfa)) (q (w 0x1f1c342867b019e 0x54c29140b18d0e 0x4d2067c44d085e 0xc4c27a824f0926) (w 0x101c0678521022b 0x10dc3ef41378952 0x14e218ac335085a 0x123c279824f0622)))) (q (q (q (w 0x3bc035862488d7 0x16f41ed83dd059a 0xe7c29586150c2e 0x12fe15f83da80d7) (w 0xdfc2d7861d0b76 0x128c0bb847b04fe 0x80c1cb45a78496 0x93c15182a908f6)) (q (w 0x16ae254840705ea 0x2c42d7c4a90a7d 0x101c06781148b93 0x1f1c1a180b10952) (w 0x17ae33586850cf6 0x10bc0aa815100d5 0x93c22682a70556 0x11f42738313022a))) (q (q (w 0x1a4405884a9080e 0x1a1433d87c708d6 0x169c17e406b8cd6 0x1ac2708079062a) (w 0x12a420382df08fa 0xdf42e4868b0162 0x1f1c2358691073e 0x852035c6850cf6)) (q (w 0xd2c31881f103fa 0x124c12782f30cfa 0x4dc27081b9026a 0x1ac1a185eb019e) (w 0x1f1c05884a9080e 0x1ae33586850cf6 0x1384216844d0229 0x101c002807904c6)))))) (q (q (q (q (q (w 0x1eac14941558952 0x92c251817708f6 0x1a041e9815505fa 0x12a4203837d00d6) (w 0x19ec3e3846b0162 0x1ae2e4866b0d0a 0xeac27081bb0f81 0x11343ee8115026a)) (q (w 0x134128842d086e 0x12a420382df08fa 0x1f1c23586910162 0xafc33586850cf6) (w 0x18c40fb8134809b 0xd0c1a580cf026e 0xa9c24982ab009a 0xf4433e824f0d02))) (q (q (w 0xe3c17b82f5070e 0x19ac2e4806b0cfe 0x101c3e3867b0d0a 0x13634580b10952) (w 0x1ae25987470a55 0x10b4217802504c5 0x10b43618434804b 0xafc21b84b2819f)) (q (w 0x168c30e85e5004a 0xcd433e872f0646 0xb7c23e867b0b92 0x33c128868b0f8e) (w 0x2c420384a9009a 0xcb41a341158d0a 0x19ec342833505e6 0x14e409f41378f8e)))) (q (q (q (w 0xbf412583130622 0x116c002812f025a 0xdf409b802504c6 0x33c3e3867b0cd6) (w 0x2c420384a9009a 0x4de08a86810d0a 0x4bc00a845b0f6d 0x11ec1cb85070076)) (q (w 0xa8c24782a909c2 0xbec1e8824f0b56 0x1a0409b867f05ea 0x19ac02680cf022a) (w 0x101c3e3867b0d0a 0x4d2026c0b10952 0x101c0128449035a 0xbcc18984e10952))) (q (q (w 0x134246848b049e 0x1f1c33d86850cd6 0x1472026c0b1080e 0x1f6427240b18626) (w 0xd040d88098822b 0x13cc29b4099840a 0x11bc1328098826f 0x19ec3e98365022a)) (q (w 0x1c1404b876a8133 0x1c1204cc0990eba 0x141328341012a 0x26629f867b0132) (w 0x1bf209fc3610fa5 0x7540e987070662 0x19d410b81b103d6 0x2640aac649043a))))) (q (q (q (q (w 0x138c38381ee8133 0x1e1c0d881eb07fa 0x16e43df41ad842e 0x43c485450876) (w 0xc9c14582eb0032 0x168c0c882b30646 0x171430e85d10b2e 0x95c1ed85c30b76)) (q (w 0x55c22b4019857e 0x6b20ddc5230373 0x1a1433e86870cd6 0x1a1c04c867d04ae) (w 0x43c31240998e0a 0x18940288648821f 0xb0c08783fa83df 0x6b433a410f856a))) (q (q (w 0x6b612b8649043a 0x7c619386f907b5 0x138c3c286c703a9 0xdea0fbc1b102ce) (w 0x85619d83410126 0x90a132c2cd0c49 0x107c2dc82550b1a 0x137c09583fd0ae2)) (q (w 0x139c27784f10296 0x17bc35c85130972 0x170c2e2860b0ba2 0x10e43ee83db0906) (w 0x77c3184255857e 0x13940de850683bf 0xe7c12a428b89be 0x138c3948506854f)))) (q (q (q (w 0x19d429f81b108de 0x1a141458649043a 0x18d2155c0990a4a 0x1814243860702de) (w 0x183c28687d70bba 0x101426f85c709ce 0x1a0c334867907fa 0x1a1c21c845d099a)) (q (w 0x14d218ac68b057e 0x18742dd83db073a 0x107c35f85cd09ce 0x1a2c15f86870872) (w 0xe742738534866b 0x16ec30083db0d72 0x94410a8704868f 0x1f4c1a18315066a))) (q (q (w 0x93c14b804d0d02 0x26434786850cf6 0x14ea10ac2ab0d22 0x13410a83878dc2) (w 0xaac34886850cf6 0x95c18a8334842b 0x1a1c026872f062b 0x1a4433e868f052e)) (q (w 0xcd41c38680866b 0x1341558691042a 0x264342867b049e 0x24c0f481d4842b) (w 0x87433a81b10557 0x9541ab8631042e 0x1a0c3348679073e 0x159a19ac6490d1e)))))))) (q (q (q (q (q (q (q (w 0x12e41aa835102de 0x19e42f283470966 0x5be34884390d06 0xf6c1a3c6b30a19) (w 0x14ec29b839d09ce 0xaae1558630880b 0x101433a83570362 0xcd43488217043a)) (q (w 0x1a04324867f057e 0x10e414b83d307aa 0xcd6343868b0d1e 0x75409780210289) (w 0x138c363850703a6 0x101610e86750362 0x1a0c3348679054d 0xa9e34782970d0e))) (q (q (w 0x1cbc15383150d21 0x1a3c34582970d0e 0x1012153c3350cfa 0x1924342866b0a4a) (w 0xc541c38690862b 0x26410a82a70d02 0x134342867b049e 0x5bc29383da854f)) (q (w 0x1afc2e6861d0b76 0x95c15f841f0f66 0x1a04239872f07fa 0xa9c33f83d1051e) (w 0x85429e83350cfa 0x1a2c04c868f0872 0xa5c343804d08ba 0x5be342867b049e)))) (q (q (q (w 0x1c541ef42158b0e 0xa9e02882978562 0xdf41eb81550429 0xf9c1164155842a) (w 0x4d427a81f50a42 0x131c2278217032e 0x19ac0aa82cf0982 0x1a1433d824f009a)) (q (w 0x55610a816f094a 0x19ac29281f70f91 0x7d6324867b0d0a 0x7d40fbc53b0d21) (w 0xbac170878e83eb 0xabc191843f0036 0x165c2d1841f084a 0x16ec2e2861d0ba2))) (q (q (w 0x95c1ed81f10b86 0x6c1cf81f68037 0xff40fa867d0e5e 0xa9423984770d02) (w 0x1d8c15a829f01fe 0x19a433c81550d1e 0x93c343804d0d06 0x5bc25286850cf6)) (q (w 0xf540d6867c82ab 0x1294342866b0a7e 0x14438b83e0835b 0xd2412b862501f6) (w 0x1a0432482b505a6 0xf541e887630cfa 0x19fc0d6868f042a 0x93c0b784a502aa))))) (q (q (q (q (w 0x1a1c026867b0d0a 0x5be2e285b682ab 0x620d6c0c90735 0x1a2a00cc39f0902) (w 0x95c3b380190b0e 0x19e43e9867d0e5e 0x133433d86830cd2 0x1a1c04c868f08ba)) (q (w 0x55427b86910632 0x64435d86b883e3 0x76c042809e8323 0x18042d48511064e) (w 0x1674077861d0bda 0xad415787ad0b2e 0x64434584a50ec6 0x1f4c33e872f04ae))) (q (q (w 0x7c433f839304fe 0x1a3c026867b0d0a 0xc6427386870132 0x27e0aa831b063e) (w 0x14320f8c67b0fa5 0x10e41a780890de6 0x1a2c318864904ae 0x14fc0fac4a50f9a)) (q (w 0x27c34081f10cfa 0x1a1c04c868f0496 0x55418d831909ce 0x7c624087dc813f) (w 0xa4a04fc09f0f71 0x7de23a8473007e 0x185c21b86030a19 0x14bc0cf8615098a)))) (q (q (q (w 0x12140b58171026a 0x18942c685b90bc2 0xaec15b82c10486 0xff4345801b056a) (w 0x19a433c81f70032 0x19ec34286830cd6 0x661cf837d08ba 0x6e34380e70d15)) (q (w 0x10e412a82bf03e1 0x1ecc29386be81cf 0xaca0b8c25701ce 0x1af42e641f180a2) (w 0x10dc15c841f07c2 0x1a1439384c3025a 0x19c16e42158d0e 0x7a41fd8231016e))) (q (q (w 0xd3c33a8631022e 0x1a2c35f8217043a 0x95634382570c92 0x1e5426181970269) (w 0x174420f8217086e 0x144159859f0b8a 0x1d8c16c82b50c4a 0x192412b83fd04aa)) (q (w 0x1a1433583d103ee 0x14f4343868f0cf6 0xff413f847284ab 0x5c612b81710322) (w 0x92c26680190ecd 0x1a4427d84e70606 0xae200cc25709ee 0xe443d680dd02ea)))))) (q (q (q (q (q (w 0x14f423a847304fe 0x66409a40dd8c92 0x3741fe8215033e 0xb6c00c867f0c92) (w 0x5c43458763056a 0x19ac334867904ae 0x14f434386850d06 0x1a4412a86810e5e)) (q (w 0xc6418f831b09ee 0x19f43dc84e709f6 0x554125868f013e 0x19d200cc099009a) (w 0x85c10e83570556 0x19a433c868b01ce 0xe7c34386490d06 0x19d43a7872681bb))) (q (q (w 0xb6c10b821d0342 0x136434880dd0ec6 0x19fc0fb87b909ee 0xf4c1ea86810c92) (w 0x1a3c04f853d0032 0x1a140aa824b0132 0x8aa00cc04d0cf6 0x1b8429a409982ba)) (q (w 0x37612b82ae813f 0x452073c3d10a7d 0x85a00cc019080e 0x57616e81558232) (w 0x7fa0b8c3f307ea 0x79c0ea41758cf6 0x11bc26e82048323 0x75433a41998032)))) (q (q (q (w 0x6860f58216833f 0x1f6a0ffc7030cea 0x66400c82158626 0x7640a9814484ab) (w 0x1cc03c870503aa 0x19ac12a82fd000a 0xc8a0a2c0190cf6 0x14943d842558de2)) (q (w 0xe1405c820a8557 0x1ae430286070b66 0x1a4404f84e709b6 0xfcc34783430556) (w 0x9fc150829f0fc6 0x1a1c16f804d08f2 0x664252868b0a7a 0x514179824f0cfe))) (q (q (w 0x27e342867b0032 0x59c155c0cb0655 0x93c04f83c305f2 0x19ec00c814505e6) (w 0x46431242b78d0a 0x85c08882aa8573 0x14f41fa82ab82ce 0x62c0c3822e8577)) (q (w 0xfdc15a82d10972 0x1a2c34784390a7a 0x181c2f482ab0d0e 0xd8434786b90c0a) (w 0x1a1c27384a50d16 0x1f6427082bb0686 0xbe4127809f056e 0x19ec342814505e6))))) (q (q (q (q (w 0xca204fc1990032 0x192404480510dea 0xb443e786250c62 0xecc1f983f5056a) (w 0x75401081d2828b 0x1ae434785190317 0xc8c2d1861d0c02 0x1c0c33a81450686)) (q (w 0x80c27084e704ae 0x11e41cb803b002a 0x19f4127828f0766 0x27c17b82f505f6) (w 0x13433d86850cd6 0x14f4343801905be 0x27e0cc84a50d16 0x13433d84dd03ed))) (q (q (w 0x2142c541458032 0x22c04683848333 0xc8c194834d01d2 0x173c2f685a90b6a) (w 0x1a2c3ab868f0036 0x1a1434186690cf2 0x1a1c12b82df0cf6 0x664212401b843a)) (q (w 0x17142d485d10652 0x22e2ce859f0bda 0xacc046c0510c49 0x1482074c2b505b2) (w 0x3a43b1819983d6 0x87433a801b0116 0xff4324821704ae 0xb7c026814509c2)))) (q (q (q (w 0xc3c33f809f0d0e 0x1a1433d824f0626 0x102a00dc67d0032 0x4a4204408b8482) (w 0x50e0918142828b 0x140a155c23f05f9 0x106c28242b78836 0xb4e094840c8577)) (q (w 0x98a133c23b04cd 0x49c0d942638476 0xb6e11f83008367 0xa4a0b4c12502d1) (w 0x8fc17f4293847a 0xbae20d850085c3 0x141a17cc41b0d8d 0x106424f42fd8836))) (q (q (w 0xa5611e829485ff 0x115a180c41708a9 0x105c22d4315882e 0xcae20c84a2863f) (w 0x116219ac4190939 0x8fc3a6434d882e 0x101620d8748870f 0x1e4a11dc23b0ee9)) (q (w 0x88c10b44098836 0x86e10d87028817 0x972206c3d30fc5 0x8d414642338466) (w 0x47e08f81a684bb 0x100a0b0c11d02c1 0x48420041a78242 0x7b604881ec8243))))))) (q (q (q (q (q (q (w 0x1522146c3d30eb5 0x8f43134401824a 0x100e3858760847b 0x1e3a20dc1290e59) (w 0xfac3b94235846a 0x8de11b878887d7 0xd2000c5450001 0x15a409540358aa2)) (q (w 0x11262b5812a884b 0x4aa22ac56d0255 0x1604110412b8ade 0x90e2c482428443) (w 0xc3214ec5950539 0x1552186c6170b42 0x17b414e44578bda 0xd62e28034853b))) (q (q (w 0x157222cc5850ab1 0x183c2bb445b8b0a 0x1126308844888bb 0x1152121c6110485) (w 0x178c09544558bfe 0x62dc80008257 0x52235c5830aa5 0x4a400a41238246)) (q (w 0x49609280148253 0x52093c1270029 0x19c400a44858c8e 0x122e3398014890f) (w 0x4d200ac6230029 0x3409a4007800e 0x460088134801b 0x69a09ac66d0269)))) (q (q (q (w 0x8e409041a78472 0x69e20781a68243 0x512090c40f0241 0x105416942398482) (w 0x1026189840885a7 0x4d2094c2410251 0x194424241358d2e 0x121634c8486881f)) (q (w 0x52243c69b0915 0xec20d40158c52 0xfae16a83ea8837 0x93c17982f50035) (w 0x6e342867b0032 0x39c29f83d302e9 0x95435c40e78496 0x6c04f80e682eb))) (q (q (w 0x13d4008401b8032 0x39e2d7801a813f 0x75428b853b05f1 0x138421a81570286) (w 0x14039807904c6 0xa4c12582a10556 0x39c1e983d1004a 0x1c442548473007e)) (q (w 0x13400c801b080e 0xa2406e401b8cf6 0x19ec0a2811481bb 0x85408ac01b01cf) (w 0x1a14127801b028a 0x1c642cc41578cf6 0x95615a80dc842b 0x1f6a179c1eb0ce9))))) (q (q (q (q (w 0xbd600d867b028a 0x122e0068007024d 0x12aa136c26d0d29 0x110434a4493859e) (w 0xec0b4443f887e 0x81c10281310883 0x1cc224ec6e105fa 0x32a24fc00500e6)) (q (w 0x127c10282070076 0x136c38283f30786 0xbd408a853f0926 0x1272251c01b02ae) (w 0x81a262c6850cf6 0x36c08880030196 0x7640df81530402 0x127c1bb832f03aa))) (q (q (w 0x13141fb87050f9e 0x131603b82068403 0x8041b084d98556 0x6c29f84930946) (w 0x45426d81570496 0x8404d411585ea 0xddc28c81d303aa 0xfdc1f987050f9e)) (q (w 0x1f6429f84e10926 0x92c00d867b028a 0xbec17b81570766 0x39e00d80e7022a) (w 0x1df208ac2550d11 0xc4c27241578622 0xbd63ec820189c2 0xe741e182810c85)))) (q (q (q (w 0x124e1e8867f0c92 0x128e3ec84d909c9 0xf4c33d814505ea 0x39e00d80e707a2) (w 0x1ee20a2c4a70a7d 0x1dba17ac3110636 0xc640b844d98dca 0x14fc25387d909c6)) (q (w 0x39c342824f05ea 0x5ec39c44db8cf6 0x572260c4c10992 0xfcc073853f094e) (w 0xbd426d830f07ea 0x136e33d8685049e 0x8da067c251019d 0x8de1c183850746))) (q (q (w 0xad416c81ef0561 0x1114221869483df 0xa042ba879689bb 0x55c32184df87fa) (w 0x55e144839d077e 0x94c02a80eb046d 0x15615782b104b2 0xad416182b907f5)) (q (w 0x176c36c816f00aa 0x85c10083fd0f2e 0xa2433486830fb2 0x93c345864902ae) (w 0xf4c33e867b0d0a 0x1a2426d83d10cfe 0x57c10240eb8036 0x8de2ea846502af)))))) (q (q (q (q (q (w 0xad416c808d0561 0x2f402880ec811b 0x190c31280850573 0x3bc088811903b2) (w 0x23426083fb084e 0xff411b85610b32 0x85c10e82010cea 0x1a2414486490fb2)) (q (w 0xe9414044f38a4a 0x3ac17a84f289f7 0x19ec342824f01ce 0x136c1e8867f0a7a) (w 0x13dc29c40eb8036 0x93c07586910dc2 0x1ee2075c67b0d0a 0x93c075830f0632))) (q (q (w 0x128a075c6850cf6 0xa241be864909be 0x14415842f58d12 0x16d431286d70586) (w 0x192410b82810232 0x1db41ce83c30c86 0x1c6414044db8512 0xac43218599074a)) (q (w 0x192410b80510222 0xfcc15a82d10c4a 0x129c345828909b6 0x39c075876d0a7e) (w 0x190a168c01b0d12 0x124c02a84fb021e 0x1e5c2cc85db02de 0x1f6425183fd046e)))) (q (q (q (w 0xdf412586690d06 0xa2432483d30cfa 0x6c16880eb0d12 0x138c03982aa821f) (w 0x111c213849d03b2 0x22415c44938942 0x46431886430c4a 0xfec07787cf0222)) (q (w 0x19d411b85610926 0x128c10b821d07fa 0x39c342867b0fb2 0x192433e852506fa) (w 0xb3c00d86890512 0x14f41e9810f0d16 0x43e075824b05a2 0x1d2c27083fd0f2d))) (q (q (w 0xa041b085b5093a 0x19ec32487d905ea 0x6c34482890d0a 0x92c1e18643073a) (w 0xae6345810f01d6 0x16642ea815708c5 0x189416180510562 0x19243ec82170f16)) (q (w 0x1a2415c828908fe 0x55e00d868b01d6 0x81c11781950881 0x1541618625040a) (w 0x8dc2ed859902de 0x85c1fe82890f2e 0x19f425186490fb2 0x1a0c0ab83d307ce))))) (q (q (q (q (w 0xdf4075824b0cd2 0x6c345810f0d12 0x12dc3a3852c80ab 0xddc0f4822c82af) (w 0x44003809a846f 0x6740cb81d509ea 0x1e641b781eb0a3e 0x87433a8237088e)) (q (w 0xf9c32487d9042e 0x129c342853f07a6 0x1c392423781ce 0xb4600680110573) (w 0x8bc0fc81f3032e 0x8da0f9c685045a 0x92c0878055059e 0xb0c25b405581d6))) (q (q (w 0x81424d8440821f 0x1f641e0853b040e 0xe1217ac01b046f 0xbd434843c18172) (w 0xaf202ac0eb00aa 0x3b43188563069e 0x5043b580850122 0x1c9432180f100a2)) (q (w 0x2e406480c50c92 0x1e2c31287050d1e 0x19f417d82df072e 0xf441d9839305ee) (w 0x74c0a0872481e3 0x3c40f581b10192 0xa7c1c9839705f6 0xa7e1d9870507a2)))) (q (q (q (w 0xff417ac5d508bd 0xbdc158828b0b32 0x1a14078837704fe 0x1f3c1f982c30496) (w 0x1e2c312864900a2 0xfdc11b869108fe 0x129c3458689053e 0xecc20586770a7e)) (q (w 0x6e07383d10036 0x4f4270809f0135 0x7540e9842b0282 0x6c0f5840d0e0e) (w 0xa7c1fb87cf0fb2 0x102c33b87050a7e 0xecc1e880e70d0a 0x25404b87248037))) (q (q (w 0x39e0a881d2813f 0x3ac02a801b0cfd 0x8c403380b68037 0xca40e384d480ab) (w 0x19d430086ef0e6e 0x1540ed81e90a1e 0x95c0ba834f0c62 0x156345843905ba)) (q (w 0x11fc26886d30a55 0x1a1a033c4e907fe 0x15627482e900aa 0x15405bc7d30cf9) (w 0x1a44188831d062e 0x93c1d8867f077a 0x6c346867b0d0a 0x143a02ac3ef07c6))))))))) (q (q (q (q (q (q (q (q (w 0x152c35384b9044a 0x1c8c297861b0c32 0xefc1ce80550cee 0x1a4400d868d09d2) (w 0x19ec342824f077a 0x1a1c3458439056a 0x3ae23e81f680ab 0x166a078c47f0d12)) (q (w 0x89626881c78bee 0x129434483ff04aa 0x1f4c33e82e90a7e 0x1a1c00d868d0cf6) (w 0x13c12d82b2846f 0xc4418b8236809f 0x1a4400d868d09d2 0x1a3c02a83e3077a))) (q (q (w 0x1a1412783b10cfe 0x129408a40558cf6 0x19ec3e9853f0cfa 0x1f8435c41158d0e) (w 0x2dc174834f0702 0x45c3248631017a 0x190c1888317073a 0x13a41d8867f077e)) (q (w 0xef4348801b0d1a 0x1a1c33d8685049e 0x77c28742378d16 0x14bc30c86a70f9e) (w 0xfe411b86770e46 0x13a41df8317073a 0xef4348801b0d1a 0x10e433d8685049e)))) (q (q (q (w 0x14aa0efc6870d16 0x7dc309823788fa 0x19c1c086890db6 0x19f432482e9017a) (w 0xe740ef853d07a6 0xec433f83bf0c86 0xef4348868d09d2 0x22c33d8685049e)) (q (w 0x19e343868b0036 0x2f429586df0701 0x19f4324847d05d2 0x1a1429e83d30ec6) (w 0x6c346868f09d2 0xe0438d832483bf 0xba41a7808904b7 0x18c405e80b70517))) (q (q (w 0x1a3418881170c92 0x190c0ef83f90036 0x19fc1de8691077e 0x1a3c033839d0762) (w 0x19ec342824f062e 0x1294344429f80aa 0xbee26883ff0a7e 0x1cdc17d82e9016d)) (q (w 0x19dc391852f0c26 0x1a342748311053e 0x190c0ef86870036 0x19fc1de8691077e) (w 0x1a3c033839d0762 0x19ec342824f062e 0x1b7c1bf405580aa 0x1a2423f82890a56))))) (q (q (q (q (w 0x2de29f80678952 0xa24295870f055d 0x16bc34441df88fe 0x19f419d825103be) (w 0xe7405bc0b705d2 0xc5c1f182b50d22 0x13a41d8867f0622 0x1a4400d868d0d1e)) (q (w 0x19ec342824f077a 0x189214fc68b00aa 0x2de08c80b70586 0xfe405b840b0ced) (w 0x1a3c1ce869109d2 0x2de345801b0d1a 0x134429583fd01e1 0x16cc36d85f70c26))) (q (q (w 0x192417480bd0702 0x2dc29e83d30cfa 0xc4418b839d053e 0xec433f83bf0c86) (w 0x6c346868f09d2 0x1a1412783bd0d22 0x2de34580550cf6 0x134429583fd01d5)) (q (w 0x16cc36d85f70c26 0xf8c29f40eb8702 0x76c11640f1894e 0x1a9c21b850f042e) (w 0xe0407585b30982 0x19f432482e9017a 0x3c40a283d307ca 0x13a402a80b7094e)))) (q (q (q (w 0xef4348839d0d1e 0xec433f83bf0c86 0x1a3433d8685049e 0xbd42cc40558036) (w 0xffc23f80dd0512 0x19fc33d81f70d12 0x3760f58704816f 0xc6c18b81ff0a41)) (q (w 0x15433d8685049e 0x3c610e82f280ab 0x1a2416980cf03bd 0x1a3c27486850cf6) (w 0xaba067c68b0d1a 0x2da0efc4b30d8a 0x10e40fa806b08fa 0x1a2c1be86870116))) (q (q (w 0xad400d868d09d2 0x1ae2d7805507e6 0x1960708065045d 0x85c08883fb05ba) (w 0x192405c80bd0c86 0x19ec035853d01d6 0x13a4174837d00aa 0x85a035c01b0d1a)) (q (w 0x65415c40e18222 0x30c06081e302b2 0x19433a822d045e 0x19243428217043a) (w 0x3841fd82dd00cb 0x1a4403583a50c86 0xa2a035c68f00aa 0x56416841f5817a)))))) (q (q (q (q (q (w 0x8b41178539037e 0x7de34282170dca 0xc9414fc6eb01d9 0xd3c04480510573) (w 0x1f3c08c86310c4a 0x38432180bd042e 0x1ac32481f701de 0x1a34174868f00aa)) (q (w 0x5741f9406b8036 0x1541e9817082bb 0x1a52035c06b0cfa 0xe940674171888a) (w 0x19405b86430d0e 0x85c0fb86910dc6 0xb4c345837d0d1a 0x19f416e82b50cf6))) (q (q (w 0xfd41fd853d07a6 0x2de035801b00aa 0xe12067c05502b9 0x190c2d280bd0e32) (w 0xa240448111064a 0x192410b82e9069e 0x18c406783d30cfa 0x2dc00d868d0f9e)) (q (w 0x1ae03586890d1e 0x12ca05bc0250d0d 0x1a442a5853508fa 0x5d419184e90b52) (w 0x19a067c43904ae 0x190a033c4e9074a 0x1364348806700ca 0xb7406786870952)))) (q (q (q (w 0x93c18c83430d16 0xad4174867b0d0a 0x6c34683f70a7e 0x93c1ad867d00aa) (w 0x2da032c67b0d0a 0x143435c83fd086e 0x1bbc2fa860109a2 0x1a4419284e90b4a)) (q (w 0x14f432481f70112 0x19f400d868d0cf6 0x19c032821680cf 0x18c41a1868b00aa) (w 0xd6c33e82e906d2 0x1a3433d8685049e 0x196035868f0036 0x2f414583a50f05))) (q (q (w 0x19407086430c92 0xda418c867d0c62 0x1a14127806b06b6 0x1a3434780550cf6) (w 0x94c11a40658036 0x3a404680bf04b2 0x16a42a686d701da 0x22407a83250b5a)) (q (w 0x85c0f98631069e 0xf4c33e86690d06 0x192416c862500a2 0xfec1e9867d05d2) (w 0x1a14127830307ea 0x1a3434780550cf6 0x1342033c0650036 0x13a4112406b8bea))))) (q (q (q (q (w 0x1a1c348825507fe 0x129425383eb0d12 0x1a1433d83f70a7e 0x6743f2408d85d2) (w 0x8c40ea81d3004a 0x6941fe81db086e 0x135426885110a1a 0x169437785f50c02)) (q (w 0x1a44192867509d2 0x19240fb8089043a 0xd0c33d808d0a7a 0x6c346867d05d2) (w 0xd6c1b4863100aa 0x85c33d8685049e 0x19e032868f00ce 0x190c32483a503e9))) (q (q (w 0x1f3c31882170222 0x14405e82b8811b 0x190c32486250112 0x85c07781110232) (w 0xba43e78631069e 0x17e436b81ee816f 0x14d434884e909a2 0xa241ff82df0626)) (q (w 0x12ec34486870fa6 0x19ec29f84a5094e 0xf4c1f9801b0d1a 0x33e0748648817f) (w 0x93c05b80bf0cf9 0x1a3402a867b0d0a 0x1d2c2d440b78036 0x95c1ff832308be)))) (q (q (q (w 0x1a1c05fc2e90512 0x11f42448689028a 0x15404686910a6a 0xc641a1801b0d1a) (w 0x2dc1ad867d07ce 0x19c33d8685049e 0xfd2032c68f00ca 0x1540ae806787a2)) (q (w 0x1aec157408d87a2 0x1a1a05bc2570d72 0x19ec3c880b70b5e 0x13a405bc39304fe) (w 0x1a42074c2b50d16 0x1a341fb80e903ee 0xd6c33e83430036 0x1a14127808d061e))) (q (q (w 0x3a602a83d10cf6 0x1a3427482c3016d 0x1a4205bc68b0d1e 0x55431280b70efe) (w 0xc3c18c867d01d2 0x6c046834306b6 0x15433d8685049e 0x19433f83d10d1e)) (q (w 0x2de17887d2811b 0x19242cd80890e19 0x3a61c9827f055e 0xc8c2d486d7019d) (w 0xd3c12b80e905be 0xad431880b70cfa 0x19ec03383f30f9e 0x19e1e881450d0e))))))) (q (q (q (q (q (q (w 0xfdc15a825701d1 0x2de1e881450d0e 0x22412b80510dd9 0x3bc0aa86250c92) (w 0xe5431880b9016e 0xd6c18783690cfa 0x51434380670686 0x19ec342824f011a)) (q (w 0x19fc1e8868f00aa 0x1bc392406580ca 0x120c240869480cf 0x2de0f5822c811b) (w 0x192410b821d0cea 0x3a60cb822e819f 0x3aa067c0cf00c9 0x14841d280bd09ce))) (q (q (w 0x85c08881eb0c86 0x1c1433d853d0c92 0x129416e40eb8cfe 0x19f20aec3f30a7e) (w 0x5741e980eb05d2 0xd9c02a801b0d1a 0x55433d8685049e 0x3ae33f8065019e)) (q (w 0x1a4410b84fd0331 0x1a14127836701d6 0x3ae03287050cf6 0x19f42cc82e900d5) (w 0x139c189813f022a 0x12f4343851d07fe 0xfcc29f82dd094e 0x93c1b3801b0d1a)))) (q (q (q (w 0x3b200dc67b0d0a 0x190c05e84fb0b62 0x85c04480510222 0x6c1e9867d0c92) (w 0x18943e7863101de 0x33c032805502aa 0x6e07586890cfe 0x6c34884fd0a71)) (q (w 0x19ec342824f00aa 0x12f4058401b80ca 0xfcc0ae82dd0f22 0x6c1e8853f06ce) (w 0x93c032805502aa 0x6e067867b0d0a 0x127a02ac257083d 0x17dc2d9406580f2))) (q (q (w 0x2c63d1837e80d7 0x85c33a81e90f39 0x1a1416840cf843a 0xf1c1e4824e81d7) (w 0x12e40a5850e822b 0x11fc295413f888a 0x131c13b84c282bb 0x7be25486ae82eb)) (q (w 0x13820f9c40708e5 0xc412e41f589f2 0xf72018c2b3055e 0x89629781f78da2) (w 0xe620aec4e902b9 0xcaa11ac0c90522 0x11ec0268177048e 0x136254840703e6))))) (q (q (q (q (w 0x7ce21a8273085d 0xcfa12ac45307b9 0x30c104425d84c2 0xb8213bc16704c3) (w 0x1312157c39700ee 0x594104407980f2 0xb460d881d28573 0xf7a16cc5650561)) (q (w 0x164c37f42f38756 0x7ac11540318062 0xbee368853085eb 0x93a181c3430a41) (w 0x972187c36306ba 0x9c4012425d812e 0xdac1274025885a 0xabc1c9431d86e2))) (q (q (w 0xd6e0fe8522855f 0x840a981cd0285 0x14ea0a1c33f0862 0x12a404541538922) (w 0x109422e8160839b 0xdae045847886d3 0x6a1bbc44d00d1 0xaea1bfc2490496)) (q (w 0x6a407543b1825e 0x27c0eb81d5027a 0xe0a1dec16702ca 0x37a1dfc3dd0dba) (w 0xcb400c40df85d2 0x101c2548271004a 0xe4a00cc67b03de 0x93a012c2a90546)))) (q (q (q (w 0x125c29b41ef854a 0xf1e1c68478865b 0x1f9a1f1c3fd08f1 0x111c06d43eb8362) (w 0x40c1ef43fb889e 0x1de425b4407859a 0x10b635983dc881b 0x3aa121c2430b21)) (q (w 0x139c271444f833a 0x12cc3bc83e088a7 0x110c1a383e08927 0x1f2c2fd43478592) (w 0x127e12582fe893b 0xc92250c7790971 0xba419144a385d2 0x13061d982ae897b))) (q (q (w 0x113a262c13906c2 0x7ec291444f832e 0x136628d822c83f7 0x12e426dc1870455) (w 0xafc1f085c10a96 0x146c21b83430d16 0xbec1ee44df81de 0x137c26c42fb8756)) (q (w 0x1f6434644d98d02 0xc7c0ad809889bf 0xdaa04cc4d904f2 0x5cc15885af04fe) (w 0x18940d1864900a2 0x1fc186436b821a 0x139c0da808d05ca 0xd74318851f0576)))))) (q (q (q (q (q (w 0x1a0c06f867d06ca 0xd0c34886690cf2 0xcbc0cf407f8d1a 0xaec1c981bd0436) (w 0xc3c1ae828f0a3e 0xc20cfc6850cf6 0x19f412b832305c6 0x10ec03f867f033e)) (q (w 0x1a0c2d78687087a 0x1a2424083430cf2 0xeac346869108fe 0xaea018c2bf0d22) (w 0x67e28f807f8632 0xc4321836b025e 0x16ec37787130b7a 0x11fc344847d0972))) (q (q (w 0xf842e0854b096e 0x61c1a1822d01de 0x1a2c34882bf0456 0x86e3ec87068063) (w 0x1f6410e81d30ce9 0x3ac0a882e58c92 0xc8e27a830d8436 0xc611580310a3e)) (q (w 0x4340d18131033d 0x1dda197c22d0456 0x7521aec2cd081a 0x8740b38675013e) (w 0x6f408983730c92 0x5cc28f80eb0346 0x91c150808b08f2 0x8ac19783cf0b5e)))) (q (q (q (w 0xc5c1d88317045a 0x11fc344851f0646 0x17042a584b708fa 0x3bc01882bf07c2) (w 0x1a2c115822d030e 0x2641a186810d22 0xc8e15d851e8063 0xc2112c3ab0449)) (q (w 0x1bc04d403181ba 0x74c0ea83310042 0x44c324821d0cea 0x4c40de81a3040e) (w 0xc34115432f825e 0x8ac116832f0576 0xc406e851f0632 0x84434a40318132))) (q (q (w 0xb2422284ef061b 0x12d42958531058a 0x16f42a586fb096e 0xeac0da83dd0b82) (w 0x4340ca864301d6 0x1a0c1ae86250336 0x3bc0c386690cf2 0xe9c109852e836b)) (q (w 0x774095808d0afe 0x1bec3538511027e 0x17042de85bf0a96 0x189431882cd0eee) (w 0x1a0c066810d0216 0x120c11186690cf2 0x4fe07784e9068e 0x134c17381c5023d))))) (q (q (q (q (w 0x172c2be812109a2 0x47e0468547084a 0x1ae4288820f088a 0x1bec353852f0a1a) (w 0x16ec2de85bf0e6e 0x4fc32183ab07ba 0x19e434184e9068e 0x120c23f80ef0cd2)) (q (w 0x4fe0a881a28243 0x716086821b05ca 0x18940f081130c61 0x13bc16482cd011a) (w 0x1ae428984b909e2 0x1a9c00c86870872 0xf742e085bf0a96 0x1a340e286430756))) (q (q (w 0x6d423f86890242 0x8ac116818701de 0x1a2c33486790d06 0x6634786810686) (w 0x177c07581950c49 0x33c33a863103c6 0x33e3248159043a 0x152c0e2c2bf0971)) (q (w 0x118414381608437 0x13bc04687a6850f 0x1444222844309e2 0x16fc2a586a70a26) (w 0x19a433c86830b82 0xd0c067c0cf058b 0x8bc0c3868b03b6 0xb9e16284be8593)))) (q (q (q (w 0x61c16486430756 0x1a2c0ed8343045e 0x14c425785128593 0x16fc37d86a7058a) (w 0xea4298432f8b7a 0x2342bf858f0426 0x13bc0b5812b0a8e 0x3ac222844309e2)) (q (w 0x78c0f385130a22 0x16fc33a86fb0d4e 0x19243bb821d0b7a 0x1a0c066810d0c4a) (w 0x76c11186690cf2 0x16408d412b81de 0x5b4224857b0326 0x13bc04682c50a62))) (q (q (w 0x1444222844309e2 0x16fc37d86a70a26 0x190c1d584bf0b7a 0x76c16480af0256) (w 0x264018868f0032 0x1a2c33486790d06 0xd0c34082230d22 0x1114221811e8033)) (q (w 0x143435c8211041e 0x14bc0ae852b0a22 0x1bec2dd873709d2 0xc62df86a70b7a) (w 0x16627481210a55 0x26622281e10a25 0x9fc02682870d11 0x1360c98045053a)))))))) (q (q (q (q (q (q (w 0x152c29184370389 0x61c07783dd0b82 0x840b38066815f 0x1a24102820703aa) (w 0x1a3423f87d905ca 0x2bc3478059036a 0x1bec324821d0cea 0x8ac07783dd0b7a)) (q (w 0x1a0400c822d0d16 0x86c2e040598d22 0x148c21b80678f52 0x14ba057c18701de) (w 0x1114285808d041e 0x152c37d84b9096e 0xb341ef85c10b7a 0x1e7408986430c4a))) (q (q (w 0xd441aa83570c62 0x8ac0c380af0d1e 0x3bc33486790d06 0x64116868b00b2) (w 0x6d202cc6910d02 0x148c34783570242 0x5cc34681a302b6 0x31410382090fb2)) (q (w 0x43408586310456 0xe7c1d5867f0c86 0x1a44345822d00b2 0x1a3a00cc0190d02) (w 0x8bc0c380dd05ce 0x33c347405983b6 0x190c117818703fe 0x76c34580590756)))) (q (q (q (w 0x2be0f4870480b3 0x37434783570c62 0x69c026405980b2 0x172c2c7857b08ba) (w 0x151c22484250d0e 0x10e422184b109de 0x1444346814d095e 0x5b4018820f0a26)) (q (w 0xb1432187330d4e 0x4ac2dd85c10b7e 0x19e434183dd065e 0x88c348868b0cd2) (w 0x37434780ef03b6 0x1a44340801900b2 0x1924078868e809b 0xeac321812b019f))) (q (q (w 0x6402c868b009a 0x33a026c6910d02 0x2bc318804d06ae 0x48a00cc6810032) (w 0xe0a026c02100e6 0x120425b40598512 0x2be062820880e7 0x33e25e82e90e39)) (q (w 0xe0a06ec4c1049d 0xde2078c4650aea 0x8c208fc3750492 0x812090c19b03f2) (w 0x16203ac20900ea 0xaa423b40598db6 0x49e03881268257 0xe6c1cb831103dd))))) (q (q (q (q (w 0x69e353850e8327 0x8aa0dac72b0d45 0x9cc19f41c5832e 0x1cec29641ef84f2) (w 0x7fe2a1815c83f3 0x10602080430e7d 0x84e23a82a308f5 0x15e02980570c41)) (q (w 0x85a10dc2c30971 0xafc249421d8456 0xa1e0b284788447 0xa7631c80f90ca9) (w 0xe7c31f80f90ccd 0xafc1ed83e1053a 0x12942468474853b 0xfe406c83cc858b))) (q (q (w 0x61421142c987e6 0x95c38986a50566 0xb9610f84de830b 0x60b080010af1) (w 0x6c416f83c1040d 0xe7429d41618f0e 0xcbe32d801085cf 0x196c0068007081d)) (q (w 0x854158432f865e 0xd243d042158706 0xd1e0f4864a867f 0xc461c5831105b5) (w 0xd463ac86c50561 0xada1aac2c30512 0x14ec1b2c5370636 0x143a1bac66706d7)))) (q (q (q (w 0x20c2f983798e8a 0x19940d281b10cc6 0x7e60fc850e874f 0x199421c83a70409) (w 0xec616186208753 0x1b221a3c347042d 0x80417c43c184ae 0x1ac1c143cf89c2)) (q (w 0x10b4288406b89a6 0xb04144829687b7 0x10360f98262852f 0xd96248836502a5) (w 0xada19fc2e9067d 0x1b340b444258ea2 0x10f61d082968877 0x1c9a212c42505d5))) (q (q (w 0xf82224c133091a 0x6341ae445d857e 0x7be0f7834c88cb 0x8e2241c4a90865) (w 0x8141e7814108de 0x124e0d8876b0a7e 0x12be16f83430e85 0x12c625284a70471)) (q (w 0x95c16180530ded 0x12f612b879a80a7 0xbfa25fc6b10945 0xd1c11644c18552) (w 0x40e081843c89b3 0xd5c08085f307b5 0x10f633286410cc6 0x130629b84c10a71)))))) (q (q (q (q (q (w 0xfdc1a1839d03fd 0xaaa0ffc4e907f2 0xd7226fc3d107a6 0xf2a279c357020e) (w 0x45415286e10772 0x9e40dc44f58636 0x6ea0dcc51f0a42 0x6e415d83190492)) (q (w 0x6dc14d826c8377 0x14ac259816d0296 0x2320a5c4b50a5a 0x5b60f081dd06b2) (w 0x6de32983490d6d 0x6f43b2803b040d 0x13e621c84b484db 0x14ea152c2a50795))) (q (q (w 0x195227ac53709ea 0xd1c14b811b0776 0x8bc115839d01de 0x85c32f80570a76) (w 0x195c0ba84a50c92 0x65c10b41758c42 0x125c16a82d702ea 0xa5e1e8879082eb)) (q (w 0x196c328817509e9 0x129c1a64175892e 0x192a16bc4c70996 0xa2432a434d8352) (w 0x13ee062864089eb 0xec20bac175098d 0xfde15a83f70232 0xac0544501873a)))) (q (q (q (w 0x8ac2a381db0b1e 0x18a0c7c187031e 0x35c06984590a02 0xa41d2865507a2) (w 0x53e0a784b48a03 0x156c22b82c300c5 0x14042f8814f0152 0x34c29486610052)) (q (w 0x1362014c0d701aa 0x17bc25b40a9822e 0xb2c01580630aae 0x18b401485470b1e) (w 0x35c108820f0152 0x19141d780d3075a 0xd0c33086590c9e 0x1cbc34040298a52))) (q (q (w 0x18e0f585228057 0x34e1a4834f0c75 0x34c31e834b0d41 0x1a741ab863681a7) (w 0x92412582dc829f 0x53c34f42dd87e6 0x9cc12740d381a6 0xa341c583b30676)) (q (w 0x1f4a0a7c3d107e6 0xbca146c33b04e6 0x42c3108641059a 0xcba179c0ef0226) (w 0x135a1d9c19d032e 0x115e17484a3093a 0x34e1a1852301a5 0xb4a0fec1fd0459))))) (q (q (q (q (w 0x8fc02642418482 0xb4e03b8310809b 0x7f2090c1130241 0x4424541fd8216) (w 0x106e20a841a8623 0x1e421b2c13106c9 0x1d4c0c9448b8dce 0x608e80008327)) (q (w 0x11220dcc72b0371 0x104c0464449825a 0x1046208843e811b 0x131206ec3d101b9) (w 0xfc149441386ce 0xc4221fc47308ea 0x12942244311826a 0x104e1e884128893))) (q (q (w 0xbf610082fd09c1 0x131631282c10d01 0x8aa26bc6d507b9 0x106421f44e183c6) (w 0xbb439e424d849a 0x79c0f180ea85db 0x105c20c84c2887f 0x10bc0f9831e882f)) (q (w 0xc7e15f84bc83e7 0xb0c32b81190c41 0xe841df4419857e 0x10e428f86648743) (w 0x71c15943bf886e 0x11d4109832a838f 0xcae20684348427 0x144a206c35707b5)))) (q (q (q (w 0x125c0ba442d885a 0x1406189833c82eb 0xb66076828905b1 0x1c4281c06f040d) (w 0x141616086b480e3 0xbd2283c3e90289 0x67417a450b832e 0x7ac395834d0622)) (q (w 0x3aa285c64b0a16 0x14fa28bc3b3043e 0x2b4281809b0662 0x67406d84a7045a) (w 0x841fd806305ea 0x7ac28581d503a6 0x87c20743fb8c96 0x1ca40b383bd0a17))) (q (w 0x81a1dec64b03c6 0x110609887290882 0x1102285c50b0e49 0x4bc06d809b077a) (w 0x75428181d30042 0xef61a6864b03c6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19948973322278186973741062),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1135039062526664750),(13,123708749971502),(18,1067475172176052429),(20,326708461183243142313704913591571707043857),(21,1117015867252219950),(24,480499473734255572127530993747382554083357),(26,129660024460957366941220875),(32,16616688715103144019930474951534026758),(38,116009685147786),(39,1504258905759424519),(41,34155954829757057471791121),(42,1612345848116297815),(43,9664061455),(44,1860045476150861850),(45,896317493198766215),(49,1121523865061171383),(50,126457998663827),(51,4169432588352093552672),(52,1121523865061089449),(53,287236849347498364010905354266),(54,121508115734677),(56,1237139),(57,13577366650331427610672),(58,1392787),(60,1728659),(61,3122240455364105195389349438561857214248787978),(63,1135041812513890484),(65,1089999759597133854),(69,16242229475),(70,2535581007851665260734022372622370),(71,101167351931027),(76,13872496541112807530521),(79,968374535333167150),(84,15101075609),(87,14698234013),(88,35063091961364546388115530),(91,136902151168160),(95,34760602292582301121052759),(103,34760011924706101771681818),(105,8560298174177856389209),(109,126455112851590),(110,4908907692751776367114646720151746),(111,12618090917005437370455),(112,15100813469),(115,828762948696940713),(116,132504104575136),(117,98967590600750),(120,32342381650910975959056410),(127,8892357587952331268290),(129,3948040130967424344078),(135,1657386792527462417),(138,9335079443521531822237),(143,1117015867454570648),(144,106114214731921),(145,873790146729820294),(146,873792345753075846),(147,873796744135131270),(148,124804368777350),(149,8781708646507972477098),(154,107214464712872),(155,139104933011692),(156,9187505493132019597506),(159,1080961228892070032),(161,574474002033427431583712329913),(162,16175128798),(165,34714767393885933500583382057903757640672481845282),(167,4726366006318911342307970383364251),(169,139103993299117),(170,15100813457),(171,37783212016548399215509552),(174,114852565094406983399596124),(176,12766241397973556355146),(180,128654404575370),(182,170161290326087664951897333753144326504473),(183,3514715),(184,164715443065075300034506988143020549177378),(186,9335137999660925689886),(194,15237479035876024123439),(196,13577348635934796931113),(197,101167352135815),(199,14061891058389487473187994570358876825008928151507081999056913),(200,869295345343209622),(201,68916963058805820916039834),(204,1121530462130938039),(207,76171514204269013099806900),(208,16711622839),(211,1896081971361939512),(214,999919527894007947),(217,1089971177462849682),(218,15369437304),(219,529874911100267618438054412318),(220,9187577558973266985127),(221,5111783787408652626005323712725159),(226,132504104665261),(227,203964776235022),(230,133056947904739),(239,4169450606598088638534),(246,100616656593031),(247,74961998034795331998515350),(248,1504246260704731153),(249,74962256325246109491724454),(250,1139544311555596466),(251,1715924790516842528),(252,37783396497499936803749944),(253,1121523865061171369),(254,136902150955161),(255,37389040591414187583987486596996620344),(256,133605831123122),(265,76171182144862937689718954),(266,3394610781114079592462),(267,192),(268,13208413754460270542886),(269,1657386792259026961),(270,1507504),(272,1783460640435060766),(273,4169450606599229603872),(274,37783211944479808718897181),(281,12027736550504451858438),(282,1058466873409683595),(283,1711498158918238300),(284,15705358563),(285,119311374540934),(286,72241730450702581410390176),(288,16242262243),(289,12064621030353373036610),(294,1071985919300223194),(298,29319845722928921511723030),(301,27808651554922487624187926),(302,8523395679932774801543),(304,11409793163),(305,117661167575174),(306,648580475258544174),(307,126458200121478),(310,16443154571),(311,999917328803635350),(314,1085498366644265136),(315,15771869323),(320,12765628834750780399645),(323,1062978719843958957),(325,299616249518986732073845473305),(326,70428415494743934782554306),(329,119860459298954),(330,128656552321162),(331,70730462473201304657821890),(334,106394770266968806222733400),(335,12654610566797003505678),(338,8265136760400524222620),(339,29319845686892974311727121),(341,981902380739747986),(343,73148203431966121018425546),(347,1117027414004367540),(348,15772000410),(349,1135041812513849524),(350,1896063827473743894),(354,1085496717980573866),(356,5111724360241326109880550195560603),(360,133603012305062),(361,133055739748507),(363,74962293209714411527602344),(364,264946674421090795667916505102),(365,1089990970819895442),(366,72543851211630997833162896),(368,1089988771796639890),(370,12013420575),(371,16980475997),(373,1135043461982863540),(374,156546505898356639173873874174679359504390),(377,871568124268244830591187165214),(378,136902151168176),(380,1135043461982617785),(381,37782916796574629366071325),(382,9298276039463032750258),(383,1080994218401956012),(384,1117024664621465768),(385,136905573728345),(390,170157800514327138535910292746713447022621),(391,9187505488733838868674),(392,1026919683100868776),(394,1080992019110232232),(398,9187505488733100589209),(399,34155954870290006558375958),(401,76171514204269012764262580),(405,8781690634858845749382),(406,139104597450925),(407,98967590600734),(410,1135039063399416012),(415,299616249703458678613349761050),(418,1067476821644869837),(419,1515673),(422,1482931),(424,37783101309046965628436494),(426,37783101309053011197304846),(429,1121523865061171353),(430,34156139337730741036646417),(431,8412728726839155589314),(434,1139547061408850093),(436,247603725590029681966163705866),(437,1139547061408858292),(442,9150675061424213950494),(443,1121523315305275561),(444,36574286205938771480215602),(447,15101239342),(451,1103514963975757970),(464,29319808829433623911571482),(467,5111781309108619257439356522528798),(468,5111781309108619216911907678519326),(472,79172421165086),(473,1085473625149415454),(476,9335079443522806939842),(478,12953493656),(479,9002839832431151603742),(480,34156139369264188121342032),(483,71335294344912791315759259),(487,9298276039463032791218),(493,36574286124867380446691360),(497,1062978718233084003),(501,1094501165637755048),(507,68010268698589646595694622),(509,16712081601),(512,1053948428026208394),(513,68916963067816319242608790),(514,1117027414004408500),(515,12987016787981905403921),(516,136355885244595),(517,65),(518,36574286124867378299011097),(519,80273610948638),(520,2454431560583041301546289728946210),(521,616567287988934789903635005634),(523,132507124932784),(524,869283246352506910),(525,8929296118144344219787),(530,1117027414004564148),(534,36573843403009611417452576),(541,1139544861848199306),(542,5111781311525474403186864887676953),(543,869296445190406190),(544,128655142854834),(548,9150670557278186635437),(551,1085473625149415470),(553,133604757094517),(554,14647165183078376472610),(555,34760233285634986286137366),(556,3547409),(557,3547417),(558,1585329197751664672),(562,34156139337730740969537553),(565,3350797),(577,1058473471284658342),(578,1080944184179867760),(579,1116972981198831736),(581,8634076146574324023500),(585,623996742166765286215216447623),(590,3039575),(591,1080994218402029740),(592,1589832797848731696),(593,12618090910408166268950),(599,65592010785092072462811186),(600,16175194339),(606,31133418919791602235080726),(607,284755528881373903497283764246),(608,1139544862251368620),(610,123154966650926),(619,1932097572630626336),(620,12953321625),(621,12953518129),(622,20106865608529699711243525526577840162),(623,1013432525933666450),(624,106115154485424),(633,36574175493945280184918033),(634,119853948690462),(636,13577348635934797389872),(637,120406925361180),(640,9039904513996642492566),(641,11946614931),(642,36573843402989816449802257),(643,1085494518890504353),(645,9799024774),(651,8892199937224012562600),(672,14351864145614343323654),(675,15089887040847405711394),(677,3481969),(678,3547423),(679,1860050425496748082),(687,3023135),(697,15973753047),(707,16175161566),(711,15052993570294320398402),(727,15772475614),(745,34156139382775536759210026),(748,32342381650910976496189482),(761,1135043453391888414),(763,3449203),(791,684627416971264024),(805,182),(823,1008886590141939808),(842,2028448957264014187371642338213922),(850,3383655),(851,3449209),(853,3088753),(854,1697919188905623600),(859,36574286124865180886564896),(860,13872496542763753201752),(864,3481959),(866,3023183),(869,36574175493949131160223792),(870,139104596893867),(874,3514721),(877,3383643),(880,9335079445721964413122),(882,1139531664957218976),(887,3383639),(892,2892119),(893,3416445),(895,14315123807345938333762),(896,2072805),(899,106115221569709),(900,1458315),(901,122060220686486),(904,1094504467595583658),(905,3383631),(911,123708011643033),(912,123708011634841),(914,80273610948654),(915,614091106047893552814687125672),(916,12282405034),(917,16711983288),(921,3383659),(922,8265127721861362417808),(923,3383667),(928,1630414672786972770),(933,3481963),(935,106115154444457),(938,14020088508102268911676),(940,13577366650333239574576),(943,8412710712439907877058),(946,16443154602),(950,1013431976446238880),(952,20771641895409547508742027653908070434),(957,16308953242),(959,139104597319899),(963,133605831098551),(965,8302034753246612430993),(966,693282995252667918627511648273),(974,106115221397657),(975,12765709902292852490266),(976,29319845736440270149648410),(978,134156727894199),(982,3579064711052293357600),(989,16308953258),(990,126455716831366),(993,1098931641634218030),(997,3514711),(999,15100813465),(1002,1697919189174255696),(1011,1035929081647349928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xef4055826d0381 0x74c28180210a16 0x78c116834d03aa 0xed429d40ab8c96) (w 0x76c227822a8383 0x1f0c1ab84e907b6 0x1a3c33f86810d22 0x9b6175868d0c62)) (q (w 0xd5c1cf81db07b5 0x195432b822b0be6 0x198c333862d0cca 0xfec136821f0766) (w 0x12241b5426d8156 0xbae05583fb04da 0x1d3a1a6c4890a75 0x105400383b3833a))) (q (q (w 0x304285834d05fa 0x814103816501b2 0x42c13b82eb0362 0x3bc05583fb0c96) (w 0x1bc0c880108217 0x8140b281670196 0x192c0d882fd082a 0x64608580ab07f6)) (q (w 0x145a17ec09303a9 0x65e0558197033a 0x1c00680110a15 0x113e04f81d6877b) (w 0xae2281c1970455 0x79c13683bd0322 0x2ac3258503068e 0x3bc2528197082e)))) (q (q (q (w 0x131c27b82a48323 0x14dc1a6834705d6 0x42c0c8822b0912 0x42e07784a5032e) (w 0x1c440c8c41b0195 0x123415c82c500ea 0x79c1de81650892 0x105c05583fb0c96)) (q (w 0x42c08884a5032e 0xef2085c1970456 0x42c11880e903ce 0x2ac32584a5082e) (w 0x87c197410b832e 0x79c162c43f054b 0x2ac325823101d2 0xb1432540e9832e))) (q (q (w 0xa2c17242318156 0xfcc1e982050cfa 0xf3400d83a504ea 0x5dc24b84990d22) (w 0x190c07f80bd098e 0x19ec099811106fe 0x135a13ac21f0cfe 0x144c348860b073e)) (q (w 0x13242638437092e 0x13a41728204858b 0x5dc24b869105d7 0x1a9c28984370986) (w 0xad41f086b70b7e 0x9d43408357058a 0x19fc34781db01de 0x9d61a3821f0c62))))) (q (q (q (q (w 0x1b6c29b816104d9 0xf8435b85bb09ce 0x3bc32582b50976 0x12c4074834703b6) (w 0xf2c29d826c858b 0x189436d810d02c2 0x92428985050c02 0x132c16b8437048e)) (q (w 0x12c40ed80ef0c96 0xd1c3188357058a 0x42c34482890d02 0x65c074823104ea) (w 0xfec10f868f0cfe 0x8140d8826c82c3 0x192c0b08177092e 0x3a4118834701de))) (q (q (w 0xd7c145867c82c3 0x1a4416482e5074a 0x125c24c8209040a 0xdfc07f853d02ee) (w 0x19fc05e81330cf6 0x139c0d342c5843e 0xf3414085370b66 0x91c13c83f3073a)) (q (w 0xb1426582d7086e 0x4441bf864301fe 0x18c413a853d02c2 0x19ec34786890cfe) (w 0x42c0cb83fb043e 0x4cc074834703b6 0x58c06541618462 0x69e103820500f2)))) (q (q (q (w 0x109425881b10f0e 0xf3a0bac53702ea 0x57c07842758362 0x3c610382050172) (w 0x7bc19e83f10995 0xba432980f10396 0x198c2f980b105be 0x197414482750106)) (q (w 0x197c29e84b1094e 0x131c28387268163 0x5d433383a50162 0x190432a81330c96) (w 0x16602c86128163 0x6c433185f30a56 0xe9410482050172 0x11f40bb84970cce))) (q (q (w 0x192c08886410162 0x8c407481970156 0x19541fd810b0cbe 0x69c27140b182c2) (w 0x2e43d040f18362 0x6c4271820705be 0xf6c273832d04da 0x42e07480ef0c96)) (q (w 0xe7c33384970a75 0xd5c32a810b073a 0x18b41fd86650cae 0xd1c11881610162) (w 0xa9407540b183b6 0x65c058822a8217 0x2c60cb864b0e9e 0x58632e821f0d0d)))))) (q (q (q (q (q (w 0x5d6333821f0d21 0xd2431687cf0cad 0x114c0db41a7869e 0x131c1ea838f056a) (w 0x14ea0dbc1b10a7e 0x12c413a87870716 0x81c1028177036e 0x6de33281db0362)) (q (w 0xeac310810d0c81 0x17cc35b83db0582 0x19941ab81db02ea 0x6dc33183470c5a) (w 0x2c428181e70462 0xfec0cb80e901de 0x109419641ef8c96 0x6dc0f7826d892e))) (q (q (w 0x2c407781970156 0x192c0f3823101d2 0x812055c50307f6 0x83c20841b782ee) (w 0x1444296828306a6 0x1d2c300861308be 0x17cc26985f90e6e 0x6c41d386630106)) (q (w 0x11f40bb8205034a 0x1994322864f02d6 0xb3c26541ef8cbe 0x3241d3804b086e) (w 0x464104820502fa 0x11240b0817503de 0x19040cb83d1028a 0x18b405586570222)))) (q (q (q (w 0x3a40f38231068e 0xfec058850303b6 0xa540c942818c96 0x10dc26582d5059e) (w 0x64e1e883a70406 0x194c2688257038d 0xb3c14b82f105be 0x71e15a83ef01fe)) (q (w 0x180432986a500a9 0x10dc13c850f029e 0x240e384cb05ae 0x64c10380c70a16) (w 0x20c2f9828102c6 0x5d40f782750cc6 0x18b4332813303b6 0x8e40888641068e))) (q (q (w 0x5140b083fb0892 0x79c11883d100ae 0x192c0cb80b10a06 0x87c05586570232) (w 0x125c0e0405581d2 0x87c055865700aa 0x140c0f382310162 0xa3433e40558c96)) (q (w 0x107c268825705be 0x143c30086a50e6e 0x9d434683ff09d2 0x9e41f983b502ea) (w 0x132c16b8689086e 0x3fc224823902c2 0x65c1e8837f028a 0x8c409981db0162))))) (q (q (q (q (w 0x19ec325850303ce 0x2ae1fd80550d1e 0xe3c07fc45307b5 0x8e432181450756) (w 0x8141e780c502ca 0xd5c0ed81b1040e 0x53e1a386310d1e 0xeac321810d0989)) (q (w 0x1a3427486b707b6 0x2c40778175029e 0x79c11880e903b6 0x2ac34083570c96) (w 0x15431883fb0d1e 0xf6a0a7c503068e 0xcb40c9c39d09ce 0x1a041ab814f0a76))) (q (q (w 0x3a40ed80ef0156 0x1a3c32581e70462 0xd1c02a863107f6 0xeac1ed40ab8a06) (w 0xcc000414f86ae 0x3b4230845f010e 0x17f42fc854d0e96 0x5841ff805109a6)) (q (w 0x4641e88625028a 0x13a400b814f0d02 0x694172850b0c86 0x5d405c80c50192) (w 0x82410280750d12 0x11f40bb848d092e 0x19e434786310156 0x8c40b580550c92)))) (q (q (q (w 0x140c0ed834703ce 0xfec07480ef0162 0x12bc01240018c96 0x143a012c3d1068a) (w 0x58421c82c30faa 0x14fc01283350952 0x9623e868b07a2 0xcf435383430a21)) (q (w 0x14ac33e861907a6 0x19fc16d83a50516 0x2e40d281cb004a 0x4104820500ea) (w 0x190c1bf864902ea 0x133408c86250222 0x192c21f817708fa 0xa240288214804b))) (q (q (w 0x15625486890586 0x57413f82870d11 0x180c36d86fb0706 0x58421c850f0c02) (w 0xf4c29f80550116 0xe9405e828b0cfa 0x11e2043c649099a 0x12a4025808b051e)) (q (w 0xae429f817d0192 0xb0c0f8404b82ca 0x19f4343814304a2 0xd0c1a784370872) (w 0x1c4c35385110a1e 0x5c2055c6130c32 0x2c6288850f06b2 0x17402f80a1031d))))))) (q (q (q (q (q (q (w 0x116c161805101da 0x2c4306854d08b2 0x83c06a80d701a2 0x14ac29683ad075e) (w 0x1a24120847f0156 0x21c33f83d10096 0x434584cd004a 0x1a0c334864902ea)) (q (w 0x192c21f816b0cf2 0x18940888643044e 0xaf42eb40258232 0x21433e8461069e) (w 0x1c9424982f708fe 0xff426f80f10d12 0x1dc0af816502c6 0x81c10283cf05be))) (q (q (w 0x12e34682e509c6 0x43458111004a 0xdfc17c864902ea 0x96325843f0a12) (w 0x1760ff82b50eb1 0x1a2423c838d0479 0x1a141e8853f00ba 0xf0c1af40a186fe)) (q (w 0x19f407283d3067a 0x19fc04382e90c86 0x134c16f83fd0142 0x72c172808109aa) (w 0x8241028075034a 0x1a1432480010d16 0x78c04e837f0cf6 0x5ec0bc8173030e)))) (q (q (q (w 0x10fc11781950c4a 0x152c30087370c96 0x72c10240878c12 0xfe43b6801b04de) (w 0xd0c1a7867d07a6 0x8bc0b980870a22 0x192c0ba843f004a 0x14ac06a852c804b)) (q (w 0xb8c135807d011a 0xc9c19280a7014a 0xb1c039407d8112 0x75c017808500f6) (w 0x1a3403e867d089e 0x68c0a3815105a2 0x19a4345822b030e 0x116c31286790d06))) (q (q (w 0x1bec30086ef0c1a 0x1444304854b0c06 0xebc10784dc80e7 0x14ac29684b5075a) (w 0x58421c821a80f7 0x1f2043c5730952 0x21c33e80890f1a 0x11fc344870705ca)) (q (w 0x5ac115818700f6 0x1bbc37d854b00e6 0x1804301860908b6 0x1a2c32585110c1a) (w 0x1a0c33486490002 0x1d62039c6250cf2 0x21c344807d8586 0x8cc0228242810f))))) (q (q (q (q (w 0x184159805f004e 0x143c21c82c300a2 0x17a422c87130d4e 0x192404385f10bca) (w 0x136c33e86790d06 0x1cc1a7835906a6 0x44408c86430c4a 0x5d4000868b045a)) (q (w 0x65421f4025804a 0x1894013c22d045e 0x18c401280ef01ea 0x96324864b0152) (w 0x86c022c55f01d9 0xd8433e808900a2 0xaec28f8199086e 0x1c1c10481b10172))) (q (q (w 0x1c84318837f0d16 0x7ac11680ef0262 0x5cc0ca862500e7 0xb441914087830e) (w 0x286097815102b6 0x68c052c1190459 0x7ac1bf80870142 0x76c115408785ea)) (q (w 0x1924043868f004a 0x26a053c0010c96 0x14fc21983d30046 0x1d6436282b28153) (w 0xb0c02882510157 0x12a434482410862 0x74c0eb81af0152 0x19240a8815b05a2)))) (q (q (q (w 0x1d62054c64b030e 0x1a241618051008a 0xf440c840458952 0x214022853f03e6) (w 0x192c324868b03ae 0x15cc33e40458172 0x19fc1d2828b00aa 0x1140a0850b0192)) (q (w 0x1d40d882e50172 0x434587070412 0x3bc325868f0c92 0x46431281110c86) (w 0x68c0b9817b045a 0x8b408c86250152 0x61c000868b013a 0x11438f8630808b))) (q (q (w 0x12e4165808c808b 0xc342964055896a 0x1a9c35c816d06b2 0x1542f385e90df6) (w 0x77421c83ad075e 0x1ae41a9816c80ab 0x17a437d86a70a56 0x78402a821b0bce)) (q (w 0x44408b86430c62 0x19e43418669045a 0x1140b08439030e 0x1a3c01281db014e) (w 0x192c0ba8649010e 0xb42022c0010d16 0x189202ac3eb02a2 0x940ed8045014a)))))) (q (q (q (q (q (w 0x432580870d1e 0x46401340258c92 0x1a3c0b982ea804f 0x8bc11681eb087e) (w 0x68c0b98072808b 0x1894274868f0142 0x9c0228227030e 0xec026402786fe)) (q (w 0x138c0ea8205040e 0x9c34682e505a2 0x8ac02284e7044e 0x192c0ba8649004a) (w 0x13a402540278002 0x9c0f5843f0d1e 0x11408881170c62 0x19241bf802509ce))) (q (q (w 0x4325868b02ea 0x340088128804b 0xc42013c415000e 0x136c1aa40458352) (w 0x82401e80ca8097 0x10643ac404d80ea 0x63422a822080e7 0xb3425984b7029a)) (q (w 0xcbc0228440810f 0x8b2046c19b032a 0x193404386210226 0x1d54106820f0422) (w 0x17042de854b0df6 0x1964322864b0386 0x232043c47f068e 0x8b4326408d8cb6)))) (q (q (q (w 0xf7c050c0ef020a 0x21e04382bf068e 0x114109813d0115 0x106c23940a58362) (w 0x8ac15c817b007a 0x196c29280a5042e 0x2960b3864b0362 0x36c053c1510455)) (q (w 0xc05284a9042e 0x18b4256865f068e 0x61c21c84a08153 0x2d4115866505e6) (w 0x7c10b865d0376 0x73c054840f0282 0xd0c256865b0a4a 0x6c43168347011e))) (q (q (w 0xca200fc64b0352 0x19742fd82570f96 0xf5c17485af09aa 0xe1c18d82350caa) (w 0x198c29084e70576 0xd2433280a98ca6 0x244049840f0ca6 0x6a400f81d7010a)) (q (w 0xd0c29281a50362 0xafc1a3864b011e 0x195c31680870cbe 0x2d60b38204803f) (w 0x7c0ea8091081e 0x197c1a3864b011e 0x7e32b862d010e 0x32a068c0a10449))))) (q (q (q (q (w 0xdf40478207016a 0x192c3168347019a 0x68c09d81d0816b 0x8ac28581130122) (w 0x59401d80c7045a 0x83410282070c9a 0x198a06ac3470c96 0xb7c18484e305da)) (q (w 0x139c32c86450c9e 0x94c12c802f04aa 0x2140488327081e 0xbec240808f03aa) (w 0x2d432a80d501a2 0x2841ee85bb0dde 0x194c043865f095a 0x192c316834705fa))) (q (q (w 0x2d614881ac805f 0x2440eb81410375 0x6ec25480a481a3 0x6a40d8865b0a4a) (w 0x4ac18e40a58c96 0x8d405a80a90a7a 0x95432a82df0522 0x21404986530946)) (q (w 0x3c0b380a503ae 0x1bbc33280d1081e 0x2841ee85bb0062 0x6c40d481af0cc6) (w 0x197c00f802f034a 0x192c29284ad010e 0x1964322864f0cb6 0x7e31683470cae)))) (q (q (q (w 0x1984017c001042d 0x85a00fc01f0063 0xd1c00f86410f3a 0x73423c401f8c5a) (w 0x1e7c13f808788ee 0x82405c80c50caa 0x1d6425b865f08fa 0x16ec2e086db0a96)) (q (w 0x634166810707be 0x85c00086610c92 0x6540cd8044814b 0x43405ac2290153) (w 0x85c32d80a50c42 0x8aa068c64b0362 0x356325865b0152 0x34406a811b0459))) (q (q (w 0x85c00f809d0cae 0x1bec11b817c813b 0x188430180a90092 0x11405283570a22) (w 0x79c21e86650be6 0x198c04e81db03d6 0x196c32585250362 0x81410b801f0cae)) (q (w 0x754037820a8093 0x10f41ab80fe813b 0x7540ed81eb0cca 0x1904080864b0a4a) (w 0x81c060807700de 0x192c0d7801f0cae 0x7dc0ae40a5842e 0x9d433140d186ae)))))))) (q (q (q (q (q (q (q (w 0x1bec230815d07fa 0x14942dd85bd0e66 0x35623f86650c96 0x79c1978173045d) (w 0x8b4077864b03c6 0xcba06bc21701de 0x74c2208707014e 0x18a06dc2170c96)) (q (w 0x18840ad84650686 0x5cc0468665008a 0x6c4331822b01a2 0x197c23f865b0c96) (w 0x192406d80010cc2 0x7c02480d7042e 0x16c241408d8cae 0x143432e84370282))) (q (q (w 0x840ea405b8d72 0x752068c1b105a2 0x36e010813b008a 0x120c16684bd0cb9) (w 0x66c0ad834b0c42 0x8c04b822b0ca6 0x74c0eb8045010a 0x59c0b2840f01b6)) (q (w 0x35c32d864b011a 0x198400f8049014a 0x23632b82170002 0x5941ee80d50cbd) (w 0x79c332832f06ae 0x35c04681e303d6 0x4330804902be 0x7c32b864b042e)))) (q (q (q (w 0x1140f281d2803f 0x14fa024c65b065e 0x1b541f0865707ce 0x61c07784b90bde) (w 0x7ac21b82f5045a 0x1064116408d8686 0x40f58661014b 0x35e1aa865481ab)) (q (w 0x6e421480d50119 0x147c0cc80010cc2 0x133c3a080dc811b 0x128c19280090caa) (w 0xd841b386530136 0x179432b86ef0e66 0x196c23f84b506ba 0x3561a180850cc6))) (q (q (w 0x195c00f852706b9 0x35432f85af07ce 0x356056834301de 0xc5406a85370ccd) (w 0x1984273852104f2 0x115c32a40d5886e 0x11dc1fe86530722 0x16bc25484750662)) (q (w 0x190206ec343010a 0x85c0c380e10052 0x195c37d852b0a5a 0x11fc25a835d0bce) (w 0x12b418a80dd0cbe 0x61c13c8343086e 0x824077817b02b6 0x8b4310866302e6))))) (q (q (q (q (w 0xbc33082170152 0x1240bd85370cce 0x694168865b02b6 0x1882014c52103ae) (w 0x5ec05481af01aa 0x75c11681870052 0x7ac11582d103a6 0xa6096865b042e)) (q (w 0x143c26883050295 0x17dc2f286130a1a 0x11842eb87330d4e 0x191432780830872) (w 0x198c32f847f0cb2 0x195c1ab842c81ab 0x139c29c839d07ca 0x5ec11780ef06f2))) (q (q (w 0xea4041853f06d6 0x9040f9865d0872 0x19841a3862d03b6 0x198c0f586650002) (w 0x8140e481a50f76 0x150206ec1e3065e 0x31401a865505de 0x151c1078641008e)) (q (w 0x9a437f858f08d6 0x5fc0c1829b0846 0x12cc183818d0302 0x13542958189096a) (w 0x1a9439b86fb0a96 0x180430186090c16 0x103c0fc850f002e 0x9fc01e86670be6)))) (q (q (q (w 0x11d423d847d0922 0x193c20e84390116 0x5ac33286590c8a 0x195a00bc0b90cc6) (w 0xd3c1ab86530ae6 0x5c32440358c5a 0x134c1fe81f30cba 0xd428886010e6e)) (q (w 0x72406e83650be6 0x8141048075034a 0x4330834703b6 0x1eec33181eb0cca) (w 0x17200bc1e3065e 0x195c088822f030e 0x5741d2839f0c82 0x180c30486fb0a96))) (q (q (w 0x1762023c0010cc2 0xe3c32a83a3050a 0x163c10383fd05be 0x151c0d887a509c6) (w 0x17cc27784f10cc6 0x193c29f86cd0cce 0x5ac33286590c8a 0x139c0b2865f02be)) (q (w 0x144428980990886 0x4330862d03b6 0xd1c0f58665006a 0x19541d2864080bb) (w 0x81c20780c70182 0x19740f981c90282 0x9d4331808302ba 0x199c23f846107fa)))))) (q (q (q (q (q (w 0x57c33280010cc2 0x7ac0b2865f02c6 0x180c37d86010e66 0x78c197801700ba) (w 0xf941ee86568133 0x3bc04c853b073a 0x182c36a853f045e 0x5cc0bb803500ba)) (q (w 0x7ac3328347002e 0x12aa00bc1e3065e 0x1e40ec84e50856 0x195c1da80cb00de) (w 0x6c43bd80d9081a 0x14ec1b584e701de 0x58c0bb843b045e 0xd1c31681db02e6))) (q (q (w 0x7ac33281e30002 0x1024169853880bb 0x1c2c138875e80f3 0x47a04cc33d0682) (w 0x10dc10d40c187da 0x16d413e818d0a96 0x94401686e10c92 0x33c001800f0702)) (q (w 0x188432a80cb05d2 0x198408c877f07de 0x2e433180750002 0x18b4329834f01b2) (w 0x1e404c80c10cca 0x8140e5849b0412 0x8bc29c865b0a7a 0xcbc3dd836b02f6)))) (q (q (q (w 0xd1c0f5801703c6 0x93c12f84308183 0x10dc21c80090cba 0x3241db8513081e) (w 0xcfc2df86550d4e 0xd3c060865707ba 0x196c29c80990ca6 0x19841a3862d03b6)) (q (w 0x1d429e86650002 0x72405c82410cc6 0x8bc077849b0396 0x81403c836b02f6) (w 0x5c02e87bb0412 0x3060f581e3065e 0x103432b811905b9 0x139c15b8533080a))) (q (q (w 0x5ec11780ef0182 0x76c02e87bb06d6 0x199400083470c5a 0x14f40f1832f03d6) (w 0x1eec1b2405d802e 0x122c32a40c182ca 0x180439b84d505d2 0xcf4329834f0a22)) (q (w 0x10140d281cb00f2 0x1eec10482050cc6 0x14e424d817709ce 0x30402e839d0a76) (w 0x19941a3862d03b6 0x14f40f1832f03d6 0xd5c35b405d802e 0xd1407784190cae))))) (q (q (q (q (w 0x76c0bd8335045e 0x433083470c5a 0x9fc0bf8462819f 0xb7c320839300f6) (w 0x152c32a84d5018a 0x11c39987370df6 0x193c30086030c12 0x198423f86590c8a)) (q (w 0xdc0be40478002 0x9741fa840f044e 0x198c2f98665019e 0x195c1a181eb0f76) (w 0x14441a783570ca6 0xea432e8649008e 0xd1c31681db0cbe 0x5ac33280010cc2))) (q (q (w 0x1d410486670a7a 0x198c2f98205034a 0x86a01bc1eb0f76 0x1e2c10c86210302) (w 0xd04385835f04a2 0x433084390cb6 0x194c1fb8184808f 0x43308439008e)) (q (w 0x13ec14e40478d4a 0xd0c02386570756 0x199c0008661068e 0xfcc32b407b873a) (w 0x194c0c282b5057e 0x135416f807b067a 0x182c39b854b0daa 0x10e428786010c12)))) (q (q (q (w 0xdc25486490cba 0x433081db073a 0x694104853d0cca 0x198c2f982050396) (w 0x61203dc1eb0f76 0xcf41f98653056a 0x152c26a82df008e 0x143c30086090e6e)) (q (w 0x192400f865d0872 0x19840ed80370952 0x199c29e86650002 0x17cc10281cb034a) (w 0x1ec0f587bb0cc6 0x197c1e38654806f 0x57417483fd08fa 0x1bec26a84d30a56))) (q (q (w 0x144430086030e6e 0xd1c31681db069e 0x134c1f1865e808f 0x18041f6873703fe) (w 0xaa4150851106f6 0x2641a1831704e2 0x194c19e83410806 0x1ec01b82d3008e)) (q (w 0x198c0d281cb0be6 0x196c3dd8209040a 0x4330834703b6 0x199c29e81eb0cca) (w 0x186c2a5807c806f 0xff413a866302ba 0x11e32f86670cca 0x14ac16582c70ee1))))))) (q (q (q (q (q (q (w 0x179430981890eb2 0x63402384610e66 0x193c00f81190c42 0x7ac33286590c8a) (w 0x199c32f847f0c92 0x195a023c0010cc2 0x4340aa86410756 0x1ccc2f2807280f7)) (q (w 0x4330847f08c2 0x83c35380b080e7 0x10643ac81570bd2 0xff413a86630be6) (w 0x19041d683af00e6 0x63427986570222 0x11fc023807b0c42 0x594324822f0cbe))) (q (q (w 0x199c01b815f02e6 0xcbc0b5801700ba 0x7ac0f186610cca 0x1964322864f0002) (w 0x5e1a3862d03b6 0x85a01bc34f0945 0x79c10b4017802e 0xf140654017802e)) (q (w 0xdac24f82b6808f 0x5c325405d8982 0x1ce1c6804c802f 0x3e004800f081d) (w 0x1ee27e83170a41 0x188416684a1080d 0x198417a8187032a 0xddc2238217008a)))) (q (q (q (w 0x5c29184370cb6 0xab41c1407d8c96 0x1b540b7841f07be 0x134c2fc85fb0d82) (w 0x10dc03e865d0106 0x192c3dd86630a46 0x1f600b80a1034a 0x1f41a182890741)) (q (w 0x14dc27380870cbe 0x1cc32a82a90142 0x4541dc824f0c82 0x3c05c82050cb6) (w 0x8243dd839d00ea 0x1f600b864b00f6 0x21c2dd80830a9d 0x334050807307ba))) (q (q (w 0x1eec3318209002e 0xe7410281a50c96 0x193408487a08163 0x36432a822d05d2) (w 0x14cc05886410776 0x147c329862d09ce 0xd0c13c836306e2 0x192c3dd8663002e)) (q (w 0x1f41ce82090172 0x3641168216819b 0x24405940cf802e 0xcec329834b0c5a) (w 0x2c40648389081e 0x14cc06786410796 0x1484139827b09ce 0x1d432e80cd0a46))))) (q (q (q (q (w 0x6a403687bb05a6 0x192c03d8209040a 0x1f412383d9002e 0x2c6054811a80db) (w 0x85c11682f501b2 0x1b4225852306e2 0x5c32d83d900fa 0x1b610482050c96)) (q (w 0x197c041828900d5 0x139c299865d010e 0xdb429185210896 0x1b841e28655009a) (w 0xe740368657076a 0x1eec33180170cb6 0x2e410281a50c96 0x1ae03a800f0412))) (q (q (w 0x1140bd82f5042d 0x14ec102806d88a2 0x1140ad821c80fb 0x81403e824f0936) (w 0x148c29c84fd0a76 0x3c32580170cb6 0xbd203ec06b00ea 0xdc410b822d0162)) (q (w 0xf6432582050cb6 0x1b5422e40b1802e 0x198404184d30bf6 0x2c41278495091e) (w 0x198c00b865b0142 0x1d40078205034a 0x14ec29c84fd09ce 0x192c3dd865d00d6)))) (q (q (q (w 0x28603e83430c82 0x104c32f80bf0ca9 0xd84151848f0ca6 0xd0c05086570272) (w 0x1eec331865b00fa 0x11f403a800f0c96 0x1f632e806b0a76 0x1f2c17482570651)) (q (w 0x21404b85fb0ca6 0x36c04181d709a6 0x5c32d849b091e 0x148a050c6630c96) (w 0x103c050824f00da 0x2bc32a82090186 0x14ec273865d00fa 0x196c3dd8205034a))) (q (q (w 0x14e427e8075001e 0x1b600b864b00d6 0xba406f849d09a9 0x1b41a1830f0ca6) (w 0x28400786630cb6 0x1d410480c3081e 0x197403e80af0caa 0x1ac29d853909ce)) (q (w 0x192c3dd8205034a 0x2a4232862080db 0x8b417a866101de 0x195c10b86490002) (w 0x112c29183430272 0x192c00b865b049e 0x8c199826280fb 0xddc09e81d70862)))))) (q (q (q (q (q (w 0x123c0228241089a 0x1b403e82470936 0x14e429d84fd08fa 0x81403a800f00d6) (w 0x192c00b865b0f76 0xd841b7809a80d7 0xeac130864080db 0xaea00fc657003e)) (q (w 0x1fa03ec1b10352 0x1d94325806b0f76 0x6e2050c0170a3e 0x8aa058c141005e) (w 0x4014832f02b6 0x2c40e981a9042e 0x28432580170a2a 0x75c036801e8053))) (q (q (w 0x1ac333864b002e 0x85a014c029081e 0x14543258017011a 0xbd2014c0a10052) (w 0x192c10b806302b6 0x1c8400f406d8052 0x8c19c840f0136 0x85c03586670c96)) (q (w 0x194c1748384803f 0xe4404b816f0caa 0x11dc20785fb04fe 0xff4120841b09a6) (w 0x82405c801f086a 0xb4433181d709ce 0x124115817b034a 0x74c03e8249062a)))) (q (q (q (w 0x18c0358199002e 0x85c00080290c96 0x12a00fc53f00da 0x32432f865500ae) (w 0x504213840f08ea 0x8243dd86210376 0xcbc115819502f6 0x5c32d801f0e52)) (q (w 0x18c324806b0cce 0x433080290c96 0x197a00fc06d042e 0x12a402b848b01ae) (w 0x92c18d8313062a 0x61c03e86210492 0xcbc1158707032a 0x1b400f853d0e52))) (q (q (w 0x40cc80630cc2 0x5c01482170c92 0x7e03586670c96 0x5c00f81af0139) (w 0x5c04e401f8c96 0x192a014c64b035e 0x10e401840498e52 0x52a025c01f0cca)) (q (w 0x1ae23f815d0616 0x1b602e817b06d5 0x1ae403586670456 0x1cdc2a586010c26) (w 0x20c26983790bf2 0x1964322864f0cbe 0x198c00f8665002e 0x694024864b0f76))))) (q (q (q (q (w 0x12c0178661040a 0x15c20c806080d7 0x75c049862d0146 0x1ae428781a70ca6) (w 0x17c42f484590d4e 0x11f40778151096a 0x8b402286210c92 0xd940c380a906d6)) (q (w 0x199400b865b0456 0x12432587bb003e 0x12c0178661040a 0xaca024c64d00d6) (w 0xcec02b82510832 0x5ec23a408d8a7a 0x234329409d8426 0x192404e822d034e))) (q (q (w 0x192c00b865b0152 0xd0c330801f0cca 0x135435c82df0456 0x17a438987370d4e) (w 0x7c33280170bca 0x1eec20e808b0cc6 0x198410281a50c96 0x124326806b005e)) (q (w 0x1ae00b822a8093 0x61c05483b10971 0x196c326804900d6 0xbc33082050c96) (w 0x1ab2024c40b0096 0x8b428681870832 0x18b421b834f0456 0x8c04886530862)))) (q (q (q (w 0x5c0a081d7012e 0x12432e801f0cca 0x11fc1ba404b8c96 0x1ac10b408d88fa) (w 0xe9402c815c80d7 0x1954035806d0cce 0x103c06180c90c82 0x6a405c82170096)) (q (w 0x7c33282050412 0x90432f86630052 0x166256864b0f76 0x11ec025803d081d) (w 0x82410b84a90052 0x1974017866100b2 0xd402d404b8092 0x16e32580170122))) (q (q (w 0x61c054810f0c41 0x11f4035864b0cb6 0x82410b84a90836 0xff426985f90a96) (w 0x192c3dd86630096 0x198402c8205034a 0x276024865d005e 0x103c0a0805b03ad)) (q (w 0x134c39b8601013a 0x8140d2804b07fa 0xbc33080590952 0x199400b80490cba) (w 0x1eec3318029003e 0xcfc32940298c96 0xf9419c86550cae 0x14fc0eb84830712))))))))) (q (q (q (q (q (q (q (w 0x199400b847b0116 0x1cc1ce80ef0172 0x824273853901b2 0x1eec33180290be6) (w 0x1a52024c01f0c96 0xac4021829904d6 0x1c4c02f80610566 0x12d42f885e508b2)) (q (w 0x197402b83bf0832 0x5440ad80490952 0x3640228641028e 0x18841b280ef08fa) (w 0x8b429b85390c92 0x8ac0c380a900da 0x1964322864f0cb6 0x13ac27684e7002e))) (q (q (w 0x8140d482090cca 0x1eec33180290be6 0x85c256864b003e 0x1bc207401f8062) (w 0x80c0e981d50042 0x7c32580170076 0x4fa014c2070043 0x411581730152)) (q (w 0xd3c0294031842e 0x7b404b862d0ca6 0x59c254840f0cba 0x198401881d7010a) (w 0x192400081730346 0x8ac0548621035e 0x196c014801f002e 0x106405540438c96)))) (q (q (q (w 0x1974218805704a2 0x57c33385f301aa 0x198411680310cc6 0x68c0ad8649030e) (w 0x196c054800102e6 0x197c00f80170456 0x6c433280430482 0x10c02e864b0052)) (q (w 0x192c0d481b10cca 0x5c11581730002 0x38a021c01f0052 0xd84187811b0792) (w 0x2b400180390136 0x194c029865c8073 0x103c0b480970b5e 0x2b403f80810072))) (q (q (w 0x148c28f83430632 0x1924310815b0086 0x19840b980a90346 0x14f4000822b045a) (w 0x3c0d481b10042 0xc40eb8085035e 0x192c32d801f0052 0x1002007c217002e)) (q (w 0x5c32d80450572 0xa400f8203042e 0xd402940218c96 0x188432480010cc2) (w 0x7b432d82170152 0x197404b8653010a 0x5c0eb80230866 0x6bc207813b001e))))) (q (q (q (q (w 0x1ac0ad864b0052 0xd0c02940318042 0x1974018866500c6 0x25c01186530866) (w 0x3c00b81d7010a 0x103c09d80010cc2 0x840ad8649035e 0x85c03580a90c42)) (q (w 0x86325865b0052 0x7540eb813d0089 0x198400b80a48063 0xcaa01ac2170002) (w 0x20c1e04039827a 0x3c01c865d0872 0x90432d8045006a 0x6c433081a9011a))) (q (q (w 0xc8401481670cbe 0x4010800302c6 0x1424325801f042e 0x192c0d880288073) (w 0x85c00b80a68087 0x10e404185d28093 0x85c000866102be 0x7c01081670cbe)) (q (w 0x13d2025c043006a 0xcdc21b81df035a 0x10d421782510672 0x1240eb804b0cba) (w 0x196c0d48045011a 0x4330800f002e 0x197c01f8163042e 0x192c01c86530a12)))) (q (q (q (w 0x59c0218241006a 0xa6014801f0042 0x75c05683310135 0x1140ad815100c6) (w 0xd610382f5045a 0xec01486650a7e 0x84001800b02c6 0x192c00f800f042e)) (q (w 0x18a005c65b002e 0x1fc291400f833e 0x11a40b440178a3e 0x1c092401f82ee) (w 0x3e431540218022 0x5943dd402981ea 0x10e22681fa8073 0x1eea024c21f0015))) (q (q (w 0x804155404b82c6 0x904218405389ca 0x5ec23b40578906 0x6fc29b405982e6) (w 0x1ae0d581f480b7 0x1fe27e8467055d 0x822040c1770411 0x62041c22b02e6)) (q (w 0x236024808b8002 0x9e41b9409d842e 0x286290851f062e 0x8609a800d0041) (w 0x296008800d0195 0xe6401f846d02d1 0x81c29d84090102 0x2bc1dd80c50a72)))))) (q (q (q (q (q (w 0x3409181d2807f 0x59c02e4007800e 0x294105400d8412 0x1c2409440a58042) (w 0x14e0d880d100a6 0x1f9a055c1630411 0x1406540af808a 0xc4405240058006)) (q (w 0x1e1888006814b 0x814384818b0249 0x2ce03e85208163 0x2e61b581bd0a6d) (w 0xc4205fc1730041 0x316380805d033a 0x1e09a8011000d 0x4609781310345))) (q (q (w 0x49c06480ab0069 0x23c05887010122 0xe2429d40ab83d2 0x8aa066c08302f6) (w 0x12400c40cf868e 0x54406680ea81ab 0x1b433f80ab03ae 0x2c402881b10206)) (q (w 0x190c31280190022 0x4340867b0d12 0x1364089800b0092 0x192c047879d019e) (w 0x292055c217068e 0x296013853d049a 0x2940b2804d00b1 0x14f41eb82fd0352)))) (q (q (q (w 0x62c384850a809b 0x114380809c814b 0xae41c88058813b 0x8ac02680a5013a) (w 0x2ac29e808f0f3a 0x13610b864b03d2 0x7a404980a703ad 0x1a2c015835c813b)) (q (w 0x32055c0490c4a 0x11f4055866f0192 0xd6c06a83d70172 0x29416881d7015a) (w 0x61c0ce815b02a2 0x274116822b01de 0x4b40f68121011e 0x192c0f4804d025e))) (q (q (w 0x3e4319400d842e 0x424316404d81fa 0x84102408f81fa 0x18b204ec701008a) (w 0x187a052c0fb020e 0x296052862101f2 0x10c2055c0a90fcd 0x10ac11c40b18666)) (q (w 0x33e0d48440819b 0x35e06c838b0009 0x29e0e980a70fcd 0x36e2028501056d) (w 0x1940f380d10249 0x1ac3c38021047e 0x1c04255803908de 0x1eec0d882070076))))) (q (q (q (q (w 0x8bc06b81248073 0x26429c40658a76 0x66c055406b81b6 0x75c0a880448133) (w 0x2ae380822b03aa 0x5cc0bb807700c9 0x12c3dd8787040e 0x5ec0d1404b8362)) (q (w 0x1de00882f480cb 0x2be38081c5015d 0x9b2012c0490049 0x4741b440d18262) (w 0x3e0f5800e81af 0xd2039c0730411 0x13cc24240358106 0x563178015090e))) (q (q (w 0x1382010c1770041 0x5cc0b440118022 0x3760f1822c81b7 0x840bb80c50e9d) (w 0xdac3808209040e 0xe1c1a2848a818b 0xed4063877f080a 0x31e06780c506d6)) (q (w 0x1bc02580cd03b1 0x14ec1da80cb0026 0x81c01d816902ee 0x3a009c1b10f76) (w 0x812007c12f02b6 0x1b42488021008a 0x272022c70106d6 0x3743dd822f02e6)))) (q (q (q (w 0x13e435586b8819b 0x38605e829e81bf 0x38e000802501a9 0x18428780a30a19) (w 0x17c42f484590d4e 0x102030c2c30436 0x3b402f804f0176 0x13b42a684590e26)) (q (w 0x12e403085f10bca 0xb62020c0510586 0xcc06b404f817a 0x108422f84610292) (w 0x13b430086a50e66 0xd3c1bc85130d96 0x7a41028631034a 0x8ac23e802103b6))) (q (q (w 0x1b41ff812d02d6 0x33c344805d06d6 0x10e434686830e02 0x1a02019c68f0d16) (w 0x17e33e802b063e 0x18940d181470081 0x45c08c86430c62 0x214005805f0222)) (q (w 0x19a434180ef0156 0x1a2c21c868d0cf2 0x10fc11581870d1e 0x12433e803306ca) (w 0xce024868701c6 0x8140e5807900d5 0x4b4115849b0042 0x31402e836b00da))))))) (q (q (q (q (q (q (w 0x19ba010c701019e 0x5608d8277002a 0x190c31284390081 0x1a1c34686310c92) (w 0x1a3c34186690cf2 0x4440a380490d16 0xdac23e80150346 0x25c04a80990022)) (q (w 0x89c05580850126 0xd940778701030e 0x5607180330042 0x8ac27081e70139) (w 0xcc0108365002a 0x79c022401581c6 0x5411780dd045a 0xe429f401581c6))) (q (q (w 0x2ba00ac0e3002a 0xecc068809d03c6 0x5a411f804a8067 0x8e410384e50076) (w 0xcc2c381b10f76 0x88a00ac0e3002a 0x39c3f340338872 0xde07080368073)) (q (w 0x163c12882830f59 0x13b427584310a8e 0x72421b84450886 0x81415f82230d6e) (w 0xac340868d03b6 0x19a433c868b0d12 0x5ac0bb868f0d06 0x174024847d0456)))) (q (q (q (w 0x904010836b00da 0x5407185af019e 0x1a0420686308083 0x76c0f480490d1e) (w 0x14ec38384e7073a 0xec00f81690876 0x1040d887bb040e 0x38c00a85af0a7e)) (q (w 0x79c066401f81de 0x374117822d00da 0x542d7801f0077 0x14401b401f81c6) (w 0x1924312867f0112 0x1a3c34686430c62 0x84024867d018e 0x542d7853f0026))) (q (q (w 0x45c08880ef01c6 0x16bc01d801f0232 0x4e00080e3002a 0x56026808f0c99) (w 0x9f200fc2a10525 0xb0c1a84021805a 0xa432b402d80a2 0xa9a014c0a50c76)) (q (w 0xde14480fb0582 0x10c2010c2670041 0x10622683770476 0x96a022c073010d) (w 0x4f4020404b8606 0x5407b86928083 0xae401e801e809b 0x16629e805902a6))))) (q (q (q (q (w 0x4dc1f2803b042d 0x85a02fc1b70a76 0x6c402f8061804a 0x6dc0d0836a80bf) (w 0x184103806f03aa 0x6dc023853a80d7 0xf4403580610e12 0x1b92023c20700be)) (q (w 0xea030c3c50222 0x12400d406b816e 0xf9c18080210936 0x90417a81f307d2) (w 0x5ec11581c90a7a 0x204002811907a6 0xf4403583e50a76 0x11c02f872100c2))) (q (q (w 0xadc0ad80688037 0x14e400881a300a6 0xf941f3811900e2 0x10fc115822d0156) (w 0x192c00083d307a2 0x46024869106fe 0x6c060805905e9 0x192c0088131025a)) (q (w 0x402483d10d22 0x4429280248023 0x6e1c6801e8023 0x2fa00fc05b06d5) (w 0x86117822d02b2 0xd2c1f086f90945 0x1b841f6827c804b 0xbd40d9404787de)))) (q (q (q (w 0x14e104820701b6 0x56c09e80b10081 0x2fc00180310086 0xc60f580db02e6) (w 0xc5412482790165 0x5e0d481b1002e 0x14ea020c1af0a15 0x8b4032811b01b2)) (q (w 0x10e00080830456 0x1cd202cc011042d 0x8ac02980b70152 0x16e0d481af0362) (w 0x5431d804d0cad 0x560778029016a 0x85c18f80010d15 0x1a04318867d0696))) (q (q (w 0x1cac00a80490d0e 0x24404b80590396 0x192014c0850082 0x994012404d82b6) (w 0x8ac33f868b0152 0x8ac0548042804b 0x1cac10b80190087 0x113401384470092)) (q (w 0x164014843500ae 0x72c0d481b10a7a 0x1040118091039e 0xe1c2338534804f) (w 0xe6a014c395072e 0x1ec170820908e2 0xe3404340298052 0x14e202cc0a10a66)))))) (q (q (q (q (q (w 0x80c02c853b00fe 0x6bc0d8805b0052 0x439580190a7e 0x10404b80910396) (w 0xa610b8049004e 0x18c434680250cf9 0x1cac00a80490d02 0x6c401482170002)) (q (w 0x25c04881cb010a 0x56c02340258082 0x14c23480bf0a76 0x12a014c53f0412) (w 0xa40ba807d074a 0x19fc06582e9017a 0x9c011801d010a 0x6c4346837f0016))) (q (q (w 0x44432180970cfa 0x943958049016e 0x6a40e580410012 0x9fc016401d835e) (w 0x14842d784130d12 0x5d4007807d002e 0x1a2c1bf800b0362 0x1cac0548625030e)) (q (w 0x119c17f400b8092 0x14ec1c982a302f6 0x7429f800b076a 0xdfc1708001004e) (w 0x72c00480250092 0x6bc02080970362 0x2610b81cb0456 0x144161804f0c85)))) (q (q (q (w 0x3bc10486250186 0x8ac05b80310152 0x1cac00480850352 0x1924017868b0396) (w 0x1a240d88241042e 0x19fc06482088017 0x6c4120800b0062 0x24115872b0352)) (q (w 0x46a005c1cb042e 0x2c13b85af0022 0x2411580a9016e 0x2e10b81cb0e56) (w 0xd84043804d0a45 0x9dc104811b007a 0x46a00ec22b02ce 0x14fc2b980350186))) (q (q (w 0x2a4005801d0956 0x26c10b822b016e 0x2400181af0362 0xe0e5872b005e) (w 0x56c033806505cd 0x2a40568523086e 0x8ac07980b7030e 0x64321868b0c92)) (q (w 0xbc39081fd0d02 0x85c00181cb0e56 0x59c02240038092 0x1a1c1ab80328013) (w 0x1a3c34086310d16 0x3bc0f98049001a 0xd9423e803b0482 0x14f40e481eb003e))))) (q (q (q (q (w 0x10c0d88001025a 0x2340068133025a 0x1a2c06f86868017 0x34c02b80490d1e) (w 0x91409380970046 0x6600684e7056e 0x19fc33e802b097d 0x124340868d013e)) (q (w 0x9dc00c8539073a 0x2e402e803f08fa 0x2a404280030236 0x2ac0c3815102b6) (w 0x3400a822d0456 0x1c0418881e70766 0x35400581a90362 0x341d9810a801b))) (q (q (w 0x10fa005c00b0352 0x1c4285400d8092 0x560ea818b0e12 0x5200cc00b03d6) (w 0x4cc00640158016 0x64c29d401d802a 0x22c34783570a6e 0x3bc02486810c62)) (q (w 0x3410281770042 0x76c0f481e3003a 0x2e0058019002a 0x14240f581b5000d) (w 0x3608880b6800f 0xe200ac19505e9 0x78c00580cf0b5e 0x5a00cc4e10352)))) (q (q (w 0xbd40538055001e 0xc0eb400f83d6 0x9dc004400383a6 0x161da80048013) (w 0x4a00bc00b0025 0x1c009c0170022 0x5e05b8012800f 0x1dc03e8707000d)) (w 0x4f428f80630632 0x7600981eb0006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1974465),(1,136901547188390),(2,9335065932719696601223),(3,869295345477451944),(4,1090000867968131211),(5,123160269168823),(6,1121520015226888349),(7,9298280541413661221047),(8,15101321409),(9,16644579511),(10,1121502422369673361),(11,12953510048),(12,123158255820981),(13,121509659238538),(14,76171182117839138687738000),(27,3948040131521341022225),(36,47),(50,1080994214576455824),(58,1392787),(67,1090000867967975594),(91,136902151168160),(95,1026919682966642856),(106,138554573062337),(218,15369437304),(220,9187577558973266985127),(267,192),(378,136902151168176),(645,9799024774),(727,15772475614),(805,182),(989,16308953258),(990,126455716831366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 5 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x7421480110a7d 0x7ac00180170232 0x3c00940118026 0xbd4009400f8022) (w 0x1ef4002853a8023 0x1c05f817b0412 0xc0dc815109fe 0x7ac28481b50022)) (q (w 0x16009800f001a 0xfb429f84290a45 0x464032853b07ca 0x7ac00180b702a2) (w 0x8ac002800f0026 0x19fa002c01303d6 0x18943448649006e 0x5406480490d02))) (q (q (w 0x5ec29d85af073a 0x6405f8209000e 0x14240da80050016 0x440f5800302a2) (w 0x1d40a0850b0026 0x6d40028019017e 0x7ac00181510a12 0x6a006c0110026)) (q (w 0x3425580870012 0x8243dd817b0a76 0x14fc00c80bf000e 0x44001800b02a2) (w 0x4c0f58509036a 0x400280d5000a 0x2170c96 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 5 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  intro h31 h39 h55 h59 h61 h79 h87 h93 h94 h95 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1446,Z2511,Z3858⟩,⟨(R Z509 u66 66),(R u39 Z1854 39),Z2767,(R Z4025 u87 87)⟩,⟨Z790,Z2115,Z3013,Z790⟩,⟨(R u31 Z1134 31),(R (R Z2299 u47 47) u61 61),Z3609,(R u31 Z1134 31)⟩⟩,⟨⟨(R u65 Z128 65),(R u31 (R Z1574 u29 29) 31),(R (R Z2616 u55 55) u59 59),(R Z3897 u79 79)⟩,⟨Z574,(R u98 Z1936 98),Z2804,Z4139⟩,⟨(R u18 (R u1 Z840 1) 18),Z2170,(R (R Z3120 u123 123) u128 128),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1228,Z2333,Z3708,Z1228⟩⟩,⟨⟨Z249,(R u98 (R u65 Z1695 65) 98),Z2656,(R Z3940 u79 79)⟩,⟨(R u93 Z650 93),(R u39 Z2020 39),(R Z2906 u128 128),(R u93 Z650 93)⟩,⟨Z963,(R Z2222 u123 123),Z3317,Z963⟩,⟨(R Z1337 u94 94),Z2369,Z3761,(R Z1337 u94 94)⟩⟩,⟨⟨Z378,Z1792,(R (R Z2722 u55 55) u61 61),(R Z3977 u79 79)⟩,⟨(R Z721 u94 94),Z2065,(R (R Z2960 u123 123) u125 125),(R Z721 u94 94)⟩,⟨(R Z1044 u29 29),Z2255,Z3462,(R Z1044 u29 29)⟩,⟨Z1414,(R (R Z2460 u47 47) u64 64),Z3816,Z1414⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z2537,Z3862⟩,⟨Z519,(R u39 Z1866 39),Z2781,(R Z4029 u87 87)⟩,⟨Z796,(R u34 Z2125 34),Z3071,Z796⟩,⟨Z1189,Z2306,Z3633,Z1189⟩⟩,⟨⟨Z158,(R (R Z1653 u94 94) u95 95),Z2627,Z3905⟩,⟨Z591,(R u98 Z1948 98),(R u127 Z2843 127),Z591⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2196 u47 47) u59 59),Z3197,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u93 Z1262 93),Z2343,Z3721,(R u93 Z1262 93)⟩⟩,⟨⟨Z287,(R u98 Z1736 98),Z2680,(R (R Z3963 u79 79) u87 87)⟩,⟨(R u93 Z664 93),Z2028,(R Z2910 u128 128),(R u93 Z664 93)⟩,⟨(R u18 Z971 18),Z2229,Z3333,(R u18 Z971 18)⟩,⟨Z1369,Z2375,Z3773,Z1369⟩⟩,⟨⟨Z403,(R u34 Z1800 34),Z2730,(R Z3981 u87 87)⟩,⟨(R u31 Z736 31),Z2076,Z2966,(R u31 Z736 31)⟩,⟨(R Z1072 u87 87),Z2262,Z3488,(R Z1072 u87 87)⟩,⟨Z1426,Z2470,Z3828,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1520,(R u34 (R u18 Z2557 18) 34),Z3868⟩,⟨Z546,Z1898,Z2788,(R Z4033 u87 87)⟩,⟨Z819,(R u98 Z2148 98),(R (R Z3094 u59 59) u64 64),Z819⟩,⟨Z1202,Z2317,Z3644,Z1202⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1657 u95 95) u128 128),(R Z2644 u123 123),(R Z3922 u87 87)⟩,⟨Z614,(R (R (R u39 Z1982 39) u47 47) u55 55),Z2878,Z614⟩,⟨(R u82 Z910 82),Z2203,(R (R Z3201 u61 61) u64 64),(R u82 Z910 82)⟩,⟨(R u93 Z1274 93),Z2356,Z3735,(R u93 Z1274 93)⟩⟩,⟨⟨(R u39 Z309 39),Z1746,Z2693,(R Z3968 u79 79)⟩,⟨Z681,Z2052,(R (R Z2933 u59 59) u61 61),Z681⟩,⟨(R u82 Z997 82),Z2235,Z3368,(R u82 Z997 82)⟩,⟨(R Z1388 u95 95),(R u127 Z2411 127),Z3791,(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1827 98),Z2742,Z4010⟩,⟨Z779,Z2091,Z2978,Z779⟩,⟨(R u18 Z1094 18),Z2269,Z3495,(R u18 Z1094 18)⟩,⟨Z1430,Z2479,Z3832,Z1430⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u63 (R u31 Z1563 31) 63),(R u98 (R u82 Z2586 82) 98),Z3876⟩,⟨(R Z559 u79 79),(R u34 Z1912 34),Z2795,Z4096⟩,⟨Z823,(R u98 Z2157 98),Z3113,Z823⟩,⟨Z1224,(R Z2327 u125 125),Z3682,Z1224⟩⟩,⟨⟨(R u65 Z226 65),(R u34 (R u1 Z1669 1) 34),Z2652,Z3930⟩,⟨Z618,(R u39 Z2014 39),(R (R Z2884 u55 55) u64 64),Z618⟩,⟨Z938,Z2214,(R (R (R Z3226 u94 94) u125 125) u128 128),Z938⟩,⟨(R u82 Z1316 82),Z2363,Z3756,(R u82 Z1316 82)⟩⟩,⟨⟨Z353,(R u39 Z1764 39),Z2697,(R Z3973 u79 79)⟩,⟨Z701,Z2057,Z2947,Z701⟩,⟨(R u82 Z1007 82),Z2243,Z3399,(R u82 Z1007 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2435,Z3806,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1839 98),(R Z2751 u125 125),(R Z4020 u87 87)⟩,⟨Z784,Z2106,Z2998,Z784⟩,⟨(R u82 Z1114 82),Z2274,Z3524,(R u82 Z1114 82)⟩,⟨Z1437,(R Z2486 u128 128),Z3839,Z1437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u93 Z1490 93),Z2512,Z3859⟩,⟨(R Z510 u66 66),(R u39 Z1855 39),Z2768,(R Z4026 u87 87)⟩,⟨Z792,Z2117,Z3015,Z792⟩,⟨(R u31 Z1137 31),(R (R Z2300 u47 47) u61 61),Z3613,(R u31 Z1137 31)⟩⟩,⟨⟨(R u65 Z129 65),Z1606,(R (R Z2619 u55 55) u59 59),Z3899⟩,⟨Z585,(R u98 Z1937 98),Z2805,Z4150⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2191 u47 47) u59 59),(R (R Z3122 u123 123) u128 128),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1231 u87 87),Z2337,Z3716,(R Z1231 u87 87)⟩⟩,⟨⟨Z261,(R u34 (R Z1729 u2 2) 34),Z2664,(R Z3943 u87 87)⟩,⟨(R u93 Z652 93),(R u39 Z2021 39),(R Z2907 u128 128),(R u93 Z652 93)⟩,⟨(R Z964 u87 87),Z2223,Z3318,(R Z964 u87 87)⟩,⟨Z1341,Z2370,Z3762,Z1341⟩⟩,⟨⟨Z379,(R Z1794 u103 103),(R (R Z2724 u55 55) u61 61),(R Z3978 u79 79)⟩,⟨(R Z722 u94 94),Z2067,(R (R Z2961 u123 123) u125 125),(R Z722 u94 94)⟩,⟨(R u93 Z1057 93),Z2257,Z3463,(R u93 Z1057 93)⟩,⟨Z1421,Z2463,Z3823,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R u93 Z1499 93) u95 95) u125 125),Z2538,Z3863⟩,⟨Z525,(R u39 Z1867 39),Z2782,(R Z4030 u87 87)⟩,⟨Z815,(R u34 Z2128 34),Z3085,Z815⟩,⟨Z1191,Z2309,Z3635,Z1191⟩⟩,⟨⟨Z159,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2633,Z3909⟩,⟨Z592,(R u98 Z1950 98),(R (R Z2855 u87 87) u103 103),Z592⟩,⟨(R u18 (R Z900 u2 2) 18),Z2197,(R (R Z3198 u61 61) u64 64),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1265,Z2345,Z3722,Z1265⟩⟩,⟨⟨(R Z295 u66 66),(R u98 Z1739 98),Z2681,(R Z3964 u79 79)⟩,⟨(R Z666 u79 79),Z2030,(R Z2911 u128 128),(R Z666 u79 79)⟩,⟨(R u18 Z981 18),Z2230,Z3335,(R u18 Z981 18)⟩,⟨Z1370,Z2377,Z3774,Z1370⟩⟩,⟨⟨Z405,(R u34 Z1803 34),Z2733,(R Z3982 u87 87)⟩,⟨(R u31 Z738 31),Z2077,Z2968,(R u31 Z738 31)⟩,⟨Z1076,Z2265,Z3489,Z1076⟩,⟨Z1427,Z2472,Z3829,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1521 u29 29),(R u34 (R u18 Z2560 18) 34),Z3873⟩,⟨Z548,(R Z1900 u103 103),Z2789,Z4070⟩,⟨Z820,(R u98 Z2151 98),(R (R Z3096 u59 59) u64 64),Z820⟩,⟨Z1203,(R Z2323 u125 125),Z3661,Z1203⟩⟩,⟨⟨(R u1 Z213 1),(R u34 (R u1 Z1663 1) 34),(R Z2645 u123 123),Z3925⟩,⟨Z615,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z2880 u55 55) u64 64),Z615⟩,⟨(R u82 Z912 82),Z2205,Z3220,(R u82 Z912 82)⟩,⟨Z1285,Z2357,Z3737,Z1285⟩⟩,⟨⟨(R u39 Z310 39),(R u39 Z1751 39),Z2694,(R Z3970 u79 79)⟩,⟨Z687,Z2053,(R (R Z2934 u59 59) u61 61),Z687⟩,⟨(R u82 Z998 82),Z2239,Z3380,(R u82 Z998 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u127 Z2414 127),Z3801,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1828 98),(R Z2747 u125 125),Z4014⟩,⟨Z781,Z2093,Z2992,Z781⟩,⟨(R u82 Z1103 82),Z2271,Z3496,(R u82 Z1103 82)⟩,⟨Z1432,(R Z2482 u128 128),Z3833,Z1432⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u63 (R u31 Z1571 31) 63),(R u98 (R u82 Z2587 82) 98),Z3877⟩,⟨(R Z560 u79 79),(R u34 Z1916 34),Z2799,Z4100⟩,⟨(R Z825 u79 79),(R u98 Z2160 98),Z3117,(R Z825 u79 79)⟩,⟨Z1225,(R Z2328 u125 125),Z3683,Z1225⟩⟩,⟨⟨(R u65 Z237 65),(R u98 (R u65 Z1689 65) 98),Z2653,Z3931⟩,⟨Z619,(R u39 Z2016 39),Z2888,Z619⟩,⟨Z951,(R Z2217 u123 123),(R (R (R Z3227 u94 94) u125 125) u128 128),Z951⟩,⟨(R u82 Z1322 82),Z2365,Z3758,(R u82 Z1322 82)⟩⟩,⟨⟨Z361,(R u39 Z1765 39),Z2699,(R Z3974 u79 79)⟩,⟨Z704,(R Z2059 u103 103),Z2948,Z704⟩,⟨(R u82 Z1009 82),Z2250,Z3436,(R u82 Z1009 82)⟩,⟨Z1394,(R (R Z2456 u47 47) u64 64),Z3808,Z1394⟩⟩,⟨⟨Z460,(R u98 Z1841 98),(R Z2752 u125 125),(R Z4021 u87 87)⟩,⟨Z786,Z2109,Z3001,Z786⟩,⟨(R u82 Z1115 82),Z2275,Z3546,(R u82 Z1115 82)⟩,⟨Z1438,(R Z2487 u128 128),Z3840,Z1438⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2513,Z3860⟩,⟨Z512,Z1860,Z2776,(R Z4027 u87 87)⟩,⟨Z793,(R u34 Z2119 34),Z3016,Z793⟩,⟨(R u31 Z1146 31),(R (R Z2302 u47 47) u61 61),Z3620,(R u31 Z1146 31)⟩⟩,⟨⟨(R u65 Z130 65),(R u31 Z1611 31),(R (R Z2620 u55 55) u59 59),(R Z3900 u87 87)⟩,⟨Z588,(R u98 Z1942 98),(R u127 Z2834 127),Z588⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2193 u47 47) u59 59),Z3177,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1235,Z2339,Z3718,Z1235⟩⟩,⟨⟨Z262,(R u98 Z1732 98),Z2665,(R Z3961 u79 79)⟩,⟨(R u93 Z654 93),Z2025,Z2908,(R u93 Z654 93)⟩,⟨(R Z966 u87 87),Z2224,Z3325,(R Z966 u87 87)⟩,⟨(R u31 Z1342 31),Z2371,Z3763,(R u31 Z1342 31)⟩⟩,⟨⟨Z395,(R Z1795 u103 103),(R (R Z2726 u55 55) u61 61),(R Z3979 u79 79)⟩,⟨(R Z723 u94 94),Z2070,(R (R Z2964 u123 123) u125 125),(R Z723 u94 94)⟩,⟨(R u93 Z1058 93),Z2259,Z3464,(R u93 Z1058 93)⟩,⟨Z1424,Z2465,Z3826,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1516,Z2539,Z3864⟩,⟨Z530,Z1877,Z2783,(R Z4031 u87 87)⟩,⟨Z817,Z2140,(R (R Z3092 u59 59) u64 64),Z817⟩,⟨Z1192,Z2311,Z3639,Z1192⟩⟩,⟨⟨(R Z188 u66 66),(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z2641 u123 123),(R Z3919 u79 79)⟩,⟨Z598,(R u39 Z1959 39),Z2859,Z598⟩,⟨(R u82 Z906 82),Z2198,(R (R Z3199 u61 61) u64 64),(R u82 Z906 82)⟩,⟨(R u93 Z1268 93),Z2348,Z3724,(R u93 Z1268 93)⟩⟩,⟨⟨Z300,(R u98 Z1740 98),Z2682,(R Z3966 u79 79)⟩,⟨Z671,Z2031,Z2912,Z671⟩,⟨(R u18 Z983 18),Z2231,Z3339,(R u18 Z983 18)⟩,⟨Z1375,Z2380,Z3784,Z1375⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z1810 34),Z2736,Z3992⟩,⟨(R Z746 u47 47),Z2080,Z2969,(R Z746 u47 47)⟩,⟨(R u18 Z1087 18),Z2266,Z3491,(R u18 Z1087 18)⟩,⟨Z1428,Z2474,Z3830,Z1428⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u63 (R u31 Z1560 31) 63),(R u98 (R u82 Z2577 82) 98),Z3874⟩,⟨Z554,(R Z1901 u103 103),Z2793,Z4086⟩,⟨Z821,(R u98 Z2152 98),Z3111,Z821⟩,⟨Z1222,(R Z2325 u125 125),Z3675,Z1222⟩⟩,⟨⟨Z218,(R u34 (R u1 Z1666 1) 34),(R Z2646 u123 123),Z3927⟩,⟨Z616,Z2011,(R (R Z2881 u55 55) u64 64),Z616⟩,⟨(R u82 (R Z916 u66 66) 82),Z2207,(R (R Z3224 u125 125) u128 128),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1288,Z2358,Z3738,Z1288⟩⟩,⟨⟨(R u39 Z315 39),(R u39 Z1752 39),Z2695,(R Z3971 u79 79)⟩,⟨Z690,Z2054,(R (R Z2935 u59 59) u61 61),Z690⟩,⟨(R u82 Z999 82),Z2240,Z3395,(R u82 Z999 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u127 Z2420 127),Z3803,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1836 98),(R Z2748 u125 125),(R Z4017 u87 87)⟩,⟨Z782,Z2096,Z2995,Z782⟩,⟨(R u82 Z1108 82),Z2272,Z3505,(R u82 Z1108 82)⟩,⟨Z1433,(R Z2484 u128 128),Z3835,Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u63 (R u31 Z1572 31) 63),Z2594,Z3881⟩,⟨Z565,Z1929,Z2800,Z4115⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2161 98),(R (R Z3118 u123 123) u128 128),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1226,Z2329,Z3684,Z1226⟩⟩,⟨⟨(R u65 Z238 65),(R u98 (R u65 Z1692 65) 98),Z2654,Z3938⟩,⟨Z622,(R u39 Z2017 39),Z2891,Z622⟩,⟨Z952,(R Z2219 u123 123),(R u127 Z3260 127),Z952⟩,⟨(R u82 Z1323 82),Z2367,Z3759,(R u82 Z1323 82)⟩⟩,⟨⟨Z375,Z1770,Z2700,(R Z3975 u79 79)⟩,⟨Z719,(R Z2060 u103 103),Z2958,Z719⟩,⟨(R u82 Z1011 82),Z2252,Z3439,(R u82 Z1011 82)⟩,⟨Z1410,(R (R Z2458 u47 47) u64 64),Z3810,Z1410⟩⟩,⟨⟨Z471,Z1850,Z2753,(R Z4023 u87 87)⟩,⟨Z787,Z2112,Z3003,Z787⟩,⟨(R Z1126 u94 94),Z2276,Z3553,(R Z1126 u94 94)⟩,⟨Z1439,Z2488,Z3841,Z1439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2525,Z3861⟩,⟨Z513,Z1862,Z2778,(R Z4028 u87 87)⟩,⟨Z795,(R u34 Z2122 34),Z3017,Z795⟩,⟨Z1182,Z2303,Z3632,Z1182⟩⟩,⟨⟨Z146,Z1649,Z2624,Z3903⟩,⟨Z590,(R u98 Z1943 98),(R u127 Z2837 127),Z590⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2195 u47 47) u59 59),Z3194,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1256 u29 29),Z2341,Z3719,(R Z1256 u29 29)⟩⟩,⟨⟨(R Z273 u2 2),(R u98 Z1735 98),Z2678,(R Z3962 u79 79)⟩,⟨(R u93 Z663 93),Z2027,(R Z2909 u128 128),(R u93 Z663 93)⟩,⟨Z970,Z2228,Z3328,Z970⟩,⟨(R u31 Z1353 31),Z2374,Z3765,(R u31 Z1353 31)⟩⟩,⟨⟨Z398,(R Z1798 u103 103),Z2729,(R Z3980 u79 79)⟩,⟨(R u31 Z727 31),Z2074,Z2965,(R u31 Z727 31)⟩,⟨(R u93 Z1069 93),Z2261,Z3467,(R u93 Z1069 93)⟩,⟨Z1425,Z2468,Z3827,Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1519,(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨Z541,Z1886,Z2787,(R Z4032 u87 87)⟩,⟨Z818,(R u98 Z2145 98),(R (R Z3093 u59 59) u64 64),Z818⟩,⟨Z1201,Z2315,Z3641,Z1201⟩⟩,⟨⟨Z194,(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2642 u123 123),Z3921⟩,⟨Z610,(R (R (R u39 Z1979 39) u47 47) u55 55),Z2872,Z610⟩,⟨(R u82 Z907 82),Z2200,(R (R Z3200 u61 61) u64 64),(R u82 Z907 82)⟩,⟨(R u93 Z1273 93),Z2349,Z3733,(R u93 Z1273 93)⟩⟩,⟨⟨(R u39 Z307 39),(R u98 (R Z1745 u66 66) 98),Z2691,(R Z3967 u79 79)⟩,⟨Z674,Z2051,Z2920,Z674⟩,⟨(R u18 Z985 18),Z2233,Z3341,(R u18 Z985 18)⟩,⟨Z1381,Z2381,Z3789,Z1381⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1826 98),Z2739,Z4000⟩,⟨Z777,Z2083,Z2977,Z777⟩,⟨(R u18 Z1089 18),Z2268,Z3493,(R u18 Z1089 18)⟩,⟨Z1429,Z2476,Z3831,Z1429⟩⟩⟩,⟨⟨⟨Z88,(R u63 (R u31 Z1562 31) 63),(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨Z558,Z1905,Z2794,Z4090⟩,⟨Z822,(R u98 Z2154 98),Z3112,Z822⟩,⟨Z1223,(R Z2326 u125 125),Z3680,Z1223⟩⟩,⟨⟨(R u65 Z225 65),(R u34 (R u1 Z1668 1) 34),Z2647,Z3929⟩,⟨Z617,(R u39 Z2013 39),(R (R Z2883 u55 55) u64 64),Z617⟩,⟨Z917,Z2211,(R (R (R Z3225 u94 94) u125 125) u128 128),Z917⟩,⟨(R u18 Z1299 18),Z2361,Z3739,(R u18 Z1299 18)⟩⟩,⟨⟨(R u39 Z320 39),(R u39 Z1763 39),Z2696,(R Z3972 u79 79)⟩,⟨Z691,Z2056,(R (R Z2938 u59 59) u61 61),Z691⟩,⟨(R u82 Z1000 82),Z2242,Z3397,(R u82 Z1000 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2430 u79 79) u103 103),Z3805,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1837 98),(R Z2750 u125 125),(R Z4019 u87 87)⟩,⟨Z783,Z2102,Z2997,Z783⟩,⟨(R u82 Z1109 82),Z2273,Z3517,(R u82 Z1109 82)⟩,⟨Z1436,(R Z2485 u128 128),Z3837,Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u63 (R u31 Z1573 31) 63),(R (R Z2615 u55 55) u59 59),Z3895⟩,⟨Z571,(R u98 Z1932 98),Z2802,Z4122⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2163 98),(R (R Z3119 u123 123) u128 128),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1227,Z2332,Z3686,Z1227⟩⟩,⟨⟨(R u65 Z239 65),(R u98 (R u65 Z1694 65) 98),Z2655,Z3939⟩,⟨Z631,(R u39 Z2019 39),Z2901,Z631⟩,⟨Z953,(R Z2221 u123 123),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z953⟩,⟨(R u82 Z1329 82),Z2368,Z3760,(R u82 Z1329 82)⟩⟩,⟨⟨Z377,Z1782,(R (R Z2721 u55 55) u61 61),(R Z3976 u79 79)⟩,⟨(R Z720 u94 94),Z2064,(R (R Z2959 u123 123) u125 125),(R Z720 u94 94)⟩,⟨Z1023,Z2254,Z3460,Z1023⟩,⟨Z1413,(R (R Z2459 u47 47) u64 64),Z3813,Z1413⟩⟩,⟨⟨Z472,Z1852,Z2755,(R Z4024 u87 87)⟩,⟨Z788,Z2114,Z3004,Z788⟩,⟨(R u31 Z1131 31),(R (R Z2297 u47 47) u61 61),Z3602,(R u31 Z1131 31)⟩,⟨Z1440,Z2499,Z3854,Z1440⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=5) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 5 217 checked1 prog2 ready2)
