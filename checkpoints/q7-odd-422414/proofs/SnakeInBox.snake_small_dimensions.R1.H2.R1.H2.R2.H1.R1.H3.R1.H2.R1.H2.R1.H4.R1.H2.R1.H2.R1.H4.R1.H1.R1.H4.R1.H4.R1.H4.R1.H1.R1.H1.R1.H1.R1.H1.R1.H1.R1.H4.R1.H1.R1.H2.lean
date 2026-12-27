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
private def s1872411 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126458199326806) (lf 155655) (lf 155655)) (lf 96768433111182) (lf 999917328870719638) (lf 1711436585126035516)) (node (lf 82209907429036952849072140) (lf 31339772715033) (lf 123709890928797) (lf 3457359)) (node (lf 50029725442059) (lf 1876181) (lf 62129454243881) (lf 3375485)) (node (lf 1466531) (lf 7583965257) (lf 132507057856689) (lf 16241279006))) (node (node (node (lf 79187223900077411688054791) (lf 128657893703776) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12953460881) (lf 136903762043081) (lf 3383707)) (node (lf 12013756563) (lf 106115288703129) (lf 1843297) (lf 3318163)) (node (lf 85837127663781805736230924) (lf 7047028807) (lf 9150666052578913616040) (lf 123154966773776)) (node (lf 12282306727) (lf 63228026216531) (lf 134156727894226) (lf 16241279011))) (node (node (node (lf 1138699) (lf 131957099724906) (lf 1138699) (lf 1138699)) (lf 16308953267) (lf 122610379350227) (lf 3440927)) (node (lf 47832447049751) (lf 11946770586) (lf 1013431976446263456) (lf 3342697)) (node (lf 18144022437905) (lf 58829979623499) (lf 1941613) (lf 126454038577176)) (node (lf 15637749927) (lf 7852433491) (lf 136905641320629) (lf 133053121708086))) (node (node (lf 918828891648401546) (lf 3825655847) (lf 68725718605901) (lf 3211577)) (node (lf 84628054252200188107194376) (lf 581699) (lf 57731273482311) (lf 3391859)) (node (lf 106113677893785) (lf 14832738507) (lf 9298240007368016167084) (lf 136349911810076)) (node (lf 4094042157) (lf 1540279456911376406) (lf 136905641238745) (lf 14362894422)))) (node (node (node (node (lf 1335431) (lf 136353804124246) (lf 1335431) (lf 1335431)) (lf 130853293572238) (lf 53332287348761) (lf 16980541660)) (node (lf 114909770817679) (lf 66524816023577) (lf 139103053717661) (lf 3359063)) (node (lf 14698127515) (lf 6912811079) (lf 108807751456828358694338600) (lf 3473789)) (node (lf 1417379) (lf 7583965201) (lf 1085498367919390896) (lf 12215148598))) (node (node (node (lf 10134610055) (lf 138553498501216) (lf 10134610055) (lf 10134610055)) (lf 132504104607917) (lf 136904298930377) (lf 3490065)) (node (lf 29139004497941) (lf 136902151184553) (lf 1585320401054597152) (lf 3473761)) (node (lf 121506572230797) (lf 14027399367) (lf 1630362445917274154) (lf 133050571571216)) (node (lf 127005875314855) (lf 133605092925651) (lf 133605831098546) (lf 16912769148))) (node (node (node (lf 13624254603) (lf 133057014022256) (lf 13624254603) (lf 13624254603)) (lf 1482805) (lf 122610245066955) (lf 3195173)) (node (lf 118209782161559) (lf 11658630518499183001628) (lf 133606435250403) (lf 3457387)) (node (lf 53328528793617) (lf 99740291233316286277107722) (lf 68727060930605) (lf 136349643374616)) (node (lf 15637881001) (lf 14564368595) (lf 139104933028053) (lf 13087801408))) (node (node (lf 1140973575) (lf 101717107957911) (lf 68725718556701) (lf 3375425)) (node (lf 119309428072601) (lf 1630403) (lf 1612345298024710182) (lf 3539315)) (node (lf 123708011454617) (lf 15906513101) (lf 16175194347) (lf 12214255646)) (node (lf 15906218155) (lf 122610110881991) (lf 136905574121656) (lf 1876163)))) (node (node (node (node (lf 1597579) (lf 15369715802) (lf 1597579) (lf 1597579)) (lf 62126769446929) (lf 53332287234073) (lf 3162371)) (node (lf 5570224147) (lf 101717107974297) (lf 9298167940976811344028) (lf 3490135)) (node (lf 1286173) (lf 6912794631) (lf 136904835915977) (lf 85771570872336)) (node (lf 1876137) (lf 132505178579089) (lf 1666395641519816786) (lf 14362632278))) (node (node (node (lf 13355901063) (lf 16242221170) (lf 13355901063) (lf 13355901063)) (lf 132503030800529) (lf 9150562459341049888920) (lf 3490073)) (node (lf 954862087519248530) (lf 9150449853405433594024) (lf 123710025179297) (lf 3342691)) (node (lf 2080595991) (lf 14564335817) (lf 130307900334251) (lf 10200793112)) (node (lf 15503515783) (lf 120410953375891) (lf 66528306159669) (lf 117659958689846))) (node (node (node (lf 11476885643) (lf 138554706460786) (lf 11476885643) (lf 11476885643)) (lf 12416622771) (lf 999920078253867210) (lf 3162407)) (node (lf 963853893275631750) (lf 1581121) (lf 827491) (lf 3375473)) (node (lf 53328528777241) (lf 1053954476615417994) (lf 139104127639757) (lf 100066027552796)) (node (lf 1417387) (lf 14832836821) (lf 9298262528114529304756) (lf 12885729344))) (node (node (lf 79174434898054) (lf 101167352135846) (lf 123709890977997) (lf 3227973)) (node (lf 7969822186296669536392) (lf 11953940565911115726914) (lf 1071984270166999238) (lf 3408249)) (node (lf 1008911880453062800) (lf 8707854109071898132620) (lf 1958123) (lf 14362001438)) (node (lf 11879669927) (lf 122609976631447) (lf 2072701) (lf 16241279043)))) (node (node (node (node (lf 1105927) (lf 136354072559706) (lf 1105927) (lf 1105927)) (lf 16174686381) (lf 136903762043093) (lf 3350935)) (node (lf 14161191059) (lf 136902151184567) (lf 15101321435) (lf 3440987)) (node (lf 51131384569877) (lf 127008023044231) (lf 136904835670185) (lf 105562780467216)) (node (lf 1026919682631073954) (lf 1080978823225868432) (lf 134706483716307) (lf 1876131))) (node (node (node (lf 22541666230281) (lf 131956831289446) (lf 22541666230281) (lf 22541666230281)) (lf 100617462112403) (lf 1558296054712647754) (lf 3490077)) (node (lf 30238650343447) (lf 11946770586) (lf 123709890896033) (lf 3457383)) (node (lf 1318945) (lf 15638012041) (lf 1071986469458690218) (lf 13087473688)) (node (lf 7046832169) (lf 8929188018558074372242) (lf 112434528969722038816768052) (lf 15369420854))) (node (node (lf 24740957921293) (lf 16443154581) (lf 999919527894007962) (lf 3211569)) (node (lf 84626873552489231146975240) (lf 12953518256) (lf 1908965) (lf 3482023)) (node (lf 35736342700049) (lf 6241787981) (lf 139104396091565) (lf 119857237147676)) (node (lf 1925291) (lf 16443416725) (lf 1693419988130267224) (lf 131954281152576))) (node (node (lf 26939175837705) (lf 1515577) (lf 139103053766861) (lf 3244363)) (node (lf 17044376608787) (lf 1679561) (lf 1071983720075411622) (lf 3506553)) (node (lf 417827) (lf 183623811121166) (lf 1657386792527921200) (lf 1875998)) (node (lf 11476983951) (lf 8191327264458147414166) (lf 68726792364093) (lf 16912449603))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128657222615126) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 130853696258214) (lf 1777753) (lf 139104664527069)) (node (lf 82209907429036952849072136) (lf 66524279136281) (lf 139103322218701) (lf 3490127)) (node (lf 10404368998033136959498) (lf 1026937276964864194) (lf 66527500755017) (lf 3391869)) (node (lf 1859747) (lf 5436416017) (lf 132507057660081) (lf 16643981342))) (node (node (node (lf 10134560903) (lf 131956428636256) (lf 10134560903) (lf 10134560903)) (lf 16174817457) (lf 119311441666201) (lf 3408135)) (node (lf 14161240211) (lf 136902151184565) (lf 1585320401323098192) (lf 3375457)) (node (lf 88521223397517) (lf 5973352521) (lf 1925227) (lf 15369109520)) (node (lf 11342766215) (lf 63228026183699) (lf 134156727894194) (lf 16241680498))) (node (node (node (lf 1812045835) (lf 133056611369066) (lf 1812045835) (lf 1812045835)) (lf 133602945163411) (lf 122610379350171) (lf 3473695)) (node (lf 100615582834835) (lf 68723839311901) (lf 1859683) (lf 3359083)) (node (lf 35736342749209) (lf 7181393995) (lf 68727060930667) (lf 128653061865496)) (node (lf 12416589993) (lf 5704933397) (lf 139104664576213) (lf 136351656640566))) (node (node (lf 918828892453707914) (lf 3691405351) (lf 68725718605853) (lf 3244349)) (node (lf 101715094462613) (lf 614467) (lf 1612345848116297798) (lf 3424627)) (node (lf 106113677893777) (lf 15906480331) (lf 8855504637150434525356) (lf 138548935098396)) (node (lf 4094009357) (lf 1540278906820018198) (lf 136905641238713) (lf 14630469699)))) (node (node (node (node (lf 1597575) (lf 138552827412566) (lf 1597575) (lf 1597575)) (lf 1450033) (lf 66526426882121) (lf 16980476124)) (node (lf 7674638247921714299016) (lf 66524279021593) (lf 139103053652125) (lf 3408215)) (node (lf 14698111123) (lf 56630687899719) (lf 136905372803303) (lf 3506557)) (node (lf 1482915) (lf 62127843385361) (lf 1085498367650955440) (lf 12885426211))) (node (node (node (lf 11208351879) (lf 15436914790) (lf 11208351879) (lf 11208351879)) (lf 132503030833297) (lf 136904298930329) (lf 3522833)) (node (lf 46731190542357) (lf 136902151184537) (lf 12986944727638820388896) (lf 3490145)) (node (lf 720662262378037388) (lf 14564270279) (lf 1630361895557480490) (lf 136349106503696)) (node (lf 127004935774343) (lf 133605361361107) (lf 2007157) (lf 105565330604086))) (node (node (node (lf 10403045515) (lf 136355548954736) (lf 10403045515) (lf 10403045515)) (lf 4094107701) (lf 122610245066907) (lf 3227941)) (node (lf 118209782145171) (lf 532535) (lf 8634112179769926238370) (lf 3506539)) (node (lf 53330676293663) (lf 129207314784459) (lf 139104396091627) (lf 138548666662936)) (node (lf 8560118009301034123400) (lf 14832804051) (lf 139104933028021) (lf 117660629778496))) (node (node (lf 2080514063) (lf 101717107859607) (lf 68725718491165) (lf 3522881)) (node (lf 119309428007049) (lf 1663171) (lf 128108608643271) (lf 3309941)) (node (lf 123708011454609) (lf 14027432077) (lf 16175194343) (lf 12885426206)) (node (lf 15906250925) (lf 122610110881943) (lf 136905573990584) (lf 15436636262)))) (node (node (node (node (lf 1335443) (lf 128657491050586) (lf 1335443) (lf 1335443)) (lf 11215908654132547092496) (lf 66526963769369) (lf 3260675)) (node (lf 5570256915) (lf 136901614297269) (lf 9298167940976811278492) (lf 3539287)) (node (lf 15944730714125) (lf 127008023060679) (lf 136904835915945) (lf 9663922192)) (node (lf 1482925) (lf 132506252353737) (lf 1666395641519816754) (lf 14630469667))) (node (node (node (lf 13356032135) (lf 16644874360) (lf 13356032135) (lf 13356032135)) (lf 1466419) (lf 9150593986187708924056) (lf 3522841)) (node (lf 1237015) (lf 9150418326558640242840) (lf 123710025113761) (lf 3359079)) (node (lf 2080595983) (lf 15638077641) (lf 130307900137643) (lf 10939990040)) (node (lf 127005875298439) (lf 133605092909203) (lf 68727329415221) (lf 119858981978166))) (node (node (node (lf 13624369291) (lf 138555109113976) (lf 13624369291) (lf 13624369291)) (lf 12148170901) (lf 999920078253867162) (lf 3211559)) (node (lf 1253401) (lf 4362543153) (lf 860261) (lf 3408241)) (node (lf 35736342732817) (lf 1053962173196812426) (lf 139104127639725) (lf 105563585773596)) (node (lf 11611234443) (lf 16443449557) (lf 9298276040562678857908) (lf 15369502784))) (node (node (lf 1187857) (lf 101167352135830) (lf 139103322218715) (lf 3293509)) (node (lf 7969822190145161576584) (lf 1646787) (lf 1071984270166999206) (lf 3424633)) (node (lf 1008911880453030032) (lf 5436432455) (lf 1958119) (lf 14630469662)) (node (lf 11879669903) (lf 118211661586583) (lf 68727329366109) (lf 16241942642)))) (node (node (node (node (lf 1543626759) (lf 138553095848026) (lf 1543626759) (lf 1543626759)) (lf 12953460905) (lf 119311441764505) (lf 3482023)) (node (lf 10403111059) (lf 101717107875993) (lf 15101321431) (lf 3473755)) (node (lf 51131384569869) (lf 963880284776317062) (lf 9150666052579048063144) (lf 13087408144)) (node (lf 1368103) (lf 1728595) (lf 134706483716275) (lf 15436374118))) (node (node (node (lf 40133852274697) (lf 133056342933606) (lf 40133852274697) (lf 40133852274697)) (lf 133602945179827) (lf 1558296054712647706) (lf 3522845)) (node (lf 47830836387863) (lf 1458346) (lf 123709622460577) (lf 3506535)) (node (lf 18144022470681) (lf 1663051) (lf 1071986469458493610) (lf 117657945423896)) (node (lf 7046897705) (lf 8929206032956583854226) (lf 112434676543674628493180980) (lf 126456051843126))) (node (node (lf 42333143965709) (lf 1098979476296319124) (lf 1810525) (lf 3162419)) (node (lf 84628054144109948558278664) (lf 12953518240) (lf 1941733) (lf 3506545)) (node (lf 53328528744465) (lf 5436448781) (lf 132507057627309) (lf 123155772080156)) (node (lf 15771984011) (lf 1761367) (lf 1693419988130267192) (lf 133053792796736))) (node (node (lf 44531361882121) (lf 31339772813337) (lf 121510733389981) (lf 3359055)) (node (lf 17044376608779) (lf 1745097) (lf 1908841) (lf 3539321)) (node (lf 811043) (lf 183623408467982) (lf 1657386792527724592) (lf 15435874334)) (node (lf 16040419495) (lf 999917878962176150) (lf 1711436585663037532) (lf 16913031292))))) (node (node (node (node (node (lf 1138823) (lf 131955757547606) (lf 1138823) (lf 1138823)) (lf 130853696258190) (lf 66526426882133) (lf 139104597410012)) (node (lf 82209907429036952849055752) (lf 66524816023605) (lf 123709890863261) (lf 3539279)) (node (lf 10537361555) (lf 1630279) (lf 66528037642313) (lf 3416479)) (node (lf 10773348927599370633250) (lf 7584096337) (lf 1085498367919587536) (lf 16912449566))) (node (node (node (lf 11208302727) (lf 133055940280416) (lf 11208302727) (lf 11208302727)) (lf 16174686353) (lf 136903762043033) (lf 3375377)) (node (lf 14161436819) (lf 136901614280857) (lf 1585320401323098144) (lf 3408225)) (node (lf 121506840682651) (lf 7047159881) (lf 1630362445917470794) (lf 126453501706256)) (node (lf 15503532199) (lf 102158438020455122562727954) (lf 134156727763122) (lf 16644333688))) (node (node (node (lf 5033287691) (lf 136355146301546) (lf 5033287691) (lf 5033287691)) (lf 16308920467) (lf 121510733439131) (lf 3522847)) (node (lf 100615582834823) (lf 68723570810909) (lf 63229100089443) (lf 3391851)) (node (lf 53328528793625) (lf 6107521035) (lf 62129722712109) (lf 131951596797976)) (node (lf 15637815465) (lf 7852466261) (lf 139104664576181) (lf 138550679928886))) (node (node (lf 1171471) (lf 11437233557518980268054) (lf 68725987057741) (lf 3309885)) (node (lf 101715631349911) (lf 680003) (lf 1612345848116297766) (lf 3473779)) (node (lf 123708011454621) (lf 13758980237) (lf 9298226494919463764140) (lf 286750)) (node (lf 7315234829) (lf 122610110882003) (lf 136905641107641) (lf 14631329882)))) (node (node (node (node (lf 1204363) (lf 123159932829786) (lf 1204363) (lf 1204363)) (lf 62125695672337) (lf 66526426882073) (lf 1958111)) (node (lf 1204243) (lf 94298575369917379513745432) (lf 9298167940976811344076) (lf 3424599)) (node (lf 14698111115) (lf 6912925767) (lf 132506789404873) (lf 3539325)) (node (lf 1417385) (lf 62128917192721) (lf 1990771) (lf 12886237248))) (node (node (node (lf 13355835527) (lf 15705350250) (lf 13355835527) (lf 13355835527)) (lf 106114751733905) (lf 136903761928345) (lf 3424537)) (node (lf 954848893111279762) (lf 136901614182553) (lf 123710025212121) (lf 3514795)) (node (lf 990879889489084556) (lf 15638012103) (lf 131407546245323) (lf 138548129792016)) (node (lf 12282290311) (lf 120410819158163) (lf 68727597867123) (lf 12214362166))) (node (node (node (lf 11476787339) (lf 138554572243056) (lf 11476787339) (lf 11476787339)) (lf 7852204085) (lf 122610245001371) (lf 3309861)) (node (lf 118209782145159) (lf 532511) (lf 8929260084949279064226) (lf 3539307)) (node (lf 18143888220177) (lf 129207314768011) (lf 132507057873101) (lf 10469228572)) (node (lf 1400875) (lf 16443416787) (lf 139104664330421) (lf 119859653066816))) (node (node (lf 9731956875) (lf 100617327796375) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 7969714099905612644488) (lf 1728707) (lf 131407143526599) (lf 3252619)) (node (lf 864779649611399312) (lf 15906611405) (lf 1974511) (lf 548894)) (node (lf 15906218125) (lf 119311441649815) (lf 136904768684216) (lf 15705071722)))) (node (node (node (node (lf 1597587) (lf 131956025983066) (lf 1597587) (lf 1597587)) (lf 12953460909) (lf 66526426767385) (lf 3293443)) (node (lf 10403094675) (lf 106115288719529) (lf 9298154428528259072156) (lf 3359067)) (node (lf 51131384569883) (lf 118210990497927) (lf 136905372803273) (lf 10939924496)) (node (lf 1876141) (lf 132505178546321) (lf 1666395641519685682) (lf 14631067738))) (node (node (node (lf 7305658333200028598407) (lf 16913309820) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11289650596080848748562) (lf 1794139) (lf 3244315)) (node (lf 17044108140563) (lf 9150449853405299277976) (lf 123709890961617) (lf 3408231)) (node (lf 2080563215) (lf 15638143177) (lf 129207851638955) (lf 100065759117336)) (node (lf 8486322021408760414342) (lf 133605361344659) (lf 68727597867093) (lf 123157516910646))) (node (node (lf 13624500363) (lf 16443154611) (lf 999920078253801626) (lf 3309867)) (node (lf 48929945346069) (lf 11806208974138999439392) (lf 958565) (lf 3441009)) (node (lf 53328528777233) (lf 1679437) (lf 130307900154029) (lf 13087506460)) (node (lf 15772000427) (lf 16443482325) (lf 2039929) (lf 126456722931776))) (node (node (lf 26939175854093) (lf 101167352037526) (lf 139103053766869) (lf 3342661)) (node (lf 7969822190145161560200) (lf 1679555) (lf 1044962122311188646) (lf 3449251)) (node (lf 319523) (lf 183623811153990) (lf 1974385) (lf 15033171998)) (node (lf 16040468651) (lf 122609976533143) (lf 68727329366077) (lf 16643981379)))) (node (node (node (node (lf 4764852231) (lf 15369764960) (lf 4764852231) (lf 4764852231)) (lf 11879653521) (lf 123709622509769) (lf 3514795)) (node (lf 12013723795) (lf 136901614297257) (lf 14967070935) (lf 3490139)) (node (lf 85837127663781805736280084) (lf 1035937878814244998) (lf 8855486620552901755048) (lf 117657408552976)) (node (lf 10846928731713944436742) (lf 63228026200147) (lf 134706483585203) (lf 15704809578))) (node (node (node (lf 900812294115631238) (lf 136354877866086) (lf 900812294115631238) (lf 900812294115631238)) (lf 16308936883) (lf 1558296054712582170) (lf 3359007)) (node (lf 30238247673863) (lf 1458330) (lf 1013431976714764496) (lf 3211625)) (node (lf 35736342749213) (lf 6107537483) (lf 1062978719843958954) (lf 123155503644696)) (node (lf 11879653543) (lf 1744981) (lf 139104933028083) (lf 128655075131446))) (node (node (lf 774704907479523466) (lf 1499191) (lf 68725987057755) (lf 3326259)) (node (lf 84628054252200188107210772) (lf 12953452704) (lf 2007269) (lf 3539313)) (node (lf 53330676293657) (lf 7315496973) (lf 139104127393965) (lf 15369207836)) (node (lf 1417261) (lf 1540279456911474758) (lf 1693419988130136120) (lf 136352327729216))) (node (node (lf 44533509398541) (lf 35737953558553) (lf 139103053766813) (lf 3408207)) (node (lf 50029859676187) (lf 1745101) (lf 66528037642343) (lf 3187075)) (node (lf 1368227) (lf 1712209) (lf 1657386792259289136) (lf 15704342558)) (node (lf 16040419471) (lf 972895731106496662) (lf 1711436585663037500) (lf 123159664394326))))) (node (node (node (node (node (lf 1204359) (lf 133055269191766) (lf 1204359) (lf 1204359)) (lf 130853696225422) (lf 66526963769431) (lf 16980541676)) (node (lf 88520417992845) (lf 66524816023593) (lf 139103322218653) (lf 3342675)) (node (lf 10537361547) (lf 5839069255) (lf 66528037642281) (lf 3441021)) (node (lf 1384611) (lf 6510223377) (lf 1085498367919587504) (lf 12214255651))) (node (node (node (lf 13355786375) (lf 136354475212896) (lf 13355786375) (lf 13355786375)) (lf 106114751766673) (lf 136904298930389) (lf 3457297)) (node (lf 15944596496403) (lf 106115288604825) (lf 1585320401323032608) (lf 3440993)) (node (lf 121506572230805) (lf 99135754527527676485877768) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 100616656707719) (lf 120410953392339) (lf 1099011914909499570) (lf 16912449571))) (node (node (node (lf 5033385995) (lf 138554169589866) (lf 5033385995) (lf 5033385995)) (lf 8929043885775664726162) (lf 121510733373595) (lf 3178789)) (node (lf 118207768879239) (lf 68723570745373) (lf 106993846205060452603936802) (lf 3441003)) (node (lf 35736342749201) (lf 7181262859) (lf 68727060930637) (lf 133051108442136)) (node (lf 12416524425) (lf 7852499029) (lf 134706483601589) (lf 12885450816))) (node (node (lf 1140973579) (lf 101717107957927) (lf 68725987057693) (lf 3350935)) (node (lf 119307817394327) (lf 811075) (lf 1612345848116068390) (lf 3506547)) (node (lf 106113677861009) (lf 14832771277) (lf 9298240007367613317292) (lf 1335326)) (node (lf 11879686315) (lf 119311441748119) (lf 136905574121688) (lf 15033983072)))) (node (node (node (node (lf 1335435) (lf 14630559834) (lf 1335435) (lf 1335435)) (lf 62125695639569) (lf 53332287332377) (lf 1949918)) (node (lf 1812127763) (lf 106115288719541) (lf 8265136760400524181660) (lf 3473751)) (node (lf 981870491076804746) (lf 5839052807) (lf 132506789404841) (lf 3383707)) (node (lf 1482921) (lf 132506252353741) (lf 64329148555347) (lf 1597603))) (node (node (node (lf 11208417415) (lf 16108003440) (lf 11208417415) (lf 11208417415)) (lf 132504104607913) (lf 8265118743802991411352) (lf 3473689)) (node (lf 954862087250813074) (lf 7084382990303170461848) (lf 123710025212065) (lf 3539297)) (node (lf 990878240020267148) (lf 13490512009) (lf 131407546245291) (lf 85772107743256)) (node (lf 15503646887) (lf 133605361377491) (lf 66528306159701) (lf 13087719478))) (node (node (node (lf 13624270987) (lf 136355683172466) (lf 13624270987) (lf 13624270987)) (lf 7852236853) (lf 120410684874907) (lf 3326245)) (node (lf 819738705199775878) (lf 450591) (lf 8929278099347788546210) (lf 3285391)) (node (lf 35736342732825) (lf 981896882577490058) (lf 132507057873069) (lf 10940022812)) (node (lf 1342096881098178570) (lf 14295916693) (lf 9150688575524852891828) (lf 123158187999296))) (node (node (lf 9731956871) (lf 828762948696850582) (lf 123709890978005) (lf 3178821)) (node (lf 7969822190145161576596) (lf 1859779) (lf 127008828350631) (lf 3375481)) (node (lf 1008894837687255184) (lf 15906480269) (lf 16040943847) (lf 1597470)) (node (lf 1062946280693907596) (lf 122609976631495) (lf 1121530463204868280) (lf 16107724912)))) (node (node (node (node (lf 873787397950750854) (lf 133055537627226) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879686289) (lf 123709622509781) (lf 3326211)) (node (lf 12013707411) (lf 106115288719513) (lf 9298167940976408625308) (lf 3391835)) (node (lf 51131384602653) (lf 127007083520135) (lf 136905372803241) (lf 100065222246416)) (node (lf 1876149) (lf 1008921229187940496) (lf 1666395090623021106) (lf 15033720928))) (node (node (node (lf 13745036271623) (lf 128658296356966) (lf 13745036271623) (lf 13745036271623)) (lf 12282405043) (lf 51133398278219) (lf 3277083)) (node (lf 17044108140551) (lf 12013887643) (lf 123709890961569) (lf 3424615)) (node (lf 10551681742394114621454) (lf 14564270217) (lf 1071986469458690250) (lf 105563317338136)) (node (lf 3825606697) (lf 8043744303020015894674) (lf 68727597867061) (lf 12214640694))) (node (node (lf 15944059559947) (lf 16443187381) (lf 990912328639266970) (lf 3326251)) (node (lf 48929945346057) (lf 106115288670369) (lf 1876195) (lf 3457393)) (node (lf 53330676293661) (lf 6241755211) (lf 139104396091597) (lf 117658213859356)) (node (lf 1400971) (lf 14832803989) (lf 66528306077785) (lf 128655746220096))) (node (node (lf 26939175854089) (lf 100617260679318) (lf 121510733455517) (lf 3375433)) (node (lf 1269787) (lf 1745091) (lf 1071984270166769830) (lf 3473785)) (node (lf 352291) (lf 183623811153934) (lf 1657386792527921232) (lf 827422)) (node (lf 16040468647) (lf 999917878962176198) (lf 68727329235005) (lf 16644595832)))) (node (node (node (node (lf 4765048839) (lf 126458870415456) (lf 4765048839) (lf 4765048839)) (lf 16174686377) (lf 136904298930391) (lf 3547567)) (node (lf 14161207443) (lf 136901614297241) (lf 123160269373654) (lf 3244381)) (node (lf 85837127663781805736280076) (lf 1646665) (lf 9150634525732254580904) (lf 119856431841296)) (node (lf 10847144904496058220550) (lf 63227623530515) (lf 133605898215603) (lf 16107462768))) (node (node (node (lf 900812294652559497) (lf 138553901154406) (lf 900812294652559497) (lf 900812294652559497)) (lf 12282388627) (lf 1558295504352788506) (lf 3408159)) (node (lf 47832447000599) (lf 1392794) (lf 1013431976714698912) (lf 3309929)) (node (lf 53328528793629) (lf 7181279307) (lf 1071985919098699946) (lf 15369175064)) (node (lf 12416524455) (lf 5973385299) (lf 136905641320661) (lf 131953610063926))) (node (node (lf 918820095555379338) (lf 3825655859) (lf 53332555816989) (lf 3522871)) (node (lf 84628054252200188107210760) (lf 106115221553312) (lf 1892455) (lf 3359091)) (node (lf 53330676293649) (lf 14027432139) (lf 9298240007368016167116) (lf 131951865233436)) (node (lf 3288703019) (lf 1540279456911474710) (lf 1693419987324829752) (lf 138551351017536))) (node (node (lf 82209907356971112272592904) (lf 66524816023607) (lf 139103322218709) (lf 3440975)) (node (lf 50029725442067) (lf 1876173) (lf 62129454243913) (lf 3219847)) (node (lf 1400995) (lf 7583965261) (lf 132507057856721) (lf 16107044894)) (node (lf 16040386703) (lf 999917878962077846) (lf 1711436585662906428) (lf 15369683030))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc0a42ac3af07ed 0x1c3c35948578662 0x18f6387863c90b3 0x216e40f84fd104d) (w 0x13f442ec4130e81 0x208c209874490bf 0x187c33547459096 0x20f442e881e8cd7)) (q (w 0x218637a86f290bb 0x218e37986f50da9 0x13c2432c5db0afa 0x108c18148678992) (w 0x21a637a86a68847 0x21ae25486f38de6 0x13f42ec486d8bba 0x18f631e86a290df))) (q (q (w 0x1ae2438c8590ddd 0x6fc13946b98c36 0x21d60e0852090e7 0x1b4243bc35f10ad) (w 0x187c32248798e1e 0x18a635686288c3f 0x76410446458db6 0x3140d6827490f7)) (q (w 0xe340ad84a890fb 0x1eac167876a90ff 0x220e06383fe9103 0x51e0a581470e41) (w 0x22160c08245002d 0x174a32dc6fd0cb5 0x21e4359488784ae 0x177c43185788d67)))) (q (q (q (w 0x181a444c54309fa 0x152c2c2488b83d2 0x223e0d784f2911b 0x1a92448c2a10331) (w 0x5a449c7030e0a 0x1aaa3f0c7e10f22 0x1b6434048958d5a 0x225e11782de8d03)) (q (w 0x129a341c6ad0d05 0x1a5231ec1370c7a 0x226635186958e1e 0x1e563f28795002d) (w 0x5a3f2c6950e01 0x5a3fdc7a90ff6 0x5a3c6c7c90f1a 0x19d23cbc7970fce))) (q (q (w 0x1f9e32782f10c32 0x226e241847f0605 0x227630581eb05b9 0x108a448c2a71121) (w 0x1e6400b441b8836 0xbac17684508847 0x136c26e86048f33 0x228637a868c913f)) (q (w 0x22961f088a38c82 0x1bbc344c70f0d11 0x22a62ee83e1114f 0x5a451c8a307c5) (w 0x19fa3c4c7af0f12 0xde41f088ab9142 0x22be10a82dc915b 0x1f0a458c4790605))))) (q (q (q (q (w 0x22ce3da87b1080e 0x1c0a45ac6890d45 0x1aac25347038e0a 0x8540cc461d8c3a) (w 0x4da45bc8350f52 0x86c45b48a5914a 0x1ffc3c88198916f 0x5fc0c082ba8f23)) (q (w 0x136c26e86068fff 0x1ffe3ff88911173 0x1ea641a87a90331 0x1ffe15082a70ffe) (w 0x18660c286190c9d 0x5c327c04b0411 0xafc15d80a104ce 0xb2c3b4489183a2))) (q (q (w 0x22f62de85ea9177 0xaea45fc49b0c1d 0xaea460c2d903ce 0x1e5a461c2bd00a2) (w 0x60413b48c583ae 0x76410148c782fa 0xba417684009193 0x23360ec853a9197)) (q (w 0x168a467c22305b1 0x1c3c33d48d18b7a 0xde446ac6a311a7 0x23661c9889a91af) (w 0x1a2c34bc7050d2d 0x1e1446c877e91b7 0x1a0432148d98ef2 0x1a3a46fc37911bb)))) (q (q (q (w 0x23861f084e70d72 0x1dc2471c8ab06f1 0x15cc27b48e5915a 0x6bc10448e7835e) (w 0xba417784f891d3 0x75c32782be91d7 0x231c00b464f8c1a 0x49c05848c79196)) (q (w 0x1f2a04ac09507ae 0x13143be4127915a 0x94c05848ad8f02 0x135c26e85a08163) (w 0x161c199851e91db 0x86c10348ef8b12 0xaea479c1a111e3 0x13742f448f5846e))) (q (q (w 0x8fc13948f789b2 0x162a47dc0c311f3 0x1b5a47ec331066a 0x1b5e2be861b8c36) (w 0x1d6c41484631019 0x240638786c291ff 0x64c15949038dde 0xe6c22c4905831a)) (q (w 0x1bd437149078676 0x242e43c86c29213 0x149a387c70f0dbd 0x1b42486c5771216) (w 0x1bbc2ef490f8e1e 0x15ec48585289223 0x244e26d85649217 0x1bc248ac2510579)))))) (q (q (q (q (q (w 0x1bf430849178e06 0x61400186470c23 0x246e2d687829233 0x1bba48ec7050dc1) (w 0x24862c9891f8e1e 0x1b7e31086df0b25 0x1b8637087050d69 0x149a48dc91b0f09)) (q (w 0x1b4a310c6210d86 0x88c2c546c38e06 0x9f413f87489247 0x60c26b84cc84fb) (w 0x133623385fa84ff 0x249602880530a7d 0x249e026804f0a7d 0x12ae25586f30bbd))) (q (q (w 0x19ea494c5ab0b25 0x11d4458467b90f2 0x22c61e985ce90f3 0x1822495c445057d) (w 0x42c229492d8b56 0x24c636c86c8925f 0x1b12499c1bd0409 0xf341dc46c58e0a)) (q (w 0x24d614a82d88e0b 0x1b1a49bc07701bd 0x1162371c6e30dea 0x12aa49cc2eb05da) (w 0x1f62255c38d09fa 0x150c300493b8b16 0x24fe14187dc927b 0x11624a0c60b0fbd)))) (q (q (q (w 0x150c2bd4943875e 0x1ade37a86b6928b 0x12f24a3c4710605 0x10024a4c41708de) (w 0xc0a4a5c02f0066 0x17b43ee494d87a2 0x16240e2851e929f 0xcdc18149518b0a)) (q (w 0x1074181433787a6 0x10a41814417882e 0x25560c682b492a7 0x255e2ee891f0b29) (w 0x179c2f682570ba1 0x256e20685dc92b3 0x179a4aec4c50fad 0xaba4afc4fb0b56))) (q (q (w 0x72428e496184a2 0x17b24b1c5e70bd6 0x1ccc00b4965838a 0x184433747338e72) (w 0xdc308c2f10006 0x37c05580a70076 0x132a0a6c14d01ba 0x5a337c5730ae2)) (q (w 0x70c1594187830e 0xc0a39cc2dd05b6 0x90413b43938726 0x1f9e3f3818492cf) (w 0x124a265c4d70995 0x12a2248c49105fa 0x1ab436d4493871a 0x25ae12082bc92d3))))) (q (q (q (q (w 0x220a4b6c3af07f5 0xf542d048838836 0x25c61d5845312df 0x179a4b9c4730c11) (w 0x17aa4bac5190842 0x114a4bbc5e70392 0x16a24bcc45906c2 0xa2c06f497b8482)) (q (w 0xd14308497d8072 0x13242d0433d867a 0x11440298350868b 0x16742e7497f88a6) (w 0xdb42b2498184aa 0x260e2a185248acb 0x22d61f088b50951 0x254a4c2c16105b5))) (q (q (w 0xe3c1c94953884e 0xd0c07e843c871f 0x16140f585648727 0x1b6434d45658b16) (w 0x1b2629584390d92 0x95415d49878686 0x104c43585de9313 0x8224c5c4fd10d7)) (q (w 0x226425249339266 0x25a4355498d8876 0x25a612085a28d57 0xafa4c7c385094d) (w 0xdd24c8c53f00a6 0x2656254899391aa 0x1a3634688690949 0x13ca434c3850aed)))) (q (q (q (w 0x9042d249978a1e 0x266e12082ba9333 0xa6c13a499d80a2 0x19d4178499f834e) (w 0x159c0d589968ceb 0x21c42ef41ab8332 0x22d2438c4fd09c6 0x138a4cbc0bf02ba)) (q (w 0x1a42359c5770d66 0x76c44246918d5a 0x268e18e83f69343 0x197a4d2c8630aed) (w 0xc41fd465f8cda 0x268e4d189a787ee 0x12f24d4c29d0bd9 0xcc4d049ab883e))) (q (q (w 0x226425349ad89e6 0x26c618683dc935f 0x26ce1b683690979 0x138a4dac5690c1d) (w 0x70c13a49b789fa 0x1a9c45083de9373 0x26f614a82709377 0x144c27981bf0bd9)) (q (w 0x27060d484f2937f 0x15bc30749c38a26 0x19c633882f0938b 0x271e2bb86c30bf5) (w 0x13c427980330635 0x13c443a84f89393 0x272e2de860690eb 0x268a4e6c0cd12cd))))))) (q (q (q (q (q (q (w 0x70428e49cf883e 0x10ca4e9c5ed13a3 0x27561fb84010192 0x174a178c67305e1) (w 0x19ce2d085a904aa 0x129a4ebc6f30bb1 0x1ac4ecc37711aa 0x235e46b84a893b7)) (q (w 0x116234ec6ad0d39 0x1541a749dd821a 0xb624efc5390a6e 0xc341ba49e18392) (w 0x279624c860e93c7 0xf8a4f3c30506f1 0x9c2471c06b11c6 0x17aa4f4c273005e))) (q (q (w 0xbbc13f49eb8532 0x2c604b80b084ff 0xeda265c1830995 0x13742e743b785da) (w 0x174626e85d08b9f 0xc6a267c183099d 0x604123431b85d2 0xeee17683ba848f)) (q (w 0xee21a7c2eb069d 0x5f40da43b985da 0xc76174831c836b 0x174a443c4dd110d) (w 0x136c2b145d389ba 0xd4617583508ac7 0x21da1a9c2eb06a5 0x136428d487785d6)))) (q (q (q (w 0x147626c851c8a37 0x159a290c4d90a41 0x136c2af456789b6 0x158626d85608abf) (w 0x250a28fc4d90a3d 0x137419b4943893a 0x1c161768704866f 0x19ba458c4dd1161)) (q (w 0x13744c0466f8306 0x26ae24d89aa9303 0xd222ddc4d50b75 0x134c284434985c6) (w 0x16e626a85b88a13 0x6720bcc1790469 0xb941d2419d82ea 0x73e0bb81ce846b))) (q (q (w 0x131a0bac175033d 0x3144cf417b82f6 0xb963b788d8833f 0xcf21d2c49b1291) (w 0x62444842e385c6 0x131e2048996867b 0xa0d5c0090355 0x185c00146158c2a)) (q (w 0xe30980028c2f 0x612010c6230041 0x19240c246138c8e 0x191e32581848c47) (w 0xc9a0c2c64d0309 0x1bd431643278cee 0x189e36c86268c5b 0x18e2318c6ad0c61))))) (q (q (q (q (w 0x19b431546398d5a 0x18ce33686328c57 0x194231dc66d0c75 0x1bfc31146498dfa) (w 0x191e37686468c47 0xa325c6ed0ce1 0x1a8430a40038d9e 0xbc635082f08c2b)) (q (w 0x1972326c6670cad 0x199c30b46518cce 0x5f60be80168c2f 0x5a0c5c18b002d) (w 0x5fc00b41838306 0x6060c0801682ff 0x5a0c4c189002d 0x1e6c00b46578ece))) (q (q (w 0x199e3d180168cbb 0x5a336c79f002d 0x1e9400b46718e9e 0x1a863ce80168cef) (w 0x66200bc715002d 0x3c0cc40098012 0x4e0098198801f 0x5ea0ccc78f0331)) (q (w 0x108a0bdc4d105ce 0xbbc26542e78fd2 0x132e26b84ce8847 0x2602267c4d70cdd) (w 0xbbc0c144d1879a 0x6663f481988307 0x197232bc76f0cad 0x1fcc333465d8fd6)))) (q (q (q (w 0x19b63f7866c8ccf 0x19da337c7550ce1 0x1fb435046718fee 0x5e38d80168cef) (w 0xeda0d5c4db0355 0x1a8605281810632 0x19f2356c34313c5 0x240c046cf8d2e)) (q (w 0xd0c21f46d9801e 0x1bd61b685888ddb 0x43a191c3230fcd 0xaec15e86fd80a2) (w 0x1c5605182bc8dff 0x1c6e2ee88a707bd 0x25423a7c8ab06f5 0xf2c4b747558aae))) (q (q (w 0x168c1e685a88ecf 0x1e6e3f2843c8f1f 0x1e7628385050fcd 0x1c241c4861b0af5) (w 0x1e8e03583768f3f 0xeda3d2c09f076d 0x1b0c2fe47e5814a 0xb6a3f5c57b0fd3)) (q (w 0x6a415a47ed852e 0x15923f9c96704e6 0xe6c1ef45658a16 0x3dc1cd84529123) (w 0x22ae1d98400914f 0x19fa46cc3190801 0x25be2c889499212 0x2606034831106f1)))))) (q (q (q (q (q (w 0xdda171c3a305c5 0xf7a1d1c5931292 0x2ec4a4c43b11b6 0x1c6a4cbc3a1081a) (w 0x1a7435d471b817e 0xd0c18684e30872 0x273e24d89ce933f 0x10e24f1c68106f5)) (q (w 0x10e636886950686 0xdd24f6c66b05a9 0x18224f7c5770cf6 0x141c3f349f1879a) (w 0x27d634b843e93e7 0x5f24fbc0bf07bd 0xa0c38d49f98056 0x1afe17886be8e37))) (q (q (w 0xf7429289310d1d 0xe841a1830d098a 0x21bc481898293f7 0x22924fec5ad098a) (w 0x1f9a452c30d00d6 0xb6a2a3c5490a8e 0x8a416e49ff8532 0x28062a185768453)) (q (w 0x138a501c5c90c11 0x242434c4a05861a 0x281e14b89848d33 0xdda504c02d0801) (w 0x122c1814a0b80ca 0x150c2fd44898912 0xfdc04f83ba941b 0xc4c2784a0f87fe)))) (q (q (q (w 0xcb419485849423 0x162419985869427 0x219e2b78866942b 0x15bc50bc4c90a6d) (w 0x177c12685ba9433 0x170c1d485a0849b 0x93612685d88b77 0x185a50dc5c50b45)) (q (w 0xde41ba80450036 0xf8404882350d0e 0x1a7c236401b87ba 0xd2c29b40918c96) (w 0x127430742358a9a 0xdd4022834888db 0x15a4446404586f2 0x1a1e06688d88693))) (q (q (w 0xfda34fc6190d81 0x224c25246c18626 0x16b4506488d8bfe 0x283634483de91b3) (w 0x287627c832d09e5 0xaf24ddc9bb0949 0xd844ef4a1f8212 0xffa50bc4c9142e)) (q (w 0x284c1fb4a218632 0xcc419a83489427 0xd262b4854b1426 0x76c509c107057d) (w 0x115405183b89447 0xd3c00683b6944b 0x28a618683e0944f 0x14fc29b81d50acd))))) (q (q (q (q (w 0xbec1898a0e9457 0x28be1a88454945b 0x25fc1dc800d0146 0x28ce12082709463) (w 0x129a51ac8dd06ed 0x11dc1814a3788ce 0x16ac2f4447788f6 0x28e618a83fe88f7)) (q (w 0x15ea35fc6bf0a11 0xb6251dc3770cf6 0x224c3004a3d8532 0x28fe20184a89127) (w 0xc0a2b2c56b0ac9 0x284220cc4210832 0xcac4e44a118a22 0xf544ac4a4189e2))) (q (q (w 0xf441b388569487 0x2896512845090af 0x17b2522c5510605 0xa4c2f44a478556) (w 0x154c3054a498b96 0x29362e586089497 0x91a031c0630115 0x293e15d82bf0142)) (q (w 0x2562528c56f04fd 0x9da529c2fb0666 0x295e0658a55847e 0x257e2fd895f0aed) (w 0x26a252cc2370579 0xd844d549a98a26 0x63c2e84a5b86be 0x10c3084a5d8a3a)))) (q (q (q (w 0xb8e1ce82e28087 0xe7625288990879 0x26c252fc3e909e1 0xed42d449b18742) (w 0x298e35584a694c3 0x29961b6836308a1 0x2802533c8950d95 0x8f42d24a01870a)) (q (w 0x1f942d14a698b82 0x71428e47e58b42 0x1966311865894d7 0x27da536c5530c0d) (w 0x280c18149f78812 0x29be355857a9407 0x1bcc2524a71894e 0x29ce17d848e8de7))) (q (q (w 0x16e617886eb0b71 0x16e253ac3611299 0xfea1e2c24f078a 0x17ea2dcc3b30196) (w 0xffa1e2c601078a 0xbc4375460184d2 0x15dc35584a88dd7 0x29e61e483ba94ef)) (q (w 0x1b9a4ebc9d70951 0xbf42b14a7b8d22 0x124c355857c94fb 0xe841ef4a7f871a) (w 0x2a0e1d083dc9503 0x1c6a542c8850579 0x2892543c5ad0742 0x28964a9841f08e2)))))))) (q (q (q (q (q (q (q (w 0x17aa328c6510ce9 0x215c2f34a898b96 0x2a2e2e2860890af 0xee2546c6830d95) (w 0x7ac3034a8f814a 0x2a4e10582d89523 0x224e23388930949 0x124a54ac3d30ba1)) (q (w 0x2232537c38d14de 0x97c0bc488d88ce 0x5ec2c88593073e 0x186430986b10cb6) (w 0xe142be417b8a8e 0xd94030439f8c36 0x141c282817a8a8f 0x176443782c7058a))) (q (q (w 0x17fc46c85fb0bba 0x1c0c351870f0b5a 0x5ee35388610d4a 0xa2e283828b0bbd) (w 0xe7e4c7839f0d51 0x196e017809f02f9 0x1f0a358c1d7057d 0x7641604a978512)) (q (w 0x234c4f383fe9533 0x2a6e028817e93cf 0x1eca54ec3430879 0x12041814a9f8686) (w 0x3c3c44aa1890a 0xafa551c7b90026 0x117c4c64aa58212 0x2a8e0048aa2954f)))) (q (q (q (w 0x2aa61e983c90b41 0xafa555c06f040d 0x9fc29f4aad83b2 0x2ac62648aa8955f) (w 0x13ca4a3c3d1128d 0xf243d24ab3834a 0x2ad61a1852a8f4b 0x13ec488c6891221)) (q (w 0x18243e24ab787be 0xc343a789b09573 0x10fc46d83dc9577 0x2af611e82ba91b7) (w 0x2ae622d84631571 0x14fc29c8363069d 0x2b0619d88cc957f 0x93246ac8d506ed))) (q (q (w 0x1ab400d424d8dd6 0x2a8a00dc68911a6 0x91415e46eb8f72 0x2b0e0e081b49547) (w 0x2ac452083350605 0x2982520c4c90ade 0x29863d78789110a 0x2b1611e85c10b45)) (q (w 0xaea563c1a50405 0x1da2564c2bf0142 0x1e8e469833b0f46 0x119c3d981090ea1) (w 0x1e8c35184a708ba 0x81401582028f47 0x2542566c20b1597 0xe2438b495186da))))) (q (q (q (q (w 0x1a5454e4acf8f7e 0xa8415386ea95a3 0x3ac0e3803e95a7 0x3ae43c8452807f) (w 0x258a521ca430bcd 0x15ea52ec95914ba 0xa40c04ad58a82 0x8644774ad7813a)) (q (w 0x1b842c94ad9831a 0x21bc48f859095b7 0xc0c1e88452923f 0x29e653c83fe95bb) (w 0xc7256fc09d0301 0x10041fd8ae18656 0x2b9643085da95c7 0x16a2573c3af0b51))) (q (q (w 0x2ba61d785a104aa 0x1004304831510f1 0x165c2c9839b0b56 0x8340c24aeb898a) (w 0x2b764bc8adc95db 0x822577c1af04e9 0x1b92578c17f02fa 0xc4c18146d78dae)) (q (w 0x181c1b6848e95e7 0x1fa42bc4af58c12 0x17b42f584fb0b56 0x2bde47b88328fd3) (w 0xffa529ca5314b9 0x1ad252ec335065a 0x2be6274852b0d8a 0x241e29589070b2d)))) (q (q (q (w 0x10041fd802d15c1 0xac01684f895c3 0xfec1898adc95f7 0xfea57ec8cb0802) (w 0xf2c22a4aff8866 0x17f2580c9dd0772 0x27c40754917922e 0x3ae49c82fb08ea)) (q (w 0x246602b80591231 0x27c607f80a70239 0x158a581c5bd12d1 0x182415d81e90906) (w 0x15443034b058c0e 0x14b4224860e960f 0x24ae49586089613 0x14bc30784410c11))) (q (q (w 0x10643f286071256 0x16f42d08b0705da 0x136c30344419552 0x1b62220c5bd0882) (w 0x179c12884d914da 0x29422085eb12ee 0x16f42d185a105da 0x14e41b1853e8883)) (q (w 0x24ae18683788a5f 0x29da583c3890af9 0xe243904a77870a 0x235646a84a88e43) (w 0x15c42974b0b870a 0x2aa419a830303b2 0x2c3626c85a105da 0x1264587c5710c1d)))))) (q (q (q (q (q (w 0x15540ea853c9623 0xd2c21782ad0db2 0xab612882f905fe 0x28aa217c449161d) (w 0x2c44156842f0ae2 0x2aa41768441075e 0x16840528b0d0bd2 0xf9458742ad8b46)) (q (w 0x2aa42d082ad0fca 0x10be167877e855b 0x146447e81c30bd1 0x75426d86d90606) (w 0x112429b853f158a 0x15a41f287e5046a 0xbb455482ad136a 0xab62d185a1014a))) (q (q (w 0x11262b4854f0a71 0x153e15f8053069d 0x14bc18183ab0a7e 0x25dc12886d903aa) (w 0xbb42d180a50bd6 0x168415685e709b2 0x168458487e48aab 0x15a41d7854e8ad3)) (q (w 0x14fc29c855505f6 0x94436c81d50a5e 0x179c26c89770bd6 0x168417680a5055a) (w 0x49424a42ad8b46 0xab22a7c4bd0982 0xe141bb45558ae2 0x117c4d7843c8ad3)))) (q (q (q (w 0x73c30a8654935f 0x3c00486668c2b 0x116c30546559062 0x22584c541136b) (w 0x1b62586c21b042a 0x22ba589c21b042a 0xb3c3da8ad302d2 0x1de40094ad3852e)) (q (w 0x3c0048656962b 0x2c5658a8b178ef2 0x1efa58cc6eb059e 0x2c6e1be83890b12) (w 0x10f4367c6cf06ed 0x2c7e0b482dc963b 0x240bf817d0405 0x2632590c199001e))) (q (q (w 0x12c0384b23880e 0x2c9610282030056 0xebc1d48af50f09 0x186c1fd8a0109a2) (w 0x129c20386a90ee2 0x13f43ba83850956 0x15744bf4a018f06 0x1e14304860b09a2)) (q (w 0x116c22f84670ee6 0x1dec3bf82471402 0x15b456482bb0efa 0x2c9430685710ae6) (w 0x1dd43a68713057e 0x25fa500c1d10ede 0x15745658b258c1a 0x182c525878909a2))))) (q (q (q (q (w 0x1ecc3e2810d0c12 0x1ebc22d845f08ce 0x27e2565c1d10576 0x27e610282030096) (w 0x129c45989e70d45 0x2b2c1c287c30956 0x15b43dd87bf00d6 0x7444fc860d0ae6)) (q (w 0x74456482cf0f5e 0x2b4c3a88717057e 0x5840748a01059e 0xb7409c80e502ce) (w 0xa5c13c8b1903a2 0x2c7c15382ab0542 0x279e1a189ae81d3 0x2c3400780130cad))) (q (q (w 0x85437582cf0ef2 0x3a415382a1052e 0x118c30587c481d3 0x2b244fc42a188b6) (w 0x2b2e0098b209403 0x744500ca01057d 0x1dbc3bc8acb15a7 0x22ee16688ba963f)) (q (w 0xcf400948819102 0x2b041bb4b21800e 0x150c4698ac18efa 0x54c16a87eb0cd2) (w 0x2b020a9c3890586 0x1b9430d8681128a 0x4243b983a10b2a 0xe242d681530e9a)))) (q (q (q (w 0x11141e583ba82a7 0xafc0e88b168cd3 0x2b063bc876f1642 0x1dec27e838910c9) (w 0x19ec1bb486595f6 0x2c5e1c48343128a 0x1b9c0af845d0c39 0x12742c987750ee6)) (q (w 0x21943b884c30936 0xe2403285ad02a6 0x181c1ea85ce82a7 0x1e14432c60b0c3b) (w 0x1e0430781531643 0x6b411982410412 0x1dbc13c833d0576 0x2b04389877f0f06))) (q (q (w 0x79c0f582170432 0x24f20a9cb150416 0x2c7a3cdc3430f36 0x24842ed415382a6) (w 0x1e04456891b1583 0x2c9e3c182330482 0xaea48bc9170bb5 0x2ca63c184fd164e)) (q (w 0x1acc595c3890e25 0x1dc432b830d00de 0x19a41008ae10096 0x181c304854103d6) (w 0x16ac5604b2d8ef6 0x1e044568b2d165f 0x8cc120826904ce 0x2ca415d8ac9057e))))))) (q (q (q (q (q (q (w 0x15b43bd877f09fa 0x54c30685710ae6 0x1e0c3b58b1503a2 0xa6c14f829104f2) (w 0x1f2a0a9c0e91102 0xc3411982770192 0x139427185930336 0x243c64b2d898a)) (q (w 0xaf40e881d70146 0x1f6c4bd82410576 0x15c426787d7165a 0x1e32596c7c90fa6) (w 0x75c0048b318026 0x2572599c7d303a2 0x9fc0f585930a72 0x21643878b2d13f2))) (q (q (w 0x137c27e85db0dde 0x2b2436c8233057e 0x9043ed87c90fa6 0x1b5a4aecb330576) (w 0x13dc1c4859309f6 0x2bec01687190986 0x82419e820b042e 0x25743ea857313f2)) (q (w 0xa7c3ee82790daf 0x1b641338233057e 0x1f6c3e487d31592 0xa6c59982bb0482) (w 0x54c16688810522 0x2a444fc495d81d2 0xafc56487c90ae6 0x1ace18686b2965b)))) (q (q (q (w 0x220c38c87cb0712 0x1574262806f005a 0x181c3eb878d0a82 0x80430685710096) (w 0x1f5427e8a910406 0x1f6c4ae85ab165a 0xafc12082670db2 0x1f243e982bb1592)) (q (w 0xa6c599829f0fba 0x54c16688810522 0x3c598495d81d2 0x27e2596c7d30012) (w 0x1f64598c56d0432 0x1f244ae8ac9057e 0x54c1668b2d1666 0x3a444082910536))) (q (q (w 0x2cc436b87d892bb 0x90413387db0b5a 0x9e415d82bf0466 0x2ccc14f87dd0f92) (w 0x2204148829b165a 0xb34074895d0fbe 0x13f4572429f82a6 0x2ccc564829e8daf)) (q (w 0x3a444082910536 0x245a074c153059a 0x2b620a9c54309fa 0x1e3c443429f8ada) (w 0x15b4101495d8b46 0x162c1b4891295b3 0x11743cd4ae58b0e 0x164c34c843c966b))))) (q (q (q (q (w 0x2ce637985dc966f 0x6fc12882670561 0x2cee05284588563 0x27661c3834313b1) (w 0xe8a59eca1d0635 0x14e429d84c30676 0x1f5418687ca8747 0x2d0605185a4967f)) (q (w 0x2d0e0e181bf0405 0x18762a9861d1495 0x2c8a5a2c85909c9 0x25e41a84b238742) (w 0x15b42b14b4788b2 0x222c304860706da 0x2d2e22f89d89693 0x14e214fc559053d))) (q (q (w 0x74415f4b4d8aa6 0x2d4612882ba969f 0x2d4e0e181bf0401 0x1d8e22e845f0ec5) (w 0x2b82531ca630af9 0x5f413b46878d0e 0x2d5e1c284a896ab 0xe5a5acc4cf0b45)) (q (w 0xe244c54b5b85fa 0x2d7e1c7858a96bb 0x2d725b0c38711ad 0x108401f4b5d82b6) (w 0x1a8a01fc3ff006a 0x15cc57146218c42 0x25141788aec96c7 0xdda576c28b0a0a)))) (q (q (q (w 0x299c2954b658686 0x299e22f8343094a 0x241e480870f120d 0xe6c29586e30b2d) (w 0x116c22a84530676 0x131448386a3094e 0x1a6e4f1869a8dc7 0x22483c1ad04ed)) (q (w 0x12a24f1c2a30552 0x7d43074b67870e 0x2dae2b88abe96d3 0x2bfa5b6c2470579) (w 0x2bfe17c82fd0776 0x206a5b6c91516d9 0x1d8e3b1875908ce 0x2dbe39685ad0e51))) (q (q (w 0x2dc620985ad1671 0x255e1cd840312ad 0x22d2543c40d150d 0x1a345404b73861a) (w 0x2dd626287ba8d1b 0x140c1bc88d3064d 0x15f2193c3830076 0x234c36d83790642)) (q (w 0xec04186250c52 0x7d45a843838712 0x18961b685628a07 0x2dde304860703b2) (w 0x2dee12b8b7996a2 0x1cd45bec0e905b5 0x22045be873096ff 0x2e041678b7e9703)))))) (q (q (q (q (q (w 0x5545a54b7f9102 0x1e24167865682ab 0x2dae0ec8b6a9697 0x14fa43dc57110f5) (w 0xe244854b8183b2 0xb2c3e6490b8686 0xbec24a4b838f66 0x1504466449585f2)) (q (w 0x1d8e3b188fe970b 0x23fe3ba82cf0f69 0x2ce2217c42f0f7d 0x1e0420981511236) (w 0x22025c3c7830e9a 0x10343b84b8985ba 0x2d045514b8b8bba 0x2d065c2877c9547))) (q (q (w 0x189630386250c11 0xb6c4404b8584ae 0x2e3e2098a6e971b 0x177c26184fb09e5) (w 0x1b5448088610a4e 0x1eec1c4857b0da2 0x1ec25c8c5431112 0x1ed45c8840d117e)) (q (w 0x7c43de8543171e 0x2dfc5a881cd03b2 0x82c15187c304f2 0x10bc11087170a06) (w 0x1f125c7c8810446 0x1c5c0a08b8f16f2 0xb3c5bf82210446 0x22045c682570326)))) (q (q (q (w 0x2b925bcc88105ba 0x2e3656c856d03b2 0x8545c7c21b1631 0x2de64408b791712) (w 0x1dca5c4cb7b05b5 0x150c2d2844b1216 0x126c3ba4b918f0a 0x2a1c22e87711727)) (q (w 0x23fc233874c950f 0x2a1c3b984990212 0x183c5c8878111b2 0x2a1e3c187850ed2) (w 0x2e46209815b14dd 0x95c1288a871229 0x7343cf8b7f0546 0x1df45c487850a86))) (q (q (w 0x86c58c82db0a06 0x1c4c111842f042a 0x2de410588810442 0xfec4d380ce8a07) (w 0x94428182ba8f3f 0x85410d8b1905b6 0x76415d45039102 0x2c6416d82510a06)) (q (w 0x140e44082150436 0x2a1e57d81b1040d 0x2c545bcc1a31555 0x1dbc0e881d702fe) (w 0x1bc036817c96ff 0x1dbc5bf82050406 0x1bc036865696ff 0x220428182dc972b))))) (q (q (q (q (w 0x68c03782008a07 0x2d042bd4b97843a 0xbc1034b41928a 0x2e6e3068b998052) (w 0x17a40e58369066d 0x145c0d085ed0b0e 0x2c5219bc60d053a 0xcdc56c8b9d83d2)) (q (w 0x2b7a19bc76f0b06 0x2e7e13a82711736 0x2e8610f82191629 0xd9c44d8879091d) (w 0x2c7a5d1c3d50912 0x15c45d2c18d0326 0xcd44e84ba783d6 0x274a5d4c5e90bd6))) (q (q (w 0x2ea42e883d305f6 0x92c1ac832293a7 0x17ec2bb81e1036e 0x1dea0dbc5790bfa) (w 0xbec5ad424b89ca 0x2d6e0f882708647 0x22045d082551312 0x14415e4bab85a2)) (q (w 0x193a5d6c2551312 0x7ac1014baf835e 0x15e25d8c60d03d2 0x2e8c3054bb389fa) (w 0xe843b84ba38c0e 0x8642b68a14976b 0x1de43b78ba30ab2 0x172c3034a158ab2)))) (q (q (q (w 0xa8c14988809747 0x10d424783d10bd6 0x162a5dbc1110942 0x226c3ba4bb98ada) (w 0x12243b9874d176e 0x1dbc5dc851510f2 0x29341b685cb0ef2 0x15fc42b4bb79746)) (q (w 0x220242bc7790ede 0x172c2f48a490546 0x2e8c42b8bb70b02 0x220242bc5cb149a) (w 0x17b45dbc2a9053a 0x2eee15482d89773 0x17a2263c4c70e61 0x162a5dbc517176e))) (q (q (w 0x6843078587066e 0x145c45d856d043e 0x1dac11782d8866f 0x2ee45db85e5066e) (w 0xcde42b8b150a2e 0xaf40288aa3021d 0x248a42bc23d0576 0x181c2a582bb1692)) (q (w 0x248e12888ce9177 0x21e45dbc3430ee5 0x5bc48083950a52 0xb7425181250d46) (w 0xb942c187751773 0xaf445d81cd06fa 0x1de43b789230576 0x1dc420685750be2))))))))) (q (q (q (q (q (q (q (q (w 0x182422d87830e62 0x181c2a5877d0a82 0x169c3c04583866e 0x169e4c68b230736) (w 0x169c3b984430c1d 0x1a8c48085270986 0x116c206815d094a 0x9da2d3c0f70efa)) (q (w 0x2d7c08781f10136 0x1dd44b9847f090e 0xaf40e681d70b4e 0x22042b682370576) (w 0x15042a585830ed6 0x1dbc3b886090c0e 0x1cc419b87830ef2 0x8940b684c08b07))) (q (q (w 0x121c5af849b1176 0x1dbc20b82e508fe 0x18242ba85f10ef2 0x152c15d8b490aae) (w 0x2a743b9416d8c0e 0x183c35184430d2a 0x116c3b5815d094a 0xdf45dc42e581ee)) (q (w 0x104c17288bb0446 0x7345a4816d0eea 0x1de43b782bb057a 0x116c39883370f06) (w 0x152c3be85410c12 0xe54181416d8c0e 0x5b60b6858285cb 0x114a19bc7030d15)))) (q (q (q (w 0x226c501447f8212 0xb0c084874c8b07 0xcd419588668b4f 0x1dbc4d0853e9177) (w 0x2bf2501c4c90ade 0xe142634a9d893a 0xb643ba80f10ed6 0x25c42d0849907b2)) (q (w 0xd2c1818a410756 0xc1426487790ede 0x182c33944c78ee2 0x285c1a782fd0d42) (w 0x7240e2877f098e 0xc458a89c90a1e 0x1da418c8317004e 0x90444282b703aa))) (q (q (w 0x15bc3bc876f047a 0x131e02a85330992 0x1a8618d8007076d 0x285e18c83b30cad) (w 0x2906181834b0d41 0xc5c4ef83b50cad 0x1e3c50b8a4105f2 0x14cc02a84c70b52)) (q (w 0x13242b787790ede 0xed41a68656898f 0x69458a4533944e 0x16a433982550aa6) (w 0xc5c50e85330b42 0x14e43bc82fb0626 0x13242b784c70a5e 0x27454e831a93bf))))) (q (q (q (q (w 0x1482513c0070142 0x6ac4e4818d0892 0x170c51386570632 0xd341d585a10b8e) (w 0x277c181878f0a72 0x1de42b784c70a5e 0x2c52513c4c90ede 0x15bc29c8a9d974e)) (q (w 0x143c5594afd8992 0x171c57e818d0ace 0xc6c1d485bb0b42 0xc0c513834f000a) (w 0x131c29c852f13be 0x13242b787790ede 0x1324501878e8753 0xea40ed853e898f))) (q (q (w 0x19ca4efc4c90ade 0xc6450b84c7148a 0x286426487790ede 0x154433944c78752) (w 0x1a8626483030d42 0x28640f4823d0355 0x1e3c17e856f0a7e 0xdfc1264a038992)) (q (w 0x186c37785770702 0x10341ee868f0d12 0xe6c1e780f10e62 0x1dfc29085a10392) (w 0x280c2f8854b0b86 0xc435083bd1562 0x272418d84fb004e 0x1dbc4ef84c70ee2)))) (q (q (q (w 0x16343bb876d0ef2 0x1e0c18284c90ade 0x9361d48a190a82 0x16842e385c30355) (w 0x192a0d5c2fd0756 0xf7433c84050816 0x1b444698689008a 0x22c38983890aee)) (q (w 0x148433981c50736 0xdbc1b485510efe 0x6ac1818355046a 0xc6c27d8afb004e) (w 0x1de43b787711392 0xc1429187770eda 0x28640f485410f06 0x13242b783a90a7e))) (q (q (w 0x131a022c24d086a 0x934022894300a2 0x13242b783a90a7e 0x2843018456808b) (w 0xed42d085a90ce6 0x6ae206871a8143 0x196c04c80f10e62 0x1da412285a90736)) (q (w 0x171458a81bf0352 0x14fc50c81e90ede 0x8d62d584c90ade 0x103438d82730ed1) (w 0x196c04c80f10e62 0x19cc443839b014a 0x2843f285ab046a 0x28743b889df0cae)))))) (q (q (q (q (q (w 0xcac1898317065e 0xea450c804505f6 0x15bc3bc876f0f06 0x26fc58a40458992) (w 0x14cc50c853f03d2 0x15bc17c832b062e 0x1142e085bf0992 0x28642898b9c8133)) (q (w 0xc0c52089c90a5e 0x1de43b78a170132 0x17042df84c90ade 0x144c4d64099808a) (w 0x13242b7876f162a 0xc0c29781d5008a 0x16fc2b787790ede 0x13242d480450b82))) (q (q (w 0x28418b88848143 0x13243b780990b52 0x26602284c90aaa 0xc0c19589bf1539) (w 0x17044d085390a5e 0x15bc3bc876f0b7e 0x11404c80050992 0x114264856f055a)) (q (w 0xc0c1898532808b 0x1de43b7853f0a5e 0x16a404c80050ade 0x76c26480450f1e) (w 0x143418140458132 0x8f42d140998a9a 0x8d650a85888143 0x2c54050c5c50141)))) (q (q (q (w 0x219c27c81c10aa6 0x13240ec8539008a 0x2e9c2b3424d8ade 0x76429c824d0a5e) (w 0x1e3a126c56f0992 0x112404c8b15047a 0x7043bc876f049a 0x14e4022886709f2)) (q (w 0x1162b784c903b2 0x183a04cc5110605 0x5ac595424d8ae6 0xab622d837d097e) (w 0x9e433a803b01c1 0x82c10782d90c32 0xec01c87e686ff 0xb1c162837f010a))) (q (q (w 0x11ac23481190236 0x5ac3a687310e26 0x1d9409c816502d2 0x2121c0c7770eda) (w 0x46c08b862b055a 0xe423187730932 0xea60dd8578855b 0x18bc31383890109)) (q (w 0xab436e83a901c2 0x45c2fc877f0072 0x2df2070c11b0232 0x1b6c2bd42ad82d2) (w 0xe2c01d80850c52 0x1cc407086190cea 0x46c16382c5055a 0x1d94235811708d2))))) (q (q (q (q (w 0x100c3bf87770eda 0x17b43c140858bf2 0x9c2070c403080e 0x103439a41178532) (w 0xa642f642ad8f86 0x101c206873c8717 0x1d2420488268753 0x104c39d43a98752)) (q (w 0xa5416f43ab8ffa 0xc3427343bd8436 0xf3e2ff870110b2 0xe6617d82fd0731) (w 0x290c4ac8405897a 0xe844b786ac8817 0xeac40444c7898a 0x231c3f043ab8752))) (q (q (w 0xfdc196830289cf 0x12f41d2844508e2 0x15cc47443a58932 0x14ce0d680d08a1b) (w 0x152e1fb832d1345 0xb622a6c4230b51 0xe345314555842a 0x1dfc10582210e26)) (q (w 0x80a2b7c8cf05b2 0xdf425e404d809a 0x170e18e83fe8b7f 0x1c4c3a6838d146d) (w 0x171e09c816702c2 0x182026c04d040d 0xa8c58a406186de 0x704103436f8552)))) (q (q (q (w 0xb3c3be45ff838a 0x100c2f683aa8c53 0x108c0d28aca8c5f 0x75c56f464b89ae) (w 0x1afa33cc2bd057e 0xb8626982e1060e 0x51c389815f0ee9 0x57e20e8946828f)) (q (w 0x133a265c2ef0995 0xbb432d44cf85de 0x1a861f387a48cb7 0x151a334c0a30cd1) (w 0x13644e845478092 0x1c6e24e88548d7f 0x29d239ec5711199 0x4c36c47a585d6))) (q (q (w 0x1f962b98ac68db3 0x241a14fc195053d 0x18345b147e7819a 0x18760c9861c90ab) (w 0x25fa433c00b1105 0x23b433948838f32 0x5de0bb86148ce7 0x2e22075c30101d5)) (q (w 0x23dc5d446158326 0x1a1e0148686918f 0xb82466c5711649 0xc2419342e1861a) (w 0x23a63cc8a30864f 0x2b72483c4271449 0x2c5754947875e 0x14e402a834e92df))))))) (q (q (q (q (q (q (w 0x66436c45378a6e 0x25fe1228aa28db3 0x241a193c415064d 0x12744a349078932) (w 0x25be24e896e928f 0x1eea4d0c1e90ac5 0x23c24d1c5731452 0x75c36c8b4b0346)) (q (w 0x23c644082bf169e 0x7c4375825705b1 0x1bae0d28ac903a2 0x168a4d6c90505b1) (w 0x28224e4c78f0ba6 0xe8455349d18052 0x1a4187837893bf 0xc3e12687ba80d3))) (q (q (w 0x280e1108223159d 0x2b2c504c28f05b1 0xa541478aca942b 0x14de26d8536942f) (w 0x136c2c34a1985fe 0x2240384a2589b2 0x28c60148274944f 0x195a259c4b30c1d)) (q (w 0x9d41388a31013a 0x29065b08718946f 0x1a94521c7031279 0x298e0d788c6948b) (w 0x12a45ab83870e4d 0x13cc50e852094eb 0x2a764f28772943b 0x81a551cad704e1)))) (q (q (q (w 0x24441f04a37946e 0x2a9e18684fd1223 0x1c4a563c38516e5 0xe141c4877502d6) (w 0x188c330828c959f 0x198601480d0851b 0x2b5e41f84fd10a5 0x14220cec6530339)) (q (w 0x117c1ce46538d3e 0x1a7e1c48718873b 0x9c246dc3a111b5 0x13f43c14add95be) (w 0xc34473877a95d7 0x14bc2b34afd860a 0x13f4427452f8a72 0x4c57845679076))) (q (q (w 0x86c0cc8b0d001e 0x4c32e4b25842a 0x86c10a8b0d001e 0x20ac3ea828f1657) (w 0x3c009867096bf 0xa645b1c8330012 0x2df60e18215051e 0x13e25c4c9450fbd)) (q (w 0x150c5374b3d967a 0x201c2d6880a973b 0x2ea64808ab4900f 0x88c1478295163d) (w 0x195a5dcc8cf0ada 0x2b24102804b0016 0x2ef60ec82bf1402 0x4140858763170d))))) (q (q (q (q (w 0x2c7c12b891512fe 0x7441b78ae50392 0x3a439882791592 0x2e1e111856d177a) (w 0x2efe00881d71401 0x15b41118b870cae 0x2f062098b38970f 0xafa5c3cb8711fd)) (q (w 0x2c00381d11662 0x1d3408487729787 0x2254252846708ba 0x2c7c2ef89150df2) (w 0x1e0c27d81c90826 0x2e1c5e1836f15ca 0x1cc413c81390f0a 0x88c2b68bbd01d2))) (q (q (w 0x1bcc2ef4b8791fe 0x182427d845b0de7 0x104c13c825702da 0x21b25e2c0e90e62) (w 0x4941be86090b56 0x2dfc0e4816f0b16 0x15b415b8bc50566 0x1e0c20982790272)) (q (w 0x2f1e074873111fe 0x116c23e89d90ee5 0xdf443685ab0c12 0x1c4c0b780650b16) (w 0xacc5bf88f10392 0x104c5e38915057a 0x2f0c500836f0f06 0x4e451280070016)))) (q (q (q (w 0x1df4074873104f2 0x23fc111856d177a 0x289c10349d9970e 0xacc0e481bf0b16) (w 0x15b415f891503ae 0x4140b74a2781d2 0x162c1038bc70112 0x15b40e481bf1686)) (q (w 0x248c5e24bc781d2 0x1e0c5138bc7163e 0x4e42b6822306de 0x248e4ec8b8711fe) (w 0x2e1c49185590469 0xfea11ac56d0446 0x15b45d24923879a 0x88c259858893b3))) (q (q (w 0xd0c54e4b878ada 0x176c37789010a52 0x15043c187811236 0x215c24c824c953b) (w 0x244c17c851f153a 0x95c5a881cd170e 0x2b9427d81c91596 0x2ef43be8279144a)) (q (w 0x27641b781650ada 0x233c1118bb9046a 0x1824257860e953b 0x28940e48acb04ae) (w 0x162a5c3c56d0446 0x15b45c384b38966 0x88c5dc823513b2 0x285a11aca9d119e)))))) (q (q (q (q (q (w 0x289428182df0452 0x8d4114c56d0446 0x4dc1a18a34846b 0x28d607e87bd13b3) (w 0x27454ec09b0579 0x279e07e89e6974b 0x2b625dcc0e9119d 0x289450b826b03a2)) (q (w 0x2f1646782230ada 0x2e945e28bb9019d 0x2e962b682231732 0x2a7a5e2c49908a9) (w 0x234c3048a0b08fa 0x12a443686a30b56 0x12cc3da816f0826 0x1f0c2c58b8d06fa))) (q (q (w 0x233c13c89e30392 0x81c0ec806f0f7a 0x28940c681a315b2 0x8a409c856d0446) (w 0x8d41678bb90e6a 0x12e4092816e8347 0x162c5c68609122a 0x21aa259c2570ada)) (q (w 0x26cc489486b870e 0x288408788ef12e6 0xab43d8849b122a 0x1c0028a250806) (w 0x1eca510c2b304ae 0x2a7e3de834313ca 0x14a450585411635 0x1bbc4698901153e)))) (q (q (q (w 0x23fc0b28a210bbe 0x1c5c25984fb10d6 0x7340ec806f0f7a 0x8a409c8ad9040e) (w 0x1f0c13c8735174a 0x28945e189e30566 0x233c5dc856d0446 0x12ce11a82cf0346)) (q (w 0x147c17c8b871225 0x15b41118a2511de 0x2b9425c86089227 0x15b411189130b16) (w 0x21e43d94913919e 0xdf41ca860913ce 0x1ef4512858b15ca 0xbe40314a0b859e))) (q (q (w 0x5bc505851f0afe 0x289447781390ea2 0x1882031c2cf0f6a 0xe1c5b084a909c2) (w 0x1c5c035886b0826 0x244c3da806302c6 0x15040e681d90f7a 0x943dd88ef040a)) (q (w 0x4e425981b10056 0x2c00287350452 0xacc12b87c304f2 0x88c5128bc313c6) (w 0x68c4678bb90ada 0x289a012c235059e 0x88c08288cf0552 0x940eb8b4b0452))))) (q (q (q (q (w 0x1ec455c899680c7 0x3dc085849b0f66 0x25fc3e089150c1e 0x142c46782570f86) (w 0x81c2ff81b50026 0x88c512816b00e2 0x2ee439a82290ada 0x8d416780251696)) (q (w 0x1ecc55c83928347 0x2454377810b0d2a 0xa8c3e184130bbe 0x9e40e4801304ae) (w 0x1ed446784fb059e 0x15b41118a250346 0x945a58bb90e6a 0x68e11a82cf0ea2))) (q (q (w 0xc0c08583ad08ad 0x282c1ca87b30c06 0x28943da816f13ce 0x1d4400a87bd0272) (w 0x162c1b4837d059e 0x6d21cacae50b0e 0x182410381bf0dd6 0xe540b584b900e2)) (q (w 0x2b941b482d906a2 0x88c0d185870b16 0x1ef45dc82290ada 0x940eb8b4b03a2) (w 0x289a1cac235059e 0x18c46780130546 0x7445a58395020a 0x15b41118a2503ae)))) (q (q (q (w 0xafa031c0250452 0x58c03883958096 0x15b410280250452 0xe5410243ad8446) (w 0x88c2b68063072b 0x2b0c28589ac8967 0x1c4044858b0346 0x2b6410283ad0966)) (q (w 0x15b411187bd00c6 0x2ee411a8229059e 0x2b245a54063804a 0x764102802500da) (w 0x68e111856d00c6 0x764111856d0729 0x8140d1807100c6 0x88c012806303b2))) (q (q (w 0x99c15d40258ada 0x88c56c88cf00c7 0x285c46741a3804a 0x88c51281a303a2) (w 0x28a20d1c0250ada 0xfac30742358176 0x11cc305439581a2 0x12ce1178934875b)) (q (w 0x257225cc0c904e5 0x2b44380451f8482 0x1564305457f8bf6 0x18860f482ba8ab3) (w 0x1bae20984671671 0x12644d9895714c9 0xd0c0358b1c90d7 0x10544f948cf8712)))))))) (q (q (q (q (q (q (q (w 0xdfa477c5dd0bb6 0x4dc03f808101ae 0x18cc03fc38900d6 0x1bec06bc61f0c56) (w 0xb143ce491391de 0x17f42bc846908d6 0x19ec1bc479d8bf6 0x164421b88d8932f)) (q (w 0xb5c5698a16886f 0xaec0f98b2493cf 0x135c26789e705ba 0xa3c120851f05de) (w 0x16b441a49e78532 0x19524f9c8331062 0x4c33887fb0b5a 0x282e4f98009001e))) (q (q (w 0x149c05a834702ed 0x1a04498813706ee 0x288637486e50c3e 0x2ec18688df026d) (w 0x165c1cd8ae11012 0x150c26283891442 0x20f442280f70466 0xafc03280290576)) (q (w 0x80430685730ae2 0x77400c81ad0406 0x1fd63fa81d1042a 0x17e2af805f03dd) (w 0x12c46fc0630401 0x1cac3fa87489443 0x246c2d687f59096 0x289e14c80e90346)))) (q (q (q (w 0x2d419f83470c21 0x187c469813706ee 0xe242bb86dd0da2 0x1d1c2da83270a86) (w 0x159c41d87291086 0x1e043f887a1109e 0x1c400c8a271092 0x3a40d185730ae2)) (q (w 0x74446f806509aa 0xa6414a8a0b042a 0x6b40384747851e 0x5ac09c87470406) (w 0x2d3c51080f705ba 0x282c10a81d111be 0xa3c14c829513ce 0x2c1c32280828e8f))) (q (q (w 0xbc40c2820f0072 0x20fc02f832706aa 0x27e42b9857115ae 0x1c4003800b0712) (w 0x1d2c39685af0b62 0x214c3d387f910a2 0x237c0328747109a 0x5940b58b4f1442)) (q (w 0x8540e882dd0272 0x68c26a8a0b03ba 0xa5414c828f01d2 0x1314490403993ce) (w 0x2b5c41f88470bb6 0xd56426885310a2 0xd9425e895708a1 0x126443581ef06d6))))) (q (q (q (q (w 0x1fd43c1436b88e2 0x5ac09c81a306d6 0xaec119821505ba 0xe244d2436b83a2) (w 0x1ca442185db0a86 0xdac424884f0ace 0xaec02f823306aa 0x43c4fc85730ae2)) (q (w 0x68c03880070016 0x279c14c80e904f2 0x2d3c51088df0072 0xb740b5816503a2) (w 0x2df450b4355842a 0x260a1b5c2991066 0x24043878703086e 0x13142ed86ef0de2))) (q (q (w 0x2044415882d09fa 0x10de4178831106a 0x136c21b81d90a71 0x1c459245b184fe) (w 0x285c004800f0442 0x9e40d1836b0b62 0xaea1b5c295051e 0x3c00985b182fe)) (q (w 0x19160cc80090db2 0x15c432284371065 0xa3c13c81a306d6 0xe44f382950532) (w 0x4c0c1436b86aa 0x10de26b8009001e 0x28721b5c9e506d5 0xa640d1836b035e)))) (q (q (q (w 0xa3c14a8355086e 0x260c1b9857686d7 0x2164480861b09c6 0x13f42ed86ef0dee) (w 0x20d44158543098a 0x20b441788331062 0xdac2b985710c8a 0xa544f3803906aa)) (q (w 0x68c13c828f0532 0xd5611b86d88073 0x21221b5c01302f9 0x20623a3c84d0b5a) (w 0x27623d0c76108c6 0x1c323d3c0fd0712 0x16449e811f0c76 0x7c416c47f1858e))) (q (q (w 0xb623fcc8f50feb 0x18a43de48438436 0x164c48785788c53 0xb22428c4c509fa) (w 0x1e74331c6470cc6 0x141c38787010bfa 0x141e372861b0af2 0x21ae3a682cf0ea1)) (q (w 0x117412a8a1f0ee5 0x86c25385eb1632 0xdbc36d82d9112a 0x29bc3c1857b0806) (w 0x1cc43898b91071a 0x58c0d1842f0272 0x22040b288ff02c2 0x1ac04049218a06)))))) (q (q (q (q (q (w 0xe342bd86dd0c56 0x23fc49082cf0e2e 0x78c435816302ca 0x7740f08549058e) (w 0x68c21785030272 0x92412341e19102 0xaf405283af0592 0x1274084847f0cca)) (q (w 0x11943d887b305e2 0x1044207845b08ba 0x4e443f84a70812 0xe343db87ad0a06) (w 0xc7c2d9865283c7 0x11dc371859511b2 0x11543e0839b08b6 0xcec107894308b2))) (q (q (w 0x150c29489450aee 0x7340ec82330f7a 0x42415f82bd1272 0x1e1c2818139093a) (w 0xb1e1c687b90f6e 0x17ec107824f0cc5 0x1cf2127c543128a 0x2d2c3d18acd15aa)) (q (w 0xb265118ac9057e 0x93c3de81d90ae2 0x4e416387b308ba 0x24041c687b70f0e) (w 0x1aa430d86a30e1e 0x1cd40f186a50e06 0x23fc0b1871702c2 0x784435850302ca)))) (q (q (q (w 0x220416881a3085e 0xcec29487bc88cb 0xafc22b81cd03b2 0x11742fc87b30212) (w 0x764164447788b6 0xe6c23b824f0f7a 0x102405d89a307be 0x186c38184650f62)) (q (w 0x1aa435286891202 0x1cd41c681e30d46 0x1da43c387b70e2e 0x68c217813905a2) (w 0x23fc0b0816303c2 0x140c440886b02ca 0x1dcc19d843c83c7 0x82c07b81091682))) (q (q (w 0x7642b88bbd057e 0x186c381824f0efa 0x1a8c35486a50d2a 0x78409c82d1094e) (w 0x1c4c1c687770eca 0x23fc0b181e3059e 0x10bc281886b02ca 0xd42127c8810346)) (q (w 0x94c04b80af05fa 0x1e0a04bc547025e 0xb643b881ab06de 0x115422b849d0736) (w 0x744490820b012e 0xafc15e81d703b2 0x17dc2fc87730212 0x1cc4127845b08ba))))) (q (q (q (q (w 0x59447f81e3059e 0x2204435816302c2 0xb3c3d9412f8a06 0x1fc39a41e38ee6) (w 0x1eb43c387b70e2e 0x6ac3c1407f859e 0x2c643b882d90552 0x1e0411e83af1626)) (q (w 0x1fc3bc87310ed2 0x18ac31989090b2a 0x14a436686c70c3e 0x8cc19d839b014a) (w 0x2f1422981cd03a2 0x10bc09c82bf057a 0x22040b4816b0346 0x1fe24c87990a06))) (q (q (w 0x18cc4b184030701 0x17c34982f90c56 0xe24186836f07c6 0xb6405f81ab0f06) (w 0x93458987710ef6 0x17c411e83af0b3a 0x1e6408881a3085e 0x1de4085810d0932)) (q (w 0x5ac38981690e62 0xadc1cd87691102 0x78c281862900fe 0x17e423388ff08c6) (w 0x46408d81150bee 0xb1422d846b08d2 0x17ba0d5c1e1025e 0x15e4042878309f6)))) (q (q (q (w 0xb6430d820b0a0e 0x16545a882550dca 0xadc0d58781048e 0x68c21782d10466) (w 0x17e4314807f0216 0x46408d81150bee 0xb1422d846b08d2 0x1db423181e303c2)) (q (w 0x5ac38987770eca 0x140c097846711fe 0xbc20d5c39b1102 0x83c1bf8185082a) (w 0x18cc381861b0f3a 0x23bc37d86f10dee 0x4e413c89e30f06 0xb140f081a3085e))) (q (q (w 0x17dc08c846908d6 0x1d943b687790bf2 0x1c4c0b487310eee 0x4bc23388ff02d6) (w 0xb62127c8810a06 0xaec0e8824f16d2 0x2d2c24c88810356 0x18a403f810d0216)) (q (w 0x17dc2fc846711fe 0x11a408c811b022a 0x784162845b08d6 0x6ae097846303c6) (w 0x82c2bd80850b7d 0x93c48082d90da2 0x10bc0e681d10a52 0x12642fc845b0346))))))) (q (q (q (q (q (q (w 0x5ac389846303c6 0x140c097846711fe 0xd7c1a842539102 0x116c1058085097a) (w 0xd8c1b281ee810b 0x280416c88cd049e 0x114419d8253010a 0x5ac0d187130356)) (q (w 0x2d2c24c87991102 0x18a403f810d0216 0x17e423388ff0a06 0x46408d81150bee) (w 0xb1422d846b08d2 0x4bc23181e303c2 0x221c0f789e2810b 0x168417e836306ca))) (q (q (w 0x4da0d5c44f06a2 0x1ec405d830d1146 0x6ac228839b075e 0x2d443dd824700d6) (w 0x280416c8573099e 0x4343cc85030272 0xaec16787b90216 0x1eb406b86e8849f)) (q (w 0x35e16787b70f0e 0x35c2c984c5061d 0x93c589823d0f82 0x4e42f882bb0466) (w 0x42c24c87990c52 0x5a439a816b0e2e 0x35e16787b90a06 0x1f0a127c49916d1)))) (q (q (q (w 0xb6413c89e31226 0x1ee406b81d1049e 0x1e1c3db87170e6a 0x2d2c04282cf0f5a) (w 0x4e403f810d0216 0xb140f081a3085e 0x464234846b08b6 0x17e42fb81150236)) (q (w 0x78c440816902d6 0x23fc281862908c6 0xe8a03fc12f08ce 0x1c4c3c080858712) (w 0x1c5c04287c081af 0x1fa042c0d7059e 0x23fc0f18499161e 0x1fe097846708c6))) (q (q (w 0x22040d18085085d 0x16b43e140858ae2 0x246c3c040d78f82 0x260a06bc0d7059e) (w 0x1a2448083df0b1e 0x15ec20180bf0da2 0x296c1c484bd0ee2 0x150c19d835106be)) (q (w 0x1da43c085f11236 0x68c21787310e26 0x1264440816902d6 0x28ea08ac5030c52) (w 0xb3c38b838900d6 0x150c19d816b022a 0x68c21785030c52 0xb3c56741159102))))) (q (q (q (q (w 0x68c21785031406 0x186c2bd811b9102 0x4542fd8709049f 0x8f45a882d90416) (w 0x150c086844700fe 0xaec15f8b110c52 0x45644081a3085e 0xbfc58981ab05b1)) (q (w 0x91c126842306a2 0x4345a58b11022a 0x17c415d8ac9057e 0x45624c82eb1102) (w 0x6ae15b8947048d 0x169406bc5f101ad 0x6ac15e844f04a7 0x2c3416c89e30862))) (q (q (w 0x16ac0e8850302d2 0x12f417e82ff05f2 0x11c4440849906be 0x75c0bf81d906a2) (w 0x278c12941ab85d6 0x220415e825b089e 0x26ac1dc42538b56 0xadc11e845301ae)) (q (w 0x5fc05681ab04a6 0xbac0b4812f0222 0x240438085fb03a2 0x150c0e6833b0a52) (w 0x68c21785030c52 0xd7c17e82ff00fe 0xd4423888810932 0x2b608a81d703b2)))) (q (q (q (w 0x42c49780a50579 0x12641a88471015a 0x29608a81d903ae 0x43a056c2a91085) (w 0x45656482bf00a6 0x4540eb81d906a5 0x2960978111014a 0x257a0d5c2ad0f61)) (q (w 0x1a3c345861b0e06 0xdbc0e8805e84a7 0x46c16c405f85ae 0x10bc27d85e30aee) (w 0x1e7a12dc8810346 0x74415d8ac90b3a 0x96c20585c11632 0x150c2fd87090c36))) (q (q (w 0x107c30785710c52 0x68c21785f10936 0x140c0b4816b00fe 0x13742d58881015a) (w 0xe24167871684b7 0x68c2178503159e 0x2ec09b42c99102 0x1c5c39a87b100d6)) (q (w 0xefc1784351859e 0xdd41f183e1067e 0x18a4269830d09fe 0x99458f81750ae2) (w 0x184c03480bf0c92 0x1c4c3b48771030a 0xd443b687650e62 0x271c2bd84d30372)))))) (q (q (w 0x197c46986890c36 0x1c3438087090c3e 0x68c21781390bf6 0x1fc09782c503c2) (w 0x140c0b582c902d2 0x3dc10a82d904f2 0xaec1198881057e 0x18a2034cb1903a2)) (q (w 0x5d62a085430e7a 0x12c4132c9890bd5 0x280430782d71626 0x2b2429f84db05de) (w 0x7642b8873d0576 0x6a7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,562165413822803146531083397763896355340322),(16,125730867955240634914242567),(18,16174817462),(28,1135030814109016247),(31,41376724596111582761792540675497115783),(33,16617053857906804222867419894030376966),(34,133606435250206),(38,130853696225419),(47,2810232856133898233075714226708141656738185246),(48,1067447679351627914),(49,101717107884199),(52,4564072054171206365151415912726589),(63,100063947497533),(66,4908927502813354224978390763847694),(72,2515266406971510306941989988876316),(74,121508115734677),(75,38884381509479354376608882343275528330),(76,75264229494205887253414082),(80,139104530219189),(82,1013421528803418173),(86,16711688361),(88,116560246309013),(107,1117025760709681269),(112,8560117965864955469854),(116,1515673),(117,1139532766214004890),(138,119860391919772),(139,1121502422369714342),(141,12215263313),(147,529896368500471543287483908110),(151,100063947235356),(163,123154966519841),(166,3122240455364105195389349438561857214248787978),(169,309521584107542001946609549368),(170,3948040130967424344078),(175,68917073748282960992985282),(182,5132053817309384619113814988881950),(186,909827188676501613),(187,2435168399753973153798),(188,1378131176279400466),(189,480499473734255572127530993747382554083357),(190,873790146729820294),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(194,14905419600110310195234),(195,873791246241448070),(196,873793445264703622),(197,873797843311214726),(204,107214464712872),(206,1765440743427858438),(207,100616656593031),(209,1974465),(213,9150548930945954291766),(218,1035927981128999046),(219,34714767393885933500583382057903757640672481845282),(231,163830185680906),(240,100063947235373),(241,14631223386),(276,16174817440),(282,12618036865563302813721),(291,1089971177462849682),(293,13208904641871515795486),(294,1892574),(295,15680552215099663548464),(297,849302130551598331172527767632),(301,75264672189034909678936125),(306,1121515066820567210),(318,1116976274834137143),(319,16242229475),(325,13872496541112807530521),(326,2028399433919380983149711151349784),(335,1139547061341700269),(336,8707682909056487833629),(342,9150404799260976144438),(344,1116998273120755879),(355,284383559888293630684606111537190097324087204280369169),(356,12214992977),(368,36271648796553706417479720),(369,284756435538809090376894529542),(370,72846193301957052991029393),(371,125903880405126),(376,14942313105852063088706),(391,122058005332022),(397,117661167575174),(398,126457260597382),(401,123159598211216),(403,4464575976733182926862),(411,3121495),(414,8781523979130564354182),(418,1099011915513651410),(420,76473450479736795956920521),(423,119860459298954),(424,708166386717886369043767877658),(425,9187537018328404467873),(426,1026921332368310440),(437,564559297457987292910505246854),(439,1121502422503882782),(449,34154847844938411757674510),(453,1121523865061171383),(455,8892357587952331268290),(457,12765628834750780399645),(458,8781627543777904312454),(460,131955691233424),(462,29319808829433623911571482),(463,4169432588352093552672),(466,4726366006318911342307970383364251),(468,1117015863091470423),(469,1117015867252736089),(470,139104060448987),(475,981902380739747986),(476,1089988771796639890),(477,1089990970819895442),(478,106115154387104),(482,517249969341432039186687935647780430217282),(487,309520072507500581647427272742),(514,72543851211630997833162896),(517,41875732786451682386022610692290052240),(523,8412728726839155589314),(524,9187505488733838868674),(525,8412692696941886718105),(529,15705358563),(535,16107618416),(539,124806650757288),(540,1661887092546560082),(544,1139547611231772898),(548,1085496717980573866),(566,15973703895),(573,136904768422005),(575,999920078253867165),(580,9335079443521531822237),(584,1135030266232520860),(585,12987016787981636993041),(586,1135028616763613340),(597,2454451367624149555046293497446417),(601,132504104657065),(604,968375087236792473),(611,35063092001902990348443728),(613,16242262243),(614,14020088509751603503133),(615,1958115),(616,136355885244595),(627,67102135172563114608607318),(641,1491104),(644,13282196222757367775272),(646,127005875323022),(653,1117024664621465768),(654,1080992019110232232),(655,9298276039463032791223),(656,1117024664621220008),(663,76171182144862937689718954),(665,7896030714098919596178),(667,8781708650907428405452),(677,70428415494743934782554306),(678,1094503367748239538),(679,5111724360241326109880550195560603),(682,12953518253),(684,139104395952301),(687,1135039063399416012),(688,1135039063399415980),(689,1080994218401956012),(690,623997044324487282064988283088),(691,9150675058121249792105),(692,1504264404458881038),(695,58337459666652676529324062),(703,37783211994029852128403482),(705,76473745596118426447315138),(723,8080372030950865346590),(728,873796194043773062),(732,8966117537701804040339),(733,1139544311555875029),(737,69521425955105635021537414),(739,871568124268244830591187165214),(743,1117027414004367540),(744,1135041812513849524),(745,1135043461982617780),(767,130857521455246),(768,67103352950434545674936499),(776,2028448957264014187361744988487686),(778,1139542660073562272),(779,15089733908562725388294),(780,15089887040847405711394),(781,3481969),(782,1139547061408850093),(783,3547423),(784,15906259117),(785,14499591230488700059682),(786,1139544862251368620),(787,3481873),(788,15704965226),(789,3547409),(790,3449113),(791,8560298174177856389209),(792,3514649),(793,3547417),(796,3514653),(797,3547421),(798,240188175866838093827227697166),(802,125356406571176),(803,14647165183078376472610),(805,71939720365713015237345447),(806,3350827),(807,14966636683),(808,11326751267404990971970),(810,8929034874177625145458),(811,80273610948638),(812,11252964273515818975266),(813,116009685147786),(814,1035908187906162790),(816,963853893275631759),(819,1089951383434608754),(820,133055739748507),(821,3547457),(822,1080944184179867760),(823,702641815480746012),(824,1116972981198831736),(825,9298276039463033012434),(826,15052993570294320398402),(827,1053922586415644778),(828,106662963896454),(829,3023183),(832,3481935),(833,3514703),(835,8191322758107928584327),(836,3383639),(838,284755528881373903497283764246),(840,3514711),(842,3383643),(843,3416411),(844,3039579),(845,190770234048526),(846,3514715),(847,864770300876300352),(848,119861331779735),(853,3023201),(854,12322906983029065572432),(856,1261707),(857,34156139369264188121342032),(859,3449191),(860,3481959),(863,1080992019110232231),(864,8523395679932775022793),(865,3121521),(866,3416427),(868,32342381650910976496189482),(871,190770636734478),(875,15532703509397612847160),(876,1026919683100868776),(879,1860050425496748082),(880,3039591),(885,309521584107469916310260129817),(886,1558304301049856026),(889,36573843403009611417452576),(890,8892402621749313249456),(894,981878737481195666),(895,119858714083474),(897,3416445),(898,1103514963975757970),(903,3383667),(906,14161428627),(909,1094495120471548102),(912,1008885488952279121),(921,684627416971264024),(924,9150454355355659141272),(926,15839617226),(930,9150666047626010296409),(931,9298249016208954138736),(935,188571210792974),(938,5132063720829920483788770644697288),(945,1135030266030686301),(947,133605831188693),(964,819735405792378934),(966,864771402066083904),(967,133605831123122),(968,963869287847886934),(970,981864992377716826),(971,1008886590141939808),(972,122060556427459),(973,37783101309053563839152154),(975,67103352950441142543122578),(976,9150566931049000927325),(978,1026942225639629000),(979,2292177231885288956765931787395086),(980,1135006073687965820),(1008,963850593868234838),(1010,127005405561001),(1011,118209782366343),(1012,616559428347343398083389521968),(1013,37783212016548399215509552),(1014,106115154313369),(1016,2535581007247497377216003957800977),(1017,5030639290387257416679358402330774),(1018,106115221512359),(1020,869295895434666151),(1021,1134987379708313724),(1023,869296444452053116),(1027,9298249001915302977622),(1057,12953518249),(1064,2454458798891753094050231674617904),(1066,1076478522535624838),(1067,1099011914372391068),(1068,3383655),(1069,9150621011627119288416),(1070,9150621011629736509529),(1071,69518842983037269615321177),(1072,3449209),(1073,3088753),(1074,1139547061408858292),(1075,68916963040788673358667911),(1076,1657386792527921249),(1077,12215091228),(1078,36574286124865180886564896),(1079,13872496542763753201752),(1080,36574175471427834488602680),(1081,824256599686439062),(1082,614090803816416130059610947782),(1083,1026940026280878283),(1084,9335079443522806939842),(1085,15771943054),(1086,101167351931015),(1087,12987016787981636935697),(1088,1573046),(1089,8634076146574324023500),(1090,1094481374092542086),(1092,309521583996834513706558095408),(1093,139104596893867),(1094,37783211944479808718897181),(1095,1071984270166999223),(1096,1540347076943732758),(1097,37782916796574629366071325),(1098,3514721),(1099,1085473625417785504),(1100,2892123),(1101,9335079445721964413122),(1102,1139531664957218976),(1103,16980418780),(1104,3449175),(1106,255042247670697459528776204305),(1107,999920078252826651),(1108,36574286084332233813327894),(1109,8966117537150907105427),(1110,1089999759597133854),(1111,12953428128),(1112,1117027414004408500),(1113,9150593984536427307062),(1114,29319698144468883111936022),(1115,1135013221050491004),(1116,2072805),(1117,1094503917571219657),(1118,1139547611231617208),(1119,15973753047),(1120,106115221569709),(1121,1458315),(1122,1008900334574157920),(1123,9187577558973266985127),(1124,130857655730342),(1125,122060220686486),(1126,8818534579561804955842),(1127,34156102421726243607232529),(1128,1139547611231699122),(1129,3383631),(1130,3579064711052293046286),(1131,3579064711052024610830),(1132,114852565094406983399596124),(1133,34759975017706604842237978),(1134,2744607),(1135,833266548190036110),(1136,31435871735624143372337174),(1137,26297162202972728093491217),(1138,64680778336666088837922830),(1139,127558852591799),(1140,599233709365916789913845137612),(1141,130857387450534),(1142,16309330130),(1144,589328374186984633894771507342),(1145,1071962826468565134),(1146,12282405034),(1147,16711983288),(1148,101167351906451),(1149,101167351931027),(1150,1085498366644265136),(1151,15033876576),(1152,3383659),(1153,3088747),(1154,1116994424628682904),(1155,616567287988934789903635005634),(1156,3449203),(1157,34156139382768386577874961),(1158,34156139382775536759210026),(1159,3039601),(1160,36573843362474464784089110),(1162,12416622746),(1163,37783396497499936803749944),(1164,16616688715103144019930474951534026758),(1165,1135043453391888414),(1166,3416435),(1167,299616552599090951114170499154),(1168,55012471179560851756941342),(1169,9039904513996642492566),(1170,1071985919098314891),(1171,1071985919098216587),(1172,1666466560019808306),(1173,1504258906229702670),(1174,16980344949),(1175,999920078253867155),(1176,3481963),(1177,130853293596814),(1178,106115154444457),(1179,5679292583396151345286578035630095),(1180,122060489121946),(1181,71939646493174924548374592),(1182,14020088508102268911676),(1183,9150449786876590481433),(1184,1062970471224410176),(1185,1094495120404332698),(1186,13577366650333239574576),(1188,27808651554922487624187926),(1189,999917328870465671),(1190,8412710712439907877058),(1191,8560262133286209257536),(1192,5030634340744122614717987021234376),(1193,9187505493132019597506),(1194,9150449853405299318936),(1196,76171514204269013838266580),(1197,13872496542762007986201),(1198,9298276039463032791218),(1200,7084382990303103352984),(1201,75264635363109006095352008),(1202,1121515066820534441),(1203,133602945056918),(1204,134156727894199),(1205,16308953242),(1206,8966117539351138853014),(1207,503659944503287296245360290675287229521970),(1208,8966135555399117086874),(1209,139104597319899),(1210,1121530462063894697),(1211,136905573990569),(1212,999919527894032538),(1213,133605831098551),(1214,693282995252667918627511648273),(1215,16376553619),(1216,1504258905759424519),(1217,13356005721448725102666),(1218,106115221397657),(1219,3948044635120968810538),(1220,16443154602),(1221,299615645461932312132019552281),(1222,29319845736440270149648410),(1223,1585329197751697440),(1224,1071985919098437771),(1225,194069171617862),(1226,3579064711052293357600),(1227,202865264607246),(1228,134156727763127),(1229,16308953258),(1230,133602944966795),(1231,264950604278852041718247383122),(1232,1080994218401956011),(1234,1697919189174255696),(1235,999917878962176135),(1236,1121523315305275561),(1237,1121520017039089872),(1238,9150454355355390812312),(1239,29319808793404826892607514),(1240,12618090917005437370455),(1241,1067476821644869837),(1242,16980475997),(1243,13208413754460270772294),(1244,824256049930616982),(1245,29319845722928921511723030),(1246,869295345343209638),(1247,9187550532427432263849),(1248,8781695141208057634985),(1249,9187550532427431993513),(1250,15772475614),(1251,37783212016548400826384464),(1252,9298276039463032750258),(1253,139104933011692),(1254,1094492919233298567),(1255,75264118786712700272050370),(1256,999917328870269063),(1257,5111783787408652626005323712725159),(1258,5030592245946530158944270576828599),(1259,36574286156395326617550880),(1260,264946674421090795667916505102),(1261,29319845686892974311727121),(1262,999919527894007947),(1263,284755528844466903997535723546),(1264,128106058088617),(1265,9187505475537685807239),(1266,15973753051),(1268,101167352135815),(1269,1121530462130938039),(1270,15975173134797358104608),(1271,4169450606598088638534),(1272,703177750965524787600633831443),(1273,1135043461781430389),(1274,1878051077896093722),(1275,12618009843415447429145),(1276,8781523974181889466514),(1277,34760602292582301121052759),(1278,309521584070648513799190675530),(1279,136902151168160),(1280,130854904266922),(1282,1612345848116297815),(1283,106115154288793),(1284,106115154485424),(1285,76171477310752275358351477),(1286,1860035030454779926),(1287,73148203422957272563351750),(1288,9187550532427432255689),(1289,11409793163),(1290,71939498851663392659570856),(1292,1071985919300223194),(1293,1139544311555596466),(1294,74962256325246109491724454),(1295,14698299549),(1296,6826119562772775919755),(1298,132507124932784),(1301,76171182144862937689981130),(1302,73148535482366097423524041),(1303,70730351792736861997449354),(1304,828762947891355783),(1305,133603012305062),(1306,38883610500585921545177509721152864270),(1307,71937875493145060983259166),(1308,8191327264457543041159),(1310,136902151168176),(1311,1585386372356243488),(1312,475412499994156857765616943118),(1313,15385147569556775731260),(1314,13023964328121953124412),(1315,1121523865061171353),(1316,1139547610493149365),(1317,139103993299117),(1318,139104932823221),(1319,133053122248874),(1320,133056947904739),(1321,5111783787408652626005325860470993),(1322,100616455241875),(1323,118209782268051),(1324,12282405018),(1326,1049460773398061206),(1327,71939646596776410830545111),(1328,73450582456298422295117878),(1329,9187577558970179969191),(1330,1067475172176052429),(1331,264948790668730163490267070493),(1332,136905506832565),(1333,1080992019110232241),(1334,139104597401773),(1335,34156139337730741036646417),(1336,34156139337732942207516704),(1337,8265136760399987286172),(1338,12987588770973440737312),(1339,4169450606599229603872),(1340,599230082440861471039386992786),(1341,3039575),(1342,1080994218402029740),(1343,34155991763778151360233489),(1344,12618090910408166268950),(1345,12618090910408166268998),(1346,1094481372414820486),(1347,1071983720075231367),(1348,1139547609419415733),(1349,139104530170037),(1350,2974031),(1351,1089988771796639923),(1352,139104596926637),(1353,12953518129),(1354,1135041812513890484),(1355,9150404751430072582169),(1356,15772041370),(1357,873792346357121158),(1358,11946614931),(1360,8412728729037172129949),(1361,58639691477378641496760458),(1362,14698234013),(1363,36574175471422336863240214),(1364,133605831155925),(1365,1071953479478681735),(1366,1925274),(1367,8929296117594790117546),(1368,1094503917571219669),(1369,1071984270166999209),(1370,1630361895557619754),(1371,70424393500982588605923350),(1373,34760417753075723381850126),(1374,16308936874),(1375,8781708649257623699594),(1376,36574286205938771480215602),(1378,136905506963637),(1379,34155954870290006558375958),(1380,1392787),(1381,8781677098768646111400),(1383,869283246352506910),(1385,130854904266925),(1387,9298276032309361516649),(1388,132502963699878),(1389,1616856045618741298),(1390,58639691477378641496719494),(1391,873796744135131270),(1392,8486502191235264069775),(1393,8486502191235264069766),(1395,1094498968963571890),(1396,1094498968963571893),(1397,1116954837042126878),(1398,154695908942040670056164735454049429049322831961492369447328096273),(1399,127005942538390),(1400,8781523957687335862406),(1401,69823878766432928203858114),(1402,9335151502766045298844),(1403,15369437304),(1404,32342566145363964701524006),(1405,1071983720074961031),(1406,1044935724702949406),(1407,41210976767120716790848391944898527378),(1408,599230082477750450636423577739),(1409,1139547611231699127),(1410,9335151511563212169394),(1411,1657386792259026961),(1412,16979435613),(1413,4169401058205691543566),(1414,1026926829993599111),(1415,1925342),(1417,68915929924028158407221394),(1418,98967590600734),(1419,37783101309053011197304846),(1420,100067639132328),(1422,3394610781114079592462),(1423,1071955679173214238),(1424,9150675061424213950494),(1425,299616249703458678613349761050),(1426,8781677105915740168334),(1427,5111781309108619257439356522528798),(1428,5111781309108619216911907678519326),(1429,8486529200736387342438),(1430,864790096045736000),(1431,74051171081433012991623218),(1432,8892204436974879334546),(1433,864790095978627136),(1434,37783101309056312618221594),(1435,287236849347498364010905354266),(1436,36574286124867380446691360),(1437,8191340768108123209875),(1438,8781690634858845749382),(1439,1035945574924869696),(1441,130854300237993),(1442,1860043827621675046),(1443,8634076146023963771018),(1444,1139544862184259755),(1445,100065357152390),(1446,9335124487216131580074),(1448,12416622762),(1449,101716235460750),(1450,58639654561363699512197254),(1451,1585329197751664672),(1452,1099011915781783730),(1453,828762948696940715),(1454,36574175471427282584936465),(1455,8486335540454650331200),(1456,3579064705551916212238),(1457,1116991675178483832),(1458,1504261105521393678),(1459,1585320401054203921),(1461,129207784652938),(1462,1089972826864304274),(1463,9298248963432396005392),(1464,309521584070576447955660963865),(1465,31133418919791602235080726),(1466,8486321992267675230262),(1467,1139544862250860715),(1468,1071953479680008327),(1469,1139542659536691372),(1470,869296445190447224),(1471,8781460923785495584798),(1472,130857656139978),(1473,119859653820506),(1474,9335133493862879109292),(1476,911200038324734293855363924016),(1477,113646922795238020455055385),(1479,869294795721679020),(1480,36574175493945280184918033),(1481,122609975689246),(1482,80274080784414),(1483,93469830946951),(1484,130853696102535),(1485,122607358894215),(1486,309519165923789311318398599185),(1487,67404772608979124358529162),(1488,132503232192542),(1489,139104932954293),(1491,130307899891742),(1492,1860045476553515050),(1493,9039990064794825138206),(1494,16443154571),(1495,127008559784075),(1496,130307094585510),(1497,13577348635934797389872),(1498,963833548283469854),(1499,119853948690462),(1501,136902151110825),(1502,130857655730206),(1503,15973351563),(1504,36574286124867378299011097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c4214824d0a39 0x68c28185eb0bd2 0x28121bfc881015a 0xe063b8877b115a) (w 0x1c0c2fd85ab06fd 0xb64105857b0da6 0x68c217817500fe 0x140c0b582c9014a)) (q (w 0xf140a643a39102 0xde41a3833f060e 0x1c0c316868106ee 0x1904321806b0176) (w 0x1c5c39a87b10c7e 0xb3c1a887ad0f0e 0x15ec49b8378860f 0x18cc30d86810806))) (q (q (w 0xf8c349868f04a6 0x1dec2d0830d0736 0x2c7c05f8573099e 0x1cc438987690ee2) (w 0x3dc123858d060e 0x13542d582bb1592 0x2c6403481d1057e 0xe8c13c82d70546)) (q (w 0x5a403f812f0272 0x17540d1842f02ea 0x2941a98629015a 0x2204281816b0592) (w 0xafc1d2854e80d3 0xbe417d833303a2 0x136428e8b1905e6 0x17ac2f385730546)))) (q (q (q (w 0x126c20f825b0c1e 0x2b40d185f100d2 0x74452740699102 0xb3c3dd42539632) (w 0x13f42ed425b8ef6 0x42c59d82bc860f 0xddc03288f0867f 0xaf458c86830322)) (q (w 0x14a408788570d96 0xd0c0e681d703a2 0x1034553419183c6 0x1dc414180bf0747) (w 0x10bc39887690f06 0x8d21d2c8810346 0xb3c39a87b10356 0x8d6281888102d2))) (q (q (w 0x16841c983af03c5 0x183c2b884cf0c52 0x1a2434a82350936 0x10bc27e85770da2) (w 0xb3c3e188810346 0xe6c1a28628846b 0x2ec07e8949119e 0x12643d881ab03c6)) (q (w 0x68c217824d0936 0xb3c39a816b0e2e 0xd16281888102d2 0xebc2bb843903c5) (w 0xe6c3c183a509fa 0x96c31485a1046a 0x183c1268571099e 0xb240b481a3085e))))) (q (q (q (q (w 0xf16440850302d6 0x4421ccb131401 0xaec15f823d021e 0x1dec02286290322) (w 0xb240b48779074a 0x25fc440850302d6 0xd1411a825a808b 0x183424d8499008a)) (q (w 0x4442d580d7078a 0x2940ba807f025e 0xb2403481a3085e 0x116440850302d6) (w 0x1e0a0c8c0fd06a1 0x78c0c887311716 0x5ac09c849b0932 0x646281888102d2))) (q (q (w 0x8d63e182cf0f05 0x183c2b9825b09fa 0x82c16c82790322 0x187c30d88610af6) (w 0x271c38687090e0e 0x1a416480450bf6 0x140c0b580a502ea 0x4bc44081a3085e)) (q (w 0x1cf43de404580fe 0x15ea034c5410a86 0xcec03480a59526 0x1c5c074806b0ad2) (w 0xe14097811102de 0x1aa430d86a311a6 0x1fc2818139131e 0x23fc44081a3085e)))) (q (q (q (w 0x84a0bac2cf008a 0x21a42bd81b90cb2 0x15c45004191870a 0x1ef4175821383b2) (w 0x8840c8854300d2 0x1e1c3db817500e6 0xb140f082d1059e 0x263c354861b025e)) (q (w 0x10bc03f85030272 0x11447f88810346 0x1df42b88bbc80d3 0x1c4c0c882210a86) (w 0x4bc16281e105a2 0x4e44c786a90c36 0x68c217807f0a06 0x1d9402288ff1102))) (q (q (w 0x1e020bac0690eee 0x130c5898593047a 0x14e45de82eb0466 0x15c439e82bb1592) (w 0x150c2fa877d03b2 0x263c351870f0a82 0x10bc03f85030272 0x11447f88810346)) (q (w 0x3a405280690ef2 0x186c0ba807302de 0x4e41c2898f0d52 0x22040d1842f0a06) (w 0x23fc03f812f0222 0xe345384045808a 0x1fe0d8827e80d3 0x2c744e2844d03c5)))))) (q (q (q (q (q (w 0x82403280850be6 0x2d2c11e827f0362 0x14c110811b1626 0xafc500823301ee) (w 0xbac26b82bb1592 0x15c439e85390676 0x15042a1862903b2 0x21644081a3085e)) (q (w 0xd4c47f8a3f0fd1 0x225402285030272 0x10bc042857b0db6 0x5f2097c8810346) (w 0x14bc175805300fe 0xcec1bb80650412 0x35c36888d3025e 0x2c643f5857b047a))) (q (q (w 0xb5c10a821b0236 0x10bc28185f10416 0x21402288810346 0xafc56482bb0ae2) (w 0xbac17a8a2a80ff 0x5ac47f411b85de 0xddc2b4812f8592 0x22040d1842f0a06)) (q (w 0x140c1c2812e82eb 0x4be44081a3085e 0x15c408dc11b1401 0x1fc2f888810346) (w 0x131416787c080ff 0x1f0a0c8c629115a 0x29bc20984030fd2 0x23fc16787170e6a)))) (q (q (q (w 0x4e40b081651242 0x21402281a3085e 0x85416b82210416 0x96a0f0c8810a06) (w 0x77c0bb42c5915a 0xdd4294857b003a 0x234c480861b02ea 0x1c04384810101fe)) (q (w 0x10bc231893d0f36 0x21402288810346 0x1fc3148343025e 0x42459a81e2803b) (w 0x59415f88ff01ee 0x22040d1842f0a06 0x3fe03f8629008a 0x29c05480191231))) (q (q (w 0x43408f811d1696 0x4e456482bf01ee 0x2a448c41018a06 0x77e08f811d014e) (w 0xe08180030c6d 0x5a438981010e61 0x263c0dc88ff02d6 0x186c44a857b0aee)) (q (w 0x1c34384870b0c76 0x10bc2818139127a 0x21402288810346 0x1d94097807f0c52) (w 0x21ac00e81e30eee 0x35a0dcc76d01fe 0x116c03f83811356 0x21ac0dc846711fe))))) (q (q (q (q (w 0x17f4368885901fe 0x4bc2bb86d30e06 0x11444081a3085e 0xebc2d042c9810a) (w 0x1dc4186801a868b 0x16ac164858d068a 0x1b4436987030bfa 0x22040d1842f0aee)) (q (w 0x4bc3148085008a 0x11a400e81e30eca 0x1db407f886b0372 0x6e03f84df0846) (w 0x15ec053807701b5 0x19c319861b0c2e 0xf8447286930d1e 0x26ac3b880bf05c2))) (q (q (w 0x13fc28087830cea 0x10bc09c801b09fa 0x1d9409780850346 0x11ac22d87690eee) (w 0x1cc40b5871308d2 0x6e423388ff02d2 0x22043b680ff10d6 0x9343bd401b8a06)) (q (w 0x12f4201801b00cf 0x6e422d846711fe 0x42c0868b4b0032 0x21ac00e81e3057e) (w 0x17b200dc76d01fe 0x1de4181833300be 0x17f419b83e280bf 0x258c22885ab0736)))) (q (q (q (w 0xc3402f82f906be 0x2fc126825b074a 0x21402285f10ee2 0x1cc43b4877900fe) (w 0x43422d879902d2 0x12ec00e81e3057e 0x23fc0b5801b0732 0x3fc43581b908ce)) (q (w 0x22040d185030eda 0x1de1d789a680bf 0x1e0c27e8283122d 0x22040d1842f01ae) (w 0x36e3b48085008a 0x183c2b9825b14a6 0x1de444081a30be2 0x12ec1cc805f00ee))) (q (q (w 0x42c0868b4b0036 0x740f181a3057e 0x23fc0b4873102d6 0x3fc43581b908ce) (w 0x126428188810eda 0x78c0dc846711fe 0x1db407f886b003a 0xd4445383e28037)) (q (w 0x1a1433f861f1142 0x2ec38b806b06f2 0x17e16787350f62 0x1ec402f830d061d) (w 0x78c24c812f0272 0x140c0b58169003a 0x3fc435845b1102 0x17e00d82cf0f5a))))))) (q (q (q (q (q (q (w 0x3e607d80f90c2d 0x13841a381cf0a4d 0x15ec2bb8175041a 0x190c362861b0d02) (w 0x22040d1842f0c7e 0x27f43e140fb825e 0x100c20f83470f82 0x10041ff8617075e)) (q (w 0x3ec09b80b3016a 0xc4433a864d01f2 0x10bc09c83050612 0x1fc31480850346) (w 0x5a439a87b70f0e 0x140c0b5871700d6 0x93412d846908d6 0x740f1849900be))) (q (q (w 0x1eb444080ff10d6 0x102a05ac01b059e 0x13f41a287c3083e 0x17f42bb85ab09f6) (w 0x19f446987030da2 0x10bc2f880b506f2 0x4bc04280450346 0x5ac38b806b0f72)) (q (w 0x934211825b0a06 0x740f1849900be 0x1eb444080ff10d6 0x17e03f801b059e) (w 0x186c2bd820f0201 0x24f438687090c76 0x5a438b873500be 0x68c217850302d6)))) (q (q (q (w 0x18a404280451102 0x1edc3c3812f00fe 0x3fc435801d03c6 0x6e00d82cf0f5a) (w 0x119c00eca45131d 0x3fc435801b11fe 0x140c09c807f0c52 0x11444081a3085e)) (q (w 0x140c09c801c8037 0x11444081a3085e 0x7600d81d90c52 0x102422a849d0f61) (w 0x225429484a90676 0x17e380870b1202 0x25dc2f582511631 0x1fe20184130f86))) (q (q (w 0x1ec422b80bb1121 0x186c29482c70676 0x83434489010e1e 0x12a453786a30d52) (w 0x17c2fe85ab00fe 0x1c5c39a82bd071a 0x78c0b181610212 0x116c233845d10d6)) (q (w 0x10bc2818139003a 0x21402288810346 0x76431481d1039a 0x2bb200ec7690036) (w 0x278c3e185b70bae 0x15ec2bb820b05b2 0x1ee43db87870f5a 0x68c1c4842e80bf))))) (q (q (q (q (w 0x7447f816b0e2e 0x13c203fc5031102 0xc1427087bb0ae6 0x1ec427d84c307c6) (w 0x47c03a8136816b 0x78c24c845881f3 0x2d41cd80f901fa 0x1da409c87b10176)) (q (w 0x5ac38b816510d6 0x140c44081690e6a 0x250c1a181e2816b 0x126c126825b0322) (w 0x15dc19d8629016a 0x186c29385290af6 0x187c31d86891202 0x24f438687010e12))) (q (q (w 0x21402281a3085e 0x6c0ec8629039a 0x1fc440801d11fe 0x35c20f8958816b) (w 0x1ee42f883af074e 0x11438085fd08a6 0x2404368857709f6 0x126422a833b0a52)) (q (w 0x2d423181e308b6 0x7447f816510d6 0x76431481cd0a06 0x10bc03f80850036) (w 0x6aa06bc8810346 0x2ec1ef84030bce 0x13ec2d580d70f62 0x1b4438085770bfa)))) (q (q (q (w 0x14a436389011142 0x1154229833b0736 0x116c23181e30932 0x1140d1842f016a) (w 0x76431481cd010a 0x59443587690036 0x7447f81690e6a 0x2d603f85031102)) (q (w 0xb6445289e30355 0x183c2b981f504b6 0x4e424c810b1696 0x1c5c3dc81d103ae) (w 0x6c05a80f702d6 0x5a439a80bb07b6 0x140c440801d11fe 0x3e42bd40d78ed2))) (q (q (w 0x1c2430f863b0c36 0xa8407cc93d0e1a 0x4e405d80d703c6 0x18a40428045085e) (w 0x68c0ec81d10ac2 0x59443587690be2 0x5a439a816b0e2e 0x140c440801d11fe)) (q (w 0x6c05a80f700fe 0x1c0402f85fc81af 0x1b1c48088610da2 0x2b9c5a581910a4e) (w 0x118c23481e30216 0x1140d1842f08d6 0x7440eb81cd010a 0x1c5c0b2886b0c52)))))) (q (q (q (q (q (w 0x140c0b4873502d6 0x108c12d82b700fe 0x35c3d8849b049a 0x2d4440801d11fe) (w 0x15ea02fc01b03b2 0x18ec30d81df041e 0x3e43868709016e 0x2d407b805f127a)) (q (w 0x21ac38b873500fe 0x23fc0b2816b02d2 0x1eb43c387b7003a 0x10bc28181390ed2) (w 0x21402288810346 0x7600d81d90c52 0x21ac39880bd03bd 0x129c47f816502d2))) (q (q (w 0x1db428181391102 0x17e16787770eca 0x1dc41268ae70589 0x115439882b7017e) (w 0x23fc0f181690932 0x140c440846708c6 0x74167801b03b2 0x115203fc45b0986)) (q (w 0x1dc40f1849d0212 0x1cc447f80bf08ba 0x1fc435816102ca 0xcec107805f08b6) (w 0x225429385290af6 0x1c2c31d89010c36 0x140c38687010e12 0x11444081a3085e)))) (q (q (q (w 0x76431481cd010a 0x17e00e82cf0036 0x42422a80970579 0x11743b881e3093a) (w 0x59439888ff017e 0x75c281888102c2 0xb3c00d81d103b2 0xdfa03fc45b003a)) (q (w 0xd1406d809786de 0x1dc4126825b0846 0x5a424c8731017e 0x119c23188ff03c6) (w 0x17f42d5807f10d6 0x68c2178503127a 0x74404280451102 0xb3c00d81d90c52))) (q (q (w 0x2b3c02f407f803a 0x10bc281807300fe 0x7416788810346 0x1c3431d811c80bf) (w 0x119c449893d01aa 0x59c47f886b0e62 0x17c389816b02c6 0x68c21785030272)) (q (w 0x18a404280451102 0x74167801b03b2 0x129c1ad804280bf 0x1c2c31d88950242) (w 0x104420780d50e1a 0x119c44980bd127a 0x59c47f886b0e62 0x140c09c816b02c6))))) (q (q (q (q (w 0x11444081a3085e 0x6c0ec8629010a 0xb3c3bb87650eda 0x10e02f808f003a) (w 0x1db405e83430005 0x74167808f0eca 0x1c044808529008e 0x2140e6804300fe)) (q (w 0x17c00d81d90c52 0x5a42e388fe80bf 0x22040d1842f0a06 0x1cc2047c01d059e) (w 0x1c2c44a808f00be 0x74167804300fe 0x1ec03c857a8087 0x18e431880d90242))) (q (q (w 0x24041a1852880bf 0x10bc022893d0e02 0x2140e688810346 0x1e600d81d90c52) (w 0x77c107812f1289 0x140c09c80790006 0x18e43bb87650eda 0x11449e87090c36)) (q (w 0x18a444081a3085e 0xb3c389801b03b2 0x13841bc4003803a 0x15ec2bb80750a12) (w 0x1af4181831f025e 0x1154311846f08e2 0x9ec14182810932 0x78c00580f700b2)))) (q (q (q (w 0x2d2c08e812100be 0xc04680a713e2 0x1d943bc81d70272 0x1a0c31c80430eee) (w 0xcec29387090c36 0x24f438089010a52 0x22040d1842f008a 0x7643148085039a)) (q (w 0x7416787130036 0x140c08880d302de 0x11c02b811e8007 0x84130814c808f) (w 0x15dc1788321064a 0x83c03e8075030a 0xdc384861b0e06 0x2b3c4a2402180b6))) (q (q (w 0x2ac054802100af 0x1db408f811d0fe2 0x18c402187770eca 0x11c00187090c36) (w 0x24f438089010a52 0x73444081a3085e 0x6c0ec8629010a 0x140c09c80450c72)) (q (w 0x8600e82cf0e26 0x191c31a83430205 0x17c13d828100b7 0x68c217811300b2) (w 0x1ddc3b286291102 0x4e431c8047059e 0x16a02cc0010a06 0x68c217820f041a)))))))) (q (q (q (q (q (q (q (w 0x15c3bb87651102 0x8402c81210152 0x1c4c02380030002 0x7416785030272) (w 0x1c2430d86390086 0x24f438089010a52 0x22040d1842f008a 0x7643148085039a)) (q (w 0x263c47f40018036 0x10bc281813902d6 0x129a001c8810346 0x59447f8021871a) (w 0xc389800110d6 0x68c21785030272 0x600e82cf1102 0x104c3c1836f05b1))) (q (q (w 0x78438988ff0926 0x140c09c816302ca 0x74444081a3085e 0xe00e82cf0036) (w 0xdbc16c820b0fd1 0x21402281a3085e 0x74167801b03a2 0x16ac1a240479102)) (q (w 0x96c211815301b6 0x10341418771049a 0x10bc20180470f06 0x76431480450346) (w 0x220400e82cf0036 0x222403340578932 0xec1788185041a 0x25f406e80df0152)))) (q (q (q (w 0x10bc28181390506 0x76431488810346 0x1ddc3b2876d0036 0xee021801d059e) (w 0x240409786d10149 0x254c1b8833b0a52 0x1e0c1b780470976 0x1c4c02e80570076)) (q (w 0x78c0b584990f32 0x11ac231846911fe 0x18c4000845b08ce 0x734042842f0a06) (w 0x7442b0862903ae 0x22040d1801b03b2 0x7416787790be2 0x2202000c00310d6))) (q (q (w 0x7416781d1012e 0x13f412d40438036 0x1e0c14185df049a 0x78c24c80570086) (w 0x119c23185ab11fe 0x1be4385893d0bfa 0x10bc001886b0002 0x21402288810346)) (q (w 0xb3c00d81d90c52 0xec3c14001803a 0x78c24c80570086 0x5ac435871308c6) (w 0x74167850302ca 0x14a41ab86af0c66 0x16ac0e686a31202 0x24f404285fd078e))))) (q (q (q (q (w 0x18a400086a50e06 0x10bc022801b03b2 0x1dc2001c8810346 0x11541cd849d13ee) (w 0x78c435810908ae 0xc47f845d08ce 0x14a449e833b08b6 0x1a9434489010e06)) (q (w 0x68c21780010d46 0x73404280451102 0xb3c00d81d90c52 0x119c5214001803a) (w 0x23c47f886b0d4a 0x4398816902c2 0x764314801d059e 0x68c21780450036))) (q (q (w 0x1daa000c8810a06 0xe09c815705b6 0x6e5bf82171629 0x9cc13a82370342) (w 0xee0de82d8803b 0xe6c1d085a50f01 0x1161a689dc8087 0x13ec212873d0701)) (q (w 0x161c2f581af009e 0x2e8448d8ad9040a 0x3a412082370f02 0x42d581d70ada) (w 0x4343b940478be2 0x2cc4dd82c10086 0x11c25c82730ee2 0x1a8c2a085ab10b2)))) (q (q (q (w 0x42528893111a 0x1dac161815701d2 0xf3a021c1a303ae 0x1e0c27d85eb0b56) (w 0x6bc20380e10ef6 0x12e413887710336 0x11e000840301d2 0x3bc01e82fb0161)) (q (w 0x9b40d0817101e6 0x8dc5d08ad916fe 0x75c0218403008e 0x3a40008005001a) (w 0x1dac16187750222 0x195a021c1a30ada 0x284a023c8fb10fa 0x1b0c4a2405783ae))) (q (q (w 0x16e286827e80b3 0x14f202ec2370571 0xd5202fc53b14a2 0xae2033c227045a) (w 0x26c1604075820a 0x9ca03dc27300f3 0x1f61208a33005e 0xbc0d3835504e5)) (q (w 0x216355894480ff 0x1434014804f0cad 0x14e44cd827f15de 0x15c40ec8ba70e7a) (w 0x195c4ee8772811f 0xf9c1f5833b0686 0x24041c08525019a 0x9c204bc52310b2)))))) (q (q (q (q (q (w 0x1de458a83550526 0x13e439e84ca814b 0xde41bb83050676 0x80c10481eb00ca) (w 0xb6a053c57303a2 0x144c00d40a9959e 0x9c42f48237047e 0x80a00dc1af0ae6)) (q (w 0xa74052821703a2 0x15cc1c487130036 0xa4c5d0401b835e 0x1dfc285858b0bd2) (w 0x6e1be85730036 0x143427b802d0679 0x6bc2b988eb03a2 0x2c1c33d80a68157))) (q (q (w 0x85c389820b0036 0x6bc2b982031336 0x2ac27d801b83a2 0x6bc1018ba10efe) (w 0xa4c58a81d10ae6 0x169c4f640a7853a 0x2c5c4a287730dba 0x131c3b840b58712)) (q (w 0x179422183fd0ee6 0x181c30786690b56 0x56405a87850c16 0x9e407482b50e62) (w 0x1df4014802d04ea 0x1dac025853900e2 0x1c4c1c4899b0f02 0x82415f80b780ca)))) (q (q (q (w 0x2f60e8818d0326 0x21642f586010701 0x2f4368860d0ae2 0x1c4c13f8b070576) (w 0x82c0f582171336 0x27ac00d877b03a2 0xe245ca871281ab 0xc3435d868306f2)) (q (w 0x9a452e87710702 0x1943bd84fb047e 0x366025865681af 0x9dc16080290136) (w 0x17ac4b480d701b7 0x8043068571099e 0xcd419680d50406 0x13ec0e8801b0a3a))) (q (q (w 0x2eda00dc18d0efe 0x181c3c289830b4e 0x1c3c16a85930b56 0x1b74368866b1202) (w 0x1dcc239877481ab 0x1a0444a86ad094e 0xfec37286e70ee2 0x19a42d585e50b26)) (q (w 0x1e14305860708b6 0x1cc40ac80d5128a 0x9e407482b504d2 0x22043b5818d0326) (w 0xe243c084c50466 0x160c008810e81ab 0x10a423984870906 0x1b9c44a84a30eea))))) (q (q (q (q (w 0x16ac2f685930806 0x182c303878308b6 0x15f43c284fb09fa 0x13143bf8779128a) (w 0x6c2f440d78efa 0x164c2d586071236 0x35406b86d10e1e 0x1dec11984c50712)) (q (w 0xaec15f8ac90efa 0x82c30685710ae6 0x64c5d0877f03d6 0x266c3c082170e26) (w 0x37e0e882151102 0x43432b81ad0179 0x1dcc0bb808d057e 0x260c2938343068e))) (q (q (w 0x7743b688ad1302 0xe2403981eb0416 0x79c440899b0996 0x1e142a1890111a6) (w 0x1df40c98ba10efe 0x164c2d5860680e7 0x22b403982bb0466 0x22040e8899b0f02)) (q (w 0x9fc29c81eb0e1e 0x137c44081d11336 0x7dc06f407383d6 0x1a1c3b8407380e6) (w 0x12c1bc8657061a 0x2bac27240e180ca 0x80446f819b118e 0x165c2d5839b01c2)))) (q (q (q (w 0x2b2445682330b26 0x18342b882bb057e 0x266c3c084df0aea 0x21643878073163e) (w 0xe240c6819311a6 0x22039c1d11102 0x35c32b829d01aa 0xafc56482330096)) (q (w 0x1de40fe81ff01b6 0x18342bd85410aea 0x2c0c3c084fb1492 0x15c43be89450f0a) (w 0x13f43c184cf1102 0xe243b582110afa 0x181c2f4891a81ab 0x1b4438785930b56))) (q (q (w 0x1c3c49440d781ae 0x15ec1b686d10c12 0x35c2a085610ac6 0x2c541c481c50386) (w 0x1e044568233046e 0xafc56480df0ef6 0x15cc3bf899b0576 0x15b42b881f503ee)) (q (w 0x164a06bc20b1102 0x9c43bd8233115a 0x18242d585cf1386 0x132c2b182fd06da) (w 0x28cc3c0818d031e 0xcec4738aae81b7 0x1941bc8377060a 0x1c3c06d81d910f6))))))) (q (q (q (q (q (q (w 0xe242bd86d111a6 0x28cc0e280d70416 0x1dfc44081c30342 0x195a06bc541043e) (w 0x2b2402582750052 0x15840ec887b057e 0x22040d0818d01ae 0x6da06bc21f0386)) (q (w 0x17642ed8591077e 0x218448486d10e02 0x13f429386c71202 0x1ddc3b2876d115a) (w 0x36e3c0877d0a86 0x7240c3823f04e1 0x38627988eb15f6 0x239c20683051151))) (q (q (w 0x2c5414e81c90f06 0x16a448a85ab0846 0x27c04d87710b4a 0x2cc5cc86570196) (w 0x764440824112ce 0x1cc413c81d703a2 0x103448840f381d2 0x32c3c180b30ee2)) (q (w 0x195c18280a514aa 0x2bec27c80e109f6 0x3a4398827909e6 0x195c04d891481c3) (w 0x2c541aa82771732 0x22040e881d70ef2 0x13f42c3877e81f3 0x1bbc29385df0a82)))) (q (q (q (w 0x1e0c34786891262 0x3ec57e83e081f7 0x32c0598771081a 0x9e43be81cd14aa) (w 0x1dec45680e90e62 0x75c10384cb01c2 0x3cc0ec888103a2 0x3fe07c81c90f06)) (q (w 0xe6c3ba8499168d 0x26c41ee8b610ee6 0x75c0ec888115fa 0xe1c17188d48203) (w 0x126c24e87750ee6 0x1ddc3b2839b0802 0x16ac303891a8207 0x1bbc29385dd0a82))) (q (q (w 0x165c372870f1262 0x1c4c19381590206 0x8cc032802d00de 0x2e640d687e7040e) (w 0x7343b586570032 0x9e40ec877d03ae 0x22043c180e90e62 0x1dcc24e833e8033)) (q (w 0x1dfa081c33b0686 0x177c48d84fd02da 0x1e0c07482790bba 0x16bc328411384ae) (w 0x4762cb859102f2 0x1bbc48081030a55 0x3fc0d08b150226 0x7440e68019047e))))) (q (q (q (q (w 0x40e44081d90efa 0x2204081888f0ef5 0x40e0ec858d0996 0x66c0d788590495) (w 0x7242ef80f90dde 0x1e0c13c888109f6 0x108c12b85a2823f 0x3cc0d081af162a)) (q (w 0x7440ec88810482 0xa4c08f810281e7 0x22b40e881a1162a 0x76444081af0ef6) (w 0x247408e41038b1a 0x2be43b986b50682 0xc141cd83b109d2 0x1dd424d83ff07f6))) (q (q (w 0x40c20184150826 0x92414988ad0f06 0x195c58a877b011a 0x6b40d081af04d6) (w 0xb2c3bb876d0336 0x75c0e881cd0ed6 0x3a439881d90efa 0xffa046c8810b1a)) (q (w 0xb420184131726 0x3fc32b80191732 0x22b407487310f06 0x132c10380e10ef6) (w 0x22040e881d7011a 0x29200cc58d03b2 0x23400c8103853a 0x40200cc1d11102)))) (q (q (q (w 0x1c4c13b8159056e 0x195c5bf80fb1732 0x3fc206818f0392 0x22b4081878301f2) (w 0x81c03280e10ef6 0x7440e688810ed6 0x1cc413c877d03ae 0x7642c684cb01d2)) (q (w 0x13a2046c0190ee2 0x44c377885915fa 0x22b43c1840d023e 0x99c58a877b0526) (w 0x2340cd81a1035e 0x1cc40ec81d11102 0x643b8858d01d2 0x1dd420986f28033))) (q (q (w 0x16ac304845b095e 0x7ac16e81391582 0x2ca4456860f10ca 0x132c50e877b09fa) (w 0x1dfc074873104f2 0x1e0414c87830346 0xaec13382331336 0x1dd2046c28f162a)) (q (w 0x10342098771117e 0x2e9c29c40e18e62 0x1bbc38785930986 0x187448d80e10bba) (w 0x9e415d8233011a 0x1e0414c878301d2 0x2361478b151336 0x1dcc23083410d91)))))) (q (q (q (q (q (w 0xaf4261839b0896 0x9044b485a50cea 0x16d42db87810c32 0x183c44587851236) (w 0x1e0c3bb87650eda 0x7543be81cd03ba 0x177c14585050b56 0x1dfc39882790bba)) (q (w 0xa643c180e10346 0x118c3a640f981d2 0x195c08581050ee6 0x287413381b3057a) (w 0x1e0445688d90ef6 0x150c29384c30a3e 0x1e0c0d1877f0f0a 0x7543be81d3039a))) (q (q (w 0x1c0c37789010532 0x2c5404680f90de2 0x12943ba40fb851e 0x182c22d84af01ff) (w 0x183c16e813901f6 0x38407c86f9112a 0x3a404681e703d2 0xa3c58a82990f06)) (q (w 0x13443348608811b 0x232c195894c81f3 0x43a07dc3fb0802 0x49456489731442) (w 0x7ac16e8609057e 0xa3c58a899b10ca 0xc5c27a41018532 0x13f4005877b0606)))) (q (q (q (w 0x11d42ef865709f6 0x1a9c3b98861021a 0x4043ba84a51646 0x182407d8771081a) (w 0x3a439882790ef2 0x18343c181a30efe 0x3dc26587811592 0x4e42ae826904ce)) (q (w 0x3e443281eb05ba 0x7444cd82bf0576 0xa641478b15011a 0x1dd40b584048203) (w 0x173c30188b11782 0xb7409c81010b56 0x7444cd886503d6 0x68c074873104f2))) (q (q (w 0xa3c58a82990f06 0x1872080c08d0c1a 0x1dca08ec1d51336 0x1c3c2ca83a11106) (w 0x1dc420685dd0dde 0x8cc13480f907f6 0xafc15d87811162 0x15740f485ab1336)) (q (w 0x40422d860b0c12 0x3a43988279023a 0xa3c58a82990f06 0x1dea080c08d0c1a) (w 0x1dfc13c8b290ae6 0x7442b882990346 0xa3c58a808d0202 0x1e0448d80da811b))))) (q (q (q (q (w 0xd54081895d0f06 0x1de40e681d103f6 0x1dfc26785710be2 0x4062b9877b0ada) (w 0x1c4c0ac82110169 0x2884032865700de 0x2b2413380df0402 0x1cc413c82bb057e)) (q (w 0x15b43bf876b01d2 0x2d4458a85710efa 0x29a05ac08d0202 0x1dfa053c0ab0bc6) (w 0x7ac10b8267017a 0x2c7c15d820b1742 0x266c053877b04fe 0x3a40c981d1056a))) (q (q (w 0x1dca055c0b5011a 0x1a2416a8a810b4e 0x177437d86ef0cd6 0x1f9c0ac8771081a) (w 0x26c11286570e26 0x36c13b877f0166 0x6448d820b03e2 0x1dec211851f0f02)) (q (w 0x1dac074873104f2 0x75c0e687830be2 0xe6c50640db83b2 0x177c2d281018dde) (w 0x13e420684fb0996 0x1f9c018877111ce 0x9dc059809b0cae 0x75c0ec80db035e)))) (q (q (q (w 0x1cc413c82bb057a 0xa4c12b878301d2 0x2d40558355162a 0x1e02055c08d0ef2) (w 0x7ec00cc0f30032 0x23415d827703e2 0x85c05b877e816b 0x8241058ba103d6)) (q (w 0x74415f8237163e 0x1b4205bc77906aa 0x1bc38980d500e6 0x1dfc46f8a210cae) (w 0x9fc05b856d01be 0x74405382bf0ef6 0x8fc1338355056a 0x3a43bc8241046e))) (q (q (w 0x160430340a7811a 0xf0c04840b782da 0xf7c25283590232 0x262c16a80dd1502) (w 0x19ac3198689112a 0xc2c37d86ef0df2 0x22b428d88710226 0x1e0426584f90ef6)) (q (w 0x103413c87770eda 0x1dd40ae877f0f06 0x1e1458a8257160a 0x239a048c0e90e62) (w 0x1694211839b156e 0x82c05b80911436 0x2d243b88207081a 0x1f9c01480310f06))))))))) (q (q (q (q (q (q (q (w 0x2c5432b810304ae 0x76404d80b304d6 0xaf405a81d103ae 0x2ac3c280a70576) (w 0x1cc413c808d0ed6 0x64101408d81d2 0x23414a81c3037e 0x1f9c1d187708033)) (q (w 0x9dc04d80b30cae 0x3a43988279057a 0x1dfc14e8783037e 0x642b9877b0ada) (w 0x2cbc5a44091811a 0x9045938781115a 0x9e40eb80910466 0x15cc3bd84fd0ae2))) (q (q (w 0x15b43bf829d0f06 0x24b2048c08d0032 0x8cc2b18ac106da 0xaec4328781115a) (w 0x9e40488b291336 0x13f42b8818d031e 0xa743c185730ef6 0x23400c856d0efe)) (q (w 0x6407483a48033 0x95c4d08606811b 0x72429082b305f2 0x19409788e48123) (w 0x15cc27b8207060a 0x2fc16b808d0ef6 0x1cc43c1840d0ed2 0x7441b780910ee2)))) (q (q (q (w 0x140c000878503b2 0x3a400c8881004a 0x6fc5c282b2814f 0x7440ec836f014e) (w 0x1e14440802501d2 0xeda053c0190002 0x18242d08767088a 0xacc58f85bd099e)) (q (w 0x1f94046825a8157 0x2b2412380ab0552 0x29c5a882bf0576 0x220428182d701d2) (w 0x23600c80010f0a 0x1824053c487021d 0x262c2ce83af11fe 0x96c5a5812f13a2))) (q (q (w 0x91c30685730096 0xaec56482030402 0x10bc13c8b51057e 0x140c16b8139004a) (w 0x12dc3cf40ab9102 0x116c5e088ff0936 0x18344d340b58272 0x21842ee840301c2)) (q (w 0x78c1a185290d8e 0x15042b183631286 0x2db45a580b50c16 0x234074873104f2) (w 0x1e1431285ab0efa 0x220401285030002 0x29f42e740b58032 0x2d205bc62510ca))))) (q (q (q (q (w 0x1e0c15b84d1048a 0x76431281d7039a 0x43c280e9120a 0x2d600c8881004a) (w 0x108c267831909ed 0x104c1c6886c81ab 0x59438988ff01b7 0x3a4398827902c6)) (q (w 0x4e44408025085e 0x2b9a06ec0190a06 0x3ce5a5810f01aa 0x130c24d8a6711fd) (w 0x78c2d4860f01c2 0x26c08580a310aa 0x2d415e80f3000e 0x1df40eb81cd0272))) (q (q (w 0x16ac06e886b0122 0x23405581d90c4a 0x1e1407489050e62 0x220401285030002) (w 0x2da048c0190f06 0x189404880b584ae 0x1e0c48280ab03b2 0x220401280e90e62)) (q (w 0x23400c80010f0a 0x12c092810e8123 0x2b241008609068a 0x74415f85bd099e) (w 0xa8c1b78253163e 0x140c16b80910552 0x6400087851102 0x140874091811a)))) (q (q (q (w 0x18241a281b5024a 0x16f426785731592 0x94c58f81d1057e 0x140c16b82a306de) (w 0x6400087851102 0x23604881bf011a 0x2344828b7b0565 0x943c28091037e)) (q (w 0x3a400c88810002 0x1bbc1318b448033 0x13f445685db1582 0x1e042d5842f0ed2) (w 0x2c6401286250b8a 0x1e1416c821b0aaa 0x23644080190002 0x2360468a1d0ef5))) (q (q (w 0x7c43c187690506 0x18942e284cb03ea 0x86c2aa8b19004a 0x64000878505b2) (w 0x1e0a048c1d91102 0x132c0fa81f1011a 0x155458c86250b8a 0x1e1416c81d90436)) (q (w 0x220401280190002 0x2ae0f88a1c811b 0x18942e284cb03ea 0x76410d85551632) (w 0x64000878505b2 0x164a06ec881004a 0x13f4456857d121e 0x23412f80dd04b6)))))) (q (q (q (q (q (w 0x1cc40b488ff071a 0x16ac2e287810122 0x1da428181d90c4a 0x2c641058025085e) (w 0x884389821b0aaa 0x64000878505b2 0x452046c7831102 0x93c3724091888e)) (q (w 0x82c4408025085e 0x78c5168bb481bb 0x25cc25b889b095e 0x165c13f82ef0ef2) (w 0x8cc303854101ba 0x494048853f0986 0x15c415f86090a06 0x1e0401289890c4a))) (q (q (w 0x155458c82bb047a 0x43c282d90436 0x15ba070c8810032 0x38447f8a6f0bae) (w 0x14fc26180dd0b26 0x4942b887810122 0x8cc11e854108b6 0xaec30386090c4a)) (q (w 0x1e0c0468989057e 0x140c09c8025085e 0x86c2aa8b190416 0x1e1416c82210e26) (w 0x23644080190002 0x764070806911fd 0x2934312854108b6 0x1c4c04685cb1746)))) (q (q (q (w 0x82c110821b1632 0x4e43c282d90aaa 0x140c0008025085e 0x195a012c0191102) (w 0x17aa034c00b0022 0x92046c5c907a2 0xdcc21e40dd8a1a 0x225434e84e3094e)) (q (w 0x164c37286e70d72 0x13ec06e877b115a 0x944cd87810bda 0x37600c80030466) (w 0x100c070c3430739 0x16ac02f877d01ba 0xdb4001804b0c0e 0x1d340488773021e))) (q (q (w 0x1de424488790606 0x2b2403480f70576 0x23415f899b08b6 0x1b7a06ec019004a) (w 0x129402f86a3115a 0x6408880030122 0x944cd8781057e 0x3ce22d82bb0466)) (q (w 0xe843b5815d1319 0x11f4092877305b6 0x16ac30180f30e9a 0x10b42f487710e62) (w 0x6420183350842 0x3dc012899b0f02 0x40e06e845b057e 0x85c0d680df0179))))) (q (q (q (q (w 0x195c16d81ef0416 0x6408381250252 0x31407840bd804a 0xfdc3b884090e62) (w 0x3cc08684430cae 0xd5405e874d091e 0xce42d586030efe 0x17ac28a8519065a)) (q (w 0x1dec13f81030bda 0x266c3348ac90ef2 0xafc15d8237012a 0x128400c8025011a) (w 0x5ba046c0dd05f2 0xcac473406780ce 0x23404ac5110bda 0x236012801901ba))) (q (q (w 0x1df44568343166d 0x16ac301877b00be 0x10a42f685eb0a22 0x226c2438773022a) (w 0x116c046877508e6 0x266c3c080190ef2 0x3dc15d8233004a 0x17e5648069057e)) (q (w 0xd5430681eb1401 0xaec1998519097a 0x193c087408d8c16 0x26cc2ab84990d7e) (w 0x2b2415f808d0606 0x17b430485c90c16 0x1b9430d8868817b 0x1dfc06ec8ad0b26)))) (q (q (q (w 0x8cc3c085570aa2 0x372079c4fb0a82 0x14643bf83550aa6 0x1dd407983030a2a) (w 0x1de42f684fb017a 0x944cd87810032 0x2b2403482bb0466 0x150430485c90b56)) (q (w 0x2f63bd805f0c16 0x11340f5853f0ac5 0x23343078a011756 0x1a415f80190ed6) (w 0x19c51e40dd9592 0x277c3b980dd05b6 0x108421687710e0a 0x2b2415d877905f2))) (q (q (w 0x3dc012899b0f02 0x17c3058609057e 0x6400184a10806 0x22545ab40678e9a) (w 0x1dfc45685930dce 0x19c18185570aa2 0x1e0400c87790006 0x2b2403482bb0466)) (q (w 0x182c30485c90b56 0x266c13f877b00be 0x2f4201874d004a 0x1df44fd87728007) (w 0xd8c2a88771120e 0xc3ba8953083e 0x1e043bc80bd0806 0x2b2403480251336))))))) (q (q (q (q (q (q (w 0x1dec02f860b0a82 0xe8418683e28007 0x33437387710d22 0x22b413a85930166) (w 0x1de42ae855100fe 0x19e3c080250032 0x17b203fc02b1461 0x1c4a05ec3330662)) (q (w 0x1b4451e808b00e6 0x1dd443481eb03da 0xce4046877f06aa 0x17b427d85150a32) (w 0xc0c05e807f0a82 0xafc083865700ce 0x1dec0018aa50ee6 0xaec119860b0b56))) (q (q (w 0x2b2403487791336 0x9402f86090b92 0x29ec2ca40738032 0x10643b883a11362) (w 0x1e043bc80730806 0x41c32b806700d2 0x2a943b98ac9057e 0x18242d5877b0006)) (q (w 0xaec119805f0c16 0xc0a001c0251336 0x9400c8779012a 0xc41f6831a80cf) (w 0x26a40d4827509ea 0x15441aa84cb0a26 0xc03382f90aba 0x17c304860b0b92)))) (q (q (q (w 0x266c15d8ac900d2 0xe01280190ef2 0x17e20f842b01a1 0x19e12082370ba1) (w 0x94001899b1529 0x1ce00c85e91312 0x29aa046c1ad0411 0x8dc28682011742)) (q (w 0x6403f81ad04e2 0x2560398335004a 0x1b4205ecba115b1 0x150c1c48577012e) (w 0x1b43be88ad0e26 0x71410182010ae2 0xcd427d877b0a3a 0x1dfc01280191466))) (q (q (w 0x25c2898b14812f 0xc3c280bd0036 0x25432b80730bc2 0x64138823704ea) (w 0x156c2c4401b804a 0x25e4a98427071e 0x25c3ba814716cd 0x22b427286bb112a)) (q (w 0xd543898ba1011e 0x9cc00e8241046e 0x1a401280190ef2 0x68c3b5856d0806) (w 0x2c5459882c0803b 0x41c02e409780d2 0x119c021839480bb 0x1dd404b805d0e9a))))) (q (q (q (q (w 0x9b42b680030f0a 0x298c0d7877b003a 0x66c0e085e10032 0x1cc27d80950cae) (w 0x7402f801b004a 0x70453181af0ef6 0x178404a801b0336 0x9400c807309f6)) (q (w 0xb0413680bc8037 0x940348b151662 0x6400d8264803b 0x17e56d84e48087) (w 0x8cc1208781115a 0x74047819b04e6 0x13ec0218b15017a 0x142c3bd85eb0b56))) (q (q (w 0x9400c801b0bda 0x10e03f808c803b 0x80405280df0411 0x9400c807f035a) (w 0xbec4cd85d080e7 0x17b42f5851d1312 0xc01280190ae6 0xbec5d7851c812b)) (q (w 0xc30782bb00ce 0x7404a80730cae 0x6c2f680250036 0x6400d85eb0032) (w 0x6c4b28202803b 0x7401281a10032 0x1b9435c838080cf 0x22b41e685930a96)))) (q (q (q (w 0x1dec27d85ab0ba2 0x15cc2b885ed0bd6 0x1e0411980670c1a 0x63c0d08a3304e2) (w 0xc0128019003a 0x1ea001c01b00d2 0x64001801b847e 0x6403d4003804a)) (q (w 0x36200ec025047e 0x15c429f40678052 0x1ee03f865680e7 0x280204ac54310a1) (w 0x742b680691742 0x29647a8024812f 0x13f43bf8097812e 0x219205ec0030f06))) (q (q (w 0xb6206cc0b703d6 0x643bc80dd9626 0xaec052801d00d2 0x1c4a06fc76b014b) (w 0x14e44fc821d01ae 0x1de4047857106aa 0x7403480250032 0x188c0ce408f857e)) (q (w 0x13944db8545003e 0xa1414386b910a2 0x164c56086e505a6 0xb44047877d115a) (w 0x1dfc15d823301be 0x137c13f80bd012e 0x1e0c12e87770eca 0x944cd87810006)))))) (q (q (q (q (w 0x14340338aee803f 0x19e00e80250032 0x9400c804b00f5 0x15042a18b2080f7) (w 0x1dec03382be812f 0xe844cf401f803e 0x2b8c08687710ee6 0x116c0d6826d0cae)) (q (w 0x36430480f90402 0x16ac00e860d00f6 0x1e0c27e8575046e 0x9fc04788ad0efa) (w 0x294033877b0576 0x1e0400f891b057e 0x1ee00180251336 0x23c03d80d913f1))) (q (q (w 0x15d4052806704fe 0x8dc15f801d00d2 0x1e0400f891b0576 0xe01280031336) (w 0x1dfc5d0856d13f1 0xaec15f82370006 0xe012801d00d2 0x9cc017809b0cad)) (q (w 0x6402882b704e2 0xaf400ec003004a 0xcec22c8772803f 0xf8c295839b0742) (w 0x1aec35a86910d8a 0x72c18684fb09c6 0x33401188ad0ee2 0x19e41aa877d0ef6)))) (q (w 0x7440ec81f50ae6 0x1a40fd82750166 0x7c120823f0f02 0x643bc860d003a) (w 0x8e00181cd004a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491069),(1,1392670),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,1515550),(13,101167352070291),(14,1269790),(15,1458206),(16,12987016787981905428497),(17,1957918),(18,1490974),(28,1135030814109016247),(29,106115221495975),(31,41376724596111582761792540675497115783),(33,1071957878666248327),(34,1058467972921311371),(35,828762947018899486),(38,130853696225419),(43,1286283),(44,14056981996249687916592),(45,1089995916675727502),(46,824258249020907659),(47,35063091988392191935791142),(48,1067447679351627914),(49,101717107884199),(52,13087424542),(57,129207784521898),(58,97867944665235),(59,8966117539351138852999),(60,97867944616083),(62,133603012305031),(63,101167351849095),(66,13023964328121953026096),(70,1071957328037789831),(72,995407129488883867),(74,2535600817009057893946719939739696),(75,74962329850948746904166430),(76,75264229494205887253414082),(80,139104530219189),(83,76472860120873839417770122),(84,869295890736226334),(85,614090803816416128956810748072),(86,16711688361),(88,116560246309013),(90,626472622319213125292392915116),(91,76473708765688922161709228),(106,8634121186418619629703),(108,76473708765688922161709233),(109,299616552525231891382341410833),(110,68915929924030357497602194),(112,32342344752917576826462234),(116,1515673),(117,1139532766214004890),(124,9335169527059689398427),(125,68916963067816319242567830),(127,12987516684791496048670),(128,1697973063901700118),(138,119860391919772),(139,1121502422369714342),(141,9298240007917838663850),(147,529896368500471543287483908110),(151,1491025),(170,3948040130967424344078),(175,68917073748282960992985282),(189,480499473734255572127530993747382554083357),(190,873790146729820294),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(195,873791246241448070),(196,873793445264703622),(197,873797843311214726),(204,107214464712872),(207,100616656593031),(209,1974465),(218,1035927981128999046),(241,14631223386),(265,15772172464),(276,16174817440),(282,16644489336),(294,1892574),(297,133053122248872),(301,15436529766),(318,1116976274834137143),(319,16242229475),(326,2028399433919380983149711151349784),(335,1139547061341700269),(342,9150404799260976144438),(344,1116998273120755879),(370,72846193301957052991029393),(371,125903880405126),(387,13872496542763753201720),(398,126457260597382),(401,123159598211216),(418,1099011914909573335),(420,76473450479736795956920521),(423,119860459298954),(426,1026921332368310440),(437,564559297457987292910505246854),(449,34154847844938411757674510),(453,1121523865061171383),(457,12765628834750780399645),(463,4169432588352093552672),(468,1117015863091470423),(469,1117015867252736089),(470,139104060448987),(475,981902380739747986),(476,1089988771796639890),(477,1089990970819895442),(478,106115154387104),(523,8412728726839155589314),(524,9187505488733838868674),(525,8412692696941886718105),(529,15705358563),(535,16107618416),(539,124806650757288),(540,589328374629765039010390294674),(544,1139547611231772898),(548,1085496717980573866),(566,15973703895),(573,136904768422005),(575,999920078253867165),(580,9335079443521531822237),(584,1135030266232520860),(585,12987016787981636993041),(586,1135028616763613340),(597,2454451367624149555046293497446417),(601,132504104657065),(604,968375087236792473),(613,16242262243),(614,14020088509751603503133),(615,1958115),(627,67102135172563114608607318),(641,1491104),(646,127005875323022),(655,9298276039463032791223),(656,1117024664621220008),(665,7896030714098919596178),(667,8781708650907428405452),(677,70428415494743934782554306),(678,1094503367748239538),(682,12953518253),(684,139104395952301),(687,1135039063399416012),(689,1080994218401956012),(690,623997044324487282064988283088),(691,9150675058121249792105),(703,37783211994029852128403482),(728,873796194043773062),(732,8966117537701804040339),(733,1139544311555875029),(737,69521425955105635021537414),(743,1117027414004367540),(745,1135043461982617780),(767,130857521455246),(776,2028448957264014187361744988487686),(778,1139542660073562272),(782,1139547061408850093),(783,3547423),(784,15906259117),(786,1139544862251368620),(787,3481873),(788,15704965226),(789,3547409),(791,8560298174177856389209),(798,240188175866838093827227697166),(802,125356406571176),(805,71939720365713015237345447),(807,14966636683),(810,8929034874177625145458),(811,80273610948638),(813,116009685147786),(814,1035908187906162790),(816,963853893275631759),(819,1089951383434608754),(822,1080944184179867760),(823,702641815480746012),(824,1116972981198831736),(825,9298276039463033012434),(827,1053922586415644778),(828,106662963896454),(832,3481935),(836,3383639),(838,284755528881373903497283764246),(842,3383643),(843,3416411),(844,3039579),(845,190770234048526),(847,864770300876300352),(848,119861331779735),(853,3023201),(856,1261707),(857,34156139369264188121342032),(859,3449191),(864,8523395679932775022793),(871,190770636734478),(875,15532703509397612847160),(876,1026919683100868776),(880,3039591),(885,309521584107469916310260129817),(886,1558304301049856026),(890,8892402621749313249456),(894,981878737481195666),(895,119858714083474),(897,3416445),(898,1103514963975757970),(903,3383667),(906,14161428627),(909,1094495120471548102),(912,1008885488952279121),(921,684627416971264024),(924,9150454355355659141272),(926,15839617226),(930,9150666047626010296409),(931,9298249016208954138736),(935,188571210792974),(938,5132063720829920483788770644697288),(945,1135030266030686301),(947,133605831188693),(964,819735405792378934),(966,864771402066083904),(967,133605831123122),(968,963869287847886934),(970,981864992377716826),(971,1008886590141939808),(972,122060556427459),(975,67103352950441142543122578),(976,9150566931049000927325),(978,1026942225639629000),(979,2292177231885288956765931787395086),(980,1135006073687965820),(1008,963850593868234838),(1011,118209782366343),(1014,106115154313369),(1017,5030639290387257416679358402330774),(1018,106115221512359),(1020,869295895434666151),(1021,1134987379708313724),(1023,869296444452053116),(1027,9298249001915302977622),(1057,12953518249),(1068,3383655),(1069,9150621011627119288416),(1070,9150621011629736509529),(1071,69518842983037269615321177),(1072,3449209),(1073,3088753),(1074,1139547061408858292),(1075,68916963040788673358667911),(1076,1657386792527921249),(1077,12215091228),(1078,36574286124865180886564896),(1079,13872496542763753201752),(1081,824256599686439062),(1082,614090803816416130059610947782),(1083,1026940026280878283),(1084,9335079443522806939842),(1085,15771943054),(1086,101167351931015),(1087,12987016787981636935697),(1088,1573046),(1089,8634076146574324023500),(1090,1094481374092542086),(1092,309521583996834513706558095408),(1095,1071984270166999223),(1098,3514721),(1099,1085473625417785504),(1100,2892123),(1101,9335079445721964413122),(1102,1139531664957218976),(1103,16980418780),(1104,3449175),(1106,255042247670697459528776204305),(1109,8966117537150907105427),(1110,1089999759597133854),(1111,12953428128),(1112,1117027414004408500),(1113,9150593984536427307062),(1114,29319698144468883111936022),(1115,1135013221050491004),(1116,2072805),(1117,1094503917571219657),(1118,1139547611231617208),(1119,15973753047),(1120,106115221569709),(1121,1458315),(1122,1008900334574157920),(1123,9187577558973266985127),(1124,130857655730342),(1128,1139547611231699122),(1129,3383631),(1131,3579064711052024610830),(1132,114852565094406983399596124),(1133,34759975017706604842237978),(1134,2744607),(1135,833266548190036110),(1136,31435871735624143372337174),(1137,26297162202972728093491217),(1139,127558852591799),(1140,599233709365916789913845137612),(1141,130857387450534),(1142,16309330130),(1145,1071962826468565134),(1146,12282405034),(1147,16711983288),(1148,101167351906451),(1149,101167351931027),(1150,1085498366644265136),(1151,15033876576),(1152,3383659),(1153,3088747),(1154,1116994424628682904),(1157,34156139382768386577874961),(1158,34156139382775536759210026),(1162,12416622746),(1166,3416435),(1167,299616552599090951114170499154),(1169,9039904513996642492566),(1170,1071985919098314891),(1171,1071985919098216587),(1173,1504258906229702670),(1175,999920078253867155),(1176,3481963),(1177,130853293596814),(1178,106115154444457),(1180,122060489121946),(1181,71939646493174924548374592),(1183,9150449786876590481433),(1184,1062970471224410176),(1185,1094495120404332698),(1189,999917328870465671),(1191,8560262133286209257536),(1192,5030634340744122614717987021234376),(1193,9187505493132019597506),(1194,9150449853405299318936),(1197,13872496542762007986201),(1200,7084382990303103352984),(1201,75264635363109006095352008),(1203,133602945056918),(1204,134156727894199),(1205,16308953242),(1206,8966117539351138853014),(1207,503659944503287296245360290675287229521970),(1208,8966135555399117086874),(1210,1121530462063894697),(1211,136905573990569),(1212,999919527894032538),(1213,133605831098551),(1215,16376553619),(1217,13356005721448725102666),(1218,106115221397657),(1219,3948044635120968810538),(1220,16443154602),(1221,299615645461932312132019552281),(1223,1585329197751697440),(1224,1071985919098437771),(1225,194069171617862),(1226,3579064711052293357600),(1227,202865264607246),(1228,134156727763127),(1229,16308953258),(1230,133602944966795),(1232,1080994218401956011),(1234,1697919189174255696),(1238,9150454355355390812312),(1239,29319808793404826892607514),(1241,1067476821644869837),(1242,16980475997),(1243,13208413754460270772294),(1244,824256049930616982),(1245,29319845722928921511723030),(1246,869295345343209638),(1247,9187550532427432263849),(1248,8781695141208057634985),(1250,15772475614),(1251,37783212016548400826384464),(1252,9298276039463032750258),(1253,139104933011692),(1254,1094492919233298567),(1255,75264118786712700272050370),(1256,999917328870269063),(1257,5111783787408652626005323712725159),(1258,5030592245946530158944270576828599),(1259,36574286156395326617550880),(1260,264946674421090795667916505102),(1261,29319845686892974311727121),(1262,999919527894007947),(1263,284755528844466903997535723546),(1264,128106058088617),(1265,9187505475537685807239),(1266,15973753051),(1268,101167352135815),(1271,4169450606598088638534),(1273,1135043461781430389),(1274,1878051077896093722),(1276,8781523974181889466514),(1277,34760602292582301121052759),(1279,136902151168160),(1280,130854904266922),(1283,106115154288793),(1284,106115154485424),(1285,76171477310752275358351477),(1287,73148203422957272563351750),(1288,9187550532427432255689),(1290,71939498851663392659570856),(1292,1071985919300223194),(1293,1139544311555596466),(1294,74962256325246109491724454),(1295,14698299549),(1298,132507124932784),(1303,70730351792736861997449354),(1305,133603012305062),(1306,38883610500585921545177509721152864270),(1307,71937875493145060983259166),(1308,8191327264457543041159),(1310,136902151168176),(1312,475412499994156857765616943118),(1315,1121523865061171353),(1317,139103993299117),(1318,139104932823221),(1319,133053122248874),(1322,100616455241875),(1323,118209782268051),(1324,12282405018),(1326,1049460773398061206),(1327,71939646596776410830545111),(1328,73450582456298422295117878),(1330,1067475172176052429),(1332,136905506832565),(1334,139104597401773),(1335,34156139337730741036646417),(1337,8265136760399987286172),(1338,12987588770973440737312),(1339,4169450606599229603872),(1340,599230082440861471039386992786),(1343,34155991763778151360233489),(1345,12618090910408166268998),(1346,1094481372414820486),(1347,1071983720075231367),(1348,1139547609419415733),(1349,139104530170037),(1350,2974031),(1351,1089988771796639923),(1352,139104596926637),(1354,1135041812513890484),(1355,9150404751430072582169),(1356,15772041370),(1357,873792346357121158),(1358,11946614931),(1360,8412728729037172129949),(1361,58639691477378641496760458),(1362,14698234013),(1363,36574175471422336863240214),(1364,133605831155925),(1365,1071953479478681735),(1366,1925274),(1368,1094503917571219669),(1369,1071984270166999209),(1370,1630361895557619754),(1373,34760417753075723381850126),(1374,16308936874),(1375,8781708649257623699594),(1376,36574286205938771480215602),(1378,136905506963637),(1379,34155954870290006558375958),(1380,1392787),(1381,8781677098768646111400),(1385,130854904266925),(1387,9298276032309361516649),(1390,58639691477378641496719494),(1391,873796744135131270),(1392,8486502191235264069775),(1393,8486502191235264069766),(1395,1094498968963571890),(1396,1094498968963571893),(1399,127005942538390),(1400,8781523957687335862406),(1401,69823878766432928203858114),(1402,9335151502766045298844),(1403,15369437304),(1407,41210976767120716790848391944898527378),(1408,599230082477750450636423577739),(1409,1139547611231699127),(1412,16979435613),(1413,4169401058205691543566),(1414,1026926829993599111),(1415,1925342),(1417,68915929924028158407221394),(1419,37783101309053011197304846),(1420,100067639132328),(1422,3394610781114079592462),(1425,299616249703458678613349761050),(1426,8781677105915740168334),(1427,5111781309108619257439356522528798),(1429,8486529200736387342438),(1430,864790096045736000),(1432,8892204436974879334546),(1433,864790095978627136),(1436,36574286124867380446691360),(1438,8781690634858845749382),(1439,1035945574924869696),(1441,130854300237993),(1443,8634076146023963771018),(1444,1139544862184259755),(1445,100065357152390),(1446,9335124487216131580074),(1448,12416622762),(1449,101716235460750),(1450,58639654561363699512197254),(1451,1585329197751664672),(1452,1099011915781783730),(1453,828762948696940715),(1454,36574175471427282584936465),(1455,8486335540454650331200),(1456,3579064705551916212238),(1457,1116991675178483832),(1458,1504261105521393678),(1461,129207784652938),(1462,1089972826864304274),(1463,9298248963432396005392),(1464,309521584070576447955660963865),(1465,31133418919791602235080726),(1466,8486321992267675230262),(1467,1139544862250860715),(1468,1071953479680008327),(1470,869296445190447224),(1472,130857656139978),(1473,119859653820506),(1476,911200038324734293855363924016),(1479,869294795721679020),(1480,36574175493945280184918033),(1483,93469830946951),(1484,130853696102535),(1485,122607358894215),(1486,309519165923789311318398599185),(1487,67404772608979124358529162),(1488,132503232192542),(1489,139104932954293),(1492,1860045476553515050),(1494,16443154571),(1496,130307094585510),(1497,13577348635934797389872),(1499,119853948690462),(1501,136902151110825),(1503,15973351563),(1504,36574286124867378299011097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc13885ff06a9 0x8fc15e4067835a 0x1de4033865700f7 0x74401180250032) (w 0x19e00e800303ae 0x7600e807b0049 0x116c256840301fd 0x1e14305860f0bda)) (q (w 0x225429385410a86 0x6437286e71262 0x1ee0118003039a 0x6403d847b0b25) (w 0x1dfc00181d90efa 0xa2406c8b2680f7 0x56403d878309fa 0x2e8410e877f0e26))) (q (q (w 0x81c119823706aa 0x195c0d6807f04e2 0x223c3bd88ad003a 0x1de4023873100ce) (w 0x1dac01180250032 0x132c3c081d703a2 0x9ca00ec00303b2 0x6bc13840478196)) (q (w 0x6bc32d854c80cf 0x741208a3304e6 0x9400c81d703b2 0x7441aa401d8006) (w 0x7c001877900f7 0x2c4c51b408f804a 0x7401180190ef2 0x23c0d38069046e)))) (q (q (q (w 0x9400f823f0cae 0x9d40d4835480d3 0x64054408f84e6 0x29600e81a30efe) (w 0x1aca054c1a91679 0x2a43bd84fd115a 0x1de41aa80a50046 0x1dfc11b80970996)) (q (w 0x7c0ed877d0482 0x1a400281d307b6 0x94001801d0346 0x90400f40a98baa) (w 0x6401d40bd804a 0x22b4486403b803a 0x68c3bf81cd09fa 0x1a40ed877d003a))) (q (q (w 0x35e05e80a50006 0x13ec4f789dd176d 0x13cc18283f507e6 0x9d406b877b09f2) (w 0x8dc1aa80970076 0x1dfc01180190ef2 0x1540e9801d0346 0x2a43b885d50efa)) (q (w 0x2f426580a5004a 0x7c001806903b6 0x39c1f580d0803f 0x7140de838b04ea) (w 0xaf451e82db06aa 0x14400f87830c1e 0x1a4002800d03a6 0x940018023003a))))) (q (q (q (q (w 0x17b2001c7790032 0x10da00cc5e9152a 0x10da00ecb511686 0x250a00fc293053a) (w 0x1cca011c05100aa 0x2439f800f0026 0x1834543403b8e7e 0x3c004867680d3)) (q (w 0x9d204bc82d0026 0x2b22052c29b0342 0x240bf40a983a2 0x8e413840bd8026) (w 0x37e2de85e881af 0x1cea073c3431019 0x1e5a05cc0c10172 0x30600780130012))) (q (q (w 0x2e439a80bb0f61 0x3ce5b287bc8173 0x30207fc00f002d 0x4c32a40c1903a) (w 0x25e407d84528207 0x1c6a089c49d075e 0x1c6a08cc32d066a 0x152a08ec3290662)) (q (w 0x1e943b3871b09d6 0x24e44a181190606 0xebc24e845312f2 0x4860ea8b4c823f) (w 0x5f2094c1d51335 0x9cc0178bad153a 0x51e12a825704e2 0x179a0a6c2cd0005)))) (q (q (q (w 0x20da0a9c4dd09b2 0xde41bb830d0686 0x59e11082dc82b3 0x99c101416d82d6) (w 0xbdc33941758576 0xfea0bbc2ef05da 0x64c4aa409d813a 0x6160d78bb082f3)) (q (w 0x28720c8c1d91549 0x24ba0cec4f30bfe 0x117425341a9876a 0x16a43c783b68357) (w 0x6e60de81b4836f 0xb6a0dec56d0c1d 0xe340d541cb82ca 0x73e2de86088357))) (q (q (w 0x13020eec3851315 0x2e43b841df92a6 0x79c0f5853a83c3 0x7f61c882e483ef) (w 0x9c40268b9915bd 0x274a0ffc1af15de 0x181a106c8c704aa 0x1345cf420f84ae)) (q (w 0x89e26285968423 0x37c0e783350911 0x7244e040df917a 0x91e05982748473) (w 0x8420fbc04f03ed 0x2d52125c00b035a 0x6640098009001e 0x7a415f424f86aa)))))) (q (q (q (q (q (w 0xe1c1c2872684a3 0x9416787c484bf 0x101c42540258002 0x98625384a5071a) (w 0xaf2131c51309ed 0x85c1024265824a 0x2a5c39a427b83a2 0x24fc39b428184fa)) (q (w 0x2fc398427d84fa 0x81a05fc3db0172 0x81a142c21d0342 0x2f2143c1a11372) (w 0x43a05ec199001e 0x1b62144c013001e 0x93a115c22b0462 0x181a118c29b0522))) (q (q (w 0x8c41394147828e 0x40e41881028463 0x3c145c17d04e1 0x123c44f429b8012) (w 0x263a150c2ff0602 0x117440a42c38d56 0x117438f42c5909a 0xf6405842c78e5a)) (q (w 0x2f414482c08593 0xb361aa82308597 0xb4e17782e909e1 0x43a0e9c1d3057d) (w 0xb2a16ac005000e 0x4c07f42cb8db2 0x95436c40ff8012 0xa6e36c829a85c3)))) (q (q (q (w 0x8c2145c1810515 0x8ec25c42318482 0x27a40bf423b8522 0x2afa148c2bb1186) (w 0x4a411842e38c1a 0x24009866e8463 0x4c33642e5801e 0x204a178c00f0012)) (q (w 0x482180c84708ba 0x4fc3a941218c1a 0xc2e083878c8613 0x22e405b822f0db1) (w 0xfc41f280ee845f 0xb2c24e879081df 0x664009829a861f 0x183450c82ca8537))) (q (q (w 0x286405e4311886e 0xc5e21b860d05c6 0xc6e0a581450e6d 0xc7e0a5815d0e61) (w 0xc863068a5f137d 0x4c00780090f29 0xbc641782f0864b 0xaea192c8110649)) (q (w 0x22e41aa8327817a 0x3fe39180fe865b 0xcc642984670ec1 0x129425383850e89) (w 0xa5444b43338942 0x20540bd8816866b 0x20643ac881b0f26 0xf5c057417b8fc6))))) (q (q (q (q (w 0x2a3a057c12b025a 0x11f423f82bd01d6 0xcc57140eb8212 0x1232019c2750802) (w 0xbf4219412d86ce 0x32c0668182866f 0xcf657f855e8673 0xd54505886f1055)) (q (w 0xcfe11b82f116c6 0x3c0cc800906d5 0xd0654886248333 0xfec200832b0865) (w 0x15741e68882868f 0xd46304860b0b9e 0xd4e45889230b9d 0x19bc33b846711b1))) (q (q (w 0xd5e3fd866d0cce 0x1d7a172c75d05c9 0x27421acc711071a 0x282c5e0435b875e) (w 0x1fea1afc03b16c6 0x199c399867116e2 0x1de24e807686c7 0x2fa08fc4d9023d)) (q (w 0x41c0e940bf84ba 0x9764158b2a83a7 0xa1a1b5c573111d 0x183412542878c1a) (w 0xc8628983208497 0x7fa00ec4cf0039 0x183410841ff8ae6 0x5460a886ea8423)))) (q (q (q (w 0x36a1b7c4cf0c95 0x24415f40db82b6 0x56e47b820c8123 0x1fe20bdc80f02f5) (w 0x13c580420d851e 0xaec26d86d886e3 0x13321b9c8f50a72 0x1ea450582e50a86)) (q (w 0x28ba1bac09705e2 0x2d1c1dc83cb05fa 0x27440168a7886ff 0xe2e0f480bc8703) (w 0x1c7438f8b230e55 0x277c3af438f8e52 0xe464248815100a 0xb6a1cac4fd14fd))) (q (q (w 0x39c55d4399851e 0x13842c840e7901a 0x1c3c4308a830bb2 0xe8438087070d12) (w 0x7a41178934873b 0x22e415f82bd0716 0xbb42d041e990ca 0x16602c88d8845f)) (q (w 0x24aa03ac23f00e9 0x79c19643a38712 0x79e1cc899b05ba 0x21ba1d2c2951085) (w 0x207a1d3cbb310c6 0x1ff4412882101ce 0x6842b888c881cf 0xd7e1af80c08763))))))) (q (q (q (q (q (q (w 0x101c1ce43b584f2 0x282c081832506ea 0x207410a825d0f22 0x97610a8355046e) (w 0xe3c12f806b0c79 0x20843908058871f 0xe3c41488251046 0xae407b82730166)) (q (w 0x884105825d16b6 0x21202cc0030ec6 0x21143958261071a 0x209c40488531096) (w 0x8843b18059010b 0x16616b81390416 0x6c138853304e5 0x218419f825d96b6))) (q (q (w 0x9861d584a50d4e 0x20c441780951055 0x8cc1aa89f3106a 0x984180825d012b) (w 0x16b41d342618416 0x208c410881f0a86 0xeac1308829104a 0x2e7439542618416)) (q (w 0x209c429884b108a 0x1640b083ab04c2 0x82c10a82d70442 0x234c0ac40598272) (w 0xe14351817b100e 0x39c2528b390722 0x62411f82b901ee 0x1bc0f7855f05ea)))) (q (q (q (w 0x237c032808700da 0x1d8c13c813903a2 0x2ec346417b8756 0x20243c187491032) (w 0xed40bd884f104e 0xeac09c876302de 0x16b441d417b852e 0x2dbc3a384ab107e)) (q (w 0x36c01d42619672 0x159a06dca0b05e2 0x21842ef8ad70b5a 0x124c1c686a710da) (w 0x98613082c7058a 0x16b41d084c5123d 0x208c410881f101a 0x98441487fd104a))) (q (q (w 0x2ec22e89ba84c3 0x1e0c3a488190742 0x213c413880910a6 0xeac0bd816304c2) (w 0x282416c8279052e 0x1661d2813900b2 0x2561aa80951059 0x82c0b78109057a)) (q (w 0xd5a0bdc221042a 0x9bc0eb810b018a 0xcfc10688f5057a 0x1a9c381886106ea) (w 0x261416c82150d4a 0x2134249872c84c3 0x1294254835908ce 0x261416c822104c2))))) (q (q (q (q (w 0x119c1c689c684c3 0x1d5c38e854309fa 0x202c40288031002 0x8841308407100e) (w 0x9ba130c98505b2 0x83408588c5018a 0x3041aa82bd0576 0xb6410a8261103a)) (q (w 0x1641d2813902f6 0x5841d4417b85b2 0x2142a1833114de 0x214c42588450e56) (w 0x8840bd88271012 0x21609c82d90416 0x74406d87230179 0x5bc0bdc109057e))) (q (q (w 0x1bc1b1426184f2 0x74405488df00da 0xa5c1478279076a 0xec0a882e4858b) (w 0x622163ca0b0f52 0x2a446f806d00de 0x116c3cc82c703a2 0xa5c1478279058a)) (q (w 0xa3c09c826102c6 0xaea130c29705ae 0x2b0411982c583a2 0x207c2d6885b098a) (w 0x20a441288231042 0xa3c13c82610182 0x624037816e84c3 0x237c15f810d0212)))) (q (q (q (w 0x2d8c180c1d10152 0xb5c14b82610fee 0xe9402c8085051e 0x6bc2b98a1c80b3) (w 0xe942658059010b 0x15c40ec837280b3 0x9fc16c821504c3 0x15c40ec811a8663)) (q (w 0xe9419882d70237 0x16602c89c500b2 0x75c087809b04dd 0xcc615d82bd03e2) (w 0x1554105809504b9 0x5a41d2803905b2 0xd5412e433f80b2 0xe441982d90aaa))) (q (q (w 0x1640b483a5067e 0x97607b88a480b3 0xcfe13082150235 0x1661d2827f00b2) (w 0x1644e284cb0109 0x30202cc1a3074a 0x9e41478b7d058e 0xb7410a821b05b6)) (q (w 0x222404b43578fda 0xeac45b833f05e2 0x2df4105821516be 0x281c13c828f0386) (w 0x9fc1ab82db05ba 0xcfe02c82d1049a 0x16419f803905b5 0x28ca02cc0590452)))))) (q (q (q (q (q (w 0x133c28f89c9041a 0x16602c860f0482 0x8a617482f713a9 0x23d415d809516c5) (w 0x183c10d820b03ea 0x276204ac2d90aaa 0x104c44442f781fa 0x25c178803b0182)) (q (w 0x8545af8b7d116e 0xa3c13c82d10416 0x5ec38f433f852a 0xb1c06d845d02c6) (w 0x36e09c80c106be 0x424134833d03dd 0x1d415f82bb0246 0x1d60e882dd02de))) (q (q (w 0xc742198301141d 0x157c17c82fd05ea 0x1d4043806f03de 0xb7406d81d111be) (w 0xcfc14a828f04f2 0x7743a540878072 0x4e4414884d107e 0xcfc13c82dd010e)) (q (w 0x22641c940878072 0x1e8440c87610666 0xb7403a830102c6 0x1d244228b63028a) (w 0x21c41387f710a6 0xa3c14a8039067e 0x1d602c8003012a 0x28cc0fd88f51391)))) (q (q (q (w 0x1d428f860f0482 0x17a03acb0f0846 0xd5441584fd098a 0x25c08182f11416) (w 0x8cc2aa81a116c6 0x32413a819b046e 0x1d414b84b90482 0x207a02ccb0f00b2)) (q (w 0x5943a087251722 0x114202fc16102c6 0x1b041814075875e 0x68c1268058810f) (w 0x3640fa88f480b3 0x21044fd8814812b 0x242c39540db900a 0x48e1d388451032))) (q (q (w 0x36e09180db1091 0x36c41e805f1071 0x3ac092860b0a82 0x88410583ab02de) (w 0xe5202fc3410b56 0x19743388017080e 0x3143f088c50cda 0x884105813900be)) (q (w 0x26c47a81d7039a 0xaf416b820d04de 0x86c10a835501b2 0x182a02fc0591172) (w 0x11cc47480db94ca 0x1c1402f81650662 0x8342e6826f0136 0x3641a08355057a))))) (q (q (q (q (w 0x22e416b82150436 0x13f453b405f80b2 0x19b432e86710f2e 0x20240ac881881d7) (w 0x16ac351886d11a6 0x49412f86090952 0x1bc180816f01ce 0x4e41d580eb0016)) (q (w 0x12c03280a904f2 0x43c239835081cf 0x237c02580e702ca 0x7a42a0838b0152) (w 0xa5c14a8865065a 0x22e402f82d91412 0x86c1d8405f80b2 0x2b82073c61d04c2))) (q (q (w 0xaec46f826901f2 0xa5443281e90716 0x183c04a82d91412 0x25613f80e71172) (w 0x17c16e839901b1 0x16413f80e7012a 0x15b414f8a1480bf 0xcb204ac4b30446)) (q (w 0x286c0fd81d1137a 0x183c120899b0846 0x22e404a805f161e 0x1b642d1405f80b2) (w 0x29b4303843709b6 0x2d8c20380c0812b 0xa5456540e78f22 0x36414a81e681d7)))) (q (q (q (w 0x3661cc82dd05b6 0x11a02fc24d00bd 0x26c33c4047847e 0xaea07cc0d1002a) (w 0x2f2091c27103e2 0x80c173814583a2 0x56611f8267009a 0x5ee17982ed0451)) (q (w 0xd1a0eec3550245 0x90c06585a507a6 0x1daa0f4c3b30b72 0x26220f7c31b063e) (w 0x147c4e48a3303f6 0x5dc12084cf16b2 0x98606484e68453 0x5dc0c1851f0515))) (q (q (w 0x1cdc07484b884df 0xa7e20384130f96 0x4fc3a981050615 0x8fc0bf413f8ed6) (w 0x1daa163c2bf057a 0x98439942d78612 0x76411f82c084c3 0x62c06982b485cf)) (q (w 0x5ec130828b030e 0x52c3a6417b87b6 0x1f320abc2d702ae 0x170a0c3c7d70dda) (w 0x62e1dd82fb0792 0x2b8a076c17101d9 0x1d54181418b8316 0xa2e1b0834e84c3)))))))) (q (q (q (q (q (q (q (w 0x15b410f81a10405 0x1540068b0085af 0xbd635882c680ab 0x24e41638055057d) (w 0xb1e12a860880ab 0xbf6195832f01e1 0x1f20bdc17b0fc1 0x70c0a243018a3e)) (q (w 0xe02184c2070412 0x75c160430b800e 0x90c1d985a88637 0xbb417483f68487) (w 0x136426d8584863f 0x60c19c88aa8657 0xda4305432d8996 0x2fc0f04331882e))) (q (q (w 0x786072879e817f 0xc7e38d831f15e5 0x17ac4bb89610b45 0xce64f182da8667) (w 0xffa13ec27d0f55 0x4b219ec02d0052 0x52c3e6412d8646 0x89438c414b8ee6)) (q (w 0x1cdc09d876a8647 0x50c397413b8ea6 0x1f5c0ae87428287 0xcfe26b853682bb) (w 0xbee17c82fb0919 0x21a1a7c3670de9 0x2642f3408791da 0x266240848502a6)))) (q (q (q (w 0x258a1a8c5430afd 0x13ac2d0435782a6 0x15cc50843598bce 0x50e09e814286bf) (w 0x20821b1c31510cd 0x4f43ba415d82ba 0x4f60ab87cf0eb6 0x9dc2cd81850c0d)) (q (w 0x2940d78085086e 0x13c2052c23b0192 0x135c26c88ed07de 0xbe453941578c1a) (w 0xda60668a388477 0x59a1acc35907f9 0x107444d416782c6 0x124424d824c86e7))) (q (q (w 0x1cc40a7874c86eb 0x183a09dc13b0286 0x124424d88810452 0xdb41b0873c8287) (w 0x50c02c8024829f 0x1f0a02cc4910936 0x126c0de4143859e 0x1bfa1b0c4910453)) (q (w 0x107c1ab83818b3a 0x12541ba89cf0766 0x1661b0849100b2 0xd8611e81d10db1) (w 0x1e7a1bac38713b5 0x15c542409d813a 0xafc1b082bc871f 0x5e40eb801c86c3))))) (q (q (q (q (w 0x32c064851f04de 0x6bc3f382771466 0x9be440801d8482 0x4b4137832b0ac9) (w 0x2aaa096c2290ad6 0x5fc4fc432b8362 0xcac1c78107020a 0x1642b5812d044a)) (q (w 0x6ce0d989cc825b 0x25ac028810502fd 0xd9c4a8432b9336 0x8a417d848d05fe) (w 0x4b421187670ada 0x3c0388af08453 0x86411280090026 0x123417f834f043e))) (q (q (w 0x15b40de8ac50936 0x8a409684230ece 0x4140c1412d8346 0x2a82114c057071e) (w 0x21c0a9859906be 0x1204242841f0132 0x74421b40878936 0x13dc01485130412)) (q (w 0x15cc18c81b107fa 0x263a04cca690452 0x261c410884102ba 0x10dc34a82a50d46) (w 0x3dc0e681d10876 0x17ac26182bd0576 0xe6c2cf859912ee 0x266043845b0132)))) (q (q (q (w 0x5762b981a504c5 0x10dc0e8899b1101 0xf941f48a6902ba 0x13e204cc24d0132) (w 0x5762b983190362 0xe3c44281050b61 0x2640ae822980ae 0x26602c826f025a)) (q (w 0x2e0a007c1d3001d 0x52c161401d803a 0x6c427b84fb10d2 0x150c2b982290632) (w 0x21c40688151026 0x116c04c881b003a 0x140a00ec12d00b2 0x21e24d816500be))) (q (q (w 0x13dc290821b13c1 0x15cc11483190362 0x74096808705f6 0x5241ba408780b2) (w 0x49445783388133 0x2b4114815706c2 0x16400e8087049a 0x8a41808024803b)) (q (w 0x21e00e80590846 0x2a8444083690655 0x21c24d841f02a6 0x2c34114412d80b2) (w 0x54c096816505ba 0x21c02c8ac5083e 0xcaa096c01d0846 0x220412081498fce)))))) (q (q (q (q (q (w 0x49416e414b80b2 0x2b4586836102a7 0x123417f814b0452 0x1d9c02c8ac5025a) (w 0x76043801d0846 0x16600e849b161d 0x8f412284391101 0xf2c1ea89990b4a)) (q (w 0x1640a7848d067e 0x7600e81d90ae2 0x1661e583d51331 0x2212043c09d0b51) (w 0xb540bf409d809a 0x167415d82bd03ae 0xd044d6412d8766 0x4b4043414b8c4a))) (q (q (w 0xecc1c040878296 0x85410d830e825b 0x76415d8a01047a 0x1b620a5c60d1172) (w 0xaec500823d0436 0x83a0d8c8b903b2 0x21a114c0a10a62 0x133c0de88b906e6)) (q (w 0x10cc043423d8c1e 0x133c2dd823d0476 0x74440860f037a 0x15540508b8e810f) (w 0x28607484cf05b2 0x183c0508b0f010d 0x18a2043c01d1102 0x52c09789af0686)))) (q (q (q (w 0x78c00188ff01fa 0xf6c043849b10d6 0x140c09c8881003a 0x1c5c1a18098810f) (w 0xafc16781d90f7a 0x58c0f1800311fe 0x140c0438487024a 0x21e00e845b1102)) (q (w 0x226c16a80cf14b9 0xb5406740a18936 0x2bd41ab83cb06b2 0xafc56480a10476) (w 0x25dc15182ab0716 0xdb420c88bd0bce 0x22040d186071172 0x28600e80870b7a))) (q (q (w 0x3940c081070255 0x38e52e836301c6 0x914071860d1401 0x108c0f688d10666) (w 0x37c31283411342 0x10642f385110a2a 0x10da071c5bd1172 0x11042a9853116a2)) (q (w 0x122c06f897501c6 0x38e45c84890b7a 0xe2c1a08153057d 0x145407182a3012a) (w 0x106406f89750bce 0x122c4e588b90912 0x7404385bd0142 0x266c1b48a9a810f))))) (q (q (q (q (w 0x137444d837312d6 0x74267824312d2 0x266a04ac0870c1e 0x286121896b0dfa) (w 0x5ec06fc99d12d5 0x25412083db0fce 0x13b457140e3810e 0xecc0618243065a)) (q (w 0x38c003800d03d2 0x256043860f012a 0x864033820f061d 0xd3c13085850a1e) (w 0x183402c824107b6 0x1fca033c36d06ce 0x32c08740e38482 0x51c06f8a8501c6))) (q (q (w 0x123c1b681b3014a 0x282052c0590936 0x123c03380a50846 0x25424d82a10476) (w 0x5240438059003a 0x2c3c033c0870482 0x1640a7848e812b 0xad2050c49b010e)) (q (w 0x259c11881a70452 0xcac4cd80cd00fa 0x1834050848b067e 0x21c00e8067012a) (w 0x19c02f808680cf 0x13bc21983fc812b 0x90c52a82970846 0x1bfc09680470196)))) (q (q (q (w 0x1641208af50476 0x36419a81e680b3 0x25424d805904ca 0x21c120801d00ce) (w 0x21c12082bb03b2 0x6cc06f818280b3 0x16f44cc83b31606 0x22f4350827280cf)) (q (w 0x19c2118129003e 0x16f458182411332 0x7600e808700b2 0x4400a897b1695) (w 0x74177800b05da 0x1f9c065817e8017 0x2d44139401d84ee 0x9d200fc24f06aa))) (q (q (w 0x183400f81a11686 0x16602e800e803f 0x9b40c080290411 0xa4046405d847e) (w 0x21e177822e80cf 0x23605c80bf0ed1 0x25639882cf0e69 0x6d2050c74f07c1)) (q (w 0xa8c565402b8056 0xa8c52740a58552 0x22e40a240b985b2 0xb645dd80b90546) (w 0x76408a80728173 0x8e41d884ca817f 0x9dc0bc83550386 0x37e0d7857315de))))))) (q (q (q (q (q (q (w 0x9d4100829d00f5 0x1ee06681ad0fce 0x38e002800d01a1 0x3962b881d91265) (w 0x9d2087c38511ad 0x7640d0827100ba 0x1a6c0c3405d8ae2 0x61a08ac131026a)) (q (w 0x1a0434b837b0266 0x4541f1868f0d16 0x148c1a1876b022b 0x2902094c435061a) (w 0x95c184412b967e 0x1f44bd8999099e 0x1f541d187d8825b 0x2292098c5730ada))) (q (q (w 0x13e44f287d50756 0xc2414980e90062 0x4dc32186810262 0x1f4c3e5876b00d6) (w 0x4ce44082771102 0x132c2ef81011331 0x1f5447384f909f6 0x2ec13b8031154e)) (q (w 0x42c3e5840d0f1a 0x24543ec801d0fba 0x8941aa829304ae 0x81c142830903ae) (w 0x1f243e9820904f6 0x9e443d88810ed6 0x1f62080c0e90e6e 0x1cdc05d8279154e)))) (q (q (q (w 0x24520a2c76b01d2 0x89438c814104ba 0x1f740a2856d040e 0x2ec3ea88810526) (w 0x5163b580e90e6e 0x1c6407b81411149 0x2ccc1008217057e 0x2a9c3ee829d165a)) (q (w 0x514184856d0fb2 0x1f5413c88810fa6 0x1dac07487370176 0x4dc46e83a2828b) (w 0x1c6407b814100d6 0x8043ec8217057e 0xc245968b330ada 0x10343ee8293053a))) (q (q (w 0x1dac3e980bb028a 0x1f5407487371102 0xa4c0548b2c828b 0x1f240d6817d008e) (w 0xfea0a3c8810342 0xa7c3e7849b0e2a 0x8fc20181470fba 0x22043e481ad02fa)) (q (w 0x245459982c08293 0x5f4023823f0342 0x52e44087c9035a 0x11c074814702f1) (w 0x22040d687c902fa 0x6bc24d8ae2828f 0x6b40be814b0146 0x1f5a0a9c8810f92))))) (q (q (q (q (w 0x54c3e780e1017e 0x2cb412b899904fe 0x1f343a9813b028e 0x42c08280a301d2) (w 0x5240a5804701ee 0x6bc0d687c902fa 0x9fa070c8810342 0x7c29f81851336)) (q (w 0xd0c3eb81d90e7a 0x41630687d30676 0x1f6405780610b0d 0x1940378b0b02e6) (w 0x1b6418481c90386 0x9d40bf82b7046e 0x75c0708a5704ee 0x22043e487d3003e))) (q (q (w 0x1860f7860d0942 0x8243ec80651615 0xafc07080a91662 0x127c03081d103a6) (w 0x128444087c9020a 0x18621a81ef0c1a 0x75c0bf80cb01c1 0xaec44081ad0f92)) (q (w 0x22043e981a106aa 0x51e327878c815f 0x1f4c00f82090052 0x22040578a570c1a) (w 0x55403087528293 0x1cdc3ee87190826 0x67c14e806500de 0x8dc36c82750612)))) (q (q (q (w 0x5fc00e87d7019a 0x295c0a481d903ae 0x22043e487d3015e 0x11744a0401d8c1a) (w 0x1c64082809908b6 0x8243c6806f019a 0x1dac52b8bb10c9e 0x740e8860d1102)) (q (w 0x2be036827a80c3 0x1d4c22f80990e32 0x1dac08280e103a6 0x18400e860d1102) (w 0x9b446181888133 0x1840d680990196 0x7644087c9003a 0x1314030c70f0b2d))) (q (q (w 0x7424f40998d46 0x132a00ec7cf0f9a 0x3dc2258133025a 0x7bc38c891501f2) (w 0x9c407481010612 0x12743e788810fa6 0x2cc306887b003a 0x2cfc0358b608197)) (q (w 0x7bc27c87190c5e 0xc426582850bfe 0x90411b86d910fa 0x1f4c065826915be) (w 0x1f3c440876b0f92 0x74443d801d093a 0x32e306820903ae 0x32c13b828706a9)))))) (q (q (q (q (q (w 0x22043e9820903a2 0x1bc09540cb8c1a 0x7cc0bf84cb00d2 0x1943e481d903ae) (w 0x1abc30f813680d3 0x86415f8a7501ee 0x1a400f8203042e 0x1cdc0f780bb0812)) (q (w 0x259c13a8a5501d2 0x1834440876b0fa6 0x7424e87cb0f9e 0x62200fc0cb00ca) (w 0x1f240e8864f1592 0x1e611f807880d3 0x38618288e7167d 0xa44408079028d))) (q (q (w 0x24ea080c01f0196 0x22d4087812b86fa 0x102400981c901c2 0x26c39b81ef122a) (w 0x7cc0bf82110186 0xa4034810103ae 0x32c032801f0166 0x183444087c90fa6)) (q (w 0x7424e87cb0f9e 0x2b1c0958b728027 0x2bc3c6401f8c1a 0x3a447d82cd0e32) (w 0x2ec09a873716c2 0x18343b587d30166 0x6840d687cb0f9e 0x220400981af167e)))) (q (q (q (w 0x7a034c01d093a 0x13ec3ec83870646 0x1a44708ac716e6 0x1f540cd87cb0f9e) (w 0x220400981af167e 0xbd200fc01d093a 0x23ec3c68069821a 0x1f24204873701d2)) (q (w 0x7424e87cb0f9e 0x30e4408013035a 0x2964065cb331549 0x30c00f813d027e) (w 0x7400981ad0342 0x19f2009c8810f9e 0x1f6c1bd83a113ea 0x9b41208b3f020a))) (q (q (w 0x220432788c3035e 0x12643e6849b0f96 0x763a980fd0026 0x21f43c681d700b2) (w 0x22043b587d311f6 0x7e00984990f9a 0x8dc13989e901f1 0x166009849b1102)) (q (w 0x1dac3e9800f0039 0x7600984990f9a 0x6c00e80430f19 0x220400f80591666) (w 0x1f24148401d8c1a 0x26c52c401f9102 0xd545968273003e 0x194035871904f6))))) (q (q (q (q (w 0x22043b587d3003a 0x2cfc46d401d8c1a 0x26c4bf80df0fb6 0x12643e688810fa6) (w 0x1f2c3ee840d01ee 0x7e39b80130936 0x130c2ef89031569 0x51447384f909f6)) (q (w 0x6b413b80290062 0x10341a1801f0f1a 0x7640eb87dd0fae 0xa4c12b8915039a) (w 0x1834440823716a2 0x12643e6849b0f96 0x3a439b82790026 0x10e03380d0803f))) (q (q (w 0x16632782671185 0xe2407b86cf087d 0x1c643ec82bf0742 0x85c10c80650fb6) (w 0x6b4101830912ce 0x1f4c02181050f1a 0x1f3424d87cb0c1a 0x2ccc07480130932)) (q (w 0x7400f8b2d00b2 0x7c59680a91102 0xd0c050401d803a 0x19405d87d7081a) (w 0x1cdc0ec80e10fba 0x2d0c0e4829d0612 0x18343b587d301d2 0x12643e6849b0f96)))) (q (q (q (w 0x740d0818f0026 0xe24471401f9102 0x3843ec87190742 0x87c10e80b30fb6) (w 0x84413a8a33038a 0x1f3400e81a1003e 0x4c24d84990f96 0x4e440876b0f92)) (q (w 0xb5c10e869f0fb1 0xd0c3eb81d90762 0x76440837b06f2 0x19fc450824707c5) (w 0x28cc3ed83a1003a 0x7fa00ec8810342 0x1f2459f80e1038a 0x1f5c1a18114803f))) (q (q (w 0x7c00e806510f6 0x1f2c1d084350ed6 0x22040d08a330fb6 0x10e37089b6803b) (w 0x16611f82b706fd 0x286085809f168d 0x4c0eb805904e1 0x1f3444081a11466)) (q (w 0x10344a740c3803a 0xe240e281270806 0x1c64100873700d6 0x1dac5cb8029018a) (w 0xb5c3ec87cb0342 0x3460598881003e 0x1adc20189b7129d 0x4c41c4867f024e))))))))) (q (q (q (q (q (q (q (q (w 0x1f5438c84c500d6 0x80428681c5043a 0x1e3408683710412 0x1dac059807901a2) (w 0x68451987db0026 0x1f5c00e87cd0f96 0x30c00f82d70fb2 0x22040d082751102)) (q (w 0x1cf41a6805c803f 0x234c368857b0a82 0x38438c838906f2 0x82c0e2821d0fb2) (w 0x21ec1d882d700ca 0x743e6801f03b2 0x7644081a10f92 0xe2418289970af5))) (q (q (w 0x1cf438c88e70a82 0x1b410581c504fe 0xec44938065009e 0x1f640d0857110f6) (w 0x7e44081d705ae 0xdc04983c10c21 0x165c2c9857b06ba 0x1b4409b80810106)) (q (w 0x234c30f862b123a 0xde0a086850cfa 0x1f3202ec0130c1d 0xddc1a1806d80d2) (w 0xe240a08383006e 0x82c10e871900d6 0x1f1c3c587d10f92 0xb5c3ec80410ed6)))) (q (q (q (w 0x1f54262888103ae 0x12c17a40378ae6 0x1f5c02e80370402 0x1e3439b81d7003e) (w 0x8cc05980cd0192 0x74023827104ea 0x1f240d08a330fb6 0x1f2417a401d9102)) (q (w 0x1e9a00fc0051102 0x85c3ec871900d6 0x9b41aa82011662 0x41c3a9813b0576) (w 0x1f243e9801f0096 0x75c00688810ed6 0x32403680378166 0x1400e88810f92))) (q (q (w 0x1408680548083 0x12c28687d480ab 0x1f341d0801f0252 0x220402087cb00aa) (w 0x1063ed81d70026 0xd5410181f70411 0x1562b881d704da 0xb04025805b1249)) (q (w 0x1043eb857100aa 0x75c00e88810fa6 0xe8401987ca8083 0x1a6421f40338736) (w 0x13141a180330b2e 0x14c3e680730fae 0x1f5400980f7021a 0x9cc1198aef04fe))))) (q (q (q (q (w 0x22040eb87db0082 0x220400287c905ea 0x108c06481b68067 0x1f340068523006e) (w 0x220412082c1021a 0x2c3c3eb404183ae 0x28cc13981af0082 0x4c44080330482)) (q (w 0xb9c2114033803a 0x6bc32d809b12f6 0x10603e8a330f1a 0x1f5c02ac3a10251) (w 0x9fc0238b6b0f96 0x6b40d7878d0faa 0x1f6c21a80331102 0x11c066878c80b7))) (q (q (w 0x1f542b984f8808f 0x21ec3eb84cb00aa 0x2b743ed80290062 0x10402d80470f96) (w 0x15601988810f92 0x1b602a82731101 0x1b4120805b04e9 0x220202ac88100aa)) (q (w 0x23e43c6405b84ea 0x2204019805b035a 0x42c17380a080b7 0x1ce46e813680db) (w 0x1c6407b806b0262 0x80409d8217057e 0xd5402c8067154a 0x1f2c059876b0fa6)))) (q (q (q (w 0x6b4014887b018a 0x2204009806d0f1a 0x1b43c681ad04e2 0x1f3402d8041008e) (w 0x4c440803300aa 0x7ec02e401d803a 0xce44082770576 0x2a9c020c1bd0fb1)) (q (w 0x2ec13c8013081a 0x74074876b0e6e 0x4c407b8072808f 0xa74599860f057e) (w 0x1bc38c80470fba 0x9343ea814500ca 0x60413382370026 0x2204019823f0f92))) (q (q (w 0x4ec3b587370176 0x1f5a023c01d01d2 0x10d41d0812916d6 0x64402c8aa480ab) (w 0x1f5413f80550f9a 0x220412087db0026 0xcc126804707b6 0x13f402040478026)) (q (w 0x7413c80130bbe 0x131403086ee8083 0xec43ee87d70082 0xe6c06581c3053a) (w 0xcf418589d10806 0x9343ea87db0466 0x8dc11f87c90302 0x4c00e80330482)))))) (q (q (q (q (q (w 0x16602387cb1102 0x1f742cb83050085 0x71c14e839b006a 0x8cc08480cb168e) (w 0x1314184856d0fb2 0x1f5402c887b0fae 0x8fc3e48181049a 0x4c00e823704ce)) (q (w 0xcc12087db0fa6 0x16b43ef40359102 0x13f45a98ac11692 0x9e43ee8353056a) (w 0x1f6402387cb0466 0x1f5c26283090ada 0x99c12687d510f6 0x4c00e80e9046e))) (q (q (w 0xcc12087db0fa6 0x26d43ef40439102 0x1ac1c48b17163a 0x85c15f871901ee) (w 0x24599820b03d6 0xd0c021829d00f6 0x1f5c3ec80350f9a 0x164184887b0ada)) (q (w 0x99c11b876b0fa6 0x8fc3e48181003a 0x11c3e588810066 0x1b444b78b88806b) (w 0xde433e88d3123a 0xb540358389060a 0x85c15f8719007e 0x1f640048b330416)))) (q (q (q (w 0x15b43eb829d00f6 0x1dac184887b0086 0x9343ea87db0466 0x99c11f87c90302) (w 0x740198241046e 0x1f2c3e988810026 0x21fa004c035008e 0x1f3c3eb87d90132)) (q (w 0x4c20f8b0f037a 0x100c00e80e90e6e 0x1c3c11387d6806b 0x1040e186ef0762) (w 0xe6c01a87dd056a 0x1bc4e884030e32 0x11c3e58009067a 0x6043ed824d0faa))) (q (q (w 0x8cc1208237047e 0x4c44087c90066 0x7a004c01d01d2 0x1a200fc0090096) (w 0x2400288810f92 0x62c0a287ca8067 0x74009824104ce 0x7c286800d000a)) (q (w 0xcc00481d71102 0x2600481d70576 0x1e4160804b0f19 0x74440800904d2) (w 0xf6c3308144803f 0x2204004826b01d2 0xce02e8573003a 0x75c01b801f16a5))))) (q (q (q (q (w 0x334573878d0f9a 0x25ec04f80330f96 0x2204004826901d2 0x15c43eb84cf003a) (w 0xdc3e6403580ba 0xb0400f810d16a6 0x295c066878d03ae 0x24134826b01d2)) (q (w 0x15c43eb801d1102 0x1b43e6401f80ba 0x1f2c07180550066 0x1f5401a87db003e) (w 0x2402e8573099e 0x2204009801d01d2 0x4e21889b28013 0x12645b58057017d))) (q (q (w 0x7e5a88a4e803b 0xce285856b05a5 0x2201ac28104f9 0x8645694009829a) (w 0x5ac16f40378ada 0x18345928206807f 0xfe116803e8083 0x272c25780d90011)) (q (w 0x2302021c6210c16 0x10c023c0090072 0xa6400440438482 0x26c139862110ca) (w 0xe40044055857a 0xaf404d827300aa 0x1884053860a80ab 0x126402a80471186)))) (q (q (q (w 0x2272021c2bd0086 0x362023c48702ca 0xb540ac405593fe 0x182c0f5825105b2) (w 0x18340238055095e 0x2a62021c0430932 0xef41cc86d90512 0x16645c88af00aa)) (q (w 0x1bfc147820d01ad 0x16e45c83550596 0x16c0c985530085 0x126402c84af0c16) (w 0xc5a021c3a50346 0x11c02b80550732 0x12641d2804302ca 0x6c452740438346))) (q (q (w 0x740ec82ef1312 0x76304860d1496 0x1d4400e808d1469 0x12bc0b2816900d6) (w 0x1c5c09781e30272 0x12640b680430a06 0x7600182cf0936 0x15541d281dd05b1)) (q (w 0x9401c88350087 0x134038401d803a 0xfc12588f30342 0x17c401c860d0436) (w 0x72a01fc01d0002 0x7400085f10072 0x1360cb8042808f 0x3f41a8896913e5))))))) (q (q (q (q (q (q (w 0x118c04b84dd11ee 0xc44165843705ca 0x11c02682f1064a 0x401c8555007e) (w 0xc0d1801d0be2 0xa9c4c2401d8932 0x74410a8a008073 0x1ec41678770807f)) (q (w 0x4840f5811a808f 0x814015820280ab 0x84584857a8057 0x111c1454021871a) (w 0x64c2e5862480af 0x16e4c4860680b3 0xf2c22280a3076d 0x12a431386a880bb))) (q (q (w 0x155400440618102 0x1a62b8853880cf 0x74415c826700cd 0x1be147800880db) (w 0x1b41aa82f104e6 0x6a036c1a1105e 0x2a4178401b8fea 0x1ce0d0801b051e)) (q (w 0x19b402880630085 0x6b4036800900e6 0xfc5654051905e 0x28f402f860d074a) (w 0x9dc11f82371626 0x14441787ef0012 0x84401f80ea80a3 0xa5400440638c1a)))) (q (q (q (w 0x9a4162806f05e2 0x2c4c004406d80a2 0x1fbc025820100df 0x12e15f82bb105e) (w 0xa41008b0d0011 0x8dc136804b15be 0x20bc3f780790576 0x7e4551404b80a2)) (q (w 0x1443f781d700da 0x8fc11b806e80a3 0x1fbc417820704e2 0x146025805100da) (w 0x6b4336801b0011 0x12c03681d700a2 0x7d416c80088037 0x6e036804b0036))) (q (q (w 0x2852025c60d177d 0x68403140518c1a 0x5401f8051031e 0x1834391804b002e) (w 0x5e147804c802b 0x155410a81d102e9 0x1fc00a404b8c1a 0x3fc10d829511e6)) (q (w 0x5630680170096 0x293a026c2cf0005 0x1b62028c6091312 0x9a447b82370aaa) (w 0x2e02031c009015a 0x104004406d8ae2 0x1be221849e8083 0x22039c01d0011))))) (q (q (q (q (w 0x37400440798346 0x97c390882280f7 0xa7428b801880fb 0x9d4047815a8033) (w 0x90436c829d0032 0x1b6200cc063046e 0x12c11b88b9074a 0x22540d5881080ff)) (q (w 0x15f407386db093a 0xe3441584fd13ae 0x27cc40e80ff010a 0x86c00d84d71066) (w 0x90445b80430442 0x4e403f804b046e 0x88c16c820b05b6 0x764034401b85b2))) (q (q (w 0x164c262882d0087 0x20ac2ee86ef0e1e 0x136426d84f30826 0x3045b18a0b0076) (w 0xa5436c8103086e 0x6c13c8267052e 0x8dc12082330c1a 0x6200dc07f0096)) (q (w 0x6c2ea829915ee 0xa6a00cc04b00fe 0x2bdc46080170342 0x642ea8299022e) (w 0x6409182d8802f 0x18341118a248037 0x5440b3875c8077 0xec4178b5d002a)))) (q (q (q (w 0x282c41a836b1056 0x207439f89690c0e 0x65426c84db1066 0x9e400b84d709ba) (w 0x6c14a828f052e 0xa3c0258326802b 0x6400d8015052a 0x1834236800a802b)) (q (w 0xa6457b829a802f 0x1ac38b40198baa 0x6fc48a80bc8037 0xb1c09280908077) (w 0x9d2025c2bb057e 0x64c527406380c6 0x1ae4d0856300d3 0xe2a031c06304e1))) (q (q (w 0x1e4217407f89b6 0x1d624e80748103 0x1122041c5bd0b41 0x15cc559408583aa) (w 0x24600680a0811f 0xda021c0550085 0x21402140338066 0x10e24e831e806f)) (q (w 0xcc202ac5710361 0x1742d24085896a 0xc6a049c2bd0c12 0x5c407a4097821a) (w 0x5600a805e8133 0x5600a801d00bd 0x136c418800b0c09 0x22e4322401d89ba)))))) (q (q (q (q (q (w 0x83400c801480bf 0xa6403185550342 0x660048015802a 0x2400a86090049) (w 0x39204fc01700c7 0xb8a050cb6b124e 0x2802051c60d1322 0x75c306864f0372)) (q (w 0x642dd8024814f 0x1b6415980668153 0x23ac04e40678482 0x23e0d2808f038a) (w 0x19e0ab860d00ce 0x21c04ec5e107f9 0x183417682e905a6 0x27604e85a0810f))) (q (q (w 0x2741f2859d0bd5 0x1834278803f055e 0x21c0ab83210db2 0x21e1228241019e) (w 0x21c1f780830049 0x3b2033c24100ce 0xb240578087807a 0x291c44283f5001e)) (q (w 0x284424d82d309e2 0xc8436c84250c1a 0xf404c409d82ae 0x183400780af0592) (w 0x271a04cc6d90aaa 0x19b42a1838508ba 0x26433b87950ff6 0x16ac04e84fb0bc6)))) (q (q (q (w 0x91424e85a10106 0xdc212860d1422 0x55c19086d90066 0x21a019c49b00ce) (w 0xfc00780af0162 0xcc17683f1110a 0xc8450884250db2 0x19c0ab80a90c1a)) (q (w 0x7ac56940338936 0xac407786730c16 0x2bc01f80b102e2 0x1834008800f0c9e) (w 0x1b6424d80a9002e 0x5dc2ac8874801f 0x3c44282f305d2 0x55c00b860d0db2))) (q (q (w 0x1834047803300ce 0x574120849b11fe 0xce310860a801f 0x174c2f182730049) (w 0x13e40e081990066 0x168c1f883ef09e2 0x5c306800f0b52 0x92007c1570152)) (q (w 0x9142d440378032 0x3403840678766 0x5c0e74007800e 0xe437f400d806e) (w 0x1674033849d0012 0x127437f4039813e 0xa0c5ae407180ce 0x1e0c398877f0e26))))) (q (q (q (q (w 0x21e3ba877b0ed2 0x217442f89a5060d 0x21e043814310da 0x21c425874510d9) (w 0x1e42a088ff04be 0x58c10d82d904f2 0x182c00487390272 0x5c24d803900e2)) (q (w 0x16ac0068037001e 0x259a01cc09f0b3a 0x27c2ce803910e6 0xca41cb403987e2) (w 0x161c2c5855703fa 0x76c051407185d2 0x1418e82f90ac6 0x743068308800b))) (q (q (w 0xb424e858d006e 0xba40388005110a 0x3c054849b0c1a 0x16a424e858d003a) (w 0x2e6c1fe4005806e 0x25ec0338b4b000a 0x6fc0e4860b0c9e 0x63401b80170386)) (q (w 0x19c5a540058072 0x44053402d92f6 0x25ec00780c7005a 0xa402040118072) (w 0x7400880cf005e 0x19c24e858d006e 0x1ea008c03912f6 0x163401b801d05d2)))) (q (q (q (w 0x142d48067093a 0x1601c801107fa 0x240c687ff1085 0x23f2008c0370be2) (w 0x10cc17c8563043e 0x127430680a10022 0x63400680a90936 0x5c01b860b000a)) (q (w 0x182c0f5802a800b 0x191401981d10482 0x3c01b801d000a 0x5c24e860d0b1a) (w 0x5c2cd8062800b 0xcc01b400d800a 0x1421b8017001a 0x14945468376801b))) (q (q (w 0x6341778054801f 0x460048005001a 0x4bc3148343001d 0xdbc103806503c6) (w 0x183430585410436 0x6342618017093a 0x440048015001a 0x2400a8025000a)) (q (w 0x27c2e28024800b 0x17b2002c019000a 0x26cc2b1400d92a6 0x4616a82be801f) (w 0xda00bc2570c11 0x14307401d8be2 0xb65ba87bc8057 0x2a62019c49d06b5)))))))) (q (q (q (q (q (q (w 0x22ec1814039910a 0x1343e040419562 0x185202ac009002a 0x7640368a4f0096) (w 0xa443d404b802a 0x7644c44029805e 0x19e5738054805f 0x8636886a30041)) (q (w 0x4a038c0b50c49 0x8d2009c56305f2 0x4dc320886112b6 0x19416e813904f2) (w 0x1e431285ab01ee 0xfc05280470426 0x5404682d91172 0xac00a80950006))) (q (q (w 0x21b403987b480cb 0x1efc2d583890c1e 0xb6413c80150c4a 0x1c5c03c82dd0272) (w 0x29416782ad0f86 0xb6401580471172 0x22145bc8003002a 0x84c03282bd06c2)) (q (w 0x22e401f8a0103ae 0x17c2e2809280cb 0x22e401d81bf056e 0xec03282068077) (w 0xb6401f8a010056 0x1f0c55387be8057 0x11c12d82cf055a 0x9e40018015011a)))) (q (q (q (w 0x18942de85f10ffe 0x15cc2b6821305b2 0x73c02e80828077 0x11c0748904808f) (w 0x133c01d81d1057e 0xaa01dc2d9002a 0x17c401d803f0ffe 0xb3c3b7402b85b2)) (q (w 0xae00a802b0f5e 0x17c55e85c516ed 0xac111821b042a 0xbbc175806c8057) (w 0x249402b806c8077 0x11e3048aad0ae2 0x4345878073093d 0x29bc38b4057955a))) (q (q (w 0x4422189c480bb 0x11c13f80570302 0x49415d8ac90076 0x18243128aad03b2) (w 0x86c02f86150056 0x79414640118446 0x2ce40dd806114de 0x1edc3e187170036)) (q (w 0x13447f839f0f0e 0x5416880030102 0x15e02688b2808f 0x540b780d3008e) (w 0x11e22d81250272 0x204026805d11fd 0x11c305854100ae 0x884105801500fa))))) (q (q (q (q (w 0x16ac30a81390492 0x88c12a82bd0b96 0x11e10d805f0022 0x21ac0f1801b05ed) (w 0x1343148003025e 0x5a4009808d075a 0x54023807302ca 0x88c30a81390442)) (q (w 0x442e585cd005e 0x5a008c21b00be 0x4e039891500de 0x5bc003810916d9) (w 0x162c1038089093e 0x4c56581c9037e 0x1c42b681bd00e6 0x2e400f87ff03b2))) (q (q (w 0x5400882d905ba 0x1e01588b90be2 0xac00381d100d1 0x9c01e4007802a) (w 0x461fc80f105fa 0x2a22009c4dd05c1 0x543e140178832 0x5a015c04d0012)) (q (w 0x1645d180070aa2 0x15200bc2a3032e 0x132402a403d875e 0x15e2c684ca808f) (w 0x15202ec24500a9 0x163413f405f9286 0x1962c688b080c3 0x152034c97100a9)))) (q (q (q (w 0x1d9c02a406d8ce6 0x1ee38d805480df 0x15203ecaa900a9 0x298402a408795d2) (w 0x1de03b80548113 0x94a046c34500a9 0x163405b408f8b1a 0x8e01180548127)) (q (w 0x15204ac11f00a9 0x44c02a4099823a 0x27e08c8054813b 0x152050c1cf00a9) (w 0x2c02a40a38352 0x1d603a80548017 0x7a021c04300a9 0x1634527401f8b1a))) (q (q (w 0x20e0418054814b 0x1aa028c58d00a1 0x2a2c02a406b8b1a 0x160028054814f) (w 0x152025c58d0095 0xe402a40418082 0x2a64b680548073 0x1c2019c03300a9)) (q (w 0x743e240558b1a 0x1c601e8b46803b 0x152057c5730339 0x88416c8213120a) (w 0x1ebc03c800902de 0x2c601b8503096e 0xc059c3930f79 0x106c23c814f0f66)))))) (q (q (q (q (w 0x1ebc3dc80370162 0x129435186950ea2 0x100c22d84b70f6a 0x2ca058c5030272) (w 0x1ecc22d8003029e 0x1ebc3dc841908f2 0x1ed425286a30d2a 0x4e4201845b096e)) (q (w 0x1c00440038a06 0xe3a88003000f 0x23e00480ad011d 0xe00e8003149a) (w 0x1eea003c0070049 0x7cc0f883a7015e 0x95c02b82d90416 0x1942a08989005e))) (q (q (w 0x24031860b0b56 0x2c401280790102 0x100c00187c3000e 0x2b403f80a48007) (w 0xcda012c60b149a 0x594004402f85f2 0x1c2438085097e 0x1f1403987b90f5e)) (q (w 0x140a000c0030002 0x5412d40658272 0x130c2d5808c80e7 0xc143dd89b710de) (w 0x1fe3dc807b0086 0x29dc2d585410c0d 0x1043dd84fd10de 0xf41a487bf00fe)))) (q (q (w 0x1ee443c847508f2 0x218435188590f5e 0x19422d84a50d4e 0x37401a40418f86) (w 0x1f0c3da8b3904f2 0x100c20d8419082e 0x16ac04387af00ca 0x1ee4033805d011a)) (w 0x114c22d89790846 0x1ac005007a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1013429225384730678),(1,977381185167450166),(2,14967038066),(3,1753270),(4,192),(5,121510666362994),(6,75264192587205291147804856),(7,72544293987534711572594860),(8,36890458415883496521294012752573137040),(9,134702188298408),(10,1581239),(11,9335174029558664405173),(12,183),(13,819734300642762767),(14,16912924726),(15,101717040775283),(16,124528693981768189456154641),(17,986406527370879090),(18,9335174018563480928371),(20,15771820167),(21,2031736),(22,8634112154473641828406),(23,1117015867454496920),(25,986406525491798130),(26,4746653365869257633333033437118518),(27,252),(28,8670843497642856595570),(29,1925315),(30,120410953375858),(31,130854904406189),(32,2821381866772685016709632452165690688782663734),(33,571997215002210520882378014834),(34,1058467972921311371),(35,129208120270962),(37,9335133494415386484851),(38,55),(40,1139531664218996851),(42,76473708756678421083684979),(43,15705333875),(44,1139547611030438069),(45,139104060088490),(46,12013690994),(47,986406529451376754),(48,15436898419),(49,1999068),(50,1490977),(51,1017933926738837618),(52,8338928240844812271730),(53,8855504637148823732339),(54,9298276030116244635762),(55,124259646742642),(56,70730351788231059991249010),(57,15436619878),(58,990912328974811250),(59,986407080079450226),(60,241),(61,986407080079966322),(62,124259378307186),(64,1491056),(65,1139547610090717298),(67,1017933926738862194),(68,68312389301861840631775286),(70,1099002568590942322),(71,136901412946035),(72,1053964373293457555),(73,76473708756678420748140659),(74,1049459124130234482),(75,14698299531),(76,986406529921523826),(78,8412701704137785655410),(79,1049459124130619506),(80,139104932823154),(81,999920078253351026),(82,100067639115891),(83,139102986346610),(84,8191340775807120490610),(85,614090803816416128956810748072),(106,8634121186418619629703),(109,9335052421375286984909),(116,1515673),(121,100953939833753197487767566),(125,68916963067816319242567830),(151,1491025),(175,68917073748282960992985282),(179,12953297041),(191,873792345753075846),(193,124804368777350),(200,15772377245),(239,616563056637872157412197679264),(240,4503229787095153388458319786729618),(241,14631223386),(265,15772172464),(277,8892357563211104788625),(294,1892574),(419,614085967522769794793001386134),(470,139104060448987),(523,8412728726839155589314),(524,9187505488733838868674),(525,8412692696941886718105),(529,15705358563),(641,1491104),(682,12953518253),(786,1139544862251368620),(788,15704965226),(875,15532703509397612847160),(903,3383667),(964,819735405792378934),(1072,3449209),(1079,13872496542763753201752),(1083,1026940026280878283),(1084,9335079443522806939842),(1089,8634076146574324023500),(1098,3514721),(1119,15973753047),(1129,3383631),(1151,15033876576),(1152,3383659),(1189,999917328870465671),(1212,999919527894032538),(1217,13356005721448725102666),(1220,16443154602),(1225,194069171617862),(1226,3579064711052293357600),(1295,14698299549),(1366,1925274),(1420,100067639132328),(1451,1585329197751664672),(1492,1860045476553515050)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1872411 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1efc38b822b0115 0x1fe3dc8385070e 0x19403f8993094d 0x340f081de810b) (w 0x2143da847300da 0xc14197804f0092 0xd403b807b0f12 0xc0c22d833b0132)) (q (w 0x1a4229805f12f2 0xf400287af012a 0x108c033805d010e 0x11c406d400d8f72) (w 0x1420f841700da 0x220a01ac07d007a 0xbc305860f0a5a 0x1ebc03d80350106))) (q (q (w 0x43404480c700ea 0x1420087b908a6 0x32024c037007a 0x1dc0218789008a) (w 0x1ebc04e89790832 0x19c02e803d000a 0x21bc04040438f72 0x1f0c43084f50f76)) (q (w 0x20c353809f062a 0x1ed401b84a510f2 0x1dc4a58403006a 0x1ebc032810d0112) (w 0x16ac3dc803d000a 0x32027c45b011a 0xc420184f50082 0x25400280771296)))) (q (q (q (w 0x11cc3da87b9013a 0xf4037804300da 0x8e01182be801b 0x19c02e800d0f12) (w 0x1fc4ca400d809e 0x21dc18187b506ca 0x9c201807d006a 0x2240198077062a)) (q (w 0x12419d810d060a 0x21c006807508a6 0x1ee43d7806500ce 0x108a006c03d000a) (w 0x1d4006834b049a 0x11c4414027800a 0xc401484228063 0x9c01e8005001a))) (q (q (w 0xd1c1e980628053 0x106420d84170052 0xf43dc87af004e 0x1e22013c077000a) (w 0x114c02980270146 0x9e01e800500ea 0x9c014c879006d 0x352018c7af0f72)) (q (w 0xce08681831296 0x244019802300e1 0x3408884970082 0x1ebc0af87b507a2) (w 0x3ec210809f0806 0x14013803105f2 0xafa011c7b9007a 0xcec4c187bd0a6a))))) (q (q (q (q (w 0x11f408487c500be 0x3426180230ea2 0x1ed45ab86a31202 0x19420187af02be) (w 0x1e43df87b9004e 0x26c02287888047 0x1401180a900ee 0xd3401c4031807a)) (q (w 0x1dc3d7803100be 0xc4c01440318046 0x1ee43d780310846 0x8c03d8027001a) (w 0x7640928050801b 0x59c00d80f3155a 0x234c28187690012 0x1efc1c28b570d46))) (q (q (w 0xc032840300f2 0x1ecc00e80010f6a 0x182c0c8806a8037 0xc03c803708fa) (w 0x584017401b8036 0xdc004848b004a 0x6c00080030a06 0xe01d82128003)) (q (w 0x6e0048015000d 0x4200cc0190101 0x1c3c06385910736 0x964085817f02de) (w 0xaec04b8a1f0042 0x4c38b8b19057a 0x82c110821b0b56 0x4e42aa82d90c4a)))) (q (q (q (w 0x43d780190a06 0x1e4030804b005a 0x12741268015009a 0x23a008c4a1006e) (w 0x744312805504ae 0xdc03c8015003e 0x1ed400783ac8027 0x12c00985550022)) (q (w 0x134000824d00c2 0x127403c8015006e 0x5402c808e8003 0xec00b400f80f2) (w 0xdc0078079011e 0x2ea4368400f802a 0x82c4c4857d039a 0x155416c80930c4a))) (q (q (w 0x13f40098629005a 0x1e403080730096 0x4bc0268019006e 0xac000801503c6) (w 0x2ac4c44001801e 0x24c31282d9031e 0x3c03c80570026 0xdc0008573007e)) (q (w 0x3e00a804d0f5e 0x225445f84a711fd 0x150422d857b0db6 0x82c052805b00a2) (w 0x15cc007800303b2 0xdc00c812f0002 0x600a85030272 0x6342aa80e90565)))))) (q (q (w 0x400d4003802a 0x1b5413c86d68003 0x13f410d857705b2 0x1504001802b1632) (w 0x182c05080a70b56 0x934005807300c6 0x1c0978005001a 0x5401b8019009a)) (w 0x90002 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h39 h55 h59 h61 h79 h87 h93 h94 h95 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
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
  have u23 := (R u87 Z1129 87)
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
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4118,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R u87 Z1176 87) u95 95),(R Z2222 u123 123),(R (R Z3201 u61 61) u64 64)⟩,⟨Z377,Z1402,Z2368,Z3684⟩,⟨Z627,(R u98 Z1742 98),Z2654,Z3873⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z2017 39),Z2898,(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z113,Z4136,Z113,Z113⟩,(R u87 Z1216 87),Z2257,Z3341⟩,⟨(R u65 Z449 65),Z1432,Z2435,Z3756⟩,⟨Z697,(R u34 Z1802 34),Z2699,Z3909⟩,⟨(R u87 Z948 87),Z2076,(R (R Z2959 u123 123) u125 125),Z4011⟩⟩,⟨⟨⟨Z194,Z4158,Z194,Z194⟩,(R u93 Z1274 93),Z2303,Z3463⟩,⟨Z531,(R (R (R u93 Z1499 93) u95 95) u125 125),(R Z2486 u128 128),Z3800⟩,⟨Z782,Z1860,Z2753,Z3934⟩,⟨(R u82 Z1000 82),(R u34 Z2125 34),Z2995,Z4047⟩⟩,⟨⟨(R Z296 u66 66),(R u31 Z1346 31),Z2337,Z3582⟩,⟨Z591,(R u34 (R u1 Z1663 1) 34),Z2597,Z3835⟩,⟨Z815,(R u98 Z1936 98),Z2801,Z3959⟩,⟨(R u18 Z1087 18),(R (R Z2195 u47 47) u59 59),Z3111,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4122,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R u87 Z1181 87) u95 95),Z2230,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z388,Z1413,Z2374,Z3716⟩,⟨(R u93 Z654 93),(R u39 Z1752 39),Z2671,Z3877⟩,⟨(R u82 Z902 82),(R u39 Z2021 39),(R Z2909 u128 128),Z3984⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4140,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1223,Z2266,Z3397⟩,⟨Z471,Z1438,(R (R Z2460 u47 47) u64 64),Z3761⟩,⟨Z706,(R u98 Z1826 98),(R (R Z2724 u55 55) u61 61),Z3915⟩,⟨Z952,Z2093,(R (R Z2964 u123 123) u125 125),Z4016⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4162,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1288,Z2313,Z3489⟩,⟨Z548,(R Z1521 u29 29),Z2525,Z3806⟩,⟨Z786,Z1877,Z2768,Z3938⟩,⟨(R u82 Z1011 82),(R u98 Z2145 98),Z3003,Z4066⟩⟩,⟨⟨(R u39 Z307 39),Z1370,Z2348,Z3614⟩,⟨Z610,(R u98 (R u65 Z1689 65) 98),(R (R Z2620 u55 55) u59 59),Z3841⟩,⟨Z822,(R u98 Z1943 98),(R u127 Z2834 127),(R Z3964 u79 79)⟩,⟨(R u82 Z1109 82),Z2201,(R (R Z3119 u123 123) u128 128),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4126,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1202,Z2241,Z3317⟩,⟨(R u1 Z421 1),Z1423,Z2378,Z3722⟩,⟨Z671,(R u39 Z1765 39),Z2681,Z3896⟩,⟨(R u82 Z909 82),Z2053,(R (R Z2933 u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4148,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1227,Z2273,Z3437⟩,⟨(R Z510 u66 66),Z1442,Z2468,Z3774⟩,⟨(R u31 Z736 31),(R u98 Z1836 98),Z2733,(R Z3919 u79 79)⟩,⟨(R u87 Z962 87),Z2103,Z2969,Z4039⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4166,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1316 82),(R Z2323 u125 125),Z3498⟩,⟨(R Z560 u79 79),Z1606,(R u34 (R u18 Z2551 18) 34),Z3826⟩,⟨Z790,(R Z1901 u103 103),Z2787,Z3944⟩,⟨(R u93 (R u87 Z1051 87) 93),(R u98 Z2154 98),Z3016,Z4071⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z1389 u95 95) u123 123),Z2357,Z3635⟩,⟨Z615,(R u34 (R Z1729 u2 2) 34),(R Z2641 u123 123),Z3859⟩,⟨(R Z827 u79 79),Z1955,(R u127 (R u87 Z2847 87) 127),(R Z3970 u79 79)⟩,⟨(R u87 Z1156 87),Z2209,Z3177,Z4097⟩⟩⟩,⟨⟨⟨⟨Z88,Z4131,Z88,Z88⟩,(R u87 Z1212 87),Z2252,Z3328⟩,⟨(R u65 Z441 65),Z1427,(R u127 Z2411 127),Z3737⟩,⟨Z690,Z1792,Z2693,Z3903⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2060 u103 103),Z2946,Z4004⟩⟩,⟨⟨⟨Z158,Z4154,Z158,Z158⟩,Z1264,(R (R Z2297 u47 47) u61 61),Z3456⟩,⟨Z518,(R (R (R u93 Z1494 93) u94 94) u95 95),Z2476,Z3789⟩,⟨Z777,(R u98 Z1841 98),(R Z2748 u125 125),Z3927⟩,⟨(R u18 Z983 18),Z2114,Z2989,Z4043⟩⟩,⟨⟨Z261,(R u82 Z1334 82),(R Z2328 u125 125),Z3546⟩,⟨Z586,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨Z794,(R u34 Z1916 34),Z2794,Z3951⟩,⟨(R u93 (R u87 Z1064 87) 93),(R u98 Z2163 98),(R (R Z3092 u59 59) u64 64),Z4075⟩⟩,⟨⟨Z365,Z1394,Z2363,Z3665⟩,⟨Z619,(R u98 Z1735 98),(R Z2646 u123 123),Z3863⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z2881 u55 55) u64 64),(R Z3974 u79 79)⟩,⟨(R u87 Z1167 87),Z2218,Z3197,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4119,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R u87 Z1177 87) u95 95),Z2223,Z3220⟩,⟨Z378,Z1404,Z2369,Z3686⟩,⟨(R Z644 u29 29),(R u98 (R Z1745 u66 66) 98),Z2655,Z3874⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z2018 39),Z2901,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4137,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u87 Z1217 87),Z2258,Z3342⟩,⟨(R u65 Z450 65),Z1433,(R (R Z2456 u47 47) u64 64),Z3758⟩,⟨Z699,(R u34 Z1810 34),Z2700,Z3911⟩,⟨(R u87 Z949 87),Z2083,(R (R Z2960 u123 123) u125 125),Z4012⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4159,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1277,Z2306,Z3464⟩,⟨Z541,Z1516,Z2488,Z3801⟩,⟨Z783,(R u39 Z1866 39),Z2755,Z3935⟩,⟨(R u82 Z1007 82),(R u34 Z2126 34),Z2997,Z4048⟩⟩,⟨⟨(R Z298 u66 66),(R u31 Z1352 31),Z2339,Z3601⟩,⟨Z594,(R u34 (R u1 Z1666 1) 34),(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨Z817,(R u98 Z1937 98),Z2802,Z3960⟩,⟨(R u18 Z1093 18),(R (R Z2196 u47 47) u59 59),Z3112,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4123,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1182,Z2231,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z402,Z1414,Z2375,Z3718⟩,⟨(R u93 Z663 93),Z1754,Z2678,Z3878⟩,⟨(R u82 Z903 82),Z2030,(R Z2910 u128 128),Z3987⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4142,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1224,Z2268,Z3399⟩,⟨Z472,Z1439,(R Z2461 u64 64),Z3762⟩,⟨(R Z718 u94 94),(R u98 Z1827 98),(R (R Z2726 u55 55) u61 61),Z3916⟩,⟨Z953,Z2096,Z2965,Z4035⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4163,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1299 18),Z2315,Z3491⟩,⟨Z554,(R u63 (R u31 Z1560 31) 63),Z2537,Z3808⟩,⟨Z787,Z1886,Z2781,Z3939⟩,⟨Z1021,(R u98 Z2148 98),Z3004,Z4068⟩⟩,⟨⟨(R u39 Z309 39),Z1375,Z2349,Z3619⟩,⟨Z611,(R u98 (R u65 Z1692 65) 98),Z2623,Z3848⟩,⟨Z823,(R u98 Z1944 98),(R u127 Z2837 127),(R Z3966 u79 79)⟩,⟨(R u82 Z1115 82),Z2203,(R (R Z3120 u123 123) u128 128),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4128,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1203 u23 23),Z2242,Z3323⟩,⟨(R u1 Z424 1),Z1424,Z2379,Z3724⟩,⟨Z676,Z1780,Z2682,(R Z3897 u79 79)⟩,⟨(R u82 Z910 82),Z2054,(R (R Z2934 u59 59) u61 61),Z3997⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4150,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1235,Z2275,Z3439⟩,⟨Z512,Z1444,Z2470,Z3784⟩,⟨(R u31 Z738 31),(R u98 Z1837 98),Z2736,Z3921⟩,⟨Z963,Z2106,Z2972,Z4040⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4167,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1322 82),(R Z2325 u125 125),Z3500⟩,⟨Z565,(R u31 Z1611 31),(R u34 (R u18 Z2557 18) 34),Z3827⟩,⟨Z791,(R Z1904 u103 103),Z2788,Z3946⟩,⟨(R u93 Z1057 93),(R u98 Z2157 98),Z3017,Z4072⟩⟩,⟨⟨Z353,(R (R Z1390 u95 95) u123 123),Z2358,Z3639⟩,⟨Z616,(R u98 Z1730 98),(R Z2642 u123 123),Z3860⟩,⟨(R Z828 u79 79),(R u39 Z1959 39),(R u127 (R u87 Z2850 87) 127),(R Z3971 u79 79)⟩,⟨(R u87 Z1158 87),Z2211,Z3194,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4132,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u87 Z1213 87),Z2253,Z3335⟩,⟨(R u65 Z443 65),Z1428,(R u127 Z2414 127),Z3738⟩,⟨Z691,(R Z1794 u103 103),Z2695,Z3905⟩,⟨Z917,Z2064,Z2947,Z4006⟩⟩,⟨⟨⟨Z159,Z4155,Z159,Z159⟩,Z1265,(R (R Z2299 u47 47) u61 61),Z3458⟩,⟨Z519,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2479,Z3791⟩,⟨Z778,Z1852,(R Z2750 u125 125),Z3929⟩,⟨(R u18 Z985 18),Z2115,Z2990,Z4044⟩⟩,⟨⟨Z262,(R Z1337 u94 94),Z2329,Z3553⟩,⟨Z587,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨Z795,(R u34 Z1918 34),Z2795,Z3952⟩,⟨(R u93 Z1069 93),Z2170,(R (R Z3093 u59 59) u64 64),Z4076⟩⟩,⟨⟨Z366,Z1397,Z2364,Z3680⟩,⟨Z620,(R u98 Z1736 98),Z2647,Z3864⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z2883 u55 55) u64 64),(R Z3975 u79 79)⟩,⟨(R u87 Z1168 87),(R Z2219 u123 123),(R (R Z3198 u61 61) u64 64),Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4120,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R u87 Z1179 87) u95 95),Z2226,(R (R Z3224 u125 125) u128 128)⟩,⟨Z379,Z1407,Z2370,Z3688⟩,⟨(R u93 Z650 93),Z1746,Z2664,Z3875⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z2019 39),(R Z2906 u128 128),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4138,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u87 Z1218 87),Z2259,Z3392⟩,⟨(R u65 Z452 65),Z1436,(R (R Z2458 u47 47) u64 64),Z3759⟩,⟨Z701,(R u34 Z1813 34),(R (R Z2721 u55 55) u61 61),Z3912⟩,⟨(R u87 Z950 87),Z2089,(R (R Z2961 u123 123) u125 125),Z4014⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4160,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u93 Z1280 93),Z2309,Z3467⟩,⟨Z546,Z1519,Z2499,Z3803⟩,⟨Z784,(R u39 Z1867 39),Z2757,Z3936⟩,⟨(R u82 Z1009 82),(R u34 Z2131 34),Z2998,Z4049⟩⟩,⟨⟨Z300,(R Z1365 u59 59),Z2343,Z3603⟩,⟨Z597,(R u34 (R u1 Z1668 1) 34),(R (R Z2616 u55 55) u59 59),Z3839⟩,⟨Z819,(R u98 Z1938 98),Z2804,(R Z3961 u79 79)⟩,⟨(R u18 Z1095 18),Z2197,Z3113,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4124,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1198,Z2233,(R u127 Z3260 127)⟩,⟨Z406,Z1415,Z2376,Z3719⟩,⟨(R u93 Z664 93),(R u39 Z1763 39),Z2679,Z3879⟩,⟨(R u82 Z906 82),Z2031,Z2912,Z3988⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4144,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1225,Z2269,Z3434⟩,⟨(R Z507 u66 66),Z1440,Z2462,Z3763⟩,⟨(R Z721 u94 94),(R u98 Z1828 98),Z2729,Z3917⟩,⟨(R u87 Z960 87),Z2097,Z2966,Z4036⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4164,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1303 18),Z2317,Z3495⟩,⟨Z558,(R u63 (R u31 Z1563 31) 63),Z2538,Z3809⟩,⟨Z788,Z1898,Z2782,(R Z3940 u79 79)⟩,⟨Z1023,(R u98 Z2151 98),Z3010,Z4069⟩⟩,⟨⟨(R u87 Z329 87),Z1381,Z2354,Z3620⟩,⟨Z613,(R u98 (R u65 Z1694 65) 98),Z2632,Z3854⟩,⟨(R Z824 u79 79),(R u98 Z1948 98),(R u127 (R u87 Z2841 87) 127),(R Z3967 u79 79)⟩,⟨(R u82 Z1121 82),Z2205,(R (R Z3122 u123 123) u128 128),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4129,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u87 Z1210 87),Z2243,Z3325⟩,⟨(R u65 Z437 65),Z1425,Z2380,Z3733⟩,⟨Z681,Z1781,Z2690,Z3899⟩,⟨(R u82 Z912 82),Z2056,(R (R Z2935 u59 59) u61 61),Z3998⟩⟩,⟨⟨⟨Z139,Z4152,Z139,Z139⟩,(R Z1256 u29 29),Z2276,Z3445⟩,⟨Z513,Z1446,Z2472,Z3786⟩,⟨(R u31 Z741 31),(R u98 Z1839 98),Z2745,Z3923⟩,⟨Z967,Z2109,Z2977,Z4041⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1323 82),(R Z2326 u125 125),Z3524⟩,⟨Z569,(R Z1632 u64 64),(R u34 (R u18 Z2561 18) 34),Z3828⟩,⟨Z792,Z1905,Z2789,Z3948⟩,⟨(R u93 Z1058 93),(R u98 Z2160 98),Z3071,Z4073⟩⟩,⟨⟨Z356,(R (R Z1392 u95 95) u123 123),Z2361,Z3641⟩,⟨Z617,(R u98 Z1731 98),(R Z2644 u123 123),Z3861⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2859,(R Z3972 u79 79)⟩,⟨(R u87 Z1159 87),Z2214,Z3195,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4134,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u87 Z1214 87),Z2254,Z3337⟩,⟨(R u65 Z446 65),Z1429,(R u127 Z2420 127),Z3739⟩,⟨Z694,(R Z1795 u103 103),Z2696,Z3907⟩,⟨(R Z938 u23 23),Z2070,Z2948,Z4008⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4156,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u93 Z1268 93),(R (R Z2300 u47 47) u61 61),Z3460⟩,⟨Z520,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R Z2482 u128 128),Z3794⟩,⟨Z780,(R u39 Z1854 39),(R Z2751 u125 125),Z3931⟩,⟨(R u82 Z997 82),Z2117,Z2992,Z4045⟩⟩,⟨⟨(R Z294 u66 66),Z1341,Z2332,Z3561⟩,⟨Z588,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u98 (R u82 Z2587 82) 98),Z3832⟩,⟨Z796,(R u34 Z1924 34),Z2799,Z3954⟩,⟨Z1076,(R (R Z2191 u47 47) u59 59),(R (R Z3094 u59 59) u64 64),Z4077⟩⟩,⟨⟨Z369,Z1400,Z2365,Z3682⟩,⟨Z622,(R u98 Z1739 98),Z2652,Z3866⟩,⟨(R u82 (R u65 Z859 65) 82),Z2011,(R (R Z2884 u55 55) u64 64),(R Z3976 u79 79)⟩,⟨(R u87 Z1171 87),(R Z2220 u123 123),(R (R Z3199 u61 61) u64 64),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4121,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u87 Z1180 87) u95 95),Z2229,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z381,Z1412,Z2371,Z3706⟩,⟨(R u93 Z652 93),(R u39 Z1751 39),Z2665,Z3876⟩,⟨(R u82 Z901 82),(R u39 Z2020 39),(R Z2907 u128 128),Z3983⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4139,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1222,Z2261,Z3395⟩,⟨Z460,Z1437,(R (R Z2459 u47 47) u64 64),Z3760⟩,⟨Z704,Z1824,(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨Z951,Z2091,(R Z2963 u125 125),Z4015⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4161,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1285,Z2311,Z3488⟩,⟨Z547,Z1520,Z2511,Z3805⟩,⟨Z785,(R u39 Z1868 39),Z2767,Z3937⟩,⟨(R u82 Z1010 82),(R u34 Z2134 34),Z3001,Z4065⟩⟩,⟨⟨(R u39 Z304 39),Z1369,Z2345,Z3613⟩,⟨Z598,(R u34 (R u1 Z1669 1) 34),(R (R Z2619 u55 55) u59 59),Z3840⟩,⟨Z820,(R u98 Z1942 98),Z2805,(R Z3962 u79 79)⟩,⟨(R u82 Z1103 82),Z2200,(R (R Z3118 u123 123) u128 128),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4125,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1201,Z2236,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u1 Z417 1),Z1421,Z2377,Z3721⟩,⟨(R Z666 u79 79),(R u39 Z1764 39),Z2680,Z3881⟩,⟨(R u82 Z907 82),Z2051,Z2920,Z3992⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4146,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1226,Z2271,Z3436⟩,⟨(R Z509 u66 66),Z1441,Z2465,Z3764⟩,⟨(R Z722 u94 94),(R u98 Z1829 98),Z2730,Z3918⟩,⟨(R u87 Z961 87),Z2102,Z2968,Z4037⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4165,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1306 18),Z2320,Z3496⟩,⟨(R Z559 u79 79),(R u63 (R u31 Z1572 31) 63),Z2539,Z3823⟩,⟨Z789,(R Z1900 u103 103),Z2783,Z3942⟩,⟨(R (R Z1044 u23 23) u29 29),(R u98 Z2152 98),Z3015,Z4070⟩⟩,⟨⟨(R u87 Z332 87),(R Z1388 u95 95),Z2356,Z3632⟩,⟨Z614,(R u98 (R u65 Z1695 65) 98),Z2636,Z3858⟩,⟨(R Z825 u79 79),(R u98 Z1950 98),(R u127 Z2843 127),(R Z3968 u79 79)⟩,⟨(R Z1126 u94 94),Z2207,(R Z3123 u128 128),Z4096⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4130,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u87 Z1211 87),Z2250,Z3327⟩,⟨(R u65 Z440 65),Z1426,Z2381,Z3735⟩,⟨Z687,Z1782,Z2691,Z3901⟩,⟨(R u82 Z914 82),(R Z2059 u103 103),(R (R Z2938 u59 59) u61 61),Z4000⟩⟩,⟨⟨⟨Z146,Z4153,Z146,Z146⟩,(R u93 Z1262 93),Z2281,Z3446⟩,⟨Z517,(R u93 Z1490 93),Z2474,Z3787⟩,⟨(R Z746 u47 47),(R u98 Z1840 98),(R Z2747 u125 125),Z3925⟩,⟨(R u18 Z981 18),Z2112,Z2978,Z4042⟩⟩,⟨⟨Z249,(R u82 Z1329 82),(R Z2327 u125 125),Z3525⟩,⟨Z574,Z1649,(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨Z793,(R u34 Z1910 34),Z2793,Z3950⟩,⟨(R u93 (R u87 Z1063 87) 93),(R u98 Z2161 98),Z3085,Z4074⟩⟩,⟨⟨Z359,(R (R Z1393 u95 95) u123 123),Z2362,Z3652⟩,⟨Z618,(R u98 Z1732 98),(R Z2645 u123 123),Z3862⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z2880 u55 55) u64 64),(R Z3973 u79 79)⟩,⟨(R u87 Z1162 87),(R Z2217 u123 123),Z3196,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4135,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u87 Z1215 87),Z2255,Z3339⟩,⟨(R u65 Z447 65),Z1430,(R (R Z2430 u79 79) u103 103),Z3745⟩,⟨Z695,Z1799,Z2697,Z3908⟩,⟨(R Z940 u23 23),Z2074,Z2958,Z4010⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4157,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u93 Z1273 93),(R (R Z2302 u47 47) u61 61),Z3462⟩,⟨Z522,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R Z2485 u128 128),Z3799⟩,⟨Z781,(R u39 Z1855 39),(R Z2752 u125 125),Z3933⟩,⟨(R u82 Z998 82),(R u34 Z2119 34),Z2994,Z4046⟩⟩,⟨⟨(R Z295 u66 66),(R u31 Z1342 31),Z2333,Z3579⟩,⟨Z590,(R (R Z1657 u95 95) u128 128),Z2594,Z3833⟩,⟨Z797,(R u98 Z1932 98),Z2800,Z3957⟩,⟨(R u18 Z1077 18),(R (R Z2193 u47 47) u59 59),(R (R Z3096 u59 59) u64 64),Z4078⟩⟩,⟨⟨Z375,Z1401,Z2367,Z3683⟩,⟨Z625,(R u98 Z1740 98),Z2653,Z3868⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z2014 39),Z2897,(R Z3977 u79 79)⟩,⟨(R u87 Z1174 87),(R Z2221 u123 123),(R (R Z3200 u61 61) u64 64),Z4117⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
