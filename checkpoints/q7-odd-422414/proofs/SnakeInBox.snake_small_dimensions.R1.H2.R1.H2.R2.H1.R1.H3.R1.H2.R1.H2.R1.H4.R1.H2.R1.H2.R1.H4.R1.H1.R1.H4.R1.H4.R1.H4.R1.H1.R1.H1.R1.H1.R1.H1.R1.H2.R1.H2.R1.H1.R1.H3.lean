import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2571237 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 133056611369066) (lf 141838208024582) (lf 141838208024582)) (lf 131403384971431) (lf 120410953375891) (lf 1693419988130267224)) (node (lf 10035389090457605750792) (lf 7852171315) (lf 122610379350227) (lf 3506479)) (node (lf 12550627475) (lf 33539064504349) (lf 1908841) (lf 3539307)) (node (lf 1384489) (lf 15638077641) (lf 1974385) (lf 128653330300956))) (node (node (lf 13356032135) (lf 62126769446957) (lf 14832836821) (lf 139104664395965)) (node (lf 14161436819) (lf 12282388631) (lf 139103053766869) (lf 3375425)) (node (lf 121508719730843) (lf 139101174472885) (lf 1117024664621220008) (lf 3506547)) (node (lf 58827831894059) (lf 1679437) (lf 1085498367919587536) (lf 119858981978166))) (node (node (lf 11476770955) (lf 132504104607913) (lf 999917878962176198) (lf 8658034801)) (node (lf 10268893319) (lf 12953395353) (lf 14967070935) (lf 3244369)) (node (lf 1253521) (lf 1441222253865320508) (lf 131407411962027) (lf 3539325)) (node (lf 1053937981860438154) (lf 6376005707) (lf 133605898215603) (lf 119859653066816))) (node (node (lf 25839664226311) (lf 11289668611578937106450) (lf 136903762043081) (lf 3375377)) (node (lf 1253527) (lf 11584834533905444192282) (lf 1612345848116068390) (lf 3162467)) (node (lf 56628003266567) (lf 6912794631) (lf 139104127639725) (lf 131951059927056)) (node (lf 15906349229) (lf 114912656949392) (lf 136905641320661) (lf 128657491050586)))) (node (node (node (node (lf 9799024774) (lf 138554572243056) (lf 9799024774) (lf 9799024774)) (lf 1071953480082866342) (lf 981902380739747986) (lf 16712114393)) (node (lf 7674638247921714299016) (lf 16443154611) (lf 122610245066955) (lf 3408183)) (node (lf 14698373275) (lf 68723839311917) (lf 13282196226605859799080) (lf 3285391)) (node (lf 7046766601) (lf 8560262142083443769480) (lf 13577380161132188991568) (lf 100067235512366))) (node (node (lf 22541666230281) (lf 62125695639569) (lf 1761367) (lf 139104597278908)) (node (lf 954862087250813074) (lf 12953510069) (lf 139103053766813) (lf 3522881)) (node (lf 1269911) (lf 139100905971869) (lf 59930564976683) (lf 3252619)) (node (lf 102816082665643) (lf 6241787981) (lf 1085497268139327664) (lf 131953610063926))) (node (node (lf 13624270987) (lf 8855301943827497320616) (lf 999917328870719638) (lf 3187075)) (node (lf 12282159251) (lf 864791196094234776) (lf 63229100089443) (lf 3473751)) (node (lf 105563586494608) (lf 1581245) (lf 1071986469458493610) (lf 3441023)) (node (lf 4094009387) (lf 1504253957957566534) (lf 1099011914909499570) (lf 131954281152576))) (node (node (lf 3154239495) (lf 102816485367955) (lf 136903761928345) (lf 3490073)) (node (lf 32437539397643) (lf 102816351084699) (lf 128108608643239) (lf 3408231)) (node (lf 96218610196615) (lf 126458200129735) (lf 132507057627309) (lf 102264782405656)) (node (lf 26941189349415) (lf 63227757764691) (lf 139104933028053) (lf 1884262)))) (node (node (node (lf 2617434119) (lf 1450033) (lf 7852433491) (lf 68727329366109)) (node (lf 3422773267) (lf 16443220149) (lf 8191345281055680184474) (lf 3522871)) (node (lf 1286173) (lf 106115557187765) (lf 136904835915977) (lf 3457393)) (node (lf 1450153) (lf 6107521035) (lf 132507192107241) (lf 1425454))) (node (node (lf 1138699) (lf 132503030849709) (lf 12617996333166656897046) (lf 1056831)) (node (lf 47830433718291) (lf 12953510041) (lf 995415378645057692) (lf 3293509)) (node (lf 1826967) (lf 4362592315) (lf 1630362445917274154) (lf 3449251)) (node (lf 129205167038635) (lf 15906480331) (lf 63228563054643) (lf 1523770))) (node (node (lf 7453250302387237781643) (lf 32439284441139) (lf 66526426882121) (lf 3326211)) (node (lf 14429642887) (lf 1116998272919339160) (lf 15705358563) (lf 3359067)) (node (lf 1482925) (lf 1679561) (lf 68727060930667) (lf 95667175669776)) (node (lf 7315234829) (lf 1712209) (lf 68727597867123) (lf 119861129461846))) (node (node (lf 96216999387271) (lf 133602945163411) (lf 1117012018962432152) (lf 3309861)) (node (lf 50031738707979) (lf 103366643761306) (lf 131407143526567) (lf 3539303)) (node (lf 100617059360903) (lf 5436416071) (lf 1135039063399170220) (lf 138548666662936)) (node (lf 11142112670088899674126) (lf 50033618214931) (lf 1117027414004367540) (lf 2031736)))) (node (node (node (lf 11208351879) (lf 35737416622097) (lf 7852499029) (lf 14020102025498824769596)) (node (lf 12013723795) (lf 1396149973036711958) (lf 999919527894007962) (lf 3473723)) (node (lf 10478164998020038606868) (lf 139100906021045) (lf 136905372803241) (lf 3359091)) (node (lf 15637749897) (lf 129207314768011) (lf 132507191877809) (lf 136351119769646))) (node (node (lf 2885902347) (lf 132504104607919) (lf 119311441748167) (lf 1949918)) (node (lf 47832446984211) (lf 16711606425) (lf 1826911) (lf 3440975)) (node (lf 122056126677134) (lf 4228341807) (lf 131407546245291) (lf 3375485)) (node (lf 129204361715851) (lf 15906611405) (lf 1666395090623021106) (lf 133053390143546))) (node (node (lf 918828892453732493) (lf 32439284424723) (lf 66526426767385) (lf 3482023)) (node (lf 1253401) (lf 32439015923739) (lf 57731273482311) (lf 3490139)) (node (lf 56628003282983) (lf 1630279) (lf 139104396091627) (lf 119856431841296)) (node (lf 15906218155) (lf 12396716465226405969936) (lf 13724918087124272185396) (lf 136353804124246))) (node (node (lf 783705509597364358) (lf 1089971177462849682) (lf 12765570287955625001034) (lf 3359023)) (node (lf 14698127515) (lf 35738222026805) (lf 8781695141208057757862) (lf 3391851)) (node (lf 819750800968704134) (lf 14027399367) (lf 16040943847) (lf 105563585773596)) (node (lf 97318524510351) (lf 133605092925651) (lf 66528306077785) (lf 133056342933606))))) (node (node (node (node (node (lf 1138823) (lf 136355146301546) (lf 1138823) (lf 1138823)) (lf 131403384971407) (lf 133605092909203) (lf 1693423836756508760)) (node (lf 9731956877) (lf 7852236853) (lf 121510733439179) (lf 3522863)) (node (lf 14698111123) (lf 33539064438813) (lf 66528037642343) (lf 3178861)) (node (lf 3288670247) (lf 15638143177) (lf 62129722695761) (lf 131951865233436))) (node (node (lf 7305658333200028598407) (lf 62125695672337) (lf 16443449557) (lf 139104127525053)) (node (lf 7748434236364146507923) (lf 12282290327) (lf 121510733455517) (lf 3408193)) (node (lf 14832345229) (lf 106115557073053) (lf 1925227) (lf 3539315)) (node (lf 58827026554891) (lf 5436448843) (lf 1085498367919587504) (lf 1490998))) (node (node (lf 13624254603) (lf 132503030800529) (lf 999917878962176150) (lf 8658034753)) (node (lf 12282175639) (lf 16711688361) (lf 1827035) (lf 3359063)) (node (lf 1581209) (lf 11806492703664705601584) (lf 131407411765419) (lf 3359103)) (node (lf 1053944578930204810) (lf 6375956551) (lf 134156727894226) (lf 1572928))) (node (node (lf 1140973575) (lf 11289920815357093109778) (lf 119311441666201) (lf 3490065)) (node (lf 1777817) (lf 103916399648939) (lf 1612345298024710182) (lf 3309923)) (node (lf 56628540137479) (lf 127008023060679) (lf 130307900154029) (lf 133050571571216)) (node (lf 15906218125) (lf 131955422724240) (lf 136905641320629) (lf 131956025983066)))) (node (node (node (node (lf 1105927) (lf 136355683172466) (lf 1105927) (lf 1105927)) (lf 1071953480082866318) (lf 1089988771796639890) (lf 16712016089)) (node (lf 1812127763) (lf 1548469) (lf 122610245066907) (lf 3424567)) (node (lf 120409073868947) (lf 68723839311901) (lf 136905372803303) (lf 3375473)) (node (lf 11879653543) (lf 1663051) (lf 13577380161132188991536) (lf 102266258800686))) (node (node (lf 40133852274697) (lf 62126769446929) (lf 48934106587207) (lf 139104060407996)) (node (lf 954862087519273109) (lf 12282405017) (lf 139103053717661) (lf 3547567)) (node (lf 1269903) (lf 139100905906333) (lf 58830516477995) (lf 3375481)) (node (lf 96218878664843) (lf 7315529805) (lf 1990771) (lf 138550679928886))) (node (node (lf 11476885643) (lf 8855234388183685070992) (lf 1777753) (lf 3260675)) (node (lf 14429642899) (lf 1116998272919437480) (lf 194621209362531) (lf 3490135)) (node (lf 160532187676712) (lf 12953559217) (lf 1062978719843958954) (lf 3473791)) (node (lf 7315234859) (lf 1504253957957566478) (lf 1099011914909499570) (lf 133053792796736))) (node (node (lf 9731956875) (lf 133603213615283) (lf 1117012018962530504) (lf 3375389)) (node (lf 50029725442059) (lf 846779546229620890) (lf 131407277777095) (lf 3424615)) (node (lf 127005338443943) (lf 117661167575174) (lf 139104127393965) (lf 105563317338136)) (node (lf 26941189349391) (lf 63228026200147) (lf 139104933028021) (lf 1917034)))) (node (node (node (lf 4764917767) (lf 35737416622125) (lf 5704933397) (lf 68727329366077)) (node (lf 5570256915) (lf 1499191) (lf 999920078253867162) (lf 3359035)) (node (lf 33537051025429) (lf 106115557187757) (lf 136904835915945) (lf 3482023)) (node (lf 15637815465) (lf 7181262859) (lf 132507192107217) (lf 128654538260526))) (node (node (lf 1812062219) (lf 106114751783081) (lf 12617996333166656798742) (lf 778303)) (node (lf 30238247673863) (lf 16711688375) (lf 1135028616763703452) (lf 3342661)) (node (lf 1826959) (lf 4362592311) (lf 1630361895557480490) (lf 3473785)) (node (lf 129204227498123) (lf 13758980237) (lf 1666395641519816786) (lf 126456320278586))) (node (node (lf 15944059559947) (lf 63225610018867) (lf 48934106505241) (lf 3350935)) (node (lf 14429905047) (lf 1116998272785121432) (lf 16242229475) (lf 3391835)) (node (lf 12081004712) (lf 1745097) (lf 62129722712109) (lf 100065222246416)) (node (lf 11879686315) (lf 7583965261) (lf 66528306159701) (lf 1753174))) (node (node (lf 11745239183) (lf 133603213598867) (lf 1117012018828214424) (lf 3326245)) (node (lf 10537361555) (lf 846779546229620890) (lf 131407143297191) (lf 3309929)) (node (lf 127005875364007) (lf 7047028807) (lf 16175194347) (lf 95667980976156)) (node (lf 11142112670088899641358) (lf 63227757748243) (lf 1135041812513849524) (lf 2064508)))) (node (node (node (lf 13355835527) (lf 62126769446959) (lf 14564368595) (lf 14020102025498287898684)) (node (lf 14161207443) (lf 1396149973036613654) (lf 1810525) (lf 3506491)) (node (lf 10478164998020038606860) (lf 103916399599773) (lf 136904835670185) (lf 3391859)) (node (lf 1400875) (lf 119860459298954) (lf 132507057856721) (lf 138550143057966))) (node (node (lf 5033385995) (lf 132503030849681) (lf 119311441748119) (lf 8658067577)) (node (lf 47832446984199) (lf 12953493657) (lf 6376087639) (lf 3457359)) (node (lf 1286297) (lf 4228309039) (lf 130307900334251) (lf 3391869)) (node (lf 129205167022219) (lf 14832738445) (lf 134706483716307) (lf 136351925076026))) (node (node (lf 1171471) (lf 63225878470707) (lf 12691900403601361141784) (lf 3514795)) (node (lf 1261021641035644936) (lf 11584834534455804051498) (lf 56631493189671) (lf 3539291)) (node (lf 56628540153895) (lf 5839069255) (lf 132507057873101) (lf 1179664)) (node (lf 12685025453) (lf 132505178579089) (lf 13724936101522781667380) (lf 138552827412566))) (node (node (lf 1187857) (lf 1089973376486105234) (lf 12765570287955625000986) (lf 3408175)) (node (lf 102814874558611) (lf 35738222026797) (lf 1044962122311188646) (lf 3441003)) (node (lf 1035927981531660455) (lf 14564270279) (lf 16040943791) (lf 119857237147676)) (node (lf 131403519221931) (lf 118211795902611) (lf 13872528070710125199448) (lf 136354877866086))))) (node (node (node (node (node (lf 1204359) (lf 138554169589866) (lf 1204359) (lf 1204359)) (lf 131403384938639) (lf 133605361344659) (lf 136905641238745)) (node (lf 11879456911) (lf 1482931) (lf 121510733439131) (lf 3277107)) (node (lf 12550627467) (lf 68723570860061) (lf 66527500754985) (lf 3244397)) (node (lf 7046766631) (lf 14564270217) (lf 62129722695729) (lf 136349911810076))) (node (node (lf 1122313) (lf 35737416572945) (lf 14564368533) (lf 139104597410012)) (node (lf 15944596496403) (lf 100617327796375) (lf 139103053766861) (lf 3440961)) (node (lf 14832607389) (lf 139101174472877) (lf 59930565173323) (lf 3309941)) (node (lf 58827831861259) (lf 6241755211) (lf 1085498367919390896) (lf 126456051843126))) (node (node (lf 10403045515) (lf 132504104607889) (lf 972895731106496662) (lf 8657969217)) (node (lf 14429659287) (lf 16711688345) (lf 1827031) (lf 3408215)) (node (lf 1581201) (lf 1441222253865320496) (lf 1071986469458690250) (lf 3383707)) (node (lf 1053944579064422538) (lf 6375956495) (lf 134156727894194) (lf 126456722931776))) (node (node (lf 3154255887) (lf 102816619602099) (lf 136903762043033) (lf 3522833)) (node (lf 14563877001) (lf 103916399648923) (lf 131407277777123) (lf 3342691)) (node (lf 10847144907794660253702) (lf 118210990497927) (lf 139104396091597) (lf 136349106503696)) (node (lf 8707709976289488486540) (lf 1728595) (lf 139104664576213) (lf 133055537627226)))) (node (node (node (node (lf 2617368583) (lf 138555109113976) (lf 2617368583) (lf 2617368583)) (lf 1071953480082833550) (lf 1089990970819895442) (lf 136905574121688)) (node (lf 3422740499) (lf 1482901) (lf 120410684874907) (lf 3473719)) (node (lf 120409073868939) (lf 68723570810909) (lf 132506789404873) (lf 3408241)) (node (lf 1384615) (lf 6107537483) (lf 13577380161132188794928) (lf 105564793733166))) (node (node (lf 900812294652502150) (lf 106114751783085) (lf 48934106488855) (lf 1139544861982818492)) (node (lf 1237015) (lf 16711606453) (lf 139103053652125) (lf 3178821)) (node (lf 1826971) (lf 7084401006900703232156) (lf 1630362445917470794) (lf 3408249)) (node (lf 129204361732267) (lf 14027432139) (lf 64329148555347) (lf 105565599039546))) (node (node (lf 13624369291) (lf 8855301943827363070096) (lf 66526426882133) (lf 3285391)) (node (lf 118209782145171) (lf 1116998272919437464) (lf 194621209395299) (lf 3539287)) (node (lf 1417385) (lf 1581233) (lf 1071985919098699946) (lf 3506559)) (node (lf 4094042157) (lf 1504253957957533710) (lf 133605831098546) (lf 136352327729216))) (node (node (lf 96216999387275) (lf 102816619585683) (lf 977398781112287384) (lf 3178789)) (node (lf 50031738724379) (lf 103366643826858) (lf 128108608413863) (lf 3457383)) (node (lf 100616656707719) (lf 126457260597382) (lf 1080994218401956012) (lf 1245208)) (node (lf 26941189316623) (lf 63227623530515) (lf 139104664330421) (lf 1966192)))) (node (node (node (lf 11208302727) (lf 35737416622121) (lf 6241853525) (lf 14020102025498824900700)) (node (lf 14161191059) (lf 30239992635415) (lf 999920078253801626) (lf 3391803)) (node (lf 33537051025421) (lf 139101174472891) (lf 128108608430249) (lf 3506545)) (node (lf 1384585) (lf 129207314784459) (lf 132507192107185) (lf 131953073193006))) (node (node (lf 2885804043) (lf 97318524493969) (lf 12617996332616565440534) (lf 210015311609918)) (node (lf 47830433718279) (lf 12282306713) (lf 1135028616763637916) (lf 3359055)) (node (lf 14966546583) (lf 4362592303) (lf 131407546245347) (lf 3539321)) (node (lf 102816082649227) (lf 14832771277) (lf 1666395641519816754) (lf 128655343566906))) (node (node (lf 24740957921293) (lf 63225878454323) (lf 66526426882073) (lf 3416479)) (node (lf 118209782145159) (lf 1531963) (lf 16242262243) (lf 3440987)) (node (lf 1368103) (lf 1745101) (lf 68727060930637) (lf 102264245534736)) (node (lf 12684992683) (lf 7583965257) (lf 66528306159669) (lf 126458199326806))) (node (node (lf 11745222795) (lf 837769598330101906) (lf 1794139) (lf 3162407)) (node (lf 10537361547) (lf 102816283967642) (lf 1071984270166999238) (lf 3342697)) (node (lf 127005338427527) (lf 5973352521) (lf 16175194343) (lf 100066027552796)) (node (lf 11142112669538808283150) (lf 63228026183699) (lf 1135043461982617780) (lf 128658296356966)))) (node (node (node (lf 11208417415) (lf 62125695688721) (lf 14832804051) (lf 139104664527069)) (node (lf 12013756563) (lf 11437260579116744491030) (lf 68725718605853) (lf 3522875)) (node (lf 10537361549) (lf 139100906021037) (lf 1080992019110232232) (lf 3424627)) (node (lf 58827026571307) (lf 128656552321162) (lf 132507057856689) (lf 102266795671606))) (node (node (lf 9597722763) (lf 132504104607917) (lf 122609976631447) (lf 8658067569)) (node (lf 10268893331) (lf 16711688373) (lf 778331) (lf 3490127)) (node (lf 1286289) (lf 1581121) (lf 130307900137643) (lf 3416479)) (node (lf 837765199746654346) (lf 15906480269) (lf 134706483716275) (lf 138550948364346))) (node (node (lf 25839664226315) (lf 63225610002451) (lf 136903762043093) (lf 3547567)) (node (lf 1261056275853262868) (lf 11584834534455804051482) (lf 1612345848116297798) (lf 3318163)) (node (lf 30239724199943) (lf 6912925767) (lf 132507057873069) (lf 126453501706256)) (node (lf 11879686285) (lf 132505178546321) (lf 13724936103172250435636) (lf 1785946))) (node (node (lf 44533509398543) (lf 1482805) (lf 12765570287955624935450) (lf 3440943)) (node (lf 102814874558603) (lf 35738222026781) (lf 1071984270166769830) (lf 3457387)) (node (lf 1035923583082487942) (lf 15638012103) (lf 16040911023) (lf 1277980)) (node (lf 97318524477583) (lf 133605361361107) (lf 1693423836756607080) (lf 138553901154406))))) (node (node (node (node (node (lf 1204363) (lf 136355548954736) (lf 1204363) (lf 1204363)) (lf 792729753094504590) (lf 1089990970954121427) (lf 16712114409)) (node (lf 14026940559) (lf 12685058227) (lf 121510733373595) (lf 3359031)) (node (lf 14698111115) (lf 68723839311925) (lf 66528037642281) (lf 3342701)) (node (lf 7046832169) (lf 15638012041) (lf 62129722499121) (lf 138548935098396))) (node (node (lf 13745036271623) (lf 62126769446953) (lf 16443482325) (lf 139104597409980)) (node (lf 29139004497941) (lf 100617260679318) (lf 121510733389981) (lf 3473729)) (node (lf 8117414155484147122316) (lf 139101174472861) (lf 59930565173291) (lf 3342709)) (node (lf 10994520702001000833034) (lf 7315497035) (lf 1085498367650955440) (lf 128655075131446))) (node (node (lf 11476787339) (lf 7084346957107568115856) (lf 999917878962077846) (lf 3162371)) (node (lf 100615582834823) (lf 16711491737) (lf 1859683) (lf 3424599)) (node (lf 12953297049) (lf 1441222253865304112) (lf 1071986469458690218) (lf 3408255)) (node (lf 1417261) (lf 6375923727) (lf 134156727763122) (lf 128655746220096))) (node (node (lf 3154239499) (lf 133602945179827) (lf 136903762026649) (lf 3473689)) (node (lf 1269787) (lf 103916399583387) (lf 128108608643271) (lf 3359079)) (node (lf 100617059377319) (lf 127008023044231) (lf 139104396091565) (lf 95667712540696)) (node (lf 1433647) (lf 50033618231379) (lf 139104664576181) (lf 138553095848026)))) (node (node (node (lf 4764852231) (lf 1071952929991475342) (lf 1744981) (lf 2072701)) (node (lf 5570224147) (lf 2007221) (lf 999920078253867210) (lf 3506487)) (node (lf 8043618171440365453450) (lf 68723570745373) (lf 132506789404841) (lf 3441009)) (node (lf 15637749927) (lf 7181393995) (lf 13577380161131920359472) (lf 117659421818926))) (node (node (lf 900812294652559497) (lf 97318524526737) (lf 12617996333166656897094) (lf 1056863)) (node (lf 30238247673875) (lf 12953510057) (lf 1135028616763703500) (lf 3227973)) (node (lf 1237135) (lf 9298023808193998979228) (lf 1630362445917470762) (lf 3424633)) (node (lf 102815948431499) (lf 14832738507) (lf 64329148424243) (lf 119859250413626))) (node (node (lf 13624500363) (lf 1466419) (lf 48934106603545) (lf 3293443)) (node (lf 12282159239) (lf 1116992775226982552) (lf 133606435250403) (lf 3178841)) (node (lf 1482921) (lf 178126521466952) (lf 1941613) (lf 3539327)) (node (lf 7315267629) (lf 1504253957554880526) (lf 2007157) (lf 138551351017536))) (node (node (lf 9731956871) (lf 133603213631667) (lf 1117012018962530456) (lf 3260709)) (node (lf 50031738707987) (lf 103366643826842) (lf 131407143526599) (lf 3506535)) (node (lf 127005875314855) (lf 1646665) (lf 1135037413930401964) (lf 131951596797976)) (node (lf 11142112670088899674150) (lf 63228026216531) (lf 1135043461982863540) (lf 1982578)))) (node (node (node (lf 10134610055) (lf 26941189333009) (lf 7852466261) (lf 14020102025498824900668)) (node (lf 10403111059) (lf 1396149973036711974) (lf 990912328639266970) (lf 3440955)) (node (lf 51131384569869) (lf 103916399665309) (lf 136905372803273) (lf 3539313)) (node (lf 1908905) (lf 120410282221707) (lf 132507192074417) (lf 133052584837166))) (node (node (lf 5033287691) (lf 132503030849705) (lf 122610110882003) (lf 1958111)) (node (lf 47832447000599) (lf 16711606441) (lf 1135028616360984732) (lf 3408207)) (node (lf 14966546575) (lf 4228341815) (lf 131407546245323) (lf 3187075)) (node (lf 129205167055019) (lf 15906513101) (lf 1666395641519685682) (lf 131953878499386))) (node (node (lf 918820095555379338) (lf 63225475784723) (lf 66526426865689) (lf 3449251)) (node (lf 7896026202252887867526) (lf 33539064487979) (lf 1892455) (lf 3473755)) (node (lf 30239724216359) (lf 14228750536) (lf 13429788193594314162220) (lf 105562780467216)) (node (lf 11611234445) (lf 7583965201) (lf 68727597867061) (lf 128657222615126))) (node (node (lf 11745222791) (lf 1089973376620331187) (lf 50033349713947) (lf 3309867)) (node (lf 12550643867) (lf 1548349) (lf 1071984270166999206) (lf 3359083)) (node (lf 127005875298439) (lf 7047159881) (lf 16175194287) (lf 102265050841116)) (node (lf 97318524510375) (lf 120410953392339) (lf 2039929) (lf 131956831289446)))) (node (node (node (lf 13355901063) (lf 35737416605713) (lf 16443416787) (lf 139104664527037)) (node (lf 14161240211) (lf 12282388647) (lf 68725718491165) (lf 3350935)) (node (lf 14832345243) (lf 139100906021021) (lf 1117020816129196200) (lf 3473779)) (node (lf 32438747488267) (lf 128657491845258) (lf 132506789224625) (lf 105565330604086))) (node (node (lf 10403029131) (lf 132503030833297) (lf 118211661586583) (lf 8658067521)) (node (lf 100615582834835) (lf 16711590041) (lf 778327) (lf 3539279)) (node (lf 1581213) (lf 11806492703664705601584) (lf 131407411962059) (lf 3473789)) (node (lf 1053944579064430763) (lf 8707854109071898132620) (lf 134706483585203) (lf 117660629778496))) (node (node (lf 1140973579) (lf 63225878437907) (lf 119311441764505) (lf 3383707)) (node (lf 1261056275853262856) (lf 11584834534455803985946) (lf 1612345848116297766) (lf 3514795)) (node (lf 56628540203047) (lf 5839052807) (lf 139104127639757) (lf 128652524994576)) (node (lf 15906250925) (lf 131955422757064) (lf 139104933028083) (lf 126458467762266))) (node (node (lf 10035389090457605750796) (lf 4094074931) (lf 12765570287405265141786) (lf 3457327)) (node (lf 120409073885339) (lf 68723839311931) (lf 1071983720075411622) (lf 3506539)) (node (lf 1035927981128999046) (lf 14564335817) (lf 1080995317913796782) (lf 126454307012636)) (node (lf 96218744414351) (lf 133605361377491) (lf 1693423836756607064) (lf 131957099724906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e42407c3ff0881 0x1e32408c75b043a 0x1d5a409c21d0456 0x1d4640987510436) (w 0x1b9a409c37f06ad 0x1cc433e46e78e8a 0x1fc240bc6eb102b 0x1a8240cc7e90a06)) (q (w 0x1974354481b8e8a 0x2076398872e8d53 0x1cc4387481f8d4a 0xdfc239472f8e5e) (w 0x208e26784f49043 0x19e2231c46306ad 0xccc3c448258e8a 0x140c2fd4789866a))) (q (q (w 0x197c3a18634904f 0x20ae3a2872a9053 0x1caa416c7450e85 0x1d14349482f8dce) (w 0x20c632c86ec8d27 0x634153483389c6 0x20b6416872a906b 0x206c33c48378c6a)) (q (w 0x20ae41586868cf3 0x1d0c41cc7450e15 0xefe1df83569077 0x83a331c6df0cc5) (w 0x57c0f7483d836e 0x2106412870a907f 0x18d2421c21b0689 0x19743a748458e9a)))) (q (q (q (w 0xce43c648478c6a 0xcc4199879c9093 0x21360d081f09097 0x1e2e19a83310f15) (w 0x4e2427c2730011 0xbfc19f485181a6 0x215614785f490a7 0x215e1bc837f088d)) (q (w 0x2166301872f0b15 0x82c42dc0490a91 0x18e4279844690bb 0x2186142827490bf) (w 0x218e0ea81d90c4d 0x1682432c6930d41 0x177c2e348678ab2 0x21ae2ac854490d3))) (q (q (w 0x1832436c2bb02a5 0x197c39c486f8a2e 0x21c619883428cbf 0x1af2439c7130d75) (w 0x21d634086bd8dbe 0x1b4243bc6570d15 0x196c34d46d18e8a 0x21ee39e869490f3)) (q (w 0x1fca43cc8790db1 0x1b4439c487d8c7e 0xd3c32986b290ff 0x1d2431a48818ce6) (w 0x211e42386908e93 0x118a436c2c110d9 0x5cc104445f88be 0x220e32c867e88c7))))) (q (q (q (q (w 0x22442c4bf0fa5 0x1a1a443c103020e 0x222635086878e8a 0x1b1a32dc65b0d1d) (w 0x1d1436146c78e62 0x1d2a445c72b0d87 0x19fe31a867f0e26 0x1974341488d83e6)) (q (w 0x223e36386b88d07 0xd5a448c173054d 0x1cf439d4893894a 0x225e1168152912b) (w 0x19bc131864d0d09 0x52c329867284c7 0x24022820e8c9b 0xbc4176809d053e))) (q (q (w 0x8cc44b46538352 0x19ce18a82ee8cdf 0x4e244bc04705e9 0x6d400448998212) (w 0x2244ec7911137 0x2286082889f8202 0x414451c0750271 0x1e3619d878c914b)) (q (w 0x1e8a453c1b70a91 0x1a22454c7c30666 0x177c2e248ab90f6 0x22be2678546915b) (w 0x1b4a458c7450d69 0x22ce36286d38e7a 0x22d631f863b0f99 0x1f3245bc5df0c19)))) (q (q (q (w 0x1fc245cc6410c8a 0x19043f848bb8c76 0x1f0c32187f0917b 0x5ac28784fc917f) (w 0x230e41886c89183 0x1ae2345c8150d15 0x15f427e48158e62 0x5cc10748c582e6)) (q (w 0x1fe41f787de918f 0xbfc17e87869193 0xd0c40d87428f0f 0x206e18587438c6a) (w 0x232e3e083ef0f95 0x1e6e3b9830b0f35 0x23363c0830b1009 0x1faa467c50309c1))) (q (q (w 0x6d410548d18992 0x23561fd844291a7 0x16942d183810a3d 0x59c119820c91af) (w 0x1d3636f874c91b3 0xbb245ec8bd0fd9 0x169a46dc31104ca 0x1c4246ec37f0706)) (q (w 0x12743ee48df8cb2 0x1522470c77d0fe6 0x17fa471c1d503c2 0x1d1437b48e58ba2) (w 0x1624397860291cf 0x53c166472f9032 0x54416742cd85a2 0x8641a242d1829a)))))) (q (q (q (q (q (w 0xe2c1f2849891d3 0x23b6398871c91d7 0x12f43ee48ef8d2e 0x1bde41c86f691e3) (w 0x15ba3a2c7450e31 0x23ce2d385a3076e 0x54416548f5832e 0x197439148f7829a)) (q (w 0x91e0c8824691f3 0x1f7a0bdc18d02f5 0x1a2247dc7a102be 0x1c6247ec71b0e7a) (w 0x1cac301465f8cbe 0x163437b85308e33 0x23fe06580088def 0x2406142828b05dd))) (q (q (w 0x1854396c8950e59 0xd0443282dc9207 0x241e3458296920b 0x96c0d0890983ea) (w 0x1cdc323490b8c66 0x52c000866d121b 0x24460ce81a3121f 0x1c6a489c5d30bfd)) (q (w 0x20ac14b49158e7a 0x24663a2872a922f 0x6840fa491b8b6a 0x1c6c39e86e8923b) (w 0x7c433c83428e37 0x192432380008cf3 0x192644a870c8c8f 0x180a48fc5d10b6d)))) (q (q (q (w 0x70a415c29b1056 0x1cf433d492183a6 0x12da492c6951247 0x219416f4927824a) (w 0x18bc17f89298682 0x424249492b8c66 0x24be0af829a925b 0x1a72498c15f03e9)) (q (w 0x57c271465d8cba 0x24ce32c868c8d3b 0x24d612d82f50f61 0x1342a64937849e) (w 0x50c3b649398096 0x24f647e85b69277 0x1242a6493f852e 0x140c3014941808e))) (q (q (w 0x25162ac85469287 0x1a9a35ac8390d69 0x173c31246598cb2 0x18bc17e89049073) (w 0x8ac3f649058c66 0x196632c8710928f 0x1c462e782f70c51 0x18924a4c8ab052d)) (q (w 0x1284449494b8ab2 0x24c24a6c48f1127 0x108c2f849318c66 0xd044448298929f) (w 0x242e0af890a9113 0x20e62d9854f1071 0x124a4a8c48505e1 0x1c4c37e49538216))))) (q (q (q (q (w 0x255e299869912ab 0x256631582910c49 0x256e0ea81db0415 0x1bb24aec18b0415) (w 0x138c14b86ed9266 0xa442f849338c66 0xb724afc62b0c4a 0x684298496184b6)) (q (w 0x259639e86f892c7 0x1cc437d49678d12 0x16cc296871d8e3a 0x25ae32e82da92d3) (w 0x7c24b6c50d0b41 0x248c37c48419082 0x25be0af82969247 0x1db24b8c4270c55))) (q (q (w 0xc543144973816e 0x1e5410c876092eb 0x25de0f3821b0f2b 0x250a3cac7510f29) (w 0x55414d49438c5e 0x25ee2a8861a92f3 0x2aa4bec5010c19 0x1096051828d084a)) (q (w 0x1bac29983c309c5 0x19f432a86570df2 0x13240d081f50cf6 0xffc24c43c38c66) (w 0x195e2a8858c8cab 0x1de237cc7310dd5 0x842244731860a 0x10841ab497f803a)))) (q (q (q (w 0xed442b84431303 0x1a4447c85b89307 0x110a47cc29d0992 0xebc249498586f6) (w 0x26260818138930f 0x147a4c5c1510499 0x26362d085a50326 0xb4a345c68b03dd)) (q (w 0x24642db498f829a 0x264e2e889918bfe 0x17ca4cac41d06ad 0x18e24cbc60d051e) (w 0x11542ff49998972 0x1f1426487c69337 0x20e641c852c933b 0x267e27086ed0535))) (q (q (w 0xb224d0c5cf0c19 0x65c28e49a3850a 0x6e410749a58c1a 0x26a61cc8498934f) (w 0x7c24d5c9550a61 0x5f24d6c6991106 0x26be153817d831a 0xd3c000890d0d59)) (q (w 0x15f42bd84d08d5b 0x94412c890e921b 0x188414885f49363 0x26d626385c49367) (w 0xbd24dbc26f054d 0xc4c17849b984de 0x2206440814a9377 0x18924dec4230c49))))))) (q (q (q (q (q (q (w 0x1a2c14e49bf8bbe 0x27061bd836a8d17 0x12ce25983550969 0x12d625283950929) (w 0x18324e1c4270b85 0x183228dc51b08c2 0x261422449c5832e 0x98e131814a930b)) (q (w 0x271e1da83bb0111 0x22457c579115d 0x12624e4c0cd01aa 0x9bc2e64987930e) (w 0x18d441685fe9397 0x1d1a4e6c5d1105b 0x18d423c89cf8da6 0xe341c886ac93a3))) (q (q (w 0xe041bc84fc871b 0x123c026839c93a7 0x7840a949d58926 0xd024ecc28b13af) (w 0x17c24edc63f0616 0x15ba4eec2890b7e 0x42417749df8772 0x278e12085a293c3)) (q (w 0x169a4f2c5510a59 0x1c4c36b49e78a16 0x1bf629984790dfa 0x27a6144829105d9) (w 0x27ae1ab83f70735 0x1c824aec95d041d 0x27b636c85b30dbe 0x17124f7c55f0a89)))) (q (q (q (w 0x93c2e349f184de 0x211e423829893e7 0xa6432dc65b0d95 0x1d2e3a5863493eb) (w 0x1aee1e786bb0e26 0x54a389c5cf13e5 0x143c27b49f38586 0x1d3436549f782de)) (q (w 0x1d1c31a474d8c6a 0x27ee0ec81bc93f3 0x18d439d873d0e8d 0xd3a3a3c6150e77) (w 0x20bc30146b38d66 0x18324fec50309ba 0x1b7c36549ff8b36 0x28060dd884e8d97))) (q (q (w 0x18d4170865d0e9d 0x28161b684409407 0x211a348c6ab0d21 0x7c2214a07816e) (w 0xc1416e4a098882 0x28165048a049417 0x20dc4134a0d8896 0x28461ae842e941f)) (q (w 0x18e241dc83b0c69 0x140c26e4a138ae6 0x13fc00f82a6942b 0x28660c684f6942f) (w 0x5bc27b4a1b8a26 0x178c13385c482df 0x287e2bc8638943b 0xdaa357c6af069d))))) (q (q (q (q (w 0x13d4510c4f70042 0x1a5439e89f89447 0x183239ec2df0d2b 0xe2c2a44a258a16) (w 0x131c26e4a278336 0xd3e358834e9453 0x170c2e682890be9 0x138c0c285088d63)) (q (w 0x130c31c4a2b89ba 0x28be22e8a04945b 0x123a36cc6df0db1 0x43424c4a318842) (w 0x28d62b9898c9467 0x151c2a2804f0735 0x1a5634a82dc946f 0x11ea375c8150dd5))) (q (q (w 0x3b440ac635139e 0x28e61ae83c8939f 0x4e251dc50b0b41 0xd641e64a3d80f2) (w 0x19562608654947f 0x26ca3cac33d0f29 0x19143f649b3884e 0x209e32088269483)) (q (w 0x214a4d3c075134d 0xccc14b48538662 0x206e31f881a9487 0x2327c64f0001) (w 0x192c00046518ca2 0x192e336814a8003 0x18d20a5c6710295 0x1b7c33446358e9e)))) (q (q (q (w 0x199635586648cd3 0x19d2336c7370dc1 0x1ca435746718e6e 0x638480008ceb) (w 0xd3a327c6dd0c9d 0x1a7c328434f8dba 0x1a7e20f89dc8ca3 0x214a355c57b134d)) (q (w 0x11341a746af8c7e 0xe3c51c46dd88a2 0x1b8636986b68dbf 0x2182384c0ed1415) (w 0x6c1b647298542 0x1d3e05085c48e6f 0x10224d3c019054d 0x11fa3a7c5c30e9e))) (q (q (w 0xbf41a049dd871e 0x28e636989f89417 0x16924e8c38f13a1 0x12c0e04a458772) (w 0x1404d89ae948f 0x292e0ea81c09493 0x27c526c2f505de 0x20a43504a4f800e)) (q (w 0x294e41d858c94a3 0x222e2ff888b0861 0x263252ac88f079d 0x10744e14a578aca) (w 0x171420f85cc9387 0x296e2ba863894b3 0x16842d381df0add 0x18a40f0856c94bb)))))) (q (q (q (q (q (w 0x2986184864c94bf 0x3b430d887f08f9 0x2892531c305093a 0x3240044a658bc2) (w 0x1622534c0cf14cf 0x26c2044a6b9076 0x29be02381c094db 0x29c62c686490c2d)) (q (w 0x180a539ca510689 0x171a40fc345103e 0x29de1278a7587ca 0x163253cc15509f9) (w 0x34c2234a7b87ae 0x26d612789b494fb 0x18aa53fc9650a59 0x15445294a81862a))) (q (q (w 0x2a0e201844894a7 0x1ae2542c3670891 0x11e2543c5b311da 0x2dc4454a898dc2) (w 0x29fe53f86b69117 0x137423c86d90ddd 0x276a545c38f06ba 0xaf44f94a8d94a2)) (q (w 0x2a463548346951f 0x16bc23d47418e82 0xf22384c6190e12 0x15c2549c5890d6a) (w 0x640044a9583b2 0x2a661ad838c952f 0x1bd2379c34f0de5 0x24542d94a9b8ca2)))) (q (q (q (w 0x29f61ac8a7c953b 0x10bc29689550d91 0xfbc1c7835d0992 0x2a860848494953f) (w 0x189252fca5f0c49 0x142c5114aa38bd2 0x2a9e1f28442954b 0x110a554c55d0b45)) (q (w 0x3b43844aab8546 0xd7426e4709893a 0x29260508a48955b 0x2abe073824f05dd) (w 0x11224f6c9ed08f1 0xebc2a24ab18036 0x2ad626286389567 0x3142214ab78aea))) (q (q (w 0x12b41ab4ab9898a 0x19343834abb8956 0x26f621089bc957b 0x110230ac5510c29) (w 0x103255fc35907ca 0x2b0622384410136 0xd8c2ba850d09e9 0x2b161b184f49587)) (q (w 0x1682563c0c5088d 0x168a564c37d06f2 0x208a565c5a50702 0x133c2a248238af2) (w 0x21c2567c579159b 0xfe42e14ad194a2 0x179c2e24ad38bca 0xea41d283c895ab))))) (q (q (q (q (w 0xea62618a5a874b 0x125256bc3b10739 0xe542a24ad98986 0x130431c455b8ab6) (w 0x219e2b9886695b7 0x111a542c0d51509 0xd8c2204add86b2 0x18562e8861495bf)) (q (w 0x2b8608683990929 0x13da571c5cf0b89 0x702572c4ff06fa 0xbc2573c2f5063a) (w 0xebc51b4ae9862a 0x111a566c4cf159a 0xa1c13c4aeb86ce 0x2bbe17a8aed85e2))) (q (q (w 0x219a578cac90881 0xa62579c37f0706 0x213c17a4af5849e 0x15645798af095ef) (w 0x3f41784af18ae6 0x102a57cc1bb01fb 0x2b4257dc495013e 0x2845274ad185fe)) (q (w 0x15c257ec40b149f 0x2bfe2a685450362 0x2c0618981b105e1 0x15561e985550b11) (w 0x2c0e1a983791581 0x2c161a983631581 0x27c583c39d0929 0x2c264ea840b000e)))) (q (q (q (w 0x54a571c4c715c5 0x1c441a04b0b863a 0x19343934711905a 0x129c2518356961b) (w 0x2c3e2618a1e8947 0x15142a683b91529 0x2c461b28446952b 0x1892589c02102f1)) (q (w 0xe2c41c4b158aca 0x20e6249849507ca 0x2c4e27b8b1309e9 0x2c5e153828504f5) (w 0x28fa58cc0cf02ee 0x28fe09c844700b6 0xd5a58dc51706ad 0x2b1258ec46108ba))) (q (q (w 0xdec5114ac58a22 0x119c1ab4b1f89ea 0xed4409446788d2 0x145c4cb48138842) (w 0x2bec2474b2186a6 0x2c8e145815295f7 0x2c4c1fb84c11555 0x286c4cb8a2309ee)) (q (w 0x2aae2ba850b1642 0x5e2592c2ff0681 0x13ec00e818d0546 0xe544f74b27888e) (w 0x158418e862a93df 0x17ac18c86289653 0xbc404e82789657 0x15e42694b2d85da)))))))) (q (q (q (q (q (q (q (w 0x1d2447685b2965f 0x2cce13682a69663 0x2cd618b826505dd 0x287a2f9c2910be5) (w 0x6442d14b37898a 0x15642b98b398a32 0x2cf613680089677 0x284259fc2fb0c95)) (q (w 0x1d363a68a1187de 0xbb25a0c6090b89 0x26fa5a1c26f0362 0x8fc2d44b459126) (w 0x18e25a4c569168f 0x7843144b4b8afe 0xee41d8848e969b 0x2d4625289be969f))) (q (q (w 0xffc2608b4f1639 0x2d561da835696a7 0x171a5abc26f05dd 0x2d425acc5e304d6) (w 0xd025a8cb1d16a6 0xc7c2584b53860e 0x2d6e2ef89bf0c4e 0x26fa5aec5670c4d)) (q (w 0x224c5afc3570aca 0x131c2a54b6187fa 0x133c2bc8ac496c7 0x1c261828708958b) (w 0xd5a5b2c5610c4d 0x1862551c8931546 0xc840a94b678ba2 0xd4c2584b69864a)))) (q (q (q (w 0x884113864c96d7 0x14140ad84de96db 0x2dbe00c81788a0b 0x13f25b8c3af1301) (w 0x2c342ec4b738a02 0x100c06684428bb3 0x2dd62f085c2961b 0x42c24c4b7787f2)) (q (w 0x100c2214b79880a 0x2bcc4de835696f7 0x6442d34af38ab2 0x2dfe143827496fb) (w 0xbd25c0c50f13c5 0xebc4ca4b8384e6 0x9863428260932b 0x257a342c41b0819))) (q (q (w 0x15b25c2c3550aca 0xfbc2184b8786aa 0x117e22f8ac69713 0xbba563c3ef085d) (w 0xfbc4454b8b909e 0x22cc21a488b8ba2 0x21e416f48b388f2 0x2e3e05b829a971b)) (q (w 0x2e4631288130c19 0x2a261c78a890dbd 0x189a5c9c61d0c19 0x1af437f4b958bce) (w 0x2a7654e86c4972f 0x16825ccc0d30591 0x189a5cdc3570772 0x5141254b9d83be))))) (q (q (q (q (w 0x29c63188a708497 0x92e0a781510495 0x225cfc0ed08f5 0x134200ec01d0136) (w 0x2e860db820d02ea 0x1d4a5d1c0d10271 0x6d41784ba5827a 0x2ea60f38078974f)) (q (w 0x15325d5c1b705e9 0xc1430d4bad899e 0x2ec61c7847c975f 0x195a5d9c1bb05e9) (w 0x85432546598cb2 0x8540a54bb58426 0xa1c17a4bb78426 0xbc25ddc2f11773))) (q (q (w 0x10242e34bbd81fe 0x108c20d85c2977f 0x2f0e18f82f09783 0x13d25e2c0710419) (w 0x8ec1054bc7898e 0x2f2e0db82f09793 0x8325e6c4cf1781 0x82a2cfc4e90b3e)) (q (w 0x106c2044bcf8462 0x2f4e143862897a3 0x24861068921041d 0x13da5eac23b0419) (w 0x106c5364bd782d6 0x2f661c7853294db 0x28425edc6c30e31 0xbb252ac35d14aa)))) (q (q (q (w 0xec41cd4bdd84d6 0x11c25efc54d0a8e 0xbba237c46f06a6 0x140c40f447184e6) (w 0x20bc270481f8436 0x63c0bf482f8c06 0x9ac2f185c497c3 0x2f960b5820897c7)) (q (w 0x2f9e178809d05d9 0x26325f4c1db0b49 0x6540174beb8772 0x224c24940e581ca) (w 0x259448a883897db 0x1c6c2d948398972 0x2fbe14482788e37 0xa6a5f8c54f0b19))) (q (q (w 0x18342e785b311fa 0x110400e844691fb 0x14040aa882a97e7 0x124a5fac4f509fe) (w 0x2742218bf78842 0x1bb42714bf98132 0x235a5fdc29b0ddb 0x7c25fec14d0462)) (q (w 0x6844204bff8d06 0x27943f948418cae 0x300e1d683e09803 0x2fde4c38bf706ad) (w 0x1fca4c4c0cb1311 0x128c449877d060a 0x12e424a8c0591e2 0x18bc4444c0791e2)))))) (q (q (q (q (q (w 0xa1c19748898c66 0x2222605c1db1813 0x3440044c0d85fa 0x304604c8008981f) (w 0x126424a841d16a9 0x170c144827496ab 0xd340a44c138b9a 0xdec1b64c158572)) (q (w 0x30662248443182f 0x4bc0048c1b8802 0x15f425c807500ee 0x5fa60ec88511e2) (w 0x24d43f74c1f831a 0x24d614c824f0b9a 0x1f0c1a286a10d0e 0x307c1038211069a))) (q (q (w 0x18bc21f8499009e 0x2b42be890d0c66 0x41c09c80d30f46 0x12e447889890012) (w 0x307e4cc8885183a 0x16e448a86890531 0x2b431989371843 0x12e409c80d30f46)) (q (w 0x1fac2648885183a 0x26642be87e90af6 0x1ec412d8c20926f 0xf942648937036a) (w 0x18cc40784410fde 0x15ec3f5857d0fd2 0x4e406987a3015a 0x23c44c48009020e)))) (q (q (q (w 0x26644428c1d0972 0x1a4449a4937983e 0x2c743f889430e6a 0x10ec24c8987009e) (w 0x34c3d189370896 0x240838139015a 0x15f43f4890d0c66 0x30744c485770fda)) (q (w 0x12e44cc888511e2 0x24de1ff85cc926b 0x93c12d8c1f8fde 0x170c14485cc9843) (w 0xd341034c2387fe 0x1f0c319829702aa 0x1df44868c21120a 0x4243d880e701f2))) (q (q (w 0x221449a80d10272 0x26644788c1d0972 0x18a41b28892984b 0x16d41f285cf0892) (w 0x1732613c4c90b72 0x30a61ff8c2304ea 0x25542c683c113c9 0x154416e869911be)) (q (w 0xf06319862f060a 0x76c1a585eb0659 0x2d3c4af86250c56 0x2534449839d06aa) (w 0xd9410883c10fe6 0x1fb44bf8449040e 0x1df407380030aee 0x13243d88c2101f2))))) (q (q (q (q (w 0x4241498c290fde 0x262449a80d10272 0x23c444284b9183a 0x1fa42bd87eb121a) (w 0x30921e0c9990afa 0xf942dc87230d22 0x30a43f784c90782 0x1fa448682931842)) (q (w 0x26242bd87eb0afa 0x34409c81090f62 0x307425c8885126a 0x1f0a1e0c99911e2) (w 0x81c127834d120a 0xf043d18171054e 0x1df408487b101ce 0x24d4068813901f2))) (q (q (w 0x23c460e84b9110a 0x38c23943c19332 0x108c3048365129b 0xffc2e184490886) (w 0x34425c82a704f6 0x309c2a887f2969f 0x1a5c4aa88ed0a5e 0x1fbc17084c90d32)) (q (w 0x2d3c3d18c291842 0x8040e1815103aa 0x4243d883c10336 0xc068813901ce) (w 0x1fac60e8989126a 0x23c444287e90fda 0x24342be85770af6 0xf0631984b91332)))) (q (q (q (w 0x23c249ac1b515dd 0x19644294c1d910e 0x23943f846598456 0xa145a748538c5e) (w 0x8e40a448e5854e 0x1324376829c984b 0x309e0d087ea8ddb 0x1ec2615c2fd10e1)) (q (w 0x131c2994c2d984e 0x2edc0cf864e985f 0x1aa432e833f05be 0x24cc378825904a2) (w 0x57c319862f09c6 0x24ce4a482dc867f 0x57c19f84c71842 0x11241ac83670fd2))) (q (q (w 0xf043c886330972 0xcfe00587a3110a 0x93c12d82a70f45 0xbd418882789293) (w 0xf5c5f84c2185e2 0x15cc26987ed0a96 0xb6a5f8c62f0af2 0x30c60f88925924a)) (q (w 0x30ce15382a904f5 0x1fa4408815f03e5 0x18cc2b985790fda 0x151261ac3c10f22) (w 0x13f24fdc54d13f6 0x134c1ab8c378706 0x12542a4854d0772 0x30ee1b183569873))))))) (q (q (q (q (q (q (w 0x1f0a61ec17d162d 0x1e44408821b028a 0x5644874c3f8782 0xee4258416182c2) (w 0xb94620c6290c4e 0x96c2db4c438b8a 0xe2c2a78548988b 0x312648a85b6988f)) (q (w 0xa5a625c68303dd 0x13244ab4c4d84b6 0x313e42b8b5492af 0x31461c1837d088d) (w 0x96c3f783ff067d 0xd0c350869305ba 0x39c319862f05fa 0x1df408487b1183a))) (q (q (w 0xcfe14988f101f2 0x13f41c18199005d 0x30d41b38aeb0046 0x5540af87eb0fd2) (w 0x12e40f881f30342 0x1e443ad80650c66 0xd9c3f44c358782 0x1e440aa815f0046)) (q (w 0x12342244c538782 0x31562bc83670a92 0x2fc624683ff17e1 0x2c74271839516c5) (w 0x2fc4224844306b2 0x31543f488190c72 0x12e40cd81a10fd6 0x1ec460e83c10f22)))) (q (q (q (w 0x153c2c788f10212 0x5143ad83d70b1a 0xb825b1cc3f0c5e 0x6246298b631362) (w 0x16340e88053004a 0x1c2c03f80810b1e 0x209443d86f90cc6 0x30d433d867d0d02)) (q (w 0x5143ad806507ae 0x30fc19f87c30286 0xf043c886330c5e 0x1ec460e800b01ce) (w 0x4e407c877d0212 0x1fba012c8f10972 0x57c1e181899852 0x15d43f587e909a2))) (q (q (w 0xf043c888f10ae6 0x19431c82930f62 0x4241e087910972 0xbf449441d191e2) (w 0x7443ad81450f86 0x1ec407386330c5e 0x23c407c877d0212 0x68450987ea83a3)) (q (w 0x943f681d1067f 0x4243d883c10f22 0x9647884b90272 0xf043c884b9067d) (w 0x74647881090f62 0x138c29989650dd1 0xf0c26483c7078a 0x5544bf83ff0fde))))) (q (q (q (q (w 0xf043c888f10972 0x1fac26888e5067f 0x296c31c87e90ae6 0x307408487b103a2) (w 0x28c20e8c4b911e2 0xacc31c84730a7e 0xd9407184d10f86 0x110c5428b4f120a)) (q (w 0xffc133824f0892 0xf0e25c8b17054e 0xab43e1881f0fe1 0x1e44319862f0552) (w 0x1940f943c58782 0x1cd43ad8683078f 0x1fc41698943028a 0x30fc1e087910c66))) (q (q (w 0x1fcc0cd892a8a7f 0x1f0c2b186250a96 0x14fc1598b1d0c12 0x1fb407183c502a6) (w 0x112c3f4816d02aa 0xffc269802117e6 0xf0c0bb84b912fe 0xcfa0b6c8f10f62)) (q (w 0x12140b687eb0342 0x5dc4bf87e9091a 0x943d181d10786 0xf043c887b10efa) (w 0x3e40848c1d01ce 0x23c425c8139020e 0x1fc448b8942804b 0x2624012416d8c66)))) (q (q (q (w 0x203a012c8f10972 0x17fc1ab844b06c6 0x93c2e385cf084e 0x18cc31787f10532) (w 0x124c06987a3015a 0x4a425c88f1130e 0x21842e341d1804a 0x203c1b18357084e)) (q (w 0x1a4440e81d1163a 0x134429987010df6 0x124c0698c29098e 0x68416a838b130e) (w 0xe643f583c10f22 0x2409484b90932 0x23c401280cb01a2 0x1544182878283a3))) (q (q (w 0x255443d853105b6 0x2aac14c868d0d12 0xd8c5f684a30fe6 0x4a405688f10c66) (w 0x96c1e087910342 0x9406987a30fde 0xcfe25c8b1d0882 0xcfc3f4815f0dd9)) (q (w 0x12e458e844106b2 0x2b41e087910c66 0x34c3d187ef04b6 0x189c3f9433f804a) (w 0x112c2ff88530b9e 0x1fa460283630882 0xb6c2a784c905ee 0x21ec39585310a66)))))) (q (q (q (q (q (w 0x1a34344868712aa 0x96c19f87f10532 0x6840e887ef09aa 0xf043c886330c5e) (w 0x124c06987a3015a 0xe643f5838b130e 0x2409484b90932 0x23c401280cb01a2)) (q (w 0x203c27784d083a3 0xc5425b84211386 0x9e444489990f86 0x93c14382f7024a) (w 0x7443d882f505e2 0x124c4c38399009e 0x2b447884b90932 0x2406987a30252))) (q (q (w 0x74601280cb01a2 0xcfe319815f11f1 0x34c1e1c28504f1 0x7441ff80250196) (w 0x2d9c3f943c591e2 0x1a841a087c3062a 0x18bc3448687112a 0x54a251c2f70c66)) (q (w 0x145644983190a2a 0x17445b3872d0bf9 0x13ec28085150fe6 0x1fc4251829b02aa) (w 0xbdc47886330c5e 0xd2416445158936 0x17ca29fc9c50516 0x24bc3f445f38c42)))) (q (q (q (w 0x18cc3f885150946 0x14fc24d83c10f22 0x6bc26a84950be6 0xbd417781bb009e) (w 0x31405684b9078a 0x2406987a30252 0x10fc21d80cb01a2 0xffc3f783f7004a)) (q (w 0x1621e2c8f103a2 0x1fcc02884a5064a 0x225416d8b670336 0x1fc414c868910f6) (w 0x126c24185f30a7e 0x4fc47886330c5e 0xbdc44487c3028a 0x128e3d187ef04b6))) (q (q (w 0x1a5c28ac8770531 0xe643f581a105b6 0x12e417b84a3092a 0xf043c888f10c66) (w 0x128e3d187ef04b6 0x1fca29fc511164d 0x16dc2a7861312be 0x21ec48a853105b6)) (q (w 0xa64346868912aa 0x68419f87e90a7e 0xe641ab87eb09aa 0x12e424a838b072e) (w 0x2b41e087910c66 0x32c06880090252 0xfdc21f843b07ca 0x1fbc1e287b104b6))))) (q (q (q (q (w 0x1e8c47881d107fe 0x14221fc02501a6 0x1fa229fc1d903c6 0x1fac2b6833f1586) (w 0x16e426383c10f22 0x17443f98893094a 0xa6434489150b6e 0x96c1f28633015a)) (q (w 0x34c3d183c50f62 0x14fc1ff87ef0fe2 0x23c40e8843f0906 0x4a406580d10012) (w 0x30343be433f804a 0x14402c81450f86 0x189c29f833f0a72 0xfdc25184b90c72))) (q (q (w 0x32c06880090876 0x173c24180c50252 0x17443f984a9094a 0xa6434489150b6e) (w 0x96c1f28633015a 0x34c3d183c50f62 0xffc3f787f1004a 0x16621f88f103a2)) (q (w 0x145219fc2ff1111 0x301c16d45158c66 0xd441dd80510336 0xcfc3e1813f096e) (w 0xa62028c6330fe6 0x210c3c1433f8c66 0x54c15e87c3181a 0x183431385170a7e)))) (q (q (q (w 0x24542db85cf138a 0x12a4449833f0d12 0x1454352869700a2 0x128c21f848300b2) (w 0x1fbc1e287b104b6 0xf9421d83ff07ee 0x23c4319862f03a2 0x4a405683c10f22)) (q (w 0x34400480d30f46 0x9601280c50196 0x1f0c028c13f0ef9 0x16a202cc2ff060a) (w 0x110c3f8860b1306 0xf942e884910fda 0x8441c5854f0aa2 0x14cc29785b90b6a))) (q (q (w 0x220c4aa88ed03e2 0x12e416d86990d2e 0x4bc095805b0c66 0x1e440d088f1004a) (w 0x26ba0e8c0590782 0x74412789490032 0x1324012812f0782 0x96c49241d18fd2)) (q (w 0x1640e887a31262 0x9402d86330342 0x7463f483c10f22 0x245429988eb0b71) (w 0x12e4498867b12ca 0x261c493433f8992 0x9e4200895317f2 0x66c17a82f1050e))))))))) (q (q (q (q (q (q (q (q (w 0x16c25c87a3067e 0xf043c880250256 0x305a19fc8f10fde 0xf1622484430036) (w 0xd2421fc3410f85 0x18cc31782f105ee 0x1fcc0e887b10256 0xf942dc87230d52)) (q (w 0x12e4012812f078a 0x12463f787e90992 0x128e3e182b30fe1 0x18cc317834116ce) (w 0x1fc430585a88a2b 0x112c28a86130bfe 0x313c3f684470936 0xe2c2a8801b092a))) (q (q (w 0x14bc00481d903a6 0x66c02381c10a66 0x255439587390922 0x1c8c38f87450d52) (w 0x4ac317833f0b72 0xf1420083e50782 0x148c25c8025025e 0x7443d887e90992)) (q (w 0xcfe47887f30fde 0xbd417780471495 0x7443d8833f049e 0x9409583c10fde) (w 0x1f0a0e8c5230fe6 0x284c3f688430692 0x1e8c49888250d42 0x11c0048019054e)))) (q (q (q (w 0x93c17a82ef0336 0x4ac02d86330c5e 0x10043f483c10f22 0xf141ff81d10fd6) (w 0x23c425c8025025e 0x57c4838930867f 0x16c31982a70f46 0xcfc3f483c10f22)) (q (w 0x11c00480190336 0x4bc47883c50802 0xf0a248c4b9004a 0x4bc1e283ff0802) (w 0xf0e47884b9004a 0x54c15b89930fe1 0x112c24883c304ca 0x6c4004801b088e))) (q (q (w 0x10041f2862f008e 0x7443f587f30fde 0x9409783c507fe 0xf0e19f88f10972) (w 0x1fb4223844b104d 0x151c00485730036 0x185c24d854f15c2 0x1d14395873916ce)) (q (w 0x1fa431785d10b6e 0x134c3f7840107ca 0xbc417b833f0fe6 0xffc0e887eb0786) (w 0x23c425c812f078a 0x152a19fc0250256 0x12461ca84950772 0x265a28ac1e10ae1))))) (q (q (q (q (w 0x12441ab8b1d18a2 0xf0c19f87f10923 0x1fac26983f70256 0x4bc1e283ff03a2) (w 0xcfe47884b9004a 0x134c0e884910fd5 0xf141fb812b07fe 0x12e4012812f11e2)) (q (w 0x57c12d893e83a3 0xf0e1e087910c66 0x124661e8019162d 0xf0e3f885d10785) (w 0x66c29fc92503e9 0x57c12d83c303a2 0x1ec402c84910f46 0x16c31987f3067e))) (q (q (w 0xf943f483c10f22 0xf141ff87ef0802 0x23c425c8025025e 0xcfe2258adc83a3) (w 0x1fb4281816d09c2 0xd5c42b8c5110ce 0x1fac34684b51062 0x18cc3f8890b052e)) (q (w 0x7441fb812b00b6 0x96c3c887e902be 0xf0420084910f46 0x4bc1e283ff0fde) (w 0x1ec447884b9004a 0x16dc62889a082db 0x12d448a8357163a 0x242c14b87eb0d12)))) (q (q (q (w 0xf94095805b0c66 0x1e443f4815f07ee 0x100424887a304b6 0xf141ff87ef0782) (w 0x23c425c8025025e 0x5b60e8816d0f62 0xd0c1e1c2190eb5 0xc5400487c300de)) (q (w 0x18ac02486a305ee 0x12942b284951072 0x1e4409586330c5e 0x124625c88f10782) (w 0x11c24a85f305e1 0x183400d80090092 0xd5c58e8c51088e 0xffc20083f70256))) (q (q (w 0x12e4012812f078a 0x12422f9c16d11e2 0x12d43f5857f0992 0x4ac1e086390be6) (w 0xffc3f784010fd2 0x12e4012812f078a 0x12460b688f103a2 0x12d42528b851695)) (q (w 0xf141ff83c10256 0x74425c8025025e 0x5222f9c49111e2 0xe7422f84950952) (w 0x4ac001806f0036 0x23c40e884b9004a 0xf045a546138be6 0x1a7c31346e98972)))))) (q (q (q (q (q (w 0x1bb617882ef0a72 0xeac2e985d51101 0x163c2db81590396 0x237c12781f30b16) (w 0x1a9c17a88250e8a 0x19e41a1819b0d42 0xbdc18a87c30436 0x140c37489990dda)) (q (w 0x16c319862f0fda 0x1fa41e087910256 0x7441ff87ef07ca 0xdbc24887f102da) (w 0xf141fb85f306ae 0x12e4012812f11e2 0xc7412385a88ba7 0x11c24a82f10c46))) (q (q (w 0x184c004806b0092 0x5b4200812b0782 0x314442b85d310ce 0xf141fb85f306ae) (w 0x12e4012812f11e2 0x1a7c43145d583a2 0xbc417780470382 0x174c43385d5062a)) (q (w 0x17cc1ab885718a2 0xfdc0e8816d0922 0x4bc09583c1078a 0x5b647884b9004a) (w 0x13fa0e8c0470389 0x2662248c0190036 0x1ec22e9c16d0aea 0xd8c5fb45d585e2)))) (q (q (q (w 0x243a2f9c4490886 0x17c42db827d04be 0xd24313425f8b9e 0x9c57487b104be) (w 0x204283854f0aa6 0x198c385858f0b1a 0x19ec3408825122a 0x1db40a487f103e6)) (q (w 0x13ec22f846102aa 0x12a46288363088e 0x18cc3178893094a 0x874023803100b6) (w 0xf5c3f783c10f22 0x174c3f6806b0eb6 0x12641fb83e5092a 0x26642bc84d50fd6))) (q (q (w 0x4ac024865502da 0x12e4012812f11e2 0x68417b85d484bf 0x1a0c44a81f112f6) (w 0x1fcc32b87170e1a 0x26642bc87eb04be 0x18bc25c84950936 0x23c4095805b0c66)) (q (w 0x874023804902da 0x1d6c1eb83c10f22 0x942e987ed00d6 0x141e3198c3084bf) (w 0x30e4628839513d5 0x6843f5857909fa 0x1644a485070336 0xffc3f783f700b6))))) (q (q (q (q (w 0x874575801b0032 0x1004004806f0eb6 0x4ac097816d0be6 0x9412f88f10972) (w 0xf043c885d30fda 0xd0c2e884a280b3 0xa1c17b85b704f2 0x66c17a82f1049e)) (q (w 0x1aa4341874503e2 0x14042c587170e16 0x1fac26a855109f6 0x1643d889990af2) (w 0x16c319862f0fe6 0x641ff87ef07ca 0x1bc3ad821d0036 0x5b42f984010012))) (q (q (w 0x23c425c812b025e 0x174c3f6802504be 0x189202cc3c10f22 0xec44af83c18c0a) (w 0x31441ab8893092a 0x6c00c84d509f6 0x31441ab44a395d6 0x128c2bc84b509fa)) (q (w 0x2400c801b00b2 0x17cc1ff83f70802 0x4ac478816d04be 0x9625c8025025e) (w 0x4e202cc4730885 0x12520b6c1030136 0xbba12fc0f90952 0x107424a44a395ce)))) (q (q (q (w 0x35a25aca330816 0x221206bc003000e 0x10742054025804a 0x174e0af87e88a0f) (w 0x13da2eac5c70fdd 0x7940a945f38a16 0x14c02a890e8c27 0x15626485b480a7)) (q (w 0x1682317c5df13e1 0xb8c13a46798a2e 0x189c1d782870a96 0x152a374c55f0c4a) (w 0x1894313848305c6 0x1cb631189508907 0x1cd62a686370929 0x14de29b84890c71))) (q (q (w 0x1cb431482e50e69 0x18e424086288e5b 0x14dc396853905c6 0x2c743a788610906) (w 0x17142e180a10dd2 0x189a171cbc10bbe 0xa140a98561063a 0x28417189c510c2)) (q (w 0xb8e2ef85c50b86 0xec62a383b10a99 0x120e21b84c30e9d 0x163a29cc35d0799) (w 0x19fc0fa46e987ae 0x1e243c6879e8cff 0x1cd60af888c8e5b 0x1d6a2e9c5d30f45))))))) (q (q (q (q (q (q (w 0xcec3d1478987ae 0x207e08280088f1b 0x152a412c30b0ef9 0xb1c0a985630362) (w 0xa141a8839508da 0x20e6071846c904f 0xa6419780651749 0xb24396814d0f22)) (q (w 0x16c01180ad0692 0x1b243488873079e 0x112c1ae842f0d9a 0x5ec17887e90fa6) (w 0x18e4004857b0a86 0xe2c244848d0732 0x28443083e5049e 0x25bc3c84543850a))) (q (q (w 0x214c19d879090a7 0x1b3434887a3110b 0x1f4c225835d085e 0x150c57f857b0fd2) (w 0x20e41bd8469070a 0x93c17183ff104e 0x21840128bc107ca 0x11a62e285c30142)) (q (w 0x1fcc19d863d0e91 0x221443b87ed0f22 0xa1458089f28a87 0x1e8c2a187e8904f) (w 0x1d3c21b86390af6 0x93c171802508d2 0x11a65e085c50b86 0x2f042e18483143d)))) (q (q (q (w 0x64446e446988d2 0x2f8c0d8815306ae 0x156c24488610a9a 0x284c2b984370e9e) (w 0x170c0508bc108d2 0x15742a344698b8a 0x1341cd44838ae6 0x7842a6804d85e2)) (q (w 0xec41ab83fd0a8e 0x271414281530362 0x11a42e280a110c2 0x14dc3a743fd8b86) (w 0xffc02644898b86 0x7841fe83530912 0x6c41d8854d0a8e 0x2714142815310c2))) (q (q (w 0x17142e180a108d2 0x122631e858887fb 0x7841788105181d 0x314164453790c2) (w 0x14dc0f283130a87 0x120c2bc89a518a2 0xa140a988610362 0x17142e180a1138a)) (q (w 0xff431b84690c1a 0x76c026854a8a6f 0xe6a026c1b103be 0x14dc0f1854b0086) (w 0x26941a883ff009a 0x6c424183fd0af2 0x2714142815310c2 0x11a42e285c30142))))) (q (q (q (q (w 0x1afc354843e809b 0x1f4c31e835d079e 0x16c3f687f30fd2 0xbdc01280c10046) (w 0xbc400482c90e5a 0xe2c2468399104e 0x218414281530362 0xbc20f1c17b0142)) (q (w 0x152c0f083998212 0xe1c026874f03c6 0x15e44d2835306fa 0x6c424183fd0af6) (w 0x1834430828502a6 0x2841718469138a 0xbc2026c5c50b86 0x78e1d885470a2a))) (q (q (w 0x19da1fec96b0c69 0x2a020d3c1a70c9e 0x14c423e854f0936 0xbb4177819b01ce) (w 0xbd221fc3150c66 0x15f40bf44698212 0xf2a246c20b040e 0x11454b45158dc2)) (q (w 0xbc229bc20b0412 0x2f9c29b4677820a 0x1b860d486bf85e2 0x1032329c1db0ca5) (w 0xf2a413c485083a 0xf5c1c786570d6a 0x12743a0897a9073 0x109c2f847418616)))) (q (q (q (w 0x246c2fe48858c4e 0x22360d481529113 0x23962bb82310a6d 0x31e0b880c7054d) (w 0x20e631986311071 0x2152475c57717f9 0x22478c5c514b2 0x15dc10448f980ee)) (q (w 0x242e0a187c2920b 0x4e248bcbe70011 0x23e248dc0bd0202 0x6ac47c492580ea) (w 0x8c44828577041a 0x24a60718ab8924f 0x24ae17a81d505dd 0x1eb2497c0a10931))) (q (q (w 0x2b941b548499092 0x24fe14582ec9263 0x8224a1c09f0b8d 0x54c4a4c191031a) (w 0x15844428b2892a3 0x6444464885863a 0x2cb24a9c20f041a 0x1074204495f863a)) (q (w 0x12644c3839c92d7 0x17c24c1c0a112df 0x15dc2b6497192e2 0x18a431381c10772) (w 0x2d34312498990c6 0x242c19887b09327 0x83c0d689209333 0xa9c13689989243)))))) (q (q (q (q (q (w 0x1e2c495815293d7 0xa7c15a82ab1216 0x223417a4a3193d6 0x23ae2b388ea9467) (w 0x6b4525c5610a8d 0x28cc4cc4a978af6 0xaac4f5829f1462 0x18dc4904999856a)) (q (w 0x256c17849eb8272 0x18dc0a9895b8352 0x249415a82ab0272 0x266448583310f62) (w 0x28c619a87909333 0x18e24ccc9991216 0x26643d14a338af6 0x2666070890b0666))) (q (q (w 0x81a49fc285127d 0x22a2555c191031a 0x25c42f74ab98286 0x1df43a087dc8bdf) (w 0x189c3f987ed0fd6 0x18c408489b70bde 0x77c09d87b10186 0x81c2bd821103b6)) (q (w 0x140b888e5041e 0xaac4cc890b0662 0x1ec23a0cab90572 0xcc43a088e59142) (w 0x266409589991216 0x1d0648583350f22 0x25c615a82ab02a5 0x54a4ccc6d108fd)))) (q (q (q (w 0x2ae415a82ab0e82 0x54c0d48a308e83 0x2ae415582b50e82 0x242c19887b11216) (w 0x840718bf28e83 0x4041748009054e 0x28c606184c50096 0x274153817306d9)) (q (w 0x27c224844306f6 0x2ae626280d30012 0x2b763c8833911c9 0x13ce4d784f30c71) (w 0x112404e82a71572 0x34c2628009013e 0xf140b980789573 0x2b9e48685c495c3))) (q (q (w 0x2bfe3e1833111c9 0x1caa593c35507c1 0x1fac2ff838f1332 0x2b9c2e787f10fba) (w 0x18cc318820b0af6 0x106c2068add01ce 0xa7c08380070896 0x2666022804b07ca)) (q (w 0x1314069885f135d 0xf5c1c78a9290bf 0x1f743ad87eb1032 0x54c0f2854f0fda) (w 0x5cc105857b0aee 0x2664223835910be 0xfc02586330c62 0xacc14f818d020e))))) (q (q (q (q (w 0xd240a2834d0552 0x34c55c804515fe 0x5cc60c403f898a 0x112427980d3098a) (w 0x1314069829f007e 0x13ce3c58848807f 0xd340a9822f0291 0x2b743c5caab040e)) (q (w 0x3d401f82a7050a 0x1d0455c80450096 0x314428f403f81a6 0x13843758a3e808b) (w 0x1fc43f6850307ae 0x1fa43e182b30b4e 0x55422383590c66 0x131422180a1054e))) (q (q (w 0x2c0c628875b01a6 0x5cc10281fd06da 0x2c3420080a1054e 0x240398443088e) (w 0x1314069885100ea 0x15f431c40f58662 0x1bae039875a83fb 0x212601f84c510a2)) (q (w 0x1fb42a783d70e5d 0x81402b85a703ca 0x2084153835103fe 0x1141fd80a108e6) (w 0x112c3a08631078a 0xaa40a982b30fe2 0xf842d24205855e 0x13dc239852106aa)))) (q (q (q (w 0x6b422484d506f6 0x82413880a103b2 0x8140b9857d054e 0xabc1a6834902a6) (w 0x1f0c09f82b30552 0x1cc3a080f51092 0xfc42880750012 0x1ec419884c501a6)) (q (w 0x3d641884e0807f 0x1ec4102c3390f21 0x1cbe2ba88dc87f7 0xa9a01fc03f07f5) (w 0xb4c0b88849850a 0x70a42fc74109e6 0x1dc103820d0af6 0xabc0c8818d09e6))) (q (q (w 0x11ca46ec003029a 0x110c224842306ca 0x43c48683ff0b86 0x131403b8139041a) (w 0xce43c880050006 0x1d043d8813f069a 0x34c46e885f1866 0xfea42fc03f000a)) (q (w 0xfee01f885f02e2 0x111c011846101c9 0x7641f183be90bf 0x24345bb81c3073e) (w 0x81c10685770af6 0x2ddc1cf83be9333 0x77c490857b121a 0xd944cc824d07c6)))))))) (q (q (q (q (q (q (q (w 0x217c08f80f9023a 0x1dc09c80030292 0x18242e1411d898a 0x4f408e424d8886) (w 0x243412683ff021e 0x4e40a989271242 0x13cc0b88077162e 0x23741fd82b3055a)) (q (w 0x34c01f8003000a 0x1e7a01fc4c50e82 0x47642587ad066e 0x1ec419bc3370f45) (w 0x15f460c439f807e 0xf8e1018638877f 0xf221fdc5590b45 0x2aac246484b871e))) (q (q (w 0xd345dd82c891bb 0x6d4493caab091a 0x34406981290012 0x2666492839f0e82) (w 0x22a455cc1450eb5 0x2bfe117815295bb 0xa9c14282e90f15 0x3dc56e800902e2)) (q (w 0x24944cc8139020a 0x1e2e1cf84c50e82 0x9b415381ff05e9 0x109621284429333) (w 0x1d5c1a483e305e1 0x1cc4cc87530666 0x1e2c08080cb0272 0x4e23abc39f098a)))) (q (q (q (w 0x2666068878b80ee 0x10044b74add898a 0x13140848add0012 0x4e2581c1b7036a) (w 0x2b7400480cb07c6 0x13141cf81b51653 0x2d360b882a69697 0x1d5c03d87410291)) (q (w 0x8c1c280e4969f 0x10fc47040e5888e 0x1adc369896508fa 0x10fe319838f0792) (w 0x1fac21f83d70fd9 0x80407283590fba 0x6dc03d86390aee 0x126c31488e081cb))) (q (q (w 0x80631986d908fa 0x2c0c3ab84c501c9 0xba45a78009073e 0x39c09581290202) (w 0x3961cf81b51696 0x10fe26288ff0271 0x131407280f71651 0x2f7a072c39f036a)) (q (w 0x214449348ff8af6 0x1314001810500ea 0x2b7407b8148924f 0x249c3ab807b0012) (w 0x2ca63a0839f01ca 0x2403b8171040d 0x162426c83c89697 0x1bfc38a887313ca))))) (q (q (q (q (w 0x154423c82010dae 0x1fa43f988e1071e 0x18c43f683d70fd6 0x182462187dd0c66) (w 0xf9420d82cf04f2 0x845f9893f05da 0x15dc2bd890d12fe 0x81c07381090afa)) (q (w 0x1dc56e85371556 0xd2409f8757098a 0x249c594834d1696 0x8060728741073e) (w 0x80446e812b05e1 0x2ca41a683491696 0x1d041cf80e5124e 0x3941a48be68403))) (q (q (w 0x2cca38ac201073e 0x1ec454800515c2 0x4e407289270eae 0x32c262839f0202) (w 0x1ee3a087150402 0x1ec38ac0a105e9 0xe7c07282010202 0x39619a87c280f7)) (q (w 0x1d5e03d82018f22 0x2376035806f0011 0x249e023801b0011 0xba4004897f054d) (w 0x11244938851020a 0x2b82493c4c501a6 0x2ccc2128139027a 0x14003810104da)))) (q (q (q (w 0x109606984c5124e 0x13f2493c90102a5 0xaf40a94add8af2 0x1e363c6879095c3) (w 0x2ca603d87570566 0x4e25a5c0cb1479 0x9e41774b4f8036 0x28f66088a3c96c7)) (q (w 0x2d3e26280d1169d 0xd441aa840d00b1 0x4140d782f080b3 0x1d5c1a4839f0012) (w 0x2d8e4808b62974b 0xabc5f8c2a902a5 0x1ec5d2878d17ef 0x4045a54ba58eae))) (q (q (w 0xe7c2628ba5000e 0x2d2e3ab814500f6 0x23c40bb854109a1 0x9bc4db863905da) (w 0xf942258990974b 0xbbc2128447049e 0x18c40848399169e 0x2e943f785d10e82)) (q (w 0x2d2c068807b0f1a 0x1fc4262839f0692 0x26463ab87f31652 0x93c36a88ed0b6d) (w 0x8407382a708f6 0x103420d8447169e 0x14262863307ca 0x153c4814bf981a2)))))) (q (q (q (q (q (w 0x109422581e50bfe 0x238402b8bf91412 0x17444c880590fba 0xaa45d281530fde) (w 0x1fc43f9878d055e 0xe7c26287410c62 0xd3409f8b2900f6 0xc3ab8349028a)) (q (w 0x1665a580d1000a 0x253c23984210c51 0x282422489b706f6 0x764540442592fe) (w 0xd4417684b102a6 0x106c206847304de 0x1a7c31445ff800a 0x844db82a7104e))) (q (q (w 0x10942ff8447169e 0x1426282af0552 0x1ec3a0878d01a2 0x1d5c1a4813f1652) (w 0x1ee1cf80591696 0x1124376869f1311 0xe645a782ef0c72 0x34402c807b0212)) (q (w 0x13141a48b4b0006 0x1665948757073e 0x1ee2b9857509a1 0x222a1cfc27905e9) (w 0x109622a86330c62 0x1e922ffc5df0c4d 0x7ec49f47578992 0x240e1dc856c9117)))) (q (q (q (w 0x26463148627036e 0xbaa594c31905d9 0x8cc0a9831104d2 0x23fa0fcc1f9045a) (w 0x15ec41e48ff836e 0x15360db854c907b 0x1bda53ac5cf14e9 0x1bde318838f07ae)) (q (w 0x2d2e3d083330f81 0x2d3e3e783330f55 0x11c25d2c1b71291 0x240c31449439286) (w 0x12144b549038c4e 0x12440ba820c97f3 0x5a4038820697fb 0x166c1ef4c05846a))) (q (q (w 0x12c21efc3b70702 0x109c55d83b51126 0x7643158863180f 0x6b42414c0d83aa) (w 0x2c9e1a98b26981f 0x18dc0ec81df0411 0x83402381c2982f 0x6340a68949183b)) (q (w 0x140c2c54c298322 0x10bc44783c89863 0x2ef618f8bbc9867 0x18aa4b6c57512d9) (w 0x168a603c627180e 0x147a61ac50b0aea 0x30e62d285a90aea 0x30f62f583190c4d))))) (q (q (q (q (w 0x189a61fc02514a1 0xa2c3164c4f8ab2 0x1b4c5d8462d8bd6 0xf741ab4c5393f2) (w 0x1c6e38d84dc98ab 0x1034560800506d9 0x18f42a88a6a98af 0x65c1c1852094d7)) (q (w 0x6842974c598c16 0xe0c1bd882298b7 0x317e43a81f298bb 0xa601580291101) (w 0x1f0a015c8bb0fe5 0x20cc3a5487d90fa 0x15dc31c48338992 0x22ee22a876c9103))) (q (q (w 0x28413d4c618fe2 0x138213dc2890b7e 0x237c3744c6386ba 0x319e19887c298cb) (w 0x18e2634cc610fa5 0xfc3e94c6b825a 0xcdc16a82b318c2 0x15f4463403f98ce)) (q (w 0x11041be8a04918f 0x31be023820898db 0x31c61f286d9173d 0x242a639c36d088d) (w 0x217201fc03f0662 0x31bc106485d8372 0x64c0c7820c9217 0x31d6450885098df)))) (q (q (q (w 0x234a63bc51911e5 0x9a41774c7980ea 0x5ac0a942698202 0x6344934c7b89a2) (w 0x4e431b895b124f 0x6d46084c7d9142 0x2382608c2ef05e2 0x54a63fc49b0926)) (q (w 0x320e1208c81847a 0x11b2642c5ed06ad 0x29b2643c35106aa 0x27c4134a6d8876) (w 0x203e260880e904f 0x229a2adc5730ab5 0x15d451d48a78af6 0x214626288509477))) (q (q (w 0x1f4a12fc4c304bd 0x15d45c048bb9176 0x2d261ed8b489703 0x195a460c5751181) (w 0x130c0b646578c7a 0x2d9e31d8b6682db 0x2e224bdc63d12f5 0x15f45f24b898976)) (q (w 0xfee2b983fa97cb 0x1b7a5a6c0d51699 0x12f450846df897a 0xefe31b83be9423) (w 0x2172442c1511109 0x1458c485d8af6 0x1d3625e874c9633 0x117a2cfc07b0b3d))))))) (q (q (q (q (q (q (w 0x191432c445f898a 0x322619988428cb3 0x283a63bc14d18ed 0x18ec4e64a0f8c82) (w 0x2e864868ba0939b 0x2d4a459c4bb1165 0xcc45684b538c7e 0x2b4625f8c328663)) (q (w 0x28fa545c4bf1515 0x18f42aa4a3f898a 0x2b1e25d8ac68aab 0x18524a1c2731285) (w 0x1c49a46158c82 0x30ce3228c88926b 0x274263ac4c518e9 0x15e456649d1897a))) (q (q (w 0x295625f8a54959b 0xcc2544c4bf1511 0x12fc54f43318c7e 0x210631e8840953f) (w 0x1712644c1d90ad9 0x2ac2645ca590bea 0x5c458b4ab1802e 0x323e30585a2991b)) (q (w 0x208e41184cf1441 0x2ad2510c3b707c1 0x132426f4c918afa 0x842768be09927) (w 0x2f862bb879089db 0x18e264ac1d90385 0x242c64a4c978266 0xd442b74c958412)))) (q (q (q (w 0x326e1d6839a9933 0x82c0ec82b311ad 0x15dc106817311b2 0x814633833717ee) (w 0xce619c8be1192e 0x15dc0b9816711ad 0x147e64c851e91b3 0xab464cc2b702a5)) (q (w 0x327e04f85cc993b 0x32860648271054d 0x328e63382b3066d 0x1482652c04b0a6d) (w 0x23e2653c4f715ca 0x2fdc0d684d504e2 0xce415382af194e 0x82419b8c671946))) (q (q (w 0x32a62be820d1216 0x242c654801714cd 0x299e19b857d041a 0x1fb2654cc970419) (w 0x2f6c21943398672 0x18cc318835d0a06 0x162429289fc97b7 0x1f4c1eb835d0792)) (q (w 0x22c446f875b0fd6 0x140c301872b0e66 0xfc3f886330c62 0x15ec53387e91946) (w 0x319c02c81450672 0x18c441745259952 0x20643f487d306ba 0x328c02c803f0fe2))))) (q (q (q (q (w 0xcdc292817302aa 0x6f201fc2050672 0x6f62a38545009e 0xce601380630101) (w 0x149638586e71429 0x15c2319cc650e65 0x19ba2b8c5470762 0x24c427f46e78552)) (q (w 0xcdc3738c668e67 0x1f4a01fc205007e 0x1fbc102c7dd1712 0x1b9e1448152866f) (w 0x110a417c4c51831 0xe1c0164931883e 0xc4c1888152805b 0x25e04b82ee870f))) (q (q (w 0x236c4feca4705dd 0x2a0246dc31102a2 0x14ec2d14a478ab2 0x319613788f094cf) (w 0x2d72633c5670c55 0xbb2651c5670bde 0x15c0f24cab83b2 0x81c14f82ec995b)) (q (w 0x32c61328152995f 0x2792659c65f0b6d 0x140c2fe45ad8b5a 0x42c49782ee996b) (w 0x6dc2bd86be925f 0x2940538052996f 0x170a052c11b0232 0x192432b411987fe)))) (q (q (q (w 0xc6c658411b92f6 0x83a324c2f505e2 0x2cbc2a5407180e2 0x32e61c58b2f8a92) (w 0xbaa65dc26f05d9 0x17bc3134cbd81f6 0x22263188888997f 0x330634f88270c51)) (q (w 0x110c224837b1301 0x6c465d88849303 0x12142044cc38626 0x32fc5c385f0998b) (w 0x331e1478b879206 0x33262b881df0a8d 0x23ca665c3ef1515 0xe2c24c451f8a3e))) (q (q (w 0x197e32f8b66999b 0x1cee31d873b16cd 0x29d623d8a750c31 0x211441486d90e72) (w 0x6dc1198be4999f 0x115405b882a99a3 0x334e12d82989057 0xbba4a8c93f12a1)) (q (w 0x13c32a4cd58632 0x293c2e34cd78096 0xa2c0c6815299b3 0x54a66ec2a719b7) (w 0x205c0f94cdf855e 0x338e2648cca99c3 0x132462d871d0b69 0xe3c3ee471d84b6)))))) (q (q (q (q (w 0xfc19d879c99cb 0xaf42b3815299cf 0x259c14b4ce98586 0xcec264815f18b6) (w 0x15d4589496784b6 0x33b618a82ec99d7 0x14241d384110de5 0x16e42da8373030e)) (q (w 0x7bc26f84e30a66 0x220c26481a112ce 0x245434689551062 0x57c12d82970d12) (w 0x15cc4a246f38676 0x259e18a8626928b 0x822677c50b19d5 0x2d72678c1550336))) (q (q (w 0x8f42d18cf38c0e 0x33d66748a8f064a 0x33d267bc13f0961 0x17a467b4be197c2) (w 0x189c30385a9076a 0x33a4547823d064a 0xbbc4c18b6299eb 0x33d41cc8109035e)) (q (w 0x181c2d183fb0c6e 0x17fc11e82b30c4e 0x260e6748a8f064a 0x1ed20e2c1c51959) (w 0x23f42db84c904b6 0x32b603281f491fb 0x20043dc87630342 0x1a24441891511fa)))) (q (q (q (w 0x1d8e0af829b0d1a 0x1fe4669825b1279 0xf943d187630f66 0x1d8e09c8499015a) (w 0x1fe6673803d0086 0x7940e8804f0ec5 0x18dc67381e70ff2 0x71408385a30aea)) (q (w 0x79c0a2813f0962 0xfec11e85a9076a 0x173c30386090bd2 0x17fc11e82b30c4e) (w 0x2f846748a8f064a 0x57c4cf41d19306 0xc940e8862a8ec7 0x31320e8cce9151e))) (q (q (w 0x70c10547f9807e 0x212a47ec0030032 0x12f44ee484b897a 0x23f647e817e927b) (w 0xb7a4c1c8770d71 0x21d41e5499f935a 0x312c31a49ad83e2 0x312e2ba84f697c3)) (w 0xffc4c389810925 0xc4d8982 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(14,116009685147786),(18,95),(20,25390246351217788077613065),(21,16913465473),(22,1049431082355728518),(31,516155),(34,74961998034795331998515350),(38,9187577560622870315190),(40,1581084),(41,15717511525130361974661126),(42,13651113095330943262770),(44,1761343),(56,8781438402490166026375),(61,16175194339),(75,846779546229465235),(82,5760432126539666074735619711574022),(99,824256600088977543),(107,963870386017198219),(114,12885418031),(122,1914087023149891622),(126,846779545692643467),(140,1099011914909573335),(141,37783101309053563100954672),(142,105565600006207),(165,222104838832168),(176,31131758528153741401669642),(182,120410684416142),(183,8781695141208057634985),(189,126456052433063),(190,126455515504774),(196,68312389450507019835555954),(211,17531121683048928624328710),(222,71939794188743396533059756),(226,321265438430319699119964784956359499186314),(232,139104932995265),(241,623994324130717185555184304282),(252,58337570675922776699854991),(254,15503966383),(256,12886327359),(258,12618554848791562485782),(291,864788446912544912),(293,1080970025589153966),(294,75264598406566064974086294),(303,139102919409821),(304,14757656497436332810258),(305,34456525915544702910005266),(308,103366643851411),(317,134704335896755),(358,136352328237208),(360,136351657074840),(369,9335174031210683580598),(408,563001634830377008),(411,12618662937388286410774),(412,10035389090458142646279),(415,999917324843294791),(423,222656742391880),(451,106115557187752),(454,3357685765020355543046),(460,120409141239978),(463,73146911988722732079726738),(466,1504253958830006342),(468,16175128795),(472,1071985919098724522),(479,8818512056613516525702),(480,9335174027362258616537),(481,79169199677487),(482,8486502191235264069775),(483,11142112670088899641361),(495,15906709713),(497,122057536135311),(509,1139543212648366256),(510,38689094494810157191938090),(530,309521584070549423609587621913),(543,968358591810584710),(559,118211191816345),(561,8781690611216795689130),(563,136903761952921),(564,120409074057386),(567,136354006220952),(568,1094478076094660755),(577,1085496717980573866),(580,13577366650333306880080),(582,55012618834602977764950150),(584,1071983720074961031),(593,76473192009122789901680778),(601,138553297944732),(602,4908892835657731691631724427624587),(630,128106460790951),(633,105565599940671),(642,13208413748962376736809),(643,1089992620221554834),(650,1562800753113382926),(653,1121530462063894697),(655,41875712501565594377366083961204605096),(658,13614242124081880907846),(667,8781442908838840983698),(668,12322888963682485272590),(671,153522700935622380045549748238),(673,7932964742891201429655),(678,8781708649256550097071),(682,1657393389933232205),(685,1085496717980950733),(696,76171182144862937689718954),(719,72846377854976078946623630),(726,896306371691534365523446489162),(745,126456051392551),(746,134154512908402),(748,36272091640008663774887976),(759,9150688575525389566132),(761,9187564047074940698790),(767,1139547611231781052),(777,71333560143779537458888844),(778,114852565094406983399596124),(790,1139547610761887925),(791,9335174031210079281335),(793,13909421554458692026385),(794,237503102304318),(803,213856219643910),(804,6899906535768945041562),(805,213308745809960),(806,224853617901608),(807,222652312666118),(808,224851335921670),(809,71937986173610053600649350),(810,1094495120404332698),(811,13577366650333239574576),(812,37783101309046965024546833),(813,2810167),(814,3547451),(815,13688047119174080364604),(817,3514641),(818,3547409),(820,3514649),(822,3187043),(823,106114953126063),(824,3186983),(825,1139516821147631770),(826,218258695880776),(827,103366643761291),(828,9187564047075276095689),(831,38689094494803009225408526),(833,3547439),(834,1089990971155439762),(835,3383607),(837,153521189446297461233054695446),(840,3547447),(841,3383611),(842,38689094494810157191938074),(846,13208332681418425950255),(847,136355885244595),(852,3547457),(853,129204361674891),(854,3099395317538511470598),(855,1441220604597854256),(856,9298276039463033012434),(857,224306009833544),(858,3023183),(861,4722789861921246396430),(862,3514703),(863,8781496958631842013354),(865,3383639),(867,3449175),(869,3514711),(872,3383643),(873,3416411),(876,3514715),(878,1824024375511933004),(879,12322906983029065572432),(880,8781496958631842013357),(883,134702188298408),(884,13577380161131920097297),(885,11745222672),(886,626472622097820655264481108122),(889,297140370178357800864439525423),(891,279807093823638631092691746833),(892,3449191),(894,264948790558054204299589271594),(900,517286693199637728055689100903967705489437),(904,6490997537324055928356931486883902),(905,133604756594739),(906,950362337122140307),(908,1855553423341846616),(909,35063091988392191936053318),(910,287236849716500806075570118703),(916,102266595106962),(918,105565331505215),(919,1085494518353567920),(920,7084252354570109820987),(921,8781690634858845749382),(922,316943783365179566349508534286),(923,126457260597391),(925,37783396492988639789695036),(926,38689094494810157191872538),(928,1253439),(929,4722789856972907184176),(930,3383667),(931,38690238436163497690366014),(932,230906032537662),(933,233105055793214),(934,38689869442725882091987006),(935,9003105606939157643476),(936,864786795631353905),(939,8486321992267675230262),(945,31435871654545605177761814),(963,1134992872366907451),(964,9664602193),(965,999895334879674503),(966,12215238719),(970,1080959577744744497),(973,9297942725251046023214),(1020,1396179110363324454),(1031,1094495120471548102),(1032,95667176218673),(1033,14832836817),(1034,38689094629935189986885658),(1035,2941231),(1036,136354877808745),(1037,4612109392530649776157),(1038,3449209),(1039,102814740267142),(1040,1117012018828288152),(1041,73451025250241279394758856),(1042,85770296107069),(1043,133055739748507),(1044,227057741840446),(1045,316949223900415307494430392345),(1046,4722911482202540408894),(1047,1035946125889290374),(1048,3481959),(1049,316947410622438425180156444710),(1050,100617260703894),(1051,207266532540478),(1052,309519165923762275976738906126),(1053,202868486029374),(1054,1058448728514674830),(1055,91277699689437103546294314),(1056,2535581007247054731934273276076046),(1057,11806492730053186011183),(1058,235304079048766),(1059,4722789855323169898518),(1060,100617462005910),(1061,1504261105521393734),(1062,91277847263391892245962766),(1063,1094477525801844870),(1064,118209782169742),(1065,11437765008664094498866),(1066,138555110105300),(1067,999917328803635350),(1068,38690090848700109802897456),(1069,8781713157801831948427),(1070,1062978716488294539),(1071,5050869701673777107024439084695687),(1072,102266796662930),(1073,139104596893867),(1074,2629947),(1075,1139543212648366288),(1076,1139547611231568050),(1077,9335137999664885547210),(1078,12953419929),(1079,1121530463808848073),(1080,11806492703664571375664),(1081,3481935),(1082,2744623),(1083,3449143),(1084,2842939),(1085,3416379),(1086,16913006721),(1087,3121499),(1088,16175055023),(1089,3481903),(1090,9335169527061300076717),(1091,14698111110),(1092,36574286205938771480272946),(1093,1076463127426900143),(1094,842272098110234792),(1095,2810191),(1096,1040432131183337622),(1097,139103053766856),(1098,3416445),(1099,842270997189091467),(1100,999919526350078094),(1101,842269349062525062),(1102,842267148361449518),(1103,102814740201606),(1104,12550627462),(1105,999895334879674507),(1106,999901933358727307),(1107,1062978718233223343),(1108,12886392895),(1109,2580791),(1110,1139547611231699122),(1111,1094504467595583658),(1112,3383631),(1113,27808651550416138681237526),(1114,136352327803005),(1115,1139547611231748312),(1116,136352327802993),(1117,117657945710681),(1118,16644964481),(1119,16644571265),(1120,1085494517078286505),(1121,2941271),(1122,1044962120432017583),(1123,1040432130981970062),(1124,8929260079443331440723),(1125,8929206021953145167936),(1126,9298212941231439749181),(1127,13208413754460270542886),(1128,128650578813027),(1129,8781492448984833310859),(1130,8191327264458348347539),(1131,74962293218737005958398120),(1132,74962293209700666021634215),(1133,70729281732942006387622062),(1134,9799082127),(1135,3481969),(1136,138553096110173),(1137,1071985917487980717),(1138,10402971706),(1139,3383659),(1140,11806492703664705495057),(1141,9335169526511208620205),(1142,3449203),(1143,3039547),(1144,1135043461848514738),(1145,76171219038350535755694252),(1146,76171219038350531997565097),(1147,136352328237229),(1148,96217066496138),(1149,8486484158686758821927),(1150,39549279527957141547062042993867686055),(1151,8670987648018593210506),(1152,12550840474),(1153,9335151511563211866284),(1154,1085464278964977830),(1155,1364624775645118502),(1156,18740379571080682969284622),(1157,1071953480082833547),(1158,16040878255),(1159,1918659564040838266886),(1160,32340684347767820887670790),(1161,13872528070710057959509),(1162,3416435),(1163,846779545692487814),(1164,3088755),(1165,999901931882307726),(1166,91277847263391892178780174),(1167,13651153631026661179442),(1168,71937949244090909535092874),(1169,2973999),(1170,11745247375),(1171,102815881289882),(1172,14430126233),(1173,102816283992218),(1174,999920078253867195),(1175,8191340768108727459987),(1176,9039904513996642492566),(1177,18740564079058215294517274),(1178,8929066404873044705419),(1179,1094498968963571890),(1180,1071985919098314891),(1181,1581080),(1182,1558304301049856026),(1183,12550840490),(1184,1071985919098216587),(1185,1099011912359174291),(1186,1139543212648317098),(1187,131945757810705),(1188,130853629149353),(1189,1139544862318485724),(1190,136354006204616),(1191,1117027414004408500),(1192,1071959527396835498),(1193,8781492451183856763022),(1194,3481963),(1195,11621966739224950030378),(1196,139104060407989),(1197,8781492448434943377550),(1198,1071952929991499918),(1199,76473487157030168680571050),(1200,94904919870141509616984090),(1201,13355929156954310008879),(1202,3416427),(1203,1139544861982597307),(1204,35063092006408789468790858),(1205,995415378779332754),(1206,1085497268072218825),(1207,8634076146023963771018),(1208,12282331289),(1209,83568722632727),(1210,1139544860908855483),(1211,1080943079768596527),(1212,1396207697866973206),(1213,14020088508102268911676),(1214,136905573990505),(1215,999917328870465671),(1216,8191349782456284315798),(1217,2744631),(1218,999917328870744214),(1219,999919527894032538),(1220,76473561178222231981219978),(1221,8855301946026721869968),(1222,74962293218737005958660296),(1223,1116998272785162392),(1224,626471413208682846405227020459),(1225,139104597278893),(1226,121510196502728),(1227,9298280542513307254996),(1228,999917326521548935),(1229,13872528070710125060121),(1230,8634112159971199967296),(1231,153522700935613372846294908942),(1232,136904768684149),(1233,864791196027125912),(1234,9187577558973267247304),(1235,824256598411174023),(1236,8670969634171382874251),(1237,1914089222441615402),(1238,232756908632441156741873614862),(1239,8486326530506415587462),(1240,17833685210871661313736710),(1241,136355885326525),(1242,134156726853683),(1243,1094477526070509718),(1244,1094477526070542490),(1245,869297544030929050),(1246,139104060383445),(1247,1139547611231781084),(1248,119311374540934),(1249,133605831188693),(1250,136905573990569),(1251,8154384215269987958920),(1252,118209782145162),(1253,1094498968359362743),(1254,4612231017210527285310),(1255,316941063208429076372567580701),(1256,4722848418613416312894),(1257,1071983718934585510),(1258,8634076146574324023500),(1259,130304812941480),(1260,15906349224),(1261,1441220604597878813),(1262,12765628835850292445210),(1263,1135037413930541228),(1264,120409141239986),(1265,8892402629997260972201),(1266,13356005721448725102666),(1267,9187564047074940551344),(1268,134702725243050),(1269,460566591502090734002978799754),(1270,287236849347507371761057022026),(1271,9335124487216131956941),(1272,1099011914909311159),(1273,136902151143596),(1274,1544768760739938326),(1275,8892402627248079167657),(1276,228707009282110),(1277,71939757254709658328088714),(1278,70729097265498520043225259),(1279,9187577559523492823249),(1280,8966176068551625236614),(1281,38689094494809606832078874),(1282,8486502191785355919560),(1283,38689094607401247119392793),(1284,999917878962176135),(1285,11806492703664705593373),(1286,8486502191235264479321),(1287,36574286196931022201487422),(1288,12618090917005437370455),(1289,16175161566),(1290,13208413754460270772294),(1291,71939609680746622754275463),(1292,1071984270166999209),(1293,1121527164602957993),(1294,1121529913046130869),(1295,15772475614),(1296,130306155282576),(1297,8781695141208057888968),(1298,1121530463808970968),(1299,1071986469457453099),(1300,1612413468148555846),(1301,891425031574052344718489616454),(1302,1949915),(1303,75264118773201901591347400),(1304,7932942225442216304793),(1305,15772401839),(1306,74962293209729256948105416),(1307,8781713157805590659276),(1308,190773858123838),(1309,1121528814205984976),(1310,67101987706701314438283398),(1311,100953275899619970961358928),(1312,16107184193),(1313,1396151622304153638),(1314,8892402621749313249456),(1315,9335137998014611202235),(1316,1035943925054292115),(1317,9335124487216131580074),(1318,8633918497494601515146),(1319,1053958323832209555),(1320,176480206962750),(1321,316950433158366405036788400176),(1322,34760417753075723381850126),(1323,626472622171621152804904214728),(1324,133605831123122),(1325,16175128798),(1326,76171219038350535755956428),(1327,9335151511563212128460),(1328,15089999637986056503336),(1329,316950432973840415854866948125),(1330,9187573055923462799573),(1331,72846562340433964538658987),(1332,12282159242),(1333,37783101309060161110409278),(1334,119861331779735),(1335,1053937981860438159),(1336,309520072839564486373655674928),(1337,576512433712513072),(1338,517286691759710441107412338424200550645786),(1339,134156726722611),(1340,1071984270166769703),(1341,13577380161132188532753),(1342,999917878961954887),(1343,1508765255978467402),(1344,1139540462862344379),(1345,8966117537150907105427),(1346,8523395679382683443335),(1347,1508769654561849426),(1348,32342566118351713927315536),(1349,264950604278852041718247383122),(1350,4722929484504475615261),(1351,16711688364),(1352,1950129011758170160),(1353,316946806196426609613286752326),(1354,76171182144862937690120394),(1355,1139539913509036205),(1356,27506272508045244336586758),(1357,198463056855046),(1358,1544798451580813394),(1359,34760602292582301121052759),(1360,999920078253801659),(1361,9335174027361318961352),(1362,75264524673637914204881096),(1363,999917878961684563),(1364,8892402629447505019053),(1365,96218677321870),(1366,1612345848116297815),(1367,103366642786331),(1368,999917328870269063),(1369,8781713157805590683853),(1370,1949911),(1371,16175128791),(1372,1581072),(1373,139103053611165),(1374,200664362090536),(1375,999917878961135687),(1376,73148203422957272563351750),(1377,1085494518957662409),(1378,9187573052624927908041),(1379,12618090910408166268998),(1380,1085498367919333575),(1381,1085498367919333552),(1382,8966180598543021744346),(1383,1094504467595583690),(1384,3247018815225808371782),(1385,1139544311555875029),(1386,1139544311555596466),(1387,130307833028746),(1388,120960977551514),(1389,15973703895),(1390,1058473471284658342),(1391,8523395679932775022793),(1392,136902151078056),(1393,133602609111139),(1394,1071983720075436198),(1395,1099011915781652655),(1396,1139516821147566234),(1397,8523395679932774531207),(1398,73146911988722182323912850),(1399,8929066404872709161106),(1400,76473450479736795956920521),(1401,1139543212648243404),(1402,1396214294936739862),(1403,8965959886421984624774),(1404,1058449279075721355),(1405,73148203431966121018425546),(1406,73148646126798443791212718),(1407,810745251451175057),(1408,1058452027854921882),(1409,986406528444915883),(1410,73148535482366097423524041),(1411,70730351792736861997449354),(1412,599233709365916789913845137612),(1413,1139514622124392616),(1414,8966117537701804040339),(1415,15772475611),(1416,8191327264457543041159),(1417,71939646596776408078729384),(1418,1139544862318362829),(1419,8929061901822569136274),(1420,1089998115900416135),(1421,1121528814004502732),(1422,136903762043084),(1423,8781695141208057913558),(1424,9298280542513911234761),(1425,12684984488),(1426,11806492736650255777851),(1427,14295900304),(1428,1139513522210095274),(1429,1139547609687875765),(1430,8929070911221921120426),(1431,1090000867967975594),(1432,38689906390261073732845630),(1433,842273746773524627),(1434,842273747780214938),(1435,15772475607),(1436,1121528814340243625),(1437,1139547611097555113),(1438,842273747645841542),(1439,14314966168713455632424),(1440,1121529913046409394),(1441,8966176069101918019757),(1442,9335174031210750632136),(1443,8892393620597372199057),(1444,1085495067303846033),(1445,981890284097585215),(1446,968374537145409671),(1447,1135012671428460607),(1448,9335174031209609765079),(1449,1441220604597878837),(1450,8191340771957957787802),(1451,1094478076094898330),(1452,1121529911972421813),(1453,626472924476854018960980017339),(1454,1139544862318100653),(1455,76473745663681218024734920),(1456,76473745663681217957617864),(1457,8929070911221920907410),(1458,1139544861915447469),(1459,14020088512500852293692),(1460,139101174472872),(1461,995415378108162204),(1462,1842034374364004401),(1463,819750800968704143),(1464,121510599155912),(1465,1071983718196101225),(1466,1121529913046376658),(1467,1121529913046393045),(1468,8966117539350199099539),(1469,8966117537701803770003),(1470,1085498367650955433),(1471,851282596369686674),(1472,1085497268072095913),(1473,1094477525197996179),(1474,9335169527061703000269),(1475,626472622208523650349258932396),(1476,12618090910408166268950),(1477,8965964399367460831366),(1478,12802319643320634392602),(1479,11437373172956054994969),(1480,9335174031760506552529),(1481,9335174027911947329752),(1482,1139544312226742453),(1483,2974031),(1484,7932964741790884364439),(1485,72846562326917117336223944),(1486,1139544858761240749),(1487,104575551798932480008347677),(1488,68613440138143526198296711),(1489,999917325112164487),(1490,1071985916481233065),(1491,846779546028163211),(1492,648596970684858415),(1493,1058448728716075162),(1494,8966189605742276329642),(1495,114852675792881974466011165),(1496,12765628835850359627802),(1497,1058448728715903115),(1498,1747432393037717551),(1499,1819489987075645487),(1500,851283146058317978),(1501,102816485294234),(1502,1139531114798727325),(1503,73753441096014583238639762),(1504,133605831155925),(1505,1139513521471725722),(1506,8781442908838572466311),(1507,1071984270166769763),(1508,8892402596457995182222),(1509,1058449279075868826),(1510,1094503917571219669),(1511,8892402596458196713614),(1512,981904030141407378),(1513,1139544860908757171),(1514,8892402596457726746766),(1515,8781695141208057569449),(1516,1630361895557619754),(1517,36574175471422336863297558),(1518,1094478076094881962),(1519,8781708649257623699594),(1520,38689094494803559316799526),(1521,1121529913046163637),(1522,1040428282691272873),(1523,103366643761299),(1524,8892402629995650326701),(1525,614091106047866526267778638024),(1526,9335052420824927109274),(1527,1103514961828012178),(1528,106115154411688),(1529,8191327264457341853834),(1530,39549218670828435062730467064169291798),(1531,12953510060),(1532,995413179554291858),(1533,31133455732201210788495382),(1534,8781690634856295686279),(1535,15975159617400802197518),(1536,13356577678601401155658),(1537,114912589840528),(1538,788223404620783751),(1539,1139540462124204220),(1540,9298023808193931870364),(1541,9298023808193931911324),(1542,1139525618113028267),(1543,1085496717980590253),(1544,6936818041062713122950),(1545,8966135548799832473746),(1546,1121496924408742032),(1547,1067475718978773158),(1548,8486502191235264069766),(1549,69521425968616430548181126),(1550,589330187723269991831885406374),(1551,1017933926738837618),(1552,73147133372170714242826386),(1553,1094498968963571893),(1554,8892127876879786115216),(1555,128646820257835),(1556,1071985366658310313),(1557,11806492703664504176669),(1558,128655343083563),(1559,1630427866859126826),(1560,111225898316026438285582384),(1561,1441214007528054831),(1562,1121528814205984944),(1563,8781690629910171271334),(1564,74962293209714411527602344),(1565,1040449725651321031),(1566,1139547610761617589),(1567,21542993982),(1568,9335151499467107565724),(1569,5132053817913626334644123978662043),(1570,13651113095329265180727),(1571,1071985915339841611),(1572,1878064824006098994),(1573,1085495069049110694),(1574,1094495120403939478),(1575,1139544862318485692),(1576,1049460773398061206),(1577,38689574254288856049762330),(1578,1085484072456257681),(1579,4908912643605202259445476209877192),(1580,16108036313),(1581,13355929156955920621615),(1582,1094503917571219657),(1583,12359597778953730048014),(1584,136349643120727),(1585,1612345848116207654),(1586,9298276039463032807607),(1587,1139543211641372845),(1588,136353804386393),(1589,1949851),(1590,8597218688323234226386),(1591,1071984816164249742),(1592,129665079103057033033113629),(1593,69521425955105635021537414),(1594,968376736503939206),(1595,76171514199768713148104873),(1596,1071959527463968907),(1597,8634098642579275219111),(1598,6899870505321450553478),(1599,9298158927726081425501),(1600,1085473625149415592),(1601,132504104632497),(1602,1139545409590984885),(1603,119311374590104),(1604,1080994218401956011),(1605,9298276039463032750258),(1606,73146875099735434166681735),(1607,9187564047075276169392),(1608,15503909039),(1609,13208386729564038815782),(1610,71939831077705953421156518),(1611,1949839),(1612,136901480054956),(1613,119860794843274),(1614,16711606444),(1615,1094498966211616915),(1616,133602945056915),(1617,76473708765689468830515373),(1618,8781442908837834277003),(1619,74962256325246109491724454),(1620,130853696299174),(1621,1067456478330634413),(1622,11142112669538808283153),(1623,56826413428426639160983694),(1624,842273747646120104),(1625,1715935237420761138),(1626,13872528070710125273191),(1627,1058449279075877039),(1628,1090000867967713355),(1629,1094478076094898346),(1630,6936818042713054355603),(1631,9335169527061367193780),(1632,76473708765672976156090523),(1633,76473708734137883092770989),(1634,8154424767462272884882),(1635,626472622319213125292392939692),(1636,76171182144862937689759914),(1637,284758551638698846532672381015),(1638,999919527893614667),(1639,40378910957826702094111176657683841050),(1640,8671010152272834715817),(1641,11437499273745889943574),(1642,1139513522210095258),(1643,1094495120404078731),(1644,73753441168057331587858579),(1645,12684984487),(1646,851280946833752214),(1647,106115154477228),(1648,13245041494491788525582),(1649,34760565385583354886971479),(1650,14630608971),(1651,102266795712559),(1653,72846340961487379959759016),(1654,1139516821147631786),(1655,75264524642109965081100456),(1656,1071953480081825831),(1657,9335174030111037423789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2571237,get4 s2571237 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2571237 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33a61be8383101d 0x33d61bc837f101d 0x270c40784e718d9 0x1954674835716e2) (w 0xffc2608493130e 0xfc31e874a96e3 0x1a5601f869499ef 0x26d267cc077041d)) (q (w 0x17f452184df0b9e 0x26d640e88770df2 0x292a67dc26b15a9 0x96414e4a4b8362) (w 0x33f62f387ee84b3 0x1d6a67fc5e30fdd 0x30ac3be4d0180ca 0x30ae0a1813b0f86))) (q (q (w 0x184a622c3ef1889 0x1fd201ec047007a 0xf341e5835d071e 0x25dc3a887c88c27) (w 0x9260c882488ea3 0x25de3228643100d 0x340e176829f0411 0x341618981af1975)) (q (w 0x2f22683c26f0b8d 0x5444c74bc980e6 0x18f41eb8a52931f 0x2e365c6847c9a13) (w 0x832685c173182d 0x20dc2fe4d0d82d2 0x29861838a60906f 0x1c9a687c1e10d7d)))) (q (q (q (w 0x8d40a94b6d96da 0xde45114d11845e 0xde41b54d1389ea 0x4600881649a2b) (w 0x59627b8c6f194d 0x82a68bc1ad1939 0x12441b54d198372 0x234a572cae509fe)) (q (w 0x2554297406d80da 0x346e0ff8c7c91a7 0x347661a81d911e5 0x347e11b823102a5) (w 0x1ba2690c44b14c9 0x944144d238456 0x185c693c7391a4b 0x173452c84089a53))) (q (q (w 0x186c294847c9a57 0x22543698a748a53 0x18ac5658aba94eb 0x2b2c4494d2d8ace) (w 0x34c6634882c9a5f 0x34ce0cd81551209 0x192a208c4110bb9 0xfc69246718ce2)) (q (w 0x34de01286349a6b 0x84469ccc3f0689 0x34c60128d309a77 0xd024b0c03f12c1) (w 0x177c3144c3f987e 0x34fe12d86949a7b 0x3506350869312c1 0x65c2bb83fb1851))))) (q (q (q (q (w 0x32d63208cb49a87 0x316a6a2c21b0661 0xdcc2844d47898e 0x185a284c4df09c6) (w 0x137a571cc5b15c6 0x130c2494d49899a 0xfc0d083fc9a97 0x24ce01f893287fb)) (q (w 0x10462da84110b71 0x25b26a6c4cf05c5 0x18a26a7c57513a6 0x28413a4d519126) (w 0x35562f286289aa7 0x15646abc5730b49 0x2b7426a84fa9ab3 0x74c0ef854895bb))) (q (q (w 0x169c2b48b1a9ab7 0xf6c62a45698b4a 0xb6a62ac5691637 0x2d4c2ec4d5d8342) (w 0x8fc0a945d98c32 0x941984b538486 0x357e14586268663 0x357a6a1c2371a85)) (q (w 0x13242dc4d5f851e 0x358e5658c069ac3 0x65c0b74d658b4a 0x359e1338ad482df) (w 0x17f430184170bb5 0x2af655e85569ad3 0x169a6b5c3a70aad 0x14226b6c50d07ba)))) (q (q (q (w 0x258a284c64d0dea 0x6844cf46f5871e 0x267e03281f092c7 0x54a6b7c1db065d) (w 0x6a44794d718636 0x3f60da80fc9ae7 0xcba0ebc1d7024d 0x35d617782f503aa)) (q (w 0xbc26bbc3e51a0d 0x20cc4014d7983b2 0x22a45464d7b86ba 0x32cc5b34a8d8f86) (w 0x9bc3f785d107de 0x24046ba4b67849e 0x1f745468b671967 0xc2c261812d11c2))) (q (q (w 0x1f0c43e813b0efa 0x1e42546c7f30fe2 0x5540f68b67841a 0x15220f6c21100b6) (w 0xd7434e45638ac6 0xbd26bfc6f91afb 0x36060db82f11812 0x30d2038c1b700e1)) (q (w 0x158a6c1c1e103b6 0x8643a145638362 0x89410f85d89b0b 0xf9c1f786a10e72) (w 0x87e4e888290e86 0x256c10f8d810fd5 0x1f741858d850f22 0x130c096877d11c2)))))) (q (q (q (q (q (w 0x17dc43e81330276 0x22a43f987c3151a 0x2a3415c81410eb6 0x1a84474421f8286) (w 0x18f43f642259052 0x6a4117820a8bb3 0x36062ef874e951b 0x2aec1ab85650c55)) (q (w 0xc7418c81529b0f 0x32ae18e8caa9b13 0x362e0af835d1065 0x35e24fec9fd05d9) (w 0xb1c0a94d79863a 0x9e26c7c26b1b1b 0xbc40e08007057e 0x1aa41a24d919af2))) (q (q (w 0x1f0c112875a9b27 0x15a26cac7910282 0x2d740e985e91ac6 0x18dc18e8d7905e2) (w 0x54c18c8d908ad3 0x15a46c782c70ab2 0x358c61e8d8c9ac7 0xb1c6c445698ad2)) (q (w 0x19143f6856905de 0x18dc10f812d0f86 0xc7463345699b2a 0x15a445f8d949ac7) (w 0x13c29e8ad68ad3 0x363615c856895af 0x54c1378d79197d 0x54c6bcc31d05de)))) (q (q (q (w 0x87c09682b50556 0x87e6c685690c6e 0x15a64058d7b0ff5 0x87a405c14d1af1) (w 0xc2c404421f8402 0x13143e948098f06 0x361210fc21f1af3 0x1ec43f9875b05fe)) (q (w 0x29446154d7b90fa 0x13cc3d8875b0432 0x1382528c21f0f22 0x1fa41ae815f19c2) (w 0x15644338a3b0a02 0x57c62f85389857 0x25844778c4498bf 0x35345c887ef0b9e))) (q (q (w 0xf4462f87e90a16 0x258c3f585591856 0x130c17e87dd01da 0x1fb43be80650432) (w 0x191409d87a30eb6 0x1e446bd8a510f62 0x50410f87d309e6 0x23bc45f8a5091df)) (q (w 0x1a52477c7c30282 0x288461a4961849e 0x29461958c6692c7 0x1df43ad82fd1b09) (w 0x1e443d8813b0282 0x22fa10fc21f09e6 0x87e477821f0572 0x300a1e0c5650781))))) (q (q (q (q (w 0x15246ac88ef9596 0x1f0a615c6370ab2 0x7d210fc4c5043e 0x32c466a4c678336) (w 0xbdc0f24cd582a6 0x35ee001836c99c3 0x17fa6c2c31d1685 0x29ca6c6c5610656)) (q (w 0x28626c7c6430436 0x1faa50cc637032e 0x18dc5724d9199ca 0x2f7e31b8bde95cb) (w 0x28526cac4c30f41 0x5dc0044d9786ba 0x57c6314d9989a2 0x366e6be87f698c7))) (q (q (w 0x16e26cec1a117b1 0x243a6cfc25b07de 0x7540de4da180d2 0x21826d1c6370a8e) (w 0x36962e185c50142 0x369e2e18d530b89 0x3be07780f10c9d 0x54a6d4c3e5092d)) (q (w 0x57c6494dab83a6 0x36be1928ca29b5b 0x36c6177831302a5 0x36ce0a883211205) (w 0xa1c6dac2910b89 0x29e62858a789b6f 0x1d6c3c480651081 0x87e0a1821e9083)))) (q (q (q (w 0x2e0229fc1a10a7d 0x7645674db98ab2 0x2f043a74acf975a 0x36be0a88dae975b) (w 0x36ee2b985590379 0x1ac26dec3131685 0xd542394dbf9782 0x370e27884d09b83)) (q (w 0x37164db82b318ca 0x371e3de81a11009 0x13ea46dc26511b5 0x241b38aeb18b2) (w 0xbc4136829f035e 0x215c6034aeb85de 0xc942b3823d0b52 0x11403d8d6702a6))) (q (q (w 0x11631c857503a2 0x11ca38cc8290e31 0x11241bd84ef15a6 0x2e7448148578886) (w 0x2d961928b64973b 0x110c224837b08e5 0x372e28187189b93 0xc942b085ef16c9)) (q (w 0x253c49885f08bdf 0x15046b38cde8be3 0xc5465d857f1b7a 0x90428788f29263) (w 0x93c571494f829a 0x27e41fe873912ca 0x20ec3744ae39052 0x1d1a6e6c21d1077))))))) (q (q (q (q (q (q (w 0x34140a94dcf8aa2 0x2a5457d4d058012 0x221cac355072a 0x25ec3f14a958376) (w 0x2bee2b785a88fc7 0x236c03d82b31915 0x374613786391426 0x87a016c1990059)) (q (w 0x79c3a841998972 0x12e62ba89f6843f 0xb723a8c579159d 0xfc16f42dd807e) (w 0xb8601f82e085bf 0x213216dc03f05b5 0x15dc5e4484d807e 0x14e625f853893ef))) (q (q (w 0x348a567c5751ad9 0x7446d74bc98c8a 0x17be0a885ee9a47 0x25a411c5791045) (w 0x191442140978132 0x254648689509087 0x202a618c6411861 0xcd4474480b82a2)) (q (w 0x328e0a88ca291d3 0x2e3266ec1d519b9 0x9cc66c4b8d807e 0x1cd619d873499b3) (w 0x280a6b6c33b1b1d 0xcec3b14a03807e 0x12ee25d86128ec7 0x1cf2309c33314e5)))) (q (q (q (w 0x12fc6c5473d807e 0x1c2601f8708897f 0x210235dc4bd0d75 0xfc6694841807e) (w 0x210e19a884294e7 0x2ec2038c57b00e1 0xfc6ae44bd897a 0x334e32188e89763)) (q (w 0x294a309c6430c25 0x8fc62a4a538c7a 0x12fe19d84be98ab 0x317a696c32b1a59) (w 0x156c1ca4c5f8676 0x357602484b4872b 0x362e1dc83b50b51 0x2d0c17781291b89))) (q (q (w 0x9bc5fb83490c72 0x10741aa8b069b1f 0x15fa583c96f0816 0xbc431c8a6f15d6) (w 0x54a537c85101a6 0x15046e14aeb83b2 0x42408082a71a56 0x9bc65d82ef0252)) (q (w 0x79c2bf4daf862a 0x374e0e981c09b87 0xee453788271301 0x17c465f84d50c52) (w 0x29be18a82a901a6 0x40400481770afd 0x26dc65d82ef0096 0xc5431c8a6f04de))))) (q (q (q (q (w 0x1146514dd581a6 0xc5446d8cdf029a 0x348c5fb4dd79426 0x376e01f89cc9bb3) (w 0x1fc440c86330bf5 0x1fc08b86148bf7 0x1c5c3868665112a 0x3424032858d14e2)) (q (w 0x79c408875b0f12 0x1fac08bc5510ba2 0x1d6c3be85fb143e 0x1fcc2e881e71022) (w 0x31843f781450fe2 0x1fb409f81430fa6 0x185642087ea8bf7 0xfc182855115c5))) (q (q (w 0x18cc50f87ea8c67 0x1d2440e86031032 0x17ec6c787b1007e 0x1fc409f877d0fda) (w 0x1fcc3e9814318c2 0xe2c25a8ce48bf7 0x10cc3648873079e 0x243e9806506ba)) (q (w 0x2b409480cf0192 0x284c3f581450eb6 0x1f746728a548c67 0x1c3654e842e8ccb) (w 0x25bc38bc0071ab9 0x42409c870d07ca 0x1f4c032835d0cca 0x18cc3f787eb0992)))) (q (q (q (w 0x1fa40a2875b1426 0x1c366ed87b08c67 0x1fcc3f785d10c66 0x50c63087f114b6) (w 0x23c2319c5fb0fa6 0x93c3ee8a2d00f6 0xc1439e83fd01da 0x37443f587b10342)) (q (w 0x1fcc2fd86331426 0x17ee09f877d03ce 0x1e24672835915a1 0x2164280881909f6) (w 0x1f743f584d507de 0xbb41cc8885053e 0x153c1578aeb02a6 0x31843f88315197e))) (q (q (w 0x204415487ef0286 0x213227dc1450fda 0x287c3f5863380ca 0x18d4341883b1032) (w 0x204427d87b1007e 0x5143ad81e70fda 0x328c46d8cde89f7 0x14042d4483b862a)) (q (w 0x137410883d11083 0x1941ae884d0a72 0x1f4c264852f0a9e 0x1be431a86830342) (w 0x21cc4fc89650e92 0x284c3f5803f0e96 0x296c3f448598fde 0x284c41d87b110b2)))))) (q (q (q (q (q (w 0x5143ad81e709f6 0x18ca27dc5fb0fa6 0x20ee01f874b1106 0x1942c786b50a71) (w 0x287c3c487e91032 0x79c408883b0fd6 0x173c698483b8eb6 0x1b1c21783e50b86)) (q (w 0x1ec3f4835d0e92 0xfc41d87ed14b6 0x13ec31c8daf0f62 0x1fc43e98c610bf6) (w 0x2baa27dc1450286 0xc5465f8ae9055e 0x1fac50f87e88bf7 0x13ee15984fa9077))) (q (q (w 0x1fbc3f988e10e75 0xf5c29c48598fe2 0x295640c8718910b 0x7842b84a719176) (w 0x1dfc07687de953b 0x2b8e01f87b095a3 0x1ec412781a905d9 0x2064264803f1112)) (q (w 0x1fac3f485d1139a 0x54c3f987ef0fda 0x1fc41588c690552 0x222627d8791055e) (w 0x34c60b9857d194d 0x1e4415784d51112 0x27343f7488989f6 0x28cc44449cd8fe6)))) (q (q (q (w 0x982444c4fb0f22 0x1c343f740018002 0x1fc463483870fe6 0x98644482af0286) (w 0x82c14f812b05d5 0x235c0a981d9120a 0xabc11c85770552 0x1c3627d82610f22)) (q (w 0x2b8c4e685690fb1 0x1574482815518d2 0xaa446b815303b2 0x1c343c882390aee) (w 0x13ec1308143055e 0x235a130c26114b6 0xd24130451f8a3e 0x15a62bd854684c3))) (q (q (w 0x18e43c8890d18c9 0x1fc453887ec8e1b 0xac43ecc7b1007e 0x7f413084fb0e1a) (w 0x3192130c4fb0f22 0x1e42386ca1309a2 0x98427d88899102 0x241640887ec84c3)) (q (w 0x206441b49cd828a 0x1fb43f887f30ba2 0x20de13080590fde 0x1ba4387881d0bf9) (w 0x134446d8c8a8e1f 0x36f45fb4a7184de 0x1c3a538c83714e2 0x319441b470f8a06))))) (q (q (q (q (w 0x29c65388a3309a2 0x2ebc3be4c658f62 0x4642a8813f11c2 0x1cac39c85fd0b9e) (w 0x984632803f1052 0x1fac281883709a2 0x2ebe3f687e90fe6 0x1fc2632c0ed0979)) (q (w 0x5646a44baf975e 0x1acc1a7864d0dc6 0x155422c84570bae 0x20646e581c70bfa) (w 0x1cac3f481530eda 0x33dc46f88311052 0x56629187b10b56 0x1b4416e8a77173d))) (q (q (w 0xaa40ac44578d26 0x98402c82af0562 0x2ebc41b8a330f22 0x1fc43f987ed14e2) (w 0x1df408b87ee82b3 0x56450f81450fd6 0x45e3f687f30f22 0x135408b82af1a61)) (q (w 0x341208bc159143e 0xabc46d80d5019a 0x287c31c857d1b8a 0x1fb430a87b088b3) (w 0x287c0a289cd0fe6 0x56408b84590f22 0x4fc0ac81fd04c2 0x566341884c822f)))) (q (q (q (w 0x1fc222ccadf06ad 0x112c5534117822e 0x132402c882d1662 0x1fa43f787eb0ba2) (w 0x98406981171426 0x45c52d87f10fe6 0x3b449b87dc8aab 0x6841fe873d049e)) (q (w 0x1fcc3be87eb060a 0x284c3c884d10f62 0x155408b870d04c2 0x98608b8a5b027e) (w 0x9822aac6d90979 0x1e4208bc1171102 0x17bc5fb426189f6 0x175e08b826114de))) (q (q (w 0x45c2eb89310c71 0xabc6518bf08baf 0x375c6d745ef862a 0x12c5248009019e) (w 0x32ec26882ef0b9a 0x17bc509863904de 0x175e08b83150bae 0x17ec575812b195d)) (q (w 0xc5415482af197e 0x17be2eb8117069a 0x134456a81a919bd 0x17bc519826f1976) (w 0x175e08b83150bae 0x1fb43ad88191b99 0x175c3c88ae3028a 0x17ee2648d968bdf)))))))) (q (q (q (q (q (q (q (w 0x185615885d70fb1 0x2b8a386cc1d0411 0x372c3f447d98bae 0x1fb43ec87f1106f) (w 0x1be453e84dc8fb3 0x1fbc01f84c90e92 0x1ec43f487eb1032 0x185451987d90896)) (q (w 0x1f7246dc5d70bde 0x1e241ff83591096 0x34c0a28443088e 0x1fac01f88450d7a) (w 0x236c2258a330f62 0x1f642f786150bae 0xabc02245d78fda 0x45c27d80d31bb2))) (q (q (w 0x175c44087910bae 0x287c6ea8260808b 0x1d6a08bc117008a 0x1a0c0a289cd0c66) (w 0x1e443d8803f0c6a 0x11426b81171076 0x11452d804503fa 0x171c2118dc8808b)) (q (w 0x100c5868271019a 0x5f60be89b6822f 0x1aca130c4270b8d 0x28458b44fb94c2) (w 0xc7466a45d7854e 0x1cc0a445ef85e2 0x17bc0d78cd48c2b 0x11c5e181488bdf)))) (q (q (q (w 0xbba319c13900d6 0x2db46b447d9967a 0xfe61fc85c69077 0x236e0db826d05e9) (w 0x1f02537c4a90925 0x1d924eec7c713ba 0x1d44284a71827a 0x89619a822494ef)) (q (w 0x10341a9841b18e5 0x2a9e1f78d6094fb 0xd5a53eca7d1831 0x292460c4a5794ae) (w 0x25140ea8ca295bf 0x4ec4704b6d9b76 0x2f0e1d7839a975f 0x1c4641486a10e21))) (q (q (w 0x2fc64a281d51b75 0x1f6402780070969 0x2e9c3ec4c1d8732 0xbc402388508fb3) (w 0x31ce3118d2e974f 0xcb25e9c28917a5 0x27464f4cd58516 0x33de2108a04993f)) (q (w 0x12ba682c4c917b1 0x2e9c60e4d2f9386 0x58612a8160974f 0xb7a12ac005162d) (w 0x84223486590ca 0xfe62f283f8983b 0x352613884030b99 0x128a6aecaab05a5))))) (q (q (q (q (w 0x43425a44a384da 0x33460d44b5800e 0xe5e1cb848e9837 0x2a0a6b0c1a105bd) (w 0x272626a80091392 0x225a1cbc39713a9 0x225e63a826f020a 0x290a541c4c90e35)) (q (w 0x106c4ea4c7582be 0x2dee0658b7a9b1f 0x203a53dc22b14f5 0x29c014480f9876) (w 0x1712014c0dd01be 0x2c7a053c9c51346 0x62c63b40df8a16 0x62e677850b1896))) (q (q (w 0x17224d1c253121d 0x2a22e4c41d084e 0x156451b40a9812a 0x201425e87e69877) (w 0x11ec3f187e09897 0x9444a86d31896 0x6c00b84468fc7 0x2144223836d002f)) (q (w 0xfc592436d81a6 0x365e09e875a964b 0x2e3251cc0251471 0xe3c01280ed060a) (w 0x36ee03289ac9b5f 0x9401f8961199d 0x333e0d08dae92c3 0x36be1a88353095d)))) (q (q (q (w 0x289203cc01700f1 0x57c33f4dbd8bc6 0x66431c467f804a 0x133c1dc8d2e9b8b) (w 0xed45224d2f959a 0x9462987ea948b 0xed41dc8a3498a7 0xebc6ad8a44946b)) (q (w 0x1fac2a887ec9b9b 0xc1407689609ba3 0x3756201827492c3 0x1e426ebc15b0535) (w 0x2643944ddb83fa 0x131408f836c9bbb 0x25ec43f84bc9bbf 0x378609f84b290ff))) (q (q (w 0x378e30684e70b85 0x170c2e282bd1ba9 0x378c2204dd58566 0x18d43548b249bcb) (w 0x21f43e18025007e 0x154437a4de19bc2 0x37a61c789e49bcf 0x304a6f0cde10fe5)) (q (w 0x37ae5bd844301a6 0x22e645c89770f91 0x34c0878d7b088d 0x27443f5410f86da) (w 0x1f744bbc49b06db 0x37b61f28d7b917e 0x1b4c3f58c650ef9 0x9401f8c6593f2)))))) (q (q (q (q (q (w 0x2e326f8c8bf1bdf 0x33940d080ed05fa 0x37ce01287eb0efa 0x1df26f8cdf10fb9) (w 0x126c6f84df581da 0xf9445f89769be3 0xfc25684ab08b2 0x11666f08df10fba)) (q (w 0x37ac1f2803f1af5 0x116616a845909a2 0x11624bbc23b159d 0x1aa41a04459898a) (w 0x1f0c3be82fd0c6a 0x22e26bdc025007e 0x35ee22c8d7b1426 0x37c62ac85731595))) (q (q (w 0x37c43f688191075 0xd041a282f90422 0x1cac3f8860f007e 0x287c31a88290d52) (w 0x22fc22c803f0b56 0x12b425583570f86 0x11666bd80251bc2 0x133c1dc8ad30961)) (q (w 0x131422c4829959a 0x20ee1a88b6a88b3 0x1df2566c0d51621 0x273e012803f139e) (w 0x34c31c84eb088d 0x111c145854289d7 0x22b41fc84e71882 0x271430684eb10c2)))) (q (q (q (w 0x1712275cb7b0bbe 0x13ac268810f10c2 0xb5441d85df16f6 0x1ca2275cde108b2) (w 0x134463685c50806 0x13ac55d851118a2 0x11642ef860d05aa 0x14d46af44eb9bc2)) (q (w 0x34c17182c90c72 0x15cc471832c8a87 0x31044d289950516 0x287c2ef82d51076) (w 0x117c2a14729883a 0x12b455d837d18a2 0x13ac50f8c6d0e52 0x11642ef860d138a))) (q (q (w 0x377443444599bc2 0x131422c443d887a 0xc84087827488b3 0x100c2e28ad31882) (w 0xb5452d84d10b86 0x43e41d8de108b2 0x37aa13ac8bd1bdd 0x1f72275c44109de)) (q (w 0x43e087849b04ea 0x43c13ac13f08b1 0x30e40cb85a8821f 0x20ec60385439906) (w 0x43c2f389b30c3a 0x2812087c4591bc2 0xdb43ee44eb89d6 0x22f4275872987ca))))) (q (q (q (q (w 0x43c16a803f0936 0x1e42087c83b0c72 0x9d408744eb984e 0x9d611e85a8821f) (w 0xf943ee88bd139d 0x284c41d8829140a 0x4fc6f0810f0936 0x1112087c4c508b2)) (q (w 0xd5c20e8441087a 0x13441dc851109ce 0x54c5b48b650bfe 0x18344e28dd5057a) (w 0xb5422c810f0bbe 0x37cc3e1410f9bc2 0x126c4408791087b 0x20ec4148a34888b))) (q (q (w 0x116422287dc88b3 0x378408784210962 0x170c0d08c2e888b 0x22041f285cf0f22) (w 0x27e44e8882d12ca 0x943f58ce5007e 0x43c225849b0fe2 0x12b457987dd117e)) (q (w 0x11160878de1088a 0x9401f849b18c9 0x265622288b909cf 0xf9450787130d29) (w 0x273c3f480ed05fa 0x1fc43e1877d0fda 0x20a401288b9007e 0x1114225849b132a)))) (q (q (q (w 0x1a563ee810f1bc2 0x34c12788470f45 0x173c4c085c7015a 0x126c4e8882d07ca) (w 0x1fc401287eb007e 0x20de62e88368e27 0x1fc43f68abb0e26 0x22e4087844b007e)) (q (w 0x378434a84ad088a 0x111626287dd004a 0x6040a9823d1871 0x25542f386f5157a) (w 0xc0c18086d71882 0x3b45c684bd05ee 0x13ac67283a10772 0x1fac41d84b10efa))) (q (q (w 0x126c44087911026 0x111408784210c1e 0xc0601285811bc2 0x11cc52282390331) (w 0xc0431b883b0962 0xc06222810f0842 0xc0213ac56704e9 0x139a180c445027e)) (q (w 0x1c4a181c301117a 0x22f418184ad098a 0x3784087844b0602 0x2bcc25684588603) (w 0xfc4148a548607 0x1fb445e87f10896 0x378408783010606 0x20dc55d43a1804a))))))) (q (q (q (q (q (q (w 0xc0c45e87ed0742 0x112c01f83010fe2 0x1f740128de1021e 0x134421b81fc8603) (w 0xb7412788ad0b8e 0x1b6c0d0865d0f22 0x339407684bd171a 0x942ef87eb0efa)) (q (w 0xc0e076845685bb 0x310417b849b05b9 0xc046f085df0842 0x378455d87dd021e) (w 0xb76087830108c2 0xb7c2e38c710d35 0x238c0a9819b050e 0x219c2b985190a92))) (q (q (w 0x9407682f70bbe 0xe8452083408743 0x1f0c07684570d42 0xbdc2ef803f0efa) (w 0x9418143a1804a 0x20401380a48607 0x27343ad878900ca 0x3b43c887ed028a)) (q (w 0x1df4181866b0cc2 0x2042628a328103 0x7443b681530302 0xe8419085df16ca) (w 0xebc3ee82f708ca 0x12c462083b50772 0x37842ef84210936 0x2aec16e810f0602)))) (q (q (q (w 0x3784087830108c2 0x29601287428103 0x22d440686430f9d 0x60627989d0821f) (w 0x5f216ec85513e1 0x220bec9b7183a 0x57c3a94301912e 0x131444043038eba)) (q (w 0x10de135888c8743 0x982222c0fd1715 0xbba130c357083a 0x2f1221bc2f1086e) (w 0x213c526445782ea 0x5dc06a89b689cf 0x3ee07d80088cc3 0x19ae65d8b570096))) (q (q (w 0x36bc25783b517d5 0x2adc26889c30aee 0x6060c087b48d2b 0x60416e872d1bd9) (w 0x43c35883e50d2a 0x13444e180810936 0x2043d8410f956e 0xb7643e836c8303)) (q (w 0x1a5601282250eb5 0x170c30285a916a6 0x2f8c16e83e5140a 0x1e443e1887d09a2) (w 0x36bc1d0849b0e5a 0x270c25783b9076a 0x43c0c08ab709a2 0x9bc5a042dd898a))))) (q (q (q (q (w 0x36bc16e8ddf0d37 0x2adc268810f0302 0x93c429410f8966 0xf943a485cd10ee) (w 0x13443f487a306da 0x43c3ee42dd804a 0x1112087c4b3027e 0x1fca07dc0fd01f6)) (q (w 0x198433540fd9ba2 0xe3c3c48dba888b 0x943f587ed0eb6 0xbc410f819b0cd7) (w 0x1ec43c880f7027a 0x4943d884450e5a 0x43c25980811922 0x87e259813f0fba))) (q (q (w 0x19aa0a3c147059d 0x2e8a222c7ed1022 0x3dc4cc466b81ee 0x49407d46b1898a) (w 0x20425987b10d62 0x2042bf8ab48103 0x1afa040c10f043e 0x43e1a0821105ee)) (q (w 0x87e1dc83af114d 0x322a389c41d19ed 0xbbc17a83170a82 0x280400b866a8e87) (w 0x28143a185c10a96 0x3dc09d863908e6 0x12bc1dc83af0e26 0x36bc0c084b30e26)))) (q (q (q (w 0x5e26280811a5e 0x1d0e20e84271a0d 0x203607b812505e1 0x4e40048125012d) (w 0x1ea2335c0f70cd6 0x86c41bc7f702be 0x19ac02d81f503e2 0x1e44406819b0376)) (q (w 0x1f0c01286350d06 0x2692406c87d0e5a 0x203242aca050b76 0x60410f84b31426) (w 0x36bc6978713095e 0x17643f9480d8102 0x12cc09f880c8bb3 0x2d644e282c8901b))) (q (q (w 0x2032453c41d084e 0x15cc6e6480d898a 0x152a45ccc9d116b 0x215458680d5152a) (w 0x4844dc454b82fa 0x152c34d85411976 0xee46d784b30c72 0x12bc45c821f075e)) (q (w 0x5c697880d0e86 0x158c64e41218102 0x12bc1d781210c6e 0x20400b81810e86) (w 0x943a44017901a 0x1a440568af48103 0xf9431a89810b9a 0x486012849b13a2)))))) (q (q (q (q (q (w 0x1fb2257c0250c25 0x376c01284b39ada 0x2adc3e187f1098a 0x126c16e454b8f46) (w 0x295c2bb87dd117e 0x2b4c25883b51076 0xb762a5801709a2 0xdb41f28a0d1b95)) (q (w 0x22fc3f887e90fda 0x20ec3ee84c5004a 0x22a424d854b05ba 0xdb6414801685bb) (w 0x2064352815f1369 0x1fb43f888430fd2 0x1e4422c87a3117e 0x5c3898a330962))) (q (q (w 0xb7641d82dd06da 0xb72087c10f0689 0x1fc216ec7c3098a 0x1e4452d80250966) (w 0x1faa22cc7a303fa 0x22fc25687dd0242 0x116416e84d1002e 0x2ac433541218f46)) (q (w 0x2be431c8a010dda 0xc7c07b82f105de 0x5c16e81810242 0x3ea090c4c50f86) (w 0xc7c090872d0d62 0x4860c0801705ba 0x22f423987291409 0x7f444087130286)))) (q (q (q (w 0x2ba216ec1210936 0x51409484450336 0x1fac4e883e510ae 0x1e4431c849b0fba) (w 0x240a222ca5b117a 0x111222cc31505a2 0x5c0c081210286 0xee42a1444585ba)) (q (w 0x15fc67d84b1076a 0x5c31c84d10e26 0x48416e84450967 0x259a16ec83b0302) (w 0x150429a8ced0b7a 0x14d60128814888b 0x1fb44e6870f0eb5 0x22f43f881450fd2))) (q (q (w 0x31042e78a131466 0xb741b6844515a6 0x4840c08639062a 0x1314090813f002e) (w 0x185409c412180b2 0x26942328a6d05bb 0x134456985c31886 0x177c0c0888103fa)) (q (w 0x111600b81211076 0x18cc004806f0291 0x310c0538a6d0272 0x15d403d87130b86) (w 0x60431c883b0bbe 0x229a2a1c0170242 0x2374044454b8842 0x5240a98249032a))))) (q (q (q (q (w 0x177c620831d0632 0x177c2228cd90a86 0x152c25883bb076a 0x92600b81210302) (w 0x1c4c222cb0b1881 0x5c09085df0302 0x107422245439076 0x271415f85431bca)) (q (w 0x177c0c0824908ca 0x92626280170242 0x1ac095806f15ed 0x15040ca8149138e) (w 0x119425886390322 0xc6418e8153138a 0xdb441d87131882 0x177c12482e30302))) (q (q (w 0x1682124c121002e 0x9221b6c5730a32 0x13146f24249898a 0x20ec62089a5083a) (w 0xc544b383b9163a 0x177c0c0824903a2 0x3142124c0170242 0x1afc0cc40e181c2)) (q (w 0x134405380e10c6e 0x144428b8b9d1912 0x177c18f8b1d0c1a 0x14ec49f8152814f) (w 0x146c05382e30ac2 0x29e55d85df095a 0xaf4575811f15d1 0x2d6c55d851b014e)))) (q (q (q (w 0x177c12484ad0956 0x29e00b81810242 0x941c7851508f1 0x704518898e81c3) (w 0x26cc5ab8cbb0096 0x18e4440807b13e2 0x2d5c0258cba8243 0x60433083008097)) (q (w 0x12c0044249814e 0x15fc4f88b4d1366 0x18e4137824909a2 0x48605381810242) (w 0x35244e484ef1831 0x1c08b8403017e 0x29c31c8121000a 0x25340be40bf898a))) (q (q (w 0x20a4258821f01a6 0x2fc00b87431076 0x2d5a05fc0a70302 0x60405f831f01ee) (w 0x2fe2628017014e 0x296c440883b0965 0x29c0c08045117a 0xbbc08f8025017e)) (q (w 0x60418a80a704de 0x45e2628017017e 0x18e45098a1f1261 0x13141378ced036e) (w 0x5c05f8181022e 0xc7464e40bf814e 0x100c33080090096 0x327208bc5df1a0e))))))))) (q (q (q (q (q (q (q (q (w 0x18bc08b84d11b0a 0x5c05380bf0302 0x28143898c56802f 0x9421740a7802e) (w 0x45e012847c817f 0x11e2090c02508f5 0x94219417d804a 0x87e01284348303)) (q (w 0x11fa124c0250861 0x941e54301804a 0xf3601283cc8797 0xf3a1e4c0250791) (w 0x9440d43cf804a 0x10c60128846885f 0x2a4a219c025140d 0x944164435804a))) (q (q (w 0x11e601289f8888b 0x1d2a23dc0251089 0x944f6447d804a 0x12ce0128a0288ff) (w 0x298a28ac0250e11 0x941d2451b804a 0x15060128a3e874b 0x2e7a2a1c0250df9)) (q (w 0x94535454b804a 0x15fe01288328ac7 0x26b22dec0251661 0x943a34613804a) (w 0x18ce012873a8c2b 0x342231ac0251719 0x942944661804a 0xff601283fc8a53)))) (q (q (q (w 0x3512335c02514a5 0x9453a469b804a 0x1bb60128be08d4b 0x317a37ec0250e69) (w 0x9439e4709804a 0x1c4e0128d6c8e1f 0x372a394c0251a7d 0x946e74735804a)) (q (w 0x1cf601288588e77 0x11238cc0250e31 0x941124045804a 0x1d0e01289dc844b) (w 0x602012c0250e21 0xbc01147118d96 0x18c44fa8248805f 0x1d2643983ce8e8f))) (q (q (w 0x1d2e2ef886f16bd 0x28a231ac0ed0c69 0xf2435c89c30df2 0x640bf46b98716) (w 0xb7c43c854a8033 0xe3c25d87d6901b 0x1f7c29c87d08977 0x206e57585a2902b)) (q (w 0x20a618a82bd1659 0xb0c41482bd1119 0x20ce14782c8905b 0x82439981ad09a9) (w 0x210e2be822f08ae 0x25ea422c0cd11a9 0x130460d48478936 0x215e1368cbc90ab))))) (q (q (q (q (w 0x192242cc577179d 0x15d44f340ff81fe 0x21be2b38be88c93 0x192243cc5e91449) (w 0x2b7a453ca3b03be 0x157461a48b9800a 0x238e03a885891ab 0x186a498c1051765)) (q (w 0x1c652494d9a4e 0x15ec0db895c932b 0x963218024934b 0x211a4d3c9a7135d) (w 0xc6c42b484785ee 0x26b6605820690af 0x6d44ad895d02a5 0x195c35a83ca938f))) (q (q (w 0x22145cb852e8d6b 0x14e44478a109393 0x27360b984fe911f 0x28a4e7c17518f9) (w 0x5c463e49dd8156 0x2d5c0ea8cda93cf 0x266a4f6c9b71372 0x15740f145d18ba2)) (q (w 0x53424641e38ad2 0x14d24cdcc091816 0x5dc50b453587de 0xfbc2ea49f58c6e) (w 0x21bc59149f987ca 0x146443e86271403 0x19143f686370b42 0x1f4a501c8bf0f86)))) (q (q (q (w 0x13243ee84c51996 0x18ac3f5849b1126 0x1fbc0e981db0762 0x177c0a9835709a6) (w 0x146450185eb0bd2 0x168433c87e90a02 0x22fc31b85a51476 0x1f0c32287ed10fa)) (q (w 0x152435c84d29407 0x27dc3c88df317e2 0x1fb431b8b2706ba 0x1f743e983d10c8a) (w 0x20ec60383b50962 0x362443187b10fd2 0x2e444e281530a02 0x301c43c85e90516))) (q (q (w 0x21f445f883b0962 0x204c1da86450fda 0x11fa35cca030f86 0x2cbc4a2838b098e) (w 0x1e4403280e10fd6 0x1fbc0e9823107de 0x1d6c2e785df02a6 0xf745c881911abe)) (q (w 0xf4431b8acb0702 0x251454487ea81c3 0x26fc3f784d307de 0xcac60687e90d72) (w 0x38460383d11b06 0x19143f687d30fba 0x280c3e1887d117e 0xe0459c81528703)))))) (q (q (q (q (q (w 0x18dc0708c070516 0x19143f6887d117e 0x1f0c3ee87d31406 0xe0631b8b3881c3) (w 0x14041ae8a830fd5 0x7542d187e91856 0xe040a981db1b06 0x173c2f483ef1636)) (q (w 0x18ac4ac86250fde 0x1f74070849b137e 0x1fb443e88bf0c6e 0x1f0c3e98a030c8a) (w 0xf6c55140e18986 0x131407046b987ba 0xd7427e87e881c3 0x1f72501c63706b2))) (q (q (w 0x1b24439884b0986 0x15643f58a030302 0x2dc0c6844b07a2 0xa2c0a982b70f46) (w 0x166c2b388130c52 0x119c3b68b1d0fa6 0x19143f6856513fe 0x22fc070887d0f86)) (q (w 0x339453f86de93ff 0x131426187d30fba 0xde427a87e90992 0x177c1ab87ef09aa) (w 0xf442cd89ff0bd2 0x15942a788bf0c6e 0x19143f685590fd6 0x166e43e80e10f86)))) (q (q (q (w 0x54c4ffc51916f9 0x27fa503c6370bd6 0x29e414d4a0d8c6e 0xd641ae86910fd2) (w 0x2dc0be88b30db6 0x18a44fc87a30936 0x18c41458285055a 0x281c50681530c6e)) (q (w 0x13143e986450fda 0x1fac2618ce50fba 0xb1c15f81528db7 0x166c2ac86da9167) (w 0x1fb42b388b30eda 0x21f407087c30c8a 0xfbc18040e1917e 0x1b6e14586288b37))) (q (q (w 0x18e2459c4c91515 0x19143e14a0781c2 0x1bcc3d14a0d8fda 0x283e3f487eb0fde) (w 0x21f461e8b0b0c4d 0xbf4076880c9423 0x20363f7877d07de 0x1de250bc5191421)) (q (w 0x2cb231ac80d0c6a 0x280443e480d927e 0x14bc26487ee9403 0x1ec43f581a10fd2) (w 0x256443781529453 0x296a518c87d0c56 0x32745074a3581c2 0x29062aa86fe947f))))) (q (q (q (q (w 0x21f458e84ad0879 0x294e24d87dd117e 0x19c00683f31535 0x21340f780bf1456) (w 0x1bec34186c70df2 0x18c40d08a290e02 0x28342c088bf0bee 0x1fac3f784c905aa)) (q (w 0x2eb2006c7e906ba 0x2a7c1f9c7ef0bbe 0x22fc225887d0fba 0x13c25a484d8fa6) (w 0x2c22514c1c1096b 0x2182515c5df0c3a 0xa140508153056e 0x22fc43e88ad0b86))) (q (q (w 0x22fc2fb8a3f14ab 0x1ec2b985750b02 0x1ec450685770f22 0x12d625a8988947f) (w 0x12d449f8c991659 0x28ac2b38b090c46 0x21f445f8a0d0ae6 0x214c3d144b581c2)) (q (w 0xf9405f86cd0d22 0x22b42e189f1049e 0x159c5158a3f096a 0x112c43e80e10c62) (w 0x15dc03d8573117e 0x15d43f487d306ba 0x64450844b5941a 0x28a41cc4853917e)))) (q (q (q (w 0x28342bb8573029a 0x74c1cc493f81c2 0x188449f8a1182a6 0x30f442985df1612) (w 0x15cc45f887d01c2 0x28fa49fc4b5141a 0x177c2ff8a5783b6 0x84449f87b1001a)) (q (w 0x1f4c42684b50b52 0xd4c1b7838308c2 0x22fc225887d06a2 0x1fac2ba87e900f6) (w 0x281c2bb87910ae6 0x264c51f400d941a 0x2c521b7c87d1126 0xdbc4268b1d14a6))) (q (q (w 0x1fa403d88bf10fa 0x1e442b987eb0aea 0x18243d88a0d0aee 0xdbe0068a07117e) (w 0x214a25ac609117d 0x16a22caca0d0b2a 0x214e50688bf142e 0xd5c42684211b1d)) (q (w 0x16544298565163a 0x384006836f096a 0x1fa403d88bf10fa 0x281c2b987eb0aea) (w 0x360431a400d941a 0x684529838f0fa6 0x12b425287b10fba 0x214c1ab82f70936))))))) (q (q (q (q (q (q (w 0x18141c186270c4a 0x1fac03d88bf0b52 0x28342bb87910ae6 0x281c006854f137a) (w 0x295c313436f90fa 0xdbc304887d0b2a 0x22fc503800d0a9e 0x28342cc8a06801b)) (q (w 0x223c3ee436f801a 0x26fc35c87e90fde 0x283445f887d186a 0x37c3f4438387a2) (w 0x14b4263884d096b 0xe3c1e586b712ca 0x2bcc3f583d10fba 0x164c2a7887d07b6))) (q (q (w 0x2c6c22e87d30706 0x112c409836f117e 0x2bcc4ea800d141a 0x38458d83db0836) (w 0x344098a0d10fa 0x2a846b087b08707 0x13242d987230cba 0xf9407382f70b9e)) (q (w 0x2d5460386250fd6 0x300c070855b091e 0x2d7c3f783e1076e 0x22fc43e8a0d164e) (w 0x2fc461382de8b2b 0x79c506887d05ee 0x2e5c29945998f62 0x13241c781a10796)))) (q (q (q (w 0x21f43d88bf10fd6 0x52231ac1e7141a 0x11943158635063e 0x16543ee888f0fa6) (w 0x1fbc61a87e909a6 0x2c9c1f08b5f076e 0x112c43e836f0706 0x204c1e88a0d117e)) (q (w 0x12d21b7c00d06fe 0x112c2a78593153e 0x1f743f5845d0fa6 0x204c1ed8af313aa) (w 0x108c2e187ef01c2 0x28340068b1b0836 0x2c6c4de887d117e 0xe0e506887d001a))) (q (q (w 0x2bcc1c18a3509a1 0xdbc680838387b6 0xdbe0068a0d10fa 0x2834006838310f9) (w 0x8dc31681528707 0x283445f887d0462 0xf6c1e085a287b7 0x15dc1c183e1076e)) (q (w 0x204c1bf836f0f22 0x21f445f8a0d001a 0xf2c43a81f4801b 0xe0e03d863886df) (w 0xf0627f8359079d 0x134225ac25b0e8d 0x132454344e589ca 0x184a316c3ef0dbe))))) (q (q (q (q (w 0x57c5fd463580ca 0x1e8c3f587e90992 0x2b406986b78c62 0x34220844306b2) (w 0x15d450988810f22 0x1ae650680e10c72 0x1f4a3a3c49b0979 0x1ae61f783e50d72)) (q (w 0x2894426cc6d0c19 0x28146038a3a90a7 0x1ada43ac8530c42 0x21d435bcaf1160a) (w 0x16ac43e88810f22 0x34c056844106b2 0x21d600680e10886 0xd642d586b710f9))) (q (q (w 0x38422180ad0882 0x91a35bc791001a 0x30d46c1888f9636 0x18ac35b8a051476) (w 0x21f442985e91102 0x34070844301a6 0xe0c2e146b790ea 0x21f407087ef0bbe)) (q (w 0x24fe0708a128707 0x22fa4dec4d10e9d 0xf9450686b90706 0x1fbc4ab85988d73) (w 0x15940d0874b0c56 0x27543f587e906aa 0x18e4509857500f6 0x39c247838b001a)))) (q (q (q (w 0x1ec443e80e10926 0x76c62a88ee8e97 0x18ac2f4832d10de 0x23be43e862512b2) (w 0x255e2b2855913a9 0x23bc2bb874b0f21 0x124c49680f912ae 0x1d2e43e80e1091e)) (q (w 0x10c0f2823f1829 0x522021c39d009e 0x8400a838907ba 0x41c00480cf04aa) (w 0x54c02184990206 0x188450782b70572 0x15dc30687910bd6 0x160407085750ae6))) (q (q (w 0x22dc25484a50bee 0x343a588930a2e 0x21f200ac7b110fa 0x5431c40439abe) (w 0x22fc3ee80e10207 0x95650683e50d72 0xe6402781b112dd 0xe260848499063a)) (q (w 0xe7e003804f073d 0xe7c4b781911be1 0x12641c48153056e 0x38402182550212) (w 0x1d2c4498517116e 0x1ae445f800d0fba 0x2e4c43e8a0d07ca 0x1f743a588930a2e)))))) (q (q (q (q (q (w 0x21f41f286b9117e 0x2e4a12aca0d001a 0x21f445f800d0a2e 0x1d2c44980e10206) (w 0x42443e88bf141a 0x2832081c0e10932 0x340430946b9927e 0x2b2c1e883dd0422)) (q (w 0x1ec400a81a10cf2 0x22fc3a588930c62 0x40c1c5887d141a 0xe7a33cc6b90fd6) (w 0x22dc07083891932 0x21f400688930a2e 0xe2645f874b090e 0x19e45658d1f0f21))) (q (q (w 0x224c0218389002a 0x1d2c25286b9073a 0x40c43e8a0d117e 0x1d2c44985171726) (w 0x22fc506800d10fa 0x173c2648968802b 0x102c561860d0fd2 0x1fbc3f5854f06a6)) (q (w 0x22fc00688b709aa 0x15941ce80070716 0x1832081c87d0ab2 0x159408183570bd2) (w 0x40e43e88bf001a 0x17a45508cd50c51 0x22fc07083571126 0x18321c4c87d04be)))) (q (q (q (w 0x1e4233cc8bf001a 0x22043f487a30e3a 0x2a8456182b70f62 0x17ac30e8a2b02a6) (w 0xe241a986790b9e 0x22dc3f784d50206 0x153c45f800d01c2 0x15643f585650ace)) (q (w 0x164431c410390fa 0x95450680e10206 0xec0b04103802a 0xb6c26f85330122) (w 0x197441889550b32 0x16cc0d087230e3e 0x13240e387b10f22 0x54c17b831d1102))) (q (q (w 0x18ac3f785cf0fd6 0x1fa458a855b12b2 0x2a8c4498b6109a6 0x140428b85190a16) (w 0xee43e88bf01c2 0x168c2bb85950f21 0x76c26987e90b52 0x12945a4862b1b06)) (q (w 0x22fc00688b706a2 0x117c5cc416190fa 0x37c41bc8b09088e 0x38431581db0b52) (w 0x534021800d116e 0x21f40b08aa306a6 0x18843064389917e 0x214406989a688bf))))) (q (q (q (q (w 0x1e445078a490816 0x16042ba85730aee 0x22fc00688b70bee 0x9ec31c840b90fa) (w 0xe24413845f0c4e 0x3840b08aa306a6 0x21f445f800d116e 0x64456541618f62)) (q (w 0x224c25088270816 0x54c15b82770f62 0x10c00688b702c2 0x1e4213dc8bf10fa) (w 0x2c6c1ed83cb1a02 0x21cc2d085a307a2 0x3e438f838b0816 0x17a419685b704be))) (q (q (w 0x9ec312862b0b9e 0xadc3d1827704b6 0x10c3d8816102a6 0x40c01d88b70fde) (w 0x345068255002a 0x29320b0c87d117e 0x15cc2bb8a4f17de 0x54c15b839f140e)) (q (w 0x38431283891542 0xec021800d116e 0x40c5068255002a 0x58408488bf10fa) (w 0x17bc56680088087 0x2bf43108b63056e 0x15cc2bb860d149e 0x224c2508639116e)))) (q (q (q (w 0xec0b081090086 0x21f407080150206 0x22fc12a8a0d001a 0x16845648c06802b) (w 0x102c52687b08077 0x1884440803b0ae6 0x1c050860d1582 0x10744138407081a)) (q (w 0x22fc00688b701c2 0x102c3d8403b90fa 0x1034050809f149e 0x15cc2bb86250bd2) (w 0x21f445f800d116e 0x76c44740438076 0x21f4312862b0bd2 0x10c2d085a307b6))) (q (q (w 0x5445f8a0d0076 0x10e62b84068077 0x26fc31281038bd2 0x54006887d01c2) (w 0x283401d850b0a2e 0x1ec5004161917e 0x10c00b85ff1b02 0x58420e8357076a)) (q (w 0xec28b85190a16 0x2834006887d01c2 0x3ba01dc015117e 0x1c9426e830106c2) (w 0x1bfc2ee86f90db2 0x132429689690df6 0x2cac3d88a550fde 0x103c2f4841d04fa)))))))) (q (q (q (q (q (q (q (w 0xd5c0a987e909a2 0x140428b85190a16 0x17dc506887d0c1e 0x10e3f5838f117e) (w 0xe3c26489a112d1 0x22fc00688b70fde 0xd8c203416190fa 0x21e42ba84f506ae)) (q (w 0x22dc26a81610fd2 0x15942ac87eb0086 0x21f401d854f0ace 0x22fc12a8a0d001a) (w 0x283201dc0150fba 0xdb45184043946a 0x151461d83ad075e 0x9ee45f887d0ae6))) (q (q (w 0xd740ed88410e35 0x25643e985cf02a6 0x21f435b862b0c4a 0x9ec3f584c904aa) (w 0x10c3f485ab09a6 0x5445f803b0706 0x173c3164363941a 0xdb635b86250fa6)) (q (w 0x1f7443e836307a2 0x134c13d87eb0fd2 0xec1c185ab0086 0xd8e5068015117e) (w 0x1fa43ee836d10f9 0x10c269827b0fd6 0x22fc01d83830b56 0x16a21b6ca0d002a)))) (q (q (q (w 0x14641b683d10322 0xd8e50688bf06c6 0x1f4c2e7897d1165 0xd8c24d887508fe) (w 0x9ec3f5838f0992 0x1fa43ee8255001a 0xe0c2d5804309a6 0x283400a88bf0076)) (q (w 0xd7442987d284f7 0x173c37d86f909ba 0x5844b4852d0a02 0x15643f5838f0992) (w 0x10c3f4827b0a9e 0x543ee803b0706 0x3443e80e1117e 0x191a006c255141a))) (q (q (w 0x28a40df40158066 0x286c59d84d48077 0x10e28c88b70aea 0x87a070c1050bdd) (w 0x282c3be416187de 0x6fe00687c30f62 0x2c5a12ac559180d 0x28da13dc005019e)) (q (w 0x1b821b1c545075a 0x18aa1b6c5770462 0x159c4a288b503aa 0xe2646f847c8707) (w 0x12ba1cfc49d12c1 0x31bc27b43db8456 0x102e31b8ca715ca 0x103e31b866f0419))))) (q (q (q (q (w 0x48222fc6cb043d 0x86c69c447f8936 0x12ee25d83ca8ab7 0x2922c8cc4908f1) (w 0xe3c35a4595801a 0x1686439847c8b33 0x11f22eec4e90411 0x15d42d345ef9356)) (q (w 0x8b435f462d8a1e 0xdaa33cc1a90626 0x20cc306436b8036 0x1ade6c1836c8d6b) (w 0x34a235cc95508f9 0x103a38dc5510c7a 0x122c204471d8266 0xbbc2e68a59013e))) (q (q (w 0x32da245c26b1b6e 0x8223a5c1e103be 0x11f200cc20b0032 0x82a419c4df1062) (w 0x66c65c48418266 0x21e6050827890eb 0x43a131c08d04c5 0x2f0a087c1b70af6)) (q (w 0x27cc5c3487d890e 0x223e0d489030512 0x17ae0a885eb1205 0x83427c837906d5) (w 0x15dc287816b0c5a 0x168c68788f286d7 0x40429b48b38aee 0x22fe4e7820c916b)))) (q (q (q (w 0x171a477c14305a1 0x53c135843717f2 0xe3c2f7493f9286 0x173464f8cc48bdf) (w 0x2c6c2d4494385de 0x121404f840892af 0x36d44fe4409883a 0x9ac0a8857300f6)) (q (w 0x15dc6b988b292c3 0x232e46587429167 0x1e843d383ef1279 0x25a62d086de927b) (w 0xf4e1ea83d30d65 0x5fa1eac35d0301 0x2924aec20f12ba 0xbf42ca497d8456))) (q (q (w 0x1c4423d4595867a 0x2f643d0471186ba 0x253617f894c9343 0xc36186830f0c95) (w 0x54a187c1711141 0x2ccc47c464b83b6 0x15f424888c6934f 0x1ae635c85329357)) (q (w 0x280649881bb15d9 0x277e0f0862313bd 0x340158d231179 0x281e21688ce940b) (w 0x235a506c83118c5 0x219246bc14d0ace 0x12ca432c1bf05fa 0x86c0f744b384b6)))))) (q (q (q (q (q (w 0x285e31e847a941f 0x8b40d483131a05 0x196c53943138c6e 0x293c4b7465b8302) (w 0x219a085c0070216 0x184a50dcd590326 0x2f9426946138336 0x6ee0dd86769453)) (q (w 0x1fa22a6c57b0a99 0xd740b0467791a2 0x23460d88b2e82c3 0x17ca1c4c3890b1d) (w 0x1543f045f38aea 0x1543c047e58fca 0x24b6261892c80ab 0x28ae00680e508f5))) (q (q (w 0x1f962db83ef0fc9 0x1f0a20fc41f0819 0x1e243f64825904a 0x1f7429a87d29463) (w 0x246448f4a358fde 0x1f743e983ef0ba2 0x1fc43f787f30eda 0xacc26284c30056)) (q (w 0xc4c0cc826f049e 0xacc096880a8627 0x99466f43138626 0x6dc2b443138626) (w 0x202e0968db08ad3 0xc4e18982a9055e 0x246631b8adb002d 0x270c2e184810e9d)))) (q (q (q (w 0x82c0ec88d88903 0x22ec39a440f881e 0x1ec43f4803f098a 0x5cc38e48bb8fe2) (w 0x22f43f682b11176 0x1c76159831302a2 0x8b40a88637081d 0x2fdc159871d0266)) (q (w 0x3b41cf8a34881f 0x1fcc3ee877d007e 0xc4c01588e10f62 0x18ac52283e08e3b) (w 0x1c742b38acb0b4a 0x13142618145027e 0x1c7245dc23d0c6e 0x131445d83250646))) (q (q (w 0xc8e1598cdf0986 0x7cc28081551405 0x1e2403286e9079a 0x237c0a288110eb6) (w 0x11ec23e86830d7a 0x1f4c3f6803f1a6e 0x131419188bd0f62 0xacc189840f0f22)) (q (w 0x1fcc667877c8627 0x23843d887dd0fd6 0x103e15483128647 0xf32275c4eb0f61) (w 0x124449046e987ae 0x5cc2be87330006 0x22ee05b81808e3b 0x82c46cc1a9151d))))) (q (q (q (q (w 0x28fe4e7883c9243 0x2e724f3c9e71079 0x360c0a94a458bbe 0x294e01580449493) (w 0x5a52ac24f13f1 0x18ac5ab8943090a 0x29644e5831d0ace 0x7c4db4a5784de)) (q (w 0x25c0044a638042 0x1f2c55387c094d7 0x1f2e3e387c50f7e 0x257a1b5c23706d5) (w 0x15dc2d3495f82a2 0x1ffc4ab875e94db 0x29b24abc21b0432 0x33c09c4a6d8a32))) (q (q (w 0x4e253ac10900ee 0x177c2e14a79812e 0x2a0e2618aa094ff 0x120a4b0c57712c1) (w 0x246424044838362 0x24662ba894e8903 0x21524a7c4a51709 0x18fc5924855800a)) (q (w 0x115e2be8456950f 0x20fa471c1ab11c5 0x12c535483f8676 0x2a262be8bd694d7) (w 0x225a29fc03f0a7d 0x18ec2e848978006 0x128e00384a28ba3 0x283a31dc03f1415)))) (q (q (q (w 0x1d2c2b44a0b866a 0xe564f783948e97 0x25322cac03f0b29 0x18f439d494d807e) (w 0x1cee0828ba68c7b 0x271a322c6450681 0xcd41a049c7820a 0x17262e4894293df)) (q (w 0x1f724a1c0071401 0x15ec0f1443d887a 0x255e108895683c7 0x26d2081c6050205) (w 0xcd46c946438c86 0x223e0db888e866b 0x15dc2ae885b10b1 0x341a1485b835a))) (q (q (w 0x15ec1054343867a 0x190439a49b5836e 0x19fe19d867e8e6b 0x2532500c5731875) (w 0x43438b463f8c7e 0x1c5e261873a821b 0x22e20c5c5750315 0x1d44e340cd819a)) (q (w 0x78e0db81e28e77 0x1e2a081c5df0205 0x5a410340c18182 0x10242e3416980ee) (w 0x1e2e18a82ef12ea 0x110245ccd890c51 0x248c0fa45bb8b76 0x159c66f494d8a62))))))) (q (q (q (q (q (w 0x7d426d83ce938f 0x2f640a2875b00ca 0x1a64441887312aa 0x13ac3be80ed05be) (w 0x2a0417b83270f62 0x359c67289c70c56 0x220403d87eb0f22 0x11431886391426)) (q (w 0x103c52d87e914a6 0x103c5298dd90fba 0x18ac15489c689b7 0x18a2275c8bd0692) (w 0x130c02249c7851e 0x130c52944eb89d6 0x103c52944eb89d6 0xc4c19089c6941f))) (q (q (w 0x136c45e4313808a 0xc4e2758a0f0626 0x295a26dc40f1101 0xc546518cc309a2) (w 0x22f4207804489d7 0x294c2758cde938f 0xaa44e3840f14b6 0xf44032853889d7)) (q (w 0x14040a282750eb6 0x1b0c439872b0c02 0x31a41ae80bf0d92 0x173449b83e50fa6) (w 0x18061928b5d0b9e 0x71401e81070271 0x12a430082a1028a 0x8f43c887e9094a)))) (q (q (q (w 0x134450283250ace 0x13ac509831314b6 0x1140a982b109b6 0x103c52982a90fe2) (w 0xed461c403d938e 0xf409f84b11076 0x281411e85671386 0x1344154831302a6)) (q (w 0x296c52980451426 0xf615789c7081e 0x17aa022c4bb1029 0xacc01e41c58642) (w 0xaa60d88bde807b 0xabe3ad8811078d 0x1ec43ee839f0ef9 0x168444242b18fe6))) (q (q (w 0xc4e2b785a48567 0x20ca1e3c8311559 0x103e3f487ef0cee 0x232225dc1331101) (w 0x136e2c889150fca 0x378a275c6bd0a71 0x25044d246018bc2 0x143c54446c391fe)) (q (w 0x15223f2cc0f02a6 0x216c11885a51936 0x82a40ac55d035a 0x216e4a088339992) (w 0x64e544819317c9 0x18dc0a981ad0031 0xef41d98544910b 0x216c5ef43b38c6e))))) (q (q (q (w 0x9cc2e643bd8c6e 0x3f42f7485b8806 0x23262ec87dd0fd6 0x250669e89d7137d) (w 0x1fb43f888190bf9 0xde41f049c7917a 0x168c2d385651636 0x34f40f089be93af)) (q (w 0x28163c483ca83c3 0x1fc2507cb970795 0xc2c3de4a53804a 0x2fa3bbc7870eee) (w 0x141c24c40bf86ba 0x93c4484507892a 0x16ac26384d30b72 0x10844098b9a8f0f))) (q (w 0x230e461821e8f7b 0x29b252bc13d0ea9 0x28740264a6d846e 0x1b2c1ea45e38bc6) (w 0x7ab 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,1572993),(8,10847144907794660253719),(10,1751915099662180358),(11,133605495619799),(12,71939572589096243238879400),(14,116009685147786),(18,9335043359741414219838),(20,5679292591859628260814357327429649),(21,16913465473),(22,128103306305670),(23,4056972195766900522854823616430215),(29,599233709365912283562754015403),(30,1581239),(31,516155),(33,9335174030110903435433),(34,100953940049995807582715918),(37,1094478076094898315),(38,9187577560622870315190),(40,1581084),(41,15717511525130361974661126),(42,916146356987535491015058538524),(44,1761343),(54,8781492448984833335435),(56,8670811983992216232071),(60,67103352950421348783612042),(61,16175194339),(64,28186771518),(75,103366643605651),(82,576496490592567344),(83,69521425977625283500105928),(84,954879131560116373),(95,1540287703315832914),(96,999895334879699079),(99,824256600088977543),(102,8486502191233452327059),(107,963870386017198219),(111,75264524673637914204905686),(112,1139513522344231051),(114,12885418031),(119,1824007880823758854),(122,1914087023149891622),(125,8965964399368870273158),(126,138554573144173),(127,8080516178031825715357),(129,5132066197918740406719914658390216),(133,8634076146022420430995),(134,73148203427459770799480971),(135,96722736381154323641933886),(139,1558296054712582170),(140,1099011914909573335),(141,37783101309053563100954672),(142,105565600006207),(144,1558296054712647706),(163,9150454355355659206813),(165,222104838832168),(172,15975362285431414972430),(176,12618090917005437362198),(178,614090803816416128956676489358),(180,792729753094529159),(182,120410684416142),(183,1071983720075288745),(189,126456052433063),(190,1558296054712647754),(192,1540279456911376406),(196,68312389450507019835555954),(197,623997044324487282064853745838),(201,1040455770481967273),(204,14966702233),(211,17531121683048928624328710),(221,129205234262155),(222,71939794188743396533059756),(223,1441257446358351934),(226,9335174029561348759733),(232,139104932995265),(235,66497856833793073716871316),(240,1139547611231649965),(241,76170997623352613364146330),(246,130845172359183),(252,58337570675922776699854991),(254,15503966383),(256,12886327359),(258,12618554848791562485782),(271,1540278906820018198),(274,70373106638865),(291,864788446912544912),(292,1540279456911474710),(293,1080970025589153966),(294,75264598406566064974086294),(298,9335137998013873062076),(300,93694038682141518159069203),(303,139102919409821),(304,1094496219177746610),(305,34456525915544702910005271),(308,103366643851411),(314,9335137996364538454189),(317,1089973376687325319),(340,71032730835103356953141386),(343,91280319496422626523734054),(344,9298253507718315999360),(345,38689795655747386485121038),(358,136352328237208),(360,136351657074840),(365,1414163272303001642),(366,67102467326551930696827030),(367,1414163272302936090),(368,1414162721943142426),(369,9335174031210683580598),(384,1558295504352788506),(385,8486322008206566809616),(390,1747465378990456861),(391,842273747377643675),(393,623994626362167575718386860204),(401,9298212975321669664815),(408,68723839295536),(410,1950129011758071855),(411,12618662937388286410774),(412,10035389090458142646279),(415,999917324843294791),(417,1441187619047702576),(423,222656742391880),(433,8781713157805590659281),(437,8892371099301103132841),(438,1085470876840091821),(439,24181246789664510746869774),(448,1121528814205919401),(449,9335137998015013953709),(451,106115557187752),(452,4722875446807511941168),(454,3357685765020355543046),(458,599234918771378773706835411149),(459,8634076146574324023435),(460,120409141239978),(463,8965694149300729634845),(464,16174997679),(466,183624683593798),(468,16175128795),(472,1071985919098724522),(473,1058470172212961421),(478,623994324019996187069093634218),(479,8818512056613516525702),(480,100954087628456391711735822),(481,79169199677487),(482,8486502191235264069775),(483,1914087023150121047),(484,183623811153990),(485,183623811153934),(486,183623811121166),(487,183623408467982),(489,224307956056145),(490,1932100870897066006),(493,544997681681326097),(495,15906709713),(497,122057536135311),(505,76473745587107379774406770),(508,1139544310817661106),(509,1139543212648366256),(510,4722848401019082522671),(516,121510397894811),(517,614090803558139192279955792038),(519,73148646198809851159101478),(520,921139219441970303187357696050),(527,1103514964244193426),(530,309521584070549423609587621913),(535,562985691710357533),(536,576494840855281686),(537,4722758330125778305049),(538,38689795678274731679236166),(539,8965964399368870363290),(542,70730204092648840621416495),(543,968358591810584710),(546,576527280542253118),(555,1040428282691068039),(556,5132063721736688653471193010454680),(559,1932092074401251350),(561,8781690611216795689130),(563,136903761952921),(564,120409074057386),(567,136354006220952),(568,1094478076094660755),(572,27918336062),(573,28723642430),(574,28455206974),(575,1558366973212639258),(576,1099011914909606109),(577,1085496717980688557),(580,13577366650333306880080),(581,8966135555948537143477),(582,55012618834602977764950150),(584,1071983720074961031),(593,76473192009125538680750227),(599,66524816007216),(601,4722884429266077171738),(602,319423289999960846737145782294),(604,1085494518957400233),(605,16174669967),(606,1558304301117038618),(607,38689869460746877603864623),(621,567631201917651216325806397450817454456882),(626,131407344902371),(627,73450877460084016599351430),(629,1932100870829899790),(630,128106460790951),(633,105565599940671),(637,37782031258274703375573032),(642,13208413748962376736809),(643,73148203427459771806204050),(644,7261399777570449922909246547361830),(650,7708172398800220013494626989596701),(653,38690238400125353480118301),(655,5111781311226268831380319266767016),(658,13614242124081880907846),(660,63145347830456800377835441619514777626),(666,38689869393186286123597850),(667,8781442908838840983698),(668,1504258906229702670),(671,32340979549720044529565710),(672,12323397936965328486480),(673,32342381650910976496189482),(677,12765561280206010277917),(678,1058470170803527855),(682,1932103070188789786),(685,576522879072976943),(689,4612194984016132833342),(692,1062978719843836079),(696,76171182144862937689718954),(703,38689869460746876463071270),(712,4722888963653842223154),(714,35738087718941),(716,37783101309053013345042446),(717,12765664862997775466522),(719,72846377854976078946623630),(720,22482518078),(726,896306371691534365523446489162),(733,74055672591455035493900486),(734,4722888963654916128830),(740,73450582465323217091780786),(744,13872514559911175839769),(745,126456051392551),(746,134154512908402),(747,8929174493463661822102),(748,16913399937),(750,71939683490265104851001514),(753,1121529913650462901),(757,9335174029561348718773),(759,4722852930459380727850),(760,74962440810696296556298390),(761,1121528813870399654),(765,108203325485551235583762519),(767,1139547611231781052),(768,75264598429080764441837767),(777,51684530600877651254435854),(778,4722929496601989447742),(790,1085494517749383337),(791,9335174031210079281335),(793,4612231017210392854588),(794,24181246789665060838260753),(797,1441222253865295901),(798,4612208498113751253054),(799,563009333223759931),(801,1042418959786412277015595376678),(802,1441214007528112188),(803,213856219643910),(804,1121528813870252208),(805,103915929870504),(806,224853617901608),(807,222652312666118),(808,224851335921670),(809,71937986173610053600649350),(810,1094495120404332698),(811,13577366650333239574576),(812,37783101309046965024546833),(813,34759864332729216101965846),(814,3547451),(815,13688047119174080364604),(816,4612194984013313998865),(817,3514641),(818,65890700402076034102124558),(820,3514649),(821,4612194984014522073136),(822,3187043),(823,106114953126063),(824,162181455118376),(825,1139516821147631770),(826,218258695880776),(827,128658296430691),(828,1071962826737049773),(831,4722830383870988599310),(833,3547439),(834,1089990971155439762),(835,3383607),(837,153521189446297461233054695446),(840,3547447),(841,3383611),(842,79173427666991),(845,563012080190840879),(846,13208332681418425950255),(847,136355885244595),(850,8458366497383761163934009743867930),(852,3547457),(853,129204361674891),(854,3099395317538511470598),(855,1441220604597854256),(856,968376735967191175),(857,224306009833544),(858,75264192533143952200892568),(859,9187564043223696793773),(860,4722848421910810181674),(861,4722776351122364284942),(862,3514703),(863,8781496958631842013354),(865,71939757254718454488228009),(867,3449175),(869,3514711),(872,3383643),(873,3416411),(876,3514715),(877,139104597278901),(878,1824024375511933004),(879,12322906983029065572432),(880,8781496958631842013357),(883,134702188298408),(884,1504264402646474766),(885,11745222672),(886,4722645732437975711782),(889,297140370178357800864439525423),(890,13355929156955450859567),(891,279807093823638631092691746833),(892,3449191),(894,4722830383871055749134),(900,31133049948863736691679246),(902,71939720181063231424790694),(903,576493741612023834),(904,4722830402015614976022),(905,544997681681326127),(906,950362337122140307),(907,73148092607368896418242694),(908,576527279736946750),(909,4612208498113751007292),(910,69823804974938738677637293),(916,4722884429816101527578),(918,105565331505215),(919,1085494518353567920),(920,7084252354570109820987),(921,8781690634858845749382),(922,544997684231733310),(923,126457260597391),(925,1071959527732404363),(926,76171477310773165004668988),(928,1253439),(929,104580717454782197068726298),(930,3383667),(931,1558366974286454810),(932,233651187531790),(933,1058470169796796589),(934,38689869442725882091987006),(935,9003105606939157643476),(936,1094503917571096749),(939,8486321992267675230262),(945,3837386676579804241942),(955,1135009371148263485),(963,111834013960417611940257874),(964,9664602193),(965,76473561196225635710099634),(966,12215238719),(970,1080959577744744497),(973,9297942725251046023214),(990,8892402627797499715784),(997,7505090787060779112545626662371378),(1004,6936818045462168944774),(1009,8458388799046729633384101302468634),(1010,8892389116449197031599),(1020,1396179110363324454),(1028,9298239962829606625341),(1029,8228117154418960777384),(1030,1089974476467519658),(1031,73450766923757856256327884),(1032,95667176218673),(1033,14832836817),(1034,8892402629446565486765),(1035,2941231),(1036,136354877808745),(1037,72846562326894574931632296),(1038,3449209),(1039,102814740267142),(1040,1117012018828288152),(1041,8966176093294126874824),(1042,105563586273341),(1043,133055739748507),(1044,76473745659151227903459498),(1045,316949223900415307494430392345),(1046,76473745659151227903459503),(1047,1035946125889290374),(1048,3481959),(1049,623994324130717185554378997902),(1050,100617260703894),(1051,8855473083357954695207),(1052,309519165923762275976738906126),(1053,121510666248348),(1054,1058448728514674830),(1055,11142297321521979711530),(1056,1071979318673268906),(1057,73148535446313658018480273),(1058,8191327264458348617875),(1059,14020520895449146466411),(1060,100617462005910),(1061,1504261105521393734),(1062,75264635318068610969821394),(1063,1094477525801844870),(1064,118209782169742),(1065,75264635367608206870896850),(1066,1035948325248360595),(1067,6899906537418346700947),(1068,1085463729074946190),(1069,1094498968694907027),(1070,1062978716488294539),(1071,5050869701673777107024439084695687),(1072,102266796662930),(1073,139104596893867),(1074,3894683204746240203815870085177370),(1075,1139543212648366288),(1076,1139547611231568050),(1077,9335137999664885547210),(1078,12953419929),(1079,9335137999663073304749),(1080,11806492703664571375664),(1081,3481935),(1082,1090000867966935083),(1083,3449143),(1084,1089987120515678387),(1085,3416379),(1086,121509659238538),(1087,37783101309053563839152154),(1088,16175055023),(1089,3481903),(1090,581901339926824181354634535080),(1091,14698111110),(1092,16175054894),(1093,1076463127426900143),(1094,842272098110234792),(1095,5132048865245557208181454417551531),(1096,1040432131183337622),(1097,139103053766856),(1098,3416445),(1099,1094492919501873291),(1100,999919526350078094),(1101,842269349062525062),(1102,842267148361449518),(1103,102814740201606),(1104,12550627462),(1105,999895334879674507),(1106,999901933358727307),(1107,1121528813870252205),(1108,12886392895),(1109,2580791),(1110,1139547611231699122),(1111,1094504467595583658),(1112,3383631),(1113,76171219020335034714685615),(1114,8781492448984833540251),(1115,1139547611231748312),(1116,1139544860908806312),(1117,12617969311017995788313),(1118,16644964481),(1119,71939609505102388794671246),(1120,1085494517078286505),(1121,1616840100485316630),(1122,1044962120432017583),(1123,1040432130981970062),(1124,9298240005717673623594),(1125,856727655831627952069055873050),(1126,9298212941231439749181),(1127,13208413754460270542886),(1128,8929287110393656205485),(1129,1914089222441812010),(1130,9187564045425672847533),(1131,76473708761184222754242733),(1132,1121502422638125227),(1133,8670811988390866796691),(1134,9799082127),(1135,3481969),(1136,138553096110173),(1137,132502896615563),(1138,10402971706),(1139,3383659),(1140,1441222253865197585),(1141,9335169526511208620205),(1142,3449203),(1143,136352395346093),(1144,1135043461848514738),(1145,76171219038350535755694252),(1146,76171219038350531997565097),(1147,136352328237229),(1148,96217066496138),(1149,8486484158686758821927),(1150,39549279527957141547062042993867686055),(1151,8670987648018593210506),(1152,12550840474),(1153,9335151511563211866284),(1154,131953073455153),(1155,1364624775645118502),(1156,18740379571080682969284622),(1157,1071953480082833547),(1158,16040878255),(1159,1918659564040838266886),(1160,32340684347767820887670790),(1161,13872528070710057959509),(1162,3416435),(1163,846779545692487814),(1164,9298244509318174482601),(1165,999901931882307726),(1166,91277847263391892178780174),(1167,13651153631026661179442),(1168,75264413790487296104325262),(1169,2973999),(1170,11745247375),(1171,102815881289882),(1172,14430126233),(1173,102816283992218),(1174,120960977617083),(1175,8191340768108727459987),(1176,129205167079563),(1177,2213875031463086571546),(1178,8929066404873044705419),(1179,1094498968963571890),(1180,1071985919098314891),(1181,1581080),(1182,856725237389530740534217719834),(1183,604188189569231917139658973359),(1184,9335174031209676570792),(1185,8929282580404407320715),(1186,1139543212648317098),(1187,131945757810705),(1188,130853629149353),(1189,1139544862318485724),(1190,267427389981714202635886968846),(1191,9335169527061702992077),(1192,1022419931495760042),(1193,8781492451183856763022),(1194,3481963),(1195,584378429263391017159820189743),(1196,139104060407989),(1197,8781492448434943377550),(1198,71939572589095693147291782),(1199,9335142475223409205418),(1200,1094507216642728117),(1201,75264524642100620440240272),(1202,3416427),(1203,1139544861982597307),(1204,38689574294820702671994942),(1205,995415378779332754),(1206,1085497268072218825),(1207,8634076146023963771018),(1208,12282331289),(1209,83568722632727),(1210,1139544860908855483),(1211,1085494517279613073),(1212,1396207697866973206),(1213,14020088508102268911676),(1214,4722875425365827223569),(1215,999917328870465671),(1216,8191349782456284315798),(1217,2744631),(1218,999917328870744214),(1219,999919527894032538),(1220,76473561178222231981219978),(1221,8855301946026721869968),(1222,74962293218737005958660296),(1223,136352328163480),(1224,626471413208682846405227020459),(1225,139104597278893),(1226,1071953480082743435),(1227,9298280542513307254996),(1228,999917326521548935),(1229,41874576557865098696580131602163679366),(1230,8634112159971199967296),(1231,11142112670088899674129),(1232,109415830275254040306040874),(1233,284742833647423240271369945094),(1234,1058448728514699406),(1235,56524034363536095935848586),(1236,8670969634171382874251),(1237,8523413676186657964167),(1238,5111642646223656232253289531670670),(1239,8486326530506415587462),(1240,17833685210871661313736710),(1241,136355885326525),(1242,1058448728581857422),(1243,1094477526070509718),(1244,1094477526070542490),(1245,869297544030929050),(1246,73753441168080973772538068),(1247,1139547611231781084),(1248,119311374540934),(1249,133605831188693),(1250,136905573990569),(1251,1693489815441162356),(1252,2292179712603690545416527254003726),(1253,1094498968359362743),(1254,8781690634857772146863),(1255,8523238031402606968974),(1256,4722848418613416312894),(1257,1071983718934585510),(1258,8634076146574324023500),(1259,76473450493253092195754160),(1260,15906349224),(1261,1441220604597878813),(1262,4300390825198883615787042833875091),(1263,130307833176253),(1264,120409141239986),(1265,8892402629997260972201),(1266,13356005721448725102666),(1267,8670811988390866763918),(1268,134702725243050),(1269,460566591502090734002978799754),(1270,1094477526070411414),(1271,1441222253865304111),(1272,1099011914909311159),(1273,136902151143596),(1274,8523413698177427456135),(1275,132502896590993),(1276,1098976171720892499),(1277,71939757254709658328088714),(1278,8633923006042299809964),(1279,1121528814340014249),(1280,9335137998015014060236),(1281,1044957720237236295),(1282,1504281447962853390),(1283,886401642303803699714391851031),(1284,999917878962176135),(1285,11142342363015744405542),(1286,15680200893645053157423),(1287,199566729756686),(1288,8080520683831147503784),(1289,16175161566),(1290,13208413754460270772294),(1291,235303877877822),(1292,127008761438377),(1293,1139543212648169641),(1295,15772475614),(1296,130306155282576),(1297,8781695141208057888968),(1298,1121530463808970968),(1299,1071986469457453099),(1300,8929246545559604773033),(1301,28724166703),(1302,1949915),(1303,75264118773201901591347400),(1304,16107307089),(1305,15772401839),(1306,73148055830941897610215450),(1307,8781713157805590659276),(1308,23287824446),(1309,1121528814205984976),(1310,67101987706701314438283398),(1311,8671010148973494321294),(1312,1634865494782337050),(1313,1396151622304153638),(1314,76473745663680669208248497),(1315,9335137998014611202235),(1316,9187564043223831052456),(1317,9335124487216131694765),(1318,8633918497494601515146),(1319,1053958323832209555),(1320,1139543211641249949),(1321,9335169514956806168638),(1322,1098928342696615987),(1323,102265117949968),(1324,133605831123122),(1325,16175128798),(1326,76171219038350535755956428),(1327,9335151511563212128460),(1328,1842040971433844776),(1329,1094484123408851079),(1330,9187573055923462799573),(1331,72846562340433964538658987),(1332,12282159242),(1333,8965964399369407094918),(1334,1121528812326477993),(1335,9335052420824926757018),(1336,136349978918928),(1337,1396179110363324438),(1338,8191340759862054609031),(1339,968374536943911051),(1340,8191201148271659737230),(1341,13577380161132188672017),(1342,599232500440088165882096926854),(1343,1139547611231699154),(1344,1139540462862344379),(1345,120960977551547),(1346,8523395679382683443335),(1347,175930249584699),(1350,8781492448434943303822),(1351,16711688364),(1352,1950129011758170160),(1355,1139539913509036205),(1356,27506272508045244336586758),(1358,623994324130726197704858771626),(1361,9335174027361318961352),(1362,75264524673637914204881096),(1363,111829881547431942942285874),(1364,8892402629447505019053),(1365,96218677321870),(1367,103366642786331),(1369,8781713157805590683853),(1370,1949911),(1371,16175128791),(1372,1581072),(1373,139103053611165),(1374,37480832969660159670714408),(1375,999917878961135687),(1376,73148203422957272563351750),(1377,1085494518957662409),(1378,9187573052624927908041),(1379,12618090910408166268998),(1381,1085498367919333552),(1383,1085494517279621265),(1384,8486484144393913065499),(1385,1139544311555875029),(1386,1139544311555596466),(1387,15906463915),(1388,120960977551514),(1389,15973703895),(1390,1089998668676251814),(1392,136902151078056),(1393,1523775),(1394,8523413698179507732623),(1395,1099011915781652655),(1396,1139516821147566234),(1397,130304208887976),(1399,8929066404872709161106),(1401,1139543212648243404),(1405,623994626214584615929455706284),(1407,810745251451175057),(1408,1058452027854921882),(1409,986406528444915883),(1411,599233709365912283561411625098),(1415,15772475611),(1417,71939646596776408078729384),(1418,1139544862318362829),(1419,8929061901822569136274),(1420,1089998115900416135),(1421,132505379938449),(1422,136903762043084),(1423,8781695141208057913558),(1424,9298280542513911234761),(1425,12684984488),(1427,14295900304),(1428,1139513522210095274),(1430,8929070911221921120426),(1431,1090000867967975594),(1433,842273746773524627),(1434,842273747780214938),(1435,15772475607),(1438,842273747645841542),(1439,14314966168713455632424),(1441,8966176069101918019757),(1442,9335174031210750632136),(1443,8892393620597372199057),(1444,1085495067303846033),(1445,981890284097585215),(1446,968374537145409671),(1447,1135012671428460607),(1448,9335174031209609765079),(1451,1094478076094898330),(1452,1121529911972421813),(1454,1139544862318100653),(1457,8929070911221920907410),(1458,1139544861915488429),(1459,1071953479478657070),(1460,139101174472872),(1462,626472622208528154501192302766),(1463,819750800968704143),(1464,1094502817254269082),(1465,1071983718196101225),(1466,1121529913046376658),(1467,1121529913046393045),(1468,8966117539350199099539),(1471,851282596369686674),(1472,1085497268072095913),(1473,1094477525197996179),(1475,626472622208523650349258932396),(1476,12618090910408166268950),(1479,11437373172956054994969),(1480,9335174031760506552529),(1482,1139544312226742453),(1486,9335151511563211866289),(1488,68613440138143526198296711),(1490,1071985916481233065),(1492,648596970684858415),(1493,1058448728716075162),(1495,138553096085597),(1496,11585037196439035723823),(1498,1747432393037717551),(1499,1819489987075645487),(1500,851283146058317978),(1501,102816485294234),(1502,1139531114798727325),(1503,73753441096014583238639762),(1504,133605831155925),(1505,121510666264714),(1507,1071984270166769763),(1508,1657386792259166225),(1509,1058449279075868826),(1510,1094503917571219669),(1512,981904030141407378),(1513,139102986346675),(1514,8892402596457726746766),(1516,1630361895557619754),(1517,36574175471422336863297558),(1518,1094478076094881962),(1519,8670987650769452613770),(1522,1040428282691272873),(1523,103366643761299),(1526,9335052420824927109274),(1527,1103514961828012178),(1528,76473450479738993235148974),(1529,8191327264457341853834),(1530,39549218670828435062730467064169291798),(1534,8781690634856295686279),(1535,15975159617400802197518),(1536,13356577678601401155658),(1537,114912589840528),(1538,788223404620783751),(1539,1139540462124204220),(1541,9298023808193931911324),(1543,1085496717980590253),(1544,6936818041062713122950),(1545,8966135548799832473746),(1546,1121496924408742032),(1547,1067475718978773158),(1548,8486502191235264069766),(1551,1017933926738837618),(1552,73147133372170714242826386),(1553,1094498968963571893),(1554,8892127876879786115216),(1556,1071985366658310313),(1558,128655343083563),(1560,13577348635934797389872),(1561,1441214007528054831),(1562,1121528814205984944),(1563,8781690629910171271334),(1564,74962293209714411527602344),(1567,70373106761788),(1568,9335151499467107565724),(1570,111829918476942290041921591),(1571,1071985915339841611),(1573,104581381609640741120475162),(1574,1094495120403939478),(1575,1139544862318485692),(1576,1049460773398061206),(1577,8633652737832015872026),(1578,9187564047073665196177),(1580,16108036313),(1581,13355929156955920621615),(1582,1094503917571219657),(1584,136349643120727),(1585,13208337187767973240879),(1587,11142603570144864419854),(1588,136353804386393),(1589,1949851),(1590,8597218688323234226386),(1591,1071984816164249742),(1593,76473450493247045351481520),(1594,11437445232199360462895),(1595,76171514199768713148104873),(1596,1071959527463968907),(1597,8634098642579275219111),(1598,6899870505321450553478),(1599,9298158927726081425501),(1600,1085473625149415592),(1601,132504104632497),(1602,1139545409590984885),(1603,119311374590104),(1605,9298276039463032750258),(1606,73146875099735434166681735),(1607,9187564047075276169392),(1608,15503909039),(1609,13208386729564038815782),(1610,71939831077705953421156518),(1611,1949839),(1613,119860794843274),(1614,16711606444),(1615,133605830647955),(1616,133602945056915),(1617,9335169527061702738093),(1620,130853696299174),(1621,1139541010403442861),(1622,11142112669538808283153),(1623,56826413428426639160983694),(1624,842273747646120104),(1625,9298023807094353002650),(1626,1693419988130340967),(1627,1058449279075877039),(1629,1094478076094898346),(1631,9335169527061367193780),(1632,76473708765672976156090523),(1635,626472622319213125292392939692),(1636,76171182144862937689759914),(1638,999919527893614667),(1640,8671010152272834715817),(1641,1441218405574500369),(1643,1094495120404078731),(1646,851280946833744022),(1648,8707655931444491026493),(1649,34760565385583354886971479),(1650,14630608971),(1651,102266795712559),(1652,1094502817254269129),(1653,72846340961487379959759016),(1654,1139516821147631786),(1655,75264524642109965081100456),(1656,1071953480081825831),(1657,9335174030111037423789),(1658,1094495120404390089),(1660,1071952929991475335),(1661,1139544311555645621),(1662,139104664068210),(1663,136905640812658),(1664,9664061455),(1666,13355960682153648021546),(1669,8744797145060078903469),(1670,8781442908838773768327),(1672,98967926202513),(1673,8781695141208057888977),(1674,117661771554950),(1675,1121525512113873067),(1676,8781708621766947094667),(1677,6899870507521614725254),(1678,5111783787106347402141972267663531),(1680,9187573055923462774873),(1681,1139543762806513837),(1682,27717009470),(1685,8966135553199758000274),(1686,9335137999660925690013),(1688,74962256293718160435437736),(1689,1085464278963937319),(1690,27717009467),(1691,28992077886),(1692,70373106761776),(1693,97315369525310),(1694,1139547611231649980),(1696,11843327642267988451354),(1697,1139543209359564969),(1699,13356465085861937504303),(1701,120960977617050),(1702,9335174031210683621558),(1703,1085497268072161446),(1704,1139544860841803964),(1705,950361788171845811),(1706,1139544311153205436),(1707,1085497268340654256),(1708,1139543212648169648),(1709,1071985917487882413),(1710,74960485176575464903475342),(1711,16980476085),(1713,1139543211641364653),(1714,9335137999664952344752),(1716,931043344366755122988932988980),(1717,13429788193594314154028),(1719,9298023808193999020188),(1720,851283145991192733),(1722,76169411027718040785748122),(1723,1099011912292032595),(1724,1826902),(1726,13208332681419566800943),(1727,15532622434706970304559),(1728,76473745663672971553325268),(1729,1121528813870096557),(1731,9335137985368885264541),(1732,139100906021032),(1733,1085495068377850032),(1734,9335174031210683146397),(1736,15705260107),(1738,122607761047606),(1739,1286160),(1740,8634098644228005576842),(1741,886437612163515885524823236655),(1742,13355924648408021164079),(1743,111829881506892948957519927),(1744,15717769847113483013971978),(1745,71335294344913888814252206),(1746,1099011914909302966),(1747,9003105606937009897652),(1748,990912328102002771),(1749,98967926169768),(1750,108203104088588605979025455),(1752,7121285484550198460570),(1753,9335151511563211907253),(1756,9335137998015349399721),(1758,9187573055923462799541),(1759,9298276039463033053394),(1760,1117012018358452376),(1761,1080995317913796655),(1762,15973335193),(1763,9298212957725321977899),(1764,74961592138866218084008086),(1768,131957099831405),(1769,1053939631262097546),(1771,11437445230550092947478),(1774,12483715223),(1779,109412398870107955571154991),(1780,13356005721448725102683),(1784,1139543212648112304),(1786,85768014356507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2571237 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc2292c5251861 0x8743844a1d8406 0xe3c1e5421d80ca 0x12262a884888e13) (w 0x2712544c0491785 0x28e44654a8b8bbe 0x90431648cb801a 0x2a4e00683409473)) (q (w 0xfbc29a8aaf0b21 0x2a6e2958d9e952b 0x1c3a36dc28f0db5 0x2c82387c0ed05fa) (w 0x19c33f4a9f8b56 0x2e412c419f833e 0xe8c1d5852c84b3 0x30d41db86488747))) (q (q (w 0x34f45458b229543 0x2abe2558d54955b 0x1eca558c9191901 0x1e9a564c7b50992) (w 0x121425847578eae 0x2b3631485c3083a 0xf3a56fc1a1107d 0x14ac6bf4aed8d7a)) (q (w 0x16841e7867f0102 0x213c5d5452b86ba 0x2ab60f08aac95e3 0x15cc2ac8ab31401) (w 0xe41b086ac9567 0xdc41fa83eb17b2 0x132425e83cf0746 0x21cc1c7870913a2)))) (q (q (q (w 0x11ec36c847d12aa 0xfae1888bdc86e3 0x31741ab43f593e6 0x95443349f3979a) (w 0x300c1da848e90cf 0x123e67a83ff07c2 0x1fb43f586771801 0xa04046800095eb)) (q (w 0x136e26d84788503 0x1ec43f6869b0fe5 0x2bde36582488d37 0x338257cc0051919) (w 0x2bf61a283410422 0x34ac04f809b13d9 0x262a04dc26f1396 0x12c3bb498b829e))) (q (q (w 0x157459749cb85ee 0x2c266df8a08960b 0x596248817502c9 0x1c6254eca9d0a8d) (w 0x140c6eb815b140e 0x19063208d370d22 0x2ee225ac3ef0969 0x281e608873b036a)) (q (w 0xf5e1eb80650e11 0xd5c1bc85bb1585 0x2b142ba84c514ba 0x299451288b706ae) (w 0x16ee2858aa1163a 0x2dbc52ec8a30011 0x1d6a248c12b0922 0x110232cca310cb2))))) (q (q (q (q (w 0x131458e83570c02 0x3f42c487ec8c03 0x10943f8850b1462 0x1404318860f0eda) (w 0x1b5c46f87e90f46 0x5140a188e102fa 0xfbc3078475027e 0x16262be89cc884b)) (q (w 0x1ed45ec8a910e01 0x844463819b036a 0x2448580751396 0x131c318803f019e) (w 0x5cc26a8ca10afa 0x26dc15849cb8c1e 0x18c423a84d51396 0x272e0b987c30c1e))) (q (q (w 0x1dc104865312a1 0x133c3dc883d036e 0xfc2be81731396 0xa2c6ba46539152) (w 0x33c5348a6b020a 0x1ee6279826f136e 0x66c1488d770a85 0x12c08289b91aea)) (q (w 0x139a148c38f04de 0x5dc14880090202 0x127426787930f72 0x194c3b984f30f2e) (w 0x22a4072860f098e 0x1e5c02c809a8523 0x36aa273c0e509e6 0x5bc1068891050a)))) (q (q (q (w 0x1ccc4d5801b003e 0x15f40b9858900b2 0x22a414884e7003f 0x404659429188ea) (w 0x802273c9310012 0xa7c2734543803e 0x32720bbc4f302ee 0xe2c3cc854f11a2)) (q (w 0x1ce40be85d10c36 0x1c843a286d90e56 0x5dc153824f0b72 0x131c31887410ece) (w 0x1dcc24e87c30f36 0x1643c783ef09aa 0x183c2d5854309e6 0x24c20bbc29101ca))) (q (q (w 0x13cc0bb8a690542 0xa442d5854309aa 0x1eec68b820882ef 0x1cac1a385d10422) (w 0x1e1c39187450d52 0x1ddc3e9876907de 0x29a43a08631007e 0x183c2d584d50d56)) (q (w 0x139c4d3883c89cf 0x5cc02c86ab14d2 0x150c26a857902ee 0x22a414885ab0f86) (w 0x7e26a801e82ef 0x236c35588f91079 0x33c5038a688523 0x3dc148801f136e)))))) (q (q (q (q (q (w 0x8043d8857d02e6 0x5de01f81771152 0xbd410782a518f9 0x6d403a80030c6e) (w 0x228c15082f48523 0x139e07b81b50522 0xab40ff885702a5 0x19945998c69056e)) (q (w 0x243f587d30fde 0x134c47f807700b6 0x139c02c89ed0272 0x3dc09d847502ee) (w 0x2b8c2738a6915c6 0x5c403b895289e7 0x346c17a45438c6e 0x241368b330b13))) (q (q (w 0x13cc59a8a690a86 0x139e57180f709ce 0x22a427381770fd1 0xc3e18782a682ef) (w 0x1f6417a82a51359 0x33c03a81b5020a 0xa960bb860f14d2 0x139e17a8cdd05dd)) (q (w 0x2cf418744f3967a 0x1f8a279c2a509e6 0x1f5c40086a307de 0x15dc3f6887f068e) (w 0xba4103820f0422 0x18c423a80e7061e 0x1f0c185849d00b2 0x1dc4f38171136e)))) (q (q (q (w 0xc2e30782a509e6 0x4e42a18265054d 0x13cc0b880770616 0xa44451430b854a) (w 0xc2c3be4291820a 0x22a40bb82a50522 0x1e420bbc20115c6 0xf43c642a599ce)) (q (w 0x134a1a3c1770617 0x8e4337883307d6 0x13ce0db857b136a 0x2e0c0fc8a29070d) (w 0x4ac47f80091796 0x7e60db807500ee 0xd2c0ba81bb122d 0x7e44da883d09e6))) (q (q (w 0x5dc1a387b1036e 0x7e6307803f08ea 0x69c0be8093022d 0x1c2c031805f0da2) (w 0x195c41c86f70392 0x37443ad838f0236 0xd1c0f3803f0fd6 0x11d409f88e103f2)) (q (w 0x183c0a285811462 0x46e108806382ee 0x66c3f4857d0415 0x37a429884d900b6) (w 0x21cc4aa884b0e12 0x5142c08a31068e 0x5dc2a8838f0236 0x2cc01380da8237))))) (q (q (q (q (w 0x3ac089830d0c8e 0x12f40be861b0126 0x46c33386d70e7e 0x1df43d180630452) (w 0x1fac1c785510eb6 0x23840a281f90c62 0x5dc307803d027e 0x24c0d3402788ea)) (q (w 0x5f4298800f006a 0x239c1118709097a 0x1d6c03188b10da2 0x154424484350e16) (w 0x79c318803f071e 0x11d409f88e1068e 0x183c0a285811462 0x9c0fc87eb02ee))) (q (q (w 0x9c49d8176804f 0x2dc6bc8138804f 0x338c2124063815a 0xf409f88e103f2) (w 0xe3c23a81770c1e 0xa3c0808bbe8127 0xe1c0a98437050a 0x14642fa89bc8167)) (q (w 0x10a4059814f1232 0x8e445985770cf2 0xd5459383128167 0x8e40a286790166) (w 0x24c45940b38aee 0x1fac23a80b30fde 0x2b8c3f6823903f2 0x5dc1a380270c1e)))) (q (q (q (w 0x2ce55a87d28127 0xd1c3f685770126 0x8e44594093804e 0x9c04985010fda) (w 0x5dc1a381f915c6 0x1adc00c40278c1e 0x23bc2bb814d0352 0x24e2bb803d11e6)) (q (w 0xf942628a5b18d9 0x1c644e8844b18d2 0x4fc47087eb0fe2 0x24c28080270056) (w 0x36e0a1860f08ea 0x31dc28588d90031 0x24c2bb803d01b6 0x20ac3f840938c1e))) (q (q (w 0x82a06dc7a30eda 0x104c06e40eb992e 0x332465b40298052 0x46e0db857b153a) (w 0xa9a0bbc17519f1 0x126c52041c994d2 0x88e43a83ca83f3 0x8a62b38cf30b51)) (q (w 0x3092189cad70c55 0x24a1a3c20d17aa 0x115445d40938472 0x9566f882548827) (w 0x1c32212cc070b49 0x2e1a0c7c14d031e 0xbb44f48cb1056e 0x142c68944299206))))))) (q (q (q (q (q (q (w 0xa144484435914e 0x194e0cd820689b3 0x832332c50b1a39 0x9546ac466780e6) (w 0x1c60ba807084ab 0x258a37bc03d0f85 0x211c178470d93a6 0x14bc1c5819b092a)) (q (w 0x16e224ac55113ca 0x191c33a825707da 0x155c55e87030e0a 0x3c0e781870b0a) (w 0x7d43768373006e 0x20c469b86831926 0xe9c23c891508fa 0x23ca007c4c90d72))) (q (q (w 0xf42bb823905a2 0x73e2d0884a806f 0x5a12bc4c91bd1 0x1bd21b9c90d0232) (w 0x34cc16d43ed8a9e 0x96c348865d0ff2 0xf7c2cf8a368aa3 0xf7c5338a2287bf)) (q (w 0x112c35a8c6087bf 0x161617187ee8aaf 0x19ca2cfccc71205 0x16860958077109e) (w 0xba40a985e70f15 0x83237ac927031a 0x2ad40da86f50b42 0x168618a86790d7e)))) (q (q (q (w 0xda235fc12b1439 0x2a04011856d06a2 0xba464f85c90012 0x11121b4c139062a) (w 0x1fc43f687e917b6 0x31a41b480ad117a 0x65435f8207036a 0x54c2e785df031a)) (q (w 0x32dc3e9886d1206 0x33ec2bb8637062a 0x29fa1b4c57d121a 0x25d22b6cd3d0812) (w 0x23ba2e4c4090b7e 0xda40d489bb0ada 0x168418a803d121a 0xfac2f3899086d3))) (q (q (w 0x8e4119822d02a6 0x15321b4c31506d2 0x2f2c2bd893910fa 0x2f2a1f5c975062a) (w 0x20f22a6c315020a 0x153400481750256 0x6dc5f383eb09a6 0xda418a89031796)) (q (w 0x7ec63543eb8472 0xc5414482ef13d2 0xfae119815307d6 0x8322a6c12d1201) (w 0x15340a9818d0266 0x6dc2cf85771102 0xf41f5882d101a 0x257a1f5c369062a))))) (q (q (q (q (w 0xf41b483eb0352 0x245433b85b486d3 0xf43d182990d12 0xf431887a312e6) (w 0xfac3c684da87d7 0x28f431b84c31626 0x2d8c1278005028a 0x1f4c3f7814d0ce6)) (q (w 0x181c2e784d5035e 0xc540a88cbf058a 0x257c0d8886303b2 0x28d21f5c369007a) (w 0x18d226dc0e70f1a 0x1d6c3f6881119ca 0x18c43c88a310fd6 0xda40a2810909b6))) (q (q (w 0x126c0d8819b1a46 0x257c0ec8a8107d6 0x177c16843eb807a 0x1db226dc03d10c6) (w 0x13c4017456d8866 0x18e441d800909de 0xe64082812b0252 0x2f9c0a68145025a)) (q (w 0x2d9426889bb023e 0xb3c69e85df14fe 0x136c4dd82ed0b92 0x5440a683eb0286) (w 0xfd2017c315007a 0x17fc48182e30a76 0xbc18a803d0bbe 0xbc54742e383a2)))) (q (q (q (w 0x1fa4518821c87d7 0xfd63d1875b0fda 0x1e8c3ad821d0fd9 0x87651887910fd2) (w 0x13be2f3826b0f15 0x13c63b780b70f51 0xf43e989730f45 0xa6c1ea868e8b3f)) (q (w 0x1e442e987e90f46 0x1f4c1f58c690616 0xf562cf8369007a 0x27f45c382891205) (w 0x42449785068b3f 0x172601e87a28b43 0x27f4073847f148d 0x1b4c14c824f05de))) (q (q (w 0x1b3436283ef0d22 0x1f4c3c683370fba 0xf40178369062a 0x1fbc1f58c690b92) (w 0x14f44b3447f89de 0x130c2d082890076 0x13bc23f89e10732 0xee0178369062a)) (q (w 0xedc0c689d307c1 0xec0a98a391702 0xf542ba8145005e 0xee2e487d312e6) (w 0xcde3b680b7066d 0xcec23d43e18d96 0x1e342b6447f8f22 0xf8423f456d849e)))))) (q (q (q (q (q (w 0x31a42e483690fa6 0x2c3c01d83eb117a 0xbc1b483150b3e 0xf8601d83d507d6) (w 0x11fe50f84cf1431 0x54c23f856d13f9 0xc543e983e109de 0xf5401e802f06d2)) (q (w 0xec1f588bd0b92 0x94c488402f8286 0x139445b403b84ba 0xee408f8b1d159a) (w 0x2ad42ef85ff1a7a 0xbc57485eb165a 0xf42ec88bd062a 0x30b40cd811f801a))) (q (q (w 0xf562e4800c86d3 0x2b4c4ba869f1b91 0x203455a807b002e 0x2ba41cc84c50252) (w 0x50c18a802f19da 0xda40cd803d0056 0x1d221f0c00d185a 0xa5c42f868d06b2)) (q (w 0x4a4082817b0012 0x51401e86310256 0x5ee262824f001a 0xfae26283c50271) (w 0x11fe006834905e1 0x11fc0848d9102f5 0x9cc3f4815f00ca 0x79c0cd83d514b6)))) (q (q (q (w 0x13140a2875b185a 0x5ee1f0800d06d2 0x3401e82e51019 0x2eec4dd815289cb) (w 0x5ec16184e5001a 0x341f08c2d0336 0xa5c4c183ce82f7 0x1fa40af806506ba)) (q (w 0x4b40848a5b1b22 0x93c0bd87d308fe 0x30b40cd83d50c62 0x341b481450eb6) (w 0x66c1a482ec82f7 0x5ee0bd800d185a 0x18a1b4c3870019 0x36b21f0c29d00b6))) (q (q (w 0x24ea23fc83f102e 0x13961ea800d016e 0x8f41208ae10055 0x241c0f744ef801a) (w 0xf43d182110c62 0x2adc3f441ef801a 0x1e8c12781ef02be 0x7be006803d02f6)) (q (w 0x7be0f784e50fa5 0xb822b6c6310d15 0x21ec06e8bb10226 0xa6434786890cd2) (w 0x50c3be876d18d2 0x18c401787b1027e 0x74401e87a3049e 0x340bd87eb09de))))) (q (q (q (q (w 0x57c3f48ab703de 0xf43d181ef0ada 0x34108824f02f6 0x374a089c5d901bb) (w 0x17ac5968bef000e 0x2914006803d173a 0x7bc125827683df 0x3401e88bd148a)) (q (w 0x37608980dd03ce 0x44e1a885650849 0x7d40f7c0651571 0xa5c34688830497) (w 0x18c42ba87e902be 0x1096006803d0f46 0xd6427c835d0fd1 0x1b2c2978181098e))) (q (q (w 0x1a34347854f12aa 0x65c0c682990b46 0x1db41678c69016e 0x10943d186310286) (w 0x2ad4006803d0fa6 0x93c0bd81d1084a 0x1fac06e800d050a 0x13be2628442884b)) (q (w 0xa6405b87d3163a 0x131c29787010d22 0x377443080a114fe 0xee42a78aeb023e) (w 0x93c3188d3d0bfe 0xf43d187eb050a 0x22f4162876d0586 0x182427744f9801a)))) (q (q (q (w 0x20a40a9809710c6 0x9dc13c8879005e 0x109445e82c309f2 0x34142817b007a) (w 0x10960f7800c812f 0x229a277c6311211 0x57c3f485750e1a 0x51421284ef02aa)) (q (w 0xac1ea82c302a6 0x5ec00682850bb2 0x25e04b80dd049e 0x176406ec325151d) (w 0x369a277c00d117a 0x2e042a7861f1a8e 0x13e60068315007a 0x1fa40af83e10a7d))) (q (q (w 0x1a5c4aa887709f2 0x50c16d876d0d32 0x54c3d187b1013a 0xc541928b7f04ee) (w 0xbdc127803d0c62 0x24ea1f0c00d050e 0x14fc14e805b00c6 0x292227cc00d0c62)) (q (w 0x15b6015800d1232 0x27416d88ab09f1 0x3401e8b7f0f62 0x13e61ea82f7049e) (w 0x57c27c82c306d1 0xac1ea856d0fd2 0xa1c3f584ef07c2 0x25e0bd800d012e)))))))) (q (q (q (q (q (q (q (w 0xf8600682c30055 0xc8e04b89370645 0x7d433e88770535 0x19405b815f0c62) (w 0xf540bd83230fa6 0x1d6c09f84d709a2 0xf841b4800d028a 0x19429f44ef8eda)) (q (w 0x1d6c27787ef04b6 0xbdc3f5800d028a 0xda43d883d502be 0xda6006814307c2) (w 0xda43f4828b0ad9 0x3415e802a86d3 0x13e604b85c489df 0x18402e80af1345))) (q (q (w 0x7d414d829700bb 0x85c37886830d22 0x13e43f7847f1b5a 0x1d6c0a186070eda) (w 0x54c0af81c7028a 0x142c28c84d10fd2 0x1fac0bd86310a02 0x13bc00683d50056)) (q (w 0x1fac6c8853280c3 0xa5c10b805c88ff 0x1a4441f81f50536 0x278423f87010d06) (w 0x50c3b686f30f62 0x5140af84c90eb6 0x62c0a987e9038e 0x18c42d584d50586)))) (q (q (q (w 0x25c0bd81e7007a 0x17dc1ea87eb0b02 0x13bc1b4800d0056 0xf44032836e80bb) (w 0xbb457585a91b22 0x25c0bd863113c2 0x8f41ea815f00c2 0xf840a981450eb6)) (q (w 0x85e006836909de 0xf5405b83230fa5 0x1a344418cac8647 0x1db410b83230536) (w 0x51409f875b0286 0x18c426b815f09a2 0x1fbc00683d502f6 0x34840c0421780ba))) (q (q (w 0x13f44e9835906ae 0x1a44363829b02aa 0x1db438086fb016e 0x2a843e9814308fe) (w 0x16ec51685a7098e 0x1fa42ba818b1562 0x18c402e87ef042e 0xac0bd81e7007a)) (q (w 0x184277800d07aa 0x18647887ee80bb 0x62e3d387571341 0x18a210bc5cd0fdd) (w 0x54c1ab83210bda 0xc8e00685670aca 0x345c0895902a5 0x5440a6814686d3))))) (q (q (q (q (w 0xda20a3c1d1007a 0xc544fe43698646 0x31a405b84b486df 0xf43e987a30eda) (w 0x50c00643e1801a 0x13be5b4800c88ff 0xba27ccd2313f9 0x32fa28cc00d156a)) (q (w 0x340e8856d8b56 0x13ac3e9459f829e 0x12c40fa848f0d02 0x2c6c3ad813f00ca) (w 0x65c2d48d8b07a2 0x189c2138d650c6e 0x18c42cf87ef0c56 0x2e043f4815f0482))) (q (q (w 0x123e006803d0f46 0x1f4c1c586550fb9 0x14e41e5870901ce 0x1a0443d86bd05be) (w 0x1d6c03281f50cf6 0x57c31883d11636 0xf2e006803d0f46 0x2dc4275cdf50fb9)) (q (w 0xb7c63180e70fa6 0x19ec33e887b0df2 0x1404006803d0f46 0x29641e585a90496) (w 0x134412080970c62 0x1e8c5c087e902be 0x1ec419382f7007a 0x5ec3f5848f062a)))) (q (q (q (w 0x14fa125c00d00ba 0x1e8c0af825b03de 0x1fba1e5c00d007a 0x2e043f483cb0496) (w 0x123c18a87b105ee 0x3402e817b0fd6 0xb0463480be8497 0x24dc3e985cd07ca)) (q (w 0x19f41c786c70fba 0x18c421281f5129a 0x153c3f5809702f6 0x7443d1815f0496) (w 0x1344006803d00ba 0x28b43ee42c189ae 0x14c2247c38f0797 0x1094247c48f141e))) (q (q (w 0x92c2a787eb02f6 0x1fa431683d10aea 0xb0600682410582 0x9044eb8145164d) (w 0x248c2974539801a 0x18c40af84c903ea 0x18b429c84f48a7f 0x14fc3f485750a1e)) (q (w 0xb043f784d5084a 0x5ec120824b0a9e 0xf402e87a30fd6 0xf44247424b801a) (w 0xb3a160c7eb02f6 0x164c6af82cf8286 0x744125803d0582 0x87a160c05d001a)))))) (q (q (q (q (q (w 0x179c2e583e509ca 0x318c280827502a6 0x1f7449b87d306ba 0x19f41c786c70df2) (w 0x14fc0fa894d0fde 0x18c426887e902be 0x1e8c3f5809702f6 0x174006824b007a)) (q (w 0x131c67542758582 0x7c433d89650a5e 0x18c428685a70422 0xf43f5817b03ce) (w 0x15d4160800d0496 0x1af41e0448f84ea 0x14c44a686ff02aa 0xf062ba8631071e))) (q (q (w 0x1f744498d2306d1 0x5ec2d584d50782 0x92c006805d0fd6 0x44a1b4c275091e) (w 0x2b541ab8153047a 0xf0600684ef14b2 0x30e408982610645 0x1c0434181f10422)) (q (w 0x1fbc1e084c70a5e 0x9d42ba848f06d2 0x25c0bd86310582 0x74412584ef0fd6) (w 0x189a089c05d001a 0x54a130c153051e 0x348c1304275851e 0x9862d5800d09de)))) (q (q (q (w 0x2e540a9847f05a1 0x44c2a782610fde 0xf412584ef084a 0x176006805d03a2) (w 0x3402e82c31179 0xb8408a82da8227 0x28141c9807f1362 0x1fac0ab815d1462)) (q (w 0x3401e805d0f46 0x198c33d887b0eb6 0x20440f886810d7a 0x4560bd863103ce) (w 0x177c43483ff1881 0x2dc3f787d307f2 0x21dc08a829b0ff2 0x20440e381f10cfa))) (q (q (w 0x18c40a987b10efa 0x1e8c04b817b03ce 0xb140a2876d007a 0x44c02e88bd0bd6) (w 0x1743f64113801a 0x44e006813f0226 0x182441381290885 0x76443184db0c56)) (q (w 0xbc676867313fa 0x3445e82c50226 0x18dc02e809703ce 0x4561a6800c8227) (w 0x44c125c05d0bb1 0x131c2d882168227 0x374125426187ca 0x22f2089c00d0226))))) (q (q (q (q (w 0x44e089824b80ba 0x44a160c1450019 0xf2a089c2c11a02 0x4fc006432381da) (w 0xf060898ab486d3 0x1a2443d832305c1 0xfe605b825b14e6 0x34f4516841d1881)) (q (w 0xfe43f785df10d2 0x123e006813f0efa 0x14643d883c10fa6 0x5ec00682c50eda) (w 0xf43d18113012e 0x92c00680dd001a 0x3762f38db2812f 0x17602e80970bb1))) (q (q (w 0x184a04bc3e515ed 0x44e2a285470716 0x1fba0bdcc630fa5 0x2834346424b90d2) (w 0x157430385a28783 0xb0c15e8153047a 0x136e006805d0ae6 0x15cc006823d1551)) (q (w 0x143e547800c89cb 0x13143488b8f0fa5 0x131c26f8a130de2 0xf043fc45318c62) (w 0x136c01e804d0fde 0x1db429884830f62 0x14043f4815f058a 0x157411e8c3509ca)))) (q (q (q (w 0x34287805d07aa 0x17423a8362809b 0xf062608a1286c7 0x1f4c1e083630fb9) (w 0xb143b68531009a 0x355c28087e902be 0x8f42ae84e5186a 0x342b983d50a1e)) (q (w 0x4fc41d404d80ba 0x18ac30480a7058b 0x176450f832516ca 0x143c006804d00ba) (w 0x29c2b0850e814f 0x29e02685d900ba 0x29a1b1c1b11051 0xf41b140a7898a))) (q (q (w 0x221b1cb650bbe 0x110c06581291352 0x24542db83e51412 0x1ec412d87f90d12) (w 0x177c30487ef06c6 0x17642878b650b9e 0x17450f87e902be 0x1343d180a70982)) (q (w 0x872053c00d007a 0xf43e981e70582 0x2c3c026800d014e 0x152c028412980ba) (w 0xfbc62287210db2 0x1fbc24d81290fba 0x15842e785df0c56 0x1743d1832516ca))))))) (q (q (q (q (q (q (w 0xbc3d8803d0fa6 0x13400685d9014e 0x51410e404d8a1e 0x29e01e87d303ce) (w 0x131401783e10f61 0x224c3ee847f1426 0x54c5ca87ef0c56 0x13bc2ac8255047a)) (q (w 0x3402e88bd1b72 0x7c2094c04d0056 0x1c7c34188730446 0xf4410886310e46) (w 0x2e54094842512da 0x156412a823d02a6 0x3402e8db909de 0x87602688bd0056))) (q (q (w 0x96c3d88b37005d 0x173c01e87a30b6a 0x54c5ca87ef189e 0x36e42778255047a) (w 0x1740158559001a 0x87610e804d117a 0x109410e84c70225 0x844094896d07a2)) (q (w 0x18c46dc84ef04aa 0xac2ac8573001a 0x44e02688bd00ba 0x39c24381170fb9) (w 0x6f433d86730da6 0x8f4120883f0dce 0x954627849b0422 0xf43d181e70c56)))) (q (q (q (w 0x44c3f48559001a 0x21ac1c589450336 0x13401588bd0ae6 0xc545f8412980ba) (w 0x1740f3800d0252 0x4a6026802b117a 0x3b416f8a27022d 0x1ec424d8c730fba)) (q (w 0x197412082f70a32 0x137c37786d90de2 0x15cc5b489e30a02 0x57c45e805d0ab2) (w 0x4a4263803d0f46 0xc9c3be81130fd2 0x6f6006804d0056 0x300c0328c670a91))) (q (q (w 0x252c2f28b1b0eb6 0x137c3788683037a 0x286c4f18df10a02 0x15cc3188b690482) (w 0x22f402e802b0ab2 0x1343d187e902be 0x134c263800d007a 0x320a0dec1130252)) (q (w 0x134c0de8255172a 0xac2ac81130252 0x3402e804d117a 0x8e42bb8d64809b) (w 0x340268791117a 0x1ec425a87ee80bb 0xbc63485c7016e 0x3401e87a30fa6))))) (q (q (q (q (w 0x10743ee8c910eda 0xa142b283571126 0x159c0a982bb051e 0x22f40268791001a) (w 0xb14006411380ba 0x1e442bb8113145a 0xa3c31488bd009a 0x22f402e856702a6)) (q (w 0xf447e8c948227 0x1464006804d0f22 0x3411c82550226 0x159c02687910aee) (w 0x146202ec8bd00ba 0x350c02687910aee 0x1343c888bd00ba 0x1e440d4811e80bb))) (q (q (w 0x4ac2a04113809a 0x2dc0aa87d3040e 0x21cc53987f9015a 0x1e8c391871f0d22) (w 0x340a1876d007a 0x2208fc04d0f22 0x1d4095812f0146 0x1fa42be8bfd0416)) (q (w 0x16d42db84c907ca 0x17a430480ab023e 0x28c40a181510b9e 0x5140268791045a) (w 0xf40e887a304b6 0x354462040ab801a 0x2dc3e9846108ba 0x1c8c08f869114e6)))) (q (q (q (w 0x50c3b683690f46 0x1e441168a31007a 0x51402e81d1009a 0xd7432d411f801a) (w 0x15ac58e87d3016e 0x1e8c2be86270fd2 0x1343c8805d007a 0x2772094c44b001a)) (q (w 0x4cc248845d0872 0x2c7c27a812b025e 0x4a410480190416 0x1db40a883690c16) (w 0x17401e82c30286 0x340268791045a 0xfe454d859a8253 0x1a3c3e987dd0db2))) (q (q (w 0x4cc3fc84471aa2 0x5542768511025e 0xc8c10480190416 0xda43be87eb0f46) (w 0x183408f81430eda 0x1e44116803d0586 0x6f602e800d009a 0x2dc53983c70d19)) (q (w 0x16e41f284410fa6 0x1fa428e84c906fa 0x14040de86370afa 0x2ac08f81290c1a) (w 0x1fbc26a827704b6 0x1ec41b487eb0f46 0x7440a1876d02a2 0x1e4402e803d0586)))))) (q (q (q (q (q (w 0x1342055c00d009a 0x369445b890d0bba 0x340268791007a 0x1014430411f8bbe) (w 0x28b44868ae70b86 0x34f408f84211882 0xda401e80ab0bbe 0x1343c8822d00ba)) (q (w 0x123c05940ab801a 0x1743d181430eda 0x18a059c00d007a 0x197453982e101ce) (w 0x13242da87230d22 0x262410187e90b9e 0x9dc12d80b30afa 0x6ac57585ff0fde))) (q (q (w 0x50c3b680ab0336 0x1343c882c302a2 0x1ec43f5803d0f46 0x54a055c00d00ba) (w 0x74416180ab0bd6 0x54a055c00d00ba 0xb0c05581c50226 0x2ae006805d03a2)) (q (w 0x1760068a8f00b9 0x48c04183af00ad 0x79442e85490c56 0x8b40d685610416) (w 0x1e44055857b00ba 0x28ca02bc00d009a 0x17602687910266 0x54c45e8c6f07f5)))) (q (q (q (w 0x3402b8321064a 0x17402687910af6 0x3402b8325151e 0x17600680570696) (w 0x20e006834b00ad 0x96c0aa82f71265 0x15dc0c785a3192a 0x1740068315117a)) (q (w 0x13bc02687910106 0x125c3ee40ab80ae 0x16e41c5847707ca 0x154438087230a5a) (w 0x96c26480ab01ce 0x277c2a787eb05ee 0x168c64a816b0fd2 0xc5445e8577031e))) (q (q (w 0x1e44041805d001a 0x2ae02b84ef009a 0x187c0558da70fdd 0x63c2d18c9518f6) (w 0x20c45e857709de 0x1740268791064a 0x15c01e8321062a 0xe4c299405d801a)) (q (w 0x143c02e4083834a 0x1760068057064a 0xf52055c04d1111 0x15c18a87b100ba) (w 0x322c3f74057801a 0xae02b802a80bb 0x1762059c5c50fdd 0x4cc055411380ae))))) (q (q (q (q (w 0x45408985770416 0x26c2055c04d0f22 0xa208fc15b02c6 0x14bc2dc842b074e) (w 0x19a448a84dd0a66 0x1a3c344883112aa 0x66c05b82990d1a 0x4fc3be847f0eda)) (q (w 0x14040e381450eb6 0x1ec412d85770b46 0x1fa426483d50352 0xb0c15e8aeb186a) (w 0x143c0d687eb0472 0x18c40268791001a 0xa601581130156 0x245426e8abf0b71))) (q (q (w 0x140434686891062 0x1ec412d85770b46 0x1fa426483d50352 0xb0c15e8aeb186a) (w 0x143c0d687eb0472 0x1314055804d0f22 0x44c00680290fa6 0x1cdc10641238056)) (q (w 0xa5c0568155088e 0x1f4c262812314e6 0x2b2c1ea825b0052 0x143c0d487b1186a) (w 0x2ac16182bd15d6 0x1e4408982390aee 0xac0068631009a 0x48e6d287ee8053)))) (q (q (q (w 0x15dc2d186070052 0x6b4268803d0352 0xaf45758c350a1e 0x1e4411c80ab0586) (w 0xac089800d009a 0xac0ec8c8e801b 0xac287800d0156 0x44a006c0570bb2)) (q (w 0x1e4408a800d0aee 0xa6219800d809a 0x25ba015c00d0e21 0x18442de404d8986) (w 0x11f44aa852d13a2 0x15e006838f004e 0x2202055c4c31465 0x28423441138986))) (q (q (w 0x1fba08ac4c312de 0x6b41de41299706 0x25042898b1e831f 0x18dc2ef8481155a) (w 0x66416441a5898a 0x362431381df0dc2 0x1314171863702a6 0x6f631b84628357)) (q (w 0x2a9461a855d09a9 0x766006847a838b 0xc0a10ec00d0711 0x22bc3f7422380ca) (w 0x9de26785e28483 0x1fba15dc3ff0fdd 0x9ac3f7426784ce 0xb062e187ee84d7))))))))) (q (q (q (q (q (q (q (q (w 0x1fba162c4cf0fdd 0x16ac26a42e3909e 0xc862e087ee8607 0x9e2191c00d0689) (w 0x16ac20642798b56 0xd162ef87ee864f 0x180a1b1c5e50fdd 0x342fe4369801a)) (q (w 0xe262d5840686fb 0x1fba1c9c4050fdd 0x16fc3f743a78806 0xf06006858c875f) (w 0x162a1e3c00d0c35 0x3430b43d5801a 0xfe6006861887c3 0x1fba137c26f0fdd))) (q (q (w 0x9cc3f743ff8bc2 0x9c613887ee84e7 0x163a1a0c00d0681 0x344384403801a) (w 0x101e32a87ee880b 0x244a206c5ab09a5 0x16ac4cb4425801a 0x10c600684308867)) (q (w 0x1fba220c9bf0fdd 0x16ac560445d936e 0x11d656987ee88c7 0x111223bc00d1a49) (w 0x3469b4445801a 0x206006808088f7 0x11f223cc00d08f1 0x344e8447d801a)))) (q (q (q (w 0x120e4e187ee88ff 0x146a243c00d0a29 0x2ddc3f7448f801a 0x125e2d58b188923) (w 0x1fba25acb510fdd 0x2de43f744cf8e9e 0x1356006874c89a7 0x1fba26dc00d1a69)) (q (w 0x308c3f744df9782 0x13b62d58b1689cb 0x3082277c62f0fdd 0x16ac49a450f8b56) (w 0x14660068bf48a2b 0x209a126c24d0fdd 0x342bf451b8b56 0x11c623887ee8a3b))) (q (q (w 0x1fba298c00d0b79 0x2b9c3f74533915a 0x14fe41187ee8a73 0x328a08cc1190fdd) (w 0x27c43f745418b56 0x152e65d87ee8a8b 0x1fba2a8c5ff0fdd 0x16ac660455d95aa)) (q (w 0x15fe00686148ad7 0x1fba2c5cb590fdd 0x335c3f7458d9826 0x164e5a287ee8b1f) (w 0x1fba2cfcb430fdd 0x31343f745a199ea 0x16ee67d87ee8b63 0x1fba2dec00d0d75))))) (q (q (q (q (w 0x3429445bf99d2 0xff600683fc8a53 0x1fba052c00d0149 0x1a943f745c19a7a) (w 0x35343f745c3801a 0x171e0068d688b8b 0x23a22e4c00d0dd9 0x3437e45cb801a)) (q (w 0x12fe00684be8b9b 0x1fba2ecc5ab1659 0x3439445dd8ea2 0x17862d585f08bbf) (w 0x348a2f2c5ab0e79 0x3438c45e78b56 0xe562d583948bdb 0x892086c5ab0219))) (q (q (w 0x16ac5b64225801a 0x17f62d5894e8be3 0x29f22ebc5ab0bad 0x16ac38b45ff8b56) (w 0x182e44b87ee8c07 0x1fba308cc9f0fdd 0x3ec3f74017802e 0x184e006867e81f7)) (q (w 0x1fba025c04b0fdd 0x36343f74437886e 0x185e6de87ee8c2b 0x1fba30cc80f0fdd) (w 0x341cf461b8c86 0x16ac13d439f8fde 0x14d6006853484f7 0x1fba30fc5ab15b9)))) (q (q (q (w 0x16ac583462f9372 0x18d62d5880c8c63 0xcd2321c00d1a71 0x36043f74335801a) (w 0x196e53f87ee8cab 0x210a334c8b70fdd 0x122c3f7467b8b56 0x12ce00684b28917)) (q (w 0x27ba31dc00d0c75 0x3435c467d801a 0x1a0649f87ee8cff 0x17ba344cb570fdd) (w 0x25843f745ef801a 0x43e006810e8d17 0x250a346c5ab111d 0x344b446978b56))) (q (q (w 0x1a7e2d587ca8d33 0x1fba240c4810fdd 0x16ac57746a593da 0x1a162d586848d73) (w 0x103e00685ab081d 0xac600682b10fdd 0xaca2c8c00d0b21 0x16ac20f42b3801a)) (q (w 0x1aee53187ee883f 0x1fba35fc5ab12bd 0x16ac28346cd96ea 0x7860f087ee8a0f) (w 0x1fba370c5ab1195 0x25043f745e38bc6 0x1bb6006870e8dcf 0x30fa377c00d12f9)))))) (q (q (q (q (q (w 0x3453d46f1801a 0x1bd654587ee8de7 0x2a5237dc85b0fdd 0x340cf46fd801a) (w 0x1bfe0068d3a833f 0x1fba381caaf0fdd 0x16ac00f470593e6 0x36e00680da803f)) (q (w 0x314a34ac00d0d29 0x342ad4709801a 0xdc600683708ab7 0x14aa300c6010fdd) (w 0x16ac57c452b801a 0x1c3e55687ee8e1b 0x2c12388caf10fdd 0x3457e47178b56))) (q (q (w 0x1c7e2d588788e33 0x1fba390cb090fdd 0x16ac214409b8136 0x3e006800e8853) (w 0x1fba006c00d039d 0x16ac19b41cf86e6 0xdce2d584f8866f 0x1fba06ec0dd0fdd)) (q (w 0x6ac3f741a5834a 0x7162d581c48357 0x1f7213bc2770fdd 0x4cc10744f987de) (w 0x16ae0b98637035a 0x1fb234dc69b0f85 0x1f0c321822b0976 0x1ec401f875b007a)))) (q (q (q (w 0x9b408084e68e47 0x1dc03a80090192 0x136c35044e78e46 0x1c8e40c8bc889b7) (w 0x2cca394c4c5088d 0x1401f87b118fa 0x27ac0a947378192 0xa9c15b82ad013a)) (q (w 0x27606480071666 0x15ec09c840f0c21 0x1f0a207c637121a 0x1cdc01e873d8c86) (w 0xd7407a847c8e7f 0x1df207ac4c50fa6 0x2394079819b10ca 0x4e410580e70202))) (q (q (w 0x103c39f80f50422 0xf43e180c9000a 0x5cc3f481550e6e 0x136c0df40f5813a) (w 0x4e409e810111ca 0x324002803d0c6e 0x103e17e86f08193 0x2a3409e87b10efa)) (q (w 0x1cfc115875b0192 0x32639b803d0f86 0x15dc42c82311035 0xab40a980c90fda) (w 0x3d4280809d02ce 0x2394136892a813b 0x34b2064c0050f62 0x6fc3f687f30aee))))) (q (q (q (q (w 0x1aa4108822b05fe 0x1f0c23d86430de2 0x32416a803f0eb6 0x1cc15b82ad02a6) (w 0x4a204ec03d013a 0x23940cd89550b5a 0x11fc2f7847d0f62 0x3f4672848f0c7a)) (q (w 0x9c3f680050fd6 0xac2064c7f30fba 0x21ec3d88111090e 0x9c23c88950da6) (w 0x3d63be87f30fba 0x21dc0404111827e 0x93c243c29d02cf 0x2b41a5815505d6))) (q (q (w 0x1d44528c79041e 0x79c004889d11ca 0xbae16a803d0f46 0x39c41e88e10e11) (w 0x5d44cc80770d62 0x1f74013811105d6 0x44626287f30afa 0xc04369805908f1)) (q (w 0x39c3ee87eb19ca 0x136e2bd82eb8212 0x13144cc897f07ca 0x2d2c0138b4e8b5b) (w 0x212c11587588c7b 0x190c37888cd1012 0x76435e86d90e86 0x136c4cc473786b2)))) (q (q (q (w 0x81a26dc3e5098a 0xb0c33781530352 0x52403b85ad057a 0x1ac426d8a0908ca) (w 0xe140114465898a 0x8e6e484730872 0x1fca1c2c7090fb9 0xe1421cc7dd004e)) (q (w 0x108c22c84db91c2 0xbaa011c03d0046 0x50c011844307ca 0x1dc06880e70d62) (w 0x13144cc81090af6 0x8e23285770b5a 0xb941aa83270a71 0x15ec2bb862914be))) (q (q (w 0xbac2e789c685d7 0x11dc3958577000a 0xc9e470849b0afa 0x28242258a530f85) (w 0xe1424d88e1064e 0xc9e454857b01ce 0xf9422382eb0e6d 0x24a4071851b083e)) (q (w 0x524193805908ba 0x1451884650046 0x15dc06880e70d62 0x13144cc81090af6) (w 0xba46ae40238b5a 0x26641668b4d050a 0x1dc01181450282 0x182450442cd898a))))))) (q (q (q (q (q (q (w 0x144818533083e 0x15dc31e88c885d7 0x6a417382eb0af6 0x15ec2bb890d0336) (w 0x30141178b2285cf 0x424173820705da 0x1dc0a285ad1332 0xb9e2628023059a)) (q (w 0x3014117888b02a5 0x266417382e9040e 0x131403b80230b5a 0xba457f820685cf) (w 0xb9c5a682b7055a 0x26642d68023059a 0x8e55a84c500ee 0x1c42166c3330f85))) (q (q (w 0x54c39d8cd1081a 0x22845dd857b0cf2 0x284c08d42e7836e 0x6dc4508ae905ce) (w 0x1792175c023098a 0x53447a43278872 0x6d434682e28667 0x8c57483150ce6)) (q (w 0x226c17842e38742 0x9c3d5438588e2 0x339457a441f8f42 0x143c28a81148847) (w 0x111e175803d1606 0x3394064811115e9 0x11f44aa877d0fd6 0x111c175843911c2)))) (q (q (q (w 0x4461d082e3027e 0xe12171c4770e71 0x44608880230692 0x9c24e855503b1) (w 0x404011881e85d7 0x22088c1110743 0x25e427f44478046 0x119615d896e88b3)) (q (w 0x148c3ee867700ad 0x80c38a83be80af 0x32c26281390c72 0xefe01183a1088e) (w 0x281c4cd8621039d 0x8c15d892d024a 0x131445280750222 0xbc417a8a770a2a))) (q (q (w 0x73e1d083bf036a 0x844223c0a50f85 0x1bbc3d444718c7a 0x21dc14e879f0ea6) (w 0x11c410381550102 0x18f44cd813d1102 0x229405680750222 0xbdc17a824f039e)) (q (w 0xefc53b81b505e2 0x8e26280230742 0x1d45dd8aab02a5 0x6d41788023063a) (w 0xb7a011c3a1077e 0x3b424e83050a52 0x1d40dc895c839f 0x1fe21d0c57b0006))))) (q (q (q (q (w 0x266452e43bf82ce 0xca46b24471898a 0x3b42f787750a9e 0x22042618d95127a) (w 0x54c0fb81d90db2 0xc181873306d6 0x1e9c0cd88e30aee 0x159464243298372)) (q (w 0x234a1b5c62b0c52 0x1a8224ec47d0992 0x36b43ce44ff88ee 0x6fa28dc7b50f66) (w 0x1112294c47b0d52 0x14d22aac5d50b9e 0x6a435f45ad81da 0xd446e045e582a6))) (q (q (w 0x2e2436380808cf3 0x15f411a86668d1b 0x93c2ea423582d6 0xb061f282c08ccf) (w 0x46a358c2ff0de1 0x13fc38c46ef858a 0x36ac0ee82cd0f86 0x54403d8acb047a)) (q (w 0x7764498567029a 0x1eea27fc4af0f85 0x1e143e685950732 0x8f46d581db09fe) (w 0x12a40a681510422 0x1c56418847c8b2b 0x16a238cc29311dd 0x194280875b07ba)))) (q (q (q (w 0x1fa4040852b0c36 0xa4c3e187eb0ba6 0x1c643c8861b859a 0x37c42bb85750fe2) (w 0x159c3e985951596 0x28442c645959126 0x307c04c85a91366 0x26042df85a10232)) (q (w 0x7742ca84c50576 0x5340a882931126 0x124a0eec4a50ace 0x36822c6c58d0c22) (w 0x9640cf8251042a 0x1fa41fe8343123a 0x1ec43e187eb0ba6 0x1a0c35482930fa6))) (q (q (w 0x71c166847b0d22 0x163415d88eb0f22 0x235c31b857300f6 0xa4c6b1832505ee) (w 0x159c0ee862b03b6 0x16a20eec4c314b6 0x2a8c128c5171722 0xd142a884a503b6)) (q (w 0x7762b381dd03c2 0x76c2b382511125 0x1bfc2d4425196ba 0x1732192c5170ace) (w 0x844118879100ca 0x15dc2e58790894b 0x2c6c3ad84a51aca 0x12843e187e9064a)))))) (q (q (q (q (q (w 0x159c12888930c42 0x179c166847b0d52 0xf745a3425183ba 0x8c46e286b487bb) (w 0x15d451d8c351026 0x145c0a6829304a2 0x7742f385671126 0x128637887ac84a3)) (q (w 0x39c6d44573859a 0x15cc12d85df0b6e 0x23b42e7886f075a 0x2a8c2f382cd0102) (w 0x159c31582f70a2e 0x9444c981dd1ac6 0x39c1f28bec875b 0x146c12d85df0b6e))) (q (q (w 0xeb431b85770f22 0x173c14985010a2e 0xb3404088ed0df2 0x75420689450bce) (w 0x18ac17b89931b06 0x7741288d630ace 0x10141fe8956875b 0x292202c25b0f86)) (q (w 0x10143d687550432 0x168c58d85770f22 0x11ec35483ad0b52 0x7542f4840d128a) (w 0x264c17b8d8303b6 0x159c128862b1ac6 0x7560ee85e7059a 0xff43e38c750fe9)))) (q (q (q (w 0x11ec34884a104b6 0x103447585f10f22 0xc7417b85e7059a 0xea40ee81d50a82) (w 0x776195854083ab 0x9460a8831d0ad9 0xd5c6b285750c35 0x9542b3862706c6)) (q (w 0x5c31543638f22 0xeb628b83dc8753 0x53461a823119dd 0x74419287c2880b) (w 0x29440e882cd1576 0x1f4c2628462864b 0x1fa400686df06b2 0x11f443987dd0fd6))) (q (q (w 0x159c2a8840d1566 0x326a231c4ab0656 0x353c6ad81790006 0x101455d82310606) (w 0xf442318575186a 0x7540a68293064a 0xb3419585670aa2 0xcda192ca5103a2)) (q (w 0x119c3e980810d8e 0x12b4192844b163a 0x7442a882cd14a2 0xc9619581d50ace) (w 0x1642231c3ef08fd 0x2b7c3fd44ab87de 0xc940ee451b8f76 0xea41b187d283bb))))) (q (q (q (q (w 0x12b40ea87c30dfe 0x159c19581dd0c56 0xd8e19288eb059a 0xf7400b850102f5) (w 0x5ec2e5876482f7 0x11ec04086a90df2 0xd8c3e687fb1b0e 0xc940ea88eb0f22)) (q (w 0x159c0ee862b0e06 0x13fa0bdc2cd0656 0x361c2ba8acb0422 0x1c0c192817b0fe2) (w 0x51c2b3832b03ba 0xa4c0e882ce828f 0x1cf20bdc14d02a2 0xbf46a041dd859a))) (q (q (w 0x1ed407682cf8c76 0x3b63f087810f8e 0x1e445ec81eb06e1 0x18ac6b2849b0aee) (w 0x1bfc32186f105ee 0x25542b387b50f5e 0x7540bd82cd08fa 0x57c10a8508864b)) (q (w 0x15dc0d4801886c7 0xd8c3c84371829a 0x160432186ff06e2 0x20437c81c70526) (w 0x173c2da8253059a 0x159c192831d0c4e 0x5ec166808111da 0xd8e1c18a00864b)))) (q (q (q (w 0x359462a84a50ebd 0x40c63643838ace 0x255c28b81038c0a 0x1bf40cd87d30b92) (w 0x57c1c186370d7e 0x126c2e785e90f22 0xc74315862706da 0xc942648ac90fc2)) (q (w 0x5ec16685670526 0x75420683630bee 0x2f640cd85d8864b 0x1f1c18e84c90f8e) (w 0xd8c19287c10f5a 0x255420681510526 0x7540bd82cd08fa 0x94417b84a0864b))) (q (q (w 0x1f4a1c1c5670a82 0x2c6c37e85a90206 0x35943ae8637075a 0x126c3ef86ff044a) (w 0x189c2f485cf0c56 0xdb43c8831d0ace 0xc943d987c5063a 0x7540bd82cd0706)) (q (w 0x1dfc16787c48207 0xb34207432595a2 0x5ec3e1817b0206 0x173c1b1805486db) (w 0x1bc202ac5670c4e 0x1de402a836385ee 0x204476832506da 0x51c206810304b6)))))))) (q (q (q (q (q (q (w 0x1560ea817b059a 0x51c16a82cd0a51 0x20ec315410382f6 0x142c6c1830310ce) (w 0x1ec2192c567080a 0x51c19282510206 0xa4c2b3805503aa 0xb3437887c280ab)) (q (w 0x13ac384410382f6 0x772192c7dd04a3 0x12c41da8c390422 0x189c2a884271076) (w 0x15408182f70c56 0x159c0ea814702f6 0xec5214055829a 0xee0af84c90a0a))) (q (q (w 0x244417b82150685 0x93c129825d05da 0xec3dd82970336 0x2f6427181a106c2) (w 0x1a4435484c902be 0x255404086f908f6 0x444017403b88fa 0xa6400882968207)) (q (w 0x51e1bd8c368023 0x5e42bc89251a31 0x5e6004814f02fe 0x16c204ac095042d) (w 0x62460f86110132 0x5fe2e786668133 0x14c20c4c57501bd 0x2a820eac3e90832)))) (q (q (q (w 0x10e446441dd8476 0x1df42d687b08533 0x82c152c2a50fba 0x18a4313849b15d6) (w 0x1f4c1a683490586 0xa921a1c02f007a 0x54c18181e5035a 0x18742588a230776)) (q (w 0x7963e9849b1076 0x2c4c0a985610605 0x7943158aeb0416 0xd341a486070586) (w 0xd0c2f4802f007a 0x130c0998637057a 0x1e8a0f2c4c5027e 0x1f4c04086c7066e))) (q (q (w 0x31a4261803d054b 0x7945718143098a 0xa920f2c4c5005e 0xf4261833795c6) (w 0x102a1a1c143098a 0x28fc4e78303068e 0x4c409984c50c6e 0x50c09f83430693)) (q (w 0x19bc49083368687 0x130c31b8343057a 0x4cc0a1803d098a 0x6b461a8298866f) (w 0x19bc105819b15d6 0x31a416182bd02a6 0x50c2628637066e 0xcde26181e50266))))) (q (q (q (q (w 0x54c54f823d0389 0x2c0406443438586 0x36c43be815304f2 0x130c470803d01ea) (w 0xcee19d841e8193 0x8f42d1837f1441 0x54c28588a70686 0x131415e82c30192)) (q (w 0x18dc0968145027e 0x31a415240c983ca 0xcdc3c8833b0192 0xf4261814303ca) (w 0x197c48f40c9898a 0x1f0c3f8825b05fe 0x32415582bf0f46 0xbfc31941e587de))) (q (q (w 0x8f601f87c30fe2 0x1ccc0a985ab0605 0x18dc24b82b502e6 0x8f219bc199098a) (w 0x23b4040423d8192 0x20541de84c71b3e 0x1fac3d18153035a 0x79419b823d058e)) (q (w 0x11fc0cc84c30c6e 0x13143e983ef007e 0x7963f984c3175e 0xbfc3e0803f0de1) (w 0x130c0f287c10fce 0x1ac43b841e58192 0xfc06481e50ed6 0x6b418141e58f62)))) (q (q (q (w 0x18dc106820915ca 0x8f63fc87a2835b 0x20443b81ad02aa 0x66401f84c502a6) (w 0x20443b823c866f 0x356c181423d807e 0x55410784f71512 0x189c3158607047a)) (q (w 0x664261863703be 0xafc15c83371b56 0xafc0a982f7058e 0xfc223423d858e) (w 0xb6a19bc0c90422 0xcee12d87f919e2 0x21ec19d86f10f3d 0xcdc040847910ee))) (q (q (w 0xfc0648637047a 0x1ec43b682b90332 0x4ec41d423d83ca 0x313c2ce83031446) (w 0xa2c36d828f1abe 0x131431b823102a6 0xcde0c881990986 0x15b219dc1411315)) (q (w 0xb2c0a98d0b03b6 0x3240c883370676 0x6b40a943378332 0xd0e15a833b82e6) (w 0x2f94614853b0ad9 0x18dc1a182cb1432 0x23dc09d832c8597 0x32426282cb0686)))))) (q (q (q (q (w 0x14ec20542cb8332 0xe221a1c6370412 0x1484511434d883a 0x3cc105883b0a76) (w 0x130c31b80a3026e 0x5d40bc80bd098a 0x66426289030686 0x3b205ec151029e)) (q (w 0x4ec19487dd08c6 0x1f4c06484c30386 0x21040cc803f098a 0x6640a8849b0c6e) (w 0xa341a680bd04aa 0x1b6c14782851abe 0xcdc16582ab0516 0x8f43b684c50986))) (q (q (w 0xc0a05ec1e50f62 0x64450c8be5036e 0x224417488c681db 0x82c6b7863482eb) (w 0x4dc0ba85e5111a 0x32431b80f7026a 0x4d62a6819901da 0x1f741f7847f0fd5)) (q (w 0x1a8408787c282f3 0x5e43d182970d0e 0x302c19781ad02aa 0x1d042618d8911c2) (w 0x3b417a824f05e2 0x4d40cc80c90a9a 0x3b46b884c50fa6 0x4d4178854d0332)))) (w 0x2f3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,481935193276989502),(7,20605366681673887102344423472401563686),(8,767611684168092490135369007144),(10,1751915099662180358),(11,121510666362994),(12,71939572589096243238879400),(14,116009685147786),(15,8634116658627051675711),(17,14429937839),(18,9335043359741414219838),(19,8389353535),(20,391847256133091353),(21,463919145969762326),(22,128103306305670),(23,139102583791803),(27,623996742093032378955101233304),(29,5030322340257216016435964088344623),(30,1581239),(31,516155),(33,9335174030110903435433),(34,100953940049995807582715918),(37,846779546564911218),(38,1053962723422060682),(40,1581084),(41,15717511525130361974661126),(42,139104395567159),(43,8486484127352355643474),(44,1761343),(46,9298276030114096889970),(48,1135043460707270770),(49,693632411631820823),(54,8781492448984833335435),(56,8671010148973494280327),(60,67103352950421348783612042),(61,16175194339),(64,3440702),(65,1630361895557357579),(73,72846414577305448010981467),(74,1017911382321029234),(75,1932160244524965910),(76,8338914727845095194738),(77,8338910223695779127410),(78,136901480013971),(82,35738289143856),(83,1080990368768991279),(84,954879131560116373),(85,15772377263),(89,134155586650226),(94,1040454121952272408),(95,1540287703315832914),(96,999895334879699079),(99,824256600088977543),(100,127008559865971),(102,8486502191233452327059),(107,963870386017198219),(109,74960116115554162912509990),(110,9335133493863415980146),(111,75264524673637914204905686),(112,1139513522344231051),(114,12885418031),(117,130853696299178),(118,8523400167586799100019),(119,1824007880823758854),(122,138553096355996),(125,6936818041062914310258),(126,138554573144173),(127,8080516178031825715357),(129,139101174456495),(133,8634076146022420430995),(134,67103463626389338171990131),(135,11806974655902626881598),(136,118210453528751),(137,16175030447),(138,70730240963626690646532234),(139,1558296054712582170),(140,1099002568590942322),(141,9298240006267967332527),(142,105565600006207),(143,31132016818603418980769802),(144,1558296054712647706),(145,1099002566376079474),(148,842266599142613106),(154,8523400167585456791667),(163,1071983719471456422),(165,222104838832168),(172,15975362285431414972430),(176,12618090917005437362198),(178,74962256325246109491781767),(179,2547774),(180,792729753094529159),(182,120410684416142),(183,1071983720075288745),(186,69822365989283351690920078),(187,1071983716652630151),(188,69823694172874906585473139),(189,1139543209829310519),(190,1558296054712647754),(191,115456573587507),(192,1540279456911376406),(196,9187564043226314383574),(197,896339319089546933522122850346),(199,623994324019996187069093634221),(201,1040455770481967273),(204,14966702233),(207,463903200903553035),(210,76473745609629776360145010),(211,17531121683048928624328710),(213,5132066197616139823258006413705330),(221,129205234262155),(222,8523400165387843002538),(223,1441257446358351934),(226,5050916750347811115568139888599155),(228,100617260679306),(231,940939013525403961419945697309),(232,139104932995265),(234,4243192540849809039422),(235,66497856833793073716871316),(236,3506238),(238,9187564043224904753297),(240,1139547609687761010),(241,76170997623352613364146330),(246,130845172359183),(247,12952395791),(252,1634928167951753242),(254,15503966383),(256,12886327359),(258,12618554848791562485782),(267,124258908258418),(270,508963937866727472),(271,1540278906820018198),(273,8486322008206566809615),(274,4362461201),(276,76473745654655874680357037),(282,127005338443921),(288,1062978720179241074),(291,864788446912544912),(292,1540279456911474710),(293,1139547609016713330),(294,75263971199249311713116274),(296,70730203930484069596905531),(298,1139543212648005808),(299,109412398879118454434881627),(300,93694961032858202682998803),(303,139102919409821),(304,97863179329587),(305,34456525915544702910005271),(307,100617462112370),(308,103366643851411),(309,102816485367922),(311,102816619585650),(312,100617327632498),(313,102816350888050),(314,16443080872),(315,1121525515335147634),(316,819754100241612915),(317,837770147146031219),(320,35363220289262872636243974),(328,842273747377504395),(332,1135039063197958186),(338,65894353195199540492959806),(340,71032730835103356953141386),(343,91280319496422626523734054),(344,1135026965348319346),(345,4169428079252894523406),(349,120410953375858),(352,134155586125907),(354,129208120270962),(358,12885418039),(359,4243043903368260198426),(360,136351657074840),(365,1414163272303001642),(366,67102467326551930696827030),(367,1414163272302936090),(368,1414162721943142426),(369,3121214),(371,8670992137874325233798),(373,563008783400542234),(384,1558295504352788506),(385,15705333875),(389,12953436223),(390,1747465378990456861),(391,6899906540167461298326),(393,1139531665628430507),(400,124808731189362),(401,175926223028272),(402,8634058096982918414395),(403,9298276025714439249980),(408,68723839295536),(409,9298244511517398925481),(410,238048629882927),(412,10035389090458142646279),(413,4685788804385340815992760294506611),(415,999917324843294791),(416,175926223028284),(418,139104933027954),(419,72846562070181698247786638),(420,614088083179721487407320858739),(423,222656742391880),(433,12684107838),(436,206716307046488),(437,9335137989766931775669),(439,76473192036149335736828076),(440,72846266976328511858794669),(441,5132046387552089907998960790126707),(446,206716307144808),(448,1121528814205919401),(450,6936818041062712983666),(451,106115557187752),(454,3357685765020355543046),(457,120410684416114),(458,589330491430671611160876916851),(459,8634076146574324023435),(460,120409141239978),(463,563012631691485213),(464,1058472368484507787),(465,1630361895557537869),(466,183624683593798),(467,118211661160562),(471,134704335839346),(472,1071985919098724522),(473,1058470172212961421),(479,517948045967941670),(480,1657386792527724592),(481,79169199677487),(482,8486502191235264069775),(483,1711436585126035516),(484,183623811153990),(485,1949786),(486,183623811121166),(487,183623408467982),(489,224307956056145),(490,1657386792527921200),(491,12322934006825852723217),(493,544997681681326097),(495,22016522520879161135752485751445228994614133088398),(496,1711436585663037500),(497,122057536135311),(501,1035946125889323158),(502,13356510121307381653551),(505,76473745587107379774406770),(506,8855473083360102506543),(508,1711436585662906428),(509,1139543212648366256),(510,481918149437308975),(511,136905641074802),(513,1657386792259289136),(515,986406529451376754),(516,121510397894811),(517,614090803558139192279955792038),(518,15436898419),(520,921139219441970303187357696050),(521,12618117929805699014681),(529,896344759624742164816829767787),(530,1693419988063027285),(532,5132043911671826865291874843050099),(535,562985691710357533),(536,34088551858198),(537,9298280537014675341427),(538,75264524673637914204881069),(539,6936818041063652671602),(540,16913219647),(542,70730204092648840621416495),(543,968358591810584710),(544,1139547610761887858),(546,66528238829630),(547,105557277507632),(555,1040428282691068039),(556,767594763966616525298762965014),(558,842273746773524594),(559,1932092074401251350),(562,70730351788231059991249010),(563,136903761952921),(564,120409074057386),(567,136354006220952),(568,968370137488081042),(570,1139534964968824946),(571,3383358),(572,3407934),(573,3539006),(574,3473470),(575,481935743771099198),(576,1099002568859426930),(577,124259646742642),(579,279253416822489110),(580,13577366650333239771216),(581,8338932741693915963506),(582,55012618834602977764950150),(583,4612172457219889520669),(584,1121520566459342962),(586,63145672581771598898732953907856498786),(587,1040433780785995891),(590,4243237584543737692202),(593,76473192009125538680750227),(597,4280162589091381624882),(599,66524816007216),(601,517946396431958042),(602,9335174018015335997554),(604,1085494518957400233),(605,16174669967),(606,1558304301117038618),(607,4243233078744013266991),(615,9003029041347177382002),(617,8191340768108660023410),(618,4243215057748501389374),(620,1040432131384664214),(621,1135035763588825114),(623,124259378307186),(626,1017933926738862194),(627,100617059172495),(629,119857236893723),(630,6863013045421294633075),(631,9335174021861613166706),(632,8855256894083166822423),(633,76170997641370311213834382),(636,119854485659731),(637,37782031258274703375573032),(642,13208413748962376736809),(643,67103463626397585247453299),(647,58337570698438026057629811),(650,6899902034917157068915),(652,4827785482278861670450124139454486),(653,6125901788082387373775800200724527),(654,4243233078742872473638),(655,5111781311226268831380319266767016),(658,36574175493948582075613232),(660,105565599793214),(661,32342566095817770724089870),(664,522480785270915134),(665,1139547610090455154),(666,4243165518152533000218),(667,8781442908838840983698),(668,1099009712664731762),(671,8671014676764995158130),(672,9335169526508390031475),(673,8228090130622173274247),(674,1099002566443196530),(677,846779546565165170),(678,14966808757),(680,1139547610761625714),(682,7748434218219788238910),(683,70124781907120297960218711),(685,62126769553455),(686,1139534962686836850),(689,4612194984016132833342),(692,1062978719843836079),(693,76473708626048742719709299),(696,76171182144862937689718954),(703,563013732344234046),(706,9335174026812032729202),(708,56523849896095908864639110),(709,1121511768487010418),(711,986406527370879090),(713,9335174027361318928498),(716,37783101309053013345042446),(717,12765664862997775466522),(719,8670816494190054449266),(725,8671010168765240697005),(733,1139534963089514610),(734,409868252719071246),(736,1139547609687883890),(737,1032495794575179479632694444058),(738,9335174026812368273522),(739,113652751979878864227467316),(740,279249568330498086),(744,13872514559911175839769),(745,126456051392551),(746,134154512908402),(747,7785363769252576936051),(750,1058472919582482546),(751,517946946456313882),(752,74962440720620453369135219),(753,1121525514999603314),(757,9335174029561348718773),(758,66527433523262),(759,486447589735514154),(760,626472622171607639805522198643),(761,1121528813870399654),(765,108203325485551235583762519),(766,9335169526510470668403),(767,569519521498012310903213572211),(768,75264155635162102235725938),(769,66195625441946407068024947),(773,968376736503914610),(776,124255217016946),(777,463901001343385614),(778,9335174026808475754610),(779,9187564043225642999922),(780,69823546729544850863652978),(783,1044962120431878259),(790,1085494517749383337),(791,842273747041992818),(792,579423041849184339849221587059),(793,4612231017210392854588),(797,175926223003677),(798,1135026965751185471),(799,563009333223759931),(800,886401642303803698613202640937),(801,4362584112),(802,1441214007528112188),(803,213856219643910),(804,1121528813870252208),(805,103915929870504),(806,224853617901608),(807,222652312666118),(808,224851335921670),(809,792729752825872427),(810,76473745587107379573063794),(811,13577366650333239574576),(812,72540862402183061842698299),(813,1139547610090717298),(814,3547451),(816,4612194984013313998865),(817,3514641),(818,623997044324505298112966164651),(820,1139547610493419634),(821,4612194984014522073136),(822,3187043),(824,162181455118376),(825,1139516821147631770),(826,218258695880776),(827,128658296430691),(828,136354006147224),(829,69823362077433436214272115),(830,175926223011887),(831,481939041164967978),(832,604181540218852525506794217586),(833,3547439),(834,981904029939548275),(836,846779546565034098),(837,1085498914386649202),(838,4243161012903638188054),(840,3547447),(841,3383611),(842,9664208943),(843,8670811987839701573747),(844,3948067152569081397310),(845,1135039060379123759),(846,13208332681418425950255),(847,7505070978810781986962331767668786),(850,842273745968218226),(852,3547457),(853,129204361674891),(854,3099395317538511470598),(855,1441220604597854256),(856,68723839320123),(857,224306009833544),(858,75264192533143952200892568),(859,9187564043223696793773),(860,6899902032168378056819),(861,896319142465953906),(862,3514703),(865,71939757254718454488228009),(867,3449175),(869,3514711),(870,1121520566325100658),(872,3383643),(873,3416411),(876,3514715),(877,16980345013),(878,1824024375511933004),(880,579421831926794652037478334490),(883,9335174018562608398450),(884,1504264402646474766),(885,11745222672),(886,409863304178384925),(887,76171182131349937167130738),(888,4362584124),(889,1657386792527601681),(890,1139547609419292786),(891,1499200),(892,3449191),(893,1017931725836279922),(895,11878801470),(897,1139527816330846322),(898,1058472920589369458),(900,1053892896446988314),(902,6863013050369096867955),(903,1139547609688113266),(904,71031291772857637833588850),(905,544997681681326127),(906,2940990),(907,8892389100502721577075),(909,4612208498113751007292),(910,69823804974938738677637293),(911,950359589014364275),(912,623996741539576004203577925746),(913,13577920657409238900753),(916,118761685827734),(918,105565331505215),(919,1085494518353567920),(920,7084252354570109820987),(921,8781690634858845749382),(922,544997684231733310),(925,1071959527732404363),(926,12885409840),(928,1253439),(931,1558366974286454810),(933,1058470169796796589),(945,3837386676579804241942),(955,1135009371148263485),(963,111834013960417611940257874),(964,9664602193),(966,12215238719),(970,1080959577744744497),(990,8892402627797499715784),(1010,8892389116449197031599),(1020,1396179110363324454),(1029,8228117154418960777384),(1034,8892402629446565486765),(1036,136354877808745),(1038,3449209),(1040,1117012018828288152),(1042,105563586273341),(1047,1035946125889290374),(1048,3481959),(1050,100617260703894),(1051,8855473083357954695207),(1054,1058448728514674830),(1055,11142297321521979711530),(1058,8191327264458348617875),(1060,100617462005910),(1061,1504261105521393734),(1062,75264635318068610969821394),(1064,118209782169742),(1065,75264635367608206870896850),(1066,1035948325248360595),(1068,1085463729074946190),(1072,102266796662930),(1073,139104596893867),(1081,3481935),(1083,3449143),(1088,16175055023),(1089,3481903),(1090,581901339926824181354634535080),(1091,14698111110),(1094,842272098110234792),(1096,1040432131183337622),(1097,139103053766856),(1098,3416445),(1100,999919526350078094),(1103,102814740201606),(1104,12550627462),(1105,999895334879674507),(1106,999901933358727307),(1107,1121528813870252205),(1108,12886392895),(1112,3383631),(1114,8781492448984833540251),(1116,1139544860908806312),(1119,71939609505102388794671246),(1120,1085494517078286505),(1121,1616840100485316630),(1122,1044962120432017583),(1124,9298240005717673623594),(1126,9298212941231439749181),(1127,13208413754460270542886),(1130,9187564045425672847533),(1134,9799082127),(1135,3481969),(1136,138553096110173),(1138,10402971706),(1139,3383659),(1142,3449203),(1149,8486484158686758821927),(1151,8670987648018593210506),(1152,12550840474),(1154,131953073455153),(1157,1071953480082833547),(1158,16040878255),(1159,1918659564040838266886),(1162,3416435),(1165,999901931882307726),(1166,91277847263391892178780174),(1168,75264413790487296104325262),(1170,11745247375),(1172,14430126233),(1173,102816283992218),(1176,129205167079563),(1180,1071985919098314891),(1182,856725237389530740534217719834),(1187,131945757810705),(1188,130853629149353),(1193,8781492451183856763022),(1194,3481963),(1197,8781492448434943377550),(1202,3416427),(1205,995415378779332754),(1208,12282331289),(1211,1085494517279613073),(1212,1396207697866973206),(1213,14020088508102268911676),(1218,999917328870744214),(1219,999919527894032538),(1222,74962293218737005958660296),(1223,136352328163480),(1226,1071953480082743435),(1230,8634112159971199967296),(1231,11142112670088899674129),(1234,1058448728514699406),(1239,8486326530506415587462),(1240,17833685210871661313736710),(1241,136355885326525),(1242,1058448728581857422),(1245,869297544030929050),(1248,119311374540934),(1250,136905573990569),(1252,2292179712603690545416527254003726),(1258,8634076146574324023500),(1260,15906349224),(1261,1441220604597878813),(1264,120409141239986),(1267,8670811988390866763918),(1274,8523413698177427456135),(1275,132502896590993),(1276,1098976171720892499),(1277,71939757254709658328088714),(1278,8633923006042299809964),(1279,1121528814340014249),(1280,9335137998015014060236),(1281,1044957720237236295),(1282,1504281447962853390),(1285,11142342363015744405542),(1289,16175161566),(1290,13208413754460270772294),(1291,235303877877822),(1295,15772475614),(1297,8781695141208057888968),(1298,1121530463808970968),(1301,28724166703),(1302,1949915),(1303,75264118773201901591347400),(1304,16107307089),(1305,15772401839),(1307,8781713157805590659276),(1311,8671010148973494321294),(1313,1396151622304153638),(1317,9335124487216131694765),(1318,8633918497494601515146),(1319,1053958323832209555),(1322,1098928342696615987),(1323,102265117949968),(1325,16175128798),(1328,1842040971433844776),(1332,12282159242),(1334,1121528812326477993),(1335,9335052420824926757018),(1336,136349978918928),(1337,1396179110363324438),(1338,8191340759862054609031),(1340,8191201148271659737230),(1345,120960977551547),(1346,8523395679382683443335),(1347,175930249584699),(1350,8781492448434943303822),(1351,16711688364),(1353,1441257438237409340),(1355,1139539913509036205),(1356,27506272508045244336586758),(1359,9298280541962477576307),(1360,1121528813870227632),(1362,75264524673637914204881096),(1363,111829881547431942942285874),(1365,96218677321870),(1370,1949911),(1373,139103053611165),(1379,12618090910408166268998),(1383,1085494517279621265),(1388,120960977551514),(1389,15973703895),(1391,91277847448039477437923375),(1393,1523775),(1397,130304208887976),(1398,235850210787342),(1401,1139543212648243404),(1402,109417084915129658790273098),(1403,1932092624492707862),(1405,623994626214584615929455706284),(1408,1058452027854921882),(1418,1139544862318362829),(1421,132505379938449),(1422,136903762043084),(1427,14295900304),(1428,1139513522210095274),(1433,842273746773524627),(1438,842273747645841542),(1439,14314966168713455632424),(1444,1085495067303846033),(1446,968374537145409671),(1458,1139544861915488429),(1459,1071953479478657070),(1460,139101174472872),(1465,1071983718196101225),(1479,11437373172956054994969),(1488,68613440138143526198296711),(1490,1071985916481233065),(1492,648596970684858415),(1493,1058448728716075162),(1498,1747432393037717551),(1499,1819489987075645487),(1501,102816485294234),(1502,1139531114798727325),(1505,121510666264714),(1507,1071984270166769763),(1508,1657386792259166225),(1509,1058449279075868826),(1512,981904030141407378),(1513,139102986346675),(1514,8892402596457726746766),(1516,1630361895557619754),(1519,8670987650769452613770),(1529,8191327264457341853834),(1535,15975159617400802197518),(1539,1139540462124204220),(1543,1085496717980590253),(1546,1121496924408742032),(1547,1067475718978773158),(1548,8486502191235264069766),(1556,1071985366658310313),(1560,13577348635934797389872),(1561,1441214007528054831),(1562,1121528814205984944),(1568,9335151499467107565724),(1570,111829918476942290041921591),(1571,1071985915339841611),(1573,104581381609640741120475162),(1576,1049460773398061206),(1578,9187564047073665196177),(1580,16108036313),(1581,13355929156955920621615),(1584,136349643120727),(1588,136353804386393),(1589,1949851),(1591,1071984816164249742),(1596,1071959527463968907),(1599,9298158927726081425501),(1603,119311374590104),(1609,13208386729564038815782),(1613,119860794843274),(1614,16711606444),(1620,130853696299174),(1621,1139541010403442861),(1623,56826413428426639160983694),(1624,842273747646120104),(1626,1693419988130340967),(1627,1058449279075877039),(1638,999919527893614667),(1640,8671010152272834715817),(1641,1441218405574500369),(1650,14630608971),(1654,1139516821147631786),(1655,75264524642109965081100456),(1662,139104664068210),(1663,136905640812658),(1666,13355960682153648021546),(1670,8781442908838773768327),(1672,98967926202513),(1673,8781695141208057888977),(1674,117661771554950),(1688,74962256293718160435437736),(1701,120960977617050),(1705,950361788171845811),(1708,1139543212648169648),(1709,1071985917487882413),(1714,9335137999664952344752),(1717,13429788193594314154028),(1724,1826902),(1726,13208332681419566800943),(1729,1121528813870096557),(1731,9335137985368885264541),(1732,139100906021032),(1739,1286160),(1740,8634098644228005576842),(1741,886437612163515885524823236655),(1742,13355924648408021164079),(1745,71335294344913888814252206),(1748,990912328102002771),(1749,98967926169768),(1753,9335151511563211907253),(1761,1080995317913796655),(1763,9298212957725321977899),(1764,74961592138866218084008086),(1768,131957099831405),(1779,109412398870107955571154991),(1780,13356005721448725102683)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2571237 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc40bc864b0379 0x4d42a6819901da 0x664076854d111a 0x6c464d871681db) (w 0x10d46c183030376 0x13142618637114e 0x2f4076876c826b 0x3b60828514817b)) (q (w 0x54c0d4813310b1 0x36606c80bc82f3 0x1ec43d182cf0ef9 0xd5a0d6c4eb0f86) (w 0x1ec20d8c46b1542 0x10c21941ad835a 0x142c3248557164e 0x190a021c7d318d2))) (q (q (w 0xa140e441bb8456 0x72631b81731216 0x11ea0f2c6950ded 0x8f60f38795066a) (w 0x72626281c90675 0x1e440b984e70419 0x22fa0f2c1e50c6e 0x18dc08e81330262)) (q (w 0xb3e34687dc8597 0xa9402181bb0fd9 0x130c16587c30eb6 0x13140f280c901b2) (w 0x6ee34a87c28087 0x32402181e58f22 0x1e8c16682a48087 0x32406c80430896)))) (q (q (q (w 0x6c2152c4c3098a 0x6c63978649164e 0x8f20e4c2b70391 0x6c40e487910402) (w 0x10c23782a50dee 0x10e06480d9098a 0x8dc11882751449 0x844064873c8363)) (q (w 0x16ac0a941c98086 0x6445348891050a 0x10c00f81730d56 0x3240e482010392) (w 0x3240e482cd0f46 0x36242f58348803f 0x28fc09e8d110476 0x130c08e863d0596))) (q (q (w 0x8d403980d90192 0x1c40044043803e 0x17ac0b2800880e3 0xc6413480710606) (w 0x8ec31b8d1101da 0x4f40d64071803e 0x7c06480710986 0x47609e801e80e3)) (q (w 0x1f0c3f9842f0ef9 0x3241088071023a 0x9a400440718086 0x26d40a988c90632) (w 0x130c0d6806d151a 0x1cc31b820b0336 0x4761df87b080db 0x2bac36d87bd0d69))))) (q (q (q (q (w 0x142c0e283df0ade 0x82c0ee8649186a 0x1e8a0b2c9770c6e 0x1cc1068155023a) (w 0x18dc00f804300e2 0x288c28080da823b 0x59408e89b50606 0x55409e806d12ee)) (q (w 0x10c0388457041a 0x36431b80c90986 0x8d403984c50fa6 0x1fb2021c131003e) (w 0x1e8c23d86a91866 0x10c39687910f86 0x634501406d8192 0x1a343658557043e))) (q (q (w 0x1f743e983ef1456 0x1cb43c887d3016e 0x36426180bd0a16 0x1b40648043098a) (w 0x31a4167406d8f46 0x1b405e87a3016e 0x13143e980430e5a 0x10e06c80c90986)) (q (w 0xdac18184b902a5 0x8442a08acf04aa 0x1b6378864305ee 0x5f43f884251531) (w 0x2d4058806d0936 0x20741f7868d158e 0x1fb2036c7dd0102 0x1b2c03680718ab6)))) (q (q (q (w 0x1b66348a2b0db2 0x20440e85d10fe5 0x1b63e9806d0fe2 0x282a05ec8d500e1) (w 0x1ccc0d087ed02aa 0x2f418187eb086a 0x131431b84970f62 0x11ec34180430dee)) (q (w 0x2f409a8070817b 0x7c03680430dee 0x10c37b84c501b2 0x1bdc37f84c30192) (w 0x13140368c9d0086 0x1bdc00f80d90986 0x3272036c0c90086 0x10c0b984c50cf6))) (q (q (w 0x29a426c4071803e 0x1c469883030372 0x19ec5ea820f02a6 0x13140b98073046a) (w 0x7e021801f0c6e 0x3643c8806d0ed9 0x32400f8201003e 0x10e2be8732803f)) (q (w 0x1b62be801f0c71 0x50c06b40718f22 0xc0c02140bd914a 0x54c03b8cd102d6) (w 0x37c54f40438622 0x1cc43e740c9954a 0xb8c4bd40d98eee 0x37e05b802a81b7)))))) (q (q (q (q (q (w 0x1c3208ec4c31131 0x153c1ea40d581aa 0x4d622f81d88263 0x36606c87770f59) (w 0x172423d822317fd 0x15d40e783ca82cb 0x11ec341899e835b 0x9143c8875b0342)) (q (w 0xfc3f582110472 0xd6428c41b98f62 0x2f6420980b7098e 0x1f743e9876d18d2) (w 0x18e45168ab50332 0x6b43f981d10fe2 0xf43d185d30aea 0x6b601f87910342))) (q (q (w 0x1fac0d681ef1239 0x76436c86cb0f22 0x197434184770e72 0xfc23c896508f6) (w 0x73c3ee41ad80a2 0x1b6439c865d0226 0xfc0ec847708f6 0x1e8c3f5817b0fe6)) (q (w 0x25e20bdc1ad007a 0x2654485804700c6 0xe9c3e941c38386 0x4ac3fc8b8f0146) (w 0x82c0aa8925025e 0x20443b81c30412 0x5ec0a98285051a 0xfc61481430eda)))) (q (q (q (w 0x1df42bb803d0f46 0x6e43d881ad027e 0xa6c63580628147 0x1ec401f815503fe) (w 0x50c3b6803d0f46 0xfc04088771952 0x1fca075c0eb0f62 0x12cc182824f0a66)) (q (w 0xa6a097c2df05c2 0x3a40318431023e 0x80c168812f01ce 0x1db409f877d0336) (w 0x197404088770286 0xfc01e87a308f6 0x15f43f4890d038e 0x1fcc182871a81d3))) (q (q (w 0x173c65a87f10a66 0xfc127825b0a72 0x47e2be87e9121a 0x2460c840119c9) (w 0x228c02d8077140a 0x1f4c056806380c6 0x81a097c7a3016e 0x10c40aa812f0256)) (q (w 0x15f4074811f052e 0x1df40a280eb0c6e 0x1af40a1876d027e 0x20443b881d03b2) (w 0x28c3f6803d0f46 0x3a63d8803f0fd6 0x39c095865305c1 0x2b405b87d300c6))))) (q (q (q (q (w 0x47c14b843102aa 0x76435e86370afa 0x19740408877103a 0x18e01f87a308f6) (w 0xe2c67284070fa5 0xa6c3fc8a05016e 0x82c0aa805b0256 0x3a403181c30412)) (q (w 0x76404086bd10ee 0x50c0a2877d0eda 0x1e8c3d8803f027e 0x1fac05187ed007a) (w 0x130c00e813880c7 0x1f7408480e9809a 0x8e41a3809318f2 0x24e0a1813f0146))) (q (q (w 0x31e40cd80e90531 0xe6421c40e98416 0xd2c0fb80eb8cd6 0xa6208fc7f30422) (w 0x82c074819b0212 0x28c43f687eb023e 0x3a60a287f30126 0x130c21b8a790c61)) (q (w 0x66c0da82990212 0x83410782330696 0x1fcc049811101d2 0xfc108866081d3) (w 0x3a408fc7b100c6 0x1d6c3f580930fda 0x1faa049c7f3028a 0x3a60a2875b023e)))) (q (q (q (w 0x8441a581fb01d5 0x3ae2bb87ed0fe6 0x237c2448a8f1031 0x87c10386c90352) (w 0x13409c83e5003a 0xd7405e87eb0212 0x1fa401e81110fa6 0x1f7421c8698803b)) (q (w 0x1f4c05b80eb003a 0x28c43f480e90222 0x18dc2bb857d0fda 0xf43d187eb0126) (w 0x1fcc0a1876d028a 0x55430f84d2803b 0xa6c1ac838b19ca 0x14043f486e9140a))) (q (q (w 0x158c15986bd10ee 0x1d6c3f581d90102 0x1fa433b89c88127 0x4541c9819b00da) (w 0x2dc0498439009a 0x3f407481110fa6 0x1e8c3f587ed1462 0x1d6c0a1876d007a)) (q (w 0x4ac02d87f3028a 0x1d403b80090266 0x740998881003a 0x193c02f807e803b) (w 0x154c0c2814b00a6 0x29cc1e087f9015e 0x1c2c13e80dd0672 0x8740a9866310ee))))))) (q (q (q (q (q (q (w 0x8b40ec808108ee 0x1fb451882110466 0x1ec40518063007e 0x1db43ad801d0206) (w 0x4fc0a181450efa 0x7601e87a30fd6 0x147a029c4770e15 0x3f4296405f8666)) (q (w 0xd8c3e14063898e 0xf94125407f9152 0x10c4365824f0492 0x1db4049c0b703b2) (w 0x15441dc80af88ce 0xbc454807f0b82 0x1fe22587a30fa6 0x1c0410d86a90645))) (q (q (w 0x1e442b38c5b0fda 0xf44628c9d0f86 0x131c1bd80930f46 0x1f4c32a83570eda) (w 0x112c58e842108ce 0xfc3f583450c1a 0x17042a883b90a9e 0x144455d825081bb)) (q (w 0x1ec401f87dd01ba 0x1db206ec5c10936 0x1834225809301c6 0x24e01f87a3068a) (w 0x164c195849b0649 0x31644ec81530e1e 0x24c28585130a22 0x2ba049c03f0516)))) (q (q (q (w 0x224c288860d0896 0x17042a880dd0772 0xfc3d183450126 0x1344091409385aa) (w 0x24e1a282d50126 0xd0410882f704a9 0x44c47f40af8646 0x64c0a940e98742)) (q (w 0x1bbc0db85bb1496 0x832075c2c50afa 0x137c2674111846e 0x1c3c58a8b1c8227) (w 0x49a08fc017068a 0x368c1388611012a 0x2f0c29e80090766 0x26c4fd8bdf0736))) (q (q (w 0x12dc4ea4095898a 0x15f40b58110824f 0x4ae37087be8223 0x9e2037c06f0271) (w 0x2eec0a9412f97a6 0x15ec0db89a512b6 0x110c2108dc882d7 0x61631b8ba482f7)) (q (w 0x111c3e182ff0fe5 0x4a400441938f62 0x6dc03b8137035b 0x70e4a3875a8373) (w 0x20920c9c1930f86 0x3ee17b87f301f6 0x2704002807f10c1 0x51c236841b0496))))) (q (q (q (q (w 0xadc37a863709fa 0x1314163818d032e 0x65e26283f280ff 0x1bd40cb807f09a1) (w 0x1ea4278829a80ff 0x2042ad8877106e 0x3943e184c50fa6 0x1894092832c838b)) (q (w 0x25240c2853b0c4e 0x1c1415b81c50f22 0x321c0cb807f15e6 0x131431b86f5068a) (w 0xb0c163814d029e 0x44e262811280ff 0x1e8c014c0290ed9 0x11b420d85d5049e))) (q (q (w 0xb1c31b84d1028e 0x634161863d0fa6 0x131403f86090226 0x1db406f87e88227) (w 0x18f426287d3058e 0x1c143d182c300fe 0xb1c643844b0226 0x1fc3f940df898a)) (q (w 0x37e15b80de8227 0x18dc4ff83b70701 0x1f0c35887b0828f 0x6140f241978fe6) (w 0x51c1c08b1b0ade 0x51e0a6863713fe 0xbbc10881371a19 0x93c32182f701f6)))) (q (q (q (w 0x6143f580290e36 0x51c3f6855b0f22 0x65c08987a30f86 0xffc15b87d30c7a) (w 0x1fc06f89c50b9e 0x131431b82c70586 0x1d2c36181528053 0x1fe262848b0c6e)) (q (w 0x39423b86a11525 0x1a4033864681bf 0xb5c17687b680cf 0x2ed403381f50336) (w 0x12bc127808d04fe 0x20dc403829b052e 0x20443b855b0f52 0x37c17b847d1106))) (q (q (w 0xa0c255408d867a 0x22d40d640df84fe 0x32dc0db838702d2 0x12ec63740fb98f2) (w 0x1c420680e9006e 0x40c2bb81e7007a 0xdc07d801c806f 0x50c11c85770586)) (q (w 0x4b452d403795c6 0xb4402f806d086e 0x296a02fccb70aee 0x2a3c49083710266) (w 0x40c01b838700be 0x15dc11c814315c6 0xde01e878d007a 0x17e57180230615)))))) (q (q (q (q (q (w 0x1b602f802f15c5 0x18c408a83e302d9 0x2b8c05e8109009a 0x2f602f84c3007a) (w 0x2c040b580430819 0xdc05e811b1796 0x2b8c02f810900da 0x10e03684390616)) (q (w 0xdc02180eb0039 0x13cc03b82e68087 0x7402fc1030236 0xf43c680370086) (w 0x27c4b5403795c6 0x33f413385d50db6 0x1b601b82008087 0x2282011c0230f21))) (q (q (w 0x2b8a04fcae3019e 0xd414040bd9142 0x2f6455383cf0b66 0xb3401f838f0992) (w 0x23b41f7835d006e 0x1b5c36a887312aa 0x39c3f5838f0b36 0x103447f80bd0016)) (q (w 0x2b8c084810509ae 0xc041c787ea8017 0x2c0b086c50da6 0x103447f80e707de) (w 0x2b8c084810509ae 0x2e57181090fba 0x27c005826f061d 0x1fa2005c06d15c6)))) (q (q (q (w 0x2b8c067807702ea 0x2e005806d017a 0x66c31481f917b1 0x254c1078319051e) (w 0x8bc60a403f95c6 0x2aac103842905a6 0xc3c13282e905ca 0x1f54264803f0aee)) (q (w 0x5d422e87db0fae 0x1dc0b8802713ce 0x1e3c0048a690fa2 0x42408080f70016) (w 0x2b8c07280e7020a 0x2e3a0803700b2 0x1dc09c89010a85 0x9e0058ae3019e))) (q (q (w 0x9c5348b330011 0xfe0368ae3036a 0x2cf202cc31d05e1 0xfc17a82a10522) (w 0x1b4013800b15c6 0xa7c0138588807f 0x2c571803f0546 0xdc454400b80da)) (q (w 0x63c0a9400b8016 0x171416282770fca 0x285a013c4c30052 0xe2c3f983c90d7a) (w 0x8bc6ad85510f12 0x54c44281db03be 0xd7426180290c6e 0x13143e980270fd2))))) (q (q (q (q (w 0x27e446140378016 0x140405b828509ba 0x33fc35a876d098e 0x1f4c3d182bf0bc6) (w 0xfe2618029098a 0x54c01b88150fd9 0x9c3f4835d007e 0xa426287d30c6e)) (q (w 0x2bac2d240378986 0xfe31b823110b2 0x48c0cd83451191 0x28c46888a8d0032) (w 0xa431b8153007e 0x2c1e884d10986 0x33fc2458122807f 0x1a641e7805b007e))) (q (q (w 0xe3c26887e906ba 0x1f4c23e88730fd6 0x18a01fc00b098a 0xa1414580b30bd6) (w 0x18e3f58cff0c2e 0x1fb45e486eb041d 0x1834512850109d2 0x6c461a406d8c6e)) (q (w 0x66c036834501fa 0x131c2968bd90a9e 0x1232036c7eb071e 0x5dc3ad80731a22) (w 0x1fb407e819b0de6 0x1b40d284350532 0x237c01f806302a6 0x11e423e838f12ca)))) (q (q (q (w 0x18dc01480370fd6 0x2c26287c30986 0x340a08a30806f 0x102c0aa829b085a) (w 0xfe00584c518d2 0xdf412785cf0165 0x288c0aa8501052e 0x18dc039897717aa)) (q (w 0x2c43b881d098a 0xf3c03e832280c7 0x11f4439838f001a 0x1b6005847b0d52) (w 0x1b41ac842d08b1 0x18dc01f80630eb6 0x20443b87eb0fe2 0xb640d3403f8016))) (q (q (w 0x10c418080910072 0x1b4c1af842d0856 0x171a01cc00b08f2 0x1fb46e8827d0b06) (w 0x82c4fb87251a22 0xe8c02d875b0dba 0xe400683cf00da 0x14b45ec819b0396)) (q (w 0xe3c3f881e70c6e 0x207423c89650fd6 0x2c23e88730102 0x84461887ec8073) (w 0x66c293820b13ee 0xa0c05240638c6e 0x154c2c38cb50c9a 0x19d436083d90c82)))))))) (q (q (q (q (q (q (q (w 0x18c2f783ab0d66 0xf3c036805b0eb6 0xfc3f4835d0d32 0x237c4398039098e) (w 0x11f41c7881d0df2 0x113422887eb0102 0x285201cc00b0fe2 0x2c3f487f10e2a)) (q (w 0x13140a08c68807f 0x1bb409d877c80c7 0x13143d88c690123 0x280435787f2813f) (w 0xec410587ed0422 0x237c354819b0de6 0x18dc23e847b013e 0x1fc3d880630eb6))) (q (q (w 0x1f4c3d180390986 0x2f62a7800b098a 0x2f42a3819b013d 0x130c31b807f0266) (w 0x13143e987a30072 0x6dc04887b0813f 0x131463487c30336 0xfc4c687ec8123)) (q (w 0x18dc64d839b06a2 0x2442a4403f8986 0x1fa41ae8637007e 0xf841d284fa807f) (w 0x137428285f90afe 0x11f444a86f910e6 0x24600584790102 0x15643f6822b0a49)))) (q (q (q (w 0xfc2a780910fe6 0xb141d087e906ba 0x18c3ad809f098e 0x1fc4228844d0072) (w 0x1e8c3e1844b006e 0x1ab201bc4c50fa6 0xc040198039874a 0x11341c685bd02fa)) (q (w 0xce00583ef08a2 0xf3c18080150d9d 0x2cfa00ac38d08b6 0x29432387b101be) (w 0x7b41c8805b107a 0xf3433b815502b6 0xdd426e84e10792 0x20437c863706ee))) (q (q (w 0x2ec05c847d10e6 0xfbc3f4835d026a 0x2eac3d8403f8016 0x311407387eb049e) (w 0x105c29a847f0956 0xcc01f8015082a 0x4d405b80b90176 0xd74369891510e6)) (q (w 0x7c3f4847908fa 0x1e8c3e1803707de 0xce00584c50fa6 0x1b2c35a81610051) (w 0xa6c3b1868f0a02 0x130c3f485d306ba 0x1f4c3d1876d016e 0x59a01bc00b098a))))) (q (q (q (q (w 0x2c029403f8016 0x29842a887f280a7 0xf4c2a780a505ee 0xa6c20183d502ae) (w 0x1fb410d803f00a6 0xa435a85010a16 0x2dc2278037003e 0x112c3d187c30eda)) (q (w 0x31a43e987910986 0x2c26280330332 0x170a019c4c30fba 0x167c49582f701ce) (w 0x2c0ec403784de 0x14e005847a807f 0x2ca2031c00b08ed 0x26ba048c1531962))) (q (q (w 0x1304232409f83ce 0x2f60058430814b 0x2c28e8295043d 0x3a600586f081cb) (w 0xb4a075c00b0a69 0x7ca07dc5330aba 0x2c0f841138016 0x46e00581f4822b)) (q (w 0xa6a091c00b0645 0x2c1a041338016 0x5360058296828f 0x276a0adc00b0539) (w 0x2c22241678016 0x206005808082d3 0x11f20bac00b08f1 0x2c23f41858016)))) (q (q (q (w 0x69e00584d4832f 0x14c20d6c00b0a39 0x2c31941b58016 0x71e00585bc838b) (w 0x17b20e4c00b0e69 0x2c01241cb8016 0x73e0058644804b 0x6fa0e8c00b0c85)) (q (w 0x2c01541bf8016 0x766005867e8057 0x285a087c00b021d 0x2c15741dd8016) (w 0x796005825883bf 0x156a0f6c00b0e11 0x2c29541f18016 0x3e005800e83e7))) (q (q (w 0x592006c00b0019 0x2c01d41658016 0x4d600581348077 0x127206dc00b01b5) (w 0x2c2aa41f58016 0x7e6005891c83ef 0x420fdc00b090d 0x2c29440118016)) (q (w 0x75600581d483ff 0x2ba100c00b171d 0x2c09540af8016 0x64e00581928257) (w 0x37a046c00b0119 0x1a44099400b8016 0x18c35040df80a6 0x5a40bf80bc840f)))))) (q (q (q (q (q (w 0x826262848a82ff 0x1992105c03d0a1d 0x180c025421d8aea 0x9e00f8026843f) (w 0x78a111c4c50499 0xc541b941e3952e 0x8be2ba8434845b 0x262119c2bb0925)) (q (w 0xcfc46742398df6 0xc8454241c98392 0x45211dc4c509a2 0x61211ec21900ca) (w 0x2bda122cc931062 0x5a405e803f0b5e 0x173c160424b816e 0x7d600781f4849b))) (q (q (w 0x9461ae8aed007d 0x9560e981db05e1 0x1720c7ca97031d 0x174c0fd405d80f6) (w 0x966056813283f7 0x1fac3d8815900a5 0x9a62e981de82b3 0x131439486850891)) (q (w 0x83c0c88daa84e3 0x3642ef420d841a 0x13144c28356841f 0x9de2af844084eb) (w 0xb601681950d69 0x6561568aeb0a95 0x6ac48084090b15 0x13146c48627032a)))) (q (q (q (w 0xa060d4879084fb 0x166c0be80f10071 0x58405880b5071a 0x114c00f87e906ba) (w 0x1f741f7876d089e 0xfc36c86cb0d7a 0x201cc4c50fa6 0x3a4128803504fe)) (q (w 0x2d41c78d05154e 0xaa40b087eb0162 0x7c07087e9081a 0xf43e182930eda) (w 0x259401f86cb0fba 0x1ec43e98175122a 0x31a415681530072 0x19c5da4001898a))) (q (q (w 0xe343c8800b04a2 0x2d408781d101d2 0x15c0b087eb0162 0x113c229801f0fd2) (w 0x1b2c3ee83ef0eda 0x1f4c03186a1007e 0x1fcc01c87b1098a 0x130c01e87c30002)) (q (w 0xd7400f87e88003 0x2e09a84c50fa6 0x1e8c05b87dd07de 0x13143e9876d0002) (w 0x2dc00540018986 0x1f741f782b70f46 0x31a400087d30eda 0x1342000c4c3098a))))) (q (q (q (q (w 0xbdc0df861501ba 0x120403180e90d42 0xab40a981e1068a 0x401e87c30052) (w 0x3a2005c4c518d2 0xe63f9803585fe 0x1ec401e87c30016 0xd145b280928017)) (q (w 0x1fcc1cf805080af 0xcc15e815300ae 0x1f743e987b10016 0x131463480010052) (w 0x362465585508017 0x15e41280e880a3 0x1443f9809381ee 0x9bc3e181531256))) (q (q (w 0x4014803d055a 0x14600584c518d2 0x202a058c2bd0065 0x2c401980bd049e) (w 0x2c02887a3016e 0x43b68c690052 0x224a000c4c50fa6 0x2e38786690a22)) (q (w 0x982000c4c30001 0x57c6be815b049e 0x2c60d387e880a3 0x1f740008d79003e) (w 0x10c16940f18986 0x24c453486a5106a 0x10e262826f007a 0x12043f682c51031)))) (q (q (q (w 0xbfc3f9802507f6 0x3a428085cf0422 0x1ec40e5816903a2 0x24c35240258fe2) (w 0x10c49887f314d2 0x3c4000802504de 0x3ba012c03d0f86 0x10641248121016a)) (q (w 0xa0c17f85db07ce 0x4dc5d081c08087 0x1a242a5898f11ca 0x10c3d8809b0096) (w 0xa0c326814b0e4e 0x61c10881cd05ee 0x74407486cb0db2 0x9401f81cb02d2))) (q (q (w 0x1f4c07880010fba 0xf43e187f1098a 0xd4c26740258986 0x130c26282c50a7e) (w 0x1e442638d9c8087 0x12e31b88c509ea 0x2dc01f809702fd 0x43f887a30127)) (q (w 0x131401287d301e2 0x25e0b58790804b 0xab4012c0250ed9 0x2c605887dc816b) (w 0x379c263871d0f21 0x92452a80bc821f 0xfc36587a3016e 0x35e40128cff016a))))))) (q (q (q (q (q (q (w 0x2d63ee800101e2 0x76c21e81bd0f21 0xb143d880dd0656 0x694431849b04fa) (w 0x94014834503c2 0x5f412683f88243 0x14040988a36826f 0x18dc267804306aa)) (q (w 0x27d2021c2c5098a 0x6cc16d8095049e 0xf842a782410336 0x4dc47080430b9e) (w 0x1a4c368889511be 0x73c35086a30d4e 0x1e443f682ff0436 0x1c74117838b0f62))) (q (q (w 0x18dc16285dd0136 0x12a021c7f3098a 0x22c447383c906b2 0x12e1c78a870d42) (w 0x65417681d31869 0xf4402587b104de 0x9428588a71b06 0x239c0878de88097)) (q (w 0x1ec417f81cf0d42 0x37a4263809a812b 0x1fac02587ed012a 0x1fcc0ba804312ca) (w 0x54c26286f70242 0x2d416480250052 0x1f7401280f10052 0x18540ff40438986)))) (q (q (q (w 0x784240827d09a2 0x12e0128029068a 0xdc2cf831b11c1 0x5d401a87b1006f) (w 0x1d6a04ac7dd0fe6 0x3154128833100fa 0x1b34672884b0f62 0x25426887eb0136)) (q (w 0xa415681530c6e 0x1fcc0c2887306ba 0x13143e987e90fba 0xac409e819280fb) (w 0xa415681530096 0xdc2684095804a 0xf9403e80950136 0x5d404086c7017e))) (q (q (w 0x1f0c3f4804b0fe6 0xab40a987d30fba 0x9400084c50052 0xde261804301e2) (w 0x1fa43d180b70055 0x1f4c021802b8002 0x37201bc4c5006e 0xf401785c516d2)) (q (w 0x4fc2c580f48087 0x66c10e82988097 0x39c4dd82551602 0x23841cf81170f62) (w 0x12c0a9813f0efa 0xfc454c80430fe6 0x9241af83e507ce 0x1f743d180b70302))))) (q (q (q (q (w 0x5d404086d30d8e 0x94000801f0052 0x131401b803d0fa6 0xac3e940018986) (w 0x42628037007a 0x9653687908003 0x34c2000c0010ed9 0x303c4b8402b82de)) (q (w 0x40cc801f081a 0x10e01980b0806f 0xdc26287d3003e 0x25c400040378986) (w 0x66400f840d031e 0x7c01b80430002 0xde26184c50fa6 0x2122021c2b50001))) (q (q (w 0x12e00081530186 0x12c1188c170b45 0x13740d6850102aa 0x1fac3f4867706ba) (w 0x7c31b80810df2 0x10c26287d3006e 0x1f72025c0010332 0x1f4c2618033034e)) (q (w 0x1fa4262804b00fb 0xae43f8404b803e 0x13143e980010bf6 0x1fa43f680810df2) (w 0xdc00f804b0fd6 0x1fa4262807c806f 0x40a18037003e 0xde1558000803f)))) (q (q (q (w 0x7fa025c2bf0001 0x203ec0010276 0xf940cb40958282 0x40a1807c8163) (w 0x33f434088b880fb 0x2d600f84c50632 0x40cc817900f9 0x18b403b8d14817f)) (q (w 0x2fc08882371182 0x240808128817f 0x7c0a981a902ee 0x2fa06ec6370e76) (w 0x2fe0008199098a 0x7c01483450355 0x13440968baa81e3 0x3d600f820904d6))) (q (q (w 0x9bc063889f0c5d 0x952063c01f0002 0x6a40638019025a 0x18dc07a873b02a6) (w 0x13440dc89a48033 0x2c40fb40c7803e 0xb1401988e10fd6 0x8241358037016a)) (q (w 0x1f40008199003e 0x66406e87f10fba 0x25ea019c07d0002 0x23843f987ed104a) (w 0x12c0a980f10d6e 0x9c3f580630e72 0x40cc80330572 0xf6c3f6402780fa)))))) (q (q (q (q (q (w 0x2fc3f8875b0f46 0x53c01482350086 0x40cc801f004e 0x9e000813b0f86) (w 0x40cc807d0032 0x1fc03687ea8033 0x7c04a80c70eb6 0x1fa41ae87dd0f86)) (q (w 0x3d439d84c50fa6 0x40cc807d004e 0x40a180190c6e 0x4633880108003) (w 0x1b92000c4c30001 0x83200cc4cd0ca2 0x296a00fc17309b2 0x451940278002))) (q (q (w 0xce0008a128053 0x287a00fc57d003d 0xa43c840378002 0x12e00086388087) (w 0x4203ec02b0f21 0x4617d82f9044e 0x51a015c57d0055 0x15f43c840118022)) (q (w 0x256000888080ff 0x1f72058c4c70165 0x33942cd40b583da 0x2ba05fc7eb0fba) (w 0x5540e440af840e 0x406a8c190bae 0x12bc3898010818f 0x1a843fb87a504b6)))) (q (q (q (w 0x46040887700c6 0xb5c2978d6b03b1 0x193438387270822 0x20447682f905f6) (w 0x61c0c1824481bb 0x132407481d101ba 0x4537877c81bb 0x193439385c681e3)) (q (w 0x2d34133820c81eb 0xf1a087c57b02e2 0x91a088c117188e 0x8bc0c486490362) (w 0x45e28585751a26 0x7f2090c2270245 0x2c7438741238002 0xadc373412984ee))) (q (q (w 0x48e0918790825b 0x1862005c4b50015 0x4c61a8835308c2 0x4de00083f7145d) (w 0x134209dc461153d 0x214a014c65b0052 0x415d8345096a 0xd1425a884c829f)) (q (w 0x20120adc0010576 0x743c84035806a 0x5545b981ca82d3 0x3e007869c82d7) (w 0x1e42055c0ab0f21 0x3c62d416f84d2 0x2ec0288134801f 0x35f40cf81e50032))))) (q (q (q (q (w 0x1a44291815f06ba 0x6604086f900a6 0x24143ad806502b1 0x28cc0b740518f22) (w 0x1a0c0a2803d143e 0x5663f6800100a6 0x5be2998d530cb5 0x56400e814500a1)) (q (w 0xf9466681d8803b 0x404088ed0b72 0x5c6000849880a3 0x261a09cc0010271) (w 0x41e241778002 0x5f60008bf282f3 0x246a0bfc00118a1 0x463f41818002))) (q (q (w 0x61e00085e08307 0x4320c4c0010729 0x42ff410d8002 0x64e0008a6e831f) (w 0x22920cac001072d 0x416e41998002 0x6a60008630834b 0x2112066c0010199)) (q (w 0x408541ab8002 0x6c60008a748217 0x141a060c0010181 0x439041b38002) (w 0x6f600084948373 0x49a03cc00100f1 0x40bd41278002 0x1be000806e82f7)))) (q (q (q (w 0x28a000c0010465 0x92a00ec01d0066 0x15ec3c840a388aa 0x6de0db87908393) (w 0x70203bc0770f21 0x5cc3c841c183ce 0x1d603a879082e7 0x1e42039c0730f21)) (q (w 0x24343c841cb8406 0x7663558790839b 0x1e420f0c1e7149d 0x14dc3c841ed8a2a) (w 0x7f647f879083ef 0x1e420ffc5390f21 0x79c6774203969a 0x8266578790840f))) (q (q (w 0x1e42106c1e70be1 0x6943c841998332 0x25604a8790834b 0x33210dc1e71499) (w 0x2f2c3c840cd83ce 0x8be5d58790843b 0x128a0f1c1e30f21 0x79c4fe423183ce)) (q (w 0x8d62b487908467 0x1e42085c1e70215 0x79c0ef41b18362 0x306060879083bf) (w 0x1e4211bc7870f21 0x79c11642418e22 0x9160f3836e845b 0x1e4203cc1e700f1))))))))) (q (q (q (q (q (q (q (q (w 0xe143c8424788e2 0x92e1d087908493 0x1e4204ec09d0f21 0x40c3c840ed81da) (w 0x17e02f87908207 0x1e420f3c1e71209 0x7c3c840c7818e 0xa60148790803f)) (q (w 0x1e42015c02b0f21 0x43c3c840d581aa 0x5ae1ac816a821f 0x7440aa821116cd) (w 0x93602986910ff2 0x70a128c01d0f85 0x12bc0e4824d00e6 0x9443d88293011a))) (q (q (w 0x83404a408d8fe2 0x3d2046c40d011a 0x1cac113822105f2 0x3d603184af01d2) (w 0x23412887b11032 0x2bc3f887ed0c1e 0xe43d8408d84a2 0x5a046c08d04a2)) (q (w 0x942057c12902b6 0x20dc3fc412983e2 0x1a4414981290f6e 0x643e2412980a6) (w 0x366a00cc01d0f5a 0x2bc3e9801903e2 0xa4c0948585098e 0x23402180810df2)))) (q (q (q (w 0x7434d80428033 0x4dc1ab40198032 0x62046cb1d153e 0x8ac0e840198066) (w 0x4f43b040af8eb6 0x6601b80188253 0x243a008c0110ff5 0x58c047822105f2)) (q (w 0x1fe453981d101d2 0x1a8409080530d22 0x1fb4041c08300c6 0x1fac00884c90b72) (w 0x259404088ed0526 0x1fda008c25b02ea 0x23e0ba896501ba 0x1fa433b80830b71))) (q (q (w 0x442fb87eb011e 0x23b400e860f0f86 0x640ba89650102 0x83a008c7b104b6) (w 0x20e00e80e701f2 0x16e41c5849b1b51 0x1fcc33b8af50c7e 0x7404187c301fa)) (q (w 0x5d44b2808111da 0x443d8825b0032 0x1f0c21180348107 0x743d880110106) (w 0x4600c817512ca 0x1f243e082570f8d 0x4201ac7c50f9e 0x7c43ff40118246))))) (q (q (q (q (w 0x1e0c11e81288107 0x6841fe82fd03e2 0x96c02986830106 0x1ec400c801104a2) (w 0x5bc14385ea8023 0x4400c82930a66 0x20c09184d08107 0x1d7428180f48107)) (q (w 0x1df2047c4af0456 0x1a8431d808f027a 0x183c12887f100c6 0x48c3f680110f62) (w 0x94438987f08023 0x20a008c7ed0022 0x1fb2008c0110032 0x23e128808383e2))) (q (q (w 0x365c06c40118022 0x1f0c0e880e90456 0x4600e80110fda 0x4206cc16b0825) (w 0xe7412f40dd812a 0x191c01887dd0bfa 0x52c259808b01de 0x1fe40ae81e9176a)) (q (w 0x89452b82f914e6 0x85410980530d22 0x4407480dd095e 0x740df801904a2) (w 0x18aa018c0630d42 0x5c3af875907da 0x64149813d0132 0x794033408b81ba)))) (q (q (q (w 0x1fac2e98bb503f2 0xa4c268808b0fa6 0x1a4434184af0032 0xbdc0ba896500a6) (w 0x8940188a5705f2 0x19e12880e901ba 0x1d7c1bc8bc718b5 0x153c2868acf0b4e)) (q (w 0x19c2ba8d651b0e 0x89400c870314ae 0x8440ba896501ba 0x4407482f7095e) (w 0x1a840df803104a2 0x29c2018c01d00c6 0x18ec3c240678432 0x1eec128851b00ce))) (q (q (w 0x18c35080dd1006 0x6401880530d06 0x42018c011004e 0x93c0584067804e) (w 0xbdc2a783fd18b6 0x20fa045c6290c4a 0x81a04cc19d0426 0x142c2ba84f7031a)) (q (w 0x3be0a7811e8163 0x26740d0815f001d 0x259437c87c70f8a 0x1dfa007c08102ea) (w 0x18ec0af875d027a 0x18c35087f9044a 0x37400780530d22 0x7400c860f0f62)))))) (q (q (q (q (q (w 0x14cc142816e801f 0x6414984d1001e 0x2b3c55d400f8062 0x6fc3ad82110116) (w 0x1f0c11281d10fd6 0x3c0588303068a 0x5d4350896501ba 0xa4c00e87b100c6)) (q (w 0x3e01880110032 0x4cc183821504c5 0x1a840a381d1029a 0x46029869100c6) (w 0x67c03489b10299 0x85404c815f0d22 0x1a0c3d8880515be 0x1ff4309825100a6))) (q (q (w 0x37400c800f1b8e 0x1ec403186a1150e 0x364100400f84a2 0xfc36580530d22) (w 0x3e033800e8033 0xd5a018c30300f9 0x19e09d8b1d0356 0x1f0a034ca870fe5)) (q (w 0x25ac387407d8106 0x86419a408397a2 0x215444382468117 0x13b40b9818f01a6) (w 0x1fa204cc0d501a6 0x31e00787a3018e 0x31c00f8073015d 0x2743f880810df2)))) (q (q (q (w 0x3c3d180d30132 0xda200fc01d0f86 0x20643ad814118c2 0x13e204cc7f10e46) (w 0x3cc2eb823701e2 0x1fcc3be800914d2 0xc417f82fd03b2 0xac0b98497039e)) (q (w 0x3c3d1809900fe 0x1a8400e87c30f62 0x23b4031872b0e16 0x1fb400f87d30102) (w 0x740c981be8057 0x1f741f2888700d2 0x9ec0568161026a 0xd740d6815509da))) (q (q (w 0x743e187b10fd2 0xfc36580630d42 0x1c43f5800f0f46 0x1f4c015809d0086) (w 0x3c3d187ed003e 0x4b200fc01d00fa 0x8ec101402b855a 0x20bc0bc8223021e)) (q (w 0x12140d240318576 0xae415b86e70952 0x2cc05080830542 0xd14156802909a2) (w 0x370c02540298086 0x41c035813880d3 0x4f431d877c80e3 0x237c35487230eb6))))) (q (q (q (q (w 0x1f0c3d8818500a6 0xa401c407f803a 0x1fc00e87c30f62 0x1fb400787a3003e) (w 0x1df409e86588053 0x1fac07e8ce5091e 0x1f7401587f30086 0xc2015c7ed002e)) (q (w 0x1fc014802b01a6 0x1fb400e87c30f62 0x7c400f800f0f46 0x48c00e87c30fda) (w 0x2b409a400f811e 0x3e04a800e803f 0x944014c08b0eb5 0x3e007813d00a6))) (q (q (w 0x6fa015c1410ed9 0x18c350801d001e 0x76041865a801f 0x132018c2d5001d) (w 0x2eec17a81ed0e3e 0x9940074039801e 0x20e18b800e80ff 0x3a045c1b7001d)) (q (w 0x414007408f8212 0x286172800e813b 0x3a057c0f7001d 0xbc400740b38202) (w 0x356179800e818f 0x3a06cc31f001d 0x9bc00740dd85ea 0x3ce140800e81e3)))) (q (q (q (w 0x3a07ac315001d 0x9b400740f784e6 0x4060d7800e81f3 0x3a082c31d001d) (w 0x228400741078636 0x43e22e800e8213 0x3a08fc1e1001d 0x82c007412189de)) (q (w 0x4b60f6800e8253 0x3a09bc399001d 0x7f4007413b8302 0x53e5de800e8297) (w 0x3a0adc545001d 0x33b4007415d8a96 0x58e104800e82c3 0x3a086c10d001d))) (q (q (w 0x86c007416b8332 0x5ce10e800e82df 0x3a0bcc22f001d 0x3fc007418183c6) (w 0x64e541800e81ff 0x3a0ccc231001d 0x8cc00740e181c2 0x67e11a800e833b)) (q (w 0x3a085c10b001d 0x1a5c00741a18d16 0x6ae0d8800e834b 0x3a0d7c6a5001d) (w 0x278400741b18d72 0x6fe35d800e836f 0x3a0e1c673001d 0x26c00741cf8482))))))) (q (q (q (q (q (q (w 0xbe017800e8137 0x3a0ecc22d001d 0x6f400741e18c16 0x78e5dd800e837b) (w 0x3a0f2c469001d 0x91400741e9843e 0x7c6124800e83db 0x3a011c023001d)) (q (w 0x40c00740ed81da 0x7e659e800e8207 0x3a08ec11d001d 0x17c0074097812e) (w 0x16602c800e80bf 0x42007c091001d 0x12a418940118062 0x22018c0d904be))) (q (q (w 0x24615d82390372 0x2442fa84830329 0x24627281190576 0x1f0a007c105001d) (w 0x6560b480d981d2 0x6e60cd808b0531 0x7f60e489390295 0x10340fe812d0295)) (q (w 0x3cc1568152825b 0x72c02540f3856e 0x13401c81a902da 0x8c05580ed011e) (w 0x2a9c1f780e48157 0x1fa43ee87eb06ba 0x20436388ed0f46 0x8c055812d0fa6)))) (q (q (q (w 0x73c03b80968157 0x3043b6414b8496 0x1b1c17b841303e2 0x8c3e98081032a) (w 0x1fc43d180ab0296 0x1f4c3f4835d0157 0xaa060c08f0046 0x1b4365875b0826)) (q (w 0x1fac3e1835d007e 0x1e8c3f487dd0fe2 0x30401187d30206 0x2bc055402b8086) (w 0x6543f9835d104a 0x10c01587e902d2 0x262015c0230fa6 0x8c3e9870b0e56))) (q (q (w 0x1fb4031803d0f86 0x7e2015c02b012a 0x25c0bc807700ea 0x13742fc81b480db) (w 0x132441883ef034e 0x13443f581850136 0x1f4c3f4835d0fba 0x15c4593802480eb)) (q (w 0x54c3118125096e 0x1c7c0c0819f1a96 0x78c206818900e6 0x52c04b817902e6) (w 0xac01181c90116 0xc40a74025811e 0x1341f280e48063 0x19dc076819b00a2))))) (q (q (q (q (w 0x1fac3d1808f0072 0x1b2c3f487d306ba 0x3a201cc023007e 0xe40f8805185ee) (w 0x940b487c3011e 0x4741f2801e8073 0xe40018077009a 0x23c3f4802506ba)) (q (w 0x52a00fc0230fa6 0x134400e4025825a 0x75400a401d8086 0x2ec05b80b906ea) (w 0x340cb86bd0db2 0x1fac01f8677026a 0x1e8c09683ef034e 0x363f4835d0fba))) (q (q (w 0xd1400e80f703fd 0x1f4c00f800d0096 0x3601585f70046 0x31c0b482f701b1) (w 0x3404a81b9004a 0x20940884015803e 0x238405a81c900be 0x1ce400a80e7015e)) (q (w 0x6e40ee80630db2 0x2543f6800d0fe6 0x54a006c01f0fba 0x7e200ac083020e) (w 0x3cc0f282a102d6 0x3c063401d8356 0xac00682b701e6 0xbdc07980c6801f)))) (q (q (q (w 0xf404a803501d2 0x134404d818512aa 0xac00e806d0046 0x22007c00f001a) (w 0xbdc108816300ee 0x10c09580e903a2 0x274073803d0046 0x76c0fb401f8166)) (q (w 0x26c0ae8153039a 0x2cc07982ad003e 0x7415b8023001e 0x9e2006c02b001a) (w 0xbac3e7400f850a 0x763e387c10ef2 0x3200fc2f7018d 0x2094193400d8246))) (q (q (w 0x94c0a640238fe6 0x7b41448db2804b 0x220c08a402b82a2 0x3c0b04035830a) (w 0x6b2007c11b0336 0x7ac0e8403983ea 0x193a021c15f0072 0x290c099825d0026)) (q (w 0x940218113176e 0x68c02986910d06 0x4e0af81ad0072 0x1f0a012c29f01a9) (w 0x1aa400687a31866 0x344037403980a6 0xe601c87ec8087 0x4e202fc36704e1)))))) (q (q (q (q (q (w 0x1b60a0806b01ae 0x702039c07d0019 0x5bc0d8827902a2 0x345d4843e80ef) (w 0x12fc3f5407d834a 0x22e0cd81b08107 0x1c0a08ba90275 0x90c2cb86b4812b)) (q (w 0x129c04640898112 0x23656d85750062 0x2340a48b1b0111 0x10ec1fb80c5005a) (w 0x5c40c9813915b6 0x13c02080470366 0xb603981b10012 0x4ca020c0b10019))) (q (q (w 0x14c34887a30ba6 0xc0c020818f015a 0x1cc0068009034a 0x12fc3af4089805a) (w 0x62c0b282190eba 0xc0c08b87c30116 0x259400481a500da 0xb404487d302ea)) (q (w 0x47a016c073001a 0x21c32483eb0066 0x32c09c8ba9010a 0x20c3f4406d800e) (w 0xcc18180410f46 0x34016806d0fa6 0x694004402d80e6 0x20e013807280db)))) (q (q (q (w 0x4c3ad813d1049 0x1fa43f58cd3028e 0x20c3f887c30f46 0xb402986a9001a) (w 0x15c3f9406d80da 0xec3ee40578f86 0x15c6ac810b0fd6 0x9c3e187a30fd2)) (q (w 0x2ea409e8087010a 0xee00380cb0272 0x1fc43d180a30ed9 0x1b404a803b0fa6) (w 0xb6039800d005a 0x1dc01dc03300e5 0xb40028003001a 0xbdc07486f6805b))) (q (q (w 0x34085800903d2 0x1e4071814880af 0x33c03781a90272 0xb401880570006) (w 0xc6006803b0216 0xae43f881c50fe5 0xbdc24d81250292 0x1c402481e90326)) (q (w 0x42c06988510012 0x4e415081e48093 0x6a40d9810d009e 0x3fa024c10b0092) (w 0x3274046801503ae 0x64457d4057856e 0x11cc169898f02fe 0x2a402b86791042))))) (q (q (q (q (w 0xfdc03f80e30292 0x6a40b7813900f2 0xc067806f009a 0x3408580310092) (w 0xc601d802d00e6 0x382024c0d3031d 0x1d43f8404d856e 0x24024804d00af)) (q (w 0x126013800d0332 0x41402c81d30451 0x1141e88057193a 0x6c138803f0d7a) (w 0x124067813900b6 0x6e0068199004e 0x11c0a480150049 0x237415b82b90be6))) (q (q (w 0x34c428818f0012 0x142c5a48152802b 0xab40338ba9056e 0x3400a8007019a) (w 0x71a00ac85100e6 0xd643f587dd19ca 0x9602d80d304e2 0x7040a9828b01a9)) (q (w 0x254066898f0972 0x54012800701f2 0x6c181800d10a2 0x1cc016803b0062) (w 0x962ba80c8802b 0x29a40a9810101b9 0xa434f40458542 0x4e412781f900d6)))) (q (q (q (w 0x2044768045013e 0x9415682b700a6 0xc400d8303001a 0x54039802d0076) (w 0x30c6348204804b 0xa601f86cb015a 0x55408983c30f85 0x1a0c18185750e66)) (q (w 0x8a022c05700a6 0x4e402d8045027a 0x3400a80250052 0xb401d80310036) (w 0x1bc0dd401580e6 0x340168015019e 0x2cc047805e802b 0x126c05a401b81a2))) (q (q (w 0x19f417b819d025e 0x4ac02986a900aa 0xfc36c87d3127a 0x34020801b0046) (w 0x23c05980af01ce 0xc0c03980150212 0x4c3f440238076 0x1e8c3e1860f0fd6)) (q (w 0x39c04780af09b6 0x9605f87d28027 0x3401d80230025 0x301c1144013802a) (w 0x5ea011cc9d0ace 0x61c2b586291252 0x84153807f0142 0x274004808f04e2)))))))) (q (q (q (q (q (q (w 0x522014c0d30166 0x327415c8023047e 0xd9405780730052 0x9c401082a70142) (w 0x2cc04e8009011e 0x59c3bd402181a6 0x1aa44668c4b097a 0xfc02980e90db2)) (q (w 0x39c01088e1003a 0x4c00a808f015e 0x1b6401240138076 0x39c01d8013007e) (w 0x1f2009c015011e 0x4a00ac03d028a 0xdc019800d014e 0x70a00ac013002a))) (q (q (w 0x7601e802b04f2 0x1fb43f981e70cad 0x51451880630e16 0x4c00a801d0fd6) (w 0x1fb200ec027001a 0x14c34185d303be 0x1e8c2e982588043 0x4a400480470272)) (q (w 0x4c01e80530d22 0x2ea200ec01d001a 0x1c0658139028a 0x1e009800d003a) (w 0x65c09f811f0305 0x1f4c3f587dd07de 0x340858013005e 0x1e00a8007003a)))) (q (q (q (w 0x66c02181e70069 0x34409c805b0362 0xf4003800d000a 0x3403b80330026) (w 0x140018013007a 0xdc1fa4015800e 0x54019803d0fa6 0x1dc009800d028a)) (q (w 0x340038003000a 0x424001c013007a 0x340198020800b 0x51401e80030036) (w 0x23ea003c013000a 0x764007812f0e8e 0x1b64073806903de 0xf40298683007e))) (q (q (w 0x6c00387eb09b6 0x2bc0738013001a 0x14001808f0166 0x238407587dc800b) (w 0x2bc002802f0fa6 0x4c00180e7011e 0x42002c00b0007 0x36a003c0e90612)) (q (w 0x2e0cd80e7003e 0xc0478a69035d 0x49c0928136801f 0x40528177009e) (w 0x604782bb080e 0x1e8c2e980070fe5 0x3bc003c003001a 0x37a008c003004e))))) (q (q (q (q (w 0x1db43d185d3016e 0x3401380110fa6 0x292008c0390f86 0x4e04781370b1e) (w 0x9d200ac0270071 0x93c1d780bd015a 0x18ac314819d0aca 0xc006805508ea)) (q (w 0x5c3d180070037 0x134407482f70026 0x1f0c0018033002a 0xcc01c40158072) (w 0x93c2e9814c803b 0x1a4417b819d003f 0x9c02a805301d2 0x643b64021801a))) (q (q (w 0x8400385750fe2 0x1f4c634801d0f46 0x1f0c01c8011002a 0x1f0c02881b6800f) (w 0x46001800701e2 0x2cc6cc818d01f5 0x784069816f021e 0xc00380f1001a)) (q (w 0x13c4d98ad8802b 0x23c00781e5036e 0x13440ad809b0242 0x3c40198027002a) (w 0x5f2007c003000e 0x6fc0ad80610c12 0x43c05980091b32 0x340f080d302de)))) (q (q (q (w 0x12a004c00301e2 0x24008809b00f6 0x1c039800f0066 0x1400b40078006) (w 0x1802002c0030b82 0xc09882bb02ee 0x1c01981588013 0x1607a8004801f)) (q (w 0xa62004c08f0011 0x1fac3f980b50016 0x1d6c03285988017 0x1f740a28a3103ce) (w 0x1fb400280090fe6 0x1601387eb001a 0xf941a7835b0269 0xf1c20c8183093e))) (q (q (w 0x19b40ab830d07c2 0x6f426581330dc6 0x1df43f680fd016e 0x4fc047876d0fe6) (w 0xbc001802709ae 0x20443b80630e72 0x143e9817512ca 0x34003800f0fd6)) (q (w 0x238400587ec8013 0x9c002802f0012 0x16003800f027e 0x3d41a281191881) (w 0xc00040098922 0x2b412781fa8003 0x39c1f283eb042e 0xf43ee80b5032e)))))) (q (q (q (w 0x4470800d0fd6 0x1426880090922 0xc003813f001e 0x1fa403281f28003) (w 0x1fac00681450eb6 0x1c00087d3001e 0x25ec3f94001800a 0xaec17b80f50306)) (q (w 0x1fb43f5808f0026 0x5141eb875a800b 0x1ce409f80050fba 0x1fac0c2887300c6) (w 0xc3f6800d000e 0x242004c027000b 0xf4001801301ea 0x4607a801a8017))) (q (q (w 0x5c008801f00b9 0x1402581a10016 0x1c0408877007a 0x400484d1001a) (w 0x1db2002c003001e 0x1f4c00187f10126 0x1e8c000800518d2 0x504000c007007a)) (w 0x2001c00d0376 0x30286 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h48 h55 h59 h61 h79 h80 h92 h95 h112 h123 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2571237 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4159,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1168,Z2103,(R (R Z3095 u28 28) u59 59)⟩,⟨(R Z378 u16 16),(R u18 Z1297 18),Z2303,Z3542⟩,⟨(R u79 Z656 79),Z1506,Z2647,Z3809⟩,⟨Z970,(R u98 Z1837 98),Z2859,Z3956⟩⟩,⟨⟨(R u65 Z130 65),Z1197,(R u98 Z2154 98),Z3222⟩,⟨(R u65 Z452 65),(R u92 Z1370 92),Z2361,Z3614⟩,⟨Z707,Z1539,(R Z2699 u114 114),Z3840⟩,⟨Z1038,Z1905,(R Z2906 u128 128),Z4040⟩⟩,⟨⟨(R u65 Z226 65),Z1226,(R Z2217 u123 123),(R u63 Z3269 63)⟩,⟨(R u79 Z543 79),(R u92 Z1437 92),(R u127 Z2420 127),Z3691⟩,⟨(R u80 (R u79 Z808 79) 80),(R (R Z1629 u16 16) u28 28),Z2739,Z3879⟩,⟨(R Z1072 u81 81),(R u39 Z1960 39),Z2958,Z4069⟩⟩,⟨⟨Z306,(R Z1256 u17 17),Z2257,Z3392⟩,⟨(R u92 (R u80 Z597 80) 92),(R Z1473 u61 61),(R (R Z2619 u55 55) u59 59),Z3765⟩,⟨Z936,(R u39 Z1765 39),Z2788,Z3914⟩,⟨(R u82 Z1120 82),(R (R Z2059 u103 103) u112 112),Z2994,Z4128⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4164,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1177 u95 95),(R Z2112 u97 97),(R u92 Z3113 92)⟩,⟨Z402,(R u82 Z1323 82),Z2313,Z3574⟩,⟨(R u79 Z660 79),Z1515,(R Z2673 u50 50),Z3823⟩,⟨(R u18 Z986 18),Z1850,(R Z2880 u55 55),Z4017⟩⟩,⟨⟨Z158,Z1201,Z2170,(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z509 u66 66),(R u92 Z1421 92),Z2365,Z3619⟩,⟨(R u80 (R u79 Z751 79) 80),Z1545,Z2710,Z3854⟩,⟨Z1051,(R u34 Z1916 34),(R Z2911 u128 128),Z4046⟩⟩,⟨⟨(R u65 Z233 65),Z1230,(R Z2222 u123 123),Z3318⟩,⟨(R u79 Z550 79),(R u92 Z1441 92),Z2499,Z3721⟩,⟨(R (R u80 Z829 80) u112 112),(R u92 (R u80 Z1644 80) 92),(R Z2750 u125 125),Z3883⟩,⟨(R u18 Z1081 18),(R (R u39 Z1979 39) u55 55),(R Z2962 u123 123),Z4075⟩⟩,⟨⟨(R u39 Z319 39),Z1267,Z2269,Z3437⟩,⟨Z626,Z1490,Z2624,Z3786⟩,⟨Z949,(R (R Z1793 u97 97) u103 103),Z2795,Z3924⟩,⟨Z1130,Z2067,Z3003,(R (R Z4135 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1182,(R u34 Z2125 34),Z3194⟩,⟨(R u1 Z423 1),(R u82 Z1332 82),Z2324,Z3579⟩,⟨Z671,Z1527,Z2681,Z3829⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u39 Z1867 39),Z2886,(R (R Z4025 u48 48) u112 112)⟩⟩,⟨⟨Z194,Z1212,(R Z2193 u59 59),(R u63 Z3236 63)⟩,⟨Z516,(R u92 Z1426 92),(R Z2377 u112 112),Z3639⟩,⟨(R u80 (R u79 Z757 79) 80),(R u63 Z1557 63),(R (R Z2724 u55 55) u61 61),Z3861⟩,⟨Z1058,(R u98 Z1937 98),Z2932,(R (R Z4056 u48 48) u112 112)⟩⟩,⟨⟨Z244,Z1236,Z2231,Z3327⟩,⟨(R u79 Z556 79),(R u92 Z1445 92),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3733⟩,⟨(R u82 Z910 82),(R u98 Z1735 98),Z2755,Z3900⟩,⟨(R u18 Z1095 18),Z2011,Z2966,Z4114⟩⟩,⟨⟨Z332,Z1277,(R Z2274 u112 112),Z3495⟩,⟨Z638,(R (R Z1497 u95 95) u125 125),Z2633,Z3792⟩,⟨Z960,(R u34 Z1800 34),(R Z2805 u114 114),Z3939⟩,⟨(R Z1153 u55 55),Z2077,(R Z3015 u114 114),(R (R Z4139 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1190,(R u34 Z2134 34),(R Z3200 u61 61)⟩,⟨(R u65 Z446 65),(R (R Z1364 u28 28) u59 59),(R Z2328 u125 125),Z3594⟩,⟨(R Z694 u16 16),Z1533,Z2691,Z3833⟩,⟨(R u82 Z1012 82),Z1898,Z2895,Z4032⟩⟩,⟨⟨(R u1 Z211 1),Z1217,Z2198,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z528,(R u92 Z1430 92),Z2382,Z3683⟩,⟨(R (R u79 Z776 79) u95 95),(R u63 Z1568 63),Z2730,Z3873⟩,⟨Z1065,(R u98 Z1948 98),(R (R Z2938 u59 59) u61 61),Z4062⟩⟩,⟨⟨(R Z299 u66 66),Z1247,Z2243,Z3335⟩,⟨Z565,Z1464,Z2597,Z3739⟩,⟨Z924,Z1746,Z2781,Z3908⟩,⟨(R u82 Z1109 82),(R Z2037 u48 48),(R Z2989 u50 50),Z4122⟩⟩,⟨⟨(R Z349 u103 103),(R Z1285 u81 81),(R Z2297 u61 61),Z3536⟩,⟨(R u79 Z648 79),Z1501,Z2643,Z3803⟩,⟨(R Z964 u81 81),(R u98 Z1826 98),(R u127 Z2843 127),Z3946⟩,⟨Z1158,Z2093,Z3085,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4160,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1171,Z2106,(R (R Z3096 u28 28) u59 59)⟩,⟨(R u80 Z381 80),(R u18 Z1306 18),Z2307,Z3543⟩,⟨(R u79 Z657 79),Z1508,Z2652,Z3810⟩,⟨(R u18 Z971 18),(R u98 Z1839 98),Z2871,Z3957⟩⟩,⟨⟨Z139,Z1198,(R u98 Z2157 98),Z3223⟩,⟨Z455,(R u92 Z1375 92),Z2362,Z3615⟩,⟨(R u80 Z712 80),Z1540,Z2700,Z3841⟩,⟨Z1039,(R u34 Z1906 34),(R Z2907 u128 128),(R (R Z4041 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z227 65),Z1227,(R Z2219 u123 123),(R u63 Z3271 63)⟩,⟨(R u79 Z544 79),(R u92 Z1438 92),(R u127 (R u79 Z2424 79) 127),Z3716⟩,⟨(R u80 (R u79 Z809 79) 80),(R Z1630 u16 16),Z2742,Z3880⟩,⟨(R Z1074 u81 81),(R u39 Z1969 39),(R (R Z2959 u123 123) u125 125),(R (R Z4070 u48 48) u112 112)⟩⟩,⟨⟨(R u39 Z307 39),(R Z1260 u17 17),Z2258,Z3397⟩,⟨(R u92 (R u80 Z610 80) 92),Z1478,(R (R Z2620 u55 55) u59 59),Z3773⟩,⟨Z937,Z1780,Z2789,Z3915⟩,⟨(R u82 Z1121 82),(R (R Z2062 u103 103) u112 112),Z2995,Z4129⟩⟩⟩,⟨⟨⟨⟨Z88,Z4165,Z88,Z88⟩,(R Z1179 u95 95),(R Z2114 u97 97),(R u92 Z3117 92)⟩,⟨(R u1 Z417 1),(R u92 (R u82 Z1325 82) 92),Z2315,Z3575⟩,⟨Z663,Z1516,Z2678,Z3826⟩,⟨(R u82 Z997 82),Z1852,(R Z2881 u55 55),Z4018⟩⟩,⟨⟨Z159,Z1202,Z2172,(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z511 u66 66),(R u92 Z1423 92),Z2374,Z3620⟩,⟨(R u80 (R u79 Z752 79) 80),Z1546,Z2719,Z3858⟩,⟨Z1052,(R u34 Z1917 34),Z2912,Z4049⟩⟩,⟨⟨(R u65 Z237 65),Z1231,Z2223,Z3323⟩,⟨(R u79 Z551 79),(R u92 Z1442 92),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3722⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u80 Z1646 80),(R Z2751 u125 125),Z3884⟩,⟨(R u18 Z1083 18),(R (R u39 Z1982 39) u55 55),(R Z2963 u125 125),Z4076⟩⟩,⟨⟨(R u79 Z328 79),Z1268,(R Z2270 u112 112),Z3451⟩,⟨Z627,(R Z1494 u95 95),Z2626,Z3787⟩,⟨Z950,(R (R Z1794 u97 97) u103 103),Z2799,Z3925⟩,⟨Z1132,Z2070,Z3004,(R (R Z4136 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1184,(R u34 Z2126 34),Z3195⟩,⟨(R u1 Z424 1),Z1341,(R Z2325 u125 125),Z3589⟩,⟨Z677,Z1528,Z2682,Z3830⟩,⟨(R u82 Z1009 82),(R u39 Z1868 39),Z2888,Z4029⟩⟩,⟨⟨(R u1 Z205 1),Z1213,(R Z2195 u59 59),(R u63 Z3246 63)⟩,⟨Z520,(R u92 Z1427 92),(R Z2378 u112 112),Z3641⟩,⟨(R u80 (R u79 Z759 79) 80),(R u63 Z1560 63),(R (R Z2726 u55 55) u61 61),Z3862⟩,⟨Z1059,(R u98 Z1938 98),(R (R Z2933 u59 59) u61 61),Z4059⟩⟩,⟨⟨Z249,Z1239,Z2232,Z3328⟩,⟨(R u79 Z557 79),(R u92 Z1446 92),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3735⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1736 98),Z2757,Z3901⟩,⟨(R u82 Z1103 82),(R u39 Z2014 39),Z2968,(R (R Z4115 u48 48) u112 112)⟩⟩,⟨⟨(R u79 Z334 79),Z1280,(R Z2275 u112 112),Z3496⟩,⟨(R u79 Z645 79),(R Z1498 u125 125),Z2639,Z3799⟩,⟨Z961,(R u34 Z1802 34),(R u127 Z2834 127),Z3943⟩,⟨(R Z1154 u55 55),Z2080,(R Z3016 u114 114),(R (R Z4140 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1191,(R u98 Z2145 98),(R Z3201 u61 61)⟩,⟨(R u65 Z447 65),(R (R Z1366 u28 28) u59 59),Z2329,Z3595⟩,⟨(R Z695 u16 16),Z1534,Z2693,Z3835⟩,⟨Z1023,(R (R Z1900 u97 97) u103 103),Z2897,Z4033⟩⟩,⟨⟨(R u1 Z212 1),Z1218,Z2200,(R u63 Z3265 63)⟩,⟨Z532,(R u92 Z1432 92),(R u63 Z2394 63),Z3684⟩,⟨(R u80 (R u79 Z804 79) 80),(R u63 Z1571 63),Z2733,Z3874⟩,⟨Z1069,(R u98 Z1949 98),Z2946,Z4063⟩⟩,⟨⟨Z300,Z1248,(R Z2249 u48 48),Z3337⟩,⟨(R (R Z586 u16 16) u28 28),(R Z1469 u61 61),Z2610,Z3741⟩,⟨Z926,(R u39 Z1751 39),Z2782,(R (R Z3909 u48 48) u112 112)⟩,⟨(R u82 Z1113 82),Z2053,(R Z2990 u50 50),Z4123⟩⟩,⟨⟨Z353,(R Z1286 u81 81),(R Z2299 u61 61),Z3538⟩,⟨Z650,Z1502,(R Z2644 u123 123),Z3805⟩,⟨(R Z965 u81 81),(R u98 Z1827 98),(R u127 Z2847 127),Z3951⟩,⟨Z1159,Z2094,(R Z3092 u59 59),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4161,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1174,Z2109,Z3111⟩,⟨(R u80 Z387 80),(R u92 (R u82 Z1316 82) 92),Z2309,Z3559⟩,⟨(R u79 Z658 79),Z1510,Z2656,Z3813⟩,⟨(R u18 Z974 18),(R u98 Z1840 98),Z2872,Z3959⟩⟩,⟨⟨Z141,Z1199,(R u98 Z2158 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z460,Z1381,Z2363,Z3616⟩,⟨(R u80 Z713 80),Z1541,Z2706,Z3848⟩,⟨Z1043,(R u34 Z1910 34),(R Z2909 u128 128),Z4044⟩⟩,⟨⟨(R u65 Z231 65),Z1228,(R Z2220 u123 123),(R u63 Z3273 63)⟩,⟨(R u79 Z545 79),(R u92 Z1439 92),(R u127 (R u79 Z2427 79) 127),Z3718⟩,⟨(R u80 (R u79 Z811 79) 80),(R (R Z1631 u16 16) u28 28),(R Z2747 u125 125),Z3881⟩,⟨(R Z1075 u81 81),(R u39 Z1973 39),(R (R Z2960 u123 123) u125 125),Z4073⟩⟩,⟨⟨(R u39 Z310 39),Z1262,Z2259,Z3399⟩,⟨(R u92 Z611 92),Z1479,Z2621,Z3774⟩,⟨(R Z940 u17 17),Z1781,Z2793,Z3916⟩,⟨Z1126,Z2064,Z2997,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4167,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1180 u95 95),(R Z2115 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z420 1),(R u92 (R u82 Z1328 82) 92),Z2320,Z3577⟩,⟨Z664,Z1519,Z2679,Z3827⟩,⟨(R u92 (R u82 Z998 82) 92),(R u39 Z1854 39),(R Z2883 u55 55),Z4019⟩⟩,⟨⟨(R Z191 u66 66),Z1210,Z2179,(R Z3229 u128 128)⟩,⟨Z512,(R u92 Z1424 92),Z2375,Z3632⟩,⟨(R u80 (R u79 Z754 79) 80),Z1547,(R (R Z2721 u55 55) u61 61),Z3859⟩,⟨Z1053,(R u98 Z1932 98),Z2920,Z4050⟩⟩,⟨⟨(R u65 Z238 65),Z1234,Z2226,Z3324⟩,⟨Z554,(R u92 Z1443 92),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3724⟩,⟨(R u82 Z906 82),(R u92 (R u80 Z1649 80) 92),(R Z2752 u125 125),Z3885⟩,⟨(R u18 Z1087 18),(R (R u39 Z1983 39) u55 55),(R (R Z2964 u123 123) u125 125),Z4077⟩⟩,⟨⟨Z329,Z1273,(R Z2271 u112 112),Z3488⟩,⟨Z628,(R (R Z1495 u95 95) u125 125),Z2630,Z3789⟩,⟨Z951,(R (R Z1795 u97 97) u103 103),(R Z2802 u114 114),(R (R Z3931 u48 48) u112 112)⟩,⟨Z1135,Z2074,Z3010,(R (R Z4137 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1187,(R u34 Z2128 34),(R Z3198 u61 61)⟩,⟨(R u65 Z441 65),Z1355,(R Z2326 u125 125),Z3591⟩,⟨Z679,Z1530,Z2683,Z3831⟩,⟨(R u92 (R u82 Z1010 82) 92),Z1886,Z2889,Z4030⟩⟩,⟨⟨(R u1 Z206 1),Z1214,(R Z2196 u59 59),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z521,(R u92 Z1428 92),(R Z2379 u112 112),Z3680⟩,⟨(R u79 Z763 79),(R u63 Z1562 63),Z2727,Z3864⟩,⟨Z1063,(R u98 Z1942 98),(R (R Z2934 u59 59) u61 61),Z4060⟩⟩,⟨⟨Z261,Z1242,Z2233,Z3331⟩,⟨Z558,Z1447,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3737⟩,⟨Z917,(R u98 Z1739 98),Z2767,Z3902⟩,⟨(R u82 Z1107 82),(R u39 Z2017 39),Z2969,Z4118⟩⟩,⟨⟨(R u79 Z340 79),(R Z1282 u81 81),Z2276,Z3498⟩,⟨(R u79 Z646 79),(R (R Z1499 u95 95) u125 125),(R Z2641 u123 123),Z3800⟩,⟨Z962,(R u34 Z1810 34),(R u127 Z2837 127),Z3944⟩,⟨(R Z1155 u55 55),Z2083,(R Z3017 u114 114),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1192,(R u98 Z2148 98),Z3220⟩,⟨(R u65 Z449 65),(R Z1367 u59 59),Z2339,Z3596⟩,⟨(R u80 Z699 80),Z1535,(R Z2696 u114 114),Z3837⟩,⟨Z1027,(R (R Z1901 u97 97) u103 103),Z2898,Z4034⟩⟩,⟨⟨(R u65 Z221 65),Z1223,Z2209,(R u63 Z3266 63)⟩,⟨(R u79 Z539 79),(R u92 Z1433 92),(R u63 (R u39 Z2396 39) 63),Z3686⟩,⟨(R u80 (R u79 Z805 79) 80),Z1606,Z2736,Z3875⟩,⟨(R Z1070 u81 81),(R u98 Z1950 98),Z2947,Z4064⟩⟩,⟨⟨Z303,Z1251,Z2252,Z3339⟩,⟨(R (R Z588 u16 16) u28 28),(R Z1470 u61 61),(R (R Z2615 u55 55) u59 59),Z3756⟩,⟨Z934,(R u39 Z1763 39),Z2783,Z3912⟩,⟨(R u82 Z1114 82),Z2056,(R Z2991 u50 50),(R (R Z4124 u48 48) u112 112)⟩⟩,⟨⟨Z363,Z1288,(R Z2300 u61 61),Z3539⟩,⟨Z652,Z1503,(R Z2645 u123 123),Z3806⟩,⟨(R Z966 u81 81),(R u98 Z1828 98),(R u127 Z2850 127),(R (R Z3952 u48 48) u112 112)⟩,⟨Z1161,Z2096,(R (R Z3093 u28 28) u59 59),Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4163,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1176 u95 95),(R Z2111 u97 97),(R u92 Z3112 92)⟩,⟨(R u80 Z388 80),(R u82 Z1319 82),Z2311,Z3572⟩,⟨(R u79 Z659 79),Z1513,Z2665,Z3817⟩,⟨(R u18 Z983 18),(R u98 Z1841 98),Z2875,Z3960⟩⟩,⟨⟨Z146,Z1200,(R u98 Z2160 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z471,(R (R Z1393 u95 95) u123 123),Z2364,Z3617⟩,⟨Z722,Z1542,Z2707,Z3849⟩,⟨(R Z1044 u17 17),(R u34 Z1911 34),(R Z2910 u128 128),Z4045⟩⟩,⟨⟨(R u65 Z232 65),Z1229,(R Z2221 u123 123),Z3317⟩,⟨Z546,(R u92 Z1440 92),Z2488,Z3719⟩,⟨(R u80 Z815 80),(R (R Z1632 u16 16) u28 28),(R Z2748 u125 125),Z3882⟩,⟨Z1076,(R u39 Z1976 39),(R (R Z2961 u123 123) u125 125),Z4074⟩⟩,⟨⟨(R u39 Z316 39),Z1265,Z2265,Z3436⟩,⟨Z618,Z1481,Z2623,Z3784⟩,⟨Z948,Z1792,Z2794,Z3922⟩,⟨Z1129,Z2065,Z2998,Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1181 u95 95),Z2117,Z3177⟩,⟨(R u1 Z421 1),(R u92 (R u82 Z1329 82) 92),(R Z2323 u125 125),Z3578⟩,⟨Z669,Z1520,Z2680,Z3828⟩,⟨(R u82 Z1000 82),(R u39 Z1866 39),(R Z2884 u55 55),Z4023⟩⟩,⟨⟨(R Z193 u66 66),Z1211,(R Z2191 u59 59),(R u63 Z3235 63)⟩,⟨Z515,(R u92 Z1425 92),(R Z2376 u112 112),Z3635⟩,⟨(R u80 (R u79 Z755 79) 80),Z1552,(R (R Z2722 u55 55) u61 61),Z3860⟩,⟨Z1057,(R u98 Z1936 98),Z2922,Z4055⟩⟩,⟨⟨(R u65 Z239 65),Z1235,Z2227,Z3325⟩,⟨(R u79 Z555 79),(R u92 Z1444 92),Z2525,Z3725⟩,⟨(R u82 Z907 82),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2753,Z3886⟩,⟨(R u18 Z1089 18),(R (R u39 Z1984 39) u55 55),Z2965,Z4078⟩⟩,⟨⟨(R u79 Z331 79),Z1274,(R Z2272 u112 112),Z3493⟩,⟨Z637,(R (R Z1496 u95 95) u125 125),Z2632,Z3791⟩,⟨Z952,Z1799,(R Z2804 u114 114),Z3936⟩,⟨(R Z1151 u55 55),Z2076,(R Z3013 u114 114),(R (R Z4138 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1188,(R u34 Z2131 34),(R Z3199 u61 61)⟩,⟨(R u65 Z443 65),(R (R Z1363 u28 28) u59 59),(R Z2327 u125 125),Z3593⟩,⟨Z691,Z1532,Z2690,Z3832⟩,⟨(R u92 (R u82 Z1011 82) 92),Z1887,Z2892,Z4031⟩⟩,⟨⟨(R u1 Z207 1),Z1215,Z2197,(R u127 Z3260 127)⟩,⟨Z522,(R u92 Z1429 92),(R Z2381 u112 112),Z3682⟩,⟨(R u79 Z765 79),(R u63 Z1566 63),Z2729,Z3866⟩,⟨Z1064,(R u98 Z1943 98),(R (R Z2935 u59 59) u61 61),Z4061⟩⟩,⟨⟨(R Z295 u66 66),Z1245,Z2239,Z3333⟩,⟨Z562,Z1452,Z2594,Z3738⟩,⟨Z922,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2779 u50 50),Z3903⟩,⟨(R u82 Z1108 82),(R u39 Z2021 39),Z2978,Z4119⟩⟩,⟨⟨(R u79 Z343 79),(R Z1283 u81 81),Z2294,Z3524⟩,⟨(R u79 Z647 79),Z1500,(R Z2642 u123 123),Z3801⟩,⟨Z963,(R u34 Z1813 34),(R u127 Z2841 127),Z3945⟩,⟨Z1156,Z2091,Z3071,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1196,(R u98 Z2151 98),Z3221⟩,⟨(R u65 Z450 65),(R u92 Z1369 92),Z2349,Z3613⟩,⟨(R u80 Z701 80),Z1536,(R Z2697 u114 114),Z3839⟩,⟨Z1037,(R (R Z1904 u97 97) u103 103),Z2904,Z4035⟩⟩,⟨⟨(R u65 Z225 65),Z1224,Z2211,(R u63 Z3268 63)⟩,⟨Z541,(R u92 Z1436 92),(R u63 (R u39 Z2399 39) 63),Z3688⟩,⟨(R u80 (R u79 Z806 79) 80),(R Z1628 u28 28),Z2738,Z3877⟩,⟨(R Z1071 u81 81),Z1955,Z2948,Z4068⟩⟩,⟨⟨(R u39 Z304 39),Z1254,Z2253,Z3341⟩,⟨(R (R Z590 u16 16) u28 28),(R Z1471 u61 61),(R (R Z2616 u55 55) u59 59),Z3763⟩,⟨Z935,(R u39 Z1764 39),Z2787,Z3913⟩,⟨(R u82 Z1115 82),(R (R Z2058 u103 103) u112 112),Z2992,Z4127⟩⟩,⟨⟨(R Z377 u16 16),(R u18 Z1293 18),(R Z2302 u61 61),Z3540⟩,⟨Z654,Z1504,(R Z2646 u123 123),Z3808⟩,⟨(R Z967 u81 81),(R u98 Z1836 98),(R Z2855 u103 103),Z3955⟩,⟨Z1167,Z2102,(R (R Z3094 u28 28) u59 59),Z4158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
