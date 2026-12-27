import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 1138823) (lf 1441187618913452064) (lf 3473755) (lf 1138823)) (node (lf 121508719730843) (lf 1777815) (lf 102265050841116) (lf 121508719730843)) (node (lf 15637881001) (lf 66528037642313) (lf 12482986042) (lf 15637881001)) (node (lf 3691405351) (lf 136905641320661) (lf 3691405351) (lf 3691405351))) (node (node (lf 5033517067) (lf 126457260597382) (lf 3285391) (lf 5033517067)) (node (lf 53328528777241) (lf 1558296054712647706) (lf 15704342558) (lf 53328528777241)) (node (lf 1417387) (lf 1630361895557480490) (lf 133053792796736) (lf 1417387)) (node (lf 136901614297269) (lf 136905641238745) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 79174434898054) (lf 14832771277) (lf 3449251) (lf 79174434898054)) (node (lf 1368227) (lf 1585320401323098192) (lf 16644333688) (lf 1368227)) (node (lf 16174817455) (lf 139104127639757) (lf 15436914790) (lf 16174817455)) (node (lf 102816351084699) (lf 139104664527069) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 12282159251) (lf 63227623530515) (lf 105562780467216) (lf 12282159251)) (node (lf 100617059377319) (lf 1876195) (lf 16912859260) (lf 100617059377319)) (node (lf 133602945163411) (lf 1990771) (lf 133602945163411) (lf 133602945163411)) (node (lf 139100906021045) (lf 3309861) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 1335435) (lf 106115490054304) (lf 3408225) (lf 1335435)) (node (lf 8117414155484147122316) (lf 1630359) (lf 1335326) (lf 8117414155484147122316)) (node (lf 129204361732267) (lf 132506789404841) (lf 128655343566906) (lf 129204361732267)) (node (lf 101167352135846) (lf 134706483601589) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 10403045515) (lf 14564335817) (lf 3457393) (lf 10403045515)) (node (lf 35736342700049) (lf 68725987057755) (lf 16912449566) (lf 35736342700049)) (node (lf 1941677) (lf 1062978719843958954) (lf 15704342606) (lf 1941677)) (node (lf 101717107875993) (lf 136905574121688) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 12013707411) (lf 1504246261309063238) (lf 3391869) (lf 12013707411)) (node (lf 10773348927599370633250) (lf 1859683) (lf 12886327360) (lf 10773348927599370633250)) (node (lf 12953395345) (lf 139104127393965) (lf 16644874360) (lf 12953395345)) (node (lf 102816283967642) (lf 139104597409980) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 119307817394327) (lf 14564368595) (lf 85772107743256) (lf 119307817394327)) (node (lf 100617059360903) (lf 1892455) (lf 12214550582) (lf 100617059360903)) (node (lf 12416622771) (lf 134706483716275) (lf 12416622771) (lf 12416622771)) (node (lf 106115557138589) (lf 3162419) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 10134610055) (lf 1745097) (lf 3514795) (lf 10134610055)) (node (lf 35736342749213) (lf 66526963769417) (lf 12885426206) (lf 35736342749213)) (node (lf 102816082649227) (lf 136905372803241) (lf 138550948364346) (lf 102816082649227)) (node (lf 1515577) (lf 9298262528114529304756) (lf 1515577) (lf 1515577))) (node (node (lf 13624369291) (lf 99739700883462732043010058) (lf 3359091) (lf 13624369291)) (node (lf 106113677893785) (lf 53332555767837) (lf 12482723875) (lf 106113677893785)) (node (lf 96218677297294) (lf 68727060930667) (lf 1876058) (lf 96218677297294)) (node (lf 136902151184565) (lf 1121530463204868280) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 12013756563) (lf 53331750412305) (lf 3539325) (lf 12013756563)) (node (lf 1482921) (lf 133606435250403) (lf 1425504) (lf 1482921)) (node (lf 1466419) (lf 9298240007367613317292) (lf 1466419) (lf 1466419)) (node (lf 68723570810909) (lf 3482023) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 1269787) (lf 14832836821) (lf 100065759117336) (lf 1269787)) (node (lf 6715398561535624495238) (lf 127558852821190) (lf 128655075131446) (lf 6715398561535624495238)) (node (lf 12685090997) (lf 134156727894194) (lf 12685090997) (lf 12685090997)) (node (lf 139101174472861) (lf 3178821) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 13356032135) (lf 125358554317000) (lf 3359083) (lf 13356032135)) (node (lf 53328528793625) (lf 16711885001) (lf 786462) (lf 53328528793625)) (node (lf 6862972516324592599178) (lf 9150666052578913616040) (lf 15369502784) (lf 6862972516324592599178)) (node (lf 66524816023577) (lf 1693419988130267224) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 43432789811215) (lf 7315497035) (lf 3252619) (lf 43432789811215)) (node (lf 319523) (lf 138553297895628) (lf 1335392) (lf 319523)) (node (lf 12953444521) (lf 110016382146554406048989228) (lf 16643981402) (lf 12953444521)) (node (lf 9150449853405299277976) (lf 1711436585663037532) (lf 9150449853405299277976) (lf 9150449853405299277976))) (node (node (lf 954862087519248530) (lf 62128917192721) (lf 10939924496) (lf 954862087519248530)) (node (lf 1876149) (lf 827491) (lf 15704899690) (lf 1876149)) (node (lf 133602945179827) (lf 202317723697232) (lf 133602945179827) (lf 133602945179827)) (node (lf 106115557187757) (lf 3178789) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 102814874558603) (lf 1777875) (lf 128653061865496) (lf 102814874558603)) (node (lf 12416524455) (lf 127008761233574) (lf 138550679928886) (lf 12416524455)) (node (lf 16443154581) (lf 68727597867123) (lf 16443154581) (lf 16443154581)) (node (lf 483383) (lf 3408207) (lf 483383) (lf 483383))))) (node (node (node (node (lf 1204359) (lf 12953559225) (lf 3490139) (lf 1204359)) (node (lf 121506840682645) (lf 14564253847) (lf 105563585773596) (lf 121506840682645)) (node (lf 1400875) (lf 66528037642281) (lf 12483035194) (lf 1400875)) (node (lf 101717107957927) (lf 136905641320629) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 9597722763) (lf 14564270279) (lf 3375473) (lf 9597722763)) (node (lf 35736342732817) (lf 1558296054712582170) (lf 16107044894) (lf 35736342732817)) (node (lf 12684992683) (lf 130307900334251) (lf 136352327729216) (lf 12684992683)) (node (lf 106115288719529) (lf 136905641238713) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 95667176464522) (lf 15906611405) (lf 3187075) (lf 95667176464522)) (node (lf 1400995) (lf 1585320401323098144) (lf 16912769148) (lf 1400995)) (node (lf 16174669969) (lf 139104127639725) (lf 15705350250) (lf 16174669969)) (node (lf 103366643826858) (lf 139104664527037) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 12282159239) (lf 16309199059) (lf 9664315408) (lf 12282159239)) (node (lf 127005338443943) (lf 1908965) (lf 102266795671606) (lf 127005338443943)) (node (lf 133603213598867) (lf 1666395641519816786) (lf 133603213598867) (lf 133603213598867)) (node (lf 103916399599773) (lf 3326245) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 1335443) (lf 811075) (lf 3440993) (lf 1335443)) (node (lf 2214846491) (lf 118761350283414) (lf 1425438) (lf 2214846491)) (node (lf 102815948431499) (lf 136904835915977) (lf 131953878499386) (lf 102815948431499)) (node (lf 101167352135830) (lf 139104933028053) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 11476787339) (lf 15638143177) (lf 3482023) (lf 11476787339)) (node (lf 53328528744465) (lf 53332555816989) (lf 1425443) (lf 53328528744465)) (node (lf 15906349229) (lf 129758144315562) (lf 16107044942) (lf 15906349229)) (node (lf 136901614297257) (lf 136905574121656) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 10403111059) (lf 1504246261309063182) (lf 3416479) (lf 10403111059)) (node (lf 1417379) (lf 63229100089443) (lf 1425475) (lf 1417379)) (node (lf 16174817449) (lf 9298240007368016167084) (lf 16913309820) (lf 16174817449)) (node (lf 1548349) (lf 139104597278908) (lf 1548349) (lf 1548349))) (node (node (lf 119307817394325) (lf 14832804051) (lf 10200793112) (lf 119307817394325)) (node (lf 127005875364007) (lf 1612345848116297798) (lf 12214599734) (lf 127005875364007)) (node (lf 12685058227) (lf 134706483585203) (lf 12685058227) (lf 12685058227)) (node (lf 139101174472885) (lf 3277117) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 11208351879) (lf 1745101) (lf 3342691) (lf 11208351879)) (node (lf 53328528793629) (lf 66526963769369) (lf 548894) (lf 53328528793629)) (node (lf 129205167055019) (lf 136904835670185) (lf 12885540928) (lf 129205167055019)) (node (lf 66524816023605) (lf 9298276040562678857908) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 13624500363) (lf 129206375243915) (lf 3424627) (lf 13624500363)) (node (lf 106113677893777) (lf 68725987057693) (lf 12483584058) (lf 106113677893777)) (node (lf 12953444525) (lf 62129722712109) (lf 15435874394) (lf 12953444525)) (node (lf 136901614280857) (lf 2072701) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 14161240211) (lf 62127843434513) (lf 3383707) (lf 14161240211)) (node (lf 1876137) (lf 1053968771944571042) (lf 1425509) (lf 1876137)) (node (lf 92484965266054652776169490) (lf 1974385) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 68723570745373) (lf 3514795) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 50029859676187) (lf 16443449557) (lf 102264782405656) (lf 50029859676187)) (node (lf 8486285992611741450374) (lf 127558852821158) (lf 131953610063926) (lf 8486285992611741450374)) (node (lf 16443187381) (lf 134156727763122) (lf 16443187381) (lf 16443187381)) (node (lf 532539) (lf 3293509) (lf 532539) (lf 532539)))) (node (node (node (lf 900812294115631238) (lf 1630279) (lf 3457387) (lf 900812294115631238)) (node (lf 53328528793617) (lf 136903761928345) (lf 827422) (lf 53328528793617)) (node (lf 8633859947400709554314) (lf 1630362445917470794) (lf 126456722931776) (lf 8633859947400709554314)) (node (lf 66524279021593) (lf 1693419988130267192) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 96216999387275) (lf 14027432139) (lf 3375481) (lf 96216999387275)) (node (lf 352291) (lf 121510263619740) (lf 15704809578) (lf 352291)) (node (lf 11745435793) (lf 139104396091627) (lf 16912449626) (lf 11745435793)) (node (lf 1531963) (lf 1711436585663037500) (lf 1531963) (lf 1531963))) (node (node (lf 100615582834835) (lf 114912656949392) (lf 11678122000) (lf 100615582834835)) (node (lf 1026919682631073954) (lf 860261) (lf 16107552880) (lf 1026919682631073954)) (node (lf 133603213615283) (lf 202317723664464) (lf 133603213615283) (lf 133603213615283)) (node (lf 106115557187741) (lf 3195173) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 85772310036618) (lf 14564352199) (lf 10469228572) (lf 85772310036618)) (node (lf 15637749927) (lf 1908841) (lf 105565599039546) (lf 15637749927)) (node (lf 9002857885867424759956) (lf 68727597867093) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 483359) (lf 3440975) (lf 483359) (lf 483359))))) (node (node (node (node (lf 1335431) (lf 12953559201) (lf 3318163) (lf 1335431)) (node (lf 121508719763613) (lf 1728711) (lf 15369207836) (lf 121508719763613)) (node (lf 10994520700901422022666) (lf 136905372803303) (lf 15369453626) (lf 10994520700901422022666)) (node (lf 101717107957911) (lf 139104664576213) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 11476770955) (lf 15638012103) (lf 3408241) (lf 11476770955)) (node (lf 53328528777233) (lf 1558295504352788506) (lf 16241279006) (lf 53328528777233)) (node (lf 15906218155) (lf 129758144512202) (lf 138551351017536) (lf 15906218155)) (node (lf 106115288719513) (lf 136905641107641) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 95667176464518) (lf 15906480269) (lf 3219847) (lf 95667176464518)) (node (lf 1466531) (lf 1585320401323032608) (lf 12215238710) (lf 1466531)) (node (lf 12953428113) (lf 130307900154029) (lf 16108003440) (lf 12953428113)) (node (lf 103366643826842) (lf 139104664395965) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 88520954929301) (lf 16309182611) (lf 15369109520) (lf 88520954929301)) (node (lf 100616656707719) (lf 1941733) (lf 105565330604086) (lf 100616656707719)) (node (lf 8929043885775664726162) (lf 1666395641519816754) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 139100906021037) (lf 3211559) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 89070240874630) (lf 11953940565911115726914) (lf 3473761) (lf 89070240874630)) (node (lf 1318945) (lf 1777753) (lf 12214255646) (lf 1318945)) (node (lf 129205167038635) (lf 136904835915945) (lf 133053390143546) (lf 129205167038635)) (node (lf 101167352037526) (lf 139104933028021) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 13624270987) (lf 1663051) (lf 3506545) (lf 13624270987)) (node (lf 53330676293657) (lf 68725718605853) (lf 1425571) (lf 53330676293657)) (node (lf 11745452199) (lf 129207784521898) (lf 16912449614) (lf 11745452199)) (node (lf 136901614297241) (lf 136905573990584) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 12013723795) (lf 1504246261309030414) (lf 3473789) (lf 12013723795)) (node (lf 1482915) (lf 106993846205060452603936802) (lf 1425486) (lf 1482915)) (node (lf 16174817425) (lf 8855504637150434525356) (lf 131957099724906) (lf 16174817425)) (node (lf 68723570860061) (lf 139104060407996) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 7969822190145161576596) (lf 16443416787) (lf 10939990040) (lf 7969822190145161576596)) (node (lf 127005338427527) (lf 1612345848116297766) (lf 15369420854) (lf 127005338427527)) (node (lf 12148170901) (lf 133605898215603) (lf 12148170901) (lf 12148170901)) (node (lf 106115557073053) (lf 3350935) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 13355835527) (lf 1876173) (lf 3359079) (lf 13355835527)) (node (lf 18144022437905) (lf 16711885013) (lf 639006) (lf 18144022437905)) (node (lf 129204361715851) (lf 8855486620552901755048) (lf 12885639232) (lf 129204361715851)) (node (lf 66524279119897) (lf 2039929) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 918828891648401546) (lf 13691871370) (lf 3473779) (lf 918828891648401546)) (node (lf 106113677861009) (lf 139103053717661) (lf 12886237248) (lf 106113677861009)) (node (lf 11745468561) (lf 68727060930637) (lf 15704342618) (lf 11745468561)) (node (lf 106115288604825) (lf 68727329366109) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 14161436819) (lf 62128917192781) (lf 85771570872336) (lf 14161436819)) (node (lf 1482925) (lf 1089997568963535010) (lf 1876142) (lf 1482925)) (node (lf 102816619602099) (lf 1657386792527921232) (lf 102816619602099) (lf 102816619602099)) (node (lf 95507501207548606221221916) (lf 3547567) (lf 95507501207548606221221916) (lf 95507501207548606221221916))) (node (node (lf 50031738740763) (lf 14564368533) (lf 105563317338136) (lf 50031738740763)) (node (lf 7046897705) (lf 1044962122311188646) (lf 133053121708086) (lf 7046897705)) (node (lf 12685058197) (lf 133605831098546) (lf 12685058197) (lf 12685058197)) (node (lf 532535) (lf 3162443) (lf 532535) (lf 532535)))) (node (node (node (lf 1138699) (lf 15503794375) (lf 3506539) (lf 1138699)) (node (lf 53330676293663) (lf 1117012018828214424) (lf 1875998) (lf 53330676293663)) (node (lf 8633913990596238000266) (lf 1630362445917470762) (lf 128655746220096) (lf 8633913990596238000266)) (node (lf 106115288719541) (lf 1693419988130136120) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 96216999387271) (lf 14832738507) (lf 3408249) (lf 96216999387271)) (node (lf 417827) (lf 138553297895580) (lf 16107462768) (lf 417827)) (node (lf 16174669993) (lf 132507057873101) (lf 1876064) (lf 16174669993)) (node (lf 103916399648939) (lf 1711436585662906428) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 100615582834823) (lf 1728595) (lf 100065222246416) (lf 100615582834823)) (node (lf 1368103) (lf 893029) (lf 16241770610) (lf 1368103)) (node (lf 102816619585683) (lf 16175177961) (lf 102816619585683) (lf 102816619585683)) (node (lf 139101174472891) (lf 3227941) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 1286173) (lf 14564352151) (lf 11678220316) (lf 1286173)) (node (lf 1515689) (lf 66528037642343) (lf 12482797626) (lf 1515689)) (node (lf 1499191) (lf 68727597867061) (lf 1499191) (lf 1499191)) (node (lf 450591) (lf 3359067) (lf 450591) (lf 450591))))) (node (node (node (node (lf 1204363) (lf 12953526433) (lf 3375457) (lf 1204363)) (node (lf 8117414157133615939724) (lf 1728663) (lf 286750) (lf 8117414157133615939724)) (node (lf 102816082665643) (lf 132506789404873) (lf 126456320278586) (lf 102816082665643)) (node (lf 100617327796375) (lf 139104664576181) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 13624254603) (lf 13490512009) (lf 3441009) (lf 13624254603)) (node (lf 53330676293661) (lf 1810525) (lf 16643981342) (lf 53330676293661)) (node (lf 1548461) (lf 129758144512170) (lf 737358) (lf 1548461)) (node (lf 136902151184567) (lf 136904835801273) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 10134659219) (lf 44535523139655) (lf 3375485) (lf 10134659219)) (node (lf 1859747) (lf 1585320401054597152) (lf 12483674170) (lf 1859747)) (node (lf 16174817453) (lf 139104396091597) (lf 16242221170) (lf 16174817453)) (node (lf 103366643761306) (lf 139104597410012) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 88520954929289) (lf 133055135768722) (lf 131951059927056) (lf 88520954929289)) (node (lf 127005875314855) (lf 2007269) (lf 12214452278) (lf 127005875314855)) (node (lf 1482805) (lf 134706483716307) (lf 1482805) (lf 1482805)) (node (lf 139100906021021) (lf 3326251) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 4765048839) (lf 1679561) (lf 3490145) (lf 4765048839)) (node (lf 18144022470681) (lf 66526963769429) (lf 12482723870) (lf 18144022470681)) (node (lf 129204227498123) (lf 136905372803273) (lf 136351925076026) (lf 129204227498123)) (node (lf 100617260679318) (lf 9150688575524852891828) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 11476885643) (lf 58829979639883) (lf 3539313) (lf 11476885643)) (node (lf 53330676293649) (lf 68725987057749) (lf 12215148598) (lf 53330676293649)) (node (lf 11745452175) (lf 1941613) (lf 786522) (lf 11745452175)) (node (lf 106115288703129) (lf 136904768684216) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 14161207443) (lf 62128917192783) (lf 3506557) (lf 14161207443)) (node (lf 1417385) (lf 106994141352965631956762658) (lf 1425498) (lf 1417385)) (node (lf 1080959579624636560) (lf 9298226494919463764140) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 68723839311917) (lf 3350935) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 7969822186296669536392) (lf 14295916693) (lf 11678187544) (lf 7969822186296669536392)) (node (lf 127005875298439) (lf 127008828350631) (lf 126456051843126) (lf 127005875298439)) (node (lf 16443154611) (lf 134156727894226) (lf 16443154611) (lf 16443154611)) (node (lf 139101174472877) (lf 3522881) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 11208417415) (lf 1876181) (lf 3457383) (lf 11208417415)) (node (lf 35736342749209) (lf 14564368537) (lf 737310) (lf 35736342749209)) (node (lf 129205167022219) (lf 9150634525732254580904) (lf 12885688384) (lf 129205167022219)) (node (lf 66524816023593) (lf 66528306077785) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 1171471) (lf 1679437) (lf 3506547) (lf 1171471)) (node (lf 88521156264080) (lf 139103053652125) (lf 1335386) (lf 88521156264080)) (node (lf 16174669997) (lf 68727060930605) (lf 16107044954) (lf 16174669997)) (node (lf 136902151184553) (lf 68727329366077) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 954862087250813074) (lf 62128917192777) (lf 9663922192) (lf 954862087250813074)) (node (lf 1876141) (lf 1089999767986790562) (lf 15436464230) (lf 1876141)) (node (lf 100617462112403) (lf 202317723697256) (lf 100617462112403) (lf 100617462112403)) (node (lf 106115557187765) (lf 3383707) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 102814874558611) (lf 16443482325) (lf 15369175064) (lf 102814874558611)) (node (lf 1384615) (lf 127558852591782) (lf 136351656640566) (lf 1384615)) (node (lf 16443220149) (lf 2007157) (lf 16443220149) (lf 16443220149)) (node (lf 532511) (lf 3359055) (lf 532511) (lf 532511)))) (node (node (node (lf 2885902347) (lf 15503777927) (lf 3244397) (lf 2885902347)) (node (lf 35736342732825) (lf 1558296054712647754) (lf 15435874334) (lf 35736342732825)) (node (lf 4094009387) (lf 1630362445917274154) (lf 131954281152576) (lf 4094009387)) (node (lf 101717107974297) (lf 1693419987324829752) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 783705509597364358) (lf 15906480331) (lf 3424633) (lf 783705509597364358)) (node (lf 811043) (lf 138553297830044) (lf 16241680498) (lf 811043)) (node (lf 12953444497) (lf 132507057873069) (lf 15704342624) (lf 12953444497)) (node (lf 103916399648923) (lf 1711436585126035516) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 12282175639) (lf 63228026200147) (lf 102264245534736) (lf 12282175639)) (node (lf 10846928731713944436742) (lf 958565) (lf 16644423800) (lf 10846928731713944436742)) (node (lf 133603213631667) (lf 132506990739664) (lf 133603213631667) (lf 133603213631667)) (node (lf 103916399665309) (lf 3260709) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 121506840682651) (lf 1777863) (lf 100066027552796) (lf 121506840682651)) (node (lf 1908905) (lf 62129454243913) (lf 12482887738) (lf 1908905)) (node (lf 3825655859) (lf 139104933028083) (lf 3825655859) (lf 3825655859)) (node (lf 1581121) (lf 3391835) (lf 1581121) (lf 1581121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1052114c2290431 0xac01f441588a6 0xf561ea83ee8057 0x109a1f7c441087d) (w 0xe6c1ad843f0882 0x153e16882f0884f 0x102a2a8c1f50989 0xb1c21fc43f0882)) (q (w 0x155617e835a8aa7 0xf822abc2fd0731 0x83406483f3080a 0xfce1e8841687c3) (w 0x108a202c0fb0631 0x44c098441788a6 0x174074818c8ab3 0x15760af81c28ab7))) (q (q (w 0x157e2458113091d 0x158612c80ab058d 0x139627281fd0921 0x158e06281630019) (w 0xe4a1f4c44307d1 0x3ac179456582e6 0x112422584088acf 0x15ae1eb84468ad3)) (q (w 0x123a2b6c411081d 0x1e400641f983f2 0x114c1fe456f80ee 0x322b9c4070ae3) (w 0x130c00644b7896e 0x12d625a800c8aeb 0x3225cc4b90019 0xb9c1e344b38966)))) (q (q (q (w 0x7ec248457785ca 0x12bc006457983e6 0x15f622584488af7 0xb122bfc0fb01b5) (w 0x36a1e9c3d3081e 0x12bc26281d70272 0x12be09384e309da 0x13842c0c13301b5)) (q (w 0x13822c1c54b0986 0xf222c1c5830272 0x36a2c2c2e505ce 0x122a261c54b0986) (w 0x1626262858783fa 0xf3e06483cf07c5 0x341f1c0290261 0x71c0e180510306))) (q (q (w 0x7d4246458b820e 0x16361bf83ac83eb 0x70a2c0c1390b01 0x15fa2c7c1d90242) (w 0xeb41d782e70706 0xbc0e1457f8182 0x44c1954591838a 0x165616883268b27)) (q (w 0x101c2cbc45307ed 0xffa2cdc24d0b33 0x3140c443ff8896 0x5ac0c4459d8182) (w 0x122c0fd84c68b3f 0x3ac2cf85808b43 0x3ac17b45818b3a 0x167e07581308b3b))))) (q (q (q (q (w 0x168e24581f70991 0xf8e08883e3038d 0x12822d2c4ad0019 0x1622d3c4a50596) (w 0xb9c1b7405982da 0x30407945a985c2 0x16ae0aa81c281e7 0xb9c1d545ad83ae)) (q (w 0x5740c545af85c6 0xf4421445b180b6 0x10622d9c35b07a3 0x1104219441988a6) (w 0x110622984308867 0x15ac21845b58846 0x5a40b881c48863 0x10f62be843c8ad7))) (q (q (w 0x10ea2dbc379094d 0x12a22dcc3650882 0x15f421245b78b6e 0x4c4090811c884b) (w 0x3040618130823b 0xde41de411d823a 0x31c17082d48b77 0xbc018832c85ab)) (q (w 0xfde20b83f68b7b 0x106a20bc1410945 0x110c1fa45bf8856 0x836106823107e2) (w 0x1492118c331077d 0xcc41ac43f1879a 0x110e138821887eb 0xc5e1af80ff062d)))) (q (q (q (w 0x8622e0c0cf0371 0xb2c28e45c384d6 0xeb408083148b8b 0x3fc1d745c78752) (w 0x172e08a81308b93 0x17360c580f901e5 0x11b400645cf831e 0xf5c22383be88db)) (q (w 0xf140bb839287af 0x174e0af81c88ba3 0xb4a2eac1d9038d 0x84c15f42d385c2) (w 0x96416342bd857a 0x175e208842c857f 0x36a2ecc15f031d 0x63c0b8810d01f2))) (q (q (w 0x57c0e281c90316 0x177613b836e8bb7 0x4061d481010759 0x177e03080630019) (w 0x62a2f0c15f06e9 0xb441b745e382ae 0x5c409580da8bcb 0x4ae1d68101078e)) (q (w 0xff21a7c243069d 0xf5e14f83c787ae 0x8222f3c3310635 0x4a41a745e98162) (w 0x10ac200434f86be 0xc8414f841b0bd7 0x5dc0e1441b845e 0x154c1cf45ed82de)))))) (q (q (q (q (q (w 0xa8a2a9c2fd0526 0x3dc09845ef8552 0x175e2eb840e8be3 0xd522f9c15f06e1) (w 0xd5a17fc2ff04ae 0xd0c1c945f58606 0x17e619f83188bef 0x17ee1c4838101b6)) (q (w 0x60c06d83ad0bf1 0xdbc1b8826902b2 0x17e607d82190bf6 0x1d421485eb0549) (w 0x176c12784c706aa 0x974143848b09a2 0xa9626784d5095a 0xdd40b785f701b5))) (q (q (w 0xc2c26d82a506de 0x3c42fc8211060e 0xbc417c82fb01f6 0xcbc16884d5095a) (w 0xc1e0ed85a2854b 0x1cc263847d038e 0x114c1fe85ef00ea 0x138415483b9088e)) (q (w 0x134410c8377070a 0xa1410e848b06de 0xcbc26684cf054a 0xc9c11682330062) (w 0x1d616884d5065a 0x171c0b4833f01b5 0xdcc14a83ad0202 0x93c1aa421d8702)))) (q (q (q (w 0xcfe04c848a854b 0x8761c085e50439 0x16841c0c1170ba5 0x17c14b828a898f) (w 0x131c2c4429788de 0x39c18482f2898f 0xe241c280db06a2 0xb4403a836f021e)) (q (w 0x1d610984d5095a 0xb0a087c15f0b41 0x1044237840f0526 0x13841de805f089e) (w 0x9cc1c281cb0516 0xdcc0e182ab06ee 0x16842b7815f08fa 0xe2626884cf095a))) (q (q (w 0xbc1c4833f052d 0x87426f8221098e 0x1d426a84ad09a2 0x49408c40758b12) (w 0x8761ba832d0ac6 0x177c14bc2210515 0x13140b0837304e6 0x3410e82d10b0e)) (q (w 0x1d411a84ad00ea 0xc1c03d40758426 0x57c19181c30392 0xe00180010bc2) (w 0x87607281a90319 0x1682183c1db0bd1 0x1312001c0750006 0x122c001807583fa))))) (q (q (q (q (w 0xcfe049848a8007 0xe261aa85d70581 0xeba263c5510991 0x43c2c444c98356) (w 0x15fc14682c2821f 0x68c23e81890126 0x70c06d839303b6 0x16842d184c50b5a)) (q (w 0x1354256848b03fa 0xee4224844b0812 0xdcc1ba83770646 0xd1419782a9021e) (w 0xc10c834109c2 0x5c079400389aa 0x15be0c4818b0aa3 0x6240c580d10aa1))) (q (q (w 0x133c00184d08aa3 0xe2612783888007 0xa822e9c5730589 0xff4045c2c50116) (w 0x111c22584530812 0x103404543fd8892 0xd54214842b0802 0xddc2e384df05fa)) (q (w 0x138415483fd0772 0x133c10c824f0682 0x98c13c848b099a 0xc12e832f09aa) (w 0x1682045c4db09ae 0xbaa1fec5a303ba 0x3f40c6442985fa 0x22e04584d08857)))) (q (q (q (w 0xcf4224c2630431 0xc26a808b067b 0xbcc07c83ae8117 0xd1406d40f9861a) (w 0x112e13683830432 0x114e16880f9075a 0xbc426682fb0711 0x39c1794389850a)) (q (w 0x5641b845db861a 0x4ac1e545e18706 0xdfc10c826904d6 0x3e4225412b8682) (w 0xc146808b05a2 0xe22134c4ad09aa 0x136c04582d1065e 0xc09584e10552))) (q (q (w 0x1122095c4ad09aa 0xdc40b480db068a 0xa3413480f908a6 0xc04582d10256) (w 0x133c26884ad09aa 0xd5421283b88257 0xbc420282f884d3 0xe2414280028713)) (q (w 0x135404582d10256 0x4ae0bb81c48117 0xc26a833d0115 0x163c140857e8007) (w 0x57c0d3818b0312 0x7f426285a10b46 0x3ec18a408b8916 0xdca19ec3af01f7))))))) (q (q (q (q (q (q (w 0x62a202c38302b2 0x45c1b985df0aca 0xd6a224c5a102be 0x103e2078411085a) (w 0x112e12782fd0582 0xdbc1ba816f0725 0x17c0d2818a88a7 0x7f4262815f0aff)) (q (w 0xa4c23785a10b46 0x122c26f82a90896 0x179621f83988bbf 0xf2415383770582) (w 0x15fc23745eb879a 0x1314149815f0aff 0x16842d181fd0bd6 0x93c2ef84e107fa))) (q (q (w 0x134424584cd099e 0x135c26d84df05fa 0xb122efc0030116 0xe42f5c24b0b32) (w 0x17e6128809b0bef 0x12b41d9844900e9 0xf3203ac48b09aa 0xcac03a84e107fa)) (q (w 0x22c18b823b0482 0x177c26a82190006 0x8ee2cd82c680eb 0x8d2201c4110805) (w 0xc9c19282358066 0x112608783728823 0x7f4149857f0989 0x122c26d844b0b46)))) (q (q (q (w 0x168a225c2a909ae 0x112c18b825b029a 0x11241c2836909c2 0x134426684cf0822) (w 0x1d4109808b09be 0x46203ac00309aa 0x8d2045c1bd0246 0xb4419285950426)) (q (w 0x36a08cc0750006 0x1354256830d0242 0x584078414d82de 0x6413f800d01f2) (w 0x114c0a682f105e6 0xcc045836f079a 0x8f4256859506ea 0xc9426a81190432))) (q (q (w 0xe03a800305a2 0x161c26281a70b45 0x62c00b81888033 0x1d60d383ac8067) (w 0xb4a024c04900b1 0xb9c1c74059818e 0x3c617383908117 0x59207cc0c705ad)) (q (w 0x30c08d4119818a 0x53617385648237 0xd320b2c2e70725 0xb8c18a423585ca) (w 0xb5e171831885a7 0xd2a18ac2e506a1 0x9dc2e8431985ca 0x2f605e81528697))))) (q (q (q (q (w 0xce205cc0b901bd 0x2ec08240df85ba 0x41605f82ce8177 0x8720a9c0bf0599) (w 0x80c2c0405d80ba 0xb36065858a843b 0x322167c3d90191 0xf74064433987b6)) (q (w 0x3261ef80c8869b 0xd3219cc4450671 0x1084064434d8872 0xd461f683e68193) (w 0x32060c0c10019 0x31c00640cd819a 0x30e061800c818f 0x32062c0c50019))) (q (q (w 0x122400640cb8196 0xe4625f800c871f 0x321c9c4bd0019 0x12ec00643d98982) (w 0x3622c800c87b7 0x36a002c00501b5 0x2c06d40098012 0x36e10581048017)) (q (w 0x36a082c20b02a5 0xb6408240db85b2 0x3e617080f8820b 0xfe20a9c2e70695) (w 0x14062420b87fe 0xd1c18b42d98012 0xf76017811a8697 0xf7e0e2802f00f5)))) (q (q (q (w 0x7240e281230235 0xfb613585dc87cf 0x9b61b8826d06e9 0xd641fcc4250775) (w 0x2c00285a487ff 0x39c0dc44218012 0xd3a21cc5d90316 0x18c2d2434f860a)) (q (w 0x10cc1fd444580c2 0x10ce0d2846e87f7 0xfee1b283fb0495 0xf5e198822f07ad) (w 0xc52224c32f06b1 0x12c2d2444b824a 0x12261bc84e088b3 0xcd619b833507c1))) (q (q (w 0x12b61048127029d 0xa8225dc33106a9 0x17a225ec073055a 0x168426281db034a) (w 0x108225fc1fd0b46 0xadc10c442189aa 0x93c2aa42b5856a 0x1556181835a8983)) (q (w 0xc9206fc41f01bd 0x98c1b7441f85a2 0xe1c1b84263870a 0xef42b482c286df) (w 0xbe411282f2870b 0x15960ee81c6844b 0x15460b2814d0aa1 0xb4420f823d0821)))))) (q (q (q (q (q (w 0x15fe03c81c6883f 0x4340e34581822e 0x57c0c4458783b2 0xcb4121844a8b17) (w 0xfdc1ac444b864a 0x166e14682c68b2b 0xa5614c82950431 0x8a613882410451)) (q (w 0xeaa2e8c0f10759 0xf322eec38d0342 0xf2a2efc34303ca 0x4622fdc38d03c2) (w 0x4660e181c700a2 0x63a2fec2fb05e1 0x180603085ff82ba 0x1322301c1a10759))) (q (q (w 0x3f41d74605861a 0x39c0aa84208c0f 0x434222818d0316 0x15cc1514609822e) (w 0x9ec00145738586 0x180a001c54f0446 0x4340e1427b8706 0x175c162454f82be)) (q (w 0x18360af81c48c17 0xdca25dc24f0975 0xb4a307c38302b6 0xddc1d5461181fe) (w 0x96405282c48c27 0x185e2eb83588c2b 0x10fc1614619858a 0x186e10882ba887f)))) (q (q (q (w 0x82230ec1dd0385 0x8f4221461f834e 0x18860a584208887 0xb1a2e1c23d0b85) (w 0x133a1aac3550bae 0x179416346238552 0x8d22f2c2570602 0x103c15f46258426)) (q (w 0x158c0e2462784b2 0x18ae1c683ac8c53 0x1882316c3870795 0x4a41e44621828e) (w 0x18c60eb85a08c5f 0x18d609386338842 0x168231bc20901fe 0x103c163463983b6))) (q (q (w 0xbec1278637011a 0x136c14683a7099a 0x3fc16b43a789a2 0x3c21d3c3a70456) (w 0x18ee1d5863784e6 0x18f62d0810f0b1d 0x43c0fe81890989 0x108407b863f8916)) (q (w 0xafa321c63d0c83 0xe1230bc2590c2e 0x2941c246458566 0x69c2c443858566) (w 0x1314140818a8c8f 0x19260b7848b03fa 0x9cc324864301e1 0x190e1d386470756))))) (q (q (q (q (w 0xc0c1bd81d307c1 0xee41df825504ae 0xf442be835906ae 0x59c161840d0812) (w 0x51423e84210566 0x185c22d81490166 0x23425584cb09a6 0x116c0a4863284ab)) (q (w 0x18e423e8385077f 0x49c0e584dd06f2 0xcfe19f82c2870b 0xfac15781d50779) (w 0x15540ca80c9066a 0xf442be83ef073a 0x7ec20684090816 0x11bc2458259057e))) (q (q (w 0x1f405980b108b6 0x7fc25584cb09a6 0x2341bc85e5066e 0x9840bf80bc80fb) (w 0xfa4082836306ca 0xcd41e782cf0826 0xe740e881cd0606 0xfbc1de83990aae)) (q (w 0x102420584410afa 0x11f415982c3080e 0x134c1bc85e500fa 0xcc404684ab0996) (w 0x3dc0a7407d866e 0x2f6059863d0c7e 0x116c0cd80b508dd 0xdec12b8259066a)))) (q (q (q (w 0x155c1cf835b06fa 0xfbc00184d705fa 0xb0c206840b07a2 0x137405e847d0566) (w 0x95419884d900fa 0x132c2698209011a 0xe14684db0956 0xe1409386310c81)) (q (w 0xc268828d09be 0x116a001c4df09a2 0x6742b08421028a 0x7f425f84c508de) (w 0x133205ec48b01fa 0xcd41ac80c9849e 0xc0c180837d06f6 0xf441f7839f073a))) (q (q (w 0x132c269840d0816 0x2f605e81058956 0x65626d8191051a 0x11f41598105067d) (w 0x136c0c8828d032a 0xe9c32184df0006 0xcd2001c4d109c2 0xee2082c37d06f6)) (q (w 0xe7a03ec37900fa 0x13120cac3030336 0x66e0fe80990866 0x137c1bc863f09b9) (w 0x108407f80f70762 0x82409385a103ae 0xc041ad41cd86ee 0x7341de41d584ae)))))))) (q (q (q (q (q (q (q (w 0x8240e584090afa 0xb0412c83be839b 0x7361048127039a 0x95e159863908f9) (w 0xe5c1bb83ad09bd 0xf442be835b077a 0x964162840d0812 0x11f40a4809308b6)) (q (w 0x16840eb81db0842 0x7340e581270916 0x73626d820904ae 0xbec12bc0c906b5) (w 0xb0c20683d1075e 0x45c22c4261811a 0x70c0e2818b002e 0xcc4087863f09b2))) (q (q (w 0x137c03e825509ba 0x16840fe84c504c2 0xb0c204857d0916 0xc0e684db011a) (w 0x73410284e109a2 0x1f627084d10006 0x43e20683d104ad 0xbec08780c90589)) (q (w 0xef2064c08d075e 0xc0c1cb833503a2 0xf442be835b06b2 0x964162840d0812) (w 0x17a405a847d08b6 0xa3c148829308de 0x132c26980c909be 0x1f4102808d0956)))) (q (q (q (w 0x134400181cd09b6 0x1344270862309c2 0x116c08286168007 0x5140ca81d5073a) (w 0x108423783d107de 0x6740d2840d0816 0x7f40cd84c50586 0x64425584cb09a6)) (q (w 0x191c26f848b01fa 0x6405e84de80fb 0x136c03e82b308fa 0x6942c440198322) (w 0x191c26f829308de 0x138426880030032 0x5c02780c08007 0x13e08881c68033))) (q (q (w 0x1f618083030669 0x13b400580090af5 0xb242fe40bd800a 0x41616a832c8193) (w 0x2f2087c5990495 0x6bc10440bd89da 0x7a4104419583d2 0x56c1c183708337)) (q (w 0x7461cb83b8839b 0x1460e380510385 0x8b403885ef09d1 0xaa427441d58ae2) (w 0x7542038255858a 0x95e121831683ab 0x986279825308b9 0x312147c0a508f5))))) (q (q (q (q (w 0x3ac0c64291809a 0x30c0608130855f 0xc062d98434859f 0xf2c1e482430575) (w 0xddc1fc83568607 0xc5e1d783ad05f6 0xbe219ac5af0a91 0xeea19bc013002a)) (q (w 0xdfc2f9433f887a 0xc9c11f832c86c7 0xdee129835a847f 0xb1a1aac24f06a9) (w 0x92a087c24f021e 0x174c1514385849e 0x141c8439f8556 0x121c8c5470012))) (q (q (w 0xb621d3c1390266 0x2a1d8c1390266 0x1425943bd893a 0xe3a1dfc5050012) (w 0xef424e8009000a 0xf8605e81fd077b 0x92a0fcc1f90919 0x138a105c2a30416)) (q (w 0xefa1f4c1fd03f6 0xfa40fc43bf8016 0x24005838e87d3 0x2f40fe849d074e) (w 0x6d40d781a50266 0x30a05ec1a50b12 0x7dc0fa41af8222 0x9ac13341b589ca)))) (q (q (q (w 0xbf4129842683eb 0xfae19b849f092a 0x8bc1fa83f70495 0xaa41e943f984a6) (w 0x126424b8437015e 0xde41f582c906ca 0x22a057c49504a6 0xf341e9c3c904ee)) (q (w 0x129405784a907d7 0x3a40a8815f0262 0x129c0c882cd0386 0x4d409b84570946) (w 0x123c09081270252 0x79416640af877a 0x10ce2dc839a884f 0x57c25285a70b6e))) (q (q (w 0xe6a21ec4a702a2 0xdc4252433f867e 0x72c19f83770b6e 0x12a4198843d0386) (w 0xcfe25382fd0942 0x168c2bc80af0921 0x6d40d481ad033e 0x2c25a40af817a)) (q (w 0x41c088800508b3 0xc9c2e244ab8a32 0x110416a812906ca 0xba417e839b0876) (w 0x146402882d902a2 0x12ac0e1815f0a42 0xd9417d8300897f 0x144c16482f704a6)))))) (q (q (q (q (q (w 0x4d419b801508c2 0x146c09884270603 0x6b42918191097e 0x14416c818302a2) (w 0x70c0af85210a32 0x168c0cf81a90956 0x7dc0da857909f6 0x18ba19bc0bd015e)) (q (w 0x14416c833706ee 0x6a425585190386 0x13ec2d181b5033e 0x2f42bc80af03ee) (w 0x140048458866f 0x4dc28f44278a32 0x15e427d81e5066e 0x2bc0fb84270b46))) (q (q (w 0x2f40da819f0352 0x4c418082cc866f 0x4dc28f84bf0a36 0x57c0c1852106f2) (w 0x148c0c881c302a2 0x15e427d84ab035a 0x67c0d484270b46 0x2f419b8525036a)) (q (w 0x5320d6c0af03ee 0x6b20a6c37104da 0x2bc0fb8427024e 0x2f40da819f0352) (w 0x2f621f839c815f 0x6b6128822f0bd5 0xcac164822d07f5 0x5c40e14301864e)))) (q (q (q (w 0xd0c1e985de866f 0x1054176434383ca 0x4c4084811c87a7 0x6b615581ac823b) (w 0x14aa19bc169066d 0x4c21fdc25104b2 0x182c1ad441581d2 0x11f4050846e887f)) (q (w 0x1166128823a8143 0x12fe05582590aa5 0xf3e1e7841301b5 0x63a124c22f0491) (w 0x6dc00244c581d2 0xdfc1e441b78362 0x134e16584ee8997 0x8d2271c1d70411))) (q (q (w 0xf2408984e58486 0x5cc276c3370796 0x12be25782088aa7 0xef2238c471015e) (w 0x2bc09c813309c6 0x138e0da858908d6 0x6d427181fd08e1 0x2940d644718376)) (q (w 0x15ec0fe838e835b 0x1556089832c89c7 0x13aa2abc32f0b25 0x128a2bdc49903fa) (w 0x1282279c4f303fa 0x13941e545578aae 0x6ec25744e58792 0x185a257c1fd036a))))) (q (q (q (q (w 0x13c419884eb0526 0x13dc23883370226 0x13cc09f845d0362 0x13ae2c481b50282) (w 0x25427584ed09f1 0x162409f814108ba 0x5cc06a81fd08e2 0x2560da81d7095e)) (q (w 0x12be099813907c1 0x2560da8589012a 0x13ae0eb85530411 0x13b614980ab0c2d) (w 0x11c40d884a70932 0x128427584a90662 0x4e41f081d70412 0x115c0a084f30266))) (q (q (w 0x2542c481b5027e 0x11c42af81c288e3 0x2540dd820902d2 0x4cc09c83e103ae) (w 0xd6204ac1b50b12 0xef20b4c3f50aae 0x70a238c13d026e 0x155e0af8553824e)) (q (w 0xeac1d6822b01f5 0x9cc108833c81f7 0x122a139c0fb01e2 0x84c12d433d8b3a) (w 0x17b401781c484b7 0xf8a2afc16f02ee 0x93c162459981d6 0xe340f083c88b67)))) (q (q (q (w 0x17740d881b48b73 0x16e41ae838d0756 0x1716238848a86bb 0x5042c4435d86ba) (w 0x8bc15145d382aa 0x179615484968bbf 0xef22f4c30d05e5 0x4a419345eb824e)) (q (w 0x17f60d381888bdf 0xfa2036c0af00d9 0x69c1d7460b8376 0x8240bb85ea8c47) (w 0x11aa317c1a7075a 0x129c318c4990526 0x182c0fd828d0c5e 0x4c2317c5790272))) (q (q (w 0x4fc22b4633830e 0x18f60b781888c73 0xdd21ddc4310775 0x96421f443180b2) (w 0x504251813f08ae 0xbec04682a9087f 0x4e409983bc8c7f 0x126431f84a9071a)) (q (w 0xa4c25380750c46 0x125c235828d0932 0x7ec2bc862f0c16 0x1b2317c1bb0b42) (w 0x4cc1de817500be 0xa3405782090272 0x99c0ac83b080db 0x89c145818b00aa))))))) (q (q (q (q (q (q (w 0xa3424e80af0422 0x12442d0806d00ce 0x7ec0dd81f903e6 0x3a400d40558c5e) (w 0x19c02a818d01c2 0x168403680b5015e 0x7e431781f30922 0xa5a00dc1fb0376)) (q (w 0x3a4024821104de 0x6340c5806f01d6 0x2c400d805f051a 0x7e431780af00da) (w 0x16840f981fb0922 0x7a41de401b8376 0x91401a404983da 0x1560fe84a0806b))) (q (q (w 0x652033c05303e9 0x2c16c406d8162 0x2c603184c480df 0x114a0bac0d50685) (w 0x35427541958b52 0x3ee2d780fa83d3 0x11203ec2db00f9 0x1822021c0430002)) (q (w 0x14141df40458226 0x9b40b2837083db 0x4fc0a0826082cb 0x7d6172841083e7) (w 0x67421041f9842a 0x3ac07d42278346 0x6ee0dd85a0848b 0xb5a130c2450319)))) (q (q (q (w 0x1262112c2f3044a 0xf9405c4267849e 0x9b611382088173 0x15e2137c2ab0ae5) (w 0x6ec0fd82590c72 0x82214bc1fb0932 0xaac046847b0092 0x67400d82c1058e)) (q (w 0x6ec09c8133077a 0x1262bc860b03f6 0x128409682330651 0xa5419882d50312) (w 0x188c254838302de 0xbf425385dd0756 0xd6c17d859d093e 0x103430b83d1065e))) (q (q (w 0xe3c23585610156 0x6c031806100be 0x4fc22b849d052e 0x4e409983bd033a) (w 0x182c2bc81fb0376 0xbf41d584a68467 0x12424b42d985f6 0xb641ad842d0ada)) (q (w 0xabc0c5849f02de 0x4cc1de819d052e 0x15e40fd81bb0272 0x56407c40498c16) (w 0x3ac17981890b96 0x188c25382fd093e 0xf4401b835b05f6 0x1584055840d08b2))))) (q (q (q (q (w 0xe3c235821b0506 0x18c030805f0466 0x115c14b801b0092 0x4cc1de819d027e) (w 0x182c0fd81bb0272 0x7ec24a84990af2 0xc9c11f83148037 0x8ce00582ce8093)) (q (w 0x4cc09c83a70012 0x2400583d8847f 0xc8214bc549000a 0x105c2bc42d9845e) (w 0x6e0fd81bb0036 0x7120ddc1830385 0x1142d641fb8096 0x1162c4819d0b42))) (q (q (w 0x3542d683dd0389 0x344079804503ae 0x6740c58189002e 0x5042d085d30b12) (w 0x3ce02f818a808b 0x11602281410c41 0x191216dc05f08d5 0x57c0a643158526)) (q (w 0xa9c1bb80bc829b 0x70c097823e8643 0xde42a5412f8406 0xe4211fc5490a8e) (w 0x2c1ec857506f2 0x8fe11f80050012 0x31a194c113064d 0xb8400280090016)))) (q (q (q (w 0xe0e07582248687 0x13c21dfc15500dd 0x16d41ab405580aa 0xd5e16582fd06ca) (w 0xf6623d81fd08fd 0x96404a808d04a9 0x754224859284ab 0xfd42788113038e)) (q (w 0x9640e5808d0b12 0x117412a840d07a2 0xf6404a857b0166 0xfa40da804509e6) (w 0x125c11682a283ab 0x44c0e3807102d2 0x15c41e883f50942 0x16241628407081a))) (q (q (w 0x115c12c81cb011a 0x15ec05981d503fa 0x13cc1f4809507b2 0x7f42f281b5008a) (w 0x13a20b4c57b03aa 0xc020eac49703fa 0x129424a825584a6 0x954273430188ae)) (q (w 0xc040fe845d09ea 0x5a4159857a84ab 0x11412a84f282d3 0xde427b4255836a) (w 0x16dc252430189ea 0x139a180c30103fa 0x99c24a41f383e6 0x13cc2c481f303fa)))))) (q (q (q (q (q (w 0xc020f9c1b5008a 0xc403d43018766 0x12521d9c051038e 0x4621eec4e703fa) (w 0x16241f483e1020e 0x127c0fe84ee87cb 0xcc42c984f0882f 0xe141168359065e)) (q (w 0x93c2c4845d0072 0x10341e884070b2e 0xfa404a808d0b66 0x6d402284f302d2) (w 0x162409f81fd0af6 0x56c2524385836a 0x54416483b106ca 0x44c0e18051064e))) (q (q (w 0xcbc19883b70942 0x101c22081cb0b12 0xfa404a808d0b66 0x6d402284f302d2) (w 0xd641c2849d0af6 0x93c2d9840d07a2 0x13cc1f48095011a 0x15ec0b481b5008a)) (q (w 0xe1612c861882d3 0x2520b4c16907b9 0xede1f481b5040a 0x9541da820b03a9) (w 0xb540768131006e 0x7cc1d884e302b6 0x5440388031027e 0xedc0e18051038e)))) (q (q (q (w 0xc9c11682e107ba 0xcc402a81130b26 0x13cc1f48589065e 0xc5a105c1b5008a) (w 0x254046857b0b36 0x10b42b683e902d2 0x114279820b06b2 0xffc0ad8301036a)) (q (w 0x4cc09c81f307c2 0x1142798095040e 0x16241058169036a 0x15ea105c3e90386) (w 0x6d402284f3049e 0x6d4102820a84ab 0xf72102c3e9012a 0x8c4227856d0b66))) (q (q (w 0x1142798095011a 0x44c02a8169036a 0x5a62c483e9040a 0x15ec0b482a903a9) (w 0x816162857a82d3 0x7640eb81490779 0x4d41de420b8412 0x29410584568603)) (q (w 0x2960538491011a 0xe3a105c0af01e5 0xfd218bc5b10ab6 0xefa1dac231084a) (w 0xede0e481c703c6 0x5160a28149077d 0x57c2c580170315 0x3941df818a8293))))) (q (q (q (q (w 0x3a41c74425802e 0x44016838e8893 0x155c16a82af0b3e 0x44c0948593064e) (w 0x622229c01b091e 0x12741de83bf0342 0xbe42c980f888b3 0x934125821b045a)) (q (w 0x41c0988129006e 0x11413384a288ff 0x554186830084cf 0xc0607581890756) (w 0xc040d5813508b1 0xc06075825308ae 0xc141d581a108e1 0x99c2d183010946))) (q (q (w 0xb32133c01b091e 0x41c2cf82f7002a 0xfdc23f42cd81d6 0x4d422b826706f6) (w 0x41c07581270aba 0x99e24a801b091e 0x49c25182cd05f6 0x6ac0d083bd08e2)) (q (w 0x125a180c01b091e 0xe94145430587f2 0x12a41e683c900ce 0x63405781b9060a) (w 0x1042508011002a 0x115c2ae8029064e 0x4c40e38037092a 0x19e08380cf01aa)))) (q (q (q (w 0x4a409a855d05aa 0x6c2478107024e 0xe3a182c07504ce 0x8ac18243a58052) (w 0xbec245826705a6 0x19a133c0cf0946 0x169c1b2430581d2 0x176c0c4849f02a2)) (q (w 0x90c1e583770116 0x34407c82350426 0x123c2c584a5019e 0x167408242138036) (w 0x934125821b045a 0x84c0898559006e 0xd6421185970882 0x3842c580ff04a6))) (q (q (w 0x6c24781b501fa 0xcbc2d1813d0946 0x441c74105892a 0x71c0288029031a) (w 0x41418c81130ab2 0x384067801b091e 0x168c09e80fd036a 0x6d41038094820b)) (q (w 0x84e09483ea840f 0x3e4112849f067e 0x69c02284a30322 0x7640e181830aba) (w 0x6c247819d077a 0xd9416485ee8497 0x18c41ce843b0882 0x54412581750b6e))))))))) (q (q (q (q (q (q (q (q (w 0x129c05781910386 0x7642ae84a5034e 0x6c247819d077a 0xc6616184988497) (w 0xef412581070915 0x92e00d848f033a 0xc0219fc1710bd5 0x6c24782cd0746)) (q (w 0x60c03384a2859b 0x70c2e28129026a 0x6e42ae82cd05aa 0x6c24780d5020e) (w 0xcfc12585a3015e 0x12c058838e80cf 0x123c088812d031e 0x70c0e285a30036))) (q (q (w 0x19c1df801b091e 0x6c247849d067e 0x7941de40678496 0x19e07e80668497) (w 0x13941f586250115 0x16410f82f68117 0x123c0338206859b 0x6041e940678036)) (q (w 0x169c1cd84330876 0xddc279848d05fa 0x7742728387094a 0x4e409983e10282) (w 0x6c24781690952 0x127a0c0c1b50b12 0x4b42538181044a 0x774272838701f2)))) (q (q (q (w 0x44c09c813307c2 0x6c24781690952 0x6060da85890282 0x3e4103c12d0449) (w 0xf840ee84e5070e 0x12a408981390266 0x50400d848f02d2 0xd92180c1b50b12)) (q (w 0xbf42d3835b0b6a 0x6040bf8301082e 0xe1c252857b04b2 0x123408984e506ee) (w 0xf840ee814109e6 0x4fc22b81390266 0x6c24781690952 0x5fe2538589036a))) (q (q (w 0x10dc2b686150af5 0x6d42c4814109e6 0x185c1cb843e8303 0xb240c083650af6) (w 0x12941ec83b3065a 0x56c19782a700fe 0xf241e584e502a2 0x5fc2f681c70386)) (q (w 0x2340a084f3094e 0x4cc1f081dd012a 0x12a409f84570272 0x6d400d848f02d2) (w 0xe142bd417f8b12 0x16e42fd832f054e 0x4e41f0845702fe 0x2342548133027e))))) (q (q (q (q (w 0x2540b4814109e6 0x6c24781b50b12 0xe2c13883ac82ff 0x5fc2cf848a8303) (w 0xa8c123849484e3 0x15b420182eb058a 0xd9421a843707e6 0xbec138849f0b4e)) (q (w 0x5fc2ae84a5075e 0x123c03380a502a2 0x8bc24a42478036 0x1284123828d04de) (w 0xa41e483770656 0x125c03d8243014a 0xad410c847b0766 0x14403881c3093a))) (q (q (w 0x6c24781c7054e 0xa64123c0670302 0x168c09a830484e3 0x1e403f838f0412) (w 0x5fc033801b091e 0xf0425183bf0576 0xebc1d6830f0626 0x14424e82d504e2)) (q (w 0x123c0e381c30aba 0x19c0bf81810036 0x2da0c0c247041e 0x168c104807f028a) (w 0xebc111829b0b3a 0x127412381810616 0x71c0e1817f00ce 0x60624c801b091e)))) (q (q (q (w 0x91e1898129077d 0xefa138c3cd0386 0x12741a4829b81fe 0xad60bf801b091e) (w 0xebc15a82470431 0x70c0bf8067093a 0x6041e683cb0716 0x832123c01b091e)) (q (w 0x8412782ab0562 0xc6c18e82c70586 0xf442df856d05fe 0x169c1b28435086e) (w 0xd1c1a084a30942 0x29414c8219046e 0x19c24d8493093a 0xddc0e18151094a))) (q (q (w 0xf3419783cb0716 0x5fc2ae849f0302 0xa3423d801b091e 0x632010c499048e) (w 0x12741a4842500c6 0x5fc033801b091e 0x4c008818c814b 0x86413883ae8027)) (q (w 0x71c03c838f014a 0x14424e83cd0042 0x123c0c083cb0716 0xa54033817f0036) (w 0x1e41c780a5093a 0xf340108051038e 0x8600d848f0302 0xc2c1d782230679)))))) (q (q (q (q (q (w 0x5fc033849d0432 0x63414182f4814b 0x3e4186860501ce 0x2941a48341077e) (w 0xf2c1e6838b0042 0x12742ae81c30302 0x6c247817f00ce 0x63414086048043)) (q (w 0x7941de83fd01c2 0x6c247802103c2 0xef2052c06702fe 0x840f081e50b92) (w 0x606033801b091e 0x7840f280ff0779 0x83600d848f0042 0x10dc2b682bf0931))) (q (q (w 0x115c2d380a306ca 0xb401d85930447 0xa34252801b091e 0x156409d8222846f) (w 0x774248838f046e 0xd7425181e708f6 0x634026858b094a 0xff4070818902a2)) (q (w 0x123c0f081e5077a 0xa34052849f0036 0xeac1e183770302 0x840bf8067041a) (w 0x5fc0098130814b 0xef407080a500ce 0x840f081e507fa 0x860bf801b091e)))) (q (q (q (w 0x162c0c481550c75 0x5fc033801b091e 0x55407840a58042 0x155c1de40f182be) (w 0x123c0bf80210c6e 0x3841d585ed0036 0x19c0bf80a50916 0x1842052c01b091e)) (q (w 0xc341de41818456 0xe8423882670302 0x19c0c48155014a 0x122c00d848f02fe) (w 0x62c0aa84708303 0x5fc033801b091e 0xe8403382450502 0x6040bf80a50916))) (q (q (w 0x6c2f6848e814b 0x11c403380a5075a 0x19c00984148303 0x49c2cc420d82fe) (w 0x154c078821105a6 0xe3c010801b091e 0xebc0bf8181041a 0x2941d68067014a)) (q (w 0x19c1d6402180ce 0x123c01083bd0bda 0x1722010c0a50036 0x122c0108067014a) (w 0x29602581c88043 0x840ae80f18316 0x5fc033801b091e 0x12a40f0824a8043))))) (q (q (q (q (w 0x57403380f08303 0x3c600d848f02fe 0x168a106c15d0385 0x123c0ed80790892) (w 0xe92111c17f0036 0xcbc1e342378022 0x16412e85930542 0x802122c37106e6)) (q (w 0xf542358199013e 0x12942dd845101e6 0x75c2f68491048a 0x129c1568553077a) (w 0x11ec03881cb0042 0xe3c24b80310446 0x724078818b002e 0x3ac070801b091e))) (q (q (w 0x19c0bf81890916 0x62424580e10302 0x5fc033801b091e 0x8040cc82da8063) (w 0x28c1bd842f07aa 0x1254098803b08ae 0x123c2b2849108f6 0xbf40bf80e10036)) (q (w 0x28e01084a7093e 0x28c1c780130be1 0x384033818d01e2 0xcbc2ca40a382fe) (w 0x86c1298593049a 0x167422b802d01f2 0x4ec24a838f0ace 0x167c01b801101fe)))) (q (q (q (w 0x6c247818d0146 0x5fc07080f100ce 0x7941df84710946 0x57c0e5849d03ce) (w 0xc40df817f02aa 0x1282051c01b091e 0xffc19783310656 0xb401d845704a6)) (q (w 0x4c1c7402d892a 0x12a40e58067005a 0x57c25280a30b6e 0x55423884a30042) (w 0x6c247817f0062 0xcc41ab401381e2 0x167c2ac849f0942 0x129c23884a30026))) (q (q (w 0x16dc254815502a2 0xc40af84a50146 0x8400d848f02fe 0xbf409b84a28027) (w 0xd9421a83f305da 0xefc24f84530b4e 0x4c06e80e101d6 0x19c24e80a30b6e)) (q (w 0x5440788021094e 0x5fc018815f094a 0x4e245801b091e 0x5fc00d85ab091d) (w 0xc62e2802d8026 0x8425382fd0946 0x123c00981c28147 0x84c04540dd8036))))))) (q (q (q (q (q (q (w 0x12741d8848a8303 0xb606e802d01e2 0x41422b41bf8922 0x114c1df83270276) (w 0x3c40bf8067093a 0x168c009801b091e 0x3c19c80b8820b 0xd5c17684290666)) (q (w 0x10d40c9819707e6 0x12842d383650866 0x5440df81ff020a 0x28c01884a301ba) (w 0x126c24382e905aa 0x129401084a702fa 0x123c0bf80130aba 0x8dc157400f8036))) (q (q (w 0x3c40bf80670b3e 0x127c0e3848b0063 0x6c2478013001e 0xb540828180801f) (w 0xd4c01685a30062 0x16dc0e18155038e 0x842ae84a5001e 0x6c247817f0026)) (q (w 0x3c2e284a2801f 0x123c00981c302aa 0xe3a007c17f0036 0x6240c580170096) (w 0x6c247802f0382 0x4e007817f00ce 0x86074829b0311 0xe3c016c15d0389)))) (q (q (q (w 0x5fc033849d0042 0x123c2d18111020e 0x86009800f0036 0x6c247802d02fd) (w 0xa3418c402d8026 0x12a41e683af054e 0x15b418e832f0662 0x19c21a84370b7e)) (q (w 0xd92018c00f0206 0x128403380310c26 0x3c00d848f0226 0x60421e40318946) (w 0xc425382fd0332 0x4ec25184570152 0x5440aa83bf0b8a 0xb41c780e90312))) (q (q (w 0x842b3849f0b4e 0x19c24e831708d6 0x444083849102fe 0x168c08980f9094a) (w 0x86007801b091e 0x6f42d180b102fd 0x6c247800f0042 0xc6030818a805b)) (q (w 0xe3a051c0eb0311 0x840de802d0062 0x168c088817f00ce 0x8600d848f001e) (w 0x62c07580190861 0x44c010815f0b16 0x6c24785a30222 0x66007817f00ce))))) (q (q (q (q (w 0x6c24780130389 0xef4070848a8027 0x123c009812303ae 0x64007817f0036) (w 0x3e0bf80670312 0x55400c849d0761 0x123c0bf800f02ba 0xefa007c48b0036)) (q (w 0x4e0c5818d01ce 0x3dc31182810319 0x660e283bf01fe 0x8616185690b75) (w 0xd92016c63b0c45 0x3f41a140678776 0x6ac1a140a9866e 0x4ac2f940b98342))) (q (q (w 0x24005846c81bb 0x3c623b800508ee 0x2c004800507b5 0x3840c641058a86) (w 0x41c02841238352 0x2c00280c280a3 0x68c1a181648257 0x55c0c4413b834e)) (q (w 0x64e0a0842082fb 0x12e20cbc1dd0791 0x666004800b000a 0x662006c0090019) (w 0x7ac10441998a7a 0x7060058390837f 0x3020ffc15b06dd 0x5c0bb855f03f6)))) (q (q (q (w 0x5bc0b981890316 0x8060fb800e802f 0x84e17382e30751 0x1702111c15f06e5) (w 0xdf41e7423781aa 0x744160424586f2 0x91e088855283a3 0x17a2125c2a90589)) (q (w 0xd3406f424d81c6 0x92e12c824a81bf 0x94e0b5816f0795 0x99e09081290655) (w 0x9c607d816f04e5 0x9ce0b981710791 0x5ae0b581710311 0x15fa01ac0350111))) (q (q (w 0x1e41db428d8222 0x24060818e8533 0xa6e1df800b000a 0xab608683450655) (w 0xfec231824f08cd 0x5fc0fe84f88563 0x4842ea416982d2 0xad62af800882ff)) (q (w 0x71215fc30d05ed 0x10aa160c08500fe 0x2409542c581c2 0x2c004807a8257) (w 0x16440f28008858f 0x6a40cf829a85b7 0x78400b83c88353 0x6a60d4818a802f)))))) (q (q (q (q (q (w 0x6220e0c5470381 0x1400482eb8182 0x85c15d857685db 0x175c2d942f5842a) (w 0x93c20785b285ff 0x1bc09581c88603 0x4ac16381c8860b 0x42e08581c68617)) (q (w 0x42a185c06f0615 0x2c006410b83c6 0x1bc176400d800a 0xbae06282ea85db) (w 0x3ca0d4c15f0351 0x30a0cfc19f02b2 0xc3e0e185910066 0x14aa0d4c54f0351))) (q (q (w 0xe4a189c5290662 0xc5e00480050016 0x12d218cc0930905 0x484095432780f2) (w 0x24c04d84548667 0xbb600582ec8137 0x26e04d828f08ad 0x774147c0450005)) (q (w 0x168405782090673 0xe40d684ce867b 0x133426c847d08b6 0xcf405a800f09a2) (w 0x168c05785a1060e 0xd0c0fc830a816b 0xcf60eb81d903f3 0x7e408683b304cd)))) (q (q (q (w 0xc1c19e80f302aa 0x16240d280b50b42 0x3dc0c640b58b46 0x162405a81a500be) (w 0x26423a40b58b46 0x2b4235410d813a 0x1425b41f9813a 0xc5a183c00b0012)) (q (w 0x14c418343178a8a 0xcf6149850e860f 0x187219fc1a10c55 0xd162c283bf0256) (w 0x146a006c4650019 0xcf4239434785fa 0xd2619a806e867b 0xae21a6c1d90a9d))) (q (q (w 0x67409d43538482 0x18403180c68277 0x84411585d086af 0x15bc0aa802d05a6) (w 0x142e7402d834e 0x3dc1df422b80de 0x7742c2818b031a 0x8ae0d1822a81ef)) (q (w 0x178a0a7c129029d 0x3fc179405b80b6 0x45c17542d381ce 0x188c03480f686bb) (w 0x1a60d281dd0412 0xad2085c0790215 0x1340fd42b585ce 0x3760aa80dc809b))))) (q (q (q (q (w 0x37a05fc0bf0489 0x16bc13840df85ba 0x2fe16f80be83f7 0x96a00cc17f0031) (w 0xbf431342458422 0x117c055847284b7 0x6fe0ce81be8157 0x7742c2822b01ed)) (q (w 0x157409083448457 0x312138c1bf03ba 0x96c28142dd82ba 0x6c285850708be) (w 0xd161bc864485bf 0x52c0a0863504d9 0xde4165806684db 0xb4e169838280cf))) (q (q (w 0x6520cdc19d0335 0x96c283436f87da 0xb7a12dc50f0a16 0x4cc03742df827e) (w 0x6040d1827086e3 0x6060df81dd0412 0x70a1bec15d0061 0x4aa1c2c189025a)) (q (w 0xefc1c2412b820e 0xcf4055825a8717 0x58401840ab88be 0x4340fc84908063) (w 0x16406e8164821b 0x176206ec15f0702 0x13ea0b2c15f0b9a 0xbaa0fcc01b0402)))) (q (q (q (w 0x162a12dc0c7029a 0x79416380e101fa 0x4442ae81c903c2 0x82c23a42c782be) (w 0x1dc193420b8526 0xc9e24880930906 0x71c0e2815d0185 0xc6618c84908703)) (q (w 0xc64053809d08f5 0x1dc04e838e814f 0x86218cc0a7064e 0x13c1c042198696) (w 0x37606e825a809f 0x29e05380790631 0x52218cc3ed0571 0x3f40954327829a))) (q (q (w 0x9941ba412b8262 0xb941af416182c2 0xecc196434b85c6 0x6542e1844a86eb) (w 0x90c192438187da 0x122426e438f847a 0x6de0db82088723 0xd4a1cbc13f0b41)) (q (w 0x27428a4245848a 0x15c42ef4353892e 0x11d404784908737 0x25c234408f8906) (w 0x14740568478812f 0x7d617081f4815b 0x84610782110571 0x107c16882430631)))))))) (q (q (q (q (q (q (q (w 0xdbe164836e8633 0x99a12bc24104ad 0xc442644267847a 0x12ec10d80c88743) (w 0x10641e882490636 0x93c223844d0b2e 0x32611782310662 0x25a109c2130b8d)) (q (w 0x4e41a140918122 0x179a036c06d0266 0x2b429f4097845e 0x4a409383c8815b) (w 0xe0c1a1818f06d2 0x67c02f812301d6 0xa141784231816a 0x92617082e30b52))) (q (q (w 0xb4412182630575 0x83c30d4285883e 0x51c1c38342841f 0xcec20883c90296) (w 0x48c1b8818a85e3 0x48e02f81a5033e 0x67e0f882b705e1 0xc02168c2d105a5)) (q (w 0x57c2a842d385fa 0x27c23d42f18be6 0x23e047809108d6 0x2460ad810700dd) (w 0x18a204fc2510bed 0x50c22f4251851a 0x140c153848f013e 0x123a04fc509045e)))) (q (q (q (w 0x13ec281809f013a 0x71204ec01b09fe 0x2a2048c1c70122 0x53412d82370222) (w 0x63c2c5806100be 0x6d40af80eb0162 0xd3a054c09d013f 0x50c12280a90696)) (q (w 0x53610085148153 0xf9a054c5a30152 0x18c2ec42458ac6 0x1dc06140ef81de) (w 0x96e2ae860d005e 0x84415c821504ad 0x95e054805907da 0x2c0048041059d))) (q (q (w 0x4f409b8143000a 0x2740e682b9042a 0x95c054805907da 0xa3a005c14d0b46) (w 0x2fa005c00b0282 0x111c04b83b90bea 0x10042b883d10b7e 0x8bc1eb829f039e)) (q (w 0x74425d40418662 0x10642b68423088e 0x2761278331083a 0x140c04e836f012d) (w 0x142c287804104ba 0x13fc284851109f6 0x31a020c2e9054e 0x25e146825100ee))))) (q (q (q (q (w 0x2c2d1809f0081 0xa1c2ec40418036 0xfd204fc22301ce 0x2a612784190846) (w 0xfd400f839b0845 0x36c20983510176 0x73c05485e7063e 0x8bc0648331049e)) (q (w 0x144427d850b0a06 0x7e17484ff0a12 0xc3409881070685 0x3b414582f70022) (w 0xc3430340a9843e 0x2a404b81e30686 0xc4c18e40978c1e 0x16ca054c52d0a52))) (q (q (w 0x106c29f854d015a 0x6cc2df84070152 0xa841a184010ae2 0x70c0388103020e) (w 0xd0a054c2c9038a 0xeb405481df03c6 0x9741b683670202 0xafa04bc2a7012e)) (q (w 0x15740da40a981c6 0x2a41a181e3020e 0x25c13c827f0c1e 0x25e1538361003e) (w 0x2a610f80ed05f1 0x158c03b80c30385 0xc12056c28d04a2 0x2b404081e3049a)))) (q (q (q (w 0x73415c82150152 0xa9c00f809707da 0x104005801b06c2 0x39c0c4401f857a) (w 0x96a020c15f0172 0x7c2d1409781de 0xa941a982fe803f 0x87c07682f705f6)) (q (w 0x72c1da40bf815a 0x93c29a8331017e 0x140429784cf0a6e 0xa9c00f85270a76) (w 0x7e00582bd0036 0xd44259801d0175 0x654054841304ca 0xb2406d811f07da))) (q (q (w 0x32404e85e7063e 0x143c281822f0662 0x13fc28485110a16 0x761748361054e) (w 0xbdc04ec13905ad 0x76c056821f01da 0x2c1088003003a 0x7615e801f0036)) (q (w 0x3b4054809d0599 0x84426781db015a 0xaf400d801d0a02 0x117a00ec01f0016) (w 0x8bc247813f0bf2 0x13fc28485030006 0x1fc09981b6813b 0x4e405682490122)))))) (q (q (q (q (q (w 0x274001809183b6 0x244267409d854e 0x7c00e809d0a02 0x7600582bd0036) (w 0x10041e884bb0a05 0x141c11782fd053e 0x1424288850b0a1e 0x6d200fc2a709fe)) (q (w 0x252048c059064e 0x2b4040808501ba 0x97400f82650122 0x6c15e800b032a) (w 0x21600e805907da 0x7c04282f1098d 0x1641f6819504ba 0x21600d800b003a))) (q (q (w 0x164056832702d1 0xbc40b4409183b6 0x6c00f80850122 0x65412e800b057a) (w 0x7e00e805907da 0x9a41bb85f303a9 0xcc417e852f049e 0x14d429b85390a66)) (q (w 0x7c293853b0a02 0x164005801b054e 0x4e40f6401f803a 0x17842d08133010b) (w 0x24602c81f907d2 0x96c04081af0391 0x5842d1815f0162 0xaf400f8091036a)))) (q (q (q (w 0x20600e80590036 0xc0ed83a70159 0x73415c82150102 0x2c15e801b0122) (w 0x7c00e805907da 0x760a081f88017 0xcf4239809905bd 0x140c1c0848f00da)) (q (w 0x740fc82110632 0x143c282800b057a 0x164a00ec5a10036 0x6d200fc243047a) (w 0xdcc0ad81630762 0x7d413582770446 0x74005801f0572 0xae2040c58900db))) (q (q (w 0x88a048c215042e 0xc3a04ec26b04ee 0x168c0ed834d0276 0x2742a8822304ca) (w 0x1b418c808102be 0x7600582bd003a 0xae414a82770425 0x1682036c0910422)) (q (w 0x88400a8001023a 0xdcc0c181850516 0xae41358277075a 0x9ec1d081ed04ce) (w 0xd0a000c01b0422 0xd7c20283250622 0x8a413c824304ce 0x740008443052a))))) (q (q (q (q (w 0x24400583190422 0x3a4175400182d2 0x2e41ab8031031a 0xcac2d08109022a) (w 0x1b4121823d064a 0x2c18c801d0002 0xdf41ae400182d2 0xcac15680b90292)) (q (w 0xae4121823d064a 0x2c00e8001013a 0xe5c22f400182d2 0x140c153848f0bf2) (w 0xf7c30e400b845e 0x9941b5801583ba 0x4cc09c830a803b 0x1614089861d02b6))) (q (q (w 0xe3c15d406d83ba 0xc8c139408184c6 0x8bc02a409183fe 0x1cc0368255073e) (w 0x16241ee800f0af6 0x6d400083d903aa 0x1b61f48095011a 0x1174054c22f0bf1)) (q (w 0x15940fe811309e2 0x16241ee800f0af6 0x1b403f80b303aa 0x415381b5012a) (w 0xbc2ae406d87d2 0x9cc18540ad8c1a 0x32a05dc1370146 0xc2c16d81b90062)))) (q (q (q (w 0xc2405d80b5002e 0x57c10c835f01de 0xc61218241013a 0x176414483570711) (w 0x27a05dc0eb058e 0x57c2c882db078a 0x2fe0af8438813f 0x91405f806100f5)) (q (w 0x8c405d8017013e 0x90c10782f501de 0x1ea04fc09d0576 0x17cc0a9860d015a) (w 0xc404f805902c2 0x417a820f0576 0xc603681f9013a 0x52408d80b5046d))) (q (q (w 0x96c2ae80ad0162 0x7e40af803103ce 0x153a018c06d0002 0x3940b2407b83ca) (w 0x45c18583570bb2 0x8f400f832b002e 0x20414282bb0486 0x1b403d809d05ea)) (q (w 0x2440dc40178002 0x5242ec81a901ca 0x7d412d855d00c6 0x7e400b82b703ce) (w 0x7e03680010062 0x142a005c00b09fd 0xa1428381410982 0xb0c20683d109fe))))))) (q (q (q (q (w 0x48c2398099067a 0x123c282850f0b42 0x140400585090a06 0x6c036801f0002) (w 0x4fc0554031854e 0x48c018819f05a2 0x2c28485030b42 0x400d85050a02)) (q (w 0xa2a005c06d003e 0x69402c82ef053a 0xdf403081610bfe 0xc0c1078015003a) (w 0x560ee809d02be 0xb040c0814b04e1 0x57c000801f002a 0x8aa00ac06d0016))) (q (q (w 0x25c12d81bf00c6 0xd3408980170582 0x57c0ee861d002a 0x1b4000801f0016) (w 0x79402083428017 0x3bc06380ad03c2 0xdfc111826506c6 0x163413e818a802b)) (q (w 0x5402c807b0172 0xdfc1b1815f0446 0x7bc04285a0802b 0xa5412184cb03d6) (w 0x5428281f900ea 0x4036800b06fe 0x18406140018036 0x62a005c18f0162)))) (w 0xb1414d83bf066e 0x2b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1990877),(1,138554572808366),(2,1026919682631073927),(4,1026919682631073931),(5,6752310067930112245898),(6,810742502202146832),(7,30),(9,69823878640316744065187990),(10,68915671624572380950904982),(12,616563055457127402761241419930),(13,59),(16,309521584070576447957808676896),(21,783720353071489158),(22,41875732786451682312077987517155360936),(25,101167352135815),(26,4807475826508591366795195292188810),(33,11678122127),(34,1974465),(36,9298240006267967209642),(38,103366643605651),(39,6936818045462168944774),(40,846779546028318867),(42,15704965226),(45,828762948898070675),(46,100616656593031),(51,309521584070625995801053593650),(52,626472924070831977511016300697),(55,1026919683100868776),(62,2535600816102142132265419658395682),(69,626472622208523650349258932396),(71,105563586494497),(74,12550848672),(77,85771571437601),(80,783712107270774817),(81,1040432681274720431),(82,842270998262898835),(83,7084391982655930638369),(84,32342344757422828875407377),(87,1515673),(90,1425561),(94,36574286124867380446691360),(96,91819019944070),(97,94018043199622),(98,98416089710726),(101,95117554827398),(102,99515601338502),(111,277331515939561726010775109666),(120,810742502202212376),(121,101167352135833),(123,76471679376112044857458838),(124,16242262243),(125,9187577558973266985127),(130,1053941280395296874),(133,102815948316811),(134,105563317608481),(135,34155733468823776722681870),(140,8929070911221921120426),(149,68915671633582329186009230),(151,68915893003521162070081711),(162,8412584595156257628305),(167,1080994214375129232),(180,2064566),(181,103916131229862),(186,9335169527061300076717),(190,828762948898177171),(191,106115422855322),(192,626472622134709629916601049248),(201,1085473625149374632),(203,1139544861982597307),(204,98967590600800),(205,869295345544462493),(214,32342344752912628822712334),(218,1573046),(221,6936818046562217574567),(223,1139516820879220896),(224,1089970077414260850),(234,1491034),(244,76473413397078220452782240),(246,837768498281513018),(249,1491025),(253,623997044361407791257462661287),(256,65),(258,1585367130567213088),(259,74962256293718159898534056),(261,58035191651540438717505600),(262,846779546565165203),(264,16913244361),(270,8523422688884410474671),(273,1099011913835569335),(274,9150666051479267508390),(275,869296445190422700),(281,564555066033151200969620537478),(282,1080994218401956012),(283,1116998273120706712),(285,29319698112943135964528654),(287,76171477310752275358351477),(291,842270998598623371),(293,106390084321065885076029457),(297,139102986346675),(304,75264635363083714307678358),(310,1085473625350701216),(311,29319808829433623911571482),(313,139104060121269),(327,16913014958),(328,98416425255046),(330,136904500256972),(331,1116991675178483832),(332,68915671624569631903293579),(343,1040432681274695830),(344,131951059804241),(346,1103484724587069579),(361,36574175471427285001297952),(362,16242229475),(363,1117024664621220008),(364,13355924648408021327914),(366,842273747645841542),(367,594280739212891351327091392544),(373,828762946549137542),(374,8412544060560386654376),(378,16980418716),(387,98967590600794),(394,309521584107469918509283385369),(395,1080962878159519856),(400,74054860457265503704383520),(404,1062978719843836079),(409,125356406562984),(410,15369437304),(411,102816753819818),(412,106115557187758),(414,9150422813660022513722),(415,1139547609419407541),(417,124806650757288),(418,309521584070576445756906143773),(419,8486367031562886520896),(420,6789212565475876470904),(426,34156139369260888915304480),(442,8670987631525918752924),(445,1657386792259280913),(446,102816686727315),(449,74962256293718160435437736),(450,6936818046012461826223),(453,564557484327566339441079713960),(456,1135040158682259573),(457,1080944184179867760),(472,8412584591307698462866),(473,914334090999971996),(479,8412557571359201657000),(488,3481969),(494,1491022),(497,846779546028261515),(498,1089974476131958952),(500,1523894),(501,9335169527061367193780),(503,3449209),(504,8707854100274663620672),(514,1121529911972389045),(522,824254950485901447),(523,15436529766),(524,3383659),(531,864790096045736000),(544,3383667),(546,100616992120970),(597,58035339234529919429312576),(598,72542670448848202592682128),(599,106115087368367),(602,864771402066083904),(606,12765709898993713274909),(607,36574175471427282584936465),(609,1135006073687965820),(612,1121523865061089449),(617,8486321992267675230262),(626,9335151511563211866284),(630,4464621031975742021649),(633,16107618416),(682,1058470170803527855),(690,1139516821147566234),(691,1044962122311065775),(693,102816753819802),(694,3514721),(696,3383643),(702,3416445),(704,1058449279075721355),(705,138551418585212),(706,16980418748),(707,1058452027854921882),(708,1491118),(711,106115422896301),(712,103366643826827),(713,1062978718233223343),(718,1044962120432017583),(720,1523886),(721,1573038),(722,95667310641286),(727,16711983288),(732,1139547610761617589),(733,14020088512500852293692),(734,129207784136843),(741,1058442130840731787),(751,12765628834750780792858),(758,134702725243050),(761,1099011914909311159),(764,3579082724901046706193),(766,1121502422369714342),(768,102816619479187),(769,1121530462130856117),(780,4169450602750603296800),(782,1139516821147631786),(783,1121502422705299616),(785,1121523865061171383),(787,4169432588351824986129),(789,1139547609419415733),(790,1139544311153000629),(793,6752314571529672384654),(797,76171514204269013099806900),(798,1103483076057931942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x5e15a86030011 0x5e00b80ff0991 0x61c06280110261 0x4420a401d82ba) (w 0xc609383e2803f 0xeb2020c11306e9 0x2da02cc1a10c7a 0x1ac02b406d81e6)) (q (w 0x224043827502da 0x1c0e381c5004a 0x93c11d400780f2 0x109c0938050804b) (w 0x3a4060837d0342 0x168c070801b09f6 0x82c28b4051836a 0x3040ae80510a46))) (q (q (w 0x13ec0da85a301d2 0x15ac27d40578036 0x12ac0e4406b8036 0xdf40ae80e100d6) (w 0x6d42d180e90182 0x8da035c01b09f6 0x13ec1be80af00a2 0x6d407480c10036)) (q (w 0x8bc28940518b46 0x10428e407584de 0x88c16a851700ea 0x144213817302e2) (w 0x2bc28a8483011e 0xdf4038807700a6 0x13ec060805700d6 0x38407580e90036)))) (q (q (q (w 0x52020c1b50b46 0x147408985930252 0x14628c822d045e 0x6340aa80fd00dd) (w 0x540888041031e 0x168c00d84fb0a32 0xdc0874053836a 0x10409b81310a3e)) (q (w 0x14402981070216 0x6d42d1801b09f6 0x4440204053821a 0x15e2d1801b09f6) (w 0x120c29282930689 0x29c23a85230a42 0x88c0e581df03c2 0xa04143805f075a))) (q (q (w 0xcdc2f681c30392 0x109c1df8057002a 0x13ec28c80e901c2 0x15e0da85a30036) (w 0x147c2ce83470c4d 0x109c149813d01fe 0xec0b5852308c2 0x11d408683e3002e)) (q (w 0xa04144805f096a 0x146400a81310022 0x6d402b86010b46 0x120a00ac01b09f6) (w 0x118414981ad00a6 0xdc01e84750a46 0x634095805d0356 0x1474031815500de))))) (q (q (q (q (w 0x44c08880c30016 0x146402b8601002a 0x6d42d1801b09f6 0xaa41f8400b8a26) (w 0x118402885f9054e 0x12d401e812700c6 0x180409480310262 0x41c28981b50922)) (q (w 0x6c27d85a30016 0x17e409a8460802b 0x10408584830556 0x124400d84fb00a2) (w 0x2c28981b50b46 0x91c0654017802a 0x3a400b8061030e 0x6c27d800b002a))) (q (q (w 0x145c28a81b50b46 0x560ae80a48017 0x8ca00bc0f905f1 0x2a002c009000a) (w 0x4e41c540098402 0x3640eb800b8266 0x3541c684e48063 0x7842f683c8806f)) (q (w 0xf613983ea8077 0x10610480fd0665 0xefc18b81710315 0x14609380e10a8a) (w 0x13e02880e9009d 0x2a029c12d0419 0x14c1c9802f0376 0x3a4028804f0012)))) (q (q (q (w 0x49c18b402f8a8a 0xec2027c17101fa 0x240c7815d02aa 0xc5a017c02f0a8a) (w 0x674004405181fa 0x13c0e1405180a2 0xbc0c28051020e 0x7c0148392809f)) (q (w 0x2200fc02f0262 0x1514093800503ae 0x38407483930052 0xbc00a81c9003e) (w 0x147c0fb84a2800b 0x151400281550762 0x72002c02f002a 0x71c0c381310052))) (q (q (w 0x1601780050386 0xa4200ac37d0725 0x13c088818900c6 0x5200ec005005e) (w 0x13c088801d01d2 0x18ec1d74005800a 0x760ce8030802b 0x7409981390019)) (q (w 0x3e0fe800e803f 0xbe1e585ed0231 0x10a018c0ff0c45 0xc40378133028a) (w 0xc60c285af02aa 0x161c14180170059 0x51401f80290aca 0x1bc09981470242)))))) (q (q (q (q (q (w 0x440c3815502be 0x5e01881850b5e 0xac01f80290ac9 0x6142d78003028a) (w 0x5c09c8011008a 0x5e03182dc8023 0x53c05b807f0799 0x794022817f095a)) (q (w 0xb602280088057 0xc600b81110c65 0x4601880110011 0x2da018c28f0b45) (w 0x187c0a2801900f2 0x442d1803103ba 0x17c0c285af002e 0x1e15b80068023))) (q (q (w 0x5742d783b1051d 0x2da00cc155030a 0x16bc1998299016a 0x2da018c1dd0412) (w 0x188c0348295000e 0x16bc01880cf01fe 0x640a281dd0412 0x5c0aa815d0762)) (q (w 0x52003c1850b5e 0x7ea00ac1ab0622 0x6ac00a818d0026 0x440aa815f00de) (w 0x4e05084d08023 0x133200ac133051d 0x135c14982fd06aa 0x137c268846f09b6)))) (q (q (q (w 0x3e40468225016a 0xf40ba832f0302 0x7640678183034e 0x5e0af80450266) (w 0x33c00b81450055 0x5409980b501ae 0x22c2c08444802b 0x3dc0a28007016e)) (q (w 0x68c0a580b50412 0x7742c2806f0272 0x1e00a815502be 0x10b42b6824b0a61) (w 0x9642a082fd06b6 0x152429e800d0706 0x4fc09c800505c2 0x55400185830016))) (q (q (w 0x8240468007002a 0x2c0a581928017 0xc52005c01502aa 0x4c23e84df0722) (w 0x2d427084d108de 0x76c0e5800702be 0xcc403340138282 0xe0c0248541020a)) (q (w 0x130c0e083430692 0x1409c815100de 0x4c001815502be 0x5400581cb037a) (w 0xca42a14003800e 0x10ec22083650596 0xa4c2a08227073a 0x3c417182e505e6))))) (q (q (q (q (w 0xd0c0cc8297047e 0x6940d1806f0382 0x54400181910306 0x1c00a815502be) (w 0x69c19a80108007 0x540038003072a 0x7407082ec8007 0xcd42c7828f000b)) (q (w 0x69c00185fd072a 0x164402685a4800f 0x1400381dd0017 0xcd42c7818b0066) (w 0xc1ca81a70bfa 0xcc005818a800f 0x163c00283390006 0x32002c0030312))) (q (q (w 0x14c404985450496 0x15b424e8141027e 0x121415985bb089e 0x17cc0e081cb03b6) (w 0x34c2c780d905c2 0xb9c17281970a96 0x13541c2854909aa 0x1c00180050a7a)) (q (w 0x12fc09f801e800b 0x159c2a081410a8a 0x152429e8477044e 0x1c17080d705c6) (w 0x2e00281a50322 0xf32008c19d025d 0x137c14983c90642 0x234268846f051e)))) (q (q (q (w 0x7640e181250082 0x6740058011044e 0x1c0028191034a 0x3cc19e40038006) (w 0x6c00180a305be 0x2340a0816f000b 0x4cc0f681bf04e6 0xf2409c80030036)) (q (w 0x2e10182ec800f 0x7c40f5813905ea 0x2a003c00703de 0xb940f781eb0272) (w 0x3427680f08017 0x50409f81a5062e 0xac430c400d85da 0x4fc046832f0023))) (q (q (w 0xa9c0038141037e 0x4e0ce818904a6 0x4c00ac01b0a15 0xd2009c0030282) (w 0x12c023817b0782 0x55c02d818b016e 0x94c002401785d6 0x5040df808d0486)) (q (w 0xcbc09c800d033a 0x1b2002c00705ca 0xcb42de80270112 0xf2c1c3817905aa) (w 0x20c03280b68033 0x62c00c83c102f6 0x94c15380108033 0x23400282350032))))))) (q (q (q (q (q (w 0x504096801701d6 0x67409f801301d2 0xcbc09c800d037e 0x54003800b05ca) (w 0x1609980030282 0x1e001801b0a1d 0x4fc04d4005800a 0x3600d81ec8017)) (q (w 0x2c008c19b0266 0x2e2d0808d0272 0x462d081390021 0x1672006c1390019) (w 0xbf401285070436 0x13fc1bd803905f6 0x2cc0a0845f0a16 0xb0c20683d10022))) (q (q (w 0x2c00d85110552 0xc2d08005000e 0x28c0a082de8023 0x4e0ce800302b2) (w 0x8e403e85df01bd 0xee40e984ff01ea 0x8412f80bd0732 0xa8c009850d06f2)) (q (w 0x4424084bd00e6 0x12c427e800d02ce 0x10242be84070ae2 0xaa4161840b07de) (w 0x1c005801b0a22 0x123c00185a1000a 0x141a008c0030036 0x114157850b05a6)))) (q (q (q (w 0x4419e84ff00be 0x67400d85110552 0x14003800b001a 0x168409980030b42) (w 0x6c28140078006 0x3e41c1400b8006 0x28c02c85cb02b2 0x1402006c19d01d6)) (q (w 0x984008c0070036 0xc0c5814102de 0x42009c19d0016 0x2a2008c00b0006) (w 0x123c27f85090552 0x6c288850108be 0x16416a812d0092 0xc1438281080a))) (q (q (w 0x4fc0a0800b0266 0xcfa00ac0130022 0x4c00880150502 0x5e02f8012802b) (w 0xa410880230111 0x33400282d7001a 0xa04031859d00b2 0x5b400b80b70512)) (q (w 0x8740be8141027e 0x4c00a80eb0146 0x67406c80d10016 0x87407d8010800b) (w 0x9b4104816b02ee 0x4cc06c819d000a 0xcd409c82ec800b 0xc1a006c395034e))))) (q (q (q (q (w 0x4cc00680070272 0x1682002c0050016 0xeca003c0050006 0x18742b2825300fe) (w 0xc004400b83ba 0x142d0400387ba 0xe00483dd0006 0x18b2002c02d09e5)) (q (w 0x1c004400d83d6 0xfa2009c1690023 0x1c2c44015800e 0x6626984f0802f) (w 0x24003800f09e9 0x46400581e88037 0x2e00381130aaa 0x18aa00ec1eb006d))) (q (q (w 0x13da00fc341052a 0x860078009000e 0x36400e801f0b71 0xd8407c401d8362) (w 0x8e1b082d4803f 0x22a012c36107c9 0xd8408c402786c2 0x6000801a8053)) (q (w 0x6a015c361005d 0xd84005400d801a 0x77409c80248017 0x1c20b401b8012) (w 0x160088004804b 0x4c016801d0035 0x1c2c48007002a 0x108c20c82d88023)))) (q (q (q (w 0x13942f6835b0206 0x15400c8133004e 0x8c012800b05fa 0x4c0ee802d0006) (w 0x7540f9800f000a 0x5400b8021000e 0x81c2f640038022 0x7c01384e501a2)) (q (w 0x4cc00881dd005a 0x5400b80130006 0x10b42b682048007 0xac19782a706b2) (w 0xc08980290076 0x77400b800503e6 0x5404a808d0026 0x342574003800e))) (w 0xc00380130002 0x480070b12 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  intro h23 h31 h55 h59 h61 h79 h88 h95 h97 h107 h112 h119 h123 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1632 u24 24) u64 64),Z3738,(R u65 Z24 65)⟩,⟨Z707,(R u111 (R u107 Z2203 107) 111),Z3945,Z707⟩,⟨(R u82 Z1011 82),Z2664,(R Z4055 u109 109),(R u82 Z1011 82)⟩,⟨(R u31 Z1352 31),Z2994,(R u31 Z1352 31),(R u31 Z1352 31)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1795 u97 97) u103 103),Z3823,(R u1 Z213 1)⟩,⟨Z790,(R (R Z2299 u47 47) u61 61),(R Z3976 u79 79),Z790⟩,⟨(R u88 (R u82 Z1103 82) 88),(R (R Z2726 u55 55) u61 61),Z4076,(R u88 (R u82 Z1103 82) 88)⟩,⟨Z1424,Z3111,Z1424,Z1424⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u98 Z1942 98),Z3861,(R (R Z348 u79 79) u103 103)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2456 u47 47) u64 64),Z4014,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u88 Z1217 88),Z2787,Z4142,(R u88 Z1217 88)⟩,⟨Z1490,Z3220,Z1490,Z1490⟩⟩,⟨⟨(R u107 Z554 107),Z2074,Z3903,(R u107 Z554 107)⟩,⟨Z948,(R u98 (R u82 Z2577 82) 98),(R Z4033 u23 23),Z948⟩,⟨Z1277,Z2912,Z1277,Z1277⟩,⟨Z1533,Z3495,Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1655 u95 95) u128 128),Z3759,(R u65 Z29 65)⟩,⟨Z722,(R u111 (R u107 Z2214 107) 111),(R Z3962 u79 79),Z722⟩,⟨Z1053,Z2680,Z4060,Z1053⟩,⟨(R (R Z1389 u95 95) u123 123),Z3001,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1836 98),Z3829,(R u65 Z231 65)⟩,⟨Z794,Z2332,(R Z3980 u79 79),Z794⟩,⟨(R u88 (R u82 Z1115 82) 88),(R Z2749 u119 119),(R Z4109 u103 103),(R u88 (R u82 Z1115 82) 88)⟩,⟨Z1428,(R (R Z3118 u123 123) u128 128),Z1428,Z1428⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1979 u47 47) u55 55),Z3874,(R u65 Z440 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2488,(R Z4019 u23 23),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u88 Z1225 88),Z2799,Z4150,(R u88 Z1225 88)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3225 u125 125) u128 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z598,(R u98 Z2145 98),Z3918,Z598⟩,⟨Z960,Z2594,(R Z4040 u109 109),Z960⟩,⟨(R u82 Z1316 82),Z2947,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1538,Z3553,Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1736 98),Z3763,(R u65 Z125 65)⟩,⟨Z780,Z2240,(R Z3966 u79 79),Z780⟩,⟨Z1063,Z2691,Z4064,Z1063⟩,⟨Z1394,Z3016,Z1394,Z1394⟩⟩,⟨⟨(R u65 Z238 65),Z1874,Z3833,(R u65 Z238 65)⟩,⟨Z815,Z2342,Z3985,Z815⟩,⟨(R (R Z1181 u95 95) u119 119),Z2755,(R Z4126 u109 109),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1433,(R Z3123 u128 128),Z1433,Z1433⟩⟩,⟨⟨(R u65 Z449 65),Z2020,Z3879,(R u65 Z449 65)⟩,⟨(R u82 Z907 82),Z2525,(R (R Z4025 u23 23) u112 112),(R u82 Z907 82)⟩,⟨Z1235,Z2805,Z1235,Z1235⟩,⟨Z1519,Z3335,Z1519,Z1519⟩⟩,⟨⟨Z618,(R u98 Z2154 98),Z3923,Z618⟩,⟨Z964,(R (R Z2641 u119 119) u123 123),Z4045,Z964⟩,⟨(R u82 Z1325 82),(R (R Z2960 u123 123) u125 125),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1542,Z3632,Z1542,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3801,(R u65 Z130 65)⟩,⟨Z784,(R u107 Z2257 107),(R (R Z3972 u79 79) u112 112),Z784⟩,⟨Z1070,Z2699,Z4072,Z1070⟩,⟨Z1413,(R (R Z3092 u59 59) u64 64),Z1413,Z1413⟩⟩,⟨⟨Z309,(R u34 Z1911 34),Z3854,Z309⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2376 u109 109) u112 112),(R Z4000 u112 112),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u88 Z1213 88),Z2776,(R Z4131 u109 109),(R u88 Z1213 88)⟩,⟨Z1446,(R (R Z3198 u61 61) u64 64),Z1446,Z1446⟩⟩,⟨⟨(R Z510 u66 66),Z2031,Z3899,(R Z510 u66 66)⟩,⟨(R u82 Z914 82),(R u34 (R u18 Z2551 18) 34),(R Z4029 u23 23),(R u82 Z914 82)⟩,⟨Z1265,(R (R (R Z2883 u24 24) u55 55) u64 64),Z1265,Z1265⟩,⟨Z1528,Z3488,Z1528,Z1528⟩⟩,⟨⟨Z652,(R u111 (R u107 Z2197 107) 111),Z3935,Z652⟩,⟨(R u82 Z998 82),(R (R Z2646 u119 119) u123 123),Z4049,(R u82 Z998 82)⟩,⟨(R u82 Z1334 82),Z2966,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z3682,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u88 Z1643 88),Z3739,(R u65 Z25 65)⟩,⟨Z710,(R u107 Z2205 107),Z3946,Z710⟩,⟨Z1023,Z2665,(R Z4056 u112 112),Z1023⟩,⟨Z1369,Z2995,Z1369,Z1369⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1827 98),Z3826,(R u65 Z221 65)⟩,⟨Z791,(R (R Z2300 u47 47) u61 61),(R Z3977 u79 79),Z791⟩,⟨(R u82 Z1107 82),Z2733,Z4077,(R u82 Z1107 82)⟩,⟨Z1425,Z3112,Z1425,Z1425⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u98 Z1948 98),Z3866,(R (R Z350 u79 79) u103 103)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2458 u47 47) u64 64),Z4016,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u88 Z1218 88),Z2788,Z4144,(R u88 Z1218 88)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3221,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u107 Z558 107),(R u107 Z2093 107),(R Z3906 u103 103),(R u107 Z558 107)⟩,⟨Z950,(R u98 (R u82 Z2583 82) 98),Z4034,Z950⟩,⟨Z1280,(R (R Z2933 u59 59) u61 61),Z1280,Z1280⟩,⟨Z1534,Z3496,Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u34 (R u1 Z1669 1) 34),Z3760,(R u65 Z31 65)⟩,⟨(R u31 Z727 31),(R (R u107 Z2220 107) u123 123),(R (R Z3963 u23 23) u79 79),(R u31 Z727 31)⟩,⟨Z1057,Z2681,Z4061,Z1057⟩,⟨(R (R Z1390 u95 95) u123 123),Z3003,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1839 98),Z3830,(R u65 Z232 65)⟩,⟨Z795,Z2333,(R Z3981 u23 23),Z795⟩,⟨(R u82 Z1120 82),(R (R Z2750 u119 119) u125 125),(R Z4110 u103 103),(R u82 Z1120 82)⟩,⟨Z1429,(R (R Z3119 u123 123) u128 128),Z1429,Z1429⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1982 u47 47) u55 55),Z3875,(R u65 Z443 65)⟩,⟨(R u82 Z902 82),Z2499,(R Z4020 u23 23),(R u82 Z902 82)⟩,⟨(R u88 Z1226 88),Z2801,Z4152,(R u88 Z1226 88)⟩,⟨Z1500,(R (R Z3226 u125 125) u128 128),Z1500,Z1500⟩⟩,⟨⟨Z604,(R u98 Z2148 98),(R Z3919 u79 79),Z604⟩,⟨Z961,(R (R Z2615 u55 55) u59 59),(R Z4041 u112 112),Z961⟩,⟨(R u82 Z1319 82),Z2948,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1539,Z3602,Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1739 98),Z3774,(R u65 Z126 65)⟩,⟨Z781,Z2242,(R Z3967 u79 79),Z781⟩,⟨Z1064,Z2693,(R Z4067 u103 103),Z1064⟩,⟨Z1407,Z3017,Z1407,Z1407⟩⟩,⟨⟨(R u65 Z239 65),Z1888,Z3837,(R u65 Z239 65)⟩,⟨Z817,Z2345,Z3986,Z817⟩,⟨(R u88 Z1210 88),Z2757,(R Z4127 u109 109),(R u88 Z1210 88)⟩,⟨Z1436,Z3177,Z1436,Z1436⟩⟩,⟨⟨(R u65 Z450 65),Z2021,Z3881,(R u65 Z450 65)⟩,⟨(R u82 Z909 82),(R Z2537 u97 97),(R Z4026 u23 23),(R u82 Z909 82)⟩,⟨Z1256,Z2859,Z1256,Z1256⟩,⟨Z1520,Z3337,Z1520,Z1520⟩⟩,⟨⟨Z622,(R u98 Z2157 98),Z3924,Z622⟩,⟨Z966,(R (R Z2642 u119 119) u123 123),Z4046,Z966⟩,⟨(R u82 Z1329 82),(R (R Z2961 u123 123) u125 125),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z3639,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z1746,Z3806,(R Z190 u66 66)⟩,⟨Z786,Z2269,(R Z3973 u79 79),Z786⟩,⟨Z1072,(R (R Z2721 u55 55) u61 61),Z4073,Z1072⟩,⟨Z1414,(R (R Z3093 u59 59) u64 64),Z1414,Z1414⟩⟩,⟨⟨Z329,(R u98 Z1932 98),Z3858,Z329⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2377 u109 109) u112 112),Z4008,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u88 Z1214 88),Z2781,(R Z4132 u109 109),(R u88 Z1214 88)⟩,⟨Z1447,(R (R Z3199 u61 61) u64 64),Z1447,Z1447⟩⟩,⟨⟨Z541,(R (R Z2059 u103 103) u112 112),(R Z3900 u23 23),Z541⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R u18 Z2557 18) 34),(R Z4030 u23 23),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1268,(R (R (R Z2884 u24 24) u55 55) u64 64),Z1268,Z1268⟩,⟨Z1529,Z3489,Z1529,Z1529⟩⟩,⟨⟨(R (R Z666 u79 79) u109 109),(R u107 Z2198 107),(R Z3940 u79 79),(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z1000 82),Z2647,Z4050,(R u82 Z1000 82)⟩,⟨Z1337,Z2977,Z1337,Z1337⟩,⟨(R u63 (R u31 Z1569 31) 63),Z3683,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u88 Z1646 88),Z3756,(R u65 Z26 65)⟩,⟨Z713,(R u111 (R u107 Z2207 107) 111),Z3954,Z713⟩,⟨(R Z1044 u23 23),Z2678,Z4058,(R Z1044 u23 23)⟩,⟨Z1370,Z2997,Z1370,Z1370⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1828 98),Z3827,(R u65 Z226 65)⟩,⟨Z792,(R (R Z2302 u47 47) u61 61),(R Z3978 u79 79),Z792⟩,⟨(R u82 Z1109 82),(R (R Z2747 u119 119) u125 125),Z4078,(R u82 Z1109 82)⟩,⟨Z1426,Z3113,Z1426,Z1426⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u98 Z1950 98),Z3868,(R (R Z351 u79 79) u103 103)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2459 u47 47) u64 64),(R Z4017 u23 23),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u88 Z1222 88),Z2789,Z4146,(R u88 Z1222 88)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3222,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z592,(R u107 Z2106 107),Z3911,Z592⟩,⟨Z951,(R u98 (R u82 Z2586 82) 98),Z4035,Z951⟩,⟨Z1285,(R (R Z2934 u59 59) u61 61),Z1285,Z1285⟩,⟨Z1535,Z3500,Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u34 (R Z1729 u2 2) 34),Z3761,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z777,Z2223,(R Z3964 u79 79),Z777⟩,⟨Z1058,Z2682,Z4062,Z1058⟩,⟨(R (R Z1392 u95 95) u123 123),Z3004,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z233 65),Z1852,Z3831,(R u65 Z233 65)⟩,⟨Z796,Z2339,(R Z3982 u23 23),Z796⟩,⟨(R u88 Z1156 88),(R (R Z2752 u119 119) u125 125),(R Z4113 u103 103),(R u88 Z1156 88)⟩,⟨Z1430,(R (R Z3120 u123 123) u128 128),Z1430,Z1430⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1983 u47 47) u55 55),Z3877,(R u65 Z446 65)⟩,⟨(R u82 Z903 82),Z2511,(R (R Z4022 u23 23) u103 103),(R u82 Z903 82)⟩,⟨(R u88 Z1228 88),Z2802,Z4158,(R u88 Z1228 88)⟩,⟨Z1510,(R (R Z3227 u125 125) u128 128),Z1510,Z1510⟩⟩,⟨⟨Z614,(R u98 Z2151 98),Z3921,Z614⟩,⟨Z962,(R (R Z2616 u55 55) u59 59),Z4043,Z962⟩,⟨(R u82 Z1322 82),Z2958,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z1540,Z3613,Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1740 98),Z3784,(R u65 Z127 65)⟩,⟨Z782,(R u107 Z2252 107),(R (R Z3969 u79 79) u103 103),Z782⟩,⟨Z1065,Z2696,(R Z4069 u109 109),Z1065⟩,⟨Z1410,Z3071,Z1410,Z1410⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3839,(R Z296 u66 66)⟩,⟨Z820,Z2374,Z3988,Z820⟩,⟨(R u88 Z1211 88),Z2767,(R Z4128 u109 109),(R u88 Z1211 88)⟩,⟨Z1437,Z3194,Z1437,Z1437⟩⟩,⟨⟨(R u65 Z452 65),Z2025,Z3896,(R u65 Z452 65)⟩,⟨(R u82 Z910 82),(R Z2538 u97 97),(R Z4027 u23 23),(R u82 Z910 82)⟩,⟨Z1262,(R (R Z2880 u55 55) u64 64),Z1262,Z1262⟩,⟨Z1521,Z3339,Z1521,Z1521⟩⟩,⟨⟨Z634,(R u98 Z2158 98),Z3925,Z634⟩,⟨(R u18 Z985 18),(R Z2644 u123 123),Z4047,(R u18 Z985 18)⟩,⟨(R u82 Z1331 82),(R (R Z2964 u123 123) u125 125),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z3661,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩⟩⟩,⟨⟨⟨Z194,(R u107 Z1780 107),Z3808,Z194⟩,⟨Z787,(R Z2275 u112 112),(R Z3974 u79 79),Z787⟩,⟨Z1074,(R (R Z2722 u55 55) u61 61),Z4074,Z1074⟩,⟨Z1421,(R (R Z3094 u59 59) u64 64),Z1421,Z1421⟩⟩,⟨⟨Z332,(R u98 Z1936 98),Z3859,Z332⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2378 u109 109) u112 112),Z4010,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u88 Z1215 88),Z2782,(R Z4134 u112 112),(R u88 Z1215 88)⟩,⟨Z1478,(R (R Z3200 u61 61) u64 64),Z1478,Z1478⟩⟩,⟨⟨Z546,Z2064,Z3901,Z546⟩,⟨Z917,(R u34 (R u18 Z2560 18) 34),(R Z4031 u23 23),Z917⟩,⟨Z1273,(R u88 Z2898 88),Z1273,Z1273⟩,⟨Z1530,Z3491,Z1530,Z1530⟩⟩,⟨⟨Z671,(R u107 Z2200 107),(R Z3943 u23 23),Z671⟩,⟨(R u88 (R u82 Z1007 82) 88),Z2652,Z4051,(R u88 (R u82 Z1007 82) 88)⟩,⟨Z1341,Z2978,Z1341,Z1341⟩,⟨(R u63 (R u31 Z1572 31) 63),Z3733,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u88 Z1649 88),Z3758,(R u65 Z28 65)⟩,⟨Z721,(R u111 (R u107 Z2209 107) 111),(R Z3961 u79 79),Z721⟩,⟨Z1051,Z2679,Z4059,Z1051⟩,⟨Z1381,Z2998,Z1381,Z1381⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1829 98),Z3828,(R u65 Z227 65)⟩,⟨Z793,Z2329,(R Z3979 u79 79),Z793⟩,⟨(R u88 (R u82 Z1113 82) 88),(R (R Z2748 u119 119) u125 125),(R (R Z4104 u103 103) u109 109),(R u88 (R u82 Z1113 82) 88)⟩,⟨Z1427,Z3117,Z1427,Z1427⟩⟩,⟨⟨(R u65 Z434 65),Z1959,Z3873,(R u65 Z434 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2460 u47 47) u64 64),(R Z4018 u23 23),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u88 Z1223 88),Z2793,Z4148,(R u88 Z1223 88)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3224 u125 125) u128 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z596,(R (R Z2115 u97 97) u109 109),Z3914,Z596⟩,⟨Z952,(R u98 (R u82 Z2587 82) 98),(R Z4038 u103 103),Z952⟩,⟨Z1288,Z2946,Z1288,Z1288⟩,⟨Z1536,Z3525,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u98 Z1735 98),Z3762,(R u1 Z104 1)⟩,⟨Z778,Z2235,(R Z3965 u79 79),Z778⟩,⟨Z1059,Z2690,Z4063,Z1059⟩,⟨(R (R Z1393 u95 95) u123 123),Z3015,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z237 65),Z1866,Z3832,(R u65 Z237 65)⟩,⟨Z797,Z2341,Z3984,Z797⟩,⟨(R u88 Z1158 88),Z2753,(R (R Z4124 u109 109) u112 112),(R u88 Z1158 88)⟩,⟨Z1432,(R (R Z3122 u123 123) u128 128),Z1432,Z1432⟩⟩,⟨⟨(R u65 Z447 65),Z2019,Z3878,(R u65 Z447 65)⟩,⟨(R u82 Z906 82),Z2512,(R (R Z4024 u23 23) u109 109),(R u82 Z906 82)⟩,⟨(R u88 Z1231 88),Z2804,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1515,Z3328,Z1515,Z1515⟩⟩,⟨⟨Z615,(R u98 Z2152 98),(R Z3922 u23 23),Z615⟩,⟨Z963,Z2636,Z4044,Z963⟩,⟨(R u82 Z1323 82),(R (R Z2959 u123 123) u125 125),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1541,Z3619,Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1742 98),Z3789,(R u65 Z128 65)⟩,⟨Z783,(R u107 Z2253 107),(R (R Z3971 u79 79) u109 109),Z783⟩,⟨Z1069,Z2697,(R Z4070 u112 112),Z1069⟩,⟨Z1412,Z3085,Z1412,Z1412⟩⟩,⟨⟨Z300,Z1905,Z3840,Z300⟩,⟨(R (R Z825 u79 79) u112 112),Z2375,(R Z3998 u109 109),(R (R Z825 u79 79) u112 112)⟩,⟨(R u88 Z1212 88),Z2768,(R Z4129 u109 109),(R u88 Z1212 88)⟩,⟨Z1438,Z3195,Z1438,Z1438⟩⟩,⟨⟨(R Z509 u66 66),Z2028,(R Z3897 u79 79),(R Z509 u66 66)⟩,⟨(R u82 Z912 82),(R Z2539 u97 97),(R Z4028 u23 23),(R u82 Z912 82)⟩,⟨Z1264,(R (R (R Z2881 u24 24) u55 55) u64 64),Z1264,Z1264⟩,⟨Z1527,Z3341,Z1527,Z1527⟩⟩,⟨⟨Z650,(R u98 Z2160 98),Z3933,Z650⟩,⟨(R u88 (R u82 Z997 82) 88),(R (R Z2645 u119 119) u123 123),Z4048,(R u88 (R u82 Z997 82) 88)⟩,⟨(R u82 Z1332 82),Z2965,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u63 (R u31 Z1563 31) 63),Z3680,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u107 Z1792 107),Z3813,(R u1 Z211 1)⟩,⟨Z789,(R (R Z2297 u47 47) u61 61),(R Z3975 u79 79),Z789⟩,⟨(R u18 Z1081 18),(R (R Z2724 u55 55) u61 61),Z4075,(R u18 Z1081 18)⟩,⟨Z1423,(R (R Z3096 u59 59) u64 64),Z1423,Z1423⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1937 98),Z3860,(R Z347 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2379 u109 109) u112 112),Z4012,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u88 Z1216 88),Z2783,(R Z4136 u112 112),(R u88 Z1216 88)⟩,⟨Z1479,(R (R Z3201 u61 61) u64 64),Z1479,Z1479⟩⟩,⟨⟨(R u107 Z548 107),Z2070,Z3902,(R u107 Z548 107)⟩,⟨(R Z938 u23 23),(R u34 (R u18 Z2561 18) 34),(R Z4032 u23 23),(R Z938 u23 23)⟩,⟨Z1274,(R (R Z2906 u119 119) u128 128),Z1274,Z1274⟩,⟨Z1532,Z3493,Z1532,Z1532⟩⟩,⟨⟨Z701,(R u111 (R u107 Z2201 107) 111),Z3944,Z701⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2653,(R Z4053 u103 103),(R u88 (R u82 Z1009 82) 88)⟩,⟨(R u31 Z1342 31),Z2992,(R u31 Z1342 31),(R u31 Z1342 31)⟩,⟨Z1606,Z3735,Z1606,Z1606⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
