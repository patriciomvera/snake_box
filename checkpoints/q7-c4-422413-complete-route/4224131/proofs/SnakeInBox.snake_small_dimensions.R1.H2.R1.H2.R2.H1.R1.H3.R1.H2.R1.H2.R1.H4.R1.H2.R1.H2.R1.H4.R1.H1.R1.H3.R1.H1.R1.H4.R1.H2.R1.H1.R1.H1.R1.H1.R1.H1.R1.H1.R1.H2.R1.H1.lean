import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2569703 : Store4 := (node (node (node (node (node (lf 90119) (lf 10994736881380184383498) (lf 6241755211) (lf 68727329235005)) (node (lf 3154255887) (lf 97318524526737) (lf 9003002018649834406036) (lf 3326247)) (node (lf 3691175943) (lf 12282282134) (lf 139103053717661) (lf 3457383)) (node (lf 1812127759) (lf 139100905971869) (lf 1071986469458493610) (lf 133051376877596))) (node (node (lf 10134610055) (lf 3288703019) (lf 8707854109071898132620) (lf 1949918)) (node (lf 10035389073414974177288) (lf 63225878470707) (lf 1777753) (lf 3473719)) (node (lf 10330573028832560988180) (lf 94300641436780481642561560) (lf 56631493189671) (lf 3277173)) (node (lf 12081004712) (lf 12953452704) (lf 16040911023) (lf 105565599039546))) (node (node (lf 1812062219) (lf 15906218125) (lf 14027391120) (lf 3482023)) (node (lf 1543675923) (lf 1089973376620331187) (lf 136903762043033) (lf 3506497)) (node (lf 1269787) (lf 103366643826842) (lf 1044962122311188646) (lf 3441023)) (node (lf 100617059360903) (lf 117661167575174) (lf 66528306159701) (lf 1753174))) (node (node (lf 9887797121271134789642) (lf 792729753094504590) (lf 6241820755) (lf 3490077)) (node (lf 7748434236364146507923) (lf 16443154581) (lf 122060556353690) (lf 3277139)) (node (lf 10478164998020038606868) (lf 68723839311917) (lf 1925227) (lf 100065759117336)) (node (lf 11879653543) (lf 14027399305) (lf 1135041812513849524) (lf 136355683172466)))) (node (node (node (lf 1204363) (lf 102815948431499) (lf 7315529805) (lf 14020102025498287898684)) (node (lf 122891) (lf 106114751766673) (lf 1540279456911474758) (lf 3408175)) (node (lf 84023517546404981246148614) (lf 66524279136309) (lf 193522637176920) (lf 3309929)) (node (lf 157231907782670) (lf 9298010295745849426076) (lf 68726792478797) (lf 102266258800686))) (node (node (lf 13355901063) (lf 3288702989) (lf 183623811153990) (lf 1056889)) (node (lf 88520417992841) (lf 11289920815357093109778) (lf 5973401625) (lf 3211577)) (node (lf 119307280507029) (lf 33539064422427) (lf 1612345298024710182) (lf 3375481)) (node (lf 56628540153895) (lf 1745101) (lf 1666395641519816754) (lf 1523770))) (node (node (lf 5033385995) (lf 26941189316623) (lf 1522263958689046546) (lf 3211529)) (node (lf 5570224147) (lf 3825639475) (lf 1117012018828214424) (lf 3195205)) (node (lf 3959644179) (lf 35738222026805) (lf 66527500755017) (lf 83572547584016)) (node (lf 819750800968704134) (lf 5436416071) (lf 13724918087124272185396) (lf 128658296356966))) (node (node (lf 95118293049483) (lf 1071952929991475342) (lf 7852499029) (lf 3473695)) (node (lf 954862087250813074) (lf 31339772796951) (lf 1810525) (lf 3490135)) (node (lf 103914386186389) (lf 106115557187741) (lf 1630361895557480490) (lf 128653061865496)) (node (lf 15637815465) (lf 8560262142083443769480) (lf 13872528070710125199448) (lf 15637815465)))) (node (node (node (lf 2617319431) (lf 129205167055019) (lf 14027432139) (lf 139104597410012)) (node (lf 3154239495) (lf 864788446912544912) (lf 119311441748119) (lf 3522863)) (node (lf 118207768879239) (lf 66524279136297) (lf 63229100089443) (lf 3195245)) (node (lf 106113677861009) (lf 1441222253865304120) (lf 139104127639757) (lf 105565330604086))) (node (node (lf 92919001391241) (lf 12684992683) (lf 1712209) (lf 3187075)) (node (lf 114910844559497) (lf 102816485367955) (lf 8120901705) (lf 3440955)) (node (lf 119307817394325) (lf 1414163272302936090) (lf 131407277777095) (lf 3219847)) (node (lf 56628540137479) (lf 6912811079) (lf 134706483585203) (lf 117660629778496))) (node (node (lf 13624254603) (lf 1360113478899384334) (lf 16309199059) (lf 3522833)) (node (lf 12013707411) (lf 7852204085) (lf 14832787659) (lf 3211591)) (node (lf 102814874558603) (lf 33539064504349) (lf 136904835915977) (lf 105562780467216)) (node (lf 3288670247) (lf 5973352521) (lf 136905641320629) (lf 138553901154406))) (node (node (lf 112711552868493) (lf 35737416622121) (lf 16443416787) (lf 3195173)) (node (lf 30238247673875) (lf 1396146674501828630) (lf 6241755165) (lf 3375457)) (node (lf 103914386137229) (lf 103916399599773) (lf 130307900334283) (lf 138548666662936)) (node (lf 32438747504683) (lf 1486246156249423882) (lf 136905641238745) (lf 32438747504683)))) (node (node (node (lf 9597689991) (lf 1053944579064430763) (lf 14832771277) (lf 1139544861982818492)) (node (lf 79174434898054) (lf 32439284441139) (lf 999917878962176198) (lf 3277107)) (node (lf 819738705199775878) (lf 35737953443865) (lf 15705358563) (lf 3285391)) (node (lf 160532187676712) (lf 106115489988768) (lf 130307833036972) (lf 1490998))) (node (node (lf 900812294652502150) (lf 11879686285) (lf 5436448785) (lf 3293443)) (node (lf 7674638256168252850316) (lf 133603213631667) (lf 136903762043093) (lf 3350935)) (node (lf 972865490711134356) (lf 103916399583387) (lf 131407143526567) (lf 3539325)) (node (lf 96218610196615) (lf 127008023060679) (lf 134156727763122) (lf 136352327729216))) (node (node (lf 11476885643) (lf 131403519221931) (lf 16309182611) (lf 3522841)) (node (lf 14161207443) (lf 12148170901) (lf 14967005339) (lf 3457359)) (node (lf 12550627467) (lf 68723570860061) (lf 136355080093896) (lf 1179664)) (node (lf 3825606697) (lf 15638012103) (lf 139104933028021) (lf 138554169589866))) (node (node (lf 1171471) (lf 35737416572945) (lf 14564368533) (lf 3326245)) (node (lf 47832447000599) (lf 100617260679318) (lf 14832803997) (lf 3514795)) (node (lf 8117414157133615939732) (lf 139101174472885) (lf 131407411765419) (lf 117658213859356)) (node (lf 58827831894059) (lf 15772246155) (lf 136905574121688) (lf 58827831894059))))) (node (node (node (node (lf 141838208024582) (lf 102816082665643) (lf 7315497035) (lf 14020102025498824900700)) (node (lf 139279) (lf 106114751783081) (lf 1761367) (lf 3244331)) (node (lf 5838659591) (lf 100617260679318) (lf 139103053652125) (lf 3539303)) (node (lf 19193348118) (lf 139100905906333) (lf 1062978719843958954) (lf 136349911810076))) (node (node (lf 11208351879) (lf 4094009387) (lf 5436432399) (lf 8658067577)) (node (lf 10035389090457605750796) (lf 63225610002451) (lf 5973401685) (lf 3506487)) (node (lf 10330573028832560988168) (lf 1531963) (lf 1612345848116297798) (lf 3309941)) (node (lf 1368103) (lf 178126521466952) (lf 131407344877742) (lf 117660227125306))) (node (node (lf 2885804043) (lf 8707709976289488486540) (lf 1728595) (lf 3514795)) (node (lf 1812111379) (lf 1089971177462849682) (lf 136903762026649) (lf 3522881)) (node (lf 1946378259) (lf 103366643761306) (lf 1071984270166769830) (lf 3473791)) (node (lf 127005875364007) (lf 126457260597382) (lf 66528306159669) (lf 133055269191766))) (node (node (lf 86321394720907) (lf 1071953480082866342) (lf 7852433491) (lf 3359007)) (node (lf 86321931657363) (lf 1098981675319574676) (lf 122060556288154) (lf 3342675)) (node (lf 10478164998020038606860) (lf 68723839311901) (lf 1630362445917470794) (lf 102264782405656)) (node (lf 11342766217) (lf 15638143177) (lf 1135043461982617780) (lf 138554706460786)))) (node (node (node (lf 9799024774) (lf 129205167038635) (lf 5436448781) (lf 139104664527069)) (node (lf 3154239499) (lf 106114751733905) (lf 1540279456911474710) (lf 3440943)) (node (lf 100615582834835) (lf 35737953558569) (lf 193522637176912) (lf 3342697)) (node (lf 88521223381137) (lf 9298023808193998979228) (lf 68726792478765) (lf 1425454))) (node (node (lf 13356032135) (lf 7315267629) (lf 183623811153934) (lf 8658034753)) (node (lf 97316510998665) (lf 102816619602099) (lf 66526426882073) (lf 3309881)) (node (lf 88520954929289) (lf 32439015923739) (lf 131407277777123) (lf 3424633)) (node (lf 30239724199943) (lf 14228750536) (lf 1666395641519685682) (lf 133053390143546))) (node (node (lf 5033517067) (lf 11142049619144025096206) (lf 1522279351851835410) (lf 3244301)) (node (lf 3422773267) (lf 4094074931) (lf 14967087315) (lf 3227973)) (node (lf 3959644171) (lf 35738222026797) (lf 66527500754985) (lf 85771570872336)) (node (lf 1035923583082487942) (lf 5973286983) (lf 13724936103172250435636) (lf 1884262))) (node (node (lf 112710479093899) (lf 1450033) (lf 7852433429) (lf 3490079)) (node (lf 954862087519248530) (lf 31339772698647) (lf 8389369941) (lf 3211609)) (node (lf 121506840682645) (lf 139101174472891) (lf 131407546245347) (lf 1245208)) (node (lf 15637749897) (lf 1663051) (lf 13872528070710125199416) (lf 15637749897)))) (node (node (node (lf 1543626759) (lf 129204361715851) (lf 14832738507) (lf 139104597409980)) (node (lf 385039) (lf 864788446912512144) (lf 122610110881943) (lf 3178801)) (node (lf 118209782161559) (lf 66524279136281) (lf 194620672491619) (lf 3244397)) (node (lf 88521156264080) (lf 1441222253865304112) (lf 139104127639725) (lf 117659958689846))) (node (node (lf 110511187435657) (lf 11611234445) (lf 663629) (lf 3195139)) (node (lf 6493974569610265067656) (lf 133603213615283) (lf 5973286937) (lf 3473723)) (node (lf 119307280490633) (lf 1414162721943142426) (lf 131407277777063) (lf 3375485)) (node (lf 10847144907794660253702) (lf 6912925767) (lf 133605898215603) (lf 126456722931776))) (node (node (lf 10403045515) (lf 1360112928808026126) (lf 16309215443) (lf 3211543)) (node (lf 14161191059) (lf 4094074901) (lf 14832787611) (lf 3244363)) (node (lf 10537361547) (lf 68723570860085) (lf 136904835915945) (lf 117657408552976)) (node (lf 3825541159) (lf 7047159881) (lf 139104664576213) (lf 1917034))) (node (node (lf 918820095555379338) (lf 26941189333009) (lf 14295916693) (lf 3227941)) (node (lf 1677910023) (lf 1396146674501730326) (lf 8389369885) (lf 3408225)) (node (lf 121508719730837) (lf 139100906021037) (lf 130307900334251) (lf 100066027552796)) (node (lf 58827026571307) (lf 15772262603) (lf 136905574121688) (lf 58827026571307)))) (node (node (node (lf 10134560903) (lf 1053937981860438154) (lf 15906611405) (lf 1139544861982818492)) (node (lf 95667176464522) (lf 63225610018867) (lf 999917878962176150) (lf 3359031)) (node (lf 963853893275631750) (lf 66524816023593) (lf 16242229475) (lf 3482023)) (node (lf 1417385) (lf 12953551024) (lf 138554371571884) (lf 133053121708086))) (node (node (lf 1138699) (lf 15906250925) (lf 5436416017) (lf 3326211)) (node (lf 7674638256168252850312) (lf 133602945163411) (lf 119311441764505) (lf 3375425)) (node (lf 972861642219094152) (lf 102816351084699) (lf 131407143297191) (lf 3359103)) (node (lf 127005338443943) (lf 118210990497927) (lf 133605831098546) (lf 138551351017536))) (node (node (lf 13624369291) (lf 131403519221927) (lf 1089988771796639890) (lf 3244315)) (node (lf 12013756563) (lf 16443154611) (lf 14966939803) (lf 3490127)) (node (lf 837755303000948874) (lf 35738221977629) (lf 136355080093864) (lf 136349106503696)) (node (lf 3288670217) (lf 13490512009) (lf 136905641074869) (lf 1982578))) (node (node (lf 1140973579) (lf 11215841098488869093392) (lf 16443482325) (lf 3162407)) (node (lf 3691175955) (lf 12282380454) (lf 16980353229) (lf 3539297)) (node (lf 8117414157133615939724) (lf 106115557073053) (lf 129207851638955) (lf 126454307012636)) (node (lf 58827026554891) (lf 128656552321162) (lf 16712007896) (lf 58827026554891))))) (node (node (node (node (lf 1138823) (lf 96218878664843) (lf 5167996941) (lf 14020102025498824900668)) (node (lf 3154255887) (lf 97318524493969) (lf 48934106488855) (lf 3309867)) (node (lf 5838921751) (lf 35737953558581) (lf 1135028616360984732) (lf 3178857)) (node (lf 19193348110) (lf 7084401006900703232156) (lf 1071985919098699946) (lf 138548935098396))) (node (node (lf 13355835527) (lf 3020251149) (lf 5436399631) (lf 1056893)) (node (lf 10035389090457605750792) (lf 63225878437907) (lf 5973401673) (lf 3522871)) (node (lf 88520954929301) (lf 33539064487979) (lf 1612345848116297766) (lf 3342709)) (node (lf 30239724216359) (lf 1679561) (lf 1990771) (lf 126456320278586))) (node (node (lf 5033287691) (lf 1433647) (lf 63227757764691) (lf 3547567)) (node (lf 1812127763) (lf 1089973376486105234) (lf 136903761928345) (lf 3547567)) (node (lf 1946378251) (lf 102816283967642) (lf 1071983720075411622) (lf 3506559)) (node (lf 127005338427527) (lf 126458200121478) (lf 68727329415221) (lf 136353804124246))) (node (node (lf 95117487743115) (lf 1071953480082866318) (lf 6241853525) (lf 3408159)) (node (lf 99516339658901) (lf 1499191) (lf 120960373571738) (lf 3359063)) (node (lf 103914654638235) (lf 106115557187765) (lf 1630362445917470762) (lf 105563317338136)) (node (lf 15637749927) (lf 14564270217) (lf 2039929) (lf 138555109113976)))) (node (node (node (lf 1105927) (lf 129204227498123) (lf 6241755149) (lf 139104664527037)) (node (lf 3154239495) (lf 864788446912544936) (lf 1540279456911376406) (lf 3457327)) (node (lf 118207768879251) (lf 35737953558553) (lf 193522637144144) (lf 3391851)) (node (lf 106113677893785) (lf 1581121) (lf 1639370194860736556) (lf 136351119769646))) (node (node (lf 9740205152083657170950) (lf 7315365933) (lf 183623811121166) (lf 1056833)) (node (lf 97317584773261) (lf 100617462112403) (lf 8120901717) (lf 3359035)) (node (lf 119307817394327) (lf 1414163272303001642) (lf 128108608643271) (lf 3449251)) (node (lf 56628540203047) (lf 1630279) (lf 1666395090623021106) (lf 136351925076026))) (node (node (lf 10403029131) (lf 1360113478899417126) (lf 14430150867) (lf 3457297)) (node (lf 5570256915) (lf 4094107701) (lf 14967087307) (lf 3293509)) (node (lf 10404224881745549475850) (lf 35738222026781) (lf 1621353597059530792) (lf 100065222246416)) (node (lf 1035927981128999046) (lf 7047028807) (lf 139104933028083) (lf 133056342933606))) (node (node (lf 95118293082253) (lf 35737416622125) (lf 14564368595) (lf 3522847)) (node (lf 1237015) (lf 30239992635415) (lf 6241820701) (lf 3244381)) (node (lf 121506840682637) (lf 103916399665309) (lf 131407546245323) (lf 133051108442136)) (node (lf 1044931881915957384) (lf 7181279307) (lf 13872528070710125068344) (lf 1044931881915957384)))) (node (node (node (lf 2617368583) (lf 129205167022219) (lf 15906480331) (lf 139104597278908)) (node (lf 96216999387275) (lf 864788446778294416) (lf 119311441649815) (lf 3211569)) (node (lf 118209782145171) (lf 35737953542169) (lf 194621209395299) (lf 3309933)) (node (lf 105563922071704) (lf 1441222253865271344) (lf 139104127393965) (lf 126456051843126))) (node (node (lf 110512261177481) (lf 15906218155) (lf 663625) (lf 3227907)) (node (lf 7674566190327676371080) (lf 133602810945683) (lf 8120901657) (lf 3506491)) (node (lf 119307817394313) (lf 103916399648939) (lf 128108608413863) (lf 3391869)) (node (lf 10847144912192706764806) (lf 5839052807) (lf 134156727894226) (lf 128655746220096))) (node (node (lf 11476787339) (lf 97318524510375) (lf 14430134419) (lf 3424537)) (node (lf 10403111059) (lf 7852236853) (lf 14832722075) (lf 3342667)) (node (lf 12550643867) (lf 33539064438813) (lf 128108608430249) (lf 126453501706256)) (node (lf 2751782921) (lf 14027399367) (lf 139104664576181) (lf 133056611369066))) (node (node (lf 918828891648401546) (lf 35737416622097) (lf 14832836821) (lf 3260709)) (node (lf 3691192343) (lf 1396146124410372118) (lf 12839492372788570325020) (lf 3440993)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 130307900137643) (lf 102265050841116)) (node (lf 58827831877675) (lf 13758980235) (lf 16712106216) (lf 58827831877675)))) (node (node (node (lf 11208302727) (lf 1053944578930204810) (lf 14832738445) (lf 3129472)) (node (lf 95667176464518) (lf 63225878454323) (lf 999917878962077846) (lf 3408183)) (node (lf 963870385950048390) (lf 66524816023577) (lf 16242262243) (lf 3391859)) (node (lf 1482921) (lf 12953551008) (lf 16040943847) (lf 136351656640566))) (node (node (lf 1006739467) (lf 12684992653) (lf 14027423944) (lf 3350935)) (node (lf 7674638256168252833928) (lf 133603213598867) (lf 136903762043081) (lf 3440961)) (node (lf 972865490711134344) (lf 846779546229620890) (lf 1071984270166999238) (lf 3383707)) (node (lf 100616656707719) (lf 127007083520135) (lf 2007157) (lf 126458199326806))) (node (node (lf 13624500363) (lf 96218744414351) (lf 1744981) (lf 3293467)) (node (lf 14161240211) (lf 12685058197) (lf 122060556353738) (lf 3539279)) (node (lf 1286173) (lf 68723839311925) (lf 128108541313192) (lf 138548129792016)) (node (lf 7046832169) (lf 14564335817) (lf 1135043461982863540) (lf 2031736))) (node (node (lf 25839664226315) (lf 11215908654132547092496) (lf 14832803989) (lf 3211559)) (node (lf 5838659603) (lf 12282380438) (lf 14832738461) (lf 3342691)) (node (lf 8117414155484147122316) (lf 139101174472877) (lf 1071986469458690250) (lf 128653330300956)) (node (lf 58827831861259) (lf 1679437) (lf 136905574121688) (lf 58827831861259))))) (node (node (node (node (lf 1204359) (lf 129204361732267) (lf 6241787981) (lf 14020102025498824769596)) (node (lf 3154239499) (lf 106114751783057) (lf 47834326425623) (lf 3359023)) (node (lf 47832446984199) (lf 31339772813337) (lf 1827031) (lf 3211625)) (node (lf 19193315342) (lf 9298023808194401697964) (lf 1941613) (lf 100067235512366))) (node (node (lf 11208417415) (lf 4094042157) (lf 5033746447) (lf 8658067521)) (node (lf 88520417992845) (lf 11289920813158069854226) (lf 8120901719) (lf 3178809)) (node (lf 84122774184073) (lf 33539064487963) (lf 1612345848116068390) (lf 3252619)) (node (lf 56628003282983) (lf 1745097) (lf 1666395641519816786) (lf 128655343566906))) (node (node (lf 2885902347) (lf 26941189349391) (lf 63227757748243) (lf 3383707)) (node (lf 3422740499) (lf 1482805) (lf 977398781112287384) (lf 3178821)) (node (lf 3959660571) (lf 1548349) (lf 1908841) (lf 3539327)) (node (lf 127005875298439) (lf 1646665) (lf 68727597867061) (lf 138552827412566))) (node (node (lf 112709673787531) (lf 1071953480082833550) (lf 5973385237) (lf 3440927)) (node (lf 117108525703317) (lf 31339772796967) (lf 122059885199514) (lf 3424599)) (node (lf 121506840682651) (lf 106115557187757) (lf 1630362445917274154) (lf 117657945423896)) (node (lf 11879653513) (lf 15638012041) (lf 66528305946681) (lf 11879653513)))) (node (node (node (lf 1006706695) (lf 102816082649227) (lf 7315496973) (lf 139104664395965)) (node (lf 122887) (lf 797232803100295312) (lf 1540278906820018198) (lf 3506479)) (node (lf 100615582834823) (lf 66524816023607) (lf 1859683) (lf 3457387)) (node (lf 106113677893777) (lf 35738222010417) (lf 1639378441399271468) (lf 102266795671606))) (node (node (lf 84122371432583) (lf 11879686315) (lf 183623408467982) (lf 3162371)) (node (lf 114910844559501) (lf 133602945179827) (lf 5973385241) (lf 3391803)) (node (lf 119307280507017) (lf 1414163272303001626) (lf 128108608643239) (lf 3187075)) (node (lf 56628003266567) (lf 5839069255) (lf 134706483716275) (lf 138550948364346))) (node (node (lf 11476770955) (lf 1360113478899417102) (lf 133605092925651) (lf 3490065)) (node (lf 10134659219) (lf 3825639445) (lf 14967087259) (lf 3342661)) (node (lf 10537361555) (lf 68723839311931) (lf 1621361843598065704) (lf 102264245534736)) (node (lf 1384489) (lf 4899528713) (lf 136905641320661) (lf 136354877866086))) (node (node (lf 112710479126669) (lf 26941189365777) (lf 14832804051) (lf 3178789)) (node (lf 1677910035) (lf 1396146674501828646) (lf 8389369933) (lf 3318163)) (node (lf 121508719763613) (lf 139100906021045) (lf 131407546245291) (lf 136349643374616)) (node (lf 1400875) (lf 7181262859) (lf 13872528070709319761976) (lf 1400875)))) (node (node (node (lf 2617434119) (lf 837765199746654346) (lf 13758980237) (lf 139104060407996)) (node (lf 96216999387271) (lf 1466419) (lf 118211661586583) (lf 3162419)) (node (lf 118209782145159) (lf 66524816023605) (lf 133606435250403) (lf 3342701)) (node (lf 105563922071696) (lf 106115557105825) (lf 138554371817644) (lf 128655075131446))) (node (node (lf 900812294115631238) (lf 12685025453) (lf 663569) (lf 3260675)) (node (lf 7674638247921714299016) (lf 102816619585683) (lf 103972048106303450790821912) (lf 3522875)) (node (lf 720660063086346376) (lf 103916399648923) (lf 131407143526599) (lf 3416479)) (node (lf 100617059377319) (lf 12027736550504451858438) (lf 134156727894194) (lf 1572928))) (node (node (lf 13624270987) (lf 97318524510351) (lf 133605092909203) (lf 3490073)) (node (lf 12013723795) (lf 12685058227) (lf 14967005387) (lf 3359055)) (node (lf 12550627475) (lf 68723570860077) (lf 136904835670185) (lf 128652524994576)) (node (lf 7046766631) (lf 14564270279) (lf 139104933028053) (lf 136355146301546))) (node (node (lf 918828892453707914) (lf 35737416605713) (lf 16443449557) (lf 3309861)) (node (lf 5838675991) (lf 100617327796375) (lf 16980353237) (lf 3490145)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 131407411962027) (lf 105563585773596)) (node (lf 32438747488267) (lf 129206375243915) (lf 16712106200) (lf 32438747488267)))) (node (node (node (lf 13355786375) (lf 1417261) (lf 15906480269) (lf 1958111)) (node (lf 95667109314694) (lf 32439284424723) (lf 999917328870719638) (lf 3424567)) (node (lf 1253401) (lf 94300641405253634983526424) (lf 1892455) (lf 3424627)) (node (lf 1482925) (lf 106115489988768) (lf 16040943791) (lf 138550679928886))) (node (node (lf 5033271307) (lf 15906349229) (lf 14027423888) (lf 3449251)) (node (lf 1204243) (lf 837769598330101906) (lf 119311441666201) (lf 3473729)) (node (lf 972865490711117960) (lf 103366643826858) (lf 1071984270166999206) (lf 3408255)) (node (lf 127005875314855) (lf 127008023044231) (lf 68727597867123) (lf 128657222615126))) (node (node (lf 7453250302387237781643) (lf 131403384971431) (lf 5973385299) (lf 3391773)) (node (lf 14161436819) (lf 16443220149) (lf 999920077649821850) (lf 3162451)) (node (lf 51131384569877) (lf 35738221912093) (lf 136355079848104) (lf 85772107743256)) (node (lf 7046897705) (lf 15638077641) (lf 1117027414004367540) (lf 2064508))) (node (node (lf 1140973575) (lf 106114751783085) (lf 16443416725) (lf 3309863)) (node (lf 47832446984211) (lf 100617260679318) (lf 16980353181) (lf 3424615)) (node (lf 8117414157133615890572) (lf 139101174472861) (lf 1071986469458690218) (lf 1277980)) (node (lf 10994736874783114616842) (lf 5436448843) (lf 2072701) (lf 10994736874783114616842))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeaa3f3c4530931 0x1cf433147e987ba 0x60c3f6c6bb0fd7 0x1a2e396868a8fdf) (w 0x1cf435d47f18dfe 0x1f7425a876a8fe7 0x1b0e32286c28feb 0x1af43fbc72d0e55)) (q (w 0x1fe628b853c8d7b 0x1a1a25fc4bf0755 0x1cb437a47fb8e7a 0x1fac378472b8e56) (w 0x18723ffc1870ffb 0x1bc2400c6470e76 0x1cf439d48038e7a 0x201e30e86f1100b))) (q (q (w 0x1cf435648098a1a 0x1c0632087008d5b 0x2014394480b8a52 0x20363f98686900b) (w 0x19b2407c4110fd1 0x1be432748118c8a 0x204e10882688c9f 0xd0a40ac1ad0499)) (q (w 0x93c0a0881783de 0x191c3318687030a 0x43c0e083008d0f 0x206e15c833e9033) (w 0x1d1a40ec7450c39 0x19b6336861d0c8a 0x207e346871b0cd1 0xbf2410c34d0efd)))) (q (q (q (w 0x3b417e48238216 0x209e088849c904b 0x20a63e581bf0f31 0x2a415c1f9049d) (w 0x1cbc34b482d857a 0x1a5e0cc82a70cde 0x72a417c30f05dd 0x1602418c02b0772)) (q (w 0x1272419c26500ae 0x61241ac6210a76 0x3d40c34837903e 0x20ee0e1853e9073) (w 0x16e241ec4c10bf5 0x1fb40c3483f8b9a 0x191c39948418726 0x210e37c86f68c8f))) (q (q (w 0x1c6c36c48458d82 0x1b6e37c86da908f 0x18fc34f48498d1e 0x191e32386628c7f) (w 0x2a331c7fd0a15 0x1aba425c14f02a6 0x213e332884d8e6e 0xe8c428c63d0d9d)) (q (w 0x1d0430e48538cf2 0x12fe25d84be8e83 0x1a3242ac8450725 0x1afc12888578c82) (w 0x216639e869a8d7f 0x1b9a42dc6bd0bd9 0x123433386e78e5a 0x1b9639e86e490bb))))) (q (q (q (q (w 0x1d0a42fc63f0ccd 0x218630e868d0e36 0x1914348486384a2 0xdf413f839e8d23) (w 0x219e27d83aa90cb 0x21a63c984a70f39 0x1cd2435c6e50de1 0x190c335486d8e6e)) (q (w 0x21c626085f690df 0x19c2439c1e50341 0x1aa60cc86a90e62 0x190e32186f70a15) (w 0xe8a37bc27f0341 0x18f433c48758d8e 0xb3c367863d8332 0x17342fb42cf8746))) (q (q (w 0x21de0ac83428cf3 0xcfa37bc2830ded 0x21e61b3839b045e 0x17dc2fd85d110e5) (w 0x21f61b5834090f7 0x21fe1a08059067d 0x126a440c7fb0de1 0x844131488388aa)) (q (w 0x221e1088580910b 0xe4a444c5cd0b6d 0x1cf436b46bf8d7e 0x1cf621686d78de2) (w 0x19a2445c5cd0be5 0x223e216888d908e 0x224631686290f71 0x1a7a449c6290f39)))) (q (q (q (w 0x5cc075468b8d16 0x61a23ec2dd08fa 0x19a40c3469f911e 0x19063468641111f) (w 0x96c346c2d705f5 0x21740c348958dee 0x2266067847c912f 0x226e0e1868d0ded)) (q (w 0x22760e185a10a85 0x1e1244fc1c304d1 0x1cea450c34f069a 0x1cee30e83930fe6) (w 0x1aa418f47f386c6 0x228e16c80ea8d53 0x1f3a452c4fd02ed 0x190412848a78c52))) (q (q (w 0x6dc14182669153 0x1e940a3877a9157 0x1d1637c8744915b 0x19b40c3466b8cd6) (w 0x22c631487dc915f 0x22ce1b282ab067d 0x22d608582b705f9 0x22de118823f0b01)) (q (w 0x22e61ac81f90661 0x1c7a45dc2750729 0x16a4358871f8e5a 0x22fe0aa8192917b) (w 0x230602780550165 0x17ba461c44d0755 0x1a2c12948c58e52 0x231e397862e8d17)))))) (q (q (q (q (q (w 0x23260cc80030cde 0x17b20f9c1f303f6 0x12d42f648cb8b82 0x233e39b871c919b) (w 0xda468c1f904a5 0x20341c948d387ca 0xa5c17c480d849e 0x18c4317800291ab)) (q (w 0x18c6117821c8c5f 0x1abc46bc7370d11 0xc34187876e8d5f 0x1eb40fc878c91b3) (w 0x205e1a388168f1b 0x2332322c6450d6d 0x6b429446b78626 0x236e2798602919b))) (q (q (w 0x237602c805b0b09 0x237e02a80570b09 0x23862de83470c29 0x1374433c4f710cd) (w 0x55c22a84e691c7 0x239e16d861491cb 0x138238ec8d70e39 0x1c6c38748d782ae)) (q (w 0x8c411b82648e1f 0x23ae150832e91d3 0x1a74386c7370e19 0x23be238845a91db) (w 0xcb2478c28504cd 0x11ec30b48f38c8a 0x1b7e39786de91eb 0x1d6247bc36b0c29)))) (q (q (q (w 0x23ee3c588f984ea 0x139a47ec3130f71 0x1cb437f48ff88a6 0x24061ac87768dff) (w 0x240e013802b093d 0xa52482c4750755 0x10541fd4907833e 0x242e02d83fa9213)) (q (w 0x17b2486c2370709 0x66c148490f8956 0xa5c1a242918526 0x24462a385fa8527) (w 0x1b1a489c857049d 0x1b1e1d18003118e 0x1462463c2d70739 0x232248ac5a10b3e))) (q (q (w 0x178a48bc299053e 0x17d248cc60f05be 0x2476292891b8a8e 0xd0a48fc2b90689) (w 0x214c0cc492186ce 0xe8411b839c90a7 0x24962ab85f29247 0x249e30782df0715)) (q (w 0x1eea01ac0350755 0xf02494c6250c5a 0x2154284492b87ae 0x24b6229849a90ab) (w 0x24be27d83f309c5 0x16d2413c4bf104d 0x1144270893188f6 0x127c1eb849a9267))))) (q (q (q (q (w 0x1e1c040874c926b 0x106420e80b68f0f 0x139c20984e0926f 0x36c19b815a9273) (w 0x24f607b81829277 0xbf249fc2b90b75 0x20142f64941855a 0x250e2df88058c3a)) (q (w 0xcc24a2c8070a11 0x242c26e4947909e 0x217c0c3490b89c2 0xd8c1c8485f85e2) (w 0x16c42ef49498c4e 0x216c1c8494b85b6 0xcac2d6485b8c56 0xf6c01c432b8ad2))) (q (q (w 0x21ac286494d803e 0x6341ce494f891a 0xb6c16f833e92a3 0x25563fe850c92a7) (w 0x20c21b8957830a 0x256e0a3818292b3 0x24f407b84a910b9 0x2e400c803890bb)) (q (w 0x19ac0c2493d817a 0x2576049866b8c3a 0x16da4afc5910af9 0xfe42c249618572) (w 0x25961a3834292c7 0x17a4aac9550305 0x85448f496780c6 0x25ae21a850c92d3)))) (q (q (q (w 0x25124b6c28b0741 0x1d14374496f89d2 0x25c624687458c3a 0x25124b9c73f0c39) (w 0x6f4180497589e6 0x25e61b4895092ef 0x187439a87370e7d 0xe8a39fc6030e6b)) (q (w 0x25ee21986cf8d9e 0x25424bec02705f5 0x4144b8497f86fe 0x1424401869a9303) (w 0x1be4374469b85e2 0x200e32287468dd3 0x12624c1c61d0666 0x1b0c4a449858786))) (q (q (w 0x1b1435249878df6 0x187417887470d4b 0x262e07c83131313 0x263624c80290935) (w 0x26124c7c6a505e9 0x1ff40c24985931a 0xbf401381ca9323 0x4140c1499385f6)) (q (w 0x265e22883aa932b 0x1bd637a86e70915 0x17ea4ccc0d905f9 0x6fc29f499b8aa6) (w 0x11b42fb499d8aa6 0x1b2e36583a2933f 0x14f429f802b0781 0x268e2e686109343))))))) (q (q (q (q (q (q (w 0x7942ae49a590ce 0x26a62de8606934f 0x26ae2e882af0b71 0x178a366c6cd0745) (w 0x26b62da85bb05b6 0x21461d188510d01 0x153a4d7c72b0bd1 0x26c6291852903ae)) (q (w 0x1b5e21586d70a15 0x1d0c30e49b38106 0x1c6c33481848e87 0x20c21686d98db2) (w 0x26de0ac84e6936b 0x17da401c8030c39 0x41417849b988ea 0x120607384809377))) (q (q (w 0xcba4c3c9870a11 0xda41a048039006 0x26fe0418184937b 0x228a4bec97d05f9) (w 0x141c47f48a381a2 0x246623d891891ff 0x1ada4e0c62d0a19 0x43c4bb46b78c52)) (q (w 0x2156316885492ef 0xa3f9c6270fe5 0x18ec00146398c72 0x18ce31980028c77) (w 0xa31ac6350005 0x19bc0cc40038c6e 0x19be33881988c6f 0x662338c6730331)))) (q (q (q (w 0x19dc0cc46738cea 0xe8e36483a28333 0x197a30ec7470c39 0x1cb432a465f8e6e) (w 0x193638d864c8cab 0x198232bc6f90cad 0x1b1432846618df2 0x196636286588ca3)) (q (w 0x1c4233ac72f0cf5 0x1cc431946778e62 0x19be398866e8c67 0x18d21d1c7310745) (w 0x1c9c33846358e4e 0x19ee39386ca8ce3 0x19ca001c7190005 0x1bbc32e46738e32))) (q (q (w 0x18e637786388cbb 0x1a02362c6ef0d99 0x1ae431d46818d72 0x1ae6238894a8c77) (w 0x214a364c34d0721 0x86a365c5490a96 0x8c410d46cd80b2 0x1be61a286ef8682)) (q (w 0x1aea388c00901ba 0x11bc49847199002 0x16dc23885ba8e37 0x1b6636c842e8e4f) (w 0x1cb630a823f0b31 0x61c08180fd0c75 0x1cc61b0863c8e5f 0x1cde1da83af0d8d))))) (q (q (q (q (w 0xe523a3c63b0df9 0x18ec37149318e32 0x270e1b586169297 0x13824e2c1e105f5) (w 0x271e24581410886 0x1bbe15c86ef123d 0x60a4e4c3bf093d 0xe424e5c81d10de)) (q (w 0x8d42cd47198e32 0x273e076849c939b 0x20924e8c0230015 0x1b143844825852e) (w 0x275631d870a93a7 0x8b42c686c50e29 0x19bc383854c8e2b 0xe7411b828e93af))) (q (q (w 0x175c2fb49d98742 0x175c396861093b7 0x27760a089948e5b 0x26624efc5bd0bed) (w 0x9424f49e181be 0xede36883b693c7 0x1b4628085030755 0x12062e9844f0901)) (q (w 0x16324f2c63d0e2d 0x1c4c2c6422d845a 0x1c4e16d83408b1b 0x1fe24f3c3b90a79) (w 0x4c21747f98b3a 0x16da4f4c3b5091a 0x6fc18049eb8baa 0x101c200842893db)))) (q (q (q (w 0x114009863a93df 0x112a4f8c42d0852 0x326244848d0192 0x14324f9c57109c9) (w 0x1bb427a49f59086 0xddc0d044f58cf6 0x10a402283f08ddb 0x105c05a49f7885a)) (q (w 0x272608b89c893f3 0x14224fdc3ad0939 0x18824fec391108a 0xec31749ff8a0e) (w 0x280e0a988fe9403 0x24b2321c6431039 0x22431d4a058226 0x28262ce8620940f))) (q (q (w 0x282e0ac83f909c5 0x10aa506c8a30275 0xf6429f4a0f87d6 0xdcc10d4a118a8a) (w 0xdac1a14a13868a 0x1bd637a8508942b 0x127250bc1550681 0xb5c1614a19877e)) (q (w 0x28761a283431437 0xd0a50fc3bb0939 0x288e10a8a2182a2 0x116a512c0e301c1) (w 0x1cea513c4e301ba 0x110c2444a29869e 0x179e2f386069457 0x1b32388c0df0e21)))))) (q (q (q (q (q (w 0x4fa516c341045e 0x22661ce813d1132 0x28be1b3820b0685 0xa5c518c4430b55) (w 0x28d61f584e29467 0xbea51bc3fb09c5 0x23841c84a398572 0x13cc28548e1900a)) (q (w 0x13f427c83aa9477 0x161420d89cc947b 0x1a0c0ff49cd8afa 0xac0e441ff8ce2) (w 0x12720e4c53f0a7a 0x17da29ec3b9097a 0x28fe4a286838942 0x290622380fd091d))) (q (q (w 0x290e25e84b90755 0x279a522c059042d 0x45c50c49e78aa2 0x110c4ef85a69433) (w 0x131426183aa93bf 0x292616d85e0948f 0x17ec525c4a11289 0x11d420c87e8949b)) (q (w 0x293e2f085f68fd3 0x17ea513ca2709b9 0xd3c1c84a518aa2 0x127429a830094a7) (w 0x138252ac1130bf6 0xd3c1c94a57829e 0x2446488852294b3 0x27c624280fd13e1)))) (q (q (q (w 0x17d252dc37f0c2d 0xfcc4af4a5d8bb2 0x164c1b9861692bf 0x17641b7861494bf) (w 0x185c19c858294c3 0x298e1f9892f0b22 0xcfc1a180db0585 0x257c30f8a6294cb)) (q (w 0x299e2ce851a94c7 0x169a534c63b0da9 0xd02535c7410e3e 0x1782536c36d0556) (w 0x5044e54a6f85be 0x164c1c1861694e3 0x29d6014892a94e7 0x185253bc5d10bed))) (q (q (w 0x3d40c14a79847e 0x106c20a84dc94f7 0x29fe27d89a294fb 0xc02540c1950179) (w 0x2a160878a83838e 0x114c2838a7d1485 0x174415985b8950f 0x290c5438a7e9513)) (q (w 0x2a1e1ae839094ff 0x2ca534ca6907e1 0xd9c1cd4a8b80da 0x2a3e15c8992951b) (w 0x1a52548c1e90ab9 0x184a34ac27b0cde 0x1cb41d54a938b26 0x6140a2872e8e5b))))) (q (q (q (q (w 0x2a5e16f8340952b 0x28f42714a9985b6 0x2a7635c86189537 0x181a54fc1930741) (w 0x1cac2844aa18b7e 0x152c0d485248e57 0x2a8e0a081848a97 0x1a5a552c105030d)) (q (w 0x63c1ce4aa78592 0x1b1439185c89553 0x1c8e20989048b93 0xe72555c0db09c1) (w 0x5644b44aad86d6 0x115c08a849a955f 0x2ace2e785b49563 0xb5c15f4ab5889e))) (q (q (w 0x2ae615e8344956f 0x295a55dc4a70a19 0x26bc2864a5788b2 0x2af62a985f4935f) (w 0x166255fc3170c79 0x16fc42d4ac18752 0x2b162ec85f69587 0xcc2563c0f510bd)) (q (w 0x1a941794ac98c8a 0x2b3611d86129597 0x1782567c26b0735 0x2b4e2fa8ad188ee) (w 0x2a56ac41700e9 0xd0a56bc02701b2 0x119c1674ad9841e 0x5840ec82290816)))) (q (q (q (w 0x13cc4c3422982c6 0xd8c2798854859f 0x261e18e879c88cf 0x27f256dc2110689) (w 0x18ea4fec4b5063a 0x2a1a56ec1490296 0xb443034a87862e 0x18da56fc35d0722)) (q (w 0xe42570c26d04e2 0x662571c349062a 0xd12572c26d04e2 0xd0a573c34305ae) (w 0x11b42da4ae982aa 0x25c1334aeb88ee 0x2bbe108834295db 0x1852578c51715d5))) (q (q (w 0x21ac4e04af385ae 0x99c318826890d7 0x138c06e84dc8c63 0x225e07b889695eb) (w 0xe7257bc2b3067d 0xaf41a04af986ee 0x2bf6316881c95f7 0x2f40f583e71279)) (q (w 0x2c061f183aa95ff 0x2c0e15985d10b6d 0xcfa582c1bb04c5 0x1422583c34301b6) (w 0x219c2704b098de2 0x2c360d185449617 0x1a44587c1a304a1 0x2c4e16d82c29623)))))))) (q (q (q (q (q (q (q (w 0x138258ac691049d 0xd1258bc3ab08ea 0x35c0054b1985ee 0x2c762c586049637) (w 0x127c24d83d70785 0x16ea590c455163f 0xb6c2dd4b2388a6 0x2322592c4530b6a)) (q (w 0xafc2dd42238446 0x2872593c453164a 0x24e458b4b29841e 0x2cae0e18300962f) (w 0xd0c1a283650585 0x2cbe20d859a965b 0xeaa598c6af0659 0xb1417e4b338772))) (q (q (w 0xc040e5819d166b 0x6bc0d388c8966f 0xbd40f78292834f 0x2ce646785aa8527) (w 0xbba59dc6910499 0xf6424e4b3d8542 0x183c5374b3f87c6 0x138c20d85829683)) (q (w 0x2cc41294b4387e6 0x8c01285449663 0x126c1dc8b16804b 0xee424e4b17893e) (w 0x284e5098340968b 0x26dc22d846f09c5 0x2d26237845a968f 0xa6614c83530659)))) (q (q (q (w 0x16a21a9c1a311a9 0x2c042fa4b4b8a22 0x160c19a82be9603 0x1844309841305ae) (w 0x16d406f8b010b22 0x17dc57585cd0b6e 0x10542c24b018b9a 0x19041294b4d8afe)) (q (w 0xecc21b869e8c83 0x1f043ac87cb010a 0x2d461d9842c969f 0xe2a5a9c093115d) (w 0x1dfa5aac1770742 0x122a5abc7df12ea 0x51c3bf4b59820a 0x13cc2844b5b8f52))) (q (q (w 0x2d7e22985b496bb 0x2d863e583b3085d 0xd3c479c8f30c39 0x167c109826896c7) (w 0x2d9e118821c96cb 0x994131805313a1 0x2da61a18b0713a3 0x177a5b5c15713a1)) (q (w 0x2db630b861308f6 0x2dbe0e0810f0605 0x17b25b8c4370a15 0x8c41a0472b8e56) (w 0x28441e04b73868a 0x2dde28b854496eb 0x15125bcc5170a7d 0xdcc5324b7b875a))))) (q (q (q (q (w 0x23d647a85de96fb 0x184c5bfc41b0b31 0x29e43084b818c2a 0x9a4103863094f3) (w 0x2e162c9857e9707 0xd0a5c3c59f040e 0x17725c4c20311d2 0x24542db45dd91ea)) (q (w 0x1e0c25a875e91eb 0x2e3622b8b1e9717 0x2e3e273893907f5 0x14325c8c1c10605) (w 0x16742a14b93886e 0x2e5e2e68612972b 0xe725ccc05711fd 0x8445bf4b9b86ca))) (q (q (w 0x204a5bfc6150c26 0x8442c248138b3e 0x126c4c68118973b 0x2e860dc8aec973f) (w 0x2e8e010802704cd 0xbec58d8ba58c3e 0xf8c4d34ba78602 0x2eae2fa85f71753)) (q (w 0x11dc1d389a70bf5 0x138a5d6cbab0bc2 0x11025d7c3f902a6 0xd0221fc43f074a) (w 0xb6c16f895300b2 0x99c02a821c8883 0x2ec62d7851a843b 0xe6a5d9c37515d1)))) (q (q (q (w 0x13fc0c94bb586d6 0x2ee602d815a976f 0x2eee2ec836f0c25 0x20225dec62d1289) (w 0x219c30a4bbf8862 0x2f0e0aa84e09783 0x15925e2c3810c29 0xf5c3fc4bc783f2)) (q (w 0x154c29f47f987c6 0x2c5e2838b169793 0x1f92424c84904a1 0x1d0a5e5c6250c52) (w 0x1dba405c5111016 0x1d9a5e6c4a70952 0xa0c1d04bcf896a 0x2f4e06f82c497a3))) (q (q (w 0x15725eac2db0b62 0x2f3c3e24bd787be 0xb6c17d4bcd979a 0x12641ec8984979f) (w 0x9fc1be839a97b3 0x2f7602a826297b7 0xc0417d80d70589 0x186e2cc861a97bf)) (q (w 0x12725f0c59f0c41 0x84c4194be38a0e 0x2f765ee82669067 0x1345f2c41f00e9) (w 0x2f9e0bc817f0c2e 0x2fa60f481e504cd 0x2fae24c83d90bf5 0x2fb625085fb1799)))))) (q (q (q (q (q (w 0xd041a1820f1635 0x2fc62d0862097df 0xda5f9c4e909c1 0x127409e802b07b6) (w 0x228c1b482be87b7 0x176c1d54bf581a2 0x2fde14581a08bb7 0x39409f4bf98512)) (q (w 0x2ff6049818497f7 0x185a5fdca4717f5 0xe1620f806f070a 0x2b525a0c47b1681) (w 0x141c3f34ad580a2 0x221e2cf88868fcf 0x25b25ffc18d15f1 0x189c52c4c018322))) (q (q (w 0x2a863118aa094b3 0x2e42582c5a11609 0xb645fa4b91822e 0x120625d848097eb) (w 0x20ca25dc623150d 0x18b41c848338b3e 0x2fae25e8bea950f 0x27f24a1c6231285)) (q (w 0x189c56f49fd8c52 0x26be31489ae95bf 0x272038c0710709 0x120204dc09b000a) (w 0x13ec531409d8a02 0x12060048b28870b 0x2d8a514c6271451 0x10740384a638c4e)))) (q (q (q (w 0x2ca61a6873a80e3 0x10b25b1c2350b31 0x300e1d98437010a 0x1c9e39385e30b6d) (w 0x1e224f1c02113c5 0x1c0ad478992ba 0x168444f4c05800a 0x2d9e5b38260913f)) (q (w 0x1422603c5110a49 0x1d72604c4f31086 0x10dc3a54c0b886e 0x303e1d98526981b) (w 0x304603c81a304cd 0x304e16280070395 0xbf260ac3b30fa1 0x841804c1785ae))) (q (q (w 0x306e0e18baa9833 0x28442af4c1d8602 0x17410b455f8a7e 0xbf210bc57f0afa) (w 0x166a60fc5f505b6 0x682610c57f169a 0x2dd42a24c238506 0x2f74010809896eb)) (q (w 0xf9c01c4c2584ce 0x30a60b38192984f 0x30ae1b383650341 0xd02616c493098d) (w 0x1b341a04c2f81aa 0xd940cf88b30d9b 0x30ce08982fc9863 0x30d639381bf0a31))))) (q (q (q (q (w 0x30de54781e11471 0x2a3261cc2ab0341 0x11c42f04c3b84fe 0x1f7c2df87da987b) (w 0x310612a839a987f 0x2da2621c2830735 0x2ba2622c2110b3e 0x114c4c64ae986d2)) (q (w 0x5140a1863a931b 0x31262838792988f 0x138a625c0f30c75 0x6fc28d4c4d82aa) (w 0x3146374848e989f 0xd0a629c1590689 0x31561a28c3906e2 0x299e2c08a670b05))) (q (q (w 0x315e144828b1871 0xbf462cc0d50689 0x28e401382fc98b7 0x30e417e4c5d8572) (w 0x318601381bd18bf 0x318e35c84d30c29 0x126c24f83d71209 0x319e1eb84c898cb)) (q (w 0x31a630a84d30b69 0x2e045b68ac10bbd 0x31ae48a8b5e9583 0x26e253eca7d0b31) (w 0x43c09d49b98bae 0x30660118c1898db 0xf7e1ef83dd0bf5 0x31be15c82ab0bc1)))) (q (q (q (w 0x314a638c1c104d1 0xadc62d4c739872 0x31d615b833e98b7 0x237e409859f11bd) (w 0x31de560823b16d9 0x8ec2bf4c79976a 0xfac2734c7b9842 0x31fe08a82fc98fb)) (q (w 0x2fca640c1c305f5 0x6fc61c4c838886 0x2dd2642c2fd0602 0x124c08d4c87837e) (w 0x7842fd8301025a 0xe6c1ce8c3903d2 0x1cd45504c898682 0x2b4c2fd46238c46))) (q (q (w 0x322e08b830095a7 0x2b4a582c2831609 0x8445824c8d8aa6 0x323e15082f0960b) (w 0x2582648c36f0681 0x17447f4961952e 0x6dc180405980b2 0x324e1018b06952f)) (q (w 0x64a64ac2ad05f5 0x64a64bc301021e 0x1c741264c99825a 0x17342fa471d8b52) (w 0x2f1c47682ee9937 0x23b61508511035a 0x274a64ec36b067d 0x7742a7840308c6))))))) (q (q (q (q (q (q (w 0x15a42d685a9079a 0x23b412685250a52 0x1c0442b851103f2 0x1a7446786a10e1e) (w 0x1a760d682a105de 0x1a8608280f50ecd 0x20223b3c6290c85 0x3dc3d148ed8c52)) (q (w 0x3dc3c949d38ec6 0x93a350c6a10ec2 0x6b459e48819102 0x32861bc839c993f) (w 0x328e2c383eb0acd 0x1f3a59dcb3b0c39 0x1382652c79d035a 0x141c229893918ca))) (q (q (w 0xf641f187e6994f 0xf541ee87e69953 0x1f9c2968bd887ab 0x32a41d587230e36) (w 0x141c270893911fe 0x24c3ff471b88a6 0x32ae049842e9953 0x4141794cad8766)) (q (w 0x32c60a38a7a995f 0x9425c2c20b1709 0xc341c84cb38126 0x32de14f82f4996b) (w 0x66220fc41f0b35 0x22a265cc1d305a2 0x24c0c34cbb8126 0x14242de8682997b)))) (q (q (q (w 0x23e43db4cbf8c0e 0x1e5c0d687c89983 0x24c2661c2511056 0xa1c1cf4cc5861e) (w 0xe142cf8a44998f 0xe7a522c57d0b06 0x6e4133439f8512 0x332604081848373)) (q (w 0x2a1a665c4eb0d89 0xd743984ccd863a 0x13bc27586ce8e63 0x25ae258896a999f) (w 0x2f7a665c4ef1995 0x39c22d4cd18b4a 0x3356158834099a7 0x2a66bc0170365))) (q (q (w 0xa45ba4cd987f2 0x85443b4cdb8a8a 0x337e109826499bb 0x28442a280250781) (w 0xaec4cc85ba9423 0x338638785649333 0x2512671c4f30ef1 0x333c40087330bce)) (q (w 0x12ec1c8896b0c7a 0x200435d88010de2 0x33960a5862e8bcf 0x16325e4c1bb1791) (w 0x3b4457458d8ce2 0x339e0a387788ce3 0x1492564cac90c39 0x10dc3214ce98d96))))) (q (q (q (q (w 0x1de63bc84f319d7 0xe82676c1a305e9 0x1e41334cef831a 0x33ce0c783a099e3) (w 0x1bda67acccb0331 0x982677ccef17fe 0x213c0c44cf78346 0x33ee56e86ce99f3)) (q (w 0x1b1a67ec1010c5d 0x11ac060801307a2 0x142c303840b007a 0x5840c281830a12) (w 0x21bc421873302c6 0xcbc35a86ad0cc2 0x18941ac814709e6 0x3060a488c8807b))) (q (q (w 0x5861c083830341 0x29ea205c62d1651 0x1c62235c6bb0fd6 0x2622356c62d068e) (w 0x18b439d4327864e 0x172e23185ca9653 0xcba67fca470bf5 0x16f45184d01828e)) (q (w 0x340e2e686149463 0x142c37d8811137d 0x341e42688ea9a0b 0x61a684c37d0341) (w 0xf342a74d0b8202 0x61a1e6c5250a52 0xa7c4c14d0d85d6 0x60417a4d0f8292)))) (q (q (q (w 0x6944644d1184a6 0x52c1ab8d110356 0xa646878983065a 0x187432286a50d22) (w 0x3ec08088c89a1f 0x33960a48ce49a27 0x18da67cccf90665 0x166c5334d1599ca)) (q (w 0x33f607d8cfc9a2f 0x7dc0d581a5122d 0x7e44794d1983e2 0x16a42e585ac91e7) (w 0x346e28b8b008b97 0x15a42b284030b1d 0x347e27f8d029a3b 0x942684c3791a11))) (q (q (w 0x64405d4d2184d6 0x34962a88bc09a47 0x23604680870c71 0x94a693c1f10499) (w 0x34a60fc89830302 0x163a695c0df057d 0x1502696c63b0e2e 0x93a697cb950a3a)) (q (w 0x23c56e481f903e 0x34ce31687189a63 0x2b9269ac51716e9 0x1bac25b4d379996) (w 0x8ec2c043a38746 0x251c0c244b7845e 0x1fec58783008dd7 0xe4c42086bb01da)))))) (q (q (q (q (q (w 0x34e61578992961f 0xcc419680cb154d 0x34ee135873a954f 0x26a631689a9147d) (w 0xbec5ee8ba31635 0x26a25d1c1c31656 0x2eb24d4c8010e66 0x2e9a69ecbab05b6)) (q (w 0x13fc30b4ba797ba 0x35061a3873a9a7f 0x2a426a1c10b0015 0x2a4633c8c9b07c6) (w 0x17642ae83e30bed 0x351e0ce8d4594ba 0x27aa6a4c0330275 0x51c4ae49eb855e))) (q (q (w 0x35360d185269a97 0x2f7a2c7c9e50b1d 0x13142fd49e58346 0x1c342b44d4f8aa2) (w 0x354e2888d5192e6 0x2f7a6aac70b0799 0x27941284d57836e 0x3566076830093cb)) (q (w 0x35760c38d5b8346 0x357e2eb856d144d 0x7e441586af0661 0x192e31a864a8d5f) (w 0x20226b0c30f0ee5 0x20c5524d63886e 0xbd4352861c9acb 0x1f726b3c1a3052e)))) (q (q (q (w 0x24a46b18d69894e 0x358e4948d629ad7 0x2a943f586f11725 0x2f965f2817c9727) (w 0x205e1c98817049d 0x143437d86c30d22 0x1e4413a8081086e 0x24c5c94d6d9252)) (q (w 0x2e4c0aa8d6c9727 0x1ffc2864b939252 0x7bc0d1824a8fff 0x50407683430602) (w 0xe4c0c28187068e 0x92e36186911022 0x7045d34d6d8c3a 0x28861078a209adf))) (q (q (w 0x14226b8c43711d9 0x18062f683910c02 0x1fac3fb86bb0de2 0x1ca43004d738cce) (w 0x1a8c42c88430d76 0x2a946088cae8c03 0x216c2e382a890b3 0xc1a386991586)) (q (w 0x5414b80cb0682 0x32bc17881410082 0x18040828aa5132a 0xc8c3a6830f1ae6) (w 0x129c3a8875d1252 0x171e6b587588553 0x3152154c2a90eb5 0x8cc0be4c1182aa))))) (q (q (q (q (w 0x1dca6b5c37118aa 0x129c1878d7592ea 0xa5c6a083409aef 0x2164082826b05e2) (w 0x129c3008d731aea 0x35cc167877313ba 0x216625389291aee 0xd041a282310715)) (q (w 0x216642c87de9a83 0x22ba6bac9750fc9 0x359c1338d7780f2 0x359e0ce82851a82) (w 0x2c58d80d10275 0x2e2404b80950152 0x2a60c58d410342 0x23c623897b0c85))) (q (q (w 0x25ee2798aa5132a 0x171c0c588590fb9 0x1ddc25389749af3 0x18e26bdc7bb0f72) (w 0x61408180fd028a 0x6644088093030e 0x9c413683170df6 0x13cc23382cf0a12)) (q (w 0x5326bec4a70ee6 0x32c31ac6350cb6 0x61c0c181ab010e 0x18041678caf05e2) (w 0x35f418781051ae6 0xc8c3ef81ab894e 0x26540a1808c8c03 0x1bec5728811154a)))) (q (q (q (w 0x119c1678509060a 0x24c552465b89e6 0x1b1420486089afb 0x142c4a4830515ca) (w 0x21b435d86f10726 0x128c6be86650fd6 0x13cc1b1865b094a 0x18043f287830f3a)) (q (w 0x24a46bd8d790f16 0x31ca32dc5c70316 0x9a413281b70502 0x31ce005820f012a) (w 0xd146bcc20f0015 0x206445a8c729aff 0x1545df80b698e7 0xe2c0058343009e))) (q (q (w 0x6740cd803112ee 0x36060f78640977f 0xbf41a281a301da 0xc6c2f34d8385f6) (w 0xe3c1254ac39586 0x87c30e8ac31286 0x360c15c8c390f02 0x22d44948bbf0126)) (q (w 0x5044ae4ac38f16 0x9ac0498d6c977f 0x1e2c4948bbf1586 0x24a44ba84a718e6) (w 0x8d41a14ac3894e 0x361649489449adb 0xebc4b584350e79 0x1b3c3368a948e7b))))))))) (q (q (q (q (q (q (q (q (w 0x13b427880930e7a 0x31cc3c589291b0a 0x2b0e5618785094e 0x1aa4361886d15bd) (w 0x9c413686fb0de6 0xb9423382cf0a12 0x1f943c184f30f16 0x9b456f86a888cf)) (q (w 0x1c6435d873304e2 0x24a408f88010fe6 0x13cc639878b05ca 0x2b0c3f2878306c6) (w 0x202c3eb47f38316 0x1fcc6bd4c738766 0x196e494865b0fe7 0x360a2e3c5c70316))) (q (q (w 0x10dc3a64d858126 0x1e641828cf49b0f 0x21b465f4d898456 0x32fe3f586f10cca) (w 0x26026c5c86f15f9 0x14346c38aa5084a 0x36226c6c8010de2 0x1ccc1c9860503b2)) (q (w 0x17dc2de88010d76 0x26a46c684a1094a 0x1e2a6c4c7191b16 0x1e40d1824904ce) (w 0xd1c6c4424984d6 0x116c2724d8d8682 0x17dc56a84c31b1f 0xacc16d82b102fa)))) (q (q (q (w 0x20c3ab4d9181ca 0x364e049878b0422 0x36226cac81f1549 0x362649485c70316) (w 0x22ba56acad509c9 0x2b540be4d97820a 0x17ec56881310b62 0x24c3c58be90bea)) (q (w 0x6840c58d9700f2 0x2c262508b0895ab 0x36442e3892915a9 0xd1c0c585c70906) (w 0x36465a9878a95ab 0x41456a8d998406 0x24a42e3818b1b1a 0x2b566c483470686))) (q (q (w 0x36262508d871011 0x9d458acb150c39 0x2b5656a87989b1b 0x1b3c28584090c05) (w 0x366e25284a3199e 0x2b563ef815515a9 0xc040f28d6b1871 0x17dc2fa812d0262)) (q (w 0x25dc6b581a08263 0xd0c027817c9ad7 0x23ec0498840809f 0xc0407682630f16) (w 0xcd461c81e503d2 0x2c027834706e2 0x2b4407385fb1ad6 0xae4155813118de))))) (q (q (q (q (w 0x17ea027c8b50316 0xdb41b8812d10e6 0x13c1a082fd05f6 0x2b542e3892902aa) (w 0x13cc0828772809f 0x25743c541319396 0x35ae08289ca95ab 0x1dcc6cec3631351)) (q (w 0x2332098c1311ad6 0x24a40984d9f8766 0x4c602785c70282 0x4c40a08d6b0f3d) (w 0x18f46cd41319252 0x19944368cbf06c2 0x142425085f70b7a 0xbc26cdc7eb0de2))) (q (q (w 0x199c6cd863f0616 0x110c25086f49b43 0x1bd62e88a890bee 0x263a6d1c3050c6d) (w 0x215437d898f8492 0xb6c2fb84a10a12 0xa140dc4da5852e 0x2e2410781a10016)) (q (w 0x2a9403c80930f16 0xd1c1ae83431b42 0xaf44d48297020a 0x41437a8d411b4f) (w 0x22404786348deb 0x217c1828da09b53 0xa5c05f8da9030e 0x4141918d410586)))) (q (q (q (w 0x1bc43728b5890bf 0x12846d48509019a 0xb6c6d085f7154a 0x36861638105052e) (w 0x36ae1a082df147d 0x35ac191885f1b42 0x36866d28daa90bf 0x1bd442fcd9d10bd)) (q (w 0x83c0dc800a8deb 0xe2c0d08343050a 0x1e4049878b1712 0x350415e866d154a) (w 0x1d163a2848a8373 0x2a242fb84430942 0x6e608281b90ba2 0x143c0d185450ef5))) (q (q (w 0x16b417a83ad0766 0x36a406682a31482 0x22bc31f86e70e3e 0x6e43c089cb0e82) (w 0x1bd427981050646 0x13c0cb81311252 0x2b7c57241b98b8e 0x187439d886d0d86)) (q (w 0x13cc4d446f592e6 0x2a263b983630f03 0x13c2e389290372 0x367652385f68373) (w 0x36961d585570bf5 0x50c047830b1191 0x272c4578989028a 0xd0414b835b06be)))))) (q (q (q (q (q (w 0x1cea6d5c105068e 0xa5c30e88af131e 0x3684457498f9a82 0x24a40828dab131e) (w 0x12944c0498f8f0a 0x23c31d86cf075e 0x272c45781450286 0x263c27684f1020a)) (q (w 0x253a4c7c7851252 0xebe1d784a5086a 0x6e44a7c98f0f3d 0x4c62e3804f0262) (w 0x2b520dcc1c31a79 0x56445a800b1032 0x35e24c7c9290282 0x29da56ac8b51032))) (q (q (w 0xae46a082fd025a 0x2c0178c6c9b43 0x22d42fb8c6f08fe 0x36ae09685f698db) (w 0x35041a082fd05be 0x22bc6ad82529b5b 0x1e2c30e86910126 0xd1c1a181ef15aa)) (q (w 0x2a5c61c4ad59252 0x83c0dc82689ab7 0x22d440c800b012a 0x68c02382528373) (w 0x40c07e83010c6a 0x24c457818501da 0x21bc34881b90f16 0x26a4279881d0c3a)))) (q (q (q (w 0x24a41918ad5032e 0x6e64c78dad1b42 0x1f7a4c7c1590015 0x171c02781310372) (w 0x142c3fe8aa4809f 0x22ba098c4370106 0x171e08281b98106 0x62c49487510f22)) (q (w 0x128c3634ad5832e 0x5140a1808f0866 0x272c4578643128a 0x1eec3bb84f3075e) (w 0x13c3db4143820a 0x33b631f8cec809f 0x28ea6d0c10516a5 0x1bc408287731b0e))) (q (q (w 0x1e7a51dc801115e 0x1e2c0498a3b1b42 0x33b667686669b5f 0x36c61a1839704c9) (w 0x181c0d083471885 0x12842fb85bd05b6 0x36ce40089450e66 0x128431780cd0915)) (q (w 0xb6c19085f70d4e 0x5413386f7058e 0x1e402081a303a6 0x2a944ca82f505e2) (w 0x179414b838d020a 0x1e7c2798db2802b 0x1ba435280150ee6 0x30ec40e861d10de))))) (q (q (q (q (w 0x6440c6811f1b5e 0x36ce31287de802b 0x13cc3b34015802a 0x1dcc3ce879f1b0e) (w 0x129c3ad4db59b42 0x2aea5b8cb710a12 0x2aea6dbc783181a 0x36dc27987e51816)) (q (w 0x36de4038abb96e2 0x545e58191031a 0x30ac5f48a4c802b 0x265403c81410682) (w 0x361c3214a4d954a 0x29360c8866d149a 0x36e63b985c70e95 0x13cc3cf85c70eb9))) (q (q (w 0x6346d78a4d1b72 0x566d980150322 0x36da2e3c3e7006d 0x63400a8a4d9796) (w 0x10dc3ac40158322 0x1e7c098875c9b5f 0x5046d8878a9b73 0x265403c80931b26)) (q (w 0x35943ae4d93954a 0x8bc4904db18f3e 0x11040d04dbb951a 0x36f66d7850a8883) (w 0x17d409681e50601 0xd1c30385bd0bee 0x36ec61c89771912 0x1bdc3c54dbf916a)))) (q (q (q (w 0x6141cd80931b83 0x21b46df8141066e 0x36f437d86f31022 0x1bce31282ab0322) (w 0x207445786db13e1 0x202431284a5199e 0x13cc3a58c0d0106 0x6440c686250de6)) (q (w 0x1b6c242842c8de7 0x121640e8809115e 0x2a379c6f30fbd 0x17ec2fb81e50882) (w 0xbec43c812d021e 0x5445a86f305fa 0x22ac0d04441809e 0x5046bf878a8de7))) (q (q (w 0x20440c381830126 0xbf40768abb0df6 0x6342208a4c9157 0x3632027c04f0322) (w 0x80c3c584418102 0x7bc22049f183de 0x2d6406686348883 0x1bec4088d89132a)) (q (w 0x128428486f10dca 0x1ec5f485fb1aff 0x1e6203dc07900fe 0x154c2a14d899b2e) (w 0x1e2c03d8d889b1b 0xc8c15981a10882 0x11ec524407b93e2 0x13a403d8a4b0bee))))))) (q (q (q (q (q (q (w 0x346bf407b82ba 0x83c5f4800b0bf6 0x24c3c544418646 0x2654020844113e3) (w 0x365c1ae8d9b00f2 0xaf40d089a9039e 0x1d340828d990566 0x17dc2628a3c8883)) (q (w 0x2fa45694a4985b6 0x1e2c6bb8a490342 0x36640ae844116a6 0x1ec274874d020a) (w 0x24a42748ad51b72 0x65c0b781670686 0x13a4098407b809e 0x2512098c929009e))) (q (q (w 0x13a4241813110d2 0x4c603d804f1252 0x414253830f0d35 0x11063dd879f0fca) (w 0x1ee03d81310551 0x50c42f82b31b4d 0x2a243c841318316 0x13a40c581310553)) (q (w 0x13c03d84cf1252 0x1a6e4a787ba8263 0x1ec0c584cf0262 0x34ec5d24131809e) (w 0x1204005802f0276 0x2a415982d90562 0x359c1b18d750942 0x35ec26788590f06)))) (q (q (q (w 0x4c4220807b0316 0x13c2748929052e 0x24a40828d91020a 0x6ac42c878a8153) (w 0x6ae4948d7b0646 0x11040d580a90f39 0x13a403d818b0262 0x1ee14b8929009e)) (q (w 0x2a60b781670681 0x24dc13588550285 0x1bec4088aa500f2 0x1a6c15484e90a12) (w 0x128423a81350a0a 0xd1c0cb89290bee 0x35040cf8341124e 0x13c03d80a9099e))) (q (q (w 0x2bf4437897a8263 0x4141d78d750946 0x35ec0d587830f3a 0x18043c541359252) (w 0x35ec09a87e510b2 0x1ec05489290262 0x11ec637407b809e 0x24a42748a3e8263)) (q (w 0x4d6027807b0262 0x50e40c8a210015 0x9d412586fb16e1 0x6ae253875b0102) (w 0xaa60c58d630eb1 0xaa425381ab0f71 0x50c3c5892909d2 0x13c03d816f0316))))) (q (q (q (q (w 0x50e03d82b7026a 0x4d40a1865b032d 0x133c6d687f2826b 0x13c09a80a9032e) (w 0x269a03dc07b1252 0x4b42628301190a 0x4c452685f70bea 0x6342678dbb0322)) (q (w 0x2a603d8015009e 0x4d643d8b410bed 0x43c09a8bcb1155 0xbf417d8341025a) (w 0x133c45a8dbb0152 0x1ec0c68191002a 0xf8c2634015809e 0x17dc2fa8475009f))) (q (q (w 0x2a6140826480f7 0x261c3b041358406 0x23f43b2414391b2 0x9c40da41ab91b2) (w 0x11c656824f04a6 0x1b3c31a86810092 0x13ac2778435030a 0x202443786db0d22)) (q (w 0x3f440e861d128a 0xaa65a980930206 0x1d2220c0f71979 0x38c10d817d0b22) (w 0x185c16182350012 0x6b443146019a06 0x7260f081c88cb7 0x682125c2750495)))) (q (q (q (w 0x18041a0468192ee 0x29e426783428c03 0x202a34dc373046a 0xcfa3b0c1ad0766) (w 0x36843cc46cd8d9a 0x133c1a047b98f16 0xdcc6b647f38c2e 0x21662c88a4690ab)) (q (w 0x187c2c084131b39 0x142a42fc9a30b9a 0x18b43db48639102 0x86a440c7b910f7) (w 0x2154272805d0aea 0x18541a086170d72 0x2ecc27f837502aa 0x22ae6be879c8d73))) (q (q (w 0x50447ecd8b0309 0x13b454a86ce924f 0x20244a288110866 0x15d448449298c3a) (w 0x23bc272890980ba 0x55430a8d030c2e 0x24de5d984ff06ea 0x253e0a0809311f9)) (q (w 0x1a04005497b90aa 0x22d4267815914c2 0x13ec47784e48d03 0x85402e85991702) (w 0xaac0d089770016 0x1a041a183410572 0x1a06241897b116a 0x21cc180497b8f16)))))) (q (q (q (q (q (w 0x18342fb85f5025a 0x21ce4bd837306de 0x30e408782091635 0x17ec01985570276) (w 0xd0c0758a470756 0x1fcc26784fb08f6 0x22d449b86170c26 0x1602075cbbb0906)) (q (w 0x25f400547f387f2 0x261e0ac833712f7 0x144454a870b1361 0x204437f84350766) (w 0x18743a084850f96 0x17943e9851d133a 0x187c3f9499d8fb6 0x25dc005899d1443))) (q (q (w 0x360c15c83350342 0x187c3bf8093130e 0x3ac1b98987916a 0x22d449b88731776) (w 0x65c3db878b0906 0x120c44088b5126e 0x21ce43d861f002a 0x68415c885516d9)) (q (w 0x29261b98a3f8682 0x2c0178c19016d 0x206c2ef83a7087a 0x8d412085950476) (w 0x185c30a88b5033e 0xc04630800a8bbf 0x292c07689ca9497 0x50426781590bbe)))) (q (q (q (w 0x85400545df916a 0x21544bb8a4b9582 0xae41558b6d147e 0x22d42ef83430682) (w 0x21560768b528bbf 0x361251fc33705fa 0x24a43bf4a898572 0x1f3a56ac4a70e7a)) (q (w 0x24c56a87e118e6 0x2b5466c858495ab 0x6844bb81bf0a36 0x22d430f83010346) (w 0x215419a836f06e6 0x361430f801515ab 0x1e2c2ef8a3f1512 0x224430f80150d72))) (q (q (w 0x5443986b9032e 0x29220cbc8810c3e 0x16bc2c245df8336 0x220623f88a290e7) (w 0x1e2c6d78cc110c5 0x1dfc1b187de90c7 0x1c4e1b687129123 0x204445d8d0d04a1)) (q (w 0x22ee13a86c30d22 0x100427583cb0745 0x10ac216850b0a1a 0x10dc45d86dd0df6) (w 0xe8e3c987c70ea6 0x1bec1a188111545 0x36bc431850b03de 0xdd4300834290c7))))) (q (q (q (q (w 0x22ee28387b08c03 0x1f02343c6870d75 0x1a1c1ca4a3f8a0e 0x13c427686ce8d0f) (w 0x65e0cb8a3e9493 0xc02544c4e90a15 0x10cc3624b119622 0x2e9642a830096e3)) (q (w 0x24c6d08d870909 0x2d42630c7c10c5a 0x1e2a424c1ad1092 0x51c47e4c6198c2) (w 0x1ea46d087730126 0x3184316818b0f16 0x2922630c1970f82 0x31843db4c738c7a))) (q (q (w 0x18740768b1098c3 0x12143e04b11915e 0x24a425186ce9a1b 0x10d4219886f0e5e) (w 0x1e24242881d028a 0x6120a2c78b0126 0x13bc081843519f6 0x22bc242886f09d6)) (q (w 0x1e261a7881d1352 0x23ec494c0931621 0x23f24d4cc610f16 0x62c47ec09316b6) (w 0x65e0cb878b1352 0x9424d4c1bf17bd 0x318634888111aba 0x61467dcce515c1)))) (q (q (q (w 0x1c640818811062e 0x2c5269dcb530c3a 0x24c6c581850652 0x2afc1c84b158e76) (w 0x251421a86bb1492 0x65a55fc8091002 0x313c5ef41978c5a 0x65e0cb87b6989f)) (q (w 0x30ca6aec1a30601 0x141c0cb4d63852e 0x2c3e3168b0e832f 0x1c526b3c08104ea) (w 0x180e30186070812 0x5d42fb841d148d 0x3941b6871302f2 0x1c5610483428e27))) (q (q (w 0x22441c84d6d86e6 0x4dc23c88a29aeb 0x30e46484d7b827a 0x8bc0594d7f8342) (w 0x30640d08c5500da 0x360e536802f12ee 0x8cc0bd84e910c5 0x684431c3710686)) (q (w 0x12126c4c1550e26 0x24c3168d8b9b5e 0x18b41d14d978f16 0x8cc0ba43a38126) (w 0xe8a119c3710686 0x47c3c585e51b2e 0x1c561b887148747 0x35ca431c15510c5)))))))) (q (q (q (q (q (q (q (w 0x1d343ae8aa5061e 0x2e4e31684a71726 0x18b45c98da10f39 0x9d46624b938126) (w 0x2e4c3a987930f8a 0x9d63c5862d0746 0x1ae427f8a610c01 0x2f213ac27502aa)) (q (w 0x5ec1178a3d07be 0x6841b8806d0686 0x2a1d1c155005e 0x684119871501c6) (w 0x1f2a1d1c1550746 0x68c0d681ed0aa6 0x180414982528c03 0x215c35d881704d6))) (q (q (w 0x199c33487eb0c7e 0x1e643168105154a 0x24c38983a30062 0xa4e3c587c102aa) (w 0xaa63cf88690551 0x18b4154862d1b41 0x1ae40ae878b0646 0x65c13a87c10526)) (q (w 0xa4e38a800a84eb 0x2a154c62d1b11 0x61c06281031402 0x1a3c353886f030a) (w 0x203412782cd063e 0xb94049862d0d0e 0x73c4bb831f91f6 0x47c1a181ef0552)))) (q (q (q (w 0x55445a85e50126 0x359c3ac42a98f16 0xaa63c582a9068e 0x27040cc83cb1995) (w 0xd740e7842d0a16 0xd8461c86dd0df6 0x218c21b824b1ace 0x18b415487530f8e)) (q (w 0x1e2c0aa8d850126 0x2ca125c8b5126e 0x8bc636809f0266 0x30e403682330e2a) (w 0x2c3a099cd8318aa 0x334c27242338126 0x15c1ef8a3d16aa 0x2c03180b3017a))) (q (q (w 0x29b41a3823304d6 0x361415c88b5126e 0xc40cd81551b06 0x2d41ef8a3c8553) (w 0x2c031805502f6 0x4cc01882a90686 0x361449b824b1b06 0x1560aa878b116a)) (q (w 0x24c31688f91621 0x1cc466741338f16 0x4ce099827482f7 0x29b40d08d830525) (w 0x10c4242424b916a 0x55412540bd817a 0x23041358b108497 0x24c31683430016))))) (q (q (q (q (w 0x2c03180bc8527 0x8cc13580930c5a 0x25dc45a8293068e 0x5543c5824b0062) (w 0x23044b285e6817b 0xc4588826b04da 0x2c38a81a1039e 0x24c31688b51b06)) (q (w 0x2f43e287c714da 0x9d402a86b90266 0x1563c5819702aa 0x2f61b783730341) (w 0x4ce3e0862d0f71 0x35ea125c2db0341 0x43c4be8301003a 0x6840e7831e84eb))) (q (q (w 0x7bc6c282ab0412 0x1e2c2f2898f0686 0xd1c47d82328527 0x47c3c5800b0526) (w 0x1540998275116a 0x7a45694233832e 0x8240d080311182 0x18b43c0877e8527)) (q (w 0xa4c1a183470fbe 0xaac15c88b50016 0x24c13a89271b0a 0x1e2c34080ea8527) (w 0x17dc42c899c81d7 0x2f43bf89870c1a 0xaac14980eb06e6 0x8cc4938d850572)))) (q (q (q (w 0x24c31681970c3e 0x3ae09980550f16 0x36da119c94f0f15 0x2dc437a42938c5a) (w 0xd8c25284a3090a 0x1e0c3f2846709e6 0x47c30f82931586 0x3ac3c580930c5a)) (q (w 0xd0a149c0550266 0xae413a88b51496 0x1e2c6c282ab0bbe 0x361415c862d15aa) (w 0x3ac11982930f16 0x1f040998055032e 0xcc2ed85f680ab 0x1852075cbfb148e))) (q (q (w 0x17641c080eb0a06 0xeac2ab81a081d7 0x17ec2fb85d70467 0xa4e552879884eb) (w 0x18b43ef87890f51 0x2022154c78b0126 0x39409b431f8942 0x264c17b813c86c3)) (q (w 0x175c1d58d4f07ce 0xdbe52385fb0bee 0x140c1d1c5950c2d 0x2b1413a44678706) (w 0x7945ef4275948e 0x2f9a2edc5fb0cf2 0x6822efc0e50702 0x79464d45e78bb6)))))) (q (q (q (q (q (w 0x4a417e8301058a 0x25dc005806b02ee 0x140e28185e70342 0x68418081e3026d) (w 0x140e28180e30216 0x119c1b78d1f17bd 0xdbe0cf819b0706 0x179e3d4882b0fa5)) (q (w 0xc040d0801d06c1 0x177a1b0c10f12ee 0xd84425850301d6 0xaa427f836f04ea) (w 0x1543e081970266 0x3ae02a878b11fa 0x4ce3c5862d1629 0x2014219846909e9))) (q (q (w 0x1cf42538485128a 0x18b41a6834f071e 0x18b469d41978126 0x1f7409981970126) (w 0x1543e080eb0f52 0xefc5ca40558f16 0x426329810881d7 0x25ea02ac50700a9)) (q (w 0x1a2c17a413390fe 0x187c28b8c86832f 0x16142d984e484eb 0xc0417d8b1b07f2) (w 0xa8440142a98c3e 0xdbe30f8a1086c3 0x303a20ec41d0169 0x10c31c4485835a)))) (q (q (q (w 0x177e6b087828a07 0x2022300c26d157d 0x5da316c4a5086a 0x36721c3c387047a) (w 0x85a329c60d0b22 0x1a0630f857f0462 0x16de2da8d2b0b6d 0x4bc52380670165)) (q (w 0x1a1e11f857e825f 0x17d2345c9db1b49 0x110c27246a78ba2 0x1c4e0d18b7a8deb) (w 0x153a02ac0550f6d 0x10d40d781d713aa 0x2904405852307de 0x14441d98cad16a2))) (q (q (w 0x1b9c3a18701108e 0x111436341d78e82 0xfb421a81af0a9f 0x2904405848907de) (w 0xecc2538cad16a2 0x1d043738743108e 0x1c562d785f4835f 0x364239ec4cd0c2d)) (q (w 0x8bc0d0478181da 0x24c0d688d08f13 0x1eac3cd87cd0faa 0x1eae1bc81a08f27) (w 0xa2c2fd8daf063d 0x24c6c547b983d2 0x6b460347d58322 0x218e5528d86902f))))) (q (q (q (q (w 0x1f040828093032d 0x65e0fc82a10a0e 0x21fe3cc81ad0f52 0x24c6d78849147d) (w 0x2ed41ce826b0322 0x1f2c3e9887f06d6 0x1e2c02a87990fb6 0x1e5c64f87c890ff)) (q (w 0x41451f48c18f4e 0x23ee0d682f311f3 0x24c28381af0f81 0x323a47dc8fb0f3a) (w 0x23ec3d2879511f2 0x18fc34887931182 0x1f02460c7410c3a 0xa8428382f5020a))) (q (q (w 0x367c3e048f98f4e 0x14442928547107a 0x1bfc31f81ad11f2 0x75c3e048fb8e82) (w 0x23ec3cb80930a0e 0x187434887930bca 0xd644a8877a83af 0x1f4415088f3068e)) (q (w 0x1e943ca87c90f9a 0x1d0431f88f88f93 0x1d863b08a3e91f3 0x94a47cc1ad11f2) (w 0xb2415281a70126 0x15a42d4858b07de 0x7e428885bf0aca 0x1e3c3cb879d0f3e)))) (q (q (q (w 0x1c343a0871f11f2 0x1e4c30e869112e6 0x1a443e481d71182 0x36843df41a78c3a) (w 0xb6c36641d78a0e 0x130c5688a6f033e 0x75a152c5fb0bea 0x1d0437f81ad180e)) (q (w 0x148c1d98c488987 0x1bfc26187970a22 0x36843de44c38e82 0x130e26187950a0e) (w 0x1bfc24285070f85 0x130c3cd87cd0e82 0x12163c582a50a8e 0x1b320ebc1d70f2d))) (q (q (w 0x181c14b834710f2 0x1dcc2df84f30b52 0x14443b0879d0f3e 0x1c7c4008733090a) (w 0x69c4bc81d70e82 0x130e3c5805510fe 0x141c1ce80150f79 0x16fc2798607068e)) (q (w 0x130c3e787d10ef6 0x121430f88010e66 0x1e2c43f81a712f2 0xecc4c044c380aa) (w 0x1f3428387c3094e 0x1214261879b0fc2 0x21fc3c58055034e 0x6b40cb87ae834f))))))) (q (q (q (q (q (q (w 0x35f43e341978f3e 0x149438188110a0e 0x14440cb82a50a8e 0x1f443f187d9035a) (w 0x69c5e586250f3e 0x1f020cbc78b10fe 0x1dd42838145828a 0x12160a38184834f)) (q (w 0x24c2838aa50f81 0x130e30e88110f16 0x10b42188d231b0d 0x2dd41b783ad003e) (w 0x94c13581a30a8a 0x7e40498507049e 0x211c0eb84c30f1e 0x187c30e87430d22))) (q (q (w 0x65c28e878b00aa 0x7bc567824e83af 0x2044551836b142a 0x154049861d0d22) (w 0x682261c1d70f16 0x68c29f852383d2 0xe8430f826b04a2 0xe74049836706ca)) (q (w 0x1f1a3b0c0550f16 0x141c3bcc7530ef2 0x1e6e0c88793802a 0x1544bc861f0ec2) (w 0x75c261861d0d22 0x94a0ebc1970a3a 0x2d6c67c44c3961a 0xa843e0810512fe)))) (q (q (q (w 0x1ea4283809303f2 0x1543e9878b0f32 0x1d860eb8db30fb6 0x41434f87131151) (w 0x36bc13585070f82 0x24c30f8bb50f32 0x1e2c6d98aad0322 0x14740cb876103ae)) (q (w 0x6742ae419780aa 0x173464d84c50b6e 0x24c24241d78cf2 0x23b234fc7a70efa) (w 0x1f0445584a710c6 0x24c30e88110a0e 0x330c13583a08e27 0x1a443c581a70126))) (q (q (w 0x141c3e087d50c3a 0x1d8602a878b12fe 0x21bc4bf84850f05 0x1e3404982530d1e) (w 0x224c0d687ad0fae 0x75c3b088a70c52 0x65c3c580550a32 0x1c4c18f867883af)) (q (w 0x342218fc1911b5e 0x1d8664d839d0aa6 0x34241d0828b0e25 0x65c0eb831f0ec2) (w 0xc7c1ce878b00aa 0xc7e02a878b032e 0x130a389c7611161 0x26d433483ad10ae))))) (q (q (q (q (w 0x1d6c21b8147030a 0x187c3d687830f1a 0x130e3c580930c52 0x1d860cf83791701) (w 0x1f4c26185cd0b6e 0xfb4139858e8987 0x15a4127835106aa 0x1c3442b8331178e)) (q (w 0x6143328669109a 0x1e0c3c6875b028e 0x9ce3c580930f5a 0x291c68484fb1a05) (w 0x9cc64d86790aa6 0x6340c884c30a1e 0xc7c31487d30e26 0x17fc0cb805503ae))) (q (q (w 0x128442a813a83af 0xa3c44081e71012 0x6341b586cd1702 0x6445da8daf0f16) (w 0x9ce02a81d7155a 0x36ec11d84cf1385 0x75c02a8bb504e6 0x2e5c34d8b8084e7)) (q (w 0x20440c2431f8b9a 0x9cc18f88b087db 0x65c02a81d706d6 0x9ce51d8db083af) (w 0x8dc18fc7b90341 0x1541ce83a117fe 0x2c405584208987 0x4dc07687448163)))) (q (q (q (w 0x291c26b84cb0162 0x16e43e084a10886 0xb744ec88710bee 0xe240ce85d105ae) (w 0x8dc2cb81970986 0x75c02a839d0742 0xb761bd81a08163 0x178c23f8477027d)) (q (w 0x4fc53a813688ff 0xeac1de800a8987 0x16e426b842100be 0x5a423e817117ea) (w 0x150c26180e701c6 0x2ffc30f85b70a32 0x10fc04d847f073a 0xa2c0f381e903c2))) (q (q (w 0xdec10c859705ba 0x1541d08bff073a 0x7e45ad8ac8877b 0x1874408869f034e) (w 0xe741a38db30f16 0x2c40cb8055077a 0x1f4a058c1d71b66 0x179a0cbc7a903f2)) (q (w 0x2c20d3c61d0d22 0x36bc40440b18a0e 0x18744088272877b 0x141c3e080931b66) (w 0x154058818d0322 0xc7a058c1d70f16 0xd9c1d08b9b1b66 0x36d43bc4273873a)))))) (q (q (q (q (q (w 0x36cc4bc81a10516 0x2c413983a11736 0x141c02a878b03ae 0x5046d9866a84e7) (w 0xd9c11780930686 0x1e2c02a83a104e6 0x1e6a139c1d70162 0x2c46d98273031a)) (q (w 0x2c602a861f03ae 0x1df4253814712b1 0x1e9c3eb87570f7e 0x75e3eb86290a0e) (w 0x30ca0a2c1450ee9 0x1e2a139c113141a 0x2d6c375431f9622 0x24c1a387a9032e))) (q (q (w 0x11f63c5805512fe 0x11fe0ce819f051d 0x1ea45ad88371055 0x1f4c23e839b04d6) (w 0x1543c5897f0126 0x75c2798cbe88fb 0xd643ec877d0d3e 0x75e3d387d90efa)) (q (w 0x25b4261cbff0341 0x6441d0839d046e 0x305c0768cba89af 0x135c1c4868d0346) (w 0xe741d0823704d6 0x154058878b0322 0x24c0d3459788fa 0x1e2c0c683a104d6)))) (q (q (q (w 0x7e459841a79b66 0xa5c0d187a90b6f 0x36cc33882fd0602 0x9ac18f45e78126) (w 0x24c2f383470736 0x2c40d38db303ae 0x1e2c23e859700aa 0x5646b68c88834f)) (q (w 0xdac099810f1636 0x27d434741d7916a 0x75c15c8c76863f 0x2ed41b588b50266) (w 0x36ec4378aa283af 0x94461c847d8d1e 0xbf418081a303c2 0x64423f809303ae))) (q (q (w 0xdac5da839d04d6 0x69c02a80b10f16 0xe741b381a083af 0x165e0c8896d1736) (w 0xe822f3c1130f81 0x165c6d9861f0f26 0x29342f3469b92f2 0x78451c8301054a)) (q (w 0x165c1b3828f03d2 0x69c0eb869b12f2 0xa3a152c0550162 0x68c0f0825108fa) (w 0xe7400a85e70602 0x24c34d826b054a 0x187c0d381d70b2e 0x2c602a80b10f16))))) (q (q (q (q (w 0xde40d3cbf90741 0x34320ebc055073a 0x3292152c5070126 0x12842538b950bf6) (w 0x944216850d075a 0x1fac42b88470de2 0x36bc152447d8cd2 0x1f6c6838664854b)) (q (w 0x1e645ad8c9b030a 0x7a415288b10f52 0xe840eb89d90126 0x25fc3c5839d068e) (w 0x2e543e541d780aa 0x1b6c601842d075a 0x35aa2cbc085103a 0x2ffc6d9879916b6))) (q (q (w 0x165c3ac469b8f82 0x7a40f08daf1b66 0x1f0434d81a112da 0xe841ce82370162) (w 0x141c0eb80550f16 0x165e4cd81a083af 0x75c3c587d50f81 0x217a34dc50700aa)) (q (w 0x1f6c0f7867910b2 0x199442688eb0662 0x1ea43cc8b5b030a 0xe6c1a3869b1162) (w 0x75c049818d0162 0x19ba34dc0550f16 0x3464324832f06a2 0x440ea83cf005a)))) (q (q (q (w 0x294128824f044a 0x213432688570146 0x26d40c286650cd2 0x1e643bf875916b6) (w 0x47c34d826b0f52 0x36bc3c58093031a 0x4602a81d70322 0x6440088db30549)) (q (w 0x4602a878b03ae 0x12da052c7fd1575 0xa3c0eaca2f09b6 0x30ac1ce839b0322) (w 0x4402a80b10c3e 0x4f423c8bf483af 0x5040768345026e 0x1f02112c185030e))) (q (q (w 0xc7a152cdb308fa 0x7bc09e824f0942 0x9ac0c3822501da 0x7a40f082a50742) (w 0x36cc1d0826b03ce 0x8966008daf06d6 0x36cc11280150ef1 0x300404989790c3e)) (q (w 0x1e2c058850706d6 0x89602a81d70022 0x133c26d88730c29 0x187c50a8a65067e) (w 0x1e646c987c0854b 0x7bc127868f10de 0x24c2b0861f054a 0xe6c135839d0f16)))))))))) (q (q (q (q (w 0x543e042a58a0e 0xe740ce861f054a 0x75c60082250a0e 0x4602a80b10022) (w 0x61a00ac86104a5 0x32ec3c540a5814a 0x68c17e80ed04d6 0x440d0868d05ae)) (q (w 0x17dc05241d7846e 0xbf4076812d0bce 0x24c0c682df05ae 0x2966d9878b0322) (w 0x89617e897d1a85 0xa961808c971635 0xc7e1f686dd0855 0x22dc1f58b5b0126))) (q (q (w 0x187c6d780a50342 0x75c1d08191031a 0x2c40088d090f16 0x339c3d140a580aa) (w 0x24c6d7842a83af 0x94434786db0322 0xfac11282a50346 0x8bc11d84b71442)) (q (w 0x6441358093051e 0x2941ce89510736 0x44058861f0f16 0x75461c40a580aa) (w 0x22d4615839b0266 0x44058861f014a 0x5a415440a580aa 0x7bc27484a1027e)))) (q (w 0x1bc4127850b0a1a 0x61c33487eb10ae 0x2f7c0768db31b5e 0x9ac0f381e10602) (w 0x6740c6837f0742 0x756600809312ee 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(8,122607761735833),(10,576486593645559822),(18,1071983720074961031),(26,954875282531164297),(30,68723436568605),(39,1049458024551973016),(42,122608432824473),(44,133605092581515),(56,76472122120488911333630093),(61,1121530462466654360),(70,222654258888719),(77,11678122127),(78,9335146994218279608473),(82,122607224815769),(84,8781438404139701903502),(88,128657827152025),(94,139100906021032),(96,17833574498879821769162758),(100,103375628089503363965288518),(117,8671014676765061988487),(132,118477903405421912725274630),(151,5050857310484955500883208381251723),(152,9298262516566905512115),(153,846779546565230738),(154,8781492448434943303822),(161,1116992773347090489),(162,7896044228746360651834),(176,139100905865373),(189,4612104892779514535976),(203,128655343083563),(204,222104838832168),(211,106114952986769),(213,1116998270905163831),(215,316949224306333771650723864590),(220,8590114833),(228,589329584920792334981152489639),(234,39050595831425501861200497043370614831),(235,963872585308356635),(249,32340684347767820887670790),(255,32038452888361113923944458),(267,71939794188743396533059756),(270,589330187723269991831885406374),(273,18438037404183536125165574),(274,100617260572810),(276,47189460052425859839010432891090083866),(278,1639370194860736573),(281,9187528003982458257580),(292,130845172359183),(293,134702188298408),(313,65289927314005407328051336),(314,601709892007997355495731306630),(328,105564995960976),(329,157242377297934),(332,11585118260682304167978),(359,4722929481205940682781),(366,869298644012302493),(399,43985431379982),(403,38687876996188294187540502),(405,7505387856700126030729720984199195),(425,100615380688935),(432,4722884429816101527578),(439,8523413698179507732623),(450,1139539913509281979),(451,41875144472763757057525538908229812372),(463,869298093786661009),(465,1139531665762648237),(471,70374583246870),(475,14462706768234112671750),(478,9664725080),(486,108816532174561988472799270),(490,133605092892873),(493,4503229787093603780879239726940304),(495,16711819465),(502,29058351118),(517,35738087718941),(526,66800826302568819349110920),(527,138554371309709),(543,1712272),(544,157236001628185),(563,139101979648157),(565,176475307458585),(575,99517682008208),(576,8929066404873044705419),(578,157234122432526),(603,1071985917487882413),(605,1441220608355999797),(607,119311441690777),(609,869289297358069913),(619,106113409425553),(634,4575211411229903487004),(641,1823981489793130502),(657,128105185681580),(670,9187519002281500024982),(677,13208413748962376736809),(679,284752506234715910802440798214),(687,9150657044280012767398),(710,4021867631414115401768),(711,4575283464424284061736),(715,1121523315305250988),(731,32340979549720044529565710),(739,1049431081818857606),(740,36272091640008665385730100),(741,921139219441970303187357696050),(749,76473745542053789032677545),(750,9150688575525389566132),(751,9150404801458388541468),(755,100615582834774),(768,2596448037355687254786116669472797),(769,7707632599820903803464735663988808),(781,76473561155696538336854188),(782,3539072),(785,563016481593065532),(790,8590647369),(791,213856219643910),(792,71939720181062681064751242),(793,216055242899462),(794,2139948428184489377798),(795,213308745809960),(796,222652312666118),(797,224851335921670),(798,224853617901608),(799,3449143),(800,211692274780913678),(801,8590688336),(802,3547451),(803,3121439),(805,147885521977350),(807,3514641),(808,3547409),(809,9335174027912148394137),(810,3449113),(811,3514649),(812,3547417),(813,4722830383871055749134),(814,3318043),(815,3416349),(816,3514653),(817,157788509274192),(821,8590147598),(822,2351232),(824,10134487054),(825,220455571390504),(826,3186983),(827,3219821),(828,139104933011672),(829,218258695880776),(832,71335294344913888814252206),(833,16712106073),(835,8781708649255677567146),(837,1139547609419579561),(838,103916131229862),(840,3547439),(842,1918682085339255078928),(843,34456378341592113233592338),(846,297140369993872321539377389615),(847,10552591554739719454767),(848,117659959230487),(850,3547447),(851,136905507012789),(852,36269877760486248263516184),(854,12684107832),(855,32340979549718945017839630),(859,1693419988129865753),(860,1139547057717362845),(862,3088705),(863,38688024574640084908032014),(865,3547457),(866,222656742391880),(867,3099395317538511470598),(868,11806492703664504242205),(869,36573880323514957748928556),(870,8633923006042299809964),(871,224306009833544),(872,139103053611165),(875,576511335207616526),(876,40686628061198),(877,3514703),(879,3187027),(882,3383639),(883,3449175),(884,3514711),(886,869298643475431581),(887,73450877460088965743984778),(889,71938207534540587382702222),(890,120959836307539),(891,106114953126063),(892,8633918497494601515146),(895,3449191),(896,3481959),(902,3416427),(903,3481963),(904,1053958323832209555),(906,1121529913449144499),(908,70373106745400),(909,133606300901530),(910,287236849347309189185243791398),(911,3449203),(913,121510599155912),(915,9298276039463032750258),(917,4722911482202406191160),(918,9335174026261874442440),(919,1842129483595890698),(920,1842040971433844776),(922,3121280),(923,3210111812980367835146),(925,70373106745392),(926,1139540463063752892),(927,576529479565672540),(928,3440768),(929,3473536),(931,195164521971718),(944,1139544861848379573),(947,8120926288),(956,9298122869241442992214),(960,11678179456),(963,819750799357165583),(964,98967926169768),(981,1139516821281800360),(1002,7121168376113123745839),(1011,133605160050886),(1012,14832836817),(1013,3383583),(1014,2629919),(1015,21542158358),(1016,2941231),(1017,1071986469458231435),(1018,16644243545),(1019,3449209),(1020,1094503917571219657),(1021,3383599),(1022,2892063),(1023,576509136183934990),(1024,3383424),(1025,576493741612089370),(1026,576527280542253112),(1027,2891904),(1028,8590655568),(1029,4722884455657577693222),(1030,38688024574640084908064782),(1031,119311240405195),(1032,3547423),(1033,1058448728514674830),(1034,11142297321521979711530),(1035,108203104088588605979025455),(1036,100617059246215),(1037,1094478076094898346),(1038,3506304),(1039,1292559484488859662),(1040,85766269542459),(1041,100617260572819),(1042,12281339927),(1043,8191322754810400415879),(1044,92919940562998),(1045,11142315338119512449038),(1046,1094477525801844870),(1047,11437526296992653131814),(1048,7933005284633293947047),(1049,1062978716488294539),(1050,8523395679932774670486),(1051,20334198798),(1052,157233853964302),(1053,8781695141208057634991),(1054,136904768675993),(1055,1139547611231568050),(1056,4722659249833994534926),(1057,3514721),(1058,2892097),(1059,3481935),(1060,31133049948863736691679246),(1061,10537361542),(1062,3416379),(1063,2580767),(1064,162183602864200),(1065,3099395317540793450536),(1066,10134487087),(1067,3481903),(1069,4464634531777360658488),(1070,47833453641753),(1074,1139516820342284448),(1075,16980353224),(1076,1117010367546597430),(1077,188572150399041),(1078,3416445),(1079,3514655),(1080,136905573982361),(1082,213310893555784),(1083,103366643761291),(1084,106115422896301),(1085,1572993),(1086,1139516821147631770),(1088,134702188167317),(1089,999917878961684627),(1090,8781708627814328426662),(1091,1062978718233223343),(1092,1139547611231699122),(1093,1139547611231748312),(1094,2744607),(1095,28454338574),(1096,138548934615101),(1098,8818412965877379375279),(1099,396364600662237198),(1100,8154433764212744593544),(1101,8523265060698026549423),(1102,1044962120432017583),(1103,1040432130981970062),(1104,1134992872366907451),(1105,116560246309013),(1106,7563885732483294199948),(1108,216198623187353614),(1110,1035930179346415643),(1111,8590114830),(1112,2031745),(1113,869297544702107818),(1114,102816619372691),(1116,94905289007684416478355482),(1117,122608432103488),(1118,1418697662014439474),(1119,842261651407437968),(1121,118211661627592),(1122,15200693644016407478328),(1123,106115020251296),(1124,1918659564040838266886),(1125,113643749955256794804297784),(1126,13208332681418425950255),(1127,3416435),(1128,11142315338119445266446),(1129,977373487780929670),(1130,100616455241779),(1131,999920077649698963),(1132,1116976274834137143),(1133,14020102025498824900637),(1134,1071985919098314891),(1135,8670987630975357599883),(1136,792358097817877920941605396536),(1137,1139532765609935048),(1138,999917328333758611),(1139,1139531664621740211),(1140,1071960626908471438),(1141,11585073225236054728730),(1142,8120893520),(1143,1103514963975757970),(1144,8781438401940410212494),(1145,4722848401019082522671),(1146,1099011915781652655),(1147,1139544860908855483),(1151,133605092835482),(1152,7084252354570109820987),(1153,999917328870465671),(1154,121510599164104),(1155,864790646137094288),(1156,15906463915),(1157,1053964373361049804),(1158,7084401006900703273116),(1159,113643749955257344492765209),(1160,13208990271837423026246),(1161,1914056233065988110),(1162,16040878255),(1163,17833685210871661313736710),(1164,136355885326525),(1165,16712106089),(1166,13208990287230585815078),(1167,1094477526070542490),(1168,869297544030929050),(1169,12953428128),(1170,1121530462131003561),(1172,100613904269359),(1173,119311374540934),(1174,1094496769738989718),(1175,1139539913240846490),(1176,70373106712624),(1177,1094498969164882074),(1178,999917328870744214),(1180,122059885224090),(1181,851278746333962378),(1182,515043509127709532471063355532),(1183,1094498968359362743),(1184,100617461874835),(1185,563016481593032760),(1186,8590688344),(1187,1292566082363932698),(1188,1441220604597829661),(1189,186368428949510),(1190,109412682498185),(1192,106115489833113),(1193,134702725243050),(1194,576509136183967766),(1195,576509136183967758),(1196,70374649970705),(1197,157234122432534),(1198,8590319642),(1199,1139541563380875469),(1200,73450582312183786861117594),(1201,1071985919098437771),(1203,61057026490673648194666635),(1204,8966176068551893532811),(1205,193522637414473),(1206,106114214789265),(1207,14832107608),(1208,576509136654090262),(1209,3408000),(1210,70377133506589),(1211,100616656593031),(1212,106115422724249),(1214,12282380423),(1216,576509136654090295),(1217,576493191252230170),(1218,8486502191785355919560),(1220,576491542320398358),(1221,4722911466257004249113),(1222,1094496769738989703),(1223,102814740267142),(1224,23689641998),(1225,1035928531555958952),(1226,157236001693722),(1227,133604824416456),(1228,133605830877331),(1229,136904701575337),(1231,136905573966035),(1232,8781695141208057888968),(1233,1139547611231781084),(1234,1139547611231781064),(1235,128108541313191),(1236,8929264565456209346729),(1237,1121529911972389045),(1238,9298276039463033012434),(1239,544999333566283856),(1240,108816532174561988473061446),(1241,576511335207616529),(1242,43985162944529),(1243,999914579554689163),(1244,139104932831445),(1245,1396163716999209010),(1246,869297544366366874),(1247,19193348113),(1248,193519952724033),(1249,1139540462862344379),(1250,100617260769449),(1251,103371348922259823850119190),(1252,8523395679382683443335),(1253,8590147606),(1254,9298230999068712870090),(1255,999917878962077719),(1256,8781442908838840983698),(1257,963872585039691799),(1258,198463056855046),(1259,3874275662226906251304),(1260,869290396869722256),(1261,139104932790485),(1262,157240565358647),(1263,13651712129613700161634),(1264,14161469587),(1265,999917328870269063),(1266,747788930603469424215170867214),(1267,9187550532427432255689),(1268,12619077197077225750535),(1269,1139544311555612853),(1270,127005875314838),(1271,183624683593798),(1272,1425423),(1273,8744815161660094955674),(1275,12323911287394498347078),(1276,62871706699349633019265160),(1277,999917878961684551),(1278,544986136809275417),(1279,1949911),(1281,1094492920508293259),(1282,8966117537701804040345),(1283,224851335962630),(1284,15772475614),(1285,1058467972988231819),(1287,183632065593358),(1289,76473192009122789901680778),(1290,1139516821147566234),(1291,103366643826845),(1292,8523395679932774801543),(1293,1089975025887764626),(1294,8929066404872709161106),(1295,8191327264457543041159),(1296,1062978719642370187),(1297,1058449279075721355),(1298,63475173277808086433841299),(1299,8929224051753341321418),(1300,68723839295536),(1301,1540347076943732806),(1302,70729097265498520244568235),(1303,1058452027854921882),(1304,1666466566462398514),(1305,1666447872617250931),(1306,122060555894859),(1307,8634076146573316931722),(1308,133603213631654),(1310,14832697501),(1311,1826902),(1312,1540294300318351379),(1313,136903762043084),(1314,626468995172747323093038760091),(1315,136903761952921),(1316,224306613780509),(1318,1135043456009371735),(1319,9298280542512233480372),(1320,136904701575369),(1321,11806492736650255753272),(1322,75264155666690598900261017),(1323,1094496770006950035),(1324,1441220604597854256),(1325,1139540462862344349),(1326,139104932921525),(1327,1139539913106481325),(1328,1139547609687875765),(1329,562985691509047338),(1330,8929070911221921120426),(1331,1090000867967975594),(1332,3911052058430999183366),(1333,576524531696156754),(1336,10402922518),(1337,1139539913106366621),(1338,119311374540951),(1339,136905506881717),(1340,139104597278893),(1341,157233853972505),(1342,1067481769447145644),(1343,1139547611231625431),(1344,515041091276016255618669183112),(1345,127005875159175),(1346,127005875183751),(1347,175926223011896),(1348,193528878596176),(1349,53199119357155448965939336),(1350,106115422879917),(1351,8966153550553756844200),(1352,1139547611231731889),(1353,1139544861915447469),(1354,1842129483596013582),(1355,100617059377302),(1356,134702725243034),(1357,999910181373714586),(1358,76473708738656327737770163),(1359,869291495575978128),(1360,14020088512500852293692),(1361,19194404878),(1362,157236001693710),(1363,6368958884011645846577117779017768),(1364,106115489833105),(1365,999920077649633427),(1366,139101174456480),(1367,1094503914618151051),(1368,8966117537701804040339),(1369,1121529913046376658),(1370,1121529913046393045),(1371,851282596369686674),(1372,1094477525197996179),(1374,136905574113449),(1376,76473708765685620539818156),(1378,139104932790453),(1379,252231819058159630),(1380,576493741612023834),(1381,1950089428668301334),(1382,1139544858761240749),(1385,1135044011537268916),(1387,116009685147786),(1388,846779546028163211),(1389,1058448728716075162),(1390,224854087524358),(1391,14020966716625669070901),(1392,1747432393037717551),(1393,11806492703664504217625),(1394,1819489987075645487),(1395,102816485294234),(1396,106115422830749),(1397,133605831155925),(1398,8781442908838572466311),(1399,1058449279075868826),(1400,1094503917571219669),(1401,1139544860908757171),(1402,122060556288147),(1403,1094478076094881962),(1404,106115020095645),(1405,1094478076094660755),(1406,3506241),(1407,70427603630808318149271692),(1408,9335174031210683580598),(1409,1121529913046163637),(1410,8671010152272834715817),(1411,103366643761299),(1412,226513958994012),(1413,1139532765609918618),(1416,824229103774588942),(1417,1103514961828012178),(1419,1040449725516693654),(1420,6899906535768877908119),(1421,98416425255046),(1422,114852675792886373519163437),(1423,8486502191235264069766),(1424,8486502191231237513350),(1425,133605831139506),(1426,133605831139509),(1427,8966135551548611543186),(1428,4362567728),(1429,127005875363990),(1430,73147133372170714242826386),(1431,138554371711148),(1433,1040449725651321031),(1434,8929061901823508660370),(1435,599232499111764944048062873734),(1436,1878064824006098994),(1437,576487143736950822),(1438,11437499272096421175334),(1439,1049460773398061206),(1440,134706416558269),(1441,8670987650218824384666),(1442,8523395679932774949014),(1443,599230082293228958457462407307),(1444,1089992620221554834),(1445,13651113095330943262770),(1446,1071985919098724522),(1447,1035945571703447574),(1448,1504258906229702670),(1449,8590319638),(1451,138548935131224),(1452,1540279456911474743),(1453,12483526683),(1454,1585337445967921181),(1455,134156727894231),(1456,1504328725218017294),(1457,130307833036971),(1458,1058442130840731787),(1459,579413066993516285054074077322),(1460,8781496958631842013354),(1461,8781492448984833540251),(1462,9335169527061367193780),(1463,824256600088977543),(1465,102816283992218),(1466,8781690634858845749382),(1467,8966189605742276296870),(1468,8966189605742343676070),(1470,76473487157030168680571050),(1471,76473560948512811589664939),(1472,1139544861848338604),(1473,71937949244090909535092874),(1474,9335124487216131694765),(1475,1139539913509036205),(1476,8781492448434943377550),(1477,1116978479696125980),(1478,73450730043779953600913542),(1479,1053964372689502346),(1480,968374537145409671),(1482,1058473471284658342),(1483,1139547611231781052),(1484,1094492917286953099),(1485,106115422920864),(1486,8781708649256550097071),(1487,67103352950441142543122578),(1488,8781442908838773792903),(1489,1071983717189550255),(1490,100616455061551),(1491,8781654582419776725158),(1492,128108541452455),(1493,136905574105255),(1494,9298280542513172742311),(1495,1058467972987986059),(1496,134705611301043),(1497,139100771664029),(1498,139101174456496),(1499,1139532212565377168),(1500,914332989407846546),(1501,1139547610761617589),(1502,6174736449),(1503,10402922543),(1504,139104597115068),(1505,999920077649698973),(1506,1139544860908757149),(1508,9187550532427431927977),(1509,16913465473),(1510,136353804386393),(1511,134702456807590),(1512,106114617516192),(1513,1089987120784113843),(1514,134704335896755),(1515,128108541386920),(1516,8597218688323234226386),(1517,139101174358189),(1518,1071953480082833547),(1519,1089973376687440038),(1520,15772401839),(1521,118761685827734),(1522,4807475826508591366795195292188810),(1524,1071984816164249742),(1525,1121518367436062921),(1526,127557711364185),(1527,6936818041062713122950),(1528,15503966383),(1529,122059884806237),(1531,869293696008683665),(1532,106114953126033),(1534,19193520154),(1535,106115020071065),(1536,106114214731921),(1538,102265051635847),(1539,13208386729564038815782),(1540,1932114617275449373),(1541,138548129792081),(1542,85771571306524),(1543,1612345848116207654),(1544,842273747042107549),(1545,599232499111751435999570624679),(1546,1135033558256771143),(1547,103916131229846),(1548,12282093703),(1549,1121530459916198055),(1550,1121530459916198038),(1551,1121523862846480534),(1552,9298230999068712468650),(1553,869293696008708268),(1554,8781442908838572515472),(1555,1049431082355728518),(1556,995384038738034832),(1557,106115557187752),(1558,8228225254555254980759),(1559,846779546229465235),(1560,70729281732942006387622062),(1561,118209782366361),(1562,5111781311830583937523975525310631),(1563,8966153550553756868782),(1564,842273747646120104),(1565,106115422871725),(1566,1135041812513841332),(1567,138554706436213),(1568,869298093920968871),(1569,106115489980585),(1570,1058449279075877039),(1571,224852074258438),(1573,1841985993033531402),(1574,999920077112828061),(1575,8929246551057699864745),(1576,1932092074401251350),(1577,102816283967627),(1578,6899906535768945041562),(1579,7121285486199533084817),(1580,842270998262898835),(1581,102816619511955),(1582,133603213631623),(1583,842273747176325270),(1584,1950159247186976782),(1585,9335169510015715664027),(1586,8191349782456284315798),(1587,1117012018828206232),(1588,9335151513211942437019),(1589,1099011915781955759),(1591,9298262511619103187123),(1592,8781474434036232470663),(1593,3431418685473402716189),(1594,846779546565165203),(1595,76473708765685620539818161),(1596,626472622208496606211506397364),(1597,9298230999068712509610),(1598,122059884806219),(1599,118209782366355),(1600,127005875388591),(1601,122056126210131),(1602,1040434330542112918),(1605,118209782268039),(1606,9298280542513239851177),(1607,11437499272096421175318),(1608,1139513522210095258),(1609,846779546028318867),(1610,100617462005907),(1612,977369640295653520),(1613,139104933011688),(1614,1139516821147631786),(1616,139101174407328),(1617,1630433370859986986),(1619,133605092442262),(1620,23689814038),(1621,183623408468015),(1622,1504258906229653551),(1623,1396163716999208998),(1624,1288061932712206361),(1625,166029477404710),(1626,11806492703664571342873),(1627,11437247068317056942099),(1628,1819518574713471015),(1629,26391433494550),(1630,19193520150),(1631,10589552564993631420476),(1632,105562780344367),(1634,576527277119430704),(1635,869298093920878737),(1636,157233317101585),(1637,222659493994568),(1638,1441218405574606873),(1639,224308761436232),(1640,837770148085809267),(1642,846779546430816403),(1643,10847144907794660253719),(1644,129206240559238),(1645,8781690634858845749399),(1646,129205234262155),(1647,8781708621766947094667),(1648,1914089222441812010),(1649,963856090553622614),(1650,213858971246598),(1652,7261402250730260869058943500255270),(1653,8590688273),(1654,1292624905967648790),(1655,106114617417881),(1656,1071953480082833423),(1657,106114684526737),(1658,4612104892778641981480),(1659,792729753094307879),(1661,19647221518752543628550150),(1662,213858702778378),(1663,136904768585881),(1664,1414163272303001629),(1665,1139547611231649980),(1666,576511335207223313),(1668,139101174472872),(1669,157233853874183),(1671,38690238179429178918953002),(1672,767614100285683728870908674075),(1673,2029376059480614297610),(1674,2176950012070290743302),(1675,76171255918311389604970666),(1677,9335174031210683621558),(1678,110025605586145804856688682),(1679,1139547611231387805),(1680,1360184397399375886),(1682,9335174031760305217724),(1683,11142099159290017587238),(1684,747754473302466325815465656343),(1686,37480722140559335242153990),(1687,1089998668676251814),(1688,224854087524367),(1689,4362567736),(1690,73451025250240728497700998),(1691,37782363281649782474809391),(1692,8966153548354599370920),(1694,9298280542513172734119),(1695,139104060145821),(1696,76169411027718040785748122),(1697,824242854582894726),(1698,1139547610358915240),(1699,139104932905141),(1700,7969898747490334834833),(1701,70372703985693),(1702,1612380482799722566),(1703,136904701452441),(1704,576519582752784426),(1705,4722884455657577725994),(1706,123323642009937538569273382),(1707,8929061901823508865193),(1708,12282282007),(1709,6899906540717217251478),(1710,12282150951),(1711,42041886293353041827052630464945422550),(1713,118209782161459),(1714,157236001693713),(1716,16643727447),(1719,8781654582419776725127),(1720,8120893457),(1722,11807051200050707832888),(1723,9597616150),(1724,842269349062525062),(1726,157236001693743),(1727,9334894775044209442970),(1728,770141377353924622),(1734,9187550532425552830630),(1735,73148129617964379319517330),(1736,11677990934),(1738,3209981193196400885774),(1745,14314966166514163875880),(1746,1121515068699803817),(1748,261224173362364431),(1749,1121530458439622807),(1751,1179729),(1753,2064513),(1757,106115422855322),(1760,106114953125934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569703,get4 s2569703 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569703 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18342c889970b71 0x187c2c285810a36 0xf141f48cd91b02 0x4ac0d181e5037e) (w 0xbec076810b025a 0xa96283897705fa 0x10041f8867b0da5 0x36bc04982a98856)) (q (w 0x143423282a8879f 0x1fac42386f10a16 0x2c6c01d81870cd2 0x7b44588559078e) (w 0x4b409582750bb6 0x15841808bdf01da 0x36bc0498977033a 0x10b41e583ce8257))) (q (q (w 0x14342328daf0126 0x160432988b10a16 0x7bc21583eb0096 0x19a436e885704a6) (w 0x2d6c0c283ed1322 0x36bc04985610c3e 0x24c152812b0346 0x6740cd83890a0e)) (q (w 0x75460083a1087e 0x15405880110f16 0x9d45a7404b814a 0xc045ef80ed0257) (w 0x2c4283804b03c2 0x2946008977033a 0x12e02a80110f16 0x2f7c07681130255)))) (q (q (q (w 0x12c1cd81e10602 0x25dc0ce80b10f16 0x15400880a51802 0xe6c19a8c208097) (w 0xae40f0851b176a 0x44c619830113da 0x17a095c19b0c3e 0x56410a8a21083e)) (q (w 0x33640cd836b0016 0x1f020eac977116a 0x1bc428682159ad2 0x36bc04981870fd6) (w 0x4b42fd88b10f16 0x7a40f0830101da 0x4ac0ea839d0736 0x294600809b0096))) (q (q (w 0x4602a80b10022 0x12e0cf85d51701 0x185202ac12d0601 0x2c62ec80a580f6) (w 0x6fc2a98c9b17bd 0x3dc5ad89ca8257 0x91400881d58ed6 0x75c5fe42758f82)) (q (w 0x9d61b58274854b 0x315c17e8c2f0265 0x7543e041338736 0x9d41ce81930266) (w 0x1f2a099c2450022 0x141c09941d58766 0x2c628380b08267 0x1eb213ac18f073d))))) (q (q (q (q (w 0x59c30b42a9896a 0xe6c1358928873f 0x4ce099837f0797 0x1d9433684411175) (w 0x9140088133079f 0xfb66d7850c8267 0x1dc2154c2a90ec5 0x141c5e6441f8882)) (q (w 0x11f628382a488cb 0x15662838ce30f8d 0x142437d881108f9 0x11043af464d8ab2) (w 0x914008841f09e6 0x61a20fc5090cda 0x13cc3bf46538102 0x19ee284866f8fbe))) (q (q (w 0xfea34dccc90ea5 0x3542cd84e5042e 0x1ec1d4846d0012 0x154424984c70236) (w 0x25f42fb85f50a5e 0xb7c34682fd1326 0x85e30f819f05ae 0x11b63b584a90f81)) (q (w 0x91400886d38a0e 0x51c3b146dd8cf6 0x11f45fe84410ebe 0x4436e86fb1022) (w 0x6841e5837b048a 0xf2c1228011042e 0x119420f864c842f 0x107e40382450022)))) (q (q (q (w 0x107a23ec3cb06ee 0x85c23e81a106f6 0x85e1e58c2b0796 0x1f4a20fc28b19e5) (w 0x13944e98cd90b6e 0x2f5415d816f0a0e 0xa5c2fa8ad30742 0x68c0f281bd03c2)) (q (w 0x504076830105fa 0x9140088bfd030e 0x24c1b4819d068e 0xf2c1f686fb1022) (w 0x139223ec217083e 0x223c6d78847141e 0x5bc0b280ed17aa 0x7941d0830105f6))) (q (q (w 0x12842fb85fb03d2 0x24c1e5836908fa 0xfb20b2c217083e 0x5942328217083e) (w 0x59640382450022 0x7840f48a3915a5 0x34f4180416f833a 0x11b40b28b56842f)) (q (w 0x59612280110a0e 0xf3a1e5c7f50a11 0x914008813302ca 0x272c37389c68267) (w 0x1ffa0b2c0f70e82 0x2aa21e7c0931b5e 0x29e43d543ed86fe 0x131a23ec5cd1a06)))))) (q (q (q (q (q (w 0x326c33c8aeb0aae 0x24fc2bb86ee8b6f 0x244f080d51572 0x13a40b245778236) (w 0x4cc0b2c4a9128a 0x34fc0c9464d871a 0x1b761cd82890476 0x315c4c946eb873a)) (q (w 0x1c4e0ce8c4e8ddf 0x2c7a3a2c28b079d 0x1d4e180849f0056 0x13a40c187fd0795) (w 0x16ea3b2c4dd0282 0x1c5229cc2fb0a72 0x14c43f347158a56 0x14ec24f477d8bf6))) (q (q (w 0x12542a0453b8602 0x2d7c3be85f105ee 0x1c5622985390e2a 0x142a3b2c76509cd) (w 0x1df60a084e91322 0x1f023c6c4e709ba 0x2c243f347938c9a 0x2fac0c183c30fd6)) (q (w 0x13743b2814109d2 0x45c08a8cd911fe 0x114c504875301da 0x13a465483ca8f37) (w 0x1d9458d805b09c2 0x14ec29c80ed0e2a 0x91431085a31392 0xe34099879b08a6)))) (q (q (q (w 0x64a29cc11f0f26 0xe241ce839b0516 0xe6a38ac19b033a 0x8342c1823f0476) (w 0xe6c11c817c841b 0x8f41cd476586f6 0x64a11ec289016e 0x14c424c47938eca)) (q (w 0xdec13a479b8bf6 0x1eae5ea85f484eb 0x1c561458cf30e29 0x1ee6154895b1715) (w 0x63c3dfc6ed0739 0x30d417d47c384ea 0xae417e47c9833a 0x45408b800a8f9b))) (q (q (w 0x64c1bb839a8fc3 0x1f8e0cf89d9051e 0x201e1c681331411 0x1fd242cc37b0dd9) (w 0x307c569485f823e 0x34f4299862090c3 0x4cc17e830110c2 0xf43c14861871a)) (q (w 0x8f2431c7ad0fca 0x13241d481a1087a 0x127c24d894d1062 0xb1400480df013e) (w 0x250c3ed423d85fa 0x210c33d44c98fbe 0x63c1358cb30d1e 0xbf416b839d0736))))) (q (q (q (q (w 0x2cd433dc2450fc6 0xac3e0849d0942 0x68c40381cb000e 0xe340998245174a) (w 0x47c326853910aa 0x218442f83bc8fc7 0x218a403c53910aa 0x8f433d84b50f86)) (q (w 0xc0414b81a3038e 0x1f041c6813305fa 0x14e442a8861048a 0x19ee403811f0c9a) (w 0xe6c13581971675 0x72c00382c505ae 0x91417e83010346 0x14e442a87e30cf6))) (q (q (w 0x18bc21a88748cf7 0x1f8e20387df09d6 0x1a4412980470309 0x21c40e861d10de) (w 0x3bc07987e31aba 0x21e5a98809128a 0x21a3f1c19d1351 0x278424d408790aa)) (q (w 0x20445780ed166e 0x7945f685fb0eb6 0x6741228bdf037a 0x12d438a84a10fc6) (w 0xe34099867b010e 0x30c2043c539023e 0x315c546467b8556 0x14cc56948079872)))) (q (q (q (w 0x20c650486210cf6 0x217e40388790341 0xda43488d210735 0x276428681930df6) (w 0x218612280931b5e 0xbf418081a3100e 0x21ce08f808710aa 0xbea264c4c90fb9)) (q (w 0x85c4c9487f900e 0xe9c1f18a4e842f 0x264c1558ad30aba 0x66c42a8c84911f) (w 0x2d0c66c8d169127 0xcd419b86210b46 0x6f40f082b70736 0x4cc42a830105fa))) (q (q (w 0x91428d819b071a 0x14e404388731126 0xffc02486c690e7 0x12741d6842f085a) (w 0x3b407780f3030a 0x12bc2508b530126 0x1b6c08f8bcd0966 0x1f02363c81d10de)) (q (w 0x19ec2f084710f36 0x28242fb82450c42 0x1f74250838d0266 0x21cc25a80870a72) (w 0x223c363479b8c9a 0xe3409982450f36 0x1e6e43980870a72 0x224e250899b0fb9))))))) (q (q (q (q (q (q (w 0x2d0419b847109c1 0x2eb41cd85e105f6 0xe34099816f0bee 0x224c363819d0942) (w 0x21c43984b50f36 0x21e1c681330a72 0x2312238c4530ea5 0xde447345e19002)) (q (w 0x114c29d46c7858a 0x21ce5668b808f37 0x127a449c37d1525 0x2eaa453c49b18ce) (w 0x14cc3d548ab8b9a 0x4cc3e086210a76 0xc0417e864d071a 0xde430d453b90aa))) (q (q (w 0x1e4c4ec461b833e 0xb140d0823d01b6 0x11dc23c84750c36 0x282424d88a70752) (w 0xc040e382fd0fc6 0x2f543b082c4847b 0xbf429d823d01be 0x215429c811f048a)) (q (w 0x4cc0438a090f82 0x188211ec64d071a 0x13405b44798b46 0x2c66c84e300a6) (w 0xbec4c981e303c2 0x143427484310d8e 0x32f43f586f10a12 0x3b408b8115079e)))) (q (q (q (w 0x14ee1c68133048a 0x1d4c4f0896f0d8d 0xe34099853b05fa 0x4cc12284790a77) (w 0x1774449461b871a 0x1f022eec37d0b26 0x1c162461b8c36 0x2f7c0f281cb1326)) (q (w 0x1fd42fd85f70bb2 0x47c122861b0942 0x8f429c80870c9a 0xf3c145885e847b) (w 0x4cc504867b01da 0x321230dc245071a 0xdac1cd861b0dd6 0x31540b389c28c37))) (q (q (w 0x30e40c9822f0476 0x17ec29982fb10fe 0xdac1cd839d1336 0x19ec30d84a118f2) (w 0x4cc1228a090c42 0x218230dc36b071a 0xc0462b81a303c2 0xa2c377464d85fa)) (q (w 0x2ed432680ed079e 0x28ba326c61b048a 0x30e40c98a5f02ce 0x17ec0f4899318ae) (w 0x1b1e1b5839b073a 0xbf418081e11871 0x1b1c3fa46eb976a 0x193425086210b46))))) (q (q (q (q (w 0xe3409982450c36 0x14e4043823d023e 0x8f660486b4810f 0x1aba29cc0870ed5) (w 0x1dfc3ac83590102 0x1f7c3d487d316b6 0xe6c1ce826b0322 0x2ffc16e461b92a2)) (q (w 0x1dfc11e88b88c9b 0x1ea43e9864d16b6 0x282429c861b0fbe 0x24aa11ec38d0266) (w 0x186a24ac029092a 0x186e1c681331412 0xe240c687450741 0xc04076876b0c36))) (q (q (w 0x8f40ce819b037e 0x8ec147423d810e 0x1ea401e877e8c37 0xe241cc46af8fbe) (w 0x1a6e0eb869a8733 0xb765ff82dd12a1 0x2502363c7c30ebd 0x44c1ed46ef8216)) (q (w 0x11fc16f839a87b7 0xdc16c813a8e8b 0x11cc4514793858a 0x44c619849b0272) (w 0x2d4c2998d5888e7 0x8f425085fb0c42 0x9ca3d5c38d0266 0xf6c1dc818d006e)))) (q (q (q (w 0xc0424e844f037e 0x1f040898a190936 0x12843ee84a70ed6 0x9ce25387c0806f) (w 0x135c1edc4730429 0x4cc01b85390322 0x8f42508087071a 0x37c3c940378f56)) (q (w 0x286424e849b0772 0x129c3e081131866 0x1f8c25087dd0ed6 0xf6c3f182dc88e7) (w 0xdc239876b0322 0x4cc11e84a10f56 0xf3a01bc087071a 0xe840f0830101da))) (q (q (w 0x61211ec18d05ba 0x143437d881116b6 0x36bc049823d07b7 0xb740f483a088e7) (w 0x2fcc2854793831a 0x8343f5805b0de2 0x3b40878b1b197a 0x2ec444083e70276)) (q (w 0x264c0d0855d17aa 0x1e4c53b85f71b5e 0x4cc23984a10bf6 0xdc29c8245071a) (w 0x7a41c4839a80b7 0x29dc3c9805b0336 0x14e423984a10bf6 0x8365d68bde80b7)))))) (q (q (q (q (q (w 0x1d1410b8dab13b1 0x14e402d820d033a 0x1b1a02dc037048a 0x1c544c98297007a) (w 0x264a10bc7630ee2 0xa24326838905ae 0x6441d0839d0516 0x21c122805b042e)) (q (w 0x37c59b405b806e 0x127424d83010056 0x14e2015c1131866 0x15bc02f4217847a) (w 0xfa41d583f70842 0x39c0b88169078a 0x226409f81131636 0x7840f3830105f6))) (q (q (w 0x10fc04d897703d2 0x18844a889d90742 0x4cc10b84a1031a 0x91401b8539071a) (w 0x24c6d783da82d3 0xa5c357421782d2 0xdc11ec2451326 0xa5c253886287b7)) (q (w 0x78418082fb0bce 0x6740cd83890736 0x5a402d853907b6 0x20944ad405b842e) (w 0x1efa0b4c75f007a 0x5a40c782750e2a 0x1d8c3b8881d10de 0xe220b4c05b010e)))) (q (q (q (w 0xe84491828b1a72 0xa2c1cc4217873a 0x85a13ac19d0336 0x64401b824509ae) (w 0x2f7a10bc05b02d2 0x25b41ccc9931826 0xe621edc19117fe 0xf9e13a8993118e)) (q (w 0x5a40c8821707b6 0x16e02d8037048a 0x194c3a788f30ead 0x3b414b881d10de) (w 0xd1c0f0830105f6 0xb740c689510742 0x85e15781a082d3 0x5a216ec2451326))) (q (q (w 0x16e29c805b09ae 0x1d620b4c037047a 0x3b4457823d8102 0xe241cd81e10602) (w 0x16c0b4819d0336 0xe8411b82dc82d3 0x64413a8191073a 0x14e401b805b02d2)) (q (w 0x1f4c61f8b4a84eb 0x6441f342dd8fb6 0x14e413a805b02d2 0x295201bc037048a) (w 0x25443b5405b8982 0x5a6043803706fe 0x1d8c0b48d4b0ebd 0x1541d04275810e))))) (q (q (q (q (w 0x15633c8a911156 0x11f21edc11308e1 0x1542a9855110ce 0x44c3cd40559936) (w 0x9d402a87dc87cf 0xf9c3104055806e 0xa5c0d18d2887cf 0x1a4417e83010d3e)) (q (w 0x207430e80ed10de 0xf9c0a2842196a6 0x9d40b482451412 0x36ba0a2c38d0266) (w 0x20241d0892317ee 0xabc15284a70faa 0x2074076886f05fa 0x15413a816916a6))) (q (q (w 0x9d41c6813307b6 0x5a42104055828a 0x5161c681331412 0x248c1bc81e10341) (w 0x1a6a152c39d0742 0xc0415281910faa 0x20745a9886f01da 0x5a601b827502d2)) (q (w 0xae01584a10a75 0x9d20a2c1450f51 0x91402a81450056 0x5a41c68133006e) (w 0x4cc12284788057 0xae0a2802b071a 0x282443c867b0341 0xde51c81bf0572)))) (q (q (q (w 0xac12288311749 0xdc3ee838d0266 0x9141c681330056 0x1f24557800a806f) (w 0x7941d0812d0bf6 0x2a3c61b88b505fa 0x91415c8a3918ba 0x1560158539006e)) (q (w 0x17dc477813109c1 0xc0419b812d0226 0x2eb41cd83a105f6 0x22d4447819d02de) (w 0xac1c68133048a 0xdc29c80550fba 0x1d240408b10806f 0xe741cd818f04d6))) (q (q (w 0x156043802b06d2 0x13cc40086f10795 0x1dc42f280550ebe 0x248a02ac037010e) (w 0x20d40d087790322 0x129c2f38301037e 0x25e433d8b570942 0x2824122803700aa)) (q (w 0x2061c681330056 0x6442f384a7079d 0x30dc17e83a101da 0x20401b82450572) (w 0x61201bc02b00aa 0x8bc4908141047a 0x21bc0d08a8d100e 0x9144c982ab103a)))))))) (q (q (q (q (q (q (q (w 0x166a043c0810056 0xcd419b85831686 0xbf418081e10736 0x4cc66c88550336) (w 0x20401b851b071a 0x21c4bb802b116a 0x20412285a300aa 0xde1c681330c42)) (q (w 0x2d5a02ac837049d 0x1df450a408184e6 0x36bc049822f1386 0x2ed4122828f0c36) (w 0x168a043c02b006e 0x1e320a2c4d514ce 0x28546d7809318c6 0x2db463b856f0ada))) (q (q (w 0x1bac17d812d0bf6 0x6741b5839d0c42 0x78451c81e90336 0x21c1c681330a72) (w 0x21e01b802b176a 0x504099c09300a9 0x315c64e834103de 0xdac5da826b010e)) (q (w 0x3032015c0370056 0xe201bcc0b09e6 0x21e05980b907c2 0x2632059c1eb184d) (w 0x168441d41698a0e 0x9d630f8d6e84e7 0x3232152c19f0bb9 0xaac4b043cf833a)))) (q (q (q (w 0xf8631288da87b7 0x2e9a1f3c5a11745 0x189416744218c3e 0x11c626a8342859f) (w 0x25aa239c625197d 0x6742ed44798c52 0x4ae0ce812a88fb 0x291226bc62b1989)) (q (w 0x4b409745398b22 0x14ee45981a0825f 0xb763ee82dd0f95 0x116c23783a9146d) (w 0x30fc487456f971e 0x176e3b587dd0f82 0x131a2eec2350341 0x11fc1cd45e78bae))) (q (q (w 0x86a329c3790c9b 0x2f4c3a9469b845e 0x5544de469f85fa 0x137415d8bb88d5f) (w 0x256a363c5bb09c2 0x211c5a8471581ee 0x1d5e2218bc28ea7 0x8dc1b2816f0341)) (q (w 0x1de611f8c2082df 0x1df60db859f1109 0x157a3c6c2b70015 0x14ea3c9c1c30b42) (w 0x129c3d1453b8422 0x1dac38a877e8f37 0x51c60a885c8f47 0x1f1c3c287710f5e))))) (q (q (q (q (w 0x1efe2cf857e8f57 0x1ea23e1c25b0c41 0x1daa3d1c7c10f46 0x2020b2c7c102ca) (w 0x2060b287dd031a 0xe74141827f0dd9 0x225431041658742 0x1e2c04083a1073a)) (q (w 0xac3c540818056 0x1f260db81a08ddb 0x1f5661d8d5b05f9 0x9541b28a710679) (w 0xaac17e82fb01da 0x98219ecc3b1846 0x6dc005820f012a 0x1f540d08117022a))) (q (q (w 0xd941d08c3b0326 0x20419e839b06d2 0xeb44e7433d8dda 0x1bb461d87c88fab) (w 0x30cc08983010556 0xb7219ec081067a 0xa5c403c973119e 0x20d60dc87589063)) (q (w 0xa1c41882fd01da 0x68c67448318dda 0xa7453582fb08c2 0x16242c58511052e) (w 0xb743d486230c0a 0x1f2c3ed8c3f0fa6 0x1d0439988cf0dfe 0x1f741a3880112e6)))) (q (q (q (w 0x20c419e839b0fbe 0x146459286f6867b 0x6446d745898dda 0x25d427987f50c86) (w 0x1d62418c77f0fbe 0x6340c787f51ae2 0x2042c483a11062 0x1bb2040c7dd067a)) (q (w 0x206040833d97c2 0x355a2c4c20704c9 0x9fc1cd4831833a 0x114c26e483786f6) (w 0xd661ac8d009077 0x20442acbf10dd9 0x217614183e68103 0xdac63b82591165))) (q (q (w 0x14ec141877c84b3 0x9645da42a5854a 0x20437682a50c42 0x206c12f82fa84b3) (w 0x1bb412c86210572 0x264a12cc08106d6 0xde41cd42a5938a 0x87610e82628a77)) (q (w 0x1e8a3bec2870735 0x36bc437818f0322 0x1eb23d1c809103a 0x8543d1479b8f36) (w 0x2f440d047a384b2 0x3284376885f90ca 0xef23d1c0810f46 0x2f6c0d0853b050e)))))) (q (q (q (q (q (w 0x20437682591062 0x63c22986c6877b 0x251440484e91b5e 0x2f8428c8259077a) (w 0x217a12cc6ed0f46 0x1bb412c83bd9942 0xd4c29442598102 0x127422183ad0b5a)) (q (w 0x27ac3ed46c78936 0x68c0db880b0342 0x12745ed8301075a 0x1f2c3e987f50226) (w 0x2f8412c84a10a32 0x20604086ed0f46 0x20212cc95b0ef5 0xadc63f47a390aa))) (q (q (w 0x46c06a8bee90ab 0xbec12a833e90bf 0x27445cc48619872 0x337a431c05904ca) (w 0x1fd4264487f812a 0x16e423b88a69103 0x115c55882bb022a 0x221608a8b2088af)) (q (w 0x1daa0f1c1e30395 0x1e8c3db8881063a 0x28e412f89529103 0xae448a88f50e4e) (w 0x14641ed8726911f 0x1f321edc2b912d2 0x2204310888f0aee 0x1c9e1fc85a28aef)))) (q (q (q (w 0x1ea43b5834f1999 0x200435d87b70fbe 0x15de3d18577111f 0xf6e005815907b5) (w 0x115e2bb888108ae 0x115e22b87a3111d 0x54427187270c41 0x25d44a2877f09d2)) (q (w 0x115c45a800b0fbe 0x1cc4572873a82a3 0x15de4a28ccf1996 0x29aa2a4c5e90a92) (w 0x1444274877f0eae 0x1f2c3e9894512ea 0x1f7c61f87db17c2 0x28cc17e415182a2))) (q (q (w 0x1f6c10a81130936 0x115c4b988cf187e 0xf6a0a8c1510942 0x54622b8151116a) (w 0x1f7c3e58c3f0a91 0x1edc264831b062e 0x1e8c40087290f16 0x2a8414e8d3687b7)) (q (w 0x1f6c1a785ab0726 0x1edc3ef87a9187e 0x1f04089849b0886 0xf6c25084a70962) (w 0x25cc35d8733119e 0x115c3d1878b1002 0x12343e043db82a2 0x1cea258c0ed0226))))) (q (q (q (q (w 0x17a430286cb0456 0x1ccc18b84ef09d6 0x200426486230e52 0xd3c3ed8c3f0f96) (w 0x1ea43d187b70fbe 0x2f843e9454982a2 0x68c3e587db1016 0x44c24e83ad0602)) (q (w 0x152425084a70f82 0x2a6a1edc45707b6 0x65c1fc854982a6 0x15dc553800b078e) (w 0x1dfc138826d14ae 0x28a425d839109d2 0xd3c2d2894512ea 0x187432288010d76))) (q (q (w 0x15de172878b0f52 0x62c04a80630171 0x9ac52b800b1b5e 0x28a427484310efe) (w 0x15dc4a288ed12ea 0x1e8c3db87df0f52 0x5461ed815108ae 0x12842538a050f81)) (q (w 0x54622b83db02a2 0xf6e1a183731afd 0x138a22bc20f18a5 0x35fa2bbc05d12de) (w 0xd021edc3db0412 0x13a45de46058f1a 0xd0a311c05d09c6 0x1dac18e86230d5a)))) (q (q (q (w 0x188e3d187b70fea 0xfe43e98093035d 0x1f6c00487c1168e 0x24c30086be835f) (w 0xd0c5d983470efe 0xc040d181cf0aee 0x1f4a2bbc3db0f16 0x228c40583751446)) (q (w 0x127409d844d075a 0x15dc17e84a10936 0x6bc18081a303c6 0x188c3c087cd0fb6) (w 0x1e8c3db81510f16 0x15d430841af8f96 0x216c27485bd09c6 0x1daa0f1c31d13fa))) (q (q (w 0x8541a381e3116a 0x21543028a13068a 0x5440d7800b056e 0x2a0d7c7a30f6e) (w 0x15de0ac81e382ae 0x62c09b41af835e 0x126c3e0460181c6 0x10ba311c4a1094e)) (q (w 0x15a404982530a42 0xfac1fc87d3032e 0x102c1238ac88a43 0x1ab63bf8185069a) (w 0x148427184ff16b6 0x21bc36d86910e1a 0x1e2c40e861d12e6 0x14863d487a30f6e))))))) (q (q (q (q (q (q (w 0x542365c3b30911 0x14863e581af0a42 0x207443781530d59 0x5043d487b70f16) (w 0x6be0d787a30a42 0xfac22a8cad0f81 0x251427484e309c2 0x188a290c81d0db6)) (q (w 0x1fd410a8d4308aa 0x2efc00585210c47 0x6be3e5878b035e 0x148607681130f71) (w 0x1da43b685110655 0xfac1fc844308a6 0x13fc4e584e309c2 0x3b408985210552))) (q (q (w 0x233c386881d10de 0x84c4b142a992e6 0x2012290c59f0657 0x62c0ba46ad863a) (w 0x1d5e27f84e08e4f 0x1da609c88d3026d 0x98418080790ce1 0xd1c0db873b04d6)) (q (w 0x19c6107834307b6 0x12c423486ad0ed5 0x23b4203842509ea 0x207437487b7128a) (w 0x12c640086f108f2 0x12c425a82a90429 0x1e8c076895b030e 0x1ea440e886f0bfe)))) (q (q (q (w 0x4c063862e8553 0x13b40c2880310ea 0x1dfc5ad834d12b6 0x12c63d4881d10de) (w 0x1dac0c580330169 0x11a41d58805063a 0x12c40ae84f508ba 0x1441fa8daf08f2)) (q (w 0x10c420384e300ae 0xec4a288ed09d2 0x1f4a028c8010de2 0x1f6c36385110a42) (w 0x128410a8ca70a36 0x1bfc33882a900a2 0x17fc4b98741119e 0x1463e587a30f6e))) (q (q (w 0x110c22a86cb0f81 0x1ba44a284e909c2 0x1440058623103a 0x1463e581af02a2) (w 0x884464415182b2 0x2b2418b831b018e 0xd342058d331006 0x61400981530efe)) (q (w 0x1ea440e89cb10de 0x1e8c3db803b02a2 0x140a0a8c0510282 0x6140d7c1990026) (w 0x21bc18b831b0442 0x272c2058d331592 0x53c3bf834d103a 0x2c05f81570f52))))) (q (q (q (q (w 0x5043d187b702a2 0x454653405180a2 0x14602887dc82a3 0x2382154c59f10fd) (w 0x1812205c8010d76 0x278459b445d95b2 0x12d616d8af28963 0xbf2276c2210d2d)) (q (w 0x16ea281c0db01aa 0x2612311c0db01ba 0x111c2a7467188ea 0x153e0aa817c888f) (w 0x2d1a34bc2b71425 0x1372356c00902b2 0x105451346c787ea 0x564271476d8752))) (q (q (w 0x1b1c485478187ea 0xea4228890a8d8f 0x216e11c80768f73 0x3a243fcb330fcd) (w 0x6ac3c8488181a6 0x223e041874a8357 0x32d23aec0830eb9 0x6b400a446b88d6)) (q (w 0x224e21b8d04802b 0x209a2f1c2c70bc5 0xc5c31b48278776 0x226608b8a1e912b) (w 0x1eda451c18f198d 0x24c00a48219042 0x22de21b89b29167 0x363245cc1c515d9)))) (q (q (q (w 0x151245dc5a10376 0x23062d083bf038a 0x19c2462c5a11791 0x6b43cc446f88de) (w 0x22cc3cc46718f96 0x84c3f048b38f96 0x2e4408a800a918f 0x8413448d38606)) (q (w 0x236e15b82f70016 0x1e2a470c02118e1 0x8c0e648e784ca 0x23b604181868047) (w 0x10b247ac50717e1 0x12cc36747d58faa 0x2f3c2fb44b3895e 0x2dd4103851c91f3))) (q (q (w 0x168414088b904c6 0x23f628e854491f7 0x242e05b806d0329 0x982487c0930859) (w 0x249e10781591632 0x18ea494cb3f0ab9 0x12431d492b81de 0x24de285842b199e)) (q (w 0x61a442c5071109 0x2408d481f903e 0x74c1264941800a 0x5c0e98222929b) (w 0x94412780c5008e 0x20443488187030a 0x11c31d4223859a 0x94412780c5002e)))))) (q (q (q (q (q (w 0x1fac3fd8cbd030a 0x242c05d42cd8126 0x1c4f08b1e8177 0xe5411183928ff7) (w 0x30c0c142238d86 0xc02061c0ef0242 0x12742fd83d9134e 0x6221ecc0110982)) (q (w 0xf9401c41898cda 0x242e0fc89828073 0xcaa4a7c0930db1 0x8dc39e432b8a36) (w 0x1cf630f8593096e 0x4d2372c6e50915 0xadc62c4961812a 0x2596470811a92c7))) (q (q (w 0x25a615b833b0add 0x19e24b5c1c30a89 0x44616496d94fe 0x25ee128878a92df) (w 0x34b24bfc2a10f51 0x1c724c3c1fd03ea 0x6aa38ec1ad0542 0x14ac28c41438286)) (q (w 0x14ae5ec85f28357 0x2c2c1f581410db1 0x6dc21046d989ba 0xdbc5f4853e931b) (w 0x2a22afc61f0abe 0x1bdc13340a9840e 0x2ce44b949918c3e 0xb7c16b85b89327)))) (q (q (q (w 0x187c1038686932f 0x310c430839a8d0f 0x23b2430c3651876 0x228a4cec75f01ee) (w 0x29d42fd48a386d2 0x14b42f949a78602 0xd9c13f8b688a5b 0x4426345f38406)) (q (w 0x8fc11d8c449353 0x26f645582629367 0x8e132802304c5 0x27160f78093103d) (w 0x221a4e3c0df0585 0x331a443c59107e6 0x310c0d049d18322 0x27861018b8105b6))) (q (q (w 0x27ae0cf85d91701 0xf324ebc1dd13ad 0x134c2dc43cd85ce 0xacc2ea8c9111ee) (w 0x61c0808c4693db 0x4431049f5830a 0x1cd639a860893fb 0x2322500c19704a5)) (q (w 0xcc4021801303ea 0x207443789cb030a 0x1b3a502c973109a 0x190a506c4a3094a) (w 0x25c2507c62509e6 0xb4c4644a118766 0x4840ed800f044e 0x61c09183950186))))) (q (q (q (q (w 0x30e1a78734801f 0x48e21c843b10e9 0x1382169c92310f5 0x263a21cc4dd1772) (w 0x10ee0e0845d160e 0x117421d820f03c5 0x78e0db80bd0382 0xbf221dc1b718bd)) (q (w 0x34f416e4735866e 0x1d0438f82fd052e 0x1cd448f851b0f7e 0xd9c11f823110f6) (w 0x78e0f181c30876 0x15dc0f181c108b9 0x310463a41e38382 0x78e0f183008463))) (q (q (w 0x163a21dcc77100d 0x3c1c8445d8806 0x195c43786bb001f 0x207440089cb0082) (w 0x195e3db887b115e 0x272a39ac0530689 0x7044c7492390f6 0x78c4b1834505f6)) (q (w 0x2041b58bca931f 0x9ac03c89268103 0x110c39d88af171e 0x3b43a0871f0b5a) (w 0x1f2c288834703c6 0x21ec3ed859f0fa6 0x187c2d080810f6e 0x263c15c8337052e)))) (q (q (q (w 0x21ec42087b69427 0x98c03c826b0dee 0xaac17b8a1304d2 0x78c0768347131e) (w 0x9a402988da9083 0x1bdc49148db85ee 0xd0c0a0805304c2 0x1bdc43d843a9247)) (q (w 0x248c58d802104c2 0xbdc46d85a10b3e 0x206c1a182970556 0x78c0768841067e) (w 0x2f439485da8877 0x6dc18e880110aa 0x25f417d876b0016 0x21ec19a87dd044a))) (q (q (w 0x176e21d820f0f6e 0x70c56b8519127d 0x210610782111472 0x80c2ed83650de5) (w 0x176e21d81e31082 0x204379c87b115d 0x97412b842107ce 0x78c07685db00f2)) (q (w 0x42c42f40818876 0x8458d800b11a6 0x9760f1820f04ba 0x12ac3db831d0cad) (w 0x45c18ec76b0f82 0xaac58d86f7021e 0x1f74076826705f6 0x20412e81e3041e))))))))) (q (q (q (q (q (q (q (q (w 0x215418e425d8876 0x704005810b0462 0x1f74076808104ba 0x20621d81e3041e) (w 0x2c6c19d81170add 0x187c12f82fb056e 0x84410788410102 0x2442040c1e30876)) (q (w 0x1d0450886ff0942 0x16ea12ec3b30a22 0x1f6c15c8a3915ae 0x168448a87cb04ba) (w 0x97e04081e301da 0x317442089630015 0x70c66d431d83c6 0x78c076825d0f96))) (q (q (w 0x1f6c28e84830102 0x1f043e9825f063a 0x2a12fc1e30fc2 0x167c108896311c2) (w 0x21ec12f431d83c6 0xb7c0d0425f863a 0xbec0db8c1b0462 0x30ec0f18b1b0016)) (q (w 0xcd413042318102 0xaac61c86f71886 0x8c4013802105f6 0x8c612f81e31876) (w 0x1b1a12fc87b12e5 0x285437b8c3d0842 0x14442d488cf04be 0x1f2c28d88df0fa6)))) (q (q (q (w 0xa5c3ed8231041e 0x16f417d83370556 0x22ea18eca391682 0xe8221dc99b092a) (w 0x25437983691932 0x17d40f4826100f2 0x3b421d831d0bee 0x204118820f03c6)) (q (w 0x21ec6bb8260863b 0xc7461c8c3b046e 0x8c410781e301da 0x83c491431d85f6) (w 0x8c40f180ed063a 0x1cd218ec2fb0556 0x78c17b8231041e 0x249c118443b863a))) (q (q (w 0x1fba21dc43b03c6 0x9ac1a283930282 0x83c07683470876 0xc740f182f70462) (w 0x83c19f87b710f6 0xc740f182f70462 0x306c4a981a083c7 0xc740db81e31876)) (q (w 0x78e0408231041e 0x8c63d6830f0f41 0xe8218ec2a11305 0xd620b7c39d02de) (w 0x30ac1cd4359909e 0x12ae1f1855c8877 0x1234247845f0895 0xd41ee80b68bb7))))) (q (q (q (q (w 0x34540c240358756 0x404182830b0696 0x22bc498873b1022 0x195e1c6887b0c3a) (w 0x33f419783490c6d 0x33946d146f38302 0x245c37989cb1312 0xe3443d861d0c8a)) (q (w 0xc2c044808f0de7 0xe4c1ca86570696 0xe3443d88010d76 0x1cd620889f88caf) (w 0x240ab8711171d 0x1a6c546821a8e23 0x13fc62647ef8686 0x209e1d288269083))) (q (q (w 0x213e30a895314c9 0x2b1a2aac55507d1 0xf944824855861a 0x2da42fc1370272) (w 0x1392059c0b317ae 0x167c5ce48d380ae 0x13a443d894491b7 0x131c1d28b630c2e)) (q (w 0x17d456984a108ee 0x1e2419a81e90bf6 0x204c13a899111c2 0x306417b82ab0572) (w 0x187c3c68117021e 0x13fc0aa817884eb 0x216e05a885b06ea 0x2b41ba84ff0a9d)))) (q (q (q (w 0x2b6145885b032a 0x24c40f81ef1765 0xdac1ce81930f16 0x7b4056826b0522) (w 0xf8c1ef83a51832 0x2d40b38194815b 0x8ec11c83430c2e 0x2d61b980bb0f12)) (q (w 0xaac05a8c571769 0x186c1cf8192816b 0xdcc6dd8bb513b2 0x2ec43d8d908177) (w 0x2b405ac1a1016a 0x3b415c83e315a6 0x9d400d8c1905ee 0x43c1d380e907be))) (q (q (w 0x2b615582b70f1a 0x17ec63785570169 0x306407680ad0bee 0xe9c1ef82750036) (w 0x6e155878d021e 0x22fa056c87b16a5 0x2ed43f7839d18ae 0x36cc01540b586d6)) (q (w 0x3b405680b50177 0x1e2c3c68275021e 0x148c5f640ad84ea 0x36cc2468b85176a) (w 0x32f443d86670dce 0x3b415583b316a6 0xae408b851b021e 0x2b408b87cb0f82)))))) (q (q (q (q (q (w 0x1e3413a878b0c3e 0x2d64338a5e815b 0x2d4a074c13100f5 0x6843c580b51b66) (w 0x151469785530a3a 0x187c13a801b015a 0xbdc07682ab0572 0x116a00dc78d0052)) (q (w 0x272a056cc3d133e 0x13840a080ed1b66 0xae415b82ab015a 0x1e34087811701d2) (w 0x9142d140ad8036 0x23bc2b68610816b 0x139a074c4e109c6 0x183c22d83430af2))) (q (q (w 0x3a607489b900f6 0x1ec30584d514cd 0x185c6af86148263 0x3a419b833b0262) (w 0x1cb43b6861681d3 0x15442b78867066e 0x3a405a851d0a82 0xadc15c8621015a)) (q (w 0xa408b810f05ee 0x122a056c78d0036 0x1d0437389451906 0x1bdc4b4826081d3) (w 0x1e2c15582b91026 0x1e3408b8c1905ee 0x15ba098c0ad0036 0x3b415b82b914e2)))) (q (q (q (w 0x204c43d801b022e 0xbdc05681310f16 0x283200dc78d1832 0x291c08d40ad8c76) (w 0x21ec40e41319486 0x1ec1d4872c82cf 0x28520f6c5f11352 0x78c3c5423982b2)) (q (w 0x164469785a284eb 0x13ec30a86170be2 0xe941d4896f0c42 0xa460028131092a) (w 0xe7e00885070235 0x266c1efc5a30c42 0xaac15b85950342 0x9d4122801b000a))) (q (q (w 0x116c5b1887688b7 0x6c13a82450522 0x116e15c82b705ee 0x116c52f85910465) (w 0x17dc2eb85fb0c2e 0x9d412282ab0522 0xae415b82f70036 0x116e43b801a8467)) (q (w 0xcec1ed855710cd 0xa442fd823308b6 0x6c17b82b70572 0x26da119c275048a) (w 0x154c1ef42918922 0x91400d8005056e 0x8cc1558ad304ea 0x82443b42338572))))) (q (q (q (q (w 0x6c15582330342 0xe4a104c01b19ba 0x1ab2119c7b71122 0xf8c209896f0522) (w 0x17dc2fa813108ea 0x30f2148c0051682 0x4c44cd85f707b6 0x1e0450584e10b46)) (q (w 0xf7e002839f0c42 0xf7a1fbc3f714cd 0x82419b82910556 0xadc00d8275048a) (w 0x2234655401b8572 0x1940434209997a 0x6c1804291800a 0xcdc6428d3c866f))) (q (q (w 0x64a1efc01b0572 0xe743c48c571822 0xd9c0cd82ab151a 0x64a22dcc3b0022) (w 0x315c00d84758d72 0x441ce839b0dd6 0xaac1b581a11886 0x2f2c015401b88b6)) (q (w 0x2043c544d58036 0x8443df408189aa 0x6c1ef808089ab 0x21843e4401b88b6) (w 0x7bc04986408103 0x2043c5839f18b6 0xbec0d1897d10f2 0x6e00d82fd01da)))) (q (q (q (w 0x14ec1438daf0ecd 0x6821cfc61709d2 0x18a439543df97b6 0x310c1cf83de88b7) (w 0x153e26585b4873f 0x34242b6c2831319 0x6821cfc39f0be3 0x43c5db456d8ada)) (q (w 0x36bc3318186821f 0x2a308cb6500f2 0xa1c3148611021e 0xc040768c950a76) (w 0x13a416d87611942 0x2f92087c2fb096a 0x35406782e30c16 0xab437782fd0326))) (q (q (w 0x175419540cf8016 0x64a195c61f0c2a 0x182c171816b024a 0x190a092c2fd0656) (w 0x49425a84e91b5e 0x3b440888ec824b 0x1d8416d82fd0c3a 0x70c0678759024a)) (q (w 0x14ec143810f0382 0x310c31481a11942 0x1f745ed839f0be2 0x1c543fe8b5c819f) (w 0x141c3e2876f08ca 0x43c0c883a0821f 0x51c449875b050e 0x3dc3ff410f89e6))))))) (q (q (q (q (q (q (w 0x1dbc23284370106 0x5940c7818d0eb6 0x141c3e2810f0f06 0x2f2c00d87ad0fca) (w 0xabc17e410f819e 0x2f6c6d9866c824b 0x1ebc242878482cb 0x23a403c848482d7)) (q (w 0x10dc50742e38c3e 0x141c4e981910e9e 0x9fc1d082e3030e 0x187c474807902d6) (w 0x3032171cbdb106e 0x1bc449b875f0322 0x18b407b8103108e 0x141c0eb87431002))) (q (q (w 0x1dd40c281870292 0x189413f83a105c6 0x187c474807902d6 0x6c1cd8bdb106e) (w 0x1e4a0b2c16504fe 0x23e45b282af0a3a 0x201a171c1c31902 0x33c45882551842)) (q (w 0xabc60e839b0a36 0x2cac14b82db05ae 0x59430f830105fa 0xe7e0dc87548657) (w 0x119614388b11069 0x141c228812d009d 0x13e4d58a770d4e 0x1f6c2ac825d0fa5)))) (q (q (q (w 0x30845ff8daf0c86 0x128447c825508da 0x36bc027851b1012 0xa1c0b2861f0a0e) (w 0xcac07684651b66 0x124c09680a4809f 0xe7a052cac50bb2 0x11940528db3009e)) (q (w 0xcac0768397050e 0x43c2538b5c809f 0x13cc3f584730de2 0x1dec12c87bd0c4a) (w 0x29600d87a50fa2 0x272a12ac4a71421 0x2f2c12a81d783ae 0xddc052801b021e))) (q (q (w 0x13c29d839b068e 0x75a12ac32b01da 0x18943d541d79422 0x17dc250812d03ae) (w 0x3b400d80a504aa 0xddc1a3853b0656 0x141c027839b05be 0xea420d8d8e809f)) (q (w 0x15c28e85810b36 0x14c067879304ae 0x4b400588f905c6 0x6740b288190226) (w 0x187c1f38c950656 0x13c64082af0386 0x36bc61f89ae80af 0x2962a3810f179a))))) (q (q (q (q (w 0x1bec32283330f51 0x5f46d781410a1a 0x128426383a900ea 0x2942fb807b0aa2) (w 0x15142b986131b66 0xa431881ef113a 0x46c4a089651832 0x325444d81650036)) (q (w 0xabc16c82db052e 0xcac02b81931902 0x70c30f83e7050e 0x1192014c507009e) (w 0x226c1958bab01da 0xe841ce868d05be 0x5942b640298052 0x2ec3c540298052))) (q (q (w 0x2a445ef404f8052 0x1d6095805783c2 0x24ec2d989f31345 0x16dc03d855703da) (w 0x124c2e68c9b1282 0x4417d830117be 0xe6c1bf847d0052 0x13c00d81a100ea)) (q (w 0x1dc04f8034814b 0xdfc1d089410326 0x11f426383a50736 0xd601480110036) (w 0x1f4c19685111179 0x1f6c3d487cb032e 0x1e2c01a82fd052e 0xe6c1a3812b0052)))) (q (q (q (w 0x1c4c34085070036 0x22ac2de85d70c1a 0xe6c05281bd1756 0x684027812b00ea) (w 0x1b7201ac01b0052 0xb4c0088db306fa 0xd4014878b0056 0xd4458802a806b)) (q (w 0x2c2027c0290f16 0x444588db306f2 0x2e0a03ac04f0052 0x16845ba8005004a) (w 0xdac0b740258386 0x36c005409f873a 0x327423884b4814b 0x1f0c1cd40b186d6))) (q (q (w 0x173443940bb85be 0x43e1ac895a819f 0x46e1be82890735 0xbea0b2c5d90ec1) (w 0xabc53b86a71752 0x272c412880282df 0x2be40c7864c8327 0x282415241d786ee)) (q (w 0x14ec155801b0cf6 0x95619b82fa83db 0x2df212bc5830b45 0x175c5e04259833e) (w 0x129c284425d874e 0xe9c2268b0a854b 0xb8e1d98a2a8557 0xcae1d58a431131)))))) (q (q (q (q (q (w 0x2e405b802f0329 0x174c22885b88173 0xd666408010866f 0x21ea1bbc375142d) (w 0x141c41d407580ea 0xe7e2e685b4872f 0x2d72232c59d16f1 0x1c44244738c4a)) (q (w 0x155e3138a5288fb 0x1422acc5a11171 0x2434b456d8c52 0x13564d984d48ae7) (w 0x14e2148c19b0521 0xe9c237453987e6 0x160e312897488df 0x2782119c87b0465))) (q (q (w 0x18ac205459b8422 0xe3443d83928817 0x61c3f586bb0baf 0x150424a85fa8be3) (w 0x182e2a981bf0602 0xaaa2b6c5e50ad9 0x189c06142ab8a0e 0x184600488628187)) (q (w 0xf62313c1150ff5 0x13040b443d98226 0x1aec25086e48c53 0x18b65f8878a8c57) (w 0x2c72320c26b19e1 0xa4376435786ae 0x1e2a326c8b10f46 0x162603c80930b12)))) (q (q (q (w 0x15e0ce80570c99 0x15c095c12b0c99 0xe8465081a100af 0x1e2c5cb89e48cf7) (w 0x19340cf8bdb0476 0x16dc418468184d6 0x1a5e326812b0a32 0x1e2c0f68bf90479)) (q (w 0x1a5a353c1e3176a 0x14ec0d0883112da 0x24c3c58be1050e 0x20c3ac811b0322) (w 0x1a5e32680750d4e 0x4b41f1896d098d 0x19e464d8aeb0602 0x4ac41881b70a32))) (q (q (w 0x19345ed8be10342 0x16de4b685b68d4f 0x168c2db856b1349 0x19e464d862107c6) (w 0x16de095864d17be 0x290c3f08d8107ed 0x225a1fbc0ed0c9a 0x12841fb87c10766)) (q (w 0x2cdc2588aaa87ef 0x18842d183f705fa 0x794306860f0bf6 0x68c5d588ab037a) (w 0x1e2c34b876b0b6e 0x4ac3e580750d4e 0x19340d080570736 0x1f046b1832e837b))))) (q (q (q (q (w 0x26d433283b3109a 0x2d6c3ac8daf090a 0xe6c1a381bd0322 0x68409580570f96) (w 0x4ae3d4869702ba 0x1a3c0dec86f0909 0x4ac1be839b0d02 0x2f02095c7a90d2e)) (q (w 0x2974562837907c6 0x4ae326812b0bb2 0x7b40d08aa31b75 0x784128868f10de) (w 0x2ed40d1878b04d6 0x1a5c095825503c6 0x9fc4bd412b8c9a 0x4ac6d941e584d6))) (q (q (w 0xb4c33d8db28257 0x1934095809f813e 0x27e04f864c8257 0x19342ec8c1b0ca5) (w 0xfc325806085a7 0x1b6c051842b080a 0x32ec07980ef0c9e 0x20dc0f2878b0d1e)) (q (w 0x9ac0f081a1043e 0x20c169837f0736 0x1dac3ac8db3086e 0x27c3bf818d031e) (w 0x2e5a01fc12b0346 0x46c5ef839b0c36 0x67c0cd837d17b6 0x16da030c64d04aa)))) (q (q (q (w 0x2f7c0d08679025a 0x954030867b0602 0x75c3bf409f8c9a 0x36cc03a812b013e) (w 0x168447e409f807e 0x2b146a282af092a 0x193418082fb033a 0x27c5f086a70237)) (q (w 0x1d46d980610cf6 0xfe326803f04aa 0x35140d08bdb0731 0x1863268a9100ae) (w 0x1a9c03ac03f0dd9 0xe8429d8bb5006a 0x46c0d040358c9a 0x2f6c0e1802917c2))) (q (q (w 0x1bb401a806100ae 0x1e2411c4057807e 0x6c310825b03da 0x193401a825503c2) (w 0x2c1c0e3800b00ae 0x188412d81ed0f12 0x193412a81e10036 0x51402b836b006a)) (q (w 0x285440d823b1386 0x96c0f687890342 0xdac00d81e10c42 0x193401a805704aa) (w 0x1d40148be0806b 0x23e425585f480af 0xd4106883105b6 0xbec03a802917e2)))))))) (q (q (q (q (q (q (w 0xe6a030c64d04aa 0x306402b86f716ce 0x2fc4030816f04aa 0x2c32680750052) (w 0x15e17d830101ae 0x15c0e089990015 0x1d40148bf10a32 0x2eb405d8baa80c3)) (q (w 0x1d40148bf100c2 0x2f84326803500ae 0x307a02bc0750052 0x67445780ed1252) (w 0xd401f864d041a 0xeac27e8a9e80c3 0x2fac36386f70226 0x5bc2298ab5163e))) (q (q (w 0x146402b80050c9a 0x1f043a98742813f 0xcf404f40bb8f96 0x36bc04180bb00c2) (w 0x1d6401f802b0f16 0x17dc24989408057 0x440b78745166e 0x1934015804f0052)) (q (w 0xae02b8009000a 0x202027c0ed0f99 0xac12a80751876 0x2abc2d1402b8c9a) (w 0x72c0ce8bad0c42 0x95402b8005006a 0x10ea00dc64d0036 0x95400d81b7050e)))) (q (q (q (w 0x131a00dc02b0c9a 0xf743f4880f072e 0x2cc2fd8039016e 0x8340d085cf00ca) (w 0xd45d581b705be 0x15c04a801b000a 0xa1c1d081910736 0xe2201cc02b0c9a)) (q (w 0xe43468261040a 0x2541cd83a1031e 0xac02b8035050e 0x6e01f86ed0036) (w 0x12542a28be10a39 0x9fc37b821711f2 0xa41f385a110ba 0x193417d830100ea))) (q (q (w 0x70c37640298036 0x6e01f801b0052 0xa640480371289 0x5e2015c4b50341) (w 0x81c0114035870e 0x18c410282688047 0x2404c40378c3e 0x8c43c74039800e)) (q (w 0x1edc18787dc807f 0x330402a40578f32 0x8fc4d140558126 0xc3c2ab40619a06) (w 0x1d614082a880cb 0x206142861f1741 0x1eba04cc10d01c1 0x27e450877506c6))))) (q (q (q (q (w 0x139a059c5d51789 0x161205bc4e31692 0x2a05dc57d0bba 0x1e52070c6ef1032) (w 0xfe4501411b820a 0x4b6260849a8257 0x1f2a0a2c5471a99 0xecc08d416f9092)) (q (w 0x333a0c7c48b0912 0x72e284850d086a 0xcb4023822103fd 0xf4411441d7865e) (w 0x25c0178a8a83cb 0x1e404988e683db 0x26fc3a641ff8c3e 0x272c40e810510de))) (q (q (w 0x8a60dd855e842f 0xb1406d80d102ed 0x1e45f4878a81b7 0x21bc30f88af197a) (w 0x33041114231903a 0x142211cc7b710f6 0xe4c1c8850b03ca 0x1fac32f86bb0de2)) (q (w 0x64a11fc34d0cca 0x29220c9c01b10f6 0x96e28589c1094a 0x9a600385071719) (w 0xc2c5708d270c6d 0x22c00a42d3860a 0x3fc65b41f783ee 0xcf6312873e81ff)))) (q (q (q (w 0x19a21c3c4a71011 0x23b421b80830ea6 0xe4636d842e8713 0x8021c9c59d16ed) (w 0x114c4f142018d0a 0x21bc0b343998a0e 0xfde3978a0c87a3 0x2a940c3804f0f21)) (q (w 0x1241ff8a68809f 0x10161b28af687ff 0x171a249ca911769 0x1fe41d541eb83d6) (w 0x674483449595e2 0x12c63bc857e8957 0xe9c25c844f1309 0x14b424c44b98a0e))) (q (q (w 0x14ee2d0896a8a5b 0x61c0c1807f19c9 0x157e0e08c8a80ff 0x215c199835304a5) (w 0x6143328669109a 0x15f65718d1486a7 0x167c2588c7b1889 0x3d465e44b18422)) (q (w 0x9c418c89308aff 0xecc253848c8b0b 0xfac27486d68b47 0x13722dbc4e709c2) (w 0x1fac1f586f11512 0x16dc0a08185063e 0x1c6433081e4863f 0x13cc40e8583141e)))))) (q (q (q (q (q (w 0x236c0588a6483cb 0x185a058c01b0422 0x8440944dd9212 0x13a42054021804e) (w 0x16de49584b28817 0x7060e081c30ad9 0x21ec4e583270e31 0x1b8c2ed4327871a)) (q (w 0x173e00d87b68b8f 0x23b22edc59d1a69 0x1f6a306c0830faa 0x2c043ed43938726) (w 0x192e0fc8d0e8c4b 0x13f427c8a4310fd 0x193e59187da8c9b 0x1d6a329c0830e99))) (q (q (w 0x16c447b46618106 0x17545bf45b189a6 0xa0c13f81a1080a 0x2c2202c36b176a) (w 0x133c50440b186d6 0x2e0457780b10a36 0x2c6202836b11ee 0x6c3e088b1042d)) (q (w 0xd040a085d9050e 0x684058836b05b6 0x2c61b5839b0506 0x1014058820304b1) (w 0x8bc1cd40b18036 0x6c1b582590507 0xa0e1b58282880b 0xdac4e1861b0735)))) (q (q (q (w 0x1e1c0c2461b8336 0x19b6458866c8cf7 0x6c33689950cf5 0x8ec4908b970282) (w 0x2ab40c88bb5045e 0x1014058836b0f82 0xa24614861a880b 0x248455680b1176a)) (q (w 0x124a141c4050506 0x6c2e68b811a36 0x2eda202c28306d6 0xa0c0d08bb50516) (w 0x1ec2ec836b073a 0xe7445f834080f7 0x6845da828b06d6 0x124e141807b14c2))) (q (q (w 0x2410d857509c9 0x124c58989c70676 0x23dc4e18a6114ca 0xdac00d840500f6) (w 0x32ea03dc2830162 0x9ac350878b0ce2 0x86e058801b176a 0x1e62145c28b0735)) (q (w 0x2e0207cc76b01f2 0x124e3668ac105b6 0x213a145c36b0515 0x28244e28343099e) (w 0xdac2498bb504d6 0xa2c3c581a113da 0xa0c03d821b0d42 0x2c423a801b0162))))) (q (q (q (q (w 0x1ee1b5839d00f6 0x6445da81e1051d 0x2c41b58283073a 0x2c44fe41e180f6) (w 0x12844ab421b80f6 0x16d42e983ab07d2 0x16446d7843f0126 0x50453e878b0ad6)) (q (w 0x150412b428b9162 0x270c30984710b5e 0x86c0f080110516 0x16c414781e703d2) (w 0x6c5328405067e 0x6445da80b108fe 0x1ec1b58283073a 0x19a4423890e83c3))) (q (q (w 0xeb40498daf030a 0x6440a0878b03c2 0x1ec058836b073a 0x7840f7813283c3) (w 0x2ed413580b10f16 0x8f46ca41338282 0x7bc3c5801b0f32 0x644099826b142a)) (q (w 0x2c403d8bb5073a 0x5ba03dc7c106d6 0x2163cc8759010a 0x290c63481ab1115) (w 0x17345cb8d030836 0x28544f58a6513fe 0x36cc458836b00f6 0x65c0f7887b0036)))) (w 0x163 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(7,53174921293828390166853875138845392906),(8,14966702233),(10,4722830383870988599310),(13,1581239),(16,1058448728514551943),(17,589330491578065396123341004968),(18,69823804974938738677637293),(20,1134992877669056600),(21,1139531664017686696),(26,5111711971772808855189187672096916),(27,70730388533078430749868174),(28,9866182799),(30,68723436568605),(31,9150449853955188408377),(37,1139544312092524725),(39,86447162084859747464904718),(40,9150621010532305518720),(42,864770296446795802),(43,136352328237113),(44,133605092581515),(45,9187519002281499877529),(48,1139547611231649965),(50,11806479223652350386231),(56,76472122120488911333630093),(58,1058442131310518411),(61,139102583791803),(63,1752057489169498129),(64,1004398935513636999),(66,69519949891250188288655407),(67,435805674616520401644369838214),(70,222654258888719),(76,64987511238522682488291475),(77,11678122127),(78,9335146994218279608473),(79,1135009371148263485),(82,98416693690502),(84,8781708621217057087630),(86,3283912300070531317766),(88,128651517878315),(89,1139544311152943261),(90,131407344877615),(91,8929224048454000656530),(92,515041091276016251770177159303),(93,8781708649256550039720),(94,139100906021032),(96,17833574498879821769162758),(97,563009333223759931),(100,103375628089503363965288518),(103,9335174031210616160433),(109,599229476797202399425694245004),(112,824258249356419210),(116,8191047993444306444310),(117,8671014676765061988487),(124,100065759387671),(127,11437373171306787553299),(132,118477903405421912725274630),(135,562982392370012182),(141,1035927976699158551),(145,213310893596689),(146,133602945179798),(149,1094503916496986251),(150,9187478466036227055766),(151,616559730283776518244101374091),(152,9187455941986816770182),(154,8781492448434943303822),(161,1116998272919207993),(162,1612416770911297606),(168,1094492919233200275),(176,139100905865373),(178,1139547610627449013),(179,3506368),(180,133605160050823),(181,10552672619533012271118),(189,4612104892779514535976),(196,70370489188366),(199,12618608874393092939858),(201,100609340956698),(203,128655343083563),(204,222104838832168),(211,106114952986769),(213,131407344902371),(215,15717659162145441464860687),(220,8590114833),(222,235849203818510),(224,999899734335611001),(228,589329584920792334981152489639),(229,1837662170604609624),(234,15435751495),(235,6368939076971017257972522568499240),(241,12550856879),(242,38690238206453525394989082),(245,128102769434758),(246,435807790716356108556700885127),(249,32340684347767820887670790),(251,4722830386070548766731),(255,122607359049743),(256,14905446625006609326090),(260,40686628233238),(262,76171514204267911507796148),(266,16644751449),(267,819734305609277466),(270,71939720181063231424790694),(273,15975456864322124636174),(274,100617260572810),(276,74961924229805188339589289),(278,1639370194860736573),(280,1049461320066269206),(281,1441290432109838384),(284,1950164201431752718),(286,9664061455),(287,86745150338199416736030746),(292,130845172359183),(293,134702188298408),(298,136901748514982),(300,9335142475223409205418),(301,123323420685028653772840989),(302,139104932765884),(303,3408064),(308,1094501167717859475),(313,1044962122311065775),(314,12550856750),(328,53199119357152700186869899),(329,157242377297934),(332,11585118260682304167978),(338,1585337445699518551),(340,1058442681200550027),(341,139102651064474),(358,227076599054383),(359,562998336295469085),(361,960732746783178471124440047654),(366,111834936590392112474538034),(369,1540347077950373975),(398,4722884429266077171738),(399,999914574587756558),(403,292766415130648598),(405,75263823593769874975285383),(411,139104530112690),(414,68727262249052),(425,55313890536329616965189646),(427,114852675792886373519155245),(428,1040454121751462041),(432,4722884429816101527578),(439,8523413698179507732623),(443,139100771729565),(450,1139539913509281979),(451,70376865062992),(452,56630687481873),(456,235850210787342),(457,1058472919313989746),(459,133605428486346),(460,133605092352135),(463,1139547611231699154),(465,1139531665762648237),(471,70374583246870),(475,14462706768234112671750),(478,139101174358176),(485,1585403418477854812),(486,7302553858654304744000000899833896),(487,1135044011537260713),(488,2351296),(490,133605092892873),(492,9187514494831434252441),(493,9334894775043940892811),(495,1139516820677845160),(496,1711436585663037469),(499,127005875372207),(502,139101174210705),(507,10551938478362555695114),(511,3911074576429740081158),(517,9334597487985141751864),(526,66800826302568819349110920),(527,106114214764689),(528,1004403334030155942),(540,8191345276106266869906),(541,106115422879912),(543,1712272),(544,157236001628185),(547,34759827421229969580310534),(555,102816284008587),(557,544999332760977464),(558,4575283463874528247848),(562,1094503917638443174),(563,139101979648157),(565,4722659249834464329753),(566,14362542169),(567,1035949974918717653),(569,193522435817501),(572,23623311433),(574,126458267099283),(576,8929066404873044705419),(578,157234122432526),(586,1094503917571219660),(597,105565264421008),(600,1135036313881764015),(601,224306345377817),(602,139102986346675),(603,1071985917487882413),(604,1121529913314828501),(605,1441220608355999797),(607,119311441690777),(609,869289297358069913),(612,1135043461780275256),(618,1058470169796796589),(619,66524816007216),(622,1139531665628430507),(630,282266651374322594358569009170),(634,4575211411229903487004),(641,12282192019),(656,129207784300683),(657,128105185681580),(661,75264635318068610969821394),(662,616567892562534070508934848722),(668,9335110971468037849243),(669,1040455772025577647),(670,9187519002281500024982),(676,999910181373714571),(677,13208413748962376736809),(679,1099011914909606109),(682,69823436013043914066174088),(683,1441220604597854264),(684,1040428282691068039),(687,118209782341767),(694,1035949972367917177),(695,73148646162828336496263306),(697,76473192009125538680750227),(699,12550627462),(702,6490688005465813075732292052393990),(703,157233854144537),(705,8389328925),(706,576496489585778713),(708,1071985915743019023),(710,4021867631414115401768),(711,4575283464424284061736),(715,1121523315305250988),(717,76471679380617293483860139),(721,1540297599927115798),(731,3283862732437419278342),(739,123323051687096784127180818),(740,36272091640008665385730100),(741,921139219441970303187357696050),(743,1499200),(747,175926223011888),(749,8966176092743229816966),(750,130304208887976),(751,9150404801458388541468),(752,576527279736946744),(753,1135043461982617653),(755,76473745672675222737191064),(760,292766964349321230),(761,1071962826737049773),(768,5792966772361025167496),(769,7707632599820903803464735663988808),(770,6936818045460759527558),(773,1121523315976364201),(774,100955858475349576912601105),(776,8966189594743468843147),(782,3539072),(785,133605830647955),(786,9335174026812032729202),(787,1035949974515802259),(788,1121529912307687559),(789,1445774783236685846),(790,15503966254),(791,213856219643910),(792,71939720181062681064751242),(793,216055242899462),(794,2139948428184489377798),(795,213308745809960),(796,222652312666118),(797,224851335921670),(798,224853617901608),(799,3449143),(800,1071952929722081295),(801,8590688336),(802,3547451),(803,3121439),(805,38690238395604160391561263),(806,9187573050425233563805),(807,124259243802738),(808,3547409),(809,100065222246415),(810,3449113),(811,35738087776304),(812,3547417),(813,4722830383871055749134),(814,3318043),(815,3416349),(816,136349106503695),(817,157788509274192),(821,8590147598),(823,16912711773),(824,126456051392551),(825,220455571390504),(826,3186983),(827,3219821),(828,139104933011672),(833,16712106073),(835,8670987650767506497709),(837,1139547609419579561),(840,3547439),(842,1918682085339255078928),(845,1053939631262097546),(846,297140369993872321539377389615),(847,599232500440074639142511083670),(848,117659959230487),(850,3547447),(852,36269877760486248263516184),(855,106115422896285),(859,1693419988129865753),(862,3088705),(863,38688024574640084908032014),(865,3547457),(866,222656742391880),(867,1053964373361049739),(868,11806492703664504242205),(869,1540287703315832914),(870,8633923006042299809964),(871,224306009833544),(872,139103053611165),(873,14966521945),(876,76472749435901402505854990),(877,3514703),(879,3187027),(883,3449175),(884,3514711),(887,100617461899411),(889,160950038792278780000107315206),(890,120959836307539),(891,106114953126063),(892,8633918497494601515146),(895,3449191),(896,3481959),(902,3416427),(903,3481963),(904,1053964371146162323),(906,1288077326143430681),(909,133606300901530),(910,2353044271366085089298874074783786),(911,3449203),(913,121510599155912),(915,56825306493165181198278796),(918,9335174026261874442440),(919,1842129483595890698),(920,1842040971433844776),(922,7564079388915934544008),(923,3210111812980367835146),(925,70373106745392),(926,1139539913307725997),(927,576529479565672540),(928,3440768),(929,3473536),(931,195164521971718),(939,1139532765609566362),(942,138548129792015),(944,1139544861848379573),(946,8117436682278578372756),(948,50780788071051228687237254),(958,106115489980561),(964,98967926169768),(966,842273747645841542),(969,9150625516330956480680),(973,1117010367815032890),(988,1094503367211450581),(991,1062978719843737770),(998,133603213631638),(1008,118209782145162),(1009,1089998115900416169),(1011,133605160050886),(1013,3383583),(1014,2629919),(1016,2941231),(1017,1071986469458231435),(1018,16644243545),(1019,3449209),(1024,3383424),(1025,576493741612089370),(1026,576527280542253112),(1028,8590655568),(1029,4722884455657577693222),(1030,38688024574640084908064782),(1032,3547423),(1033,1058448728514674830),(1034,11142297321521979711530),(1035,108203104088588605979025455),(1036,100617059246215),(1038,3506304),(1039,216198623455789070),(1040,105563585749051),(1041,100617260572819),(1043,999917328266371207),(1044,92919940562998),(1045,11142315338119512449038),(1046,1094477525801844870),(1047,11437526296992653131814),(1048,1089973376687399081),(1049,1062978716488294539),(1052,157233853964302),(1054,136904768675993),(1055,1139547611231568050),(1056,1139532765072941213),(1057,3514721),(1058,2892097),(1059,3481935),(1061,10537361542),(1062,3416379),(1064,162183602864200),(1065,3099395317540793450536),(1066,292764215704494094),(1067,3481903),(1068,106115557032093),(1071,8154379702874804502676),(1074,1139516820342284448),(1075,16980353224),(1076,1117010367546597430),(1077,188572150399041),(1078,3416445),(1079,3514655),(1080,136905573982361),(1081,1139544861848338609),(1082,213310893555784),(1085,1572993),(1086,1139516821147631770),(1087,8966158070098450612428),(1088,954879131560116373),(1089,999917878961684627),(1091,1139539912099848367),(1092,1139547611231699122),(1093,1139547611231748312),(1095,85771570872335),(1096,138548934615101),(1097,70374918406161),(1098,14315218372491477352488),(1100,8191327264457543311495),(1103,1040432130981970062),(1105,869297544165040273),(1106,7563885732483294199948),(1107,74961592138866218084008086),(1108,216198623187353614),(1109,1139547611231731879),(1110,1035930179346415643),(1111,8590114830),(1112,2031745),(1113,1035927978443661354),(1114,102816619372691),(1115,70374918799377),(1117,1121523314097250473),(1120,1040455773166362759),(1121,118211661627592),(1122,1121523315976298665),(1123,8670938089180433309847),(1124,1918659564040838266886),(1125,113643749955256794804297784),(1126,13208332681418425950255),(1127,3416435),(1128,11142315338119445266446),(1129,990907377078362251),(1130,100616455241779),(1131,999920077649698963),(1132,1116976274834137143),(1133,1058470170803527855),(1134,1071985919098314891),(1137,1139532765609935048),(1138,999917328333758611),(1141,11585073225236054728730),(1142,19193315345),(1144,8781438401940410212494),(1145,4722848401019082522671),(1146,15503909039),(1148,1121515066753458342),(1149,73148535446313658018480273),(1151,133605092835482),(1152,7084252354570109820987),(1153,999917328870465671),(1154,121510599164104),(1156,15906463915),(1157,4722848400468722704410),(1158,7084401006900703273116),(1161,1914056233065988110),(1164,136355885326525),(1165,16712106089),(1166,13208990287230585815078),(1167,1094477526070542490),(1170,1121530462131003561),(1174,1094496769738989718),(1175,1139539913240846490),(1176,70373106712624),(1177,1094498969164882074),(1178,999917328870744214),(1180,122059885224090),(1182,515043509127709532471063355532),(1185,563016481593032760),(1186,8590688344),(1187,1292566082363932698),(1188,1441220604597829661),(1189,186368428949510),(1190,11142090152090762821673),(1191,40686628233242),(1192,106115489833113),(1194,576509136183967766),(1195,576509136183967758),(1196,70374649970705),(1197,157234122432534),(1198,8590319642),(1199,1139541563380875469),(1200,8781492448434943303819),(1203,61057026490673648194666635),(1208,576509136654090262),(1209,3408000),(1211,100616656593031),(1212,106115422724249),(1215,102262299353139),(1216,576509136654090295),(1218,8486502191785355919560),(1219,307042076919304344603996602374),(1220,576491542320398358),(1221,4722911466257004249113),(1222,1004403334030155945),(1225,576524531696025650),(1226,157236001693722),(1227,133604757184693),(1229,136904701575337),(1230,10552240255272455733265),(1232,8781695141208057888968),(1234,1139547611231781064),(1235,9187523501482006995110),(1236,8228225255655572308142),(1238,9298276039463033012434),(1240,108816532174561988473061446),(1243,999914579554689163),(1245,1396163716999209010),(1246,626472924476863032754888368298),(1247,19193348113),(1248,193519952724033),(1251,1089987120515678387),(1252,8523395679382683443335),(1253,8590147606),(1254,9298230999068712870090),(1255,999917878962077719),(1256,869298093920821393),(1257,963872585039691799),(1258,198463056855046),(1259,3874275662226906292268),(1261,139104932790485),(1262,157240565358647),(1263,13651712129613700161634),(1267,9187550532427432255689),(1268,12619077197077225750535),(1269,1139547610627408053),(1271,183624683593798),(1272,1425423),(1274,1842129481448529934),(1275,12323911287394498347078),(1277,999917878961684551),(1279,1949911),(1280,11142887365091109683214),(1282,316944991036607071517747134482),(1283,224851335962630),(1284,15772475614),(1286,224306345467980),(1287,8389263389),(1288,576517383058546710),(1290,1139516821147566234),(1293,1089975025887764626),(1294,8929066404872709161106),(1298,63475173277808086433841299),(1299,8929224051753341321418),(1300,68723839295536),(1302,70729097265498520244568235),(1304,1666466566462398514),(1306,122060555894859),(1310,14832697501),(1311,1826902),(1312,1540294300318351379),(1313,136903762043084),(1315,136903761952921),(1316,224306613780509),(1318,1135043456009371735),(1320,136904701575369),(1323,1094496770006950035),(1324,1441220604597854256),(1325,1139540462862344349),(1326,139104932921525),(1328,1139547609687875765),(1329,562985691509047338),(1330,8929070911221921120426),(1331,1090000867967975594),(1333,576524531696156754),(1337,1139539913106366621),(1339,136905506881717),(1341,157233853972505),(1343,1139547611231625431),(1344,515041091276016255618669183112),(1345,127005875159175),(1346,127005875183751),(1347,175926223011896),(1349,53199119357155448965939336),(1352,1139547611231731889),(1354,1842129483596013582),(1355,100617059377302),(1356,134702725243034),(1357,999910181373714586),(1358,76473708738656327737770163),(1362,157236001693710),(1363,6368958884011645846577117779017768),(1369,1121529913046376658),(1371,851282596369686674),(1372,1094477525197996179),(1374,136905574113449),(1376,76473708765685620539818156),(1378,139104932790453),(1380,576493741612023834),(1381,1950089428668301334),(1389,1058448728716075162),(1390,224854087524358),(1391,14020966716625669070901),(1392,1747432393037717551),(1393,11806492703664504217625),(1394,1819489987075645487),(1395,102816485294234),(1396,106115422830749),(1399,1058449279075868826),(1402,122060556288147),(1405,1094478076094660755),(1406,3506241),(1407,70427603630808318149271692),(1408,9335174031210683580598),(1409,1121529913046163637),(1410,8671010152272834715817),(1411,103366643761299),(1413,1139532765609918618),(1417,1103514961828012178),(1419,1040449725516693654),(1421,98416425255046),(1423,8486502191235264069766),(1426,133605831139509),(1427,8966135551548611543186),(1428,4362567728),(1429,127005875363990),(1430,73147133372170714242826386),(1431,138554371711148),(1438,11437499272096421175334),(1439,1049460773398061206),(1440,134706416558269),(1442,8523395679932774949014),(1445,13651113095330943262770),(1446,1071985919098724522),(1448,1504258906229702670),(1449,8590319638),(1452,1540279456911474743),(1453,12483526683),(1456,1504328725218017294),(1461,8781492448984833540251),(1462,9335169527061367193780),(1463,824256600088977543),(1465,102816283992218),(1466,8781690634858845749382),(1472,1139544861848338604),(1473,71937949244090909535092874),(1475,1139539913509036205),(1476,8781492448434943377550),(1479,1053964372689502346),(1482,1058473471284658342),(1483,1139547611231781052),(1485,106115422920864),(1487,67103352950441142543122578),(1495,1058467972987986059),(1497,139100771664029),(1498,139101174456496),(1501,1139547610761617589),(1504,139104597115068),(1505,999920077649698973),(1512,106114617516192),(1516,8597218688323234226386),(1517,139101174358189),(1518,1071953480082833547),(1520,15772401839),(1521,118761685827734),(1524,1071984816164249742),(1525,1121518367436062921),(1528,15503966383),(1532,106114953126033),(1535,106115020071065),(1536,106114214731921),(1538,102265051635847),(1539,13208386729564038815782),(1541,138548129792081),(1542,85771571306524),(1543,1612345848116207654),(1544,842273747042107549),(1547,103916131229846),(1550,1121530459916198038),(1551,1121523862846480534),(1553,869293696008708268),(1554,8781442908838572515472),(1557,106115557187752),(1561,118209782366361),(1565,106115422871725),(1567,138554706436213),(1569,106115489980585),(1570,1058449279075877039),(1571,224852074258438),(1573,1841985993033531402),(1574,999920077112828061),(1576,1932092074401251350),(1584,1950159247186976782),(1586,8191349782456284315798),(1589,1099011915781955759),(1593,3431418685473402716189),(1598,122059884806219),(1599,118209782366355),(1607,11437499272096421175318),(1609,846779546028318867),(1613,139104933011688),(1614,1139516821147631786),(1617,1630433370859986986),(1619,133605092442262),(1620,23689814038),(1621,183623408468015),(1623,1396163716999208998),(1624,1288061932712206361),(1626,11806492703664571342873),(1628,1819518574713471015),(1630,19193520150),(1632,105562780344367),(1637,222659493994568),(1639,224308761436232),(1640,837770148085809267),(1642,846779546430816403),(1643,10847144907794660253719),(1644,129206240559238),(1648,1914089222441812010),(1650,213858971246598),(1653,8590688273),(1654,1292624905967648790),(1655,106114617417881),(1658,4612104892778641981480),(1659,792729753094307879),(1661,19647221518752543628550150),(1662,213858702778378),(1663,136904768585881),(1664,1414163272303001629),(1668,139101174472872),(1669,157233853874183),(1672,767614100285683728870908674075),(1673,2029376059480614297610),(1677,9335174031210683621558),(1678,110025605586145804856688682),(1679,1139547611231387805),(1682,9335174031760305217724),(1687,1089998668676251814),(1688,224854087524367),(1689,4362567736),(1696,76169411027718040785748122),(1699,139104932905141),(1700,7969898747490334834833),(1703,136904701452441),(1704,576519582752784426),(1705,4722884455657577725994),(1706,123323642009937538569273382),(1714,157236001693713),(1716,16643727447),(1722,11807051200050707832888),(1724,842269349062525062),(1726,157236001693743),(1746,1121515068699803817),(1748,261224173362364431),(1751,1179729),(1753,2064513),(1760,106114953125934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569703 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246c40a87f1102d 0x2c4c004869a8267 0x6c43989eb14ca 0xb020b7c0cf10f6) (w 0x22c4067816f13d6 0x36cc122887b0036 0x7861cd887a82df 0x2af40d0416f82de)) (q (w 0x17341cf81e98a32 0xdf455b82c101be 0x6c4588db306d6 0x5bc10dc2d710f6) (w 0x1dac07a88a882df 0xa0e2dd87da84af 0x3272145c36b0d99 0x1d5c3bf428f945a))) (q (q (w 0x5042218147073b 0x1ea415083330b56 0x22c43cc80cf0fb6 0x21cc2de861f0036) (w 0x93c34488cf109a 0x78414780b104d6 0x36cc43d824502de 0x6f60de86b4880b)) (q (w 0x1f6c44481ab1935 0x1dfc0de832d0542 0x6c45887990f52 0xdac1a3816f0162) (w 0x21ec2028db306fe 0x6c33882528357 0x21ea0dec0b110f6 0x24c0d5440597f2)))) (q (q (q (w 0x1c742de81328357 0x72429f41338a22 0x6c067851d1a4a 0x7260d5887b048a) (w 0x8f43b580f5103d 0x21ec2ec840512a2 0x1dfc439826b0162 0x5bc14787a9028e)) (q (w 0x8f220dc87b048a 0x93c0e485d9080a 0x106c19986b310ae 0x1ea415081330f96) (w 0x33c3ed826b0162 0x21ec122816f051e 0x1e643e9887b0736 0x1e62067c87b0036))) (q (q (w 0xa3e43d81c98036 0x7a644485cd03d1 0x4c078807d1191 0xbd4129826f060e) (w 0x14fc0d1824d167a 0xa840d580b10aa6 0xc1c22e4013839e 0x1a742b4856504de)) (q (w 0x4c3e585110266 0x1f4c2f280b10eb2 0x8f40de4013839e 0x131426089a080fb) (w 0x1dac03e899b0aa6 0x215c387863f0026 0xa8419686b30d62 0x1f6c28e87a90342))))) (q (q (q (q (w 0x6ac0b780b103d2 0xde41be83470bfe 0xa3c43d80cf06d6 0x32c4600876a8027) (w 0xa8419686b510de 0x6843bf81e90fb6 0xd1c0b780b10f52 0xdfc1b5837906fa)) (q (w 0x4c147887b019e 0x2412009cdb31162 0x184c30a83e30b22 0x21ec1bc85d90bea) (w 0x2c61eb8b9480fb 0x95a067c83f0fb5 0x148c2fd40f18126 0x16445218133958a))) (q (q (w 0x5be6d980130b26 0x24ba099c1331b65 0x290c34541ab8a72 0x6ac4d2851a837b) (w 0x6840de83a50b22 0x36cc43d837d06f2 0x6ae28380131412 0x13445ec8cff01e1)) (q (w 0x12f4099822f14ce 0x185c5cb886709f6 0x6ac0f0826b02de 0x141c50487cb035a) (w 0x36cc43d801b0f32 0x36bc04240f18026 0x3c43e0826b0512 0xdf41cd887b0036)))) (q (q (q (w 0xe6a042cdb310f6 0xdf40428a090e7a 0x2166d9887b0026 0x26520b7cd1b1521) (w 0x1c0c3bf8811028e 0xe6c0d6852506fe 0x5bc3e5850f0a8e 0x4c68d8b011936)) (q (w 0x1ea400d87c10f32 0x21ec6d980f100f6 0x8f41f6877e82df 0x1ec3d48aa512b6) (w 0x1f043cc81051b66 0x21bc43d801b01e2 0x1f0408282f50d46 0x1ea40b787db0542))) (q (q (w 0x1e646d980f100f6 0x6b40b7c87b0036 0x21ec00d87990f96 0x2c62a880b08357) (w 0xe6c12e81331352 0x214078824510f6 0x6ac504816f0346 0x17d2042cdb30026)) (q (w 0x266c2a980b10bce 0x5bc0d180851a12 0x3c40d58a090022 0x4c122887b1b66) (w 0x5941ef40139162 0x22c4009878b1886 0x290c562408590f6 0x22c403e8ac48163)))))) (q (q (q (q (q (w 0x21ec62181a1010a 0x1ca03ec0130f16 0x185c0b680a70826 0x99412188330b02) (w 0x219413f82070b26 0x1e2c042859f00fa 0x17ea039c87b0026 0x1e4260807d97d2)) (q (w 0x26540c2876b0f82 0x21bc009878b1962 0x1dfc0a3801b0f32 0x1cc1b587a906fe) (w 0x346c4de408590f6 0x23ac19887db03de 0x1dfc0a380850d6a 0x68445887990f52))) (q (q (w 0xdfc1be83470036 0x21ec039836b06f2 0x308c009878b0b3e 0xde41be80130f16) (w 0x1daa042c87b00e6 0x265465887c110e2 0x21bc38f85a90b7a 0xd1c47586b50d62)) (q (w 0x1444150837f0efe 0x1e2c28e88c50f96 0x7a43ed87d30026 0x22c410d837d0342) (w 0x21ec042807306f2 0x1cc1bf877f028e 0xdac3d4828f10f6 0x4e6d9887b00e6)))) (q (q (q (w 0x19aa039c2870eb5 0x2ae43ed40858026 0x3c613487da814f 0x1ea43db88210e75) (w 0x281c0c241338026 0x21bc506810301fa 0x20744a289cb0866 0x311a0b6c0130c86)) (q (w 0x21bc506804f011e 0x190c40e89450866 0x4c0b681470f42 0x311c1d78a48809f) (w 0x5b6009808f0302 0x5b44ca85cf0f21 0x4c40e886f0f62 0x1e843e6879082db))) (q (q (w 0x22bc2428aa501da 0x1ec440e886f02da 0x1ec43bb804f0026 0x4c4ae404f8a0e) (w 0xdbc6768aa482db 0xe820b7c10500f2 0xa040d041ab850e 0x100c39f41bd850a)) (q (w 0x18ec36a89f713de 0x10a42168045011e 0x116009881d0db6 0x764150830503ad) (w 0x10dc33188ec839f 0x2544b341e18026 0x1ec2c880b083d3 0x1f6a058c1651776))))) (q (q (q (q (w 0x1694162416588a6 0x8be15787da8437 0x1f6a11ec2b30fb5 0x17443ed4243856a) (w 0x95e2ea87da849b 0x1f6a12ec5b50fb5 0x145c3ed42698b72 0x9fe41687da84df)) (q (w 0x1f6a144c5a50a39 0x16cc3ed428f8b5e 0xace0098394855f 0x143215ac5a50585) (w 0x4c28442c38026 0xc1e2e687da858b 0x17b2198c5d30fb5 0x4c2f743338026))) (q (q (w 0xdf600985e886f3 0x1f6a1bfc0130bd5 0x11443ed4395889e 0xf7e22c87da87af) (w 0x142a1f6c0130c11 0x4c30344058026 0xae615c87da8837 0x1f6a160c5a50581)) (q (w 0xaec3ed42bd857a 0x10b600988ae8577 0x146a227c8ff0fb5 0x4c46544518b4a) (w 0x1166009894488a7 0x1f6a22ec9330fb5 0x4c4ac4471935a 0x11fe009898888eb)))) (q (q (q (w 0x2552249c0131315 0x4c4c044cf8026 0x1426009880089a3 0x1f6a285c0131009) (w 0x4c30e409d813a 0x145e00987408a1b 0x207228dc01312e5 0x4c3a1451d8026)) (q (w 0x149600989ca8a47 0x1f6a29cc7e70fb5 0x1694513453f94fe 0x15ae53b87da8a83) (w 0x1f6a2bac01315c5 0x4c406458194ae 0x16ae59387da8b27 0x20222d7cb250fb5))) (q (q (w 0x2c0c3ed45b18026 0x16d62d28b2c8b67 0x2d02240c5a50901 0x4c40545b98b4a) (w 0x173657d87da8b77 0x1f6a2e8c01314d5 0x5a43ed45d39112 0x1756009864282d3)) (q (w 0x2db22ecc5a5187d 0x169456045e78b4a 0xf3e2d283ce8bd3 0x1f6a2f5cc9b0fb5) (w 0x26943ed405980b2 0x17be00988028bdb 0x1f6a303c0131969 0xf543ed46098e36))))))) (q (q (q (q (q (q (w 0x184e65387da87ab 0x1f6a30dc01311e5 0x347c3ed461d8cf2 0x198e0098d528c87) (w 0x180a32dc0130cb5 0x4c5a946038026 0x19b60098ac88cd7 0x6e21d7c013075d)) (q (w 0x4c1e541b98026 0x19e600986be8797 0x1f6a1b0c01306c1 0x1694264404b8096) (w 0x8362d2820c8993 0xb7233dc5a50d3d 0x22ac3ed42dd8b4a 0x178600985e08d03))) (q (q (w 0x1f6a342c5a51061 0x4c02846898f9a 0x184630887da80a3 0x1f8a0a8c1510fb5) (w 0x188c3ed468b8b4a 0x11ae009846a8c47 0x52346c0131125 0x1ee43ed40158026)) (q (w 0xe5e1cb87da8d1f 0x1f6a34bc5a51435 0x4c45b469b90fe 0x1a7e00988b28d3b) (w 0x34ba111c0130445 0x247c3ed46a38b4a 0x15be2d2856e8d4f 0x1f6a356c0131261)))) (q (q (q (w 0x222c3ed439f873e 0x1ace2d288fa8d63 0x1b2235ac5a51625 0x4c18e46b98026) (w 0x1afe0098a04863b 0x1f6a007c013001d 0x4c508446588ca 0x1b360098d508d93)) (q (w 0xa9236bc9970fb5 0x4c07442a58026 0x626009818881d3 0x1f6a36ec01312e1) (w 0x169450e454f8a9e 0x18a631487da8dcb 0x264a014c0130051 0xcdc3ed46eb8026))) (q (q (w 0x1bb60098d74866f 0x9621abc01306ad 0x2acc3ed42598b4a 0x2de2d280b68e07) (w 0x1f6a389c01312ad 0x4c10b406180c2 0x2ce05987da842f 0x242a118c0130461)) (q (w 0x4c0e547198026 0x96e009825a8397 0x36a095c12b0fb5 0x4c11f40db8b4a) (w 0x7de00981f6847f 0x1f6a2c2c0130b09 0x4c6754495892a 0x1c7649687da8e37))))) (q (q (q (q (w 0x271a2bec0130af9 0x4c0f245a58b4a 0x12e625c87da83cb 0xc7a1ccc3990fb5) (w 0x4c1c3431f8026 0x176e2ed87da870f 0x192a395cc6b0fb5 0x19343ed40138026)) (q (w 0x49609287da8c97 0x1ea2027c04f0fb5 0x13146a4464d9042 0x1cfe0c588a48e77) (w 0xf623a0c0931401 0x35e41a1405b80b6 0x5945c747438b9a 0x1d361868d328e8b))) (q (q (w 0x1d4e291851119c1 0x1bc238cc2a10e31 0x13ec2a0475f8a12 0x10f22a0c3a907e6) (w 0xf561cb83d50822 0xe5a208c26f0a9d 0x1c04291443d87e6 0x1bd60a086f48a9f)) (q (w 0x172a24cc5070931 0x18f4390870b079a 0xf36182830b0ce6 0xc3c1bf86bd150d) (w 0xbc466b82ee8ce7 0x1ac62a886b08d7b 0x193c31180d70c25 0x12bc30145ab8b56)))) (q (q (q (w 0x1bc43998405058a 0x180e5f481a0895f 0xa22311c2d70581 0x99c131836f040e) (w 0xdbe0e181a10c3e 0x2c5ba82130511 0x1d9e1878a868e43 0x1db604f89010f75)) (q (w 0xa923bbc86d0a35 0x1e2a3bcc767108a 0x314428e477b8cd6 0x1db404f87a08f03) (w 0x122e435848a813f 0x12fc035818d1149 0x46408e812902a6 0xe82035c01b000a))) (q (q (w 0x1408c818d03ce 0x1a426141298036 0x634094885902ea 0x4fc00d80050232) (w 0x6c0028119031a 0x254408c406980d6 0x1d02094c01b000a 0x14343488baf0ce2)) (q (w 0x441b4878b0036 0x5d41dc855482eb 0x17a0bac43f10b2 0xeac5d783f50432) (w 0xdec04d801102ea 0x63408e8bd106d2 0x464073812700d6 0x5cc42c801b000a)))))) (q (q (q (q (q (w 0x107c034812902e2 0x1a60a9812910b2 0x112a035ca43173d 0x1e0422f80cd1296) (w 0x10404783b30d92 0x1ada04dc42d0a4a 0x128430e40cd8b7a 0x47617586ac81cf)) (q (w 0x49e51e814f02f1 0x1cb2094cc2b1889 0xd34680417189ee 0xfcc46184e082e7) (w 0xacc320818682eb 0x171a0f3c6c31022 0x3bc62542198c76 0x7fc57381bc86f7))) (q (q (w 0x107e1b68cd48743 0x8de49e82370519 0x10fe23b85010c31 0x112e0c187ed150d) (w 0xde419985c313ad 0xde621984048667 0x11de13682710c79 0x189c22a8115162d)) (q (w 0x113423784e08987 0x15fc3f6860689ef 0x138c57a815a8a03 0x236c0e2845082b7) (w 0x8a0e2c8130016 0x251c0c140238336 0x1f603c807c8aab 0x187c0df89a70a85)))) (q (q (q (w 0x12545a245438aa6 0x127a2bfc5070756 0x170e28383bf02ca 0x1e643ee80650f51) (w 0x126a2e3c7df0f6e 0x141c24a857f072a 0x184c052864e872b 0x170c1ca8b4d00b2)) (q (w 0x34ca052c26f0b3a 0x22c317439580ae 0x11c67e408b8122 0x2b84045825302da) (w 0xbbc26b80c70596 0x19c43ee805705e6 0x215c28b863f0f32 0x22e1c683950a46))) (q (q (w 0x2472048c6430fbd 0xdcc1a142cb8362 0xc2c0bd87de86e7 0x17543568b290f32) (w 0xa043db817b9b5e 0x187c011826b0e7a 0xe56082809a8047 0x7340c5801d1515)) (q (w 0x2e240de8037115a 0x23b403c81410eaa 0x41421685250136 0x15ac00887c10c3e) (w 0x1434408819b0942 0x4401187990a0e 0x7628387c1094a 0x2a9403c86030bf5))))) (q (q (q (q (w 0x1434408856b0c3e 0x141c00887c10f32 0x143200ec4a1003a 0x11d43ac40239022) (w 0x13cc44741cd96b6 0xbf432944958eba 0x121414b899501da 0x1d3c01e814712b6)) (q (w 0x126e60684371816 0x6140a583f70585 0x5ac27984ef0eea 0x1f0424d8405092a) (w 0x5ae28688110a0e 0x18cc0ed86490059 0x52c08180a30142 0x26fc476840d018a))) (q (q (w 0x1dd43a584f50106 0x14343288811023e 0x1294202816b0bfe 0x141c3e082c30946) (w 0x3f404480ac805b 0x2864ad84850206 0x1d3c50680831529 0x101401684f10142)) (q (w 0x204428387c10586 0xb63af8daf0a1a 0x20c476848513a5 0xb428387c1133a) (w 0x8c38a40a18046 0x2843a4874f0e96 0x8e28387c1005a 0x64a050c1910355)))) (q (q (q (w 0x1212051c34d028e 0x21bc13581ef03fe 0x51c28e8b290cda 0x46c51f40ad869a) (w 0x18cc21a83b6823f 0x1b6c080842b085e 0x220a0b5c51d085a 0x6ae08684c10a0e)) (q (w 0xe4a0edc4e90549 0x9e2e18027077e 0x22440c2864707d9 0x103c2c643938fbe) (w 0x22441c9816315be 0x764332886d0cbe 0x8cc3bf87df1292 0xe340c287eb0d76))) (q (q (w 0x1aec11983930456 0x58e1c681850fd6 0xe4e3db864d1a65 0x19b443782470909) (w 0x1dfc3d4851d0266 0x26fc3ac42478c9a 0x7640d78484876f 0x4cc437829d0442)) (q (w 0x14942f7866d0726 0x19343bf87a90a3a 0xc4409687dc835f 0x141c31b81a9167a) (w 0x40402187c10c5e 0x1dac2928485132a 0x18fc1aa835114f6 0x145c2f7831d10de)))))))) (q (q (q (q (q (q (q (w 0x50405f82a10a3a 0x55c3d480dd01aa 0x1e643e5814f0efe 0x35407840438a06) (w 0x224047821881ab 0x265433386e703aa 0x2fc06a87c1020a 0x10c28187990282)) (q (w 0x18b2021c141010a 0x147443784850126 0x53c3bf81570f52 0xba42f740438086) (w 0x19343d485250726 0x4142e78798810b 0x141c3e08525015a 0x53c3d4877f0086))) (q (q (w 0x2a9a021c14102ae 0x19142eb8a8703b2 0x78c37c40ad8d86 0x4b6283874481bb) (w 0x12f43ee831308b5 0x116a0abc4e90942 0xc4c27487dd0fea 0x1f7a10cc76b0fba)) (q (w 0x8640678509095e 0xeac1e38b8f0ac2 0x1dac13485bd08f6 0x24309810d01ae) (w 0x10c27084e91272 0x11b407440d787be 0x35c3e0804301f2 0x1fc09140f98f32)))) (q (q (q (w 0x62c019813e80ff 0x28f4071807f0eb2 0x149443784a316b6 0x13a428e85d508b2) (w 0x1f040828a470f52 0x10c49c84e101ae 0x1fe3cc80f907be 0x1f04021810501d1)) (q (w 0x193206bc0d7042a 0x1edc2e387790eae 0xa9437d86c30f32 0x1ddc20d40f98fba) (w 0x1edc134834f0b7a 0x1f7c1ef801b0576 0x1e6403f80d68247 0x35e09187a880ff))) (q (q (w 0x35c067821508b1 0x10c0a884e109d2 0x1fe1ef807f0576 0x9fc141857b0689) (w 0xf7c273807f000e 0x245c780090086 0x1f4a03fc3df0086 0x13941f5857b0ad2)) (q (w 0x1ccc387841b09d2 0x7bc28785090a46 0xa0c05380cf0fbe 0x16f402185cd068e) (w 0x1c004827f04d2 0x1b343e9412387be 0x246427283eb0af6 0x9a428781ef0246))))) (q (q (q (q (w 0x9fc14180a70b9a 0xf7c0218009000e 0x1f0415287dc814f 0x2a92091c4e90a0e) (w 0x35c2ea87990846 0x13942748123019e 0x10c0f786cd07d6 0x143c05385070f82)) (q (w 0x147443785090de2 0x1f4c03f83df0506 0x4405087b681af 0x106c3ac846d069e) (w 0x1ccc283871b08b2 0xa040ff42198a12 0x10a421781a11b5e 0xf043c587371176))) (q (q (w 0x15a41d2819703fa 0x13ac27283eb07f6 0x1f7c10c84e909de 0x24003824d019e) (w 0x141c3e08043017e 0x16f428780a70f52 0x1c3c28e86db04d2 0xa0c28c87d30a46)) (q (w 0x35e06b83df00fe 0x18bc2ff85e30c6d 0xff40fe81f5130e 0x15a42b189e90752) (w 0x2fc00483eb07f6 0x1c3c28e86e90db6 0x48c27242198a46 0xdf428581df0432)))) (q (q (q (w 0x1f4c06b87dd042a 0x1ea428387c10086 0x9a42de850f014e 0xa0c28487290de2) (w 0x1e6206bc07f07be 0x168c26880ed05f2 0x1ba43e087dd042a 0x8b420d41238a3a)) (q (w 0x1c2433b8ccb067a 0x10cc21a89b10e0e 0x179406787df008a 0x75429481a30246) (w 0x35c2b0826f0f96 0x142429187330e02 0xa0c134850f0b7a 0x141c3e083df017e))) (q (q (w 0x26c3e5404580fe 0x18fc17a81a316ea 0x33e3e081050a2e 0x13340be82410f7d) (w 0x33a06bc687040e 0x1fc283861f051e 0xaec3cc8007052e 0x1bcc21640cf808a)) (q (w 0x1d942b487b703fa 0x6841f587d3043e 0xed4272826f0aa6 0x1b242688a3d0f96) (w 0x1dfc0e984a107c6 0x256c17a85f70bea 0x11fc437870f0c7e 0x143c28e85230a2e)))))) (q (q (q (q (q (w 0xf7c02180cf04ba 0x90c14b80a70f52 0xaec3cc810501a2 0x1fc28387c1008a) (w 0x44677877e819f 0x21bc3b5805712b6 0x41428e849308fe 0x1f7428387c10f32)) (q (w 0x11414b82bb019e 0x11605387a900fe 0x1fe311877d0045 0x1ec3bf85830fbd) (w 0x1fa053c50712f2 0x44053862312a2 0x11402b83130ed6 0x141c10a87dd05ca))) (q (q (w 0x1f04082829708fe 0x41423f407f8a0e 0x188a053c5070f82 0xa1c5f4839b0876) (w 0x23b4552875900f2 0x6ca067c10505ca 0xecc222840710a2 0xb1416181d3076a)) (q (w 0x1bc417a848d16b2 0x199c3f5863f0dce 0x41414b83af019e 0x1f04082877b048a) (w 0x1acc297816e819f 0x36bc2a981a1026a 0xac436485b10f96 0x1dac00887c1020a)))) (q (q (q (w 0x141c06787b7061a 0x1fc05380450c3e 0x1bc3934123852e 0x36bc3ef803d0efe) (w 0x1ea431185b11782 0xc343b58a470246 0x12841f180cf0f6e 0x1fc05385f70bea)) (q (w 0xa5c022804305ca 0xf6283861f01a2 0x16c2053cc1d0021 0x11b4067c6dd084a) (w 0x1f043b580f7085a 0xa0401c8b828247 0x187c004836f0386 0x1b40c580da82df))) (q (q (w 0x11643bf8daf09d2 0x1f7410a80a3070e 0x4454b80a70342 0xab43db87a90246) (w 0xf43cc801b0f1a 0x2c6c02285070f82 0x17ba01ec0070012 0x6c3d4864d16b6)) (q (w 0xd427e885e81b7 0x2c6c06880358316 0xab400d80070012 0x77e06f80430eae) (w 0x147436d8daf16a1 0x16845c142078f96 0x81e00482070386 0x20c1038a970341))))) (q (q (q (q (w 0x36c0ef87590072 0x1c0048b1b052e 0xd201cc2ad0f82 0x8e40b9877f0eae) (w 0x24c28d850d109a 0xa5c02180390f16 0x1c0048b1b01a2 0x1edc15687a901be)) (q (w 0x13a434640358036 0xe63ac8b5b09c2 0x78413b827919e9 0x20c1a785f1075e) (w 0x6343ef87b7020a 0x1d643b480390eae 0x1e643d48043000e 0x43e087877e8073))) (q (q (w 0x49c08741738316 0xa5c0b981370066 0x1c0048b1b01a2 0x217c0c880f88067) (w 0x24e4270873b09d2 0x41401987df1616 0x2c6c06880430072 0x1ea406f80070012)) (q (w 0xb1c0ce86230f32 0x1f0401a80450582 0x13a423682c48067 0x10c28486f109c2) (w 0xf4019c03301be 0x2c6c58b847c806b 0x10c06f80070012 0x3e602b84c88073)))) (q (q (q (w 0x1c087cb17163d 0x2458d80350086 0xd601e80df000e 0xbd465c81b10c71) (w 0x3192093c1051376 0x24e446b80071636 0xf402180df0012 0x21bc6be4137806a)) (q (w 0x6363c581738a3a 0x1e620efc1050859 0x2f843e082b7031a 0x10c06f8009171e) (w 0xf609b8035007a 0x15a09bc5790c41 0x41469982310bea 0x48c00881e30f32))) (q (q (w 0x1f0443e80bd0f6e 0x6361a083470a0e 0x78625085f70429 0x4fc07c806f148d) (w 0x38c0c581e302ee 0x68409180310022 0x19bc6d786af083e 0x11422c85b109d2)) (q (w 0x7840218b730a0e 0xf40218507031a 0x17f439d81ea81f3 0xb14250846d0276) (w 0x37209fc5090de2 0x6ba06ec009056e 0x2d6c0b1417796b6 0xd416d82c0831b))))))) (q (q (q (q (q (q (w 0x4dc27341af808a 0x37c0048043171e 0x9ac1cd87b6826f 0x1a843b5881f10aa) (w 0x18143cc80110126 0x7bc14b80070012 0x4dc021878b0686 0x43a09bc0430686)) (q (w 0x1c0048b1b0a0e 0x2d2c3e5410f81be 0x146c03f88c5119e 0x1f4c1448b8f0496) (w 0x43c09b8aef1926 0xa5c06f803d0b7a 0x243028799008a 0x10c1a080070086))) (q (q (w 0x4de0f7869e80ff 0x141c58b84c3068a 0xbf43cc41e18086 0x3b40f087c1020a) (w 0xff436741e18cd6 0x36a41fd8c470946 0xebc272808f019e 0x16e45528105132a)) (q (w 0x2e3c28380f90f82 0x1e2c0f18adb0f32 0x2428e886f03c2 0x1fc1918045017e) (w 0x14043cc40f98086 0x1e2c00882fd0ed6 0x28241f58b6083c3 0xdac3db81e109c6)))) (q (q (q (w 0x147436d87c1068e 0x78656d878b0126 0xe2a0f5c01b0525 0xc40cd819d0c02) (w 0x76c09f87dc8063 0x78427485b910ce 0x36402280070062 0x8e428486f101a6)) (q (w 0x7ac220876b0a1a 0x2b6c3c5807f0126 0x21bc07c84550f82 0xa4a018c0430a3a) (w 0x1f0406c807f182e 0x147443780f908aa 0xd12069c78b0126 0xc406981a10416))) (q (q (w 0x3502018c04315b6 0x3660cf836706e2 0x109c2c582210acd 0x10b447681d90d2a) (w 0x1dfc11982451292 0xd941b680d30f6e 0x1f7c06c81a1058e 0x142435d807f017a)) (q (w 0x1f4c291870f10de 0x3743cc8105091e 0x11543e084430062 0x10c28e86e901f2) (w 0x16840dd88f081a7 0x23b43c580790eb2 0x14744378173085a 0x123c0ea80d3020a))))) (q (q (q (q (w 0xc406e8799020a 0x3e422a87c10886 0xc6021851d0dd2 0x10b404183a10eb1) (w 0x1f0408281730f16 0x16e4087879909c2 0x37c01e878d066a 0x24003807f0062)) (q (w 0x2ea018c0450086 0x16a428887d301ae 0x1f2c228851b119e 0x2a5c06d824b02de) (w 0x10c30f81230022 0x2c6c0688297008a 0x16f416d80070012 0xc40d78039006a))) (q (q (w 0xc40d780390066 0xd628887d28067 0x10cc1d989ef0ba9 0x18ec33f8a0d0366) (w 0x52c04780cf0c72 0x1b6c3358525085a 0xbd401cc1d30a3a 0x145c23f863f007b)) (q (w 0xc43d482a1017e 0x1fe3e08105008a 0x48c03f88230f31 0xcc63f407f8066) (w 0x1382068c07f0177 0xc4c3ee8beb147a 0x3d4658847f0efe 0xa8428e886f0ed6)))) (q (q (q (w 0xd1c4e840d38f32 0x5b42f787590f16 0x38c5ad8177137e 0x1e6415080d30132) (w 0x2fc28e886f01a2 0x11401887a90086 0xce03f84550066 0xa84082803d191d)) (q (w 0x145c31f80d10f32 0x2fc01985070f82 0xce02280310f52 0xf61a3834f0121) (w 0x1fe2e9852f0bd5 0x1e2c3388acb0a19 0x1bdc13140918f32 0x68c3bd85a11af2))) (q (q (w 0x1e6428686a505ea 0x184c07682970036 0xaf41df823d0aee 0x12441fa89b68133) (w 0x2641a240bf897e 0x59424c857700b2 0x141c0048119017e 0xcc00540098036)) (q (w 0xd12004c0090133 0x2fe04c857700b2 0x24e450a846f0a09 0x5942bb805909c2) (w 0x2fc04c82bd00d2 0x184a004c5070012 0x2600480698aee 0x1cd41cb84190839)))))) (q (q (q (q (q (w 0x12fc23a87590322 0x7c0b484a10732 0x7e2838165093e 0x14fc30a8331114d) (w 0xb143ef84e906d6 0x12840b2850708e6 0x1fac378800902d2 0x1e6400f876b14f6)) (q (w 0x1f7200fc0090036 0xdac29f8615019a 0x11cc16287df09d2 0x199c3f587f70de2) (w 0x3b408881830ed6 0x1dfc0b484a1003e 0x504004801b0f32 0xa5c178401f82aa))) (q (q (w 0x16f437d82690d4a 0x1f741898157058a 0x13a4391806b0ed6 0x24e425080ed0222) (w 0x5a4273861309c2 0x24003801f02ca 0x1e283801b0f32 0x3c41c80410305)) (q (w 0x1bec36188110cb2 0x1e643b582c511b2 0x45c08884e900d6 0x184c270893901da) (w 0x128401981650a0e 0x57c162400982d2 0x1fac32a86f10242 0x3d42358a7b0cce)))) (q (q (q (w 0x45c181400f861a 0x16bc0d0401f8572 0x14643c58281050a 0x105c1f980930172) (w 0xf5447187590db2 0xefc3ef847509f6 0x15c24f82cf075a 0x209c3148111097e)) (q (w 0x5543bf800f0ed6 0x1c3db80090282 0x1e640b484a10732 0x141c0b28903003e) (w 0x1cac41e8918800f 0x1d0c57381bd0c22 0x12641d682090f16 0x46434e84bf0eb2))) (q (q (w 0x1641f584e90d4e 0x138449c860901da 0x15dc034800b09ce 0xcc0b28507000e) (w 0x262118184800f 0x2a2007c5070e39 0x141c472401f8b3e 0x1a600d85b480b3)) (q (w 0x166a035c50709ed 0xca412740a986d6 0x1a440c280b98bae 0x59c286886f0d86) (w 0x1e9c03287d6817f 0x3363ec87970f6a 0x27bc25284a309e9 0x148c42385d51382))))) (q (q (q (q (w 0x8ba068c5090de2 0xd6408587890e42 0x150c5428b2b07ce 0x141c30f889f0386) (w 0x89c4eb40d38022 0x34cc356843505aa 0x35e1c3850b0bc2 0x3663cf830f0f8e)) (q (w 0x301a06dc16509c1 0x235419740dd8a9e 0x37e0c28665109a 0x3e61d98a411b51) (w 0x344a087cb5b048d 0xcba08cc7a90692 0x2a090c32d008e 0x4e409e80e3005e))) (q (q (w 0x141c5d7402f8316 0x17bc174852481c7 0x12dc0f482948273 0x1c7c1e6413d8426) (w 0x1ab4288834b0e02 0x28a459485230a2e 0x2ca209fc7d309ae 0x14720abc36303ca)) (q (w 0x1fca0afc3b30722 0x25fc3cc41678426 0x10ac20085d482d3 0x5be28e86db0866) (w 0xbd20d7c0ef0c71 0x1a9415086570492 0x18cc08441d38a1a 0xd2c0e886948213)))) (q (q (q (w 0x1d9c26b882f0692 0x71c1df854483b7 0x7961fa8a9a83c3 0x11c20f4ca3d0879) (w 0x24d41d541eb8a32 0x88c28642078a0e 0x8b608285248433 0xb0a11ec0a10f15)) (q (w 0x333c506848d0792 0x124366424189de 0x7644a64243808e 0x9264438da4848f) (w 0x323c17a81490071 0x80c3c54039932a 0x9760ac83da849f 0x1d32131ca990bed))) (q (q (w 0x102c22c4277869e 0x33e067842c84f3 0x3de3698a3f01ee 0xbca141c3d70e05) (w 0x307a0f3c1e70346 0x1b7c43a4293828a 0x27bc27584350192 0x11642d886e7108e)) (q (w 0x1daa064c5170a46 0x1240af40f781ee 0x1b2c2238089030a 0x1b9c42389ef086a) (w 0x11642d881031022 0x1b2428685170a46 0x42c390415f8766 0x1e444f8a851656))))))))) (q (q (q (q (q (q (q (q (w 0x3dc283861f030e 0x3b4595429d8386 0x3dc008829d055b 0xac62838214853b) (w 0xa7628e886f0539 0x33c15bc1050f31 0xaf651f82b1053a 0x2b140d0873d0b11)) (q (w 0x28f40bc42c18c3e 0xa54594809f0316 0x5a417a417984d6 0x5e413381a3052b) (w 0x17dc16f82e10f32 0x1a9407b861f0342 0x1e429281410a1a 0x9ac0bd4179885a))) (q (q (w 0x29440bc801f0b12 0x10b403c861f0582 0x2322160c7b71336 0xbd4182830b0546) (w 0xdc0d18799195e 0x1a9456281a1043e 0x149402080790a1a 0x141c3e0842d011e)) (q (w 0x68c14a87988083 0x1045288179006e 0x1e44cd850d0d4a 0xde3db842d0582) (w 0x1061318b890341 0x10b40a08079006e 0xadc4cd861f0a4a 0x128428387c1094a)))) (q (q (q (w 0x3dc15e829d0022 0x10630f8040806f 0xdc28380cf0f81 0x141c14e87c1056e) (w 0x5e61c781ce806f 0x52c0c441cf991e 0x6cc33e86330112 0xa8464782f50622)) (q (w 0x122a0c4c50d0d4a 0x1e4a0d9c4cf0dea 0x21a40af42638d16 0x21bc2168aa50236) (w 0x129c067411b8a3a 0x46c0c08661052b 0x57c3e5411b842e 0xaf63e08215053b))) (q (q (w 0x682160c507006e 0x384342820d170e 0x195a106c45101ee 0x5a43cc89bb02f2) (w 0x3dc00882450f6e 0x1a9428d884d0f82 0x15843d485070a1a 0x114429082c1041a)) (q (w 0x5e607b8011006e 0x291c4ed82490341 0x12c45a684cd14c2 0x5e410884d511b6) (w 0x3dc008861f0582 0x23e20bcc03708a2 0xc020a2c5fb028a 0x128406780ed0526))))) (q (q (q (q (w 0xecc28b86ff028a 0x74e0e9842c828b 0x10b40a080790081 0x10628e886f0306) (w 0x141c0d081450429 0x1a1401b8a3f0f96 0x28fc14e80f70022 0x68c6074145806e)) (q (w 0x8542fd8cd10a8e 0x145c37f84a10f96 0xa740cf8507006e 0x78c0a28037147e) (w 0x74a0a2c0f70022 0x1edc3d48799020a 0x51428387c10c3e 0x10411885fa83a7))) (q (q (w 0x275208fc11f0f9e 0x2a944d881b10112 0x1f4c3cc85110b76 0x129408f83b31482) (w 0x3dc00884a1094e 0x74c28e86e910de 0x1f040bc85170dfe 0xa7401b8507028a)) (q (w 0xde28387c1006e 0x414552807d0081 0x10628e886f0c3e 0x1f628682390f15) (w 0x3dc08fc0a10059 0x33bc07b4145806e 0x4ec250871282f3 0x71401080790032)))) (q (q (q (w 0x5646d7800b05b2 0x2c1c19f814109b6 0x4a41b28ae7050e 0x8442f98b050342) (w 0x3dc30f8179028a 0x30ec01b4019806e 0x36bc507877e8043 0xdc07b8b9b0322)) (q (w 0x6841e782288253 0x1ec01087df0252 0xa242838179028a 0x3dc0088019006e) (w 0xdc67781448033 0x4a209dc0f70022 0x4a601b80f717fe 0x4409480210341))) (q (q (w 0x141c03d87df01ee 0x1dca010c0370276 0x46c507804112f2 0x12840108c011b5e) (w 0x4ec03d87df053a 0x6c3e080f70022 0x6600c8507006e 0x640e1822f05f5)) (q (w 0xde35281e68043 0xe0412b84110095 0xda025c0190166 0x291c35840378c3e) (w 0x3dc03084670da2 0x36bc2d8411b8032 0x4ee5ad822c8253 0x1f0400880210f32)))))) (q (q (q (q (q (w 0x10820a2c0f70a0e 0x6c60e181a10502 0x1e64283813b0f81 0x5140d0828107ce) (w 0x4ee07b802d0022 0xa1404085db0439 0x141c30f819b0376 0x20607b80110032)) (q (w 0x4ee07b802d0276 0x51628686c30b8d 0x3dc00880210096 0x136436b40218276) (w 0x62c037873f02fe 0x13145238a3d0252 0x394010856b0942 0x8600c80f70276))) (q (q (w 0x12e6d783870fb9 0x1f0407b80110362 0x1e62037c0210a0e 0x141c072c7c103be) (w 0x177411d826500f2 0x187c27f83830c2e 0x1bc0a280f70022 0x1be09d80210342)) (q (w 0x2c157884b11a5 0x34c1ac8a3d0576 0x141c5428d4f004a 0x9607b80110032) (w 0xdc0ec830510a5 0x3dc008817b020a 0x36bc2ea84ef0a1a 0x35943a840378fbe)))) (q (q (q (w 0x128c252886f006e 0x1f04094851d0f32 0x9408d821f0a0e 0x1bc01081a10276) (w 0x2a9410281fe806f 0x4400c80450016 0x1474437879901ee 0x1f0401b82810ab2)) (q (w 0x9407b80110a0e 0x1bc01081a10276 0x9602587c08043 0x8404080378a0e) (w 0x266c2508128808b 0x860108081008a 0xd1c1f4862b0bad 0x18541d580af0156))) (q (q (w 0x132c2c8826b00be 0xaa4109844309b2 0xf141fc8167012a 0x2c076833704d2) (w 0x49411782571032 0x64283861f0dde 0x892022c0f70022 0x25c025c00b0576)) (q (w 0x7e0d0801f00ea 0xb4027855b008a 0x1f0407b80110032 0x682022c0210a0e) (w 0x11427f80b314e6 0xaa400540458032 0x17e07b8011050a 0x129c3e783890eb5))))) (q (q (q (q (w 0x1eca037cdaf0366 0x1be03787510712 0x336402f802309fe 0x2a5c4bb80ed0216) (w 0x1f0407b8011008a 0x2ca2022c0210a0e 0x4407082a904d6 0x13c04f801f01ee)) (q (w 0x11407b8011005a 0x4f4154401f8032 0x38440c884b07f2 0xb607b80110c3e) (w 0xaec085814f1449 0x1d40f6800b07be 0x62c01681a10502 0x3dc008801f006e))) (q (q (w 0x2cbc037401f8032 0x2c66c805f02ce 0x2a5c4bb80ed0216 0x187c022801f0336) (w 0x141c3e080f70022 0x26c3e7401f8042 0x1f0400c802d852a 0x141c3e082b70a0e)) (q (w 0x7e00f80378042 0x640dc809b0ea9 0x11601085070f82 0x934262855d0be9) (w 0x3dc00c819d0ad6 0x6403a804a809f 0x2632025c0f71032 0x13c02581a1050a)))) (q (q (q (w 0x1482025c0f70022 0xaec00580a7051e 0x4440c801905fa 0x3b4022404f81ee) (w 0x7c010804b009e 0x12e00e80ce808b 0xadc010801f01ee 0x6428387c1008a)) (q (w 0x11601087ca803f 0x118406480a309e9 0x11e421987b70f52 0x1f742d884590d96) (w 0x1ba43e083b30562 0x114283851d1086 0x32201bc0370032 0x151c3ef85fb0942))) (q (q (w 0xc040d185270d02 0x1141d9809b01da 0x1bfc00c85070f82 0x11601b80210a2e) (w 0x1f7c06784870191 0x740c78443073e 0x14643e0801901ee 0x141c022851d0dd2)) (q (w 0x7601b8021003e 0x2dbc005810b0d11 0x4400c82b908ae 0x35a4067401f81ee) (w 0x1f0415b85070f82 0x8600e801f0a0e 0x4201bc6530859 0x141c3e080f70082))))))) (q (q (q (q (q (q (w 0x10425080ce8083 0x141c00f87c1006e 0x2dca01bc021003a 0xa0404b8b6b04fe) (w 0x187c1018961026a 0x11607b80110032 0x128400c856b0b2d 0x141c3e08045019e)) (q (w 0xadc010801d006e 0x74283801f0f82 0x7400f8798806f 0x114082804a808b) (w 0xdc3e0801901ee 0x8400e801f0a0e 0x3dc08f80108033 0x284008401d8032))) (q (q (w 0x1ec526801901ee 0x3dc0088179003a 0x7600c85070f82 0x283c25080410ee5) (w 0x36bc03d87df0052 0x5e400e80a10046 0x6400d80f70022 0x9b405640118a0e)) (q (w 0x763a385148033 0x6d200fc2ad0a49 0x15342e083490ce6 0x1c2c3678ae10cfa) (w 0x5c31d862f0c66 0x445f0401784e2 0x2cac463889e8043 0x5b400f878a8047)))) (q (q (q (w 0xa62558cd0803f 0xde21984ef0809 0x18f4020c4b30395 0x19e2022c037062a) (w 0xc6418a81b515ca 0xdc2db81ca8097 0x12c2ab86c11086 0xdec31986390cfa)) (q (w 0x1aa2025c34f01e6 0x135c3cf404f808a 0x1284306405f9452 0x14742d888110db6) (w 0x2a6a037c0110a1a 0x1e2a03ac01102ea 0x4431040818042 0x225204fc59d012f))) (q (q (w 0x9c413680d719ca 0x33c0b680bf0206 0x2832050c4a70126 0x23c3788add006e) (w 0x10b406785090a4a 0x119446e86088147 0x9c32782f71636 0x9e137859d014a)) (q (w 0x1eb2052c30f064d 0x41405140a7854a 0x1bc4152879d0fca 0x79446140ab8a12) (w 0x2b6008815309c2 0x155a057c4970601 0x32635d86f1008a 0x34e44f805d0c61))))) (q (q (q (q (w 0x1cbc06bca0d0395 0x1be21b806e81c3 0x5243e9801711a1 0x11e405f816f0296) (w 0x147c049801f0cd6 0x1424378850d0d22 0x98c3c587dd0f52 0x1af200bc09f0512)) (q (w 0x18dc33a8ce502da 0xd2c1a4810103a2 0x135c3b38327167a 0x1aec3cc805702d2) (w 0x1ea428b863f0a12 0x5e28f80170fba 0x2cac11f80ed12b5 0x72a07bc14709e6))) (q (q (w 0xdc23c86cf095a 0x5e00b87b68217 0x51c1a681390d71 0x172208dc5090d76) (w 0x1754061841b0812 0x30e2848733069e 0x9042e483570c79 0x129425180c309de)) (q (w 0x504185830501d2 0xc9c37887330dd2 0x414284851d0a4a 0x1b1c00540c38022) (w 0x44092c581023f 0x4d60088bf08253 0x10e424284e9047d 0x24c019877f16b6)))) (q (q (q (w 0x13fc092413b8022 0xf2a092c01102ca 0x24d407681131952 0x4ec09484e9147a) (w 0x2843e081651392 0x27c28f81350f16 0x443d487dd002e 0x4a609a878a8143)) (q (w 0x11e425089d70bc1 0x3b41a48843001e 0xc9c6998afd044e 0x17e3cc830f00be) (w 0x1afa052c1050149 0x12ec667831b15ba 0x3f4081834f0aae 0x33406780d9086a))) (q (q (w 0x2ac1c385090d76 0x1f0425380a10a3e 0x1f02055c09f0fba 0x49404240cd8c26) (w 0x184c24f8141077e 0xc3c0b2832701da 0x1e62042c7990022 0x1ea404287c1014a)) (q (w 0x27c05087dd002e 0x1ea402f80aa810b 0x1f7400b851f010a 0x149200bc7b70142) (w 0x2e202fc42d1a62 0x62042c18519f6 0x1f7c0cb8a29069e 0xde200cc50d0f52)))))) (q (q (q (q (q (w 0x66431e86c51492 0x33dc3c540a186b6 0x442af856c814b 0x5242ba81088157) (w 0x24c0b680850296 0x34055878b0cd6 0x142435d82e50ada 0x1434348851d10de)) (q (w 0x462055c0110906 0xd2c0d489bf0296 0x1d9c1938b3d03b6 0x22c3cc805702d2) (w 0x1aec3e582bd0156 0x18fc28e886f0a12 0x1ea43ee80170a2e 0x7d42c585648117))) (q (q (w 0x172c1928d1c8157 0xd2c31e87170e4a 0x36628b871f0692 0x4260fa822b0ac9) (w 0x3640ee81d101b9 0x3662888d330d5a 0x1eda08cc0f3035d 0xe543ce408b8116)) (q (w 0x13a417184e0824b 0x440b2839c827b 0x440e08300828b 0x2143c58057029f) (w 0x13d4234850b062e 0x138422184890792 0x101c07681810206 0xe1c15280e909d2)))) (q (q (q (w 0x51c0a287c1094e 0x21bc28486f10d76 0x1434348851d0dd2 0x22c0a087a90fba) (w 0x15b2042c7df0022 0x5163098011022e 0x33607681050199 0x47a0b3c16d0f15)) (q (w 0x53c4f8411f8022 0x21bc0c280ed0fba 0x53e04285250a3a 0xe5c10383f30a31) (w 0x13fc04e81650b56 0x3d43c187c10ede 0x3b43ce811b020a 0x15c421f8206813b))) (q (q (w 0x238c1a3843907e6 0x3543b3851910ce 0x16ac309800f126a 0x35600881650f32) (w 0x3543e089950f31 0x1aec04587a9013a 0x147443780ed0a12 0x21400b814f0a4a)) (q (w 0x14640f484be813b 0x5942d5800f126a 0x3d43c287c10ee2 0x1ebc3cf811b020a) (w 0x53c29280ed013a 0x44042808b002e 0x2761f988e2810b 0x3563ce81391a65))))) (q (q (q (q (w 0x15b4085800d0c75 0x5143d6414f8022 0x1e6c09e80a682eb 0x147437486f10f4a) (w 0x443e081410a12 0x5c045814102ea 0x24c2af878a814f 0x59449a849f0786)) (q (w 0x2240a7413d8022 0x3b409e87c101fa 0x21bc0538525030a 0x214284851d0de2) (w 0x29e00b87ad0116 0x4f65a883ff085d 0x2c27c83f903d5 0x36c08b81450f06))) (q (q (w 0x5940a88613089e 0x4f20a2c0110282 0xb41d981810206 0x15843e7851d0db6) (w 0x6041fb413d8292 0x1bc401680370d96 0x1474374886f0a12 0x117423884430f9e)) (q (w 0x52c0a0813d0a32 0x17fc0a381450f82 0x8840cc413d8022 0x18e434c82a714c6) (w 0x76401681030006 0xd3c69983171452 0x1f040a4814b05ca 0x17fc0a38145027a)))) (q (q (q (w 0x214053808b002e 0x764110804e827b 0x1bc41978a590592 0x19943f5884d0d76) (w 0xd3c0c1844b0aaa 0xfac4a7878a809f 0x28f41d683970abe 0x2c7c49a849f180a)) (q (w 0xb9402780ed0c26 0x13b2027c01102ca 0x764063c317018e 0x34cc29285ef0cda) (w 0xd3c172804f1452 0x3f416484ec809f 0x14942f7866d03b2 0x13c3e08a291a66))) (q (q (w 0xb94053834f027a 0x13e042808b002e 0x11fc21680cb1b51 0x1e3c2ff850502ba) (w 0x36c49c806b01da 0x21400b81650c26 0x504027803f0116 0x1e6c067406b8022)) (q (w 0x1ac053c7c1020a 0x1ae292804f0f1e 0xb3c1cb84fd0ee9 0x1d8c25084bf07e6) (w 0x1ac07680f5001e 0x22c00b85ab0a32 0x13c01f878f010a 0xfe027878f014e)))))))) (q (q (q (q (q (q (w 0x184c088810d0015 0x14642ef81410256 0x1e642d5811b0272 0x1f3a035c34f1a66) (w 0x50c03587c1024a 0x13c01f834f1a66 0x29e0458017010a 0x110c66783c90911)) (q (w 0x13a40c084e10e5e 0x21a4152838701d2 0x5040a580a700ca 0x1ba443786f10d76) (w 0x1ac3e085090a3a 0xfc1a78d330286 0x5c0458085009e 0x31c29240178022))) (q (q (w 0x35409c85ef0cda 0x28a469981d9002e 0x214027803f069e 0x8fc0c240178116) (w 0x5e00b87b6807f 0x70c59580291849 0xa2413940298b3a 0x23c68540298052)) (q (w 0x19608a80f0809f 0x2bfa035c1c701d5 0x2b4033826b032a 0xc0407687e1103e) (w 0x36bc0cb80970a66 0x1e2c049805b0862 0x1544433872d17e2 0x152033c011002e)))) (q (q (q (w 0x654029804d010e 0xfd405684e316b6 0x13600881970016 0xc0424888f919a1) (w 0x19c18f80970a66 0x27c5f8878b0126 0x1dfa02ac011002e 0x19e5ad803f807e)) (q (w 0x8da042c4e909fe 0x165430b8383032a 0x17ea038c72d00e2 0x1c40d04087897a) (w 0xd4a038c4311b5e 0x24345ad804d022e 0x6842ca86170706 0x2974305878b032e))) (q (q (w 0x2fc404388670e5a 0xc7c22a8011002e 0x2974043886700e2 0x27c144860b00aa) (w 0x2fc43c5805b0126 0x13600887a9002e 0x1562748a3d0319 0x16e5ad866f02c5)) (q (w 0x1d43f0814101bd 0x158402a805b015a 0x1563ef834f0aa2 0x1e404980230f15) (w 0x138a02ac52f00aa 0x2c1fc88dd139a 0x1674019805503c2 0x23d43c540558022))))) (q (q (q (q (w 0x15602a801680e3 0x157c00580950045 0x1fac2de84ae8047 0x14f40768cbd0bf2) (w 0x15842748a3d097a 0x8c01440758022 0x15241e380748047 0x24c3b5805b01c6)) (q (w 0xfe4011878b107a 0x158401987df0016 0x154008801700d6 0x34a011c04d0f52) (w 0x28f42f884df00f2 0x3b43bf826b02a6 0xc041a780f717ba 0x154401987df0016))) (q (q (w 0x2bc00881c30b42 0xa240e1855f0a76 0x28f40334029802e 0x19bc01f405589d2) (w 0x1f84541403f96b6 0x3bc025405b8132 0xfc056805a8097 0x24c00b855100aa)) (q (w 0x13401180290f16 0x1fac06440298f52 0x12c138826d197a 0x1dac1a7803b0b26) (w 0xb940cb87df00b6 0x1e2c41e80930a3e 0x8c014828904e6 0x8e3d48017009a)))) (q (q (q (w 0x2145238baf005d 0x3b4660876b021e 0x24c33580b90882 0x1aec2a080210f16) (w 0x1a4428e886f0a12 0x4400b87c10a1a 0x2cac017807c8053 0xfe40768181148e)) (q (w 0x2d6c05b80a307e6 0x50401987df0246 0x4400b87c1003e 0x8c00f87a90052) (w 0x13fc1fa872c8053 0x2d6c05b856f1a9e 0x440a080330246 0x2b7406b402f803e))) (q (q (w 0x1f7c05180370206 0x1424378802f007f 0x8c01487c1003e 0x21a011c7a9002e) (w 0x14fc30e40298aa2 0x1f7c07b878a805f 0x594325877f0276 0x1a6a025c017005e)) (q (w 0x1361d283a7097a 0x272402586c70131 0x9e008802702ca 0x73417f8053025d) (w 0x2cc03f84e302b6 0x684146802b082a 0x1a3c030872d098e 0x2af404f85ed10ce)))))) (q (q (q (w 0x4d430e84a1060e 0x17aa015c011002e 0xae00b802b0aa2 0x12e008815303c9) (w 0xb9409a80190f15 0x8c013802b013e 0x28340af40198f52 0x5840db82608047)) (q (w 0x18c271817d00ba 0x22040ca801102a6 0x3b433d4027889a 0xa42015c011085a) (w 0x1d6404c81a104d6 0x14e27f8133032a 0x6f414880270d8d 0x443ac80990342))) (q (q (w 0x30cc015807900a6 0x11f46a380210436 0x1a142af801900de 0x27ec2dd4027802e) (w 0x4422c87d30942 0x77416888528057 0x13ac05585a70762 0x16ec06e8a290aae)) (q (w 0x1aec3e987df0a22 0xac28b871f0a12 0xc0429084430346 0x10b4076800b163e) (w 0x157c23e845102de 0x2b8022 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,220453289410566),(3,14429937778),(4,157235599204378),(7,118761685434482),(8,223),(9,4612167936026800963631),(10,463901001343385614),(11,16644571322),(12,1040437079522598977),(13,1581239),(14,4206335084793312657414),(15,15503646746),(16,1925295),(17,1837531876798685260),(18,16644751504),(19,626462646725594199869314981953),(20,136904701567177),(21,492770742648872698316552938275343065112590),(22,1117019159076200470),(23,139104932782194),(24,1532051),(25,147),(26,128650578813027),(27,23623344205),(28,767609266796181198983511031830),(30,9187185676525379231803),(31,1585405613138468891),(32,1837662170402881561),(33,1269907),(34,106390084104871109575639065),(37,112713364906123),(38,1121523315238314098),(39,19193585671),(40,1117019166324744326),(43,136352328237113),(44,118211057508499),(47,27448008726),(50,1035946124077326450),(52,7121285479051029528691),(55,1761297),(56,15503908910),(57,9150454352606544199696),(61,139102583791803),(62,105564794388494),(64,1925166),(66,9335047899073625939982),(70,222654258888719),(72,1035927981530742806),(75,238),(76,1130630),(77,62679075708950),(78,9335110969269350408392),(79,1925351),(80,871535177755743534869664563229),(82,792727002435403815),(84,9334921798841466740907),(85,13356005718149585920045),(86,990910128944554123),(88,1139547607875936437),(90,131407344877615),(91,8191318250108308570227),(93,14429905043),(94,139100906021032),(95,7083842490719061532686),(96,17833574498879821769162758),(97,309521281802273089399047020599),(102,84670046199831),(103,5906292758),(104,4575184387432713297948),(108,7342539321923665289294697726435384),(112,106396024226695316515176458),(114,14362787854),(115,139104931954777),(116,999883785577881622),(124,846785747288935152859239112719),(127,11437373171306787553299),(132,13355924648405873598509),(133,224323995410553),(140,222652782534666),(141,35738087776285),(142,292764215570391063),(143,1053963273177809030),(144,1414163272303001611),(145,1753240),(147,6287836686234260446678971253407754),(148,1892398),(150,1053960520640577650),(152,9187455941986816770182),(154,1892527),(155,126456052408367),(156,270248417060904986),(157,7748470266254972117039),(159,70726403662499259624120368),(171,68723839049754),(175,63228831531095),(178,14430134386),(179,1425434),(180,102266796138547),(181,30830781573450332201140234),(182,385050),(183,630798),(184,9335174026261404680392),(185,5838921775),(187,864793393506443282),(196,2454456319080673122457855635636230),(199,12618608874393092939858),(201,100609340956698),(211,106114952986769),(213,136903627317395),(228,1581110),(229,224323995410520),(231,52178486666293327997505573863945519126),(234,15435751495),(235,6368939076971017257972522568499240),(249,32340684347767820887670790),(251,463903200903553035),(256,14905446625006609326090),(260,40686628233238),(267,100065222516762),(268,35737349513230),(273,1950094376000937998),(281,1441290432109838384),(286,106113140924462),(289,58830448975883),(291,1360118426701742121),(293,134702188298408),(295,102815948431406),(298,136901748514982),(300,9334894774494520754291),(301,15054128479049953583133),(302,1139513522344231051),(303,3408064),(314,12550856750),(315,562985691509088281),(316,1139477232084328504),(319,842271545871089778),(321,136904366006386),(324,15705333875),(325,76473192036149335736828076),(330,8120885270),(332,11585118260682304167978),(341,139102651064474),(345,175926222979120),(346,819754100241612915),(357,108208048432992958997258247),(358,227076599054383),(361,960732746783178471124440047654),(366,111834936590387714158649394),(387,139104933027954),(398,517946396431958042),(405,75263823593769874975285383),(409,7626485627222915987498670978637868),(432,517946946456313882),(441,1139513521673158810),(443,139100771729565),(445,224851805790218),(447,1693419988130267192),(450,1139539913509281979),(458,62679075708983),(459,120960709116018),(463,1139547610090717298),(465,1139531665762648237),(475,19194314778),(478,139101174358176),(486,503677388511116232133760272788673823957036),(487,1135044010798555251),(488,2351296),(492,9187514494831434252441),(493,9334894775043940892811),(495,14161174642),(496,1711436585663037469),(525,1711436585662906428),(534,180238),(547,34759827421229969580310534),(552,15436898419),(553,13872496542212319518776),(556,753752),(569,193522435817501),(571,1842007985212497967),(572,23623311433),(574,126458267099283),(576,6899902034917157068915),(578,157234122432526),(601,224306345377817),(602,139102986346675),(604,1121522765482598514),(605,1441220608355999797),(622,1139531665628430507),(644,413),(646,432),(651,420),(653,416),(654,428),(656,129207784300683),(657,424),(658,213014),(661,75264635318068610969821394),(662,616567892562534070508934848722),(668,118761685827698),(670,9187519002281500024982),(671,1139547609486778482),(677,13208413748962376736809),(683,1441220604597854264),(687,118209782341767),(695,70730351765679526212878451),(697,76473192009125538680750227),(702,792301272364126094732904570886),(706,35737282355225),(711,4575283464424284061736),(722,950359589014364275),(725,1017931725769457778),(728,720976),(729,1121520564580032626),(744,63779392733266),(745,1139547610090455154),(746,753744),(747,175926223011888),(748,138546586230899),(752,66527433523256),(755,9335169523759611019379),(756,76473708729631534216478835),(773,1121523315976364201),(777,118207835979890),(781,481918149437308975),(782,139104932790386),(786,9335174026812032729202),(788,1121514514984001650),(790,15503966254),(791,213856219643910),(794,2139948428184489377798),(795,213308745809960),(796,222652312666118),(797,224851335921670),(798,224853617901608),(799,3449143),(802,3547451),(805,9187519001731743850610),(806,105565599793213),(807,124259243802738),(811,35738087776304),(813,463901001410535438),(814,3318043),(817,517972787932512298),(821,385046),(823,16912711773),(824,126456051392551),(826,3186983),(833,16712106073),(836,102816619348082),(840,3547439),(842,1918682085339255078928),(843,851280397144834163),(848,117659959230487),(849,1044962120431878259),(850,3547447),(855,106115422896285),(858,1103481976277581939),(865,3547457),(870,58830449360938),(877,3514703),(879,3187027),(882,6899902032168378056819),(884,3514711),(885,63779392602162),(886,1441290429693173816),(895,3449191),(896,3481959),(902,3416427),(904,1053964371146162323),(908,4243233054552609906714),(909,753681),(911,3449203),(918,9335174026261874442440),(919,1842129483595890698),(920,1842040971433844776),(937,517973337956999210),(939,1139532765609566362),(944,1139544861848379573),(947,1441218405574606903),(957,1425430),(960,47834259308566),(1008,118209782145162),(1013,3383583),(1032,3547423),(1043,999917328266371207),(1044,92919940562998),(1045,11142315338119512449038),(1052,157233853964302),(1054,136904768675993),(1056,1139532765072941213),(1057,3514721),(1059,3481935),(1065,3099395317540793450536),(1075,16980353224),(1079,3514655),(1082,213310893555784),(1086,1139516821147631770),(1088,954879131560116373),(1096,138548934615101),(1100,8191327264457543311495),(1105,869297544165040273),(1114,102816619372691),(1120,1040455773166362759),(1124,1918659564040838266886),(1126,13208332681418425950255),(1128,11142315338119445266446),(1156,15906463915),(1161,1914056233065988110),(1170,1121530462131003561),(1175,1139539913240846490),(1180,122059885224090),(1185,563016481593032760),(1188,1441220604597829661),(1199,1139541563380875469),(1212,106115422724249),(1218,8486502191785355919560),(1226,157236001693722),(1243,999914579554689163),(1247,19193348113),(1255,999917878962077719),(1261,139104932790485),(1262,157240565358647),(1263,13651712129613700161634),(1267,9187550532427432255689),(1269,1139547610627408053),(1274,1842129481448529934),(1279,1949911),(1287,8389263389),(1290,1139516821147566234),(1300,68723839295536),(1304,1666466566462398514),(1306,122060555894859),(1310,14832697501),(1312,1540294300318351379),(1313,136903762043084),(1325,1139540462862344349),(1329,562985691509047338),(1344,515041091276016255618669183112),(1346,127005875183751),(1347,175926223011896),(1358,76473708738656327737770163),(1362,157236001693710),(1390,224854087524358),(1391,14020966716625669070901),(1392,1747432393037717551),(1394,1819489987075645487),(1395,102816485294234),(1396,106115422830749),(1411,103366643761299),(1413,1139532765609918618),(1438,11437499272096421175334),(1439,1049460773398061206),(1453,12483526683),(1456,1504328725218017294),(1472,1139544861848338604),(1479,1053964372689502346),(1485,106115422920864),(1497,139100771664029),(1498,139101174456496),(1501,1139547610761617589),(1505,999920077649698973),(1516,8597218688323234226386),(1517,139101174358189),(1521,118761685827734),(1525,1121518367436062921),(1528,15503966383),(1544,842273747042107549),(1569,106115489980585),(1574,999920077112828061),(1584,1950159247186976782),(1586,8191349782456284315798),(1593,3431418685473402716189),(1598,122059884806219),(1614,1139516821147631786),(1617,1630433370859986986),(1621,183623408468015),(1630,19193520150),(1632,105562780344367),(1650,213858971246598),(1662,213858702778378),(1672,767614100285683728870908674075),(1689,4362567736),(1706,123323642009937538569273382),(1751,1179729),(1760,106114953125934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569703 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x76413d8ce50d25 0x28a42ab80ab0326 0x1f4c3ef8511069e 0x14e03785090d76) (w 0x23c02985210015 0x9142af80270056 0x97c386847d08a2 0x9e00c87a90f96)) (q (w 0x9b43b580f30af9 0x5b433580bf04e2 0x9c3c583d90126 0x1ea400b85090d76) (w 0x2b7401140278032 0x5bc21681850206 0x342015c51d10de 0x5dc011815d0866))) (q (q (w 0x147437483b31482 0x14c01b802280a7 0xac04780890c76 0x142437883b31482) (w 0x1f2c015c51d0dd2 0x643d480270f82 0xe7c0108518804f 0x14145f58a3c80a7)) (q (w 0x14c25c84e11272 0x64a02ac01102ca 0x1f7c1a780550282 0x640b280530f52) (w 0x138a029c017004e 0x50401f83eb010a 0x1424378818516c2 0x4428e86db10de)))) (q (q (q (w 0x64c01e864c80ab 0x5c3e5809b0302 0x14c3e087a900aa 0x14e201ec0270032) (w 0x45c0988209075a 0x184c49c83eb01da 0x14e008816509ce 0xeb41cb83eb1955)) (q (w 0x1f84195849f09fa 0x211c09d81530132 0x14c0a081850cd2 0x24c0b280650972) (w 0x1f02029c0110f52 0x24c3d4805300aa 0x6400b803d0f16 0x14fc2954019804e))) (q (q (w 0x9e0088165060e 0x144406c81090799 0x111c219825a807b 0x1e0404480f90c76) (w 0x265402784a51482 0x57c1d98105154a 0x142437887a50f1e 0x14e28e86e910de)) (q (w 0x21bc15081050071 0xe628b863f0a3a 0x279c02ac9db0755 0x14b202dc59d12be) (w 0x274521405d8022 0x16f4221805d097a 0x143c14485a90b5a 0x290c02d405d8022))))) (q (q (q (q (w 0x2a02dc59d12be 0x1cb4019877f0096 0x168446089e710ce 0x1c7c150805d0236) (w 0x28d40b5404b8a2e 0x5040a58149010a 0x12c3c5816d0126 0x16c00884830a3e)) (q (w 0x1c7c3cc82a100ba 0x5c00c87a90a2e 0x1e6401c87a88097 0x12e00c804b0f82) (w 0x16e00889df1309 0x2c0e783bb139d 0x145c31f80330cae 0x154008850d0c8a))) (q (q (w 0x167c290895f1486 0x1562b08017048a 0x339433882d31679 0x1a4428b863f02da) (w 0x1474437804f0a1a 0x1f4c01e813e80bb 0x1743c580550f96 0x1c7c37f85ff0bca)) (q (w 0x114412f870d0a2e 0x643cc87a9002e 0xac3ca403d8096 0xf43e080530072) (w 0x1e62015c0190096 0x88406040398032 0xd84090830b060a 0x195c1a7855714c6)))) (q (q (q (w 0x191428486bb0fbe 0x1474437804f0a1a 0xac01c87a90542 0x1dac314800a8057) (w 0x1dfc13b864b015a 0x46c02680330fbe 0x643cc87a9005e 0x1ea2017c0170056)) (q (w 0x1bc40828525007e 0x33c250861d0a12 0xbc3e08799020a 0xbe00b802b0032) (w 0x9f201cc1910779 0x234441581a5044e 0x1a4c0b583f10c36 0x2b74672814b0daa))) (q (q (w 0x1c4049816d02de 0xa84286806f0d22 0x3ec082851f071a 0x219c51a403d8202) (w 0x441d683b91956 0x1f0401e87a88097 0x624039403d820a 0xbd42d081a304ce)) (q (w 0x20c04781490f16 0x1494335863f00f2 0x147c1508517085a 0x42c01c87ae809b) (w 0xa8c189863b0ec6 0x99c0d182f505e6 0x1e2c3a785a1050e 0x1e40448083011e)))))) (q (q (q (q (q (w 0x10b433586f10c7e 0x1343d685090a2e 0x4d40b34039807a 0x1f0401c86130282) (w 0x1dea01cc0ed020a 0x18b201cc039026a 0xf6008803d0cd6 0x1f0400784c10ed5)) (q (w 0xe4076810501ea 0x1e2c049842d007a 0x6c3cc801117e2 0x6b400987d0801f) (w 0x1e6415087191a22 0x1a4428b863f03f2 0x13fc52d40138a1a 0x12142c387730073))) (q (q (w 0x6c3ca80930ea6 0x19c4688403d83f2 0x7e401e82a10e32 0x145c31f851d10de) (w 0x1f4c009850d0d22 0xafa009c01b001e 0xf61cf85d307be 0xa6435584a90641)) (q (w 0x2340748295048e 0x6c1c680910fbe 0x191434887d303f2 0x5240a081050a1a) (w 0x14744378aa5132a 0x138a026c0110f16 0x4427f80391946 0x26540a0804d16b6)))) (q (q (q (w 0x1f043e981f90392 0x21bc3c580130b56 0x146428d870d0a3a 0x1122009c00f0036) (w 0x1362d685a908c6 0x112437082cb0005 0x16a409385bd08c6 0xb7428880ab0b5a)) (q (w 0x18fc15087cb0fbe 0x1c3428b871f0dfe 0x5240a5800f0a36 0x16ac01f87c080a7) (w 0x1f4c28c801b00a6 0x3c0e485090de2 0x13428887ca807f 0xc740fe80030dc2))) (q (q (w 0x1c7c00d85ab0542 0x3ec08087c10a2e 0xfc001c9950a4a 0x147443787d30a32) (w 0x166201fc00f0392 0xe4271841517b6 0x440a08b5b09fe 0x1474437803f0006)) (q (w 0x1f4c00785190392 0xfac33140038026 0x4e0108002801f 0xeb43b584c10939) (w 0x2b7436a83f11956 0x60408080f502de 0x52c28e86db01da 0xc243ee40218022))))) (q (q (q (q (w 0x2cf40f881d91192 0x144c0d680150cb6 0x8437e86e3009a 0x52c0a4818115ba) (w 0x1f04080871f0ac2 0xa84001866b020a 0x4c3c585170c7e 0xe009878b02da)) (q (w 0x5b40a080cd0cd5 0x4c3c580030043 0x16ac3e040038392 0x8e39780228027) (w 0x802001c0030f51 0x196c02382210c72 0x3ec0808181002a 0xe629b8538802b))) (q (q (w 0x16b42218c7d0d99 0xfe00885170e3e 0x24ba023c01109c5 0x444db404d8022) (w 0x1560088b0a80a7 0x2f6202ec011167d 0x445e140618022 0x1960088b8e80c7)) (q (w 0x1d5a028c01100a1 0x4444c40678022 0x1be008882680d7 0x15ba038c0111899) (w 0x4438840738022 0x1fe008832a80eb 0x14f2041c011016d 0x4442040858022)))) (q (q (q (w 0x460088c64810f 0x1e2a044c1d51199 0x83c3c5408b850e 0x23e240878a811b) (w 0xf62048cc430f15 0x9142b94095848a 0x276451878a8137 0x1e2a03ac24500e9)) (q (w 0x91414540a38152 0x1f6122807c814f 0x18200bc003002d 0x1862fd85f71462) (w 0x182054c0030f6d 0x41c31740618982 0x1dac03087c101fe 0xbd416981f7061a))) (q (q (w 0x1ea43388169167a 0x1a4417280a90f96 0x145c38f850d0d4a 0x1f0404487ca80c3) (w 0x184312850f004e 0x20428b86ff05ca 0xac0544027802e 0x746aa402b8006)) (q (w 0x52c3e5804f00be 0x145c37f88110272 0x75c14f82e905ce 0x7642868645060a) (w 0x142435d85571452 0x17942b087df069e 0x2a40158017004e 0x7601580210f52))))))) (q (q (q (q (q (q (w 0x72010c3950fa1 0xe9c0b8401d813e 0xd601a87ca804f 0x174c01e82d713d5) (w 0xf6015801d05ca 0x1edc017c003005d 0x7401e85190006 0x843e0403d802e)) (q (w 0xf401582e50b56 0x4a010c01d0a32 0xb9401087d30186 0x5c2f287a90056) (w 0xbc00e85190152 0xea401340138152 0x762c58852802f 0x2a2009c0130f31))) (q (q (w 0xe00180130032 0x22c1db40138646 0x28c43e8bb50282 0x1ad45c040198006) (w 0x6412c8c9d160e 0x17a200cc00306d6 0xdd41bb84ff096a 0xd6c2c740218006)) (q (w 0x1d9c1af86cd0806 0x1f4c01a854b0ea6 0x1e643e587dd0efe 0x148c38085090d76) (w 0x17fc0f780210f6e 0x19c4848a9c8043 0xdd4043837709fe 0x82013c00302aa)))) (q (q (q (w 0x20428688110032 0x282010c003049e 0x11e413c835f095a 0x15c01a87670a96) (w 0x1e643e587dd0efe 0x1c0428486f10d76 0xc5d987b70a46 0x143440880190042)) (q (w 0x108c4fa40198102 0xd40858a0f0d9a 0x142437887990fbe 0x1742010c50d1022) (w 0x19422180350bb2 0x1f74010877f02aa 0x7bc04680030fa6 0x2ba400140218006))) (q (q (w 0xf84256801c8057 0x11e4239854b0536 0xd416e85d9006e 0x1bc43cc87cb0fbe) (w 0x148c38085090e66 0x1dfc3ee85170e3e 0x6401087d30056 0x554448401d8102)) (q (w 0x1edc3ee87670dca 0x8400e87990062 0x20428486bb0032 0x2440d040198006) (w 0x7600180b106d6 0x36bc12586830b61 0xda4357809d0122 0x1daa010c003049e))))) (q (q (q (q (w 0x36bc211823d1072 0xd43bf86cd141e 0x7401087990fbe 0x143440881ef049e) (w 0xc00c80810fa6 0x23c2d28064803b 0x860018ae7068a 0x26fc3b5823d0eb1)) (q (w 0x504292879901ea 0x1434408801d0042 0x3c041401d8102 0x3e00180310f96) (w 0xa015c3650005 0x82c001402f86da 0xf613f80028063 0xa02bc1590005))) (q (q (w 0xcec001405f82aa 0x19e1a1800280c3 0xa041c3410005 0xd14001408986ea) (w 0x23e009814c8117 0xa048c24f0005 0xdac001408d811a 0x2861b38002813b)) (q (w 0xa051c3710005 0x22d400140a98672 0x2be1c280028157 0xa029c0530005) (w 0x1a400140b18b66 0x2ce50a800280d3 0xa05bcbbb0005 0x2ecc001406380c6)))) (q (q (q (w 0x2fe4bc80028173 0xa060c0130c69 0xf6c00140c38d12 0x1c60388002818f) (w 0xa064cc110005 0x9d4001409b8136 0x1d603a80028197 0xa066c2550005)) (q (w 0x21f400140d18dca 0x1ee03d800281a7 0xa06acb9b0005 0x16400140a7814e) (w 0x21e043800280b3 0xa06bc3730005 0x1c00140bd817a 0xe12e8002800f))) (q (q (w 0x1f4a009c0130029 0x13fc26e40158102 0x2492043c089010e 0x13ec433860f1486) (w 0x42023c0470106 0x185c07684fb09a6 0x11c0a080a90a4a 0x4605b8059056a)) (q (w 0x443e089dd001d 0x161c1f580b70342 0x1f2c01a87530d9a 0x7bc28688110f32) (w 0x5404880190102 0x17540608008801f 0x1c401f84e90546 0x2044027815d00be)))))) (q (q (q (q (q (w 0x1b341f783eb0a1a 0x1c6c18586948013 0x19bc119894915be 0x1d4c2c580090efe) (w 0x1edc3e587df006a 0x142439986bb0f32 0x740408015001e 0x1bc02d400983de)) (q (w 0x3d43e0876b0982 0x1e6401a800b132a 0x1c7c28688110a4a 0x10c02b81410a2e) (w 0x20400c80090042 0x193c030812c8013 0x1e64082802c801f 0x7543c040118f82))) (q (q (w 0x26540a080650886 0x1e642868811020a 0x1464046800f0f82 0x63a007c0090102) (w 0xe7c374844301ce 0x1c3e080110a3a 0x4600480810a32 0x1a00ac0790149)) (q (w 0x41406740198012 0x1f043cc87dd094e 0x2a9400a82f4803b 0x1e643528811020a) (w 0x8614b8dc1002b 0xd1c13585d70f6d 0x22c14b8021002a 0x8f4350401580ce)))) (q (q (q (w 0x20443e08183042e 0x55c3b940218a1a 0x844ca879f0f22 0x1f0400a814100be) (w 0x143440885090d76 0x4400c801d0162 0x240408519001e 0x21c05c40098196)) (q (w 0xbc05181a0801f 0x5634b839a8023 0x4dc004c1290011 0x6401980d08033) (w 0x179c11a85e88033 0x10b40098184803b 0xc1417740138126 0x158400940218536))) (q (q (w 0xa6c18482ee8027 0x1c1436f8448805b 0x1bac22f83d30a9a 0xbac176894306fe) (w 0x16fc2848729034a 0xc440ee837e805f 0xb4128825303e6 0x284041402d805e)) (q (w 0x14744378012805f 0x4e3cc80090f96 0x67c05382db0ec1 0xfe48985228067) (w 0x5b2015c02b0735 0x6600480190282 0x2b92021c0930011 0x7ec31c87b70042))))) (q (q (q (q (w 0x3ec352825304a2 0x1434348842d0202 0x12c00440218012 0x13042f087dc808f) (w 0x1a8c5f185470942 0x68c175876b008e 0x3b428e86db0042 0x20440c2814101ea)) (q (w 0x10b408287c10a1a 0xa402a40218fa6 0x2cc069801d0b4a 0x504010809d0066) (w 0x204408281850f82 0x76004850d085a 0x72010c11d04a1 0x27c3cc80190086))) (q (q (w 0x27c00c401d8032 0x2f8c29889fe8067 0x10e3b884c10bf6 0x30457083051291) (w 0xeb465583ef19fa 0x1f4c3b584c117c6 0x3d407d80ed0042 0xbc0d040218202)) (q (w 0xfc135802b002a 0xf3c03a806903de 0x1b0c36d80210f6e 0x1f0402181850282) (w 0x3d428e886f154a 0x1434348842d01da 0x2400c801d0066 0xb200ac0090126)))) (q (q (q (w 0x1f7c3e987dd0bb2 0x147c28487290d4a 0x40407d850d0d22 0x14744378aa5085a) (w 0x6400a80930012 0x1e640048033003a 0x6601380b8802b 0x143200ec1bf0199)) (q (w 0x17ea010c09318c2 0xaac52183ab00ba 0x5b40768141015e 0x27c2288093085a) (w 0x1cc402040278012 0x9b442180451a66 0x5bc010851d0b0a 0x1edc04987df0ed6))) (q (q (w 0x27c00d8095004e 0x2a02010c0150012 0x1ac1ee83e500de 0xaac02683ab00ee) (w 0x16002801b0032 0x504002803101ad 0x5b403e805104d6 0x6c04987b70432)) (q (w 0x27c0108009002a 0x12ec23b810a800b 0x1f7c3ee82190033 0x143442186c30126) (w 0x8400287b70a3a 0x1600a80090036 0x5bc0c280490045 0x24c3e087cb16c2)))))))) (q (q (q (q (q (w 0x2428e886f0db6 0x1fa002c005013e 0x5c43380990746 0x2f44f581a10006) (w 0x25c05a860b0052 0x2a00bc2890012 0x50454280ab018e 0x182c00b801f0246)) (q (w 0xa2400a8097016a 0x1dfa00bc009000a 0xccc007831718e6 0x11c5f184a108b2) (w 0x9b428487290db6 0x10b4076821904e2 0x210c23c816d0282 0x3e28f80090a3a))) (q (q (w 0x1cc18088290005 0x1edc172851f001e 0x10b407687dd0036 0x240b681410136) (w 0xc5c25684528007 0x34317863710ea 0xc01a80510486 0x9b413880c508f2)) (q (w 0x10b40b688430e52 0x1474284821902de 0x1edc3e980170fba 0x2400a801b0126) (w 0x14d40664003800a 0x12843b58be3107a 0x2202006c1cb0966 0x113404c817d150a)))) (q (q (q (w 0x18c056801100da 0x68420d84e90cde 0x3431e82c70b8a 0x6140768141010a) (w 0x2a1c35d87eb030e 0x9c41368cc1003a 0x1ce4004801b0f6e 0x3e3ef86fb006e)) (q (w 0x12cc00681130ed5 0x3a006c0370396 0x1f7c37d800d0e62 0x2400d87b704e2) (w 0x40da8252801f 0xb94064808f03de 0x2b94570865d0cea 0x61c0c2835d018a))) (q (q (w 0x20444a48a870dda 0x1f7c00786c30d22 0x1edc138801d0a3e 0x2f8a000c0090036) (w 0x130441e81130a6a 0x204408c8186801f 0xc540228ae50df6 0x2c01d800f0ed6)) (q (w 0x406680bb038e 0x1f7c004826d04e2 0x1daa000c01b0f6e 0x1cc418c80cd001e) (w 0xb3435d85d70566 0x411186fb001a 0x6c3db87df0012 0x1cc01d80e08003))))) (q (q (q (q (w 0x1bc403a886f0282 0x142428e816f02da 0x2e3ef80930f82 0x210c121837b0081) (w 0x5bc216816d0ed6 0x401a80950a3a 0x63e987df0012 0x86436188430031)) (q (w 0x43ee850d0a3a 0x24c3ef87b70016 0x2400a801b0006 0x2d404b4001800a) (w 0x32f407680c28007 0x22002c0010012 0x4003400b8cd6 0x34350800a801b))) (q (q (w 0x147443780048017 0x1c03d400b8016 0x5cc3e040078002 0x22007c009001a) (w 0x104c28240038006 0x193c01e811f00a6 0x2c31481650356 0x1e62008c0010506)) (q (w 0xf44002400f801e 0x1e0038005801e 0x25c26080390021 0x140058001017e) (w 0x3540d34001800e 0x1e00580050322 0x27c00d800101c9 0x600280090126)))) (q (w 0x1c000800d0049 0x1400d80128003 0x400140058002 0xa) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h16 h31 h39 h55 h56 h59 h61 h79 h92 h95 h97 h103 h109 h112 h120 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u48 := (R (R (R Z4137 u56 56) u112 112) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2569703 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z1048 u17 17),(R u34 Z1910 34),Z3196⟩,⟨(R u15 Z308 15),Z1211,Z2166,Z3506⟩,⟨(R u15 Z529 15),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2374,Z3789⟩,⟨(R u15 Z735 15),Z1545,(R Z2750 u125 125),Z3958⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1077 18),Z1955,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R Z375 u16 16),Z1248,Z2223,Z3577⟩,⟨(R Z588 u16 16),Z1420,Z2610,Z3847⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z1657 u92 92) u95 95) u128 128),(R u127 Z2850 127),Z4050⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1121 82),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3335⟩,⟨(R u1 Z408 1),(R Z1283 u81 81),Z2259,Z3618⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),(R Z2644 u123 123),Z3883⟩,⟨Z960,(R (R Z1794 u97 97) u103 103),Z2968,(R (R Z4120 u56 56) u120 120)⟩⟩,⟨⟨(R Z272 u2 2),(R Z1176 u95 95),(R u34 Z2122 34),Z3456⟩,⟨Z455,(R u82 Z1334 82),(R (R u109 Z2325 109) u125 125),Z3703⟩,⟨(R Z694 u16 16),Z1515,Z2700,Z3923⟩,⟨(R u82 Z997 82),(R u98 Z1838 98),(R Z3016 u114 114),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1057,(R u34 Z1917 34),(R Z3201 u61 61)⟩,⟨(R u39 (R u15 Z315 15) 39),Z1222,(R (R Z2191 u47 47) u59 59),Z3538⟩,⟨Z536,Z1398,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3799⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1551,Z2761,Z4018⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1088 18),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 (R u48 Z3270 48) 63)⟩,⟨Z384,(R Z1260 u17 17),(R u48 Z2230 48),Z3582⟩,⟨Z595,Z1455,(R (R Z2620 u55 55) u59 59),Z3858⟩,⟨Z926,(R u98 Z1739 98),(R (R Z2934 u59 59) u61 61),(R (R Z4061 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z212 1),Z1135,(R (R Z2086 u33 33) u45 45),Z3352⟩,⟨(R u1 Z421 1),(R u18 Z1290 18),(R Z2275 u112 112),Z3633⟩,⟨(R u15 Z630 15),Z1501,Z2655,Z3895⟩,⟨(R Z964 u81 81),(R u34 Z1800 34),(R Z2989 u50 50),Z4153⟩⟩,⟨⟨Z281,(R Z1181 u95 95),(R u34 Z2134 34),Z3464⟩,⟨(R Z509 u66 66),Z1344,Z2329,Z3722⟩,⟨Z703,Z1529,(R (R Z2726 u55 55) u61 61),Z3935⟩,⟨(R u82 Z1009 82),Z1850,(R Z3092 u59 59),(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1064,(R u98 Z1932 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u39 Z319 39),(R Z1232 u120 120),Z2200,Z3543⟩,⟨Z547,Z1403,Z2499,Z3811⟩,⟨Z820,(R (R Z1629 u16 16) u31 31),Z2787,Z4035⟩⟩,⟨⟨Z184,(R u82 Z1107 82),Z2011,Z3318⟩,⟨Z398,Z1267,(R u48 Z2240 48),Z3593⟩,⟨Z604,(R (R Z1471 u31 31) u61 61),Z2626,Z3868⟩,⟨Z937,(R u39 Z1752 39),Z2948,Z4068⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1154 u31 31) u55 55),(R u109 Z2096 109),Z3399⟩,⟨(R u65 Z440 65),(R u18 Z1303 18),(R u109 Z2307 109),Z3644⟩,⟨Z652,Z1506,Z2681,Z3903⟩,⟨(R u18 Z971 18),(R u34 Z1810 34),Z2995,Z4157⟩⟩,⟨⟨Z289,Z1187,(R u98 Z2151 98),Z3489⟩,⟨Z515,(R (R Z1364 u31 31) u59 59),(R u48 Z2344 48),Z3758⟩,⟨Z714,Z1534,Z2732,Z3939⟩,⟨Z1025,(R (R Z1877 u33 33) u45 45),Z3111,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1071 u81 81),(R u98 Z1942 98),(R Z3228 u125 125)⟩,⟨(R (R Z348 u79 79) u103 103),Z1236,(R Z2217 u123 123),Z3559⟩,⟨(R Z559 u79 79),Z1411,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3823⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1653 u92 92) u95 95),(R (R Z2802 u114 114) u120 120),(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1114 82),(R u48 Z2026 48),Z3325⟩,⟨Z403,Z1274,Z2252,Z3613⟩,⟨(R Z614 u92 92),Z1481,Z2633,Z3879⟩,⟨Z949,Z1780,(R (R Z2961 u123 123) u125 125),Z4077⟩⟩,⟨⟨(R u65 Z237 65),Z1159,(R u109 Z2109 109),Z3439⟩,⟨(R u65 Z447 65),(R u82 Z1322 82),(R u109 Z2315 109),Z3684⟩,⟨(R u109 Z664 109),Z1510,(R (R Z2694 u114 114) u120 120),(R (R Z3914 u56 56) u120 120)⟩,⟨(R u18 Z981 18),(R u98 Z1828 98),Z3004,Z4161⟩⟩,⟨⟨Z300,Z1199,(R u98 Z2158 98),Z3496⟩,⟨Z522,(R (R Z1388 u92 92) u95 95),(R u109 Z2362 109),Z3763⟩,⟨Z720,Z1539,Z2742,Z3950⟩,⟨Z1038,(R u109 Z1898 109),(R (R Z3121 u92 92) u123 123),Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1051,(R u34 Z1911 34),(R Z3198 u61 61)⟩,⟨(R u39 (R u15 Z309 15) 39),Z1213,Z2170,Z3521⟩,⟨(R u15 Z530 15),(R (R Z1393 u95 95) u123 123),Z2375,Z3792⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1546,(R Z2751 u125 125),Z3959⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1081 18),(R u39 Z1962 39),(R u63 Z3265 63)⟩,⟨(R Z377 u16 16),Z1251,(R u48 Z2224 48),Z3578⟩,⟨(R Z590 u16 16),Z1447,(R (R Z2615 u55 55) u59 59),Z3848⟩,⟨Z917,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2855 u103 103) u120 120),Z4054⟩⟩,⟨⟨(R u1 Z206 1),Z1126,Z2064,Z3337⟩,⟨(R u1 Z411 1),(R Z1285 u81 81),Z2265,Z3619⟩,⟨(R u15 Z619 15),(R (R Z1497 u95 95) u125 125),(R Z2645 u123 123),Z3884⟩,⟨Z961,(R (R Z1795 u97 97) u103 103),Z2969,Z4121⟩⟩,⟨⟨Z275,(R Z1177 u95 95),(R u34 Z2125 34),Z3460⟩,⟨Z486,(R Z1337 u92 92),(R (R u109 Z2326 109) u125 125),Z3706⟩,⟨(R Z695 u16 16),Z1516,(R (R Z2721 u55 55) u61 61),Z3924⟩,⟨(R u82 Z999 82),(R u98 Z1839 98),(R Z3017 u114 114),Z4166⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1058,(R u34 Z1918 34),Z3220⟩,⟨(R u39 Z316 39),Z1225,(R (R Z2193 u47 47) u59 59),Z3539⟩,⟨Z541,Z1399,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3800⟩,⟨Z814,Z1552,Z2762,(R (R Z4030 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1089 18),(R (R (R u39 Z1982 39) u47 47) u55 55),(R u63 Z3271 63)⟩,⟨Z391,Z1262,Z2233,Z3586⟩,⟨Z596,Z1464,Z2621,Z3860⟩,⟨Z934,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2935 u59 59) u61 61),Z4062⟩⟩,⟨⟨(R u1 Z213 1),(R Z1150 u31 31),(R (R Z2089 u33 33) u45 45),Z3375⟩,⟨(R u1 Z423 1),(R u18 Z1293 18),(R u109 Z2303 109),Z3635⟩,⟨(R u15 Z632 15),Z1502,Z2656,Z3896⟩,⟨(R Z966 u81 81),(R u34 Z1801 34),(R Z2991 u50 50),(R (R Z4154 u56 56) u120 120)⟩⟩,⟨⟨Z282,Z1182,(R u34 Z2137 34),Z3465⟩,⟨(R Z510 u66 66),Z1349,(R u48 Z2341 48),Z3726⟩,⟨Z710,Z1530,Z2727,(R (R Z3936 u56 56) u120 120)⟩,⟨(R u82 Z1012 82),Z1852,(R Z3093 u59 59),(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1065,(R u98 Z1936 98),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u39 (R u15 Z320 15) 39),(R Z1233 u120 120),Z2203,Z3545⟩,⟨Z548,Z1404,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3813⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z1630 u16 16) u31 31),Z2788,Z4039⟩⟩,⟨⟨Z185,(R u82 Z1108 82),(R u48 (R u39 Z2013 39) 48),Z3319⟩,⟨Z400,Z1268,(R u48 Z2241 48),Z3594⟩,⟨Z606,(R (R Z1473 u31 31) u61 61),Z2627,Z3873⟩,⟨(R Z940 u17 17),(R u39 Z1763 39),Z2958,Z4073⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1155 u31 31) u55 55),(R u109 Z2102 109),Z3424⟩,⟨(R u65 Z441 65),(R u18 Z1305 18),(R u109 Z2309 109),Z3665⟩,⟨(R u109 Z653 109),Z1507,Z2682,Z3907⟩,⟨(R u18 Z972 18),(R u34 Z1813 34),Z2997,(R (R Z4158 u56 56) u120 120)⟩⟩,⟨⟨(R Z295 u66 66),Z1188,(R u98 Z2152 98),Z3491⟩,⟨(R u15 Z517 15),(R (R Z1366 u31 31) u59 59),(R u48 Z2345 48),Z3759⟩,⟨Z716,Z1535,Z2733,Z3944⟩,⟨Z1027,(R u109 Z1886 109),(R (R Z3118 u123 123) u128 128),Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1072 u81 81),(R u98 Z1948 98),(R Z3229 u128 128)⟩,⟨(R (R Z350 u79 79) u103 103),Z1239,(R Z2219 u123 123),Z3572⟩,⟨(R Z560 u79 79),Z1412,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3830⟩,⟨(R u82 Z906 82),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z2805 u114 114) u120 120),Z4047⟩⟩,⟨⟨Z194,(R u82 Z1115 82),(R u48 Z2029 48),Z3327⟩,⟨Z404,Z1277,Z2253,Z3614⟩,⟨(R Z615 u92 92),Z1490,Z2639,Z3880⟩,⟨Z950,Z1781,(R (R Z2964 u123 123) u125 125),Z4078⟩⟩,⟨⟨(R u65 Z238 65),Z1162,(R Z2114 u97 97),Z3445⟩,⟨(R u65 Z449 65),(R u82 Z1323 82),(R u109 Z2317 109),Z3686⟩,⟨(R Z665 u79 79),Z1512,(R (R Z2695 u114 114) u120 120),Z3916⟩,⟨(R u18 Z982 18),(R u98 Z1829 98),Z3007,(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨(R u15 Z302 15),(R Z1205 u56 56),(R u98 Z2160 98),Z3498⟩,⟨(R u15 Z524 15),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u109 Z2363 109),Z3764⟩,⟨Z721,Z1540,Z2745,Z3955⟩,⟨Z1039,(R (R Z1901 u97 97) u103 103),(R (R (R Z3122 u92 92) u123 123) u128 128),Z1039⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1052,(R u34 Z1912 34),(R Z3199 u61 61)⟩,⟨(R u39 Z310 39),Z1214,Z2179,Z3524⟩,⟨(R u15 Z531 15),Z1395,(R Z2381 u112 112),Z3793⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1547,(R Z2752 u125 125),Z3960⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1082 18),(R u39 Z1965 39),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R Z378 u16 16),Z1254,(R u48 Z2228 48),Z3579⟩,⟨Z592,Z1452,(R (R Z2616 u55 55) u59 59),Z3849⟩,⟨Z922,(R u98 Z1735 98),Z2912,Z4059⟩⟩,⟨⟨(R u1 Z207 1),Z1129,Z2067,Z3339⟩,⟨(R u1 Z417 1),(R Z1286 u81 81),Z2269,Z3620⟩,⟨(R u15 Z620 15),(R (R Z1499 u95 95) u125 125),(R Z2646 u123 123),Z3885⟩,⟨Z962,(R (R Z1798 u97 97) u103 103),Z2972,Z4122⟩⟩,⟨⟨Z276,(R Z1179 u95 95),(R u34 Z2128 34),Z3462⟩,⟨Z497,Z1341,(R (R u109 Z2327 109) u125 125),Z3716⟩,⟨Z700,Z1527,(R (R Z2722 u55 55) u61 61),Z3925⟩,⟨(R u82 Z1000 82),(R u98 Z1840 98),Z3071,Z4167⟩⟩⟩,⟨⟨⟨Z88,Z1059,(R u34 Z1923 34),Z3221⟩,⟨(R u15 Z317 15),(R Z1230 u120 120),(R (R Z2195 u47 47) u59 59),Z3540⟩,⟨Z542,Z1400,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3803⟩,⟨Z815,Z1606,(R (R Z2776 u50 50) u56 56),Z4032⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1094 18),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u63 (R u48 Z3274 48) 63)⟩,⟨Z393,Z1264,(R u48 Z2235 48),Z3589⟩,⟨Z598,(R (R Z1469 u31 31) u61 61),Z2623,Z3861⟩,⟨Z935,Z1746,(R (R Z2938 u59 59) u61 61),Z4063⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1151 u31 31) u55 55),(R u109 Z2091 109),Z3395⟩,⟨(R u1 Z424 1),(R u18 Z1299 18),(R u109 Z2304 109),Z3639⟩,⟨(R Z643 u45 45),Z1503,(R (R Z2670 u50 50) u56 56),Z3901⟩,⟨(R Z967 u81 81),(R u34 Z1802 34),Z2992,Z4155⟩⟩,⟨⟨Z287,Z1184,(R u98 Z2145 98),Z3467⟩,⟨Z512,Z1355,(R u48 Z2342 48),Z3745⟩,⟨Z712,Z1532,Z2729,Z3937⟩,⟨(R Z1021 u92 92),(R u39 Z1855 39),(R Z3094 u59 59),(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1069,(R u98 Z1937 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z329,(R Z1234 u120 120),Z2205,Z3546⟩,⟨Z554,Z1406,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3816⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1631 u16 16) u31 31),Z2799,Z4044⟩⟩,⟨⟨Z186,(R u82 Z1109 82),(R u48 (R u39 Z2016 39) 48),Z3321⟩,⟨Z401,Z1271,(R u48 Z2242 48),Z3595⟩,⟨Z609,Z1478,Z2630,Z3874⟩,⟨(R Z941 u17 17),(R u39 Z1764 39),(R (R Z2959 u123 123) u125 125),Z4074⟩⟩,⟨⟨(R u65 Z232 65),Z1156,(R u109 Z2103 109),Z3434⟩,⟨(R u65 Z443 65),(R u18 Z1306 18),(R u109 Z2311 109),Z3670⟩,⟨(R u109 Z654 109),Z1508,Z2683,Z3912⟩,⟨(R u18 Z973 18),(R u98 Z1826 98),Z2998,Z4159⟩⟩,⟨⟨(R Z296 u66 66),Z1190,(R u98 Z2154 98),Z3493⟩,⟨(R u15 Z518 15),(R (R Z1367 u31 31) u59 59),(R Z2354 u45 45),Z3760⟩,⟨Z718,Z1536,Z2736,Z3945⟩,⟨Z1032,(R u109 Z1887 109),(R (R (R Z3119 u92 92) u123 123) u128 128),Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1074 u81 81),(R u98 Z1949 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R (R Z351 u79 79) u103 103),Z1242,(R Z2221 u123 123),Z3574⟩,⟨(R Z564 u79 79),Z1413,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3835⟩,⟨(R u82 Z907 82),(R (R (R Z1655 u92 92) u95 95) u128 128),(R u127 Z2843 127),Z4048⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1119 82),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3328⟩,⟨Z405,Z1280,Z2257,Z3616⟩,⟨(R Z616 u92 92),(R Z1494 u95 95),(R Z2641 u123 123),Z3881⟩,⟨Z951,Z1782,Z2965,Z4118⟩⟩,⟨⟨(R u65 Z239 65),Z1167,Z2117,Z3447⟩,⟨(R u65 Z450 65),(R u82 Z1331 82),(R (R u109 Z2323 109) u125 125),Z3688⟩,⟨Z671,Z1513,(R (R Z2696 u114 114) u120 120),Z3917⟩,⟨(R u18 Z983 18),(R u98 Z1836 98),(R Z3013 u114 114),(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨Z303,(R Z1208 u56 56),(R u98 Z2161 98),Z3500⟩,⟨(R u15 Z525 15),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u109 Z2364 109),Z3774⟩,⟨Z722,Z1541,(R Z2747 u125 125),Z3956⟩,⟨Z1043,Z1905,(R (R Z3123 u92 92) u128 128),Z1043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1053,(R u34 Z1916 34),(R Z3200 u61 61)⟩,⟨(R u15 Z314 15),Z1216,Z2185,Z3536⟩,⟨Z532,Z1397,(R u127 (R u109 Z2420 109) 127),Z3794⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1548,Z2753,Z4017⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1087 18),(R u39 Z1971 39),(R u63 Z3268 63)⟩,⟨Z381,(R Z1259 u17 17),(R u48 Z2229 48),Z3581⟩,⟨Z593,Z1453,(R (R Z2619 u55 55) u59 59),Z3854⟩,⟨Z924,(R u98 Z1736 98),(R (R Z2933 u59 59) u61 61),Z4060⟩⟩,⟨⟨(R u1 Z211 1),Z1132,Z2080,Z3341⟩,⟨(R u1 Z420 1),Z1288,(R Z2271 u112 112),Z3632⟩,⟨(R u15 Z621 15),Z1500,Z2647,Z3886⟩,⟨Z963,Z1799,Z2978,Z4123⟩⟩,⟨⟨Z277,(R Z1180 u95 95),(R u34 Z2132 34),Z3463⟩,⟨Z498,Z1343,(R (R u109 Z2328 109) u125 125),Z3719⟩,⟨Z701,Z1528,(R (R Z2724 u55 55) u61 61),Z3929⟩,⟨(R u82 Z1008 82),(R u98 Z1841 98),Z3087,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1063,(R u34 Z1924 34),Z3222⟩,⟨(R u39 (R u15 Z318 15) 39),(R Z1231 u120 120),(R (R Z2196 u47 47) u59 59),Z3542⟩,⟨Z546,Z1401,Z2488,Z3806⟩,⟨Z817,Z1617,(R (R Z2779 u50 50) u56 56),Z4034⟩⟩,⟨⟨Z172,(R u82 Z1103 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3317⟩,⟨Z395,Z1265,(R u48 Z2236 48),Z3591⟩,⟨Z600,(R (R Z1470 u31 31) u61 61),Z2624,Z3866⟩,⟨Z936,(R u39 Z1751 39),Z2947,Z4064⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1153 u31 31) u55 55),Z2093,Z3397⟩,⟨(R u65 Z434 65),(R u18 Z1302 18),(R u109 Z2306 109),Z3641⟩,⟨(R u109 Z651 109),Z1504,(R (R Z2673 u50 50) u56 56),Z3902⟩,⟨Z970,(R u34 Z1803 34),Z2994,Z4156⟩⟩,⟨⟨Z288,Z1185,(R u98 Z2148 98),Z3488⟩,⟨(R u15 Z513 15),(R (R Z1363 u31 31) u59 59),(R u48 Z2343 48),Z3756⟩,⟨Z713,Z1533,Z2730,Z3938⟩,⟨Z1023,(R u39 Z1868 39),(R Z3096 u59 59),Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1070 u81 81),(R u98 Z1938 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z332,Z1235,Z2211,Z3553⟩,⟨Z558,Z1407,Z2525,Z3817⟩,⟨(R (R Z827 u79 79) u112 112),Z1646,(R (R Z2801 u114 114) u120 120),Z4045⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1113 82),(R u48 (R u39 Z2020 39) 48),Z3323⟩,⟨Z402,Z1273,Z2247,Z3596⟩,⟨(R Z612 u92 92),Z1479,Z2632,Z3875⟩,⟨Z948,(R Z1770 u33 33),(R (R Z2960 u123 123) u125 125),(R (R Z4075 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z1158,Z2106,Z3437⟩,⟨(R u65 Z446 65),(R u82 Z1319 82),(R u109 Z2313 109),Z3680⟩,⟨(R u109 Z663 109),Z1509,Z2693,Z3913⟩,⟨(R u18 Z974 18),(R u98 Z1827 98),Z3003,Z4160⟩⟩,⟨⟨(R Z298 u66 66),Z1196,(R u98 Z2157 98),Z3495⟩,⟨(R u15 Z519 15),Z1381,(R u109 Z2361 109),Z3762⟩,⟨Z719,Z1538,Z2739,Z3946⟩,⟨Z1037,Z1888,(R (R (R Z3120 u92 92) u123 123) u128 128),Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1076,(R u98 Z1950 98),(R u127 Z3260 127)⟩,⟨(R (R Z352 u79 79) u103 103),Z1247,(R Z2222 u123 123),Z3575⟩,⟨Z565,Z1418,Z2594,Z3837⟩,⟨(R u82 Z910 82),(R (R Z1656 u95 95) u128 128),(R u127 Z2847 127),Z4049⟩⟩,⟨⟨(R u1 Z201 1),(R u82 Z1120 82),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3333⟩,⟨Z406,(R Z1282 u81 81),Z2258,Z3617⟩,⟨(R Z617 u92 92),(R (R Z1495 u95 95) u125 125),(R Z2642 u123 123),Z3882⟩,⟨Z952,Z1792,Z2966,Z4119⟩⟩,⟨⟨Z244,Z1168,(R u34 Z2119 34),Z3452⟩,⟨(R u65 Z452 65),(R u82 Z1332 82),(R u109 Z2324 109),Z3697⟩,⟨Z690,Z1514,(R (R Z2699 u114 114) u120 120),Z3918⟩,⟨(R u18 Z985 18),(R u98 Z1837 98),(R Z3015 u114 114),(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨(R u15 Z305 15),Z1210,(R u98 Z2163 98),Z3505⟩,⟨Z528,(R (R Z1391 u92 92) u123 123),(R u109 Z2365 109),Z3787⟩,⟨Z723,Z1542,(R Z2748 u125 125),(R (R Z3957 u56 56) u120 120)⟩,⟨(R Z1046 u17 17),(R u34 Z1906 34),Z3177,(R Z1046 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
