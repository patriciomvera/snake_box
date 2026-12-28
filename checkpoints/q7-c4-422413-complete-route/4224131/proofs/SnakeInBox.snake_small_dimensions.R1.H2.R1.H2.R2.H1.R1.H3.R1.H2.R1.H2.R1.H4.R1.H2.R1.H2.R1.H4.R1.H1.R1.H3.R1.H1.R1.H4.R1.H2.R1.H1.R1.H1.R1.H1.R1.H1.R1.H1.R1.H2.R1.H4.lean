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
private def s1636231 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 122060556353738) (lf 141838208024582) (lf 141838208024582)) (node (lf 121506840682651) (lf 2007283) (lf 121506840682651) (lf 121506840682651)) (node (lf 26941189365777) (lf 1179664) (lf 26941189365777) (lf 26941189365777)) (lf 12617908384)) (node (node (lf 9597722763) (lf 1612345848116297766) (lf 9597722763) (lf 9597722763)) (node (lf 30239724199943) (lf 1958111) (lf 30239724199943) (lf 30239724199943)) (lf 102816619602099) (lf 8560262142083443769480)) (node (node (lf 95667109314694) (lf 1630362445917470762) (lf 95667109314694) (lf 95667109314694)) (node (lf 102816082665643) (lf 3178789) (lf 102816082665643) (lf 102816082665643)) (lf 12282380438) (lf 14027391120)) (node (node (lf 5838675991) (lf 16040943847) (lf 5838675991) (lf 5838675991)) (node (lf 15906250925) (lf 3539279) (lf 15906250925) (lf 15906250925)) (lf 33539064504349) (lf 999917878962176150))) (node (node (node (lf 9799024774) (lf 122059885199514) (lf 9799024774) (lf 9799024774)) (node (lf 19193315342) (lf 16443580633) (lf 19193315342) (lf 19193315342)) (node (lf 11879702697) (lf 1277980) (lf 11879702697) (lf 11879702697)) (lf 1745101)) (node (node (lf 13624500363) (lf 131407143297191) (lf 13624500363) (lf 13624500363)) (node (lf 100616656707719) (lf 3449251) (lf 100616656707719) (lf 100616656707719)) (lf 133603213631667) (lf 13758980235)) (node (node (lf 7674638247921714299016) (lf 130307900137643) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 102816082649227) (lf 3506479) (lf 102816082649227) (lf 102816082649227)) (lf 1414163272303001626) (lf 1089988771796639890)) (node (node (lf 118209782161559) (lf 892977) (lf 118209782161559) (lf 118209782161559)) (node (lf 1360113478899417126) (lf 3539303) (lf 1360113478899417126) (lf 1360113478899417126)) (lf 12685107381) (lf 14564384969))) (node (node (node (lf 11208351879) (lf 1827031) (lf 11208351879) (lf 11208351879)) (node (lf 10805780625) (lf 1900760) (lf 10805780625) (lf 10805780625)) (node (lf 11879653521) (lf 1753174) (lf 11879653521) (lf 11879653521)) (lf 6912794631)) (node (node (lf 918820095555379338) (lf 1071984270166769830) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1035923583082487942) (lf 3457291) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1089973376486105234) (lf 14832738507)) (node (node (lf 12013756563) (lf 1071986469458493610) (lf 12013756563) (lf 12013756563)) (node (lf 1053937981860438154) (lf 3391803) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 103916399648923) (lf 14832836821)) (node (node (lf 88520954929289) (lf 1666395641519685682) (lf 88520954929289) (lf 88520954929289)) (node (lf 97318524510375) (lf 3391859) (lf 97318524510375) (lf 97318524510375)) (lf 12685058205) (lf 977398781112287384))) (node (node (node (lf 110512261177481) (lf 15705358563) (lf 110512261177481) (lf 110512261177481)) (node (lf 1482921) (lf 16376496348) (lf 1482921) (lf 1482921)) (lf 63225878454323) (lf 14564270279)) (node (node (lf 3154255887) (lf 15638257833) (lf 3154255887) (lf 3154255887)) (node (lf 15637815465) (lf 3440927) (lf 15637815465) (lf 15637815465)) (lf 1396146674501828646) (lf 183623811153934)) (node (node (lf 1677910035) (lf 15906726093) (lf 1677910035) (lf 1677910035)) (node (lf 11879686315) (lf 3522875) (lf 11879686315) (lf 11879686315)) (lf 103366643826842) (lf 119311441748119)) (node (node (lf 12550643867) (lf 134156727894226) (lf 12550643867) (lf 12550643867)) (node (lf 1071953480082866318) (lf 3449251) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 1548445) (lf 14832787611)))) (node (node (node (node (lf 1138823) (lf 122060556353690) (lf 1138823) (lf 1138823)) (node (lf 121506840682637) (lf 16443662517) (lf 121506840682637) (lf 121506840682637)) (node (lf 26941189333009) (lf 126453501706256) (lf 26941189333009) (lf 26941189333009)) (lf 1441952)) (node (node (lf 11476787339) (lf 1612345848116068390) (lf 11476787339) (lf 11476787339)) (node (lf 56628540203047) (lf 1949918) (lf 56628540203047) (lf 56628540203047)) (lf 133602945179827) (lf 1663051)) (node (node (lf 1187857) (lf 131407546245347) (lf 1187857) (lf 1187857)) (node (lf 129204361732267) (lf 3408175) (lf 129204361732267) (lf 129204361732267)) (lf 12282282134) (lf 1728595)) (node (node (lf 5838921751) (lf 16040943791) (lf 5838921751) (lf 5838921751)) (node (lf 15906349229) (lf 3424599) (lf 15906349229) (lf 15906349229)) (lf 12685107381) (lf 999917878962077846))) (node (node (node (lf 1543626759) (lf 1810645) (lf 1543626759) (lf 1543626759)) (node (lf 157231907782670) (lf 16376463576) (lf 157231907782670) (lf 157231907782670)) (node (lf 97318524493969) (lf 1425454) (lf 97318524493969) (lf 97318524493969)) (lf 14228750536)) (node (node (lf 15944059559947) (lf 1071984270166999238) (lf 15944059559947) (lf 15944059559947)) (node (lf 127005875314855) (lf 3482023) (lf 127005875314855) (lf 127005875314855)) (lf 837769598330101906) (lf 15772246155)) (node (node (lf 10403111059) (lf 131407411765419) (lf 10403111059) (lf 10403111059)) (node (lf 129205167055019) (lf 3522863) (lf 129205167055019) (lf 129205167055019)) (lf 1414163272302936090) (lf 14564368595)) (node (node (lf 118209782145171) (lf 860209) (lf 118209782145171) (lf 118209782145171)) (node (lf 1360113478899417102) (lf 3441003) (lf 1360113478899417102) (lf 1360113478899417102)) (lf 103916399599773) (lf 14564384921))) (node (node (node (lf 11208417415) (lf 1859683) (lf 11208417415) (lf 11208417415)) (node (lf 88521156264080) (lf 16443613405) (lf 88521156264080) (lf 88521156264080)) (node (lf 797232803100295312) (lf 1884262) (lf 797232803100295312) (lf 797232803100295312)) (lf 117661167575174)) (node (node (lf 918828892453707914) (lf 1071983720075411622) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1384489) (lf 3244301) (lf 1384489) (lf 1384489)) (lf 12685058227) (lf 15906480331)) (node (node (lf 14161240211) (lf 1062978719843958954) (lf 14161240211) (lf 14161240211)) (node (lf 1417261) (lf 3440955) (lf 1417261) (lf 1417261)) (lf 103916399583387) (lf 16443449557)) (node (node (lf 119307817394327) (lf 134706483716275) (lf 119307817394327) (lf 119307817394327)) (node (lf 131403519221927) (lf 3424627) (lf 131403519221927) (lf 131403519221927)) (lf 1548469) (lf 14967087307))) (node (node (node (lf 1138699) (lf 16242229475) (lf 1138699) (lf 1138699)) (node (lf 1482925) (lf 16376496316) (lf 1482925) (lf 1482925)) (lf 32439284424723) (lf 15638012103)) (node (node (lf 139279) (lf 15638012073) (lf 139279) (lf 139279)) (node (lf 1044931881915957384) (lf 3473695) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1396146124410372118) (lf 183623811121166)) (node (node (lf 30238247673875) (lf 15906726061) (lf 30238247673875) (lf 30238247673875)) (node (lf 12684992683) (lf 3440975) (lf 12684992683) (lf 12684992683)) (lf 103366643761306) (lf 122610110881943)) (node (node (lf 12550627467) (lf 134156727894194) (lf 12550627467) (lf 12550627467)) (node (lf 1071953480082833550) (lf 3187075) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 12685025441) (lf 14832722075)))) (node (node (node (node (lf 1204359) (lf 122060556288154) (lf 1204359) (lf 1204359)) (node (lf 19193348118) (lf 2007253) (lf 19193348118) (lf 19193348118)) (node (lf 3288719377) (lf 128652524994576) (lf 3288719377) (lf 3288719377)) (lf 1679561)) (node (node (lf 13624270987) (lf 1612345298024710182) (lf 13624270987) (lf 13624270987)) (node (lf 100617059377319) (lf 3162371) (lf 100617059377319) (lf 100617059377319)) (lf 133603213615283) (lf 7181262859)) (node (node (lf 10035389090457605750796) (lf 131407546245323) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 102815948431499) (lf 3440943) (lf 102815948431499) (lf 102815948431499)) (lf 31339772813337) (lf 16309199059)) (node (node (lf 100615582834835) (lf 16040911023) (lf 100615582834835) (lf 100615582834835)) (node (lf 8707709976289488486540) (lf 3514795) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 12685107373) (lf 1777753))) (node (node (node (lf 10134560903) (lf 1810637) (lf 10134560903) (lf 10134560903)) (node (lf 10805813401) (lf 1999080) (lf 10805813401) (lf 10805813401)) (node (lf 11879702673) (lf 1490998) (lf 11879702673) (lf 11879702673)) (lf 1630279)) (node (node (lf 24740957921293) (lf 1071984270166999206) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005875364007) (lf 3514795) (lf 127005875364007) (lf 127005875364007)) (lf 1089973376620331187) (lf 128656552321162)) (node (node (lf 12013723795) (lf 1071986469458690250) (lf 12013723795) (lf 12013723795)) (node (lf 129204361715851) (lf 3424567) (lf 129204361715851) (lf 129204361715851)) (lf 1414162721943142426) (lf 14832804051)) (node (node (lf 118209782145159) (lf 1657384043480219696) (lf 118209782145159) (lf 118209782145159)) (node (lf 1360113478899384334) (lf 3457393) (lf 1360113478899384334) (lf 1360113478899384334)) (lf 12685107373) (lf 14564368537))) (node (node (node (lf 13355901063) (lf 63229100089443) (lf 13355901063) (lf 13355901063)) (node (lf 160532187676712) (lf 16443613373) (lf 160532187676712) (lf 160532187676712)) (node (lf 1466419) (lf 1917034) (lf 1466419) (lf 1466419)) (lf 126457260597382)) (node (node (lf 1171471) (lf 1908841) (lf 1171471) (lf 1171471)) (node (lf 11879653543) (lf 3490065) (lf 11879653543) (lf 11879653543)) (lf 16443154611) (lf 15906611405)) (node (node (lf 14161436819) (lf 1071985919098699946) (lf 14161436819) (lf 14161436819)) (node (lf 3288703019) (lf 3473723) (lf 3288703019) (lf 3288703019)) (lf 102816351084699) (lf 1761367)) (node (node (lf 1269787) (lf 134706483585203) (lf 1269787) (lf 1269787)) (node (lf 792729753094504590) (lf 3539315) (lf 792729753094504590) (lf 792729753094504590)) (lf 12684992669) (lf 14967087259))) (node (node (node (lf 5033271307) (lf 16242262243) (lf 5033271307) (lf 5033271307)) (node (lf 12081004712) (lf 16376365244) (lf 12081004712) (lf 12081004712)) (lf 63225878470707) (lf 14564335817)) (node (node (lf 3154255887) (lf 128108541313192) (lf 3154255887) (lf 3154255887)) (node (lf 1400875) (lf 3490079) (lf 1400875) (lf 1400875)) (lf 100617327796375) (lf 663569)) (node (node (lf 1677910023) (lf 15906480301) (lf 1677910023) (lf 1677910023)) (node (lf 15906218155) (lf 3457359) (lf 15906218155) (lf 15906218155)) (lf 102816283967642) (lf 119311441649815)) (node (node (lf 837755303000948874) (lf 134156727763122) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1071952929991475342) (lf 3416479) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1540272) (lf 14967005387)))) (node (node (node (node (lf 1204363) (lf 120960373571738) (lf 1204363) (lf 1204363)) (node (lf 19193348110) (lf 2007221) (lf 19193348110) (lf 19193348110)) (node (lf 11879702701) (lf 1245208) (lf 11879702701) (lf 11879702701)) (lf 1745097)) (node (node (lf 11476885643) (lf 131407277777123) (lf 11476885643) (lf 11476885643)) (node (lf 127005338443943) (lf 3227907) (lf 127005338443943) (lf 127005338443943)) (lf 102816619585683) (lf 15772262603)) (node (node (lf 88520417992845) (lf 130307900334283) (lf 88520417992845) (lf 88520417992845)) (node (lf 129205167038635) (lf 3457327) (lf 129205167038635) (lf 129205167038635)) (lf 1414163272303001642) (lf 16309215443)) (node (node (lf 100615582834823) (lf 131407344877742) (lf 100615582834823) (lf 100615582834823)) (node (lf 1433647) (lf 3424615) (lf 1433647) (lf 1433647)) (lf 1548475) (lf 14564384981))) (node (node (node (lf 10134610055) (lf 1810589) (lf 10134610055) (lf 10134610055)) (node (lf 10805813393) (lf 1999064) (lf 10805813393) (lf 10805813393)) (node (lf 11879686289) (lf 1523770) (lf 11879686289) (lf 11879686289)) (lf 6912925767)) (node (node (lf 9887797121271134789642) (lf 1044962122311188646) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 819750800968704134) (lf 3547567) (lf 819750800968704134) (lf 819750800968704134)) (lf 1089971177462849682) (lf 5167996941)) (node (node (lf 14161207443) (lf 1071986469458690218) (lf 14161207443) (lf 14161207443)) (node (lf 837765199746654346) (lf 3506487) (lf 837765199746654346) (lf 837765199746654346)) (lf 103916399648939) (lf 16443416787)) (node (node (lf 963853893275631750) (lf 1666395641519816754) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1360112928808026126) (lf 3482023) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 12685107357) (lf 14564270233))) (node (node (node (lf 13356032135) (lf 133606435250403) (lf 13356032135) (lf 13356032135)) (node (lf 1417385) (lf 16443482301) (lf 1417385) (lf 1417385)) (node (lf 32439284441139) (lf 1982578) (lf 32439284441139) (lf 32439284441139)) (lf 126458200121478)) (node (node (lf 25839664226315) (lf 15638257865) (lf 25839664226315) (lf 25839664226315)) (node (lf 15637749927) (lf 3408159) (lf 15637749927) (lf 15637749927)) (lf 16443220149) (lf 8707854109071898132620)) (node (node (lf 1237015) (lf 1941613) (lf 1237015) (lf 1237015)) (node (lf 4094042157) (lf 3506491) (lf 4094042157) (lf 4094042157)) (lf 103366643826858) (lf 1540279456911376406)) (node (node (lf 3959660571) (lf 133605898215603) (lf 3959660571) (lf 3959660571)) (node (lf 1071953480082866342) (lf 3252619) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 1548461) (lf 14832787659))) (node (node (node (lf 80396297311661228071944203) (lf 1892455) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1368103) (lf 15839494332) (lf 1368103) (lf 1368103)) (lf 63225878437907) (lf 15638143177)) (node (node (lf 385039) (lf 1925227) (lf 385039) (lf 385039)) (node (lf 58827831894059) (lf 3522847) (lf 58827831894059) (lf 58827831894059)) (lf 12282380454) (lf 14027423888)) (node (node (lf 3691192343) (lf 130307833036972) (lf 3691192343) (lf 3691192343)) (node (lf 12685025453) (lf 3490127) (lf 12685025453) (lf 12685025453)) (lf 1548349) (lf 999917878962176198)) (node (node (lf 1286173) (lf 2007157) (lf 1286173) (lf 1286173)) (node (lf 1450033) (lf 100065222246416) (lf 1450033) (lf 1450033)) (lf 1540256) (lf 14966939803)))))
set_option maxRecDepth 65536 in
private def p1636231 : Prog := (q (q (q (q (q (q (q (q (w 0xc6618081050615 0xb1218dc03901d5 0xc7617382c585f2 0xad215fc2af057d) (w 0x32c07e42b585ca 0xc8605180e8863f 0xc8e16382ef0575 0x942192c0bf01d5)) (q (w 0x78a193c0f9004a 0x21a114c2a30452 0x7ac14843298646 0xcb617782dc8657) (w 0xb2416fc2e505bd 0xaa615482cc85cb 0xadc168c2fd05a1 0xb1e15582c6865f))) (q (q (w 0xae4171c2f905c5 0xabc165433183ae 0x5dc08381808597 0xcd6106818a8667) (w 0xa3a156c2ad0579 0x42404e42bd83d6 0xce6083809c866f 0x56a19dc281051d)) (q (w 0x42419c433d80f6 0x56401381568673 0xd06140827a867f 0xb321a1c2810515) (w 0x4cc09f42c5858a 0xcc61988088859b 0xd1605682650461 0x2221a3c2150629)))) (q (q (q (w 0x55a1a4c0ed0646 0x5021a5c1630242 0xbb21a6c065024e 0xbe417942ab8556) (w 0xd3e03c809285db 0xa92162c2c501dd 0x25400082c105f6 0xa9617e82f0812b)) (q (w 0xb62160c2fd0585 0x82c19a42af855e 0xb0616082f08417 0x72216cc11d0291) (w 0xbe417541cf839e 0x59c14e42eb85e6 0xb9e17c82e685e3 0x252179c1d10315))) (q (q (w 0xa3208bc1170236 0x5940ad42f9846a 0x60c06f817e85f7 0xa2e11d828a85fb) (w 0x64a00cc0190315 0x69c10243358332 0x6c41014351841a 0x54403e43538412)) (q (w 0x184042407d80a2 0xd54197814a86ab 0x2340bf435580ee 0xd6603b808486af) (w 0x9521adc2590499 0x4440c1435d8356 0xd86054814286bf 0xd5a1b1c013027d))))) (q (q (q (q (w 0x6540ef436582f2 0x77c00a81e0832b 0x4c0584195832a 0x2120f0c13f0282) (w 0x7140c5436780c6 0xda611c8290838b 0x8ac11680170325 0xdae14082988327)) (q (w 0x2dc11e436d8416 0xbbc15d808686df 0xec0dd82dd85ba 0xdce03d820886e3) (w 0x21a1bac1d1051d 0xd8c0a043778076 0xd86033836086c7 0x7a000c2a70001))) (q (q (w 0x200fc2ef0562 0xb440a4400185ee 0xac601380d0854f 0xbbe14e80e304bd) (w 0xec0de82dd0371 0xbde0b3829e85bb 0x44a1bcc0b5027d 0xdee0c1817f01be)) (q (w 0xa621bec285051d 0x81a177c28505de 0x8441514247848e 0xe0613082a286ff) (w 0xe0e03d81ab0409 0x7221c2c16702b5 0xac2029c20500a6 0x56a1c3c15901b2)))) (q (q (q (w 0x8121c4c165018e 0x5c057438b835a 0x62a00bc22d0456 0x33a057c1e903ce) (w 0x6640c941e7804e 0x7b40c5422b8456 0x14c10041ed83de 0xe36143828c80a7)) (q (w 0xa7a1adc1a706b5 0xa721c7c25b02da 0x94a1c8c28702d2 0xd4412c829f02a6) (w 0x1440974153834e 0x54a028c15702b6 0x86a0a9c35b0542 0x38c14e435b84c2))) (q (q (w 0xe4e02f808481c7 0x6ce0da81b30401 0x2ba100c20d06d5 0x8040e382110366) (w 0x5940be41c7815e 0xe5605c823c8403 0x222177c2ef0315 0x23c0bf439780c6)) (q (w 0xe6e0b3817e8733 0xa321cec1330255 0x45409f439f8472 0xe8e143828e8743) (w 0x5f21d2c0e10535 0x10c04943a781fe 0x4c02780088087 0xea60668250809f)))))) (q (q (q (q (q (w 0x3aa1d5c0c902b5 0x1e40ad43ad817a 0x74c0e58278875f 0x74e065815a8397) (w 0xcc21d8c1330539 0x4940ab433180c2 0xece0b8817e824b 0x4ba1dac19f0315)) (q (w 0x4f40ae43b7826a 0xeee02680088773 0xc521dec0ad0285 0x4e21dfc30f017e) (w 0x66c0f14139823a 0x73410241e3833e 0xe821e0c3730392 0x3a40a383a1813e))) (q (q (w 0xc4a157c2cb055e 0xb404a43c38146 0xed4146402b8056 0x94c0a7812a805b) (w 0xa6414d81b10266 0x9e402a802d04b2 0xa3c0e5828104f6 0x63c0dd402d8502)) (q (w 0x53e0b680508257 0xa6c1dac1b504bd 0x38c14c43c5853a 0xf1e12d824e81c7) (w 0x6b610483530359 0xa6a118c2610461 0x58c0bf43c98502 0xa6c06583b48797)))) (q (q (q (w 0x98c18f43b5853a 0xf360658254863f 0xf3e007801301f5 0x50c09f83bb0542) (w 0xa3c0cf836e87a3 0x6140e0436f851a 0x5bc1d741bf837e 0x7060b3817c82df)) (q (w 0xa721d7c20f0125 0x2fc12043d38416 0xf5611c822c8483 0x652172c2e501d9) (w 0x5f20cac1df0336 0x77e083819b82ee 0x4c2011c02301ed 0xf5e0a1813f009a))) (q (q (w 0xc9a1ecc2630545 0x8c07d4327819a 0x2e405b80fa8047 0xf760f2829087b7) (w 0xf7e08781110139 0xc9a1f0c09106bd 0x8340a9432784c6 0xf8e06e825e82a7)) (q (w 0x2c21f2c2150441 0x50a002c131000a 0x2b41b7400f801e 0x33a098c1430163) (w 0xa6127824d0052 0x7c2067c1bd0601 0x12c0ac43e783b6 0xd2c15881588097))))) (q (q (q (q (w 0x272158c1630136 0x41c100434b8242 0xfae084817c87d3 0x56a1f6c0ab0435) (w 0x5760ae834b02d6 0x5ae128835b04a5 0xd6e08781110695 0xfbe14e81f904f1)) (q (w 0xdd20d9c1b304bd 0x44007425f850a 0x460358140801f 0x1ba035c0ad027d) (w 0xa440a1807303b6 0x5fc1a580b9016a 0x5621bac15902fa 0x19c049416982d2))) (q (q (w 0xbac13743f18286 0x3a2120c2150482 0xa32160c26f0582 0x59c0ab42eb8502) (w 0xfd60b9817e87e7 0xf1a1c9c0770725 0xfc04440c7818e 0xeb616383ac878f)) (q (w 0xfde10880630621 0x94c0a9826303cd 0x43c0c04153849a 0x29e05383d48303) (w 0xa42045c32f0115 0x8340f641e783da 0xcbe140829c849b 0x5321bbc07706ed)))) (q (q (q (w 0x85c016408b8116 0xf5611b83d2842f 0xfe6118821d045d 0x9421fdc32301d5) (w 0x51a1fec0d901c2 0xf3c1dd43ff817e 0x2b41de813f0046 0x8e01183d0815b)) (q (w 0xcec175819f0729 0x8f40cf828e872b 0xa421dec38d050e 0x2941eb422b8456) (w 0xa141228052879f 0x600082b280a7 0x3ba03cc07902b9 0xc120aec0890646))) (q (q (w 0xfc18580cb0076 0x62c11d82908567 0x56c0bd80f8860b 0xfc15980750616) (w 0x5ee1cb8367006a 0xace10080d905f5 0xa340e8819f03e1 0x8ec0c542fb851e)) (q (w 0xf4603083c68647 0x56a00bc0b5002d 0x5b406e80e303ea 0xe4412683a281bb) (w 0xa840d5825081c7 0x10061398254849b 0xb9605182e50255 0x56a1f6c3ed07ad))))))) (q (q (q (q (q (q (w 0x5a2201c16d018a 0xf5a0b4c09d0696 0xa44202c33b016e 0xcfc1b18008880f) (w 0xb16162813a8813 0xe860a383a101dd 0xa041e480dd0789 0x93c06d802881bb)) (q (w 0xdf418240298542 0x8ae150822a81b7 0x2720f9c1f3053d 0x28c1f2430581b2) (w 0xfdc01f82c486fb 0xc3405180bf023a 0xfc1fb8348858b 0xb1418781c101fe))) (q (q (w 0xc5c189830d0146 0x22a162c30b062a 0xc241fb803f00ee 0xc5c08e80bf06ca) (w 0xc2c18a830d061e 0x14411c83048117 0x70410880e30456 0xb14045821d02ce)) (q (w 0x5dc0b9809c8117 0x26c0b983c481c7 0x3840fa82f68457 0x4dc13d42c58566) (w 0x69400f427b8266 0x40c050802b022e 0x3bc06b81610236 0xb1c0a5814d01d6)))) (q (q (q (w 0x21c15b82bb05a2 0xc24180803f00ee 0x7e05f808d0122 0x7c0c180b905d5) (w 0xf22015c315061e 0x2740bb80a181c2 0x7c0c183f50056 0x22c1858315061e)) (q (w 0x59c06e401f861a 0x27200fc01f0116 0xae0bf817707ea 0x22e04c809b0225) (w 0xadc16880bf0741 0xdd206bc2bb058e 0x19c1dd807b0806 0x3761a681670812))) (q (q (w 0xb1c0af83a70649 0xc22081c2bb01ae 0x35c08bc08d06ee 0x2440af8301007e) (w 0xaa06bc18302fa 0x52a015c09106be 0x5fc168807702be 0xd9408b82c30612)) (q (w 0xc0401e8103064a 0x2fc06b80ff0056 0xc2c00f8315061e 0x43c1e5809c8057) (w 0x27206bc09106be 0x3740a180b5058a 0xac0e080d70116 0xf0c076401f803e))))) (q (q (q (q (w 0xaec0c682c70462 0xf403b808706e2 0x2e405a80cf0602 0xc3c04e830906be) (w 0x7c1b28173061a 0x60c07f817f01be 0x8d4136402b8616 0xc4c12b823101af)) (q (w 0x27c051818d04a2 0x3b41b881a3017a 0xc6406782dd01d6 0x1dc15d82ab058e) (w 0xc3c1848301022e 0x234048803f061a 0xc2c00f82a10056 0xe240ff83fc8057))) (q (q (w 0x5f4048811301bb 0x7c150816702fe 0x59c015411b8056 0x7fc200829c82c3) (w 0xe14028815703ea 0xeb415d41a58542 0xc34188817b034a 0x5fc0be80ff0422)) (q (w 0x2641f0803f02c2 0xa84185802b0236 0x22015c01f047e 0x46e0a0836300ca) (w 0x5860a183f10775 0xab418781170601 0x58404f80ed0592 0x364070824d0236)))) (q (q (q (w 0x24407f803f0226 0x38c0bf835702fa 0x586015801f0616 0x5ee0b181650139) (w 0x5f420480dd0695 0xa840b0834d02f6 0x9f206ec02b003e 0x86c14a8259038a)) (q (w 0x586150825504a2 0x5720bdc1ab0011 0x6840bd8161017a 0x27c05b80ab032e) (w 0x15c032807300e2 0x8441b08141027e 0xadc08a82a680cb 0xc2408b807700ca))) (q (q (w 0x60c0df830f0602 0x5e40af83e1007e 0x37400f802b0616 0x19617583d6803f) (w 0x7c038c0b9016a 0x7e01580dd0132 0x2d40a180730521 0x2de0bf817d0172)) (q (w 0x7e01580dd003e 0x37400f8167016d 0xbec14e401f8056 0x8e4032402b850e) (w 0x84401540658156 0x2ae04781808057 0xe62040c081053d 0x8ec0f840b782f2)))))) (q (q (q (q (q (w 0x376175833b0396 0xfb20aec18f0661 0x5d405541618132 0x5ee09082b08157) (w 0xdba0c0c3a50789 0x2d41a541978502 0x6860e081410286 0x69600a81dd0669)) (q (w 0xf5a070c0e10225 0x12a002c1e1000a 0x994056404b809a 0x8e1508022809b) (w 0x101a056c1fb02b5 0x26403241ab8132 0x54e12c815280cb 0xe2a0e2c0250781))) (q (q (w 0x6b40e481cd0312 0x73614281f0835b 0x5cc0eec08b02f9 0x8fe06c80d083ff) (w 0x220dec1bd0255 0x2641e7424d824e 0x5d4083817c84ab 0x7861bc81e084db)) (q (w 0x55a153c17302f9 0x5a2078c13f01e2 0x5a2158c15b02da 0x562062c2b1018a) (w 0x3341ae4169849a 0x83e1078202819b 0xec20b4c3ab02d1 0x1ec1e042b1826a)))) (q (q (q (w 0x1ec10242c5800e 0x28c17f41a98352 0x99405342dd8606 0xbfe01d8088814f) (w 0x3fc082804d0615 0xcc610e82328607 0x3d219ac03f0375 0xd36064807b0772)) (q (w 0x21a0f1c1e30479 0xfec044423d80ee 0x1ba1aec0390113 0xc6a1afc003000e) (w 0x37c0f9431b820a 0x7ce150825b07fa 0x6b609381550359 0xf9a0e3c1c70675))) (q (q (w 0x3b41854361803e 0x28c08e82c086cb 0x89e11382188583 0x3ea011c0a50045) (w 0x9f207dc2a10672 0x7c209bc1370266 0x65c07b427d803e 0x4be02a812e81ef)) (q (w 0xdc604d82870789 0x6e21bac01f0545 0x1ec0b441a38346 0x67402443778006) (w 0x34200cc18b0032 0x1260ad823f0402 0xf320c5c0390691 0x48407d419d84c6))))) (q (q (q (q (w 0x3ee126800f027a 0xc4c188815d060d 0x22405e816e82bb 0x5fc049830b007e) (w 0x2ec08880ff02ce 0xd6c0e040bb833e 0x384040809282df 0x5b415981c106f6)) (q (w 0x2ec040c09d02de 0x3ec006813d00ae 0x36090824d00ce 0x34148823b0101) (w 0x484126806701f6 0x5fc1ad834e801b 0x1260b381c10092 0x20612680fb00ce))) (q (q (w 0xf7405dc0b90139 0xb8c0eb80c70382 0x4840c783c70572 0xc44094821b00ae) (w 0xa84040806d0626 0x20612680fb0616 0xe3a063c3470625 0x8e410e809d0416)) (q (w 0x34040823307f2 0x4f409081290542 0xa62006c24d002a 0x80c10281cf048a) (w 0x56c1258208802b 0x97c17d82970392 0x7ec0b54015802a 0xa72040c2fb0526)))) (q (q (q (w 0x554040829f00a6 0x4a4024801502a2 0x19c07382a3024e 0x56006824d00da) (w 0xc7c19c81ad01e9 0x4f418581210252 0x34126806d001e 0x7b4037400d802a)) (q (w 0x624177400f815e 0x56144827d05f6 0x82c14b81d90515 0x941028373018a) (w 0x1ec00181690422 0xa5c0d44049801a 0x2e4148828d001e 0x1241a680df013a))) (q (q (w 0x49c03d821102d2 0x1bc00680030242 0xc2c093800d0006 0xc2c1bb800c8093) (w 0x3f4150835280a7 0x4f400681510192 0x9401081b680cf 0x73c14b829500ce)) (q (w 0xa4414681bf001e 0x49c09480b90216 0x31402480690006 0xc2c029800d02a2) (w 0x8c0e280f48043 0x14c0a880c50042 0x1a409e81270252 0xc2c00680c90092)))))))) (q (q (q (q (q (q (q (w 0x9641fc82668043 0x83414e829f0512 0x6140c483610546 0x96001800f034a) (w 0x12600f821100dd 0x2741b482670546 0xc090812704ba 0x14e01080e7001a)) (q (w 0x9402983e30679 0x4f4006802101ce 0x272029c129024e 0x14c1c782590646) (w 0xa3c1428291053e 0x840738121004a 0x4a4093813d001a 0x19e19e800c80a7))) (q (q (w 0x554062823b0415 0x94148805300ce 0x3409e81270252 0xdca012c02101ce) (w 0x6c41b082c503b2 0xa3400781d1033e 0x14e0018297051e 0x99c00783690189)) (q (w 0x12415181a90706 0x940a880530006 0x49c006802101ce 0x360a180038252) (w 0xc141ad80790125 0x25c090820102fe 0x3e1f4801f02ca 0xe00780030341)))) (q (q (q (w 0x59c19f804b0011 0xe001814106c6 0x13a007c1090045 0x4dc10c81fd0752) (w 0x212010c2a104f6 0x31c11282e9057e 0xd5418340238626 0x93c06680bd0236)) (q (w 0x8418b821b0046 0x8441888077031e 0xc240af830f0542 0xc4c166809f02e2) (w 0x4cc0a0805700d6 0x77c001800f013a 0x84143829a8043 0x860ef800f013a))) (q (q (w 0x63418180d70689 0x33c0de81bb0626 0xcb410883110076 0xc0417f82bb0556) (w 0x8602b802104ae 0x274010810d054d 0x4c2010c1df001e 0x2740108141026a)) (q (w 0x272007c1df001e 0xe541eb402183be 0x91c1b54023816a 0x8ec00a807d04ee) (w 0xbac1af80dd05f6 0x50c1eb81db0502 0x6ac007801f027e 0x274038817d02f2))))) (q (q (q (q (w 0x10400c40158006 0x60c1af80930066 0x7c40c2817d02f2 0x3c00f80030356) (w 0x9a415782f48033 0x904063826f017e 0xc3c1898317062a 0x454001800f0616)) (q (w 0x57c03280190282 0xa4108800302fa 0x9fc142829502c2 0x54054836f032e) (w 0x274032807102fa 0xc2200ac003001e 0xc6c1aa83010156 0xb5416382110622))) (q (q (w 0x7c18380bf07fe 0xff419681a28033 0x5d417f817d0576 0xdec0498301019e) (w 0xc2c01f80970542 0xc1c108831100c2 0x66a012c00f003e 0xc540128029821e)) (q (w 0x3c185830f0032 0x40c1e840198006 0x8440128311062a 0x5f408783010072) (w 0xc3c00a830b02be 0x3c00f83070006 0xc0418c818a804b 0x27c007830b0052)))) (q (q (q (w 0x4540a08057027e 0x5600a80250032 0x3c00f81730055 0x2b4158400f802a) (w 0xd2200ac16707e6 0xa040c040198632 0xae143822a804b 0x5c41d9808f03b9)) (q (w 0x5ec1c081e08067 0xe15381210006 0x99a006c00d027d 0x26c0a7404184a6) (w 0x61c14283d28093 0x13e14082788097 0x32029c1a702a5 0xe540768005013e))) (q (q (w 0x77c0be830b01fe 0x1604b809b02ee 0xb2416f80cf0255 0x18610f8029000a) (w 0x75a011c0990045 0xf5c02b833b03ca 0x3cc08940578286 0x340e082a3016a)) (q (w 0x1ae1de809c80cf 0x294185831901d9 0xb8c0338057013e 0x4ac17082db0596) (w 0x264007818f019e 0xf7202bc21f00d6 0x7040ae81e5080a 0x26402b81110122)))))) (q (q (q (q (q (w 0x15e10f81d500d6 0x60c1fa80230139 0x18410f80570736 0x3b4052830a80af) (w 0x192030c09f013a 0x274007831300ce 0xc4c0e0806480cf 0x19e04e80670222)) (q (w 0xe340b983d50779 0x19c036c099050e 0x274032802280cf 0x1c60c1806f87ea) (w 0x3b202bc05700cd 0xe1404f80750652 0x45c0494067801a 0xb241568301061e))) (q (q (w 0x19c1eb809f01da 0x38407f80d90792 0x5dc0ef817d0616 0x25c04d807f0052) (w 0x27202bc05705fa 0xa4088810d0006 0x10e02183010382 0x7ac05a822903c5)) (q (w 0xc440e080690656 0x10e021800d001e 0x6c11181910129 0x9ac06a8119023e) (w 0x27c03083170012 0x4fc18981970026 0x2cc03280110282 0x5240a5809d022a)))) (q (q (q (w 0x5f4153815f02ee 0x8c0354009861e 0xc2c08680928023 0xc541438325057a) (w 0x440328381013a 0xc52008c0ff061e 0x141858381064a 0x2407f801103be)) (q (w 0xaec16882e7058e 0x8f403b82b70572 0x10c007830f0622 0x1ba002c07f00ae) (w 0xe6c004c18305fa 0xc2a002c0050023 0x952009c1df007e 0xc4401f830b038e))) (q (q (w 0x6c036809c8037 0x37412a401b8026 0xa9c026809d0432 0xc041ec8091021a) (w 0x3c01f803b0616 0x6c0ea80090026 0x27407880028013 0x59c00980b50696)) (q (w 0x14004800d0382 0x67c0e381f08007 0xbac0e5814300e6 0x95405282190676) (w 0x77c1ec809d00ca 0x260e380dc800b 0x99c004824306d9 0xcec17582a3033e))))) (q (q (q (q (w 0xd92004c06507ae 0x7fa009c0ff020e 0xba00dc2870162 0x6e40d7801d0002) (w 0x16415a82df008a 0xc2c00c82c900ba 0x274069826d0026 0x5f401d80ff016a)) (q (w 0x5e418080cf060e 0xc2405b801b011a 0x6008809f0006 0xf5c0be80e10791) (w 0x25c0bb81df0052 0x22008c00d0136 0xf5c04e833b00e6 0x3400880710286))) (q (q (w 0x2401983088013 0xe000800f0006 0x48c0d282650661 0x4fc04c83a3077a) (w 0xc1ec80050286 0x34007801100e2 0x41417240018002 0x58c0924003807a)) (q (w 0x261ca81c0800b 0x32c0ce801500a1 0x9d4178400d8002 0xa0c1da400f83f2) (w 0x424083809d000a 0x32002c1670382 0x7d41c0400d82ce 0xf140e9800d0436)))) (q (q (q (w 0xa1c002816705e2 0x59c0be8109013a 0x340608048801b 0x5f2002c001000a) (w 0x40b3804901b2 0x59c05081c0801b 0x85c004400d801a 0x59c0008281078a)) (q (w 0x4441d74009801a 0x5fc006809d0382 0x4617d828702ce 0x59c0bf834f02b1) (w 0xe4404e81c10222 0xc02009c00d0022 0xc2c189830d0006 0x9241034003819e))) (q (q (w 0x4bc0aa800701a2 0xe440288013076e 0x2400882f105ee 0x3400281670002) (w 0x70405a81128013 0x59c006817f0122 0xdd2008c009000a 0xa009c009000a)) (q (w 0xc440d9801584c2 0x9cc11780408033 0x6417b829b015a 0x2e40098011003e) (w 0x1440ab800f0226 0x704002808b0002 0x59c006817f0122 0xcb419a400d8012))))))) (q (q (q (q (q (q (w 0xfc06780870576 0x1d4185800d031a 0x140b3817f0122 0x5411f400d8012) (w 0x4188800d004e 0x5fc04881c1000a 0x36009800902ce 0xc34180806306b9)) (q (w 0x2f407f830b0002 0x5fc048800d070a 0x59c00280090382 0x89c1a140058622) (w 0xcbc0da80af07de 0x1441bf82810792 0x59c002838506e2 0x261df80bd0002))) (q (q (w 0xbe4190831d06f9 0xedc003823e801b 0x40c0837100a2 0xdc40964007804a) (w 0x39c0008025000e 0xe7c04e400782fa 0xa04027800f8432 0x5dc1ce812d00aa)) (q (w 0x46099800102ce 0x17c1a44007800e 0xe1c1f94013860e 0x1dc1078308802b) (w 0x53413880750386 0x9418b830f023a 0x9fc1508001061a 0xb0c15282d10302)))) (q (q (q (w 0x5400480ff01d6 0x66073800702fa 0x6e16b82ad0479 0xc5c1a0822705d5) (w 0xc2400d8147023a 0x24000830d061e 0x5e40b3815f000e 0x41416e40198032)) (q (w 0x2400080ef01d6 0x7601c83008037 0x3200cc03f0031 0x3610a82c104fe) (w 0x8741ea80170459 0x640738001004a 0xc1c02f8088802f 0xa1c1ef8357003a))) (q (q (w 0xc240c080ff0012 0x1c00a830f00ee 0xf7c00e402381ce 0xb1c0758017050e) (w 0xc4c011814d05aa 0x24187811d001a 0x54012831701fe 0xc540be80e7000e)) (q (w 0xc3200ac001061a 0xa0400740178002 0xdc04a400f8682 0x4040a2800b00b6) (w 0x3a409c813b01de 0x2411c822d013e 0xc4c059811d0032 0x39c18c8301001a))))) (q (q (q (q (w 0x6a005c3150012 0x7ac0c9400d803a 0x341b4823903de 0xb1c154800b060e) (w 0x4740a382d505a6 0xc5c10e830f013a 0x640038009001e 0x59c0b9817702be)) (q (w 0xc1a005c017002a 0xb5c156839307c2 0x3c18b811d028e 0x24187809d0612) (w 0x5cc0bb815f000e 0x5c00a817902ce 0x96417940078016 0xa3414d829d033e))) (q (q (w 0x8c2004c173050e 0xfc009400b8332 0xe8c05d8290801b 0x96c12c80af0027) (w 0x14c1a84015800e 0x6e05780da8033 0x96400c836d0435 0x5cc04e801b030a)) (q (w 0x844003838102ee 0x6540f3800c8033 0x4c06c816b03ee 0xf24105820d03d2) (w 0x5f407f8015053e 0xe0418980a30032 0x1c000830d0422 0x39c0878002801b)))) (q (q (q (w 0x5f4000800d0622 0x7cc0be400382ee 0x1c0bb80030702 0x5610b83948007) (w 0xc2415f807706cd 0x28c110817905d2 0xc4c109823502fa 0x85c01682eb002a)) (q (w 0x4188830d000e 0x560068005061e 0xd6400e80b70611 0x18c002830f072e) (w 0x40068311061a 0x18c09d82cf055a 0x5418b811d0622 0xc340068005061e))) (q (q (w 0xc4c05180058002 0x2a00ac001061a 0x4c13e800b846e 0x34073817d0096) (w 0xe04002809f0006 0xa32001c007002a 0xda411c800b039a 0x1404f800301c6)) (q (w 0x3400a8381003e 0x82001c00701ce 0xc18583eb0056 0x1400483a2800b) (w 0xc18583eb013a 0x11c0d88030800f 0xc9c128829f0106 0x30c12d80f901ca)))))) (q (q (q (w 0x98c0038333020e 0x16001830b000a 0xd40f583db0521 0xd9c04383070622) (w 0xab4001830b0726 0xc2403b8001061a 0x140b3830f02f2 0x2f410b80f6800f)) (q (w 0xb5c16c814b062e 0xc3c1848077000e 0x57c000809d061a 0x59c0b9817902ee) (w 0xc1858263000a 0x5dc001830b066e 0xc1a000c00502e6 0xd9c1c98311057a))) (q (q (w 0xab4176826f04fe 0x57c16c82d705a6 0x85408e81790612 0xc2c10e80a70626) (w 0x3c18b83150006 0x5cc0088177013a 0xc2403b8001000a 0xc3c00b800502f2)) (w 0x502ce 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1636231 : (runProg 5 (evenMask 217) (s1636231,get4 s1636231 0) p1636231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  intro h16 h31 h39 h55 h56 h59 h61 h64 h79 h92 h95 h97 h103 h109 h112 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u62 := (R u64 (R u63 (R u56 Z3266 56) 63) 64)
  have u60 := (R u64 (R u63 (R u56 Z3269 56) 63) 64)
  have u48 := (R u64 (R u63 (R u56 Z3272 56) 63) 64)
  have u32 := (R u64 (R u63 (R u56 Z3273 56) 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u96 := (R (R (R Z4070 u32 32) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u124 := (R (R (R Z4139 u48 48) u60 60) u112 112)
  have u126 := (R (R (R Z4140 u48 48) u62 62) u112 112)
  have good : Claims4 f s1636231 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R u109 Z2323 109) u125 125),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z701,(R u126 (R u124 Z2992 124) 126),Z701,Z701⟩,⟨Z1185,(R (R Z3909 u48 48) u112 112),Z1185,Z1185⟩,(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨⟨(R u65 Z221 65),(R (R Z2616 u55 55) u59 59),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z934,(R u127 Z3260 127),Z934,Z934⟩,Z1262,Z1850⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z2722 u55 55) u61 61),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1051,Z3488,Z1051,Z1051⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z2062 u103 103) u112 112) u120 120)⟩,⟨⟨(R u15 Z519 15),(R u127 Z2843 127),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u82 Z1115 82),Z3688,(R u82 Z1115 82),(R u82 Z1115 82)⟩,Z1506,(R Z2219 u123 123)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R u109 Z2328 109) u125 125),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u124 Z3111 124),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R u96 Z1213 96),(R (R Z3952 u48 48) u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R u98 Z1739 98)⟩,⟨⟨(R u65 Z239 65),Z2639,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z951,Z3333,Z951,Z951⟩,Z1274,(R u109 Z1887 109)⟩,⟨⟨Z402,Z2736,Z402,Z402⟩,⟨Z1063,Z3542,Z1063,Z1063⟩,(R (R Z1470 u31 31) u61 61),(R Z2114 u97 97)⟩,⟨⟨Z548,(R u64 (R u56 Z2874 56) 64),Z548,Z548⟩,⟨(R (R Z1151 u31 31) u55 55),Z3792,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,(R u126 Z1533 126),(R u124 Z2257 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 (R u109 Z2420 109) 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z820 96),(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u96 Z1225 96),(R (R Z4115 u48 48) u112 112),(R u96 Z1225 96),(R u96 Z1225 96)⟩,(R u39 Z1765 39)⟩,⟨⟨(R Z295 u66 66),(R Z2645 u123 123),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z966 u81 81),Z3366,(R Z966 u81 81),(R Z966 u81 81)⟩,(R Z1286 u81 81),(R u98 Z1936 98)⟩,⟨⟨(R u65 Z449 65),(R Z2750 u125 125),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1072 u81 81),Z3591,(R Z1072 u81 81),(R Z1072 u81 81)⟩,Z1479,(R u98 Z2154 98)⟩,⟨⟨Z596,(R (R Z2935 u59 59) u61 61),Z596,Z596⟩,⟨Z1156,Z3835,Z1156,Z1156⟩,(R u96 Z1538 96),(R Z2271 u112 112)⟩⟩,⟨⟨⟨Z186,(R (R (R Z2537 u81 81) u97 97) u114 114),Z186,Z186⟩,⟨(R u82 Z907 82),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u82 Z907 82),(R u82 Z907 82)⟩,Z1242,(R u98 Z1827 98)⟩,⟨⟨(R u15 Z308 15),(R u124 Z2682 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u82 Z1009 82),Z3463,(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R (R Z1363 u31 31) u59 59),(R (R (R u39 Z1982 39) u47 47) u55 55)⟩,⟨⟨(R u15 Z513 15),(R u126 Z2787 126),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u82 Z1103 82),Z3596,(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R (R Z1496 u95 95) u125 125),Z2200⟩,⟨⟨(R u109 Z654 109),(R (R Z2959 u123 123) u125 125),(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R Z1179 u95 95),Z3861,(R Z1179 u95 95),(R Z1179 u95 95)⟩,(R u126 (R u96 Z1542 96) 126),(R u109 Z2309 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u109 Z2325 109) u125 125),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z712,(R u126 Z2998 126),Z712,Z712⟩,⟨Z1188,Z3912,Z1188,Z1188⟩,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128)⟩,⟨⟨(R u65 Z232 65),(R (R Z2619 u55 55) u59 59),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z935,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z935,Z935⟩,Z1265,Z1852⟩,⟨⟨Z353,Z2727,Z353,Z353⟩,⟨Z1053,Z3538,Z1053,Z1053⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2064⟩,⟨⟨(R u15 Z531 15),(R u127 Z2847 127),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u82 Z1120 82),Z3719,(R u82 Z1120 82),(R u82 Z1120 82)⟩,(R u96 Z1527 96),(R Z2221 u123 123)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u126 (R u109 Z2361 109) 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1214,(R (R Z4025 u48 48) u112 112),Z1214,Z1214⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨⟨Z249,(R Z2641 u123 123),Z249,Z249⟩,⟨Z952,Z3335,Z952,Z952⟩,(R Z1282 u81 81),(R u109 Z1898 109)⟩,⟨⟨(R u65 Z443 65),Z2742,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1064,Z3543,Z1064,Z1064⟩,(R (R Z1471 u31 31) u61 61),(R u98 Z2145 98)⟩,⟨⟨Z554,(R u64 (R u56 Z2877 56) 64),Z554,Z554⟩,⟨(R (R Z1153 u31 31) u55 55),Z3805,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,Z1534,(R u124 Z2259 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2488,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z825 u79 79) u112 112),(R u126 Z3220 126),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨(R Z1231 u120 120),(R (R Z4135 u48 48) u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R (R Z1794 u97 97) u103 103)⟩,⟨⟨(R Z298 u66 66),(R Z2646 u123 123),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z970,Z3375,Z970,Z970⟩,(R u82 Z1319 82),(R u98 Z1937 98)⟩,⟨⟨(R u65 Z450 65),(R Z2751 u125 125),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1076,Z3593,Z1076,Z1076⟩,Z1481,(R u98 Z2157 98)⟩,⟨⟨Z598,Z2947,Z598,Z598⟩,⟨Z1162,Z3837,Z1162,Z1162⟩,(R u126 (R u96 Z1539 96) 126),(R u109 Z2304 109)⟩⟩,⟨⟨⟨Z194,(R (R (R Z2538 u81 81) u97 97) u114 114),Z194,Z194⟩,⟨(R u82 Z910 82),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u82 Z910 82),(R u82 Z910 82)⟩,Z1247,(R u98 Z1828 98)⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u124 Z2693 124),(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨(R Z1021 u92 92),Z3464,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R (R Z1367 u31 31) u59 59),(R (R (R u39 Z1983 39) u47 47) u55 55)⟩,⟨⟨Z515,(R u126 Z2788 126),Z515,Z515⟩,⟨(R u82 Z1107 82),Z3683,(R u82 Z1107 82),(R u82 Z1107 82)⟩,(R (R Z1497 u95 95) u125 125),Z2203⟩,⟨⟨(R u109 Z664 109),(R (R Z2960 u123 123) u125 125),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1180 u95 95),Z3866,(R Z1180 u95 95),(R Z1180 u95 95)⟩,(R u96 Z1646 96),(R u109 Z2311 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u109 Z2326 109) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u126 (R u124 Z3003 124) 126),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R u56 Z1192 56),Z3913,(R u56 Z1192 56),(R u56 Z1192 56)⟩,(R u98 Z1735 98)⟩,⟨⟨(R u65 Z233 65),(R (R Z2620 u55 55) u59 59),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z948,Z3317,Z948,Z948⟩,Z1268,(R u39 Z1868 39)⟩,⟨⟨(R Z377 u16 16),Z2729,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1057,Z3539,Z1057,Z1057⟩,Z1397,(R u109 Z2096 109)⟩,⟨⟨Z541,(R u127 Z2850 127),Z541,Z541⟩,⟨Z1126,Z3763,Z1126,Z1126⟩,(R u96 Z1528 96),Z2223⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u126 (R u109 Z2363 109) 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u96 Z815 96),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),(R u96 Z815 96),(R u96 Z815 96)⟩,⟨(R u96 Z1216 96),(R (R Z4041 u48 48) u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z1746⟩,⟨⟨Z261,(R Z2642 u123 123),Z261,Z261⟩,⟨Z961,Z3337,Z961,Z961⟩,(R Z1283 u81 81),(R (R Z1901 u97 97) u103 103)⟩,⟨⟨(R u65 Z446 65),(R Z2747 u125 125),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1065,Z3575,Z1065,Z1065⟩,(R (R Z1473 u31 31) u61 61),(R u98 Z2148 98)⟩,⟨⟨Z558,(R u56 (R Z2882 u55 55) 56),Z558,Z558⟩,⟨(R (R Z1154 u31 31) u55 55),Z3829,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,(R u126 Z1535 126),(R u124 Z2265 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2499,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u126 Z3221 126),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1235,(R (R Z4136 u48 48) u112 112),Z1235,Z1235⟩,(R (R Z1795 u97 97) u103 103)⟩,⟨⟨Z300,Z2647,Z300,Z300⟩,⟨(R u82 Z997 82),Z3397,(R u82 Z997 82),(R u82 Z997 82)⟩,(R u82 Z1323 82),(R u98 Z1948 98)⟩,⟨⟨(R u65 Z452 65),(R Z2752 u125 125),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u18 Z1077 18),Z3594,(R u18 Z1077 18),(R u18 Z1077 18)⟩,Z1490,Z2170⟩,⟨⟨Z618,Z2948,Z618,Z618⟩,⟨(R Z1176 u95 95),Z3841,(R Z1176 u95 95),(R Z1176 u95 95)⟩,(R u96 Z1540 96),(R u109 Z2306 109)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,Z1248,(R u98 Z1836 98)⟩,⟨⟨(R u39 Z310 39),(R (R Z2696 u114 114) u120 120),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1023,Z3465,Z1023,Z1023⟩,Z1381,(R u56 (R u39 Z2021 39) 56)⟩,⟨⟨(R u15 Z517 15),(R u126 Z2799 126),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u82 Z1109 82),Z3684,(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R (R Z1499 u95 95) u125 125),Z2205⟩,⟨⟨(R Z665 u79 79),(R (R Z2961 u123 123) u125 125),(R Z665 u79 79),(R Z665 u79 79)⟩,⟨(R Z1181 u95 95),Z3875,(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R u109 Z2313 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u109 Z2327 109) u125 125),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u126 (R u124 Z3004 124) 126),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R u96 Z1210 96),(R (R Z3931 u48 48) u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u98 Z1736 98)⟩,⟨⟨(R u65 Z237 65),Z2621,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z950,Z3321,Z950,Z950⟩,Z1273,(R u109 Z1886 109)⟩,⟨⟨Z381,Z2732,Z381,Z381⟩,⟨Z1058,Z3540,Z1058,Z1058⟩,(R (R Z1469 u31 31) u61 61),(R u109 Z2102 109)⟩,⟨⟨Z546,(R (R Z2855 u103 103) u120 120),Z546,Z546⟩,⟨Z1129,Z3787,Z1129,Z1129⟩,(R u126 (R u96 Z1530 96) 126),(R u124 Z2252 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u126 (R u109 Z2365 109) 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u96 Z817 96),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R u96 Z1222 96),(R (R Z4056 u48 48) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u39 Z1763 39)⟩,⟨⟨(R Z272 u2 2),(R Z2644 u123 123),(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R Z964 u81 81),Z3339,(R Z964 u81 81),(R Z964 u81 81)⟩,(R Z1285 u81 81),(R u34 Z1912 34)⟩,⟨⟨(R u65 Z447 65),(R Z2748 u125 125),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1070 u81 81),Z3578,(R Z1070 u81 81),(R Z1070 u81 81)⟩,Z1478,(R u98 Z2151 98)⟩,⟨⟨(R Z560 u79 79),(R (R Z2934 u59 59) u61 61),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R (R Z1155 u31 31) u55 55),Z3830,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,(R u126 Z1536 126),(R u124 Z2269 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2525,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z906 82),(R u126 Z3222 126),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1236,(R (R Z4138 u48 48) u112 112),Z1236,Z1236⟩,(R (R Z1798 u97 97) u103 103)⟩,⟨⟨Z303,(R u124 Z2681 124),Z303,Z303⟩,⟨(R u82 Z1000 82),Z3462,(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R u82 Z1332 82),Z1955⟩,⟨⟨Z512,Z2753,Z512,Z512⟩,⟨(R u18 Z1087 18),Z3595,(R u18 Z1087 18),(R u18 Z1087 18)⟩,(R (R Z1495 u95 95) u125 125),(R (R Z2195 u47 47) u59 59)⟩,⟨⟨(R u15 Z621 15),Z2958,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1177 u95 95),Z3854,(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R u126 (R u96 Z1541 96) 126),(R u109 Z2307 109)⟩⟩,⟨⟨⟨Z218,Z2594,Z218,Z218⟩,⟨Z917,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z917,Z917⟩,Z1254,(R u98 Z1839 98)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z2700,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1038,Z3467,Z1038,Z1038⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z2061 u103 103) u112 112) u120 120)⟩,⟨⟨(R u15 Z518 15),(R (R Z2802 u114 114) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u82 Z1113 82),Z3686,(R u82 Z1113 82),(R u82 Z1113 82)⟩,Z1500,(R Z2217 u123 123)⟩,⟨⟨Z671,Z2965,Z671,Z671⟩,⟨Z1182,Z3901,Z1182,Z1182⟩,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R u109 Z2317 109)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1636231 ok1636231)
