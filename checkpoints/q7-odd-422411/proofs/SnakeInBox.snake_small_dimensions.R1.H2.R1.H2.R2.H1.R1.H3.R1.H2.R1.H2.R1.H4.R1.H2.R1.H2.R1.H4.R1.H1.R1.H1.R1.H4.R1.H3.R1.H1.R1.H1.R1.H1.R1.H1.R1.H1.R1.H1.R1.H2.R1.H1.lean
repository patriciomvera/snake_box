import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2573744 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 113262583201856) (lf 141838208024582) (lf 141838208024582)) (lf 1417261) (lf 62128917192777) (lf 13724918087124272185396)) (node (lf 918828891648401546) (lf 1466419) (lf 22951903302) (lf 3211529)) (node (lf 954862087250813074) (lf 172627285327898) (lf 121510733389981) (lf 3342667)) (node (lf 19193348110) (lf 15638143177) (lf 132506789404841) (lf 95667175669776))) (node (node (node (lf 13355835527) (lf 138552290541646) (lf 13355835527) (lf 13355835527)) (lf 26941189349391) (lf 123709085556881) (lf 13872528070710125199416)) (node (lf 96216999387271) (lf 133603213598867) (lf 136904298930377) (lf 3440927)) (node (lf 119307280490633) (lf 16980123821) (lf 123160269373646) (lf 3490139)) (node (lf 1417385) (lf 1679437) (lf 139104396091597) (lf 105563317338136))) (node (node (node (lf 110512261243017) (lf 133056342933606) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622125) (lf 7718199315) (lf 16980549869)) (node (lf 114908697043081) (lf 1499191) (lf 121510733439131) (lf 3522863)) (node (lf 6107389979) (lf 12953452704) (lf 8302034753247350751392) (lf 3285391)) (node (lf 100617059360903) (lf 15906480269) (lf 13577380161132188991568) (lf 126454307012636))) (node (node (lf 10403045515) (lf 106114751783057) (lf 6241820693) (lf 8657838145)) (node (lf 14161191059) (lf 35737953558569) (lf 68725718605901) (lf 3350935)) (node (lf 1279072873654468628) (lf 126457663258823) (lf 131407277777063) (lf 3449251)) (node (lf 11879653513) (lf 8191291231262545068174) (lf 64329148424243) (lf 126456051843126)))) (node (node (node (node (lf 9799024774) (lf 1572928) (lf 9799024774) (lf 9799024774)) (lf 11879686315) (lf 101553310987325458780586000) (lf 136905641320629)) (node (lf 1140973575) (lf 63225878454323) (lf 5973385241) (lf 3178773)) (node (lf 83573018345606) (lf 12953542837) (lf 139103322218701) (lf 3490127)) (node (lf 106113677893777) (lf 1663051) (lf 136905372803241) (lf 113259361976336))) (node (node (node (lf 7305658333200028598407) (lf 131956025983066) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1360113478899417102) (lf 132505178546321) (lf 136905574121688)) (node (lf 113811198697607) (lf 1482805) (lf 1117015867454554312) (lf 3178789)) (node (lf 972865490711134344) (lf 864793395117523100) (lf 1585337444088905808) (lf 3375457)) (node (lf 1368103) (lf 7315529805) (lf 138554371571884) (lf 126454038577176))) (node (node (node (lf 900812294652559497) (lf 1982578) (lf 900812294652559497) (lf 900812294652559497)) (lf 62125695688721) (lf 120410819158163) (lf 3129472)) (node (lf 7674566190327676371080) (lf 170428060852262) (lf 999920078253867210) (lf 3424567)) (node (lf 120407060603027) (lf 1745101) (lf 1013430876934635680) (lf 3482023)) (node (lf 819750800968704134) (lf 43435743043599) (lf 132507192107241) (lf 136349911810076))) (node (node (lf 13624369291) (lf 132504104607917) (lf 16443416787) (lf 3219847)) (node (lf 12013756563) (lf 66524279136281) (lf 68725987057741) (lf 3473729)) (node (lf 10805813403) (lf 5436416071) (lf 1071984270166999206) (lf 3375485)) (node (lf 1400875) (lf 8781650092016033906830) (lf 134706483716275) (lf 136351656640566)))) (node (node (node (node (lf 4764852231) (lf 138551351017536) (lf 4764852231) (lf 4764852231)) (lf 1450157) (lf 114912858316945) (lf 136905641074869)) (node (lf 3154239499) (lf 11289920815357093109778) (lf 8120901705) (lf 3490073)) (node (lf 1253401) (lf 12550840477) (lf 139103053652125) (lf 3359063)) (node (lf 123705863905425) (lf 120410416455883) (lf 1080992019110232232) (lf 1179664))) (node (node (node (lf 84122371432583) (lf 126458870415456) (lf 84122371432583) (lf 84122371432583)) (lf 131403519221927) (lf 8855446076609906966672) (lf 16712007896)) (node (lf 927837190414786694) (lf 7852204085) (lf 51133398278171) (lf 3309861)) (node (lf 1946378251) (lf 1135009372759752860) (lf 123710025212065) (lf 3514795)) (node (lf 56628003266567) (lf 14832738507) (lf 16040911055) (lf 136349643374616))) (node (node (node (lf 5033287691) (lf 136355548954736) (lf 5033287691) (lf 5033287691)) (lf 62126769446953) (lf 133055135768722) (lf 8658067569)) (node (lf 7674638256168252833928) (lf 12282380454) (lf 990912328639266970) (lf 3211577)) (node (lf 120409073868947) (lf 6912811079) (lf 1982691) (lf 3424627)) (node (lf 1035927981531652230) (lf 1504245711217672206) (lf 132507057660081) (lf 1425454))) (node (node (lf 24740957921293) (lf 132503030800529) (lf 14564368533) (lf 3293443)) (node (lf 15944596496403) (lf 66524816023593) (lf 105181121517887267174711324) (lf 3178821)) (node (lf 14832378013) (lf 5436416009) (lf 1071983720075411622) (lf 3383707)) (node (lf 1342104577746755594) (lf 44535523155985) (lf 134156727763122) (lf 119859250413626)))) (node (node (node (node (lf 11208302727) (lf 1687630) (lf 11208302727) (lf 11208302727)) (lf 1941677) (lf 132506252353743) (lf 2039929)) (node (lf 5301985295) (lf 133603213615283) (lf 66526963769417) (lf 3440925)) (node (lf 119307280507029) (lf 16980074653) (lf 9298167940976408625308) (lf 3539287)) (node (lf 1008894837687255184) (lf 119860593524939) (lf 68727060930637) (lf 138548129792016))) (node (node (node (lf 110511187370119) (lf 136354475212896) (lf 110511187370119) (lf 110511187370119)) (lf 1071953480082866318) (lf 6107603027) (lf 1711438235534524524)) (node (lf 10035389090457605750796) (lf 16443154611) (lf 1558296054712582170) (lf 3326251)) (node (lf 3959644179) (lf 175930450911288) (lf 123709890961617) (lf 3424615)) (node (lf 96218610196615) (lf 15906513101) (lf 1974385) (lf 105563585773596))) (node (node (node (lf 9597722763) (lf 138555109113976) (lf 9597722763) (lf 9597722763)) (lf 132503030849709) (lf 6241820755) (lf 8658034785)) (node (lf 5570256915) (lf 100617260679318) (lf 53332555817037) (lf 3391803)) (node (lf 981886983818403986) (lf 12027736546106405347334) (lf 1612345848116068390) (lf 3342709)) (node (lf 7046897705) (lf 122609573945487) (lf 1085498367919390896) (lf 105565330604086))) (node (node (lf 112709673787531) (lf 8855234388183685070992) (lf 9003002018649834406036) (lf 3482023)) (node (lf 86321931657363) (lf 94300641436780481642561560) (lf 123709890977949) (lf 3342661)) (node (lf 19193348110) (lf 13490512009) (lf 66528037642281) (lf 3506559)) (node (lf 102816082649227) (lf 53331750412305) (lf 66528306159701) (lf 131953878499386))))) (node (node (node (node (node (lf 1138823) (lf 119859653066816) (lf 1138823) (lf 1138823)) (lf 3288703019) (lf 53331750363153) (lf 13724936101522781667380)) (node (lf 918828892453707914) (lf 32439284441139) (lf 1777753) (lf 3457291)) (node (lf 954862087519248530) (lf 12550824107) (lf 139103053766813) (lf 3359055)) (node (lf 88521223381137) (lf 14564270217) (lf 136904835915977) (lf 100065222246416))) (node (node (node (lf 11208417415) (lf 123159932829786) (lf 11208417415) (lf 11208417415)) (lf 26941189316623) (lf 132505178579089) (lf 13872528070710125068344)) (node (lf 113809185431687) (lf 837769598330101906) (lf 123709622395033) (lf 3473695)) (node (lf 720660063086346376) (lf 16980123805) (lf 1843297) (lf 3539291)) (node (lf 1482921) (lf 5436448843) (lf 139104396091565) (lf 113259898847256))) (node (node (node (lf 900803498022609030) (lf 136354877866086) (lf 900803498022609030) (lf 900803498022609030)) (lf 35737416622121) (lf 63228026183699) (lf 16980549853)) (node (lf 114910844559497) (lf 31339772796967) (lf 122610245066955) (lf 3309875)) (node (lf 50031738707987) (lf 178126521466952) (lf 1013431976714764448) (lf 3375473)) (node (lf 127005875364007) (lf 8707854109071898132620) (lf 13577380161132188991536) (lf 1277980))) (node (node (lf 11476787339) (lf 132504104607919) (lf 7852433429) (lf 3162371)) (node (lf 10403111059) (lf 35737953558553) (lf 68725718605853) (lf 3375425)) (node (lf 1279072873654468620) (lf 113263121064070) (lf 128108608413863) (lf 3539321)) (node (lf 15637815465) (lf 8781587041621250719886) (lf 63228563054643) (lf 1490998)))) (node (node (node (node (lf 1105927) (lf 131954281152576) (lf 1105927) (lf 1105927)) (lf 1417387) (lf 101553901283135817486237712) (lf 139104664576213)) (node (lf 3154255887) (lf 32439284424723) (lf 6510288969) (lf 3277077)) (node (lf 100065759912082) (lf 12953542829) (lf 123709890863261) (lf 3539279)) (node (lf 123705863938193) (lf 50033081294923) (lf 132506789159081) (lf 119856431841296))) (node (node (node (lf 1122313) (lf 133055537627226) (lf 1122313) (lf 1122313)) (lf 1360113478899384334) (lf 132506252353681) (lf 16712106216)) (node (lf 783705509597364358) (lf 3825639475) (lf 1008925627771322520) (lf 3195173)) (node (lf 972865490711117960) (lf 1135012671697354924) (lf 1585337444088873040) (lf 3408225)) (node (lf 30239724216359) (lf 7315628109) (lf 16175194343) (lf 1245208))) (node (node (node (lf 1138699) (lf 2031736) (lf 1138699) (lf 1138699)) (lf 35737416605713) (lf 133605361344659) (lf 1958111)) (node (lf 7674638247921714299016) (lf 170427993702438) (lf 8191345281055680184474) (lf 3506487)) (node (lf 102814874558603) (lf 14228750536) (lf 1859683) (lf 3506545)) (node (lf 1035927981531660455) (lf 1504246261309063238) (lf 132507192074449) (lf 138548935098396))) (node (node (lf 13624500363) (lf 132503030833297) (lf 14295916693) (lf 3227907)) (node (lf 14161240211) (lf 35737953542169) (lf 53332555702301) (lf 3506497)) (node (lf 86322065875085) (lf 5973286983) (lf 8781695141208057757862) (lf 3391869)) (node (lf 32438747504683) (lf 1712209) (lf 134706483585203) (lf 138550679928886)))) (node (node (node (node (lf 4765048839) (lf 119860592590926) (lf 4765048839) (lf 4765048839)) (lf 11879686285) (lf 123709085573321) (lf 1117027414004367540)) (node (lf 5301723147) (lf 102816619602099) (lf 5973286937) (lf 3244315)) (node (lf 1261056275853246472) (lf 16980074677) (lf 9298167940976811344028) (lf 3424599)) (node (lf 123708011454617) (lf 113813212455051) (lf 1117020816129196200) (lf 131951059927056))) (node (node (node (lf 92918464454791) (lf 1835104) (lf 92918464454791) (lf 92918464454791)) (lf 131403384971431) (lf 8855446076609906933904) (lf 136905574121688)) (node (lf 927837190347636870) (lf 7852171285) (lf 51133398212635) (lf 3326245)) (node (lf 3959660571) (lf 1135012671294636188) (lf 123710025179345) (lf 3539297)) (node (lf 56628540137479) (lf 15906480331) (lf 16040911023) (lf 138548666662936))) (node (node (node (lf 2885902347) (lf 138554572243056) (lf 2885902347) (lf 2885902347)) (lf 62126769446929) (lf 133055538421906) (lf 8658067553)) (node (lf 1204243) (lf 12282380438) (lf 999919527894007962) (lf 3277113)) (node (lf 120409073868939) (lf 56629748359175) (lf 1892455) (lf 3506547)) (node (lf 1384489) (lf 114912858300615) (lf 132506789224625) (lf 131953073193006))) (node (node (lf 42333143965709) (lf 132504104607889) (lf 16443482325) (lf 3326211)) (node (lf 29139004497941) (lf 66524816023577) (lf 123709890978005) (lf 3227973)) (node (lf 121506572181645) (lf 14027399367) (lf 1908841) (lf 3408255)) (node (lf 102816082665643) (lf 53331750412361) (lf 133605831098546) (lf 123157785346106)))) (node (node (node (node (lf 13355786375) (lf 131955220676686) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 123709085573265) (lf 66528306077753)) (node (lf 81605370723237347941498886) (lf 102816619585683) (lf 136904298930389) (lf 3522845)) (node (lf 119307817394327) (lf 12953493661) (lf 15101321435) (lf 3359067)) (node (lf 1008911880453062808) (lf 113263389532298) (lf 68727060930605) (lf 85772107743256))) (node (node (node (lf 92919001391241) (lf 138553498501216) (lf 92919001391241) (lf 92919001391241)) (lf 1071953480082833550) (lf 7718215763) (lf 1711438235534524508)) (node (lf 10035389090457605750792) (lf 1482901) (lf 1558295504352788506) (lf 3408175)) (node (lf 6107127827) (lf 175930450911280) (lf 123709890961569) (lf 3457383)) (node (lf 127005338443943) (lf 14027432077) (lf 62129722695729) (lf 113260167282716))) (node (node (lf 10403029131) (lf 106114751783081) (lf 6241853525) (lf 8658034753)) (node (lf 10134659219) (lf 35737953558581) (lf 68725987057755) (lf 3440955)) (node (lf 981886983818403978) (lf 127007486189767) (lf 1612345298024710182) (lf 3252619)) (node (lf 11879653543) (lf 122609439694991) (lf 1085498367650955440) (lf 113261912113206))) (node (node (lf 112710479093899) (lf 8855301943827497320592) (lf 188022394601542) (lf 3514795)) (node (lf 99516071190675) (lf 1531963) (lf 139103053766869) (lf 3342663)) (node (lf 2342938) (lf 14564335817) (lf 13282196226605859799080) (lf 3539327)) (node (lf 102266259734699) (lf 62127843434513) (lf 68727329415253) (lf 133053390143546))))) (node (node (node (node (node (lf 1204359) (lf 123158187999296) (lf 1204359) (lf 1204359)) (lf 7315234859) (lf 62127843385361) (lf 139104933028083)) (node (lf 1171471) (lf 63225610018867) (lf 6510288981) (lf 3244303)) (node (lf 100615582834835) (lf 12550824091) (lf 139103322218709) (lf 3440975)) (node (lf 106113677893785) (lf 15638012041) (lf 136904835915945) (lf 102264245534736))) (node (node (node (lf 13355901063) (lf 126458467762266) (lf 13355901063) (lf 13355901063)) (lf 25841409253391) (lf 132506252353737) (lf 13872528070709319761976)) (node (lf 113811198713999) (lf 1089971177462849682) (lf 136904298930329) (lf 3490079)) (node (lf 972865490711134356) (lf 16980025501) (lf 53332555800657) (lf 3244381)) (node (lf 1482925) (lf 6241755211) (lf 132507057627309) (lf 119856968712216))) (node (node (node (lf 900812294115631238) (lf 138553901154406) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416622097) (lf 12470512453668838203410) (lf 16980484317)) (node (lf 114910844690577) (lf 1396146674501828646) (lf 122610245066907) (lf 3359031)) (node (lf 50031738707979) (lf 1679561) (lf 1013431976714698912) (lf 3408241)) (node (lf 127005338427527) (lf 1695823) (lf 13577380161132188794928) (lf 131951865233436))) (node (node (lf 13624270987) (lf 132503030849681) (lf 14564368595) (lf 3187075)) (node (lf 12013723795) (lf 66524816023607) (lf 68725987057749) (lf 3408193)) (node (lf 1279072873654419468) (lf 126457260597382) (lf 131407143526567) (lf 3187075)) (node (lf 15637749897) (lf 8781650092566125297806) (lf 1666395641519816786) (lf 131953610063926)))) (node (node (node (node (lf 4764803079) (lf 133053792796736) (lf 4764803079) (lf 4764803079)) (lf 11611234445) (lf 123709085573325) (lf 139104933028053)) (node (lf 5301739535) (lf 63225878470707) (lf 8120967257) (lf 3326229)) (node (lf 100065759912070) (lf 12953542813) (lf 139103322218653) (lf 3244369)) (node (lf 123708011454621) (lf 50033081278475) (lf 136904835670185) (lf 123154966773776))) (node (node (node (lf 22541666230281) (lf 136354072559706) (lf 22541666230281) (lf 22541666230281)) (lf 1360112928808026126) (lf 8265082710607389065360) (lf 16712106200)) (node (lf 927820697673220230) (lf 7852171315) (lf 1117012018828214424) (lf 3227941)) (node (lf 1269787) (lf 1135012671697354908) (lf 123710025212121) (lf 3440993)) (node (lf 30239724199943) (lf 7315496973) (lf 16175194319) (lf 131951596797976))) (node (node (node (lf 1812062219) (lf 2064508) (lf 1812062219) (lf 1812062219)) (lf 62126769446957) (lf 133055538430163) (lf 1949918)) (node (lf 7674638256168252850316) (lf 100617327796375) (lf 999920078253867162) (lf 3522871)) (node (lf 120407060603019) (lf 1630279) (lf 23757471843) (lf 3359091)) (node (lf 1035923583082487942) (lf 1504246261309063182) (lf 132507057856721) (lf 105564793733166))) (node (node (lf 7453250302387237781643) (lf 106114751733905) (lf 14832836821) (lf 3260675)) (node (lf 14161436819) (lf 66524816023605) (lf 68725987057693) (lf 3522881)) (node (lf 121506572230805) (lf 7047028807) (lf 1044962122311188646) (lf 3416479)) (node (lf 32438747488267) (lf 53331750412365) (lf 134156727894226) (lf 105565599039546)))) (node (node (node (node (lf 9597689991) (lf 123159127523406) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 132505178595529) (lf 1135041812513849524)) (node (lf 3154239495) (lf 100617462112403) (lf 8120901657) (lf 3326235)) (node (lf 1261056277933662228) (lf 12550774941) (lf 9298167940976811278492) (lf 3473751)) (node (lf 123708011454609) (lf 120410282221707) (lf 1117024664621220008) (lf 133050571571216))) (node (node (node (lf 110510650499207) (lf 131956428636256) (lf 110510650499207) (lf 110510650499207)) (lf 792729753094504590) (lf 8855446076609772716176) (lf 2072701)) (node (lf 1187857) (lf 1482931) (lf 1558296054712647754) (lf 3309863)) (node (lf 6107144219) (lf 1581121) (lf 123710025179297) (lf 3309923)) (node (lf 10847144907794660253702) (lf 13758980237) (lf 16040714415) (lf 100066027552796))) (node (node (node (lf 5033517067) (lf 136355683172466) (lf 5033517067) (lf 5033517067)) (lf 106114751783085) (lf 1744981) (lf 8658067521)) (node (lf 1812111379) (lf 100617260679318) (lf 1810525) (lf 3326265)) (node (lf 837755303000948874) (lf 6912860231) (lf 1612345848116297798) (lf 3277173)) (node (lf 3825541159) (lf 122609573945547) (lf 1085498367919587536) (lf 138550143057966))) (node (node (lf 86321394720907) (lf 7084346957107568115856) (lf 14832803989) (lf 3350935)) (node (lf 10182981059645284720658) (lf 66524279021593) (lf 123709890977997) (lf 3260741)) (node (lf 14832345237) (lf 14564270279) (lf 66528037642343) (lf 3441023)) (node (lf 96218878664843) (lf 62127843434569) (lf 2007157) (lf 126456320278586)))) (node (node (node (node (lf 10134610055) (lf 133054732320846) (lf 10134610055) (lf 10134610055)) (lf 1433647) (lf 132505178595473) (lf 66528305946681)) (node (lf 96216999387275) (lf 133603213631667) (lf 123709622493337) (lf 3359007)) (node (lf 119307280507017) (lf 16980123829) (lf 15101321423) (lf 3391835)) (node (lf 1008911880453062800) (lf 119860459298954) (lf 68726792233005) (lf 100065759117336))) (node (node (node (lf 110511187435657) (lf 1884262) (lf 110511187435657) (lf 110511187435657)) (lf 1071952929991475342) (lf 7718264915) (lf 1711438235534458972)) (node (lf 114908697059465) (lf 2007221) (lf 122610379350227) (lf 3457327)) (node (lf 3959644171) (lf 1441222253865271344) (lf 123709622460577) (lf 3309929)) (node (lf 100616656707719) (lf 15906611405) (lf 62129722499121) (lf 119857237147676))) (node (node (lf 11476770955) (lf 97318524493969) (lf 7852466261) (lf 8657969249)) (node (lf 10403094675) (lf 31339772813337) (lf 53332555816989) (lf 3506491)) (node (lf 981886983751221386) (lf 113812943986823) (lf 131407277777123) (lf 3375481)) (node (lf 11342766217) (lf 122609439662223) (lf 1085497268139327664) (lf 119858981978166))) (node (node (lf 95118293082253) (lf 8855301943827497287824) (lf 22951952466) (lf 3547567)) (node (lf 99516339658901) (lf 172627285393450) (lf 121510733455517) (lf 3162443)) (node (lf 19193348110) (lf 15638077641) (lf 136905372803303) (lf 83572547584016)) (node (lf 95669055742090) (lf 62128917192781) (lf 68727597867093) (lf 136351925076026))))) (node (node (node (node (node (lf 1204363) (lf 126456722931776) (lf 1204363) (lf 1204363)) (lf 7315267629) (lf 62128917192721) (lf 136905641320661)) (node (lf 1140973579) (lf 32439150206995) (lf 8120901717) (lf 3457297)) (node (lf 100615582834823) (lf 102816283967642) (lf 123709890928797) (lf 3457359)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 136905372803273) (lf 105562780467216))) (node (node (node (lf 13356032135) (lf 1785946) (lf 13356032135) (lf 13356032135)) (lf 1360113478899417126) (lf 123709085524113) (lf 136905641238745)) (node (lf 113811198697611) (lf 1089973376486105234) (lf 136903761928345) (lf 3522847)) (node (lf 972861642219094152) (lf 16979959965) (lf 1585337444088905816) (lf 3318163)) (node (lf 12081004712) (lf 6241787981) (lf 131957301805228) (lf 123155503644696))) (node (node (node (lf 900812294652502150) (lf 1966192) (lf 900812294652502150) (lf 900812294652502150)) (lf 62126769446959) (lf 133605361361107) (lf 139104597410012)) (node (lf 6493974569610265067656) (lf 170428060852274) (lf 120410684874907) (lf 3408183)) (node (lf 85232590957988797898440714) (lf 1745097) (lf 1013431976446263456) (lf 3457393)) (node (lf 127005875298439) (lf 44535523106831) (lf 13577380161131920359472) (lf 133051376877596))) (node (node (lf 11476885643) (lf 106114751766673) (lf 14832804051) (lf 3195139)) (node (lf 14161207443) (lf 31339772715033) (lf 53332555767837) (lf 3440961)) (node (lf 88521223397525) (lf 1646665) (lf 1071984270166999238) (lf 3219847)) (node (lf 1044931881915957384) (lf 8781650092566125265038) (lf 1666395641519685682) (lf 133053121708086)))) (node (node (node (node (lf 2617368583) (lf 136352327729216) (lf 2617368583) (lf 2617368583)) (lf 15906218155) (lf 132505178595533) (lf 139104933028021)) (node (lf 43433863553039) (lf 63225610002451) (lf 6510288921) (lf 3424537)) (node (lf 100065692762246) (lf 16980123835) (lf 139103053717661) (lf 3342675)) (node (lf 106113677861009) (lf 1486237360156401674) (lf 1117024664621465800) (lf 126453501706256))) (node (node (node (lf 9740205152083120300038) (lf 138553095848026) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 131403519221931) (lf 8855378520966094717072) (lf 136905574121688)) (node (lf 927837190414786698) (lf 3825639445) (lf 1794139) (lf 3260709)) (node (lf 1946378259) (lf 1135012671697289372) (lf 123710025212113) (lf 3490145)) (node (lf 56628540203047) (lf 14027432139) (lf 16175194287) (lf 133051108442136))) (node (node (node (lf 2885804043) (lf 133057014022256) (lf 2885804043) (lf 2885804043)) (lf 35737416572945) (lf 119860996235410) (lf 8658067577)) (node (lf 7674638256168252850312) (lf 100617260679318) (lf 999920078253801626) (lf 3178809)) (node (lf 120409073885339) (lf 5302198343) (lf 1884387) (lf 3391859)) (node (lf 1035927981128999046) (lf 1504246261309030414) (lf 132507057856689) (lf 123156980039726))) (node (node (lf 15944059559947) (lf 132504104607913) (lf 16443449557) (lf 3285391)) (node (lf 7748434236364146507923) (lf 35737953443865) (lf 105180088500219139439820828) (lf 3547567)) (node (lf 121506840682645) (lf 5973352521) (lf 1071984270166769830) (lf 3359103)) (node (lf 1342097980676988938) (lf 62127843434573) (lf 134156727894194) (lf 113262180548666)))) (node (node (node (node (lf 10134560903) (lf 126457662455886) (lf 10134560903) (lf 10134560903)) (lf 1417357) (lf 114912858284177) (lf 1135043461982617780)) (node (lf 5301723143) (lf 133602945179827) (lf 66526963769429) (lf 3391773)) (node (lf 1261056277933662216) (lf 16980074669) (lf 9298154428528259072156) (lf 3490135)) (node (lf 864779649611399312) (lf 120410416439435) (lf 1941613) (lf 136349106503696))) (node (node (node (lf 92919001325703) (lf 133055940280416) (lf 92919001325703) (lf 92919001325703)) (lf 1071953480082866342) (lf 1728595) (lf 14020102025498824900700)) (node (lf 44533509398543) (lf 12148170901) (lf 1558296054712647706) (lf 3162411)) (node (lf 50031738724379) (lf 175926222979120) (lf 123710025113761) (lf 3342691)) (node (lf 100617059377319) (lf 14832771277) (lf 1080995317645164718) (lf 102265050841116))) (node (node (node (lf 80396297311661228071944203) (lf 138554706460786) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 97318524526737) (lf 5973385299) (lf 8658034801)) (node (lf 3422773267) (lf 12282282134) (lf 53332555817045) (lf 3359035)) (node (lf 981870491076804746) (lf 5302181895) (lf 1612345848116297766) (lf 3309941)) (node (lf 3825606697) (lf 131405666967755) (lf 1085498367919587504) (lf 102266795671606))) (node (node (lf 95117487743115) (lf 8855301943827497320616) (lf 16443416725) (lf 3449251)) (node (lf 10182981059645553156114) (lf 94300641436780481776877608) (lf 139103322218715) (lf 3293509)) (node (lf 8117288054694580748428) (lf 15638012103) (lf 66528037642313) (lf 3473791)) (node (lf 102815948431499) (lf 62128917192783) (lf 68727597867123) (lf 1523770)))) (node (node (node (node (lf 11208351879) (lf 136353267253326) (lf 11208351879) (lf 11208351879)) (lf 26941189349415) (lf 132506252353741) (lf 13872528070710125199448)) (node (lf 113809185431691) (lf 133602945163411) (lf 136903762026649) (lf 3408159)) (node (lf 119307817394325) (lf 12953428125) (lf 14967070927) (lf 3440987)) (node (lf 160532187676712) (lf 119860593516682) (lf 1639371844329504812) (lf 102264782405656))) (node (node (node (lf 110512261177481) (lf 131956831289446) (lf 110512261177481) (lf 110512261177481)) (lf 1450033) (lf 6107586579) (lf 139104664527069)) (node (lf 97317584773263) (lf 16443154581) (lf 121510733439179) (lf 3506479)) (node (lf 6107127819) (lf 12953460897) (lf 1013431976714764496) (lf 3244397)) (node (lf 127005875314855) (lf 14832738445) (lf 62129454063665) (lf 123155772080156))) (node (node (lf 13624254603) (lf 132503030849705) (lf 7852499029) (lf 8657969217)) (node (lf 12013707411) (lf 66524279136309) (lf 68725718605909) (lf 3522875)) (node (lf 1286173) (lf 127007486173319) (lf 128108608643239) (lf 3424633)) (node (lf 15637749927) (lf 8781650092566125297862) (lf 1990771) (lf 123157516910646))) (node (node (lf 112710479126669) (lf 8855301943827363070096) (lf 22951952454) (lf 3383707)) (node (lf 117108525703317) (lf 172627285393434) (lf 139103053766861) (lf 3293515)) (node (lf 2342926) (lf 14027399305) (lf 132506789404873) (lf 85771570872336)) (node (lf 102266125508746) (lf 53331750395921) (lf 68727597867061) (lf 138550948364346))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f3612482530f99 0x1f343c082470f0d 0x216e1fb83ca8f9b 0xf9242ec37b0695) (w 0x1a7242fc3e906e6 0x2186371869d8ee2 0x218e41885751071 0x5ea432c7710dc5)) (q (w 0x19f437648678282 0xcf433d86ea8ddb 0x1d843af48698d4a 0x1fca436c6e710d7) (w 0x1d84396486f8282 0x15d430f472d8ebe 0x20940a087f48ebf 0x21ce34e872890e3))) (q (q (w 0x1dbc324487582fe 0x1dc439448778cfe 0x21ee3b8876e90f3 0x21fe324887d8e52) (w 0x1dc436b48818a56 0x20fc203878e8daf 0x1cee33c873a9107 0x192443dc87b0eb9)) (q (w 0x221e0ef8594910b 0xf9c444c3af10b9 0x1dbc3b887429117 0x104420b834a911b) (w 0x224633e86a6911f 0xb5a113c1af044d 0xcf2449c1070382 0x13743e24895848e)))) (q (q (q (w 0x1de432448979052 0x192433e877a9133 0x1d24351489b8d4e 0xd341f3489d8d7a) (w 0x228608282d2913f 0x5f2451c4070a55 0x222c1f448a58282 0x229e15080089117)) (q (w 0xb12454c41b07cd 0x22740be48ab85ca 0x22be3718338915b 0x1abe33786af033d) (w 0x200c40284f71021 0x151423288889163 0x146c26784cd0a86 0x22d63ad86f29167))) (q (q (w 0x13be27783430e4a 0x7be33286b703dd 0x5fa35bc6050be1 0x22e619d88b790c2) (w 0x19be33786f50685 0x1bd6408830d0ffd 0x1bd419183190fd9 0x22ee0fc80088deb)) (q (w 0x22f63b5876d0e55 0x1da245fc5870c51 0x1cc4397467f8cfe 0x14a4461c6eb1183) (w 0x1c1e3a48706918b 0x151a463c26f0681 0x1cc438448c9884a 0x232e18e81a68e13))))) (q (q (q (q (w 0x14a233bc6770d91 0x53400446c990e6 0x1dc438d48cd8292 0x1b62467c7290e37) (w 0x234634f86d98eda 0x200a469c6551075 0x1da246ac8230cc2 0x231419d471b8e36)) (q (w 0x67c0f786a8918b 0xd04108833083df 0xd0c33a86f891af 0x104c1a548d98d66) (w 0x151c284850511b7 0x13d446d48dd8a86 0x1dd63ba864891b7 0xd2c284840d0a89))) (q (q (w 0x147446e84a3093a 0x1424282834a91bf 0x13fc1c884ce91c3 0x239633c86bc91c7) (w 0x1c0ac48e78456 0x10341a5415982b6 0x23a60c988de82b7 0x56a475c5b106c9)) (q (w 0x150c2a284a3093a 0x23be3b886c491db 0xbfa478c86d0c45 0x19ec36548f38502) (w 0x151444484c891eb 0x1c4a47bc51b09ee 0x23e635087138ec2 0x1dc438848fb88fe)))) (q (q (q (w 0x1a8247ec75d0e23 0x38c08748ff8cee 0x1af43a487769203 0x241611589038c92) (w 0x1c12360c67d0d81 0x13fc1a547058e26 0x1f7c24687e8920f 0x242e38887289213)) (q (w 0x1a92486c76d0ed5 0x78c0d3467b8cf6 0x243e0ef81a68d4b 0x1f7c40282e51071) (w 0x1b443b386aa9223 0x96c0d34913833e 0x245e12a81a6922b 0x1aca48cc6f10685))) (q (q (w 0x18b233ac19f0cea 0x96c48b46b38c0a 0x18c4304890e922f 0xc240d3491b8c5a) (w 0x19a4355819e923b 0x1aae48982f88cd3 0xe6a489c8c30675 0x7dc004491f8762)) (q (w 0x248e2da864c9243 0xb2c17f86d90d8d 0x24961cb80088d8f 0x22493c6050bdd) (w 0x147432649298536 0x1c0e3b887029257 0x1c72496c3cf0e52 0x107c29f492f8eda)))))) (q (q (q (q (q (w 0x18342c388e10696 0x214a498c62d0c62 0x214a499c8450afa 0x203a49ac7d504c6) (w 0x1a8a49bc6570cbe 0x24ee1e789398e0e 0x24f6329864f1071 0x20e249fc1b7034d)) (q (w 0x17624a0c6570cba 0x196440749438b42 0x196c41c4945900a 0x15ba4a2c9450cc2) (w 0x69a4a3c1bb0b02 0x1cec38a49498642 0xaf4352494b8ab2 0x1294108862d0c62))) (q (q (w 0x40a4a6c1930682 0x5d615d847502ea 0x19e44a7c6a302fd 0x19405546bd8d7a) (w 0xd2a4a8c3e707be 0x254e2a283df0762 0x8c44aac2b505a1 0x23ec0bf4957922e)) (q (w 0x256e206895292b3 0x245a4aec0db02e9 0x13224afc1c312aa 0x70c11e4961872e) (w 0xf941b2806b12c7 0x259605385b507ce 0x259e420843d1049 0x192419d88650edd)))) (q (q (q (w 0x2196434817e8edf 0x37423a816d0205 0xade15b810282db 0x208a23ac50102ed) (w 0x8e2434c7bf026a 0x8aa4b4c0a703f2 0x16942ea496b8d7a 0x175c1be859292db)) (q (w 0x96c11d496f8bb2 0x4cc3e04971836e 0x1cc43bc49738fea 0x25d644d817e8ef3) (w 0x250441a865910a1 0x41414d82d29283 0xdec1c085da92ef 0x25ee33c874692f3))) (q (q (w 0x1efc41d84e31045 0xd1c1a4843492fb 0x26061af83e692ff 0x1b6c3a8c7610ea1) (w 0x260e1d7839c8db7 0x17602e8063018d 0x16a23b8c7710e99 0x26162ed85d70772)) (q (w 0x134a4c3c5930bb5 0x1d3248fc4cd123e 0x1d74312467f8cfe 0x26261f583e68e9b) (w 0x262e183820b03f9 0x1aa44c6c7650cc5 0x1d3a4c7c19f0002 0x11c4081474f8eda))))) (q (q (q (q (w 0x264e1c180449323 0x212c4cac2e51011 0x19943318000932f 0x19961b983648cc7) (w 0xf9a3a2c90d0e89 0x17dc2f34999804a 0xfa433283e49337 0x8ec10481fe8ccb)) (q (w 0x119c28c499d847a 0xb8c17287b0933f 0x6840d183309343 0x269620a834a9347) (w 0xcf233ec67d0dbd 0x19e437446df85ca 0x13ec48346798e8e 0x191a483c4c90e8f))) (q (q (w 0x84411c49a7857a 0x76c11c49a98416 0x191c15e86129357 0x26be14682fe935b) (w 0x11424d8c2390fa1 0x10541f349b388d2 0x26de2e885a6936b 0x1bf24dcc57f0ba9)) (q (w 0x17dc41046fd8eca 0x236e27988da8ecb 0x14fa4ddc5430a8e 0x9143c949bd8832) (w 0x87412389bf8fa6 0x26fe3e689be9383 0x1ce24e1c2e9101d 0x13d41a547398ec2)))) (q (q (q (w 0x271e236834a938b 0x272600f802707c1 0x164a4e5c3af0735 0x27362ea85d903c6) (w 0x273e23783830695 0x27124e8c4a10695 0x125431149d389e6 0x275e10c85a693ab)) (q (w 0x68413d49d98c8e 0x78c318427b84fa 0x276e209815a84fb 0x27762d6841907bd) (w 0xd0c000898d0de1 0x263615a82a28de3 0x263a4efc5b30a9d 0x185a145c2830516))) (q (q (w 0x278e32189e1857a 0x145a4f2c9df0bdd 0xd2a4f3c30f061a 0xa7416c49e9884a) (w 0x151c1db854293d7 0xd141a484ad13db 0x27c62b9862a93df 0x67a4f9c29d060d)) (q (w 0x8441a048d991b2 0x27de2d5854e93eb 0x27e62a2837b0a85 0xcca4fdc46f0c8d) (w 0xd2a4fec643057a 0x1984408403f807e 0xdd41b149ff8ca6 0x280e48985269403))))))) (q (q (q (q (q (q (w 0x144e28983490a29 0x17b228ac7310e95 0x111c266874b88e6 0x281e0458782940b) (w 0x5ec504c8730a4d 0x134c1d884cc9417 0x3a41828154941b 0x284614e85f2941f)) (q (w 0x1512509c76d0d3d 0x188a50ac1950842 0x17dc43dc64910f6 0x286643f8526942f) (w 0x12d450dc92f0ee5 0x287632984db0c92 0x287e1c5838d0de1 0x28861be83730add))) (q (q (w 0xe6a511c2190c8d 0x289626684c900d2 0x289e16388ff02fd 0x184a514c6550671) (w 0xce2515c2b90bd6 0x16a2478c65b11e2 0x9bc2eb4a2d877a 0x277628e89dc945f)) (q (w 0x6e00d8379008d 0x192c518c57d0bb5 0x11fc485852a9467 0x1c76509871c946b) (w 0x1c361a188b50e19 0x10e437844098812 0x12741a548b5887e 0x15cc2ed4a138946)))) (q (q (q (w 0xbcc19e8625047e 0x274624d89d0946f 0x28b24f4c41f13d1 0x28b62ed85d5042a) (w 0x14aa51cc1f5034d 0x4cc0bd4a3b90e6 0x5ec24788fa947b 0x16d44d5823c947f)) (q (w 0xf9c00f89509357 0x1a403083e492a3 0x12dc46785269483 0x145628a872e919f) (w 0x1c5a397c29d0bdd 0x23fc16348f591ea 0x11f447c817e91ff 0x291651d817a9487))) (q (q (w 0x5ea523c4dd1431 0x16042b448fb91f6 0xfcc2954a49837e 0x293613683409497) (w 0x1c5a527c1db0399 0x1de623f86490ef2 0x2862528c7730c91 0x6f416b4a5389da)) (q (w 0x295e26d8a1894ab 0x19243b5876d0ee5 0xd0a31bc6370ed7 0x21e436246f98df2) (w 0x1c5e39887168d8b 0x28a23b9c67d0ef5 0x1b3243cc7330dda 0xb1c3bd86cd8dde))))) (q (q (q (q (w 0x296e1748a598c92 0x29761f2802107bd 0xcc0654a5f8832 0xf7c52e836494c3) (w 0x2996439817c94c7 0x299e325836507c5 0xb4416980230399 0xef41dc853e94d3)) (q (w 0x2236446864894d7 0xb4a536c2730681 0x16143184a6f81ce 0x182414b85ee94e3) (w 0x1bce379834294e7 0x159c2b4802706c5 0x29de1af857094eb 0x221e2b388870ae1))) (q (q (w 0xf9a53cc57d0c51 0x11a43144a7b803e 0x29fe302864694fb 0x18ea540c1df0b21) (w 0xa5c2f84a838bea 0x50425c4a858c12 0xd0e37b8342950f 0x17b42f982b90c2d)) (q (w 0x1cb6396861e8def 0x1a9e37786a702fd 0x1c82544c49f0c59 0x54c26947218e62) (w 0x1dce3b986489517 0x191a23cc0ff08f1 0x21e42934a8d89f6 0x2a3e3b982fe90f3)))) (q (q (q (w 0x182c548c5050c8d 0x192443e85289527 0x12da54ac4db10fb 0x151a50dc6491436) (w 0x191a54bc54508da 0xd5442d4a9991c2 0x26f628e89bc90b7 0x5f254dc57d0ba9)) (q (w 0x8c1684a9d811a 0x37c15b4a9f85a6 0xade28f88e281bf 0x278a471c335137d) (w 0x195c3af49bf88e6 0x278e330852a8ebf 0x25824b4c5b512d1 0x147452f49618a3e))) (q (q (w 0x29560838a5494bf 0x2372451c65d1145 0x198450148dd8a3a 0x254e28e89529407) (w 0x1dba4adc34512b5 0x19c40004aa18caa 0x19ce33980008ce3 0x2333c6670001)) (q (w 0x19b4000466b8cd6 0x15e34180568003 0x67a336c6a9033d 0x1ac40cf46838d5a) (w 0x1aa63bd8648833f 0x1a5a324c7770c91 0x1d8434746978eda 0x1a1e3a486868d1f)))))) (q (q (q (q (q (w 0x1a4202bc74900ad 0x1bbc34d46918e62 0x199e3b386668d37 0x1a0a335c75b0cd5) (w 0x1d6c37946838eb6 0x63a080008d5b 0x19c2358c7270dfd 0x1c9c1a146718e4e)) (q (w 0x1a36370868c8687 0x1ae234ac6e10d29 0x1b8436a46b98dc2 0x19ce37086728dab) (w 0x26da370c4691455 0x16b452f46ef8772 0x1bfe00189648de7 0x2a52393c65314ad))) (q (q (w 0x121c1a147318ca6 0x6844c347418922 0x7323a4c5a9042a 0xef42ec475b8032) (w 0x1c075898a8ec3 0x1db643b86e28ecf 0x298a361c6710d85 0x21ac31247778722)) (q (w 0x4d40bd477b8d42 0x261e2d089cc92cb 0x17ca3a5c4670e95 0x5f24dbc5ef08d2) (w 0x16ac3264a2b9272 0xf7c032839c94af 0x8542d44a5f87ce 0x2a4254ac5d50bb6)))) (q (q (q (w 0xd3444349d793ae 0x2a8e3038a789523 0x2a961ab834f0de1 0x2233cc6790675) (w 0x24bc5284aa786be 0x2aae073844e9553 0x1512556c0ed089d 0x142c2108aaf8316)) (q (w 0x1d163a286389563 0x1892559c76d0679 0x1c3a436c33d10da 0x9a40d34ab58ce6) (w 0x2ae621b85f0956f 0x25c049834f1169 0x2aee0bf847d08fe 0x2341fd8a2b0799))) (q (q (w 0x1a9610886a49457 0xb4255ec1dd0089 0x76c1684abf8abe 0x4b421b84cc9583) (w 0x226c0bd4ac388fa 0x2a8e24d8aa2958b 0xce2563c67b02f5 0x1c6c25b4ac98dda)) (q (w 0x2b2e3b4863a8e37 0x12da3b6c76d0671 0x165c2ec4acd8e3a 0x1c6c31d4acf8c7a) (w 0xd941f3471b826e 0xe74568c0650006 0x2256aca6315a7 0x9bc0d34ad7803e))))) (q (q (q (q (w 0x287a56dc34115b3 0x4ec56ec357069e 0x152c2fa85e495bf 0x179624a8a428a97) (w 0x227e23f8085113d 0x1c6a570c51b1449 0xc6c0d3471b89c6 0x2b96136821115c7)) (q (w 0x166e2cd859911b1 0x186c1a0823f0b8d 0xd0410882788c37 0x1d7430d862491b3) (w 0x186e3ae861f0e86 0x29f651285cb14f9 0xd6633986fb06b1 0x276237dc12d02f5))) (q (q (w 0x4b42674ae78c1a 0x2bae306864695d3 0x12da576c57d14e9 0x29ba577c13509c6) (w 0x8440d34af181da 0x143c288834a95e7 0x2bd606c86728a1f 0x69a4fdc46d13f5)) (q (w 0x26b257bc27104d6 0x1cfc2cf4af993f6 0xddc1b985d48b3f 0x17641be85d68e7f) (w 0x1894158860295f7 0xe941e54afd8c3e 0x15fc54a4aff874e 0x69a2bfc5ab068a)))) (q (q (q (w 0x9b40d34b01852e 0x13c2582c31d1607 0xe3a278c6ad0e4a 0x1461e783cb00a2) (w 0x149a392c3b50191 0xf3245ec63b117a 0x1ad40da4b078712 0x15c41bb85689613)) (q (w 0xc1c18b81fc9617 0x2c263388b08961b 0x2c3e18382b50549 0x1142588c6c902f5) (w 0x1512589c4cf01d6 0xd5423d4b1593d2 0x2c6621b847a962f 0x1d9a58dc61d0c75))) (q (q (w 0x2574095476781da 0xe6c267495d8252 0x114400380eb163b 0xa741684b1f944a) (w 0x4ac06d81029643 0xc5c0d340db8252 0x140427e834a9647 0x14437e8918964b)) (q (w 0x72601381c88dfb 0x159a593c5a10c8d 0x18b20e4c5690392 0x2cae50c8b298906) (w 0xd2a596c4410901 0x160c2b34b2f8b0e 0x159c1ba8a749663 0x129c24f834a9667)))))))) (q (q (q (q (q (q (q (w 0x2b965728340966b 0x217259bc57d0c61 0x18c242ec46d076e 0x18543164b398b0e) (w 0x2c4e58984c89677 0x18aa0a4c1490999 0x19cc3804b3d8c1e 0xf3c0288093012e)) (q (w 0x185259fc355165a 0xec0944b41857a 0x19e633c85c69687 0x2d162c881a30c29) (w 0x2d1e1928327034d 0x18b2500c0251401 0x1d1c53f4b498c12 0x2d361cd84d09697))) (q (q (w 0x17b25a7c3b70695 0xa642f84b199632 0x168453f4b518c12 0x111c3a38b538696) (w 0x17b455685ee96ab 0x2d5e14e8a68955b 0x298a5acc1e30b21 0x2c4a5adc3df06ea)) (q (w 0x15442b84b5d8722 0x2d86306862c96bf 0x2d8e051809f0011 0x2d962c4857d0399) (w 0xd2a5b3c60d0695 0xdf43144ae795ce 0x2bae575834a96d3 0x2c942674b6b8e8e)))) (q (q (q (w 0x2db603183e4964b 0x2c125b7c5f70c75 0x232a582c34104ce 0x63c5824b718642) (w 0x934128867496e7 0x2dde1d889c696eb 0x17b25bcc5730add 0xecc2ea4b7b8c0e)) (q (w 0x269620789a496fb 0xd2c20a85871529 0x153c3a54b7f8b5a 0xd141a484a89703) (w 0x1d261d987489707 0x27325becb7d1529 0x160451747498e92 0x2e1e1508306970b))) (q (q (w 0x14aa3abc3430ead 0x2e262e085158a2a 0x29da5c5c48d0a55 0x112c0a44a77838e) (w 0x71c1af856e8293 0x1cb6396852a971b 0x179a3a9c7170ea5 0x16844d64b8f8bea)) (q (w 0xd6c5984b918692 0xee41a54b318b62 0x2e562c2862a9727 0xcf25cbc3490739) (w 0x1b8c29586250b7e 0x1dd443b88c110d6 0xfac5224b999132 0x2e7621e847c9737))))) (q (q (q (q (w 0x297a5cfc43d08f5 0x2e8e1a28ba186ea 0x290a478c5f711e1 0x16b45d14a43887a) (w 0x2e96307862c9747 0x2e9e323885d0c51 0x151c2a284a111c1 0x2eae33e83009753)) (q (w 0x13325d6c40d13a1 0x16dc3264baf82aa 0x191c31385d49763 0x2b340bd4bb38b42) (w 0x18b42398b40959b 0x2ede2378614976b 0x13b445e4bb98c56 0x17fc2fe859a917b))) (q (q (w 0x2ef609b84b69777 0x2efe31d8bbb0c79 0x21e25e0c9110c41 0x13b4501487989da) (w 0x2f1617987e89787 0x166a462c4db1189 0x69a2bcc5770af2 0x2f2618a8bc78622)) (q (w 0x2f2e09c813d0ce5 0x18ea5e6c2ed0671 0x19b25e7c3390562 0x19c25e8c2410486) (w 0xd2a5e9c13b027e 0x14fc5eac50b0a0e 0xbae175833897af 0x67a4a1c4231285)))) (q (q (q (w 0xc1a5ecc2410486 0x11942f64bdb856a 0x28411d4bdd88de 0x231612288c497bf) (w 0xfa25f0c2590471 0x11942274be3814e 0x26ac0e7823c97cb 0x271623689c497cf)) (q (w 0x2fa626780eb0991 0x2aaa5f5c0e7123d 0x1d5c57e4aab88ca 0x2bf620d85448eaf) (w 0x284a5f6c31f15c5 0x198444c4bef9562 0x3340f0801a97e3 0x15d4436401b8192))) (q (q (w 0x77c0e7486d848e 0xa6430485ee97e7 0x2fde0dd823697eb 0x17625fcc30b1239) (w 0x85c0404bfb8422 0x4d40be408182ee 0x2ffe1ad834a97fb 0x1332600c0a307cd)) (q (w 0x6a41154c038e8e 0x18c45a2862c980b 0x30163608c04968b 0x301e0d0825912dd) (w 0x1b2216c3af0859 0xcca604c4cf077e 0x30361088c0b856a 0x2d3a607c0e50011)))))) (q (q (q (q (q (w 0x2d3e26984cf08ce 0x17cc2f682b90545 0x260e4c183e69823 0x8e2587c1f9161d) (w 0x7044ce4c138b5e 0x305e0e182d6982b 0x1e2a60cc20f0bad 0x91c1228829083a)) (q (w 0x20d420e878c9837 0x260260ec247048a 0x9c406749818b62 0xf941b98b4e983f) (w 0x1d7c41c4c2187d2 0xa9c15c862a9847 0x309e1248784984b 0x170a614c28d0bcd))) (q (q (w 0x18b42b985f50e8a 0xedc21a47458c62 0x30b63a785e69857 0x7ea617c28d0589) (w 0x190c5a041fb8412 0x7c01085709683 0x30ce11587d09863 0x2a2c2288467099d)) (q (w 0x30d623384509517 0x20c261bc5ad0c99 0xd744da4c39835e 0xddc1f349b58b5a) (w 0x2a562d68415152a 0x18aa61dc57d0ad1 0x141c4ed4c3d88de 0x31062a18c3f8a8e)))) (q (q (q (w 0x1512621c2db131d 0x12445dd4c4596ee 0x311e1d9839c9777 0x1512624c39d07d1) (w 0xec41ce4c4b975a 0x313e2ef8550989b 0xd921bbc37706c9 0x1c44c74c5186ea)) (q (w 0x18143974c5380de 0x315e2c385d498ab 0x22c3c44c598b5a 0xfec2e34c5b8132) (w 0x19741fb8b8898bb 0x317e04c89749713 0x1eea61ccc390fbd 0x1f12630c7ef0266))) (q (q (w 0x1efa631c7f90266 0x318c5c487f30266 0x13b42934b8998c2 0x319e09a87c498cb) (w 0xfdc634c2471001 0x2002635c5c10b86 0x25343fe4c6d8132 0x31be3cf87ed0fe6)) (q (w 0x73a638c20b03fd 0x31ce11c82350b66 0x8e411b806115ad 0x31de21e88ce98eb) (w 0xb6263cc30b034d 0x8da63dc1c1020e 0x82c1834c7d8b5e 0x32061af802898ff))))) (q (q (q (q (w 0x201a641cb0b06c5 0x10f438d4c8586aa 0x321e1a685708e37 0x301a644c467089d) (w 0x69a603c5a30b5e 0x15442b64c8b9352 0xfe4203881a991b 0x136c26e87ca991f)) (q (w 0x324e0f987d09923 0x69a64ac9e90bb5 0x13b44174c97862a 0x2072648cc910f7a) (w 0x17dc42447658eca 0x17dc3ca4c99909a 0x27b428b4c9b8f32 0x8240d349ed8a86))) (q (q (w 0x4a44c88122993b 0xe341c588b49323 0x95412d891c993f 0x2ae62fa8ab89943) (w 0x145e1a283470a2d 0x27e24becc9112f9 0x120c2a145178a2e 0x146c2274ca389aa)) (q (w 0x329e0e2823a994b 0xd2a5efc1b917bd 0x8ea654c421084e 0x192c655c01d0046) (w 0xb5c1688c0f195b 0x32c612c81a6995f 0xe045404cb384be 0x32de315862d196b)))) (q (q (q (w 0x11bc1a38a810c61 0x10ca65cccb70c2a 0x8da218c431068a 0x10ce325820f042a) (w 0x7fa65dc3f70a51 0x170a65ec23b00c6 0x69a65fc2470aea 0x27a42bf4cc184e2)) (q (w 0x16ac4dc457f868e 0x15f42d585d69373 0x331603481549987 0x14fa663c6611431) (w 0x192c64a4cc993d2 0x10a41a54ccb9992 0x3336034815c8853 0xf8a667c5b10c99))) (q (q (w 0x176a1f0c3e10c96 0x69419743e38b5a 0x196442c432d865a 0x2012197c93d1076) (w 0x1642469c9ff11a6 0x1e7a49ec5ad0b62 0x1a924ffc7fd092a 0x1a963188341057a)) (q (w 0x334624684950f4d 0x33443d8848f1071 0x334e12d834099a3 0xae42f580ed054d) (w 0x16442e98c1299ab 0xd242174c1386fa 0x123c3d14cd7868e 0x336e15c82d099b3))))))) (q (q (q (q (q (q (w 0x2d7a4b1c5b312c5 0xe542654cdd8b66 0x123c3d54cdf89ea 0x123c41b4ce19066) (w 0x18c11b4ce38f5e 0xb4407282a680c7 0xfac29f4ce585ae 0x33a61bf804499cf)) (q (w 0x2322031c0630475 0x316a675c3451426 0x2312676c4190856 0x77c11d48c58ca6) (w 0xd1454a4cef83c6 0xd141ce885e952b 0x33ce2c4898499e3 0x33d6241863119a1))) (q (q (w 0x33de2a781bb034d 0x25f267cc5b30c99 0x1d7a67dc4d5099a 0x17c0414885910a) (w 0x33fe308834a99fb 0x22ca581c2671605 0x3f40954d0189f2 0x1be404886729a07)) (q (w 0x340e59a8d029a0b 0x341e1a283490955 0x2d02377c2150ddd 0x16ac54d4b4188e6) (w 0x34260c78a4c9537 0x2a325c2c5ab1709 0x16ac4a34a8d8c16 0x316620a8c58928f)))) (q (q (q (w 0x2fda5b7c64f16dd 0x146c66f4bf78b66 0x2e8e1bd8ba299bf 0x32ea5e6c64f1799) (w 0x195c65f4cbb8cba 0x342e3308338997f 0x2f9a4adc34912b5 0x6846794be78b6a)) (q (w 0x221632b88849a1b 0x1dda50bc64f142d 0x194433c4777868a 0x2f3e32a8bce8cf3) (w 0x31aa45ec6531179 0x147c6104c6b8cba 0x1cb632c872c9843 0x1d1230dc6570c35))) (q (q (w 0x196c51b47458ca2 0x2bc00180b0946f 0x42c002810c815f 0x42e28e895a8163) (w 0x1dda086c007161d 0x197c43647778a3e 0xfe404783ce90db 0x1a1404d495b86aa)) (q (w 0xc2430b409b8cd6 0x185c2f74685861e 0x140aa4617936e 0x96c5f64b0f8006) (w 0x31c411a4d0f8682 0x344615e81a698e3 0x2fca689ccef034d 0x1e625f9c0270ac6))))) (q (q (q (q (w 0x1eea68ac82107f2 0x7fa68bc77f07f2 0x83e11b8063041e 0xb4a68cc9d10c59) (w 0x6a411d4d1b8212 0xad41694d1d810a 0xa9c00281cc9a3f 0x20841aa88449a43)) (q (w 0x34962d787d09a47 0x16bc0e181b712dd 0x34a600e82d69a4f 0x32da695ccbd046d) (w 0x25c40d34d2d8386 0x34c669682d69a5f 0x165263ac06718e9 0x151a585c5691616))) (q (q (w 0x271e4f78545138e 0x17ba699c3551031 0x7040044d358aca 0x34e615e862a9a6f) (w 0x34ee3c683fb1029 0x34f62da80a91331 0x215269fc29705a1 0x212a6a0c8410aea)) (q (w 0x351641e8d438aea 0x320c2b84d478b8e 0x20dc5ce88229907 0x352e07181569a93) (w 0x11a107c20f0bb1 0x146c2674d4d870a 0x107420c81989a9f 0x354e1e080829aa3)))) (q (q (q (w 0x17726aac0a50195 0x6fc2a74d578a7a 0xa745908d598c2e 0x1016202859a9ab7) (w 0x35765ab81db1641 0x2c2a6afc5b51255 0xa4c0d34d618386 0x359623486149ac7)) (q (w 0x359e3ca83fb1039 0x20b233fc67f0bcd 0x1be26b4c7c909c6 0x3cc62946b98d72) (w 0x58e0b1816101e2 0x35ae098812f0ce5 0x1be26b6c14f099d 0x2a0c3164d6f8912))) (q (q (w 0x35c618a8d629507 0x9416b4d73860e 0x2c8401182d29aeb 0x358c1694d77853a) (w 0x226bcc023037a 0x2e726bdc0e51956 0x41c0934d7d892a 0x34a600f8d289aff)) (q (w 0x36061be837b0c61 0x179a6c1c35d07c1 0x129408447538ea6 0xa7414986149b0b) (w 0xc1c03089a89b0f 0x362e0e0823c9b13 0x69a6c6c585034d 0xc4c5914d8f837e)))))) (q (q (q (q (q (w 0x364e07182d29b23 0x34a41688cef1ac5 0x70c1684d958382 0xb5c0df8d629b2f) (w 0x6fc6414d9985a6 0x193c3b58b6e9b37 0x12dc55c863a9b3b 0x21dc39087691573)) (q (w 0x2ee43184d9f9132 0x2b2a6d0c5891773 0x1da45df4acb90ee 0x150c0f0895c977f) (w 0x187a4aec1930682 0x193c2cd85790922 0x368e0c983408af3 0xb1a495c5b11255))) (q (q (w 0xaf43974da5851a 0x36a628f83629b4f 0x1f6a6d5c89b1149 0xb426d6c817035e) (w 0x4cc3de4295852a 0x36c60be88a51b5f 0x1f0a6d9c57d0391 0x1b6417f8db58266)) (q (w 0x36e66d8869f1b6f 0x113407782810fee 0x46c08f815918b6 0x1f441a584230332) (w 0x192c2d78d8117d2 0x17744f489a51112 0x1904302860d145e 0xc3c31586310c86)))) (q (q (q (w 0x9bc2c483410646 0x181431540ef96e2 0x20f44ad8832823f 0x36c435187070f22) (w 0x316c5c288190fee 0x28bc18785af0fa2 0x1624191862b0c82 0x192c483415996e2)) (q (w 0x360421681591366 0x18ac3208a2f0bba 0x9bc2c4811f01de 0x2cd431940ef96e2) (w 0xf8c20785d70c82 0xc8c0cc80ef0b5a 0x2dc42c4826f0682 0x3604211834a81df))) (q (q (w 0x9bc320860d0bba 0x28fa0accb710b12 0x18aa216c81906aa 0x2dc42c480ef02b2) (w 0x5660a08dae81df 0x18ac31886411aad 0x9bc2c4834101de 0xa343fb40ef96e2)) (q (w 0x28be32c887c889b 0x8e25c2c6591101 0x355e001801f03fe 0x1e426d7c1350f6d) (w 0x6bc4214db18116 0x16ac2b44dbb8fd2 0x36fe20e83e29b7b 0x32ec6e0c09910e9))))) (q (q (q (q (w 0xd5404c83d09b87 0x371e0ed823c9b8b 0x1b8c6e4c2470675 0x373634e88351b97) (w 0x20526e7c2e30671 0x1c745774dd18132 0x37562be89849ba7 0x21926ebc7171a91)) (q (w 0x10f46144dd98116 0x376e2fa8b289853 0x1126eec63b0a4e 0x20f205ec37f017a) (w 0x37861e78ddf86aa 0x1f364e087cd1015 0x1f8c6f1c1af1079 0x196c4284de58456))) (q (q (w 0x142c5094de78cbe 0x3240f082769bd3 0xb9455941e1819a 0x37b614e85f09bd7) (w 0xf3a6f7c9df03f9 0x8540664df186aa 0x26ac3e84df38436 0x37de0dc823a9beb)) (q (w 0x37e60a0808b02f9 0x342a6fdc4e50685 0x9740d34d0b85e6 0x139437c4dfd84ae) (w 0x12645254dff89d2 0x37ee2748dfa9497 0x71c700c10705ad 0x15a46778b0a9c07)))) (q (q (q (w 0x36260fc8d889c0b 0xb42703c4470695 0x28c4c04e099ac6 0xa7c53785f29c17) (w 0x383626d852894df 0x320a707c0a70471 0x19cc6ff4c319862 0x125c24c859a9c23)) (q (w 0x1266054899c892f 0x2a4709c1c10475 0x1da458d8a189c2b 0x2c6e43b88af10ee) (w 0xf9270bc183019d 0x198a70cc09f072e 0x15f43154e1b827a 0x387e252862c9c3b))) (q (q (w 0x1aa22cfc6830b3d 0x106c2a346839756 0x14745f78bab8a3a 0x150c2838ca897df) (w 0x2ac45098e218a8e 0x38962798b7e9c47 0x3172713c51f0c99 0x26dc2274e2984a6)) (q (w 0x6a41654e2b8be6 0x24344978ab89c5b 0x13e40c688b29573 0x38c62d7864c9c5f) (w 0x1dda5fbccbd17ed 0x37ec0cf440d881a 0xd2427a8b5c997b 0x6a411a4e338a36))))))))) (q (q (q (q (q (q (q (q (w 0xc0446881809c6b 0x19442038e0c9c6f 0xbfc56386dc9c1b 0x43a563c1330dbb) (w 0x38e6094812b01f2 0x49409180191325 0x2bec3a34e3b8576 0x38fe2c2854e9c7b)) (q (w 0x390e4938e41823e 0x2742722c9db0a7d 0x13745de4e478b42 0x162459a86309c93) (w 0x146c2664e4b8b42 0x393e10181ee9c9b 0x394658a849b0a85 0x150c2a2849d1951))) (q (q (w 0x395631f86289ca7 0x30ae42f8c2b07c9 0x15ea72bc89b1539 0xdb62ab855b06da) (w 0x17644bc83bd0695 0x15ee09c8e1a8ab7 0x13d44e84e1b8cda 0x396e2a685569cb3)) (q (w 0x7b40d681ab0515 0x136c31d4e5d83d6 0x39864e888c89cbf 0x15142a3850b13a1) (w 0x25404886708a17 0x399607682a29cc7 0x2bf2557c42b155d 0x11b42ad4afd832a)))) (q (q (q (w 0x399e47085428ab7 0x2ae2734c89d0451 0x50447984db0282 0x176c2d28b2e9cd7) (w 0x108c2144b2f8bb2 0x29a2736cb2f0853 0x28e411c4e6f852e 0x39c603e80cc9473)) (q (w 0x305c16880631af5 0xae465c4d7b8386 0x18c6574e73996e 0x39d60828008995f) (w 0x1acc08f838116b1 0x16441c0862c96b3 0x1aca59ecb3d0c1e 0x91c5504e778906))) (q (q (w 0x39ee509853e9cf3 0x339273ec0991149 0x27442a14e7f836e 0x3a0e21388e09d03) (w 0xcaa729c1911ca5 0x8440f04e8581fa 0x68c71d82ce9d0f 0x98c5344e3b856a)) (q (w 0x17dc3e54e898afa 0xb9419c4e8b8f8e 0x1f92746c8110fd6 0x280c19c825305ca) (w 0x3a3e29387330dda 0x1ed2748c7271005 0x12344254e9385ca 0x266e21e899a9d2b))))) (q (q (q (q (w 0xc447478d131309 0xa42689c23903e6 0x4ec04482918d86 0x1b0e1658b9d009a) (w 0xb240bd817f05be 0x1b3444888030fb2 0x344c39487110e66 0x149c11d81a905f6)) (q (w 0x5fc5e786c285bf 0x216441687e902f6 0x1c4448682df101e 0x1cac37688910d9a) (w 0xbec29387330e52 0xcf216fc23b0352 0x1b8c0bf852b016e 0x1b2c477867b1182))) (q (q (w 0x200c3ee82e50592 0x344e258847c8d87 0x1b2c33d871702f6 0x20443f582e50592) (w 0x20b2361c6c309b6 0xb7c361885909b6 0x5fa16fc23b0352 0x185c42446c3811a)) (q (w 0xc444788cf70d97 0x23c611c81f30476 0x22ac747c8ef115d 0x6a417288f10502) (w 0xb22478c8090476 0x3454172852b0d8a 0x8ec0d488f11022 0x212c16f851f0fc6)))) (q (q (q (w 0xb7e0ce88d31d2a 0x214362c8750a4d 0x22be34e88ae91e3 0x1f7474bc2e502fe) (w 0x234c47884db1006 0x15cc3bd48f1810a 0x1f6c2ed82e502fe 0xfac1fc8c8f1002)) (q (w 0x23c428f88750a56 0x1faa3bdc08511a6 0x234c3bd88111d2e 0x147c40f477b810a) (w 0x136c1fc88f1905a 0x1a7439485270a56 0x282274bc85902fe 0x3a5a74cc17f09b6))) (q (q (w 0x1dee04288d30ef6 0x136c7068acf10a1 0x3836290882d07b2 0xb6c170824b033d) (w 0x37ec74dc3390676 0x1a7439486e30a52 0x147c7064e9d82fe 0x1ca474e83f9103e)) (q (w 0x5fc34f869d121a 0x122c484880f10b2 0xb7c042877b091a 0x91436f42df91a6) (w 0x1dec74c88028ef7 0x234c3f18e0d916e 0x1bb419d4e998116 0xfe4489852a9d3b)))))) (q (q (q (q (q (w 0x91474c851f0fb6 0x383274cc8d30fb2 0xfe451d4e0d8116 0x22dc3bd880102fe) (w 0x3a64706851f18b6 0xb946ec477b91a6 0x1dec40887eb048a 0x22c74b477b91a6)) (q (w 0x22e23bdc8d30ef6 0x38361228dd98116 0x1f443bd848d101e 0x51a16fc8d305be) (w 0x5ec23e869501b2 0x136c20186f9010e 0x149c295845f09d2 0x1c4443588c10c46))) (q (q (w 0x1b9c37588b70d3a 0x3a44172833d0dc6 0x5ec57a847c8ef7 0x100c37c80870112) (w 0x149c295845f09d2 0x1c4443588c10c46 0x1b9c37588b70d3a 0x100e172833d0dc6)) (q (w 0x234311c8750a55 0x22de40086e787f2 0x1f8c3bd851f0806 0x100e11f815f05f6) (w 0x149c28f84b1105d 0x2304410817b08fa 0x1bac046869d0e22 0xb9419e88650dc6)))) (q (q (q (w 0x8fc20188110fd6 0x20b426d8a028807 0x3a5c046881f0a3e 0x8fc201880f10b2) (w 0x19cc09d8acc8807 0x14a41ff86f9116a 0x147c41684db1226 0x2340438089103e)) (q (w 0x121440788591172 0x8fc201848d0916 0xb7e0ce88d305be 0x176c0e084331b29) (w 0x20a41f580090bb2 0x149c451852b09b6 0x25a40bf869d0e52 0x38343e8440392ee))) (q (q (w 0x8ea201c4030867 0x22c3e889691a6e 0x25dc2908403010a 0x70445d8d728807) (w 0x53c4bb8caf036e 0x100e40484030866 0x32ba3bdc2451d39 0x6dc6b949138382)) (q (w 0x240fc814b00c6 0x2044219c4331226 0x100e4bb88d30806 0x100c4b4c23f0edd) (w 0x147c45b440391a6 0x234c20188111d22 0x10cc4b4880e8807 0x25dc201848d101e))))) (q (q (q (q (w 0xb7e469819d05be 0x100e0bf8d1d0591 0x207a16fc2df0f21 0x149c294848d07f2) (w 0x22de0a880088867 0x1f0a57ac2e50fc5 0x1f8c201823f1786 0x2bd42468e8f115e)) (q (w 0x82c199440391a6 0x176c4294af5860e 0xcf42b985bf047e 0xfac43586e30c4a) (w 0x5ec52286a10d3a 0x11fc1e3852a8b7f 0x1a7438888c102fe 0x3a3441086e30dd6))) (q (q (w 0x16fc09a882f0a3e 0x100c3f587cb05ca 0x60c42588d3091a 0x1074567440385be) (w 0x2b3e04c817e948b 0x22444868a450fb6 0x91c399872b0fca 0x13b45e18527047e)) (q (w 0x51a522c48d0f6a 0x1c9c335c66b0d26 0x5ec0d6809101ae 0x21e416482c702fe) (w 0x291417288af1d1e 0x26443248af891a 0x147c154882117b2 0xa04338882f15ea)))) (q (q (q (w 0x4c40978135035a 0x16fc16482c7025a 0x1fac3e582e51d1e 0x16fe17d848d115e) (w 0x5fc0bd812f1cc5 0xb6c3998bd91122 0x13b45e188790a4e 0x259404c88f090cb)) (q (w 0xea431e48af82fe 0x28a416d8bd90686 0x1b8c394833b0a52 0x22bc34f869d121a) (w 0x13b4432848b090a 0x16fc42c87c90fd2 0x234c40484030fa2 0xc1a201c2df0306))) (q (q (w 0x1a7437d45bf9176 0xcec6b186e3060e 0x8e40db823f04ae 0x240fc809d047a) (w 0x21964bb88d31126 0x224e0bf889d0459 0x24404a812f131d 0x212244ec17f02f6)) (q (w 0x19c45ec48f1853a 0x29166bb8008931f 0xbb439988911139 0x21e429382430482) (w 0x234c3e184ed1786 0x219624688650fa2 0xd3c52583f31259 0x212c432884c90f3))))))) (q (q (q (q (q (q (w 0x294a44ec18310cb 0x203c40887b9091a 0x60c4698403113a 0x2a411d42df85be) (w 0xb7e16f88328807 0x17dc21e867f16dd 0x19fe140829d106e 0x1f9244ec0010d15)) (q (w 0x1c3a496c1a70b12 0x36422281470d2a 0x18ec2fa8b2a8d2b 0x11f438b8bf09497) (w 0x5fc0bd804d0d2a 0x1e0c129892c8d2b 0x24b416d8cbc925b 0x17d431c892d840e))) (q (q (w 0x120c245862d0c62 0x292c27284db0d2a 0x1b8c3b4833b03ae 0x24346ee469590ee) (w 0x2f0e34e87290d3e 0x1a5465ec67b17e1 0x292e3b58a4a8d2b 0x4468ec4410cd5)) (q (w 0x5ec23e847f009a 0x1de269bc71102fe 0x1e2c28f8789078e 0xcec295817f016e) (w 0x2de69b86e30e52 0x51c22080d70bcd 0x5ec02686ad0d26 0x24b20a3c77102fe)))) (q (q (q (w 0x1da419d863903ae 0x18c42fa81470dc6 0x2dc241848b0c5a 0x292c27484e509b6) (w 0x19aa05bccbd0d2a 0xb1c026800f01ae 0x1f8c0bf817b0592 0x1a744778a4b09b6)) (q (w 0x2de05b83390dc6 0x88c0a3c23b0fa1 0x1a4e11f80850352 0x1e2a06bc0d70521) (w 0x22c62d82918a3e 0xc4418a80b68d2b 0x176a05bc15f05f6 0x147c40c46ad8b12))) (q (q (w 0x1e44413808d0ee3 0x2de0c180b6925b 0xb7a653c0a9194d 0xcf205bc8d3016e) (w 0xd0c74d4d37849e 0x1b8c245848507fe 0x136c43b872710fa 0x377647f817a9b2b)) (q (w 0x26aa05bc0b71099 0x77c6b849ab814e 0x18b4315811b05ae 0x1a544868e5e9ae3) (w 0x238c19d88b90dca 0x78c2c482370fa2 0xc541818d6303be 0x35c42fa8bb70c62))))) (q (q (q (q (w 0x1b960c1829d0526 0xc5408d890f0c61 0x243e16982d10622 0x2dc16f88d30dca) (w 0x238c6ec87d08dcb 0x77c0f18589046e 0x18c418a83031ac6 0xa741498d71176e)) (q (w 0x1b9448781830f32 0x2de16f88d3016e 0x234c52584ed0f85 0x214a05bc0b705be) (w 0x2dc42642df848e 0x1b9645d87d0816f 0x1f4245dc2db0cd9 0x26440c490f9352))) (q (q (w 0x17d424188bc9ae3 0x18b26ecc62b0c62 0x16343184e5f966a 0x8641088cc29d1b) (w 0x208428f882e9d23 0x122c1f98a349d2f 0x1d445c74e99869e 0x12dc241871f0c5a)) (q (w 0x292a38fc43d119e 0xc46bf48cf89da 0x35fe1358e6c971f 0x202238fc1350e3d) (w 0x2a411e40b7816e 0x3a6e33b8e2c9cdb 0x179a74fc08b12e9 0x1c5c3a8847d1bb6)))) (q (q (q (w 0x20ca6edc8990eea 0x21a456240b7816e 0x317c40a851f1d43 0x3a96525884c9d47) (w 0x317c4104ea792fa 0x3aae34a89749d53 0x3a9e3e88ea7095e 0x11f274dce9b0d41)) (q (w 0x120c3318ead81b2 0xae417c862d0d9e 0x3c11d89170552 0x21402681a903aa) (w 0x5fc0bd82cb058e 0x3abe30c8281066a 0x3abc3da88cf0fd5 0x1aa433d87170d9a))) (q (q (w 0x6140888ea71132 0x17a42b44ea7831e 0x21144998eaf9c3a 0xc0c11b4eb190a6) (w 0x6bc3ea89351d67 0x10f40d488571d62 0x24bc33b84b70596 0x4d44b2869f0d42)) (q (w 0x1f2c140897d105e 0x348c499856e8fab 0xf3c6f881a9069a 0x1a8c33b87070596) (w 0x3454046817f0d42 0x1e643ea851f1042 0x3a9c329865d0fd6 0x1f56140818f030a)))))) (q (q (q (q (q (w 0x20b434a848d0d89 0x123450489649d4f 0xa6421e88549d63 0x12343e481a715de) (w 0x1a7449787290a4e 0x22c3bf4eb58d3e 0x259475cc17f1d6f 0x3a9c75ec89b1d77)) (q (w 0x3a9e3e8897d065e 0x1a9e399892d0d4d 0x3afe416848d0a4e 0x96c16581a91d65) (w 0xa043508eb50cee 0x123450c4eb38616 0x3b064b287c91d6b 0x1ca442c848d0a4d))) (q (q (w 0x3afc760869d1d66 0x6140c7897d065e 0x63c0c28ea70fc6 0x13b42194eb38faa) (w 0x1eec41087890e52 0x316c0bf8c5f0d3a 0x149c24687969d7f 0x24b40bf44338866)) (q (w 0x1f2468b8b8a925b 0x216468a8b8a9d83 0x10ce2198ec109da 0x1a9e257851f0d4e) (w 0xcbc0c781851d66 0x3af475547d58faa 0x226c5fe4b8b8fa2 0x2fe46778dd89d67)))) (q (q (q (w 0x1ef45e1817f010a 0x3af64b287c29bb3 0x6146ec8ec19136 0xf8c2c48bf89bb3) (w 0xfac2038853126a 0x1e6441781351622 0x63c0c28dd90f96 0x18240d34dd9843a)) (q (w 0x25f46ec85209d87 0x2e2e0c2818f1716 0x2862647cc8f0f21 0x63c4964dd98906) (w 0x1ca468a8528925b 0x63c496869d1786 0x1f0c276884c925b 0x2e2c257851f125a))) (q (q (w 0x9bc679492d830a 0x215c5a881a71717 0x4d425b8437087a 0x1f2c185897d105e) (w 0x25ac11f898499e7 0x24cc1a6856f0352 0x34544ad83cf108a 0x1c1c679851f1042)) (q (w 0x5fc34f86a3125e 0x214c3cc830b0116 0x24d46868bf89267 0x194c32e88531266) (w 0x24b60c78185125a 0x1f44753851f1d7d 0x17f42224933865e 0x35ac3878b6f0c76))))) (q (q (q (q (w 0x5ec23e8089025e 0x2244388890d02fe 0x149c39987290e56 0x20b43de878b091a) (w 0x10f455c88548e1f 0x12343e4813515de 0x1a7449787290a4e 0x1c3c75e89358d3e)) (q (w 0x20ba387c97d065e 0x33ce42c87cb1d62 0x1a9c197897d0e1e 0x6143ea892d065e) (w 0x16240d3470f831e 0x1ab613786ac8fab 0x3a9e3e2871f109d 0x3442758c30b1ac5))) (q (q (w 0x245c3e84ebd83be 0x24b649680b69d7f 0x2bbc391889102f5 0x21544168135087a) (w 0x3b16293848d0f92 0x22c3e8830b1a5d 0x21fc7624d2f810a 0x4d463b4ec5853a)) (q (w 0x1dfc3c58795091a 0x25f47624c778f2e 0x213419786a7065e 0x4d449a817a8d4f) (w 0x24d624687c9105a 0x31da6adcd5b034d 0x5fc1848d5b1a5e 0x24d429387331122)))) (q (q (q (w 0x1a9c197897d0616 0x4b42df87d0926b 0x22440bf817b18b6 0x33ca219c4330e66) (w 0x10cc28f897d126a 0xcbc35382d3020e 0x25dc0c78185125a 0x3aba05bc0b70e1e)) (q (w 0x2dc41944338afa 0x10f4616869e816f 0x19ec0bf45bf97fa 0x1c3e2c2856e8d4f) (w 0x361a496c2e51095 0x2d04316493588e6 0x31de3288834985b 0x11b4679c3810955))) (q (q (w 0x2b2a697c62d0c56 0x9c42ed4acb89b6 0x8e26adc41d0b12 0x1e72757c1f304ae) (w 0x1e823cec9a1178a 0x8ea4e1c9a11386 0x1dba5e2c25d036e 0x1f444148ec5848e)) (q (w 0x376e21e8dda9d8f 0x209a764c6051091 0x3940934ecb8a3e 0x1acc30682a501be) (w 0x3b365d2803b0c5a 0x2e9418c819d1646 0x3b3e241864b016e 0x69a768c6051559)))))))) (q (q (q (q (q (q (q (w 0x3b1a766cba51d9a 0x2ab2769c1a71ab6 0x147c302811f1c7e 0x91c4274ed5893e) (w 0x13746ed87c69daf 0x3b340d38ed51432 0x67476583170626 0xa0432580b70632)) (q (w 0x291c3dc4ddb9d9e 0x1e32767c8030632 0x16fa76cc1831d3e 0x20dc069819f1cc6) (w 0x1acc15282010bea 0xa045d28ecd0c5a 0xc5c6c64ecd8f7e 0x352414c811f1b1b))) (q (q (w 0x6bc4188ecd0906 0xb8433b87130596 0x25946ee86a105b6 0x3b640ce87bf10d2) (w 0x376c40288230fbe 0x2dc3e8851f0502 0x4b45624ddb8c96 0x43c08181269db3)) (q (w 0x18340fe8003000e 0xc1c0d3803b0c5a 0x120c5d283171db2 0x147c3258ed283fb) (w 0x2e7476b833a9da7 0x1a8434e87130dc6 0x3b143e24ed782f6 0x3b6c09a8ed69db7)))) (q (q (q (w 0x3b4c0d38d5b1c86 0xc4c18b87d10c96 0x3732721c51f1d9e 0x1efc0d389651ab6) (w 0xc4c72188051046 0x7f43e8851f062e 0x2dc6ed8319033a 0x22342e341fd8c96)) (q (w 0x192c18c80b6911b 0x9ac2d185d89b9b 0x1c7a721c41d1bb7 0x1c7e3dc880d09ba) (w 0x3b143e284dd1d4d 0x390c14e82810fa2 0xa74140864b0e3e 0x2b147628c669c87))) (q (q (w 0x356c14e82810e3e 0x192c7658e431ac6 0x147c750871f8fa2 0x37340ce864b016e) (w 0x77c5914c6783fa 0xb4408d8ba50c62 0x2dc0fe8c6705a6 0x10cc40341fd8c96)) (q (w 0x10f40d481af101a 0x24bc33b84b70596 0x192c4b2869f0d42 0x358a633c1350502) (w 0x319c3ec8ddb9bb6 0x202c26e841d1ab6 0x192c330865d0f72 0x3524219883098cf))))) (q (q (q (q (w 0xb2c24181a9035e 0xb6c33b87131d9a 0x25946ee86a105c2 0x1efc140864b0fbe) (w 0x10746ad8ddb10d2 0x319c402865f106a 0x192c05b8dcd033a 0x2032219c51f11aa)) (q (w 0x2b3421b843d0d6e 0x19843dc84dd026a 0x20d46ad8d9098cf 0x67463388050cbe) (w 0x7f446a84330632 0x1f4428f864b016e 0x7260ed81c883fb 0x3412219c1351589))) (q (q (w 0x110c22b83a3012a 0x224425b84b917fa 0x1aa450c892f06de 0x4d426e8a5110fa) (w 0x23565e98bd88887 0x319e42484430f85 0x212c2468a470f85 0x35a6e6cecb1a0b)) (q (w 0x1a4c4ba42ad855a 0x344a6edc64b1bd6 0x390e50c8ac50e2e 0xc646824ea19132) (w 0x2dc0fe89451d96 0x6720fec8330c96 0x27c46354d058632 0x91c19d86e912f6)))) (q (q (q (w 0x211c2d08e5e8dd3 0x165c3e886410dd2 0x1ba60fe864b016e 0x1a744f8cacf1031) (w 0x31ae123833b0dc6 0x192c2c482710bad 0x31ac42381a71cbf 0x34143748313062e)) (q (w 0x7f432580b70fa2 0x397a374c8331012 0xc4c0d34c6b9c96 0x397e6358d909c97) (w 0x3a9e330865d1016 0x201432f8e5f1069 0x2dc3748d051d4e 0xb943c146e98c96))) (q (q (w 0x376c1644d058f2e 0x1f6c40f82e51d1e 0x22be45787c89bb7 0x17b272fc2e50ed9) (w 0x162c2c0854f1c0e 0x3a3e62f88189c0f 0x25140fe8ea78fa2 0x32f40be41fd8dd2)) (q (w 0x214c26d88288dd3 0x1e6426d878a997b 0x3b3e23b80de9d9b 0x20a2769c89102f9) (w 0x2f6276bc7c5026a 0x110c4274edb8686 0x1be2221c7c51052 0xb5a275c4eb09ce)))))) (q (q (q (q (q (w 0x22445fe4c05980a 0x3b7e0a08ac49dbb 0x1f5c3c28d950ffd 0x22c76f87849b2b) (w 0x36ac3fb4ee18fa2 0x3b8e3e88eab1dc2 0x19844194ee583fa 0x1eda774cee51dcf)) (q (w 0x3bb63f88eeb8866 0x3bb476f8a4b105d 0x1f44469897d1d46 0x3a8e0998ac491a7) (w 0x3bbe7768edf0f7a 0x11f2778c51f0cc2 0x18142f884371cee 0x26bc17f88370502))) (q (q (w 0x1a7c35086d90e26 0x208c43487f310ce 0x147c4698ef10fbe 0x7f4774818311a7) (w 0x3bc662d89749cef 0x233e41088cf0f75 0x39de73b8ee71d4d 0x37343f98edf1045)) (q (w 0x376a6e6c51f128a 0x60c6e6894518be 0x7f43e88e771dd2 0x376e5d281a69b9b) (w 0x1fda6e6cdcd1011 0x1bac19d4e7783fa 0x1a5676f86949dd3 0x22e2779cedf0f15)))) (q (q (q (w 0x1f4434a8ef3048a 0x9143c84ef58a3e 0x3be677a8e769def 0x1ef44178bc31479) (w 0x3bf64be8edf1df7 0xcec371869d1479 0x29a41408a8e9dff 0x306c4148a331ab6)) (q (w 0x1f44325823f048e 0x1ef40998eff0a3e 0x60c60dcedf0a3e 0x373673b8dcd1df2) (w 0x69a467cc5f119d 0xc940d34e6f9cde 0x3bfe77887d09df3 0x36d40be4f019b9a))) (q (q (w 0x3c1644c867b1e07 0x3c040c18f079ae2 0x373673b87d11b9a 0x1e42780c1bf19c9) (w 0x8843414f099bf2 0x3c3633d88a51e17 0x3b2a787c36908fd 0x2a8273bce771dbe)) (q (w 0x3c360a088991e1a 0xfe44f1877b0e65 0x13ac3624f118f0a 0x90c19c82ed0cea) (w 0x1a9c375833b0482 0x21e478881830f6e 0x1ff43f7848d0132 0x1f0c2738eda8d8b))))) (q (q (q (q (w 0xbb41d3881910f2 0x1ca419c852713c6 0x3c0c246869d0dc6 0x60c3b78d711096) (w 0x7f43e886c51dca 0x3b9c4198e771b9a 0x3bdc19d41fd9012 0x91433088b889cf)) (q (w 0x4ec37846c58116 0x2b141b783a3090a 0x6fc590436f943a 0x1bae33089748747) (w 0x21e63e886c50f21 0x2876774867b17f9 0x91c6b8c6610edd 0x39c61358e709b9b))) (q (q (w 0xb2c16482ab11a9 0x1aa45628d710d9a 0x39c45e348d58cc2 0x1f9473bc41d1ab6) (w 0x3b966e687d09db7 0x3bde0d3858d16cd 0x192c46a86930edd 0x3b6c3e880950cc2)) (q (w 0x3b2c32580851dca 0x2b1246ac66112ea 0x4d43e14edb8cc2 0x23547658edb1e07) (w 0x3a8246ac87903fa 0x23543308ecb1d2a 0x356c0d348d59032 0xec0ed80c69e23)))) (q (q (q (w 0xc4418a81a700ea 0x29164bb8b21148a 0x1cc4393843d06dd 0x37344148853109e) (w 0x2543258e770cc2 0x147c0428a450122 0xdbe18c86eb0fa2 0xdbc64886611d49)) (q (w 0x147c0fe887911aa 0x28cc38f8a688dd7 0x3b5c11f841d1ab6 0x19843258ac51ae2) (w 0xdbc3758ee50a3e 0xdbe46a887903fa 0x41c05181c71901 0x358c53446eb8062))) (q (q (w 0x28ce0968eda8e3f 0x41c16b83151af1 0x6844908d72948b 0x320624687269243) (w 0x76c036830305a1 0x27c06480c707aa 0x69c01d800900ea 0xc444bb8a451242)) (q (w 0x192c43243d59466 0x21e446a836f07aa 0x11c406f486583fa 0x2a7c06fc1290246) (w 0x153a490c031020e 0x2c8471583131b1e 0x307a522c317053a 0x12344408ec707d6))))))) (q (q (q (q (q (q (w 0x1f446338661105a 0x2914725803b0cc2 0x2484004809f062e 0x219428f83d512ee) (w 0x235443c81fd06de 0xf560a988b686df 0x317a1b7c36f1031 0x21e63e888658cc2)) (q (w 0x6406f436f86de 0x37e0838a9f05ae 0x57245bc1e31771 0x39c246ac003000a) (w 0x1c342054921883a 0x3aac77086e88817 0x332374c6610fa2 0x1f459a84111d0e))) (q (q (w 0x10446f983c28e1b 0x3e40b6834b199a 0x4a4092803d01fe 0x2354480807d0e1a) (w 0x8641e1416d9242 0x120c59a852709aa 0x1a7407c8729024a 0xf6c1ec817d02ba)) (q (w 0x1f40b68085013e 0x2354480812d0cc2 0x104404f81e082db 0x3e40b58b3502ba) (w 0x356c01d81230252 0x2404325816d034e 0x135443e416b91aa 0xf467f862c82db)))) (q (q (q (w 0x36521eccd03166a 0x1f4475586e90282 0x84406643db8cc2 0xb7a374cb6300fa) (w 0x5dc26a876f1496 0x1f433086e901f2 0x1ba60b6817685bf 0x104437480ff0695)) (q (w 0x198416f83eb082e 0x8642ec42df80fa 0xb7c135c41d04d6 0x2d8c0f042df8c96) (w 0xf6c16f832a83c3 0x1ba63e8836f03fa 0x2b1439381410ffd 0x16a2386c6611d8e))) (q (q (w 0x8fc0bb85d900fe 0x192c595876f09aa 0x1c3420e80fd0cc2 0x1ba415e862d0906) (w 0x7f428f83db05be 0x310a1edc36f0fa2 0x90c04a80910272 0x25d4562876d0482)) (q (w 0x1fbc3ed88211542 0x19843e88a3307b6 0x147c0b543db86de 0x5ae3308ee3064a) (w 0x16a63188ef70c59 0x1fc0f046e9966a 0x1fc0bb46e98dd2 0x4ac2538b350a1e))))) (q (q (q (q (w 0x1ba407c81a70076 0xd2c59a8b608a1f 0x143a374c4170822 0xc9432586e91e22) (w 0x1984771816b064e 0x31ac6e6881a82d7 0x3bc41928327034e 0x1f440fe83db02d6)) (q (w 0xd2a0b5c36f0cc2 0x162431843db9672 0x1ba674281768a1f 0x5aa1ecc3d90655) (w 0x1984778416b90f2 0x1fc59a812a8e1b 0x3e40d381770076 0x2486022812a9203))) (q (q (w 0x2282522c211165d 0x3a7c3c248a181d2 0x292e33087d11dea 0xcaa16fc2df0fa1) (w 0x307e08282d3056a 0x2a6c53482b5034d 0xef460f81e11ab6 0xf64208807f0dd2)) (q (w 0x192c5198a4b05be 0x20640b5836f03fa 0x2cd45d285a883c3 0x1acc0ef8ce485bf) (w 0x2e6c53343d98c62 0x120c76a8ce5037e 0x235409681a707b2 0x22840ae8061199a)))) (q (q (q (w 0xf640d345a98a3e 0xa9c0ef811e8dd3 0x5dc08c82d305ae 0x69c52a800900f6) (w 0x48a03dc5110dd2 0x4140d382d703ba 0xc942d4807b01f2 0x198419382df068a)) (q (w 0x2334480807a8a23 0x1c3419281a714aa 0x1484281832705be 0x1f440fe81e10a22) (w 0xb5a03dc16b06de 0x21e403d416b83ba 0x3a3c1b788d300f7 0x3bb20f0c6610fa2))) (q (q (w 0x198477e85118cc2 0x147c33088ce8b53 0x28722d4c7d10b52 0x1fc43db82450116) (w 0x3bca374c6610f0a 0x19843e886e90d8a 0x306c28846c58a3e 0x1446330851f0d8a)) (q (w 0x330c5a581cd19c9 0x6940d085a315f6 0xaf419446c58c96 0xb7c27f85a10c8e) (w 0x8fc12387f90d8a 0x1fbc04c86a71dd2 0x148478387d10cc2 0x78406f85a90a22)))))) (q (q (q (q (q (w 0x19843e881fd00f6 0x3c2c3b7407b86de 0x5045f8867b02fa 0x1fc464087fc81bf) (w 0x3c3c6fd41e18ffe 0x19847218bf083fb 0x147c3f887fd091a 0xb7c06f8eca85bf)) (q (w 0xdbc03d86610fa2 0x37e432881880f7 0x397a03dc7d100f6 0x192c4a142df8cc2) (w 0x1ee03d883286df 0x1446138858b1b7d 0x3b122d4c6551e19 0x19ec0c046c58cbe))) (q (q (w 0x361c31646e99132 0x21963258c308e1b 0x21e640c83f7108d 0x207a450ce930f91) (w 0x1f02466c7db05ca 0x7743ad48cf86aa 0x1d6e26d882683bb 0x85c0bb48d3909a)) (q (w 0x39942f748d58656 0x1e406349018bda 0x38724a1c11d166a 0x5143384a1d8c12) (w 0x5ae0b58128828b 0x20220a1c1430289 0x1bd43dc407b80f6 0x1bd6304862a828b)))) (q (q (q (w 0x321a519c43709a1 0x10ec3784a4b8352 0x2e6e2d08a9a9697 0x3bc260dc4af0a41) (w 0xa341654c1f831e 0x310e329884c9863 0x2062635c13302f9 0x6145724c819cfa)) (q (w 0x321e76e872295cb 0x211c648c0ef1095 0x19643298ccd909a 0x1ec753865d19ff) (w 0x3c243fb4d039066 0x363e04c8c6a9ae3 0x36563fb88190f86 0x36526dfc6591095))) (q (q (w 0x36526e6c6a91122 0x9243c84df39476 0xaf42f74dfb908e 0x21cc6ca4e43856a) (w 0x1974329885290e7 0x68c0d282789c97 0x39c60c78a6c9cbf 0x1fe273bc0990fdd)) (q (w 0x9243c44c27984e 0x19f47354e859036 0x3172735c6a914a2 0x13b465d4e878492) (w 0x1e14099877e9d1f 0x3a9663182491d27 0x2862753c18f0681 0xaf431684831886))))) (q (q (q (q (w 0x24ce4be89330662 0x340c28f807b030a 0x3b166b888269d57 0x14a43998ec79122) (w 0x17641f5884d0ca6 0x6144be8eab0432 0x1ec3e8864b0682 0x2dc47538d030a3e)) (q (w 0x24ca755c83300f6 0x340c28f8b7117da 0x1ec75582730422 0x10cc41449339066) (w 0x2fb47774eab8f8a 0x20cc28f8b711c96 0x24ce681807b1266 0x147c776869512e9))) (q (q (w 0x3b2e32e88468d2b 0x3b563f88a3d0f79 0x24ce03d8bf91265 0x229276dcaf30681) (w 0x226433d8ed51dc2 0xc8c76ac51f1dda 0x23cc35b4edd9a12 0x392421b843d109e)) (q (w 0x219c34f86d9125e 0x1fe44148ed70f8a 0x147c0778edd0cba 0x340c03d89330646) (w 0x34246df8ed48d6f 0x340c03d89330646 0x3aec3c546b78d6e 0x220444c84070cf6)))) (q (q (q (w 0x123445748f38a3e 0x3aac44c88f30cf6 0xc3c35b48af8a3e 0xcc235bc83300f6) (w 0x23ce1a08185016e 0x6840d1864b04de 0x214c56588289c93 0x2b2c3cc4eab9c96)) (q (w 0x3b5620388809d77 0x3aac76a8ebb0f15 0x18ac31885f50906 0x147c0c2834103c6) (w 0x18c2755ce4b1a12 0x2dc1a081e31bb2 0x25f4725864b0d2a 0x342428f8e491d56))) (q (q (w 0x1a564338828816f 0x1e5c75d8e6b1935 0x3b526eccdf90f32 0x3764416878b091a) (w 0x226433d81e10d2a 0x22ba0f0ce4b061a 0x392405b81e11c96 0x34243e88d030a3e)) (q (w 0x2de35b807b1266 0x25d20f0c64b11e5 0x78413788350ca2 0x2dc41d878d0116) (w 0x68c0d08d090d6e 0x1ee03d87d11266 0xb5a05bcedf1dd5 0x3bec3f841e18236)))))))))) (q (q (q (q (q (q (w 0x1e9476f879e8d2b 0x22be2478ea08d6f 0x6fc2c2811f19c9 0x20b452387c891e7) (w 0x1ef475187f09267 0xc8c18786b7115e 0x148c10e807b0a3e 0x333630c8ccc8d6f)) (q (w 0x28ea35bc6b71011 0x206451dcacf07ee 0x87403d8cd1108e 0x381c6724d038a46) (w 0x17642ed864103be 0x9bc18e830f0c96 0x37641f58df29bb3 0x9bc1a0819906de))) (q (q (w 0x1ec66885211a06 0x69c1878523043a 0x2b121b7c321063a 0xd5441f4d0398c2) (w 0x26451d89591bb3 0xf6447984831a06 0x3bc187831d16e2 0x5043fe436f86de)) (q (w 0xc8c1b743d9905a 0x1fda1b7c6b71012 0x22c3c246b7861e 0x37ce2918cd09a07) (w 0x20826fccc6102f5 0x317c703c7bb09da 0x35c644d8d709c93 0x39ae42984ed0f89)))) (q (q (q (w 0x32f234ac97d0d29 0x323c28f8ecd1146 0x360a65ec52b0a4e 0x123c3d94ea1873a) (w 0x1c0718b4c9d57 0x424697834908ca 0x18ac2c184ab0a42 0xb4c5348a9f0c5a)) (q (w 0x149a5a6c2b5057a 0x1eb275dccd91c0e 0x3aac247879b1d1e 0x1ec62f8eba9d1f) (w 0x1a5276ec523043a 0x21cc76e46958a46 0x1ec5a681a7063e 0x149a5a6c523043a))) (q (q (w 0x3b866f98edd9c92 0x21cc291821d00f6 0x21fc77048738636 0xc7c291821d00f6) (w 0x21ce5a68873034e 0x2caa34ac51f0d29 0x2cae28f852312fa 0x2cac5a6ccd11431)) (q (w 0x1ec18d82bd12fa 0x21cc28f8523043a 0x3b866a885d89657 0x69c18f80b70d29) (w 0x286205bcb2b10e6 0x148c0d3831f12fa 0x147c59580b719a2 0x148c10e807b10e6))))) (q (q (q (q (w 0x192c35640b797f2 0x21ce0c483408d2b 0xfac3564b2b84da 0x1ab6325852b197a) (w 0x22445958c5b02fd 0x2dc59586ad0e66 0x13445838cd88d5b 0x1e2c7438828960f)) (q (w 0x25ec3838b071026 0x323c291821d00f6 0x5c40b48cd5129e 0x77c2c4834105a2) (w 0x18b4318857303c6 0x316c18686ad0906 0x148c60d80b71656 0x10dc3a484d08d5b))) (q (q (w 0x5fc350871308fa 0x162c0b4818918b6 0x9bc2ed83410b02 0x14ac1f580b70c96) (w 0x1ab46f9852709aa 0x32f4291821d00f6 0x1ab46f980b71656 0x21fc291821d00f6)) (q (w 0x1e2c1fc8b8489a3 0x37cc2688813105a 0x1ab4291821d00f6 0xc346b880b71656) (w 0x209a268c0b71656 0x134428f858b9ae2 0x134605b830d1656 0x76c0f18b211771)))) (q (q (q (w 0x1a5473546ad8346 0x149c29583f707d6 0x2b3c70346959d76 0x1ec43f8694929f) (w 0x148c05b84d1043a 0x16246e08e8e8d2b 0x1ec34a8cf519b2 0x148c05b84d1043a)) (q (w 0x1a5609a87ba816f 0x2862017c02f0225 0x87403d87a5091e 0x2b2a089c52312fa) (w 0x120c755862d0bea 0x2b2e4b287ca90ff 0x25f4089887f1431 0x87403d80b70a3e))) (q (q (w 0x3b7205bc52309a2 0x1ec05b8df309a2 0x2862089c523043a 0x22444a780b71be6) (w 0x1ec26881130e66 0x2d32089c523043a 0x2dc089851f12fa 0x148c10e807b09a2)) (q (w 0x44e4aa8ce4816f 0x2de1b780b71011 0x219a1b7cbfd0f71 0x422268c4db1412) (w 0x29a416882d3038e 0x25409c8e1090ff 0x2b0a4a7c4010122 0x2b0e3ba8ac50e26)))))) (q (q (q (w 0x1dd44ba8713113d 0x2c1e26a8ac2913f 0x28625a6c18913e9 0xfac44f4b07960e) (w 0x13444094c1b9102 0x2c1c3ad44d18fde 0x316c64786228eb7 0x181451188ca8c47)) (q (w 0x1acc1c0893c997b 0x16342554d71823e 0x370608f86b317ba 0x22bc50c875b105d) (w 0x123c19a80b7160e 0x38462478b068eb7 0x1d5a743c35512b1 0x10041d3886b08be))) (q (q (w 0x28643ba8575110a 0x22c5214757970a 0x3842747c82f0f32 0x306a75dc335016e) (w 0x744f54c1b8b5a 0x3a1e04c8e869dbb 0x317c24784d11d51 0x1fc44a7882889a3)) (w 0x28644ba8881105e 0x3aec24788af158a 0x2dc75d84d11836 0x268c48f066a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(13,62871485144761566481203340),(23,5679728347962234942316563449118726),(31,954875282531164297),(40,100957481194278136622710854),(43,128451098641342737766514699),(46,6494024117452704669832),(49,1071953480082833547),(61,123160269013145),(64,544755278406032920444406988938),(77,23575750664013640577925126),(87,113261375783055),(88,12215058583),(91,8228072085981523083311),(94,941344690694856838),(107,34456525915544701768908806),(109,65289816489413132611166344),(111,113256207753263),(119,139104932995265),(133,8781663602815117344928),(134,8929066404873044705419),(137,133053390708902),(143,139104933011688),(161,1824007880823758854),(162,864759302471499804),(163,1071953479478657070),(164,8966117539901095518355),(172,119857236893723),(173,1013426478418354376),(177,703177749083817277195007696902),(181,7969817691493806317718),(182,121504625598544),(186,14832279698),(207,222104838832168),(228,589329584920792334981152489639),(238,126455515504777),(240,977381735594729625),(247,1918668573440794230794),(253,102266461077675),(254,122416357371930907249410129),(263,72846562218811482409656486),(275,11142297321521979711530),(309,1085498365972947089),(317,1080969475564880016),(318,136903694622889),(325,17833685210871661313736710),(328,1004416526021509136),(330,100617462005907),(342,35365286342613526883942406),(347,1139531116141191322),(367,66526963572791),(373,1441222253865246745),(406,138551351525532),(407,138555109933185),(417,222656742391880),(428,30830486416546749686562822),(438,891425031574052344718489354278),(439,10552402387058333057038),(443,128108541304966),(465,1094501715594895529),(490,120409073868934),(492,1117012566838542363),(493,1121528812863652044),(496,936862535504150670),(497,1085495067505451184),(513,8781582520977380917383),(514,309519165997517736970058792977),(516,29017319088589939268976656),(517,33853022367048455967801360),(518,8781686130709798445261),(532,132505379938449),(534,927798154596925465),(536,1080987069898670224),(537,8590680093),(545,599235522606783978857153962031),(550,102262299353139),(570,66196252509633430609363084),(572,73752592536779443454320793),(587,309521583996843517607345029160),(588,71938724056882700748931207),(616,623980117333641088933854306329),(627,1441231054186225711),(629,1837521980522823709),(631,29017651170518961222123548),(632,37480131907821365445066780),(645,9187491980683265704093),(647,136905372663977),(648,1085481323140030609),(649,1135030266232520860),(650,1661898637754171472),(651,76170628670473784838586524),(677,1666466567536140370),(685,8892402621749917253808),(700,7626495532557135621407211329585192),(701,213858971246598),(703,1135039612752502985),(709,981886983012876335),(717,37783101318056363772248104),(719,4132561606655254822952),(724,562999985562935343),(735,4280162589088898326542),(754,66525956612110),(779,9298276039463032750258),(781,1020120928945452853645913292880),(785,72543149884024840413446191),(795,576529479565672540),(804,3473536),(817,213856219643910),(818,71939572769257272575639686),(819,216055242899462),(820,216057524879400),(821,27202970889757340920266758),(822,213308745809960),(823,220457719136328),(824,222652312666118),(825,224851335921670),(826,224853617901608),(827,3449143),(828,4612194982365254656048),(829,3514655),(830,3547451),(831,4543722796107627651951149640810587),(833,70372703944730),(834,1117027411990945979),(835,3481873),(838,3350805),(839,3449113),(840,3514649),(841,130845172359183),(842,927827291252834331),(843,3416349),(845,3547421),(846,3383583),(850,1121531011886751904),(851,3514382),(852,3539072),(853,36270136028414079079350296),(854,9298280512273448837289),(855,220455571390504),(856,3318091),(857,139104933011672),(859,16980123706),(860,164382626119752),(862,2482190),(864,3547439),(865,19193782289),(866,7583834159),(867,265742617940377626),(868,1292603468309823568),(869,9298276030114096889970),(870,3547447),(874,3350841),(875,3383611),(876,3416379),(877,3039547),(878,3959832602),(879,11806492734451232464944),(880,136355885244595),(882,842267148361449518),(883,576514084523597841),(884,8590147598),(885,8523328107792261324935),(886,3547457),(887,15906513073),(888,3099395317538511470598),(889,1085491219147604103),(890,136905507012789),(891,9298276039463033012434),(892,224306009833544),(893,2343067),(894,826971150172988688578250342470),(895,67103057766501668680491147),(897,3383631),(898,2810191),(899,3481935),(900,3514703),(902,76171514087164425658622131),(903,9187550532425552830630),(904,3383639),(905,3449175),(907,3514711),(909,38690238436167345779466269),(910,2842911),(911,8486344547653704319144),(912,3514715),(914,62871706699349633019265160),(915,68725987041368),(918,4464634540575601393744),(919,1099011914909311159),(920,68725987041360),(924,3449191),(925,3481959),(927,1085498367919333575),(928,222659225526348),(930,9187451394953929654320),(931,139103053766856),(932,623996742093050392255105949896),(933,133605831188693),(934,15200693644016407478328),(935,3416435),(936,3449203),(937,1544798451580682290),(939,316950131222090942203143397464),(941,76169447903163196956336153),(943,13872496542763753201752),(944,8892402621749313249456),(946,9298248997517256466510),(947,116011027513491),(949,3121280),(950,8590467128),(951,8590467120),(952,14967070798),(953,2580608),(954,3440768),(955,8781686127410525364429),(956,8590655558),(957,1950129011758063633),(974,1116992773347090489),(998,8855301942176215605295),(1002,1121528814004240556),(1069,12322934004627232383050),(1070,14832836817),(1071,8781650092016033931406),(1072,2629919),(1073,9150621011627119288416),(1074,8523413698178970861711),(1075,19193880635),(1076,1008926173768187931),(1077,3449209),(1078,36574175471422335386845231),(1079,1008908577555570715),(1080,1035947773545725979),(1081,106114684526737),(1082,2891790),(1083,3383424),(1084,131955220553809),(1085,576527280542253112),(1086,70375254491216),(1087,6752310067380154990738),(1088,70375254458448),(1089,8855473062466563088465),(1090,544999334170386520),(1091,74962256325246109491986630),(1092,119311240405195),(1093,71939277598836844201033870),(1094,576522881690370096),(1095,116562259992721),(1096,3547423),(1097,25841342136334),(1098,11806492730053185962031),(1099,8855419025868775497821),(1100,3506304),(1101,2351232),(1102,152283568488454),(1103,8781650092566124691544),(1104,9150404801458388541468),(1105,1585329197751664657),(1106,157236270161934),(1107,1094477525801844870),(1108,71939388301816535211712654),(1109,11437526296992653131814),(1110,20334198798),(1111,70375254482969),(1112,8154325639884241059904),(1113,1013430877135569050),(1114,3357681261970483920902),(1115,9298280542509817274537),(1116,70373106647054),(1117,14314966166514163875880),(1118,563013731606003741),(1119,1121530463808848073),(1120,3514721),(1121,2892097),(1122,37782510941179012280868881),(1123,132504104542368),(1124,8892344075504450085024),(1125,139101174333608),(1126,9150512902143969075257),(1127,1035913681504362524),(1128,2580767),(1129,138553095626845),(1130,5111711971772808855189187672096916),(1131,9298028310144358809756),(1132,8855306445777454497936),(1133,1013431426891784399),(1134,1139534415280070816),(1135,1139534414675706009),(1136,139103322218696),(1137,1080959577744744497),(1138,3481903),(1139,1914056233065955342),(1140,1139534414675976345),(1141,1076474123818426502),(1142,8302034753246746378393),(1143,3383607),(1144,102816619585650),(1145,76473745609607783443234985),(1146,2810167),(1147,76472860111866094232944800),(1148,2810143),(1149,5906153498),(1150,3088727),(1151,157783677132850),(1152,9003105606937009897652),(1153,2482304),(1154,576487143736918030),(1155,9335052420824927125704),(1156,1117015865104736310),(1157,2892119),(1158,3416445),(1159,130853494702126),(1160,9150593972441799458873),(1161,8781654582419776725127),(1162,869293696008708268),(1163,106114953126063),(1164,213310893555784),(1165,1121529912374952103),(1166,106115422847144),(1167,8191340772507981660298),(1168,534850549461091679044518412422),(1169,14899863727),(1170,986402131471908998),(1171,1139547611231699122),(1172,842273747645841542),(1173,15503990991),(1174,136343804387383),(1175,3416411),(1176,9335174030110500831448),(1177,74961444299155064864120920),(1178,9298262516566905512115),(1179,136352327802993),(1180,2744607),(1181,1292577078822617102),(1182,1076488417939357864),(1183,824257699600760999),(1184,136355549806721),(1185,5050857310484955500883208381251723),(1186,136354475802753),(1187,1085494517078286505),(1188,139101174399144),(1189,1544791853705510950),(1190,136904298733721),(1192,589326561757607511420547948688),(1193,589327468599550683531280171168),(1194,12282405030),(1195,1076466426096001199),(1196,5906153486),(1197,12322888965331215573009),(1198,8302034751046783672473),(1199,1040437629077037231),(1200,990912328639307915),(1201,1040432130981970062),(1202,19193880605),(1203,1089997568291422291),(1204,11879317569),(1205,26391433494542),(1206,8892402627796627202221),(1207,74962293218737005958398120),(1208,8781519474430888452238),(1209,1035930179346415643),(1210,1048590),(1211,102816619372691),(1212,1085498366644265136),(1213,3481969),(1214,1135030266030686301),(1215,1080987070167130256),(1216,8523395675534191083655),(1217,589326562126542395645128458378),(1218,9298244511517264707756),(1219,626472622171621152804904214728),(1220,8781650092015765012561),(1221,842270998531358858),(1222,102266796662930),(1223,19646963250823611354791942),(1224,54407565543407564495143048),(1225,977373487780929670),(1226,105561236906039),(1227,136352327213111),(1228,71939277558301695017074823),(1229,13651153631026661253170),(1230,8781487944834846146698),(1231,9298167940976341516444),(1232,1116976274834137143),(1233,138550948733084),(1234,132505379938511),(1235,139104060407989),(1236,130853629173902),(1237,932341341543014539),(1238,9335169527061367455956),(1239,1414193508872806426),(1240,1071953479747092526),(1241,134706416476306),(1242,8892330556458223648903),(1243,133605831123122),(1244,1085497268072218825),(1245,8302034752697594929312),(1246,1085491220020134095),(1247,16645005533),(1248,1080943079768596527),(1249,1116998270905163831),(1250,1013431426891849928),(1251,74961702850853658038632600),(1252,8191291231262544814215),(1253,114912791191690),(1254,74962293218737005958660296),(1255,134704738697353),(1256,136904298930380),(1257,123709890977992),(1258,13872528070710124806169),(1259,9335151511562608091340),(1260,1139544862251253964),(1261,123709286916303),(1262,1085491219147604166),(1263,16040878255),(1264,138555110105300),(1265,1585320401054597185),(1266,1099011915781652655),(1267,8154442781860312916155),(1268,132506252378321),(1269,1094477526070509718),(1270,623989790068521253647527706780),(1271,9150598492535645274264),(1272,19194822703),(1273,1094477526070542490),(1274,12953428128),(1275,16175194339),(1276,1013431976714641568),(1277,139104060383445),(1278,1103503417626951836),(1279,1116994972370542650),(1280,119310837670039),(1281,436899747295928368),(1282,8966135555399117086874),(1283,819734300642893839),(1284,1292603468309823576),(1285,576514084792107034),(1286,999919527894032538),(1287,98416760938634),(1288,1094498968359362743),(1289,123709622419609),(1290,8302034753246612430993),(1291,563016481593032760),(1292,70375254491224),(1293,576511335945879578),(1294,1121529914053157045),(1295,27506161805062804009533446),(1296,1071983718934585510),(1297,139104597278893),(1298,8191345281055680217292),(1299,30790016974862),(1300,175930249584696),(1301,508950193568432145),(1302,9298244511517265076432),(1303,66526963794000),(1304,9187564047074940551344),(1305,990912328102002771),(1306,576514084523606086),(1307,7626978365444732941555844298317849),(1308,71937727887666724293689483),(1309,4722875442959758254127),(1310,19193618461),(1311,53331011780633),(1312,8781650092566124912779),(1313,63228026224654),(1314,9187564047073665482925),(1315,576514084724998173),(1316,8892402627248079167657),(1317,1071983720074371111),(1318,106114214789265),(1319,1035925232752582790),(1320,3408000),(1321,576529478290440221),(1322,100616656593031),(1323,16175128798),(1324,70372502724658),(1325,576527276448301081),(1326,8781650092566125297799),(1327,71939277603338244805198022),(1328,62870636635062723996123271),(1329,71939572769257822667489480),(1330,23689641998),(1331,569519823360496332880223518854),(1332,1035928531555958952),(1333,1067476821644869837),(1334,132504104468625),(1335,133605830877331),(1336,136904701575337),(1337,1121529913046130869),(1338,8781695141208057823432),(1339,8781690634858376126599),(1340,1121530463808970968),(1341,71939277558301698171396231),(1342,338961285294673337349385001958701272776908),(1343,1139547611231781084),(1344,1080992019110232231),(1345,14020647011082321240156),(1346,1121529911972389045),(1347,1558296054712582203),(1348,136905573965977),(1349,599230082477696399194557923467),(1350,1139544312226996437),(1351,70372704010266),(1352,74962256325246109491986503),(1353,1139544312227045589),(1354,9298244502719494168718),(1355,1013431976244936864),(1356,1139544861982859464),(1357,1121528814205984976),(1358,157235464585233),(1359,12282380423),(1360,8389140528),(1361,9187573055923462873301),(1362,3099408830539973672970),(1363,1040445326731919498),(1364,2842752),(1365,119861331779735),(1366,1099011914909565140),(1367,8892344075504718160017),(1368,1013431975707648145),(1369,70373106712624),(1370,186368428949510),(1371,1085473625149415592),(1372,1032515441575166157706788298778),(1373,12618861025944446558284),(1374,900811744359817350),(1375,1049465722005545138),(1376,100617260769449),(1377,999920078253195352),(1378,1048602),(1379,3959832605),(1380,238052857880632),(1381,1288168042363060315),(1382,50583642456090),(1383,19193782319),(1384,589328980125760083292140929163),(1385,4827783005190595541716491602321608),(1386,589328980125805119838438916296),(1387,91819019985034),(1388,1085473625149415596),(1389,1085473625149374624),(1390,3357685767219580559378),(1391,3357685767219580559387),(1392,8302025745497937526988),(1393,106114416181405),(1394,106113409425553),(1395,9335174029560409325768),(1396,999920078253801499),(1397,9335174027361386070216),(1398,75264524673637914204815560),(1399,1558314196654506013),(1400,14161469587),(1401,12081045672),(1402,76169411027718040785748122),(1403,132503232192657),(1404,9335169527061367455961),(1405,1085498367919333552),(1406,8302034753246746648721),(1407,1504253408134668358),(1408,1094475326778867880),(1409,106114953126033),(1410,139101174235281),(1411,999919522390220888),(1412,30829305680793252013359110),(1413,74962256325246109491724454),(1414,9334894772295564476554),(1415,102265051635847),(1416,576514084792041498),(1417,8929224051753676865738),(1418,8892344075504718610592),(1419,1540287703315791951),(1420,12618671958332241805382),(1421,4722929499350030319681),(1422,67103500542405933182173322),(1423,73148203431966120884158668),(1424,133603213631654),(1425,139100771745960),(1426,8191340768109532520602),(1427,1139544862318362829),(1428,16712106073),(1429,106114214764689),(1430,188024206442515),(1431,75264524673627467636146349),(1432,1121523315976560841),(1433,8781695141208057913550),(1434,136903761952921),(1435,136905372786904),(1436,136905372664009),(1437,9298280542512233480372),(1438,9335174029561080225960),(1439,846851936420352986765297573964),(1440,16443654365),(1441,7969754636150751019153),(1442,623997044361407791259610415304),(1443,16979919005),(1444,136905506881717),(1445,34759679815749979865169926),(1446,106114483200145),(1447,8191340771957957787802),(1448,1121529911972421813),(1449,76473745663681218024734920),(1450,76473745663681217957617864),(1451,8966153550553756844200),(1452,9335174031211019157681),(1453,71939572769262770536964298),(1454,73148203431966120884166861),(1455,1090001967211135142),(1456,139104932790485),(1457,113809252556943),(1458,9187564044322335940742),(1459,1139547611365736648),(1460,1121530462131069129),(1461,9335174027361318961352),(1462,71939277558301698439864459),(1463,1711436585998639196),(1464,16980123816),(1465,139101174177937),(1466,1842034374364004401),(1467,121510599155912),(1468,1071983718196101225),(1469,1121529913046376658),(1470,9298244511517264969931),(1471,9298280541962209190092),(1472,133606099624149),(1473,136354476007629),(1474,66526963761232),(1475,1094477525197996179),(1476,4868332964280543353680240044605467),(1477,76171514199768710396608681),(1478,8781695141206782566535),(1479,7969817682696907923591),(1480,9335169527061703000269),(1481,130306356682952),(1482,136905574113449),(1483,119861063278730),(1484,38690090848694061415014456),(1485,9335174030110903369933),(1486,188024206614616),(1487,1540294300586934342),(1488,589326562126587434390785720521),(1489,8892330562506611876041),(1490,139104932790453),(1491,9335174031760506552529),(1492,9335174021314206367904),(1493,1013428677307007121),(1494,1121520016837714127),(1495,549711876443407409131402969226),(1496,1080990369305968814),(1497,626472924403076050965243756749),(1498,1135044011537178840),(1499,1135041812513890484),(1500,1135044011537268916),(1501,37783396502006285545971752),(1502,12765561280206010277917),(1503,1020101282609612030761350266920),(1504,62478746394127924395127306217507848288),(1505,10589552564993631461468),(1506,8781474434036165386382),(1507,102815881298077),(1508,12550733981),(1509,224854087524358),(1510,1441220608355999797),(1511,14020966716625669070901),(1512,1747432393037717551),(1513,222657211752454),(1514,123709890822301),(1515,8302034751047790559389),(1516,1819489987075645487),(1517,102816485294234),(1518,133605831155925),(1519,8781442908838773792903),(1520,8892402596458196713614),(1521,71939277553795349765021835),(1522,119861331779730),(1523,69520872399639044158505094),(1524,999920078253801619),(1525,67103463590342399748104330),(1526,12953387165),(1527,8301967166263631487121),(1528,28723388481),(1529,128106460790951),(1530,1121529913046163637),(1531,589329281028905280860004360358),(1532,12953542824),(1533,1085498367919390893),(1534,157236269916174),(1535,1040448076048335047),(1536,71939277558301698171216007),(1537,9335052420824927109274),(1538,15975704609030874193934),(1539,9335169526511208620205),(1540,549711573695407633816995610763),(1541,1135012671227527324),(1542,1135012671227568284),(1543,98416425255046),(1544,8966135548799832473746),(1545,70428415436174596618125454),(1546,71937949280120804455039111),(1547,127005875363990),(1548,8892402627794479456427),(1550,67707557569739948162424879),(1551,7600927841617372512303),(1552,8781636581217151434894),(1553,931005871208085898440947269720),(1554,9187568547373012902034),(1555,8855274904080005603375),(1556,13651113095329869160503),(1557,4868367632043137990955483775762574),(1558,136905439813848),(1559,11437499272096421175334),(1560,1396179110363324454),(1561,1360182748199043086),(1562,133055739748498),(1563,16175055055),(1564,8486511180284925698087),(1565,9187564047074940698790),(1566,136904768692437),(1567,68010268703105896915665053),(1568,8302034751047723122845),(1569,16912490593),(1570,68010268685087100091564192),(1571,130306759286922),(1572,589326562126542396194884272266),(1573,75263934305763913543311520),(1574,121510666264714),(1575,1859699),(1576,126458401448070),(1577,15717511525130361974661126),(1578,9335174031210079281335),(1579,9187564047075276095689),(1580,1121528814205788361),(1581,113259361722383),(1582,111225898279992691517685777),(1583,8590581807),(1584,927843788289327131),(1585,1080966175620202523),(1586,12987084357369814777885),(1587,8928926763592547262511),(1588,7600923311624432263215),(1589,157234122432526),(1590,927847080649941007),(1591,6862729280156091236376),(1592,6862981525172779073674),(1593,55012618834602977764950150),(1594,8781442908837834277003),(1595,1080987064529297504),(1596,106115422912680),(1597,824256600088977543),(1598,1085464278964977830),(1599,102816283992218),(1600,1288142749233012783),(1601,8781690634858308878470),(1602,1035933472713662528),(1603,190771374563342),(1604,121510666330258),(1605,1071955679106105486),(1606,1089998668676251814),(1607,1080977169931051089),(1608,139104395731064),(1609,102815948431406),(1610,8892402627797768110256),(1611,102816418168989),(1612,138554706436213),(1613,9298248963432396005392),(1614,98967926169768),(1615,3357681263619953197062),(1616,106115422888111),(1617,1013431972687224921),(1618,1013432525933666450),(1619,8781690624410935222407),(1620,123709286916241),(1621,1071953480082710663),(1622,1004399485672153223),(1623,8781654582419776725158),(1624,1085466478122492072),(1625,132503232192687),(1626,1080992019110371495),(1627,1121530463741853863),(1628,76171514204273412018700455),(1629,1585329197751697487),(1630,9335174031209676677288),(1631,111225640025577860217970735),(1632,1085466478122467473),(1633,1121528814205984944),(1634,914332989407846546),(1635,53332488683585),(1636,8892344075504718643412),(1637,72846340934462485942665392),(1638,136902150684784),(1639,15503966415),(1640,136354475475033),(1641,106114617516192),(1642,134704335896755),(1643,1080981022584717456),(1644,927825092632322126),(1645,134702456807590),(1646,1089998116705656998),(1647,8302021236950171861131),(1648,15033630809),(1649,1089994265327452249),(1650,1089973376687440038),(1651,1013431976714764369),(1652,941344690761965702),(1653,8892344075503443116185),(1654,1085491219280551951),(1655,1071984816164249742),(1656,71939277603337694646222986),(1657,1049461873043996824),(1658,127558382452825),(1659,1022416083205062823),(1660,15503966383),(1661,76170591776981236353024093),(1662,918845935957803149),(1663,106111530041441),(1664,1013430323420307610),(1665,837748699420811279),(1666,9150404794861318774800),(1667,123159866613912),(1668,106114214731921),(1669,1441218407722131481),(1670,9298280541963953766569),(1671,106114617442461),(1672,16443080872),(1673,1540282205959028763),(1674,9298086833846011830353),(1675,7600761199081552486428),(1676,136905574064332),(1677,824256598545416326),(1678,284753412928999532792377327622),(1679,12282405014),(1680,599232499111751435999570624679),(1681,1135033563760001095),(1682,16175194158),(1683,74962293209700666021634215),(1684,12282093703),(1685,8781487945385206186150),(1686,9187577558970112794791),(1687,1121530462668038296),(1688,9187577558970112794774),(1689,13825269831),(1690,9003105614086855344295),(1691,11806492703664302792721),(1692,16712007861),(1693,8265069165717538734161),(1694,8191291231260732743815),(1695,133602945179814),(1696,9150675058121249792105),(1697,136347026006119),(1698,136354877808745),(1699,111230326025504734633918512),(1700,12618662940687089795160),(1701,981870491076845706),(1702,1049431082355728518),(1703,1013430877135913114),(1704,8892272009660383592600),(1705,1067447680156934282),(1706,62871780364736984255660168),(1707,71937949248595609076949127),(1708,623996742166589643080634540199),(1709,9187564047073329619089),(1710,8966153550553756868782),(1711,15101190319),(1712,614090803816416128957213434024),(1713,842273747646120104),(1714,1135041812513841332),(1715,8929151952371149840465),(1716,9150566931049000927325),(1717,224852074258438),(1718,8191345281055143190685),(1719,1837517581335461913),(1720,9335174031210951860392),(1721,6899906535768945041562),(1722,109413689245831),(1723,133603213631623),(1724,842273747176317063),(1725,1071983717189550255),(1726,1540297600732454937),(1727,9187564047073665196177),(1728,16711819465),(1729,7674777890850203615367),(1730,9187491977930661314694),(1731,9298262511619103187123),(1732,8781492450084345192587),(1733,8781474434036232470663),(1734,9335174025712856686772),(1735,1288072928097067037),(1736,16980074664),(1737,100617260589203),(1738,1288142755609149487),(1739,127005875388591),(1740,1040434330542112918),(1741,71939609680759267473563782),(1742,68727597850716),(1743,73448811159008440918695962),(1744,9298280542513910939817),(1745,123708011577497),(1746,1396179110363332663),(1747,1094498966815826101),(1748,1004423126850265222),(1749,70374851567630),(1750,8486430115490425069607),(1751,837755298705260571),(1752,9664061455),(1753,616566986126441793164238241960),(1754,10469466139),(1755,229258643857458),(1756,981870484633567246),(1757,9150620988537844391975),(1758,1085495069049110694),(1759,16644055137),(1760,76473745663672971955609752),(1761,508960090381475887),(1762,1504258905692782639),(1763,8781447412438468468878),(1764,1441222257086570543),(1765,1855553422804656175),(1766,927843788289736751),(1767,1441222253865263129),(1768,1008919572671488015),(1769,1292601818639646749),(1770,76171514199768712946778284),(1771,15828396409512551776344),(1772,1080990361922953287),(1773,1139547609419317416),(1774,30790016974874),(1775,15435685959),(1776,1504328724748296206),(1777,126447528566823),(1778,11142869348493644128270),(1779,136355549028417),(1780,1013431426757140633),(1781,576527277119430704),(1782,1099011913835569335),(1783,1076485117055426698),(1784,1504258905759932430),(1785,136349643186265),(1786,932338592696614958),(1787,8781442908838773768327),(1788,1288142755609149518),(1789,131951059410991),(1790,98967926202513),(1791,1837537373954220104),(1792,100616455266439),(1793,127005875183751),(1794,614090803816416128956676489358),(1795,9298086840441269624910),(1796,842273747176325286),(1797,8523395675534191108231),(1798,70373106638865),(1799,8781582520977380950155),(1800,999919522390220825),(1801,8781474434586323828871),(1802,8781582524825738797191),(1803,62870636581023926715531400),(1804,71939277607841844432085131),(1805,2176950012070290743302),(1806,136905574195431),(1807,136905574064281),(1808,8302034751044568981649),(1809,8302034720258042044561),(1810,623997044324446744170179715276),(1811,15973703887),(1812,111225898279992691517825041),(1813,1094498968896159890),(1814,170435509936178),(1815,1013430325634900122),(1816,16175055023),(1817,1089994819580321997),(1818,792729753094307879),(1819,32438411804686),(1820,65288709594695068021751942),(1821,6752323570481449058448),(1822,76473450493255291823153328),(1823,136904835883177),(1824,1139547611231707305),(1825,16309305525),(1826,8302034753247350784207),(1827,9335174030111306162393),(1828,76169927396911923466051631),(1829,138554572284001),(1830,1013430877135978650),(1831,1918682085339187970058),(1832,9187564039927511089312),(1833,1013431976714248337),(1834,9335174027911947329752),(1835,70374045990929),(1836,1121520017106231513),(1837,13209463093723271061542),(1838,2176963526717933445159),(1839,1080963428250927248),(1840,75264524615086169770238112),(1841,222654258888719),(1842,950361788171845811),(1843,9335065933273479315616),(1844,1292559484488859662),(1845,9298239962829606887517),(1846,8781582520427289559175),(1847,8966153548354129592488),(1848,132504104411281),(1849,76171514204273412018692263),(1850,824242854582894726),(1851,927843781712404495),(1852,68727060570159),(1853,8302034753246813847705),(1854,1288079526509109295),(1855,8929061901823508865193),(1856,9187491980684071370912),(1857,1139534415615631505),(1858,8855364976073895190575),(1859,56630755057711),(1860,616566985941803192001534238888),(1861,9298248970029465772060),(1862,136903694819497),(1863,76170370064724299151507503),(1864,136905372786861),(1865,837755302261776400),(1866,16643792985),(1867,1135029709966098510),(1868,70375254384713),(1869,157791126216754),(1870,238052857880624),(1871,8590319633),(1872,539804728908916651923290013831),(1873,8590417949),(1874,72542412068313880431288347),(1875,106114684493969),(1877,1134990677303369817),(1878,188022394150931),(1879,8781492448434943303822),(1880,869297544702091432),(1881,70374851321870),(1882,70376865144924),(1883,702640709861343247),(1884,1288115264998989852),(1885,66195809891342506265010201),(1886,134705812177063),(1887,106114953125934),(1888,10470031451),(1889,1121531013698519208),(1890,1288149352678817839),(1891,1950178497902280751),(1892,139104933027954),(1893,16107184225),(1894,9298140877039728304144),(1895,134702188167317),(1896,9335174031210079535316),(1897,29058351118),(1898,576522881220673553),(1899,1080983767806246939),(1900,1269888),(1901,106114953052320),(1902,8965959893569615552647),(1903,8590680123),(1904,596759038729615907618875998360),(1907,15033442369),(1911,119859250954368),(1912,113259362385967),(1916,139099765014685),(1919,113261375783040),(1920,8929264565456209346729),(1921,10469728283),(1922,85770497384462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573744,get4 s2573744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef24a7c961175d 0x2b143f881330646 0x13462688ebb115e 0x1346268830f0eb5) (w 0x32a3adc3f71101 0x21cc4d14961842e 0x36c40bf487384da 0x1ffc0a0882e975f)) (q (w 0x3aa65a681a69837 0x35660d18d5905a1 0x39aa75dc29d05a5 0x3b8e703852b07ee) (w 0x3b963fe8ac70f91 0x1f02771cee30a4d 0x3c02745ce8b0ebe 0xc2c38f4ee98346))) (q (q (w 0xc242b08bb88e3f 0x3bae75882d10c9a 0x16441a383811675 0x2cee53482931772) (w 0x220c3c98c9b0ebd 0x87438f48838f2e 0x3bce0d18da09ddb 0x39261868e491431)) (q (w 0x204a3a6c8770e99 0x5ec04c8e770282 0x2aac2f64ef582fe 0x2092555c6050d66) (w 0x32da77bc7c1148e 0x15d43a64efb8c0a 0x3c0615c82a69dfb 0x7345348005054d)))) (q (q (q (w 0x18b43078ce503be 0x24942674f078c62 0x2f2c6b587b69e13 0x1004442845f0df2) (w 0x25449988971dee 0xe9c56289750646 0x25d244bc8811432 0x3bcc38f4933810a)) (q (w 0x3c2e26887aa9def 0x4cc0458a651145 0x29963fb87c30f22 0x1ccc786c8911479) (w 0x1f0c787c4ed0a4e 0x3c463fb884d17da 0x9bc1368ccf0c45 0x1eac19881850682))) (q (q (w 0x134478881a30342 0x1e42268c335016e 0x2b1c3e246239ce2 0x2b1c3bf4f118ff2) (w 0x1edc09a87f09e27 0x387415e8bb89e2b 0x333c6e64f178afa 0x2fb419a80b71e33)) (q (w 0x3c6e268848314e2 0x134678d8e9509a1 0x339278dcee917d9 0x9242e34f1d9972) (w 0x73278fc575080e 0x15d44464f21804e 0x29a46908ce49e47 0x1e4478f88469a43))))) (q (q (q (q (w 0x226433d8bae9e4b 0x39be10e8e6e975f 0x2b967858ae5175d 0x3c9e3fa8ac70f81) (w 0x256c0be8c3718c1 0xcd405b87910116 0x256e44c87090cf6 0x33541a28519129d)) (q (w 0x18c431685910c0e 0x120c532494f853e 0x3c447778c1f129e 0x2dc291895b11b2) (w 0xa047938f0b066a 0x1344572821d14d2 0x25bc2d68dcc929f 0xa5c0d382690432))) (q (q (w 0x2b9410e8a69129e 0x3c4c3c2495b89a2 0x1d0c4ad8f111e3e 0x3c9c4a78ee510ee) (w 0x2b9410e8a690502 0x253e57289a309a2 0x63c1a082111cdd 0x2b94785894f1346)) (q (w 0x3c9441e494f89a2 0x29a415a8d2092b7 0x253c268821d1346 0x253e19184d195ca) (w 0x2d6477d81e10681 0x1d1c65e41e18d66 0x160c2ae849f155a 0x1acc30281e10b0a)))) (q (q (q (w 0x3c2c648884b023e 0x134419a80b70c9a 0x316c78287f683c3 0x3c2c4a78e710b5a) (w 0x157619a80b70c9a 0x299244bcb07112d 0x253c246884716e6 0x15740f084d11e16)) (q (w 0x28f443387bc83c3 0x2b96633882694cb 0xcd405b894f1e31 0x2dce4a78dcc960f) (w 0x1f2415b8b351e0d 0x19ec5628a3d025a 0x307e10e8ae51132 0x129c59a874716b9))) (q (q (w 0x307c3fe8f07093e 0xcd405b8b7315ca 0x3c2c0f08b07129e 0x225a0f0c21d09a2) (w 0x186419a80b7091a 0x78458384d10aba 0x13460df8bf883c3 0x3c5c425455d9642)) (q (w 0x39ac50c48978aba 0x21dc3948ee2929f 0x2dc77581e095cb 0x2b942418a71066a) (w 0x2dc66781e1061a 0x157444b884b066a 0x18c46ac455d83c2 0xb4c0ef83410236)))))) (q (q (q (q (q (w 0xa745908b571aba 0x784785855d043a 0x1da431d8798912f 0x110c43e8877080e) (w 0x26cc49a8cfb099a 0x63c08d862d0bea 0xd0416882d7060a 0x2cec0d186ad1972)) (q (w 0x148c10e8ef712ee 0x7841868335016e 0x157478588971096 0xc2c35681a68887) (w 0x159430b455d8612 0xa74590864d0612 0x333c2468ae48acb 0x784221830d14ae))) (q (q (w 0x782356c335016e 0x392244bc6ad1dda 0x110c0f08c37091a 0x1d0c4ad8335016e) (w 0x342422186ad10ee 0x8a2221cf0b112e 0x101c7354229915a 0x1d7450c88811106)) (q (w 0x1ab630c848d10ee 0x1f042fb848d1179 0x110a441c8451082 0x345a0f0c1e1061e) (w 0x1eb2221cd1509da 0x101c3e24897891e 0x123c3cf48ad8efe 0x220452988ac917b)))) (q (q (q (w 0x1e6476a8852915b 0x123c3cd48ad915a 0x25de0ed8ce492b7 0x112583c48f0f49) (w 0x11a0b5c12902d6 0x31e06380cd06fe 0x354a1bfc1e51a99 0x5405e421b8436)) (q (w 0x1f3610e87cc817b 0x38a2524c5ab1491 0x147457e4b3b8cbe 0x2d762da8e6c95fb) (w 0x244a5b9c5ad1ab5 0x197c44a49138c96 0x307e2d98d7a912b 0x32ba633c5891d11))) (q (q (w 0x3bc7794c918c96 0x2fbe0c18bee995f 0x1db265ec1831c45 0x16b47704d158cc2) (w 0x2e2e0778b8a9a2f 0x275a5e1c6531785 0x16ac6d949d78c16 0x23ce0d188f29a9b)) (q (w 0x250a6a9c65b1bd5 0x19454549438236 0x205c3b2875e9ab3 0xd2458e47659036) (w 0x2c7648f845108ce 0x2b6a6adc34d070d 0x29340d34adb8642 0x2a3c09b87c29af7))))) (q (q (q (q (w 0x37ae0f088329b67 0x17fc2fe82f50809 0x187c31285c30b8e 0x10162b985dc85eb) (w 0x254048844106b1 0x15dc0bf847d08fe 0x3344442861f159e 0x224443b875d1072)) (q (w 0x17f63ba87130d52 0x1e922ffce9f0f2d 0x12543d546258e36 0x37ac0ca8bae8e37) (w 0x1e5c24a877c9c47 0x1fd41aa87ee9c53 0x27bc21789c69c93 0x36746518a169cd7))) (q (q (w 0x328e77488d8942f 0x12544ff86250f35 0x2aa45de46258bee 0x20b46b487fd087a) (w 0x2262554c7c910b2 0x20ba6b4ccd11bae 0x25943e34acb9596 0xc246bd8bae9cdb)) (q (w 0x36726bdce230616 0x20e441b883b12fa 0x3a260458bfc9ce3 0x3a7e3ca882b0f8e) (w 0x3b563ff8867105d 0x3b863fd88671055 0x150c241875f108d 0x3b8e6ce85f709aa)))) (q (q (q (w 0x874651883d1daa 0x226433d88770eba 0x35a46bd85ff1dc2 0x226433d8e2303c2) (w 0x20a42bb859a8bff 0x150c2568455173a 0x187c26a863903b2 0x189450b8d9d0bee)) (q (w 0xcc428b8acb0552 0x1c4c43b87690eba 0x2fb444c867b0eea 0x99e13383408a2f) (w 0x2fb455445178a2e 0x2fb473645178a2e 0x17fc52685171056 0x35ec71188990cf6))) (q (q (w 0x15e228bc1e11ad2 0x2a3c0d3828903a6 0x50418d863909be 0x39c43f985f71b3a) (w 0x20dc41d88351046 0x21dc3b4875d1072 0x20f4771884c8aef 0x1d7410e8ca31096)) (q (w 0xd04108857710ee 0x17fe0f08d7b1c46 0x13542a18a151425 0x13545de46259b3a) (w 0x18943ff87cb1ca6 0x13547294625887a 0x2fb4312882f1b3a 0x2aa2312ca51125e))))))) (q (q (q (q (q (q (w 0x17fc5268625197a 0x388c1a082110aee 0x21240f08d7b0a2e 0x15144448b128a2f) (w 0x128c24e89c50aef 0x17dc2fe45ff92ba 0x78441c883b106a 0x13e437d88b28bfb)) (q (w 0xd041088e5f0662 0x226433d8517043a 0x18967118d7b0bfa 0x2bf40d3831b1b29) (w 0x226433d8d9d09aa 0x28f43e548b38422 0x22cc3ff81a70636 0xd0444c867b0422))) (q (q (w 0x18945268d7b0bfa 0x2d3457145fd9c46 0x17f43fe8a3d0f92 0x19ec7118625149a) (w 0x35022fecd7b1132 0x15141f5861b1e36 0x125451e87c709f2 0x1ebc42a87fb109e)) (q (w 0x388c0f085fd106e 0x226433d88770a2e 0x17fc13c45fd9af6 0x151a13cc3410422) (w 0x13cc27a8ca91426 0x8746f582791ca6 0x9e671185fd0a2e 0xd0413c8273175d)))) (q (q (q (w 0x19ec51e42799c46 0x17f624e8b148a2f 0x68c45b45ff8a86 0x1f1e5f683308c4b) (w 0xefc08580b30191 0x1c68c8ca9142a 0x2534315837f10fe 0x71c2b1862d0936)) (q (w 0x2554534862b0ac2 0x23643e382b5057a 0x1574108821d1bd6 0x9e471183410c4a) (w 0xaf4633862a8167 0x15f4690410b856a 0x1894059810b1772 0x87413c83410aba))) (q (q (w 0xd5441240b39c46 0x158623f8b9d04f3 0xc3c18e89770681 0x2cc5b880b31c46) (w 0x151c5d089c68167 0x1fee1fd8df08f8f 0x35723e3c9ef0f8d 0x125417a45658aca)) (q (w 0x21343d587430eba 0x8fc41e857510ee 0x388c52687911096 0x21dc5df884c85eb) (w 0x39ac1b389f909aa 0x212c0e982f5199e 0x7844198e23149a 0x284c21b8cde85eb))))) (q (q (q (q (w 0x504004847d104e 0x19ec0c0812d0fee 0x1dd444c808b0e26 0xbd44ae8a550906) (w 0xa7c3c88833108e 0x78452681db05a2 0x87405985651c46 0x255469a864c8303)) (q (w 0x39bc0d38297057a 0x2cc108818105eb 0x2ca0c0ce230682 0x388c1a0821105ea) (w 0x6060c08e23118e 0x27e427b89bf1559 0x23744f78bdd0696 0x8742a785b711d2))) (q (q (w 0x159635b818085eb 0x23da35bcdb3104d 0x1bbc66b8a990bd6 0x13dc2a2854313f2) (w 0xbd466785650d6e 0x20cc1918a4d0c9a 0xd040ed82d10502 0x78471181810166)) (q (w 0x2ce0c0831d1292 0x2ca17ac4f70a89 0x388c0c0831d15b6 0x60612d87d08167) (w 0x20646f888831085 0x323c29487290e06 0x20ec33f88228acb 0x35644be85651072)))) (q (q (q (w 0x34a4084818f015a 0xc142da8235010a 0x193414d830d0606 0x6dc67282d105ae) (w 0x2cc0c081a30fa2 0x8d469481088acb 0xb4416b830301ca 0x63419887d1036e)) (q (w 0x6840d185651b46 0x1f420c0c0b30302 0x6042b2c64d0b66 0x1ab441941818166) (w 0x70c2d98b0a8cff 0x1bbe24687f28d6f 0x2212381c4950f51 0x21fe38d883d1932))) (q (q (w 0x21fc441cc6302f5 0x1f2243fc8990cf6 0x22de3fe88b39d46 0x21242fb8a3d0ffd) (w 0x20d2474ce8b110a 0x1d7466888e9129e 0x21dc41e88990cf6 0x23a40c7867e91d3)) (q (w 0x33e44258bf917da 0x19fe0c080b30fa2 0x1ff243fcbf910fd 0x21fc3e48bf91d46) (w 0x23a660f87d090ff 0x19fc0c6819310fe 0x6060598181067e 0x19fe0598e310fa1)))))) (q (q (q (q (q (w 0x6dc69541818302 0x2344ac494f834e 0x25763cc88211a46 0x1f444bbcca10681) (w 0x1fca50bc0b30302 0x1ab444c87bf0a2e 0xd04130895f1096 0xd0412a825b15c6)) (q (w 0x60405987d1142e 0x257c12d887e8a2f 0x96c5f680b30fa2 0x2dda356c0b30fa2) (w 0x15142a38b5b0946 0x186c62e83eb0eca 0x21dc64d87430eba 0x2b1230dc575110a))) (q (q (w 0x186e30d876598c6 0x21fe2a38ce90255 0x120c30d89731589 0x38ec4ab810710fe) (w 0x96c11f83310576 0x145c5f6825504c2 0x285c3e8895f04b6 0x186e0c086ad0166)) (q (w 0x31bc0d3831b1165 0x95435681110c36 0x145c291833504b6 0x145e0598a170fa2) (w 0xd0230dc5510d6d 0xd0228bc1810a2e 0x1ade3e886ad84c6 0x60605981810a2e)))) (q (q (q (w 0x1f444ef83090c2d 0x193228bc64d053a 0x3afc14b82d10462 0x8c605981810fa2) (w 0x1fd443fca3d0f81 0x255e52987b69167 0x227a50bc7ff0fe6 0x220457283eb0b6a)) (q (w 0x20ca44fcea30f7e 0x227c50b48ad915a 0x228c5618ecc913f 0x20cc43b87291432) (w 0x334444f818902e2 0x1c9c7088828913f 0x227c42987ad106a 0x28f43e1489f99a2))) (q (q (w 0x6343fb88990cf6 0x2cc28b87d1113e 0x123441941818302 0x20ea44fc1930a2f) (w 0x227c4564a17891a 0x212c0c98185031e 0x8c41a041818302 0x24fa0c0c67f0302)) (q (w 0x8c616982d70526 0x24cc11a489f8616 0x2a6618d87c2915b 0x39fa554c4071d99) (w 0x234417f4ac38346 0x2b6e09982fe9597 0x1fda572cdeb0fa1 0x96c60f4b4d85fe))))) (q (q (q (q (w 0x1edc74487849743 0x3c0c4134bbd8fe2 0x2fb61878180977f 0x29a2633c1951065) (w 0x2cc3e84ac19582 0xc8456188ca8167 0x31be5f680b30302 0x3266428848d1069)) (q (w 0x22141aa85f51631 0x22de45b88b31bf2 0x20cc1aa83f71469 0x2c66423883d1032) (w 0x212a377c6ef0ff9 0x22da58ccb190a2e 0x1d9444c867b0e2e 0x16d458c818d0a9e))) (q (q (w 0x2fb40598c6f0c9a 0x2fb638d884a916f 0x16d458c8193116e 0x69a45bc0b30c9a) (w 0x2cc58cc32119a6 0x6060c088b7063a 0xbfa45bc4dd1059 0x28e2637c7ef18c2)) (q (w 0x6a44ce4a39922e 0x60633f81809937 0x2ce0c08cf90165 0xb4460f8293122d) (w 0x6dc03141818386 0x8e410680c68cff 0x836179886c818f 0xa742a78da70c2d)))) (q (q (q (w 0x32862a78e2a8c2f 0x2dd43b74ca382a6 0x202266fc45f0df2 0x5345924ce98d8a) (w 0x38ac32184ce964b 0xc1c2a7806b0e5e 0x204a68cc007053a 0x171a6a0c7ef1dbe)) (q (w 0xbb466f45158a2a 0xff42008efd110a 0x10062468b851432 0x20f2442c5b507d1) (w 0x100605988090802 0x48a66fc5030999 0x211a4c9c1251326 0x17ca200c84b0802))) (q (q (w 0x185a6acc29f0896 0xd5440e46179a32 0x1c5c5ce88489abb 0x209c30b848d1132) (w 0x2db60358b6c8c2f 0x1a5662f86951589 0x2c34291897d1d69 0x2862586c0090536)) (q (w 0x2c3418c848d11a6 0x185e2008e310c2e 0x2102586c5ad07d1 0x35765ce847f1aba) (w 0x320269bc2f11a6d 0x10043fb864d0b5a 0x185c3e888990cf6 0x261e4c3834a8c2f)))))))) (q (q (q (q (q (q (q (w 0x185e2008e310c2d 0x2233fc25f0cfd 0xecc4e64c8194de 0x35a652f83df068a) (w 0x35ee1a4840f130d 0x97c6cac1b7046d 0x185c4134da78b5e 0x1a9e04c86a68c2f)) (q (w 0x2a826d9c6451c79 0x10dc23e4e11847e 0x38ee26a84cd1c47 0x1c5c30b8e3d9432) (w 0x200230bc48d1132 0x1c5c23e4c85990a 0xf7a735c8991cbf 0x1843324e6d934a))) (q (q (w 0x3a46c9466580d2 0x185e76c86169b27 0x3ae07480eb0be5 0x2d2a737c6171095) (w 0x107470c4b4b8882 0xe444e84e198b5a 0x2a42da899c9cff 0x7e41834e898382)) (q (w 0x3ad61d484089d17 0x2a2e00381531515 0x2c4a673c48319cd 0x10ba766c3490766) (w 0x54c2674ed99b02 0x29042674ee1872a 0x2fa40044ee3872e 0xbcc44a4ee59dc6)))) (q (q (q (w 0x1b6e36d89ae912b 0x2a2a473c24911cd 0x12fc1f04eeb872e 0x3bce4e9853e9ddb) (w 0x3bde1a484471449 0x22aa782c4950f45 0x15cc1f14f079bc6 0x3c4e10980829e17)) (q (w 0x30ca78bc0c9019e 0x15f45994c338352 0x36f40ed8d0c9667 0x2f9a6decd4d0afa) (w 0x274c77b4be783f2 0x3c6e72e82c89e33 0x214a78fc9c30fb1 0x2142792c6570c9e))) (q (q (w 0x1e2a793c64f0ca2 0x3b7c794c975011a 0x50425b4f2b9a82 0x3cbe04687989e5b) (w 0x3cb6433871d1e59 0x1c8e25b8ec70e45 0x240e0d789030459 0x3b1e1fc86c91539)) (q (w 0x1f423b0c3b70ec1 0x6342854f318132 0x9f613e83409e67 0x216279ac651108d) (w 0x193c4254f259e4a 0x204c1fb88289e6f 0x3cee0c28d0e9e73 0x151a79ecf2d1025))))) (q (q (q (q (w 0x6442a34f3f884e 0x196c4254f41884e 0x202a7a2c8091e87 0x8ea49bc9371bce) (w 0xbb43364de784ca 0x1974330880a9e8f 0xbec0a087229e93 0x195c4234723904e)) (q (w 0x10dc3914f4b9096 0x3d3632c88328e47 0x3cfa7a7c2690bb9 0x50417f4f3f832a) (w 0x69c5ca854e9ea3 0x3d5657787c29ea7 0x2bba7abca51125e 0x3c9c7924c87990e))) (q (q (w 0x3d664b287c89e4b 0x20247adc6551099 0x1edc6e98bbc9ebb 0x1eea5dec7f10ffe) (w 0x6bc3c14dd395de 0x194c4104f5f8f1e 0xec0954f61902a 0x16cc0dd870e9ec7)) (q (w 0x392c63b883a8e1f 0x392e046878498ef 0x69a7b2c099079d 0x34443164f678746) (w 0x18c40f180629ed3 0x3dae3258f69036e 0x215a6c5c01d1b15 0x1974329884f01de)))) (q (q (q (w 0x3dbe5d989d09edb 0x64c2528bb50a85 0x332c72385dc976b 0x38742a74ccb93d2) (w 0x2a9a7b8c5ed1c8f 0x2ccc2b384191dc6 0x2a9e28d85ab0afa 0x16b420c8e7f16b5)) (q (w 0x146c3264b338a36 0x3dce7238aad1dc7 0x3dd63f586550fb1 0xad40d3830b0545) (w 0x211432a88068547 0x252e4a5847a9eef 0x252c69186551909 0xa8c7ba8f77035e))) (q (q (w 0x120c31585730b12 0xf4463742a39666 0x1c6438a867d0e0e 0x34cc41e471588f6) (w 0xf0c1c487151297 0x6340d38c5b042e 0x2c542c485c9142a 0x3d7431589e913a2)) (q (w 0x1f44151872f052e 0x2a9c5998f730b5e 0x2ab414080ed0a36 0x3dc421b8e470bde) (w 0xa8e2508b530906 0x35d22e4c2630fa1 0x2b644044715804e 0x12845a989850c12)))))) (q (q (q (q (q (w 0x3d6c2d582a30c4e 0x27444b684a116a6 0xa8c31385ab13d2 0x1e1c04789588e5f) (w 0x9c43e88c851002 0x25b60d3825f04de 0x19540d3827112b9 0x14745ad495d92da)) (q (w 0x2df42ea85a512ba 0x120c4f489d1192a 0x3aec537810892bb 0x74602181e703a2) (w 0xb2a4b6cc5b12b1 0x31bc6bb87db1b5a 0x16947a74a6f9bbe 0x1b6433b8a6e954f))) (q (q (w 0x25b40bf869f0d42 0x69c13789a303a2 0x2a9c62d854f0502 0x1a84389847c83a3) (w 0x38ac267812d02fa 0x17741d983310ece 0x10dc55385af0c96 0x18240e885f315b2)) (q (w 0x16b462d85af0a9e 0x192c50a818d154e 0x25620e8c5af0fa2 0x7447ae47678132) (w 0x192c4f489d1162a 0x1294241872f12ba 0x189c30484a116a6 0x9a459741d18546)))) (q (q (q (w 0x1cbe7618aac8547 0x2d4a4aec5370681 0x3b1245fc605117e 0x1cba537c6bf0cf6) (w 0x16242be854f148a 0x14fc325851b0c62 0x12020e8c1d113d2 0x25c06b4a459bbe)) (q (w 0x51e0d48146954f 0x744303849b0c59 0x181c31641d19092 0x2d4e2a7872e95b3) (w 0x2ce25adc8f90901 0x31be28488e113a2 0x2e0264aca270fc1 0xd2c0e888491546))) (q (q (w 0x143c0d382690ec2 0x31bc7ae8b491672 0x17ca3b0c84903a2 0x1fdc6dc82810e46) (w 0x27b40ca830b18b6 0x1f444e9872f063e 0x16b44fb85af0e96 0x143c59c87610c96)) (q (w 0x7446378f5d09aa 0x182476d47239092 0x1cbe4fb88c7155a 0xef41378a9b16a5) (w 0x1cbc151834b0ab6 0x126c4248c6f1eba 0x1c8c29c853b0942 0x1c8c25089c503a2))))) (q (q (q (q (w 0x2ce44e941d183a2 0xd2453e42a39cb2 0x146c2d68cc90a7e 0x1f8c4d78e488a73) (w 0x72c058802907aa 0x28340968a0f14d2 0x1b64389847d086e 0x32bc0bf869f0d42)) (q (w 0x2bc62d89590bbe 0x28542bb8049031a 0x2c4c1b08b1f072a 0x14e4241849b0942) (w 0x32bc5da87d10546 0x177c2d685ab0b5e 0x3b8c28d80ef03a2 0x2be49c817e8093))) (q (q (w 0x37c20e5c01f039d 0xae469040af815e 0xa8e59b862d14d2 0xee429cc9d10c61) (w 0x15de2be8cc30bb6 0x8e41058bf91aad 0x34342bb81cf003e 0x2fe40ff41cf81de)) (q (w 0x73c03182370416 0x18b20e7c0ef1a1a 0x10f46e945778a6a 0x14fa391c8211026) (w 0x32bc63c472f985a 0x138c79647618bbe 0x120476987189273 0x10f45de814113db)))) (q (q (q (w 0x24e2507c82701de 0x20943fa87c112ce 0x177c5078d2306aa 0x3cf249ccc5b01de) (w 0x204c3f784e3087a 0x3bc49c88210f76 0xa9c68d47618ec2 0x26a469480ad000e)) (q (w 0x98c0d3830b039e 0x64c0c687610fa2 0x177c6578049032a 0xaf42bb8e30839f) (w 0x11cc4de81ce8ec3 0x18b42d787610c2a 0x7442ef8b370546 0x73e0c680ef1346))) (q (q (w 0x155c1318f0b1025 0x295c4128a690ac2 0x14f429a847d0bc6 0xb440d481cf0906) (w 0x26bc14087dd1346 0x1b64389873915b6 0x1ef451e869f0d42 0x6340e8815901de)) (q (w 0x219c6d741cf8092 0x152c2b342a382f6 0x1204241834d14f2 0x1a843a78713173a) (w 0x16ac2be82a30d3e 0x152e0e8843d031a 0x348c1aa8aef0f81 0x12d23b0c43d0e46))))))) (q (q (q (q (q (q (w 0x26f44ee84d50712 0x1204241834d0ec2 0x1a844978713173a 0x10f42a582a30d3e) (w 0x6340e8804901de 0x1240e787f08a97 0x32bc48e40498a96 0xf0a2a5c30b039f)) (q (w 0x177c2a5439f873e 0x126024876183a2 0x20a43e2843d190d 0x3cd442649398ca2) (w 0x2be04680ae9347 0x213c40e88411ace 0x22c0bf47958f2a 0x23412988b89083))) (q (q (w 0xcf4461852a93bb 0x283e20f8b9a9187 0x23a253cc23f11d1 0x29e2474c23f0492) (w 0x18b253cc33b1b92 0x941b14a7d99b6 0x29c438784a1182e 0x2b6e187855c9547)) (q (w 0x218619d886102f9 0x1f40cd4b538266 0xeac2e2407d8196 0xff439487430a52) (w 0x2e0630881a68b8b 0x35ca5cdc5af17c1 0x39a40bf4bb5829e 0x4225f0c08b177b)))) (q (q (q (w 0x1bc2616c003000e 0x1bc222cc45901b2 0x28c206ac46101aa 0x168c5fd44618b56) (w 0x1f603e80ce8de3 0x8aa518c6310165 0x1c63a4bfb9cba 0x5dc09080d098eb)) (q (w 0xe0c023412180fe 0x321e393882a808f 0x152266dc01108b1 0x359e0c88d339426) (w 0x200a6bac3dd0475 0x38c1834dad973a 0xa6c1698daf8536 0x22164c188849b73))) (q (q (w 0x24a20a8c15117d5 0x2fae16b82d30382 0x35f42fb88fd13a9 0xccc0b884ce91fb) (w 0xa742a78d191c56 0x35f605b88049a33 0x302c60681a118e5 0x286e21e8a1a9817)) (q (w 0x1c4c1658a4b0901 0x2022525c64b0cee 0x16243154c739dce 0x377e0998ddc9ba7) (w 0x23d423f4e47851a 0x50409a81449c93 0x396621e84ba828b 0x2024734c65f108d))))) (q (q (q (q (w 0x1b6e36d8c289d87 0x1754769c5330c61 0x12ea771c64b0b12 0x27445d24ee78e3a) (w 0x16843208dd3034e 0x31cc4048f430432 0x3c2e4d381a69ba7 0x376e785852d1bb5)) (q (w 0x14bc20f842515d5 0x192c7718ddb0de2 0x374c63988091e86 0x3d74404865f108e) (w 0x96460c8b9a884b 0x23449d86c295d7 0x32c02f821a9277 0x197c402421b87ca))) (q (q (w 0x3d7260ccf49106a 0x1bc413a4dd396c2 0x1cfc4dc8d689bb7 0x16b420c842511c2) (w 0x251449b89bd09ee 0x3d744de86451eba 0x31ca4dcc937128a 0x197c4064d698832)) (q (w 0x10f44584ee3909e 0x197c21e88289e17 0x3d247ae86351e16 0x16842c38ad49e17) (w 0x16b42ec846107c6 0x31642c38e5487c7 0x395629f8c7295ab 0x10942e786330c7e)))) (q (q (q (w 0xec472a45cf9eba 0x2a6c5318ad1073a 0x35a41f185cf18b2 0x26e47ae84250b5a) (w 0x3b9c4b245cf9d86 0x2b543a34633826a 0x2c4c1c883da8c7f 0x3d74212863f117e)) (q (w 0x13dc722463f9ba6 0x10946e9863f1832 0x173e4dc85cf1eba 0x29045b680a700d9) (w 0x128460c463f872e 0x12847a248bf926e 0x31ca4dccc730b9e 0xd2c54dcf450936))) (q (q (w 0x2b461c889b90b9e 0x276c2a28169032d 0x129427b849b1a9e 0x173c21289371832) (w 0x11420b4cad11eba 0x241c5f4846516aa 0x26e42e784250e8e 0x2b560b48ad11eba)) (q (w 0x106427b86f31dc9 0x5a42d68ad5128a 0x5a67ae842515a2 0x126c5318a0f0695) (w 0x3d1463985ad0832 0x10947ae85cf1372 0x16b47614ad19d86 0x17542c48dda95ab)))))) (q (q (q (q (q (w 0x109420785a107c6 0x2b4a5aac1691eba 0x251449b8d7b0832 0x5a44dc8f5d084a) (w 0x65a4a2cad515a2 0x2d5412c825f1df2 0x2b54252816907c6 0x27442128f5d1752)) (q (w 0x197c42389450b9e 0x173c24d815b1012 0x5a663989451372 0x1ee21f1ca9b0b9d) (w 0x20a22e7c7c50cbe 0x56a4a2c8030cbe 0x56e1f18c731372 0x5a60b4892b18e5))) (q (q (w 0x4b409a82b71289 0x290c77143e39eba 0xecc042894514fe 0xd341ef888b0722) (w 0x283c2e783e311f6 0x120c7ae849b13a2 0x5a42a2818b0a7e 0x26e67a284250b62)) (q (w 0x3b8a568c5ad1edd 0x3d744a28ed1087a 0x2b4c73f84c895a7 0x1a84389847d086e) (w 0x173c1f1817b0a9e 0x128424d8ad10696 0x120c0c589b91e8a 0x5a4212853f0a8a)))) (q (q (q (w 0xf9a1f1cc731eba 0x16b42ec873f017e 0x23845d188c90c8a 0x31cc27b8169084a) (w 0x2fe7ae815b07c6 0x12dc78586b31dc5 0x3d740bd869f125e 0x4d44a2893709aa)) (q (w 0xd2c2e78945117e 0x1414284850d017e 0x3d741f18c7309ee 0x27447a240bf82b6) (w 0x31cc20f815b98e6 0xf8e3ce8f1e82d3 0xcda2e7c4f7163d 0xc640cb433785c6))) (q (q (w 0x25b43e8473f9eba 0x14240b48bb30b5e 0x31cc7a2815b1eba 0xd5466080bf0906) (w 0x189c6658211134e 0x142454d8f45164e 0x3d740ad85a118e6 0x22fc05f8818917f)) (q (w 0xa341718c94917f 0x23c67287f50fc2 0x9c40ed878f0e7e 0x205c0d388070f52) (w 0x1f446658211117e 0x2ea44d385af0c4e 0x14242d08bb3164e 0x3d74212815b141e))))) (q (q (q (q (w 0x212454d8169017e 0x2fe6398f45094a 0x2fc2ef81d11e89 0x2fe4048e6918e6) (w 0x1c1c23e8c9f0799 0x1a8c1ab834f0e26 0x2340bf893b0d42 0x5a61a48ae682b7)) (q (w 0x2324733473f868e 0x22fe12586748fc3 0x176a464c08d0f21 0x24c47a249378b0e) (w 0x3d7405f8ec318e6 0x1f5431840bf884a 0x10965d285ad0de2 0x1202468c8d10601))) (q (q (w 0x2d844d24931887a 0xa8c3f84945884a 0xc62442a394ca 0x269e247888092db) (w 0x20624dcc9451031 0x6dc6484a0f8a3a 0x29d41b985669537 0x2b460ca83408acf)) (q (w 0x11f2466c8cd1001 0x33bc2b44ad3892a 0x2b563258b0b10ca 0x2ae2585c6511041) (w 0x9b45684ab989c6 0x2d5638b8480964f 0x1ba25b6c51b104d 0xad42f84bb38132)))) (q (q (q (w 0x6545824c19857a 0x6dc03180ac9893 0x2bbc54c4c5992e2 0x2a6621e8a51125e) (w 0x654577c6c30efd 0x5e41e4848098e7 0x69a64ac4bb1923 0x306254cc8491532)) (q (w 0x27d2660cf57086e 0x18c2665c5210326 0x374e16b8d699402 0x17fe6758bd50bfd) (w 0x376e01b81070245 0x176a72ac4db0a4d 0xd8a733c5810b56 0x16c471340218042))) (q (q (w 0x3b0e03d84aa9cd3 0x8da771cbdd15b1 0x2ffa0e5c2390396 0x223c1f283e70722) (w 0x13ee27d873e97ff 0x14a2152c0ed0549 0x128c7a0473f880e 0x3be672988e11dcb)) (q (w 0x82785c1c516b9 0x399c11d856b06e6 0xdce2d785810376 0x22622b5c1870bfd) (w 0x2edc59b45ff8e12 0x10a42ee4f1f9c3a 0x8ec51080209e6b 0x3cf60d38cf7128e))))))))) (q (q (q (q (q (q (q (q (w 0x3d0605f83231e49 0x2b827a1c76b0c79 0x112c56b4f4588ca 0x2b5e5a784d31442) (w 0x2ac2f88473111d 0x2b5c260800901d2 0x147c2d883df07d2 0x288452b84348157)) (q (w 0x2ac051801f11b6 0x147c1ef83b707d2 0x37ec11540ab8b62 0x28840d486bd01d3) (w 0x1845a787d1082a 0x2141ef80ab013e 0x2ae28f85b107d2 0xf7e242848b0df1))) (q (q (w 0x1056371875d146d 0xfbe1fa83ef0df1 0x2e72239cb9d0fb9 0x1306247852b1216) (w 0x1af632984ed10f9 0x242e19a80bf0edd 0x3d1a510c3550ef1 0xcec19c824b049e)) (q (w 0xf9c1ba8b76849f 0x16d440d4a3787ca 0x1e4c045808d0fa6 0x129400d4ad7832a) (w 0x23841a58f25077e 0xc8467e401b86ea 0xe0c7928f410192 0xf841d88b7713a2)))) (q (q (q (w 0x1f4c04587930036 0x151c2a280850b6a 0x192c05f8ad7152e 0xdd613083408037) (w 0x23404c87930fa6 0x2fc56b801b1036 0x14342858f248037 0x9f40d347d38a8a)) (q (w 0x27d405f4b77857a 0x132466284cc9e83 0x3a3674681a6998b 0x29427a3c0bf1589) (w 0x28dc5d54a51817e 0x14742da841b014a 0x3d2628e841b0a8a 0x1fb2271c4e30f85))) (q (q (w 0x31127a7c7fd05ca 0x311620d851d0946 0x14746228c4d0a81 0x284c5d54c458836) (w 0x31166228393189b 0x311662283911899 0x2eac7298ee51389 0x6a448249c58a3a)) (q (w 0x1dbc448836e989b 0x1dbc40180bf0d52 0x2fbc4e2823f017e 0xc4628436f810a) (w 0xf9406483e10b62 0x284c1df836f138b 0x106c28e8bab1ca6 0x1b046f2436f988a))))) (q (q (q (q (w 0x3c9405987d10d52 0x21449584a50a3a 0x2eac50983bf138a 0x31141b78afd04e6) (w 0x106c28e823f1e92 0x5043fc427391be 0x168c4b7436f9052 0x15741a043bf8342)) (q (w 0x1b061bd84348abb 0x180246fc3810b21 0x1da47a1863908be 0xdec065445f90ee) (w 0x22ea4b7c34b007e 0xa2c5628a590af6 0x215245dc335017e 0x1944327884f03a2))) (q (q (w 0x34402c8082938b 0xebc3924bef819e 0x311601c81268e4b 0x8a26f2c18713f1) (w 0x61c2a242298116 0x41c73a4f498a1a 0x3d5e045896a9ceb 0x134a5adcb5b02fd)) (q (w 0x32a4cfc4cf133e 0x156a1bfc37f1826 0x197c4ee455b90ba 0x3d6e70f810893bb) (w 0x3d7600e81930211 0x3d747b7cc7712e9 0x32bc13e830f010a 0xa4c63c829b053a)))) (q (q (q (w 0x2edc7ad8f6e98f3 0x32bc0428293061e 0xa6c00e8c791d62 0x2fc4994c79853a) (w 0x1c327aecc791d63 0x2ee42c883470702 0x31f2386c293053a 0x31f61498da71962)) (q (w 0x1c7a658cd851d85 0x1d4c23e471f995e 0x24a41818d8a8ea7 0xc647894caf8c96) (w 0xc640cd4da78192 0x315a6d3c26d1b4e 0x192c187827b0c82 0xd1469481e71b4e))) (q (q (w 0x369e1c0862b1b02 0x85610a8c5704f5 0xe045dc8da71645 0x32bc00b82cd053a) (w 0x315e1498929020e 0x18c46c3858d1645 0xd1c62b8da78c5a 0x317c3e84c578526)) (q (w 0x27446d34f6f817e 0xa4c1a2834718ae 0x283c1878f6e98af 0x3dbe1fd80ae9b4f) (w 0x3dc63c585bf0efd 0x20f47b88f6f108d 0x1f4462d87950bea 0x283c0c681950aee)))))) (q (q (q (q (q (w 0x146c28e854b0aba 0x3dc605f8c5e8f2b 0x1e547b9c7d11032 0x14746d385510ae2) (w 0x94166829d0502 0x1e56657864b1252 0x20ec7558d230ecd 0x33847434767878a)) (q (w 0x1e5465787d1107a 0x1dc46d3c929020e 0x12c46e488288ee3 0x361c7a385e7084a) (w 0xd24255862d0bea 0x2dc1f583e1073a 0x352450c888103c2 0x315c0128d290502))) (q (q (w 0x1c4c3ca8521020e 0x1aa437687750ea2 0x225a212c29d1252 0x120c05b89b90d8a) (w 0x1e5421288331d56 0x1dc46d38929020e 0x152c1878c76816f 0x1dc614e8795017e)) (q (w 0xa743b880b71091 0x338c28f8c86816f 0x2c1a4dcc81d106e 0xf841f5887d09b6) (w 0x361c1a48833073a 0x1dc421284830c5a 0x18d40128d290a42 0x1e546d380b71372)))) (q (q (q (w 0x109614e8929020e 0x2443898ead0cd5 0x2b1466c8a530eea 0x147c40a8f6112ea) (w 0x2dc31a8425095e 0x41c3ca800b05f6 0x11f205bc9291b4e 0x2b1438980911a3a)) (q (w 0x194c529877512ea 0x10963d28823091e 0x2de65780b70fa1 0x2052335c9351a5d) (w 0x2d7c05b477198be 0x94166829d0c96 0x119431640b79252 0x2b123cacd6508a2))) (q (q (w 0x1e54266812d18ee 0x19ac14e829b0526 0x26e605b8929020e 0x4b44dc854b1e8d) (w 0xa743358795099a 0x24a408382930536 0x10b43d5466b816e 0x295c58e812d107a)) (q (w 0x1df2216c64d0b5a 0x190c69749b9891e 0x1144562812d099a 0x10b418780bf09f6) (w 0x41c14d829d0cd6 0x38f2216c929016e 0x20ca335c7750e26 0x19cc1ef442d885a))))) (q (q (q (q (w 0x2c1e09d8e5514a7 0x2c1a212c4251055 0x1cc472a889707fa 0x22644608ac5084a) (w 0x109605f89750122 0x215c4178eab1739 0x2fc3ba8713084a 0x20644c183e8884b)) (q (w 0x13043d049839ee2 0x171c123880d1006 0x14ac67a88970ae6 0x51440144c1817e) (w 0x1f3419d8f47160f 0x24f431a81e30196 0xed42558631168a 0xf841ce83450692))) (q (q (w 0x20642d684c107d6 0x25ec35486ed1ee2 0x2fc44c88c10c92 0xbec18b84248983) (w 0x69c083800b053a 0x295c64685850526 0x41c4c180170982 0x34a401280b7085a)) (q (w 0x20cc14e82cd1252 0x13061818234884b 0x33d42b985c7047e 0x206441983f70eb6) (w 0x16d4423864912f6 0x10943e8864d0b5e 0x41c69482cd017e 0x1302212c0b71252)))) (q (q (q (w 0x21a450d44c1922e 0x7844be88371046 0xa741878c77061a 0xa742a5842d0fa2) (w 0x24a469484250982 0x1e2a212c293059a 0x1c4c0458e9f173a 0x1aa43ba89751122)) (q (w 0x6c49c442d8fa2 0x215a00dc9c50ca2 0x1f44216801b1d1e 0x6e0ca84830a7a) (w 0x16fa216c6511d81 0x10b442787c515ae 0x22c2df442d904e 0x215c41787990f96))) (q (q (w 0x6c31685f5085a 0x19340ca830d0fa2 0x6c4e984cc8037 0x2ee43ca83050b1a) (w 0xc2c1878341034e 0x34a4260854b0502 0x2dc212829b0526 0x2b6c14e82cd1252)) (q (w 0x2ac40c58e808037 0x1dbc404442d97aa 0x91c404454b817e 0x213e1aa89308b7f) (w 0x247c41e8857904e 0x4b46af85b31032 0x2024123817b0fa2 0x1dd444887131092))))))) (q (q (q (q (q (q (w 0x24c605f854b0d52 0x211a49cc3b519f9 0x1e5400d80b71262 0xa4c212829d0536) (w 0x2d82498c0b70c9a 0xe724c1c9db175a 0x20324e2c4f70a12 0x8fc3b7880d9b5a)) (q (w 0xc5c31381a703ce 0xecc3ba86470e26 0x14fc24189d11cfe 0x16dc4c183e1138a) (w 0x36346464983817e 0x2b143b78b06938b 0xc1411a891f047e 0x2fc1a484510606))) (q (q (w 0x36043974a1b8c6a 0x286c4e88b610696 0x19344e289831abe 0xa4c14d829d1262) (w 0x9400b8d29059a 0x24a400d8425016e 0x16bc2d68f72884b 0x2dc212801b0c9a)) (q (w 0x2de0d08d908037 0x36c4212c0bf12e9 0x1772138c0ef04e2 0x273c02185a10846) (w 0x10e0f38383023a 0x10c12f82710fa1 0x69c2c4850f0c56 0xc1668293016e)))) (q (q (q (w 0x7e463e40438036 0x4762d58c3a816f 0x2862138cb350211 0xc543ca877119f6) (w 0x1c7c3e880bf060a 0x2edc7ad84831e3e 0x19342d68589034e 0x161c13883491962)) (q (w 0x6c00182cd016e 0xa740218bb90536 0x52c6b944238526 0x3dc434a88128297) (w 0x1a5605f89bd15c2 0x19343cac5ad1031 0x4247b8807b1263 0x1c7c3e886950fa2))) (q (q (w 0x24d46c383490296 0xa6c211862d1aca 0x16240d381f70006 0xa4c0218f1f1772) (w 0xb3400d80b7053a 0x2fc5df8ac48087 0x7de510878e816f 0x108e510896708f9)) (q (w 0x1a564198ecb03c1 0x1c7e1878c7703c1 0x20d249ac0bf1131 0x34bc0b44897912e) (w 0x20ca0b4c6271d86 0x20024b3c0bf0eb6 0x18c424189670ede 0x211c10881a703c6))))) (q (q (q (q (w 0xa4c26080bf0086 0x6c0fc8235047e 0xc0844967859a 0x1f424c1c29b0036) (w 0xb341498c790982 0x8d40f1870c938b 0xa745dc8f5d12c6 0x7e402182cd0526)) (q (w 0x1641e149cf8036 0x2d04320896700ca 0x18c4315843104e2 0xa6c14e81e304ba) (w 0x6c6c880430006 0xb3445687d1139e 0x1f4400d81f9017e 0x300c05b4059938a))) (q (q (w 0xc646c88f6b0b1a 0x273c00d8305062e 0x387c4d989c50fa2 0x1294318829d0536) (w 0x320a02cc98300b2 0x2edc7ad44318c96 0x259e19d880a915b 0x1a744bd86e30b86)) (q (w 0x1d1441045c38d46 0x170e2e18acf1036 0x1d1640d8dc91001 0x16641fa86b903e1) (w 0x1e620f8c2050b8e 0x15240f881090322 0x259c62e85c707d6 0x1b8c3a28099177a)))) (q (q (q (w 0x27c4351869d12f6 0x12c00182fb0b86 0x214c12388108097 0x81633d893483e3) (w 0x12c7b88c691035 0xc4568bb90ae6 0x52c54585128097 0x19342db85851b22)) (q (w 0x11b41c083b11962 0x18b431582711eb6 0x4220a5c0031682 0x36446b243f580f6) (w 0x16dc1388a710c5a 0xfd43268ee1099a 0x24cc036446d8006 0x16dc53881a7042e))) (q (q (w 0x11b463b864d0732 0x87418283030296 0xa4c00d804300b2 0x361c1a4829d0536) (w 0x29c42db43998c5a 0x10c32683991b22 0x2da1ccc059043a 0x1c7c3b84513861e)) (q (w 0x1c340d083330b87 0xc16685510862 0x11b41cc851318ee 0xa6c149821d0296) (w 0x6c02c8303060a 0x20a21ccc043053a 0x144e41a87c5148e 0x91c45c8a031ba1)))))) (q (q (q (q (q (w 0xe6424185131012 0x52c236897d18ee 0x16410e83050606 0xa7414d801b0086) (w 0x16463b85c30526 0x372c40245c38086 0x2fc5678a3b0d3a 0x205452388128d73)) (q (w 0x2fc28986b90f76 0xe6424185c3061e 0xc14181814b08da 0x6c0218059043a) (w 0xe6614e829b0526 0x144e6e186c51001 0x144a2e1cc5f1035 0x2084409881509b6))) (q (q (w 0xc6405f85c31ee2 0xa4c2368399061a 0x87418183050296 0xa6c00d804300b2) (w 0x2fc0254399853a 0x11b67b88a0e8097 0x18b46c384550095 0xe641498003115a)) (q (w 0x16410e83030296 0xa7414d801b0086 0x52e4a681088097 0xa6c00d80030096) (w 0x126c5b0404b8732 0x16dc236864c8a27 0xc3c6c88d8514e2 0x16410e83990096)))) (q (q (q (w 0x10c00d80030536 0x323c69d88348097 0x2494604899e80b3 0x784562886907ea) (w 0xc340a58c770fa2 0x10c0018303060a 0x6c63c84c10096 0x52e149829b059a)) (q (w 0x52a1cccc7715c9 0x276c397414b861e 0xc28e8d850a26 0xc0a98f0888db) (w 0x1b41dd83e08983 0x9c41a2839306ca 0x130405b43938006 0x333c1c9862d1682))) (q (q (w 0x36444d583f50632 0x11b40018303060a 0xa6c00d804b0296 0xe4e0a58eb1053a) (w 0x11dc0958183016d 0x4244a1862d168a 0x7947758baf0006 0xa6c38681e30b1a)) (q (w 0xa4c5dc80bf0036 0x12c14e814b0fa2 0x3d740218393139e 0xfd2021c04b199e) (w 0xe4c4e78043141e 0x6c001804b078a 0x8fc559401b8536 0x12e00d82d68087))))) (q (q (q (q (w 0x52e0258d991ce5 0x52a14dcacf0fa1 0xa4c14e81a71b42 0x147c3b8414b8036) (w 0x96c6ca43939ce2 0xeee149864b034e 0xeec3e881e10725 0xc2c14e8303061a)) (q (w 0xc3c0a5830f065e 0xc2449f43938616 0x25bc04288928777 0xd146dc808303d2) (w 0x12ac0848c2d0332 0x18c43158607061a 0x68c0ef81db1772 0x2a7c2ae87d1123a))) (q (q (w 0xeec03d82d30352 0xc3c1c982d10616 0x39c44348d9e88db 0x205428f882312fa) (w 0x36e40f488930132 0x1f440f0883b07ea 0xeec187830d065e 0x6a454f830b08da)) (q (w 0xe4e1c982d305a2 0x1d2c2f684bd1559 0x11b612d8a9a87eb 0xc8418e84bd834e) (w 0x147c433882c8b87 0x3a9c6f98f0e8d73 0x4cc763879704c2 0x20b428f881f09da)))) (q (q (q (w 0x1e5c6f986e68e1b 0x1f246878189030a 0x20b428f881f0e1a 0x334450486b88dcf) (w 0x1e5c0a08ec7103e 0x136c6878189030a 0xcbc1c987fd0dce 0x3a8a35cc5c310b2)) (q (w 0xe4c3fe87c9065e 0x282a35cc5c30d72 0x1ae41978141091a 0x25f2373c7d10b86) (w 0x12f425786e70636 0xe4c3fb87d10b86 0x1c361c987f68dcf 0x36aa38fc64b1351))) (q (q (w 0x1c7c2e1832f010a 0x170e3e886e70e1a 0x1b9e1908c431135 0x1c363ff8c6b0f95) (w 0x26a4397c08502fd 0x1b9e41986e70c96 0x176408d8d510a41 0x32dc31686b704c6)) (q (w 0x25d23a2c21d0c96 0x147c40a8771811a 0x186a456cedf1046 0x70c6cb8a7d052e) (w 0x323c20382908c37 0x206a148c5750b8e 0x20a43c9851f0d86 0x22644bd867b0522)))))))) (q (q (q (q (q (q (q (w 0x1dc440b42918c92 0xa44412878f0a3e 0x87435c85c31282 0x984131823f1066) (w 0x1ae42468c648523 0x13b434e8bc30e52 0x21143e0887f0ca6 0x15d641983930fea)) (q (w 0x5ec532851f18c1 0x1eec28f87bc8ee3 0x1dc434e872918ca 0x3a5a3b8c48d1442) (w 0x1dc624687711442 0x1dc43ff86ef12ad 0xe4c35c85c3065e 0xc6c2ba8833043a))) (q (q (w 0x17346aa45c3863a 0x1ae665b87450a42 0x37e44108e071785 0x4cc3ff47459442) (w 0x1f2c69187b3147e 0x1ae428f87450ca6 0x66461683490106 0x120c08d80470956)) (q (w 0x34e465b862d0b0e 0x1b9c1c985750b86 0xc7468f81a31066 0xaf44aa831b1226) (w 0x46c30d433f867e 0x307c1318d1f0346 0x34a44ce4575867e 0xe4c0848c2d0b87)))) (q (q (q (w 0x192c68f8575052a 0xa4214ac33f0386 0x255415e895f196e 0x87414a86b70682) (w 0xa4437384bc8523 0x1fcc456878c8523 0x192c5c58c7703c2 0xcc40d38b2b0fa2)) (q (w 0x339214ac2910726 0x20a219fc1db16b2 0x78432e8f6d1486 0x208c5218836897b) (w 0x1a543e844bd897a 0xa5407782910aeb 0x345c3b38820852b 0xc8418f82191d22))) (q (q (w 0x3d04329807b04d2 0xa443e8883303c2 0xc8463b461b852a 0x1f4441981e10c36) (w 0x78214ac2950522 0xa443e888331b7e 0x33fc0f04295852a 0x16e414887d11066)) (q (w 0x1a5662d896a8c37 0x186c14a831d18ed 0x2fc2df85c6852b 0x1ae612b87d08b7f) (w 0x18c2373c3fb079d 0x6541ba4745894a 0x25e44f484aa8ecf 0x387459b846108de))))) (q (q (q (q (w 0xc3c2ae44618b56 0x19c4b186648abb 0xa4432646658b6a 0x1dc640c85b51abe) (w 0x20de1f483af07cd 0x162a43fcc670681 0x361407180e71c9a 0x28c443f88330a76)) (q (w 0x293c534834103be 0x1f440f080b30b62 0x3b6a43fc2cd0046 0x21fc32648ad949a) (w 0x44c1088b0090ff 0x22e61688a4d0682 0x1f0a489c1e118ce 0x63414087f7158e))) (q (q (w 0x21fc16881e11066 0x135462549258fa2 0x37ac426876b0c76 0x78c315811f0bea) (w 0xd0446c827d0226 0x2cc43f8913124a 0x36c407441138fa2 0x1dac6db86ba8ed7)) (q (w 0x6540c686bb8fee 0xd040ed8af290ff 0x21fe14081a910fe 0x21fa489cf570f09) (w 0xb4c16b87d1056a 0x76c46c41138226 0x309c489487f8682 0x106c54b89529227)))) (q (q (q (w 0x44c4194925832a 0x2bca089c7d103c2 0x24ce1a08a4d056a 0x44e3b881131031) (w 0x194440a8c491041 0x24923b8c81b0cba 0x128469c85b10ac6 0xd045d588ad1582)) (q (w 0x158e1688767032a 0xe741f080850979 0x12ac62884cd068a 0x1c07180e7111e) (w 0x2d0430684830212 0x1f4465b8efb0c62 0x69c0db81bf03be 0x2c140c7831d0642))) (q (q (w 0x8c3b8856318ee 0x12f608982d105a6 0x158e4a08c491e49 0x654423865d1065) (w 0x44c2b184bd1266 0x6a435d87d0897b 0xc8c16b82d30502 0x1aee25e82d7036e)) (q (w 0x1daa34ace850d29 0x38c07384cd14de 0x18c432188331b0a 0x6fc0ef87d1196e) (w 0x12f40d481b7037a 0x1dae35d81130cba 0xd2c6c28b0f056d 0x153c5558ee30956)))))) (q (q (q (q (q (w 0xd0408d83810b0a 0x47c0f183230d66 0x31845658a3c856f 0xc8c15b87ef0f76) (w 0xb44672828101ca 0x211c0d186bb0ed6 0x21fc0c68330856f 0x1aee0d081a3036e)) (q (w 0x63442686511e21 0x31dc35d82d10502 0x12f625e82b70226 0x1f4a35dcb0b1035) (w 0x235c24d86bb13b6 0xadc63b84bd04fa 0x44c7a581a30226 0xb441408ac6856f))) (q (q (w 0x16c46b88d208937 0xade15b8b70897b 0x2d2437a8cb505a1 0xadc42646bb852e) (w 0x44e08988470ca2 0x44a15bcf371099 0x31ac75c4113986e 0x1bd611586bf0cf6)) (q (w 0x29ea3b5c2b70165 0x38a23b8c1cd1e42 0x1b6417f47d38116 0xcbe19780b2915b) (w 0x2382114c1330451 0x237417a85451746 0x44c40c48dd8832 0x2cc327881e8227)))) (q (q (q (w 0xd040858ab6924b 0xa54572410b918e 0x44c499ca0f0522 0xe6449fc30f0227) (w 0x250e1dd82d08733 0xcbc1cc830b0296 0xcbe0898393127e 0xc2c44f801b1285)) (q (w 0x2cc1878f248733 0x283c0898399113f 0x227c089493f865e 0x193244fc32f141e) (w 0xb424a1c32f141e 0xc3c65c404b8096 0x250c34a85b10612 0x15740ca893f0fa2))) (q (q (w 0x227c02581a9065e 0x38c4c546958226 0xb4c48d8d85185a 0x1a5414e8d770616) (w 0x24fc44f894d0096 0x1e54197c113065e 0x193429a83928d2b 0x12c2ae891b0d2a)) (q (w 0xc2c0e781130616 0x24920e7c32f0226 0x1a5619781cf186e 0xcbc34a8c371041) (w 0x44a34ac113061e 0xc2c0894795923a 0x1e8c62d85e4913f 0x9bc6d18b270fa2))))) (q (q (q (q (w 0x10f444f879508da 0x146c40e881f1026 0x44c34a83930a3a 0x1a12236c1cf065e) (w 0x19344fb85ef136e 0x73c236829d1266 0x3b72089c113065e 0x82c6d741cf803e)) (q (w 0xcbc6f78a10865f 0x3aec0038daf01ce 0x204c6bb83d4865f 0x20840bd869f1572) (w 0x2bd409680bf0f76 0x69418b829d062a 0x16c453443d58226 0xa740d083d50b6a))) (q (q (w 0x279469a81cc87ab 0x11b60d182bd12aa 0xcbc651832f0011 0x4aa2f2c29d0c9a) (w 0x27f40ba850104e2 0x2c8426081dd137e 0x17bc0848d191c56 0x1ac0fc854f0b6e)) (q (w 0x44c2f289f30012 0x24c475d83d5065e 0x3d9c14e864d08da 0x19341ea829d08da) (w 0x2cd462241759aee 0xf562c68a6884e3 0x1e42236c5af0bb5 0x91c12288471e6a)))) (q (q (q (w 0x11b62c4846c8983 0x12a2f2c51b19f1 0x7043e84685837a 0x32c018819a8d2b) (w 0x28c4da419b819a 0x227e2d68e6c8f2b 0x249628d8d9700f5 0x19fa14ac295017d)) (q (w 0x147c70c467f8b5e 0x24fe30285ec9267 0x2fa024c049017d 0xd244eb45638ac6) (w 0x254e3298c649287 0x2e424abc5b517c5 0x197c6e4495f89fe 0xbd628d82f492cf))) (q (q (w 0x395239fc65d0e7d 0x16c4653496f8ca6 0x267e14a8d7c9307 0x3b3230bc6590c2d) (w 0x147c77543bd877a 0x171632e85c4937f 0x18fa0a8c00702a1 0x644139463f8b6a)) (q (w 0x271632d8d3684e7 0x237245cc55d1171 0x197428a48dd8a3a 0x23f632788fc8a2b) (w 0x1992442c5b51109 0x160c1ea466580c2 0x273e32b8f2287ab 0x83a4ebc5ad1af5))))))) (q (q (q (q (w 0x197c53c420f8b5e 0x4860c181208cbf 0x2e621b9c25f06e5 0x68406349fd8cc2) (w 0x130611f84c0818f 0x1db2330c6611635 0x2fc19d465b8cb6 0x1a743718a09866a)) (q (w 0x35a42b64a0b82fe 0x6fc2b485b105ae 0x186430b456d8b0a 0x18fe28f863e8c2f) (w 0x3bf250dc1a11715 0x19547a14a318cae 0x199600186648cab 0x36f23adc65d0eb5))) (q (q (w 0x41c1384a3b8b56 0x31e12b80c684e3 0x31622e7c51b0b9d 0x9144304a3f84b6) (w 0x3c15648618116 0x7c60f887d0855b 0x389a521c35d0695 0x2a46fb4a4f8b6a)) (q (w 0x54c7454a658b6a 0x59e0b3810282a7 0x2d6a537c5851b21 0x146c6644a7986aa) (w 0x2a2e34982c894f7 0x10dc23d8f0d0e31 0x1f0c27b8355144a 0x295c3fb8833107a)))) (q (q (q (w 0x44c1e2832312be 0x2cc32c81930e36 0x119418787e10c32 0xf1427b8a250b9e) (w 0x196630c895f0226 0x2a5e14a8f4d0165 0x2a5c059829115c9 0x13dc42642919096)) (q (w 0xa4428d80b30c9e 0x339c4ac4a979096 0x2be0468355015e 0x1dae148851b0ed5) (w 0x3a944564aab861e 0x5fc48986f50d3e 0x6a40db87d10132 0x44c16982d70502))) (q (q (w 0xa440ca8aab031a 0x22b61d989d88deb 0xb446a786e10c8e 0x1bd40848023161e) (w 0x1dac54b851b198a 0xa44555818d0326 0x1332489caf10deb 0x146c37a89131b26)) (w 0x37ac291152e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(13,1121499123834839191),(16,113263121064079),(23,5679728347962234942316563449118726),(31,954875282531164297),(33,97315369525304),(35,977373488317800582),(36,1121528813467213953),(37,136901748514982),(40,100957481194278136622710854),(43,128451098641342737766514699),(44,1080987069696835665),(46,6494024117452704669832),(49,1071953480082833547),(61,123160269013145),(62,4543774792309250267780996622565512),(64,544755278406032920444406988938),(77,23575750664013640577925126),(85,601708682713224841146840694958),(87,8302034753239766392849),(88,12215058583),(89,1117014766332076160),(91,14631305372),(94,114910240563337),(95,1572993),(99,589312355587743259894876323974),(106,28110329535413350150782982),(107,34456525915544701768908806),(109,65289816489413132611166344),(111,113256207753263),(116,11142914363599129722894),(117,133605830647955),(119,139104932995265),(133,1121528811319910560),(134,8929066404873044705419),(137,12953509966),(142,1121528813870399654),(143,139104933011688),(144,4462667441652123926058495919726737),(161,1824007880823758854),(162,864759304283488283),(163,1071953477867257895),(164,8966117539901095518355),(165,9298280512273448853676),(168,8191340770307683311763),(169,986391134678147211),(172,119857236893723),(173,409875949971693585),(177,703177749083817277195007696902),(179,7822230223706865705106),(180,42041886280970920797639312297159934104),(181,534850550014494001255939178630),(182,121504625598544),(186,1094496767792570446),(192,1040437629345521839),(205,4543774792309250191215954465226887),(207,222104838832168),(228,589329584920792334981152489639),(229,71939572589096243238879400),(231,1094477526070321287),(232,1121528813466951794),(238,126455515504777),(240,869295341987176495),(247,1918668573440794230794),(248,9298239982624977158193),(251,8486150862627385499664),(253,102266461077675),(254,122416357371930907249410129),(258,2351296),(262,36574175471422335386771481),(263,8892267494516890919078),(266,5050909313639524852440512790372496),(269,39549340355385561887852304136001405064),(275,11142297321521979711530),(276,2176931999321182937105),(280,842273747377684630),(295,14316114623456235495441),(307,106114483224721),(309,1085498365972947089),(312,75263159447916880306798727),(313,1013423727491358865),(316,1035947767103086663),(317,1080969475564880016),(318,1121515067424448672),(325,17833685210871661313736710),(328,136354475810999),(330,123160269086849),(333,19194560591),(337,157244794028188),(338,1089987120515678387),(342,289712425718690018831466881034),(347,16913465473),(367,66526963572791),(373,1441222253865246745),(378,1139534415481405600),(406,138551351525532),(407,1094506113641406611),(411,1441187618577842201),(415,5132066196407472253557359301238953),(417,222656742391880),(428,30830486416546749686562822),(438,891425031574052344718489354278),(439,1080983769819512859),(441,8892371099300566261929),(442,106114617442449),(443,128108541304966),(447,317181384845330884921201120547695771091078),(457,1008928925031030967),(460,1121502422638190767),(463,584374197506495572480309166218),(465,1094501715594895529),(477,7121285486199264608423),(478,1090001416851513549),(479,76473708761184222754242733),(490,9187527997933735002286),(492,1117012566838542363),(493,1121528812863652044),(495,224306882355276),(496,936862535504150670),(497,1116998272919207993),(503,1837530776011939919),(506,1099011914909606109),(512,74962256289212361784426593),(513,8781582520977380917383),(514,1085497266528452713),(516,29017319088589939268976656),(517,33853022367048455967801360),(518,8781686130709798445261),(522,1020135438933372122259253633049),(529,103372086837130239513657423),(530,1572878),(532,132505379938449),(534,9187491980682728808593),(536,8523413698178970861702),(537,8590680093),(545,76169927396920719559073873),(550,102262299353139),(556,28110587807869520008265734),(559,112434824153659314663161908),(560,1121528813869990040),(566,9187564030578574876841),(569,12618554831199376441398),(570,66196252509633430609363084),(572,73752592536779443454320793),(587,309521583996843517607345029160),(588,71938724056882700748931207),(589,100616454496285),(606,5132066196104392248426311368163496),(608,8707908154457053339695),(616,1040437629345521831),(625,85770296336475),(627,1441231054186225711),(629,1837521980522823709),(631,29017651170518961222123548),(632,37480131907821365445066780),(637,1139547611030315221),(645,9187491980683265704093),(647,136905372663977),(648,1085481323140030609),(649,139104932864213),(650,4169432588351825379376),(651,15033376857),(668,136904768757964),(677,1572912),(685,1085498366912831664),(686,1121502422638190752),(688,12618608894186114187343),(689,136355549159553),(690,15503966254),(691,8781695141208057848014),(693,1085491220153868441),(694,1121523315976364201),(698,1080987068824740014),(699,1121530462735163553),(700,7626495532557135621407211329585192),(701,213858971246598),(703,1135039612752502985),(709,981886983012876335),(717,37783101318056363772248104),(719,4132561606655254822952),(724,562999985562935343),(735,13577668391508072071215),(737,71937949280120806065651847),(738,1855545175393804336),(740,132504104607790),(743,76473487328187297633517772),(754,127008694296751),(766,72846082666534655193514137),(767,2744448),(779,8486502173637977514081),(781,1085490670465458359),(785,132504104411152),(786,1135044011536818345),(793,50033282596893),(795,576529479565672540),(799,8080610766818475344011),(804,3473536),(810,68726725247041),(812,5132048865548969407845809578762361),(813,8120705080),(815,1441278886633414721),(816,563016480385105985),(817,213856219643910),(818,8191286714466965872779),(819,216055242899462),(820,216057524879400),(821,8191340741716421124184),(822,213308745809960),(823,220457719136328),(824,222652312666118),(825,224851335921670),(826,224853617901608),(827,3449143),(828,4612194982365254656048),(829,3514655),(830,3547451),(831,1085468127255666827),(833,70372703944730),(834,1121499123834757255),(835,3481873),(838,3350805),(839,3449113),(840,3514649),(841,130845172359183),(842,100616522227758),(843,3416349),(845,3547421),(846,3383583),(850,1121531011886751904),(851,28790349871),(852,3539072),(853,36270136028414079079350296),(854,132504104591520),(855,220455571390504),(856,3318091),(857,139104933011672),(859,132504104468526),(860,97318390079534),(861,9187573055373639606453),(862,68725986951197),(864,8855446081008154804368),(865,19193782289),(866,7583834159),(867,265742617940377626),(868,1292603468309823568),(869,9298276030114096889970),(870,3547447),(874,3350841),(875,3383611),(876,3416379),(877,4280162589089502519322),(878,3959832602),(879,11806492734451232464944),(880,136355885244595),(882,842267148361449518),(883,12322933991431280402446),(884,8590147598),(885,8523328107792261324935),(886,3547457),(887,1117015865373171770),(888,1139543212849496237),(889,1085491219147604103),(890,74962256239656822965084321),(891,9298276039463033012434),(892,224306009833544),(893,2343067),(894,826971150172988688578250342470),(895,67103057766501668680491147),(897,1035911485299933273),(898,2810191),(899,3481935),(900,3514703),(902,10552672619533012271118),(903,1121523314097250473),(904,3383639),(905,3449175),(906,13356163207),(907,3514711),(909,10201538649),(910,2842911),(911,122607291965582),(912,3514715),(913,104581381537576552160452686),(914,7564079388915934544008),(915,68725987041368),(918,4464634540575601393744),(919,2343055),(920,68725987041360),(924,3449191),(925,3481959),(927,1585329197751697425),(928,222659225526348),(930,136904768757913),(931,139103053766856),(932,623996742093050392255105949896),(933,133605831188693),(934,576527279736946744),(935,3416435),(936,3449203),(937,522480784599826482),(939,316950131222090942203143397464),(941,62128917250127),(943,13872496542763753201752),(944,9187564039925564661889),(946,1080966175620333680),(947,123708011569297),(949,1135043460237631671),(950,8590467128),(951,8590467120),(952,589328980125760083290194509991),(953,2580608),(954,3440768),(955,8781686127410525364429),(956,8590655558),(957,1950129011758063633),(970,8892330556458223673479),(974,1116992773347090489),(995,5030626909174582795740470289105048),(998,1080969473349263407),(1001,9150269686874108190735),(1002,1121528814004240556),(1008,9335137992517187469472),(1021,12322934004626023915534),(1030,12618662937386810015808),(1051,8781650092016235233422),(1056,19193520145),(1063,1540294301392265295),(1067,1540350927046500431),(1069,12322934004627232383050),(1070,14832836817),(1071,8781650092016033931406),(1072,576496489585655825),(1073,9150621011627119288416),(1074,8523413698178970861711),(1075,19193880635),(1076,1008926173768187931),(1077,3449209),(1078,36574175471422335386845231),(1079,1008908577555570715),(1080,1035947773545725979),(1081,1135013221453078673),(1082,2891790),(1083,3383424),(1084,131955220553809),(1085,576527280542253112),(1086,70375254491216),(1087,8855306445777387389072),(1088,70375254458448),(1089,1288161447306821744),(1090,67103426701382042822754442),(1091,74962256325246109491986630),(1092,119311240405195),(1093,71939277598836844201033870),(1094,576522881690370096),(1095,116562259992721),(1096,3547423),(1097,25841342136334),(1098,11806461204855794294809),(1099,1080987066072694873),(1100,3506304),(1101,2351232),(1102,152283568488454),(1103,8892330559207405863110),(1104,9150404801458388541468),(1105,1585329197751664657),(1106,157236270161934),(1107,1094477525801844870),(1108,71939388301816535211712654),(1109,11437526296992653131814),(1110,9335151511563413455051),(1111,70375254482969),(1112,8154325639884241059904),(1113,1288155949748682854),(1114,3357681261970483920902),(1115,9150566911255912357917),(1116,9187347844051894534289),(1117,19647221532260593261690886),(1118,837753100084912186),(1119,15089729414860783288337),(1120,3514721),(1121,38689205292379185279860784),(1122,37782510941179012280868881),(1123,132504104542368),(1124,9664323599),(1125,139101174333608),(1126,9150512907648506642489),(1127,1035913681504362524),(1128,157783878352922),(1129,138553095626845),(1130,5111711971772808855189187672096916),(1131,9298028310144358809756),(1132,8855306445777454497936),(1133,1013431426891784399),(1134,1139543211977072800),(1135,1080992019110371496),(1136,139103322218696),(1137,1080959577744744497),(1138,3481903),(1139,15680241395252085268494),(1140,1040432126820229137),(1141,1076474123818426502),(1142,8302034753246746378393),(1143,3383607),(1144,102816619585650),(1145,9335174024610325127337),(1146,2810167),(1147,76472860111866094232944800),(1148,2810143),(1149,5906153498),(1150,4612231017210325696537),(1151,157783677132850),(1152,9003105606937009897652),(1153,4722830383870988599310),(1154,576487143736918030),(1155,9335052420824927125704),(1156,1117015865104736310),(1157,532528),(1158,3416445),(1159,130853494702126),(1160,9150593972441799458873),(1162,869293696008708268),(1163,106114953126063),(1164,213310893555784),(1165,1121529912374952103),(1166,106115422847144),(1167,8191340772507981660298),(1168,534850549461091679044518412422),(1169,14899863727),(1170,8523400185179522089113),(1171,1139547611231699122),(1172,842273747645841542),(1173,15503990991),(1174,136343804387383),(1175,3416411),(1176,16175054926),(1177,1085487920612253835),(1178,3506368),(1179,9187564047073396990128),(1180,111611974221965),(1181,43985767284753),(1182,1076488417939357864),(1183,1139547611231699154),(1184,136355549806721),(1185,1139544312495481045),(1186,1139547611097399503),(1187,1085494517078286505),(1188,139101174399144),(1189,15436726343),(1190,136904298733721),(1191,71937949280123555516113068),(1192,589326561757607511420547948688),(1193,1585335794821431325),(1194,12282405030),(1195,8191286724913870004363),(1196,5906153486),(1197,702645111263797276),(1198,1013432525732192432),(1199,9335169527061702992077),(1200,7674638263315078430856),(1201,1040432130981970062),(1202,19193880605),(1203,175929444278319),(1204,11879317569),(1205,26391433494542),(1206,589326562126542396194884272263),(1207,1585335794821455960),(1208,8781519474430888452238),(1209,1035930179346415643),(1210,1048590),(1211,106115422871712),(1212,1085498366644265136),(1213,3481969),(1214,1135030266030686301),(1215,1080987070167130256),(1216,8523395675534191083655),(1217,1040445325188653191),(1218,9298244511517264707756),(1219,626472622171621152805172674760),(1220,8781650092015765012561),(1221,842270998531358858),(1222,102266796662930),(1223,19646963250823611354791942),(1224,54407565543407564495143048),(1225,50780788071051228687237254),(1226,105561236906039),(1227,136352327213111),(1228,71939277558301695017074823),(1229,13651153631026661253170),(1230,8781487944834846146698),(1231,8265145753304180457519),(1232,1116976274834137143),(1233,16913399937),(1234,132505379938511),(1235,70375254392857),(1236,130853629173902),(1237,932341341543014539),(1238,9335169527061367455956),(1239,1414193508872806426),(1240,1071953479747092526),(1241,134706416476306),(1242,8892330556458223648903),(1243,133605831123122),(1244,684626314707804176),(1245,8302034752697594929312),(1246,1085491220020134095),(1247,1089991520239968395),(1248,1080943079768596527),(1249,1116998270905163831),(1250,1441218405574451217),(1251,74961702850853658038632600),(1252,8191291231262544814215),(1253,114912791191690),(1254,74962293218737005958660296),(1255,544997684231667760),(1256,136904298930380),(1257,123709890977992),(1258,13872528070710124806169),(1259,76473708761179823164465352),(1260,1139544862251253964),(1261,123709286916303),(1262,62127709102097),(1263,16040878255),(1264,138555110105300),(1265,1585320401054597185),(1266,1099011915781652655),(1267,8154442781860312916155),(1268,132506252378321),(1269,1094477526070509718),(1270,45084674572302),(1271,9150598492535645274264),(1272,19194822703),(1273,1094477526070542490),(1274,12953428128),(1275,16175194339),(1276,1013431976714641568),(1277,139104060383445),(1278,4464621025927824416824),(1279,1116994972370542650),(1280,119310837670039),(1281,436899747295928368),(1282,8966135555399117086874),(1283,819734300642893839),(1284,21475369008),(1285,4362469390),(1286,999919527894032538),(1287,15101321294),(1288,1094498968359362743),(1289,123709622419609),(1290,8302034753246612430993),(1291,1135030259722166361),(1292,70375254491224),(1293,1121528814339891369),(1294,1121529914053157045),(1295,27506161805062804009533446),(1296,70375657111631),(1297,139104597278893),(1298,8191345281055680217292),(1299,30790016974862),(1300,175930249584696),(1301,508950193568432145),(1302,9298244511517265076432),(1303,66526963794000),(1304,544997684231733304),(1305,990912328102002771),(1306,576514084523606086),(1307,71939277616853991556767886),(1308,71938207521027039251513483),(1309,76171514199764864320585902),(1310,19193618461),(1311,589321725500818631656786231430),(1312,8781650092566124912779),(1313,954876934147858567),(1314,188031924060239),(1315,576514084724998173),(1316,1085494518957400233),(1317,127247965928137891286278194),(1318,106114214789265),(1319,14698537135),(1320,3408064),(1321,3579069212449138884614),(1322,100616656593031),(1323,16175128798),(1324,70372502724658),(1325,576527276448301081),(1326,8781650092566125297799),(1327,71939277603338244805198022),(1328,62870636635062723996123271),(1329,71939572769257822667489480),(1330,932341891634372743),(1331,569519823360496332880223518854),(1332,1035928531555958952),(1333,1067476821644869837),(1334,132504104468625),(1335,1139547610560651451),(1336,136904701575337),(1337,1121529913046130869),(1338,8781695141208057823432),(1339,8781690634858376126599),(1340,56630352404494),(1341,8892344074405139906772),(1342,1121515066753458342),(1343,1139547611231781084),(1344,1080992019110232231),(1345,14020647011082321240156),(1346,1121529911972389045),(1347,1558296054712582203),(1348,136905573965977),(1349,11438053213201253146639),(1350,1139544312226996437),(1351,70372704010266),(1352,74962256325246109491986503),(1353,1139544312227045589),(1354,9298244502719494168718),(1355,1117014218321174711),(1356,73147133304609020432064603),(1357,1004403334030155945),(1358,157235464585233),(1359,12282380423),(1360,8389140528),(1361,75264155680195898076684457),(1362,3099408830539973672970),(1363,282274207382060619373490593802),(1364,76170370064718250629636177),(1365,1117013117064667319),(1366,1099011914909565140),(1367,8892344075504718160017),(1368,1013431975707648145),(1369,70373106712624),(1370,186368428949510),(1373,12618861025944446558284),(1374,900811744359817350),(1375,1049465722005545138),(1377,1089973376687399081),(1378,1048602),(1379,3959832605),(1380,238052857880632),(1381,157783878418458),(1382,50583642456090),(1383,19193782319),(1384,123708011577489),(1385,188024609194009),(1386,614090803558139192279418921126),(1388,136905506881749),(1390,3357685767219580559378),(1391,3357685767219580559387),(1393,106114416181405),(1394,1008912431685419136),(1395,9335174029560409325768),(1396,999920078253801499),(1397,8892402627794412347534),(1398,75264524673637914204815560),(1399,1288115264999251996),(1400,14161469587),(1401,12081045672),(1402,76169411027718040785748122),(1403,132503232192657),(1404,9335169527061367455961),(1405,1085498367919333552),(1406,1013430876330533009),(1407,1504253408134668358),(1408,1094475326778867880),(1409,106114953126033),(1410,139101174235281),(1411,981890280205058075),(1412,30829305680793252013359110),(1414,8892330556458291216526),(1415,102265051635847),(1416,576514084792041498),(1417,8929224051753676865738),(1418,8892344075504718610592),(1419,1540287703315791951),(1420,1139516820677845152),(1422,73148203427455370538401930),(1423,73148203431966120884158668),(1424,133603213631654),(1425,139100771745960),(1426,8191340768109532520587),(1428,16712106073),(1429,106114214764689),(1430,188024206442515),(1431,75264524673627467636146349),(1432,1121523315976560841),(1433,75264524637605818181296335),(1434,136903761952921),(1435,136905372786904),(1436,136905372664009),(1437,13577312602188029632529),(1438,9335174029561080225960),(1439,846851936420352986765297573964),(1441,7969754636150751019153),(1442,623997044361407791259610415304),(1443,16979919005),(1444,136905506881717),(1445,4243124977508542398470),(1446,172635808219162),(1447,8191340771957957787802),(1448,1121529911972421813),(1449,4722659249284238778382),(1450,28790374470),(1451,8966153550553756844200),(1453,5503500302),(1454,932341341542989959),(1455,1090001967211135142),(1456,139104932790485),(1457,113809252556943),(1458,9187564044322335940742),(1459,1139547611365736648),(1460,1121530462131069129),(1461,9335174027361318961352),(1462,15101321306),(1463,1711436585998639196),(1464,16980123816),(1465,1121528812259319953),(1466,1842034374364004401),(1467,9187582049376271696032),(1468,1071983718196101225),(1469,1121529913046376658),(1470,9298244511517264969931),(1471,9298280541962209190092),(1472,1121531011685253288),(1473,136354476007629),(1474,66526963761232),(1475,1094477525197996179),(1476,4868332964280543353680240044605467),(1478,8781695141206782566535),(1479,7969817682696907923591),(1480,9335169527061703000269),(1481,130306356682952),(1482,136905574113449),(1483,119861063278730),(1485,1085463729074946190),(1486,188024206614616),(1487,1540294300586934342),(1488,1040437629077020841),(1490,139104932790453),(1491,9335174031760506552529),(1492,9335174021314206367904),(1493,1013428677307007121),(1494,1121520016837714127),(1496,1080990369305968814),(1497,70374046162970),(1498,8080516178031825715357),(1500,1135044011537268916),(1501,37783396502006285545971752),(1504,62478746394127924395127306217507848288),(1506,8781474434036165386382),(1507,102815881298077),(1508,12550733981),(1509,224854087524358),(1510,1441220608355999797),(1511,14020966716625669070901),(1512,1747432393037717551),(1513,222657211752454),(1514,123709890822301),(1515,8302034751047790559389),(1516,1819489987075645487),(1517,102816485294234),(1518,133605831155925),(1519,8781442908838773792903),(1520,26391433527313),(1522,119861331779730),(1523,569514986882342018429739950214),(1524,999920078253801619),(1525,842273747377504394),(1526,16644243545),(1527,515044718053547161499015979144),(1528,28723388481),(1529,128106460790951),(1530,1121529913046163637),(1531,589329281028905280860004360358),(1532,12953542824),(1533,747733617413580559899878055950),(1534,157236269916174),(1535,589329282357264529294382735502),(1536,71939277558301698171216007),(1537,9335052420824927109274),(1538,15975704609030874193934),(1539,9335169526511208620205),(1541,5111642644108036047927687804731526),(1542,1135012671227568284),(1543,98416425255046),(1544,8966135548799832473746),(1545,70428415436174596618125454),(1546,71937949280120804455039111),(1547,127005875363990),(1548,16309174453),(1549,1135026965348057115),(1550,67707557569739948162424879),(1551,127005875372207),(1552,8781636581217151434894),(1553,931005871208085898440947269720),(1554,9187568547373012902034),(1555,8855274904080005603375),(1556,13651113095329869160503),(1557,4868367632043137990955483775762574),(1558,10201784459),(1559,11437499272096421175334),(1560,1396179110363324454),(1561,1360182756185079822),(1562,133055739748498),(1563,16175055055),(1564,8486511180284925698087),(1566,136904768692437),(1567,68010268703105896915665053),(1568,8302034751047723122845),(1571,130306759286922),(1572,139103321989265),(1574,752171509736661006),(1575,1859699),(1577,15717511525130361974661126),(1578,9335174031210079281335),(1581,113259361722383),(1583,8590581807),(1584,927843788289327131),(1585,1080966175620202523),(1589,157234122432526),(1590,927847080649941007),(1591,1139547611097473245),(1592,6862981525172779073674),(1593,86446498006562404527890460),(1594,1071953480082743435),(1595,138554573062273),(1597,824256600088977543),(1599,102816283992218),(1600,1094498966547021958),(1601,8781690634858308878470),(1602,1035941176878358592),(1604,121510666330258),(1605,1071955679106105486),(1607,1080977169931051089),(1608,12618861020996040220698),(1609,102815948431406),(1610,104584702257691367655989274),(1611,102816418168989),(1612,1117024664016519257),(1613,8781487944833235501095),(1614,98967926169768),(1615,3357681263619953197062),(1616,1094501167919415442),(1618,1013432525933666450),(1620,123709286916241),(1621,1071953480082710663),(1622,1004399485672153223),(1625,132503232192687),(1627,1121530463741853863),(1628,76171514204273412018700455),(1629,1585329197751697487),(1630,1013431972486389905),(1631,111225640025577860217970735),(1632,8965932857125894070363),(1633,1121528814205984944),(1634,67103500542408130997485714),(1635,53332488683585),(1636,8892344075504718643412),(1637,8228229754855877877913),(1638,136902150684784),(1639,15503966415),(1640,136354475475033),(1641,106114617516192),(1642,134704335896755),(1643,1080981022584717456),(1645,230281935322067132098109628426),(1646,1089998116705656998),(1647,9335052420824926757018),(1648,15033630809),(1650,1089973376687440038),(1652,12885827631),(1653,8892344075503443116185),(1654,1085491219280551951),(1655,1071984816164249742),(1656,71939277603337694646222986),(1657,1049461873043996824),(1659,1022416083205062823),(1660,15503966383),(1663,106111530041441),(1664,1013430323420307610),(1665,837748699420811279),(1666,9150404794861318774800),(1667,123159866613912),(1668,106114214731921),(1669,1441218407722131481),(1670,9298280541963953766569),(1672,16443080872),(1673,1540282205959028763),(1674,6510092344),(1677,824256598545416326),(1680,73148498426729119549341864),(1681,1135033563760001095),(1682,16175194158),(1683,74962293209700666021634215),(1684,12282093703),(1685,8781487945385206186150),(1686,9187577558970112794791),(1687,1121530462668038296),(1688,9187577558970112794774),(1689,8302025739450220544153),(1692,16712007861),(1694,8191291231260732743815),(1695,133602945179814),(1696,981897980947726414),(1697,136347026006119),(1698,136354877808745),(1699,111230326025504734633918512),(1701,981870491076845706),(1702,75264524642109965081100456),(1703,1013430877135913114),(1705,66524816007216),(1706,62871780364736984255660168),(1707,71937949248595609076949127),(1708,1094498968963309715),(1709,8560262142083443261511),(1710,12618662943984819331160),(1711,15101190319),(1712,614090803816416128957213434024),(1713,842273747646120104),(1715,8302025739450220486801),(1717,224852074258438),(1718,8191345281055143190685),(1719,1837517581335461913),(1721,6899906535768945041562),(1722,71939314447281846440288422),(1723,133603213631623),(1724,842273747176317063),(1727,9187564047073665196177),(1728,16711819465),(1729,7674777890850203615367),(1730,9187491977930661314694),(1732,8781492450084345192587),(1733,8781474434036232544391),(1735,1288072928097067037),(1739,127005875388591),(1741,71939609680759267473563782),(1742,68727597850716),(1745,123708011577497),(1746,1396179110363332663),(1748,1004423126850265222),(1749,70374851567630),(1752,9664061455),(1753,9335137999663945965744),(1754,10469466139),(1757,9150620988537844391975),(1760,76473745663672971955609752),(1762,1504258905692782639),(1763,8781447412438468468878),(1766,927843788289736751),(1767,1441222253865263129),(1768,1008919572671488015),(1769,9187523497083960484006),(1770,76171514199768712946778284),(1771,15828396409512551776344),(1772,1080990361922953287),(1773,6752269527285920596103),(1774,30790016974874),(1775,265743168031834141),(1776,1504328724748296206),(1777,126447528566823),(1778,8302034753246343700633),(1779,8892402596457726746766),(1780,1013431426757140633),(1782,1099011913835569335),(1784,1504258905759932430),(1786,932338592696614958),(1788,1288142755609149518),(1789,131951059410991),(1790,98967926202513),(1791,1837537373954220104),(1792,100616455266439),(1793,127005875183751),(1794,614090803816416128956676489358),(1796,842273747176325286),(1797,8523395675534191108231),(1798,70373106638865),(1799,8781582520977380950155),(1800,11879292993),(1801,8781474434586323828871),(1802,8781582524825738797191),(1803,62870636581023926715531400),(1805,2176950012070290743302),(1807,136905574064281),(1808,8302034751044568981649),(1809,22952960088),(1810,623997044324446744170179715276),(1811,15973703887),(1813,1094498968896159890),(1814,170435509936178),(1815,1013430325634900122),(1816,16175055023),(1817,1089994819580321997),(1818,792729753094307879),(1819,32438411804686),(1820,65288709594695068021751942),(1821,12618572865941468323928),(1823,136904835883177),(1824,1139547611231707305),(1825,16309305525),(1826,8302034753247350784207),(1827,517946396499173405),(1828,20871577670),(1829,837748700830187535),(1830,1013430877135978650),(1831,1918682085339187970058),(1832,9187564039927511089312),(1833,1013431976714248337),(1835,70374045990929),(1836,1558308699096301594),(1837,13209463093723271061542),(1838,2176963526717933445159),(1839,28790423634),(1840,75264524615086169770238112),(1841,222654258888719),(1842,950361788171845811),(1843,1085494517749383337),(1844,15503941839),(1845,8590655570),(1847,74961887318280646809354337),(1849,76171514204273412018692263),(1850,100615582834826),(1851,927843781712404495),(1852,68727060570159),(1853,8302034753246813847705),(1854,1288079526509109295),(1855,9187491979034602627275),(1857,1139534415615631505),(1860,7637789816663504404615),(1862,1121515067961409708),(1864,136905372786861),(1865,837755302261776400),(1866,16643792985),(1868,70375254384713),(1869,157791126216754),(1870,238052857880624),(1872,539804728908916651923290013831),(1876,869293695404581009),(1877,1134990677303369817),(1879,8781492448434943303822),(1881,70374851321870),(1882,32946770737707701399781392),(1883,702640709861343247),(1885,133603213631638),(1886,134705812177063),(1887,106114953125934),(1889,8265145767050023076014),(1890,1288149352678817839),(1892,139104933027954),(1895,134702188167317),(1896,9335174031210079535316),(1897,1121523865665396945),(1898,1288168046524317820),(1899,1080983767806246939),(1900,9187559527530716823696),(1903,8590680123),(1904,8191345281055344517259),(1906,1013431975439179921),(1907,1292583126337929242),(1908,1089998115900416169),(1910,66801232157986431163744398),(1911,119859250954368),(1912,113259362385967),(1913,8302034752697594937544),(1914,1288149354021339183),(1915,8966117539901095977166),(1916,1139534415682281617),(1919,113261375783040),(1920,1103514962096447634),(1921,10469728283),(1922,927825094242934862),(1923,93700237067378960164601903),(1925,1040445325121503367),(1926,29058621469),(1929,918831641232777354),(1930,981886983817609243),(1931,515044717463179285298995609736),(1932,73450545576341419756994760),(1933,93693927988166277892268075),(1934,623997044361407791257596911796),(1938,138555110064257),(1939,136355549028477),(1940,981863892194639951),(1941,8043708259924848934971),(1942,50583642456123),(1943,1134986279256711183),(1944,11677589519),(1945,9187491980683265974429),(1947,16644055165),(1948,8855419053355559501905),(1949,106114617417881),(1950,40047821158503172170563767647501410476),(1951,8302034751047320739985),(1952,11611144321),(1954,68010194907122952981561548),(1956,9335065933272942092441),(1957,16644964481),(1959,9150449853946866901047),(1960,172629432950834),(1961,1121530462869029036),(1962,1558331241366511698),(1963,26391433494545),(1964,1288165843339771995),(1965,9187577550721627865222),(1967,8486322008206566809616),(1969,7969754636150751002769),(1970,1504246261309030447),(1972,136903694581928),(1975,62129319829521),(1976,12885549103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244e3cb86570f25 0x1bd637a8b710ed5 0x33145128d591721 0x1e5c0578842944b) (w 0x1bd452b8659015f 0x146c54b876b032a 0x1ea232cc1130522 0x2bc569847b06aa)) (q (w 0x2640bf86a10e26 0x38c453d87d10906 0x289421b86591dee 0x2aac37a8a570a9e) (w 0xf140c9818d032a 0xa4428d876b0226 0x107c7a240af952e 0x196617a851b162a))) (q (q (w 0x191c43f86e105a1 0x69c1dc88f719a6 0x19642b1842f19ae 0xc842a1831d13f2) (w 0x2cc08983c505ea 0x2a5c148851b0ed6 0x63463940af815e 0x1bd6219877e85eb)) (q (w 0x226c17acbfd05e9 0x44c79486f5011a 0xa440ca818d015e 0x83e0e1820e8deb) (w 0x1e5a3b5c2b70de9 0x23ea43fc7990c9e 0x16ac41e83550e36 0x1c6e09a81130c9a)))) (q (q (q (w 0x19344ac85ab119d 0x226e089879b092a 0x19344ac85ab04f1 0x226c38d87a5092a) (w 0x2bc41342798226 0x1f442e4820e8e37 0x15c18787f703da 0x56c1f888b500de)) (q (w 0xd5c3c8883d193e 0x2b4c4ac834f06aa 0x1c4c3518113092a 0x14dc3d581350d42) (w 0x1dac13c871b05ea 0x2bc0c9818d032a 0x6343e181130522 0x212c32b88470522))) (q (q (w 0x70c1df405792ea 0x25c418e81a70476 0x1bd448985af04c6 0x21404c808d0f02) (w 0x44c0ca876b00ae 0x29b42b140578522 0x232c43f41ed80ae 0x7b408986b7011e)) (q (w 0x1f42107c057118e 0x21fc047820b1736 0x7b4089820f0642 0x2c643e8420f810a) (w 0x244c792808f063a 0x15c08981ed041e 0x1e646608a9883db 0xc6c18e808d0f16))))) (q (q (q (q (w 0x1f4466980af034e 0x7b408983c518b6 0x316c3e889a900ae 0x192c0428113078a) (w 0x15c1ba81ed0166 0x27d2059c1131e62 0x8fc62641ed80ae 0x2cc198834112aa)) (q (w 0x2fe402b81ed0d6e 0x232c15b8057118e 0x2b8c02b81ed118e 0x7b60f68057118e) (w 0x2cc1878f2512e9 0x10f47aa420f83da 0x2cc793897484f3 0x2c143c840b383da))) (q (q (w 0x15c3fb81591cae 0x2bc10780b3109a 0xa460f68f4b0226 0x3c943cc8c1b1cad) (w 0x7b405781130646 0x2be14880b3041e 0xc6c0578a4d1d51 0x1e6202bc0570522)) (q (w 0x44c41d81951ede 0xc84057c6510cba 0xc3c67240b39e82 0x18c435981a703be) (w 0x15c4ac8483174a 0x68c19f805683db 0x44c1aa81ec841f 0xaf465b895483db)))) (q (q (q (w 0x7b4057855d11ae 0x57c02b85530166 0xbdc2448114815f 0x67c07886d10686) (w 0x1c40398c530cd2 0x3c6328884c8167 0x16140ad8d4f1049 0x47c0aa84830a76)) (q (w 0x69c14f8c2d0d66 0x44c16882d719ca 0x6dc3e8415b80ae 0x6a40d3822b0523) (w 0x1e3c1fd8de08457 0x33940d3811f0b0a 0x1a8c47287070456 0x15c089817f061e))) (q (q (w 0xbd647980568457 0x8ac0ad82490521 0x25cc1fd8a2b0712 0x66408982f50f1e) (w 0xc3c17a415b861e 0x56c4a681999062 0x56e0d3865d00ae 0x69c0ad81950331)) (q (w 0x83a0adc31d0cba 0xc740d3819985ea 0x56c2ae820f8682 0x2bc0af805701e2) (w 0x452115c32101e3 0xa1c15586731ade 0x3ce079813305fe 0x1ffc02581811865)))))) (q (q (q (q (q (w 0x1cc03780b301e6 0x239405d80b9005a 0xd3c36c868f0d0e 0x1a7c35086a306ae) (w 0xfec474817f1276 0x25340ca87b30f32 0x3d04115883b108a 0xcd416080af01e2)) (q (w 0x197402b86190226 0x8d42db402d8ca2 0xc694864d03fe 0x3943028f5b0aee) (w 0xf1416882d719ca 0xc740d382f50226 0x18b2037c0570642 0x316c1484073857a))) (q (q (w 0x44c1e2819500de 0x65479740af8332 0x28045af40b39076 0x305c2d98b010173) (w 0x2e9459e8d2d1b2e 0x316c0d387d10c1e 0x44c1e28195015e 0x370456140af80ae)) (q (w 0xc7460f81a70a9e 0x1f3c3c6818f04c2 0x15c0898099011a 0x44c0598321015e) (w 0xaf46968f3081e3 0x3d0410788d712aa 0x197402b811301e2 0xc3c05940f18ca2)))) (q (q (q (w 0x194401680f10aba 0x57c02b81130cba 0xb5c08d8cf2805b 0x153c359811f17ba) (w 0x69c17a8ac3036e 0x2ec2059c0570642 0xbd4078c113078a 0xb6016884681e7)) (q (w 0x1f120c0c67b1105 0xc6c115c7cb0ca2 0x3d040ed820f034e 0xb402b855d0682) (w 0x6fc0f687c0850f 0x44c3bf808d034e 0xb40c687cb063a 0xc8414381950ca2))) (q (q (w 0xa1c016818d0f96 0xc8c3df41ed8ca2 0xb432e81ed18ee 0x6341918c7683db) (w 0xb414381ed0f8a 0xc8407981a683db 0x1f12079c0570096 0xc6c24187bf0eb6)) (q (w 0xb408980f3174a 0x15c0f68c77052a 0xa5c5008cdc81e7 0xf140d18ba5167a) (w 0x15c16b82d10226 0x83c07980b3050f 0x7b40258c770642 0xd540ad40f380ae))))) (q (q (q (q (w 0x83c05783fb1276 0xc8462487c50efe 0x12c01681130646 0x2be079805703da) (w 0x348c3fd870508fd 0x19443cc8845011e 0x17a42b68847078a 0x9f431587d10906)) (q (w 0xb4408981e319a6 0x33940c688b90682 0xb4057822b0636 0x15c0f6804b01e6) (w 0x23c7a081a6811f 0x2bc115818d0636 0x44a016c02d01e6 0x255469687d10132))) (q (q (w 0xd0410881a7057a 0x34b43e8890500ae 0x69c4aa81a9057a 0x15c1a0823f0422) (w 0x288441e408f805a 0x17a42b681130906 0x189416881e30c56 0x23c13e834103b6)) (q (w 0x31ca047c02d00ae 0x2264562867b0266 0x23c016818d0226 0x1e147b787f4815f) (w 0x23c0ca8113015e 0x23c0c6802d0eca 0x1a8c47387d0815f 0x126c63581a90386)))) (q (q (q (w 0x6343e18113011a 0x1fdc42380af011e 0x1a8c47280e881e7 0x70c3e88c5b18d6) (w 0x1dfc3c2849b0352 0x44c1e280af01e6 0x2be047818d032a 0x15c05784d10095)) (q (w 0x3614197864c81e7 0x77c31882d30a6a 0x2fe46bc814b1972 0x12c079830b0612) (w 0x23e02b808f015e 0x77c31885351761 0xc7419081a7036e 0x23c187834100de))) (q (q (w 0x1be08983c500ae 0x15c0cc8b3d1291 0x23c037830f015f 0x70c14381a680df) (w 0xbd40d340f38642 0x1bc18e830f0642 0x19ec6c7406f811e 0x7843df87f31132)) (q (w 0x1bc191802d0fa2 0xc3c0598113061e 0x23e0378341063a 0x23c057819901e5) (w 0xc3c037802d15ca 0x2be0378574811f 0x305c02585c3181d 0x15c0e185b31b2e))))))) (q (q (q (q (q (q (w 0x29f446f862a8167 0x23c78e8ac30572 0x12c16880af0166 0x245c63840f380ae) (w 0x3cc35d804b1a52 0x2402b80af0166 0x3ce16882d701ca 0x153c07981c11901)) (q (w 0x32e20adc0af0166 0x32dc047815b057a 0x2bc07980570166 0x3aac35e895a8167) (w 0x1bc41940f39102 0x6662ff8de082b7 0xb40ad83c5191e 0x56e3c88113011a))) (q (q (w 0x3c20f6c30b0775 0x12c0f6806f0726 0xdec25540f180ae 0xdfc31880470196) (w 0x69c303823300ee 0x6dc15e8f1d1472 0xc047806f196e 0x63c059809d01e2)) (q (w 0x56c02b82610682 0x8d40fa8330808f 0xd040c4804712aa 0x2cc0478261013a) (w 0x1efa023c0f102b6 0x22e41408189158e 0x1de3f9805705a2 0x7320c4cb2b0661)))) (q (q (q (w 0x1f440f0807710e6 0xb40ad80f1008e 0x2cc001808f00de 0x2c0405c8a7c808f) (w 0x16cc5d08255122e 0xb4416b80af183e 0x11c02b8113078a 0x1dc0e18ae480ef)) (q (w 0xb6037802d008e 0x3332023c39900ad 0x1be02b802d0b72 0x78203bce911ba9) (w 0x1be03788330ca6 0x1bc3e8861b1c61 0x2b644f4406f805a 0x8642ec853d011f))) (q (q (w 0x1bc15a82a7034e 0x98c1a080470b5e 0x1c68d8057005a 0x16bc3b38a3f015a) (w 0x25340168113078a 0x11e02b8d2900de 0x15a057c19514d9 0x44a059c02d0216)) (q (w 0x1f4402b804918be 0xb403780b304c6 0xb40238b9a8173 0xf1477840f18416) (w 0x44c19880f10fa2 0x63402480af01de 0xad4016806f0166 0xc2c0a540af80ae))))) (q (q (q (q (w 0x2bc02b802d01de 0x1de2d58076815f 0x3614198832f0bb5 0x18c469c8bb90a7a) (w 0x2cc0c6802d01de 0xb4401180b900de 0x2ce02b80af05a6 0x8e47ad800703fd)) (q (w 0x69c2d78047057a 0x2cc2c48b6517f2 0x8c05c806f005a 0x15c05782d305a2) (w 0x6840788a68808f 0x2e40578077008e 0xb602b802d01de 0x176420f89d1011d))) (q (q (w 0x1df2023c2190422 0x1dbc122878d134e 0x19344cf807b0852 0x17641f580bf0c0e) (w 0x1f4402382190422 0x3a440d081a51a42 0x2f747614057805a 0x2314413406f8a9e)) (q (w 0x1de42687911066 0x3484023806f0c99 0x18b474881a1034a 0x20ca023c58700ae) (w 0x1ec01680bf01e6 0x378440c4057862a 0x1f4462d89350e12 0x193402b84190856)))) (q (q (q (w 0xb42ec83eb008e 0x11e74882190422 0x21dc37184e71011 0x73469480cb0fa2) (w 0x2fc690804b03ba 0x85c10881a5005a 0x2fc73540578342 0x120c31385ed086e)) (q (w 0x2d5c196858717ae 0x3a440d0802d00ae 0x11c2e589f70c96 0x50c1f6838e80af) (w 0x1cd46f883d10d62 0x15642a682250362 0x20f440c83550aaa 0x2a3c17e80531066))) (q (q (w 0x1bc73b897480df 0x1924384867d0e76 0xb405f88990d52 0xa045ab87d10bbe) (w 0x15cc74881a114d2 0x1be02b80470b5a 0x23e44084431431 0x23c241812919c1)) (q (w 0x34a4065819d1066 0x6c18a81dd039a 0x15c0378d210096 0x2fc02385ad0b96) (w 0x85c10881a5005a 0x6e74881a114d2 0x10a426480771011 0xb444483eb10ba)))))) (q (q (q (q (q (w 0x192c318846f0bba 0x1f4410c82110bae 0x2ee4534862b0bd6 0x68474881a50036) (w 0x11c20f89d0808f 0x84400d86310bba 0x27dc556401b8432 0x27ec2c3855b0e8e)) (q (w 0x1814359811f14fe 0x69400d83171a42 0x86474882110342 0x21401684248037) (w 0x6e00d820b1736 0x123c75584db0f49 0x383a023c52b0a52 0x259c42340578b6a))) (q (q (w 0x12dc38e817c80df 0x2be0e18430811f 0x2ce3cf82f30ff9 0x1fba05cc2e910f5) (w 0x1fda078c8130282 0xb5a085c8270282 0x1840ae411383b6 0x26740fa823c8287)) (q (w 0x56e3258aea8297 0x50a0a5c64b0295 0x1c056414381d6 0x235408080ad800a) (w 0x57610881ca8203 0xb240d8c2ab01ad 0x1b1442341cb8596 0x20e44318bc0839b)))) (q (q (q (w 0x1f5a0eec941106a 0x86453f41e19e9e 0x83e1728a2883db 0x86612e864b17bd) (w 0x1dba115c08d1b55 0x78c2ea423384a6 0x202212ac64b0bb2 0x6744c84261839a)) (q (w 0x153c67b8bf684c7 0x96e12d81a10c96 0x29644ba813f154d 0xdd2143cedf158a) (w 0x5411d4295831e 0x1e2a00ac64b0032 0x16d43e842a7848a 0x133c61a84d2857b))) (q (q (w 0xbde1cb8b2485eb 0xcb616588f50901 0x36a198cdd91035 0x97c236433f8082) (w 0xe40b381288687 0x1bf20b3c271020e 0x1dba1bac3cb074a 0xfcc6ff437b91c6)) (q (w 0x19b21bfc5270a56 0x75c31e8bcf040e 0x393a1c7c33b0672 0xe4e17f82fd00a6) (w 0x34021ccc25f1535 0xeac277414f829e 0x142c213842c8777 0x1fc28e839e87a3))))) (q (q (q (q (w 0x3bca1cfc4211562 0xcfc47043f19666 0x141428681a31426 0x1b7c425433f8a12) (w 0x171a1f9c8090fc6 0x391c3ee441f9a86 0x15cc0158d5a8843 0x1c1c59d80bb0dce)) (q (w 0x94c1fd897b0d0e 0x4ac15d80da8057 0x143429685310a0a 0x4d40a087b68177) (w 0x271417688be81b7 0x214419c8b530df2 0x2d4c3e142bb8f8a 0xe2c15d85db047e))) (q (q (w 0xac3718439150e 0x1a8c34e808f125e 0xd9c54e808d0d3e 0x14bc26a864b0f22) (w 0x2db40a080bf0a5a 0x2ec01e83850a1a 0x14b41c28631141e 0x202447087f70176)) (q (w 0x23840208b228057 0xac18980bb0056 0x147466581a68057 0xac19f831d0a36) (w 0x56478a402b8a62 0x23e26a8acc8083 0xd5c25c834f193d 0x125434f88fb125e)))) (q (q (q (w 0x10f440e87af02f6 0x147401584d5011e 0x2ee79687fc811f 0x10dc15188f915a5) (w 0xa0415dc5f1061e 0x1fc42108ddf1056 0x20b432189e705d2 0x1f740d387a504fa)) (q (w 0xb1a210c02d0f7a 0x19dc7a887d705d2 0x1a7c35082810db2 0xaee01682a30576) (w 0xfe136803f17dd 0x1df43d686571cad 0x1b9a136c0db0576 0x2144046816306ae))) (q (q (w 0x9b43cb87c90f62 0x1a7c35186970e0e 0x36c507803f0546 0x190c32289e704aa) (w 0x13540d381d304fa 0xc84297831d0842 0x1424298852d0056 0xfe28d850d0a0a)) (q (w 0x23c42a843d0175 0x135413e89e701b6 0xac190831d0842 0x141428485310a5a) (w 0x69c01f851b0a1a 0x2b3201fc321063a 0x1354424843d1e06 0x23e28d88270a1a)))))))) (q (q (q (q (q (q (q (w 0x2fc28d8b231ddd 0x3bba05dc50d007e 0xfc0b1c0bf0a36 0x39c4f5426d8a1a) (w 0xaee6f681bf089e 0x1bb419c81451161 0x148c31a8ac50d52 0xfc01583e3017e)) (q (w 0x9b4556854f0576 0x2ec359851b0a0a 0xae321852d011e 0xfe3f382871055) (w 0xae13683130055 0x192c04280991361 0x2ee6548d66811f 0x10520a2c42b1acd))) (q (q (w 0x27a412a426d892a 0x1047a58ac4850f 0xc8432081a7050e 0xc7428d86050c16) (w 0x2574733428782c6 0x2e547a542bb84de 0x1f4404c86e90576 0x240428d804104b6)) (q (w 0xb4480854f005a 0xc741438a23034e 0x96e507802b02c6 0xa1e34f86d9135d) (w 0x1a843898a4b1489 0x209c0bd828d087a 0x283c28d80411092 0xb43f1825b0aa2)))) (q (q (q (w 0x24d20b1c7f702c6 0x96e33d87e3005a 0x1e2c0428bc5168d 0x2b3c361817f0fa2) (w 0x192c07881410fba 0x5ec0b1851b0a3a 0x2754425425b84b6 0x270c3ba886b0f56)) (q (w 0x288c0f685f50577 0xc8c05f825b0056 0x2fc15d441582c6 0x27641d0866e8577) (w 0x15bc30185810eaa 0x11f41a6836b08ba 0x17c42a784370902 0x6a415d85f51202))) (q (q (w 0x296416482810506 0xb0432586351386 0x1c5c35486cd0bbe 0x240215dc0bf1132) (w 0xb0415d86051c82 0xc941918415034e 0xaee12d81630056 0xa34141803f1039)) (q (w 0xfe05f82c114b2 0x146c12d82bb1386 0xa0e0b183230a3a 0x202420ac2e30f5d) (w 0xb8c40144219852 0x1d3c21084258f4a 0x146c28e8a51007e 0x58c19182bb04b6))))) (q (q (q (q (w 0x2e7420a44218bea 0xfc38b8425101a 0x108431684831132 0xaec1418323017e) (w 0x58c28d851d04b6 0xc8c0b1403f8fee 0x76c010856e84b7 0x324068854f03c6)) (q (w 0xd241dc83c1155a 0x5142d34021868a 0x147432586410042 0xc9c0c3802b0a36) (w 0x8601f803b02c6 0xe7c06480650785 0x2a4c05d8ca900fe 0x61c015851b0042))) (q (q (w 0x8601f803b02c6 0x1fe4414822b0f25 0x2fc6d540bb817e 0x8ae4ee87ec81a3) (w 0x8ac06889dd1005 0x371c3e840d1811a 0x5e40428099011e 0x50433d868303d2)) (q (w 0x3443c2878b1132 0x283c05f864b0176 0x284a05dc25b0a36 0xac2a482550b42) (w 0x3460b1803f030e 0x159c79e858b0fa1 0xfac05f808d0332 0x35043c885cd0ba2)))) (q (q (q (w 0x2ec06889e91526 0x147432581a70042 0xc9c12d80bf0a36 0x2fc6a0402182c6) (w 0x8ae05f8f2a8177 0xf3c1e6845515bd 0x34404689e902fa 0x2ec11587f10f0a)) (q (w 0x2264384867b0a3a 0x51412d80bf0a36 0x840158b91007e 0x2ec1f580d08177) (w 0x2ee0b18327034e 0x1c5c2118a910ef1 0xee42a484831132 0x184c4d689d9068a))) (q (q (w 0xfc0c3802b0c96 0x2ec50780bf02c6 0x842a8825b0a36 0x15247b1842e8043) (w 0xd1c1a4849d01fe 0x61c015851d0042 0x69c05d8163007e 0x58a010c163064e)) (q (w 0x33bc3e840bb864a 0x3784042809901a3 0x15241f58a710c62 0x226438481a7094a) (w 0x96c05f864b141e 0x61c01580bb0042 0x860b18327007e 0x32141988b3b0f1d)))))) (q (q (q (q (q (w 0xc64010402b86aa 0x2ee04280d0807f 0x19ec3258975159e 0x146c05b40d19132) (w 0x29bc2a7403f807e 0x84187803e816f 0x1f1404c8eb28043 0x9ea01fc0bf1052)) (q (w 0x3da0a2c2130192 0x122c2754163913a 0x24da115c52913c6 0x18da12dc34b134a) (w 0x1234440427b8ca6 0x3561b880d48507 0x353215dcee513a5 0x47608e8cc303b6))) (q (q (w 0xdc620d84190f99 0x1df216ccd6305b1 0x104c2a0439f8ad6 0x349c11d43b98946) (w 0x16c45c643c18b5e 0x10860168808882b 0x230a211c5b114ed 0x212c3d5883305e6)) (q (w 0x34f41f5841919a2 0xa4c13f82cf020e 0x7cc01680bf0346 0x2a411d823f16ba) (w 0x10a60e0804b0b6a 0x351a218c303059d 0x1d0c2188d3d07d6 0x69c12f884710ee)))) (q (q (q (w 0x7cc01680bf0852 0x2a411d823f16ba 0x5d42a884230b6a 0x147c0e0804b078a) (w 0x1aa43bd87908853 0x10a43e8802d017e 0x32645c244298842 0x276221cc851106a)) (q (w 0x20c2221c41d0822 0x21dc3ae88811846 0x11745c78cd088bb 0x17d423784770872) (w 0x108c20d83eb0886 0x2fc28f81750aa2 0x2b9c44783c5005a 0x105c20e84110e8e))) (q (q (w 0x11ac5c780f28823 0x14ac24184c91ada 0xb405f88991182 0x49c23b862e81e7) (w 0x164467081070062 0x107a221c4830d0a 0xa40e087d1048e 0x10e466881070062)) (q (w 0x14ac43b87430886 0xb405f88991182 0x28c07983d3107a 0x107420d888f082e) (w 0x5d42a8842307d6 0x106c41983c50a3e 0x106c208883302da 0x3ce01680bf07d6))))) (q (q (q (q (w 0x1f420b6c9c905ad 0x97416c43d3839a 0x70411d8eaf1a7a 0x30dc05183d30b6a) (w 0x108421480f30a3e 0xb6628f8c3681e7 0x10461f0802502d9 0x86e4e68af70435)) (q (w 0xe7220bc5b51c25 0xc52e85d90b4a 0xdf4750441f8b5a 0x1e3a214c003068a) (w 0x266c3cc44438ef6 0x10c222ec78b0f2e 0x7045ae8885004a 0x10c607980030152))) (q (q (w 0x5b6208801d02d9 0x108447180bf1d39 0xb405f84310d52 0x22644408dd68823) (w 0x104661b84108863 0x1e2c3be88af0f19 0x1aa40458c0488db 0x1f44122802d017e)) (q (w 0x1ec01680bf08da 0x3cc21082d70382 0x12a237c4110a3a 0x1542237c46f0046) (w 0x2102244c4231aee 0x1ec44c846d0cf6 0x147401680bf0fa2 0x211a24dc0f30822)))) (q (q (q (w 0x11b446088a31966 0xa4c01680bf1132 0x8ec6688a9f1066 0x8c2236c64b0382) (w 0x2d740f9846d020e 0x11bc24d80a90382 0x8c6208851d01e6 0x104641c886d1069)) (q (w 0x3cc002829d1941 0x20e410687a688db 0x334444084391062 0x2fc1f5841d0836) (w 0x1f441188421005a 0x1e9c1798410841b 0x1bb468544119072 0x22bc416446f8d52))) (q (q (w 0xb405f842108de 0x1b143d6446f81e6 0x3344210841108de 0x1ea417989fc8823) (w 0x1044421883f1062 0x1ea2208c42119a2 0x11be421883f112a 0xb405f82f30ed9)) (q (w 0x20b225bc4210937 0x134642a84b9973a 0xd441d485f90811 0x91c4e78cbf0ebe) (w 0x1e943d787ad173e 0x1c5c05a84d1096e 0x21dc3ae8743126a 0x11bc11884110a46))))))) (q (q (q (q (q (q (w 0x2fc07986a90dda 0x102621083c5005a 0x91c4e78eb5197d 0x12543d68491090e) (w 0x139e362885089a3 0x1084237840909a2 0x1d0c35486ed016a 0xb405f83c510ee)) (q (w 0x1f4411884110a46 0x4d43cd440988da 0xe244e38e590316 0x28c28e86f3136a) (w 0x104607987a50462 0xd441d384d70815 0x1e9c5cf88811432 0x1c5c390841119a2))) (q (q (w 0x1e943d487af126a 0x2d401680bf078a 0x2d62dc80f30462 0x2d21a8c0bf0ed9) (w 0x2732205c4210936 0x147437989b5188e 0x8c405180f30006 0x22bc41c44118b5a)) (q (w 0x2d4208840b105a 0xb405f820d0812 0x385a05ac46d01e6 0xb3c149821b15ee) (w 0x9c4da8031020e 0x16b4051841d07ce 0x83605a807b0462 0x1bcc2b587251e2d)))) (q (q (q (w 0x1074106851d0322 0x2d401880a30006 0x9cc067420d8462 0x290a10dc41b0322) (w 0x2d0c0148b8308e2 0x51413b81db1bb6 0xc410d8107019e 0x10820a2c02d0146)) (q (w 0x9de01680bf12d2 0x86c03d893902d9 0x32c10b80a30062 0x8340a2818304ee) (w 0x2d411880a30062 0xfac3628438828b 0xc4106821b028a 0x8c40518421016a))) (q (q (w 0x382205ac4890fa2 0x7042da8bc51d5e 0x2d611880a3016a 0x49c0c18ecf0c59) (w 0x3b0c44541458252 0x51425284a7093e 0x2fac11880310146 0x1c5408382d30006)) (q (w 0xc5c7394145816a 0x51413bc5ad041b 0x12c1698293034e 0x8c437581071aee) (w 0x9da0a2c0b50d0a 0x29a40258d791aee 0x83213bc0b50d0a 0x183465b420d9afe))))) (q (q (q (q (w 0x147403e42cf9ce6 0xb3c20e8af7083e 0x9dc00c80a3041a 0x12c5348d790526) (w 0x8c4079802d1aee 0x1f60a280b50d0a 0x2d403e81c70095 0x1f40e0804a80fb)) (q (w 0x16d424c807d816a 0x213205ac0030382 0x4840cd40f39542 0x51611f89c10146) (w 0xe14138816f0251 0x2cd4083834b0a32 0x18b423b834a82df 0x20dc59a81271b02))) (q (q (w 0x2d403d81070ee2 0x9c0de81c7003e 0x1da093ce010032 0x223c1a583b70992) (w 0x1f441f583d71b02 0x108447180f280ef 0x2c3c0a280f28337 0xb40cd87250306)) (q (w 0xec43e8807d0842 0xd1449e8631076a 0x1dc0b68019003e 0xae425e8cb90c0e) (w 0x71c2d68cb719aa 0x6f4093810705a6 0x1ec210807d1c02 0x5bc2664019816a)))) (q (q (q (w 0xd2c1ce863102ce 0x1dc0b68019166a 0xae425e8cb90c0e 0x16b41698cb719aa) (w 0x38040e381bd024e 0x14210810700f6 0x6605a807d0006 0x7e09687731699)) (q (w 0x1eac419848f198d 0x10a400f84cd09aa 0x18c4316893d19aa 0x1f4210802d017e) (w 0xa0469480190c96 0x7e2d880b514d2 0x1de41a8e791075 0x4b43628a8f0ff1))) (q (q (w 0x18ac1ce8cd5099a 0xc6c083811b06 0x24f461e41278502 0xd1409341458956) (w 0x12f403b8a1909aa 0x5141c0862b0572 0x34a4534801f0906 0x1f4210802d017e)) (q (w 0x16c432580b50fa2 0x5ea00fc0190b5a 0x49e1758bd10af6 0x516423824701e5) (w 0x68c0de8ce51b82 0x16c42d6854f003e 0x2d43e8807d0842 0x344c3f8401f8032)))))) (q (q (q (q (q (w 0x1c541f3851f158a 0x228c1f587850146 0x1fcc45e8cc71102 0x6421080bf0ff2) (w 0x24d44608717003e 0x5ea00fc07d005a 0x49c3d6416786de 0x1aa437686c50ede)) (q (w 0x64210800b003e 0x2d43e889350cf6 0x105200fc02d017e 0x3b0c31641278afa) (w 0x2a7c1ce85e90692 0xfac4c083e10a3e 0x108c2c185730a2a 0x1084123835f082a))) (q (q (w 0x148c05a87d10006 0x66e093884682df 0x297c21a80a307d1 0x642558349073a) (w 0x160c1af85b10006 0x8360938e69082a 0xcec371869d1d89 0x2fc69887d111c6)) (q (w 0xb4734807d0842 0x2eb47058627024e 0x260400e8415041a 0x66a106c20d175a) (w 0x5be694848302de 0x20d460e86791075 0xe741f083eb02de 0x12ac3e881690692)))) (q (q (q (w 0x147470184991a52 0x15cc2c185b1041a 0x39a4210807d082a 0xd7c0e38003024e) (w 0xb442f4862c824f 0x15440938423038e 0x62c1e841278846 0x2b1433d80411d8a)) (q (w 0x3a220b4c0bf126a 0xb40b4416f8006 0x5a60b787d10a3a 0x66e11f841711c5) (w 0x5b629f8e7f02d9 0xb405f876f0841 0x357c31d81f0841b 0x21dc3b4862d0bea))) (q (q (w 0x1354106802d017e 0x274403e816909ee 0x5b403e816909ea 0x5b603e81690a3a) (w 0x106c0cd80a911c5 0x5b6210820d02da 0x26f44a2840d1c49 0x5a40b685ad1666)) (q (w 0x30920b4c12700fa 0x7413a82d51b82 0x26d43ca821512a2 0xd2c12d835d0b0e) (w 0x1f4016800516fe 0x1ddc0b48019016a 0x49c2d6851f0a9e 0x18ac19287d482db))))) (q (q (q (q (w 0x18343788465198a 0x1f400289450e8e 0x5b41a385ad0a3e 0x66e00e899882db) (w 0x2df42c4877105ae 0x16b40938a5d02da 0x69a093c0b50a3e 0x6e54f82970036)) (q (w 0x12aa0b6cedf105d 0x18b43158381172e 0x6f400d81f19e02 0x6403e8003000a) (w 0xf8454f812702d2 0x7c20dec7151a52 0x6403e8003000a 0xcaa0f8ca9f02d2))) (q (q (w 0x6c0d08589023e 0xf840de81f11a7e 0x1f401687151a52 0x38343be401b824e) (w 0x30743b74127891e 0xb405f8127037b 0x22040de4127883a 0x2d400c87d1024e)) (q (w 0x2fc00d83eb0842 0x7a00cc169005a 0x385200cc01902d2 0xe41c3401b8b6a) (w 0x39c75d401f86ba 0xe614e8a111c56 0x2f9a05accff017d 0x3be2093c003014e)))) (q (q (q (w 0x2843e841698042 0x21f42de86548143 0x10740cd41bd9542 0x1e44129880883e3) (w 0x85614b8e2a841b 0x8c65ba875908bd 0x5fc0bd80890af5 0x16f424b872c84b7)) (q (w 0xbac70d42718b76 0x9de246895284eb 0xa4e0bd82e911fd 0xa762a18a1513a1) (w 0x274a167c2dd033d 0x146c72884f51cc2 0x23945fd82288677 0x4aa114cc6b0d46))) (q (q (w 0x16bc6f3417382e6 0xe1617482c886bf 0x23b21c3c3f70d79 0x151a1d8c51d0326) (w 0x167a204c51d146e 0x77c695440b840e 0x10fc64a44118342 0x7040e18616882b)) (q (w 0x8ec5f983e68383 0x70c08744178bb6 0x107e4c1800700c6 0x105a1a8c33506a1) (w 0x14346f244178b5e 0x10a6179865a8847 0x32ca21ac4f90a85 0x10e66cb8c1f052e))))))))) (q (q (q (q (q (q (q (q (w 0x1db221fc2531541 0x117e3d080bf07c6 0x2462236c1c30095 0xbf2237c4d709b2) (w 0x87e1468c2f043e 0x12263c1808d0fb5 0x125e3cb808d103d 0x1f8a24cc4951095)) (q (w 0x1254416449b805a 0x11fc240843d0f4a 0x25d40998d02897b 0x13464ba8eb7158a) (w 0x6545d488dd1e95 0x22c40c87910836 0xa4a26bc0210132 0xa4e09982e91e36))) (q (q (w 0x19b42bd8acb02f1 0x6b40d5822503d6 0xb43e887e31cba 0x197405a41ab817e) (w 0x50404c89ec816b 0x147440c843d06aa 0x142a0d6c0b51066 0x1b1a0f5c50713d2)) (q (w 0x39440f587c3026e 0x28ec41e81af035a 0xa3419d8551104e 0x3bc0e880490bbe) (w 0x2fc01687e3043a 0x6b642380b51066 0x8446e86590fc1 0x19dc149422589ee)))) (q (q (q (w 0x6343e18a3d0d42 0x20cc05f802d0fc6 0x39241644293816a 0x295c41e81af06aa) (w 0x23743f088190906 0xb43f182e90526 0x2d44198021017e 0x1f8447085fc8527)) (q (w 0xa4c3d5819319d6 0x212c327884d0042 0x20cc05f87f7035a 0x2fa149c847016a) (w 0x1d84425433b861e 0xa4c19d884d0c9e 0x2d441980bf108e 0x6ae16e81aa8527))) (q (q (w 0x135c114896b144e 0x1eac3e187911bf6 0x8740c9818d032a 0xc3c3fb802d0fc6) (w 0xa4c2dc8651109a 0x8a605f80b51066 0x212407489431951 0xb43f1828d1cba)) (q (w 0x2ea405f830f0fee 0x842dc8f4b0452 0x20cc1498651109a 0x6ac16340e9816a) (w 0x19dc47280e90596 0x135c0bf86a10d46 0x1fdc01687e3043a 0xa4c328884d061e))))) (q (q (q (q (w 0x1eac05f80b51066 0x150c19f88d881d3 0x8a407484a502d2 0x19447a5884d0042) (w 0x2d441982930b72 0x2fa074c21d017e 0x2d441941ab8936 0x1fac32787e8816b)) (q (w 0x47c71f893e8453 0x2fc01682288527 0xb7627b8e4c8453 0x21fc0d7808b1125) (w 0x2fa114c0490452 0x3a405a82290682 0x154451d883c8453 0x2fc01681d10bbe))) (q (q (w 0x3cdc10e80b50452 0x4cc4688c6a83a3 0x74442642298116 0x74456880be83a3) (w 0x10641f241d1816a 0xc243fb433b8b5a 0x16e405f81a7035a 0x2fc0e8826904de)) (q (w 0x7462f98848835b 0x24c20d6c1ad056d 0x5ea134c1ad0042 0x9a405a426f850e) (w 0x8b435386be84d3 0x38dc52b8972845b 0xcfc52b87f4867f 0x8b40d581af0042)))) (q (q (q (w 0x2fc18783230132 0x6b405a826901d2 0x6b6010864c8357 0xbf2116cf191091) (w 0x7242b442698516 0x2ea4741829c8393 0x3d4a145c021032a 0x2f8214ec9270c0a)) (q (w 0x6ac0748785184e 0x1e4219fc0bf061e 0x3a419f87c30452 0x2fa074c0bf0646) (w 0x3d2c05a80e90516 0x3a60d589a30356 0x6ae29d86430c59 0x1f42114c4371cbd))) (q (q (w 0xa1c51e428b9abe 0x1f743de87f10082 0x18ca143c0bf005a 0x2343fd433f887a) (w 0x3a448a87d089af 0x136605f831d0642 0xa1a277cb71017d 0xc3c19181590db6)) (q (w 0x38d41964287817e 0x28341aa80ad086e 0x4b44b98c61163a 0x2c7c1ca81ff04de) (w 0xc3c19183211626 0x6ac2da85b3032a 0x1f4426c83410042 0x2fc0d6851301d2)))))) (q (q (q (q (q (w 0xa1c3028849051a 0x2b62fa86051092 0x21241de815904dd 0x191c07789d90646) (w 0x13641a080ad0356 0x2632056c0bf0042 0x2b4149829d01da 0xc74190802d09de)) (q (w 0x3d2a056c0bf061e 0x1f4401080ad1c62 0xb43f180b501d2 0x2fc18787f7017e) (w 0x268a076c2b7015b 0x1ab405f40ad815a 0x2d205fc0e90fa2 0x3b405680bf0092))) (q (q (w 0x2b65c388488093 0x2d6024876f1015 0x25c6b58e9909d5 0x33bc31840bf8092) (w 0x209c024843281d3 0x3272076c51b0f86 0x70c4b1823b1a7e 0x21404c87d11546)) (q (w 0x2eca077c51d0c96 0x3a6c0bf41ab8092 0x1f420ffc08510ca 0x29429042878686) (w 0x23c0bc429380f6 0x4b403388990cf6 0x14bc03a80ff02ee 0xa760248537141e)))) (q (q (q (w 0x1d0c2df85730e89 0x146c1f58877007e 0x387a01fc049141e 0x7d402e803b1702) (w 0xa7401f87d10472 0x10ac29b864b0682 0x184470f405d9952 0x10ac581803e856f)) (q (w 0x4aa18ecdfd0fa2 0x14dc061831d01fe 0x1f4218ec2b70a66 0x17401f809d813a) (w 0x32a418e8341053a 0x378201fc5370856 0x24bc1f587231192 0x146c44c870914a2))) (q (q (w 0x17602480210a3a 0x69a05ec0bd0255 0x3834400429d8e3e 0x1f4462d8de10f12) (w 0x17407f80bd053a 0x154457688990e12 0xd1c1f5864b1092 0x147466b850f056e)) (q (w 0x12429b83410a66 0x201a02ec53315b2 0x1aa43848df10886 0x18c205ec0491132) (w 0x335c02e85330ba6 0x124562405d8a3a 0x78c108827e856f 0x9fc6658d1084ff))))) (q (q (q (q (w 0x27a428d851d1c3e 0x9fe76981e300ba 0x15c218ec5e9157d 0x329418e85f3059a) (w 0x380c1b1816b020a 0x14dc299851d0c96 0x2c84195416b86fa 0x5ac2c88a810342)) (q (w 0xd0402e80210c2a 0xdf470f853704fe 0x2a7c490416b8e8a 0xae60d182b9057e) (w 0xdf415c89e902d5 0x14cc29b87451c3e 0x316c05e416b80ba 0x3e40878cab0fa2))) (q (q (w 0x3b40f2812b0252 0xfac28e864b0b22 0x360429b827f0682 0x14cc31889e9141e) (w 0x3bfa02ec05d02d6 0x12428e864b1956 0x4a400a8efe817b 0x14cc29b827f017a)) (q (w 0x38e200ac0490a3a 0x14dc0768015008a 0x1745388d8102d6 0x17fc1e740158a66) (w 0x4ac01d859080bb 0x2d1431684770c62 0x10ac29b85330042 0x3bba05ec015084e)))) (q (q (q (w 0x240718c7f02ee 0x30401f8c0f034e 0x11dc092812b0062 0x14dc29780210c2a) (w 0x2f4538851b002a 0xc602485331c3e 0x387c01886111951 0x181c6544031802a)) (q (w 0xc400a8e1f007f 0xc6024888c802b 0x373205ec31501d9 0x12462f40e38092) (w 0x5ae02488988253 0x214676829d0fa1 0x18b44f4861112ea 0x12429986310b12))) (q (q (w 0x8fc047897484ff 0x21946f0429d8092 0x1474325823b010a 0xa740f98ebc8573) (w 0x91c3e882b9141e 0x18b41f58031047e 0x283c29986310ae6 0x12444c87091012)) (q (w 0xa762a8827f108e 0x91c3f68e7d1005 0x226433d81670062 0xae602485730fa2) (w 0x50421e8c911cb1 0x24bc42487ed1006 0x19ec3ba871314a2 0x1fda18ec0491132))))))) (q (q (q (q (q (q (w 0x5ec4ba809704ea 0x81c44c867b0dc6 0x94443b87430b82 0x18c42b98a0f0062) (w 0x9d602483eb0a66 0x396402a828903dd 0x1e940a08301151e 0x87442482750f3e)) (q (w 0x294449786d90572 0x21dc3a185c1040e 0x283c018831d04a2 0xfac29986310ae6) (w 0xa7444c867b02ce 0x12428d801504fe 0x14cc31685370d4a 0xd0413e8af280ab))) (q (q (w 0x18b402a86090a6e 0x32a408041678a66 0x8dc11c855f0286 0x84418a820b0572) (w 0x14743258591034e 0x14bc1f580210a36 0x360431880150a6e 0x181c304827f141e)) (q (w 0x59c07685330c5a 0x3d9405d401580aa 0x1d0c384802b079e 0xfac32588771132) (w 0x16140b38a0f0ae6 0x9fc2998631002a 0x15200ac0490a3a 0x54299862d007e)))) (q (q (q (w 0xae0248f2a802b 0x11f201fc04912e9 0x15609d8a1f090e 0x15202ec04900b9) (w 0xe341c58179116a 0xf3c1e6834f06ae 0x2264389867b0e12 0x541f5884b0eea)) (q (w 0x2db40248791011a 0x1241194055941e 0x4066a288468177 0x147432585730ace) (w 0x50e02a842b002a 0xd5439c86930ab1 0x211c41e87750062 0x283c1f5864b0332))) (q (q (w 0x1240a180550856 0x1f4404c805c8063 0x221c0ef834d15aa 0x192c01885670b2a) (w 0x109c00a83eb0a3a 0xc602a842b141e 0x12427085990c6d 0x22d404983cc80bb)) (q (w 0x50e1ab834f193e 0xf320b3c13b0829 0x5e604c8f6515ba 0x3b41d180bd178d) (w 0x8ce018854f0aa2 0x8e617287671011 0x1de40058491143d 0x1241a683630796))))) (q (q (q (q (w 0x1d340e98bba84eb 0x15cc2ca85c10c42 0xb240d482750ade 0x59c0bc87d10472) (w 0x1c4c33d87090e42 0x212c3a1875d0cee 0x1f8c43b87751132 0x283c6548455084e)) (q (w 0xfac00a80550856 0xc42a7864b0a3a 0x3b7c3fb40158092 0x5411980318092) (w 0x10ac423851b104e 0x56010884d00aa 0x75c14682db0725 0xfe436486c282f3))) (q (q (w 0xa5c42442338092 0x9d614c88488473 0x212213ec6091091 0x17b4424427f8bde) (w 0xa5e2f888488513 0x212214cc8a71091 0x12419e429d8bd2 0xc06024852a8573)) (q (w 0x187a18ac0490a4d 0x124310431d8092 0xcf622388488657 0x114a1a0c5df08a1) (w 0x112c42443438bbe 0xe2e2f5884886c7 0x18e21c6c0490c79 0x12429443938092)))) (q (q (q (w 0xe8e024863a872b 0x21221dec6071091 0xa7c42442a18542 0xce60248338853f) (w 0x26ca1fcc91b1091 0x12451a44158bbe 0x10ae0248a18884f 0x2122219ca051091)) (q (w 0x12452c44438dee 0x112e0248a5a888f 0x2122228c5df1359 0x1243bc4453950a) (w 0x12464a1884888ab 0x21ea26cc04910ed 0x12435444eb8092 0x1416024877489df))) (q (q (w 0x2122283c0490c91 0x26dc42445098e96 0x144e54688488a17 0x2c4a28ac5df163d) (w 0x2ab442445198bbe 0x14a65a488488a4f 0x2122295c5df15f1 0x124175452d97ba)) (q (w 0x5260a4884885d7 0x2202297cc551091 0x2fd442445318092 0x4362ef810c8a67) (w 0x212229ac9271091 0x12443e453793ca 0x14f60248b108a77 0x21222a0cb211091)))))) (q (q (q (q (q (w 0x47c424454d9bda 0x15465a88848823f 0x373a2aacc111091 0x1acc424455b8092) (w 0x158e53988488abb 0x39ca2b3ce2b1091 0x177c71945698bbe 0x15d60248ede8adb)) (q (w 0x1a0a2bbc049148d 0x124706457b8092 0x162602488ae8b03 0x21222c5c0490ead) (w 0x1243a645999b82 0x16fe2ef8ac28b4b 0x10022e0c5df1ab9 0x356442444018092))) (q (q (w 0x171e2ef895e8b87 0x3ba22e4c0491cdd 0x177c4df45cb8bbe 0x3ae07588488ba3) (w 0x21222eac0491205 0x177c58e45db93e6 0x173e2ef85ce8bd3 0x21222f5c0491565)) (q (w 0x24fc42445ed9da2 0x17c672188488bdf 0x93a2f9c04916a5 0x124510424f8092) (w 0x17f60248ac88bf3 0x21222ffc0491d65 0x306442440ab8156 0x1816024866a8c07)))) (q (q (q (w 0x11a0fbc04903ed 0x5d442440478092 0x181e50e884882eb 0x21221fac3f51091) (w 0xcbc42446099d76 0x182e0248860865f 0x21220e7c1cf1091 0x177c17a460f96f6)) (q (w 0x7b60f6884885eb 0xdea0ccc0490331 0x124068437b8092 0x2e602480b881a3) (w 0x35021bfc04906fd 0x12411546118092 0xe3e024838e8457 0x10a1f9c04907e5))) (q (q (w 0x1240b640438092 0x85610a884882db 0xa920dec0490379 0x12411842a58bbe) (w 0xe601c88488463 0x10c602485df0861 0xa0a21cc4391091 0x12454142838092)) (q (w 0x12602484d08bbf 0x1e1a077c0ef1091 0xaec72944d19a0a 0x150c02a85488577) (w 0x184e03b880480ab 0x20e223ac18308e9 0x354c4254615916e 0x187e2fb832a8c37))))) (q (q (q (q (w 0x3812310c2e306a1 0x1e742f546258b66 0x208c246882c8c4f 0x18e604289888c6f) (w 0x132626484650a31 0x2e7428cc7130a09 0x284c0b985488c77 0x1fc0608d3282e7)) (q (w 0x5ca01ec03d17aa 0x30601d80c900fe 0x38820b9c281052d 0x4b415b42978316) (w 0x190e44884ee8c7b 0x3ccc5d68c3f00a9 0x332322c51d031a 0x9cc10d841b007a))) (q (q (w 0xfac2028558807b 0xd542828a2f0e72 0x16bc3e881af09aa 0x20f43a385a315f6) (w 0x16ac42588331032 0x168c1088afb0b5a 0x1332066c74709ee 0x11ea10dc55501d6)) (q (w 0x1c4c27582e5190a 0x101628b82738a0a 0x9cc20284831991 0x27dc10d84371096) (w 0x144c1df864b0b5a 0xc5c51185f50642 0x168c06682110582 0x202449683388437)))) (q (q (q (w 0x1cb2139c4ef0dda 0x15cc42588330a2e 0x1bc42eb83eb13d2 0x8442fa821b0b56) (w 0x168c28980cd1446 0x161c5d385dc819b 0x3b2427f821116d6 0x3362d180cd03da)) (q (w 0x10a10dcb390e8d 0x17743d3880505c6 0x120c42e8b35062a 0x1d1c2c384ff0436) (w 0x1ca42d184d509ee 0x28ca021c32109b2 0xa3413785e7025a 0x17d437883af0fee))) (q (q (w 0x161c5b585050ea2 0x288c06683170b46 0x10dc601421b8086 0xa3413785e7025a) (w 0x161c10d864b0fee 0x288c28287510bea 0x86e0668043062e 0x1f4440484c11411)) (q (w 0x1bb410d85d70b5e 0x288c108860d09de 0x10e19085a30086 0x86e3f681e106a1) (w 0xa344258f071011 0x1f4427786cd0436 0xc5c19082c1180e 0xae210dc0cd0086)))))))) (q (q (q (q (q (q (w 0x1f4442582e5043e 0x87e33e86cd0dda 0x9be601812d04dd 0x9bc28f81ff1351) (w 0x1d1c511845108d2 0x16ac10885a315f6 0xa3462780430436 0x17d419541ff819a)) (q (w 0x212c6d982e51446 0x15cc0ff821f0ec6 0x168c10d85ab0bae 0x202406680430422) (w 0x10e18b87f70642 0x1f42066c54f0acd 0x18543e441ff84b2 0x15a10dc53b0506))) (q (q (w 0xc5c3fb405783ea 0x26bc09b882683eb 0x10c0fa84ef0cfa 0x10aa021c3270f86) (w 0xc8413941379652 0x3b2409b883283eb 0x10c0fa81ed09aa 0x7d463781ec826f)) (q (w 0xd42021c043026e 0x7d6404813785ca 0x379a10fc59d0719 0x74212cc07b0526) (w 0xafc767810301c2 0x17d40b940e188ee 0x5ce6278c828207 0x313c1b9426f8386)))) (q (q (q (w 0xae64dc878c84e7 0x27f215fc2e50671 0x10d2190c2e5091a 0x17441a1432b8316) (w 0x11f21b9c3c502ea 0x223c1f043bf8a32 0x5047734405813e 0x1e2c3c28ec5086b)) (q (w 0x10d621a886688ef 0xf52260c8030fda 0xf5631686310716 0x334227fc041056d) (w 0x1c4c23e87d30836 0x5bc3e8803f0a0a 0x42400c807d0336 0x39d428f80e7086e))) (q (q (w 0x106c776853e8337 0x11f424187d319a2 0x7401f85050e26 0x1f4473a81090032) (w 0x10dc28f819b0b6a 0x106c29f419b81ce 0x11f47628cd10a3a 0x14140b587130cf6)) (q (w 0x6403e816f0fa2 0x32245f284370212 0x1f673a819b01ce 0x17e02f806902ed) (w 0x852034c0c30255 0x107c061c1a70a9e 0x192c5e2806900ae 0x1474616807b014e))))) (q (q (q (q (w 0x25fc33f892080af 0xd1c5f2800300ae 0x39c1a1844f08d6 0x1f428e8c2d00f6) (w 0x164c0ad80c280af 0xd1c4bf867f0872 0x30e16680cc80d3 0x1a40628063183e)) (q (w 0x2f941f080570c5a 0x39c1a1844f08d2 0x30b403d80a70c96 0x8f202bc07d0a3a) (w 0x15c03589630186 0x192c28e807b014e 0x39c1a1807d185a 0x208c21a87f280af))) (q (q (w 0x150c0c384fe80c7 0x304c31785c900c6 0x10dc37f89631356 0x32245f28c2d0006) (w 0xdcc2278469068e 0x1ac1c480e700ae 0x209a031c07d00ca 0x10434f892f0976)) (q (w 0x160426040698546 0x1a402f818308ee 0x10dc1c480630fa2 0x11ac6448c2d005a) (w 0x1f402b8373089e 0x1604404405f81ce 0xb43c889570fa2 0x1d431e817680c7)))) (q (q (q (w 0x17c27f80630306 0x113c235805706e6 0x39c03e8c2d1912 0x255c02487d080af) (w 0x17e1cb84050a3e 0x19342d884010c25 0x18e4ab87d1005a 0x18c253895707a9)) (q (w 0xbdc26784f90a06 0xcf444f805f029a 0xe5c0738373185a 0x17e03e80570a3e) (w 0x119c28f8ae9056d 0xe5c02f834100c7 0x15e073807d00ae 0x10dc02fcb5502d5))) (q (q (w 0x3582035c34d00d3 0x1ac02b407d8b96 0x106c0c8854880af 0x104c31e8b4e8187) (w 0x39ea062c51f07ae 0x3141f084bf0722 0x9428f80b11c4e 0x15c073810f003a)) (q (w 0x33650b8858818b 0x56e6dd848d1871 0x7a0bbc483077d 0xd2c07e81a703c6) (w 0x33c1c88f130426 0x46444783e10192 0x5c012800308d6 0x5dc095401f803a)))))) (q (q (q (q (w 0x5c0588437003e 0x5e02b80e7021e 0x7e425848d0c25 0x12343778a3d0f91) (w 0x17d437081dd1316 0x1d743e8801f13b2 0x1c5c23e867b09b2 0xada00fc43702d6)) (q (w 0x262c67480c998c6 0x7c31684150716 0xf8426384bf0722 0x16d43e885ad0006) (w 0x18c447401f8b62 0x46c0c1801f07ae 0x940588017031e 0x314073810f003a))) (q (q (w 0x3d5a00bc0571c4e 0x1e4441e81af0492 0x1f4400fc8470fc6 0x389c2d885b50b5a) (w 0xfca00bc01700ae 0x13641d883710dc6 0x1f441ce83e112fe 0x18e1a485b50c5a)) (q (w 0xf841f4851d12fd 0xc0588063073a 0x15c087801d004a 0x11a41a48c8917ca) (w 0x18e0738017089e 0x15bc062c54f0be1 0x97c2e98c9d019f 0xf8403d8cad16ba)))) (q (q (q (w 0x8c001839d161a 0x26f42d6801d004a 0x15c08780b100c6 0xd241a18c8917ca) (w 0x18e0738017089e 0x8c2d6825903e1 0x74012896c8233 0x43c00b844f0692)) (q (w 0xb2a00ec05701ce 0x1b3423e890902b6 0x5ac27782810e2e 0x18b43e8854f0a16) (w 0x33a08dc5b50b62 0x8646fe85290b2a 0x46c00e807b195a 0x11a403180c30232))) (w 0x32242278343068e 0x8c012801717ca 0x39c21b810f0162 0x1780ae))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(10,15101321425),(11,14161666199),(12,136903090692231),(13,932345739992227975),(15,1080990366621106223),(16,16980386015),(21,981897980947857467),(22,1581239),(23,5679728347962234942316563449118726),(24,1523803),(28,1017933375104016498),(30,68009715026031669142495374),(31,14),(32,119859250954267),(33,139104395567159),(35,12987642854854590472272),(36,102265051545647),(37,136901748514982),(40,100957481194278136622710854),(42,1013430876934242448),(43,116012369764503),(44,1080987069696835665),(46,563013732679770189),(47,671814),(52,1728582),(53,1728711),(55,175937967104047),(57,16711876789),(59,9298240000211928227887),(61,123160269013145),(62,5030631864864080928419142255894643),(64,544755278406032920444406988938),(71,1004399485336018959),(77,23575750664013640577925126),(78,79724190720046),(80,79724190687278),(85,571995099381985655736910594162),(86,842266599142613106),(87,69823805015482130440249478),(88,12215058583),(89,9150422813657874776121),(90,131954281152560),(91,1139547610560618683),(92,544999332492271641),(93,7583834129),(94,123710024933549),(95,3579087228497654145039),(96,557135888056761243597829972110),(98,15436521586),(99,589312355587743259894876323974),(100,131953878859888),(102,1135043460572610649),(104,128108071297103),(106,230281330858954635311359008774),(107,34456525915544701768908806),(109,102265051111451),(111,113256207753263),(112,1103506163989913714),(113,113262181187631),(116,9187550524177672118414),(117,124255217016946),(118,15101321372),(119,616563963332241358233769992207),(120,981897980947316763),(121,16911966256),(128,136355549855849),(129,115456573587507),(133,14631256091),(134,6899902034917157068915),(137,100617193595030),(142,75264524664630714949877934),(143,139104932921458),(144,4462667441652123926058495919726737),(147,8486434621845811880075),(148,647215),(155,8120705079),(161,100948663619085706065444935),(162,138554571759663),(163,1071953477867257895),(164,8191345281052122964082),(165,8228085622624029556878),(167,1013430325232271517),(168,8191340770307683311763),(169,986391134678147211),(172,119857236893723),(174,71939572589095693348847784),(177,25389360799403214108704774),(179,12766687287315840753683),(180,139103321661585),(181,428),(182,138553095847995),(183,932347389729431687),(185,8781690623860507983987),(186,999901933895303246),(187,1777746),(188,777461103686875206525452165166),(192,1932176194020802672),(196,76169447916702588174934161),(204,126449206550542),(207,222104838832168),(213,5301985306),(214,16980492513),(216,34456525938062699905761286),(222,563012082338594881),(224,8191178623677325320289),(228,71939646596776408078753966),(229,767557280882864818791282458630),(230,16106659887),(231,842273745229897842),(232,124258908258418),(240,9150449853955188408377),(245,75264524615086170910752925),(246,1139547609687761010),(247,1918668573440794230794),(250,12885893175),(251,1035907085038641168),(253,102266461077675),(254,122416357371930907249410129),(255,132503030833198),(258,2351296),(262,105562780868657),(263,1441220608355999799),(268,1004398935513636999),(269,9150593986733705797712),(271,1711436584052170797),(274,1139543211977171104),(275,11142297321521979711530),(276,28791431256),(277,15054128484547511722013),(278,68010268694097048326701170),(280,309521281802300122541683277873),(281,53332488609809),(284,100617462112370),(295,1747572585400901649),(298,1085497267535347881),(301,213874205220881),(304,16107700271),(305,4543735174600477716932271952494728),(307,106114483224721),(308,777444178356398158001060528134),(309,1085498365972947089),(310,124528251822921401642786841),(311,71939609590674630005276787),(312,2535600817008984088950525611352104),(313,8892371088303369560179),(314,102816485367922),(315,1585335796432117789),(316,1558331241366708315),(317,563013732344275036),(318,136905640812658),(319,134155586650226),(321,8120967248),(323,1121528812326428718),(324,134155586912370),(325,15101190190),(328,100616656707630),(329,8265145767595819016335),(330,106114617385105),(331,1013431976445845649),(332,842271545871089778),(333,19194560591),(334,134705409581170),(335,100617327632498),(336,102816350888050),(337,157244794028188),(338,950359589014364275),(339,8043428983966091583535),(342,289712425718690018831466881034),(347,26),(348,1008889889079107600),(349,1013431976647139473),(350,16040714286),(351,175929981149239),(359,14905225946975600705561),(364,16175030479),(366,1139534415481421978),(367,66526963572791),(373,175926222954521),(378,8191340768106445422707),(379,8191340770858311590027),(384,193520556769360),(394,193520556802136),(398,1693419988130267224),(400,544997683828891703),(405,8302034752697594519697),(406,369333656042749990),(407,1076463127560872050),(408,1080990368231456839),(411,1441187618577842201),(412,21475369016),(413,8892344075503846113422),(414,120410819158130),(415,63228026109981),(424,532536),(428,30830486416546749686562822),(431,1085463728604979342),(433,120410684416114),(438,891425031574052344718489354278),(439,1080983769819512859),(442,826972057088732343383112613958),(443,128108541304966),(445,131953073455169),(447,15054128499941815550031),(450,1396182408629633049),(451,563012082338488349),(453,134704335839346),(454,208915598770268),(455,14316384944987262648385),(457,208915598835820),(458,193520556802128),(460,1085490118025142441),(463,72846082666500015677177872),(465,208915598835804),(472,1013430876330533017),(476,68010268698597349083316377),(477,32946770778245046251094044),(478,136905641074802),(480,74962293209700666021634190),(488,9187491980680044454033),(489,16107552833),(492,1117012566838542363),(493,1121528812863652044),(495,224306882355276),(496,936862535504150670),(497,1116998272919207993),(503,1837530776011939919),(504,5050916747929738151449241551757512),(505,1441288233086795824),(506,1099002568859426930),(508,1121515066015146098),(512,9150666050929243381857),(513,8781582520977380917383),(514,7822351843439678726283),(516,71939388297313485944258702),(517,4132561606655254863912),(518,8781686130709798445261),(520,8781699620065317871785),(523,596754201993319784273983955086),(528,1499200),(529,9335065933272472330393),(530,8043645190834743615543),(531,53332220182598),(532,8120705049),(533,6510313560),(534,9187491980682728808593),(536,1008926171016659024),(537,8338928240844812271730),(543,68727060570129),(545,9298276030116244635762),(547,3758546994),(549,66524144877593),(550,102262299353139),(552,9335169523761758765171),(553,1121511768218574962),(554,720966),(556,28110587807869520008265734),(558,916151800548384049514617913360),(559,1116998272919207960),(560,1121528813869990040),(566,1121523313359118511),(567,1747449987975569480),(569,12618554831199376441398),(570,542279700448223087761007190156),(572,73752592536779443454320793),(580,927841588460568591),(584,1139542662221308018),(587,1117005966950203407),(588,16643727385),(589,1581110),(603,12281913369),(604,12618689958979742621784),(606,12618689958981890105414),(612,8191345281056149946483),(616,9150449851753615007760),(619,1504264404861575185),(620,413),(625,85770296336475),(627,1117024657036812335),(629,66528238829624),(631,432),(632,37480131907821365445066780),(637,1139547611030315221),(639,14631256220),(642,420),(643,424),(644,124259646742642),(645,124259109585010),(647,136905372663977),(648,1085481323140030609),(650,67103500542409231851683955),(659,1099002568523808882),(660,136903694655602),(661,9335169523761758806131),(662,124259378307186),(663,9335174021861613166706),(664,6510280784),(665,1121520564580032626),(666,1139547610090455154),(667,1099009712664731762),(668,136904768757964),(669,6510313552),(670,53332488618010),(672,102816619479154),(677,1572912),(678,1098993770350174322),(680,1121511768487010418),(685,175926222970905),(686,139104932790386),(688,12618608894186114187343),(689,1121520564311597170),(690,15503966254),(691,1017933374499733618),(692,76171514195260711783161971),(693,1085491220153868441),(694,1013430326574817395),(698,745531),(699,53332421574685),(700,7626495532557135621407211329585192),(701,3959767066),(703,1135039612752502985),(704,4362461201),(708,6510305305),(709,37481165033591828967596120),(716,76473745587110675087556722),(717,37783101318056363772248104),(719,4132561606655254822952),(722,66527433523256),(724,562999985562935343),(735,837770147750289523),(736,12618608887589044445272),(737,1017933924591100018),(738,1855545175393804336),(739,9335169526510470668403),(740,9150621010532305518689),(743,76472860111863345051172979),(744,986402130398109811),(746,463901001343385614),(749,842273747041992818),(751,1711504762094985308),(754,127008694296751),(756,67103463590342399412486259),(757,4362534960),(758,9335174021863693779058),(759,1139547610090717298),(760,15168086130),(761,292766414593564686),(764,6912933967),(766,29058670648),(767,6107144206),(769,14094344306),(770,999919524135051352),(771,1121528813870030962),(772,102816619348082),(773,35737282232337),(775,1121520566325100658),(776,119860593377358),(779,8486502173637977514081),(781,136343804370992),(783,13872514559911175979064),(784,4362526745),(785,132504104411152),(786,74962256293718159898493070),(787,1116992773347090480),(793,50033282596893),(795,1117015867520663641),(796,8781650092015764512783),(797,7718264920),(798,155),(799,8080610766818475344011),(801,287),(802,9187491972435921838224),(813,8120705080),(815,1441278886633414721),(816,563016480385105985),(817,213856219643910),(818,8191286714466965872779),(819,216055242899462),(823,220457719136328),(824,222652312666118),(825,224851335921670),(826,224853617901608),(827,3449143),(829,3514655),(830,3547451),(838,3350805),(840,3514649),(841,130845172359183),(842,100616522227758),(843,3416349),(845,3547421),(846,3383583),(853,36270136028414079079350296),(854,132504104591520),(855,220455571390504),(860,97318390079534),(864,8855446081008154804368),(865,19193782289),(866,7583834159),(869,9298276030114096889970),(870,3547447),(874,3350841),(875,3383611),(876,3416379),(878,3959832602),(880,136355885244595),(882,842267148361449518),(886,3547457),(887,1117015865373171770),(892,224306009833544),(893,2343067),(897,1035911485299933273),(899,3481935),(900,3514703),(902,10552672619533012271118),(903,1121523314097250473),(904,3383639),(905,3449175),(906,13356163207),(907,3514711),(912,3514715),(915,68725987041368),(919,2343055),(920,68725987041360),(924,3449191),(925,3481959),(927,1585329197751697425),(928,222659225526348),(931,139103053766856),(932,623996742093050392255105949896),(936,3449203),(937,522480784599826482),(941,62128917250127),(943,13872496542763753201752),(947,123708011569297),(955,8781686127410525364429),(970,8892330556458223673479),(974,1116992773347090489),(995,5030626909174582795740470289105048),(1001,9150269686874108190735),(1063,1540294301392265295),(1067,1540350927046500431),(1069,12322934004627232383050),(1071,8781650092016033931406),(1076,1008926173768187931),(1079,1008908577555570715),(1080,1035947773545725979),(1082,2891790),(1084,131955220553809),(1090,67103426701382042822754442),(1095,116562259992721),(1096,3547423),(1099,1080987066072694873),(1103,8892330559207405863110),(1104,9150404801458388541468),(1106,157236270161934),(1108,71939388301816535211712654),(1109,11437526296992653131814),(1110,9335151511563413455051),(1113,1288155949748682854),(1117,19647221532260593261690886),(1120,3514721),(1124,9664323599),(1126,9150512907648506642489),(1129,138553095626845),(1133,1013431426891784399),(1137,1080959577744744497),(1138,3481903),(1141,1076474123818426502),(1142,8302034753246746378393),(1143,3383607),(1144,102816619585650),(1149,5906153498),(1150,4612231017210325696537),(1155,9335052420824927125704),(1156,1117015865104736310),(1157,532528),(1158,3416445),(1159,130853494702126),(1160,9150593972441799458873),(1164,213310893555784),(1166,106115422847144),(1167,8191340772507981660298),(1169,14899863727),(1170,8523400185179522089113),(1172,842273747645841542),(1173,15503990991),(1175,3416411),(1177,1085487920612253835),(1178,3506368),(1180,111611974221965),(1187,1085494517078286505),(1189,15436726343),(1191,71937949280123555516113068),(1193,1585335794821431325),(1196,5906153486),(1197,702645111263797276),(1200,7674638263315078430856),(1201,1040432130981970062),(1202,19193880605),(1203,175929444278319),(1207,1585335794821455960),(1211,106115422871712),(1212,1085498366644265136),(1214,1135030266030686301),(1215,1080987070167130256),(1218,9298244511517264707756),(1219,626472622171621152805172674760),(1223,19646963250823611354791942),(1225,50780788071051228687237254),(1226,105561236906039),(1227,136352327213111),(1230,8781487944834846146698),(1231,8265145753304180457519),(1232,1116976274834137143),(1234,132505379938511),(1236,130853629173902),(1239,1414193508872806426),(1242,8892330556458223648903),(1245,8302034752697594929312),(1246,1085491220020134095),(1251,74961702850853658038632600),(1253,114912791191690),(1254,74962293218737005958660296),(1256,136904298930380),(1257,123709890977992),(1259,76473708761179823164465352),(1260,1139544862251253964),(1261,123709286916303),(1263,16040878255),(1264,138555110105300),(1265,1585320401054597185),(1271,9150598492535645274264),(1272,19194822703),(1276,1013431976714641568),(1278,4464621025927824416824),(1279,1116994972370542650),(1281,436899747295928368),(1283,819734300642893839),(1284,21475369008),(1285,4362469390),(1286,999919527894032538),(1287,15101321294),(1289,123709622419609),(1293,1121528814339891369),(1299,30790016974862),(1300,175930249584696),(1302,9298244511517265076432),(1304,544997684231733304),(1309,76171514199764864320585902),(1310,19193618461),(1312,8781650092566124912779),(1314,188031924060239),(1316,1085494518957400233),(1318,106114214789265),(1319,14698537135),(1321,3579069212449138884614),(1322,100616656593031),(1323,16175128798),(1328,62870636635062723996123271),(1329,71939572769257822667489480),(1330,932341891634372743),(1331,569519823360496332880223518854),(1333,1067476821644869837),(1334,132504104468625),(1336,136904701575337),(1338,8781695141208057823432),(1340,56630352404494),(1341,8892344074405139906772),(1348,136905573965977),(1349,11438053213201253146639),(1354,9298244502719494168718),(1357,1004403334030155945),(1358,157235464585233),(1360,8389140528),(1362,3099408830539973672970),(1364,76170370064718250629636177),(1367,8892344075504718160017),(1370,186368428949510),(1373,12618861025944446558284),(1374,900811744359817350),(1379,3959832605),(1383,19193782319),(1385,188024609194009),(1399,1288115264999251996),(1400,14161469587),(1402,76169411027718040785748122),(1406,1013430876330533009),(1407,1504253408134668358),(1411,981890280205058075),(1412,30829305680793252013359110),(1418,8892344075504718610592),(1419,1540287703315791951),(1430,188024206442515),(1431,75264524673627467636146349),(1432,1121523315976560841),(1433,75264524637605818181296335),(1434,136903761952921),(1435,136905372786904),(1439,846851936420352986765297573964),(1443,16979919005),(1445,4243124977508542398470),(1447,8191340771957957787802),(1453,5503500302),(1456,139104932790485),(1457,113809252556943),(1459,1139547611365736648),(1460,1121530462131069129),(1463,1711436585998639196),(1465,1121528812259319953),(1466,1842034374364004401),(1467,9187582049376271696032),(1468,1071983718196101225),(1471,9298280541962209190092),(1473,136354476007629),(1476,4868332964280543353680240044605467),(1481,130306356682952),(1493,1013428677307007121),(1498,8080516178031825715357),(1508,12550733981),(1509,224854087524358),(1510,1441220608355999797),(1513,222657211752454),(1514,123709890822301),(1516,1819489987075645487),(1517,102816485294234),(1519,8781442908838773792903),(1522,119861331779730),(1524,999920078253801619),(1526,16644243545),(1528,28723388481),(1535,589329282357264529294382735502),(1536,71939277558301698171216007),(1539,9335169526511208620205),(1541,5111642644108036047927687804731526),(1542,1135012671227568284),(1546,71937949280120804455039111),(1547,127005875363990),(1549,1135026965348057115),(1551,127005875372207),(1552,8781636581217151434894),(1557,4868367632043137990955483775762574),(1560,1396179110363324454),(1568,8302034751047723122845),(1575,1859699),(1581,113259361722383),(1584,927843788289327131),(1585,1080966175620202523),(1589,157234122432526),(1590,927847080649941007),(1594,1071953480082743435),(1597,824256600088977543),(1599,102816283992218),(1602,1035941176878358592),(1605,1071955679106105486),(1609,102815948431406),(1611,102816418168989),(1612,1117024664016519257),(1613,8781487944833235501095),(1620,123709286916241),(1627,1121530463741853863),(1629,1585329197751697487),(1630,1013431972486389905),(1634,67103500542408130997485714),(1636,8892344075504718643412),(1639,15503966415),(1641,106114617516192),(1642,134704335896755),(1645,230281935322067132098109628426),(1647,9335052420824926757018),(1648,15033630809),(1652,12885827631),(1654,1085491219280551951),(1655,1071984816164249742),(1656,71939277603337694646222986),(1657,1049461873043996824),(1660,15503966383),(1664,1013430323420307610),(1667,123159866613912),(1668,106114214731921),(1670,9298280541963953766569),(1674,6510092344),(1682,16175194158),(1684,12282093703),(1685,8781487945385206186150),(1687,1121530462668038296),(1701,981870491076845706),(1703,1013430877135913114),(1705,66524816007216),(1706,62871780364736984255660168),(1707,71937949248595609076949127),(1711,15101190319),(1713,842273747646120104),(1717,224852074258438),(1721,6899906535768945041562),(1722,71939314447281846440288422),(1724,842273747176317063),(1728,16711819465),(1729,7674777890850203615367),(1732,8781492450084345192587),(1733,8781474434036232544391),(1739,127005875388591),(1741,71939609680759267473563782),(1742,68727597850716),(1745,123708011577497),(1746,1396179110363332663),(1748,1004423126850265222),(1752,9664061455),(1754,10469466139),(1762,1504258905692782639),(1768,1008919572671488015),(1769,9187523497083960484006),(1773,6752269527285920596103),(1774,30790016974874),(1777,126447528566823),(1780,1013431426757140633),(1786,932338592696614958),(1788,1288142755609149518),(1791,1837537373954220104),(1793,127005875183751),(1800,11879292993),(1809,22952960088),(1814,170435509936178),(1815,1013430325634900122),(1816,16175055023),(1818,792729753094307879),(1821,12618572865941468323928),(1823,136904835883177),(1826,8302034753247350784207),(1829,837748700830187535),(1830,1013430877135978650),(1832,9187564039927511089312),(1837,13209463093723271061542),(1839,28790423634),(1841,222654258888719),(1842,950361788171845811),(1844,15503941839),(1852,68727060570159),(1862,1121515067961409708),(1865,837755302261776400),(1866,16643792985),(1879,8781492448434943303822),(1887,106114953125934),(1890,1288149352678817839),(1892,139104933027954),(1898,1288168046524317820),(1899,1080983767806246939),(1900,9187559527530716823696),(1904,8191345281055344517259),(1906,1013431975439179921),(1914,1288149354021339183),(1922,927825094242934862),(1925,1040445325121503367),(1926,29058621469),(1931,515044717463179285298995609736),(1948,8855419053355559501905),(1949,106114617417881),(1951,8302034751047320739985),(1956,9335065933272942092441),(1964,1288165843339771995),(1967,8486322008206566809616),(1972,136903694581928),(1976,12885549103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573744 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7622783971841 0x8e1a48391089d 0x1112012c2350fa1 0x17c22b80d9156a) (w 0x13404b83550bf2 0x45a031c03f056e 0x30e1d3811501aa 0x12a067c4830ab9)) (q (w 0x21d439f40d59af2 0x8ea073c4cf09aa 0xd44404411984be 0x24c09f817c8237) (w 0x16cc0dd8118827f 0x205c54e878e8233 0x133c5f4815482b7 0x5f61c18f1682ab))) (q (q (w 0x10ac3f985751045 0x7762a780388337 0x6c20f8c45908f9 0x5fc16582c9009a) (w 0x6c644886cd02f6 0x18c42a4858d17a9 0x1042109c0ed094a 0x127c29381e3016e)) (q (w 0x192c2ae8ec9023e 0x10ac5548852816f 0x136439483010e4e 0x209c11ac833042b) (w 0x9740f186310906 0x35d4387423d84be 0x8d2124c64b0376 0x33ba11ac6310906)))) (q (q (q (w 0x19ec41382350e5e 0x8f43258d0d02d6 0x2cd41da8d54846b 0x127c052888f14ce) (w 0x2946778631094e 0x924325803b0432 0x214074403b80f6 0x8f401d823481d3)) (q (w 0xee290807b016e 0x1e3441d843f1069 0x61c10940b7900a 0xee01d801501da) (w 0x283c068c0d10c61 0xf1c02e81428427 0x11f423f883f108a 0x141438985f9007e))) (q (q (w 0x149c2fa85070e0e 0x153c10984830a5a 0x1765078021104e 0x5ac389867b1575) (w 0x374c2b741438a0a 0x6fe2c2864b037e 0x14e424183a10285 0x1742c28a0f0426)) (q (w 0x843258d0d104e 0x120c2fc883c80bb 0x283c02e81e30c62 0x84e1a684548287) (w 0x76c32581430ade 0x1740f186310906 0x50e3258a1a80bb 0x4d4434895b0629))))) (q (q (q (q (w 0x209c26c82b70e52 0x1744be803b00ba 0x101c15c4135861a 0x1ca410a8047112e) (w 0x6240a1883309b2 0x209c0d081a3026a 0x2762023c05d0076 0x15747648d071a5e)) (q (w 0x17401d8143008e 0x166471f811e808f 0x1c9a09ac03b00ba 0x1e9a0a1c8270906) (w 0x1f8c0a188050c42 0x50e01d805d008e 0x50c41d85890f65 0x4d402e803b104e))) (q (q (w 0x20ec2c488268287 0x4d401d87b300ba 0x1de39380768313 0xef44cf84ab12f2) (w 0x77c0db862b0fa2 0xa7c084811305ae 0x120c09a80470c96 0x6401d88270312)) (q (w 0x660a1805d0a42 0x261403bc077133d 0x77c0ed81b70fa2 0x684325801905a2) (w 0x120c09a8047104e 0x6602e81430312 0x225a03bc0770fa1 0x1f444cf80771cf2)))) (q (q (q (w 0x1dc0b687fe80ef 0xfe40f185411536 0x209c0d0850f0c62 0x4d4023805d0076) (w 0x123c21540198032 0x62401d87ab09b6 0xee02e8833104e 0x20ec06689fd1021)) (q (w 0x15ba023c2e510a6 0x11fc042834d19de 0x1ca4448871102fe 0x1de0dd864b0e66) (w 0x1dc4b780471021 0x11e01d848d0fc6 0x1de27786ed07e5 0x10ac29884dd1e71))) (q (q (w 0x25411181b08227 0x4d601f84ef0bd6 0x4ec0a1c01106b1 0xadc02f848b009a) (w 0x5b621e863b007e 0x192c01f80851351 0x3c34277418980f6 0x147c3f787bb036f)) (q (w 0x13bc4488aef03bf 0x8d63618784842b 0x22440ef8215147a 0x123c18041df89de) (w 0x7a40478c6a842b 0x242c2bd867b047e 0x31aa047c13302d6 0x2d42bd867b0442)))))) (q (q (q (q (q (w 0x2d63e287f902d6 0x14c20f4c51b0575 0xec211ec455078e 0x37a4476424989f2) (w 0xae6197864c84b3 0x2af212cc2591881 0x48c16a8cbd0946 0x3e414f8005024a)) (q (w 0x120c22a40f9820a 0x13842a48aa50247 0x962092c4d509be 0x16043e84259830e) (w 0x13ac0818446853f 0xaee0108f488207 0xee2166c02113f1 0x16d420142d58a3a))) (q (q (w 0xd060108422865f 0x23b21a1c51d1c89 0x7ac72843478a3a 0xdc66ab8d2a83d7) (w 0xfc2116c51b0459 0xbec01543738a3e 0x4b401680b48057 0x5d467486650fa2)) (q (w 0x1f44016814d078a 0xf921c1c51f0cca 0x1841c185ad134a 0xec619e83970a3e) (w 0x1f0c3c882450be5 0xed640487d10fee 0x5d4016835b05ee 0xcf444f8933078a)))) (q (q (q (w 0x29c042851f09a6 0xbde1cb85ad1842 0x28b21adc5810efd 0xbdc1bb83b50a06) (w 0x227c6108085014e 0xc49985ad134a 0xcf41e28175005a 0x147c1cb84cf09a6)) (q (w 0x18fc0fd80ca85ef 0x101403a837900da 0x1d61cb809f111e 0x2dc2008cb705ad) (w 0x30842d882d319aa 0x140c01682f700ae 0x134c19e8075099e 0x147c1e28175072e))) (q (q (w 0x2dc053837a816f 0xbdc1e2817500ea 0xe5c269833d0842 0x29c1da40758a3e) (w 0x5d40168085014f 0x85c03640b7878a 0xb4c11c83290416 0x15c1e28175005a)) (q (w 0x15e1cb851f09a6 0x1d402b809f016d 0x39c41940578a3e 0x21404f88470f22) (w 0xf82036c51f072e 0x2d3c0368c2111d6 0xe5c17b800300ae 0x1b140c040578a3e))))) (q (q (q (q (w 0x30842da87d102d6 0x13e417b83c502ea 0xe5c26780570842 0x27c053406d8a3e) (w 0x15c27c806d010a 0x5d40168397099e 0x1fda02bc51f078a 0xf140ba812d0dba)) (q (w 0x16c42a781d10502 0x18428f839710be 0x214a036c0570762 0x1da41d1881112ce) (w 0x1fdc17f86d70dc6 0xa240e885f50502 0x18fc2a785ad0fa2 0x16c09683b71482))) (q (q (w 0x241c0038cc509aa 0xb41d8839700da 0x53428f83c502ea 0x153c284405b80ae) (w 0x3314036805b0696 0x15c1d88007029a 0x16e28f83c502ea 0x2022036c38300ad)) (q (w 0x1b449987910c16 0x18402d89630fa2 0xb402b812d00ce 0x31d411f854a80af) (w 0x2d202dc02d0b6a 0x1f4409682d90d8a 0x16e210802d00b6 0xbd2030c1330af5)))) (q (q (q (w 0x19e1cb80070a3e 0x16e02d806d80ae 0x16e02d814d00d9 0x16a036c37b1011) (w 0x132a02bc0570ba2 0x764bf8c2b003a 0xe5c28f84f3099d 0xd3403484d280b7)) (q (w 0x147c02d89db07c2 0x16c400f405b872e 0x1a652787d100ae 0x1c28f801d07c9) (w 0x7602d8069072e 0x1f8c404820f1095 0x308202dc6ed109a 0x761cb801d0b5a))) (q (q (w 0x134c19e806b0809 0xe5c00e80670a3e 0x19e21b8b5a803b 0x227c034c34d16b5) (w 0x7404f8085003e 0x134c2678467086e 0x1f4402b83970a3e 0x1a4055401f949e)) (q (w 0x740428a4f003e 0x133c21b800705ea 0x18f41cb851f09a6 0x7614782ca800f) (w 0x2bfc245848509e1 0x141c383853b13c6 0x2f9200fc4d90e52 0x15e294845315e2))))))) (q (q (q (q (q (q (w 0x397a034c51d1375 0x2e4223816b0bc2 0xe9c22c406b85d2 0x134008807586d2) (w 0x5fc0bd82150856 0x11f433d84d90e52 0x1e1a04fc16b0e2e 0x29e403880b09ae)) (q (w 0x197a055c5751059 0x209a05bc4d90dc6 0x24d433d8ed50b52 0x2b3c3f740cb805a) (w 0xb449a867b0196 0x1f4428e80210a36 0x192c0018c148197 0x32e2108d290196))) (q (q (w 0x71c38a8c4f0ae1 0x32c0e385410c96 0x13bc44889f081cf 0x283a0e3c51d0303) (w 0x5ac38b883d10ae 0x146c073854f0072 0x318c05a40cb8196 0xbf402982fe816b)) (q (w 0x13e02781ee80a7 0x39e40181410fd9 0x11ba0fdc6e3057d 0xf34008836b0cc6) (w 0x4fc09d84b30796 0x242c34982ca8417 0x85627786cd051a 0x2f2210bcd530f0d)))) (q (q (q (w 0x19dc28242d98376 0xbde1748a3085eb 0x1f4217ec4e31b39 0x10841f1426584ca) (w 0x78c2b742ff85e6 0x2ddc31641db83b6 0xdde191884c8653 0x1f0a191c3230f85)) (q (w 0x209c2bb837b861a 0x1a7c48683a28707 0xc342fa87c312ca 0x120c246884b0c5a) (w 0xc3c1c1884d11a6 0xe0e4138031104e 0x1fdc15b81330645 0x1b4c10f866e8647))) (q (q (w 0xe8a10fc2f90d56 0x87e10f82b18562 0x10ec2fd84850ea5 0xed6245842a8763) (w 0xb2a1dcc4d90ed1 0xed410f81d505ea 0xec419a81110772 0x1fdc1468323109a)) (q (w 0xee45b7802d0fc6 0xa342238323109a 0x87e01687e30fee 0xbd63c882950fa1) (w 0x24645e5825b012a 0x336a12dc48b07be 0x5ea1dac30106d2 0xec4321825b84b6))))) (q (q (q (q (w 0xb43f187f7051a 0xc8c426821f09d2 0x11f41da847e8763 0x4f40b587171182) (w 0x1fdc1d8864302f6 0xc8c426821f09d2 0x11fc1b483008763 0xc062748dff07be)) (q (w 0x1234425831f0651 0x614009847f0906 0x4c5e589ae8027 0x1c4c39482cb0602) (w 0x1a8434e86d90cee 0x87c1d8817f0d3e 0xc8c4268ac70f86 0xb43f187f7051a))) (q (q (w 0x58210fc30d0027 0xb2c0ea82f9055e 0x19dc34f86971bba 0x582157c17b0d42) (w 0xabc147828501ea 0x44419a868d0daa 0x1f8c0bd869f0d2e 0x188c4234161805a)) (q (w 0xf7a157c3fd07fe 0x14f424282af02c2 0x1f0c4a9827709da 0x5ec34e8729043e) (w 0x586009830f109a 0x59416486770d31 0x20f43c880710366 0x29c468482f90cea)))) (q (q (q (w 0x3d418481a703a6 0x1f8c19a82850616 0x1b543468111005a 0x1c6425830d0f86) (w 0x23bc0bf800f0595 0xac417c41d38d3a 0x87e16382cb03aa 0x22604a808905e9)) (q (w 0x5fc3508677043d 0x1c40e987690112 0xc343e1812f1ad6 0xcd42418485091a) (w 0x2134088802d0fc6 0x1b540b08013061e 0x1104008867280e3 0x5fc23e847f009a))) (q (q (w 0x1ccc39488910e22 0x1c60b08071062a 0xe320e9c48d0855 0xa1407a8165075a) (w 0x198c34486cf043e 0x1b34486817f0112 0x1ccc39588910d36 0x12141ef82af072a)) (q (w 0x1f0c098812f0856 0xcd403881d3061a 0x2134088802d0fc6 0x1c60b08013061e) (w 0x213403884ed06f5 0xada009c013061e 0x2c1b38dff1796 0xe5c01180090696)))))) (q (q (q (q (q (w 0x13342678819067a 0x1f4403d81290292 0x13b43e184d50a46 0xc7c18d81a719a6) (w 0x1f0c18687f7030a 0x18f41c1801309da 0x8e09686048017 0x1f0a038c00b06ed)) (q (w 0x1fdc03880f5836e 0x2e005884d061e 0x9ec33d83a904b5 0x1fdc0b5803f0a76) (w 0x17d442684850016 0x120c246884b0c5a 0x4bc1578a5280e3 0xadc29d804d0112))) (q (q (w 0xc343e1800b007e 0xa543c8407180e2 0xe0c28f88190466 0x5ec09686050016) (w 0xc541c187331122 0x1ec30240898016 0x22440bd812d0112 0xe0c29183150e66)) (q (w 0x1574038400b8016 0x120c009848d1096 0x326c165400b8016 0x13bc01f86cd010a) (w 0x338404f845480e3 0x22600587ab0a46 0xb3a04fc13b056d 0x1f442238e6305ce)))) (q (q (q (w 0x21463f89a90502 0xadc0bf809f025a 0x8040b5867b0c96 0x1f440e1814a8223) (w 0x1a740bf8acf010a 0x214487412f8dc6 0x4c6325803f0252 0x12d2055c4950155)) (q (w 0x4c40d34125824a 0x1f44387883c8277 0x19ec567813b109e 0x17c1a6816b0e2e) (w 0x5260398a0f087a 0x52440980d10275 0x120c039851b0a3a 0x2092068cce117da))) (q (q (w 0x4c47b4413b80c6 0x146c02e8a0f0293 0x34467084830932 0x2fb402e81488297) (w 0x146c241814b0f46 0x3460688ce10a3a 0x1c5c25c806b08e5 0xbcc19c414982d6)) (q (w 0x5ac38b84210972 0x52406884d90dc6 0x8f401f414981a2 0x58640f88390297) (w 0x524068851f096e 0x1f6c0a587de82cb 0x3440b2816100d6 0xdfa0a4c1490a3e))))) (q (q (q (q (w 0x1b8c39482eb0cea 0x282c34e82410486 0x20220b0c099159e 0x596016884b0852) (w 0x1f720c2c5030f7d 0x5943f141d38b12 0x5ac1148102843f 0x212c0a4879d0207)) (q (w 0x5260688165043e 0x20cc0a480891011 0x20042fc88068293 0x213417f88fc82cb) (w 0x23f210fc84b104e 0x1f8c413884d05d2 0x146c425821f005a 0x58a10fc1490042))) (q (q (w 0x11fc00682b308c6 0x1c5c0268117022a 0xfc275809f0d22 0x209c0af816b056e) (w 0x212c17f80ed0a36 0x40a006c14901a2 0x212c10f87e305d2 0x1eac006802d01a2)) (q (w 0x1341d381f0801b 0x10ac38b83690022 0x5ac22a82b7007e 0x45631d84311046) (w 0x4421580750a61 0x11f415b803f009a 0xba03ac16b0e2e 0x1a2c34082ef01ee)))) (q (q (q (w 0x1b0c1a7808f05d6 0x1fcc00086670672 0x10ec03a8805102a 0x44026847d0882) (w 0x1a4433d87170dc6 0x136422a82b7007e 0x34408a851f02d6 0xbe03a84548003)) (q (w 0x2b3c2b0826f0fa1 0x32c33d87171026 0x192c08a816b0a3a 0x2ba07bc0d10c76) (w 0x4c441880d5189e 0x374440a87d10bf2 0x146c000803f005e 0x3406880f70a3e))) (q (q (w 0x109437183388003 0x2be40187dd09b2 0x1b8c402855b0fbd 0x3de28d84d9005e) (w 0x34431d8001015e 0x2be02b800c8003 0x18ac19e83810695 0x14a413e84531a0e)) (q (w 0x45e28d800d034e 0x526006821108c1 0x39408482091b15 0x192c60b8c1f1b2e) (w 0x1f440b0881881cb 0x213428f80d101ca 0x20d4097865e81cb 0x147c07288150292)))))))) (q (q (q (q (q (q (q (w 0xcf430740e58a36 0x153426a819a8213 0xc02097cec903da 0x306c25888230ce6) (w 0x36402688c10336 0x11fc00882b708fa 0x36601f816b0e2e 0x4bc06c88f118fd)) (q (w 0x1c5c096847d086e 0x2bc0d3816b056e 0x2be006801901a2 0x1f440fb818b018d) (w 0x21404c808d01de 0x192c15b803f01e2 0x69c065851d01a2 0x2f24006801900ae))) (q (q (w 0x3400c80af01da 0x205403a847e8033 0x15e0b585f90e2e 0x15c40b814b1061) (w 0x34408b81bf00af 0x6428d851f001a 0x34bc0f640af8002 0x15c21080e51d92)) (q (w 0x146c28f800d01a2 0x6605780010032 0x64478863d18fd 0x10200cc001015e) (w 0x2be15b80d9064a 0x1cc2328cf30c55 0x9f406880af0aa2 0x156c07340af801a)))) (q (q (q (w 0x1f8c26c82b70dc6 0x2bc0768311018f 0x7b2057c0190002 0x32e0cd80d909aa) (w 0x39641181110fbd 0x14c40e984250185 0x4407285890856 0x1a4438b804d08fe)) (q (w 0x640b582b7007e 0xec05781a70196 0x30e068800d0002 0x30c05e8019018d) (w 0x3401d80af034e 0x15440d340018002 0x5ac38b847d086e 0x6407b8000815f))) (q (q (w 0xb8c163400181a2 0x192c10882368033 0x22400040bd83e6 0x1d9c3c540c39066) (w 0x224409486c30fa2 0x34431d84ef1026 0x4061851d0a36 0x69c0988a0e8003)) (q (w 0x1c4c23e84370c06 0x402e80d10a0a 0x600680c30a36 0x1eaa006c0891065) (w 0xdac0a140018002 0x5ec02f809f009a 0x19ec1e2855302fe 0x148431b843d02d6))))) (q (q (q (q (w 0x192c701817280bb 0x403d81c30002 0x2fc1c788588187 0x34c3e486630626) (w 0x69c0e2800905b2 0x25c026827306be 0x192c04289a9092e 0xb2418888a0818f)) (q (w 0x6a40dd81a7017e 0x31c64c86251976 0x1bbc4d4810d189e 0x192c246880f042a) (w 0x13643b487290dc6 0x4b40bf80850d9a 0x13bc061890902f6 0x17428f816b0cf6))) (q (q (w 0x17aa05fc00100f6 0x192c48888051516 0x19ec0bf84ef0d9a 0x2fc40f40c782d6) (w 0x30c48480c7091a 0x1f7a02ec05d0a3e 0x30c01780bf818e 0x147c08a40c380ba)) (q (w 0x17602e80c3018f 0x214039c0731915 0x1ca061c64b007e 0x21bc41140738c96) (w 0x29c4061807a8197 0x346000805d0906 0x2d2c1d08b3500e5 0xd341ab834f0e1e)))) (q (q (q (w 0x11f4042804d102a 0xadc01f802f08aa 0x1c5c02e800100f6 0x34406380d102d6) (w 0x1ce331824e80bb 0x1e3a063c3211051 0xe9459f40d18d86 0x39642d8cbb07ee)) (q (w 0x39e3fb8575104d 0x212c28784830185 0x403d8483091a 0x3de02e805701df) (w 0x3dc28f80ef0229 0x1d6c41f40ef9066 0x39442340f7902e 0x1c2426c8729107a))) (q (q (w 0x1484257816b0e2e 0x17640c805d01de 0x192c0bf80e90185 0x212c061c16b0cf6) (w 0x1234241800100f6 0x17602e851f022a 0x3a622a84830185 0x1e2a02ec05d1065)) (q (w 0xa6a077c82f087e 0x39a088c16b0cf6 0x61c09241178a36 0x59c02f87c30792) (w 0x54000843d12ca 0x5fc04987210e2e 0x283c413816b0cf6 0x84426805d0a36)))))) (q (q (q (q (q (w 0x5b4065405d80ba 0x4960b5867b02f6 0x172097cf3b0001 0x4c41941438616) (w 0x2472009c05d0002 0x1740c98cd30286 0x5ac33d82a30002 0x174009851b025e)) (q (w 0x1760e387d08027 0x4e000801300f6 0x4c0e1823905a1 0x50e0098606825f) (w 0x46608c83dd128d 0x209a005c00b0001 0x5263e18e950aee 0x150202cc0590a61))) (q (q (w 0x3d620b0c0130386 0x13bc31b848d1122 0x6744c941638856 0x52418880e682cf) (w 0x39c2908119192e 0x4660a4800100f6 0x11c40180c70fb9 0x4645e483191096)) (q (w 0x1ec00981610292 0x2f22023c0e70002 0x2940b340c78346 0x280c11f823b0233) (w 0x25f400280fb0abe 0x5c2418be50c56 0x17c4294827d0626 0xec073864b0aa2)))) (q (q (q (w 0x11c00985211012 0x26a207dc00100f6 0x352c0ab80dd0232 0x18ac14e8c7f1b12) (w 0x3c2c32580bd0abe 0x148401d81a703e6 0x403d80fb0026 0x2b205ec0e7008e)) (q (w 0x98a06ec01301d6 0x7cc06e810f008a 0x1ec009803b034e 0x3aba022c0e70002) (w 0x2f459880450526 0x3ec0d381f31e16 0x1ec236864b0a42 0x11c01d800101ce))) (q (q (w 0xec0738bc90026 0x312022c013008e 0x4c0ee40478026 0x69c0f9815d017b) (w 0x1b2a062c0470c96 0x9fc4d282550c82 0x299400482a10a16 0x4c05e812704be)) (q (w 0xe743608d8281bb 0x4ac5c1852d0952 0x98c00b828901c2 0x2a410c8037033a) (w 0x1ec00985210012 0x149471140178002 0x86c0b181d10e2e 0x37400b82a102d6))))) (q (q (q (q (w 0x31405e81270a9e 0x1ec0098521008e 0x5e02280e70002 0x39c00080c500f5) (w 0x11400980170076 0x5c0238c96802f 0x1da01bc0e7008a 0x245328077847e)) (q (w 0xdc05e81270076 0x4c07380450a42 0x1b2a062c00100f6 0x153c06282a10632) (w 0x11c00980370076 0x20cc0738045002e 0x5c18480e6802f 0x69c01d8148806f))) (q (q (w 0x5c009830b006e 0x5c186883301ce 0x23c450401781ce 0x147c1a888cd03c2) (w 0x1ec09780171012 0x2e2415b40378002 0xfac29840458ae6 0xd8c00480790786)) (q (w 0x157c14483f50986 0x242c11f8d2b06e2 0x2cd431580450b2e 0x14a413e81430906) (w 0x1ec32581a5006e 0x202400081df0a3e 0x35a01bc0170026 0x318416580971176)))) (q (q (q (w 0x5fc0bd804d0d26 0x19ec28f80130c96 0x242c27786cd02d6 0x46c3f182db05c2) (w 0x69c1008257183e 0x40ef807b006e 0x34aa01bc0171012 0x192c0d081bb04ba)) (q (w 0x20ca022c00100f6 0x5c0ef8045006e 0x125c246802e806f 0xbe0b5867b02fe) (w 0xc9402dc05b09dd 0xdc000807b025e 0x11d4262860280f3 0x120c59a805900fe))) (q (q (w 0x147c03c85290286 0x401b80fd002e 0x202cc8330026 0x16602c81a70312) (w 0x169c07985030c8d 0x8fc0ed8da9068a 0x366c4928c1f053a 0x192c2108a550732)) (q (w 0x68400b851f0026 0x2fa03cc00100f6 0xdc28f8079005e 0xbe00b8059008a) (w 0x1c3c538834d0245 0x403d8059005e 0xce412984d0805f 0x18c40f40379412))))))) (q (q (q (q (q (q (w 0x15c24680459086 0x18c017883c80b3 0x206400b8013095e 0x2052017c0170a3e) (w 0x182203cc83100c6 0x54c63d8009020a 0x403d801311e2 0x1a4c504407f802e)) (q (w 0x242424681b1101e 0x192c01f814b012e 0x13bc37682fb0026 0x40a047c02f00fe) (w 0x207c3ed88cd091a 0x5c28f8013011e 0x1fe419802f00fe 0x23e00080c300f5))) (q (q (w 0x403d807501d1 0x1d603f808f0906 0x120c1a6870f015d 0x205404780e90262) (w 0x1ec009807f00ea 0xbc00b851f0002 0xbc03a8078805f 0x5c28f84af0026)) (q (w 0x45c005c8330016 0x1b0c10b8496802f 0x8ec50780c1047e 0x31c0d3803b0376) (w 0xfc33d80851352 0x192c0b087e302d6 0x61c00b851d002a 0x2c28d800101da)))) (q (q (q (w 0xbe005805d0026 0xee005851b0179 0x111c46686c309a1 0x153c06086cb0502) (w 0xfc33d8085192e 0x61c28e801502d6 0x11c01d87e30002 0x84017801701da)) (q (w 0x30a009c0130016 0x2c0008013094a 0x25da009c00b00ba 0x17400580010326) (w 0x600980170016 0x295a005c4d70efd 0x471840138002 0x5e0b48784802b))) (q (q (w 0x1f72010c013108d 0x82017c82d026e 0x86018802f016e 0x2022017c001199d) (w 0x13a41ca40218042 0x2f2c1ef803b87da 0x136415b80970e52 0x2f62023c03f0296)) (q (w 0x1984176871703fa 0xa0c68a8bf11542 0x4b4726405d891a 0x208404c870c80eb) (w 0x307c3e8884b1b3a 0x5ac485867b047e 0x1fe07187d080f7 0x1f2047c0011c62))))) (q (q (q (q (w 0x214033407d8b66 0x227c1f284cb069a 0xd241c8840f0a02 0x432640678002) (w 0x2de0008cf8815f 0x20cc05b80df0fa1 0x401182b6817b 0x2f473480208047)) (q (w 0x307c08840bd9012 0x2d1c42c8aa1047e 0x207c15b81330f92 0x2fe6278a490ffa) (w 0x313c5248b47011d 0x135427c807a8183 0x1f4203dc021017a 0xfc0428ced0782))) (q (q (w 0x120c29f85cd0ba6 0x4cc3e540c38002 0x1ffc3d982b70ad6 0x169418e82f30bee) (w 0x15cc26c875d0186 0x15fc03d8a750002 0x313c2d580bf0182 0xcac62d407b817a)) (q (w 0x5ac33d817f01c6 0x1bc3e840bf8002 0x1364371807b00fa 0x1fba037c809189e) (w 0x5a43d6407b8252 0x242c3e8824711c6 0x1f4405e84e70852 0x3d203ec0b70026)))) (q (q (q (w 0x1ec66484ad0ad6 0x15fc3e8822d13a6 0xf4a03dc0011c62 0x1f403d80c1816e) (w 0x2024010806f017a 0x13240a689ca8043 0x13e42a285431a02 0x376c0d3406f8002)) (q (w 0x4667802080f7 0x2f60f0865a8043 0x2024010807d00b5 0x65c1c88a128043) (w 0x1f6000800702aa 0x42d880a517fd 0xe6c00185c88187 0x40d5812d099e))) (q (q (w 0x543e888331032 0x39c2e3808f0a06 0xd42047c7e30042 0xa0a047c08f132e) (w 0x275c1ce83e507d6 0x400185ad136a 0x2294153890a818b 0x19ec06280850146)) (q (w 0x185c0b787d1126a 0x1fdc04780211096 0x31641987e30002 0x20cc06282df1095) (w 0x60c07f807a818b 0x1eac21b8cc5064a 0x123413685a308f6 0x261c3a389cd069a)))))) (q (q (q (q (q (w 0x1074051879507ce 0x5bc3e885810f22 0x16b43f18617000a 0x40b5871709b2) (w 0x3144258021026e 0x38d43e8407b811e 0x100403d8832811f 0xb7c3f180010042)) (q (w 0xe4a03dc8331096 0x1ec42640a38816 0xbb417880a2818b 0x19841a8876909d2) (w 0x17dc2dc84d91542 0x211a051c0c51096 0x17dc5e6839304e2 0x2a8451481d71096))) (q (q (w 0x13643718769109a 0x1ee419807b0146 0x43e0856b0f51 0x3160b4877e8147) (w 0x253a063c001155d 0x842d78c07064a 0xe7a06bc7e3047e 0x31c06b87d1048a)) (q (w 0xafc17980f50a1a 0x1b8c3fb83511216 0x4425807b09b2 0x94c00b40d7909a) (w 0x5e1a8890b0166 0x19ec030804f18d5 0x94c062404f82d6 0x31648581b70f8a)))) (q (q (q (w 0x150c24e8b930a55 0x14340c383410576 0xd4417987ab018a 0x35c425807b0fee) (w 0x15aa03dc84d0002 0xeac20540c58002 0x1da40eb82ed0726 0x136455083511b3a)) (q (w 0x1ec42585f70b72 0x67c3a0831c81af 0x376103883f0b76 0x167c3af845b0af1) (w 0xbb40eb875d01ba 0x81c6ce83ab06a2 0x17dc26c87690726 0x8406b8aa11096))) (q (q (w 0x32ea03dc80900f6 0x196a06bc3f70416 0x43fe856b0166 0x32a416689c68167) (w 0x428681690316 0xd342d68c0081bb 0xe246e2847b0fde 0x1e1426684cf086e)) (q (w 0x14c42c084d507d6 0x38c424687d1062a 0x136439487f50c2e 0x40b587170e12) (w 0x2f601087fd017a 0x2c5c0b4807d0fdd 0x29ec21484830f3e 0x13dc1128437067a))))) (q (q (q (q (w 0x2f43f980b305ba 0x1c5c3fa87fd00f6 0x162a03ec02102d6 0x2ce3fe85230dde) (w 0x1fe405980170fe5 0x843ff87f500fa 0x14444c3401780f6 0x123471d831480fb)) (q (w 0x1c5c26c8729025a 0x1812059c00102d6 0x337c3df40bd891a 0x20c206fc00105ba) (w 0x13dc0c240e18146 0x1e6c0b4835a81d3 0x1f43c640eb8f7e 0x69c2c085ad134a))) (q (q (w 0x16043be407d902a 0xc9c03e80c70ad6 0x1c246e280eb064a 0x1f600080e102d6) (w 0x1f4063c0150fa1 0x2b4c07484cf0712 0x2cc06f8437067a 0x4cc096807b0042)) (q (w 0x1f6000816b0e2e 0x4b429180cd0c09 0x10dc56940b38002 0x15ac27c87b31c9a) (w 0x1f43e580b31076 0x212c0b587170266 0x4085812d002e 0x40e082d680fb)))) (q (q (q (w 0x4b405e884a8167 0x1e8a05ec0010216 0x1ea414f84d71abe 0x3740c3877d0f5a) (w 0x846da88331a02 0x1ec569833d0e12 0x4b409980df086e 0x212c05e816b0e2e)) (q (w 0x1f4085812d002e 0x148c066858a817b 0xd2a066c853108a 0x18c410839105aa) (w 0xcf456987b3030e 0x13e472684cf086e 0x21143e580cd1076 0x5ac38b807d017a))) (q (q (w 0x12bc00b81331096 0x4b403d80210216 0xfdc21340178002 0x41c3d1407d891a) (w 0xada059c2f30166 0x21c0394017802e 0x21e0b483e280e7 0x1f4205ecbd91215)) (q (w 0x8fc30b805d0036 0xf200dc0011542 0xdbc07c80ef16c6 0x6c065856b030e) (w 0x16b43a4833a8037 0x420c8a950002 0x3360a0813a807b 0x1e94066801b01e1))))))))) (q (q (q (q (q (q (q (q (w 0x1040a0882d05e6 0x18d426c86e31452 0x843fb82b70002 0x18d402d801700f6) (w 0x12bc031401b802e 0x2f3473180bc80b7 0x20c205ec4d90dc6 0x1f4202cc06300b2)) (q (w 0x205430b805d0166 0x166000835100b2 0x4403980bd0135 0x1364371803f00be) (w 0x110c21b8059078a 0x4b4257854f0866 0x18d44258139027a 0x48450940598002))) (q (q (w 0x10fc3c48ca90a92 0x61c726881b067a 0x1eec3d184f90ad6 0xeec1d1405d8002) (w 0xdac243861d0726 0x110c21b805f08fa 0x12bc31a854f0866 0x13643b4816b0e2e)) (q (w 0x212c02c85230002 0x84096813306a2 0x5c3fb801b00f6 0x83c3f1401b856e) (w 0x6c26c86e31096 0x20b200bc809002e 0x14200dc843109e 0x25c0bf402186d6)))) (q (q (q (w 0x16600980c080a3 0xc4039c13b1025 0x471881108063 0x26e023884480f7) (w 0x1642059c3df0bf1 0x2d843188515068a 0x32ec24184d50136 0x1364394883f01ee)) (q (w 0xfb400f40bd8002 0xd5406480b302be 0xfdc115801e8183 0xd5426c87290182) (w 0x7c01d80b2803f 0xfc04b80930ce6 0x13643948355165a 0x2f200fc16b0e2e))) (q (q (w 0x20fc36287d10b7e 0x5c03d87f7003e 0x206402c80e7095e 0xee03187f4803f) (w 0x26a03dc063107d 0x1d6c241855d00c6 0x164257803b00f6 0x5c073801f002a)) (q (w 0x5641988190222 0x159200fcb7507dd 0x40b5867b1dea 0x1660ea8b088077) (w 0x24e2a18f3f13a5 0x38c04dc12d1c5d 0x65404940b3856e 0x2cc3e840938002))))) (q (q (q (q (w 0x10b201dc03b0bca 0x2fc0718c5b0942 0xec00640b38002 0x8e24680228077) (w 0x369409c80590595 0x1ac3cf8059851a 0x310425e84830022 0x5ac38b818d04b2)) (q (w 0x10402685050cee 0x452008c00107b2 0x1ae15b80cb091a 0x3b1425e834d1151) (w 0xf64035801104b2 0x19ec38b80850082 0x154c0b5803f056e 0x46000803b0b62))) (q (q (w 0x401f86390a61 0xd1c46d840880d7 0x1ff41c2879f0326 0x1c44ce828d0352) (w 0xfc33b80851066 0x1aa05ec0070a0a 0xa34377806b8426 0x148c00385b100e2)) (q (w 0x4401d85b1017a 0x1a40c987d2817b 0x1e42034c4830126 0x1a405fc2131152) (w 0xfc042808b1066 0x1f44008803b0b62 0x460448001017a 0x4322818d07a1)))) (q (q (q (w 0x88c2e283de8113 0x2cdc02c8bcb1052 0x1fc42418c31001e 0x22409281150196) (w 0xfc15b82a3009a 0x136401d83c50aa6 0x141433b816b0cf6 0x113403840598022)) (q (w 0x274c57e80490fa2 0x313c59880070112 0xec00880590b62 0x1662d8806a8023) (w 0x4624d80110019 0x2fa035c3bd1511 0x22c03480010b62 0x1f4401d817f010a))) (q (q (w 0x1a600686430bca 0x16601d848d00b1 0x84c0d48b790b49 0x1e9424a838505d2) (w 0xadc33b804104b2 0x20b402c88230a0a 0x1a401d85b10aea 0x1ff2020c0010936)) (q (w 0xe1202cc04100b2 0x27fc22580b9055a 0x13406d82590f3e 0x141401f82b70cee) (w 0x1ff43f880590fe6 0x126c008803b0082 0x1f0a008c00100d2 0x1fdc099800d0112)))))) (q (q (q (q (q (w 0x46008803b056e 0x1f1a01dcf05103d 0x420c856b031a 0x16600082588083) (w 0x420e80a5082d 0x6bc04a81ca80d3 0x1b340bd817f009a 0x2ac17b40719122)) (q (w 0xdbc43883d90f4a 0x1fba052c2b70aea 0x2ae3fa87f1109e 0x11c415b812d0101) (w 0x26e04d82b68103 0x2bf44f780810959 0x9240448c4113f2 0x1c006818d09f2))) (q (q (w 0x5f44e940818002 0x106c5d58afd09ea 0xfc0248085032a 0x1f440408007001a) (w 0x32024c0af0b6a 0x1d9c74940818136 0xadc01f8c61011a 0x2bc02485b7001a)) (q (w 0x8b2040c0810022 0x13e44fc8b1500de 0x1240068081031a 0x1ab403f406f8002) (w 0x1fe03780490102 0xadc63086c31d25 0x1fc0ca816b0cf6 0x126037800d0092)))) (q (q (q (w 0x1fe43cf82f70ff9 0x1be24180a50fea 0x63404482591882 0x124006802d0fc6) (w 0x13fa03fc0010022 0xa5a03fc07f0092 0x12465e83d100de 0x3401687e3031a)) (q (w 0x3c2008c0010022 0x440bd802b046a 0x5ac33d807f0092 0x29b2008c04909fe) (w 0x16b4020406f831a 0x106000818d03d6 0x184401f802b1c95 0x124006806f0082))) (q (q (w 0x4602484ff0022 0xfdc65d835506e9 0x1d6a015c48b090a 0x39942f74049819e) (w 0x42a3406f8a6a 0x206000853e80ff 0x150a044c00107cd 0x42a2409b8002)) (q (w 0x2e600084ce814b 0x283205ec00109a5 0x421940bf8002 0x3260008a628183) (w 0x247a065c00114d5 0x467840cd8002 0x3760008cbc81b7 0x3b8206fc0010801))))) (q (q (q (q (w 0x477240e18002 0x3a600085e881c7 0x542075c0011109 0x449140ed8002) (w 0x3c6000817481df 0xcea079c00107a1 0x419540f58002 0x3e600082b881ef)) (q (w 0x28b2000c0011151 0x2ccc1b980810b0e 0x1f4207dc5ad0832 0x6e43e840a98152) (w 0x3fe0fc87d081fb 0x1f42081c25d0fa1 0x277c3e84105845e 0x42e08687d0820f))) (q (q (w 0x1f42086c5370fa1 0x35543e840b7816e 0x44610e8a3a821f 0x1f4208bcc0b0fa1) (w 0x3bc3e840eb81d6 0x4660a987d081df 0x1f4208dc7670fa1 0x87408e412197be)) (q (w 0x48e19787d0823b 0x1b2092c21d0391 0x1a43e8406d843a 0x30e06187d080d3) (w 0x18b2093ccd30fa1 0x292094c58316ce 0x4ae20d80a58812 0x19f41a881791215)))) (q (q (q (w 0x62c079412f89de 0x2ce059803e81e7 0x4c627788911dea 0x4de59a806b07b5) (w 0x2042034c26500d1 0x4e64028801008e 0x1eca09dc0631089 0x4f626c86e30ab6)) (q (w 0x28e0db80630145 0x4a659a81290c61 0x8638080210df1 0x5a0a1c0111011) (w 0x4bc0a141498022 0x4be00882610fee 0x1be29a82b500dd 0x20020a5c12f0582))) (q (q (w 0x2dc2a740498092 0x153a0a6c1490296 0x52e0a4814b005e 0x52c40580491009) (w 0x734008812f0292 0xcf423c4049829a 0x30c1de84fd093e 0x52e024884c8187)) (q (w 0x4ee41084af0275 0x20f40d983530ab1 0x7bc134859b0b76 0x6f4126823109ca) (w 0x141439c84ef0cfa 0x28a417082db1542 0x396a0a8c4d90dc6 0x16ec39b883d0586))))))) (q (q (q (q (q (q (w 0x5441188b7500a6 0x141439c84ef0cfa 0x1b8c51482db1542 0x4bc0a5884709b2) (w 0x50c0a486190fee 0x30c010881880a7 0x1f0c3d587910a62 0x136c27485bd11a6)) (q (w 0x8c45ba84ed09ca 0x2a8430c81bd0176 0xb6c423816b0e12 0x124097862106a2) (w 0x50c0a580530292 0x1240a240219066 0x3b52010c0210286 0x15426a84f90bbe))) (q (q (w 0x1f0c252818701ba 0x52401087f7036e 0x13bc44884d90ed2 0x18843d54049829a) (w 0x1260a1804900a7 0x6dc3e1805900a5 0x1fdc00888090262 0x8601081490092)) (q (w 0x4942d0812908c1 0x1262be85ab023a 0xb2a029c0c70041 0x15627786cd035e) (w 0x14c3fb883d051a 0xb042a7806f00b3 0x313c08f406f8292 0x14c037857d0092)))) (q (q (q (w 0x1260a480210582 0xe341c984e50c01 0x176435785970eaa 0x1da4485823f0496) (w 0x2cba029c61909b2 0x362037cd2503fe 0x30e29484830eee 0x3043dc806716fd)) (q (w 0x5ec4018a3d025a 0x4400b81390aea 0x224402c854f0042 0x5e3fb804909de) (w 0xa1c03780c3034d 0x12409b8d25081e 0x19e02c802100d6 0x4f4033813b0061))) (q (q (w 0x5c0a480590092 0x322018c0211a4a 0xd1420785d90766 0x14c3d34067826e) (w 0x1df421280c1134a 0x3494160806900ce 0x1762029c2e105b6 0x2e41a583b3075e)) (q (w 0x177c31884d50b0e 0x39c06080570906 0x1da42a7801100a6 0x188402c80211a4a) (w 0x5040968aa1047e 0x13643718a29056e 0x5c0a480310fee 0x1f2a00bc0211a4a))))) (q (q (q (q (w 0x1e92018c13d018a 0x172029c0fb00ce 0x6dc02c80210146 0x4b4550823f0c42) (w 0x1763fb82b70282 0x1743de80c50f49 0xadc11f814100a6 0x6dc01886211542)) (q (w 0x52402480590042 0x349400b87f70286 0x12442640178042 0x20cc02388188063) (w 0xc401080af0b5a 0x3ec05940478fee 0x1240108149002e 0x3142124049808e))) (q (q (w 0x442d482b702b2 0x13643718a290042 0x50c01880470092 0x8200bc0170fee) (w 0x5e3f180170026 0x2a82010c0df1065 0x13a018c84d041a 0xd4410182510556)) (q (w 0x4cc030890b0dba 0x3ac06d8364808f 0x10640524049857a 0x50c0e680ee809f) (w 0x166362814280a7 0x14e02985ad015d 0x202202ec34d0111 0x5c0298011002a)))) (q (q (q (w 0x5e0298818802b 0xee409803b0b81 0xd5400d87030ac1 0x1f0a00dc4bd0076) (w 0x1b0c3c8403b808e 0x1ee424180f6808f 0x20040538a3d0bf2 0x18602980110fda)) (q (w 0xb7457f838f0ffd 0x124c21b8b4b0cc6 0x17c096804d012e 0x1e7c15b803f0bf2) (w 0xd543c28b2d03d2 0x1c1c02987ef0176 0x1da427786ed0a0e 0x1360b5871709b2))) (q (q (w 0xea033c0531bf1 0x135c3c8403b81e6 0xec035c81900d3 0x141c3838061009a) (w 0x52402984ef1122 0x3cc459403b802a 0x13405d878e809b 0x54008803b100e)) (q (w 0xee0a484ef1122 0x14c0b587170155 0x3cc0ac82b6809b 0xec0a48061802a) (w 0x1c1c029806a80df 0x134037806b8a0e 0x1840ad404d8076 0xec02687f510e2)))))) (q (q (q (q (q (w 0x52402984ef1122 0x18c033403b908e 0x13bc44884af01e6 0xec0a4806b002a) (w 0x1ec40d404d907a 0xec02984af009a 0x17b2030c061009b 0x1843fb40638922)) (q (w 0x50c03180310292 0x5242a7804d0022 0xee423803b002a 0x54079801100da) (w 0x31ac3dc40158292 0x14c00887ed18da 0x19ec00a80b50d8a 0x2dc01d801102d6))) (q (q (w 0x56063884700b2 0x540088f71002d 0x187a00ac2fb0023 0x212c4268101132e) (w 0x5e26c875d0fc6 0x4201dc30d0021 0xa94066404d861e 0x445ed83070216)) (q (w 0x16613a801080a7 0x42030c3090021 0xc1400840638532 0x1ae18c801080cf) (w 0x42036c3070021 0x324c008406f91e2 0x28e07f801080f7 0x42052c30b0021)))) (q (q (q (w 0xc0c00840ab8542 0x2d618b80108167 0x42056c0ad0021 0x14cc00840b98a5e) (w 0x30608580108177 0x42061cd630021 0x2f2400840c59ae6 0x36607080108193)) (q (w 0x4206dcaf50021 0x3b400840dd8bb6 0x3865da801081bf 0x42073c0f10021) (w 0x12c00840ed8232 0x3c60e780108097 0x4207bc14f0021 0x2f6c00840398072))) (q (q (w 0x3fe372801081f7 0x42080c9290021 0x540d840d581aa 0x46600a81348217) (w 0x1c2008c0f90021 0x39441e4015802a 0x12bc41988471032 0x141c38384d90e52)) (q (w 0x1c6077816b0e2e 0x3e64878df5034d 0x47640289110bf9 0x3fc031836303a1) (w 0x4740118044823f 0x207a022c4af09de 0x48208ec49714f2 0x16c40a41218206))))) (q (q (q (q (w 0x252c03e405b9062 0x211c41988191096 0x2062092c0ef00fb 0x17c198883d0056) (w 0x15c09680cd086e 0x136439484af02f6 0x141c38384ef1122 0x1c407780a300b6)) (q (w 0x10dc067847c8057 0x1140b585ef0e2e 0x3bc038854f009a 0xb2c042808e808b) (w 0x16e366889102fe 0x1f6c3f583870f69 0xec75f805b0fca 0x2824404408f8502))) (q (q (w 0x1f8a094c23f019f 0xa04047812900b6 0x136437186fb00da 0x12bc03c84ef1122) (w 0x3bc022807d0176 0x116038854f0056 0xa4402540218042 0x12e2b4804a80f3)) (q (w 0x84434a80f10049 0x158c07683330012 0x1c403780b90b86 0x8403c802b01c2) (w 0x31c022802d0a9e 0x48c01380ea8043 0x2a407c40278152 0xaf405680fb0012)))) (q (q (q (w 0x2cc4f0810c8057 0x20a40728824808b 0x213c41f406f9026 0x5ec037881901ae) (w 0x1ca4384871700ae 0x13bc26c816b1122 0x1d6c3dd405781de 0x157403584830226)) (q (w 0x4940778057108e 0x19c29a40578042 0x209c43c873080cf 0x8402b80ef109a) (w 0x3fa010c0c71066 0x1eaa02bc07b01aa 0x49c0d340198032 0x1be145802080d7))) (q (q (w 0x13dc2e780cb08a1 0x24c03480d080e3 0x5c0b587090cf6 0x1c406388471032) (w 0x112438b847d0906 0x3fc066816b086e 0x14c010806f0182 0x14074405380de)) (q (w 0x14e060806f00a6 0x276c1a5835d0111 0x13cc19e8e4c80d3 0x1034054806880e3) (w 0x1c015854f023e 0x1e0108071057a 0x2762015c0a3023d 0x6b406c86e11a4a)))))))) (q (q (q (q (q (q (w 0x1f8a034c4f705ba 0x940d4894b065a 0xa0407d80071d7e 0x153c015806d086e) (w 0xf8c223407d80a6 0x45c3f180f7030e 0x24034828100fa 0x153c015806d015a)) (q (w 0x2d6a03ec02100a6 0x10dc03e80851296 0x27841448053000e 0x2b4036800900d2) (w 0x153c01080710056 0x5dc040400980a6 0x13dc6a7839b075e 0x202034c0cd086e))) (q (q (w 0xfca03ecd4f1396 0x278413f408f847e 0xc034854f00e2 0x14c0048021000e) (w 0x252c4648b5a8127 0x1640d381211032 0x1ec06684370126 0x14c00380090006)) (q (w 0x17c1728c848127 0x1b3401f8489058e 0x47442140a989de 0x11404940a98152) (w 0xc010807100d2 0x1a602980070012 0x31c32388ad1a9d 0x12544ac407189ee)))) (q (q (q (w 0x943d580851296 0x3afc0d380fd1b46 0x24e07d884b014a 0x7a423e849508bd) (w 0x24c0b580a90e2e 0x1a4425806d0502 0x2400180cd086e 0x1e0108053000e)) (q (w 0x2601b80870671 0x1364371804d1012 0xde01080c7108e 0x3d64029c2fd1099) (w 0x209c0b5867b0076 0xdc00b8007006e 0xde042803e802f 0x202426c86e30011))) (q (q (w 0x31c00b4009908e 0x13405986ca802f 0xee2a7801700c2 0xb1c46682e5014d) (w 0x1c2401f8489092e 0x1a627786cd02d6 0x26010803b0011 0x1c05180370091)) (q (w 0xdc03b8026806f 0x9e003803b0146 0xb2408580511199 0x142c02240378d9a) (w 0xdc0428146808b 0x18c02287e302fe 0x38c2c740458146 0x69c01983e303ce))))) (q (q (q (q (w 0xa0402c8069058e 0x1ec01b81a90ace 0x1b340b5867b0a9e 0x1143f1800509de) (w 0xec2a780170042 0x240b5867b09de 0x1b8c0478007004e 0x16063803b09b2)) (q (w 0xa043f1805b09dd 0x3afc0fa400780da 0x212c07d87e3000e 0x7a43c84005800a) (w 0x1631e8004800f 0x2603d806100d5 0x20640048195008d 0x26145816b0cf6))) (q (q (w 0x2142448e2d0049 0x5e27786cd007e 0x1b41408ebf0236 0x84030828b0012) (w 0x13dc1a140098c7a 0xc4423402789f6 0x10344e880271012 0x2401081e9057a)) (q (w 0x38444264031800a 0x24e44e98379021e 0x106c07980010102 0x8420689d1004e) (w 0x615e890f1842 0x211c10683370f55 0x2143f188090002 0x5ac33d800902fe)))) (q (q (q (w 0x1401884ef0dda 0x9e241847c8003 0x33421b8a451031 0x4060816b0e2e) (w 0x20f2000c63d018e 0x1c5c4138819109e 0x4037816b0063 0x3b2403380708003)) (q (w 0x2da2019c0af020e 0xebc076842f0716 0x31c7268d4f00fa 0x19408b40378516) (w 0x2f406680030146 0x36c1be86290716 0x32a401b84f913a6 0x41c08480bb0516))) (q (q (w 0x298201bc033015e 0xac08281a70106 0xae083807b0146 0xccc606803512c1) (w 0xae06d802b022e 0xac04e80a100c5 0x1ec746402b81b6 0x33421b832c806b)) (q (w 0x45c01280030352 0x7a001cc0d0502 0xf3c505845705b6 0x29c23f8481144e) (w 0xc3858719010a 0x211c3f1894b00b6 0xd460682811032 0x13d44e980db0056)))))) (q (q (q (q (w 0x2401b808109f2 0x41c01980bb018e 0x14000828b015e 0x10dc0bb40038042) (w 0x1400189d1017e 0x18b2001c63d0042 0x242a00fcca9077a 0x211c02f8c85041a)) (q (w 0x1eea015c1d1086e 0x3fa005ced70016 0x78c05880170052 0x16440f2818706c2) (w 0x1ad40da800b1b02 0x7540078bd30c62 0x2ac16582c70352 0x20400f802b0502))) (q (q (w 0x1b3438480850136 0x19ec039896509de 0xfc15b87e302d6 0xa2c05781070006) (w 0x140048001018e 0xedc76c400b8042 0x5c43e1400f803e 0x2594005800f00fe)) (q (w 0x31c0b5867b00e6 0x1400080030516 0xa0400c40038042 0x9c21b81d10fc6) (w 0x13bc0b287170d9a 0xc24184a502d6 0x4057828b020e 0x601080050012)))) (q (q (w 0x1eaa001c0c300d9 0x242c1798253000e 0x84425880906a2 0x160008847005a) (w 0x67c2ff80970ce1 0x69c06482a90f86 0x242c14881d7049a 0x211c09f82d106a2)) (w 0x20240b5867b00f6 0x1e4138819005a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15436529710),(1,824253301218672794),(2,1117024664420048942),(3,594277112915034344209756045330),(6,1835201),(8,12282126450),(9,1974503),(10,1950121317726871599),(13,103372308198059129263292531),(14,1396179110094749715),(17,14697832545),(18,792727004046802990),(22,1581239),(23,1892559),(24,1932170698610557043),(28,124259445170290),(30,76171477306276167078764686),(31,14),(32,8892344073304822784157),(33,139104395567159),(37,76171514195260712051695731),(38,2072769),(39,8892402623948269027470),(41,1134992876125446235),(42,56628540227631),(43,1121496924006006830),(46,1071971074416164935),(47,671814),(48,1581237),(54,11946770586),(55,15436734510),(58,1013430877135978523),(60,136901479964718),(61,11611234350),(68,1071971074416623758),(78,79724190720046),(79,745491),(80,79724190687278),(81,11476754478),(82,1581229),(87,238),(90,2072749),(91,1892398),(97,100617327837352),(98,824252201572737178),(99,1974318),(103,21476409392),(110,100616723710066),(111,120410348904595),(115,12281856078),(122,1085491219147604110),(127,94018043166766),(128,100617327558790),(129,97318121644078),(133,1950121314505506822),(136,76171514199764864320585775),(138,123159932985432),(140,513446095406686255),(149,8781663602812097011854),(181,428),(192,1687599),(204,126449206550542),(230,16106659887),(253,226507516026935),(258,2351296),(275,11142297321521979711530),(304,16107700271),(307,106114483224721),(309,1085498365972947089),(316,1558331241366708315),(328,100616656707630),(347,26),(415,63228026109981),(428,30830486416546749686562822),(438,891425031574052344718489354278),(528,1499200),(558,916151800548384049514617913360),(620,413),(631,432),(642,420),(643,424),(694,1013430326574817395),(703,1135039612752502985),(746,463901001343385614),(781,136343804370992),(787,1116992773347090480),(793,50033282596893),(795,1117015867520663641),(798,155),(827,3449143),(842,100616522227758),(860,97318390079534),(866,7583834159),(870,3547447),(907,3514711),(925,3481959),(936,3449203),(1096,3547423),(1109,11437526296992653131814),(1138,3481903),(1149,5906153498),(1157,532528),(1173,15503990991),(1175,3416411),(1223,19646963250823611354791942),(1226,105561236906039),(1232,1116976274834137143),(1246,1085491220020134095),(1257,123709890977992),(1283,819734300642893839),(1318,106114214789265),(1322,100616656593031),(1383,19193782319),(1411,981890280205058075),(1465,1121528812259319953),(1516,1819489987075645487),(1575,1859699),(1581,113259361722383),(1668,106114214731921),(1752,9664061455),(1777,126447528566823),(1841,222654258888719),(1844,15503941839),(1967,8486322008206566809616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573744 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x34c07f869505a1 0x662003c001000e 0xe2004c08d07f6 0x5ac38b854f0036) (w 0x14003400b8002 0x2954005400780de 0x28c00380c30202 0x14000806f00f6)) (q (w 0x8fc4858b06800f 0x5fc15b8085004a 0xa442778891005a 0x18d405a806d0186) (w 0x2e0008007000a 0x37414880c500a5 0x40c35c80c2801f 0x28404e8100802f))) (q (q (w 0x117400b800f004a 0x1b414088190012 0x14143a8800b104e 0x1400380dd1096) (w 0x16000884700de 0xb4c0b580df0061 0x1ec02b80c30022 0xa003c00100f2)) (q (w 0x12c0364003816a 0x1e400380dd0006 0x31c0378001000a 0x10f402f40018c7a) (w 0x5ac38b847f0c6e 0x605b80008007 0x34002c1950255 0x29340ca800c800f)))) (q (q (q (w 0x246d8803e8013 0x202400080a5034e 0x2642380010d8a 0x2e14282db0589) (w 0x398a007cde30001 0x212c5ec88ab051e 0x141c47285d5044e 0x2e28286770016)) (q (w 0x2c01f82210c35 0x1f8c000800f107a 0x2062005c04d1012 0x22c3c881a716e6) (w 0x1f8c021803f0132 0x2e00480010016 0x26440c803d0019 0x3e000803f010a))) (q (q (w 0xb22008c41d00b9 0x6bc2828677132a 0x7ec40340179096 0x136400780171086) (w 0x2c00487e30002 0x3e02a80008017 0x155c1b681d90591 0x2dcc3c74017835e)) (q (w 0x6604c808b102e 0x178c3c8801100bd 0xa3c731873d002e 0x18642dc85ad001e) (w 0x141433b85070e76 0x2064000808b010a 0x3e000803f0132 0x1e3c0d385ad04d5))))) (q (q (q (q (w 0x2640458019102e 0x2c000800f007e 0x33a004c7e30012 0x1364371800900c2) (w 0x2444c788088017 0xaa400e803f012a 0x1840d785050cee 0x441e80090016)) (q (w 0x98400040098fc6 0x3e11182c88017 0x24009804d0015 0x189c366800e8023) (w 0x2007c9a109de 0x27c1ac40178302 0x454001863706d6 0x22c00387908007))) (q (q (w 0x4005803f010a 0x1e00480170b62 0x10f4319818b0f71 0x20ca00cc8030f0e) (w 0x313c088884b0046 0x1d447d401b8002 0xd344de848308ca 0x15b404489d30696)) (q (w 0x16c400d84190afe 0xa00dc03f010a 0xe04a8091078a 0x6400781911b61) (w 0xc07a804f0712 0xfc042808b0036 0x1c08885b10aa6 0x2400b8c4f0022)))) (q (q (q (w 0x39a400b40038002 0x9e4413400f8012 0x5fc34f892f109a 0xe2419f878a8033) (w 0x22c07a80050efe 0x340208019010a 0x40038003001e 0x2400b85b10022)) (q (w 0x16b40e684210fc6 0xe00b8001015e 0xc0738acf0001 0x1e0178016800b) (w 0x201c004c01509dd 0xf1407380010fb2 0x2a007c003002e 0x3e007800b8026))) (q (q (w 0xc00080090f51 0x4417181188023 0x3c3f180030002 0x5c1e280e70016) (w 0x24000400b8006 0x1f8c003883d0006 0x242a003c00b005a 0xfc04a810b0446)) (q (w 0x2024000800309de 0x81400240098fc6 0x1840d340058012 0x140c78d0904ce) (w 0x340024007800e 0x42c4958f5e8013 0x22c503809518b6 0x1c00084ef007e)))))) (w 0xc0028009005a 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h11 h16 h31 h53 h55 h59 h61 h79 h92 h94 h95 h107 h117 h123 h125 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u43 := (R (R (R Z4119 u53 53) u107 107) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2573744 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4067,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1076,Z2028,(R Z2989 u50 50)⟩,⟨(R Z296 u66 66),Z1235,(R (R (R u43 (R Z2196 u11 11) 43) u47 47) u59 59),Z3352⟩,⟨(R Z509 u66 66),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2364,Z3670⟩,⟨(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),(R u98 Z1839 98),Z2680,Z3900⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4113,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1132,Z2052,(R Z3093 u59 59)⟩,⟨Z332,Z1280,Z2266,Z3463⟩,⟨Z606,(R u94 Z1541 94),(R (R Z2430 u79 79) u107 107),Z3739⟩,⟨(R u82 Z906 82),Z1905,Z2793,Z3925⟩⟩,⟨⟨⟨Z187,Z4155,Z187,Z187⟩,Z1184,(R u43 Z2080 43),(R u94 Z3221 94)⟩,⟨Z392,Z1341,Z2309,Z3543⟩,⟨(R u15 Z634 15),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2483,Z3823⟩,⟨Z960,(R u98 Z1950 98),(R Z2880 u55 55),Z3955⟩⟩,⟨⟨(R u65 Z231 65),Z1216,(R u34 Z2135 34),(R u63 Z3274 63)⟩,⟨(R u65 Z441 65),Z1399,Z2337,Z3613⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z1793 u97 97) u107 107),Z2627,Z3861⟩,⟨(R u82 Z1008 82),Z2006,Z2922,Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z4074 u53 53) u117 117),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1103 82),Z2033,Z2995⟩,⟨(R u15 Z305 15),Z1242,(R u43 Z2227 43),Z3412⟩,⟨(R (R Z560 u79 79) u107 107),(R u94 Z1527 94),Z2369,Z3686⟩,⟨Z817,Z1852,Z2691,Z3906⟩⟩,⟨⟨⟨Z139,Z4129,Z139,Z139⟩,(R (R Z1153 u31 31) u55 55),Z2056,(R (R Z3118 u123 123) u128 128)⟩,⟨Z345,Z1288,(R Z2270 u107 107),Z3488⟩,⟨(R Z616 u92 92),(R u94 Z1547 94),(R (R Z2459 u16 16) u47 47),Z3758⟩,⟨Z917,(R u34 Z1917 34),(R (R Z2804 u114 114) u117 117),Z3934⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z4159 u53 53) u117 117),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1192,Z2097,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z401,(R (R (R Z1366 u11 11) u31 31) u59 59),(R Z2323 u125 125),Z3575⟩,⟨Z651,(R u98 Z1739 98),(R Z2487 u128 128),Z3830⟩,⟨(R Z964 u81 81),Z1971,Z2886,Z3959⟩⟩,⟨⟨(R u65 Z238 65),Z1223,(R u98 Z2151 98),Z3320⟩,⟨(R u65 Z449 65),Z1404,Z2343,Z3617⟩,⟨(R u94 Z700 94),(R u34 Z1800 34),(R Z2642 u123 123),Z3873⟩,⟨Z1023,Z2010,Z2947,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4078,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u94 (R u82 Z1113 82) 94),Z2041,Z3007⟩,⟨(R u15 Z314 15),(R Z1260 u17 17),(R u43 Z2231 43),Z3437⟩,⟨Z565,(R u94 Z1532 94),Z2375,Z3716⟩,⟨Z821,Z1880,(R Z2696 u114 114),(R (R Z3913 u53 53) u117 117)⟩⟩,⟨⟨⟨Z172,Z4135,Z172,Z172⟩,Z1162,Z2061,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R Z351 u79 79),(R u18 Z1303 18),Z2283,Z3495⟩,⟨(R u15 Z620 15),(R u94 Z1551 94),Z2465,Z3763⟩,⟨Z936,(R u98 Z1936 98),(R u127 Z2849 127),Z3938⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4163,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1200,(R (R Z2114 u97 97) u107 107),(R u63 Z3266 63)⟩,⟨Z405,(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2327 u125 125),Z3582⟩,⟨Z663,(R u43 Z1754 43),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3837⟩,⟨(R Z969 u81 81),(R (R Z1984 u47 47) u55 55),Z2901,(R (R Z4029 u53 53) u117 117)⟩⟩,⟨⟨Z261,Z1227,(R u98 Z2158 98),Z3325⟩,⟨Z460,Z1412,Z2354,Z3632⟩,⟨(R u94 Z713 94),(R u34 Z1812 34),(R Z2646 u123 123),Z3881⟩,⟨(R (R Z1048 u17 17) u53 53),Z2015,(R (R Z2961 u123 123) u125 125),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4109 u53 53) u117 117),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u94 (R u82 Z1120 82) 94),Z2045,Z3071⟩,⟨(R u15 Z320 15),Z1268,Z2240,Z3454⟩,⟨Z595,(R u94 Z1536 94),Z2381,Z3724⟩,⟨(R Z825 u79 79),(R (R Z1899 u97 97) u117 117),Z2767,Z3917⟩⟩,⟨⟨⟨Z176,Z4139,Z176,Z176⟩,(R Z1179 u95 95),(R u43 Z2065 43),(R (R Z3199 u30 30) u61 61)⟩,⟨(R Z377 u16 16),(R u82 Z1323 82),(R (R Z2300 u47 47) u61 61),Z3525⟩,⟨(R u15 Z630 15),(R (R (R Z1629 u16 16) u30 30) u31 31),Z2472,Z3787⟩,⟨Z949,(R u98 Z1943 98),Z2859,Z3946⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4167,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1212,(R u34 Z2122 34),(R u63 Z3270 63)⟩,⟨(R u1 Z424 1),(R (R Z1393 u95 95) u123 123),Z2331,Z3591⟩,⟨(R Z667 u79 79),(R Z1769 u33 33),(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨(R u18 Z985 18),Z1993,(R Z2909 u128 128),Z4035⟩⟩,⟨⟨Z277,Z1231,Z2166,Z3335⟩,⟨Z486,Z1420,Z2359,Z3641⟩,⟨(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),(R u98 Z1829 98),Z2665,Z3885⟩,⟨Z1063,Z2020,Z2968,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4069,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1077 18),Z2029,(R Z2990 u50 50)⟩,⟨(R Z298 u66 66),Z1236,Z2223,Z3366⟩,⟨(R Z510 u66 66),(R u94 Z1478 94),Z2365,Z3680⟩,⟨Z814,(R u98 Z1840 98),Z2681,Z3901⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4124,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1135,Z2053,(R Z3094 u59 59)⟩,⟨Z333,(R Z1282 u81 81),Z2267,Z3464⟩,⟨(R Z612 u92 92),(R u94 Z1542 94),Z2435,Z3741⟩,⟨(R u82 Z907 82),(R u34 Z1906 34),Z2794,Z3928⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4156,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1187,Z2083,(R u94 Z3222 94)⟩,⟨Z398,Z1343,Z2313,Z3560⟩,⟨Z637,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2484 u128 128),Z3826⟩,⟨Z961,Z1955,(R Z2881 u55 55),(R (R Z3956 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z232 65),Z1217,(R u34 Z2137 34),Z3317⟩,⟨(R u65 Z443 65),Z1400,Z2339,Z3614⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z1794 u97 97) u107 107),Z2630,Z3864⟩,⟨(R u82 Z1009 82),Z2007,Z2932,(R (R Z4045 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4075,Z88,Z88⟩,(R u94 (R u82 Z1107 82) 94),Z2034,Z2997⟩,⟨(R u15 Z308 15),Z1247,(R u43 Z2228 43),Z3417⟩,⟨(R (R Z561 u79 79) u107 107),(R u94 Z1528 94),Z2370,Z3688⟩,⟨Z818,Z1854,Z2692,Z3908⟩⟩,⟨⟨⟨Z141,Z4130,Z141,Z141⟩,(R (R Z1154 u31 31) u55 55),Z2057,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R Z347 u79 79),(R u18 Z1290 18),(R Z2271 u107 107),Z3489⟩,⟨(R Z617 u92 92),(R u94 Z1548 94),(R (R Z2460 u16 16) u47 47),Z3759⟩,⟨Z922,(R u34 Z1922 34),(R u127 Z2837 127),(R (R Z3935 u53 53) u117 117)⟩⟩,⟨⟨⟨Z194,(R (R Z4160 u53 53) u117 117),Z194,Z194⟩,Z1196,Z2109,(R u127 Z3260 127)⟩,⟨Z402,(R (R (R Z1367 u11 11) u31 31) u59 59),Z2324,Z3578⟩,⟨Z652,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2488,Z3831⟩,⟨(R Z965 u81 81),(R (R Z1979 u47 47) u55 55),Z2891,Z3960⟩⟩,⟨⟨(R u65 Z239 65),Z1224,(R u98 Z2152 98),Z3321⟩,⟨(R u65 Z450 65),Z1406,Z2344,Z3618⟩,⟨Z702,(R u34 Z1801 34),Z2643,Z3874⟩,⟨Z1025,Z2011,Z2948,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4104,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1114 82),Z2042,(R Z3015 u114 114)⟩,⟨(R u15 Z315 15),Z1262,(R u43 Z2232 43),Z3445⟩,⟨(R (R Z587 u11 11) u16 16),(R u94 Z1533 94),Z2378,Z3719⟩,⟨Z822,Z1882,(R Z2697 u114 114),Z3914⟩⟩,⟨⟨⟨Z173,(R (R Z4136 u53 53) u117 117),Z173,Z173⟩,Z1168,Z2062,(R (R Z3123 u92 92) u128 128)⟩,⟨(R Z352 u79 79),(R u18 Z1308 18),Z2285,Z3496⟩,⟨(R u15 Z621 15),(R u94 Z1552 94),Z2466,Z3764⟩,⟨Z937,(R u98 Z1937 98),(R u127 Z2850 127),Z3939⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4164,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1202,(R (R Z2116 u97 97) u107 107),(R u63 Z3267 63)⟩,⟨Z406,(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2328 u125 125),Z3585⟩,⟨Z664,Z1756,Z2594,Z3840⟩,⟨Z970,Z1985,Z2904,Z4030⟩⟩,⟨⟨Z262,Z1228,(R u98 Z2160 98),Z3327⟩,⟨Z471,Z1413,Z2356,Z3635⟩,⟨Z715,(R u98 Z1826 98),Z2647,Z3882⟩,⟨Z1051,Z2016,(R (R Z2964 u123 123) u125 125),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4110,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1121 82),Z2046,Z3086⟩,⟨Z323,Z1273,Z2261,Z3458⟩,⟨Z598,(R u94 Z1538 94),(R u127 Z2411 127),Z3733⟩,⟨(R Z826 u79 79),(R (R Z1901 u97 97) u117 117),Z2768,Z3918⟩⟩,⟨⟨⟨Z184,Z4140,Z184,Z184⟩,(R Z1180 u95 95),(R u43 Z2067 43),(R (R Z3200 u30 30) u61 61)⟩,⟨(R Z378 u16 16),(R u94 (R u82 Z1331 82) 94),(R (R Z2302 u47 47) u61 61),Z3538⟩,⟨(R u15 Z631 15),(R (R (R Z1630 u16 16) u30 30) u31 31),Z2474,Z3789⟩,⟨Z950,(R u98 Z1944 98),Z2872,Z3949⟩⟩,⟨⟨(R u65 Z225 65),Z1213,(R u34 Z2128 34),(R u63 Z3271 63)⟩,⟨(R u65 Z434 65),Z1395,Z2332,Z3593⟩,⟨(R Z668 u79 79),Z1778,(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨(R u82 Z997 82),Z1999,(R Z2910 u128 128),Z4038⟩⟩,⟨⟨Z282,Z1232,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3337⟩,⟨Z488,Z1447,Z2361,Z3651⟩,⟨(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47),(R u98 Z1836 98),(R Z2673 u50 50),Z3886⟩,⟨(R (R Z1071 u81 81) u117 117),Z2021,Z2971,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4070,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1083 18),Z2030,Z2992⟩,⟨Z300,Z1239,(R u43 Z2224 43),Z3385⟩,⟨Z541,(R u94 Z1479 94),Z2367,Z3683⟩,⟨Z815,(R u98 Z1841 98),Z2682,Z3902⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4127,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1141,Z2054,(R Z3096 u59 59)⟩,⟨Z336,(R Z1285 u81 81),Z2268,Z3465⟩,⟨(R Z614 u92 92),(R u94 Z1545 94),Z2446,Z3745⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),Z2795,Z3930⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4157,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1190,(R Z2089 u33 33),(R u94 Z3223 94)⟩,⟨Z399,(R (R Z1363 u31 31) u59 59),Z2315,Z3572⟩,⟨Z638,(R u98 Z1735 98),(R Z2485 u128 128),Z3827⟩,⟨Z962,Z1958,(R Z2883 u55 55),Z3957⟩⟩,⟨⟨(R u65 Z233 65),Z1218,(R u98 Z2145 98),Z3318⟩,⟨(R u65 Z446 65),Z1401,Z2341,Z3615⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z1796 u97 97) u107 107),Z2633,Z3866⟩,⟨(R u82 Z1012 82),Z2008,(R (R Z2933 u59 59) u61 61),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4076,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1108 82),Z2039,Z3003⟩,⟨(R u15 Z309 15),Z1248,(R u43 Z2229 43),Z3420⟩,⟨(R (R Z563 u79 79) u107 107),(R u94 Z1529 94),Z2371,Z3691⟩,⟨Z819,Z1867,Z2693,Z3909⟩⟩,⟨⟨⟨Z158,Z4131,Z158,Z158⟩,(R (R Z1155 u31 31) u55 55),Z2059,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R Z348 u79 79),(R u18 Z1297 18),(R Z2273 u107 107),Z3491⟩,⟨Z618,(R u94 Z1549 94),Z2462,Z3760⟩,⟨Z934,(R u34 Z1924 34),(R u127 Z2840 127),Z3936⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z4161 u53 53) u117 117),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1197,(R (R Z2111 u97 97) u107 107),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z403,Z1381,(R Z2325 u125 125),Z3579⟩,⟨Z653,Z1746,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3833⟩,⟨(R Z966 u81 81),(R (R Z1982 u47 47) u55 55),Z2897,Z4019⟩⟩,⟨⟨Z244,Z1225,(R u98 Z2154 98),Z3323⟩,⟨(R u65 Z452 65),Z1407,Z2345,Z3619⟩,⟨Z704,(R u34 Z1802 34),(R Z2644 u123 123),Z3875⟩,⟨Z1037,Z2013,(R (R Z2959 u123 123) u125 125),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4105,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1115 82),Z2043,(R Z3016 u114 114)⟩,⟨(R u15 Z317 15),Z1264,(R u43 Z2233 43),Z3449⟩,⟨(R (R Z588 u11 11) u16 16),(R u94 Z1534 94),Z2379,Z3721⟩,⟨Z823,Z1887,(R Z2699 u114 114),Z3915⟩⟩,⟨⟨⟨Z174,Z4137,Z174,Z174⟩,(R Z1176 u95 95),Z2063,Z3177⟩,⟨Z353,(R u94 (R u82 Z1319 82) 94),(R (R Z2297 u47 47) u61 61),Z3505⟩,⟨(R u15 Z622 15),Z1606,Z2468,Z3773⟩,⟨(R Z940 u17 17),(R u98 Z1938 98),(R u127 Z2852 127),Z3944⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4165,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1210,Z2117,(R u63 Z3268 63)⟩,⟨(R u1 Z411 1),(R (R Z1391 u92 92) u123 123),Z2329,Z3587⟩,⟨(R Z665 u79 79),(R u43 Z1763 43),(R (R Z2615 u55 55) u59 59),Z3847⟩,⟨(R u18 Z972 18),Z1986,(R Z2906 u128 128),Z4033⟩⟩,⟨⟨Z275,Z1229,(R u98 Z2161 98),Z3328⟩,⟨(R Z483 u2 2),Z1414,Z2357,Z3637⟩,⟨(R u94 Z716 94),(R u98 Z1827 98),Z2652,Z3883⟩,⟨Z1052,Z2017,Z2965,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4111,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1129,Z2047,Z3087⟩,⟨Z329,Z1274,Z2262,Z3460⟩,⟨Z600,(R u94 Z1539 94),(R u127 Z2416 127),Z3735⟩,⟨(R Z827 u79 79),(R (R Z1903 u97 97) u117 117),Z2773,Z3923⟩⟩,⟨⟨⟨Z185,(R (R Z4153 u53 53) u117 117),Z185,Z185⟩,(R Z1181 u95 95),(R u43 Z2076 43),(R (R Z3201 u30 30) u61 61)⟩,⟨Z386,(R u94 (R u82 Z1332 82) 94),Z2303,Z3540⟩,⟨(R u15 Z632 15),(R (R Z1631 u16 16) u31 31),Z2479,Z3799⟩,⟨Z951,(R u98 Z1948 98),Z2875,Z3951⟩⟩,⟨⟨(R u65 Z226 65),Z1214,(R u34 Z2131 34),(R u63 Z3272 63)⟩,⟨(R u65 Z437 65),Z1397,Z2333,Z3595⟩,⟨(R Z670 u79 79),Z1779,Z2621,Z3858⟩,⟨(R u82 Z999 82),Z2002,(R Z2911 u128 128),Z4040⟩⟩,⟨⟨Z287,Z1233,(R (R (R u43 (R Z2193 u11 11) 43) u47 47) u59 59),Z3339⟩,⟨Z497,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2362,Z3661⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z1837 98),Z2678,Z3895⟩,⟨(R (R Z1072 u81 81) u117 117),Z2025,Z2977,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4073,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1089 18),Z2031,Z2994⟩,⟨(R u15 Z302 15),Z1241,(R u43 Z2226 43),Z3395⟩,⟨Z546,(R (R Z1499 u95 95) u125 125),Z2368,Z3684⟩,⟨Z816,Z1850,Z2690,Z3903⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4128 u53 53) u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1151 u31 31) u55 55),Z2055,Z3111⟩,⟨Z342,(R Z1286 u81 81),Z2269,Z3467⟩,⟨(R Z615 u92 92),(R u94 Z1546 94),(R (R Z2458 u16 16) u47 47),Z3756⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1916 34),(R (R Z2802 u114 114) u117 117),Z3931⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4158 u53 53) u117 117),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1191,Z2096,(R (R Z3224 u125 125) u128 128)⟩,⟨Z400,(R (R (R Z1364 u11 11) u31 31) u59 59),Z2320,Z3574⟩,⟨Z643,(R u98 Z1736 98),(R Z2486 u128 128),Z3829⟩,⟨Z963,Z1965,(R Z2884 u55 55),Z3958⟩⟩,⟨⟨(R u65 Z237 65),Z1222,(R u98 Z2148 98),Z3319⟩,⟨(R u65 Z447 65),Z1402,Z2342,Z3616⟩,⟨Z698,Z1799,(R Z2641 u123 123),Z3868⟩,⟨(R Z1021 u92 92),Z2009,(R (R Z2935 u59 59) u61 61),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4077,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1109 82),Z2040,Z3004⟩,⟨Z310,Z1251,(R u43 Z2230 43),Z3434⟩,⟨(R (R Z564 u79 79) u107 107),(R u94 Z1530 94),Z2374,Z3706⟩,⟨Z820,(R (R Z1877 u33 33) u53 53),(R Z2694 u114 114),Z3912⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4132,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1159,Z2060,(R (R Z3121 u92 92) u123 123)⟩,⟨(R Z350 u79 79),(R u18 Z1302 18),Z2276,Z3493⟩,⟨(R u15 Z619 15),(R u94 Z1550 94),Z2463,Z3762⟩,⟨Z935,(R u98 Z1932 98),(R u127 Z2841 127),Z3937⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4162,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1199,(R (R Z2112 u97 97) u107 107),(R u63 Z3265 63)⟩,⟨Z404,(R (R Z1388 u92 92) u95 95),(R Z2326 u125 125),Z3581⟩,⟨Z654,(R u43 Z1751 43),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3835⟩,⟨(R Z967 u81 81),(R (R Z1983 u47 47) u55 55),Z2898,Z4025⟩⟩,⟨⟨Z249,Z1226,(R u98 Z2157 98),Z3324⟩,⟨Z455,Z1411,Z2351,Z3620⟩,⟨Z710,(R u34 Z1810 34),(R Z2645 u123 123),Z3880⟩,⟨(R (R Z1046 u17 17) u53 53),Z2014,(R (R Z2960 u123 123) u125 125),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4108,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u94 (R u82 Z1119 82) 94),Z2044,(R Z3017 u114 114)⟩,⟨(R u15 Z318 15),Z1265,Z2235,Z3452⟩,⟨(R (R Z590 u11 11) u16 16),(R u94 Z1535 94),Z2380,Z3722⟩,⟨(R Z824 u79 79),Z1893,Z2753,Z3916⟩⟩,⟨⟨⟨Z175,Z4138,Z175,Z175⟩,(R Z1177 u95 95),Z2064,(R Z3198 u61 61)⟩,⟨Z363,(R u82 Z1322 82),(R (R Z2299 u47 47) u61 61),Z3517⟩,⟨Z628,(R (R (R Z1627 u16 16) u30 30) u31 31),Z2470,Z3774⟩,⟨Z948,(R u98 Z1942 98),(R Z2855 u117 117),Z3945⟩⟩,⟨⟨⟨Z218,Z4166,Z218,Z218⟩,Z1211,(R u34 Z2119 34),(R u63 Z3269 63)⟩,⟨(R u1 Z423 1),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2330,Z3589⟩,⟨(R Z666 u79 79),(R u43 Z1764 43),(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨(R u18 Z981 18),Z1987,(R Z2907 u128 128),Z4034⟩⟩,⟨⟨Z276,Z1230,(R u98 Z2163 98),Z3333⟩,⟨(R Z484 u2 2),Z1416,Z2358,Z3639⟩,⟨Z719,(R u98 Z1828 98),Z2664,Z3884⟩,⟨Z1057,Z2019,Z2966,(R (R Z4060 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4112,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1130,Z2051,(R Z3092 u59 59)⟩,⟨Z330,Z1277,Z2265,Z3462⟩,⟨Z604,(R u94 Z1540 94),(R u127 Z2422 127),Z3737⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1904 u97 97) u117 117),(R (R Z2776 u50 50) u53 53),Z3924⟩⟩,⟨⟨⟨Z186,Z4154,Z186,Z186⟩,Z1182,(R u43 Z2077 43),Z3220⟩,⟨Z387,(R u82 Z1334 82),Z2307,Z3542⟩,⟨(R u15 Z633 15),(R u94 Z1646 94),(R Z2482 u128 128),Z3813⟩,⟨Z952,(R u98 Z1949 98),Z2878,Z3952⟩⟩,⟨⟨(R u65 Z227 65),Z1215,(R u34 Z2134 34),(R u63 Z3273 63)⟩,⟨(R u65 Z440 65),Z1398,Z2335,Z3596⟩,⟨Z671,Z1791,Z2624,Z3860⟩,⟨(R u82 Z1000 82),Z2005,Z2912,Z4041⟩⟩,⟨⟨Z288,Z1234,(R (R (R u43 (R Z2195 u11 11) 43) u47 47) u59 59),Z3341⟩,⟨Z498,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2363,Z3668⟩,⟨(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47),(R u98 Z1838 98),Z2679,Z3896⟩,⟨(R (R Z1074 u81 81) u117 117),Z2026,Z2978,Z4064⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
