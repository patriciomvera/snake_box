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
private def s2568819 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136355683172466) (lf 90119) (lf 90119)) (lf 1400875) (lf 5436465169) (lf 16712007896)) (node (lf 1171471) (lf 132503030833297) (lf 122060287918230) (lf 3195173)) (node (lf 1677910035) (lf 66524816023593) (lf 1585337443753328720) (lf 3162467)) (node (lf 121506840682651) (lf 5973286921) (lf 16040714415) (lf 102265050841116))) (node (node (lf 13355786375) (lf 11879686315) (lf 1080978823360118928) (lf 8658067577)) (node (lf 113809185431687) (lf 11289920815357093109778) (lf 136903762026649) (lf 3522871)) (node (lf 1253401) (lf 12550840477) (lf 128108608643239) (lf 3391859)) (node (lf 106113677893785) (lf 1486230763086635018) (lf 1085498367919390896) (lf 105565330604086))) (node (node (lf 900812294115631238) (lf 1360112928808026126) (lf 1089990970819895442) (lf 3293443)) (node (lf 6493974569610265067656) (lf 3825639445) (lf 999920078253867162) (lf 3227973)) (node (lf 972865490711117960) (lf 1135009372759752860) (lf 66527500754985) (lf 3408255)) (node (lf 56628540203047) (lf 7315628109) (lf 133605831098546) (lf 119859653066816))) (node (node (lf 13624270987) (lf 35737416605713) (lf 14564368533) (lf 3162391)) (node (lf 12013707411) (lf 1396146124410372118) (lf 139103053766869) (lf 3178841)) (node (lf 120407060603027) (lf 56629748359175) (lf 68727060930637) (lf 133050571571216)) (node (lf 1035927981531660455) (lf 1504246261309030414) (lf 139104933028021) (lf 131956025983066)))) (node (node (node (lf 1204363) (lf 1342104577746755594) (lf 7583965257) (lf 14020102025498824900700)) (node (lf 43433863553039) (lf 132504104607889) (lf 1777753) (lf 3211559)) (node (lf 30238247673863) (lf 32439015923739) (lf 193522637144144) (lf 3457383)) (node (lf 10805813389) (lf 15638012103) (lf 62129722499121) (lf 126454307012636))) (node (node (lf 11208417415) (lf 11879686285) (lf 63228026200147) (lf 8658034801)) (node (lf 927820697673220230) (lf 133603213615283) (lf 51133398278219) (lf 3506491)) (node (lf 88520954929301) (lf 16980074653) (lf 131407143526599) (lf 3252619)) (node (lf 105563922071704) (lf 120410282221707) (lf 64329148424243) (lf 131953610063926))) (node (node (lf 1812045835) (lf 792729753094504590) (lf 6241853525) (lf 3482023)) (node (lf 7674638256168252850312) (lf 16443154611) (lf 1810525) (lf 3162443)) (node (lf 3959660571) (lf 175930450911280) (lf 132506789404841) (lf 3539327)) (node (lf 10847144912192706764806) (lf 15906480331) (lf 66528306159669) (lf 133053792796736))) (node (node (lf 7453250302387237781643) (lf 62126769446929) (lf 9003002018649834406036) (lf 3490073)) (node (lf 14161207443) (lf 12282282134) (lf 139103053766813) (lf 3473755)) (node (lf 120409073868947) (lf 15503794375) (lf 139104396091597) (lf 100065759117336)) (node (lf 1384489) (lf 113813078204559) (lf 2039929) (lf 1884262)))) (node (node (node (lf 1543626759) (lf 102816082649227) (lf 114912858316945) (lf 139104664527069)) (node (lf 3154239495) (lf 1466419) (lf 5973286937) (lf 3457327)) (node (lf 100615582834835) (lf 1414162721943142426) (lf 1884387) (lf 3244397)) (node (lf 8117288054694580748428) (lf 14027399305) (lf 13577380161132188794928) (lf 136349911810076))) (node (node (lf 9740205152083657170950) (lf 1433647) (lf 14698586323) (lf 8657969217)) (node (lf 1187857) (lf 133602945163411) (lf 1558296054712582170) (lf 3408193)) (node (lf 119307817394327) (lf 16980123821) (lf 1071984270166999238) (lf 3187075)) (node (lf 1417385) (lf 119860459298954) (lf 1666395090623021106) (lf 113262180548666))) (node (node (lf 2885902347) (lf 1071953480082833550) (lf 6241820693) (lf 3178761)) (node (lf 1812111379) (lf 1499191) (lf 6241869853) (lf 3457359)) (node (lf 3959644179) (lf 696397) (lf 136905372803273) (lf 100065222246416)) (node (lf 100616656707719) (lf 14027432077) (lf 13724936101522781667380) (lf 126457662455886))) (node (node (lf 112709673787531) (lf 106114751783081) (lf 14967054535) (lf 3490077)) (node (lf 10182981059645284720658) (lf 66524279136309) (lf 995415378645057692) (lf 3318163)) (node (lf 981886983818403986) (lf 15503777927) (lf 138554573168812) (lf 119856968712216)) (node (lf 7046897705) (lf 8781587041621250719886) (lf 13872528070710125199416) (lf 138553901154406)))) (node (node (node (lf 4765048839) (lf 1417261) (lf 132505178579089) (lf 139104597410012)) (node (lf 81605370723237347941498886) (lf 63225878470707) (lf 14564368537) (lf 3359031)) (node (lf 12282175639) (lf 12953542837) (lf 1612345848116297766) (lf 3457393)) (node (lf 19193348110) (lf 8560262142083443769480) (lf 132507057856689) (lf 119858445107246))) (node (node (lf 92919001391241) (lf 25841409253391) (lf 16309248211) (lf 3195139)) (node (lf 114909770817679) (lf 1089973376486105234) (lf 121510733373595) (lf 3522881)) (node (lf 7969714099905612644488) (lf 864793395117523100) (lf 1071983720075411622) (lf 3416479)) (node (lf 1368103) (lf 6241755211) (lf 133605898215603) (lf 131953878499386))) (node (node (lf 11476770955) (lf 35737416622121) (lf 16443416787) (lf 3457297)) (node (lf 3422773267) (lf 11437233557518980268054) (lf 8389369933) (lf 3244369)) (node (lf 6107389979) (lf 1745101) (lf 1080992019110232232) (lf 119856431841296)) (node (lf 127005875364007) (lf 1695823) (lf 136905641320629) (lf 136353267253326))) (node (node (lf 95118293082253) (lf 132504104607919) (lf 14967005335) (lf 3473695)) (node (lf 117108525703317) (lf 66524279136297) (lf 1827035) (lf 3473761)) (node (lf 51129237069845) (lf 5973352521) (lf 16175194319) (lf 133051108442136)) (node (lf 11879653513) (lf 1712209) (lf 136905574121688) (lf 2064508))))) (node (node (node (node (node (lf 141838208024582) (lf 138554706460786) (lf 141838208024582) (lf 141838208024582)) (lf 32438747504683) (lf 62127843434513) (lf 136905574121688)) (node (lf 1140973579) (lf 106114751733905) (lf 118761350283414) (lf 3227941)) (node (lf 30238247673875) (lf 66524816023577) (lf 193520221225040) (lf 3309923)) (node (lf 10537361557) (lf 7047028745) (lf 1080995317645164718) (lf 105563585773596))) (node (node (lf 10134610055) (lf 1417387) (lf 1080978823360086160) (lf 8658067569)) (node (lf 113811198713999) (lf 102816619602099) (lf 136903761928345) (lf 3211577)) (node (lf 48929945346057) (lf 16980074677) (lf 131407277777095) (lf 3424627)) (node (lf 106113677893777) (lf 1486237360156401674) (lf 1085498367650955440) (lf 113261912113206))) (node (node (lf 900812294652502150) (lf 131403519221931) (lf 1744981) (lf 3326211)) (node (lf 7674566190327676371080) (lf 7852204085) (lf 999920078253801626) (lf 3293509)) (node (lf 1269787) (lf 1135012671294636188) (lf 13282160193960348811304) (lf 3441023)) (node (lf 56628003266567) (lf 6241755149) (lf 2007157) (lf 126456722931776))) (node (node (lf 11476885643) (lf 62126769446957) (lf 16443482325) (lf 3211543)) (node (lf 14161191059) (lf 100617327796375) (lf 121510733455517) (lf 3211609)) (node (lf 102814874558603) (lf 1468216364308684806) (lf 68727060930605) (lf 136349106503696)) (node (lf 1035923583082487942) (lf 1504245711217672206) (lf 1117027414004367540) (lf 133055537627226)))) (node (node (node (lf 9799024774) (lf 102816082665643) (lf 7583965201) (lf 1711438235534524524)) (node (lf 3154239499) (lf 8855301943827497320616) (lf 8120901717) (lf 3162411)) (node (lf 3691175955) (lf 172627285393450) (lf 1859683) (lf 3211625)) (node (lf 14832378013) (lf 13490512009) (lf 62129454063665) (lf 1277980))) (node (node (lf 13355901063) (lf 15906250925) (lf 63228026183699) (lf 1056889)) (node (lf 927837190414786698) (lf 133602810945683) (lf 51133398212635) (lf 3522875)) (node (lf 84122774184073) (lf 12953493661) (lf 131407143526567) (lf 3375481)) (node (lf 105563922071696) (lf 120410416439435) (lf 1666395641519816786) (lf 136351656640566))) (node (node (lf 1812062219) (lf 1071953480082866342) (lf 7852466261) (lf 3514795)) (node (lf 7674638256168252833928) (lf 1482901) (lf 6241869909) (lf 3293515)) (node (lf 6107144219) (lf 1441222253865271344) (lf 136904835915977) (lf 83572547584016)) (node (lf 100617059377319) (lf 13758980237) (lf 68727597867093) (lf 136352327729216))) (node (node (lf 9887797121271134789642) (lf 106114751783085) (lf 14967054547) (lf 3244315)) (node (lf 12013756563) (lf 100617260679318) (lf 139103053717661) (lf 3490139)) (node (lf 120409073868939) (lf 15503843527) (lf 139104396091565) (lf 102264782405656)) (node (lf 2751782921) (lf 131405532684431) (lf 66528305946681) (lf 131956831289446)))) (node (node (node (lf 4764852231) (lf 102266259734699) (lf 132505178595529) (lf 16980549869)) (node (lf 5301723143) (lf 32439284441139) (lf 8120901657) (lf 3522863)) (node (lf 10268893331) (lf 12550824107) (lf 1982691) (lf 3285391)) (node (lf 1812127759) (lf 15638143177) (lf 13577380161131920359472) (lf 138548935098396))) (node (node (lf 84122371432583) (lf 26941189349415) (lf 16309199059) (lf 1056833)) (node (lf 10035389090457605750796) (lf 133603213598867) (lf 1558295504352788506) (lf 3440961)) (node (lf 119307280507017) (lf 16980123805) (lf 1071984270166999206) (lf 3219847)) (node (lf 1482921) (lf 119860593516682) (lf 134706483716307) (lf 119859250413626))) (node (node (lf 5033385995) (lf 1071952929991475342) (lf 7852433429) (lf 3227913)) (node (lf 1812127763) (lf 31339772796967) (lf 68725718605853) (lf 3490127)) (node (lf 6107127827) (lf 178126521466952) (lf 136905372803241) (lf 102264245534736)) (node (lf 127005875314855) (lf 15906611405) (lf 13724936103172250435636) (lf 1687630))) (node (node (lf 95118293049483) (lf 97318524493969) (lf 14967054487) (lf 3359007)) (node (lf 10182981059645553156114) (lf 35737953558569) (lf 1135028616763703452) (lf 3375457)) (node (lf 981886983818403978) (lf 1035941177416278150) (lf 131957301805228) (lf 126454038577176)) (node (lf 11879653543) (lf 8781650092566125297806) (lf 13872528070710125068344) (lf 1966192)))) (node (node (node (lf 9597689991) (lf 3288703019) (lf 132505178546321) (lf 3129472)) (node (lf 96216999387275) (lf 63225610002451) (lf 16711885001) (lf 3408183)) (node (lf 12282159251) (lf 12953542829) (lf 1612345848116068390) (lf 3482023)) (node (lf 19193315342) (lf 1663051) (lf 132506789224625) (lf 1425454))) (node (node (lf 110511187435657) (lf 1360113478899417126) (lf 14698569875) (lf 3219847)) (node (lf 114909770817677) (lf 1482805) (lf 120410684874907) (lf 3547567)) (node (lf 972865490711134356) (lf 1135012671697354924) (lf 1908841) (lf 3539325)) (node (lf 30239724216359) (lf 6241787981) (lf 134156727894226) (lf 136351925076026))) (node (node (lf 13624254603) (lf 35737416622097) (lf 14295916693) (lf 3490065)) (node (lf 5570256915) (lf 1396146674501828646) (lf 6241755165) (lf 3162451)) (node (lf 50031738707979) (lf 14228750536) (lf 1117020816129196200) (lf 126453501706256)) (node (lf 127005338427527) (lf 44535523139599) (lf 139104664576213) (lf 138552290541646))) (node (node (lf 112711552966797) (lf 132503030849681) (lf 14161600663) (lf 3490079)) (node (lf 954862087250813074) (lf 66524279136281) (lf 14967070927) (lf 3490145)) (node (lf 1279072873654468628) (lf 7047094345) (lf 16175194287) (lf 136349643374616)) (node (lf 15637815465) (lf 5436465229) (lf 16712106216) (lf 133057014022256))))) (node (node (node (node (node (lf 1138823) (lf 138555109113976) (lf 1138823) (lf 1138823)) (lf 32438747488267) (lf 7583965261) (lf 2072701)) (node (lf 3154255887) (lf 132504104607913) (lf 122060287819926) (lf 3309861)) (node (lf 1677910023) (lf 94300641405253634983526424) (lf 193522637176920) (lf 3342691)) (node (lf 14832345243) (lf 14027399367) (lf 1974385) (lf 113260167282716))) (node (node (lf 11208351879) (lf 15906218155) (lf 1080978823225868432) (lf 1056893)) (node (lf 113811198697611) (lf 100617462112403) (lf 1117012018828214424) (lf 3359035)) (node (lf 10330573028832560988180) (lf 12550774941) (lf 131407277777063) (lf 3309941)) (node (lf 106113677861009) (lf 120410416455883) (lf 1085497268139327664) (lf 119858981978166))) (node (node (lf 1138699) (lf 97318524477583) (lf 5973385299) (lf 3350935)) (node (lf 7674638247921714299016) (lf 1482931) (lf 990912328639266970) (lf 3342661)) (node (lf 1946378259) (lf 1581121) (lf 136905372803303) (lf 3473791)) (node (lf 56628540137479) (lf 14027432139) (lf 68727597867123) (lf 1572928))) (node (node (lf 13624369291) (lf 35737416572945) (lf 14832803989) (lf 3375385)) (node (lf 10403111059) (lf 12282380454) (lf 139103053766861) (lf 3359067)) (node (lf 120407060603019) (lf 13893181639) (lf 1639371844329504812) (lf 138548129792016)) (node (lf 1035927981128999046) (lf 131405666967751) (lf 1135041812513849524) (lf 136354072559706)))) (node (node (node (lf 1105927) (lf 96218878664843) (lf 101553901283135817486237712) (lf 1711438235534524508)) (node (lf 5301723147) (lf 8855234388183685070992) (lf 5973385241) (lf 3309867)) (node (lf 3691175943) (lf 172627285393434) (lf 23757373539) (lf 3309929)) (node (lf 10537312397) (lf 14564335817) (lf 13577380161132188991568) (lf 131951865233436))) (node (node (lf 13356032135) (lf 1417357) (lf 1522266157712302098) (lf 8658034753)) (node (lf 927837190414786694) (lf 102816619585683) (lf 1558296054712647754) (lf 3350935)) (node (lf 119307280507029) (lf 16980123829) (lf 127008828350631) (lf 3424633)) (node (lf 105563922038928) (lf 119860593524939) (lf 1666395641519816754) (lf 138550679928886))) (node (node (lf 2885804043) (lf 8781442908838841073806) (lf 5973385237) (lf 3547567)) (node (lf 1204243) (lf 2007221) (lf 6241869901) (lf 3342667)) (node (lf 32437539397643) (lf 12953460897) (lf 136904835915945) (lf 85771570872336)) (node (lf 96218610196615) (lf 14832771277) (lf 68727597867061) (lf 138551351017536))) (node (node (lf 86321394720907) (lf 97318524526737) (lf 14564352199) (lf 3326235)) (node (lf 14161240211) (lf 35737953558581) (lf 139103053652125) (lf 3539291)) (node (lf 837755303000948874) (lf 13893165191) (lf 132507057627309) (lf 105563317338136)) (node (lf 3825606697) (lf 8781650092566125297862) (lf 66527500640313) (lf 133056342933606)))) (node (node (node (lf 2617434119) (lf 95669055742090) (lf 114912858284177) (lf 16980549853)) (node (lf 43433863536647) (lf 63225610018867) (lf 12691900403601361141784) (lf 3162419)) (node (lf 100615582834823) (lf 12550824091) (lf 1892455) (lf 3375473)) (node (lf 157231907782670) (lf 14564270217) (lf 132507192107217) (lf 100067235512366))) (node (node (lf 92918464454791) (lf 26941189349391) (lf 133605361361107) (lf 3162371)) (node (lf 10035389090457605750792) (lf 837769598330101906) (lf 121510733439179) (lf 3473729)) (node (lf 119307280490633) (lf 16980025501) (lf 1044962122311188646) (lf 3375485)) (node (lf 1482925) (lf 1679437) (lf 134706483716275) (lf 126456320278586))) (node (node (lf 5033517067) (lf 1450033) (lf 14564368595) (lf 3244301)) (node (lf 3422740499) (lf 31339772796951) (lf 8389369941) (lf 3539279)) (node (lf 3959644171) (lf 1679561) (lf 132506789159081) (lf 105562780467216)) (node (lf 127004935774343) (lf 14832738445) (lf 139104933028083) (lf 131955220676686))) (node (node (lf 112710479093899) (lf 132503030849705) (lf 14564253847) (lf 3408159)) (node (lf 86321931657363) (lf 35737953558553) (lf 1135028616763637916) (lf 3408225)) (node (lf 981886983751221386) (lf 1646665) (lf 138554371571884) (lf 1245208)) (node (lf 11342766217) (lf 8781650092566125265038) (lf 13872528070709319761976) (lf 1982578)))) (node (node (node (lf 10134560903) (lf 3288702989) (lf 1080978823360118984) (lf 1958111)) (node (lf 113809185431691) (lf 11289668611578937106450) (lf 14564270233) (lf 3424567)) (node (lf 12282159239) (lf 12953542813) (lf 131407277777123) (lf 3506545)) (node (lf 157231907782670) (lf 50033081294923) (lf 1085498367919587536) (lf 131953073193006))) (node (node (lf 110512261177481) (lf 1360113478899417102) (lf 16309182611) (lf 3227907)) (node (lf 97317584773257) (lf 3825639475) (lf 999920078253867210) (lf 3178821)) (node (lf 972861642219094152) (lf 1135012671697354908) (lf 66528037642343) (lf 3359103)) (node (lf 56628003282983) (lf 7315529805) (lf 134156727894194) (lf 138550948364346))) (node (node (lf 10403045515) (lf 62126769446959) (lf 14832836821) (lf 3522833)) (node (lf 10134659219) (lf 1396146674501828630) (lf 8389369885) (lf 3277139)) (node (lf 85232590957988797898440714) (lf 1630279) (lf 1117024664621220008) (lf 1179664)) (node (lf 127005875298439) (lf 1504246261309063238) (lf 139104664576181) (lf 126458467762266))) (node (node (lf 918828891648401546) (lf 106114751766673) (lf 14966907031) (lf 3522847)) (node (lf 954862087519248530) (lf 35737953542169) (lf 1827023) (lf 3514795)) (node (lf 1279072873654468620) (lf 5436416009) (lf 16040911055) (lf 138548666662936)) (node (lf 15637749897) (lf 5436465225) (lf 16712106200) (lf 136355548954736))))) (node (node (node (node (lf 1204359) (lf 1342097980676988938) (lf 5436448785) (lf 68727329366109)) (node (lf 5301739535) (lf 132503030800529) (lf 122059885166742) (lf 3326245)) (node (lf 3691192343) (lf 1531963) (lf 193522637176912) (lf 3424615)) (node (lf 10805813397) (lf 14564270279) (lf 62129722695729) (lf 119857237147676))) (node (node (lf 13355835527) (lf 1450157) (lf 1728595) (lf 8658067521)) (node (lf 113811198697607) (lf 133602945179827) (lf 1794139) (lf 3391803)) (node (lf 10330573028832560988168) (lf 16980074669) (lf 128108608413863) (lf 3342709)) (node (lf 88521156264080) (lf 113813212455051) (lf 1990771) (lf 1490998))) (node (node (lf 1006739467) (lf 131403384971431) (lf 6241820755) (lf 3449251)) (node (lf 7674638256168252850316) (lf 12148170901) (lf 999919527894007962) (lf 3211591)) (node (lf 1946378251) (lf 175930450911288) (lf 132506789404873) (lf 3506559)) (node (lf 10847144907794660253702) (lf 14832738507) (lf 66528306159701) (lf 131954281152576))) (node (node (lf 13624500363) (lf 62126769446953) (lf 16443416725) (lf 3424537)) (node (lf 12013723795) (lf 12282380438) (lf 121510733389981) (lf 3391835)) (node (lf 120409073885339) (lf 127007486189767) (lf 1639378441399271468) (lf 85772107743256)) (node (lf 1035927981531652230) (lf 131405532717255) (lf 1135043461982617780) (lf 138553095848026)))) (node (node (node (lf 2617319431) (lf 102815948431499) (lf 132505178595533) (lf 1711438235534458972)) (node (lf 43433863536651) (lf 8855301943827363070096) (lf 8120901705) (lf 3359023)) (node (lf 10256632912558071889926) (lf 172627285327898) (lf 23757471843) (lf 3342697)) (node (lf 14832345237) (lf 15638077641) (lf 13577380161132188991536) (lf 133051376877596))) (node (node (lf 7305658333200028598407) (lf 1941677) (lf 1522279351851835410) (lf 1056881)) (node (lf 927837190347636870) (lf 133603213631667) (lf 1558296054712647706) (lf 3375425)) (node (lf 88520954929289) (lf 12953428125) (lf 131407143297191) (lf 3449251)) (node (lf 160532187676712) (lf 113263389532298) (lf 1666395641519685682) (lf 105565599039546))) (node (node (lf 5033287691) (lf 1071953480082866318) (lf 7852499029) (lf 3383707)) (node (lf 1543675923) (lf 16443154581) (lf 8389369947) (lf 3359055)) (node (lf 50031738724379) (lf 12953452704) (lf 128108608430249) (lf 95667175669776)) (node (lf 127005338443943) (lf 15906513101) (lf 13724918087124272185396) (lf 119860592590926))) (node (node (lf 95117487743115) (lf 132503030849709) (lf 14564352151) (lf 3391773)) (node (lf 14161436819) (lf 31339772813337) (lf 1135028616763703500) (lf 3244381)) (node (lf 981870491076804746) (lf 127007486173319) (lf 139104127393965) (lf 113259898847256)) (node (lf 7046832169) (lf 8191291231262545068174) (lf 13872528070710125199448) (lf 136354877866086)))) (node (node (node (lf 4764917767) (lf 102266125508746) (lf 132505178595473) (lf 16980484317)) (node (lf 5301985295) (lf 32439284424723) (lf 16711885013) (lf 3309875)) (node (lf 10268893319) (lf 102816283967642) (lf 1612345848116297798) (lf 3408241)) (node (lf 19193348118) (lf 15638012041) (lf 132507192074449) (lf 105564793733166))) (node (node (lf 92919001325703) (lf 26941189316623) (lf 120410819158163) (lf 3187075)) (node (lf 88520417992841) (lf 1089971177462849682) (lf 121510733439131) (lf 3506497)) (node (lf 720660063086346376) (lf 16979959965) (lf 1071984270166769830) (lf 3391869)) (node (lf 12081004712) (lf 5436448843) (lf 134706483585203) (lf 1523770))) (node (node (lf 10403029131) (lf 35737416622125) (lf 14832804051) (lf 3162383)) (node (lf 5570224147) (lf 31339772698647) (lf 6241820701) (lf 3211601)) (node (lf 6107127819) (lf 1745097) (lf 136904835670185) (lf 113259361976336)) (node (lf 100617059360903) (lf 8707854109071898132620) (lf 136905641320661) (lf 133054732320846))) (node (node (lf 112711552835723) (lf 106114751783057) (lf 14967005383) (lf 3440927)) (node (lf 99516339658901) (lf 66524816023607) (lf 1135028616360984732) (lf 3440993)) (node (lf 1286173) (lf 5973286983) (lf 16175194343) (lf 131951596797976)) (node (lf 15637749927) (lf 8781650092016033906830) (lf 136905641238745) (lf 2031736)))) (node (node (node (lf 11208302727) (lf 7315267629) (lf 941365585509941392) (lf 1949918)) (node (lf 96216999387271) (lf 11289920813158069854226) (lf 16711884953) (lf 3506487)) (node (lf 819738705199775878) (lf 16980123835) (lf 128108608643271) (lf 3359091)) (node (lf 88521223381137) (lf 50033081278475) (lf 1085498367919587504) (lf 102266795671606))) (node (node (lf 900803498022609030) (lf 1360113478899384334) (lf 133605361344659) (lf 3260675)) (node (lf 114909770817673) (lf 7852171315) (lf 8191345281055680184474) (lf 3195205)) (node (lf 972865490711134344) (lf 1135012671697289372) (lf 66527500755017) (lf 3383707)) (node (lf 30239724199943) (lf 5436448781) (lf 134156727763122) (lf 113262583201856))) (node (node (lf 11476787339) (lf 62125695688721) (lf 16443449557) (lf 3178773)) (node (lf 10403094675) (lf 1396146674501730326) (lf 105181121517887267174711324) (lf 3293523)) (node (lf 102814874558611) (lf 56630151028807) (lf 1941613) (lf 131951059927056)) (node (lf 819750800968704134) (lf 1504246261309063182) (lf 139104933028053) (lf 1785946))) (node (node (lf 918828892453707914) (lf 132504104607917) (lf 122060287918278) (lf 3178789)) (node (lf 1237015) (lf 66524816023605) (lf 6241853521) (lf 3539297)) (node (lf 10805813403) (lf 7047159881) (lf 16040911023) (lf 100066027552796)) (node (lf 1044931881915957384) (lf 7583965263) (lf 136905574121688) (lf 138554572243056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x201e12f82690f2d 0x201c3a7825d0ea9 0x201e1ff83dc8e9f 0xfca404c38d06b5) (w 0x8f2405c3f7070a 0x1cfc339480d810a 0x65c407c6af0ce7 0x204e24987729023)) (q (w 0x1cfc35748158a7a 0x1ff42498776902f 0x206e0ac81969033 0xfca40ec7e50f76) (w 0x1ae240fc0a30822 0x204c3f746b98c9a 0xd2c32586b69027 0x1cbc39648218cf6))) (q (q (w 0x1292412c6b31047 0x12741ad4827871a 0x20ae39f868e9053 0x1cb6396872f0ded) (w 0x14f42f7482d8a12 0x20c633986f2905f 0x1cf430d48338336 0x1cfc39548358c9e)) (q (w 0x20e639f86f2906f 0x1bcc41dc73f0e79 0x142441fc61b107b 0x1a9639f86a49083) (w 0x210e3f5840b0eb5 0x1caa384c6490e11 0x211630d883b9076 0x1a62347c8170d1d)))) (q (q (q (w 0xe3c2ae4837906e 0x21260fb855c908f 0x2a425c02307e9 0xf14404484d80c2) (w 0xd6a428c3f5109f 0xd6a429c411082a 0x1940054855874e 0x2166326867c90af)) (q (w 0x159c36087290e21 0x1bf432d456786a6 0x216e0e0823a8cb7 0x45442ec1d705d1) (w 0x218612e834a90bf 0x218e3f084d10f19 0x1d22432c7470c35 0x19f633e861b0c9a))) (q (q (w 0x219e348871b0cf1 0xb9a434c11105cd 0x102c284486b81fe 0x21be0ac819890db) (w 0x164a428c85107ed 0xd2c28488718bda 0x21ce35786f30e2a 0x1a5243ac2b30015)) (q (w 0xa7c33f86958e62 0xbdc16d429f835e 0x21e600f804290ef 0x21ee016836903c5) (w 0xe141b9840f06b5 0x187c297848490fb 0x2206357834690ff 0x1aba441c1070335))))) (q (q (q (q (w 0x115442748858d4a 0x18dc3458206910f 0x222624f8600840f 0x66a445c5d50b7d) (w 0x1ef2446c349101e 0x1eba447c7cd063a 0x223e44783330652 0x1bd2448c2110015)) (q (w 0x17e2449c7370e72 0x193c39a48958aa2 0x225e37e86fa8c9f 0x226e28388998d6e) (w 0xd3a368c71b0da1 0x1bf4369489d850a 0x227e19681b68da7 0x141a323c6470d39))) (q (q (w 0x1ce4358469d9062 0x59400548a18e6e 0x58c005416182c2 0x1cfc37248a382be) (w 0x1aa2452c6f30dcb 0x1ce435348a78c96 0x1baa454c6750d4f 0x18cc3e048a7914e)) (q (w 0x228c0b087b29157 0x226e44d834882c3 0x81e0d782070cfd 0x22b61a782270681) (w 0x1a1c1a986450d89 0x22c61b583ec915f 0x130a3a1c7430c35 0x20a2459c4e5074a)))) (q (q (q (w 0x76412548298932 0x18dc36483a0916b 0x11fa1d0c3530d7a 0x192434846c98872) (w 0x22e635a823f116f 0x5c60b9800902e1 0x5ce3df85810f2d 0xc3234cc73f0d31)) (q (w 0x192c34f47978522 0x19da45dc67b05be 0x1c6c3a248bd8c8e 0x8fc45fc61b0d22) (w 0x1a4e32686929183 0xd6a461c1d905d5 0x1ce439b48c589ca 0x192e325867a918f))) (q (q (w 0x6da464c49f0bf9 0x1ccc34048cb83ee 0x6da351c1af0d46 0x1af41a948cd84d6) (w 0x6bc3228686919f 0xd4c16086c50c8b 0x23461d584c28d0f 0x2332469c5d50bf9)) (q (w 0x176446548cd84e2 0x6da465c5fd0c02 0x1a040d748d58632 0x22641a4463b8c76) (w 0x235e21d84808d03 0xc1246cc3c7075d 0x160430f43058d46 0x236e1d5800a8d47)))))) (q (q (q (q (q (w 0x2a46ec5d50b79 0x22e41a448df855a 0x23860ec82509173 0x1bcc367c73f0d9d) (w 0x238e39c86e68e7f 0x239631386210f95 0x6da473c6d10cf1 0x18ac3e548e98396)) (q (w 0x152429b48eb8c66 0xcc40db48ed839e 0x11940c780fc91df 0x19e40cd418f8596) (w 0xb92232c6910c92 0x5c40344691858a 0x23ce1d584bc91e3 0x1cf247ac1d904a5))) (q (q (w 0x205e30d8349102e 0x66a47bc53d0a35 0xb1c07e48219042 0x23ee108824e91f3) (w 0x119411f48fd814a 0x23fe0fb85a288cb 0x16842cf838f0ab5 0x1ed40a487889203)) (q (w 0x19ec37e87469207 0x1d1e33e819a8cf7 0x2416317862b0ff9 0x44608882ad05cd) (w 0x241e1c683930b45 0x1092484c6490e31 0xd2a485c35706b2 0x1cbc391490d84b6)))) (q (q (q (w 0x243e1e283b08e47 0x168c2cf83cf0ae9 0x130446c84c6879f 0x2446450834691b3) (w 0x1c7a489c43106b5 0x17d2327c60d0c9e 0x2214186471f8e56 0x85248ac347110b)) (q (w 0x18d248bc3170446 0xc33f89198e62 0x124c2f9491b835e 0x1c8639c8720923b) (w 0x1f12230c46101f9 0x24863fb891f85ee 0x18d631b86350005 0x16ba31bc8c70e2d))) (q (q (w 0x88410b47178b8a 0x13da491c25304a2 0xbdc3bd492588ae 0x6cc1a0492785ea) (w 0x104c1ad49298362 0x193632686aa9257 0xd2a355c2fb1239 0x192435a491d85ee)) (q (w 0x138446246498e32 0x178a462c4bd0e33 0x5a4260492d88be 0x24c61b6800a925f) (w 0x24ce1118227049d 0x178a49ac1f3049d 0xc3249bc619059a 0x93c3cd49398532))))) (q (q (q (q (w 0x24f613982509277 0x1b6e35e87310db5 0x1d7a49fc5c50fb5 0x9743cec79d04b6) (w 0x1d3c3ce49418462 0x250e14882e68f3b 0x79a4a2c2fb0f95 0xdca4a3c5810afa)) (q (w 0x25262438481070e 0x131a4a5c3650909 0x1cbc383494d8872 0x253e15c82e68e0f) (w 0x25462be836b07ed 0x121a458c57d1161 0xd6a4a9c029005a 0xb41f7495588ba))) (q (q (w 0xd941f64957804a 0x256e1d2835a92b3 0x12124aec1b5051d 0x7ec2ad4887910e) (w 0xd6a4afc59d0b42 0x121a4b0c45f072a 0x115c1ad496386da 0x1864117857292cb)) (q (w 0x193e32785ae92cf 0x18024b4c53b0c01 0x246435e496b83f6 0xad235ec3530006) (w 0x15fc2884919858a 0xa4c14b891a92db 0x25be16685e6852f 0x25b42de49718c2a)))) (q (q (q (w 0x142e28585bc92e7 0x18624bac2af05d5 0x15ce1ad845f0ae6 0xc5a4bbc0230015) (w 0x22bc0d74979855e 0x25ee113834e915f 0xd6a4bec5770a21 0x18cc3e6403d807a)) (q (w 0x1a04282497f8c4a 0x13cc1ac84f48d03 0x13d603283f689e7 0x120238ec6fd0e39) (w 0x118c2dd49818872 0x261621a84c11307 0x17e2442c8850691 0x12024c3c5570936))) (q (q (w 0x1d424c4c487070e 0x3123cac795010a 0x14124c5c3cd07aa 0x263e0cb898d9062) (w 0x264626383c70981 0x19d24c9c2af0b81 0x20ec2f949958e72 0x265e2e2883b8c36)) (q (w 0x1d024ccc83f0a09 0x186c256899b91c6 0x1af24cec625099e 0x14da1cec39d073e) (w 0x18624cfc38f070a 0x1941d749a1845e 0x66a4d1c4c1097a 0xd1a4d2c2dd117a))))))) (q (q (q (q (q (q (w 0x16dc2f149a78c4e 0xf4c2ba45e38592 0x26ae142859e9353 0x26b6010838b0085) (w 0x1b9a4d7c5450b45 0x12c440d86e7932a 0x14ec2d1499582b2 0xc0c1a585f504aa)) (q (w 0x167411589a89363 0x8340db49b38b46 0x73c4dbc00b136b 0x20c428449b983b6) (w 0x21c20081991377 0x26fe0a48196937b 0x14f4249882d0be9 0x31c00d8042905b))) (q (q (w 0xdac24349c18196 0x24d412949c389fa 0x1741f949358b02 0x229428249c580ca) (w 0x19ec0cc48a5895e 0x1c7437d467b8c36 0x1c7615785bc8df7 0x16324e3c9bb032d)) (q (w 0x13444cc49c987fe 0x74c2a485329397 0x273e1fe8508939b 0xd3a4e8c4930a09) (w 0x1d0430d49d38506 0x275e26e899893ab 0x26624ecc1d105d1 0x1ce43a049db899e)))) (q (q (q (w 0x182439bc61b0e6e 0x1b1636283528e83 0x1cf639e88390a01 0xc4441cc64d0e91) (w 0x1ae44d349dd8c36 0x1aec35049df8dfe 0x186c16e87490d43 0x11fc015848093c3)) (q (w 0x278e35082e08057 0x2796015837308fd 0x78a2c8c3ff0b21 0x279e17282e70052) (w 0xb9a4f4c289069d 0x153430049eb81d2 0x176415385bc93db 0x1b06360835293df))) (q (q (w 0x18de2c686370c11 0x14e21b7c36f0a71 0x17e2424c5311092 0x175430c49f18a8a) (w 0x27d60fb855893e7 0x12c24fbc5c30c19 0x1b0c1a949f982b2 0x170416485e68d87)) (q (w 0x87c2b349fb8b76 0x27fe39685ee93fb 0x141a39ec73d0c35 0x21c39fc3df0e7e) (w 0x1b6e36d83529403 0x131a375c6fd0dd5 0x20e430d4a0382d6 0x11a607c84689073))))) (q (q (q (q (w 0x1412270c4e10c31 0x20e418649df93be 0x186c41e85069073 0x12ba502c4cf107b) (w 0x11fa4cdc61b1336 0x15142ce4a0786d6 0x282e04381989413 0x23e243cc1f510f1)) (q (w 0x13ec45948f981c2 0x253627c894c9167 0x1e72458c4fd1161 0x118c4b8479d868a) (w 0x20be314882e92e3 0x23f2506c6330a11 0x13ec47948fd8b02 0x258e27e896291e7))) (q (q (w 0x207a355c62b0d55 0x4544ec481f8b02 0x21b6317886c822b 0x205a340c6330d01) (w 0x18ac41649d98c4e 0x21ce3168872905b 0xa320c6410005 0x18e400146438c86)) (q (w 0x18f631e80028c73 0x6ba001c63f0005 0x1a0c0d7463f8cfe 0x6be34281ae8cff) (w 0x186a1a9c6bf06a5 0x1d1430d46838e92 0x19be39c866e8c37 0x1962333c72f0ccd)))) (q (q (q (w 0x1bf433446598e36 0x19c637e86708cd3 0x1c0232ec6bb0cb9 0x1cc432b46858e62) (w 0x198639886608caf 0x18e2345c7310d15 0x1ccc1a946398e66 0x194e394865286a7)) (q (w 0x19fa31ec7290c79 0x1ca4360467f8e52 0xe38980028d77 0x1b7a35fc6f10d95) (w 0x1bc432046c18de2 0x1b0e37886c28c83 0x190a336c6ad0cd9 0x11642f146438d5a))) (q (q (w 0x1ab631289da8bc7 0xc32365c6251409 0x7c0f146df829e 0x1bf61e985a08de3) (w 0x150629f8541115d 0x1c0600480ed122d 0x1a5a389c8350d5d 0x15a44af46978c82)) (q (w 0x1ca622b89828e37 0x1cbe2de84590b81 0xec2398c5770c3d 0x1cce1fa83ed00c2) (w 0x16742d1822b0ae9 0x1d162eb89f08e73 0x27523a4c6490691 0x179c2df498391c6)))))) (q (q (q (q (q (w 0x27c602f821493b7 0x17d2502c7130695 0x95429d834b104a 0x16fa507c5a10b3a) (w 0x284e1488a11884e 0x26ca285c2910a15 0x4740054a158a8a 0xdc42434a178236)) (q (w 0x219432581969433 0x2876215839c9437 0x183250fc6b9068d 0x1c4c1a34a218e6a) (w 0x183c2af85a08e27 0x289636883e29447 0x183436f85a9095d 0x289e2d4860c8dbf))) (q (q (w 0x2a514c0ff0909 0xa444354a2b804a 0x28be14281b6945b 0x150a518c319069e) (w 0x6da31dc63b0e16 0xa0c113870b8656 0x158c2b088ae9467 0xd3c113828c946b)) (q (w 0x28de2ef8966851b 0x186251cc1430985 0x109c2404a3b8bbe 0x134c0a786de947b) (w 0x52c26984ae8dbf 0x290607789ea947f 0x121a521c35d090d 0x1b6c2174a45804e)))) (q (q (q (w 0x291e1ff873c8db7 0xd6a0f8c1f10a85 0x6da524c4eb09da 0x1102525c2870502) (w 0x2936242847f01d2 0x14c22b2c7110ac9 0x1c461b485770a8e 0x14c2527c0930c85)) (q (w 0xe142ce4a5186d2 0xe3c2cf4a538712 0xb0c2e84a558b42 0x10cc2dd4a578bea) (w 0x295c2f74a598bb6 0x296e08c848494af 0xba252ec5dd0b79 0xee41ee4a5f83a6))) (q (q (w 0xa9c0db4a618776 0x2996113859e94c7 0x7c62f781f10be5 0x137a533c0e90015) (w 0xe8a26fc6bb0dde 0x1bbe1f083dd009e 0x2862534c3cb0185 0x1c441ad4a19823a)) (q (w 0x164c1e089fc94d7 0x29b629e858d13fb 0x11fa537c35d0909 0x224c2824a7186d2) (w 0x1412539c60d1127 0x4f244cc3471132 0xe6c1ef4a7591f2 0x14e41c4853294ef))))) (q (q (q (q (w 0xc5c193821494f3 0x29f604686bc94f7 0xada53fc3710909 0x65a540c317058a) (w 0x44c0054a838d3a 0x17ac3064a85822e 0x1c060778700950f 0x29322b0c5610b19)) (q (w 0x28f2544c35706d2 0xe6c2614a8b81fe 0x2a3e15782e4951b 0x4fc0a080dd01f9) (w 0x2a4619381b681bb 0x2a4e27384e306b5 0x77a54ac2890b41 0x15a430c4a97805a))) (q (q (w 0x14cc54b85309533 0x28562bb8a14952f 0x266454dc4890bf9 0x2a7e2a8835a953b) (w 0xd6a53ec3fb14f9 0x2942550c49b092e 0x47453f4a518a96 0x128c250835a94ff)) (q (w 0x28ce519834e9547 0x2022552c5450c01 0x1802404c45d079a 0x17942fe4aa78aa2) (w 0x2d4091819a9553 0x2aae2f085fa8247 0xbaa556c53b0a61 0x14ec28d4aaf855a)))) (q (q (q (w 0x116429384829563 0x46430085fd05d2 0x2ad616685e49567 0x179255bc039027d) (w 0x6da55cc5590366 0x287255dc335066e 0x11c429844298852 0x2af62ec85fc943b)) (q (w 0x1692488c9110c19 0x2b062b68abf8502 0x12f2561c107032d 0x27ca562c3d30792) (w 0x2b145504ac789ca 0xd6a562c43909f2 0x132451c4ac9879a 0x2a845628ac69473))) (q (q (w 0xd6c2b489f2958b 0x2b2e21a8719158f 0x1562566c2af13cd 0xdac2984acf83f6) (w 0x144c29c4ad18afa 0xdb4425848495a7 0x2b562ef85fc9097 0x2b5e050809d0015)) (q (w 0x2b662a9854503c5 0x16ac2d882bf0ba5 0x16c651b835a8b57 0x174e38c8a3b06b5) (w 0x130a301c5c30c05 0x17c1f94a379526 0x2b6e0d3834e9477 0x141256ec5c50c19)))))))) (q (q (q (q (q (q (q (w 0xd4c363472d8e5a 0x227e198889e8d8f 0x191256fc35709e1 0x77a570c26304ce) (w 0x1c942e74ae3804a 0xf1c4aa4ae58d86 0x2ba607584c095cf 0x2bae21e811b0901)) (q (w 0x10cc576c5d70b75 0x2bc61e4859c95df 0x2562207c40f1255 0x2bc439c44138826) (w 0xaae15585be8e73 0x1c92495c3c712c9 0xa442de49598d86 0xdbe0ee836e92cb))) (q (q (w 0x281a578c4550881 0xdac27e848501d2 0x3b407289c295e7 0x14c41c9884895eb) (w 0x27fe4ff850895ef 0x2be61ac8569126d 0x164a57dc1f303bd 0xcbc0db46fb8df6)) (q (w 0x2bfe2f085fc95fb 0x2c0630c88090bf1 0x28ba4d2c1071349 0x19341874a2f84fe) (w 0x2c162c1861e9607 0x17ec583c45f0bc9 0x2c2e0a784ae9613 0x1212533c02914cd)))) (q (q (q (w 0x13743d64b0d86da 0x11343434b0f8efe 0x5ec0f6821d077e 0x13744ef421d82fa) (w 0x121c1f484c68d0f 0xc0c3d543e98876 0x2c4637f850693bf 0x94244dc4cf1135)) (q (w 0x11544284b1384ee 0x2c564b1836d090a 0x3c631a865f01e1 0x226624983031131) (w 0xc9458bc321036d 0x5440aa86429633 0x2c7617f83469637 0xb0e1a382c30c19))) (q (q (w 0x2c7e12b82590c7d 0xd1a590c4d10d01 0x9640d74b2385fa 0xb1418b4b2584ae) (w 0x941228afa964f 0x117c22a85ba848b 0x942594c35b15f7 0x96c44d4b2b813e)) (q (w 0x2cbe0d58136965b 0xfda598c26f049d 0x7941294b33814a 0x3b425e4b35926a) (w 0x73c2994b378986 0x25664ac8a569673 0x219252bc32f0e15 0xe5c4e04b3b8c66))))) (q (q (q (q (w 0x79259ec0cb03fa 0x17642de4b3f83ee 0x73c1254b418552 0x2d1618d88d49687) (w 0x1f25a3c2270b41 0x66203ec191045a 0xd9c1ad4b498296 0xdb405083ee86cf)) (q (w 0xdb405083f49697 0x2d3638c84c08143 0x17f25a7c1b9047d 0x2d3a55cc6011572) (w 0x299c2424b518d26 0x23cc0054b5388fe 0x9bc4804b5581ce 0xf1420f4b578362))) (q (q (w 0x89c162834296b3 0x2d76578848496b7 0x2b225afc0e70015 0x2b2626384c308ae) (w 0x17042dd82c90569 0x243e48783f496c3 0xfd25b1c225036d 0x10ec4a44887910e)) (q (w 0x2d9e21c85c096cb 0x10e42dd82c90b81 0x2da415a85c096d3 0x8445404b6b8872) (w 0x2dbe2bd824e96db 0x167a5b8c1d905d1 0x7dc0ef4b73844a 0x12125bac5310a72)))) (q (q (q (w 0x2dde1b6896308aa 0x2b225bcc36b0a71 0xe161fb83f3070a 0x253a5bdc36b16e9) (w 0x253e17481e30366 0x6f60e181bd1235 0x16ba0e1c6c706c5 0xa6416d43638e42)) (q (w 0x254444389c28d8f 0x1a3c11d488786d6 0x1a3e4a5835a8477 0x246e1c983890909) (w 0x29ba4a5c6151569 0x17142f84a6f8912 0x2df6459835a956b 0x14ca5bfc5790c3d))) (q (q (w 0x8bc0db4b818a8a 0x2e1629381e29707 0x1c725c3c5a70a25 0x2143ab4b898baa) (w 0x41c3a34b8b812e 0x100e2018592971b 0x1e125c7c0970e8d 0x1e325c8c7b10292)) (q (w 0xf7a5c9c7b90292 0x9743df4b9587fe 0x163e2c6858f07fe 0x1efa4e4c62f1391) (w 0x88c10b4b97812e 0x92c02e8a2a9733 0xc6c0db4a2b849e 0x2e7610581b69737)))))) (q (q (q (q (q (w 0x12de25b84570881 0x17ca5cfc57b0495 0x88c18b45f38e5a 0x15ac2bd8b568e5b) (w 0x2e8649981b696af 0x2e8e200840b0fa9 0x2e9626784d10f25 0x1d9a5d3c20b0f35)) (q (w 0x1dc25d4c7910926 0x1e025d5c7e50926 0x1b3c1ef4bad89a2 0x2ec621e8948975f) (w 0x1ba25d9c325036d 0x12b6256835d144a 0x1f9a175c1d705d5 0x1ba65d2878709ba))) (q (q (w 0x1fd249fc93f0fad 0x17143b04a258b8a 0x124c3ba4bb58eca 0x2ee657d89fa976f) (w 0x30406483d100fd 0x4fc23081369777 0x9ac13888d488c3 0x2efe4668250977b)) (q (w 0x47a508c5c31421 0x2caa5e0c4810056 0x2c0db8bc3839a 0x2a5e2c20b0422) (w 0x93c04f8bc78136 0xa41284bc5978a 0x2d7c30e8bc98046 0x6da5e5c2e905ca)))) (q (q (q (w 0x2f3e13a8bcd84de 0x17f45e8c39313e9 0x27d43004bd38bf6 0x2f4c2f2845f06ae) (w 0x2f5e311860a97ab 0xc61c0800f0061 0xe0621083550845 0x141a20fc359083d)) (q (w 0x17c10b442187fe 0x15dc2cf442384a2 0x1940b64bd98a8a 0x2f76319899897b7) (w 0xdca5efc41b06b5 0x2f862208a4d000e 0x187a5f1c06502e9 0x18741f84be58afa))) (q (q (w 0x15e42d143ef87de 0xcf40da833e87e3 0x18943158804867b 0x15e42be8558867f) (w 0x18cc17a8a0497cf 0x2fae138834e97d3 0x16dc5f6c0ef0571 0x166c5b74bef8592)) (q (w 0x1fe25b7c38f0ab2 0xb241724bf18c1a 0x2fd65f782e697e7 0x23d25fbc3970189) (w 0xe244f248f58afe 0x17c1254bf988fe 0xb9407382b897f7 0x45c09f4bfd85d2))))) (q (q (q (q (w 0x2fec1284bff806e 0x30063128b2c97f7 0x300e0fd81f704a1 0x1802602c553079d) (w 0x6da603c47f0712 0x187a604c511039e 0x13043744c0b8afe 0xe2c0204c0d8992)) (q (w 0x303e242813f005a 0x1e8a422c845105d 0x502608c7a907fe 0x22c3214c1381ee) (w 0x118c4a54c158d8a 0x12de07684b69297 0x2822364c4f90d91 0x13f44a84a098aee))) (q (q (w 0x305e0d289d292a3 0x281a018c1eb0061 0x176c27041eb89fa 0x281e313834889c3) (w 0x23b2560c4191581 0x13f420948ed8aee 0x28627e80a08827 0x2dda5a5c4fd1695)) (q (w 0x188456e4b7789fa 0x2d0e2bf8b429833 0xbaa5bcc57d16f1 0x13f442542eb823a) (w 0x2c763108b1c9097 0xd1a210c62f0841 0x126c6034c1b8c66 0x2cd62c08b34980f)))) (q (q (q (w 0x2dea443c4fd110d 0x6c46024b7b8afa 0x21163148844983b 0x18da4cbc621132d) (w 0x18bc52346378c46 0x2ace24b8ab2948f 0x2262488c6271221 0x189c16148998c56)) (q (w 0xfa627d83e88587 0xe122c7c62f0b1d 0x18ac4ff438589f6 0x283e3168a0e93ff) (w 0x2b24d8c62d1361 0x104a055c0ab000a 0x15f444340ad8af2 0x221e0048b6c8827))) (q (q (w 0x2c5244dc6331135 0x18a45364b1589fa 0x19425c83b094db 0x1cbc2f385bc8973) (w 0x29160118a4496db 0x307e002800702d9 0x30861a7827114ad 0x6da5cccb990491)) (q (w 0x300c0db4c23859a 0x1f6c2008764984b 0x1d342008784984f 0x2fec11282169853) (w 0xb1417342258496 0x30b621389489857 0x30be15c800703c5 0x1212618c57b0f35))))))) (q (q (q (q (q (q (w 0x8c1744c3386e6 0x30de211824a986b 0x2a61cc1d917a5 0xac44db4c3b841a) (w 0x30e417449b7854e 0x30f60318a2a9873 0x15762998a790ab9 0x29e63f8853d1009)) (q (w 0xb9a61fc52b0b79 0x2002620c5fb0592 0x1fda621c7ed0a7a 0x5ba622c7e90a7a) (w 0x8942d04c4781ca 0x312e1cb80429893 0x69a626c4970bf9 0x4641734c4f882e))) (q (q (w 0x2db40e9851098a3 0x31561578a8f18a7 0x315e56681f3151d 0x6da62cc1d90ab9) (w 0x11642f24c5b8546 0x1ffc2e287fa98bb 0x31862318ab898bf 0x131a631c53d0be1)) (q (w 0x10e42dd4c6589f6 0x31a621c802a98cf 0x31ae0a381450c85 0x130a636c1050c85) (w 0x27dc2fe4c6f82ce 0x15ec13d824e93ef 0x31ce1928c5a98e3 0x9cc5e24c75862e)))) (q (q (q (w 0x2a3c01482e6978b 0x316c1734c77855e 0x31ee01481d118f3 0x2a63ecae10d89) (w 0x25525e4c0e71792 0x25562408487070e 0x180261ac0251869 0x179263fc38f071a)) (q (w 0x24ca640c2af0546 0x2fea641c31700ba 0xc8c5484c85844e 0x32262af895e990f) (w 0xb92645c11b05cd 0x74c62d4c8d83b2 0x3062647c2e705d2 0x1832648c6210e6e))) (q (q (w 0x1cd4508c4af1422 0x324e43288350dd6 0x154c584cb090c01 0x325e27c861e992b) (w 0x187a510c8351441 0x15345844c9989fa 0x327614c82dc9937 0x151464fc4730c01)) (q (w 0x328e166871c9943 0x329643286d307c5 0x329e03180671299 0xba2579caf30015) (w 0x19f44374ca98396 0x1f3a656c0871957 0x1692657c4f909fa 0x5243c34cb1878a))))) (q (q (q (q (w 0x32d60cc886f1967 0x1e2a54bc545152d 0x1a9c1868cb78292 0x69a65cccb50cea) (w 0x31fc1ad8419093e 0x180430985df0b4a 0x154c1a783330bf6 0x17ea65dc89f050a)) (q (w 0x5646594cbd8baa 0x32fe0f28bfa9967 0x20f2660c2990f6d 0x124c4cc4cc38c56) (w 0x331e3bc8cc58c56 0x1fda664c62b1081 0x33363ba8ccb8926 0x21ba667c14b0f01))) (q (q (w 0x1d72668c23d10ce 0x7043f74cd3810a 0x25542604cd58f56 0x335e27c84391322) (w 0x33661c483930d91 0x39c00583ab17f1 0x31a436485bf0a3e 0xd6c57384630e52)) (q (w 0x264466b894d19b2 0x2b9e21c84f90982 0x336621080971065 0x94a66dc6230c35) (w 0x170c2854cdd83e6 0x1c1c2f888770a32 0xd22285c8230c8e 0xbd41a34cdf84ba)))) (q (q (q (w 0x338e04b846499c3 0x339612d80851041 0x183428285c31535 0x25043a787c699cf) (w 0x25060e087e88e9f 0xa2a674c23f0f4e 0xa2e06380c303f2 0x16fa675c2f71409)) (q (w 0x25b410a4ced855e 0x1bde33386f692db 0x564677c0850331 0x33ce26a86c299e3) (w 0x158267ac3031835 0x123c3614561880a 0x27c43a4cf78916 0x6da67ccbfb04a2))) (q (q (w 0x1b1267dc26d04e6 0x259267ec4d909aa 0x123c4e749658b86 0x33ce26c8cf2939f) (w 0xd6a67fc5a717f9 0x5ac0054985930a 0x340e10c81b69a03 0xbc617c82f10c89)) (q (w 0x159a641c2111905 0x27ac2e045678782 0x26c47d49eb8562 0x3416267850691f7) (w 0x28d2683c0a5049d 0x1b12684c48b091e 0x2a1c4cc4d0b85e2 0x33f4543c8350e6a)))))) (q (q (q (q (q (w 0x2c741a389cf0c8a 0x2202686c8350de6 0x3432440c835150e 0x299a543c8350d5e) (w 0xeac1f94d0d8756 0x55431a4d0f813a 0x344e2a285fa9a23 0x1d1a2b2c67f0ac9)) (q (w 0x2c0c341467f81fe 0x345627d861e9607 0x345e41c82d51435 0x20f2201c2690805) (w 0x238c5084d198802 0x2041284a11918e 0x34762bd861e9a37 0x1082211c4231685))) (q (q (w 0x34863398d1f8de6 0x3416311840b1a09 0x1af2691c10d0c69 0x33c0088d2586f2) (w 0x18341df804708a6 0x6640cb85050a0e 0x225c39a817d02f6 0x1aa435286710c96)) (q (w 0x18940a484dd061a 0x5642678a8288a7 0xe442d14d278c4a 0x295438c4d29872e) (w 0x2cfe0128b3e9a57 0x34b665e854d0a21 0x15a42a98aa30c01 0x34c610d82069a5f)))) (q (q (q (w 0x66a314c62918c5 0x18d40488d33821a 0x2c7c325815102aa 0x1c4c40b8b3b1a2e) (w 0x345c17687129a2f 0x241c1e9835a9a2f 0x21644374d358b42 0x34e616b819a9a6f)) (q (w 0x34ee120819305c1 0x18fc688c1511a21 0x348e0858d229a7b 0xa5a69fc50f0a31) (w 0x80c10281bf0376 0x6fe24785008377 0x16b2280c4cf0c19 0x1c0c0d7850d0b92))) (q (q (w 0x2440458640835f 0x350607782b48b5b 0x67269ac45d1a69 0x348c31f419d8cfa) (w 0x8f6433823c9a87 0x1e5c26781591421 0x1b8c24a479782b2 0x15b454f46e386a6)) (q (w 0x2f7a54fc5a10b46 0x351654f8bdf8832 0x20ac5a7cb4f05d1 0xd2444686af01fe) (w 0x352615389e69a8f 0xf724dac9b5049d 0x1b141d1835f07fa 0x2fec5e44d4b8d9a))))) (q (q (q (q (w 0x2f260ec8b7105ca 0x35365e982c917a9 0x206c6a7ca2d0619 0xd2435786730d4a) (w 0x2fec5e54d5182b2 0x354e26489989797 0x234c65e8393159d 0x15641c985fc959f)) (q (w 0x2972555caab0bc2 0x3fc09e4a5d854e 0x17d422585d09aab 0x106c2d14d578be2) (w 0x9744ec4d598a8e 0x357604b886e9ab7 0x2a326afc1cb17f9 0x89c1454a8d8992))) (q (q (w 0x1e3c2e287928517 0x1eb417b83468f1f 0xbdc3bf4d618f9a 0xa8634b82a09ac7) (w 0x247234bcb6d0fe9 0x1ae41a4491d84b6 0x359e41985089acb 0x35926b4c25b102d)) (q (w 0x5a40054d6b84b6 0xc5c11183429adb 0x18f4335815c9adf 0x66c43382408c7b) (w 0xc5c0dc80ff0402 0x1fd2335c2e505ce 0x19045924867855e 0x172c02380f09ae3)))) (q (q (q (w 0x24440be817b0b9a 0x11e4d386b10cde 0x3c630685c31539 0x1bcc33a88c719cd) (w 0x192c59d4ce78ce6 0x3c639b80f09ae7 0x8dc6bac2510f35 0x8de12a80810372)) (q (w 0xd2a150c0d90541 0x1ffa132c2f304ca 0x29449a4d778816 0xba40fb8c729af3) (w 0x35f6042888c9af7 0x4f26bfc2ed1649 0x22443cd4d818072 0x3616176863e9b07))) (q (q (w 0x1e6c6c3c0970fa5 0x1f542a287d09b13 0x8bc1138bd89b17 0x363e374883c9b1b) (w 0x35f26a2c2811a89 0x1a341044d7d84b6 0x238c51f468d8c82 0x364e33e8b489b23)) (q (w 0x30125d1cba30eb9 0x154c0db4c05850a 0x365e18d8c5a9b2b 0x263a6ccc1f705d1) (w 0x153429b4d9b8296 0x367e042879a9b3b 0x1af26d0c2f70fed 0x10043e74407880e))))))))) (q (q (q (q (q (q (q (q (w 0x368e2828509099e 0x168a510c4cf1441 0x369620b8553050e 0x369e105826d049d) (w 0x1da25fbcc7f17ed 0x1db23b4c92713be 0x66a493c927128a 0x72c1284945812e)) (q (w 0x97440b49df84e6 0x36ae2ea87f49b53 0x1b2a6d6c56b0b41 0x7044604daf8816) (w 0x36c669188ce9183 0x2d2422283b70116 0xde442c84af0962 0x20f4341899911c6))) (q (q (w 0x52c2688a1b13aa 0xedc0488c149b67 0x12c45a4842b088a 0x238c1bc8859095e) (w 0x275441e86831332 0x198a215c14b09a2 0x1e2a331c10f0c72 0x366a60ac7f50856)) (q (w 0x123c2034d9b89a2 0x141428381570916 0x42c33988970332 0x339435786b7021a) (w 0x6aa203c085123a 0xa1c2cf4ce58652 0x34be697861d0aa6 0x9743a4825d0b21)))) (q (q (q (w 0x19ae04b866a8b23 0x19ea3a4c6cb0f81 0x36d60a18b8b12fe 0x32bc3d18db30f09) (w 0x164c12e8b969b6f 0x1be4367890907c2 0x1fcc1ff84210de6 0x4f406f80fc9b73)) (q (w 0x3f26ddc3570076 0x144a06fc0df08ce 0xd7424185390b66 0x16842ac87d31b72) (w 0x4f401980bf03be 0x1874113822f1b76 0x222429d81b10f36 0x67c24f85fd01be))) (q (q (w 0x1bec21040df836a 0x22343e345b387fe 0x2fdc12a85b3012e 0x351429d85590fa6) (w 0xadc2da85d716ea 0x6c40da879b0c3a 0xfe454146fb8bfa 0x1bc02e8227018a)) (q (w 0x3fc089812f02de 0x37e0cf814301be 0x4be6578a210fb5 0x67c4bf86e901bd) (w 0x13e427e879b1b6a 0x36bc4608d8a81bf 0x133c3f04bf784b6 0x133c3ac4d8b8ffe))))) (q (q (q (q (w 0xc940d54daf8eca 0x36e612e85b29b6b 0x25c5a48ce70ffd 0x36ee6dc87e10f1a) (w 0x2d226dec46711f1 0x2e5c3c187c71a42 0x1bea690cdbb0f82 0x3fc08b811308fa)) (q (w 0x2fc05d80b9027a 0x4bc69082810b42 0x222429d879b0c3a 0x127c2fe8dbd0b86) (w 0x67c4bf86e9033e 0x67c6b7822f09f2 0x6d427e80df1b6a 0x2ee42c81988173))) (q (q (w 0x1f043c18db30f41 0x1e340a587e0817f 0x1efc5fb875681bf 0x2e2c65787db0f46) (w 0x1ffc36587e08df7 0x14ec6dc8d951746 0x1e6c37d83210f36 0x7f46aa8d7c97ef)) (q (w 0x36bc16681b7030e 0x222424f85fd17ee 0x133c68c4bf78f36 0x2fdc3e687c10eaa) (w 0x13f43cd88890df6 0x8fa37dc0b912fe 0x1a4c42c890d1a72 0x1b8a486c25b0d72)))) (q (q (q (w 0x13e437d4bf786ee 0x170c09746fb8356 0x120a097c49f0bfa 0x154c6114d3986e6) (w 0x22242fe853b1a42 0x25fc374812f093e 0x2e437d819f09f2 0x101a05cc79b09fa)) (q (w 0x1d5c267812f85ee 0x1f6c3d187bf0fb2 0x1b0c5924407995e 0x308e17b87128df7) (w 0x1d62690c4010ec6 0x141c37f890d0d96 0x1d92690c7a71a42 0x20143f387ad025e))) (q (q (w 0x1b2a097cb8b1a42 0x1f343e087550802 0x1f9467587a49a43 0x1eb26aac25b099e) (w 0x96c6aa880519d6 0x101c690812f1b5e 0x101e4868682825f 0x4be27c897f025d)) (q (w 0x51c08683fb0d79 0x6640cd8507028a 0x122c2478673112e 0x11a690c6af0d6e) (w 0x6640cb80910216 0x52c4d386af0ce6 0x1efc3ec878505ee 0x11e65787db0f46)))))) (q (q (q (q (q (w 0xbdc3438d21134d 0x1e42343c7e50f0e 0x25c34388811b66 0x1a1c44087aa8d0f) (w 0x19cc3578d608d0f 0x20143f387931692 0x11c05f80970d0e 0x67c4bf84f90dd2)) (q (w 0x13f409080b9025e 0x243458840478f36 0x11245fb40b98802 0xf7c1f085090772) (w 0x100448686d50dfe 0x4be6728046817f 0x164a343c19f1b6d 0xd2435a890912d2))) (q (q (w 0x1fea35ac3ff04ba 0x25a63c687e10856 0x1e0c3e0842b0f91 0x22242a989690d6a) (w 0x1a1c19388d3036e 0x67c27c849f15fe 0x34bc57f8a908d0f 0x18cc31787c7093e)) (q (w 0x135c36246878d0e 0x12ac3ef46b589b6 0x225c0cc8b950842 0x1abc35b86730d9e) (w 0x25a604b825d0692 0xff4588c3fb115d 0x1414160844d04ae 0x5ec1a383490a0e)))) (q (q (q (w 0x19cc33786af0de6 0x52c5a481e90cea 0x1e443f281b709a2 0x122c4674ce5812e) (w 0x113412b8b109a43 0x273c28385050582 0x1bcc0bd83470692 0x19d4339866f0d5e)) (q (w 0x13445a4814b03d2 0x308c3d2877f036e 0xc8c3e2809719ca 0x1e6c27c88eb064e) (w 0x4bc0cf86870fa6 0x11e27e879b008e 0x4644448d7b0355 0x120a097c04718a2))) (q (q (w 0x2acc0f4c5270882 0x36f409e803303c6 0xabc2fe82e903ee 0x314424f81191112) (w 0x444097819f09f2 0x2d44174412f808e 0x5432186b48583 0x8fc4e780d3028e)) (q (w 0x19cc41588970332 0xd2444686af0d6e 0x35a43ab466f812e 0x1f942008b2c8d0f) (w 0x1d92446c8050ec6 0x1e6c40b825b1102 0x2acc6b48dae9567 0x1a1c446879b09f2))))) (q (q (q (q (w 0x3142343c79b09f2 0xca4343488d855e 0x13f40d5812f11d6 0x223c27c87488d0f) (w 0x1a1c3df87550802 0x1a1e27e83070356 0x1ba43ec88810fb5 0x364c3c8474989f2)) (q (w 0x22043f34ab38fca 0x1e4c21588029623 0x2acc4468b111102 0x13e437488eb012e) (w 0x1f5a3a4c8eb0e92 0x32bc3c2842b111a 0x330a215c19f0f36 0x18743c685a307f2))) (q (q (w 0xba40fb81f31b26 0xc9c4b482e718b6 0x120a401c0970fbe 0x4f41ad837308b6) (w 0x7dc2d188290836 0xe408a82e9191e 0xc9c57c82e718b6 0x19bc12a825d0fc2)) (q (w 0x200c264861d0f0e 0x19be27c8119111a 0x1b1432180171949 0x273c06981570956) (w 0x1d1c42c88970332 0x1334265868310ca 0x25c08c88030cde 0x1e6c3fb866f89f2)))) (q (q (q (w 0xa1c47f82e89007 0x200c215488d8c3a 0x23ac3cd84fd0e92 0x1a1c0cf8047025e) (w 0x56450d40478f8a 0xb0607f82c0825f 0x351a215c6b70691 0x21ac4df468784b6)) (q (w 0x21ae2298ce70522 0x20e247fc7870fce 0x35240db4ab38522 0x192c65b81989623) (w 0x53c3c24b2d90ca 0xaf41824b518f9e 0x2ff2652c30d068e 0x33c43ae4ce583a6))) (q (q (w 0x34be6888b1e99e3 0x2e26a3c1f30b3d 0x101c3ab40bf817e 0x18cc27e8b8b0f46) (w 0x96c4ec87e6880f 0x35566b98d5c9a93 0x18cc05f4d619a92 0x1d7409087a70bd2)) (q (w 0x2fe27e8b8b080e 0x7dc241802d1709 0x22242fe82e917de 0x127c05f811918a2) (w 0x203c43740bf8f36 0x1f646578757123a 0x18cc27e8b8b0f46 0x247624584de880f))))))) (q (q (q (q (q (q (w 0xf7c4e78a0d0772 0x2e448686d50dfe 0x100431987e50f4a 0xc432986548173) (w 0x8fc28383c300d6 0x22dc37980b50166 0x19cc10282030cb2 0x357466889bd0cf2)) (q (w 0x358430280b902b2 0x1ae319825b0802 0x101c0358d550eb1 0x1ae27e8b8b09f2) (w 0x2d3a05cc1b905d1 0x96c101c679116e 0x2e2c657875710de 0xf0c48e440789fa))) (q (q (w 0x2cc4e78507141a 0x1004319865b112e 0x1f946a486050856 0x35721e1c25b0c66) (w 0x1d7412d83c30406 0x2fc0358119080e 0x2e2c27c81210f6e 0x5dc023879b09fa)) (q (w 0x8d4187406b8356 0x2fe35b86a90692 0x113406783bf1a49 0x5f440d85070a0a) (w 0x19c4325889702f6 0x2d443c284d1017e 0x24404b808b195e 0x33e31984f909fa)))) (q (q (q (w 0x13e40678d731969 0xa4462840cf8f36 0x1eda0bec30d02f7 0x1ac0cf8047019e) (w 0x74c54740478f8a 0x33e042868680d7 0x3c21dfc633102d 0x1e2a1e1c633099e)) (q (w 0xedc25844078296 0x13344ea883d11c6 0x113662d89e68857 0x194e002800702dd) (w 0x18f232ac16b1ad9 0x1c0ba465b80a2 0x8bc2d04687800a 0xa0620b8281121b))) (q (q (w 0x180248ec4630bf9 0x2a8c0a04a0d8aa6 0x21a607588689547 0x2ff25a7c0ff1435) (w 0x2d4630088d303ee 0x2222668c4fd0fa5 0x196c69d4d258aa6 0x3c416a82d709ba)) (q (w 0x42c08681990e26 0x1d1c32586930d42 0xc1c3198b3b0d06 0x349464340f1812e) (w 0x1e943f080f10fce 0xf7a078c79b09f2 0x1e4a32dc83d0956 0xb340fe8c871766))))) (q (q (q (q (w 0x2d2444485fd027e 0x2cec3a3864b01fe 0x1e6c04b849f0c66 0xefc12e80f10786) (w 0x3c63cd804719a2 0x78a1e1c4f90fbd 0x7c157846703d2 0x17f409f813b03ee)) (q (w 0xba417381111112 0x11c24f80f10232 0x2c62078c7f709f2 0x18cc6114111911a) (w 0x18cc267888083d3 0x22360f487a688cf 0xca44014b1981e2 0x9643ac8a870fce))) (q (q (w 0x18cc1df8d6904ae 0x1e6c27c85e909fa 0x200e0788cd11632 0x1d243ff81110ec9) (w 0x1d32088c11909fa 0xfe408883290cde 0x1b4c5a481990cb6 0x13f459d8d690c96)) (q (w 0x33444b480970bd2 0x2c64233863309f2 0x3c640180f10f36 0x1ecc3198d170f35) (w 0x44627c87a509f2 0x7dc00f8b850905 0x17f4174813f17de 0x464233c88918a2)))) (q (q (q (w 0x13e43f2849f0222 0x196e6b9886e8223 0x16b41a48d7f068d 0x206c41a810b0d5e) (w 0x56431980bf0c96 0x1e6c3d887a30cb6 0x35743db40bf89fa 0x2fc59d864b0cb7)) (q (w 0x1e6c02380f10222 0x19be6918b1e817f 0x6643cf815705da 0x205c389864b1aba) (w 0x25c3198b3b171e 0x46424f84668e93 0x200e1538c5088cf 0x1abc12b82591949))) (q (q (w 0x19d433982030d4e 0x1f640ac8d5d012e 0xb4408c84670f76 0x11c0908111017e) (w 0x3c427e86330f36 0x18cc61187a4808f 0x308c3d140bf89f2 0x13f405f87490c66)) (q (w 0x1a9c0be40bf8f36 0x5646688d5d0cea 0x2fc3cd83c30f6e 0x30a023c0f1008e) (w 0x18c46d440bf80da 0x44664085fc81e3 0x6fa0bec2991071 0x10a425741bf87fa)))))) (q (q (q (q (q (w 0xffc3f942038962 0x1e12233c7d30853 0x358c3c84749962e 0x1e8c17b87d892d3) (w 0x2c66019800a962f 0x1f7a378c1f50de1 0x308e3fc8b85899e 0x329619d822d0321)) (q (w 0x345e2dd8d410b79 0x6da6a0c5d91a25 0x2ab44e44d499b1a 0x11c3e24aad86ba) (w 0x223e4478782808f 0x17ea6aac29105c1 0x109c2624d618bb2 0x358e2da85fa898b))) (q (q (w 0x29926b6c4d10f05 0x33a2532c61d0ad6 0x9541418d739716 0x68432d8db69af7) (w 0x35ec44f4d7f869e 0x1a0c42c86931afe 0xf0c3cd8047063e 0x18bc65d87f29af7)) (q (w 0x35ec023862b0fee 0x9546c388c09af7 0xf0c34188591afe 0xf0a6bfc7e90f4e) (w 0x1e6c6bf831d182a 0x18943fc4d7f808e 0x35ee6bd8d7f1b2b 0xf0c34188590cb5)))) (q (q (q (w 0x66232dc79b0fa6 0x35743e94d7f8292 0x28ce0d08a329b53 0x36ce32d831f008d) (w 0x32440db8c9b0fed 0x133c3fc83190636 0x196c6d983c30ff2 0x196e3fa8d7b008e)) (q (w 0x1fe43f98cbb0fed 0x35ee31586251937 0x196e023865b0c5e 0x35fa678ccf10f6d) (w 0x1edc3e9878b012e 0x1f3c04b8cb49b67 0x318c3fb4db58f66 0x1fda631c7e90fe6))) (q (q (w 0x21646d94db78c56 0x6846ddc6831b73 0xccc6dd879a9b7f 0x1a745a44dc1808e) (w 0x26ec6d94dc389a2 0x371e3158c9a9b8b 0x18140238dc10c5e 0x1fcc12f875c9b83)) (q (w 0x11c18f8dc09b93 0x373616685bc9b97 0x373e23c846b0275 0x16fa6e8c8311b65) (w 0xb346e9c2cb1b9e 0xa140db82c51bab 0x11c32d834f044e 0x363e27c8d8e8cb7))))) (q (q (q (q (w 0x196a6ebcb491b69 0x36543cd80471b7e 0x18943ff465b9b96 0x14dc6744dd98c5e) (w 0x1b443e983e106ba 0x1874341861b0d26 0x2e2c0f981fb04aa 0x295c1418ba30506)) (q (w 0x11c6dd834f1bb2 0x372c32d8dd90f36 0x377643787bc9bb7 0x196c6ec8dbf1bb5) (w 0x196e6e5879b008e 0x28c6023831b1461 0x36fe30e8c1d1735 0xfe46138c890c1d))) (q (q (w 0x187441a883d0e6a 0x15242aa84f90dd2 0xcfc30e83cf036e 0x20f41fc890c9913) (w 0x322427c86e90c3a 0x6940d08dbf067e 0x11c5188319145e 0x28be32d890d9b96)) (q (w 0xa0c3798ba30a0d 0x1ba46ec81b7106a 0xd3c18c84f9063a 0x11c6e5865b145e) (w 0x196e32d80470636 0x6840d28ba31b1d 0x372c5178dd90cb6 0x370c1e1465b808e)))) (q (q (q (w 0x1d743c5862b0802 0x3142517c7d30fee 0x27a2518c11914ea 0x13746734a75834a) (w 0x1fe43c58db3145e 0x6846e08a2f9716 0x1e6c0238a75069e 0x322602385851af6)) (q (w 0xcac6bd8a2f0f35 0x322413f8285036e 0x3704023858514ea 0x338e67187d29913) (w 0x338a6d9c0970f61 0x1a440dc8c2b01fe 0x89c12a8a330682 0x196c3cd81a5069e))) (q (q (w 0x1d1a671cdc1008e 0x7cc17480ff1716 0x1e6c0d0834f051a 0x37646718a2f1bb2) (w 0x196c3cd8dc11912 0x464174465b808e 0x2436486865a945f 0x274e0d289d31689)) (q (w 0x1d5a644c4dd19b1 0x363a3abc7d504be 0xc744e98ba31bb2 0x11c32d890d1b96) (w 0x196e6eb8780808f 0x370c3ac490d996a 0xd5c51849d38e9a 0x363e67887de99c7)))))))) (q (q (q (q (q (q (q (w 0x370637f8dbf90b2 0x11a6e5c62f0fe5 0x3fc4df404789fa 0x1e3443587b89baf) (w 0x23fc3d9486b8ffe 0x1dc46ae876a91ff 0x28744f64ddb8ede 0x32f45fe4a1d8c3a)) (q (w 0x1e426efc1d30a9a 0x326a6f0c7e51b36 0x2e4450d4c9b8bd2 0x1dbc24987d89bc7) (w 0x1fcc1ff8dc49bcb 0x1e144e58cae9b8b 0x144423c85ba9397 0x7dc2a482e917fa))) (q (q (w 0xa142d085a30c26 0x14241fc83ff10c6 0x243433986f30a0a 0xc7c30e89cb012e) (w 0x333427c889f065a 0x20e24e5c231008e 0xa446e287b11722 0x2d44244847305ce)) (q (w 0x32ec18f832d113e 0x5643dd49cb9396 0x124c3dd4ccd8fca 0x37946ed8d5d1b8b) (w 0x124c3a54de79756 0x141c6f284010ec6 0xccc4e54de98a0a 0x216432e81229397)))) (q (q (q (w 0x13f44e587c48247 0x272e18f87b68cbb 0x37ae3be84931009 0x141232dcdb30cb5) (w 0x129c37484fd1ba2 0x183c6dc873a9bdb 0x36e66e2876a8e77 0x157c1fc8a951031)) (q (w 0x1cec6f485070842 0x13f46f2861d1ba2 0x11c6f58231008e 0x1cee25386e90462) (w 0x36d254ac4f91755 0x13e43744dc589f2 0x216427e8dc49bdf 0x37166f785050dfe))) (q (q (w 0x1f6a6f8c4dd0f21 0x33c26f9c78509ba 0x309a678c6ff10b2 0x142428284cf09fa) (w 0x133c6f44df599e2 0x37d46f584fd19e2 0x309a678c231008e 0x37d62848505099e)) (q (w 0x32bc20084f90eb1 0x1ffc26e878c9bef 0x23fe37488fe9bf3 0x13ec6d7886d1b15) (w 0x362e28485051746 0x37ee6f484cf1bd5 0x37d26f8cdf11009 0x25c6574dfb9bf6))))) (q (q (q (q (w 0x11cc2fe4caf8332 0xb1416682e71bfb 0xcbc27c88fe9bff 0x24406a864291ff) (w 0x114c4df86c50116 0x1e14673848d10de 0x10143ed876f0f62 0xde42d0886b0842)) (q (w 0x1874282850707f2 0x37445d28231008e 0xcbc113822f11fe 0x3712435cdff036e) (w 0x23fe1188047152a 0x23fc5d2873b0a09 0x37b26e2c32b1ba2 0x6dc19788ff0e76))) (q (q (w 0x168239dc86b1b8a 0x13f439d486b989e 0x68c1a7473b968a 0x3662627c28311ff) (w 0x36662fe85fb08e6 0x216446385011bb9 0x1f6a6e2c6ff0dea 0x133c6d787bd195a)) (q (w 0x18042a98ba30a0e 0x170c6e28df50912 0x2e2c1e184a71b32 0x371618e873b189e) (w 0xa141a781a31bed 0x371454a85090e76 0x313c6c58231008e 0x11c6e28a950e76)))) (q (q (q (w 0x3714678883f0462 0x13f439d8c4f063a 0x7ec5478b0899e3 0x35326c5c1b303e6) (w 0xba41738c8f055e 0x30143f08cd901fe 0x187427c87cf0dd2 0x6c40d98cf10682)) (q (w 0x339c3fc4dc58e76 0x52c3c24ce7974a 0x66c0cb80971ba3 0x7dc17480ff19ce) (w 0x2e9428284890c02 0x339e39d8dc519e2 0x1f6c6f6c0971691 0x231c3068df78f26))) (q (q (w 0x339c37f86f510b2 0x37145d28d990b86 0x2e9627e873b19e2 0x37bc5d28a951331) (w 0x8c402384a719e2 0x37ac1fc8a2299cf 0x231c37985050a0e 0x288e30e86750ce6)) (q (w 0x50c3f182af0cd5 0x1f3c3f38caf1832 0x366c3c7466b8fca 0xba454780ff1bc2) (w 0x183c2af89ab03ee 0x141437a88c70c1a 0x231c3358df70dd2 0xd0430e85050dea)))))) (q (q (q (q (q (w 0xa1451181b10366 0x33c467386e90e76 0x19ae1188047174a 0x2a546f28ded1751) (w 0x11c1428a230cd6 0x1ba45d2873b0462 0x2062335ccf119ce 0x14142838de507fe)) (q (w 0x19ac3c7c83f0e77 0x8c40238ce70dd2 0x1f1427e8ba519e2 0x263440d465d8cba) (w 0x27bc0db466b899e 0x68c4f4498d92fa 0x288e0d1897a93d3 0x19ae3d8866b0f9d))) (q (q (w 0x2e965c58ba31acd 0x32f4469839317cd 0x32be5c78de29833 0x113c4ac4ce78666) (w 0x10241dd882312b3 0x26643a1853d108a 0x8c4ba4cf19992 0xd6c2fb8ac09acf)) (q (w 0x2b066038aef13ca 0x179c4b883591345 0x25ec19781a71582 0xa9c6338439036e) (w 0x3666398851113ce 0xba4243802d1291 0x65c418873a9b8b 0x20c625e81430992)))) (q (q (q (w 0x378e172852b0b81 0x1b226b1c51d1ac5 0x121a6f6c6010a46 0x14d2297c2e90a5e) (w 0x17dc171853588ea 0x378c6b18c671bda 0x20c42634ded8872 0x68c22e84f69063)) (q (w 0x26126ffc489174a 0x37fc36483690a52 0x20c41d480651346 0xa9c0db8b5f12f6) (w 0x14bc07f8ded1bc6 0x187c2c184391432 0x14a61a2865d0462 0x66c0cb80971721))) (q (q (w 0x4846cc8528930b 0x14a611883450cba 0x13026ccc3ff1081 0x5fc0c58dff8872) (w 0x6cc142834f0682 0x313c5c84e018362 0x66c0cb80971716 0x132439d86ff10b2)) (q (w 0x20c45af80650982 0x14bc6f180ff1bda 0x8c430f85831432 0x38041a2865d0872) (w 0x4841a2865d0a52 0x10c13e80c48a53 0x69c404805700ba 0x12f40c0816d183e))))) (q (q (q (q (w 0x18044ad8439129a 0xac46038aef17ce 0x10e45b381b712f6 0x12f20c0c61f16d2) (w 0x2bec39486c907ce 0x6044fd4a198872 0x187c5f285111432 0x61425e41818872)) (q (w 0x24a44ad8439129a 0x144450c89fb180e 0x60421c861f17ca 0x4841a2865d0a52) (w 0x17ec24d85588303 0x36d24adc5fd0a53 0x1bfc42c865b1036 0x9f411680c49433))) (q (q (w 0x307e19781a684fb 0x209c0db897b04fa 0xba4016801f090a 0x1cea6f6c11d186a) (w 0xeca50cc6e91432 0xba41eb81e3000a 0x11bc550859709e6 0x17ec197822d045e)) (q (w 0x26344f38bef0bfa 0x1802700c61f0e62 0xb9c172846f0a4a 0x11bc29282e89c07) (w 0x380c5f785fd0bf6 0x380630f8e010b06 0x25ec1978ac1034d 0x1cc44be898d0b76)))) (q (q (q (w 0x11fa4c6c61f0242 0x14d2291c6010a46 0x358c2dd85230bee 0x160c2978de305c6) (w 0x148e30f8e01131a 0x1ef43c08d910f65 0x14d64868cb90cea 0x1a43e7839b1329)) (q (w 0x14d404080971b66 0x8b411186e902e2 0xba407f81b7065e 0xa9c6f681e30016) (w 0x109c11889e70522 0x368a29ac433087a 0x37ec6d787e71756 0x27443fb498d9bd2))) (q (q (w 0x265637486730de6 0x196c6da81591149 0x48437489951bce 0x14ac6e68b6c8cb7) (w 0xa9c57e48a585ca 0x148c213865b114a 0x197430f81810462 0x37743f3465b868a)) (q (w 0x48432d8534914b 0xd1432e81810a46 0xcbc50c45358462 0x378c07f82a7036e) (w 0x60429181210a5e 0x187c2bb85350462 0x279232dc3450cba 0x14444fd835715f6))))))) (q (q (q (q (q (q (w 0x8c429185350cb6 0x148e1a2865d0302 0x14d65c588331319 0x196e3ed8de50cd5) (w 0x2e92146cc1f0519 0x27b44948489189e 0x14d46278a188cd7 0xd1432e87310cd6)) (q (w 0x19ae0e982e901fe 0x20ce4948c4f0a69 0x11bc5d2897d0b81 0x6c417288cb0912) (w 0x3fc1a2865d0c3e 0x2fbc23785fc93a3 0xa142a981fe9433 0xfc23f8489174a))) (q (q (w 0xb8c50c8c0706e6 0x197407f811d13a2 0x2fbc2fd49d1868a 0xba46e281f71583) (w 0x24a462789d105ce 0x19ae33583450cba 0x23fe14188ff1251 0x20ce33580ff1065)) (q (w 0x27461d683c91961 0x27445d183df0ead 0x90410080690736 0x1bcc34986cf047e) (w 0x2e2c055898d0dfe 0xd3c47f818902fe 0x7cc00582311252 0xac40dc81f703a2)))) (q (q (q (w 0x19ac41982e705d2 0x148e0c081210a46 0x14146d78b851aed 0x334c0cd466b8a12) (w 0x19ac37f88590eaf 0x1ef40ac87e69067 0x231c0cb860d13a3 0x141437f86f510b2)) (q (w 0x12244198a230dd2 0x170c6038be70c02 0x256c15381b71432 0x2dfc5f2861f13ce) (w 0xd1432e80ff0462 0x2bf6665883295f7 0x2e166dc89bf1751 0x288c37489951332))) (q (q (w 0x279c1538afd036e 0x4841188b7f17ca 0x148c1a2865d0302 0x3fc0c0852315f6) (w 0x20646828762932b 0x4846f584931756 0x2dfc4ad8dec95f7 0x78c4b18b7717de)) (q (w 0xb9c15382e917ca 0x2bf657b848492b7 0x1974118899512b5 0x256e2918121068a) (w 0x26561a2865d17c9 0x2dfa5bbc3cd09dd 0x19aa5f3c3450cba 0x6046e0866b95f6))))) (q (q (q (q (w 0x1044594848495f7 0x1702208c3e5082a 0x74c465851108de 0x3072594c1b105ca) (w 0x1a260fc2850af2 0xf9c1f5818902fe 0x7ec30f834f0016 0x20cc244860108fe)) (q (w 0x84c5948a19183e 0x8c40d883450cba 0xf9e08d811d01fe 0x2143ac81590ea5) (w 0x2164419c19b032e 0xf9c5f3866b0dfe 0x24a4291818101fe 0x1a20c0c95b11fe))) (q (q (w 0xe9c30f848707d6 0x232c5e98aa117de 0xf3a1f3c1b1183e 0xf9c57d866b8af2) (w 0x2c1a7818902fe 0x74c0fb81d103e6 0x60417382e90562 0x8c449488ff0426)) (q (w 0x6c429183450cba 0x314c172418192b6 0xabc17343e78366 0x180423789928a47) (w 0x7dc62a82e70a22 0xc645a282e503a6 0x1e2a0c0c181055e 0x1fe43e987f31912)))) (q (q (q (w 0xb1415c48cb94ae 0x2ea436f880092b7 0x36e46f584931756 0x238c46386f30a0a) (w 0x66c33a86730d4e 0x196c4f480970dd2 0x1cc229ac1210a6a 0x232a32dc3450cba)) (q (w 0x279c32d8be501fe 0x196e1a2865d0462 0x37cc28483ff1bf1 0x20060b284be8dbf) (w 0x39c17186910571 0x2c2232dc1810cb6 0x10043b048cb9882 0x1c4ad4a198fae))) (q (q (w 0x2b661188ad912b7 0x2b646a685250c3d 0x197417382e91196 0x295c48648cb868a) (w 0x2e2c4c686ff10b2 0x3ac46c490d8242 0x30ac15c80090876 0x232c1a2865d121a)) (q (w 0x24360c0865b05ce 0x121c29785270b3d 0x1c077822f03c6 0x27a416282b90682) (w 0xba45f3890d0512 0xd1432e823105ce 0x1e424f4c1810cb6 0x2b663dd880508a6)))))) (q (q (q (q (q (w 0xd640db841d04f9 0x12044d6887b094a 0x2407780af090e 0x1fea13ec2e70572) (w 0x141220ec7ff132e 0x30ac13e46df8dbe 0xd1432e82e903ba 0x196c46589e90462)) (q (w 0x21ee48681210302 0x15f4486c36b15f9 0x144c1a2865d10f6 0x60432d88cb13d2) (w 0xba44ad81e290f7 0x196c43d823105ce 0x3434458465b8302 0x212442381eb1512))) (q (q (w 0x15741b58ad115ee 0x904028819890f7 0x2194341864b0d26 0x6cc67248cb8116) (w 0x15d41e484c292b7 0x1bcc28483f90b4a 0xf260cd85350ce6 0x3fc4a78a411b89)) (q (w 0x19741188b8b0792 0x23fc4ad81b1068a 0xa141a7818b02fe 0x7dc58481d11252) (w 0x60432d81b317fa 0x6cc5fe81f70cd6 0x196c14281810362 0x1d7443687f28793)))) (q (q (q (w 0xf2447f8865112e 0x18043fb43c98cb6 0x12242498bfd03ee 0x60432d81b30792) (w 0x113618d844c8793 0x2c2229acb8f0fb1 0xb9430f83190a4a 0x2d141e4465b9b2e)) (q (w 0x107620e87fc8cd7 0x15641ab83931551 0x23fe4f382a31612 0x210c3af8bb5105d) (w 0x8c4226475f8ec6 0x26b60d98c94905f 0x2c2d283a90ae9 0x130c0e881f7055a))) (q (q (w 0x3fc0a182e905ce 0x192c04b8b8f0332 0xfe42648df30dd2 0x1974420899910ca) (w 0xa1418e81b1068a 0xd1432e8b7f0aeb 0x2e3c6f9899893d3 0x323c07f8be5063a)) (q (w 0x2a260d883450cba 0x1fa554c2310b05 0x31426183cb0756 0x2041fc84c90dd2) (w 0x2aa43a388411332 0xc5407f81a70c3e 0x7f417482e5063a 0x362c5848bd5069e))))) (q (q (q (q (w 0x6c40d983450cba 0x2c1257dc9e91512 0x2bf611883450cba 0xf2433589e91512) (w 0x1fc00e80c49653 0x29041d583a50016 0xc7437484c10986 0x204042875f0506)) (q (w 0x3fc50d87470286 0x132442083f90362 0x197441a872b1332 0x2344374407f868a) (w 0xab4005831d062a 0x1fc17482e703a2 0x2bec59489990992 0x27a41a2865d1512))) (q (q (w 0x4840c083c90cd6 0x7462898b7880ff 0x1d7e3798401175d 0xedc4f4c0530d79) (w 0x12141ae83e307c2 0x3fc08081050332 0x12246f28535012e 0x124c0908491091a)) (q (w 0x1b4453b84c28a6b 0x37c433c8bab02c2 0x33640cd84c9099e 0xffc04b8deb060e) (w 0x2a261b5848494ef 0x183c2bc855f10d5 0x1b4c39a8df10a6a 0x219441a831d0c96)))) (q (q (q (w 0x26b41428deb069e 0x60409083450cba 0x19ac03f84930792 0x29dc0e887d88a6b) (w 0x323c3fe80ff023a 0x6c424481d313da 0x20d439a8bf090d7 0xc7418a8459181a)) (q (w 0x2f542e185e505ca 0x12241a2865d0bfa 0x14d443587f70366 0xf2403f84930cd6) (w 0x4841a2865d0302 0x15e41998dba80ff 0xc7c1a2865d0c3e 0xf2641a871e8303))) (q (q (w 0x1fa29ac32d0571 0x11bc2dd41818302 0x149428e82e90bcb 0x14762ea8cbd11a6) (w 0x20c4260806516bd 0x47407f84391bc6 0x1f3c6cd87848cd7 0x19ac43183ff0e3f)) (q (w 0x1bcc28285090992 0x3fc19989850ce6 0x197430f851d17ca 0x74c477451d868a) (w 0xb9c17482a70cd7 0x5643e7451d8a3a 0x66c0cb80971b66 0x604090851c9063)))))))))) (q (q (q (q (q (w 0x25c45aa451d80fe 0x10e45b38c670baa 0x17542f288d290d7 0x1e246cd87dc8bcb) (w 0x211429e895891df 0x218c39584050812 0x23bc4cc88351082 0x21ac2f283331bc2)) (q (w 0x181457e8511023a 0x1fc0c080ff0b4e 0x604554486b8a3a 0x25661a2865d0c3e) (w 0xe1c2524a778a3a 0x175457dc481090e 0x1444633843914b2 0x2ca62ea8bd295fb))) (q (q (w 0x209c1aa83b112ad 0x141b68b53094a 0xd6c1b283ee92af 0x274062807100b6) (w 0xccc0d340718822 0x7d40f9834f00e2 0x2ca44ab800b03c6 0x29dc2888afd14b2)) (q (w 0x8c417382e90562 0x197430f81810242 0x21ac28e807f068a 0x104629e83c880e3) (w 0x124c24488d30fed 0x339a038c07f00e2 0x14764ca807f01fe 0x187c29785251581)))) (q (q (q (w 0xba417383450cba 0x3bc29a45258a3a 0x6dc13e828c8a5f 0xba40ee895b065a) (w 0x1c409082310a4a 0xd1432e807f0a3a 0xd1432e8be50302 0x279c00382b884fb)) (q (w 0x17845fe81f703c6 0x2562146c6010bfa 0xe9c550451d84fa 0xfe4005808107de) (w 0x46c23a88410e8e 0x149614680ff023a 0x190c08280910e8d 0x1fd42d784470d8a))) (q (q (w 0x232c39088630812 0xccc4ea88411332 0xae406680eb1166 0x2a842e185e1076a) (w 0xba414881b917a6 0x8c4146852505ce 0x178646d84c28a4b 0x47408d8a1b0286)) (q (w 0x2904574486b81fe 0x14d643582e70a6a 0x1b1458d8c6b0f01 0x23bc2048845089e) (w 0xccc0488de110c6 0x26641dd8a1b0e8e 0x2eb43d9486b9082 0xd640d8857291df))))) (q (q (q (w 0x121c57d81e306ca 0xba429789630902 0x14d443580ff05ce 0xd1432e89990992) (w 0x149609085250462 0x1224249828d0fed 0x9f428e82310a4a 0xc7c0c0807f00e2)) (q (w 0x2043a3407180fe 0x6062a483ce80ff 0x1dd213ec9ad0899 0x21646eb428d80e2) (w 0x141414886ff05ce 0x295c3c584dd08a6 0x2e9228ec7b70ff2 0xd3c142828317ca))) (w 0x3fc3ba83410342 0x6cc0d881d305d2 0xd1432e80710a3a 0xa3b))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(21,122060287918215),(24,1188999232510689289),(30,954875282531164297),(35,14966702233),(53,1094501715594895529),(56,869295341986766873),(62,544755278406032920444406988938),(63,9597616150),(80,1071971074416189575),(85,113261375783055),(86,132505044336841),(92,12282150951),(93,29058351118),(95,62870046285209169762017416),(103,824229104915439633),(110,65289816489413132611166344),(111,1080983767806246939),(120,7583834159),(136,76171514087164425658622131),(138,100616656593031),(145,130869503854043088608698382),(151,70374851567638),(176,707150362641645626),(184,119859250954395),(185,1076465869292830766),(189,12282175539),(190,576523978181894170),(192,76171219038348882730123433),(199,14832279698),(206,70370489188366),(215,1000367381845531651190460612648),(221,2176963526717933445159),(222,31131758528153741401669642),(223,12987084355170455904329),(225,3099404326940413845510),(232,133056410804390),(244,8120705079),(245,127008090243279),(248,7627077366491404415415201427030088),(257,856689267197407851383156326406),(259,1918668573440794230794),(270,5760432135305891093627553429299226),(274,8781717634463827353766),(283,130845172359183),(285,1445681871819456550),(286,1292559484488859662),(290,100067437764751),(306,11806492703664235683857),(318,5111783787408689519474229879693486),(320,1085498365972947089),(325,4868293345967713892560297736126604),(326,869295343598043183),(331,17833685210871661313736710),(335,34456378341592113233592338),(336,34456525915544701768908806),(341,1099011913835520147),(352,15975704552955713871886),(353,14020966716625669070901),(373,100617260753031),(376,1842038771873669164),(386,36269877760486248263516184),(414,138551351525532),(415,16913465473),(425,216059672625224),(433,1878064824006098994),(435,1040448076048335047),(439,8781690634858376126599),(448,131955422773392),(450,8781636581217151434894),(462,27506161805062804009533446),(464,3099404326940615180298),(479,532528),(481,1826906),(484,576527279736946744),(487,9298244511517264707756),(499,9298276039460147052713),(500,8080606234080112173199),(503,936862535504150670),(504,1085495067505451184),(513,111225898279992691517825041),(515,10469728283),(519,132505379938511),(520,4722911480553876947000),(521,127007485771918),(526,76171477310785256679997496),(527,959381633421082768),(528,193521630543951),(529,589329281028905280860004360358),(532,16106790991),(533,70374851715098),(550,8486371571451095793832),(553,68723436568605),(560,54407565543407564495143048),(562,216198623187353614),(563,16107814993),(564,73752592536779443454320793),(598,60147454136610015368790030),(603,133055739748507),(604,121509726740635),(610,990912328102002771),(623,37480131907821365445066780),(624,1139544312226996437),(633,138553297944732),(634,71939277553793147855814795),(640,1711438235534524507),(645,69955552220664109067963232467118645286),(654,623991602387195385980480323631),(657,133603213631638),(660,9187577558973267255464),(666,42041744259533924628219395699002237056),(672,36573880323514957748928556),(686,74962256325246109491724454),(688,13577380167729594302541),(690,4132561606655254822952),(691,4575283473772280610860),(698,41875570438028963805321708019013845039),(711,111228776327857510518947887),(712,4722875449006468112431),(725,921139219441970303187357958226),(726,222654258888719),(728,9335174029560409325768),(729,4722875446808317386800),(745,9335174027361318961352),(752,67103500542406479582478470),(753,136355885244595),(754,1139547611231699095),(761,4722911482202406191160),(769,136904768684149),(781,3473536),(788,13872496542763753201720),(794,213856219643910),(795,37783212016548400826384464),(796,216055242899462),(797,33853797224871843798024232),(798,27202970889757340920266758),(799,213308745809960),(800,222652312666118),(801,224851335921670),(802,224853617901608),(803,3449143),(804,3023169),(805,3514655),(806,3547451),(807,38690238436167345846763570),(809,119857237680263),(810,120409073868934),(811,3186959),(812,3481873),(813,5111783787408320548563958669697192),(814,1004403330808021039),(816,3186967),(817,1992356458997280227334),(819,3449113),(820,3514649),(821,9335092938926110179495),(822,3350811),(823,19647073944799953952104458),(824,3514653),(825,3383583),(829,8590147598),(830,2351232),(831,10134487054),(832,50583440990256),(833,3539072),(834,3187043),(835,119859250946183),(837,3186987),(838,2140020494574620327942),(839,8191327262808678695062),(840,12282405030),(841,3547439),(842,3186995),(843,9298276030114096889970),(844,3383607),(846,157788509274192),(848,3547447),(849,14899863727),(850,3383611),(851,3416379),(853,1693419988129865753),(854,8389353560),(858,224306613780509),(860,3547457),(861,218258695880776),(862,3099395317538511470598),(863,3318091),(864,3318099),(865,222656742391880),(866,224306009833544),(867,11437499272096421175334),(868,133605361385670),(869,8389353552),(871,3383631),(872,3481935),(873,3514703),(877,4206235996809310306322),(879,106394770366077687724769368),(881,4427619444241717592088),(882,3383643),(883,2842911),(884,138553096110173),(885,3514715),(887,100957481194278136622710854),(888,126455515504777),(891,2892057),(893,25390246441301327309316143),(894,8892402621749313249456),(896,116011027513491),(899,3449191),(900,3481959),(901,106114416181405),(904,132506655146185),(905,8590467128),(907,13651153631026661179442),(908,139103053766856),(909,626472622171621152804904214728),(910,1099011914909311159),(911,65894057930187574876946454),(912,3416435),(913,3449203),(916,133605831188693),(918,102816283992218),(919,133605831123122),(920,16175128798),(921,71939277603338244805198022),(923,3121280),(924,9298244511517264969931),(925,106394622792125097779920988),(926,70374918914128),(927,4722780858021130616846),(928,576529479565672540),(929,3440768),(930,9187573055923462799573),(931,8590114830),(932,7600900826067928465436),(935,8855301942176215605295),(939,157239826833430),(943,1589814104137277454),(948,1116992773347090489),(967,9150666037730405777500),(970,819750799357165583),(971,126042102344548467646095419),(974,1080959577744744497),(1024,67103500542408132071235723),(1025,133602945179801),(1027,1504264403250921542),(1028,14832836817),(1029,8781650092016033931406),(1030,1360113478899417105),(1031,2629919),(1032,21542158358),(1033,1117019161626460249),(1034,8486186887577791701081),(1035,8590467120),(1036,1117024659184681049),(1037,157236270161942),(1038,10552654622728702066710),(1039,8191286726563405881489),(1040,4722659247634971279374),(1041,3449209),(1042,3088705),(1043,1117012018828288152),(1044,14564294809),(1045,3383599),(1046,4464621029225822355481),(1047,8486371571451095744559),(1048,10552519508142810587158),(1049,10552519497144875737110),(1050,3383424),(1051,3088695),(1052,70372704010266),(1053,576527280542253112),(1054,8590688336),(1055,2891904),(1056,8590655568),(1057,1080990364070625361),(1058,544999334170386520),(1059,1117024664621293736),(1060,74962256325246109491986630),(1061,1071975472530317447),(1062,111610229284998),(1063,119311240405195),(1064,71939277598836844201033870),(1065,116562259992721),(1066,954876934080757899),(1067,111610833289350),(1068,3547423),(1069,11142297321521979711530),(1070,100617059221639),(1071,100617059246215),(1072,11806492730053185962031),(1073,1080983767806247005),(1074,3506304),(1075,102816619585650),(1076,100615717068947),(1078,193521630511121),(1079,157236270161934),(1080,911162559004888571988586995760),(1081,15200662114419358572592),(1082,1094477525801844870),(1083,11437526296992653131814),(1084,109962371203209),(1085,41210976806739634230923914120258715799),(1086,8892366588004559020166),(1087,1040453574210150550),(1088,576529479901085761),(1089,157233853964302),(1090,4722659249284373151770),(1091,8929066404873044705419),(1092,16712007833),(1093,1139547611231568050),(1094,12214804545),(1095,864759302471499804),(1096,842269349062525062),(1097,209465555779672),(1098,1121530463808848073),(1099,3514721),(1100,66526628028441),(1101,562999986569617456),(1102,132504104542368),(1103,16980123816),(1104,3121473),(1105,102814874558598),(1106,10552672637127211581454),(1107,2842939),(1108,2580767),(1109,119859653386330),(1110,9298028310144358809756),(1111,3099395317540793450536),(1112,127007553347786),(1113,1139531116141191322),(1114,8781690611216795689130),(1115,3481903),(1116,4722659243236857790478),(1117,1292563883072208918),(1118,2547999),(1119,2482304),(1120,4722830383871055749134),(1121,1040432131183337622),(1122,9335052420824927125704),(1123,3416445),(1124,16712106137),(1125,70371898605579),(1126,106114953126063),(1127,213310893555784),(1128,8191345281055478464651),(1129,139104933011672),(1130,106115422847144),(1131,999919528296235155),(1132,8191340772507981660298),(1133,986402131471908998),(1134,1139547611231699122),(1135,842273747645841542),(1136,8781690611216795689102),(1137,3416411),(1138,136352327803005),(1139,2744607),(1140,824257699600760999),(1141,16644571265),(1142,1085494517078286505),(1143,981886983817895994),(1144,539802914745270831757384581259),(1145,990912328639307915),(1146,1040432130981970062),(1147,13208413754460270542886),(1148,116560246309013),(1149,8781492448984833335435),(1150,932347939015483531),(1151,5111783787408652625982783657197736),(1152,74962293218737005958398120),(1153,1035930179346415643),(1154,16644964481),(1155,1085498366644265136),(1156,3481969),(1157,131955691233424),(1158,614090803816416128959830941846),(1159,589326562126542395645128458378),(1160,563013731270271032),(1161,120410684883144),(1162,4722659249284775821338),(1163,842270998531358858),(1164,102266796662930),(1165,128108004450454),(1166,136904030486741),(1167,105561236906039),(1168,136352327213111),(1169,8781487944834846146698),(1170,1135028616293875868),(1171,1116998270905163831),(1172,138550948733084),(1173,121510196502728),(1174,1117027414004408500),(1175,8191345281055680061587),(1176,113812809334922),(1177,130853629173902),(1178,932341341543014542),(1179,9335169527061367455956),(1180,1414193508872806426),(1181,1071953479747092526),(1182,8781438401940410212494),(1183,9298248997517256466510),(1184,126447528566823),(1185,12282150963),(1186,157235464757270),(1187,1076474122610204806),(1188,8486502188486216564870),(1189,16443654365),(1190,133605361270938),(1191,599232499111764944048062873734),(1192,127007486197902),(1193,122059884912775),(1194,999920627405652118),(1197,1089998115900416169),(1198,8855301946026721869968),(1199,74962293218737005958660296),(1200,134704738697353),(1201,115462613680263),(1202,133605830336563),(1203,1139544862251253964),(1204,9150404801458388541468),(1205,136903694622889),(1206,1076485117055426698),(1207,138555110105300),(1208,16645005533),(1209,1099011915781652655),(1210,1094477526070509718),(1211,83022926962826),(1212,1094477526070542490),(1213,12953428128),(1214,16175194339),(1215,16913006721),(1216,1094496769940324502),(1217,2842752),(1218,10552465453950152597526),(1219,136905573867689),(1220,122059885191318),(1221,8154384215269987958920),(1222,871585959134110393705593700480),(1223,576511335744094230),(1224,999919527894032538),(1225,1094498968359362743),(1227,563016481593032760),(1228,8590688344),(1229,576511335945879578),(1230,68725584314442),(1231,1071983718934585510),(1232,139104597278893),(1233,8191345281055680217292),(1234,252231819058159630),(1235,175930249584696),(1236,138554371711148),(1237,8892402629997260972201),(1238,1135044011537342633),(1239,9187564047074940551344),(1240,7626978365444732941555844298317849),(1241,9298244511517265076432),(1242,71937727887666724293689483),(1243,73448995856160252103032966),(1244,8523206506205483950226),(1245,157788509241424),(1246,576509136116858897),(1247,157234122432534),(1248,515043509127709532471063355532),(1249,127007687565462),(1250,8781650092566124912779),(1251,576509136183967766),(1252,1657386792527921231),(1253,16980123706),(1254,8892402627248079167657),(1255,1585337445699412041),(1256,1135026965348057115),(1257,65892213201737007855960078),(1258,3408000),(1259,70377133506589),(1260,8389140528),(1261,76171477315273469722001586),(1262,576493191252230170),(1263,8781474434036165386382),(1264,576491542320398358),(1265,1950088878576943126),(1266,8486502191785020342472),(1267,1035928531555958952),(1268,25390246454815972804149254),(1269,133605830877331),(1270,136904701575337),(1271,1121529913046130869),(1272,95669055742095),(1273,1139547611231781084),(1274,1080992019110232231),(1275,14020647011082321240156),(1276,1558296054712582203),(1277,9298276039463033012434),(1278,61147084261578683486426445033085993032),(1279,544999333566283856),(1280,4722780858021130616849),(1281,8191340772507713495179),(1282,70373106712624),(1283,175930249584688),(1284,1121528814205984976),(1285,157235464585233),(1286,136905372663977),(1287,596759038729620380977033912376),(1288,1032515441575166157706788298778),(1289,134156726722611),(1290,9298280541963484373200),(1291,12282159242),(1292,1089984369185931345),(1293,8590147606),(1294,9187523510829668098217),(1295,238052857880632),(1296,70377133736027),(1297,106114483200145),(1298,133049296560245),(1299,114852675792885822756905011),(1300,122060287819799),(1301,8781442908838840983698),(1302,12281339927),(1303,12282282137),(1304,7969948303579313021064),(1305,106113409425553),(1306,37783101318056363772248104),(1307,8191340768109532520602),(1308,999919527356243995),(1309,71939277558301698439864459),(1310,122060287426643),(1311,1558314196654506013),(1312,14161469587),(1313,122059884773447),(1314,122059884716167),(1315,62128581705807),(1316,139103053611165),(1317,132503232192657),(1318,8929224050653963911366),(1319,1842015679511912458),(1320,1121527164602958025),(1321,1085498367919333575),(1322,1085498367919333552),(1323,12953387165),(1324,139104530219221),(1325,999917877821104281),(1326,1139544311555612853),(1327,127005875314838),(1328,1504253408134668358),(1329,1094475326778867880),(1330,1139543212446965933),(1331,116009685147786),(1332,62871706699349633019265160),(1333,1085494518957637836),(1334,7464233779847732961745848897241160),(1335,122055857741895),(1336,1040453574210502857),(1337,576529479565541464),(1338,132504104411281),(1340,9298276032309361516649),(1341,9334894772295564476554),(1342,25390430940271107805143046),(1343,1040453574210281607),(1344,8929066404872709161106),(1345,576511335207223318),(1346,10268893322),(1347,38690238458665550962065448),(1348,1040453574210478230),(1349,122060286877719),(1350,999919524135018571),(1351,133603213631654),(1352,139100771745960),(1353,121510733349021),(1354,1117015313335664729),(1355,616566986126441793164238241960),(1356,1139544862318362829),(1357,16712106073),(1358,136905573269596),(1359,75264524673627467636146349),(1360,16711885004),(1361,9187397371002539376776),(1362,136905372786904),(1363,136905372664009),(1364,1080995317645164591),(1365,9335174029561080225960),(1366,911195808523720590460904398919),(1367,842273746773524627),(1368,1612416766616059942),(1369,98414881103898),(1370,113643749973274493660758072),(1371,7969754636150751019153),(1372,623997044361407791259610415304),(1373,16979919005),(1374,136905506881717),(1375,8892393620597372199057),(1377,157233853972505),(1378,1139547611231641817),(1379,76473745663681218024734920),(1380,8191340771957957787802),(1381,76473745663681217957617864),(1382,8966153550553756844200),(1383,9335174031211019157681),(1384,127558852821199),(1385,1090001967211135142),(1386,139104932790485),(1387,113809252556943),(1388,9298276008122253246514),(1389,869291495575978128),(1390,14020102025499160502364),(1391,995415378108162204),(1392,1842034374364004401),(1393,819750800968704143),(1394,36272091640008665385730100),(1395,133606300934298),(1397,1094496769738727571),(1398,1121529913046376658),(1399,136905506963669),(1400,1089990971155439762),(1401,1040450275071049862),(1402,127007485812883),(1403,74962256325246109492125894),(1404,9335169527061703000269),(1405,9150584976239540502678),(1407,139104932790453),(1408,9335174031760506552529),(1409,70372703944730),(1410,1080990369305968814),(1411,1135041812513890484),(1412,1135044011537268916),(1413,12765561280206010277917),(1414,999917878424813703),(1415,1135007172125237302),(1416,8966153548354129592488),(1417,8781519470032237764750),(1418,1071970520835145863),(1419,9150512902143969075257),(1420,689131017068429449),(1422,1441220608355999797),(1423,1747432393037717551),(1424,409875948964806685),(1425,1441222253865246745),(1426,1819489987075645487),(1427,102816485294234),(1428,9335174031211019157671),(1429,8781442908838572466311),(1430,85770497384462),(1431,58034195414786414059061384),(1432,8892402596458196713614),(1433,71939277553795349765021835),(1434,69520872399639044158505094),(1435,999920078253801619),(1436,8781695141208057569449),(1437,3506241),(1438,70427603630808318149271692),(1439,1049465169229701263),(1440,1121529913046163637),(1441,1040428282691272873),(1442,12953542824),(1443,1085498367919390893),(1444,157236269916174),(1445,936862535503716487),(1446,9335052420824927109274),(1447,10134487066),(1448,76473745542053789032677545),(1449,999917877820973194),(1451,9335169526511208620205),(1452,941365585442832528),(1453,1135012671227568284),(1454,73148203422954522642923666),(1455,98416425255046),(1456,8966135548799832473746),(1457,130304208887976),(1458,69521425968611482745856134),(1459,133605831172274),(1460,133605831172277),(1461,8966135553747634798738),(1462,9298276039463032750258),(1463,70428415436174596618125454),(1464,127005875363990),(1465,8892402627794479456427),(1466,71939609680754869359984774),(1467,1135028616763703505),(1468,127008761307302),(1469,8523413689381267292294),(1470,9335038906177552973978),(1471,16175055055),(1472,9187564047074940698790),(1473,15906275496),(1474,86447346525261848728248342),(1475,1859699),(1476,9335174031210079281335),(1477,113259361722383),(1478,70372435369998),(1479,70374046162966),(1480,927843788289327131),(1481,1080966175620202523),(1482,1504264403250921486),(1483,927847080649941007),(1484,6862981525172779073674),(1485,106115422912680),(1486,842272098110234792),(1487,1085464278964977830),(1488,1071955679106105486),(1489,131955220938833),(1491,102815948431406),(1493,1117012564556595289),(1496,73450730043775005798588550),(1497,102816418168989),(1499,10201538649),(1500,9298276039463033053394),(1501,435806883542358030672054009992),(1502,106115422888111),(1503,8781519472781620985998),(1504,8191327261707488919698),(1505,8781442908838773792903),(1506,71937986160098154804035729),(1507,788210208870621318),(1508,1071983717189550255),(1509,8781654582419776725158),(1510,1085466478122492072),(1511,132503232192687),(1512,1080992019110371495),(1513,1121530463741853863),(1514,76171514204273412018700455),(1515,1711436585663078508),(1516,1121528814205984944),(1517,914332989407846546),(1518,6174736449),(1519,132505379938449),(1520,4908912643605202259443826875285704),(1521,981896331680506002),(1522,15503966415),(1524,35737819283481),(1525,106114617516192),(1526,1089987120784113843),(1527,134704335896755),(1529,134702456807590),(1530,1103497919666249878),(1531,4427619444241717583896),(1532,8597218688323234185422),(1533,1071953480082833547),(1534,1089973376687440038),(1535,972870438983245959),(1536,4612095889978306191377),(1537,1071984816164249742),(1538,76171514199768710396608681),(1539,136904097546441),(1540,1022416083205062823),(1541,15503966383),(1543,549710665635826229906024611984),(1544,1080977172481056822),(1545,7969808679346547925128),(1546,1089956880321306671),(1547,106114214731921),(1548,9335174031210951860392),(1549,21475369016),(1550,9298280541963953766569),(1552,106114617442461),(1553,16913219677),(1554,8781699616766715854990),(1555,1135020365459718225),(1556,927827294809628700),(1557,12282405014),(1558,8486502186283435081811),(1559,599232499111751435999570624679),(1560,16175194158),(1561,69521425955100687219212422),(1562,12282093703),(1563,8781487945385206186150),(1564,9187577558970112794774),(1565,788225054022451334),(1566,8781442908837834277003),(1567,9003105614086855344295),(1568,1121523862846480534),(1569,9150675058121249792105),(1570,136354877808745),(1571,981870491076845706),(1572,72846562218811482409656486),(1573,1049431082355728518),(1574,16712106197),(1575,106114214764689),(1576,12282380441),(1579,8966153550553756868782),(1580,614090803816416128957213434024),(1581,842273747646120104),(1582,1135041812513841332),(1583,9298249016208954138736),(1584,5111783788315420822729688700616904),(1585,113648177709826065356980280),(1586,986403781008244890),(1587,134156727894235),(1588,1094496769940324487),(1589,224852074258438),(1590,1841985993033531402),(1591,8191345281055143190685),(1592,1085463728873414798),(1593,842273747646087325),(1594,6899906535768945041562),(1595,133603213631623),(1596,842273747176325270),(1597,842273747176317063),(1598,34155253799430815851380785),(1599,16711819465),(1600,9298262511619103187123),(1601,8781492450084345192587),(1602,1071952930192801931),(1603,16980074664),(1605,12282380435),(1606,127005875388591),(1607,1040434330542112918),(1608,68727597850716),(1609,73448811159008440918695962),(1610,9298280542513910939817),(1611,1949915),(1612,1949903),(1613,136902150684784),(1614,11437499272096421175318),(1615,136904768741527),(1616,1121528813870375063),(1617,1094498966815826101),(1618,5111711971772808855189187672096916),(1619,133605361016971),(1620,100617059377302),(1621,70374851567630),(1622,576510785384570897),(1623,7600896313669523464214),(1625,119857236893723),(1626,1288149350664855566),(1627,10469466139),(1628,981870484633567246),(1629,139104932995265),(1630,139104933011688),(1631,589328978649876424612765589638),(1632,102262299353139),(1633,8120926288),(1634,8120926233),(1635,1089954680828477532),(1636,8120893520),(1638,1117012566838542363),(1639,837755298705260571),(1640,1826894),(1641,9664061455),(1642,9150620988537844391975),(1643,133605360877718),(1644,508957340729729046),(1645,28455182449),(1646,8781447412438468468878),(1647,1441222257086570543),(1648,1441222253865263129),(1649,7969898763983411945608),(1652,11142869348493644128270),(1653,576527277119430704),(1654,1099011913835569335),(1655,157233317101585),(1656,38690201565196648218157144),(1657,222659493994568),(1658,175929981149209),(1659,222659225526348),(1660,601710797078850408706309669009),(1661,98967926202513),(1662,224308761436232),(1663,837770148085809267),(1664,986391133134405766),(1665,12080971821),(1667,8781582520977380950155),(1668,37783396483989686670753832),(1669,36573105438660073663946796),(1671,71939277607841844432085131),(1672,213858971246598),(1673,136905574195431),(1674,15973703887),(1675,9003105606937009897652),(1676,70374918840337),(1677,1071953480082833423),(1678,16175055023),(1679,226506979377231),(1680,1747463181846544456),(1681,213858702778378),(1682,136905372278937),(1683,562999986569568278),(1684,1085498365570318473),(1685,76473450493255291823153328),(1686,1139547611231707305),(1687,19647221518752543628550150),(1688,1918682085339187970058),(1689,157233853874183),(1690,8892402621749917253808),(1691,238050374803470),(1692,69521204567150204940370054),(1693,767614100285683728870908674075),(1694,2176950012070290743302),(1695,13209463093723271061542),(1696,1121529914053157045),(1697,2029376059480614297610),(1698,9187564047073665196177),(1699,8892402629997260775591),(1700,1121528813870022824),(1701,1010260021163242775189194899466),(1702,76171514204273412018692263),(1703,1414230892267913239),(1704,6752084841762140938288),(1705,14832107608),(1706,1396214294466838550),(1707,7627107077052457967525339045756980),(1708,8892402627246401388689),(1709,68727060570159),(1710,1288079526509109295),(1711,8929061901823508865193),(1712,136905507012789),(1714,238052857880624),(1715,8965959893569615552647),(1716,70373106638865),(1717,1950129011758063633),(1718,864776896603971648),(1719,76169411027718040785748122),(1720,19646963250823611354791942),(1721,91282385811019997544579119),(1722,1071953479478657070),(1724,932341341543014539),(1725,12953067632),(1726,576496489585623057),(1727,157234122432526),(1728,7969754632302258978961),(1729,842267148361449518),(1730,14314966166514163875880),(1731,13824811023),(1732,13825851407),(1734,136905372786861),(1735,1288149352678817839),(1737,70374851321870),(1738,2064513),(1740,70376328200271),(1741,576510785988304918),(1742,9187550532425552830630),(1743,11677081615),(1744,136343804387383),(1746,9187564047073329619089),(1747,8781492448434943303822),(1748,1288142749233012783),(1749,139104933027954),(1750,9335137999663073198253),(1751,1135026962529230864),(1752,3099395317540994605066),(1753,927843781712404495),(1754,86446239810705911645421615),(1755,2031745),(1756,1116994972370542650),(1757,927843788289736751),(1758,134702188167317),(1759,1950178497902280751),(1761,576510785451433998),(1762,8486502188486216835222),(1763,106111530139760),(1764,131951059410991),(1765,1966209),(1766,133605830860978),(1767,1004418726119022740),(1768,927827291252834331),(1769,73753441118514437151785113),(1770,8966122022057494708377),(1772,16913399937),(1773,86446239810705911376633880),(1774,10552672619530864517134),(1775,76473745609607783443234985),(1778,1117005967486820430),(1780,106394622638973023098503260),(1781,1135043455740772441),(1783,138553431654493),(1785,1135020366264770638),(1786,106394770212921213654360152),(1787,86447494189286429073039407),(1790,136905574047895),(1791,1094496770007457946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568819,get4 s2568819 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568819 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e32292ca750eb9 0x14be3ff87b908a6 0x1d322b9c803036d 0x52c3d9486b88a6) (w 0x2c224acc78112af 0x26562a28d13059a 0x4f253bc119181d 0x2b0615c8041058e)) (q (w 0x120409d845b11f1 0x28c2574c11918a2 0x29dc1b481a10082 0xba4242843303a6) (w 0x1dd408c8a7f0902 0x288c2b94a778912 0x15cc08c8ab68ae7 0x69457481a50912))) (q (q (w 0xd1432e8a77051a 0x15ce28e848900e2 0x12041b480ef1581 0x4646288a7f090a) (w 0x29de4ad84890eea 0x694574895b14ad 0x12242b98a770eea 0x1c41a2865d0a3a)) (q (w 0x14765ea8bfc80e3 0x14f4205825f0b25 0xb4077894e8ae7 0x3144242848105d2) (w 0xdb40f14a778232 0x371424382e91583 0xb40f14ae98232 0x10cc0fa8a3095fb)))) (q (q (q (w 0x2c6e08c848105d2 0x2d564f38c2f17f9 0x2e963ae85730fe5 0x2ea6432864b0ead) (w 0xd3c0f982e901fe 0x2c425d6ca570342 0x28cc5d64b118462 0x114c3c44a33851a)) (q (w 0x17f23c4c7b50fe2 0x279c24f8ae917de 0x8c414683450cba 0x15e46dd4ae980e2) (w 0x6dc13f822f1202 0x8c44f38ae9054e 0x1d4a5d6c0711466 0x14bc2b9876510d6))) (q (q (w 0x2b6441a8715175a 0x279c148878915d2 0x24a40388a330462 0x89c588452f9466) (w 0x14bc49481a5069e 0x14be0388a33051a 0x2d522b9cba50fd1 0x8c449489e7058a)) (q (w 0x1c6519852f00e2 0x127c469452f8666 0x1e26038828d0fee 0x15e45c58b2d0f6d) (w 0x187c146852f14ea 0xba2435c3450cba 0xa3408c88030cd6 0x33c45c9466b80e2))))) (q (q (q (q (w 0x1a0c326830d1206 0x2c6c56084849207 0x240a494c11905d2 0x12243db85a70c0a) (w 0x160c62882911252 0xa3429782310cd6 0x1c41a2865d0c3e 0x1e1a335c86b0f12)) (q (w 0x1f7a3c4c9bf1036 0x2f946dd4903982a 0x24a61a2865d0a5e 0x14d4519c4891aa5) (w 0x187c435858314ee 0xd1432e82311206 0x24a4146852f00e2 0x74c5a240718cd6))) (q (q (w 0x26543fb452f951e 0x1bcc36f45358a5e 0x196c038466b906a 0x12244f683450cba) (w 0x2f94038831d0cd6 0x14d43fb83450cba 0xf9a297c0710a5e 0x7dc1a781310c02)) (q (w 0x2a3c5668c5705ce 0xa342978231055e 0x2f54517413180e2 0x8c413e88ff0366) (w 0xa3409887f700e2 0x21fc17441318a5e 0x2f9433584890232 0x1c4146831d0e62)))) (q (q (q (w 0x1c213ec3450cba 0xdca1f3c27d105e 0xba424281f519c6 0x15d43a3848901fe) (w 0xc7453a8b7f1716 0xd1432e827d00e2 0x15cc14683e7022a 0x4c413e88350e2a)) (q (w 0xc7c14683e7182e 0x1374614407180e2 0x102c3c64115984e 0x171442241318e9a) (w 0x31c1c8804284fb 0xf1c25c428d8182 0xf9e0fe8c4a8723 0x1d3a25cc4f918d1))) (q (q (w 0x15dc4e6452f8462 0x15ce2bb8d588a6b 0x3692201c6310805 0x153450e45758af2) (w 0x19ae31888608cb7 0x2f222b0c6230ac1 0x18745e546df8afe 0x6fe31581be8e9b)) (q (w 0x1c4a3a7ccbb1359 0x1894510482f8c66 0x21ae27e890c90c3 0x21ea43fccbb1809) (w 0x18ac4e7487b89fa 0x1406312850091ff 0x16ca481c577152d 0x6cc5a845b38c5e)))))) (q (q (q (q (q (w 0x24a60d98dde921b 0x1e5a4cac62d19d5 0x10041ef47978c4a 0x107e1ab841e935b) (w 0x2736522802716b9 0x26643c584d10fbd 0x28762e388ae939f 0x28861738bed1b89)) (q (w 0x2f6a517c53b0b49 0x170426084bd0562 0xf244cb8a78948b 0x29de511870a932f) (w 0x29e60ec857f0ab9 0x265e1e489971885 0x30da54bcd1d0f35 0x102560c1b70396))) (q (q (w 0x265c20e4ae99a52 0x265e67887f0883b 0x70a588c0710f35 0x92200cc5190032) (w 0xc4c07f81c380fe 0xc6447482e505d2 0x2c6e588831b177a 0x146a514c35d1451)) (q (w 0x6e417180ef1486 0x290e1628bfd0572 0x6dc4df832f0f15 0xcac3c54b2d8f6e) (w 0x72c3db8b2d137e 0x290c17382e501fe 0x1c1c34188590a7a 0x1fdc3f487f30e86)))) (q (q (q (w 0x206a521cb1b1622 0x5246a74b2d81fe 0x1a0c3268859137e 0xb9c59687de968b) (w 0x144446682a716d2 0x124c4364b2d8f6e 0x6840d187750eba 0x2cb41a78b450f16)) (q (w 0x1bcc038879b0f6e 0x2c6c341883510b2 0x290e3fb87f31486 0x1b941868a131615) (w 0x6cc6af4b1b8d4a 0x2d1651a8bd6965b 0x2de443581f710f5 0x12f2435c57d15a2))) (q (q (w 0x524186487b8872 0x290c6058b1096a3 0x29c6538835a9487 0x28f25aec2710dbd) (w 0x1ca44fd4a3d8912 0x1f7a522c439148a 0x34745884ba5880e 0x1dc1eb4a439486)) (q (w 0x2ebe47482e8975b 0x2e441864bb58662 0x6e447b4bbd8f62 0x2f2624282e906ba) (w 0x12243ba8bcb8232 0x2f5e3a187070926 0x248a4dac8cd1369 0x2e447b4be78372))))) (q (q (q (q (w 0x2fb61568c8a8173 0x2ad25f8c1cb17f5 0x206439587790a7a 0x20d424988131bd6) (w 0x117c57d453d883a 0x2bac158811b0b7e 0x46c46b4ab5887a 0x31403681a891af)) (q (w 0x7d40f14aeb8192 0x1f3413e87c895f7 0x3240c480c484fb 0x1f0c13e87c68313) (w 0x1f26181877484fb 0x2db229ec27d0a7a 0x2ff615785111946 0x265c3568d5b0f81))) (q (q (w 0x13542e68540980b 0xf2412b8cc90776 0xc0c4ec8bdd1076 0x1f1c3ff87eb0eee) (w 0x33d43b74bdd8f36 0x187c118858102e6 0x33d43bb4c0d9b32 0x14f260fc7c7181f)) (q (w 0x12f229eca43176e 0x2ad442bc4c110ae 0x266460284c90872 0x14f42d38a4317ba) (w 0x303460f453d8f36 0x290c29e88350d5e 0x276458e8ae08a7b 0x242435785610d8a)))) (q (q (q (w 0x20543b68cdb106a 0x122c2478deb1032 0x14f6521853d0926 0x26646798b25102d) (w 0x1fd40bd85ae902b 0x289408c8481084e 0x5ee4ea87210912 0x27642e285890c15)) (q (w 0x205a3f6c7f10fda 0x206622786c515c2 0x101420487ed108a 0x33244cc873505fe) (w 0x290c13e8835083a 0x150410f88168fdb 0x136426a85ef0c16 0x3244395873505fe))) (q (q (w 0x317c3f58835083a 0x290c13e87ff0ff6 0x133c449850084fb 0x9f63f6827c883b) (w 0x1c1c47b817b0fe1 0x6e4242835d0e86 0x14f408c848905d2 0x1f120bdc7f304fa)) (q (w 0x1e6c521827d81e2 0x98c58e88ae8fdb 0x136426a840904ce 0x266466489d90d5e) (w 0x169c3e28997106a 0x28da0bdca4302f6 0x1b406347fb82ca 0x5ee0bd87f29127))))))) (q (q (q (q (q (q (w 0x1d0c38380b90fd1 0x464244848506ba 0x5ee3f9853d02f6 0x2e7229eca430f89) (w 0x2a3a457c3170646 0xc8c19381b70396 0x28961d587d0932f 0xd2251bc36516f9)) (q (w 0x1324468423b8476 0x4bc3ee48d18f7e 0x4bc3e74ab58f6a 0x36644684b7d8f62) (w 0x67c09b48d19332 0x13fc5364b9d81ea 0x2f76247848b095e 0x1dd2602c4890901))) (q (q (w 0x1fb43f94c0d8232 0x3fc17181c28fdb 0x84440b8255175e 0xc5c19183270f8a) (w 0x233a0e1ca430422 0x26420484cb0cae 0x3664664899910da 0x2f7204cc8350de6)) (q (w 0x10ac04c8c05084e 0x21bc0ac80ff0022 0x20d438a87af025e 0x195e43286eb0c96) (w 0x12242498bcb0ed9 0x1c1c32b87c111a2 0x11430287c30e86 0x211417f88188caf)))) (q (q (q (w 0x4455a44118822 0x1ed43ee886f0132 0x266420284090822 0x266432864b1992) (w 0x206607f81191709 0x4646dc881b1755 0x35418648d181fe 0x4421588cf0c6a)) (q (w 0x1f7455a886f02b2 0x12141ae80b90f6a 0x1224245848f11a2 0x219432580450132) (w 0x1d0c38386830c9a 0x104451284c2970b 0x266420284090992 0x201a512cd991992))) (q (q (w 0x28dc3e88421151a 0x3014242843106ba 0x12245eb88130232 0x1bcc3698b85144a) (w 0x290c32b883510ca 0x1fb40bd81c30462 0x1d0c38380b88387 0x101420484108173)) (q (w 0x2e2208ccc91332 0x12245a7848506ba 0x16041fb40b98822 0x1f1405c87e88caf) (w 0x2e60e181431486 0x2aba0e1c4330b7d 0xab445781cb0236 0x2fb400548af8016))))) (q (q (q (q (w 0xd745f388f6944b 0x1efc3aa80a307ea 0x366443683f902e6 0x20d437982311992) (w 0x2f220b9c7430e0e 0x5cc24488f78236 0x5ce3a187070016 0x104424488f70015)) (q (w 0x5ce3a1870702e6 0x43c2d483031075 0x13436d866113ba 0x132c43784b3119e) (w 0x1f7455a800102b6 0x192c4cc87b50132 0x102420288650dd6 0x10ec5a640019992))) (q (q (w 0xfd41cd83650002 0x1f44051858107e6 0x33246cc83f91086 0x1f0c16880cd0462) (w 0x290460240019486 0x2c00088130232 0x5ec52188af02e6 0x1f02000c0b90fda)) (q (w 0x3ac645404d9ada 0x405c800b0133 0x20433f40018fe6 0x95412482e90173) (w 0x84464381cb102e 0x56e01d80c2821f 0x1b6a000c0010fed 0x5ee222817381ae)))) (q (q (q (w 0x1026158843f0b81 0x1bac4cc8a3d095d 0x104650d80ff10ca 0x20d437983291be9) (w 0xd5c22a8c32887f 0x43c37444558882 0x16a660a879a821f 0x43e268810f0f05)) (q (w 0x43e08784070821 0x16a2203c1ab0271 0x28ea087ca43021e 0xca4611441180ce) (w 0x2b743fc45a99332 0xca441a87351846 0xb9c55b8c728cc3 0x1d843bc8119033e))) (q (q (w 0x124c3e280cf0cc2 0x290c3cd85a90912 0x26c63840cf821e 0x23f46bc8bcc8b53) (w 0x16a4190843f0cc3 0x72c5e6443f8422 0x1d1c0408253049e 0xdca2d4c57b01fe)) (q (w 0x121422083570cc2 0x10fc24485a90902 0x84419080090002 0x312067c10f019e) (w 0x374450d410f8072 0x148c2bc80ff171e 0xca4108861f0f36 0x33c1578bfd062e)))))) (q (q (q (q (q (w 0x33e51287df0002 0x1eba21fc57907ed 0x11544a445a9825e 0x4bc4d8876a88ab) (w 0x208c07f81190b52 0xfe441a86af0e86 0x15e46d445a99992 0x192c00087b70c3e)) (q (w 0x33e067879b10ca 0x1fe2330c71b06b5 0xa1c6c7467f8d5a 0x16742d1856b036e) (w 0x19fc52e86611236 0x466485a907f2 0x1e6c432864b0a22 0x9d40db45a99486))) (q (q (w 0x468e80ce8e37 0x17ac592834a819f 0x20f41db860d0d86 0x1abc2678b1d133a) (w 0x123c24588350e6a 0x1fb613a8bf0876f 0x92a409c9eb0015 0x15ec13a88438396)) (q (w 0x33e06787de915f 0x205247bca87127d 0x210447b85ef06f6 0x205c12c82570e56) (w 0x20d4357834705fe 0x24cc62d8316902b 0x23de03080670fda 0x130c1d588150ff1)))) (q (q (q (w 0x28943cd89990992 0x29ca40ac53d019e 0x1fd43fc89b18b8a 0x10ec47b800a9477) (w 0x28ec26484c10986 0x33c00088150af6 0x16bc54387d6902b 0x236c03383170522)) (q (w 0x132426084c3084e 0x1d0c39187350c1a 0x9642f587f9106a 0x289440b834704ae) (w 0x1e6c41a86af17da 0x14f640a853d019e 0x13243fa85c50c9d 0x18426384c3084e))) (q (q (w 0xc5c14882a31742 0x1fe42bd87ed0422 0x429e88d70016 0x14f640a8489019e) (w 0x43e3b0810f0ef1 0xdd40878a1d0b5d 0x95c12d843106b6 0xc5c148881704aa)) (q (w 0x321c030806700b6 0xbfc18083030016 0x2be438984270e02 0xfe439184c10986) (w 0x21043a184c90776 0x14f43cd87c51332 0x193e5218001019e 0x16bc1488c510ee9))))) (q (q (q (q (w 0x20d435783470bd6 0x28c2380c7430e46 0x331c50c87190076 0x20f438084e90992) (w 0x130c21384570992 0x15e42498489098e 0x165408747018c3e 0x10c464385af126e)) (q (w 0x43e30f84c1084e 0x20f45fc83f90b49 0x43c26484b50c2e 0xd1c12a825b0bd6) (w 0x16c18b8291102e 0x1c8c380806100ce 0x15e441a87430d5e 0x1e6c3e28a250c3e))) (q (q (w 0x290c32784890926 0x43e000853d019e 0xfc22cac6171a55 0xebc1ad840f0aaa) (w 0x13042618af9086e 0x9d43f6800b0b2a 0x2d5c191857b036e 0x4067853d021e)) (q (w 0x464520894e821f 0x130438983030eea 0x33c3e289990992 0x253a1f8ca43021e) (w 0x10de24488d7181a 0x130460284e91031 0xfc424984368a7b 0x4f2087c0cf021e)))) (q (q (q (w 0x43a1c3c3870716 0x37fc087c0011a3a 0x138c4fd43f1819e 0x10e424088190a22) (w 0x266443284890c96 0x1324067810f17fa 0x329c53d443787e2 0x14f22cac2af12f2)) (q (w 0x21944cc864b0872 0x10dc2ca83f10992 0x468e80cf021e 0x155401e8398819f) (w 0x43e20783ec807b 0x1e0a1f8c8d11809 0xa7a21bc7cd09ba 0x15e422a429f8436))) (q (q (w 0x40a18b4f0c3e 0x57c4e7453d819e 0x12020afc0cf0a7a 0x33c29e80e501da) (w 0x33c32a815f0912 0x50c5a7894e82bf 0x57c06780991a3a 0x315c2d240998002)) (q (w 0x57e1eb835b0aaa 0x57c1fc8bb7138d 0xb9c0db80ff0232 0x2db44cb83270c26) (w 0x19402b82cd12e2 0x1c7439780ed0016 0x50c00082af1326 0x57e2888099019e)))))))) (q (q (q (q (q (q (q (w 0x376c4148afb0281 0x15a40c1817f05d2 0x178c38986190606 0x2d3c17389490f8a) (w 0x13240b885a90af2 0x50c341899910b2 0x19fc52c80010f36 0x290c067815f0fbe)) (q (w 0x1eda0b8c5110132 0x216446882e71566 0x57c06781430d06 0x57e0008d1d02e2) (w 0x3b607580ed0b81 0x3fc08c8bb7131d 0x291426484e512aa 0x2c0328165097a))) (q (q (w 0x3b40a184391326 0x33c04c851102be 0x343a067c7f70133 0x1e5a0afc579082e) (w 0x250c18641718d4e 0xb4174453d8d52 0x29c2c089228b2b 0x1c4e645a983ae)) (q (w 0x185e10883168bc7 0xfd20e1c5db0385 0x10f42e045db80c2 0x19fe1d484bc8c9f) (w 0x130a380c11b16c9 0xdca3b0c3a902d6 0x10ec49747798712 0x19fe33f89a28faf)))) (q (q (q (w 0x17f23f6c1070ee9 0x250443b481598c2 0x23461088b349033 0xa3a47bc9270f41) (w 0x8c24242298452 0x188c3fe4027804e 0x2c4c3cd428f8c42 0x12ba493c081012e)) (q (w 0x2556373892f82b2 0x260c497498f9036 0x107e20f8b769307 0x21643ae81591415) (w 0x27363ef8de90dfe 0x1e9c3f480971181 0x28660438882939f 0x1bb250ecab31925))) (q (q (w 0x2042376c4af1b7e 0x13ba408cce1020e 0x141a512c35506ae 0x22620080890ebe) (w 0x1d7e26481591439 0x22fc1204a1d92fe 0x28743ef48bf8382 0x100434e8a0a943b)) (q (w 0x21bc1ed89f88d3b 0x2754365885911c6 0xf3437e4a318d06 0x24bc453830e8dfb) (w 0x1d145bb48a782b2 0x1b6c4974745942a 0x238c08583790916 0x4bc36586ad0856))))) (q (q (q (q (w 0x1b7a51dc15913aa 0x1e8c038879b04f2 0x13242d387d91476 0x260a518c4c91462) (w 0x144439489fb084e 0x1d72518c4c91462 0x25546ae4a3b8512 0x15ec4f2879b084e)) (q (w 0x1a7451d86fd0c3a 0x56451284c90fa6 0x1d14288872909de 0x25563128a1d1462) (w 0x287600380e71a71 0x25563fc89550fbd 0x259618689650c19 0x1a0c4ea864d0f2d))) (q (q (w 0x1a743ae428f851e 0x1f7c4aa828e8f2f 0x28c621e82b4851f 0x1d7c31186270f8d) (w 0x5c433a475f92aa 0x68c0ac87969477 0x6dc5118796947b 0x17f42ec87d302b2)) (q (w 0x1d7c26489ed09e6 0x25ac1a74797851e 0x25ac2ac860092d7 0x13cc51287d3147a) (w 0x1d7c4aa84c90f2e 0x188c3f9428f851e 0x1fe43ef8955051e 0xbae175879a851f)))) (q (q (q (w 0xa3e14786251465 0x1d7e3e783ff0fc1 0x1fe23cbc1a11841 0x2c2c3c5428f851e) (w 0x25ae4ea88e312ab 0x109c24080ff0f11 0x28f6432864b12d6 0x28f2522cbab1331)) (q (w 0x28f626487df11d6 0x12045b080e70b81 0x24bc21383f114bb 0x192c4cc87310a22) (w 0x13244ea886511c6 0xfc63ef88eb060e 0x29c408c851114b9 0x1cec49784270902))) (q (q (w 0x275443288e3112e 0x13ac27684c9060e 0x28f447584eb851e 0xffc66144ed87e2) (w 0x1f3c3f287e1147b 0x13241f884ed14bb 0x1b6c06b89be87e3 0xf6c65a44ed8f0a)) (q (w 0x10ac1bc844509da 0x24bc25885070a0a 0x2194471864b112e 0x1324276c15913aa) (w 0x65a538c8eb0b4e 0x5cc49748bb9176 0x266421588e30916 0x5641ba89d516fa)))))) (q (q (q (q (q (w 0x169c26487d91492 0x29c44758307051e 0x120c07f812e82e7 0x109c5248369150f) (w 0xa3c4ea88e3125e 0x2a3626488eb14e2 0x29243088a53150d 0x24bc3f984270b76)) (q (w 0x275441e88e307fe 0x13240b98a8d0a22 0x29c4475861d051e 0x2b7a0b9c7df07e2) (w 0x234c0b943f186aa 0x18cc3e34173851e 0x19242c746118c5e 0x1b9468f458f8cd6))) (q (q (w 0x36d4315867c8c93 0x13b2335c3070fca 0x290a529c66b0b4e 0x181419682b51b8e) (w 0x16ec21e85bd0b0a 0x5cc18387310a22 0x5643764a71851e 0x44c15a46ed860e)) (q (w 0x294a543c4810b7e 0x28c44b94a538992 0x1e6c605861f13ca 0xc1c4828a4314a6) (w 0xa3c0b98a71065a 0x25cc51885ba94a7 0x28c6605861f0a22 0x16fc54380e7023d)))) (q (q (q (w 0x672543c4810056 0x25ac3e78cb3012e 0xda424280ff120a 0x10f415a85bd0a22) (w 0x28c43cd8a87084e 0x290a4b5c32d060e 0x29c4529896b120a 0x25ae0b9828f0992)) (q (w 0x29c44b5890509d5 0x167a275c9710fbe 0x120c28f852d044a 0x70c16282b501ce) (w 0x9e437e84f10e52 0x13b4335496b8c3a 0x13244b5879b1b8e 0xc1c2c286050b4e))) (q (q (w 0x2d8450e85c08cd7 0xfc4183866b0a22 0x11c6e389cc8cd7 0x1bf414487d304f2) (w 0x1324335845709e2 0xa3c30e81730c0a 0x2972144c58509d6 0x1324144890509da)) (q (w 0xa3c0b983330b4e 0x14445ae889e8513 0x9e437e84f10e52 0x371c03844ed8c3a) (w 0xa3c30284ed0f36 0x56418644ed8b0a 0x7644938cb48cd7 0x2c6c3c5492790b2))))) (q (q (q (q (w 0x56430a873b0de6 0x2ed24b5c4c9120a 0x1d62401c1191006 0x26f437f87dd124e) (w 0x2a5439d8cb319e2 0x25ac3e787e50fc2 0x18142d384c91006 0x1e6a401c9050c3a)) (q (w 0x24141a288030cba 0x13ac0b9828f09da 0xa3c0b983330512 0x2c820b9c28f11a6) (w 0x1f143c587f304ba 0x36dc51981728513 0x6a406586ec89d7 0x34743cd82e910f2))) (q (q (w 0x10f419c82b5044e 0x16ec162842708de 0x1324504851111ba 0x175424d849f060e) (w 0xf541e983cd051e 0x5cc275845d09e2 0x13b630885048673 0x5643358a13095d)) (q (w 0x1bcc37286ff0c9a 0x16ec21389548cd7 0xa243cd8c0b0a22 0xce427686f30dca) (w 0x5cc27585d50912 0x13b2144c4c9051e 0x16ec33585111412 0xf34244828908d6)))) (q (q (q (w 0x175422e84f107a6 0x1324147817309d6 0x1e2c0a78b1a8513 0x372c28243398de6) (w 0x179461c43398672 0x32ec19c466b8a22 0x175424484c90512 0xa260b984eb051e)) (q (w 0x34d42bd8db50f35 0x95427883cd060e 0x141437f88590d02 0x117426484891156) (w 0x19aa19cc7c102e6 0x1f8412e879b0dbe 0x306c17a87a50672 0x141412a86ff0d72))) (q (q (w 0x13243e088ab0d02 0x1dc414785d50912 0x5cc2758289093e 0x32ec52387e08673) (w 0x132414487cf0672 0xa3c27581730912 0x13ac24d828f1492 0x18b43e6417382e6)) (q (w 0x1dc2144c8e5100a 0x5cc3db428f8606 0x126e51f878a8673 0x1eac275c14b1585) (w 0x1f02335c77b0f22 0x1d42372c7e70c4e 0x1292376c75b0382 0x200e512845d142a))))))) (q (q (q (q (q (q (w 0x60243cc4011401 0x1d220c0c5770362 0x26cc0bb8549064a 0x1d26279841f0aee) (w 0xd2c0cd82611a85 0x216446382c304ca 0x55c37f86f50d72 0x1004043869d0a0e)) (q (w 0x1fdc3ae87a705ee 0x25fc26487c50e92 0x76454742618672 0x99413087f884cb) (w 0x98620f8a150672 0x16fa132c1db1655 0x2fec189800b087a 0x25c40db81cf1686))) (q (q (w 0x26a45ec83250642 0x98413d8265064a 0x1f7c27983390aee 0x107e24586da84c3) (w 0x6640a987f7076e 0x21941bc83fb0c96 0x25c2d38999107a 0x121421384ac876f)) (q (w 0xedc3e944ad8902 0x1324130897f0f36 0x25d2130c7f90f8a 0x200a0eec1dd023a) (w 0x117424f84ef079a 0x9863ef82610e8a 0x13bc1e683d312bd 0x1444394857b144a)))) (q (q (q (w 0xedc3e246db84c2 0x1e6c14487d30ff2 0x1bf2144c4c90db6 0xce45a084ef179e) (w 0x98428887290af6 0x14c33743b78512 0x2e3c3d389cf0cdf 0xb0c213899d095e)) (q (w 0x1abc24487f913ca 0x20d44cc88e3118e 0x25fc3e987c513aa 0x2fa43b746db8f36) (w 0x9544e787bf0f46 0x187402385a112fe 0xf3451284c90db6 0x144439484ef07a6))) (q (q (w 0x1b6e1db879b04c2 0x2b323a2c46f05cd 0xabc4c98745141a 0xedc19c86db0e8b) (w 0xa2613085110512 0x1f043f384c91101 0x2f321dbc7e50dca 0x15ec2ce86fd0aa6)) (q (w 0x18f236dc3d3079a 0x2e3c0cc810b021a 0x219432580971196 0x1e923a4c1770382) (w 0x1b6c3cc87490e8a 0x1b941db8b4109de 0xa243e787b30fba 0x5cc13085110e52))))) (q (q (q (q (w 0xc7419c417389e6 0x1dba0b9c4f302e6 0x1eda130c7a3171a 0x25c438e4289863a) (w 0x1b6e23c8974876f 0x1fca372cced03a6 0x73c6ce47458842 0x76c29c47498afe)) (q (w 0x17f20edc57f06e2 0x41c4a247998b6e 0x22ae3d487771007 0x1fe43f983ff0d95) (w 0x5ce3ef81730fa6 0x142a465c8830ed5 0x7043d4450b85ee 0x42c32147eb8fd6))) (q (q (w 0x65c362808d0126 0x52c245848f1692 0x9541a586af0ce6 0xf341e986fd141e) (w 0x29f2472c2f7076a 0x6fc283810d0216 0x19cc44b81971692 0xd1c0a586af0d6e)) (q (w 0x15dc47284f10886 0x1fdc3c582f70992 0x6fe3e988eb0f8a 0xaec2008a4b0eb1) (w 0x208c44b8d570a0e 0x1b0c35986b70e4a 0x14ec247848b0696 0x1bf42ce8a0f04aa)))) (q (q (q (w 0x13241da83cd07a6 0x249e5fd887491cb 0x1d6402383711496 0x10045d584810906) (w 0x141c28281b901fe 0x1a6444b887705ba 0xbdc2bb86af0d6e 0xd1c15482910fca)) (q (w 0x13c422b81c308ba 0x1f943e082f711ca 0x13242bb87d3037e 0xce40b986050b4e) (w 0x287c37f41bf91d6 0xbdc3f9842111cb 0x1f4c47587c50fee 0x1e9c26481bf12ab))) (q (q (w 0x257e517850a837f 0x23c06a848b0d79 0xb7c29f8505012a 0x142c44b823f10ee) (w 0x1acc35b882b0d32 0xbdc0e0834b0d5e 0x9544af8676811f 0x25c0e0808f1692)) (q (w 0x1f7c3fb878b0fd2 0x1e6c3e987a70f8a 0xfc447586610af6 0xf4c1e683b50992) (w 0x6fc2888a5909e2 0x1e9c264895502e6 0x23c1948338811f 0x5cc19c831f02e6)))))) (q (q (q (q (q (w 0x25604b83e0811f 0x1a7406f84030f89 0x14ec124808113a6 0x24243088cbd1652) (w 0x2b3c5d184ed0df2 0x2cf465e40df8fa6 0x127c0d48acf01be 0xc4c1e683d50912)) (q (w 0x25cc52c84f10bfa 0x3474605861f0a22 0x23c2ea83390992 0x117448e40df82e6) (w 0x6dc2a98cbc837f 0xf4e2a68cbc8697 0xc9c1a58c87160a 0x5cc04783390646))) (q (q (w 0x34b42dd40df81be 0xc9c0db85fd08d6 0xce406f85d50646 0x222a047c173011e) (w 0xc7c04740df88d6 0xce419481730672 0x14ac547408f82e6 0x23c30f83b70a22)) (q (w 0x14441db434b8672 0x2a4430a86e4876f 0x5cc1a583b70646 0x6da1a5c08f0672) (w 0xc8c193806b80d6 0xd2c19c8b890a22 0x1f62047c173011e 0x18746424173927e)))) (q (q (q (w 0x6dc18d82b48673 0x2254563434b858a 0x24c15043b78baa 0x100e01281e487e3) (w 0x11765cf8b3f049d 0x13b60cb881b199d 0x142e22084590bf9 0x66a295c0870335)) (q (w 0x8c2f1453f810a 0x13f40138af28bc7 0x184651483e0804f 0x1b1230ac06d0321) (w 0x159a330c48d0922 0x2fcc2fe45678996 0xd2440781988d33 0x322a35bc1490d67))) (q (q (w 0x47458642a5854a 0x15b45d646e589fa 0xfec26685068adb 0x2d620580b48df3) (w 0x190a415c91b0ab1 0x13e4380488b8202 0x22562bd8b308e03 0x66a475c16718e9)) (q (w 0x26ea11ec085047a 0x1af248dc94507fe 0x270a068c45101a2 0x15dc4d744518876) (w 0x24fe2b58b46923b 0x2556504822b1239 0xba24afc4fd1511 0x1214300838913ea))))) (q (q (q (q (w 0x5024b5c047093e 0x2fa4bac1911012 0x2461e40bf813a 0x64409a80ca92ff) (w 0x26a61ca8042826b 0x369a406c25f1019 0x320c00549af8136 0xab407283169367)) (q (w 0x26ee15682e701cb 0x14e2487c90f0cad 0xe441f749bd83b2 0x273631987c48723) (w 0x223e0ac814b111d 0x12ca4e7c2750f35 0x2ec36a49d38dce 0x9bc5b988948177))) (q (q (w 0x104405280689403 0x1d8a208c3ab138a 0x283e3aa8a09932a 0x1d8a47bc76911ed) (w 0x2fe42fc4a1384b6 0xf7c4738a0a8bf3 0x2ee05d83de942b 0x1eca454c8a9061d)) (q (w 0x132276c78909da 0xd1c0264789905e 0x13242834a1d939a 0x1d360e5874c943f) (w 0x1efa514c9090c35 0x24244384a2f962e 0x1ec2438c61b140a 0x1f6a4c1c7cf1306)))) (q (q (q (w 0x134c50846238c46 0x28c630e8bbe89a7 0x2752519c0970cf5 0x54c31a436386c6) (w 0xb3416285be948f 0x166c290824a9493 0x27c01980c89497 0x15242bb85a28193)) (q (w 0x29762be8d1494a7 0x92a538c0970331 0xd9a201c24f0806 0x214c1f983f5074a) (w 0x3be07782b686cf 0x142253ec40b0a0d 0xbbc1504a8787fe 0x7be0f7863a85df))) (q (q (w 0x18ee6898b071549 0x168a122c24507e9 0x2f7c2d24a8997be 0x57606c815c951b) (w 0x2abe154897d1b99 0x8fa39bc7370c1d 0x13c35e4ab39b92 0x2c2c4fc80d7088a)) (q (w 0x66400886eb0856 0x52450d88650c96 0x13e41e899906f2 0xfda35ec0871429) (w 0x137441e4a1580ce 0x17143a04ab58c4a 0x2b0e13b834e956f 0x1302567c97b1399))))))))) (q (q (q (q (q (q (q (q (w 0x275256ec4bd17b6 0xbdc3d74adf939a 0x5643dc4afb8f76 0x278c3414b078fc2) (w 0x2734198833e93c7 0x6c42b589009617 0x2c4e14c89dc961b 0x173a212c38d0849)) (q (w 0x1cd439b860b089e 0x64c186444f906a 0x27846888d848b9f 0x193414b85cf1436) (w 0x173e1a289cd0d06 0x4ba534c3c514d1 0x41c4104b17820e 0x153c1cc482185ea))) (q (q (w 0x153e17a89a48733 0x2c6e09e80b70275 0xf8a416c3ff1059 0x21423243e3812e) (w 0x2c86023848488cb 0x32a51cc39b1471 0x24942634b29834a 0x2dbc06249258986)) (q (w 0x202469a4b2b87ce 0x2cf623788149663 0x20407f8dd90e8d 0x2e6c157874f063e) (w 0x273405c4b3f8546 0xe4c08840b9967e 0xabc584855906ae 0x2f345cf41118546)))) (q (q (q (w 0x1132457c2a3115e 0x27345c7444d8e9e 0x237e08e88de8e9f 0x14061a488a10a01) (w 0x228646683130491 0x2d1e4e688170f89 0x321a5a7c25d0f89 0x27343a34b658362)) (q (w 0x32ec1438cd316e7 0x15a420c85a496ef 0xe540998961007e 0x2ddc3cd403f83fe) (w 0x28342fd803f04ea 0xa8c5b281b70aa6 0x237c00282e301fe 0xe5610888ae807f))) (q (q (w 0x31d220cc5771701 0x15e43e948af82c6 0x3043ae49618c3e 0x1d1c0408085045a) (w 0x46402181a9139a 0x1e6c2a9855101fe 0x144578b5b089a 0x2c242a981b7041e)) (q (w 0xa8c01f863b089a 0xb8c46f8395055e 0x27345d28a1a807f 0xe566e58070841f) (w 0xc7c226cdd900e1 0x2d964e688648c77 0x1efa5bbc9cd1b31 0x18042448b77102e))))) (q (q (q (q (w 0x1fcc11381b703f6 0xa8c45089cd007e 0x237c108824904aa 0x2cfc5b94b7785c6) (w 0x2dde07f8b770102 0x1e6a5bec4590881 0x7ec0884b7796ee 0x2c2405c88f50492)) (q (w 0xfc17182a3055e 0x280a5c0c8df0422 0x11f429c4b8588de 0x192c5b24b8d8c3a) (w 0x22bc5c284f29737 0x187c2c1854d190e 0x17ec55083c708e6 0x3172279c94b0bfa))) (q (q (w 0x2a844f685fd190e 0x187c3b084c10b06 0x2bc4285476189f2 0x8b403f80688a17) (w 0xeb42c189ed036e 0x1d846ec861f01fe 0x8c418a831309e6 0xa8c46f803f16ee)) (q (w 0x17f46408359055e 0x321c4f6858280ff 0x8c401f861f00fe 0xc7c107407f96ee) (w 0x6c431d8342875b 0xb8c2898b8d0222 0x13cc3b0807f075a 0xc4c18a82a30462)))) (q (q (q (w 0xabc07f88df16ee 0x366c3f0407f807e 0x97434043ad8f1a 0x122407f83ad0f8a) (w 0x1d843748dd900fe 0x8c418a831309e6 0xabc46f803f16ee 0xfc5bb863b0546)) (q (w 0x1c7c4e6891a8a27 0x144c18f89cd075a 0x1d8407f807f0912 0x8c418a831309e6) (w 0xa8c46f803f16ee 0x3c43df407f855e 0x2e3c3ea43ad99b2 0x1f3c26783ac8a27))) (q (q (w 0x2734289874f0fb6 0x1d8403f831d0652 0xc5427980ff0546 0xfc5bb82310626) (w 0xf8a03fc2af11be 0x14021d6c94511ce 0x1f6c3df87cf04ba 0x376458844f38faa)) (q (w 0xb8c59f88a1007e 0x1782280c31f0546 0xfba289c00502d6 0xe9c23a806907a2) (w 0x144c10743d19542 0x3fc1e885fd1296 0xc4c18a84fd0652 0xab446f807f0a02)))))) (q (q (q (q (q (w 0x2045b9420f855e 0x83e28080ff041e 0x236c5018b3d0985 0x141a1e8c00502d6) (w 0x46457583f91846 0x2ea44e68b65112e 0x7ec2ab81fd07a2 0x237c07f82ad0222)) (q (w 0x1e6c1518b09139a 0x2e0403f82af0a02 0x2f9405c803f041e 0xfe03f84fd00fe) (w 0x1fe002806f0519 0x353205cc03f05d1 0x6dc64a80b9191e 0x44601f82a3055e))) (q (q (w 0x18740db82711085 0xc6c1898b110546 0xc7c088831f067e 0xc6447441118636) (w 0x23540fb8c9e841f 0x444172831b05ce 0xc7c19f8b10851b 0xb9418d828d041e)) (q (w 0x326404741118222 0x17ca146c61d192e 0x9c43a642a38c56 0xcc419683d1836e) (w 0x36e469b8a948a03 0x144e3158cc90d06 0x1f622f0c4f90fc9 0x1d8c0ac869d09fa)))) (q (q (q (w 0x17842678c210346 0x201419f81110f76 0xcfc02745f38a02 0x1eec3c88805099e) (w 0x14042f085f30222 0x17ce1628c508bc3 0xd3c0d1804f0ecd 0x379434e874b04ee)) (q (w 0x266424984fd02b2 0x17cc28085e1067e 0x1ba22f9c79b07a2 0xf4425385f30656) (w 0x4443db879b0a02 0x18ee08887b68be7 0x32aa340c61d1265 0x1a04280833f0102))) (q (q (w 0x14063cd85f30c76 0x17ce1fc85a11745 0x141c3ed83ff0ffd 0x365433e463b8c1a) (w 0x35fc3c946818662 0x2046bf471f8f7a 0x1eca3a6c61d1266 0x2043a68b4909f2)) (q (w 0x32d23a6c61d1266 0x2043a6878109f2 0x444197861d1266 0x2a544d846818d02) (w 0x140419f87e70fc6 0x37bc52485fd0bc2 0x13e423c84730232 0x8c4196832b059a))))) (q (q (q (q (w 0x30d449145019856 0x140434083d08bc3 0x7dc4d5844c87a3 0xf443cd861d05d2) (w 0x11cc506844c8a03 0x11360db83d10f36 0x7cc2808c1d0ae1 0x6dc30e844d05d2)) (q (w 0xe561ca879a889b 0x11362268cbb07a2 0x2d546a285d71899 0x18741978d8d034e) (w 0x1c456781b1008e 0x113408883d10f36 0x69c1988dd8834f 0x11341e8879b00e2))) (q (q (w 0x1e6c6db8070834f 0x1c20d3c1a707a2 0x16141e8879b1af6 0x69c1968dd8889b) (w 0x2d3c2c94501889a 0x320c6234681939a 0x187a3a6c57f1186 0x1d3e3e9858107a2)) (q (w 0x1d861fb83c507e9 0x2c423f1ca290b25 0x1d3e3f9862f0e9e 0x2d52311c6230fa9) (w 0xb92421c57d1832 0xa9c55e8d6117a2 0x1f4c5bf874e9143 0x286c51688388e9f)))) (q (q (q (w 0xf442808b10915f 0x149c4fa474f8e9e 0x2e605c82e49187 0x39246ac0251acd) (w 0x25b44c948db8446 0x2407280e911b6 0x31dc32a40e58a46 0x65c33a84d30f9e)) (q (w 0x50c4e687850fb6 0xc9c15783251ade 0x279a269c74f036a 0x3fc26985810afa) (w 0x78a269c2af0362 0xb343488973187e 0x2e2400046558366 0x27340b183430a22))) (q (q (w 0x19544b084d30e9e 0x2c29182af0c3e 0x2a3a46dc61f01ca 0x1d5211dc23b0372) (w 0x214c297823b047a 0x3fc4e6847b07de 0x1e6c2c189930e5e 0x17c03382110a22)) (q (w 0x236c4bc82010016 0x258429180e50e9e 0x195403582af0c3e 0x187c29184d3055e) (w 0x155c4f3406b98ee 0xdb41d2865681cb 0x15ec2d1423b814e 0x134e2648744847b))))))) (q (q (q (q (q (q (w 0x96c3f98a8d0eb9 0x10c45a6455784ba 0x154c11e458386ae 0xffc5368420847b) (w 0x19560eb879a8aa7 0x2732087c579021d 0x13ec0af45018a02 0x1d1627c88d682bf)) (q (w 0x16ea43dc4f910f5 0x13e43eb48d78baa 0x236e2c08b328faf 0x1c0246fc4e515f1) (w 0x18c466f4701800e 0x9962bf82648c63 0x1972473c62f14f9 0x13ec11d465d8a02))) (q (q (w 0x23a63178a868477 0x26248dc57f1671 0x189420e40998c56 0x19fe479867e883b) (w 0x1fa208c5810821 0x1894539407f8362 0x11762bd845c91e7 0x1642487c581121d)) (q (w 0x15dc52545918c66 0x3962a580e49297 0xf22a5c62513ad 0x15ec624403d86ae) (w 0x163e1a2858e92c3 0x155a4b6c4011985 0x27344cc455784aa 0x18ce319888092e7)))) (q (q (q (w 0x1c4a279c62309e5 0x27341a446238c5a 0x19cc357862d868a 0x17a404c48818336) (w 0x104627d84108133 0x21fa2c1c4f90b05 0x188455b487f8362 0x189e31387368c43)) (q (w 0x366239bc90518c5 0x106c01e49798c5e 0x25ae08c896a807b 0x1ace042825b0d65) (w 0x34524d5c49f0971 0x2b8467e49b18b02 0x24f6040893c93af 0x50230bc16b0c2d))) (q (q (w 0x15346434a298356 0x239647288e8945b 0x22c2525c2551a35 0x160464c4a739012) (w 0x2a1e410877494fb 0x290a516ca2d1979 0x2c42546c5010c56 0x1fdc5468a4307a2)) (q (w 0x2a3665c87b69487 0x1e6a4abccb312ad 0x24a45214a958396 0x230e1c488c2956f) (w 0x2b4a2f2c5e505d1 0x14442f24acf88ea 0x6dc55b8b2d0396 0x2c122f2ca430662))))) (q (q (q (q (w 0xe5255bc74f07b2 0x1796196831f0bca 0x2dc405c85e116bd 0x290c0ec857f191a) (w 0xb2429486988bc3 0x17842f2851d165a 0x290c05c82e5072a 0x30d44668b988593)) (q (w 0x178416488a10172 0x39c0058a43072a 0x204a164c2e505d2 0x178428882c903ae) (w 0xb345ea4529872a 0x17845e985e50a52 0xb261ca82c91486 0x1d1c07f882b1881))) (q (q (w 0x372c521851d0366 0x139c56d45298bca 0x19fc466811906b6 0x10e45778949180e) (w 0x290c3a783d91142 0x14a428882c9000a 0x21c6e580710f36 0x2fbc61c44e78e9e)) (q (w 0x1d3c1ec82e71292 0x14a616480051486 0x19cc3798c2311cd 0x139c29480ff0336) (w 0x17946e580710f36 0x1d743f9874f010e 0xb346fe894e89cf 0x139c0d383d11142)))) (q (q (q (w 0xb2400480051486 0x83e18d820e834f 0x290c0d380b9072a 0x83c0888ab6834f) (w 0x23c2088ca430172 0x314404884f10f6 0x1bc59586011352 0x26d40db85d7048e)) (q (w 0x2f4c0e582cd0a3a 0x26c08880050bca 0xd3c0d281a30592 0x1be0d38a4304ee) (w 0x1a44124820d0681 0x26c1a781a300de 0x69c16485e504ee 0x1be6e58b110222))) (q (q (w 0x23345318acf0d31 0x1b7c2bf8b5d04d6 0x290c17282e9072a 0x764588411180de) (w 0x1be6e5806f0222 0x290c03785851935 0x44431280708223 0x1e6c2268d1c80e3)) (q (w 0x20c2037c06f00e2 0x1c618686a90c96 0x3fc0388d7d0ea5 0x50c34381e305d2) (w 0x273427c81ad0322 0x197402389e70522 0x1bf4038c79b00de 0x3ec5ef835b081e)))))) (q (q (q (q (q (w 0x8b42eb861f008e 0xcf411782270b42 0x279c0da8b550562 0x4460378d8d0362) (w 0x68e288846b0b75 0x1fe43ae8c010fbd 0x2d540d1861e834f 0x17f46c681b1036a)) (q (w 0x120a088c5510222 0x1ba4285873d0912 0x1bc156803f139a 0x2bf41928acd09f2) (w 0x187c0d88d8d0172 0x89c2d083f90222 0x36340d889e7045e 0x3140cf83e68223))) (q (q (w 0x18404480050eba 0xf5c611839b0766 0x1f4c0bf818b15ce 0x46437882e88113) (w 0x1f7a065c9c10196 0x1acc6a8814315ce 0x224065875d04b6 0x27343e287b706b6)) (q (w 0x1e6c117822d044e 0x1bc0d88acd067a 0x15e42a88d8d15de 0x226088859712fa) (w 0x32e42081151331 0x31406584890909 0x1bc40f18afd186a 0x2d5405c803f064a)))) (q (q (q (w 0x18742bc85970112 0x6d403789cd0222 0x6c44f3822d044e 0x69c3e240899b1a) (w 0xfe44048bdf097a 0x117c2d2806f109e 0x89c2cf861d0c02 0x17ec2db879b045e)) (q (w 0x6d40448b0913ce 0x23a044c1b11b1a 0x154459887191086 0x2d544698cbd13e6) (w 0x6c40da8089064e 0x2261178d8d044e 0x167c2fb8d8d0345 0x8bc113857b1a3a))) (q (q (w 0x2f7c05440cb8112 0x120c17185c08223 0x45423c8bf4822b 0x21f428885fd1a3a) (w 0x363406585fd0bae 0x16841118b9f03ae 0x89c11780890af6 0xabc4dd89b28197)) (q (w 0x2e7c0eb857b0196 0x22604482270446 0x231c3fc8c2312c9 0x5640cc86750d4e) (w 0x32e5c589cd0fbe 0x1fca08ac5811a0d 0x32d433986af0c62 0x285c29e417f8f6e))))) (q (q (q (q (w 0x1edc6598cb50c96 0x2e6c65a41a389f2 0x69e03784f90f6e 0x157c5ec828f0fc9) (w 0x183c12a8a110a22 0xd241a3829112ca 0x231c357830d0ff2 0x32d433a86730d4e)) (q (w 0xd144e687b71966 0xa4c572860c841f 0xfec249848d08a6 0x1f3c3b887870f4a) (w 0x14140b883790c4a 0x1bcc3fc86250a0e 0x1bc33a8673118e 0x1ba42d387c5196a))) (q (q (w 0x83c147c7b7048f 0x70c1ad420f8dd2 0x8945fd856910ea 0x167c0c0836906e2) (w 0x152413a88ed039e 0x1b9c0cc42258c3a 0x5c43584293895e 0x28ec43742ad940e)) (q (w 0x120c010813c8563 0x13c3c94021822e 0x18cc164c7e70f7a 0x69a19ecad90f8a) (w 0x1eea1cac79b012e 0xa3a1d9c76b0606 0xa3e1a284f909fa 0x167c1e8cba31079)))) (q (q (q (w 0x1f7c43087f8889b 0x13e421985bb0b86 0x18cc3b6445394b2 0xa8a273c77d0ef6) (w 0x22643e242a38926 0x1ba418d87f709ce 0x2dd40e781b71766 0x18744fd84770a72)) (q (w 0x139e157845309f2 0x73c48d81fb124d 0x15246a385328a3b 0x18741938569036e) (w 0x239418f87c48a53 0x1f4c3d382fb0926 0x165e3ba87f70fe6 0x16dc1b48af70905))) (q (q (w 0xa3430e896706b6 0x179617d883a8bc3 0x1dd43fb84930f4e 0x13f448285968d23) (w 0x14a41ad46b1855e 0x139c22986b10e22 0x16ec2fb848289cf 0x14a423587988a53)) (q (w 0xabc08f861d0a62 0x2d3c2d945f78566 0x1e6c3f986e909e6 0x151429383390636) (w 0x235c30085c30a76 0x17dc23884770b76 0x196c0db88751766 0xce627c84fd09ce)))))))) (q (q (q (q (q (q (w 0x28a2203c041080d 0x2ecc4d78dbd0082 0x6dc023831b0c3a 0x294415985bb0016) (w 0xce432d849f0c3a 0x26bc47c840689cf 0x11e443a831b1766 0x294424f81b709ce)) (q (w 0x11c229861d0cb6 0xc9c4fd44078672 0xc6c47c81ab1b9e 0x114c30e8bb3135e) (w 0xce443a81b7008e 0xce4023851d080e 0xd2c3e243398c3a 0x19dc32382d905ea))) (q (q (w 0xb660838291128a 0x192c27583250f09 0xb643e78d550d3e 0xabc27c84fd020e) (w 0x187429c81b90566 0x6dc3ba82af0f4e 0x18741b8853903aa 0xce40ed80470f36)) (q (w 0xb666d3879a83ab 0x308c3f98649095d 0x1f4c39681430fbe 0x11dc29888dd0a8a) (w 0x13e42e084270c3a 0x6dc19385e709fa 0x11dc298853903ee 0x18740ea85c10b7a)))) (q (q (q (w 0xe041eb41d588a6 0x15c515826d0456 0x2f8c0ba8b75041a 0x226c3ac422b8d0e) (w 0x1f4a19cc7550eca 0x308c43c434b8d7a 0x1f3c44d87be880f 0xce41a589d1080e)) (q (w 0x93c12a826d1746 0x37641cd8061136a 0x1f3c0ac87b08697 0x2c1c6118636880f) (w 0x1fca273cba313a2 0x66433c89091392 0xf5c2af84e70fa6 0x1a4040809b0702))) (q (q (w 0x1403b8b750696 0x14c40fb81b70a76 0x308c14940778a72 0x23743e980970fbe) (w 0xd2e0ac87b68527 0xa4e14984e78fbe 0x76c4dc80770015 0xb9c11588dd0b86)) (q (w 0x29441ad84790b7a 0x7dc0db854508a6 0x10f423b85390a62 0x13e414681d50b82) (w 0x1e6a03bc61d09fa 0x170421380770526 0x1de27e84f903aa 0x1fcc49785671391))))) (q (q (q (q (w 0x132c68541db8fbe 0x1f644c185f1099a 0x238c0ed87cf0f46 0x1c543a1882313aa) (w 0x151c48287b7106a 0x28720edc53b06ea 0x6ac2838dcf11ee 0x225c35c83f917be)) (q (w 0x2194341893f0662 0x212419b8b0b01fa 0x6dc302821903b6 0x187429c853103ee) (w 0x13f427c842708ee 0x1dc5b6847905ce 0x17042de843d0b86 0x1ec203bc1d508a6))) (q (q (w 0x1d4a0edc7cf055a 0x1fcc2d08bdf0196 0x25c45c825d04b6 0x1dbc26788988197) (w 0x1fe406587cf0fb2 0x6e42808227045e 0x114c32e846b0bfa 0x2fbc3cd81d3036e)) (q (w 0x1bc29c81d9008e 0x1dc23b843d056a 0x187427e84f903aa 0x14e40e981b71342) (w 0x10f423b8bef056a 0x1dc0ea828d0c3a 0x1dbc26888988197 0x19743e787d90f0a)))) (q (q (q (w 0x13f4023879b072a 0x89c45a821989f2 0x18742ea83370446 0x14e423e82e88457) (w 0x1802149c61d04b7 0x14c215ac4710a4e 0xb8c15a851d8a52 0x96a149c61d0526)) (q (w 0x179c11581b703a6 0x754229861d0526 0x8ae06585bb00ee 0x4f412dc9050d21) (w 0x170c0db854903fa 0x2a32149c5330baa 0x2f7c125879b1716 0x157449f8223044e))) (q (q (w 0xa4414981b1066e 0x187429c84710baa 0x38422984f909fa 0x7541158b6101ce) (w 0xa4e06585bb00ee 0x77c49f81111265 0x15246a34111836e 0x1c441ad85690222)) (q (w 0x73c023825a8223 0xd1c4078cb484b7 0x1f143db8b1b0ed2 0xcc449980810152) (w 0xd5419b884908e2 0x96c0db81df0bc2 0x17541498111120a 0x114c27c84fd0c3a)))))) (q (q (q (q (q (w 0x2400385bb0b86 0x8ac5b080e701c2 0x44603b81d50196 0xa3a12dc61d0a39) (w 0x1874499832f0102 0x32cc48a87c48527 0x92a28ecdd90f6e 0x2a413685278446)) (q (w 0x14a627e861d1246 0xbd40bf80970edd 0xa3a0bfc51d0f8a 0x13f43d3817f1b0e) (w 0x1a04455417f89f2 0x1b5436788590e2a 0xfe4279809707c2 0xcbc0d682270312))) (q (q (w 0x10c0bf807b0322 0x14a4023879b015e 0x151414684f909fa 0xd7415a85330a76) (w 0x29440db835b04b6 0x39c08889fb0cb6 0x1c00480ed01c2 0x16ec2e1822b16c2)) (q (w 0x75403b82910196 0x1dda03bc4530c3a 0x1ea43f087b9162e 0x36f432780fc815f) (w 0x1f8415887b88197 0x25640cc41118ffe 0xacc2e0417f996a 0x7cc1744189887a)))) (q (q (q (w 0x8ae037833a83ab 0x8ac4c984790a45 0x1b6c4c9422b8362 0x2e2c65281a284b7) (w 0x1bc14684fd035a 0xad602e81748347 0x1ec0d6817500f9 0x442039c07900e6)) (q (w 0x1974040888104ba 0x1e6c0388b5f15d6 0x88c2ac824b071e 0x18740398089044e) (w 0x13e403b828d09fa 0x3ec07f825b00de 0xf9c11581b713d6 0x27ec23985c10c02))) (q (q (w 0x47408c845308f2 0x834129407185d2 0x69c04080739246 0x19d43538bbd072a) (w 0x6dc148807109da 0xba407f84790b82 0x13e427e861d04b6 0x11e42e040718456)) (q (w 0x1c4173807b85c6 0x1f14659888480fb 0x30ec12787b704aa 0x6dc6c4806f03ae) (w 0x69c040807d0522 0x27ac28084fd0c3a 0x1f627c80710456 0x308c0db826d07a1))))) (q (q (q (q (w 0x187412781b7112a 0x1f7c15887b68113 0x2040d3c7f902eb 0x16f44db808904b7) (w 0x8ac28084f909fa 0x226038804703ae 0x22242db87790905 0x2242f38c51093e)) (q (w 0x114c27e804703ae 0x226038807b00ee 0xad665282b51265 0xad40d68bc71265) (w 0x22e20d6c06f03ae 0x4466c3811104ba 0x1434381a31a8a 0x6b43cd81e30cba))) (q (q (w 0x13e427e861d036e 0x8ac2808077051a 0x3ec03e80710372 0x68e4f584530112) (w 0x89c11789010221 0x18740d6879b0cba 0x68c0db81b90a02 0x13f403e808901f6)) (q (w 0x13e403b8453051a 0x148c038822b13d6 0x2802038c07100f6 0x308c41e407d8c3a) (w 0x3ee5fb851a8113 0x7840f280251265 0x6c403880770c3a 0x1e6c30e80728223)))) (q (q (q (w 0x68e0408b8b00e7 0x18ea044c4f90111 0x19d433988c70de6 0x2046c38072835b) (w 0x273437481ad02fe 0x25841fc808880e7 0x68c107804704de 0x18744e680731a8a)) (q (w 0x170c08884f909fa 0x114c0388d170bce 0x83c293804680e7 0x18746a2827f0346) (w 0x11c13585268347 0x2c5c3b741e18c3a 0x25c3d387cf03c7 0x1edc0408a310f36))) (w 0x68c6ec81e1051e 0x44427c84fd00e6 0x114c0388d170bce 0x73865e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,74962256289212361784475776),(1,220453289410566),(12,7261360160768925166130698052501575),(16,972892978501812359),(19,1040450275071090826),(21,122060287918215),(24,1188999232510689289),(30,72845750544066088493457553),(31,1121499123834839191),(35,14966702233),(38,981890282352779328),(39,576511335945691165),(53,1094496767792570446),(55,1581239),(56,9298253512118845759668),(57,623995230382305977420498763949),(59,1094501718212468916),(61,8966135555946456604823),(62,8892375601248845799566),(63,53199119357152700186869899),(68,138553431425104),(71,133605495619790),(74,1504246261309030447),(76,1035949972367917177),(80,1071971074416189575),(85,113261375783055),(86,132505044336841),(87,72543592795063484297511024),(90,10035537709245308977160),(92,136901748514982),(93,360331405865205774),(95,62871780292669494613074056),(100,62870636662092568835793031),(101,74055672586945935891988629),(103,9150621010532305518720),(104,28110329535413350150782982),(110,65289816489413132611166344),(111,9335174031209878200498),(114,9187527997933735002286),(118,133605830647955),(119,1089987120515678387),(120,7583834159),(125,7261399775152598243165185885126680),(135,8892330559207405863110),(136,76171292771277584261816487),(138,932341891634380939),(145,130869503854043088608698382),(151,70374851567638),(152,1080949682140225564),(154,36558171682005433899783182154179158156),(173,62871558931738411075223692),(174,85232590958001442349342730),(175,1085487920612253835),(176,707150362641645626),(184,1878134643665625147),(185,9298276038911934242894),(186,1094494568701730830),(189,4206258514807447158807),(190,576523978181894170),(191,1288149352678916110),(192,1135039612752101545),(196,133605830910099),(199,14832279698),(206,70370489188366),(211,1135040711391395854),(214,86749725797339961756647516),(215,1000367381845531651190460612648),(221,2176963526717933445159),(222,31131758528153741401669642),(223,16711917781),(225,139104530112690),(232,133056410804390),(234,100617193595030),(237,601704753150760107514733797424),(238,1094501715594895495),(240,1004408831386894489),(241,62265288096862595518521399),(244,8120705079),(245,127008090243279),(247,33853797224871843798065196),(248,7627077366491404415415201427030088),(257,856689267197407851383156326406),(259,1918668573440794230794),(268,9150589465543704952988),(270,5760432135305891093627553429299226),(274,8966203114341598093481),(276,8855301943827094438029),(283,130845172359183),(285,986402131606364295),(286,9187564030578574876841),(290,589326561757607511421084901543),(291,5111768924873371571849075704160270),(301,1135040711391395983),(304,7600878297071990980622),(306,1040428282691068039),(318,12885827631),(320,1085498365972947089),(324,12953296954),(325,4868293345967713892560297736126604),(326,16309280989),(329,623995230271490401140391387288),(331,17833685210871661313736710),(335,282266651374322594358569009170),(336,34456525915544701768908806),(337,544999332760715289),(338,12282405011),(341,1099011913835520147),(342,8965680619808405020720),(344,1094443435035156494),(352,15975704552955713871886),(353,14020966716625669070901),(356,76170370253893076559822940),(364,8781492447333552603182),(373,100617260425262),(375,2312338313090069833496874815930374),(376,1842038771873669164),(386,36269877760486248263516184),(412,76170370280908074032431120),(414,5111781304273248051927952967565362),(415,16913465473),(421,12482994203),(425,216059672625224),(433,576524531696025650),(435,589329282357264529294382735502),(439,8781690634858376126599),(448,131955422773392),(450,8781636581217151434894),(451,905332936777318548),(456,8154397743114857177230),(460,69823436013043914066174088),(462,27506161805062804009533446),(464,3099404326940615180298),(470,355825057190502422),(473,9150422813657874776121),(475,76473745663681218024767700),(479,532528),(481,1826906),(484,576527279736946744),(487,9298244511517264707756),(488,1080977169931305052),(489,1139547611231740073),(497,1504245711217672239),(500,8080606234080112173199),(503,936862535504150670),(504,282274207382060619373490593802),(513,71939572589096243238879400),(515,981897980947316763),(516,1094498968963309715),(519,132505379938511),(520,8080610766818475344011),(521,127007485771918),(524,1121528813870399654),(526,68727262109784),(527,36574212301857339982020626),(528,193521630543951),(529,589329281028905280860004360358),(530,1080983221607956624),(532,16106790991),(533,70374851715098),(539,1135012669683376192),(543,8892330556458291216526),(550,589330793883415362464449036380),(551,112434824153659314663161908),(552,1040451924338589843),(553,133605831205077),(554,599232500440088160934294601862),(558,72846377850447738093035690),(560,54407565543407564495143048),(562,216198623187353617),(563,16107814993),(564,73752592536779443454320793),(589,1558331241366511698),(598,549710664971405635342310129678),(603,133055739748507),(604,133605361385607),(610,990912328102002771),(617,193530154426447),(623,37480131907821365445066780),(624,1139544312226996437),(627,14631256091),(629,1288079524898250777),(630,1288149352678916118),(633,623994323392716799521145339951),(634,71939277553793147855814795),(640,14966775937),(645,1121529362753675410),(649,74961628901716984987254798),(657,133603213631638),(658,132504104411152),(659,1071953480082890918),(661,157235464552465),(663,1080969473349263407),(666,1085494518957400233),(670,1927641255895326746),(671,157233317068817),(672,36573880323514957748928556),(677,8389328925),(679,292764215704494094),(681,7464798281412636652808847963578440),(683,8707908154457053339695),(688,1657393389933232205),(690,4132561606655254822952),(694,72845898136035275971076235),(697,1085494517279621265),(698,1121528812259319953),(705,139102919499930),(711,62263849160759999579226159),(712,508966136822898735),(714,109413689114759),(715,626472622134583525828163993728),(724,7637789816663504404615),(725,921139219441970303187357958226),(726,222654258888719),(728,9335174029560409325768),(743,160950038792278780000107315206),(745,9335174027361318961352),(749,71939277558301698507194507),(753,1089993170245247111),(754,4722911482202137485337),(761,8781713141859316006993),(764,75264635318068610969780430),(769,136904768684149),(776,100953497265011768407810062),(778,66496823744058005491163275),(779,986391134678147211),(781,3473536),(784,563016481593196636),(785,8120705080),(787,68726725247041),(788,13872496542763753201720),(790,21475369008),(792,175929444278319),(793,68727597662273),(794,213856219643910),(796,216055242899462),(798,27202970889757340920266758),(799,213308745809960),(800,222652312666118),(801,224851335921670),(802,224853617901608),(803,3449143),(805,3514655),(806,3547451),(809,119857237680263),(810,100616522227758),(811,8191286724913870004366),(812,3481873),(814,122607827943471),(816,224306345377817),(817,1992356458997280227334),(819,3449113),(820,3514649),(821,86447346507247450219020379),(822,3350811),(823,185710652966751841188820770839),(824,3514653),(825,3383583),(829,8590147598),(830,2351232),(831,999920078253867147),(832,13577668391508072071215),(833,3539072),(834,3187043),(837,3186987),(838,2140020494574620327942),(839,8191327262808678695062),(841,3547439),(842,3186995),(843,9298276030114096889970),(844,1121515066753458342),(846,576511335140114449),(848,3547447),(849,14899863727),(850,3383611),(851,3416379),(853,1693419988129865753),(854,8389353560),(858,224306613780509),(859,4722659249284238778382),(860,3547457),(861,218258695880776),(863,3318091),(864,3318099),(865,222656742391880),(866,224306009833544),(867,11437499272096421175334),(868,133605361385670),(869,8389353552),(872,3481935),(873,3514703),(879,127005875372207),(881,4427619444241717592088),(882,118761148833927),(884,138553096110173),(885,3514715),(886,8486322008206566809616),(887,100957481194278136622710854),(891,2892057),(892,1585337443686146125),(893,25390246441301327309316143),(894,1085498366912733360),(896,1035948324644380819),(899,3449191),(900,3481959),(901,106114416181405),(904,132506655146185),(905,8590467128),(907,13651153631026661179442),(908,139103053766856),(909,1085466478122492076),(910,1099011914909311159),(911,10552672619533012271118),(912,3416435),(913,3449203),(916,133605831188693),(918,102816283992218),(919,133605831123122),(920,16175128798),(921,71939277603338244805198022),(923,13873068568094002020408),(924,9298244511517264969931),(925,106394622792125097779920988),(927,4722780858021130616846),(928,576529479565672540),(929,3440768),(930,120411020255379),(931,8590114830),(932,1121523314097250473),(934,4685776416824698670783515229126811),(939,157239826833430),(943,1080983771161509969),(944,8781650092016235233422),(956,1049465170840576134),(964,981890282352779320),(967,9150666037730405777500),(970,819750799357165583),(971,106114617417881),(974,1080959577744744497),(996,83571004416057),(1003,120960977428627),(1009,576522881690370096),(1013,8855473083357954695207),(1014,10200997911),(1021,8191340768109532520587),(1024,67103500542408132071235723),(1025,1288072927828631577),(1027,1504264403250921542),(1029,8781650092016033931406),(1030,1360149213027319825),(1031,2629919),(1032,576496490122526745),(1034,623997044361407791259945992392),(1035,8590467120),(1036,93700237067378960164601903),(1037,157236270161942),(1038,10552654622728702066710),(1039,8191286726563405881489),(1040,4722659247085215490062),(1041,3449209),(1042,3088705),(1043,1117012018828288152),(1044,14564294809),(1046,4464621029225755246617),(1047,532536),(1049,10552519497144875737110),(1050,3383424),(1051,3088695),(1052,70372704010266),(1053,576527280542253112),(1054,8590688336),(1055,2891904),(1056,8590655568),(1058,544999334170386520),(1059,1117024664621293736),(1061,1071975472530317447),(1062,111610229284998),(1064,71939277598836844201033870),(1065,116562259992721),(1066,954876934080757899),(1067,8191345281055679725702),(1068,3547423),(1069,11142297321521979711530),(1070,100617059221639),(1071,100617059246215),(1073,1080983767806247005),(1074,3506304),(1075,102816619585650),(1076,100615717068947),(1077,9150675063626660593871),(1078,193521630511121),(1079,157236270161934),(1080,38690090848689662831632432),(1081,15200662114419358572592),(1082,1094477525801844870),(1083,11437526296992653131814),(1085,133605428519114),(1087,1121528814339891369),(1089,157233853964302),(1091,8929066404873044705419),(1092,16712007833),(1093,1841985993033465862),(1094,12214804545),(1095,864759304283488283),(1096,842269349062525062),(1097,62870636594536924620898443),(1098,1085463729074946190),(1099,3514721),(1102,132504104542368),(1103,16980123816),(1105,102814874558598),(1106,10552672637127211581454),(1107,414381199000559658),(1108,157783878352922),(1110,9298028310144358809756),(1111,100613904359450),(1112,127007553347786),(1113,1139531116141191322),(1115,3481903),(1117,252231818252861462),(1118,2547999),(1119,4722830383870988599310),(1120,4722830383871055749134),(1121,131957033328807),(1122,9335052420824927125704),(1123,3416445),(1124,16712106137),(1125,10552375363259330912270),(1127,213310893555784),(1128,569514986882342018429739950214),(1129,139104933011672),(1130,1094477526070321287),(1131,1139547611231699154),(1132,8191340772507981660298),(1133,8191286724913870004363),(1134,1139547611231699122),(1135,9335169527061702992077),(1136,8781690611216795689102),(1137,3416411),(1140,193521630511183),(1141,8080516178031825715357),(1143,981886983817895994),(1145,68727262117976),(1146,1040432130981970062),(1147,1116998272919207993),(1148,116560246309013),(1149,8781492448984833335435),(1150,932347939015483531),(1151,193522167308361),(1152,74962293218737005958398120),(1153,75264524642109965081100456),(1154,16644964481),(1155,1085498366644265136),(1157,131955691233424),(1158,9335174016363987919017),(1159,67103426701382042822754442),(1160,563013731270271032),(1161,120410684883144),(1163,842270998531358858),(1164,102266796662930),(1166,1121528813870252208),(1167,105561236906039),(1168,136352327213111),(1170,76170517976490847184847002),(1172,9335174024610325127337),(1173,121510196502728),(1174,1117027414004408500),(1175,1558296054712647739),(1176,113812809334922),(1177,130853629173902),(1178,932341341543014542),(1179,9335169527061367455956),(1180,1414193508872806426),(1181,1071953479747092526),(1182,8781438401940410212367),(1183,1139543212849496237),(1184,126447528566823),(1185,12282150963),(1186,157235464757270),(1187,1076474122610204806),(1188,8486502188486216564870),(1189,72846377854976078946623658),(1190,133605361270938),(1191,599232499111764944048062873734),(1192,127007486197902),(1193,122059884912775),(1194,1121528813870252205),(1195,981886983817371675),(1196,981886983817609243),(1197,1089998115900416169),(1198,8855301946026721869968),(1199,127008090218646),(1201,115462613680263),(1203,1139544862251253964),(1204,9150404801458388541468),(1205,9187559539074045165721),(1206,66526628143121),(1207,138555110105300),(1208,16645005533),(1209,12885655640),(1210,517507299247044817684809220232),(1211,83022926962826),(1212,7584022607),(1213,12953428128),(1214,16175194339),(1215,1071953480082743435),(1216,1094496769940324502),(1218,10552465453950152597526),(1219,136905573867689),(1220,122059885191318),(1221,8154384215269987958920),(1222,871585959134110393705593700480),(1223,414381199000559638),(1224,999919527894032538),(1225,1094498968359362743),(1226,66524816007216),(1227,1139544308938367151),(1228,8590688344),(1229,576511335945879578),(1230,68725584314442),(1231,1071983718934585510),(1232,139104597278893),(1233,8191345281055680217292),(1234,252231819058159630),(1235,175930249584696),(1237,1121529912576123015),(1238,1504245711217238030),(1239,8781492448434943303819),(1240,14698537135),(1246,8781690634857772146863),(1247,157234122432534),(1249,127007687565462),(1250,8781650092566124912779),(1251,576509136183967766),(1252,1657386792527921231),(1253,16980123706),(1254,1572993),(1255,132503030800430),(1256,1135026965348057115),(1257,1292583126337929242),(1258,3408000),(1259,37783101245992172194791473),(1260,8389140528),(1261,76171477315273469722001586),(1262,576493191252230170),(1263,8781474434036165386382),(1264,576491542320398358),(1265,576490992228941846),(1266,8486502191785020342472),(1268,25390246454815972804149254),(1270,136904701575337),(1271,1121529913046130869),(1272,95669055742095),(1273,1139547611231781084),(1274,1080992019110232231),(1275,14020647011082321240156),(1276,1558296054712582203),(1277,9298276039463033012434),(1278,61147084261578683486426445033085993032),(1279,544999333566283856),(1281,8191340772507713495179),(1282,70373106712624),(1283,175930249584688),(1284,9150233614644098236432),(1285,157235464585233),(1286,136905372663977),(1287,9150449830856921317392),(1289,9150233644881339097135),(1290,71939277553793148929556619),(1291,12282159242),(1292,1288072927828451345),(1293,8590147606),(1295,193528878596176),(1296,599232500440034106745864749206),(1297,106114483200145),(1298,138553297944777),(1299,114852675792885822756905011),(1301,8781442908838840983698),(1302,1139547611231740091),(1303,9150512907648506642489),(1304,8228117150570334437518),(1305,70374046162970),(1306,37783101318056363772248104),(1307,9335038906177552965786),(1308,999919520041230363),(1309,1292666692107460667),(1310,66528037535823),(1311,1558314196654506013),(1312,14161469587),(1314,9150566928850178768986),(1315,1751950284638208006),(1316,16309174453),(1317,1071952929722081295),(1318,8929224050653963911366),(1319,1842015679511912458),(1321,1085494517749383337),(1322,1085498367919333552),(1323,12953387165),(1325,999917877821104281),(1326,15503941839),(1327,127005875314838),(1328,1504253408134668358),(1330,1139543212446965933),(1331,116009685147786),(1332,7564079388915934544008),(1333,1085494518957637836),(1334,7464233779847732961745848897241160),(1335,122055857741895),(1336,157235464757274),(1337,1040453024521773258),(1338,132504104411281),(1339,106114147655825),(1340,74962256293718160435437736),(1341,9334894772295564476554),(1342,1695919),(1343,1040453574210281607),(1344,8929066404872709161106),(1345,576511335207223318),(1346,10268893322),(1347,5608386694897826398222),(1348,8892402627796895400081),(1349,122060286877719),(1351,133603213631654),(1352,139100771745960),(1353,121510733349021),(1354,100616656707630),(1355,16175054894),(1356,1139544862318362829),(1357,16712106073),(1358,136905573269596),(1359,75264524673627467636146349),(1360,16711885004),(1361,9187397371002539376776),(1362,136905372786904),(1363,136905372664009),(1364,1080995317645164591),(1365,9335174029561080225960),(1366,911195808523720590460904398919),(1367,1094507216642728117),(1368,1612416766616059942),(1369,11142914363599129722894),(1370,8389263389),(1372,623997044361407791259610415304),(1373,16979919005),(1374,136905506881717),(1375,8892393620597372199057),(1376,71937949280123555516113068),(1377,106114617442449),(1378,1139547611231641817),(1379,76473745663681218024734920),(1380,8191340771957957787802),(1381,76473745663681217957617864),(1384,127558852821199),(1386,139104932790485),(1387,113809252556943),(1390,67103500542408130997485714),(1391,3408064),(1392,1842034374364004401),(1393,819750800968704143),(1395,133606300934298),(1396,72846562074686396581355654),(1398,1121529913046376658),(1399,136905506963669),(1400,1089990971155439762),(1401,1040450275071049862),(1402,127007485812883),(1405,9150449853946866901047),(1406,1035937327380496551),(1407,139104932790453),(1408,9335174031760506552529),(1409,70372703944730),(1411,1080983769819512859),(1412,1135044011537268916),(1414,76473708761184222754242733),(1415,1135007172125237302),(1417,4722884429266077171738),(1418,1071970520835145863),(1419,576510784042360857),(1420,689131017068429449),(1421,7969682573058819367055),(1422,1441220608355999797),(1423,1747432393037717551),(1424,972886382841372822),(1425,1441222253865246745),(1426,1819489987075645487),(1427,102816485294234),(1428,62871263855890825760309384),(1430,1089973376687399081),(1431,58034195414786414059061384),(1434,69520872399639044158505094),(1435,999920078253801619),(1437,3506241),(1440,1121529913046163637),(1441,1040428282691272873),(1442,940872213068905544127873450024),(1443,1572912),(1444,157236269916174),(1445,936862535503716487),(1446,9335052420824927109274),(1448,172627285393437),(1449,999917877820973194),(1451,9335169526511208620205),(1452,941365585442832528),(1453,1135012671227568284),(1456,8966135548799832473746),(1457,130304208887976),(1458,3506368),(1459,133605831172274),(1460,133605831172277),(1461,8966135553747634798738),(1463,70428415436174596618125454),(1464,127005875363990),(1468,127008761307302),(1469,8523413689381267292294),(1470,1103514964244193426),(1471,16175055055),(1473,15906275496),(1475,1859699),(1476,9335174031210079281335),(1477,113259361722383),(1479,70374046162966),(1480,927843788289327131),(1481,1080966175620202523),(1482,1504264403250921486),(1483,927847080649941007),(1485,2351296),(1486,5792966772361025167496),(1487,1085464278964977830),(1489,131955220938833),(1491,102815948431406),(1493,1117012564556595289),(1496,73450730043775005798588550),(1497,102816418168989),(1500,9298276039463033053394),(1501,435806883542358030672054009992),(1504,8191327261707488919698),(1505,8781442908838773792903),(1506,71937986160098154804035729),(1516,1121528814205984944),(1519,132505379938449),(1520,4908912643605202259443826875285704),(1522,15503966415),(1525,106114617516192),(1527,134704335896755),(1533,1071953480082833547),(1535,972870438983245959),(1537,1071984816164249742),(1538,122059884773465),(1539,136904097546441),(1540,1022416083205062823),(1541,15503966383),(1543,11806997154655686754369),(1544,1080977172481056822),(1545,7969808679346547925128),(1547,106114214731921),(1549,21475369016),(1550,9298280541963953766569),(1553,16913219677),(1554,8781699616766715854990),(1557,12282405014),(1558,8486502186283435081811),(1560,16175194158),(1568,1121523862846480534),(1570,136354877808745),(1571,981870491076845706),(1575,106114214764689),(1576,12282380441),(1580,614090803816416128957213434024),(1581,842273747646120104),(1582,1135041812513841332),(1586,986403781008244890),(1587,134156727894235),(1589,224852074258438),(1590,1841985993033531402),(1591,8191345281055143190685),(1596,842273747176325270),(1597,842273747176317063),(1598,34155253799430815851380785),(1599,16711819465),(1601,8781492450084345192587),(1603,16980074664),(1608,68727597850716),(1611,1949915),(1614,11437499272096421175318),(1616,1121528813870375063),(1620,100617059377302),(1621,70374851567630),(1622,576510785384570897),(1623,7600896313669523464214),(1625,119857236893723),(1627,10469466139),(1630,139104933011688),(1631,589328978649876424612765589638),(1632,102262299353139),(1633,8120926288),(1634,8120926233),(1636,8120893520),(1638,1117012566838542363),(1640,1826894),(1642,9150620988537844391975),(1643,133605360877718),(1645,28455182449),(1646,8781447412438468468878),(1648,1441222253865263129),(1652,11142869348493644128270),(1655,157233317101585),(1656,38690201565196648218157144),(1657,222659493994568),(1659,222659225526348),(1660,601710797078850408706309669009),(1661,98967926202513),(1662,224308761436232),(1663,837770148085809267),(1664,986391133134405766),(1665,12080971821),(1668,37783396483989686670753832),(1672,213858971246598),(1674,15973703887),(1675,9003105606937009897652),(1676,70374918840337),(1678,16175055023),(1680,1747463181846544456),(1681,213858702778378),(1682,136905372278937),(1683,562999986569568278),(1687,19647221518752543628550150),(1688,1918682085339187970058),(1689,157233853874183),(1693,767614100285683728870908674075),(1694,2176950012070290743302),(1695,13209463093723271061542),(1696,1121529914053157045),(1698,9187564047073665196177),(1700,1121528813870022824),(1701,1010260021163242775189194899466),(1702,76171514204273412018692263),(1709,68727060570159),(1710,1288079526509109295),(1714,238052857880624),(1716,70373106638865),(1717,1950129011758063633),(1720,19646963250823611354791942),(1721,91282385811019997544579119),(1722,1071953479478657070),(1724,932341341543014539),(1725,12953067632),(1727,157234122432526),(1728,7969754632302258978961),(1729,842267148361449518),(1731,13824811023),(1734,136905372786861),(1737,70374851321870),(1738,2064513),(1743,11677081615),(1744,136343804387383),(1747,8781492448434943303822),(1749,139104933027954),(1750,9335137999663073198253),(1751,1135026962529230864),(1752,3099395317540994605066),(1753,927843781712404495),(1755,2031745),(1761,576510785451433998),(1762,8486502188486216835222),(1769,73753441118514437151785113),(1770,8966122022057494708377),(1772,16913399937),(1774,10552672619530864517134),(1781,1135043455740772441),(1785,1135020366264770638),(1787,86447494189286429073039407)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568819 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68e00380090151 0x44430e82270a4d 0x8bc2f9808883cb 0x273427e861d044e) (w 0xffc044420f80e6 0x83c6a280af09e6 0x27340f280470f36 0x345c2e185e700e6)) (q (w 0x114c27c84fd0c3a 0xc940d4407380e2 0x20f2044c0730636 0x20413040af939a) (w 0x1fcc5d183ff018e 0x8b405783f90b42 0x1ba418d89cd16b6 0x1cb41178089064a))) (q (q (w 0x1c427c84fd0c3a 0x41c50d408980e6 0x1e6c1058252815f 0xb620f2c0811716) (w 0x19ec04081e5012e 0x1dba0f2c4fd0c3a 0x13f40f287a3015e 0x1c404481431b2a)) (q (w 0x100a044c0730222 0x224023820b044e 0x1dc30e81b100e6 0x1b2c3e7407380e2) (w 0x1d743128d188113 0x2be3e987f91846 0x2f12088c4f909fa 0x4440db80470c3a)))) (q (q (q (w 0x1dd2088c18900e6 0x1894432864b1106 0xb7c15e82a083cb 0x41c50d820f85c2) (w 0x25c04580910ede 0x189434186a103ca 0x7960e084fd0b4e 0x27346ec887f067d)) (q (w 0x1df40838b8f0457 0x200a116c61d0fb6 0x21943e887730c96 0x13f4116862503ca) (w 0xc1c5e2879b0f4e 0x1cc08881b70312 0x2bc30e807700e2 0x8aa057c4f909fa))) (q (q (w 0x10843e941118c3a 0x219444b81e59846 0x376427c84fd0fe6 0x1a4c6b9879a8457) (w 0x1a0c12a8275050e 0x6dc30e8111183a 0x2bc68b85e70456 0x114c27e807100e6)) (q (w 0x2a240d1407180ee 0x1ce13a824f08ba 0xe7c09788ff1b61 0x24bc25984cb099a) (w 0x1ca057c62b02b2 0x109c5b08009042e 0x1aac3ba8047015e 0x1d0c47188971046))))) (q (q (q (q (w 0x1fdc31589d510ca 0x18743e987a70f6e 0x6dc27c84fd0fbe 0x1c468b85d508a6) (w 0x89c586407380ee 0x187468b85d500e6 0x2402039c07100ee 0x6c42b5822713e6)) (q (w 0x1c403b828d0c3a 0x2e2c289881c815f 0x11c5b2864b17be 0x3fc1fc806f0f36) (w 0x167c48081f705d2 0x284a115c61d0b42 0x2e2c1fc88170a26 0x11dc2aa803d0b46))) (q (q (w 0x16ec1ad81b708d6 0x197402385010c26 0x2b0411585690f36 0x114c03b861d015e) (w 0xf603884fd09f2 0x205c32e422b80e6 0x95428082750f36 0x1cc057822b036e)) (q (w 0x2b1c4c381b680e7 0xa3405780730baa 0xf2039c07108a6 0x2bc1db81b703aa) (w 0x16ec68b846b08f2 0x114c14680730b86 0x3c43f9403d80e2 0x3c460787fc80e7)))) (q (q (q (w 0x140432e86830d72 0x1ebc40d87c0815f 0x8ae43288170c96 0x2b0412a81d501fe) (w 0x140430e80af0f36 0x32a2057c1b100de 0x13b20eac0470232 0x13e4057422d8cfa)) (q (w 0x2432057c1d5007a 0x1c405788d708d6 0x9865c189f2815f 0x5fc659864b0a79) (w 0x92c040807b0f6e 0x89c1118219049e 0x1ee27c861d066e 0x5fa10cc86f0fbd))) (q (q (w 0x1ec0db42238cfa 0x1c414680af04c2 0x170c47b873680f7 0x241403b87431046) (w 0x1c403d8d170baa 0x27f44e440af807a 0x3ea13fc42107fe 0x23fc1f087ef046e)) (q (w 0x164c1e0827f06ee 0x1d0c38386d31392 0x11241ff88350e2a 0x219444b842112f2) (w 0x1f9437c86e281f7 0x1e7a13fc5ed06fe 0x112413f428f95f6 0x225c210897901f6)))))) (q (q (q (q (q (w 0xbdc3fe427f90ca 0x9fc150c7a90f8e 0x2bc0908737145e 0x170c30284fd0c3a) (w 0x241403b87431046 0x1c403d8d170baa 0x1cda057c4f9007a 0xad648287431046)) (q (w 0x181430e812104fd 0x175448282b50fe6 0x210213fcd170b86 0x1c544e482d98bda) (w 0x3ea171c3ff106a 0x208c2c385ef0926 0x164a07dc9050e86 0xffc17180fb05b2))) (q (q (w 0x241441a87150c0a 0x175415a87f30c3a 0xccc33540fb8b86 0x192c07d87e504fe) (w 0x241403b80af10ca 0xf403d8d170baa 0x13a07dc4f900e2 0xccc3c2804f89a2)) (q (w 0x2bc07d87cf0f62 0x1ec68b85d5120a 0x1c427c84fd007a 0x235c23585fc807b) (w 0x269203dc0710baa 0x2be3d0876d172e 0x1f4c3d380970a9d 0x1f12057c0af0eea)))) (q (q (q (w 0x9fe47b80fb905e 0x4f409d80390355 0xc7c19480fd04fe 0x62403884530e3a) (w 0xad623c807b007a 0x5bc02e8cdd1455 0x27c0d542d9862e 0x73401b802f0272)) (q (w 0x32c16c82110016 0x62422984f90c3a 0x16dc23b8479007a 0x1c41948047056a) (w 0xf4038831f007a 0x1c418f827e805f 0x1f1a09cc07b007a 0x1f0c3e5876d105a))) (q (q (w 0x36dc43242d98f7e 0x4e2171c1990c96 0xad42db82e7005e 0x187467c402f88f2) (w 0x7e40d580dc8273 0x2fec194831f04e6 0xf215ac0470c3a 0x6aa19dc5c110ea)) (q (w 0xc7c12780dd0136 0xad40f981f50652 0x11c08b833b0422 0xbc03884530c3a) (w 0x13f405740dd807a 0x23dc3cd80af8522 0x1c430e831f04a2 0x8c014807b0b82))))) (q (q (q (q (w 0xbc4c980dd023e 0x2ba15ac03d0312 0x1c43cd831f11ee 0xf401789930b82) (w 0x165a057c0dd00f6 0x2bc5188275139a 0x47c0148023056a 0x62427e807101ba)) (q (w 0x1ec01e802f1326 0x1db402682a2815f 0xc7c47b882f0f96 0x170c27c80710652) (w 0x1ec01e89930b76 0x361c4d2404d805e 0x37647b87750f4e 0x32c1c3802106e5))) (q (q (w 0x2bc241804d0652 0x1dc229802f0b76 0x8601e84fd00e2 0x93c0fa809b165d) (w 0x9cc597402f8496 0x73419d404d83f2 0x11cc026824b005e 0x114c19480cb063e)) (q (w 0x17042dd861d0626 0x1c401e802108d6 0x167441782d8805f 0x129441388f70726) (w 0x11a026c4fd0c3a 0xc7c309804d005e 0x1ec038807708a6 0x11ac01e89930b76)))) (q (q (q (w 0x1c401e8a910042 0x13f454e878e8043 0xbe27c86e9139a 0x2c4d789cd07a1) (w 0x11c499824b004a 0xacc27e861d005e 0x13e43748b5b0626 0xc6c19285b5190e)) (q (w 0x1e6a012c021036e 0x167c4a5804701ba 0x14440128bd90b42 0xabc14884fd0c3a) (w 0x321c1178b5b0626 0x840db831b064a 0x6b453884f2804b 0x1e6c54e85c3139a))) (q (q (w 0x1ba44e6814309fa 0x9439684f9064e 0x6b40cc402f836e 0x10f404085bf0b86) (w 0xbc641800b1266 0x27340a184fd0c3a 0x13e432983270dd2 0xc940db80250e5a)) (q (w 0x8428881b71b1a 0x179a017c1b70636 0x14b42df848308be 0x5bc623824b087a) (w 0x82c6418325044e 0xc9c01084f90c3a 0x41c3b7403d8e5a 0x192c0cc80970f46))))))) (q (q (q (q (q (q (w 0x11c3cd8a1b10ca 0x13f4017833f007a 0x94193872d0286 0xbe0108511036e) (w 0x1fcc4aa86330fed 0x1fe4283842107f2 0x25c0cc86730de6 0x1e6c32e87d30dd2)) (q (w 0x14040ee88a30e9a 0x1cb40a184fd005e 0x6dc012832709f2 0xa4c012c0210a22) (w 0x1484300402f836e 0x113201ec49f03c2 0x1874456822f034a 0x13619f86e904d6))) (q (q (w 0x132038c0810445 0x13e401284fd0a42 0x840db8511007a 0xcfc0388250809b) (w 0x11ac24c89da80ef 0x1874026807680f7 0xf427c826b004a 0xbc01081b70a22)) (q (w 0x1d741a5869c805f 0xba026cc23007b 0x91a017c1b7065e 0x25c312803d1446) (w 0x1edc3e987f91846 0x1e7a01ec7df068a 0x2194655864b1196 0x11c01e879a80ef)))) (q (q (q (w 0x6dc27c84fd005e 0xbe0db8331004a 0x24ca01ec22f13e5 0x18744e6833700e2) (w 0x9427c8047005e 0x76c3df4071836e 0x21c0ba40af8fb6 0x1fe40578ba30672)) (q (w 0x32e12a826f04da 0x1ec206ec1e90fc9 0x5c43db416f82e2 0x1f7c26785070dea) (w 0x17cc0e6c7f9139a 0x10a40b78ade83b7 0x77617b89a682df 0x1874038825b1265))) (q (q (w 0x11c01281b709f2 0x32e06581b680e3 0x32c0edc22f03b5 0x1f02065c1b70c3a) (w 0x1343d287711042 0x32c3cd8b8b139a 0x9427c84fd015e 0x76a026c02f00e2)) (q (w 0x940db84f90c3a 0xbc02684fd04aa 0x13e401281a6809b 0x1efc408876e815f) (w 0x32e4e687a3080e 0x1e9c0838d270fbd 0x32c3db83ff0eea 0x148403e87f90fe6))))) (q (q (q (q (w 0x1874057808104a2 0x14440128071005e 0x13e402681b704da 0x5d2026c02109fa) (w 0x1e6c3fc80cb012e 0x9427c84fd009a 0x1ec2026c02f00e2 0x1f63e787a303c6)) (q (w 0x2be3cd8107171d 0x25c05780770ee1 0x2be3d380778f36 0x23a429d8a650f8d) (w 0x1bcc24983c90c46 0x1eaa065c9cd106a 0x32c3dd87e5162e 0x1f447b8775139a))) (q (q (w 0x6dc01e84fd139a 0x940178071009a 0x8b2026c4f9051a 0x3fc4e684f9066e) (w 0xa344d085b505ce 0x361c470879a80e3 0xab415882550102 0x13f43e2861d0fbe)) (q (w 0x32e3fc87b709f2 0x14420bacd8702e9 0x11a038c0710196 0x132065c11916e2) (w 0x6dc012802f00e2 0x18745e140258042 0x44c5ce402f84e6 0x1d5465687ae809b)))) (q (q (q (w 0x1c64e687c10f7e 0x1fe20d3c269102d 0x297c288417582ea 0x1f620edc0250042) (w 0x16442c7876f0606 0x5d430c855f0fe6 0x2a3c3cd85b50cba 0x15240fd8bfb05ca)) (q (w 0x285c4f685370a76 0x74c0ed847308fa 0x13e427e861d03aa 0x842888025051a) (w 0x76e03987c482eb 0x1f043b68b170f5d 0x18020f0c9cd0f42 0x78e2a6874908e2))) (q (q (w 0x1dd4111c2f5105d 0x5d427c81e10f4e 0x28145258caa83c3 0x1f3c3df8a2f0f62) (w 0x28243a8422d939a 0x21c128825504e6 0x32ac3ef42478102 0x8b412387b7139a)) (q (w 0x32ac49e8070845b 0x273411687c10f5e 0x78402381cf03c6 0x9427c84fd0c3a) (w 0x1c60ba80210a22 0x7864b9897910c5 0x784517883b0fb1 0x16fc24185c30912)))))) (q (q (q (q (q (w 0x7fc21e804d0a3e 0x99401c81390016 0x5d44e684f909fa 0x73c5fd8a8500e2) (w 0x18740108511004a 0x1c60d58460809b 0x4e65d189cd1081 0x12245ff81870279)) (q (w 0x68c01b80710272 0x944542804d0152 0x73c27e861d17f6 0x13601080250a22) (w 0x4fc09e81870355 0x9cc29b847d08e2 0x187402681fb03f2 0x842888025039e))) (q (q (w 0x940f1817504fe 0x2a1a026c0210a22 0x1f144e687a704ba 0x134023879b0fe6) (w 0x133c3ed407182ea 0x61e27e8d868273 0x1c20f0c0970fa9 0x136026879b030e)) (q (w 0x2a944c689cd107d 0x7cc143853708e2 0x13e427e861d0302 0x20ba038c549139a) (w 0x11c0388a2d11ee 0x1444026822502ea 0x1c63e28021004a 0x1c43d389cd00ed)))) (q (q (q (w 0x940268225008e 0x13e4010851102ea 0xb8a026c4fd0fa6 0x25c057862b199a) (w 0xc7c03787d30f36 0x14440c08225008e 0x21fc14284f909fa 0x13430e8021004a)) (q (w 0x120c21980fc80e3 0x1ec1b88037027a 0x2a1418980a90346 0x2d0c0f18bfb04a2) (w 0x18741a085111812 0x1e5c60b81b109fa 0x13402382710042 0x30242114037804a))) (q (q (w 0x1ee0d8861d0a22 0x11c1388037063e 0xde02680250042 0x1ea054c31f0099) (w 0x1dc03e407b84e2 0x1e9c1e98077920a 0x13f428880a900f6 0x1bc012802109f2)) (q (w 0x1f601b8071009a 0x12242e1841d0fbd 0x1dc2a689ed0bf6 0x13f427c806f0ff2) (w 0x1bc01b80710f4e 0x84012807b0a22 0x1f9a03bc07d009a 0x1ba447981ad1bee))))) (q (q (q (q (w 0x78c2e1879b063a 0x15344f685fb0912 0x1f403b85110222 0x84012804d00e2) (w 0x1e3a010c4fd09f2 0x13f4010831d0dd2 0x444026803700e2 0x1dc03e84f9004a)) (q (w 0x960b8876a8043 0x8416280df15fd 0x1d1c0ab83f0806f 0x41c58b8a1b13c2) (w 0x2af42358a48809b 0x227c40240718042 0x840d9807100ef 0x13203dc62b0c4a))) (q (q (w 0x1f9c15d85a705f6 0x1d940d28ac2809b 0x11c19586e912da 0x1eb43ed804d0efa) (w 0x13f40388077065a 0x1ec01081b309f2 0x1c61668020809b 0xcac2768a3b0f75)) (q (w 0x1eac3bd81070632 0x1ba452240778fca 0x181424986ad0656 0x275418c802480fb) (w 0x9603b807d0ee2 0x1c401284cf1539 0x8427c807b009a 0x1d62012c4f90fbe)))) (q (q (q (w 0x20f434e875f14ea 0xc643c387cf12ae 0x8419586e909fa 0x12ba038c60509f2) (w 0x5fc0c9842b02f6 0x2194375864b09da 0x1de356883d06f2 0x181437485a700e2)) (q (w 0x13e4010832b0632 0x96012804d00f6 0x13601082c51ba5 0xb2441e80770ebd) (w 0x169c02685dd0dd2 0x273401084f909fa 0x1c6023827b004a 0x1c403bc2a91ba9))) (q (q (w 0xb2c09e40718042 0x4f203dc46b08f2 0x8203ec46b08f2 0x2f4010807b1492) (w 0x11cc0a0407180e2 0x11e409f407b826e 0xb3c16385bf08d6 0x13203dc02100f6)) (q (w 0xb3401280710356 0x1dc01040718042 0x7c00d825080ef 0x2e8c0e6401b8c3a) (w 0x187403d801b15d2 0x840d984f909fa 0x6ac03b8071008e 0x1774026401b804a)))))))) (q (q (q (q (q (q (q (w 0x9401081ab0036 0x1d7c45387b68037 0x32cc581401f907a 0x80454c801f11de) (w 0x2c6c01d824f06b6 0x109c235847900fa 0x70c2df83230596 0x13e427e861d058a)) (q (w 0x944e68021051a 0x7e00d8071008e 0x20f4164816f0ebd 0x148412783cf0422) (w 0x9940058bfb0136 0x1ba44e681b50a22 0x8421e82aa809b 0x13f430e804c80ef))) (q (q (w 0x11c012802109f2 0x1dc00f801b00e2 0xa44154833c8037 0x2734010801b0b7a) (w 0x13e400f86e9004a 0x6e01082cd1192 0x269c33584930ed9 0x2664357864b1bd6)) (q (w 0x23dc4e6883510ca 0x273427c86e9148a 0x266a00fc01b004a 0x2734522882f111e) (w 0x16fc213878911ee 0x7c30285dd058a 0x9401084f911ee 0x273454e401b8036)))) (q (q (q (w 0x1ba401085d9004a 0x6e27c801b006e 0x1eea00fc2c50041 0x1e9201bc995055a) (w 0x42c20f404d81ba 0x1e8c3ec842b1336 0x20f41bc8a1b0f9e 0x4e43e740719332)) (q (w 0x6c190802080ef 0x93c1008b0280f7 0x357404082550f36 0x27443de88a5077e) (w 0x1ec30e84cf0f9a 0x944e688650c96 0x8400d833500ee 0x1dc203ec4fd09f2))) (q (q (w 0x13467085d91192 0x944e687a50f82 0x1eda054c4f90042 0x2be2df8427125e) (w 0x17c410f854103dd 0x108430480370916 0x1ef414787bb0df2 0x27343d887af0f3e)) (q (w 0x27e41ed8070806f 0x176401b81591956 0x1bcc15d85a70b86 0x20f41bc88350e56) (w 0x1f405789cd1332 0x238c46386af0152 0x7c4e68adf106a 0x84012801b066a))))) (q (q (q (q (w 0x6e03d84fd09f2 0x84153847905cd 0x6e0108a490036 0x1fea00fc5810f35) (w 0xd7428d40218756 0x704040858b07de 0x961fc88bf10b6 0x8f201bc3ff0f71)) (q (w 0x1e7440b407184ea 0x14241fe8cfc80f7 0x87c31f407d8a0a 0xd1c0f6860f0586) (w 0x14469840a98692 0x872057c30d0616 0x176c05640dd86f2 0x2b62bc8365081e))) (q (q (w 0x256206fc4890971 0x25c49d41119966 0x1e6a09bc61d0102 0x1d1c4a280811806) (w 0x4e6432864b0c3a 0xa820b7c1d30171 0x5c64e683470c62 0x22c41fa806115e5)) (q (w 0x6428b40619096 0x1c00d8bb08033 0x124691865082eb 0x8fc01881990efe) (w 0x192c03780b50166 0x1e0c32c88b70246 0x2143a388650d06 0x356c12f8cdb1082)))) (q (q (q (w 0x2c43c681310f26 0x21433e8d7e8063 0x1d02018cdd90062 0xdf406840498c4a) (w 0x2f640f989028163 0x1bc3e240b38832 0x3462be836e816b 0x1e6a091c0730f35)) (q (w 0x13ec5bf413181e2 0x60607887fc82f7 0x1fcc12e89d90ff1 0x68e00285a8830f) (w 0x1bc4e688170169 0x6b608e8b148357 0x27320e1c11d12c5 0x29446841cd9af6))) (q (q (w 0x2bf459041d3800a 0x82c1378b9e83c7 0x27c3cd41ef83ae 0x20f42c48626813f) (w 0x6cc4ae41fb93b2 0x9744388cc883ff 0x8765dc802a8417 0x89617f83011689)) (q (w 0x2b445bc859b0489 0xc42116c57706d6 0xa458a423d8402 0x8fe5bc8b7b15c6) (w 0x2792122c76106b5 0x6c1ab84970866 0x16f421e8918848f 0x912125c5d511ae)))))) (q (q (q (q (q (w 0x7ac219824586d6 0x15fc4de425b8036 0x2b84393844e84d3 0x162468489fe84d7) (w 0x2c8c69e42718b0e 0x132c1fe86c484e7 0x1be433089991082 0x2a142c865112e)) (q (w 0x35c25942879126 0x219437581531436 0x4d60cf8134851b 0x1cfa149c4430d89) (w 0x131c260839b0992 0x1bcc50f84bc8543 0x66405d86730736 0x37205dc2a10286))) (q (q (w 0x2ad438980dd8ce2 0xa8626e88650a96 0xebc1e583c50189 0xa9e1ff8ab48547) (w 0x243a10fc21f0ac9 0x1982154c65700ce 0x76404c42ab9116 0x166422e41d783ae)) (q (w 0xabe1ab80ac855b 0x14aa159c36b00c1 0xaca15ac0870c22 0xcd451242b38afa) (w 0x132c26688ce8593 0xb3e5b387f48597 0x73216cc62b0a11 0x17043fa41cd8c5e)))) (q (q (q (w 0x1fcc406875c85c7 0xa5e14b830a8623 0x1f1a0bac1750fe9 0x289a189c1cd102e) (w 0x20d441c899b0e6a 0x369c63c431b839a 0x734519432d8c3a 0xcee0e687e28673)) (q (w 0x2e3a19ec1cd195d 0x734432433f839a 0x69e0e681a68683 0x2ba1a2cc450fe5) (w 0x2be0f6829905da 0xeac27d8a931001 0xa6411c89e2868f 0x180211cc1cd1626))) (q (q (w 0x10e43fa43499562 0xae62d382b88697 0x1fd21b5c5bb0fe9 0x21d43fa436f8b7e) (w 0xdf62dc87f486e3 0x110215bc5a7056d 0x73428443938b4e 0xe7e0e68504872b)) (q (w 0x17c21dbc1cd0be9 0x10cc3fa43cf839a 0xf4e21a87f487a3 0x1fd21f3c43d0fe9) (w 0x7342c643f18b6e 0x10660e686088807 0x182a20ec1cd0c1d 0x734283441f839a))))) (q (q (q (q (w 0x10ce0e6860c8847 0x1d1a21ac5d70fe9 0x25343fa4439839a 0x11062d3892c887b) (w 0x1fd2226c1cd1331 0x7344f0444f93f6 0x117e0e689c688a7 0x2932230c5a7126d)) (q (w 0x73441a446b8b4e 0x7c60e681f088e3 0x1d0a23bc1cd0d05 0x7344ea4479839a) (w 0x125e0e6861a88fb 0x1fd2252c1cd13b9 0x1cbc3fa44af8e52 0x138627087f489e7))) (q (q (w 0x1fd2280c1cd1435 0x1b243fa450595de 0x142656287f48a0f 0x1fd2289cacb0fe9) (w 0x7345914517957a 0x147e5b587f48a3b 0x1fd2290c5a7129d 0x2e243fa452796d2)) (q (w 0x14ae0e688408a53 0x1fd2296c5a71571 0x169c44345319682 0x12de2d384b68a67) (w 0x1fd229cc8dd0fe9 0x319c3fa44b98972 0x151e0e6883c8a83 0x1fd22a4c1cd1505)))) (q (q (q (w 0x32f43fa454d8e3a 0x15565b087f48a9f 0x1fd22acc1cd1071 0x335c3fa455d95ce) (w 0x162e46987f48acf 0x35322c6c9ef0fe9 0x734460458f8b4e 0x10ae0e6842a8b23)) (q (w 0x1cea2c9c1cd1605 0x7346e14597839a 0x5f60e6817c8b33 0x21aa2cdc1cd19e1) (w 0x169c510459d8b4e 0xf260e683c88b53 0x22d9c5a71659 0x10243fa4001839a))) (q (q (w 0x4be0e6812e8813 0x178a2dac5a711bd 0x169c22a45b78b4e 0x16e64cb87f488ab) (w 0x256a067c1cd019d 0x3b43fa45bb8b4e 0x23e04787f481db 0x1fd22dec1cd117d)) (q (w 0x7344cd45bf90f6 0x17562d388148b83 0x1be20b9c5a702e5 0x7346b245d7839a) (w 0x176e0e68a048bb3 0x1fd22eec5a717c1 0x169c62e45e191ae 0x17b60e686b68bc7))))))) (q (q (q (q (q (q (w 0x364a2f7c1cd1625 0x2abc3fa45f1839a 0x13e0e6804e8be7 0x1fd20cec1cd0339) (w 0x35043fa406b80d6 0x17de2d38b088beb 0x22ba285c5a70a15 0x148c3fa45fb839a)) (q (w 0x18262d38a808a47 0x1fd2305c5a715e1 0x7341b1460d9356 0x7462d381d086c7) (w 0x2df2307c8d50fe9 0x2bb43fa46118b4e 0xf601e87f48c27 0x1fd2012c1cd0049))) (q (q (w 0x73403d426184c2 0x4e60e6813880f7 0x32aa2f2c1cd0bc9 0x7341154619839a) (w 0x6e00d87f48457 0x1fd203ec1cd00f9 0x6243fa40df81be 0x2a60e680a88313)) (q (w 0x1fd2158c2b10fe9 0x7346b4424b8496 0x7ee0e681fa8c37 0x82a312c1cd1a31) (w 0x734142420b839a 0x96e12d87f4850b 0x35aa313c9810fe9 0x734139462b839a)))) (q (q (q (w 0x3be2d380ee84e7 0x9aa10ec21d0fe9 0x734150426b839a 0x91e12387f48543) (w 0xa3205dc1cd0175 0x7344fb428d839a 0x169e5c58ab2839b 0x2362317c9950fed)) (q (w 0x17141e746378696 0x17d4288858c8c77 0x18fe0d98aaa8beb 0x151a324c85908ed) (w 0x89c52a46078c0e 0x193e38c856b12fa 0x193e32789710a81 0xd2c2aa80ed0981))) (q (q (w 0xc9c586861d12fa 0x1556327822705a2 0x1ae43e28da11835 0x2d642df465188ee) (w 0x295449f840f17be 0x193c11385550aee 0x1692270c56b09c2 0x89c2e985511602)) (q (w 0x138401e8dab09ca 0x2a9c38c44e18ad6 0x1394244839e89cb 0x139623886f30992) (w 0x131220dc41b157d 0xa640be85af0286 0x170c49f83c50f6e 0x15442e984790e46))))) (q (q (q (q (w 0x268427083270ad6 0x109c5a643c589ca 0xa640be85af0286 0x15441e2861d0f6e) (w 0x268423c87230b86 0xf1627084e5064e 0x1e6c3e285570c59 0x1ae41e2859f0af6)) (q (w 0x268411385df08ee 0xf16198856b09ca 0xa3e3d7828f105d 0xa643fb88190f89) (w 0x1e6c23b86a1051e 0xc9c19882d116ae 0x268a262c4e1078a 0x13e45a68add15ea))) (q (q (w 0x1c644d0846108b2 0x295419b83270b6a 0x13142bb82270ad6 0x11fa1e2c4e1078a) (w 0x154420d44c589f2 0x138619387b68837 0x193449c814f0fbd 0x1e2c1e284e108ee)) (q (w 0x209460d414f866e 0x113219bc2f7079e 0xcc432843c59536 0x13246d583c48663) (w 0xf60a78331007a 0xb3c07680e70acd 0x32414340e78a3e 0xb2402040ed84f6)))) (q (q (q (w 0x6dc07b8c130322 0x4fa07bc059041a 0xbdc60d40338066 0xa1e1cd83dc829f) (w 0x43a164c11d10b9 0xabe27e82af10aa 0xcc604e885307dd 0x214c22c85fd0001)) (q (w 0x13f421f83ef12a2 0x11bc0748ad70dca 0x20407f8438878b 0x1396042843889c3) (w 0x27d417280b917dd 0x1d8c2fe8c7f0c02 0x2544272874b0606 0x46423780ff0bb6))) (q (q (w 0x1e6c3e2806f0a5e 0x138421f83ef0cae 0xf1627e806f078a 0x6aa270c15913a5) (w 0x16042bc879b0a5e 0x13943ae41ab80de 0x7444cf825a8a3f 0x147e07f851e83a3)) (q (w 0x8aa270c4e11035 0x17fc067422b80de 0x8ac03586110aa3 0x9541fa8d7916de) (w 0xeac03388f5049e 0x11bc37281ab0016 0xf1428f879b01d2 0x21341ec80ff09fa)))))) (q (q (q (q (q (w 0xf1423786e501d2 0x2c1c29d86808357 0x1c54000803f0bfe 0xb943cd84710a02) (w 0x1bc07f825303a2 0xfe423786e509fa 0x27d42a8403f88b2 0x8ac2fe859c8457)) (q (w 0x11bc37284fd007e 0x10541e88b8708b2 0x13f41fa8853082e 0x19c1d581ab013a) (w 0x142c067403f878a 0x3920d5c6e509fa 0x33c2fe860107e2 0x13f40d583d106b6))) (q (q (w 0xfc2c0857d0dca 0x11bc07483a70756 0x11bc372800b078a 0x13843ef403f81d2) (w 0x31620d5c7b701cb 0x11ec01f422b8b76 0xb960cf8614807f 0x1e6c1e2c6491065)) (q (w 0x8540da82b6882b 0x11920dac609122e 0x1d743f481c104be 0x1e6c10ac7f30f4e) (w 0x16042bc80ff04bf 0xade01f8d150afa 0x152222ccdaf0845 0x6840c844658222)))) (q (q (q (w 0x138607489768323 0x195c42987570f35 0xd0432584e107de 0x13f423d843101fe) (w 0x1396272875a8a3f 0x236c3cd8b7b0429 0x43c28f80050662 0x11ec27e803f01fe)) (q (w 0x43e1a58b870862 0x1dcc2fe82fb19a9 0xb842d781c10b86 0x45c3db8299193a) (w 0x16040da879b0016 0x1a8439184e107ea 0x214c23b84790f4e 0x3a421380ff056e))) (q (q (w 0x12ec23d846f09fa 0xeac5338b790862 0xd2c01f8b87021e 0x9c4cf8244821f) (w 0x11ec237806114ce 0x452013c4fd0afa 0x2dec11680a50552 0x2cd2116cb8709fa)) (q (w 0x8b40f380a50552 0x23ba116c4fd16a6 0x79a072c46501ca 0x23242ce41e796f6) (w 0x39401481e703a6 0xfdc1cd806505ca 0xfe4116890b013a 0xa408f89470e66))))) (q (q (q (q (w 0xfc21380ff16a6 0xd645c380e90c22 0x11ec235845708b6 0xa608784fd08de) (w 0x160405282a904a5 0x20cc17284ec81cb 0x1e9c11c87b683cf 0x192c0f38143032a)) (q (w 0x47c072879b0682 0x116c07480ff000a 0x11bc23d846b08ae 0xfc014810f09fa) (w 0x14ac3658baa81cb 0x14044b385fd13a2 0x45c1f7843f07f2 0x2c27e80ff0046))) (q (q (w 0x3a430880e50762 0x11ec235845706b2 0x39608784fd08de 0x243c28081430369) (w 0x3a407f800b0046 0x13f423d80e5007e 0x19c3044195821e 0x1ba20dac5010286)) (q (w 0x10fc1fc842312ce 0x11c437981b507de 0x1d720dac4390102 0x50c04281b505ca) (w 0x47c3cd85010872 0x3940ca800503a6 0x116c22b802916f2 0x11ac3088b8706b2)))) (q (q (q (w 0x13f401f80e901fe 0xa6087847b08de 0x21404886ed041d 0x1140e9879b0f2a) (w 0x73c6cf40e5860e 0xca419281b708b2 0x1841fc81d10642 0x1a8404080e50afa)) (q (w 0x11dc28084390de6 0x6da0cac4fd08e2 0x74418e81f303fe 0x18405288fd1266) (w 0x6520dac4fd0afa 0x11bc07f816305ca 0x1408f847b021e 0x65601480e9007e))) (q (q (w 0x140421c86a101c9 0x259c5ad40e588ee 0x19418b41d187e2 0x30c06281a503a2) (w 0x19c02d835b0076 0x214c04e8331074e 0x16e1be83168077 0x96c033838f15a2)) (q (w 0x13f42be806107ee 0x17c02d8b7a8187 0x16e0618005014a 0x15f402d805d09e9) (w 0x3fc0ca803b01ca 0xf44157846f09fa 0x1408f847b0052 0x14da02dc0e9007e))))))))) (q (q (q (q (q (q (q (q (w 0x302c28b81df108e 0x6cc072857d00c2 0x1427e80fd0076 0x285201dc3d1055e) (w 0xdf4192831713e2 0x13f42be81b516f6 0xf441578163000a 0x30e0e9825e80c3)) (q (w 0x1861e882af00c2 0xec0308853017d 0x3fc02d81290256 0xa41e8847b08de) (w 0x3a401f8005023e 0x67c0ad892a8077 0x214c04e833100da 0x13f415980c280b7))) (q (q (w 0xf3419484ee80c3 0x16c1e882af00c2 0xacc072405b87a2 0x13c41d383cd0662) (w 0x13f407f803b00b6 0xa41e8810f08de 0xfc002811f08f6 0x263c3db403b81d2)) (q (w 0x16e21384c90fbe 0x20cc094812b017d 0xfd42c0879b03ce 0x192c0a181110102) (w 0x3fc1a085010872 0xe6c0d5406189fa 0x105427e842711b6 0xec02d806110a6)))) (q (q (q (w 0xa41e8810f01fe 0xfc002811f08f6 0x243c20a403b81d2 0x2c27e80ff0046) (w 0x3a401d810f08f6 0xb8417782de80b7 0x1e5404281c10e96 0x140421c86a10096)) (q (w 0x243c3cd84e508ee 0x2c0068023022e 0x3a407f805b060e 0x43c23d84fd007e) (w 0xa41e8803b004e 0x9541a68b46804f 0xec41e58a69018a 0x43c00e80231696))) (q (q (w 0xf4401388530076 0xec074800b0052 0x9e59a879a8047 0xa6376840b0fd5) (w 0x31c01c8a770515 0x1b45e0819f017e 0x11fc00583e507d6 0x8c27e802b0b02)) (q (w 0x3fc2c0879b042a 0x295a01cc02303d6 0x9dc5fd80c103ea 0x3da01dc0590342) (w 0x2cd4031803b17d6 0x684002806f03d6 0xee05285810046 0x13f423a849910a1))))) (q (q (q (q (w 0x202c1a3803a807f 0xfc0f58b3500ce 0x140378581014a 0x11fa01dc4fd0046) (w 0x13f41a38365093a 0x16e27e8b7e80b3 0x13f403780390c3d 0xc741e2403980b6)) (q (w 0xe9c19880590f36 0xe423a88290932 0x47c07f80230076 0x1c2a01cc06f000a) (w 0x1d451180c10506 0xcbc2b8403b80ba 0xe040c283d70666 0x1d40d080650076))) (q (q (w 0x225c281403b9052 0x13242448ba30682 0x16641480750322 0x6dc02c82831651) (w 0xec4ba832b065e 0x4b4099882900ea 0x1bc002811f0342 0x7e41a7403b8072)) (q (w 0x1e6a030c14100b3 0x68402c406d8492 0x295c0378005023e 0x1408f81a10282) (w 0x1a202cc03b00de 0x8cc40640758426 0x169c674875d0fd6 0x1bc23b86931716)))) (q (q (q (w 0xda41cc40bf8f36 0x2fe1c08a57017e 0x22203ac3a900e9 0xd0436987f907be) (w 0x2ac10980690736 0x1d45d1879b1716 0xccc05580bf06b6 0x6345f5831d065e)) (q (w 0xe401d812b01f2 0x1408f81a114ae 0x295c60b806f00b2 0xe60378005023e) (w 0x68452b818300c1 0x1408f803b0072 0x68444e403980de 0x1408f803914ae))) (q (q (w 0x2c4093403980de 0xb3a01dc3bb024a 0x12242c540598a22 0x1d663d80b880c3) (w 0x257a044c2d70bb5 0x2a82055c1eb0046 0x2c66d5858b1532 0x2aa05fc4890399)) (q (w 0x13dc4d140c194e6 0x2340ab81988187 0x3960808c6c818b 0x2c2074c153149d) (w 0x203c60d40b1811e 0x2cdc0b640f7832e 0x2a8430040f98986 0x15e420b80a08203)))))) (q (q (q (q (q (w 0x43e45481968143 0x1d7a094c11b08a1 0x4ae226852b09a2 0x4b623886af02e1) (w 0x4ce19c80511a45 0x2a7a0a0c58b1845 0x9bc6d6415b84de 0x283430e8aff036e)) (q (w 0x31469182ca82c7 0x14ac226864b07fa 0x22f40cb41718682 0x274212418385ba) (w 0x6161fb83ed08fe 0x636055849f0b39 0x25604a86d316c9 0x35fa0c8c2770f8d))) (q (q (w 0xc4c2c9864b046a 0x6563c687b90682 0xe12075c0eb00b1 0x225c29e41a1896a) (w 0x314041840c8357 0xb2c35d8d230db2 0x44c24041b58996 0x74627c8626839b)) (q (w 0x2b201cc0090071 0x13e431b40ad89fa 0x1e0c3248d7e83a7 0xeac21e41df8f5e) (w 0x50c2ac87b683cf 0xb8c14883d900d6 0xeac405857d0a22 0x79c1a5805d09f6)))) (q (q (q (w 0x1f3431887fe83d7 0x1a9435787350866 0x170c14887b7061a 0x15e43cd836b05c6) (w 0xf344e284110a22 0x2b7426480570286 0xeac0f588c50012 0xf64035806f0696)) (q (w 0x15e0f3816509f6 0x15c1ad8511095d 0x240b28add03d6 0xf6403581e70696) (w 0x225c211405789f6 0x50c3db830d0d52 0xdbc14883f90992 0xfcc1e6835b08c6))) (q (q (w 0xeac02e80570afa 0x240b28add03d6 0xd2c27d83d900d6 0x9545a3405783ce) (w 0x79e037858112fe 0x50c0bd80f10329 0x2d403781e70f36 0x1bc07881de832b)) (q (w 0x1ee42f6878c83bf 0x1e6c29781df0f8e 0x5ec040809d014a 0x1bc13e41df80de) (w 0x1edc0a4859283cf 0x4520f5c2010f16 0x7ac03489350452 0x1fca08ac06f0756))))) (q (q (q (q (w 0x5ec08a879b03ce 0x151a08ac19503be 0x1fcc1fc80f1086e 0xeac27d857d07e6) (w 0x77c0bd879b00de 0x7ce011852083d7 0x2400284fb098e 0x20fac0570756)) (q (w 0x7ac0fa41bf837e 0x6fc25f41eb832a 0xeac00284fb0862 0x2a8434c41bf86b6) (w 0x76453c820d036e 0x277c40581bf11ea 0x4540f58581103e 0x13ec0ca81df170e))) (q (q (w 0x4560bd80570756 0x11b4218852d0001 0xd1c01182e903b2 0x2942c088db1016) (w 0x15c1d5800509f6 0x6120cac11502f6 0x13ec1a3835506ca 0x5940fa41858756)) (q (w 0x20404e8ab2837f 0xb9c16282b883bf 0x6fc2be81850046 0x15c0048115032a) (w 0x1ec3e2411582f6 0x1754000407b80de 0x1ec198836508da 0x10c40bd80c1000a)))) (q (q (q (w 0x5ac1d584c31406 0x1ee02b811509f6 0x1ec05285810709 0x1ee1d5811502d6) (w 0x2b42428aa10001 0x8c1ad8a370182 0x280c45985830986 0xeac00284fb02d6)) (q (w 0x3040fa40a580f6 0x2941d584fb0986 0xe441c684c4815b 0x45625b871906ca) (w 0x254408a81f30979 0xeac004800509f6 0x174052807b00ae 0x15e27d86a3015a))) (q (q (w 0x39a03dc17d0f4d 0x26fc3c540a58a22 0x1f140ee87f6815b 0x1ae408ac7f90f4e) (w 0x1d7401887b682f7 0xfbc1b28a370042 0x26c43cd854707f2 0x130c26484c708ae)) (q (w 0xeac1c2857909f6 0x804188879a8043 0x11dc34980210c12 0xe142bc89b10012) (w 0x131c1a583ab00ae 0x3192010c3ab09f6 0x13ec26140318756 0x4b43e241858756))))))) (q (q (q (q (q (q (w 0x31c4c58043034a 0x1a410981b10442 0xcc423685d507aa 0x1c642be8ac9124a) (w 0x6140d084571526 0x15c1d5800509f6 0x26c4010815f0f36 0x942a340438062)) (q (w 0x1fda012c7ad0fe2 0x11dc34980251922 0x1ff2012c4790e0e 0x80401287ff1922) (w 0x175426480090c12 0x254438c83ef08da 0xc402184c31592 0x1e6c02b83ab09f6))) (q (q (w 0x964d8802102be 0x941ab83650661 0xeac21e80210756 0x1214244844c8043) (w 0xfe42a3402587d6 0x130c264802507da 0x13ec01083ab0046 0x151c01481de8063)) (q (w 0x11dc3498021013a 0xa602b89b10f36 0x1a4c67482550df9 0xd941ad802908ee) (w 0x132406080250062 0x1e6c02b84fb0986 0xeac01080811362 0x13ec26384310046)))) (q (q (q (w 0x5ac05240218756 0x1e9a012c0570042 0x5f43db402980ae 0x5ac0a180250052) (w 0xa6c17040258042 0xeac4a880248053 0x1302010c02100ba 0x62407340258696)) (q (w 0x10e53783e08063 0x15e05385811629 0xc3202ecd450ec9 0x2c62034c30b00a2) (w 0x67c09d813f01ea 0x156416a8500813b 0x20c046840c8183 0xb2c1a986350dae))) (q (q (w 0x642041c4cb099a 0xffc05d40f584f6 0x4fe15083be825b 0x151c41780dd077d) (w 0xa1206ecb3b089a 0x3a4280415f8c86 0x31414280e50872 0x1a62074c3410c96)) (q (w 0x151a0c2ccff08e6 0x1b4c1fd83df0772 0x24c52341898682 0x31407284390a02) (w 0x233c072c3410c96 0x1bcc2eb8191850a 0x656248848d08e2 0xe5426583fd0321))))) (q (q (q (q (w 0xf0c2eb8195089a 0x64666884710de6 0x80a0b7c16f1251 0x52c5a481958126) (w 0x6560ca81988343 0x7645b880b90309 0x6c602381858036 0x32842a28c410bed)) (q (w 0x176437f41bf8036 0x6fc3bb825d0842 0x1dc405a8605099e 0x1e6c0c881b109f2) (w 0x1d9a0dfccd1030a 0x1dc41ff85991576 0x334404b819109f2 0x15146208d4883b3))) (q (q (w 0x5bc0ec87771942 0x6143cd81bf0efa 0x142a0b7c1910362 0x127c3bc84831482) (w 0x11c08c885f1112 0x13f400d816f0eea 0x1eda0b7c19109f2 0xcb41278111047a)) (q (w 0x10405b80bd033e 0xd5c22d813b027a 0x217c30e8a410726 0xb1c5d982b88083) (w 0xd5c1c380e111f2 0xa44020848306e6 0x13f400d8c5110be 0x75408c804709f2)))) (q (q (q (w 0x2dc2020c4770c9a 0x32c02040b78232 0x26c434800a8083 0x9b406381350192) (w 0x1ba46d7819f00f2 0x6dc26480471342 0xfe42008c2b0882 0x104244852b089a)) (q (w 0x13e400d811903aa 0x1dd2020c16f19a2 0x53a020c0410322 0x6d40ca40798d5e) (w 0xb2a05ec5010332 0xf7c00983770c6a 0x3140a984ab07ba 0x6e417b82de8027))) (q (q (w 0x33ec19982510f82 0x136c3f38787066a 0x1b84467849509b2 0xca063c4490c3a) (w 0x14cc448819f150a 0x5143d986090f0e 0x31c31a8d11019a 0x23404981930eb2)) (q (w 0x1dd40238081010e 0x6c66881910082 0x50c24484770d42 0x42c4f4403389f2) (w 0x10e40c483df021a 0x1b4c00984490066 0x151c29583410c96 0xb34612403399a2)))))) (q (q (q (q (q (w 0x24cc063c8891192 0xddc3f283e10102 0x1874009803311fe 0x33440c88775008e) (w 0x1bcc295854709f2 0xd04369864b08e2 0x2046d380c68067 0x1d72063c61d008e)) (q (w 0x94419d808901ea 0x143428d81b9046e 0xdfc1ee84a90b56 0x1b2c16588ff06ee) (w 0x18d438287270786 0x42c040808d0c86 0x14040cc8a0b021a 0x1dd4023861d0066))) (q (q (w 0x1bcc00d8cd10322 0xd04369864b08e2 0x112423c87230e0e 0x1043d3852b0a8e) (w 0x206c04986628067 0x1882044c0c510de 0x1043d340c9899e 0x1c6c52981b68197)) (q (w 0x3861fc80470fe6 0x6dc60b814f0f8d 0x11c435787fd1746 0x1e440f4878281eb) (w 0x305c017800b173a 0x187413a85a303fa 0x3fc2f8875d07f2 0x4e422e808100be)))) (q (q (q (w 0x187413a85a3184a 0x3d40db840107f2 0xffc117804701c2 0xe4c071813c805f) (w 0xd5c27c801b0906 0x45c65f8a8480bf 0x241c1c4839700be 0x9ec0d9861d0ab6)) (q (w 0x26c076405f808e 0x1eea04dc19f0016 0x32630c8ddd0192 0x240648217026d) (w 0x157c32583350136 0x18742d1805f04ca 0xcc117802f07f2 0x11c13d80cb0682))) (q (q (w 0x33440c880410eea 0x23ba004c4fd0036 0x4dc25882010bde 0x192c088817f07b6) (w 0x9ec00483410dd6 0x1dd40658033008e 0x13e400d8cd10322 0x17c4190878a8013)) (q (w 0x326245844c8137 0x18d43fb8083119e 0x2c066809b0126 0x17c132800911f6) (w 0x11c30e827b0b46 0x3141fd83fd07f2 0xbc1ff83410c96 0x6443ba80330196))))) (q (q (q (q (w 0x1d7427e8cd10082 0x2666880330802 0x2466884290065 0x1e3443181a08013) (w 0x348c6908170805f 0x17e1a0864b018a 0x190c04180c90d89 0x10e4280809302a6)) (q (w 0xff41ff87fd00be 0xd0432580c507f6 0x9ec13c8a0e8107 0x2404185a104aa) (w 0x6443ba80470c3a 0x3344019840107f2 0x27643b240098196 0x9ec13c81630eaa))) (q (q (w 0x10041fc804704aa 0x1dd4004849f0066 0x122041ccd10322 0x23242e187f91846) (w 0x157c1568b6315fe 0x20c2d085a3123a 0xfe4023861d141a 0x1dd4004849f0066)) (q (w 0x20e27c81910082 0xfec1fe83ff0179 0x26e1a086eb0c96 0x31c21c80ff0139) (w 0x26c0a18b070a66 0x127c0418ba3005e 0x1043ba80470012 0xcc1fe83ff0322)))) (q (q (q (w 0xd04375864b19a2 0x13e427e801b0196 0xcfa004c4f90fbe 0xe4005401b820e) (w 0x104c01f80aa805f 0xbe089802e8067 0x113a01fc0090b6d 0x127c2c540418a22)) (q (w 0x20e0048a5a808f 0xba204dc02308fd 0x46404186011186 0x158c17883ce813b) (w 0x29b4201860719fa 0x1fa43fb8345091e 0x2ea05ec4490fe6 0x6941a5875d010e))) (q (q (w 0xffc365897b0fbe 0x2a940db87d30fe6 0x145c00489ed0156 0x31624f858b0ff2) (w 0x157407380311a01 0xa243c540c78c1a 0x1b8c2228a3f125e 0x1241bc83bd0dd6)) (q (w 0x48435686cb0682 0x144406387df0282 0x1bc2c587f9018a 0x170c24f86010bd2) (w 0x2a2c2e040499192 0x10ca062c0090a02 0x170c3fc80c789ba 0x1e2c18f84710e6a)))))))) (q (q (q (q (q (q (w 0x1e2a064c8c9063a 0x44c4df800b0072 0x109c240802b01fe 0x3243db829906c6) (w 0x170c02483410c96 0x1bc3d3849f1192 0xac01740498012 0x1fe2017c0090902)) (q (w 0xbc21387170666 0x1edc14c847d0e42 0x5f2064c06f0f4e 0x3243c540cb8292) (w 0x1bc3d387b70196 0xc74064c0490fee 0x1cd42e280c681c3 0xc7c3fc40c788e2))) (q (q (w 0x32402487f7018e 0x187a064c0e10f16 0x25e43e940e18012 0x2e1c3f9818d01c7) (w 0x32424480090e62 0x14ac200852481db 0x3d60048b7f0fa6 0x1e2a088c0c90912)) (q (w 0xc7c3db83330196 0x1fcc42285c50ff2 0x1e9c07687e90222 0x122402487f700de) (w 0x59c01240c98192 0x1324611878b01ce 0x1fe4004844d0a96 0x1444064806f0197)))) (q (q (q (w 0x446199878a81db 0x39c3ef813589a2 0x1bc076844d063e 0x442076c5110192) (w 0x1edc07387df009e 0x144418f80c900de 0x62409988ce809f 0x1a4c35082911a76)) (q (w 0x1a5c19c8097067e 0x17cc3e981c108ee 0x347430f8b7f0f36 0x324004806f0f4e) (w 0x122c24787e90a22 0x13c02487f701da 0x308c0ac80c48267 0x4cc3db80e70fbe))) (q (q (w 0x1bc0768489009e 0x33da027c5110192 0x1c0c3fc80cb0ac2 0x1c1c28c850f063e) (w 0x70423884790e2a 0x3243fb806f0f4e 0xd143f487f30a22 0x1082076c049009e)) (q (w 0x143c00c83ff017a 0x123c24588cf0d0a 0x1e9c3fc80cb0ac2 0xd143f985110fee) (w 0x11c439587150de6 0x663f484790e0e 0x123c24585530fa5 0x64302859b14fa))))) (q (q (q (q (w 0x1bc23886f30e2a 0x1e6c3f487f30fee 0x12402780c901da 0x31427f80bc8197) (w 0x1cac302859b0912 0x56423880190e2a 0x32c3db80e70fbe 0x14443f4804f0fe6)) (q (w 0x1243fb806f0f4e 0x175c02f40198192 0x13e23886f3025e 0x19fc017811302d9) (w 0x1f7c1a581d1004a 0x1f4c21084c9009e 0x1e9c244848f0156 0x1243fb800900de))) (q (q (w 0x1bcc3db80190192 0xe9410c40bd88e2 0xcc45888290102 0xfe43e9857d0156) (w 0x6405e852b12f2 0xce1a0864b0f6e 0x74401780ff0159 0x1f4c02787df0696)) (q (w 0x3d4244848f0156 0xd0432580330fe6 0x1243fb806f0f4e 0xbe3db80190192) (w 0xc7c3e982a70ff1 0x2c01c80210f16 0x1cc43f981170226 0xbe00c8009005e)))) (q (q (q (w 0x7444e1848901c5 0x1cc43f9834b005e 0xbe00c80c90012 0x1334009805f0a01) (w 0x123c661864b0da6 0x1f4c4bc83ff0682 0x1f7c5f280338fe6 0x1fdc00c8731005e)) (q (w 0x1bc3d380090092 0x1400e82a28033 0x201c1ae8485023e 0x130c260839b0876) (w 0x2043ae814304ee 0x41c4418a190a02 0x151c32586d30992 0x1fcc3e983ff0682))) (q (q (w 0x1e9c30f8d1d0b02 0x643ba848900de 0x25e468e87f2803b 0x13e435187d3003a) (w 0x113409a87f8803b 0xbe00e87df0d5a 0xb2a01cc0091a39 0xffc142854701ca)) (q (w 0x1fcc24887df0fa6 0xbc00c87750072 0x7600486a3003a 0x8c23f835d0691) (w 0x10ec498402f8012 0x840048481090a 0x26740ab83a08093 0xbc24084270b82)))))) (q (q (q (q (w 0x12242468491080a 0x1dd435684cf0d96 0x1fcc30e83d90032 0x1e6c3f481c10af2) (w 0x11e438387a7003a 0x17e03780e10afa 0x192c3d384eb0221 0x17c3fc806f0682)) (q (w 0x12202fc0190eea 0x39a017c489005e 0x50c1488a7b1982 0x1dd4083850105c2) (w 0x17c3ef80210a22 0x1e6c0e084770d42 0x1e9c00c87e9003a 0x12603780e10afa))) (q (q (w 0x152c3c58c4f14ad 0x21b43ae80490ff2 0x1c1c02f87df005e 0x1fcc23884790de6) (w 0x15f43f481c10af2 0x1e9c00e879b01c2 0x6c3d3402f80de 0x1f4c00c877500de)) (q (w 0xbe00e879b005e 0x60c45d81bb021d 0x1792024c10705f6 0x1e9c01787f70926) (w 0x17e00c877500de 0x3cc09284710cc9 0x1e6c0488d110cbe 0x1fdc24982fb003a)))) (q (q (w 0x1bc3d38107005e 0x2b60a880190eea 0xb641cf800f0075 0x191c379812705be) (w 0xbec33b86730cce 0x172c056400f8926 0x66c3fc805f0b9a 0x1e6c0248155001e)) (w 0x41c01787f7003a 0x643ba806f0f4e 0x1e2c144878b0666 0x1f))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9150666050929243381894),(1,220453289410566),(4,223),(7,1581084),(9,827030387870240743828310581275),(12,1581209),(13,43434400669721),(14,1581231),(15,16040714286),(16,14698537099),(17,14161666199),(18,999920078253408370),(19,69520872399636293500321838),(20,11437499269896189689875),(21,122060287918215),(23,2040001),(24,1017933924523991154),(25,1080977168387498039),(27,1080966170586767418),(28,1974447),(30,139104395567159),(31,119856365101171),(32,9298276032315267891314),(33,100953496967779140871249934),(35,139104932274290),(38,1117012566569861185),(39,4464521936839343824951),(43,113811198754951),(44,126458535493746),(45,1974479),(46,623997044324505286014445518864),(48,139104931954777),(52,172627285393419),(53,999901933895303246),(54,792727004046802990),(55,1581239),(56,1121528812326477993),(57,16106659887),(58,1121499123834781831),(59,1135026966689980494),(60,226507516026935),(61,100063276130330),(62,1837662170402979919),(63,53199119357152700186869899),(65,118760544854169),(68,86441553765684210909249554),(71,121510666289266),(74,864735114222420015),(76,1035949972367917177),(77,999917878425206935),(78,1121528263107600537),(79,79724190687278),(80,132505043869831),(82,1035948323302195314),(84,14316384944987262648385),(85,15503917263),(87,777461103686875206525452165166),(88,9335174030110030938226),(89,75264524664630714949877934),(90,1499200),(91,127005875363993),(92,136901748514982),(93,8191340772499525328910),(95,1711504755987808345),(96,32439418675226),(97,623988883263449053336687968412),(98,118753430560794),(99,68727597850653),(103,1117019166324744326),(104,1040455772629557383),(110,50581897191450),(111,120405583872089),(112,238),(115,1017933924792713330),(116,6107553817),(117,1035948321221533810),(119,950359589014364275),(120,7583834159),(123,35737886212118),(124,67103500542403732950974602),(125,1572920),(128,16712007884),(135,32438411804694),(138,1441290435868229814),(145,16107552833),(148,1040451924338860179),(149,1080983771161493533),(150,8191340772501739921422),(151,6107389974),(152,11677868097),(159,68723839049754),(167,175929981149239),(173,75264524673627467636138157),(174,85232590958001442349342730),(175,3357663219530804051974),(176,707150362641645626),(185,9298276019114752237646),(186,1035941174060408946),(189,1950197193761095862),(192,1117024657036812335),(195,138554571759663),(196,5302231054),(199,14832279698),(202,856740949624751114368181665818),(206,1745010702),(209,932347389729431687),(211,7583834129),(213,1589871283842539546),(214,1071970523049738375),(215,1000367381845531651190460612648),(222,31131758528153741401669642),(225,115462613950599),(230,999917878626164883),(233,986401578427695218),(235,999899734335611001),(237,16107700271),(238,1441220608355999799),(240,1080977167783157775),(241,69521204404999725419536534),(242,1585405621930934385),(243,12281847855),(244,8120705079),(247,8892172917275381571719),(248,931039717331005828323848421448),(253,68727060791361),(259,1918668573440794230794),(261,544997682688041007),(263,6287829244992428595538186706436102),(270,76171477238717773614473330),(271,4132561606655254863912),(273,4362526745),(274,7707625170971742303089255634182201),(277,5030631864864080928419142255894643),(285,986402131606364295),(287,71939609680759817162309800),(291,1121522765348323442),(293,9335174021861546049650),(304,9335174018562608398450),(308,1040455772025577647),(309,309521281802300122541683277873),(312,309521584107542003042698534952),(313,792301272364126094732904570886),(319,136352328237208),(320,1085498365972947089),(322,224306479620121),(323,1504313881341321286),(326,6107512851),(327,1116998273187889210),(329,224314666877000),(331,777444178356398158001060528134),(335,282266651374322594358569009170),(338,12282405011),(339,68727060684829),(341,3283862732437419278342),(344,563012631691485198),(346,100955858475349567852896273),(348,837768498751094899),(352,15975704552955713871886),(353,14020966716625669070901),(356,12282355847),(359,124259512238194),(373,100617260425262),(386,36269877760486248263516184),(397,4612203982968177778714),(411,544999333566095415),(412,5301985306),(414,927843788289073174),(415,5301985302),(416,428),(418,136355549855849),(421,14698569842),(433,63779392602162),(435,589329282357264529294382735502),(440,842271545871089778),(458,23623041104),(462,27506161805062804009533446),(463,23623073880),(470,355825057190502422),(473,9150422813657874776121),(475,1693419987324829752),(479,532528),(484,66527433523256),(489,120410819158130),(497,1504245711217672239),(499,14161174642),(500,8080606234080112173199),(504,134704335839346),(515,981897980947316763),(516,1017933924591100018),(519,132505379938511),(524,1711436585663037532),(525,9187564045973415370897),(526,208915598770268),(527,208915598835820),(528,193521630543951),(529,23623073872),(532,16106790991),(533,6107537434),(537,208915598835804),(538,136905641074802),(540,180238),(550,753752),(553,30790016974870),(554,569519521497971778506567237747),(559,48383880544278),(560,9335169523761758765171),(563,16107814993),(564,73752592536779443454320793),(568,413),(571,432),(572,420),(574,416),(587,424),(589,1558331241366511698),(594,32438948806682),(598,549710664971405635342310129678),(599,124259646742642),(604,120411019862130),(617,193530154426447),(623,37480131907821365445066780),(627,14631256091),(633,124259109585010),(640,213014),(642,136904366006386),(643,120411020378226),(644,1139547609621012594),(649,76473745654661923538010226),(651,136903694655602),(654,175926222954521),(656,569508639874179046496250413171),(657,102816619348082),(659,124259512262770),(660,9335174021861613166706),(661,720976),(664,1121520564580032626),(665,6899902034917157068915),(666,1085494518957400233),(668,1139547610090455154),(671,157233317068817),(672,134155586986098),(675,753744),(676,50582903799830),(677,8389328925),(678,1099002566443196530),(679,139104932921458),(684,3959832602),(686,128107802738802),(690,4132561606655254822952),(691,120406859235442),(694,72845898136035275971076235),(697,1085494517279621265),(698,1121528812259319953),(709,139104932790386),(710,1121520564311597170),(711,76171514195260711783161971),(712,463901001410535438),(713,3959767066),(714,109413689114759),(715,12987624852554333225052),(717,4575337528514627559512),(724,569519521055159866889214279795),(726,222654258888719),(728,9335174029560409325768),(729,837770147750289523),(730,9335169526510470668403),(732,1139513522344288370),(734,463901001343385614),(743,160950038792278780000107315206),(748,29058670640),(750,4665503920111754023666188860063859),(752,1139547610090717298),(753,1135041810433212531),(754,544999332492271641),(762,1121528810648805490),(764,75264635318068610969780430),(765,12281405466),(769,136904768684149),(773,981904029939548275),(774,1121516714007257202),(775,842273745229897842),(777,1121520566325100658),(779,986391134678147211),(780,6107389966),(781,4362461201),(784,563016481593196636),(785,8120705080),(786,6174662673),(788,13872496542763753201720),(789,238048629874705),(790,21475369008),(791,136343804370992),(793,68727597662273),(796,216055242899462),(797,13872514559911175979064),(798,27202970889757340920266758),(799,1139547611030405301),(800,222652312666118),(801,224851335921670),(802,224853617901608),(803,3449143),(805,3514655),(806,3547451),(808,16644571191),(810,100616522227758),(816,224306345377817),(817,1992356458997280227334),(820,3514649),(822,3350811),(823,185710652966751841188820770839),(825,3383583),(831,999920078253867147),(837,3186987),(838,2140020494574620327942),(839,8191327262808678695062),(841,3547439),(842,3186995),(848,3547447),(851,3416379),(854,8389353560),(858,224306613780509),(860,3547457),(863,3318091),(864,3318099),(865,222656742391880),(866,224306009833544),(867,11437499272096421175334),(869,8389353552),(872,3481935),(873,3514703),(879,127005875372207),(881,4427619444241717592088),(882,118761148833927),(884,138553096110173),(885,3514715),(887,100957481194278136622710854),(891,2892057),(893,25390246441301327309316143),(896,1035948324644380819),(899,3449191),(900,3481959),(904,132506655146185),(907,13651153631026661179442),(908,139103053766856),(911,10552672619533012271118),(912,3416435),(913,3449203),(920,16175128798),(924,9298244511517264969931),(930,120411020255379),(943,1080983771161509969),(996,83571004416057),(1003,120960977428627),(1014,10200997911),(1027,1504264403250921542),(1044,14564294809),(1047,532536),(1051,3088695),(1061,1071975472530317447),(1067,8191345281055679725702),(1068,3547423),(1069,11142297321521979711530),(1070,100617059221639),(1075,102816619585650),(1081,15200662114419358572592),(1083,11437526296992653131814),(1092,16712007833),(1094,12214804545),(1098,1085463729074946190),(1099,3514721),(1113,1139531116141191322),(1115,3481903),(1122,9335052420824927125704),(1123,3416445),(1132,8191340772507981660298),(1137,3416411),(1141,8080516178031825715357),(1151,193522167308361),(1153,75264524642109965081100456),(1160,563013731270271032),(1161,120410684883144),(1167,105561236906039),(1168,136352327213111),(1180,1414193508872806426),(1184,126447528566823),(1185,12282150963),(1186,157235464757270),(1188,8486502188486216564870),(1193,122059884912775),(1204,9150404801458388541468),(1205,9187559539074045165721),(1207,138555110105300),(1212,7584022607),(1218,10552465453950152597526),(1220,122059885191318),(1224,999919527894032538),(1230,68725584314442),(1233,8191345281055680217292),(1235,175930249584696),(1238,1504245711217238030),(1247,157234122432534),(1253,16980123706),(1255,132503030800430),(1259,37783101245992172194791473),(1260,8389140528),(1266,8486502191785020342472),(1270,136904701575337),(1281,8191340772507713495179),(1283,175930249584688),(1286,136905372663977),(1303,9150512907648506642489),(1306,37783101318056363772248104),(1308,999919520041230363),(1310,66528037535823),(1326,15503941839),(1328,1504253408134668358),(1333,1085494518957637836),(1334,7464233779847732961745848897241160),(1341,9334894772295564476554),(1342,1695919),(1343,1040453574210281607),(1346,10268893322),(1353,121510733349021),(1354,100616656707630),(1355,16175054894),(1360,16711885004),(1361,9187397371002539376776),(1363,136905372664009),(1364,1080995317645164591),(1366,911195808523720590460904398919),(1368,1612416766616059942),(1370,8389263389),(1373,16979919005),(1384,127558852821199),(1386,139104932790485),(1391,3408064),(1392,1842034374364004401),(1407,139104932790453),(1415,1135007172125237302),(1422,1441220608355999797),(1423,1747432393037717551),(1426,1819489987075645487),(1427,102816485294234),(1437,3506241),(1448,172627285393437),(1449,999917877820973194),(1464,127005875363990),(1468,127008761307302),(1475,1859699),(1480,927843788289327131),(1481,1080966175620202523),(1482,1504264403250921486),(1485,2351296),(1491,102815948431406),(1493,1117012564556595289),(1501,435806883542358030672054009992),(1522,15503966415),(1538,122059884773465),(1539,136904097546441),(1541,15503966383),(1544,1080977172481056822),(1553,16913219677),(1558,8486502186283435081811),(1560,16175194158),(1576,12282380441),(1581,842273747646120104),(1589,224852074258438),(1591,8191345281055143190685),(1598,34155253799430815851380785),(1608,68727597850716),(1611,1949915),(1614,11437499272096421175318),(1627,10469466139),(1634,8120926233),(1636,8120893520),(1655,157233317101585),(1657,222659493994568),(1661,98967926202513),(1662,224308761436232),(1665,12080971821),(1672,213858971246598),(1678,16175055023),(1682,136905372278937),(1683,562999986569568278),(1687,19647221518752543628550150),(1689,157233853874183),(1694,2176950012070290743302),(1695,13209463093723271061542),(1698,9187564047073665196177),(1701,1010260021163242775189194899466),(1710,1288079526509109295),(1720,19646963250823611354791942),(1722,1071953479478657070),(1728,7969754632302258978961),(1729,842267148361449518),(1731,13824811023),(1749,139104933027954),(1753,927843781712404495),(1762,8486502188486216835222),(1785,1135020366264770638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568819 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1edc0a68205061d 0x1fe43538643063e 0x152c23e837b0d6a 0x1e6c66483c9089a) (w 0x1fdc24982fb003a 0x40c084800f005e 0x643ba806f0f4e 0x174415f8452803b)) (q (w 0x49a01dc6c30e4a 0xdec1c183950dee 0x124c17d83c90076 0x1dd401787f7003a) (w 0x135c03787a70032 0x179400784dd09b6 0x1dd401787f70926 0x113403787a70032))) (q (q (w 0x1dd401787f70926 0x33143fb403b8032 0x12600c8775005e 0x1a9c09281791271) (w 0x327434f869b0cd2 0x12426e87f91396 0x124c007801d0076 0x1dd401787f705f6)) (q (w 0x3e03787a70032 0x184a00cc1ef0f35 0x3fc5b8401d87a6 0x2340aa819c805f) (w 0xbe40e386890c72 0x1a8414c8c9d05c2 0x20dc363403b88ee 0x11da024c53b076e)))) (q (q (q (w 0x2c7458f405f82f6 0x151c1ed84b0815b 0x3260048730817b 0x1402065c3390f35) (w 0x122415a402f805e 0x171c19b81c881c7 0x1c3c36286890a86 0x96400a86430c72)) (q (w 0xe8c00b83e2802b 0xc240d786bf0c82 0x1e9a00ac0150482 0x225c3fb88ff009e) (w 0xecc417404f8682 0x3b649c87aa81cb 0x2b4424481b90091 0xce2024c0ab16f2))) (q (q (w 0x3ce3cd87d302b2 0x3d619c802f0f35 0x82c5d580b70f35 0x3243f940b792f2) (w 0x216436980128207 0x11dc1a089790a8e 0x4c2084c3ff01ea 0x4260848407005e)) (q (w 0x1d7c3f280b70f9d 0xcc3d340b78212 0x32408180b70fee 0x40c06480b7009a) (w 0x2de0048be4809b 0x26b2026c7c5009a 0x3d404386251472 0xd0436987b10ea6))))) (q (q (q (q (w 0x54400a40878012 0x10e41a086d302aa 0x95c12c84770d26 0x5647f81890672) (w 0x40e1fd84d90845 0xbf4322866100f9 0x426182807d8206 0x31e3de80c70f01)) (q (w 0x11c437980150fb5 0x107c26c8564802b 0x542e28b1d1922 0x1ae4316825904ae) (w 0x56238873508ee 0x1f6c68880ad13b1 0x1ae400a80970122 0x12243a2401588ee))) (q (q (w 0x216436980e2815b 0x2423b83410a56 0x2b7c390801481c7 0xffc10540158672) (w 0x17ac11287ac8223 0x24c01d411785ee 0x1c4438c403b82a2 0x25c38f4125970e)) (q (w 0x1e6c3fb8c910fb6 0xefc32582550dbe 0x13409281278682 0x28f43dc41258992) (w 0x2e4a098c7b10f76 0x372099c0f50842 0x1bcc09987851722 0x376264812508e2)))) (q (q (q (w 0x24e40768c910f59 0x20bc32689690292 0x171448840ed88ee 0x1e9c3fb87f905ee) (w 0x13245c387110e32 0x1dfa092c0dd009a 0x26143c887850076 0x3fc4df85010872)) (q (w 0x241a0864b090a 0xda438c80ec8077 0x1bcc1cf84890076 0x374092813108e2) (w 0x376264804d0a2a 0x20a092cb870e21 0x1bcc1b48597093a 0x2a4c092805f08e2))) (q (q (w 0x132402680dd09d2 0x31ac149835a8107 0xf8c12a80170ae6 0x25c1cd81890bb2) (w 0x1e6c47f84c3067a 0x1b4c44b8143010e 0x2cec07a85b51a3a 0x1eec3c08477018e)) (q (w 0x24041804d0f62 0x29ac218804c802f 0x2e1c02685b51346 0x546f940878012) (w 0x1b7c3cd87f70a2a 0x21c09383bf04aa 0x20c02684a7002e 0x32443dd40178b0a)))))) (q (q (q (q (q (w 0x1140ae8716810f 0x301453f800b084e 0x1c340f88489015a 0x21c67e8cf30cda) (w 0x5dc25385150232 0x11c439580f50b8a 0x243dd84790e46 0x2cec44b88ff01ca)) (q (w 0x16143d887bb0f7a 0x1165c385351576 0x50c260847b05d1 0x2e1c017826903ae) (w 0x145400a402f8012 0xbc3cd40158fa6 0x161425387f7002a 0x2e1c29a80171576))) (q (q (w 0x5c022804d0106 0xa645a84015809a 0x5e3dd87ab0f22 0x242da89131345) (w 0x3b40a78b0e805f 0x5c23886af018e 0xba00bc4770c9a 0x38a017cb870e22)) (q (w 0xbc08a40458802 0x11c43578083009a 0x15fc1154015802a 0x1ec408887b8805f) (w 0x2e1c0178122810f 0x53c3cf402f802a 0x31e23886af015b 0x11c4357814f0f51)))) (q (q (q (w 0x6dc15d8c7c81bb 0xd6c23081cf0ade 0x12f40318431049a 0xe6c04080f90986) (w 0xda440383e114c2 0x1b4c28a803b06ba 0x108422483ff0682 0x122412a84710de6)) (q (w 0xee004857f12f2 0x18e1e08aad14c1 0x181401d817709bd 0x1bcc2108449094e) (w 0x137a01dc47112f2 0x5c08b8177134e 0x1e6c2bf80630076 0xffc224820b10e6))) (q (q (w 0x129c47f842112f2 0x1bcc3578b87009a 0x1b4c23887350e2a 0x20ba00bc0dd0682) (w 0x1fdc0638017145e 0x1f140418015005e 0x84094800a802b 0x1345c3801501a2)) (q (w 0x1e9c17b8048802f 0x11dc35c8017015a 0x1f1400a8b870fee 0x5e0048c0a802b) (w 0x2404b84290175 0x5c3cd834b0fa6 0x560648015009a 0x5600a8a5d0099))))) (q (q (q (q (w 0x18b2017c7c90c45 0x48a01dc1991a5e 0x28c1b34049802e 0x1e6a026c0090afa) (w 0x2646ae80ff10ba 0x1f7c3e987f7025e 0x18e00483410c96 0x18a041c009019d)) (q (w 0x13c3d14063802a 0x13e3db80630f4a 0x2a5c3e98cb70671 0x33a031c0090f6e) (w 0x50c26183af000a 0x1e6c3e980090672 0x16d403184e90072 0x13e3d38015009e))) (q (q (w 0x13e0278921105d 0x1e6c30d80a10eb9 0x243d380990346 0x13c3fb801503d2) (w 0x241648098809f 0x24164800080c7 0x54428e86628143 0x78419c803b02aa)) (q (w 0x34031879b067e 0x11c435782d10132 0x243ea83410c96 0x23fc2458a6c8077) (w 0x28e1ff89790842 0x21c031c0630f35 0x2843cd40878f76 0x21a056c1810143)))) (q (q (q (w 0x18a01dc0ad0076 0x54056803b01e2 0x22343fb403b809e 0x48a01dc03b00c7) (w 0x2400a80010346 0x6027803b00c6 0x1fe201dc21f083d 0xc0401d404f8002)) (q (w 0x20bc39a84d905fe 0x161423889d90c66 0xee02787f70b8a 0x2c7420f82710fe5) (w 0x269c0f687f70b8a 0x1abc39a87f913b2 0x1f14000803b08e2 0x4e00984208003))) (q (q (w 0xee00486e50131 0x37c1cf84c90049 0x103c1fa404f8132 0x50c02740638012) (w 0x29400484710de6 0x21e01c879a809f 0x13e0008015009d 0x1fda020c4e30081)) (q (w 0xba2027c4e7009e 0x159a056c00903ae 0x1b7421740c781fe 0x12c42598003088e) (w 0x105c1f9839b051a 0x36cc04587530af2 0x4404086eb19de 0x14041a0864b0332))))))) (q (q (q (q (q (q (w 0xe0048a970012 0x1ec43da80a30f75 0x1ee423887150de6 0xea067c7b30006) (w 0x1ed4067859b0912 0x1eec3d980030f72 0x540278001051e 0x99c13185ce8007)) (q (w 0xa01dc3bf011a 0x1fdc446804f0bf6 0x15e02b879a8007 0x33e004834b1b89) (w 0x121a068c1c30015 0x2c941df40dd8b2a 0x140407f80ce81bf 0x841a580d0819f))) (q (q (w 0x33a071c5110812 0x3ac462806501a2 0x3fc1a585671312 0x215a032c0090a02) (w 0x1943fc40cf8012 0xc0278001002a 0x540008003014a 0x13e004812c8007)) (q (w 0x2b40068d710f35 0xc0c3b881190132 0x1f944ec882f05fe 0x240ac815502a2) (w 0xc00a87b70bf6 0x1ab424480c480cb 0x19402f40a5899e 0x87202fc0030c0a)))) (q (q (q (w 0x16b406f40658a22 0x2b623886af163a 0x46401780410f21 0x50c1a58567004a) (w 0x181400a81490012 0xc3db805f0002 0x7b410d8108805f 0x1bcc1868a07057a)) (q (w 0x19d433986a70d5e 0x1060cb80f7021e 0x10407f80651291 0xd2c168860507b2) (w 0x38c3ec40418012 0xa4402c40418082 0xa7a02cc6a7061a 0x164c0f682ff01aa))) (q (q (w 0x276441785010ab2 0x1edc01782d10082 0x17c0018001002a 0x1fdc0ee87a68003) (w 0xc00084710d5e 0xe414868e8003 0x1ea000c0010f89 0xdc3d8401582b2)) (q (w 0xde1bb86ee805f 0x122020c0931a65 0x217461640498192 0x3fc1ed879b0966) (w 0x4bc30c83390dd6 0x17e00481590682 0x225410089430949 0x122457f8a0d036e))))) (q (q (q (q (w 0x14ac07f80810f36 0x17c09786190672 0x43db81590fa6 0x2794213899c80bf) (w 0x1224365843907b6 0xe72032c0090d5a 0x17741b98443001a 0x244f28485095a)) (q (w 0x54c03280ff0326 0xff42448195154e 0x1b2c356864b0dd6 0x1ef43d884cf0682) (w 0x1f6c19c8a9680cb 0x1ee004806502b2 0x56403d84cf0635 0x17e000805f00ca))) (q (q (w 0x1965068517036d 0x1fe203dcd45036d 0x56c0db40d18162 0x1c62fa80710af6) (w 0x1c43cd80970561 0x3fc0d540718fa6 0xfe4693842301bf 0x344267824700e2)) (q (w 0x12402f87b702b2 0x5d202fc7df0002 0x37c69340718236 0x222068c3ff0842) (w 0x23422a80cd02be 0x186432580ff0022 0xb440048341025e 0x3cc16487d30f6e)))) (q (q (q (w 0x2263ef80490f6e 0x17840e5846f05d1 0x1fca066c58b04c2 0x3343fc84cf01a2) (w 0x1edc0ac85110b1a 0x1edc0ac80cb011e 0x17c00080490fa6 0x1ef202fc7df0112)) (q (w 0x25e436584890b16 0x1ecc3d887b9005e 0x1f7c00a87b6805f 0x2943fc401580be) (w 0x1edc0ac85110496 0x34946818d3c8113 0xbcc176849f0a2e 0x88c4d387710182))) (q (q (w 0x11c435780b10fce 0x1f3c1a0864b0082 0x22604487b30f4a 0x1ffc3d6803b0fb5) (w 0x4bc30c80a50022 0xbc0ac85110496 0x400a87df0112 0x198a008c05f0092)) (q (w 0x95c290800d04e6 0x5540a880ff04b2 0xce419f83bf0d5e 0x1c0401c879b08e2) (w 0x4402487b705a2 0x2aec0e58248802b 0x240b284c300ce 0x3fc2d4402f8352)))))) (q (q (q (q (q (w 0x134a01dc0090872 0x1fa02fc4710de6 0x6dc3ae8cfb005e 0xec040805f0016) (w 0x1c0431f82b918a2 0x440248015008a 0xbe00085b30592 0x1fcc1ff804312f1)) (q (w 0xd04369843901fe 0x34442fd403b8012 0x1abc21087ff0152 0x10e23887350de6) (w 0x147424889d713b1 0x122404e87750ff2 0x11c435787f312f2 0xbc01d80930086))) (q (q (w 0xbe00080150f6e 0x95c3bb810504e5 0xcfc1df825d04b2 0xbc3cd896b0672) (w 0x1edc00084710d5e 0x563e98049002a 0x33a017c5110bc1 0xee26484890972)) (q (w 0x10e1a5854908be 0x264427b8c071525 0xd2c01782470982 0xec210402f8012) (w 0x17ea01dc34b12f2 0xec3dc802f0286 0x5401c804900e2 0x423886f30022)))) (q (q (q (w 0x15744c88100805f 0x279201cc0090696 0x12242af80650836 0x17e004839f0832) (w 0x1324067811d01b9 0x19cc46386f300be 0xe40a181990cea 0x15042f085c30f7a)) (q (w 0x1ee420087530a22 0xd2c038804f0176 0x141a01cc0970012 0x3fc55083ad06ba) (w 0x131c2b389910736 0x19d202fc0090696 0x17c0a1819900b2 0xbc3cd8039012e))) (q (q (w 0x4400a80490002 0x36ac28485f88023 0x1f4a00ac0090696 0x88c37140118022) (w 0x244107402f8892 0x1a3201cc04b0382 0x16f42c880510436 0x126085810d0326)) (q (w 0x2340cc80531729 0x26c00480028097 0x241ad83651052 0x65c01c819a8007) (w 0x73201cc8590d42 0x25e2028c0090876 0x24242405380c2 0x17e004847e80b3))))) (q (q (q (q (w 0xfca030c00907e9 0x2424040658012 0x1c6004895280cf 0xaa03fc0091321) (w 0x24501402b8012 0x2360048b528113 0x262047c00911b1 0x2433f40938012)) (q (w 0x26e0048c6e8133 0x1aa04ec0090bb9 0x2410e406b8012 0x2c600480c28153) (w 0x1e6a004c0090049 0x8443cd4025814e 0x2ee121879a814f 0x29ea060c5330f35))) (q (q (w 0x5c3cd40c38462 0x32e1188902802f 0x1e6a066ca7d0f35 0x8ec3cd40d18c2e) (w 0x2ce11880b281bb 0x78a06fc231047d 0x16e43cd40e38462 0x136026879a81cb)) (q (w 0x193441780af077d 0x14ec30140af88ee 0xd74213851b06c6 0xb8407f805900ce) (w 0x11e438384770d42 0x2fc35640eb893e 0x2fe2388735099e 0xde36680370d89)))) (q (q (q (w 0x2076c00f0f89 0x2a8402f4001801e 0x15c1b680dd0046 0x14624f80508047) (w 0x1fdc3e980a30fd1 0x11c438a86f30fe6 0x3b202fc60500af 0x3c0ed87b7015e)) (q (w 0x12241ae80588147 0x1c6445985b0815f 0x28c168824a81bb 0x14e02987be81e7) (w 0x1442055c49f0155 0x3d600080f3002e 0x407980b70a21 0x3cc02987c681e7))) (q (q (w 0x1cc00780a30002 0xf4c234405381ea 0x13421a84e30942 0x3ce02987f8809b) (w 0x1fa40e283610a35 0x81c14b8a350b0e 0x7ec131826b09aa 0x11e438384770c9a)) (q (w 0x269c17982ed13b2 0x34fa07ac4710d5e 0x161c38287e905a6 0x3d41358ae100d2) (w 0x11e438384770c9a 0x1abc4d382ed13b2 0x28c07987f308e2 0x3b400085e90f6e)))))))) (q (q (q (q (q (q (q (w 0x13401b87d280d3 0x1e2c3ba875d0a56 0x133c26c85891846 0x9ac57084dd09aa) (w 0x27642f481fb034e 0xbb43f983410da6 0x14c0518223105e 0x3b407980690002)) (q (w 0x3b40298186809b 0x2a844f6404d809a 0x14e05980cb0ad2 0x3ea034c0870099) (w 0x3ac3ba40a3801e 0x1fa417a82990382 0x1edc00787c50146 0x92c051c0690002))) (q (q (w 0x2ce00082d10a22 0x15140298b870a9d 0x13416880690166 0x2ac439c40538002) (w 0x103c031806506ba 0xb4407340638af2 0x1fe2032c0a30a22 0x2fc3ef405380a6)) (q (w 0x6029800100ca 0x1e9c00080c90099 0x3b403980cc8003 0x14e07880ec809b) (w 0x182026c05b0099 0x443e2405b86ba 0x6000804d001e 0x382008c0e305d1)))) (q (q (q (w 0x3494008404d9552 0xc1c0004011893e 0x1814066805680c3 0xd14490863a80af) (w 0x1cac3d387f70ff2 0x19602b800f08e2 0x23a034c31f0001 0x2c9c18b80c101de)) (q (w 0xc6400040a38002 0x2fe19180008167 0x2060c3710001 0x5a400040cb82d6) (w 0x39e0b3800081c7 0x2075c3150001 0xc5c00040ed8652 0x3ce030820881df))) (q (q (w 0x207ac0610539 0x2e9c00040f790ce 0x29e053800081f3 0x58207dc3270001) (w 0x14a4000410980c2 0x2260448000821f 0x2088c5310001 0x316c00040c38186)) (q (w 0x45e2a68000822b 0x208cc0610c79 0x23ac000409b8136 0x4763eb80008237) (w 0x2035c06b0001 0x2e400040d181a2 0x48e29180008173 0x2092c60f0001))))) (q (q (q (q (w 0x39400040198032 0x49e6c1800081cb 0x122000c0750001 0x18401c404980c2) (w 0x6a45428d808073 0x2ec01a80fd1776 0x2fc07081b701da 0xac218809f01f2)) (q (w 0xae053811d0016 0xbc04d835f050d 0x1fe455a81030f16 0x1324022875d0056) (w 0x25e421083ff0912 0x1e9c3f987d30fd2 0x1b4423886f30f8a 0x3c03285e9092e))) (q (q (w 0x7c64b402b819a 0x42c3218036805f 0x12c280844909b6 0x25e421083ff0082) (w 0xbc05187d30286 0x129c3d387f30f16 0x11dc42c84710de6 0xbe07684970da2)) (q (w 0xfa201ac10b0f4d 0x2c21c814301fe 0x8c01380810332 0xac010847710b2) (w 0xa9c3e9402380ca 0x39c01787f90f16 0x4fc3c640278146 0x39c01387c70ffe)))) (q (q (q (w 0xbc01180a30286 0x2a011c00f0056 0x9e1a580310152 0x1f643148069145d) (w 0x1bcc395803b0fa2 0x150400a85c308e2 0x8c28887f30062 0x12bc04c4015819a)) (q (w 0x15041a580270bce 0xe2c55140278a4e 0x2a841ad818b0a0e 0x1408f818f0162) (w 0x74c2b3800900fe 0xffc02140098696 0x18343ba87d3020e 0x240a180cb0182))) (q (q (w 0xc41678027003a 0x8c28887f30f4e 0x1f1200ac015019a 0x940d640238c5a) (w 0x28400a401f803e 0x9e54a80b8804b 0x409382a5036d 0x54012802701f2)) (q (w 0x38c175800a8003 0x5400080ef01a2 0x3ec2c780b88057 0x940158027022a) (w 0x494036402b802a 0xd0c00582270caa 0x43c204858d01a2 0x408d802b01ee)))))) (q (q (q (q (q (w 0x1bc2888025004e 0x20a000c087002a 0x182c0384015803e 0xfc6ba802d011a) (w 0x1b2c3d64007800e 0x1f7a00fcc110f4a 0x15c00f87f70066 0x25e200fc0cd0002)) (q (w 0x11dc42c83ff0026 0xd0436984710de6 0x1f7c3e987f30027 0x13440768784804b) (w 0xae3b7849f018a 0x2b5403383750139 0x25e426584890dc6 0x1bac2f4802b017a))) (q (q (w 0x65c07f81990682 0xae215847710b2 0xb608380e90f45 0x1f7c016802b0fe5) (w 0x11dc42c8025032e 0x25e43c24025819a 0x162c07684890256 0x7c06680250fe6)) (q (w 0x3ac29c401f8002 0x1f7c23386ca804b 0x400f80cd0ff2 0x5600a801f810e) (w 0x11c4379805f03c9 0x273c08a402b8fe6 0x1461882eb000e 0xac3fb80930032)))) (q (q (q (w 0x1e00a801f0002 0x45c27980e512dd 0x7c288800701ee 0x9c07d81b6800f) (w 0x1bcc0f240158c7e 0x43f9801508e2 0x21c00f8007019a 0x1240cc4001802e)) (q (w 0x14c00040078872 0xbb416d40158fe6 0x25040004017852a 0x21dc14d85ac8033) (w 0x16f442d87f7164a 0x191c00b8497116e 0x192c003401788f2 0x8d431740078682))) (q (q (w 0x643f48017000e 0x1a43e287a70002 0x6dc2ba87d2802f 0x1c04b80850eba) (w 0x6c69287728033 0x18ac3ad85750fa2 0x11dc01e8019036e 0x1a400b87c50f4e)) (q (w 0x1f1200bc0150002 0x660038035015a 0xb7a00dc41700b5 0x191c3fc891f0032) (w 0x663fb81c108f2 0x643f780790f85 0x1e9c0008471001e 0x14ec0804019802e))))) (q (q (q (q (w 0x7e24b87090a36 0x2143e885750eb5 0x6c00f4027812e 0x15e403183590eba) (w 0x2040e084970e12 0x25c3e98001010a 0x17f200dc001000e 0x1dcc24f80670bc6)) (q (w 0x6c21c80ff020e 0x6dc2bc8280803f 0x21401387d10eb6 0x400d801f012e) (w 0x1e9c00a8019002e 0x5e0858028802b 0x1abc00a80b30045 0x35c43e2401988e2))) (q (q (w 0x5c00380910116 0x70423c86470576 0x1fa400a80190166 0x2003c7a70002) (w 0x324034801583b6 0x12c08c4017800e 0x1b4c32582a70026 0x10e4086810b0682)) (q (w 0x1fcc1a0864b0332 0x5c6c387d30ff2 0x4e00380c90002 0x2de456881f701bd) (w 0x4c0008b870afa 0x2ba003c7a7000e 0xcfc4bc809501fe 0xb0419f401387fe)))) (q (q (q (w 0x198a00bc09708ee 0x34c0ab8643050a 0x6e05a80068033 0x1fcc00081e7000d) (w 0x1132011c0c9003f 0x31ac1558d4b09ae 0x64076878b028e 0x1dd43f48189020a)) (q (w 0xb4400883410da6 0x25c19f80ff0672 0x4003801f0046 0x1f441740298fa6) (w 0x1fe43ba8341112e 0x4400b825904ae 0x2d43e9833f01fe 0x1c00080230052))) (q (q (w 0x3cc1204011803e 0x36c06c87168053 0x1c8c2808439015a 0x35c1b1402b88f2) (w 0x171c37d402d81aa 0x109c1b180170b92 0x14061808f0522 0x225c049818911fe)) (q (w 0xce40a180970682 0x643ef40058fee 0xcfc1688093001a 0x43fb80050672) (w 0x8c00387d30ff2 0x1882002c01b0022 0x10b41a884470aca 0x1b0434a80f50e2e))))))) (q (q (q (q (q (w 0x95c12c8b25163e 0x3635c8b1d0bb2 0x2c7c0de868b0051 0x5e34985d904ae) (w 0x66400b81570019 0x11e439183410c96 0xb423b86b9163a 0x1fa4006c5c50056)) (q (w 0x2b200bc0970fee 0x5cc006802b005a 0x181400b87d10fb2 0x44011801b000a) (w 0x161400382d10002 0x1cc00d4005803e 0x1400080e10af2 0x1f9c0a58792800b))) (q (q (w 0x360268000800f 0x44a280ff0245 0xcfa008c00500d6 0x43d387d30fda) (w 0xd043258010802f 0x6605b8017802e 0x41c00dc03908ed 0x43b687a10f86)) (q (w 0x1400b83d900d6 0x1fcc00080f1003f 0xa606480238032 0x124052401f803e) (w 0x9c03d875a8057 0x421c80390a7e 0x1fb423b8859000a 0x1428881110a0a)))) (q (q (q (w 0x141403d40278af2 0x15d428880050222 0x4013861b0ea2 0x15e400283d900d6) (w 0x5c014801f0046 0x5c1ec806b04fe 0x25c0274017800a 0xcfc01c87d0803f)) (q (w 0x8e000800508ee 0x2013c3f10bf9 0x1fa400dc0050036 0x1e9c00c87ed0053) (w 0x6a00bc01700de 0x1f0c3e087cd0056 0x19a00cc0010f42 0x1400b83e70226))) (q (q (w 0x162c25185128037 0xae00280170bc2 0x1fcc3e9801f0001 0x5c00280ab0696) (w 0x128c013401f8192 0x34002801701ba 0x1429c85e1004a 0xf1c27b400d8a22)) (q (w 0xb3c06080cf0112 0x5c306834b00a2 0x1444012c005003a 0xa2006c01f001a) (w 0x1400680e7018e 0x84004400d803e 0xb3c01281090182 0x129c00b860d00a2))))) (q (q (q (q (w 0xac0028511003a 0x1e9c00f8511001a 0x1fcc00987d28013 0x3600080170156) (w 0x342a28889002d 0x5c0028046801b 0x1fe424d87de8027 0x8c07f8067084e)) (q (w 0x1f9c00380c4803b 0x1b8c2258432800f 0xde400e8003076a 0x17a40908423089a) (w 0x1c23886f30a0a 0x14440098017093e 0x1e00986e9000a 0x1f7408c80550b79))) (q (q (w 0x133c04b833907c6 0x19bc1f1401d80ee 0x125c3688339077e 0x1fe400e82c30fa6) (w 0x42c086805906ba 0x5c24f802301fe 0x125c36884710d5e 0x186c02e401d8002)) (q (w 0x15b2000c001036e 0x13240db800b074e 0x168412a85d88017 0x4005841d0abe) (w 0x15e4001840f1096 0x6c0098111003a 0x141400b8d25093e 0x5dc2888477000a)))) (q (w 0x2b7c47188c7000e 0x3400a80130032 0x1e9c32887a70012 0x45cd80108003) (w 0x1e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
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
  intro h16 h31 h53 h55 h59 h61 h79 h92 h94 h95 h107 h112 h117 h123 h125 h128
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
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2568819 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4165,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1023,(R u48 Z2020 48),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z300,Z1224,(R (R u107 Z2219 107) u123 123),Z3489⟩,⟨(R u15 Z513 15),Z1412,(R u48 (R Z2456 u47 47) 48),Z3765⟩,⟨Z701,(R u34 Z1814 34),(R u127 Z2852 127),Z3945⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1103 82),(R Z2061 u112 112),(R u63 Z3265 63)⟩,⟨Z333,(R Z1260 u17 17),Z2265,Z3579⟩,⟨Z565,(R u94 Z1532 94),Z2624,Z3835⟩,⟨Z815,(R (R Z1875 u33 33) u53 53),(R Z2909 u128 128),Z4035⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1155 u31 31) u55 55),(R Z2115 u97 97),Z3325⟩,⟨Z400,(R u18 Z1302 18),(R Z2325 u125 125),Z3635⟩,⟨(R Z617 u92 92),(R u94 Z1551 94),Z2656,Z3882⟩,⟨Z935,(R u34 Z1922 34),(R (R Z2964 u123 123) u125 125),Z4069⟩⟩,⟨⟨(R u65 Z233 65),Z1196,(R u98 Z2158 98),Z3422⟩,⟨(R u65 Z440 65),(R (R Z1367 u31 31) u59 59),Z2361,Z3725⟩,⟨Z651,Z1756,Z2767,Z3915⟩,⟨(R Z965 u81 81),(R (R Z1983 u47 47) u55 55),Z3004,Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1048 u17 17) u53 53),(R u48 Z2028 48),(R Z3198 u61 61)⟩,⟨Z310,Z1228,Z2223,Z3500⟩,⟨Z520,Z1464,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3789⟩,⟨(R u94 Z711 94),(R u98 Z1828 98),Z2875,Z3955⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1114 82),Z2070,(R u63 Z3269 63)⟩,⟨(R Z348 u79 79),Z1268,Z2281,Z3595⟩,⟨Z592,(R u94 Z1536 94),Z2632,Z3854⟩,⟨(R (R Z826 u79 79) u112 112),Z1887,Z2922,Z4046⟩⟩,⟨⟨(R u1 Z199 1),(R Z1176 u95 95),(R u34 Z2128 34),Z3335⟩,⟨Z404,(R u82 Z1323 82),Z2329,Z3661⟩,⟨(R u15 Z621 15),(R (R (R Z1630 u16 16) u30 30) u31 31),Z2680,Z3886⟩,⟨(R Z941 u17 17),(R u98 Z1937 98),Z2969,Z4076⟩⟩,⟨⟨Z244,Z1202,Z2166,Z3437⟩,⟨(R u65 Z447 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2365,Z3738⟩,⟨Z663,(R u107 Z1780 107),Z2793,Z3923⟩,⟨Z970,Z1997,Z3071,(R (R Z4153 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1063,Z2041,Z3220⟩,⟨(R u15 Z317 15),Z1235,(R u48 Z2241 48),Z3540⟩,⟨Z541,(R (R Z1473 u31 31) u61 61),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3813⟩,⟨Z719,(R u98 Z1838 98),(R Z2883 u55 55),Z3959⟩⟩,⟨⟨(R Z165 u2 2),Z1129,(R u107 Z2091 107),(R u63 Z3273 63)⟩,⟨Z353,Z1277,(R (R Z2300 u47 47) u61 61),Z3615⟩,⟨Z598,(R u94 Z1541 94),(R Z2641 u123 123),Z3866⟩,⟨(R u82 Z906 82),(R (R Z1903 u97 97) u117 117),(R (R Z2938 u59 59) u61 61),Z4053⟩⟩,⟨⟨(R u1 Z211 1),(R Z1180 u95 95),(R u34 Z2135 34),Z3351⟩,⟨(R u1 Z411 1),Z1341,(R u48 Z2333 48),Z3684⟩,⟨(R u15 Z630 15),(R u34 Z1723 34),Z2690,Z3901⟩,⟨Z951,(R u98 Z1944 98),(R Z2990 u50 50),Z4108⟩⟩,⟨⟨Z277,Z1213,(R u107 Z2201 107),Z3456⟩,⟨(R Z483 u2 2),Z1398,(R Z2377 u112 112),Z3756⟩,⟨(R Z667 u79 79),(R u107 Z1792 107),(R (R Z2801 u114 114) u117 117),Z3930⟩,⟨(R u18 Z985 18),Z2007,(R Z3093 u59 59),Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1076,Z2053,(R (R Z3224 u125 125) u128 128)⟩,⟨Z323,Z1248,(R u107 Z2253 107),Z3572⟩,⟨(R u107 Z548 107),(R u94 Z1527 94),(R (R Z2616 u55 55) u59 59),Z3829⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1850,Z2898,Z4024⟩⟩,⟨⟨Z184,Z1141,(R u107 Z2102 107),Z3319⟩,⟨Z388,(R Z1286 u81 81),Z2311,Z3619⟩,⟨Z613,(R u94 Z1547 94),(R Z2646 u123 123),Z3875⟩,⟨Z917,(R u34 Z1910 34),Z2958,Z4061⟩⟩,⟨⟨(R u65 Z226 65),Z1187,(R u98 Z2151 98),Z3395⟩,⟨(R u1 Z423 1),(R Z1362 u31 31),(R u48 Z2343 48),Z3691⟩,⟨(R u15 Z634 15),(R u98 Z1739 98),(R Z2696 u114 114),Z3908⟩,⟨Z961,Z1958,Z2995,Z4112⟩⟩,⟨⟨Z287,Z1217,(R u107 Z2209 107),Z3464⟩,⟨Z498,Z1403,(R u127 (R u107 Z2420 107) 127),Z3761⟩,⟨Z678,(R u34 Z1810 34),(R u127 Z2840 127),Z3937⟩,⟨(R u82 Z1008 82),Z2011,(R (R Z3118 u123 123) u128 128),(R (R Z4161 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4166,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1025,Z2021,(R (R Z3123 u92 92) u128 128)⟩,⟨(R u15 Z302 15),Z1225,(R (R u107 Z2220 107) u123 123),Z3491⟩,⟨Z515,Z1413,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3773⟩,⟨(R u94 Z703 94),(R u34 Z1815 34),(R Z2855 u117 117),Z3946⟩⟩,⟨⟨(R u65 Z125 65),(R u94 (R u82 Z1107 82) 94),(R Z2062 u112 112),(R u63 Z3266 63)⟩,⟨Z336,Z1262,Z2269,Z3582⟩,⟨Z574,(R u94 Z1533 94),Z2626,Z3837⟩,⟨Z817,(R (R Z1877 u33 33) u53 53),(R Z2910 u128 128),Z4038⟩⟩,⟨⟨(R Z191 u66 66),Z1159,Z2117,Z3327⟩,⟨Z401,(R u18 Z1303 18),(R Z2326 u125 125),Z3639⟩,⟨Z618,(R u94 Z1552 94),(R Z2670 u50 50),Z3883⟩,⟨Z936,(R u34 Z1923 34),Z2965,Z4073⟩⟩,⟨⟨(R u65 Z237 65),Z1197,(R u98 Z2160 98),Z3424⟩,⟨(R u65 Z441 65),Z1381,Z2362,Z3726⟩,⟨Z652,(R (R Z1768 u33 33) u43 43),Z2768,Z3916⟩,⟨(R Z966 u81 81),(R (R Z1984 u47 47) u55 55),(R Z3015 u114 114),Z4130⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1051,(R u48 Z2031 48),(R (R Z3199 u30 30) u61 61)⟩,⟨(R u15 Z314 15),Z1230,(R u48 Z2235 48),Z3517⟩,⟨(R u15 Z524 15),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2488,Z3794⟩,⟨(R u94 Z713 94),(R u98 Z1829 98),Z2878,(R (R Z3956 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1115 82),Z2083,(R u63 (R u48 Z3270 48) 63)⟩,⟨(R Z350 u79 79),Z1271,Z2285,Z3596⟩,⟨Z593,(R u94 Z1538 94),Z2633,Z3858⟩,⟨(R (R Z827 u79 79) u112 112),Z1893,(R (R Z2933 u59 59) u61 61),Z4048⟩⟩,⟨⟨(R u1 Z205 1),(R Z1177 u95 95),(R u34 Z2131 34),Z3337⟩,⟨Z405,(R u94 (R u82 Z1331 82) 94),(R u48 Z2330 48),Z3668⟩,⟨(R u15 Z622 15),(R (R Z1631 u16 16) u31 31),Z2681,Z3895⟩,⟨Z948,(R u98 Z1938 98),Z2977,Z4077⟩⟩,⟨⟨(R Z272 u2 2),Z1210,(R u107 Z2197 107),Z3445⟩,⟨(R u65 Z449 65),(R (R Z1393 u95 95) u123 123),Z2374,Z3739⟩,⟨Z664,(R u107 Z1789 107),Z2794,Z3924⟩,⟨(R u18 Z973 18),Z2003,Z3087,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1071 u81 81) u117 117),Z2043,(R u94 Z3221 94)⟩,⟨(R u15 Z318 15),Z1236,(R u48 Z2242 48),Z3543⟩,⟨(R u107 Z542 107),(R u94 Z1478 94),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3823⟩,⟨(R u15 Z735 15),(R u98 Z1839 98),(R Z2884 u55 55),Z3960⟩⟩,⟨⟨Z172,Z1130,(R u107 Z2093 107),(R u63 (R u48 Z3274 48) 63)⟩,⟨(R Z377 u16 16),Z1280,(R (R Z2302 u47 47) u61 61),Z3616⟩,⟨Z600,(R u94 Z1542 94),(R Z2642 u123 123),Z3868⟩,⟨(R u82 Z907 82),(R (R Z1904 u97 97) u117 117),Z2946,Z4055⟩⟩,⟨⟨(R u1 Z212 1),(R Z1181 u95 95),(R u34 Z2137 34),Z3353⟩,⟨(R u1 Z417 1),Z1343,Z2339,Z3686⟩,⟨(R u15 Z631 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2691,Z3902⟩,⟨Z952,(R u98 Z1948 98),(R Z2991 u50 50),(R (R Z4109 u53 53) u117 117)⟩⟩,⟨⟨Z281,Z1214,(R u107 Z2203 107),Z3460⟩,⟨(R Z484 u2 2),Z1399,(R Z2378 u112 112),Z3758⟩,⟨(R Z668 u79 79),(R Z1795 u97 97),(R (R Z2802 u114 114) u117 117),Z3934⟩,⟨(R u82 Z997 82),Z2008,(R Z3094 u59 59),(R (R Z4158 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1077 18),Z2056,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z329,Z1251,(R u107 Z2257 107),Z3574⟩,⟨(R u107 Z554 107),(R u94 Z1528 94),(R (R Z2619 u55 55) u59 59),Z3830⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1852,Z2904,(R (R Z4029 u53 53) u117 117)⟩⟩,⟨⟨Z185,(R (R Z1151 u31 31) u55 55),(R u107 Z2103 107),Z3320⟩,⟨Z394,Z1288,Z2320,Z3620⟩,⟨(R Z614 u92 92),(R u94 Z1548 94),Z2647,Z3879⟩,⟨Z922,(R u34 Z1916 34),(R (R Z2959 u123 123) u125 125),Z4063⟩⟩,⟨⟨(R u65 Z227 65),Z1190,(R u98 Z2152 98),Z3397⟩,⟨(R u1 Z424 1),(R (R Z1363 u31 31) u59 59),(R u48 Z2344 48),Z3697⟩,⟨Z638,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2697 u114 114),Z3912⟩,⟨Z962,Z1962,Z2997,Z4113⟩⟩,⟨⟨Z293,Z1218,(R u107 Z2211 107),Z3465⟩,⟨(R Z509 u66 66),Z1404,(R u127 Z2422 127),Z3762⟩,⟨(R (R Z694 u16 16) u30 30),(R u34 Z1811 34),(R u127 Z2841 127),Z3938⟩,⟨(R u82 Z1009 82),(R u48 Z2013 48),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4167,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1037,(R u48 Z2025 48),Z3177⟩,⟨(R u15 Z308 15),Z1226,(R (R u107 Z2221 107) u123 123),Z3495⟩,⟨(R u15 Z517 15),Z1418,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3774⟩,⟨(R u94 Z707 94),(R u98 Z1826 98),Z2859,Z3949⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1109 82),(R Z2063 u112 112),(R u63 (R u48 Z3267 48) 63)⟩,⟨Z342,Z1264,(R Z2275 u112 112),Z3589⟩,⟨(R Z588 u16 16),(R u94 Z1534 94),Z2627,Z3848⟩,⟨Z820,Z1880,(R Z2911 u128 128),Z4040⟩⟩,⟨⟨Z194,Z1161,(R u34 Z2119 34),Z3328⟩,⟨Z402,(R u94 (R u82 Z1319 82) 94),(R Z2327 u125 125),Z3641⟩,⟨(R u15 Z619 15),Z1606,Z2678,Z3884⟩,⟨Z937,(R u98 Z1932 98),Z2966,(R (R Z4074 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z238 65),Z1199,(R u98 Z2161 98),Z3432⟩,⟨(R u65 Z443 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2363,Z3733⟩,⟨Z653,(R u107 Z1777 107),(R (R Z2776 u50 50) u53 53),Z3917⟩,⟨(R Z967 u81 81),Z1990,(R Z3016 u114 114),Z4131⟩⟩⟩,⟨⟨⟨Z88,Z1052,Z2034,(R (R Z3200 u30 30) u61 61)⟩,⟨(R u15 Z315 15),Z1231,(R u48 Z2236 48),Z3524⟩,⟨(R u15 Z529 15),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3799⟩,⟨(R u94 Z714 94),(R u98 Z1836 98),(R Z2880 u55 55),Z3957⟩⟩,⟨⟨(R u65 Z130 65),(R u94 (R u82 Z1119 82) 94),(R (R Z2086 u33 33) u43 43),(R u63 Z3271 63)⟩,⟨(R Z351 u79 79),Z1273,(R (R Z2297 u47 47) u61 61),Z3613⟩,⟨Z595,(R u94 Z1539 94),Z2636,Z3860⟩,⟨(R (R Z828 u79 79) u112 112),(R (R Z1899 u97 97) u117 117),(R (R Z2934 u59 59) u61 61),Z4049⟩⟩,⟨⟨(R u1 Z206 1),Z1178,(R u34 Z2132 34),Z3339⟩,⟨Z406,(R u94 (R u82 Z1332 82) 94),(R u48 Z2331 48),Z3670⟩,⟨Z626,(R u94 Z1646 94),Z2682,Z3896⟩,⟨Z949,(R u98 Z1942 98),Z2978,Z4078⟩⟩,⟨⟨Z275,Z1211,(R u107 Z2198 107),Z3449⟩,⟨(R u65 Z450 65),Z1395,Z2375,Z3741⟩,⟨(R Z665 u79 79),(R u107 Z1790 107),Z2795,Z3925⟩,⟨(R u18 Z981 18),Z2005,Z3091,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1072 u81 81) u117 117),Z2044,(R u94 Z3222 94)⟩,⟨Z319,Z1239,(R Z2247 u43 43),Z3553⟩,⟨Z546,(R u94 Z1479 94),Z2594,Z3826⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u98 Z1840 98),Z2888,Z4017⟩⟩,⟨⟨Z173,Z1132,Z2096,Z3317⟩,⟨(R Z378 u16 16),(R Z1282 u81 81),Z2307,Z3617⟩,⟨Z606,(R u94 Z1545 94),(R Z2644 u123 123),Z3873⟩,⟨(R u82 Z910 82),Z1905,Z2947,Z4059⟩⟩,⟨⟨(R u1 Z213 1),Z1182,(R u98 Z2145 98),Z3375⟩,⟨(R u1 Z420 1),Z1344,(R u48 Z2341 48),Z3688⟩,⟨(R u15 Z632 15),(R u98 Z1735 98),Z2692,Z3903⟩,⟨Z953,(R u98 Z1949 98),Z2992,Z4110⟩⟩,⟨⟨Z282,Z1215,(R u107 Z2205 107),Z3462⟩,⟨Z486,Z1400,(R Z2379 u112 112),Z3759⟩,⟨(R Z670 u79 79),Z1799,(R (R Z2804 u114 114) u117 117),(R (R Z3935 u53 53) u117 117)⟩,⟨(R u82 Z999 82),Z2009,(R Z3096 u59 59),(R (R Z4159 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1088 18),(R Z2058 u112 112),(R u127 Z3260 127)⟩,⟨Z330,(R Z1256 u17 17),(R u107 Z2258 107),Z3575⟩,⟨(R u107 Z558 107),(R u94 Z1529 94),Z2621,Z3831⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1854,(R Z2906 u128 128),Z4030⟩⟩,⟨⟨Z186,(R (R Z1153 u31 31) u55 55),(R u107 Z2106 107),Z3321⟩,⟨Z396,(R u18 Z1290 18),(R Z2323 u125 125),Z3632⟩,⟨(R Z615 u92 92),(R u94 Z1549 94),Z2652,Z3880⟩,⟨Z924,(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125),Z4064⟩⟩,⟨⟨(R u65 Z231 65),Z1191,(R u98 Z2154 98),Z3399⟩,⟨(R u65 Z434 65),(R (R Z1364 u31 31) u59 59),(R u48 Z2345 48),Z3703⟩,⟨Z643,Z1746,(R Z2699 u114 114),(R (R Z3913 u53 53) u117 117)⟩,⟨Z963,(R (R Z1979 u47 47) u55 55),Z2998,Z4127⟩⟩,⟨⟨(R Z296 u66 66),Z1222,(R u107 Z2214 107),Z3467⟩,⟨(R Z510 u66 66),Z1406,(R u127 (R u107 Z2425 107) 127),Z3763⟩,⟨(R (R Z695 u16 16) u30 30),(R u34 Z1812 34),(R u127 Z2849 127),Z3939⟩,⟨(R u82 Z1012 82),(R u48 Z2016 48),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1046 u17 17) u53 53),(R u48 Z2026 48),Z3194⟩,⟨(R u15 Z309 15),Z1227,(R (R u107 Z2222 107) u123 123),Z3496⟩,⟨(R u15 Z518 15),Z1447,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3787⟩,⟨(R u94 Z709 94),(R u98 Z1827 98),Z2872,Z3951⟩⟩,⟨⟨(R u65 Z127 65),(R u94 (R u82 Z1113 82) 94),Z2064,(R u63 Z3268 63)⟩,⟨Z345,Z1265,Z2276,Z3591⟩,⟨(R Z590 u16 16),(R u94 Z1535 94),Z2630,Z3849⟩,⟨(R (R Z825 u79 79) u112 112),Z1882,Z2912,(R (R Z4045 u53 53) u117 117)⟩⟩,⟨⟨(R u1 Z195 1),Z1168,(R u34 Z2122 34),Z3333⟩,⟨Z403,(R u82 Z1322 82),(R Z2328 u125 125),Z3644⟩,⟨(R u15 Z620 15),(R (R (R Z1629 u16 16) u30 30) u31 31),Z2679,Z3885⟩,⟨(R Z940 u17 17),(R u98 Z1936 98),Z2968,Z4075⟩⟩,⟨⟨(R u65 Z239 65),Z1200,(R u98 Z2163 98),Z3434⟩,⟨(R u65 Z446 65),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2364,Z3735⟩,⟨Z654,Z1778,(R (R Z2778 u50 50) u53 53),Z3918⟩,⟨(R Z969 u81 81),Z1996,(R Z3017 u114 114),Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1057,Z2040,(R (R Z3201 u30 30) u61 61)⟩,⟨Z316,Z1234,(R u48 Z2240 48),Z3536⟩,⟨(R Z536 u43 43),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3800⟩,⟨(R u94 Z716 94),(R u98 Z1837 98),(R Z2881 u55 55),Z3958⟩⟩,⟨⟨Z139,(R u94 (R u82 Z1120 82) 94),(R (R Z2088 u33 33) u43 43),(R u63 (R u48 Z3272 48) 63)⟩,⟨(R Z352 u79 79),Z1274,(R (R Z2299 u47 47) u61 61),Z3614⟩,⟨Z596,(R u94 Z1540 94),Z2639,Z3861⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1901 u97 97) u117 117),(R (R Z2935 u59 59) u61 61),Z4050⟩⟩,⟨⟨(R u1 Z207 1),(R Z1179 u95 95),(R u34 Z2134 34),Z3341⟩,⟨(R u1 Z408 1),(R u82 Z1334 82),(R u48 Z2332 48),Z3680⟩,⟨Z628,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2683,Z3900⟩,⟨Z950,(R u98 Z1943 98),(R Z2989 u50 50),Z4104⟩⟩,⟨⟨Z276,Z1212,(R u107 Z2200 107),Z3452⟩,⟨(R u65 Z452 65),Z1397,(R Z2376 u112 112),Z3745⟩,⟨(R Z666 u79 79),Z1791,Z2799,Z3928⟩,⟨(R u18 Z983 18),Z2006,(R Z3092 u59 59),Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1074 u81 81) u117 117),Z2047,(R u94 Z3223 94)⟩,⟨(R u15 Z320 15),Z1247,(R u107 Z2252 107),Z3560⟩,⟨(R u107 Z547 107),(R (R Z1499 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3827⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1841 98),Z2891,Z4019⟩⟩,⟨⟨Z175,Z1135,Z2097,Z3318⟩,⟨Z384,(R Z1285 u81 81),Z2309,Z3618⟩,⟨(R Z612 u92 92),(R u94 Z1546 94),(R Z2645 u123 123),Z3874⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1906 34),Z2948,(R (R Z4060 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z225 65),Z1184,(R u98 Z2148 98),Z3382⟩,⟨(R u1 Z421 1),Z1349,(R u48 Z2342 48),Z3690⟩,⟨(R u15 Z633 15),(R u98 Z1736 98),Z2693,Z3906⟩,⟨Z960,Z1955,Z2994,Z4111⟩⟩,⟨⟨Z283,Z1216,(R u107 Z2207 107),Z3463⟩,⟨Z497,Z1401,(R Z2381 u112 112),Z3760⟩,⟨Z671,(R u34 Z1801 34),(R u127 Z2837 127),Z3936⟩,⟨(R u82 Z1000 82),Z2010,Z3111,(R (R Z4160 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1089 18),(R Z2059 u112 112),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z332,(R Z1259 u17 17),(R u107 Z2259 107),Z3578⟩,⟨(R Z559 u79 79),(R u94 Z1530 94),Z2623,Z3833⟩,⟨Z814,Z1867,(R Z2907 u128 128),Z4034⟩⟩,⟨⟨(R Z189 u66 66),(R (R Z1154 u31 31) u55 55),Z2109,Z3323⟩,⟨Z397,(R u18 Z1297 18),Z2324,Z3633⟩,⟨(R Z616 u92 92),(R u94 Z1550 94),Z2655,Z3881⟩,⟨Z934,(R u34 Z1918 34),(R (R Z2961 u123 123) u125 125),Z4067⟩⟩,⟨⟨(R u65 Z232 65),Z1192,(R u98 Z2157 98),Z3412⟩,⟨(R u65 Z437 65),(R (R Z1366 u31 31) u59 59),Z2354,Z3704⟩,⟨Z650,Z1752,Z2753,Z3914⟩,⟨(R Z964 u81 81),(R (R Z1982 u47 47) u55 55),Z3003,(R (R Z4128 u53 53) u117 117)⟩⟩,⟨⟨(R Z298 u66 66),Z1223,(R (R u107 Z2217 107) u123 123),Z3488⟩,⟨Z512,Z1407,(R u48 Z2446 48),Z3764⟩,⟨(R u94 Z700 94),(R u34 Z1813 34),(R u127 Z2850 127),Z3944⟩,⟨(R Z1021 u92 92),(R u48 Z2019 48),(R (R Z3121 u92 92) u123 123),Z4164⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
