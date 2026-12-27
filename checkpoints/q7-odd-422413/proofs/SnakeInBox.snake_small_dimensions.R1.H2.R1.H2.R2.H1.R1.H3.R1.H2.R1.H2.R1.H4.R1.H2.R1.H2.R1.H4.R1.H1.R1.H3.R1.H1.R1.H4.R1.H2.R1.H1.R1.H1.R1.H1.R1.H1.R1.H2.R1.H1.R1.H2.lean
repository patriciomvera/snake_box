import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2569750 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 11677319198) (lf 155655) (lf 155655)) (lf 4094009387) (lf 14430150867) (lf 66528305946681)) (node (node (lf 43433863667727) (lf 136351925076026) (lf 43433863667727) (lf 43433863667727)) (lf 4094107701) (lf 977398781112287384) (lf 3277083)) (node (lf 963870386017198226) (lf 68723570860085) (lf 131407277777123) (lf 3359055)) (node (lf 4362313753) (lf 13490512009) (lf 138554371817676) (lf 3219847))) (node (node (node (lf 11208351879) (lf 12214255651) (lf 11208351879) (lf 11208351879)) (lf 131403384971407) (lf 14832804051) (lf 68727329366109)) (node (node (lf 936828446616682632) (lf 15435874371) (lf 936828446616682632) (lf 936828446616682632)) (lf 101167352135846) (lf 68725987057741) (lf 3244331)) (node (lf 1269787) (lf 1581121) (lf 136905372803303) (lf 3539287)) (node (lf 30239724199943) (lf 1679437) (lf 13577380161131920359472) (lf 100065222246416))) (node (node (node (lf 2885804043) (lf 117659421818926) (lf 2885804043) (lf 2885804043)) (lf 11216124826914795126800) (lf 12617996333166656798742) (lf 1958111)) (node (node (lf 14161207443) (lf 128657222615126) (lf 14161207443) (lf 14161207443)) (lf 136902151184567) (lf 6376054863) (lf 3408183)) (node (lf 4093878299) (lf 630857) (lf 1630361895557480490) (lf 3211625)) (node (lf 127005875298439) (lf 15906480269) (lf 1666395641519816786) (lf 95667712540696))) (node (node (node (lf 112709673787531) (lf 126456051843126) (lf 112709673787531) (lf 112709673787531)) (lf 32439284424723) (lf 53332287348809) (lf 3260675)) (node (node (lf 47832446984211) (lf 133056342933606) (lf 47832446984211) (lf 47832446984211)) (lf 1414162721943142426) (lf 133606435250403) (lf 3350935)) (node (lf 2080595991) (lf 98531217821732469624815622) (lf 62129722712109) (lf 3506545)) (node (lf 58827831877675) (lf 62128917192777) (lf 68727329415221) (lf 95667980976156)))) (node (node (node (node (lf 1204363) (lf 548894) (lf 1204363) (lf 1204363)) (lf 7315365933) (lf 16309215443) (lf 13872528070710125068344)) (node (node (lf 783705509597364358) (lf 117660629778496) (lf 783705509597364358) (lf 783705509597364358)) (lf 1499191) (lf 14832787611) (lf 3522847)) (node (lf 84122774184073) (lf 68723839311925) (lf 8781695141208057757862) (lf 3539279)) (node (lf 6510092317) (lf 14564270217) (lf 16175194287) (lf 3359103))) (node (node (node (lf 13356032135) (lf 14362001443) (lf 13356032135) (lf 13356032135)) (lf 1071953480082833550) (lf 16443449557) (lf 14020102025498824769596)) (node (node (lf 936845489248239752) (lf 14362001486) (lf 936845489248239752) (lf 936845489248239752)) (lf 100617260679318) (lf 16980353237) (lf 3440943)) (node (lf 32437673615379) (lf 11806492703664571351088) (lf 16712016103) (lf 3375457)) (node (lf 10846928735012479320070) (lf 6241787981) (lf 132507192074417) (lf 9664315408))) (node (node (node (lf 5033517067) (lf 128654538260526) (lf 5033517067) (lf 5033517067)) (lf 16174686383) (lf 122610110881943) (lf 8658067553)) (node (node (lf 7748434236364146507923) (lf 138552827412566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953526425) (lf 53332555800657) (lf 3522871)) (node (lf 86322065875085) (lf 1745097) (lf 130307900334283) (lf 3441003)) (node (lf 1368201) (lf 12322848423588720623630) (lf 134706483716307) (lf 10201096216))) (node (node (node (lf 112160656171146) (lf 136351656640566) (lf 112160656171146) (lf 112160656171146)) (lf 92487031301390908245950482) (lf 66526426882073) (lf 3350935)) (node (node (lf 47832446984199) (lf 133056611369066) (lf 47832446984199) (lf 47832446984199)) (lf 102816351084699) (lf 827491) (lf 3547567)) (node (lf 10551960965571011592206) (lf 127008023044231) (lf 68727060930637) (lf 3424627)) (node (lf 58827831861259) (lf 132505178579089) (lf 112434676543674628493180980) (lf 10469531676)))) (node (node (node (node (lf 2617368583) (lf 827422) (lf 2617368583) (lf 2617368583)) (lf 25841409253391) (lf 1089988771796639890) (lf 136905641107641)) (node (node (lf 1187857) (lf 128655746220096) (lf 1187857) (lf 1187857)) (lf 1396146674501828646) (lf 122060556353738) (lf 3227941)) (node (lf 119307280507017) (lf 95509714830349899516968988) (lf 1908841) (lf 3162451)) (node (lf 6510092305) (lf 58829174317131) (lf 1080995317913796782) (lf 3473791))) (node (node (node (lf 110511187370119) (lf 16107044899) (lf 110511187370119) (lf 110511187370119)) (lf 26941189365777) (lf 16443416725) (lf 139104664395965)) (node (node (lf 5570224147) (lf 15704342606) (lf 5570224147) (lf 5570224147)) (lf 66524279136309) (lf 16980353181) (lf 3178801)) (node (lf 102814874558611) (lf 12953551032) (lf 16175145161) (lf 3309923)) (node (lf 11745419399) (lf 14832738507) (lf 1085498367919390896) (lf 126453501706256))) (node (node (node (lf 10403045515) (lf 138550143057966) (lf 10403045515) (lf 10403045515)) (lf 12953460881) (lf 999917878962176198) (lf 8658034753)) (node (node (lf 116558702747794) (lf 16107044960) (lf 116558702747794) (lf 116558702747794)) (lf 1531963) (lf 8657838169) (lf 3391803)) (node (lf 121506572181645) (lf 47834058006599) (lf 129207851638955) (lf 3244397)) (node (lf 1908913) (lf 53331750412365) (lf 134156727894194) (lf 126454038577176))) (node (node (node (lf 43432789811215) (lf 12482887738) (lf 43432789811215) (lf 43432789811215)) (lf 133602945163411) (lf 136903762043093) (lf 3547567)) (node (node (lf 118207768879251) (lf 136355548954736) (lf 118207768879251) (lf 118207768879251)) (lf 846779546229620890) (lf 1892455) (lf 3260741)) (node (lf 6509813789) (lf 1646665) (lf 110016824868412175078228012) (lf 3342709)) (node (lf 129205167055019) (lf 131955422757008) (lf 139104664576213) (lf 10469810204)))) (node (node (node (node (lf 10134560903) (lf 16241279006) (lf 10134560903) (lf 10134560903)) (lf 1360112928808026126) (lf 7852433491) (lf 136905573990584)) (node (node (lf 114908697059469) (lf 138551351017536) (lf 114908697059469) (lf 114908697059469)) (lf 101717107957927) (lf 122059885199514) (lf 3162407)) (node (lf 972878684850667668) (lf 139101174472861) (lf 66528037642313) (lf 3359063)) (node (lf 417827) (lf 15772262603) (lf 62129722695729) (lf 85771570872336))) (node (node (node (lf 13490135177) (lf 102266258800686) (lf 13490135177) (lf 13490135177)) (lf 62125695688721) (lf 48934106587159) (lf 139104597278908)) (node (node (lf 10134659219) (lf 16912449614) (lf 10134659219) (lf 10134659219)) (lf 11511056563710617616408) (lf 1826911) (lf 3277107)) (node (lf 12550643867) (lf 581699) (lf 58830516477995) (lf 3457383)) (node (lf 15503515783) (lf 15906513101) (lf 64329148555347) (lf 136349106503696))) (node (node (node (lf 13624369291) (lf 12214452278) (lf 13624369291) (lf 13624369291)) (lf 1466419) (lf 999917328870719638) (lf 3162371)) (node (node (lf 47830836387863) (lf 15435874405) (lf 47830836387863) (lf 47830836387863)) (lf 32439015923739) (lf 63229100089443) (lf 3244349)) (node (lf 990878240020267148) (lf 47834057990151) (lf 1062978719843958954) (lf 3375473)) (node (lf 1044936280432230536) (lf 62128917192783) (lf 2007157) (lf 136349643374616))) (node (node (node (lf 43433863536651) (lf 126456320278586) (lf 43433863536651) (lf 43433863536651)) (lf 133053122240658) (lf 136903762043033) (lf 3277079)) (node (node (lf 118209782145171) (lf 138555109113976) (lf 118209782145171) (lf 118209782145171)) (lf 35738222026797) (lf 1612345848116297798) (lf 3293511)) (node (lf 4362330129) (lf 7047094345) (lf 139104127639757) (lf 3449251)) (node (lf 128655344124075) (lf 47834460741651) (lf 138554908754132) (lf 133051376877596))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214255646) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315234859) (lf 133605092925651) (lf 66527500640313)) (node (node (lf 81605370651179753903570950) (lf 138550948364346) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 7852204085) (lf 1117012018828214424) (lf 3293467)) (node (lf 963870385950048390) (lf 33539064438813) (lf 128108608643271) (lf 3440975)) (node (lf 6509797401) (lf 14564335817) (lf 138554573168844) (lf 3375485))) (node (node (node (lf 13355835527) (lf 12482723875) (lf 13355835527) (lf 13355835527)) (lf 792729753094504590) (lf 16443416787) (lf 68727329235005)) (node (node (lf 7674638247921714299016) (lf 15704342595) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101167352135830) (lf 68725987057693) (lf 3309867)) (node (lf 32437673631771) (lf 4362575929) (lf 132506789404873) (lf 3244381)) (node (lf 56628540203047) (lf 5436448843) (lf 132507192107241) (lf 102264245534736))) (node (node (node (lf 5033287691) (lf 11677728814) (lf 5033287691) (lf 5033287691)) (lf 11216124835161333661712) (lf 12617996332616565440534) (lf 1949918)) (node (node (lf 12013756563) (lf 131955757547606) (lf 12013756563) (lf 12013756563)) (lf 12416639129) (lf 6376054815) (lf 3424567)) (node (lf 6241361947) (lf 696397) (lf 131407546245347) (lf 3309929)) (node (lf 1035927981531652230) (lf 8707854109071898132620) (lf 1666395641519816754) (lf 100065759117336))) (node (node (node (lf 112710479093899) (lf 128655075131446) (lf 112710479093899) (lf 112710479093899)) (lf 63225878470707) (lf 66526963769431) (lf 3285391)) (node (node (lf 30238650327047) (lf 136354877866086) (lf 30238650327047) (lf 30238650327047)) (lf 103916399648939) (lf 15705358563) (lf 3375425)) (node (lf 2080595983) (lf 127008023060679) (lf 68726792478797) (lf 3539313)) (node (lf 32438747488267) (lf 62128917192721) (lf 68727597867093) (lf 100066027552796)))) (node (node (node (node (lf 9799024774) (lf 639006) (lf 9799024774) (lf 9799024774)) (lf 1433647) (lf 14430134419) (lf 13872528070709319761976)) (node (node (lf 95667176464522) (lf 12885688384) (lf 95667176464522) (lf 95667176464522)) (lf 31339772796967) (lf 14967005387) (lf 3293473)) (node (lf 101715094462613) (lf 68723839311917) (lf 1044962122311188646) (lf 3211601)) (node (lf 4362280977) (lf 15638012041) (lf 16040943847) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 786467) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1071952929991475342) (lf 14564368533) (lf 14020102025498287898684)) (node (node (lf 1204243) (lf 786510) (lf 1204243) (lf 1204243)) (lf 1515577) (lf 14832803997) (lf 3457327)) (node (lf 32437673615371) (lf 106115557171377) (lf 15638257865) (lf 3490145)) (node (lf 10847144907794593103878) (lf 7315529805) (lf 1085498367919587536) (lf 117657408552976))) (node (node (node (lf 9597722763) (lf 131953073193006) (lf 9597722763) (lf 9597722763)) (lf 106114751783057) (lf 119311441649815) (lf 8658067521)) (node (node (lf 1220629) (lf 827488) (lf 1220629) (lf 1220629)) (lf 16711688377) (lf 6510321753) (lf 3211577)) (node (lf 103914386186389) (lf 1745101) (lf 130307900137643) (lf 3457387)) (node (lf 1908903) (lf 12322848423588720590862) (lf 134706483716275) (lf 10201186328))) (node (node (node (lf 1171471) (lf 138550679928886) (lf 1171471) (lf 1171471)) (lf 92487031319405306755432466) (lf 66526963769429) (lf 3449251)) (node (node (lf 84022336846697872777953286) (lf 136355146301546) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103366643826858) (lf 860261) (lf 3178821)) (node (lf 2080612377) (lf 126458200129735) (lf 68727060930605) (lf 3539315)) (node (lf 90067113590792198824411146) (lf 132505178546321) (lf 112434676557187076642734132) (lf 10469621788)))) (node (node (node (node (lf 4764852231) (lf 15435874334) (lf 4764852231) (lf 4764852231)) (lf 1360113478899417126) (lf 1744981) (lf 136904835801273)) (node (node (lf 3288473615) (lf 131954281152576) (lf 3288473615) (lf 3288473615)) (lf 1396146674501828630) (lf 122060556353690) (lf 3260709)) (node (lf 119307280490633) (lf 106115557187741) (lf 66528037642343) (lf 3277139)) (node (lf 10625612833327407104016) (lf 58829174300683) (lf 1974385) (lf 3506559))) (node (node (node (lf 10268844169) (lf 16241279011) (lf 10268844169) (lf 10268844169)) (lf 62125695688749) (lf 9003002018649834406036) (lf 139104127525053)) (node (node (lf 3422773267) (lf 16107044942) (lf 3422773267) (lf 3422773267)) (lf 66524816023607) (lf 139103053717661) (lf 3211569)) (node (lf 10537361555) (lf 12953551024) (lf 16712016073) (lf 3342691)) (node (lf 15503581351) (lf 15906480331) (lf 1085498367650955440) (lf 128652524994576))) (node (node (node (lf 11476787339) (lf 102266795671606) (lf 11476787339) (lf 11476787339)) (lf 16174817457) (lf 8191327264458147414166) (lf 8657969249)) (node (node (lf 1237015) (lf 16241279072) (lf 1237015) (lf 1237015)) (lf 33539064487979) (lf 8657838161) (lf 3440955)) (node (lf 121508719730837) (lf 56630151028807) (lf 1071986469458690250) (lf 3309933)) (node (lf 1515657) (lf 62127843434573) (lf 134156727763122) (lf 128653061865496))) (node (node (node (lf 43433863553039) (lf 117660227125306) (lf 43433863553039) (lf 43433863553039)) (lf 133603213598867) (lf 119311441764505) (lf 3383707)) (node (node (lf 100615582834823) (lf 138554572243056) (lf 100615582834823) (lf 100615582834823)) (lf 102816283967642) (lf 57731273482311) (lf 3293509)) (node (lf 2080579601) (lf 5436416071) (lf 110016824881924623227781164) (lf 3252619)) (node (lf 129204361715851) (lf 131955422724240) (lf 139104933028053) (lf 126454307012636)))) (node (node (node (node (lf 11208302727) (lf 16643981342) (lf 11208302727) (lf 11208302727)) (lf 97318524510375) (lf 6241853525) (lf 1121530463204868280)) (node (node (lf 114910844559503) (lf 639043) (lf 114910844559503) (lf 114910844559503)) (lf 101717107957911) (lf 1810525) (lf 3211559)) (node (lf 7969822186296669536392) (lf 138551351550138) (lf 13282160193960349040712) (lf 3424599)) (node (lf 811043) (lf 13758980235) (lf 13577380161132188991568) (lf 9663922192))) (node (node (node (lf 900803498022609030) (lf 105564793733166) (lf 900803498022609030) (lf 900803498022609030)) (lf 62126769446957) (lf 48934106488855) (lf 139104060407996)) (node (node (lf 12013707411) (lf 14362083414) (lf 12013707411) (lf 12013707411)) (lf 11511308769138242387992) (lf 6510338135) (lf 3309875)) (node (lf 12550627475) (lf 614467) (lf 1630362445917470794) (lf 3506535)) (node (lf 100617059360903) (lf 14027432077) (lf 64329148555315) (lf 138548129792016))) (node (node (node (lf 13624500363) (lf 117659958689846) (lf 13624500363) (lf 13624500363)) (lf 32439284441139) (lf 1777753) (lf 3187075)) (node (node (lf 47832447000599) (lf 16107044965) (lf 47832447000599) (lf 47832447000599)) (lf 1414163272303001642) (lf 106993846205060452603936802) (lf 3277117)) (node (lf 990895282651873428) (lf 56630151012359) (lf 1071985919098699946) (lf 3441009)) (node (lf 1400875) (lf 53331750412305) (lf 68727597867123) (lf 138548666662936))) (node (node (node (lf 25840603750407) (lf 128655343566906) (lf 25840603750407) (lf 25840603750407)) (lf 133053390676114) (lf 136903762026649) (lf 3293463)) (node (lf 118209782145159) (lf 35738222026781) (lf 1612345848116297766) (lf 3162443)) (node (lf 6509813777) (lf 14027399367) (lf 139104396091597) (lf 3506553)) (node (lf 128654538793098) (lf 63227757748243) (lf 138555110105300) (lf 136349911810076))))) (node (node (node (node (node (lf 1138823) (lf 12482723870) (lf 1138823) (lf 1138823)) (lf 4094042157) (lf 16309199059) (lf 13872528070710125199448)) (node (node (lf 96216999387275) (lf 12885450816) (lf 96216999387275) (lf 96216999387275)) (lf 7852236853) (lf 14967087315) (lf 3408159)) (node (lf 1253401) (lf 68723570860077) (lf 1071984270166999238) (lf 3457359)) (node (lf 4362313745) (lf 15638077641) (lf 16175194347) (lf 3391869))) (node (node (node (lf 11208417415) (lf 12885426211) (lf 11208417415) (lf 11208417415)) (lf 1071953480082866342) (lf 14295916693) (lf 14020102025498824900700)) (node (node (lf 936845489248256140) (lf 16107044931) (lf 936845489248256140) (lf 936845489248256140)) (lf 828762948696850582) (lf 12839366271999003951132) (lf 3359023)) (node (lf 32437539397651) (lf 4362575921) (lf 16175145191) (lf 3342685)) (node (lf 56628003266567) (lf 6241755211) (lf 132507192107217) (lf 105562780467216))) (node (node (node (lf 2885902347) (lf 11677769774) (lf 2885902347) (lf 2885902347)) (lf 12953460911) (lf 122610110882003) (lf 8658067577)) (node (node (lf 14161240211) (lf 133055269191766) (lf 14161240211) (lf 14161240211)) (lf 16711622839) (lf 6375989279) (lf 3473719)) (node (lf 51131384569883) (lf 11953940565911115726914) (lf 131407546245323) (lf 3342697)) (node (lf 1450151) (lf 44535523139655) (lf 1666395641519685682) (lf 102264782405656))) (node (node (node (lf 112710479126669) (lf 131953610063926) (lf 112710479126669) (lf 112710479126669)) (lf 63225610002451) (lf 53332287348761) (lf 3293443)) (node (node (lf 47830836371463) (lf 138553901154406) (lf 47830836371463) (lf 47830836371463)) (lf 103916399648923) (lf 16242229475) (lf 3440961)) (node (lf 2080563215) (lf 118210990497927) (lf 68726792478765) (lf 3359091)) (node (lf 58827831894059) (lf 101553310987325458780586000) (lf 68727597867061) (lf 102265050841116)))) (node (node (node (node (lf 1105927) (lf 14362001438) (lf 1105927) (lf 1105927)) (lf 26941189349415) (lf 133605092909203) (lf 136905641238745)) (node (node (lf 95667176464518) (lf 12885729344) (lf 95667176464518) (lf 95667176464518)) (lf 31339772796951) (lf 14966939803) (lf 3178789)) (node (lf 119307280507029) (lf 68723839311901) (lf 1071984270166769830) (lf 3244369)) (node (lf 6509764625) (lf 8560262142083443769480) (lf 16040943791) (lf 3408255))) (node (node (node (lf 84122371432583) (lf 15435874339) (lf 84122371432583) (lf 84122371432583)) (lf 1450033) (lf 16443482325) (lf 139104664527069)) (node (node (lf 1812127763) (lf 827470) (lf 1812127763) (lf 1812127763)) (lf 35737953558581) (lf 16980353229) (lf 3506479)) (node (lf 10404098780955983101962) (lf 106115490054320) (lf 136905372803273) (lf 3514795)) (node (lf 10847144912192639614982) (lf 7315628109) (lf 1085498367919587504) (lf 9664462864))) (node (node (node (lf 11476770955) (lf 133052584837166) (lf 11476770955) (lf 11476770955)) (lf 132504104607919) (lf 118211661586583) (lf 8658034801)) (node (node (lf 86321931657363) (lf 15435874400) (lf 86321931657363) (lf 86321931657363)) (lf 136902151184537) (lf 6510321745) (lf 3277113)) (node (lf 103914386186381) (lf 14228750536) (lf 131407411962059) (lf 3506539)) (node (lf 1515697) (lf 12322848423038629232654) (lf 134706483585203) (lf 117657945423896))) (node (node (node (lf 25839664226315) (lf 105565599039546) (lf 25839664226315) (lf 25839664226315)) (lf 102816619585683) (lf 66526963769417) (lf 3482023)) (node (node (lf 84023517438318590189256710) (lf 138554169589866) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366643826842) (lf 893029) (lf 3195205)) (node (lf 2080612369) (lf 117661167575174) (lf 68726792233005) (lf 3277173)) (node (lf 90068884532266470469812234) (lf 131955422757064) (lf 139104933028083) (lf 117658213859356)))) (node (node (node (node (lf 2617434119) (lf 15704342558) (lf 2617434119) (lf 2617434119)) (lf 1360113478899417102) (lf 5973385299) (lf 136905574121688)) (node (node (lf 5435957263) (lf 133053792796736) (lf 5435957263) (lf 5435957263)) (lf 1396146674501730326) (lf 122060556288154) (lf 3309861)) (node (lf 828746454143238280) (lf 139101174472891) (lf 62129454243913) (lf 3293523)) (node (lf 319523) (lf 12175202411205714526218) (lf 70926084186217) (lf 3539327))) (node (node (node (lf 110511187435657) (lf 16912449571) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622097) (lf 1761367) (lf 139104597410012)) (node (node (lf 5570256915) (lf 16241279054) (lf 5570256915) (lf 5570256915)) (lf 66524279136281) (lf 139103053652125) (lf 3244337)) (node (lf 102814874558603) (lf 12953518256) (lf 1925227) (lf 3359079)) (node (lf 12282290311) (lf 13758980237) (lf 1085497268139327664) (lf 131951059927056))) (node (node (node (lf 13624270987) (lf 105565330604086) (lf 13624270987) (lf 13624270987)) (lf 16174686353) (lf 999917878962176150) (lf 8657969217)) (node (node (lf 30238247673875) (lf 16643981408) (lf 30238247673875) (lf 30238247673875)) (lf 33539064487963) (lf 106390194929471084095537232) (lf 3473723)) (node (lf 121508719730829) (lf 56630687899719) (lf 1071986469458690218) (lf 3342701)) (node (lf 1908921) (lf 53331750412361) (lf 1099011914909499570) (lf 131951596797976))) (node (node (node (lf 25840603750411) (lf 12483035194) (lf 25840603750411) (lf 25840603750411)) (lf 102266796662930) (lf 136903762043081) (lf 3211535)) (node (node (lf 118207768879239) (lf 136355683172466) (lf 118207768879239) (lf 118207768879239)) (lf 1548349) (lf 57731273482279) (lf 3342661)) (node (lf 4362330137) (lf 7047028807) (lf 139104396091627) (lf 3375481)) (node (lf 129205167022219) (lf 1728595) (lf 138555110105330) (lf 128653330300956)))) (node (node (node (node (lf 13355786375) (lf 16912449566) (lf 13355786375) (lf 13355786375)) (lf 96218744414351) (lf 7852499029) (lf 136904768684216)) (node (node (lf 114910844559501) (lf 14362001475) (lf 114910844559501) (lf 114910844559501)) (lf 100617327796375) (lf 68725987057749) (lf 3309863)) (node (lf 972878684850667656) (lf 138551150198940) (lf 13282196222757368004680) (lf 3473751)) (node (lf 1315106070263595042) (lf 15772246155) (lf 13577380161132188991536) (lf 9663963152))) (node (node (node (lf 1138699) (lf 11677491246) (lf 1138699) (lf 1138699)) (lf 62126769446929) (lf 12617996333166656897094) (lf 1139544861982818492)) (node (node (lf 10403111059) (lf 14362124374) (lf 10403111059) (lf 10403111059)) (lf 12953526455) (lf 6510338127) (lf 3424565)) (node (lf 12550627467) (lf 680003) (lf 1630362445917470762) (lf 3539303)) (node (lf 127005875364007) (lf 15906611405) (lf 64329148424243) (lf 85772107743256))) (node (node (node (lf 7453250302387237781643) (lf 12214599734) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225610018867) (lf 53332287348821) (lf 3195139)) (node (node (lf 30238650327059) (lf 128658296356966) (lf 30238650327059) (lf 30238650327059)) (lf 1414163272303001626) (lf 106994141352965631956762658) (lf 3309885)) (node (lf 990895282651873420) (lf 56630687883271) (lf 1941613) (lf 3457393)) (node (lf 32438747504683) (lf 62127843434513) (lf 66528306159701) (lf 10469228572))) (node (node (node (lf 43432789794823) (lf 131953878499386) (lf 43432789794823) (lf 43432789794823)) (lf 3825639475) (lf 136903761928345) (lf 3162395)) (node (lf 819738705199775878) (lf 68723839311931) (lf 1612345848116068390) (lf 3244363)) (node (lf 6510092319) (lf 14564270279) (lf 138554573168874) (lf 3539321)) (node (lf 128655344099466) (lf 12470386349580669698066) (lf 2039929) (lf 138548935098396))))) (node (node (node (node (node (lf 1204359) (lf 12885426206) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 14295916691) (lf 13872528070710125199416)) (node (node (lf 96216999387271) (lf 12885540928) (lf 96216999387271) (lf 96216999387271)) (lf 93091568025198314593337364) (lf 14832787659) (lf 3490079)) (node (lf 3825410071) (lf 68723570860061) (lf 1071984270166999206) (lf 3490127)) (node (lf 6509797393) (lf 15638143177) (lf 16175194343) (lf 3416479))) (node (node (node (lf 13355901063) (lf 639011) (lf 13355901063) (lf 13355901063)) (lf 1071953480082866318) (lf 14832836821) (lf 14020102025498824900668)) (node (node (lf 936845489248256136) (lf 16241279043) (lf 936845489248256136) (lf 936845489248256136)) (lf 101167352037526) (lf 12839492372788570325020) (lf 3408175)) (node (lf 32437539397643) (lf 4362543153) (lf 136904835915977) (lf 3318163)) (node (lf 56628540137479) (lf 7315497035) (lf 132507192107185) (lf 9664225296))) (node (node (node (lf 5033385995) (lf 126455514972206) (lf 5033385995) (lf 5033385995)) (lf 11879702673) (lf 119311441748119) (lf 8658067569)) (node (node (lf 14161436819) (lf 136353804124246) (lf 14161436819) (lf 14161436819)) (lf 136901614297241) (lf 1827031) (lf 3506487)) (node (lf 6241624093) (lf 1679561) (lf 131407546245291) (lf 3391851)) (node (lf 1515687) (lf 12322848423588720623686) (lf 1666395090623021106) (lf 105563317338136))) (node (node (node (lf 112159850864778) (lf 133053121708086) (lf 112159850864778) (lf 112159850864778)) (lf 63225878437907) (lf 66526426882121) (lf 3326211)) (node (node (lf 47832447049751) (lf 131957099724906) (lf 47832447049751) (lf 47832447049751)) (lf 103916399583387) (lf 16242262243) (lf 3522881)) (node (lf 17044242358287) (lf 127007083520135) (lf 59930564993069) (lf 3391859)) (node (lf 58827026554891) (lf 101553901350691461164236816) (lf 112434528969722038816768052) (lf 105563585773596)))) (node (node (node (node (lf 1543626759) (lf 786462) (lf 1543626759) (lf 1543626759)) (lf 26941189316623) (lf 16309182611) (lf 136905641238713)) (node (node (lf 95667109314694) (lf 126456722931776) (lf 95667109314694) (lf 95667109314694)) (lf 30239992635415) (lf 14161633435) (lf 3195173)) (node (lf 101715094462601) (lf 95507501207548606221221916) (lf 1071983720075411622) (lf 3342673)) (node (lf 6510092313) (lf 1663051) (lf 16040911023) (lf 3441023))) (node (node (node (lf 10268778631) (lf 15704342563) (lf 10268778631) (lf 10268778631)) (lf 35737416622125) (lf 14832803989) (lf 139104664527037)) (node (node (lf 3422740499) (lf 15435874382) (lf 3422740499) (lf 3422740499)) (lf 31339772813337) (lf 14832738461) (lf 3522863)) (node (lf 10404224881745549475850) (lf 106115490054320) (lf 16712081641) (lf 3162467)) (node (lf 12282355879) (lf 14027432139) (lf 8892402629997261095088) (lf 9664503824))) (node (node (node (lf 13624254603) (lf 136351119769646) (lf 13624254603) (lf 13624254603)) (lf 132503030849681) (lf 122609976533143) (lf 8658034785)) (node (node (lf 117108525703317) (lf 15704342624) (lf 117108525703317) (lf 117108525703317)) (lf 16711622809) (lf 6510288977) (lf 3309881)) (node (lf 103914386137229) (lf 1630279) (lf 131407411962027) (lf 3539307)) (node (lf 1450121) (lf 1712209) (lf 134156727894226) (lf 10201333784))) (node (node (node (lf 25840603766799) (lf 12482797626) (lf 25840603766799) (lf 25840603766799)) (lf 133603213631667) (lf 66526963769369) (lf 3514795)) (node (node (lf 100615582834835) (lf 133057014022256) (lf 100615582834835) (lf 100615582834835)) (lf 103366643761306) (lf 958565) (lf 3227973)) (node (lf 4362330141) (lf 126457260597382) (lf 110016382146554406048989228) (lf 3309941)) (node (lf 102816082649227) (lf 114912656949392) (lf 136905641320661) (lf 10469769244)))) (node (node (node (node (lf 4764917767) (lf 16107044894) (lf 4764917767) (lf 4764917767)) (lf 1360113478899384334) (lf 6241820755) (lf 136905574121656)) (node (node (lf 97316511015053) (lf 136352327729216) (lf 97316511015053) (lf 97316511015053)) (lf 1396146124410372118) (lf 120960373571738) (lf 3326245)) (node (lf 972861642219094152) (lf 139100906021021) (lf 66527500755017) (lf 3342675)) (node (lf 352291) (lf 12175328511995280900106) (lf 62129722695761) (lf 83572547584016))) (node (node (node (lf 13490069641) (lf 100067235512366) (lf 13490069641) (lf 13490069641)) (lf 62126769446959) (lf 48934106587207) (lf 139104597409980)) (node (node (lf 5570453523) (lf 16643981390) (lf 5570453523) (lf 5570453523)) (lf 66524816023605) (lf 1135028616360984732) (lf 3162419)) (node (lf 10537361547) (lf 106115490054320) (lf 59930564976683) (lf 3424615)) (node (lf 15503646887) (lf 14832771277) (lf 1990771) (lf 133050571571216))) (node (node (node (lf 11476885643) (lf 12214362166) (lf 11476885643) (lf 11476885643)) (lf 132504104607889) (lf 999917878962077846) (lf 8657838145)) (node (node (lf 30238650343447) (lf 16912449632) (lf 30238650343447) (lf 30238650343447)) (lf 33539064422427) (lf 1859683) (lf 3522875)) (node (lf 846763051944411276) (lf 56630687948871) (lf 1071986469458493610) (lf 3285391)) (node (lf 1908873) (lf 62127843434569) (lf 133605831098546) (lf 133051108442136))) (node (node (node (lf 43432789794827) (lf 12483076154) (lf 43432789794827) (lf 43432789794827)) (lf 133053390700723) (lf 119311441666201) (lf 3211543)) (node (node (lf 118209782161559) (lf 138554706460786) (lf 118209782161559) (lf 118209782161559)) (lf 35738222026805) (lf 57731273252903) (lf 3211591)) (node (lf 6509813785) (lf 5973352521) (lf 132507057873101) (lf 3424633)) (node (lf 102266259726474) (lf 63227757764691) (lf 136355885498580) (lf 131951865233436)))) (node (node (node (node (lf 10134610055) (lf 11677319203) (lf 10134610055) (lf 10134610055)) (lf 131403384971431) (lf 14564368595) (lf 2072701)) (node (node (lf 792713258540826760) (lf 786499) (lf 792713258540826760) (lf 792713258540826760)) (lf 828762948696850582) (lf 53332555767837) (lf 3162411)) (node (lf 972878684850651272) (lf 138551351550108) (lf 13282196226605860028488) (lf 3490135)) (node (lf 1368103) (lf 128656552321162) (lf 13577380161132188794928) (lf 95667175669776))) (node (node (node (lf 1812062219) (lf 11677581358) (lf 1812062219) (lf 1812062219)) (lf 11215908654132681342992) (lf 12617996333166656897046) (lf 25636634718)) (node (node (lf 12013723795) (lf 126458199326806) (lf 12013723795) (lf 12013723795)) (lf 106115288719513) (lf 6510338079) (lf 3359031)) (node (lf 1286173) (lf 811075) (lf 1630362445917274154) (lf 3178857)) (node (lf 127005338427527) (lf 14832738445) (lf 63228563054643) (lf 10200793112))) (node (node (node (lf 86321394720907) (lf 12214640694) (lf 86321394720907) (lf 86321394720907)) (lf 63225878454323) (lf 66526426882133) (lf 3227907)) (node (node (lf 47830836371475) (lf 131956831289446) (lf 47830836371475) (lf 47830836371475)) (lf 1414163272302936090) (lf 106994141370980030466244642) (lf 3326269)) (node (lf 990895282651824268) (lf 98531217785703672605851654) (lf 68727060930667) (lf 3482023)) (node (lf 58827026571307) (lf 62128917192781) (lf 66528306159669) (lf 10469269532))) (node (node (node (lf 43433863536647) (lf 133053390143546) (lf 43433863536647) (lf 43433863536647)) (lf 4094074931) (lf 1117012018962530504) (lf 3244315)) (node (lf 963853893275631750) (lf 33539064504349) (lf 1612345298024710182) (lf 3342667)) (node (lf 1946361873) (lf 15638012103) (lf 131957302051020) (lf 3187075)) (node (lf 3288703019) (lf 12470512450370236071954) (lf 66528306077785) (lf 286750))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210a47dc40908a1 0x15c247ec7ad0472 0x8f441d48ff89da 0x8dc3d249018472) (w 0xf1a480c9010f3e 0x13e2481c3d9097a 0x13ea482c339067e 0xd32483c1950336)) (q (w 0x1bc10a49098706 0x24363c587349217 0x1cdc487c7790d51 0x233428988d49223) (w 0x245602980889227 0x1dda373c6710dcd 0x1b9637289178ef2 0x1d6e3bb87790eb5))) (q (q (w 0xd323bbc4e10a09 0x1e2c352491988ee 0x246e28986048d4b 0x247633987890c7d) (w 0x1ca248fc78b0ee9 0x1e2c3c449218f16 0x249631f87291247 0x13e4493c90d0ee9)) (q (w 0x1e6a494c5131236 0x1ce2495c81707c6 0x24be27f892d8cda 0x18fc491c9230ee9) (w 0x24ce48f86be9263 0x242249ac2ab0545 0x1e2c3ac4937875e 0x1a2249dc7891273)))) (q (q (q (w 0x1dcc3a846898ce2 0x15c61a285710dde 0x84a49ec1f10455 0x6ec153493f8346) (w 0x1a943ac494181e6 0x251613782ea9287 0x20124a3c7930c7d 0xa8a4a4c80103e2)) (q (w 0x3d422b494b81a6 0x253e0f28214929b 0x1eb24a8c801100a 0x2a4a9c17d02f2) (w 0x1dfc35b495584e6 0x9a60ce82690d1a 0xca235bc2b30521 0xc04313495785fa))) (q (q (w 0x115a4acc6450bca 0x1cd24adc37b0706 0x15d42d5495d9272 0x25863b986ee92bf) (w 0x129625283450e46 0x18724b1c1bd0a0d 0xc4c441496588f2 0xc5c43649679132)) (q (w 0x1e0a4b3c9670632 0xb0c08a46738ce6 0x201c18c881c92d3 0x25b6396872a92d7) (w 0x1e444b7c75f0e09 0xa5a4b8c63f0796 0x94c19a497385b2 0x25de32b880692eb))))) (q (q (q (q (w 0x195c3e74979901e 0x1cb4383497b8f8e 0x1b0a4bec6ad0e0f 0x4dc005466b8cd6) (w 0x1b424c0c13312ff 0x1a1634289838f0e 0x261643a831711ad 0x261e436865710e9)) (q (w 0x1bd24c4c64b11ad 0x262e34b83450cd2 0x24624c6c78f0c7d 0x19b4355491988e6) (w 0x12f426088ba931f 0x210425d88429323 0x202c26188a89327 0x1e2c35f49919322))) (q (q (w 0x24ce49982948d7f 0x1b1a4cac25905b9 0x1de438d49978cde 0x266e3c587189333) (w 0x1e424cec0bd0205 0x18fc355899f8ebe 0x1aba4d0c2170d57 0x266438146af8ce2)) (q (w 0x26960de82a89347 0x1ca24d3c4ad0699 0x1e1c3c249a99336 0x19be33786869357) (w 0x217444582b311a9 0x1b2c3c0868e8d0f 0x198c35c49ad833a 0xd12331c69304d6)))) (q (q (q (w 0x19a434b46b98dd6 0x3042494669833a 0x26be2f686188d2f 0x18724d8c13d05dd) (w 0x15c17549b38396 0x102c22a49b585da 0x26e60f88224936f 0xcba4ddc9990881)) (q (w 0x17b42e849bd849a 0x27062708554937f 0x18524e1c78b0e01 0x148445f49c58bda) (w 0x191446a49c79186 0x193c40d49c98c92 0x194c46a49cb901e 0x15ec2d849cd8c9a))) (q (q (w 0x222c3278896939f 0x195c32888d493a3 0x193c43449d193a2 0x243c36149d390ba) (w 0x10bc0a980d08d87 0x20fc2628800921f 0xbf417d87fc93ab 0x275e28984fc85f7)) (q (w 0x276640c84d91029 0x5624edc4d9119d 0x193c47149dd895e 0x7bc11349df919a) (w 0x278e0e585b293c3 0x21e440981230fe5 0x279e396879293cb 0x2734468864f11e1)))))) (q (q (q (q (q (w 0x3bc13682a2939b 0xe0c1c385b293d3 0x1d76336875c93d7 0x27b64208463109d) (w 0x203a4f7c3b90b05 0x131445549f180de 0x250c2ce44c5901e 0x27d63bc876893e7)) (q (w 0x27de0268053013d 0x16024fcc55d0b59 0x16cc2d689fb8772 0x202a4ffc1d513fb) (w 0x12fe26284bf097a 0x1d92262c4010699 0x7541c646738ce6 0x28063ba860a8ecb))) (q (q (w 0x1962361c6c30431 0xc3468a038efe 0x77c0f38a05833a 0x28262888606940f) (w 0x1822505c5dd0c11 0x176c40d4a0d88de 0x28463c38766941f 0x2242509c1e50431)) (q (w 0x207250ac8eb0566 0x19640014a0f941e 0x176431346598cb6 0x285e2ed85c48cb7) (w 0x1b4450cc7870d4d 0x22040f2884e8da3 0x19c633886d69437 0x13fa506c2b51419)))) (q (q (q (w 0x128c3124a1d8346 0x19b633686c4943f 0x288602b80590ab5 0x288e02980550ab5) (w 0x170a512c5750aa9 0x24e43804a278bb2 0x28a62ec86349273 0x28ae2ec82f50c71)) (q (w 0x201a516c5750c69 0x12a44d34a2f8566 0x852519c4911463 0x10a42fb49f393e6) (w 0x24640788452946b 0x28e6288838c946f 0x674388877f0d19 0x1d9e50c87669477))) (q (q (w 0x28f62e0855d1451 0x18e2244c48905dd 0x4ec2494a3f8bb2 0x1d2e3af874a9483) (w 0xb72336c66d0e71 0x1e1c3a34a4384c6 0x1042523c6c1148b 0x94404f4a498846)) (q (w 0x29362ae863a9497 0x1da63b487790e91 0x16aa527c67105b5 0x250c10a4a518a46) (w 0x14260cf85089287 0xa423a3ca190e8d 0x1dfc3884a198346 0x294e2ec86088e23))))) (q (q (q (q (w 0x1bea52ac51109f1 0xdfc0ec4a578efe 0x8d43da4a598702 0x296e10582371096) (w 0x1d6252ec55f0c55 0x102424c4a5f9336 0x298e2af859e94c3 0x181a532c7790e6d)) (q (w 0xa422c4a679266 0x109c1a64a69804a 0x247e48f870094d7 0x29b62d581d10b61) (w 0x29be21483890699 0xe7a538c3b3073d 0x11a43044a7380b2 0x223c26c889094eb))) (q (q (w 0x28f651e853a94ef 0x19b627e866d0529 0x186253cc5110c39 0x187253dc61503aa) (w 0x263c10a4a7d83a2 0x2a060e382a294ff 0x8b419a4a838552 0xc50186ea950b)) (q (w 0x16342714a03868a 0x9845024a878b1e 0x2a2e0d08a8984b6 0xcc2546c6310bf5) (w 0xd32547c333039a 0x9bc1544a91870a 0x2a5628886169527 0x67254bc26f05e5)))) (q (q (q (w 0x10a431a498b9316 0x2a6e33882dc9533 0x226201bc0370699 0xdb254ec6490cae) (w 0x1cb43b04a9f86fa 0x2a8620484548ec3 0x2a8e25683990929 0x173a4a6c9191299)) (q (w 0x10142498aa5885a 0x198e331819c954f 0x2aa61db83bf0145 0x124a4e0c58b1381) (w 0x175a555c4990762 0x248c3044aad84de 0x2abe2ed89238c7e 0x2ac61c2837b0a19))) (q (q (w 0x29ce2498a730921 0x16022e6c5cd0bed 0x17643024ab3877a 0x2ad628285cf0a22) (w 0x14ea55bc2530b59 0x14842d94ab98abe 0x1c3255ec6411577 0xf961f2834512c2)) (q (w 0x16ca0d4c1a909fd 0x5b43de470d8a22 0xaac30449618f2e 0x2b062bc8552957f) (w 0x17423b0c7610e55 0xf842cd4ac384de 0xe742ad4ac58a2a 0x265e4cb871e958f))))))) (q (q (q (q (q (q (w 0x15d44284ac98526 0x185c15582929597 0x1b1c39d84f90a22 0x2b36220871f0e5a) (w 0x1914565cacb1095 0x5c43f04acf8c9a 0x125c42188010956 0x194c3248aca95a3)) (q (w 0x17bc2388a7a9597 0x2b3606d8acc95a7 0x1f8256ac1771001 0x210c40081711302) (w 0x17c02e4ad195a2 0x2b660fa8a9695af 0x6dc56dc5250a0d 0x2b7e128833495bb))) (q (q (w 0x1f02570c3190661 0x2b2c4214ad595aa 0x2b8e0bb87c09597 0x1c7a572c39d15a1) (w 0x11044f3c63f13ce 0x2ba63c6863e95cf 0x1f84575c1711001 0x27b407389ba95db)) (q (w 0x21041ab863f0f1e 0x20dc25c8847098e 0x210c41f800b04e2 0x17bc4278acf1002) (w 0x2b442a485cf0bae 0x72c28749bb95ca 0xdb4577c50515cb 0x2b442a489bb098e)))) (q (q (q (w 0xb0456f49bb8c82 0x6340c7879f1076 0x2b3441b4ad19086 0x1f0441f835715a2) (w 0x96453d845b08f6 0x173c2e9884109ae 0x211c25c85ef15a6 0x6d416182a6959b)) (q (w 0x5dc3e08ad181e6 0x2bc6189833095a7 0x18fc3c287870f19 0xd123c3c6250f0b) (w 0x4643e046f58dea 0x20dc56988008f1b 0x2b9e0738ae695a7 0x12e44f68ad31002))) (q (q (w 0x2b4e41f884106ae 0x210a579c7830c4d 0x26ec56684c715a6 0x6e456d4acd908e) (w 0x173c2f88ad38b06 0x2bde1a584e115eb 0x26ec57b8acb1599 0x135c2ad49bb8c82)) (q (w 0x18fc4cf87389597 0x267e425851309f2 0x24863c4892109a9 0x25762cd895d09f1) (w 0x1c7a566c51307b2 0x7d44aa471f8e5a 0x9d400481f695ef 0x2bee1e783c695f3))))) (q (q (q (q (w 0xb8457ec6710f29 0xb2419a4aff8c7e 0x2c0e1b784509603 0x1e54364c6e90d91) (w 0x1152582c63f0526 0x181a583c451004e 0x150c3214b098556 0x26ec248842d0b9e)) (q (w 0x150c2a286428a87 0x1d7c38e45439376 0x1d8426a49bb8882 0x75419a47618b36) (w 0x2c3617481f69617 0x210a587c6c9052d 0x19244214b118ca6 0x2c0a58ac8511627))) (q (q (w 0x2943cf4b03960e 0x24e0358093045a 0x1ce258bc3d90b3d 0x34c27f845b1376) (w 0xa84151819f1366 0x15c5864739858a 0x13e24ddc5d70ab6 0x18fc288878f14ca)) (q (w 0x20dc1638617161b 0x29ec22d848115ce 0x200442586470b96 0x2c6626b88471082) (w 0x18744aec51112b9 0x116c23287c1059e 0x2c6439c883715ce 0x26ec26b8acd109e)))) (q (q (q (w 0x20fc400835707b2 0x190426388411086 0x157424884970972 0x212c32383bd0766) (w 0x15dc423857910a2 0x2be24ddc543069a 0x141c01481b715ee 0x156c2fd85290a0a)) (q (w 0x13842c585cf0bae 0xd341d985791376 0x297c21e45438a86 0x194c1ec83570b36) (w 0x1e36083878c9377 0x1c0c2cf80930795 0x1c6c3c587790eb2 0xf6425d843d0e32))) (q (q (w 0x187426f895c8127 0x1bcc39382cf0e62 0x119422e87c1068a 0xd5c049845b08c2) (w 0x207c41e883f07b2 0x157429a85b7108a 0x212c423854307ea 0x15e442886490742)) (q (w 0xd341dc83c10aee 0x150c2048841080a 0x26ec41f47199086 0x1c6442789ed0a26) (w 0xd3425d85771096 0x210c20484051082 0x211c2a183f50aba 0x1c6e49d863e8e33)))))) (q (q (q (q (q (w 0x13e249dc4050699 0x95c580495d8a26 0x20ec3cf87c114bf 0x2be60be817b02ee) (w 0x24ea58dc2bd0541 0x71c30e493b8aee 0x141a58ec5290a0e 0x2c862948b1f836e)) (q (w 0x17b41a6841f14f5 0x1bbc1a24b238af2 0xd3c29485048ddf 0x13841fa855d0126) (w 0x2c962a187190b16 0xf04592845b1639 0xd34421883f0772 0x150c20484051082))) (q (q (w 0x212c38c858b09c2 0x141c014836c964b 0x20fa594c505164f 0xd341dc83c10126) (w 0x1024202884113da 0x212c2a183f50aba 0x162c5928aef069e 0x24e421871909c2)) (q (w 0x24a38cc5210c29 0x2c52049c5431276 0x24c567884f1646 0xb0415340938a86) (w 0x24ee2f686348a87 0x2b3e00580f115a9 0x2c8e0ed838f0aad 0x1cb43c989d50c7d)))) (q (q (q (w 0xf6422d84d50e56 0x126c41f89d51606 0x212c1a683990922 0xb0441d47939086) (w 0x1e4e2638792964b 0xe6424884af15d9 0x24ea595c843069a 0x2cbe4288b2d9462)) (q (w 0x137c0d4801109fd 0x1bcc39387310d3a 0xf2c230845d068a 0x1ca439b870509aa) (w 0x1e443c587790ebe 0x207c41e87890f1e 0xf641ab84bb108a 0x1bec02183968353))) (q (q (w 0x1c143bf89030796 0x1e441a2875f0dd6 0x2b9c31f846108ba 0x26a426a46eb87b2) (w 0x20f437546fb8882 0x212c5888535108a 0x1ce2375c84706ae 0xbf4592473984de)) (q (w 0x2c640cf82df0542 0x1cdc24b84ff0242 0x1ba43bc849b0dae 0x18fc3ca878f0352) (w 0x1bac41b87391072 0x200426b81db06ae 0x210c2a98557107e 0xe8429a85b70732))))) (q (q (q (q (w 0x2c443c98841069a 0x12e442380931096 0x24c5978b2b0c82 0x1b5e37983448353) (w 0x1a5427c872706a6 0x17942e7819d09ae 0x1cec48d85d90bc6 0x15ac395872d0ef6)) (q (w 0x144c326876109aa 0xe64248435387b2 0x116c1a9849b0dd3 0x210c41f89d51606) (w 0x211c422881f107a 0x213c425834d0742 0x17ec2e746eb8352 0x264c4f683528de7))) (q (q (w 0x124424d8843107e 0x207c41e86eb0732 0xd341d08847108a 0x1bae0d4884f1096) (w 0x135448d849b1451 0x1cae32687290eea 0x1bac42883991465 0x81c2b846eb869a)) (q (w 0x1684236846b0e5b 0x20f43ac872b0b36 0x2144289864d108a 0x1cac31084d48e57) (w 0x24a439a878b0e52 0xd5c1ec84f9159a 0x154c41f89ed09ae 0x131c42083991086)))) (q (q (q (w 0x144c37584b90c82 0x212c0d4884f0c9a 0xe8442380930a6a 0xfa42d841a9869a) (w 0x1cae28f84f88dd7 0x11bc22a80f10f81 0x248431f473788b6 0x1dee0be88008e73)) (q (w 0x1e7a3c4c7910c7d 0x190a3c7c3e902f6 0x1e3c40047918b0a 0x6a42c28a6d1086) (w 0x1e7a0d4c093069a 0x5f40bd883b04ae 0x1e4e23d86188f1f 0x153453d84270921))) (q (q (w 0x26a609e84989243 0x190a514cafd0c7d 0x6a42f785cf1242 0x24ec2138a7a9243) (w 0x28ce2f78b1310a2 0xa4a571c47b15c5 0x2c3430a4afd81ce 0x20fc400835715c6)) (q (w 0x28cc26388411086 0x173c26b89210972 0x6a442380930bde 0x267e4cf88469243) (w 0x28ce481891f1235 0x110415580d30f19 0x1d7c3ba871d0c12 0xf1c38087050f16)))))))) (q (q (q (q (q (q (q (w 0x212c2c28a6d079e 0x21044f683571466 0x12441c7883f1606 0x211c490884f0126) (w 0x10b421884290bb2 0x264a382c8430352 0x6a421487051606 0x1d7e2b487608e0b)) (q (w 0x173c321854d0921 0x1d8638281a9084e 0x210c4f683d909a9 0x1e2c39484910936) (w 0x144c1ab84f90e6a 0x20fc581884b1082 0x213c42385850a9a 0x1c142e784d71242))) (q (q (w 0x33c219454d8ec2 0x1c1625486348867 0x1534321473590a2 0x28a416e454d93aa) (w 0xd4c1ec875e8ec3 0x188449443538a26 0xd4e1ab8353159a 0x1cd23afc64f1085)) (q (w 0x207c41e884b06a6 0x173c26b875f108a 0x18d44284735908e 0x24a657c88008f1b) (w 0x20fc42189ed0e6a 0x153442084b9109e 0x6a4490884f0ebe 0xe3c2a947358126)))) (q (q (q (w 0xd5c1a98a3309ae 0x264e494884a86a7 0x207c41e883f06a6 0x190425c8847108a) (w 0x17c4428884313da 0x153442087350bb2 0x24c0d4884f0ebe 0x1d7c2a684c71242)) (q (w 0xbb20d4c921109e 0x126c26a43538626 0x1cd61ab89028a9b 0x2ca44f685110c09) (w 0x2fc0054921909e 0x131c22a8b071453 0x1c043c587751242 0x212c1c7883f1206))) (q (q (w 0x1c0602d8aef069e 0x190c26385251651 0x210c21485ef0e02 0x27042eb85cf0bb2) (w 0x162c04984e10aa6 0xe641a647018352 0x162c2a987010f17 0x1c0604981a909c2)) (q (w 0x2142490c5210b55 0x193c324884f0bda 0x13842e787011086 0x9415041a98352) (w 0x2ec06847018546 0x29862638a609467 0x246a536c42d1519 0x13ac28d491b8c9a))))) (q (q (q (q (w 0x17a627785e88a37 0xe5a1b0c33906c1 0xcec1ca43978676 0x7b60cb81ec872b) (w 0x147a28ec4eb0a39 0x13bc2f5451f89d6 0x179e27785e68bd7 0x15ca135c19904d5)) (q (w 0x13b42b7457389da 0xffe19e83fe8adf 0x7aa1fec33d07f9 0x6540d641eb832e) (w 0x6ae0ca81aa835b 0x13721afc33906bd 0x66c26d44dd8336 0x137e0cd84de89b7))) (q (q (w 0x9a2506c64f1419 0x65c50342698332 0x1bee25d86fa940f 0xa332c6650005) (w 0x197400146678cce 0x197e32f80028cbb 0x672001c6610005 0x1a3c0ce46618d1a)) (q (w 0x1a3e348819c8d1b 0x672348c6930339 0x1af4143419d8d2a 0x1a4e3768344850f) (w 0x18fa1a2c6f10689 0x1de4143463f8f2a 0x1a563bf872e850f 0x1a6233ec77f0cf9)))) (q (q (q (w 0x1dfc34f46998efe 0x19763c0865c8d3f 0x1a4a346c7810d19 0x1dcc32f46938f02) (w 0x1a3e3b9868e8cbf 0xa35ec7730ddd 0x1d5c34840038eae 0xd163ab83448d23)) (q (w 0x1a0a33dc7270cf5 0x1c9c34546838e4e 0x1bb639386f88d17 0x1992377c7270e29) (w 0x1c9c36b46658e4e 0x1b7e37086de8daf 0x1372333c6e10ccd 0xcfc26d44dd867e))) (q (q (w 0x137e19f84de89b7 0x136a26ec4e909b9 0x13a426f44db89d2 0x173621185cc89bf) (w 0x2b9a370c64b12ad 0x13044dd46f18986 0x119c22f86d68df3 0x1c9e14d82748e2b)) (q (w 0x262a397c3bd0b61 0x145c4c5437786ee 0x1dce02b81fa8eaf 0x2406281fb05e5) (w 0x1dfe48e86e28ef3 0x2a923c0c71b0b3d 0x108c2eb47958842 0x161c32149578ba2)))))) (q (q (q (q (q (w 0x2ae43a587889377 0x19a2546c8491096 0x17bc38c4aa58616 0x13743338732959b) (w 0x2b9e02981fa95c7 0xcc257cc6670e2d 0x7844c54b0d8592 0x1e062af87809627)) (q (w 0x124a58cc1c50541 0x2cae0908b2587ea 0x154a597c2ab0661 0x108c31c4b318aba) (w 0x2cd618b86389667 0x10fa59bcaef108d 0x8144c54b3981b6 0x167c31389590a32))) (q (q (w 0x2cee3ac87830b36 0x252a59ec0210015 0x1b5c3a1494b84b2 0x2cfe33387448e87) (w 0x8242b786d70ea5 0x1a343a0851a9683 0x2c1c05e800a9687 0xd5c59b4b4588aa)) (q (w 0x1640054b37869e 0x2c1c2488493017a 0x2d262008b4788aa 0x28de51b80f50015) (w 0x262e2b585691315 0x166a4b8c35712e1 0x157c2cd4b4b8e36 0x2d3e2bf8634969b)))) (q (q (q (w 0x18d25a8c1210929 0xe3c2484b538be6 0x2d5e2908b2896ab 0x1e325acc5d90c31) (w 0x11623c6c5d90bb6 0x17dc31a4b5b8046 0x13842c58b3696bb 0xfd421e8357108e)) (q (w 0x4c1b04b378352 0x1ce61ec873886c3 0xd325afc51b0c09 0x18ec259c4b3096a) (w 0x8b4580883a96c3 0xf6428985a10ef6 0x2d960eb811c96c7 0x2a625b3c6690ea9))) (q (q (w 0x144c26d4a99884e 0x9fc14085c30c0e 0x15a436b8731033a 0x11ac31286290ad6) (w 0x27d448b89ab08da 0x176c4c68ae90e72 0x2dae2af862496d3 0x16b419b85111611)) (q (w 0x2c260be878f1076 0x2db63bd8b0d1075 0x14122b7c7510add 0xd8c2c38b6f8a46) (w 0x98c26b85c296e3 0x2dd612b833296e7 0x20ec3cf87e10632 0x2dde0c7818d0306))))) (q (q (q (q (w 0x14125bcc4db0b85 0x13845b84b7b86c6 0xdfc1bd85aa96fb 0x16c41c285ac96ff) (w 0x2e0e37787309703 0xd861e48361078d 0x20ea3bbc58b0eed 0x1e3c400477b8ef6)) (q (w 0x2e1627085528f1f 0xa0c2f44b878b16 0x100c2e74b898c16 0x2e243024b8b8be2) (w 0x2e3618c83369713 0x2e3e1d483a5078d 0x2e46320858514e5 0x16ac2d6825507dd))) (q (q (w 0x2d741a4834b1722 0x18d42ec86050a22 0x3c3334b91909e 0x2e4e1e583c70086) (w 0xffa5cac34f0a09 0x2e5e21e84410162 0x61c41d8a5f0f3d 0x297e5bb87c10312)) (q (w 0x10f422083fb1725 0x1c8c39286bd06a2 0x5944004725894e 0xffc5c9871696ef) (w 0x2e6621e84410162 0x2d7a5cdc3d506a2 0x2d725cec98d122e 0x2e465c886350846)))) (q (q (q (w 0x1d0634987411739 0x1c4c0d483710689 0x211421e8b9707ea 0x16b25cec84d107a) (w 0x189a3c7c5870f1e 0x6742b5859f040a 0x1cc426d85c304fa 0x2abc30285190dae)) (q (w 0x263448b89f50bb6 0x1e243ae8ae91356 0x166c3108604973f 0x2e741a787769743) (w 0x211429a8b9f109a 0x26344cc881f107a 0x8141874b9d908e 0x189c59d83270502))) (q (q (w 0x7aa59dc5db155e 0xe4c0ff819d12b2 0x2cec26e8a8d0a7a 0x2e74424855f0b3e) (w 0x247440f883d108a 0x1d7457489ab148a 0x144c398884b0f12 0x1af436b86a10db2)) (q (w 0x12745d085110a32 0x20f442284a30942 0x1e243ae898d122e 0x1e7a0f5c84b07b2) (w 0x6240c3883b15be 0xc9c5c6883a8d43 0xeb4546c59f045a 0x1a843f08725171b))))))) (q (q (q (q (q (q (w 0x207c41e88450556 0x1c925cec85107b2 0x207c41e884515d6 0x20dc0db850c8e4b) (w 0x2ddc21f85bd0526 0xe945c783c9069e 0x182c28887250b16 0x18fc3648b9d1246)) (q (w 0x1c1c4c689171332 0xf644a387890eba 0xaac08e87c0971f 0x10fc30580d3020e) (w 0xfd4288838b070e 0xd3c59b8ab50a0a 0x2e3c4268b9909c2 0x266440f883d0b16))) (q (q (w 0x251c383898d122e 0x24a40f5884b07b2 0x41e427884113da 0x14ec5bb85b9087d) (w 0x1c941d683a50792 0x26344cc8b9d1246 0x1d743838ae9148a 0xe2e1ec89470f12)) (q (w 0x129e35e8723094d 0x1a8635087e1171a 0x214441e88450556 0x211457584a68e47) (w 0xfd42e74725907a 0x14ec5bb84d7087e 0x1c941d683a50792 0x2e6c39189230bb2)))) (q (q (q (w 0x41c424838b109a 0x266440f883d108e 0x1c1c5748a45131a 0xf644a387890eba) (w 0x27b449481eb1096 0x2e62083c84f1082 0x246c4cf843d0b72 0x20f408384f106ae)) (q (w 0x27b4420884f103e 0x263448b899907b2 0x24a442589470e0e 0xaac570877a820f) (w 0x127c20e87e11246 0x24a40f58851020e 0x41e427884113da 0x170c2e080b707f9))) (q (q (w 0x10245be81a883d7 0xe6448c8b448717 0x131c2488493073a 0x15dc1cc85528e47) (w 0xda4534850c8e4b 0x124c1ce81330016 0x2d223bdc4c70922 0x15d45168b5d0852)) (q (w 0x15dc2624929898e 0x13162c3878f0ef6 0x124424a840b12fd 0x14141b4877b898e) (w 0xf1c1c784c509ce 0xdc41ea851106ea 0x16dc2ed87410c0a 0x263448b883d108a))))) (q (q (q (q (w 0x13c42c989470e0e 0x3d422c44c58b0e 0x2c24183690f1f 0xd2c1cd8133168a) (w 0x29cc2488493068e 0x131442684090716 0x41c263849b109e 0x128c3f0849d0942)) (q (w 0x131612b83348717 0xf2c1e38043072d 0x7ac27984d912ff 0x1ae437e8711099a) (w 0x176c30285170d7a 0x245c4fa883d108a 0x12844a38707131a 0xed4050499f893a))) (q (q (w 0xd3c3c787c094d3 0x2c26683c702ee 0xe3c02c81331002 0x126c20484910926) (w 0x1e3e25187e1098e 0xf541ec899f0e81 0x1274250883d108a 0x267c42347418bb6)) (q (w 0x213421a884f0716 0x41c4a387070f1e 0x1b6459d859e8717 0x14645cf86bd0abe) (w 0x1d041c5884b1236 0x1e3c42685db0c0a 0x211425184a1093a 0x10d4427881f107a)))) (q (q (q (w 0x263448b891d020e 0x251c3838ae91356 0x129a1c5c7890eba 0x14ec2ee839114be) (w 0x2dc442384d90b82 0xfd4200834d06e2 0x15ec42484e714e6 0x21145c8855d0aea)) (q (w 0x131c24d884f107a 0x263448b89f5020e 0xe2c4288ae9148a 0x146435046d98b6e) (w 0x211449186050556 0x1d744c68917107a 0xd82350c8510f12 0x8ec0ce85130dda))) (q (q (w 0x129c18c83a51076 0x167c28c8aeb0fc2 0x1e3431c855d0b36 0x211435085d90bbe) (w 0x1c1c24d881f107a 0xf6442887890eba 0x15745464361928e 0x282c5ae87e10556)) (q (w 0xf641b08413093e 0x213c2db86d91096 0x245c08384350936 0x21443c4875d131a) (w 0x16144af43618716 0x2b3c07a8ad48717 0xf1c1a78459093f 0x124c1c78059099a)))))) (q (q (q (q (q (w 0xd8442684090922 0x131c24d89470e0e 0xd8c4a64107820e 0xe641ce834d0016) (w 0x2dc41a64361898e 0x24a45ae84e70af6 0x16841d6872c8d43 0x14ea36cc5130b36)) (q (w 0x41a376c3ad074a 0x10245a341078996 0x1ce44c9472d898e 0x12c45764741820e) (w 0x1e3e33487448f1b 0x12de5308137096d 0x1f024afc4c70c85 0x18a417a846f16da))) (q (q (w 0x213457489ab0bb6 0xd1c1a484b69327 0x6a620481a9073a 0x18a42ae82f51611) (w 0x263448b88010c4a 0x12de2c38ae91356 0x18042e982591609 0x1e54379499f8bb2)) (q (w 0x6a44cf84b709c6 0x34c07b800b106e 0x1cb439b8455160e 0x41c30f89930812) (w 0x1f044f684c708b6 0x6a6427874108de 0x148c5c081c50a19 0x16144948a3106c6)))) (q (q (q (w 0xb9c0fb44b78aea 0x114a494c4930c76 0x24a45188b7f146e 0x121c5ae4453898e) (w 0xe641ce84530802 0x12dc27285530aaa 0x1a82229c5850aea 0x131c5b88a311692)) (q (w 0x7ac05b8af8896f 0x17fc0d385c10b86 0x20dc27c84ff007a 0x2c1c07b834f0016) (w 0x20f439b845508a2 0x11ac231845b103e 0x1a8623787c1098e 0x19841c885670a75))) (q (q (w 0xf433386590dea 0x3d441b800b04ca 0xd3c1ad845701ee 0x171c2ff85df09f2) (w 0x1a841fa840b0b82 0x116c40f883d108a 0x1f04263846b08da 0x12dc42384d908de)) (q (w 0x2ba453289f5148a 0x114c42484e7131a 0x1f044f6845b109a 0x2144427874108de) (w 0x1e34396435b8352 0x116c0d4885106b6 0x28c20d4c74113da 0x131c228872306c6))))) (q (q (q (q (w 0xd342888b7a86b7 0x154c2ae85790b36 0x1e345ae44538b16 0x17042ff859b0aba) (w 0x10041b0845309ae 0x116c1ad83f50816 0x2134427846f0f82 0x2d8c423435b93da)) (q (w 0x2da4428835b06c3 0x207c41e88450a6a 0x213c3a0846f0f82 0x1e243ae898d13ea) (w 0x6a442583d9020e 0x176c5b5435b909a 0x240c5188b548803 0x131c228834f06c6))) (q (q (w 0x12c402f815c88a7 0x1f843cf813d062a 0x5c40bd88391076 0x20dc400826302fa) (w 0x2bb225bc0f7093e 0x240c518838f0ef6 0x159e1a7836906c6 0x20dc58286010b89)) (q (w 0x115c06980f7096e 0x116c22983f50ace 0x11bc3e089ed098e 0x1c1c4c689f50e82) (w 0x21242008851128e 0x2ba44d5884d06b6 0x213c08381a91096 0x1d0423787c106c2)))) (q (q (q (w 0x212c3c4875d109e 0x4dc53041078352 0x240c0b8838f0fc2 0x114424f834f1002) (w 0x1c1c083840908aa 0x116c0d4884b128e 0x41e3a089ed098e 0x190a0d4c0f71541)) (q (w 0xe7424a435b8b16 0xcc0ec4361827a 0x4f41ce849688a7 0x143c1bf8506893f) (w 0x159e18a82ee896f 0xbca300c13905d9 0xe1c1c546a184f2 0x4d417747238706))) (q (q (w 0x32239bc1f50e5b 0x31420840c9819a 0x14445ca4741892a 0x174c09089948f1b) (w 0x166430347e18926 0x1de60638778903f 0x262a3b9c77305d9 0x18a4422c5e50bc6)) (q (w 0x160c2a949298c56 0x26562b4859a9327 0xfd42e2499f87a6 0xe7c24a49ed84b2) (w 0x104400480c51417 0x17644914a3794e6 0x2a3613782a094bf 0x47408f80b901a1))))))))) (q (q (q (q (q (q (q (q (w 0x41e083884281a3 0xb6a4fcc22d13f1 0x12ac1a64aa183b6 0xef42c14ab5895e) (w 0x295c35c4acf8aa6 0x1d0c28e4ad592fe 0x2bb649c859e95d7 0x28f257cc57b0c69)) (q (w 0x124c24a83f5071e 0x2c2613d82a8947b 0x2cde1fd80df0885 0x2cee23a84710699) (w 0x2d1624e845d09a9 0x2d1e282837d1651 0x2d2623e847b0699 0x1e7c3e082cd15bd))) (q (q (w 0x5f441d817b02ee 0x41e4008843020e 0x24223cfc2cd0669 0x12423e0c427076e) (w 0xb3419847418e82 0x2d562bc834c9213 0x124a5b1c2cd0c39 0xb3419b4b698266)) (q (w 0x2dc618c863a96db 0x9e2560c3991581 0x2dde17582ef0186 0x1bfa5bdc58b09c9) (w 0x27d42e04b7d8cce 0x2e3e26c8b8d931a 0xaa2598c38f1661 0xf3c55e4b9184da)))) (q (q (q (w 0x2e6e162861c972b 0x73430e4b9d8a52 0x15d42c2852f0b5a 0x2e86019811c973f) (w 0xe3c2ac4ba3859e 0x2e9e0138a9e974b 0x175a5d4c9f51319 0xecc2484bab881e)) (q (w 0x7041534bad877a 0xedc1a64baf81e6 0x2ece24d862a9763 0x10f25a6c3d91699) (w 0x2df41cb49e793ce 0x10c007834307f2 0x240c1e58b99087a 0x1bec39489c31336))) (q (q (w 0x24ea1a1c3d909aa 0x28c41fcc34d0af6 0xd3237dc5cf080a 0xd041af4b7d8aee) (w 0xc2e1858a048683 0x9041afc68d0d65 0x1ace2f9834c8483 0xd3259cc4651671)) (q (w 0x12525a9ca3116a6 0x2a6423f4bb5956a 0x18f25dbc5750e46 0x176c3144bb98b9a) (w 0x2ef611d86689777 0xcc25dfc5bd0525 0x1dbc2f34bc18582 0xec45354bc38dae))))) (q (q (q (q (w 0x2f1e1e784d4978b 0x2f2620680f908a9 0x12625e5c5ef0b9d 0xd325e6c40f0276) (w 0x1c8e2ba87231532 0x2f3e1a3834b08fd 0x2ada5e8c38708fd 0x17642e94bd38a4a)) (q (w 0x9ce13982f297ab 0x1dba5ebc6411639 0x7a42a0476f8dae 0x2da62078b6883d3) (w 0x2d725ecc7750c09 0x18725aec34b0af6 0x185a5edc529059e 0x15fa5eec529058a))) (q (q (w 0x25541764bdf8696 0x2f8e12c82a097c3 0xcba083c107107d 0xb2c30b8be58c5e) (w 0x1f0430a4be784a6 0x1c1c3a646158c6a 0x2fa633882de8e9b 0x16aa5f5c6c90529)) (q (w 0x16d25f6c34d077a 0x20ec297825317ce 0x212c327884f0cae 0x2fbe32488510ca6) (w 0xd345f8c41f14e5 0x2a6a5f9c57b0aea 0x170441b876b04c6 0x111c26c827b0546)))) (q (q (q (w 0x20e409083f50816 0x125424888471092 0xc542ec86110e82 0x161c2c2884d05ea) (w 0x24ec31d8635075e 0x2fcc5a98ab71532 0x2fbc1c187c10a5e 0x20ec427884b10a2)) (q (w 0x195c32786530c92 0x31c208476b820e 0x1dae3b58842906f 0x187241ccb15020d) (w 0x195c41d852f0596 0x41c329884b0ed6 0x1d7c42748479086 0x211e08388470ebf))) (q (q (w 0x41a424cbe7156d 0x14bc424484d9622 0x20ec32b88429093 0x213442588391092) (w 0x1d7c4238641020e 0x10a42fc4107820e 0x19a41cc6170ebf 0x1a1c3034067876a)) (q (w 0x94060800a908f 0x212e0f782ee9093 0x852426c17d1005 0x7c4179484f83b6) (w 0x2a6e270855a90a3 0x18aa588c77f0dc1 0x14644c54307860e 0x2d4e0598268962b)))))) (q (q (q (q (q (w 0x2f9e094812b0ccd 0x273a5f7c22f0cc1 0x8bc0ce49cf87d2 0x2fd609c82ee97e7) (w 0x2fde214841f0b9d 0xbba5fcc0870451 0x13845fb4bfb83e2 0x2ffe0fe822a97fb)) (q (w 0x300624a80c50921 0x124a601c1b30a0d 0x1dbc5c44c05883e 0x200c0bb885c8edf) (w 0x301e1288b009713 0x302618b813102b5 0x249e305892709f9 0xd325c2c5831709))) (q (q (w 0x162c5fe8b47070e 0x6cc1124c0b89c2 0xbbc06182ea981b 0x30460c387dc981f) (w 0x170a609ca310925 0x7944a14c1584c6 0xebc1f7494394c6 0xd342138492982f)) (q (w 0x306e14e82f29833 0x126424a84211761 0x307613a85d69763 0xdba60fc5650c4d) (w 0x308622c845506fa 0x10242eb4c238816 0x309e1008a04984b 0x3062614c4091839)))) (q (q (q (w 0x6f41534c199556 0x21d40f288ce9857 0x1b4636882da985b 0xa8a617c1f70ab5) (w 0x30c658481c704f6 0x1e8a619c1a51409 0x1a7c3304c358472 0x30de50885c48d3f)) (q (w 0xa4261cc6af0425 0x13a45024c3b84c6 0xe3c2a04c3d867e 0x31060d184da987f) (w 0x17e2621c585185d 0xef42ac46318c62 0x862622c399092a 0x8c28746d18da2))) (q (q (w 0xd8c60c4c478042 0x1672624c45908aa 0x12c424a4c4b8a22 0x10442108494989b) (w 0x67c5f14c4f9352 0x19c410982db17c7 0x10842084c518d5e 0x31560d188cc98a7)) (q (w 0x315e1a684051825 0xd242548b331825 0x316629085069667 0xb6a386c3cf0e19) (w 0x2df262dc25b0602 0x13642e14c5d93d6 0x31862f68ac298bf 0x18dc24382e30ab1))))) (q (q (q (q (w 0x18cc24444878c6a 0x156c32084948913 0x1514245864298c7 0x18e41728c628a8b) (w 0x121431c44898912 0x12242a382e30c86 0x31c13a84870a8a 0x12162f685d10b9e)) (q (w 0xece2aa83b30ab5 0x121e32a823713e5 0x222c44386f9111d 0x205a243c4871112) (w 0x122646887f702e2 0x151603980810f35 0x1514405806f0f51 0x55c24484870a8f))) (q (q (w 0x2a4045802b021a 0xf04049848106d6 0x190c2a984450aba 0xd34288845b07ea) (w 0x75c0e585cf17ee 0x1252049c38703a2 0x2754083436b9552 0x1ac1b58546890f)) (q (w 0x27561ab83ca86d7 0x74424a83bf0151 0x2fdc1c3834d03ae 0xf8c1ec87a8877f) (w 0x16824f9ca9d0b42 0x1eb43238aa987ba 0x1d644f988d71156 0xefc48082150d4a)))) (q (q (q (w 0x744243836b0a22 0x2fdc1c3834d03ae 0x39c53088c2877f 0x864354866b052e) (w 0x219440b88df0346 0x964243836b077e 0x75c5fb834d0ba2 0x24c320838703a2)) (q (w 0x2bdc171832f0732 0x76c0f881f505d2 0x2fdc1a68613090a 0x31c1c3827503a2) (w 0x2172049c5d10b9e 0x1904622436b98aa 0x2fdc1c3834d0766 0x27ce073843e877f))) (q (q (w 0x222c403817b0f49 0x202c37c880e988b 0x31144a9880d1026 0x15741e080a90912) (w 0xe6420481390ab2 0x75c288845b07ea 0x9d41df82e5065e 0x184c0e885d1018e)) (q (w 0x2fdc1c3834d0126 0xb3c24040938b9e 0xaa309c347077f 0x25bc1e6806b0202) (w 0x116c1ab843d0e3a 0x406040880c8057 0xa44362896f0792 0x230c45d81a307b2))))))) (q (q (q (q (q (q (w 0xaac015885b1082 0x36c5648b388057 0x233443087d10df3 0x265c59c4ac9917e) (w 0x22a43e581a30522 0xac455883f10b2 0x2c2c681c71592 0xe3c245839d0c86)) (q (w 0x31c15583f504b2 0x22ac37c87ca8057 0x1daa37cc8591152 0x128456a476b9432) (w 0x194c1ec8343168a 0x217c432885d10d6 0x1ca43b5882110ae 0x1c744cd86c912de))) (q (q (w 0x116c1ab843d0e42 0x22ec0bb880c8687 0x2b2437c83430f9a 0xac4c986410b1a) (w 0xdc41be847d0712 0x14d42048613077e 0xfd412c84850b6e 0x185c25f82ab17ee)) (q (w 0xae2e885cf0126 0x21f440b81230fed 0x11142948b468127 0xd0e2e7835b0b16) (w 0x122c2a983b907d9 0xefe1c185cf0c82 0x2ec42ac82e904e9 0x31c1f683990772)))) (q (q (q (w 0xefc2e885cf0706 0x185a015c3430056 0x14cc4f58343839a 0xac2c28725069a) (w 0x254c622402b97ee 0xac53d43bf8152 0x11161ec83c88057 0x16741ec8237110d)) (q (w 0x6243ee46138b36 0x20fe527863e8df3 0x204403499385fa 0x2bb44814a19910e) (w 0x156c2aa838f0aba 0x2252527c3d90ca6 0x2cf2564c7b70496 0x2bb6113822500a2))) (q (q (w 0x2bb259ec2ef181e 0x10b42fb4aed8276 0x17ea5fbc63b0c6e 0x892607c5d112ae) (w 0x12dc1b64c558b12 0x223c1ab888898c7 0x319e270850698cb 0x31a60e681c70449)) (q (w 0x45a635c34f0a1d 0x16242bf40318062 0x18e431b81fb077a 0x15fc2c481fa98db) (w 0x31b41a5842d0c76 0x7340e3822298df 0xf6c1f188b298e3 0x31d62ba85ac98e7))))) (q (q (q (q (w 0x19a463bc73309b9 0x1264555839e98f3 0x31f60dd82a898f7 0x23a263fc58b0a19) (w 0x161c2714c818bb6 0xd5c42c4c838b0a 0x29c1dd8068990b 0xef42bf4c87813e)) (q (w 0x15fe2c6893c877b 0xbb249ec1f10ab5 0x322609d8499018e 0x2052645c2cb0669) (w 0xef431c4c8d8abe 0x7c44fe43bd8c6e 0x3f2647cc550b12 0x2fe2648c455160e))) (q (q (w 0x7bc0058c938362 0x21c042800a992b 0x325664a8227192f 0x91c0d880870445) (w 0x7c01282289933 0xa8451486411937 0x28c431d4c9d854e 0x32860e58616993f)) (q (w 0x32842fc84291365 0xa041d483769947 0x189c312859b040a 0x12521bbc6470b3a) (w 0xfba652c39d026e 0xfca653c3490696 0x24721f8c3f1068e 0x14c0fe43f3897e)))) (q (q (q (w 0x31a4655c2291953 0x1672656c1cd038e 0x32c611b8caf8a26 0xf1a659c035022d) (w 0x2fd24d1c43d1346 0xc541974cb5862e 0x32e60e285b2996f 0xcde0e381c5066d)) (q (w 0x16b2528c58714a1 0x1e6a65dc5210b0e 0x201a0c2c7dd030a 0x32fe3df8cbd831e) (w 0x32fa660c18f0f7d 0x1874661c2cb059e 0x203a662c80f0a5e 0x6444034cc79986))) (q (q (w 0x16d412a82530f36 0x1f0466386170c5a 0x3316407852f198a 0x185a664c2cb196d) (w 0x3302661c52f1986 0x1be2665c57b1692 0x332c31d8ccd862e 0x27ac3208a369997)) (q (w 0x2ea42e14ccf869a 0x33146654ba993b2 0x33461298cb69997 0x330c3088ccb100e) (w 0x11444064cc3901e 0x17041a7835707ea 0x28444ec81a309fe 0x20044058813125a)))))) (q (q (q (q (q (w 0x16242c3878915d2 0x1872665c8190c82 0x330e2978cc3198e 0x200c40982631751) (w 0x139c0e382c50a0e 0x17642978b9f0c3a 0x330c40285ed1032 0x94c1658be49753)) (q (w 0x2ea432b8807156e 0x2ea653d84bf0a5e 0x17b416589771995 0x161453d861d0bb2) (w 0x2e6c40184bf1752 0x32f24bbc80f0a5e 0x203c5d4c6170596 0x18d42bd8b490f7e))) (q (q (w 0x15ec59d8cce97cb 0x200a65ec38b0b6a 0xb6c12c82630542 0xbd410a86a71306) (w 0x9540e2863b0a8e 0x79465e822d0b4e 0xe2c40a85891002 0x206430885f3100a)) (q (w 0x14f22d3cbe50bda 0x195c0f28ae9148a 0x203c400880713b2 0x9241298813097e) (w 0x16cc65c85070aba 0x17b427385a70b56 0x20141c5881517ca 0x16ae0c8880e8b4f)))) (q (q (q (w 0x954129879b100e 0x32e6165861697cb 0x1efc40785f31751 0x16b42bd8b49069a) (w 0x2ea62d3838317ca 0x11e45f2c18d0f7d 0xd341f4879b0e82 0x2a64407893b126e)) (q (w 0xe0c5d486410b4a 0x14bc4bb8cc30b4e 0x1abc39045a5998a 0x25de1f5834c8b4f) (w 0x2d2a5d4c1390925 0x14f25a5c6470abe 0xdf43bb4cbd83ca 0x246174cc3870e))) (q (q (w 0x2bdc0db81b304ea 0x3316270858b0bae 0x6cc13a80091885 0x2bdc2928507036e) (w 0x13842c5855b170a 0xdb42638c489887 0x7dc0d984b71893 0x2fc02d84e10b16)) (q (w 0x331e00380c70186 0x9d4665c1d5054d 0xd9c01480271652 0x162c663800b06d2) (w 0x32fa663c05b09c2 0x10c4197880f0236 0xd3460584050b9e 0x7540e884e10732))))) (q (q (q (q (w 0xd9c00e80271652 0x331c171895506d2 0x331e02d84e10b16 0x10361b4840d0015) (w 0x1e2c1b3840f0015 0x16c66385d712ae 0xe74005478b89c2 0x293a667c40f198f)) (q (w 0xcbc4078807046e 0x71c0e281b31002 0x1bcc2ba862f102e 0xd9c25b8ccf0b9e) (w 0x1554405834f0692 0x293e270858b0f16 0x1c06180bf1891 0x3124569800a9893))) (q (q (w 0xe7420285cf0be2 0x293c1a689570aaa 0x13842c5878b0766 0x255c5c58c428f17) (w 0x1bca527c4e10696 0xda42068a4f16aa 0x293e3c58b8709c2 0x2b4e1a5840515e9)) (q (w 0x1bf422f84670d79 0x270c4cd897f087a 0x1e6c1ee859b0eb2 0x19340e883f50146) (w 0xee42bc88170de6 0xd341d087250782 0x1444623801d15a6 0x20344c88b2906da)))) (q (q (q (w 0xd3c29a88111012 0x2e1c2ae881b1016 0x1af6270858b0f16 0x1af45308057149d) (w 0x13842c5878b0ab6 0x151c11680a28d7b 0x203a4cdc2190426 0x1e6c2a283cb07b6)) (q (w 0x1c1c0e280a38146 0x134400899b0d5a 0x202c1a78a2303e6 0xdec3c5855b03b6) (w 0x67c1b189910702 0x13842c586bd096e 0x30c31684968a8b 0x103c2e785d70de6))) (q (q (w 0xd241b385450016 0x13843c58b870d7a 0x1af61be8b1c8a8b 0x1e2e2a284e10b16) (w 0x1e2c4c8c5291651 0x1514270858b081a 0x141c0148cc48f17 0x1514270858b0a52)) (q (w 0x162c1a683b30732 0x1af427085450bde 0x1514270858b0f16 0x2c1b389908f17) (w 0x173c2e8840d018e 0x1514270858b0f16 0x162c5908484881b 0x2c842a2478b89c2)))))))) (q (q (q (q (q (q (q (w 0xd324c8c4e10b16 0x9d457b83b30d7a 0x14270858b0bde 0x26442a2840d0012) (w 0x151427089910056 0x28c4be899a8d7b 0x27bc40081c50392 0x202c0ed81f3009a)) (q (w 0x333c2ad40a3833e 0x175c20680050b16 0x28a4c8c4e10d7a 0x2e1c511834f097e) (w 0x2644294850700b6 0x13842a2878b081a 0x27ac58e40a38b16 0x7140518577069a))) (q (q (w 0x16c5c385290a0e 0x103435e89571322 0x28e270858b0a8a 0x1ddc270858b15c9) (w 0xecc2c140a38146 0x118c30e881a881b 0x193c47c454588b6 0x222a35ec9c911ae)) (q (w 0x1e223c5ca9d1312 0x1872497c4d9125e 0x11a43e749898582 0x119446a499188c6) (w 0x1f324c8c9910fb2 0x1efa4cdc8bb08de 0xaf419a49c988de 0x231a54ec245149f)))) (q (q (q (w 0x166a4cdc9911336 0x19cc3134ad38eb2 0x11441bf8b028ce7 0x2b96029822488a3) (w 0xa9c15080bf04f5 0x2bde2c6864295eb 0x2c0e158825b1609 0x2052572cae50451)) (q (w 0x254410a83c91646 0x1e6c405854707b6 0x2062590c4bf1002 0x2d564098b238146) (w 0x27f430b842918b9 0x72c1144b878c3a 0x14bc4fe4b8b83a2 0xbbc0f78a289887))) (q (q (w 0x163c3214c4985da 0x33164b7878898bb 0x12410a4cd38ca6 0x295c3c48397131e) (w 0x249419d8b450d72 0x16842cf84eb0ad2 0xf2c1a8871b0ca6 0x194c25e8cd30792)) (q (w 0xd44575492587b2 0x2bc2575c4eb0672 0x16ac3cd4cd3859a 0xc4c13a45ab92a6) (w 0x246a4a9c0bb1466 0x1e0449249319262 0x29342cf4cd587b2 0x247439c87590936))))) (q (q (q (q (w 0xf6c42c4cd787b2 0x336e069811c99b3 0x3376401817b10b9 0x19a318c42d0c61) (w 0x131c47d4067809e 0x1c962c2872491f7 0x3112490c5871241 0x161c5e94c458b56)) (q (w 0x1c162f8870497a7 0x2eea531c64714c5 0x191c52e4bbb8c8a 0x27ce26189f294bb) (w 0x31d2606c58f1819 0x3ec63e4c758b0a 0x2d1625d8b4498fb 0x30f2261c4c3166d))) (q (q (w 0x19346584b378336 0x2f0e2778bc2987b 0x2baa5a6c6531699 0x19344984aeb86ae) (w 0x2abe3228aae9263 0x262a39cc6530e71 0x13ac58a498b89da 0x21162768844962b)) (q (w 0x30ca309c6530c25 0x13ac3ab4c33832a 0x268e26089a28eaf 0x335a658c64719a9) (w 0x140464cd5897a 0x194c562408b8116 0x2b163248b44811b 0x2ce24cfc647133d)))) (q (q (q (w 0x12f42224b398976 0x10063268400888b 0x1ce25a2c58b1709 0x192c4c944bd897a) (w 0x250e32389428e73 0x32c236cc64d0db1 0x194c66a49938976 0xf6c03983ca970b)) (q (w 0x1ff225dc4bb06ae 0x2d6a658c8d702e2 0x13845934b5b803e 0x136427d47778eee) (w 0x32ae6558224964f 0xa9a66ac35709f9 0xd5c4054cd7803e 0x1a3436582b899bf))) (q (q (w 0x338e1ec880a99c3 0x23e2672c2ab0669 0x2332673c8e50a26 0x16c0fb4ce987b2) (w 0x14720fbc5550aa6 0x71457a478f8f1e 0x1eb41ee88aa99d7 0x144c30b881a99db)) (q (w 0x10342aa4cef8a22 0x238428988f4881b 0x237428988ea99e3 0x318e631850e99e7) (w 0x33d646285db1191 0x138a67bc4490901 0x9bc5468c0f036e 0x33ee3e0849299f3)))))) (q (q (q (q (q (w 0x17e267ec1c51519 0x176c4774cff8846 0x86c1974d0191e6 0x340e2ed88688437) (w 0x34161658245065d 0x8fa683c5130c0d 0x163459e423f86be 0xc4c5fa435f83e2)) (q (w 0x2c1e2048b0697eb 0x1252684c4c710b5 0xcc0534d0b8272 0x343e38f84429a1b) (w 0x61c688cadf0f35 0x3aa0c3c189100e 0x8aa33bc65d0cee 0x2dec2ac4d13810e))) (q (q (w 0x2f41794b7b8aae 0x345e01382a69a2b 0x9bc54680250545 0x346e5de86f49a33) (w 0x115422c837d14d5 0xdf61be84829a3b 0x120e22a8459084e 0x17da68fc3dd14c5)) (q (w 0x2f7e1de8bf717be 0x335a08dc0f30235 0xe0c30e4cd78042 0x15424a4d21870a) (w 0x349613785f89a47 0xbaa693c1bb0455 0x16345114d2984da 0x8e43cd4a238afe)))) (q (q (q (w 0x34b61ee880a9a57 0xa82697c38f0931 0x6dc1534d31837a 0x34d60db8c629a67) (w 0x1e1632287851775 0x20e44c44d37897e 0x34e641c8b9c9313 0x60c0c382c90f7d)) (q (w 0x2e620c3c3130fba 0x61c4074b9986ae 0x20640518814830f 0x185c3af861c9a77) (w 0x34fe16585291a7b 0x262c58a84670c09 0x98c1494d418c8a 0x19ce33985c29a87))) (q (q (w 0xa9a6a2c4c706d9 0x35261618d47835e 0x352e45781a310b1 0x136465e87690b85) (w 0x84a6a6c2630ed3 0x253a3b3c5c30ece 0x17b430b4d4f8d5e 0x354e1298c8a9aa3)) (q (w 0x68c65e8a470521 0xbaa523c26309b2 0x10643a14d55862a 0x170c1ba851f074e) (w 0x13ec27f85410b8e 0x24b426c81e5148e 0x1b0450886c50e96 0x1b060d182630522))))) (q (q (q (q (w 0x1f323a1c5851449 0x19b2523c0e701ae 0x36442d466d8346 0x1eb206cca470f86) (w 0x30ea523c17302ee 0x25f41e44d578346 0xe3c29f497d842a 0x30e431f4d598aba)) (q (w 0x21a40d188e29873 0x357605a85c69ab7 0x124a6afc5870a0d 0x131c2048aab1a3a) (w 0xdfc1c388fa9ac3 0xdec1c188fa86ff 0x23ec28184509ac7 0xdfc1a68bc50f2a))) (q (q (w 0x131c2498aab14c2 0x191c3c4437f8812 0xd5c04083cc88a3 0x1e5607382948a07) (w 0x85c1098041184d 0x309e155832c978b 0xbd44c6866b0522 0x359e0b7880e9acb)) (q (w 0x22aa6b4c175101d 0x2b2a6b5c80f0102 0xd5c28184ff071e 0x35be0da82a69adb) (w 0x2b46b8c261052d 0x35d61e085829ae7 0x35de27782830339 0x251a6bcc2c10541)))) (q (q (q (w 0x131c45d4d7b897e 0x35a66b487ce9afb 0x131c40780e71175 0x296c48088929aff) (w 0x218c0d188dc9203 0x2c4252dc217129e 0x157c65e4b118c96 0x2940e780a09b03)) (q (w 0x361612583329b07 0x11526c3c26f0ba5 0x153c0fd4d89817e 0xf743c0454f950e) (w 0x5f44064d8b8c8e 0x1b5a6c6c8891176 0xc245524d8f893a 0x182c37283288613))) (q (q (w 0x2a960f88cb48dcb 0x29724cac3df1329 0x127437a4d91899a 0x12846c74d938942) (w 0x36562db8af49b1f 0x1bd26cbc73109b9 0x440d64d998a32 0x365a6cdc213042a)) (q (w 0x540d54d9d9b1e 0xf7c10188fe802b 0x19a26cfc5a10b3a 0x4044544da18562) (w 0x11144544101842a 0x9c6314da3871e 0x2044544da58a1e 0x36a609882ec9b4f))))))) (q (q (q (q (q (q (w 0x366e33086991b35 0x305247fc3ad11fd 0x26c260ac8c519ea 0x103c5204dab83ea) (w 0x15c61d685709b5b 0xdb26d7c1f3044d 0x311e25b850f188e 0x14f24f0c08513c1)) (q (w 0x5ec4064db18e96 0x28ee51d83fc9b67 0x185a6dac12b0cb1 0x12fc39c4db78a42) (w 0x15be347856e9b73 0x36ee2af8db108a1 0x36e25f4cbe90c7d 0x16243214dbd83b6))) (q (q (w 0x37061228b009b7f 0x5a26e1c1770f9a 0x370c45d46858d0a 0x1bd26e1cd8d101a) (w 0x38c32c4dc597ce 0x2d24566834c9b8f 0x2af655e83e907d6 0x2822566c52518e9)) (q (w 0x3340814a098bb2 0x18cc5c08a309b93 0x37364cd89229b97 0x17aa6e7c2d51609) (w 0x1a6433045eb8832 0x284459585c49ba3 0x89a6e9cae90ec2 0x2d2430e4dd580d6)))) (q (q (q (w 0x375e167857b0a5e 0x18e26e6c4bf1b99 0x31d46564dd98bda 0x341a6edc1d50b12) (w 0x377e2ec8ddd8c9a 0x24862ae83cf1241 0x271c65d8587170d 0x196a4e3c8bf1186)) (q (w 0xae4e0802b0aba 0x13ec27f83750a3d 0x9846b987608cb7 0x84a6b9c63f0d92) (w 0x18fc3578b110516 0xaa39cc7390c96 0x17842e1402b89c2 0x1994399819d09b6))) (q (q (w 0x350c0d080ad0cce 0x303a6f0c2631876 0x9640d188bf09c2 0x28126f1c2db0432) (w 0xb640b48de581c6 0xac45024de784b6 0x379c14b829101c6 0x251c33781a31ae6)) (q (w 0x7740f1863f0d92 0xf24266862a9bcf 0x2a6c4e0838f0aba 0x76c6f388bf0b16) (w 0x227445480811bc6 0x210442d8829117a 0x1abc4a38707118e 0x24743c1863f0ce2))))) (q (q (q (q (w 0x232445d8649097e 0x379e1168b009bc7 0x36346e18841042a 0x379606e8de49bd3) (w 0x78c16b8deb82d2 0x2040bb87cd1bd2 0x378c18283011152 0x216c41488bd113a)) (q (w 0x251c3378dc31082 0x192425f863f0d5e 0x378e43988c91176 0x59c672cce50529) (w 0x68c1098219045a 0x81c65e4de9917e 0x1964399866109ba 0x253c10c81a117ce))) (q (q (w 0x37a427888a90102 0x227416f81290256 0x316c2db8829117a 0x81e46488c103ca) (w 0x37a6094826115fd 0x5dc1168b010f99 0x192431f86af129e 0x1d403d8a049bdb)) (q (w 0xc146f48ded1bdf 0x23040f28c5b040e 0x20a445e889d1bc6 0x36346e1884110b6) (w 0x18fc33886c90d5e 0x22ec3248ae9148a 0x81e43984bf1192 0x378e10c8167052d)))) (q (q (q (w 0xc146f181a1166d 0x37a457f82db0256 0x19c436486af18b6 0x19042aa4ded8c7e) (w 0x189c24d855d1ba6 0x374e48e87830f0a 0xa5c06e80e3166d 0x98c31f86c90346)) (q (w 0x136c33487329be3 0x14d46e983011be2 0x76c26b8829117a 0x98c6f681dd03c6) (w 0x7944604dd3901a 0x30541318ded1ba6 0x27d410388c519ea 0x210442d88c7131a))) (q (q (w 0x12fc40688731b86 0x81e46488bb0c92 0x19643308233138d 0x8b40d181a1059a) (w 0x5dc10a82190f9a 0x22f444e812b1b4e 0xa3c0b449c79052 0x2bfc45480810432)) (q (w 0x36346e18841138e 0x1abc4a3866f1bd2 0x192431f867118b6 0x22a643988c910b6) (w 0xb824e3c1291b69 0x38c54446858d0a 0x22f444e82d902d2 0x196a60ac4bf1052)))))) (q (q (q (q (q (w 0x137c31384fb0b32 0x1cfc33087310506 0xa4407186590cca 0x227410b8c15052e) (w 0x7942fe8829117a 0x251c33781dd03c6 0x1e0c31f86c90d5e 0x35cc4c68a65123a)) (q (w 0x22ec32484bf0346 0x216c01588bf1b4e 0x79446081db0b6e 0x192425f891d0f06) (w 0x22746f54c159176 0xb5c6d38829117a 0x19bc60a8db58602 0x2324324885b128e))) (q (q (w 0x22ec45481dd03c6 0x370c4208873097e 0x30564e386609153 0x378c1828dd38342) (w 0x1abc57f82db18b6 0x37a631f86710d92 0x18fc3578de7042d 0x1ccc6bb8b789bd7)) (q (w 0x6846f08be70cca 0x5dc3e68deb0346 0x1b2452181291b4e 0x26344fa863f0ce2) (w 0x37a40f281dd03c6 0x20a4406864904c6 0x7746da889d117a 0x251c3378de903c6)))) (q (q (q (w 0x81c45488c504c6 0x227425f88bb0c92 0x210442d8829117a 0x363443988c91b86) (w 0x3746e34207901a 0x2de626f84fa9153 0x369e0ee81e31515 0x96441fc1e5107d)) (q (w 0x12144df88c11b6b 0x185c28884fb09ae 0x263453281a30bda 0x31d44614dc790b6) (w 0x2d242bc8b2c9bc3 0x17ac2e34deb88fa 0x1dc426d85eb8b86 0x198433486951bdb))) (q (q (w 0x174450485069be3 0xff2504c58b09c2 0x171c2ee8df38162 0x1bbc5748a110b86) (w 0x14fc2588a4c9beb 0x59c4064a4d808e 0x1fb4091880c9bef 0xaac19683191bf3)) (q (w 0x8641168df7052a 0x68c6fdc2df0426 0x14442898de09bfb 0x5c10b84fd045a) (w 0x8b463a4017801e 0x144c00988c3042e 0x137c27d84ff0a22 0x5c14a8da10e66))))) (q (q (q (q (w 0x37f40f181dd1512 0x20a445e889d1182 0x7946fd4de18346 0xac400b8a049bfb) (w 0xa4414b81e303ba 0x20a445e889d05b6 0x98c6f040178346 0x29946fe88c1002e)) (q (w 0x35cc4c186af0d92 0x68c574863f131a 0x12dc0dc8cce802f 0x76c54d83b3069a) (w 0x9642eb89571bf6 0x37f446084e10b16 0x1b2457489830d5e 0x193c00b88bf0c7e))) (q (q (w 0x2816454880c8767 0x774667c2b10cc2 0xb6c148829703c6 0x20a445e889d0766) (w 0x18fc3648ae91306 0x2ac452843b38c9e 0x18ec46184b30b0e 0x137465e855d0ac2)) (q (w 0x29343328a890e62 0xb7c4608df90632 0x9841458da71412 0x20a445e889d04b2) (w 0x6840cf88bf0b6e 0x14442ce88c29bc3 0x27042838a250aba 0x8344e0c58b09c2)))) (q (w 0x20fc16d88c103b6 0x22fc1d9819f1bc2 0x2ba45228983002e 0x24743ac898d122e) (w 0x3b38c9e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(10,1324114368627269655),(11,2821335581390429997081978673064921543018471471),(21,63143380721484705236679081946948542524),(24,7969898747490334834823),(27,116561923940489),(51,13624279181),(69,11678122127),(70,13577312604388663763017),(73,1080966175620202523),(81,133606435250206),(100,63475173277808086433841299),(104,7969948304129068834952),(108,963870386016215063),(128,11142797238123048067114),(131,11677712430),(141,65288783485251954930679943),(194,85771571175454),(195,106115557187614),(206,1819509228529090594),(212,8966117537701804040345),(213,1324114368627269638),(214,1324114369164140550),(244,13355924648406880313355),(245,111838108835827811588161620),(246,10994736881380184383498),(251,8781713157805590397102),(259,1135024766325276758),(269,7121289990348647784615),(287,247607352588871974385875173392),(288,277328793864097632646026510352),(308,34458075451054643992690706),(309,11289920815357093109778),(313,1094477525197996179),(323,127243722429311588778786836),(381,1134992872366907451),(387,114852675792881974466011165),(388,15089999657227778498594),(389,20771215838527408162140296918876635142),(411,12953551015),(416,12027736546106740891654),(417,136905574121649),(418,14794739153262386675778),(425,869297544366366874),(429,15772475614),(431,1058449279075877039),(432,1058467972988231819),(437,1035927976296177703),(443,34714767393885933500583382057903757640672481845282),(446,1117012018828206232),(447,133606300901530),(453,1139543212648366288),(458,1486230763086635018),(459,1486246156249423882),(473,2821375057635534671501568560740011788938436655),(478,1139544862251368636),(479,7674710322558048206879),(498,2028478670243140771177216585777168),(504,16107839632),(505,3383424),(508,76473745663681218024734920),(510,1522263958689046546),(511,1522279351851835410),(512,114852565094406983399596124),(518,9298240007917839073450),(537,73752592536779443454320793),(546,12322934001327489499150),(552,233104854622302),(553,8560118009300832690321),(577,74961592165889465115672726),(578,9335174031210683580598),(579,1425454),(580,16107405424),(591,1058466872805515403),(594,247617025508219547944967749660),(595,307039356319737415769300418588),(601,139103053611165),(603,1071983720075436198),(605,100949106403997718168330257),(606,508960090381549647),(607,95),(609,12618090908207934595091),(610,132504104665233),(621,194620672491619),(622,194621209362531),(623,194621209395299),(641,826975079550868842794516340767),(644,8781695141208057757735),(653,1621357445551800392),(654,1621361843598311496),(655,1621361844068098120),(673,1121502422369616022),(674,8560117965864955469854),(675,9664061455),(678,106393626163482031922282576),(679,131406874632330),(691,1139516821147566234),(695,277331515939669825596508438562),(696,2515288693821595332952751874785324),(697,13429788193594314162220),(703,1058448728514674830),(722,139104932995102),(723,2810159),(725,1179713),(742,136355885244595),(755,13724918087124272185396),(756,13724936101522781667380),(757,921139219441970303187357696050),(768,103366643826845),(777,111228259463236327041671215),(778,9335174031760506552529),(792,134706416558269),(799,28992077918),(812,14351864145614343323654),(813,108816532174566936611143718),(814,14499438098204019736582),(815,14647012050793696149510),(816,1747451634491162658),(817,282280554242613596177798807570),(818,14942159955973048975366),(819,15089733908562725388294),(820,1842027226665943074),(821,3449143),(822,31435871654542306642878486),(823,3514655),(824,3547451),(825,316950433269082905973854011442),(827,1338772741642229448518014897045510),(829,3318039),(830,3186971),(833,3318043),(834,232750560886354383060842233870),(835,1116998272918749241),(836,3547423),(837,3318049),(838,1769969632628015138),(839,1787984031137497122),(840,1805998429646979106),(841,14499591248083033849922),(842,3187043),(843,999920073891307667),(844,3186983),(847,1346631267655188514),(848,8929066404872709161106),(850,3383599),(853,20335034462),(855,3547439),(857,1139547611365736648),(859,11437526296992653131814),(860,14315123807345938333762),(862,16913465473),(863,3383607),(864,163354646046384696539016463816118745096239),(865,1400645325454360590),(868,3547447),(872,18136064235225958058344462),(875,14942313105852063088706),(876,4103505916690493054526937070523963172245274690),(879,3350845),(880,11806479192865622130736),(882,316949223900419812743660896304),(883,3547457),(884,1058467972988420301),(885,8892402629995448893585),(886,1630361895557636173),(887,3318099),(888,4722762847470307696671),(889,9298276039463033012434),(890,15052993570294320398402),(892,85768417058846),(893,76473745668185918573134024),(896,101167352135815),(898,139104530301141),(899,3514703),(902,1085498363892015185),(904,3187027),(906,122408203798455938494070850),(908,1121530463808970968),(909,24764219486),(911,3514711),(913,1139543212648243404),(914,132506923581645),(915,837771247530205330),(917,7302553858654636807934968194465862),(918,846779545692643467),(919,8892402621749313249456),(922,100949475365906288218857546),(923,1058449279075721355),(924,309513421976448484710434594858),(928,8929224051753341321418),(929,1139543212648317098),(931,2973999),(933,3481963),(934,2974031),(939,2454431560583041301546289728946210),(941,3088753),(942,3481969),(943,138554908754137),(944,4722789854223926706202),(946,7969930299079227023496),(947,287236849347309189185243791398),(948,287236849716500806075570077743),(949,6288096688100106185219429185806386),(951,4192714342501109059612010883309064809450373186),(953,8633923006042299809963),(955,73451025250241279394758856),(956,1053958323832209555),(957,990910129078771846),(959,21542994014),(960,38690238422652149052342320),(962,4612231017210527318076),(963,4722929496601989464156),(964,28455207006),(965,16913006721),(966,1071983720074649671),(967,297137347494842340577020051490),(968,16175161566),(969,1121530461929537689),(970,11437373169657520111647),(975,136902151110809),(992,14832836817),(1008,777500098112332844916797833275),(1039,930969599633468180381940777009),(1051,1089988771796639923),(1052,9298280542513307263160),(1055,38689574254271261716135983),(1058,309521584144435491191459954722),(1059,7626800087267668160892827654226016),(1060,116009685147786),(1061,846779546028163211),(1062,100062068219958),(1063,1360181098931675150),(1064,1058448728716075162),(1108,117570471175457090184601610),(1149,133605160050886),(1150,783705507583754289),(1151,13429788191944845533228),(1152,8855301942176215605295),(1153,12322934001327489499206),(1154,196819561537603),(1155,196819561537571),(1156,136902151209113),(1157,11142049619144025038865),(1158,3383655),(1159,121508719665298),(1160,2941231),(1161,1117019159009239136),(1162,783720353071489158),(1163,3449209),(1164,119311441690777),(1165,13872496542763753201752),(1166,27717009502),(1167,3088719),(1168,1121528813869441105),(1169,4722911482202540408888),(1170,2535581006945450578930107907694606),(1171,316949223900487379383126261798),(1172,517250467903359839220105896527952827875362),(1173,1080943081916342302),(1174,3481959),(1175,38689869460746878073749542),(1176,4464634545523806421080),(1177,1697887849535553558),(1178,100617260548153),(1179,119311240405195),(1180,3023183),(1181,1139547611231781084),(1182,8781708649256550097071),(1183,11142297321521979711530),(1184,828762948495417479),(1185,309519165923712734181814820878),(1186,1094478076094898346),(1187,28723642462),(1188,1058439924568932382),(1189,101167351095319),(1190,8191322754810400415879),(1191,11142315338119512449038),(1192,91280762353385084899541006),(1193,7822288785896996495509),(1194,1094477525801844870),(1195,133605831123122),(1196,14020088512500382261301),(1197,999917328803635350),(1198,13208413754460270772294),(1199,1949911),(1200,702645114417438744),(1201,8781695141208057634991),(1202,1121523864993988761),(1203,851266649557827642),(1204,824242854515867784),(1205,851266649557827614),(1206,3514721),(1207,3481935),(1208,38689426680333516856221710),(1209,93693927983656080322551830),(1210,16174817464),(1211,1085484072456257681),(1212,12885958686),(1213,105563317870616),(1214,232756908816962640674497576974),(1215,827043686533885356516693344326),(1216,10537361542),(1217,3416379),(1218,851266649558089786),(1219,105565599572026),(1220,76171514204269011489194167),(1221,309519165997517732023196090402),(1222,28186771550),(1223,3481903),(1224,136349643120727),(1225,309519165554809388900131659790),(1226,111225898334040836526579789),(1227,2810167),(1228,3449175),(1229,136353804386393),(1230,963870386218524806),(1231,13577366650333038239821),(1232,4722789847626051534862),(1233,26599578134329822517215302),(1234,1040432131183337622),(1235,139103053709512),(1236,999914579554689163),(1237,3416445),(1238,1409681662438375458),(1239,1139547611231617208),(1240,103366643761291),(1241,136903694680231),(1242,103366643826827),(1243,999917878961684627),(1244,8781708627814328426662),(1245,16175128798),(1246,1085473625686343855),(1247,1139547611231699122),(1248,500937685872195551511750101697816060149808),(1249,3383631),(1250,1139547611231748312),(1251,117570471193471488694116358),(1252,684613670324084766),(1253,16644055070),(1254,16644964481),(1255,9335137999662871871633),(1256,16644571265),(1257,136351656714294),(1258,100949106390486919353589774),(1259,13208413754460270542886),(1260,1089999759597133854),(1261,1053905541636317280),(1262,923324245609709708),(1263,136354877939814),(1264,8781492448984833335435),(1265,1085498366040080551),(1266,1035930179346415643),(1267,4722789869618968805446),(1268,842274297670213779),(1269,1085498366644265136),(1270,1666447872617250931),(1271,138554573168849),(1272,52779712389135),(1273,12617969311018801094687),(1274,3449203),(1275,792727552393306248),(1276,1085498367650144305),(1277,138554371817681),(1278,9298244511517399384240),(1279,9298244511517398999216),(1280,15200693644016407478328),(1281,2028448957264014187361744988487686),(1282,963182031268512485024666411018),(1283,264949393987766175309473398790),(1284,7626787720865035874071287012728888),(1285,8634076146573316931722),(1286,13872496542762679066649),(1287,1135043453391888414),(1288,3416435),(1289,11142315338119445266446),(1290,9150639008432972570679),(1291,13651153631026661179442),(1292,105557411618831),(1293,9150422825756194070571),(1294,13208332681418425950255),(1295,114852675792886373586575389),(1296,1071985919098314891),(1297,8670987630975357599883),(1299,1666466560019808306),(1300,98416425255046),(1301,139102985822269),(1302,1139544862318485724),(1303,864757652734271518),(1304,16980353224),(1305,116560246309013),(1306,136355885498585),(1307,73148646162831639058219212),(1308,7969930299079226622057),(1309,247614002861624601249612840978),(1310,7505387898412310108050120418091106),(1311,139102986403957),(1312,999920077649698963),(1313,11585073225236054728730),(1314,3416427),(1315,9663930393),(1316,1103514963975757970),(1317,869274452206125192),(1318,896345059937388840005245558795),(1319,12953510064),(1320,1085497268072218825),(1321,13873054995715153657912),(1322,1612416766616289350),(1323,3187019),(1324,905332938857906342),(1325,747786514375139103323181146126),(1326,14020088508102268911676),(1327,9039481123396746149944),(1328,133605092835482),(1329,13577366650333239574576),(1330,3449191),(1331,316949224343213723158590046230),(1332,7674768884196946591880),(1333,121510599164104),(1334,136355885326525),(1335,134704738697353),(1336,130307833028746),(1337,1053964373361049804),(1338,113643749955257344492765209),(1339,8634112159971199967296),(1340,136903694680169),(1341,16712106200),(1342,136903694680241),(1343,1914056233065988110),(1344,100617260687510),(1345,12282380438),(1346,12953518129),(1347,16040878255),(1348,2028404386284037923462672724082694),(1349,16616688732438838669019731254072066058),(1350,1094477526137757862),(1351,1581244),(1352,128107333427404),(1353,1094477526070509718),(1354,136905573728361),(1355,1094477526070542490),(1356,139104060383445),(1357,8966189605742276329642),(1358,12953510063),(1359,119311374540934),(1360,1414224295265525810),(1361,1139539913240846490),(1362,1139539910891790493),(1363,1094498969164882074),(1364,111225898279992691517685777),(1365,122059885224090),(1366,1094498968359362743),(1367,4612231017210527285304),(1368,1071983718934585510),(1369,138554371817693),(1370,14832697501),(1371,1085498367919587521),(1372,13356005721448725102666),(1373,9187564047074940551344),(1374,616567590700032063271412637841),(1375,13872784779737511657560),(1376,1139541563380875469),(1377,1099011914909311159),(1378,12987070831177098764368),(1379,1071985919098437771),(1380,8929021365024385925136),(1381,1071985917487824995),(1382,1139543212648358064),(1383,76171182144862937690120394),(1384,12282175623),(1385,15200693639618629533776),(1386,454634856505791655805331191643960242651202),(1387,61057026490673648194666635),(1388,8966176068551893532811),(1389,1085498367583994022),(1390,1085498367583994039),(1391,12953518225),(1392,139101174431901),(1393,282281160218219458583758716934),(1394,1071953480082833547),(1395,128654538793103),(1396,27918336094),(1397,36271648796553706618847303),(1398,8781492448984833540251),(1399,130857387704518),(1400,106115422945437),(1401,15200693646216236204092),(1402,1089973376754573478),(1403,15772401839),(1404,1139544862318362829),(1405,12323366345242449625158),(1406,11437373169657520209951),(1407,4722789853673566847002),(1408,12953452697),(1409,38690090763104775559356438),(1410,4722789852024635015190),(1411,1094496769738989703),(1412,8929061901822569136274),(1413,15637946544),(1414,12953551001),(1415,1950088878576943126),(1416,4612109392530448515120),(1417,17780452892580513814275794922415415330),(1418,2535600816102142132265419658395682),(1419,111225898279994891749154864),(1420,101167352135857),(1421,106115154460838),(1422,1121527164602958040),(1423,1071984270166999223),(1424,55501394701051332684372751736346378270),(1425,129208119345182),(1426,122060555894867),(1427,13208386729564038815782),(1428,8781695141208057888968),(1429,122060555313179),(1430,1139547611231781064),(1431,12953550905),(1432,1071985919097937995),(1433,1139532765811146906),(1434,1139544860908806301),(1435,3652689537965578338310),(1436,12618009843415447429145),(1437,136903762043084),(1438,8781496958631842013354),(1439,13318846477486608433158),(1440,2271899778577775247328590166507581),(1441,277330306866276256178634063906),(1442,76171292834334579537576138),(1443,8781695141208057913558),(1444,136903761952921),(1445,4612194984016132948048),(1446,111225787599529900205940815),(1447,9335151511563212128460),(1448,122060556288027),(1449,34458075451054643992690715),(1450,129200267509790),(1451,75264524673637914204881096),(1452,136903694680181),(1453,999917328870269063),(1454,9335169527061703000269),(1455,7627077366491404415415201427030088),(1456,1139540461520126109),(1457,1121523865061171353),(1458,1049457472782409878),(1459,1643868843061641250),(1460,1094496770006950035),(1461,114852675792886373922201692),(1462,1121502422705242265),(1463,8892402627248079315142),(1464,1139540462862344349),(1465,13651612995439873712183),(1466,132504104698001),(1467,1089974476467519658),(1468,108211921663782136115421222),(1469,1090000867967975594),(1470,1085497818096500936),(1471,1085498367919333575),(1472,1085498367919333552),(1473,2908499),(1474,76471494575357100204613680),(1475,623997044324505299762300780720),(1476,12214255641),(1477,130857521504398),(1478,4722888963654916227154),(1479,38689906390266022139248722),(1480,842273746773524627),(1481,67963555842068352477073370509482319890),(1482,9187564043226112720977),(1483,846853145309238579751365017670),(1484,3813882065134531191873349167826144538537771042),(1485,136904768684215),(1486,136904701575351),(1487,1139547611097555160),(1488,972878684850667665),(1489,1121515064739938449),(1490,1062978719843696715),(1491,119311374540951),(1492,999920077649698973),(1493,133605830836371),(1494,130307027779789),(1495,1040432681274515591),(1496,999914029798981786),(1497,14020520861914041778236),(1498,999910181373714586),(1499,9335169526511544508630),(1500,76473708738656327737770163),(1501,14020088512500852293692),(1502,123616834470152191827386402),(1503,93696068076206599713513494),(1504,136902151209143),(1505,297140974714950986839901093940),(1506,411077715929231053555777641851216659103750),(1507,106393183441624262893076568),(1508,8966117537701804040339),(1509,1121529913046376658),(1510,1094496768799236243),(1511,136354006221005),(1512,1117020815256895700),(1513,132506990731457),(1514,133604757094517),(1515,1121523315976691928),(1516,15200693644017212915800),(1517,136904701575321),(1518,136905574113463),(1519,9335169527061636006076),(1520,8965964399367460831366),(1521,101167351095335),(1522,83569393516561),(1523,123615100291544634567647238),(1524,4722789854223926640666),(1525,1950089428668301334),(1526,72846562326917117336223944),(1527,117269494144196338226946082),(1528,8634076146574189830348),(1529,122105197422654854925770786),(1530,106115422830749),(1531,1139547061408858300),(1532,8781442908838572466311),(1533,1058449279075868826),(1534,1094503917571219669),(1535,71939720181062681064751242),(1536,122060556288147),(1537,1071984270166999215),(1538,999920078119674010),(1539,12953264273),(1540,9335043396029929128083),(1541,8966176092743431536844),(1542,127005405601962),(1543,1135043461848514738),(1544,85768416772113),(1545,1139532765609918618),(1546,2028404386283927211467535315853318),(1547,114912589840528),(1548,999918428382363802),(1549,6899906535768877908119),(1550,8966135548799832473746),(1551,114852675792886373519163437),(1552,8486502191235264069766),(1553,8486502191231237513350),(1554,133605831139506),(1555,106115489988665),(1556,8966135551548611543186),(1557,1040432681274695830),(1558,1053944573828915243),(1559,71939757254709658328088714),(1560,1089973376687194258),(1561,2089335797133173826439968242941962),(1562,6862837375892594237487),(1563,1878064824006098994),(1564,4722789847626051567654),(1565,11437499272096421175334),(1566,111225640025577860217970735),(1567,1630414672719790122),(1568,13060772240176380764199),(1569,9298280541963954241712),(1570,1573008),(1571,8781690634858845749391),(1572,6936818041062713122950),(1573,13577853047339735679024),(1574,1139532765072695450),(1575,599230082293228958457462407307),(1576,1072111691360620170398830813226),(1577,1089992620221554834),(1578,1085464278964977830),(1579,9335146998065966678170),(1580,9187564047074940698790),(1581,11585118260682304167978),(1582,15503966383),(1583,13651113095330943262770),(1584,9335174031210079281335),(1585,8781690634858845749382),(1586,8486466149785069477952),(1587,8966189605742343676070),(1588,130854300278954),(1589,1071983720075149383),(1590,76473561178222231981219978),(1591,76473376688251951876759690),(1592,101716571013262),(1593,131947905556497),(1594,1139543212648366256),(1595,224308023312483),(1596,34458149445222360280301602),(1597,1053964372689502346),(1598,968374537145409671),(1599,1058473471284658342),(1600,8929278042715825545322),(1601,16175194339),(1602,819711762869313590),(1603,6493956555211755569288),(1604,999910180568653971),(1605,16711688368),(1606,1053911039865626654),(1607,76171219011303095710113958),(1608,67103352950441142543122578),(1609,1071953480082661511),(1610,8781492448984833343633),(1611,96217066512527),(1612,96218677125255),(1613,1071953480082710663),(1614,67404403669590202182320266),(1615,139104060244156),(1616,136905573728423),(1617,1135044011536875687),(1618,1058467972987986059),(1619,14295900304),(1620,128655344099471),(1621,8781704123664945242278),(1622,1071985366658392239),(1623,111225898316026438285582384),(1624,138548935098399),(1625,7969898747490334834833),(1626,139100771664029),(1627,1139516821147680944),(1628,136905574121665),(1629,1121528814205984944),(1630,13355929156955920621615),(1631,105563317608478),(1632,83569393803294),(1633,1094503917571219657),(1634,22482518110),(1635,129206240559238),(1636,1139547607875936432),(1637,128105386918038),(1638,9334903784437453430814),(1639,291301812686213477578529662033343421800458),(1640,1139543209829425336),(1641,1121502422637977753),(1642,13208337187767973437478),(1643,101167351849095),(1644,819708463931637777),(1645,972878684850552855),(1646,12214255633),(1647,56630687883294),(1648,247607352773361936419642425368),(1649,62128917192734),(1650,11437850617188719050774),(1651,9298276032309361516649),(1652,1035890043547951183),(1653,1089973376754573489),(1654,79172421288017),(1655,9002839832431151603742),(1656,9150675058121249792105),(1657,9150639029324163661929),(1658,9298249001915302977622),(1659,8228225254555254980759),(1660,76171477315285562806436023),(1661,999918428382437530),(1662,1094477526137757873),(1663,138554908754131),(1664,9298249016208954138736),(1665,9150404784419448447030),(1666,136902151209135),(1667,113643749955257346237980728),(1668,122607761014838),(1669,999920077112828061),(1670,936845489785151630),(1671,15827729801442027421718),(1672,106115220357136),(1673,8781438402490166026375),(1674,842270998262898835),(1675,896317493198766215),(1676,1094477526137757831),(1677,18777373889419200718953653516160606242),(1678,8191349782456284315798),(1679,111225787599529898527817745),(1680,136903225057464),(1681,999920073891242123),(1682,9298262511619103187123),(1683,8781474434036232470663),(1684,846779546565165203),(1685,648580472037040158),(1686,62127843033105),(1687,122059884806219),(1688,1040432681274720431),(1689,127005942538390),(1690,8781690634858845888646),(1691,563016481593065532),(1692,76171514204269014039330999),(1693,127001244287006),(1694,1135044011537268920),(1695,1135044011537260737),(1696,511805451490984386646572047264784639754274),(1697,11437499272096421175318),(1698,122608969900166),(1699,101167352111254),(1700,100617059246230),(1701,1035927975088218151),(1702,287236849716500806075570118703),(1703,15975362285431414972430),(1704,1139547611231748280),(1705,16712081601),(1706,1139516821147631786),(1707,93695994235173915207327791),(1708,1630433370859986986),(1709,9150620988537844391975),(1710,13651108582381641228307),(1711,1085495069049110694),(1712,133605092442262),(1713,133605092892873),(1714,477898052623009684568163106854),(1715,6442983453),(1716,10201333825),(1717,6442835983),(1718,3992288047328487577910932665981585825085046815),(1719,101167351906439),(1720,11437247068317056942099),(1721,38689094485802407912849427),(1722,138554573168781),(1723,1819518574713471010),(1724,1121502422369714342),(1725,3506304),(1726,14966063190),(1727,122601989398551),(1728,109412398870107956040917039),(1729,114358941237388),(1730,106115489980561),(1731,1099011913835569335),(1732,8191327264458147258515),(1733,37783101309054662545375249),(1734,14362869846),(1735,122408351372412926619615298),(1736,114852565058373787260166204),(1737,123315045737123898500644930),(1738,837770698042949747),(1739,222109000056931),(1740,1010195646232350740450671951938),(1741,50180425894264476946820393908281098274),(1742,2535583481616714064593564941746242),(1743,61151870920151990288516444850930188331),(1744,123617129618052973334986786),(1745,100953202058577937049501710),(1746,8781690634858845749399),(1747,2028404386284037923464322595741730),(1748,846779546229514387),(1749,129205234262155),(1750,1094496770007195795),(1751,8781708621766947094667),(1752,1914089222441812010),(1753,117654254436369),(1754,54104153276174366415478831),(1755,1121530463808970936),(1756,562985691509047338),(1757,4612194984015730294826),(1758,770184260119650354),(1759,16175055023),(1760,12953444505),(1761,14362730582),(1762,16617053857906804222980013733877866502),(1763,23112771413862140685130336535885381991181404561455),(1764,64684246671374755394920582),(1765,9335137999663945719984),(1766,74961296707188076745490488),(1767,316941062064586814320378339350),(1768,1328616869145706530),(1769,136123914096138966678841093337015658995739),(1770,1071953480082866191),(1771,1139547611097571481),(1772,1139547611231649980),(1773,9335137971074227372207),(1774,13872496542763753201720),(1775,13873054991866326212664),(1777,6288294709540321106910483858055195),(1778,2028404385075001391852906141114378),(1779,12953264177),(1780,1427417850506677007530128195947216313386287135),(1781,9335174031210683506841),(1782,67798133153083089578344858618671038514),(1783,2028404384168122559701197164527631),(1784,503638508511097502809358322312611524608034),(1785,1522263958689046551),(1786,8214692838703232814932942978957335),(1787,963817601069408271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569750,get4 s2569750 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569750 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227461d8ccf052d 0x28961318829117a 0x67426d85df0b85 0x4a44064ccf8e62) (w 0x68466786651bc3 0xb6c0f181dd144a 0x23141318a43107e 0x260c50886c90766)) (q (w 0x227400b8ae90c7e 0x216c4398829117a 0x12fc1038dc31082 0x22ec463864f1b1a) (w 0x230c1298c74802f 0x20321d9c5110a26 0x2f9c4064a2582d2 0x37ee11682169bf3))) (q (q (w 0xcba6e3c2cb1b8d 0x156c32084950c66 0x85c1168da316f6 0x37dc15588c103b6) (w 0x20fc16d82970242 0x13941318a431876 0x1abc3648dc7118a 0x2ba431f87071306)) (q (w 0x216c27881a3128e 0xcbe6a988c30ca6 0x17b4521c5291971 0x37f606382749b8f) (w 0x371c1034dff8b9e 0xcbc6e388be9c03 0x81c25f88bb1b1a 0x5c4398dc31082)))) (q (q (q (w 0xa0c20c8a3a9c07 0x156c26b85c30b8e 0x35cc14b8df71b46 0x1d8441488bd1876) (w 0x1b2450889470e0e 0x76c41f88c10c7e 0x2ba44c182db03ba 0x32e251dc2630ca6)) (q (w 0x19943a98d9f0a22 0x170c2e385d9016a 0x187c414889d09ae 0x1d4e6a988c30ca6) (w 0x1554283855d1895 0x67c0d0820d0ea6 0x162c0ed81e31476 0x28443ac88c105b6))) (q (q (w 0x247441f87611306 0x380c462826315d2 0x216c439832f117e 0x194c6e18841097e) (w 0x81c00b8d531186 0x199200bc8bb1b1a 0x2034197c07b00ea 0x7741094753833a)) (q (w 0x1d4a625c2051477 0x86441488bd113a 0x312c12d826105a6 0x2de265cc1a30ea7) (w 0xece2db85350766 0x2de657f8df70431 0x1ccc1d988c103ca 0x32e414882971b42))))) (q (q (q (q (w 0x1abc3648a651896 0x231c327863f131a 0x22ec25f8829117a 0xb2c6a843b38346) (w 0x121426b84fb0a22 0x138c6ff89be9973 0x194c4c68a651972 0xecc6a985ed1186)) (q (w 0x22ec25f820710e6 0x68c27880171b1a 0xece6e1884110b6 0x2de631f86af16f1) (w 0x19845bc81e31409 0x30ec502c2970562 0x18fc35786c91896 0x22f444e88c70c9e))) (q (q (w 0xaea65cc2631052 0x1a445e286cd01aa 0xa040d18217001e 0x2f141168d64978b) (w 0x1b246258c3b052e 0x230c329863f0d5e 0x98c65c85fd1aa6 0x22740d183b3118a)) (q (w 0x216c4398829117a 0x22ec25f8dc31082 0xece00b8d8d0642 0x193c31f86af0ea5) (w 0x12fc45d8017118e 0x21cc42d8dc31082 0x1d4c50282908ea7 0x20a445e889d1896)))) (q (q (q (w 0x5c6e1884110b6 0x193c31f86c90d5e 0x21cc25f88bb118e 0x32f40218ae28ea7) (w 0x814104894f0a7e 0x253c2ec881e940b 0xe9c02186370ae6 0x137465e85410aba)) (q (w 0x198433486950eaa 0x28244608a051512 0x96c13082d30516 0x20a445e889d04b2) (w 0x67c45f82f50c3e 0x18e240fc5b70342 0x2b04518834d0be2 0x28262c584e1096e))) (q (q (w 0x1d5430385990ae5 0x11c31b86670bb2 0x32f42a0855d074e 0x29343f645998c3e) (w 0x31dc2cc4127824e 0x2b44a78a050cce 0x20a444e82931bee 0x28122ccc2f5024e)) (q (w 0x18de414889d1bc2 0x281636d81250621 0x18dc33086910cb2 0x230409385990562) (w 0x22f444e8aff1412 0xbd4190861f1052 0x1abc5748a45117e 0x263448b863f0d92)))))) (q (q (q (q (q (w 0x270446045998b6e 0x16640ed81e5041a 0x2ba452288bf103e 0x263448b863f0d5e) (w 0x6840cf891d0eb2 0x19a41428a0c8b33 0x136c095873301da 0x333c33d8df50cca)) (q (w 0x37dc0568215040a 0x284441488bd113a 0x245c31f86af15d2 0x193c1318aff131a) (w 0x406102810081db 0x171c09285dd07f9 0x1b6c26d83110b86 0x368434886ef0e66))) (q (q (w 0x373c5818101199e 0x20a445e853501da 0x2ba450883210c3e 0x98c57f863f0d5e) (w 0x11ac1fe40ed8c9e 0x198414289230b8a 0x199c32c82050e2e 0x350c6fb80ad129e)) (q (w 0x284441488bd113a 0x18fc36486af15d2 0xcc2056c2630c9e 0x2b4155810185ea) (w 0x2bfc07688c1024e 0x193c5748a4505ea 0x19a2056c8c504c6 0x136c2e287330bbe)))) (q (q (q (w 0x28446678df50162 0x333c3328a2515d2 0x78c0ee82d70422 0x231413180ad03ca) (w 0x28443a981a10b32 0x193c4a38ae90cde 0x20a445e889d118e 0x370c420885b10e6)) (q (w 0x363445d84bf040e 0x2312056c3b3002e 0x3b642d82631b8e 0x22fc0568e011b19) (w 0x1ccc6f641258766 0x2de40f28df087fb 0x312c14882970502 0x2ba45088829117a))) (q (q (w 0x194c31f86c90d5e 0x20345b680d88b33 0x17766fb8215045a 0x177e414889d1bf1) (w 0x167c2ce83790a39 0x2cda28ec2050412 0x49c28e8691140a 0x1d143b883fd0bd6)) (q (w 0x17746e782810bbe 0x216c41488bd15fe 0x17f417a83210c3e 0x1abc5088d531186) (w 0x3b448e87590c7e 0x49e45f8ae9148a 0x199c14080b11a85 0x170c2e284db0e66))))) (q (q (q (q (w 0x78c0ee8df1050a 0x16640d0812703ca 0x1b240768125118a 0x2274574863f1422) (w 0x216c4398829117a 0x22fc00b84bf0c3e 0x370c42083b30bfa 0x2b46a988c30ca6)) (q (w 0x5e45d8d8d040e 0x2b62ba85850b61 0x289a076c0d91019 0x139c285412589ae) (w 0x1384631412798fe 0xff62ae86728767 0xb6a285c3e912ed 0x326c514451d83ca))) (q (q (w 0x6f461582a115ca 0x7340e88d388b33 0x177e1248dda8bbb 0x354231bcae51939) (w 0x75458f467383a2 0x1b6e1f58a508cf7 0x15ca3a9cb670ae5 0xfac2d94573874e)) (q (w 0x1b6c5b0481f8a46 0x149c23e861c8db7 0x29142a04829858e 0x1682420c4d915d2) (w 0x216e3ac845b14f2 0x22f61ec891d170a 0x2bd245fc2711755 0x2e1c2d648c1835e)))) (q (q (q (w 0x5c15e8d8c92ef 0x1cb24e0cd8d15be 0x19fc097472d83de 0x4f4005412f8cbe) (w 0xd5c49788ea940b 0x289666c87a09413 0x289e19c833d0885 0x67c1078229020d)) (q (w 0x125a107c22d00d6 0xd5c50e4a4d8822 0x25da53cca6514a3 0xbba571c2550a5e) (w 0x344a18fc1f1063e 0xe645a44b0383e2 0x2c016811a963f 0x27a430c8d250862))) (q (q (w 0xf643da411b858e 0x2b2a5b0cc730f52 0x86427f838f03b6 0x2b2e0d183570a06) (w 0x34925b3c5290a19 0x191c4684b6d885a 0x2e1e299834c96f3 0x10d406c80db0f7d)) (q (w 0x91c0d782289757 0x1c6e38d85a0978b 0xa8a4d0c1a31341 0xd5c4974c4b8586) (w 0x1dcc1754c738346 0x14bc12a85ac993b 0x116c5ed4cb98c82 0x344e288854499b3))))))) (q (q (q (q (q (q (w 0x7ea69ccdd71971 0x173424b805b0a96 0x4e431c82ed0c76 0x173665a84b1062e) (w 0x29c2298c5310b65 0x125c2a5c05b0a96 0x18e46ec863b1492 0x32d425883170272)) (q (w 0x205c11b88bc94e3 0x2c5e11b8b16917b 0x3596320839d0aad 0x35be16380f31add) (w 0x282647a8a0911c5 0xd5c4978ac7119d 0x34cc0cf88cd09ca 0x367e4698641054e))) (q (q (w 0x280a6d1c2371431 0x131c4444dc387a2 0x3dc0e582a69b8f 0x22226edc2c712ca) (w 0xa9a6f0c8bb0cae 0x1904161825513c6 0x8dc2d2881693c7 0x37d60db8af49bdb)) (q (w 0x37de27784eb0c09 0x18726f5cdeb135d 0x76c10c4df98a42 0x38060db8a8c9bff) (w 0xbba701c5750c75 0xeac5a0484f909e 0x1d7a5a0c6250c52 0x36dc30e847d0eee)))) (q (q (q (w 0x360a3afc5210c82 0x2d2459683c10772 0x27a1e0c9af08fa 0x27a3bbc033038a) (w 0x10ac5194d838066 0x1dda519c11d022a 0x9bc54682f300a6 0x7144fb477780be)) (q (w 0x38161378a8d05e6 0x28ca703c463155d 0x3cc38082a70036 0x74441c8b9a9467) (w 0x3826163803313ee 0x1872705c45b0239 0x2d24706c34d0a5a 0x3846297861c9c1f))) (q (q (w 0x56a709c0cf0699 0x14cc1a680cf085a 0x2d2418d861d0c32 0x33c0ac4e15858e) (w 0x14cc3594e178956 0xb1c5a4861d0c32 0x26bc0e58af49c33 0x72c6a84e1b8c3a)) (q (w 0xa8c153827b0397 0x2c0318159021a 0x12d41638e1b15a2 0xa9c0e481149c37) (w 0xb1c70d80cd01de 0x386e70c8ad11302 0xf2270eca1b11d5 0x14942d94b95972a))))) (q (q (q (q (w 0x2e861618ba09c3f 0x2f0a4e7c641139d 0x33644f94e2186f2 0x684022812f016a) (w 0x268410b8215119a 0x1c7c168889f1056 0x19bc0b4863f0d5e 0x2e5266cc0e7128e)) (q (w 0x68c09788cd008e 0x1e5446880b30342 0x8b41938237160a 0x1c1c364816919b2) (w 0x2044a3863f0cde 0x227c41581071156 0x39c0b788d505a2 0x34e44684b959176))) (q (q (w 0x21745ca878b0caa 0x2e560be85ab11aa 0x27743c5810d1b3d 0x38242fc86191692) (w 0x2c02f87771c2e 0x22ac538813915a2 0x1fbc5ca82c713d2 0x22ec46a816f0b56)) (q (w 0x9b46d445f982fa 0x26d4380800a972b 0x23441e78e1e8e03 0x11c11682370792) (w 0xbd409788cd0652 0xbb405981a10346 0x1b2412c81690f2a 0x2c1433787070dce)))) (q (q (q (w 0x22ac04089470c7e 0x217434380e70272 0x227c41581070c82 0x17e432885fd05a2) (w 0x5f40b787ef1176 0xbd4192884e936b 0x140c69a88cc909f 0x125c24f838f09ce)) (q (w 0x234c20887850936 0x2c02f87771c2e 0x213c1618ad113d2 0x251c31f87070d5e) (w 0x173409c808111ae 0x16ac3f789b51156 0x17e42fe865102de 0x5f445d81070c82))) (q (q (w 0x194636182968bf3 0x98412d8def02d1 0x2fa43b0866f03ba 0x1b0e17e864b128e) (w 0x374a427c05f0141 0x26d610b82ad03ba 0x2c1266ccb110e72 0xc9c11787951516)) (q (w 0x1abc364812b19b2 0x1e2c46b863f0d86 0x39c44f882b1196 0x37c40ee82148d87) (w 0xab435789f5107e 0x18fc4c689a10646 0x98c32a8237160a 0x37646eb88d311a2)))))) (q (q (q (q (q (w 0x187c41588cb0bfa 0x8bc5444a8b8c76 0x4ac6e781a10652 0x1b9c36481690f2a) (w 0x251c31f8b050cde 0x20ac46589d10d0e 0x336642e80e7113e 0x5a419489b50429)) (q (w 0x18fc33786e70d5e 0x234432a8237128e 0x336454582f51a72 0x16ac3f786c30962) (w 0x232c42e80e702de 0x1b0e040889f1056 0x35940ae855d1765 0x3cc514898100be))) (q (q (w 0x233c0cf82a1054e 0x31444a7821703b6 0x252c0b449b58d5e 0x252e4a3866f0ec2) (w 0x26d2545c6411ad9 0xbf458882ab0636 0x1e0c31f887511ae 0x8624dac78b123a)) (q (w 0x79441f8bb397c6 0xb6a5f1c63f0d5e 0x1947094bb39766 0x207c55a815d02b6) (w 0x76c1068a8b119a 0x4845f188cf1766 0x1c1c04086411296 0x18fc33886af128e)))) (q (q (q (w 0xb0c1168789125a 0x234443a878b0636 0x235c17e89b5046e 0x21d445586c30102) (w 0x16ac08388bb0bf2 0x26d60be816f0fde 0x5a422d80d31741 0x8542ec82d71246)) (q (w 0xbd419183250c72 0x251c33785ab020e 0x9ea66cc63f0d5e 0x30cc1ce88cd1536) (w 0x4a407980ef1452 0x67c4a582a1054e 0x233c0ed81e303ba 0x85410b82ab056e))) (q (q (w 0x232c3208329129e 0x1abc3738875113e 0x2a2c466494b8c7e 0x233c0ed820d159a) (w 0x23441618be31766 0x33644a5822d046e 0x1c1c3578671125a 0x23544a3863f0f12)) (q (w 0x26d470d84b113a2 0x21d445586c30102 0x1fbc08388bb0bf2 0x38522fcc17d02de) (w 0x138469a46c380ca 0x135c635494b8c82 0x2a2e1318760936b 0x1e022fcc4c70bf1))))) (q (q (q (q (w 0x2d1c5eb4acd87b2 0x14e457d85b29767 0x30e427f851104aa 0x204c0d1835709fa) (w 0x24b44a387070c82 0x2af257dc8150f12 0x205c57d8abd84aa 0x156a566c815159a)) (q (w 0x76c26b82ef091a 0x68c1ab8c3909fe 0x190456680a31026 0x452566c789125a) (w 0x2fc1678afb8066 0x4e41768279019a 0x195c5668c6b8df2 0x2b3640688031016))) (q (q (w 0x151a66cc2cf12ed 0x2b36402881d159a 0x1794070830b0651 0x18fc4918b050dce) (w 0x4e417682590566 0x206c23181890fba 0x20244088803103a 0x2b3440688050ffe)) (q (w 0x202c32b807900fe 0x2b3609c86f88617 0x8540ed880505de 0xc2c32b863f0d5e) (w 0x311a185c5f91002 0x173437c4d6d8c82 0x2ec05f81149b3f 0xb3c01983c104f2)))) (q (q (q (w 0x151c6cf8acd05da 0x16821e0c06b1002 0x17e41e04da987b2 0x15142a6863a8783) (w 0x168458b85110aba 0x1a941ec896d0eb2 0x85440b82cf0d5a 0x2b3417781db0b4a)) (q (w 0x202c32b880d1b3e 0x20142fc88010782 0x151a185c5f90616 0xa9c079800b1c12) (w 0x76c61c8215033e 0x1f74357813905de 0x1c0413781890c7e 0xf0616389e90cae))) (q (q (w 0x2b444ec8c631025 0x30e42ed819f0b86 0x9bc0ed881909ce 0x4e417682ef04b2) (w 0x195c320898d13ea 0xf0440d81890fba 0x2b4400543c1903a 0x1cdc09c82ed04da)) (q (w 0xf060c487dd0782 0xb1c40585a51179 0x2a2a2cd9f0cae 0x1cde07986a581de) (w 0x251413781f51896 0x20042a283c0917b 0x17e418588050bf2 0x132c52f86388617)))))))) (q (q (q (q (q (q (q (w 0x131c18543c18936 0x15163208c428617 0x276611b8817045a 0x182c52fc51113f9) (w 0x206c1598463159b 0x190448e877513b2 0x8dc40b822d0cae 0x13524ecc803101a)) (q (w 0x1dd41e0860b0e1a 0x19044a3891d12da 0x27646f68d9e8783 0x13f42888cd88e1b) (w 0x28c40981a306ae 0x24b4635880b0c82 0x312e40186570f12 0x1baa635c2cf1c21))) (q (q (w 0x2002375c6410aee 0x312e2fc880d1896 0x145c2d98d93178d 0x182c33488130a22) (w 0x25b43ba85e50146 0x251c48e89231032 0x8b432b8641155e 0x204440487ff045e)) (q (w 0x118c40e8237102e 0x206c1598bc79036 0x200c4068c4b19b3 0x205c11a879b0e1a) (w 0x8b42fc8801046e 0x15d41f58c9e9897 0x1e6c3868c4b015a 0x8dc1168805102e)))) (q (q (q (w 0x17e4400830b046a 0x312e0d18cd48e1b 0x195c15984630c15 0x367e1ab84fe99ab) (w 0x2b326e7ca550c39 0x118c48e8775064e 0x195c32085451036 0x8dc40b880d045a)) (q (w 0x292424f811a959b 0x27a430c870116da 0x2f1a08dc2c71692 0x22f4375811b064e) (w 0x201440b879b159a 0x8d411b822d101a 0x127e1938aae8237 0x17e4400811b0615))) (q (q (w 0x27dc4d8411b8e1a 0x9b456880330016 0x15d45fb4701993a 0x1e6c6f68701117a) (w 0x8dc1168805102e 0x2004386811b046a 0x46e263830b0bf2 0x1e0448e87831b21)) (q (w 0x1bfc4bf430b8cae 0x15ac2b48aeb0cd2 0xca458b85a1055a 0x25b43738759158a) (w 0x251c31f891d0e0e 0x202c1ec830b0cae 0x207440887ff0bfa 0x144c5aa470185ea))))) (q (q (q (q (w 0xacc23186e5155e 0x1c0440d46e58cae 0x205c18588150dca 0x1b9640e82f51002) (w 0xacc12a8c431035 0x18fc37385ab0652 0x31aa380c2f50cae 0x22f6375870d9692)) (q (w 0x1c0632087010b56 0x1c044d8c2550b55 0x17e440688030dca 0xacc3bf83288dcb) (w 0xbd432b86e51036 0x1e6a372c5f91006 0x205c4ec8235117a 0x8b42fc8801046e))) (q (q (w 0x1b944ec8cd90dca 0x17e4400880d1006 0x157c45946e58236 0x1f040ac47019162) (w 0xd34067811e8eff 0x27662fc8ccc917b 0xf6448e885b0979 0x17e44ec880490b7)) (q (w 0x185a372c6e50236 0x1b924ecc2cf0a52 0x27bc05446e5898e 0x10346b284e50bba) (w 0xcc3bb8e0900be 0x205c18585ab102a 0x2c40e82f50c82 0x1b9416389e91ade)))) (q (q (q (w 0xa822eec5f90236 0x185c23d81c51a4a 0x19042978c6b12ee 0x4e42ee8777858e) (w 0x17762fc86f90dca 0x177411b8777102d 0x177637285f91002 0x135c507825907f9)) (q (w 0x103440c82f31aca 0xc2c40a8ad903ea 0x207432b8641102e 0x2a470b850a8617) (w 0x26c42d5803300be 0x27a409c800b0616 0x6243ee82c315a2 0x127c40c430b85ea))) (q (q (w 0x27a409c800b1c0a 0x1be41618ad10066 0x118c18582350f36 0x1774406881d1036) (w 0x1b9408d85f91002 0x201408d85f9199a 0x110208dc4c70bf2 0x3a400984fd1a26)) (q (w 0x78c15686610cb2 0x1ffc4d08c391622 0x251c38f88111012 0x68c6b98789125a) (w 0x4b2009c65705fa 0x98c54585c7016a 0x1a5433e881909b6 0x204c40a86610056)))))) (q (q (q (q (q (w 0x76c0f181e5055a 0x1ffc39c8b110026 0x1e0c17e88031022 0x195c4c689f5123a) (w 0x4e401873903ba 0x14844098c4b1015 0x8dc40b89770a22 0x200c3208013045a)) (q (w 0x195c3c4892d027e 0x4e6c682cf103a 0x2f1c66a8a5f102d 0x2c443ba822d046e) (w 0x4c40d82b3123a 0x200c6c686570c82 0x202a009c6f9103a 0x247440b87591b52))) (q (q (w 0x18742f985111c1e 0x202a015cb490c32 0x24742ae8759162e 0x195c01584b50c76) (w 0x169440b82cf1bda 0x1d6c58b402b8df2 0x18ec2ec855d0c12 0x195c40584b10c72)) (q (w 0xf02185c4630566 0x200c159865704aa 0x16ac185881708c6 0x1be440d8d8d1006) (w 0x17e440080130056 0x190457140138236 0x155c58f861c8057 0x2c5c2d0855d0a22)))) (q (q (q (w 0xb1c32b864107b2 0x186458f85568617 0x18a431585d90aba 0x2d245ac43fd8c82) (w 0x127e2ae85770c4e 0x155c24686c302b9 0x205c1fe849b093e 0x76c0f288150616)) (q (w 0xb443208c510b56 0x18fc17e86f9058e 0x207448e87830eb2 0x195c2fc88010236) (w 0x151424f8cb88617 0x8dc11a88170f36 0x24743c1830b045a 0x195c40e880b05fa))) (q (q (w 0x200408d8013058e 0x18846a0430b8bf2 0xf6425e8b17158a 0x15ba1fec4630cae) (w 0x127e26a862b07a2 0x363c266835112fd 0x202c1fe849f0942 0x774330819d14ae)) (q (w 0xaac15b8c5103ca 0x204440487ff1622 0x25b4383863f08c6 0x1e0c3ba8759128e) (w 0x195c40e82fd123a 0x20fc5a98be887fb 0x2abc40a85e503ca 0x8bc1938bc71246))))) (q (q (q (q (w 0x206c17e846307fa 0xa2432b8811103a 0x36342fc88010616 0x1be2185c0130236) (w 0x248a1fec2d11c36 0x12c431c85d90646 0x195c1fe881b08c6 0x205a24fc1890fba)) (q (w 0x202c5c284b11c06 0xaac62881e5102a 0x6243ee849f0652 0x1b9c1fe881b08c6) (w 0xf0224fc6570c7e 0x8b411b8817064e 0x206c2318657093e 0x36342fc880107fa))) (q (q (w 0x4e18580130236 0x4c08d82d10635 0x20fc1458c388617 0x2dcc40c43c183ca) (w 0x18d449d81f70bb2 0x216c58b849b0aba 0x205c1e088151016 0x27d419482ab0b4a)) (q (w 0x24744c686e70eb2 0xb4432b86410c7e 0x4c4018ded05ea 0x17e4400830b0236) (w 0x17e408d830b07fa 0x98c4ab88188783 0x20fc1a684d704b2 0x157440a83eb197a)))) (q (q (q (w 0x16b44e78c750b66 0x8b411b8511102e 0x1d2c2d5832919aa 0x24743c486e70eea) (w 0xacc32b86410c7e 0x12f21f5c81b1006 0xff632b8b1711fe 0x2edc6b286a51741)) (q (w 0x202c1fe88170aea 0x2b4440a868f0ea2 0x31440ed81e503ba 0xca415582b70b56) (w 0x118c40887ff0c3e 0x1b9c17a83eb1036 0x195c48e87590c7e 0x127e02f800a87fb))) (q (q (w 0x1ac077856f813e 0x2b440198be30546 0xbd441f82590586 0x2edc5c088bc8aef) (w 0x205416180330aea 0x273c0c487dd0aee 0x8dc11a88170f36 0x195c32083fd045a)) (q (w 0x20041e082f507d6 0x4c08d8d8d0bf2 0x19040fb40138616 0x173c6fe85d08237) (w 0x4e2638012846b 0x4445a48061013d 0xc2e3208bb280c3 0xbd455043c18a42))))))) (q (q (q (q (q (q (w 0x17e4009880e87d7 0x294429c82188027 0x201c4438a190a06 0x1abc4a387070346) (w 0x22443c4892d0c7e 0x1b1a1fecdc71076 0x173c14b83f51a1e 0x15de4df85ed04b2)) (q (w 0x2b2a1fec3fd111d 0x201c32088871432 0x1abc4a387070bbb 0x21543c4892d0c7e) (w 0x17722fccdc7111e 0x1c74357896f125a 0x17e41fe45dd8e42 0xff600988551076))) (q (q (w 0x1cec38384d313a9 0x15dc44a84d914a2 0x131c4448c6501ce 0x68c40388871432) (w 0x222c4e8878b111e 0xaea269c4e31122 0x134c42a4577935a 0x1774268844089a7)) (q (w 0x131c4448c6501ce 0x21544478807110e 0x20ec1fe84d31116 0xd3c57743fd8026) (w 0x251c38383cb09a3 0xf6441d8a190c82 0x131c1fe83c11126 0x134e00988871116)))) (q (q (q (w 0x37642ae8cbd12cd 0x5c43f384b11276 0x20ec40387890e96 0x134c26b84e70c3e) (w 0x177600988911116 0x1bc22fcc64115dd 0x131c444864109a2 0x17e233ec855100e)) (q (w 0x118c33e45f9869e 0x222c44b84c71112 0x125c0f28c3e8cfb 0xfd42e684b110da) (w 0x5a421f87e70242 0x19bc38f874b02e2 0x286440389470f12 0x131c44484631076))) (q (q (w 0x19f426b85cd912e 0x1774263888901ce 0xff440388551116 0xf2a2eec0131122) (w 0x1c1c1ec8b4b0f1a 0x131c1e089471126 0x221c1fe888b0c82 0x19f6009883b1432)) (q (w 0x125a2fcc5f90799 0x4841e283f50a9a 0x118c0b486f1087e 0xe3c263888901ce) (w 0x1c1c38f896d0bf2 0x19f444b89470cde 0xff440388551116 0x4c41d8a19110e))))) (q (q (q (q (w 0x14ec49088928a9b 0x1c1c3a584450792 0xf2a33ec9470f12 0xf645a58ac515d6) (w 0x19f41c88abd1126 0x251c4b687070bfa 0xe3c24d84968cfb 0x1b0e1e484d50d4b)) (q (w 0x15040f281e7025d 0xfd405a86c3078a 0x118c378843f06b2 0x5a4090867d112e) (w 0x25b43a58171188a 0x1e2433787070e3e 0x131c44480e7128e 0x22642a684d709ce))) (q (q (w 0x20944438a190bba 0x201c42a888b110a 0x4c41d889107fa 0x153612c8296878b) (w 0x1d642fc8b310c25 0x19044a3891d0e0e 0x125a2eec8871076 0x2d2421f839907ea)) (q (w 0xff42588bdb08b6 0x201c263888901ce 0x1d7a33ec01310aa 0x83442d46e5859e) (w 0xa5c6f482ab1b26 0x1b241318d4317ce 0x2cc6ae46f98c7e 0xd641a886f9025e)))) (q (q (q (w 0xf6422283cb008e 0x19f444c86e51126 0x5a40b881210fce 0x27d4263888901ce) (w 0x263433787070e3e 0x2214412888d128e 0x286444388071116 0x138444a84d71076)) (q (w 0x21541e283fd09a6 0x34e462244d38026 0x177429288928cfb 0x8640cf85070a22) (w 0x17e41c7855b03b6 0x1c1c443883b0c82 0x177631f86af128e 0x1b6c1e88dc512cd))) (q (q (w 0xfd41fb87e70d86 0x3114090835906a2 0x5a4378843f02e2 0x131c44480e708c6) (w 0x2214412888d0aea 0x19bc44b88071116 0x251c4b6871f0e0e 0x1b0a1e8c61f112a)) (q (w 0x5a421f812107ea 0x131c44480e708c6 0x222c1e8889307b2 0x20ec50c8887100e) (w 0x1c7c383866f112e 0x2d021e8c94712da 0xd4436183d9099a 0xfdc0b486f10242)))))) (q (q (q (q (q (w 0x131c44480e708c6 0x22642ed85c107ea 0x135c270889507a2 0x25b43c189f50bba) (w 0x24744c6866f0e0e 0x222c442888d128e 0x221c29a880710aa 0x134c44b883b1432)) (q (w 0xf161e283fd0026 0xf061e0847917ad 0x2744329867d1125 0x4c44583c50f16) (w 0x69459f851e878b 0x24bc27c839307aa 0xd5c28189d50986 0x1e24496896f09b2))) (q (q (w 0x371c1e8c98d1332 0x222c44288250b26 0x221c50c88070bfa 0x371a1fec0131076) (w 0xff444983d913aa 0x222c50c878912de 0xff600988871076 0x5a2269ca191075)) (q (w 0xa9c35880d3138e 0x8140cf81a50486 0x7945f1894f0432 0x251c3378789131e) (w 0x33f46308c428a3f 0xf64449851f10da 0x209432089d50976 0x25bc2718891110a)))) (q (q (q (w 0x222441d888f0f12 0x225426988071bb6 0xf1444582c707fa 0x4c4438891111e) (w 0x17061fb8a0287fb 0xe4c1c883d5034a 0x2754261892f087a 0x25bc1ab84630a06)) (q (w 0xf564c689990f12 0x22344038a191b8e 0x221c41d8885104a 0x176455f851e8bbb) (w 0xfd455685cf10da 0xf2c25d843d07b2 0x26343ba896f1332 0x2214412891d0f12))) (q (q (w 0x134c2318357100e 0x138c44585dd112a 0x221c1fe8897078a 0x4c447883b1122) (w 0xaa1fec0131b8e 0xf642a988930aea 0x12ec1e5838f0f4a 0x147e1ab86410a06)) (q (w 0x201c163888b198a 0x4c1e2883b110e 0x17e66ed88888bbb 0x223c1e284d30bba) (w 0x134e272801307fa 0xf6406989e31125 0xf2c22087a5079e 0x26344b789990976))))) (q (q (q (q (w 0x17761ab883b0f12 0x223c41d84631432 0x134c6e38897110e 0x134e00983c51116) (w 0x144415085cb0c2d 0x135c27f84f9033e 0xb1c4b7892d0a3e 0x201c445878906ae)) (q (w 0x20ec50c85f9110e 0x19da28fc3c50026 0x17e6220843d0162 0x222c23185dd111d) (w 0x147c50c8897110e 0xf1444783fd09a6 0x4c6e380131076 0x134e0b887e687fb))) (q (q (w 0x293228fc2d11c36 0xd2c256839b027a 0x29c45198e190016 0x201c28f886d13d2) (w 0xf144e882c70f16 0x147e009888b07fa 0x26bc2f6847d0df5 0x2744163878b0a3e)) (q (w 0xff43298893078a 0x131c27180131116 0x13945608e188a3f 0x147c16386411bd6) (w 0xf141fe89d10f16 0xb1c07b8d3287fb 0x17761c88aea8a3f 0xdb40db864116cd)))) (q (q (q (w 0xb1c5d788290a3e 0x147e16c821886db 0xdb61e2836d07f9 0x19de5d786411a69) (w 0x135c69980d30b99 0xff41e2888b0cee 0x4c1b6889113a2 0x144414c85068b9b)) (q (w 0x1dd42ec860b0ba2 0xaac320891d1246 0xf1416185cc8533 0x336c22045cd898e) (w 0x2ca4282834f0702 0x176c3028511168e 0x2224320889509ce 0xc141ac8c148cef))) (q (q (w 0x20fc22081690602 0xa8443680d304b2 0x22340db8cf9054e 0x26344cc8885104a) (w 0x224444c863f0d12 0xf144038a190cee 0x222c231888707fa 0x26344cc891d0eea)) (q (w 0x274441d88971112 0x4c2e6889906da 0x173626383c50586 0xe743f384b1092d) (w 0x2c0b883f50242 0x34c077843f02d2 0x266441d8a19100e 0x34cc31f8689131a))))))))) (q (q (q (q (q (q (q (q (w 0x225c44484630b9a 0xf141fe8baf1116 0x19de1b6801313a2 0x4840228dc30d85) (w 0xfec1fb835906a2 0x11040b4821907ea 0xa84069819f087e 0x266448e87290546)) (q (w 0x18fc34486af131a 0x47233ec78912de 0x2ca45a3829d0702 0x170c26b8c630a0a) (w 0x1814288867d04b2 0x27d433b88990bb6 0x190448e898d0eea 0x27444428825111a))) (q (q (w 0x22242318895110e 0x201c445836d112e 0x2ebc009883b1432 0xf1416183c507fa) (w 0x9c40054381898e 0x2a6c245839d0bae 0x1abc50c821903b6 0xdb44e8883b0c7e)) (q (w 0x2ebc631819f0026 0xe042708641078a 0x118c14c83fd0b9a 0x27441e2888b1112) (w 0x1384009836d112e 0x131c2e683fd0702 0x356c50488b68027 0x2040d18a128533)))) (q (q (q (w 0x219c47088b511d2 0x1f921b6c87f1032 0x296c590838182e2 0x94430b85470c5e) (w 0xcd418c822d03a2 0x18fc35786410662 0xf16083878912de 0xff640589d51025)) (q (w 0xcc21e2c3c50025 0x68c59345cd862a 0x4c2e683c48cef 0x21bc43b83d4878b) (w 0x654438887b10f2 0x85c52d83fd0532 0x131c2a38b61002e 0xcd4116825304a2))) (q (q (w 0x1abc1b6878912de 0x131c00b42998c7e 0xf142e6829887fb 0x35f214cc1070026) (w 0x217446988cd18e6 0xa641e2c8ab119e 0x2043284299820e 0x205c36dc0e70cfb)) (q (w 0x79413184c7002e 0x21940d188b310fa 0x237c47385cd0ca6 0x1b963298d5311de) (w 0x131c00b86db1035 0x274c4408a1b04c6 0x23d42e6864f116e 0x193c3728d5b11d6))))) (q (q (q (q (w 0xa6614c81070026 0x98c6bf867d101d 0x21740d188ab03ca 0x19f42e688748cfb) (w 0xa6446788d3119a 0x237214cc1070026 0x173643d88631aae 0x201433ec0e707f9)) (q (w 0x1b960d18c3b052a 0x20426383d5002d 0x208442b885910d2 0xf56372880310be) (w 0x204c430867d1a85 0xdb42e683d510f2 0x263431f866b0d5e 0x21d43358d5687ab))) (q (q (w 0x263442e88d3119a 0xb2414c43d587aa 0x39c10342998026 0x205413184c7052e) (w 0x98c43845cd90f6 0x81c2ec8a510b86 0x13ec28889650c2e 0x19ac0d185cd09b2)) (q (w 0x19f64c689f514ca 0x20426383d1040d 0x21ac26c8d811006 0x208442b885910c6) (w 0x2ba4522867d10a6 0x18fc357836d0bfa 0x98c080883e87a3 0x218446e88e10cfb)))) (q (q (q (w 0x19ac2e646e590f2 0x59c50746f9931a 0x86457f82970b86 0x27d433581e504c6) (w 0x1bee31f86af131a 0x21c463984c7040d 0x68c37c84d90df6 0x30cc04082188df3)) (q (w 0xe4c13e82671006 0x14f42a085c30aca 0x21ac0f284d90bb6 0x215c42c886310d2) (w 0x27d437c885310be 0x1abc5748a45131a 0xf441ea836d0c7e 0x99e31f86af0dca))) (q (q (w 0xdb63fa81711029 0xdb21e8c83916c5 0x263453281a3164e 0x13e41ab8d0887ab) (w 0xf5442c886309b2 0x204a1eac98d14ca 0xf561ea87f302e2 0x299462584c71189)) (q (w 0x219c47088b5131a 0x334c1e8851107aa 0x27e44d046e5820e 0x144c0408a1f1186) (w 0x20343f68cf51192 0x131c2888641118e 0x1be648e878318e6 0x1bee40581710fd5)))))) (q (q (q (q (q (w 0x327237ccaf10df2 0x170c314825905ea 0x21ac3f185db0946 0x1b9426c86f910d2) (w 0x27d448e878307aa 0x99c578836d131a 0xf5608380130532 0x176c25181010c51)) (q (w 0xf5447188e50fe6 0x2bc4372891d0f06 0x4c083829904ce 0x118c1ab86f08203) (w 0x22d426388c51032 0x40443388f511c2 0x41c00982670dca 0xf1400982c90532))) (q (q (w 0x1b6c40e4101820e 0x79413184c7040e 0x99e43581a31106 0x334c1e2ccb11039) (w 0x23dc45c88ed04ce 0x99e35e864911ca 0x203c0408dfb0669 0x144427d873d0d5e)) (q (w 0x23340d184d907a2 0x22ac467885d11a6 0x40435e82cd04ce 0x40608380130532) (w 0x5c41558ae10fe9 0x5c40a80e71a86 0x218c4c6866b098e 0xc64586426790f6)))) (q (q (q (w 0x1f940b888048533 0xf56164867c87a3 0x4c133829907a2 0x5c43f14267820e) (w 0x4c13388030532 0x19f41558d4284cf 0x7470584408cfb 0x318c155834f004e)) (q (w 0x39c0cf8d430a1e 0x131c10388150b9a 0x19ac320887b10c6 0x41a2e6c98d1332) (w 0x381c44043d587aa 0x1e8c56f82ab059a 0x2014263820702f6 0x173400983d51106))) (q (q (w 0x81e273810104ce 0xf2c1e780a71449 0x318c6b6834f003a 0x864116819f0a1e) (w 0x79404084c7042a 0x81c42988591006 0x1e24357896f0b9a 0x139c08386410c7e)) (q (w 0x2c3200ec2670202 0xc4c5864207862a 0xf560e8850684cf 0x19041168217033e) (w 0x2c340c380811602 0x18fc3578013020e 0x7400982670df6 0x253a00ec10109ce))))) (q (q (q (q (w 0x1abc40c80811bce 0x21fc45a80130c7e 0x1736083801d11d2 0x99c3fc81711031) (w 0x76009801d0b9a 0x4c43a8d7f0cf9 0x41c467898d0cd6 0x173600e88d310ba)) (q (w 0x235c3c28d3f11a9 0x5a410381430282 0x1fbc6bf880f0102 0x18fc34485cd04ce) (w 0x74455885d11a6 0x7608081070026 0x17364738d5311d5 0x19f64598d53116d))) (q (q (w 0x39c57080930d09 0x2040f28263002e 0x219440b887d098e 0x2b6a049c2cd1aa6) (w 0x39c36dc651033e 0x20413184c7002e 0x21a444089cd1436 0x41c32080931396)) (q (w 0x74329864f0b9a 0x19f400984e70202 0x7432786530026 0x1af41e088f28127) (w 0x23d233ec6490ca6 0x19f404988ef1aa6 0x139c00986530c9e 0x1a12049c01d0202)))) (q (q (q (w 0x35fc40780810246 0x7941668ae10fde 0x20436d468584c6 0x1a144e68d7f101e) (w 0x98c0f288ab0c82 0xf04468468591a6 0xf0646b86bd0c8e 0x233c42e88750d0a)) (q (w 0x139c08380130126 0x32da049c01d0202 0x81c33e46858592 0x139c0808093003a) (w 0x14a4185467d8026 0xb24668430b898e 0xf04273830b139a 0x40400e80930cfa))) (q (q (w 0x8d200ec01309ce 0x118c49140938bda 0x21a43ca881a8203 0x263433581011ab6) (w 0xaac11a85d907fa 0x24c27189750203 0x341c475430b89c6 0x2b821e0c8dd11ce)) (q (w 0x138c04981070202 0x206c2898c4a8203 0xff64018813102e 0x118c1558a530469) (w 0x8641168d5b066a 0x7941fe808114b6 0x1dd4271810707a2 0x1abc4c68a65123a))))))) (q (q (q (q (q (q (w 0x131c00b86fb0c7e 0x138c049810106da 0x4c083801d0616 0xa640b887fa8203) (w 0x24c080864f1396 0x24e00e801309c6 0x3542080c2c912e9 0x2542185c2cd0a52)) (q (w 0x9442a3894f0702 0xdb41648335045a 0x18fc35780130632 0xe060098b0d020e) (w 0x7441fec1c50a0d 0x19f632082c9066a 0x1b6e0b8817b0f31 0xe04080830b1399))) (q (q (w 0x24e00e80130126 0x24a185cd2b102d 0xdb2049c013040e 0x18fc35786db12a2) (w 0x4a1b6c1070a8e 0x4c164838192ea 0x296c0bd87a28dcb 0x1e24357896f1642)) (q (w 0x41c2a386410c7e 0x1be62be822d04a2 0x110459080e710b1 0x2664357896f0d86) (w 0x263431f87890e52 0x41c2a38641123a 0x9c08a814b16c2 0x14342e4834f1a8a)))) (q (q (q (w 0x71422d847d0c2e 0x19f45ed8529039e 0x190400b86f9180e 0xcc43cf857d045a) (w 0x7404986e5059a 0xcc418e84c70026 0xc760498013059a 0x1726329864911e5)) (q (w 0x17ec2188429023d 0x21c44a788b08863 0x47c5d381148cfb 0xd341b3800a8d87) (w 0x174c24583c300ba 0x52c487814f12a6 0x143436180cf019a 0xcc4320823509c6))) (q (q (w 0x7141f8808b0862 0x15f412881cf03a2 0xb240098b0103f2 0x1b6c18543678026) (w 0xd9c603810706da 0x172418e801d0026 0x239a049c0930dca 0x237218ec87d03ca)) (q (w 0x14dc28884f70a1a 0xd3c18e859f0b42 0x8540cf83c90796 0x1abc4b782170cfa) (w 0x247431f87890eb2 0x131c04943678c82 0xdb612983328127 0x94419886db030d))))) (q (q (q (q (w 0x99e58082670592 0xd9a049c0130126 0x35440398431939a 0x9440e887ad19da) (w 0x8b446888ab0592 0x1cc4a1448b9602 0x13de45587ad19da 0x235c580822d180e)) (q (w 0x21d408088d10916 0x233c00e81070026 0x23f46c5401d8126 0x235c4558c070f5a) (w 0x4044688013040e 0x7404988cf0026 0x24e15f8974803b 0x2bd46a885470861))) (q (q (w 0x301c0e881c516c2 0xafc19a822d0126 0x10c6009801d020e 0x74245c2bf0669) (w 0x30443cd457d8026 0x94c2be467d8db6 0x204402457d8026 0x298c40e46c390e2)) (q (w 0x1b9660380128db7 0xcd4116854706cd 0x2d842e482bf020e 0x1b460f286d086cf) (w 0x7237ccc3510f9 0x15f4372801306ce 0x2bc433e43678862 0x2bc4603867c8863)))) (q (q (q (w 0x4c00e82bf06ce 0x15f6049801286cf 0x260c09182f505bd 0x2b8435387ef0662) (w 0x1cc40788d7129e 0x8b460387ad09ee 0xafc43a81e50916 0x15f446888cf0026)) (q (w 0xd9c083801d1156 0x15f60b687ac8917 0x1bee3f7880f180e 0x122c00982bf15e2) (w 0x19f200ec01d06ce 0x1bec0098ae10dca 0x237a1b3c01315c2 0x155c63f855d0b3e))) (q (q (w 0x8541c7834f03b6 0x1d7425d83c90796 0x18fc3c487070d5e 0x122e0398641128e) (w 0x122c3dd89930f69 0x2d842a386e58b92 0x5c60381d1038a 0x41c19a822d003a)) (q (w 0x131c1b383810026 0x301c0bd87a8802f 0x5e00980171016 0x135c27085c311a5) (w 0x1994582840d1aee 0xb640ed81dd0342 0x85410b812b0252 0x19bc35789f502d2)))))) (q (q (q (q (q (w 0x35fc4a3863f131a 0x233444f882b0c82 0x22ac40780811342 0x21d442e88d10c8e) (w 0xe041b3801711ae 0x41c00e8335045a 0xd41f640178026 0xb66052809f075e)) (q (w 0x203c1b3c57d0fdd 0xb2400b43818cfa 0xc4c19940178026 0x61c13383668afb) (w 0x301c00b82c915e2 0x4c16483310026 0x99e3558218802f 0x202c3cd848b1019))) (q (q (w 0x1eaa1b3cb610b92 0xd9c0bd87a90dca 0x25c21b3c54716c2 0x235c4668ced0c8e) (w 0x122e45588d11176 0x71457a894b06ce 0xcd4116825303a2 0x151c56882bf0632)) (q (w 0x741c084c7180e 0x4c00b8107180e 0x4c00b82bf0662 0x35946ba805c86cf) (w 0x24c005813d03ea 0xafc4f48cc7062a 0x22c1b3833115a2 0x7400b82bf180e)))) (q (q (q (w 0x136465e40138026 0x5f40bb87c6802f 0x24e0be8cc0803b 0xd9e0bb81710f79) (w 0xd9c3df81830fb9 0x1b962ba8bd28d57 0x201a37dc35711bd 0x9446454739803a)) (q (w 0x74454689888ea3 0x2f923adc2bd038a 0x5dc3cb475f82f6 0x2b7c3bbc75f0f36) (w 0x1e361058013057a 0x1ce23fac2bd12e9 0x1ce610580130f1a 0x1e362c2857503ed))) (q (q (w 0x2ea41768b33106d 0x1e42400c1390962 0x280241bc3210e72 0xdf422c4839923a) (w 0x144c41c437d88aa 0x131615e84c488b3 0x12f46dd85191b39 0x20540f283d91696)) (q (w 0x204440484f10146 0x206c2628817103a 0x2b4a42cc5b70ea2 0x24c425e891d0c42) (w 0x204a42dc3d90a26 0x1d4440d885b10b2 0x207440284c5102e 0xaac6fa485982ee))))) (q (q (q (q (w 0x204c42c8819155e 0x205c3a8881b10b6 0x4143af879b098a 0x13160bb880b103a) (w 0x206c3af87510f35 0x5dc08284c508de 0x1d7e29289fc898b 0x8cc0ce485984a6)) (q (w 0x41457086aa90cf 0x205a262c2bd098a 0x2bc4355487b99c6 0x131615e84c5020a) (w 0x9e013844b153d 0xa843d98db50f45 0xcd417a81b704a2 0x1ce41ad817b0662))) (q (q (w 0x5ec3cb444b8642 0x24943d4487f898a 0x5ec3da87bb0f56 0x1e7c11681d112ca) (w 0x7443cf48b58a8e 0x1ce43c888b4917b 0x2b7c43f85350642 0xf8c11c85a090ff)) (q (w 0x1e443ea48b58a26 0x1f4448e8759116a 0xc8439c87d90f2e 0x264c3d448c5898a) (w 0x5ec3da87bb0f56 0x8b40e282a701ee 0x21fc46283350a8e 0x232225c8370896)))) (q (q (q (w 0x1b3434883450ad6 0x20e42f185e50572 0x144c4ca87751236 0x1c6a046c91d0eb2) (w 0x2b7c225471b8a26 0x1e8c41f87b28897 0x714150825902f6 0x2b7c198833505ea)) (q (w 0x340462f444b8896 0x320241bc8ef11ce 0xf8c531487f8abe 0x314440b879b0ec6) (w 0xbd4116825304a2 0x1d8e0f28331066a 0x20140518815103a 0x2752051cdf50896))) (q (q (w 0xf8c405854712de 0x94c406881708a2 0x1d443cf89650f36 0x1d8c40a48bd917a) (w 0x22d468847638f22 0x24743ac8763102e 0xc8439c88bd1036 0x201440e84c50f7e)) (q (w 0xaf422580a31026 0xd9c051c2bd15c2 0x28f2225c4c50f7e 0x2b7c33e476389b2) (w 0x28e051844b057e 0x2ea2225c55f0f0d 0x94419648b58936 0x28a462c313117b)))))))) (q (q (q (q (q (w 0xd9e1b382bd15e2 0xcb21eac1b707a9 0xafc21848c78626 0x2b7c05183670863) (w 0x1efa1b3c367057e 0xd9c05184c50862 0x28c15f8ade8147 0x28e26283670f7e)) (q (w 0xd9e3cc83e30fed 0x22da218c5db1261 0x4a262c7b900e6 0x131c58340138972) (w 0x232610589008973 0x2b7246ec1951aed 0xa245d548e98b0e 0x23de2c7896291eb))) (q (q (w 0x207a47fc4c113a9 0x1304281481f8b0e 0x240632389948a07 0x287a490ca8718d1) (w 0x163c2cc49258c92 0x250e3268cae8b33 0x1e3a31bc6410c6d 0x13b42b8478f89d6)) (q (w 0x252e0cc8da68ae3 0x2a223a9c4ed0ea5 0x130463949538332 0x25c6160898892c7) (w 0x1dba400c3171001 0x1954494476f9bee 0x25fe2c68b029253 0x1e024c4c655162d)))) (q (q (q (w 0x13045cc47818c8e 0x264e02a8c4e8983 0x20de478883711bd 0x1044210834b1415) (w 0x944527499598f6 0x26c62af88ce935b 0x1cc2d0893911fd 0xfdc12f87569273)) (q (w 0x2e342e185630aca 0x1d2c2ed84d9197a 0x158e4c689f50f12 0x204a3abc13906a5) (w 0xd6c46649cf99be 0x27c424549d5919e 0x278e3d6879106b6 0x79418e82390f65))) (q (q (w 0x5ce0b9879893df 0x291c0b588c50fdd 0x23543e78dcd0556 0x2aa445548c58146) (w 0x233c3d6835b1226 0x8b4313855f135a 0xafc198833505ea 0x24743ac8783118a)) (q (w 0x235c40788d10bb6 0x231605188d511a6 0x1fda4b0c9610f7d 0x23324f8c81702d6) (w 0x2abc49882ab1bea 0x235c468899b0bb6 0x234c46280a311aa 0x1bc24549f98146))))) (q (w 0x203c4d687ad1bea 0x27e415f88c50146 0x25840b58172857f 0xafe3fa82be82e7) (w 0xcd4245c1d112e1 0x15fc2bf0582 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(9,14966702233),(10,1324114368627269655),(11,109412029912708484048576559),(14,105563317608479),(19,14564253847),(21,9298280541962947199121),(24,7969898747490334834823),(27,116561923940489),(48,616559730283776518244101374091),(51,13624279181),(69,11678122127),(70,95792390635008610583235046612983976482904766010376216),(73,10201342017),(81,7121267441558950232111),(86,1139543212648169648),(100,63475173277808086433841299),(104,7969948304129068834952),(108,963870386016215063),(118,963870386016665623),(128,16174817433),(131,11677712430),(141,8707921672963121168558),(146,1666466567536140338),(147,1089998668676251814),(151,163425615864559321056148537350),(185,85772108693535),(194,85771571175454),(195,106115557187614),(206,1819509228529090594),(212,8966117537701804040345),(213,1324114368627269638),(214,1324114369164140550),(229,1139547611231355047),(244,13355924648406880313355),(245,111838108835827811588161620),(246,10994736881380184383498),(251,8781713157805590397102),(259,139101174456473),(263,1071908391649337359),(269,7121289990348647784615),(282,1099011914909302966),(287,247607352588871974385875173392),(288,277328793864097632646026510352),(307,4722789847075960176654),(308,34458075451054643992690706),(309,11289920815357093109778),(313,1094477525197996179),(323,127243722429311588778786836),(332,139101174210713),(351,5111766450202514135258567371636783),(364,72543039347689333349007500),(381,1134992872366907451),(387,114852675792881974466011165),(388,15089999657227778498594),(389,1080943078694838302),(398,8855491099955487432747),(399,76170997470230226033410202),(407,122406174417886809864421391),(411,12953551015),(416,12027736546106740891654),(417,136905574121649),(418,14794739153262386675778),(425,869297544366366874),(429,15772475614),(431,1058449279075877039),(432,1058467972988231819),(435,8855139796093801996316),(437,1035927976296177703),(438,16174817468),(443,34714767393885933500583382057903757640672481845282),(446,74961592138866218084008086),(447,133606300901530),(448,1278096),(453,1139543212648366288),(458,1486230763086635018),(459,1486246156249423882),(473,73451025250240728497700998),(478,1139544862251368636),(479,7674710322558048206879),(480,7626800101776696917023053826572344),(482,16912711804),(488,102265051160634),(490,1071983720075288753),(498,2028478670243140771177216585777168),(501,1414234198319259698),(504,16107839632),(505,3383424),(508,76473745663681218024734920),(510,1071984270166999217),(511,1522279351851835410),(512,114852565094406983399596124),(518,9298240007917839073450),(536,37783396492999085888618584),(537,73752592536779443454320793),(546,12322934001327489499150),(549,38690238436166247341867100),(552,233104854622302),(553,8560118009300832690321),(556,38690090848697360352739384),(577,74961592165889465115672726),(578,9335174031210683580598),(579,1425454),(580,16107405424),(581,9298280542510689738929),(591,707145415577936006),(594,247617025508219547944967749660),(595,307039356319737415769300418588),(601,139103053611165),(603,1071983720075436198),(604,133605160050823),(605,100949106403997718168330257),(606,508960090381549647),(607,95),(608,465561775529117575319551556915063255744546),(609,12618090908207934595091),(610,1116971880478531599),(616,130857387704391),(617,864776896872185887),(621,194620672491619),(622,194621209362531),(623,194621209395299),(635,356564514415498574931662602287),(641,100949106358957323512569887),(644,8781695141208057757735),(645,132505379938449),(653,1621357445551800392),(654,11585037196439035723823),(655,91276076326414622486913038),(664,1085498366040285360),(673,1121502422369616022),(674,9298280541963685716144),(675,9664061455),(677,15906463915),(678,1396214294466838550),(679,131406874632330),(689,11693407059937906922227275258355506935407701254178),(691,1139516821147566234),(695,53198528998288098205958278),(696,307042076882487431396084695084),(697,13429788193594314154028),(699,297135834935421606908995584024),(702,106115422879901),(703,1058448728514674830),(716,1040432681274704047),(722,139104932995102),(723,2810159),(725,1179713),(736,156546505898354161178027518096747805097990),(740,138554572284001),(742,1053948423730757738),(750,297137952068374072137590857799),(751,1139543209359646895),(755,13724918087124272185396),(756,13724936101522781667380),(757,921139219441970303187357696050),(764,3813555389741971526666017119122403945823158278),(768,103366643826845),(777,111228259463236327041671215),(778,9335174031760506552529),(792,134706416558269),(795,8228076619823022727334),(799,28992077918),(808,16624574905800796888285198),(812,14351864145614343323654),(813,108816532174566936611143718),(814,14499438098204019736582),(815,14647012050793696149510),(816,1747451634491162658),(817,282280554242613596177798807570),(818,14942159955973048975366),(819,15089733908562725388294),(820,1842027226665943074),(821,3449143),(822,31435871654542306642878486),(823,3514655),(824,3547451),(825,1139547611231355057),(827,108203104088588605979025455),(829,1071983720075305143),(830,10470162529),(833,3318043),(834,1139516821147615385),(835,1116998272918749241),(836,3547423),(837,3318049),(838,1769969632628015138),(839,1787984031137497122),(840,1805998429646979106),(841,14499591248083033849922),(842,3187043),(843,999920073891307667),(844,3186983),(847,1346631267655188514),(848,8929066404872709161106),(850,115459056443467),(853,10470228065),(855,3547439),(857,1139547611365736648),(859,11437526296992653131814),(860,14315123807345938333762),(862,16913465473),(863,3383607),(864,163354646046384696539016463816118745096239),(865,102258474082319),(868,3547447),(872,32340979549720044529565710),(875,14942313105852063088706),(876,4103505916690493054526937070523963172245274690),(877,111230473072524620821037086),(879,3350845),(880,11806479192865622130736),(882,1139543212648358081),(883,3547457),(884,1058467972988420301),(885,8892389112049741201553),(886,1630361895557636173),(887,3318099),(888,4722762847470307696671),(889,9298276039463033012434),(890,15052993570294320398402),(892,8855274904080005603375),(893,8855473044873370263623),(896,1080992561818869838),(898,139104530301141),(899,3514703),(902,136905372565657),(904,3187027),(906,122408203798455938494070850),(908,1121530463808970968),(909,38690090848697360352673840),(911,3514711),(913,1139543212648243404),(914,132506923581645),(915,837771247530205330),(917,7302553858654636807934968194465862),(918,846779546028187787),(919,8892402621749313249456),(922,100949475365906288218857546),(923,100615582834826),(924,8228072068938891526191),(928,8929224051753341321418),(929,1139543212648317098),(931,2973999),(933,3481963),(934,2974031),(936,16711688337),(937,37480832969660159670714402),(939,106115422896285),(941,9298280515572252205233),(942,3481969),(943,9298244511517399376048),(944,4722789854223926706202),(945,7505387898412310108050120418091111),(946,7969930299079227023496),(947,287236849347309189185243791398),(948,287236849716500806075570077743),(949,6288096688100106185219429185806386),(951,511805950012342414503419243233543486767170),(953,8633923006042299809963),(955,10201727073),(956,1053958323832209555),(957,990910129078771846),(959,8006828266634064593036),(960,4612194984015461744688),(962,4612231017210527318076),(963,4722929496601989464156),(964,28455207006),(965,16913006721),(966,9335137998015013798062),(967,36271648864101102147436578),(968,16175161566),(969,1121530461929537689),(970,11437373169657520111647),(975,136902151110809),(992,14832836817),(1008,777500098112332844916797833275),(1018,16174817463),(1024,9335142494467010289821),(1039,1085494517279621265),(1044,1121523314298642585),(1051,7505115550093248009750285254524978),(1052,4722911475605470642232),(1055,38689574254271261716135983),(1056,38689869460746878073782314),(1058,309521584144435491191459954722),(1059,7626800087267668160892827654226016),(1060,116009685147786),(1061,846779546028163211),(1062,100062068219958),(1063,7674552679528794251400),(1064,1058448728716075162),(1068,9298244511517399376065),(1069,2596457950851410630761258081255503),(1075,122105677195626758332080162),(1085,131947905556510),(1087,73148645725928042867335277),(1108,117570471175457090184601610),(1114,999914578547810397),(1118,106115490054289),(1119,133605830877331),(1120,1089973376754573487),(1123,869297544769175709),(1124,1080969473349263407),(1134,1819518574713471015),(1140,132506655146167),(1146,83568722632727),(1147,1044962122311065775),(1149,133605160050886),(1150,783705507583754289),(1151,12322888959833724805134),(1152,13577366650333038387277),(1153,12322934001327489499206),(1154,196819561537603),(1155,196819561537571),(1156,136902151209113),(1157,11142049619144025038865),(1158,3383655),(1159,121508719665298),(1160,2941231),(1161,1117019159009239136),(1162,783720353071489158),(1163,3449209),(1164,119311441690777),(1165,13872496542763753201752),(1166,27717009502),(1167,3088719),(1168,124806986326186),(1169,4722911482202540408888),(1170,14020088509751603503133),(1171,316949223900487379383126261798),(1172,517249969361711970492114158092102511591458),(1173,1080943081916342302),(1174,3481959),(1175,38689869460746878073749542),(1176,4464634545523806421080),(1177,1697887849535553558),(1178,100617260548153),(1179,119311240405195),(1180,21269940102366527826526793113729884177),(1181,1139547611231781084),(1182,8781708649256550097071),(1183,11142297321521979711530),(1184,828762948495417479),(1185,13577348635934797389872),(1186,1094478076094898346),(1187,28723642462),(1188,1058439924568932382),(1189,247607957310063223079140941863),(1190,8191322754810400415879),(1191,11142315338119512449038),(1192,91280762353385084899541006),(1193,247607957310063223078939344902),(1194,1094477525801844870),(1195,133605831123122),(1196,14020088512500382261301),(1197,999917328803635350),(1198,13208413754460270772294),(1199,1949911),(1200,85772108693528),(1201,316947410622438421332469669935),(1202,1121523864993988761),(1203,851266649557827642),(1204,824242854515867784),(1205,851266649557827614),(1206,3514721),(1207,3481935),(1209,93693927983656080322551830),(1210,16174817464),(1211,76171514199768713013952688),(1212,12885958686),(1213,105563317870616),(1214,232756908816962640674497576974),(1215,8670811983992216232071),(1216,10537361542),(1217,3416379),(1218,851266649558089786),(1219,105565599572026),(1220,111225344855148633803726895),(1221,309519165997517732023196090402),(1222,28186771550),(1223,3481903),(1224,136349643120727),(1225,599230082293161386320573096075),(1226,73148646162828336496263306),(1227,2810167),(1228,3449175),(1229,136353804386393),(1230,963870386218524806),(1231,13577366650333038239821),(1232,38689426680315922522431502),(1233,26599578134329822517215302),(1234,1040432131183337622),(1235,139103053709512),(1236,999914579554689163),(1237,3416445),(1238,12953510033),(1239,1139547611231617208),(1240,1053911039865626720),(1241,136903694680231),(1242,1071983716048068679),(1243,999917878961684627),(1244,8781708627814328426662),(1245,16175128798),(1246,1085473625686343855),(1247,1139547611231699122),(1248,117660227608662),(1249,3383631),(1250,1139547611231748312),(1251,117570471193471488694116358),(1252,684613670324084766),(1253,16644055070),(1254,16644964481),(1255,126449676247070),(1256,16644571265),(1257,136351656714294),(1258,122052905058400),(1259,13208413754460270542886),(1260,136905574113433),(1261,1053905541636317280),(1262,923324245609709708),(1263,136354877939814),(1264,8781492448984833335435),(1265,623992812383052236231751221295),(1266,1035930179346415643),(1267,4722789869618968805446),(1268,842274297670213779),(1269,1085498366644265136),(1270,1666447872617250931),(1271,594281947880267333963476230187),(1272,131951865233433),(1273,12617969311018801094687),(1274,3449203),(1275,792727552393306248),(1277,138554371817681),(1278,9298244511517399384240),(1279,9298244511517398999216),(1281,2028448957264014187361744988487686),(1282,102814740267142),(1283,264949393987766175309473398790),(1286,13872496542762679066649),(1287,1135043453391888414),(1288,3416435),(1289,11142315338119445266446),(1290,9150639008432972570679),(1291,13651153631026661179442),(1292,105557411618831),(1294,13208332681418425950255),(1296,1071985919098314891),(1297,8670987630975357599883),(1299,1540282755446235158),(1300,98416425255046),(1301,139102985822269),(1302,1139544862318485724),(1303,864757652734271518),(1304,16980353224),(1306,136355885498585),(1307,73148646162831639058219212),(1308,7969930299079226622057),(1309,11142099159290017587238),(1311,139102986403957),(1312,999920077649698963),(1313,136905574113473),(1314,3416427),(1315,9663930393),(1316,1103514963975757970),(1317,869274452206125192),(1319,12953510064),(1320,108202661326189092844003375),(1322,1612416766616289350),(1324,905332938857906342),(1325,747786514375139103323181146126),(1326,14020088508102268911676),(1328,133605092835482),(1329,13577366650333239574576),(1330,3449191),(1331,316949224343213723158590046230),(1332,7674768884196946591880),(1333,121510599164104),(1334,136355885326525),(1335,134704738697353),(1337,1053964373361049804),(1338,113643749955257344492765209),(1339,8634112159971199967296),(1340,127243242985119502345625647),(1341,16712106200),(1342,136903694680241),(1343,1914056233065988110),(1344,100617260687510),(1345,12282380438),(1346,12953518129),(1347,16040878255),(1349,38689869402176441069002778),(1350,1094477526137757862),(1351,1581244),(1352,128107333427404),(1353,1094477526070509718),(1354,136905573728361),(1355,1094477526070542490),(1356,139104060383445),(1358,12953510063),(1361,1139539913240846490),(1362,1139539910891790493),(1363,1094498969164882074),(1365,122059885224090),(1366,1094498968359362743),(1367,4612231017210527285304),(1368,1071983718934585510),(1369,138554371817693),(1370,14832697501),(1371,1085498367919587521),(1372,13356005721448725102666),(1373,9187564047074940551344),(1376,1139541563380875469),(1377,1099011914909311159),(1378,12987070831177098764368),(1379,1071985919098437771),(1380,8929021365024385925136),(1383,76171182144862937690120394),(1384,12282175623),(1386,454634856505791655805331191643960242651202),(1387,61057026490673648194666635),(1388,8966176068551893532811),(1391,12953518225),(1394,1071953480082833547),(1395,128654538793103),(1396,27918336094),(1397,36271648796553706618847303),(1398,8781492448984833540251),(1399,130857387704518),(1400,106115422945437),(1401,15200693646216236204092),(1402,1089973376754573478),(1403,15772401839),(1404,1139544862318362829),(1405,828746454143238289),(1406,11437373169657520209951),(1407,4722789853673566847002),(1408,12953452697),(1410,4722789852024635015190),(1412,8929061901822569136274),(1413,15637946544),(1414,12953551001),(1415,1950088878576943126),(1417,17780452892580513814275794922415415330),(1418,2535600816102142132265419658395682),(1420,101167352135857),(1421,106115154460838),(1422,1121527164602958040),(1425,129208119345182),(1426,122060555894867),(1428,8781695141208057888968),(1429,122060555313179),(1430,1139547611231781064),(1431,12953550905),(1434,1139544860908806301),(1435,3652689537965578338310),(1436,12618009843415447429145),(1437,136903762043084),(1438,8781496958631842013354),(1439,13318846477486608433158),(1441,277330306866276256178634063906),(1442,76171292834334579537576138),(1444,136903761952921),(1445,4612194984016132948048),(1446,111225787599529900205940815),(1447,9335151511563212128460),(1448,122060556288027),(1451,75264524673637914204881096),(1453,999917328870269063),(1454,9335169527061703000269),(1455,7627077366491404415415201427030088),(1457,1121523865061171353),(1458,1049457472782409878),(1459,1121527164602728614),(1460,1094496770006950035),(1461,114852675792886373922201692),(1463,8892402627248079315142),(1464,1139540462862344349),(1466,132504104698001),(1467,1089974476467519658),(1468,131950053400672),(1469,1090000867967975594),(1470,1085497818096500936),(1471,1085498367919333575),(1472,1085498367919333552),(1473,2908499),(1475,136904835760332),(1476,12214255641),(1477,130857521504398),(1478,4722888963654916227154),(1479,38689906390266022139248722),(1480,842273746773524627),(1481,67963555842068352477073370509482319890),(1482,846779546565058707),(1483,846853145309238579751365017670),(1485,136904768684215),(1486,136904701575351),(1487,1139547611097555160),(1488,972878135094853777),(1489,1121515064739938449),(1490,1062978719843696715),(1492,999920077649698973),(1494,130307027779789),(1495,1040432681274515591),(1496,999914029798981786),(1498,999910181373714586),(1500,76473708738656327737770163),(1501,14020088512500852293692),(1502,123616834470152191827386402),(1503,93696068076206599713513494),(1504,136902151209143),(1505,297140974714950986839901093940),(1506,1071957328373358734),(1508,8966117537701804040339),(1509,1121529913046376658),(1510,1094496768799236243),(1511,136354006221005),(1512,1117020815256895700),(1513,132506990731457),(1514,133604757094517),(1516,15200693644017212915800),(1517,136904701575321),(1518,136905574113463),(1519,9335169527061636006076),(1520,8965964399367460831366),(1523,123615100291544634567647238),(1524,4722789854223926640666),(1525,1950089428668301334),(1526,72846562326917117336223944),(1527,117269494144196338226946082),(1528,8634076146574189830348),(1529,122105197422654854925770786),(1530,106115422830749),(1532,8781442908838572466311),(1533,1058449279075868826),(1534,1094503917571219669),(1535,71939720181062681064751242),(1536,122060556288147),(1537,1071984270166999215),(1538,999920078119674010),(1539,12953264273),(1540,9335043396029929128083),(1541,8966176092743431536844),(1542,127005405601962),(1543,1135043461848514738),(1545,1139532765609918618),(1547,114912589840528),(1548,999918428382363802),(1549,6899906535768877908119),(1550,8966135548799832473746),(1551,114852675792886373519163437),(1552,8486502191235264069766),(1553,8486502191231237513350),(1554,133605831139506),(1555,106115489988665),(1556,8966135551548611543186),(1557,1040432681274695830),(1558,1053944573828915243),(1559,71939757254709658328088714),(1560,1089973376687194258),(1563,1878064824006098994),(1564,4722789847626051567654),(1565,11437499272096421175334),(1566,111225640025577860217970735),(1568,13060772240176380764199),(1569,9298280541963954241712),(1570,1573008),(1571,8781690634858845749391),(1572,6936818041062713122950),(1573,108202698242195238399959087),(1574,1139532765072695450),(1575,599230082293228958457462407307),(1577,1089992620221554834),(1578,1085464278964977830),(1579,9335146998065966678170),(1580,9187564047074940698790),(1581,11585118260682304167978),(1582,15503966383),(1585,8781690634858845749382),(1586,8486466149785069477952),(1587,8966189605742343676070),(1588,130854300278954),(1590,76473561178222231981219978),(1591,76473376688251951876759690),(1592,101716571013262),(1594,1139543212648366256),(1595,224308023312483),(1596,34458149445222360280301602),(1597,1053964372689502346),(1598,968374537145409671),(1599,1058473471284658342),(1601,16175194339),(1602,819711762869313590),(1603,6493956555211755569288),(1604,999910180568653971),(1605,16711688368),(1606,1053911039865626654),(1607,76171219011303095710113958),(1608,67103352950441142543122578),(1609,1071953480082661511),(1610,8781492448984833343633),(1611,96217066512527),(1612,96218677125255),(1613,1071953480082710663),(1614,1053945679448522926),(1615,139104060244156),(1616,136905573728423),(1617,1135044011536875687),(1618,1058467972987986059),(1619,14295900304),(1620,128655344099471),(1621,8781704123664945242278),(1622,1071985366658392239),(1624,138548935098399),(1625,7969898747490334834833),(1626,139100771664029),(1628,1121528814205919377),(1629,1121528814205984944),(1630,13355929156955920621615),(1631,105563317608478),(1633,1094503917571219657),(1636,1139547607875936432),(1637,128105386918038),(1639,67133518578307852735244229908848017442),(1641,1121502422637977753),(1642,113643491624268673533354039),(1643,101167351849095),(1646,12214255633),(1647,56630687883294),(1648,247607352773361936419642425368),(1650,11437850617188719050774),(1651,9298276032309361516649),(1652,1035890043547951183),(1653,1089973376754573489),(1654,79172421288017),(1655,9002839832431151603742),(1656,9150675058121249792105),(1657,9150639029324163661929),(1659,8228225254555254980759),(1660,76171477315285562806436023),(1661,999918428382437530),(1662,1094477526137757873),(1663,138554908754131),(1664,9298249016208954138736),(1665,9150404784419448447030),(1666,136902151209135),(1667,113643749955257346237980728),(1669,999920077112828061),(1670,936845489785151630),(1674,842270998262898835),(1675,896317493198766215),(1676,1094477526137757831),(1677,18777373889419200718953653516160606242),(1678,8191349782456284315798),(1679,111225787599529898527817745),(1680,136903225057464),(1681,999920073891242123),(1683,8781474434036232470663),(1684,846779546565165203),(1686,62127843033105),(1687,122059884806219),(1688,1040432681274720431),(1691,563016481593065532),(1693,127001244287006),(1694,1135044011537268920),(1695,1135044011537260737),(1696,511805451490984386646572047264784639754274),(1697,11437499272096421175318),(1699,101167352111254),(1700,100617059246230),(1701,1035927975088218151),(1702,287236849716500806075570118703),(1703,15975362285431414972430),(1704,1139547611231748280),(1705,16712081601),(1706,1139516821147631786),(1708,1630433370859986986),(1711,1085495069049110694),(1712,133605092442262),(1713,133605092892873),(1715,6442983453),(1716,10201333825),(1717,6442835983),(1718,8523413698179507732623),(1720,11437247068317056942099),(1724,1121502422369714342),(1725,3506304),(1727,122601989398551),(1728,109412398870107956040917039),(1729,792717656788680844),(1730,106115489980561),(1731,1099011913835569335),(1732,8191327264458147258515),(1734,14362869846),(1735,122408351372412926619615298),(1737,123315045737123898500644930),(1738,837770698042949747),(1739,222109000056931),(1740,1010195646232350740450671951938),(1741,50180425894264476946820393908281098274),(1743,13208332681419566997542),(1744,123617129618052973334986786),(1745,864753254150823951),(1746,8781690634858845749399),(1749,129205234262155),(1750,1094496770007195795),(1751,8781708621766947094667),(1752,1914089222441812010),(1753,117654254436369),(1755,1121530463808970936),(1756,562985691509047338),(1757,4612194984015730294826),(1758,770184260119650354),(1759,16175055023),(1760,12953444505),(1764,64684246671374755394920582),(1765,9335137999663945719984),(1767,108208048306936699987705926),(1768,1328616869145706530),(1770,1071953480082866191),(1772,1139547611231649980),(1774,13872496542763753201720),(1775,13873054991866326212664),(1776,117660630130774),(1777,6288294709540321106910483858055195),(1778,2028404385075001391852906141114378),(1780,1427417850506677007530128195947216313386287135),(1784,503638508511097502809358322312611524608034),(1785,1522263958689046551),(1786,1089998115900424375),(1787,1693423836756484184),(1788,1121528813870317752),(1791,1360181098864492558),(1792,1094501715594903735),(1798,9187564034979037544632),(1801,918844285683703957),(1803,959353042628714636),(1806,9150639005139001606187),(1808,2434178864865653283477311055216692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569750 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc418a8ceb0669 0xcc215fc2bd057e 0x13dc46748c5857a 0x25642748c7889ef) (w 0x23fa4b8c55f1b02 0x131445b83dd87ba 0x21d2262c7b911c6 0x2c6c12c88cf107e)) (q (w 0xbd405189f9838a 0xafc462832b19fa 0xcae513889c857f 0xafc05189ad13c5) (w 0x27e419a42bf949e 0xaf419882f5062a 0x1eb215fc0a3057e 0x244c4558ced1272))) (q (q (w 0x8b445d88d113aa 0x28c15e89ad066a 0x1fd415f835b0a6a 0x23161228486857f) (w 0x21d249cc26d0015 0x181a439c87308c6 0x7c420649d586ee 0x92c1c049e38b1a)) (q (w 0x28065438c0e93f3 0x1fba4f8c9f10fa9 0x1bc40b4a0982d6 0x286e24d87849417) (w 0xa9a1bbc98b06ed 0x124250fc0f7038a 0x13dc43a4a258812 0x1a6c00081ac89ef)))) (q (q (q (w 0x9a60cc868d04d2 0x291a346c9511029 0x254640787cf04a2 0x25843ee817f0f35) (w 0x287c4a8417382e6 0x41c15f80a3066a 0x118c468417f857a 0x220215fc8f11186)) (q (w 0x91419a495190e6 0x5fe54e817e92c3 0x287e07f80bd1891 0x23fa513c0851b5d) (w 0x7465f4a3387b2 0x22642188894947b 0x294e0e482a6949b 0x295e1098da30431))) (q (q (w 0x29364478a4d1125 0x2a4a500c26f1401 0x28f252fc26f1502 0x31944434a7182fe) (w 0x27a40e38b909513 0x10c440e4a9b81de 0x29340be88131032 0x5f440b443182fe)) (q (w 0x5fc5268431153f 0x11544f68a828863 0x22242ed89ed81ee 0x1bd2526c899112a) (w 0x1e1441688a10612 0x33c42898ce70ad2 0x8dc2d0859f09d6 0x118c22d8a4c9543))))) (q (q (q (q (w 0x132c2678aa0949b 0x1d64083846d08d6 0x2ba45088a4d123a 0x27b415f4a4d82fe) (w 0x28445268d0111de 0x10c422d8a7115d2 0x176c2af89d493db 0x226444a88910a26)) (q (w 0x22144468825111e 0x238468d894293ab 0x21fc4808833114e 0x11ac27785ff0bb6) (w 0x262a2ffc5e508da 0xf0441788a30502 0x17fc22586250c52 0x1dd43ac846d08d6))) (q (q (w 0x5f440e891d0f06 0x1d64265846b13aa 0x2bdc48e87830eea 0xfd45c743c182fe) (w 0x2bdc07b845511ce 0x237c68088ef057e 0x10c422d89ed0782 0x2a7c44942bf94e2)) (q (w 0x3dc2208d8c8783 0x31c584443181a6 0xf8442245ff8552 0x241c49889430b42) (w 0x24743ac8513120a 0xf6445c898d14ca 0x144c48e87590b42 0x223c04688989067)))) (q (q (q (w 0x236442888d104a 0x204c22c83271065 0x414144808d02fa 0x5fc1e0817f14e2) (w 0x118c0d48d8c811b 0x29c415f808d08b6 0xf64443408d82fe 0x1cb45ca800a8353)) (q (w 0x24e417642bf862e 0xf64116871a9067 0x1254443805505b2 0x5c43f384b100be) (w 0x223c51e8c45100e 0x202c1ec871a85b3 0xb6411b817d1026 0xb66083808d02fe))) (q (q (w 0x36343e380f7136d 0x11be22d846308de 0x1f9c066803312d1 0x311440380ef02e2) (w 0xb640bf800b147a 0x229e066811490ff 0x1f7407788e18066 0xaac0058a3d188a)) (q (w 0x1c6c26785131072 0x8dc0c4817d1026 0x41c0bf82d910fe 0x118c22a8d8c85b3) (w 0x4dc3f3445588b6 0x201a43fc80702e2 0x2c09984d389a6 0x4dc3ee487f90fe)))))) (q (q (q (q (q (w 0xb6443f817d0312 0x4cc3ee490782fe 0x5f40c489070016 0xb660bf82d910fe) (w 0xf0243fc0811165 0x2b1a16cc17f05b2 0xbca0f9c58d03e6 0x1f72483c1f104da)) (q (w 0x134e269818902fa 0x5f440542bf857e 0x13f41ab898b910e 0x124a14fc29f033e) (w 0x10fc1fa84fd8962 0x134c13d829f01a6 0x1b6214fcd8d08c6 0xf7c26b84d50dda))) (q (q (w 0xfd420c876f0b9e 0x34c218843f06aa 0x17642318df70a26 0x187c14f8d470b6e) (w 0x1dd43ac8729147a 0x29144a3871f123a 0x2634532890515d2 0x24c422c82ab0a26)) (q (w 0xdba14fcd8d08c6 0x168411680a512b6 0x116422d84cf08ae 0x3dc0d782a70556) (w 0x144c48e8759053e 0x17c0428a3d057e 0x204a14fcc4509a6 0xa7c15fc88f02fa)))) (q (q (q (w 0xc5c419429f8016 0x116415588e086df 0x351a218cd8d08c6 0x17fa36cca3d01de) (w 0x6bc22d84551792 0x10c436c82ab08b2 0x28f407784d3188a 0x134c1b782bf02fe)) (q (w 0x2340bf829f0012 0x4dc269408d85b2 0xb66098800a853f 0x24d422c436f89a6) (w 0x2f40628455057e 0x23414f800b0186 0x2360bf83c102fe 0x206a14fc58d144d))) (q (q (w 0x23444b843182fa 0x241c005408d82fe 0x17fe0d7822488ab 0x1b6602d8009189d) (w 0xbba376c84b1065 0x224236cc8330db2 0x1dbe44788950ec6 0x223c43680171129)) (q (w 0x3142eb40179122 0x63c3cb40c38186 0x4d41b740c58322 0x286c4b3419189a6) (w 0x104436c8ba905ea 0xe6c5da436f85a2 0x212e23b89191067 0xdbc482c0f71742))))) (q (q (q (q (w 0xdbe02f8e17112a 0xc5c24d87851039 0x104436c8ba905ea 0xdbc0be89051032) (w 0x3114005805f1c2e 0x1e121b7c4d3147a 0x145c15c8d930602 0x1dd42ed8aaf0c0a)) (q (w 0x13f444c42b9923a 0x197433386cb0572 0x2a2422084c301ca 0xf46c6841108c6) (w 0x2664412888d110a 0xae64368895131a 0xae4261c0f71505 0xafc0828289100e))) (q (q (w 0x134c51e805f1c2e 0x3114005836f04f6 0x16e430442b982fe 0x69410b84ff064e) (w 0x110421e85f9001e 0x202401e846319be 0x363201ec17d0ffe 0x2994357803d0986)) (q (w 0x263431f87751332 0xae40be8819123a 0xa24005836f04f6 0x41c15f8a3d020a) (w 0x2a6c51e403d82fe 0x12c43c6876e834b 0x294c453427b89ca 0x9ec44c8aaf0556)))) (q (q (q (w 0x263457489f5148a 0x28f4077889508de 0x23401e81a509a6 0x16140fb427b82fe) (w 0x158c31388150aba 0x283c40e860505fa 0x1e0c3ba87ff1012 0x118c4028107123a)) (q (w 0x1e343b1881483ef 0x363215cc8190962 0x291415c81f71846 0x20644c68ae913ea) (w 0x3bc0d2827b02fa 0x28f404684e5007a 0xf60bf82bf09a6 0x12c41ce84e30de5))) (q (q (w 0x10f20d2c4930932 0x36344c689991512 0x5f466f89e683ef 0x10246c6846303ee) (w 0x17c70b81a507ea 0xafc2698c45147a 0x9c407780c8834b 0xf40d2800b081e)) (q (w 0x26040bf84d3147a 0x2346df817f09a6 0x3261fd85c0807b 0x313a0d2c1cd0451) (w 0x12620fbc009027a 0xe6c248427b889a 0xe6c09e84948573 0xae615c8a7286df))))))) (q (q (q (q (q (q (w 0x37d2237c2370b39 0x23d407644c38cf6 0xd2c2028a7281db 0x357c0e28c428a2f) (w 0x191447945638a42 0x7c22b45c18c9a 0x191c47845f98046 0x5bc3cc46cb8c8a)) (q (w 0x291c40746d982f2 0x22aa3b1c7770f9e 0x5f4448476f9316 0x1e1640a8777919e) (w 0x1f9c3e3816b100d 0x1ef60ba87bc8f33 0x3143e7818b0f59 0x12fc0d18266818b))) (q (q (w 0x99e1db872e8317 0x1c9a397c52f1735 0x323440b4727817e 0xb2c53e8c8a91e7) (w 0x17062e088f891eb 0x23423dec16f0f79 0x91464549059362 0x247601980a8920f)) (q (w 0x1fba49ac3651299 0x251e269888b1ace 0x45a4a6c24f0451 0x2e024adc0cd01e2) (w 0xca24b3c5750b0a 0x195c449498b846e 0x193c45b49b18ca6 0x193c46748b79156)))) (q (q (q (w 0xb4408381e51c3a 0x36143b14107897e 0x275652184e2936f 0x1ef43df81810fb9) (w 0x2c2c2da41818f32 0x170636585c08f33 0x1b2e3d881a30f41 0x2864447818b10a9)) (q (w 0x279e6c48c908f7b 0x2f823afc5870ebd 0x6fc5fc49ed8e5a 0x286e02f81fa837f) (w 0x22e445887010a79 0x163c0d98b668e03 0x1cb416c89ec9163 0x27b648288d685b3))) (q (q (w 0x2192463c2c9118d 0x235a513c8df0346 0x55a2e4c5c916f2 0x6244684a438216) (w 0x10c621888d4949b 0x327a426c84d10b9 0x7343394a538aea 0x61636c818494e3)) (q (w 0xaa463e80f90015 0x10f625f843c8db3 0x13520b4c4bf02d1 0x12fc22044d5897e) (w 0x110e25f84428883 0xf2221fc4bf087d 0x12fc1e543c9897e 0xf1e25f83c68797))))) (q (q (q (q (w 0x2aba1e6c4bf0799 0x12fc5824a7d897e 0x248e25f89229507 0x263231fc4bf0c7d) (w 0x12fc574498d897e 0x1e2625f87889537 0x2bfa54fc4bf1725 0x12fc5cb4aa1897e)) (q (w 0x2abe25f8ad49553 0x2d2a3b5c4bf0ed5 0x12fc4974abd897e 0x2afe25f8b8c925f) (w 0x25f2498c4bf1261 0x12fc3c3497d897e 0x1d8625f87608f0f 0x36ea228c4bf08a1))) (q (q (w 0x12fc41f4ac7897e 0x1e0625f8780907f 0x2102565c4bf1bd1 0x12fc61c4841897e) (w 0x268625f89a0959b 0x2fa2107c4bf041d 0x12fc39c4ad3897e 0x2a2e25f8a8a8e73)) (q (w 0x1162051c4bf0145 0x12fc2254459897e 0x216e25f885a8897 0xcaa41cc4bf1071) (w 0x12fc0bf432b897e 0xf625f803c82ff 0x1c6a046c4bf0119 0x7c11544bf897e)))) (q (q (q (w 0x1c6e136829d0016 0x110256ac01f1a4d 0x3b44014adb8e3e 0xa468b40ed81b2) (w 0x2b760d186508053 0x2b861e7806b11fd 0xfb2571c0810795 0x306c1114ae9875e)) (q (w 0x297257fc1ef027a 0x7344604b038936 0x2c1e0be8818960b 0x2d620b80b51405) (w 0x114a501c5871575 0x114e0db85250586 0xca238cc5f30e31 0x19940ce82ad05ee))) (q (q (w 0x8540d081dd03c6 0x2aee37386af042e 0x118c6bd896d09a9 0x5345254b118c9e) (w 0x2c5e164832c9497 0x645258b1f84a2 0x2f409b800b003e 0x1fe43db87d7112a)) (q (w 0xe0c602847e9497 0x3d4053811f1692 0x1a5c00540198032 0x53c0aa801908ff) (w 0xb24032805f065a 0x360a00cc7f904a2 0x47a00cc01904a2 0x2c860ac86978f82)))))) (q (q (q (q (q (w 0x243c593cd230015 0x7c0548b210172 0x12c0aa847e921f 0x7c1968033121e) (w 0x292c00c82510592 0x5c43eb87b70ff2 0x225440c817702f6 0x24dc5d84019960e)) (q (w 0xcc08e80a90706 0x2bec16480cf04a2 0x53c45e447f8592 0xb2423f8afb0592) (w 0x5ec0b887b70ff2 0x6458388951032 0x243e1648afa88ff 0xb24487814b1179))) (q (q (w 0x45c3e080a8917b 0x1edc45e87f89497 0x2c1c44a817b02e2 0x6640c847f0032) (w 0x643eb81771031 0x11fe09081688033 0x1ede0b486890c7d 0x24a200cc01911a5)) (q (w 0x192c17e83f30f06 0x22f64d58a9a8ff3 0x242a494c1e51541 0x814334490b8472) (w 0x2c1e1368d1495f7 0x225a581c2f51605 0x6f42874b31807a 0x1ce639c888a9667)))) (q (q (q (w 0x1f1a53ac5db14e9 0x1e941248013031a 0x19042978cb90b5a 0x63644589b113a2) (w 0x3125a0c01319ed 0x32e42d682490026 0x195446886410a5e 0x3164e8818d0cae)) (q (w 0x23442bd870d1ad1 0x1e2c062888b0caa 0x41451e418d93a2 0x15ec38687c7031a) (w 0x3140c689b10cae 0x110a062c9d10f16 0x1954445418d8b4e 0x21522d3c9b111a2))) (q (q (w 0x223c44888950d82 0x217232ac88d110a 0x233446788d30d82 0x19524d8c8cb113e) (w 0x223a32ac9b10cae 0x22424d8c8cd0cae 0x234a5a3c8cf0cae 0x14f400b84d90cae)) (q (w 0x261c5a381e51362 0x217432b8854802f 0x234c32b88949697 0x1956162865496a7) (w 0x2d5644386571155 0x195e46586571119 0x2cfa5acc0c50c85 0x440ca833d07f6))))) (q (q (q (q (w 0x84c21e872b00f2 0x1abc4cc8a65129e 0x79400b874f0e92 0x169c2c989d10bfa) (w 0x2d4c26c82d10cae 0x2d544d88357168e 0x5e02d81f68023 0x18b451b465783f6)) (q (w 0xb1413a462d8bda 0x1e2c4df85cf018e 0x185c155865513a2 0x161c2c989d10bfa) (w 0x16242438c830b0a 0x31b232ac9870b4e 0xb145bb4017802e 0x18b451b8633002e))) (q (q (w 0x1e2c4e885a70b0a 0x1dac5a54017818a 0xfd421e87210d92 0x26fc2e78ac304b2) (w 0x185c32a82ab002e 0x116c3c580c50c5a 0x1624641858513a2 0x161c4d88de106ae)) (q (w 0x274200bcb550b4e 0x20040c043438686 0x1e2c06283430bda 0x17b432a462d93a2) (w 0x8b431689870022 0x11d46f080170b6a 0xd241b8847d070e 0x274422d878b068e)))) (q (q (q (w 0x162424385850b0e 0x1952008c5a716b2 0x1e2c51886350b46 0x2c645a540178b4e) (w 0x35343b485b504b2 0x18441a68b530af6 0x17642f985ed0c1a 0x27443c58987002e)) (q (w 0x16145a385871362 0x169c5ac8589090e 0xc5c4a340178022 0x169c2bd8a310c76) (w 0x1e2c2f9834d0f16 0x5e00b801113a2 0xd0e2d385a90685 0x169c4e8852f0b69))) (q (q (w 0xd342138bf088eb 0x5c1a184750af6 0x16143c580c50022 0x18d2008c5a716b2) (w 0x16d43068387134e 0x157454c85a713a2 0x1d9a008c78b0022 0x311200bc1a304c6)) (q (w 0x462d3801104aa 0xfa420f872314e5 0x169c3c580c50a16 0x4662280110f82) (w 0xa5a062c50109c5 0xd3c284434384c6 0x140629685b288eb 0x222a284c65703f1)))))))) (q (q (q (q (q (q (q (w 0x25ec2d1ca3d02ea 0x946e445a992f2 0x25940ec811f023a 0x1cbc12a82cf0066) (w 0x251c2d486118a5e 0x27442d38011188a 0x2c745cf84e68023 0x169e29789c50b0e)) (q (w 0x296c43c89a110a5 0x170c4fa898c8b53 0x195612c8afc8c5b 0xb1432bc1af0c6d) (w 0x2ca41bd85048e43 0x1d263ae87888e57 0x2a6a3b3c71f0885 0x66c2a04769986e))) (q (q (w 0x2040b4478b832e 0x25e61898d849003 0x25ee043802d014d 0xb243e681831175) (w 0xccc19a83130fda 0x60e6c689c104a2 0x60c3d58db31175 0xbc07989688307)) (q (w 0x1dfe04c877e8f57 0x1fb629285870b65 0x25a603283e90151 0x2a424c3c0cd02b1) (w 0x269e04f81d900ca 0x1e224d8c31305dd 0xfcc57949c18e96 0x9e24e8c55f0c8e)))) (q (q (q (w 0x7c43a14a37818e 0x296e2c489fc8e87 0x196a548c3f30ee9 0x1c1c6bd465b8516) (w 0x2b0e15a89229533 0x18aa579c3991a15 0x27bc37c48bd917a 0x1bd237cc2170432)) (q (w 0x1bd24f7c45d08c2 0x35ea59fc3d707a6 0x22f256dc35715b6 0x176c3c348bd85fa) (w 0x224c4bc80128f0f 0x5f43da87f70faa 0x23440bd817102ee 0x29365268892968f))) (q (q (w 0x2d2e00882c10b81 0x1ed210dc21b1a51 0x8b40bc8223010a 0x2d4e44980110652) (w 0x1b8c5a982c102fd 0x190417a82ab07e6 0xc545a54b5398d2 0x2d4c40b4b4b8022)) (q (w 0x351c0f781af1696 0x1409e86ec9697 0x18da5a5cb4b16a7 0x27340bf4b55857a) (w 0x150c0d7824516aa 0x27d441b4543835e 0x1d4a5accbdf131a 0x5e440b43a7874e))))) (q (q (q (q (w 0x69404387b50ea7 0x224c5a5826d0016 0x6960d78d470a86 0x2f7c568831713e1) (w 0x20dc5a5826d0016 0x150c008898d13ea 0x2a4c0d2858d0b1e 0x205a0d2c259035e)) (q (w 0x150c4f8c89302ea 0x351c0d282c70faa 0x27c20d2c1af0552 0x14417942a9857a) (w 0x1f522a1c1ef18e2 0xa84154c2c30552 0x2d2c0dd8a049697 0x28160d28b0705e6))) (q (q (w 0x17060bf83150b81 0x20dc18b816f0fed 0x163440b898d13ea 0x163c2e088930022) (w 0x281413782590c82 0x1d4e3a988928b83 0x1c6c04282450f6a 0xa742e0822b044a)) (q (w 0x1c6a2e0c1a5140a 0x1c6e14e822b00a2 0x1fdc11182451499 0x2816177872d00a2) (w 0x88c122801116b1 0x16345028a29003e 0x96414e871b0b1e 0x1704175894505de)))) (q (q (q (w 0x5f446842eb834a 0x25160d782a08b83 0x293617582e30552 0x6f442484e31559) (w 0x2d2e0f781f1151a 0x2c36c80ef143d 0x7bc10e801f1452 0x27c43ea421d834a)) (q (w 0x28a412280f313e3 0xaa40f782290542 0xbac526821d034a 0x3bc10d89f0843b) (w 0x293410e81bb0016 0xbac0d282a903de 0xba407d89948437 0x87c150826d1452))) (q (q (w 0x7bc5a5821b0c82 0xaa40d282eb03e2 0x299422d8dce8437 0xd5c26c898d15b6) (w 0x2a3442485d6843b 0x237c10e88ef04de 0x34c2c78a871166 0x87e10d82a9034a)) (q (w 0x34645a58b070015 0x3692175c2a9034a 0x22cc10e88df037a 0x86c15481a501a6) (w 0xbac47784e7086a 0x2a10ec8e7043e 0x230a07cc0f901f6 0x3e60d280f9043a)))))) (q (q (q (q (q (w 0x7c45838ad50015 0x3e207dc1a50b1a 0x251207cc0fb0022 0x3ee15481a51452) (w 0x91468282e30445 0x3ec012801f0542 0x3e410d82a9034a 0x3e60088a9a804b)) (q (w 0x91467f86370571 0x170c50880f90ace 0x139451188e709b2 0x23bc01281ef11be) (w 0x176415082e504b2 0x3ee1548a8d0c62 0x8765ce80271161 0x2143da8c8b0ea5))) (q (q (w 0x3ec30b81d10446 0x940f781a5043a 0x281207dc2a90436 0x6bc01280fb03de) (w 0x3ee4e08540804b 0x69644082b310d9 0x203a00ec01d1115 0x18cc559421b95fa)) (q (w 0x87e587863e843b 0x2a82154c5db0b85 0x8dc10942b984c6 0xb043ad833485d7) (w 0x1d4e1248c0c886b 0x1104221841507fd 0x189c20e85e68eb7 0xfcc3c182fd117a)))) (q (q (q (w 0x1a602580688bcf 0x29a2461c0a70152 0x1de463d43af875e 0x342a3bcc0090276) (w 0x7441c548ef8962 0xd1c49a40ad815a 0x14ae295838c926b 0x45408c838914d5)) (q (w 0x265604083cc928b 0x245404480510acd 0x7c21a8cc904a2 0x2146224089953a) (w 0x163449e40898112 0x18b626c862c922b 0x203a49ec3d90f01 0x1f424e0c8170ca6))) (q (q (w 0x27c640988cd02ee 0x28f43e785a3101d 0x287e3b18adf140b 0x287a4edc9db1199) (w 0x24e649c80f30536 0x202c40b8b4d1039 0x8dc5314a23902a 0x9546a98c44949b)) (q (w 0x15ec1f485b494d3 0xe240888a6f0076 0x1cbc30b8a6903b2 0x24e4002829d0a5e) (w 0x161c62c403b8536 0x2cec5a480fe8223 0xec2978d3c8713 0x35ea01dc29b04de))))) (q (q (q (q (w 0x27b4237472f8022 0x11be008888b11a2 0xdba534c0891271 0x187430b83890c62) (w 0x1bb45348aff03a2 0x9b4137813d098e 0x3fc14d8939000a 0x121c1368939000a)) (q (w 0x121c5a989388ddb 0x2240e8822294d3 0xa7414d826f1a7a 0x2aaa044c93903de) (w 0xb940f7822b0c82 0xf0a535c29d1272 0x18bc53580550096 0xfc41c48a490c62))) (q (q (w 0x744123861d0c2e 0xec002826d04de 0x24e414d86ed01ee 0x12e243808914d2) (w 0x12c39089930445 0x9b41378a6905ca 0x7bc37680f7053a 0x1642025c4871272)) (q (w 0x18ec3068579024e 0x2d0432184ad0c72 0xe2401383470696 0x131c07f4089800a) (w 0x164432180ff8026 0x141368b9d05cb 0xec025820b1272 0xec025820b0112)))) (q (q (q (w 0x9bc136829d1272 0x18342bc8b868c1b 0x18642f9861d0c76 0xec025820b0112) (w 0x9bc136829d1272 0x14cc518460d8536 0x9bc044861d0c1a 0xa6c49c829d04da)) (q (w 0x22601d804b0416 0xb9214ec4471351 0x24e4002826d0a52 0x34f401d804b0416) (w 0x22613780890536 0x1904631844f0a1d 0x24e46d5808885cb 0x2d0414e81f68113))) (q (q (w 0xe2421383870762 0x1431886190c2e 0x16441c48b9c853b 0x3fc321836f06c2) (w 0x82c044829d000a 0xa6c49c803b0096 0x204a01dc26f04da 0xe14574404b8102)) (q (w 0xa6e04f8c448113 0xa7632082450bfd 0xb8c14e8013143d 0xcd214ec2bd0662) (w 0xaf414e82a1038a 0x9140d78b54853b 0xd861608334857b 0x160c08d883f119d))))))) (q (q (q (q (q (q (w 0x172c2408875068e 0x17bc05182590892 0x172458d82a70c2e 0x7140e8848b05ea) (w 0x23d46458bc10fea 0xaf4009829d090e 0x29c457a411b8582 0x46c1b08387838a)) (q (w 0x1f3a08dc2c1053a 0x26b43b1429d9412 0x21d215ec2bd0026 0x41e70e81070c9e) (w 0x20721b0cd53116d 0xb1470043898c92 0x10a44f584808763 0x111e2c38db71bf2))) (q (q (w 0xdce1b983750b35 0x112623280db0881 0x10d65e083150869 0x113e0bf82c112c1) (w 0xef2240c1af1955 0x28c455448b8bda 0x22aa227c44f090e 0x113e22788b30ca6)) (q (w 0x1ee2287c6531165 0x28a2c1c7ad0c9e 0x113c24388ab06c2 0x113e15e844f1b7e) (w 0x35e401dc03b054d 0x63c44345cb8582 0x1ea22ffc8ab089e 0x5e4573804d013e)))) (q (q (q (w 0x72409e880b152e 0x2b445468b190016 0x221c2ff87cb0586 0x1e446df8c83117e) (w 0x136137844f0c86 0x2c1c060854f1559 0x2c2a7ca5f0012 0x164209ec643027a)) (q (w 0x2a5c0058ad903de 0x190c026854f027a 0x4f60ba87ca809b 0x202c0db8a8d0586) (w 0x136227804d110e 0x113c443813d1015 0x13652f804d01e6 0x2244447862d1129))) (q (q (w 0x12b45ae413d8022 0x153e231891a82eb 0xa822ffc24f0b65 0x6ec243403b8076) (w 0x3fe07f84948c1b 0x18b62f884050ba5 0x1802376c4fd128d 0x5b43d24601862e)) (q (w 0x5b60c287e7100e 0x173a0c2c4c71449 0x162c63347a98bda 0x168e08285a2916f) (w 0x21621b0c3610021 0x163c0df48598b0e 0x114e12a8452837f 0x300a3fac7f50021))))) (q (q (q (q (w 0x193c01e49398b1e 0x264e3228a74807b 0x2d0a4d4c0111661 0xba438d49eb89d6) (w 0x112e323844a8e37 0x2d225fc64d097d 0xcf406440b5867a 0xcf6329885a8193)) (q (w 0x191e0f8858d044d 0x116201ec5fd0079 0x19143c344598c9a 0x192e32588bc8c8b) (w 0x1ef22b1c5870ac5 0xe3c48147878022 0x2e605c81028f7b 0x216e65d89fb1405))) (q (q (w 0x2a45eca2f1005 0xc1460f49fb8362 0x1fd63fa817e9413 0x1ad634786b50485) (w 0x5fa3fac2bd0fe9 0x5fe3fa89cd057a 0x275a15ec5d91245 0x206c40b8813139e)) (q (w 0xb041c347f5901a 0x6bc243438782fe 0xb041c38334835f 0x10d42e4838782fe) (w 0x71401d443582fe 0x5fc1608a4f070e 0xf7654c83dc870f 0xf743b184791175)))) (q (q (q (w 0x23443d688cd00e6 0x91424388f50146 0xb042278335135a 0xd6a227c43502fe) (w 0x26b447e84f70236 0x121c05188d111ae 0x172c2278387086a 0x9142cc40a382fe)) (q (w 0x113c0bf82c10146 0x293c129844f036e 0x46e355829c8147 0xafc0bfcdc113e1) (w 0x35c541429d919a 0x203c3e788d5056a 0xd6e18d815a8583 0x30321c3c31705b1))) (q (q (w 0x217221ac93903a2 0xe2440742c18582 0xd3428585308713 0x251a27bc641089f) (w 0x244c423453182ba 0x172e4e688d111aa 0x206a423c431112d 0x69442948bd917a)) (q (w 0x204c683881a834b 0xdec1f749ad9522 0x16b42d9857b0a16 0x16b63a683c887df) (w 0x8f43cd474d8a76 0x324a11ec807102e 0x229a50fc2470c82 0x24644ad4a2581e2)))))) (q (q (q (q (q (w 0x21fe43f881692b7 0xbec3f2830d1105 0xc361ab843c85f7 0x220e24a8c530931) (w 0x265e14b89970885 0x204a37dc6fb1165 0x2fb2430c86101ce 0x224a517c4270f82)) (q (w 0x370462241a98352 0x27cc64288609463 0x10f44e7843f087a 0x195e124865690c3) (w 0x1d8a524c5131025 0xc5c0c04a319462 0x36145024181862a 0x31a408a41818302))) (q (q (w 0x293e05f80bb05c6 0x297e06684b11811 0x176415582cf1359 0x205c1de8c6f134e) (w 0x21c64c81b112f6 0x325400585890b1e 0xc5c396835f14be 0xcc1238011128e)) (q (w 0x91c0c086850302 0x1a160c38b1e8303 0x132c5de8d991071 0x1b8c52e83290942) (w 0xfcc2f285e31356 0x202440a89d101f2 0x201c00888110ffe 0x1634112472d902e)))) (q (q (q (w 0x206c647872d1292 0xaac16781c703aa 0x252640e82d10416 0x32540c88a4f10a1) (w 0xcc323858d010e 0x1cb24d6c2470d0a 0x22c43f6881b117a 0x116c3bf8adb1026)) (q (w 0x34c39b8027101a 0x25244538a25023e 0x203c0088033103a 0x251c06681310012) (w 0x1162013c80b0d0a 0x204c40b881b117a 0xeec0d98a5b1692 0x27c1148b8b08b6))) (q (q (w 0x9c08f8bc5014e 0x251c0198c95019a 0x203c17a8949135a 0x1cb612381810d0a) (w 0x27c1dd838307d9 0x334013811f014e 0x203c4a489470066 0xe0c08f477f8d0a)) (q (w 0x27c1dd83ed029e 0x16243bf8c97014e 0xbd44d689490e5a 0x251c40780330302) (w 0xbba396c2470d0a 0x21ec3c042218442 0x9c19285b1102e 0x203c3428807103a))))) (q (q (q (q (w 0x21c042800b102a 0x55c55980990442 0x64400580cd02b6 0x251c4078087010a) (w 0x56a013c35f0d0a 0x4c406681c70d2e 0xcc0538c950452 0xc943c04099848e)) (q (w 0x55e403881d1292 0x47c4d380cd13f5 0xfb41a4838302ae 0x17c04c8589102e) (w 0x29c04f83cf0776 0x1cb41af8815004e 0xcc0c0880f128e 0x2812013c2470d0a))) (q (q (w 0xc4c35540998666 0x12920abc80f140a 0x11a456d4181875a 0x2620c8c80d01da) (w 0x92c502409982ae 0x1aac40740998132 0x9e01380988443 0x1efa1f6c4cd101d)) (q (w 0x39c33641918322 0x13644ae468586ae 0x1a4053469786ae 0x94401b88c280d3) (w 0x1cb62f68a7a806f 0x1fb23bfc1e515a5 0xc6454748c384a6 0x269e1ac875a9293)))) (q (q (q (w 0x2eba4d6c2370b3d 0x232468f49fb858e 0x1982527c8930f4a 0x28ee1568bef1476) (w 0x296e0f180790315 0x14ea52fc0e11ae1 0x30a29dc3a30756 0xa2c3704a6989c2)) (q (w 0xfcc41f8acd0dc6 0x24fa535c2fd03ca 0x1c1c1e64a6f83ca 0x263429c8a7894e3) (w 0xd5c54c83cd0316 0x131c2048b5a94eb 0x2a464aa885094f3 0x44608881c51975))) (q (q (w 0x2a665fe8cc30699 0x298a54ecc9312a9 0x1682464c8931192 0x107c08b47498e92) (w 0x282e50587b494c7 0x1d2425f82bf1225 0x12fe2188011046e 0x12fc2e0c5c1102d)) (q (w 0x2a8638f843e897f 0x1732531c42514c5 0x12f22e6c0110c9e 0x1892556c49d08d6) (w 0x1bd42f189230836 0x1e0c37183290612 0x1d642ce851907e6 0x1b5c667462587e6))))))))) (q (q (q (q (q (q (q (q (w 0xadc30183769567 0x13542cb864486ef 0x1f9a301c3f30e52 0x165c313830915be) (w 0x164c3ef87f106ce 0xa0457d43678556 0x333a56cc6270b3e 0x157c2b58b1504fa)) (q (w 0x364c6c7836715b2 0x1fc449886050a32 0x12742ed87e90fbe 0xfcc3c187750eb2) (w 0x9f6326898d13ea 0xd9e0518da10fc5 0xddc56c87e70ad6 0x9f423684c91b26))) (q (q (w 0x1fc41f987590f06 0x176c32687e90fbe 0xd9c3f3427d893a 0x1fc43f282fb060a) (w 0x1fea17dc61f0fbe 0x37cc149436794fa 0x28c13f87e3142e 0xc2410287e70cd2)) (q (w 0x7ac26d89d10f02 0x18fc4c686c913ea 0x1c441f987751a0e 0x364c6c786b90e62) (w 0xd9c231846d0992 0x1fc424e84a104fa 0x176c32687e90fbe 0x333a0f5c7ef0ff6)))) (q (q (q (w 0x181c6838b1504fe 0x9f62b585db0c9a 0xa0417d82d1061d 0x1b5c36f827d06ee) (w 0x27d42b585690dea 0x34dc32287590f06 0x1f7c3f883f3131a 0x176c225864d0fd2)) (q (w 0x11ac23683f30eea 0x7ac3f787fb0c9a 0xfcc3018bd884fb 0x19343f781eb04fa) (w 0x365a0f5c7fb0bb6 0x7944a7893f065e 0xcbc0c584dc84fb 0x8cc330819d0d2a))) (q (q (w 0x9f60f28d8104fa 0xbee40e8abd102d 0xf2a187c58f1665 0x1dc42f3436780d6) (w 0x36e45de85bb06ef 0x1d2c2af8c5b0a7a 0x274431f867108a2 0x2ef41bb446b85fa)) (q (w 0x16ec710859c86ef 0x316c29e8db908d6 0x19c4228874b0eba 0xbf44e8841d0c7e) (w 0x11b62af864b0752 0xea423683791625 0x11443ae87810b3a 0x192c17e89d1083a))))) (q (q (q (q (w 0x131c3c843a98abe 0x1f5c009801888db 0x66469881902ee 0x2142264c41907fd) (w 0x16244a645bb9452 0x19366e58a2c8bcf 0x2c0236fc96714a5 0x5ec3eb88951592)) (q (w 0x234c00c817702fa 0x6f401e40199032 0x1c5c3ad47118376 0x206650086428faf) (w 0xea44ac9211a61 0x170c2ed88971242 0x225412c8a9b1422 0x4430f89e309ae))) (q (q (w 0x28c0f88753037a 0x163c0e682248ea7 0x5b2469c1f1037a 0x2fec0428899062e) (w 0x335c38d800b0ea6 0x9bc00c88d31856 0x6f42bf858f04da 0x2884005416d8146)) (q (w 0x214444a80bd15aa 0x163c0f8816d134a 0x201c05185a282db 0x5b4582426d8146) (w 0x16620b6c0a31076 0x9b43e3816d0586 0x16620b6c0a31076 0x6f445b81d103aa)))) (q (q (q (w 0x5b6051883b02da 0xb9413d426d9952 0xc3c2c781bd18c6 0x28c41d816d09ce) (w 0x15c02d8b09000a 0x6f41368bff0012 0x28c41d816d0b1e 0x31241ea8c9a80af)) (q (w 0x15c17182e91996 0x139c47b858f037a 0x15e051883b02da 0x139c02b867b1a61) (w 0x28c41d858f02da 0x5b441d84e7086a 0x28c62240578146 0x28c123883a84db))) (q (q (w 0x11a415e42e584da 0xb1465688971b0e 0x30407788890f8e 0x2c13889a50db2) (w 0x166457281bf0556 0x5b402b826d05ca 0x4441d81bd0b1e 0x162c1d9416d8146)) (q (w 0x125458182ee837f 0x2ae429e838f03b6 0x5045dd426d8abe 0x10243f042bd8286) (w 0x2742174c01905cb 0x10842e9430f8bb6 0xc9c2d043b3885a 0x121400c43d58c0e)))))) (q (q (q (q (q (w 0x10b62ae864a8843 0x2b2a049c0930f9d 0x98413e443583ca 0x1abc3a5826304b6) (w 0x9f631f8789086a 0x1f52234cc250031 0x193c32987d91aa6 0xae45958768890b)) (q (w 0x944199457f84c6 0x1f1a33dc3190b47 0x324236cc0930b46 0x17d4201842916d2) (w 0x19ec05187510bf6 0x100e04987c7098e 0x100c2d1875114d9 0x2a0a201c0930f8e))) (q (q (w 0x10a61318a8b02c2 0x174c25787271a39 0x19c400c840905ca 0x1efc155863f0852) (w 0xc4c3e282f5098e 0x94419a80a30f86 0x1f6c32484030db2 0x1f3c04987c70cf6)) (q (w 0xb963e786ab0ec6 0x2172201c2810cc1 0x1f3a214c8650ca6 0x5ec46a4485890a) (w 0x2a3a2d1c81b0f72 0x46c11045f5862a 0xc743298c2c8bf7 0x41e24381071aa6)))) (q (q (q (w 0xc7646786530b99 0x41e10581070021 0x1af22e6cd530021 0x19ee00885cd0bea) (w 0x273418a848b16ed 0x28c083867b0b92 0x2392083c1db0022 0x226a33dc8cd0c92)) (q (w 0x1b6619c833b132a 0x14be166852f12c9 0x1c6e35e80110fb6 0x1c6c324852f0f9d) (w 0x42297c0110d7a 0x244433b4485890a 0x1924435471b927e 0x192600880a310ba))) (q (q (w 0x42393ca950e35 0x1ee62e4875384a6 0x2ddc13c800903f5 0x9dc24580110146) (w 0x4405189cd0916 0x7ee3dc87530416 0x8643a9c0811395 0x1f8604083608f73)) (q (w 0x7ec41dc3330021 0x354c3f089ca83f7 0x193c44047e18022 0x243c1c0464f90ea) (w 0x272c05f80bb0236 0xc5418c8d5304ea 0x22060fd80110146 0x35c073852f0305))))) (q (q (q (q (w 0x4442c867b15ba 0xe243248259020e 0x1ea21c4c7e11102 0x9dc06385ed13aa) (w 0x27342e4831504ea 0x7ec1c480110146 0x446a986bc818f 0x9d62eb801883f7)) (q (w 0x420c6c3f50319 0xdb400842778bea 0x60c1c78a6086db 0xb7c47f83c90242) (w 0x1a9c35689830e0e 0x142c2c180730432 0x28c4e981a3079e 0xdfc0c143898022))) (q (q (w 0x299416f8c4b0242 0x274c35386a91306 0x1ee428880110146 0x31c4ab83890b6a) (w 0x277c0d184e304a6 0xbd405189d317a6 0xd841b683150c9e 0x440fd8d53020e)) (q (w 0x98c3a986d086ff 0x4405189d30346 0xe241bf80188713 0x193c17a8bd313be) (w 0xd8418e836d062a 0xdfe00881fb1aa6 0x31c2e8862f0665 0x440fd837f04a6)))) (q (q (q (w 0x5ca1c4c4f109c6 0x1254316801309ee 0x44129820b071e 0x5cc3a9874c82e7) (w 0x1d3c33882df0242 0x18bc2e884d70a7a 0x31c083821d0632 0x15ec2ae831d06c2)) (q (w 0x94c3f683cf06fe 0xe244ef82770c9e 0x5ce0fd80111aa6 0x2ac210ec5ad0a7d) (w 0x31c316834d066e 0x1fb42c3837f0af6 0x7ec6a9838913be 0x5ca13bc01104a6))) (q (q (w 0xf2a0b9c27705ea 0xf3c3a986d108ea 0x277c2c385250fda 0x25bc3a5853d09b2) (w 0x193c13182db0daa 0x354c4e982f5062a 0x9de00882530146 0x108c06b847f092d)) (q (w 0x18e434484851396 0x329c2548709163e 0x274c1a783ef0796 0x4412980a31aa6) (w 0x8643a3853c85bf 0xb7a19bc1a309b2 0x14141e7821d071e 0x277c2c385250fda))))))) (q (q (q (q (q (q (w 0x139c13b8753066e 0xdfc2ae81730032 0xc741b0810704a6 0x28c0fd8d5313a6) (w 0x1dcc6aa41738022 0x21f4329887483f7 0x1fdc32987ee843b 0x270409184fd04ef)) (q (w 0xb842e2812107ea 0x122c00c821d04c6 0x190405189cd0852 0x260c0b983bd0bb2) (w 0x8b410a86a71422 0x31c41d81fb020e 0x5cc2e480110416 0xb864a982da85bf))) (q (q (w 0xfd426b85bf04e9 0xdfe0b985c8866f 0x1b544c78a850429 0x27321c4c1070022) (w 0x3146a843c982e6 0xb6c1318019137e 0xb34214821d0712 0x31c08380a30792)) (q (w 0xdfc18a82f502e6 0x2702062c01105be 0x5cc13b848502d6 0x4416f837f0632) (w 0x8e451340c5818a 0x8e610c82150d96 0x5cc08380110146 0x1eb43298a0a85bf)))) (q (q (q (w 0x421bfc9c100de 0x35ac062438984a2 0x3144e080810a1e 0x176439340c582e6) (w 0x165436080170556 0x29142a0853d0676 0x136438d86a709d6 0x237a00bc5fd127e)) (q (w 0xcc21e4c8cd0ca6 0x5cc1de80110c1e 0x87400b83c907fa 0x6411680c5020e) (w 0x7ec0b9848b09ce 0xccc008820b018e 0x28c214831d0022 0x10a20fdc1730022))) (q (q (w 0xfbe00881730146 0x10a64df85ed13a9 0x3c06a806d166d 0x8642e18231055e) (w 0x17641098c3b052e 0x14a42838617033e 0xb2c13180c5020e 0xabc1d3406d8022)) (q (w 0x1b042a0853d0462 0x1b41e484d9002e 0x20c446d88a50f6a 0xc742fe8173020e) (w 0x5c03683c881ab 0x35432988fd0f5a 0xc740b981070416 0x5cc1bf82de802f))))) (q (q (q (q (w 0x11f423c8b2880db 0x12140368b1d0a52 0x1d2c33589f5002e 0xb6c36a86d3131e) (w 0x64273821d04c6 0x5cc06381070852 0xc5417a861f018a 0x5e1f7801103f6)) (q (w 0x27040b58c070909 0x7ec18c817304ee 0x5cc4e680170022 0x2a8200bc1730b92) (w 0xb2c008406d87ea 0xc641c48380818b 0x17240628331066a 0x5a063c0110b9a))) (q (q (w 0x273435e80110dca 0x94c36f40d5818e 0x1af44e68011020f 0x1e320b5c017018e) (w 0x82c008816b062a 0x31c35e89cd002e 0x16141298dca82d7 0x31c35e89cd002e)) (q (w 0x37fc2ab41738022 0x160c1b08c1700e6 0x5cc51685f10a16 0x144427d873d0d5e) (w 0x94c0568ab712ce 0x5c35e85750b0a 0x274c4ef81a3139a 0x135c00880a3018e)))) (q (q (q (w 0x41c06a816b09ca 0x5c06389cd0d7a 0xdb44e640178022 0x5c24380111a0a) (w 0x316062833480e7 0x177c4e640c78022 0x5c2438335018e 0x9140088073062a)) (q (w 0x1ce0088017090e 0x1af2063cb0b13f9 0x4412680c500e6 0x1cc2e48017090e) (w 0x29743528ab88023 0x1ce1398018802f 0x2264448830f1125 0x3560ea811e818b))) (q (q (w 0xc9c41c410783ae 0x1d6428c83d70b42 0x269a0b5c01107e6 0x91c62240018002) (w 0x278454e4173848a 0x19040b9879f188a 0x743a8879683f7 0x5dc0be81fb003b)) (q (w 0x4c00e41fb82f6 0x5f40bb817b03f6 0x55c5978a82803b 0x964263880301da) (w 0x44009826f003a 0x55e04987c681db 0x3b600980ed1409 0x1e7a04cc0990ec5)))))) (q (q (q (q (q (w 0x9c62241fb848a 0x74076809903f6 0x27440608bd4803b 0x224c00582f5114e) (w 0x287c01589e105b2 0x226416782470066 0x134c013817d0eee 0xae00e8641188a)) (q (w 0xac3cf8cd313f1 0x1aac4bc87628057 0x2812015c02b140a 0xc4c64e40998026) (w 0xac00980990d56 0x1d443b1401d803a 0x4c50280130057 0x3b60158a048133))) (q (q (w 0x7432082470901 0x7ee0518c450132 0x1e7a109ca310131 0x91c109421d8496) (w 0xd9c63842318132 0x11ac30b8aeb03b6 0xbec3c0880b0a22 0x176426684a1093a)) (q (w 0x35ec4e8864b0e0e 0x60c2fe881711e6 0x20543ff8811098e 0x207417e81fb1006) (w 0x874403801d100a 0x4404c80ed0426 0x9ce11886411886 0x1ac0cf897302d1)))) (q (q (q (w 0x19040ed8227044a 0x13cc1b9878e844f 0x13342658abd0de2 0x8d42ec8a090896) (w 0x89c62d8ac709ae 0x260c4d587590cd6 0x3e41f9898d0cde 0x15144498d7b0abe)) (q (w 0x209444c886d01ce 0x9cc0be877710aa 0x131c0c185fd0462 0x84c10e81fb003a) (w 0x76008809901da 0x1d2204cc0111315 0x65432840ed8022 0x239a0fdc1970332))) (q (q (w 0xb0c32b421399e6 0x9ce0428ad68463 0xae41318211043d 0x272440d42118022) (w 0x9de2048018843f 0x62157c5d10031 0x174c00c42df8b9e 0xd862ea8018863b)) (q (w 0x17da1b3c4e10031 0x255400c436d8b6e 0xe262db84e686ff 0x9e2194c0110651) (w 0x17b400c42798b6e 0xf260088608874f 0x18121ebc0110c15 0x4430343ef8022))))) (q (q (q (q (w 0x101620280188813 0x62208c5b70821 0x442cf440f881e 0x11ae008859a8853) (w 0x167223ac0110c55 0x44313447f8022 0x122e00884d4890b 0x6226ac0110c51)) (q (w 0x17bc00c426f84de 0x9c6138801889c3 0x62273c0110b41 0x16dc27244f394c2) (w 0x13de2db8a3489cb 0x62287caa70031 0x4454145298de6 0x151649d80188a5f))) (q (q (w 0x1bc22abca930031 0x441f945838022 0x1656008892287e7 0x18fa2cdc01116bd) (w 0x444c6459d8022 0x16860088a9a8b3f 0x1e222d6c0111af5 0x1c1400c45b58022)) (q (w 0x171647d80188b7f 0x622e4c5b70e81 0x2ff400c45cd979a 0x17465b480188b9f) (w 0x30c22e9cc290031 0x2d1400c45d58b6e 0x17b662b80188baf 0x622f7c5b70c61)))) (q (q (q (w 0x4449745f19816 0x18160088abe8bef 0x62303cc0f0031 0x12e400c4609937e) (w 0x182e54680188973 0x34fa307ccf90031 0x307400c46278b6e 0x18ae59680188c53)) (q (w 0x62316c0110ec1 0x358400c46319ac6 0x19262db8b7a8c7f 0x62327c011107d) (w 0x26bc00c46519bb2 0x195e33980188ca7 0x2b2a339c5b71945 0x36b400c467b8022))) (q (q (w 0x1a9600888408d13 0x37da356c0111599 0x444d046bd8022 0x1b2e0088ad28d83) (w 0x2dda368c01112c5 0x4449346d38b6e 0x8d611a80188dab 0x20da372c0111515)) (q (w 0x72c00c46f18b6e 0x1bce00888388397 0x2302183c011060d 0x4404647058b6e) (w 0x1c6e45f8018811b 0x130a0bac5b702e9 0x16dc0fb44c38b6e 0x30e061801883ef)))))))) (q (q (q (q (q (q (q (w 0x62a16cc2d90031 0x145c00c418b8022 0x6160c280188a2f 0x62093c5b7024d) (w 0x16dc2844727952e 0x1cf60088aba8a13 0x622d4c0110b51 0x271400c47418f52)) (q (w 0xfe61fc80188e8f 0x6215cc0110571 0x4456d4749916e 0x1d3e0088a668e9b) (w 0x1eda07dc01101f5 0x13400c47538022 0xec61d88018809b 0x4f23b0c5b71a79))) (q (q (w 0x441b9413d8b6e 0x1a862db86a086e7 0xf723b4c0110ed1 0x4450443dd8022) (w 0x1e265e580188ee7 0x623cbc5b71105 0x440c84387870e 0x1ea600889288323)) (q (w 0x2b0a3dbc01116d5 0x4416047b98022 0x1f1e0088a5a8583 0x623bfc0110efd) (w 0x2a6400c47e194d2 0x180e0088602906f 0xea241cc01114e9 0x1cb400c43a98022)))) (q (q (q (w 0x20ee54880188e5b 0x189241fc0111359 0x16dc51b46258022 0x22060088a6a9083) (w 0x621bbc01106ed 0x206400c488394f2 0x15e2db80569033 0x620dfc1bf0031)) (q (w 0x441ea43b38766 0x10d6008843487ab 0x15fa13ec01104f9 0x7400c40118022) (w 0x762a386f88033 0x31e2c4824d018d 0x15fe0f886a11075 0x36c2204c5db0811))) (q (q (w 0x10a22dbc5b509b2 0x1be640b880f1256 0x97c28e82850ed1 0x4f2444c59d0ce2) (w 0x14ba44ac85504c6 0x98c3d448b784c6 0x230603e8168917f 0x21743f181711005)) (q (w 0x2eec0c084848fc7 0x26642cf41818bb6 0x21740bb87c291a7 0xc4c0be885491ef) (w 0x12bc5da83b502ba 0x4e442e891908ee 0x29f247dc8f70fc6 0x22d430148fd8556))))) (q (q (q (q (w 0x285c43283ef07ea 0x21ac12c8b751a06 0x1e842fa87570626 0x21a40be817b10aa) (w 0x1dd442e87e308b6 0x22d62cf89f507e6 0x2ed420883b5130d 0x11f423d8aab095e)) (q (w 0x23dc47d88b51692 0xed640187e30272 0x5f43e1890910a9 0x94448e48b582ee) (w 0x1f0c42a87a102aa 0x5dc0be817b116a 0x1f04401885d0fc6 0xc645dd886a916b))) (q (q (w 0xc0467048f785ea 0x217c53e8d37060a 0x23ee434845b1042 0x5f447d84b110d5) (w 0x1f8c24d88b502ee 0xed4429880310ba 0x5dc58687c2916b 0x21a442e87e311ee)) (q (w 0x23de42a83f30f06 0xcc41558a3f0b29 0x2aca47dc45b0632 0xc3c28c856b04be) (w 0x25d44328b151262 0x217c19882f5090a 0xfbc15588571042 0x340c53e84a1093a)))) (q (q (q (w 0x215447b88fb10d6 0x21a442e87e308b6 0x27d41f987830eea 0x200c42e817d0b3e) (w 0xed645a83b510a6 0x21522b5cb890f85 0x15ac3f1884d0532 0x217e66e87a09043)) (q (w 0x944432c84d10a9 0x2192435c0a710d3 0x23de3f1814f065a 0x2154196814d19f5) (w 0xe0c1a6884d083e 0x1f8c1dd88f7023e 0x21a404f409d813a 0x6121c1c86b013a))) (q (q (w 0x4740448bd1076a 0x2c9c010801f03b2 0xcb43cf81530296 0x334285884d10aa) (w 0x1f8c1c1809b019e 0x2f400f800a8137 0x26c590811500a2 0x26e1c187e3013a)) (q (w 0x124a04ec2510151 0x27404b832d02aa 0x30405e884d10aa 0x7c04d87e30016) (w 0x13ca04bc383022a 0x1440818159116a 0x25c004805f00aa 0x1f8c08f8115003e)))))) (q (q (q (q (q (w 0x23dc054401f8706 0xb24434801f0136 0x217c019884d10aa 0x4c6e08864803f) (w 0x96418e401f803e 0x25e1fa82de80a3 0x140200fc01f0ad5 0x24b42da409b849e)) (q (w 0x1fcc0c4888e813b 0x52e09086e4817b 0x2dba1c1cd4310e5 0x30ec40243b596fe) (w 0x196c2f545018f2a 0x1a44334876d0e8a 0x15b423a456b855a 0x196e1ef848a8adb))) (q (q (w 0x5614980150521 0x142c1a680350151 0xedc3cc429384ae 0x47a1dbc2570af6) (w 0x47a3ccc2c9005a 0x109c21782c90066 0xa4c01a8068885f 0x1aac217850b069a)) (q (w 0xe041db8257101e 0x2c0408d4069928e 0x251c1c0825700d2 0x12dc40940698962) (w 0x1162149c19f0346 0x8443a943b788c6 0x10be258811a8423 0x88621784b10441)))) (q (q (q (w 0xbfc0f18de50421 0x210c37282b90606 0x227c43a81231b82 0x20840b8882b1196) (w 0x85217fc2070146 0xb5c1408311040a 0x136c46e85c28607 0xb6c32781dd0623)) (q (w 0x199439886dd0606 0x58c09481a30342 0x84429782970256 0x19c436486af04c6) (w 0xc0e2cf89f50b3a 0xa1461d8c410b85 0x19946f287310502 0x1b9415c81dd03c6))) (q (q (w 0x38c06e81610f52 0x167c36489f50606 0x121a06ec2630b3a 0x1fa43f280dd1b82) (w 0x187c17f87df0fe2 0x81c05188210642 0x34449b803681bb 0xcc25484ad0c92)) (q (w 0x193c0ed88150592 0x201417a863305b6 0x16743388b1f040e 0x20141318dc1090e) (w 0x28c410820701ba 0xde1c08221128e 0x18fa05ec0bd1199 0x174c23480c3017e))))) (q (q (q (q (w 0x1462ec805081a3 0x15d42df83b50699 0x181206ec3670e4a 0x13e2071c3f7083a) (w 0x9e2103c37906aa 0x2ee176815b0176 0xa5c13cc6c90b39 0xbe0178114850b)) (q (w 0x35b217fc73902d9 0x89411481f10712 0x1b9c19443038c82 0x31444b43b58b3a) (w 0x29744d585a0818b 0x10be2af85b687ef 0x141a234c20303d9 0x234c21f44a98b16))) (q (q (w 0x12b6406881b08c6 0x166027805902b1 0x224a2e9c7670b59 0x19dc3d9463382fa) (w 0xbea31fc7a10f62 0x20543cd88171a5a 0x20140bb87c485f7 0x16602c89468c93)) (q (w 0x1e743d9827d0f75 0x19de3d187a70f5e 0x2772198ca430661 0x43409b891900c6) (w 0x28c00280fd0206 0x4360e7833480c7 0x28c00280fd021e 0x43c164811e821f)))) (q (q (q (w 0x18c051800501fa 0x13e0278330821f 0x3fe002815101fd 0x2ad41f8827b0719) (w 0x42402780ff02ba 0x91400981d1163e 0x18c081810b065a 0x28c00280fd021e)) (q (w 0xe342268492809f 0x83448540ff83a2 0x16a417d863f144e 0x151c65285c5003a) (w 0x1674357859f14ca 0x3fc52c81d90a22 0xc6400280a30386 0x4c1f88313090e))) (q (q (w 0x741b1852a803b 0x7e402e401d87e2 0x741a68ca50736 0x3704189808b0026) (w 0x42408580630206 0x28c00280fd019e 0x43c027814f02a6 0x3f4087810b15be)) (q (w 0x1a3200ec0a3000a 0x121c2a387530616 0x72027c59d0d5e 0x1407e8101026e) (w 0x95c4b4401d8146 0xd2c1cc85c880c7 0x3f665683348117 0xd4a07fc5d905bd))))))) (q (q (q (q (q (w 0x4263a9811b0242 0x1ac2be8c87148d 0x98c43a85430212 0x73448382c104b2) (w 0xb243e780d703a6 0x42e051885d101e 0x2a1c54783150c0d 0x964084806b0452)) (q (w 0x203c3e780d70582 0x73448380a310ba 0x42608581c70592 0x9644668ddf055d) (w 0xb042c78a87122e 0x42c0848cad0b3e 0x28c46882ab0592 0x4264b0890711aa))) (q (q (w 0x9341998315018d 0x93419a8cad018f 0xbb2084c1090b12 0x42e17a83230caa) (w 0x2bda087c68715f9 0x163c524414f898e 0x70e2c488171446 0x144c26b89391025)) (q (w 0x23cc511853d0a22 0x205440e880f102e 0x168452283f30eb2 0x73c4ff89bc839f) (w 0x1d640e18b3d03b6 0x203c0c3835f07e6 0x70c013823c8387 0x205c40e88150f02)))) (q (q (q (w 0x16aa0e1c80f10f6 0x1b6440441cf804e 0x20f20e9c5ad0e0e 0x31e29a81d3018e) (w 0xcec24381e501f5 0xf320e9c86f067e 0x3ec38381db1baa 0x93444d81f98b5a)) (q (w 0xcec19c80c703a6 0x7e2063c587067e 0x74e19f833b0672 0x1c1c1e68095078d) (w 0x1e9c19d83390b5a 0x2562c381d3049e 0x1c1c0e9c9951011 0x121c19d83390e5e))) (q (q (w 0x25644d80c7012a 0x5dc4428dc10f91 0x4cc0ad40c782fa 0x31c44f41f9956a) (w 0x4c0bb87c8818f 0x228c3c8889f018e 0x1e9a04ac809012a 0x1c41e785110bfe)) (q (w 0x24b41e683c709f2 0x39c195871d12de 0x227419f833b0672 0x1c640480951142) (w 0x1cec383833b03a5 0xcfc41e81a309fe 0x226c04a88a10672 0x16244af8070812b))))) (q (q (q (q (w 0xda038c0951136 0x240c44f40378962 0xcec19c85b512de 0x1c603888a51136) (w 0x28c442817d1011 0x1c644f807110ae 0x139a04ac2490451 0x4ec00540c787b2)) (q (w 0x4ee0dd81f308aa 0x2562c781b30129 0x14320ddc50b0b61 0x5dc46b41d38a46) (w 0x7d40da800a847b 0x12e0258d4a84f7 0x207217dc6411371 0x1e432c423d847a))) (q (q (w 0x20b218ac07100fe 0xcae0ca819b1b3e 0x1ac11482cf1365 0x311415f88ff048e) (w 0x16d44b78641099e 0x131c22d80130306 0x27427d43318ede 0xcce25d879a813b)) (q (w 0x4c19cc2c30e09 0xcfe0bd88168677 0xd2e57187070e5d 0x224a125c24b1125) (w 0x5dc46843538b82 0x5ec3da435f902e 0x205c1af87d5180e 0x205c468863311a2)))) (q (w 0x15442a088e686bf 0x135424d8497071e 0xfcc2da87830e96 0x146a1c6c1db09ae) (w 0x69c33243f18e8a 0x39c57e829711ba 0x44d80e2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,103375628089502813672095751),(1,14794586003383372562438),(8,67103500078485134052352042),(9,14966702233),(10,93702598165047054264844334),(11,7708211981450365066373799678328892),(12,9298280538114655928417),(14,869281049879920779),(15,1490998),(18,1080966727188471920),(19,102816082436126),(20,109413756493959),(21,16711688344),(23,828746454143238279),(24,7969898747490334834823),(27,16980353139),(29,1121499123901980838),(30,8486502173637977514081),(37,8486321985116822626319),(38,999901933895303246),(39,72544183090869444418945046),(40,115456573587507),(43,1040432126954569774),(44,990903531337842827),(48,616559730283776518244101374091),(49,8892253987565024190600),(51,13624279181),(52,16980517085),(54,1932160244524965910),(56,67),(57,842266599142613106),(68,131957033410763),(69,8670969634721407541363),(70,74962256289212361784475745),(73,10201079832),(74,132506654728334),(75,134155586125907),(76,11806425149670160793647),(77,75264524673625268143120529),(78,57181517660198),(81,1581239),(86,139104396075216),(90,2028471242300489109506482273075206),(92,963870385950072966),(93,66497856896849515814010995),(94,126456723374182),(97,124255217016946),(98,623996742056138868812214173756),(99,13577312602189237706800),(100,2332724718724998253256490438705158),(104,1017931725769457778),(106,1049457470701994120),(108,963870386016215063),(110,9335137999664885588082),(113,517967839459205205),(118,62129386946608),(124,3408064),(125,58830449360938),(126,8781704127513907036335),(127,124258907758706),(128,16174817433),(131,128107601404052),(132,128655813894240),(133,767579347320991777959719657503),(134,12953518217),(135,6288161053426657768778425201737759),(136,1121528814205984994),(141,10470227999),(146,1666466567536140338),(147,1044962120431878259),(151,163425615864559321056148537350),(157,8670987630975894544551),(158,70730646814484620961644594),(165,698121168188039223),(167,15772344495),(171,12886147096),(180,1288046537603203086),(181,4464621020979418177601),(182,127005874454574),(185,1450159),(186,1139547061341495411),(191,126456790638694),(192,517249969361716922252418927612285914939420),(193,1753174),(194,120960709116018),(195,106115557187614),(197,463901001343385614),(198,1364706691409035286),(200,64684246648839161850224670),(206,1819509228529090594),(210,9150449853955188408377),(212,1080969470195408960),(213,1324114368627269638),(214,1324114369164140550),(215,12282290222),(221,8892402629995918655633),(223,8671010163816297185394),(225,623994323982927032694797705246),(229,1139547607271792754),(231,102816081780766),(233,8892402627246401568934),(244,13355924648406880313355),(245,9150287690829002579996),(246,10994736881380184383498),(249,129207784300683),(251,8191318250110523105395),(252,900823290104414355),(253,247723820377620494),(259,13208332681419567013961),(263,130845172359183),(264,34758794277445106609111062),(265,9150666053128802877545),(269,11437413719096663924786),(270,1121502421832638609),(271,1116976276981882910),(272,16980353176),(275,51513386157986591166732587204241252374),(280,1085490118025142425),(282,1099002566376079474),(284,747788327763868571996120236046),(286,16912449561),(287,247607352588871974385875173392),(288,277328793864097632646026510352),(293,8855234388731628486720),(307,1085498366912733360),(308,282281160255058913433468895271),(309,11289920815357093109778),(310,7708211985078360140937538699092066),(311,102816619585650),(312,100617327632498),(313,61057211016662830317445259),(314,124258908258418),(315,14430134386),(316,311),(317,8670811988390598467730),(318,20771479611373917140677596261455773727),(322,30239925518358),(323,127243722429311588778786836),(329,71939425100645517438017566),(332,139101174210713),(333,864787895008985224),(334,15436472422),(335,1058442681200550027),(340,13651153631026661310514),(343,134155586650226),(348,517946396431958042),(350,14020088512500851777563),(351,126456722931809),(352,1116992773347344434),(364,6936818041062914310258),(367,134155586912370),(368,52174227238944534428444760434744049670),(370,14429650968),(372,777500097337560583866520404027),(373,11142342363015744405542),(381,8670974120176542671014),(383,1040454122355482688),(385,571995703660337936026660290675),(387,14020088505352482938909),(388,15089999657227778498594),(389,1080943078694838302),(390,12618036865563303231567),(391,4612231017211802509372),(392,67133519155187911042231414372339908647),(394,14351922699557398528015),(398,134154512908402),(399,76170997470230226033410202),(404,1441187618913452080),(405,1612415116274950179),(407,122406174417886809864421391),(408,75264118777692852807540825),(409,826987471372606326464984768542),(411,97863179329587),(412,837770147750158451),(413,1004404983767179379),(414,37783396483986388673036367),(415,131948912320529),(416,12027736546106740891654),(417,11437499272096353927190),(418,14794739153262386675778),(421,7083910055710064762911),(425,16107700336),(429,76170444067907463783071892),(431,1966192),(432,1099002567986659442),(435,129208120270962),(437,1035927976296177703),(438,136355885252723),(439,999920077314154635),(441,1657386792527667271),(443,170161124192880507379636556270046649131042),(446,74961592138866218084008086),(447,842271545871089778),(448,1278096),(449,6288076871688347216290288232751126),(451,9334894770645156020338),(452,15705333875),(453,1139543212648366288),(454,4868340393129151474256454727106620),(458,1486230763086635018),(459,1486246156249423882),(467,139104933027954),(468,1393959929221801902705929776795895486736629794),(471,923349533773119624),(472,1121523313359118450),(473,121510330515570),(474,35738154893360),(475,4464621029226963460152),(478,1139544862251368636),(479,7674710322558048206879),(480,131954281152609),(482,16912711804),(483,1504246261309063238),(484,1693419988130136120),(485,1504246261309030414),(486,1504245711217672206),(488,102265051160634),(490,931042135182645058132087799873),(491,1693419987324829752),(494,4169428079254035374094),(498,2028478670243140771177216585777168),(501,1414234198319259698),(502,6241787934),(503,1693419988130267224),(504,1837530227665584200),(505,413),(507,563012083009683516),(508,76473745654662473360932978),(510,1071984270166999217),(511,1522279351851835410),(512,114852565094406983399596124),(513,14315123794700279316514),(514,14295916658),(516,13872514559911175979064),(518,9298240007917839073450),(519,14161174642),(520,963886882650996851),(528,9335174026812032729202),(532,1657386792527724592),(534,1067421837338091579),(535,4612203994514123972650),(536,16643981377),(537,73752592536779443454320793),(538,20771357899574858552920570202153041951),(542,1540279456911474758),(543,1540279456911474710),(544,1540279456911376406),(545,1540278906820018198),(546,12322934001327489499150),(547,75264524642103368145567896),(548,12618009843414642122777),(549,563013732679901276),(550,421969577030705656456758333513648002187274),(551,8892402616801242251409),(552,28455182449),(553,1085494516071473297),(556,544997684231733304),(564,10994750418568285085706),(565,1657386792527921232),(566,16175161559),(567,911200040096166707217247764527),(570,1711436585126035516),(575,1657386792527921200),(576,8781704123665415012527),(577,74961592165889465115672726),(578,1711436585663037500),(579,1425454),(580,16107405424),(581,1585320401323098192),(591,707145415577936006),(594,247617025508219547944967749660),(595,307039356319737415769300418588),(596,1058473471284887718),(598,9150548884212012007446),(601,139103053611165),(603,1071983720075436198),(604,118761685311602),(606,508960090381549647),(607,74962256289195862197280815),(608,465561775529117575319551556915063255744546),(609,8781690634856966840435),(610,827018908129600988872463540271),(612,1522281003132542994),(616,130857387704391),(617,12886179937),(618,1711436585662906428),(621,194620672491619),(622,194621209362531),(623,194621209395299),(624,136905641074802),(626,15436898419),(627,1657386792259289136),(633,118211057238130),(635,136355885293683),(638,1139532765609566362),(640,93698613726890970654892070),(641,100949106358957323512569887),(644,8634076143272768921715),(645,132505379938449),(647,1017935575871864946),(651,1053964373361074290),(654,11585037196439035723823),(655,91276076326414622486913038),(660,9298276030116244635762),(663,30790016974870),(664,990897483755503756),(669,1630361895557537869),(674,1139547610761887858),(675,9664061455),(677,15906463915),(678,1396214294466838550),(679,113643491678320666228826199),(683,842273746773524594),(689,9298280541963685781730),(691,1139516821147566234),(693,276899572657911084732245871725231149004965029429477410),(694,14020088496555383291949),(695,53198528998288098205958278),(696,307042076882487431396084695084),(697,13429788193594314154028),(699,297135834935421606908995584024),(702,106115422879901),(703,581888342461598770553766887558),(705,396364600662482975),(714,66528238829624),(716,1040432681274704047),(717,931039717331005828323848421448),(718,432),(719,420),(720,416),(721,16644178040),(722,139104932995102),(723,1139547611097522392),(726,428),(730,424),(731,517973337956999210),(733,71031291772857638706036870),(735,139104060350578),(740,8191345278307035332723),(741,931005871798895162593184219232),(742,999910180501217394),(743,1058472920589443186),(744,999920074092601458),(745,47834259308566),(746,837770146072379507),(747,76171182131349938308202610),(750,297137952068374072137590857799),(751,1139543209359646895),(755,1085463728604979342),(756,13724936101522781667380),(757,921139219441970303187357696050),(758,9335052412577918435442),(759,134705007009907),(760,8671010165468786425970),(762,16980123835),(763,517972787932479526),(764,999917878961627271),(765,1278104),(768,139100771729565),(769,309521584070648512699276427352),(770,63779392733266),(771,1135043460707270770),(772,1139547610090455154),(773,842274297670320242),(774,100616522227758),(775,76171477274727327435513970),(776,9187564034975346139281),(777,111228259463236327041671215),(778,9335174031760506552529),(786,170161290326085189071339066581334964437026),(787,1135044010798751859),(788,8338874179505261527154),(789,1139547610761724018),(790,32989308665882),(792,118211527385202),(795,8228076619823022727334),(802,563016481593196636),(803,1058448728581857422),(804,102264782725178),(805,563009333223759931),(806,76473561187231633413480624),(807,481918149437308975),(808,1139547609687883890),(809,1139547609419415666),(811,1139547607271874674),(812,14351864145614343323654),(813,12987016787981905887309),(814,14499438098204019736582),(815,14647012050793696149510),(816,1747451634491162658),(817,282280554242613596177798807570),(818,14942159955973048975366),(819,15089733908562725388294),(820,1842027226665943074),(821,3449143),(822,31435871654542306642878486),(823,3514655),(824,3547451),(825,1135044007644422259),(827,5111746632278970288113842705915920),(829,20771215838525594552040946039781605407),(830,10470162529),(833,3318043),(834,257522661221303457866307723295),(835,1116998272918749241),(836,999920076105867378),(837,3318049),(839,1787984031137497122),(840,1805998429646979106),(841,14499591248083033849922),(842,3187043),(843,886401642377635721902182555727),(844,3186983),(847,1346631267655188514),(848,6899902032168378056819),(850,517972787932512298),(853,10470228065),(854,26391433527334),(855,3547439),(857,1139547611365736648),(858,277328794306833002863205302288),(859,11437526296992653131814),(860,14315123807345938333762),(862,206716307021912),(863,3383607),(864,463901001410535438),(865,102258474082319),(868,3547447),(869,32989308600346),(872,34760565381070958293868591),(873,846779546498056307),(874,36573843430029008950460454),(875,14942313105852063088706),(877,111230473072524620821037086),(879,1139543212648005808),(880,11806479192865622130736),(882,517946946456313882),(883,3547457),(884,1058467972988420301),(885,8892389112049741201553),(886,1139532765609853082),(887,3318099),(888,7505115550093174195750185911320626),(889,66527433523256),(890,15052993570294320398402),(892,13577884581332884258846),(893,1080990361923018823),(896,109417084915129649931599914),(898,837770698043023475),(899,3514703),(902,136905372565657),(904,8191178623677325320289),(906,122408203798455938494070850),(908,9335174030110903435477),(909,124257096065138),(911,3514711),(912,1121518915044114607),(913,1139543212648243404),(914,132506923581645),(915,842273747041992818),(917,8781695141208057888977),(918,139104932790386),(919,3506368),(922,100949475365906288218857546),(923,100615582834826),(926,589385676195812714046778662438842814054414),(928,1139547610090717298),(929,9335137998015013806255),(931,1139547610493419634),(932,1058473471284396146),(933,3481963),(934,463919145969901590),(935,36574286156372784414244886),(936,16711688337),(937,17044175241230),(939,106115422896285),(941,103375628089502813068115986),(942,3481969),(943,1135039612953878704),(944,1135044010865786995),(945,1245328),(946,7969930299079227023496),(948,63779392602162),(949,767589927746594993310368456754),(951,1572942),(953,14020088509751536082989),(955,128655746220063),(956,1053964371146162323),(957,990910129078771846),(959,481918149437284378),(960,563012083009585200),(962,15705047146),(963,8486367065094702358570),(964,1121520566325100658),(965,199018785882147),(966,9335137998015013798062),(967,36271648864101102147436578),(968,16175161566),(969,1121530461929537689),(970,11437373169657520111647),(971,8191318250108308570227),(972,7969862718693181628551),(975,136902151110809),(980,481917599077490714),(981,100615582810247),(987,14020088509751939129436),(988,544999332492271641),(990,12323339334091253866566),(992,14832836817),(995,3800385095994014294027),(1003,123323051687096784127180818),(1008,1058472916428152946),(1014,132506654998704),(1018,108208011521560239841525790),(1020,20771641885506027784754795814830170146),(1024,10551893420373029634070),(1036,76171477220684131839893618),(1039,1085494517279621265),(1044,1121523314298642585),(1049,8191277716612352000139),(1051,1058472920589369458),(1052,32342566095827116572925966),(1053,71031291772857637833588850),(1055,13577312604387119996975),(1056,116010692010099),(1058,309521584144435491191459954722),(1059,16644571256),(1060,116009685147786),(1061,67103389843900151025049739),(1063,7674552679528794251400),(1064,1058448728716075162),(1068,1135039612953878721),(1069,9298280541963685781680),(1072,12618608874393092939858),(1075,122105677195626758332080162),(1085,131947905556510),(1087,131948911910927),(1088,37782879758955350617096239),(1089,118207097659506),(1092,4243233067197262110767),(1098,579425458704555253046377447483),(1107,6789108968389319221384),(1108,117570471175457090184601610),(1112,136904701427887),(1115,517946396499173398),(1118,1116998272918429726),(1119,4243233054552609906714),(1120,10551893411576601034759),(1121,132506654998721),(1122,12953460782),(1123,869297544232149145),(1124,7464521003396424265348751452274735),(1129,343),(1134,1819518574713471015),(1136,6789108968389319221393),(1140,132506655146167),(1143,1139532765072941213),(1145,1080992561818869790),(1146,16711876801),(1150,833234658661392472),(1151,12322888959833724805134),(1152,13577366650333038387277),(1153,12322934001327489499206),(1154,1080992561818869856),(1155,16711688367),(1158,3383655),(1161,1117019159009239136),(1162,1058470170803527855),(1163,3449209),(1164,119311441690777),(1165,13872496542763753201752),(1166,936845489785151628),(1167,3088719),(1170,14020088509751603503133),(1173,1080943081916342302),(1174,3481959),(1177,1697887849535553558),(1178,999917328266371207),(1179,119311240405195),(1182,4612194984015663063088),(1183,11142297321521979711530),(1184,828762948495417479),(1185,13577348635934797389872),(1186,8154379716068944035988),(1187,1573020),(1188,16980123805),(1189,247607957310063223079140941863),(1191,11142315338119512449038),(1192,1117010367815032890),(1193,247607957310063223078939344902),(1196,14020088512500382261301),(1197,7933018772341022417032),(1198,13208413754460270772294),(1200,12953518255),(1203,1139543212648112304),(1204,8892253978219175354504),(1205,851266649557827614),(1206,3514721),(1207,3481935),(1208,4237634337359761803772718864011480146561564706),(1209,93693927983656080322551830),(1210,16174817464),(1211,76171514199768713013952688),(1213,7674638264415126954119),(1214,24181431311148993462222862),(1215,8670811983992216232071),(1216,10537361542),(1217,3416379),(1218,851266649558089786),(1220,111225344855148633803726895),(1223,3481903),(1224,136349643120727),(1225,113643639274792352479641625),(1226,12322780866295170981919),(1227,26297162157928486757777430),(1228,3449175),(1229,136353804386393),(1230,963870386218524806),(1231,13577366650333038239821),(1233,26599578134329822517215302),(1236,614087780911395617997314596928),(1237,3416445),(1240,869297543829495962),(1242,1071983716048068679),(1243,106115489980568),(1245,16175128798),(1249,3383631),(1251,117570471193471488694116358),(1255,126449676247070),(1256,563013732679901244),(1259,13208413754460270542886),(1260,136905574113433),(1261,1053968764360220768),(1262,923324245609709708),(1264,8781492448984833335435),(1265,9298240006267967332527),(1266,1035930179346415643),(1267,67103352950441142543343768),(1268,842274297670213779),(1269,33853797224871843798024226),(1270,1135039063197065312),(1271,123314123386405015691821122),(1272,15436284006),(1273,12617969311018801094687),(1274,3449203),(1275,792727552393306248),(1277,1121523313090437255),(1278,9298244511517399384240),(1281,1121528813870252208),(1282,1573016),(1283,264949393987766175309473398790),(1286,13872496542762679066649),(1287,1135043453391888414),(1288,3416435),(1289,11142315338119445266446),(1290,9150639008432972570679),(1291,13651153631026661179442),(1292,105557411618831),(1293,8633859946850014077069),(1294,13208332681418425950255),(1295,122607291736199),(1298,7932928700348475007112),(1299,8855473083357954695207),(1301,139102985822269),(1303,8892402627797499715784),(1305,100949475365906288218857486),(1308,7969930299079226622057),(1309,64473683330876377718920003313610309666),(1310,12886147169),(1311,139102986403957),(1312,999920077649698963),(1314,3416427),(1317,547222695745580433061920735368),(1318,111225787599529898595065903),(1319,7464521003396424265348751385165871),(1320,108202661326189092844003375),(1322,1612416766616289350),(1323,11142698173774585741350),(1327,11437373171306787553299),(1329,959382729375531144),(1330,3449191),(1335,91277847448039477437923375),(1336,1932087675817869326),(1337,1053964373361049804),(1339,8634112159971199967296),(1341,16712106200),(1342,563016481593032760),(1343,1914056233065988110),(1344,100617260687510),(1346,12953518129),(1348,1035945574924869696),(1351,1581244),(1359,8296332496021207130562548075782162),(1360,1932092624492707862),(1361,1139539913240846490),(1362,1139539910891790493),(1364,103375628089503363965288518),(1365,122059885224090),(1366,4612231016111216959567),(1367,55497419007051623021921723318199173186),(1370,14832697501),(1372,13356005721448725102666),(1376,1139541563380875469),(1378,12987070831177098764368),(1379,563012083009732650),(1383,76171182144862937690120394),(1384,12282175623),(1391,12953518225),(1392,12323366372182095224911),(1393,12322785372643577421855),(1394,1071953480082833547),(1397,36271648796553706618847303),(1398,8781492448984833540251),(1399,130857387704518),(1400,106115422945437),(1401,8670969634720803414173),(1403,15772401839),(1404,1139544862318362829),(1406,11437373169657520209951),(1416,544988887400505424),(1418,2535600816102142132265419658395682),(1419,106115489988761),(1423,106115489800337),(1425,129208119345182),(1426,122060555894867),(1434,1139544860908806301),(1435,3652689537965578338310),(1436,12618009843415447429145),(1437,136903762043084),(1439,123314603015258981840576578),(1443,1080986518665691167),(1444,136903761952921),(1446,111225787599529900205940815),(1447,9335151511563212128460),(1448,122060556288027),(1451,75264524673637914204881096),(1453,999917328870269063),(1457,1121523865061171353),(1458,1049457472782409878),(1464,1139540462862344349),(1466,132504104698001),(1470,1085497818096500936),(1473,2908499),(1488,972878135094853777),(1489,1121515064739938449),(1490,1062978719843696715),(1492,999920077649698973),(1494,130307027779789),(1498,999910181373714586),(1500,76473708738656327737770163),(1502,123616834470152191827386402),(1503,93696068076206599713513494),(1505,297140974714950986839901093940),(1506,1071957328373358734),(1511,136354006221005),(1512,1117020815256895700),(1517,136904701575321),(1518,136905574113463),(1523,123615100291544634567647238),(1525,1950089428668301334),(1527,117269494144196338226946082),(1529,122105197422654854925770786),(1530,106115422830749),(1536,122060556288147),(1539,12953264273),(1542,127005405601962),(1545,1139532765609918618),(1548,999918428382363802),(1552,8486502191235264069766),(1555,106115489988665),(1559,71939757254709658328088714),(1565,11437499272096421175334),(1566,111225640025577860217970735),(1569,9298280541963954241712),(1570,1573008),(1571,8781690634858845749391),(1573,108202698242195238399959087),(1574,1139532765072695450),(1578,1085464278964977830),(1581,11585118260682304167978),(1582,15503966383),(1585,8781690634858845749382),(1594,1139543212648366256),(1595,224308023312483),(1597,1053964372689502346),(1599,1058473471284658342),(1601,16175194339),(1604,999910180568653971),(1605,16711688368),(1607,76171219011303095710113958),(1611,96217066512527),(1612,96218677125255),(1614,1053945679448522926),(1616,136905573728423),(1618,1058467972987986059),(1621,8781704123664945242278),(1624,138548935098399),(1625,7969898747490334834833),(1626,139100771664029),(1630,13355929156955920621615),(1642,113643491624268673533354039),(1650,11437850617188719050774),(1652,1035890043547951183),(1655,9002839832431151603742),(1669,999920077112828061),(1670,936845489785151630),(1678,8191349782456284315798),(1680,136903225057464),(1687,122059884806219),(1691,563016481593065532),(1693,127001244287006),(1696,511805451490984386646572047264784639754274),(1697,11437499272096421175318),(1700,100617059246230),(1701,1035927975088218151),(1703,15975362285431414972430),(1705,16712081601),(1708,1630433370859986986),(1717,6442835983),(1718,8523413698179507732623),(1727,122601989398551),(1728,109412398870107956040917039),(1730,106115489980561),(1735,122408351372412926619615298),(1737,123315045737123898500644930),(1738,837770698042949747),(1741,50180425894264476946820393908281098274),(1744,123617129618052973334986786),(1756,562985691509047338),(1758,770184260119650354),(1759,16175055023),(1760,12953444505),(1768,1328616869145706530),(1774,13872496542763753201720),(1777,6288294709540321106910483858055195),(1784,503638508511097502809358322312611524608034),(1798,9187564034979037544632),(1801,918844285683703957),(1803,959353042628714636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569750 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3e2fb828f0885 0x2a222ac0f11a39 0xb6a25dc3cf045a 0xfac196451b85ea) (w 0x101c1a64225844a 0xfae55a84930116 0x101e40b887f0ea5 0x1c52295c071140d)) (q (w 0x1c432f454180e2 0xe03880028a87 0x199a2a8c0710cc9 0x1c425345a980e2) (w 0xd160388344894f 0x1ae22d5c0710dad 0x1c437a45b180e2 0x171603886928b83))) (q (q (w 0x19722ffc0710cb1 0x1c454f463380e2 0x19560388bc28c7f 0x129232cc071155d) (w 0x1c458a44a580e2 0x197e03888448cbb 0x3502332c07117cd 0x1c46c7466780e2)) (q (w 0x130603884c08d1b 0x19ea349c0711b25 0x1c4197467b80e2 0x1ae603888a8865f) (w 0x271a36bc07112a5 0x1c42b846d980e2 0x1b76038894a8ae3 0x1fe2097c071025d)))) (q (q (q (w 0x1c439e46f580e2 0xf9603883e48e2b 0x2cfa38ec07113dd 0x1c41d4473980e2) (w 0x189603886248753 0xb8213ec07104f9 0x1c421a42e180e2 0x1c60388180886b)) (q (w 0x1c9a0c0cbeb0b39 0x14429747278272 0x28c17f40518b2a 0x76004801c85ff) (w 0x85239dc58716ad 0xfd42e942d785ae 0x1ed433b879a8e7b 0xc2c49586da8cef))) (q (q (w 0x1b6e0bd8817102a 0x22623b3c17d1131 0x5f43dd87db180e 0x235c40e817b02ee) (w 0x1e8613b84928f3b 0xeba3d3c5ff0b61 0x4dc5da47af805a 0x16b42de8aa08f8b)) (q (w 0xad406d87b90a5e 0xacc5df83c88b7b 0x1d6427a847e8f93 0x179a27ac3f30d5a) (w 0x176404b47e3810e 0x7a204bc91b061a 0x11416e41e98726 0x17fc33047e585b6))))) (q (q (q (q (w 0x92e127824a8fd3 0x18a219fc33f0f69 0x5f440247b586ce 0x1d9c40e47f990da) (w 0xb3c5a4811e8ecf 0x2944bd849e9013 0x311464b84d3147a 0x2fc428835a893f)) (q (w 0x109c39180ef133a 0x109e067811f114e 0x1ffc45e8a7d0981 0x16b42c187070e3e) (w 0x31d2406c35708c6 0x1dba06ac72301aa 0x2f141e7801f101a 0x211c2098589014e))) (q (q (w 0x33c06a87671012 0x311401984d312d2 0x325a209c249147a 0xafc2098087084e) (w 0xcc4b4852503aa 0x311412484d3147a 0x323c18d45258306 0x71c1a4824903f2)) (q (w 0x3540438c97084e 0x134c0198969019e 0x149451e8c450492 0x25420982be81ab) (w 0x15ba04ac18301aa 0x256c08b8c9701ea 0x25a4067809508e6 0x9242698a3d0066)))) (q (q (q (w 0x142c24f4095988a 0x25422740d5988a 0x28f4269803312d2 0x2561248589188a) (w 0x19c46a1832305b5 0x98c2cf859d0cd6 0x926069829683f3 0xd262e2870b07cd)) (q (w 0x104e1ab8a710b59 0x352213c2550fd9 0x5dc40d40d5849e 0x28fc3dc444f8fb2) (w 0x29f411e896b0442 0xad435581770642 0x145a110c0a3003e 0xdf424189f10b9e))) (q (q (w 0x9644f380d30ed6 0x131c13b831d00a2 0x8f62ce86c9003e 0xad44db87b90bb2) (w 0x5dc227821f0442 0x20121bec0a3003e 0xba411e822d0386 0x126c31184291646)) (q (w 0x17642f2865d13e2 0x12f455687590ce2 0x16743dc86f3067a 0x1ffc40584c707e6) (w 0x7c22782b5043e 0x5dc40e887b102e 0x131c6df823c8387 0x1ee40e185d90146)))))) (q (q (q (q (q (w 0xad4110837d0632 0x5dc355844f043e 0x181a0e1c0a3003e 0xac0e142219906) (w 0x13bc33041c385ca 0x7740f185c30bfe 0x29f211ec19704c6 0x78c36b42e5856a)) (q (w 0x19c416e86cb03ba 0x53c08442dd8b3a 0x327443a414f8386 0x2344160827d04b2) (w 0x28c4a48b7511ae 0x203c465882b090e 0x8844fe42c1919e 0x10d413e825911a2))) (q (q (w 0xc6443a88d7116e 0x75416582c10626 0x232c41584870556 0x233c3e7880f01ae) (w 0x70c051801f066a 0xdac0c04221829e 0x60605188b70e92 0x71c0c0857d10e9)) (q (w 0x88419a82ab03aa 0x28c00f880f01ae 0x53c24381c30f9e 0x35e3b185fb04a2) (w 0x53e3fe81eb0fed 0x60610886c30ea5 0x3d400ec01d0015 0x75635c87528387)))) (q (q (q (w 0x35a110c2630ed1 0x1b640ea42c1980e 0x78c0ee81a10cc2 0x16743578215042e) (w 0x3d4164802e83ab 0x35c078801c805f 0xe0200ec2c10702 0x19c5da42e99302)) (q (w 0x45401c82e902b2 0x131c017801d0592 0xbe160838101ae 0xc623b80f50061) (w 0xc400e82c91289 0xe0406b8ab5095e 0x35a017c02f0582 0x5ec40e40318202))) (q (q (w 0x2d9201cc8d70f76 0x11e45b182cd0386 0xe0406b802f019a 0x3d400e40678582) (w 0x43408e401d81ae 0xa1a00ec0d7003a 0x96c086c5e50602 0x21d40ea859f0562)) (q (w 0x1bc41588cb101e 0x70e36d867680df 0x1be407806f0f59 0x75436e82b10219) (w 0x85c2cf879b0f46 0x16743578215032e 0x170c26b84a8821b 0x122c36e8b230c42))))) (q (q (q (q (w 0xf8c40288130df2 0x85410b810d02f6 0xcfc0e185470d82 0x1abc4fa86bd00de) (w 0x167c39487590eea 0x7440e283f30b3a 0x187c22d85a3045a 0x74051801f066a)) (q (w 0x2bc401780cb00ce 0x370424382c10702 0x35c164803101ae 0x21d46a7859c803b) (w 0xa641c0402f919e 0x35c160801d0072 0x29c1dd809e803b 0x31143d789188063))) (q (q (w 0x12e400e8185140a 0x11dc50240399106 0x251c25c8039156a 0x24d455a4039803a) (w 0x742638a05128e 0x10a44a18ce880cf 0x49c24783c30aba 0x8c01084c716b6)) (q (w 0x1bc12a835280df 0x211c3b783f30eb2 0x284116803908f2 0x246403280a900ce) (w 0x3114502802d128e 0x19405481d1003a 0x281401689471232 0x1e72037c01d188a)))) (q (q (q (w 0xc5c1a98785061e 0x744a384c715e6 0x11141e040cb85ea 0x1c1c5da802f071e) (w 0x32c18d85ad1546 0x1dbc037815d04aa 0x1ac043822d090e 0x211c03280a10152)) (q (w 0x131c23c84771232 0xb44a380670072 0xe600e8a05188a 0x1941a683650ec9) (w 0x19c2fc80a080cf 0xe408b811d019e 0x251c62280f5005a 0xe600e84c7140a))) (q (q (w 0x21d2033c2bf1199 0x74622406f8ff2 0x32c0168a048197 0x73408e40cb803a) (w 0x17e449a834d0062 0x32c07a8117019e 0x31142638947140a 0x1e041a940d7803a)) (q (w 0x24dc3e0849081eb 0x1b0425f8a18821b 0xa400f8247090e 0x734033822d188a) (w 0xf3c01183690062 0x142c48c84790196 0x311450280d708e6 0x432011c01d0072))))))) (q (q (q (q (q (q (w 0xe450280d708e6 0x222a014c4c7003a 0xcf422c80ed064e 0xf3c3ce80cb8a26) (w 0x1dbc23c884708b6 0x35c239850b06a6 0x7401c8c45140a 0x135c2c58aee821b)) (q (w 0x176c18786050f0a 0x1e740868067030a 0x8c01483f50c6a 0x24dc23c88470f82) (w 0x142c1a989190772 0x311450280d708e6 0x8e17a801d0072 0x1f04011836d0309))) (q (q (w 0x35c239893708f2 0x8e00e8039140a 0x11cc26389371a15 0x35c4a380390f82) (w 0x692086c01d140a 0x7041fa801f0442 0x14441b481270052 0x176c06583ef00ce)) (q (w 0xfcc3ce877514fa 0x4340c284f70c7a 0xee43b783530046 0x2464423850b126e) (w 0x116c3e0847908e6 0xf3c5028c4501ae 0x1dec011c01d0072 0x121a014c01d128e)))) (q (q (q (w 0x9cc141832703aa 0x5840ed84d5116e 0x18b46dc878302c6 0x222c17e826307e6) (w 0x251c41588cb101e 0xe600e8c4500de 0x1e14291836318fd 0x714360894f00ce)) (q (w 0x2a4243806b045a 0x17c28580d50142 0xd44a380230016 0x32e00e8c45140a) (w 0xf2c273834f1471 0x284054806b045a 0x1e140cf8c7e8153 0x1b0449e821700ce))) (q (q (w 0x3562ce86af003a 0x19ec22b820d0491 0x8dc4038825111a 0x36f402e40d7898e) (w 0x35c06a806b1432 0x1dbc622894700be 0x1762ce86c9003a 0x121c139824713ed)) (q (w 0x2a41c2837b00ba 0x1abc06583c107b2 0x16b42ce87590e0e 0x1bc131803907e6) (w 0x251c011800b00be 0x1dbc6228a05006a 0x3dc5d04039803a 0x126c01c801f00bb))))) (q (q (q (q (w 0x2ad425789190956 0xa42798c45140a 0x251c011800b026e 0x24646594039803a) (w 0x32e07880cd156a 0x281401484af0072 0xa600e8c45128e 0x4cc01cc6ed0f39)) (q (w 0x744a384c70816 0x35e3b388d681ab 0x3540058137189a 0x251c01184c70052) (w 0x16441494029803a 0x49c0408263050a 0x34c07b897d003e 0x714243811d03ca))) (q (q (w 0xdec1168247039a 0x27c1e7850b070a 0x24641a680350142 0x33c3b787850712) (w 0xe7402a839b0f42 0x12c402f8059026e 0x131c06a80d70016 0x31144a38a050046)) (q (w 0xa41c7801d00de 0x142c11680f480b3 0xd4050809f079e 0xe6c70b8785069a) (w 0x281402f839d00aa 0x33e00e8c45128e 0x3341ad84af0195 0x281401180cf0016)))) (q (q (q (w 0x187c00e8c45128e 0x251c01480591302 0x85a014c023003a 0x1c1c35783cb0976) (w 0x205202cc5ad0b3a 0x121a065c8050efe 0x91c24340cf8446 0x3d6127848681ab)) (q (w 0xd43188055109d 0x2aac22a8ab50016 0x4e413b87a109e6 0x251c5028023098e) (w 0x156014801d188a 0x281409a84c71095 0x3de00e89470052 0x4d400486a100a9))) (q (q (w 0x174014801d128e 0x3dc00e8a05188a 0x1e0447780d68013 0x744a38029098e) (w 0x8b412a8353079e 0x14c4fb87850142 0xcc00481f500b6 0x746228a050052)) (q (w 0x28940e68a4a8013 0x3c406681590066 0x8c004800b0262 0x31144a38a050052) (w 0xcc4ad4009803a 0x2402f80650016 0x745028947188a 0x74401840098046)))))) (q (q (q (q (q (w 0x8e2bc8544803b 0x674266820508e9 0x197c2d5846b08fe 0x11aa014c5e31202) (w 0xa41f08b110c42 0x1d643ba82b107de 0x16841f986f31356 0x301c3e9402988c6)) (q (w 0x20540bd81770f66 0xa2c16d40318f0a 0xc543308a3b03ba 0xc9c15683230e2a) (w 0x1bf41cb40538d5e 0x15b41a240558a86 0xaec2bb86cd060a 0xa0414184d480b7))) (q (q (w 0x874243405b80b6 0x3c60ee857080bb 0x116022804701f5 0x266c22d88f51409) (w 0x135c52a40f7898e 0xa5c12c8336821b 0x235208bc1a314a2 0x7c2de8131889e)) (q (w 0x3dc0c18a050146 0x12c43f74135898e 0x6160518a0482b3 0x1b62d6806d00a1) (w 0x4d407b8131056a 0x6140c1801f01b6 0x1f2421f40db898e 0x4d648b866b1332)))) (q (q (q (w 0x55a0c2c9490bf5 0x23f456f415781b6 0x3dc0c287630fb6 0x6160ab80db0fb2) (w 0xaac19a82510ec5 0x1f343ec80f700da 0x36406d81850f86 0x1efc26381570146)) (q (w 0x10143c440d981b6 0x3de3a688aa81b7 0x3620abc031119d 0x1a72015ca050056) (w 0xec6ca40d98aa2 0x61601582c7037a 0xf6c501824f0f35 0x69640583cf10f6))) (q (q (w 0x18cc03b812b0ea5 0x98c14b81ab0d36 0x31a0e0c59d0d92 0x1434116824b0a22) (w 0x70403781b30606 0x27cc1a7835907f6 0xbfc42a80e70b06 0x1904231817d104a)) (q (w 0x13c401580130416 0x1c7c1f98759188a 0x131c3b781830b5a 0x73619d802a818f) (w 0x6f40e682470605 0x756263802b0026 0x4e406b810b00e1 0x2544233845f0c02))))) (q (q (q (q (w 0x14bc6a1813504b2 0x75400f868701ce 0x3114063888b1196 0x1e0c2cf8947027e) (w 0x60c2ce86c907e6 0x1f92038c847098e 0x1a6c31c863305ea 0x176450780150962)) (q (w 0x98c2ca80e101d2 0x73400f88bd026a 0x203c0e7846300de 0x211c03887ff100e) (w 0x13c401580130416 0x16844c1859f128e 0x131c0c1859d0d92 0x7e40b98226802b))) (q (q (w 0x16b4337802b0026 0x60c073859d0d92 0x2f6c0154071898e 0x160c1a788b0818f) (w 0x75400f80c708b6 0x31140c1802b0026 0x35b209ac015098e 0x67c30c822b024a)) (q (w 0x7e414b82ab03b6 0x168450886411a86 0x98c263859d0d92 0x1c741c884da824b) (w 0x18fc2e383c70e66 0x49421c843b01c2 0x16b438384f108b6 0x131c0c185a11422)))) (q (q (q (w 0xbd40a5412584c6 0x52e032815f13ba 0x44c1238c97013d 0x2d24032814b019a) (w 0x494245849b018e 0x6140d2806f003e 0x1ffc403880f039e 0x1dbc00a81351022)) (q (w 0x31144a3802b0026 0x238200ac3f30e52 0xc7c2bf80bf038e 0x2bb4043813b10a2) (w 0x7c43a1864705f6 0x93c0f9802b0c82 0x31e118802a810f 0x16ea089c0e70685))) (q (q (w 0x4ec6a4848d12fe 0x4960f9802b122a 0xaa09ac70d0055 0xb1c6ca413b8672) (w 0x1a5c2fb88d5033e 0x131c45d802b06ae 0x67c163803a8297 0xd5c34b85f711aa)) (q (w 0x3114092813a82bf 0x54272802b0026 0x19041278caa824b 0x91c16186368277) (w 0x1dbc1ab85f7033e 0xac00982bf188a 0x1e142638183002a 0x4ec4684173824a)))))))) (q (q (q (q (q (q (q (w 0x233c01580130296 0x57c0638b468277 0xd5c2fb819f0276 0x60c01580131156) (w 0x311440788cf098e 0x29940b98125119a 0x4a063c0150b3e 0x201a092c02b012a)) (q (w 0xae416d832502c6 0x2454037413b84c6 0x15740ed84290276 0xe3c47f85530ab6) (w 0x4941e0873507b2 0xac00986410ede 0x31c00f818309ca 0x16b438383f30eb2))) (q (q (w 0xafc26385a11306 0x2b842d94125802a 0x4ee320824f0bce 0xe4c064828f0b8d) (w 0xf0439a85150722 0x69c27585110276 0xd5c2fb84f9033e 0x60c01580130656)) (q (w 0x1c7c38380c7003e 0x29942d08a110b5a 0x136462284c70b3e 0x4943c28015057e) (w 0x1a1c1c141258ede 0x1c9409a8847010e 0x3114272802b0026 0x203c07388ab0e9a)))) (q (q (q (w 0x49446680c7003e 0x21e2638183002a 0x49440780711115 0x278a038c0c7003e) (w 0xac0098087154a 0x21e4a3801509ca 0x1e744c284b10175 0x144409d88d1002e)) (q (w 0x276c2fb84f9033e 0x4e4043810b119e 0x174c1fa807100de 0xac00988ab06ae) (w 0xfcc3c188cd1116 0x168452285ad0e0e 0x167c532859d0d92 0x39c6228947002a))) (q (q (w 0x131c0c18125101e 0xaa00ac0c7003e 0xac00980151b82 0xac6e08012802b) (w 0x1c62898028802f 0x1904043c24f0375 0xb1c2cc40c78b7e 0x287c0df8caa8217)) (q (w 0x131c32081b3048e 0x4960158013002a 0x18d209dc3770751 0x494622414b8962) (w 0x91c14f800a824b 0x3bc622802b0026 0xac0098d4915a2 0x5ce073801e82bf))))) (q (q (q (q (w 0x4c00a8575018d 0x152411a40c78056 0x1cd20c2c0150c5e 0x1dbc033854f123e) (w 0xd7c2638183108e 0x17641c780c7024a 0x103c24b81850296 0x2c09980cd02b6)) (q (w 0x287c00a8247053e 0x12c40158013188a 0xf320d2c94702be 0x1b9c4e18329041e) (w 0x1dd40b983570e9e 0x217434389130efa 0x203c46688ab11aa 0x17640d285cb1116))) (q (q (w 0xbd41c781850296 0x4cc066815b092e 0x2c20789470962 0x91c50f829f06be) (w 0x4c3208c45018e 0x49426381830056 0x205a063c01502be 0xd5c19e8583012a)) (q (w 0x7c3b7806708c6 0x60c0158013108e 0x1e740af8125098e 0x69c3324095818e) (w 0x89c14a87170d96 0x1b24116845f07fe 0x1b42e982610cde 0x14bc2d6859d076a)))) (q (q (q (w 0x1a1c17e817306ae 0x233445588d510ba 0x222c4158875101e 0x57c063879d012a) (w 0x60c0158013002a 0x18aa036c125098e 0x194c23e8b490af2 0x1c8204ac0150056)) (q (w 0x31140158013048e 0xb3c04a40c780da 0x1bac09a40958056 0x4d60158013049e) (w 0x1dbc03383310e99 0x131c0c1802b02e6 0x52e063806d024a 0x4d443d8ac50981))) (q (q (w 0x1c1c38f896d188a 0x204c40585ad0662 0x54015814b0ffe 0x2543ce84c70306) (w 0x47a04ac12500da 0xb3c14f800b019a 0x116c1238a1f0066 0x5cc3a68947188a)) (q (w 0x25440788cd1156 0xac009806d018e 0x1b609284c70306 0x256320824f0901) (w 0x4c23180970782 0x5427181830056 0x19c3b78847188a 0xfcc3ba85ad0e3e)))))) (q (q (q (q (q (w 0x31e09284c700da 0x67c15582470c6d 0x25446889d71bba 0xac00982df0bb2) (w 0x60c1ab801509c6 0xe8c3d34095898e 0x119c20988ff0726 0x59406f80e508be)) (q (w 0x2541fa85d3061a 0x299419580c71196 0x167c383871f0eea 0x1e141ab85ad07e6) (w 0x3114423876f00ce 0x494263806d0306 0x254063880e812b 0xfd407f8594812b))) (q (q (w 0x542c18861117a 0x9d2063c5ad0e3e 0x14bc2e9825907ea 0x31c23186871afe) (w 0x7c3b7806706ae 0x60c00a8095108e 0x49403684e3098e 0x19040428bc4812b)) (q (w 0xb1c38d89410016 0x31e0158013002a 0x5407fc3a70469 0x135424d835a826b) (w 0x18a42ec80c3019a 0xbf42e983f5046a 0x1e7400c888b1afe 0x1e0c063801f026a)))) (q (q (q (w 0x1dbc033835707e6 0x2544a38c4500de 0x60c092806d09c6 0x6600a802b098e) (w 0xbd42ec89d10719 0x103c18e879d0ebe 0xdfc1c382d90f0a 0xbec606800b18c6)) (q (w 0x6cc1238a1f13c2 0x4e462284c70c82 0x4c00c8015128e 0x138c13a406d8056) (w 0x2c1bf883b081e 0x1b41238a1f13c2 0x644a38c450272 0xac00980150c82))) (q (q (w 0x16a43994013802e 0x964148401589be 0x660098af6802f 0x6f45728c5503fa) (w 0x40a015c24f0b0e 0x47c08c802d0182 0x256009879080db 0x98c37283230a5d)) (q (w 0x13ac276847e8183 0x163c12382288187 0x384c08340c7837a 0x20dc1b38749096e) (w 0x4660098dbe820f 0xd3432684231825 0x4c0ba86df12ce 0x4d62a886a2824b))))) (q (q (q (q (w 0x190a0a5c019090d 0x1ed20afc58b0026 0xd9c28784050fc2 0x39c45b41738026) (w 0x298a0bac01f0d0e 0x97c3334185805a 0x1dd42ed85c301c6 0x6962cf89f507e6)) (q (w 0x130a06cc0d90359 0xe2447441b38b1e 0x1bc0ba8182837f 0x8dc01741758012) (w 0x6cc2438081039b 0x5f40ba81bf11a2 0x5d60af83890ede 0xe20d9c58f090d))) (q (q (w 0x70445f84350242 0x160c1fa83fb06b2 0x1c7c13180e713e6 0x4c00481830b5a) (w 0x6b44448dd08073 0xe4c1a883590192 0x284c1a582330722 0x224c0d4894f088a)) (q (w 0x7c02b81bf1432 0x240c184630072 0x16b42ce87070d5e 0x225c448888b110e) (w 0x5d4412888d10da 0xb6a01cc15f09e2 0x6f46ca405783c2 0x6b600989ba82eb)))) (q (q (q (w 0x3172015c02b090d 0x6fe24381bd8026 0x6f42438d6b0399 0x31140be845311a2) (w 0xaba0e0c15f140a 0x15942ec853d09ae 0x1b5a0e6c1e10ee6 0xb543a988c100ee)) (q (w 0x14bc2d6866f05f2 0x404c81aa839f 0x2ef433087170d32 0xfcc37183b50476) (w 0x23440e785ad0e3e 0x19ac12d8795035a 0x232c343859f0a5e 0x5f400f80e71056))) (q (q (w 0x240c1806f0ede 0x601c84f10382 0x6ae0ca82eb1061 0x4ac094835901b1) (w 0x9a206cc8010882 0x1dfc3d4820504fe 0x85410c80d902c2 0x1674337871f0d5e)) (q (w 0x240c184630e5e 0xe427888871432 0x222c44b888d104a 0x21b40b681e50512) (w 0x3660af80011122 0xe3c26b8ab9094d 0x29cc24886290742 0x12f424d84170ba2))))))) (q (q (q (q (q (q (w 0xfd41a881ad1126 0x5c423189f30b06 0x29140048183128e 0x221c2d680f90e3e) (w 0x224444b888d0072 0x36442a888b02be 0x88a000c0130002 0x104a01cc48703b6)) (q (w 0xfd41c785d302ce 0x1fbc25884fd092a 0x4c1ab81210246 0x7842b2853c81b3) (w 0x14f42b980fa82cf 0x1d543b885eb05a6 0x27d417b82f90cd2 0x4c5a8416d8b3e))) (q (q (w 0x126c69b41c1871e 0x7562c48486839f 0x17b20f8c119090d 0x7ce0098aa312ce) (w 0x152043c087090d 0x23fc1e683a3008e 0x13bc276848480ab 0x18841938942840b)) (q (w 0x5aa107c91b08b2 0x5ae004818308ce 0x1bd4252841b041d 0x1dd43ac816b133e) (w 0x1dba107c51307e6 0x366004818301b2 0x119c22f83a30691 0x83c3a688ff0826)))) (q (q (q (w 0x16b438380090306 0x58c06c80d70ede 0x19c0b7817902c2 0x5f4465882b108e) (w 0x1bb40a686de81b3 0x1ac1fa809f14e6 0x240c181690886 0x4c4b4871f0cde)) (q (w 0x12540a48114843b 0xf3c1c782c3077e 0x39c47f8413003e 0x95410e80d302ca) (w 0x28142d687070066 0x21d406c8c45128e 0x22ac1ab816f02b2 0x60c000806702fa))) (q (q (w 0xf5208ac0130012 0x1dc06485b907a6 0x60c0b488c10886 0xfcc3ba87590012) (w 0x5ac2d6871f0cde 0x12440c2800a8293 0x104c1c785c91802 0x32940a480d302ca)) (q (w 0x31144a38a0513b6 0x5bc0ac88cb1056 0x29944ae851302fa 0x60c03383570b3e) (w 0x137a0a4c0130012 0x150453987310a6a 0xf1c01683d3075e 0x124409b838f0016))))) (q (q (q (q (w 0x110c03583f50dda 0x1c1c33781690e9a 0x311450285ad0e3e 0xd5c2cf8a6512ba) (w 0x251c2e880090306 0xe4c26f41858026 0x150439c87310b52 0x104c1e9809708be)) (q (w 0x59407280df11fe 0x257426b8149030a 0x22ac1ab811511a2 0x1c1c1f987750306) (w 0x167c53285ad0e3e 0x20ac42380670012 0x443a80d91196 0x35c0be816f02b2))) (q (q (w 0x1dc23380c8812f 0x5a43a688c10886 0x15643c2411586ae 0x594209838f0a6e) (w 0x12141d6855d022a 0x60c27285db1a6e 0x19bc1f987830012 0x76c03385ad0e3e)) (q (w 0x2dc2d487d6822b 0x5a4460844300ee 0x81a05bc71f0cde 0x1c3c1cb83e70a72) (w 0xe8c02485a90dfe 0x39406f88ff0826 0x83c08a80b702ca 0x5e4004818306ae)))) (q (q (q (w 0x29942d6870702de 0x232c41580670b3e 0xbf4365862d02fa 0x211c06c80970ede) (w 0x126000817d10ea 0x15d405685bf0a15 0x1c0c4cc875a812f 0x4a433280550e2e)) (q (w 0x60c1ab816102c6 0x2f440ec40558012 0xb0c0da8ba10856 0x6a401687ab04aa) (w 0x59400f88ff1352 0x1d342c1870701a6 0x3114502888f0b5a 0x60c44b888b08c6))) (q (q (w 0x4c0048a89110e 0x60248001015b 0xe2c30a85f30a15 0x11c438c40498aea) (w 0x161c213850b0e56 0x2b3c24a40d98a42 0x4c09b883281bf 0x456162870481cb)) (q (w 0x5263a0801909c5 0x3620acc58d1789 0x12629080490712 0xfd45a78bad0c69) (w 0x3662e185c70bb2 0x66c4178ac71069 0x4242434161832e 0x5be00986e882d3)))))) (q (q (q (q (q (w 0x21d446b89051979 0x6161b8834c82f3 0x31da0dac4e10f25 0x7943c580fb0b52) (w 0x2642103c5a1148a 0xd1c072420f9b82 0x8865e78836843b 0xbe4a78031005d)) (q (w 0xb40e88089014d 0x318c6238507176a 0x8f2018c013096e 0x27d410a894f09b6) (w 0x2262ce86af0b3e 0x8b4106851b0659 0x136c14185c283a3 0x1ccc0e8894f0112))) (q (q (w 0x7ec08981a10cca 0x27d435786710556 0x14bc0b181290cd6 0x98c0c0859f0b3a) (w 0x28c00f80e709e2 0x2d2044c0090306 0xd441ac89f3074a 0x16b438f8583097a)) (q (w 0x17643b440b5808e 0xb34097861904ca 0x116c4a8843706b2 0x111402380b515c6) (w 0x19240c085ad0e0e 0x1b0c43a83d902e2 0x21dc411887110fa 0x28c00f80e70112)))) (q (q (q (w 0x2582044c0090306 0x39c131852f0556 0x240c180a3003e 0x21d46e086488303) (w 0x22604484870302 0xc42093c34f024d 0x19940ee85510e66 0x14743f282db0252)) (q (w 0x167c4fa82630dca 0x6840ca859d0ce2 0x8360b182d68303 0x6060e881810422) (w 0xaac0898961090e 0x14bc33586af0ce2 0x60c073859f0b3a 0x28c00f82630012))) (q (q (w 0x2c944f941d189e2 0x1c7c1c4873b12a2 0x48412b881f156a 0x5ec3d188711002) (w 0x60c2d6866f01ce 0x121c051801f0012 0x21d41e886491b82 0x846009808903a2)) (q (w 0x2c20f84250f31 0x22c1f58493069a 0x20040908211194a 0x121c0738ab510e2) (w 0x95c40f86491b82 0x19bc044817b0f46 0x74443a83d10b5a 0x28c00f80090306))))) (q (q (q (q (w 0x1abc0c040898026 0x14bc155859d0ce2 0x19ac089826301ce 0x7c00481830b3e) (w 0x53458b408b8146 0x2bf204fc02d013e 0x1b5c17086d90806 0x284c3f882330342)) (q (w 0x48c09581fb042a 0x167c33580e702c6 0x60c2ce86710d5e 0x16c20a6c1e50012) (w 0x27cc1c884ed08ba 0x1c040bc8cbd06a2 0x126426e875b07ea 0x19941c787330e2e))) (q (q (w 0x284c0d082070db2 0x58c095812903f6 0x55c0f280e70242 0x167435785ad0e3e) (w 0x240c185a1148a 0x9f445c41798026 0x101c4008161115a 0x19bc0ab80e702f2)) (q (w 0x5e600481830b5a 0x1254258814d0911 0x284c0d08207071e 0x4840b1812b0252) (w 0x536009859d0d5e 0xbd40bb8b1f0f95 0x1d4c400877f1ad6 0x13c40bc814d009e)))) (q (q (q (w 0x55c243808901ce 0x240c185ad0cde 0x37a027c0a3003e 0x147c14b40df8026) (w 0xe641a684b7033e 0x39c090816301be 0x1abc2cf866b0b16 0x37e00481830b3a)) (q (w 0xaac13a88490239 0x67c14b829504b2 0x17c41a684b7006a 0xd9c2c5839d0732) (w 0x175c10e8c2e82f3 0x5dc3f587cb02f2 0x20046b5854702e2 0x121c07380df0ea6))) (q (q (w 0x16b433783670b16 0x240c1859f0cd6 0xfd426885d281bf 0x67c14b825904ea) (w 0x37c560834d096e 0x7c073859f0cd6 0x162c1b380090306 0x28c044804f02e6)) (q (w 0xaac0cf8224809f 0x167c335852f052e 0x13a06fc59d0ce2 0x74c1a6404f837a) (w 0x1d6c2028267069e 0xe3c38b8499092a 0x67c0d082070cca 0x7ec0178a13045a))))))))) (q (q (q (q (q (q (q (q (w 0x4840b1812b0252 0x55c2c380e709e2 0x167435785ad0e3e 0x5e600980090306) (w 0xe3c5da809f1301 0x207c10387eb0f96 0x9840b8817704ae 0x35ac2a3807b00ea)) (q (w 0x1d4c3d4880100d6 0x121c07384f102f2 0x19bc0ab804f0112 0x7c00481830b5a) (w 0xd3204fc0130146 0x5ce1b381730e4a 0x4c0278791013d 0x2d8a027c01318ba))) (q (q (w 0x2ed422d89510a4e 0x1c1c222838f016a 0x7c00481830b5a 0xf4441188770146) (w 0x48402788750c92 0x21c436187530026 0x60c051801f01ce 0x21f4243804f0012)) (q (w 0xb4005409f809e 0x17441a680e500c6 0x95c40f8ab50a2e 0xf44044809f0026) (w 0x21d40bd87a30c92 0x207c0b94063809e 0x28c031809f04ae 0x21d40bd87a30112)))) (q (q (q (w 0x13e0098c5d009e 0x44a031c4b116e1 0x60c00f808b0346 0x167c33580a30012) (w 0x236413e88e48113 0x18c6ac84948117 0x237a04fc0130962 0x62c0fd808b8116)) (q (w 0x309c14a417383ca 0x5e653781a3045a 0x1dfc0cc82f50116 0x19ac0b981630f52) (w 0x7c2ce86af0b3e 0x62c0a6408b8146 0xe520a6c1e502c6 0x1bdc103875b0682))) (q (q (w 0x18cc0bc87130dfa 0x98417a80030a86 0x1dfc03d80750332 0x53440087530f52) (w 0x1abc00f80e70116 0x1674337871f0cd6 0x3440c185ad0b3e 0x55c02784e30146)) (q (w 0x1f52045c4870112 0x4c2068c9610592 0x34415583b71b82 0x5dc0bf8961120e) (w 0x22c08480090306 0x34600c808b809e 0x37a00ac19b0029 0x1634051801f048a))))) (q (q (q (q (w 0x98c004818301ce 0x121a084c0a3003e 0x42608480898112 0x22bc23180b50889) (w 0x236441688df11c6 0x34840a880a88263 0x2ed422d806d006a 0xe3c05a8499092a)) (q (w 0x1ec416683d9088a 0x237c4f889e5115e 0x5ec00f818311b2 0x16b438383f30eb2) (w 0x48402780a30012 0x62a036c01302c6 0x4c2054c1a312e6 0x1c1c00f818300da))) (q (q (w 0x13c05180090b5a 0x58c0fd80a902c6 0x121c00f818301ce 0x24068859f0cd6) (w 0x144c15d406d8146 0xcbc00a86cf09f6 0xa5c14a8a5f04b6 0x101c45788271a96)) (q (w 0x299433580a30642 0x16b433788010b3e 0x39c3a9807500f6 0x424068848700da) (w 0x13c045853502ee 0x28c00f80090306 0x39c0b180a880db 0x1d4a03ac0090306)))) (q (q (q (w 0x6424380751ad6 0x1b4466859f0cd6 0x60c073804f0116 0x66051801f0012) (w 0x1b600480710305 0x279421a809f11c9 0x378c0ca81a311b2 0x79445f82630242)) (q (w 0x1674357859f0cd6 0x1c602785a1148a 0x22e12f83010c9d 0x37a038c071090d) (w 0x642c480a9849a 0x7c004818301ce 0x98c0ab80710146 0x2a2038c0a3003e))) (q (q (w 0x7c004818301ce 0x7c13180890146 0x6403885850146 0x162412680fc80e3) (w 0x90c26e81668113 0x199447286b10e66 0x27940d0809f0db2 0x1d40fd82151426)) (q (w 0x39c190812102c6 0x19ac0f2801f0306 0x29142ce86af0b3e 0x13c05180090b42) (w 0xbd40bc88ae8153 0x1abc054877f1002 0x167c2ce866f0cd6 0x55c04484870b5a)))))) (q (q (q (q (q (w 0x39c02780190b26 0x28c00f80090306 0x1f2a044c07102f6 0xa74164899b0e9a) (w 0x60c0738961120e 0x2a6051801f0012 0x25dc0dd852d16f9 0x95c2c282cd036a)) (q (w 0x1c5c264859a816b 0xd4436c86650e7e 0x10fc457812906b2 0x2d447184630b06) (w 0x27c43d8825703e6 0x1dd438f866b00ea 0xfcc2d6859f03f6 0x240c180e70b26))) (q (q (w 0x121c0bd80a3003e 0x22402781770152 0x58c090801900e2 0xcb417a82dc80e3) (w 0x352c12b82950556 0x19ac0518547115a 0x1d4c040807b0b3e 0x7c004818301ce)) (q (w 0x121c03880898146 0x6402781770152 0x121c13c807480e3 0x28c00f80190232) (w 0x2a60278071119a 0x2584165820f01ed 0x7c004818301ce 0x121a05ac8cd0146)))) (q (q (q (w 0x1c405480b50112 0x14aa00cc019009e 0x172038c26504ba 0x1d3451989510d86) (w 0x192407387a310e2 0x1c1c004818302f6 0x13c43c887d0b5a 0x6443a80a310a6)) (q (w 0x167c3358ce480bb 0x1e8c24382570346 0x5ec3248dc101ce 0x21e402e80090306) (w 0x21d40518853009e 0x18cc33a40198032 0x176007804f8106 0x20e40e885911e5))) (q (q (w 0x1e3412685df0669 0x283408087be8113 0xfcc3ba881b141e 0x95c19984868153) (w 0x11243df879f049a 0x2a42368183139e 0x204c2d687070e3e 0x22400c880f1016)) (q (w 0x934645408989ca 0x3a408b85d28153 0x29443e38a5f002a 0x1b2429a81a306ae) (w 0x2d62cf8a650b3a 0x206c40981010321 0x64068c0a31016 0x128c18340df9aa6))))) (q (q (q (q (w 0x4c06c40f78abe 0x193c515801081b3 0x98c62e848703ca 0x87c17240fd8026) (w 0x3ea084c7bf1036 0x27d42e383f51a5e 0x125208cc0130b3e 0x4c24c41298026)) (q (w 0x53600984908263 0x2eb20a8c0130b99 0x4c52041738026 0x5e600985d082ef) (w 0x30820bfc0131831 0x4c5d441818026 0x66e0098c7a8323 0x1a220dec0131911))) (q (q (w 0x4c5da41d18026 0xf6009803c83a7 0x13f2046c0130119 0x4c1b741f38026) (w 0x7de00981f683f7 0x3292103c0130a2d 0x4c685420f8026 0x87600985088423)) (q (w 0x13210fc0130ef1 0x4c3cb404d8026 0x896009826c8447 0x42113c0131031) (w 0x4c38840118026 0x8ae0098af28453 0x1f12118c01311dd 0x1bec50e40138026)))) (q (q (q (w 0xc2c2a386c0846b 0x8f62ae8ba48477 0x121a121c58d090d 0x7bc24341b18362) (w 0x23e105808e83df 0x121a042c085090d 0x82c3c642459932 0x9266c28486848f)) (q (w 0x872125c20b1435 0x25ec243421d8416 0x960128486849b 0x121a105c20b043d) (w 0x325c2434027804e 0x89e1138486843f 0x121a114c229090d 0x32ac243409b8136))) (q (q (w 0x9463f18486849f 0x121a085c10b090d 0x454243415982b2 0x5d60ba8486822b) (w 0x121a0a4c149090d 0x2a42434257920e 0x97e4b084868153 0x60a063c0c7090d)) (q (w 0x68c3fa42678012 0x167c532814b04d3 0x9b600c88130012 0x20443ff806d1039) (w 0x64068826c84e7 0xaac56f40d18012 0x68c4028c3b0476 0x27211dc0191026))))))) (q (q (q (q (q (q (w 0x108426b82cb19de 0x95c0d1823b074e 0x167436488130146 0x27600c881701a2) (w 0x14542d4869300b5 0x312c03f8c3b14be 0x1efc166825f0346 0x1cd42248ac50086)) (q (w 0x202c4e7887b1466 0x204c40887ff0642 0xfcc3c187290bfa 0x29944cc859d0d92) (w 0x203c2d687070b3e 0x8ee40e881704ce 0x52c136c0b51015 0x204c402809d0476))) (q (q (w 0x27606882670032 0x2014133826d0112 0x27405480191026 0x9a412f408981a2) (w 0x2440b83b70556 0x167c5328813101e 0x27600c881b04ce 0x27604e800901bd)) (q (w 0x29ba054c0a301fd 0x1efc166825f150a 0x266404e89cf0892 0x20542ce859f0d5e) (w 0x201440788130112 0x57c044c2670032 0x3460df8088813b 0x37e29386b30c31)))) (q (q (q (w 0x4b4116803f129d 0xfec155867f065a 0x1dcc50b8a7d0d1e 0x27c40e8a0f0116) (w 0x1e0c0f288110ffe 0x27d42ce86af07e6 0x206c2d08a450b3e 0x1f7432782f50242)) (q (w 0x98c45f864f0282 0x203c40d846302ae 0xfd4256408b84ce 0x165426b828d0c52) (w 0x15743d485d9197a 0x18c09081330c72 0xc844b5809f0962 0x55c0f280090146))) (q (q (w 0x206c23185a1148a 0x2740458267101e 0x187c00c80d1100a 0x51c0a180ca813f) (w 0x230c43d40cb8032 0x1f740658b11079e 0x203c0448267013e 0x64068809d1036)) (q (w 0x73412c864e813f 0x216440b40cb860a 0x1ffc40e80cb12e2 0x206c278808b0f06) (w 0x168452283f302ae 0x344402809d013e 0x3f2045c0890032 0x11f42fd409f806e))))) (q (q (q (q (w 0x32f42ae862b00c6 0x27c054872d09ae 0x29140ab88050112 0x70a031c0190b42) (w 0x32f426b85630ea2 0x55c40780630106 0x29141f98759100a 0x6404e80d10b42)) (q (w 0x12f2031c0890116 0x98c15440838936 0x2262788d3b09b6 0x59c3b98a0f09b9) (w 0x2242af8959033a 0x1e0c4fa868d0e62 0xfcc2cf874b0a32 0x202c25e84510052))) (q (q (w 0x205c40887ff09e2 0x99c40d8463103a 0x28c03188028113 0xedc13340198032) (w 0x204c40d880f102e 0xa2400c8001117a 0x49407a8c4480c7 0x15540ed82b90242)) (q (w 0x440284e5048e 0x18c2ba85850032 0x311412a81ba8117 0x15d42df85750b0a) (w 0x22e00c80630116 0xf3c266842d0b5d 0x14442ca8419101a 0x8b466a8463061a)))) (q (q (q (w 0xed43ba871f04ce 0x161440583f30b5a 0x207417e8273102e 0x204c40388bd0116) (w 0xa24402880f1036 0x14a045c0190002 0x2e0c1ff409d94be 0xf2426f80e10832)) (q (w 0x1dd45288441087a 0x1b1c35f892d0e3e 0x12d4011409f8d8a 0x170a011c72d1692) (w 0x17fa054c4ef09d2 0x2d444340cb81d2 0x2d600c886d111e 0x1402068c23511bd))) (q (q (w 0x99c00c80670346 0x7b4057813481fb 0x10400781970402 0x24fc61d8291052a) (w 0x37c2092c1a30d82 0x20b413182f905ee 0x8dc04c812510f2 0xb6c0ee8df08267)) (q (w 0x221c50c8a32826b 0x64447888b1126 0x2620a0c5ad0e0e 0x1cd2092c237024a) (w 0x21d44388989047a 0xa5c06586608287 0x98c52f81dd0152 0x76c09282ad0286)))))) (q (q (q (q (q (w 0x1b0449f8041032e 0x8dc27285350346 0xc8c15681348197 0x20b446c82630266) (w 0x17f429a80cb10f2 0x32e133861f0116 0x289c459809d1875 0x32c41888db10fa)) (q (w 0x1d6437182890282 0x19c436486af07e6 0x27d42d687070b3a 0x276133814b0b3e) (w 0x299400c8a510edd 0x12ca065c2670b3e 0x1574396854508fa 0x22bc0c789890126))) (q (q (w 0x6406588cd017a 0x99c05a83f30eb2 0x22c144842109ae 0x27421084d701a2) (w 0x52c2cf8a6504ce 0x532049c08b0512 0xe3c2e98acf07ea 0x224c403890301ce)) (q (w 0x2762d687071116 0x2746dc81db0819 0x90c133876f06ae 0x19c037826301ae) (w 0x27627280930032 0x1dbc0a087ff00a5 0x98c0898a5f0152 0x19c03780fd0346)))) (q (q (q (w 0x19c436482670032 0x2742cf89f50b3a 0x2dc02d852e80a7 0x39c0b184cb08c2) (w 0x201c5198ac50982 0x223444588930352 0x1c1c1f987830e52 0x41406b85ad0e3e)) (q (w 0x99c3b78357140a 0x192c2b4865880b7 0x2b1426084cb08c2 0xd5c0be83c110f6) (w 0x5bc0c2409d84ce 0x13542b4849b094a 0x8142ec84e1090a 0xa5c0d38054816b))) (q (q (w 0x2d418e82590c5a 0x160c2e983f5082a 0x274468880f01ce 0x14d402d82fd040a) (w 0xfcc3c187290bfa 0x1c7c383859d0d92 0x251c09f80d70b5a 0x1dbc195806706ae)) (q (w 0x1bc133859f14ca 0x22c02980930032 0x2d240da8e0c80a7 0x14e04a805280ab) (w 0x3a409680030d01 0x14bc31687e501c2 0x1ba02dc59d0ce2 0xecc219408b8032))))) (q (q (q (q (w 0x24e270840508f6 0xa5a029c15f00a5 0x1d2204ec0e90342 0x47205ac1d70392) (w 0x37c30e40b7838e 0x2d245ed40bd9692 0x3460cf81268197 0x11342bb812b0181)) (q (w 0x39c0898afd032a 0x2a4133859d0d92 0x3062cf89f504c6 0xbf41d4832700b5) (w 0x30440388170ffe 0x29142ed81670bc2 0xfec05485c30b42 0x167c4fa84d90b8e))) (q (q (w 0x36206fc26704c6 0x41406f80d7006e 0x281426c8263027e 0x1e14033808b128e) (w 0x14c2cf89f50032 0xfec0d387e8806f 0x7a42e385e10bee 0x29dc44a8a8902ce)) (q (w 0x223c44c88871122 0x16845228289104a 0x167c4fa82630152 0x22e41ee87ba81b3) (w 0x6fc01b40df91ca 0x18e42ec8010806f 0x226417a87e70962 0x79445f864f0246)))) (q (q (q (w 0x2244403826304fa 0x21b4412888d1126 0x4602980370032 0x232207ec1970355) (w 0x44e44987a507c6 0x56c21280cd0821 0x1fa2066c4b103e6 0x7e417b82f901c2)) (q (w 0x79445f864f007e 0x2a43578157005e 0x98c04e859f13ea 0x99c029859d0d92) (w 0x83440b409d846e 0x239c45f864f064a 0x3f40458263013a 0xdc2ce86af0022))) (q (q (w 0x1a2c0c9401180a6 0x440240378892 0xa2407f409d8032 0xf7c31240fd8022) (w 0x6400088068247 0xee406a891c824f 0x4ae5a7863500ca 0x4aa099c179043d)) (q (w 0x17643b784bd0936 0x211c45e84630b2a 0x251c6228a05101e 0x402982670512) (w 0x165c588412b8032 0x13742f48cbd083a 0x198434886950eda 0x2642ca82f705f2)))))))) (q (q (q (q (q (w 0x1ffc4088cd508c6 0x201c4078847117a 0x1dd437182670512 0x4ac2d08a4507e6) (w 0x64000861f0116 0x55c008806309e2 0x64000881700a6 0x644ec8a048257)) (q (w 0x3f42718011074e 0x203a07ec0530256 0x3f404580630112 0x8fa031c0190002) (w 0x1e041fb8301060a 0x160a044c4cf0996 0x22c0bd80891512 0x2244449888d104a))) (q (q (w 0x24133888b1132 0x201c00c805301fa 0xc143c7412b8032 0x132c23083f70602) (w 0x1284575413584ce 0x2b1409a85830916 0x22c44381a9169a 0x224c41280630bfa)) (q (w 0x99c44588991122 0x3f41f987590e52 0x4ac278801900a6 0xda095c019100e) (w 0x8cc59b819d06ba 0x62c27a8a5f0086 0x167436482670346 0x195201bc5ad0e3e)))) (q (q (q (w 0x1a34225865b0832 0x119459c844906e6 0x1374398868b0326 0x316c29f8091006e) (w 0x1c7c522811301ee 0x1ca43ac87830ce2 0x16b42d0827d158e 0x79413383f30b3a)) (q (w 0x2264445855f0256 0x209444688931122 0x3f404580110032 0xde03185fd00a6) (w 0xc9c1bb825b00b5 0x157c1fb84cd0f02 0x8140c4817d02c2 0x99c1f9878305fa))) (q (q (w 0x10e0ab80d70782 0x4ec156825b0435 0x232c46889ed11ae 0x167436480431056) (w 0x18c2fe826702ae 0x14c008808b01fa 0x93a008c019006e 0x67c0ea8c4501ea)) (q (w 0x442ce86c90d6e 0x64000881b00a6 0xde04e812704c6 0x14442d982070a15) (w 0x1a423180f50de6 0x203c45e881b188a 0x14c144826703aa 0xdc00880190002))))) (w 0x6f 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136352328269855),(1,1805962143481282566),(4,215),(8,16107651127),(9,111064097464459),(10,4206335084793312657414),(11,1396214294534086694),(12,1581242),(14,1049451422851121288),(15,1490998),(17,9335174026807401980018),(18,1080966727187955758),(19,102814068359198),(20,2535600816101957642313832660918306),(21,8892371077308789956654),(23,91282533294832968266014734),(24,39881667659029755639283172213813092497),(27,1139547057649279022),(28,792724803412148267),(29,1121499123901980838),(30,1035928528602734689),(34,58830448975883),(36,9335174030110902853747),(37,8486321985116822626319),(38,102816619053134),(39,193128923104871765245213884422),(40,63473070155292609173970966),(41,15772106807),(42,9187564028380088311922),(43,11585037196439035723821),(44,359044928814317002647482449934),(45,1764718206156131694893904131506204),(46,193128923104894284342929514506),(48,616559730283776518244101374091),(51,15436611686),(52,16980517085),(54,309521583996816497659385143330),(55,12886425658),(56,284758551490908695319338639366),(57,842266599142613106),(58,93695551315155562946355227),(65,995357646566129743),(66,79724190720046),(67,8892402629995918401582),(68,170159960976375138586712815770638896873488),(69,1523770),(70,9150666050926625734753),(71,78624343506991),(73,9187437913295058837618),(74,1974507),(75,1139543212647653490),(76,11806425149670160793647),(77,75264524673625268142874670),(79,3467930593980750763120406401560156361378422831),(81,1581239),(84,203417369485362),(86,1117019164310503455),(90,129208119533682),(91,972869339001831560),(92,963870385950072966),(93,66497856896849515814010995),(94,9335174024611533095065),(96,163354978414220954758781132211328796262418),(97,202317723639856),(98,623996742056138868812214173756),(99,1040432128968474670),(100,2332724718724998253256490438705158),(101,136904701477017),(102,76472454143851894932709491),(103,792727004046802990),(104,1044962114861064231),(106,11879456814),(107,16913006716),(108,41875428520589207174041121264742391863),(109,136904366006386),(110,9335137999664885588082),(111,76170812786582068046520334),(113,517967839459205205),(114,112713364906123),(118,62129386946608),(120,2515288693821337037996725352390699),(122,132503030603822),(124,3408064),(125,58830449360938),(127,9335174021861546049650),(128,16174817433),(131,589330491615057957963795996786),(132,74959009189318598385393694),(133,9187518980838405644334),(134,1612416774937829446),(135,6288161053426657768778425201737759),(136,1121528814205984994),(138,1121498574078500910),(139,7261870192064704909931283600498710),(140,5682115147490138669098),(141,10470227999),(145,170161290326085189072113897386425176162338),(146,435612943369210359391100203294945976967215),(147,16644522048),(148,14765605018),(151,17530678889124769464139782),(152,14094516378),(153,8117274537297890394158),(158,70730646814484620961644594),(164,9335174024062179360814),(165,1925166),(167,9298276037809067155484),(168,111063224967282),(171,1917034),(172,1058446527477956654),(175,1925351),(179,13356005718149585920045),(180,128655813247022),(181,544997682620997697),(182,4036603680928788265304912132200575579160272930),(185,15906521293),(186,8523233532751855378478),(187,120960373448851),(191,119311106113690),(192,1035946125889290374),(193,1753174),(195,106115557187614),(197,463901001343385614),(198,1364706691409035286),(200,120960373448861),(205,128656954572938),(210,20771641890461717578116471400564219938),(212,1080969470195408960),(214,1974503),(215,12282290222),(216,11208286254),(217,16040910894),(218,1121513417552896114),(222,111063292403859),(223,1892398),(224,14764564507),(229,1139547607271792754),(231,995364245246730300),(232,120958829617266),(233,111064097464474),(234,16175194158),(244,13355924648407215857675),(245,9150287690829002579996),(247,102815813951534),(248,1974318),(249,139102315061402),(251,963881383482187891),(253,120960037904523),(258,208915598712892),(261,128655411011631),(263,129207381500043),(264,120959836577949),(265,9150666053128802877545),(270,1053959972025425967),(271,80274080784430),(272,9150643533480527052914),(273,963881381267652723),(274,940943844543340039500693594210),(275,9298276008673820950574),(276,824250549150687278),(277,1058466872469971101),(280,139101778436253),(284,747788327763868571996120236046),(288,277328793864097632646026510352),(290,93468220252206),(292,106115489734702),(293,8633846428353745231919),(294,7674638252319962095662),(296,1085458779393286190),(299,16711688238),(307,86),(309,11289920815357093109778),(311,102816619585650),(312,100617327632498),(314,124258908258418),(317,8670811988390598467730),(333,864787895008985224),(350,14020088512500851777563),(373,11142342363015744405542),(388,15089999657227778498594),(390,12618036865563303231567),(391,4612231017211802509372),(394,14351922699557398528015),(405,1612415116274950179),(407,14942074387581001416719),(421,7083910055710064762911),(425,16107700336),(431,1966192),(432,1099002567986659442),(435,129208120270962),(437,1035927976296177703),(447,842271545871089778),(448,1278096),(452,15705333875),(467,139104933027954),(472,1121523313359118450),(474,35738154893360),(478,1139544862251368636),(482,16912711804),(484,1693419988130136120),(485,1504246261309030414),(491,1693419987324829752),(498,247617025176164644919093821456),(502,6241787934),(504,1837530227665584200),(505,413),(507,563012083009683516),(508,76473745654662473360932978),(510,1071984270166999217),(512,114852565094406983399596124),(516,13872514559911175979064),(519,14161174642),(521,463918595677175822),(535,4612203994514123972650),(536,16643981377),(542,1540279456911474758),(545,1540278906820018198),(546,12322934001327489499150),(547,75264524642103368145567896),(553,1085494516071473297),(564,10994750418568285085706),(567,911200040096166707217247764527),(570,1711436585126035516),(580,16107405424),(607,74962256289195862197280815),(609,8781690634856966840435),(610,827018908129600988872463540271),(627,1657386792259289136),(641,100949106358957323512569887),(645,132505379938449),(660,9298276030116244635762),(661,32342455257719094366060550),(663,30790016974870),(664,990897483755503756),(669,1630361895557537869),(675,9664061455),(677,15906463915),(678,1396214294466838550),(680,1823976541990764550),(683,842273746773524594),(691,1139516821147566234),(693,276899572657911084732245871725231149004965029429477410),(714,66528238829624),(717,931039717331005828323848421448),(718,432),(719,420),(720,416),(722,139104932995102),(723,1139547611097522392),(726,428),(730,424),(731,517973337956999210),(736,1837523629186318408),(745,47834259308566),(746,837770146072379507),(750,297137952068374072137590857799),(757,921139219441970303187357696050),(759,134705007009907),(762,16980123835),(763,517972787932479526),(765,1278104),(767,1751918947952836614),(768,139100771729565),(769,309521584070648512699276427352),(772,1139547610090455154),(773,842274297670320242),(774,100616522227758),(775,76171477274727327435513970),(776,9187564034975346139281),(777,111228259463236327041671215),(786,20771641885508445931559944100682006562),(787,1135044010798751859),(790,32989308665882),(802,563016481593196636),(805,563009333223759931),(807,481918149437308975),(808,1139547609687883890),(809,1139547609419415666),(811,1139547607271874674),(817,282280554242613596177798807570),(819,62476251402708055010567876863376916514),(821,3449143),(822,31435871654542306642878486),(823,3514655),(824,3547451),(825,1135044007644422259),(830,10470162529),(833,3318043),(834,257522661221303457866307723295),(840,1805998429646979106),(843,886401642377635721902182555727),(847,1346631267655188514),(848,6899902032168378056819),(850,517972787932512298),(854,26391433527334),(855,3547439),(858,277328794306833002863205302288),(859,11437526296992653131814),(864,463901001410535438),(868,3547447),(869,32989308600346),(872,34760565381070958293868591),(873,846779546498056307),(874,36573843430029008950460454),(880,11806479192865622130736),(882,517946946456313882),(887,3318099),(888,7505115550093174195750185911320626),(889,66527433523256),(899,3514703),(909,124257096065138),(911,3514711),(915,842273747042017394),(919,3506368),(922,100949475365906288218857546),(923,100615582834826),(926,116004315774998),(931,1139547610493419634),(932,1058473471284396146),(933,3481963),(934,463919145969901590),(936,16711688337),(939,106115422896285),(942,3481969),(944,1135044010865786995),(951,1572942),(955,128655746220063),(959,481918149437284378),(962,15705047146),(963,8486367065094702358570),(967,36271648864101102147436578),(970,11437373169657520111647),(987,14020088509751939129436),(990,12323339334091253866566),(1024,10551893420373029634070),(1030,2765553771718065055210284430848821331445276727),(1044,1121523314298642585),(1052,32342566095827116572925966),(1055,13577312604387119996975),(1056,116010692010099),(1059,16644571256),(1069,9298280541963685781680),(1072,12618608874393092939858),(1075,122105677195626758332080162),(1085,131947905556510),(1088,37782879758955350617096239),(1107,6789108968389319221384),(1118,1116998272918429726),(1122,12953460782),(1123,869297544232149145),(1129,343),(1134,1819518574713471015),(1145,1080992561818869790),(1158,3383655),(1161,1117019159009239136),(1163,3449209),(1170,14020088509751603503133),(1174,3481959),(1177,1697887849535553558),(1182,4612194984015663063088),(1183,11142297321521979711530),(1187,1573020),(1204,8892253978219175354504),(1207,3481935),(1210,16174817464),(1220,111225344855148633803726895),(1223,3481903),(1224,136349643120727),(1225,113643639274792352479641625),(1226,12322780866295170981919),(1227,26297162157928486757777430),(1228,3449175),(1233,26599578134329822517215302),(1237,3416445),(1240,869297543829495962),(1242,1071983716048068679),(1255,126449676247070),(1256,563013732679901244),(1268,842274297670213779),(1269,33853797224871843798024226),(1270,1135039063197065312),(1273,12617969311018801094687),(1274,3449203),(1277,1121523313090437255),(1282,1573016),(1287,1135043453391888414),(1290,9150639008432972570679),(1292,105557411618831),(1303,8892402627797499715784),(1305,100949475365906288218857486),(1314,3416427),(1318,111225787599529898595065903),(1319,7464521003396424265348751385165871),(1320,108202661326189092844003375),(1323,11142698173774585741350),(1330,3449191),(1339,8634112159971199967296),(1341,16712106200),(1342,563016481593032760),(1343,1914056233065988110),(1344,100617260687510),(1348,1035945574924869696),(1351,1581244),(1364,103375628089503363965288518),(1370,14832697501),(1372,13356005721448725102666),(1378,12987070831177098764368),(1384,12282175623),(1400,106115422945437),(1404,1139544862318362829),(1406,11437373169657520209951),(1416,544988887400505424),(1425,129208119345182),(1434,1139544860908806301),(1437,136903762043084),(1444,136903761952921),(1489,1121515064739938449),(1500,76473708738656327737770163),(1518,136905574113463),(1527,117269494144196338226946082),(1529,122105197422654854925770786),(1530,106115422830749),(1539,12953264273),(1566,111225640025577860217970735),(1569,9298280541963954241712),(1570,1573008),(1571,8781690634858845749391),(1581,11585118260682304167978),(1595,224308023312483),(1616,136905573728423),(1624,138548935098399),(1626,139100771664029),(1642,113643491624268673533354039),(1670,936845489785151630),(1691,563016481593065532),(1705,16712081601),(1717,6442835983),(1728,109412398870107956040917039),(1738,837770698042949747),(1741,50180425894264476946820393908281098274),(1744,123617129618052973334986786),(1756,562985691509047338)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569750 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xbd429f81c10efd 0x176431a86390aba 0x99c03484630b2a 0x206c14488bd101e) (w 0x3e4522880503ca 0x40088037102a 0x24fa01bc0530032 0x111a021c1df045e)) (q (w 0x169c0e380bd1676 0x141c08883fd0af6 0x15aa031c5210b0e 0x19c426c816d00ae) (w 0x16845228a650b3a 0x167c4fa82630152 0x14c1c4806280af 0xb6a031c011006e))) (q (q (w 0x1a440f085b70412 0x29dc14185eb0eda 0x2094448813d111e 0x27d4054859d0ce2) (w 0x2bf42d2409d8b3e 0xdc2ce86c90022 0x2a6045826304ce 0xb6c0cb805700cd)) (q (w 0x98c054809d0646 0x642ce86710116 0x17f430f80110b26 0x3fc0298157006e) (w 0xdc029828909c6 0x2be2031c06300af 0x281204ec347145e 0xe9c3a3809d0196)))) (q (q (q (w 0x15c2c3852100c6 0xde0088019006e 0x1b9446e86830259 0xbf4060805b0bee) (w 0xfec19581e906ae 0x1dbc06c85db0bc2 0x4140b385c30b8e 0x251c50284d9027e)) (q (w 0x2400c80d700ce 0x27d4532815704ce 0xdc2d08a450b3e 0x15e045826300a6) (w 0x75462280f51885 0x4400c8053006e 0xa243c3405b824e 0x64436805b03ca))) (q (q (w 0x192a02dc05302ae 0x9044068565099a 0x1dbc2ca85e50bc6 0x204404884630dc2) (w 0x203c42388bd0ffe 0xa2462280d700ce 0x99c1f986e30b26 0x14c01b801102ae)) (q (w 0x22c00c800100b6 0x3c01f85fe80c7 0x1dfc1308bef052a 0x36e462d81a30316) (w 0x1ffc40882fd1102 0xa2406b8067117a 0x7942ce86710d92 0x64000808b00c6))))) (q (q (q (q (w 0x16c0298157006e 0x394207800a801f 0x26c126858102e6 0x75406d850b010e) (w 0x311407a8a05128e 0x15c008801909c6 0x3e0078053006e 0xfc14a831500b9)) (q (w 0x6641308bef00ea 0x68c0c5877f064e 0x8144408db918b6 0x35c033809105fa) (w 0x1b241f98783188a 0x3c0f2859d0ce2 0x640ab805b0116 0x2aa2007c053006e))) (q (q (w 0x2fcc4f586ef06ea 0xc241f84037845e 0x440d6800e807f 0x461c484c2801f) (w 0xf2a029c3a717b9 0x33a02bc21701a2 0x354114815903fa 0x7c0038005043e)) (q (w 0x21ec04684bf001e 0x3c00f880f188a 0x64000881b100e 0x7c1618174800b) (w 0x2c8c00c8a05001e 0x38c0d280f080b7 0x14140cf84d70d5a 0x32421e834f0a1a)))) (q (q (q (w 0x144402b807900fe 0x8dc4c480ed075a 0x263c4b7871f00b6 0x16b40b58b110eb2) (w 0x162c59183f30b6a 0x20443ff88050a6a 0x21ec4058019100e 0x15e133880f08c6)) (q (w 0x6cc06380110265 0x2c4424d800f003e 0x64000887b1036 0xbdc1da401184ce) (w 0x7942b08d9b056e 0x263c00882371312 0x15c3c285b50eba 0x206c007880f128e))) (q (q (w 0x201c40887ff100a 0x13c400c80011016 0x205c00c8c45000a 0x2242002c0190002) (w 0x3241c8801182b2 0x2234007801f04ce 0x201c03e807700d6 0x22400840578032)) (q (w 0xfd402b814901ae 0x5943a685d308c2 0x222c519873500d6 0x3c00f888d100e) (w 0x25bc1ab806f0122 0x1dbc2da892d0656 0x46133801900ce 0x3c00f81150009)))))) (q (q (q (q (q (w 0x16e0cf8d9480af 0xa9a02ec7850bee 0xa9a031c0f30c1a 0x195c32981cb00c2) (w 0x186007801f058e 0x9646dc80d50071 0x176465080850542 0x18406b82fd13a2)) (q (w 0x18c037800b010a 0x52c3c28a05058e 0xe600c800f003e 0xe407782710545) (w 0x2814163801100ae 0x14007801f0032 0xe7409b81308023 0x2c06985d307ea))) (q (q (w 0x251c007801f0baa 0x64033876f06ae 0x2b4400f403984ce 0xe402e4057801e) (w 0x3c00f8a05058e 0x64033876f06ae 0x724453403984ce 0x15c01c8d9501de)) (q (w 0x6450282c7128e 0xa6a01cc00f003e 0x1202bc1c9038a 0x1ac02c40398072) (w 0xd5c0cf81c900ae 0xd2a02bc26700ce 0x1dbc403888b0352 0x1cd440740598032)))) (q (q (q (w 0x48409840618a06 0x194c06b82fd0c5a 0x1d342e9845b07ea 0xa9c15080d304b2) (w 0x99c1ab8a05058e 0x15744c44063871e 0x135c6b587850ab2 0x13fc10b81db03ca)) (q (w 0x1dbc1ab806f14ae 0x1d611b82670032 0xfd430e810d04e9 0x34c3a685d308b6) (w 0x16d44968357054a 0x1d40cf806280ef 0xe402c8061071e 0x263c4b7892d0022))) (q (q (w 0x19c1ab85b50eba 0x99c00c876f00de 0x46002800f003e 0x42a01cc0191889) (w 0xe41a9801101aa 0x3c00f8019140a 0x57c0084059800a 0x18600c83530072)) (q (w 0x1e140f2805b14ad 0x2814163806f00c2 0x263c02c800f003e 0x1400c83530b6a) (w 0x6d4072834c80b7 0xa9c077800b1052 0x251c02d89fb058e 0x281401c83530022))))) (q (q (q (q (w 0x64002800f003e 0x186c2ec87b680c7 0x4a4293847d0936 0x1c6c00581370026) (w 0x360429f84d7071e 0x295c3538a451356 0x7942af8063033e 0x1bc4fd80610f0a)) (q (w 0x14c06b8059058e 0xd4c008894700b6 0x3c00f8a050072 0x942002c019000a) (w 0x3114407803d0452 0x4401881b000a 0x2812008c00f0032 0xac00240538032))) (q (q (w 0x44018011188a 0x1b2a008c00f0032 0x8542098325008e 0x19e400181e300f2) (w 0x1abc18680b101d6 0x1cbc2ce874d0e3e 0x34133800f0032 0x206c407803d08c6)) (q (w 0x1ffc402800f1006 0x44133880b100e 0x41400c80011026 0x3112001c019140a) (w 0x64000880308a6 0x28140018005001e 0x25400240018032 0x19c1ab805d0007)))) (q (q (q (w 0x3c00f8053058e 0x643b782670002 0x28141638760801b 0x1484007801f0032) (w 0x4002800d0092 0x4603483f8801b 0x294009802d011d 0x254017822d12d2)) (q (w 0x7c40408503071e 0x16742da86af12de 0x1bc3b7826700ce 0x1541f48065068e) (w 0x644a38a05058e 0x14006800f003e 0x29a009c0010072 0x2c12a801b0042))) (q (q (w 0x99c072871b00ee 0x3c00f8a05058e 0x141f48947068e 0x96400c876f0072) (w 0xc3c284e30c9e 0x7c4009880705fa 0x4406b845300ce 0xb1c02a81b5068e)) (q (w 0xe40068a0500de 0x3c00c8001003e 0xe1688001800a 0x2ee2002c5f50001) (w 0x180425881f30a96 0x409c83170462 0x251a006c005128e 0x34007c001196a))))))) (q (q (q (q (q (q (w 0xe3c108400d800a 0x157c322853f0936 0x46426c88e311ca 0x4e43ab82590de2) (w 0x167c4fa85b50e96 0x10bc47c40118002 0x2854204401391c6 0x218c47588ed0426)) (q (w 0x9a00cc3f30eea 0x4c478401b82e2 0x6e00d867c8027 0x55c0b48011029e) (w 0xd4a008c00103b6 0x99c3b780670d2e 0x76c00880190026 0x2008c5b5125a))) (q (q (w 0x6c000401397ea 0x5a4009814f0037 0x460a5800d0022 0x99c3b7869700cd) (w 0x211c00c85b5125a 0x52c006801106a6 0x7d4000400d84ae 0x661bf80008023)) (q (w 0x2010c1390001 0xbbc000402b8626 0xbe1788000805b 0x201cc2ed0001) (w 0xbcc000403d862e 0x14e001826a8093 0x202ac26f0001 0xb8c000405983de)))) (q (q (q (w 0x176173800080b7 0x2030c9e90001 0x54400040638aae 0x1d60bb800080df) (w 0x2039c0730001 0x64400040778ace 0x1fe65a800080fb 0x2042c60b0001)) (q (w 0x6f400040878c1e 0x22e0c380008113 0x4ba046c1d10001 0x2bc4000409b8006) (w 0x2960fd8000813b 0x2053c1f70001 0x1b4c00040a9918e 0x2f64d880008163))) (q (q (w 0x2012c0250001 0x13400040c18416 0x31e3008000809b 0x2064c3b10001) (w 0x1a84000403b8076 0x33e00186628197 0x2013c0270001 0x89400040d1966a)) (q (w 0x38e113800081b3 0x11a205dc0bb0001 0x8ac00040038006 0x3ae393800081cb) (w 0x2076c27b0001 0xe3c06b80018462 0x251c03386a5085e 0x52c0ed835302ae))))) (q (q (q (q (w 0x136406c40ef801a 0x251c03380d70042 0x3bc007835302ae 0x16d43c1874b001a) (w 0xef2006c14b07e6 0x3e1d3860900b6 0x264423180a90ff5 0x66c1fa8861118a)) (q (w 0x19f202dc16900b2 0x16c02e80210492 0x6a02dc16904ce 0x234c02d401b827e) (w 0x16e0a581690036 0xd5c0cd80e70e79 0x19c3b78021004e 0x16402d8947188a))) (q (q (w 0x16e0a5801f04ce 0x1fcc3ef87f100d9 0x6c24483c50ff6 0x6e0b480050026) (w 0x96405682b30a5d 0x84013804901ce 0x6c4238947188a 0x52c00f826700b6)) (q (w 0x14cc0d881d88037 0xe3c03781d30016 0x157c2da874b0a7e 0x8416780d50066) (w 0x251c5028c4506a6 0x164007825701ae 0x472007c15703b6 0x6408180a51692)))) (q (q (q (w 0xb3c01982450936 0x12403982f507ee 0x8403f80d7005a 0x251c5028c4506a6) (w 0x55c00d800f04ae 0x52c271800d0012 0xb140d7803a801b 0x66339803a801f)) (q (w 0x35c17a830f01c5 0x8401280c70072 0x6e0518847128e 0x6c02a86970edd) (w 0x24b40ab8025108e 0x28c03382670b6a 0x34007814b001a 0x2172006c1bf03e2))) (q (q (w 0x844a3400f821e 0x263c2a382388037 0xac54740258b6a 0x301c015c5fb004f) (w 0x960ed800d004a 0xce60380bd0bf5 0x131424d8d3701bd 0x1c1c2a3835f00ea)) (q (w 0x6040c180330b5a 0xbd40038841017e 0x3405880cb0092 0x32a019c02500ee) (w 0x14cc0bf40598182 0x1d42f7861714f6 0x32c02488410596 0x9601280330162)))))) (q (q (q (q (q (w 0xbac10a893f0095 0x1a7c0014033846e 0xab414840038406 0xf4066404b84ba) (w 0x16e5028009128e 0x62c356832f10cd 0x76c024405d8346 0x99412e805d00db)) (q (w 0x22340d1829704b2 0x167c335888f104a 0xdac006405d81ce 0xbac12c806c80df) (w 0x1740be806f052e 0x263c00f826701ce 0x342cf866b0b6a 0x20fc1f6847480bb))) (q (q (w 0x85c19180410006 0x49411b804b05d6 0x204c40e88070346 0x14d402e87ff1022) (w 0x3e44d58353003e 0x263c1f987590dc6 0x342cf866b0b6a 0xa5c1ae80708007)) (q (w 0x22440d1842f0bee 0x176447888d1132 0x99403d852b0f09 0x12c1758297042e) (w 0x8dc0be80c300de 0x99c00680e700ba 0x263c1f98759003e 0x12e2cf866b0b6a)))) (q (q (q (w 0x20540d189cf0bed 0x16c001804b1026 0xd4c00f8267001a 0x223435a4003804a) (w 0x1b040c5832703fe 0x8b419a8c450122 0x9615585930d82 0x9404089750edd)) (q (w 0xa5c155819904ba 0x7c07381a3052a 0x342cf866b04ce 0x238c1558992804b) (w 0x4046a983350fa2 0x19c00288e504a6 0xc1f98775004a 0x1b44405402584ce))) (q (q (w 0x944098095102a 0xc0068267003e 0x9653f85b48007 0xb2025c1170885) (w 0x5140f5815d0496 0x31420082f50936 0x225c4488893149e 0x8405d405d8242)) (q (w 0x203c04589250fba 0xb140db803a80df 0x16e00d805a80e3 0xd6411180ab0135) (w 0x11141a5838f008e 0x251c445813f07b2 0x48441282670012 0x221c50c88931002))))) (q (q (q (q (w 0x11e2d687070cde 0x235445582bd1001 0x1ce658814f02e2 0x189a03ac0470019) (w 0x7c0738075000a 0x17444c407584ce 0x39c443805b1002 0x1d642d6866f003e)) (q (w 0x3413383f30f06 0x1cc10e801280bb 0x2403a805d000a 0x16b4337801f01ce) (w 0x99c0af83f30f06 0x76c02c4013801a 0x251c6b58021004a 0x5f41908353046e))) (q (q (w 0x4e006815f0026 0x9c1c08c070235 0x4e0d6801280b3 0x164009801b0005) (w 0x10ec04181288027 0x6a4222834b071e 0x11c4a3888b0042 0x1c1c4498a19110e)) (q (w 0x28c00682670b5a 0x57c3bb40478026 0x1c417a8431061e 0x8dc01281db005a) (w 0x28c46880d71ad6 0x16c023801b02fa 0x6e00680130146 0x281201dc2c70075)))) (q (q (q (w 0x6c62280a308a6 0x28200dc0130146 0x22401a808f02aa 0x88c05381d3000e) (w 0x104c1e7838f0252 0x251c50280210696 0x20413383570012 0x311400d8067001a)) (q (w 0x1e00980a30ede 0x1d44165809d0701 0x24f40af88148027 0x16c40b880f103a) (w 0x344038817046e 0x6200dc0071016 0x2054076802d007a 0xec030819f0bee))) (q (q (w 0xc0038813058e 0x21ec4e78021097e 0x251c407880704ce 0x6c0068007140a) (w 0x176403480d08033 0x6e53e83c9103a 0x2052016c1ad0031 0xec04a819f0bee)) (q (w 0x20740e7807c8077 0xc34191805b07ea 0xec40d84630036 0x202c4e780210006) (w 0x28144a3880f100e 0x1dd42d6871f0032 0x1c016881307e6 0x199c037400384ce)))))))) (q (q (q (q (q (q (w 0x180c158849b093a 0x1dd43c1802914fa 0x7c40887ff07e6 0x14507881d0146) (w 0x99c009881b08c6 0x4040844019901e 0x203c0098019102e 0x1440e80a3003e)) (q (w 0x12a001c0070006 0xc06e400586ae 0x1400640078b0a 0x4e0158a04800b) (w 0x8a00cc4af01c9 0x2a00dc0130006 0x83c018808d0372 0x2400980210962))) (q (q (w 0xc1b38947188a 0x268a003c0070b16 0xe3c3b781a91512 0x1f4000809707ea) (w 0x118c62280090962 0x6c42382671116 0xf5a005c003128e 0x1a431d40239266)) (q (w 0x1c00540298aea 0x311c00e8106800f 0xc1b380130e92 0x2e408f400b8b16) (w 0x2c0dc81c7016e 0x240098221016a 0xc4a3801b188a 0x139c1d583e48017)))) (q (q (q (w 0x1b1422f875d187a 0xa54011868506aa 0x19c1b589130cda 0xacc11b88cb0016) (w 0x244073800702fa 0x211c133801f188a 0xf401483530036 0x13a003c00d128e)) (q (w 0x1abc10b893f0082 0x1df407480e106ae 0x144c66a80230daa 0x22f411b84630346) (w 0x201c591880f1026 0xa41a980070ffe 0x3401e801b108e 0x31140488003128e))) (q (q (w 0x12a003c267003e 0x1b24005c99914ca 0x2a2451987090e06 0x24006876f1432) (w 0x39c033888b04ce 0x2600f815f04ce 0x2400dc09506a5 0x1aa4335800a8013)) (q (w 0x1dbc6b58357042e 0x39c11b800d04ce 0x5f41b5801f04ce 0x340af80670012) (w 0x63401940098036 0x1240a981db00fa 0xd3401a811f0072 0x2d24010800d0126))))) (q (q (q (q (w 0x2c8c4e780130032 0x1ef4098400b8006 0x265c36283f512de 0xb3c005401b852e) (w 0x68c009801b04b2 0x273c010800d1026 0x2e8a005c0031646 0x99c1a9800b01a6)) (q (w 0x645a4801f100e 0x1dbc3088013128e 0x251c00980191692 0x2e004880f188a) (w 0x340d1806d0431 0x135c1b0401984b2 0x218452885d907ea 0x245c4cc8a650792))) (q (q (w 0xf2200dc003001a 0x243402987750bca 0x542a88a510d76 0x6200ac003001a) (w 0x6c354801500f2 0xa5412c80af01d2 0x1dbc4e7809f0d6e 0x35c4a385350042)) (q (w 0x68c40387ff000e 0x7c0018b231026 0x211c23188bd001a 0x2440782670016) (w 0x2639b8012800f 0x440048a8100c5 0x1c001805501d6 0x95442d4007928e)))) (q (q (q (w 0xf425886508013 0x1772008c0030017 0x184c222834b158a 0x99c3b78a190352) (w 0xfcc3ac87291116 0x1e1400483530abe 0x25bc06b85fd188a 0x344a380110b6a)) (q (w 0x143b74015800e 0x39c00a800580ce 0x167c53289990cd6 0x14ba00ac267003e) (w 0x1e3c04d82ad0166 0x85c0ef81e70342 0x1dbc6b58801004a 0x263c0be882b01ce))) (q (q (w 0x99c397866f0b6a 0x11bc11b8a4d06f2 0x3114278800906a6 0xfcc3ac85fd027e) (w 0x540be801101ae 0x7c0038785128e 0x19ac0738005001a 0x7c2cf8a651332)) (q (w 0x2c4a3400584ce 0x21ec526400b8006 0x201c622800906a6 0x35c1f98759101e) (w 0x1c3c280050016 0x5c0174009801a 0x76c1fb82f50646 0x1d6452682eb099a)))))) (q (q (q (q (q (w 0x3432008c00d07e6 0x9543b7883900d6 0x68c00888170a16 0x24271806701b6) (w 0xc4a380130042 0x203c4038c450f0a 0x263c2cf866b01ae 0x7c002800b0b6a)) (q (w 0x16003800d04ce 0x14c402f8065073d 0x1c01e84b10002 0x64a38021188a) (w 0x1d142e085e30b35 0x2ae429d81df1b42 0x14429484d701f6 0x1dd4001800d09e2))) (q (q (w 0x68c2a6400987e6 0x24271806704ea 0x2ad41c78b1106e2 0x1f4098849b0956) (w 0x222c23189f307ea 0x211c3c28825111a 0x3e452280e7000a 0x342cf89990cd6)) (q (w 0x84133801f000e 0x406b8003128e 0xc2463b853a8013 0x8dc52680990c4a) (w 0x1e14001835313da 0x1d6437180f9148a 0x35c003800d07e6 0x7c00288470566)))) (q (q (q (w 0x2652005c82b1196 0x26c1c98045136a 0x16d44b788010166 0xdac00585870ede) (w 0x1e540cf81a10346 0x5f4159882b001e 0x4fc3c280010012 0x39c0028847128e)) (q (w 0x1cbc337859f0cd6 0x99c00f8007001a 0x8dc0918a4c8013 0x20443ff835311e6) (w 0xfcc3ac880f100e 0xde401f400b8f0a 0xdc1da86231622 0x26643798003001a))) (q (q (w 0x16542f285e30b3e 0x164c403881108c6 0x203c00080d70016 0x211c00487ff117a) (w 0x99c003800d000a 0xa5405780ce8017 0x2c0d180430d6e 0x1654335898f0bca)) (q (w 0x406b859f0b6a 0x201c40788bd08c6 0x211c00487ff1022 0x99c001801f000a) (w 0x16003800d0f0a 0xc06482c3010d 0x15c04240098026 0x13400982c30012))))) (q (w 0x3400280eb0496 0x31140018947000e 0x4c60380018002 0xc01383808007) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h16 h31 h55 h59 h61 h79 h84 h86 h90 h95 h97 h103 h109 h112 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569750 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3963 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1081 18),(R u109 Z2091 109),Z3087⟩,⟨⟨Z320,Z4063,Z320,Z320⟩,(R u18 Z1299 18),(R Z2271 u112 112),Z3446⟩,⟨(R Z561 u79 79),Z1507,Z2621,Z3680⟩,⟨(R u16 Z789 16),(R u98 Z1829 98),(R (R Z2804 u86 86) u114 114),Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3983,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1171,(R u98 Z2148 98),Z3194⟩,⟨⟨(R Z401 u80 80),Z4091,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1389 u95 95) u123 123),Z2343,Z3521⟩,⟨Z618,Z1606,Z2678,Z3724⟩,⟨Z934,Z1905,(R Z2884 u55 55),Z3901⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4023,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1205 u20 20),(R Z2195 u59 59),(R u127 Z3260 127)⟩,⟨⟨(R u65 Z447 65),Z4119,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1427,(R u63 Z2399 63),Z3574⟩,⟨(R u16 Z674 16),(R u34 Z1719 34),(R (R Z2726 u55 55) u61 61),Z3794⟩,⟨Z963,(R u98 Z1950 98),(R (R Z2933 u59 59) u61 61),Z3922⟩⟩,⟨⟨⟨Z277,Z4044,Z277,Z277⟩,Z1247,Z2228,Z3323⟩,⟨⟨Z528,Z4155,Z528,Z528⟩,(R (R Z1473 u31 31) u61 61),Z2525,Z3613⟩,⟨(R u16 Z725 16),Z1770,Z2757,Z3831⟩,⟨Z1032,Z2028,Z2972,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3967 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1094 18),(R u109 Z2102 109),(R Z3094 u59 59)⟩,⟨⟨(R Z347 u79 79),Z4068,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1341,(R u109 Z2309 109),Z3467⟩,⟨Z593,Z1513,Z2643,Z3688⟩,⟨(R u16 Z793 16),(R u98 Z1840 98),(R u127 Z2841 127),Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3995,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1180 u95 95),(R u98 Z2157 98),(R Z3200 u61 61)⟩,⟨⟨(R Z405 u80 80),(R Z4103 u103 103),(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1393 u95 95) u123 123),(R u109 Z2361 109),Z3539⟩,⟨Z630,(R Z1628 u31 31),(R u84 Z2682 84),Z3758⟩,⟨(R Z938 u20 20),(R u34 Z1916 34),Z2892,(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4029,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u84 Z1215 84),Z2203,(R u63 Z3267 63)⟩,⟨⟨Z455,Z4123,Z455,Z455⟩,(R u84 Z1437 84),Z2446,Z3579⟩,⟨Z702,(R u98 Z1736 98),Z2732,Z3805⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z1982 u55 55),Z2946,Z3926⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4048,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,Z1259,Z2233,Z3328⟩,⟨⟨Z532,Z4159,Z532,Z532⟩,Z1490,(R u34 (R u18 Z2551 18) 34),Z3620⟩,⟨(R Z750 u31 31),Z1792,Z2767,Z3837⟩,⟨Z1043,Z2053,Z2990,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3973 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1141,(R Z2114 u97 97),Z3113⟩,⟨⟨Z353,Z4074,Z353,Z353⟩,(R (R Z1363 u31 31) u59 59),(R (R u109 Z2323 109) u125 125),Z3491⟩,⟨Z600,Z1526,Z2647,Z3697⟩,⟨(R u16 Z797 16),Z1855,(R Z2855 u103 103),Z3884⟩⟩,⟨⟨⟨Z176,Z4009,Z176,Z176⟩,Z1185,(R u98 Z2163 98),Z3222⟩,⟨⟨(R u1 Z421 1),(R Z4109 u103 103),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1398,(R u109 Z2365 109),Z3545⟩,⟨Z650,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u84 Z2692 84),Z3773⟩,⟨(R u84 Z949 84),(R u98 Z1936 98),(R Z2909 u128 128),Z3912⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4033,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u84 Z1225 84),(R Z2217 u123 123),(R u63 Z3271 63)⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R Z4137 u112 112),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,Z1447,(R u16 Z2454 16),Z3591⟩,⟨Z715,Z1751,Z2745,Z3813⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2013,(R (R Z2960 u123 123) u125 125),Z3934⟩⟩,⟨⟨⟨Z309,(R Z4053 u103 103),Z309,Z309⟩,Z1277,Z2252,Z3339⟩,⟨⟨Z542,Z4163,Z542,Z542⟩,(R Z1498 u125 125),Z2594,Z3637⟩,⟨(R u16 Z781 16),Z1799,Z2778,Z3849⟩,⟨Z1064,(R (R Z2061 u103 103) u112 112),Z2997,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z3978 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2125 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z383,Z4078,Z383,Z383⟩,Z1369,(R (R u109 Z2328 109) u125 125),Z3498⟩,⟨(R Z614 u80 80),Z1542,Z2664,Z3716⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z1886 109),Z2872,Z3896⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4018,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1192,Z2174,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z4113 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1415 u20 20),Z2382,Z3559⟩,⟨(R u109 Z654 109),(R u34 (R u1 Z1663 1) 34),Z2719,Z3789⟩,⟨(R u84 Z953 84),(R u98 Z1943 98),Z2920,Z3916⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4038 u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1235,(R Z2222 u123 123),Z3317⟩,⟨⟨Z519,Z4141,Z519,Z519⟩,Z1464,Z2499,Z3601⟩,⟨(R Z719 u80 80),Z1764,(R Z2751 u125 125),Z3826⟩,⟨(R u84 Z1021 84),Z2019,Z2965,Z3938⟩⟩,⟨⟨⟨Z316,Z4059,Z316,Z316⟩,(R (R Z1285 u81 81) u90 90),Z2259,Z3427⟩,⟨⟨Z554,Z4167,Z554,Z554⟩,Z1502,(R (R Z2615 u55 55) u59 59),Z3649⟩,⟨(R u16 Z785 16),(R u34 Z1811 34),Z2787,Z3861⟩,⟨(R (R Z1071 u81 81) u86 86),Z2068,(R (R Z3016 u90 90) u114 114),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3964 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1083 18),Z2093,Z3091⟩,⟨⟨Z322,Z4064,Z322,Z322⟩,(R u18 Z1303 18),(R Z2275 u112 112),Z3447⟩,⟨(R Z564 u79 79),Z1508,Z2623,Z3683⟩,⟨(R u16 Z790 16),(R u98 Z1836 98),(R (R Z2805 u86 86) u114 114),Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3985,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1176 u95 95),(R u98 Z2151 98),Z3196⟩,⟨⟨Z402,Z4093,Z402,Z402⟩,(R (R Z1390 u95 95) u123 123),Z2345,Z3524⟩,⟨Z621,(R u16 Z1618 16),Z2679,Z3745⟩,⟨Z935,(R u34 Z1906 34),Z2886,Z3902⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4025 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1208 u20 20),(R Z2196 u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4120,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u84 Z1428 84),(R u63 Z2401 63),Z3575⟩,⟨(R u16 Z675 16),(R u34 Z1723 34),Z2727,Z3799⟩,⟨(R Z969 u81 81),Z1955,(R (R Z2934 u59 59) u61 61),Z3923⟩⟩,⟨⟨⟨Z282,Z4045,Z282,Z282⟩,Z1248,Z2229,Z3324⟩,⟨⟨Z529,Z4156,Z529,Z529⟩,Z1478,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3614⟩,⟨(R u16 Z726 16),Z1780,Z2761,Z3832⟩,⟨Z1037,Z2031,Z2977,Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z3969 u79 79) u103 103),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1129,(R u109 Z2103 109),(R Z3096 u59 59)⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4070 u112 112),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1343,(R u109 Z2313 109),Z3473⟩,⟨Z594,Z1515,(R Z2644 u123 123),Z3690⟩,⟨(R u16 Z794 16),(R u98 Z1841 98),(R u127 Z2843 127),Z3881⟩⟩,⟨⟨⟨Z139,(R Z3999 u112 112),Z139,Z139⟩,(R Z1181 u95 95),(R u98 Z2158 98),(R Z3201 u61 61)⟩,⟨⟨Z406,(R (R Z4105 u103 103) u112 112),Z406,Z406⟩,Z1394,(R u109 Z2362 109),Z3540⟩,⟨Z632,Z1643,(R u84 Z2683 84),Z3762⟩,⟨(R Z940 u20 20),(R u34 Z1917 34),(R Z2906 u128 128),Z3907⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4030,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1216,Z2205,(R u63 Z3268 63)⟩,⟨⟨Z459,(R Z4133 u112 112),Z459,Z459⟩,(R u84 Z1438 84),(R u16 Z2448 16),Z3582⟩,⟨Z703,(R u98 Z1739 98),Z2736,Z3806⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z1983 u55 55),Z2947,(R Z3928 u103 103)⟩⟩,⟨⟨⟨Z300,Z4049,Z300,Z300⟩,Z1260,Z2235,Z3333⟩,⟨⟨Z533,Z4160,Z533,Z533⟩,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3632⟩,⟨(R u16 Z778 16),(R (R Z1793 u97 97) u103 103),Z2768,Z3841⟩,⟨Z1044,Z2056,Z2991,(R Z3949 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3975 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1151 u31 31) u55 55),Z2117,Z3117⟩,⟨⟨(R u16 Z361 16),Z4075,(R u16 Z361 16),(R u16 Z361 16)⟩,(R (R Z1364 u31 31) u59 59),(R (R u109 Z2325 109) u125 125),Z3493⟩,⟨Z606,Z1529,Z2652,Z3703⟩,⟨(R u16 Z798 16),Z1868,Z2859,Z3885⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4011,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1186,Z2166,Z3223⟩,⟨⟨(R u1 Z423 1),(R Z4110 u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1401,Z2374,Z3546⟩,⟨(R u109 Z651 109),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u84 Z2693 84),Z3774⟩,⟨(R u84 Z950 84),(R u98 Z1937 98),(R Z2910 u128 128),Z3913⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4034,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u84 Z1226 84),Z2218,(R u63 Z3272 63)⟩,⟨⟨Z512,(R Z4138 u112 112),Z512,Z512⟩,Z1452,(R u16 Z2455 16),Z3593⟩,⟨Z716,Z1752,(R Z2747 u125 125),Z3816⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2014,(R (R Z2961 u123 123) u125 125),Z3935⟩⟩,⟨⟨⟨Z310,Z4054,Z310,Z310⟩,Z1280,Z2253,Z3341⟩,⟨⟨Z546,Z4164,Z546,Z546⟩,(R (R Z1499 u95 95) u125 125),Z2597,Z3639⟩,⟨(R u16 Z782 16),(R u34 Z1800 34),Z2779,Z3854⟩,⟨Z1065,(R (R Z2062 u103 103) u112 112),Z3003,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z3979 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1156,(R u34 Z2128 34),(R Z3121 u123 123)⟩,⟨⟨Z389,(R Z4079 u103 103),Z389,Z389⟩,Z1370,Z2329,Z3500⟩,⟨Z615,(R (R Z1548 u86 86) u90 90),(R Z2670 u20 20),Z3719⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z1887 109),(R Z2880 u55 55),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4019,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1197,Z2179,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z440 65),(R Z4115 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1420 u20 20),(R u63 Z2388 63),Z3560⟩,⟨(R u109 Z663 109),(R u34 (R u1 Z1666 1) 34),(R (R Z2721 u55 55) u61 61),Z3791⟩,⟨Z960,(R u98 Z1944 98),Z2921,Z3917⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4039,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1236,Z2223,Z3318⟩,⟨⟨Z522,Z4145,Z522,Z522⟩,(R (R Z1469 u31 31) u61 61),Z2511,Z3602⟩,⟨(R Z720 u80 80),Z1765,(R Z2752 u125 125),Z3828⟩,⟨Z1023,Z2020,Z2966,Z3939⟩⟩,⟨⟨⟨Z317,Z4060,Z317,Z317⟩,(R (R Z1286 u81 81) u90 90),Z2265,Z3428⟩,⟨Z558,Z1503,(R (R Z2616 u55 55) u59 59),Z3661⟩,⟨(R u16 Z786 16),(R u98 Z1826 98),Z2793,Z3863⟩,⟨(R (R Z1072 u81 81) u86 86),Z2080,(R (R Z3017 u90 90) u114 114),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3965 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1087 18),(R u109 Z2096 109),(R Z3092 u59 59)⟩,⟨⟨Z329,Z4065,Z329,Z329⟩,(R u18 Z1306 18),(R u109 Z2303 109),Z3462⟩,⟨Z565,Z1509,(R Z2641 u123 123),Z3684⟩,⟨(R u16 Z791 16),(R u98 Z1837 98),(R u127 Z2834 127),Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3987,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1177 u95 95),(R u98 Z2152 98),(R Z3198 u61 61)⟩,⟨⟨(R Z403 u80 80),Z4095,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1391 u123 123),(R Z2351 u45 45),Z3536⟩,⟨Z624,(R u16 Z1620 16),(R u84 Z2680 84),Z3749⟩,⟨Z936,(R u34 Z1910 34),Z2888,Z3903⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4026,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u84 Z1213 84),Z2197,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z450 65),Z4121,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u84 Z1429 84),(R u63 Z2402 63),Z3577⟩,⟨Z681,(R u34 (R Z1729 u2 2) 34),Z2729,Z3800⟩,⟨(R u84 (R u82 Z997 82) 84),Z1959,(R (R Z2935 u59 59) u61 61),Z3924⟩⟩,⟨⟨⟨Z288,Z4046,Z288,Z288⟩,Z1251,Z2230,Z3325⟩,⟨⟨Z530,Z4157,Z530,Z530⟩,Z1479,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3616⟩,⟨(R u16 Z729 16),Z1781,Z2762,Z3833⟩,⟨Z1038,Z2033,Z2978,Z3945⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3970 u79 79),Z88,Z88⟩,Z1130,Z2106,Z3111⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4071,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1344,(R u109 Z2317 109),Z3488⟩,⟨Z595,Z1516,(R Z2645 u123 123),Z3691⟩,⟨(R u16 Z795 16),Z1850,(R u127 Z2847 127),Z3882⟩⟩,⟨⟨⟨Z172,Z4005,Z172,Z172⟩,Z1182,(R u98 Z2160 98),Z3220⟩,⟨⟨(R u1 Z417 1),(R Z4106 u103 103),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1395,(R u109 Z2363 109),Z3542⟩,⟨(R Z640 u45 45),(R (R Z1653 u80 80) u95 95),Z2690,Z3763⟩,⟨(R Z941 u20 20),(R u34 Z1922 34),(R Z2907 u128 128),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4031,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1217,Z2211,(R u63 Z3269 63)⟩,⟨⟨Z486,(R Z4135 u112 112),Z486,Z486⟩,Z1439,(R u16 Z2450 16),Z3585⟩,⟨Z705,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2738,Z3808⟩,⟨(R u84 (R u82 Z1007 82) 84),(R Z1984 u55 55),Z2948,Z3929⟩⟩,⟨⟨⟨Z303,Z4050,Z303,Z303⟩,Z1273,Z2240,Z3335⟩,⟨⟨Z534,Z4161,Z534,Z534⟩,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3633⟩,⟨(R u16 Z779 16),(R (R Z1794 u97 97) u103 103),Z2773,Z3847⟩,⟨Z1048,(R (R Z2058 u103 103) u112 112),Z2992,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3976 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2119 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u16 Z362 16),Z4076,(R u16 Z362 16),(R u16 Z362 16)⟩,(R (R Z1366 u31 31) u59 59),(R (R u109 Z2326 109) u125 125),Z3495⟩,⟨(R Z612 u80 80),Z1530,Z2653,Z3704⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1874 u45 45),Z2870,Z3886⟩⟩,⟨⟨⟨Z185,Z4015,Z185,Z185⟩,Z1190,Z2170,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u1 Z424 1),(R Z4111 u103 103),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1404,Z2375,Z3547⟩,⟨Z652,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2700,Z3784⟩,⟨(R u84 Z951 84),(R u98 Z1938 98),(R Z2911 u128 128),Z3914⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4035,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u84 Z1227 84),(R Z2219 u123 123),(R u63 Z3273 63)⟩,⟨⟨Z515,(R Z4139 u112 112),Z515,Z515⟩,Z1453,Z2456,Z3594⟩,⟨Z717,Z1754,(R Z2748 u125 125),Z3817⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2016,(R Z2963 u125 125),Z3936⟩⟩,⟨⟨⟨Z314,(R Z4056 u112 112),Z314,Z314⟩,(R (R Z1282 u81 81) u90 90),Z2257,Z3384⟩,⟨⟨Z547,Z4165,Z547,Z547⟩,Z1500,Z2598,Z3641⟩,⟨(R u16 Z783 16),(R u34 Z1802 34),Z2781,Z3858⟩,⟨Z1069,Z2064,(R (R Z3013 u90 90) u114 114),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z3980 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1167,(R u34 Z2134 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z395,Z4081,Z395,Z395⟩,Z1381,Z2341,Z3505⟩,⟨(R Z616 u80 80),(R (R Z1551 u86 86) u90 90),(R Z2671 u20 20),Z3721⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u109 Z1898 109),(R Z2881 u55 55),Z3898⟩⟩,⟨⟨⟨Z194,Z4020,Z194,Z194⟩,Z1202,(R Z2191 u59 59),(R Z3228 u125 125)⟩,⟨⟨(R u65 Z443 65),Z4116,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u84 Z1425 84),(R u63 Z2390 63),Z3566⟩,⟨(R u109 Z664 109),(R u34 (R u1 Z1668 1) 34),(R (R Z2722 u55 55) u61 61),Z3792⟩,⟨Z961,(R u98 Z1948 98),Z2922,Z3918⟩⟩,⟨⟨⟨Z244,(R Z4041 u112 112),Z244,Z244⟩,Z1239,Z2224,Z3319⟩,⟨⟨Z524,Z4153,Z524,Z524⟩,(R (R Z1470 u31 31) u61 61),Z2512,Z3603⟩,⟨(R Z721 u80 80),Z1766,Z2753,Z3829⟩,⟨Z1025,Z2021,Z2968,(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z318,Z4061,Z318,Z318⟩,(R u18 Z1290 18),Z2269,Z3441⟩,⟨(R Z559 u79 79),Z1504,(R (R Z2619 u55 55) u59 59),Z3665⟩,⟨(R u16 Z787 16),(R u98 Z1827 98),(R (R Z2801 u86 86) u114 114),Z3864⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z2086 u45 45),Z3071,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3966 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1089 18),(R u109 Z2097 109),(R Z3093 u59 59)⟩,⟨⟨Z332,(R Z4067 u103 103),Z332,Z332⟩,Z1311,(R u109 Z2307 109),Z3465⟩,⟨(R u16 Z571 16),Z1510,(R Z2642 u123 123),Z3686⟩,⟨(R u16 Z792 16),(R u98 Z1839 98),(R u127 Z2837 127),Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3993 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1179 u95 95),(R u98 Z2154 98),(R Z3199 u61 61)⟩,⟨⟨(R Z404 u80 80),Z4097,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1392 u95 95) u123 123),(R Z2354 u45 45),Z3538⟩,⟨Z626,(R u16 Z1623 16),Z2681,Z3756⟩,⟨Z937,(R u34 Z1911 34),Z2889,Z3904⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4028,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u84 Z1214 84),Z2200,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z452 65),Z4122,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1430,(R u127 (R u109 Z2420 109) 127),Z3578⟩,⟨(R u16 Z687 16),(R u98 Z1735 98),Z2730,Z3803⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z1979 u55 55),(R (R Z2938 u59 59) u61 61),Z3925⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4047,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1254,Z2231,Z3327⟩,⟨⟨Z531,Z4158,Z531,Z531⟩,Z1481,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3619⟩,⟨Z735,Z1782,Z2763,Z3835⟩,⟨Z1039,Z2037,Z2989,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z3972 u79 79) u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1135,(R u109 Z2109 109),Z3112⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4073,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1355,(R u109 Z2320 109),Z3489⟩,⟨Z599,Z1521,(R Z2646 u123 123),Z3696⟩,⟨(R u16 Z796 16),Z1852,(R u127 Z2850 127),Z3883⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4007,(R u84 Z175 84),(R u84 Z175 84)⟩,Z1184,(R u98 Z2161 98),Z3221⟩,⟨⟨(R u1 Z420 1),(R Z4108 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1397,(R u109 Z2364 109),Z3543⟩,⟨(R Z643 u45 45),(R (R Z1654 u95 95) u128 128),(R u84 Z2691 84),Z3765⟩,⟨(R u84 Z948 84),(R u98 Z1932 98),Z2908,Z3910⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4032,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1218,Z2214,(R u63 Z3270 63)⟩,⟨⟨Z498,(R Z4136 u112 112),Z498,Z498⟩,(R u84 Z1440 84),(R u16 Z2453 16),Z3586⟩,⟨Z714,Z1746,Z2739,Z3809⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2011,(R (R Z2959 u123 123) u125 125),(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z308,Z4051,Z308,Z308⟩,Z1274,Z2242,Z3337⟩,⟨⟨Z541,Z4162,Z541,Z541⟩,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3635⟩,⟨(R u16 Z780 16),(R (R Z1795 u97 97) u103 103),Z2776,Z3848⟩,⟨Z1063,(R (R Z2059 u103 103) u112 112),Z2994,(R Z3952 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3977 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2122 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z382,Z4077,Z382,Z382⟩,(R (R Z1367 u31 31) u59 59),(R (R u109 Z2327 109) u125 125),Z3496⟩,⟨(R Z613 u80 80),Z1536,Z2655,Z3706⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1877 u45 45),Z2871,Z3895⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4017,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1191,Z2172,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z426 1),(R Z4112 u103 103),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1407,(R Z2381 u112 112),Z3553⟩,⟨(R u109 Z653 109),(R (R Z1658 u80 80) u128 128),Z2710,Z3787⟩,⟨(R u84 Z952 84),(R u98 Z1942 98),Z2912,Z3915⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4036,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1228,(R Z2221 u123 123),(R u63 Z3274 63)⟩,⟨⟨Z518,(R Z4140 u112 112),Z518,Z518⟩,Z1455,Z2488,Z3596⟩,⟨(R Z718 u80 80),Z1763,(R Z2750 u125 125),Z3823⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2017,(R (R Z2964 u123 123) u125 125),Z3937⟩⟩,⟨⟨⟨Z315,Z4057,Z315,Z315⟩,(R (R Z1283 u81 81) u90 90),Z2258,Z3424⟩,⟨⟨Z548,Z4166,Z548,Z548⟩,Z1501,Z2604,Z3644⟩,⟨(R u16 Z784 16),(R u34 Z1810 34),Z2782,Z3860⟩,⟨(R (R Z1070 u81 81) u86 86),Z2067,(R (R Z3015 u90 90) u114 114),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3981,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1168,(R u98 Z2145 98),Z3177⟩,⟨⟨(R Z400 u80 80),(R Z4085 u112 112),(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1388 u95 95),Z2342,Z3517⟩,⟨(R Z617 u80 80),(R (R Z1552 u86 86) u90 90),(R Z2673 u20 20),Z3722⟩,⟨Z917,(R (R Z1901 u97 97) u103 103),(R Z2883 u55 55),Z3900⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4022 u103 103),(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1203 u20 20),(R Z2193 u59 59),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z446 65),Z4118,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1426,(R u63 Z2392 63),Z3572⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),(R (R Z2724 u55 55) u61 61),Z3793⟩,⟨Z962,(R u98 Z1949 98),Z2932,(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z275,Z4042,Z275,Z275⟩,Z1242,Z2226,Z3321⟩,⟨⟨Z525,Z4154,Z525,Z525⟩,(R (R Z1471 u31 31) u61 61),Z2513,Z3604⟩,⟨(R Z723 u80 80),Z1769,Z2755,Z3830⟩,⟨Z1027,Z2025,Z2969,Z3941⟩⟩,⟨⟨⟨Z319,Z4062,Z319,Z319⟩,(R u18 Z1293 18),(R Z2270 u112 112),Z3445⟩,⟨(R Z560 u79 79),Z1506,(R (R Z2620 u55 55) u59 59),Z3670⟩,⟨(R u16 Z788 16),(R u98 Z1828 98),(R (R Z2802 u86 86) u114 114),Z3866⟩,⟨(R u18 Z1077 18),(R Z2089 u45 45),Z3085,(R Z3961 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
