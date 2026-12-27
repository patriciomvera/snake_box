import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1531963) (lf 63779392733266) (lf 141838208024582)) (node (lf 3422773267) (lf 129206509478091) (lf 3162371) (lf 3422773267)) (node (lf 2147696654) (lf 14832836821) (lf 128655075131446) (lf 2147696654)) (node (lf 32439284424723) (lf 9445746397715736690848) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 7305658333200028598407) (lf 4094124085) (lf 139104933028083) (lf 7305658333200028598407)) (node (lf 1237015) (lf 14027432077) (lf 3244331) (lf 1237015)) (node (lf 12081004712) (lf 6510288921) (lf 1835104) (lf 12081004712)) (node (lf 1089973376486105234) (lf 128108608643239) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 10403045515) (lf 4094107681) (lf 66528238829624) (lf 10403045515)) (node (lf 3246879176145877778440) (lf 999913480378728590) (lf 3318163) (lf 3246879176145877778440)) (node (lf 11342766217) (lf 53332555767837) (lf 136355683172466) (lf 11342766217)) (node (lf 31339772796967) (lf 136355080093864) (lf 31339772796967) (lf 31339772796967))) (node (node (lf 1171591) (lf 5436416071) (lf 141304224719085) (lf 1171591)) (node (lf 102814874558611) (lf 7718215763) (lf 126454038577176) (lf 102814874558611)) (node (lf 1053944578930204810) (lf 15034212558) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 3825655861) (lf 7315742797) (lf 3825655861) (lf 3825655861)))) (node (node (node (lf 9799024774) (lf 32989308600346) (lf 133605898215603) (lf 9799024774)) (node (lf 14161191059) (lf 1679437) (lf 3293443) (lf 14161191059)) (node (lf 270365) (lf 16443416725) (lf 1523770) (lf 270365)) (node (lf 102816619602099) (lf 194621209362531) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 13490266249) (lf 8389107741) (lf 139104664576181) (lf 13490266249)) (node (lf 3691175955) (lf 44535523139599) (lf 3309875) (lf 3691175955)) (node (lf 12282306727) (lf 66526963769417) (lf 2031736) (lf 12282306727)) (node (lf 7852204085) (lf 127558852821158) (lf 7852204085) (lf 7852204085))) (node (node (lf 13624369291) (lf 1679561) (lf 136905641238713) (lf 13624369291)) (node (lf 6789122479188201341064) (lf 53331750412365) (lf 3277173) (lf 6789122479188201341064)) (node (lf 1400875) (lf 68725718556701) (lf 1400875) (lf 1400875)) (node (lf 30790016876566) (lf 59380809351242) (lf 30790016876566) (lf 30790016876566))) (node (node (lf 14026924173) (lf 14564270279) (lf 139104664527037) (lf 14026924173)) (node (lf 102265051635850) (lf 14228807826) (lf 102265050841116) (lf 102265051635850)) (node (lf 12684992653) (lf 53332488618016) (lf 12684992653) (lf 12684992653)) (node (lf 3825639449) (lf 139104127639725) (lf 3825639449) (lf 3825639449)))) (node (node (node (lf 4765048839) (lf 103916399583387) (lf 1099011914909499570) (lf 4765048839)) (node (lf 12013756563) (lf 6241787981) (lf 3178789) (lf 12013756563)) (node (lf 10805813401) (lf 5906251798) (lf 136351925076026) (lf 10805813401)) (node (lf 133603213615283) (lf 16242229475) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 2885804043) (lf 103916399599773) (lf 139104664330421) (lf 2885804043)) (node (lf 450583) (lf 43985767284750) (lf 3227973) (lf 450583)) (node (lf 127005875314855) (lf 136904298930377) (lf 136354475212896) (lf 127005875314855)) (node (lf 16443154611) (lf 1908841) (lf 16443154611) (lf 16443154611))) (node (node (lf 11611119757) (lf 1630279) (lf 1153058410180837560) (lf 11611119757)) (node (lf 7969822190145161576584) (lf 6510223433) (lf 3187075) (lf 7969822190145161576584)) (node (lf 11611234443) (lf 139103322218709) (lf 11611234443) (lf 11611234443)) (node (lf 101717107859607) (lf 130307900137643) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 936836692953890952) (lf 15638077641) (lf 1153060609204125884) (lf 936836692953890952)) (node (lf 6936696433977169445004) (lf 6241820755) (lf 128653330300956) (lf 6936696433977169445004)) (node (lf 11476983951) (lf 123710025212065) (lf 11476983951) (lf 11476983951)) (node (lf 136901614297269) (lf 130307833036972) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 13355835527) (lf 103366643826842) (lf 68727597867093) (lf 13355835527)) (node (lf 117108257235091) (lf 14832738507) (lf 3309861) (lf 117108257235091)) (node (lf 2392116) (lf 6510288981) (lf 126457662455886) (lf 2392116)) (node (lf 133602945163411) (lf 57181517660198) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 9597722763) (lf 139100905906333) (lf 1135043461982617780) (lf 9597722763)) (node (lf 100065759912082) (lf 122609439694991) (lf 3244363) (lf 100065759912082)) (node (lf 15503515783) (lf 1008925627771322520) (lf 136354877866086) (lf 15503515783)) (node (lf 16443220149) (lf 136904835915977) (lf 16443220149) (lf 16443220149))) (node (node (lf 5301723147) (lf 127007486173319) (lf 68727262249052) (lf 5301723147)) (node (lf 1946378251) (lf 15101206735) (lf 102264782405656) (lf 1946378251)) (node (lf 12550758539) (lf 139103322218653) (lf 12550758539) (lf 12550758539)) (node (lf 101167352135830) (lf 129758144315562) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 114359947853960) (lf 1663051) (lf 17249050873) (lf 114359947853960)) (node (lf 8117414155484147122316) (lf 14564368595) (lf 113261912113206) (lf 8117414155484147122316)) (node (lf 11409866894) (lf 9445746397716005191888) (lf 11409866894) (lf 11409866894)) (node (lf 136901614280857) (lf 860241) (lf 136901614280857) (lf 136901614280857))))) (node (node (node (node (lf 1138823) (lf 33539064487963) (lf 63779392733234) (lf 1138823)) (node (lf 5570256915) (lf 129206509461643) (lf 3187075) (lf 5570256915)) (node (lf 2147663886) (lf 16443449557) (lf 136351656640566) (lf 2147663886)) (node (lf 63225878470707) (lf 9445746396616225063072) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 10268778631) (lf 4094124061) (lf 136905641320661) (lf 10268778631)) (node (lf 1677910035) (lf 15906611405) (lf 3309867) (lf 1677910035)) (node (lf 1368103) (lf 8120901705) (lf 1884262) (lf 1368103)) (node (lf 1482805) (lf 128108608413863) (lf 1482805) (lf 1482805))) (node (node (lf 11476787339) (lf 466977) (lf 66527433523256) (lf 11476787339)) (node (lf 119307280507029) (lf 999913480378695822) (lf 3309923) (lf 119307280507029)) (node (lf 15637749927) (lf 68725987057741) (lf 138555109113976) (lf 15637749927)) (node (lf 31339772796951) (lf 128108541313192) (lf 31339772796951) (lf 31339772796951))) (node (node (lf 1695887) (lf 5973286983) (lf 141304224719037) (lf 1695887)) (node (lf 102814874558603) (lf 7718199315) (lf 136349643374616) (lf 102814874558603)) (node (lf 12684992683) (lf 1843297) (lf 12684992683) (lf 12684992683)) (node (lf 31339772813337) (lf 68726792478797) (lf 31339772813337) (lf 31339772813337)))) (node (node (node (lf 1006706695) (lf 32438948806682) (lf 134156727894226) (lf 1006706695)) (node (lf 10403111059) (lf 5436448843) (lf 3326211) (lf 10403111059)) (node (lf 270361) (lf 9003002018649834406036) (lf 123157785346106) (lf 270361)) (node (lf 100617462112403) (lf 194621209395299) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 110512261243017) (lf 11658900734477227950108) (lf 139104933028053) (lf 110512261243017)) (node (lf 188435) (lf 43435743043599) (lf 3277117) (lf 188435)) (node (lf 11342766215) (lf 136904298930389) (lf 2064508) (lf 11342766215)) (node (lf 4094074901) (lf 1044962122311188646) (lf 4094074901) (lf 4094074901))) (node (node (lf 13624500363) (lf 1745097) (lf 136905641107641) (lf 13624500363)) (node (lf 7969714099905612644488) (lf 5436465229) (lf 3309941) (lf 7969714099905612644488)) (node (lf 163831125205002) (lf 68725718491165) (lf 163831125205002) (lf 163831125205002)) (node (lf 30239925518358) (lf 59380809351210) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 14026924169) (lf 15638012103) (lf 139104664395965) (lf 14026924169)) (node (lf 102264984453258) (lf 16242073746) (lf 1277980) (lf 102264984453258)) (node (lf 15906349229) (lf 53332220182560) (lf 15906349229) (lf 15906349229)) (node (lf 8120639541) (lf 130307900154029) (lf 8120639541) (lf 8120639541)))) (node (node (node (lf 9597689991) (lf 102816351084699) (lf 133605831098546) (lf 9597689991)) (node (lf 14161240211) (lf 7315529805) (lf 3195173) (lf 14161240211)) (node (lf 123705863938201) (lf 5906153494) (lf 138550948364346) (lf 123705863938201)) (node (lf 133602810945683) (lf 16242262243) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 5033287691) (lf 139100906021037) (lf 1135043461982863540) (lf 5033287691)) (node (lf 100615582834835) (lf 43435675926542) (lf 3260741) (lf 100615582834835)) (node (lf 127004935774343) (lf 123709622395033) (lf 138553498501216) (lf 127004935774343)) (node (lf 12685090997) (lf 8121032807) (lf 12685090997) (lf 12685090997))) (node (node (lf 13758603405) (lf 5302198343) (lf 1121530463204868280) (lf 13758603405)) (node (lf 7969822190145161560200) (lf 123709085573325) (lf 3219847) (lf 7969822190145161560200)) (node (lf 15772000427) (lf 123709890928797) (lf 15772000427) (lf 15772000427)) (node (lf 100617327796375) (lf 129758144512202) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 114358739894408) (lf 14027399305) (lf 1153060608667254972) (lf 114358739894408)) (node (lf 8117288054694580748428) (lf 6241853525) (lf 136349911810076) (lf 8117288054694580748428)) (node (lf 1392806) (lf 123710025179345) (lf 1392806) (lf 1392806)) (node (lf 101717107875993) (lf 138554371571884) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 11208417415) (lf 103366643761306) (lf 68727597867061) (lf 11208417415)) (node (lf 99516339658901) (lf 15906480331) (lf 3326245) (lf 99516339658901)) (node (lf 1417385) (lf 8120901717) (lf 128656685744206) (lf 1417385)) (node (lf 133603213598867) (lf 57181517430822) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 10403029131) (lf 1135011022429913260) (lf 2039929) (lf 10403029131)) (node (lf 100065759912070) (lf 122609439662223) (lf 3342667) (lf 100065759912070)) (node (lf 127005875298439) (lf 1117012018828214424) (lf 138553901154406) (lf 127005875298439)) (node (lf 16443154581) (lf 136904835915945) (lf 16443154581) (lf 16443154581))) (node (node (lf 5301723143) (lf 113263121064070) (lf 68727262249020) (lf 5301723143)) (node (lf 3959660571) (lf 15101206733) (lf 113259898847256) (lf 3959660571)) (node (lf 15772115115) (lf 139103053717661) (lf 15772115115) (lf 15772115115)) (node (lf 101167352037526) (lf 129207784521898) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 1204243) (lf 58829174317131) (lf 17249050849) (lf 1204243)) (node (lf 8117414157133615890572) (lf 14832804051) (lf 1490998) (lf 8117414157133615890572)) (node (lf 1466419) (lf 8302034753247350751392) (lf 1466419) (lf 1466419)) (node (lf 136901614182553) (lf 7248609360) (lf 136901614182553) (lf 136901614182553))))) (node (node (node (node (lf 1204359) (lf 32989308665898) (lf 134706483716275) (lf 1204359)) (node (lf 10403094675) (lf 113263389532298) (lf 3227907) (lf 10403094675)) (node (lf 1745010702) (lf 16443482325) (lf 138550679928886) (lf 1745010702)) (node (lf 11289920813158069854226) (lf 1859683) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 11342651529) (lf 8389107771) (lf 136905641320629) (lf 11342651529)) (node (lf 3691192343) (lf 15906480269) (lf 3162419) (lf 3691192343)) (node (lf 56628540137479) (lf 8120901657) (lf 1917034) (lf 56628540137479)) (node (lf 3825639475) (lf 127008828350631) (lf 3825639475) (lf 3825639475))) (node (node (lf 13624270987) (lf 4026990624) (lf 141303956283577) (lf 13624270987)) (node (lf 119307280490633) (lf 999912930287337614) (lf 3342691) (lf 119307280490633)) (node (lf 15637881001) (lf 53332555702301) (lf 15637881001) (lf 15637881001)) (node (lf 30790016974886) (lf 136355079848104) (lf 30790016974886) (lf 30790016974886))) (node (node (lf 13892706443) (lf 7047159881) (lf 141304224653501) (lf 13892706443)) (node (lf 85772310036618) (lf 1522279351851835410) (lf 138548666662936) (lf 85772310036618)) (node (lf 11611234445) (lf 53332555800657) (lf 11611234445) (lf 11611234445)) (node (lf 3825655833) (lf 8389501005) (lf 3825655833) (lf 3825655833)))) (node (node (node (lf 1543626759) (lf 103916399648939) (lf 134156727894194) (lf 1543626759)) (node (lf 12013723795) (lf 6241755211) (lf 3350935) (lf 12013723795)) (node (lf 6509830169) (lf 5973368903) (lf 126456320278586) (lf 6509830169)) (node (lf 133602945179827) (lf 133606435250403) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 900812294652502150) (lf 103916399665309) (lf 139104933028021) (lf 900812294652502150)) (node (lf 3691175943) (lf 43985767317574) (lf 3350935) (lf 3691175943)) (node (lf 15503532199) (lf 123709622493337) (lf 126458870415456) (lf 15503532199)) (node (lf 12416622771) (lf 127558852591782) (lf 12416622771) (lf 12416622771))) (node (node (lf 10537246859) (lf 1745101) (lf 1153058410180968664) (lf 10537246859)) (node (lf 7969822190145161576596) (lf 6510223439) (lf 3342709) (lf 7969822190145161576596)) (node (lf 163834346430474) (lf 12839366271999003951132) (lf 163834346430474) (lf 163834346430474)) (node (lf 101717107957927) (lf 59380809154602) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 14026907785) (lf 13490512009) (lf 1153060609204256988) (lf 14026907785)) (node (lf 121506572181645) (lf 1744981) (lf 123155772080156) (lf 121506572181645)) (node (lf 15906218125) (lf 123710025212121) (lf 15906218125) (lf 15906218125)) (node (lf 8120639513) (lf 139104127393965) (lf 8120639513) (lf 8120639513)))) (node (node (node (lf 10134610055) (lf 846779546229620890) (lf 2007157) (lf 10134610055)) (node (lf 14161436819) (lf 7315628109) (lf 3227941) (lf 14161436819)) (node (lf 15100813469) (lf 5503500310) (lf 1687630) (lf 15100813469)) (node (lf 102816619585683) (lf 1892455) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 2885902347) (lf 139100906021021) (lf 1117027414004367540) (lf 2885902347)) (node (lf 100615582834823) (lf 114912858300559) (lf 3293509) (lf 100615582834823)) (node (lf 12282290311) (lf 136904298930329) (lf 128658296356966) (lf 12282290311)) (node (lf 12416622741) (lf 7047274569) (lf 12416622741) (lf 12416622741))) (node (node (lf 918828892453707914) (lf 6912860231) (lf 1153058409375531192) (lf 918828892453707914)) (node (lf 1269787) (lf 14027448525) (lf 85772107743256) (lf 1269787)) (node (lf 102815948431499) (lf 139103322218701) (lf 102815948431499) (lf 102815948431499)) (node (lf 828762948696850582) (lf 129758144512170) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 114359947870348) (lf 15638143177) (lf 2105567) (lf 114359947870348)) (node (lf 8117414157133615939732) (lf 7852466261) (lf 138548935098396) (lf 8117414157133615939732)) (node (lf 1392782) (lf 123710025113761) (lf 1392782) (lf 1392782)) (node (lf 136901614297257) (lf 893033) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 13355901063) (lf 102816283967642) (lf 13724918087124272185396) (lf 13355901063)) (node (lf 117108525703317) (lf 14832771277) (lf 3211559) (lf 117108525703317)) (node (lf 1482921) (lf 6510288969) (lf 136353267253326) (lf 1482921)) (node (lf 837769598330101906) (lf 56631426072614) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 11476770955) (lf 1135011022027194524) (lf 66528238960728) (lf 11476770955)) (node (lf 100065692762246) (lf 999913480378728646) (lf 3342675) (lf 100065692762246)) (node (lf 1035927981128999046) (lf 1810525) (lf 136355146301546) (lf 1035927981128999046)) (node (lf 9002857885867424759956) (lf 128108608430249) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 1216014781350232070) (lf 126457260597382) (lf 68727262117948) (lf 1216014781350232070)) (node (lf 3959644179) (lf 15101206729) (lf 1245208) (lf 3959644179)) (node (lf 15771984011) (lf 139103053652125) (lf 15771984011) (lf 15771984011)) (node (lf 100617260679318) (lf 1941613) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 1812111379) (lf 58829174300683) (lf 17249018081) (lf 1812111379)) (node (lf 1812127759) (lf 16443416787) (lf 123157516910646) (lf 1812127759)) (node (lf 32439284441139) (lf 9445746397716005191840) (lf 32439284441139) (lf 32439284441139)) (node (lf 833265998702641304) (lf 1990771) (lf 833265998702641304) (lf 833265998702641304))))) (node (node (node (node (lf 1204363) (lf 32989308665882) (lf 134706483585203) (lf 1204363)) (node (lf 12013707411) (lf 128656552321162) (lf 3285391) (lf 12013707411)) (node (lf 1318945) (lf 14832803989) (lf 113262180548666) (lf 1318945)) (node (lf 11289920815357093109778) (lf 63229100089443) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 13490135177) (lf 8389107765) (lf 139104664576213) (lf 13490135177)) (node (lf 204823) (lf 1695823) (lf 3277107) (lf 204823)) (node (lf 161631833481222) (lf 66526963769429) (lf 1982578) (lf 161631833481222)) (node (lf 4094074931) (lf 127558852821190) (lf 4094074931) (lf 4094074931))) (node (node (lf 11476885643) (lf 178126521466952) (lf 136905641238745) (lf 11476885643)) (node (lf 119309428007049) (lf 1712209) (lf 3285391) (lf 119309428007049)) (node (lf 1044936279962468488) (lf 68725987057693) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 30790016974870) (lf 1925227) (lf 30790016974870) (lf 30790016974870))) (node (node (lf 13892706439) (lf 14027399367) (lf 139104664527069) (lf 13892706439)) (node (lf 102265051635858) (lf 133604958691475) (lf 100066027552796) (lf 102265051635858)) (node (lf 15906218155) (lf 53332488683552) (lf 15906218155) (lf 15906218155)) (node (lf 8120639543) (lf 139104127639757) (lf 8120639543) (lf 8120639543)))) (node (node (node (lf 4764852231) (lf 103916399648923) (lf 134156727763122) (lf 4764852231)) (node (lf 14161207443) (lf 7315497035) (lf 3244303) (lf 14161207443)) (node (lf 794657) (lf 5906251846) (lf 128655343566906) (lf 794657)) (node (lf 102816485367955) (lf 15705358563) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 1812062219) (lf 139100906021045) (lf 136905641074869) (lf 1812062219)) (node (lf 188423) (lf 43985767317518) (lf 3178821) (lf 188423)) (node (lf 100616656707719) (lf 136903762026649) (lf 128657893703776) (lf 100616656707719)) (node (lf 12685058227) (lf 127008761233574) (lf 12685058227) (lf 12685058227))) (node (node (lf 11610988683) (lf 14228750536) (lf 1153058410180968632) (lf 11610988683)) (node (lf 7969822186296669536392) (lf 6510223437) (lf 3252619) (lf 7969822186296669536392)) (node (lf 12550774955) (lf 12839492372788570325020) (lf 12550774955) (lf 12550774955)) (node (lf 101717107957911) (lf 58830449360938) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 87970460827784) (lf 14564335817) (lf 1153060609204256956) (lf 87970460827784)) (node (lf 121508719730829) (lf 5973385299) (lf 126454307012636) (lf 121508719730829)) (node (lf 1062952877763674252) (lf 123710025212113) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 101717107974297) (lf 138554371817676) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 11208351879) (lf 103366643826858) (lf 68727597867123) (lf 11208351879)) (node (lf 86321931657363) (lf 14027432139) (lf 3260709) (lf 86321931657363)) (node (lf 15100813465) (lf 1777753) (lf 123159127523406) (lf 15100813465)) (node (lf 133603213631667) (lf 57181517660230) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 5033385995) (lf 139100905971869) (lf 1135041812513849524) (lf 5033385995)) (node (lf 83573018345606) (lf 113813078204559) (lf 3342661) (lf 83573018345606)) (node (lf 15503646887) (lf 136903761928345) (lf 133056342933606) (lf 15503646887)) (node (lf 16443187381) (lf 8121032777) (lf 16443187381) (lf 16443187381))) (node (node (lf 1171471) (lf 127007486189767) (lf 2072701) (lf 1171471)) (node (lf 1946378259) (lf 123709085573321) (lf 100065759117336) (lf 1946378259)) (node (lf 129205167038635) (lf 123709890863261) (lf 129205167038635) (lf 129205167038635)) (node (lf 101167352135846) (lf 1062978719843958954) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 114359947870344) (lf 8560262142083443769480) (lf 2097374) (lf 114359947870344)) (node (lf 8117414157133615939724) (lf 7852499029) (lf 102266795671606) (lf 8117414157133615939724)) (node (lf 1360014) (lf 123709890961617) (lf 1360014) (lf 1360014)) (node (lf 136901614297241) (lf 893009) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 13356032135) (lf 1548349) (lf 13724936101522781667380) (lf 13356032135)) (node (lf 954862087250813074) (lf 15906513101) (lf 3162411) (lf 954862087250813074)) (node (lf 1482925) (lf 8120967257) (lf 138552290541646) (lf 1482925)) (node (lf 1089971177462849682) (lf 128108608643271) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 13624254603) (lf 499769) (lf 66528238960696) (lf 13624254603)) (node (lf 3246879176145877778452) (lf 936862535504150670) (lf 3244381) (lf 3246879176145877778452)) (node (lf 12416524455) (lf 68725987057749) (lf 138554169589866) (lf 12416524455)) (node (lf 1499191) (lf 136904835670185) (lf 1499191) (lf 1499191))) (node (node (lf 1171595) (lf 126457663250566) (lf 68726725247036) (lf 1171595)) (node (lf 3959644171) (lf 1728595) (lf 123155503644696) (lf 3959644171)) (node (lf 129205167022219) (lf 15101321423) (lf 129205167022219) (lf 129205167022219)) (node (lf 1515577) (lf 8389501035) (lf 1515577) (lf 1515577))) (node (node (lf 3422740499) (lf 1486246156249423882) (lf 141304157634784) (lf 3422740499)) (node (lf 2147696662) (lf 14295916693) (lf 126456051843126) (lf 2147696662)) (node (lf 63225610018867) (lf 9445746397716005126304) (lf 63225610018867) (lf 63225610018867)) (node (lf 1116994424494424216) (lf 64329148424243) (lf 1116994424494424216) (lf 1116994424494424216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb022a2c2cd0559 0x8622a3c2c504ce 0xe341d3454981aa 0x1536087836a8a97) (w 0x7622a7c3b30879 0xf122a8c1dd027e 0x6640ec45538286 0x56c0bc45558166)) (q (w 0x2d409a81da8aaf 0x156e0cb82168ab3 0x1576122822309d5 0x7622afc0b303b1) (w 0x48c0ee45618142 0xe40b74563873a 0xeb201cc1210086 0x66c00445658272))) (q (q (w 0x124426884a48acf 0x10e20c2c119030a 0x87c2a444a5836e 0x43405281028a93) (w 0x4360d6819c814b 0x15a60b1816708dd 0x91c25f84cf0961 0x4dc1d4434d869a)) (q (w 0x15b611a82188ad7 0x15be07080e30011 0x123425b45718a12 0x93a2b9c49b048e) (w 0xe041aa835105ae 0xdfa16bc47b06fa 0xcb4127835505a6 0x11ec1af82d70666)))) (q (q (q (w 0xd541a8824e85af 0x15de09b81728aeb 0x39e074800701cd 0x5d2074c08b0179) (w 0x4dc0ee457982a2 0x15f60a181208af7 0x15fe27e81e70a61 0x125c0c38487094d)) (q (w 0x129e2578246890f 0x123608c848d0935 0x114224dc04102f1 0x10942be45818842) (w 0x85a2bec45108aa 0x5ca2c1c219008e 0x56c1ec458582b6 0x16261c683d48b0f))) (q (q (w 0x5da2c5c35f08ed 0x1084226458d826e 0x164609b83ac8b1f 0x13d22c9c13702f1) (w 0x5d22cac2250446 0x1666032859782b2 0xa040a983eb07ad 0x58c0b583d887af)) (q (w 0x167614f83f28b37 0xf601e804300dd 0x8622cfc3df08bd 0x5d22d0c1ad0366) (w 0x134424045a3829e 0x46400084910b4b 0x16a6091839c8b4f 0x22d5c1e70a79))))) (q (q (q (q (w 0x972240c4830902 0x105422d448384ce 0xb1424182c08b5b 0x7940f384e28907) (w 0x16be1ef845889c7 0x11722d8c3df0791 0x79c28e45b3882e 0x11c02483da8b6b)) (q (w 0x10c02283da8b6f 0x16ee1d984428b73 0x5d22dec14902f1 0x87c23845bf82b6) (w 0xc0c21a45c1882a 0x17160b181748b87 0x11ca2e3c183040d 0x105c28f45c9860a))) (q (q (w 0x1736180824e8b97 0x7fa2e7c331049d 0x6dc21b45d18236 0x11022e9c44d08aa) (w 0x5141e145d5864a 0x12ba2ebc44d08a2 0x12be12380010b4a 0x16960be81810b4d)) (q (w 0x11ac2ecc1b90871 0x176e0cb81dc88d7 0xcec1c0829d06f9 0x87214ec249049a) (w 0x15cc08c45dd832e 0xdfc137837c8ae7 0xa6014824e8bbf 0x102a2f0c26904b5)))) (q (q (q (w 0x51422845e3860a 0x121c08c45e5889a 0x179e05380fe890f 0x7622f4c1970825) (w 0x105c22045eb8316 0x9c413383ac8bdb 0x17c611482448bdf 0x17ce199832d049d)) (q (w 0x85a2e7c32b0b9d 0x3fa2fac1b10372 0x126408c45f781b6 0x17e60cb840c8933) (w 0xed61da82d107f5 0xdaa2fdc3b3072d 0xb341b445fd859a 0x12de25b82468bff))) (q (q (w 0x11da300c0b10625 0x11f423b460388f2 0x181e05880fe8c0b 0x772304c08f03b1) (w 0x1152305c3af003a 0xeec1d4860d827e 0x184609883a88c1f 0x184e212818d0819)) (q (w 0x96a258c4b1048d 0xe9c30ac3a9003e 0x186612c83ae8c2f 0x154e1d38553075d) (w 0x11b230dc1b90431 0xf0a30ec4790842 0x105422e461f8286 0x10940c6840e8c43)))))) (q (q (q (q (q (w 0x12d625a82468c47 0x102c20981b10871 0x189e1d883968c4b 0xa12314c0b1038d) (w 0x18ae1ea83d30096 0x109c316c35108d9 0xdfc18083808c5f 0x151612a85448c63)) (q (w 0x18ce0ec801b03ad 0x2235c30508d5 0x122c00044898912 0x624280008917) (w 0x462242c4910231 0x125408c44918926 0x46624b81188927 0x127a123c4b3048d))) (q (q (w 0x134c248449589a2 0x626780008923 0x12c2249c4cf0925 0x131c08c4497899e) (w 0x91e26382468233 0x12d2244c4c10911 0x12b4245449f8982 0xc8c18d849e8917)) (q (w 0x12c604a82e8895b 0x12ce22d823f087d 0x103225ac2230489 0x58c11e44b18962) (w 0x12a624484a88983 0x178a263c4ad0931 0xbf420944cf85f6 0x11414344d1881a)))) (q (q (q (w 0xfc215ec2c3057a 0x18b4269c47102d6 0x18b612885528bc7 0xd5c16d811506fd) (w 0x18de02980748c6b 0x75a31cc48b0979 0xbdc2b9463b8742 0x18fe0b383f28c7b)) (q (w 0x5c004464187b6 0x15860bd85608c87 0x15ca322c4150801 0xf7c1fd464787ca) (w 0x134e269846c8c93 0x27a325c1b90869 0x193607d80f7010a 0x192e236864b08e5))) (q (q (w 0xd6e1ad835d049d 0xf4a327c38d0c49 0x6a420f4651871a 0x76a329c43d0886) (w 0xa3415646558262 0x34245428d8522 0x195e15882ad0066 0xd3e24b84bf069d)) (q (w 0xac4156803304fd 0xebc13583a8892f 0x194414c862a897f 0x6bc0cf4659871a) (w 0x197610e821b0cb7 0x197e21481910819 0x10fa330c0e30435 0x1064323466387ea))))) (q (q (q (q (w 0x106622f845d0836 0xb2e16583e507f5 0x912332c19703ad 0x13322e0c4410b82) (w 0xa8c31f4667891a 0x53231fc3d307b6 0x682249c4930942 0x12860ee81db035a)) (q (w 0x19a617180ab0629 0x93a335c3b9074d 0x174a336c337065e 0x894122466f860a) (w 0x10b411784708ce3 0x2440cf467388f2 0x174a33ac2170436 0x12ea33bc24b04e2))) (q (q (w 0x125c02c805b0916 0x19e612a86690562 0x19ee24284950295 0x19f612a83870c4d) (w 0x115233fc1f108a1 0x47421b468183ea 0xfb423946838786 0x19fe212867e87db)) (q (w 0x1142342c16b08e1 0x65c10c468783ee 0x10940c8840e8d13 0x1a36113848c8d17) (w 0x175a258c4b10815 0x862347c24b0856 0x6c430d4691811a 0x93c1f3864a8d27)))) (q (q (q (w 0x1a5e05881028d2b 0x61234cc3f90885 0xa642e64185834a 0xb3c16885728b9b) (w 0x199e333841c8d37 0x87234ec4230815 0x127c265469f8336 0xeec0fd84548997)) (q (w 0x19ae12b866a8d43 0xfc2351c29f049d 0x1a641b546a5849a 0x1a9e2b382188d33) (w 0x1a5623d85750d29 0x162a15ec2690579 0x10b4238458b88f6 0x1aae1f3846c8d53))) (q (q (w 0xfca356c38d0aa5 0x11862308439023e 0x1abe00d808f0011 0x56c0bb8139071d) (w 0x1ace0f685028d63 0xf6a35ac15b0439 0x5240ba46b7871a 0x1aee1db86468d73)) (q (w 0x1af60f582270489 0x89c12281a908b9 0xd5c1a9824e8d7f 0x8840f482448d83) (w 0x86c0d7821c83d3 0xc0c17c840a8d87 0x1b1e03081768d8b 0x1b12364c15b0435))))))) (q (q (q (q (q (q (w 0xbe417446cb871a 0x1b3e0d784708d9b 0xa1a368c12d0751 0x6c0bb46d3852e) (w 0xf5414d82848dab 0x132c32946d787b6 0x194e16c837e8997 0x3ea36cc19b0431)) (q (w 0x4f236dc0f7010a 0xe3432046dd8286 0x109420646418ca2 0x4b40b946df8322) (w 0x86c04882168dc3 0x19be337844c8dc7 0x1a0e2e986830bad 0x8f2372c1b1033d))) (q (q (w 0x48c0bb46e7835e 0x1bae04680088dd3 0x104c20581b10339 0x1b4e36982c28ddb) (w 0x5d232ec1590cb9 0x4d40bb46ef82ba 0x1bce09b81da8de3 0x71237ac3c3089d)) (q (w 0x641d746f78306 0x105c21f46f9802e 0x1bf600e83ae8df7 0x100a37fc08f081d) (w 0x10842584701870e 0xf5414d83da8e07 0x1c1605883108537 0x5da383c6c50961)))) (q (q (q (w 0x1c2e37c87098272 0x12400486f902e9 0xf540b583db0436 0x6b409081570bae) (w 0x254228810d0bca 0x1c1e2058707081a 0x1c1e383824b0961 0x128a157c2cd055d)) (q (w 0x10432144a38912 0x1b8c321c17502e6 0x1c3e0a7870d8436 0x1c4609a80b503b9) (w 0x1292389c3b3087d 0x86238ac40d09a2 0x96a38bc21d02c6 0xe341d74719897e))) (q (q (w 0x1c760d982168e37 0x5ca38fc093081d 0x8cc33a4721827e 0x1c9617d82e88e47) (w 0xfc22e4c5c90869 0x1c9e238846f0546 0xf52342c68508d9 0x1cae0a9872987d2)) (q (w 0x1cb60a785c50435 0x10ca38ec1ad0e39 0x6b40ee44338b92 0x123426283888b93) (w 0x13ac1a3852a8e5f 0x1cce210846e8e63 0x15239ac25509f1 0xa8603780770542))))) (q (q (q (q (w 0xf6a39bc15b0dad 0x1cc4290473982b6 0x1c7e38f86d88e63 0x93a39dc12b0d8d) (w 0x1b5239ec2db05ba 0x1cfe37586d5802a 0x187a3a0c1db03ae 0x1d0e227845104ea)) (q (w 0xc0c125861f08a9 0xf4a3a2c743086e 0x5ca3a3c3d50096 0x10c0b0474982ce) (w 0x46c390874b82ee 0x10141c8474d827e 0x1d4601380ca8e9f 0xf123a9c23708e1))) (q (q (w 0x9a42a5475584ea 0xeec1d4426984ea 0x1d6609681768eaf 0x1d6e12d800505d1) (w 0xb023aec1db0339 0x1d7e1af82d900c6 0x13621cec3870739 0xf123b0c511064a)) (q (w 0x6c40eb476384e2 0x1d9e02181728ecb 0x76c0eb808d0341 0x1d9e3b38176811b) (w 0x151a3b4c14302ed 0x8623b5c249050e 0x4b4090476d831e 0x1dc60ad85f48edf)))) (q (q (q (w 0x1cca3b9c09b01a5 0x1405d473388f2 0x11ec31740b98172 0x18be0cd871e8177) (w 0x1972347c4790d1d 0x11ec2f1465d800e 0x4247805c8bc7 0x134421c840c80bb)) (q (w 0x1c7e09a84a0891f 0x18562a5838d0c29 0xe623bac7690241 0xe8c36e4777870e) (w 0xa5c14246dd803e 0x76c09b87428ef3 0xea425f83c48e87 0x14ec1d985428ef7))) (q (q (w 0x1dfe26784b08efb 0xfca093c49d024d 0x150224ec3d50536 0x14f229bc5370766) (w 0xeba29ac5350766 0xa0c24145418e32 0x22c07247198006 0x15615280548f03)) (q (w 0x4823c1c1970e29 0x46425547858312 0xbfc17e81bc8233 0x86c02480e485fb) (w 0x56c38644ab8dc6 0x36406b848a8f0f 0x188631084508f13 0x65c332801b03b1)))))) (q (q (q (q (q (w 0x4bc3c281d88f17 0x53c0b9478d8036 0x10ce219846e8f1f 0x1c9c21986a50869) (w 0x5c00a81da8d4b 0x9c413784548f23 0x87402085c48f27 0x22c10e4795842e)) (q (w 0x1e662dc85568f2f 0x5da093c491024d 0x75a248c1350f22 0x4c43c2479b826e) (w 0x10f23cec1d903b6 0x191e32386bb0646 0x4823cfc183038d 0x8623d0c71d0e42))) (q (q (w 0x186c2fc47a3845e 0x7cc09481da8c37 0x1e9e0a786e28f4b 0x13aa0c5c18b03ad) (w 0x1ea608080db81b6 0x148a3d5c421089d 0x29c26c47ad870e 0x2c405384d68f5f)) (q (w 0x1ece05881c88f63 0x17e2394c1570e51 0x9123dac783088a 0x1ee60f287b78216) (w 0x1eee0cc86ff03b1 0xfca37fc6eb0dfd 0x6a424c47bd854a 0x1f06003819c8f7f)))) (q (q (q (w 0x4823e1c10b09c1 0x103a3e2c1f903f6 0xc0c19d47c7832e 0x1f2e12a82b08f93) (w 0x1d22e8c11f0ba1 0x4ac0bb47cd82da 0xd0c19f84b68257 0x199e0d486668f9f)) (q (w 0x1cba3e8c3fd0119 0x1862397c4170836 0x3843b646198272 0xea43b4877a8edb) (w 0x16f62de83ca8fa7 0x1baa3cac1590f29 0x1d9c37981d70032 0xebc3bd81450ed2))) (q (q (w 0x116a2b5c56b026e 0x16e437746638cc6 0x165e02f85968fab 0x5d23ebc05f0af1) (w 0x1f6e0ae87d980ca 0x5da3eec6f90a81 0x37c24047df80ce 0x1f8619a845081bf)) (q (w 0xe343abc12d0ead 0x1f961ef83ca8fc7 0xe023f3c10f0489 0x1fae1af87e985b2) (w 0xe041be83530e79 0x1fbe31a85f30fdb 0x1fc620984d105d1 0x5da3f9c0570d71))))) (q (q (q (q (w 0x1cf41c047f580ae 0x120605684808fef 0xeba169c2d30be5 0x2f23fcc1770576) (w 0x1fee06880d3012e 0xe0a3fec05702e9 0xcd421587ff8e7a 0xdfc196873c9003)) (q (w 0x1084238480386fa 0x37606e80de900b 0x2a424040df890a 0xe041ab85ce8903) (w 0x2540ce480786fe 0x202e38a81d89013 0x612406c38d0a81 0x61610482050102))) (q (q (w 0x1bcc0eb87670e7d 0x6cc237473f826e 0x1d9c3a0480f836e 0x18460a286108e83) (w 0xe6a408c027019d 0xcdc22a48138246 0xf3a40ac1f70772 0x6cc0eb4817870e)) (q (w 0x4a40464819835e 0x20762e7837c9037 0x912401c1171005 0x79c273481f83ce) (w 0x61e25481869043 0x12a611682310241 0x872330c1590cc1 0x86a260c2190982)))) (q (q (q (w 0x20960b5882382ce 0x1ba2413c1370a81 0x2040c346e980ae 0x1c260338708830f) (w 0xf6208cc1190455 0x9c039422b87d6 0xf660f0848480e7 0x56c10d86e70439)) (q (w 0x1c1a373c72d07d7 0x5e2203c4070812 0xeec1d6440980ce 0xce613a83389053) (w 0xc06228844f0602 0x135e27186b309ad 0x1142359c12902ed 0x20ae23a842d03f2))) (q (q (w 0x20b60f981ef0241 0x8cc411482f83b2 0x86409081970866 0x208e08d823308ea) (w 0x33a418c04101c9 0xd0425b40cf8056 0x1e144174341868a 0x20be098808c868b)) (q (w 0x20ce09181df03b5 0x86a41ac0b109f5 0x14407b415582aa 0x20940ab83d4906f) (w 0x5561188154904b 0x48241cc68d0f9d 0x14075483b8362 0x8e441b483d8006)))))))) (q (q (q (q (q (q (q (w 0x20fe04e80f2906f 0x8e423a835d07d9 0xfb60a081da86bb 0x1e761a281f30f39) (w 0x21061f482390e65 0x2232ac1f30ca9 0x2cc3f8484381c2 0x6c4237484583b2)) (q (w 0x1142219c4750866 0x146a237c1f9084a 0x2084279484787be 0x13e62da84f89043) (w 0x16d611c82370241 0xcbe197809d0199 0x212611d816901e5 0x102c20680950219))) (q (q (w 0x102c404840c821b 0x7cc1f680d09013 0x1ab612486ac87db 0x32a425c2e1095d) (w 0x6e4206484d8036 0x2cc004484f835e 0x1c9a319c1d90c66 0x214623a811f0852)) (q (w 0x214e10c858301c9 0x3c407b8307013d 0x3c617b84ca813f 0x20ba183c0150bb5) (w 0x6c40d044cb823a 0xb3c16880f0905f 0xecc1b583670a9e 0x17ae05985ea81e3)))) (q (q (q (w 0x13aa046c7450119 0x9cc01645f78bee 0x152016c06f00ea 0x5b43de405582da) (w 0x9ce23c87aa80df 0x20123b6c22d0ed9 0x11e42c047ab88f2 0x1ef60df87b08b03)) (q (w 0x1f82071c0e302a9 0x62430d415588fa 0x1bfe00286fe8c37 0x178a3f0c11f1045) (w 0x11f440345e386a2 0x1fbe08887ee900b 0x19da2f1c4270bc5 0x59c090426f84de))) (q (q (w 0x201e1ef852e8cef 0xcee1c086310675 0x18c622185ed0ef9 0xc4c411c2550a45) (w 0xe0415e833a90ab 0x5ac24e429d853a 0xcee0948584857b 0x1dea24ec1950011)) (q (w 0x18c429b4585826e 0x19438c45378886 0x1c660a981748c63 0x5ca40dc11d1035) (w 0x17c377474b8e96 0x5d40b2802c8ddf 0x215e246834082cb 0x16ec2a781eb0c79))))) (q (q (q (q (w 0xb3c16885230c7b 0x216618f836b06ce 0xd9c16782d10c79 0x65410e42cf86d6) (w 0x43c42c463d82b6 0x5d242dc52910b3 0x2242ec0470082 0x7b42ea463d8c7a)) (q (w 0x182604a860890bf 0x104a367c1b10d9d 0xa12430c0910126 0xb8c42542b5856a) (w 0x218e09a87de9097 0x136a3c1c7830f15 0x8fc22d48658216 0x132e30884ca90cf))) (q (q (w 0xbee17d83050821 0x145a208c59f0a49 0x43c2974611821e 0x137e08584de90d3) (w 0x1352435c10909d5 0x894208486d8216 0x21c6087852090df 0x21b2310c1df0c41)) (q (w 0xb3428a486d8212 0xb7408b838090e7 0x43c08484ec8703 0x8263f9820889db) (w 0x48227ac10909e9 0x1a9a3f9c191029e 0x1fcc10c46a78cc2 0x4e436347f38436)))) (q (q (q (w 0x1a2402388428d8f 0x43c28548758ab6 0x146c42383ca90ef 0x53c0b7451b8a3e) (w 0x20a609688288a3f 0x1a9e33088430d4d 0x14ca421c2cd0561 0x4fc1d64807900e)) (q (w 0x21e60ac8008908f 0x21ee122821f0e19 0x137a298c10f0a61 0x11c2ad44df821e) (w 0x1c740ec487d8d12 0x76a38ec1210f0a 0x1c7638e81290e42 0x1e1625884250241))) (q (q (w 0xf6a43fc0170279 0x1cfa255c15b0956 0x1142440c24503be 0xe4a3b2c1f10eca) (w 0x1b1c0b9854102a6 0x221600e825a9107 0x147e11880510a3d 0x2da216c42d0e4d)) (q (w 0x12ba443c003000e 0x3fa178c2f10106 0x1f605180bf00fa 0x32a051c0ef00f1) (w 0xccc1c040ef80d6 0x89420c43818aea 0x3cc06280788833 0x17cc1c140c580a6)))))) (q (q (q (q (q (w 0xa5c15a4889822e 0x10240328008856b 0x6560ca87969117 0x1e5e3b381cd0f29) (w 0xeba369c6d30589 0x7bc0ec488d826e 0x1cdc33084aa911f 0x4ec30544ab86be)) (q (w 0x5a60b480788c17 0x48214cc2990509 0x11440d985e502c6 0xd6408a837c9123) (w 0x17de2fb85089127 0xa5e1e982970c55 0x1d02400c47b1001 0x225e0fa88958252))) (q (q (w 0xe9a44cc35f0a29 0xfea44dc61704ce 0x48244ec29707ba 0x2cc3ce489f82a6) (w 0x31c36083828f3b 0x31e0288079004e 0x1e642e2884f0edd 0x1adc36b84ab008a)) (q (w 0x12ae0ad835f071a 0x1dec3ee87690751 0x29c08580fe8edf 0x228637487b28f33) (w 0x42c12285490f31 0xdb435585ce8a93 0xf52355c47508a2 0x53c10b48a382b6)))) (q (q (q (w 0x35402b872c914b 0x8cc45248a78206 0x21843f848a58a56 0x8cc109870c9153) (w 0x22ac0a7821a9157 0x229622b88a50466 0x6be0dc81af081d 0x1262455c1df0489)) (q (w 0x22244c4890d7e 0x116a35fc68b0126 0x1ba40e448ad87be 0x22c610f8244915f) (w 0xba2459c0d501fd 0x22a410c48b58126 0x1e1a427c191109e 0x21fc0b948a982d6))) (q (q (w 0x19b42c0487f82ea 0x25604a819e916f 0x121a0cfc3811005 0x7140e481a700fe) (w 0x56c43d407f848a 0x102609c8408838b 0x103a216c11f0859 0x18be31781910e4a)) (q (w 0x40408180ad0f11 0x104c43082e88e4b 0x56c1c7487b8432 0x8b409048b9842e) (w 0xc6418e84b69177 0xd1e1a38368917b 0x169a45fc2550625 0x1f405f800b0356))))) (q (q (q (q (w 0x117a005c1030182 0x105c22c407d844a 0x3061c686d6817f 0x17a2005c00b0489) (w 0x199409b86af071e 0x13c20d5c15902b6 0x20d418944f18212 0x1424435855c8d5f)) (q (w 0x230608484f28abb 0xb92105c1830415 0x230e189831505de 0x1f422d82f70839) (w 0x88424248c5844a 0x120607e8481040e 0x3fc0e380dd07b1 0xf6a1ecc5a50902))) (q (q (w 0x1a42240c28302ba 0x4443a845a58116 0x1d4602b85be8d23 0x67a463c6e10721) (w 0xe4439b419f88f6 0x56c031805f0dc2 0x24441848c98b7e 0xad602282b49063)) (q (w 0x1a52465c1e709f5 0x1d9a466c32d0666 0x124424e48cf83a6 0x167414b41cf839e) (w 0x18d408a881c8923 0x14922cec47d0d82 0x18d629185270e02 0xb20e7c8cf039d)))) (q (q (q (w 0x1d12016c003009e 0x1c743b38797026e 0x73c0c4819702b2 0x1c760c6888e809f) (w 0x19923cbc47d0fed 0x168409047f78262 0xcd422a481d827e 0x1d2a467c1f708fa)) (q (w 0xa1a468c1210252 0x158410348d38492 0x73c0ed456181fe 0x1eec40e81dc839f) (w 0x17740b181970dfe 0x1eee3e380930d12 0x235600f801d0bb5 0x5dc183c017060d))) (q (q (w 0xe141cc48d7826a 0x145c1d9847b0f6a 0xe6628c885b0a3a 0x4843ca87bb0011) (w 0x65c1cc81f1088a 0x15ec09f812311ae 0x8721ccc19703a2 0x145e0cb81950c86)) (q (w 0x65c1cc81d90356 0x160c2d280088733 0x160c10f87b68b07 0x4840f984db032e) (w 0x160c0d9851702c6 0xe642ed866503be 0x4821ccc8d7032e 0x19940b1888703e6))))))) (q (q (q (q (q (q (w 0x87228bc87d1032 0x126e0cb85170936 0x4c41d2861b0241 0x10c02582c50906) (w 0x126c42e85dd02c6 0x58c40e404390fa 0x1e54090449b8bba 0x7740ec813f0366)) (q (w 0x10e0cb887d0086 0x4fc0db85c50241 0x76400487bb03ba 0x3bc1bd4517832e) (w 0xc0c28b8245020e 0x11ac042847f094a 0x77c10f849b08c6 0x1eec0db844503fe))) (q (q (w 0x76409f80430012 0x4843d3819703ba 0x10c00487bb036e 0x65c0ee81d9027e) (w 0x240d5819481df 0x5da021c04301de 0x10c0e8819580c6 0x10e46b839901de)) (q (w 0x7640ee849b0d11 0x10c23b40ef832e 0x6ae08f87228087 0x4a40e7c1cf03ad) (w 0x4bc0fa81ce83a3 0xe6600386fe825f 0x178a222c4790b1d 0x7bc2f5446b849a)))) (q (q (q (w 0x126e23d889288ff 0x10b2252c8a91145 0x46c016442d88f2 0x145e19a88cc805b) (w 0x21ea062c1110189 0x46c0b242fb85f6 0x160e08b880082cb 0x14da063c111018d)) (q (w 0x19c09541118876 0x8cc11781208257 0x11c415187328a6f 0xeec1dc8537049e) (w 0x11c22c7c4790842 0x1a8c16045378a6e 0x211c13942c18a8e 0x178e41182b08a8f))) (q (q (w 0x13722f5c0db0a11 0x186e1b583218642 0x5d2351c5b90b7d 0x1a8c39b46ff8b72) (w 0x3043e0848e8d47 0x16140a984a50e56 0x18aa252c38d0242 0x3d4436472387e6)) (q (w 0x16dc10d472b820e 0x79c0e347338dae 0x39c01d80fa8f2b 0x212407a403b81d6) (w 0x13640f6851081cf 0x1ed611a86a68f4f 0x21fa060c1530181 0x1eee09087b782a6))))) (q (q (q (q (w 0x3aa3e0c7a90a11 0x1bfc36b48018b6e 0x3aa37fc1530daf 0x6940c340418082) (w 0xc0e18184389033 0x20763d5816b0c39 0x14a4411c1e70ce1 0x212602b858c908f)) (q (w 0x165427482290a25 0x1d4e21487528b2b 0xc3a01dc03b01e9 0x222c0bc487b84aa) (w 0x222e23a838290fb 0x224e1e9867707b5 0xf4e3a3829907a5 0xf4c1c1474786f6))) (q (q (w 0x221e9c74708ea 0x1d1e0f7847f0ab2 0x1152454c0b109fd 0x2a466c5cf08fa) (w 0x183c44948d7805e 0x184c38348d9871a 0xec440948db884a 0x1c1439a88a89027)) (q (w 0x124a187c311061e 0xd61038205006a 0x11ca102c23510d9 0x1c8403c821100aa) (w 0x32c064836d06e6 0x94070808b010a 0x167202ac00708f6 0x552042c80505ba)))) (q (q (q (w 0xe1c2fd449383ee 0x1794090459d84aa 0x20ac23d85830d0a 0xd140fb87e08b07) (w 0x20d406a80d107da 0x1f0408181010142 0xd64435836d06e2 0x1da068c575004e)) (q (w 0x15d401380d100ae 0x214a068c37106de 0x20c410b43ed8b4a 0x11414c45a58436) (w 0x8cc0a785a4808b 0x3fc06a85eb0e5a 0x21b409084dd014e 0x1da14cc35901a2))) (q (q (w 0x29c08180570052 0xdbc1aa835109ba 0xd64068886d06e2 0x12d426a40298532) (w 0x21b407f80a70f5e 0xd461dc85748533 0x3fc1b8c0a709b9 0xd64068886d0bd6)) (q (w 0x15d621085e4896b 0x4c4174808f0bb5 0x1cec00446858f8e 0x22cc364473582b2) (w 0xa4117835910da 0x85a3e0c0d10f62 0x1f040c487e182b6 0x13ea3e0c029045e)))))) (q (q (q (q (q (w 0x3540ec88058c0e 0x203c21987a307da 0x11ec42883f1085a 0xd64068886d06aa) (w 0x1f04014822f023e 0x17ac14c4029896a 0x88c10487a881a3 0x14242f584eb0212)) (q (w 0xa6643585f68413 0x17ea1aac1df0ac1 0x148c29483ed84aa 0x10ce39e8888885b) (w 0xe3425ac12d0edd 0x11ec2e785748edf 0x11c40dd80f48f53 0x1acc41b8121046e))) (q (q (w 0x42c0818057022a 0xa423d80d509f6 0xdc426e87990412 0x724091874886e3) (w 0x207411c84e308e6 0xdc43de802908f6 0x175429447498412 0x91a3e0c4e309ba)) (q (w 0x107c26484d30512 0xc54188826305ea 0x1f0420a840f05be 0x138c0e3817b02fa) (w 0x91e3de83fd08ae 0xc4c1dd82510a8d 0x17944048317071e 0x1ef40df82470842)))) (q (q (q (w 0x18741f387a8848f 0x1c4c27042898052 0x170220fc5290baa 0x1382264c3250216) (w 0x20241c284c907da 0x2264271841f082a 0x6fc12382890a52 0x11ec3a987490242)) (q (w 0x1dbc1b882090052 0x1d2409082470512 0x11ec014835f0ea6 0x149a123c3710412) (w 0x1372144c1c70306 0x1ef414483ed83ca 0x40a123c24706e2 0x42c0f28289915e))) (q (q (w 0x4842da86a886e3 0x15c08a88370d66 0x11ec07f810301aa 0x13dc08582090052) (w 0x91c26c87af06e2 0x14443d385c086e3 0x11ec08583710ec2 0x91e12384d90052)) (q (w 0x5b406580250241 0xec07a80fb0116 0xdc621a85c3013a 0xa407d80530865) (w 0x824123811308f6 0x3dc36d8642883f 0x91c089816d02ce 0x11ec01484730412))))) (q (q (q (q (w 0xa41f3843282db 0x102264c24708f6 0xa9403880f70db6 0x9426483f1053e) (w 0xdc4213816d0242 0x11ec014847308e2 0x1c610482470226 0x44c02982db00f1)) (q (w 0x5b612380250412 0x23c0f986d50179 0x274065830b01a6 0x5b421985f3084e) (w 0x44c23d8029004a 0x8e40908209048e 0xeb205ec20900e2 0x32c0a2813f110a))) (q (q (w 0x5b6125809d01a6 0x4fc09881330ff5 0xd7c0b686950bde 0x11ec01485170706) (w 0x4ce10482470226 0x32c185808f05d5 0xa5c234873d013a 0xe0c01281330722)) (q (w 0x11ec014835f0a2e 0x1c410482470226 0x154427d4133817a 0x3ca0b6c0a10162) (w 0x6860d08091010e 0x5b442a862d0625 0xa941c183170342 0x192c2698249053e)))) (q (q (q (w 0x44c23d8029086a 0xe4c44c8209048e 0x34a05ec0bd0266 0xcb404e80250e9a) (w 0x91c0898133017a 0x1c411c81210412 0x10c420f40718412 0x11ec11b809b08e2)) (q (w 0x2f610482470052 0x160a099c0570ed1 0x91c05e8071066a 0xa42c140718052) (w 0x10ac08a87fe817b 0x1c433981210bca 0x40a0b6c47b0052 0x73c3d881338266))) (q (q (w 0x21b403881450286 0x8263fa81028343 0x1a043d88455027e 0x48405e886d0342) (w 0x11ec01480710ce6 0x640bb40bd82da 0x82200cc3ad04b6 0x4fc23887b1040a)) (q (w 0xa423d844b03ea 0xe3a0b6c33500e2 0x1c0c13986ab0b1e 0x21520d0c0710842) (w 0xeec0a181cf0f62 0x21540e887b0846f 0x185c464839283a3 0xc5c19a82370662))))))))) (q (q (q (q (q (q (q (q (w 0xc5c038835f03a2 0xcac0b681a1066a 0x19cc09080bd1132 0x1a8a05ec0710052) (w 0x1c4090815b118e 0x8bc3f0416d86be 0x11ec014816d0d9e 0x1eb4292416d80e2)) (q (w 0x185c29381a1885a 0xfc408e8249078a 0x7461c984730d4a 0x14942ce84b50a45) (w 0x4841c985270a52 0xa403881d1045e 0x2f444c816d08f6 0x217c26e416d86be))) (q (q (w 0x235412d41d18a52 0x19940a283ac846f 0x4a40eb42398262 0x872123c1971156) (w 0x242b3817100aa 0x45c2cb873b0542 0x5b405e824509ae 0x4840a08235043e)) (q (w 0x91c02ac071045e 0x5b410f822f0242 0x20d4081411780e2 0x45c150c7f50283) (w 0x87c1178121048e 0x13ba08bc07102da 0x2082123c4f30a9e 0x2412384410f3a)))) (q (q (q (w 0x165c39d81091182 0x21b439e8383062e 0x8d405e8117020e 0x934038822f0242) (w 0xa423d846d082a 0x91e40f84fa822f 0xe3c342852910d6 0x45c1f384690962)) (q (w 0x87c0b680bd049a 0x1c41178121046a 0x91419d88ca822f 0xfc4152c52910d6) (w 0x8d41178121022e 0xcae03880bd043e 0x33a196c43310d9 0x22430484d70be6))) (q (q (w 0x51a044c1df011e 0x93c015863300aa 0x8bc090824503be 0xcac05d832d043e) (w 0x1c411a811702da 0x135a015c47b0052 0xe3c1de802b0fee 0x159c00480890826)) (q (w 0x48412281df049e 0xcb410f80bd045e 0x45c0b6832b0176 0x11ec0148071046a) (w 0x221c0cb85508057 0x914015843309ae 0x87c05e822f0242 0x5b419580bb065a))))) (q (q (q (q (w 0xa40388235022e 0x10cc26b402b88f6 0x9140ef802b0f16 0xcac08b80bb065a) (w 0x1c411a847b0052 0xa9405e816d043e 0x48411a821f017a 0x140a015c071045e)) (q (w 0x56c03840558162 0x85c20287328113 0x1c41af80890177 0x11ec014802b08e2) (w 0xac386408982da 0xf2c29240bd80e2 0x1cec0048861070a 0x48423983dd008e))) (q (q (w 0xa401584710852 0x5240b6808908f6 0x1cd40904047817a 0x11ec01484710852) (w 0x11c0b686d9017a 0x1c2014c0710056 0x11dc014c029114a 0x1e941a2402b88f6)) (q (w 0xa2c14983c8808f 0x15d40d9812080e3 0x22623c87ab0b02 0x2f60cc808b0af5) (w 0x1ad2067c31f06d5 0x207404441178ace 0x16042e783008113 0x5b62108479116e)))) (q (q (q (w 0x9a63658269049d 0x1482149c0231099 0x1438f42a586d6 0x24c04780ee8603) (w 0xcae0cb85e90fe2 0x1f20cfc029033d 0x13b203ec36907ee 0x6c37e432d88fa)) (q (w 0xcc603086f08037 0xdc637c81390fa5 0x16ea1dec8a10d2d 0x2d418043e7863e) (w 0xc060f38628816b 0xdf215ec2bd07a9 0x2312169c37f05a6 0x37a1f8c48d099a))) (q (q (w 0xaf43c341e983d2 0x3b406943f782b6 0xa1e0268286883f 0x1a62213c203030d) (w 0xc7c2fe442b863e 0x10ce10181c68863 0x6f21a3c2cd068d 0x7620dec09b03f2)) (q (w 0x16c244443583ee 0x5d415c83da8897 0x11b60d6857a87b7 0xb16162804b0da5) (w 0x974241804b0ed5 0x3fc219824484bb 0x2405985d08867 0x105c456416182c2)))))) (q (q (q (q (q (w 0x12260bd879a88e7 0xd4604483510889 0x19c225ac35906f9 0x40a264c2250c42) (w 0x1c6c293444b8896 0xb5616a863689a7 0x138626e83250a51 0x1812209c4130a4d)) (q (w 0xb7c18844e38052 0x13ce32c852689df 0x149a27bc06302e9 0x118c2ec45178d3e) (w 0x103426886d908c7 0x110a2a3c19b10c2 0xc8e1db83230486 0x11521a2c5a30689))) (q (q (w 0x14222a8c1fb0ed2 0x15c2b086b3068a 0x3fc08080a1106a 0x12dc12988c2868b) (w 0x112c3c48349097a 0x35c06c80fd00b6 0x284077883481af 0x3542f580d70206)) (q (w 0xd1426e40d787fa 0xf8c22f40d98bce 0x77c06c80d70696 0xa429582290be2) (w 0x1454435852509d6 0x28407f40d786be 0x362077c19703b2 0x21ac06cc24503be)))) (q (q (q (w 0xd160ad85dc84a7 0xd1427d81e70be1 0x14a412980d50bd6 0x94e06b886b0452) (w 0x17ac1a288210389 0x71606b886b01aa 0x1e9438e87190241 0x28402b84e709aa)) (q (w 0x3fc08086070bce 0x35c4358253038a 0x1c64359883a838b 0x135402b8493086a) (w 0x3fc05080a70202 0x94c11480d884a7 0x3660e280d710d6 0x94e41a886b01fd))) (q (q (w 0x13043a7882507d5 0xfb419a815508de 0x914014847503be 0x13ec12980d50bd6) (w 0x71406b886b0452 0x17ac02b86e6838b 0x2c407f810301aa 0xa443581c509ce)) (q (w 0x716014852b01ae 0x35c06a83450bd5 0x22c42ad4253838a 0x71406b886b02b6) (w 0x94c43580ef03be 0xd5412240ef838a 0x3bc2ca8513068b 0x714014886b01b2))))) (q (q (q (q (w 0x212408040d984a6 0xcac2f5886b01df 0x71606b80d9071a 0x154a129c38d0e15) (w 0x12940d884b10496 0x203436e812d071a 0x1c1c37f883a8693 0x4b41c684750692)) (q (w 0x19dc36b434b901a 0x92c31584b10362 0xe341a586150492 0x1c8a1a5c80d025a) (w 0xd7c01486150492 0x1ab43914355871a 0xd5436e83eb871a 0x1fc400380c10f0a))) (q (q (w 0x2034096834b09a2 0xe341af802904a6 0x36606b80d9038a 0x1cf20e2c06306c1) (w 0x23642eb82538846 0x20fa1a5c2dd08ea 0xa1401f873d0092 0x171401d403f85b6)) (q (w 0x48406b80e3013a 0x11d4211846f0bca 0x1c1ba837306de 0x55421781208093) (w 0x54401e87c5004a 0x17c39e837502ea 0x35e202863a807b 0x178a071c2930279)))) (q (q (q (w 0xa4e0bb813d80ae 0xa4a09ec2c70279 0xdd416381fb01c6 0x1a0c2eb83091132) (w 0xa423a837305ba 0x34c01283c281c7 0x38a1aac47508aa 0x175c184835503ee)) (q (w 0xdcc01484750d06 0x1c62071c2dd06ea 0x8742ae406b80d6 0x3a4375806901e6) (w 0x54c36a86ef0e32 0xe4c090806b0196 0xdbc1af84491136 0xdcc07186a106ea))) (q (q (w 0x7dc0fc81df08ea 0x1c5c073855c80d7 0xbac04a80930242 0xdbc014806b0616) (w 0xdcc07186a106ea 0x7dc0fc81df08ea 0xf4385800880d7 0x93c03580990726)) (q (w 0x25616e82db01c6 0xd7c44986ef0ef1 0x2641d088828133 0xc2422680950242) (w 0xd7c0fc824f00d6 0x38c35082db05ba 0xa62035c47506e6 0x24045871701e6))))))) (q (q (q (q (q (q (w 0x1b401e86eb0242 0x33406980a10046 0xdbc01484370612 0x55407186a106ea) (w 0xf623a837300d6 0x55401e842f0e79 0x94c0aa403d80d6 0x124075406b807a)) (q (w 0x3ec17382310082 0x108c04e830b01e6 0xfc028834b0e7a 0x1ac0fd812101b2) (w 0xd7c23a803d08de 0xf61b9837506de 0xdcc23a85e503fa 0x11d44488576807f))) (q (q (w 0xb4075404986e6 0x12436d80f70082 0x175c01e837506de 0x1441b9847505ba) (w 0xbfc07d404981b2 0x14402482310f8e 0x1794090803f01b2 0xdd41b784750846)) (q (w 0x36201fc73d06e6 0x55c05d80498462 0xad4016406b86be 0x15dc09e402d8ef2) (w 0x58c08d81fd1132 0x1bc40b2408b8b8a 0x53c068409586ea 0x2430585d68133)))) (q (q (q (w 0x3ec02082130612 0x26432686db01ee 0x254034803902de 0x77c1b9837506de) (w 0xfbc1c9811b03fa 0xa4137808b05b6 0xe601e803f08ea 0xe44020c1530aed)) (q (w 0x7f401c802d1126 0xf41ba835f0236 0x641c8402d807e 0x183c149401986be) (w 0x4840a2813f0032 0xfc1378899005a 0xdcc163802908ea 0x48c0e484fa8033))) (q (q (w 0x1ec41c9870b0a82 0x84004402d86be 0x134034806d0126 0x3ec07a83a1073e) (w 0xdbc06c840d081e 0x8642fb402186ea 0xbac04980f50e56 0x175c010873d0616)) (q (w 0x6d40d6837506de 0x7c43d880b90366 0x6dc2268271007a 0x661b984750032) (w 0x1e4c0e781370c3d 0x11d41b9801908aa 0x50c254886c8043 0x19d43fe81730206))))) (q (q (q (q (w 0x201201cc7b10bea 0x86401680d50486 0x187c090883b0372 0x1f742f1402d8286) (w 0xfe1af817700ae 0xfc01c814f0059 0xd7c1fd83dd052e 0x1e4c228803d058e)) (q (w 0xdcc00c84550762 0xb6010889908ea 0x48415a859b0ce9 0xe843b8855702b6) (w 0xb41c983910776 0x6422884550042 0x143a010c47506e6 0x5dc1d0829703d2))) (q (q (w 0xf0c02b805b0c92 0x1e6409981030a56 0x1e4c1af80a70216 0xec444c83fb07ba) (w 0x11d41b9801908aa 0x8426e8029058e 0x94c2284021807a 0x8423a83730032)) (q (w 0x149c0cb85488033 0x46c24885248043 0xd7c1d883c50c92 0x14ac16e8019058e) (w 0x2274292402d8052 0x226c29183b30c92 0xd7c294852b005a 0xb600c82c70052)))) (q (q (q (w 0x125c146828f08b1 0xcc02d848b0976 0x219a019c2ad0562 0xc342f681a50c8e) (w 0x100420182e30066 0x10b41c68527082e 0xbb41c285290a56 0x6444c802d0e7a)) (q (w 0xce1e38029058e 0x15cc20d82271159 0xf7c1db83c904f6 0xe1429485250c92) (w 0x2264016873d05da 0x14ac01982c70032 0x78401a40198052 0x1624293402d8306))) (q (q (w 0xe61c688da8067 0x149a01ec18d0a4d 0x64c293403f8322 0x1a62128526809b) (w 0x149a045c4290a4d 0x102c2934095881a 0x2e620785268133 0x149a05dc38d0a4d)) (q (w 0xff41c940d18ace 0x38e202852681a7 0x149a074c4210a4d 0x65c29340eb85ce) (w 0x3d6211852681e7 0x149a07bc19b0a4d 0x15f4293413d8332 0x5be1fe839082c7)))))) (q (q (q (q (q (w 0x149a0c6c3fd0ba5 0x176c29341918c4a 0x65e31185268327 0x149a0ccc46b0a4d) (w 0x152c293419b8c9e 0x6ce2678526834b 0x149a0dac4d10a4d 0x12c429341c98ca2)) (q (w 0x94e33f852683fb 0x1282137c6c50a4d 0x1904293427187fa 0xa4e36f8526851f) (w 0x19ba14cc3fd0cb9 0xff43a242ad87fa 0xad636c85268563 0x149a163c7150a4d))) (q (q (w 0x185429342db891e 0xb8e3c5852685bb 0x149a173c5f90a4d 0x199429342eb8ab6) (w 0xc261fe86a485db 0x149a139c2730a4d 0x1bb4293430b8d16 0xd5632f85268697)) (q (w 0x149a1b7c3990a4d 0x160429343738c26 0xe363f8852686eb 0x149a1c8c6b70a4d) (w 0x155429343939016 0xe7e3f185268733 0x149a1dbc3fd0ce9 0x43429343c3908a)))) (q (q (q (w 0x4461fe8110821b 0x206a046c3fd0119 0x1e0c29343c987fa 0x10161fe84ca87bb) (w 0x149a205c8610a4d 0x21d4293440d8d4e 0x10863f98526881f 0x196a211c8410a4d)) (q (w 0x101c293442587fa 0x10a62ee8526880f 0x149a216c7030a4d 0x1114293442f8f0a) (w 0x11161fe8882886f 0x149a225c3fd0dc9 0x213c293446b8d7e 0x12462558526891f))) (q (q (w 0x149a24bc62f0a4d 0x1a2429342fb85f6 0x6be0d785268943 0x149a021c0430a4d) (w 0xc1c29344a58efe 0x6ae1fe81aa860f 0x149a255c69d0a4d 0x8e429344b1903a)) (q (w 0x30606085268473 0x149a25dc7b50a4d 0x236c29344bd8ea6 0x132e2ba85268983) (w 0x149a11bc2370a4d 0x9a4293416d82da 0x133e1fe863484d3 0x149a05ac3fd0169))))) (q (q (q (q (w 0x45c29340898112 0x2f605e8526822f 0x149a1fec3fd105d 0x2034293432b8656) (w 0xd461a8852689a3 0x149a26ac5470a4d 0x1c74293446f88de 0xd261a4852689cf)) (q (w 0x149a1f5c3eb0a4d 0x35c29340d981b2 0x126024852681af 0x149a035c06b0a4d) (w 0x222c1bd40398072 0x149e19b881086f7 0xad615a88790435 0xf2a2a3c31708a5))) (q (q (w 0x1eb41e54549870e 0x148418f85288a97 0x2842bd88348aa7 0x156e1d987768aab) (w 0xdea2aec3350f61 0xdea20fc5f3083e 0x27604e80ed0e7a 0x14c03685f306f5)) (q (w 0x1da036c0270d82 0x2740654025804a 0x11ba04ec0530be6 0x5ec05c40cb866a) (w 0x158616f809881db 0x1f222b3c1150fd9 0xf9426345758bbe 0xecc2a786bd0966)))) (q (q (q (w 0x126e014849a87cb 0x16f2259c0bb07ed 0x1841b88139070a 0x33e067852880c3) (w 0x10da0a8c1510fb1 0xd6426f44c78772 0xa41c0457d90da 0xe06276857d08f6)) (q (w 0x1002076c41501d9 0x34a170c2e105ee 0x111409040418082 0x5740694401826e) (w 0x1f722bec0090a82 0x5cc0bb815b01a6 0x92c1dc818c8b03 0x160e1ef8548831b))) (q (q (w 0x10aa2c4c33d06f5 0xb7c18a442b83ce 0x75a2c7c0a104a2 0x18e4172459d83be) (w 0x22fc18a82ef0106 0x3fc017805b04aa 0xbdc33342e58206 0xbbe456859f048a)) (q (w 0x47c0f8878d039d 0x1e64101862885ef 0x1e1a101c1e50f72 0x180c1fb459f8952) (w 0x16f637081208b6b 0x12cc0ad83550e52 0x9bc0fe43558176 0x1016202858484df)))))))) (q (q (q (q (q (q (q (w 0xb0a259c13909a5 0xa1423083d502e2 0x924125828f03fa 0x11ec3ea83c50ec6) (w 0x6940a1847508fa 0x11dc1eac0bb09a6 0xe34203834888c3 0xfaa1a4c0bb0696)) (q (w 0x1c06081210072 0xd7c01484910692 0x6940a183d508c2 0x134c09b84b309a6) (w 0x696124828e8183 0x66a1a4c13d0011 0x73441d88cd07d2 0x93c25f80330262))) (q (q (w 0xde2098c0bb0536 0xfdc23d802908ce 0xe3417481310696 0x9ac14281fd000e) (w 0xcc127825704ce 0x2ec14d82690722 0x3e406c41318182 0xb9c037880108ee)) (q (w 0xaf4075840705fe 0x11f425580f506a2 0x6d414d82690066 0x1be05d81310366) (w 0x7c004828305b9 0xfcc08d877b078a 0xa6c1c880330176 0x2ec098824b0182)))) (q (q (q (w 0xadc0ba403380de 0xe440198007050a 0xac05d80c10536 0xce16c8296800f) (w 0x1be12b8281049d 0x2640cd844705b9 0xac06080bb0eb6 0x74224875c8133)) (q (w 0x1ac2098005003e 0x7f43ad825b05ba 0x130430783790242 0x26406080bb08fa) (w 0x743ad819a803b 0x18ac2798249003b 0x30405d803300de 0x1b42019c1c90056))) (q (q (w 0x1340a981210eea 0x18ac15b82590012 0x12c019824d036a 0x1c06080bb0392) (w 0xac126828e8067 0x12e003803307a2 0x93c151829f0039 0x12c019802b0182)) (q (w 0xf4401581a4803b 0xb02026c0070066 0x13400e835f02e2 0x12c003803307a2) (w 0x4741dd8438803b 0x134217877a809b 0x12c00e81fd0752 0x1c015803302ce))))) (q (q (q (q (w 0x22ec21040078176 0xce0978120803b 0x8c42b787a105c5 0xd9c290404b85d6) (w 0xe444f83da809b 0x1eda035c39f0176 0x1da4139406f8236 0x87c3f381df00c6)) (q (w 0xd841b3833d08e2 0xc5c271852101d2 0x50204cc4750996 0x58c3b4874100ae) (w 0x30608d847508aa 0x13ec3f381e10d35 0xcfc03186b31072 0xc5c1b5836705a2))) (q (q (w 0xd8404c852b0182 0xbc4188409986c6 0x944414852281eb 0x13740538313117e) (w 0x22640608317066a 0xa8204cc0990a42 0x26604c81f5027e 0x72c3d9802f1031)) (q (w 0x21c2060c6070d2e 0x42c26e40f98032 0xe0c1df86c0825f 0x11d406c833508aa) (w 0x4bc07c887103f6 0x1f0a04cc099020e 0x18340bb40f9917e 0x4fe0e281768263)))) (q (q (q (w 0x8aa0a0c29b049d 0x5b41c782750b9a 0x129413983750ad2 0x58e23c80e90962) (w 0x1c3a019c2f70065 0x19c41228509043e 0xf8c1a1845882cf 0x7842288573082a)) (q (w 0x14ac087816703be 0x1aa0b3c52508ea 0xe840bc406b88ea 0x3a402b84a50ad2) (w 0x59c08184370112 0x10b2035c47500d6 0x1bc0b3838f0d1e 0x26441a812100d6))) (q (q (w 0xd8c1b084fb021e 0xc7418c847508de 0x12a4207406b862e 0x1a040a181ce8113) (w 0x1acc090414383ea 0x5b60c587d082cf 0xeda0c5c7510d2d 0x2720abc23102ae)) (q (w 0x11d40c6409d80da 0x66e19986c0831b 0xb6403b806d00e9 0x1fa40cd82d280db) (w 0x1a4436040778226 0xd7c329419b8706 0x12e0258428834b 0x3b622080ed038d)))))) (q (q (q (q (q (w 0x13a065c47d0195 0x47c0ab404f88ea 0xc7418c834e82af 0x6ce1b4854d051a) (w 0x1cfa0e4c05b03d1 0x4dc10441cd83ee 0x7c430486cc83d3 0xbc20cbc253032e)) (q (w 0x71a0fdc2610522 0x7f60f3844107fe 0x48c0e9839d0719 0x4540b4809e83a7) (w 0x11d4063409f80a2 0x7740d681ff0032 0x9c408d80d90f22 0x5a60028015002e))) (q (q (w 0x640b481f7013d 0x7740d68013107a 0x5c13880d90f22 0x482009c005002a) (w 0x6b4009809f8e76 0x5c00a879103ba 0xd7c2c040138de2 0x64a00ac13b0026)) (q (w 0x54009813b0daa 0x4c09a878e802b 0xcac0d08898802f 0x5c0198015071e) (w 0x5bc18340178026 0x4d400b87370aae 0xc1af8013002a 0x561c285628027)))) (q (q (q (w 0x1f541c285a902f1 0x541c9401782ba 0x5600b8009027a 0x153c43d84150ac1) (w 0x81c0e180fe8067 0x4ee23686f2826b 0x72a0b4c5c903b5 0x6b405c41798dd2)) (q (w 0x43c29641ad836e 0x7fe3b4876283bb 0x171a103c2430b75 0x42427440db81b6) (w 0x1c8c02287cc8457 0x1161bd83d30c7e 0x9fa124c47b0969 0xdaa000c0010972))) (q (q (w 0x1f3c45e831304c2 0x5e4081424d8686 0x94e05881ca82f3 0x127212bc1830395) (w 0xac40e7404f809e 0x9a6190852084cf 0x169a135c8a701fd 0x40c28a802f00b6)) (q (w 0x28405b807b0bce 0x7c4228883b03b2 0x11d408e811f0346 0x4c270835f062e) (w 0x4542c440b784d2 0x29c2fb85090992 0xc5c295801908ea 0x76613484e10052))))) (q (q (q (q (w 0x1c5a138c26b0241 0x179c06a8121009e 0x7640a180130052 0x138418b8475016e) (w 0x1142027c4dd04d2 0x2de23a85a10d26 0x15c13881330261 0x35405b84750206)) (q (w 0x138418b81d90bce 0x42c26e804f0f62 0xb94291404f89ba 0x48406a80b68263) (w 0xa92099c26b01fe 0x14a40f6844307f2 0x820a1c4df009e 0x72407f402183da))) (q (q (w 0x13bc07641c98206 0x9a6118842083b3 0x105c0e8401d803a 0x89428441d18a56) (w 0x3e607c886484e3 0x50c01481d10a51 0x724010850883a3 0x13ea010c35f0a2a)) (q (w 0x7b401081c983b2 0x50c0e8804f0a52 0x7660f685288043 0xec418982510b21) (w 0x3e40ec81c90886 0x14a40e8835f0042 0x1374053804f0286 0x50e0fe83108043)))) (q (q (q (w 0x3c017829101e9 0x3fc081836704c2 0x3d615285210626 0x3c1b381fb06d5) (w 0xc4407f8103005e 0x73c0b641c98626 0x77c2c981370afa 0x15c28a800b10aa)) (q (w 0x40c1af8013005e 0x13c05380f501fe 0x40c1f688d68017 0x29c00584fb01fe) (w 0x11d40cb400b809e 0x1320e7c021032f 0x9320e8c4b1067a 0x13429585210916))) (q (q (w 0x3fc1888083005e 0x20e0818313001e 0x76609081d183a2 0x8404c804f039e) (w 0x15c08a8164839f 0x65c09080130206 0x73c06c80210132 0x17aa0b2c00b014e)) (q (w 0x3fc041833d097a 0xce4227404d809a 0x35405b85a105f2 0x11d4026830b0bce) (w 0x8403480a7009e 0x7940c381c6809b 0x2264017805b0406 0x13ec05380ff0206))))))) (q (q (q (q (q (q (w 0x2c0d1804d0107 0x29c04c81d902ca 0x8602780210016 0x3fc08181e311ad) (w 0x13ec053804f0106 0x2e00581650042 0x8639c82b90b7d 0x2e26e812f0015)) (q (w 0x13634b857f1141 0x28432a813b0801 0x722027c00b03d2 0x13f2041c04f106a) (w 0x154c0278083009a 0xaec020888c809b 0x195409d81770242 0x28441a800b026e))) (q (q (w 0x1062a9804d01ea 0x13602081cd0015 0x20e05b872d0241 0x48c0e581830a11) (w 0x40c02b84fb02ee 0x40c06a80570106 0xc5c350804d01fe 0x20d4005804108ea)) (q (w 0x20d407a4041809a 0x10602680410107 0x1e7c016c23f0059 0x29e031858c809b) (w 0x14a2020c8710081 0xae42e240b78286 0x2c412b412f8b36 0x95414686788277)))) (q (q (q (w 0xf220a1c5ff059a 0xf6a0b2c00b03e6 0x594090418782a6 0x120400587470042) (w 0x13ec41a804c8393 0x61c0e483c70a12 0x84020816f06c2 0x86020816f06c2)) (q (w 0x11d422a88130ec9 0x1a1a026c00b03ee 0x11d418b830d0c8a 0xe1c29241c98016) (w 0x72618b804d0392 0x1efa0e5c5990011 0xf9c2a782e1093e 0x154a0e7c38705a2))) (q (q (w 0x10409085230392 0x14920e4c02102ca 0x48c3a185290ab6 0x28444781690362) (w 0x4840f781c901ea 0x148c005816508ea 0x14920b4c0410042 0x1f441d881230eee)) (q (w 0xc5c2a981f708aa 0x84291800b08ea 0x5a60b4811f0082 0xdac14881cf0a49) (w 0x5ec26741c986ce 0x7dc3a18435082a 0x3d405081c90a52 0x2c23a852302d2))))) (q (q (q (q (w 0x72a010c0410042 0x2c43180470166 0x1040a784f68083 0x8629083610042) (w 0x9f43e5805b095d 0xb340a1828d0cd2 0x1062ff82550a8a 0x3d634b86e90275)) (q (w 0x4ee010850909f6 0x15420a1c2d106d5 0x2c434b813300ae 0x154c27d800b08ea) (w 0x20c010813b062e 0x13a010c8710042 0x482027c02106be 0x1bfc0ae81650e8e))) (q (q (w 0xa400586d707ee 0x13c041c16f06be 0x20cc33841338042 0x9542928509073a) (w 0xa409985230a56 0x134046413b8042 0x22fc0d0831703ee 0x2c23a813b0142)) (q (w 0xa4027852304aa 0x13609980211132 0x149405981d30411 0x34c005826b008e) (w 0x7dc133408d84aa 0x2c23a811f0342 0x23209dc8990052 0x2c09d80470142)))) (q (q (q (w 0x4cc02788990a46 0x19c2023c04d0042 0x62c284804d805a 0xa41e3852b09f6) (w 0x212a027c021008e 0x1abc18a864904ca 0xf3415582a904f6 0x14941ef87fd0292)) (q (w 0x2c434b805900b6 0x8444c804f09f6 0x84014852b008e 0x11144168740808f) (w 0x841af800b026e 0x20e0108083009f 0x233a046c013104d 0x68412a83870c4e))) (q (q (w 0x149428a804f0a46 0x841af800b0106 0x634360837a809f 0xa400c800b066a) (w 0x1aec19e80be8107 0x18a421f837b02fe 0x79c20b831b062e 0x2fe0588529016e)) (q (w 0xdec0b783570089 0x21ac05f83350106 0xa400c800b0a56 0x13ec010810706be) (w 0xab2022c047009e 0x20c1bd85230cfa 0x149428a80bf066a 0x13ec022852b10d6)))))) (q (q (q (q (q (w 0x640058475009e 0x11c083835f0052 0xd7c04640218042 0x11e2f58804808b) (w 0x9bc22783a10e95 0x7e423780690072 0x13e11183448073 0x20e00581f31129)) (q (w 0x14242f5804f09d5 0x1a419b86f4809f 0x11a046c1f908de 0x2cc2bd4047809e) (w 0x194027c009027a 0x4dc010886302ee 0x154c16740bf8016 0x2fc29085230a52))) (q (q (w 0xc7c078413386c2 0x89417785248277 0x14ac0e2871902bb 0x2c0fb843b02c6) (w 0x14240cb80990242 0x841b080bf0266 0x14a40f38432817f 0x4ce27d88350a12)) (q (w 0x61c090812d0ff1 0x140a0b2c0210176 0xa22078c4ff01e2 0x13ec41a852903ce) (w 0xe20bfc0bf02d3 0x2c0108475023e 0xd6c33684c68073 0x8400584b106ba)))) (q (q (q (w 0x61e11282ee823f 0x14aa0c6c5330a5e 0x4840b2811f02ba 0x142404c843b0072) (w 0x841b0804702fe 0x2c23a808c8073 0x432046c0210132 0x58c0748423071e)) (q (w 0x1bc0c640e98042 0x1ac0e8410d8042 0x484074810d106a 0x2642848039011a) (w 0x11c05f817f0876 0xe643880210016 0x8bc04584970a6d 0xd9a023c02108ea))) (q (q (w 0x22e398806b8aa6 0x11e01c811d008e 0x53c11985a502e9 0x4fa046c0390242) (w 0x23404540bf825a 0x11e4358047017e 0x1d8c1e288d3057d 0x9640338139075a)) (q (w 0x4741168661081a 0x1032045c02106aa 0x4840a782310812 0x13ea045c08b0042) (w 0x2fc045408d8856 0x11e01c8361008e 0x22e010811d0039 0x7e422783a10329))))) (q (q (q (q (w 0xe423a848f00d2 0x2c023802106c2 0x4840e285a2817f 0x11c04c8039017e) (w 0x1b3423740478042 0x2c23a830b0eda 0x166407240bf8042 0x1dc435a80b90126)) (q (w 0x84247803f071e 0xbac097838e81d3 0x21fc0a780210656 0x3a4086c121029e) (w 0xcac19d838e823f 0x11a405c412f8042 0x3442c3823d0126 0xae42d28009022e))) (q (q (w 0xe3c0ad85bf00ce 0x166408d80e90042 0x4ac004411b823e 0x3c209fc3610257) (w 0xd9422b82df0e0a 0x33c03582db0826 0x166408d813f01ee 0x21ac074811f025e)) (q (w 0x11c01c802106c2 0xe408f836080d7 0x11c010806b0132 0xfc11688b880d7) (w 0x434067c021091e 0xd8401c804700d6 0x3c62b7811681d3 0x4361c785bf00ce)))) (q (q (q (w 0xd8407485990255 0x12ec16d41178072 0x43408b800501ee 0xd8407480990b32) (w 0x11c03580cf0042 0x9a409040398072 0xe429040478042 0x58409e857a8073)) (q (w 0x1d042bb86c70012 0x1ae01081370ece 0x1bbc004813d0c65 0x3a600585590042) (w 0x17c35985790241 0xe4003806a821b 0x79c294406b8042 0x46e0358168822f))) (q (q (w 0x16402d81a7084d 0x117434b86070c52 0x11340ef84150a56 0x20541dc84fb119a) (w 0xd4c1ab8899049e 0x46c19a837b067a 0x44c014801908ea 0xe4005802101b2)) (q (w 0xcc25684c28237 0x17ec16583850716 0x143428982550766 0x226401480210a22) (w 0xa429540338072 0x77c074411f8072 0x46c019811f0ce2 0x4340044033878e)))))))))) (q (q (q (q (w 0x4c010803d027a 0xb1c1e1410d8072 0xe401480210016 0xcc1c7810d023f) (w 0x3a2019c1690236 0xcc095c00b03ee 0xe3c08683c2825f 0x8408d812f021b)) (q (w 0x46e019800b03ee 0x40c02b805100e5 0x1b0404c80cb0242 0x64019833506f6) (w 0x2c406c800b0226 0xe4010811b09f6 0x1e6c0f980888067 0x84005801301e6))) (q (q (w 0x1d6409040518072 0x15c06a872d0116 0x13ec058810301fe 0xe406c803300a2) (w 0x7cc31940738042 0x12c1c7815f0112 0x2c009832b01e6 0x11a044c0390042)) (q (w 0x3fc02b80d5004a 0x2c08980190206 0x33c04484fb0162 0xe4039803301b2) (w 0x14404440258042 0x233c0fb80d68067 0x2c022806b0926 0x3ea022c0390042)))) (q (q (w 0xc4416f81af00a6 0x841bd83170be6 0x9408380390032 0x1422023c00b0136) (w 0xcf4028c52b10de 0xa4010800700a7 0x244073406b8072 0xb7c05c819d010e)) (q (w 0x11c18b83030622 0x41c014801906f6 0x9401c802101b2 0x13ec058806b00e7) (w 0xd7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3911052058430999183366),(3,129208120254578),(5,1826968),(9,123710024900743),(10,41875712486693687965773966739363389510),(11,1058423987086614598),(12,15101321425),(13,127008760848519),(14,842265499832369266),(16,1826931),(18,1826848),(20,16980386015),(21,2072801),(22,517972235223769143),(25,122608097353885),(26,477414549809954866),(28,1835231),(29,66497856892333821558685842),(30,100617462112370),(31,102816485367922),(32,34760417780095121585930272),(33,999901933895303246),(34,127008559808695),(35,1004423675330666518),(36,8302039239802601447538),(37,842273747042017394),(38,4612203990662611656736),(39,8523220004907523293298),(40,138554170097756),(41,138554170384570),(42,136351656640535),(46,351290667546263558),(48,1117019710241472619),(52,136905640812658),(53,1117019716147691702),(54,8301967166263631487118),(55,129208052793517),(56,58830449418317),(57,9150589484235604017174),(59,9445746397715132293273),(62,563003285909757984),(63,4206118888374182133792),(65,14966775977),(66,1121520017172856989),(70,100063679094816),(74,134155586650226),(76,136904164319346),(78,8301755495431609172109),(79,12081004679),(81,8154397733216702406792),(82,53330005139470),(83,15503843511),(90,837770146273615987),(91,1116955935412510742),(92,134154512908402),(93,129208120270962),(94,1040432129639604338),(95,1121518915312591005),(96,34456525929048354161082374),(98,66498926902594027526504601),(99,77379554427019875409174681),(101,1121520014421336178),(103,1035950522392551581),(104,842271545871089778),(105,15705333875),(108,123710024679538),(109,702624767815409719),(110,213858971246598),(111,32439082901510),(113,134705409581170),(116,129207583047863),(117,117112149532786),(118,63473070155292609173970966),(119,127005874192410),(120,8670811974094732443762),(121,102816619585650),(122,63225878470688),(123,102816350888050),(124,8486430098998421626902),(134,70730646954133597369606258),(136,9298194907592080949304),(139,16643465271),(140,558479892791328796),(143,1117016967368597682),(147,29690303930374),(149,136904970068151),(152,1035890591759859734),(153,136351925583904),(154,2213875032562933694490),(157,4575337528513956421664),(160,1058470171474722986),(161,53332220125216),(168,13892952203),(170,1121530462734844057),(171,8670811987840976789619),(174,8633639242427840028704),(179,100617394946190),(180,16644489248),(182,6863017558367844589683),(183,15436898419),(188,30239925469206),(194,4206127897222838665258),(195,4612226513062016278560),(197,129205166071840),(200,9298276030116244635762),(201,842273746773524594),(202,1695910),(204,1139539363686424690),(205,5192853996842174875041101853671572),(207,16980385945),(208,1117021365884313679),(210,1153045214430617760),(213,9334894774494520754291),(214,115461137539186),(217,37480279436735209665724444),(218,124259109585010),(222,75264635128894884081279129),(230,136904701304985),(238,126458870415393),(255,136355079921806),(258,1139514622124163105),(259,66527366414369),(260,11140333590),(261,517946396431958042),(277,102265050841121),(283,7600959387707767185522),(284,8523287577596651708530),(291,100063678791712),(292,9335065933273478987933),(297,3691397158),(302,579425459811472533093126094982),(311,134155586969714),(312,12483272765),(323,1053954476615114893),(329,1121520564580032626),(332,842273196212314227),(334,5192910947524775659349302691758232),(343,53331616153614),(346,846779544618713202),(354,8634076139426088837262),(357,68726456705101),(362,932357833546244238),(363,1139534414675706009),(365,9298276030114096889970),(370,513466987670929430),(374,842274297670320242),(375,4612226513062016286752),(381,8338923720201010036850),(382,7859263338288086687922),(384,8120623154),(385,1135043461982658740),(387,842273745229897842),(388,633901773822844332282568081523),(389,1121511768487010418),(391,1035941176207409234),(401,8120770593),(405,124257364795506),(406,141303955554337),(407,75263491412736369298186390),(408,1499271),(416,1837521980522823709),(418,824191721117319194),(419,563003285037121565),(420,824257147361607794),(422,3542193743102168596508),(423,4575211411229903487004),(426,129208119943282),(439,134150553231474),(440,136354945843335),(441,1121520564311597170),(445,1013430876934635680),(448,139103053250593),(454,124256760512626),(460,828762947018973298),(462,517972787932479526),(463,1121525515335049330),(474,59380540907593),(478,3758546976),(484,837770698042974323),(491,1058470171139219629),(492,2176963516270425227270),(494,76171477238698530349047922),(498,563016481660264480),(504,4612226513062083387444),(507,138554237534395),(510,1103484175300837491),(514,9150625516331157872755),(517,124255217016946),(518,846779544820039794),(520,128651249811516),(524,563016480049397819),(527,4564057205539974486409964910911624),(528,846779545558401138),(530,851280397144834163),(532,842273747041992818),(535,9187496478782919082098),(536,66526963687456),(537,265743168031686678),(546,1040444775231438963),(549,1103481976277581939),(561,1157561460119470269),(565,75262532168530987465097330),(569,563016481593188412),(575,100617461899411),(576,129207784562827),(577,8486502186836680622214),(578,3178548),(579,513442246847520786),(580,127005942538291),(582,3350580),(585,1121530462734835865),(586,3186987),(588,3309620),(589,139103322177693),(590,842273747645841542),(592,846779546565034098),(593,164378196393990),(594,134155587002482),(595,213310893555784),(596,103916399558813),(597,1121520566325100658),(598,222659225526348),(603,224306009833544),(616,8671010159418250674290),(618,9482743470851661914226),(619,136351656902713),(623,15033630753),(627,824258247879999602),(630,15033663521),(632,128653330300961),(634,138548935098401),(635,1695914),(636,1117005969499996217),(651,842266599142613106),(653,9298212968718693679146),(655,129754922852509),(659,9187383873397796814996),(664,136354475212833),(666,1117021365884239977),(672,1040455772562309254),(675,1121530463204606041),(676,517973337956999210),(677,1035891143462445098),(681,16644833369),(682,15503605783),(684,101167351931015),(685,544998784011919398),(686,1121520016837492759),(687,828762948696744083),(690,127558852591751),(691,1153045214564909213),(693,136354945843383),(694,1139513522008596634),(695,102814874558598),(696,86322065752122),(698,5192910950849321663296130663055512),(699,15503646890),(701,127005875388566),(703,1117015865104793657),(705,563013182521401386),(709,16980385999),(710,15503646862),(711,14161600663),(714,138550948626493),(715,1532043),(716,13893066891),(718,100617260679225),(719,129205166997661),(720,102816753819802),(721,12550774926),(725,1117021357562339383),(726,134698563895356),(727,68727262240860),(728,68726658187338),(729,563016481593065532),(730,1121525514999939259),(731,129207784136843),(732,129207784038539),(734,127005674012842),(735,15772115086),(741,9298086821201158496334),(748,1135043461982617789),(752,119310837670022),(757,12483526683),(761,123709622419609),(765,66527366496326),(766,53332220174368),(767,53332488609824),(768,5906153527),(770,16711950558),(771,3691249690),(776,123159127375905),(780,127008761307271),(781,83569393926176),(788,3758546994),(792,1058472371169124491),(798,8670811988389457379462),(801,11409776786),(804,68726658236496),(811,15089796983700009967634),(817,563016481659912248),(821,1121523315976560841),(824,68723436617760),(829,31889327218698),(838,27448549437),(840,7969898749689559433364),(843,3691249678),(845,53331951755316),(855,12214534214),(856,1022419931227078791),(857,12282306702),(858,129205167079578),(860,1163307),(862,68727597342752),(864,123709890822301),(865,102816485294234),(868,129205234262170),(873,8634076139426088599690),(880,15503540393),(881,103366643761299),(884,319503),(887,1925259),(891,517946396499173414),(893,563016481593163832),(896,522480785875066930),(898,5906251831),(900,15503843463),(901,15503999111),(902,12617998506),(904,100617260572807),(905,66528238952504),(908,15772000398),(912,12416532649),(914,1842002486312017934),(915,9445872510601138765996),(919,563016481727365219),(920,138553498763357),(923,1058470171071963274),(925,1384583),(926,15101231313),(928,12349530278),(938,136355079987368),(939,136904701657257),(943,15101190346),(947,1360011),(950,102816485187731),(953,65288783476248604570755208),(958,1135043460975263849),(960,85772310077578),(970,66524144877590),(971,9187491980683803000992),(975,517946396499173398),(977,1139513522210095258),(978,100616656593046),(984,12215058455),(985,3758546982),(989,1058472368484548776),(994,136901614207129),(997,56630218186766),(1001,1117019716348854414),(1002,15772434571),(1003,1417355),(1005,15772278923),(1007,13892894855),(1010,68726658187306),(1011,6510051384),(1013,1153045214162182304),(1015,1153045214564425881),(1018,1359887),(1025,1153045214564941977),(1026,12214075418),(1027,1135035763991093344),(1035,517972787932512298),(1039,66524480462880),(1040,1116992773615460380),(1041,563016477834666016),(1044,136904701427881),(1046,101717107900569),(1050,1490967),(1052,563003285976973373),(1057,53331616120846),(1059,1116961431024492576),(1067,436900295977893917),(1068,15436030049),(1069,16644882529),(1070,1269899),(1073,13893034119),(1076,128657893703713),(1077,1277985),(1078,10470228001),(1080,1835041),(1081,13825220689),(1083,123157785034785),(1084,102815814008966),(1086,113810863341714),(1088,127005874421792),(1099,16711606441),(1100,15101321294),(1105,129758144512187),(1110,68727262240828),(1114,14228807835),(1119,56630755057686),(1128,1053944579668476076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1ac19a805306f5 0x9408380190016 0x8401c80070052 0x139c050804680a7) (w 0x14a023c0210016 0x9c13b4045808a 0xe400c800b0782 0x3641b686c10106)) (q (w 0x114009825f0042 0x3a2009c03906be 0xe400c8475018e 0x30c01d40538016) (w 0x48411d87a50166 0x4c1bd804700a6 0x9408380190016 0xe4014802101b2))) (q (q (w 0xd4c21c84a48027 0xee01c80290042 0xec1bd830304dd 0x8408f803d008f) (w 0x41c01c80290032 0x4c1c7403d804a 0x11401080d9007a 0x163c0d640138072)) (q (w 0x9c0cd877304ee 0x11d408e809b0782 0x9408380190016 0x364360836d008a) (w 0x107a01ec0390042 0x97c03c8277028a 0x1bc01381210e76 0xd7c00c800b007a)))) (q (q (q (w 0x4c0228025020e 0x364360835706da 0x3b201ec0390042 0x22fc16f853903ce) (w 0xf41bd8317061e 0x114083835f0032 0x8400984fb0162 0xe201ec0250072)) (q (w 0x23c06640539132 0x6ec0db8191071a 0xec1b683530362 0xf41c78073094a) (w 0x4c27d80b100a6 0x36401281070016 0x11401c80290042 0x114095810c8027))) (q (q (w 0x84009800b03ee 0x32c04c87ba8077 0xec010800b0026 0xcf402880450072) (w 0x2c009833506f6 0xa401281070032 0x6b43b940138072 0x2c00e8121116a)) (q (w 0xee01281070042 0xec39d80a30819 0x1b041f7851f004e 0x2c1b6835306ae) (w 0x9408380290032 0xe4003801301b2 0x15942b740278042 0xee010801d0eaa))))) (q (q (q (q (w 0x5cc05c82130189 0xec08e812d0606 0x1804382825105be 0x9c1bd83170be6) (w 0xa408380190016 0x364009803309f6 0xee01280390042 0x16fc39d805f01e1)) (q (w 0x33c019806f0242 0x4c010803901b2 0xe3c023403d8076 0xa400c80cf007a) (w 0xe406c8025020e 0xee01d80130042 0x2c19a802706f5 0xec01281070032))) (q (q (w 0x2642cf40278072 0xec01080d90026 0x1174295403d8072 0x10540bd81c70482) (w 0xf41c784a505f6 0x13ec0588029004e 0xcd41bd833d0066 0x9408380190016)) (q (w 0x2fc04c81210092 0xe400980d90076 0x1d9c1a4400b8042 0x4dc10480a10af6) (w 0x14a421885208027 0x67c2ba40198a2a 0x11ec23881150936 0x8942f5852b06b2)))) (q (q (q (w 0x142444080ef043e 0x67c3d840218016 0x79c411879f0a56 0x1424294802109f6) (w 0x1e7a012c0a70032 0x14a427d81e7106a 0x9601280278a12 0x1224201402990e2)) (q (w 0x10142228385105a 0x67c2958417026e 0x94085852909ba 0x1b2013c0270052) (w 0x21ac26e803380c6 0x41c08580270052 0x8400c4025804a 0x208c015852a8043))) (q (q (w 0x84284852909f6 0x218c00940198032 0x4e0998019004a 0x1634030805f009d) (w 0x67c292852b07be 0x9443884dd000e 0x134200cc0130216 0x1ecc1c68123000a)) (q (w 0x2ec2bf81c702f6 0x13ec0588025000e 0xd6439e837e8043 0x9e005847b0332) (w 0x5cc39781490fc9 0x14ac0918225115a 0x21c40f380270f66 0x8429285090a52)))))) (q (q (q (q (q (w 0x41c1ca801909f6 0x4c087802510d6 0x11ec1ac81a48033 0x9400388708043) (w 0xa1c03a40078026 0xb643af806305aa 0x1c438886b020e 0xda2003c0130032)) (q (w 0x532009c2c90686 0x16c1ec40198946 0x11da012c10300b2 0x2b408140278016) (w 0xe623985048053 0x20402e403b903e 0x41c0d2403d805e 0x660188018808b))) (q (q (w 0xc6290800710b5 0x11e018802b0a85 0x1392024c02b0061 0x1b0407d404f864a) (w 0x2cc04b809d0d22 0x14608a83310012 0x49437480dd0201 0x13c02885050dee)) (q (w 0x44418b84850faa 0x87c2ca8221047e 0x13e29d851302de 0x5ec377855f0011) (w 0x141401a84e50662 0x207c0ef81eb03da 0xc41e3804f048a 0x1242898007008e)))) (q (q (q (w 0x1c41f083fa809f 0xbd413184b680a3 0x8fc0888713091a 0xe1c2fd85130442) (w 0x49a029c53b0a7e 0x14c122881f03d6 0x156c2fd801100a2 0x1df4027853f070e)) (q (w 0x11c00380490a76 0x105c1f2850c8023 0x1264256843c808f 0xa5412281eb07ea) (w 0x105c112845b0b66 0x1c29480470a52 0x4ec29140118022 0xac29040478a52))) (q (q (w 0x44003852b008e 0x12638c8166808f 0xca027c19f09ad 0x14642c85210226) (w 0x28412a83310029 0x56080805701fe 0x148c17280af01bd 0x14428a40538d7a)) (q (w 0x14a40f684dd00a6 0x8941a286710bd6 0x11c00880070a12 0x142442384fa8023) (w 0x2008c0470022 0x1f2c159828b006e 0x11e00385228003 0x1460f5841b0cc5))))) (q (q (q (q (w 0x81a019c0330a29 0xb2c20c834d05e6 0x14ac01983b30646 0x142429484dd033e) (w 0x43c0858109020e 0x11c018801110d6 0xc623c80268023 0xc429582711101)) (q (w 0x16c01440338022 0x2c401285088053 0xcc012c51509f6 0xbcc18e80408067) (w 0x21cc28a836b06d2 0x11e01980418a46 0x2029c7d711a1 0x95405580af01fa))) (q (q (w 0x14ac0988225068a 0x145428483c70062 0x195c1a040018a46 0x61c05581b3063a) (w 0x4c412a85fd06d2 0x21cc28a80010a4a 0x10ec02385090a46 0x9429080330022)) (q (w 0x960fa83c88003 0x62019c6b90b05 0x36006820b0152 0xaba00cc3290285) (w 0x11e02c8101006e 0x146428e85cb0e01 0x16e00582c280b3 0x120a030c00b06f9)))) (q (q (q (w 0x2c401406b8016 0x1be00587ee80db 0x18c2038c00b0539 0x2c36940738016) (w 0x10e005804280eb 0x181203cc00b0f2d 0x2c04240818016 0x216005825c8107)) (q (w 0x159a043c00b0589 0x2c2da40898016 0x1de00580768117 0x182005c00b0491) (w 0x11ec083800b0702 0x3600681008017 0x1a5c31481250079 0xf603f850d0c0e))) (q (q (w 0x3203fc0310021 0x884056848501ba 0x14cc01687e70866 0x142403f83c7009a) (w 0x454041400d90e2 0xf1c026852a805b 0x8aa026c50900fe 0x36a047c1070106)) (q (w 0x23c29582250106 0x41c008800d00fe 0x1fc295400d809a 0xfd4007839a809b) (w 0xbc29183f100ba 0x7841128103026a 0x7040e181810ce2 0x89433881e1006a))))))) (q (q (q (q (q (q (w 0x10ec1e382a7009a 0x40088509001a 0x3c0408010801f 0x3e008808110e2) (w 0x3ac2554007800e 0x10bc1eb824e805f 0x18642408009005e 0x1c05d866b073e)) (q (w 0x204000800f001a 0x1c0408871000e 0x360588178800f 0x3e2c1814909ed) (w 0x19ea017c0f50a11 0x4540104035844e 0x41c04184f08043 0x5542ca85ac80bb))) (q (q (w 0x77c0f284d900ee 0x42048c47d0a26 0x18a2047c877011e 0xbc04781830486) (w 0x41c04184f4805f 0xd9c17a841c8133 0x994324409d8b5e 0x27441c82d106d6)) (q (w 0xbbc113868d099a 0x27628580110876 0xf7c15380910079 0x143c289809d0022) (w 0xf603f802f000e 0x2c401e82e50a0d 0xd201ec02f0a1a 0x16c41e58607006e)))) (q (q (q (w 0xf7c01e83950712 0x10ec177868d098a 0x1c287802f0022 0xd6047807f0a26) (w 0x1c017843b02b9 0xde01a804d0022 0xfc40f0817d0c51 0xdc08788070a66)) (q (w 0x1c03f80110876 0xac01ec035005e 0x1842ae81c6809b 0xfc419e81a902fa) (w 0x8941ef845f115a 0x10ec23e809900ba 0xd401781bf0022 0x13401b8107007a))) (q (q (w 0xbe27d8007800e 0x68c23f869b0c35 0x14ac03e8049067e 0x218c28480630012) (w 0xbc00880310fb6 0xcc29540358a42 0xd403f85230a4a 0x7dc1cc403380c6)) (q (w 0x5d40a48184806b 0x1c29582250ce2 0x4401980310a12 0x29c017403380c6) (w 0x122019c033005f 0x137c004806308fe 0xcc27d807310c6 0x1ae440b4037800e))))) (q (q (q (q (w 0x774031806b04f2 0x21403a403d90c6 0x4840a8804982ea 0x18c359803d06e6) (w 0xdc4348011071e 0x1c01984fb10c6 0xbe0088081005e 0x41c16b802110d9)) (q (w 0x20401780008043 0x17c00b40018022 0xce0ee8255002f 0xcbc29381530281) (w 0x2cc04b847f0242 0x184408380330012 0x5bc01781f709da 0x13ec00880b5004a))) (q (q (w 0x9600084df000e 0x2841fe8547117d 0x76c0eb816d0762 0xe741c38123072e) (w 0x137c0fb802510d2 0xbc0ee861104aa 0x1c00084fb0022 0xd400b8008804b)) (q (w 0x5e26f81f70ab2 0x1564004837300a5 0x5c1c784df03ee 0xbc0ee861104aa) (w 0xe64000800709f6 0x13ec26f81f7004a 0x5e00880070002 0x124c036830500f1)))) (q (q (q (w 0x11f4041886d066a 0x440838017004b 0x734003800109f6 0x1c00084fb09be) (w 0x4408380250022 0x6003800109f6 0x1c941a040078402 0x215a008c5ff0556)) (q (w 0x150a00bc01903d6 0x1bea012c5390b06 0x14f429f85350b56 0x44282402f8a02) (w 0x160c28d83cf0bf6 0x1462008c019070e 0x46008853b068e 0x14bc29688070a91))) (q (q (w 0xd60c480008067 0x201bc18f0001 0x8bc000403d807e 0x1361168000807f) (w 0x2029c15b0001 0x84c000405d81a2 0x186107800080bf 0x2035c0e10001)) (q (w 0x86c000406d842e 0x1e610c800080e7 0x203ec2350001 0x854000407f843a) (w 0x216003814a8107 0x2047c0f30001 0x5640004091829e 0x26607b8000812f)))))) (q (q (q (q (q (w 0x204ec20d0001 0x84400040a18462 0x29e00385708147 0x2054c5990001) (w 0x64c00040ab8b42 0x2be3588000815b 0x2059c5170001 0xa4c00040b58dc6)) (q (w 0x2ee14c80008173 0x205fc70d0001 0xbb400040c38e6e 0x31e1858000818b) (w 0x2065c7a30001 0x165c00040cd8eda 0x3460038118819f 0x206bc5a30001))) (q (q (w 0x18f400040d987ba 0x376206800081b7 0x206fc4210001 0x1b2400040e18852) (w 0x3a635a800081cf 0x2075c46b0001 0x228c00040ed8952 0x3c6250800081df)) (q (w 0x2079c5bf0001 0x1c24340438086 0x3de183800081eb 0x207dc1ab0001) (w 0x81400040fd8472 0x42e11b80008207 0x2086c3f70001 0x135400041118656)))) (q (q (q (w 0x45636180008227 0x208cc8790001 0x22c000411b856a 0x47e1aa80008117) (w 0x2092c49d0001 0x12c000401d803a 0x1e00380c08097 0x2060c18b0001)) (q (w 0x15b4000412782ae 0x4ae03381748003 0x9a097c57f0489 0x5bc07380ef08ca) (w 0x4ce031804881cf 0x1d209ac0e70176 0x19c3ef801f803e 0x39c05d813500eb))) (q (q (w 0x17fc00b852881cf 0x4bc122882109f2 0x13ea00bc21f00fa 0x5c03c817b001a) (w 0x148a006c87101ce 0x18c0bb81230ab6 0x4340a4802f004a 0xd3a00bc16f001a)) (q (w 0x152c193829507be 0x1642fe85ff0032 0xf7c0684019804a 0x4401d8019034e) (w 0x43c017854b004a 0x4340a48033002e 0x1ca008c16f001a 0x14a400bc03b043e))))) (q (q (q (q (w 0x43c0b7810d005e 0x3600680110a42 0x37a008c21f048d 0x34008811b0e76) (w 0x14a2006c8710a52 0x4ac00440198022 0x23402a40258166 0xce00680d501fe)) (q (w 0x4141288057010d 0xc7c02980b10c02 0x35401984fb0a62 0x15c079400d801a) (w 0x3427b403b8202 0x21f4033801e801b 0x7e03680b500ba 0x30a01dc0d50075))) (q (q (w 0x95430040558b6e 0x14c40ee8611063e 0x2360d0851480b3 0x13ea05ac16f00aa) (w 0x1484006803300b2 0x15405d80c2801b 0x166018800c8067 0x148c292800f0a55)) (q (w 0x1640b7810d001f 0x14c01d80248177 0x12201dc0bb0152 0x13ec34b80570e76) (w 0x2e404881210152 0x1841c64049871e 0x124012801f0816 0x2a405d803b071e)))) (q (q (q (w 0x1254042400d801a 0xf7c19f83b5094e 0x4c2ff80470b06 0x14ac28a85230a4a) (w 0x13ea009c16f021a 0x4c428a401f8182 0x3400984fb0162 0x36290810f00b2)) (q (w 0x1482009c16f0065 0xc4007402590b6 0x35a007c16f0116 0x7c43a0403380c6) (w 0x225c04881710242 0x10400780248077 0x17fa007c8710a42 0x14c018804b0e62))) (q (q (w 0xe3c08840418086 0x34012800f0082 0x29c00e40418a42 0x10426f84ed0e22) (w 0x9444b800f011e 0x176404a400d801a 0x4c2c5810c801f 0x274184401382de)) (q (w 0x32020c037004b 0x13c12240478b16 0x1e4025c21f0093 0x46423d8041009f) (w 0x106048800d0026 0x13c212844b0e4d 0x4c020800508f6 0x1492020c091001a)))))))) (q (q (q (q (q (q (w 0x13e291852b0b06 0x4c02080598292 0x12c0394041801a 0xba030c00d0082) (w 0x340098061002e 0x4ca009c0410a52 0x25c03a8053012e 0xa427c401780a6)) (q (w 0x1ba405887b3000e 0x5c00984fb0d2e 0x14a40088072800f 0x3544024007800e) (w 0x1402003c0070023 0x32009c5030072 0x3c03640178056 0x5ec3ca84fa801f))) (q (q (w 0x13ec29480e90162 0x21ac03586428053 0x1c0298029005f 0xa401080588053) (w 0xc02010c00d000e 0x13da01cc07f02f6 0xddc03840218042 0x41c02287eb00ee)) (q (w 0x44c03a80088083 0xa41c7886b0082 0x8400680070152 0xc5c005804e8043) (w 0x13ec00680b1016e 0x14a2005c029000e 0x13ec00581490072 0x3e2005c021016a)))) (q (q (q (w 0x2c4044806f062e 0x46201cc86b09f6 0x18a2020c091013e 0x44c1c6817b022e) (w 0x1c27d800d0072 0x2c0148021071e 0x32003c00d0102 0x1c840ea400b8102)) (q (w 0xfc3c081210252 0x434029806d00fa 0x49406d806d02d6 0x10c0b780ef0902) (w 0x14c0038331054e 0x4940b785b88043 0xcc407980e901c2 0x148a014c053000e))) (q (q (w 0x21ac0158043002a 0x1540b780a70102 0x84003800d0662 0x1fa00ac02901aa) (w 0x11c054812500b2 0xa9c021801510c6 0x940474021800e 0x16741224025806a)) (q (w 0xa40cf81028053 0x32c10f81210252 0x3423d802500f2 0x360488015000e) (w 0x524006804f0221 0x360038015071e 0x84006808d01c1 0x360058007002a))))) (q (q (q (q (w 0x8600b801500b1 0x8406c840b0011 0x541c78007002e 0x13dc006c00d012e) (w 0x3a010c015011a 0x5c010808f036a 0x3400a838f000e 0x154c35740078016)) (q (w 0x3a4031808704a2 0x4c40f85288017 0x3e10f804b001b 0x13ac00682290a55) (w 0x3a400780788027 0x18c3e9400b8016 0x334090812d001f 0x21ac0698091000e))) (q (q (w 0xeaa005c00b01d2 0x964033805b03fe 0x34c00581190272 0x652005c0e9000e) (w 0xe940434015825a 0x3a400bc063032a 0x1c2408c80270226 0x1a5a005c0070016)) (q (w 0x13402040218fea 0x13ec01084ed004b 0x1c08c80790272 0x12401280128043) (w 0x840748079043e 0x42401284ea8027 0x1502009c0790026 0x14a40f387b30246)))) (q (q (q (w 0x13ec07480d3000e 0x2e0058013000a 0x3d2009c01900f1 0x14aa00cc53f00a2) (w 0x1ec00c83cb07be 0x14a40f380410c52 0x3a427d821f0292 0x13400082db070a)) (q (w 0x2c009807910d6 0x186408c400180fe 0x2e02980d3000e 0x4b402980d3001d) (w 0x2c04880370242 0x462005c0070002 0x14c069800706e2 0x4840968540801f))) (q (q (w 0x1c0078005006e 0x2c02980d30122 0x264020400b8002 0x6000800b007a) (w 0x2e07d81150241 0x2c039821f0019 0x1c370801f0002 0x284435400b8002)) (q (w 0x403981150242 0x400386e10016 0x4e406780088017 0x4059800702e6) (w 0xe8c04340018016 0x1f4a005c05302ee 0x15c0f387b30246 0x13ec29480b1020a)))))) (q (q (q (q (q (w 0x34c00080d5000e 0x155407f400d80a6 0x374057838c801f 0x41402b80a300d6) (w 0x13ec06a805f0162 0x340b4886b0002 0x160028642801b 0x5a4006802f0001)) (q (w 0x34c02981728003 0x1c000856b026e 0x92c231836e801b 0x3f407b810b0012) (w 0x3c4055812102ee 0xa9c06280ad004e 0x25c09b80910086 0x2407b81768027))) (q (q (w 0x15dc04b8013017a 0x1c0008137001a 0x29442184da8003 0x2a004c52109f6) (w 0x1c1d383af02e2 0x1aba006c05301a6 0x18c0054013862e 0x34128801308a6)) (q (w 0xdc03c81b90156 0x34c3ab81210232 0x244003800100a6 0x148443983688017) (w 0x3340058731001b 0xdc065802708fa 0x34c3ab81210232 0x244003800100a6)))) (q (q (q (w 0x34c38580068017 0xb4435401380a6 0x4c005810f0a42 0x354007400b8002) (w 0x3e003800b00be 0x8c04d801b0191 0x13b426f80a70f8a 0x9c23e800f020e)) (q (w 0x34c3ab81210016 0x400380530122 0x1b8401981208017 0x2c08a80070016) (w 0x4e12984fa801f 0x1cc410f84110a55 0x1fa00cc0010062 0x5ec009401b8016))) (q (q (w 0x1504091801b0027 0x3c003801f01a6 0x4e40b9400f8022 0x13b409385bc8023) (w 0x20a00dc02708fa 0x21ac09180ed0026 0x34c37084f70a82 0x2c008800f0036)) (q (w 0xcb2009c0070002 0x21aa00dc027014e 0x440078013014e 0x2c08a80070016) (w 0x2c008800f0036 0x1a005c0070002 0x15c004400f802a 0x2440a381770f8a))))) (q (q (q (w 0x9b404881210102 0xeec096800f04b6 0x244090882904a2 0x48439d80070002) (w 0x178422940098122 0x20a41dd872101c6 0x19403980ed0eae 0x1c0ba807f00ba)) (q (w 0x47c00080810032 0x2c003800900e6 0x3e00380090022 0x2040538019017d) (w 0x3c003811f0002 0x24002800b0012 0x47c00b4005801e 0x2c00280b9022a))) (q (q (w 0x1cc400680070002 0x47400e80810062 0x260058001000a 0xef2006c85d01d5) (w 0xba417e84fb03be 0x24049803d009a 0x2c0008005018e 0x24c006800301ca)) (q (w 0x400280c70012 0x1340de40038016 0x1a4001886b09be 0x2c0408005007a) (w 0xec0b940038002 0x4001813702ee 0xe 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h31 h32 h43 h45 h55 h56 h59 h61 h79 h95 h107 h109 h119 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u72 := (R (R (R Z3908 u8 8) u45 45) u109 109)
  have u15 := (R (R (R Z3971 u45 45) u79 79) u109 109)
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u87 := (R (R (R Z4024 u23 23) u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1447,(R (R (R Z2933 u59 59) u61 61) u185 185),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u1 Z423 1),Z1881,Z3317,(R u1 Z423 1)⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u98 Z2154 98),Z4045,(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨Z1247,Z2486,Z1247,Z1247⟩⟩,⟨⟨Z139,(R u32 Z1501 32),Z2992,Z139⟩,⟨Z512,(R u98 Z1944 98),Z3521,Z512⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u43 Z2230 43),(R (R Z4124 u45 45) u109 109),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1286 u81 81),Z2624,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1618 32),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u65 Z231 65)⟩,⟨(R Z590 u140 140),(R Z2008 u119 119),Z3756,(R Z590 u140 140)⟩,⟨(R u82 Z999 82),Z2342,Z4165,(R u82 Z999 82)⟩,⟨Z1343,(R (R Z2695 u114 114) u120 120),Z1343,Z1343⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),(R u34 Z1800 34),Z3214,(R u87 (R u72 Z332 72) 87)⟩,⟨Z650,(R u43 Z2067 43),Z3934,Z650⟩,⟨(R Z1074 u81 81),(R (R (R Z2430 u79 79) u107 107) u109 109),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u32 Z1395 32),(R u56 Z2756 56),(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2958,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z441 65),Z1905,Z3325,(R u65 Z441 65)⟩,⟨(R u32 (R u15 Z780 15) 32),(R u98 Z2163 98),(R (R Z4055 u45 45) u109 109),(R u32 (R u15 Z780 15) 32)⟩,⟨Z1262,(R (R (R Z2512 u17 17) u33 33) u50 50),Z1262,Z1262⟩⟩,⟨⟨(R u72 Z186 72),(R u32 Z1516 32),Z2998,(R u72 Z186 72)⟩,⟨(R u15 Z524 15),Z1962,Z3560,(R u15 Z524 15)⟩,⟨(R u87 Z948 87),Z2240,(R (R Z4131 u45 45) u109 109),(R u87 Z948 87)⟩,⟨(R u18 Z1303 18),(R (R Z2642 u119 119) u123 123),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1735 98),Z3112,(R u65 Z238 65)⟩,⟨Z612,Z2013,Z3847,Z612⟩,⟨Z1023,Z2348,Z1023,Z1023⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z2721 u55 55) u61 61) u181 181),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u72 Z383 72),(R u98 Z1827 98),Z3221,(R u72 Z383 72)⟩,⟨(R (R Z668 u79 79) u109 109),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3945,(R (R Z668 u79 79) u109 109)⟩,⟨(R u82 Z1119 82),(R (R (R Z2459 u47 47) u64 64) u176 176),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u32 Z1406 32),Z2788,(R u32 Z1406 32),(R u32 Z1406 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1481,(R Z2962 u123 123),(R u1 Z104 1)⟩,⟨(R u65 Z449 65),(R u34 Z1916 34),Z3488,(R u65 Z449 65)⟩,⟨(R u72 Z814 72),(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),Z4063,(R u72 Z814 72)⟩,⟨Z1268,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1268,Z1268⟩⟩,⟨⟨(R u1 Z206 1),Z1534,Z3010,(R u1 Z206 1)⟩,⟨(R u43 (R u15 Z531 15) 43),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3635,(R u43 (R u15 Z531 15) 43)⟩,⟨Z952,Z2266,Z4139,Z952⟩,⟨(R u82 Z1323 82),Z2647,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u72 Z287 72),Z1746,(R Z3120 u123 123),(R u72 Z287 72)⟩,⟨Z616,(R u56 Z2028 56),Z3866,Z616⟩,⟨(R u87 Z1052 87),Z2367,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z1375,Z2736,Z1375,Z1375⟩⟩,⟨⟨(R u72 Z401 72),(R u98 Z1837 98),(R Z3226 u125 125),(R u72 Z401 72)⟩,⟨Z718,(R u34 Z2122 34),Z3956,Z718⟩,⟨(R u87 Z1167 87),Z2465,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1424,(R (R Z2802 u114 114) u120 120),Z1424,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1496 u95 95) u125 125),Z2977,(R u65 Z127 65)⟩,⟨Z489,(R u98 Z1936 98),Z3495,Z489⟩,⟨(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50),(R u43 Z2224 43),Z4108,(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50)⟩,⟨Z1277,(R (R (R Z2616 u55 55) u59 59) u179 179),Z1277,Z1277⟩⟩,⟨⟨(R u65 Z221 65),Z1546,(R Z3017 u114 114),(R u65 Z221 65)⟩,⟨(R (R Z561 u79 79) u107 107),Z1999,Z3665,(R (R Z561 u79 79) u107 107)⟩,⟨(R u87 Z962 87),(R Z2271 u107 107),Z4156,(R u87 Z962 87)⟩,⟨(R u82 Z1332 82),Z2681,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u15 Z315 15),Z1791,(R (R (R Z3198 u61 61) u64 64) u190 190),(R u15 Z315 15)⟩,⟨(R u15 Z620 15),(R u72 Z2046 72),Z3924,(R u15 Z620 15)⟩,⟨(R u87 Z1063 87),Z2371,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2750 u119 119) u125 125),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z1852,(R u127 Z3291 127),(R (R u72 Z405 72) u88 88)⟩,⟨Z722,(R u98 Z2145 98),Z4038,Z722⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2482,(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨Z1436,(R u56 (R u24 Z2878 24) 56),Z1436,Z1436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1453,(R (R (R Z2934 u59 59) u61 61) u185 185),(R u65 Z24 65)⟩,⟨(R u1 Z424 1),Z1894,Z3318,(R u1 Z424 1)⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R u98 Z2157 98),Z4048,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨Z1248,Z2487,Z1248,Z1248⟩⟩,⟨⟨(R u72 Z172 72),(R u32 Z1503 32),Z2994,(R u72 Z172 72)⟩,⟨(R u15 Z513 15),(R u98 Z1948 98),Z3524,(R u15 Z513 15)⟩,⟨Z917,(R u43 Z2231 43),(R (R Z4127 u45 45) u109 109),Z917⟩,⟨Z1288,Z2630,Z1288,Z1288⟩⟩,⟨⟨(R u65 Z232 65),(R u32 (R u24 Z1623 24) 32),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u65 Z232 65)⟩,⟨Z595,(R Z2009 u119 119),Z3773,Z595⟩,⟨(R u82 Z1000 82),Z2343,Z4167,(R u82 Z1000 82)⟩,⟨Z1344,(R (R Z2696 u114 114) u120 120),Z1344,Z1344⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),(R u34 Z1801 34),Z3216,(R u87 (R u72 Z336 72) 87)⟩,⟨Z652,(R u43 Z2080 43),Z3938,Z652⟩,⟨(R u82 Z1107 82),Z2435,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1397,Z2761,Z1397,Z1397⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R Z2959 u123 123) u125 125),(R u1 Z89 1)⟩,⟨(R u65 Z443 65),(R u34 Z1906 34),Z3327,(R u65 Z443 65)⟩,⟨(R u32 (R u15 Z783 15) 32),Z2166,Z4056,(R u32 (R u15 Z783 15) 32)⟩,⟨Z1264,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1264,Z1264⟩⟩,⟨⟨Z187,(R Z1525 u22 22),Z3003,Z187⟩,⟨(R u43 (R u15 Z525 15) 43),Z1971,Z3602,(R u43 (R u15 Z525 15) 43)⟩,⟨(R u87 Z949 87),Z2261,(R (R Z4132 u45 45) u109 109),(R u87 Z949 87)⟩,⟨(R u18 Z1305 18),(R Z2643 u119 119),(R u18 Z1305 18),(R u18 Z1305 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1736 98),Z3113,(R u65 Z239 65)⟩,⟨Z613,(R u56 Z2014 56),Z3848,Z613⟩,⟨(R (R (R Z1044 u17 17) u22 22) u23 23),Z2349,(R (R (R Z1044 u17 17) u22 22) u23 23),(R (R (R Z1044 u17 17) u22 22) u23 23)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z2722 u55 55) u61 61) u181 181),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u72 Z386 72),(R u98 Z1828 98),Z3222,(R u72 Z386 72)⟩,⟨(R (R Z670 u79 79) u109 109),(R (R (R Z2116 u97 97) u107 107) u109 109),(R (R Z3951 u45 45) u109 109),(R (R Z670 u79 79) u109 109)⟩,⟨(R u82 Z1120 82),(R (R (R Z2460 u47 47) u64 64) u176 176),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u32 Z1407 32),Z2789,(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1490,(R (R Z2964 u123 123) u125 125),(R u65 Z115 65)⟩,⟨(R u65 Z450 65),(R u34 Z1917 34),Z3489,(R u65 Z450 65)⟩,⟨Z816,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z4064,Z816⟩,⟨Z1271,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1271,Z1271⟩⟩,⟨⟨(R u1 Z207 1),Z1535,(R Z3013 u114 114),(R u1 Z207 1)⟩,⟨Z541,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3637,Z541⟩,⟨Z953,Z2267,Z4140,Z953⟩,⟨(R u82 Z1325 82),(R u56 Z2652 56),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u72 Z288 72),(R u43 Z1751 43),(R Z3121 u123 123),(R u72 Z288 72)⟩,⟨Z617,Z2039,Z3868,Z617⟩,⟨(R u87 Z1053 87),Z2368,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1381,(R (R Z2747 u119 119) u125 125),Z1381,Z1381⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R u98 Z1838 98),(R Z3227 u125 125),(R (R u72 Z402 72) u88 88)⟩,⟨Z719,(R u34 Z2128 34),Z3959,Z719⟩,⟨(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),Z2466,(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119)⟩,⟨Z1428,(R (R Z2805 u114 114) u120 120),Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1497 u95 95) u125 125),Z2978,(R u65 Z128 65)⟩,⟨Z497,(R u98 Z1937 98),Z3496,Z497⟩,⟨(R u82 Z906 82),(R u43 Z2226 43),Z4109,(R u82 Z906 82)⟩,⟨Z1280,(R (R (R Z2619 u55 55) u59 59) u179 179),Z1280,Z1280⟩⟩,⟨⟨(R u65 Z225 65),(R Z1548 u96 96),Z3071,(R u65 Z225 65)⟩,⟨(R (R Z563 u79 79) u107 107),Z2002,Z3670,(R (R Z563 u79 79) u107 107)⟩,⟨Z963,(R Z2273 u107 107),Z4157,Z963⟩,⟨(R u82 Z1334 82),Z2682,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1794 u97 97) u107 107),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u15 Z318 15)⟩,⟨(R u15 Z621 15),(R u72 Z2052 72),Z3928,(R u15 Z621 15)⟩,⟨(R u87 Z1064 87),Z2374,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2752 u119 119) u125 125),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z406,Z1855,(R u127 Z3293 127),Z406⟩,⟨Z723,(R u98 Z2148 98),(R (R Z4040 u45 45) u109 109),Z723⟩,⟨Z1235,Z2483,Z1235,Z1235⟩,⟨Z1440,(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),Z1440,Z1440⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2947,(R u65 Z25 65)⟩,⟨(R u65 Z437 65),(R (R Z1900 u97 97) u109 109),Z3321,(R u65 Z437 65)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z2160 98),Z4049,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R Z1259 u17 17),Z2488,(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨(R u72 Z184 72),(R u32 Z1504 32),Z2995,(R u72 Z184 72)⟩,⟨(R u15 Z518 15),(R u98 Z1950 98),Z3553,(R u15 Z518 15)⟩,⟨Z937,(R u43 Z2233 43),(R (R Z4128 u45 45) u109 109),Z937⟩,⟨(R u18 Z1290 18),Z2636,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),Z3110,(R u65 Z233 65)⟩,⟨Z606,(R Z2010 u119 119),Z3774,Z606⟩,⟨(R u82 Z1011 82),Z2344,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2699 u114 114) u120 120),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u87 Z342 87),(R u34 Z1813 34),Z3218,(R u87 Z342 87)⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z2089 u33 33) u45 45),Z3939,(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z1108 82),Z2446,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u32 Z1400 32),(R u56 Z2767 56),(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1478,(R (R Z2960 u123 123) u125 125),(R u1 Z99 1)⟩,⟨(R u65 Z446 65),(R u34 Z1910 34),Z3328,(R u65 Z446 65)⟩,⟨(R u15 Z784 15),(R u43 Z2172 43),Z4059,(R u15 Z784 15)⟩,⟨Z1265,Z2525,Z1265,Z1265⟩⟩,⟨⟨(R Z191 u66 66),Z1532,Z3004,(R Z191 u66 66)⟩,⟨(R u15 Z529 15),(R (R (R Z1979 u47 47) u55 55) u167 167),Z3613,(R u15 Z529 15)⟩,⟨(R u87 Z950 87),Z2262,Z4135,(R u87 Z950 87)⟩,⟨(R u82 Z1316 82),(R (R Z2645 u119 119) u123 123),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u72 Z275 72),(R u98 Z1739 98),(R Z3118 u123 123),(R u72 Z275 72)⟩,⟨Z614,(R u56 Z2019 56),Z3849,Z614⟩,⟨(R (R (R Z1046 u17 17) u22 22) u23 23),(R Z2351 u45 45),(R (R (R Z1046 u17 17) u22 22) u23 23),(R (R (R Z1046 u17 17) u22 22) u23 23)⟩,⟨Z1369,(R (R (R Z2724 u55 55) u61 61) u181 181),Z1369,Z1369⟩⟩,⟨⟨(R u72 Z392 72),(R u98 Z1829 98),(R Z3224 u125 125),(R u72 Z392 72)⟩,⟨Z715,Z2117,Z3952,Z715⟩,⟨(R u82 Z1121 82),Z2462,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u32 Z1413 32),Z2799,(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1494 u95 95),Z2965,(R u65 Z125 65)⟩,⟨(R u65 Z452 65),(R u34 Z1922 34),Z3491,(R u65 Z452 65)⟩,⟨(R u72 Z818 72),(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),(R (R Z4104 u45 45) u109 109),(R u72 Z818 72)⟩,⟨Z1273,Z2594,Z1273,Z1273⟩⟩,⟨⟨(R u1 Z211 1),Z1536,(R Z3015 u114 114),(R u1 Z211 1)⟩,⟨Z546,Z1988,Z3639,Z546⟩,⟨(R u87 Z960 87),Z2268,Z4153,(R u87 Z960 87)⟩,⟨(R u82 Z1328 82),(R u56 Z2653 56),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u43 Z1763 43),(R Z3122 u123 123),(R Z298 u66 66)⟩,⟨Z618,(R u72 Z2041 72),Z3918,Z618⟩,⟨Z1057,Z2369,Z1057,Z1057⟩,⟨(R Z1388 u95 95),(R (R Z2748 u119 119) u125 125),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R u98 Z1839 98),(R u127 Z3251 127),(R (R u72 Z403 72) u88 88)⟩,⟨Z720,(R u34 Z2131 34),Z3960,Z720⟩,⟨(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),Z2470,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119)⟩,⟨Z1429,(R u56 (R u24 Z2872 24) 56),Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1499 u95 95) u125 125),(R Z2989 u50 50),(R u65 Z129 65)⟩,⟨Z498,(R u98 Z1942 98),Z3500,Z498⟩,⟨(R u82 Z907 82),(R u43 Z2228 43),Z4112,(R u82 Z907 82)⟩,⟨(R Z1282 u81 81),(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1552 u96 96),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u65 Z226 65)⟩,⟨(R (R Z564 u79 79) u107 107),(R Z2005 u119 119),Z3706,(R (R Z564 u79 79) u107 107)⟩,⟨(R Z967 u81 81),Z2329,Z4160,(R Z967 u81 81)⟩,⟨Z1337,Z2683,Z1337,Z1337⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z1796 u97 97) u107 107),(R (R (R Z3200 u61 61) u64 64) u190 190),(R (R Z323 u8 8) u23 23)⟩,⟨(R u15 Z630 15),(R u72 Z2055 72),(R (R Z3930 u45 45) u109 109),(R u15 Z630 15)⟩,⟨(R u87 Z1065 87),Z2375,(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2753,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z411 1),Z1868,(R u127 Z3296 127),(R u1 Z411 1)⟩,⟨(R u15 Z735 15),(R u98 Z2151 98),Z4041,(R u15 Z735 15)⟩,⟨Z1236,Z2484,Z1236,Z1236⟩,⟨(R Z1441 u96 96),Z2912,(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2948,(R u65 Z28 65)⟩,⟨(R u65 Z440 65),(R (R Z1903 u97 97) u109 109),Z3324,(R u65 Z440 65)⟩,⟨Z777,(R u98 Z2161 98),Z4053,Z777⟩,⟨(R Z1260 u17 17),Z2499,(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R u72 Z185 72),(R u32 Z1513 32),Z2997,(R u72 Z185 72)⟩,⟨(R u43 (R u15 Z519 15) 43),Z1958,Z3559,(R u43 (R u15 Z519 15) 43)⟩,⟨(R (R (R Z938 u17 17) u20 20) u23 23),Z2235,(R (R Z4130 u45 45) u109 109),(R (R (R Z938 u17 17) u20 20) u23 23)⟩,⟨(R u18 Z1293 18),(R (R Z2641 u119 119) u123 123),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z237 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3111,(R u65 Z237 65)⟩,⟨Z611,Z2011,Z3823,Z611⟩,⟨(R Z1021 u88 88),Z2345,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),Z2700,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u87 Z345 87),(R u98 Z1826 98),Z3220,(R u87 Z345 87)⟩,⟨(R (R Z667 u79 79) u109 109),Z2100,Z3944,(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z1109 82),(R (R (R Z2458 u47 47) u64 64) u176 176),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u32 Z1401 32),Z2787,(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1479,(R (R Z2961 u123 123) u125 125),(R u1 Z101 1)⟩,⟨(R u65 Z447 65),(R u34 Z1911 34),Z3385,(R u65 Z447 65)⟩,⟨(R u32 (R u15 Z787 15) 32),(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),Z4060,(R u32 (R u15 Z787 15) 32)⟩,⟨Z1267,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1267,Z1267⟩⟩,⟨⟨(R u1 Z205 1),Z1533,Z3007,(R u1 Z205 1)⟩,⟨(R u43 (R u15 Z530 15) 43),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3632,(R u43 (R u15 Z530 15) 43)⟩,⟨Z951,Z2265,Z4136,Z951⟩,⟨(R u82 Z1319 82),(R (R Z2646 u119 119) u123 123),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u72 Z276 72),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3119 u123 123),(R u72 Z276 72)⟩,⟨Z615,(R u56 Z2025 56),Z3854,Z615⟩,⟨(R u87 Z1051 87),(R Z2354 u45 45),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1370,(R (R (R Z2726 u55 55) u61 61) u181 181),Z1370,Z1370⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R u98 Z1836 98),(R Z3225 u125 125),(R (R u72 Z400 72) u88 88)⟩,⟨Z717,(R u34 Z2119 34),Z3955,Z717⟩,⟨(R Z1126 u88 88),Z2463,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z1423,(R (R Z2800 u114 114) u120 120),Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1495 u95 95) u125 125),Z2966,(R u65 Z126 65)⟩,⟨Z486,(R u98 Z1932 98),Z3493,Z486⟩,⟨(R u72 Z821 72),Z2223,Z4105,(R u72 Z821 72)⟩,⟨Z1274,(R (R (R Z2615 u55 55) u59 59) u179 179),Z1274,Z1274⟩⟩,⟨⟨(R u1 Z212 1),Z1545,(R Z3016 u114 114),(R u1 Z212 1)⟩,⟨(R (R Z560 u79 79) u107 107),Z1997,Z3641,(R (R Z560 u79 79) u107 107)⟩,⟨(R u87 Z961 87),Z2269,Z4155,(R u87 Z961 87)⟩,⟨(R u82 Z1329 82),(R u56 Z2664 56),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z300,Z1778,Z3177,Z300⟩,⟨(R u15 Z619 15),Z2042,Z3923,(R u15 Z619 15)⟩,⟨Z1058,Z2370,Z1058,Z1058⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2749 u119 119),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z1850,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),(R (R u72 Z404 72) u88 88)⟩,⟨Z721,(R u34 Z2134 34),Z4034,Z721⟩,⟨(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),Z2472,(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119)⟩,⟨Z1430,(R u56 (R u24 Z2875 24) 56),Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1500,(R Z2990 u50 50),(R u65 Z130 65)⟩,⟨(R Z509 u66 66),(R u98 Z1943 98),Z3517,(R Z509 u66 66)⟩,⟨(R u82 Z910 82),(R u43 Z2229 43),Z4113,(R u82 Z910 82)⟩,⟨(R Z1285 u81 81),Z2623,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u65 Z227 65),(R u32 (R u24 Z1617 24) 32),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u65 Z227 65)⟩,⟨(R Z588 u140 140),(R Z2007 u119 119),Z3745,(R Z588 u140 140)⟩,⟨(R u82 Z998 82),Z2341,Z4161,(R u82 Z998 82)⟩,⟨Z1341,Z2693,Z1341,Z1341⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),(R (R Z1798 u97 97) u107 107),(R (R (R Z3201 u61 61) u64 64) u190 190),(R u87 (R u72 Z329 72) 87)⟩,⟨(R u15 Z632 15),Z2064,Z3931,(R u15 Z632 15)⟩,⟨Z1069,(R u127 Z2416 127),Z1069,Z1069⟩,⟨Z1394,(R u56 Z2755 56),Z1394,Z1394⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1877 u33 33) u45 45),(R (R Z3316 u96 96) u120 120),(R u1 Z420 1)⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u98 Z2152 98),Z4044,(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨Z1239,Z2485,Z1239,Z1239⟩,⟨(R Z1446 u96 96),Z2922,(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
