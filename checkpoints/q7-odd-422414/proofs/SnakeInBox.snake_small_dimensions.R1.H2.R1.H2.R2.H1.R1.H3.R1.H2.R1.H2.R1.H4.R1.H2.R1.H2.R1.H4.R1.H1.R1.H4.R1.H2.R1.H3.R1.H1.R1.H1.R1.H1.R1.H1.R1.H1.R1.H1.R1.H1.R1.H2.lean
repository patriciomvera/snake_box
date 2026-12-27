import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2451797 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 123159127523406) (lf 141838208024582) (lf 141838208024582)) (lf 1417387) (lf 62127843434513) (lf 1108019665060905138)) (node (lf 113809185431691) (lf 1499191) (lf 136904298930377) (lf 139104060407996)) (node (lf 7969822190145161576596) (lf 103366643761306) (lf 778319) (lf 3506497)) (node (lf 53330676293661) (lf 7047159881) (lf 1080992019110232232) (lf 3416479))) (node (node (node (lf 11208417415) (lf 126458467762266) (lf 11208417415) (lf 11208417415)) (lf 1417361) (lf 123709085524113) (lf 139104664576181)) (node (lf 14027071633) (lf 1107986675685179542) (lf 122610379350171) (lf 3293449)) (node (lf 120409073885339) (lf 106115557187765) (lf 123710025113761) (lf 3211609)) (node (lf 1008911880453030032) (lf 58829979607051) (lf 129758144315562) (lf 119856431841296))) (node (node (node (lf 5033287691) (lf 131957099724906) (lf 5033287691) (lf 5033287691)) (lf 63225610002451) (lf 133055135768722) (lf 2039929)) (node (lf 7748434236364146507923) (lf 136901614297269) (lf 68725987057755) (lf 3490079)) (node (lf 121506840682645) (lf 7084401006900703232156) (lf 1892455) (lf 3424615)) (node (lf 15503646887) (lf 5436448781) (lf 139104127639725) (lf 136349643374616))) (node (node (lf 9887797121270329483274) (lf 1089973376486105234) (lf 14564368533) (lf 1121531562716496056)) (node (lf 10256632912558071889926) (lf 9150418326558640242840) (lf 139103053766813) (lf 3408183)) (node (lf 1288081172622131214) (lf 1745101) (lf 62129454243913) (lf 3539313)) (node (lf 1342104577746755594) (lf 12322848423588720623630) (lf 16175145169) (lf 1523770)))) (node (node (node (node (lf 9799024774) (lf 133054732320846) (lf 9799024774) (lf 9799024774)) (lf 1548461) (lf 62128917192777) (lf 2007157)) (node (lf 13892706443) (lf 1396146674501828646) (lf 1117015867454554312) (lf 2015454)) (node (lf 1269787) (lf 35738222026797) (lf 123160269373646) (lf 3195205)) (node (lf 106113677893785) (lf 13490512009) (lf 59930565173323) (lf 3383707))) (node (node (node (lf 1122313) (lf 138553095848026) (lf 1122313) (lf 1122313)) (lf 1974441) (lf 8855446076609906933904) (lf 139104664330421)) (node (lf 5570224147) (lf 35737953558569) (lf 122610245066955) (lf 3457297)) (node (lf 981870491076804746) (lf 103916399665309) (lf 123709622460577) (lf 3473755)) (node (lf 1482921) (lf 129207314784459) (lf 68727060930667) (lf 131951059927056))) (node (node (node (lf 9597722763) (lf 133057014022256) (lf 9597722763) (lf 9597722763)) (lf 100617462112403) (lf 7852433491) (lf 1693419988130267192)) (node (lf 99516071190675) (lf 101717107875993) (lf 53332555767837) (lf 3260709)) (node (lf 6936696433977169445004) (lf 1441187618913452064) (lf 1612345298024710182) (lf 3391851)) (node (lf 1384489) (lf 14832738507) (lf 1080994218401956012) (lf 113260167282716))) (node (node (lf 112710479126669) (lf 7852204085) (lf 1777753) (lf 68726792364093)) (node (lf 100065692762246) (lf 33539064422427) (lf 123709890863261) (lf 3359035)) (node (lf 2214830097) (lf 1468216364308684806) (lf 66528037642281) (lf 3277173)) (node (lf 15772000427) (lf 122609439694991) (lf 1666395641519816754) (lf 138550948364346)))) (node (node (node (node (lf 4764852231) (lf 1835104) (lf 4764852231) (lf 4764852231)) (lf 15906349229) (lf 123709085573325) (lf 68727329415221)) (node (lf 10035389081661512728584) (lf 101717107957927) (lf 52233044189267) (lf 3293443)) (node (lf 3959644179) (lf 33539064438813) (lf 12986944728738600517664) (lf 3162439)) (node (lf 123708011454621) (lf 14564270217) (lf 1630362445917274154) (lf 3506559))) (node (node (node (lf 110511187370119) (lf 133055940280416) (lf 110511187370119) (lf 110511187370119)) (lf 12953428113) (lf 63228026183699) (lf 1135043461982617780)) (node (lf 12013707411) (lf 66524279136297) (lf 999920078253867210) (lf 3293463)) (node (lf 85837127663781805736280084) (lf 139100906021021) (lf 1013431976446263456) (lf 3375457)) (node (lf 56628540153895) (lf 129207314768011) (lf 68727060930637) (lf 85772107743256))) (node (node (node (lf 10403045515) (lf 138554706460786) (lf 10403045515) (lf 10403045515)) (lf 133602810945683) (lf 7852499029) (lf 136905641238745)) (node (lf 810733705035423890) (lf 136902151184565) (lf 123709890978005) (lf 3162411)) (node (lf 8117414155484147122316) (lf 175926222979104) (lf 135805189808295) (lf 3342701)) (node (lf 15637749927) (lf 15906513101) (lf 1657386792527921232) (lf 128653330300956))) (node (node (lf 1140973579) (lf 16443154611) (lf 66526963769417) (lf 1711436585126035516)) (node (lf 119307280507029) (lf 1414162721943142426) (lf 8265136760400524181660) (lf 3506491)) (node (lf 4362346521) (lf 127007486173319) (lf 132506789404841) (lf 3408249)) (node (lf 15772115115) (lf 999913480378728590) (lf 135806129692851) (lf 123158187999296)))) (node (node (node (node (lf 13355786375) (lf 1982578) (lf 13355786375) (lf 13355786375)) (lf 1368207) (lf 123709085573265) (lf 139104933028083)) (node (lf 114908697043081) (lf 100617327796375) (lf 12765570287955624935450) (lf 3482023)) (node (lf 6107389979) (lf 35738221912093) (lf 123710025212113) (lf 3457359)) (node (lf 123708011454609) (lf 50033081294923) (lf 130307900137643) (lf 102264245534736))) (node (node (node (lf 900812294115631238) (lf 131956831289446) (lf 900812294115631238) (lf 900812294115631238)) (lf 1080969475229286544) (lf 120410819158163) (lf 16577880295)) (node (lf 14161207443) (lf 66524816023577) (lf 999919527894007962) (lf 3359007)) (node (lf 86322065875085) (lf 139101174472877) (lf 133606435250403) (lf 3490145)) (node (lf 15503532199) (lf 5436448843) (lf 139104396091627) (lf 123155503644696))) (node (node (lf 13624369291) (lf 133603213598867) (lf 16443416787) (lf 1121531563521933528)) (node (lf 1677910023) (lf 136902151184537) (lf 139103053766869) (lf 3277107)) (node (lf 6375563287) (lf 106115490054304) (lf 1108013067185733798) (lf 3441009)) (node (lf 15637881001) (lf 8707854109071898132620) (lf 1657386792527921232) (lf 138548935098396))) (node (node (lf 5301723147) (lf 12685058197) (lf 12691900403601361141784) (lf 139104127525053)) (node (lf 119307817394325) (lf 102816351084699) (lf 6510338127) (lf 3375425)) (node (lf 6510092321) (lf 5973286983) (lf 136905372803273) (lf 3187075)) (node (lf 1417261) (lf 53331750412365) (lf 135805995344051) (lf 133053792796736))))) (node (node (node (node (node (lf 1138823) (lf 126457662455886) (lf 1138823) (lf 1138823)) (lf 12684992683) (lf 62128917192781) (lf 9076897096180008894642)) (node (lf 9731956871) (lf 31339772796967) (lf 123709622395033) (lf 1139544861982818492)) (node (lf 7969822186296669536392) (lf 102816283967642) (lf 15101321435) (lf 3522881)) (node (lf 53328528744465) (lf 14027399367) (lf 1117020816129196200) (lf 3441021))) (node (node (node (lf 13355901063) (lf 128657491050586) (lf 13355901063) (lf 13355901063)) (lf 1974445) (lf 132506252353681) (lf 139104933028053)) (node (lf 7674566190327676371080) (lf 1107986125593821334) (lf 121510733439179) (lf 3178765)) (node (lf 120409073868947) (lf 106115557187757) (lf 123709890961617) (lf 3293529)) (node (lf 368681) (lf 12175256455500821782538) (lf 1062978719843958954) (lf 123154966773776))) (node (node (node (lf 2885902347) (lf 133056611369066) (lf 2885902347) (lf 2885902347)) (lf 11289668611578937106450) (lf 133055538421906) (lf 66528306077785)) (node (lf 1220629) (lf 106115288719529) (lf 53332555816989) (lf 3522847)) (node (lf 103914654638221) (lf 9298010295745849426076) (lf 57731273482279) (lf 3457383)) (node (lf 15503515783) (lf 7315628109) (lf 130307900154029) (lf 138548666662936))) (node (node (lf 86321394720907) (lf 1089973376620322962) (lf 16443482325) (lf 1121530463204868280)) (node (lf 100615582834835) (lf 9150449853405299277976) (lf 139103322218709) (lf 3424567)) (node (lf 1288081172219478030) (lf 14228750536) (lf 62129454243881) (lf 3359091)) (node (lf 1342130966025822218) (lf 12322848423588720590862) (lf 132506990739664) (lf 119859250413626)))) (node (node (node (node (lf 1105927) (lf 136353267253326) (lf 1105927) (lf 1105927)) (lf 1417357) (lf 53331750363153) (lf 68727597867123)) (node (lf 13892706439) (lf 1396146674501828630) (lf 1008925627771322520) (lf 3162371)) (node (lf 3959660571) (lf 35738222026781) (lf 1843297) (lf 3260741)) (node (lf 123705863938201) (lf 14564335817) (lf 58830516477995) (lf 3408255))) (node (node (node (lf 9740205152083657170950) (lf 126458870415456) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1581201) (lf 8855446076609772716176) (lf 1135043461982863540)) (node (lf 5570453523) (lf 35737953558553) (lf 122610245066907) (lf 3522833)) (node (lf 981886983751221386) (lf 139100906021045) (lf 1013431976714764496) (lf 3490139)) (node (lf 1482925) (lf 129207314800843) (lf 62129722712141) (lf 133050571571216))) (node (node (node (lf 10403029131) (lf 136355548954736) (lf 10403029131) (lf 10403029131)) (lf 133602945179827) (lf 5704933397) (lf 1693419988130136120)) (node (lf 99516339626131) (lf 136901614297257) (lf 68725987057741) (lf 3309861)) (node (lf 8117288054694580748428) (lf 175926223011896) (lf 128108608413863) (lf 3457387)) (node (lf 1384615) (lf 15906480331) (lf 1135037413930401964) (lf 1277980))) (node (node (lf 918828891648401546) (lf 12416622771) (lf 66526963769429) (lf 1711436585663037532)) (node (lf 1253401) (lf 1414163272303001642) (lf 139103322218653) (lf 3391803)) (node (lf 4362346525) (lf 1468229558448218118) (lf 13282196226605859799080) (lf 3342709)) (node (lf 102815948431499) (lf 122609439662223) (lf 1666395641519685682) (lf 113262583201856)))) (node (node (node (node (lf 2617434119) (lf 1884262) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 123709085573321) (lf 68727597867093)) (node (lf 10035389081661512712200) (lf 101717107957911) (lf 51133398278219) (lf 3326211)) (node (lf 6107127827) (lf 68723570860077) (lf 12986944728738600452128) (lf 3211591)) (node (lf 106113677861009) (lf 15638012041) (lf 1630361895557480490) (lf 3539327))) (node (node (node (lf 92919001391241) (lf 136354475212896) (lf 92919001391241) (lf 92919001391241)) (lf 16174817453) (lf 1522266157712302098) (lf 16712130803)) (node (lf 14161191059) (lf 66524279136281) (lf 999920078253867162) (lf 3391773)) (node (lf 85837127663781805736280076) (lf 106115557138589) (lf 1013430876934635680) (lf 3408225)) (node (lf 56628540137479) (lf 981897982156300426) (lf 68727060930605) (lf 105563317338136))) (node (node (node (lf 11476787339) (lf 138555109113976) (lf 11476787339) (lf 11476787339)) (lf 102816619585683) (lf 7852433429) (lf 136905641238713)) (node (lf 954862087250813074) (lf 136901614280857) (lf 123709890977997) (lf 3244331)) (node (lf 8117414157133615890572) (lf 12953559225) (lf 1108013067185963206) (lf 3285391)) (node (lf 1515689) (lf 14027432077) (lf 202317723697256) (lf 131951865233436))) (node (node (lf 1140973575) (lf 12685090997) (lf 53332287234073) (lf 139104664527069)) (node (lf 101715631349911) (lf 103916399648939) (lf 9298154428528259072156) (lf 3522875)) (node (lf 6509830169) (lf 113263121064070) (lf 136904835915977) (lf 3424633)) (node (lf 15771984011) (lf 999913480378695822) (lf 134706483716275) (lf 126456722931776)))) (node (node (node (node (lf 10134610055) (lf 2031736) (lf 10134610055) (lf 10134610055)) (lf 11476983951) (lf 132506252353741) (lf 136905641320661)) (node (lf 14026940557) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3514795)) (node (lf 102814874558611) (lf 68723839311917) (lf 123710025212065) (lf 3490127)) (node (lf 864779649611399312) (lf 58829979623499) (lf 129207851638955) (lf 105562780467216))) (node (node (node (lf 1006739467) (lf 133056342933606) (lf 1006739467) (lf 1006739467)) (lf 1466419) (lf 133604958691475) (lf 16577880247)) (node (lf 12013756563) (lf 66524279021593) (lf 1810525) (lf 3408159)) (node (lf 103914386186389) (lf 139101174472861) (lf 15705358563) (lf 3514795)) (node (lf 100616656707719) (lf 6241755211) (lf 132507057873101) (lf 126454038577176))) (node (node (lf 13624500363) (lf 837769598330101906) (lf 14295916693) (lf 1121531563521933496)) (node (lf 3691192343) (lf 136901614182553) (lf 121510733455517) (lf 3309875)) (node (lf 1288047087359016974) (lf 178126521466952) (lf 1108012517094375590) (lf 3457393)) (node (lf 1400875) (lf 1695823) (lf 132507057856721) (lf 1490998))) (node (node (lf 5301723143) (lf 16443220149) (lf 136904298930389) (lf 139104597410012)) (node (lf 119309428007061) (lf 846779546229620890) (lf 794719) (lf 3408193)) (node (lf 53328528777241) (lf 7047028807) (lf 136905372803241) (lf 3219847)) (node (lf 4094009387) (lf 53331750412361) (lf 133605898215603) (lf 136352327729216))))) (node (node (node (node (node (lf 1204359) (lf 128656685744206) (lf 1204359) (lf 1204359)) (lf 11611234445) (lf 53331750395921) (lf 1099011914909499570)) (node (lf 113809185431687) (lf 31339772796951) (lf 136904298930329) (lf 3129438)) (node (lf 7969822190145161576584) (lf 1548349) (lf 15101321423) (lf 3547567)) (node (lf 53330676293657) (lf 14564270279) (lf 1117024664621220008) (lf 3539325))) (node (node (node (lf 13356032135) (lf 131956025983066) (lf 13356032135) (lf 13356032135)) (lf 1581225) (lf 8855378520966094717072) (lf 139104933028021)) (node (lf 1204243) (lf 1515577) (lf 121510733439131) (lf 3244303)) (node (lf 120409073868939) (lf 106115557187741) (lf 123709890961569) (lf 3359067)) (node (lf 160532187676712) (lf 120410416455883) (lf 129207784521898) (lf 126453501706256))) (node (node (node (lf 5033385995) (lf 136355146301546) (lf 5033385995) (lf 5033385995)) (lf 11289920813158069854226) (lf 5973385299) (lf 66527500640313)) (node (lf 10182981059645284720658) (lf 106115288719513) (lf 68725718605853) (lf 3178789)) (node (lf 121506572181645) (lf 9298023808193998979228) (lf 1612345848116297798) (lf 3342697)) (node (lf 127005875298439) (lf 7315496973) (lf 139104396091597) (lf 102265050841116))) (node (node (lf 95118293049483) (lf 1482805) (lf 14832803989) (lf 2072701)) (node (lf 100615582834823) (lf 1531963) (lf 123709890928797) (lf 3473719)) (node (lf 1318945) (lf 1630279) (lf 66527500755017) (lf 3391859)) (node (lf 12550774955) (lf 12322848423038629232654) (lf 1990771) (lf 123157785346106)))) (node (node (node (node (lf 1543626759) (lf 138552290541646) (lf 1543626759) (lf 1543626759)) (lf 1941677) (lf 62127843385361) (lf 66528306159701)) (node (lf 1187857) (lf 1396146674501730326) (lf 1117012018828214424) (lf 3187075)) (node (lf 6107144219) (lf 68723839311931) (lf 53332555800657) (lf 3293509)) (node (lf 106113677893777) (lf 15638077641) (lf 1630362445917470794) (lf 3441023))) (node (node (node (lf 84122371432583) (lf 128657893703776) (lf 84122371432583) (lf 84122371432583)) (lf 1974465) (lf 1728595) (lf 1117027414004367540)) (node (lf 10134659219) (lf 66524816023607) (lf 122610245001371) (lf 3277077)) (node (lf 1286173) (lf 103916399599773) (lf 1013431976714764448) (lf 3539291)) (node (lf 12081004712) (lf 120410416439435) (lf 62129722712109) (lf 136349106503696))) (node (node (node (lf 11476770955) (lf 138554572243056) (lf 11476770955) (lf 11476770955)) (lf 102816485367955) (lf 6241853525) (lf 1693419987324829752)) (node (lf 99516339658901) (lf 136901614297241) (lf 53332555702301) (lf 3326245)) (node (lf 8117414157133615939732) (lf 1441187618913452064) (lf 135805190037671) (lf 3539307)) (node (lf 12416524455) (lf 13758980237) (lf 1135039063399170220) (lf 119857237147676))) (node (node (lf 918828892453707914) (lf 12685058227) (lf 53332287332377) (lf 1711436585663037500)) (node (lf 48932092846103) (lf 1414163272303001626) (lf 139103053717661) (lf 3440955)) (node (lf 6509830173) (lf 127007486189767) (lf 136905372803303) (lf 3252619)) (node (lf 129205167038635) (lf 999913480378728646) (lf 1666395090623021106) (lf 1572928)))) (node (node (node (node (lf 4765048839) (lf 1917034) (lf 4765048839) (lf 4765048839)) (lf 1400999) (lf 132505178595529) (lf 68727597867061)) (node (lf 79724190736521) (lf 135802102669491) (lf 12765570287955625001034) (lf 3350935)) (node (lf 3959644171) (lf 68723570860061) (lf 12986944728738332016672) (lf 3342663)) (node (lf 123705863905425) (lf 8560262142083443769480) (lf 130307900334283) (lf 83572547584016))) (node (node (node (lf 110511187435657) (lf 138553498501216) (lf 110511187435657) (lf 110511187435657)) (lf 12953395345) (lf 1522279351851835410) (lf 16712130791)) (node (lf 10403111059) (lf 66524816023605) (lf 999920078253801626) (lf 3490077)) (node (lf 103914654638235) (lf 139101174472885) (lf 1859683) (lf 3440993)) (node (lf 1324114368224616454) (lf 1053955576194228362) (lf 13429788191944845393964) (lf 113259898847256))) (node (node (lf 13624270987) (lf 133603213631667) (lf 14564368595) (lf 136905641107641)) (node (lf 954862087519248530) (lf 106115288604825) (lf 139103322218715) (lf 3309867)) (node (lf 2214813719) (lf 12953559201) (lf 1108013067185963174) (lf 3375473)) (node (lf 1384585) (lf 15906611405) (lf 202317723697232) (lf 133051376877596))) (node (node (lf 43431850270727) (lf 12416622741) (lf 66526963769369) (lf 139104664527037)) (node (lf 119307817394327) (lf 103916399648923) (lf 1826911) (lf 3277117)) (node (lf 4362346513) (lf 126457260597382) (lf 136904835915945) (lf 3449251)) (node (lf 129205167022219) (lf 999912930287337614) (lf 134706483585203) (lf 128655746220096)))) (node (node (node (node (lf 11208351879) (lf 2064508) (lf 11208351879) (lf 11208351879)) (lf 11409866894) (lf 123709085556881) (lf 136905641320629)) (node (lf 10805715081) (lf 1107986675685277862) (lf 122610379350227) (lf 3547567)) (node (lf 120407060603027) (lf 68723839311901) (lf 123710025179345) (lf 3162451)) (node (lf 1008894837687255184) (lf 58829979639883) (lf 129758144512202) (lf 113259361976336))) (node (node (node (lf 1812062219) (lf 136354877866086) (lf 1812062219) (lf 1812062219)) (lf 63225878454323) (lf 133605361344659) (lf 16577781943)) (node (lf 14161240211) (lf 106115288719541) (lf 53332555817045) (lf 3440927)) (node (lf 121506572230805) (lf 139100905971869) (lf 16242229475) (lf 3539297)) (node (lf 127005875314855) (lf 5167996941) (lf 132507057873069) (lf 131951596797976))) (node (node (lf 7453250302387237781643) (lf 1089973376620331187) (lf 14832836821) (lf 1121531563521802424)) (node (lf 3691175955) (lf 7084382990303170461848) (lf 139103053766861) (lf 3326259)) (node (lf 1288081172622163990) (lf 1679561) (lf 1908841) (lf 3482023)) (node (lf 58827831877675) (lf 44535523106831) (lf 16175177961) (lf 105565599039546))) (node (node (lf 9961593089371192508422) (lf 16443154581) (lf 123709622493337) (lf 139104597409980)) (node (lf 6789122479188201341064) (lf 103366643826858) (lf 6376087631) (lf 3440961)) (node (lf 35736342732817) (lf 5973352521) (lf 132506789159081) (lf 3375485)) (node (lf 7315234859) (lf 62128917192783) (lf 1108019665061036242) (lf 138551351017536))))) (node (node (node (node (node (lf 1204363) (lf 131955220676686) (lf 1204363) (lf 1204363)) (lf 15906218155) (lf 62127843418129) (lf 1108019114164240562)) (node (lf 13892722831) (lf 31339772698647) (lf 136903761928345) (lf 2023647)) (node (lf 7969822190145161560200) (lf 35738222026805) (lf 14967070927) (lf 3178821)) (node (lf 88521223381137) (lf 15638012103) (lf 1925227) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 136354072559706) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1384593) (lf 8855446076609906966672) (lf 136905641074869)) (node (lf 1543675923) (lf 35737953558581) (lf 121510733373595) (lf 3375377)) (node (lf 837755303000948874) (lf 139101174472891) (lf 123709890896033) (lf 3391835)) (node (lf 1417385) (lf 129206509478091) (lf 1941613) (lf 128652524994576))) (node (node (node (lf 5033517067) (lf 138554169589866) (lf 5033517067) (lf 5033517067)) (lf 102816619602099) (lf 6241820755) (lf 1693419988130267224)) (node (lf 86321931657363) (lf 136902151184567) (lf 68725987057749) (lf 3227941)) (node (lf 121508719730829) (lf 1581121) (lf 1612345848116297766) (lf 3359083)) (node (lf 1035927981128999046) (lf 14027432139) (lf 139104396091565) (lf 105563585773596))) (node (node (lf 95118293082253) (lf 3557187605) (lf 9003002018649834406036) (lf 68727329366077)) (node (lf 83573018345606) (lf 33539064487979) (lf 139103322218701) (lf 3522871)) (node (lf 2214830105) (lf 56630151012359) (lf 66527500754985) (lf 3424627)) (node (lf 11611234443) (lf 114912858300615) (lf 1666395641519816786) (lf 131953878499386)))) (node (node (node (node (lf 2617368583) (lf 1785946) (lf 2617368583) (lf 2617368583)) (lf 12684992653) (lf 62128917192721) (lf 68727329415253)) (node (lf 44531361898509) (lf 1396146124410372118) (lf 1794139) (lf 3227907)) (node (lf 50031738724379) (lf 68723570860085) (lf 12986944728738600517712) (lf 3342661)) (node (lf 123705863938193) (lf 15638143177) (lf 1630362445917470762) (lf 3473791))) (node (node (node (lf 92919001325703) (lf 131956428636256) (lf 92919001325703) (lf 92919001325703)) (lf 1974417) (lf 63228026200147) (lf 1135041812513849524)) (node (lf 10403094675) (lf 31339772715033) (lf 120410684874907) (lf 3162391)) (node (lf 33537051025421) (lf 139100906021037) (lf 1013431976714698912) (lf 3318163)) (node (lf 1368103) (lf 129206509461643) (lf 68726792478765) (lf 138548129792016))) (node (node (node (lf 13624254603) (lf 136355683172466) (lf 13624254603) (lf 13624254603)) (lf 133603213615283) (lf 5973385237) (lf 136905775554777)) (node (lf 117108525703317) (lf 106115288703129) (lf 68725987057693) (lf 3309863)) (node (lf 8117414157133615939724) (lf 175926223011872) (lf 127008828350631) (lf 3244397)) (node (lf 11342766217) (lf 14832771277) (lf 1974385) (lf 123155772080156))) (node (node (lf 1171471) (lf 12148170901) (lf 66526426865689) (lf 1711436585662906428)) (node (lf 88520954929301) (lf 1414163272302936090) (lf 139103053652125) (lf 3473723)) (node (lf 2214797329) (lf 113812943986823) (lf 132506789404873) (lf 3375481)) (node (lf 12550758539) (lf 936862535504150670) (lf 135806129692883) (lf 119859653066816)))) (node (node (node (node (lf 11208302727) (lf 1966192) (lf 11208302727) (lf 11208302727)) (lf 1400975) (lf 132506252353743) (lf 13724936103172250435636)) (node (lf 9731940489) (lf 101717107859607) (lf 12765570287955625000986) (lf 3449251)) (node (lf 6107127819) (lf 68723839311925) (lf 123710025212121) (lf 3342667)) (node (lf 123708011454617) (lf 1663051) (lf 130307900334251) (lf 85771570872336))) (node (node (node (lf 110512261243017) (lf 128658296356966) (lf 110512261243017) (lf 110512261243017)) (lf 16174620817) (lf 133605361361107) (lf 16712130743)) (node (lf 12013723795) (lf 66524816023593) (lf 990912328639266970) (lf 3522845)) (node (lf 121506840682651) (lf 106115557073053) (lf 63229100089443) (lf 3473761)) (node (lf 12282306727) (lf 1053962173263995018) (lf 13429788193594314162220) (lf 1245208))) (node (node (lf 11476885643) (lf 133602945163411) (lf 14832804051) (lf 136904835801273)) (node (lf 1237015) (lf 136902151184553) (lf 123709890977949) (lf 3326251)) (node (lf 6375612439) (lf 12953526433) (lf 1044962122311188646) (lf 3408241)) (node (lf 1908905) (lf 15906480269) (lf 202317723664464) (lf 136349911810076))) (node (node (lf 5301739535) (lf 16443187381) (lf 66526426767385) (lf 139104664395965)) (node (lf 119307280507017) (lf 103916399583387) (lf 6510338139) (lf 3350935)) (node (lf 6509830161) (lf 1646665) (lf 128108608430249) (lf 3473785)) (node (lf 1053944578930204810) (lf 1712209) (lf 135805995344083) (lf 131954281152576)))) (node (node (node (node (lf 13355835527) (lf 123159932829786) (lf 13355835527) (lf 13355835527)) (lf 1581229) (lf 132506252353737) (lf 139104664576213)) (node (lf 14026940553) (lf 1107986675685277846) (lf 122610379350219) (lf 3383707)) (node (lf 102814874558603) (lf 95509714816837451367415836) (lf 123710025179297) (lf 3277139)) (node (lf 1008911880453062800) (lf 50033081278475) (lf 129758144512170) (lf 1179664))) (node (node (node (lf 2885804043) (lf 138553901154406) (lf 2885804043) (lf 2885804043)) (lf 63225878470707) (lf 119860996235410) (lf 1117028513516142774)) (node (lf 14161436819) (lf 101717107974297) (lf 53332555817037) (lf 3473695)) (node (lf 121506572230797) (lf 139100905906333) (lf 16242262243) (lf 3359079)) (node (lf 12282290311) (lf 7315529805) (lf 139104127639757) (lf 133051108442136))) (node (node (lf 42333143965709) (lf 1089971177462849682) (lf 16443449557) (lf 9187586568371679461560)) (node (lf 3691175943) (lf 9150449853405433594024) (lf 121510733389981) (lf 3359031)) (node (lf 1288081172622163982) (lf 1745097) (lf 66528037642343) (lf 3506545)) (node (lf 58827831861259) (lf 12322848423588720623686) (lf 16175177937) (lf 113262180548666))) (node (node (lf 9731956875) (lf 9002857885867424759956) (lf 136903762026649) (lf 139104597278908)) (node (lf 7969714099905612644488) (lf 103366643826842) (lf 778331) (lf 3473729)) (node (lf 53328528777233) (lf 7047094345) (lf 136904835670185) (lf 3391869)) (node (lf 7315365933) (lf 53331750412305) (lf 1108019665061036210) (lf 1687630))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc242ac38b06c5 0x1cfa42bc3f50706 0x1e2435c473f8f12 0x57442cc6f90d73) (w 0x20ac2af883290b7 0x217e23a87ba90bb 0x1ef2430c7890df1 0x218e425882f08ea)) (q (w 0x1c0a432c11902b9 0x219e1a887038d3a 0x217e41e885f1055 0x1b041a8869b0e01) (w 0x21ae3ba877290d3 0x1dd43ac486d8dfa 0x14e42a9486f8ee6 0x1dcc3ba873490e3))) (q (q (w 0x21ce32585150e6b 0x5e443ac4fb0a29 0x21e62af864690ef 0x1a1243dc6b90e61) (w 0x192a43ec69f0f0e 0x1cc23b9c6970ee6 0x1e243c3487f8f12 0x1a14441c7311103)) (q (w 0x1ba2443c515110b 0x103c3d248898f12 0x1cbc365488b9072 0x22361ad81a50e1a) (w 0x15243a1c6990e85 0xa8c0e6829e911f 0x2206440876e9123 0x225643c88938d0a)))) (q (q (q (w 0x161244bc3ab0961 0xf1c42a489983a2 0x1d5244ec3f31137 0x1a74361489f8f12) (w 0x1b1c3b6874e9143 0x8722dac1a50b6a 0x76c180474f83e2 0x3940df82a09147)) (q (w 0x229e12a82fc914b 0x1e4a3c8c7910d09 0x1b0c454c6850d3a 0x22ae06b829e8d87) (w 0xfd2456c11902bd 0x5d43d1489d913a 0x19142eb48af82f2 0x1d541a885150c8b))) (q (q (w 0x22458c6f90e62 0xc341a548b384b2 0x22de13b8630916b 0x157c326886f0ba5) (w 0x9ac12d48b98b52 0x22f644486f89177 0x226a45fc5b90bc5 0x12cc296852f08aa)) (q (w 0x155244dc503096a 0x186430048c18382 0xd3c42c81609187 0x1ff419287e8918b) (w 0x231e16781ac8fd3 0x1ab635687530e15 0x1fa419d83310fb9 0x1f7620b85308e17))))) (q (q (q (q (w 0x1df23f4c33105fd 0xb2407e48c98d3e 0x233639d87389197 0x234628988cf8e02) (w 0x14c2469c75d0e31 0x1cec38d48d5883e 0x1a5e34b86e28e37 0x1bea371c87b0a25)) (q (w 0x1c9246bc77f0f02 0x1a6c37847258f12 0x1bae3c086ea91b3 0x2246cc8d90e55) (w 0xd3a46dc11b023e 0x1ab406248d191a2 0x104c1b140c586b6 0x14c427384e30d5b))) (q (q (w 0x134c35648dd8a5a 0x1e363c686848d5b 0xd8c27384110a5d 0x141446e848308fa) (w 0x22a645486e691bf 0x238627384e306c5 0x203a463c2d5118d 0x237c3ff48e389fa)) (q (w 0x239e152810291cb 0x1ffa474c41106c5 0x1e2436f48eb8a02 0x21b6436864a91db) (w 0xa34477c8ed0df1 0x23ce34b86bc91e3 0x1fb43ed82ad1035 0x137626e836291eb)))) (q (q (q (w 0x1b0247bc7810efd 0x8940d6469b8d36 0x8243f083210d83 0x23ee10f81ac91f3) (w 0x1c1c1ad48fd844a 0x69434a86cc91ff 0x1b3631d86888d2b 0x24480c0510439)) (q (w 0xc0417e80bb0522 0x186432e490383ca 0xbfc02b82fc920b 0x233e467834e920f) (w 0x1682484c1ef0011 0x18642ff490b83e2 0x243e29c859e921b 0x1c9a488c5050d11))) (q (q (w 0x186432c49138f02 0x15b440949158c66 0x9b414e4917902e 0x203a48cc1c111fa) (w 0xeb4258491b89fe 0x247e0e08558923b 0x16c490c1c10439 0x2241f983f106ea)) (q (w 0xd3c43087869247 0x218618e87878d0a 0xc02492c1ef0439 0x352480c1ef1202) (w 0x249e0578465027a 0x20b2494c4fb1021 0x9bc06a492b8a6e 0x24be3618160925b)))))) (q (q (q (q (q (w 0x24c6190824705f9 0x24ce0718253053d 0x175c49ac6990eb5 0x20d4262881e926f) (w 0xf442e649398f9e 0xd7c1b0842a9277 0x24fe3c48746927b 0x21bc32649418ede)) (q (w 0xdc41f949438ba2 0x1a7c37482ee928b 0x1ba63ba87668d3f 0xf1c1db47678dda) (w 0x1d1a4a3c3f307ea 0x227e2e98747913e 0x1e243b149498b1e 0x12e41e483b48f13))) (q (q (w 0x235c1a6494b8966 0x24fc3be494d8cde 0x1e243aa494f8b1a 0x1d8e464876292a3) (w 0x8fc18a85e90cde 0x254e31c88189193 0x157c4a149559026 0x9cc17f49438b52)) (q (w 0x23dc3b8495784d6 0x256e45e82ec92b3 0x74c0d6495d869a 0x25863bc868a92bf) (w 0x258e0d280010d8a 0x1d924b2c4750c95 0xe4401c47658f02 0x206c31a881292cf)))) (q (q (q (w 0x25ae319881892d3 0x18ec40c496d9036 0x24b8c7db12df 0xdd2345c68d0d16) (w 0x8fc4b6468d8706 0x25ce146828f0566 0xfca4bac8f70ead 0x182c2f549778046)) (q (w 0xfd434683f092f3 0x25ee10081f68d1b 0xab43e0497d843a 0x22f417747c18556) (w 0x1bca45ec30d069a 0x182c337469d8d3a 0x259615989648de7 0x25fe02b80590b49))) (q (q (w 0x16924c0c3ab07e9 0x19324c1c05300aa 0x16e42cf49858abe 0x1a6634c86fe930f) (w 0x8724c4c6090cf5 0x25724c5c1af03b6 0x1a643ad495d8616 0x1824182867e8d33)) (q (w 0x263e20785d6931b 0x16e433d49918abe 0x18d4319853c9327 0x18ec31e853c932b) (w 0x137626c84dc932f 0xa2a4ccc45f0c59 0x169c4c4499b91de 0x12ca4cec5e71313))))) (q (q (q (q (w 0x1d743a5499f8246 0x83410486808e97 0x268e02b821c9343 0x8fc17649a592fa) (w 0x1d263c08748934f 0xfca4d4c4590881 0x177c2e449ab882a 0x25a429b896c8bbf)) (q (w 0x26be2d38680935b 0x1a024d8c69d05d5 0x1de438e49b388c6 0xd6c219871d8e0e) (w 0x26de305880c936b 0x14c4356c4d10d59 0x14aa4dcc6870a5a 0x149c25a49bb882e))) (q (q (w 0x19c24dec68707e2 0xacc3fd49bf8b52 0x270e2d485d49383 0xd8a3a0c7750e81) (w 0x11741b1477589a6 0x271e26984b0938b 0x160a4e4c1ab0471 0x272e2f1858383ae)) (q (w 0xd8a4e6c4f50d11 0x16843fa49cf8902 0x198413b862e93a3 0x9b41a049d38cb2) (w 0x1fcc29b87f493ab 0x26764ce858c93af 0x196432e81d90b01 0x276e0f9821c93b3)))) (q (q (q (w 0x16424a7c94f0ce1 0x104c47449dd8e96 0x277e20b83ec91d3 0x1c1a4f0c7550ba9) (w 0x1c1e1ad800112c2 0x19dc4b0c27b0c61 0x279620f836293c7 0x123429883cf0a59)) (q (w 0x1ffa4f3c35d06c2 0x95418148e391c6 0x14bc1c5852c93d3 0x27b622f867a93d7) (w 0x27be407810f0f95 0x1452467c8cf0a21 0x1cec3af49f1881e 0x95431d82a28ebf))) (q (q (w 0x27d623185fc93e7 0xfb2482c6331209 0x135433f49f78756 0x19640ec865c93f3) (w 0xa2c477835093f7 0x57443d851091df 0x2ec17a812693fb 0x280612a860693ff)) (q (w 0x1aea501c249053d 0x22043254a058f02 0x281e30588818d0a 0x1e2a504c8850a21) (w 0x1a1424a8a0b9226 0xe641cf8706941b 0xe7e18e834c8733 0x172a436c86d0699))))))) (q (q (q (q (q (q (w 0x16a42c64a0f87aa 0x277e28289de9423 0x1c9a509c18906b1 0x12644328727940a) (w 0x1e3c3424a058232 0x196a50ac75d0f1f 0x11f41b14a178c6a 0xae41a84a198906)) (q (w 0x273e23d89ce9437 0x126220dc41b13c9 0x283a4f2c39d021a 0xbf2507c5e3041a) (w 0x145250ec27104f6 0x42c0ae487b90f6 0x28862608498943f 0xfc2511c1cb0439))) (q (q (w 0x1ce2512c05900a2 0x9542ff47398ebe 0x289e0b2834c8ebf 0x1c62454c8a90515) (w 0x572514c3e5142a 0x23cc1454a2b8d86 0x1dc49748f382ba 0x21ee43d815c945b)) (q (w 0x28221fdc3fb0a29 0x1e2c3424a2f8976 0x1dfe3bf87810f17 0x19aa518c4cf1411) (w 0x13045044a338efe 0x28de1928a12946b 0x1b7a387c70f06b5 0x235c33846df90fe)))) (q (q (q (w 0x28e60cb88de90ff 0x1d6a2edc5db0cb1 0x654298475b942a 0x28ee34e8792942b) (w 0xe7a51ec68505e2 0x1b9a51fc73d0e06 0xfdc2e846e78e0a 0xfc400f83ec9483)) (q (w 0x143e442850e9487 0x290a522c2cd0cb9 0x65c1ac4a47882e 0xfb452183749493) (w 0x9401182a09497 0x293e1ba83ee949b 0x29461ea83d10a55 0xa82529c55f0a89))) (q (q (w 0x7343304a5583a6 0x17fa52bc5750aaa 0xdca52cc61d0496 0xdca52dc3b30006) (w 0x154c52ec555004a 0x29861b8855a94bf 0x22662a988990ab5 0x1962531c11905dd)) (q (w 0x186433d4a658ada 0x23a41d38a4a94cf 0xea44e34a6986c6 0x29ae0e88580938f) (w 0x18243374a6d8cc2 0x29c608c849894df 0x1a12386c70d06b5 0x9c43184a7389fe))))) (q (q (q (q (w 0x191a53ac5fd0c0e 0x1afc0af4a778e6a 0xd6a38cc7190eba 0x1cec395471d8e3a) (w 0x29e609284b88e57 0x144251dca3b0d09 0x16c1d94a3f947e 0xbb253dc59f0b3a)) (q (w 0x138c33d4a3b9476 0x29cc441851294fb 0x221428948838982 0x175a539c4bb110b) (w 0x282c24b4a7f87ee 0x11742984a0b8d0a 0x140c3444a818a5e 0x26ee28289ba9507))) (q (q (w 0x178a542c6390d11 0x1dc0af4a878ada 0x2a2e15583509513 0x2a3614f80210539) (w 0x24b2547c2c70cb9 0x18f448f492d8162 0x280631d8a00923f 0x29924f1c46313c5)) (q (w 0x141c48e4a658c6a 0x219627f8864923b 0x2882523c505148d 0x141c44b4a2189ee) (w 0x237628288dc912f 0x246252bc63514ad 0x13dc51a435386a6 0x21ee27d887a9233)))) (q (q (q (w 0x2192441c4fb1105 0x1a440004a3582de 0x1a4e34980008d23 0x692000c68f0001) (w 0x1b1c0d2468f8d8a 0x1b1e36481a48d8b 0xd6a0d2c6cb0349 0x1e4c342435b8e12)) (q (w 0x1ace3c086b28d0b 0x1ad2354c75d0d51 0x1c1435546b58e76 0x1ade38286b68d57) (w 0x1aba364c7790e21 0x1de436846af8ef2 0xd6e3bd835a8d97 0x1b12000c76d0001))) (q (q (w 0x1d4c36346c58eda 0x1a8639786a08d8f 0x1c8a358c72f0d61 0x1cbc34846d18e5e) (w 0x1c16397870c8d23 0x1b7236bc6f70dad 0x1bdc34946dd8dee 0x177e1e885de8d27)) (q (w 0x28121a9c63d06a5 0xc49146f789fe 0x1c3637582ec8e13 0x272c2e5c20d0b95) (w 0x1c8e49a85d28e23 0x244c3c5472f8f1e 0x1d4e1ce8a0c8e77 0x1d7621f80bf0bfd)))))) (q (q (q (q (q (w 0x15962b285671119 0x17522b3c87d0df1 0x1a642ea475b8eb6 0x1de61d28a4a8edb) (w 0xa2a386c70d0d75 0x115c4fa477b8dce 0x17fc22c86068f03 0xfb402a83b68f27)) (q (w 0x172c2f1492387e6 0x19fc10885c893eb 0x1a52506ca7d140b 0x186c5324a7d8636) (w 0x2a4e26289e49523 0xa8254ac0b9087d 0x63c2974a97838a 0x19b254cc4e9083a))) (q (q (w 0x159c1a84a9b92ea 0x2a7e37c834e953b 0xf82550c42d0c01 0x1c6603b84010e32) (w 0x1d6a551c3270d01 0x10b42594aa58b52 0x2a4623d8a90954f 0x1d603a836707c5)) (q (w 0x1a22554c4310731 0x159c1a64aab8c6a 0x179c2c4866a955b 0xfca24ac8f7092a) (w 0xedc02a800306ea 0x2abe22c867e8b13 0x1732479c23f11e5 0x2ace2d28ab1840e)))) (q (q (q (w 0x8ec4554ab58b3a 0x2ade31e86889157 0x14dc43c89411421 0xe408149418c16) (w 0x2aee3618a889573 0x16c62d985b11119 0x188c502ca050cf5 0x10b41cb84b0957b)) (q (w 0x2ad61d58ab4957f 0x175a560c30d0f0d 0x1a02561c3510d32 0x9ec3164ac584f6) (w 0x42411d82fe958f 0x53c05780d29593 0x2b1c3404acb82a6 0x6044674ac78cf6))) (q (q (w 0x10d638e8434959b 0x143a008c01106d5 0x13bc1b1436b87fa 0x11744f644ed89da) (w 0x175a4f6cac70a1f 0x16a43354acf8ad2 0xe1c1c185e295a3 0xf8400883de95a7)) (q (w 0x18e429c8a748023 0x2b5629c859c94eb 0x69256bc6210bfd 0xf2c1da4ad9856e) (w 0x179c055843295b7 0xea42ce4add8bd2 0x157c2eb4adf8b76 0xf0c1dd858c95c3))))) (q (q (q (q (w 0xf0e38e8adc8777 0x12d238ec60b15a1 0x1552568c1250762 0x2b3256ec55b070e) (w 0xf2453d4acd8616 0x572571c53915aa 0xe3c45f4ae58dc6 0xacc14548bf8716)) (q (w 0x2ba608f830095cf 0x1102575c6f906a1 0x271c576c4b5017a 0x140c1b084d30752) (w 0x2bbe20d852e938f 0x21c2578c38f13e9 0xadc1a548718c72 0x19bc30a86130b62))) (q (q (w 0x7b42e6434b8ce2 0xc02579c5a50b3a 0x15bc4fa4af583da 0x2bb42584af786ba) (w 0x2b1a57cc3cb15db 0xed425a4afb8b8a 0x18ec12a829c95fb 0x41c05680d495ff)) (q (w 0x26341a64b01820a 0x136c1b1498d9102 0xf5455844db89be 0x267226fc59d0b4a) (w 0x12cc25a842d072e 0xa841358260933b 0x16ec2ce4ab18546 0x2c162b985529607)))) (q (q (q (w 0x154e2a9838514bd 0x11fe243847f06c5 0x215622e83cf10a9 0xd3a52fc5bb0bc5) (w 0xb0432d4b07861a 0xcbc3404b098c4a 0xcac33f4b0b8b82 0x2ec12f4b0d8c4a)) (q (w 0x274a587c2fd0602 0x782588c35f071a 0x179a365c68f0d96 0x1972589c78d0dd2) (w 0x91c17f4b158582 0x9ec3174b178652 0x16040d4862e9633 0x2aa62178aa89637))) (q (q (w 0x2c5252fc41b14bd 0x181a58ec6330c3a 0xe2c57b4b1f887a 0x2c8e108867e9643) (w 0x572592c5a70cf9 0x39454b4b2781b6 0x2ca61e78362952f 0x1802595c25505fd)) (q (w 0x17f2596c61d049e 0xd84576475d8eba 0x2bb226fcab509be 0x1602597c89708aa) (w 0xe145254b3183ae 0x115444b4b3387da 0x2cde1d28aec966b 0x2ce61af862313b1)))))))) (q (q (q (q (q (q (q (w 0x225a59dc5c10cf9 0xd8a59ec46308b2 0xd8459b4abd957a 0x137e1d584de967f) (w 0xfc25a0c7390ba9 0x117459a4b4380a6 0x2c0e1d38b02966b 0x1c4a39ac7350a21)) (q (w 0xd7c278471386b6 0x2d1e19382fc968b 0xd625a4c55d0ba5 0xb1c1ac4b4b831a) (w 0x2d3e1e489c4969b 0x17f25a8c38707d9 0x48c25c4b538c36 0xf2c2f14b55887a))) (q (q (w 0x10542bc89f496af 0x143c1b14b5986c6 0x172a287c5b9117e 0x2d5c4fa45cb8796) (w 0x172e2e589ca96af 0x90a449c8930c99 0x1ce428a46d98db2 0xdc41fa4b5b8ba2)) (q (w 0x29860e28a6096bb 0x2d7e0e283710ab1 0x2bea53bca770a29 0xb6c3304afb86c2) (w 0x2c125b0c6350aea 0x141c3444b0586da 0x2d961e8836296c7 0x175a5b3c3610b91)))) (q (q (q (w 0x1ce620789f10e72 0x248a5b4c8d905dd 0x22fc4914b6b870a 0x1c3a45fc35d070a) (w 0x2442121c2430dba 0x189432e46dd8c72 0x2dbe312867e96db 0x18125b8c6210cfd)) (q (w 0x11025b9ca850a76 0x10444e74b75817e 0x2de6106867c96ef 0x196c5bdc45f0c5d) (w 0x2dfe31b868896fb 0x2e062078b4113e1 0x185630a86130b61 0x175a087c10f092d))) (q (q (w 0x19825c1c9350aba 0x2e40044b858c6e 0x7bc1804b878042 0x28fe2678a3e9713) (w 0x16925c5c1f10605 0x159c45a4b8d8a72 0x25262d48948971f 0x270a5c8c3150ce1)) (q (w 0x4543494b938d32 0xc5c1a64b958222 0x9a43374b97856a 0xd8a134c317069a) (w 0x16da5ccc4e909ca 0x130c56645b7877e 0xc0413683029737 0x21f41858a9e973b))))) (q (q (q (q (w 0x2e860908300973f 0x2e8e22f84550bf9 0x1724fbc50713ed 0x7c4180405d83e6) (w 0x2e9e29c8ba2974b 0x10fa5d4c08907e9 0x71c10e4bab88aa 0x18e45d34bad9446)) (q (w 0x2ebe012821c974f 0x1dd25d8c3ab165d 0x2f4258477588ba 0x297c4e74bb3896a) (w 0x6e42aa447b88f6 0x117422a84b294bf 0x115454a4bb58d0e 0x14ec302863e952b))) (q (q (w 0x167c1e583b2976f 0x10642974bb98b4a 0xd625dec6871777 0xbfa5dfc333059e) (w 0x2a6450c4bc184b2 0x2f1608d814c9787 0x6b25e3c33306b1 0xcde19b8bc98666)) (q (w 0x71a065c0cb1789 0x7440e34bc58aa2 0x2b5429c8ab29797 0x2f361c783629567) (w 0x2f3e127861d0bfd 0x2f4618080bb05f9 0x57a4e5c3d51395 0x18b25e9c10d09fe)))) (q (q (q (w 0x12ca5eac5ef08b2 0x2bc42e54bd789ba 0x274c58d89d897b3 0x25464a885d093a7) (w 0xd1258dc41507d9 0x23ba5edc20904da 0x23c41a848ef8556 0x2f7e05b800897bb)) (q (w 0x12e425a84571651 0x17f4138825a9653 0x23c41a64be18c0e 0x2e4e5c98b0691e3) (w 0x23c25f1c1c10541 0xbfc3f048f18f82 0x2f725f2c305061a 0x5f41a74be78556))) (q (q (w 0x103c3cf417d8616 0xc2c27087ca97d3 0x2fb61b2854897d7 0xfd41f883831651) (w 0x19f41ea84f097df 0x14dc2f344f18cfe 0x182454d85d297e3 0x2a6e330865d0aba)) (q (w 0x151a389c71306d1 0xf3c2154bf38aba 0x2fd611f82888857 0x2c625fbc2710cf9) (w 0x8442e64b198cee 0x7400f855a97f3 0x2fee3058648803f 0x29e422084570969)))))) (q (q (q (q (q (w 0x2ff610685c894f3 0x25643364bff8cfa 0x300622b844092b3 0xfca4d5c36f1355) (w 0x300e20a89f5070e 0xd7c26c8aaf17ad 0x2abe27288e889b3 0x13d42968b770a5d)) (q (w 0xe1c1ba4c059252 0x30262d4866c980f 0x17a2605c38506e9 0x15e42f14c0d8a6e) (w 0x22ec5e6865a8af3 0x168c179825a979b 0x19ec33e83c904da 0x12a43444c0f8b7e))) (q (q (w 0x1a2424e867e9823 0x22ec60885a505e6 0xd8c1c7875d0cb6 0x17fc2fe80bf181e) (w 0x303e3198ba30c32 0x304e2e0832f0cf9 0x27ec45d826b035a 0x17f405f8c0f0cba)) (q (w 0x303e31986190bfe 0x30562cf83cb0b49 0x96a60bc4010bad 0xe3c2c081a903e2) (w 0x18cc2ff85fd017e 0x2d6e1fe8b5a9833 0x306e3f881770f35 0xe3c1b18c191829)))) (q (q (q (w 0x2a0a60cc6331746 0x7b42d14a838c66 0x122c16d81ad0b86 0x168e135835d0752) (w 0x2a0c2d18c1115e5 0x196c45d8ba3181e 0x17fc2fe80bf1832 0x18cc5d1875d0c66)) (q (w 0x1c8e39187368b47 0x1c8c541c4cf0a21 0x245c5ad880d0f92 0x3f40b2855d1022) (w 0x70c2ad80230032 0x9bc0a881f30012 0x15d424581ad04da 0xf5c2e1835d0cae))) (q (q (w 0x2acc2d285530b4e 0x1274281850715aa 0x13d43ae84a90956 0x2fc6078541150a) (w 0x2e8c23485ff0bfa 0x196a00cc5a30c66 0x6b41b1857f03a6 0x2f342d28bcf03da)) (q (w 0x1a243ae8adf0952 0x17f405f8ba30032 0x167a00cc6330bfe 0x8342cf44a98b7a) (w 0x6b42d1c1ed0aa7 0x197445d89fb04d6 0x17f400c85ff017e 0x22bc60d40198c66))))) (q (q (q (q (w 0x195e1fe83e08b7b 0x30542cf8bf90601 0xc344d886848e47 0x78434886d4915f) (w 0x169c25d8aa283c3 0x19f4231862c9177 0x192256fc6811363 0x7940d6495992b2)) (q (w 0x6fc07282a295e7 0x17fc3c988b696b7 0x2f361ff8512916f 0xbfa39ac7350c95) (w 0x12e25fcc3030406 0x18f42ad4c11817e 0x306e56e83729833 0xa542cf821105f9))) (q (q (w 0x156a14ac1ed132e 0x9cc17e4c1d8a72 0x17044d88b0a983f 0xcbc58749b1865e) (w 0x308e22b843e9843 0x19ea4d9c9b30c59 0x17042cf4b239646 0x8241804c2583d2)) (q (w 0x9ac60f4c2783ca 0x18ae4d9862a983f 0x26ce1ff840f100d 0x30a626084c30fb1) (w 0x1ec2615c1bf0439 0xf7a616c7d708ea 0xf4c0a943df873a 0x20a21e9c4e90a5e)))) (q (q (q (w 0x30a661487cd099e 0x1eaa404c9b71011 0x19f23d5c7af0c16 0xc841ac49b78c32) (w 0x30c61ea85c8985f 0x307c33f867d03e2 0xcac17e4c3384ee 0x30de0f88bb8986b)) (q (w 0x2eda61cc1f10b49 0x18245504c3b8c72 0xd741af84f29543 0x24e66148938987b) (w 0x18040f886390a75 0x2f0405e8bd10c0a 0x19f4618867e987f 0x14b2620c2771863))) (q (q (w 0x310e32584bb08d2 0x30ce1908c3306b1 0x1814622c4a51845 0x3126281843e988f) (w 0x107620e842106c5 0x29aa625c1e90951 0x313632d865d071e 0x18bc22f835f14d9)) (q (w 0xd742144a6d989a 0x15c17f4427884e 0x10a6138827b143a 0x174a627c3fd0a25) (w 0x17cc29e4c518abe 0x2e861988ba098a7 0x2bde1af841b15ed 0x264e2dc8ac51325))))))) (q (q (q (q (q (q (w 0xe743c8871b07c1 0xcac33e4ac589fa 0x106c2954c558c4a 0x31661658b8498af) (w 0x126262dc5b90cf9 0x4842594c5d873a 0xe3c1c2887098bf 0x318e2ba855498c3)) (q (w 0x31961b98005087d 0x1a02633c2a104b5 0x15cc1b14c698976 0x31b61d583f098d7) (w 0x141420c808707e1 0x6141558a9c98df 0x14dc447878e830b 0x31c61c68584911f))) (q (q (w 0x1eda639c2c71709 0x98263ac81108ea 0x31de13885f5017e 0x160263cc2990439) (w 0x109263dc38d0bc2 0x206a63ec35f06c2 0xe744234c7f98ea 0x320e138829c9903)) (q (w 0x982642c7630cd9 0x986150829d016e 0x12c643c3d700d5 0x32260a681530d02) (w 0x322e1ae8a1911a9 0x215a601c35d1805 0x181a646c35d076e 0x59c5934c8f8c66)))) (q (q (q (w 0xb6616c8a48964f 0x31fa648c21b0605 0x6b2649c4690cc2 0x7bc5ef4c958372) (w 0x28725efc2ff0602 0x26bc2ea4c9783e2 0xf4c50c4c998976 0x8ce11981ac87a7)) (q (w 0x6b2027c04f00d9 0x135c44d4235846a 0x327606681069937 0x234264fc62906c5) (w 0x3272468c30b0302 0x41a650c47f05a6 0x8342ef4ca38726 0x2c662318b188bbf))) (q (q (w 0x2c12584c6371611 0x6245df4b058c6a 0x2f160128bc4977f 0x29c2486c6331219) (w 0xca40654a7189fe 0x105620a85788197 0x27922bcc637151d 0x140454449e589fa)) (q (w 0x2a3e27e8a929513 0x22fa27fc4ff1159 0x13ec3c848bf8716 0x26c60d589b09527) (w 0x29a2619c1ab1865 0xd743bc4a698a0a 0x1c6628087188ef3 0x2f3a5f7c50717dd))))) (q (q (q (q (w 0x13e432b4bcf8c66 0x313e27c8c4e8caf 0x2e6a12cc259187d 0x141c3bc4b9b89ee) (w 0xdae27c836a8ef3 0x137a3a9c4fd0ea5 0x81c2e444df8a0e 0x1e4c31885fe987f)) (q (w 0xc0028126994b 0x18e429c8a5c994f 0x7fc4464a5d90e2 0x32a61d58bee911b) (w 0x152e012854b1795 0x2f2e40683ff0f5d 0x32ae3cb83ff0f91 0xb0c656c2bd0359))) (q (q (w 0x32c64cb8688995f 0x3132659c3c70765 0xa8465ac6370382 0x2b742c24cb78c6e) (w 0x157c4294cb98aaa 0x10942954cbb907e 0x32f61af836108ae 0x32fe3d184011001)) (q (w 0x25da660c4eb0cfd 0x18f45f149778116 0x187465a829c97c7 0x137c4134cc38496) (w 0x167c60a85cc904f 0x20ec2af884e998b 0x332615e88fc998f 0x274260dcc1b0ab5)))) (q (q (q (w 0x126a4e8c397073a 0x182c40e4ccb873a 0xe742c94ccd9032 0x334605a8128999f) (w 0xbfa669c5030969 0xc840d64cd58236 0x6dc14d4cd78646 0x336e05a82fe99b3)) (q (w 0x1a0245bc255116d 0x81c17e45c78b8e 0x337e26a868099bb 0x167a14ac2950d11) (w 0x70465c4ce183e2 0x91c0d64ce38c7a 0x2134305884899cb 0x33a610a893099cf))) (q (q (w 0x11c675c1fb0d95 0x1bd636386f499db 0x2f4418080590251 0x16041c68b5099df) (w 0x14142948b3296a3 0x48c60882fe99e3 0x1a1c0458b5c9823 0x24ec2a783ee96bb)) (q (w 0x33d628384b899e7 0x270a67bc1210969 0x33924bac9bf12ea 0x33e61818301065a) (w 0xa7a67dc0830439 0x33f612a8aff0042 0x840dd8ce5053d 0x31060d58c4099ff)))))) (q (q (q (q (q (w 0x10fa680c48d0a55 0x13ac0944d03894a 0x2b7c5b3862c9a0b 0x103c4394b679862) (w 0x34262538cee9a0f 0x342e00e801b0541 0x34361c6838b0cc1 0xbf2687c36f07dd)) (q (w 0x2d41814d118412 0xa7a689c253053e 0x260c3a74d15816a 0x2d9c1068ade9a2f) (w 0x154e2a98cc49a33 0xa7268dc1d71971 0x347e31e8d1d8382 0x19ba3bfc77f0de5))) (q (q (w 0x1df4550c4971542 0x34863c8887d0e56 0x17a2691c23f0515 0x307c4af4c85990a) (w 0xb0416581ac9a4b 0xc3411f8c849a4f 0x34a619582fe990b 0x2442695c91106e5)) (q (w 0x1be41a54d2d8c6a 0xd2e3c5887d11ee 0x1a1c16481b70541 0x34c60f28bd09a5f) (w 0x1f32699c2490539 0x34d60af84ff0216 0x34de31986190cb5 0x208269cc47f0cc5)))) (q (q (q (w 0xe7440f4d3b8a6e 0xe7437b4d3d9002 0x3506193867c9a7f 0x1e526a1c0db0f6d) (w 0x1aa0bdc17f02f6 0x12e0a9814d0096 0x1f6a0bfc10d0f89 0x5cc3d14d459a86)) (q (w 0xcd41ac4d4782de 0x352e0858b269a93 0x353615581710699 0xbac176804303c5) (w 0x35461eb85cc9a9f 0x2268ec6871a39 0x8413d842919b6 0x1a1c13b829d053e))) (q (q (w 0x138433f4d5384e2 0x355640e880f0f96 0x286243fc87f1169 0x35663e58d5789d2) (w 0x2a726adc00704b5 0x10045524d5d855a 0x2da65b484989abf 0x203a636c50718d9)) (q (w 0x33043e54d618232 0x3306186830b103a 0x23ce3ed8d4511e5 0x1fb26b1c1c30aad) (w 0x14c40b28191160e 0x35964ef8505070a 0x1be448d86b91159 0x1bc26b8d65101e))))) (q (q (q (q (w 0xe14298816507e2 0x1fb2456c50513be 0x1c0c5838d65845a 0x1f2c18a86710f0a) (w 0x12ec56985a7115a 0xe14298816518ae 0x106c28289df06c6 0x99c22580c4915b)) (q (w 0x244c09882ed021e 0x1aec05286b30dd6 0x66c69a800901d6 0x290c043806f0112) (w 0xe741cd87ff10ae 0x46448d8165072e 0x3160968377101e 0x442c685370489))) (q (q (w 0x6541e083c51a86 0x594544879f00c2 0x66c473834880c3 0x1f4491808d0712) (w 0x1b6c38a80610ffe 0x1a4434986a30d4a 0x99c053868b0002 0x4cc176800d0186)) (q (w 0x234c3a584ff0262 0x1c0c45086b70d3a 0x1bdc396872901ae 0x59409680c50932) (w 0x77c0ee880f0232 0xddc1ae891b102a 0x149428d85270976 0x31cc3ed4001868e)))) (q (q (q (w 0x1f2c40c80c5047e 0xd7c47484eb121a 0x1aec37582ed0476 0xe5c42b806f09fe) (w 0x5941ce87ff0a0a 0x18625d880f0232 0x20744fa89bf102d 0x112c2b2407d902a)) (q (w 0x1f2c40d813104ce 0x151403e84eb00c2 0x162c29584bb092e 0x1d0417782ed03ba) (w 0x1acc375891311ee 0x14ec27f86bb0d7a 0xdb41c2806f1026 0x248c42b8365070e))) (q (q (w 0xe6c3ff88e90a0a 0x246c0b28397073a 0xd7440a880f0232 0xeac3ff406186be) (w 0x236263870480fb 0x2232061c31714f9 0x3162eb85d30806 0x23aa122c1f11741)) (q (w 0x6b2133c91b09be 0xf16110839b844e 0xfea1d8c3b10b49 0x132c04643fb88e2) (w 0x23040e08d1a811b 0x93612682fe898f 0x4c6a781a30369 0x23b4691823f17ea))))))))) (q (q (q (q (q (q (q (q (w 0x183432341a39112 0x15520dac0c508d6 0x6dc0d645259a36 0x162e0f78d108a4f) (w 0xd8a351c11b0011 0x21c63646a595ba 0xff420787ff0f3e 0x111c4da46b787ee)) (q (w 0xadc2d844918922 0x1b6e21e899e8b63 0x19a62ea86690a25 0x23aa38ac8f506a1) (w 0x1d2c2c74729810e 0x239e2608512911b 0x2200fc01f1835 0x133c3e5490d9486))) (q (q (w 0xc1419289bf1247 0x29f6045897c936b 0x22c5d0c0890011 0x31ce47a8aac98af) (w 0x1fb40bc84fb1581 0x203c3758a629a23 0x2734531c5030f16 0x15b450b4d1b8d12)) (q (w 0x5e427d8c729a87 0x35744b64c738fda 0x35a66a28a2a9acf 0x29a26b5c8eb171d) (w 0x23ac48d8857086e 0x1a2427a88ae9adb 0x333462186f29adf 0x2064332881b11ea)))) (q (q (q (w 0x35c6242865c9887 0x318a6b9c929115d 0x35d629c8c638372 0x35de26081191a41) (w 0x76c3f6830d1a35 0xc3453186889a37 0x35e64e68a6383b6 0x346e6888d1b1021)) (q (w 0x1fb447a8a271885 0x1be4085869e944f 0x5940c5834d0f96 0x226a34fca190a62) (w 0x322c3e5880f09b6 0x5940b581090232 0x35341a682ef0f6e 0x21f434286f90d3a))) (q (q (w 0x23d45c787ec89b7 0x35ee26b87ca9887 0x22f4084810b096a 0xeac637879f02ea) (w 0x204462188eb1236 0x20540ed87ed1a22 0x346c31988f50d0e 0x31be08587ca9887)) (q (w 0xeac4dd84d11159 0x23ac48d8267138e 0x14f431f84850d0a 0xc346a687b70cca) (w 0x18d45134d7d8fb6 0x1a1c3f6830d1afa 0x21ac37c877d1ae6 0xbac37688890d3a))))) (q (q (q (q (w 0x346c6218819047e 0x1fb418687db102a 0xc346394c4383b6 0x22343c74c738fda) (w 0xb4c0d6488d8b52 0x88c59084550916 0x205c6a18a650452 0x142c27d8c73111a)) (q (w 0x22362c381db0cca 0x1fb44468d791021 0x22362c3853b0a6a 0x8540018d2b0ab1) (w 0x205c48b8af712f6 0x62c44d4b218a82 0x31ce25d880f0f96 0x310c2ff888d0c01))) (q (q (w 0x88c0d6488d8fc2 0x205c695c2291a37 0x35e60b587ca9ae7 0x12d425d84d7129a) (w 0x16c02b843f1892 0x32940d581f7000e 0xc3433287930c0e 0x13d45424c498fc2)) (q (w 0x23d4624853b14c6 0x204430485870fda 0x1f84621888d1a22 0x246c3bc8b589893) (w 0x199420d8a6311d6 0x1df44e6887c94c7 0x205c6bec5a90cda 0x298e2c3830d14c6)))) (q (q (q (w 0x186c5318d7d1641 0x199468888111892 0x310c2c387ed061a 0x223644686090fc2) (w 0x298e27d81791559 0x136e53184db1021 0x27d41c784a31375 0x10dc3bc8363115a)) (q (w 0x136c475891b082e 0xc3453188110cca 0x2c861dc870e955b 0x24d45ca85910ba2) (w 0x1be437f81b3127e 0x5c46a688f1117a 0x1a7c1bb87b71a8a 0x10dc474877906c6))) (q (q (w 0x184c5c788eb1236 0x205c2d4855f12b2 0x20442c387db155a 0x7da309c30d14c6) (w 0x300c31880530356 0x105c3bc871106be 0x199426d88eb1236 0xc34531881103b6)) (q (w 0x157c4ac40538fc2 0x182402988170b52 0x14ec47a86130c0a 0x18e4319895512da) (w 0x1f6c2f2888d0d0e 0x161c0ed87ed061a 0x1a12029c7e11886 0x23d4691834d02ae)))))) (q (q (q (q (q (w 0x1f6c40c87ed061a 0x136e0ed8d6e82af 0x2ecc0c58057024d 0x246c1cb8c05096a) (w 0x12ec27a892911d6 0x16a44df88af0b22 0x22243be86ef0e96 0x1f840ed830d05d6)) (q (w 0x105c20a8a4a824f 0x24a447583970b4e 0x26b445785930b1e 0x205c26d86870c6a) (w 0x1edc0ab8641024e 0x1d2c34b86f91a9a 0x1bbc37688890d3a 0x14c40c823f05d6))) (q (q (w 0xc343ed81db1886 0x22b2029c7e10fda 0x141420b8a4b06be 0x1a2427a8b8e824f) (w 0x1056045800882af 0x13d421e8c571ad9 0x136e475891b0756 0x55e3f688f502ad)) (q (w 0x184e2dd83a70b41 0x204430084db171d 0x253234fc30d14c6 0x14c429581650976) (w 0x184c28289cf0ddf 0x182430d841b1ad6 0xc3453188110d3e 0x16841d4880e911b)))) (q (q (q (w 0x20442dd81791232 0xea6234848508fe 0x18742ddc57b1a35 0x1edc1d4865d0cc2) (w 0xea644682a50556 0x29a447484810ddd 0x182430d8d6b0a0a 0xc3453188110d3e)) (q (w 0x246435b880e8d3f 0x24a44088179110e 0x2b02446c469090a 0x22b6494881102f2) (w 0x1b4c2a382831a9d 0x16cc2cf86c50a6a 0x1a743a1866d0b4e 0x21f4342878f0efa))) (q (q (w 0x22f615382a9061a 0x29a4474838713ed 0x22b445e88eb1236 0x1984304861b0aba) (w 0xaac3db888d0cba 0xea440b869f054a 0x21f21d4c8151026 0x19b4582877d11d6)) (q (w 0x30543c9860906c6 0x243c29c85a70032 0xc343ed81570752 0x2e3a0abc8150fda) (w 0x184c09383ab1236 0x35ac1868a631022 0x12ec2d3887e8753 0x136c1d588970b42))))) (q (q (q (q (w 0x20445c788eb1236 0x18e431988f514c6 0x20543f6830d02ae 0x136e3738bf482af) (w 0x1a4436786d50345 0xbb400980dd0086 0x22241448d2305d6 0x1e12009c23f11da)) (q (w 0x19b4642854309b6 0x206c47a8ccd12b2 0x20643f6830d0cca 0x56417640438fb6) (w 0x222443e81599a46 0x206411f830d11da 0x2c442ed85808347 0x12ec299865913f6))) (q (q (w 0x19b433881650c12 0x68c37c877d069a 0x19945318811139e 0x246a26dc5a7061a) (w 0x21f42a1c8eb0756 0x1974304866d0efa 0xa9415587b708fe 0x16942d3804309b6)) (q (w 0x204c29e8c150b3e 0x10e3f6830d0fb6 0x14c226dc8b50fd9 0x22a22edc5050832) (w 0x136a309ca3b02aa 0x1fb418680130df2 0x99a009c7db1032 0x1e2443e85e90a6a)))) (q (q (q (w 0x17a43b38d4e89b7 0x167c36285350da6 0x1df433685a70b66 0x15b448b860909b6) (w 0x22b424286610cba 0xaa415382ab0f6e 0x150400982a511ea 0x1fb418686650086)) (q (w 0x1f6c40c823f102a 0x99c309834c8087 0x19940d183a90df2 0x1f6c40c823f061a) (w 0x31cc33843a98a7a 0x1df408481190216 0x1edc2a1887d1476 0x169c1d482ab115a))) (q (q (w 0xc3429e859f0b4a 0x1f6c40c823f102a 0x18d447a80128753 0x55c02183a90a82) (w 0x182430240138fda 0x59425d84a3129a 0x27d41c788d51376 0x105c3bc8711024e)) (q (w 0x10e29d830d0cca 0x2ccc44e83ad0829 0x55e3bc8363070a 0x55c29584bb10fd) (w 0x2dcc21e843711d2 0x16a42af89590c12 0xc3440d8043102e 0x1bba021c8130b0e))))))) (q (q (q (q (q (q (w 0x10f430488e902ae 0x18cc64785ff0f26 0x13d4475891b0086 0x10e2c3853b061a) (w 0x55e2828bc30bb5 0x14c429684e50839 0x332a1d4ca991432 0x181c407842d0232)) (q (w 0x1ffc1d486870a06 0x5ac3cf87cb02ae 0xd343db816502ea 0x1e2c37c89131a9a) (w 0x298c408804310fa 0x10e2c3853b061a 0xd8c251857f16a1 0x23a43bc852b16b2))) (q (q (w 0x55e27a88eb1236 0x19b42d485bb102d 0x19840ab887d0efa 0x182430e88ad090a) (w 0x323c3db85ff0f26 0xa9447a82ab0c66 0x19943ed853b0086 0x10e2c387ed061a)) (q (w 0x1e7a0abca631021 0x1b7447544db8bb6 0x5d45c945bb971e 0x184e1fb84190f3e) (w 0x19c63cf83a90f95 0x55e18685bb02ad 0x2a6a2ddc9291581 0x121433089170b52)))) (q (q (q (w 0xaac3db88ad0d3f 0x18e40ab82a511ea 0xc343ed80430a82 0x28ea021c0130fda) (w 0x55e27a85031ac2 0x5ac3cf87cb0752 0xd343db816502ea 0x298c37c88111a9a)) (q (w 0x206411f830d0346 0x183c38f84328347 0x4642f485ed0d8e 0x28ec3b281dd0222) (w 0x10ce186878b115e 0x26ec3bc84d116b1 0x235c0be460f882e 0x12ec3cf87cb137e))) (q (q (w 0x14c429581950316 0x121430788170c26 0x13d449488eb1236 0xa9c15587b70866) (w 0x14dc0d188f50552 0x1fb418686651026 0x1f6c40c823f0b0e 0x1be40aa834c82fb)) (q (w 0x55643e8a3b1152 0x8fc476888902b1 0x5d424284da82b3 0xd3451387b702ca) (w 0x1be43b7877d1a9a 0x55427a88eb02b2 0x1fb41868a631022 0x5663ed8819047e))))) (q (q (q (q (w 0x37c147800f125d 0x77c0ee811112c6 0x22bc51d81790dce 0xc3449488110d0a) (w 0x18d43db869f047e 0x23d415482a70556 0x5f42a08159054a 0x14c00980431032)) (q (w 0x1f843f6830d0fb6 0x5ac3388810801f 0x4e0b2817902ea 0x10e51d82851455) (w 0x4e0b880130f6d 0x203c48d81191475 0x181c3c9843e80a7 0x133c1ff888482fb))) (q (q (w 0x7cc2d241a38f96 0xfcc2af8a7e83bb 0x288c1168bc5102e 0xbbc03781db043a) (w 0x228434e893509fe 0x1a244b686850f1e 0x8ac3cf42858232 0x228426dca890867)) (q (w 0x179414287ff0d0a 0xa1654288130232 0x3514307cbbf11f9 0x464338ca2b0c27) (w 0xa1434fc3150f96 0x1b16548841a850b 0x1b3e47b89131541 0x1ffc361811909b5)))) (q (q (q (w 0x1a1c6bb88111222 0x203c48d869f050a 0x1a7e4c8879e89b7 0x1b0e116822b102e) (w 0x226a369c78f126a 0x42c3e584d70322 0x9e407e46d58212 0x71c167801706b2)) (q (w 0x8940cb88fd043a 0x35c6a2806f03b6 0x1b54515815f05de 0x1a244b686d31022) (w 0x179434288a10d3a 0x1a220e3ca851026 0x351449746d392da 0x1e7c0d68077177e))) (q (q (w 0x1bbe112822b043e 0x3c3f0810b0f96 0x1ae43988c4e8e3f 0x1e7c3e58a89099e) (w 0x8b411586ef102e 0x141c40887ff0e3e 0x3c26d81c70a06 0x9d402547678fc2)) (q (w 0xccc025cbc713ce 0x223626b8191177e 0x26e244dc4110ef1 0x1852457c1971432) (w 0xa342e984770362 0x1d5c0d8c9850c92 0x11de2af87710dc2 0xfcc37283f7126d)))))) (q (q (q (q (q (w 0x8740d78bc512e6 0x1a5c49a81b08c2b 0x56c35e86bf10d6 0xbbc0ed861500de) (w 0x205c2af84770dd6 0x13d43ed822d044a 0x226c45787b71a8a 0x1b54488881312da)) (q (w 0x13d449488eb150a 0x3c26d85e50ece 0x1bbc3ff41b18fc2 0x1f2c00786890a0e) (w 0x24d4361881088ef 0x1b5433846158f1e 0x11dc4aa896d0c2a 0xc543e585e5001e))) (q (q (w 0x223417044778fc2 0xd644578225043e 0x244444d8bbd180a 0x23ac54284d70322) (w 0x1f2c23b84f51252 0x136c0d88305062a 0x10a0d8c00f0fc2 0x71c28387ff0e3e)) (q (w 0x3c3f087db08ee 0x3c3f084db139a 0x11dc0e340438362 0x3c3f08285101e) (w 0x246c44d88ae838f 0x1edc0e3892911d6 0x1a1c31c896d0566 0x3c3ed81b10086)))) (q (q (q (w 0x19c43e540438bca 0x246c08c8053062a 0x6c63ed823f101e 0x16cc38786d703c5) (w 0xbac22684cb0702 0x22144e185d70baa 0x45449a869d110e 0x28ec3c78685081e)) (q (w 0x2cda08ac9291022 0x71e281836109a6 0x7dc4d283ad1379 0x26544e782671372) (w 0x1bc159821d1036 0x25cc0ad8d23035e 0x71c45787b71a8a 0x23ac34d86971222))) (q (q (w 0xbb451d86f10dda 0x205c3cf81150daa 0x1994116822b043e 0x20643ed81b1047e) (w 0x233433441158fc2 0x1e3c3c8840f126a 0x22320f1c9291022 0x140c0c8835905a2)) (q (w 0x205c3cf81ad03c6 0x8b4112822b043e 0x45418a87cb060a 0x4563f088190362) (w 0x1eda021c00f0086 0x5b40b987cb0c1e 0x1edc5df87ca8363 0x1e7c0d6816f02d2))))) (q (q (q (q (w 0x78e112822b043e 0x7de08c86d5101d 0x3e00781e30085 0x204420784cf1109) (w 0x31fc68340439252 0x103c47342859022 0xbae31988f485c3 0x3514155899b1a99)) (q (w 0x2a7a226c7db0f6e 0xc3423bc2ed1112 0x46464d880e8997 0x1a2a265c4cb0212) (w 0x62c2dd44db81be 0x11322d9c1650fc2 0x42c23b4615861a 0x18542d987cb08ef))) (q (q (w 0xc34007823b02ca 0x1fb22d9c7e10fda 0x19a63f084fb1582 0x29ba338c4111431) (w 0x1214296865d0976 0xd3415288f50c66 0xbb444486f90efa 0x132c28187cb0216)) (q (w 0x8ec02986691022 0x1f843f6830d001e 0x55c40844cb8b66 0x8ec26581790026) (w 0x1f843f6830d001e 0x3c11d87e10c2a 0x65401c41578fda 0x40c08086630726)))) (q (q (q (w 0x6a413888ad090a 0x23d400280b70162 0x98c12e844d054a 0x3c11d815702b2) (w 0x55e3f087ed061a 0x29c006837d0e0d 0x19bc1e0803b08a6 0x57c0ae85110a26)) (q (w 0x23343be81330262 0x1bc444486b50d36 0xc5408584cf05da 0xacc36940a789f6) (w 0x1edc27d87db1152 0x5662f2860f1a8a 0x24bc28380770ffd 0x5643078d4500a6))) (q (q (w 0x6c405387cb09f6 0x1f84007823b02ae 0x1cc088896280a7 0x24bc51582af007a) (w 0x14c189830f1152 0x13ec3ed822b0f3e 0x1f2c3078d450f6e 0x3c11d81b1014e)) (q (w 0x6c408a81570fc2 0x1c340ae403d82ae 0x9ac0d6405383ee 0x29e1ac8225043e) (w 0x96c48d80bb1935 0x29c182833300a6 0x1f8430781911a8a 0x20440ab800f0476)))))))) (q (q (q (q (q (q (q (w 0x87c1a14111807a 0x35140cb80a704da 0x20440ab866500a6 0x4443e58315007a) (w 0x14e007823b0fc2 0x22bc3db8d4515cd 0x2a14344889b12da 0x14c27a88eb1236)) (q (w 0x42c17686ed0d2e 0x179408887cb062a 0x3c11d87e10fb6 0x45401e881102ae) (w 0x3514145400f82ae 0x55c0f1800e807b 0xcf419f81ac801f 0x4461a787ec80a7))) (q (q (w 0x34dc08acd5d1035 0x207402981d703a6 0x9fc169811482af 0x8a40d68621019a) (w 0x169c63441158446 0x24d446685d50a26 0x11fa0acc6ff0e02 0x26dc33f81f787aa)) (q (w 0x23d430c86330cba 0x103c0ac8351054a 0x1f6c0ab8115102e 0x4563f6800f103a) (w 0x1ffa145c5670221 0x4543cf42af9512 0x62c4948811030e 0x156401180e8861f)))) (q (q (q (w 0x25540828107018e 0x21b42af84691026 0x239440843138c92 0x2042199c40f0802) (w 0x190c33d887709d6 0xccc2ea85d70b4e 0x24d446683130c12 0x1bf437f870110d6)) (q (w 0x1e7c40d88f50222 0x72c0ea88171a6e 0x8a40eb81d3044e 0x17943f6830500a6) (w 0x246c08a881083ab 0x188433f84e109d6 0x88c114879f035a 0xc4e007881d045e))) (q (q (w 0x1e7c49a83330ba9 0x6b41a882270dfe 0x18842d3820d11ea 0x1fb433f86810c32) (w 0xd465081ac8667 0x1e7c40d8221044e 0x246c40881151aba 0x138427684ef09d6)) (q (w 0x75418988170666 0x1fb4007881d0fb6 0x16e40004115861e 0x19fc33e89f911c2) (w 0x88c0cf81ad0c42 0x1fb43e5830b045e 0x26ec4758d5c8003 0x171469b8a191036))))) (q (q (q (q (w 0x756310867b0bba 0x146c48d8d670d11 0x8bc0cf81d509aa 0xbba187c5e50fda) (w 0x1adc349881503be 0x132440784090e1e 0x77e5cd8877099a 0x37c0818469159a)) (q (w 0x233450f80d701ba 0x1be438086b91112 0x2741a789291022 0xc3c40b8239032a) (w 0xd040d4827304f2 0x42c3f6830b0412 0x2da204ec7e10f96 0x16e4407891b00c2))) (q (q (w 0x19f44fc84bb11c2 0x67c0d686210cfe 0x8bc11182290002 0x1f2c08587ed0616) (w 0x2a2436e87fe8003 0x157c3cf819f1026 0x206c0d685d3044e 0x186431085a7041a)) (q (w 0x1c1a030c67f0d02 0x37c01d8409089e 0x56420188cf01ba 0x24a44088a1f02be) (w 0x4c409986f90d72 0xd3c37d86b30216 0x112c21a403b8616 0x17c08788650152)))) (q (q (q (w 0x1e7c1bb880f1236 0xec0ca88e109aa 0x18425d81330262 0x1ae439286b3126a) (w 0xd3c37c86fb0dfe 0x1f6c04e8001102e 0xc2c007881d0bca 0x4543e5810b0fda)) (q (w 0x5c4b340018fc2 0x9cc13c810101fa 0x4cc04788d0802f 0xc2c1a786fb0d66) (w 0x264c001897a80bf 0x12ec1c88039043a 0x17c08080fd002e 0x287c0af80d700de))) (q (q (w 0x20441a786f90d72 0x1f84085830b1252 0x1e7c0d4827904e6 0x328c2f1405f845e) (w 0x19e4470841f0906 0x9e4139805f03aa 0x11a40ef88ce80bf 0x35c06e80df0202)) (q (w 0x42c4948811143e 0x233437c88890d72 0x186185834f0e02 0x18446f88eb173d) (w 0x9cc13c805f102e 0x1f2c00082090682 0x3c40e87ed022a 0x2e7a02fc7e10fb6)))))) (q (q (q (q (q (w 0x1c9c4f240619252 0x27e43ff880f1512 0x16e440a806111be 0x188433f867d0976) (w 0x88c114879f035a 0xe62030c10b045e 0x29c406e80df0896 0xddc4078a1f021e)) (q (w 0x135409887ff11d6 0x1c9435988df11c2 0x1be437d803b0d72 0x205c199834f0976) (w 0x1f6c000805f00c2 0x1fb4185800f103a 0x1f8408a87cb0216 0xee24e86008003))) (q (q (w 0x206a02fc92902ad 0x19fc304861912ca 0x219440784e100be 0x1be437e86b910d6) (w 0xaac40e881106a2 0x19244c485d280bf 0x140c54288130abe 0x24d440d8a35101e)) (q (w 0x34dc3cf86b910d6 0x1be437e86ff102e 0x8a40eb81d3044e 0xaac18280530692) (w 0x14aa030c4eb0fb6 0x203c23483f70a06 0x24d4432864b0baa 0x1bf437f86b910d6)))) (q (q (q (w 0x8a440b83510df2 0x186431081ad1036 0x19fc2d3820d0c12 0x17c27580610d02) (w 0x17e3ed82ab103a 0x2f74037898b05dd 0x1be435c888902b6 0x1f2c185810b0692)) (q (w 0x35143ed82ab00be 0x3c3f080010f6e 0x16fc29d40018fda 0x14c5b881ac80bf) (w 0x23e157879e80c3 0x2763f689290f0d 0x62c46f88eb0515 0x112430b409d813a))) (q (q (w 0x1e7c23489f0822b 0x75c11388170cc2 0x4c640889290452 0x37406f803f0d15) (w 0x46443284ff147a 0x1e7c207875a8267 0x6b41148227102e 0x189434085a7041a)) (q (w 0xaa434781331aaa 0x1a6c381881b06a2 0x204454986851aba 0x206411f881d1252) (w 0xc24182812d0fb6 0x203a0abc7ed060e 0x14b434785030266 0x206c1a884850552))))) (q (q (q (q (w 0x1a146ae869b0e06 0x23ac40c823f0f22 0xc1c0ab818b11be 0x1fb440e87db0612) (w 0x23ac0c588de8267 0x4cc04e41579252 0x12cc407409d903a 0x17ac0848119085a)) (q (w 0x4ce444878905da 0x2763f0800f0139 0x2720adc1af0511 0x8fc23b41d58002) (w 0x1fb418587db1032 0x40ea87cb03bf 0x9c433f41d58fc2 0x23d40aa428984da))) (q (q (w 0x8ec3f687db0fc2 0x17f42ba805e8517 0x27ec05f8d3708fe 0xcf4029825b05b6) (w 0x18643198a670cfe 0x20740ab809d0516 0x257202fc00f03aa 0x27608587ed11ea)) (q (w 0x299c33f821113a9 0x1f2c0ef809d0c32 0x75411d881d00be 0x321a02fc7e1001e) (w 0x5340a88683030e 0x2ec05881ab04e2 0x276131825d000e 0x5440c38213190d)))) (q (q (q (w 0x1c05d80b1029a 0x17cc2f88c7717c2 0x1f2c04e867f0d02 0x75402f83050616) (w 0x1fb4007881d0fc2 0x8fc000881880bf 0x63ed87e10476 0x1f6c3db8d4511dd)) (q (w 0x140c259409d8fda 0x402f809c83ab 0x11141dc870680bf 0x37406f8041013b) (w 0x29c424b85110a26 0x1cac466886509fe 0x46417686f10d36 0x13ac40783771022))) (q (q (w 0x12ec0ab84e109da 0x77e085895a82af 0x96e49484d51235 0x55c3e581df0221) (w 0xfc04e41118fb6 0x144428980dd01be 0x57c1788a71092e 0x222439288cd02ba)) (q (w 0x46437c87010d72 0xbc446c8a70813b 0x37c345803f0082 0x4640ae815f01ba) (w 0x14442178478807f 0x1ae44898731092e 0x241440c803f0d76 0x121c34781a50da2))))))) (q (q (q (q (q (q (w 0xa9447a82ad0552 0x4641bb80eb0fb6 0x204404e83510fda 0x13b4275880f06ee) (w 0xc2c18387cb09c2 0x1fb43ed81110612 0xd42088c25b0976 0x203c1bb8811013a)) (q (w 0x12ec27084ed09d6 0x1c346a5409d8556 0x2743e5830b0216 0x17c12d81110f6e) (w 0x20743ed87e10002 0x182000c7ed001e 0x206402fc221044e 0x204427587db047e))) (q (q (w 0x1e7c0b587cb02f2 0x3c40e87e102ea 0x1f6a04ec7ed0002 0x4c04e84f502aa) (w 0x2763f087ed0002 0x1214311841d0a65 0xa9447a8d710223 0x1f2c275805e82ab)) (q (w 0x20440ba879f02d6 0x207400087ed02f2 0x25c0a94157801e 0x35c066827701fa) (w 0x88411388a9035a 0x4c27a816b0f96 0x5c43db81750f3e 0x55c40c823f02ca)))) (q (q (q (w 0x55404e83051982 0x1e7c3e5868709d6 0x5ac00988110f6e 0x5940bc817102ea) (w 0x20743ed87e10002 0x19fa000c7ed001e 0x11f420e409788be 0x19fa04ec52d0a5e)) (q (w 0x238c43e41558c32 0x27c436f8d2282af 0x351463f88190566 0x1f6c30780610f6e) (w 0x205c10f82251036 0x78c115879f045a 0x23fa0efc8111252 0xfc24c8093077a))) (q (q (w 0x228435587250052 0x35c39e87310206 0x42c2618ae50a26 0x1c6403e85c884bb) (w 0x203c57683970796 0x11ac11f825d00fb 0xa1440c846908e2 0x18a413e827710e6)) (q (w 0x19fc34086090c42 0x204420789291036 0x1a3a12ec10b102e 0x2284099803f0622) (w 0x130c289873d0e62 0xac440c807d047e 0x97430486210c52 0x1f2c085867f0d02))))) (q (q (q (q (w 0x99440d87db03be 0x87c11281ad066a 0x2044207892903c6 0x8b440b822b0f3e) (w 0x351451a880e807f 0x1f630784e10f6e 0x4ce42b842b07e1 0x20442078a73007d)) (q (w 0x205c115879f1252 0x12a01fc1e3045a 0x23ca025c60f0322 0x9dc40c8359032e) (w 0xcd433f83350c42 0x9760cb87b6847f 0x98e15282b306b2 0x71c57685430b91))) (q (q (w 0x27e434086210c52 0x42c11f88eb1236 0x8ac116804b0f96 0xcd401f826303c6) (w 0x206c10f8225035a 0xb3c524404b8fb6 0x13544f78d69047f 0xfc025825b09d6)) (q (w 0x8940d6833503c6 0x3c40e87e1043e 0x1c643cf403f8002 0xc442b489628097) (w 0x57c4d385d900e2 0x37c450869d126a 0x2b9439e873701ba 0x141c40784c30a26)))) (q (q (q (w 0x1f2c0858abb0ffe 0x13d4408840f03be 0x8b440b822b0f3e 0x1a042d382651036) (w 0x206413b835902ca 0x6b419a867f0c42 0x77e3ed821f044a 0x98c0c889ef11e5)) (q (w 0x5940ef8503047e 0x9dc31083591032 0x87c0d683350cfe 0x13d440d87db044a) (w 0x4007881d0fc2 0x78c44241df807e 0x204420784bb09ea 0x8ac3cf822d102e))) (q (q (w 0x1ffc0f18aba84c7 0x140c275850513de 0x13d4115879f04c6 0x20743f0803f03be) (w 0x2dba01fc001001e 0x89410f81ad066a 0x78e261888483bf 0x3c40e81df007d)) (q (w 0xeac5ff41df8002 0xe5c1e48a71101e 0x7dc32e42638976 0x98c09986870cfa) (w 0x2a240af87ff00de 0x1f43e5819d0216 0x1cf439888a10e4a 0x1894168851306b2)))))) (q (q (q (q (q (w 0x1e7c0d6840f066a 0x12ec112822b043e 0x6c4116881704b6 0x401f87e11022) (w 0x1f6007881d03be 0x6b416b857f0cc5 0x120419a83390cee 0xe643ff413391c2)) (q (w 0x10bc2188b510366 0x206431a896912e6 0x241432e86630a36 0x190431282d106b2) (w 0x23842408377045a 0xb643db84d5101e 0x43c47d83970266 0x1aec35e89130d2e))) (q (q (w 0x35140b38d4b0dee 0x4cc11282d90f6e 0x13ac26a87cb101e 0x1f6c3f0825b00fa) (w 0xfc000800f103a 0x203a000c1df0976 0xdec2b5400f8a06 0x136a01fc5470a92)) (q (w 0x14143ee407d81ba 0x23a44e785308267 0x273a0d8c4e509d2 0x6ce297853109d2) (w 0x4562f481150bd9 0x18e429c861f0d49 0x55427587ca83bf 0x306a0fbc3050616)))) (q (q (q (w 0x18dc52c42638a72 0xd6c3908478850b 0x80410685a08517 0x1f842dd881c8563) (w 0x203c06b886485af 0x5e416b87ec85df 0x346a16bc8110fda 0xbb2187c2bf0592)) (q (w 0x1ae444488651156 0xbb608c834f0df2 0x2d8c4668bcd0ffd 0xbb41a7880f0e02) (w 0x204449480010fc2 0xc145fb829a85db 0x12ec37b8b6901ae 0x8a410a81ad1326))) (q (q (w 0x4640ed85b90002 0x286c3db43118fc2 0x24a443e86f91036 0xcce1528a9c8627) (w 0x2b641a8433f9252 0x11ac18486f90e0a 0xbb443e84050816 0x264c25d88851412)) (q (w 0x8bc0d6879f04ca 0x24a43f082230452 0x14ea176c81b1022 0x34ac1258ad71a3a) (w 0xbbc14f43498d12 0x19f4340827109c2 0x382177c0010fc2 0x28ac0af80a900e6))))) (q (q (w 0x163c17382e90bda 0x2304409853700e7 0x414085a70bba 0x1d943a486851142) (w 0x8bc3cf87e10f16 0xadc0d286b105de 0x9943e583050612 0x34ac5cf878706a2)) (w 0x1a14450887d0df2 0x2e98fc2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1523894),(7,15101321306),(8,827042477460491789297842208840),(9,14898700321),(11,467996044942069503757403734160),(12,9187577560622870315190),(15,9076838540037661704335),(29,74357941011904984335999154),(30,11437801064398745690162),(31,891425031574052344718489354278),(33,8264704357099855126545),(37,5313171243421919346714),(39,918845935957803149),(41,139100905865373),(46,8670879526440144044171),(47,1139544311152746641),(48,9335146996964307304605),(57,2268364307168426696661146095486914216031906281600527302673),(58,100949106390483070995275783),(62,213858702778378),(70,1824026575072108616),(71,1288142752789561370),(75,1139531666568159420),(78,8302034753243592204433),(83,106115490013344),(97,1842040971433844776),(98,7464206540028343568627329082490920),(101,8117409665079062012051),(135,104575551798932480008347677),(136,626472924550591456755938697361),(138,921139219441970303187357696050),(147,596756620472148324134830448699),(152,106394659712644740715716640),(153,1085491219751624864),(170,1139547611231649980),(171,27717746894),(172,794833976715789493585845026848),(173,1396207697464320050),(189,684626314707345437),(190,9076892583233995554962),(191,837755298705260571),(194,436900845263970329),(209,47152719087889811404750865),(210,222104838832168),(216,75263934305764462627651741),(217,9187491980683265704093),(218,511845826791353877585948507232352629850152),(227,1089994819580321997),(234,1013430877135978650),(238,129207784521867),(239,76473598089725330551570598),(240,2140020494574620327942),(241,3579091738697773875229),(251,76473745663672411528601659),(281,132504104632488),(282,106114953085073),(287,1013416031648391321),(289,207996898847108949220239237138),(290,1139539913039372445),(294,846779546430816403),(300,1099011912359174291),(301,16980353119),(302,123708011454488),(304,74357866968202067710476454),(305,74357904082392436937375878),(307,9298249016216605442143),(308,114859759342597481028821024),(322,1121529913046130869),(324,139102986346675),(325,4427619444241717592088),(330,8670969616577519345837),(343,1288142745273319441),(344,15772237997),(363,138553499058362),(364,1121520015226929305),(368,871547570758171732196060299281),(372,23112737960024077836391562750693410322131030638616),(373,1112522711509680185),(374,42041866013419015874865537084780191776),(391,132503567786137),(392,344405803084189571785297193400024458412064),(393,1117015863091273760),(409,101711134335008),(411,106115557032093),(415,123157717983264),(420,76473634983216776706719927),(421,309521583996775960863014658108),(425,127006546567351),(437,508960090381549647),(461,12081004689),(463,11806479192865420607517),(468,8302034720258042044561),(472,1058470171944239243),(477,1630361895557636173),(481,916110692163142766871758602312),(482,1474705),(489,557140121068143428315160715412),(495,100949253964441708053258310),(509,106389936675054051289276448),(522,113809252540554),(525,132506252378321),(526,123709286916241),(531,1080987069898670224),(532,134702725243019),(537,1581072),(573,9187564045425740357849),(575,136903761952921),(584,3505300254404993679378),(586,567652471836953652352421959925243681923154),(596,1085496717980573866),(611,9150693078025170075831),(620,9335052420825128337562),(622,139103053766856),(623,76171255940846431783051471),(630,139103053611165),(632,76473561110659443088392348),(639,1288079525166710798),(647,1139543212648243404),(658,9150693078025170075814),(659,100617394946215),(673,15772246111),(677,128106460790951),(681,1135039063265132714),(690,36573880323514957748928556),(691,2629726),(700,1121530462130938039),(705,136355080093896),(708,4746653366775988860020702597177544),(709,102816283992203),(721,129207784399021),(728,2535600816102142037683230346780724),(730,37480722275684918531293224),(731,13429788193594314203180),(734,123158188392481),(739,1139543211641372845),(741,623996742093032377856596467912),(749,1013428677307007121),(751,15906717905),(775,12953297049),(777,106115087179799),(789,9150688575525389566132),(802,13577348635933522133049),(811,12322934001327489499150),(824,1013429227197423769),(834,3539038),(837,213856219643910),(838,8486502186836680622214),(839,213308745809960),(840,222652312666118),(841,224851335921670),(842,224853617901608),(843,3449143),(844,3023169),(845,3514655),(846,3547451),(847,13577452223124608966753),(848,3318025),(849,842259452384067718),(852,3481873),(854,1013431426891784399),(855,3186967),(856,3318039),(859,1058466316539404369),(860,3383583),(864,12953485484),(866,9187573055923462873297),(867,220455571390504),(868,3187015),(869,2140056523923073073162),(870,16309272759),(871,69290999354743899089812306016181125146),(876,14757656497436332810258),(877,8966117539901095764115),(878,133606166765775),(881,10588867999156358742048),(883,3547447),(884,3449203),(889,14020088512500852293692),(890,174276083023912),(897,3547457),(898,222656742391880),(899,3099395317538511470598),(900,8191291231262410727563),(901,851266649557827642),(903,224306009833544),(904,623996742093032377856596476104),(905,3099404326940413845510),(906,11807033205447031529504),(908,4169319985712998858769),(909,3514703),(910,114852565094406983399596124),(913,76171182131347188388020378),(914,3383643),(915,2842911),(916,9731956831),(917,3514715),(919,62129655578718),(922,299616551934922590019721297952),(924,34155991763781452579471377),(925,2842718),(927,3383655),(928,3449191),(929,3481959),(931,3023211),(932,3416427),(933,3481963),(935,129205166981262),(937,481935743771099215),(942,9076897096180008960212),(943,9076897096180008706231),(945,3121523),(946,3416435),(950,176479200444496),(953,1896081971361808440),(954,1013431426891849928),(956,1035948324778795213),(957,1950089428668399638),(959,4612231017210527318076),(960,1108019114164330709),(963,51681409073184),(964,3383667),(965,3407966),(966,3440734),(967,3473502),(968,3506270),(969,1108019114164265138),(981,9298248963432396005392),(992,1116976274834137143),(1012,1139513522008596634),(1028,9298248997517256466510),(1043,5111781311528574077761674082713690),(1066,14832836817),(1067,999912930287362190),(1068,2629919),(1069,1445707159580131350),(1070,9150621011627119288416),(1071,9150621011629736509529),(1072,563001634830155805),(1073,9150666047626010296409),(1074,1288079525166710806),(1075,238048629948448),(1076,157784281120800),(1077,3449209),(1079,3088753),(1080,1094503917638443206),(1082,1585320401054597152),(1084,13872496542763753201752),(1085,3579064711049474424854),(1086,3383390),(1087,37782916774043986845720632),(1088,544999332895195192),(1089,563003285842821152),(1090,436900847076114464),(1091,436900846807679008),(1093,8855473062466563088465),(1095,4243233078744483151910),(1096,1107986125593845910),(1097,544992735825428536),(1098,4464634545523806421080),(1099,1058466873409683663),(1100,74962477695182193261347014),(1101,1035951624051876045),(1102,8191331766408306016398),(1103,199568944627816),(1104,3547423),(1105,103366643630123),(1106,1107986675685073031),(1107,1094478076094898346),(1109,1107986675684237335),(1111,74659471382438652375736473),(1112,1020099166546597750554042572832),(1113,1094477525801844870),(1115,623996742277540348789905629367),(1116,37783396483988588098945080),(1117,1139516821147066461),(1119,76473450421187801912041673),(1121,9335174032860487762098),(1122,3468280652820671283214),(1123,106115288629401),(1124,309520072913306433269021466653),(1125,55314591967526261657600136),(1126,3514721),(1127,29319919527920163474604064),(1129,3481935),(1133,102814874558598),(1134,1139534415280070816),(1135,1139534414675706009),(1136,139103322218696),(1140,123709286916303),(1141,1687647),(1146,136352328237113),(1147,3416445),(1148,12953559098),(1149,12953485480),(1150,1581236),(1151,213310893555784),(1152,103366643728523),(1153,6936818046562217599110),(1154,1139547611231617208),(1155,103366643826827),(1156,102815814008966),(1157,129758144315579),(1158,8191291231262544642186),(1159,1094504467595583658),(1160,16510623951),(1161,3416411),(1162,1139547611231748312),(1164,563003285842886688),(1165,1785951),(1166,990912328639307915),(1167,127558852591799),(1168,127005875323022),(1169,85770296369245),(1170,102815478431883),(1171,121508115734677),(1172,1835103),(1173,8634085096041432768608),(1174,116560246309013),(1175,51679194169358),(1176,869297544702107818),(1177,9076640358562769608851),(1178,3481969),(1180,1135030266030686301),(1181,1135039063399211180),(1182,1080987070167130256),(1183,3383659),(1184,309521584070648513799190675530),(1185,309521583996834513706558292024),(1186,8523395675534191083655),(1187,70730351783723065270190218),(1188,4612194984016132980778),(1189,70730351788228314701971594),(1191,37782916841616125345742908),(1192,1670897591410032720),(1193,16577781874),(1194,16576823398),(1195,102816753819802),(1199,12416614572),(1200,1135043461982617789),(1201,1918659564040838266886),(1204,16576872550),(1205,16712130674),(1207,16577388658),(1208,16576823350),(1210,4612194984015327526972),(1211,999913480378310791),(1212,13651153631026661179442),(1214,1053944578527314058),(1215,129207784136843),(1216,8670969634171181908110),(1217,129207784038539),(1219,1139543212648317098),(1222,6490997537323797552339409535696928),(1223,1657386792259428369),(1225,1139543212648267957),(1226,16712130787),(1227,16577749175),(1228,1117027414004408500),(1230,61484137663793644405439341881795108962),(1231,8191345281055680061587),(1232,16980345005),(1233,91269868142731),(1236,134706416476306),(1237,8892330556458223648903),(1238,135797739970659),(1239,139102986403949),(1240,9335169527061300076717),(1241,1080977166776803345),(1242,940892767501396916500603691105),(1243,1139547611231781052),(1244,9113705002739697311904),(1245,1085491220020134095),(1247,14020088508102268911676),(1248,9150449786876590481433),(1249,1657393389933256784),(1250,121510599164104),(1251,1090000317541212365),(1252,1080969475833266320),(1253,74962293182699961126068424),(1254,2015327),(1255,136904298930380),(1256,71333707672649395509747776),(1257,5111783788617652277633345658716360),(1259,8634112159971199967296),(1260,75264709168105197135397064),(1261,129203757498507),(1262,1914089222441615402),(1263,1085491219147604166),(1264,226506979508304),(1265,136355885326525),(1266,12765628834750780792861),(1267,9150598492535645274264),(1268,1094477526070542490),(1269,1013431976714641568),(1270,9335169527061367455961),(1271,119857236893723),(1272,106389641527148872540094481),(1273,1094477526070509718),(1274,9298244509318241714380),(1275,1058466322915647686),(1276,1139544861244612796),(1277,1121531563521802409),(1278,29319919527920161259733014),(1279,851278746333962378),(1280,1094498968359362743),(1281,9076626847213997441171),(1282,9335151511563212128460),(1283,4612231017210527285304),(1284,436900847076180000),(1285,423388948615282714),(1286,626471413208890032881827225804),(1287,9298244509318241820880),(1288,13356005721448725102666),(1289,869298094524833945),(1290,8302034751047790174353),(1291,1121530463204991160),(1292,123709622419609),(1293,1441218405574377497),(1294,134702725243050),(1295,10551960980964577091606),(1296,12765709902292852490266),(1297,11409891470),(1298,999913480378343563),(1300,423381800648753166),(1301,51679194202134),(1302,423381797829787665),(1303,995348850271780896),(1304,4612122919274195189789),(1305,563013732344250460),(1307,869297544769020057),(1308,1139534414675976345),(1309,423371354281492506),(1311,309514329740854961844758249501),(1312,1657439569421631592),(1313,999913480378728583),(1314,9187586568370605449369),(1315,1085491219147604103),(1316,1013416031648415897),(1317,8486502187386772472008),(1318,1107994922089635975),(1319,69520909405732027682111622),(1320,1067476821644869837),(1321,13208413754460270772294),(1322,1107986124989841558),(1323,1121523315976634537),(1325,8043708269824413597895),(1326,8966176093294126809288),(1327,1108013067185963177),(1328,9076838540037728952455),(1329,53330676514872),(1330,1121530463808970968),(1331,1139547611231781084),(1333,1080992019110232231),(1334,5111783788617652277633343510970535),(1336,1558296054712582203),(1338,76171477315286115515269330),(1339,299616552193190518950048956448),(1340,599230082477696399194557923467),(1341,8707921672962785788108),(1342,8634008573884658434183),(1344,1013431976244936864),(1345,106390084249006641569333277),(1346,16309346526),(1347,1121528814205984976),(1348,1288072926284955665),(1349,1441187618577711129),(1350,1107986675685277831),(1351,12765709907790410670109),(1352,9187573055923462873301),(1354,119861331779735),(1355,9076838516946373910663),(1357,616568496471847847495031685180),(1358,51681409040416),(1359,226503757889568),(1361,1139540462862344379),(1362,563012083009699920),(1363,999920078253408339),(1364,34759974995184208725999622),(1365,16711999710),(1367,1013431426220679325),(1368,74357866968201516813566098),(1369,76171292834334579537576138),(1370,76171182131347190535807180),(1371,15503966391),(1372,4381495706021261461097490666356870),(1373,423381797829820433),(1374,76473745650166570851860680),(1375,999920078252826699),(1376,563001634830376992),(1377,4169432579004432842784),(1378,481935193277063182),(1379,9335169527061367455956),(1380,103366642786331),(1381,544757697290793403921059741836),(1383,1657391190909780009),(1384,8670969634721742938251),(1385,132506990485703),(1386,1094504467595583690),(1387,9335160520411197120690),(1389,1067481768373346442),(1390,1108012517094400166),(1391,9335169527061367193780),(1392,1657391190909968464),(1393,73450951463264434129682638),(1394,29319919527915763213221910),(1396,846779545692643467),(1397,226503757856800),(1398,8929224051753676865738),(1399,8892344075504718610592),(1400,76171219020326789786992841),(1401,102816418193576),(1402,1058449279075852442),(1403,9298244509318174744777),(1404,73148756843296081651073229),(1405,9335169527061703000269),(1406,579423041886100374585972310154),(1407,1094477526137757862),(1408,534854176828936409132123234440),(1409,1085496717980852429),(1411,1441220604597854240),(1412,1139547610493149365),(1413,1139539913106481325),(1414,1139547609687875765),(1415,8929070911221921120426),(1416,76171514222288909100523721),(1417,522480785271013458),(1418,9187586568370605449397),(1419,842273747780214938),(1420,134706416558269),(1421,8892330556458291241158),(1422,1121529912375042229),(1423,9076892583234062663827),(1424,1837514832891961416),(1425,139104597278893),(1426,139104597016685),(1427,10551960978765352484889),(1428,8191340771957957787802),(1429,1094478076094898330),(1430,9187586567820447015093),(1431,599234011597371693571340099786),(1432,131957033582792),(1433,8486502192334641946826),(1434,1058466323519676623),(1436,76473745677191467822153941),(1437,1139544861915447469),(1438,1103511116020621519),(1439,8929224051753676824781),(1440,194071386488912),(1441,8191291231262544846987),(1442,8265136760399987286172),(1443,1139516821147631786),(1444,202325776801900),(1445,869298094524833937),(1446,1121502422705299616),(1447,121510599155912),(1449,9187586567821520969938),(1450,8966117539350199099539),(1451,9298244509318241714379),(1452,76171514199766512648708300),(1453,1107986125593714823),(1454,1112516115446710407),(1455,9076843046386135392391),(1456,1121523315305160857),(1457,16510574799),(1458,130306356682952),(1459,626472622208523650349258932396),(1461,579423041812304392191592726729),(1462,9335174032858675609781),(1466,133055135768755),(1467,1121520016837714127),(1468,139104597016749),(1469,1135041812513890484),(1470,623997044508990752148120076468),(1471,16711925943),(1472,34156139337734042255884305),(1473,233661858193488),(1474,1121523865061097655),(1475,116009685147786),(1476,103366643630219),(1477,129205167079578),(1478,1094503917571096746),(1480,14020088505352482938909),(1483,11806479223652350337056),(1484,123709890822301),(1486,102816485294234),(1487,423374103060414493),(1488,113809252540550),(1489,1108019114164297941),(1490,129205234262170),(1491,1094503917571219669),(1492,999912930287337611),(1493,119861331779730),(1494,1035927981263011974),(1495,109412816633991),(1496,73148683056319786812907727),(1497,999920078253801619),(1498,1112509519048122522),(1499,614092919657974896442501152946),(1500,8670987648019868237962),(1501,8302034753246746378385),(1503,106115020071065),(1504,1094478076094660755),(1507,869295895300276381),(1508,869298643475431581),(1509,9298086833846011830353),(1511,1121529913046163637),(1512,103366643761299),(1513,1288079523354746894),(1514,1117028513717313716),(1515,9335052420824927109274),(1516,5111781311226121239406186403037387),(1517,1135012671898673308),(1519,846779544618852486),(1520,74357904041848494076903570),(1521,127005942538390),(1522,801725404456427581),(1523,2398324448454615703574),(1524,79172421296209),(1525,9335047917215567814715),(1526,1612398074918617126),(1527,986402131404865678),(1528,13651113095330943262802),(1529,1612416766616289318),(1532,102816283992218),(1533,13872514559911175979064),(1534,131957302051020),(1536,133055739748498),(1537,76171219020329538498928782),(1539,128108541304966),(1540,14020088509751939129404),(1541,126458401448070),(1542,13651113095330943262770),(1543,9335174031210683580598),(1544,8191340768108727459987),(1545,1139544861915439277),(1546,129207784546474),(1547,1657386792259280913),(1548,1040455772025577638),(1549,9076838540037661704326),(1550,9076892588182670459046),(1551,102816753819818),(1552,76473487157030168680571050),(1553,121510666330258),(1554,139103993348269),(1555,12550774938),(1556,1135026963334570077),(1557,100616723611783),(1558,9150287705671201398812),(1559,869297544769216672),(1560,9335151511563211866284),(1561,9335133471323024957600),(1562,1139513522210095274),(1563,8670987648019868377226),(1564,129207784521915),(1565,614092919658015431038170742962),(1566,1135028616763613340),(1567,1080994218401956011),(1568,9335133493863080468661),(1570,121510196109458),(1571,73753441132047226266411154),(1573,132506923581613),(1574,75264709168105197135134887),(1575,12987016787981905813536),(1576,1657391190910009447),(1577,134705611301043),(1578,1139547610761617589),(1580,1121523865061089449),(1581,1139544862318485692),(1582,104576031423286146071388186),(1583,8191345281055680061597),(1584,1094503917571219657),(1585,1121531562649469097),(1586,8043735295270669844679),(1587,609122721168231740982466625682),(1589,1121524415823773900),(1590,1058466322915647630),(1591,10469466139),(1592,1117024664621293736),(1594,123155503849561),(1596,824257149509230734),(1597,128108541386920),(1598,1080981022584717456),(1599,136354475475033),(1600,9298212923638247186507),(1601,9076901567341157327014),(1603,1067447679351627914),(1604,626464157735231702525732356240),(1605,8892344075503443116185),(1606,70730351783723065471516810),(1608,842270998061596815),(1609,9076843042536300937305),(1610,127005674012839),(1611,134705946517685),(1612,13577943152317631799376),(1613,1013430323420307610),(1614,65288783476248604570755208),(1615,1139545409590984885),(1618,76171477328801312108085426),(1619,102265051635847),(1620,1058466322848104590),(1621,7600761199081552486428),(1622,869296445190406312),(1623,106115288719532),(1624,15235530935),(1625,981899631557959818),(1626,9187577558970179969191),(1627,9187577558970179969174),(1628,74962477695182193261084838),(1629,9298276032309361516649),(1630,594279229125663118201359810704),(1631,8265069165717538734161),(1632,9003024521244875137083),(1633,75264709163601594420748469),(1634,9298240006267967209642),(1635,9150675058121249792105),(1636,12953526455),(1638,138554706436213),(1639,13355924648408021327914),(1640,981870491076845706),(1641,1013430877135913114),(1642,846779546229514387),(1643,106115557187752),(1644,828762948696875158),(1645,846779546229465235),(1646,1067456478330634413),(1647,1139540463198101692),(1648,129758144512187),(1649,9150666051479267631272),(1650,842273747646120104),(1651,9298249016208954138736),(1652,869297544702107815),(1653,2250764014361141116938),(1654,2767286362523029561384),(1655,8043694750228364476572),(1656,8486515703133456908449),(1657,41875550232383128860478830525384286350),(1658,986403781008244890),(1659,8191345281055143190685),(1660,6899906535768945041562),(1661,93469629620359),(1662,9076892561791237152903),(1663,74355837817346209910939783),(1664,614086269754247216448298090648),(1665,995412080042664082),(1666,76472860120873839417770122),(1668,66800641758581733673107611),(1669,1107986675684991111),(1670,1121531561172869304),(1671,7674777890850203615367),(1673,9076640358562769748115),(1674,9076626847213796155539),(1675,1058470169796722827),(1676,76473708765688922161774772),(1677,16174710952),(1678,1040454121818611890),(1679,127005942538418),(1680,4990074455159214701362999068164122),(1682,102816753746090),(1683,136901614297260),(1684,1139513522210095258),(1685,1974452),(1686,136904701649103),(1687,1004403333560213654),(1688,103366643785875),(1689,9076626847213997572243),(1690,86446239585475346231984142),(1691,1139547611231748280),(1692,9187577554573475643545),(1693,8486484121854260568154),(1694,8265123242997524987979),(1695,32342160285471893740584982),(1696,1139544861982597307),(1697,1121530463808970936),(1698,12215058455),(1699,123154966257689),(1700,1139516820946329760),(1702,1441187618913443865),(1704,1135039063398908045),(1705,1103504516803125429),(1707,1013431426757140633),(1708,1013431426757107740),(1709,837769598330101899),(1710,544987236320862240),(1711,4612194984015461736465),(1712,14630215707),(1713,1044962122311188615),(1714,1974336),(1720,9187586568371209437337),(1721,1474672),(1722,9187586567822125097129),(1724,10469515297),(1725,123709890977820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451797,get4 s2451797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba2177c52704c1 0x206429f831301d6 0xcfc17688150692 0xba640d80011252) (w 0x1e1c4c98beb101d 0xe5c3f08d2b0622 0x88c2dc89870b3a 0xb9c2db858e85db)) (q (w 0x182425d85e9110a 0xc14332867d0d02 0xc442d380728623 0x1a540d287510d62) (w 0x1e7c1328309056e 0x8bc695878706a2 0x228440b80010502 0x1e2c3b287490d0a))) (q (q (w 0xbb440a85370fc2 0xc4c37c80eb061e 0x265c4b8881310fa 0x24a414082e90c7a) (w 0x206c40b80011022 0x34aa039c2d70fda 0x1a0a075c0010582 0x28243c384bb060a)) (q (w 0x18942ee865d08d2 0x18dc40b8d2b1612 0x1cc40b80eb0002 0xb5c3f688111252) (w 0x3ae071800880e7 0xba649483330fd9 0x314420182b70b69 0x22c4184830706a2)))) (q (q (q (w 0x21f43c386f90eaa 0x206c40985870fc2 0x1adc432880e85db 0x21f434288b11142) (w 0x2f8c06b88111252 0x204449487e105da 0xbb6332881b0002 0x20642358a2f00bd)) (q (w 0x103c0da80c50f3e 0x1e1c45887cb0812 0x21f43b78755173e 0x2a742af82b7056a) (w 0x206c40889291026 0x13bc5fe405f8fc2 0x1f2c182867f0cfa 0x14fc2f98b9f0f0e))) (q (q (w 0x173c3f0829d098e 0x17c31e80010382 0x1fb400082e905da 0x17e03982d71252) (w 0x3162e08209136d 0x1ffc1a883fd02b1 0x14f449083e90412 0x7a42cf85a1018a)) (q (w 0x1a241528d270b82 0x32da062c0010c6e 0xf14312886501ae 0x1adc207880f0f3e) (w 0x5662e780010fc2 0xc140ac8c991109 0x1a143c387551142 0xe3c598415990fa))))) (q (q (q (q (w 0x5620dac9051a6e 0x3164088929018a 0x18942c0838f0cb9 0x2e120acc6371612) (w 0x27c42a384690aba 0xf14130879f035e 0x1cc43a0813102b2 0x206429b887d0f1a)) (q (w 0x173c4088929036a 0x4c640980010c6e 0x11a42ae87390f3d 0x330c4828d37078a) (w 0x30c2174c6370b9e 0x9840d5862504da 0x4c40e0829d05d2 0x18dc06288150666))) (q (q (w 0x403985cf00be 0xb5c3f688111252 0x1ce1258ad680bf 0x1ca062c5bf03bd) (w 0x18840d640738c76 0x1e2c3a485928263 0x5e402f41df8a6e 0xa7202fc7ed1022)) (q (w 0x207216bc26d04e6 0xba63f687e11582 0x271c2a1812711d5 0x1b343f0805f1236) (w 0x14f4133800109ea 0x13d4000881d0d9a 0x13d4366412785d2 0x15141bc864684cf)))) (q (q (q (w 0xeec2d785650922 0x19b422380ab047a 0x21ac5f88c0d0de6 0x1cfc49f878911ee) (w 0x14dc37c86fb0dfa 0x99c40c8ccd160e 0x1fb43f0881d061a 0x204c17480011036)) (q (w 0x2055c127102a 0xba405584f5156e 0x49e2818d608157 0xba211ecb7f0001) (w 0x40558637139a 0x16e42df84248157 0x237c29789eb0752 0x1edc275818b0d02))) (q (q (w 0xc1418582b90f96 0x1be4174c34f06a2 0x206c055805f10fa 0x23a176c7e10fda) (w 0x1edc0c588df0752 0xd445cf82b90f96 0x17c3c8869b011f 0x1f8408c87ed1036)) (q (w 0x203c43e86f90156 0x2674084808e861f 0x1e2c34d87490eca 0x21f429b86f90f22) (w 0x1354344863d1026 0x20641768815061e 0x17c00087e10d9a 0x23e3f6881b0156)))))) (q (q (q (q (q (w 0x35c4be80071561 0xbb627f886500de 0x34aa047c23d011d 0x14dc2a3855d1612) (w 0x8f60d781c11026 0x4541ce82e703bd 0x1a54364876b06d2 0x151c2b1837b0d1e)) (q (w 0x204c40b8537111e 0x340d781c1047a 0x1d943a084ff05da 0x1e2c3c68a2b1142) (w 0x18dc32086650d0a 0x46400088151032 0x55c54f423d8fc2 0x17c28185050fda))) (q (q (w 0x8bc3cf42e7811e 0x1e4434d8a8905db 0xe74113804a861f 0x70403080c5102a) (w 0x2ec0a6404b8002 0xa8c558818f0162 0x28ac55d80d70f3e 0x204c0e0820d0096)) (q (w 0x4187881718a2 0x55c3aa880f0ffe 0x140c28281271036 0x1a042d38cc10d0e) (w 0x1f8418587cb09d6 0xc14055805f0fda 0xbba025c08f05ce 0x8f2030c0011a4e)))) (q (q (q (w 0x13ac34080610b82 0x7dc66087cb0c4a 0xc14184830b060e 0x2ac3f687e105ce) (w 0x23c281880f0d0e 0x246c025c04b00be 0x4d44d0834080c3 0x14b413d84590966)) (q (w 0x27b4340867b158e 0x4366806109aa 0x12c27a80ab00be 0x1d343818a1a811f) (w 0x28641cb87b70b1a 0x23ac20b89bb1666 0x16e42e288150a6e 0x23c2d3881b0fda))) (q (q (w 0x1b3440c805f09aa 0x13d4344863d1026 0x405580610096 0x314434c82e88163) (w 0x169c40d81c717fa 0x204c05888eb102e 0x1f8436686890c7a 0x13d402f87ed0002)) (q (w 0x2ac030808f0096 0x402584f516fe 0x1860ca809c8097 0x23e3f680130095) (w 0x12c3f6817505d9 0x2ae15f8c9c813b 0x86414f80f70145 0x3340a982d704da))))) (q (q (q (q (w 0x286403483c5057e 0x27c05540b18a66 0x4058851d078a 0x5ac3e5868702ca) (w 0x5c43db81750f3e 0x1fb4025805f011e 0xc341a5881a818b 0x15415840f7903a)) (q (w 0x6b440a80090146 0x16a4063814501ca 0x2a6c08381050afe 0xc3407b82cd170a) (w 0x205c34387e1103a 0xddc28c84bb013a 0x13941b180350156 0x145c0ba879f09d2))) (q (q (w 0x1f2c0b887b7018a 0x1fb402f808f02d6 0x276000804b02ca 0x14c0d6806702a5) (w 0x54a055c2c9057e 0x41c019809900a6 0x147420e80cf0156 0x1f2c3cf87b70162)) (q (w 0x1a1c0b5817502e2 0x17c3f68001011e 0xce04e804b02ca 0x27401984eb1af1) (w 0xce025805f0fda 0x1fb401984f50025 0x5c14d40338096 0x1f6200bc26d0352)))) (q (q (q (w 0x542025c7d50c16 0x1c44b14053990e 0x1c60f78ae880bf 0xc02047c6871149) (w 0x70460d4099840e 0x2ae28387a0813b 0xd42058c441096d 0x1bd418f40c58552)) (q (w 0x49e0448a2281ef 0x33ea0abc5c30b41 0x17ec00c418f83e2 0x7b40ab41f78bea) (w 0x8f6045821c82af 0x26cc3ce83fd0f51 0xba621481ac85cf 0x122a176c10d13f9))) (q (q (w 0x197432d845d071e 0x1f044e087b285df 0xc260db8a54860f 0x1a1c546430b8d0e) (w 0x1894169865c861f 0xfdc1ec43118d0e 0x170467785a08627 0x6b218fc50703da)) (q (w 0x6b2199c907065e 0x168219fc32f0656 0xafc0d64341875e 0xcbc66e43498592) (w 0xd060fa83408697 0xa7a18fc32f063d 0xbb21a4c6870692 0x128418042ed8986))))))) (q (q (q (q (q (q (w 0xd6e19782071646 0x1a1c30c803b14cd 0xda61978af48077 0xc0204cc32f0131) (w 0xe66197837b8402 0xef6250832f0b8d 0xf0602d859915b5 0x6b412a809915bd)) (q (w 0x2660d3832f05fe 0x9821a4cce50691 0x15b433043e9837a 0x102e34d8bd2880b) (w 0x221448983b90931 0x2220fc4bf0f16 0x2a5a214c68719fa 0x7ac180442b8d0e))) (q (q (w 0x111e1fb80a2886b 0x11260d68ce51a51 0x230a21ac32d0869 0x9c40d6444b8d0e) (w 0x52e034814a889b 0x982227c57b0cc1 0x1a1c5c2890503a2 0x73e0e782a088a7)) (q (w 0x7a22ec25319a9 0x2aa424b401f8d0e 0xb6c22744778932 0x228c2c8444f8d0e) (w 0x20142d4880688f3 0x127619481ac8923 0x412250c1810f91 0x167a0e7c2c9039e)))) (q (q (q (w 0x1c2c3e344c78422 0x127e24f86808997 0x1f1a26dc16d0f8d 0x8040d644e58986) (w 0x284c10482348403 0x68c40e4235977e 0x5dc3cb41a38f3e 0xcd461844e982da)) (q (w 0x9ec2ff45498356 0x1f9a136c68704da 0x217460b4563982e 0x15a60b487ce8acb) (w 0x1a1c14f830f01d5 0x15ee63787e08ad7 0x16be0d586211861 0x16ce17f89070251))) (q (q (w 0x1eca2dac2ef0cfd 0x221a2dbc17902e6 0x34dc13045b9881e 0x16ee34381bd0aea) (w 0x170e3da84751015 0xffc3d684750f29 0x170e28885130b86 0x1e5a2e3c2c116d9)) (q (w 0x5ee0bd87b10306 0x17663e1847510a5 0x1f5a2f1c9231039 0x133c40645eb899e) (w 0x133c3e945f58f92 0xedc6874615909a 0x17ae2f588528c2f 0x5ce0bb81730f29))))) (q (q (q (q (w 0x19ba0bbc4911019 0x124640e881b199a 0x5240a7846501a5 0xcee19d8b4a8c8f) (w 0x2dd2334c01b13e5 0x138462f82ff09b2 0xff444344d98242 0x204c66688948cef)) (q (w 0x281c4244679902e 0xff42fa4683909a 0x32ea28ac5110a2a 0x2204326804b099e) (w 0x17ac341878d10d6 0x18f41f4404b8a22 0x8c43d643e98352 0x17d6405888707fe))) (q (q (w 0x21e2326c6831095 0x1eb444587a90f56 0x1a965bc8c308d33 0x224a355c3391675) (w 0x18ac35546b18abe 0x6b2315c3390b82 0x4343f146ab977e 0x38c50146b38f8a)) (q (w 0x1ade2d48c508d6b 0x1b0e3d787a70f52 0x21244208ce71819 0x1b4e20789c28da3) (w 0x1b5650f88650f99 0x1cc428a86151411 0x16a4519451590fa 0x1b5e0eb85548c2b)))) (q (q (q (w 0x1ffa36fc4cf0e39 0x10c40e41a38346 0x1b863cf88170f96 0x222c4e146e58a16) (w 0x2f2c2678caa8dd7 0x1ebc2dc884c8ddb 0x1bbe30588948b73 0x10d2378c2131aa1)) (q (w 0x141c4c04435823e 0x1bd61398c408de7 0x35d21efc4fd07bd 0x6ac31546f78c6a) (w 0x2de05b8cda8c57 0xb821fdc4f907f5 0x6ac04c42e189ee 0x13e62718a0c8133))) (q (q (w 0x5a37ec4551979 0x61c1d4401784e6 0x114e16584528753 0x2b922ddc2cb0b75) (w 0x14140d844fb89f6 0xbb627b82ec8363 0xc0226cc33109b1 0x13f451444f79a12)) (q (w 0x14062808aba8e17 0x1d7a386c63b19f9 0x18cc596471f8c76 0x1d4627e8c5c8e43) (w 0x2c4227cc61f09f1 0x18ec45b475b8716 0xc36186887e8ebf 0x16ea229c1a908a5)))))) (q (q (q (q (q (w 0x5b417645bb8352 0xbb60c08a3e82db 0xf8223bc4fd08ed 0x24c40d644fd87fe) (w 0x200c40488788ecf 0x1b4441c476b900e 0x103c34c46d19096 0x115c1b08afc8d33)) (q (w 0x327a3b8c94b0882 0x137626e867f15f6 0x35223cec3650729 0x1d9424a47a1857a) (w 0x2cf463e44959226 0x27e44cc862d0a56 0xaf4617462d89aa 0x14c4540848c8f4f))) (q (q (w 0x224c5038cba8f5b 0x1f062168c5e8f6b 0x134c20e8a190a61 0x2bba3e6c06109a2) (w 0x34d223ec52d08fa 0x1eb23eac7910d36 0x1eb64f3853116d6 0x1f5e63a885d1125)) (q (w 0x21e23ecc4d50a5d 0x223eecc5110de 0x182c3ee47e784a6 0x20bc416882b0b52) (w 0x205a3eec8351062 0x21f4443876f0d32 0x8ac0b28c7f0fba 0x20ac3aa86b68fbb)))) (q (q (q (w 0x21f441a882f105a 0x5943ee8a130dca 0x1a623eec81b0456 0x21f444386830ede) (w 0x1a0e63f82a502ca 0x63443e87310095 0x31fc15281650d06 0x281c418404b858a)) (q (w 0xa940258683906a 0x1a62025c2c518fe 0x221c3b785eb031a 0x20cc425887d1412) (w 0x1f741628c7f0096 0x89429f8ce302ca 0x17ae0f887668097 0x1dbc26086991049))) (q (q (w 0x21f450485b9110e 0x20aa2dccc7f02ca 0x20d4418882f0dde 0x1f7663f85b90ecf) (w 0x5943ee8a130dc1 0x221c0c48c748dc3 0x6260b282e70346 0x20bc3d185651001)) (q (w 0x137c43e87550312 0x8ac40d853d0dc2 0x16e426f81888347 0x24e450441898a7a) (w 0x137c28a456598fe 0x1a0c0c4818d0aca 0x31fc152853d02ca 0x62602581a3058a))))) (q (q (q (q (w 0x6b42fa8919104d 0x31fc0c4883310a6 0x14f40d182bd058a 0x2adc025822502ca) (w 0x224c3da8cc68097 0x31442d4881c8313 0x1d5440b88151026 0x17aa0c6c81b10fa)) (q (w 0xc5424841a3843e 0x14ac25d881d0f96 0x1d543be85d707ee 0x205c234855f10fa) (w 0x206c3f086791026 0x8940c681a30a2b 0x12e55b804b0322 0x63619181f11989))) (q (q (w 0x20546668c091039 0xc1440b887d0efa 0x63428a41a39036 0x12a0c6c53d0346) (w 0xd62025c22d06aa 0x335c10f8225195a 0x145602581a3844a 0x206c3b3817b0dc9)) (q (w 0xd620bdcc7f0456 0x8940d68353057a 0x1a6c50f4565843e 0x1b943c887cf0fca) (w 0x13a42b487a28b73 0xd0c00b80d70b72 0x15940bd82c506b2 0xd6200bc22b043e)))) (q (q (q (w 0x89400b8cc91792 0x5e0258515043e 0x1594664818d06b1 0xd6419b804b002e) (w 0x5e02582251992 0x5a025c1890c99 0x1c1200bc6cd045a 0x54389417b881a)) (q (w 0x11c36540158a8e 0x694203817a8313 0x63661687ce82f7 0xfa2162c21707e1) (w 0xaf45e342c38586 0x4240b28a2a866f 0x394004434381ae 0x33a41a1829a87d3))) (q (q (w 0x339468c8d2906ae 0x5c1938225043e 0x18ac11285ea8687 0xd0c3d38d18880f) (w 0x1b3400b8407064e 0x2c946284343845a 0x27c43cf440786aa 0x5ea206c791119a)) (q (w 0xaec2eb860d0b5a 0x1e8c42e889518a2 0x20cc41687b90fae 0x24d420688311056) (w 0x99440b8c7f0f1e 0x59410f8225035a 0x1a7c409417b8456 0x204440d881704cb)))))))) (q (q (q (q (q (q (q (w 0x1e3c49a817b0326 0x18241aa86a482f7 0x205c3c6886b10f2 0x36438942bb9026) (w 0x287c60b846f14a6 0x1f2c3cf87b70a6e 0x1f8440a837d1032 0x31442eb83bf0576)) (q (w 0x205c40d88130abe 0x5ec0c881970332 0x1e4434d8165002e 0x1e3c49a878d0e82) (w 0x8ac0ce417b8686 0x11be30484068577 0x10344158833112a 0x1e3c49a8c7f02ca))) (q (q (w 0x5c15d833b102e 0x5c0bd862b195e 0x24d4132881a82f7 0x64c40b88110f1e) (w 0x1d54203417b82f6 0x204c44a887d0c12 0x99600b88171036 0x24d4076846f0c91)) (q (w 0x1e343c78a2b10d6 0x204c2af87b70af6 0x99440b81651036 0x5c0bd8191032e) (w 0x23f20bdc6cd0686 0x8b400b817b0f42 0x85417e4017956e 0x996672829d02f7)))) (q (q (q (w 0xaee2af898f0d85 0xaec41f86eb106d 0x21ac34c88868577 0x157c5fd433b8f1a) (w 0x1764431876f0f7e 0x12c43e847510be 0x1ff437787f88687 0x21e2203c7f30fee)) (q (w 0x1f0c3dd87bf0c16 0x2f42206c76f0f7a 0xae4206446f8422 0x142c63f834310fa) (w 0x5c2858c7f080e 0xc1417d43438d9a 0x49c1108ce50f0e 0x1dbc1fb876b144a))) (q (q (w 0x21f4443833b0cee 0xbee0f78017080e 0x40a206c97f0e45 0xe141c481ad0192) (w 0x6dc11083f306ea 0xfdc3b5829b010e 0xcec33b876f054a 0x94c43e804b110e)) (q (w 0xd0c17d800901c6 0x12e00b840702f2 0x1f4c41287c11625 0x28c448c85370976) (w 0x40e41c88411412 0x2217dc1ef0819 0x7c42cf8cc508de 0x5e408142fb85f6))))) (q (q (q (q (w 0x2134673884905f6 0x14f400b84070096 0x1cbc2d886488097 0x204c6668b970abe) (w 0x1be43b787ed103a 0x11c4235801710fa 0x40c00987ec8207 0x1b340258817002e)) (q (w 0x40e00b80328097 0xcbc224404b8096 0x117400442fb8602 0x2bfa19dc33100e2) (w 0x11221a1c1b703a6 0xbfa17dc2fb03d6 0x2a9c2f643898fce 0x12ec26187650fde))) (q (q (w 0xff429b88850f16 0x49c68b87eb0fea 0x1f1c0d687f9036e 0x95429e823b0fe6) (w 0x313a203c1ef0606 0x1ffc40787cb0986 0xcbc3c38406881b 0xc0418283310656)) (q (w 0x3142203c01703de 0x1c3c34a878703fe 0x225415b82b508a2 0xad643e87550d62) (w 0xec215bc4070205 0xadc02541f383e6 0x100c20482b4856f 0x103215ac8871412)))) (q (q (q (w 0x49443e87310d1a 0xcc0288059023e 0x336215bc2b7002e 0xcbc1a681ad054a) (w 0xe240758d29060a 0x101e00487b704a6 0x1be43f682b508ea 0x40c409801710fa)) (q (w 0xc0a206c2b70096 0x1fba224c1f104a6 0xad615a8a0909ca 0x23fc00686af01c1) (w 0x1f2c20f8bd31456 0x3863c8869b101e 0xad423a846b08e2 0x48c08d88130502))) (q (q (w 0xadc00480a50212 0x5c019840d002e 0xade0bc84da856b 0x1384259433b8676) (w 0xcee19d8032881b 0xcea228c3310711 0x12e15a804b002e 0x7bc18083050f0d)) (q (w 0x206c0258816856b 0x18ec12b8b1e8097 0xcee1d5868c84af 0xad600b82b50fd9) (w 0x17a421883bf0485 0x333418b84951466 0x1ba43c58491103a 0x206443e877d0f1a)))))) (q (q (q (q (q (w 0x117602d8b428487 0x2212237c9191039 0x90e26085370486 0x2052248c4490011) (w 0x1fb440988190486 0x11bc2358471103a 0x11be26187ca8487 0x124412184511412)) (q (w 0xa0400b82e5056a 0x11d42b38406892b 0xa0412187ed092a 0xad424882e5002e) (w 0x90e081880f0d9a 0xad643e86f91319 0x2c4a1c4cb890711 0x1dfc29b84bb154e))) (q (q (w 0x204c40c8ccd102a 0x90c1c48305103a 0x12440f883b0880f 0x90e121853d080e) (w 0xcac1d8c2290359 0x90c1118389080f 0x90e00b80330096 0x90a24ac33d02a1)) (q (w 0x49400442438d9a 0x133c3e344db8246 0x48c00444e18ffa 0x2824237880e89cb) (w 0x90c004811f08df 0x145408d846e8a2b 0x2a424b446f8486 0x3842618a2b0e56)))) (q (q (q (w 0x38640787cb0f22 0x4241408009023e 0x11c423584750486 0x46c070449788de) (w 0x90c0848281092e 0x11bc238846b08ea 0x386081824309b6 0x40e02c80510d19)) (q (w 0x90e05d80bd0c0d 0x1fac237c537199d 0x5c11785bc88eb 0x38602580e10a16) (w 0x22434644979036 0x18dc4e64515875a 0x159e21b88e88acb 0x8e22b4c3a5139d))) (q (q (w 0x9cc14d45b183a6 0x26e409a89f88b73 0x329c26f8b35167a 0x31b46548a4711d2) (w 0x6fc045897d0756 0x24a44e689970c76 0x1c322f5c8eb0006 0xd7c5eb45f58ebe)) (q (w 0x2b1c17b832b17aa 0x13d412d86810cf6 0x14dc2af89488c1b 0x20744b88813102e) (w 0x206c1408c3f0c1a 0x226c31d88150aca 0x8f40ed89290c7a 0x23ac2f589cd037e))))) (q (q (q (q (w 0x6b419584dc8c57 0x105c4d582290e22 0x22c11e81e50c56 0x18ec31e889b037e) (w 0x159449484f5139a 0x27e2315c5eb11d6 0xeac2d28ab505ee 0x31c40ec8d0a8c9b)) (q (w 0x7141b885590de6 0x10dc32689970a7a 0x23a45948897167a 0x290c20984110d5a) (w 0x17ac31583ab148e 0x159449484f511d6 0x17ae0df8a7c8acb 0x18ae10e81d315e5))) (q (q (w 0x24a427a88e91485 0x15962b2891a8cf3 0x2062341c1ef0605 0x87c2e446959282) (w 0x18a419c86c08d33 0x1a6433d8681158e 0x30fc30646298c6e 0x71c09182530606)) (q (w 0x18dc48d892911d6 0x183431480328c1b 0x99c47581c704b6 0x244e6891b1252) (w 0x227c508460d8aca 0x294a34cc55f0c53 0xfb43be83650e7e 0x2ecc25d86ad0e3a)))) (q (q (q (w 0x1a7e29b892909ea 0x14dc34f83970d31 0x183440e85a91032 0x20544e686371036) (w 0x204c48d826711d6 0x18362b28009102e 0xeac26f825b1765 0x159427a80090c1a)) (q (w 0x23ac48d82670a7a 0x24744d48a048c1b 0x24a447581c704b6 0x29e212dc0071236) (w 0x110234cc007024a 0x13d425c84b509a2 0xeb4081869f9252 0x1834133891b000e))) (q (q (w 0x99e47584f50aca 0x1836335876317e1 0x1ddc59989351481 0x11a44a08879072e) (w 0x1abe2af85a909ea 0x1ac62c687470ba1 0x1b0e2d4895117e1 0x6ac108899913f1)) (q (w 0x1722365c4d513da 0x13d44f686cb1762 0x1b8649481c709aa 0x1a7a372c36115f1) (w 0x241d68a250d9a 0x24a420b856509ea 0x1b0234fc91b04ce 0x12540d646eb866a))))))) (q (q (q (q (q (q (w 0x47420682290166 0x1ca4035822d0336 0x95c3658c0b07e6 0x273c50c850f0a76) (w 0x13d426a89bb0a5e 0x24a420b87790aca 0x1a7c003891b04ce 0x33c42a18bd88167)) (q (w 0x24a420b8779139e 0x150c578411d9236 0x4cc2978b330eea 0x24a420b877909ea) (w 0x8b413342579236 0x79406481ac881b 0xcc12983030182 0x129c206819b01c6))) (q (q (w 0x15f43948b1b0946 0x15944fa8c03180e 0x13441b184d70d3e 0x2cc12b811d1376) (w 0x246c27a84170ef2 0x1692059c2671252 0x150c19d80c1842e 0x13d448889970166)) (q (w 0x2ce48d89290aca 0xeac2e5838f16ad 0x2cc47542679666 0xeb451284b48167) (w 0x2cc31e89cc8677 0x2512206c7db0167 0x13d408e84958116 0x13d424a411d8012)))) (q (q (q (w 0x125434a8812892b 0x11a4004811d102e 0x20740e389cf1036 0x2474494852f102a) (w 0x13d4258839711d6 0x12560598000823b 0x13d424a899f0239 0x155c64883f2823b)) (q (w 0xe141c780bd017e 0x99c34a8816817f 0x12341cb80bf1026 0x47422a844115da) (w 0x206c50c8469092a 0x23ac0e384f5139e 0x205429f881d1252 0x13d42a18b2e817f))) (q (q (w 0xcac653411d91d6 0x15c40d684dd067a 0xdc400e85570ade 0x18fc4e6433d928a) (w 0x14fc059833d09af 0x47405f86e10d96 0x23ac49481c7139e 0x205fc4f50966)) (q (w 0x2cc05f8009133e 0x2fe27a88eb0676 0x8642ab863f1221 0x12341c7838507e6) (w 0x47429f80bf08aa 0x13d40598a19139e 0x14ac49488eb038e 0x1ac205fc92909ea))))) (q (q (q (q (w 0x2a8a08ec5a90a6e 0xc1a0e3c19b0bbe 0x192c18282a506b2 0x1d6447b886b0cda) (w 0x15746b143078eae 0x205c2d485d1067b 0x206c2068307071f 0xc1e23488170b52)) (q (w 0xc1c40986af1031 0xf9c24a899f0012 0x14a422a891d0962 0x205c20883f71432) (w 0x24a405f88e9082e 0x333440e84f511d6 0xc1e40a853f1036 0x97c50e826f08cd))) (q (q (w 0x19b40ed830505fa 0x1d5c49f88f70b22 0xf9c004838f0eaa 0x2474258899f072e) (w 0x13d447483f70166 0x205c40a85a90a7e 0x23ac49480bf082e 0xf9c34c800889bb)) (q (w 0x1a621b8c4f506e2 0x2d7444c450f875a 0x14a649484170826 0x14a41cb84af08f1) (w 0x24fc47b866d060a 0x241c787550eae 0xfdc26e843906e2 0x20542d4853f11d2)))) (q (q (q (w 0x24a405f8417102e 0xe3e27a88eb0a1e 0x206408e8abf0d85 0x205c1fb84f50abe) (w 0x23ac49480bf082e 0x205440d8ccd103a 0xc1c1c78494823b 0x333440e811d1026)) (q (w 0x22c379411d9036 0x125456883710012 0x13d42a18bb3017e 0x47426f853d11d6) (w 0x23ac49480bf082e 0x4746968928823b 0x1d544e1430791d6 0x25ac29b8a11127e))) (q (q (w 0xfdc2588397139a 0x2fc40e8417102e 0x24a408e88eb09ea 0xdc61838813102a) (w 0x1c5c4ba83bb0745 0x90417e8693060a 0x17b40ed80470476 0x24fc3c48a110b1e)) (q (w 0x2c2d489c30eaa 0x14dc24a850f0012 0x10e44d489d912d6 0xc1c4098371085a) (w 0xfdc1ed848f102a 0x105c40b840d0826 0x2fc5bb881d11d2 0x24a408e88eb09ea)))))) (q (q (q (q (q (w 0x137c555853c808f 0x13d420b811d008e 0x11e4758929017e 0x1fb4156833d1585) (w 0x267c0e380091472 0x12c41f3849509b2 0x106440b840d07ee 0x1b8446e81651036)) (q (w 0x11c12d853f09ea 0x23ac49480bf082e 0x2cc502845909ae 0x2fc20b88e90822) (w 0x4764758929008e 0x1fb4156876d06a1 0x19fc2d38495064e 0x59408e8b3d0cf6))) (q (q (w 0xfdc40d86e111ba 0x23a420b8817081a 0x24a402388eb017e 0x19344ca8688823b) (w 0x188c2a184b5092a 0x23a4023811d157a 0x2fc20b84130822 0x246c49484f511d6)) (q (w 0xab412e87ec808f 0x2fe20689290566 0x23ac19d8bb31219 0x1b6c000411d89ea) (w 0x205a0e3c08b0012 0x204c13380bf1172 0x24a44e686390a5e 0x205447584f5008e)))) (q (q (q (w 0x906234881d1036 0x250c12dc2b30f6d 0x28644e686391026 0xfdc20b8411102e) (w 0x11c49484690482 0x206c40a840d11d6 0x9bc0684241903a 0x65c2338bb7015e)) (q (w 0x19243f686090322 0x1d64381886b06a2 0x204c2af85d10ec2 0x10dc25989cd0c72) (w 0xfdc4748165017e 0x11c059852b0a5a 0x205c2d4881b09ea 0x24a447582411376))) (q (q (w 0x27fa068c815103a 0x2ed433f8bb7026a 0x90631c84370c3e 0x11c05984f5038d) (w 0xd8c1c2889d11d6 0x18e419d889b0482 0x2cc295852f139a 0x24a4068804709ea)) (q (w 0x13e447441c791d6 0x23ac0e384170822 0x346023892901a2 0x23ac29585690239) (w 0x71e49480d109ea 0x2ddc30d86dd13b1 0x71c20b841311d2 0x24a4068863311d6))))) (q (q (q (q (w 0x159c08e40d1808e 0x3444758543112e 0x11e48d80471252 0x3460238d7b1251) (w 0x1ab427a80bf0a61 0x2fe49488eb008e 0x11a450c825b0c95 0x8ec0ad411d9252)) (q (w 0x12542ae83030aae 0x76c08e80bf0c92 0x1b9c49f886b0b22 0x19ac3c2877d0f06) (w 0xe5c25388170b52 0xfb429f881515ee 0x18fc666836d13ee 0x12ec05984f51036))) (q (q (w 0x1ab426a881d081a 0x1344269836311d6 0x4764e68929008e 0x2d641d580c118d9) (w 0x265426886ad09aa 0x23ac02384d3023a 0xfb20adc9cd1252 0x17a41cb828317da)) (q (w 0x1cfc49f87891422 0x14dc27a866b0efa 0xe5c31441c78b52 0x198c2ae838707da) (w 0x13d415281c70c12 0x33d20e3c5a90a6e 0x28441cb8a4309ca 0x1df4216850f127e)))) (q (q (q (w 0x2324335860d0fc2 0x1ab420684bb09ea 0x204c4b5853701a2 0x137c40a85a90c6a) (w 0x273408e899511d6 0x135440e815b102e 0x22120c0471252 0x1f84182850f1822)) (q (w 0x12ec27a8b91137e 0x137c40a85a901a2 0x273408e899511d6 0x135440e815b102e) (w 0x1fb212dc0471252 0x1e14381839f06ae 0x20540e389b902ca 0x56c40b899509be))) (q (q (w 0x3444b586351026 0x103426a881d0d5a 0xe1c33184bb11d6 0x134c4e784d106c6) (w 0x9043048929008e 0x1dea120c11d139a 0x65c3a6823b1a8a 0x129c3f68a1105fe)) (q (w 0x1f84182831d072e 0x9045c889bf04b6 0x14dc4dc80b306de 0x137c40a81c70b52) (w 0x204c0ad8817132a 0x4744b589cf0c6a 0x134c1b180d1139a 0x135440e86ad09a2))))))))) (q (q (q (q (q (q (q (q (w 0x12ec475840d1252 0x8ec01e4241808e 0x1fb417f8197007b 0xc5418e86e70fc2) (w 0x28444a7874d060a 0x9041f68397094e 0x205429b85a9038e 0x204c0ad881709be)) (q (w 0x273c4ca86351372 0x13d44e6811d12d6 0x207420684bb0166 0xd8c47586ad09aa) (w 0x24a402384d109a6 0x28643db411d81a2 0x24a426982b3017e 0x2205fc40d008e))) (q (q (w 0x23ac27a836f0a2a 0x11c26884d306c6 0x2d543f0415b9252 0x12ec27a815b1722) (w 0x11c49484d5103a 0x22ca0e3c11d01a2 0x18243f086050116 0x1812120c66b1722)) (q (w 0x1fb430488af007a 0x1b9c435839f0c92 0x2cc3c287830e06 0x207420688eb09a6) (w 0x344023892909aa 0x273440d80bf023a 0xbfc1278232807b 0xc5418e87e10fda)))) (q (q (q (w 0x24a426a881d060a 0x8ce08e80d1008e 0x88c00482510359 0x19bc30486050116) (w 0x129c1d6803d0466 0xe1c2be89df0946 0x283c60181650aba 0x207425d84f504ae)) (q (w 0xd8c47586ad09aa 0x24a402384d109a6 0x4744e686390a76 0x129c5e087e08467) (w 0x26fc0e38b91060a 0x26e421e8165007a 0x23ac25d838502b6 0x34426884d306c6))) (q (q (w 0x18e4409855f0a76 0x16a440d811d139a 0x207440a8233102e 0x56e023892909aa) (w 0x9020e3c4691171 0x71c4dc8165007a 0xfb41f984a3075a 0x205c2af85a902b6)) (q (w 0x13d440a853b0466 0x1ab426a881d0976 0x34449488eb008e 0x18e4409881b017e) (w 0x1fb201ec11d139a 0x2d5411687e1061a 0x17dc67a8a250012 0x12ec56985a70182))))) (q (q (q (q (w 0x206c05f84d5103a 0xd8c4fb867918da 0xf41d584d109a6 0x13d402386ad023a) (w 0x2fe4e6892911d6 0x28940048b550001 0x2fc55a85f719ea 0x273401e83ab0cf2)) (q (w 0x134426980b309ea 0x23ac02386ad09aa 0x273201ec11d1252 0xf601e811d0c66) (w 0x246a023ccef0b49 0x82c036403d807a 0x207418e89be8167 0x2fe3e58815102e))) (q (q (w 0x30622b84630c05 0xed2068c1ef1759 0x30ec300411d878e 0x41413a80d482b7) (w 0x5ac3cb41c781fe 0x351c3dc423382ea 0x5c43dc417382e6 0xf439d42418fe2)) (q (w 0x1eca12bc75104a3 0x1ec20b3c7c702ce 0xf4504425b82e2 0x353406d885a84bb) (w 0x18745324267807a 0xffc3718a888567 0xf3c4e54307807a 0xcee01e887c861b)))) (q (q (q (w 0x96a19ec03d1109 0xe74508425b82d6 0xdbe2108a1486af 0xadc3f8816b0f9d) (w 0xdc61ae8b44856f 0x1f4a1c7c4a10fd5 0xe3c1b587f70302 0x59a1b5c03d1412)) (q (w 0x93c579416784b6 0x1a8a12dc30105fe 0xe3e4538b2b00ae 0x282a1d1c4350359) (w 0x93c36043bb807a 0x6d21e7c1f1168e 0x15c453440d83a6 0xf439a44139656))) (q (q (w 0x57601e815c886f 0x14420b0c03d02c1 0xf40af4463807a 0x58e01e816282bf) (w 0x144a233c03d0931 0xf424d4479807a 0xf8601e83e0891f 0xf921f1c03d07c5)) (q (w 0xf446243e5807a 0x126601e892e892b 0x233a24dc03d10c1 0xf44f844a1807a) (w 0x129e01e8a068947 0x1e32257c03d0d09 0xf43c544b1807a 0x134e01e879089a3)))))) (q (q (q (q (q (w 0x4226bc03d0f1d 0xf45154011807a 0x1d601e807489b3 0x221a26ec03d1701) (w 0xf408744df807a 0x139601e888e821f 0x61227ac03d14ed 0xf444a4185807a)) (q (w 0x144601e8b2689f3 0x1ce2289c03d0efd 0xf451d4515807a 0x150e01e8d208a53) (w 0x357a2abc03d1ab9 0xf45524565807a 0x15a601e87868acf 0x78a2b7c03d0d9d))) (q (q (w 0xf40ef41e3807a 0xbb601e82ec83bf 0x28b220fc03d083d 0xf42e145ed807a) (w 0x17de01e86148b87 0x13f2301c03d0fa9 0xf436a44fd807a 0x185601e8a828c1b)) (q (w 0x5a30fc03d1461 0xf40704017807a 0x12e01e804a81c3 0x2a72314c03d0ced) (w 0xf415a463f807a 0xf601e8496856b 0x6b46728c1f053d 0x2c540d643098612)))) (q (q (q (w 0x75c62c42e985d2 0x6c61542e985d2 0x19261048900892f 0x6b2205c40b09a5) (w 0x1bc315427384e6 0x1d7430e81ac8c9b 0xacc0d6466b8c66 0x19de0b7879a8cdf)) (q (w 0x147e343851f0cb9 0x205223dc47b0cc5 0x21940bf4679873a 0x1dc0b0417f82ba) (w 0x11e0f880468d0b 0x125234ac8a10d09 0x320c32e449580ee 0x12fc23c46998582))) (q (q (w 0x48467c43f987f2 0x156c2cd853e8d3f 0x1c073455b87de 0xf540a946a38006) (w 0x122c1b180f507ae 0x1ab60848cf887af 0x28a357c20d150d 0x4fc09e80ff10aa)) (q (w 0x1b0e08481628d63 0x58c365c8a1095d 0x14b449380fe82c7 0x1b5647b84d08d9f) (w 0x278236dc703095d 0x1b862d386dd8676 0x34a371c1f11445 0x53c230826f01f2))))) (q (q (q (q (w 0xc0417f804d02a2 0x14ca069c11f000e 0x27da07cc1951432 0x156a230c38b070a) (w 0x127a2adc217042a 0x127e2e082b10412 0x344a373c1bf0e9d 0x125c07346ef8d0e)) (q (w 0x1924148858a8de7 0x48c05c894a8b17 0x1f9a224c1230892 0x1c16150829f037e) (w 0x1c4631b82cb053d 0x1422389c1c11831 0x1c402347178246 0x11e2828503186e))) (q (q (w 0x132e08c810d0995 0x6b2391c5371089 0x123a394c033161a 0xf241d947278e4e) (w 0x1cd631b8a448e5f 0xb1622e83b70589 0x1814300899702b5 0xede03b879e82b7)) (q (w 0x136222ec4bb0e51 0xa9431f47398212 0x1b6e36d834c8e77 0x5fe306817f0fc5) (w 0x16762ce83c714f5 0x1b6a2e3c6370b8d 0x5c45f3460d860a 0x5c413340db81b6)))) (q (q (q (w 0x175c19d875484cf 0x238401a8b008e7f 0xda402c872e8e8f 0x15a2397c2b11616) (w 0x14143ff474d860a 0x8241368c948eaf 0x14e45dc80471a2e 0x11e0f885030a0a)) (q (w 0x197432d84810b01 0x13142b747598d0e 0x1d7e36a866c8adf 0x9543438d150851) (w 0x1d861978d308853 0x34143404763903a 0x207419783330696 0xcce5fc85030ec6))) (q (q (w 0x20521a5c12906f5 0xd2c17d81090ea2 0x12ec27584d11226 0x94c281832f0eae) (w 0x6ac332800f0666 0x19e41f04333834e 0xdee0f484c68697 0x87c343822504c9)) (q (w 0x35c26c42658642 0x19e60b48500898f 0x13fc3a8c16f0f6d 0x13fe01987e10c1e) (w 0x13fc48585a70ba9 0xf841cb839d102a 0xf121f0c0770802 0x18ec17544ff8652))))))) (q (q (q (q (q (q (w 0x2446d824c85d7 0x1d8e0b587ec849b 0x3e464e813f12ad 0x20423b2c0691432) (w 0x8ac3b1417982f2 0x1d9e4ee84d68ec7 0x52e28b814b1431 0x3fa27fc4ff0291)) (q (w 0x2e640a3803517be 0x51c06583c4828f 0x4c0a5803309fe 0x5c43db8009018e) (w 0x1d8c3e5822b0fda 0x59427f40cb82ca 0xcc3b187cb00c6 0x3341cd40638456))) (q (q (w 0xcc065843500c6 0x5c43db87630f96 0x28a031c22b0fda 0x107401680cb8106) (w 0x1fb40b887b7019e 0x5943b187cb0456 0x51407c414780c6 0x33c20e814700d2)) (q (w 0x5c43db87630f96 0x18aa0a2c22b0fda 0x3fc4ab80210036 0xb40a2814b020e) (w 0x4c0b887b700c6 0x8ac3f6803302ca 0x54a031c7630f96 0x6c315809b0652)))) (q (q (q (w 0x147408380ff0042 0x1edc016801302ca 0x18c46d87ed02e2 0x8ac01987630f96) (w 0x3e403480ca828b 0x1edc0168165028a 0x18c46d87ed02e2 0x8ac01987630f96)) (q (w 0x3fc00d80a281f3 0x356428c813f028b 0xb4009816501f2 0x236c3f681710f6e) (w 0xcc3b187cb00c6 0x107406540138456 0xb400980cf0272 0x18c46d81710f6e))) (q (q (w 0x8ac3f6803302ca 0x1fb40bc87630f96 0x183c3f640138456 0x18e009879f02ea) (w 0x1e7c03181690f95 0x4c3cf87510026 0x322c5cc847c8027 0x32e307803280c7)) (q (w 0x3e601780e51195 0x2a7a0a3c1d301f9 0x51c06b815d0d72 0x4ec3f681ad005e) (w 0xc14192832d0652 0x51e46d81090026 0x1c520bcc4c108c5 0x54c644806908fe))))) (q (q (q (q (w 0x118c0bc84bb103a 0x41c23483d31022 0x69c0a38121101e 0x1cc437c88db005e) (w 0x42406b815d0d72 0x32c51b87ed0026 0x206c6288812864b 0x15f42bf8577102e)) (q (w 0xe543a785de8737 0x236c01785a70736 0x1ffc1fb8d0e872b 0x28841838479072e) (w 0x1e7c340881d0982 0x4844078395044e 0x8c00d8021028e 0x24d435d891311b6))) (q (q (w 0x57435c87310d7e 0x4f4009810901ae 0xe5c189439581e2 0x20742608a2108f2) (w 0x1aec48980130d02 0x13f2189c6b90e62 0x20742df8815073a 0x1ffc03b83070982)) (q (w 0xf2c05183ef0f3e 0xe541b1831307a2 0x4f4078852d1022 0x203c19280cf0272) (w 0x6c01781470242 0x1afc46988db0046 0x42406580d702ba 0x1c52078c1d30026)))) (q (q (q (w 0x11a40bc8811090a 0x1cc437c87ed0026 0x11e40618b20860f 0xd3440d846b08e2) (w 0xb6c0bc84c11442 0x1b3c0828811054a 0x244c37c8731060e 0x42400986bb0d72)) (q (w 0x7240d48121101e 0x3c406588db005e 0x104415743138fda 0xea450c852f0f3e) (w 0xc6c1a742af8026 0x23dc3488269034a 0x1cf439980410e06 0x20440bc84c11442))) (q (q (w 0x11a41838725055e 0x74c07e8105027a 0xc4c0af815d01ba 0x2c08480130fda) (w 0x236c01781c90fb6 0x32c090880f01e2 0xc4e16a8a3684d3 0xe1427680970911)) (q (w 0x17142518816812f 0x4c242847f1022 0x23d4325432588d2 0x1e7c192c3251036) (w 0x1ae443587310106 0x4c037815f0d7a 0x182408284690212 0x3f409e86810cfe)))))) (q (q (q (q (q (w 0x236c01780f103a6 0x51c1898269103a 0x1dbc19243958196 0x25a192c4690e62) (w 0x72c01386890c9e 0x1e7c19286b9055e 0x182434081050212 0x74c07e813d0cfe)) (q (w 0x51c46d802f01e2 0x32c1898269103a 0xe2c5b24027872a 0x1a041ca80270146) (w 0x4140678139027a 0x9a440e81d301fa 0x236c01780f10626 0x6b2013c0cb028e))) (q (q (w 0xb7a017c0cd041a 0x1dca04bc65504ee 0x121c35e881b11ea 0x3f406b83d702ba) (w 0x182422f8097005e 0x3c623481090026 0x11fc39e88f510cd 0x19fc25d84ef08c6)) (q (w 0x236c016801301e2 0x3c623487ed1022 0x3f4134c2a506a1 0x57438180d7005e) (w 0xc1c0bc86b90e7a 0x4c23480f1103a 0x51c090880f0212 0x32c46d802d004e)))) (q (q (q (w 0x3c63f683a91022 0x57406b802f01fd 0x41a157c1090026 0x1be41a882a5005e) (w 0x4c07882af0d72 0x32c46d802d004e 0x111c27d402f8fda 0x111a078c0d70036)) (q (w 0x23340af847900de 0xd4437c87010d72 0x13040788105054a 0x4e409e8681103a) (w 0x48440781090026 0x572078c8db005a 0x35c09cc35110b2 0x3c408380ff054a))) (q (q (w 0x236c01681090026 0x2074466817881e3 0x25c1a8867d0e02 0x11a43f68013054a) (w 0x207409f8680855f 0x1ae41fb83070146 0x35c00d815d10f6 0x48440781090026)) (q (w 0x32c46d802d028e 0x11a401783a91022 0x1f4154868e8627 0x2884381804106a2) (w 0x1cf418b815f02ba 0x5e425086b90e4a 0x7e440e84c1060e 0x33409e81ad0d02))))) (q (q (q (q (w 0x11a4157831301fa 0x203c084801301e2 0x9c3ed81470242 0x204406588db005a) (w 0xbe01787ed0752 0x9c01782310d55 0xbe09a8146804f 0x53c066832d0359)) (q (w 0xea428b81870296 0x57a03eca1900d2 0x1bc3f688f510d2 0xb407d80a3046a) (w 0x42401788db02a6 0x121450c806900fa 0x61c00985170a3a 0x54a034c3a90002))) (q (q (w 0x14cc20e80cf0136 0x14640a2407d830e 0xb403e813f027a 0xea40c3802f11b6) (w 0x524137820080fb 0x127204dc30105fe 0x1d940d640cb865a 0x146401a809b00ce)) (q (w 0x32c1d481871732 0x14cc067841c8137 0x1f4065809b029a 0x89c000818700d2) (w 0x1f603f800880d3 0x327425d846904b9 0x32c0098957029a 0x1ce403fc0cd0002)))) (q (q (q (w 0x1a44088013005a 0x89c11081ad030e 0x236c5ef409b81ae 0x411380cb0136) (w 0x130466684368137 0x203c5d5881d0c02 0x484358867f1036 0x255c04b826b05a6)) (q (w 0x3fc07e8469054a 0x26c1268005005a 0x1c411081ad019a 0x1a440880130d0e) (w 0x89c06581870456 0x1fc12f40978002 0x1a440882ff04b6 0x411380cb030e))) (q (q (w 0x25c013802d000a 0x934579402d830e 0x9c01680710602 0x89c0658187012e) (w 0x219c39e402d8002 0x11a415287ed08c6 0x6b407f80fd059e 0x52425d8067012a)) (q (w 0x20440c38013029a 0x411380cb00d2 0x1422033c09b005a 0x48446d8027010a) (w 0xb40008069030e 0x31c041807c804f 0x9e016802700ce 0x26da016c46501a9)))))))) (q (q (q (q (q (q (w 0x169c2d4881d065e 0x207462a81ac80cf 0x19e2d385a900ce 0x135a034c4ab1755) (w 0x1fe2c780718e96 0x14d412782fd03b6 0x2f3c29c881500ce 0x1fb2033c0010352)) (q (w 0x25618283210ad2 0x19e009800100ce 0x1fb418280130ad1 0x331204dc8fd012f) (w 0x19c04d40c786f6 0x3362d4875e8137 0x33e40e86191861 0xc6c50881890b1d))) (q (q (w 0x7242d48569062e 0x14d406784d70e96 0x4c37b8c63102a 0x69c31c85cf05ca) (w 0x23f404d80010fda 0x1d5c40840cf80ce 0x1594078c40f01ab 0x26dc40a881d0ace)) (q (w 0x8343cf890f01f7 0x6b454281e50442 0x4033809b019e 0x5e432185f680cf) (w 0x1ffc5b1880f0982 0xcec398801307fa 0x24d42d485d30ace 0x1594219409b89ae)))) (q (q (q (w 0x26c40889110ffe 0x205400985570fda 0x19c40d86390fb6 0x16bc360409b903a) (w 0x4193821f019f 0x155a04dc5cf0136 0x206c09ec7db0026 0x19c04d813f8fda)) (q (w 0x26e009863e80cf 0x10fa0a2c01306a1 0x181c3c980bd0956 0x51e127826d05fe) (w 0x8340d681b90dad 0x2a140a381f1121e 0x431c80670a72 0x1bfc49a8c5080cf))) (q (q (w 0x206c3f688f506a2 0x33142d38c0f079e 0x400981f10b3e 0x52603388130b9e) (w 0x157c561840101e1 0x1fb4009881b11ea 0x159426e80d481e3 0x198440e84690b52)) (q (w 0x75c3cf80f1036a 0x4c1e2822503a6 0x205434388130b9e 0x51c03381a70292) (w 0x1e7a06ac0010d0e 0x19c40980f1078a 0x51c06a81ad043e 0x3ea0a4c0010d0e))))) (q (q (q (q (w 0xf14106879f0b3e 0x6b40f281490412 0x1a1c000814701aa 0xb843ac881081ab) (w 0xcec31f8731054a 0x3c44078c13103a 0xbf43cf84ad18a6 0x88415887ed04b6)) (q (w 0x173c009821f0412 0x429d81f11026 0x93c04a82fc81f7 0x25600081f10026) (w 0x1eda07dc0fb0359 0xc141a28267005e 0x17cc5c582fd0212 0x1fb40788d370cb6))) (q (q (w 0x69c0e9822503ae 0x2541e2879f01f6 0x7c434388130fb6 0x403380d50a76) (w 0x151c3a184d6805f 0x356551881c812b 0x2042078c18b0365 0x4c25d84d5189e)) (q (w 0x526207847881f7 0x184470848306dd 0x20441fe88748297 0x5360098469090a) (w 0xbc04d82eb0d11 0x13da0a9c7ed1032 0x72c0d687290656 0x26542d282450e9e)))) (q (q (q (w 0x6b20c3c00103e2 0x26545b0865d143a 0x2c3a0c4ccc50a7a 0x7c40c481ab0412) (w 0x23d415280010b9e 0x1fb43ed82ab0f6e 0x25a44d68bf28313 0x3c20d9c65d0cc6)) (q (w 0x23433088110d0e 0x6941fb855d06fe 0xc6c2ea85d30f96 0x18242fb866d063a) (w 0x16a425887410366 0x23d41528189102a 0x1edc15382a9055a 0x1d543f687db0556))) (q (q (w 0x179440e833b0efa 0xe9467b408d82a6 0x203c3e584bb0a0e 0x1ffc0bc861508c6) (w 0x121423f814d1022 0x440e808d08d2 0xaac3db88f50026 0xcec39887ed0fb6)) (q (w 0x1e7c58683c4811b 0x204423184a30976 0x40098469090a 0x6262838b3e829b) (w 0x2af4591808b030d 0x2ecc1af86230012 0x143c34485cf15da 0x61e00081890a0e)))))) (q (q (q (q (w 0xddc30486e90785 0x2af450289ad0962 0x6240c383ab102a 0x17942e785070d12) (w 0xe042eb4187901e 0x1ffc1fe88750516 0x132426184cd030e 0x1d5415680130976)) (q (w 0x54c19d8731011a 0x23d43f687db0556 0x25a41b284e4830f 0x31b434483f3102a) (w 0x4341dd41b38a0e 0x21c22281b3101e 0x1024201879f0516 0x52423187ff07ee))) (q (q (w 0x20440c38c4f08f2 0x1f6c15682ab0026 0x54c19d87310fda 0x17c5e941878f96) (w 0x37c06e88a10632 0x43426c84af0ad2 0x4c46e81950f3e 0xac097809280bf)) (q (w 0x1a8403a856108ee 0x1a040d289690976 0x169c0ff8661060a 0x305c2ea855d0ad2) (w 0x244c26b88d30802 0x1d1c088402b89a2 0x1a1c188865d0c46 0x305a03ac1950296)))) (q (q (q (w 0x244433087ff0aba 0x175407d89ae8127 0x4c0158401101e 0x19fc31188e88057) (w 0x17c40740dd8a56 0xac3ff80dd09aa 0xd3c18280930d0e 0x1f2c0c380750f3e)) (q (w 0xaa415682a50026 0x1d5435386f9054e 0xcec398808d029a 0x1f6c15587b702a6) (w 0x14b2015c8f50fda 0x62c27580930d0e 0x204420785d480bf 0xd3c07b81ff00be))) (q (w 0xac09680270f3e 0x1d540468665029a 0x1edc19d86f90e62 0x23d415582a9054e) (w 0xb943ed8013054a 0x15c7ed0002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1523894),(7,15101321306),(8,100957333674368742474727496),(9,33),(10,7261360160768925166130698052501575),(11,136354341593271),(12,9187577560622870315190),(15,8523413698178970861711),(19,100066095472785),(21,864791191597031462),(22,995394484165582994),(23,133605629542513),(25,1573050),(29,76473745663678469447049394),(30,9150621010532305518689),(31,891425031574052344718489354278),(33,8264704357099855126545),(35,8966176092743968481467),(37,74962256289212361784475745),(39,918845935957803149),(41,4807475826508591366795195292188810),(46,8670879526440144044171),(48,1013431976714248337),(49,8892344075500691628185),(51,133606166413425),(52,1004422028076474514),(56,363),(57,1139544311555612853),(58,626472923812681141619432562833),(62,80274080784518),(63,59380809351210),(71,1004403884255551623),(73,911199133623122405932743401489),(74,57181517660198),(75,1573053),(76,9335169496821240537242),(77,532536),(78,9076838540037661843590),(83,106115490013344),(85,1004416526021509136),(88,73148129640482377456369810),(89,112160656171146),(91,103366643605651),(95,114857251103395485110206529),(96,9076892583234197168306),(97,1842040971433844776),(98,1441187618577784864),(99,9298240006267967348906),(101,103916399558813),(102,563013732679901244),(103,76473524289237684525170860),(104,8486344547101800751238),(105,8117544776917985763467),(106,1062970471292035196),(109,35737819201561),(112,74961887318280646809296993),(117,824242854582894726),(120,9187491980683265679513),(124,6752269527285920596103),(129,8486502186833526481030),(135,12765561280206010277917),(138,921139219441970303187357696050),(142,1053957225595887754),(147,113810863366283),(152,1139545412208001192),(153,1085491219751624864),(156,292764764252356630),(158,12214804545),(159,16644571318),(162,21475369016),(163,9076892583234331173045),(164,12987016787981905428497),(165,1139534415682281617),(166,106394807300104280849195121),(170,1139547611231649980),(171,1058458625931436205),(172,626472924366146514227314466984),(173,9150684072475383972018),(174,157232310468630),(175,157232310468622),(176,157232310435854),(177,1745010702),(179,105563586494497),(182,436899197539819542),(185,123155504037921),(187,9298240005716868702286),(188,12987070831177367224352),(189,103366643826855),(190,9076892583233995554962),(191,10552519497145680920598),(194,53330676473881),(196,1089992070801252557),(198,9150593952648576835612),(199,1058448727910523015),(209,106115422937248),(216,9187491980133442781341),(227,534854175943384603354314457224),(231,74356907723991188050747542),(234,1013430877135978650),(238,129207784521867),(239,517972787932512298),(240,2140020494574620327942),(241,436899197002973213),(249,129207784661131),(251,9187573052623585460403),(256,12080996520),(281,85771571175457),(286,113810863341703),(287,1013416031648391321),(288,1008911879848591393),(289,1108019114163789971),(296,347),(299,481935743771074586),(300,1099011912359174291),(301,1094478076094775450),(302,53332488683552),(304,74357866968202067710476454),(305,74357904082392436937375878),(306,8228117154419229253813),(308,175934276116512),(313,103916265373864),(322,1121529913046130869),(324,139102986346675),(330,8670969616577519345837),(345,9187573055923462799541),(346,76472675203001665288863776),(347,123158188490785),(349,7464550728467797836682471437901921),(353,8929264569304701395113),(354,70730351783723615630491819),(363,1107989424464371878),(364,1121520015226929305),(371,1080977169931051089),(372,75264709041975267356409995),(374,4612122915974116999197),(375,75264709168096400438132888),(381,9334894775043940892811),(388,9076640358012275736726),(389,122607828803734),(390,9150670554528803823816),(391,1004403884255756423),(399,76473229064756467697295516),(409,626468390340889132300464742573),(411,869295345544462493),(413,413),(414,53332488618016),(415,139100906021032),(416,1062978718568767627),(417,133603213631657),(420,67404514350052444946505878),(421,12323478933583933595662),(425,127006546567351),(427,109412398870107956041179215),(429,76473561169208987493032109),(436,1139539910891774106),(437,72543150100213015690051672),(440,1008927827197239452),(452,846779546565034118),(455,8965964399369407144070),(460,139100771688602),(463,11806479192865420607517),(465,842272097640358027),(472,16174710956),(475,9664323599),(477,50583642456090),(478,76473450425691949281681563),(480,130305953980587),(482,1474705),(487,9335147005212053954732),(495,12322906976431257542726),(496,911224824772222441293718609937),(497,1504246261309030414),(498,1504245711217672206),(500,824242854582960266),(508,12986944727088460570656),(509,12987052816778052313120),(514,9187586566722344911032),(515,1139543209560989868),(517,50029926785038),(518,9335174031211019157673),(521,1094478076094898315),(522,113809252540554),(525,132506252378321),(526,123709286916241),(527,436899196801646618),(531,1080987069898670224),(532,73450471631719894493651082),(533,8523400165938068398215),(537,1581072),(538,102815948316811),(548,549711573732233575116628451466),(549,9335174031209878143154),(550,134702188298408),(551,9187564038827596390553),(552,76471457997153916479946886),(553,76473745573595479300038825),(558,9335174003168908738653),(560,1058466323519627465),(563,1558296054712582170),(567,109412029908202684592807978),(570,7342742365850772844723108072390698),(571,856689267197407851383156326406),(572,1585320401323032608),(573,75264635367615354770301112),(575,136903761952921),(583,1558295504352788506),(584,8670811988389457379462),(586,2914878330609384734737),(587,100616723685511),(588,2147663886),(589,68723839074333),(591,1139539913308070061),(593,12987016787981636993041),(595,563016481593032760),(596,1085496717980573866),(599,432),(600,420),(611,10133700634),(613,7084400972809869197339),(616,416),(617,428),(619,424),(620,2147696662),(621,120409073868934),(623,53332220182560),(624,9298023790046486437952),(626,517972787932479526),(628,85771571437601),(632,76473561110659443088392348),(634,36574286156395326617550880),(635,8154375214670621786268),(636,544999334170386520),(640,43432856993809),(647,8929224051203115540619),(648,1288059731944095769),(649,563016481593065532),(650,4169432588351824986129),(655,9187577550726460014753),(658,9150693078025170075814),(659,100617394946215),(660,32989308665882),(673,609139948139552574750396481562),(676,9335151511563211907253),(677,128106460790951),(681,1135039063265132714),(683,66524816007200),(685,74357867170877246692442283),(689,111230030679427975255375889),(690,563012083009576977),(691,68727060914256),(692,4362567712),(693,8228076619823156764810),(695,8458373944670886119360202346307610),(700,1121530462130938039),(701,12483526683),(705,136355080093896),(708,4746653366775988860020702597177544),(709,842274847426191499),(718,8707921672962785812686),(721,129207784399021),(728,1080969476101734544),(729,8043627195683594010770),(730,626472924587570515497180397720),(731,105563317608481),(732,6973693518111768363158),(733,76473745609628124609700009),(734,123158188392481),(737,871584748658467005220858331168),(739,1139547609419407541),(741,623996742093032377856596467912),(748,9298275989428407902297),(749,1013428677307007121),(751,15906717905),(753,138548934877277),(757,8634008573885799284871),(758,43432856961041),(762,76171477315281164759916679),(769,981870484633419790),(774,103908211359776),(775,12953297049),(777,106115087179799),(779,4746623651983399795855580090941575),(783,563003285641101341),(788,508960090113040416),(789,842274847224807566),(790,344406966300796463752250282979164241166480),(799,4362534944),(802,13577348635933522133049),(803,465519862336850895076083253388),(804,102815948390539),(806,842274847224807439),(811,12322934001327489499150),(820,8965959893569615552647),(821,75264598406563865749192872),(823,75264598474125007253766312),(824,1013429227197423769),(827,864770297587572761),(828,43432655667217),(833,102816283836555),(834,1288072926284922897),(837,213856219643910),(838,8486502186836680622214),(841,224851335921670),(842,1950102071508385809),(843,3449143),(844,9187586552975228051622),(845,3514655),(846,3547451),(847,8080516178031825715357),(849,10201784459),(850,1139544862251368636),(852,3481873),(854,6899906535768945041435),(855,1121528813870252205),(857,981886983817609243),(858,9076626847213997465747),(859,13577366654731688960103),(860,3383583),(864,12953485484),(865,157240564826126),(866,9187573055923462873297),(867,220455571390504),(868,3187015),(869,287),(870,16309272759),(872,7505115550093248009750285254524978),(873,13577366650333239713809),(874,381),(876,14757656497436332810258),(877,35738154893344),(878,7584186448),(879,940872213253382008009491488797),(880,15905726544),(881,129205167005838),(882,8929291606847666217165),(883,1058448729051349127),(884,3449203),(885,139101174472876),(886,76169927396920719559073873),(887,8228090131172130373779),(888,138554573168781),(889,824252200498946194),(890,1139542662825058485),(894,72543851211627149206864016),(897,3547457),(898,9076640358562769584266),(899,3099395317538511470598),(900,8191291231262410727563),(901,409871001766641678),(902,1094477526137757831),(903,224306009833544),(904,1121496924475957398),(905,127008761233591),(907,8265145761001031032979),(908,4169319985712998858769),(909,3514703),(910,114852565094406983399596124),(911,1099011914909311159),(912,1121529911972421813),(913,9150638968851158327395),(915,1292583126337929242),(917,3514715),(919,9335110967070058569901),(922,1121530462130856089),(924,10402136086),(925,12415672352),(927,7584153680),(929,3481959),(932,3416427),(933,3481963),(934,12684107808),(935,129205166981262),(937,481935743771099215),(939,15101321294),(941,9298280544713001541833),(942,9076897096180008960212),(944,139100771688595),(947,59380809154602),(952,599233709365912279163365113994),(960,1108019114164330709),(969,1108019114164265138),(974,8560262142083443261511),(976,1139516820879220896),(981,9298248963432396005392),(982,5030617005654268512698271096111256),(998,8302034752693836390545),(1004,9335065933273680707744),(1011,842273747645841542),(1012,1139513522008596634),(1067,999912930287362190),(1070,9150621011627119288416),(1074,1288079525166710806),(1075,238048629948448),(1080,1094503917638443206),(1082,1585320401054597152),(1089,563003285842821152),(1096,1107986125593845910),(1100,74962477695182193261347014),(1101,1035951624051876045),(1104,3547423),(1107,1094478076094898346),(1109,1107986675684237335),(1113,1094477525801844870),(1117,1139516821147066461),(1119,76473450421187801912041673),(1123,106115288629401),(1126,3514721),(1129,3481935),(1133,102814874558598),(1134,1139534415280070816),(1136,139103322218696),(1140,123709286916303),(1146,136352328237113),(1148,12953559098),(1149,12953485480),(1150,1581236),(1151,213310893555784),(1152,103366643728523),(1153,6936818046562217599110),(1154,1139547611231617208),(1156,102815814008966),(1159,1094504467595583658),(1160,16510623951),(1162,1139547611231748312),(1164,563003285842886688),(1167,127558852591799),(1168,127005875323022),(1170,102815478431883),(1173,8634085096041432768608),(1174,116560246309013),(1177,9076640358562769608851),(1178,3481969),(1181,1135039063399211180),(1182,1080987070167130256),(1187,70730351783723065270190218),(1189,70730351788228314701971594),(1193,16577781874),(1194,16576823398),(1195,102816753819802),(1199,12416614572),(1200,1135043461982617789),(1204,16576872550),(1205,16712130674),(1207,16577388658),(1211,999913480378310791),(1212,13651153631026661179442),(1214,1053944578527314058),(1215,129207784136843),(1217,129207784038539),(1219,1139543212648317098),(1225,1139543212648267957),(1232,16980345005),(1233,91269868142731),(1238,135797739970659),(1240,9335169527061300076717),(1242,940892767501396916500603691105),(1245,1085491220020134095),(1247,14020088508102268911676),(1249,1657393389933256784),(1250,121510599164104),(1252,1080969475833266320),(1255,136904298930380),(1256,71333707672649395509747776),(1257,5111783788617652277633345658716360),(1259,8634112159971199967296),(1261,129203757498507),(1265,136355885326525),(1266,12765628834750780792861),(1268,1094477526070542490),(1270,9335169527061367455961),(1271,119857236893723),(1273,1094477526070509718),(1277,1121531563521802409),(1280,1094498968359362743),(1291,1121530463204991160),(1292,123709622419609),(1294,134702725243050),(1297,11409891470),(1315,1085491219147604103),(1316,1013416031648415897),(1317,8486502187386772472008),(1318,1107994922089635975),(1319,69520909405732027682111622),(1320,1067476821644869837),(1321,13208413754460270772294),(1323,1121523315976634537),(1325,8043708269824413597895),(1326,8966176093294126809288),(1327,1108013067185963177),(1328,9076838540037728952455),(1329,53330676514872),(1331,1139547611231781084),(1333,1080992019110232231),(1334,5111783788617652277633343510970535),(1336,1558296054712582203),(1338,76171477315286115515269330),(1341,8707921672962785788108),(1344,1013431976244936864),(1346,16309346526),(1348,1288072926284955665),(1349,1441187618577711129),(1351,12765709907790410670109),(1352,9187573055923462873301),(1354,119861331779735),(1355,9076838516946373910663),(1361,1139540462862344379),(1364,34759974995184208725999622),(1365,16711999710),(1367,1013431426220679325),(1369,76171292834334579537576138),(1371,15503966391),(1372,4381495706021261461097490666356870),(1378,481935193277063182),(1379,9335169527061367455956),(1380,103366642786331),(1381,544757697290793403921059741836),(1383,1657391190909780009),(1386,1094504467595583690),(1390,1108012517094400166),(1391,9335169527061367193780),(1392,1657391190909968464),(1393,73450951463264434129682638),(1397,226503757856800),(1407,1094477526137757862),(1408,534854176828936409132123234440),(1409,1085496717980852429),(1414,1139547609687875765),(1415,8929070911221921120426),(1419,842273747780214938),(1420,134706416558269),(1422,1121529912375042229),(1429,1094478076094898330),(1434,1058466323519676623),(1436,76473745677191467822153941),(1440,194071386488912),(1444,202325776801900),(1446,1121502422705299616),(1447,121510599155912),(1449,9187586567821520969938),(1450,8966117539350199099539),(1451,9298244509318241714379),(1453,1107986125593714823),(1454,1112516115446710407),(1455,9076843046386135392391),(1456,1121523315305160857),(1457,16510574799),(1458,130306356682952),(1459,626472622208523650349258932396),(1468,139104597016749),(1469,1135041812513890484),(1470,623997044508990752148120076468),(1471,16711925943),(1473,233661858193488),(1474,1121523865061097655),(1475,116009685147786),(1477,129205167079578),(1478,1094503917571096746),(1483,11806479223652350337056),(1486,102816485294234),(1488,113809252540550),(1489,1108019114164297941),(1490,129205234262170),(1491,1094503917571219669),(1492,999912930287337611),(1493,119861331779730),(1494,1035927981263011974),(1495,109412816633991),(1500,8670987648019868237962),(1501,8302034753246746378385),(1503,106115020071065),(1511,1121529913046163637),(1512,103366643761299),(1513,1288079523354746894),(1517,1135012671898673308),(1520,74357904041848494076903570),(1521,127005942538390),(1522,801725404456427581),(1524,79172421296209),(1527,986402131404865678),(1532,102816283992218),(1536,133055739748498),(1537,76171219020329538498928782),(1542,13651113095330943262770),(1546,129207784546474),(1547,1657386792259280913),(1548,1040455772025577638),(1550,9076892588182670459046),(1551,102816753819818),(1552,76473487157030168680571050),(1553,121510666330258),(1554,139103993348269),(1555,12550774938),(1556,1135026963334570077),(1560,9335151511563211866284),(1561,9335133471323024957600),(1562,1139513522210095274),(1563,8670987648019868377226),(1564,129207784521915),(1566,1135028616763613340),(1567,1080994218401956011),(1570,121510196109458),(1571,73753441132047226266411154),(1573,132506923581613),(1574,75264709168105197135134887),(1575,12987016787981905813536),(1578,1139547610761617589),(1580,1121523865061089449),(1581,1139544862318485692),(1584,1094503917571219657),(1586,8043735295270669844679),(1587,609122721168231740982466625682),(1589,1121524415823773900),(1592,1117024664621293736),(1596,824257149509230734),(1597,128108541386920),(1598,1080981022584717456),(1599,136354475475033),(1600,9298212923638247186507),(1606,70730351783723065471516810),(1609,9076843042536300937305),(1611,134705946517685),(1613,1013430323420307610),(1618,76171477328801312108085426),(1624,15235530935),(1625,981899631557959818),(1626,9187577558970179969191),(1627,9187577558970179969174),(1628,74962477695182193261084838),(1631,8265069165717538734161),(1634,9298240006267967209642),(1638,138554706436213),(1639,13355924648408021327914),(1640,981870491076845706),(1641,1013430877135913114),(1647,1139540463198101692),(1648,129758144512187),(1649,9150666051479267631272),(1650,842273747646120104),(1651,9298249016208954138736),(1653,2250764014361141116938),(1654,2767286362523029561384),(1655,8043694750228364476572),(1657,41875550232383128860478830525384286350),(1660,6899906535768945041562),(1663,74355837817346209910939783),(1664,614086269754247216448298090648),(1665,995412080042664082),(1669,1107986675684991111),(1670,1121531561172869304),(1671,7674777890850203615367),(1676,76473708765688922161774772),(1677,16174710952),(1678,1040454121818611890),(1679,127005942538418),(1682,102816753746090),(1683,136901614297260),(1685,1974452),(1687,1004403333560213654),(1688,103366643785875),(1689,9076626847213997572243),(1691,1139547611231748280),(1692,9187577554573475643545),(1693,8486484121854260568154),(1694,8265123242997524987979),(1695,32342160285471893740584982),(1696,1139544861982597307),(1697,1121530463808970936),(1698,12215058455),(1705,1103504516803125429),(1707,1013431426757140633),(1709,837769598330101899),(1714,1974336),(1720,9187586568371209437337),(1721,1474672)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fb4015801315d5 0x2d74004402b8676 0x48c0928b630756 0x2360e1823c80bf) (w 0x206c1e884a701a9 0x14bc23484851432 0xb6206ac1970a5a 0x1c744df881b060a)) (q (w 0x30cc16c8b6681bb 0x37e0cb8327043e 0x12ec262800f01a9 0x173c06f881d01ba) (w 0x10ca06ac5e5102a 0x175206ec0130086 0x1e7c20781491176 0x204406e881d0456))) (q (q (w 0x184c3e58d4501aa 0x1f6c0098001051a 0x24d425886970056 0x1df426988cd09ae) (w 0x191440d40df8676 0x1e7c312840f0946 0x30c4112822b035a 0x87c2e78013064e)) (q (w 0x8ac5f489c281ef 0x3de40a80f7103a 0x144407dcac9051d 0x6443db8d450f96) (w 0x23e40d68359047e 0x87c17287db044a 0xa9407b88110002 0x24d434d88cd01be)))) (q (q (q (w 0x12c426b84d30d2e 0x257a06fc02b0002 0x3de1ac821f1866 0x207410f81310d49) (w 0x173c0098043044a 0x8ac01540438a16 0x89439c825a8223 0x10c3e5860f1a8a)) (q (w 0x206400981110f3e 0x10e01580df0002 0xc9c40e86d51369 0xac40a80010086) (w 0x44617288f88087 0x4be015812d8002 0x12c426c869701f5 0x10c40881971a8a))) (q (q (w 0x4c3ed802b025e 0x311c29740fb8002 0x159c13b83f704b2 0xbf40e9881d0402) (w 0x29c1ac80f705fe 0x10c408812f01f6 0x206401780670a76 0x42e7881501be)) (q (w 0x23e417e40438056 0xf3c3448cc50bf2 0x7c42e782e5005e 0x40158043043e) (w 0x24046798340805f 0x236c0048cef0112 0x14043ff808d00be 0x2e940848bd10026))))) (q (q (q (q (w 0x173c662822b0f3e 0x331429e821f03e2 0xbc08881f1043e 0xac00085cf0086) (w 0x13c449e83ee80bf 0x1a24092851b0a12 0x70c2a6854f0012 0x29c09b822b0e9e)) (q (w 0x7c45d28bd105fa 0x2042046cd410b2a 0x1ae426a87310292 0x1bc028815f0252) (w 0x37e25d81090026 0x37c27b808d0b49 0x8ac3cf8bd10b9e 0xbf40538ba5026e))) (q (q (w 0x13dc2d2408d83e2 0xa2409b808d0a7a 0x2c3c053827100be 0xbc0888ba505fa) (w 0x4015804303e2 0x8f428087fe8057 0x1e7c08480510012 0x23e41158ba517a2)) (q (w 0xb9400981f10e9e 0xbe01581af0002 0x203c09086790f95 0x1e7c3ff8719073a) (w 0x2ec0048083047a 0xac0d7800105f2 0x424028802f102a 0x85c17e40438026)))) (q (q (q (w 0x33a021c0010086 0xbf40f2802f0b9e 0x231c524405f8002 0x184c6a287cb01ba) (w 0x79402f881d09b2 0x17e000801305fa 0x402f824f11f9 0x62461f405f8212)) (q (w 0x130c551880f043a 0x1dc0a487ff0976 0x207407b81930f3e 0x1f2c06a881101ba) (w 0x3514143815f0c1e 0x1364398877d0d36 0x17c40c833b09a6 0x173c3ed80130086))) (q (q (w 0xbc01581af0002 0x89412d40438212 0x1b0202fc0010086 0x2360f28c3104e2) (w 0x29e31a8b490aa9 0x10b424984b7101d 0x206c38e89790976 0x14dc1cb8813014e)) (q (w 0x20742d4858f0b22 0x1df43a586e9011a 0xcec26b84b10eaa 0x76c02f88190a7e) (w 0x10c17f83010476 0xac0d780010b9e 0xb9447c802f102a 0x3c030402f8002)))))) (q (q (q (q (q (w 0x10e05f84bb098a 0x1f2c2428075103a 0x207426780be80bf 0xc141a740618f96) (w 0xbc37c87ed0026 0x204c3048c0c80eb 0x161c0d38b611862 0x30c40fc86c6811b)) (q (w 0x17a408a86090ed2 0xa0c31f40a78cca 0x2c3c0f281ad011a 0xac2e787db0026) (w 0x425886e90fda 0x23640c802f029a 0x2340d586251861 0x96a046c5cf0b0e))) (q (q (w 0xb6c12c843f094a 0x186429d85fd1672 0x19c319890502aa 0x161c2e7814d011a) (w 0x155c40d40678002 0x2ee017813e811b 0x19c05fc1850f6d 0xbc3f687db0176)) (q (w 0x2fa033c0750e62 0x184369879f004e 0x173c3ed8067103a 0x1d542c3802f0fda) (w 0x10c3e540618efa 0xbc3f685cf004e 0x2a2c3db4043903a 0x1fb43ed80130086)))) (q (q (q (w 0x1df437c8587005e 0x1f2a021c0611022 0xfdc3ab87b701e2 0x159447a82ab063a) (w 0x1e7c1a8834f1386 0x1f6c009881d0086 0x1d5437c802f0fda 0x29a021c0611022)) (q (w 0x534049896b135a 0xaac15382830f6e 0xd442ab82a511ea 0x173c3ed8013018a) (w 0x1be42c387ed0056 0x12c437487550e62 0x1844088075005e 0x9c02f40438086))) (q (q (w 0xa9447a82ab0f6e 0xbc3f685cf0fb6 0x2044021879f0c7e 0xbc3f6801300c2) (w 0x9e19d877d0b0e 0x4c31f82870931 0x20540d7874f00de 0xac01787ed004e)) (q (w 0x1e7a013c7db0002 0x7c44c3402b8292 0x10e29b807e805f 0x9c40b813d1ac9) (w 0x177469c87b680bf 0x315415282ab0b8a 0x1be469583510c4a 0x1f6c00980010676))))) (q (q (q (q (w 0x9c40b822d0fda 0x1fb2030c05f1036 0x1edc0d782d101b6 0x155450b8d2b05a6) (w 0x206c2b6854112d2 0x1d613b8d2a80cf 0x2dec13d827102f5 0x40338075080a)) (q (w 0x25a42aa80610fb6 0x205c40d856d0a82 0x62c0314067804e 0x19e02f806680c7) (w 0x1d6013822d102d 0x198c408847f017d 0x307c50e85dd08f6 0x1fe6958c150b3e))) (q (q (w 0x17a43a28283007d 0x1d0c37482a90186 0x135c258863f0ad2 0x204c00988150a6e) (w 0xfc0f8807e807f 0x134a01fc81b102e 0xfc3f640938e36 0x9c00088190fb6)) (q (w 0x17c0338061103a 0xfe0138817045a 0x15a43a586670b1d 0x7c440a853709ae) (w 0x29e409801303b6 0x199c2c68ced0b1d 0x18fc2b4874b0552 0x1fc40a853709ae)))) (q (q (q (w 0x206c03a87ed014e 0x204c01f860b0c22 0x4c030881d00ce 0x205c00082e50fb6) (w 0x206a01fc819004e 0x307c50e8d4300be 0x9c40b853d1a56 0x401f853f03e2)) (q (w 0x96c622815a807f 0x17e12c81a9049e 0x340a030c39d0ecd 0x19e17f86070486) (w 0x115c25280bd087d 0x1fe096809680eb 0x25e03786cb02bd 0x29e17e81f10a75))) (q (q (w 0x2ee695824f179e 0x1874390825900d1 0x8a412d813f0566 0x9c40b8d2b045a) (w 0x1d34000803f150a 0x205c11687ed0026 0x1d343f64069804e 0x1fc05d808c817f)) (q (w 0x4c11687ed00d2 0xfc01388170fb6 0xf242c440018002 0x1c1a013c6871496) (w 0x29c405484450082 0x34395841f021e 0x1364269869b02be 0xcf412e837d0216))))))) (q (q (q (q (q (q (w 0x10652987f2807f 0xcf2034c1d30401 0xe145a7407f899e 0x2ee2046c3f107e6) (w 0x1bd45b340bb8a72 0x2e1c29d8a008187 0x7bc0f88aff0382 0x33e5be8b84818b)) (q (w 0x126a06ac27b1969 0x2342ed40db82d6 0x14bc2828419010e 0x164a046c5050832) (w 0xc8411f407180e2 0x94423340dd835a 0xbfc4f184b281bf 0x18cc34385f10bde))) (q (q (w 0x23f415e826481e3 0x3ee1d781dc81ef 0x2712075c0e501d5 0x3f607e81010722) (w 0x1252087cb4108f1 0x18dc067411182ea 0x91c12a81d7019f 0x91c69541158526)) (q (w 0x91c32481ac825b 0x1b8208ac1150532 0x23843ab86810802 0x1a14400412f8916) (w 0x141c269836b0d36 0x191c34084bb06e2 0x1ac61f81a102e6 0x117c097835d0902)))) (q (q (q (w 0x196c067881708d2 0x75c114879f170a 0xbcc17c81e5044e 0x1d3c47e84970402) (w 0x35c123825304aa 0x1f9c0728d0b0532 0x1672067c2930c6e 0x16dc120412f9276)) (q (w 0x4de495882a8263 0x13a067c0cf16fd 0x132c3f7404f879a 0x4fe23f80e6827b) (w 0x52606781ef18f1 0x33c001825301cd 0x33c14c8900829b 0x45608a80ce82a7))) (q (q (w 0x52402a804907b1 0x109c09f8b190cea 0x75c1138b850cb6 0x4b4001825304aa) (w 0xa4c31b82f505f6 0x12608a8153019e 0x454067832f05d1 0x18dc0a68049090a)) (q (w 0x32fc417404982a6 0x18dc488413f85ce 0xbd409382fa8293 0x33c024815305e6) (w 0x7045364049822a 0xc2431b86490b16 0x91c12a863703de 0x205a067c12d0092))))) (q (q (q (q (w 0x8ac19d87310056 0x12ec3d08165045a 0xae11288fb0d02 0xac08ac3390dd5) (w 0x53663f825c8057 0x1e84150816501ca 0x1a1c14e82890976 0xb9c0874153857a)) (q (w 0x244ed8089021f 0x8ac0b285a702a6 0x9c42a487a11a66 0xa2425d802b045a) (w 0x205c15e8687053a 0x19cc0294153845a 0x67405a80ad04fe 0x2412486b5053e))) (q (q (w 0xb9c36e40538d0e 0xd741e883cb149e 0x8640e081bf0456 0x8940d6822d02a6) (w 0x1422056c02b0b4e 0x188429e81f301f6 0x3bc0ce415b8cfe 0x56c339827f0282)) (q (w 0x43a077c687053e 0xa2429e84bb01f6 0x2b42e480ef0496 0x8b402981c102ca) (w 0xaf41158153037e 0x169c11281ad0f42 0xcf2056c02b022a 0x14f425d80fb05ce)))) (q (q (q (w 0x594077824b0512 0x35c34a880681df 0xf2c14f8a4f095e 0x177c2e4827106ba) (w 0x2b43d480ef0a92 0x6fc0e0821900a6 0x594116822b02a6 0x1a1c0d687a1057a)) (q (w 0x87c0158115044a 0x14e11584e88057 0x894029833711f5 0xfc3e540ad82ca) (w 0x2b4360814d177e 0xfc260881c807f 0x87c07b87e10056 0x205c1fe87fe807f))) (q (q (w 0x92c29f8ce2815b 0x70468e869913b6 0x1b42077c2bd0d0e 0x12c449a86e90576) (w 0x8ac10a8cc509ae 0x32dc29e802b1036 0x8ec11682710496 0x1a1c150829f17c6)) (q (w 0x43e15e8811043e 0x175c173840f0155 0x1a1440340ab8abe 0x2ac41287a90a0e) (w 0x135c26989350d36 0x141c2f688028157 0xfc05588210f4a 0x8ac11688111036)))))) (q (q (q (q (q (w 0x324c5c184d6807f 0xcf2055c687102e 0x2ac5df82e70bc6 0x204428382e709be) (w 0x594116822b057a 0x30a45df80aa822b 0x205c5f4833d09be 0x8ac11682bd1022)) (q (w 0x16d2055c11502ca 0x1a1c2e3862501ea 0xaf41aa803f0156 0x2ae0b2810f01ae) (w 0x17341b083d50161 0x15429f85090b42 0xac67182170112 0x2434c80ef00a2))) (q (q (w 0x204410f808f01ea 0x8b4699810f0352 0x347412581c10d0e 0x339a015c2bd0156) (w 0xb9c27a87ab0a2a 0x31fc2c28c711a1e 0x2c62ae88111036 0xbc43ef85630f31)) (q (w 0x1cf439b869d126a 0x544173810910ea 0xd8449e806b0ab6 0xbbc2b984690916) (w 0x166c33e80b10af2 0x247c60c855d0b2e 0x342c011897d03b6 0x3dc07386a30de6)))) (q (q (q (w 0xd4c0d48811043e 0x9c411d822d1a66 0x67468e824b04de 0x8ac0b2810f0056) (w 0xaf405581c10d0e 0x313406b803e8057 0xb5c13d8353021e 0xcdc116835900a6)) (q (w 0x204434382bd0056 0x1034130402b91fa 0x10041f1403f8396 0x7344ab81ac80a7) (w 0xb342428b8480d7 0x2c64e786608157 0x15e02b89210205 0x3be3438637002d))) (q (q (w 0xb5c1ac40f58d12 0x22fc4704103857a 0x105c46e87d90a5e 0x13644558528821f) (w 0x3d43ab802a822b 0x3bc07b86888283 0x12602482a081df 0x3de012802313e5)) (q (w 0x1aa00ec01d0cd1 0xa8c59589e90406 0x1ae12a863b053e 0xa720a6c1ab1841) (w 0x6dc024c6370092 0x6ec165804882a7 0x5ce015801682b7 0x8cc3e381690f35))))) (q (q (q (q (w 0x5ee15f86b482d3 0x143a0c2c3d50dc9 0x1a1c0a341878a0e 0x62624f872e828f) (w 0x43a046c1950119 0xd74186410f8a0a 0x65600384488327 0x19a028c05100ad)) (q (w 0x140c31640578182 0x30632080e080cf 0x562028c00300a1 0x3c430240e18582) (w 0x49434140f18c0e 0x215c5b283f082b3 0x5cc2818016832f 0x2f4c0c887ca802f))) (q (q (w 0x1e7c03b86cb02ca 0x66400b8141101e 0x1b3440c417382e6 0x6861a5880e833b) (w 0x69611583b70281 0x180a0b9c1730345 0x205c3f0801307c2 0x234c34d880f0f3e)) (q (w 0x50426b84d3126a 0x8b40b981a5002e 0x18dc01f40178456 0xfe0d48017058e) (w 0xb1c2ba8d370585 0x6b401fc03f002e 0x35408141738f42 0xb1c1048637035a)))) (q (q (q (w 0x3561128017169a 0x50428081910af5 0xc5408a410382ca 0x40c3cb87af0216) (w 0x6640c882c70c6e 0x1f8400b80d502ca 0x40e0e0804881ab 0x23ea06ac0ef01a9)) (q (w 0x3be00b803f01c2 0x31340e5862511f5 0x18dc16380ef0092 0x40a077c01701aa) (w 0x42e0778017058e 0x6b4312851f1555 0x42c01f821f02e6 0x3bc06a8017058e))) (q (q (w 0x5c01580f4802f 0xae04981a0802f 0x25200bc22d002d 0xfe4158831026e) (w 0x25626f86ed04b9 0x35661b89830dc5 0x6b4077c57114bd 0x356c65240f59896)) (q (w 0x7a42d18c250176 0x14e407a81ad19c6 0x2ee44bf83008177 0x42e106868081eb) (w 0x20a208ac97f0255 0xa94082412b9902 0x5ce06b830a8283 0x6460aa821114cd)))))))) (q (q (q (q (q (q (q (w 0x12e20ccc2a50db5 0x220d1c4b51802 0x1a1c15f817b011e 0x5ee01b8b00811f) (w 0xcc0d2c0170001 0x1fdc1fe87ea8067 0x187414280188367 0xcc4386838e8033)) (q (w 0xc9c1988166836b 0x7260908c9a8377 0x35c20e5c1db00c1 0x8fa0eec637059a) (w 0x5ec47041f9866a 0x13ac0d482d51432 0x31aa0bdc4e709c6 0x294a0ffc4e709c6))) (q (q (w 0xa43ce42038a6e 0x305c04880530aba 0x100449a86a911a6 0x24b406485b28053) (w 0x3fa048cb01020e 0x16ca07fc10504ea 0x274406f4219816e 0xcfc100830081bf)) (q (w 0x43408c87c512ae 0x58a115c1d30212 0x145c28d80ff01ae 0x5ac1a840ff80de) (w 0x6b410680de82c7 0x3fc10081630fd6 0x14140e9822b0f96 0x1be400784eb0976)))) (q (q (q (w 0x3a206fc2a50676 0x1c0d681c7057e 0x74c10580b30006 0x138c27580df0146) (w 0x145c28d851909ce 0x169468f853c8167 0x37c11785c881bf 0x13c001804d01d2)) (q (w 0x1360d580a300da 0x1804026801b00f9 0x24b4064867d087e 0x414580827904fa) (w 0x140c34380b3020e 0x146427384e309d6 0x502026c5170a36 0x146c26c863f01ae))) (q (q (w 0x13ac0b4810d0a2e 0x13e3f6804d001e 0x1f1462d8d3f0fa1 0x2c04048827d01ae) (w 0xa941828107020a 0x5fa036c351069e 0x24401480d70d7e 0xa9418287d3020a)) (q (w 0x1be41a8834f00da 0x1e5c47080770676 0x141402787c90f8e 0x146c27184bb0a06) (w 0x13ac0b4800f0a2e 0x2382014c519009a 0xd62758169006a 0xc400487610359))))) (q (q (q (q (w 0xa401988e1006e 0x2dc39d8100809b 0x24026832b0192 0xd401985170a36) (w 0xd601488e10062 0x339413580e901f9 0x6ac19585b3125a 0x229c4d88332809b)) (q (w 0x1a1c07e866101d2 0xcbc01683930a2e 0x1c02681ad03d6 0x138c273851b0062) (w 0x238427580370a06 0x240a016c0290066 0xdc0d6832f0062 0x13e014803311c2))) (q (q (w 0x13c0a6891505bd 0x1340d681eb005a 0x13ac2818035000e 0x145c28d84e709c6) (w 0xc41c980370066 0xa63f6802911c2 0x5ec01481f911f5 0x1aca014c51b0052)) (q (w 0x43426c402d93de 0x694018c1670f96 0x1e7a01ac4eb0052 0x1cb44508a890442) (w 0x43406c837708ee 0x6b440c87b711c2 0x12ec28287cb0ffe 0x13ac01481a502ce)))) (q (q (q (w 0x309c0164035806a 0x203a01bc4d90212 0xc201ac503006a 0x69400784eb0052) (w 0x35c1858d448063 0xc601a80290062 0xda01ac5050311 0x15c12a8d4502ce)) (q (w 0x694018832f09d6 0x13634385030052 0x10a201bcd45006d 0xb8c01b80990826) (w 0x245201bc32f02ce 0x13429d80370ae6 0xd4470851709d6 0x140c01481a5035a))) (q (q (w 0x27ea01ac0330062 0x74c14e40378c32 0x13601a8687036e 0xb4365817302b9) (w 0x59c281804d04aa 0xc42758029034a 0xbf2014c001006a 0x4123803183e2)) (q (w 0x2052014c0290656 0x1f2c40787ff13ca 0x140c28284d30e56 0xcc01484eb0976) (w 0xd634388908053 0x1562026c1b70539 0xb2c000404f83b2 0xcc0a9800080af)))))) (q (q (q (q (q (w 0x6f4024405780ae 0x2c3402b81ac80db 0x1e7a02bc0330052 0x1c6c1b2881700a6) (w 0x6e40eb84d30ab2 0x354371853d00de 0x1d5c0d68687044e 0x14e28285030066)) (q (w 0x14c144832b0061 0x2052018c0330052 0x28740ed880f00c2 0x1a0433f8b670b4e) (w 0x1fb4088879e80a7 0x35c185800080fb 0xcac0d6822700fa 0xa40198053060a))) (q (q (w 0x140c02b87570062 0x28741d84031834a 0xc4014867f0066 0x205434085a70396) (w 0x1ffc2818029101e 0xc401984070a0a 0x14c4c983b080a7 0xdca018c0290062)) (q (w 0x13c57f405381ee 0x664026404f837a 0x6b4000868704aa 0xcc01883050656) (w 0x1341138168809b 0xc9c19581ad0662 0xcc19387ed0066 0x95410c8034809b)))) (q (q (q (w 0x15e0f88032806b 0x1f617e85f301e9 0x401a81d30369 0x13433f8621035a) (w 0xcc01485030062 0xc401489a08063 0xa45bf8ade8053 0x1b34106832f0356)) (q (w 0x542a240318052 0xd631e8a96802b 0x1361078205114d 0x1632048cd2f0691) (w 0x9ca04cc3b9077e 0xde0aa8905006e 0x28e59a846106c5 0xda059c6391839))) (q (q (w 0x339415140378322 0x2e9c6308362816f 0xffc0c184de8193 0x37e00b813081b3) (w 0x1b9a074c2bf0401 0x18f453040f58116 0x3f600b87ec81ef 0xfd417c80230535)) (q (w 0x22c28386cd0346 0x18fc15281bf047a 0x4c40c81df072e 0x14fc07b8813102a) (w 0x6fc11e80f503b6 0x1407e85070d9a 0x3dc07a853e81ff 0xe3430b40f78d9a))))) (q (q (q (q (w 0x160a080c00306ba 0xc07b8b7f191a 0x41607a808b01fe 0x16c2088c0170b79) (w 0x5c0df823d03ca 0x214435b88428283 0x20520a6c83b109e 0x534409881b0406)) (q (w 0x1d0c14d82f31a32 0xd9401181a90eaa 0x251c11c833b09ae 0x3d440b804903ca) (w 0x5c04581bf047a 0x3dc07f86cd0006 0x43c5ab40f78282 0x5940888a47082e))) (q (q (w 0xa94672829a821f 0x79407e81418c7e 0x8c0df8229047a 0x22c07f8003128e) (w 0x41407b80f5021e 0xa8c1118ce481eb 0x6fc07a815b0d0e 0x124160862a81ef)) (q (w 0x3de07b801b0042 0x6fc11e81e50471 0x3de0ad80f7002e 0x1e7c46684a31ae5) (w 0xc3c408824709a6 0x242082c73b18fe 0x8f40f2810501ca 0x44407e80f7037e)))) (q (q (q (w 0x161207ac0f50a0a 0x18f45af40f78202 0xa94672829c8203 0x88407e80df0c7e) (w 0x41607a81bf044e 0x10642828977016d 0x2de11081bf044e 0x502082c0f5020a)) (q (w 0x89c11080fd01be 0x41434389470046 0x6fc0c780ff0006 0x3402087c0f5010a) (w 0x1064162802706c2 0x4143438c8d021e 0x3dc080823d0006 0x6fc0c78227045e))) (q (q (w 0x9e07f80f5010a 0x80467282bf0535 0x88401380e5010b 0x3d40df823d044e) (w 0x3941668704804f 0x39601386370006 0x2dc02480df0e75 0x9c31b80e5037e)) (q (w 0xcc013c0fd01ea 0x37e00185ea816f 0x5f405e80b900d5 0x39612a863b1402) (w 0x346001808901a1 0x59c15b808d02d1 0x52a07bc01701eb 0x6a44e440ff8052))))))) (q (q (q (q (q (q (w 0x7c42d18cc48203 0x14bc338852c820b 0x4460f78920821f 0x123a0a0c24b02f9) (w 0x1cac08984d90152 0x255434440a989a6 0x6c3a741138a82 0xff403f40218042)) (q (w 0x52e014811280ff 0x78a0a6c4bb0569 0x5bc34241538302 0x347c1258d2a82ab) (w 0x33630580cc82c7 0x2452049c09307bd 0xd5a01bc03703fe 0x2cc40c416f8a6e))) (q (q (w 0x12f425f88fe8167 0x5ee26a81d482e7 0x20620bfc41707e1 0x14e42c041818c0e) (w 0x62657188188307 0x6b20c7c7931031 0x7c45ce86e3184e 0x1fd406687f68333)) (q (w 0x140c3e641b58ffa 0x59e0b3816902ca 0x150a0e3c6af0cdd 0x1314019800104aa) (w 0x203c18e8687021a 0x20743e585030fda 0x177453d41cb8052 0x1d741af83611132)))) (q (q (q (w 0x6e429c80bb04e2 0x2ee34382630a96 0x6e60d6833f16f1 0x76616986271ae1) (w 0x77e20e8687078a 0x76463e844f1a35 0x76628e85050d0e 0x1c4a055c0ab0001)) (q (w 0xdcc68f862f0be6 0x774166842b0202 0xe342c08001002e 0x141420d80ab03ae) (w 0x2ae0ef81d90052 0x186c4fd82210359 0x75e20e851d0d0e 0x75c282822318f9))) (q (q (w 0x147434389fb035a 0x1d7420d818283b3 0x19644fd838d03b2 0x60e28e85030d0e) (w 0x53a0ecc21f0395 0x166659805900ca 0x2b2c10282130b41 0x140c28281d900b2)) (q (w 0x16610485210a32 0x19619683230395 0x140c28281ed00fa 0x186c055805880fb) (w 0x68202cc18312be 0x1d5c269871b0c9a 0x1641fb81ad039a 0x31f4565414f8a06))))) (q (q (q (q (w 0x394026853b0d8a 0x140c28281cb05ba 0x75c05585210a32 0x53c03281a700b2) (w 0x136019814f043e 0x704490853f003d 0x10944e983c702ae 0x14140f2822318fa)) (q (w 0xa4343875b0a3a 0xcc0e982dd035a 0x7e0d2804d0156 0x7a026c1e50065) (w 0x200fc95f0442 0x198200fc01f0582 0x7c343851d0bc2 0x1240e08a6a80b3))) (q (q (w 0x147400f86611a1a 0xcc00080590d0e 0x5d40b88794803f 0x7c40e786ac80b3) (w 0x1a6c3e580d71512 0x2054269840b0932 0x203c3cf8077158a 0x14741fb86870026)) (q (w 0x1d5c00080330a42 0xae431f40658a06 0x16440d87b70157 0x19400f800101fa) (w 0xcc072800080cb 0x1674106812e829f 0x108c01485030a0a 0x33ac2c8412f80ca)))) (q (q (q (w 0x2b1406685a900f2 0x2b3c0978815073a 0x1d2437c8755172e 0x20643f684d10676) (w 0x205c0a782e5002e 0x440e880f1036 0xa428180330026 0x108c3ab801f07ee)) (q (w 0x1043fb40cd80ca 0x4be2af873e8083 0x17a436384310db1 0x333418d8acf0bce) (w 0x204c29c834f1032 0x5c3f68b97025e 0x206c40b82e50502 0xcc0098001103a))) (q (q (w 0x12c437c87550dd2 0x33429a800f0676 0xfdc00f80650846 0x31c448f400f8052) (w 0xcc0008053009e 0x19421184210d0e 0x14ec29f8505003e 0x2062007c0cd001e)) (q (w 0x92c40c401f921e 0x14e1278818809f 0x2062032c5ff1031 0x180440c40cd8bfa) (w 0x53e29c8818825f 0x14fa0abc8b31031 0x17ec40c41718bca 0x60e30c881882eb)))))) (q (q (q (q (q (w 0x11020d0c43b1031 0x179422141cd8bca 0x75e21e8818839f 0x20620ecc5ef1031) (w 0x186c40c41dd84aa 0x78e2f2853c83bf 0x20620f5c9f31031 0x179456341ed94ea)) (q (w 0x7fe548881883f3 0x2062101c8711031 0x2b5440c42058f02 0x8363ae88188417) (w 0x2062107cb1d1031 0x17944f6421396aa 0x8ae5d188188433 0x2062116cab31031))) (q (q (w 0x1c3440c423194ba 0x8ee38f8818846b 0x206211ec8a71031 0x17945b3423f95fe) (w 0x91639088188483 0x2062124cbe11031 0x1cc40c424b920a 0x5f60be881880e7)) (q (w 0x2062126cb8d1031 0x112c40c403b8076 0x19e2f28066849f 0x20620c2c5e50309) (w 0x17940c342518bea 0x90e1218818830f 0x206212ac38f1031 0x27a440c41f783ee)))) (q (q (q (w 0x96e2f2877084b3 0x206212fc66b1031 0x11c40c4147828e 0x3160628818808f) (w 0x206202fc05f1031 0x1ac40c42618ade 0xfe2f2803e80d7 0x2062078c0f11031)) (q (w 0x2d4c40c401d803a 0x68e2f281a284c7 0x20620c8c1911031 0xd0c40c40198032) (w 0x5060a0881884cb 0x2062064c0c91031 0x58c40c40e581ca 0xde01b881882c7))) (q (q (w 0x2062061c5e50185 0x2ec40c41c7838e 0x72e0e588188177 0xa7203ec07d1031) (w 0x6a43438277089a 0x11d43f742678356 0x131412b426b8fe6 0x1fac1ff833c84af)) (q (w 0x200c021880484db 0x18469d858e84df 0x382030c4d70e96 0x6d43fd40e18352) (w 0x10e2d48042836b 0x9c603780d70d85 0x61e0ce8187039d 0x46643281190e4d))))) (q (q (q (q (w 0xfa405c80b701cd 0xafc08342738172 0x27e35183c5013e 0xe408382bf1a35) (w 0xc04f893d0452 0x10fc22d835f1756 0x9cc28286a30172 0x50c09a805c8073)) (q (w 0x13c0a0827f0a76 0x8a40b18223035a 0x25bc00b893d033e 0xa6429d817c80bb) (w 0x3cc050805c813f 0x116422d83ef0072 0x22405c81cf087e 0xe613985050d46))) (q (q (w 0x16c490809f0439 0x9cc0448039075e 0xe605c81cf12de 0x17640f81190fc9) (w 0x14b40c5802d09b1 0xa5c32f803d00ba 0x248410e812718f6 0xc21680d70e12)) (q (w 0x308c5d586a30026 0x25bc21f845906be 0x2e401c8187039e 0x9cc02a805b072e) (w 0xb613980391752 0xb428383ad1751 0x61c019402d84e6 0x16e05c85070073)))) (q (q (q (w 0xdd404081110065 0xe202ec43f06be 0x74c68f40398a0a 0x79c292823902ea) (w 0x5c1f589210382 0xd7c49e870912de 0x8a407481628103 0x1cd404080891242)) (q (w 0x11641ba805d0072 0x2eac21f81cf06be 0x2e401180e700b6 0xb40118009005a) (w 0x122016c0010172 0x6ac31b82c119fe 0x16e01486888073 0xe601c815b0359))) (q (q (w 0x2ea02ec1c30165 0x53c124817d03ee 0x8545dc408192a6 0x14140238081000e) (w 0x2cc101814f0226 0x11e05981c100ba 0x113405885c103d9 0x2b7400f81bd0522)) (q (w 0x53c4a98c1506c6 0xa4339852a80bb 0x295c0e381048103 0x174124808103da) (w 0x834003817d087e 0xdb41c183870766 0x93400f895306c6 0x11c0a78c150192))))))))) (q (q (q (q (q (q (q (q (w 0x6740a881ca80bb 0x8ec3788017022a 0x31c0d081f708b6 0x7fc13181df006e) (w 0x63c60a80c9003e 0x53c4a9805d040a 0x241d78230806f 0x69c65c8585004a)) (q (w 0x2060a789530b9a 0x68404089bb14b5 0x3054064824d003e 0x174102835f008e) (w 0x27e01b814f12a6 0x63c25480ef0899 0x53c4a980cd00ba 0x93400f8081013e))) (q (q (w 0x1741af8047182a 0x154a00fc037029e 0x7c00383b31376 0x81460a80c9049a) (w 0x16c0a7895300ba 0x23a42ce400792a6 0xdb41d38362803f 0x7b43288230806f)) (q (w 0x53c4a98c65019a 0x319a02dc14b008e 0x1401280230ca6 0xdcc118807d0302) (w 0x14ac0d6820d18ca 0x53c4a9801914ae 0x7b200cc05b008e 0xd7400cc01918ca)))) (q (q (q (w 0x7c01b8a7b0312 0x82c0a58047029e 0x14141f3852a803f 0xd84115820514f6) (w 0x53c4a9820b003e 0x1774118401f808e 0xd8411689bb06be 0x1c00f85990296)) (q (w 0x254c0a7822b040a 0xf541e880188047 0x7c0a5804706c6 0x85456e40198046) (w 0x96003814f12a6 0x64282821b032d 0x1c00f8599004a 0x15d431840378046))) (q (q (w 0x97c65c40478352 0x254c1068555008e 0xd8c00c8b03006e 0x7c1038023004a) (w 0x1e0a780070296 0x6603c811702bd 0x7e2c389d700e1 0xcb446d8d250469)) (q (w 0x16e417e4023847a 0x16433b87b2804b 0xcc1328000806f 0x1660658254808f) (w 0x14340b983790125 0x31640e8804880b7 0x339461a405d8596 0x355c087407d835a))))) (q (q (q (q (w 0x14c4557852c8103 0x2060c580810127 0x57204fc5051775 0x8c12c40a18212) (w 0x2c617280328047 0xca059c8db0065 0x268c5f740bb8196 0x2243468ba90aa2)) (q (w 0x2d8c28383ad0006 0x16340fe81e08113 0x3062063c39d199e 0x2f8c526802102e2) (w 0xa9404d4021838a 0x3f401986870042 0x14cc0b281388043 0x424097805f152a))) (q (q (w 0xb5c58b82670582 0x3f400786870c56 0x35c003801d03ba 0x71411f82a503d6) (w 0x840e580330a06 0xa940a24007802e 0x79410e8d0b0fda 0x1be40df8687002e)) (q (w 0x2052007c0330676 0x205c407881d02de 0x1d2c40987570043 0x1c29d80e509ae) (w 0x17e01980290a06 0xbfc01b80d70e71 0x339416b808f0546 0xc00b8229035a)))) (q (q (q (w 0x17c0df822f0d0e 0x72007c033001e 0x3c61b874f03c6 0x14140198007037e) (w 0x30da003c0030a06 0x22c00380031962 0x1bf40e6400f8066 0x4b401281ac80bf)) (q (w 0x960df82230452 0x1c0e982950359 0x5c00d80250202 0x23e01981f10106) (w 0x135403382f503a9 0x1240f1810500be 0x4040478be30536 0xcc0f8801d004a))) (q (q (w 0x6c041808b001e 0x6fc0038005002e 0x3c3a78032801f 0xe84349400f837e) (w 0x119c00684310e1e 0x102c26c83bb083e 0x6e269872b021a 0x762dd82cb00d9)) (q (w 0x9603d836707c9 0x1f2a02fc05d08a5 0x872033c513098a 0x9c06f406980d2) (w 0x255c03a824480db 0x33c3f340758372 0xb046a9865c8107 0x79434f408b8d0e)))))) (q (q (q (q (q (w 0x26e24d87ca811f 0x3260ee8bf90242 0x22e019808b0001 0xcc00089030205) (w 0xda4059831e8197 0xe8c22840cd8066 0x33e01980010166 0x33c3e584c30035)) (q (w 0x142405b80cd102a 0x203c000846d08e6 0x31fc3db808b035a 0x26a00dc81d08d2) (w 0xcc0418bf90166 0x199400080170fda 0x37e11180ac8137 0x6c441809b016e))) (q (q (w 0x31fc0458001035a 0xe6200dc80f08d2 0x49417d409b877a 0xcf425d810a81d3) (w 0x2074197809b015a 0x6c283808b035a 0x31fc000803300ba 0x136c5fc40ad88d2)) (q (w 0x37c23c40ef8106 0x178a06fc4d3119a 0x2b433280df011e 0x1740d6801b0a0e) (w 0x11a400080330116 0x6e009881118fe 0x644125818300e9 0xcc02e820f035a)))) (q (q (q (w 0x3b40ae40758002 0x98437d86bb069a 0x2dc02c87cb063a 0x1fb400986870a12) (w 0x6b45fc8109002e 0x40ee805d041e 0x31fc03a881d0066 0x3243db880f08d2)) (q (w 0x1fb40d68075103a 0xcc00b820f00ba 0x31fc23480130002 0x424613401b8036) (w 0x2ac3f6407589b2 0x400b881b0f6e 0x1d407686da811f 0x2fe405987cb063a))) (q (q (w 0x1fb402e8083035a 0xcc3db808b103a 0x5c047802908d2 0x4c000801b000e) (w 0x1c02c81ca8037 0x1760008033002e 0x97415c814d1039 0x204440787ed1232)) (q (w 0x22e00d80171036 0x2074047c14d04b9 0x20443f682b9094e 0x400d80171036) (w 0xae404740ab8026 0x4845f28a62811f 0x23c40e82ed0f96 0xcc0ee808b0036))))) (q (q (q (q (w 0x5c3f682b90156 0x5c09888111036 0x129c40e408b8002 0x183412a408f8052) (w 0x1fb415c808f0396 0x206c0198017000e 0x4c045801b0002 0x2dc065408b8f6e)) (q (w 0xa404580010a12 0x1f2a047c033065e 0x2b615280ab85da 0x20c5fc829f0166) (w 0x1a1c28280b71022 0xcc000808b0036 0x34c02f40c9903a 0x17e2288331019e))) (q (q (w 0x12ec08487cb161a 0x97426c816d016e 0x22c00d880f0a12 0xa440880330002) (w 0x97403a845c8197 0x4045801b003a 0x7601488110066 0x137c24c83dd09c9)) (q (w 0x1240d7802f102a 0x22c00d809b1a4e 0xa440880330002 0x204c06585070ffe) (w 0x18a440b402f83c6 0x1ffc00e802f019f 0x204400d80cb0a0e 0x2cc02f401d8052)))) (q (q (q (w 0x12ec2618b0d0f96 0x203c284825d016e 0xcc000808b0036 0x1e7a017c0291022) (w 0xa7c67280d9046e 0x6c343809b1a4e 0x204401980010116 0xbc28387ff0052)) (q (w 0x141c3ff80cf01ae 0xa4408801d005e 0x89c05d401d8036 0x4343cf82ff0f96) (w 0xcc26c81550212 0x1f2a017c4d30d36 0x349c1cf8bf90166 0xbc06b829f054a))) (q (q (w 0x141400387ff0106 0x6c34381791022 0x207401980010116 0xcec37c84d3119a) (w 0x1a7c58b8200805f 0x205c3e582370242 0x364314861f0f3e 0x141c28187ff1022)) (q (w 0x7440e802f101e 0x6c00080330fda 0x2dc02c87ca803b 0x174408850902da) (w 0x400d880f008e 0xe4073402f8066 0x12ac0eb835b00d6 0x22c0c1824f0076))))))) (q (q (q (q (q (q (w 0xee000803303ba 0xa7c07380c50ddd 0x22c3438d270072 0x11e000803303ba) (w 0x2fe411a81210159 0xec40e804701de 0x6c01785031022 0x401981dd0116)) (q (w 0x334047853a805f 0x39428480b70192 0xa7c693871100ba 0x774343802f01ae) (w 0x11e000808b0066 0xec09080ab1039 0x1741528811008e 0x35c0358711053e))) (q (q (w 0xcc3f681dd005e 0x22c00d86870002 0x1edc0d28013003a 0x249449980088037) (w 0x584433806f054a 0x1f9a00ec01b0d0e 0xc1401a829d1202 0x70431f8569054a)) (q (w 0x1a1c00080330fda 0xd6009802f8036 0x6c01980eb0121 0x11e61285528077) (w 0x7cc01dc03b0001 0x168c3f0405d83c6 0x2c428481e300ba 0x312c01d405d806a)))) (q (q (q (w 0xd40f1805d01f6 0x11e0f4804680bf 0x17c02380fb0075 0x11e01a81e300ba) (w 0x8a467281590a11 0x2e7202ec2230076 0x49c0d680d70142 0x6c01d809103de)) (q (w 0x134c34d822300bf 0x176000803300ba 0x56406b82990039 0x6c01d80910006) (w 0x3a4382401d8066 0xd4406b85e3054a 0x69c0f280750d3e 0x1ffc40b8c4f003a))) (q (q (w 0x12bc34380330fda 0x1a6c19d87310df2 0x18a441c401d89a6 0x7428440759006) (w 0x103c0a9401d80ba 0x88421a879f0f96 0xd4415289330012 0x1a1c3f6880f00be)) (q (w 0x1a6c19d86f90036 0xcc40b850709a6 0x11c02e801d00da 0x102426f401d9022) (w 0x4c00e8000808f 0x6b44bf8b9c803b 0xcc01d81f101aa 0x78c62585050a06))))) (q (q (q (q (w 0xca01dc01d005e 0xec014805d820a 0xbe00e802f03c6 0x1c28286870139) (w 0xee0178171003a 0x1f2c11480b319f1 0x20742378a8f03b6 0x140c0198815101e)) (q (w 0xbc40980070052 0x13443a484d30e56 0x743ab801d0076 0x13443a4802080bf) (w 0x1d5c014803b1026 0x17c017801d0a06 0x37200ec0130002 0x69400e4021843e))) (q (q (w 0xafc027829c803b 0x7400d86870382 0x1a40718ba08053 0xa4013823f03d6) (w 0x400e801b0382 0x342013c0330a12 0x2f401681290692 0x14ec64b8b8b025e)) (q (w 0x6a40d5814700a6 0xa600e801b0d0e 0x79400e82090479 0x8246988128805f) (w 0x6b401780d1184e 0x7413240298052 0x1424014803b8002 0x29a014c0270066)))) (q (q (q (w 0x740a380530652 0x6b40178000809f 0xcc0138029009e 0x1aa013c0330076) (w 0x2d6c00480e30e2e 0x7434381dd02b2 0x401385070036 0xb242b540278066)) (q (w 0x8c29d81f500b2 0x6c00380e503ba 0x40138503003a 0xcc00e80270396) (w 0x8940104007806a 0xcc00380270036 0x2ada00dc19d000f 0xda00ec001000e))) (q (q (w 0x1c0b28081013e 0x8e030826e8043 0x1742013c3fd15c1 0x18a014c0990b56) (w 0x172c0bf402f800e 0x1c20b8c03000e 0xee0038b7e806b 0x2eb2027c0070101)) (q (w 0x14e00383f5175e 0x11a00ac46b0029 0x11432b404788e2 0x42022c07902be) (w 0x1f22008c05b0d92 0x1ec43cb818d01b2 0x16e003852a80b3 0x14ba02fc00707d9)))))) (q (q (q (q (q (w 0x1c25c4061800e 0x1a6003821280c7 0x252a035c00714a1 0x1c646406d800e) (w 0x2060038a8080f3 0x302041c0070f59 0x1c025408b800e 0x23e00381848097)) (q (w 0x96a01ec0070079 0x1c4a34091800e 0x26e00381948133 0x68a028c00700a1) (w 0x1c049409d800e 0x176426785c2800f 0x13ca02cc09500b2 0x18404081930146))) (q (q (w 0x82030c4170266 0x1e6a040c1650362 0x3d2049c4e104da 0x9c41b40818102) (w 0x20b44208845100a 0x1fd2013c33b0eaa 0x1fdc3f587ef02de 0x5a204ac7f30ffa)) (q (w 0x1e41ba402f805e 0xec00040798132 0x27e0d287ec8133 0xc1409082b70ad1) (w 0xd1c0f882fd0606 0x1a420a40a18066 0x7c406883ab00a6 0x89c09f40538066)))) (q (q (q (w 0x2843aa8ce50baa 0xeac01988170676 0x4142d28c250b4e 0x27c0f881e319c2) (w 0x400d80330002 0x78c00d805280d3 0x14e01983ab1872 0x17c1fb801509bd)) (q (w 0x157c1cb83650052 0x275c00f8041008e 0x1fec3fb87f10fe6 0x1d0c19d87550fea) (w 0x561ed84d70e96 0x7e41e804310a5 0xca014c2470065 0xca401940418656))) (q (q (w 0x27e0ab803280bf 0xca050c1250065 0x48401940a38246 0x2ae17c8032814f) (w 0xca056c2f50065 0x46c01940b3823e 0x30617e8032817b 0xca062c3010065)) (q (w 0xcc401940c985fe 0x33618180328197 0xca067c1dd0065 0x94c01940d183de) (w 0x356179803281a7 0xca06cc32f0065 0xbdc01940dd865a 0x38e4ab803281bf))))) (q (q (q (q (w 0x782073c1eb0065 0x30dc01940e98162 0x3be613803281db 0xca079cc1f0065) (w 0x34c401940f599ca 0x406128803281fb 0xca081c3890065 0x96401941058922)) (q (w 0x42e5c58032820f 0xca086c69f0065 0x3384019409b8136 0x1260248032821f) (w 0xca078c0f10065 0x72401940318062 0x44e0dd80328223 0xca042c0850065))) (q (q (w 0x2e7401940e581ca 0x45e4848032822b 0xca08cc7e70065 0x66401940398072) (w 0x1f603e80328237 0xca058c0b1018d 0x288c0d640338fd2 0x17542b481b2818f)) (q (w 0xcec3aa85ad03f6 0x3bc06340e981d2 0x1fc40240ef822a 0x3c203fc8470fa2) (w 0x27e08b809f03ae 0x18c152802d0535 0x6bc18283970db6 0x4dc01f80c900e2)))) (q (q (q (w 0x464051882d10ba 0x5405b81170096 0x76c40b80170036 0x344048401581a2) (w 0xa6a016c04b000a 0x37c263803f8186 0x13401681090156 0x7a031c04b037e)) (q (w 0x1f2c03f881d0dbe 0x1df4031802d014e 0x6c0ed88170676 0x403480151022) (w 0x2405180cc802b 0xb604480b70232 0x424031c0970439 0xc00281bf0122))) (q (q (w 0xb400d88110096 0x560348001002a 0xb616581b70091 0x4c000803b0029) (w 0x12602083b0802b 0x1a611785690125 0x1fac544822f0f35 0x1fe391883c80e3)) (q (w 0x24e2b480690fe1 0x2dc40d808b1021 0x30e000803b012f 0xc14024805f0125) (w 0x3d406680c90402 0x4c00b82230452 0x12600080150186 0xa6a049c0b70011)))))))) (q (q (q (q (q (q (w 0x1c431f82a5098e 0x29c15b8109042a 0x24c25788a1002e 0x3d402480a10146) (w 0x400a82290446 0x4114822300fa 0x3ac0424071802a 0x16619d873100b2)) (q (w 0x1f63f880db0f9d 0x164042c3050181 0x1c440e807d00d2 0x88c117822901ea) (w 0x24c00b80a7056e 0x2840518009037e 0x400a803b0092 0x1264bf80ec802b))) (q (q (w 0x9ba02cc0a90161 0x14dc02c406982ee 0x1d2c41f88470256 0x12bc450801909ae) (w 0x1f605b803c80e3 0x1f407680030079 0x400a81e31022 0x2001c0010036)) (q (w 0x2a4074403d812e 0x1ffc1ce846f008a 0x1c6c25788a1002e 0x205c26b874b09a6) (w 0x4203ec04b0016 0x1d41ce8c4f07fa 0x1cc4023807d1006 0xcec40b84d30e36)))) (q (q (q (w 0xe7402280588023 0x2284008880b00fe 0x1d2c269871b095e 0x12c005881709ae) (w 0x460098027101e 0x1c3c0b9842f0ea5 0xfec05486930d16 0x1ffc1ce83f90032)) (q (w 0x12bc4508815101e 0x22c005833b0e62 0x9e05e80088017 0x206c11785bd0015) (w 0x400b80150022 0x1c2a005c03d0006 0x64058807b06ce 0x34f440080130152))) (q (q (w 0x20ac40f882d026e 0x135c450874b0016 0x54001803d095e 0x401d80010036) (w 0x13401c81168007 0x6b406c80fc8017 0x14dc01280b08023 0x9600c8015873a)) (q (w 0x3ba01cc0d1013d 0x47402d403d80aa 0x354120404599a6 0x12e13587f4808f) (w 0x208441480431045 0x25840324043904a 0x1fac544879a80ab 0x15602a80c080b3))))) (q (q (q (q (w 0x1c02785230105 0xda003c1650042 0x59a010c22f005e 0x74c14d402f814e) (w 0x10466881ad036e 0x19602b80c10196 0x2bc0798c3d1571 0x334409481ad00b6)) (q (w 0x105c0278a19011a 0x2ec0cd8060809f 0x174114804f045e 0x414060821100ca) (w 0x43c60a80fb0232 0x14c00d81e30076 0x4001800f002e 0x78c4c1404f80ae))) (q (q (w 0x46c08581070232 0x15c0008003001e 0x28c050800880a7 0x14c0008003001e) (w 0x1240f1801a801f 0x14c0278001001e 0x5ec21c81f8801f 0x15a40da404989aa)) (q (w 0xc1400b8049009f 0xc44d8c3f0206 0x22408c80cd022e 0x3c000801b016e) (w 0x59464d80f68093 0x400181490092 0x14e182804e8093 0xa6c15286db0279)))) (q (q (q (w 0x1bc0af816101ae 0x5c06880d500f2 0xc14269869b016e 0x334093811880af) (w 0x1040d681b700ae 0x3c00186650062 0x405b81030092 0x5c0818305009e)) (q (w 0x400d800f016e 0x3da02bc0010076 0x12402b8081000e 0x400780170006) (w 0x1041148010800f 0x4410b80348023 0x40c08c80cd022e 0xc00080b70112))) (q (q (w 0x34410b80788023 0x33201ac001016e 0x8a4111804981ea 0x2640008011006a) (w 0x1232003c00f000e 0x3540ec803916b6 0x1a0433d821906ba 0x1141e083b508aa)) (q (w 0x400184d519a6 0x46068806d0a76 0x400b80530205 0xe629d80390022) (w 0xe40b2811102cd 0x1c00080170006 0x2440804039801e 0x3440088039000a)))))) (q (q (q (q (w 0x3c003853b0002 0x27401e8090800b 0x1408380cd01a6 0x16000800f000e) (w 0x460148047019d 0x15a408980ff0465 0x39426b874b0096 0x440648033060a)) (q (w 0x429d80170006 0x76c002800f000e 0x15a40254011809a 0x76c26b874b002e) (w 0x14ec0728013060a 0xaa019c0010192 0xca015c0770802 0xce0078007000a))) (q (q (w 0xcc07a82270f3d 0x4407280690056 0x1c29d81db009a 0x140008817001e) (w 0x89c11080f48023 0x3343ff802b0f3e 0x3c00380050022 0x204a002c001102e)) (q (w 0x10c0098815004a 0x26c34d871b0e96 0xa7c03484d309ae 0x29400d82c101c2) (w 0x13400581ad01ea 0xb431b800f03b6 0x82407a400b8002 0x4601680c5019a)))) (q (q (q (w 0x42012c0310091 0x1c00080050016 0x2e3a680c8800b 0x2c008c0291a55) (w 0x38c14d400b8096 0x34c10a8229035a 0x6c03680910172 0x2c068804d0002)) (q (w 0x1d2c00b802103b6 0xc002801b09ae 0x2e00780070002 0x4340628bdb0199) (w 0x2a400a402b802e 0x1fac3f7839d0032 0x1c6c34d87f30fea 0x5626b874b09a6))) (q (q (w 0xac00a874d0189 0x1c0058229004a 0x6c00b8021001e 0x160008003000a) (w 0x23c246896f16b5 0x17241ae836100d6 0x40518cdf022e 0x37c055804d001e)) (q (w 0xfa003c003000a 0x45c05a80790436 0x1340078001016e 0x1406f80ab01a2) (w 0x2aa43ff400b800e 0x238423383bb06ee 0x56269872b0976 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,182),(1,1884384),(2,1884314),(3,9335169525961453166763),(5,76473708756676223536816243),(7,1925350),(8,16174735539),(9,33),(10,626465670110144427320919932934),(11,1581239),(13,1499250),(14,231),(15,623996741686690534649171370026),(16,132506252214305),(17,579425459663894030720105799722),(19,86322065784966),(20,12282405043),(23,1013430325567774753),(24,139103321907373),(26,1053968771273318571),(27,105563317993505),(29,2039991),(32,16980091061),(33,623994323983120710564492034090),(37,7342811701981568587541956738416682),(38,1417387),(39,623996742056138868812214140960),(40,113811735666827),(42,623996742277463779899054833778),(44,86445797025774651914321946),(47,12685058205),(49,93469628694554),(51,5755947167478973161532),(52,623994323983120703967422169130),(53,130307229155533),(56,41875428520590413591103544069447745542),(57,1139534962821079154),(60,70730646931628240864886918),(66,11946770493),(74,60152678570769512973758263831053623360),(80,14698111115),(81,14698111123),(85,12013887643),(86,12685041819),(89,10537361547),(91,13893034119),(94,10537361555),(95,12886450208),(96,12617924778),(99,98967590617230),(103,12282388594),(104,1400971),(110,12684992669),(111,12684976283),(115,100616455241842),(123,113811735674913),(124,6752269527285920596103),(128,9298276030114297864306),(139,11476811910),(140,100617327558790),(175,157232310468622),(180,105563586428961),(199,1108009767442727026),(288,626472622134709627167352127603),(289,1108009763550158962),(299,4612167953620597448730),(308,175934276116512),(312,157240565883023),(599,432),(611,10133700634),(617,428),(619,424),(620,2147696662),(636,544999334170386520),(659,100617394946215),(845,3514655),(897,3547457),(933,3481963),(1207,16577388658),(1560,9335151511563211866284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451797 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x211441b846909f1 0x169c2e4802300d6 0x57c00684d88033 0x4c006c4d30d36) (w 0x203c00c8681002a 0x205c0ed81090016 0x1340078c310c12 0x1c001800501be)) (q (w 0x1fb2003c0010036 0x35c14d82a506a2 0x45c0df802f09b2 0x42400b80030146) (w 0x12bc38180050156 0x7c422400b8002 0x2f40b4815e802b 0x1e408b806f010e))) (q (q (w 0x3c0008017016e 0x6606880050212 0x19a00dc2690535 0x6a00fc7cb063a) (w 0x7c05e8117037e 0x136400680d700e2 0x6402580690026 0x1d2c0058043002a)) (q (w 0x12bc26b869b0e06 0x76c084801709a6 0x440b80050156 0x22005c007001e) (w 0x2c4b781010486 0x3c29d8001000e 0x162003c00501a2 0x5c26c80d70036)))) (q (q (q (w 0x12bc38184d30d36 0x45c05b800b845e 0x8405581090146 0xc10a8005002e) (w 0x2a00ac001000e 0x8410a8015006a 0x5c00180ab000e 0x140848001001e)) (q (w 0x5c05f80c0800f 0x5600080070017 0x6601480ad0481 0x31c0e982710535) (w 0x30402081ad036e 0x14269869b0032 0x4018800f000e 0x131c07340198006))) (q (q (w 0x6403980130a4e 0x42429d80030062 0x660078001000a 0x5c001802f0029) (w 0x13a00ac001000a 0x3c00c8017010a 0x3da00dc0070002 0x2dc00d8051004e)) (q (w 0xda00fc001000a 0x6b4004822701f2 0x5c09d805f01ba 0x2cc05e81650002) (w 0x5ac3e580c1000a 0x5400f80950036 0x1d2c00c8007002e 0x26007800109ae))))) (q (q (w 0x1405b80510231 0x18a00ac0010012 0x95c40a401b837e 0x1f2c40787ff00e2) (w 0x6c08c80a10166 0x140038109001a 0x3c00c8009002a 0x152002c0130002)) (q (w 0x144b780cf031e 0x3c29d80010032 0x840054005800e 0x40038017000a) (w 0x400280110006 0xe80010076 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h31 h43 h55 h59 h61 h64 h79 h88 h95 h97 h107 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3970 u43 43) u79 79) u107 107)
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u87 := (R (R (R Z4023 u23 23) u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have good : Claims4 f s2451797 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4105,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u88 (R u82 Z1103 82) 88),Z2021,(R Z2961 u125 125)⟩,⟨Z330,Z1341,Z2266,(R (R Z3227 u125 125) u128 128)⟩,⟨Z614,(R (R Z1497 u95 95) u125 125),(R u63 (R u15 Z2402 15) 63),Z3618⟩,⟨Z793,(R u34 Z1813 34),(R Z2696 u114 114),Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4127,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u88 (R u87 Z1211 87) 88),Z2055,Z2998⟩,⟨(R u88 Z399 88),(R Z1392 u95 95),Z2306,Z3357⟩,⟨Z654,Z1527,Z2470,Z3726⟩,⟨(R Z828 u79 79),Z1872,(R (R Z2750 u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4158,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1251,(R (R Z2114 u97 97) u107 107),Z3071⟩,⟨Z455,Z1424,Z2332,Z3465⟩,⟨Z710,Z1547,Z2594,Z3787⟩,⟨(R u87 Z961 87),(R u34 Z1918 34),Z2788,Z3938⟩⟩,⟨⟨(R Z270 u2 2),(R Z1286 u81 81),(R u98 Z2158 98),(R Z3122 u128 128)⟩,⟨(R Z536 u43 43),Z1444,Z2365,Z3574⟩,⟨(R (R u15 Z749 15) u31 31),(R u98 Z1739 98),Z2653,Z3832⟩,⟨(R (R Z1044 u17 17) u23 23),(R Z1982 u55 55),(R u88 Z2904 88),(R (R Z4054 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4111,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u88 (R u82 Z1113 82) 88),Z2028,Z2965⟩,⟨(R u87 Z342 87),(R (R Z1363 u31 31) u59 59),(R Z2270 u107 107),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z618,Z1502,(R (R Z2430 u79 79) u107 107),Z3633⟩,⟨Z815,(R u98 Z1829 98),Z2706,Z3881⟩⟩,⟨⟨⟨Z141,Z4132,Z141,Z141⟩,(R u88 (R u87 Z1215 87) 88),Z2062,Z3010⟩,⟨(R u1 Z421 1),Z1399,Z2313,Z3395⟩,⟨(R Z666 u79 79),Z1532,Z2479,Z3738⟩,⟨(R u82 Z907 82),Z1886,Z2755,Z3914⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4162,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1264,(R u34 Z2125 34),(R (R Z3093 u59 59) u64 64)⟩,⟨Z488,Z1428,Z2342,Z3493⟩,⟨Z718,(R (R Z1627 u24 24) u31 31),(R (R Z2620 u55 55) u59 59),Z3803⟩,⟨Z970,(R u98 Z1936 98),(R Z2802 u114 114),Z3949⟩⟩,⟨⟨Z288,(R u18 Z1303 18),Z2223,Z3197⟩,⟨(R (R Z564 u79 79) u107 107),Z1455,Z2370,Z3589⟩,⟨(R u15 Z779 15),(R (R Z1768 u33 33) u43 43),Z2665,Z3847⟩,⟨(R u87 Z1053 87),Z1999,(R (R Z2934 u59 59) u61 61),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4115 u43 43) u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1120 82),Z2039,Z2972⟩,⟨(R Z378 u24 24),Z1369,Z2277,Z3325⟩,⟨(R u15 Z630 15),Z1508,(R Z2458 u64 64),Z3642⟩,⟨Z819,(R u98 Z1840 98),(R (R Z2724 u55 55) u61 61),Z3885⟩⟩,⟨⟨⟨Z176,Z4138,Z176,Z176⟩,(R u88 Z1222 88),Z2083,(R Z3017 u114 114)⟩,⟨(R u65 Z440 65),Z1403,(R Z2323 u125 125),Z3428⟩,⟨Z694,Z1536,(R Z2486 u128 128),Z3758⟩,⟨Z926,Z1898,Z2767,Z3918⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4166,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1271,(R u34 Z2134 34),Z3111⟩,⟨(R Z506 u66 66),Z1433,Z2356,Z3517⟩,⟨Z722,(R (R (R Z1631 u24 24) u31 31) u64 64),Z2640,Z3817⟩,⟨(R u82 Z1000 82),(R u98 Z1943 98),(R (R Z2880 u55 55) u64 64),Z3956⟩⟩,⟨⟨(R u15 Z302 15),(R u82 Z1323 82),Z2240,(R (R Z3201 u61 61) u64 64)⟩,⟨Z595,(R (R Z1473 u31 31) u61 61),Z2377,Z3595⟩,⟨(R u15 Z783 15),Z1791,Z2680,Z3859⟩,⟨(R u87 Z1064 87),(R Z2008 u119 119),Z2942,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z4121 u43 43) u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u88 (R u87 Z1161 87) 88),Z2046,Z2992⟩,⟨Z392,Z1381,(R Z2300 u61 61),Z3335⟩,⟨(R u15 Z634 15),Z1514,Z2463,Z3684⟩,⟨Z823,Z1854,Z2736,Z3902⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4154,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u88 Z1234 88),Z2097,(R u127 Z3055 127)⟩,⟨(R u65 Z447 65),Z1413,(R Z2328 u125 125),Z3460⟩,⟨Z702,Z1541,Z2525,Z3762⟩,⟨(R u87 Z950 87),(R u34 Z1906 34),Z2781,Z3931⟩⟩,⟨⟨(R u65 Z238 65),Z1280,(R u98 Z2151 98),(R Z3118 u128 128)⟩,⟨(R u15 Z517 15),Z1439,Z2361,Z3559⟩,⟨(R u15 Z737 15),(R (R Z1655 u95 95) u128 128),(R Z2645 u119 119),Z3828⟩,⟨(R u82 Z1011 82),Z1955,(R (R Z2885 u24 24) u64 64),Z3960⟩⟩,⟨⟨(R u15 Z315 15),(R u82 Z1331 82),(R Z2247 u43 43),Z3223⟩,⟨Z604,Z1490,(R u63 Z2390 63),Z3614⟩,⟨(R u15 Z787 15),(R u34 Z1801 34),Z2690,Z3866⟩,⟨Z1076,Z2013,Z2953,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4108,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1107 82),Z2025,Z2962⟩,⟨(R u87 Z332 87),Z1343,Z2267,(R Z3229 u128 128)⟩,⟨Z615,(R (R Z1499 u95 95) u125 125),(R u127 Z2411 127),Z3619⟩,⟨Z795,(R u98 Z1826 98),(R Z2697 u114 114),Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4128,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u88 (R u87 Z1212 87) 88),Z2057,Z3003⟩,⟨Z401,(R Z1393 u95 95),Z2307,Z3372⟩,⟨Z663,Z1528,Z2472,Z3730⟩,⟨(R u18 Z890 18),(R Z1874 u33 33),(R Z2751 u125 125),Z3909⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4159,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1256 u17 17),(R (R Z2116 u97 97) u107 107),Z3085⟩,⟨Z459,Z1425,Z2333,Z3467⟩,⟨Z711,Z1551,Z2598,Z3789⟩,⟨(R u87 Z962 87),(R u34 Z1922 34),Z2789,Z3939⟩⟩,⟨⟨Z275,(R Z1287 u81 81),(R u98 Z2160 98),(R Z3123 u128 128)⟩,⟨Z541,Z1446,Z2367,Z3575⟩,⟨(R (R u15 Z750 15) u31 31),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2654,Z3833⟩,⟨(R (R Z1046 u17 17) u23 23),(R Z1983 u55 55),(R (R Z2906 u119 119) u128 128),Z4055⟩⟩⟩,⟨⟨⟨⟨Z88,Z4112,Z88,Z88⟩,(R u88 (R u82 Z1114 82) 88),Z2029,Z2966⟩,⟨(R u87 Z345 87),(R (R Z1364 u31 31) u59 59),(R Z2271 u107 107),Z3317⟩,⟨(R u15 Z621 15),Z1503,Z2435,Z3637⟩,⟨Z816,(R u98 Z1836 98),Z2719,Z3882⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4135,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u88 (R u87 Z1216 87) 88),Z2063,(R Z3013 u114 114)⟩,⟨(R u1 Z426 1),Z1400,Z2315,Z3399⟩,⟨(R Z670 u79 79),Z1533,(R Z2482 u128 128),Z3739⟩,⟨(R u82 Z910 82),Z1892,Z2756,Z3915⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4163,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1265,(R u34 Z2126 34),(R (R Z3094 u59 59) u64 64)⟩,⟨Z491,Z1429,Z2343,Z3495⟩,⟨Z719,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2630,Z3806⟩,⟨(R u88 (R u82 Z997 82) 88),(R u98 Z1937 98),(R Z2804 u114 114),(R (R Z3950 u43 43) u107 107)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1316 82),Z2235,(R (R Z3198 u61 61) u64 64)⟩,⟨Z565,(R (R Z1469 u31 31) u61 61),Z2371,Z3591⟩,⟨(R u15 Z780 15),(R (R Z1770 u33 33) u43 43),(R Z2673 u50 50),Z3849⟩,⟨Z1057,Z2002,(R (R Z2935 u59 59) u61 61),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4118 u43 43) u107 107),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1121 82),Z2042,Z2977⟩,⟨(R Z379 u24 24),Z1370,Z2281,Z3327⟩,⟨(R u15 Z631 15),Z1509,(R Z2459 u64 64),Z3644⟩,⟨Z820,(R u98 Z1841 98),(R (R Z2726 u55 55) u61 61),Z3886⟩⟩,⟨⟨⟨Z184,Z4139,Z184,Z184⟩,(R u88 Z1223 88),(R (R Z2086 u33 33) u43 43),(R u127 Z3045 127)⟩,⟨(R u65 Z441 65),Z1404,(R Z2325 u125 125),Z3452⟩,⟨Z695,Z1538,(R Z2487 u128 128),Z3759⟩,⟨Z937,(R Z1900 u97 97),Z2768,Z3925⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4167,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1273,(R u34 Z2137 34),Z3112⟩,⟨(R Z509 u66 66),Z1436,Z2357,Z3521⟩,⟨Z723,(R u88 Z1643 88),(R Z2641 u119 119),Z3823⟩,⟨(R u88 (R u82 Z1007 82) 88),(R u98 Z1944 98),(R (R (R Z2881 u24 24) u55 55) u64 64),Z3957⟩⟩,⟨⟨(R u15 Z305 15),(R u82 Z1325 82),Z2241,Z3220⟩,⟨Z597,Z1478,Z2380,Z3596⟩,⟨(R u15 Z784 15),(R (R Z1794 u97 97) u107 107),Z2681,Z3860⟩,⟨(R u87 Z1065 87),(R Z2009 u119 119),Z2947,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z4122 u43 43) u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u87 Z1167 87),Z2051,Z2994⟩,⟨(R u88 Z395 88),(R Z1388 u95 95),(R Z2302 u61 61),Z3337⟩,⟨Z650,Z1515,Z2465,Z3686⟩,⟨(R Z824 u79 79),Z1860,Z2745,Z3903⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4155,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1235,Z2100,(R u127 Z3057 127)⟩,⟨(R u65 Z449 65),Z1414,Z2329,Z3462⟩,⟨Z703,Z1542,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3763⟩,⟨Z951,(R u34 Z1910 34),Z2782,Z3934⟩⟩,⟨⟨(R u65 Z239 65),(R Z1282 u81 81),(R u98 Z2152 98),(R Z3119 u128 128)⟩,⟨(R u15 Z518 15),Z1440,Z2362,Z3560⟩,⟨(R (R u15 Z745 15) u31 31),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2646 u119 119),Z3829⟩,⟨Z1023,Z1958,Z2897,(R (R Z4039 u43 43) u107 107)⟩⟩,⟨⟨(R u15 Z318 15),(R u82 Z1332 82),Z2261,(R (R Z3224 u125 125) u128 128)⟩,⟨Z607,(R Z1494 u95 95),(R u63 (R u15 Z2392 15) 63),Z3615⟩,⟨Z790,(R u34 Z1802 34),Z2691,Z3868⟩,⟨(R u18 Z1081 18),Z2016,Z2958,Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4109,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1108 82),Z2026,(R Z2963 u125 125)⟩,⟨Z333,Z1344,Z2268,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z616,Z1500,(R u127 Z2416 127),Z3620⟩,⟨Z796,(R u98 Z1827 98),(R Z2699 u114 114),Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4129,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u88 (R u87 Z1213 87) 88),Z2060,Z3004⟩,⟨Z406,Z1394,Z2309,Z3385⟩,⟨Z664,Z1529,Z2474,Z3733⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1880,(R (R Z2752 u119 119) u125 125),Z3912⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4160,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1259 u17 17),(R u34 Z2119 34),Z3091⟩,⟨(R Z483 u2 2),Z1426,Z2339,Z3488⟩,⟨Z715,Z1552,(R (R Z2615 u55 55) u59 59),Z3800⟩,⟨Z963,(R u34 Z1924 34),Z2793,Z3945⟩⟩,⟨⟨Z281,Z1288,(R u98 Z2161 98),Z3177⟩,⟨Z546,Z1447,Z2368,Z3577⟩,⟨Z777,Z1746,Z2655,Z3835⟩,⟨(R u87 Z1051 87),(R Z1984 u55 55),Z2912,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4113,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u88 (R u82 Z1115 82) 88),Z2030,Z2968⟩,⟨Z353,(R (R Z1366 u31 31) u59 59),(R Z2273 u107 107),Z3318⟩,⟨(R u15 Z622 15),Z1504,Z2446,Z3639⟩,⟨Z817,(R u98 Z1837 98),(R (R Z2721 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨Z172,Z4136,Z172,Z172⟩,(R u88 (R u87 Z1217 87) 88),Z2064,(R Z3015 u114 114)⟩,⟨(R u65 Z434 65),Z1401,Z2317,Z3417⟩,⟨Z671,Z1534,(R Z2484 u128 128),Z3741⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1893,Z2757,Z3916⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4164,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1267,(R u34 Z2128 34),(R (R Z3096 u59 59) u64 64)⟩,⟨Z497,Z1430,Z2344,Z3496⟩,⟨Z720,(R (R Z1629 u31 31) u64 64),Z2635,Z3809⟩,⟨(R u82 Z998 82),(R u98 Z1938 98),(R Z2805 u114 114),Z3951⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1319 82),Z2236,(R (R Z3199 u61 61) u64 64)⟩,⟨Z575,(R (R Z1470 u31 31) u61 61),Z2374,Z3593⟩,⟨(R u15 Z781 15),Z1778,Z2678,Z3854⟩,⟨Z1058,(R Z2005 u119 119),(R (R Z2938 u59 59) u61 61),(R (R Z4068 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4119 u43 43) u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u88 (R u87 Z1156 87) 88),Z2043,Z2978⟩,⟨Z380,Z1371,(R Z2297 u61 61),Z3328⟩,⟨(R u15 Z632 15),Z1510,(R Z2460 u64 64),Z3651⟩,⟨Z821,Z1850,Z2732,Z3895⟩⟩,⟨⟨⟨Z185,Z4140,Z185,Z185⟩,(R u88 Z1225 88),(R (R Z2088 u33 33) u43 43),(R u127 Z3049 127)⟩,⟨(R u65 Z443 65),Z1407,(R Z2326 u125 125),Z3456⟩,⟨Z700,Z1539,Z2488,Z3760⟩,⟨(R (R Z940 u17 17) u23 23),(R Z1901 u97 97),(R Z2778 u50 50),Z3928⟩⟩,⟨⟨(R u65 Z233 65),Z1274,(R u98 Z2145 98),Z3113⟩,⟨(R Z510 u66 66),Z1437,Z2358,Z3524⟩,⟨(R u15 Z725 15),(R u88 Z1646 88),(R Z2642 u119 119),Z3826⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u98 Z1948 98),(R (R (R Z2883 u24 24) u55 55) u64 64),Z3958⟩⟩,⟨⟨Z307,(R u82 Z1328 82),Z2242,Z3221⟩,⟨Z598,Z1479,Z2382,Z3602⟩,⟨(R u15 Z785 15),(R (R Z1796 u97 97) u107 107),Z2682,Z3861⟩,⟨Z1069,(R Z2010 u119 119),Z2948,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R Z4123 u43 43) u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2052,Z2995⟩,⟨(R u88 Z396 88),(R Z1389 u95 95),Z2303,Z3339⟩,⟨Z651,Z1516,Z2466,Z3697⟩,⟨(R Z825 u79 79),Z1866,(R (R Z2747 u119 119) u125 125),Z3906⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4156,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1242,Z2109,(R u127 Z3062 127)⟩,⟨(R u65 Z450 65),Z1421,Z2330,Z3463⟩,⟨Z704,Z1545,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3764⟩,⟨Z952,(R u34 Z1912 34),Z2783,Z3936⟩⟩,⟨⟨Z244,(R Z1283 u81 81),(R u98 Z2154 98),(R Z3120 u128 128)⟩,⟨(R u15 Z524 15),Z1441,Z2363,Z3561⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 Z1735 98),Z2647,Z3830⟩,⟨Z1032,Z1965,(R u88 Z2898 88),Z4050⟩⟩,⟨⟨(R Z323 u23 23),(R u82 Z1334 82),Z2262,(R (R Z3225 u125 125) u128 128)⟩,⟨Z612,(R (R Z1495 u95 95) u125 125),(R u63 Z2396 63),Z3616⟩,⟨Z791,(R u34 Z1810 34),Z2692,Z3873⟩,⟨(R u18 Z1083 18),Z2019,(R Z2959 u125 125),Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4110,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1109 82),Z2027,(R Z2964 u125 125)⟩,⟨(R u87 Z336 87),Z1349,Z2269,(R u127 Z3258 127)⟩,⟨Z617,Z1501,(R u127 Z2422 127),Z3632⟩,⟨Z814,(R u98 Z1828 98),Z2700,Z3880⟩⟩,⟨⟨⟨Z139,Z4131,Z139,Z139⟩,(R u88 (R u87 Z1214 87) 88),Z2061,Z3007⟩,⟨(R u1 Z408 1),Z1395,Z2311,Z3392⟩,⟨(R Z665 u79 79),Z1530,Z2476,Z3735⟩,⟨(R u82 Z906 82),Z1881,Z2753,Z3913⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4161,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1262,(R u34 Z2122 34),(R (R Z3092 u59 59) u64 64)⟩,⟨Z486,Z1427,Z2341,Z3491⟩,⟨Z717,Z1606,(R (R Z2616 u55 55) u59 59),Z3801⟩,⟨(R Z967 u81 81),(R u98 Z1932 98),Z2794,Z3946⟩⟩,⟨⟨Z287,(R u18 Z1296 18),Z2166,Z3195⟩,⟨(R (R Z560 u79 79) u107 107),Z1452,Z2369,Z3579⟩,⟨(R u15 Z778 15),Z1765,Z2656,Z3837⟩,⟨(R u87 Z1052 87),Z1985,(R (R Z2933 u59 59) u61 61),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4114 u43 43) u107 107),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1119 82),Z2031,Z2971⟩,⟨Z357,(R (R Z1367 u31 31) u59 59),Z2276,Z3321⟩,⟨Z628,Z1507,(R Z2456 u64 64),Z3641⟩,⟨Z818,(R u98 Z1839 98),(R (R Z2722 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨Z175,Z4137,Z175,Z175⟩,(R u88 (R u87 Z1218 87) 88),Z2070,(R Z3016 u114 114)⟩,⟨(R u65 Z437 65),Z1402,Z2320,Z3422⟩,⟨Z679,Z1535,(R Z2485 u128 128),Z3756⟩,⟨Z917,Z1894,Z2762,Z3917⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4165,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1268,(R u34 Z2132 34),Z3100⟩,⟨Z498,Z1432,Z2345,Z3505⟩,⟨Z721,(R (R (R Z1630 u24 24) u31 31) u64 64),Z2636,Z3813⟩,⟨(R u82 Z999 82),(R u98 Z1942 98),Z2859,Z3952⟩⟩,⟨⟨Z300,(R u82 Z1322 82),Z2239,(R (R Z3200 u61 61) u64 64)⟩,⟨Z592,(R (R Z1471 u31 31) u61 61),Z2375,Z3594⟩,⟨(R u15 Z782 15),Z1779,Z2679,Z3858⟩,⟨(R u87 Z1063 87),(R Z2007 u119 119),Z2941,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4120 u43 43) u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u88 (R u87 Z1158 87) 88),Z2045,(R Z2991 u50 50)⟩,⟨(R u88 Z391 88),Z1375,(R Z2299 u61 61),Z3333⟩,⟨(R u15 Z633 15),Z1513,Z2462,Z3670⟩,⟨Z822,Z1852,Z2733,Z3896⟩⟩,⟨⟨⟨Z187,Z4153,Z187,Z187⟩,(R u88 Z1227 88),Z2096,(R u127 Z3051 127)⟩,⟨(R u65 Z446 65),Z1412,(R Z2327 u125 125),Z3458⟩,⟨Z701,Z1540,Z2499,Z3761⟩,⟨(R u87 Z948 87),(R Z1903 u97 97),(R Z2779 u50 50),(R (R Z3929 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z237 65),Z1277,(R u98 Z2148 98),Z3117⟩,⟨Z512,Z1438,Z2359,Z3525⟩,⟨(R u15 Z731 15),(R u88 Z1649 88),(R Z2643 u119 119),Z3827⟩,⟨(R u88 (R u82 Z1009 82) 88),(R u98 Z1950 98),(R (R (R Z2884 u24 24) u55 55) u64 64),Z3959⟩⟩,⟨⟨(R u15 Z309 15),(R u82 Z1329 82),Z2243,Z3222⟩,⟨Z600,Z1481,(R u63 Z2385 63),Z3613⟩,⟨(R u15 Z786 15),Z1799,Z2683,Z3862⟩,⟨(R Z1074 u81 81),Z2011,Z2952,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4124,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u88 (R u87 Z1210 87) 88),Z2054,Z2997⟩,⟨(R u88 Z398 88),(R Z1390 u95 95),Z2304,Z3341⟩,⟨Z652,Z1525,Z2468,Z3703⟩,⟨(R Z827 u79 79),Z1867,(R (R Z2748 u119 119) u125 125),(R (R Z3907 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4157,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1248,(R (R Z2112 u97 97) u107 107),(R Z3068 u107 107)⟩,⟨(R u65 Z452 65),Z1423,Z2331,Z3464⟩,⟨Z706,Z1546,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3784⟩,⟨(R u87 Z960 87),(R u34 Z1917 34),Z2787,Z3937⟩⟩,⟨⟨Z262,(R Z1285 u81 81),(R u98 Z2157 98),Z3121⟩,⟨(R u15 Z529 15),Z1442,Z2364,Z3572⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 Z1736 98),Z2652,Z3831⟩,⟨Z1043,(R Z1979 u55 55),(R u88 Z2901 88),Z4053⟩⟩,⟨⟨(R u87 Z329 87),Z1337,Z2265,(R (R Z3226 u125 125) u128 128)⟩,⟨Z613,(R (R Z1496 u95 95) u125 125),(R u63 (R u15 Z2398 15) 63),Z3617⟩,⟨Z792,(R u34 Z1811 34),Z2693,Z3874⟩,⟨(R u18 Z1094 18),Z2020,(R Z2960 u125 125),(R (R Z4103 u43 43) u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
