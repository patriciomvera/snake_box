import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (lf 2113546) (lf 139101174472885) (lf 15705358563) (lf 3309923)) (node (lf 50031738724379) (lf 129206509478091) (lf 139104127393965) (lf 102266258800686)) (node (lf 1384585) (lf 7718215763) (lf 66528306077753) (lf 1384585)) (node (lf 132503030849709) (lf 1810525) (lf 3178789) (lf 132503030849709))) (node (node (lf 1812062219) (lf 12953551024) (lf 66527500754985) (lf 3506545)) (node (lf 981886983818403978) (lf 7315529805) (lf 70926084186217) (lf 128655746220096)) (node (lf 102815948431499) (lf 14564368595) (lf 14020102025498824769596) (lf 102815948431499)) (node (lf 1990803) (lf 139103322218715) (lf 3359035) (lf 1990803))) (node (node (lf 1207006484530044938) (lf 127007486189767) (lf 1925227) (lf 3416479)) (node (lf 2214813711) (lf 1504246261309063238) (lf 1990771) (lf 131956025983066)) (node (lf 7315267629) (lf 6510288981) (lf 8658067569) (lf 7315267629)) (node (lf 33539064422427) (lf 9298167940976811278492) (lf 3162439) (lf 33539064422427))) (node (node (lf 151738242203669) (lf 14027399305) (lf 62129722712109) (lf 1917034)) (node (lf 1482921) (lf 62128917192783) (lf 13724918087124272185396) (lf 133056611369066)) (node (lf 1360113478899417102) (lf 1558296054712647754) (lf 3514795) (lf 1360113478899417102)) (node (lf 68723570860061) (lf 123710025179345) (lf 3473751) (lf 68723570860061)))) (node (node (node (lf 9799024774) (lf 139100905971869) (lf 1612345848116297798) (lf 3457383)) (node (lf 50031738707979) (lf 120410416439435) (lf 16175194347) (lf 119859250413626)) (node (lf 1400875) (lf 133605361344659) (lf 13872528070710125068344) (lf 1400875)) (node (lf 132504104607917) (lf 53332555816989) (lf 3326245) (lf 132504104607917))) (node (node (lf 5033385995) (lf 696393) (lf 13282196226605859799080) (lf 3473779)) (node (lf 85837127663781805736280076) (lf 14832738507) (lf 13577380161132188991568) (lf 138551351017536)) (node (lf 129204361715851) (lf 14832836821) (lf 139104664395965) (lf 129204361715851)) (node (lf 4094107701) (lf 139103053766861) (lf 3522875) (lf 4094107701))) (node (node (lf 5301723147) (lf 126457260597382) (lf 1630362445917274154) (lf 3441023)) (node (lf 1318945) (lf 131405666967755) (lf 203417369460818) (lf 126458870415456)) (node (lf 11611234445) (lf 8120901705) (lf 8658034785) (lf 11611234445)) (node (lf 172627285327898) (lf 15101321423) (lf 3342667) (lf 172627285327898))) (node (node (lf 14295474325) (lf 1663051) (lf 13429734148749316948012) (lf 2064508)) (node (lf 15503581353) (lf 12396716473473078755400) (lf 136905641320661) (lf 136355548954736)) (node (lf 97318524510351) (lf 122610379350227) (lf 3244303) (lf 97318524510351)) (node (lf 68723839311917) (lf 123709622460577) (lf 3440987) (lf 68723839311917)))) (node (node (node (lf 13355835527) (lf 9298023808193998979228) (lf 131407277777123) (lf 3457387)) (node (lf 102814874558603) (lf 1053955576194228362) (lf 16040943847) (lf 131953878499386)) (node (lf 58827026554891) (lf 5973385299) (lf 16712106216) (lf 58827026554891)) (node (lf 1080969475564880044) (lf 68725987057749) (lf 3359023) (lf 1080969475564880044))) (node (node (lf 13624254603) (lf 1745101) (lf 136904835915977) (lf 3252619)) (node (lf 121506840682645) (lf 15906513101) (lf 132507057856721) (lf 128656685744206)) (node (lf 1053937981860438154) (lf 14832803989) (lf 139104597278908) (lf 1053937981860438154)) (node (lf 1548469) (lf 123709890928797) (lf 3440961) (lf 1548469))) (node (node (lf 95667109314694) (lf 7047028807) (lf 129207851638955) (lf 1277980)) (node (lf 53330676293661) (lf 8191291231262545068174) (lf 134156727894226) (lf 136354475212896)) (node (lf 15906250925) (lf 15101272277) (lf 8657838145) (lf 15906250925)) (node (lf 12550758555) (lf 53332555800657) (lf 3490127) (lf 12550758555))) (node (node (lf 14496825492) (lf 58829979639883) (lf 132507057873101) (lf 119857237147676)) (node (lf 1892527) (lf 132505178595529) (lf 139104933028053) (lf 138555109113976)) (node (lf 1450033) (lf 121510733373595) (lf 3391773) (lf 1450033)) (node (lf 106115557187741) (lf 1013431976446263456) (lf 3244381) (lf 106115557187741)))) (node (node (node (lf 13490266249) (lf 11806492703664571351088) (lf 1908841) (lf 3342701)) (node (lf 120409073868939) (lf 6241755211) (lf 16040911023) (lf 113262583201856)) (node (lf 10994736881380184383498) (lf 7852466261) (lf 2072701) (lf 10994736881380184383498)) (node (lf 1482899) (lf 68725987057693) (lf 3522863) (lf 1482899))) (node (node (lf 11476885643) (lf 56630151028807) (lf 136904835670185) (lf 3187075)) (node (lf 8117414157133615939724) (lf 15906480269) (lf 1085498367919587504) (lf 138552290541646)) (node (lf 4094009387) (lf 729159) (lf 3129472) (lf 4094009387)) (node (lf 66524816023605) (lf 139103053717661) (lf 3178821) (lf 66524816023605))) (node (node (lf 1220755) (lf 14564270279) (lf 1062978719843958954) (lf 1687630)) (node (lf 15101075617) (lf 8781650092016033906830) (lf 66528306159669) (lf 133056342933606)) (node (lf 8707709976289488486540) (lf 16711950553) (lf 3293443) (lf 8707709976289488486540)) (node (lf 35738222026797) (lf 12987084341976047943712) (lf 3162451) (lf 35738222026797))) (node (node (lf 1269787) (lf 12175256455500821782538) (lf 130307900154029) (lf 131951865233436)) (node (lf 3825606697) (lf 1008921229322191048) (lf 1117027414004367540) (lf 3825606697)) (node (lf 62126769446957) (lf 999920078253867162) (lf 3440927) (lf 62126769446957)) (node (lf 103916399599773) (lf 194620672491619) (lf 3440993) (lf 103916399599773))))) (node (node (node (node (lf 1138823) (lf 106115557073053) (lf 16242229475) (lf 3342691)) (node (lf 3959644171) (lf 129207314784459) (lf 1080994218401956012) (lf 136351119769646)) (node (lf 1908905) (lf 7718264915) (lf 66528305946681) (lf 1908905)) (node (lf 106114751783081) (lf 53332555817045) (lf 3195173) (lf 106114751783081))) (node (node (lf 2885804043) (lf 12953551008) (lf 66528037642313) (lf 3539313)) (node (lf 981886983751221386) (lf 5436448781) (lf 62129722695729) (lf 131954281152576)) (node (lf 129205167038635) (lf 14832804051) (lf 14020102025498287898684) (lf 129205167038635)) (node (lf 16308986003) (lf 123709890977949) (lf 3391803) (lf 16308986003))) (node (node (lf 112161729912970) (lf 113812943986823) (lf 58830516477995) (lf 3359103)) (node (lf 270351) (lf 1504246261309063182) (lf 1666395641519816786) (lf 133055537627226)) (node (lf 7315365933) (lf 8120901717) (lf 8658067553) (lf 7315365933)) (node (lf 172627352576042) (lf 9298154428528259072156) (lf 3342663) (lf 172627352576042))) (node (node (lf 10537312403) (lf 15638143177) (lf 68726792478765) (lf 1966192)) (node (lf 1482925) (lf 62128917192781) (lf 13724936101522781667380) (lf 136355146301546)) (node (lf 166029477404686) (lf 1558296054712647706) (lf 3547567) (lf 166029477404686)) (node (lf 35738221977629) (lf 123710025113761) (lf 3490135) (lf 35738221977629)))) (node (node (node (lf 9597689991) (lf 139100905906333) (lf 196819561537634) (lf 3309929)) (node (lf 10404369013426366930954) (lf 129206509461643) (lf 16175194343) (lf 123157785346106)) (node (lf 58827026571307) (lf 119860996235410) (lf 13872528070709319761976) (lf 58827026571307)) (node (lf 132504104607913) (lf 68725718605909) (lf 3162411) (lf 132504104607913))) (node (node (lf 5033517067) (lf 178126521466952) (lf 136905372803303) (lf 3539315)) (node (lf 88521223397525) (lf 15906480331) (lf 13577380161132188991536) (lf 119860592590926)) (node (lf 129205167022219) (lf 16443449557) (lf 139104127525053) (lf 129205167022219)) (node (lf 3825639445) (lf 121510733389981) (lf 3350935) (lf 3825639445))) (node (node (lf 5301985295) (lf 1646665) (lf 1630361895557480490) (lf 3473791)) (node (lf 4362346525) (lf 122609573945487) (lf 134706483716307) (lf 128657893703776)) (node (lf 15906218155) (lf 66526963769429) (lf 8658034753) (lf 15906218155)) (node (lf 12685107371) (lf 14967070927) (lf 3359055) (lf 12685107371))) (node (node (lf 954862087519248530) (lf 50033081294923) (lf 13429788191944845393964) (lf 102265050841116)) (node (lf 1384583) (lf 123709085573325) (lf 136905641320629) (lf 138554572243056)) (node (lf 11879702671) (lf 122610379350219) (lf 3227925) (lf 11879702671)) (node (lf 68723839311901) (lf 1013431976714764496) (lf 3473755) (lf 68723839311901)))) (node (node (node (lf 1630343) (lf 1581121) (lf 15638257891) (lf 3178861)) (node (lf 120407060603019) (lf 1053962173263995018) (lf 16040943823) (lf 133053390143546)) (node (lf 58827831861259) (lf 6241820755) (lf 16712106200) (lf 58827831861259)) (node (lf 1080969475564880040) (lf 53332555767837) (lf 3408175) (lf 1080969475564880040))) (node (node (lf 10403045515) (lf 14228750536) (lf 136904835915945) (lf 3375481)) (node (lf 6936696433977169445004) (lf 14027432077) (lf 132507057856689) (lf 131955220676686)) (node (lf 1053944578930204810) (lf 16443416725) (lf 139104060407996) (lf 1053944578930204810)) (node (lf 1482901) (lf 139103322218701) (lf 3473729) (lf 1482901))) (node (node (lf 113259295359110) (lf 5973352521) (lf 1071986469458690250) (lf 1425454)) (node (lf 12953329821) (lf 8781587041621250719886) (lf 2007157) (lf 138553498501216)) (node (lf 12684992653) (lf 16711885013) (lf 3162371) (lf 12684992653)) (node (lf 103366643761306) (lf 12987084341976316444752) (lf 3539279) (lf 103366643761306))) (node (node (lf 14496727176) (lf 50033081278475) (lf 132507057873069) (lf 123155772080156)) (node (lf 1892487) (lf 132506252353743) (lf 139104933028021) (lf 1892487)) (node (lf 35737416622125) (lf 122610245001371) (lf 3490077) (lf 35737416622125)) (node (lf 139101174472891) (lf 1013430876934635680) (lf 3318163) (lf 139101174472891)))) (node (node (node (lf 109962438189190) (lf 11806492703664571351072) (lf 66528037642343) (lf 3375473)) (node (lf 837755303000948874) (lf 7315497035) (lf 16040714415) (lf 119859653066816)) (node (lf 102816082665643) (lf 5973385237) (lf 68727329235005) (lf 102816082665643)) (node (lf 1990837) (lf 105181121517887267174711324) (lf 3211569) (lf 1990837))) (node (node (lf 13624369291) (lf 6912811079) (lf 1080992019110232232) (lf 3219847)) (node (lf 8117414155484147122316) (lf 8707854109071898132620) (lf 1085498367919390896) (lf 123159932829786)) (node (lf 7315234859) (lf 680007) (lf 1958111) (lf 7315234859)) (node (lf 66524816023593) (lf 139103053652125) (lf 3227973) (lf 66524816023593))) (node (node (lf 1269907) (lf 15638012103) (lf 1071985919098699946) (lf 1785946)) (node (lf 123158188531868) (lf 1712209) (lf 68727329415253) (lf 136354877866086)) (node (lf 1433647) (lf 16711885001) (lf 3326211) (lf 1433647)) (node (lf 35738222026781) (lf 123710025212121) (lf 3293523) (lf 35738222026781))) (node (node (lf 1946378251) (lf 12175328513094859710474) (lf 139104396091597) (lf 133051376877596)) (node (lf 7046832169) (lf 1080978823360118984) (lf 1135041812513849524) (lf 7046832169)) (node (lf 62126769446953) (lf 999920078253801626) (lf 3473695) (lf 62126769446953)) (node (lf 139100906021037) (lf 194621209362531) (lf 3490145) (lf 139100906021037))))) (node (node (node (node (lf 1204359) (lf 139101174472877) (lf 16242262243) (lf 3408231)) (node (lf 6107127819) (lf 120410282221707) (lf 1135037413930401964) (lf 105565599039546)) (node (lf 11879653513) (lf 1522279352254496851) (lf 13872528070710125199448) (lf 11879653513)) (node (lf 132503030849705) (lf 53332555817037) (lf 3227941) (lf 132503030849705))) (node (node (lf 5033287691) (lf 106115489988768) (lf 66528037642281) (lf 3391859)) (node (lf 1286173) (lf 7315628109) (lf 62129722499121) (lf 133053792796736)) (node (lf 102816082649227) (lf 16443416787) (lf 139104664527069) (lf 102816082649227)) (node (lf 133053390684306) (lf 139103053766869) (lf 3440955) (lf 133053390684306))) (node (node (lf 1171471) (lf 127007486173319) (lf 1630362445917470794) (lf 3383707)) (node (lf 221199) (lf 1504246261309030414) (lf 203417436708962) (lf 136354072559706)) (node (lf 11879686315) (lf 6510288969) (lf 8658067521) (lf 11879686315)) (node (lf 172627352576026) (lf 9298167940976408625308) (lf 3162443) (lf 172627352576026))) (node (node (lf 12147925139) (lf 14564270217) (lf 68727060930637) (lf 1982578)) (node (lf 12081004712) (lf 62128917192777) (lf 13724936103172250435636) (lf 138554169589866)) (node (lf 166029410254862) (lf 1558296054712582170) (lf 3383707) (lf 166029410254862)) (node (lf 68723839311925) (lf 123709890961617) (lf 3359067) (lf 68723839311925)))) (node (node (node (lf 1122439) (lf 7084401006900703232156) (lf 196819561537606) (lf 3342697)) (node (lf 102814874558611) (lf 129207314768011) (lf 16175194319) (lf 126456320278586)) (node (lf 58827831877675) (lf 133055135768722) (lf 136905641238745) (lf 58827831877675)) (node (lf 864788446912544936) (lf 68725718605901) (lf 3244331) (lf 864788446912544936))) (node (node (lf 10403029131) (lf 1679561) (lf 132506789404873) (lf 3309941)) (node (lf 88521223397517) (lf 13758980237) (lf 13577380161132188794928) (lf 123159127523406)) (node (lf 837765199746654346) (lf 14564368533) (lf 139104597410012) (lf 837765199746654346)) (node (lf 7852204085) (lf 139103053766813) (lf 3375425) (lf 7852204085))) (node (node (lf 1216014783430647818) (lf 5436416071) (lf 130307900334283) (lf 3506559)) (node (lf 6509830173) (lf 122609439694991) (lf 16443662563) (lf 131956428636256)) (node (lf 12685025453) (lf 66526963769417) (lf 8657969249) (lf 12685025453)) (node (lf 12685107355) (lf 123160269373646) (lf 3440975) (lf 12685107355))) (node (node (lf 14563942549) (lf 58829174317131) (lf 13429788193594314162220) (lf 105563585773596)) (node (lf 1892521) (lf 132505178595533) (lf 139104664576213) (lf 136355683172466)) (node (lf 16040468655) (lf 122610379350171) (lf 3244315) (lf 16040468655)) (node (lf 106115557187765) (lf 1013431976714764448) (lf 3490139) (lf 106115557187765)))) (node (node (node (lf 11342520455) (lf 35738222010417) (lf 16040927463) (lf 3244397)) (node (lf 120409073885339) (lf 1053962173398212746) (lf 16040943791) (lf 136351925076026)) (node (lf 10994520702001000833034) (lf 7852433491) (lf 16712007896) (lf 10994520702001000833034)) (node (lf 1080969475564863656) (lf 68725987057741) (lf 3457327) (lf 1080969475564863656))) (node (node (lf 11476787339) (lf 1630279) (lf 136905372803273) (lf 3424633)) (node (lf 8117288054694580748428) (lf 15906611405) (lf 132506789224625) (lf 133054732320846)) (node (lf 1053944579064422538) (lf 5973368903) (lf 1139544861982818492) (lf 1053944579064422538)) (node (lf 2007221) (lf 123709890863261) (lf 3506497) (lf 2007221))) (node (node (lf 113261375774858) (lf 7047094345) (lf 1071986469458690218) (lf 1523770)) (node (lf 15100813469) (lf 8781650092566125297806) (lf 68727597867123) (lf 128658296356966)) (node (lf 15906349229) (lf 136904298930377) (lf 3187075) (lf 15906349229)) (node (lf 1548349) (lf 12987084341976316444704) (lf 3178833) (lf 1548349))) (node (node (lf 14496825480) (lf 58829174300683) (lf 139104127639757) (lf 126454307012636)) (node (lf 126455515512966) (lf 132506252353741) (lf 136905641074869) (lf 126455515512966)) (node (lf 35737416622121) (lf 120410684874907) (lf 3359007) (lf 35737416622121)) (node (lf 103916399665309) (lf 1859683) (lf 3375457) (lf 103916399665309)))) (node (node (node (lf 1138699) (lf 11806492703664571285536) (lf 62129454243913) (lf 3457393)) (node (lf 981870491076804746) (lf 5167996941) (lf 8855513644349823500462) (lf 123158187999296)) (node (lf 96218878664843) (lf 7852499029) (lf 14020102025498824900700) (lf 96218878664843)) (node (lf 1532051) (lf 123709890978005) (lf 3178809) (lf 1532051))) (node (node (lf 13624500363) (lf 6912860231) (lf 1117020816129196200) (lf 3375485)) (node (lf 8117414157133615890572) (lf 1695823) (lf 1085498367650955440) (lf 126458467762266)) (node (lf 4094042157) (lf 188022394601542) (lf 1949918) (lf 4094042157)) (node (lf 1405189058262892584) (lf 8265136760400524181660) (lf 3293509) (lf 1405189058262892584))) (node (node (lf 14161240211) (lf 14564335817) (lf 1941613) (lf 1835104)) (node (lf 160532187676712) (lf 53331750412365) (lf 68727329415221) (lf 138553901154406)) (node (lf 26941189349391) (lf 1794139) (lf 3350935) (lf 26941189349391)) (node (lf 68723839311931) (lf 123710025212113) (lf 3408215) (lf 68723839311931))) (node (node (lf 3959660571) (lf 12175328519691929477130) (lf 139104396091565) (lf 136349911810076)) (node (lf 7046897705) (lf 1728595) (lf 1135043461982617780) (lf 7046897705)) (node (lf 11216124826914795126824) (lf 990912328639266970) (lf 3490079) (lf 11216124826914795126824)) (node (lf 139100906021021) (lf 194621209395299) (lf 3514795) (lf 139100906021021))))) (node (node (node (node (lf 1204363) (lf 139101174472861) (lf 1892455) (lf 3424615)) (node (lf 6107389979) (lf 129207314800843) (lf 1135039063399170220) (lf 113262180548666)) (node (lf 15637815465) (lf 133605361361107) (lf 13872528070710125199416) (lf 15637815465)) (node (lf 132504104607919) (lf 68725987057755) (lf 3309861) (lf 132504104607919))) (node (node (lf 2885902347) (lf 12953452704) (lf 13282196222757367775272) (lf 3424627)) (node (lf 85837127663781805736280084) (lf 14027432139) (lf 62129454063665) (lf 136352327729216)) (node (lf 129205167055019) (lf 14295916693) (lf 139104664527037) (lf 129205167055019)) (node (lf 1482805) (lf 121510733455517) (lf 3506491) (lf 1482805))) (node (node (lf 3154239499) (lf 113263121064070) (lf 1630362445917470762) (lf 3408255)) (node (lf 157232310468622) (lf 1504245711217672206) (lf 203417436708946) (lf 138553095848026)) (node (lf 12684992683) (lf 8120967257) (lf 8658034801) (lf 12684992683)) (node (lf 1414163272302936090) (lf 15101321435) (lf 3244363) (lf 1414163272302936090))) (node (node (lf 12147990677) (lf 15638012041) (lf 68727060930605) (lf 2031736)) (node (lf 1433769) (lf 12396716465226540220488) (lf 139104933028083) (lf 133057014022256)) (node (lf 11879702699) (lf 1558295504352788506) (lf 3244301) (lf 11879702699)) (node (lf 35738221912093) (lf 123709890961569) (lf 3391835) (lf 35738221912093)))) (node (node (node (lf 1171591) (lf 9298010295745849426076) (lf 196819494387782) (lf 3391851)) (node (lf 120407060603027) (lf 981897982156300426) (lf 16175194287) (lf 128655343566906)) (node (lf 58827831894059) (lf 1744981) (lf 136905574121688) (lf 58827831894059)) (node (lf 1080961229026328744) (lf 68725718605853) (lf 3309867) (lf 1080961229026328744))) (node (node (lf 11476770955) (lf 1745097) (lf 132506789404841) (lf 3342709)) (node (lf 103914386186389) (lf 14832771277) (lf 13577380161131920359472) (lf 126457662455886)) (node (lf 1053944579064430763) (lf 16443482325) (lf 139104597409980) (lf 1053944579064430763)) (node (lf 7852236853) (lf 139103322218709) (lf 3408193) (lf 7852236853))) (node (node (lf 113811198697611) (lf 5973286983) (lf 130307900137643) (lf 3539327)) (node (lf 6510092321) (lf 8781650092566125297862) (lf 16443662547) (lf 133055940280416)) (node (lf 11879686285) (lf 136904298930389) (lf 8657969217) (lf 11879686285)) (node (lf 103916399583387) (lf 1843297) (lf 3457359) (lf 103916399583387))) (node (node (lf 10738630792) (lf 58829979623499) (lf 139104396091627) (lf 113260167282716)) (node (lf 1433735) (lf 123709085573321) (lf 139104664576181) (lf 138554706460786)) (node (lf 1071953480082866318) (lf 121510733439131) (lf 3375389) (lf 1071953480082866318)) (node (lf 106115557187757) (lf 1013431976714698912) (lf 3178845) (lf 106115557187757)))) (node (node (node (lf 13490004103) (lf 35737953509409) (lf 1071984270166999238) (lf 3309933)) (node (lf 120409073868947) (lf 5436448843) (lf 16040911055) (lf 138550948364346)) (node (lf 10994736874783114616842) (lf 6241853525) (lf 136905574121688) (lf 10994736874783114616842)) (node (lf 1532085) (lf 53332555702301) (lf 3506479) (lf 1532085))) (node (node (lf 13624270987) (lf 5302198343) (lf 136905372803241) (lf 3449251)) (node (lf 8117414157133615939732) (lf 14832738445) (lf 1085498367919587536) (lf 136353267253326)) (node (lf 3288703019) (lf 729171) (lf 1139544861982818492) (lf 3288703019)) (node (lf 16443220149) (lf 139103322218653) (lf 3522881) (lf 16443220149))) (node (node (lf 113261375774854) (lf 14027399367) (lf 1071986469458493610) (lf 1572928)) (node (lf 123708011454621) (lf 8781650092566125265038) (lf 66528306159701) (lf 131956831289446)) (node (lf 15906218125) (lf 15101272265) (lf 3227907) (lf 15906218125)) (node (lf 35738222026805) (lf 12987084341976316379168) (lf 3342673) (lf 35738222026805))) (node (node (lf 118757994430600) (lf 58829979607051) (lf 139104127639725) (lf 128653330300956)) (node (lf 1384489) (lf 132506252353737) (lf 1135043461982863540) (lf 1384489)) (node (lf 62126769446959) (lf 999920078253867210) (lf 3408159) (lf 62126769446959)) (node (lf 139100906021045) (lf 63229100089443) (lf 3408225) (lf 139100906021045)))) (node (node (node (lf 1006739467) (lf 11806492703664302850080) (lf 66527500755017) (lf 3482023)) (node (lf 981886983818403986) (lf 6241787981) (lf 1974385) (lf 126456722931776)) (node (lf 129204361732267) (lf 7852433429) (lf 14020102025498824900668) (lf 129204361732267)) (node (lf 1990843) (lf 123709890977997) (lf 3211577) (lf 1990843))) (node (node (lf 7453250302387237781643) (lf 1468229558850879559) (lf 1117024664621220008) (lf 3391869)) (node (lf 270363) (lf 44535523139599) (lf 1085497268139327664) (lf 128657491050586)) (node (lf 3288702989) (lf 1777753) (lf 8658067577) (lf 3288702989)) (node (lf 1531963) (lf 9298167940976811344028) (lf 3342661) (lf 1531963))) (node (node (lf 1728659) (lf 15638077641) (lf 68727060930667) (lf 1884262)) (node (lf 1417385) (lf 53331750412361) (lf 68727597867061) (lf 131957099724906)) (node (lf 166029477404714) (lf 51133398212635) (lf 3482023) (lf 166029477404714)) (node (lf 68723570860077) (lf 123710025212065) (lf 3424599) (lf 68723570860077))) (node (node (lf 6107144219) (lf 120410416455883) (lf 132507057627309) (lf 138548935098396)) (node (lf 1450153) (lf 6107603027) (lf 2039929) (lf 1450153)) (node (lf 106114751783085) (lf 999919527894007962) (lf 3522847) (lf 106114751783085)) (node (lf 106115557138589) (lf 133606435250403) (lf 3539297) (lf 106115557138589))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bce32981770cad 0x8ca37ac2e10581 0x95c16a46f784ba 0x19142ba46f985b2) (w 0x1bf632285ac8df7 0x16da37fc12b0011 0x18dc31a45b78ac6 0x1c0e043868a8e03)) (q (w 0x17e2382c6450b21 0xf622fcc6350c6e 0x106c2824635819e 0x1c2637d85f48e0f) (w 0x1c2e2b286430a71 0x1914321470d8c66 0x1c4629c870f8bea 0x19142d0471387b2))) (q (q (w 0x18262af86088b43 0x1c343834715881e 0x1c6637e85908e2f 0x1bda38dc28706ed) (w 0x191430d471d854e 0x8b4149471f8c86 0x15fe2b1857e8e43 0x11ac2c286310c29)) (q (w 0x1e408481d288d7 0x1644063872382c2 0x186a2b2c5650aea 0x5dc10f45758e0a) (w 0x1c3638685088b23 0x1584392c64d0a71 0x187c2bd47278afa 0x76c33c47298b2a)))) (q (q (q (w 0x1cb604380c68e57 0x3b436b472f819e 0x1cce08781608e63 0x1c4a39ac0cf0cb9) (w 0x68c0044737868e 0x1ce60ee82188347 0x11cc0b7803708ad 0x31a39dc11f0302)) (q (w 0x52c29747298e52 0xe84354473d828e 0x12da39fc69b0d3a 0x18c42b5474188de) (w 0xc8438e45678ace 0xdec1bc83ed07de 0x11bc229456b878e 0x1d1621a850e8e87))) (q (q (w 0x16d43a3c5fd0bf5 0x173e30f85ce8e93 0x62c113474b8c96 0x1d3e17b83f08e9b) (w 0x165c2e8c5fd0ba1 0x1d4e10080e48ea3 0x16be31f86410b5d 0x17962fa86450bc9)) (q (w 0x168a3aac5610b4d 0x1d662bb87578c82 0x1a2a3aac7550bd9 0x1b4a3adc6850aa2) (w 0x154434d475d8a8a 0x534107475f8d76 0x16fa3b0c223044e 0x1d8e2c4822b0aba))))) (q (q (q (q (w 0xebc3b2c2ef0465 0x1d9e1f683f10766 0x8ca324c6490a71 0x8923b4c3b3075e) (w 0x1dae102853302a2 0x1db61d4827f06f5 0x27a3b7c55f0b29 0x8ca04fc0a1000e)) (q (w 0x18dc2ef40a185d6 0x165430f864a8bbf 0x16622cac1630a72 0x177c2e645998ac6) (w 0x1dc60bf82248b9b 0x18fa3b9c3a90465 0x15842be47758c82 0x167c31d85828ac3))) (q (q (w 0x5fc072459f81ba 0x1de62dc822a8eef 0x16223bdc2050449 0x16fc2aec0dd0aba) (w 0x144a0d5c22b0356 0x60c3bb458989ce 0x1df638285f48eef 0x8823a4c7490439)) (q (w 0x11ac06e4187830e 0x1dfe144800888d7 0x172a3c0c3c90a79 0x172e16285f50c8a) (w 0xfaa322c6410bcd 0x10d43b4823305ea 0x1e0e289851509e2 0x1e1636e842b0dd5)))) (q (q (q (w 0x1a9a3c3c4e70a1d 0x1b423c4c5470a9e 0x1b423c5c5430a7e 0x1a9a3c6c5470a9a) (w 0x1b423c7c69d0a92 0x1e3e3c785510a96 0x1dee07287770ef5 0x14540db810701c9)) (q (w 0x8923c8c14d0a26 0x1e5610287938312 0x88c11383590f21 0xc0c35e479181b2) (w 0x19fa3ccc6d90f2f 0x190a3cdc1dd03b6 0x190e29c821d0dfa 0x1bf634d83030d49))) (q (q (w 0x6f23cec41b0819 0xfdc365459f8b3e 0x6ce0d9806a8f3f 0x1e86339807f0d75) (w 0x12ec25c825f0879 0x1a3403e86748f47 0x19362fe864c8f4b 0x1524374457d8afa)) (q (w 0x12f23c6c78d0d9a 0x18723d3c25d04c6 0xe3c35d455f8abe 0x115a30ec6730da6) (w 0xb5a3d4c14702aa 0x43c0e34245848a 0x18dc31347ab83c2 0x169626285a50c4f)))))) (q (q (q (q (q (w 0x12123d6c2a70525 0x1ebe25e84b90562 0x8b4158843d0979 0xa423d8c7a3090a) (w 0x1ece1bc837f0552 0x3923dac6330a15 0x16b410d47b7828a 0x1eee31c85528f73)) (q (w 0x1ef606e80010b02 0x1892085c10b0222 0x43c0b241118c82 0x189432086048f7f) (w 0x58438c821c8c0b 0x15542a980008c4b 0x155612b82488aa7 0xb5238cc4d5098d))) (q (q (w 0x164a2aac2d90aaa 0x3922c9c5a30c82 0x43c34145a383ea 0xbc411946838d2a) (w 0x158e2b185a88f83 0x116a2d4c4d50a41 0xb623e1c0390076 0xdc22d47c5850e)) (q (w 0x11bc22a47c7806a 0x1f2e269852c8f93 0x14c23e6c32f0779 0x14b23e7c4d303aa) (w 0x3fc07a47d188de 0x1dce1d287728fa7 0xcac27c47d586ee 0x1f660da85308faf)))) (q (q (q (w 0x1f2e261845d0f95 0xe043edc4d30a61 0x1f7e30f86108fbb 0x1f8629981b70a59) (w 0x1f8e0a3814d02dd 0x13e23f2c0ff02dd 0x1f9e299852d036e 0x183a3f4c10f0891)) (q (w 0xc94186460f8c82 0x1fb617882d68fd7 0x70a3f7c45d0a65 0x15d40b047f18ac6) (w 0x1fce19785328aeb 0x17662dc86390bb1 0x1ae22e2c6390b89 0xbcc1f547f589aa))) (q (q (w 0x1fe60bb86628fef 0x148a3fdc6f30cc5 0x6dc07247fd88be 0x12b23ffc52d0a66) (w 0x18dc303480188be 0x18de2c981c88c0f 0x19b21cfc39f0465 0xca4119480383c2)) (q (w 0x3c00982d0900b 0x12ec083843c900f 0xd54119443d896e 0x116424884029013) (w 0x202e1ce839e88b3 0x6460c980df0321 0x14520c9c7cb0889 0x1f7c224480d8832))))) (q (q (q (q (w 0x20460aa8482901f 0x205629688138a62 0x16e2050c2ef0141 0x16e611580010f76) (w 0xfb23ddc2f70465 0x74a40bc3f1055e 0x1d8c06e481983de 0x89c0a682228ec7)) (q (w 0xfbc12e83ec9037 0x207e195852c903b 0x20863fd848d0cb1 0x208e2a185510d51) (w 0xf023a4c74907a9 0x18821dfc3bf0462 0xcbc26843c18bfa 0x209618383790c43))) (q (q (w 0x209e019800f0011 0x15da414c3a10a61 0x1354386482b8c82 0x20be38883d4905b) (w 0xd84418c6450c8d 0x150c1c388338a72 0x9ac13985b8906b 0x1d663ac81c6906f)) (q (w 0xde41bb803b0521 0x6d426784f89073 0x20f615a84849077 0x20fe20c84d30a09) (w 0x1112420c18b0971 0x10ac25e484388be 0x211e0698222908b 0x16e22f3c82b0bcd)))) (q (q (q (w 0xd44119482b85fe 0x106425e484986ae 0x20261a788089097 0xd923ddc2f50f75) (w 0x20f2426c27100fe 0x20f625e84b702a2 0xd84308861f0bd5 0x47407245eb8896)) (q (w 0x12e423f82328c23 0x126c3f2461f8f4e 0xec01982d4909f 0xd8c2f283d490a3) (w 0x14e42be80c68bcb 0x1722429c04b0afb 0x413d855b0b56 0xf061e085fa84f7))) (q (q (w 0x107620e82e50951 0xf622fdc2e10951 0x19342f1485585be 0x191c29c464d8a72) (w 0x21660a5812c90af 0x20ba42dc399105d 0x7c4423485d870e 0x18fc320864690bf)) (q (w 0x1474323c5390c7f 0x16fe2df822a90c3 0x143a431c207108d 0x17f42f144b18962) (w 0x14e431f85228bc7 0x219e2b1864e90cb 0xb3a434c5390392 0x147a008c2d50022))))))) (q (q (q (q (q (q (w 0x4231fc5390c7e 0x364111486b85e6 0xb3c008824890db 0x1c2638480c690df) (w 0xb4a438c2e10959 0x21a2439c53b0492 0x124c4374875810e 0x1c7e38f853890ef)) (q (w 0x145243cc41b0811 0x16ec115487b8866 0x105c00982468b77 0x21f6215850e848f) (w 0x14b243fc00f05ad 0x41c21d488189ce 0x284140886e9107 0x10ea442c2330926))) (q (q (w 0x9413e48878206 0x16f62de822a9113 0x13f626881b509f9 0x13822fcc5f90a09) (w 0x10dc072488b8c5a 0x223e17f8836911b 0x17b2115c5d90455 0x2641bf45d98bfa)) (q (w 0x219e43385388bdb 0xbea448c4190811 0xf414748938462 0x71244ac45508a6) (w 0xebc296486790ce 0x14e438783d6912f 0xd8a44cc3870e1f 0x12e2418c5391062)))) (q (q (q (w 0x8f4160489b8832 0x1bd611e86f4913b 0x12da3fbc3c90fed 0x1d2c29c489f8856) (w 0x16602c81b28e97 0x1fea0d9c3cb0ed9 0x151c383476d8426 0x18d62a886348e0f)) (q (w 0x21aa3fdc2131041 0xf2c38d48218792 0x1cee247873a8e37 0x1d223b3c3c90ecd) (w 0x156400047498aa2 0x156e2ad80008ab3 0x372000c5570001 0x160c06e45578b02))) (q (q (w 0x160e2c280dc8b03 0x14e206ec58701b9 0x192c29c45858c9e 0x15c632085708a73) (w 0x17022b9c5fd0ae5 0x18e42c545878c72 0x160631d85808b17 0x160a000c6310001)) (q (w 0x18c42dd45838c62 0x17062f985da8b77 0x16f22acc5f30ab1 0x16ac2ad45bd8be6) (w 0x16ae192883a8ab7 0x1ce22edc48d1041 0x150c42e45f38a8a 0x18c62a188988bfb))))) (q (q (q (q (w 0x18e61a483430b79 0x173c1b380c5058d 0x18ee42b85390c8a 0x2272320c4eb01c9) (w 0x854283464b84e2 0x18cc255851f0c9f 0x215c385855f0eea 0x3407a47398a72)) (q (w 0x20ee0a680e49043 0x1d8a42ec2b50975 0x16b2210c41f0842 0x1c7c256486b8e16) (w 0x6240c580e49133 0x228613f886e913b 0x10f22e6c5cd058d 0xc8c310443d88f6))) (q (q (w 0x228e23e80e48c43 0xa4a452c48b0a79 0x229e16b82cf006e 0x12dc25e81510909) (w 0x204e40988969153 0x21f244bc1e90ab9 0x8dc2dc48ab89d2 0x22be0798008915b)) (q (w 0x2132458c64510ad 0x17c18548b3871e 0x22d601a81308617 0x20f245bc86b043d) (w 0x7cc299483d8856 0x22ee22f88989173 0x86a455c34f1155 0x92416b486b90d6)))) (q (q (q (w 0xa4c45ec0370006 0x16f430548bf90de 0x18362ad860c8c17 0x185a460c46f1129) (w 0x50c461c4690b7a 0x11143ef85e0918b 0x9c411e83f7067a 0x4400445e18606)) (q (w 0xdd61ba8851118f 0x5f62c0859b02f9 0x1d8a2c0c1ff01c9 0x63a2cdc46708ca) (w 0x23261138223029a 0x8960c481ef0449 0x14f2465c71f0951 0x233e1e488cd8926))) (q (q (w 0x14b2468c4f11029 0x10ac12348d389e2 0x235e269851291ab 0x236603f838f06c5) (w 0x114a46dc1b70a65 0x4ec23648dd8552 0x9c441948df888a 0xee41dd82329067)) (q (w 0x1862470c5330773 0xca440f46198aba 0x11a2471c7e7103f 0x97c25c44698c2a) (w 0x6b427146158976 0xb02271c5050a16 0x156a472c29f0532 0x239e16282c1004a)))))) (q (q (q (q (q (w 0xa42182c3050679 0x3fc07248e98556 0x23b610480e491d7 0x16ee2dd85f10735) (w 0xa0e238828308a5 0x17c616288890581 0x11123a0c4890e81 0x154a444c2a50532)) (q (w 0x6d407248ef803a 0x23ce0f981d291e3 0x23d612e82630e81 0x23de095809103a5) (w 0x23e61bd805d0619 0x17ca47dc7bb07dd 0x190a2f9c17b0376 0x8f419e48fd83ba))) (q (q (w 0x240617e833c91ff 0x74a281c5030a41 0x22a2481c1ef0246 0x10b6116848b085a) (w 0xdea482c26906f5 0x1c02e89078522 0x392484c839061a 0x1f3c10d490b83f6)) (q (w 0x7dc48547cf8e1a 0xeac1d38232921b 0x243e26985108757 0x4dc2c1858d022d) (w 0x16362e28778822f 0x64a213c60b084d 0xde41bd82fd04d2 0x182e245883c8327)))) (q (q (q (w 0x20bc41ec33f0a25 0x244e248853c9223 0xf4a48ac4350465 0x91a48bc3910682) (w 0x8ca48cc41704b2 0x14f248dc35b06a6 0xabc37b491d8912 0x10d428a46f78652)) (q (w 0x248627d8512923f 0x86a47cc8f906ed 0x23c1bc492383ba 0x249e0ee821c924b) (w 0x14ca494c4f30a21 0x14c2495c47703f6 0x1722496c4f303ee 0x17c4024892f8ab6))) (q (q (w 0x130a2f8c23d058a 0x22498c6490c4e 0x65c0724933833a 0x11dc1058532926b) (w 0x24e621b8514926f 0x39249dc4f301c9 0x82c072493d8872 0x250647b8932927f)) (q (w 0x12f24a1c0ed1269 0xc0c47f494585b6 0x144a326c64d128f 0x1dcc440494989d6) (w 0x25360aa85309297 0x253e15a82ab06ed 0x211c4a8c2030b01 0x2556157823292a7))))) (q (q (q (q (w 0x14ba497c92f04f9 0x11ec440495788fa 0xc2c26849598466 0x256e0f782208617) (w 0x21ba4aec4710465 0x23e24afc2cf04b2 0x13c4289496184fe 0x2596278823292c7)) (q (w 0x259e19783250e35 0x2582468c8d10465 0x234c11949698462 0x31c03d855a91a7) (w 0xf061e084ac92d7 0xcf24b6c3ab06f5 0x11d43f3496f847e 0xd416a49718466))) (q (q (w 0x14d62d58534806b 0x1c6c1bd805d06e9 0x1d4a1bac2870926 0x5ec2ae4973840a) (w 0x1e4063497582f2 0x25e604c800892ef 0x8d4204497b812e 0x222e2de888a92fb)) (q (w 0xde24bfc2a91009 0xc64445498180b6 0x13a4268488b835e 0x148c445851c9307) (w 0x1f0617687c09117 0x8cc17884351151 0xa0443b4985891a 0x207c1194877845a)))) (q (q (q (w 0x210240fc46f11ea 0x10ac28a4987885e 0x42b4804c9313 0x26364b285129317) (w 0x24924c7c5bd0c59 0x17e41ec49258612 0x264626984c68bf3 0x264e118847b0fcd)) (q (w 0x20424cac2b10465 0x2046298852d0562 0x120a4cbc4330a21 0x129c10f49998462) (w 0x1c042d683d90a16 0x1c94324870b0e8e 0x142e12182d6894f 0x2d405b81530085))) (q (q (w 0x266e181833c816b 0x229a4b8c76912e1 0x966116825911ea 0x71a4cec4f30a25) (w 0x123412c499f8ac6 0x2686175880884b3 0x12da4d1c3a10fed 0x269623d852d0a1a)) (q (w 0x8824d3c1510a5d 0x7b407249a982e2 0x26b619584fa9357 0x38c0c749af8a22) (w 0xab402149b181c2 0x26ce0408362855b 0x4fc151831b0355 0x4fe05480a701f2)))))))) (q (q (q (q (q (q (q (w 0x5ba0d5c3ff08b5 0x10942cd431b8212 0x7e42d144238846 0x168e041855a884b) (w 0x26d60dc81e50435 0x79410d81ad0a41 0x5cc0ba8556936f 0x26ee04285589373)) (q (w 0x26f61da83b10465 0x26fe0b9817501b9 0x13424e0c09503a5 0x5ba4e1c32b0642) (w 0x13c16c49c58302 0x27260d88530938f 0xe7a13dc02504f5 0x1741bb439f8652))) (q (q (w 0x17344a3405d86f6 0xaac14745cd847a 0x138a4e5c45b08aa 0x7fc111498f931e) (w 0x27362a8872483ff 0x273e48c82630465 0x74a4e8c1ef1355 0x53425d49d380b6)) (q (w 0x275e03f80c693ab 0x6ce0d982410465 0x130a4ecc77306f1 0x16640b146058c0a) (w 0x37c0c087a293b7 0x277e2cc816093bb 0x15d6400810f0ae9 0x2552400c2a705f1)))) (q (q (q (w 0x25561bf837b0646 0x3923d6c7ad05ad 0x118c28f49e18296 0x4e609c87bc93c7) (w 0x9124f2c14b0971 0x55c0214245892e 0x164e2c981c282af 0x216622d885908a5)) (q (w 0xb6416a825712a9 0x3d407081a484af 0x279e15a83bc92ab 0x57a4f4c5310a5e) (w 0x6244ad49eb8b32 0x27be0aa848693db 0x19522c9c59302c9 0xc8c1bd49f18f36))) (q (q (w 0xc322f6c5ed061a 0x123429e49f38646 0x123412187ec93eb 0x22a412d82d68fdb) (w 0x212a454c48d05e2 0xec4050484b85b6 0x14ca1d8c3ed07e2 0x9043b449f78902)) (q (w 0x1e9e3d3895c93f3 0x13124aec25b0491 0x10d425b49fb87ee 0x116a4ffc48d13fb) (w 0x1962500c4550556 0x8f41624a038096 0x281e2fe869a940b 0x19ba504c7350cad))))) (q (q (q (q (w 0x19e2505c68700fa 0x1152506c69100fa 0xb0a507c48908e6 0x8f41634a1185c2) (w 0x31a509c6b30dae 0x15342fd4a158afe 0x11544f781d28bf7 0x1fc42c249ef9402)) (q (w 0x1a6250cc1dd142f 0x15642c74a1b8096 0x209c0b74a1d822a 0x287e0e989d3104f) (w 0xcbc27c4a218236 0x209a511c5330a5e 0x1a7a512c48f0302 0x1fcc27c4a27847a))) (q (q (w 0x25364a6852c8fe7 0x2772514c5ab06de 0x28ae23e89dd891e 0x125408f847708a9) (w 0x46c3f181d2945b 0x28c615c8042945f 0x19fa27bc7f309ed 0x194a3f9c3870712)) (q (w 0x11bc25c4a338236 0x157430183fa946b 0x180e13882c087f7 0x1b1a51bc4951395) (w 0x1fce3f986710732 0x1b723fac7f50d69 0x108626a84d90842 0x28e633484d50cc9)))) (q (q (q (w 0x28ee244848b0801 0x28f61f688170785 0x88a51fc4e70a5d 0xad42414a4183da) (w 0x28de0938a369487 0x1872522ca410eed 0x290c298461d8fe6 0x6040724a438a5e)) (q (w 0x1dcc1de4185830a 0xcbc1dc82af0ed2 0x291e08f8a0e877b 0x14442898263110d) (w 0x8bc44385149493 0x292e52484fb0656 0xf5a526c23105f1 0x106c2554a4f85c2))) (q (q (w 0x294e266840294a3 0x8824e0c1fd1381 0x1eec2164a5583e6 0x236c3e8442d845e) (w 0xef429948db88de 0x122c25c43bd8a5e 0xf1c41c4a578856 0x296e01d809a94b3)) (q (w 0x297627981f70a5d 0x102252fc27106c9 0x117c46546058c0a 0x82429848cb8a82) (w 0x298e087844694c3 0x12aa532c28d0011 0xa1c16a4a678e3e 0x29ae24b853c94d3)))))) (q (q (q (q (q (w 0xb46168853b05a5 0x1bc2169c48d0979 0x1e2e3c586d30a92 0x1d76411875d0d39) (w 0x208e24684970875 0x29b61fb87150a71 0x29be4a8877101c9 0x692538c183044d)) (q (w 0x133e0da84cf00be 0x1b92449c22f1125 0x8141104a7384e2 0x29de0728a7582fe) (w 0x14f253cc0e701c9 0x98400d4a7b892a 0x14cc0168a3094fb 0x1d3a518c0b7017a))) (q (q (w 0x280a53fc22d1092 0xcac3d34a8185e6 0x1e9e28a87af0a22 0x1eba454c22d1151) (w 0x126429e47af886e 0x2a0e2a6874a8933 0x9f43b7802b02c1 0x1de41c385c50a72)) (q (w 0x1194388891707a6 0x9f22e2c54d095a 0x1c7c2e2458d8b1a 0x2a0c16182c5046e) (w 0x109a2e2c2e10a9a 0x22ec2e24427846e 0x13d411945c585c2 0xe8c2b54a83886a)))) (q (q (q (w 0x2a16023855a8ad7 0xc41564a878b7e 0xa0e24482828063 0x7fa156c48b113d) (w 0x122c4c3489f81a6 0x249e2a28926930f 0x16a24ffc2f113fd 0x15043fe45a98a7e)) (q (w 0x28d62448a348ffb 0x26d212cc25d04b1 0x153452749b58a7e 0xdd61e58374949f) (w 0x109a3d7c0df0f5d 0x151c38b4427847a 0x20b629f882c8e2f 0x2282442c3c91109))) (q (q (w 0x15144db48a1845a 0x95e1e58256936f 0x10822fcc5490bf1 0x14fc39c442189ae) (w 0x17162a085c48e73 0x15602a800300ad 0x245a02bc54d0839 0xf2c450441d8a86)) (q (w 0x23f62a288fc9143 0x15d248bc5451431 0x76c32145758a82 0xec1b882929433) (w 0x1a0642986809513 0x26e00180050135 0x102a545c38106f1 0xa1c12b4a8d87ee))))) (q (q (q (q (w 0x2a462478652951f 0x1032549c2010441 0xa9c1474a95847a 0x2a6613885cc952f) (w 0x2a6e0d2800501e9 0x2a7635c823d0db9 0x155254fc0f11491 0x5bc3294aa1807a)) (q (w 0x2a9632586c69547 0x4b2553c039104d 0x2aa622a8453007a 0x121a555c1b50a21) (w 0x14c2556c4551402 0xa2c2aa4aaf841a 0x9c41b34ab18006 0x2ad6138844a9567))) (q (q (w 0x88255bc3c706f5 0xfa425f4ab98316 0x2af623e85329577 0x255e23e84f712ad) (w 0x256a55fc49b0f01 0x60c1104ac182fe 0x74c01d809c9587 0x2541bd4ac593a6)) (q (w 0x109621281d2958f 0x24d222cc45908ad 0x25d42df4ac981d6 0x288c4cc84f89597) (w 0xdc456249999486 0x97c12e8514958b 0x67c0cb84fa84bb 0x2b3624a845a89f7)))) (q (q (q (w 0x2b3e556815108a9 0x24d2545c2fd1515 0x2b4e1108ad181fe 0x2b5629f86470b51) (w 0x10dc4d7c9af0a29 0x2b6604b882695af 0x166c21183490a09 0x36411344238a7e)) (q (w 0x1e0624b878095b7 0x2b7639285d1058d 0x12e425e847b05f1 0x11ec1de84ba95bf) (w 0x19c2570c4f10466 0x31c3968ae380fa 0x14bc259851095cb 0x62455c893b0442))) (q (q (w 0x1064487493b8442 0x2ba64b9893a95cf 0x714087807d0ced 0x2b942bb87570386) (w 0x1a4c2e6868c95d7 0x1a3c344868704e2 0x1743298a0315d6 0x1f0438e853b091e)) (q (w 0xcfc4208987097e 0x14a429384e709e2 0x7cc0ea85110a2a 0x89c0648a35040e) (w 0x2ba40c5893b086e 0x173627385108a53 0x1a4c3468a990d11 0x43c3304a998d1e))))))) (q (q (q (q (q (q (w 0x15ec3b7816515db 0x32432c8a9915ca 0xcfc51a89870b9a 0x7cc24786531406) (w 0x144429388410a2a 0x62c49d8227040e 0x1f524c3cae9086e 0x20044c387eb0a76)) (q (w 0x149c42084bf04ba 0x10dc2e685290a22 0x14a649d8ae90316 0x12e4293891b0a2d) (w 0x14a424682d305da 0x2ba421b818b1276 0x21061fb86bc8a53 0x261e35682710d75))) (q (q (w 0x2aea54cc08715c5 0x14a428885150a4e 0x2ba40c58437044e 0x12243e445299276) (w 0x24ee0f9852e8f93 0x58255dc5490e25 0x804111477d8efa 0x5843a882c295c7)) (q (w 0x2ba62b0872c8ea3 0xb1a4f5c9eb0b09 0x4e2577c23d0096 0x4e60b1815f0046) (w 0x121a578c1770439 0x12c35642b98572 0xf54269883c890f 0x1f4433483d8a42)))) (q (q (q (w 0x8f413886d495e7 0x1a8a57ac2c50586 0x1ba2379c7f90de6 0x212257bc54f0a96) (w 0xf2c5344af9876a 0xe442de4a698926 0x7960f2889695f7 0x46244bc9750c5d)) (q (w 0xe442df4afd8046 0x225c2704aff872a 0xa3422d44e1835a 0x57c57e8162912f) (w 0x21561a6885495fb 0xfea57dc39515f5 0x147a1fdc4d509be 0xb5a26fc4ab0a02))) (q (q (w 0x4a40b74b01808a 0x1f7c2234b038f8e 0x2c1e027816e960b 0x166a584c28700b9) (w 0x20ba585c34b069a 0x140e385863d0a06 0x86c42a855d15fe 0x2c3638585f5136a)) (q (w 0x140e38585030f71 0x1ee638585ad1619 0x230a586c2870021 0x20c2a948c38282) (w 0x2c4614385da961f 0x144a589c42b0a21 0x160c2344b1586b2 0x160e4cf858488d3))))) (q (q (q (q (w 0x26124cfc0cf10d5 0xf2c29e439d873a 0xc6e022831a930b 0x228258bc48f0a79) (w 0x168c2df4b1985d6 0x2c7617588489637 0x7c18f82530b71 0xf541eb85210546)) (q (w 0x18f405480a7018e 0x16842b985610e8e 0x1f41cc81c50b4e 0x61a151c54303c2) (w 0x10bc51a431f8362 0x14cc30a83b88ae7 0x98425e4a3588fa 0xb8c5654b1f84ce))) (q (q (w 0x179e2f3884c9597 0xfaa426c6150ee5 0xe244d94b218142 0xc5618a84e49647) (w 0x10dc272c91b0a29 0xde2593c47b164b 0x139c2984b29878e 0x1496292850e9657)) (q (w 0x285a596cb0f0aad 0xed44044a17821e 0x1f021dac3ef07e2 0xc542644b2f89e2) (w 0x11c2ac4315898a 0x11bc24484ba9663 0x2cd63b483ec9667 0x116c3e3803904ad)))) (q (q (q (w 0x23f40b987b8966f 0x26fa59cc1dd0aa2 0x21c0e24b3b95f6 0x5140a88456967b) (w 0x12f423f8914967f 0x1d6406349158976 0x16b438281628eb3 0x2d0e08781c29683)) (q (w 0xb02308c61102dd 0x16fc13e823905be 0x6d452542398b92 0x16840e24b459492) (w 0x21c5a3c21d0b5a 0x2d2e16d87129693 0x16242e682631105 0x2cac13183b89107))) (q (q (w 0x144a5a6c5890b9a 0x24a4279843b04c6 0x2d4619f880c969f 0x112a30cc61908d9) (w 0xfdc5a9c8570c1e 0x203640684ae96ab 0xa945abc14108d1 0x2d6e0bb88fc96b3)) (q (w 0x26fa5aec04b0e59 0x193c5284b5f9662 0x1fa2327c54b0836 0x1e9c25c47e984e2) (w 0x281e50386a88f4f 0x1b1238cc3030e31 0x1ca5b0c6f1070e 0xc0c2634b63801a)))))) (q (q (q (q (q (w 0x31c0ea872296cb 0x16dc2cc857f043a 0x24407f84248e47 0x5142124b67824a) (w 0x17f432d418d831a 0x10940a5893496d3 0x198c25d84bd0206 0x1c441ec82db05c2)) (q (w 0x2da404a83cb0cb2 0x3bc5b3800896d7 0x3fc0c64b67833a 0x2dac5b38b69012a) (w 0xd1c0c6c0c901b6 0x2d9e3ae86690cce 0x7e421281490175 0x42b6808a96db))) (q (q (w 0x15b62ac89be8117 0x5545b7c14b03a5 0xa3414583cc96e3 0x4ac0e982110f52) (w 0x215416f85ca96e7 0x29b437145cb846e 0x2d9c32e4b75847a 0x1484269891096ef)) (q (w 0x15dc3ba883c96f3 0x2de241ec6fb0bea 0x15844e646478c8e 0x2dee1e5865a96f3) (w 0xe1c32d4b7d9406 0x277e4ef858496ff 0x240c6833f16c5 0x244055819d0eba)))) (q (q (q (w 0x2e06027884e831b 0x1b40818b6d1269 0x392036c5130a22 0x2ea5b6c0eb16da) (w 0x24d25c1c1d3005e 0x245c181f90206 0x26b4034851516da 0x67c0cb806d09f6)) (q (w 0x19a45bb818d033a 0x63623c845680db 0x144a036c06d01b5 0x189c4c844799236) (w 0xd8c19f85e90a26 0x8424c8c3030bca 0x1fc4c84b6d832e 0x1b6036865c9323))) (q (q (w 0x199a5bbc5430cd1 0x2e161ea8b83868e 0x19a25c3c347105d 0x2e165c286510732) (w 0x5c43d347118e22 0x196417086628f4f 0x2e2e1cc86509713 0x2e364f684371269)) (q (w 0x26443324b8f8a2a 0x51440c4b918ca2 0x2e4432d4b9392b6 0x150c06980c9033e) (w 0x2e3448784c69723 0x15342f486eb0c4e 0xc0c03f899106c6 0x2e44377867f0d8e))))) (q (q (q (q (w 0x34c064861d033e 0x2e2419f8b8e8bd3 0x1442487c3d707aa 0x75429084d30206) (w 0x26465c9893515a6 0x88450187770ca5 0x264403c81cd018e 0x17fc2fb857f0eea)) (q (w 0x65c1e580c9121e 0x17de0698b8b0a86 0x1744487c3390589 0x19a24c8c7250e26) (w 0x17a603685e90bee 0x17a42fbc78b0e21 0x197403680d30192 0x17a619784fa80db))) (q (q (w 0x1d741c080c91221 0x2daa3aec06d0bd2 0x1d745b349119706 0x2e344a188868ebb) (w 0x17dc289851106b6 0xdb45c980c90bd2 0x1d7403680d3077e 0x1504366406d8cba)) (q (w 0x17a60918a0e877f 0x19922fbc1770c85 0x1d7642b811116ca 0xc2a415c82b098d) (w 0x279c51f4ad389ce 0xcdc1b149e79656 0x11745334b658bb2 0x7f40e980ad02b2)))) (q (q (q (w 0x2b408489ea815b 0x11f44ff88e0815b 0x1c7c25748e183fa 0x2b4573875c8e3f) (w 0x194c0c886f30cc6 0x2d2c25e40ad91c2 0x1d76269875c91c3 0x2b449a81030a22)) (q (w 0x14ec036819f16f6 0x154432b40ad81b6 0x2b60568a678cba 0x275c1888297150d) (w 0x94c2bf836306ca 0x1c3c2c2882f0c8a 0xc4603f838910ae 0x1d1c28487dd07a9))) (q (q (w 0x14262d885b50e02 0x16c6374846f0dc5 0x2a1e331846f0cc1 0x20ae023882b0cc9) (w 0x1c8c06389bb137d 0x14140dc82551056 0xe1429884d30e1a 0x15fc38086270702)) (q (w 0x1614324882f0e26 0x196c333882b868e 0x131a4ddc1fd0ca6 0x189c3edc3810fb6) (w 0xd1c1818649105e 0x26ec34d86a70d4a 0x19da4ddc0c903fa 0x26ec06d4b4b8622))))))))) (q (q (q (q (q (q (q (q (w 0x2b43c783cb033e 0x1c92056c53b00da 0x19723c7c82f16ca 0x8f453640ad815a) (w 0x2d960fd8b6e9377 0xf5a5b3cb890e25 0x7ec55e477d8efa 0x2dae05683cc957b)) (q (w 0xdf401e844f0261 0x14c429985ab16ca 0x27041d681fd012a 0x1c343ee882e96df) (w 0x14c42d5837c8fbb 0xe4c4b585be96f7 0x1c4c417857f05ba 0x2dbc06d4b838b0a))) (q (q (w 0xf422788e89717 0x14cc3f5837d089f 0x7f404a85311656 0x21c23f5c9c1075a) (w 0x1c8c311487182ee 0x188e025817710e2 0xf62438c28d08ad 0x157c3a384af16a2)) (q (w 0xb8410e85b30b6a 0x14ec43845b582ee 0x23a65a0821c90e3 0x2b41e687eb01b5) (w 0x2b60ce853b00da 0x2662593cb270971 0x2d9451146ff8dfe 0x7ec5a0c0e5033e)))) (q (q (q (w 0x1b6c4dd85b096cb 0x2e0c33c45b18dda 0xd1c2e588e1171b 0x14ec02586230b62) (w 0x2dd436d45b188ba 0x17fc1ec46238dda 0x2e340bb82e10e46 0x12e431183470b96)) (q (w 0x16c629d804b0b62 0x100c2d88a6508b5 0x3ac07f80ed0206 0x7ec0ce853b01ca) (w 0x2e2a2d8c1cb03ee 0x2dac29d806d015a 0x188e06f8b64815b 0x162376cb7f0cd1))) (q (q (w 0x1c241eb47238666 0x2e24379877c91c3 0x1fc360477d8ca6 0x154c3094b658cf2) (w 0x74c2bf89768c27 0x1df41eb81090bfe 0x16f44df45ff9712 0x15962b285ac8b7b)) (q (w 0x87a2f3c5e713ad 0xe4c2df45658aca 0x2d8c07a4397872e 0x2d8e08481648efb) (w 0x1bb45b5c0870f1d 0x2dfe2a8865c96eb 0x1e3a5c5c0ad0ca9 0x2e3e3358b8d80fe))))) (q (q (q (q (w 0x156c5c183410b7d 0x264403d82df05ba 0x1ee329804b0d02 0x18d41ea82df072d) (w 0x1a062b0874712d6 0x196a4b5c6ed07a9 0x2e0e1e58b7596ea 0x2e463248627098d)) (q (w 0x1d742984b958606 0x1d765a481d51656 0x10d421b893f15c1 0x14ec28a8513133a) (w 0x1d740ae8868927f 0x2df40438b6b0702 0x1cb23aec6530192 0x2e0c3ae865b16f2))) (q (q (w 0x1d761e58b8b0192 0x2b8633882a30d8d 0x31a5a4c61d16d6 0xe441ca82df1636) (w 0x1c9432389910ac2 0x19643348b1b83ba 0x31a5cbc0c91406 0x2e5c3294b99907a)) (q (w 0x2e6e5018594972f 0x1434298894d11d9 0x24fc1ad8adf086e 0xeb45cd81710eda) (w 0x194c1e6853b01b6 0x14365c5875d172e 0x19bc50581db168d 0x1d7402585948ebb)))) (q (q (q (w 0x1436286865c8ebb 0x4e2476c0c916e9 0x1c342c281bb0b32 0x14c42698667068e) (w 0xe0432181d503ae 0x26fa49fc65b16d6 0x574598858303ae 0x21c39285610e5e)) (q (w 0xc12397c93f0cb6 0x43c2c1493f849a 0x2e2c39788ec95bf 0xf2c28686530192) (w 0x15840ae872c91db 0x77439288fd0b06 0x23b432e4b47810e 0x75410a87dc91db))) (q (q (w 0x2e2e58789b88fbb 0x267c2bf81b9018e 0x19a43ee899f8b0a 0x199c32c83471672) (w 0x3245018b9b02ea 0x194c28688ed0caa 0x7044ef40ad815a 0x1ae2286cb79018e)) (q (w 0x2ccc35847dd91fa 0x2b432e48ed8d66 0x2002056c65716fe 0x11bc22b8b330c2a) (w 0x1fa454349df8a76 0x1bb43234a8788ba 0x15440ea81fd0cd2 0x33c2a888e88c8f)))))) (q (q (q (q (q (w 0xa5c1a085b88ddb 0x18c42fe883504a6 0x1e3a41ac65b0cd2 0x192431383030fb6) (w 0xc0c0238835018a 0x2d8c0e947db8cb6 0x15fc3ed80c700f2 0x199429c85850ede)) (q (w 0x15443298647033e 0x20aa323c3cb019e 0x17f433481fd033e 0x191c32d8667068e) (w 0x33c2a886530796 0x15844eb46478cb2 0x1fc1c4878e9057 0x15441e5865b0ca2))) (q (q (w 0x191e3238659019e 0x147429082a11189 0xcfc1e8880c8a3b 0x144c15b891a8f1f) (w 0x7d40da80b70166 0xd4c4f340b380ce 0xa5c1b241f58b12 0x215c3878645056f)) (q (w 0x2e3433d480d870a 0x4840e948358d86 0x17f2474c1fb118b 0x1404e49e7868e) (w 0xcb402c409d8006 0x2452196c07500de 0xe9c1d585ff04ba 0x5240a280b90702)))) (q (q (q (w 0x2cc07281f903a6 0x2312059c0950a76 0x9c04543a783f2 0x8742d686fb018e) (w 0x17fe06785510c4a 0x2ce06785510165 0x6f42ce88ef0011 0x15442b286250352)) (q (w 0x1eba0dec04b019e 0x5c43b6800911ee 0x2cc07b80eb037a 0xaf429d81d30212) (w 0x2540ce84ff0096 0x10dc3d340b38ca6 0x16d449a86630bfe 0x14ec05981d503f2))) (q (q (w 0xd7402581bf0aa2 0x1fac0678653014a 0x1bb2059c2bd033a 0x5c448845658096) (w 0x19a42ca85510a76 0x194c02580cf0aa2 0xf3405680b316de 0xcb2059c647057a)) (q (w 0x1ebc3b6432d801a 0x39407b81bd02e2 0x65c29d812116e6 0x13fc4bc81d30212) (w 0x167632982bd079a 0x16d630a88010975 0x5340a9876d007e 0x8440e5856502aa))))) (q (q (q (q (w 0x14ec004859d03aa 0xf344bc819700aa 0x220a9c653057a 0x10dc59341cb91d2) (w 0x6f4108c1710eda 0x13fc329853b01ee 0x6740e541bd833a 0x74c08481bc8397)) (q (w 0x15920dec1cb126a 0x24d40de81d50422 0x14ec4bc81530396 0x191c15e83cd0ca6) (w 0x2b4059832d033a 0x264196800882a7 0x1c4204bc0ad012e 0x2cc0a980cf0aa2))) (q (q (w 0x16400c806e837b 0xf45bd83a50ee6 0x288c37f846f0262 0xcb40ce81d31682) (w 0x16c40cb8623033e 0x33c329819f0aa2 0x2b40a98097037a 0x2cc32382bd079a)) (q (w 0x2ce0438654812f 0x19520a9c91f0465 0x25c06785511706 0x99c03a41bd8cb2) (w 0x145428984f10466 0xeec4fb41cb9236 0x72e0e582118416 0x1454289893d12c9)))) (q (q (q (w 0x14521d2c91b133a 0x82451845658206 0x1594072459d80ce 0x69408185cc8b63) (w 0x40403745ff81ca 0x16742ff806301ca 0x72c1d283bb0b3b 0x6f604b80ad037a)) (q (w 0x15443348b1b0ca9 0xeee329804b019e 0xeec1d681cb0b39 0x2b40de82bd079a) (w 0x2e3c34441bd812e 0x2d243f980cf0aa2 0x2e620e5c0cf0aa2 0x1944334807d0732))) (q (q (w 0x194c50186550f36 0x72c1e580cf0aa2 0xeee1c48b6a8397 0x167632a865b0ca2) (w 0x17fe1e580cf0aa2 0x37c23e8a5701e9 0x14b40db820c8c47 0xe941d4847b0a66)) (q (w 0x1d740b8876d0c46 0x33c2a886530caa 0xcb40e585ff079a 0x2b604b80ad037a) (w 0x6f62a88509043d 0x1a5c34489e70d29 0xcb61c38b6a8397 0x33c2a88b750395))))))) (q (q (q (q (q (q (w 0x1a0c37141cb8796 0x72c3978654874b 0x33c2a886530796 0x16520e5c097015a) (w 0x6f40dd80dd1662 0x15440ea81d903ae 0x1f743218347019e 0x6f606786530aa2)) (q (w 0x190c06785510a19 0x154432981bd0096 0xc742dd41bd819e 0x2644417870d05ba) (w 0x77410a85cb068e 0xd74067855103b6 0x15444cf45098096 0x1964284804b019e))) (q (q (w 0xf3432a8667037a 0x194c04b80ad0396 0x15145a340978cba 0x6f62a785f6815b) (w 0x272a0e5c4fb0a25 0x280c0b044fb8a76 0xd1416f87128a13 0x15440688a188a1b)) (q (w 0x172e5a6866481a3 0x1afa2fbc1011041 0x11e22ffc6e5070e 0x199223cc52708ea) (w 0x51c55446238b9a 0x14ca323c53b08aa 0x14ec32384530552 0x1bb65b889428d07)))) (q (q (q (w 0x2252080c10100e9 0x195a341c53b0d06 0x18342144097812e 0x183618085b88853) (w 0x67c342810f10e9 0x191c1b585328dff 0x138a323c53b08a6 0xe0c31685bf083e)) (q (w 0x17f44178b310ab6 0x18cc1a380470186 0x30415b44e38e16 0x138c1c2882f07a6) (w 0x1c2c42b85f50c8a 0x33433642b7868e 0x138e1c4866c87a7 0x9de042827706cd))) (q (q (w 0x1eda323c6470d05 0x26445054683820e 0x34c5018b89018e 0x1cbe2c2857f0192) (w 0x1d7635889470da9 0x88a3d3c20512ad 0x1f406347af80da 0x88a3f5c0cd0fbb)) (q (w 0x14a4371482183e6 0x1faa462c6e50dbe 0x1a3c35886770096 0x23a657686548fd7) (w 0x88a488c0cd0ca1 0x1524333493d92e6 0x38c1008a429323 0x1eae03e87aa933f))))) (q (q (q (q (w 0x272e34a86f10cfa 0x2c6e334885b0ca1 0x2c9e2a685430dd5 0x2ce6348810f0dbd) (w 0x198433485750cc5 0x2d0650185758caa 0x1b25a3c72d0d2d 0x3fc49e4b498a76)) (q (w 0x1ec335493d844e 0x1ee3298a170d0e 0x32429486611322 0x8840ea8863127a) (w 0x16543294b4d812e 0x1ccc03e872896c7 0x2d8c2a486950cfa 0x14a43308b4d02e2))) (q (q (w 0x24f450180c910c6 0x19825a6c0970ca6 0x1ee0ea80c900f6 0x2dbe04b8863127a) (w 0x1a4459c8a0d0eb1 0x280c0ea8b6f0a9a 0x218c49e80c9169a 0x2d8a5b7c653012e)) (q (w 0x280c5b7822102e2 0x1cca5b9c653012e 0x15343488a0d0e52 0x2dbc110817116e6) (w 0x3245018b4d0cc2 0x25c3298863127a 0x884069807a8e53 0x1d6203dc097044e)))) (q (q (q (w 0x1a5c33f810f00fa 0x1ec2a48543118a 0x32406981d51406 0x1ca432982270442) (w 0x39203dc097093e 0x280c5b147598362 0x1f431b4b4d8ca6 0x1a5c33f810f0e66)) (q (w 0x2d342a48543118a 0x62c072889f1406 0x127c03d81710312 0x1ee39480970ca6) (w 0x232231bc04b0d0d 0x2d0a44fc22701fe 0x164a462c5770eae 0x164e5018655021e))) (q (q (w 0x75411081710ae9 0x2e2450186610b26 0x25c329872900f6 0x15d60cb889c80f7) (w 0x1b4113459394aa 0x15d4394c53b00db 0x15d603d80970b26 0x165c5c9856112ed)) (q (w 0x280c07f8163126a 0x295411181710192 0x1ec04b865303e6 0x7bc07f818e913b) (w 0x1ec2ba889d0e52 0x1ec44e87af012e 0x1cca03dc0970a76 0x23143b781d51352)))))) (q (q (q (q (q (w 0x1ec32e45758af6 0x1ca63938ae480f7 0x17142328347084d 0xb1420e84ad095e) (w 0x1d1c2af86690cc6 0x2c9c39285390ba2 0x16142b18b3c883b 0xe4265837c884f)) (q (w 0xbe409687d11326 0x185422881470ee6 0x14ec4ef8b330442 0xbe623786470a52) (w 0x1ea21bec9d70ca1 0x114629d84730b6a 0x392265c54d0cc5 0x1f4328445188a2))) (q (q (w 0x6c441d84508b6b 0x5343ac445180f6 0x191e2da86548b8b 0x1d5c16181c50d0d) (w 0x31c50a85770ba6 0x1ea413486471406 0x14ec5c481b101ca 0x34c064845103aa)) (q (w 0x1ec32985c5044e 0x14ba228c65d012e 0x8840c4846f11e2 0x246c20182828b8b) (w 0x6d40cd8b130a26 0x1d1c5c2475981ca 0x20ec2cb81629077 0x784579489d9406)))) (q (q (q (w 0x227434586d30ce6 0x6242e287590f16 0x8840b880c9108e 0x25c03d84510446) (w 0x1aca2e2c3cd0ca6 0xf64161883b0f1e 0x3245c48b2707ae 0x19743a385d11406)) (q (w 0x58c2cb87050c36 0x2cfc134836b0a66 0xf342e2818f02a2 0x211c11081711406) (w 0x14ec32984510446 0x2cfa1b5c09700f6 0xf3449a890306e6 0x14ec1b589d10442))) (q (q (w 0x19621b5c09700f6 0x19745018b89083a 0x81c11381710316 0x1632103c0f701a6) (w 0x280c32c82c30532 0x280c162824f1712 0xf5c1ec83171712 0xac22b84790f1a)) (q (w 0x42432c82c304d2 0x15ec2e9876f02ca 0x191c0638a150e12 0x2e2450184410a76) (w 0x38406f820f06ba 0x89c17c865d0192 0x194c1e68207041e 0x38406f809700f6))))) (q (q (q (q (w 0x12b4331402b86d6 0xdac07f802a840f 0xb1607f82208057 0xae04b836b0056) (w 0x7cc29d818b00d9 0x21c415c803e80db 0x1b400480990256 0xf3453280df03e6)) (q (w 0xac16280eb033a 0x25c03d836b00aa 0x14bc14087cc8057 0x63c0a88b3f0a66) (w 0x1561e5853b0442 0x1b64e8853b0f5d 0x195203dc1ef0445 0x2df4140c6510776))) (q (q (w 0x244432981710b2a 0x25c43189730442 0x25cc1108189126a 0x25c2948991012e) (w 0x20d43ed85948573 0x2dac5c741f583ea 0x1afc2ba8ae4858b 0x67c162868916fa)) (q (w 0x8840b881f509ee 0x14bc1c082230192 0x132c43189730a66 0x54402a89b10ca6) (w 0x25cc15c8221031e 0x25c01583cb10c6 0x1a24579867080ab 0xf2c43189110502)))) (q (q (q (w 0x264411081d514aa 0x154015818b0a52 0x3fc52a41f5812e 0x24441e5859c8503) (w 0x25c02a88630502 0x19740fa84cb0056 0x25c4a9891080ab 0xb14570868883eb)) (q (w 0x25c4a9861d03ea 0x1b401583cb00aa 0x89a015c09700aa 0x7d6069806d81fe) (w 0x8841138b49041d 0x7d406f80e101fe 0x2ddc02a80970056 0x56c015c65d00aa))) (q (q (w 0xd744b54055879e 0xf3c30e882e812f 0x19bc1cc86b88503 0x1bac1cc86788573) (w 0xbe65b48668858b 0x139c595894d0ea5 0x1624131882286d7 0xc744c743738b9a)) (q (w 0x1c5c172829f0e02 0x2aec41786490836 0x107607187a68777 0x1146244846f1551) (w 0x1076452841d0806 0x238223cc2e10e25 0x88227bc0790702 0x2d1c363457582a2)))))))) (q (q (q (q (q (q (q (w 0x1a5c04386c68b1b 0x1676043865a8b2f 0x1b8a059c0b30cb5 0xa8c33e45c59396) (w 0xae22e9c6950de2 0x191e1ea83d905c2 0x1c1634b810f0dc9 0x26ba384c9ed1269)) (q (w 0x105629e8197082a 0x10ec11782631241 0x1c1a3a9c197135e 0x199c32f86631472) (w 0x2b5a3acc70b0c66 0xa14242478f81c2 0x40c0ce8009097e 0x247403c837b01d6))) (q (q (w 0x18742b0804b018e 0x1c9416d83810572 0x1541e78713105e 0x62c11081f101be) (w 0x7c6095845a8317 0x199a142c70b0f69 0x8043ec42b98a52 0x269c5214485834a)) (q (w 0x1e9e2738a48897f 0x6923d7c41b0509 0x40c54d47b5836a 0x1f3628a851309e6) (w 0x1216242805f1301 0x1c223eccad114a9 0x5440c7478f8f1e 0x195415186508fb7)))) (q (q (q (w 0x1fc34442a38cd2 0x4c07a48358cd6 0x198c22f8a509077 0x1982423c6690cc2) (w 0x21c60ea8655142e 0xa8a0fac1f512a5 0x197a0fac1f51222 0x218c0fa42a3908e)) (q (w 0xc2c3b9836a908f 0x10cc218841106a6 0x17342c484e70f4e 0x15429e82b90cce) (w 0x16d42be436b83ea 0x123450186551222 0x104602a853d108e 0x43c0b280c510d1))) (q (q (w 0x16142b085990fd6 0x244c53586550e4a 0x2d9a219c055108e 0x10441b5857d868e) (w 0x28322e6c055119a 0x21a23f5c7a50776 0x14641a387eb15da 0xdac0fa84c1108e)) (q (w 0x19542e684330822 0x1afa1b5c8471222 0x1cbc49e44119696 0x233415cc1f50572) (w 0x3140e445cd80aa 0x1a22397cae5021e 0x1044397866b0622 0x16142b187250ac2))))) (q (q (q (q (w 0x72406281648823 0x158c2cc8661021e 0x1dcc4b041c98b0a 0x1f341a9835b1236) (w 0xae420881c90d2a 0xdac219884700aa 0x7262e6815b03ea 0x72427f841d0af9)) (q (w 0x154466815b06d6 0xe0424242b983ea 0x104402a8347105e 0x72415c884703ea) (w 0xfdc0c941c986d6 0x211c48881c88327 0x191c162882e8393 0x7220fac70b0bea))) (q (q (w 0x67c3338055082a 0x67c0e442b98392 0x1d4c0708a4a858b 0xb1433381c90f1e) (w 0x7bc47542b98572 0x7b6111822703da 0x2294535834703e9 0x1540e482b910be)) (q (w 0xd6e4f680e483eb 0x31c2bd876f02c5 0x240c0b880791406 0x65c46680e512b6) (w 0xa8a1b5c0550392 0x186c072895b02e2 0x65c1ad836b0e16 0xd6e15c81f50392)))) (q (q (q (w 0x7244fa83470315 0x62e1ad80550572 0xae427f83470eb1 0x62e0c581f5058a) (w 0x244202ec05d118d 0x62e0e4818b10be 0x51445c84f711e5 0x63c3ed8b891406)) (q (w 0x1540ad88a514d6 0x7cc11180c914aa 0x1df20c7c1c90316 0xef20fac82f067e) (w 0xe040fa42b984ba 0x1f6c45c893b0e46 0x29540ad818f0e12 0x217c0f982230192))) (q (q (w 0x295407f81c90316 0xb520c5c18b0392 0x40400d418f8f82 0x1fa433741c980ea) (w 0x1e4a0fac6710cee 0xaa454442c58406 0x2e0058a7c86b7 0x6aa1b5c15b0de5)) (q (w 0x2441d341ab8922 0x10461e587c4874f 0x164220ac4931561 0x151c528441d8a9e) (w 0x12161d788128867 0x74a27bc0e312ad 0x150c41e457d958a 0x104624984108b23)))))) (q (q (q (q (q (w 0x12122e6c54910a9 0x150445d448589da 0x1bce1058a348c8f 0x2932066c0cd0621) (w 0x8c44834311845e 0xc8e3d9830d0646 0x1c2610089b10441 0x364397c18b0cb9)) (q (w 0x91600782448ea7 0x1d663a9815b113d 0x1c761f7871d11f1 0x1df61f6835111f5) (w 0x26ac3c7c1b1041d 0x88c3a68227029a 0x88c4a887530eb2 0x1d663a987590e9a))) (q (q (w 0x1e4e0708107135d 0x88c4b9875300d9 0x191a036c7530eb2 0xe841f7475385b6) (w 0x1f16502865e8eb3 0x1a2a3e6c0e70ca5 0x34c38847db868e 0x19a2069c65d0192)) (q (w 0x29ec329471188be 0x1fae07886528fd3 0x6a069c0d901a5 0x2c5c329401b963e) (w 0x194c52282269027 0x88a41ec06d01a6 0x1e3e113817f0f1e 0x60c3c785810445)))) (q (q (q (w 0x194c41e822702fe 0x194a069c0d300da 0x216c335406d80da 0x19720c1c6970d16) (w 0xd1c3694581868e 0x20f624d853c8f1f 0x29e23b8c2030ee1 0x21565608847832e)) (q (w 0xb522e9c5d30da1 0x5fc110416982d2 0x1f40e242038406 0x1cbe397865290bf) (w 0x804110816d0a79 0x34c53a80e701ca 0x80453c406d80da 0x1ba41a386cc81a7))) (q (q (w 0x1f6e3ed8694913b 0xa8a45dca7514f1 0xf3c50442a38abe 0x7944df8642918b) (w 0x231e4178aff15f6 0x74a464c09312d9 0x1b432b48e1921a 0x2384090893491d7)) (q (w 0x19d406686bc91c3 0xa1c2498858819b 0x190c0a1843290b3 0xc742df89750aba) (w 0x1ebc38b81bb0372 0x225a478c70b0c36 0xb9447848978252 0xd1c55d882f05c6))))) (q (q (q (q (w 0x240e24d82d891e3 0x1b432b88f10cbd 0x20bc271869a91e3 0xf4e06783d289c7) (w 0xde2483c0cf0d31 0x33c34f490d875a 0x1a6c55986989243 0x1b4462493b8d42)) (q (w 0x23c633188f1118b 0x13249ec0e711c1 0x42df85690a1a 0x23c4333404d8ab6) (w 0x23c61d6867c8ad3 0x13e401783330175 0x7f429881d3036a 0x17d441780970702))) (q (q (w 0x123445340978e16 0x266c4c9866f046a 0x1fcc16d867b1376 0x178c55d83810712) (w 0x3345a58347105e 0x283c5b640bb8e4a 0x33609587c903a6 0x1fca05dc0bb0ca5)) (q (w 0x33405d8b87127a 0x2ee0cf840300da 0x1fce4cd823b0b71 0x15a405d8347012d) (w 0x92c1cb4097833e 0x123445382490ab6 0xb6c4c989bb0d56 0x20bc55d86c70702)))) (q (q (q (w 0x33433886bf10b6 0x1af4201801d0ad2 0xd1c036819f0d86 0x92c45e40bb812e) (w 0x31c02282d505ce 0x12342ad808b0bae 0x7424f89bb0d56 0x20bc44487250ac2)) (q (w 0x183c35f86bd07ee 0xd1c55d82db10ae 0x135431f408b837e 0x1f2422e81d50d8e) (w 0x1224095845511ee 0x1b0c05d80a50116 0x15a40cf8403012e 0xd601e80348117))) (q (q (w 0x25e1e7861d170d 0xfdc05dc3030991 0x22e0458932819b 0x1156352882d0d51) (w 0x108410f813d0435 0x1c342d683850dde 0x1c2c41785fd050a 0x107c463413d88aa)) (q (w 0x20b44da85050376 0x16b4324870109aa 0xadc396421f8e16 0x22c0038954850b) (w 0x50c1af85828843 0xfdc531844b0c32 0x1aa436e81b90376 0x1c14377813d0bfe))))))) (q (q (q (q (q (q (w 0x17f442b860f0d2e 0x15a209ec82f070a 0x1343964455923a 0x15843f986930ddf) (w 0xe141c187250bc6 0x20b60ad801d105e 0xe1441686ef0d19 0x1c9441785610706)) (q (w 0x22c1a3815b003a 0xadc2c644218842 0x1fec5438532856f 0x198450b873303aa) (w 0x1bfe37f86a08ddf 0x158426082850ca9 0x16e2399c6530e4a 0x14f424686af0a1a))) (q (q (w 0xe141c1801d0e66 0x15a42108347105e 0x10f411944218116 0x15a458b8420887b) (w 0x1f4441f87408843 0x2aec380838105b6 0x2ea286c649105e 0x1a3c1fb86490c4e)) (q (w 0x1fca05dc6930d1a 0x1c06181875d04ee 0x1c063808b5d0d69 0x266c11a8b010e59) (w 0x1c04142848d05b6 0xe0c1ec85d90ac2 0x1c2c2fa83d5070a 0x2ec32987250bc6)))) (q (q (q (w 0xd9a142c08b0ad2 0x154c4b7808904ea 0x266c12687790b0e 0xa1436c87990daa) (w 0x2ec39285d90bc6 0xf541c2838307b2 0xd1c045870b0bea 0x22e15b86dc8113)) (q (w 0x22405dc1a10011 0x51c27b40898842 0x222142c4510f92 0x9dc2a9408988aa) (w 0x10862fe8696856f 0xbb611882ed0879 0x196c0448b170ad1 0x231c2e0893e8113))) (q (q (w 0xe444da8175137e 0xd1c389882f11fa 0x1c942f1870b0b5a 0x1c2c2d687ce887b) (w 0x1f240a3845089ef 0x1b663dc87f48b83 0x1b642828255118d 0x5d40b986330e26)) (q (w 0x16b410d81b90c86 0x2a7419e46d98e16 0xf40e981d50db2 0x2439285e30512) (w 0xde41bd82fd00be 0x1b66329882f0702 0xdc0738a2f1269 0x24cc24780070bda))))) (q (q (q (q (w 0x23ac04485690db2 0x64c35046d9868e 0x14341c086270c1e 0x1a94417864910ae) (w 0x8e447641938d3e 0x8e626483f70aba 0x8e611c8aef0d69 0x1abc33a804b0d01)) (q (w 0xd7400e82890472 0xc3418782690ba2 0x5cc01e89c105fa 0x74c0ea864302e2) (w 0x6e40dd8009007a 0xde41bd84f700be 0xe0414f82db0c4e 0x20bc38987250c92))) (q (q (w 0x1b643298193093e 0xd1c03685690112 0x8e6295884c8327 0x64e2b48b170325) (w 0x1b7449389b51675 0x23f432a430f8d1a 0xdc01e816f02e2 0x17c4aa4037891e)) (q (w 0x17e0da89c8807b 0x20bc1c0803d06f1 0x2c5c1a381930112 0xc3c513403d8ad2) (w 0x10f43434193847a 0x64c3bf8a9d0d32 0x16b42f1833d049a 0x1c2c392882f0e26)))) (q (q (q (w 0x64e329834706ba 0x2a7401b8a270d31 0x178c19e80090512 0x1b42b4819f0e4a) (w 0xc240cf83470326 0x1b41bc837b05fa 0xde044803d0982 0xdc0c9c381170d)) (q (w 0x16ac4388530806f 0x14340cf83790ca6 0x22401e8037068e 0x15a458b81930ad2) (w 0xf63e082ce806f 0xa02044c091012d 0xdc1a38009011a 0x1b1a044c0370112))) (q (q (w 0x1a6c35e86c3043e 0x2243298347027a 0x2c5c2b4849f00da 0xe6433640898ad2) (w 0x24c58d408d8d52 0x2343cd8866812f 0x23c1e78183105e 0x25ec03c80970012)) (q (w 0xdc0368089068e 0x1fcc33a408988aa 0x2361c183890cf6 0x12c2e382790895) (w 0xe4c02680010216 0x1afc33883f7018e 0x158404686bd0d86 0x215c30787250bc6)))))) (q (q (q (q (q (w 0x6e44178713053e 0x20bc1c084f70376 0x1e400e809109c6 0x22401b806d0012) (w 0x12243e180088003 0x100c01b85690002 0x25ec1a3803700b6 0xcc2aa4001806e)) (q (w 0x2c5c4aa404d8076 0x15a4000803700b6 0x1952044c19f0003 0x127c2468a030dde) (w 0x22c37f853d0ca6 0x15fc2cc85fd0982 0xe0442b860f0b0a 0xd1c329865b105e))) (q (q (w 0x42b4806d162e 0x25e401b40898112 0x25c004408b8112 0x28a4557408d868e) (w 0xec04983770b56 0xd1c41783810012 0xdc044808d0336 0x16c045800100da)) (q (w 0x64628455006e 0x169c0e240378cce 0x16e13f88088077 0x17b2044c7770c21) (w 0x20a2045c0070132 0x238c07181550fae 0xaac47c408d8742 0xa24045408f8462)))) (q (q (q (w 0xbac24280a08117 0xc1c41c409785e6 0x10ac48c413d8462 0x64e15382908307) (w 0x19a2103c55f040d 0x53c0ca421f8a7e 0x14fc2a086e884f3 0xb3e06586508503)) (q (w 0x1ab2187c08706c5 0x33c34d4363920e 0xabc42e40cf8d76 0x78404088668713) (w 0x4b6096845683c3 0xe4e35582e10d81 0x1ada21ec2711085 0x1a6a225c6990a96))) (q (q (w 0x1a8a22ac6c50a96 0x19ca271c78915ee 0xf4e1e9869d0196 0xc6e0e381710635) (w 0x143623784890c29 0x14ae2a685510d45 0x171e33185470ccd 0x19a22f6c72b0d45)) (q (w 0x19ba308c6570a8a 0x16bc578468191b2 0x1b662a086628b5f 0x1bbe35685430d71) (w 0x3922d7c5af0ff9 0xefc36946ff874e 0x152c33343bf964e 0x195a395c6570e03))))) (q (q (q (q (w 0x1fd435b4733859e 0x1dde41587248ebb 0x1dfe2a288b11165 0x21ba3c4c9a51011) (w 0x16c4af479b855a 0x1ee61e3848d05e6 0xc2a3e7c23d0d61 0x1d144ac46418c82)) (q (w 0xc3e947f389ce 0x53c50082bb052a 0x11fc48a81450302 0x10dc21584cd0c82) (w 0x247c11987f70a2a 0x1eec1f5853b078e 0x53e1ac851306b2 0xa562398b3f0975))) (q (q (w 0x53c274834f0a25 0x13a4289414f8cca 0x19b43d586848577 0x247a23fc6a90d42) (w 0x1eae1d987691012 0x19923fac0d70589 0x6241c482330576 0x252448f893901ca)) (q (w 0x19940a787ab0c22 0x1a3c2f3866a8577 0x280c57586890d0e 0x32411081d513da) (w 0x19040c487f5147a 0x123c31086531016 0x14ec24684891476 0xe0449c891f0576)))) (q (q (q (w 0x19940a787ab0c22 0x13ac40d80e48313 0x14f451d874d0616 0xd3c33287ab0c22) (w 0x53c0c483db07ce 0x53c0c48355073e 0x71c3aa89b2829f 0x1aac18186808313)) (q (w 0x281435e42bb8d72 0xe7e57887ea8713 0xf9e16e838507ad 0x1092275c48f1389) (w 0x122c4224425812a 0x190623e89d48bcf 0x179a335c4f110f9 0x2a9a340c2ad02a2))) (q (q (w 0x43c4344755800e 0x1fd642483f28f57 0x1162414c1eb15e1 0x19141b3457d8afa) (w 0x1eb63d689029057 0x1a72416c0ef1265 0x124c1ad405580aa 0x20c21adc2d705a2)) (q (w 0x10dc288483f8606 0xf6c1f087888a23 0x266a3c4c53b1272 0xc0c1b348438bc6) (w 0x1f8432080e4908b 0x12dc1f08514909b 0x267242dc53b086e 0x144442ec0e51012)))))))))) (q (q (q (q (q (w 0x1c040aa847b0a4e 0x392288ca670cae 0x149e3ff83db133a 0xf7417a82f711a5) (w 0x14ec42d85270c82 0x144453386570e02 0xf744fe876885ef 0x2172288c53b0a66)) (q (w 0x144423d847d0f12 0x195c533870105ee 0x184432b854f0cc6 0x1446391807085ef) (w 0xa3a293c61308d9 0x47c275428f8552 0x2794275470181ca 0x153c34e47238302))) (q (q (w 0x14ba3c4c52b0d9a 0x14be3088a5d1216 0x1ffe34a854b0d09 0xd414981690261) (w 0x12340c84169828a 0x1d940b4485b8936 0x184417b83af0766 0x1f04278850e8ecb)) (q (w 0xaa43cd485d896a 0x21740b4822d08f6 0x184417b87650f12 0x1e2458b813082d3) (w 0x51417b83eb006a 0x1e6e42e86108ecb 0xbac08189650a2d 0x1e6c3c4819505de)))) (q (q (q (w 0x51442d81690eca 0x2632081c72b0c22 0x18443c482ef05d6 0x76c040818882d3) (w 0x154436786730606 0x14bc51f875b0cae 0x42406f847d028e 0x2061c0861109e2)) (q (w 0x4cc001804f1541 0x10dc297412f825e 0xc55041338972 0x4ca098c131116a) (w 0xee4040812f0962 0x13c43af82f105ee 0x123417987c10cd6 0x1cac0b486110206))) (q (q (w 0x11f40a385368103 0x4bc58b8130825f 0x1f04278866b0102 0x184417b8169091a) (w 0xa4c43740818e56 0xb4c01a847b086a 0x4be24685e70976 0x4c6373854f0d49)) (q (w 0x1cfa099c50f0e55 0xc0c36041478606 0x184428c81470a9e 0x1c5431441478a56) (w 0x1b7c36b83f70986 0x18a42508b0482d3 0x1a7c1fb84c30c0a 0x51c0b4854f0d42))))) (q (q (q (q (w 0x1e1c098813309a6 0xa4c11a801112ba 0xecc0848035114e 0x204097878907d6) (w 0x184417b872b0206 0x12844be82d08267 0x1f7c0b08447008a 0x18ac31485990c12)) (q (w 0x65646b84c28313 0xfdc2f582690312 0x1a84351869f0e7e 0x14ac08486110a32) (w 0xbdc3c483eb0702 0x5a20c4c49b0ca6 0x58402282d1046a 0x134c261862b0b32))) (q (q (w 0xfdc2f582690a26 0x153c36086df0dae 0xe0408481470312 0x194c3c482f707d6) (w 0x2b4c09841478936 0x126c329836b028e 0xfac1d784010266 0x40c040812f0f12)) (q (w 0x4c630882f70e56 0x125c099c9f9114d 0x1e241f583b30262 0xbdc0818081025e) (w 0x233c040c72b0c22 0xab443b41038f12 0x144c27887c10466 0x184423789ff05ee)))) (q (w 0x20604081030e56 0x40e32b82f316fd 0xb4c23d8435117d 0x123459984bb0bce) (w 0x25f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,74961887318253708371763297),(5,114910240563337),(8,8781650092566125297799),(13,8892402597007616712838),(21,15034212526),(24,13624508557),(26,8781650092566125043851),(27,9150621010529017135201),(29,235299515359258),(30,72846562281876172924600518),(38,71939572769257269421498502),(42,1008928924962914351),(43,13577312604388663763017),(44,14228357269),(45,9187491979034602627275),(46,589326562200383417884878651530),(47,16980345013),(54,136354341593216),(61,106115422855328),(64,8043753307469216309377),(68,71938207521027039251513483),(69,8929224051203115540619),(70,76473708765680674818171053),(71,8929291606847666217165),(75,9335147004664445804751),(77,102265051635847),(78,119857237680263),(79,119859250954395),(80,123709286916303),(86,4612095881731566329888),(89,14631256091),(90,66498447071048940483936394),(93,16308584582),(102,1666395091227172955),(103,1008926176184057889),(104,436884901942657053),(105,1139516821281824940),(110,222104838832168),(128,14496899232),(129,1085482423054499969),(133,481913750585434152),(136,3416435),(139,32038452901873012317683722),(150,589330793994077818007768629386),(151,626472924403003992271090213040),(153,344405304603520169835063418978649461350604),(156,11142108168688362709032),(158,73450877617735296687448270),(159,386576056749472643801173466243810168381466),(167,1121528813466951794),(169,1121528812863652044),(171,130305819254922),(190,4132304886632685076520),(193,75264524673637914204905678),(194,132503232192687),(195,132504104698031),(197,106111462809647),(198,8781708637711677890730),(199,72846562281876172924600462),(200,131954281685166),(201,1053957225595887754),(202,13651712129607257571410),(209,133603213262982),(213,1094503917571096746),(217,76473081472792229632860314),(222,508942496047685664),(228,118760678883462),(229,1135044009792274619),(240,576529477887549469),(242,1842040971433844776),(246,12953542816),(248,8781708649256550097035),(250,7342811698354348181614135569932316),(255,106115020095645),(257,106114617548957),(259,15680813396939680383024),(264,139101979648157),(271,16912490617),(274,1085473625619144864),(277,186372858675272),(284,76473450493247045351481520),(290,1040453573673607303),(291,8781695141208057823432),(299,8781636581217151434894),(300,76473450421187801912041673),(302,16711819465),(315,1558304301049856011),(316,1080969475564830861),(317,477424446555643919),(320,136355549028477),(321,1085496717980950733),(322,626472622208528154501192302766),(327,995415378242396298),(330,8892402629445894619309),(337,1052325204574700079448079671344),(342,1121528814205984976),(347,1752090477740122194),(348,1139547610761797820),(349,104581381537576552160452686),(354,1085473624679514269),(359,10469515297),(361,1085495067505451184),(374,626472622171621152804837105864),(379,14966849665),(380,1135026959375073312),(386,103375628089504463544025158),(389,1099011914909565140),(391,1558296054712647739),(392,123159598211278),(394,112443752373287390525800500),(397,777498282214116557287411892239),(399,132504104640687),(401,599233709365912279163365113994),(406,4722929486155487862816),(429,67103537386355034053369998),(433,1008919579114192929),(437,131954280636463),(441,9335174031210951860392),(442,1058466873409667279),(446,1288115261442097166),(452,100953792421929644641083406),(457,8855419053355559501905),(459,1837521980522823709),(462,5111783787106199787650937825910988),(463,96722588541455266862301216),(466,9150639005139001606187),(467,102815948316811),(469,121510733349021),(472,8302034751047723122845),(474,9187491980683265704093),(476,139103053611165),(477,2596455474971368998528150712025120),(478,1139540462124204220),(479,138554573062273),(480,13023977838920902246448),(489,123158188490785),(499,106390194929469433955590176),(509,37783396502000237560561704),(520,1058466322848465038),(522,8671005664617467854987),(526,11806425149669892284448),(528,76169189261416255499747360),(529,7626495532557135621407211329585192),(530,986391134141218973),(531,70374851575867),(532,4427723038577750507530),(534,9298244509318174744777),(537,13577348635934797389872),(542,109412398870107956041179215),(549,1117005970171502670),(551,130305953980587),(552,76473450479738993033724076),(554,1117012567241269338),(556,1090000867967975594),(564,33853944816841031007174696),(565,37480722275684918531293224),(572,4722875442959758254112),(575,777502515631795554164232683567),(578,76473524289237686672859340),(579,1008919572671488015),(588,15503966383),(595,316949224232501751111798423584),(600,9187577559523492823249),(607,9335151511563211866289),(613,16107184225),(615,16443400378),(623,63145794043468081231188187460934246448),(624,297140974715081595626671513649),(625,136355549544577),(626,16712007884),(629,1085463729074946190),(635,626464155521392690510996897824),(637,71032730835103358228185226),(638,9298276039463033012434),(641,316950433453469273119349243936),(644,1360200340385161258),(645,71939277558301698372518023),(646,1139543212648112304),(648,134704671228060),(654,63140926257732844179407098236942032968),(658,9335174027911947329752),(659,4575296993366718644234),(660,139104932995265),(666,9335169523761758757052),(668,3473536),(681,3186698),(682,71939572769257272575639686),(683,213308745809960),(684,3317770),(685,3350538),(686,224853617901608),(687,3481969),(688,3514655),(689,3547451),(690,16711876777),(691,2269453),(692,9150666050929242931297),(693,1013430323420307610),(694,292762566370123786),(696,3416349),(697,9335137998015349260457),(698,130305081442477),(702,599234314308446429700265689244),(703,3547423),(704,15033376857),(705,576493741612023834),(706,3539072),(707,3187015),(708,139104933011672),(709,3186987),(710,86447494243346117275418638),(712,86749614598901636551639072),(713,139104395731131),(714,70371965788174),(715,1135026965348057115),(716,3547439),(717,37783101318056363772248104),(718,14630215707),(719,540463294855872552),(720,3383611),(721,27448008731),(722,173180866945122),(724,14020088512500852293692),(725,16645005523),(727,2596457948433337581045924848066592),(728,136903694647468),(730,10469466139),(731,3547457),(732,46184589230090),(733,37480131907821365445066780),(734,25390246441301327309316143),(735,224306009833544),(736,76473450479738993235148974),(738,777502516148493539412450148399),(739,16644964481),(741,1139547607540146290),(742,12987052816778052313120),(743,3481935),(744,3514703),(745,76171477229690779526430752),(748,3514715),(749,1085491219147604103),(751,3449175),(752,34760602292582301121052751),(753,3514711),(754,316941969902793790644325449754),(756,1085496717980688557),(758,8855301932278463569979),(760,100949217111485407524675660),(761,96718677800186443045756969),(763,15436464265),(764,36574286156395326617550880),(765,13577312604388730871887),(766,563003285842886688),(767,9298212975316300472413),(769,12322906976431257542726),(771,3449191),(772,3481959),(773,76171514199766513923891408),(774,517959591981023242),(775,3416427),(776,16913006721),(777,2990090),(778,1085498367919333552),(780,37480832969660159670714408),(782,1135030266030686301),(783,72846562326914918312706221),(784,133605831188693),(785,139104932921458),(786,316932297315451575566866841614),(787,3449203),(792,563003285842821152),(794,1585320401054597185),(795,927843781712404495),(796,222659225526348),(797,4722776355521014874182),(799,576529479565672508),(800,9335137999663073304749),(801,576496490458251296),(802,3416411),(803,563012083009585200),(804,3440768),(805,12322906983029065515087),(806,4722884453457749278799),(807,7627097171416228316220263823319101),(821,9335174030110903435477),(832,1121528813870252205),(833,128105185681579),(876,16107184253),(886,130307631571098),(887,1135030265225158734),(889,9335137999660925690013),(890,12322934004627232383050),(891,14832836817),(892,8781650092016033931406),(893,3383583),(894,1089990969476669504),(895,842272097640358027),(896,8892389088408227872910),(897,1008908577555570715),(898,9298212957725321977899),(899,13872496542763753201752),(900,1139542660073562286),(901,3383424),(902,576527280542253112),(903,576514084792041504),(904,138546049294443),(905,576514084523606048),(907,544999334170386520),(908,1666400589724934235),(909,1058466873409683663),(910,599230989282822656998403375264),(911,576522881690370096),(912,1053962173196869770),(913,8892402627794412347534),(914,3506304),(915,2351232),(916,8043483048051938164750),(917,16644571265),(918,1288079525166710798),(919,123158255747200),(920,131952737648742),(921,12886179873),(922,15032918049),(923,576527279267119136),(924,37783396497502685851615297),(925,1085496714558021771),(926,139104596893867),(928,1139543212648366288),(929,9335137999664885547210),(930,1121530463808848073),(931,3514721),(932,29319845722916825407553568),(933,2744448),(934,132504104542368),(935,8892344075504450085024),(936,24181431311148993462222862),(937,941321049181347888),(938,1071953480082743435),(939,3416379),(940,9335065933273680707744),(942,9298276038911934242894),(944,9298028310144358809756),(945,3099395317540793450536),(947,1139534415280070816),(948,139103322218696),(949,1139531664957218976),(950,131953072807985),(951,3481903),(952,869290946961080477),(953,139103053766856),(954,3416445),(955,576510782230208526),(956,213310893555784),(957,9334921794992907550880),(958,1085491220154384544),(959,4612167953620597743645),(960,15503990991),(961,9335174030110500831448),(962,9298280537558256320614),(964,131956429291649),(965,138555109933185),(966,136355549806721),(967,1135030259722166361),(968,16711950529),(969,1135044011536818345),(970,1139543209829310624),(971,1035947768780996691),(972,1089997568291422291),(974,1612355194636263494),(975,8634085096041432768608),(976,1008926173768187931),(977,74962293218737005958398120),(978,1035930179346415643),(979,1139547611231813862),(980,1071985917487980717),(981,576519580135317530),(982,4827792908710909820250141418963082),(983,4722911480553876947000),(984,5111781311226268831380319266767016),(985,70730351788228314701971594),(986,134706416271506),(987,98967926169768),(988,75264524637605818181296335),(989,132506252378321),(990,28590255439882),(991,1360145915297783822),(992,132505379938511),(993,1071985919098314891),(994,1504328724748296206),(995,1071985919098216587),(996,1139543212648317098),(997,111834973357709642949214290),(998,1384494),(999,1053955569616740423),(1000,1139544862318485724),(1001,126455716888710),(1002,9335052420824927125704),(1003,1117027414004408500),(1004,139101174456492),(1005,1117015865373171770),(1006,1288061931168702478),(1007,3481963),(1008,139104060407989),(1009,1071960626908471438),(1010,1071952929991499918),(1011,9335169527061367455956),(1012,15772401710),(1013,1892398),(1014,8892330556458223648903),(1015,139102986403949),(1016,238048294428714),(1017,76473745663681218024767700),(1018,1013430876397732000),(1019,1085491220020134095),(1020,131945757810735),(1021,1076455973688188977),(1022,14020088508102268911676),(1023,1116998273187455034),(1024,1008921229322182856),(1025,7084252354570109820987),(1026,121510599164104),(1027,999913480378728583),(1028,136904298930380),(1029,123709890977992),(1030,4722803382066446860314),(1031,1914089222441615402),(1032,9335151511563212128465),(1033,16175054894),(1034,9335151511563212128460),(1035,1013431976446238880),(1036,869297544030929050),(1037,12953428128),(1038,1013431976714641568),(1039,1139543212648243404),(1040,139101174456480),(1041,1076488417939357864),(1042,8966135555399117086874),(1043,8781442908838840983698),(1044,792320315381066004991593152541),(1045,1878051077896093722),(1046,12550791306),(1047,576514084792107040),(1048,576511335945879578),(1049,4722848418613416312911),(1050,981886983817609243),(1051,409873750881296456),(1052,70730351792736862400528588),(1053,126457193283752),(1054,14899863727),(1055,576523980396781594),(1056,8486484121854260568154),(1057,1932107468168167494),(1058,1558308699096301594),(1059,12550791340),(1060,15101272268),(1061,1085498363892015185),(1062,626470506440747350064778158248),(1063,932341341543014542),(1064,8781650092566124912779),(1065,576504186167099418),(1066,12953542831),(1067,3408000),(1068,71032730817082911062605962),(1071,172627352576029),(1072,576529479565672540),(1073,16980123805),(1074,576529479028670524),(1075,70372771192858),(1076,70372703944730),(1077,576496490458316832),(1078,15101075644),(1079,71939572769257822667489480),(1081,569519823360496332880223518854),(1082,70374851567658),(1083,8671005664617535496397),(1084,13208413754460270772294),(1085,136904701575337),(1086,1121530463808970968),(1087,8781650092566125265031),(1088,1139547611231781084),(1089,9335174031211019157681),(1090,8671005666267071373512),(1091,131957033582792),(1092,1630361895557636173),(1093,63140926257734053179022696360545189960),(1094,1121528814004240556),(1095,409873201125482568),(1096,1612416766616289350),(1097,131955691233486),(1098,71939794188743398680805580),(1099,8781708649257690849419),(1100,576522881958805552),(1101,1085498367919128681),(1102,1117024664016519257),(1103,131954348769440),(1104,8781686127410525364429),(1105,1139543212782157992),(1106,16175128798),(1108,76171219020329538498928782),(1109,9187573055923462873301),(1110,378345804509274122),(1111,15503343754),(1112,2842752),(1115,576496490189815840),(1116,1139540462862344379),(1117,139101174399151),(1118,589328980125760083292140929163),(1120,626470506440742849764356899020),(1121,33853944816845430664527921),(1124,8191340768109532520587),(1125,563012083009781840),(1126,15772401871),(1128,76473745650166570851860680),(1130,75264524673637914204815560),(1132,1558314196654506013),(1133,1139543212648267957),(1134,8781713157805590683853),(1135,7383693401798483610300883088785451),(1136,1139513521337483403),(1137,9335169527061367455961),(1138,1504253408134668358),(1139,1842155871405727814),(1140,128655343083563),(1143,3186827),(1144,9335169515515353694236),(1145,1139516821147566234),(1146,1139543212648243401),(1147,1058449279075721355),(1148,8929224051753676865738),(1149,8892344075504718610592),(1150,562985691509030944),(1151,1540287703315791951),(1152,188030649040966),(1154,999920078253408331),(1156,599233709365916789913710870732),(1158,9335052420824926757018),(1159,1504251209178537998),(1160,10469777441),(1161,15772475614),(1163,68723839295530),(1165,16711885004),(1166,16175161566),(1167,136905372664009),(1168,1035933474257379361),(1169,96718788498638895130804256),(1170,8966117539901095518355),(1171,11806479192865622065184),(1172,139104932921525),(1173,1139539913106481325),(1174,1139547609687875765),(1175,477431043625410570),(1176,576524531696156754),(1177,12550488198),(1178,12550766760),(1179,1139539913106366621),(1180,136905372663977),(1181,856725237389638869256136818714),(1184,1058449279075721350),(1185,15503679660),(1186,1085498367650693201),(1187,12618090917005437370447),(1189,9335174031210750632136),(1190,139104597278893),(1191,1067475172176052429),(1194,8929260061855977717894),(1196,76473745663681218024734920),(1201,139104932790485),(1203,1103511116020621519),(1204,8929224051753676824781),(1207,103375185313602399072010312),(1208,76473708765686172778922184),(1210,1842034374364004401),(1215,121510599155912),(1217,1121529913046376658),(1218,15973703887),(1219,8265123242997524987979),(1220,136905372786904),(1221,42884040613898),(1224,16644055137),(1225,9335169527061703000269),(1226,130306356682952),(1227,136905574113449),(1228,626472622208523650349258932396),(1229,1540294300586934342),(1230,139104932790453),(1231,9335151511563211907253),(1232,1121520016837714127),(1233,9335137992516986142927),(1238,1135041812513890484),(1239,1135044011537268916),(1242,11806479223652350337056),(1243,114859759342597481028821024),(1244,1747432393037717551),(1246,123709890822301),(1247,1819489987075645487),(1248,1139531114798727325),(1249,133605831155925),(1251,71939277553795349765021835),(1254,28723388481),(1255,71939609680765316733976780),(1257,103366643761299),(1259,1288079523354746894),(1260,9335052420824927109274),(1261,238047489024014),(1262,9150670557827942441133),(1264,130304208887976),(1265,114852675792886373519163437),(1267,563016480385097760),(1268,76473561110659443088392348),(1269,70371965788202),(1270,132504104689837),(1271,623994324130717185555184304282),(1272,1135009371148263485),(1273,133055739748498),(1274,16175055055),(1275,1139531665762648237),(1277,1666395641519890535),(1279,1121528814205788361),(1280,1071985919098724522),(1281,13824811023),(1282,1504258905759932430),(1283,76170370280882236046180384),(1284,15033958433),(1285,927843788289327131),(1286,1080966175620202523),(1288,12322934001327489499150),(1289,100954161410918088182415374),(1290,238046415110158),(1291,576519580202524719),(1292,4722659249284238802973),(1293,927847080649941007),(1294,261234070108069898),(1295,8781496958631842013354),(1296,8781496958631842013357),(1297,9335169527061367193780),(1298,8892118868581959295122),(1299,1035933472713662528),(1301,9335169526511208620205),(1302,1139539913509036205),(1304,76472675504789026187223188),(1305,102815948431406),(1307,71032730812578761746538634),(1309,16175194339),(1311,1139547611231781052),(1312,106115422920864),(1315,1085496717980590253),(1316,136905574187238),(1317,9298280542513844240564),(1319,12987016787981905813536),(1321,16443556067),(1323,1121528814205984944),(1324,70730462473201304657838284),(1325,914332989407846546),(1327,12765628834750780792858),(1328,1139544860908757149),(1329,13355929156955920621615),(1331,15033958529),(1332,1058466322915647630),(1333,15503966415),(1334,576523981403512902),(1335,7121253956603356643485),(1336,106114617516192),(1337,9298212923638247186507),(1338,139101174358189),(1339,1139516820677845160),(1340,12081029292),(1341,15772401839),(1343,1085491220154228896),(1344,1085491219280551951),(1345,9187582063122851659957),(1346,27447910415),(1349,999919524135018579),(1350,1612351895698735207),(1351,8781708645408594673806),(1352,16175194158),(1353,139101174407344),(1354,196819561537615),(1355,981899631557959818),(1356,119857236893723),(1357,8929260061856380600488),(1358,1135033563760001095),(1359,136905574187183),(1361,1071953479747092526),(1362,827020116612608666592564871247),(1365,16712007861),(1366,76171182144862937689718954),(1369,12765628834200420999194),(1370,13355924648408021327914),(1371,1013430877135913114),(1372,132504104698025),(1373,544988887132012576),(1374,1139543211641364653),(1375,15101190319),(1376,106115422871725),(1377,106115489980585),(1379,8191345281055143190685),(1380,12550766727),(1381,279803768429039432424491483185),(1382,1058470170803429546),(1383,76171182144862937689759914),(1385,9335174031210079535316),(1386,563016481593065532),(1387,9298280542513910939817),(1388,71939166783244619765596315),(1389,15101075632),(1390,576504187979350030),(1391,4722848401019082498074),(1393,139101174407328),(1394,10552519480646496944142),(1395,16711065705),(1396,1932094271880691726),(1399,1504258905692782639),(1400,96718788444595699669393440),(1402,100953940049925979601756174),(1404,123709890961565),(1406,91284894117785883143168044),(1407,1837537373954220104),(1409,8781708649254805168267),(1410,1914089222441812010),(1411,8781582520977380950155),(1412,8670969634721743102099),(1413,309521583996843517607345029160),(1414,71939757236704607144108167),(1415,26105831451),(1416,8892389113150192607367),(1417,136905574195431),(1418,16712106209),(1419,16175055023),(1420,8781686130709798445261),(1422,123709622460623),(1424,8302034753247350784207),(1425,12765583798204147130397),(1426,136905372565673),(1428,1013430877135978650),(1429,1139547611231649980),(1430,265740968270299163),(1431,9335174032310597722319),(1432,27179474959),(1433,1139543212648169648),(1434,9335065933273479315616),(1435,71939757254719005586440331),(1436,8855491099955487432747),(1440,623994323983012606578899943471),(1441,1414189110893436975),(1442,1135044011537334502),(1447,9335174029561080225960),(1448,16710967385),(1449,576519582752784426),(1450,4722884455657577725994),(1451,33853944816841031007215656),(1452,33853944816850376856051752),(1453,4612194960923368480800),(1454,10551947481162623344672),(1455,292762566370123791),(1456,9298276025712023183453),(1458,1080983767806246939),(1461,4722803382617142419488),(1464,130304678666394),(1467,16912490593),(1472,932341341543014539),(1475,576527279267217440),(1476,131955220553809),(1477,2398342470550847610907),(1480,70376529748050),(1481,106115422855322),(1482,70376529748059)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c64ff84350a49 0x14ca0a3c4b30a29 0xa4c1548611109a 0x100c21b88bd0f92) (w 0x27fc15684b710de 0x40c0978589028e 0x1cac30882f7091a 0x153c33140818102)) (q (w 0x20632b80810207 0x1dca097c9630c21 0x9fc0a941318262 0xbdc09887f311f2) (w 0x2c82098c12f0c22 0x4bc09887890742 0xfa097c61105ee 0xa244288035009e))) (q (q (w 0x1cac09780808263 0x1b8c2a586a08103 0x51e4138652825f 0x1e220a9c2f713e9) (w 0x54c04084e306b2 0x44c08685268103 0x299c404812e82a7 0x204404844a82d3)) (q (w 0x202436d418994ce 0xab6533869f0a96 0xb46533834f0e55 0xf941f482f711f5) (w 0x14f2168c2d114ce 0xebe17b89c31476 0x122c21780ff0979 0x7dc2f080e5055a)))) (q (q (q (w 0x238c298845d08fa 0x19141b380870ffe 0xb44195833f0bba 0xc0c0b4818904e2) (w 0x20e422a83af0cca 0xca41188321103e 0xd3c17b86110102 0x2294156416994ce)) (q (w 0xcfc0c48169128e 0x20e422a83af0cca 0x2041948321103e 0x299c1a782f70c22) (w 0x4ec0e341698462 0xe8448441898286 0x238c1c0836085a3 0xc0c2ee845d0c8a))) (q (q (w 0x115413889470bc2 0x184417b82ad05a2 0x2042258a67067e 0xecc4c9412f825e) (w 0x101424589ce855b 0x1844156881f025e 0x299c33281690102 0x1caa040ca6706b2)) (q (w 0x299c04084c1029e 0x40e08186568103 0x1d3c59a40818102 0x53e0c28652825f) (w 0x1caa0b4c4350979 0x2040818a670f06 0xb0a040c2f70c22 0x1a04072410385b6))))) (q (q (q (q (w 0x21ec27986590f82 0x228a0c2c87d0cd6 0x145217bc515086e 0x1f4c25d4329911a) (w 0xca425d8181091a 0x2721d7c2f7091a 0x14cc29e836d0772 0xebc00281a503a6)) (q (w 0xca43208145147e 0x10d424682f70976 0x195204ec99d0a2a 0x1dcc29841a59532) (w 0x2760c2809c85ef 0xbcc16d870f0cb9 0x2741798a090102 0x2cbc258852c830b))) (q (q (w 0x27604e81850702 0x22520c2c46f0779 0x2882194c453054e 0x19221b6c48f0302) (w 0x19621d7c4c50c4e 0xcec16343b98792 0x5dc45b433b8ba2 0xf961e3865a877b)) (q (w 0x20841ef85750a65 0x10c428a43e983f6 0xfcc16d8af4885f 0x15842e880c70192) (w 0x10bc02587250863 0x287c27c86531012 0x38c040853b045e 0x1c941238430886f)))) (q (q (q (w 0xcac329843f0096 0x14ec11988d1143e 0x14c420283c90772 0x37c4f081510902) (w 0x14cc5b8807901c6 0xfa41f2808103f6 0xe2c13b85b887d3 0x20cc11b8645071a)) (q (w 0xc0c138863b10ae 0x7fe06b81fe8863 0x206a21fc1b10445 0x14e2225c3cd01b2) (w 0x26f43be4455901e 0x54037447b94fe 0xcc6198806a802b 0x120622f85410c7d))) (q (q (w 0xf62245c91b0b11 0xf2c4b4448f85c2 0x134c22e864e8943 0x11ee06a847a8963) (w 0x12ce58989ad1311 0x24ea22ac27108a9 0xc0c55944e38dfa 0x145e47481648a1f)) (q (w 0x71c011810d0f79 0x1d5c3928561018e 0xd142df452590ae 0x1d2c325452b8682) (w 0x150c1cc870e8a5f 0x15d60ee88648733 0xde22eec4d510c1 0x10ba2f0c37714b6)))))) (q (q (q (q (q (w 0x20442b45e786aa 0x1b941c786768bd7 0x1b0404386908c0b 0xa2c0948acc8c23) (w 0x1dcc4b387d08c53 0x2cda178c2f10f82 0x5c039462b850e 0x2ccc08387408c7f)) (q (w 0x192e06a881c8c83 0x193e14384930df1 0x19ae1db80d507dd 0x49e09384950fc9) (w 0x1bc03882651009 0xd441ab897084cb 0xf061e083d686af 0x72a340cb890cb9))) (q (q (w 0x26bc21d822f04c6 0x191a0e5c197033e 0x2af41f4464785c2 0xdac28443e99256) (w 0x1ac406686ae8a13 0x1b2237ec6ab0d6a 0xc8428947158f3e 0x1cfe2ad852a8e57)) (q (w 0x194c32e84cb0315 0x2844d089628997 0xecc0fd89f68e9f 0x1b0c4fd86be8eb7) (w 0x1e1455286e48d87 0x1d9604087248ebf 0x131e26383030d85 0x1a622bec12b0af9)))) (q (q (q (w 0x1acc33786b91052 0x1bac0bb86a88efb 0xd3e1a789628f07 0x4ae09587c313dd) (w 0xf2401547878a76 0x2e0407881ca8f13 0x3923cdc789024a 0x49402780e709d6)) (q (w 0x12cc07a479f832e 0x2b5c0018197033e 0x67c3cd879f0967 0x65c259479b832e) (w 0x16403744b3833e 0x72202cc0db0622 0x16417a880907c6 0x2dc400d84350976))) (q (q (w 0x27b45128181135e 0x12cc09288470dfe 0x65c0ce819f15ae 0x6e3cd80030a76) (w 0x65c0cf80f11495 0x1be4a18b4480b3 0xf1c5b240db833e 0x276c06381770056)) (q (w 0xc462bf86530096 0x15421883c70d35 0xc4435286a90d42 0x1c2c2c285ad0efa) (w 0x144202ac6530102 0x3241e98b1506b2 0x161202ac19f00aa 0x280c50a86690db2))))) (q (q (q (q (w 0x206406480790ca6 0x104c3c3805503da 0x65c0cf80f5135e 0x48406f879b0006) (w 0x6c02c80db074e 0x39456b806e8037 0x1aea02ac197033e 0xaa02cc6cf107e)) (q (w 0x1364085406f9582 0x486423802a81b7 0x3245c3406f80de 0x14cc1c0854915c6) (w 0xc2a0f6cac314ee 0xc4631084d106d2 0x7b4069c20501a5 0x8165c483c083db))) (q (q (w 0x22621b4c1990011 0xac415588731712 0x3bc0b88549045a 0x61c549816b01e2) (w 0x34c22e8ac301ca 0x18a410243a783da 0x66c02f84030702 0x3242a483a70906)) (q (w 0x61c1b480f102e2 0x3945718a9301de 0x7b4069845d1586 0x29d406981870cc6) (w 0x2ba439240d38cce 0x3243b88910830f 0x816193830c83db 0xc36069878b0e49)))) (q (q (q (w 0xf2c30e85910cd1 0x29d40f681d50406 0x1b92193c17f0442 0xb0c3d481c70886) (w 0xb6c400807d0816 0x1a5c33f86dd0832 0x150c30a84b90976 0xc9c39383bf0dde)) (q (w 0x5543f1804501e2 0x88453a820303aa 0x1d5c30385cf061a 0x15dc2bc857b0ac2) (w 0x71e0bf806f0a76 0x14ec3f180450fb9 0x7b410186510caa 0x71c0bf806f0442))) (q (q (w 0x7b629886d2838f 0x14e20e3c1c70cb9 0x5c40b38aad0546 0x100c06986670f1a) (w 0x6c40cd8a9f0442 0x14ec078831f036a 0x29e2069c65d038e 0xac069c0d3038e)) (q (w 0x194c4c8818a82cf 0x62a0e3c5290cba 0x194c0e3865d16ee 0xd6428a41c781a6) (w 0x124c28588848407 0x3c402642a38142 0x34c29e404d8936 0x1ba186c49b157e))))))) (q (q (q (q (q (q (w 0x1204358431f8772 0x29ec18686b30d72 0x5fc53a822103aa 0x39c26981b501ca) (w 0xb5a0bfc06d153e 0x1b2153c2d9054e 0x194c0c5865d0f22 0x36432e417f82fe)) (q (w 0x5fc2a680e7113e 0xfdc2d28b42864f 0x1e9c0ea84d30dce 0x1cc432982211492) (w 0x1b7c07380ff01da 0xc9c3598691119a 0x88406b820e864f 0x38407380ff113e))) (q (q (w 0xc9c0bf83bf01be 0x5fa06bc17f0b8e 0xdcc54d420f8b8e 0x1c2429e8327892e) (w 0xda610780d70cb2 0x29d407284f3133d 0x35c1b48a7b06e7 0x198c2a08669041e)) (q (w 0x14fc33340d782fe 0x35a107c66902ff 0x1f7432840d793ea 0x3d441d887e86d3) (w 0xf063c5806c874f 0x1da2209c5490cb9 0x1d9c3ac83ef04b2 0x35c32c425985e6)))) (q (q (q (w 0x35c1dc816681af 0x1b4561837281af 0x29ec18686ad0a9a 0x35c0f9806f0cc6) (w 0x134c38a83ae861b 0x124c0cf84bf0d9e 0x62c11086ad14d6 0x35c037853d03e6)) (q (w 0xd6a1b9c30d0ca6 0x2e4c00788b90572 0x3fc41d80f502a2 0x1ab415cca6b0fb2) (w 0x35c0f9822100de 0x153415c86b2875f 0xdcc3c68221075e 0x35c03781f3061a))) (q (q (w 0x67c3c981ca8573 0x7bc02a41cb8442 0x1bc1e08a6b0396 0xefc329818b0d5a) (w 0x35c42a80d70572 0xee42e3806c8397 0x72e0e587910396 0x35c29489ed00a9)) (q (w 0x5fc03640558396 0x35c2c9866900aa 0x83c03640558396 0x35c18f805482ff) (w 0x35e48d863e80ab 0x1c1a0e5c3a90941 0x239c29541ef868e 0x8bc27882f6841f))))) (q (q (q (q (w 0xae61a383d48443 0x240217bc34707b1 0x3bc329430d847a 0xfb4195871c863f) (w 0xf6246803c8657 0x13421b9c495112d 0x8c424243af89ce 0xf0624d89c6877f)) (q (w 0x248a1d4c3a91325 0x153c57844858a8a 0x12ce1e387588943 0x2247c54d091d) (w 0xad404740018a92 0x22e1e5808a811f 0x4c214ac4890529 0xf2412c41318936))) (q (q (w 0xad62a085ae84b3 0x18aa25cc49b0f59 0xd641ab44bf8926 0xbb624682ec86af) (w 0x129a1cfc54f073d 0x23dc2be44a78aa2 0x140e2a885028a17 0x87227bc54b09ed)) (q (w 0x2109c2130102 0xf2c098400189fe 0x14462a387ae8263 0x17722a0c4891181) (w 0x15142ba453f8a7e 0x136001804c8a8b 0xb4223cc54d08f1 0xf2415142d1878e)))) (q (q (q (w 0x1ae055806a8547 0x278a055c2ab0a65 0x34c39741df83be 0x104e333841300da) (w 0xf1c03683a1043d 0x5fa036c6670826 0x104a0bfc413078e 0x207c52c40d981b2)) (q (w 0xf1c47d82f50642 0x29c444f421f8966 0x2b8c10f82f581ca 0x15415e876b07da) (w 0x1b420983c702fe 0x2bd41c4406d81b2 0xe2621f80e482ff 0xb143ca82250ec1))) (q (q (w 0xe22112c0d901c6 0x89611280d90e9a 0x290417a80d900f5 0x227a03dc22501b2) (w 0xb160ad822501b2 0x29c420981ff14dd 0x78432a41ff81b2 0x89414086510cb6)) (q (w 0x194c0ff806d00f6 0x2b8c334406d858a 0x19a203dc06d01b2 0x194c538807b0ef6) (w 0x1b603680d9058a 0x153432e407b8f22 0x280c3e640d980f6 0x36433141e1857a)))))) (q (q (q (q (q (w 0x48e09184fa81b3 0x2d3c0728a751535 0x7fe036888301fe 0x132a112c0ed01c9) (w 0x2a4c45d828180f6 0xb1407881fe858b 0x7fe03d80d90e5e 0x67c06c818b00b1)) (q (w 0x54445c838100f2 0x1edc479809901ca 0xb1407f807b032e 0x14f40b6865303fe) (w 0x7fc162807b00de 0x1edc4e980f30012 0x7cc16280ff032e 0xdc4147405983fe))) (q (q (w 0x16424e84590a16 0x23cc0cf81511172 0x5b40cb87b701ca 0x7cc03780ff0a7a) (w 0x15415e82c503fe 0x3bc05d405980f6 0x126402c8b450502 0xa04036807b01a6)) (q (w 0x2ee03d865c80df 0x1b44658b510e25 0x15415e8b890cc2 0x19a433180d90176) (w 0x62c3298a7b00b2 0x1ec0b380d90176 0x3fc0db808880ab 0x29243e9816d02d6)))) (q (q (q (w 0x32411182270006 0x156037806d00aa 0x1ec14080d30931 0x14a4334405580aa) (w 0x62a02cc06d00aa 0x16602c865d0a86 0x16432981c7162d 0x156036879100aa)) (q (w 0x169c3a383d90cb9 0x19545a1866080b3 0x5fc32c405980b2 0x444263879880db) (w 0x280c036406f9722 0x2c1a03dc5d100db 0x1f1c09340898936 0x34e02f80e48177))) (q (q (w 0x115a05dc0bb146d 0x1cec0c084bb152e 0x5ba06cc473023e 0x12da07fc7c7159e) (w 0x11c419484bb0d06 0xb405e41279402 0x1a1a04fc0a3013e 0x2aca0b3c6ab010e)) (q (w 0x20d4063416b810e 0x1f0c051416d95ca 0x14ec07f84fa8147 0x62e29d872281ff) (w 0x3920dbca730d8d 0x49c2a041c7945a 0x1b4423c86e8824f 0x55444041ff8d6e))))) (q (q (q (q (w 0x41c25b42239656 0x1ae2140c53b0976 0x12c359428f870e 0xbd62778a60858b) (w 0x1aaa04fc09f016d 0x27cc1bf40b7851e 0x278422d428f86f6 0xa24464432988a6)) (q (w 0x66407780088713 0x10fe00c80748827 0x1d222cc2e10d21 0x1ae06b801700d6) (w 0x190a238c4190819 0xb7c57f44b78eda 0x45a263c3d507b2 0x45e0e281c3004e))) (q (q (w 0x15aa09fc253027d 0x9741f941c3812a 0x804436435586aa 0x212421f87688403) (w 0x1ec3b2443f8766 0x8f41fb887880f7 0xf6c1ef80748997 0xee2ec803a8a17)) (q (w 0x223c418452986ca 0xe0432881db0a52 0xedc1f280870102 0x1da432a83b90496) (w 0x68c511424b8cae 0x7ec4e989e10a2a 0x2413383db01ca 0x92c3b48019002e)))) (q (q (q (w 0x19403841a38a16 0xf6c1ef80090346 0x5e2858769002e 0x992032c0e31269) (w 0xf7c00380650662 0x1da41db80190766 0x5e00b850b0496 0x5c100843f01c9)) (q (w 0xf1c1e4844b07be 0x76c34c4017802e 0x2e5434940198cde 0x872032c0810d12) (w 0x32c0ed87290636 0x1c62c285630b6e 0x394080c3570201 0x68e1e383c909c6))) (q (q (w 0x32c072810103e9 0x12c0b680c90346 0x11740d28a790ca6 0x1c942ec85610a66) (w 0x19404085390fbe 0xf1c00b853109a6 0xee400b805f0792 0x194c025872880cb)) (q (w 0x5aa038c0710196 0x19c433d86770606 0x1c639285d900e2 0x1a24349850f0d1d) (w 0x1c942ec84e300e2 0x14cc03284770772 0x20400b83c90a76 0x1952032c3c7034a)))))))) (q (q (q (q (q (q (q (w 0xf1c0d2808110ce 0x196032807183aa 0x32e04088b109c5 0x1af4362823d10f1) (w 0x1584399816c8203 0x12c551416b8e4a 0x5aa0b6c53b008a 0xee20b5c081078e)) (q (w 0x5b20d1c16b03c2 0x68c07289e102a2 0x14cc29884ef02d6 0x19400b83b900e2) (w 0xfe4498406580aa 0x5ae431806480e3 0x27c05e800702ad 0x27e27c823100d2))) (q (q (w 0x19406a80171461 0x68e3a5817e82af 0x8cc1f9826100e9 0x19406a82111092) (w 0x78600b853109da 0x280c040836b0b29 0xf24501851683eb 0x16142cc80e70ca6)) (q (w 0x784072816b0102 0x3542998531013e 0x8061e3801700ca 0xc4021802f08b5) (w 0x11d426680a30172 0x28c4031853b0402 0x14cc298809f03c2 0xf1c00b806501aa)))) (q (q (q (w 0x1954213865a805f 0x7540b583c70102 0x19c0ab402f805e 0xc603280e30412) (w 0x14cc15883550465 0x19406a835907e6 0xbc00b853109e2 0xd642b240438062)) (q (w 0x82c018802f01ca 0x16c2017c0650086 0xd6400b802f125a 0x2ec07484028063) (w 0x190c32b40438a76 0x18e040836b0e66 0x1f0c0e981d503fa 0x14ec076840309f6))) (q (q (w 0x3941e480430ca6 0x31a032c3c7005e 0x15403240678e66 0x10c284865280cb) (w 0x194084802f01ca 0xf1c04085850b32 0x5c02f80550792 0x40442086be8087)) (q (w 0x14c40da899880bf 0x39c031865280cb 0x8bc27c881480c7 0x18c072409f845a) (w 0x1940ea81f703fa 0x5c0188043005e 0x2ae4069404380aa 0x1b82031c043002e))))) (q (q (q (q (w 0x20432d8455172a 0x1aac5ca86b480cb 0x280c04880668147 0x3ac03c86530012) (w 0x4244e981d301ce 0xf2406980a300ca 0x134c299845d005e 0x1c942b080170a62)) (q (w 0x18e1e380630102 0xdf2032c0ed0df9 0x19e02587250ac2 0xb6c03380c90fe9) (w 0x3b4329804b0346 0x19404083c701ce 0xf241e385eb0222 0x7cc0fe80e50cb6))) (q (q (w 0xf1c017806303ee 0xc400b80431326 0x15cc082807680c7 0xa04199840307c6) (w 0x236c3f388e301ca 0x18c23787d10a82 0xf1c1e480431326 0xbc0cf8031002e)) (q (w 0x1d9419d882a8063 0x10e02582710bd6 0xbc018819f07d1 0x1b0c35e4063802e) (w 0x10bc2f584370222 0x67c031809f1012 0x5440a5807900aa 0x134c1dc853316e2)))) (q (q (q (w 0x2af4495875b03f6 0xbc01880e3129a 0xfaa00bc3c7002e 0x5c468880904ba) (w 0x14cc23e892b0eb6 0x81c29c402f83f6 0xb2456c86570eda 0x154040837714b2)) (q (w 0x54422e892b0eb6 0x52c2d581d308fa 0xfac16d81fb0a66 0x38c4a6802f0fae) (w 0x33436b4031802e 0x18e37386c10dbe 0x224a032c1770959 0x12b40314067957e))) (q (q (w 0x195c24e82bd0ff6 0x224a031c2db0102 0x189c2af80630f02 0x20403386490a72) (w 0x24ac22e853d00aa 0x13e40fd853308fa 0x253401787d707d6 0xbe018801701c6)) (q (w 0xc602a80811729 0x1e441f406389a6 0x7ec031873d03a6 0xbc02a80810702) (w 0xbc1d0865b0cca 0x10c436f402f833e 0x5dc35986e70d82 0xf52031c0810f06)))))) (q (q (q (q (q (w 0x87410d83d7027e 0x1bec2b885ad0bea 0xe5a033c1db0aee 0x27e1eb8635068a) (w 0x28e14b82a10889 0x2a3a05cc0fd0815 0x1f040b440e98926 0xfdc34641018466)) (q (w 0xa5c49741058d1e 0x23742a0413f8052 0x195a0abc48908de 0xeac38d416980aa) (w 0x8bc07483070136 0xc0c04383668137 0x42c05c865e82d7 0x14e430489eb0886))) (q (q (w 0xb3c32188b70352 0x2d5405c810a8347 0x197c29c860907ee 0x190c45b81a90cca) (w 0x68e04a82cf0346 0x7540e9810902bd 0x16142cc86530c86 0x2d20f0c0550102)) (q (w 0x1ccc1d18379040a 0x9fc0f080c91412 0x3cc04081a3051e 0x1540b480ef0ca6) (w 0x31a05ac3cb033e 0xb3c328809f150a 0x1e404a865d05b6 0xf2c14785db0022)))) (q (q (q (w 0x117444d840a8347 0xfdc0d18269088a 0x1fe43fd86650cbe 0x1d1c2b080b502e2) (w 0x14e43ef86090eca 0x5a4077865301e6 0xaf40cf80550102 0x163c57e40b58cc2)) (q (w 0x156425b836b03ce 0x31c02381a30ca2 0x16142b087470b32 0x194c0df80810eca) (w 0xb3c03c84930882 0xf2c143828f012a 0x5a402a80ef016a 0x2d60028003033e))) (q (q (w 0x196c33387190cd1 0x78602a8a088347 0x1982037c06f10ad 0x44432d865f019a) (w 0x3cc02a808110ae 0x23340cf8665016a 0x1b6c17b86c8816b 0x3bc3c480b483cf)) (q (w 0x1a2c47e86d2816b 0x1c1443a86c683e7 0x108434441f791fa 0x1d20f9c1f303ee) (w 0xf1413380d70162 0x8ca058c91b0466 0x1cc12e85130666 0xac1d382a71236))))) (q (q (q (q (w 0x3ac079800f01de 0x162006c00d0026 0x14540ac833f03aa 0x7840c882b30562) (w 0xb6c12e82331046 0x123432980550102 0x3e0018493026a 0x154040876d03e5)) (q (w 0x9fc05a865302d2 0x208c28a81e1067e 0x3c4038493045a 0xc9c0728a4b09d2) (w 0x3cc2468a49036a 0xac05a80eb001a 0x2c41bc401381de 0x8cc149851500d6))) (q (q (w 0x3c40380131236 0xc9c0728a4b09d2 0x123452484cf036a 0x3cc075800d0926) (w 0x2d400180050056 0xaa41e1400d81de 0x201c1f883eb01aa 0x1ed41d789830142)) (q (w 0x2c541ac8a53099e 0x3e1e480f3000a 0x201a009c0ef0ed9 0x3c1e483eb00b6) (w 0x13d45254059816a 0x8cc3a7851309d2 0x16e17582ef1012 0xe8c4f882cf0439)))) (q (q (q (w 0x16dc02d80590742 0x3cc00781690b0a 0x4c05a80550102 0x2c641ce401382d2) (w 0x2c443dc87f7013a 0x2d40078013091a 0x340798055057a 0x124c1e58b0c801b)) (q (w 0x14c44a6820c801f 0xa2c01a84568027 0x15439940598926 0x1ae0cf89f080b7) (w 0x1ce1f78b1d07d9 0x20dc30084db00e1 0x1c613982710ab2 0x128c2528b0b0bf1))) (q (q (w 0x2c608683fa813b 0x216206bc3c70055 0xeb456340eb897e 0x566150846a826b) (w 0x1f420c8c2e10731 0x14340c241b58472 0x7ce472852a830b 0x7de23c82e1121d)) (q (w 0x14ec0b782cd08b5 0x12040d6886a8403 0x20f2c97503ca 0x2cca102c0ef01e2) (w 0xedc3254185830a 0x8260ea8536840f 0x83648682fd0991 0x940a084a30a4d))))))) (q (q (q (q (q (q (w 0x1664546816513d6 0xa6c29c86090b0a 0x1202108c3f716a6 0x1d2c301421d89aa) (w 0x8e61db83ec8463 0x1de2125c3f70879 0xf62130c383070a 0x5c09942658a92)) (q (w 0x87c09741338742 0x4be1d0801704b2 0x2ca2040c0550101 0xbcc16a421f8742) (w 0x2afc3294259891a 0x9c450e8b5284cf 0x87435142818102 0x4ca153c6a90d42))) (q (q (w 0x20443341338766 0x6ec2cd84de8553 0x86604082190372 0x7c03085670081) (w 0x148c4db82ff0282 0x236432180a9014e 0x15bc2d681eb071e 0x215c322870b0c7a)) (q (w 0x1fc392856113ae 0x9ac1b2401f8102 0x1b941c7807f003e 0x215c32286770d7e) (w 0x1dfc33440418102 0x194400b83c70cb6 0xf1c39986570082 0x9bc1b24041802e)))) (q (q (q (w 0x1ac41c7807f003e 0x10435c86ab0cde 0x195c39988570c8a 0x20400b83c70792) (w 0x2a414e83648083 0x215c00f856f0c8a 0xe3c03f81eb0e16 0x195c39983e50102)) (q (w 0x67c0d2401f8ca2 0x219c34b4061878e 0x195c00f819f13e2 0x7e0408061002e) (w 0x3fa030c08110a5 0x13d458a407f823e 0x196c3bf8650814f 0x62c3af86570cc2))) (q (q (w 0x11454080e50ca6 0x127c16d82bb02fe 0x1c942e885eb0c8a 0x20400b83c9078e) (w 0x1f8c0a480bc8153 0x1da05ec53b02de 0x2f4072400b8016 0x1dc036865280ef)) (q (w 0x174405480690016 0x199420288d50e4a 0x8bc1ee82db0a76 0xf244498939014e) (w 0xf1c1f1822707c2 0x1ec329406d8102 0x104034800b00ee 0xb6c1e3806d1156))))) (q (q (q (q (w 0x224c49c80a707ba 0xf8c11383e10792 0x1c942e887c48017 0x295c50183b90102) (w 0x39406c84730ca6 0xb6c1e3853b0016 0xf244498939014e 0x12d428a400b87c2)) (q (w 0xf841e488930016 0xf8407981c88017 0x97c443825f07c6 0x2e00587bb0406) (w 0x1b7c37584310d81 0x20438f40418102 0x19a426a8b9080d3 0x196c04083030cce))) (q (q (w 0x5c00583c70cca 0x21c0ee88668017 0x15433486570cb6 0x195404083c7002e) (w 0x1de0408b9080db 0x2e005819f00d9 0x1b6042827306cd 0x199203dc41314f1)) (q (w 0x134433240a78336 0x2f61ff86648153 0x199206cc4c10809 0x13b4332414989ce) (w 0x66e040850482ff 0x19920d2c0810a0d 0xc2433241c9860e 0x89e04084ac83d7)))) (q (q (q (w 0x12aa12fc0810951 0x20428f426b8102 0x9ce04083d684df 0x199214ec0810a41) (w 0x684332419f833e 0x86e040821a8343 0x100a159c081095d 0x20441742c98982)) (q (w 0xb3e4128664859b 0x1992175c4fd0cc9 0x2042f242ef9102 0xbde1df866485e7) (w 0x1c2a17fc0810c75 0x20438643078102 0xc6e04085848613 0x215a193c0810c91))) (q (q (w 0x20439243318102 0xcee04085388667 0x19921aac08110d1 0x20444543578c42) (w 0xdf6260890886cb 0x19921c7c4c111f1 0x204326430b8616 0xe6626088e2872f)) (q (w 0x19921cec9c30cc9 0x20431243a7924a 0xece26089548757 0x29b21dfc0810e25) (w 0x130452543c38102 0xf5e040893087ab 0x1c3a1ecc0811431 0x130451143db8102)))))) (q (q (q (q (q (w 0xf7e260899887bb 0x2b721f0c94b0cc9 0x20450b43e38102 0xfa6040864287cb) (w 0x19921f8cb2b0cc9 0x13045a243fb8b12 0x6ae0d5866487ff 0x27aa201c08116a9)) (q (w 0x2045b544058102 0x1086040851c8817 0x160a213c0811019 0x2041dd442f8102) (w 0x10de3d386648777 0xa1221fc0810ad1 0x130404742858982 0xea626083a8811f))) (q (q (w 0x23201bc081006d 0x1304045408d8982 0x4f609e86648117 0xab2221c4c10eb9) (w 0x2041f342ad8982 0x112e040883e87cf 0xb42191c4c10645 0x20445b42d18982)) (q (w 0x115e569866488ab 0x19921d7c3af0cc9 0x204292446b92b2 0x10c6040843088ef) (w 0x2d4a23ec0810eed 0x204297449d8102 0xae604082b88953 0x1992196c0810659)))) (q (q (q (w 0x130437e43118622 0x72e26081ca8957 0x77a195c4c10655 0x130414741df8102) (w 0x88e1118664851f 0x1992065c4c10195 0x20425b42f585ea 0x12be040886a895b)) (q (w 0x1eaa031c4c100c5 0x2040c344b58102 0x12de04084c6830f 0x19a04fc081013d) (w 0x1ac33240678102 0x122e245866480d7 0x79a263c08115bd 0x2041de41e78102))) (q (q (w 0x1304040806e877b 0x196040806480df 0x1ed2038c08100e1 0x25c33244c18982) (w 0x26e04d8664812f 0x1cda0f2c08103c9 0x20410844cd8102 0x20604082308423)) (q (w 0x1a4200fc01f0cc9 0xfdc55a42318bda 0x136e183863c89a3 0x2c1226fc3e90cad) (w 0x1b12271c33b07ee 0x9ba273c6bb068e 0xf0c33a44e983ba 0xf0c34644ed8cee))))) (q (q (q (q (w 0x6bc03b44ef8d1e 0x6be18d85631686 0x2b2a278c41b1519 0x7541f444f585ca) (w 0xddc190838e89f3 0x31c012884489f7 0x9341308553010a 0x17642b08abb059a)) (q (w 0xbf405444fd8666 0x47608e80888a0b 0x5dc2d9855f04d5 0x23d43a2426b8942) (w 0xf8623783e10292 0xc06180831d07ad 0x95612a823b0811 0x1b42283c30312dd))) (q (q (w 0xa9c353450996c2 0x23540c1891e854f 0x27c440186a88307 0x136e26d87fc8a17) (w 0x228bc45f09c5 0xef4342451d81de 0x1e3c378451f8d22 0x142c4f886848a43)) (q (w 0x111409d8a1c8a17 0x149625686568a47 0x149e53488a90959 0x12bc1f4831d09c1) (w 0xc9a26dc48109b6 0x5c24c44e18c0e 0xf2409983ea8a53 0x14be0ed885e8267)))) (q (q (q (w 0x2229cc17713b5 0x21406345418342 0xe8c1f945438092 0xdc61b885328a8f) (w 0x14541f984391379 0x197221cc01f06b2 0x39c015454985f2 0x7c06a84388a97)) (q (w 0xd6428a810715b6 0x115a083c54b0016 0xb8c1b24439873a 0xd962e586ea85c7) (w 0x107c204824f0335 0x98c4bf818c8813 0xfec39e848b0802 0x52411183110c46))) (q (q (w 0x55c46d418d8a76 0x98e0fd81d282af 0xd9c01088e50b71 0xd0c41b83e306c2) (w 0x992010c3030692 0x133435b4265868e 0xd9e078802a8623 0x1f7220fc57f0635)) (q (w 0x15840b8810902da 0x1f419983e9085e 0x93c040416d83b6 0x1b721e8c3d104c2) (w 0x1af41e680170862 0x20da22bc6d50d5e 0x49a2a5c3450682 0xaa4348412782ae))))))))) (q (q (q (q (q (q (q (q (w 0x10120abca0d0462 0xcec3b787bf16be 0x153e1fb86de8a9b 0x15462ad852b1335) (w 0x1ce1d88af900e5 0xd960ea81dd06c9 0x2ad2039c0d500e5 0x194a1d8c27111be)) (q (w 0x5c335455f858a 0x159e00b881c8acb 0x81a2b4c3cb0c9d 0x125405d4207802e) (w 0x4ce24b81328177 0x6a407e81430b3d 0x195c1de81bd0b02 0xdac19e8069044e))) (q (q (w 0xb5411a82db0142 0xbf4144849705b2 0x177c183861b0066 0x1543998663064e) (w 0x13432981c90126 0x142c0de40698796 0x133c053801308fe 0xcc43ab8069082a)) (q (w 0xdbc019819f0cc6 0x194c02a80930e66 0x63a026c3cb009a 0xf2c019804d091a) (w 0x1712026c1c90512 0x177c3ab833d0b02 0x202c32983270662 0x6cc30582410712)))) (q (q (q (w 0xbf41bd819f0356 0xf411a87c1006a 0x13c1e5837f0392 0xd6144848d04ae) (w 0x194432a841f0fb9 0x7040b0403d8e66 0xdc32e40698426 0x123400181710202)) (q (w 0x166403480c681fb 0x1d9418d85610b6e 0x58632a80550203 0x195c329819f01fa) (w 0x228401e83a31412 0x95c022804f006a 0x67c02a848d0f82 0xa241bd837f0392))) (q (q (w 0xe8c39a40358796 0x292421f40fd8e66 0x95c24b84cf0cba 0x67c144837f006a) (w 0x67c0b0418f8796 0x114027876d0ca6 0x5a407e8035031e 0x1541e5828906f6)) (q (w 0xf6022803c806b 0x3f412b849b0a4d 0xdfc0e480a100aa 0x5a41d1806b1016) (w 0xa241bd80350742 0xd41d1803d0796 0x67c02a828906f6 0x96c10140358796))))) (q (q (q (q (w 0x2841d0835b05d6 0x67c00380930bc2 0x1be424b8401045e 0xcc2b483cb0512) (w 0x1a2a01ec035009a 0xebc21f86cb096a 0x1004329803d078a 0x1be424684970936)) (q (w 0xa24116822f0ad2 0x24c2f0803300f2 0x67c01a804d000e 0xad4347403d8796) (w 0x1ae34286910d2e 0xa7435484a10dd5 0x7142d085ad0c7a 0x194c05484d300d6))) (q (q (w 0x21440988401091a 0x1e44a782af00b2 0x17841c08733005a 0xf43ea850b000e) (w 0x67c02a804d0512 0xb601a80930796 0x8cc1ab88cd0801 0x24c2f0803d005a)) (q (w 0x67c01a804d000e 0xe7c34e402d8796 0x16843a385ad04e6 0x198c03581c50b4e) (w 0x202c1c0873300f2 0x6ac02a87d50a16 0xb6c01c80f10ca6 0xcc016849705aa)))) (q (q (q (w 0x24c2f0803d0512 0x1341e5819f000e 0x13343454059806a 0x21f42e98661096a) (w 0xabc119832f00b2 0xb5432982db0dee 0xb424b81ab01e2 0x1ccc01e87d51016)) (q (w 0x24c019804d0bc2 0x67c01a80790072 0x15414480070796 0x282423d8732805b) (w 0xe62468984806b 0xe432b81bd0cc5 0x137a01ec0550a16 0x194c24d875502e2))) (q (q (w 0x1ccc02a850b007a 0x13c292403d80aa 0x154285805b0072 0x125c3a982d4809b) (w 0x1a8408785170d3e 0xdac0de86850d52 0x10ba02cc0550a16 0x13b4277806b80fa)) (q (w 0x22207ec2350212 0x3f401f884f04f2 0xa241e583c101e2 0xfe01680e900aa) (w 0x194c02c84ad0d45 0xb414483cb007e 0x154285805b0072 0xe601e804d01d2)))))) (q (q (q (q (q (w 0xa2400383cb051d 0xe4049803d805a 0xb201cc02d0116 0x6c4009403f8116) (w 0xc9404980550a62 0xfc01c8377071e 0xf414483cb005a 0x1be424b83b28027)) (q (w 0xf401980130ee6 0xa2400380030796 0x1e01f8039005a 0x195c27783d90ca1) (w 0x3c40b882c9097e 0x8d4049875500b6 0x13c24d83c104ae 0x154016803f000e))) (q (q (w 0x22003c2890796 0x4e00383cb1612 0xb628a84191519 0x23941a283410b75) (w 0xcec2e783db0c6a 0x22019c3070bea 0x35c077819d0036 0xe60aa836c8037)) (q (w 0xf613885231569 0x58a01fc4e11519 0x3bc329804b0eda 0x13619d876f0772) (w 0x1a7c351879d0d4d 0xcec304804d144e 0x13607983b900aa 0x106432c8a950cbd)))) (q (q (q (w 0x280c0b1404f897a 0x13c044c17100b3 0x1341e4800b0a76 0x3cc19d86090ede) (w 0x6ec2ab404d863e 0x26d41f4845503d2 0x1d2027c3070b5a 0x13042fb801f01aa)) (q (w 0x3cc58a835901de 0x7e026800500aa 0x13632a80ad0cb5 0x22203ac19f003d) (w 0x2261e4831b0b32 0x16618d859900b1 0x1f3c206408b8792 0x12f406bc419007e))) (q (q (w 0x115c044808b06d6 0xcec3048ac90246 0xc02a80750592 0xf2400583c70a76) (w 0x7e18f80f3003e 0x241b983f5081d 0x134c28240758342 0x112a044c70711fe)) (q (w 0x844271408b8702 0x14ac042855a81d3 0xf6c1df80c7070a 0xbfa042c3330ac2) (w 0x8f41cb83030a96 0x48e11e83e281fb 0x74a098c53b1605 0x1fa0a6c145029a))))) (q (q (q (q (w 0xe0427b407f945a 0xb0c14c83da82c3 0x63e19985d105ba 0x6ae34d80870d09) (w 0x93c0d8c55304c1 0x6ce2a1835f0582 0x11a20e2c3870a7d 0x2484364413b8276)) (q (w 0x9bc0ee869c8393 0xaa20e2c4d5038a 0x11d417741e983ba 0x84e4ed831a8423) (w 0xa424e422782ee 0x3e40af422f804e 0x93e19c88e68483 0x21c18781dd0075))) (q (q (w 0x95e1fa88908077 0x12ea12dc08703d1 0x584166414d829a 0x9e61d6867282c3) (w 0xa264e684fd1085 0x982089c1130aa5 0x266c12685070b0e 0xccc16683bf0bc6)) (q (w 0xad62388aaa855f 0xe4416f822b0609 0xefc2ef85cf11ca 0x8ae193833b059a) (w 0x48a182c681077d 0x183402480c70052 0x173c47282df11fe 0xb341df857f0bbe)))) (q (q (q (w 0x8f418d83270676 0xcbe38186ba861f 0x109c422827b018d 0xd5e19985d90ac2) (w 0x8065168acf0401 0x14c20980e70e01 0xb241e6837301de 0x199a029c02b06ce)) (q (w 0x14c340835b899a 0x23942f840538cba 0xd7e52782e1047a 0xdbe1a3889d0db6) (w 0xdfe19985d108f2 0xdfc1b7830f0dad 0x144a1b7c3330ba2 0x246c07284e51506))) (q (q (w 0x14c5238283164a 0xd9c16483cd0056 0x39c0e383d48507 0xdcc02982c90826) (w 0xa0c16483cd0056 0xd1c144405386ce 0xa0e314807a838f 0xd9c1648a4700a6)) (q (w 0x47c10043738056 0x14c1b982830a76 0x14e01583670592 0x47e1a380cd0dc5) (w 0x80634387db061d 0xa0e3338347061d 0x95418088ef0ef1 0xfdc05184130572))))))) (q (q (q (q (q (q (w 0x1ac418880e50d6e 0xac073865f0506 0xcc430783070bea 0xd9c02983270c0e) (w 0x95623885148147 0xa0e19386070569 0x65619f83350329 0xb3444483010b71)) (q (w 0x241fb801d032a 0xa0c11e823b0d62 0x28c07281990cbe 0x183c01580e701de) (w 0xd9c02983310222 0xa0e1b3865e8147 0x8f4502884b0819 0x110c27442b58a76))) (q (q (w 0xa0c10082b50d32 0x11740a584eb008a 0x18f451589dd0cd2 0x181c19985d1060e) (w 0x28c0c08367064e 0x10640c543018056 0x8f415a840d008a 0x25141df418b8302)) (q (w 0xf0c54681950832 0xa0c0c586b107ee 0x14ec05181810602 0x44419985d10056) (w 0x14c19386070662 0x109c39f43018cba 0x34c36e4311855e 0x21c1798381070e)))) (q (q (q (w 0x1e141c3803a85e7 0xd1c36d8515133a 0x1a3407282f3067e 0xee34f86bd0f2e) (w 0xcc4088811f09cd 0x5c42808454823f 0x281c2ff806f151a 0x14ec06987b10a12)) (q (w 0xb341c083270c0e 0xac073803b023e 0xd9c18083cb093e 0x17fc205411f80a6) (w 0x6541fb81050d7e 0x44419f8255133a 0x65619386070662 0x34c20c8a8d0bfd))) (q (q (w 0x65416683811556 0xc9c30380e5023e 0x39c18083cb0076 0xd9c029849f0056) (w 0xc442ec82768077 0x1b5434680870666 0x14c1b386bd0f2e 0x34e18083cb057a)) (q (w 0xfc35f89e70dc5 0xb2c2c682d30832 0x27740a584eb008a 0xac0c083cb1456) (w 0x14c1b383330ac2 0x52e066868e823f 0x19dc20586f30bfd 0x2b9c26141958a76))))) (q (q (q (q (w 0x2c8c0ca83f7151a 0xccc2ec83030296 0xc9c30383310222 0x10641a9861e8297) (w 0x52c35f8a8d005a 0x14ec1938607023e 0xec0c083cb00a6 0xb6069802b0602)) (q (w 0xe040ea81dd03d9 0x130c22582a909a6 0xcc4181832f0222 0x1a7434587150d76) (w 0xd9c18083cb005a 0x6c4ee402d80a6 0xf341b681fb02aa 0x12ea00dc02b0242))) (q (q (w 0x46c0b782cb0072 0x14ec00d81210302 0x33435d401b8056 0xf0c11e86ad0796) (w 0xd9c00d802c8073 0x1abc23c86d68037 0x82c3f785fa805b 0xe0433a83d50832)) (q (w 0x1b6c527816d0a2a 0x1a7c35786d70d1a 0x38c183861b0bea 0x93c0f98a4e8077) (w 0x1adc1708339019b 0x174418385f5113a 0x1452069c3470666 0xd1c01d80d301ae)))) (q (q (q (w 0x6c1938607067e 0x1aca01dc05306ce 0x181c18786b109e2 0x1ac206bc02d064e) (w 0x198c262848f07ee 0x35c0ff8a9f09a6 0xc1c2fa803b005a 0x14c00d83310222)) (q (w 0xee051802b06ce 0x19d4170824f013d 0x17d434f86af005a 0x28e19985d1060e) (w 0x34c28a833908e1 0xc141938607067e 0x37c08d84250146 0xf3401d86630242))) (q (q (w 0xee1b3801b0056 0xc0c20582b704c1 0xd1c3ed84e70dc6 0xa2435040a3868a) (w 0xa2436040d38d7e 0x34c27880d78d46 0x34e1e583270c0e 0x2a7c06fc4d300dd)) (q (w 0x199c06f85128237 0x37e1e5833f068e 0x199a08fc2af0d79 0x37c08f80d30236) (w 0xac01d82bd0796 0x6e02983670036 0x6c36580390d91 0x14c1b383310222)))))) (q (q (q (q (q (w 0x239413a85b88037 0x293c11e86f506be 0x6e504801a8073 0x280c32b804d0b19) (w 0x250c239814c8077 0xec29d806100f2 0xccc2b080170016 0xf240788653078e)) (q (w 0x6c1e486590036 0x19b40fc89408077 0x1a6c0d5847d1286 0x18402586630a72) (w 0xc6c0788653003e 0x6c01d83b9078e 0x136094807a8077 0xc0c17f826908b6))) (q (q (w 0x14e11e8a470a76 0x2447e81710261 0x66402986c70d12 0x7c00b80e701ca) (w 0x24d203dca47078e 0x2ee1e483c70176 0x197c03d80530d35 0xb2452380bb078e)) (q (w 0x1ae2029c01b0076 0x1a1c0b3869903d2 0x5c52380bb00a6 0xb2400d83c70792) (w 0xc6441b40538076 0x9f41cb803104a6 0xa42ad82970b92 0x1840258aef140a)))) (q (q (q (w 0xccc2e884410cbe 0x196402986530076 0x132018c01b0792 0x5c1e380ff00fe) (w 0x14e40d5404d8792 0x4ac49940538c22 0x14ec030804b00a6 0xee402686530636)) (q (w 0x5c01d82c90062 0x7e00d801f078e 0x165c0d589b50ad9 0x9c25d86ed074a) (w 0x1e40b1816502e2 0x194c29d80610096 0xc6c2cc83070b5a 0x66c19f83f28063))) (q (q (w 0x110c35b89bd01aa 0x5c00583c70576 0x1764018803b8792 0x106418383330c66) (w 0x10b40c180f1048e 0xf2400b800b0a76 0x7c06c801b078e 0x6dc18182fe8063)) (q (w 0x96c347404d8d8e 0xf0c35f40538862 0x32a029c23d00a6 0x8f402680530356) (w 0x5c00f83c908ae 0x211a029c01b078e 0xf2422b80530316 0x181c19985d1003e))))) (q (q (q (q (w 0x6c1e38031064e 0x134c58a844280f7 0x1ac418183f70986 0xf1c1e480170d56) (w 0x276c0b882b480ff 0x1fc03d86530096 0xc9c2e881110c0e 0x115c19983310636)) (q (w 0x6c1e383c90062 0x10c43504031803e 0x58c03187830d36 0xc6c2cc80638096) (w 0xf2400b80f10ca6 0xc41dc801f078e 0xee4029807b8036 0x92c33040538036))) (q (q (w 0x2ec1ea805e8177 0xee400b804101c6 0xc9c3038847078e 0xcc4307823d009a) (w 0xc41dc83c908ae 0xf1c00b801f00f6 0x195a026c0530036 0x134329804b044e)) (q (w 0x7c01883b90082 0x7e00d83c7002e 0xcfc05f808b07e5 0xccc2f180c91336) (w 0x18041fc84c88063 0x1b4018823d0ab2 0x176436386b90606 0x10619881110666)))) (q (q (q (w 0xd84161838d05d1 0x17442a980710baa 0x22b2026c3330bb2 0x1c41b0838d0716) (w 0xc0c018806d046e 0x101c19985d90016 0x7c22080410cb6 0xf1c00580170792)) (q (w 0xc432d40418036 0x7c020865f047a 0x196400d83c70016 0x2112020c01b0792) (w 0x1b1c35c81b7017e 0x132029c3330bb2 0x8dc03888450182 0xccc2ec806d047a))) (q (q (w 0x106401d404d8606 0x1abc20b842d0306 0x14ec24f804d00fe 0x17641838633079e) (w 0x36419881110666 0x5c1e4804100a6 0xf1c00f8031046a 0x194a01dc01b0016)) (q (w 0x8f436a80f100c6 0xc401d83b90862 0x104029831b0b32 0x2c00b83c9003e) (w 0xf1c32d801b078e 0x29c005c0550036 0x7e08e85408037 0x39c072818101de)))))))) (q (q (q (q (q (q (w 0xcb41dd40318016 0x17f41dd403b868e 0x1a3434a87db0cc6 0x106005868b0d12) (w 0x544299852105f1 0x3942058381003e 0x1974005802b01ce 0xaa40ea81dd01de)) (q (w 0xac0188041010e 0xb9427a8218803f 0x14440d6831d0a36 0x7bc26682b90776) (w 0x1af436284e70d82 0x186c319801f0d76 0xc1c3ba85ad0bea 0xd9c00d80310bd6))) (q (q (w 0x7e015800b079a 0x1a7c353803b0d45 0x10400f869d0d36 0xd9c015801b0062) (w 0x152200dc00b079a 0xd54011855b0a56 0xe041c28223030e 0x29c08380e50816)) (q (w 0x2c00d8655010e 0x6340f486d2803f 0x41c0728087003e 0xd9c00d8655014e) (w 0x1a6a00dc65b0016 0x6e00d869d003e 0x6a00fc1dd09b5 0x67a00dc0551412)))) (q (q (q (w 0x6e00d80318016 0xd1c515822b0cd1 0x197c33380e5047a 0x1a041ae802b0016) (w 0x196400d83cb06b6 0x29c1b3801b0796 0x1974015800b01ce 0xcfc115403b9412)) (q (w 0x10dc20c86690a2a 0x39c072818b081a 0xd740158283047a 0xccc2e8800b014e) (w 0xd9c00d83270c0e 0x6c1e586590076 0x14aa005ca090cba 0x2a00dc5d1049e))) (q (q (w 0x1674154400b80aa 0x19a4015c65503ba 0x2c1e380170cae 0x1952005c03100aa) (w 0x2c452401784b6 0xee0058a7a8063 0xd2020c00b162d 0x2c48e40358016)) (q (w 0x14e03087ea809b 0x244a031c10f02bd 0x7643de406d8016 0x1c602381b90376) (w 0xef40de81770202 0x195433380f10ca6 0x1ee32b80310cc6 0x17cc21780b10901))))) (q (q (q (q (w 0x196433481dd087a 0x183c18d85b7010e 0x101c29486610bd6 0x1b43318a090cce) (w 0x1fe018807b0caa 0x194c33080430cb1 0x1954043806d00fe 0x282403d40438cb6)) (q (w 0x2c039873280ff 0x10c03d807f0117 0xe5413940438cae 0xc944ec40b185ba) (w 0x6142868233036a 0x194205dc00b0752 0x280c08040bf875a 0x89c03881bc8183))) (q (q (w 0x2c29e40d3877a 0x9e013816481b3 0x194a06fc04b044d 0xa5409640e38076) (w 0xa1c2378b1705e2 0x196207fc00b000e 0x7742d4410780c2 0x47629584b68237)) (q (w 0x230a090c1bb02f9 0xd2c25b41298722 0x4ae05885cd0b7e 0x1262096c13907d1) (w 0x6e409641318016 0x1b7c25381770376 0x1ba2096c31b0b32 0x89a0a5c6b701be)))) (q (q (q (w 0x1a20a6c6910c6e 0x3020a8c0c71716 0xc4329814d0eda 0x12ca060c1690262) (w 0xe84097832b1022 0x24c0c9412f8016 0xfbc1f6856b09f6 0x10c399800b0746)) (q (w 0x304064807f00da 0x2bc00a80e482ab 0xac400485330416 0xbd42b582330126) (w 0xe9c06484b30ace 0x5600587330746 0xfbc0bb82db1681 0x194c00580c90cc6))) (q (q (w 0x4f400a80350262 0x3040aa87330746 0x2c036804300fe 0x21244d1401582d2) (w 0x5403f80430396 0x23416d81328127 0x14cc22e848300ca 0x186c1d081bd03aa)) (q (w 0x24c3318169060e 0x1fc55f81cb0ca6 0x23600a806d0086 0x1c13f805104b1) (w 0x1fdc07888490016 0x3cc046842d1016 0x10c03f801500da 0x19545ad866880a3)))))) (q (q (q (q (q (w 0x3c43298663011a 0x1982028c16900a2 0x19616d80650e22 0x198c02d83a307de) (w 0x186c064812f006a 0x194c0b4800b060e 0x1fc036805101e2 0x2c03940518086)) (q (w 0x23604b84b280e7 0x194c03282450011 0x5a418381310c36 0xe8c1d380c9011a) (w 0xd4331800b000e 0x54028807b00b6 0x5603f806d0086 0x131a021c489024d))) (q (q (w 0x2112028c0610032 0xec202dc6bb130e 0x1961f385430c26 0x1a1c345868f020a) (w 0x158418385f50d12 0x2d7418f407b8666 0x1b2c35886e30002 0x2c19985610d7e)) (q (w 0xde005803680ff 0x266c023824d0361 0xb3419985e3030e 0xc3c355408d877e) (w 0x3bc329808d0d7a 0xccc2ec80a3006e 0xcbc02d4037802a 0xccc2ec807f006e)))) (q (q (q (w 0x541648043002a 0x10c2f5860f00f6 0x127c28c80150592 0xb2453d8284806f) (w 0x1aa02dc00b002a 0x804346406b83b6 0x19da03fc68b00f7 0x184025807d0f7e)) (q (w 0x142046c31b0b32 0x204c04686b11416 0x2c00a805b00fe 0x1b8c0d789b880a3) (w 0xa4400180010aa6 0x1e4041810106f6 0x23600580610096 0x43c1fb87cb09c5))) (q (q (w 0x189c04686b10d5e 0x2c41c82fd064e 0x1b2c24387be811b 0xeb40208653011a) (w 0x1fc18d859900a2 0x5401b83a900b6 0x12740a98444806f 0xb6c05183be80a3)) (q (w 0x183c028826905aa 0x17ac21380450bb2 0x21c0c3833307ee 0x5436286db0dc6) (w 0x146005848d093e 0xb5403fc2db0999 0x12343f682ed0526 0x196a046c00b0006))))) (q (q (q (q (w 0x158404680450e5a 0x5402880010eca 0x195402d80370a32 0x19f2028c65d0016) (w 0x1f840b883ad07b2 0x39c51580e50f46 0x127422283a508ba 0x23c41bd408d8dc6)) (q (w 0x24e005807900fa 0x11416c8235081d 0x12341348093018e 0xc9c30383330ac2) (w 0x17ac307808d0016 0x5436d86e307ee 0x100c11f408d891a 0xe6c086833d0452))) (q (q (w 0x17bc2ab85c305fa 0x1f458785a306f2 0x2c1c0835d00f2 0x155c08984488127) (w 0x24c23b81d90c32 0xa7c0b081b90376 0x146426683470572 0xc1c2fa82bd093e)) (q (w 0x24e33083330bc6 0xae416d838100b9 0x12340498269099a 0x2c18385f5000e) (w 0x17604685eb0c1e 0x142046c00b0a39 0xdc02d865500ba 0x1f41068672806f)))) (q (q (q (w 0x11b202ec00b00f2 0x12740ec829b0c2e 0x43c2638a631662 0x127c28c80410ca6) (w 0x31c2f5860f0d96 0x189c02e83330ac2 0x14401b8715064e 0xde00a805b0caa)) (q (w 0xdc028c00b087d 0x8f4010405b802a 0x1ab418188ff0043 0x16c35d86d10d92) (w 0xccc2ec85e30ba2 0x21c1ab405d802a 0x16ea049c2bd0d8a 0x9a427a816b01a2))) (q (q (w 0x4417281b909ae 0x35c08f84a70e0e 0xd1c15c82db053e 0x18cc2fa8001099a) (w 0xaf419985d9060e 0x24e00a80930016 0x112c0b5829904f5 0x1aec1978187012f)) (q (w 0x17415e84930126 0xdc28c83330bb2 0x1aca02ec6550882 0x5418385f506de) (w 0x34c04686528127 0x199c1ae84410126 0x5432a803700ba 0x127)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1035949969079476321),(3,14698537099),(5,223),(6,16711803015),(7,1058466322915647623),(8,8781650092566125297799),(9,1058466873409659014),(10,136354945564858),(11,102262970736705),(12,7600923335263932358715),(13,15827743313340287017036),(15,309521281802300121991927521312),(16,856755456956051008192097493071),(19,1360112927801196555),(21,119859250700353),(22,72544035606949261717733408),(23,139103321940141),(24,1974503),(25,2515258978424211272546597380292636),(26,16174809121),(27,5132063720829403803794824950718496),(28,58492806419149500363113848313622364192),(29,1925295),(30,896300930824261719805154148362),(31,63229100097639),(32,1974447),(33,9335137998015014060238),(38,1974507),(39,14315236417676849315872),(40,136355549855841),(41,126998894870554),(42,193),(43,13577312604388663763017),(44,13824819247),(45,5132063715690288451751301911945248),(46,42041865986179196448520395164175835168),(47,7261716727097430491967127309467727),(48,43433863675930),(49,1360145915297792047),(50,492787359134409621021365708476428195586080),(51,710606902395427608525661249562),(52,6491118808599484406086204083363854),(53,35738087669789),(54,1925351),(55,1053968771272573043),(56,36572404394824131464781839),(57,15101190301),(58,886436100600696744186290692166),(59,7785570386),(61,5030607101831132334775733154431008),(63,114907086069792),(64,481935193277063238),(66,436899197002973198),(68,7627032830268672713277070407041103),(69,123708951232545),(70,126455582236769),(71,1067475172176011379),(73,344406966158779973679501618341043065331744),(75,856689267713916684896395542543),(77,581898015011997952937150177394),(78,20771641892937597656682705808196436000),(79,123323420545413216026755101),(80,123709286916303),(83,1482866),(84,134155586912370),(85,1139531665762771132),(86,4612095881731566329888),(88,12987070831176561827872),(89,14631256091),(90,13893066887),(91,9298140911124588765262),(92,1612345298024603689),(93,5132063720829920506301818831323251),(94,129208120270962),(95,139103053766684),(101,70730204155719028157448218),(102,7140235158587364096580991509381152),(103,1008926176184057889),(108,238),(109,36574323099428564744101928),(110,222104838832168),(111,62127709102127),(113,1925166),(116,4575310503067901091882),(117,8670987648569691291822),(126,517970588506742863),(127,76473450493254741933023418),(129,1504317179809054734),(130,8634112156672665083962),(131,113252852039706),(133,481913750585434152),(136,3416435),(139,777458383419313630123531812904),(141,114852565094406981989965883),(142,123323420671523352381849632),(144,299615341828344699494072696876),(145,56630151036942),(148,2535578531972398459317551496757297),(149,123323420671536547729367072),(150,4868357697388703649699698787606560),(152,1892527),(154,9335052420824390131869),(156,11142108168688362709032),(157,33853944816841031007166504),(158,70730351792736862601855090),(159,477431043960954907),(163,8781442906089055207470),(164,139104933027954),(165,9150666037728257777711),(166,8855364999162767032367),(167,132503232192558),(168,6491118875392857350265696187318286),(171,1080969476168712304),(172,37480722275687667310362664),(176,76469022639588679740751904),(180,64),(181,1558308699096301627),(190,4132304886632685076520),(191,139104664330354),(194,1139543212648005808),(195,50031738748942),(196,1414190210337841178),(199,436892599731879950),(200,4612194978516896579613),(205,1693419988130267224),(207,1532018),(208,1204338),(209,1666470417236967539),(210,1693419988130267192),(213,981890284365807643),(217,55501069833355360575853292907055546395),(222,508942496047685664),(225,1013430325232271517),(226,7707870304558286183982522149068859),(227,4464630033127280484384),(228,1035951072483262497),(239,14020088509751536082989),(240,1835041),(242,1012672735236750103585097056288),(243,106394622747098993755029536),(244,68723839295514),(245,120410684416114),(248,8781708649256550097035),(250,131955221332015),(251,12322934001327489155086),(257,16712007905),(258,122057535725665),(259,139103322054813),(260,1139544861982818365),(263,100948885007036188344287302),(264,9335174026811630264434),(265,3221610510),(269,1441187618913452064),(270,4612231017211802509372),(271,1139534415481421978),(272,1139547609620979900),(273,1139547609687761010),(274,15503622316),(275,62126769430542),(279,58830448975883),(280,8855301948774091194429),(284,9335065933273478987933),(288,1360118426701742121),(299,1612416774937829446),(301,68725584175163),(302,16711819465),(303,1657386792527921232),(305,1139513521673158810),(306,1585333595798110240),(307,15101190190),(309,34156139369243294849949728),(311,1711436585663037500),(316,9335061429124296605724),(320,264948790447315174917818122250),(327,8191340768106445422707),(334,1711436585662906428),(337,71032878418059848691335303),(339,623996742056138868812214173756),(340,4027015194),(342,9335169526510873321587),(345,1657386792259289136),(348,1585333595798208544),(349,104581381537576552160452686),(354,1080977167783157775),(356,15436898419),(358,53332488683552),(359,8338928240844812271730),(360,626468390340871112955428175987),(369,517249969341432040698140380590894528208968),(373,9298276030116244635762),(375,1139547610761887858),(379,9335133493865563725938),(383,409872651369660486),(387,413),(388,66528238829624),(389,1099002568523808882),(390,1540347077950373967),(391,4243215061047036207136),(394,112443752373287390525800500),(397,432),(399,1105966),(401,579423041849148311052202623091),(403,420),(404,8781708649256550039720),(406,563003285842649120),(407,1008926175781453851),(408,416),(409,428),(413,424),(423,139104932864213),(426,3959767066),(433,1008919579114192929),(434,616566680906087365729579409467),(436,1288115259294613518),(437,131954280636463),(440,9335115471219240435867),(442,1058466873409667279),(446,579423041886100377884641820787),(457,8855419053355559501905),(459,517970588104065103),(460,9335169523761758806131),(462,124259378307186),(463,11806956600814805155872),(466,9150639005139001606187),(467,8191345281052122964082),(469,19647258394225192691040270),(471,1139547610090717298),(474,9187491980683265704093),(477,307045703955184262902547415072),(478,508942495779250208),(479,53332220182560),(481,63229100089414),(488,117269752542751101043810383),(489,123158188490785),(490,9298280541413661114483),(491,63779392733266),(493,53332488618016),(494,9335169523759611019379),(495,626472622134709627167352127603),(496,9335174030111171895410),(498,58827899101231),(499,12986944727088460570656),(500,35738154827808),(504,1139547609687883890),(509,139104932790386),(511,1135044011403034739),(514,3221610538),(516,113652235457531251960594505),(517,436899747497205792),(520,1058466322848465038),(526,11806425149669892284448),(527,287),(528,7707625169460437423097580949741640),(529,7626495532557135621407211329585192),(530,986391134141218973),(531,436899196801646618),(532,4427723038577750507530),(535,32989308600346),(537,13577348635934797389872),(540,9335174021863693820018),(545,9298276019114752237646),(549,63228093358106),(551,130305953980587),(552,76473450479738993033724076),(554,35737886392352),(556,8855274878243026100282),(564,33853944816841031007174696),(565,76473745654662473360932978),(572,508960090113040416),(573,132506252460189),(578,11806479192865622130720),(581,139104932692082),(592,11806425149670160719904),(596,481941791085035599),(597,111834272426527469618487374),(599,35738154893344),(600,7627097208897392872371151748735037),(602,58827831894042),(604,579423041812259350695612891274),(611,481918149437284378),(613,108203325485551235583762511),(614,66526963695648),(616,109412029908202684592807978),(629,1085463729074946190),(632,13208413755560453562471),(636,103908211294240),(641,37783396411922745173442592),(647,12765664871794136965146),(648,544997684231733304),(651,4612203994514123972650),(655,72542633564303475236790304),(656,1135043460572610649),(661,224306882355276),(663,172627688120349),(666,9335169523761758757052),(672,9262121074),(673,1288079526508888075),(674,563009333223759931),(675,8302021240248908120221),(678,3947895998188706193450),(679,8855491060922825105507),(680,103367400765086944369098762),(681,3186698),(682,71939572769257272575639686),(684,3317770),(685,3350538),(686,224853617901608),(687,1080977171944439823),(688,3514655),(689,3547451),(690,139103322112157),(692,1058466322848489614),(693,1013430323420307610),(703,3547423),(709,3186987),(715,1135026965348057115),(716,3547439),(719,540463294855872552),(721,27448008731),(725,16645005523),(730,10469466139),(731,3547457),(733,37480131907821365445066780),(734,25390246441301327309316143),(735,224306009833544),(736,76473450479738993235148974),(741,1139547607540146290),(742,12987052816778052313120),(743,3481935),(744,3514703),(748,3514715),(753,3514711),(755,136904701649097),(756,1085496717980688557),(757,3408064),(766,563003285842886688),(770,9298212941231439978587),(771,3449191),(772,3481959),(775,3416427),(776,1080983769819512859),(785,139104932921458),(787,3449203),(792,563003285842821152),(795,927843781712404495),(796,222659225526348),(800,1139543212648169641),(803,4612194984015663063088),(832,131956429406289),(898,9298212957725321977899),(899,13872496542763753201752),(906,8634112177563386011744),(907,544999334170386520),(912,1053962173196869770),(917,136905573966035),(921,12886179873),(924,37783396497502685851615297),(927,53332287258634),(928,1139543212648366288),(929,9335137999664885547210),(931,3514721),(932,29319845722916825407553568),(936,24181431311148993462222862),(945,3099395317540793450536),(948,139103322218696),(951,3481903),(956,213310893555784),(974,1612355194636263494),(976,1008926173768187931),(978,1035930179346415643),(985,70730351788228314701971594),(991,1360145915297783822),(996,1139543212648317098),(998,1384494),(1000,1139544862318485724),(1002,9335052420824927125704),(1007,3481963),(1012,15772401710),(1013,1892398),(1016,238048294428714),(1022,14020088508102268911676),(1034,9335151511563212128460),(1035,1013431976446238880),(1046,12550791306),(1054,14899863727),(1058,1558308699096301594),(1083,8671005664617535496397),(1092,1630361895557636173),(1102,1117024664016519257),(1110,378345804509274122),(1111,15503343754),(1126,15772401871),(1136,1139513521337483403),(1138,1504253408134668358),(1139,1842155871405727814),(1150,562985691509030944),(1151,1540287703315791951),(1154,999920078253408331),(1158,9335052420824926757018),(1163,68723839295530),(1171,11806479192865622065184),(1172,139104932921525),(1177,12550488198),(1178,12550766760),(1179,1139539913106366621),(1180,136905372663977),(1201,139104932790485),(1221,42884040613898),(1226,130306356682952),(1227,136905574113449),(1229,1540294300586934342),(1230,139104932790453),(1242,11806479223652350337056),(1243,114859759342597481028821024),(1244,1747432393037717551),(1247,1819489987075645487),(1248,1139531114798727325),(1261,238047489024014),(1268,76473561110659443088392348),(1274,16175055055),(1281,13824811023),(1282,1504258905759932430),(1284,15033958433),(1286,1080966175620202523),(1288,12322934001327489499150),(1289,100954161410918088182415374),(1293,927847080649941007),(1305,102815948431406),(1315,1085496717980590253),(1319,12987016787981905813536),(1327,12765628834750780792858),(1332,1058466322915647630),(1333,15503966415),(1340,12081029292),(1349,999919524135018579),(1350,1612351895698735207),(1352,16175194158),(1358,1135033563760001095),(1371,1013430877135913114),(1375,15101190319),(1380,12550766727),(1386,563016481593065532),(1407,1837537373954220104),(1419,16175055023),(1430,265740968270299163),(1432,27179474959),(1436,8855491099955487432747),(1451,33853944816841031007215656),(1452,33853944816850376856051752),(1453,4612194960923368480800),(1454,10551947481162623344672)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2c000807f001d 0xb6c05f8374801f 0x198c32f841b04be 0x116c22e810900d6) (w 0x24c249828708a6 0xb2432a83070c36 0x5401b805d0cce 0x24e062812280ff)) (q (w 0x19cc1d6837b04d2 0x28e005807900fa 0x1b24057c23d0f39 0x1ab41938607017f) (w 0x1fc01b86cd0cce 0xeb41ba40c1802a 0x97c03582db0ce6 0x114c22d845d0212))) (q (q (w 0x186c0608493050e 0x1b2436683070836 0xb24333807f0d16 0x17602e8037002a) (w 0x262a035c01500a1 0xaf40ad84b9003a 0x1b3203fc00b008a 0x1b2c36886c909e2)) (q (w 0x174193860700b6 0x1b5201bc015006e 0xd2c210405b80c6 0xe1c31885fd0b9a) (w 0x1a5c344868709aa 0xc1c31e85f50d2a 0x1b1412d86f080bb 0x21c0f4866880c7)))) (q (q (q (w 0x10bc0dd813a8183 0x12144da826f0b46 0x1354058812b03ba 0x16b424f80c10d8e) (w 0x346183863d0bea 0x34405b811b0d71 0x18f424f805d00c6 0x624090405d860e)) (q (w 0x71424288fd136a 0x1b4436986ad16ba 0x16b435d832f0d16 0xccc2b083070c7a) (w 0x17401b831b0ac6 0x1ea02ec037093e 0x69c53c4063802a 0xb240ad8a47022e))) (q (q (w 0x77418d85630882 0xc1c2d6848501f2 0x2a2c03b407b91fa 0x1e42cf84dd136e) (w 0x1ec329806102e6 0x1adc24288fd01f2 0xc1c31e85ad0de2 0x4a4137407b8016)) (q (w 0x2c40ee88fd053a 0x11042e6866909aa 0xc1c31e85f5093e 0x6ec1ca8b56816f) (w 0x23f44da829d04de 0x110c068c1dd090a 0x110403d80b70d72 0xc1c31e85ad093e))))) (q (q (q (q (w 0x9bc0dd8b5680f7 0xdc03d8062816f 0x17600a844100ba 0xa7413781bb16b1) (w 0x77424288fd136a 0x1a2c36886d309aa 0x16b431e805d00c7 0x127c2208037060e)) (q (w 0x1b1404382a880bb 0x3bc1c0801280f7 0xa1c229845d0a8a 0x1bc40ee807b01d6) (w 0xd3421040138d2a 0xe1c31885fd0696 0x1a2203dc3070c7a 0x1a5c26a807b001e))) (q (q (w 0x71c363407b8882 0x34c26a80d081a7 0x3c183863d0b5a 0x1104164801300f6) (w 0x16b431e8063002a 0x127c2208037060e 0x19a2007c05d0912 0x3c0354013806e)) (q (w 0x18e003800880bb 0x5ec18b81b90845 0x23f456a84af0c66 0x106c0ee8739060e) (w 0x1b3436984d50e2e 0x17434586d10d92 0x3e01b8015001e 0x17619386270989)))) (q (q (q (w 0x1a5434b810509aa 0x434231844680d7 0x131426e817c80f7 0x3e4193862702b6) (w 0x1b8c1f2865281a3 0x77406884ae81a7 0x183c03d80d311fa 0x1b6c37183f70bd6)) (q (w 0x1ac00981dd093e 0x1ee00a8037001e 0x18f41ca81b9016d 0xc1c47e8503095e) (w 0x2c10240b783ba 0x194c59684c681a3 0x9bc0a080b701a2 0x12bc31e81b90376))) (q (q (w 0x77424f830711fa 0x1ac009807b09aa 0x4e00a8037001e 0x79422f805715fd) (w 0x1b6c37186e90ffa 0x1ee183863d0c36 0x102204ec09d0dbd 0x87436b876307ee)) (q (w 0xe541c88141013a 0x13544da850304de 0x23f424280f900f6 0x18f4303866903ba) (w 0xc1c19385ad0c66 0xdc00a806b0026 0xc4c3b14013801e 0x77c07c888900d7)))))) (q (q (q (q (q (w 0x12bc56a89b50812 0x18cc31e86070c1e 0x77447e83d70b5a 0x135418383270bd6) (w 0x1a2c36886c90da6 0x3c00987150d96 0xc52007c015006e 0x75c0ec855d0c5e)) (q (w 0xfa009c3270c4e 0x12bc22a801301f6 0x14bc328403787ee 0x11ec03dc31b0ac6) (w 0x276005800f0caa 0x10cc159814302b1 0x106c0dc81bb042a 0xe62069c231016f))) (q (q (w 0x15941f68351132a 0x1ec1db80d5040e 0x19a4005800f0caa 0x1ee005847a801f) (w 0x1194233863901b9 0x69439c89b50376 0xc1c20d85ad0c66 0x135434686910e2e)) (q (w 0x37431c819a81af 0x3ae0a086d70946 0x11a438383170845 0x6e407c863301d6) (w 0x50456a82a5095e 0x774183863d04de 0x3ae47e866709aa 0xfdc1eb840900d5)))) (q (q (q (w 0x504075845f0dae 0x3e40dc826f054a 0x2b54319863d0c0e 0xc1c19388fd095e) (w 0x199c06b81dd09aa 0x195c0078015013a 0x1ae0d98a4e801f 0x27629984b10a61)) (q (w 0x5840dc80c502a1 0x16b40208653068e 0x16641998561060e 0x8ec17340d78636) (w 0x19ca075c8ff067a 0x3c6005821f121a 0x1972079c3a104f1 0x35c005865108f6))) (q (q (w 0x175c07540d780fa 0xa7c1bc855b05fa 0x148426682b90702 0xc1c2fa8079079e) (w 0x1b7424f83330bc6 0x11ec36940eb8016 0x1f406b867f01d6 0x2cc32a86670106)) (q (w 0x194a06bc00b002a 0xc240dc815101a2 0xcf412685bb063a 0xa7c062837905fa) (w 0xd1c26682b90702 0x17d42d6807d06ba 0xccc2f18561060e 0x1954333831b0b32))))) (q (q (q (q (w 0x3ae00580b300f2 0x194c0bb810f0809 0x1c365800901de 0x1b2405186ad050e) (w 0x1f4079837b0d9a 0x15aa051c00b00f2 0x542da80a301aa 0x1f4078800f03d6)) (q (w 0x2cc32a80eb00f2 0x2052051c66901ae 0x75404e40b38556 0x4e41fe80b8813b) (w 0xef459881d70c02 0x3bc3298177037a 0x166419386070882 0x41c32940d58636))) (q (q (w 0x27d206bc00b162e 0x3c606b80eb8016 0x128420e80b70d5d 0x186c2d682c500c2) (w 0x107c06380e3060e 0x2bc32f40b78882 0xc9c30380150cc6 0x28c33380f10cb2)) (q (w 0x113410482a8815f 0x8cc17e817f0152 0xb5c11a8243067a 0xe0416d88770022) (w 0x124c1a382b904ca 0xccc2f183070bea 0x4b2008c00b0002 0x2343298347096a)))) (q (q (q (w 0x158406380450022 0x199c07880af0666 0x28c00a800f0caa 0x2741db80d28023) (w 0x194c0de83bd0cbe 0x1104331865d157e 0x23618386330c36 0x1554124801d0e41)) (q (w 0x126c077807f1316 0x2c02282bd02b6 0x7425a8652803b 0xccc2b080c70d96) (w 0x6f403883bc803b 0x7455f865300e3 0x31c008808d0cc6 0x3c400a83330ac2))) (q (q (w 0x2bc05186550cce 0x95c3a040118cd2 0x12d4371401d8086 0x3fc25a866080ff) (w 0x2c58b8653091a 0x3bc03a408d81ae 0x52c35b8653047a 0xc9c30380b70db6)) (q (w 0x198413685be80eb 0xd0c1f582db0582 0x8f447f833f0692 0x31c024865f0ab6) (w 0xeec2af409d8016 0x2a61a380d1005a 0x2be35680bf0d99 0x197c19b80890cc5))))))) (q (q (q (q (q (q (w 0x19641d08401013a 0x1d433380a9015e 0x178c2e883070c66 0x158406383270c0e) (w 0x227203ac08d0666 0xa8c19e81e701aa 0x1f5411a809b05fa 0x15a4208855505b6)) (q (w 0x17d4143849314d2 0x11419985e3060e 0xc7c00440898016 0x12d436f407f80fe) (w 0x18c077865300e2 0x1c04481a100fe 0xccc2b080c700ea 0x5432a8669011a))) (q (q (w 0x4600880a3001e 0x26fc027402b8056 0x26d40238b310aa6 0xb1a023c3070b5a) (w 0x314027ca05027e 0xccc2e886b7047a 0xa8429540638db6 0x156c2a282cd07b6)) (q (w 0x18c143837b0702 0x20c03c835d0882 0x23fa031c00b0da2 0x17d435b80b10e7e) (w 0x1b6c19985e3060e 0xe943f840718da2 0x1c004c00901de 0xb3c17582fd00e2)))) (q (q (q (w 0x1e403184010342 0x14640ee831b0106 0xa1c00440638016 0x9a404986b7000e) (w 0x18c1d183a7156e 0xc6c03c86db0cfa 0x2600581dd00fa 0x156448b813701b9)) (q (w 0x12bc0dc88fd01f2 0x54004808303ba 0x4432a802b001e 0x4432a81dd0552) (w 0x3e03380c68013 0xe5a004c0090cad 0xccc2ec85d10042 0x8650480088023))) (q (q (w 0x196a00ac0150cbd 0x85c15940118022 0xfbc19f82db0a22 0x106c06483b70472) (w 0x1ccc33186690016 0x199c01a83070c36 0x5c0048021002a 0xcfc18640178cb6)) (q (w 0xb6c134854706ee 0x3240618a050246 0xe8c19985e30ba2 0x1ccc00a86590016) (w 0x1cc00b80090042 0x195c00480210e66 0x196c04086588013 0x19741df83390cc2))))) (q (q (q (q (w 0x56018868100da 0x2d7200bc4590d0d 0x183c0324021883e 0xccc2f585f50ac2) (w 0x1a1c082868f060e 0x176415f816a8057 0xaa2031c333030e 0x181c01b80b90026)) (q (w 0x1abc358832707ee 0xd5201bc00909fe 0x24e407284eb0212 0x114329833f133a) (w 0x18c0c38061077e 0x10c0158087006e 0xb24004849f0a32 0x1a3407e86868057))) (q (q (w 0x1a3a015c02b0182 0xb6c1388607003a 0x8f40428123064e 0x7634686870c6e) (w 0xfec3e884010871 0x194c00e840b0702 0x19a40058149162e 0x540158655065a)) (q (w 0x1fa200ec65b0012 0x38a015c00b029a 0x150c2a940218042 0xefc1ed856107a2) (w 0x1a1c00b868f0666 0x25c4568550806f 0x61c2138383004a 0xac043840b02d6)))) (q (q (q (w 0xccc2ec85e30882 0xb411d899a8057 0x942ad85bf0a56 0x5ac0c384270706) (w 0xac01b80870816 0x5419985e30bb2 0xd1401c4025803a 0xccc2fa83170ba2)) (q (w 0xae18383bf07b6 0x1af41c986ab0d82 0x9600e8015004a 0xb84199801b08f1) (w 0x102c1c2832d0dd6 0x1ae4108848a8037 0xcb420583810042 0x8601280090caa))) (q (q (w 0x1a1c00b84a90d1d 0x10e41fd40378d1a 0x18c00d86b880c7 0x842008037065a) (w 0x9400e8009002a 0x19e200ac65d0cb6 0xe041d68a0d001e 0x12c1b580688037)) (q (w 0xc1c2d6803b0ca6 0xc432a831b0b32 0xce4019401d80a6 0x146433182e108f2) (w 0x168c08e402186ba 0x1122012c6eb0162 0x16ec372826d054a 0xd041a281dd0382)))))) (q (q (q (q (q (w 0x9423c839f149e 0x17d42d6835d0042 0x74029807d060e 0x195400a85eb0c1e) (w 0x24dc112401d8062 0x14cc279808f06fa 0x1ae41d682210a62 0xe7c0ea81dd0032)) (q (w 0x7435983070b5a 0x195400a80090062 0xa34457401d8016 0x3b40d080a70652) (w 0x198a010c491017a 0x4c4329804b044e 0x643a440378062 0x9aa00cc381075a))) (q (q (w 0x75422e89290832 0x88c1f882ef01ca 0xcfc32981770032 0x5241fd89970262) (w 0x6400f86b88033 0xdc35880310d66 0x13fc32a801d0042 0x61200cc0150012)) (q (w 0x17043e48451028a 0x19d43d2800e803b 0x8629582cc801f 0x1efc36a40378702) (w 0xdc1bd82690246 0x166403c80830ab6 0x7418d8061031e 0xb2458b86530096)))) (q (q (q (w 0x1b7200ec00b0caa 0xf0c0274053823a 0x31c2d18053047a 0xc1c2fa835d031e) (w 0x18e19985d10ac2 0xf6c16e855b0041 0x31415440658092 0xc3a033c6dd03ba)) (q (w 0x23942ad80698a56 0x1240328067047a 0x18e19985d100c6 0xe04032c9050245) (w 0x18a010c02100a6 0x6400a8655003a 0x1a4400b802a803b 0x3a015c35d0d1a))) (q (q (w 0x7da007c381075a 0x10ea029c3330ba2 0x258c28a837d045a 0xe0402980670076) (w 0x1b5c0168a4f067e 0xb600583070bea 0x63c06385a300d1 0xca01dc3330ac2)) (q (w 0x55c03480a505ba 0x27c0194063847a 0xc1c2fa806305c2 0x2c40344033847a) (w 0xec024855b0066 0xb2019c3070bea 0x1b5c06f865301ce 0x2400e802b0066))))) (q (q (q (q (w 0x196400c801506ba 0xae472820e803b 0x5c11e80cd08f1 0xc1c2fa868d0d22) (w 0xdea00bc3330ba2 0x1e401282690036 0x17d402980c71426 0xccc2e88561060e)) (q (w 0xd94118401b8016 0x9600480c50552 0xfec033823d0055 0xb8423c8a4f067e) (w 0x174400b801b004a 0x6418383330bea 0x2400a801d0082 0x11ac21a8622802f))) (q (q (w 0x2c1f0800f027a 0x3c01b8064801f 0x84005801b031e 0x63c2fa80790b46) (w 0x12c32a830700c2 0x2400b86530016 0x196400a801d0032 0xc4c166400f8cba)) (q (w 0x31c0148a10802b 0x2c46640178092 0x6e0058a6a8033 0x76005883d0ca5) (w 0xb52010c00b07d5 0x2c40b40258016 0xae00587b28053 0x2016c00b0769)))) (q (q (q (w 0x2c48640018016 0xde00583228067 0x4d201dc00b051d 0x494329400b8016) (w 0x14e0ad80f48093 0x194a020c0410ca5 0x1540044063905a 0x7542e589e88013)) (q (w 0x22a032c149037a 0x2b4360406780aa 0x153c36b406d96b6 0x129427c853680e3) (w 0x8c52f82c30702 0x13142698281045e 0x189c19985d90ba2 0x118422e84d1064e))) (q (q (w 0xcc43078271088a 0x1b7c5ad86e48047 0x97401482fa80eb 0x1f602a80348053) (w 0xb8a03fc0070a81 0xe1c31885fd00ae 0x1a5c345868908be 0x186c34786910d1a)) (q (w 0x1012040c3070c7a 0x18b418a408582ee 0x444043c1a91662 0x147c2f581bd044e) (w 0x6427f8055020a 0x2260048663003a 0x75c330810f0a99 0x6400e8663037a)))))))) (q (q (q (q (q (q (q (w 0x22e0b485190112 0x1a5c05c810b0a2d 0x181c347868d020a 0xef40de81a9064e) (w 0x1c14202408d803a 0x740bb808d16b6 0x198c00c81690116 0x1a840d584b48117)) (q (w 0x1fa046c0550d0a 0x23e004807f801a 0x192046c08d0039 0x2040a483af0e56) (w 0x2427f801d0d22 0xe744b140818802 0x2ce430883548127 0x204200809300ca))) (q (q (w 0x24047801d011a 0x165c25a807480cb 0x204036806500eb 0x22c00e808f011a) (w 0xeaa032c01b0032 0x64330406d83aa 0xfdc12080128103 0x20418d8599021e)) (q (w 0x6f41de859900b6 0x2427f80890636 0x5a40bb85190032 0x2ac0124013803a) (w 0x11405087690466 0x6f40ea834f044e 0x5a400984970bce 0x4e032801d0012)))) (q (q (q (w 0x195449387050109 0xc1c2d6816902ee 0x7400c86630026 0xbdc200830a8027) (w 0x9603f801b0292 0x1d2022c013011d 0x9400e865516b6 0x2400c80650026)) (q (w 0x4e3318169008a 0x3ac009806703c2 0x15400781688027 0x4c32c40258026) (w 0x8f41e18660808b 0x197c07180130cb2 0x19a41ac83fa80b7 0x195427f8661003e))) (q (q (w 0x24071802502d2 0x1540fa866300b6 0x7d200fc7eb0026 0x7e009801f00aa) (w 0x1ccc01683590051 0x32400980551412 0x10400fc01f0012 0x4c02a800e8053)) (q (w 0x16fc00a88fe801f 0x28142ad82df0a56 0x63c2e785e30106 0x1a7c19d833300c2) (w 0x1a1434c869d1436 0x3e0098055001e 0x1954022804b06d1 0x3c03d831b0afe))))) (q (q (q (q (w 0x80a007c01f0052 0x7c00780090856 0x1f400f4009804a 0x2a741e140098012) (w 0x22007c6dd0dca 0x113c29a4013837e 0x7f400583ad0066 0x22005c009012a)) (q (w 0x2640044015832e 0x960e88008803f 0x22014c1cd0011 0x74c004402d8122) (w 0x1160fe80088067 0x45202dc0130231 0x67c00440658026 0x1d6519800880cf))) (q (q (w 0x22024c0490011 0x73c004407b833a 0x1fe4e0800880fb 0x22040c9350011) (w 0x7c4004408391c2 0x18e0318008810b 0x22044c4250011 0xbc004408b8bd2)) (q (w 0x2360e18008805f 0x22047c0b50011 0x2b2400440919266 0x2613180088127) (w 0x8a01ec0130079 0x23c04840138026 0x132c3654023800e 0x14436886c90d5a)))) (q (q (q (w 0x19c331833b0c12 0x242011c0e30046 0x1d603a80490126 0x1e003800d0121) (w 0x194433481910cb1 0x1c04486630012 0x18a003c7cd0102 0x8c03a8007003e)) (q (w 0x1d404440078cba 0x15400383d30f9a 0x17c36040078082 0x1ac23c40098d56) (w 0x17d418d857f05c2 0x8e19985d1060e 0x1aac36080390d79 0x1de42c580648073))) (q (q (w 0x191c1c88057026e 0x293c00b851708be 0x1b0435e86bf0162 0x17d418d857f0d56) (w 0xccc2e883070c36 0x8f44738068802f 0x1afc35882e107ce 0xccc2e885f50daa)) (q (w 0xd1401c4057860e 0xe635584790682 0x1e406580130955 0xc9c31380550106) (w 0x15c3e6806307ee 0x8c287401381c6 0x15c01c80130d5e 0x174418385f50cc6)))))) (q (q (q (q (q (w 0x4e07183330bb2 0xf4200bc0170d8d 0x11e42a18a4f0aa6 0x15fc2fa86270956) (w 0xc1c1938057002e 0x1c33180130636 0xf2009c0e3003a 0x104009401787ee)) (q (w 0xc0c13882fe8027 0x7240678363047a 0x150c00b40238cc2 0xccc19d85610fbe) (w 0x1b2435d86cb0d5a 0x38c00e80230026 0x1e0338055000e 0x2cc55b401384ce))) (q (q (w 0x5e1d080410a5a 0x181200ec1090065 0x8e225884504e2 0x167c334821d0cc1) (w 0xf602480908073 0x15e064808d0e65 0xf4002803700cd 0x1607180130092)) (q (w 0x5e10f85ab002d 0x6ec0dc81790071 0xa9c02b84af07d2 0x199c01981d5002e) (w 0x154003800500ce 0x202002c66301c6 0x68c003802f0f9a 0x1403383270c4e)))) (q (q (q (w 0xffc0178080800b 0x143e6801780ce 0x94002c041000e 0x5401483de804b) (w 0x1c01780e3000a 0x29c3e680e48053 0xa6003802f0052 0xb400480230575)) (q (w 0x1e418f8091003e 0xcec30483330bb2 0x38c0148013000a 0x53c0a3400980ce) (w 0x24548801500f6 0x1a002c005004a 0x10400287cd002e 0x1dbc0b240058fd6))) (q (q (w 0x3ec21440078676 0xf0c01f816304a2 0xcec30484f08013 0x5e02386668027) (w 0x11bc3a1807d06e1 0x7e02184890f92 0x1fa011c10b02c9 0x12c109400b8016)) (q (w 0x140bb8058804b 0x86a014c1690cc6 0xa2016c1b903c6 0x8bc00440318062) (w 0xc6c2cc800987ee 0x8e0ba80228067 0x166432f80090cc1 0x12c27f831b00c2))))) (q (q (q (q (w 0x1964002849f009a 0x1562004c0290062 0x59201bc9bf004e 0x1664011403980b6) (w 0xf602580238636 0x1d4416d86410101 0x2ec134810902e2 0x143a187c9003e)) (q (w 0xfe021808b0912 0x10626c84d70b79 0xb24025803f0cd1 0x280c036403f800a) (w 0x5c404080e107ba 0x11bc02180bb0212 0xfc35c87c9003e 0x2401484890116))) (q (q (w 0x5a400280310592 0x1b8c01986da803f 0x9201fc04b00c2 0xac17e80770082) (w 0x40c785cd0006 0x1e402583330e8e 0xb4011400180c2 0x4365867313b6)) (q (w 0xc6c02585b70016 0x1040374001807e 0x1d1c0c785cd13b6 0xe18d804b0666) (w 0x1aec022801d09a1 0xc36586c90f42 0x1e4198860f0002 0x82000c03f00c2)))) (q (q (q (w 0xec19082690206 0xab410f83a105a2 0xc008865e8007 0xccc2e8807b0002) (w 0xfc03080790096 0x60078005093e 0x5d400380db0989 0xc9c313831b13b6)) (q (w 0x574074400387ee 0x13142808a8c800f 0xfdc001800708aa 0x435786b70d62) (w 0x7c19386070c4e 0x2401880050052 0x26d401b400182d2 0x16642db86db13b6))) (q (q (w 0x174411e804e8007 0x2e030804b0666 0x5cc4dc858b0071 0x150c007c59913b6) (w 0xc33389b50016 0xccc2b0804b00c2 0x1104002831b0b6e 0x31c013800e8007)) (q (w 0x26d42cc83330ac2 0x11c005c31b0b6e 0x1422080030d6e 0x1b5401e89da8007) (w 0x172007c31b0096 0x2e26a800b07ee 0x12c01f89b5001e 0x2a007c31b0b6e))))))) (q (q (q (q (w 0x3c35786b7008e 0xc40b480010006 0xa424f80050012 0x1b7a001c0190003) (w 0x276c0bb86d70066 0x158418d84ff018e 0x3dc09c40098666 0x6f40bb81a900a6)) (q (w 0x2e18d8599077a 0x1c1f4808708a9 0x2c36b86df00e2 0x123424b81690012) (w 0x13fc002851901b2 0xc9c3138003001a 0x6c00040038002 0x14c07083d4800f))) (q (q (w 0x1c075800d000a 0x212001c0010006 0xb2404884930516 0x13c43514009811e) (w 0x15435386a10d3e 0x1b42005c3270c0e 0x1b2436686cb0026 0xbc00a83de801b)) (q (w 0x1bc400986e4801f 0x754007865f002e 0x2c0068227037a 0x198c004800500a2) (w 0x3ac0008003000e 0xe39980018002 0x15400080350051 0x65048000800b)))) (q (w 0x400280730005 0x6700aa 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h8 h11 h31 h55 h59 h61 h72 h79 h92 h95 h107 h123 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u43 := (R (R (R Z3907 u8 8) u72 72) u107 107)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u12 := (R u43 (R u15 (R u11 Z519 11) 15) 43)
  have u9 := (R u43 (R u15 (R u11 Z525 11) 15) 43)
  have u3 := (R u43 (R u15 (R u11 Z530 11) 15) 43)
  have u27 := (R u43 (R u15 (R u11 Z531 11) 15) 43)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have u76 := (R (R (R Z3895 u8 8) u12 12) u72 72)
  have u91 := (R (R (R Z3901 u8 8) u27 27) u72 72)
  have u89 := (R (R (R (R u91 (R Z1390 u75 75) 91) u92 92) u95 95) u123 123)
  have u83 := (R (R (R (R u91 (R Z1392 u75 75) 91) u92 92) u95 95) u123 123)
  have u19 := (R u83 Z917 83)
  have u25 := (R u89 Z1235 89)
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z1539,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3773⟩,⟨Z628,Z1881,Z2799,Z4018⟩,⟨(R u83 (R u82 Z999 82) 83),(R u43 Z2067 43),Z3086,(R u83 (R u82 Z999 82) 83)⟩,⟨Z1212,Z2329,Z3488,Z1212⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2656,Z3831⟩,⟨(R Z668 u79 79),(R u34 Z1917 34),Z2870,Z4074⟩,⟨Z1057,(R u98 Z2145 98),(R Z3200 u61 61),Z1057⟩,⟨(R u91 (R u89 Z1277 89) 91),Z2358,Z3589,(R u91 (R u89 Z1277 89) 91)⟩⟩,⟨⟨(R (R Z270 u2 2) u8 8),Z1778,Z2700,Z3875⟩,⟨(R u15 Z726 15),(R (R Z1979 u47 47) u55 55),Z2912,Z4129⟩,⟨(R u18 Z1089 18),(R u43 Z2224 43),(R u63 Z3266 63),(R u18 Z1089 18)⟩,⟨Z1455,Z2379,Z3642,Z1455⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u12 12),(R u98 Z1838 98),Z2757,(R (R Z3913 u8 8) u72 72)⟩,⟨(R u82 Z907 82),Z2019,(R Z2989 u50 50),Z4159⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2297 u47 47) u61 61),Z3337,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1510,Z2466,Z3721,Z1510⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1545,(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨Z638,Z1893,(R u127 Z2834 127),Z4055⟩,⟨Z1023,Z2109,(R Z3094 u59 59),Z1023⟩,⟨Z1223,Z2333,Z3496,Z1223⟩⟩,⟨⟨(R u1 Z212 1),(R u34 Z1720 34),(R Z2673 u50 50),Z3839⟩,⟨Z695,(R u98 Z1936 98),(R Z2880 u55 55),Z4078⟩,⟨Z1065,(R u98 Z2154 98),Z3222,Z1065⟩,⟨(R u18 Z1299 18),Z2363,Z3596,(R u18 Z1299 18)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z1796 u97 97) u107 107),(R (R Z2724 u55 55) u61 61),Z3883⟩,⟨Z777,Z1987,(R (R (R Z2938 u25 25) u59 59) u61 61),Z4135⟩,⟨(R u82 Z1108 82),(R u43 Z2231 43),(R u63 Z3270 63),(R u82 Z1108 82)⟩,⟨(R (R (R Z1473 u25 25) u31 31) u61 61),(R u127 Z2416 127),Z3670,(R (R (R Z1473 u25 25) u31 31) u61 61)⟩⟩,⟨⟨(R u76 Z498 76),Z1852,(R Z2776 u50 50),(R (R Z3917 u8 8) u72 72)⟩,⟨(R u83 Z950 83),(R Z2037 u8 8),Z2994,Z4163⟩,⟨Z1158,Z2303,Z3385,Z1158⟩,⟨Z1515,Z2479,Z3737,Z1515⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1552,Z2621,Z3806⟩,⟨Z652,(R Z1901 u97 97),(R u127 Z2843 127),Z4061⟩,⟨Z1039,(R u34 Z2119 34),(R (R (R Z3119 u92 92) u123 123) u128 128),Z1039⟩,⟨(R Z1232 u72 72),Z2341,Z3536,(R Z1232 u72 72)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1739 98),Z2681,Z3854⟩,⟨Z710,(R u98 Z1943 98),Z2897,Z4109⟩,⟨(R Z1072 u81 81),(R u98 Z2161 98),(R (R Z3226 u125 125) u128 128),(R Z1072 u81 81)⟩,⟨(R u89 (R u82 Z1319 82) 89),Z2368,Z3616,(R u89 (R u82 Z1319 82) 89)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R u34 Z1802 34),Z2745,(R (R Z3896 u8 8) u72 72)⟩,⟨Z793,Z2006,(R (R Z2959 u123 123) u125 125),Z4139⟩,⟨(R u82 Z1115 82),(R u76 Z2262 76),(R u63 Z3274 63),(R u82 Z1115 82)⟩,⟨(R u89 Z1490 89),Z2446,Z3686,(R u89 Z1490 89)⟩⟩,⟨⟨(R (R u76 (R Z614 u75 75) 76) u92 92),Z1866,Z2782,Z3951⟩,⟨(R u91 (R u83 Z961 83) 91),Z2043,Z3003,Z4167⟩,⟨Z1182,Z2311,Z3452,Z1182⟩,⟨Z1529,(R Z2486 u128 128),Z3745,Z1529⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z1628 u31 31),Z2647,Z3817⟩,⟨Z664,(R u34 Z1910 34),(R u127 Z2850 127),Z4067⟩,⟨(R Z1048 u17 17),(R u34 Z2131 34),Z3177,(R Z1048 u17 17)⟩,⟨(R u91 (R u89 Z1264 89) 91),Z2345,Z3543,(R u91 (R u89 Z1264 89) 91)⟩⟩,⟨⟨(R u65 Z237 65),Z1752,Z2693,Z3866⟩,⟨Z721,(R u98 Z1950 98),(R Z2907 u128 128),Z4113⟩,⟨(R u18 Z1081 18),(R u43 (R u11 Z2179 11) 43),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u18 Z1081 18)⟩,⟨Z1407,Z2374,Z3632,Z1407⟩⟩,⟨⟨(R u89 (R u65 Z440 65) 89),(R u98 Z1827 98),(R Z2751 u125 125),(R (R Z3906 u8 8) u72 72)⟩,⟨(R u76 Z822 76),Z2010,Z2969,Z4155⟩,⟨Z1126,(R u76 Z2268 76),Z3325,Z1126⟩,⟨Z1502,(R Z2460 u47 47),Z3697,Z1502⟩⟩,⟨⟨Z618,(R Z1874 u33 33),Z2789,Z3957⟩,⟨(R u18 Z981 18),(R Z2059 u72 72),(R Z3015 u114 114),(R u18 Z981 18)⟩,⟨Z1197,(R Z2325 u125 125),Z3463,Z1197⟩,⟨Z1534,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3760,Z1534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1540,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3774⟩,⟨(R u15 Z632 15),Z1886,(R Z2802 u114 114),Z4032⟩,⟨(R u83 (R u82 Z1000 82) 83),(R u43 Z2076 43),Z3087,(R u83 (R u82 Z1000 82) 83)⟩,⟨Z1213,Z2330,Z3489,Z1213⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2664,Z3832⟩,⟨(R Z670 u79 79),(R u34 Z1918 34),Z2872,Z4075⟩,⟨Z1058,(R u98 Z2148 98),(R Z3201 u61 61),Z1058⟩,⟨(R u89 Z1280 89),Z2359,Z3591,(R u89 Z1280 89)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1779,Z2719,Z3880⟩,⟨(R u15 (R u11 Z729 11) 15),(R (R Z1982 u47 47) u55 55),(R (R Z2933 u59 59) u61 61),Z4130⟩,⟨(R u18 Z1094 18),(R u43 Z2226 43),(R u63 Z3267 63),(R u18 Z1094 18)⟩,⟨(R (R (R Z1469 u25 25) u31 31) u61 61),Z2380,Z3651,(R (R (R Z1469 u25 25) u31 31) u61 61)⟩⟩,⟨⟨(R u76 Z486 76),(R u98 Z1839 98),Z2762,(R (R Z3914 u8 8) u72 72)⟩,⟨(R u82 Z910 82),Z2025,(R Z2990 u50 50),Z4160⟩,⟨(R (R (R Z1154 u19 19) u31 31) u55 55),(R (R Z2299 u47 47) u61 61),Z3339,(R (R (R Z1154 u19 19) u31 31) u55 55)⟩,⟨Z1512,Z2470,Z3722,Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1546,(R (R (R Z2616 u19 19) u55 55) u59 59),Z3799⟩,⟨(R Z643 u9 9),Z1894,(R u127 Z2837 127),Z4056⟩,⟨Z1027,(R (R Z2112 u97 97) u107 107),(R Z3096 u59 59),Z1027⟩,⟨Z1226,Z2335,Z3517,Z1226⟩⟩,⟨⟨(R u1 Z213 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2678,Z3841⟩,⟨Z698,(R u98 Z1937 98),(R Z2881 u55 55),Z4104⟩,⟨Z1069,(R u98 Z2157 98),Z3223,Z1069⟩,⟨(R u18 Z1302 18),Z2364,Z3613,(R u18 Z1302 18)⟩⟩,⟨⟨(R u15 Z320 15),Z1799,(R (R Z2726 u55 55) u61 61),Z3884⟩,⟨(R u15 Z780 15),Z1993,Z2946,Z4136⟩,⟨(R u82 Z1109 82),Z2235,(R u63 Z3271 63),(R u82 Z1109 82)⟩,⟨(R u89 Z1478 89),(R u127 Z2422 127),Z3680,(R u89 Z1478 89)⟩⟩,⟨⟨(R Z510 u66 66),Z1854,(R Z2778 u50 50),Z3945⟩,⟨(R u91 (R u83 Z951 83) 91),Z2039,Z2995,Z4164⟩,⟨(R u83 Z1161 83),Z2304,Z3415,(R u83 Z1161 83)⟩,⟨Z1516,(R Z2482 u128 128),Z3738,Z1516⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z1606,(R u83 Z2624 83),Z3810⟩,⟨Z653,(R Z1903 u97 97),(R u127 Z2846 127),Z4062⟩,⟨Z1043,(R u34 Z2122 34),(R (R (R Z3120 u92 92) u123 123) u128 128),Z1043⟩,⟨(R Z1233 u72 72),Z2342,Z3538,(R Z1233 u72 72)⟩⟩,⟨⟨(R u65 Z231 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2682,Z3858⟩,⟨Z718,(R u98 Z1944 98),Z2898,Z4110⟩,⟨(R Z1074 u81 81),(R u98 Z2163 98),(R (R Z3227 u125 125) u128 128),(R Z1074 u81 81)⟩,⟨(R u89 (R u82 Z1322 82) 89),Z2369,Z3617,(R u89 (R u82 Z1322 82) 89)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R u34 Z1810 34),(R Z2747 u125 125),(R (R Z3900 u8 8) u72 72)⟩,⟨(R u76 Z815 76),Z2007,Z2965,Z4140⟩,⟨(R u82 Z1119 82),(R u76 Z2265 76),Z3317,(R u82 Z1119 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z2456 u47 47),Z3688,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u92 92),Z1867,Z2783,Z3952⟩,⟨(R u91 (R u83 Z963 83) 91),Z2045,Z3004,(R u91 (R u83 Z963 83) 91)⟩,⟨Z1184,Z2317,Z3456,Z1184⟩,⟨Z1530,(R Z2487 u128 128),Z3756,Z1530⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R Z1629 u31 31),Z2652,Z3826⟩,⟨(R Z665 u79 79),(R u34 Z1911 34),(R u127 Z2852 127),Z4069⟩,⟨Z1051,(R u34 Z2132 34),Z3196,Z1051⟩,⟨(R u91 (R u89 Z1265 89) 91),Z2354,Z3546,(R u91 (R u89 Z1265 89) 91)⟩⟩,⟨⟨(R u65 Z238 65),(R u43 Z1754 43),(R Z2696 u114 114),Z3868⟩,⟨Z722,Z1955,(R Z2909 u128 128),Z4124⟩,⟨(R u18 Z1083 18),(R u43 (R u11 Z2185 11) 43),(R u127 Z3260 127),(R u18 Z1083 18)⟩,⟨Z1412,Z2375,Z3635,Z1412⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),(R u98 Z1828 98),(R Z2752 u125 125),(R (R Z3908 u8 8) u72 72)⟩,⟨(R (R Z827 u72 72) u79 79),Z2011,Z2971,Z4156⟩,⟨Z1129,(R u76 Z2269 76),Z3327,Z1129⟩,⟨Z1503,Z2462,Z3704,Z1503⟩⟩,⟨⟨(R u15 Z620 15),(R Z1875 u33 33),Z2793,Z3958⟩,⟨(R u18 Z983 18),(R Z2060 u72 72),(R Z3016 u114 114),(R u18 Z983 18)⟩,⟨Z1200,(R Z2326 u125 125),Z3464,Z1200⟩,⟨Z1535,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3762,Z1535⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1541,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3786⟩,⟨(R u15 Z633 15),Z1887,(R Z2804 u114 114),Z4050⟩,⟨(R u82 Z1008 82),(R (R Z2089 u9 9) u33 33),(R Z3092 u59 59),(R u82 Z1008 82)⟩,⟨Z1215,Z2331,Z3491,Z1215⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1656 u95 95) u128 128),Z2665,Z3835⟩,⟨Z671,(R u34 Z1922 34),Z2875,Z4076⟩,⟨Z1063,(R u98 Z2151 98),Z3220,Z1063⟩,⟨(R u89 (R Z1286 u81 81) 89),Z2361,Z3593,(R u89 (R Z1286 u81 81) 89)⟩⟩,⟨⟨Z300,Z1791,(R (R Z2721 u55 55) u61 61),Z3881⟩,⟨(R u15 (R u11 Z735 11) 15),(R (R Z1983 u47 47) u55 55),(R (R (R Z2934 u25 25) u59 59) u61 61),Z4131⟩,⟨(R u82 Z1103 82),(R u43 Z2228 43),(R u63 Z3268 63),(R u82 Z1103 82)⟩,⟨(R (R (R Z1470 u25 25) u31 31) u61 61),Z2381,Z3661,(R (R (R Z1470 u25 25) u31 31) u61 61)⟩⟩,⟨⟨(R u76 Z488 76),(R u98 Z1840 98),Z2767,(R (R Z3915 u8 8) u72 72)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2028,(R Z2991 u50 50),Z4161⟩,⟨(R (R (R Z1155 u19 19) u31 31) u55 55),(R (R Z2300 u47 47) u61 61),Z3341,(R (R (R Z1155 u19 19) u31 31) u55 55)⟩,⟨Z1513,Z2472,Z3733,Z1513⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z1547,(R (R (R Z2619 u19 19) u55 55) u59 59),Z3800⟩,⟨Z650,Z1898,(R u127 Z2840 127),Z4059⟩,⟨Z1032,(R (R Z2114 u97 97) u107 107),Z3111,Z1032⟩,⟨(R Z1229 u72 72),Z2337,Z3521,(R Z1229 u72 72)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1735 98),Z2679,Z3848⟩,⟨Z699,(R u98 Z1938 98),(R Z2883 u55 55),Z4105⟩,⟨(R Z1070 u81 81),(R u98 Z2158 98),(R (R Z3224 u125 125) u128 128),(R Z1070 u81 81)⟩,⟨(R u18 Z1303 18),Z2365,Z3614,(R u18 Z1303 18)⟩⟩,⟨⟨(R (R Z323 u3 3) u8 8),(R u34 Z1800 34),Z2732,Z3885⟩,⟨(R u15 Z781 15),Z1999,(R u89 Z2947 89),Z4137⟩,⟨(R u82 Z1113 82),Z2240,(R u63 Z3272 63),(R u82 Z1113 82)⟩,⟨(R u89 Z1479 89),(R (R Z2430 u79 79) u107 107),Z3683,(R u89 Z1479 89)⟩⟩,⟨⟨(R u76 Z604 76),Z1855,(R Z2779 u50 50),Z3946⟩,⟨(R u91 (R u83 Z952 83) 91),Z2040,Z2997,Z4165⟩,⟨(R u83 Z1162 83),Z2306,Z3445,(R u83 Z1162 83)⟩,⟨Z1527,(R Z2484 u128 128),Z3739,Z1527⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z1617,(R u83 Z2627 83),Z3813⟩,⟨Z654,(R Z1904 u97 97),(R u127 Z2847 127),Z4063⟩,⟨(R Z1044 u17 17),(R u34 Z2125 34),(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z1044 u17 17)⟩,⟨(R Z1234 u72 72),Z2343,Z3540,(R Z1234 u72 72)⟩⟩,⟨⟨(R u65 Z232 65),Z1746,Z2690,Z3860⟩,⟨Z719,(R u98 Z1948 98),Z2904,Z4111⟩,⟨(R Z1075 u81 81),(R u43 Z2172 43),(R Z3228 u125 125),(R Z1075 u81 81)⟩,⟨(R u89 (R u82 Z1323 82) 89),Z2370,Z3618,(R u89 (R u82 Z1323 82) 89)⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),(R u34 Z1811 34),(R Z2748 u125 125),(R (R Z3902 u8 8) u72 72)⟩,⟨(R u76 Z816 76),Z2008,Z2966,Z4153⟩,⟨(R u82 Z1120 82),Z2266,Z3318,(R u82 Z1120 82)⟩,⟨Z1500,(R Z2458 u47 47),Z3689,Z1500⟩⟩,⟨⟨(R (R u76 (R Z616 u75 75) 76) u92 92),Z1868,Z2787,Z3955⟩,⟨(R u83 (R Z966 u81 81) 83),Z2051,Z3007,(R u83 (R Z966 u81 81) 83)⟩,⟨Z1187,Z2320,Z3460,Z1187⟩,⟨Z1532,Z2488,Z3758,Z1532⟩⟩⟩,⟨⟨⟨Z194,(R Z1630 u31 31),Z2653,Z3829⟩,⟨(R Z666 u79 79),(R u34 Z1912 34),Z2855,Z4070⟩,⟨Z1052,(R u34 Z2134 34),(R Z3198 u61 61),Z1052⟩,⟨(R u91 (R u89 Z1273 89) 91),Z2356,Z3581,(R u91 (R u89 Z1273 89) 91)⟩⟩,⟨⟨(R u65 Z239 65),(R u43 Z1763 43),(R Z2697 u114 114),Z3873⟩,⟨Z723,Z1958,(R Z2910 u128 128),Z4127⟩,⟨(R u18 Z1087 18),(R (R (R u43 Z2191 43) u47 47) u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u18 Z1087 18)⟩,⟨(R (R Z1418 u12 12) u27 27),Z2377,Z3639,(R (R Z1418 u12 12) u27 27)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1836 98),Z2753,(R (R Z3909 u8 8) u72 72)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2013,Z2972,Z4157⟩,⟨Z1132,Z2276,Z3328,Z1132⟩,⟨Z1504,Z2463,Z3718,Z1504⟩⟩,⟨⟨(R u15 Z621 15),(R Z1877 u33 33),Z2794,Z3959⟩,⟨(R u18 Z985 18),Z2064,(R Z3017 u114 114),(R u18 Z985 18)⟩,⟨(R Z1205 u8 8),(R Z2327 u125 125),Z3465,(R Z1205 u8 8)⟩,⟨Z1536,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3763,Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1542,Z2594,Z3787⟩,⟨(R u15 Z634 15),Z1892,(R Z2805 u114 114),Z4053⟩,⟨(R u82 Z1009 82),Z2096,(R Z3093 u59 59),(R u82 Z1009 82)⟩,⟨Z1217,Z2332,Z3495,Z1217⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2671 u50 50),Z3837⟩,⟨Z694,(R u98 Z1932 98),Z2878,Z4077⟩,⟨Z1064,(R u98 Z2152 98),Z3221,Z1064⟩,⟨Z1288,Z2362,Z3595,Z1288⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1794 u97 97) u107 107),(R (R Z2722 u55 55) u61 61),Z3882⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R (R Z1984 u47 47) u55 55),(R (R (R Z2935 u25 25) u59 59) u61 61),Z4132⟩,⟨(R u82 Z1107 82),(R u43 Z2229 43),(R u63 Z3269 63),(R u82 Z1107 82)⟩,⟨(R (R Z1471 u31 31) u61 61),(R u127 Z2411 127),Z3665,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u76 Z497 76),(R u98 Z1841 98),Z2768,(R (R Z3916 u8 8) u72 72)⟩,⟨(R u91 (R u83 Z948 83) 91),(R Z2034 u8 8),Z2992,Z4162⟩,⟨(R u83 Z1156 83),(R (R Z2302 u47 47) u61 61),Z3375,(R u83 Z1156 83)⟩,⟨Z1514,Z2474,Z3735,Z1514⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z1551,(R (R (R Z2620 u19 19) u55 55) u59 59),Z3803⟩,⟨Z651,(R Z1900 u97 97),(R u127 Z2841 127),Z4060⟩,⟨Z1038,Z2117,(R (R Z3118 u123 123) u128 128),Z1038⟩,⟨(R Z1231 u72 72),Z2339,Z3524,(R Z1231 u72 72)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1736 98),Z2680,Z3849⟩,⟨Z703,(R u98 Z1942 98),(R Z2884 u55 55),Z4108⟩,⟨(R Z1071 u81 81),(R u98 Z2160 98),(R (R Z3225 u125 125) u128 128),(R Z1071 u81 81)⟩,⟨(R u18 Z1306 18),Z2367,Z3615,(R u18 Z1306 18)⟩⟩,⟨⟨Z342,(R u34 Z1801 34),Z2736,Z3886⟩,⟨(R u15 Z787 15),Z2005,(R u89 Z2948 89),Z4138⟩,⟨(R u82 Z1114 82),Z2261,(R u63 Z3273 63),(R u82 Z1114 82)⟩,⟨Z1481,Z2435,Z3684,Z1481⟩⟩,⟨⟨(R (R u76 (R Z612 u75 75) 76) u92 92),Z1860,Z2781,Z3949⟩,⟨(R u91 (R u83 Z960 83) 91),Z2042,Z2998,Z4166⟩,⟨(R Z1179 u95 95),Z2309,Z3451,(R Z1179 u95 95)⟩,⟨Z1528,(R Z2485 u128 128),Z3742,Z1528⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z1623,(R Z2641 u123 123),Z3816⟩,⟨Z663,(R u34 Z1906 34),(R u127 Z2849 127),Z4064⟩,⟨(R Z1046 u17 17),(R u34 Z2128 34),(R (R Z3123 u92 92) u128 128),(R Z1046 u17 17)⟩,⟨(R u91 (R u89 Z1262 89) 91),Z2344,Z3542,(R u91 (R u89 Z1262 89) 91)⟩⟩,⟨⟨(R u65 Z233 65),(R u43 Z1751 43),Z2691,Z3861⟩,⟨Z720,(R u98 Z1949 98),(R Z2906 u128 128),Z4112⟩,⟨(R u18 Z1077 18),(R u43 (R u11 Z2174 11) 43),(R Z3229 u128 128),(R u18 Z1077 18)⟩,⟨(R u82 Z1332 82),Z2371,Z3619,(R u82 Z1332 82)⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),(R u98 Z1826 98),(R Z2750 u125 125),(R (R Z3903 u8 8) u72 72)⟩,⟨Z819,Z2009,Z2968,Z4154⟩,⟨(R u82 Z1121 82),(R u76 Z2267 76),Z3321,(R u82 Z1121 82)⟩,⟨Z1501,(R Z2459 u47 47),Z3696,Z1501⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z1872,Z2788,Z3956⟩,⟨Z970,Z2054,(R Z3013 u114 114),Z970⟩,⟨Z1191,(R Z2323 u125 125),Z3462,Z1191⟩,⟨Z1533,Z2499,Z3759,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z1631 u31 31),Z2655,Z3830⟩,⟨(R Z667 u79 79),(R u34 Z1916 34),Z2859,Z4073⟩,⟨Z1053,(R u34 Z2137 34),(R Z3199 u61 61),Z1053⟩,⟨(R u91 (R u89 Z1274 89) 91),Z2357,Z3582,(R u91 (R u89 Z1274 89) 91)⟩⟩,⟨⟨Z244,(R (R Z1769 u3 3) u33 33),(R Z2699 u114 114),Z3874⟩,⟨(R u15 (R u11 Z725 11) 15),Z1962,(R Z2911 u128 128),Z4128⟩,⟨(R u18 Z1088 18),Z2223,(R u63 Z3265 63),(R u18 Z1088 18)⟩,⟨Z1447,Z2378,Z3641,Z1447⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),(R u98 Z1837 98),Z2755,(R (R Z3912 u8 8) u72 72)⟩,⟨(R u82 Z906 82),Z2016,Z2978,Z4158⟩,⟨(R (R (R Z1151 u19 19) u31 31) u55 55),Z2285,Z3335,(R (R (R Z1151 u19 19) u31 31) u55 55)⟩,⟨Z1509,Z2465,Z3719,Z1509⟩⟩,⟨⟨(R u15 Z622 15),Z1880,Z2795,Z3960⟩,⟨(R u83 (R u82 Z997 82) 83),(R u43 Z2065 43),Z3071,(R u83 (R u82 Z997 82) 83)⟩,⟨Z1210,(R Z2328 u125 125),Z3467,Z1210⟩,⟨Z1538,Z2525,Z3764,Z1538⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
