import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2404177 : Store4 := (node (node (node (node (node (lf 1138823) (lf 15101321423) (lf 1138823) (lf 1138823)) (node (lf 1269787) (lf 102264245534736) (lf 1269787) (lf 1269787)) (lf 26391433527334) (lf 113263121064070)) (node (node (lf 13624254603) (lf 15638225063) (lf 13624254603) (lf 13624254603)) (node (lf 53330676293661) (lf 123156980039726) (lf 53330676293661) (lf 53330676293661)) (lf 797232803100295312) (lf 15906480269)) (node (node (lf 113809185431687) (lf 15906472108) (lf 113809185431687) (lf 113809185431687)) (lf 1482921) (lf 32989308600346) (lf 123709085556881)) (node (node (lf 14161191059) (lf 2007221) (lf 14161191059) (lf 14161191059)) (lf 58827831894059) (lf 864795044787683500) (lf 6510288921))) (node (node (node (lf 9597689991) (lf 53332488683552) (lf 9597689991) (lf 9597689991)) (node (lf 102264984453258) (lf 1245208) (lf 102264984453258) (lf 102264984453258)) (lf 96768768655502) (lf 15638077641)) (node (node (lf 11476885643) (lf 15570878630) (lf 11476885643) (lf 11476885643)) (lf 53330676293649) (lf 1532083) (lf 936862535504150670)) (node (node (lf 783705509597364358) (lf 16846332131) (lf 783705509597364358) (lf 783705509597364358)) (lf 11745435815) (lf 1126002723126591642) (lf 1728595)) (node (node (lf 12013756563) (lf 1999064) (lf 12013756563) (lf 12013756563)) (lf 102816082649227) (lf 35738154827808) (lf 15101272265))) (node (node (node (lf 11208417415) (lf 123710025179345) (lf 11208417415) (lf 11208417415)) (node (lf 8117414157133615939732) (lf 123155772080156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3288719377) (lf 129206509461643)) (node (node (lf 86321394720907) (lf 1908905) (lf 86321394720907) (lf 86321394720907)) (lf 123705863938193) (lf 12685058197) (lf 1712209)) (node (node (lf 97317584773263) (lf 15235440819) (lf 97317584773263) (lf 97317584773263)) (lf 1433767) (lf 4362575901) (lf 14832804051)) (node (node (lf 954862087250813074) (lf 7785513052) (lf 954862087250813074) (lf 954862087250813074)) (lf 11879686315) (lf 12953452704) (lf 1008925627771322520))) (node (node (node (lf 92919001391241) (lf 1013431976714698912) (lf 92919001391241) (lf 92919001391241)) (node (lf 1318945) (lf 1687630) (lf 1318945) (lf 1318945)) (lf 106114751783081) (lf 14832738507)) (node (node (lf 1171471) (lf 1126029664987136170) (lf 1171471) (lf 1171471)) (lf 123708011454609) (lf 1458326) (lf 114912858316945)) (node (node (lf 7674638256168252833928) (lf 134155586912434) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15637749927) (lf 103916399665309) (lf 16443449557)) (node (node (lf 1253401) (lf 2048222) (lf 1253401) (lf 1253401)) (lf 11879686285) (lf 14228750536) (lf 761885)))) (node (node (node (node (lf 1204359) (lf 15034212558) (lf 1204359) (lf 1204359)) (node (lf 3959660571) (lf 105562780467216) (lf 3959660571) (lf 3959660571)) (lf 26391433527310) (lf 14564270279)) (node (node (lf 10403045515) (lf 15637995687) (lf 10403045515) (lf 10403045515)) (node (lf 35736342700049) (lf 105565599039546) (lf 35736342700049) (lf 35736342700049)) (lf 1466419) (lf 114912858300615)) (node (node (lf 113811198713999) (lf 7248609328) (lf 113811198713999) (lf 113811198713999)) (lf 1482925) (lf 1126003273486450858) (lf 123709085524113)) (node (node (lf 10403111059) (lf 16443580633) (lf 10403111059) (lf 10403111059)) (lf 96218878664843) (lf 851282596235411612) (lf 15101272277))) (node (node (node (lf 10134610055) (lf 53332488618016) (lf 10134610055) (lf 10134610055)) (node (lf 121508719730829) (lf 1277980) (lf 121508719730829) (lf 121508719730829)) (lf 96218677297294) (lf 8560262142083443769480)) (node (node (lf 13624369291) (lf 15168225446) (lf 13624369291) (lf 13624369291)) (lf 106113677893785) (lf 1466515) (lf 999913480378728590)) (node (node (lf 927820697673220230) (lf 16846332083) (lf 927820697673220230) (lf 927820697673220230)) (lf 96218610196615) (lf 1548349) (lf 14295916691)) (node (node (lf 14161240211) (lf 1900760) (lf 14161240211) (lf 14161240211)) (lf 129204361715851) (lf 12953551024) (lf 123709622395033))) (node (node (node (lf 13355901063) (lf 123710025113761) (lf 13355901063) (lf 13355901063)) (node (lf 8117414157133615939724) (lf 1425454) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4362477585) (lf 113263389532298)) (node (node (lf 112709673787531) (lf 15638012073) (lf 112709673787531) (lf 112709673787531)) (lf 123708011454621) (lf 16443220149) (lf 5436465169)) (node (node (lf 7674566190327676371080) (lf 137455329886418) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1368199) (lf 106115557187765) (lf 16443416787)) (node (node (lf 10268893331) (lf 7785381948) (lf 10268893331) (lf 10268893331)) (lf 12684992683) (lf 1679561) (lf 6174687258))) (node (node (node (lf 110512261177481) (lf 1013431976446263456) (lf 110512261177481) (lf 110512261177481)) (node (lf 35736342732825) (lf 1835104) (lf 35736342732825) (lf 35736342732825)) (lf 97318524493969) (lf 15906480331)) (node (node (lf 43433863553039) (lf 1126029114627145898) (lf 43433863553039) (lf 43433863553039)) (lf 864779649611399312) (lf 11946737814) (lf 123709085573321)) (node (node (lf 10134659219) (lf 137454121795762) (lf 10134659219) (lf 10134659219)) (lf 11879653513) (lf 103916399599773) (lf 16443482325)) (node (node (lf 119307817394327) (lf 83572547584016) (lf 119307817394327) (lf 119307817394327)) (lf 12684992653) (lf 13893181639) (lf 6510321693)))) (node (node (node (node (lf 1204363) (lf 1843297) (lf 1204363) (lf 1204363)) (node (lf 102814874558611) (lf 123154966773776) (lf 102814874558611) (lf 102814874558611)) (lf 26391433494542) (lf 15638012103)) (node (node (lf 11476787339) (lf 15571108038) (lf 11476787339) (lf 11476787339)) (node (lf 53328528744465) (lf 123157785346106) (lf 53328528744465) (lf 53328528744465)) (lf 1482931) (lf 122609439662223)) (node (node (lf 113811198697611) (lf 7248412720) (lf 113811198697611) (lf 113811198697611)) (lf 12081004712) (lf 1126003273486450842) (lf 941365585509941392)) (node (node (lf 12013723795) (lf 16376463576) (lf 12013723795) (lf 12013723795)) (lf 129204361732267) (lf 864795044384964764) (lf 123709622493337))) (node (node (node (lf 11208351879) (lf 123710025212121) (lf 11208351879) (lf 11208351879)) (node (lf 6936696433977169445004) (lf 102265050841116) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1450033) (lf 129206509478091)) (node (node (lf 13624500363) (lf 1908841) (lf 13624500363) (lf 13624500363)) (lf 123705863938201) (lf 12550824083) (lf 999913480378695822)) (node (node (lf 927837190347636870) (lf 16443531443) (lf 927837190347636870) (lf 927837190347636870)) (lf 11745435815) (lf 4362575931) (lf 14228807826)) (node (node (lf 14161436819) (lf 2056427) (lf 14161436819) (lf 14161436819)) (lf 837765199746654346) (lf 12953551008) (lf 15101272217))) (node (node (node (lf 13356032135) (lf 1013431976714764496) (lf 13356032135) (lf 13356032135)) (node (lf 8117414155484147122316) (lf 1523770) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106114751783085) (lf 128656552321162)) (node (node (lf 95118293082253) (lf 130307900137643) (lf 95118293082253) (lf 95118293082253)) (lf 123705863905425) (lf 12013854871) (lf 6510223377)) (node (node (lf 7674638256168252850316) (lf 137455329886386) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879653543) (lf 106115557187757) (lf 14295916693)) (node (node (lf 10268893319) (lf 7248511036) (lf 10268893319) (lf 10268893319)) (lf 15906218155) (lf 1745097) (lf 1810525))) (node (node (node (lf 900812294115631238) (lf 1013430876934635680) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 53328528777241) (lf 1917034) (lf 53328528777241) (lf 53328528777241)) (lf 106114751766673) (lf 13758980237)) (node (node (lf 113809185431691) (lf 893035) (lf 113809185431691) (lf 113809185431691)) (lf 1008894837687255184) (lf 1360022) (lf 114912858284177)) (node (node (lf 10403094675) (lf 2007157) (lf 10403094675) (lf 10403094675)) (lf 15637815465) (lf 106115557138589) (lf 16443416725)) (node (node (lf 972865490711134344) (lf 1179664) (lf 972865490711134344) (lf 972865490711134344)) (lf 15906349229) (lf 13490512007) (lf 123709890928797)))) (node (node (node (node (lf 9799024774) (lf 53332555735073) (lf 9799024774) (lf 9799024774)) (node (lf 102814874558603) (lf 128652524994576) (lf 102814874558603) (lf 102814874558603)) (lf 96768768688294) (lf 14564335817)) (node (node (lf 13624270987) (lf 15571108006) (lf 13624270987) (lf 13624270987)) (node (lf 53330676293657) (lf 123158187999296) (lf 53330676293657) (lf 53330676293657)) (lf 12550824083) (lf 999913480378728646)) (node (node (lf 113811198697607) (lf 6979977264) (lf 113811198697607) (lf 113811198697607)) (lf 1368103) (lf 1126003273486385306) (lf 1008921229187940496)) (node (node (lf 14161207443) (lf 1999080) (lf 14161207443) (lf 14161207443)) (lf 129204227498123) (lf 1581121) (lf 14564368537))) (node (node (node (lf 13355835527) (lf 123710025212113) (lf 13355835527) (lf 13355835527)) (node (lf 8117288054694580748428) (lf 105563585773596) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4362477615) (lf 113813212455051)) (node (node (lf 7453250302387237781643) (lf 1908937) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 106113677893777) (lf 12685058227) (lf 999912930287337614)) (node (node (lf 1187857) (lf 16443400371) (lf 1187857) (lf 1187857)) (lf 1384615) (lf 4094124061) (lf 14564368595)) (node (node (lf 99516339658901) (lf 2056379) (lf 99516339658901) (lf 99516339658901)) (lf 1053944578930204810) (lf 106115489988768) (lf 14564270233))) (node (node (node (lf 92918464454791) (lf 1013431976714764448) (lf 92918464454791) (lf 92918464454791)) (node (lf 8117414157133615890572) (lf 1572928) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 97318524526737) (lf 14027432139)) (node (node (lf 112710479126669) (lf 1126029664987136202) (lf 112710479126669) (lf 112710479126669)) (lf 123708011454617) (lf 1458342) (lf 123709085573325)) (node (node (lf 7674638256168252850312) (lf 137455329755314) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11342766217) (lf 106115557187741) (lf 14832836821)) (node (node (lf 83573018345606) (lf 2056415) (lf 83573018345606) (lf 83573018345606)) (lf 12685025453) (lf 1745101) (lf 794717))) (node (node (node (lf 900812294652502150) (lf 1925347) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 35736342732817) (lf 105564793733166) (lf 35736342732817) (lf 35736342732817)) (lf 106114751733905) (lf 14832771277)) (node (node (lf 96216999387271) (lf 130307900154029) (lf 96216999387271) (lf 96216999387271)) (lf 1417385) (lf 32989308665898) (lf 123709085573265)) (node (node (lf 12013707411) (lf 2007253) (lf 12013707411) (lf 12013707411)) (lf 15637749897) (lf 106115557073053) (lf 1777753)) (node (node (lf 972865490711117960) (lf 95667175669776) (lf 972865490711117960) (lf 972865490711117960)) (lf 1433647) (lf 13893165191) (lf 123709890863261)))))
set_option maxRecDepth 65536 in
private def p2404177 : Prog := (q (q (q (q (q (q (q (q (w 0xa1614281110541 0xa7e0888113053d 0xa7c13f810f0505 0xa0e10f822484ff) (w 0x6e60dc81bd02f1 0x40e14a80e10205 0x58a096c12d000d 0x6f60b6817101ee)) (q (w 0x31214fc1b702f1 0x9a4135826101b2 0x51401481428543 0x4cc06e80c48553) (w 0x7b407b826904d6 0x2de05b816d02e2 0x8640d3819902f1 0xab609781368557))) (q (q (w 0x42a155c1b70555 0x49c09c42af81a2 0x7e4148412780e6 0xac60bf81ac8523) (w 0x5060a780e10281 0x3ba13ac23d04e9 0x7ec13940f181e2 0xa4015823a8567)) (q (w 0xade0a58168856b 0xa3a122c23d0489 0x75c0bc428f829e 0xae60f4817883af) (w 0xa7a15dc0dd04d5 0x67c10b41bb8376 0x974139429f8436 0x6e00d8178857b)))) (q (q (q (w 0x94a15fc1830301 0x4a412d41db83b6 0x2ac0b642c184de 0x7ac0f281788587) (w 0xae60f182b8858b 0x7a163c26f04f1 0x2602c80550012 0x7e01580230355)) (q (w 0x97c12981cf04d1 0x7dc104402b82f2 0xb2e08f81708593 0x94a166c0f501d9) (w 0x9b413c42cf84be 0x6ac00781a685a3 0x9c612e827085a7 0x5416ac0130279))) (q (q (w 0x8c4067822685af 0xb6e118826a85b3 0x98416ec12504a9 0x89c00a818085bf) (w 0x5fc11542e1844a 0x984092825685c7 0x8240ef826885cb 0x82e0fb820a85cf)) (q (w 0x64a174c1e704d1 0xbae11c8237005a 0xbb609c8011026d 0xaaa0b3c16704fd) (w 0x1b40e6427f82e6 0x19c03681388557 0xbc60a6816885df 0x96a0edc1d103b5))))) (q (q (q (q (w 0x6520e9c25503a6 0x9e0d681a7004e 0x4f20d3c0670399 0x2c410c42f381a6) (w 0x95a17ac1ff0382 0x88409b41c98392 0x8ec07a824084af 0x5b407b812085ef)) (q (w 0x974134412182e2 0x24c02e807085f3 0x87c11b405d812e 0x8ac0c28226812f) (w 0x51e043814685f7 0xbf60c980050399 0x89217fc129026d 0x79c0bc4225845e))) (q (q (w 0x4c15f41ef83de 0xc0613082688027 0x512179c07505e5 0xaac12a43038252) (w 0x940d542ab84a6 0xc1e0e58178860b 0xb8a0ebc19903ad 0x5fc11442e381a6)) (q (w 0x5ec112430981a6 0x4b60968144844b 0x99a185c1b70571 0xbe4139430d8266) (w 0x44033800685f3 0xc3e014800680cf 0x5e2188c10f02d1 0x94a189c1ff03fa)))) (q (q (q (w 0x4220ecc1d9039e 0x87c0ec403f807e 0xc5e0e781cc862b 0x3c608480f10215) (w 0x64a0d3c1cf034d 0x73e11d82390336 0xbde04b821f05ed 0x1a18cc0cd020d)) (q (w 0x34409e406580ca 0x8ec16682368637 0xa060888280859b 0x90e135822d0485) (w 0xc76006800f0455 0x66e11c819b0475 0x9f218fc1d90555 0x9a201dc2990076))) (q (q (w 0xc8e1378321863e 0x8aa17dc2fb0301 0x7440e64325843e 0x42c07280f083a3) (w 0xc9e0a9816c81cb 0x722105c1b50415 0x7dc14841c984ba 0xfe065803e8523)) (q (w 0x32e0e081c302f1 0x70600580110211 0x94077432980ca 0x33c06240ef8212) (w 0x9b4129832b84c2 0x1b418b432d843e 0xcbc1958254865f 0x25c11f821f065a)))))) (q (q (q (q (q (w 0x9b418a8179031a 0xc7e136831e862b 0xc7c1318315044d 0x31218ac17b043e) (w 0xcae130831f85b6 0x9b410f81770555 0x1b4003819105ee 0x9b418a832b04aa)) (q (w 0xc1a155c17f043e 0x39c04b8007031a 0x5fc13682ab01ea 0x72c00342ab82f6) (w 0x8ec0cd819102f2 0x5fc10f826d0556 0x8c4113419182f6 0x8fc19680c50397))) (q (q (w 0x9840bc818d012e 0x9b40c8825304be 0xbda0c8c17b043e 0xc0e6423f84da) (w 0x3d418f42ab8302 0x60c17e80970476 0x64410f826d02e6 0x644155826104be)) (q (w 0x4ac00342f784be 0xc1e113801505fb 0xc1c11182d50301 0x87c136825b0322) (w 0xb540be82fc85ab 0x87c13682f704b6 0x9b410f82dc85ab 0xaac0bb819285bb)))) (q (q (q (w 0x9b412980e5059a 0xb740628323043e 0xc7400a82e10462 0x954036800702fa) (w 0x87c13682d504a6 0x8bc0c040158322 0x4129831704ca 0x87c1368015000a)) (q (w 0x8bc135417d8322 0x97c0bc81830323 0x314073819b02fa 0x54092817d85b2) (w 0x520c1c21f04da 0x60c12a826102fa 0x31200ac21f04da 0x36413680e705be))) (q (q (w 0x54141821f0456 0x19c127813881cf 0x39c10f80150456 0x5f6069800680cf) (w 0x19c12a406d80da 0x8ac13680e700da 0x5f2033c015043e 0x96a036c22b0256)) (q (w 0x9b4073806d00ce 0xaa033c015043e 0x66c00a8283045e 0x5610f826d00ce) (w 0x8040df80430355 0x19e08c81708057 0x1b60ba81770389 0x312012c025020d))))) (q (q (q (q (w 0x5d60af80e782ba 0xc82012c0250211 0x334062417d84da 0x9f4054829a8307) (w 0x5cc0bb81f08153 0x25e13680968357 0x9fa054c0a9052d 0x4f20e2c20102ee)) (q (w 0x1ac12d42558016 0xa6c05c827c80d7 0x8dc01680ec84ff 0x77403840ed8472) (w 0x8e40cd824083bb 0xaae17d822a8483 0x9d216ac1f704e9 0x4409c42dd82a2))) (q (q (w 0x95216fc12905fe 0x61c135400d801a 0x44413e41878312 0xb86068813684ab) (w 0x1da17bc2450539 0x72413942fb80f6 0xaf413341c983e6 0x55c145814b03f2)) (q (w 0x5540a980c501b2 0xa720a9c129026e 0x20c1454157802a 0x7ce070829c8107) (w 0xac208ec11d02dd 0xc74155416f8082 0x9ce02380f083f3 0x72a15ec1ed04d1)))) (q (q (q (w 0x86a0e5c21f019a 0x73217ec201037e 0xc62183c25b03a6 0x6dc16240ef81de) (w 0x8640f280ca836f 0x43c17841e5842e 0x6ec15c821a858b 0xae218ac1fd03fe)) (q (w 0xc6610c821b03fe 0xc6c09b80250651 0xc82191c0d10643 0xae410b43218192) (w 0x79605a81e48653 0x592074c0e9028d 0x9dc0a2814901e6 0x21c16f8006828f))) (q (q (w 0x3641354149824e 0x5640ad807b018a 0x4a40a28139026e 0x5f20a4c2770292) (w 0xaca0b2c24f04a2 0xfa0bec26704ba 0x4a40e4403f8236 0xa2c0a8808104ee)) (q (w 0x1ec180408183ee 0x20409481470272 0x42a040c2970292 0x20414d4047808e) (w 0x50c03a830e8103 0x54c0948139028a 0x1d6040812704ee 0x8a2040c2770551))))))) (q (q (q (q (q (q (w 0xc04441478462 0xdc04740898002 0x35e06b813c8293 0x20604082ed000d) (w 0x2020e4c277039d 0x20614a81270252 0x49e0ad81590189 0x8f410481df0485)) (q (w 0xa2c0fb80a1021e 0xbfc14e80cf024e 0xa540408293002a 0x58407d808e8103) (w 0x8e407980ec811f 0x43c14940ed84ee 0xb14103824481f7 0x5414e814d04ea))) (q (q (w 0x206040829301f6 0xa6a06bc0d700f9 0x93413340818102 0x206040829681f7) (w 0x5b2093c03b0209 0x20c0a0415582aa 0x20e14e82950516 0x5b40a0c0f70189)) (q (w 0x58a0acc32702e2 0x5c40b580ab00ea 0x5860ba82c282b7 0x5860b080150105) (w 0x2040b0807502b1 0x99c12682d880eb 0x56606e80d5026e 0x5b20b0c0ab02e2)))) (q (q (q (w 0x9ac09e814b00f6 0x56c06e80d502fa 0x58405f80c10516 0xa4c14d808100ea) (w 0x1ee053828880eb 0x206144809d0515 0xb240f0820b04f5 0x27610280ff00ea)) (q (w 0x1d410481e10511 0x2640fb820501fe 0xa4417340a782da 0x29c0ae8133040a) (w 0x8240ef82f882b7 0x57c14880a70296 0x56c0538205018a 0x56c0ba808082b7))) (q (q (w 0x29c10280ff00ea 0x56e0578170814f 0x29c04e815d823e 0x8240ef82da813b) (w 0x814053809d0522 0x2960528288813b 0x2040ae816184fa 0x3fc03a80a7013a)) (q (w 0x47204ec297040a 0x6d412240a7815e 0x5ac08f80bc815f 0x2fc060816302da) (w 0x29e0af80a6817b 0x2f608f815b0179 0x9e2073c0e702d9 0x2f40ba40ff8496))))) (q (q (q (q (w 0x9f403c820502da 0xb2404c8081014a 0xc3a03cc1e100f2 0x5140a1813900c6) (w 0x9bc09482df02a6 0x99a03cc079014b 0x57c0b640bd81fe 0x47c057827c81ff)) (q (w 0xb0c0b88175021a 0xa7403c82890156 0x7ec13a4079802a 0xa2c0a78015053a) (w 0x89a03cc079052a 0x1e2055c0cf01ba 0x35c00e4079814a 0x80418a401d80fa))) (q (q (w 0x35e07a80c4815f 0x3860708111050d 0xc8a07ac0fd0481 0x1ec14b40fd8232) (w 0xa5c050828a80f7 0x46601683048143 0x9c2034c06900d5 0xbc414b406b847a)) (q (w 0x47e0b0829a823b 0x86a0a1c2bb02e1 0xa6a05ac1c3016a 0x26c14540a18142) (w 0x4b204dc2970512 0x214003412d81d2 0x51e0668146810b 0x3a607480850259)))) (q (q (q (w 0x9f2042c0870109 0x4e2043c28b013e 0x494062409f834e 0x27e04f8258825b) (w 0xc8c149414f824a 0x54a0adc10d02a7 0x56a088c10d0222 0x1da0a9c1690622)) (q (w 0x4220adc001000a 0x3360668147034a 0x1160238045000d 0x64a023c09d054d) (w 0x80414c409d8332 0x3fe05980fe82bf 0x9aa0b0c2e10525 0xc0a009c13d0026))) (q (q (w 0x7fc0a4416384de 0x5a600781808293 0xbfa05ac1eb0169 0x80410c417581a2) (w 0x75404a417d837e 0x1ee03d829a834b 0xc4c17a80b10651 0x6d60f78076834f)) (q (w 0x5ac07980d1020d 0x49417040f3822a 0x41c07980c4820f 0x1e414d40f381fa) (w 0xa5c0a8815281fb 0xb041778306820f 0x6fe0a58310822b 0x21414541cf8526)))))) (q (q (q (q (q (w 0x5d40e7408585be 0xa5c083808502c6 0x58e0f6826a810b 0xaac000831d01c9) (w 0x21414a40e581a2 0x73e15c826a810b 0x6bc11182fb04d5 0x440038179031e)) (q (w 0x6bc0cb81ac83ab 0x20e0598082832f 0x65c111826b03e2 0x8940bc81d500e6) (w 0x9e4136825f0492 0x27e110809e8167 0x2cc0cbc26904ce 0x5b4059c1350526))) (q (q (w 0x75606a80c501ee 0x2ce0ea80b302e1 0x4d40598261032d 0x41614281048167) (w 0x12408280b702b5 0x1e401c8011018e 0x1440b640118526 0x27c134403982d6)) (q (w 0xe409a8133061a 0x5c2024c0b30022 0x12413f82cb0282 0x2cc008804f0072) (w 0x3dc096401180f2 0x4dc165816d02e2 0xe603c804f04fe 0xa4c168808301f9)))) (q (q (q (w 0x48406e80bc8093 0x4dc01c804902e2 0x38409f40118022 0x7cc08040398502) (w 0x2e401c8049852a 0x5c406a81408073 0x48c063814b0072 0x5ac08680488073)) (q (w 0x12409780388093 0x4e409e80c70526 0x1e414d82d10022 0x5b2008c0f30532) (w 0x57c07e4039855a 0xa5a008c0a50022 0x2c40a44049810e 0x14613780e8809f))) (q (q (w 0x9a41108261029d 0x31401c830d0266 0x5640b8816d01ee 0x5417b403982e2) (w 0x9fc00881b30222 0x4607e8039040a 0x24201cc25f04d1 0x47414a4079811e)) (q (w 0x6840ce82368107 0x44c13e408f84ee 0x3ea041c083052e 0x324190813701ba) (w 0x2fc0c180ee8123 0x5340a8828c813f 0x3ac022810a814b 0xb84068807300ca))))) (q (q (q (q (w 0x35c11d40458636 0x19c0544065846e 0x95409340678132 0x312059c0cb0376) (w 0xa2a05bc1170236 0x70c0d340b985ba 0x2d40eb40bd8632 0x80401582fd03ca)) (q (w 0x8bc03582648057 0x2e2035c15703ea 0x4414b81f50626 0x2d40f4806a816b) (w 0x7b417e406b82ae 0x21e04c80870136 0x24a05ac1690451 0x1401880710262))) (q (q (w 0x35e00882968173 0x3860cf819905a5 0x6ba074c2c50549 0x65401381c70082) (w 0x417981f102ee 0x9e184822f02fe 0x1c40b382b70129 0x35c18d813b024a)) (q (w 0x3840f182df0112 0x440e280bb0132 0x5bc13182bd0006 0xae418582d3033a) (w 0x5fc0698325004e 0xc2c158800b0612 0x5fc0698325004e 0x6c408782468007)))) (q (q (q (w 0xa4c0bb81950352 0xbcc139800d03e2 0x8b411780030402 0x406b82df0612) (w 0x60bf80d3064a 0x34c09b824d04d1 0xa72000c00105c6 0x4a408a40038206)) (q (w 0xcc08c802e801b 0x7e01e801f031e 0x85a013c0f50471 0xc1a017c219036e) (w 0x2440554033824a 0x57405380e68083 0x87401c80ca8123 0x26401cc06b03da))) (q (q (w 0x1ae050809b0092 0x1ae03581070515 0x2640408091023d 0x1ec1028075040a) (w 0x2a2040c20500ea 0xb841918125016e 0x20604082050022 0xb841918125016d)) (q (w 0x1d402182028123 0x2ae100806c814f 0x8aa05dc24d04ad 0x73405d825b026a) (w 0xbcc0c0801d00e6 0x84c108820104ee 0x58c15e80ab0312 0xaf412f80ca803b)))))))) (q (q (q (q (q (q (w 0x17c09c401d803a 0x98400e807100b6 0x76108826904be 0x22415580c70165) (w 0x3407280790526 0x83c10080ff0176 0x98413b80c50426 0x9a412f826b0462)) (q (w 0x6f200ec01d0422 0x31400e806b02aa 0x8c4134821304c2 0x17200ec21104d6) (w 0xa2202ec0f901ee 0xc0202fc27d0146 0x18412d407183da 0x1e6052828e80c3))) (q (q (w 0x226054803d000d 0x1e603c80a50545 0xc92037c06f0119 0x18404a408d81a6) (w 0x23c076812b00d2 0x64c04e8235000e 0x9b400682cd0392 0x7340e881a4801b)) (q (w 0x25405681dc80c3 0x8bc18940698126 0x9c030825300d2 0xcc0328021005a) (w 0x1ac0068005056a 0x36410f826d0402 0x344008808d0506 0x73a002c2d1064a)))) (q (q (q (w 0x61410f826d0336 0x9b410f819b02f2 0x594167400d800a 0x87c136800d03a6) (w 0x5ec0c68178801b 0x1416b81808043 0x841758173004f 0x25c002821f04da)) (q (w 0x8040d182148043 0x5dc0ec81db05d6 0x87c13680970042 0x5cc11f4005800a) (w 0x160068005046a 0x14013820105a1 0x644189806a800b 0xc4a006c20d0022))) (q (q (w 0x7b4135821d0466 0x17c14b402180d6 0xdc05a8052804f 0x80400e80990572) (w 0x36c06a802703d2 0x132016c2bb01ba 0x15c02c800f0062 0xc4c00d82330316)) (q (w 0x9a410e825f03fe 0x13a007c201003a 0x5c02680230172 0xae401b805900aa) (w 0xb4007820d03c6 0x74100806b004e 0x4403d80110132 0xfc15f8146801f))))) (q (q (q (q (w 0x4403d8201004e 0x14404f4017801e 0x6c02c808b0396 0xaec01381ff007e) (w 0x26400e806b043a 0x1ec134825f0182 0x3e008800f002e 0x70405380890095)) (q (w 0x5e03a80250212 0x16c00b801d0041 0x37c06e807f00fa 0x2fc0a182a104d6) (w 0x15a00bc00f0132 0x46c00c80430372 0x1d404c820300ce 0x3c00b81e703da))) (q (q (w 0x1d402080cc801f 0x7b416d40178406 0x4c1144017802e 0x4e1008231019e) (w 0x11c00cc2c901d1 0x1dc09e80c90526 0x4400781290256 0x80c000801703be)) (q (w 0x6fc0a2401b8026 0xa4c03180470032 0x4dc09c80c9036a 0x9dc10180010036) (w 0x6ac0ef8011001e 0x3e16d80170026 0x4e01781eb0625 0x86c10b81fd0375)))) (q (q (q (w 0x4e2009c0ad0026 0x17200bc0730256 0xac04d40198186 0x6e04c80a10092) (w 0xc0417282ef062d 0x8e18d82928043 0xa4a012c0f10525 0x84062402b8086)) (q (w 0x54a010c00f04ee 0xb614b8085029a 0x7a40f180190011 0xc4a004c035043a) (w 0x84004820d0322 0x1ec04d8027003a 0x44007802d0132 0x1d404880828013))) (q (q (w 0x20414d400f8012 0x1d2007c011001e 0x3e004800f02ea 0x740f6800d0439) (w 0x3c004806b015a 0xab403740098022 0x2dc014803102b6 0x42407882af0636)) (q (w 0x9e2006c04301a2 0x5f4013400f8012 0x4e00480990026 0x6b200cc25f05d1) (w 0x24163401d8012 0xa6004829e8043 0x2f2016c0090631 0x2400f402f8012)))))) (q (q (q (q (w 0x7e08482928013 0xa4a018c0d10525 0xabc149403381c6 0xde0228292806b) (w 0xa4a01fc0b70525 0x34149401b8036 0x106058802e801b 0x4e04c80af0025)) (q (w 0x6a021c0110105 0x5ec0bc401b8026 0x49401f8042808b 0x7e018801f02c2) (w 0x7e00f802b0085 0xae000803700f5 0x264054800d0141 0x3600f80110056))) (q (q (w 0xcc03881ed063d 0x8c01a802502b6 0x4400d40258062 0xa5a006c01f001a) (w 0x11200dc295058a 0x260dc801d0012 0x3600680110035 0x3403d8017000d)) (q (w 0x22000c0110002 0x2a4000803d0032 0x6008800d00f6 0xa5c0008013010d) (w 0xb52000c011001a 0x4414b8295029a 0x1e14d8015053a 0x1c008804100f1)))) (q (q (w 0x56a004c0d702a6 0x7e40258249057a 0x2401180250016 0x4018800f002a) (w 0x43c001400b800e 0xec003800501ae 0xe000800b0012 0x1601780390135)) (q (w 0x1b40c3802902f1 0x124013802d03da 0x26400080110152 0x1400340018006) (w 0xc04c80110002 0x42 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2404177 : (runProg 5 (evenMask 217) (s2404177,get4 s2404177 0) p2404177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  intro h15 h31 h55 h79 h92 h95 h107 h109 h119 h120 h123 h126 h128 h136
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u65 := Z2
  have u82 := Z884
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u66 := Z3894
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u43 := (R (R (R Z3970 u15 15) u79 79) u107 107)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u56 := (R (R (R Z3977 u15 15) u79 79) u120 120)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u61 := (R u63 (R u62 (R u45 Z3127 45) 62) 63)
  have u64 := (R u63 (R u62 (R u56 Z3266 56) 62) 63)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u59 := (R (R (R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u61 61) 63) u64 64) u191 191)
  have u60 := (R u63 (R u59 (R u43 Z3024 43) 59) 63)
  have u57 := (R u63 (R u59 (R u43 Z3030 43) 59) 63)
  have u51 := (R u63 (R u59 (R u43 Z3035 43) 59) 63)
  have u27 := (R u63 (R u59 (R u43 Z3037 43) 59) 63)
  have u91 := (R (R (R Z3964 u15 15) u27 27) u79 79)
  have u115 := (R (R (R Z3975 u15 15) u51 51) u79 79)
  have u121 := (R (R (R Z3978 u15 15) u57 57) u79 79)
  have u124 := (R (R (R Z3979 u15 15) u60 60) u79 79)
  have good : Claims4 f s2404177 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z2416 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z618,Z3902,Z618,Z618⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R Z1794 u97 97) u107 107)⟩,⟨⟨(R u65 Z227 65),(R u115 Z2624 115),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z793,Z4025,Z793,Z793⟩,(R Z1231 u120 120),(R u98 Z1950 98)⟩,⟨⟨Z333,(R (R (R Z2805 u114 114) u120 120) u126 126),Z333,Z333⟩,(R u82 Z907 82),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2052⟩,⟨⟨(R u65 Z441 65),(R u124 (R u121 Z2995 121) 124),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1038,(R Z1548 u126 126),(R u43 Z2230 43)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z2458 u47 47) u64 64) u176 176),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z3919 u15 15) u79 79),(R (R Z670 u79 79) u109 109),(R (R Z670 u79 79) u109 109)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z1837 98)⟩,⟨⟨(R u65 Z237 65),(R (R (R u115 Z2645 115) u119 119) u123 123),(R u65 Z237 65),(R u65 Z237 65)⟩,Z797,(R u121 (R u91 Z1274 91) 121),(R Z2007 u119 119)⟩,⟨⟨(R Z347 u79 79),(R u121 Z2943 121),(R Z347 u79 79),(R Z347 u79 79)⟩,(R u91 Z948 91),(R Z1499 u95 95),Z2064⟩,⟨⟨(R u65 Z449 65),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1063,(R (R (R Z1630 u31 31) u64 64) u160 160),(R u124 Z2266 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2466,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z720,Z3952,Z720,Z720⟩,(R u56 Z1192 56),Z1894⟩,⟨⟨Z275,(R u124 (R u115 Z2682 115) 124),Z275,Z275⟩,Z818,(R u82 Z1331 82),Z2011⟩,⟨⟨Z387,(R u121 Z2958 121),Z387,Z387⟩,(R u115 (R u91 Z961 91) 115),(R u62 Z1516 62),(R u98 Z2148 98)⟩,⟨⟨(R Z509 u66 66),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1103 82),(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2271 u107 107)⟩⟩,⟨⟨⟨Z184,(R Z2485 u128 128),Z184,Z184⟩,⟨Z777,(R (R Z3969 u15 15) u79 79),Z777,Z777⟩,Z1213,(R u98 Z1936 98)⟩,⟨⟨Z300,(R Z2748 u119 119),Z300,Z300⟩,Z823,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2041⟩,⟨⟨Z405,(R (R u121 Z2962 121) u123 123),Z405,Z405⟩,(R u82 Z1000 82),Z1532,(R u98 Z2157 98)⟩,⟨⟨Z565,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z565,Z565⟩,(R u82 Z1114 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u62 (R u45 Z2339 45) 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z2430 u79 79) u107 107) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u45 Z628 45),Z3903,(R u45 Z628 45),(R u45 Z628 45)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),(R u98 Z1827 98)⟩,⟨⟨(R u65 Z231 65),(R u115 Z2630 115),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z794,Z4050,Z794,Z794⟩,Z1235,Z1985⟩,⟨⟨Z336,(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),Z336,Z336⟩,(R u82 Z910 82),(R Z1495 u95 95),Z2055⟩,⟨⟨(R u65 Z443 65),(R u124 Z3111 124),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1052,(R Z1551 u126 126),(R u124 Z2261 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z2459 u47 47) u64 64) u176 176),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z717,(R (R Z3940 u15 15) u79 79),Z717,Z717⟩,(R (R Z1181 u95 95) u119 119),Z1850⟩,⟨⟨(R u65 Z238 65),(R (R (R u115 Z2646 115) u119 119) u123 123),(R u65 Z238 65),(R u65 Z238 65)⟩,Z815,(R u121 (R u91 Z1277 91) 121),(R Z2008 u119 119)⟩,⟨⟨(R Z348 u79 79),(R u121 Z2945 121),(R Z348 u79 79),(R Z348 u79 79)⟩,Z949,Z1500,(R u121 Z2100 121)⟩,⟨⟨(R u65 Z450 65),(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1065,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2267⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2470,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z721,(R (R Z3963 u15 15) u79 79),Z721,Z721⟩,(R u56 Z1202 56),(R (R Z1900 u97 97) u109 109)⟩,⟨⟨Z277,(R u124 Z2693 124),Z277,Z277⟩,Z819,(R u82 Z1332 82),(R u56 Z2021 56)⟩,⟨⟨Z401,(R (R u121 Z2959 121) u123 123),Z401,Z401⟩,(R u115 (R u91 Z963 91) 115),Z1527,(R u98 Z2151 98)⟩,⟨⟨(R u91 Z541 91),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u82 Z1107 82),(R u98 Z1735 98),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173)⟩⟩,⟨⟨⟨Z186,(R Z2486 u128 128),Z186,Z186⟩,⟨Z789,(R (R Z3972 u15 15) u79 79),Z789,Z789⟩,Z1214,(R u98 Z1937 98)⟩,⟨⟨Z310,(R Z2752 u119 119),Z310,Z310⟩,(R Z824 u79 79),(R (R (R u91 Z1391 91) u92 92) u123 123),Z2042⟩,⟨⟨(R u65 Z434 65),(R (R u121 Z2964 121) u123 123),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1008 82),Z1534,(R u98 Z2160 98)⟩,⟨⟨Z598,Z3895,Z598,Z598⟩,(R u82 Z1119 82),(R u115 Z1778 115),(R u62 Z2345 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2435,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z650,Z3909,Z650,Z650⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u98 Z1828 98)⟩,⟨⟨(R u65 Z232 65),(R (R (R u115 Z2641 115) u119 119) u123 123),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z795,Z4056,Z795,Z795⟩,(R u121 (R u91 Z1265 91) 121),Z2002⟩,⟨⟨Z342,(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184),Z342,Z342⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1496 u95 95),(R Z2060 u120 120)⟩,⟨⟨(R u65 Z446 65),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1053,(R Z1552 u126 126),Z2262⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2462,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z718,Z3945,Z718,Z718⟩,Z1182,Z1881⟩,⟨⟨(R u65 Z239 65),Z2647,(R u65 Z239 65),(R u65 Z239 65)⟩,Z816,(R u121 Z1280 121),(R Z2009 u119 119)⟩,⟨⟨(R Z352 u79 79),(R u121 Z2947 121),(R Z352 u79 79),(R Z352 u79 79)⟩,(R u115 Z950 115),(R u62 Z1504 62),(R (R (R Z2112 u97 97) u107 107) u109 109)⟩,⟨⟨(R u65 Z452 65),(R u127 (R u121 Z3161 121) 127),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1070 u81 81),(R (R (R Z1655 u92 92) u95 95) u128 128),(R u124 Z2268 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z2482 u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z722,(R (R Z3965 u15 15) u79 79),Z722,Z722⟩,Z1210,(R (R Z1903 u97 97) u109 109)⟩,⟨⟨Z287,Z2736,Z287,Z287⟩,Z821,(R u91 Z1381 91),(R u56 Z2031 56)⟩,⟨⟨Z403,(R (R u121 Z2960 121) u123 123),Z403,Z403⟩,(R u82 Z997 82),Z1528,(R u98 Z2152 98)⟩,⟨⟨(R u91 Z546 91),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u82 Z1109 82),(R u98 Z1736 98),Z2329⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z2487 u128 128),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z790,(R (R Z3976 u15 15) u79 79),Z790,Z790⟩,Z1222,(R u98 Z1938 98)⟩,⟨⟨Z330,(R u62 (R u56 Z2755 56) 62),Z330,Z330⟩,(R Z825 u79 79),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2044⟩,⟨⟨(R u65 Z437 65),Z2965,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1009 82),Z1538,(R u98 Z2163 98)⟩,⟨⟨(R Z616 u92 92),(R (R Z3897 u15 15) u79 79),(R Z616 u92 92),(R Z616 u92 92)⟩,(R u82 Z1120 82),(R u115 Z1782 115),Z2368⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2450,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z652,Z3913,Z652,Z652⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z1836 98)⟩,⟨⟨(R u65 Z233 65),(R (R (R u115 Z2642 115) u119 119) u123 123),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z796,Z4070,Z796,Z796⟩,(R u91 Z1273 91),(R Z2005 u119 119)⟩,⟨⟨Z345,(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184),Z345,Z345⟩,Z917,(R Z1497 u95 95),(R Z2063 u120 120)⟩,⟨⟨(R u65 Z447 65),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1059,Z1606,(R u124 Z2265 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2463,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z719,Z3946,Z719,Z719⟩,(R u56 Z1191 56),Z1882⟩,⟨⟨Z244,(R u124 (R u115 Z2681 115) 124),Z244,Z244⟩,Z817,(R u82 Z1319 82),(R Z2010 u119 119)⟩,⟨⟨Z353,(R u121 Z2948 121),Z353,Z353⟩,(R u115 (R u91 Z952 91) 115),(R u62 Z1510 62),(R u98 Z2145 98)⟩,⟨⟨Z497,(R u127 (R u121 Z3163 121) 127),Z497,Z497⟩,(R Z1074 u81 81),(R (R Z1656 u95 95) u128 128),(R u124 Z2269 124)⟩⟩,⟨⟨⟨Z173,(R Z2484 u128 128),Z173,Z173⟩,⟨Z723,(R (R Z3966 u15 15) u79 79),Z723,Z723⟩,Z1211,(R u98 Z1932 98)⟩,⟨⟨Z288,(R Z2747 u119 119),Z288,Z288⟩,Z822,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2039⟩,⟨⟨Z404,(R (R u121 Z2961 121) u123 123),Z404,Z404⟩,(R u82 Z999 82),Z1529,(R u98 Z2154 98)⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R u127 Z3255 127),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,(R u82 Z1113 82),(R u98 Z1739 98),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R u121 (R u115 Z2525 115) 121),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z791,Z4019,Z791,Z791⟩,Z1225,(R u98 Z1942 98)⟩,⟨⟨Z332,Z2789,Z332,Z332⟩,(R u82 Z906 82),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2046⟩,⟨⟨(R u65 Z440 65),(R u124 (R u121 Z2994 121) 124),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1012 82),Z1540,Z2223⟩,⟨⟨(R Z617 u92 92),Z3900,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1129,(R u115 Z1791 115),Z2370⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2404177 ok2404177)
