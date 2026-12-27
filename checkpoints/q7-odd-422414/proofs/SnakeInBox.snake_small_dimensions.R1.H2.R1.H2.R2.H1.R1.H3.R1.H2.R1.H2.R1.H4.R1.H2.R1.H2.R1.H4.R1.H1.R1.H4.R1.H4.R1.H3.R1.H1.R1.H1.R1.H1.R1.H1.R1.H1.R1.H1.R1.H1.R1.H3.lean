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
private def s2577891 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 6715398561535624495238) (lf 114912858284177) (lf 83572547584016)) (node (lf 113809185431691) (lf 97318524493969) (lf 53332555816989) (lf 11677319198)) (node (lf 100615582834823) (lf 138001260044443) (lf 1049465172316979368) (lf 123157516910646)) (node (lf 18144022470673) (lf 5973352521) (lf 136905641074869) (lf 737366))) (node (node (lf 10134560903) (lf 96218878664843) (lf 133055135768770) (lf 15369109520)) (node (lf 114908697043081) (lf 133602810945683) (lf 15034212558) (lf 1015838)) (node (lf 972865490711134356) (lf 106115557187741) (lf 1126029664986939562) (lf 15369453626)) (node (lf 53328528744465) (lf 129206509478091) (lf 16846250171) (lf 16643981402))) (node (node (lf 900812294652502150) (lf 12684992683) (lf 9003002018649834406036) (lf 10201251864)) (node (lf 5570453523) (lf 1098981675319574676) (lf 1013431976446263456) (lf 15436374118)) (node (lf 102814874558603) (lf 12953551008) (lf 843823) (lf 12885819456)) (node (lf 1008911880453030032) (lf 14027432077) (lf 3244315) (lf 16644874360))) (node (node (lf 7453250302387237781643) (lf 96218744414351) (lf 136903762026649) (lf 105563585773596)) (node (lf 99516339658901) (lf 66524816023607) (lf 1892455) (lf 11677679662)) (node (lf 121508719730837) (lf 1745097) (lf 134706483585203) (lf 917571)) (node (lf 1482925) (lf 8191291231262545068174) (lf 3162443) (lf 16241361010)))) (node (node (node (lf 1597575) (lf 3825541159) (lf 941365585509941392) (lf 10939924496)) (node (lf 113811198697611) (lf 864788446912544936) (lf 68725987057749) (lf 548894)) (node (lf 100065692762246) (lf 1126003273486385306) (lf 7181262891) (lf 12214730806)) (node (lf 35736342749209) (lf 15638012103) (lf 66528238960728) (lf 15704342614))) (node (node (lf 11208351879) (lf 129204227498123) (lf 7852466261) (lf 133050571571216)) (node (lf 114910844690577) (lf 133603213598867) (lf 53332488618016) (lf 12482723875)) (node (lf 1269787) (lf 106115557073053) (lf 110016382146554406048989228) (lf 133053390143546)) (node (lf 106113677893785) (lf 927853687049044106) (lf 68727262117948) (lf 128657893703776))) (node (node (lf 2885902347) (lf 11879686285) (lf 47834259308566) (lf 126454038577176)) (node (lf 14161191059) (lf 30790016876566) (lf 106993846205060452603936802) (lf 16241680498)) (node (lf 102264984453258) (lf 614467) (lf 7584194609) (lf 13825065027)) (node (lf 811043) (lf 8707854109071898132620) (lf 3309861) (lf 15435956326))) (node (node (lf 112710479126669) (lf 96218677297294) (lf 136903761928345) (lf 10469687324)) (node (lf 954862087250813074) (lf 33539064487963) (lf 128108608413863) (lf 126455514972206)) (node (lf 8117414157133615939732) (lf 1026937276964864194) (lf 1126034063570518194) (lf 1015875)) (node (lf 1368103) (lf 999912930287337614) (lf 3342675) (lf 1368103)))) (node (node (node (lf 1335443) (lf 15637749927) (lf 1728595) (lf 105562780467216)) (node (lf 927837190347636870) (lf 63225878470707) (lf 68725987057693) (lf 737310)) (node (lf 3246879176145877778440) (lf 35738222026781) (lf 130307900137643) (lf 105565599039546)) (node (lf 53330676293663) (lf 15638143177) (lf 136905574121688) (lf 1015894))) (node (node (lf 13356032135) (lf 129205167022219) (lf 16443416787) (lf 10200793112)) (node (lf 7674638256168252850316) (lf 7852171315) (lf 123710025179345) (lf 1597603)) (node (lf 50031738724379) (lf 1581121) (lf 925803) (lf 113262583201856)) (node (lf 123708011454621) (lf 7315497035) (lf 3162371) (lf 15033401440))) (node (node (lf 11476770955) (lf 15906218125) (lf 53332287348809) (lf 136349643374616)) (node (lf 12013756563) (lf 12282380454) (lf 8929278099347788546210) (lf 1335420)) (node (lf 121506840682651) (lf 1663171) (lf 63779392733266) (lf 737347)) (node (lf 1859747) (lf 114912858300615) (lf 3162419) (lf 15704391786))) (node (node (lf 1171471) (lf 62125695688721) (lf 51133398278171) (lf 15369207836)) (node (lf 47830836387863) (lf 32438948806682) (lf 1044962122311188646) (lf 136351119769646)) (node (lf 18144022454295) (lf 56630687883271) (lf 2007157) (lf 123159127523406)) (node (lf 96218610196615) (lf 62128917192781) (lf 3309933) (lf 96218610196615)))) (node (node (node (lf 2617319431) (lf 1400875) (lf 63227757748243) (lf 9664380944)) (node (lf 97316511015049) (lf 100617462112403) (lf 123160135106716) (lf 15704342558)) (node (lf 119307817394325) (lf 68723839311917) (lf 138004481532075) (lf 12482953274)) (node (lf 35736342732817) (lf 1663051) (lf 16712007896) (lf 15435874394))) (node (node (lf 92919001391241) (lf 8633913991695749628042) (lf 14564368533) (lf 102264782405656)) (node (lf 3422724115) (lf 16443154611) (lf 123709622460577) (lf 737315)) (node (lf 50029859659787) (lf 35737886392352) (lf 876647) (lf 12885729344)) (node (lf 123708011454609) (lf 15906480331) (lf 3326211) (lf 917605))) (node (node (lf 13624270987) (lf 3154436111) (lf 66526426882073) (lf 10940022812)) (node (lf 10182981059645553156114) (lf 100617260679318) (lf 1876195) (lf 11677491246)) (node (lf 121506572230797) (lf 1646787) (lf 138005152948451) (lf 1876163)) (node (lf 1482915) (lf 113813078204559) (lf 3227973) (lf 16241279088))) (node (node (lf 25840603750411) (lf 62126769446929) (lf 50033282596890) (lf 133051376877596)) (node (lf 30238650327047) (lf 138001394393259) (lf 136904835915977) (lf 13087719478)) (node (lf 17594266599438) (lf 927851487757353094) (lf 112434676557187076642734132) (lf 13825343566)) (node (lf 100617059360903) (lf 62128917192721) (lf 3342709) (lf 100617059360903))))) (node (node (node (node (lf 1138823) (lf 8486285992611741450374) (lf 123709085573265) (lf 85771570872336)) (node (lf 96216999387271) (lf 106114751783057) (lf 68725718605909) (lf 12214255646)) (node (lf 83573018345606) (lf 846779546229620890) (lf 1117020815994978472) (lf 15369420854)) (node (lf 35736342749213) (lf 7047028745) (lf 1103514964915290292) (lf 15033172054))) (node (node (lf 11208302727) (lf 129204361732267) (lf 116562394103954) (lf 126453501706256)) (node (lf 114910844559501) (lf 102816619585683) (lf 1843297) (lf 11677319203)) (node (lf 972861642219094152) (lf 103916399665309) (lf 1126029114627145898) (lf 126456320278586)) (node (lf 53330676293657) (lf 113813212455051) (lf 138004951548090) (lf 1015898))) (node (node (lf 1138699) (lf 11611234445) (lf 48384350765126) (lf 10201284632)) (node (lf 10134659219) (lf 1499191) (lf 1013430876934635680) (lf 15704809578)) (node (lf 85772310036618) (lf 106115489988768) (lf 647215) (lf 133053792796736)) (node (lf 319523) (lf 15906611405) (lf 3326235) (lf 1015909))) (node (node (lf 86321394720907) (lf 96768768688294) (lf 136904298930377) (lf 10469531676)) (node (lf 117108525703317) (lf 66524279136281) (lf 6912794663) (lf 123156980039726)) (node (lf 121508719730829) (lf 1876169) (lf 138005018599603) (lf 1597552)) (node (lf 1876141) (lf 936862535504150670) (lf 3195211) (lf 16644014200)))) (node (node (node (lf 1204363) (lf 3825606697) (lf 1008921229322190992) (lf 95667175669776)) (node (lf 113811198697607) (lf 797232803100295312) (lf 53332555767837) (lf 1597470)) (node (lf 1253401) (lf 1126002723126591642) (lf 138004616012003) (lf 133053121708086)) (node (lf 53328528793625) (lf 14564335817) (lf 66528238829624) (lf 917590))) (node (node (lf 13355835527) (lf 102816082649227) (lf 7852433429) (lf 136349106503696)) (node (lf 6493974569610265067656) (lf 6863008549520194945170) (lf 53332220182560) (lf 12483584058)) (node (lf 17044376608779) (lf 864795044787683500) (lf 130307900154029) (lf 136351925076026)) (node (lf 123705863938201) (lf 1053954476615417994) (lf 68726725247036) (lf 15033303136))) (node (node (lf 5033385995) (lf 15906250925) (lf 1777753) (lf 128653061865496)) (node (lf 10403111059) (lf 30239925518358) (lf 133606435250403) (lf 16643981347)) (node (lf 1286173) (lf 680003) (lf 7583965233) (lf 13826023502)) (node (lf 1368227) (lf 1695823) (lf 3326245) (lf 133056342933606))) (node (node (lf 112711552966797) (lf 1450033) (lf 1117015867454554312) (lf 10469720092)) (node (lf 954862087519248530) (lf 32989308665898) (lf 127008828350631) (lf 128654538260526)) (node (lf 8117414157133615939724) (lf 1630279) (lf 1126034063570387122) (lf 1597564)) (node (lf 30239724199943) (lf 1712209) (lf 3318163) (lf 30239724199943)))) (node (node (node (lf 1597587) (lf 11879653513) (lf 50033618231379) (lf 9664225296)) (node (lf 1187857) (lf 92487031301390908245950482) (lf 123709890928797) (lf 15033171998)) (node (lf 88520954929301) (lf 68723839311931) (lf 138004481728715) (lf 12482797626)) (node (lf 18143888220177) (lf 14564270217) (lf 16712106216) (lf 15033172058))) (node (node (lf 7305658333200028598407) (lf 6862972516324592599178) (lf 14295916693) (lf 10939990040)) (node (lf 7674638256168252850312) (lf 7852236853) (lf 123710025179297) (lf 13825761358)) (node (lf 32437673615379) (lf 35738222010417) (lf 925799) (lf 12885606464)) (node (lf 106113677861009) (lf 7315529805) (lf 3187075) (lf 15435874405))) (node (node (lf 13624254603) (lf 1433647) (lf 66526963769431) (lf 10201563160)) (node (lf 14161240211) (lf 12282380438) (lf 827491) (lf 100067235512366)) (node (lf 86322065875085) (lf 1728707) (lf 63779392733234) (lf 1597530)) (node (lf 10773348927599370633250) (lf 114912858300559) (lf 3326259) (lf 133056611369066))) (node (node (lf 17043571204103) (lf 35737416605713) (lf 50583642456138) (lf 126454307012636)) (node (lf 47832447000599) (lf 103916399648939) (lf 127558852591782) (lf 11677958190)) (node (lf 144132232251097102) (lf 127007486189767) (lf 68727597867123) (lf 15369617486)) (node (lf 127005338443943) (lf 53331750395921) (lf 3211631) (lf 127005338443943)))) (node (node (node (lf 2617368583) (lf 58827831894059) (lf 102158438002440724053245970) (lf 9664413712)) (node (lf 114908697059465) (lf 133602945179827) (lf 123160135041180) (lf 917534)) (node (lf 119307817394313) (lf 68723839311901) (lf 1126029664987136202) (lf 12482986042)) (node (lf 53328528777233) (lf 58829979623499) (lf 136905574121688) (lf 15704342618))) (node (node (lf 110511187435657) (lf 3288703019) (lf 16443482325) (lf 105563317338136)) (node (lf 5570224147) (lf 12685058197) (lf 1013431976714764496) (lf 1335386)) (node (lf 50031738740763) (lf 106115557105825) (lf 876623) (lf 15369502784)) (node (lf 864779649611399312) (lf 13758980237) (lf 3350935) (lf 1876080))) (node (node (lf 11476885643) (lf 97318524510375) (lf 66526963769369) (lf 95667980976156)) (node (lf 86321931657363) (lf 35737953558581) (lf 1908965) (lf 13087653934)) (node (lf 121508719763613) (lf 1679555) (lf 138005152948403) (lf 15436636262)) (node (lf 1417385) (lf 122609439694991) (lf 3260741) (lf 16643981424))) (node (node (lf 25840603750407) (lf 106114751783085) (lf 1810525) (lf 136349911810076)) (node (lf 47830836371463) (lf 102816351084699) (lf 136904835915945) (lf 113261912113206)) (node (lf 17044175241230) (lf 1035937878814244998) (lf 136905641320661) (lf 133054732320846)) (node (lf 127005875364007) (lf 123709085573325) (lf 3252619) (lf 127005875364007))))) (node (node (node (node (lf 1204359) (lf 8486322021408760414342) (lf 123709085556881) (lf 9663922192)) (node (lf 113809185431687) (lf 106114751766673) (lf 68725718605901) (lf 12482723870)) (node (lf 100065759912082) (lf 1126003273486450858) (lf 1925227) (lf 126456051843126)) (node (lf 53328528793629) (lf 14027399367) (lf 1117027413064843444) (lf 1876054))) (node (node (lf 13355786375) (lf 102815948431499) (lf 133055068520594) (lf 128652524994576)) (node (lf 114909770817673) (lf 133603213631667) (lf 53332488683600) (lf 11678277678)) (node (lf 972865490711134344) (lf 103916399599773) (lf 1941613) (lf 128655343566906)) (node (lf 53330676293649) (lf 129206375243915) (lf 68727262249052) (lf 15369764960))) (node (node (lf 1812062219) (lf 15906218155) (lf 48384350765078) (lf 123155503644696)) (node (lf 10403094675) (lf 30790016974886) (lf 1859683) (lf 917539)) (node (lf 102265051635858) (lf 12953452704) (lf 13503521123394619293742) (lf 136352327729216)) (node (lf 352291) (lf 14832738445) (lf 3178789) (lf 1876092))) (node (node (lf 112709673787531) (lf 96768768688270) (lf 123709622395033) (lf 13087506460)) (node (lf 117110136316053) (lf 66524816023577) (lf 128108608643271) (lf 11677769774)) (node (lf 6936696433977169445004) (lf 1745101) (lf 133605898215603) (lf 16241942642)) (node (lf 1876149) (lf 999913480378728590) (lf 3244363) (lf 1876149)))) (node (node (node (lf 1335435) (lf 11879653543) (lf 1008921229322158224) (lf 100065222246416)) (node (lf 783705509597364358) (lf 864788446778294416) (lf 68725987057741) (lf 13825064990)) (node (lf 31338296188951) (lf 1548349) (lf 130307900334283) (lf 136351656640566)) (node (lf 35736342749201) (lf 15638077641) (lf 66527433523256) (lf 16241279062))) (node (node (lf 11208417415) (lf 129205167055019) (lf 14564368595) (lf 9664692240)) (node (lf 7674566190327676371080) (lf 8929043885775664726162) (lf 123710025212121) (lf 12885426211)) (node (lf 32437673631771) (lf 851282596235411612) (lf 130307833233580) (lf 12483264570)) (node (lf 106113677893777) (lf 1679437) (lf 2056415) (lf 133055940280416))) (node (node (lf 9597722763) (lf 12684992653) (lf 53332287348821) (lf 10201464856)) (node (lf 12013723795) (lf 100617327796375) (lf 8634112179769926238370) (lf 16644333688)) (node (lf 88521223397525) (lf 811075) (lf 1990771) (lf 704579)) (node (lf 1400995) (lf 5436465227) (lf 3309863) (lf 136354877866086))) (node (node (lf 918828891648401546) (lf 35737416622097) (lf 1008925627771322520) (lf 123155772080156)) (node (lf 1237015) (lf 32989308665882) (lf 127558852821190) (lf 11677859886)) (node (lf 8117414155484147122316) (lf 56630687899719) (lf 1099011914909499570) (lf 13825130574)) (node (lf 88859811084653856798556166) (lf 62128917192783) (lf 3162467) (lf 88859811084653856798556166)))) (node (node (node (lf 873787397950750854) (lf 15637815465) (lf 63228026216531) (lf 13087408144)) (node (lf 79724190736521) (lf 92487031319405306755432466) (lf 123709890863261) (lf 1875998)) (node (lf 119307280507029) (lf 68723570860061) (lf 138004481728683) (lf 13087752250)) (node (lf 35736342732825) (lf 15638012041) (lf 16712106200) (lf 827482))) (node (node (lf 84122371432583) (lf 8633859947400709554314) (lf 14832836821) (lf 95667712540696)) (node (lf 7674638256168252833928) (lf 12685058227) (lf 123710025113761) (lf 704547)) (node (lf 50029859659795) (lf 35738154893344) (lf 925775) (lf 12885639232)) (node (lf 123705863905425) (lf 14027432139) (lf 3227907) (lf 15436914790))) (node (node (lf 10403045515) (lf 3288719399) (lf 53332287348761) (lf 10469228572)) (node (lf 14161436819) (lf 100617260679318) (lf 893029) (lf 102266258800686)) (node (lf 103914386186389) (lf 1859779) (lf 63779392602162) (lf 15033172035)) (node (lf 1384611) (lf 122609573945543) (lf 3350935) (lf 136355146301546))) (node (node (lf 25840603766799) (lf 62126769446957) (lf 50583642456090) (lf 128653330300956)) (node (lf 30238650327059) (lf 103916399648923) (lf 127008761233574) (lf 102266795671606)) (node (lf 17594266632214) (lf 113812943986823) (lf 68727329415253) (lf 126457662455886)) (node (lf 100616656707719) (lf 62128917192777) (lf 3285391) (lf 100616656707719)))) (node (node (node (lf 4764852231) (lf 90068884478223274941366282) (lf 102158438020455122562727954) (lf 123154966773776)) (node (lf 97317584773263) (lf 102816485367955) (lf 121510263619740) (lf 16241279006)) (node (lf 720660063086346376) (lf 106115557187765) (lf 1126029664987136170) (lf 123157785346106)) (node (lf 53330676293661) (lf 58829979639883) (lf 16846315755) (lf 917594))) (node (node (lf 110512261177481) (lf 7315365933) (lf 14832803989) (lf 13087473688)) (node (lf 3422773267) (lf 16443220149) (lf 1013431976714764448) (lf 15033720928)) (node (lf 85232590957988797898440714) (lf 106115489988768) (lf 876591) (lf 126456722931776)) (node (lf 1008894837687255184) (lf 14832771277) (lf 3178773) (lf 16242221170))) (node (node (lf 13624369291) (lf 97318524510351) (lf 136904298930389) (lf 100066027552796)) (node (lf 99516071190675) (lf 35737953558569) (lf 1941733) (lf 113261375242286)) (node (lf 103914386137229) (lf 1745091) (lf 134706483716307) (lf 15704342595)) (node (lf 1482921) (lf 122609439662223) (lf 3293509) (lf 1015920))) (node (node (lf 43433863667727) (lf 97318524526737) (lf 53332555817037) (lf 10469998620)) (node (lf 47832447049751) (lf 138001260109995) (lf 136904835670185) (lf 12214517814)) (node (lf 1318945) (lf 1035941177349128326) (lf 136905641320629) (lf 136353267253326)) (node (lf 127005338427527) (lf 114912858316945) (lf 3187075) (lf 127005338427527))))) (node (node (node (node (lf 1335431) (lf 1384489) (lf 123709085524113) (lf 9663963152)) (node (lf 113811198713999) (lf 106114751733905) (lf 68725718605853) (lf 12885426206)) (node (lf 100065759912070) (lf 1126003273486450842) (lf 7315742795) (lf 128655075131446)) (node (lf 18144022437905) (lf 14564270279) (lf 2039929) (lf 15435874390))) (node (node (lf 10134610055) (lf 129205167038635) (lf 7852433491) (lf 9664593936)) (node (lf 114910844559497) (lf 133602945163411) (lf 53332488683552) (lf 12215148598)) (node (lf 972865490711117960) (lf 106115557138589) (lf 68727060930667) (lf 12483166266)) (node (lf 88521223381137) (lf 129206509461643) (lf 68727262249020) (lf 126458870415456))) (node (node (lf 2885804043) (lf 12685025453) (lf 48384350666774) (lf 15369175064)) (node (lf 12013707411) (lf 30790016974870) (lf 63229100089443) (lf 1335408)) (node (lf 102265051635850) (lf 581699) (lf 7584194641) (lf 12885917760)) (node (lf 417827) (lf 15906480269) (lf 3227941) (lf 128658296356966))) (node (node (lf 95118293082253) (lf 96768768655502) (lf 136904298930329) (lf 113260167282716)) (node (lf 117110136348821) (lf 1531963) (lf 128108608643239) (lf 15369355310)) (node (lf 8117288054694580748428) (lf 1876173) (lf 1126034063570518226) (lf 16644595832)) (node (lf 1026919682631073954) (lf 999913480378695822) (lf 3342667) (lf 1026919682631073954)))) (node (node (node (lf 1597579) (lf 11342766217) (lf 1008921229187940496) (lf 102264245534736)) (node (lf 927820697673220230) (lf 1466419) (lf 53332555702301) (lf 704542)) (node (lf 3246879176145877778452) (lf 35738222026797) (lf 130307900334251) (lf 12214829110)) (node (lf 53328528793617) (lf 14027399305) (lf 136905641238745) (lf 16643981398))) (node (node (lf 13355901063) (lf 129204361715851) (lf 14832804051) (lf 85772107743256)) (node (lf 7674638247921714299016) (lf 8929061900174174208146) (lf 123710025212113) (lf 12886237248)) (node (lf 50029859676187) (lf 864795044384964764) (lf 130307430383788) (lf 13087801408)) (node (lf 123705863938193) (lf 5436448843) (lf 2048222) (lf 136354475212896))) (node (node (lf 10403029131) (lf 15906349229) (lf 48934106603545) (lf 133051108442136)) (node (lf 14161207443) (lf 100617260679318) (lf 8929260084949279064226) (lf 1015843)) (node (lf 103914654638235) (lf 1630403) (lf 64329148424243) (lf 1597526)) (node (lf 1466531) (lf 5302181903) (lf 3244331) (lf 15436054630))) (node (node (lf 918828892453707914) (lf 62126769446959) (lf 1117012018828214424) (lf 10469810204)) (node (lf 30238650343447) (lf 32989308600346) (lf 127558852821158) (lf 133052584837166)) (node (lf 8117414157133615890572) (lf 56630687948871) (lf 1126033512673722546) (lf 13825163342)) (node (lf 100617059377319) (lf 53331750412305) (lf 3228003) (lf 100617059377319)))) (node (node (node (lf 1105927) (lf 15637749897) (lf 50033618214931) (lf 113259361976336)) (node (lf 97316511015053) (lf 102816619602099) (lf 123160135106764) (lf 15435874334)) (node (lf 119307817394327) (lf 68723839311925) (lf 129207851638955) (lf 113262180548666)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 136905574121688) (lf 1876058))) (node (node (lf 92919001325703) (lf 8633913990596238000266) (lf 16443449557) (lf 100065759117336)) (node (lf 1204243) (lf 12148170901) (lf 123709890961617) (lf 1335382)) (node (lf 32437673615371) (lf 35738154827808) (lf 925743) (lf 123158187999296)) (node (lf 123708011454617) (lf 14832738507) (lf 3293443) (lf 15705350250))) (node (node (lf 11476787339) (lf 3288719375) (lf 48934106505241) (lf 10469269532)) (node (lf 7748434236364146507923) (lf 12282282134) (lf 958565) (lf 105564793733166)) (node (lf 121506572230805) (lf 11953940565911115726914) (lf 63228495937586) (lf 15033983072)) (node (lf 1417379) (lf 122609439695047) (lf 3178821) (lf 15704490090))) (node (node (lf 43432789811215) (lf 62126769446953) (lf 50583642390554) (lf 10469900316)) (node (lf 47830836371475) (lf 138001394393267) (lf 66528037642343) (lf 105565330604086)) (node (lf 17594266632206) (lf 127007486173319) (lf 112434528969722038816768052) (lf 128656685744206)) (node (lf 127005875314855) (lf 53331750363153) (lf 3309941) (lf 127005875314855)))) (node (node (node (lf 9597689991) (lf 102816082665643) (lf 133604958691475) (lf 9664503824)) (node (lf 114910844559503) (lf 133603213615283) (lf 15101321423) (lf 16643981342)) (node (lf 7969714099905612644488) (lf 106115557187757) (lf 1062978719843958954) (lf 12483076154)) (node (lf 35736342700049) (lf 99740291179273090748661770) (lf 16846315707) (lf 16241279066))) (node (node (lf 900812294115631238) (lf 11879686315) (lf 16443416725) (lf 113259898847256)) (node (lf 5570256915) (lf 16443154581) (lf 1013431976714698912) (lf 15435874339)) (node (lf 102814874558611) (lf 12953551024) (lf 843855) (lf 128655746220096)) (node (lf 1008911880453062800) (lf 15906513101) (lf 3277077) (lf 16643981413))) (node (node (lf 13624500363) (lf 97318524477583) (lf 123709622493337) (lf 102265050841116)) (node (lf 99516339626131) (lf 35737953558553) (lf 2007269) (lf 11677646894)) (node (lf 121506572181645) (lf 1679561) (lf 134706483716275) (lf 15705071722)) (node (lf 1876137) (lf 999913480378728646) (lf 3342661) (lf 136355683172466))) (node (node (lf 96216999387275) (lf 106114751783081) (lf 68725987057755) (lf 1335326)) (node (lf 100615582834835) (lf 138001260109979) (lf 1117020816129425608) (lf 12214550582)) (node (lf 18144022470681) (lf 5436416071) (lf 134706483601589) (lf 13825441870)) (node (lf 127005875298439) (lf 123709085573321) (lf 3219847) (lf 127005875298439))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9c613882790dad 0x9c4305826f0c21 0x14cc29a877484e3 0x1f9e1c583688fcb) (w 0x1fa61f4838507c9 0x1fae3e485370dd1 0x1fb629985410dd9 0x116c32447eb8fd6)) (q (w 0x1fc609d81748fdf 0x1e8434f872b0322 0x21c1fe83e48fe7 0x1f343f787a68feb) (w 0x1fde26584ec8fdf 0x1c8a3fcc1910955 0x18123fdc7990276 0x188a3fec69b07f2))) (q (q (w 0xb8416247ff80ea 0xd441aa851a9003 0x201610885029007 0x201e1f383b50fcd) (w 0x10061fe840106d1 0xb5a404c22d04d1 0x2036080880b83f2 0xce2407c3eb0955)) (q (w 0x3f43f8481184de 0x1a1240ac1911027 0xb4a40bc681045a 0x3b4169481981fe) (w 0x14c429c87c89037 0x207e09d8176903b 0x201c1f448218322 0x6440c6861c900f)))) (q (q (q (w 0x73c15480149047 0x209e20183e6904b 0xcd22e8c5fd0ba1 0x20ae0c888298626) (w 0x1a4a416c1fb09dd 0x1adc00a482f8356 0x119c2cd48318e9e 0x166e26d84df0f82)) (q (w 0x1aee3a986bb0029 0x20ce38d813f0282 0x20d6368876b0029 0x1abe39786af0029) (w 0x1af635e87570029 0x1aae38a86ab0029 0xd041a282470659 0x20e61258342906f))) (q (q (w 0x51241dc1fb04c5 0xda20a2c1470016 0xa3c176414787f6 0x20fe0658108907b) (w 0x1a9e37c86a70029 0x1e3a420c27b0685 0x210e39986fd05c2 0x1c32422c1fb05b1)) (q (w 0x211e38086fd08a6 0x1eba424c21103cd 0x212e380873705c2 0x1bcc426c27b03cd) (w 0x1bca427c7c50da2 0x79a427c84f04fe 0xd5a35bc7850d6e 0x1b440f348518bae))))) (q (q (q (q (w 0x14dc3ee46d18f8a 0x14d43464853909e 0x1cc242bc69b10ab 0x172a42cc7410a6a) (w 0x9a22ddc1d30b76 0x9fc42645cb80aa 0xcfc11f8304909b 0x15f4424485b863e)) (q (w 0x72c2ca859909be 0x136426f85689093 0xc1c02d830490bb 0x1b8c11586bc90bf) (w 0x218e116826290c3 0x21962d0822d0a41 0x16ba433c4cb0a39 0x8540f34869893e))) (q (q (w 0x91c2ca8599057a 0x72c0e782d090d7 0x119c2cd886b10db 0x6dc1a083450b0e) (w 0x10f40b080ea8b37 0x5e4340486b8576 0xf7c02c808c90df 0xd3c1bd487187ce)) (q (w 0xd441db836890e7 0xb4243ac4bf07be 0x14cc3b14877856a 0xfec43a48798eb6) (w 0x21ae061886a90f7 0x21b40fd88771099 0x1a6c2988698909b 0x21f60fd84f290db)))) (q (q (q (w 0x17c43fc1fb04d1 0x2241f383e506f6 0x1a5c29f868c9103 0x1a3429d86989107) (w 0xc4c188867c910b 0x22261158268910f 0x222e36b85430e61 0x22361a7835509e9)) (q (w 0x16b411585cb0611 0x1a9436d80148b97 0x1db429f8786911f 0x1d2c35980149123) (w 0x224e15b80ea8d67 0x2256336812f0f25 0x225e26c84df0acd 0x22444cc22b04c9))) (q (q (w 0x88c295851e9137 0x72c101489d8742 0x14e429987d08407 0xae42ad82ae913f) (w 0x7bc13f82669143 0x1a5c09686729147 0xa5c18248a58e46 0x137c2c948a7863a)) (q (w 0xa8c16948a989b6 0xed420748ab81fe 0x22b61f383e90716 0x22be3e8853d0dd9) (w 0x22bc29b85310dd5 0x1b7c22986f0915f 0x22ce29e87a89163 0x121c3c948b58dc6)))))) (q (q (q (q (q (w 0x148245bc66d0f62 0x14ba45cc241049e 0x103a45dc4dd077e 0x162a45ec36106ca) (w 0xddc1f348bf8ae6 0x230e18d83349183 0x231618a821b05dd 0xbb2463c4590b15)) (q (w 0x116c2c548c98522 0x233629385a49197 0xb2a467c3150b55 0x17f42d848d18522) (w 0x23562b9869e91a7 0xfa46bc43901d5 0x235435048d98726 0x236e18a85a891ab))) (q (q (w 0x16c62d985b10001 0x232a1c2c38510e5 0x149c2d545b385c6 0x237601783e69197) (w 0xb2246fc5710b4d 0xe141f248e185c6 0x8fc11b438587d2 0x2396135833691c7)) (q (w 0xcd2473c28f058d 0x7a416448e9861a 0xb7c170865091d7 0x23be196833e91db) (w 0x16a2478c2e30b15 0x136426748f38922 0x17429144cf83a2 0x16429148f580b6)))) (q (q (q (w 0xb8419c48f780ae 0x23ee188833491f3 0x1a1a47ec22d04c9 0x3bc16348ff85c2) (w 0x240e14882c69203 0x992482c24b04c9 0x992483c241048e 0xc3419b4909841a)) (q (w 0x17862fe85e09217 0xc1a486c5730efd 0x9b431348e991d2 0xb4a487c2710dda) (w 0xb8c3a24911851e 0x245621a83689227 0xf86014803107c1 0xda248bc1e10519))) (q (q (w 0xda248cc4370726 0x14942d2491b88c6 0x247e1488554923b 0x9a2490c2150b31) (w 0x8042774923845e 0x51e1ff8146924b 0x20e645d824f1071 0x52493c5a10a35)) (q (w 0x175a319c63d0c66 0x175e1ab800111a6 0x12f20eac1d50029 0x11bc469c4c1077a) (w 0xc2a494c35f06ca 0xc7c184492b854a 0x24be2b885a8925b 0x1332498c4870b55))))) (q (q (q (q (w 0xf41b444cd89b2 0xe1c1bc403d83be 0x12641b2849a9267 0x126e1fc84aa8933) (w 0xb4a49ac05d07d1 0x10ec2b34937854a 0x24ee18883369273 0x183249ec455094d)) (q (w 0x5d249fc6d300ea 0x3c40ba49418252 0x167c152856e9287 0x251e14c82d2928b) (w 0x12fa4a4c31305d9 0x11d24a5c1b9080a 0x132c2b3494d882a 0x25460968942929f))) (q (q (w 0x12ec25e81af0811 0xd024a9c36506c2 0x4ec23b49558352 0x105c20985d692af) (w 0x119422f83688827 0x175e22e891a882f 0x7cc00a822103cd 0xaf4182491b83fa)) (q (w 0x1dc0bb49598572 0x2576096817492b7 0x257e27b845b0b19 0x18ba4b0c59f0b5d) (w 0x11da4b1c6010302 0x2424134496588fe 0xf9c01488709213 0x17402a83e492cf)))) (q (q (q (w 0x16e42ea85e692d3 0x15a22f3c001073e 0x16642c2496b854a 0x108c2b3856f0572) (w 0xde449983610712 0x140a4b6c4cb0b3a 0x1654281496f8af6 0xda44b78567085a)) (q (w 0x108a4b8c2110b3a 0xae42c249738db6 0x25cc4bac5670ade 0x13d44b8836109f2) (w 0x167436d86e709da 0x11fc2d249718996 0xe944b6897092e7 0x1b6c3738523074e))) (q (q (w 0xe9600584cb0b3a 0x15bc118857f0555 0x1a9426583a50ace 0x14ba4b6c00b0b3a) (w 0x111a4b8c3411172 0xd1436b497781e6 0x25ee22c844692f3 0x26c050822900c1)) (q (w 0x10f407284c303ce 0x117c01c81b50242 0x1b7c1b7897a92fb 0x25b4374868101de) (w 0x5d24bdc6d30c6a 0x1dc0bc497f825e 0x5f40c689789303 0xfc03b821310de))))))) (q (q (q (q (q (q (w 0x1b9c352897d0c16 0x182a437c6810dba 0x4940be81b51302 0x42407e845f10de) (w 0x1b4c00586810942 0x21be36e86df12f6 0x111c23080f30c69 0x165422586df06de)) (q (w 0x25e637486d30af6 0x1bc24bdc0fd088d 0x25b436e897910de 0x25e622386de90df) (w 0x203e040880f07c5 0x25f6253847f0de5 0x118431a89838316 0x1b842bd85950896))) (q (q (w 0x2616340849f0dc6 0x127c371895f0dd9 0xfcc209844492bf 0x257e171895e8827) (w 0x203e24f880f0dc5 0x203c30584130955 0x1b644bc836d06e2 0x1ba402186e50d46)) (q (w 0x3f424f86e30dc2 0x472021c6df0d02 0xd1407183e3014e 0x182c36b865b0102) (w 0x5f40c78191030a 0x22c44af86350086 0x1a0437489850de2 0xdec084849f0dc6)))) (q (q (q (w 0x1b4c00586db10de 0x62c4a1404392da 0x15ec2ca84610c6a 0x64441c86d686db) (w 0x1b8c0ba837182fa 0x1b7c34080fd093e 0x1b4c36d837b07c6 0x10c02a812912da)) (q (w 0x6444b886d68087 0x1204253441382fa 0x203e07e81748d47 0x1b72437c4a30941) (w 0x1ba4021895f8a7e 0x18c030404392da 0x1674118892a92db 0xe94114852e92e3))) (q (q (w 0x129a4bcc3650dce 0xdb4340498588b6 0x129a4c3c49f0dc6 0x25f4371498988fe) (w 0xd124c5c6e1093e 0x104c4c5498d850e 0x1b8c09d89871162 0x1b9c24f86e10d02)) (q (w 0x1b5436f83650b3a 0x25e4374895f12e2 0x4a41b640438086 0x12ac371436d8d02) (w 0x22c41b883eb093e 0xf8c34086e306da 0xdb602a86df093e 0xdb44bc895f0dd1))))) (q (q (q (q (w 0x25e436d837b0086 0xe9429f86e88087 0x10c1d3805f0dba 0x15bc287830a8087) (w 0x1fc21b6c59d104a 0x1a0437180fd0826 0x1b7c373849f0dc2 0x16741b686d512be)) (q (w 0xdb637486db06ca 0x127c37089730dc5 0x129a287c52506e3 0x25cc37049718922) (w 0x1bcc287895e92f3 0xdb4068856b0ae2 0x10c00a859d0dd2 0x8ca1b6c6a50db6))) (q (q (w 0x15bc2918825048a 0x32c169450f8b3a 0x262e24f895e930f 0x15c437989790dc6) (w 0xdb436982a70ad6 0x167428784cb0dd2 0x1b6c02180150a4a 0xdc41d4436d8d4a)) (q (w 0x159c1b8c5710de6 0x1b6c021836d0a1a 0x10e1b285250b3a 0x18d437089830d01) (w 0x112c2eb84610dc6 0x1b6c373857b0b2a 0x7d416b436d86ca 0x1b9c209897c8a1f)))) (q (q (q (w 0x1a0437083650b3a 0x25e619089548827 0x127c37188b10825 0x177e2ef83568827) (w 0x1ba41b6841312bd 0xd9436d837086db 0x16741b6850d0ace 0xdb602180030a4a)) (q (w 0x13b41b8c03109dd 0x159c29781db12de 0xdb41b2859d0996 0x16ba021c6e70086) (w 0x10e021836d8b3a 0x1bcc2b8852512e5 0xc4c0d183348827 0x257e11888248a1b))) (q (q (w 0x25be155800b0465 0x25f618a813105d9 0xf7a4a4c13b1291 0x12924c1c3e50056) (w 0x1164478498f87d6 0x264601783e891e3 0xdea4c9c1b70681 0xb5a4cac3df1306)) (q (w 0x26660188997805e 0x80a1bdc37b07c5 0x266e16882d3005a 0x119c31a80f1088d) (w 0x257c4b7499d8896 0x13b4277803103ee 0xae40f3858509f6 0x132c2b3856f0a46)))))) (q (q (q (q (q (w 0xda41dc852b0fd6 0x1b6c37386a50086 0x4ec23a40438b3a 0xdbe1b7844292df) (w 0x267e1e183bf0975 0xb4a4d0c8b1094d 0xe6429149a3819e 0xd942978473048a)) (q (w 0xbc16c49a58846 0x13ec2cc49a789ea 0xda429581e69353 0x13ba4d5c4310afa) (w 0x15a24d6c4fb03ee 0xd5a4d7c57d0536 0x3544d245d98bb2 0x10442ce84130ad2))) (q (q (w 0x1bcc23f87eb0996 0x104e37386db0086 0x15a427684fb1355 0x167400280d506f2) (w 0xc1d249a58996 0x14bc12285230752 0x127c4d2842306ca 0x132c2ce84130dc6)) (q (w 0x1b9c36d80430fd6 0xe96370836d0d4a 0x13b4277803106f1 0x26ae1bb84f4934b) (w 0x2016276880509e9 0x1b824d8c13b05dd 0xd9429744138826 0x140c00281db0846)))) (q (q (q (w 0xdb424f89a506f2 0xe9440280430db6 0x1b8c37387eb0996 0xa41f340438826) (w 0x104e23f8472874b 0x1b544d9c13b05e1 0x26de0778174936b 0x51c4dcc3a11329)) (q (w 0x84428049bb86d2 0xb4a4dfc599137b 0xa6c2b549c18202 0x17741ab49c38afa) (w 0x271623f86e08bbb 0x165227bc4f70b11 0x271e25385898896 0x11fc25449c98afa))) (q (q (w 0x273622584a69397 0xea24e7c5d70b29 0x147428d89d180be 0x12fc21a84c093a7) (w 0x76c281892493ab 0x209400a8233054e 0x15ec40289d106ee 0x17c2b7856706ca)) (q (w 0x249636d86e70d4a 0x13ec0f382271369 0x1b844ba89a50d02 0x1b9c49283690742) (w 0xae414782190db6 0x132c2b7851b0ace 0x10c2ce87eb10ce 0x4a418546a58d4a))))) (q (q (q (q (w 0x26d60978474924b 0xb424e8c2df0671 0x133a4ebc2d3005a 0x31c44944cf86aa) (w 0x13360e884cc9127 0x802157c1cf055d 0xd4c21142018396 0x160e26f85828847)) (q (w 0xdf2268c1d109a1 0xd3c1bc437d869e 0xab60e782ac86f3 0x8da119c1cd0465) (w 0x73411a4237839a 0xea61a883a8846b 0x1092210c3530841 0x72c102442586a6))) (q (q (w 0xaae0e782aa840b 0x8e22c2c4df0b09 0xd441d54239839a 0x13fe26d84fe8757) (w 0x140a280c4db0a01 0x1374297450389b6 0x14b626e852c8a5f 0x243a450c1cf1141)) (q (w 0x137c48c490f8662 0x238e0e688e29233 0x219a499c34f1265 0x71410e48678b3a) (w 0xe7e1a4839e843b 0x15da2bcc4d70af1 0x71c14a457789ae 0xa4e0e38292852b)))) (q (q (q (w 0x1072294c4d50a51 0xd2c20d441d8696 0x7b60e181ec8837 0x143a0e4c1c90991) (w 0x124c4a944c98202 0x246e0e6891a8a1f 0x22022f3c3490bcd 0x127c43a4881801e)) (q (w 0x21ee1af887a90eb 0x24a9c45512ed 0x16e400045b78b6e 0x62da80008b73) (w 0x74a2dac5c503a5 0x17240e945c58b8e 0xd5e2ed835683a7 0x17b22a2c5f30a89))) (q (q (w 0x17fc2f145c78bfa 0x176e2fd85ee8b93 0x1712000c5fb0001 0x17ec2ec45c58bf6) (w 0xd5e2fa83568bb3 0x17722dbc5eb0b6d 0x17542e145dd8bd6 0x174e2ea85d28b87)) (q (w 0x522dcc5d50b71 0x76400a41cb8396 0x7460e8801483b3 0x520e6c1cd0029) (w 0x75c00a41cf839e 0x175633f801483af 0x522f1c6c10029 0x1b1c00a45eb8d92)))))))) (q (q (q (q (q (q (q (w 0x17be32c80148bdb 0x522f9c6cd0029 0x182400a45f58d86 0x1e00381e6802b) (w 0x79a006c00d03cd 0x1ac40f340118022 0x134c1a681c883cf 0xd361aa84cc8393)) (q (w 0x742266c4d909a1 0x1d640f341d186aa 0x134634585d483cf 0x17aa269c75b0bc5) (w 0x1d8c2f645d58eca 0x17ae33285ee8bc7 0x17d22f6c7670be5 0x185400a45ef8ebe))) (q (q (w 0x17ce0018880802b 0x21ea2fac17f12a1 0xdac1ef45fb86ce 0x1ba44c5836c8bfb) (w 0x18260ff82aa8bff 0x80230ac0d50845 0xde427a821105a6 0x108c00280cf01aa)) (q (w 0x127c4d283a906ca 0x219c28d805f06da 0x10c35285ff0996 0x16522ffc6db0b3a) (w 0x8c101465988ba 0x3400381ce8cff 0x1b0609d89428d63 0x125423a81310cb5)))) (q (q (q (w 0x16c11a46c388f6 0xc1c12082348d8f 0xc4c19b46c98616 0x1ba609d82ec8d9b) (w 0x111243dc32d0681 0x4bc407488181e6 0x24e621789389317 0x27662b484310add)) (q (w 0xeaa4edc0fd058d 0x27761f383df00b2 0x16e24efc2e50669 0x3de0bc80fb01ee) (w 0x22ba07dc3151261 0x33c21145ff8bfe 0x27860ff82d69263 0x125420281af097d))) (q (q (w 0x279636686d493c7 0x340088007111d 0x27a6208856a93cf 0x250a4f5c12f1285) (w 0x83c01f49ed8312 0x27c607e817893df 0x26d24f9c20d05a1 0x1b7c34089b5882a)) (q (w 0x1b84249865b08f6 0x1b6c37383690dde 0x153c23a49f58bfe 0x1a044f5863493ef) (w 0x1b524fcc17d036e 0xc5429386eb0b42 0x11d24fdc5a90b4a 0x27dc4be49fd8262))))) (q (q (q (q (w 0x14d436e49ff8b52 0x280637685af093e 0x1164501c0f10889 0x281e1908340940b) (w 0x2826243831b0b51 0x282436b4a0b8ae6 0x9142974a098ae6 0x1a02507c523141b)) (q (w 0xa40e54a039406 0x284e2b885509423 0x14a629485dd0be1 0x10541b745f1847a) (w 0x28562b984f686df 0x196a50bc1871285 0x149c2d34a199412 0x287610a83449437))) (q (q (w 0x1dc50fc12f02ed 0x6c4305865b0d02 0x16b425e817d0372 0x288636e89f51402) (w 0x16b4379850f1431 0xda43788a011442 0x17fc37786db0dce 0x15cc24389fa8a1f)) (q (w 0x1bb40d8865b0de6 0x179e1d885e693f7 0x5f42d089e50de5 0x9c425e88af0dae) (w 0x1bb42d684bb0806 0x1bbc378850f13f6 0x27d42d684bd0bfe 0x236a287c6e11402)))) (q (q (q (w 0x105450148db890e 0x117c31a844b0dbe 0x1b6c37383690a1e 0xa2a287c5ff0dde) (w 0x27961a28341048e 0x1bb2287c50f0dc1 0x280e36e89fb8a6a 0x5e250cc4150aa1)) (q (w 0x4a44074a2181e2 0x28962b885949447 0x9c43664a2791b6 0x289c32d42718dae) (w 0x27fa513c45d0362 0x9c24ffc4870262 0x9c6376817d144e 0x9c436a85a1115d))) (q (q (w 0x12f450186f30806 0x27d450085ad0976 0x1b6c373836908ba 0x3b40ba42718a1e) (w 0x9c613886e08a1f 0x27d6097848708e9 0x5bc0b580c501d1 0x279e37389e69403)) (q (w 0x11ca501c19d094d 0x7dc16b4a278822 0x28ae15c83069453 0x25d2516c41108e9) (w 0x146a517c59d0996 0xa1c4f34a318996 0x28bc1b086a49467 0x15cc4664a358dce)))))) (q (q (q (q (q (w 0x9141af852e946f 0x132c51885230086 0x13d41c484ee8087 0x28c41db89d29473) (w 0xad415649d38996 0xc2251dc30b0612 0x28fe1188a3d8282 0x10c51a8399144d)) (q (w 0x16842d74a278b3a 0x249c113852e946b 0x21ac0934a418a46 0x5e2435c341024a) (w 0xa941684a4381da 0x49c06180ea948b 0x124425440eb824a 0x148c1e18a0c948f))) (q (q (w 0x173c10e4a0d8a36 0xfb4254421d8b8a 0x13b401882008b8b 0x13e427645cf89de) (w 0x122422684a49493 0x11a423083689497 0x293e15c8582949b 0xd1419483271465)) (q (w 0xef43f34a3392aa 0x160c2ca47e7886a 0xc2406882ac94a3 0xa8c16c4a53860a) (w 0x295e2c0859494ab 0x29661918297060d 0x49252dc2bd0b05 0xd941384a5d8072)))) (q (q (q (w 0xbc4994a5f86c2 0x298e2be859494c3 0xc1a532c10113c1 0xa7c2b54a67854a) (w 0x19c0554a698afa 0x29b6123830494d7 0x18562b386150ad1 0x266a537c31f067d)) (q (w 0xe642fe4a71854a 0x27fe18a89fe8bfb 0x17f622185fd08e5 0x10542214a738896) (w 0x10544c78a7294eb 0x1b8c4fd86dd0dbe 0x263e370844b0dde 0xfa2539c2450465))) (q (q (w 0x2044474a778102 0x17841cf4a79810a 0x5c434045e190a2 0x5c61ef836b0892) (w 0x1bcc53dca250b49 0x11d41cc817094fb 0x105436e84a908e6 0x17642ba855082e3)) (q (w 0x176c2a281c907ea 0x12c1cf85e50b92 0x1b942398475075e 0x10544fd81710db2) (w 0x5c637984e10a0a 0x12c2f083b114f9 0x1294228847308ea 0x1b6437286f31496))))) (q (q (q (q (w 0xfac37784150dc6 0x27ec36f86ef02e2 0x1fac28286e3131e 0x11544404171915e) (w 0x5c60b886e0873f 0x3da1d8c0cd060d 0xc1a07bc1770256 0xfd615c812b857a)) (q (w 0x22c42a2c4150bf9 0x1b740b886e30dbe 0x12922bac6ef13f6 0x1b8c2ba83eb1162) (w 0xf920b8c6e102e2 0x6f41a2457580ae 0x17662b985a88b93 0x9d613a82770b75))) (q (q (w 0x15cc25285470b49 0x151e20f836884ef 0x176e2ee85f70aed 0x22ba2eec3b71229) (w 0x176a2f2c5af0b3a 0xf92159c2b30852 0x15ec2b34429874e 0x16ac15985a48bb7)) (q (w 0x5c62f281708567 0x18522fbc3a107bd 0xd7c4dc45fd8b1e 0xd7c1b2846a9103) (w 0x263e15a82aa9163 0x26e62c282bd0681 0x111a525c2a90615 0x12c23a4a7d86d6)))) (q (q (q (w 0x1b9425483f10bc2 0x129c239844d08a2 0x1b7c20a86d90a0a 0x1bbc37189fb0dc2) (w 0x196a025c8af0dda 0x18d430586d71466 0x62c0c78191030a 0x1b8c02586d982fa)) (q (w 0x1044352404b8d02 0x16641cc84f908e6 0x129c22587eb0086 0x29ea021c6e10b5a) (w 0x112c37986ed0a4e 0x268402186eb094e 0x10e37181710096 0xd02025ca270fd5))) (q (q (w 0x1b64021417182fa 0x155a021c6810dc6 0x7fc4d546a5851e 0x7fc1bb84f28db3) (w 0x1b8c4e286f28dcb 0x15c42aa40438086 0x1bb61b98a488dd7 0x1a024d0c4150889)) (q (w 0x15124e2c6df1442 0x10c52f8147093e 0x1b6c37389fb0dba 0x289c02586ee944f) (w 0xe1c36f86e113ba 0x112c13885d708f6 0x127c26089e3097e 0x27ec36e8a5f028e))))))) (q (q (q (q (q (q (w 0x10c0d786db0dce 0x289e41283068097 0x127c1f3838708dd 0x1b9c0218a5f028e) (w 0x28ce4fd86dd0db6 0xdac519899d0dbd 0x297c0a3849f07ce 0x1b9c4fd86dd0086)) (q (w 0x3c44d0499d8db6 0x1c451086de9467 0x1a0431a899d1493 0x12ec25f817d0356) (w 0x10c52f8147093e 0x1b6c37389fb0dba 0x105c4e28634933b 0x13041c383e700e2))) (q (q (w 0x127c4ce849504e2 0x1b740218a5f028e 0x9c636d86e713f6 0x18d413881870d01) (w 0x51c24f84c1082e 0x1b9c4fd86dd14be 0x1254025860b0db6 0x1bba025c043133a)) (q (w 0x1b54239841512c2 0xf941cc86df12ae 0x1b7452f8147093e 0x10c36d86e713f6) (w 0x6ac34086351492 0x11ec370804b02fa 0x1b7a025c043133a 0x1304138c44b0a8a)))) (q (q (q (w 0x10c52f8147093e 0x1b6c37389fb0dba 0x196c37986e1090e 0x127c13845458096) (w 0x1b740218a5f028e 0x121c36d86e713f6 0x12c32d86f30dc2 0x249c36186d484e3)) (q (w 0x2824378859909ca 0x26541ef899f115e 0x12ec24e83b706be 0x1b9c52f814704e2) (w 0x27ec36e849f0db6 0x1b842a2841513f2 0x10c36f865b0de6 0x1c44e242718096))) (q (q (w 0xe1c0be863507ce 0x127425d84bf08ca 0x1b7452f8147093e 0x12c36d86e713f6) (w 0x9c437785ff06be 0xe1c4ee40438086 0x9c620a84728097 0x296a2a2c3fb0bad)) (q (w 0x17fe2ca83410876 0x160a305c3f9148d 0x1b562c986c3886e 0x140a378c2bd0b25) (w 0x1b2493c391042a 0x28942d449958776 0x267e2658804933b 0x271601680cf0395))))) (q (q (q (q (w 0xc224fcc22f0a41 0xb943864a098456 0x2926116830a948f 0x262252dc05b0399) (w 0x132c2914a5f88b6 0x29fe10c826494f7 0x12aa540c47f0dfd 0x9e419b4a8388aa)) (q (w 0x23964728264950b 0x16da543c26f066d 0xda2544c1350272 0x12ec545c4950926) (w 0x280e2408a02951b 0xcda3fac3a10fe9 0xad41854a8f8306 0x343534a918612))) (q (q (w 0x1c22549c7030022 0x63c24d4a958a6a 0x2a06540870e952f 0x183454cc3f90949) (w 0x1c2429b86d3010e 0xa0c0594a9b8df6 0x14dc30686f70da6 0x1c240be818f0322)) (q (w 0x112c54d8683094e 0x2a0454a83930716 0x2a7629887089537 0xc8c1844a9f8e0e) (w 0x2a8e29987089543 0x1fdc552ca330e15 0x1c2429987050d06 0x18dc37e89dd0dfe)))) (q (q (q (w 0x2a6c3808465093e 0xe1c1c58a950df6 0x2776225835f0722 0x159a549c0071525) (w 0xd1254dc437085a 0x1bdc3068aa78506 0x129c0be8191031e 0x127c34187011502)) (q (w 0x1bec22585370da6 0x2aa62d787090a6a 0x1174380818f1311 0x1a0c1b488050c1a) (w 0x1bfc1d08513010e 0x16b41ef83e70e1e 0x1c1436986fb1552 0x1c2429985370a6a))) (q (q (w 0x277422587030df2 0x20c1334aa9953e 0x2ab611683089557 0x12962258a810949) (w 0x1bf431b836d1549 0x112c24f814708be 0x1bec37c87031552 0x1292540c683152a)) (q (w 0x2a043808aa907d6 0x2a062658a9a894b 0x1bfa552c7f10de9 0xfa2252ca9f094a) (w 0x10b42114aa98112 0x132c53a870a955f 0x129437e836b0896 0x147c48288ba9563)))))) (q (q (q (q (q (w 0x1c14383822f1562 0x22438485330a62 0x81413449058dfe 0x24141f24ab19212) (w 0x13ac13449058112 0x1c1c1178ab38a46 0xf541bd87090a62 0x277437c89050b5a)) (q (w 0xf560448003094a 0xf561ea83a7153d 0x1c2c482ca750dfd 0x1b4c29b8708956b) (w 0x1bf21eac3d5156f 0x12941b5844b14ea 0x1bfc2ce870b1573 0x2af655187049577))) (q (q (w 0x1bf41b58a311569 0x1c2c48286fc956b 0x42482c36b0996 0x163c2be84ef03e6) (w 0x22c453a870b0c2a 0x112c381849f0dfe 0x1a9c37e836506d6 0x16bc1ea84a506ee)) (q (w 0xe8455a852b120a 0x2af438485370da6 0xf562528abb0896 0x12963858ab90dfd) (w 0xda42528a811579 0xf5437c870313ba 0x238c13443d59576 0x8dc13144a584ce)))) (q (q (q (w 0xf561ea8a9e91c7 0x1bea482c1f309dd 0xf561ea89dd952a 0xeaa498c42d1261) (w 0x1a8c32e4a95876a 0x2ad614f83048d47 0x148c28e83b90751 0x2a4e3818a929573)) (q (w 0xd0255dc403097d 0x278c20b4abf864e 0x2b0e09f81689583 0x2b1619483271525) (w 0x5ba561c0df1585 0x812563c16b018a 0x132c5074ac98422 0x15f42b44a0f9462))) (q (q (w 0x7cc1314acb853e 0xc7c18e8a92959b 0xc240688304959f 0x5a4126806c95a3) (w 0xe7423b4ad382ce 0x66e0cd8654873b 0x164256ac2b90559 0x23ac27a4ad79426)) (q (w 0x2b6635282d891d7 0xaaa56dc0cd039d 0x2b762b785670572 0x28ea54aca9507cd) (w 0x9e43664adf8456 0x2b8e0fd82d695c3 0x9a2572c1e90595 0x802573c1cd0396))))) (q (q (q (q (w 0x80627684f50422 0x24ea574c36d0f51 0x36c090493b8332 0x2bb613787aa95d7) (w 0x146a577c3c30a5d 0x1c5a539c52314e6 0x2bc614782910616 0x1f02579c2b90b25)) (q (w 0xef42074af59152 0x2be610d82ea95ef 0x2bee122825100c1 0x13d257ec24f0a5d) (w 0x51a57fc0290056 0x2c0e2608b018926 0xeaa470c0f311c1 0xe244394b05876e))) (q (q (w 0x2c261c38872960f 0x148a263c4c70aa5 0x18021dcc51d0772 0x2a6c30a4b0b9286) (w 0x2c3e03e8178961b 0x1842588c0fd0889 0x2c4e39b8687031e 0x1c5c346812d0ccd)) (q (w 0x1a6c0968676962b 0x2c342ca4b178e4e 0x13040a8849c9633 0x2bf41844b1b8976) (w 0x1d0a57ec3b90a3a 0x175258ec6290506 0x2c7e3de800d000e 0x2c8613f827b000d)))) (q (q (q (w 0x2c8e13f827b0d61 0x2c961318241046d 0x1aaa593c6950021 0x2ca6390800d000e) (w 0x2cae00680070d75 0x98a596c57311b5 0x3400381cd0396 0x1a540064b2f83ce)) (q (w 0x1a540034b3189a2 0x2842593cb271662 0x2846132826300aa 0xab2594c0111651) (w 0x2cc618483030b3e 0x2842599c1e70399 0x445974b3595a2 0x2cd659a8308965f))) (q (q (w 0x1a545978b37843e 0x10542aa4b398d16 0x3400886ae9677 0x169259ec73b000e) (w 0x9041834b3f890e 0xddc0194b418616 0x2d1651c83789687 0x13ba5a3c4cb09e9)) (q (w 0x10bc2114b498996 0x9a411184a4885f 0x87c48383089697 0xfbc1fc8778969b) (w 0x11fc240867c87df 0x2d460e582d8969f 0x2d4e3d0845b0c85 0x2d5638e84810cbd))))))))) (q (q (q (q (q (q (q (q (w 0x16425abc5a11571 0x12444c24b5989d2 0x19ac24887a2930b 0x24343bd4b5b969e) (w 0x2d765ad84a6921b 0x2d7e31685730c51 0x2d8625e88d30939 0x1ba5b1c5a10469)) (q (w 0x2d9605580b30782 0x235e09288d70239 0xc0a5b3c31d0681 0x9fc008831d053a) (w 0x272a5b4c25d04f6 0xf1403649cb87f2 0x2d5e1168b5696d7 0x27a25b6c22d0a45))) (q (q (w 0x2d6c45b49e98ae2 0x11ec22584bc916f 0x2dc60fe826696df 0x2c9c555c1f11555) (w 0x1a2c10f822b039a 0x20c03f81ca96e7 0x1a2c5b9826504c6 0x2dd6243869096e7)) (q (w 0x16842cf84cd09dd 0x1014203836896ef 0x9c016826696f3 0xb445becadb16f7) (w 0x16742674b7f85ae 0x2ce25c0c5210a3e 0x92c0ed81e10b42 0x15043404b83849e)))) (q (q (q (w 0x2e160ff81f90d2e 0x164c2ca83911379 0x10dc1b089be970f 0x10324dfcb870b06) (w 0xc1a205c40b06be 0xae415e895900b6 0x15c11b440d8b5a 0x157c267423784ce)) (q (w 0x2e2e01d811e9713 0x2d825c6c4e704c5 0x2d862d684bd0876 0x1a425c7c49f1469) (w 0xe1c3fb4b9188fe 0x2c5394b938722 0x2c9c0fb81f30556 0x159c2b7857d12be))) (q (q (w 0x257e265859d0d16 0x257c221c4110885 0x1a3c26583b90896 0xda41d08a310a56) (w 0x1a2c34a859d1502 0x2c362ce8b0c972b 0x2c342c78b9509dd 0xdcc1bb836b0996)) (q (w 0x15f44d48b26961b 0x132c1b28614972b 0x13441d38a0f0b3a 0x2c345ca856901aa) (w 0x2c361bb84cb0b3a 0x28c426883a10a8d 0x1a2c58682450452 0xdcc1bb859d0d2a))))) (q (q (q (q (w 0xda420f84d08a8f 0x151c29183b9074e 0x132c2ce86950d16 0x13ba2a3c37306ee) (w 0x257c5938b0d89f6 0xee41d08a310a56 0x159c2bd857d06d2 0x167434a868b0a8e)) (q (w 0x14ae1b983770996 0x1a440b68b3f0ca9 0x15c42c282bd01a6 0x25d421180c90c2a) (w 0x14941e183c70d42 0x1a541b283a11462 0x283a2a3c4cb0b3a 0x13441d3895f8b3a))) (q (q (w 0x5b432a4b3f883e 0x14bc07d8251049e 0x173a07dc6a10a4a 0x76c11182518a06) (w 0x13bc10a82668b9f 0x2c9c11981f3172b 0x1a1407d88670b9e 0x134441282a701a2)) (q (w 0x1a444af83d9074e 0x2cfc2b3857f087e 0x151c1b4893913b2 0x1a2c1bb83730a56) (w 0x3ee265859d0d2a 0xde4295c0050845 0xbc16b82aa8a8f 0x3ee07d88568b9f)))) (q (q (q (w 0x283a59fc4f90b31 0x15f4507c50306be 0x804593829b0ad2 0xc02f822f0452) (w 0x132c27a82110b3a 0x1342114c0fb0fee 0x15a411980d503fa 0x2e5e2be8acb0ace)) (q (w 0xa7c26881fd0465 0x2e662b3856901aa 0x14445938b97141d 0x13d4108859d048a) (w 0x8a407d87f70996 0xb4c2958200941f 0x15fc4ba89c50a57 0x2e6415c868b0d2a))) (q (q (w 0x13d411481e1172e 0x2e6e2ce84cb01f6 0x11fc32a882f02d1 0x11e4239813108f6) (w 0x1a4434788f10c62 0x7f440b84d101a6 0xb4c3418b9b04a6 0x25d43508411138a)) (q (w 0x15fc15c82bd057e 0x2e5c5cc869f0ae2 0x13d434a868b03c2 0xe6411480fb0996) (w 0x20be2ce8a0f1462 0x88c21885610a55 0x1fdc108882f164e 0x132c07d84f5138a)))))) (q (q (q (q (q (w 0x1342295c68b0452 0x283e06a86098c12 0x8a4507852b0ad1 0x20bc59382270b3a) (w 0x1fdc26584f50422 0xa9c100452b81f6 0x182627a8609000a 0x89c304852b0add)) (q (w 0x8a44178b270446 0x132c27a82110b3a 0xaaa114c0fb0fee 0x14ae0f081fb1706) (w 0x15a429585370d01 0x84428183610b0a 0x1a6c07d87f709ea 0x14741dc852f03c2))) (q (q (w 0x14ae2ce84cb0452 0x13e41b4857b1631 0x8a41dc80fb0fee 0x1a2c34a84cb0b3a) (w 0x15ec4cf452b8a56 0x13e41b4460986c2 0x3542b3860912ea 0x3ec3fb86950d16)) (q (w 0x132c2ce82290772 0x784297452b8a56 0x27641b484f90b0a 0x14741dc852b0ad2) (w 0x132c07d87f70452 0x3ee2ce86950d16 0x127c201808707c9 0x114c2cc869e8453)))) (q (q (q (w 0xe34281452b8896 0x1e942298af48c13 0x114c22c8644905f 0x194422a87ae941f) (w 0x116c3204b83941e 0x9fc1a24b978f06 0x158406a82ae9733 0xe342804b9b8572)) (q (w 0xd841b28408973b 0x2e0c5cb878e973f 0x2e8624089fc9707 0x2e8e31f84550ed9) (w 0x192a5d2c2b905a1 0x98a5d3c7a908aa 0x3341574ba980ae 0xfa5d5c2d705a2))) (q (q (w 0x182c32a4bad871e 0x5f40d981a90c0a 0xca41938b268c17 0x2ea65d48266975f) (w 0x2c625d8c0fb0d39 0xbdc1684b198b3a 0x8441334bb39756 0x2e741f34bb5842a)) (q (w 0x5fc4db4b07960e 0x112c2cc8b82973b 0xd340f98b2e976f 0x8ac56d4bb989b2) (w 0x1a4a5ddc3070612 0x208e4118605034a 0x2a4a5dec93f02ed 0xfa5dfc285050e))))) (q (q (q (q (w 0x4b41764bc18042 0x3840934bc3862a 0x2f1e076817a978b 0x11b25e4c53d0e0d) (w 0x13325e5c35f06ca 0xd4c4e244cd86aa 0x26560298994938b 0x29e24dec4db1379)) (q (w 0x16745184a79810e 0x27ee2a189fa9463 0x2c4a540c59d1501 0x6a455f4b139046) (w 0x2f3e0d9898c979b 0x1772507ca0f172d 0x168451f45dd86a2 0x292e2cf8a4a947f))) (q (q (w 0x1ac2561c3231585 0x167c56546b18022 0x27ae0bf89ea9597 0x25d22fdc3650bf5) (w 0xd242f04975912e 0x29062d08a408bc3 0x25c25c3c8a9170d 0x127c4dd4b97833a)) (q (w 0x274e2ce89d29377 0x4160828005020d 0x146c28e805f0751 0x1ac60f386b0820f) (w 0x2b7a2fdc49f0bf5 0x68c4ef4adf8016 0x2c1e4848b0693bf 0x2f463d881850cf9)))) (q (q (q (w 0x15a2594c7211651 0xde25e9c9d90b0a 0xdc63fb84cb06e2 0x2b225eacbb5165d) (w 0x99a564c03109d2 0x13740834bd783d2 0x2f6626c836786ce 0xb5a5edc907067d)) (q (w 0x7ec5c34bdd804e 0x2f86069856e97bf 0x2f8e00681e70395 0x2f961f2839908f1) (w 0x13325f3c05b1421 0x28e42814be98a2a 0x2b6c1684beb89de 0x6e43024bed804e))) (q (q (w 0x17c1194bef8d26 0x3a25f8c51d0a36 0x2242684bf3887e 0xa641684bf58116) (w 0x164c15c82d297ef 0x2fee5d7834097f3 0x2ff628e83b90a5d 0x34573c01115cd)) (q (w 0x9ec13f81e71642 0x3400884d297ff 0x2c8613f827b1642 0x1c00680110bd9) (w 0x2d1427a4c018f82 0xc1d38384968b 0x1e4c4d087829807 0x15cc3c84c058f5a))))))) (q (q (q (q (q (q (w 0x50a604c78d180f 0x88c1314c0b8196 0x1061ca8040981b 0x303e1af83ab07c5) (w 0x2cba608c087015d 0xc1a609c31f063a 0x2c065830316c6 0x229c363830696c7)) (q (w 0x50a363c31d03c2 0x167c1824c15930e 0x30665d985ae982f 0x4bc60dc4871299) (w 0x2912370c6e1183b 0x1f12538ca71041a 0x307e3e087bd0ae6 0x17b441a8573163d))) (q (q (w 0x307c003800d0022 0x3400881d09843 0x2faa611c4d9000e 0xa5c3584c2583f6) (w 0x30a600881ca984f 0x29ba615c1e7001a 0x15cc3ec4c2d84f6 0x96c19f4c2f8fba)) (q (w 0x30ce13f833e9863 0x2b44184805d0285 0x16841168b34986b 0x30e60fe84ce986f) (w 0xd541a8835b1481 0x22ec27583e29877 0x30fe24388ca987b 0x309a620c47f1195)))) (q (q (q (w 0x310e1858309064a 0x311619182970605 0x309a623c08304d1 0x305a624c285050e) (w 0xb41694c17854a 0xb4a625c2a5148a 0xb40fa8c4d984e 0x31465c184a6989f)) (q (w 0x1472432c8650999 0x11644d04c538b42 0x315e080812298ab 0x16625eec02917b9) (w 0xf8a62cc38d0716 0x8541314c5b86ea 0xa5c2c14c5d8b32 0x1544834c5f854a))) (q (q (w 0x7e41344c618616 0x31160a08c4498c7 0xc12632c9710ca9 0x91c5d44c6198c2) (w 0x31a64c3830a98cf 0x261e15189870605 0x1472635c8f71011 0x28da636cbfd0496)) (q (w 0x116445f4a37890e 0x31be0fd82d0917f 0xb4c16b81f7184d 0x31ce08b810298e3) (w 0x13da63ac9890d21 0x27a42d44c7788b2 0x24bc2c949e988ea 0x31ee36a859898f3))))) (q (q (q (q (w 0x1b5627d86d51351 0x1a0463ec5370d35 0x320613f8acc98ff 0x21b429b88170d02) (w 0x14cc34b4c838d36 0xb9c34d8c83190b 0x320e18f831d164e 0x1a62643c453094d)) (q (w 0x21aa644c69d01f6 0x6dc1a284bd0426 0x322e1168c8090d7 0x18ca646c1b70689) (w 0x1c323800d0022 0x1c2f74c8f8c8e 0x32463db8011001a 0x207a649c1ef05ad))) (q (q (w 0x87c5684c9580ee 0x4400381cc992f 0x326e6118bd29933 0x4400680070d65) (w 0x14f43e34c9d8ee6 0x4b43354c9f8a82 0x328e0bb881f1943 0x1902650c13b1941)) (q (w 0x1af2652c0fd01de 0x329e0068011000e 0x32a6098813b0ca9 0x1c62655c12f0cbd) (w 0x32b631c868501e2 0x329431b80f10df9 0x61c0c5861c995f 0x32ce00680149963)))) (q (q (q (w 0x134a653c7a5194d 0x1ed40068011000e 0x2c7e0088b1e996b 0x28ca65bc075143d) (w 0x3f41644cb988b2 0x232e18988ca9977 0xca65ec227182d 0x62419a4cbf86d6)) (q (w 0x131450c4cc185be 0x331629b87aa9987 0x2d8c0e54cc78dc6 0xb415e81e1081a) (w 0x332615c82d105a6 0x125a665c17d02f1 0x33360b4816500d2 0x19b4667ca1f0f25))) (q (q (w 0x334e03a817899a3 0x17e248fc415123d 0xac414985770ba6 0x137c26d85908527) (w 0x150c29e87768aef 0x12543a784168b23 0xaaa2e9c7850cd2 0x84c1444cd58016)) (q (w 0x1a5a144c0b1015a 0xd0a66bc6490312 0xd744ba4cd98506 0x15aa66dc35506a6) (w 0xa141a14cdd854a 0x3386657817499bf 0x5da671c1f104cd 0x207a672c13b00ea)))))) (q (q (q (q (q (w 0xa0435b4ce780e2 0x12242ef4ce984fa 0x8645fe4ceb891a 0x33be08082d699db) (w 0x26aa678c54d1755 0xa741834cf383fa 0x13bc5da8bea99eb 0x31861158c6099ef)) (q (w 0x255a67cc13f1061 0x132c3c349578732 0x33f604288c099f7 0x99267fc13b0f01) (w 0x2241324d01845e 0x341657f8b449a07 0x26c2683c08b0949 0x1b324d8c7810626))) (q (q (w 0x119c2ca4d0984d6 0x2c360f98b0c9a17 0x26c43994d0d8996 0x26c638c82190d1e) (w 0x224441588690f05 0x149446f85689057 0x20ac18988670996 0x20ae39988430d1e)) (q (w 0x343e3c385330f15 0x2c62688c9890f01 0x219c265852511be 0x1ccc189882b1a1e) (w 0x1ba43c0482b8f12 0x1e3414883130dd3 0x130246fc6fd0e66 0x1a3a689c49f0806)))) (q (q (q (w 0x1e2a415c82b11be 0x2b0468948df8a62 0x124c5bc4ac1893e 0x105c68ac4c1097a) (w 0x6345704d1793c6 0x186468b866895c3 0x26c446f882a9a33 0x120c20d482b8e32)) (q (w 0x16e423b84790bd2 0x3d407c80470a12 0x4ec3f8881f05de 0x3d646f8788808f) (w 0x6340c18d190f05 0x1d3c3c2817d0322 0x106e2ce80f481f3 0x3e60c480f90c81))) (q (q (w 0xa44241c6e90d1d 0x1bf4415841b0f1a 0x106e38c87330626 0x14262b789d90845) (w 0x15ba2dcc2e11051 0x14d43c5482b945a 0x4ec41548df8eda 0x20ac26580f49057)) (q (w 0x16bc24f878308fe 0x1a3c3c08d0f11be 0xca435b40f58e32 0x1fc44aa8cae9057) (w 0x26c618683150cd2 0x5dc177807114fd 0x29fe0d48344945b 0xcb211bc2371599))))) (q (q (q (q (w 0x26c40234d19857a 0x1e2437e86b50e9a 0x1ad60d88344808f 0x15342ce80470f01) (w 0x1a3c20d871901ea 0x9fc13d86b6808f 0x338407aca7f179a 0x4ec24183150cd2)) (q (w 0x1bf4148868f0f02 0x20aa241c7190f1a 0x6c41a0474d864e 0x106c02384829057) (w 0x19045e68668808f 0x186435b81870302 0xd1413f828304f6 0x11c0be841b0d1e))) (q (q (w 0x11c14786e8808f 0x106e38c87330626 0x1a3a241c1e91001 0x2de4260441b8836) (w 0x26c61fd84169003 0x3d465787f10f01 0x29fe347841b0e32 0x29fc670cbc30cd1)) (q (w 0x1a3c023828f0e32 0xd0418686e894ff 0x1c643478a7f02fa 0x11e20d8047051e) (w 0x106e13383dd09e9 0x2362374c24902c9 0xaec090811d0046 0x14cc67d878894ff)))) (q (q (q (w 0x109c2bc4cfb8a62 0x346e29c87868af3 0x2de2023c0470f21 0x347625e84bf08be) (w 0x1fa63f48af707c9 0x1b3257bc12d1739 0x34863c58d1f84de 0x1b7c691c5370f15)) (q (w 0x29ea023c0471a4b 0x6e41a24a7b8b3a 0x51c2eb84c09a4f 0x175a694c493092a) (w 0x34ae25f84c1092a 0x155a696c1910d1d 0x17e40e485530af2 0x7262da85bb0b8e))) (q (q (w 0x15e603d80790b6d 0x1a3a2ddc0d50555 0x6e455d45c7995e 0x11fc09d89e88bf3) (w 0x7ec68482669577 0x132c5a24ce799ce 0x4ec41e8aba9a13 0x8fc1258520907b)) (q (w 0x1c6436687909577 0x1c6467f8a2c9a5f 0x1e441898d2f04d6 0x28b634786df0e32) (w 0x2b8c1688ba916f9 0x34843c84b7d83f6 0x28b63998a2d0e32 0x33fe5c382b9137d)))))))) (q (q (q (q (q (q (q (w 0x1e0c3998d2d1459 0x2dfe5d48b7e9a43 0x2ea44714d2f83de 0x34c628782d291c7) (w 0x1662699c0ff1061 0x2dbc27b4d35939a 0x1f440f4b6f8bb2 0x34e60f78baa9a6f)) (q (w 0x347269dc5d70979 0x3e43474d1d836a 0x2f12516ca2d0e66 0x16455d4bc5814e) (w 0x127c29a876c9a7b 0x34845168d3f8f16 0x34860af8126945b 0xb3a6a0c1830d1d))) (q (q (w 0xb3e15a81dd14fe 0xd041a282870e99 0x227c3e34a7f945a 0xb8419a481d903a) (w 0x35163a3870f1a87 0x351e3e9853b0ef5 0x1e826a4c2e11975 0x23a26a5c7e308fe)) (q (w 0x8c0914d4d8b5a 0xc8c1928a929a9f 0xb7413981d29aa3 0x9ce19a833705b6) (w 0x27c26a9c9890dfd 0x11fc3ce4d5580ea 0x3566253849b1aaf 0x2dfa6adc9890e69)))) (q (q (q (w 0x1f726aec00903f2 0x35666ac8d5f8936 0x16b451ec22b1479 0x1e844e587da9ac3) (w 0x114c3f18d6388a6 0x129a6b2c17d1ab2 0xa3c4744d67916e 0x3f440782c70252)) (q (w 0x5f430682e10c0a 0x186a474c6110b5a 0x114c6b4c17d1312 0x35966b2862d0c56) (w 0x2d42474c8e90c55 0x79c0088007001a 0x90c0b64b51984e 0x35ae19285ad1886))) (q (q (w 0xb846b6cb970cb9 0x230c32e4d6f88a6 0x19d429886769ae3 0x7a45cb88091ae7) (w 0x35c44f88cbb00e2 0x35bc4b8865508a6 0x9041974d6f88a6 0x35c62d683070616)) (q (w 0x4a4183830d1a89 0x3f4163828f02ea 0x35bc38786a105c2 0x262c3d04d458b5a) (w 0x35be33d869f0e1a 0x5f46b281a71a8a 0x198422989709a8b 0x35b26bac7470e8a))))) (q (q (q (q (w 0x170409e4d6d88a6 0x1e405e89890002 0x5d4331865703d6 0x25c465d82c702f2) (w 0x114c6b682e101fa 0x1e8a05ec45318ca 0x7ae07e8175025e 0x2f4387867d0d42)) (q (w 0x35140218d6f05ce 0x35940d3817d1aea 0xb1e2298d66817b 0xc6c115807f11c9) (w 0xb1c3f1867b0bda 0xb4a632c8ab101a 0x9141844d459486 0xe9c2504d6d849e))) (q (q (w 0x8c4184832f1172 0x14f43ea4d6f8b5a 0x4040e582311aef 0x16b416882d30616) (w 0x1f326bcc7671156 0x40416b81ff0a82 0x17b46b78d769af7 0x22ac6bc82971af6)) (q (w 0x69c1638c650086 0xa946984c6582fa 0x30743d04d778252 0x31946bb8d798fbe) (w 0xb1c3f1867b0d3e 0x2f46ba81a702fa 0x2f66b281a702fa 0x1a4c07e88e71a99)))) (q (q (q (w 0x1a4c380884b1446 0x8c464f48e78e6e 0xb4435e886103ee 0xc9465384c91156) (w 0x16b418583070646 0x155420a879298cb 0xa943d68573051e 0x35963d78c651a9b)) (q (w 0x2cea6bac1fb1689 0x312c14787ad0ae6 0x1af43c9810105a6 0x239c6b28141027e) (w 0x2f43d887af02fa 0x230e42588c29aef 0x19b26bbcd77037d 0x230e3d887371186))) (q (q (w 0x76411582311169 0x35c418582d30202 0x353445587570b5a 0x27a43d64d7b8f62) (w 0x35340948d3093d3 0x1a4c4618d7b0f62 0x2f43d78d77034e 0x2f5402140bd82fa)) (q (w 0x230e135825700e2 0x17a25eac92f138d 0x2fc20e813d0b86 0x10764618336817f) (w 0x2fc588844b0b32 0x1bfc4f8880f008a 0x22a45ea848908fe 0xd1c1a58448817f)))))) (q (q (q (q (q (w 0x71c0e182ca868f 0x106409e85c10002 0xd1c2238045003a 0x3f44f8880f1622) (w 0x10744f840018dfe 0x112c2cc88a90dfe 0x2fc5ea847f0002 0x7603a861a8003)) (q (w 0xc3419183250001 0x52c2d682e7060e 0x2fe1368336808b 0x74021822d0f35) (w 0x87c11388ae827b 0x41928309038f 0x5f40a585ad05ce 0xd1e0458b708003))) (q (q (w 0xcdc135890f0a02 0x11a41ad81d90942 0x16542c9805100da 0xae414e830902da) (w 0x7740f0832301c2 0x69c02285ad0002 0x1faa000c17d017a 0x10664d4881d045a)) (q (w 0x1e7220ec0fd1995 0x107409e84898a62 0x4f62d68309034e 0x4f423f89cd0831) (w 0x2f4454817d0d62 0xf8a09ec5ad0612 0x10764f8807114fa 0x1b422583c10942)))) (q (q (q (w 0x5b42ca899500a2 0x5f409e80e10572 0xc3418481a7017a 0x1140e380fd0b5a) (w 0xc34184817d017a 0x106209ec5ad0002 0x112c6a945c187aa 0x89c5e480428b87)) (q (w 0x165415c86b1043e 0xc2409e85c10b86 0x5f40228001061a 0x605e88a90b5a) (w 0x116094817d101d 0x13d413487ed0e09 0x157c012801f0046 0x2ef2012c2fb055a))) (q (q (w 0x2a4c0128305043e 0x1c2a012c1290b5a 0xdc012857d129a 0x16540ba80ed0246) (w 0x1a9c37f847f0b86 0x4fc0a6814f008a 0x5f400081290282 0x3212000c0bd034e)) (q (w 0x96436869b01f6 0x89c021853d0d31 0x112c63a413d843e 0x2c9c461c4190bd3) (w 0x94156413d827a 0x16b409e830514fb 0x2ef64a6869c96e3 0x15f45de4bc9853e))))) (q (q (q (q (w 0x11fc5b88bc90582 0x4fc0a6814f0d22 0x10a0a7c17d0252 0x4f41844b718a7a) (w 0x85c0914bc98b5a 0x2c9c253844b0a56 0x36c0668bc9064a 0x29f6348847f14fa)) (q (w 0x16b453e813d0615 0xae42f48594827b 0x53c09e8323060e 0x405e85ad02fa) (w 0x16542af8bfc8003 0x14f43eb413d8b5a 0x53e10f82270086 0x11638780450d41))) (q (q (w 0x4f64d4813d1039 0x1c403a89090de5 0xc2419286b113e2 0x10722f4c7c50b5a) (w 0x1444ca806d0782 0x1064225811902da 0x1f140be814f0d62 0xbcc35080fd034e)) (q (w 0x69c316817d0bd2 0x112c588414f8d42 0x16542f4c415083b 0x53c14f82b90fc2) (w 0x2a24139414f8d42 0xc344f8880f00e6 0x12843d1814f060e 0x1f0c3b485ad02fa)))) (q (q (q (w 0x1a840d3862d0d9e 0x2f400080450e1e 0xb5c5718cfe8003 0x5d403a80ed0086) (w 0xa9409488a902ee 0x112c6a782d6808b 0x11400a8d690202 0x53469888ab02fa)) (q (w 0x69c0be81290282 0x89c0ff8c9e829b 0x1c16b8c430086 0x16b408084c9101a) (w 0x9ce0448908829f 0xb5c1088d6b184d 0x16542c981170232 0x35ac00341199152))) (q (q (w 0x1440b64a7d8992 0x16a2588c5ad0612 0x243c19b4bc988fe 0x309c108821504c6) (w 0x2c44186832505e6 0x166453e81cf121f 0x317c361835d01c6 0x5f415282970232)) (q (w 0x332e45588a9034e 0x1664108800d1665 0xc8c19281170202 0xc2c18382d305a2) (w 0x22a42d6814d1996 0x53600080bd1156 0x13440808b8505ad 0x1faa599c8ab0282))))))) (q (q (q (q (q (q (w 0x84427d821504c6 0x2c4419282f3164e 0x38c2cc8a7d09a2 0xa5c08c8c5f0d86) (w 0x2c4645588a9054a 0x2c9c5c2c2110b31 0xb441918325022e 0x2ccc588830705a6)) (q (w 0x2f400085ad029a 0x40402282d2829b 0x2c464558141106a 0x166453e890f1069) (w 0x46462f86c301c6 0x22a40be82a5052e 0x1b42487c1a71156 0xc8c1928117170a))) (q (q (w 0x243c18382d305a2 0x53431686a11622 0x16b40be81a70002 0x15ec4494001817a) (w 0xee20a6c5950246 0x203c1ea48938996 0x29f60688142921f 0x2941b4891d0791)) (q (w 0x5342b8857b0076 0x273400788a90b2a 0x14b2052c2ad02fa 0xf2405784e518da) (w 0x29341fe837b07c6 0x16542c984690236 0x128405281e10572 0x1740278109116e)))) (q (q (q (w 0x29f4001800f00aa 0x6fc2d682fb01a2 0x29605e88a90002 0x46e2d6892f0ad5) (w 0x19743858c1d0dfd 0x15742ca414d901e 0x16b4284811b155e 0x46a17dc129029a)) (q (w 0x22dc0a682fb01a6 0x16b4182830d0252 0xe44e681228237 0x31445481c70022) (w 0x16c45b81430196 0x14b618d8bd485f7 0x2aba08dc2fb0235 0x53453482fb81a6))) (q (q (w 0x4a42d689590b2a 0x34c534814c8abb 0x16b42ae805b0286 0x5f4052811b0252) (w 0x29600081bf017a 0x29408dc80f0e1d 0x2ef2052c12902fa 0x5365ba8691004a)) (q (w 0x3ee44280fb1105 0x53632a81290299 0x29600080a50d42 0x14f433988670ce9) (w 0x1c448380430a82 0xc24197824f13e2 0x8ac2f5455d8b5a 0x16c42bc80170086))))) (q (q (q (q (w 0x19bc33185b503a6 0x2dc433a40178cae 0x5a2bcc227043e 0x81c4f88319062e) (w 0x15e445486b117aa 0x4d414f82a90aba 0x27246b8866b0272 0x5e40788b70a5a)) (q (w 0x35c22aec5370ced 0x15c42aa828f0256 0x10544d0844b0b2a 0x14b42d686790cd6) (w 0x5e45b801701fa 0x5a095c22d188d 0x2f400080a502fa 0xc6c1ea899c802f))) (q (q (w 0x2c62296c65d0922 0x14b22b0c5610aca 0x5e00080bd002e 0x14b62c9857111e5) (w 0x24222bcc5370ef1 0x21c5a68b271186 0x31f402188570b5a 0x15e22dac17d037e)) (q (w 0x8b443645798a86 0x16b415a83090caf 0x16b432b830a8cdf 0x16d463e80430cde) (w 0x5c0528001017a 0x2d3c248866a802f 0x19f40be81ea814b 0x195e1408aaa8b6b)))) (q (q (q (w 0x400b85b50e1d 0x19e200bc0170d42 0xc6c60b866b129a 0x7ec67f45b5861a) (w 0x95c19b466f9152 0xa9433780431187 0x5dc07682d305ae 0x50c02d85b502ea)) (q (w 0x5344558129116e 0x45c531414d82fa 0x16d61528d7105a6 0x324c48481170831) (w 0x10c53c8b4d184e 0x106645588a90b5a 0x10fc0e7803518ad 0x22ac2ca8c5f06ba))) (q (q (w 0x24760be89cd11e7 0x14dc48e8d6f0fa1 0x6fc14b84190a7a 0x45c2ca4419916e) (w 0x35c418382d3057a 0x53420c891d8b5a 0x8ac33782688833 0x2b8c269466f80fe)) (q (w 0x1acc479853f022e 0x15e4021880d0cde 0x16d420c81bf1156 0x1e8a0a6c14d123a) (w 0xa943f08129129a 0x5f46984419916e 0x10640a686a10252 0x26d43d14419829a)))))) (q (q (q (q (q (w 0x29e645b88f38cfa 0x10642da87e10d42 0x2f40008017029a 0x5e29887408003) (w 0x1066116814d8e7e 0x10642daccd30085 0xc2437b80fd0c22 0x1bdc07e89410b5a)) (q (w 0x1d448486d68833 0xbcc59e89f100e2 0x18444e48419064a 0x85c01f44198dee) (w 0x38c00280cd0246 0xae42c182ad06c2 0x268422585950b32 0x3f439a84190e86))) (q (q (w 0x1cd220cc6f70d0e 0x1d1c20c89c988fe 0x1b5c5da8c788833 0x1bdc4f8807100ea) (w 0xc8c1928b3d1392 0x16b420c8307061a 0x184437b80fd1282 0x5f40d387470d0e)) (q (w 0x1cd24e4c1bf0833 0x1a1c330817d1316 0x405e86f70832 0x11437581188833) (w 0xa3c1528743082a 0x35ac59e404582fa 0x1abc1088141081a 0x44c08085990b2a)))) (q (q (q (w 0x1cec16982d1022e 0x1a1c39a80451156 0x184420c80bd037e 0x26d439a40458002) (w 0x124434382a50e86 0x44e3a381a70cc2 0xb4c48e80ed1281 0x1a1c0be81130dd7)) (q (w 0x420c8045034e 0x22c1344001817a 0x44e5118692808b 0x1b8a20ccd550dc5) (w 0x242465346e399a6 0x35841158089064a 0x32fc4bd46e38dc6 0x2ed42cc844b022e))) (q (q (w 0x329c67181f10426 0x1af420c808b169a 0x5f414f82a90dc6 0x1e9a154c0fd0b5a) (w 0x1ea41f1853906ee 0x8b44ca806d0782 0x384045830902da 0xab435e81e10646)) (q (w 0x1c448442ad8b5a 0x2b441928ca713e2 0x14c43d546e38b5a 0x29f6116891d8f52) (w 0x1c04156829d0dc6 0xaa46aa804315be 0x18742d6817d0942 0x5f408987010d26))))) (q (q (q (q (w 0x5f44a041138e02 0x2fc53e80428553 0xaa41858307061a 0x44c34985ad02fa) (w 0x2f434981bf01fa 0x430e87010e6e 0x19b44c58792817f 0x69c349817d0227)) (q (w 0x2fe0008701017e 0xb4c0a081010d79 0x2dfa154c8ab18ca 0x4640f786c31242) (w 0x1af443081411886 0xa5c6628043101a 0x1e942d682a9054a 0x2f445580010eae))) (q (q (w 0x1af208cc1bf017e 0x3314021880d0cde 0x5f437588ab054a 0x464154c1a70d26) (w 0x605f80bd0002 0x2f60ba80fd0e11 0x2fe0ee81e10515 0x10c29b81290179)) (q (w 0x7409786028233 0xf544f8817500ea 0x16b449686b1027a 0x189a156c29f1152) (w 0x8fc35885c11aaa 0x14dc45482f3067e 0x3f42e1813c8cdf 0x19bc49682ad0d62)))) (q (q (q (w 0xab645485ad053e 0x1ac40bc86d50ffd 0x16b44968309063a 0x2fc19f46e39152) (w 0x1b8c179866f0dd7 0x1c2a337c0430a82 0x3f432e86ff136a 0x10c08c82ad0cde)) (q (w 0x3f403a81728233 0x1c3c31687a3025e 0x10c45b81190cfa 0xc2419d82648233) (w 0x13344d542ad8b5a 0x223414f829d03b2 0xcfc40e825b17fe 0xab4179822d0456))) (q (q (w 0xab403889f0855b 0x22a40be80fd1282 0x1ac42e0813c855b 0x26d42ca870b0572) (w 0xab432e85c30dfe 0x30b445481a902fa 0x19f40f5870e827b 0x46445b84a1027a)) (q (w 0x4660be81a90366 0x92c61a852110d9 0x85415c8b27047e 0x16b4225852b0b2a) (w 0x29464184a7067e 0x6a40be81190d42 0x4f600e89f08233 0x180a0f5c98b0ced)))))))))) (q (q (q (w 0x4f44c589f100ea 0xab642384a6827b 0x5f4337cc870f41 0x262c643867a8dc7) (w 0x22dc371c6e302fa 0x5f445b82ad0352 0x1de23ffc1190352 0x321a4d5c53b0a62)) (q (w 0x296350869f014a 0x6a40be81190ffe 0x4f609e80428233 0x197449f8a1f0dfd) (w 0x7cc40e413d827a 0x8b419d8c1304ce 0x1c4094830b060e 0x16b40be89f1101e))) (q (w 0x2a7a3ffc58715ea 0x2ed45678305045a 0x1bfc2cc8a1f00e2 0x1ffc32e870f0b86) (w 0x4f40d485ad02fa 0x5f40d481b30232 0x27b 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,554664543331726065107098345559),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,12885778496),(14,648567827518971919),(18,1990686),(30,7822338328240803946633),(32,1049431082355728518),(33,1425454),(34,932341341542989959),(35,12483739734),(37,70730351779220016003121353),(82,9150287675433960079390),(94,6715119293819445829658),(95,99517682008208),(117,65289816489413132611166344),(122,869290945887281238),(123,1012661248707141040763291541518),(124,999846400638591007),(125,16309141534),(130,12215058583),(131,9224435015574619799756),(137,67705601714963627838275615),(140,37222907337220637925455983634396487767),(141,6715173337014974275610),(149,8670811983992216232071),(158,338958460360591930247446483916480437739551),(162,12483526811),(163,8412728724089973891266),(166,15705047104),(167,4624941567414136522311724841508999),(184,12953550881),(205,702614870398582801),(227,12550774955),(228,168799994745461830155495944966730982686754),(229,873790146729820294),(230,873792345753075846),(231,873796743799586950),(232,124804368777350),(233,14905419600110310195234),(234,873791246241448070),(235,873793445264703622),(236,873797843311214726),(243,107214464712872),(245,47152239445518447290875935),(246,10847144907794660253702),(256,8523413684433464967302),(257,1035923583082487942),(258,1035927981128999046),(270,2150183021712667094620374800023562),(276,1013423729169260689),(281,837765199746654346),(282,1053937981860438154),(283,579425760714622238660811366566),(284,1053944579064422538),(296,74961924229792541808378024),(312,517964540790104138),(313,932341341543014539),(314,123616834470152191827386402),(315,37783396492999085485949016),(324,515041091202301341315915432076),(329,36272091640008663909163026),(330,11289920815357093109778),(340,41376765180736017378833594561045078112),(341,837769598330101906),(342,74961665777160495380742176),(343,1089973376486105234),(345,20771621605574722358532351492748804162),(355,8264843973090712674336),(359,57128497300361709953925264),(381,14564352155),(419,1040445325188653191),(422,15705358563),(427,14794739153262386675778),(435,1126029114828669134),(438,16309379294),(439,4243215057748501389391),(440,8966176093294126809288),(444,113263121064070),(445,569515289851756770775348134022),(446,126457663250566),(450,8486502186836680622214),(462,481935743771074586),(463,436896998114123801),(466,8191291231262276378759),(468,113263389532298),(469,128656552321162),(472,9224218816399394660499),(476,1126029114627170474),(490,14564114486),(496,8191291231262544814215),(503,113256207884305),(506,1126034609567867034),(512,8412670175645416308881),(517,123159329751184),(518,1103504516803109003),(521,563003285842837578),(523,8412728726838417309849),(524,554649729415170305082440015889),(525,69823805015482679726301350),(526,977328953398583327),(528,16242082003),(529,14228807826),(530,16242073746),(532,8670969628123867496587),(535,14832787602),(545,116004383023174),(577,752167662586880050),(580,876634),(588,15034196124),(589,508960090112655377),(594,8633913992245169733770),(611,522480785875066930),(612,100616656593031),(614,16242262243),(615,16242229475),(616,80273610948638),(617,1035908187906162790),(635,544999334170386520),(639,136355080093896),(640,128108541313192),(641,136355079848104),(644,1126033512673460370),(646,4612122903329330626585),(647,83015275634714),(660,2271899778577775247328590166507564),(661,1044888445837303838),(662,9187523452546893447197),(663,15906472108),(674,75264044999737504878420162),(675,954879133305340103),(686,10469367836),(688,1121529913650340019),(698,8191291231262544846987),(699,16711983320),(700,1687599),(705,134706416484532),(706,136355885252788),(708,16712106073),(712,15705161775),(717,1121520015226888345),(728,14351864145614343323654),(729,544999333096251417),(730,783643929429065745),(731,14942159955973048975366),(732,4612230989720387510304),(733,950361788171845811),(736,9187320821904710115382),(738,508960090381475872),(739,100065759379479),(740,8265010636517455102096),(741,8228094636420488282251),(743,60150922525369571753476231),(744,3186995),(745,8302030247994227081244),(746,1089951383434608754),(747,9187505493132019597506),(748,563016481593065532),(749,9224493566767822184658),(750,1026942225639629000),(751,15052993570294320398402),(752,262473514573395310948597170186),(753,80273610948720),(754,16309272750),(755,269902967976462551764787347462),(756,8006404891980710993951),(757,702641815480746012),(758,1116972981198831736),(759,1053922586415644778),(760,2271899778577775247328590166507581),(761,67103057766501668680491147),(762,391845605254864921),(763,8670969628123868012742),(764,8302034753246746648721),(765,1013423729370775712),(766,75567051298965848499888340),(767,9187568541327712329888),(772,136355079921832),(773,58336611337117062203711518),(778,1126034063570518228),(793,684627416971264024),(811,96218610016391),(812,136905574064341),(823,9150021960307367927840),(831,1035923583082487945),(849,55011880613515822369259552),(850,98414009008210),(851,819735405792378934),(853,837749804301860922),(855,864771402066083904),(856,1026919683100868776),(857,927821796849270862),(858,123708011577501),(859,98967590600790),(861,80273610948698),(862,1008886590141939808),(864,3357699267020460384281),(865,134706416525492),(867,619040748924423079455949734062),(868,75566497644411818020651146),(870,562985691509030944),(872,98967590600828),(874,1121529363625836713),(876,1040455772629557383),(880,52592885357216585478299677),(881,614066924505609155918856380447),(882,1044962121035997319),(884,56826044448500371395133588),(885,869298094323646608),(886,1121523315976560841),(888,136904768463029),(934,869298643206905942),(1010,15436726385),(1011,1026942225639678146),(1012,67708037248197291483988110),(1013,1884334),(1014,1425511),(1015,9150621011629736509529),(1016,409860003831472150),(1017,9150422796067836272662),(1018,8670969627573977735313),(1019,1094503917638443206),(1020,436897547735801887),(1021,1035930175721955355),(1022,79171347423262),(1024,564568668182813991052883787921),(1025,137454793089219),(1026,9150625517433353994438),(1027,564567761303963822196887404686),(1028,1058448728514674830),(1029,100617059221639),(1030,100617059246215),(1031,391843406298734618),(1032,508942495779250208),(1033,3357699267022003896351),(1034,29319808824925078294028319),(1035,1058439924568932382),(1036,100617260572819),(1037,12282380311),(1038,1917158),(1039,409860003831472142),(1040,3579078213603831308302),(1041,123154966519841),(1042,8965991420966902775942),(1043,8302034746099316695182),(1044,562985691509096480),(1045,123708011675805),(1046,1044962122311065775),(1047,125909114495063),(1048,80273610948694),(1049,707150362641645626),(1050,80273610948732),(1051,869296994744795292),(1052,130306155225248),(1053,1040432131049119914),(1054,619043466498354643794974433311),(1055,100065961238662),(1056,869298093920985248),(1057,1116998272918667321),(1058,1040432131183337622),(1059,1117015865104736310),(1060,1121529912374952103),(1061,9150593972441799458873),(1062,69823878667341090608521391),(1063,869293696008290350),(1064,14315123807345938333762),(1065,106114953126012),(1066,13825351710),(1067,1687582),(1068,13825998912),(1069,1126006022265520301),(1070,137455262802098),(1071,1126003273486450827),(1072,67706745750898610778406958),(1073,1058448728581857446),(1074,8929287105995609694383),(1075,1094504467595583658),(1076,16779059407),(1077,8302034751046783672473),(1078,1916958),(1079,14966964321),(1080,67103057766500568564629638),(1081,126457260597382),(1082,564568667813843078033297686688),(1083,103916131229862),(1084,1884355),(1085,7121280980950168371356),(1086,1044962120432017583),(1087,1040432130981970062),(1088,71032878404546850786484418),(1089,15436726302),(1090,15705161758),(1091,85766269542459),(1092,842269348726947979),(1093,113262583988288),(1094,15503745190),(1095,783706608773414958),(1096,15436726358),(1097,9224466540772346929322),(1098,1008892084880662555),(1099,137455262802130),(1100,842269899086741643),(1101,932347939015483531),(1102,8670987641972487217325),(1103,1917031),(1104,1130538209128112274),(1105,869295345141883022),(1106,1035930179346415643),(1107,9224241334399477915818),(1108,2040037),(1109,102816619372691),(1110,67708037230182892706070670),(1111,1917102),(1112,136354476007629),(1113,128657893621807),(1114,128657894260832),(1115,15033663581),(1116,1126029113016426669),(1117,15906513068),(1118,123159598211216),(1119,4612231017210057261081),(1120,8523395675534191083655),(1121,292766964282294287),(1122,4612167936026263920666),(1123,544999332425170969),(1124,517946946456313882),(1125,4612194984015327404091),(1126,563013732679901276),(1127,563009333223710749),(1128,517946396431925270),(1129,1013431976446238880),(1130,136347294523422),(1131,54407565543407564495143048),(1132,977373487780929670),(1133,563013731203112989),(1134,8191291231259122057351),(1135,1687638),(1136,544983387358937113),(1137,8633913992795529773222),(1138,6457126115804684189728),(1139,5030592246247912951015146403848224),(1140,5030589760998474788270943618392080),(1141,8523413684425008275478),(1142,1116976274834137143),(1143,7121280980950436905116),(1144,544999332425162777),(1145,5755942660579267371039),(1146,1126029114626760843),(1147,1126029114626662539),(1148,544971292731113504),(1149,292766415130460189),(1150,1058448728581857422),(1151,864757652734271518),(1152,252231819058208793),(1153,517946396499173398),(1154,1044962122311000233),(1155,103915594293390),(1156,96218677321870),(1157,103908211294240),(1158,1089984367642452046),(1159,8006706630953030377498),(1160,12282150963),(1161,9150449786876590481433),(1162,8412710712439907877058),(1163,864790646137094288),(1164,1103501219409182857),(1165,571997214079711165617330774162),(1166,15705309280),(1167,4280162589091381600311),(1168,136903694622889),(1169,1058442130840731787),(1170,1126002723126591515),(1171,136355079987377),(1172,9150598492535645274264),(1173,9224466514380846350490),(1174,9224241334398806737050),(1175,134698563764284),(1176,14564352151),(1177,119310837670022),(1178,8191286722711960797323),(1179,133603213631638),(1180,1126033512673812693),(1181,292766414593564689),(1182,436899747228549145),(1184,85214298890262),(1185,391830761847865369),(1186,1094498968359362743),(1187,100617461874835),(1188,4612095881731566354463),(1189,8302034753246612430993),(1190,517964540790104090),(1191,9224471048770289459410),(1192,3209999198797743497241),(1193,436896997308817433),(1194,106115489833113),(1195,914281307998478367),(1196,1126034609567867050),(1197,355801964828901393),(1198,265729972281516054),(1199,1094503917571113162),(1200,16309272763),(1201,5756068777307792465944),(1202,563003285842771994),(1203,67103057766500568564818064),(1204,999913480378343563),(1205,9224471048769685119159),(1206,61057026490673648194666635),(1207,414381199000559647),(1208,563003285641101341),(1209,563013732344275035),(1210,9224489063168194805970),(1211,396364600662482969),(1212,106115422724249),(1213,396364600662482975),(1214,562999985160208413),(1215,409845160357371926),(1216,355801964828868625),(1217,999913480378728583),(1218,4612231007310761402393),(1219,846779546565165203),(1220,563003285842886688),(1221,3357699264821437128733),(1222,106114214789265),(1223,851282596369686674),(1224,8191286724910715617415),(1225,123708011675801),(1226,111611974123661),(1227,109413689245831),(1228,13356163207),(1229,1035928531555958952),(1230,1121515062860415036),(1231,74962366992199753001402566),(1232,517963990832963606),(1233,116010759110803),(1234,8560329705973794537666),(1235,8523413676186859257991),(1236,136904701575337),(1237,1687659),(1238,1121523315976364201),(1239,9224493566767821938869),(1240,68917073730263064254103705),(1241,409860005039521823),(1242,4243165518152532746269),(1243,247715573772009497),(1244,1117027411990945952),(1245,581901340111485294469973606594),(1246,128108541313191),(1247,9187568546276319854759),(1248,100617260572807),(1249,9224493566766748197045),(1250,116009685147786),(1251,1121530454144155680),(1252,2776747707273948810177477944573409637905915968),(1253,4612194978517701885969),(1254,119303521927200),(1255,9187577552375861838018),(1256,292764215570333721),(1257,73450951463264434129584322),(1258,1013431976244936864),(1259,12282380423),(1260,1126033512673747122),(1261,391843957598208031),(1262,13825916982),(1263,544988885588344857),(1264,127005875159175),(1265,1013431975707648145),(1266,869290396869722256),(1267,810743601982406702),(1268,41542918568774276126167314797494239258),(1269,409875396927135769),(1270,391848903789723673),(1271,900811744359817350),(1272,391843406298734606),(1273,100617260769449),(1274,562999986703556637),(1275,4317056077788824887322),(1276,9224435015573008933003),(1277,1425487),(1278,414381199000559645),(1279,563013181447299101),(1280,544757697290793403921059741836),(1281,436899197540114461),(1282,544983389170819097),(1283,106115422748829),(1284,9224218816400803971211),(1285,4612231017210325770269),(1286,1126029114627301578),(1287,123155503849561),(1288,7158129430352400441490),(1289,134697892724818),(1290,4612231017211802476632),(1291,391830211756498961),(1292,522480785270988887),(1293,563013732679901244),(1294,128106058031264),(1295,409845160357371918),(1296,391830761847857166),(1297,698105774689484831),(1298,16711876725),(1299,619043469044415206315850285190),(1300,127005875314838),(1301,9224475522130125430938),(1302,12886425686),(1303,74962366992199753001500882),(1304,1094504467595583690),(1305,4243161012903637934105),(1306,15772401851),(1307,37783396492999086157029405),(1308,127008761258150),(1309,75566792792319196128297106),(1310,9224218816400803995787),(1311,1058449279075721355),(1312,1058470170937868475),(1313,83015275634702),(1314,133603213631654),(1315,9150404751430072582169),(1316,9224430485583491883162),(1317,1094477525197996179),(1318,9187505488733100589209),(1319,134706416484531),(1320,1121529362619465908),(1321,75566792796825545340256426),(1322,842273746773524627),(1323,136903694917813),(1324,9224214310602556022938),(1325,873792346357121158),(1326,7969754636150751019153),(1327,4612231007314720849945),(1328,119310837670039),(1329,136905506881717),(1330,127005875183751),(1331,9224466514930870706330),(1332,9224493566766748229813),(1333,53199119357155448965939336),(1334,9224214307853508649130),(1335,106115422879917),(1336,8966153550553756868782),(1337,75566534713553545852207242),(1338,517963990832963654),(1339,8191286724913869758603),(1340,8264843974741188075551),(1341,1094503917571096746),(1342,1008909132613640288),(1343,837757502158413910),(1344,1094503917571219669),(1345,436896997979717657),(1346,508942496047562769),(1347,508942496047685664),(1348,122407096840658888262115334),(1349,8412728729037172129949),(1350,564568668182813988854263464093),(1351,292766964349394973),(1352,1126002723327918234),(1353,819754099772031030),(1354,70730351734181270345859210),(1355,508960090112647185),(1356,508960090381549585),(1357,1126033512673779925),(1358,12214689846),(1359,15704965174),(1360,9224214309502306197658),(1361,12214657078),(1362,56221765636780341953028118),(1363,106114617442449),(1364,8191286724913870004363),(1366,9224430486133851676826),(1367,14564352146),(1368,8486322025257252274310),(1369,619041052557898095505270194318),(1370,9224466514930870689962),(1371,12215238710),(1372,9224430507025847632010),(1373,1126029113016328365),(1374,15436529718),(1375,106115020095645),(1376,564568667629312561060009681041),(1377,8117409665079062012051),(1378,7121294492848293650486),(1379,8117414157133615882380),(1380,128106460790951),(1381,1121529913046163637),(1382,1040428282691272873),(1384,1126003273486385299),(1385,544755278406032920444406988938),(1386,1103514961828012178),(1387,9187523502575880781906),(1388,6752256010986929799250),(1389,873796744135131270),(1390,75566829861463123251609746),(1391,75566792792319196463841419),(1392,4612194960923368349713),(1393,127005875363990),(1394,91812912316438),(1395,4624869764775942602002249773301894),(1396,1094497869652377696),(1397,7969714102104837243027),(1398,1008859097451601967),(1399,15906611372),(1400,619032285594986893483075625011),(1401,136904768397491),(1402,1876088),(1403,265742616665235481),(1404,481918149437308975),(1405,8744666513181148037259),(1406,9224430507024572563610),(1407,127008760782983),(1408,68917073748277462763585693),(1409,4624946529753796700167508703051933),(1410,128657693171850),(1411,576949579732901759349121204358),(1412,126458401448070),(1413,45944494199479898837565456),(1414,1121523315976298665),(1415,355810211233259542),(1417,123158188392481),(1418,927843788289327131),(1419,102265051283483),(1420,1121530463943221474),(1421,68010268680585699823026331),(1422,8929021365024385925136),(1423,8929251051358054056050),(1424,69521647212432485109850214),(1425,564559297937638673671957897362),(1426,70729134154481968390389898),(1427,98967590600734),(1428,837768498281513018),(1429,8412526040113757700186),(1430,4612231017210325721117),(1431,8412526042313250930856),(1432,56826413423925238221193362),(1434,75565021909394468820607146),(1435,75565021909394468820607149),(1436,619026846056105053289840967710),(1437,522480784801194034),(1438,864790096045736000),(1439,136904701575369),(1440,1126002723126616218),(1441,69823103782471361639809159),(1442,1040455772562309254),(1443,1094503917571063974),(1444,1094503917638443174),(1445,6862977020473640075402),(1446,9224214306203972616334),(1447,85768417288283),(1448,68915671624575129729958038),(1449,1116976276981891161),(1450,8264979100320718872634),(1451,8670987641421523443850),(1452,9187577554024525258919),(1453,10469777501),(1454,85768417247264),(1455,1089950282781990928),(1456,9261369030620455633052),(1457,56826413405907541311021203),(1458,435806883542358030672054009992),(1459,106115422920864),(1460,564558995484809328130700501135),(1461,995390085313699978),(1462,9224430507025579335855),(1463,37389040472561365564072881613588717628),(1464,1425515),(1465,56523923687580200839815198),(1467,9261310487122358526118),(1468,8412728724089973784721),(1469,96768768532615),(1470,1040438178832842927),(1471,873798944836411558),(1472,1062978720112394410),(1473,136354475475033),(1475,136905574105255),(1476,134705611301043),(1477,65289410570967669760229521),(1478,8597223194668955984042),(1479,129207717454011),(1480,68725987057694),(1481,1094503917571219657),(1482,8523413671788208767118),(1483,563003285641371677),(1484,106114617516192),(1485,134704335896755),(1486,247715023881977881),(1487,117112015798416),(1488,436899197137412125),(1489,927825092632322126),(1490,134702456807590),(1491,8634085116382599127127),(1492,96768768655499),(1493,1089973376687440038),(1494,941344690761965702),(1495,869298643206905886),(1496,129208119345182),(1497,9261355500028149792934),(1498,128104850071694),(1499,127558382452825),(1500,70730536080009972552138919),(1501,619028659481759488027248484486),(1503,7121262966551994310710),(1504,900812294585450633),(1505,562982392370028573),(1506,534853270023877722919169892497),(1507,83015208484878),(1508,563013731606028348),(1509,123159866613912),(1510,106115020071065),(1511,106114214731921),(1512,1008892086759727135),(1513,9224489063168194543794),(1514,9187041551993266470944),(1515,96768768458791),(1516,137454725931214),(1517,869291496851218574),(1518,12282093703),(1519,1121530459916198055),(1520,9224466535820987424915),(1521,68915413320611904489668742),(1522,67103057766469776668508186),(1523,7158129430351393734795),(1524,138004951490731),(1525,1117019716348870822),(1526,7158160950600714543242),(1527,869283245211238416),(1528,75566571647587284057178284),(1529,1103480874954039442),(1530,932341339932188702),(1531,100617462005907),(1532,1121523862846480534),(1533,869287097797943326),(1534,1126029114626900138),(1535,8412584591307564245134),(1536,1116991675178483832),(1537,8671005664617467854987),(1538,1089994261569142806),(1539,66528306159702),(1540,133049028091990),(1541,85772310077578),(1542,1058442681200779430),(1543,70729835225346106966786186),(1544,62871780364736984255660168),(1545,68915893012529460567990440),(1546,824256598813925514),(1547,1094478076094898346),(1548,8929224034708830453926),(1549,4612203982418153283610),(1550,4612203982418153299997),(1551,136355684065397),(1552,9150675030637351862389),(1553,124806650757288),(1554,9150625516330956480680),(1555,8412557571359201657000),(1556,564559297457987292910505246854),(1557,8412526040113757872262),(1558,106115422871725),(1559,133049028092016),(1560,869298093920968871),(1561,106115489980585),(1562,9224286370945775779996),(1563,8670843516337842946223),(1564,1089995916138832007),(1565,15772180667),(1566,586853402463107160786244788366),(1567,4612194984015260254237),(1568,4612194984015663161404),(1569,619038935314314707081465405594),(1570,6899906541816393212043),(1572,68915893003520062491336849),(1573,133603213631623),(1574,8412557571358731862166),(1575,8412557571358731853959),(1576,9150593950445862617120),(1577,1062978719843836074),(1578,4464630029828476837910),(1580,16711819465),(1581,7674777890850203615367),(1582,9187451422445546053798),(1583,1103498469489172659),(1584,9224214307853374431371),(1585,824254950485901447),(1587,851276548451647627),(1588,9224214310602354802835),(1589,75566534713545298776735883),(1590,1126029114626941098),(1591,127005875388591),(1592,8523422685585472848022),(1593,977369639960068230),(1594,563003285641101342),(1595,4464634545523806363673),(1597,136905439903924),(1598,385054),(1599,1425438),(1600,1040437628540108969),(1601,106115557187614),(1602,15435964446),(1603,544988887400505376),(1604,127001244287006),(1605,8671010152272834715817),(1606,123708011577497),(1607,810742502202212376),(1608,1053941280395296874),(1609,100617059377302),(1610,3357663238223441420305),(1611,9224218816400804126867),(1612,68915929865476964667949194),(1613,75567014405448560801054888),(1614,927840490828922958),(1615,15705358383),(1616,85765866643483),(1617,702593979610554382),(1618,83566574952471),(1619,1008905284121591904),(1620,85768014356507),(1621,6862891406993494630427),(1622,102264782405655),(1623,100065758928919),(1624,1008885483583037465),(1625,564555065922452710034360025104),(1626,1035926881885814886),(1627,3357519108191891464209),(1628,4464630029828476887065),(1629,391843957598109727),(1630,8966176069101918019757),(1632,292766964819157017),(1633,1022380894805778519),(1634,15033172015),(1635,15033811040),(1636,74054934573054055740252334),(1638,554661217604986372478236524689),(1639,8264573708180373348366),(1640,8264843959342454792206),(1641,211686776753012753),(1642,837769598330101899),(1643,1035911484024561697),(1644,869298093920878737),(1645,137455598461123),(1646,9224471048768611377335),(1647,869298093786661009),(1648,5755947148233761243167),(1649,792729753027199111),(1650,3357573159633824243729),(1651,4685689757393031021134186086137887),(1652,810745251450986582),(1653,123315045737123898500644930),(1654,1126029114626900011),(1655,100616455266439),(1656,837770148085809267),(1657,1040455772629491847),(1658,9224218816401206624403),(1659,9150625516330419536014),(1660,6899789433930282745942),(1661,133605897412694),(1662,8523395675534191108231),(1663,9187568546276319846567),(1664,1058442681200525451),(1665,932341891634380939),(1666,1040455772562309263),(1667,70729798237268071574225031),(1668,8966176092742692946054),(1669,136905574064281),(1670,9187573052624927580329),(1671,1884246),(1672,563003285641543712),(1673,1013428677307007121),(1674,564568668182813981154997411985),(1675,564568668182714883271296229521),(1676,1103485825038254236),(1677,15435915350),(1678,68917073752787108832157841),(1679,4612194960923368480800),(1680,66801121247810366739685512),(1681,704559),(1682,1425494),(1683,123708011577489),(1684,5050884559977448772069167811788957),(1685,616563056637872157411526312093),(1686,53332085841953),(1687,873798944836411561),(1688,824256590491410458),(1689,6752197464743073595478),(1690,1121523857074389024),(1691,3357663238224448061471),(1692,8929061901823508865193),(1693,616563056637872164009267445920),(1694,9224430480085597937803),(1695,15101321302),(1696,47283362340893),(1697,544971293066715168),(1698,824256590491410446),(1699,133056612122738),(1700,4464503914743111925791),(1701,136347495702621),(1704,6973711533059362496566),(1705,6715177846115918069792),(1706,3209981192645638348817),(1707,68726993723485),(1708,53332219789329),(1709,7084112727590109184032),(1710,100617126535303),(1711,558499686013730833),(1712,8228094636420488208523),(1713,74958012939023534180794385),(1714,337597330892893319903273372579944410644567),(1715,1008892084948238368),(1716,5940500178806803988496),(1718,1126030211521290394),(1721,15704752156),(1722,8523413688831578595462),(1724,74962329603254614212468765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577891,get4 s2577891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8540918395007d 0x14ac00280cb018a 0x16c63a81430896 0x320c1838305067e) (w 0x16b40be813d0d42 0x46608c81b30352 0x22dc0be86e30559 0x6a40be8119014a)) (q (w 0x185c1f68626814b 0xfe43ce411987de 0x1f6209ec61b0952 0x18a2156c677136a) (w 0x170e30183ef936a 0xab615289cb0559 0x1b8e537823f1259 0xa9409e82ad0b85))) (q (q (w 0x4f60d981a902fa 0x79a156c40d0019 0x50c0e58307063a 0x16642ca8211055a) (w 0xb4442d81170202 0x22ac0d485ad05a6 0x23cc3f0440d9152 0x22dc20682a5027a)) (q (w 0x1b8a09ec0a50352 0x4f4000440d8b5a 0x114c6bc867a827b 0x2ffc59745c3894e) (w 0x1d40218c2d1146 0xfbc30d46e380e2 0x22dc2e143ef8c06 0x15043ba45c3854a)))) (q (q (q (w 0x14fc3da47ff8a86 0x136c3ac8773134a 0x1f821b1c4d906c6 0x170e15285c314f2) (w 0x114c33d897f0f41 0x22dc16980ed094e 0x6a40be813d0b86 0x31fa09ec001014a)) (q (w 0x1a5434582971646 0xc140808a5a8eb3 0xcfc3ac82d3060e 0x16b409e8c830d16) (w 0x29600080a51156 0x129c1fc84530fb5 0x44c380413d8952 0x6a405281138d26))) (q (q (w 0x333a3acc17d0002 0x1a4c14b87a50dc6 0x217e2d6885e9147 0xc743d286e31a89) (w 0xb4c08086bd10be 0x1a4c3ac88a31156 0x6cc052866d0c3a 0x60be80010352)) (q (w 0x1d4052c9f10b81 0x1b8e5da8d348b83 0x13ec279475980e2 0x10c3ac80a491e7) (w 0x22a414f86b10b82 0x10ec52740a5838e 0x2944e6892d8b2a 0x1ec54440a588f6))))) (q (q (q (q (w 0x203c3718043003a 0xc6418b81d300e2 0x1ac45ea820713e2 0x181c30988a9053e) (w 0x71e30681c70c3e 0x112c0e9ca250aa9 0x18a430d89a1082a 0x183407e828f038e)) (q (w 0x16d2052c0a508f6 0x1d6402141c7843e 0xa7c35885c113e2 0x1c3c07e81c71152) (w 0x2684225892c838f 0x3f43d181c70fc2 0x2724052870f0c5a 0x544184847b02fa))) (q (q (w 0x16b400081bf02b6 0x423d813c814b 0x1e8209ec0a502fa 0x4f447441c788a6) (w 0x69c24c40a5814a 0x29600080a5027b 0xb9c63e881710d9 0x6fc0ad81510612)) (q (w 0x294000813d0b5a 0x56c0a88306814b 0x29409ec4990b5a 0x10ec62f40a58002) (w 0x11ec0be89c6840f 0x29600080a5040e 0x18aa18bc4531ab1 0x35a218cc4531ac6)))) (q (q (q (w 0xc640d3817d1ab2 0x1f8a18cc17d034e 0x5f418c862d062e 0x424c80a5034e) (w 0x1262052c001027a 0x405283178352 0x187453e8418814b 0x56c0d381510612)) (q (w 0x29434985ad02fa 0x126400043198002 0x7e443043198632 0x331416b83090086) (w 0x6fc08b815b02a2 0xa8c10382a90b2a 0x2942d683190e02 0x5f447342a98002))) (q (q (w 0x5446b24319814a 0x1ec415483190932 0x409e8001014a 0x19b44518112814b) (w 0xc5c05241138c3a 0xe4423640018002 0x2962ca8593086a 0x99209ec4fb0fd5)) (q (w 0xaa610f815184fa 0x18da18bc5370f39 0x18ea18cc8ed148e 0x18c220cc8ed1226) (w 0x99a2daccaf01e6 0x32622e0c28103de 0x50a303c1e7001a 0x1a8a309c011001a)))))) (q (q (q (q (q (w 0xe9c290461f908e 0x1b8e1b58a748d47 0x7ae34d81eb0e11 0x1a8a3acc2e11021) (w 0x1ef2351c5ad0462 0x132c4b54811912e 0x16a42d685711812 0x225e3de8b1e90c3)) (q (w 0x1ea2451c1190951 0xb8430648e78a76 0x275c2f148e98c56 0x72c16848ed85ea) (w 0x24b6003800d1227 0x186a49fcd570fb9 0x35b24d2c62d08fe 0x2e4435049b58b5a))) (q (q (w 0x19dc18d87dc9393 0x291e02a8142944b 0x293e33b812f0f39 0x28ae2d683231455) (w 0x296e35886070615 0x16b430386130615 0x123c24585de94f3 0x123e50f865c8917)) (q (w 0x31d253ec3170085 0x2a2634f86a108a6 0x1a1a555c8130f25 0x203a567c7351026) (w 0x14dc3934b11825a 0xa3c40d895c963f 0x347c34d481b9786 0x322434b4b338d42)))) (q (q (q (w 0xc4c576833696eb 0x114c4c44aed8f62 0x2e464c4872c970b 0x1b325dec1f71755) (w 0x1d025eac81f04ae 0x1cd2623c0430a6e 0x6444074c57903e 0x14dc03a862698cb)) (q (w 0x6444f84c758086 0x2adc02185370f16 0x29942f14ab798ea 0x22ac3f588af147e) (w 0x31e6021853718eb 0x9b463c81911215 0x10c29b8ab70c4e 0x1e0407e86fe84db))) (q (q (w 0x2ade0fb8a449217 0x18643c08cb70cd1 0xc6c33185289933 0x16942d484d5047a) (w 0xfcc2ca87dd0ae2 0x12a42258451089a 0x14dc29e8b5b094e 0x19a211ec1910086)) (q (w 0x8f41f9c781143e 0x8f60c8804300ea 0x1fe41fb80f70915 0x19ac3d0866f08a6) (w 0x6443ca86b90ea2 0x19f207bc04300ea 0x287c0c8867b170a 0x644021807501ee))))) (q (q (q (q (w 0x10c03a823d07e6 0x14dc31340f78322 0x9b402180f7047b 0x16a41d985f081ef) (w 0xd2c239426d8b4a 0x9b613683b38692 0x16543ee85710f72 0x1134228844b0952)) (q (w 0x14f429b8191094e 0xd3c27643f38086 0x11fc3ee43f786aa 0x10c29b831707e6) (w 0x122e4c4870e87e7 0xfce02183f31a45 0x1f7a26acd490f41 0x11cc1388411129e))) (q (q (w 0x16c42b88851075e 0x12a4407813504da 0x1efc36587cd0faa 0x16b42298451089a) (w 0x129c23f83b30322 0x1e403d819108fe 0x9b60c88338826b 0x4d413682e10fc5)) (q (w 0x14f412b825909aa 0x27c402185370a82 0x6444c441358322 0x4d437f88470e1e) (w 0x4d60218d2307e6 0x31d212bc98b0cf5 0x9b60a088ab11da 0xebe11883a700c1)))) (q (q (q (w 0xece45785e300c6 0x9b463c8323029e 0x10c29b88a91156 0x2045ee85e2829f) (w 0x22ac0218537029e 0x64451288c2829f 0x287c33b426d8a6e 0x29f429b826d0322)) (q (w 0x3dc09a814f0086 0x8961128308829f 0x9b64198a650f31 0x17b21f9cc870f99) (w 0xfce1f98a65190e 0x11fc3e78a651069 0x9b613683f387e6 0x40404281ff1685))) (q (q (w 0x4fc13644d5806a 0x9b62a082e70282 0x1aec0318081075d 0x22ac3cd879914ca) (w 0x13b62d68a58875f 0xfcc00180810765 0x14dc13688ab075e 0x33e2136c53d0a82)) (q (w 0x9b43c543af8282 0x9b60c880430a6e 0x14dc0c882c70fb5 0xc6c43042c78086) (w 0x19a43c887870f12 0x9b45ad82c70f1e 0x150407b8135029e 0x147207bc0430a7a))))))) (q (q (q (q (q (q (w 0x4d62d689b5044e 0x12820a7c6b114f1 0x90c0b240f781ee 0x9b62d683250612) (w 0x8962d683250449 0xb1e00380111965 0x31ea1d9c2b90d61 0x140a443f3842a)) (q (w 0x132c45745298006 0x2f543ee45f18fd6 0x14dc0c883170e4e 0x1b2e40786fa8cc7) (w 0x3de07b86630085 0x59a331c13b0de9 0x34440c47bf80d2 0x206601d80b48ff3))) (q (q (w 0x24b2430c0e10239 0x73c48948ab8d62 0x3de07b8cc69187 0x1af2476c44b1341) (w 0x1422496c141027e 0x253e2d682d301fe 0x2ae24dacc5f0b29 0x16b45294a598b5a)) (q (w 0x40407f84d094f3 0xc941918b2694fb 0x1ddc29387789573 0x1bec170877c9687) (w 0x2a4c1708c0096b7 0x19ec2298668970b 0x31e6071812698eb 0x3400380110bd5)))) (q (q (q (w 0x3de07b8c7e9967 0x3400380110bc5 0x332e20a8556997f 0x83c33f4ccf8522) (w 0x1f5c23f879a8cff 0xcac126816699f3 0x14741208bf0849b 0x16ec2b44bf18b5a)) (q (w 0x14726a2c5ad0ace 0x34c1834d49849e 0x262a6a6c56f0a12 0x15f42c94d4f830a) (w 0x35661af899e9aaf 0x1cd207bc0f7188d 0x150436b4c479342 0x6143304d638e7a))) (q (q (w 0x86e10d89b29acb 0x86a371c44b0dc5 0x504357421b851e 0x35a611f86069367) (w 0x14226b5c0fd0595 0x13ba6b6c6b10022 0x35be1a28215041a 0x35c60c2818f0c05)) (q (w 0x15a26bbc6b10a11 0x15a62d682b5057a 0x326a5e8cbd10d41 0x22aa64dc5ad0d62) (w 0x1812455c1e70022 0x329a0cdcd710336 0x6cc4c6828516ce 0x83408982d09af3))))) (q (q (q (q (w 0x35e430e818113ca 0x3dc4bc866d0d26 0x35e650f871a8227 0x2fc45fe84dd0c0d) (w 0x25726bdc5ad1846 0x35e432f4d7d830a 0x1a6c58b895a9af3 0xd9c3034d7f8c4e)) (q (w 0xd9e61185ad14b2 0x1a4a6c0c31f0681 0x6043364cd199a2 0x275c07f81ca9b07) (w 0x23126c2c2d305a2 0x1a6434286551952 0x361e35088c58d22 0x35f26c4c98b0ce9))) (q (q (w 0x6140f54d7d81fa 0x35ee1948d7a83d7 0x1a7c30284531531 0x255254cc69b1392) (w 0x22bc07b8bcd1af6 0x19dc6be869a9af7 0x14dc3d587270e12 0x35ee6bd80470086)) (q (w 0x1a3c3c08cb70c31 0x355265bc0010cd2 0x6cc65b4d55831e 0xc7c66f4cb782fa) (w 0x25e40f586769afb 0x14dc18b869b0f16 0x33146bd80f70086 0x203c34941eb8086)))) (q (q (q (w 0x1e2c6aa86269af7 0x10c29b87090d36 0x7ae07b81eb179e 0xcfc0d480010659) (w 0x7ac6624d55868a 0x60450f41eb8086 0x2a243474d8b80ea 0x2fc429e8c909513)) (q (w 0xca44558c2309ba 0x36365e6897912aa 0x363e30c8ce50e31 0x2f0c265828f129d) (w 0xfbc30786230c4a 0x197a1f7c6030c5a 0xfbc03a8a1f19ca 0xfbe6c7853d0a82))) (q (q (w 0x66c1f7866f0f01 0x31f40c2855c87df 0x157607b81eb1b1a 0x1f7433b881b0e4d) (w 0x363463e855d0a6e 0x26222aec0f703d6 0x1e5c338882f030a 0xa1436888ab0d6e)) (q (w 0x32dc1a28b6713ca 0x7ac63e8d8d0aba 0x63c669455d81ee 0x206e0c78ce48cdf) (w 0x26b43f5494f8c32 0x1a3a4d6c5930abe 0x19bc11e4a999532 0x2eac07689ad1532)))))) (q (q (q (q (q (w 0x85410682d705a2 0x7740d48979068a 0x45c1a0423d979e 0x14b42cc82d7061a) (w 0x19546aa8215041a 0x77434786a11512 0x14b65e7819b03b6 0x1b0c08b8a4510f5)) (q (w 0x8342cc859305ae 0x19be0ed81dd042a 0xcfc1a28cb70659 0x19be0ed81dd0cde) (w 0x83416885c307dd 0x22dc0ed81dd1aaa 0x19bc2968bcf0336 0x8f40cd852d1932))) (q (q (w 0x3dc0f5855d179e 0xb5c03a8bc6847b 0x329c5e7820d0c3a 0xd1438e83290276) (w 0x2f340d4897912aa 0x27fc14789e887df 0x14b618a85ad12fa 0x1c7400081130689)) (q (w 0x225445b87830a5a 0x1e4c3d883ef0cda 0x10c11e81eb0d26 0x62c31d400181ee) (w 0x68c31840f78322 0x308c6bb41138322 0x4459541eb8022 0xc1c42f8c14847b)))) (q (q (q (w 0xcfc1a081bd1892 0x61431743ef8b5a 0x65c32a452d8316 0x32fa0cbc52d0c62) (w 0x1e5c11e452d8f76 0x157631082c6847b 0x170e53d82451461 0x19be0bc80750c1d)) (q (w 0x128c12980011705 0x18fc58a894290f7 0x129c23f8790912b 0x4ec6728b0a935b) (w 0x27a4656866e93d3 0x94c00089ad1512 0x94c0008b830946 0x253c34749ad8946))) (q (q (w 0x357c4d2494f8e32 0x18024f4c4a708fe 0x115432686531396 0x94c000894f13d2) (w 0x74510494f8946 0x253c34886430f02 0x94c00081ad003b 0x253e1a0817d0946)) (q (w 0x190c45b893d0f01 0x24f625182530002 0xd441b483a1115d 0x13a427c857907c6) (w 0xae42c082d11336 0x15dc2cc85951156 0x94c253844b10f6 0x274054893d169e))))) (q (q (q (q (w 0x5f44a781bd050a 0x94c0008341067e 0x26b45a9487b8946 0x94c000844b0b32) (w 0x126c49f493d8946 0x316a49fc4a7134a 0x24f449f494f8756 0xcfc0be8287042a)) (q (w 0x24fa43dc87b0682 0x1e041f78455035a 0xd0425187970c86 0x194c22a8790927b) (w 0xf8c1cc8965135b 0x14040e78bdd06ee 0x160c1b0835d117a 0xa9409481410b2a))) (q (q (w 0x112c5db8b830546 0xa2c49f885b081a 0xd042d681bd017e 0x21ec437893d067e) (w 0x103625182530002 0xfbc253882f0f09 0x24f420681ad169e 0x128c12980010682)) (q (w 0xa1429643ef90f6 0x31ec5c1893e881b 0xa1c1068215148a 0x41f781dd067e) (w 0x5c443d84a304a6 0x128c45b89c687df 0xc9c15e88b718a2 0xfbc25182530002)))) (q (q (q (w 0x112c4ce89ac905f 0x128c1298001094e 0xca445b83ef061a 0xfbc25188a91156) (w 0xca46b3486f905e 0x2ca243dc4a3047a 0xca43a68c8f0d82 0x2a245c1887b16ba)) (q (w 0x94c000882f10de 0x2bd2417c3ef0946 0x1b446478671130a 0xc74190831f1156) (w 0x128c1298001105e 0x22dc2ec482f87de 0xca40c58c8e90df 0x20bc0cb8327175e))) (q (q (w 0xfbc25182530002 0x21ee0d68344905f 0x400e493d850e 0xc8449e84a304a6) (w 0x31ea00ec82f07de 0x7741068215148a 0x128c09e8bb687df 0x94c00088b7094e)) (q (w 0x4f6251882f003a 0x7409e88b718a1 0x7625182530002 0x4f60c781a10c61) (w 0x4f4302818b0c01 0x740cb893d0343 0x128c1298001105e 0x20be22a8648803b)))))))) (q (q (q (q (q (q (q (w 0x1d1a49fc8771755 0x434380f71ab6 0x1cca4b2c4a304a6 0x431d896508aa) (w 0x7600e84a304a6 0x5940b5843d01d1 0xb4c0ff810292cb 0x1ac24c2c99b05a2)) (q (w 0x6b466f499d95ea 0xca4193823c938f 0x1e6c3f8872493d3 0x1c9a510c53d13ff) (w 0xdb2544c79d0fe2 0x258254cc331003a 0x1f3a585c331003a 0x1f4a58ac7991312))) (q (q (w 0x14f451a879b1342 0x1f62595c331003a 0x14dc5a7c79d1342 0x741b68a2096a7) (w 0x2d4c078818b0662 0x2c2c510c0f108aa 0x288407884551656 0x29fe0d68a7e9443)) (q (w 0xd0419f82870379 0x2c2e0ed81dd065a 0xca419f824902d9 0x271e19489c69657) (w 0x21ee143887b1615 0xb4a585c18b0fe1 0x1e2458580ed0436 0x743c0871906da)))) (q (q (q (w 0x4ec3d1421b8662 0xc9c5f14b538e5a 0x2f1e4e381ad0682 0x1c6210dca210435) (w 0x288407687811616 0x1e445c189889617 0x42c5f1c4a30f02 0x156c2d74c158316)) (q (w 0x186c09d860e8ab7 0x31460bc817500ea 0xcc400e89610435 0x6f4193833e8437) (w 0x32660f089e50516 0x6b430c881b0f01 0x1e4438c8bc30cd2 0x10ec2c14cb78682))) (q (q (w 0x3440638b2b014a 0x32640de899d055e 0x296169858713ca 0xb4c14782b5196d) (w 0x1e4467087189933 0x29464c899d138e 0xa3c2c384a304a6 0x2fe463d40a585a6)) (q (w 0x2c2c0528c1497f3 0x2960858a210436 0x1cac3f18bc30cf5 0x1c9c40f879c9617) (w 0x26941fc8c1580ea 0x344264cc4a70956 0x302427b4cb79706 0x1e3c5c1878b0f0e))))) (q (q (q (q (w 0x1f5429887da9813 0x2ef60ee8bbc997f 0x42c251887b1931 0x1fba64cc0a50316) (w 0x2eac10885990a82 0x7745de8c990896 0x86c08584a3014a 0x86e14b86c6814b)) (q (w 0x62c5108d110f21 0xd841c88a508d8f 0x266c14b8c7b0a02 0x1e2c29389728fdf) (w 0x15c43c887890f02 0xcc400e8595146a 0x2940c5810b17c6 0x29651086c70896))) (q (q (w 0x148a290c8bb0a41 0x1c61446c78462 0xcfa4b9c00d03ce 0x2886168899b041a) (w 0xaba528c351100d 0x2d5438d4be38572 0x2944e484a696ab 0xd0443d8bae9853)) (q (w 0x1814052810b0946 0x30a40be8197027a 0x1a3a09ec0a50216 0x4f6052813d08aa) (w 0x16925d7c49b0c09 0x149c2b886a11392 0x116c34f85950d36 0x28d434c8c290896)))) (q (q (q (w 0x4f43508331003a 0x281c0cb40a5814a 0x4f408580a502fa 0x2f34194852c814b) (w 0x16960088912827b 0x244e5e683291155 0x65a2adc55b0b25 0x2d72614cc8f064e)) (q (w 0x26243684c9992aa 0x359c5e6832913d2 0x30a264ccc990946 0x91c251860110f6) (w 0x21ee0be8341068a 0x35c43108bcd058d 0x94c2f242c7831e 0x1886198801d0bcb))) (q (q (w 0x11fc40d887b094d 0x29431c86530c86 0x27940d48d669037 0xfa243dc4a304a6) (w 0x244c6b34a5194a2 0x128c43d81b30682 0x18845de881b1152 0x3b44d0866890f7)) (q (w 0x32cc33582b505a6 0xd1448982470cf2 0x21ec0be81850682 0x18845de88a91036) (w 0x21ee19483409037 0x3264614c5370c99 0x14dc09e4c99814a 0x19ec2ec867899bf)))))) (q (q (q (q (q (w 0xc3466f8bd1116e 0x32640be81850682 0x294251881b1852 0x323a310c621177a) (w 0x14c4325481b957e 0x244c4aa4bd18c9a 0x3fc4a349139152 0x3004229874c928f)) (q (w 0x32665e689550652 0x18ac33d8d8b0f41 0x2960528c2899bf 0xdb45de89131931) (w 0xcfa489c331003a 0x15e2614c0bf057a 0x160c27488bd12ce 0x2a641298c291756))) (q (q (w 0x7422585950b32 0x259e31084a30662 0xd141a082471a31 0x112c2ca89670366) (w 0x259e31080a51226 0x244c66f84531a45 0x2a664b38621014a 0x114c3be84290bd9)) (q (w 0x31d2214cd23161e 0x29c04c8429030a 0xb4c0ff812701da 0x251c15a88770576) (w 0xd041a28247065a 0x244c2258331003a 0x2944b38a990366 0x94c45740998c42)))) (q (q (q (w 0x1e2204cc099014b 0x26fc5d544298a62 0xc410146219152 0x259e12987ea9227) (w 0x30bc26340998132 0x31f254cc7d90fa2 0x1fc433540998132 0x28d44574c9992ba)) (q (w 0xcc400e809919bf 0x4fc319409984a6 0x339610a84ee99c3 0x19c46594d1183ee) (w 0x29bc1138c6c9967 0x348e61a85229a33 0x35561a883a71185 0x356e32684550f15))) (q (q (w 0x1c625d3cba70f11 0x19a26afc63908aa 0x17626b8c62f08aa 0x85c0204d778922) (w 0x33762cf8cdc8083 0x8922dac2c30b69 0xa1c20642258282 0x29fe53f8a2c881b)) (q (w 0x25aa590c7b51641 0x167c534496b8b3e 0x31ae2d08c6a94d3 0xab22fcc49f0bf1) (w 0xd6c44042ad89be 0x2d8e0668b629103 0x2b0236ac1dd0da9 0x69c68b4ac1834e))))) (q (q (q (q (w 0x36360c68cd29a2f 0x34a257ec5a115f9 0x22a44df4d29893e 0x33fe4548cfe937f) (w 0x363e265859d0acd 0x1ac26c8c18512fd 0x229c28e830509ba 0x1f6c54c87c89b27)) (q (w 0x91612286069533 0x1e643e78c1b0ce5 0x144c27a48a5914a 0x365e04c8cc49b2b) (w 0x36663c987f10e39 0x189c33b8d8b0f39 0x6e40d885370d36 0xd4c2b34d8b9b2e))) (q (q (w 0x13044ea846e9b37 0x186c0c3864288df 0x61c3014d9d8d22 0x36861298cde9b3f) (w 0x1ebc3d6886f0f61 0x19dc193840c90df 0x236c4f28341068a 0x1e746178727177a)) (q (w 0x14dc3f587db0fba 0x36866c582531b42 0x30024b1c9630c61 0x25726d1c31f063a) (w 0x105c2604da582fe 0x258c0bf8d9e9b4f 0x36a60788c049b3f 0x1e0c3498b830c8a)))) (q (q (q (w 0x1c00685a49b57 0xc741f781e7133a 0xfbe12388a90b0e 0x2f1a1f9c1dd07e5) (w 0xcb45d580070022 0x17ec04880ac8b4b 0x273c5bc894b078a 0x22a44c280130016)) (q (w 0x11742cd85930082 0x164c0ff84e90b2a 0xad415e88771336 0x94c6cb89e50b4a) (w 0xd041f782471152 0x36846c5834507e6 0x1304025846e8083 0x1794020404b9252))) (q (q (w 0xf161278bfc8083 0x3400881cb1689 0x169661181e7000e 0x30622f2c27f0085) (w 0xcfc0ee804303de 0x73a2f2c0410bca 0x28543d345fb8546 0x24a63d887ad0f56)) (q (w 0x17942668c251039 0x364a4a5c0410086 0x2c524c2c5a1045a 0x3c45a749cf8a66) (w 0x5f44e7869b0c9a 0x24a44e7cc091706 0x114c38e49299706 0x114c6874a158e32))))))) (q (q (q (q (q (q (w 0x2cb43364b159ace 0x1ec43d687930e3a 0x24a44aa8b15962a 0x14fc3bc492982fa) (w 0x1f325a7c7e50f92 0x30263ed8bc78a66 0xcfc13d89851252 0x30ec59a4929899e)) (q (w 0x24a260cc5a1045a 0x252c02080430bca 0x343e22989a09253 0x228e45b817d1145) (w 0x362e3d585350ee1 0x2c2c34f48a39146 0x2244aa88a29617 0x2f745fb81d10206))) (q (q (w 0x27413d8c2315c6 0x2fac28a887f04c6 0x252c49481fb0b5e 0x228e2f280410086) (w 0xa2e2d08d190515 0xcfc1458c2d1309 0x1f2c45287868517 0x285c34d48a58a66)) (q (w 0x1e2c313864d162e 0x207414588a5914a 0x6dc0d885e5099e 0x196a145c8a30372) (w 0x1a0437786f30dc2 0x1a062668c250dbe 0x2f74370c0cd0205 0x145443f8ae305a2)))) (q (q (q (w 0x10c2d781fb184a 0x6c40db828b0d02 0xa2e2f280411146 0x168418f822d17f9) (w 0x1bce0be8b148d03 0xc9c19489cf194d 0x1a0460486f30352 0x2eca379c4cf103a)) (q (w 0x1bcc0fd85af10ee 0xa2c2f280410086 0x1b4450d852c8de7 0xc7418f8c911842) (w 0x1a044f348a3861a 0x2074452831d063e 0x22345be48a5899e 0x252e021892983f6))) (q (q (w 0x6c40db81b9114a 0x1794145833b0de6 0x14e43e5428b8082 0x14e43e745e58fa6) (w 0x346c3c446f38fae 0x1e9c29f8770930b 0x279e29f877e939f 0x9fc1a086811145)) (q (w 0x1a060218345099e 0x13345bb8a1d17d5 0x28d40fd888d0b5e 0x104021828b0d02) (w 0x228e299852c8d03 0x309426c884d0681 0x360c3494a1b84fe 0x2c5450ec19b0c3a))))) (q (q (q (q (w 0xd141418a1b1812 0x308427b8b20962b 0xd04193852d1802 0x9ec13f8b151706) (w 0x114c27b4b179436 0x329c6008c211642 0x255407a8bcd027a 0x9fc13d8a1b162e)) (q (w 0x10c3408345162a 0x229227bc28b0082 0x286c1a0827f0506 0x229614580410086) (w 0x14b46008c2118ed 0xc9c3a68b21191e 0x9ec13f8341114a 0xa2c02080431436))) (q (q (w 0x22960448c028e9b 0x14cc2f1881d169e 0x13045d68126962b 0x20744dd8b4e962f) (w 0x119458a84d3001e 0x3fc0808b1708be 0xcb40f282bb059e 0xd0413d828304fe)) (q (w 0x30845b78896859f 0xc9c09e884f1642 0x9ec13f84f7059e 0x10434080431436) (w 0xa2c3a68341061a 0x10c1458a1b1812 0x4f614583450082 0x4f4145c36d1039)))) (q (q (q (w 0x7ec2b182d0859f 0x9fc16785af184a 0x4f6020813d0086 0x117e3d884530f21) (w 0x10c09e8929059d 0xca442040418082 0xd0c5d48b24827b 0x1c8a167ca1b03f6)) (q (w 0x1e6a27bc7250a72 0x19b22b1c7990a72 0x15cc263468182fe 0x1d36193882a898f) (w 0x183a415c3f91349 0x121c2d448419396 0x992427c3150f3a 0x6e46bf49a58446))) (q (q (w 0x77469c49bb82fa 0xca413d833e9437 0x2c5e23f8276962b 0x2c86327817f0cf1) (w 0x2c3a592c27f16f9 0x14ec3ba4b6f81da 0x279e4f387ce8eeb 0x3c1a8808d07d1)) (q (w 0x266a5bbc009069e 0x64c30249f393e6 0x64e6cf89630caa 0x258e39385330e45) (w 0x1eac5d6c5330f4d 0x31de141833e9767 0x1eaa5d7cbaf0d25 0x34663ed878b08a6)))))) (q (q (q (q (q (w 0x1a4268dca150e55 0x26ea69ccca91942 0x19bc34249bb8362 0x4c0658bba8cdf) (w 0xc126bfc2d30206 0x309c6c1c2d104b6 0x340603f8d009b27 0x32d26cfc1cd17f9)) (q (w 0x44c34348a39146 0xc4c5e440f781ee 0x178c29984d29793 0x36b60c8869a9b43) (w 0x614330813f1365 0xa8c0e649b38d0e 0x4726d7c309060e 0x1a1a6d8c0db034e))) (q (q (w 0xa3c1784d659aca 0x36d60d381649b67 0x36de11682a30615 0x152e255854b0671) (w 0x35940ce81910ca9 0x35960c884d0833b 0x36e639881910d19 0x36ee39e81910d2d)) (q (w 0x236609088d90239 0x6744d9813f1ac9 0x35966b286ae9367 0x24aa6dec03b0159) (w 0xadc0b6492b8b3e 0x37060c8869e9b7f 0x370e39e85390e7d 0x15d26e2c1bf023d)))) (q (q (q (w 0xd440e7457580be 0x36dc116830b0a46 0x14e42f74db78b42 0xc4c2d44dc789a6) (w 0x98a6e4c47f0ae6 0x28246d74dcb83de 0x1c8c29f87169413 0x373e0d381209b9b)) (q (w 0x1f1a06ac0d51345 0x14fc3bb47758eea 0x1a623bac7750a72 0xe124d1c6970a72) (w 0x2f826e8c05d00aa 0xf4c1d44be181a2 0x374e0c88b3c87a7 0x26ce0ce81411365))) (q (q (w 0x375634a81910e75 0x341a488c91105d9 0x62431f4dd783f2 0xd3c1a883de9bb3) (w 0x16d62da85c69bb7 0x2faa2e3c1d71b3d 0x171a6cfc1cb03aa 0xc6419c45c783a2)) (q (w 0x377e1158ab09bbb 0x2b726f0c0f31205 0x378e1aa83530026 0x1f4220cc4190ded) (w 0x180a6f2c9ab0a6a 0x1a1a6f3c18d0306 0x32c43494de98d9a 0x1dc20d0c1a10c8a))))) (q (q (q (q (w 0x64439f4cb19b72 0x64439a4db98f52 0x36e434c4deb8d22 0x18ec0bf86869bdb) (w 0x6243174def8cc2 0x37ce17188ea9be3 0x1cfa6fac1890e5d 0x3bc3f8439d873a)) (q (w 0xd7c1b084969bef 0x1cc429d873e892f 0x37ae6f587929bf3 0x1cc46fdc53f0e79) (w 0x37fe55f8ca69bfb 0x1dde4d58de50eed 0x188a4d5c4070981 0x6c46954e0184f2))) (q (q (w 0x381649083449c07 0x37c264ac18d1929 0x2e646114df18306 0x381e0d48bcd027a) (w 0x1302704c13b0d0d 0x185a705c407036a 0x3836398868d031a 0x1cdc33681830d25)) (q (w 0x1fc4349419d833a 0x26ae0dc89aa9c1f 0x1952708c1ad19b1 0x37bc6f88631032a) (w 0x19f40c18746832b 0x199c0bf863e9bdf 0xa7c10f86b09c27 0x289e51e8a269c2b)))) (q (q (q (w 0x38561848e15060d 0x299c02d813f0399 0x6443424e17982e 0x74270cc7110e3a) (w 0x26cc4964e1b827e 0x23ce0f988f29c3b 0x209409f81cd0609 0x386a513ca3d144e)) (q (w 0x4fc3594e1b8282 0x8940064e1f8282 0x388e11581cc9c43 0xcd4135830d1669) (w 0x19c40c186949c4b 0x19540cc86049c4f 0x389419c41999bce 0x37066e087ae9c4b))) (q (q (w 0x38a638081910d05 0x38ae1438285029d 0xb4a716c1790d19 0x24343be49319262) (w 0x1df429d87d4921b 0x11dc1e684a89c5f 0x38c66498c4c879b 0x9a2719c2151751)) (q (w 0xa8c16681cf004e 0x318e0138c629c6b 0x1a72633cc670b95 0x9940214b219642) (w 0x38e609681769c6f 0x1a0a6cdc3551b35 0x26722daccaf0b6a 0x24c42b64e3b8536))))))))) (q (q (q (q (q (q (q (q (w 0x38f64cc83e69263 0x35b271fc4110889 0x35e26b6c6150afa 0xa41024d799946) (w 0x18fc2fa87169c83 0x16522fac6670d1a 0x1fc46554e438966 0x184c52d4cab82ea)) (q (w 0x296e60e878a8c27 0x348a722c9810ef1 0x345c33c4d23845a 0x392603181669c8f) (w 0x2e72725c18702f1 0x2df40214b9d825e 0x1c40bc4e4d84d6 0xcdc5438e4c9c9f))) (q (q (w 0x39365d28594950f 0x38d402c88651689 0x8fc125887f18c6 0x2b8c5be82d11756) (w 0x133427a486583f6 0x7fc1bb8a351ca3 0x2bae0d38aea9ca7 0x1a72606c27b1819)) (q (w 0x145c2664e558322 0x40a72bc3e309ea 0x1dea72cc0030016 0x2c741a24e5b8a86) (w 0x14dc3ec4e5d8e86 0x3974730c6ef1cbf 0x39963f381269cc7 0x5ea733c5350ef5)))) (q (q (q (w 0x63c7314e698276 0x395672a817d0d3a 0x26ae25e89ab1515 0x1bba731c0a302dd) (w 0x39b61418e6b8a6e 0x2d40b18cd91cd5 0x39c6094817a9cdf 0x12fc1c98e6d1cdd)) (q (w 0x100c733446f88de 0x11bc3ec8e550f5a 0x278c4d585d70fb2 0x1eb40be87650f7a) (w 0x1664020446f9caa 0x18a40c3869c9357 0x11be590864f08de 0x396a590c13b0f3d))) (q (q (w 0x39aa1fdc4bf07f6 0xcc433c8181163a 0x5f41a2869d0fb2 0x1bbc24a83fa963b) (w 0x225c435827f082e 0xd041238b1d179a 0x5f43b287bd068a 0xfee2378e550f5a)) (q (w 0xfec3a1818d0d39 0x60c723446f8c52 0x1d941fd87430d3a 0x39543d687bd08de) (w 0x18a60058be688df 0x11bc32781890d39 0x130a237c3fb0e86 0x102327c1b5082e))))) (q (q (q (q (w 0xed41e946ef8b36 0x23cc1ee826687a7 0x96c72b486b83e6 0x7e44044b1d84ba) (w 0x391e04481ce97cf 0x32c1854e55808a 0xa8c6344e578546 0x318c0814c698b5a)) (q (w 0x2a5654a83e89cb7 0xb4c0fc82a30395 0x16845244e6785ae 0x39ae0fd84f49493) (w 0x348a00ec01d0e6d 0x127c2d68b571ac2 0x269e0ff89a69cdb 0x5d2737c4151741))) (q (q (w 0xedc1d44e7382fa 0x1b1e2d086c69ceb 0x2b9e006800715cd 0x1c4473bc8130ded) (w 0x39ee14889da9cf3 0x1c9a73ec91f0e4d 0x28cc34d4e7f8522 0x106618c84189d03)) (q (w 0x1cda741c2df1205 0x10a742c0f70312 0x32ac38d4e8798a2 0x33043224cab9932) (w 0x11da744c7370e02 0x14e43d44e8b8732 0x146c1da81069d1b 0x27460c489d09d1f)))) (q (q (q (w 0x32ea712c22d1c49 0x2d6e0fd86fb16b6 0x3a4639881e9169e 0x2d6a749c90d0aa1) (w 0x32ec37d4b5b83d2 0x3274ac1e903f6 0x31ac483856903e6 0x29ec52c8e6d00b2)) (q (w 0x31ae116849f0996 0xa040958e1f1885 0x38b270fc22d0ee6 0x16b44bc8e1f1c1a) (w 0x3836116826300e2 0x3834333812f02f5 0x3836038876f0d1a 0x131470680ed15b1))) (q (q (w 0x8b443f81fb1a0a 0x2b663b7876d082a 0x13146658e7115e1 0x1dec40480711a0a) (w 0x1bec07e85ad045a 0x304c7484af18eda 0x8b43b9874b166a 0x15e436e81f30eee)) (q (w 0xc747484c13969e 0x2d3c0f98907193a 0x15e436e8c1304be 0x304c4c98e909827) (w 0x32e431f8ad915e2 0x1dcc2d68c6b0ef6 0x1df4346876d0ede 0x15e436e8b4f0eee)))))) (q (q (q (q (q (w 0x34141344ad9893e 0x155c0f48219098a 0x105414882cb05e2 0x1db407e876f0276) (w 0x2e52578c49f0d1a 0x29625cacbeb1a0a 0x6dc005834504b6 0xb8c147863f0a12)) (q (w 0x2d6c74a82cb0e62 0x1db407e877d0b5a 0x7a4265849f0d1a 0x2bc43bd84cb172a) (w 0x1b745a787770df6 0x127c56c87170af2 0x10542628e9295b3 0x1dbc3b684cb0ef6))) (q (q (w 0x2b640fd8b95093e 0x15e43bb8b4f0dba 0xa4437d46dd893e 0x13142ab828f18de) (w 0x2b663b6877b082a 0xbc16b8af10df5 0x1dbc56c84f5168a 0x2b6624f877b0e2e)) (q (w 0x7ec37d80fd11a1 0x1a3438b8ad903d2 0x234624f876d0ef6 0x2b6624f87e50ef1) (w 0x15e402148d191a2 0x234624f88d115e3 0x2d6e3bb84cb169d 0x349a0a8c22302a1)))) (q (q (q (w 0x285c30b4b95850e 0x4ec3b68c9d172a 0x127c3b7868d0e2e 0xc9c7098894972b) (w 0x1db42be8e430682 0x234436e849f0d1a 0x17d40d8887a912b 0x1db40858895172a)) (q (w 0x91c64e45f5893e 0x264c2be83451c0a 0x127c6858467036e 0x21ec2fa863e90f7) (w 0x17d646886dd093e 0x86429288671685 0x224a292c2ef0b4e 0xc4c29245a78b5a))) (q (q (w 0x1c5c09d85710efe 0x1cc4468876f0d1a 0x149656c849f0bea 0x149468589ed0c7d) (w 0x1c5c09d86dd0eda 0x17d4398876f0d1a 0x3c431f4525893e 0x17d622584671342)) (q (w 0x17d43bd83710eed 0x1dbc56c859908c6 0x1b7424f868d0eda 0x127c265877690f7) (w 0x224e24f87790fca 0x17f62d6845d0bf9 0x89c6b684fb0fc9 0x16542bd87730b5a))))) (q (q (q (q (w 0x29622fec49f0bfa 0x16b42fe8afd11ea 0x224c292849f0ef2 0x127c3bb86dd10f6) (w 0x1dce24f87768bfb 0x2bc22fac5f50b29 0x16b428e887b845a 0x224e24f85250ee6)) (q (w 0x1dcc2d6887b0771 0x4d243dc49f0a4a 0x290429783a911ea 0x1dcc2d6889310f6) (w 0x1a32292c49f0a4a 0x1dec3b786dd0bea 0x284c24f876d0bfa 0x1dbc3b6877b082a))) (q (q (w 0x14942fe84c5093e 0x17d62d68b408a4b 0x16b415e82b50ad5 0x16b41118d488bfb) (w 0x30cc6c9833e8dbb 0xc7443dcc2d0b5a 0x14d4296489383ca 0x23466378042912b)) (q (w 0xa6c1e585431122 0x3b473983409427 0x2f7c0214ad985a6 0x17643c78b418a86) (w 0xb4456c830d057a 0x2cb4721878e95b3 0xad415c87190682 0x2b643a68669052e)))) (q (q (q (w 0x284c3c68791090e 0x12843a68669025e 0xa7c61c47198796 0x167c533474d8256) (w 0x299e6a087329427 0xe402b8aa10d6d 0x2a8603180b50162 0x1e0256ccd2d0f05)) (q (w 0x1bbc29288370e32 0x6140bf87830c82 0x1a3c334804702fa 0x2d9c35b46ef94fe) (w 0x5f43778d7d131a 0x47a38cca670ddf 0x2565dd8165012a 0xc8c35b8039024d))) (q (q (w 0x28b40be874f012a 0x25638c86690dde 0x20de25687bf082d 0x9b42d680950121) (w 0x624320883101b6 0x3e438c866902fa 0x1bbc51687330d1e 0x25624a87be8123)) (q (w 0x2a2c2578ce91031 0x1d3c0b281670646 0x2eec08f47bf8f0a 0x206654581630076) (w 0x28632780a1024d 0x28b42d687bf1032 0x3e43a78785106e 0x190441880db012a))))))) (q (q (q (q (q (q (w 0x1bbc399868f0312 0x1efe0be87190cd2 0x2543c2874f0141 0x2d8c08f40a181b6) (w 0x28454581630076 0x36c41b8a2d04da 0x19a40c486411062 0x1d3c3c2817d0e32)) (q (w 0x1ccc34780f90f7e 0x12bc14440a18dde 0x2443df80a102ce 0x20c406d826d106e) (w 0x28b40be87850e9e 0x3e424f87190cd2 0x1ccc34781890c82 0xec09340918dde))) (q (q (w 0x1d3c41b81671516 0x624320817d0f0a 0x3e438c866900c6 0xee37787330d1e) (w 0x13cc050c5330f0d 0xc240b084c31266 0x85410980ad00ae 0x2de435b8aa1041a)) (q (w 0x89401d80e301c2 0x1e143a7809100c6 0x19a4516878b02fa 0x190424f85ad0e32) (w 0x1ccc34780f90312 0x15043c3403b8dde 0x130c233892709e6 0x1b7c05a80290056)))) (q (q (q (w 0xd4015c0ad0106 0x62432080e316f2 0x19a437787330d1e 0x5f43c2874f0e32) (w 0x174c09240578076 0x5f4056802700ae 0x38c5bc803b006a 0x1ccc34781890c82)) (q (w 0x1d3c38c86690dde 0x57c32740578f0a 0x38c5bc805700d2 0x1c6433487850e9e) (w 0x1ccc34781890c82 0x20dc09340578dde 0xec01a80570123 0x1a3c07c81890c82))) (q (q (w 0x1ccc0be87850e9e 0xee38c86690dde 0x3e40be84b1024d 0x1a3c0c48641006a) (w 0x19a401d83af0e66 0x15e3778a2d0e32 0x1a405680270239 0x1e143a780570c9e)) (q (w 0x624320803502fa 0xec1d787330d1e 0x1bbc51687190cd2 0x47c01380ac80af) (w 0x15c2e984af02b2 0x190401a80f902fa 0xebc399868f0312 0x28b438c86690076))))) (q (q (q (q (w 0x2de401540578dde 0x15c071815302ae 0x1a3c0c48641006a 0x1e143a7803b075e) (w 0x1bbc3998a2d02fa 0x1ccc56c87190cd2 0x3d4692402b8dde 0x6040c386690c82)) (q (w 0xee01586190d1e 0xec399818d0d1d 0x472015c02b0c32 0x5da01bc0370202) (w 0x9ec59a403b80e2 0x1ada02bc21f063e 0x2b2a07ac31d063e 0x2ff207cc04719f6))) (q (q (w 0x10a4265822d0dba 0x54e023859f0b5e 0x54c0abc5370dbd 0x566586804282a7) (w 0x10a2109c53719f6 0x87c508824b10ce 0x1adc0ab8e15192e 0x1d3c07c81530426)) (q (w 0x3e6023859f0f0a 0xea20a9c1b70001 0x89c09a805d0b4e 0x54c6b786b70b86) (w 0x2f4c14789010c82 0x353209ac4cb0b3e 0x84e2cf829f0ad2 0x21a43c18001196d)))) (q (q (q (w 0x167c0158791026a 0x4d6265836d0426 0x1a3c09a87590e65 0x3e43c786fd0056) (w 0x4d636f80470852 0x35bc1a28e2b13c9 0xb8c320815312f2 0x1e1437e81351086)) (q (w 0xdb410980f90f1e 0x3e602384290996 0x4d6127824b1831 0x54e0f98ce51599) (w 0x8b443381350d6e 0x132c1b6821301f2 0x98a07cc0470852 0x282112c2651c82))) (q (q (w 0x119470540a181f2 0x9b6050878c81f3 0xac144c44b1311 0x1b741238b8c8b4f) (w 0x16644ac8a530d6e 0x1e0c2d389a90b2a 0x1e1c2d788690f02 0x1e4429a85330eda)) (q (w 0x55c214822d0b42 0x9b4421854d008e 0x5dc038880884db 0x174e0fe80448b4f) (w 0x1d3c36ec5a11c49 0x1ccc13684290056 0x133a136c04702ae 0x8b407a8bfd1916)))))) (q (q (q (q (q (w 0x3d63a785a100ae 0x2242e58c3d0d45 0x174c1d78831186a 0x16bc347895b0eda) (w 0x2ab40948ad10056 0x2ff459a82830c32 0x1d3c2d08057045a 0x1d3c02b8bfd099e)) (q (w 0x28407a822d0b42 0x9b402381570852 0x16ac2838476808f 0xc14116834c8143) (w 0x11e023878a81eb 0x2cba0abc1790d21 0x177a136c3250646 0x1772214c44d08a2))) (q (q (w 0x141e1f283e7070e 0x1a6a2e5c4cb14b1 0x118c59f417782ee 0x177e0c188fa88c7) (w 0x7bc30cc7bb1899 0xbd617a82d28dbf 0x24ac2678c531039 0x1b7c127824105ea)) (q (w 0x33fc54c424f83f6 0x186410f8303051e 0x1d8c5048a130b42 0x93c0fd81f903de) (w 0x348c29c87d085eb 0x34417f85e30282 0x133c0fc82f50f92 0x93e1278c1703f6)))) (q (q (q (w 0xbd609f81410bc5 0x3134169821f049d 0x93e16b81ef0f76 0x2ea4134807f0519) (w 0xc74547874085ff 0x241c5088ae704d6 0x1a6c18687bb0ec6 0x178c17a80550cee)) (q (w 0xc2c16881ef03f2 0xcda30cc24f1cae 0x189c3a0869b031a 0x38d403f826b1646) (w 0xa5c166826904c6 0x1eec3b1830d0c32 0x38d230cc24f1cae 0xc24166826900aa))) (q (q (w 0x93c3b18619060a 0x1b7e43f881c8c33 0x189c34d818d1301 0x1b7c044807f0ef2) (w 0x318c07689870bc6 0x2072377c741049e 0x1c6616886fd83f6 0x168402086ef05ee)) (q (w 0x251230cc6190b5a 0x29140fd89c5069a 0x2fb23b6c22b045a 0x93c3b1822b04c2) (w 0x2066688881c8f7f 0x1eec13382d1184e 0x93c3b684cd043e 0x1bf430c87bf045a))))) (q (q (q (q (w 0x178a30cc619045a 0x167c625876d1cae 0xddc56d46fd849e 0x20740fd84f505a2) (w 0x1bf43b184cd0eee 0x318c2f146fd849e 0x93c11685a11cae 0x26843ce46fd8dfa)) (q (w 0x1d040c681788edb 0x1fc59186270d36 0x1d8c134826300e2 0x3b4115800b0f76) (w 0xb4414b86fd049e 0x189c6f389808f7f 0x1fc181826d0ef2 0x1eec02a825f0112))) (q (q (w 0x1a6c37e822b01da 0x1efc0f7824f059a 0x226437e48378e82 0x2a3c33b4837906e) (w 0x9ac123852d188a 0x1bf4115830d106e 0x1d043df81ef0d36 0xc142d086ee906f)) (q (w 0xb3437e822b106e 0x1de2377c7bf049e 0x189c0b980771ba2 0xd04141812902fa) (w 0xab418e833f0606 0x1bbc6168bdf0a5a 0x1efc16681fb03de 0x1bf4001822b0d36)))) (q (q (q (w 0x5ce12780ed0c32 0x21c127c5071a25 0x100c25f849f0806 0x60c39f42ad893e) (w 0x242c34846ef8cea 0x1c4237eca75088e 0x19d23dfc72b05c2 0x127c25f4837825e)) (q (w 0x11942ee88438806 0x282c3ec48999a26 0x1d0433b879d0fb6 0x28c402185370fba) (w 0x2b0444c888108ce 0x344c20b83c30806 0x22bc156849f1a3a 0xc744c94881855a))) (q (q (w 0xfec40746138c26 0x293c3ce8a3114ea 0x14dc45783d50d36 0x10c3f583df06d6) (w 0x105c1e18041008e 0x17e4689844b08ce 0xab444c8ac11102 0x1c9a156c403093e)) (q (w 0xd121fdc79d0276 0x25da1f7c34107de 0xe44280488188b2 0x18842c981dd1133) (w 0x249e1e7844691f7 0xda401e838b015d 0xe9c1178522815f 0x256e07e84488717)))))))) (q (q (q (q (q (q (q (w 0x5b21d8c0cb0761 0x69c5c549778866 0x99410688089303 0x4046994a09845a) (w 0x2b342678b569417 0x8b4140808700fe 0xb7c1624a139412 0x291e0688a46858b)) (q (w 0x47409083931229 0xf4e02c83d28727 0x398a48ac49b0f39 0x127c0004a678152) (w 0x6ce0d980b494eb 0x320a53fcd0b0205 0x1c40768a8f82f2 0x381410a833f02fa))) (q (q (w 0x2646684a998b32 0x2cac08189930086 0x1541038c5f087e 0x31244f2808d02fa) (w 0x1ac45378c2d063e 0xa5c15185951532 0x81e454802700e2 0x30b46248c7313c9)) (q (w 0xa5c15186b114de 0x81e10388a9004e 0xfcc0be8a8f067d 0x81c03880ed07de) (w 0x5e42684207854a 0xa947198c7a951f 0x26d254cc2cd052e 0x31ec28083610722)))) (q (q (q (w 0x21944dac297054a 0x3c14b82a50d62 0x21960448a991152 0x6243ab8d0b0c65) (w 0x2a3c35784d11aca 0xa8c0e780ed040e 0x73c1ae8c5f00e2 0x202436d42078546)) (q (w 0x134e2698dc70a82 0x134a319c0010205 0xa8c0e782cd111a 0x26435e4207840e) (w 0x16bc17e826889a7 0x133440c8d688db7 0xa944048d5d18c6 0x81c5ee82cd052e))) (q (q (w 0x22ec74748199152 0x20645784a8f8b5a 0x127c5784a99893e 0x2b6662483449543) (w 0x3dc3228e850d25 0x5f40d08ad91657 0x2cd640c87ea95b3 0x397a5a1c1750d1d)) (q (w 0x2d725a1cb431342 0x30145a181291886 0x356a5a1c2a50b5a 0x2d0c5aeccc50a6e) (w 0x22a456c80ed062e 0x308c11381010086 0x13d427984fb099a 0xa9440c8a99166a))))) (q (q (q (q (w 0x81c01782cd052e 0x2a661f58a829033 0x14f451a8e510f8d 0x81c01788190a82) (w 0x10a3e3c2a5059a 0x2f7416687c70db6 0x1872103c819040e 0x34ea3e3c69319a6)) (q (w 0x206654589e3035e 0x1ec24f1ca4d0205 0x12e44564ad9935a 0x1db43c548ad87ce) (w 0x2cd66ad87aa8edb 0x81c11582cd04d1 0x10c432c20710ca 0x289419b4b438af2))) (q (q (w 0x27243494b8b8e82 0x2c4c0a08e489393 0x1e925c6c17d033a 0xf041f14b959baa) (w 0x2fb64328cde9777 0x21945f685250c65 0x81c0018b430796 0x23d457e42078546)) (q (w 0x10a432c5ad0462 0x21944574afd9b2e 0xa9416b89bf09ce 0xa9463d8207052e) (w 0x21fc4da4b43852e 0x2d0c115808904e6 0x319c0fd89be9687 0x2fb44548e3097db)))) (q (q (q (w 0x2fb61038297054a 0x33fa609c20705ad 0x304c4548c3998e2 0x1dda61ec207054a) (w 0x80c63d84e710ca 0x2d0c0018297054a 0xb5c5f68c3d03b6 0x30e416b4865840e)) (q (w 0x134a5a1c207054a 0x219416b804303fe 0xa8c15282070fde 0x36aa269cc2d03b6) (w 0x134c02180010132 0x290a269cc2d054a 0x187434982d700ea 0x1e946538c49041a))) (q (q (w 0xcfc26982970132 0x1ed25f6c34102fa 0x186426c8c250a66 0x2fb4021887b04fe) (w 0x2644374619867e 0x1ed42638c9090df 0x308c4ce8c2517fa 0x16b435886d1112e)) (q (w 0x9fc6e544c7851e 0x131e14b82a5098e 0xc84263886f0085 0xa9430c830d05e6) (w 0x8b462942f389a6 0x134c61e82f2898f 0x224c0f788aa85e7 0x2d8c61d81d889a7)))))) (q (q (q (q (q (w 0x229c18e821b0462 0x2bd426985ad1156 0x393c057421b8b0e 0x6f41ac835f00de) (w 0xc84641846d1cb2 0x16642c98a210af6 0x8440fb820d18f6 0xfbc0be821b03ba)) (q (w 0x416980ed13ae 0x2bd42d6885b09a6 0x1be17982d10b0e 0x2d8c35e8099111d) (w 0xb4c2d6885b10be 0x1e9a057c2f313ae 0x7dc02180990a82 0x134c057831d1156))) (q (q (w 0xbcc16885ad10b6 0xc846bb8670815f 0x13644b58897061a 0x77c2d6885b03ca) (w 0x86e3e084df0f8a 0x1b9c10d8d83067d 0x16b405787a50132 0x34ba037c06f05e6)) (q (w 0x393c49140af84fe 0x1a7c36087a08437 0xbce0ba869e8463 0x2afc5cc813d1801) (w 0x1944118878e87df 0x1cac1f7817d0352 0x153c149423180de 0x2e842d480c1084e)))) (q (q (q (w 0xb0c585831508fe 0x1f8c3d082310cf6 0x66a060c06f0e56 0x8c60be83450506) (w 0x3094149c5331969 0x2afc09e8c230a5a 0x10c0be8b990462 0x286c66d8b7e862b)) (q (w 0xfbe2d6827f03de 0x136c3dd882d0525 0xa4e1f78c231156 0x19a45e1828f1a61) (w 0x109e6438ca90d1e 0x1f84269c29b05a5 0x11d46c8841501da 0x109c350867d0f22))) (q (q (w 0x109e0608bcd1952 0x109c0608a0f094d 0x1bc02183150526 0x5d407887908183) (w 0x2f3432986a10276 0xa4c060847f116e 0x3060378043062a 0x1cb423f8315094d)) (q (w 0x30468d806f0182 0x1bc68d40c180de 0xc54396847f094e 0x9ec5ed429380de) (w 0x133c40f8024884f 0x2d3c40e83db0a46 0x1c42d681fb04c2 0x88c40f886c8a9f))))) (q (q (q (q (w 0x1c413d854f04c6 0xc540608293084e 0x14cc3ce42938086 0x1a440388ca2862b) (w 0x2c5419f8231120e 0x8c2213c27b0e36 0x109a118c17d027a 0x464255442780de)) (q (w 0x94c14984268233 0x2cd41f68ba2884f 0x19f471c86a087db 0x24bc5ef454f8e5a) (w 0x98c038854f116e 0xc3412089070462 0x9ec037833f162a 0x1c471c4231884e))) (q (q (w 0x241c336817d0d26 0x9ec19f8b15068a 0x8c603782310e3a 0x3092213c8e70ee1) (w 0x3934491829b099a 0x36622a7c1fb18de 0x1a4c0be80ed00de 0x1b9e4ae866c8c33)) (q (w 0xd043d5884d1759 0x1eaa3e2c7a5068a 0x2b8c5d947e18a66 0x207230cc7c50c32) (w 0xcfc267825b17fa 0xb4c57182b50536 0xad611885ad05ae 0xa4c18ac3150f31)))) (q (q (q (w 0x1c6a3e2c61904a6 0x2106393872d1082 0x14cc3ce87f10d35 0x3b430c806f1082) (w 0x216e0be82b50506 0x1c8c34b87f10f31 0xad4076806f10b6 0x3264348485b82fa)) (q (w 0x346c4b8865e90bf 0xa4c0be885f0e5a 0xc9c30c825300de 0xad4076885b067e) (w 0xcfc15e8877170e 0x224250485b90b6 0x203408b81d90a9e 0x22345fb82b503ba))) (q (q (w 0x4622a7c85b03f6 0x2e0c281860918b6 0x2c7408c486f8c32 0x13e4225846d117a) (w 0x13d428b886f0b2a 0x2f7401784a510fa 0x1bc0818e591cb6 0xae45fb81dd0c32)) (q (w 0xad42a78c6f0536 0x22345be828302fa 0x1f1208cc85b03f6 0x21dc15e884d170e) (w 0x79408c83450682 0xad645488aa8233 0x3022a7c1190462 0x94c5cc823d056a))))))) (q (q (q (q (q (w 0x30608c86190462 0x1bc14983ef0479 0x46430c823104a6 0x4c0d481028527) (w 0x2bc1968d5d05ae 0x153c619827f03de 0x8c408c80c10526 0x254434940c180de)) (q (w 0x1c7432287830cda 0x1e0c6d486928233 0x14dc02142318c8a 0x2640608cc68527) (w 0x1d2a15ac0c10086 0x15dc40043ef9bb6 0x251406a85088a9f 0x1f160448ada8c33))) (q (q (w 0x2d140018aff1695 0x6e4553480183f6 0x21be2eb859890b7 0xb4c61681ef184d) (w 0xa2c67f487b85ae 0x10416b82d315c6 0x1de40fd87e490fb 0x1dbc3f8868c8fcb)) (q (w 0x21dc1a0817d111f 0x1d2c07688a91646 0x229e02082d1019a 0xd140be888f0e2d) (w 0x3b438b87e5114e 0x24a414547e590fa 0x2f7c15e86208517 0x24a419f828b127e)))) (q (q (q (w 0x2c24403428b8082 0xe1458383511356 0x18842c080411152 0x7ec5ef825b04be) (w 0x31ca310c041005a 0x391a447c8ad005e 0x23ec446888f004e 0x3341a08e4d0572)) (q (w 0x1884168893f1756 0x2ffa310c2830082 0xb445ef825f0afa 0x9fc13d86211c76) (w 0x161c43e87e50516 0x26aa145c0411152 0xe8c1f484e918e6 0x10445481d706d2))) (q (q (w 0xd441f44621805a 0xed41f347e5869e 0x31446c3487d87d2 0x13a44d5846d0362) (w 0xda431080ff10fa 0x22a42bd85590dda 0x5f43f280ed0082 0x24c22acc5af0b3a)) (q (w 0x15642ca859309ce 0x156616680430082 0x16542c984e91159 0x236c39346218082) (w 0x214c3ce8677111f 0x21f420781b10a6e 0x26ac27c84e907ce 0x156431085710d86))))) (q (q (w 0x30ac12382850682 0x10445489f3041a 0xa16166802d0086 0x19dc393884f0fb9) (w 0x1b0e2ca85710a6e 0x10419f83290086 0x18842ac8582909f 0x30ac42781b908ba)) (q (w 0xd14454802d03ee 0x19b22acc041050a 0x1a4c38e86451b4a 0xcfc19480990ab2) (w 0x22a4615884f022e 0x104142834501da 0x7de021802d03ee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123160269013145),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,12885778496),(14,8265145753304180457519),(18,1990686),(21,704545),(27,6752269527285920596103),(29,78617229123610),(30,7822338328240803946633),(32,136354341593271),(33,1425454),(34,932341341542989959),(35,1491030),(37,614088989948030818806362538136),(43,9224245841297908555949),(55,1008928925031030967),(72,310374907692735040149914049501017865855112),(74,68009641239055374371422353),(76,106115153797167),(80,4612167954171158822938),(82,1916975),(87,873804442864312489),(94,6715119293819445829658),(95,99517682008208),(96,1008928925030998191),(106,14161469587),(117,65289816489413132611166344),(122,75566350250608711869808815),(123,105563317608481),(124,1013431975439179921),(125,16309141534),(130,12215058583),(131,9224435015574619799756),(137,83569393803297),(140,8264979100324678336544),(141,6715173337014974275610),(149,8670811983992216232071),(154,1067482316853862573),(158,869290946961080477),(162,12483526811),(163,8412728724089973891266),(166,15705047104),(167,68916999808162835327156380),(168,1058442131310518414),(169,1040455770481967273),(171,49480170913806),(172,1121523315976249390),(184,12953550881),(185,102816619552880),(187,61574798852110),(201,85772108693537),(202,105563586494497),(203,85772108308513),(204,85771571175457),(205,85771571437601),(206,123158188490785),(208,123155504037921),(217,62871263855890825760309384),(227,1116946039942357079),(228,168799994745461830155495944966730982686754),(229,873790146729820294),(230,873792345753075846),(231,873796743799586950),(232,124804368777350),(233,1121515062189244466),(234,873791246241448070),(235,873793445264703622),(236,873797843311214726),(243,107214464712872),(245,9224466536920633409704),(246,10847144907794660253702),(251,314457797310766860688494083610904651554958),(256,8523413684433464967302),(257,1035923583082487942),(258,1035927981128999046),(259,1121499123834839191),(265,1094498969231777973),(269,71030849010459218706423830),(270,2150183021712667094620374800023562),(274,8486322025807343861928),(276,1013423729169260689),(280,1089994265327304792),(281,837765199746654346),(282,1053937981860438154),(283,579425760714622238660811366566),(284,1053944579064422538),(286,98967590600794),(290,1067478468093370536),(294,4462605538907061055616509398958228),(295,4624946529753796664138709402263694),(296,74961924229792541808378024),(299,614065412020142039976609316895),(310,68915745429563624255717533),(312,517964540790104138),(313,932341341543014539),(314,123616834470152191827386402),(315,37783396492999085485949016),(322,302205139515149912768072463159799844102286),(324,977349845126438944),(325,8191223665721987162190),(329,1425521),(330,11289920815357093109778),(340,842269349196734606),(341,837769598330101906),(342,68917073685218818488737937),(343,1089973376486105234),(345,20771621605574722358532351492748804162),(346,123160269168823),(354,292764215704600601),(355,477896845173195353846318374943),(359,614088990169261131205445017760),(377,1116958680433246230),(378,842259452384034928),(381,14564352155),(383,58034896476640604400697483),(394,1884250),(395,737327),(396,1116992773347090489),(419,1040445325188653191),(422,15705358563),(427,14794739153262386675778),(433,1876174),(435,71032620078056829302931594),(438,16309379294),(439,4243215057748501389391),(440,8966176093294126809288),(444,113263121064070),(445,569515289851756770775348134022),(446,126457663250566),(450,8486502186836680622214),(453,9224430507025914781835),(457,564567458592812481988309205140),(462,70729244411561309987405850),(463,436896998114123801),(466,8191291231262276378759),(468,113263389532298),(469,128656552321162),(471,842259452384034902),(472,1126003273486229651),(473,1103507265045233832),(476,1126029114627170474),(482,9224439519174247030954),(486,3579082731498452025370),(489,14027415695),(490,14564114486),(496,8191291231262544814215),(502,8265069170114511446097),(503,122059750924366),(505,136905439453353),(506,1126034609567867034),(507,15571148995),(509,102262097829915),(512,8412670175645416308881),(517,123159329751184),(518,869293696008462448),(521,563003285842837578),(523,8412728726838417309849),(524,1116998272919207993),(525,69823805015482679726301350),(526,977328953398583327),(528,16242082003),(529,14228807826),(530,16242073746),(531,128657894522976),(532,123314123386405015691821122),(535,14832787602),(545,116004383023174),(559,123153624801369),(561,136904701649097),(567,133055806062625),(577,752167662586880050),(580,876634),(581,6715051742027816812576),(583,55011880586473879881637902),(587,15034196169),(588,15034196124),(589,508960090112655377),(594,8633913992245169733770),(611,1062978719843836079),(612,100616656593031),(614,16242262243),(615,16242229475),(616,80273610948638),(617,133602945179798),(618,8523328107792261324935),(630,8228090130622240235674),(635,128658297012282),(639,136355080093896),(640,128108541313192),(641,136355079848104),(643,68916963067817418620002446),(644,1126033512673460370),(646,4612122903329330626585),(647,83015275634714),(656,9224430497679730376874),(658,15101321294),(660,12483518599),(661,1044888445837303838),(662,98967590600816),(663,15906472108),(674,75264044999737504878420162),(675,954879133305340103),(677,4169401058205087760416),(679,616562149832799962598647005329),(685,1121529913449103539),(686,810742502202146832),(688,1121529913650340019),(689,15705358426),(692,1094498969231794357),(698,999913480378474635),(699,16711983320),(700,1687599),(705,134706416484532),(706,136355885252788),(708,16712106073),(712,15705161775),(717,1121520015226888345),(722,8523422696030631985320),(723,71031291772864227788972058),(728,14351864145614343323654),(729,544999333096251417),(730,12215058455),(731,14942159955973048975366),(732,4612230989720387510304),(733,950361788171845811),(736,824254950418817166),(737,1094503917571096749),(738,508960090381475872),(739,9224430489429634793606),(740,8265010636517455102096),(741,73450914551757489147560074),(743,60150922525369571753476231),(744,3186995),(745,1040445325121503367),(746,1089951383434608754),(747,9187505493132019597506),(748,563016481593065532),(749,9224493566767822184658),(750,1026942225639629000),(751,292766415130451997),(752,262473514573395310948597170186),(753,80273610948720),(754,133056612319346),(755,269902967976462551764787347462),(756,8006404891980710993951),(757,702641815480746012),(758,1116972981198831736),(759,1053922586415644778),(760,16309313710),(761,67103057766501668680491147),(762,1004405533187612826),(763,8670969628123868012742),(764,1013430876330533009),(765,7158178974346951868550),(766,1094497319091937461),(767,9187568541327712329888),(771,1026919682631098536),(772,136355079921832),(773,58336611337117062203711518),(777,5071166969580030378195209380135065),(778,1126034063570518228),(780,9224466535821591634098),(783,614085966046764493288317042720),(784,40546139657766324134575409272322130062),(788,873795096478441611),(793,8265145743406428995718),(807,564568668108990981562980049041),(811,96218610016391),(812,136905574064341),(817,6863008500583537827867),(823,6862837345655286136854),(831,126455515504777),(832,8264843959342521901081),(849,8707921671312779993227),(850,98414009008210),(851,819735405792378934),(853,837749804301860922),(855,864771402066083904),(856,1026919683100868776),(857,927821796849270862),(858,123708011577501),(859,98967590600790),(861,80273610948698),(862,1008886590141939808),(864,3357699267020460384281),(865,1121515066954580015),(867,1058470170803527819),(868,75566497644411818020651146),(869,62266394716852283456610330),(870,562985691509030944),(872,98967590600828),(874,136905439895721),(876,1040455772629557383),(877,8191196640275395297422),(878,71031550081329405268262944),(879,1053942929864081550),(880,98416492470406),(881,977390528264626263),(882,1044962121035997319),(883,67705601714948233131974678),(884,56826044448500371395133588),(885,869298094323646608),(886,1121523315976560841),(887,8633941003393546067999),(888,136904768463029),(889,15705358460),(894,819718360006320198),(908,128655142830255),(934,581900431904289392926215250055),(940,4464621008333423632416),(950,63229435510806),(953,15705317599),(954,15705358542),(955,1917134),(991,9150449853946866901047),(994,62569069307998209798430854),(995,8264789916147932987414),(1008,15033229408),(1010,122059683815566),(1011,1026942225639678146),(1012,67708037248197291483988110),(1013,1884334),(1014,1425511),(1015,75264561531073072463200424),(1016,409860003831472150),(1017,9150422796067836272662),(1018,8670969627573977735313),(1019,1094503917638443206),(1020,100615717068947),(1021,1035930175721955355),(1022,79171347423262),(1023,15436726319),(1024,69823804938909941658673325),(1025,137454793089219),(1026,9150625517433353994438),(1027,564567761303963822196887404686),(1028,1058448728514674830),(1029,100617059221639),(1030,100617059246215),(1031,391843406298734618),(1032,137454323122290),(1033,3357699267022003896351),(1034,29319808824925078294028319),(1035,1058439924568932382),(1036,616563056637872153013479776401),(1037,58337017233059922631131160),(1038,1917158),(1039,409860003831472142),(1040,3579078213603831308302),(1041,123154966519841),(1042,8965991420966902775942),(1043,8302034746099316695182),(1044,562985691509096480),(1045,648580475258642513),(1046,1044962122311065775),(1047,8486186877131357364311),(1048,80273610948694),(1049,707150362641645626),(1050,80273610948732),(1051,8633778846318163386395),(1052,130306155225248),(1053,1040432131049119914),(1054,619043466498354643794974433311),(1055,100065961238662),(1056,837748702038147104),(1057,1013430876330262673),(1058,1040432131183337622),(1059,1117015865104736310),(1060,1121529912374952103),(1061,9150593972441799458873),(1062,69823878667341090608521391),(1064,14315123807345938333762),(1066,13825351710),(1067,1687582),(1068,13825998912),(1069,123708011569297),(1070,137455262802098),(1071,702611023852732438),(1072,6678442016945168629896),(1073,1058448728581857446),(1074,9187482954240879911051),(1075,1094504467595583658),(1076,16779059407),(1077,75264155671189248107995305),(1078,1916958),(1079,9187523509180333392066),(1080,67103057766500568564629638),(1081,126457260597382),(1082,564568667813843078033297686688),(1083,103916131229862),(1084,1884355),(1085,8412584595156257595542),(1086,999912930488664206),(1087,1040432130981970062),(1088,544983388365709337),(1089,15436726302),(1090,15705161758),(1091,85766269542459),(1092,842269348726947979),(1093,113262583988288),(1094,15503745190),(1095,6862751809152565862429),(1096,15436726358),(1097,8228117154419162128559),(1098,98967590600783),(1099,1089970077414260850),(1100,128108541452456),(1101,932347939015483531),(1102,8670987641972487217325),(1103,1917031),(1104,1130538209128112274),(1105,126455918198952),(1106,8671005664617468125323),(1108,2040037),(1109,1026921332435419304),(1110,67103389807893894464143502),(1111,1917102),(1112,136354476007629),(1113,128657893621807),(1114,128657894260832),(1115,15033663581),(1116,1126029113016426669),(1117,15906513068),(1118,123159598211216),(1119,4612231017210057261081),(1120,8523395675534191083655),(1121,873798942822842502),(1122,8633913981797057028126),(1123,544999332425170969),(1124,517946946456313882),(1125,4612194984015327404091),(1126,563013732679901276),(1127,563009333223710749),(1128,127005875388462),(1129,1013431976446238880),(1130,136347294523422),(1131,54407565543407564495143048),(1132,50780788071051228687237254),(1133,563013731203112989),(1134,8191291231259122057351),(1135,1687638),(1136,544983387358937113),(1137,8633913992795529773222),(1138,6457126115804684189728),(1140,9150404794861318774800),(1141,8523413684425008275478),(1142,977344347165614102),(1143,7121280980950436905116),(1144,544999332425162777),(1145,1121523314097250473),(1146,1126029114626760843),(1147,1126029114626662539),(1148,544971292731113504),(1150,1058448728581857422),(1151,864757652734271518),(1152,252231819058208793),(1153,517946396499173398),(1154,1044962122311000233),(1155,103915594293390),(1156,96218677321870),(1157,100061598179351),(1158,1117025762320228430),(1159,8006706630953030377498),(1160,824241199207899162),(1161,1035937327380496551),(1162,436898647784030225),(1163,864790646137094288),(1164,1103501219409182857),(1165,571997214079711165617330774162),(1166,15705309280),(1167,4280162589091381600311),(1168,136903694622889),(1169,1058442130840731787),(1170,1126002723126591515),(1171,396364601266192399),(1172,127005875372207),(1173,1094477526070542490),(1174,8264983604474263158880),(1177,119310837670022),(1178,8191286722711960797323),(1179,133603213631638),(1180,1126033512673812693),(1181,292766414593564689),(1182,106114214764689),(1183,1089975026156232870),(1184,85214298890262),(1185,391830761847865369),(1187,100617461899411),(1188,4612095881731566354463),(1189,127005875372078),(1190,517964540790104090),(1191,579418810166048820720061988999),(1193,436896997308817433),(1194,106115489833113),(1195,914281307998478367),(1196,1126034609567867050),(1197,391858252256043039),(1198,265729972281516054),(1199,1094503917571113162),(1200,16309272763),(1201,15436562490),(1202,465519862336850895076083253388),(1203,1884207),(1204,999913480378343563),(1206,61057026490673648194666635),(1207,414381199000559647),(1209,1026919682631073959),(1210,9224489063168194805970),(1211,66498779342142890883367052),(1212,106115422724249),(1213,396364600662482975),(1214,562999985160208413),(1215,409845160357371926),(1216,65289410557456870878118033),(1217,999913480378728583),(1218,15705358422),(1219,846779546565165203),(1220,563003285842886688),(1221,3357699264821437128733),(1222,106114214789265),(1223,851282596369686674),(1224,8191286724910715617415),(1225,123708011675801),(1226,111611974123661),(1227,109413689245831),(1228,13356163207),(1229,1035928531555958952),(1231,74962366992199753001402566),(1232,517963990832963606),(1233,15705358366),(1234,1058442681200779406),(1235,1040455771018903687),(1236,136904701575337),(1238,83571206004825),(1239,9224493566767821938869),(1240,68917073730263064254103705),(1241,7084391982655930638369),(1242,9187514479438271504552),(1243,247715573772009497),(1244,1117027411990945952),(1245,8301904130162767560783),(1246,128108541313191),(1247,1121529363558727847),(1248,100617260572807),(1249,9224493566766748197045),(1250,116009685147786),(1251,106114483200145),(1252,15033147422),(1253,4612194978517701885969),(1254,119303521927200),(1255,126458871267424),(1256,292764215570325529),(1257,73450951463264434129584322),(1258,1013431976244936864),(1259,12282380423),(1260,1126033512673747122),(1261,391843957598208031),(1262,13825916982),(1263,544988885588344857),(1264,127005875159175),(1265,616563056342643179739413627014),(1266,869290396869722256),(1267,15436726396),(1268,869298643206905946),(1269,409875396927135769),(1270,391848903789723673),(1271,900811744359817350),(1272,391843406298734606),(1274,562999986703556637),(1275,4317056077788824887322),(1276,9224435015573008933003),(1277,1425487),(1278,414381199000559645),(1279,8633913954303025078294),(1280,544757697290793403921059741836),(1281,436899197540114461),(1282,544983389170819097),(1283,106115422748829),(1284,1058448728514699406),(1285,824242854582894678),(1286,1126029114627301578),(1287,123155503849561),(1288,7158129430352400441490),(1289,8929282580403937681553),(1290,1008908579233275962),(1291,391830211756498961),(1292,522480785270988887),(1293,1089973376687399081),(1294,123155772473377),(1295,409845160357371918),(1296,8486371572000851640494),(1297,698105774689484831),(1298,85769423691837),(1299,619043469044415206317259726982),(1300,127005875314838),(1301,9039909001651069100186),(1302,12886425686),(1303,74962366992199753001500882),(1304,1094504467595583690),(1305,4243161012903637934105),(1306,15772401851),(1307,37783396492999086157029405),(1308,127008761258150),(1309,75566792792319196128297106),(1310,9224218816400803995787),(1311,1058449279075721355),(1312,1058470170937868475),(1313,83015275634702),(1314,133603213631654),(1315,98416760938639),(1316,1058448728716075162),(1317,1094477525197996179),(1318,9187505488733100589209),(1319,85769423413275),(1320,68916963049800271264268430),(1321,75566792796825545340256426),(1322,842273746773524627),(1323,136903694917813),(1324,8670987650768647307402),(1325,4612203993963293827101),(1326,7969754636150751019153),(1327,4612231007314720849945),(1328,119310837670039),(1329,136905506881717),(1330,127005875183751),(1331,66498631664601462463430801),(1332,1121529911972421813),(1333,53199119357155448965939336),(1334,9224214307853508649130),(1335,106115422879917),(1336,8966153550553756868782),(1337,75566534713553545852207242),(1338,122609439457433),(1339,8191286724913869758603),(1340,73148240181321486027882666),(1341,1094503917571096746),(1342,824242854582894622),(1343,9187577550721627865222),(1344,1094503917571219669),(1345,436896997979717657),(1346,508942496047562769),(1347,69822624243666292723646496),(1348,837731105489805334),(1349,8412728729037172129949),(1350,564568668182813988854263464093),(1351,8670987650768848928940),(1352,1126002723327918234),(1353,819754099772031030),(1354,8634076139426088599690),(1355,508960090112647185),(1356,941305654273114137),(1357,1126033512673779925),(1358,12214689846),(1359,15704965174),(1360,15101321390),(1361,12214657078),(1362,56221765636780341953028118),(1363,106114617442449),(1364,8191286724913870004363),(1365,67703388065126992882958367),(1366,9224430486133851676826),(1367,14564352146),(1368,8486322025257252274310),(1369,619041052557898095505270194318),(1370,9224466514930870689962),(1371,1094501715594895529),(1372,851283145185796126),(1373,1126029113016328365),(1374,15436529718),(1375,106115020095645),(1376,68917073685218818287411345),(1377,8117409665079062012051),(1378,7121294492848293650486),(1379,8117414157133615882380),(1380,128106460790951),(1381,1121529913046163637),(1382,1040428282691272873),(1383,7083941572660381016096),(1384,1126003273486385299),(1385,544755278406032920444406988938),(1386,1103514961828012178),(1387,9187523502575880781906),(1388,123155503874137),(1389,873796744135131270),(1390,75566829861463123251609746),(1391,75566792792319196463841419),(1392,4612194960923368349713),(1393,127005875363990),(1394,91812912316438),(1395,68915929865478614002499726),(1396,1094497869652377696),(1397,7969700589106730524817),(1398,8264573726324194402336),(1399,15906611372),(1400,1687726),(1401,136904768397491),(1402,1876088),(1403,265742616665235481),(1404,481918149437308975),(1405,8744666513181148037259),(1406,123158255820974),(1407,127008760782983),(1408,68917073748277462763585693),(1409,4624946529753796700167508703051933),(1410,128657693171850),(1411,576949579732901759349121204358),(1414,1121523315976298665),(1415,355810211233259542),(1416,3209999211442194341917),(1417,123158188392481),(1419,37783396492999085485940824),(1420,1121530463943221474),(1421,68010268680585699823026331),(1423,12482723887),(1424,1089933785946120219),(1425,564559297937638673671957897362),(1426,8523269566496677159081),(1427,98967590600734),(1428,837768498281513018),(1429,123158188458017),(1430,4612231017210325721117),(1431,8412526042313250930856),(1432,56826413423925238221193362),(1433,292766414526480414),(1434,123155503775833),(1435,75565021909394468820607149),(1436,619026846056105053289840967710),(1437,522480784801194034),(1438,864790096045736000),(1439,136904701575369),(1440,1121530459916132431),(1441,9187505472239016763564),(1442,1040455772562309254),(1443,1094503917571063974),(1444,1094503917638443174),(1445,6862977020473640075402),(1446,9224214306203972616334),(1447,1884366),(1448,68915671624575129729958038),(1449,102262903136283),(1450,1008908581582118970),(1451,8670987641421523443850),(1452,9187577554024525258919),(1453,16309313742),(1454,123155503587375),(1455,1089950282781990928),(1456,9261369030620455633052),(1458,435806883542358030672054009992),(1459,106115422920864),(1460,564558995484809328130700501135),(1461,995390085313699978),(1462,9224430507025579335855),(1463,680086977596620831),(1464,1425515),(1465,56523923687580200839815198),(1466,62679277158430),(1467,999912929817378960),(1468,8412728724089973784721),(1469,96768768532615),(1472,1062978720112394410),(1473,136354475475033),(1474,74960116241692341310070841),(1475,136905574105255),(1476,134705611301043),(1477,864776897878687776),(1478,67707963330605608711839777),(1479,129207717454011),(1480,6862625694617493258272),(1481,1094503917571219657),(1482,125909115338785),(1483,563003285641371677),(1484,106114617516192),(1485,134704335896755),(1486,409857804741091353),(1487,117112015798416),(1488,436899197137412125),(1489,927825092632322126),(1490,134702456807590),(1491,1053965468308422745),(1492,96768768655499),(1493,1089973376687440038),(1495,8264789925496533286942),(1496,129208119345182),(1497,15436873824),(1498,128104850071694),(1499,127558382452825),(1500,70730536080009972552138919),(1501,7637875395503328444557),(1502,1089998115900416169),(1503,7121262966551994310710),(1504,900812294585450633),(1505,562982392370028573),(1506,534853270023877722919169892497),(1507,136354877866097),(1508,4612208489316584267835),(1509,123159866613912),(1510,106115020071065),(1511,106114214731921),(1512,15704719384),(1513,9224489063168194543794),(1514,37782289463144991374442527),(1515,96768768458791),(1516,137454725931214),(1518,12282093703),(1520,1126033512673271955),(1521,1103514962096447634),(1522,67103057766469776668508186),(1523,8670811988390866698375),(1524,138004951490731),(1525,1117019716348870822),(1527,869283245211238416),(1528,71335294344913888814252206),(1529,1103480874954039442),(1530,932341339932188702),(1531,100617462005907),(1532,1121529363692970134),(1533,869287097797943326),(1534,1126029114626900138),(1535,8412584591307564245134),(1536,1116991675178483832),(1537,8671005664617467854987),(1538,1089994261569142806),(1539,66528306159702),(1540,16644882552),(1541,85772310077578),(1542,1058452027049615526),(1543,70729835225346106966786186),(1544,62871780364736984255660168),(1545,1121499123834839206),(1546,6862693224418889687057),(1547,1094478076094898346),(1548,1058449279075877039),(1549,4612203982418153283610),(1550,4612203982418153299997),(1551,136355684065397),(1552,9150675030637351862389),(1553,124806650757288),(1554,9150625516330956480680),(1555,8412557571359201657000),(1556,1103488023725981840),(1557,8412526040113757872262),(1558,106115422871725),(1559,133049028092016),(1560,869298093920968871),(1561,106115489980585),(1562,9224286370945775779996),(1563,8670843516337842946223),(1565,15772180667),(1566,1121499123834839212),(1567,4612194984015260254237),(1568,4612194984015663161404),(1571,7084067686645966045206),(1573,133603213631623),(1574,8412557571358731862166),(1575,8412557571358731853959),(1576,6862837339606965542934),(1578,4464630029828476837910),(1579,7083837987118360289294),(1580,16711819465),(1582,9187451422445546053798),(1584,9224214307853374431371),(1585,824254950485975175),(1586,3579060199205053390874),(1587,8228090126223656927371),(1588,1004405533523132563),(1589,601709892008019879543866613935),(1590,1126029114626941098),(1591,127005875388591),(1592,8523422685585472848022),(1594,1116978476005138460),(1595,106115489980561),(1596,7969952794534623781000),(1597,136905439903924),(1598,385054),(1599,1425438),(1600,1040437628540108969),(1601,106115557187614),(1602,15435964446),(1603,544988887400505376),(1604,127001244287006),(1605,8671010152272834715817),(1606,123708011577497),(1607,810742502202212376),(1608,1053941280395296874),(1609,100617059377302),(1610,3357663241523788242961),(1611,9224218816400804126867),(1612,702593979610554390),(1613,74962366960670154341843112),(1615,15705358383),(1616,85765866643483),(1618,83566574952471),(1619,1008905284121591904),(1620,85768014356507),(1621,837755294745616406),(1622,102264782405655),(1623,100065758928919),(1624,1008919579114192929),(1625,810742502202245148),(1626,1035926881885814886),(1629,391843957598109727),(1630,8966176069101918019757),(1631,16644915320),(1632,292766964819157017),(1633,1022380894805778519),(1634,15033172015),(1635,15033811040),(1636,74054934573054055740252334),(1637,517967839324987442),(1638,554661217604986372478236524689),(1639,4243192539750297198647),(1641,211686776753012753),(1642,837769598330101899),(1643,1035911484024561697),(1644,869298093920878737),(1645,137455598461123),(1646,1099011913835569335),(1647,14899699886),(1648,56523075042764573104979992),(1649,792729753027199111),(1651,4685689757393031021134186086137887),(1653,123315045737123898500644930),(1654,1126029114626900011),(1655,100616455266439),(1656,837770148085809267),(1657,1040455772629491847),(1658,9224218816401206624403),(1659,9150625516330419536014),(1660,128649974784093),(1662,8523395675534191108231),(1663,1121529363558719655),(1664,1058442681200550027),(1665,932341891634380939),(1666,1040455772562309263),(1667,70729798237268071574225031),(1668,8966176092742692946054),(1669,136905574064281),(1670,9187573052624927580329),(1671,4464630033127280664598),(1672,1040455771018895529),(1673,1013428677307007121),(1674,564568668182813981154997411985),(1675,68917073752772812697968785),(1676,136354475147353),(1677,1117015865373171770),(1678,68917073752787108832157841),(1679,4612194960923368480800),(1680,66801121247810366739685512),(1683,123708011577489),(1684,616563056637867653262143127709),(1685,616563056637872157411526312093),(1687,873798944836411561),(1690,1121523857074389024),(1691,3357663238224448061471),(1692,10469466139),(1694,9224430480085597937803),(1695,15101321302),(1697,544971293066715168),(1698,73753441132048326315131060),(1699,133056612122738),(1701,136347495702621),(1703,3579078225698190778397),(1704,6973711533059362496566),(1705,6715177846115918069792),(1706,8670902071379067289734),(1707,136905507012789),(1708,74962366992199753001443526),(1709,83570400698457),(1711,837753100084912186),(1712,8228094636420488208523),(1713,126456723521600),(1714,7084207325725359611937),(1715,1008892084948238368),(1716,1026919682966642856),(1717,391843407506751519),(1718,619045284241105712912612556968),(1719,1040455771689918624),(1720,702645111263797276),(1721,15704752156),(1722,8523413688831578595462),(1724,837755294745616398),(1725,8264573738418553749530),(1727,619026846056118565188234576006),(1728,106115422855328),(1730,873798944970449034),(1732,579403090403642558215566393375),(1733,15034073184),(1734,292759816382890001),(1735,1099011915513651410),(1736,436899193714614294),(1738,9261323997921844707494),(1740,8264979067331275907094),(1741,137455330025667),(1742,83572548124705),(1743,74961924229789240857280646),(1744,126453636219014),(1745,9150454359204419666040),(1747,564568668182777957857818312857),(1750,61579161247777),(1751,619028659481759492425294889094),(1752,5792966772361025167496),(1753,98410250453018),(1754,56825306493165181198278796),(1755,581900129672843494267743715462),(1756,8634085138372831223839),(1757,1035933474257379361),(1758,62871558931738411075223692),(1759,66497856869826268782346380),(1760,1117015860943790113),(1761,128658297061440),(1762,4543794599349140874029354768793736),(1763,1053968766440915078),(1764,37783396492990288990052411),(1766,126457663143994),(1767,7969700589106730533009),(1769,58035080944080237218766879),(1771,70729798237272470224715911),(1772,7600743148397011410975),(1773,122059751022787),(1774,9150404799259365212192),(1775,69520134529876093897367686),(1776,4243142982560129671193),(1777,1126033510593151158),(1778,15705161807),(1780,7084112706696703639582),(1781,123158187950113),(1782,1053965470992777249),(1783,864776898683871263),(1784,702645109115854879),(1785,69823804902845401920643094),(1786,878307482668359705),(1787,3357573164031870754841),(1788,128656686448704),(1789,126456722743360),(1790,126457663193152),(1791,67706967116343191293632608),(1792,8486150854381987700785),(1793,616563056637872157411526582429),(1794,1121515067424448672),(1795,1022423230030520473),(1796,864741160529649691),(1799,8264573740617845440534),(1800,869298093920854161),(1802,619043470298793803329509327002),(1803,619043469044415206317796597894),(1804,1008911882129981473),(1805,1022419930287661190),(1806,67706930290402990635401249),(1808,68916999808162835058630795),(1809,7158178969948368552070),(1811,125904550895649),(1812,1008906376451637281),(1815,136355147006072),(1816,8412557571358933221526),(1819,96768432914478),(1821,8965941876972485673080),(1822,8191291231261269540999),(1823,116004383023126),(1825,1121530462735163553),(1826,7600562979120867360785),(1829,139625333820366862),(1830,1121515066753458342),(1831,78617229123606),(1833,73148535482360048163152007),(1834,512565815771121345115649622159),(1835,9224214310601817776275),(1836,10201784459),(1838,8929012349578793975824),(1840,16241770610),(1842,564567458777279922725404704904),(1843,7158178974346683531402),(1844,409860003764289550),(1845,1040455772025577647),(1847,4243188036150669828125),(1850,121509860958346),(1851,475423984568077760959764234271),(1852,475425196851222824047306080287),(1853,4243142982560129671199),(1854,56219330774680893146193975),(1855,837732760126152755),(1856,4243255590145147723801),(1857,4243043903368260165654),(1859,6862972500922100604950),(1860,67706930267882239759450143),(1861,111606604980250),(1862,128657893679200),(1863,9224435015574619824334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31ec0d8859d1165 0x266c0ed8211065a 0xa141a2833f03ee 0xb3402180990082) (w 0x18844f241f78b5e 0x17e2142c1dd1852 0x1eac0dc8403049e 0x77410182850a6e)) (q (w 0x26402088a903ee 0x39620fbc02d0086 0xb40468cc50b36 0xd02127c0430132) (w 0x331204ec33f013a 0x5e2142c0990372 0x1914349866d02fe 0x7642ee80ff097e))) (q (q (w 0xd1404f8ddb07be 0x16541c884e9050a 0x80c15e86f1064e 0x10c04c88a903ba) (w 0x204038802d01da 0x1040fb824f013a 0xd141238c2a865b 0x2741968285131a)) (q (w 0x22a401681f7049e 0x38ea04ec0430082 0xd041a2893f048e 0x7de1688587131a) (w 0xc3449f8af915d1 0x1b9c38e424f8e3a 0x5f40dc81ad17de 0x3b404c809303ee)))) (q (q (q (w 0x2643e341f78082 0x334c301428582fa 0x19bc0be88c512ba 0x334c350432d82fa) (w 0x3b419643918c5a 0xbc403432d8362 0x29fc22e800917ba 0xe421efc8a10b2a)) (q (w 0x2eac1b68285065a 0x7dc076833f017e 0x2fe0be8043013a 0x33402088a907bd) (w 0x26405f824f0b5e 0x10c04e82d1051e 0x24fc10a855a817f 0x2fc1a0834513ca))) (q (q (w 0x10404e82d103ee 0x8344f2409d8086 0x12e436140bf868a 0x10c05f88710362) (w 0x33fc5fc84e903fe 0xb5c45782d306da 0x21d205fc041013a 0x2fc0dc840313aa)) (q (w 0x33fc5fc84f909d2 0xb5c45488af06da 0x3314020809d05a6 0x59a04ec0430132) (w 0x2742bc40bf8252 0xd0204ec28b0086 0x244c1d241b990ee 0x2bfc04641f78406))))) (q (q (q (q (w 0x2afc0d686ea811b 0x149415a4203864e 0xfcc4da409d813a 0x93e19f8a2114e2) (w 0x28d46168b430e31 0x1bc02088a915fa 0x261c081406f813a 0x30ac18e833f04b6)) (q (w 0x81c16881ef03f2 0x22a42cd8c2d10f6 0x149404e8041040f 0x1bc2928cdf00de) (w 0x304c168406f813a 0xa1622984aa813b 0xa2e72b82410761 0x2e5a196cdd90d19))) (q (q (w 0x1804316860308aa 0x2721c8c61d0c22 0x137412243a583ea 0x1a1c0c08610848b) (w 0x37921efc1990cc2 0x168455643f38796 0x12e62d08b6c88bb 0x2522acc00f0c51)) (q (w 0x167c5134095835e 0x166e2cf8e168ab7 0xab2301c59f1c29 0x4d426342ad836a) (w 0x188624f8632826b 0x872314c1e715cd 0x22c67141c5838a 0x18ce407870c843b)))) (q (q (q (w 0x12f2337c8ff0d05 0xad402046c38362 0x1bc1e588568dcf 0xa6c6378b4e8dd7) (w 0x2bc1e583631936 0x150c02185ad19b6 0x2d3a378c04100de 0x9ec111826303f6)) (q (w 0x1f2a38cc06f0796 0x1f3c3398799183a 0x257439347c79122 0x224c57180ed0cee) (w 0x7ec44680af1156 0x6c40be86f10f8e 0x14fc1e583630dd6 0x1bc2a180430a6a))) (q (q (w 0xfca020c6e70082 0x150c02180410e32 0x2694021404180de 0x32057c07100fa) (w 0xd9e2d6836717b2 0x3602373c89500dd 0x60433546eb8082 0x1b9c5cc89fa8de3)) (q (w 0x1040378b670dd6 0x1c662a1806e8dd7 0x22523e3c3cb169d 0xb3c0fd81b9181a) (w 0x1c640218b990f8e 0x106375804100de 0x13d2167c5350fb9 0xaf45a046eb97d2)))))) (q (q (q (q (q (w 0xd0412386e70372 0x6e60378041068a 0x2e6438cc7190085 0x1f1c03741b98372) (w 0x6e44dd806e8f8f 0x1292403c06f0a6a 0x145663184f50a2a 0x274427c1fb13f5)) (q (w 0x214e0378041100e 0x29bc19f831d0dcd 0x104103824e8dcf 0x2582103c853100e) (w 0x26fc10885990966 0x81c19d831d0dce 0x6e4403809d10a6 0x14c43d441b98082))) (q (q (w 0x80c15a8bab06da 0x1c743498bc30cda 0x104168809d051e 0x10c04c87b10f56) (w 0xbc28a40998372 0x22342d78adb17ba 0x7ec6378ae3013a 0x1b043c942038082)) (q (w 0x30410187c6840f 0x1eaa101c7190372 0x86c34d424f8a6a 0xf2423d824f0b8a) (w 0x144c49189e3009a 0x298427a84cd0a16 0xd042058e4d02fa 0x21341418b231c76)))) (q (q (q (w 0x24a459285af04f6 0xb5c07680990182 0x2bd403783cb05a2 0xc0dc80410b0e) (w 0x1f1c101800b001e 0x10603787c7109e 0x2622026c1c115a5 0x11fc321406f88aa)) (q (w 0x12ac2548455135a 0x65c34086448133 0x2d5c47b8a088183 0x172c66a8bd28373) (w 0xd9c6128223026a 0x41a101c4cb0b5a 0x31b4132421b8a5e 0x143219dc8f7056b))) (q (q (w 0x5a40ca43c985ca 0x23d4598440b82fa 0x5ba259c5ad14b2 0x13e0a48145009e) (w 0x1caa126c24d02d1 0x4f2285c63905ca 0x37a4350450d8352 0x4ec38b45158d0a)) (q (w 0x172a2e2c68d0ede 0x88c11245cb8446 0xf1c1dd851a8d03 0xcec52c43c78b5a) (w 0x1540a4433b8b5a 0x129411082688d1b 0x1a365f0868c8dcf 0x3a4002800b011d))))) (q (q (q (q (w 0x40d040e9849a 0x1f1e6e087448e33 0x1bd2337c66f0d3d 0xb843ed47bf8f7e) (w 0x1612403c7090e82 0x4f438c4437886e 0x195238cc17d138e 0x1b343d8484d92fa)) (q (w 0x21c613e8d0090a7 0x1a1c34d82790c09 0x291228ac51510eb 0x6fc46b487b83de) (w 0x224623f877e837f 0x224e34d807d0ef1 0x76c1a68bb9046d 0x1cb2453c27f046f))) (q (q (w 0xc6e443865f0636 0x1dba443c04f02d1 0x14fc3e648919122 0x395413448b38efa) (w 0x6845e68a1c918b 0x2b6c11788c491af 0x2b8c63781fb01fe 0x146c122852291cf)) (q (w 0x1d04299873c91ef 0x251c40688c291f7 0x244e29987ce91ff 0x3f434b49238fba) (w 0x104023492f8e0a 0x2e645894931945a 0x15f458c493f82fa 0xbfa4a8c8f7128b)))) (q (q (q (w 0x8ec0e242ff845e 0x12617682eb0092 0x71631882e50d3d 0x8ee13e8281164d) (w 0x292406680c70239 0x23f40418b731366 0x5f411d8b990072 0x5a2175c69310da)) (q (w 0x2dcc09f80db1cca 0xe4059868b0d2a 0xe40ed8b650476 0x5a611d8b730016) (w 0x5a4176c0871109 0x5a611d868b186e 0x345c09f80db0121 0x1a2c34a8169065e))) (q (q (w 0x2dcc5cc803903b6 0x2460be82eb0476 0x1a4c5958321032d 0x21c566888282d3) (w 0xb9c12988fd102e 0xbac0f989a285d7 0x221655c83230476 0xbac44282ed04cd)) (q (w 0x6541918ab90476 0x20620b4c16910b6 0xb12175cd2b080e 0xa5c095868303d2) (w 0xc142688687051e 0x28fc141823b027e 0x205c61b845d0b42 0xb9c345825310da))))))) (q (q (q (q (q (q (w 0x652162c1690c62 0x5f40b482c519b2 0xc7418f8b2682d3 0xb161418b990686) (w 0x344c68e80f90bb9 0x24207cc49f0452 0x215a048c16903ba 0x1a2c34a819d055a)) (q (w 0x5a60be8169058a 0xc14268874d18d9 0x168451f8ad10476 0x1a2c1298817186e) (w 0x24455c886d05ce 0x15c4466409182d2 0x20c01a8a6a82d3 0x6542338d128107))) (q (q (w 0x1a12162c17d0332 0x1a3c5c7841513fa 0x2a2c348847b0caa 0x1a5434580250d3a) (w 0x1a6a176c86d10ae 0x38021a1c6970a66 0x14c439244078a66 0x291c182474d8e4e)) (q (w 0x32a432f485b8612 0x2216650871b025e 0x25ae31281810ce9 0x25c6038807d1c6d) (w 0x193a4cdc1830e5d 0x266c332499d96f2 0x26962628cce9337 0x1d043ce8c950c4d)))) (q (q (q (w 0x63430649ab8e4e 0x63430d49b58dee 0x198c37f49bb8e6a 0x26764ce864c8cc7) (w 0x2c3c07e848f1215 0x1972247c07d008e 0x19da4f1ca1f13e2 0x189a4f2c69b0306)) (q (w 0x12ca4cec763133a 0x12ce1828ad10abe 0x27ce34f84590c61 0x2442196c32d0e61) (w 0x203c49849fd81da 0xd541a88522943f 0x2f82510c6dd045a 0x1c02513c4cb0b3a))) (q (q (w 0x114c2224a2d9af6 0x29860458042948f 0x29be39e85411bfa 0x2ad2538c8251491) (w 0x63434d4a7f863a 0x1a0a556c7410c4e 0x10544b749b5936a 0x2afe1d38aa8956b)) (q (w 0xda2569c573123d 0xf8a540ca811726 0xddc27a85171532 0x2cac29888fb0e7e) (w 0x35a43a088ff0c76 0x7e402282670b82 0x127c00e87370086 0x214020872f0e76))))) (q (q (q (q (w 0x18ec5958a829533 0x2b9e02087370202 0x100c57389e111f5 0x2a6404283e707d6) (w 0x23ea54cc0410d5e 0x1abc54c83770082 0x2caa54cc0410e66 0x150439e4ae78082)) (q (w 0x11e609d847895d3 0x2bd6020849f0039 0x14f6020853d0e7d 0x1abc29e8dd70085) (w 0x104704453d8082 0x8646d9871095f3 0x10435781f9008a 0x2bf463788fa95fb))) (q (q (w 0x2be439a4afd8082 0x1043888afd0082 0x2bf60208d6295f3 0xddc2d78d9507d1) (w 0x2bd457e8b0983fe 0x14f457c8bdd0086 0x29ba29ec0410d5e 0x13143524a6f8082)) (q (w 0xa4537808d05b2 0x1d0c20a86af004e 0x14f40218af512c2 0x2bd4584408d8082) (w 0x1abc021808d15d2 0x10439a87331532 0x1a960458be6811b 0x10429e86af011a)))) (q (q (q (w 0x133436c8dc2811b 0x14f40468c4b0082 0x1922046c0410d5e 0x14f634b878713da) (w 0x394a1f0c3e105ad 0xe344a7474392c2 0x2c4a4a7c00306be 0x26ec3484a6f8082)) (q (w 0x34a42a284bc95d3 0x28d464f4af59a56 0xb623a1c7430086 0x1a9454a802f0db6) (w 0xc3a1808b03f2 0x7fc64f804285b3 0x27236dc2d703f2 0x27236dc6db005a))) (q (q (w 0x312c266474383fe 0x10c64f8af98db2 0x158c4d0898495fb 0x3b45c18c4b0bca) (w 0x203400480031cce 0x127c36d8afd15f2 0x245430d46db85b2 0x1e2c74087d8922b)) (q (w 0x10c48a85370c9a 0x2e0c11880011706 0x127c352800114de 0x7fc1bb8b4705b2) (w 0x8c60ff809d0db6 0x312c4eb8297137d 0x28cc3244915813a 0x1e643c387cb0d2e)))))) (q (q (q (q (q (w 0x24546258b830a82 0x1a9402180010462 0x8c616c849f0db6 0x1e843288a330d3d) (w 0x1a7a16cc78f0fbe 0x1e2a352c6510312 0x14dc602864d1506 0x18245738b83156e)) (q (w 0x1b9402183eb0806 0x7fc16b80ed09aa 0x1f621f5c2310fd6 0x2e0c5a385370eda) (w 0xfac460849f15f2 0xddc26a82d701da 0x21402187eb03fe 0x253c28143eb8462))) (q (q (w 0x1b6c372881c8db7 0xfac0fc812b0b82 0x1fba118c231010a 0x1d0c11883a51896) (w 0x7e404e43a58462 0x1a118c231074a 0xc1188b4b1152 0x4621d2c08b03f2)) (q (w 0x2cd21f5c8b7094e 0xe4418d83eb150a 0x2eec036431b9262 0x14a418d8965132a) (w 0x17044cc81c10656 0x140468041074a 0x7e400182311696 0xb420e0cae70116)))) (q (q (q (w 0xc6e0fc81c115e6 0xe4605480a302c9 0x145c72686d91131 0x104146839107c6) (w 0x7740458267008a 0xb4415b899910ee 0x12942948b4b03f2 0xc0e0808b03f2)) (q (w 0x257431841c18462 0x4646b884551abe 0x24c418d81c107d6 0x8c416b80ed15ce) (w 0x4660fc8cef03f2 0xda20e0c8530e39 0x48c62c8595087e 0x7dc43e88a9149a))) (q (q (w 0x46400081010012 0xc40fa81ff0052 0x1c720fbccef0046 0x27b4326431b95da) (w 0x19321c8c69b07f6 0x17c21d2c69b1286 0xc11886d91a0e 0xfae1bb81ff168e)) (q (w 0xe9634d83fb0749 0x14dc34d8c150c4d 0x393431445f18086 0x7fc04580450446) (w 0x133437284db09f6 0x2ab236dc6d907d6 0x1b6c02185f10a6e 0x10400485450806))))) (q (q (q (q (w 0x17c611886e509b6 0x14dc1d2c3a51261 0x4640fb8b2b0086 0x17c611880410be2) (w 0x7dc1c881190525 0x24c40018005011a 0x342c0dd41198462 0x275425d8a8d0876)) (q (w 0x17dc67e83690bae 0x13342f88119093e 0x1b6427c84db07d6 0x10400483770dca) (w 0x6ac1db849c8377 0x51c1f084c10976 0x2e6c4508be30bb6 0x119c45489c11712))) (q (q (w 0x2400281011a16 0x21a20fbc49f0376 0x38f21f0c0051142 0xfae0048147093e) (w 0xfac013802905a9 0xa62bd84df07c2 0x6ec1f5808b0fd5 0xa645480290cb2)) (q (w 0x1ef41f0c0f111d9 0x191c34a85770f2e 0x3b440587ec87d7 0x23409d853d02ea) (w 0x12760dd8003000a 0x202c25285191321 0x22c0fc804510d2 0x1e6229ec49f0006)))) (q (q (q (w 0x7dc0dd8697093a 0x127629e80430a82 0x6ec24e85410e45 0x6520ddc53d0086) (w 0xfac0dd817d15ea 0x10400489310052 0xa611881f7093e 0x1f3a0ddc02711b9)) (q (w 0x2f543cc41f78a82 0x2c7c2a081f70d2e 0xa6014811887d7 0x38c08f843514cd) (w 0x19c12380ad0802 0xdd4235411994d6 0xdc52e803301c6 0x218408c800703ea))) (q (q (w 0x21401a819d172a 0x104004817d14de 0x375a019c1010052 0xcc57340358006) (w 0xde15286188067 0x377a042c3a713f1 0x1cea08cc0030112 0x4c156411f9c4e)) (q (w 0xf7c0ca811f033a 0x60c2f541f58082 0x18221aca9906eb 0x25a41d180650aea) (w 0x2415640618102 0x10d400782ac80cb 0x6540ce81f500ca 0x7d6020811f07be)))))))) (q (q (q (q (q (q (q (w 0xa4a1bac3750d5d 0x19c40cc817d01f2 0xcc40ce86651be2 0x254a21ac6670caa) (w 0x77448b446b86d6 0x2bfc0fe8cf6893b 0xe5410b85028a7b 0x9dc63a866c872b)) (q (w 0x9de33d866d116e 0x17ae3348ad30cd5 0x15cc59d828f18dd 0x14cc33985370cb6) (w 0x197c2f5865d0cd6 0xf1428e45eb8cd2 0x19d451a85ea878b 0x9dc29a85310a4a))) (q (q (w 0x4d45fe42778cf6 0x3a2c335451d845a 0x110a2f5c49f116e 0xd944cf897506d6) (w 0x22142f5895f06be 0x19b4334865508a6 0x147433d8671093e 0x16742d784cb0b3a)) (q (w 0x196c33386730cea 0x14dc29a85330a62 0x12f2221c2770cf2 0x16aa25fc4bf1362) (w 0x62c4db45498a92 0xaac4c78dbe8bd7 0x17de1898c408be3 0x186619383290021)))) (q (q (q (w 0x2fa437589971689 0x196641787a68c8f 0x142232dc22b10fd 0x29fc26746658536) (w 0x168447e8bff056a 0x3f402342b5845a 0x1a9468b862a8ce3 0x168428e46d98f8e)) (q (w 0x17561bb85d48a3b 0x1b6e01680271011 0x16b411689590b25 0x1f4c29887d88dcb) (w 0x1c8e730822d0dd7 0x25623a1c5a114a5 0x12fa3b6c22d0b42 0x13023efc49f036e))) (q (q (w 0x39723f7c49f0a0e 0x39840be8191031e 0x19e41368728905f 0x39843de812f0276) (w 0xc24590872884db 0x4a42d6823f048e 0x9b459b87288f7b 0x76c3de879f0276)) (q (w 0x1d962d68e610eca 0x17923dec7230611 0x2b341ed84cf0972 0x1ef4136872304ca) (w 0x1ca409485ad1cc2 0x2b3413645e58276 0x14fc22e822d0f96 0x1ca42f2877b1a8e))))) (q (q (q (q (w 0x1e7c0948e610276 0x3f4571870a84db 0x13d22f2ce6101da 0xa742668d470baa) (w 0xc1c56f845d04b6 0x1ca419184ed0612 0x3984097813b0cf2 0x13b613681290b5a)) (q (w 0x83410a83dd09e5 0x13b439488971412 0x1dec3e9879f0276 0x39843ec85350a62) (w 0x1f62106c26d0eca 0x834136c7cb0a66 0x9941ed8522841b 0x17940ba44ed8b5a))) (q (q (w 0x1eb43c6882f0bab 0x9b43ec85350a4a 0x2a52106c69d041a 0x29522f2c3e900be) (w 0x7ec084467983f6 0x1c2e1a3800b1752 0x1e32391c20d1469 0x1a74106846f0baa)) (q (w 0x4ae0fe812a841b 0x1ca434e8b210419 0x369a106c6eb0e46 0x834136446f836e) (w 0x15cc04e8744841b 0x1314637828f0aa6 0x1d1c02081fb0a3a 0x31bc02082a5041a)))) (q (q (q (w 0x104734873484db 0x8340208c468aa7 0x1a1c020873301e2 0x3c42a945d58082) (w 0x2c5a580710d0e 0x39344d482af167a 0x175422584590e8a 0x1ccc637871103f6)) (q (w 0x2eaa2a9c04104da 0x9b463781fb0532 0xbfa2eac0410dae 0x175415781cf03c2) (w 0x31bc0fd872f1436 0x9b42a9863b101a 0x219a0e7c0410dae 0x8546b48b3d0496))) (q (q (w 0x1cec5a4829b1252 0x73c63781fb0082 0x5340e7c0410dae 0x14c439f426d8082) (w 0x14dc13688fa8aa7 0xdb61b6820c8bab 0x155234ec1fb0139 0xa442ec88c908e2)) (q (w 0xc8c1d844718ae6 0x2d1c10643b18b5a 0x44e08986448aab 0x336432685370c69) (w 0x24f44e3881a8bb3 0x1b5e41e820c8c6b 0x1bae30680770df5 0x1c8e1aa83510971)))))) (q (q (q (q (q (w 0x6f224dc49b0c19 0x63c3d74729810e 0x1bfa3b2c69f0c56 0x14ac5d7477b9342) (w 0x17fa295c69b0d26 0x167c10645ff8a9a 0x1e364b0820c8b3f 0x203a1d9c4df0765)) (q (w 0x15bc10644df910a 0xfde1fb875a8adf 0x26823cfc9d30419 0x2a9437f47ad8b6a) (w 0x203c02347bd8d06 0x1f4e29c87d48f97 0x1d1201dc03b0d3d 0x994020826b066e))) (q (q (w 0x2b44186803b1562 0x1f4c27080050b42 0x3e4315403b8252 0x6140c086510f5e) (w 0x1d9c3e0817d02fe 0x1a7c01d87d98cf6 0x18cc3c7403b827e 0x1f6401d87cd108a)) (q (w 0x32c068813f0d3e 0x5e434f403b8252 0xc3447240d180e2 0x18ce0688da30e8a) (w 0xc0a40dc87f1811 0x22c2f6803b0546 0x20be319881b0112 0x1c340688ae504d1)))) (q (q (q (w 0x18cc181828f105e 0x18cc09482f28c67 0x1d140c680d085e7 0x1f0401d826316d2) (w 0x1a7c139808b0bda 0x34648480870c56 0x1c34319c0fd0f1d 0x3b46048ae3105f)) (q (w 0xb2a068c69f01a2 0x1a7c185828f0c66 0x22c2f6803b03d2 0x7bc38682731212) (w 0x16843e9483d81a2 0x7cc3e6883d0fa7 0x3f417940d181a2 0xc8c41ec78f0fb2))) (q (q (w 0x214e06889071802 0x634319c63305e5 0x1c3442980870c56 0x368c17b874518de) (w 0xbde3e987cd01a2 0xbcc0c686d90fb1 0x1e3c61680fd0e8a 0xc0c386829d1802)) (q (w 0x1d9c3e082f7130e 0x1a7c2d6803b01a2 0xc9441e869e85ef 0x2a441518c010e1a) (w 0xec17b8ad10616 0x22c0eb403b81a2 0x300412389071a06 0x3443b38a910612))))) (q (q (q (q (w 0x313441742f78076 0xc8c3ec82f301da 0x3443e082471802 0xbce3b3803b1422) (w 0x18aa319c0d10c65 0x1a940c387450506 0xb4011811d0ca2 0x5f43ec8a3d0bda)) (q (w 0x309c15b870d0c66 0x284406887c11802 0xbdc1798305118a 0x1c32068c03b0ece) (w 0x18ac0c686331036 0x34402b827d0e8a 0xbcc18288c504be 0x1d9c01d82f71422))) (q (q (w 0x168465f403b8d3e 0x14d43ed403b8076 0x8b401d80d18efa 0xbce646865084bf) (w 0x38ba17bca4b0419 0x2954386425f84be 0x1a7c3c780ed01fa 0x22c2f6803b04c2)) (q (w 0x1d122f6c25f0112 0x6340c3876505e6 0x1a7c0bc862b0d3e 0xec043825d0bda) (w 0x2b0a12ec07104be 0xc8c06f816516d6 0xf7a12fc1e1027e 0x97e0be825f068a)))) (q (q (q (w 0xf7c04387e50559 0x10c398849f023e 0x6740ca85370a6a 0x14d4333411f8e82) (w 0x344c08f818313ca 0x6741ef819508ce 0x344c42b42f382fa 0x6741ef819508ce)) (q (w 0x49a179c2f302fa 0x110c4f24395872a 0x946f7811f0306 0x31ac44542f385e6) (w 0x110e24f8df91bfa 0x150c22181cf1cf1 0x1cc4399873b1bfa 0x121c1ce8735093e))) (q (q (w 0x1cc439a8747025e 0x1cd20e7c687093e 0x1ccc37b86611a9e 0x17543a0439d8e6e) (w 0x19840e7839d0887 0x3ea0e7c2f30d0e 0x14fc3cc439d893e 0x127c5a745ed8ede)) (q (w 0x194652480428c67 0x1dfc3b78bd50e2d 0xa6c4d346618a86 0x34246828bb503d6) (w 0x10c0fd882d1002 0x73c17980370cc2 0xe742d6849f17b2 0x199e3b986330996))))))) (q (q (q (q (q (q (w 0x142456e85610a79 0x14f626585ad000a 0xae430a83611009 0x132c2d68bd90406) (w 0x80e6848ac903e6 0xecc352c2230675 0x7cc26582031632 0x91419d46d99a12)) (q (w 0xd8408386150572 0x16b436c837106be 0x91668481f30996 0x127c1b8835f0435) (w 0x86a19dc4cb0b5a 0x132c2d68bd91ab2 0x35b419d8ac90437 0x2764284800b0b96))) (q (q (w 0x14f468481f3048a 0x127c5ec86610086 0x1492122c4cb0b5a 0x2f646358043091e) (w 0x199c12285ad093e 0xbcc3b9839d0c66 0x44c31d4245839e 0x64400b8db88677)) (q (w 0x18d40c58bfa802f 0x5f40cb81a1127a 0x128c000839d8946 0x123e25180011656) (w 0x8ea07bc39d01ed 0x14f663789290536 0x24fc38c82c7164d 0x128c589819b11ae)))) (q (q (q (w 0x8ea07bc0f7091e 0x8ee13e82811ba6 0x2a9c43684a3002d 0x5e0be848f01ee) (w 0x3de00080870941 0x123e140827d0c51 0x188e311818d0e79 0x1dca31ac49f173d)) (q (w 0x10241da83bf1462 0x199e319849f18b2 0xafc0908bc1024d 0x18cc4d486670b06) (w 0x12d42588d0b18b2 0x5444fd42bf8c6a 0x26a4292849f06ce 0x10fc093809b0c66))) (q (q (w 0xafc2588d0b0b06 0x26e24f8777096a 0x2de4401853b0ebd 0x26c0f085811176) (w 0x12c42bb85ad1a16 0x267204dc2bf0a4a 0x12bc685857b0a6a 0x1014049810b0aee)) (q (w 0x12c404d82bf0a4a 0x26e1c887408127 0xafe192831f0489 0x89c15f8cbd0965) (w 0x169215fc49f0b5a 0xc945004391893e 0x169629d87d08967 0x1e743848b9d0ced))))) (q (q (q (q (w 0x26f231ac69b0c9a 0x166462c809d109e 0x2a3a333c5250962 0x127c3bb89fb026a) (w 0x22e453c46d98a4a 0x2024116836707a6 0x27ec24f85ad0eda 0x133426784fb09ce)) (q (w 0x16542cc86670db2 0x26a1e9c5250962 0x24c1e989310a6a 0xaf444a409b8a4a) (w 0xd147028341048e 0x12c42ca84b50136 0x91c0f5409b8a4a 0x16b41a28e050682))) (q (q (w 0x26c2be8577096a 0x28021e9c4b10b2a 0x1022333c249048e 0x3a2035c06b00ce) (w 0x378c273868d16f2 0x27ec41d826304ca 0x1ac50084b30482 0x16b428081eb0cce)) (q (w 0x15dc25a84af093e 0x149462c85990126 0x12c42ca857b0afa 0x1ae04d83d3048a) (w 0x166403584fb169d 0x1a6a035c49f0962 0x149429a85251356 0x26e29a85248127)))) (q (q (q (w 0x3a630281890c01 0x3a40cf818d0c61 0x1e74570871a81d3 0x67e34887a30c36) (w 0x18521e9c5350c4d 0x26e424f85ad16b6 0x12be25a806b0126 0x1e7439389a50e11)) (q (w 0x16b43bb85351d1e 0x14940208931093e 0x83425a80931072 0x24e24f8b9f095e) (w 0x185a257c3131191 0x15421e9c49f07a6 0x31ac262820d185e 0xd8c04987c90a3a))) (q (q (w 0x14d424f8777093e 0x12c62a180430a7e 0x8343b98c6b169d 0x11c04984b1082a) (w 0x150c021849f06c6 0x12c603585350fb6 0x78445c82270e85 0x281c33544b38b5a)) (q (w 0x55e0ab81811376 0x55a2bbc5350f39 0xf4c03b84b11216 0x215a049c4b50126) (w 0x14940498157893e 0xf4e13b86768127 0x2a3a258c26d1bf9 0x150c3bb80430d4a)))))) (q (q (q (q (q (w 0x286225ac525093e 0x1e743ed820d185e 0x131429a8b5b0f16 0x127c0358525096a) (w 0x28bc2bf8d8e80d7 0xa4416d8048896b 0x1fc4b640498416 0x82e61f8cb280ff)) (q (w 0x251230bc8670419 0x153415746678996 0xa6e14d820c855f 0x83214fc29f0419) (w 0x15f410642a18542 0x15fe2bf820c8afb 0x8322b3c5670419 0x15b4106456b8ad6))) (q (q (w 0x16762ce820c8adb 0x160a265c4cb0419 0x209410645838a9a 0x13362a684cc8d1b) (w 0x8322afc55f0419 0x107c10645658aca 0x10862a68420883f 0x168a212c54d0849)) (q (w 0xa9410645a38a9a 0x15ee2bd820c854b 0x832153c2a70419 0x153426746a59092) (w 0x1b664e1820c899f 0x83239dca2f0419 0x24e4106473d8fee 0x1df64ec820c8ecb)))) (q (q (q (w 0x8323e0ca310419 0x298c10646158c2a 0x1f4e4cf820c8f93 0x8323ecca9b0419) (w 0x257c10647f79632 0x2016565820c9003 0x2d7a40dc54d15bd 0x2f4c10648258a9a)) (q (w 0xdc61b8820c905f 0x30ba41cc54d183d 0x312c106483d8a9a 0x213e2a68c209093) (w 0x832429cc170419 0x15345f44861948a 0x21f666d820c90cf 0x83236ac54d0da9))) (q (q (w 0x29a4106489599ba 0x228656e820c912f 0x832460c9af0419 0x29ec10645098a12) (w 0x2396686820c91bb 0x83207dc0fb0419 0x35141064025804a 0x15a62b4820c922b)) (q (w 0x286a2e1c5c30419 0x15345de49178a9a 0x253e5f0820c9273 0x8322adc55b0419) (w 0x180c106459b8b36 0x25666f1820c8c07 0x24322b0c5610419 0x24ac106490d8a9a))))) (q (q (q (q (w 0x7ae0f5820c9257 0x8324afc54d14a5 0x366c10649619ada 0x25a62a68ad492cb) (w 0x832109c2130419 0x1534509496d98d6 0x261e5a4820c92eb 0x8324c7cd570419)) (q (w 0x153463d45fd8bfa 0x24de49b820c9323 0x8324cac54d1475 0x176c106485d90ba) (w 0x172e2e5820c8bb7 0x8324a2c9450419 0x2544106487b90f6 0x265e53f820c92a3))) (q (q (w 0x832332c6650419 0x2a041064999944e 0x1d0e2a68742933b 0x83216cc54d05b1) (w 0x15345f1499f94e2 0xde01b820c934b 0x832323c54d0c8d 0xbcc10644d389a6)) (q (w 0x73e0e7820c85e7 0x832101c2030419 0x914106421b8436 0x14f629e820c848b) (w 0x12ca15fc2bf0419 0x12d410644b38a9a 0x836333820c896b 0x130a2a6c8e90c21)))) (q (q (q (w 0x1cda049c4bd0126 0x262432946678636 0xa0413e800c91d3 0x71e0e38792934f) (w 0x242a073c0e702d9 0x321a4d5c0ed108a 0x12243cd49af8902 0x2b1c0a4816a8913)) (q (w 0x68e0d181129363 0x26de38e8b55094d 0x26e633a81850d31 0x26ee5b38c770379) (w 0x6ca4dfc3410ded 0x62c34141b38072 0x1c040c786829383 0x10141ea84c29387))) (q (q (w 0x5f434181810c1a 0x61434144058cba 0x101632e84050e02 0x193e327806b1a39) (w 0x60431b87010c1a 0x1014341817f030a 0x126432e86f90e06 0x183468989dc82ff)) (q (w 0x19740be817f0302 0xe4a0bfc3d50d06 0x130a1c9c365087a 0x2efa202c4171a42) (w 0x5fc71486f7179a 0x274e71486f6887b 0x10f24eac0e1177e 0x2b40598069080a))))))))) (q (q (q (q (q (q (q (q (w 0x5fc0be86f90e06 0x57419e89d2815b 0x1bda0aec17f02fa 0x28c0be8e29068a) (w 0x105c63c8b788147 0x1be438183c10146 0x2efa051c17f02fa 0x299c4e9843d864e)) (q (w 0x1be438181270fce 0x345c4ea817f02fa 0x1c0c05680a30156 0x28e0bf817d0df2) (w 0x1bdc19e8bcf1589 0x345c051809f1c52 0x1c0c37c817d02fe 0x25604a8416813f))) (q (q (w 0x5f405a843d1b69 0x2f3c30c40ab82fe 0x1bdc0558097067a 0x1a9c06580951c52) (w 0x27c0bf86f90e06 0x5f408e8027024e 0x2c08440978146 0x5f408e8027012e)) (q (w 0x345c71440978146 0x1be43818bbf0dee 0x10140ae40a382fe 0x1be438180b500d2) (w 0x25c04f817f02fa 0x5fc07080a2813f 0x274a04bc097013e 0x1be468b409f958a)))) (q (q (q (w 0x5fa051c70302fe 0x28c04b8039013e 0x28c71489be812f 0x277204bc09702fa) (w 0x1a0c0c787010fbe 0x25c30686f90e06 0x26d204fc097136a 0xe3c09340a3812e)) (q (w 0x1f9c04b817d0812 0x27c1de87030df2 0xef424b840e8157 0x1be438180ab1602) (w 0x2ae04f809702fe 0x2ac4e1849508dd 0x1be4381809f0146 0x27e04b860d02fe))) (q (q (w 0x5f4049816112a9 0x63c38089b5013e 0x25c306817f0d06 0x2e64549409787aa) (w 0x38a437b8bcd027a 0x5fc0be8a75093e 0x27e4ee8097812e 0x1bda051c4670f91)) (q (w 0x18dc34181891a4e 0x62434140ab813e 0x18dc0558bbf0dee 0x61c34140ab813e) (w 0x27c31b80ab0c1a 0x2ac4e087008157 0xd12055c09f0c6e 0xc9c0b840ad82fa))))) (q (q (q (q (w 0x18dc34181890dee 0x27e0bf80ab013e 0x3452055c49f13b9 0x2ac1ea815d835e) (w 0x20a2055c7030df2 0x58604f86f70832 0x156c22e83ab1305 0x36342cf8043147a)) (q (w 0x1be402385b518aa 0x5c634186ff0c6e 0x56c0b881610de9 0x1c3c1ff8b1b0982) (w 0x1c0c54584950926 0x1c34055860d0df2 0x56e37b83d5093e 0x1bdc38482791bb9))) (q (q (w 0x2ac306809f0d86 0x13020b0c3d5093e 0x2a2c0ad83ff0362 0x1be438183d502c2) (w 0x2c0c049415b893e 0x5d451a866282c3 0x2ac0b081ab0b6a 0x1a0c04f86f90e06)) (q (w 0x2a7c4ee849f07aa 0x5fe366870e82e3 0x6c4701854502c1 0x1194545438f893e) (w 0x56c0d584bf02c2 0x127c37c87030156 0x147426587048157 0x14dc54f85330da6)))) (q (q (q (w 0x132c28e415b8e12 0x4c6b28756877b 0x1a121ffc009001e 0x197c38d871d1a9e) (w 0x26da202c2c3008e 0x340a204c72b142a 0x36ec3d344178442 0x10f64d087988833)) (q (w 0x52237c8d71625 0x2c9a24bc6bd031e 0x65c34945459732 0x326064856e832f) (w 0x18a2361cd530e1d 0x10b421046d3976a 0x235e29a8726885b 0x1c022b9c57311e1))) (q (q (w 0x140c1fb49838916 0x8b4266435986b2 0x26d64c487dc87ef 0x1dc20e4c30f0391) (w 0x74136430f9746 0x4ac0e88b56936f 0x270622a8cc6937f 0xfde2e983f719e5)) (q (w 0x2e9c59a88cd15b1 0x274e29987ba9387 0x78c0f281df196a 0x10c29b87ba93ab) (w 0x13644ea882d13b3 0x22a45c249d589b6 0x27e60f181df03ca 0x2cf44fc8cbb0f09)))))) (q (q (q (q (q (w 0x1c0c0f181e503be 0x13bc3da478593aa 0x274e26d84d913a6 0x1e1634a878503d2) (w 0x79442e85bb1021 0xb2c07e86948b77 0x13be27786b703d2 0x1a5617084530a95)) (q (w 0x1eda408c5310f75 0x1eda263c4c70a62 0x1ed242ec59d1022 0x13643dd853309de) (w 0x77c0f281e309b6 0x104381885d0522 0x213a26dc7210f0a 0x11fc3dd88cd1152))) (q (q (w 0x167c2d087970f6e 0x78c0ef86d109b6 0x131c4ec44db83ca 0x131e3dd84dd09b2) (w 0x78c3cb8b3b0d6d 0x1c0c14881df03ca 0x16ec45488390e42 0x136c3c28041098e)) (q (w 0x7a46b586b6898f 0x1c841b6829113a6 0x1c0c40887b7146a 0x1e9424f87850082) (w 0x78c0ef8b27098e 0x1af20efc36303ca 0x2c4c04081e39aca 0x2dc42128c8883cb)))) (q (q (q (w 0x33c5fa87ec86c7 0xa44f944c78d2e 0x1e3226cc4d114fa 0x300c4d144db884a) (w 0x1112263c4c714fa 0x131c26cce5909b2 0x1a3c067841101da 0x104407684d8898f)) (q (w 0x1a7a26cc0cf0d1e 0x1654349868f148e 0x127c55784230862 0x1376067841101da) (w 0x2fd443f822f10d9 0x137426380cf06c6 0xf8a1b1c4d914fa 0xf7a263c0810802))) (q (q (w 0x1e9a26cc17d02ce 0x1fc438844dd9d1a 0xfac02144ef8e6a 0x24c45c1844487d7) (w 0xfac01a859d10d2 0x3b408180290462 0x33c212808d0822 0x14242ce8dc687d7)) (q (w 0xfac08081d115b6 0xfae0678353084a 0x155401a8b7113fd 0x13d40e88231084a) (w 0xd8c06780ed07d6 0x2abc0ae43eb938a 0x2cac0ca80e9093e 0x16ee0ef80cf06a6))))) (q (q (q (q (w 0xdd435e8ac10029 0x6440c685bb0202 0x33c1a9808d07d6 0xdd60ef83630082) (w 0x2c4c031893502cd 0xbcc0be800303ca 0x1740b343eb8082 0x12f41f5405d80a6)) (q (w 0x2f1400643eb82fa 0x221c0b389070ab2 0x2e342e083e300c6 0x127c00081e51626) (w 0x10cc179805d07d6 0x2abc2178423084a 0x77c001804102fa 0x1566053812687d7))) (q (q (w 0x1c2c303834d0cc9 0x156468184171a02 0x404485ad0b82 0x22f40ef849f1cb2) (w 0x10942118433155e 0x15661ba849f019e 0xb36166834d0a11 0x2a45d48d011252)) (q (w 0x108c1f18559117a 0x2242d680cf084a 0xdd424f8e590002 0x21fc16682688ab3) (w 0x2242ac83a700be 0x39642d6849f0002 0xb36067842506ea 0x16402f83a70dbd)))) (q (q (q (w 0x69c628405986ea 0x1640218cab00ba 0xd8c72c83eb01da 0x136c2118433085e) (w 0x1660678375059a 0x2aa40218a7718a1 0x3b416684db00b2 0xd8c1ba8e5907d6)) (q (w 0x77c2634059819e 0xdd632d8000859b 0x77c498864f0f1a 0x167c434837487d7) (w 0x6d426143758f1a 0xdac22441b58806 0x21cc04083eb0822 0x1094211836506c2))) (q (q (w 0x18921f5c353085e 0x1d473444498a62 0x11240c6826d0e22 0xbcc556805d1002) (w 0x176020817d15d2 0x6ac0b3805110fd 0x32ac09480710086 0x1740ba817918a2)) (q (w 0x1094217849f09b6 0x146211843306ca 0x31ba02ec5f31d0d 0xf740fd8cf70aca) (w 0xd8445e805d0002 0xdd202ec0411626 0x17203ac78d07ba 0xfac02880750b2a))))))) (q (q (q (q (q (q (w 0x10941b0843110e6 0xd8c0768aaf0846 0x164067802f0206 0x1441a988c280a3) (w 0x1460678059005e 0x22f202cc45f0fc5 0x1761f183e9093e 0x136409381ab1955)) (q (w 0x1b6c11f814900da 0xc0768b7b008a 0x942198021005a 0xeac2aa87eb0fbe) (w 0x414557842f00ba 0x108c1b2802706a6 0xbc212802d0006 0x77c02880cf0212))) (q (q (w 0x1d63f883148043 0x11bc2f88cab0a55 0x24540a4806d0efa 0x1b6c27f823f0a2e) (w 0x42ca8b7b008a 0x1554010840f0376 0x3b402e83ab0b3a 0xb40018105008e)) (q (w 0x1440848027005e 0xd84212842f155e 0x33c211843106ca 0x1163f987448043) (w 0xd34109405d948e 0x14cc52387cc80db 0x11120a4c04701da 0x3b45d981491a32)))) (q (q (q (w 0xeac2aa8595008e 0xb4001841107d2 0xd942128027005e 0x10bc0da84230862) (w 0x4240828021155e 0x341a0a4c051019e 0x172036c00300da 0x424787c90506)) (q (w 0x1b6c5d981df036a 0x1f2428184f300da 0x45bd8657091e 0xd8401081b50292) (w 0x2abc2178423084a 0x414016802f004e 0x10440768109008e 0x860ef8051019e))) (q (q (w 0x1222028c49709a1 0x36f41b4405d8fe2 0x20416683a300a6 0x15b2036c1df0802) (w 0x129a040c59d069a 0x77c1b440cf99f2 0x51e0ef81468293 0x29420b3c1df1235)) (q (w 0x77c2eb41b583be 0xb360ef873a8377 0x32008c1df0021 0x77c003400d83be) (w 0xd4e0ef87e6800f 0x1f4a1b1c1df1499 0x77c358436983be 0xe8e0ef85dc86eb))))) (q (q (q (q (w 0x313a1d5c1df165d 0x77c63843e983be 0x103e0ef8d2887d7 0x34aa218c1df1a39) (w 0x77c68b443383be 0x117e0ef8b50888b 0x53a24bc1df1899 0x77c303414f83be)) (q (w 0x13660ef88aa898f 0x388226dc1df0c05 0x77c54544ff83be 0x15660ef86288a57) (w 0x25820f5c1df03d5 0x77c4b6456583be 0x16ee0ef86128adb 0xab2283c1df0a0d))) (q (q (w 0x77c6b442ad83be 0x10060ef84008baf 0x25ca2eec1df1031 0x77c71845f183be) (w 0x180e0ef886e8be7 0x3e2175c1df05d5 0x77c3f740f983be 0x184e0ef899c8c0f)) (q (w 0x12fa30cc1df0c31 0x77c03244bf83be 0x18a60ef87de80cb 0xe4215ac1df0569) (w 0x77c247439183be 0x12d60ef84b4891f 0xe4a327c1df134d 0x77c04a439383be)))) (q (q (q (w 0x5760ef815c812b 0xe3a0b0c1df02c1 0x77c369438f83be 0x196e070816483bf) (w 0x350a358c5710ad5 0x276c1478307061a 0x2dc42a08b74860f 0x2a0c34746d38086)) (q (w 0x2f342a246df8c62 0xd022a2c1a90a1a 0x168443647039906 0x1c860de87028e17) (w 0x1c0c34d860b0d41 0x2ce2305c6930d0a 0x30cc1418e111376 0x2152381c70b1906))) (q (q (w 0x147422e8e1b07ee 0x321429886991912 0x1c0c64187210d36 0x208a22ec6850c16) (w 0x2440cc460b8122 0x7841f4809c8333 0x206040856a87d3 0x33044f682e913b5)) (q (w 0x11fc4b742e985be 0xd2c1a484788e07 0xd2c1a4841288f3 0xd2e23c86888693) (w 0x1d42209c57b0291 0xd243b4434b8696 0x1f6430a43498ea2 0xd261a4875488f3)))))) (q (q (q (q (q (w 0x1d82344ce1b065d 0xf645a5470b8a6a 0x230447b838b03d6 0x167426588e51cd6) (w 0xd2c389472183f6 0x1c4e51f8dae8697 0x1d72385c70b0e91 0x127c1a58a350a62)) (q (w 0xd263b0870b0692 0xae41d982bf0555 0x18541b083688557 0x16742d785090556) (w 0x7fc39e82110996 0x142215cc0050aaa 0xed41db84bb0556 0x25442bd858f0292))) (q (q (w 0x167415c87f709f2 0x1439e82110996 0x7fe2aa81ff0012 0x228428485610405) (w 0x86a101c59d0996 0x2c2e58367041a 0xdb424f856d0406 0x1cf410884cb0402)) (q (w 0x5b2101c1ff0aaa 0x2fc4153894f0192 0x39d428881cd078e 0x29cc52c83510752) (w 0x25da064c59d006e 0x2fca10dc423085e 0x5ae0b5816d0356 0x1d9429584f90b09)))) (q (q (q (w 0xf1410d856702d6 0x199447b805300be 0x324007800b11ea 0x132c2ce849f048a) (w 0x1040ff873d0422 0xdb42aa820303f6 0x1df415381ca8193 0x180c166416b86ba)) (q (w 0x108c265859d0772 0xdcc1c483a90016 0x132c1dc88dd0292 0x7fe064834f0b3a) (w 0x7fc3be85610bb5 0xdc2101c4cb0b3a 0x140c01881cb074e 0x132c29781db17d6))) (q (q (w 0xee446e8617069e 0x16740ff83610192 0x94210dc2030996 0x14bc636826503b6) (w 0x2c15383a907b2 0xee446e86170436 0x7fc3be83610192 0x7fe10184cb0b3a)) (q (w 0x522101c1471d1d 0x86e1a783730742 0x159c166858f06e1 0x324265859d0a8e) (w 0x1401885ce84a3 0x151c1bc82bf0ade 0x26a425d81eb0c2a 0x324265859d128a))))) (q (q (q (q (w 0x151c166403184a2 0x1e7c1af80318062 0x1674101821b020e 0x1f04064834f0996) (w 0x127c1e884ba8407 0xd943ec8765020e 0x132c2ce87c10406 0xd9440041078192)) (q (w 0x80e0ff81070a22 0x5241e183bf0061 0x80c08380c9069e 0x14441af88008063) (w 0xdb2064c1ff020e 0xc60648031093e 0x1c44b88a91091d 0xc8c67a40c98b5a))) (q (q (w 0x167c2d084cc820f 0x80e27d899083ff 0x167c09f8e1b0a11 0x1c9a10dc849054a) (w 0x7ec2d3425182e6 0xae62c081488557 0x28245a68a910ab1 0x1b544f442bf845a)) (q (w 0x34e42998799067e 0xb9c0ba83fb0276 0x13b411183aa859b 0xd2e47284cb041a) (w 0x10a1aec1db0d01 0x12243cc835f91ca 0xda63ce8533062e 0x1cd432181890d21)))) (q (q (q (w 0x130c27e852a86e3 0xde612284670b32 0x6841c4c49f0af1 0xd141438b990086) (w 0x61c34343a982fa 0x3a6074863b0c22 0x10c24f85430659 0xeae1d48b2b0752)) (q (w 0xece3458df50c79 0x23cc6fd853f19ad 0x3a419686571266 0xeac1d48b2b093e) (w 0x2c342ad8236876b 0x2d41be816311ca 0x195c01e84fd072e 0x3a41d984950a56))) (q (q (w 0x127c12284c31242 0x15ec0ee817d00d6 0xeac1da8b2b0b2a 0x794047403d8752) (w 0x2ea41338b7b01ee 0x63400a408f8002 0x24007872f016a 0x130c1bc82ed02be)) (q (w 0x494061808f00d6 0x85c10a812701d6 0x1a942cc857b09fa 0x76c0ee85951c0a) (w 0x1002047c03d02fa 0xe404380b307fe 0x5f4250893f0502 0x119c0008b990002)))))))) (q (q (q (q (q (q (q (w 0x5f401e808f08c2 0x944bd83d4807b 0xdac63780470896 0x207458688f30abe) (w 0x23e10a85990b26 0xdec1b183bb1821 0x11a423080870802 0x23c435881c8167)) (q (w 0x23ba047c4a10002 0x2d60ed81dd1c0e 0x1ec43d58ae10e39 0x129c061c6930c3a) (w 0x1cda075c1cf116e 0x243c28a40c38186 0x3ac06d816d0252 0xefc28d80b50656))) (q (q (w 0xe841bd83c106a6 0x11a40e583630166 0x7c449889590896 0x8bc2cc820f03de) (w 0x24245da82671412 0xf40ed81dd0b5a 0x404788e50942 0x3064344899e8167)) (q (w 0x76c0ee87230972 0x23ec4108962816b 0xda405a80c3004a 0x6a44f140b591ca) (w 0x1041a28343008e 0x239401e8369016a 0x2240458071011e 0x128405983db01ee)))) (q (q (q (w 0x262449140b38002 0x1a2418240b58186 0x22c044855f133e 0x1c8c504822d0a3a) (w 0x16642c9844b016a 0x2cc13f8281042a 0x4250808f11ca 0xda40ed81dd0b5a)) (q (w 0x14d43b1408f807a 0x323412281ab06f2 0x119c2cc8525042a 0xb4a047c08f00d6) (w 0xc45a740b396de 0x259a05ac49f0ee6 0x76c29788030c26 0x23c05a8bcb0b5a))) (q (q (w 0x30c4d489668187 0x16d43f889628187 0x239401e83690686 0x104061808f0086) (w 0xc8439484a081d7 0x2e6461980eb1412 0x2d404780c30086 0x2ed45db84a68187)) (q (w 0x22dc457891d010e 0x2d401e893d0942 0x22ba075c0c3011e 0xc840de415f8186) (w 0x3ac0af8b991866 0x2072075c08f016a 0x22bc0ee88a7161a 0x11e2061c0c301d6))))) (q (q (q (q (w 0xf414440eb8b5a 0x23cc149415f86d2 0x11b41c387ab02c7 0x2ecc27d85930af6) (w 0x57e04780b502be 0x11b41c381630fb9 0x57c27d85930af6 0x57c491808f016a)) (q (w 0x744c4831a82bf 0x1bc3b541638086 0x357a0dec63d0eae 0x2cd4137831b0d9a) (w 0x7dc021801d02c6 0x24c40de8d2f0086 0x1664352821510c2 0xf41b481db1352))) (q (q (w 0x57c06180b5011e 0x1f3c47287d682c7 0x14dc02185330a62 0x23943d341bd8fba) (w 0x10c29885330f52 0x6f44c486670397 0x7c62a4833683cb 0x115431d81f78626)) (q (w 0x85e023847f1abe 0x79410b85370395 0x2f2439341cb837a 0x6f40e587ab0e82) (w 0x1f5a0dec5950ae2 0x14cc29887cf077a 0x6f43ee85370086 0x2d4061815f02c6)))) (q (q (q (w 0x72e1b4803d011e 0x10a037c06f008d 0x14cc29b8649077a 0x233432581e58c9a) (w 0x16542b8806f0c9a 0x57c0b181bd08fe 0xf404780b50186 0x3172037c3690396)) (q (w 0x24740ed822d0d4a 0x1bc3d585370086 0x30c0af8163037a 0xda401e808f016a) (w 0x1642a58746807b 0x1d1c17087dd0f62 0x11c22989831312 0x69447c406f807a))) (q (q (w 0x1f6c3a087090c4e 0x30e265882e811f 0x7ac50483db0371 0x4d610984b9026a) (w 0x26820afc5a10e25 0x22fc395416381fa 0x6e60768446834b 0xd2c111824b0c2d)) (q (w 0xc8c19281ea837b 0xaca0e5c5ad0b36 0x149c1f888cd09ae 0x2e9c5078381166a) (w 0x26dc0d184a70952 0xd2423f84a30082 0x85e2998d5a8347 0x85c11bc6590f0d)))))) (q (q (q (q (q (w 0x23d440d42178946 0x272137c5ad16ae 0x10a108c5990422 0xf2c2a1877504de) (w 0x2fdc6784289899e 0x1c409482be8567 0x1d0a176c9f1101e 0x179a18dc325044e)) (q (w 0x121c4fa84770176 0x1e40ba84870b56 0x23f4021807d00f6 0x5dc0388b8b04d6) (w 0xcc436287dd144a 0x1e7433b869b0a0a 0x1ee407878a80f3 0x36d203ec40d0689))) (q (q (w 0x62432640bb80d2 0xfcc2a1865082ef 0xcc6422881c8657 0x18621a5c83d0fb5) (w 0xda60d489551732 0x1faa1bcc2e31205 0x14aa1bdc8af0062 0xc43bb437d88ca)) (q (w 0x141c2fc4381969e 0x1d04313815d0806 0x19346fb8189030e 0x1c9c1c080130f3a) (w 0x181a1c3c69b0f1a 0x3e425f816106a6 0xe041618013070e 0xdf425f435386f6)))) (q (q (q (w 0x19346528e4a86fb 0x21c313816106fa 0xe041bd835300e2 0xd4e34d80130586) (w 0xe1e0c489430f15 0x1e341fd80410e82 0xe5e34d83530e12 0x130425e8493028d)) (q (w 0xe5e1cb864c828f 0x27ba1bec37d028d 0x47416a844508ca 0xa9c00980050242) (w 0x1c241cb80ff01b6 0xc4c66042d586a6 0x5f41d243538e4e 0x2d43c682d50356))) (q (q (w 0x1a6c1fd891085ab 0x1043a087270626 0xdf60d5837c872f 0x1a6c1fd850f072d) (w 0x10c0598524872f 0x5cc66f40b382e6 0x1a6c1cb82a30166 0x4c22240b38fba)) (q (w 0x2cc0c4864d155a 0xa8e02087410d36 0xe5e26189810a55 0x1ac1cb87f90129) (w 0x193406d80ff0546 0x2cc0be8aad0312 0x1a6c00980410e82 0x1c2420e869a812b))))) (q (q (q (q (w 0x1e7416a8415012a 0x2ad419587268167 0xe5c23d80cd0196 0x1ac3c580b30986) (w 0xb5434d879d0a4a 0x111400981ab01b6 0x2cc3c542a38026 0x1de429281608657)) (q (w 0xa8c1958013012a 0x281c55641618356 0x6ac0b0807702f2 0x1c2407e82a30c4e) (w 0x253203bc69b012a 0xfec3ce82d508f6 0x254049869b00ee 0x1e2c19582a30356))) (q (q (w 0x1f6c2078e4480ef 0x329400987dd0ae6 0x189c0c380950e12 0x1e2c34d80770c9a) (w 0xf84049416185aa 0xb543ce878b02c2 0x25434d80770c9a 0xa8e2d082ec82c3)) (q (w 0x28343ed8b3f099d 0x1f742958e750ae6 0x16b403585a50986 0x2cc689815d0ef2) (w 0x1c2416a800b0026 0x58403b864d012a 0x240c39340b38f16 0x12141cd827082bb)))) (q (q (q (w 0x1f4403985b110a2 0x285c15189f10272 0x1e743dc86c5016e 0x363402183490d36) (w 0x268422b844f02ba 0x1d040d7862705be 0x3294059817d0362 0x1a6c16a80950e12)) (q (w 0x1e2c03b864d0f3a 0x224c0bd40738fba 0x168c2d740778d36 0x1e7452d87dc812b) (w 0x2ce039869b0cee 0xcc205bc98b0e11 0x10405e416186da 0x2de0c080b6817b))) (q (q (w 0x1f745ea81610085 0xa9c07f878d0e4e 0x60405e8741016e 0x1e2c05a84310c4e) (w 0x293c33b879d0026 0x2de059869b00e6 0x28943ee80a10fa1 0x293c3ce836d0e82)) (q (w 0x2cc05b847b0d36 0x3e41bd40a180e6 0x203c0c086270702 0x28402081b70e12) (w 0x293c33b80130f16 0x2d4059869b00e6 0x27ac3c540a18166 0x193434d86770f3a))))))) (q (q (q (q (w 0xb4a039c0a100e6 0x2f52050c0ff054e 0xe1c32640b78322 0x1a6c02087410142) (w 0x1f2401c852c817b 0x15f41604039824e 0x58630c852d0542 0xff40b082870365)) (q (w 0x1dc01c836300d2 0x271c06d83690086 0x1d0432686270cee 0x6440c5818f030a) (w 0x1eac009807b02fa 0x1c243c580fd00e6 0x1f201cc69b017a 0x203a034c1dd0352))) (q (q (w 0x246203bc627031e 0x32c6d881211162 0xa84160857f199a 0x1dc03486190a5a) (w 0x19dc0d480db0026 0x1cc3d580391a9e 0x1e2c05e87090f3a 0x32c37440398d36)) (q (w 0x271c19488d9067a 0x36c002803903b6 0x1eac6a786770352 0x2f4384879d00e6) (w 0x1d0201cc69b0f16 0x203a034c70918ca 0x1a401c864d0316 0x1cc3d5869b0f16)))) (w 0x1cc0bd0e12 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123160269013145),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,128657826521121),(14,8265145753304180457519),(16,14161666199),(18,933918),(20,136903090692231),(21,704545),(24,129208120254578),(25,1008920128266493985),(26,8634008573885799587975),(27,1126024164207419506),(28,80821755969562),(29,9150517408498885935224),(30,136904164319346),(32,1581239),(33,1425454),(34,9150449853951027978262),(35,1491030),(36,19109802622433807865576990167013924910),(37,614088989948030818806362538136),(38,37222846517228018069547797502592417930),(39,66497856892333821424468114),(40,8264798949741574537249),(43,9224245841297908555949),(44,136354475245657),(46,1053874750545453078),(48,8191291231262745960587),(50,1013423725880680583),(53,15101321425),(54,524949145873950733104911097995),(55,37222907334743246209734124261012627488),(57,15100698736),(58,1035860352035971094),(60,71031291687266150269583386),(63,61057211016662830317445259),(64,1099004767009914994),(65,435807790716356108556700885127),(66,9224435015573344477323),(70,932345737978658880),(71,74960485185565617835221040),(72,842269347316768798),(73,8302025743846790660240),(74,128657760141427),(75,932345188691918881),(76,684600475513389088),(77,15101321329),(78,136901748514982),(79,12214255649),(80,100615582802034),(81,1121520014421336178),(82,1916975),(85,9150598484287764537398),(86,12953452577),(87,8670762443290964123663),(89,123704924070000),(90,15101321330),(91,37782510941170765541007391),(93,61964384938171274156474513),(95,8117288054694178029595),(96,1008892088638775327),(97,75567014369447801462866034),(100,4523440384085792431522199460110351),(103,1053900593431248928),(104,16644685944),(106,14161469587),(115,66498779238556251163148428),(116,105563317993505),(117,1099002568859394162),(122,75566350250608711869808815),(123,1008928922346332303),(124,68009715179163952547569809),(125,13825359902),(130,12215058583),(131,9224214309501433757843),(137,1008889883777048600),(140,8486434621845811880075),(141,6715173337014974275610),(143,105563585773601),(149,8671010148973494280327),(154,75566534713565090791415922),(158,869290946961080477),(162,12483526811),(163,68010268680582950104072349),(164,116561924391106),(166,15705047104),(167,8228090128972368904348),(168,1058442131310518414),(169,1040455770481967273),(171,15101321246),(172,1121523315976249390),(173,102816551944246),(174,6862706770953510510614),(175,581890458303198084178522620038),(177,4243161012903638130719),(179,69822624230189585816412306),(180,1103450635766685788),(181,619038331810635589948493840498),(184,123707273224246),(185,102816619552880),(187,684608720373817375),(191,6714907609245273161760),(201,85772108693537),(202,105563586494497),(203,1008892088638775326),(204,6899870499268431454238),(205,85771571437601),(206,123158188490785),(207,102264245796929),(208,123155504037921),(209,4746655842957007361353084870336603),(210,614074479148364676823773544473),(218,8191331766408306016398),(220,83019034189894),(221,1121520016837673154),(222,616565172479421914945693261938),(223,4543735174600477716932271952494728),(224,8264979067333490638880),(226,1116976274834137118),(227,1117015858930720855),(228,11327975890573912577096280152738643719470711111714),(229,552179897323437446788677681266),(230,873792345753075846),(231,1004408280489803840),(232,124804368777350),(233,1121515062189244466),(234,873791246241448070),(235,873793445264703622),(236,873797843311214726),(239,1049437680969285774),(241,8265006116423945207841),(242,1058448726970744856),(243,107214464712872),(245,1125998874433224818),(246,10847144907794660253702),(248,4612194975767178215456),(250,932345738648887327),(251,4612194975767178207264),(255,16846184635),(256,8523413684433464967302),(257,1121523312889241715),(258,1035927981128999046),(259,67703388065126991339446297),(261,3651259630811455218102576257654844),(262,1121525515335147634),(264,1121515067021910185),(265,1017936123883069554),(267,126454038536281),(269,842273746169585778),(270,932341891634372743),(274,8486322025807343861928),(276,1013423729169260689),(280,113812004331655),(281,837765199746654346),(282,1053937981860438154),(283,1035951069798907993),(284,1053944579064422538),(285,58035080966602086868066337),(286,98967590600794),(290,1013432524591038578),(294,544751652587908354480348020884),(295,15033172047),(296,100617058910266),(299,614065412020142039976609316895),(302,1116995523670302840),(303,56523960581052954961854497),(310,127005874454574),(311,581900131001112656965210071155),(312,517964540790104138),(313,932341341543014539),(314,123616834470152191827386402),(315,9150287690829002579996),(322,544988887064903712),(324,8486506679439849316431),(325,9224214310602019102867),(329,1425521),(330,11289920815357093109778),(333,100617462112370),(335,102816485367922),(337,71031291772820798623186975),(338,102816619585650),(339,100617327632498),(340,842269349196734606),(341,581901640830118012546023940122),(342,1013423728632209553),(343,837768498751094899),(345,837770147146129523),(346,8671005648673207345294),(348,9187582042779671871669),(351,9224430485583290384526),(354,75263934238194521875161121),(355,477896845173195353846318374943),(358,616552476728687643098093969430),(359,1015887),(364,1116976278525599832),(372,3210026235240525324313),(373,75263934305749616066535569),(377,105563586183201),(378,842259452384034928),(379,842266599142613106),(381,14564352155),(383,71031476240308272547283083),(387,41542168060196609206579949562474266655),(391,1008919576429928526),(394,1884250),(395,737327),(396,1116992773347090489),(397,71031291804397131225342067),(406,927847086555775009),(413,1008911879848075288),(417,1884190),(419,1040445325188653191),(420,67),(421,136347294523504),(422,15705358563),(425,56219662802537580096380953),(427,14794739153262386675778),(428,136352529449062),(430,8671005642625155195053),(431,9187537021624724111406),(433,1121515617918664857),(435,8670974130622171545768),(438,15772401778),(439,4243215057748501389391),(440,105563317551137),(442,98968060395688),(444,4464630012234143309846),(445,15100919922),(446,8302034746099048358041),(448,15101182066),(450,8486502186836680622214),(452,15101321263),(453,9224430507025914781835),(455,616562149279298550749392511120),(456,8523409194577598709928),(457,8154420253963618295958),(458,9150634518031109398676),(462,106113073422369),(463,436896998114123801),(465,121510599155912),(471,842259452384034902),(472,8228090129521117946003),(478,1058472918575865970),(483,1058470172212961421),(484,4612231007312976240665),(486,3579082731498452025370),(489,1116978477884399644),(490,14564114486),(495,105563586428961),(500,1121499123834855559),(501,1040434330542112918),(502,8265069170114511446097),(503,122059750924366),(506,1126034609567867034),(507,8523328109992760893555),(509,102262097829915),(511,123158390112289),(512,954878033860771985),(514,1008908581581832247),(515,1035907086716248113),(516,9150593969141519433760),(517,66498004475290311619412001),(519,75263934301253165546471581),(521,9187582042779671871602),(523,932341891634405515),(524,1035951072483262497),(525,69823805015482679726301350),(527,117112149532786),(528,14228807795),(530,14161166451),(531,128657894522976),(532,123314123386405015691821122),(534,14564352115),(536,8302034753245873905809),(537,75263934305757314929655965),(538,5755893100640588800028),(539,136355885293748),(542,8486020243944540659734),(545,12886401088),(546,8302034738949739716753),(548,128652525051920),(558,1008912431147597854),(559,6899906541266771706006),(561,136904701649097),(565,896269657999597593),(567,123157450194977),(568,37783396492986988374745143),(577,752167662586880050),(580,1917018),(581,6715051742027816812576),(583,810745251450986638),(587,842273747176325270),(588,15034196124),(589,55011437963718945912832032),(590,105565264421008),(594,8633913992245169733770),(599,4612203968122623287322),(600,927847088636035118),(601,71032620060046279755276403),(602,9150643533480057020530),(604,1058470170803527855),(611,98967590625448),(612,100616656593031),(613,129208120270962),(614,15705333875),(615,15436898419),(616,80273610948638),(617,100617461874802),(618,8523328107792261324935),(620,100617394946216),(621,6936818041063652671602),(622,128658297323616),(623,6862891404794270056479),(630,71032730835097308901007530),(631,7084387429021678559254),(635,128658297012282),(639,8228090128972100378763),(640,128108541313192),(641,136355079848104),(645,9150422813657874776121),(646,869290946961055897),(647,83015275634714),(650,864793392700456990),(654,129207784399023),(656,9224430497679730376874),(658,15101321294),(660,12483518599),(661,1013431425616593053),(662,98967590600816),(663,15906472108),(670,8523220017002620796958),(674,869290945887281182),(677,4169401058205087760416),(678,9150449851753615007760),(679,616562149832799962598647005329),(681,128655746277440),(682,1058472919313989746),(684,810744151738220686),(685,58639839069350577887559794),(686,810742502202146832),(687,134705409581170),(689,15705358426),(690,75567051222393106338218098),(692,1017936124017287282),(693,1126034061355532402),(697,4612231017210057252889),(698,999913480378474635),(699,737359),(700,1687599),(702,136905640812658),(705,134704402956403),(708,16712106073),(712,15705161775),(717,58639839069354975934070898),(718,16846250098),(719,16845856882),(728,14351864145614343323654),(729,544999333096251417),(730,12215058455),(731,14942159955973048975366),(732,4612230989720387510304),(733,619038028841328940492120096921),(736,824254950418817166),(737,1058472919582482546),(738,113262180548635),(739,9224430489429634793606),(740,8265010636517455102096),(744,3186995),(745,1040445325121503367),(746,105565398114368),(747,98967926169768),(748,7121289977152964534296),(749,9224493557421100908658),(750,75263934305752916883120273),(751,292766415130451997),(752,262473514573395310948597170186),(753,80273610948720),(754,8634076139426088837262),(756,8006404891980710993951),(757,436879402505289753),(758,15436726362),(759,1053922586415644778),(760,98967590600871),(761,842273747377684630),(762,1004405533187612826),(763,37783101309056312618262587),(764,1013430876330533009),(765,7158178974346951868550),(766,1004418178309595250),(767,9187473962985214705779),(771,8302030243050049241230),(772,136355079921832),(773,8264983614363827183646),(777,8671010165468115255410),(783,614085966046764493288317042720),(784,8228180197664971964550),(785,8486367044206531452959),(788,8302025738899793911961),(793,15436882143),(794,100066028355696),(803,75868618504422174554898547),(807,810745251450986635),(808,1058448728715903022),(811,96218610016391),(813,56826191963904516446953612),(816,7600896263636308459551),(817,837769589873172507),(818,9224389950988023382130),(823,1116998272918429726),(824,100059249369111),(828,8523238035801190350995),(831,126455515504777),(838,7158178972145177116786),(842,36574175444400187866800160),(846,1121523313359118511),(849,8707921671312779993227),(851,819735405792378934),(853,837749804301860922),(855,864771402066083904),(856,1126015367509876850),(857,927821796849270862),(858,123708011577501),(859,98967590600790),(861,80273610948698),(862,1008886590141939808),(864,3357699267020460384281),(865,819708464401399840),(867,1058470170803527819),(868,75566497644411818020651146),(869,62266394716852283456610330),(870,562985691509030944),(872,98967590600828),(873,11677876254),(874,136904701190259),(875,619007802780847642612710465567),(876,9224493548622994382962),(877,1058448728514551943),(878,71031550081329405268262944),(879,684600475043233822),(880,98416492470406),(881,977390528264626263),(882,75264303285683031262011567),(883,8633913992245639692430),(885,7600878292668978028559),(886,1121523315976560841),(887,8633941003393546067999),(888,702611022107893777),(889,15705358460),(894,819718360006320198),(897,4612122917624525316127),(908,8265145753853265944609),(912,616565172479349845807320129650),(913,129205704024239),(934,15704997946),(940,4464621008333423632416),(950,1103511113872875695),(953,15705317599),(954,15705358542),(955,1917134),(957,6715132805171774930966),(966,14899699826),(982,6715299453201663328343),(990,837769589873180694),(991,9150449853955188408377),(994,62569069307998209798430854),(995,1117015865776078881),(996,136903694655602),(997,819685370898931738),(1008,15033229408),(1010,122059683815566),(1012,67708037248197291483988110),(1013,1884334),(1016,409860003831472150),(1018,8670969627573977735313),(1019,1121530463406276722),(1021,1035930175721955355),(1022,79171347423262),(1023,15436726319),(1026,1121520564580032626),(1027,1116998272918880313),(1028,1058448728514674830),(1029,100617059221639),(1030,100617059246215),(1031,391843406298734618),(1033,3357699267022003896351),(1034,29319808824925078294028319),(1035,1058439924568932382),(1037,75564763627949240576204915),(1038,1917158),(1039,409860003831472142),(1042,648584874647511056),(1043,8302034746099316695182),(1044,562985691509096480),(1045,648580475258642513),(1046,1044962122311065775),(1047,9224489053819258683506),(1048,80273610948694),(1049,707150362641645626),(1050,80273610948732),(1051,8633778846318163386395),(1053,1040432131049119914),(1055,100065961238662),(1056,837748702038147104),(1057,1013430876330262673),(1058,1040432131183337622),(1059,1117015865104736310),(1061,9150593972441799458873),(1062,5755947150982540312606),(1065,846779546565165170),(1067,1687582),(1068,13825998912),(1069,9224218816400468443279),(1071,702611023852732438),(1072,102816619479154),(1073,1058448728581857446),(1074,9187482954240879911051),(1075,138003944398963),(1078,1916958),(1080,1058442131310518411),(1082,105562780344350),(1083,103916131229862),(1084,1884355),(1085,842273747377660018),(1086,137455598067826),(1087,1040432130981970062),(1088,544983388365709337),(1089,15436726302),(1090,102265050619931),(1091,66497856892333821558685842),(1092,842269348726947979),(1093,113262583988288),(1094,15503745190),(1095,6862751809152565862429),(1096,113256207982670),(1098,1098993770350174322),(1099,1121511768487010418),(1100,128108541452456),(1101,932347939015483531),(1102,8670987641972487217325),(1103,1917031),(1105,126455918198952),(1106,8671005664617468125323),(1110,67103389807893894464143502),(1111,1917102),(1113,136354878570616),(1114,128657894260832),(1115,15033663581),(1116,1126029113016426669),(1117,15906513068),(1119,4612231017210057261081),(1121,873798942822842502),(1122,62569069307998211073687698),(1123,544999332425170969),(1124,517946946456313882),(1125,4612194984015327404091),(1126,563013732679901276),(1127,563009333223710749),(1128,127005875388462),(1129,1013431976446238880),(1130,136347294523422),(1131,12482895930),(1133,563013731203112989),(1135,1687638),(1136,544983387358937113),(1137,8633913992795529773222),(1139,581901641568037319497951158406),(1140,5608247097605243535384),(1141,8523413684425008275478),(1142,977344347165614102),(1144,544999332425162777),(1145,1121523314097250473),(1146,1126029114626760843),(1147,9224430507025579278504),(1149,15436611648),(1151,7158160958848662446218),(1152,252231819058208793),(1153,517946396499173398),(1154,1044962122311000233),(1155,103915594293390),(1156,96218677321870),(1157,100061598179351),(1158,1117005965138223182),(1159,8006706630953030377498),(1161,15436054641),(1163,837770147750289523),(1166,15705309280),(1167,4280162589091381600311),(1169,1884284),(1170,1126002723126591515),(1171,396364601266192399),(1172,127005875372207),(1173,842273747041992818),(1174,8264983604474263158880),(1175,1035927976699158551),(1176,1523798),(1179,102816619348082),(1180,1040433780786274419),(1181,292766414593564689),(1182,106114214764689),(1184,85214298890262),(1185,391830761847865369),(1187,100617461899411),(1188,4612095881731566354463),(1189,127005875372078),(1190,517964540790104090),(1191,1126024162059640946),(1193,436896997308817433),(1195,914281307998478367),(1196,1126007121710071922),(1197,391858252256043039),(1198,265729972281516054),(1199,75564800543959236167942259),(1201,15436562490),(1202,137455329632370),(1203,1884207),(1204,1103481976277581939),(1205,8633778867209890963487),(1207,414381199000559647),(1210,8670811983992417558643),(1212,106115422724249),(1214,562999985160208413),(1215,409845160357371926),(1217,8264961050187745640480),(1218,15705358422),(1219,1058473471284396146),(1220,563003285842886688),(1221,3357699264821437128733),(1222,106114214789265),(1223,136904768397426),(1225,123708011675801),(1226,75564763627946491797192819),(1227,9224241334399343607922),(1228,1058472916428152946),(1229,878307490922766367),(1231,581890458266250536891381235826),(1232,517963990832963606),(1233,15705358366),(1234,1103484175300837491),(1236,136904701575337),(1237,8523197499000792277015),(1238,83571206004825),(1239,4464548965035184226333),(1240,66497856892333821558620298),(1241,7084391982655930638369),(1242,504456490687070240),(1243,8523404690978776735808),(1244,1053928081825996833),(1246,128108541313191),(1247,581901641531112301753147728010),(1248,1008901980016009241),(1249,8634085116383270240345),(1252,15033147422),(1253,4612194978517701885969),(1254,119303521927200),(1255,126458871267424),(1256,292764215570325529),(1259,12282380423),(1261,391843957598208031),(1262,13825916982),(1263,544988885588344857),(1264,127005875159175),(1266,85769423691809),(1267,15436726396),(1268,869298643206905946),(1272,391843406298734606),(1274,562999986703556637),(1275,4317056077788824887322),(1277,1425487),(1278,824191721117270039),(1281,436899197540114461),(1282,544983389170819097),(1284,1058448728514699406),(1285,824242854582894678),(1286,1126029114627301578),(1288,7158129430352400441490),(1294,123155772473377),(1295,837699769408413722),(1296,75566534537898308856643616),(1297,698105774689484831),(1300,127005875314838),(1301,9039909001651069100186),(1302,8264961052936457420826),(1305,4243161012903637934105),(1306,15772401851),(1307,37783396492999086157029405),(1308,127008761258150),(1312,1058470170937868475),(1313,83015275634702),(1316,1058448728716075162),(1319,85769423413275),(1323,136903694917813),(1327,4612231007314720849945),(1328,113809051148334),(1330,127005875183751),(1334,9224214307853508649130),(1347,69822624243666292723646496),(1348,837731105489805334),(1352,1126002723327918234),(1353,819754099772031030),(1354,8634076139426088599690),(1355,508960090112647185),(1358,12214689846),(1359,15704965174),(1360,15101321390),(1361,12214657078),(1363,106114617442449),(1364,8191286724913870004363),(1365,67703388065126992882958367),(1366,105562780860449),(1367,14564352146),(1369,619041052557898095505270194318),(1370,4243165518152532975647),(1372,851283145185796126),(1373,1126029113016328365),(1374,15436529718),(1375,8670969627573507973259),(1383,7083941572660381016096),(1384,1126003273486385299),(1385,37783396492986990186684471),(1387,9187523502575880781906),(1389,873796744135131270),(1393,127005875363990),(1394,91812912316438),(1396,105562780680225),(1397,7969700589106730524817),(1399,15906611372),(1400,1687726),(1403,265742616665235481),(1405,8744666513181148037259),(1407,127008760782983),(1410,128657693171850),(1411,576949579732901759349121204358),(1414,1121523315976298665),(1415,355810211233259542),(1416,3209999211442194341917),(1417,123158188392481),(1419,37783396492999085485940824),(1423,12482723887),(1427,98967590600734),(1428,837768498281513018),(1429,123158188458017),(1430,4612231017210325721117),(1432,56826413423925238221193362),(1433,292766414526480414),(1434,123155503775833),(1439,136904701575369),(1442,1040455772562309254),(1445,6862977020473640075402),(1446,9224214306203972616334),(1447,1884366),(1449,102262903136283),(1450,1008908581582118970),(1451,8670987641421523443850),(1452,9187577554024525258919),(1454,123155503587375),(1456,9261369030620455633052),(1459,106115422920864),(1464,1425515),(1467,999912929817378960),(1472,1062978720112394410),(1473,136354475475033),(1475,136905574105255),(1480,6862625694617493258272),(1483,563003285641371677),(1484,106114617516192),(1487,117112015798416),(1488,436899197137412125),(1490,134702456807590),(1491,1053965468308422745),(1496,129208119345182),(1497,15436873824),(1498,128104850071694),(1505,562982392370028573),(1507,136354877866097),(1510,106115020071065),(1512,15704719384),(1514,37782289463144991374442527),(1515,96768768458791),(1518,12282093703),(1522,67103057766469776668508186),(1525,1117019716348870822),(1534,1126029114626900138),(1536,1116991675178483832),(1539,66528306159702),(1540,16644882552),(1541,85772310077578),(1543,70729835225346106966786186),(1549,4612203982418153283610),(1550,4612203982418153299997),(1553,124806650757288),(1554,9150625516330956480680),(1558,106115422871725),(1560,869298093920968871),(1561,106115489980585),(1562,9224286370945775779996),(1565,15772180667),(1566,1121499123834839212),(1567,4612194984015260254237),(1571,7084067686645966045206),(1578,4464630029828476837910),(1579,7083837987118360289294),(1580,16711819465),(1584,9224214307853374431371),(1585,824254950485975175),(1587,8228090126223656927371),(1588,1004405533523132563),(1590,1126029114626941098),(1591,127005875388591),(1598,385054),(1599,1425438),(1600,1040437628540108969),(1603,544988887400505376),(1604,127001244287006),(1605,8671010152272834715817),(1607,810742502202212376),(1608,1053941280395296874),(1609,100617059377302),(1611,9224218816400804126867),(1612,702593979610554390),(1619,1008905284121591904),(1621,837755294745616406),(1622,102264782405655),(1623,100065758928919),(1624,1008919579114192929),(1629,391843957598109727),(1631,16644915320),(1632,292766964819157017),(1633,1022380894805778519),(1636,74054934573054055740252334),(1637,517967839324987442),(1638,554661217604986372478236524689),(1639,4243192539750297198647),(1643,1035911484024561697),(1648,56523075042764573104979992),(1651,4685689757393031021134186086137887),(1653,123315045737123898500644930),(1654,1126029114626900011),(1656,837770148085809267),(1657,1040455772629491847),(1659,9150625516330419536014),(1664,1058442681200550027),(1669,136905574064281),(1671,4464630033127280664598),(1672,1040455771018895529),(1673,1013428677307007121),(1676,136354475147353),(1677,1117015865373171770),(1679,4612194960923368480800),(1690,1121523857074389024),(1691,3357663238224448061471),(1694,9224430480085597937803),(1695,15101321302),(1697,544971293066715168),(1701,136347495702621),(1703,3579078225698190778397),(1704,6973711533059362496566),(1706,8670902071379067289734),(1711,837753100084912186),(1712,8228094636420488208523),(1714,7084207325725359611937),(1715,1008892084948238368),(1719,1040455771689918624),(1721,15704752156),(1722,8523413688831578595462),(1724,837755294745616398),(1727,619026846056118565188234576006),(1730,873798944970449034),(1732,579403090403642558215566393375),(1733,15034073184),(1736,436899193714614294),(1740,8264979067331275907094),(1742,83572548124705),(1743,74961924229789240857280646),(1744,126453636219014),(1750,61579161247777),(1755,581900129672843494267743715462),(1756,8634085138372831223839),(1757,1035933474257379361),(1761,128658297061440),(1762,4543794599349140874029354768793736),(1764,37783396492990288990052411),(1766,126457663143994),(1767,7969700589106730533009),(1774,9150404799259365212192),(1776,4243142982560129671193),(1781,123158187950113),(1782,1053965470992777249),(1785,69823804902845401920643094),(1788,128656686448704),(1790,126457663193152),(1791,67706967116343191293632608),(1794,1121515067424448672),(1795,1022423230030520473),(1799,8264573740617845440534),(1804,1008911882129981473),(1805,1022419930287661190),(1806,67706930290402990635401249),(1809,7158178969948368552070),(1819,96768432914478),(1823,116004383023126),(1825,1121530462735163553),(1830,1121515066753458342),(1831,78617229123606),(1836,10201784459),(1845,1040455772025577647),(1847,4243188036150669828125),(1851,475423984568077760959764234271),(1853,4243142982560129671199),(1854,56219330774680893146193975),(1855,837732760126152755),(1857,4243043903368260165654),(1860,67706930267882239759450143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577891 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5a034c3490b6d 0xd242d840778692 0x1f61a48cea80f7 0x24aa05ec3490851) (w 0x293c03c41218436 0x36b43a040798d36 0x178a0d9c7ab02c3 0xb9c498421b8112)) (q (w 0xa8602085d4850f 0x7216ac3af1261 0x167c4cb401d8082 0xcae02089b685db) (w 0xafa060c0c1032d 0x167c01b41978b42 0xafe2d08a20806f 0xc6a09ac5ad0269))) (q (q (w 0x2c12f431b83c2 0xcc62bb876e84bf 0x22bc02080790e81 0xc941f5434982e6) (w 0x22bc1a482f502be 0x57e11881730ec6 0xd263f588a51039 0xa321abc3f90c1d)) (q (w 0x6521b4c041122e 0x5f40ce83df01f2 0xe1e4078a9e81f3 0x2a7a1cbc17510d9) (w 0xe5c1cdc86d01fa 0x14c433a4397808e 0xea64d08030874b 0x1f2436c80d5155d)))) (q (q (q (w 0x22443f84ce81ab 0xae21d5c22f0716 0xd8c15cc595167e 0xece1358338875f) (w 0x20340768c550c99 0xe0402187db13c2 0x24c424f85790a6a 0x14942bb86330a4a)) (q (w 0x9140d58124876b 0xb5c40689a50cfe 0x342c080846713ae 0xed4002804114ca) (w 0x127c3ff8042824b 0xb5e40589e1048b 0x221c205885f0e35 0x112c25682b71342))) (q (q (w 0x2e9472689d71c86 0x2d2c0ef803110ee 0x1042798aa1094a 0x24c429480050006) (w 0x3b409283b517ba 0xede16b802d005e 0x221c2058cab1105 0x390c4eb84ad056e)) (q (w 0x10443b8ba51c9a 0xed4294849f000a 0x245c05a4125824a 0xc5a58125000e) (w 0x91401680ed17ba 0x942016c2d7076e 0xe2402185250a6a 0xb6016812585ce))))) (q (q (q (q (w 0xdb2013c0271015 0x1b344f34245805a 0x16bc3238dcc85af 0x6921dac02d0052) (w 0x18e439683b50a16 0x99a0d2c93103f2 0xece0fc80270766 0xa42d7864705ad)) (q (w 0xb943f142d7805a 0xecc16b86cd0ca6 0x202c0808269034a 0x9c404826704d6) (w 0x23425841a583f2 0xc02081a5011b 0x2320d2c253000a 0xe00280030082))) (q (q (w 0xc42b853502ed 0x3a44138041065a 0x94c0168041034a 0x9c4058101005e) (w 0x11143264003848a 0x2ab40c881890f56 0x1d0434d876313ca 0x7cc1178262800b)) (q (w 0x1c241fd87ca804f 0x2c1578c6f005f 0xa04556869b03ba 0x7cc0138215130e) (w 0x5cc02a8994811b 0x261c04685a11012 0x2c0f98027042a 0x279403c4027845e)))) (q (q (q (w 0x5cc1de89950282 0x1d04117800b0b42 0x2aec03f828c80ab 0xfec50f407f845e) (w 0xfec4648726811b 0x4e423e89f682ef 0x174403d8077052a 0x10ac06c85bd0b7e)) (q (w 0x43c1c180190172 0xb24158818b0222 0x3bc48085b30b1a 0x2a9c0d0401988b6) (w 0x42c251817d1656 0x178a03bc18b18fe 0x1a6a03dc6b30a6a 0x157205cc627031e))) (q (q (w 0x63c5e6813d1732 0x10c25181a102fa 0x10c2a280b90a6e 0x128c0d080b90a6e) (w 0xca4193855c8173 0x2e605c819a81b3 0x3be2628ccf0995 0x42e25180b91625)) (q (w 0x43e35081910e8d 0x1aca088c22d0401 0x17bc13087e50a76 0x16b42ce820109ea) (w 0x7341a781d112b2 0xb2c07e868a8317 0x63e0e6829103d2 0x7440c7834f09e9)))))) (q (q (q (q (q (w 0x1aac353818b039a 0x26c20c7c9310586 0x25bc0be899b08f6 0x20c420a868b17aa) (w 0x90c12086bb106a 0x39ac35780430466 0x7440c786f90082 0x63e35581cd069e)) (q (w 0x39ac11c85c30465 0xd3c0e8818f0316 0x2dc20c5c1cd06a2 0x17bc0e8834f1cd6) (w 0x63e0e6818b044e 0x39ac0c78a410469 0xd6c1a8834f03a2 0x1d8a0c7c18b039a))) (q (q (w 0x4442f781a58a62 0x62c0e6834f03a2 0x3f46874111831e 0x4460888da0831f) (w 0x73648685350695 0x442100ce7f0e11 0x2b8c02142278026 0x4ec1e687308467)) (q (w 0xb3c3bf42358626 0x11fc16788908473 0x91c18442418662 0xcfa121c5ad047e) (w 0x99a122c8c9061a 0x4ec3884261891e 0x9ec58942958e6a 0x20c00342af84fa)))) (q (q (q (w 0x2c4c6b2823b0cae 0x8ee000817d033a 0xabc0cd82c70a89 0x38c0a442b18506) (w 0x2e6415880ac858f 0x9da056c00102fa 0x2e6406c4277965a 0xac61e9867c81b3)) (q (w 0x10c16bc08702a1 0x1c00680508613 0x1462ce80c2801b 0x1ec2061c4a50085) (w 0x10041f2410f821e 0x540c686ae865b 0x634312433f89a2 0x21c021434b9912))) (q (q (w 0x14d4039807a869f 0x384191816486b7 0x15340c6866e8707 0xed62518dec8767) (w 0xc9c194898d1921 0x22ba194c3b502fa 0xca40be833d0506 0x42e4dc810b076a)) (q (w 0x204c39240cf819e 0x42c4bc8d888653 0x1a6402087070f12 0x42c3cd83290f36) (w 0x1a6402087070f12 0x111c1bf84aa8653 0x1f6246807d017a 0x33a00dc01b0595))))) (q (q (q (q (w 0x2f619484a3174e 0x1e4a067c36b1101 0x19ac39a87a3172e 0x10c16b8ba6867b) (w 0xfb430085370a62 0x191216bc64507f2 0x26b4322437f8952 0xede43285fa876b)) (q (w 0x16b415e8d7f1991 0x13fc67085f48773 0x26f404e43bb991e 0xd841dd82030b32) (w 0x27d431783b90b06 0x25bc6af83b70b2a 0x18f45c1844b0052 0x10541da864508fe))) (q (q (w 0x128431886430c82 0xeee2c48b8286c3 0xdfc64782d71669 0x357c09483bb1456) (w 0x5d4097862f0fe2 0x16d41da864508fe 0xb5e318864306c2 0x1a8c02189750099)) (q (w 0x2cd44e1852f0a6e 0x10fc1b285710942 0xeec51585830876 0x5d4094812f0c5e) (w 0x11fc2da87f11abe 0x19143188643076a 0x13616b81db06c2 0x1b541908c330fd5)))) (q (q (q (w 0x4bc31782d7009a 0x2e0c3f881751abe 0x16d431886430c8a 0xe7419d404d86c2) (w 0x136322804d05af 0xc3c19dc1bd0085 0x68c59a85350a6e 0x16b43e4821703d6)) (q (w 0xed432286430896 0x85e5c1804d007a 0x19041b0c8130c61 0x85e32182170c6e) (w 0x16542b881e51385 0x191423f82171abe 0x2e0c2258643076a 0x2d74021404d809a))) (q (q (w 0x85e02b804283cb 0x13632282d70099 0xfa414b83b90b29 0xed610f804286ff) (w 0x11a16bc2d70c89 0xdfe3a7893106fe 0x6841a282831381 0x1a4c103871c8773)) (q (w 0x25042fa42078f06 0x381438c8ca68777 0x133c47b8984877f 0x302c483867907b6) (w 0x87c63083050286 0x17d446f80470b5a 0xb540f289310d6e 0x237c01483b70bea))))))) (q (q (q (q (q (q (w 0x1d3c1bf82110d6e 0x112c22a80471262 0x2cd20f2c04d1706 0x27040fd82370a66) (w 0x1345c1844b1c9a 0x2cac3f8437f8f06 0xee21e0c69301e2 0x1e4c1e08e0f02fa)) (q (w 0x1e0c026869301e2 0xedc1dd43b983ca 0xdfc0148b2b194e 0x2e0c22580410422) (w 0x1a4c07884a10eae 0xee438e8783009a 0xa8c5d3404d83ca 0x1eac29b85310086))) (q (q (w 0x13438086930f06 0x1360f283b90e3a 0x2cac0608b67077d 0xee438e804d02fa) (w 0x1365c1844b03ca 0x79618785351669 0x247413d81bd06b9 0x112c3e48b828423)) (q (w 0x6f411b430f809a 0x14c42998043174e 0x7940268b830a6e 0x16b418781eb166a) (w 0x1360268b83007a 0x3420f2c50f15c5 0x14d43264237893e 0x8dc22c830f8c7e)))) (q (q (q (w 0xdfe0268d3f093e 0xee62d683f50b29 0x1321ddc8f30085 0x1b0438b43bf9a7e) (w 0x14d41fd89428783 0xcc424f83c10787 0x5cc02143c1893e 0xf021e2c5350a86)) (q (w 0xefc0268157024a 0xf0c2e286ca824b 0x1db42ca43c1893e 0xf363bb8af10787) (w 0x13ec1b3831b0c69 0xa242cc849f0eee 0x215c1e083cd0a6a 0x127c1bf83bf024a))) (q (q (w 0x134292844b009a 0x496026849f061e 0x1d02068c45901a1 0x34442b81890bfe) (w 0x5f4261802b093e 0x26c225806b024a 0x11ec55a40d1809a 0x26c068864c824b)) (q (w 0xa8c02140d1809a 0x2d40264289961e 0x301c2c5404d81a2 0x1e3c020873305ca) (w 0xc3e02682d881a3 0x268218dc4ef0d0d 0x22fc3d14367809a 0x311c172836706ff))))) (q (q (q (q (w 0xc3c02680d10082 0xb9446a858a877f 0x1041df80f10d0e 0x346187804d01a2) (w 0x16d402382e30ef5 0xa5614a89428783 0xf3636787c30031 0x16d41e08c5506fd)) (q (w 0xc3c0688047009a 0x3c4020804481a3 0x15c444a40458d3e 0x24dc18685a90042) (w 0x8c42cd87e31a96 0x3c46c8867b008a 0x1d9c3c784a10d3e 0xa5434340458f42))) (q (q (w 0x1cb214ac9310082 0xf24350430f94be 0xc3e18787f10783 0x24c407883c11959) (w 0x3440228295061e 0x1c6c41487a2861f 0x11414a82e5061e 0x104444a430f81a2)) (q (w 0x162c23a83c18ae2 0x277a097c481025e 0x4bc334859b061a 0x1ccc3c0868f05ca) (w 0x4be01b83550082 0xb9450283c1118d 0xc342cd86548783 0xf0435089df172e)))) (q (q (q (w 0x8c4097803706aa 0x8b46e1412f8942 0x73c19580430242 0x104187812f003a) (w 0x7602680d1008a 0x81a022c3c10d25 0x1e0c0688045003a 0x10400e87370f5e)) (q (w 0x37ca00ec0411656 0x11607984cb08d6 0x1a7a090c4cb11d5 0x1cac079812f8fe2) (w 0x81e02387a10e1a 0x1a140a5c14b0031 0x1bd4354871f080a 0x1bfc174871a8463))) (q (q (w 0xc3e17187bc85d3 0x22041e4c4e311c1 0x8c43f88bb10d2e 0xf4602387bd061e) (w 0xdac09083c90f31 0xc3c3de83d112a6 0x34410380470b6a 0x4bc3954207803a)) (q (w 0x1fc44e4412f8f42 0x129c244830f0462 0x7402685b5025e 0x954021412f840e) (w 0x1c346ee86dd0592 0x1c3a103c3190ece 0x62118c6ff14be 0x15046c887b30d7e)))))) (q (q (q (q (q (w 0xafc00cc0430da6 0x11c4a9836b0242 0x1044358425585ce 0x276c147839f0b66) (w 0x81c11882550d22 0x11c06885ad0b6a 0x81e00e8319025e 0x150c26581350085)) (q (w 0xafe265813484ab 0x3774164826b17ad 0x1c343ea8b7104ba 0x8c412ec5b50632) (w 0x8c600e812f040e 0x11fc24083cd0d41 0xc3e25382e70593 0xc3c3488941060d))) (q (q (w 0x16b42da825d0462 0xc640978047009a 0x1a32103c207003a 0xddc1eb80510d8e) (w 0x14626581210426 0x122a118c9890fc5 0x1a1a12ec01d009a 0x1ab439c81cf0296)) (q (w 0x386c2e4414b85c6 0x21c0f5899f04fe 0xad402b82ed0116 0x46409a822d0296) (w 0x16b425080190e46 0xb8c02380f305ce 0xb8c4a9836b0242 0x134118825d01e6)))) (q (q (q (w 0x4bc00e804701a2 0xb242534019840e 0x6454f8cbf05c6 0x4bc173801d009a) (w 0x34402283148033 0x7437f87a1008e 0x48200cc0190912 0x383c38e4045819e)) (q (w 0x11c38080f30f26 0x273c12a8770819f 0x4840288bb28243 0x33c48e87010eae) (w 0x1ebc38082e301e6 0x7402380d10032 0x14619284da8033 0x1e9a03bc0770031))) (q (q (w 0xb8c07987e1008a 0x6404f80770f5e 0x2474068801d008e 0x307432e401980ee) (w 0x5c437f86830e1e 0x1164d0837e803b 0x1a8434381c5117d 0x7402083bf01e2)) (q (w 0x13400c8d3f05b2 0x1bec29f8704803b 0x249c2e24077893e 0x3ec1e0894302f2) (w 0x13403b80411bfa 0x3ea03bc031093e 0xc4459807701e2 0x6469f849f003a))))) (q (q (q (q (w 0xb641718044803b 0x6469f801d01e6 0xf3c4404045809a 0x250c0bc82a30b8a) (w 0x127c07d87ff0086 0xc4459803101e6 0x127c69f801d008a 0x8dc00c401d8032)) (q (w 0x1d1c0c486a0808b 0x315408688be80ef 0xac020837100ee 0x7344784077808a) (w 0x127c0228077013e 0x741c0802b0032 0x643b98019093e 0x190c02688e88033))) (q (q (w 0x19140898019003b 0x1922022c0190c76 0x190c03bc53f0752 0x192457189fa819f) (w 0x64320804d06de 0xc429f864881a3 0x33c07685b501a2 0x190c022849f0c7e)) (q (w 0x11600c8641009a 0x1342da80770941 0xf2c02280410c82 0x1eb203bc0190c86) (w 0x1043218641009a 0x18e2067c019008a 0x176418683210dae 0x33c4c4817d0342)))) (q (q (q (w 0x190c3188d4f0c5e 0x1dc31f849f0c8a 0x11402086370ca6 0x64320804d0b5a) (w 0x19a200cc01917a2 0xedc2fa82d5172e 0x13424f80290f06 0x1d3c49880470032)) (q (w 0x16b406a40458f22 0x5240b5855480ef 0xd441d083a707ae 0x16b426585c30dda) (w 0x8fc63140cf8052 0x24a463780cd0206 0x268438d40d195c6 0x2b8c3708c6e81ab))) (q (q (w 0x1f745ea831681e7 0x3cc02180fb8a6e 0x35403a80190052 0x3c42508295009a) (w 0x1984445410d9262 0x26842f641138086 0x127c016811301e6 0x24c4078804d021a)) (q (w 0x1e6c0d187d6821b 0x33c0688b71116a 0xf42d6807703d6 0xc52067c4a10032) (w 0x24c406789630d82 0x1c6a067c10d016a 0x28cc39a86ff1d06 0x2e4438e410d81e2)))))))) (q (q (q (q (q (q (q (w 0xba449880f10fe2 0x24c406780f10636 0x33c08680b5009a 0xa4a067c04d1262) (w 0x4363a68727037a 0x44e37683a10825 0x14dc1d880790d91 0x10c3108e590196)) (q (w 0x16b414b80f307d6 0x117a079c0190052 0x3cc10180110206 0x40a079c0190052) (w 0x4be2d681218516 0x344021853702bd 0xa419580f3025e 0x20c2068c0190942))) (q (q (w 0x10c116838b18d2 0x16b44c287870a82 0x26842b140f38052 0x40c0658db70297) (w 0x13414b82d31cb2 0x133c00c84a10052 0x2740f784d88197 0x128426780f30196)) (q (w 0x150421e40cb8032 0x3c406581038086 0x128400c804d01e6 0x1cca065c0d1099e) (w 0x28cc18a4045808a 0x128406880cb008a 0x2bc2022c0cf009a 0x6461e849f18de)))) (q (q (q (w 0x2d5c72c82d28197 0x133c3ba87ff0086 0x127c00c8c3d0196 0x1d2c1db82d28197) (w 0xb406583c5025e 0x33c00c8045093e 0xf0c15183d4808b 0x11402380cf0032)) (q (w 0x10e414e80d68197 0x206c088842d08da 0x642d68a910772 0x32c26686ed1282) (w 0x1140828caf0032 0x34625080cf07ee 0x2422078cc230a39 0x8b407888f307ba))) (q (q (w 0x2c34519823c81e3 0x13406880f1099a 0x11402380cf0032 0x28cc18b40d18942) (w 0x34402180f3808e 0x52a068c045009a 0x32bc023804d0196 0x28242ac40cb808a)) (q (w 0x158a097c4b907b6 0x134065812f1466 0x12840228047019e 0x34408180d1099e) (w 0x1146578047009a 0x257c72789068197 0x78465785ad043e 0x10c02680f281a3))))) (q (q (q (q (w 0x11406780cb01a2 0x13451983308197 0x127c02280d1808e 0x4840f540458196) (w 0xa9403b8029108a 0x32e00c803d0b5a 0x640268e3f112d 0x29b2079ccaf008e)) (q (w 0x16b463382630d1a 0x250426d4103843e 0xc946b38e888243 0x3cc0f58121061a) (w 0x1342d680cb195e 0x64022803d019e 0x26d43d540cb8942 0x32c0218537062e))) (q (q (w 0x359c5d940cb809a 0xdc01483550396 0x128400c803d009a 0x292417d83c28243) (w 0xa7c44b8805069a 0x90c511815a8297 0x52c0f5821f044a 0x33c2d68121008e)) (q (w 0x32c00c8045007a 0x11405a80cb0fd6 0x32e4e484a6808b 0x215c026849f0d26) (w 0x33e5958045808a 0x26c3a0818902ad 0x1fda022c045019e 0x11a067c5c30226)))) (q (q (q (w 0x11402085b506ce 0x6b454b861a8227 0x2bdc33589e90682 0x48602086ff0f26) (w 0xc1456884e71189 0x8b4372851d063a 0x1e7409080430e36 0x1342d68489062e)) (q (w 0x1a4400c86d50942 0x48602281130ea6 0x9ec02b82cd01a9 0x48411e83170086) (w 0x1b5408986910ea6 0x11c00c804d0b5a 0x44e02280410b6a 0x3cc29883fb0bd5))) (q (q (w 0xf54012891d017a 0x10400c87c9041a 0x432079c113008a 0x1042da80190fe2) (w 0x2f43d441218942 0x132c61d80ce8297 0x2f429889b4819f 0x13406788af0422)) (q (w 0x9205ec0410032 0x3cc0f580bd0242 0xf425080450b5a 0x122205ec0190226) (w 0xc5c19d40cf841a 0x2f406781eb0912 0x16b42508113007a 0x2a2434d40bd8032)))))) (q (q (q (q (q (w 0x10c299889f0a3a 0x1342da843d0a82 0x1142678041008e 0x22644c7404d817a) (w 0x64079c03d0f92 0x88c13d82248227 0x486020881d0fd6 0x16b401e811303d6)) (q (w 0x13405e80450032 0x11402080d08033 0x64026c157093e 0x6600c849f0702) (w 0x68438c893d1bfd 0x5f4022839d0182 0x2d402680198032 0x7432240198032))) (q (q (w 0x7600c82d70032 0x6400e809b0c99 0x4a406486ea8033 0x8b40ba81790512) (w 0x7b403485cc803b 0xee45a68558808b 0xccc024404d8b5a 0xeac47f40499206)) (q (w 0x99c5f585d7099a 0x16b40fd887f0b82 0x11a034c0870032 0x9d4366401d803a) (w 0x24c450585f2817b 0x17ec49240c18032 0x33c41fb822d0556 0x22342d683ab11fe)))) (q (q (q (w 0x32600c800103f6 0x22244988d1b01a9 0x175c57188ff01da 0x106c10a83dd10fe) (w 0x324266882d1cd6 0x6400081fb111a 0x346c0b186f48193 0x1b0a068c0470e36)) (q (w 0xec22981138546 0x6400080d1045a 0x57e25080c9008e 0x68637a80fd01a9) (w 0x2504083897f0cf5 0xec10f8e231802 0x71c22980fd0ece 0x6400085ad108e))) (q (q (w 0x41c08841a3808e 0x206c25388b71522 0x6400081750252 0x14c43ea41cb8b5a) (w 0x17c20f6cd1908a6 0x33dc09481f3169a 0x5e40e5807102ea 0x33cc068839b03da)) (q (w 0x324023815f099a 0x128400c80010b5a 0x223447380188193 0x1b3402c40d183f6) (w 0x344266841b04d6 0x440681fb0656 0x6e457140598032 0x3442668e6b06d6))))) (q (q (q (q (w 0x57e00c880d050e 0x57a0dcc9391849 0x16600c800100b2 0xa1c4238813038d) (w 0x72e2dc87a282bf 0x3f44d087a10e6a 0x1640af86c3050e 0x1e7202cc4a10192)) (q (w 0x268424440c98d2a 0x3420f6c1ed0736 0x34600c8001101a 0x175c47f822b0381) (w 0xf741358d1110fe 0x3442668e6b0836 0x1d5c00c800103f6 0x1c740af89a081a3))) (q (q (w 0x1e4c00c80010546 0x24743c1870101fa 0x128402c873701a2 0x3934476848880b3) (w 0x223447380ed1262 0x2994571809d19e2 0x11ca068c01903f6 0xeb40ba81390bc2)) (q (w 0x6439683af08fe 0x2b5a0afc71f0e2a 0x2aea0e0c4c509ce 0x16b4131826907b6) (w 0x31b427642038446 0x88c10181c1040f 0x105407e815f1652 0xf2c2d6871b0dea)))) (q (q (q (w 0x11c228844d0a0a 0x241a0afc44b1352 0x84645c81c187b6 0x8b41e1895f01e2) (w 0x3c62d6844b02be 0x11c07881130341 0x70425940f181a2 0xa8c380411392be)) (q (w 0x34402380f10e3a 0x6400084a100b2 0x1c3c23f81f681e3 0x1054381870e82bf) (w 0x68606880470dfe 0xb7436681c9066d 0x1e54481804905b6 0xa4440987350d72))) (q (q (w 0x138412981a101fa 0x141406880470b0e 0x68640987008093 0x11c07880490f26) (w 0x4250805901a2 0x25041dc40498032 0xc9441b817481e3 0x3c4648821f12be)) (q (w 0x31c6e240f18b5a 0x17d401f8325019a 0x178c2968087192e 0x250440d83b9009a) (w 0x16b43a680f10a62 0x13345868cf30dda 0x11c0248a9f01fa 0x4250805901a2))))))) (q (q (q (q (q (q (w 0x2a7c07e88ed0032 0x16406880470092 0x122400c80010942 0x204c244404d8092) (w 0x11c078ca9f019b 0x344024804d0383 0x128400c800100b2 0x13609f81068093)) (q (w 0x1a7c22989890d41 0x12434786910d26 0xf0c0898b2680b3 0x94c40b85ad1352) (w 0x32a068c6850d3a 0x6400080d10896 0x299447340cb8d26 0x1a82083c01901a3))) (q (q (w 0x1a6c34389c903ee 0x128402480590196 0x65a024c04910da 0x4ac25080871c3a) (w 0x2c4c0ce80190002 0x14d40d940598092 0x33b417840cb9962 0x4ec1488557098a)) (q (w 0x37ac0a88097082a 0x38640658087020e 0x6400085ad00b2 0x1241ff8b130056) (w 0x44e29881b280b3 0x12402c812b9bda 0x13142418cf680b3 0x1a404b8291199e)))) (q (q (q (w 0x182c70c83ff0f8e 0x6400080870d0e 0x16425086911626 0xaa034c0490056) (w 0x640838097199e 0x283405f82ee812f 0xc4c1d083c70432 0x38408783af17fa)) (q (w 0x25c2628b0d0ab2 0x21c348815100d2 0x6740be85ad0942 0x182c70c83ff1626) (w 0x6400080590d0e 0x12602c886d0092 0x2e4202cc0c1008d 0x25e38d80699a36))) (q (q (w 0x1054381813b0235 0xd440888522817f 0x3062d680090026 0x41e2d68223040d) (w 0x245c47b83db0ab1 0x30400c88ff025e 0x3462060c5ad0716 0x1a6a088c453178e)) (q (w 0x4be343866f0a96 0x268449780fd1545 0x152a088c111025e 0x1e843ce86ff05c2) (w 0x1640888735038e 0x41c06085ad0716 0x402484cf0942 0x30405f41118032))))) (q (q (q (q (w 0x12841c5810700b2 0x42d68049099e 0xa440e940bf8032 0x105406080bf0d06) (w 0x12841c5810700b2 0x42d68049099e 0x58c1a140bf8032 0x258c05f844b07aa)) (q (w 0x3042d6838b00b2 0x12426784a1020e 0xc5408880190002 0x14740248bb30092) (w 0x12426780190002 0x3f429c870680b3 0x1c9205fc9a3125e 0x1e6c383873f102a))) (q (q (w 0x12402c881c8183 0x36ec299816080b3 0x1245d980590092 0x2cfc29584c28093) (w 0x166035801908ce 0xbfa035cd3f0091 0x7ec43f883b1a7a 0xd6c021822f004e)) (q (w 0x16b401685250af2 0x9e024809b093e 0x10c292801d02b9 0x1c2407e849f0af2) (w 0x7603580490136 0x23403c81ab00b1 0x1d04384801d100e 0x26c00c80270ec6)))) (q (q (q (w 0xb46ba401d8092 0x743bb4027893e 0x127c5a78049093e 0x245c17f401d8092) (w 0x2ab40b9835b10e2 0x26c24f81fb0a4a 0x2bc4024802d003a 0x10a016c049093e)) (q (w 0xb42668591004e 0x127c5a78049093e 0x1544df40278092 0x279402c81cd1cfa) (w 0x1d8c0398aad0e82 0x5f4035809b093e 0x12400e8027013e 0x1561c48048805b))) (q (q (w 0x154021802d0eed 0x12ba016c049093e 0x10c1378dcd0276 0x1ffc3ba89e71bfa) (w 0x12424f802d099e 0xcc400e8027013e 0x127c42b8049093e 0x39bc023401d8092)) (q (w 0x9e00e80410e02 0x6a47038d6f1525 0x9c32e8bcd0a1a 0x7402080190dea) (w 0x381c6b78b28804f 0x32ac5e6850d0352 0x6401380fd1026 0x9e00e8041008e)))))) (q (q (q (q (q (w 0x30d4559852107c5 0x381c0a7831d10b6 0x147411680571916 0x7400c85ad0e46) (w 0x1044858caa805b 0x35bc11e4049803a 0x2f3428681a91c0e 0x128401680270092)) (q (w 0x2d12013c01d0032 0x381c5cc80070be2 0x645e6850d0352 0x36008800c800f) (w 0x2e642378a1d0a1a 0x5f4553801902fa 0x9e00e8027005b 0x734158888f0fb9))) (q (q (w 0xaf4685809b0662 0x7400c849f1326 0x9ec0578d788093 0x127c00380490722) (w 0x149400c81b71732 0x15a024c027003a 0x2e642d685bb0e46 0x183a02ac019036e)) (q (w 0x18b430d862b165a 0xaf468582b10302 0x6dc1a289930506 0x5ea02bc01d0032) (w 0x15c1c8827b015e 0x2214024809f01fa 0x1c5cc852500aa 0x64013849f036e)))) (q (q (q (w 0x1e00e8041008e 0x7402081c10e99 0x353c4c14027800e 0x10402382b10346) (w 0x10454e4049803a 0x4a422583b880ab 0x15407e81751342 0xca402080470092)) (q (w 0x1284244801d0032 0x156616801c8093 0x644bc8049029d 0x9fc20d4049803a) (w 0x9c02a804903e6 0x247426684a119e6 0x2474056801d000e 0x1dcc003801d0032))) (q (q (w 0x2a840004007800e 0x2af2003c019000e 0x11c013c885101e 0x126003801d0082) (w 0x14340d48b991145 0x1c00e8049179a 0x2024c0190002 0x2072016c019005a)) (q (w 0x6400084cf0a3a 0x74003802d0092 0x127c0038b4e8093 0x39bc32a40078092) (w 0x1a4c34885450d0a 0x1c00e8041008e 0x1172024c0190002 0xb9c00c8001000e))))) (q (q (q (q (w 0x1c0ab801d0092 0x7ec14d82d0800f 0x353c32f401d800e 0x24c438e871b0dea) (w 0x24c4407861e8093 0xb842ef4055910a 0x15e37f866b0f42 0x15442585df0cd9)) (q (w 0x243c3e4405580ae 0x74024c04900aa 0x73c49880190002 0x1caa02bc007110a) (w 0x16638e8931190e 0x2d5402c87210e99 0x16600c8001000e 0x19dc53288e70749))) (q (q (w 0x40fd888d0942 0x3b46c8406b8032 0x64000806b15c6 0x1eac1888a8680d7) (w 0x40447340798cda 0x1e40358ae30912 0x7ec44684a100b2 0x640008007039e)) (q (w 0x15420286f480b3 0x16400381cf00ab 0x7ac0de838680d7 0x15c02c806b007a) (w 0x24c400c80010b5a 0x15e44280070942 0x2214003850f09a5 0x19cc299867680b3)))) (q (q (q (w 0xc444fe817480d7 0x1e6204888500d6 0x21404483a715f5 0x80c5c3855f1b0a) (w 0x16b443c881d020e 0xf40f58019000e 0x1c2d6805900f2 0x24c202cc0190002)) (q (w 0x15c02c88850092 0x1c25081cf028a 0x15c02c80548093 0x1c25081cf028a) (w 0xd7405f8c9880ab 0x255a03cc0190002 0x92c40e8b81116e 0xc544b180790bae))) (q (q (w 0x12402a803d03d6 0x24c42d6805700b2 0x51400381cf0942 0x193c1ab82848093) (w 0x31bc571892915b6 0x1c74395825114ca 0x7ec446801d1262 0x75a02ac0190002)) (q (w 0xd437380890142 0x1c2d681eb0406 0x40fd888d003a 0x239c02e40578032) (w 0x15c51484c901da 0x40fd888d00aa 0x1f1437340558032 0x1c846378ae303d6))))))))) (q (q (q (q (q (q (q (q (w 0x223402a8029007a 0x1c2d681fb003a 0x1c7200ec0190002 0x71c2234055812e) (w 0xf8a02cc9310fe2 0x15402c836b1176 0xd340428089074e 0x199440681d101da)) (q (w 0x16b40f0894709a6 0x15600c8001000e 0xb44462822f03a9 0x324c26481ef01fe) (w 0x2aec20b40598032 0x3fc02ecda11aaa 0x80c0fc80190b5a 0xa9c02e4079903a))) (q (q (w 0x7e400385ad05a6 0x17603c881d0406 0x1640f580190002 0x1542d68879103a) (w 0x128400e80190002 0x1740f54055800e 0x7402a803d00ee 0x128400c80010b5a)) (q (w 0x1a438e401d800e 0x16640a884680ab 0x24c402c89890235 0x6844988e770276) (w 0x85420d40599262 0x2a4c02ec1f3120a 0x1c54f84cb020e 0x41c02e81ea80d3)))) (q (q (q (w 0x17600385ad0996 0x15600e805900a9 0x1bfc38d81cb0f41 0x15600e80550e6a) (w 0x166003820d0e99 0x16b402c810d03d5 0x1664b18007007a 0x69c07b806d0949)) (q (w 0x139427388e3093a 0x83423080eb0b26 0x12840f087c90afa 0x1b600c8001000e) (w 0x1de3ee85310fad 0x3c203cc813153d 0x64000806d00ba 0x1642d689591262))) (q (q (w 0x1284024801d00aa 0x14042c94049800e 0x25e3e4857d08d2 0x1bda04dc00701e5) (w 0xd74135881302fe 0x26c0f5831500f2 0x15401e80590092 0x6400085ad003a)) (q (w 0x7600384a11262 0x1fc2fe8aef009d 0xd3404283a71a02 0x199407088ff0042) (w 0x16b40f0894709a6 0x1002024c0070032 0x13e058834d02d6 0x19c0a8841704ce))))) (q (q (q (q (w 0x15c02481eb091e 0x42d680330b82 0x1c179817d0942 0x6458980f707fe) (w 0x266420f8ccc8093 0x15a45fe838b0316 0x16b426584b519e6 0x3840f08001000e)) (q (w 0x44c6dc40558032 0xbcc0be84a100aa 0x15600e8b13000e 0x2c441f83930801) (w 0x19c483816502de 0x59c0f985f101b6 0x123c1a3826504ce 0x5f4250800100aa))) (q (q (w 0x3dc1ff800705e6 0x7402480191626 0x1f840c888fa8093 0x12600e80490832) (w 0xe439b847b1195 0x78c08780171362 0xd1c0338907082e 0x17424781eb1b72)) (q (w 0x128400085ad00da 0x3dc1ff82f302fa 0x37ac09d80191626 0x12401e801d1c32) (w 0x13c1024017800e 0x20c0338151082e 0x26c24781eb04ce 0x3dc024803d002e)))) (q (q (q (w 0x5f41798b1307fe 0x6400085ad003a 0x9200bc0070942 0x2faa00bc017000e) (w 0x132c2b48bfd1862 0x7840ee80070b5a 0x12246a7891c803b 0x2f3400e8d73153e)) (q (w 0x10449880190002 0x353c244401d802e 0x24c403480499ae6 0x7402e891d0082) (w 0x5c00c80010942 0x6a45cc81ea809f 0x7402780558a1a 0x6400080070b5a))) (q (q (w 0x2f34013401d802e 0x7402089310032 0x2af2013c017005a 0x5d2027c06b1a9e) (w 0x74498804f1216 0x5c0208885005a 0x9c02a801d1766 0x6400080070b5a)) (q (w 0x26bc32a401d802e 0x1a4c34885450d3e 0x24c400c8001003a 0x35ca00ec017005a) (w 0x33c1ea891d1a9e 0x10400387c9041a 0x9c4078068804f 0xb40208931110a)))))) (q (q (q (q (q (w 0x400b801d0942 0x14340f540278032 0x1c00c85ad179a 0x48404b81ea805b) (w 0xf401685ad004e 0x400b8007003a 0x5e00380250032 0x7600381fb10c1)) (q (w 0x211c22982570d3d 0x742538047038e 0x5c00388b705e6 0x56a013c0190002) (w 0xef402380250092 0x40038017003a 0x3dc130402d8032 0x140a024c0190002))) (q (q (w 0x7f42798609181e 0x35842ad83770116 0x13840ee832306b2 0x156a027c007077a) (w 0x7ac10f83250ba6 0x138400385ad06b2 0x32437f4055809e 0x2c4c65f806f0e6a)) (q (w 0x13c02a81f30092 0x740238027077a 0x6400080070942 0x112c6b3401d802e) (w 0x7400382f30f92 0x40c2738d34804f 0x87c2e982f306aa 0x128401e85ad03d6)))) (q (q (q (w 0x401388b7000e 0x12600b801d0032 0x1c2d6894f05ed 0x42401f81be809f) (w 0x16b40f5821f009e 0x640008007007a 0x3dc154403f802e 0x174c02486ed007e)) (q (w 0x128401381eb043e 0x5c000869d0b5a 0x1c00e803d0032 0x13455787c8804f) (w 0xfe00385ad112e 0x17bc4b2847f02d1 0x156c17a8833106a 0xb9c25083bd0ba6))) (q (q (w 0x325c26d821f09fe 0x7ac00c8001064a 0x16b400b8027007e 0x76003801d007a) (w 0x840a184970231 0x1db4524856b01a6 0x784109829f069a 0x8600385ad03ba)) (q (w 0xdc42982110699 0x9e10f80070b5a 0x90c1238c970285 0x87c0138119044a) (w 0x8400385ad03d6 0xfe003887a806f 0x8b4504832f10b5 0x76c01085ad069a))))) (q (q (q (q (w 0x4d440e4049806e 0x1c2508049009b 0x7400b80190002 0x401b84a0809f) (w 0x3d201bc0170032 0x16b4109829f0646 0x20ac0474055800e 0xec22984ab094e)) (q (w 0xc9464b823b008e 0x89413e826b09fe 0x7ac10f84a1004e 0x7402780550b5a) (w 0x1c00c8001002e 0x325c5c388c480af 0xc142af83550942 0x1540f5821f064a))) (q (q (w 0x64000801d009e 0x15c00385ad002e 0x400b801d009a 0x267a02bc0070032) (w 0xd34504808b1c36 0x464026805986aa 0x13c2508057007e 0x40038017003a)) (q (w 0x1440f5401d8032 0x2472026c0070b5a 0x5c00c8001077a 0x1372027c007003a) (w 0x40248051826a 0x1c25080170032 0x203a024c01d009e 0x9c1128701055e)))) (q (q (q (w 0x1346538129043e 0x1543c186930942 0x9e00c8001002e 0xfc08c805900a1) (w 0x12840278049004e 0x5c00c8001000e 0x1c15f401d803a 0xfe4bc8018804f)) (q (w 0xfc013802d1239 0x640008017003a 0x20421b8122804f 0x302c06980c5041e) (w 0x20bc1a68a4910c6 0x21f410e81d50d1a 0xdc010803d04fe 0x16b425080270232))) (q (q (w 0x7401f8041000e 0x600c8001002e 0x200bc8750d99 0xdb4000c007016a) (w 0x1c3425787e2800f 0x23c449840198e8a 0x6609d8018803b 0x287a010c0fd1261)) (q (w 0x114c51640278276 0xde0008be4805b 0x2f5401ecce70085 0x12646b8716807f) (w 0xb3a026c2851261 0x13e69b804319ce 0x14637d84af0efd 0x124027803f0efd))))))) (q (q (q (q (q (q (w 0x1c2425787dc809f 0x14d402780490276 0x13c024813b00a2 0x344285404f8662) (w 0x1d340218d1b0a96 0x1c9c38a871d0a6e 0x24a424e8cf080a3 0x133428b887e80ab)) (q (w 0x15e11481b9010e 0xce438a88e70a15 0xc02b860f04f2 0x14429b874d0086) (w 0x1f72028c04f0e4e 0x114c498403f807e 0x7ec02a40598a96 0x21fc43385ae80ab))) (q (q (w 0x6e402a805d810e 0x13c01f85370086 0x1aea028c00100a2 0x15604580890566) (w 0x21fc133822306d1 0x6e402e81fb00aa 0x1e7429b84890086 0x146000804f00a2)) (q (w 0x152c38e4055805e 0x6402ecd1b0f7e 0x132033c05100aa 0x136425854d07f2) (w 0x1874034c6951261 0x9e419c406b8c1a 0x136026806b00db 0x100432e80e31b9d)))) (q (q (q (w 0x268401b8ba101da 0xf544988847082a 0x4ec17083191096 0x1c02035c0010fca) (w 0x24c401681630a96 0x19c026808700d6 0x14dc021805d0276 0xb6028804f00aa)) (q (w 0x1e743c980690dfd 0xb6028802d0f42 0x256a00cc0190e55 0xf9c1b58931082a) (w 0x1b43078403010e 0x1bd43df87590086 0x14401680550032 0x197200cc001009e))) (q (q (w 0x5c430682791276 0x13609d8931101e 0x21c4988415006d 0x13420185370086) (w 0x13c02a80190276 0x240a00cc02d00a2 0x1e8437f82e11216 0x6602880190e36)) (q (w 0x1c5a016c001000a 0x24342a8404d8a6a 0x14d402181b9098a 0x6401584150a6e) (w 0x247a027c331005a 0xac0268535121a 0xb4027809f0662 0x239c6f6402d8032))))) (q (q (q (q (w 0x135429b85310086 0x1eac58983ff1656 0x212c73d404d8322 0xac70c804d013e) (w 0x13601680190322 0x1d8c55682ad0c99 0x22341be80e8809f 0x14dc02181fb00ae)) (q (w 0xb40c481f5009e 0x1460008019009a 0x1c5430782ad0c71 0x27c1d9890280ab) (w 0x100c043803680cf 0x4ec29b804300ce 0x27c07e804f00aa 0x634015841500a2))) (q (q (w 0x13401680190312 0x2ba41568642806f 0xb402680370ea6 0x1bda00cc0190312) (w 0x1c4439a82a1004e 0xde00c8442805b 0xdc04f8ad30e8d 0x1d143a0802d0056)) (q (w 0x6600c87350e22 0x64000836d0eed 0xde00c8006805b 0xa4a01fc03f0e4d) (w 0x1c3a6813b03ca 0x122201fc019007e 0xfe01f8019000e 0xc401f805d0e4d)))) (q (q (q (w 0x9c384404d8032 0x1c32028c04d007e 0x156026803f004e 0x126c5018aeb0cb9) (w 0x211c1ea87f101da 0xb8418c884b0d4e 0x144026803f0062 0xb41c58cf300aa)) (q (w 0xb600c859d0996 0x287c38088470a95 0xb414940558276 0xc4026805100aa) (w 0x1d34016c03f0032 0x146045821a809b 0xb402680791261 0x1a43c9402d807e))) (q (q (w 0x12243d0879d0062 0x6401f802d0dfe 0x1cd201fc443005b 0xfc37b8711004e) (w 0x93c658402d805a 0x196a01fc1910062 0x16c0318e5910ee 0x129443f8ae30c9e)) (q (w 0x1dda026c1fb04ce 0xfe0168019007e 0x261c51c82c70729 0x13202ac6130996) (w 0x14c46f6404d810e 0xb402dc1910f56 0x634224405d806e 0x19c026837a80cf)))))) (q (q (q (q (q (w 0x5f401b805d009e 0xb40c4801905e6 0x7a465d405d807e 0x14dc02187f500aa) (w 0xffc58987ab1096 0xbcc0be80311656 0x27c01f81910032 0x4016802b00ba)) (q (w 0x13e0c4804e80ab 0xd2c3af82ad0c95 0x15402d804f0a62 0x640168189007e) (w 0x1d0401b85528033 0x42d740198032 0xde0dc8042805b 0xfe43f805f0949))) (q (q (w 0x13e0fd82b31185 0x5d43a6812d1ae5 0xdf442180e880ab 0xc5202dc00102fa) (w 0x248c00c8c091b92 0x645d9801912c6 0x17e00c892280bb 0x192436682ad080d)) (q (w 0x22946d080b30a66 0xb841728abd0006 0x21e43f58b4f1812 0x258c4148001103a) (w 0x17e00c805d00be 0x17e02f801911f5 0xd40214067800e 0x1a64fe87f0806b)))) (q (q (q (w 0x6427b805f06d9 0x1c379406b8002 0x2af202fc01900be 0xc4c034406d8b72) (w 0xc54604806d0276 0x17e02f806b0032 0x6402f80671b85 0x1fec29983fa80bf)) (q (w 0xab466b40678032 0x1a65a786230eb6 0x2ab4032c0650bc5 0x14cc32683490166) (w 0x6402e8b4f00d2 0x176000805f0312 0x17c0c880191765 0x2ab401c806480d7))) (q (q (w 0x14cc033864d0692 0x1740358b4f00d2 0x402f81890032 0x221201cc01911f6) (w 0x156202ec129049a 0x11202fc1510b82 0x4cc16582090386 0xbaa022c2911206)) (q (w 0x196000838f0362 0x6c40781370089 0x211c361401b93e2 0x1f6a022c4a30082) (w 0x6a033c79d031e 0x19c29b829101fa 0x6e2708931008a 0x346c3938b170e59))))) (q (q (q (q (w 0x128c00d872b0e36 0x1141b680cc8037 0x116000801b1262 0x6c022836d0e99) (w 0x2cb4387401b8002 0x1c0437f80ab0cba 0x11602086f50e1a 0x19e24480270e99)) (q (w 0x19ac1be83790c85 0x43a980fd12ba 0x1a640987a10f26 0x1ae00d80451262) (w 0x1b6000837d1955 0x1b431c85730e59 0x1cac38e893101fa 0x6c022806b0e2a))) (q (q (w 0x1c040188a9e808b 0x1ac555893080d7 0x1b6020801b008a 0x24c403680310199) (w 0x114020801b00d6 0x1d34018871c80d7 0x6e022801b00d6 0x1044ee80270661)) (q (w 0x6c024801b004f 0x11600080948037 0xbe0218537005d 0x1c3c23f894d1261) (w 0x10438086ff0cc6 0x19ac5e6809880d7 0x186c11e8bc307f2 0x1fc4148879d0f46)))) (q (q (q (w 0xa0c13d8d9901fa 0x1ac49880fd059a 0x6c020802f0daa 0x14345e68b2880d7) (w 0x3f406a8d5f1956 0x1c7402086f51262 0x10401786d500d6 0x342c2da402f8036)) (q (w 0x197446d87f10ae2 0x10437f81710e1e 0x1944ae866a80d7 0x3f440980410ea6) (w 0x6c017893100d6 0x1bd403284de80d7 0xbc498806b0e2a 0x9c00dc01b0082))) (q (q (w 0x1d3200dc01b0092 0xdb40208a9f019a 0x6e49880010036 0x3f40bd82590595) (w 0xac29b820107f6 0x10c020801b013e 0x9ec237800c804f 0x5f41a2827f0506)) (q (w 0xbe013801b001b 0x21c2fc84030c0d 0xdf40c082b080d7 0x43a98d9d0c36) (w 0x2f345cc81e680db 0x1be000813d06fa 0x1e604f85e90055 0x5f403c81250125)))))))) (q (q (q (q (q (q (w 0x197a03fc0410056 0x61c0c0863906fa 0x20600087150c1e 0x1ac040807f00d9) (w 0x6c017817d004e 0x4ec3a9806480db 0x1bc2041c041110a 0x1043a9861b00ca)) (q (w 0x1e42ff8092810b 0xbc035806d010a 0x6c020817d004e 0x104122809e804f) (w 0x1e409284bc80db 0x104015817d0662 0x400d8027005e 0x22d2013c0270092))) (q (q (w 0x6c1b68b710216 0x6c0068001004e 0x1e62258d12805f 0x25ac0c085310c4d) (w 0x61c64740859ae6 0x5f409e832701b2 0x1ad4037827f0682 0x6c0be806b010a)) (q (w 0xc43bb802f115e 0x207400dc02f004e 0x6c09d8314804f 0x10450f8abc805f) (w 0x1b2017c01b005e 0xc5409d836d0506 0x6c01380b90fd6 0x6c5d98001005e)))) (q (q (q (w 0xc600d8962805f 0x8455e402f805e 0x1a2010c01b0082 0x5d2034c02f0946) (w 0xbc49880690106 0x10455e80210062 0x2d3c000836d0036 0x1e44d040218036)) (q (w 0xac0be871b0102 0xc54035807e8063 0xbc00d80310fd6 0x27c01580fd02fa) (w 0x6c5a780410042 0x233200dc00106da 0x6c0134021890e 0x1a6c4e586a08037))) (q (q (w 0x10c55386910c0a 0x1a4c00d869b0a6e 0x1ff436f40278036 0x1a4c017c1a9035a) (w 0xa4434886a1109a 0xc6013801b0d0a 0x1a62938491119d 0xc6000803106d9)) (q (w 0x1952034c0690d35 0x1a143508069005e 0xc40a580270036 0xf9a013c01b0d26) (w 0x43c6402f8002 0x1a600081b48063 0x1fd2036c00111a5 0x451a406f8002))))) (q (q (q (q (w 0x1fe0008b0680f3 0x1fa2040c0010709 0x421840838002 0x21e0008432810b) (w 0x2aa2025c0010095 0x4452408b8002 0x24e0008574811f 0x177204ac0011529)) (q (w 0x42a740978002 0x26e00087e48133 0xfba050c0011159 0x417540ab8002) (w 0x1860008060815b 0x2dda057c0010bc9 0x455f40b18002 0x2d600081468167))) (q (q (w 0x1205cc00106f9 0x441340058002 0x6000832c817f 0x18c2062c2830085) (w 0x9dc42b80b9003a 0x1a1435088d50d22 0x6c5d8869f0d36 0x3260e88d9e803b)) (q (w 0x10a066c22f0085 0x8b402140cf8446 0x34e0fe804281a3 0x10a06ac2630085) (w 0x9a402140d984ce 0x386115804281b7 0x10a071c1fb0085 0xa0402140898112)))) (q (q (q (w 0x3c612d804281d7 0x10a079c2210085 0x227402140f59136 0x3fe483804281ef) (w 0x10a081c9090085 0x2844021406f80de 0x4265ab8042820f 0x10a085c8090085)) (q (w 0x21fc021410d8452 0x4465da8042821f 0x10a03fc07f0085 0xaa4021411384e6) (w 0x46e61280428233 0x10a045c08b0085 0x1564021408f811e 0x48e42280428243))) (q (q (w 0x10a092c38b0085 0x244021412d8ba6 0x4be47380428123 0x10a099c2ff0085) (w 0x1474021413582a6 0x4ee36d8042826f 0x10a01dc03b0085 0x94c058413d8a7a)) (q (w 0x50e71180428163 0x10a0a2c9ab0085 0x33cc021414783be 0x53e32780428297) (w 0x10a0a8c9bf0085 0x66402140b38166 0x55e1b4804282a7 0x10a07cc0f90085)))))) (q (q (q (q (w 0xabc021415b9902 0xe001804282bb 0x10a028c0510085 0x245c021405f80be) (w 0xfe01f804282c3 0x10a027c04f0085 0x15c021400d801a 0x1ae035804280af)) (q (w 0x10a026c04d0085 0x3c11340439732 0x3401341638012 0x104341801b18fa) (w 0x7600e80278036 0x19432a897d0d41 0xa4434b801d0d22 0x9443688570a66))) (q (q (w 0x6c02086850d36 0x1a0c00d868b004e 0x1a4200dc0410036 0x76350831308e2) (w 0x14cc00d80390d35 0x6c012c0390d2e 0x10642998004804f 0x59616f8de08083)) (q (w 0xc4c18a847f03e1 0x234489801b11f6 0x2364b18bb30686 0x106046801b0081) (w 0x1d2046c1af0159 0x258c16183430ce2 0x59e207805a80eb 0x59c07c416982fa)))) (q (q (q (w 0x9c020801b10f2 0x259c5a7807502fa 0x1a845a9880e8083 0x1a1400e869e80eb) (w 0x6c02080190d0e 0x6c00c8bb0803b 0x1bf200cc041003a 0x26a200ec5990896)) (q (w 0x9c20b3c3bb0dc6 0x1c74396871b08fe 0x5be66587a282d7 0xb6c05e807d03e1) (w 0x1a4435c890b066a 0xb0c023879d0f2a 0x11c077807d8626 0x2aac34940bd8586))) (q (w 0x11c567816f017a 0x2f626282910586 0x4e42f083f10951 0x3be1e580fd02ea) (w 0xd8c0b382b91651 0x11c20a839f0c72 0xb0c38a871d0e36 0x9cc0410032)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,7822351843439410290830),(1,1058469619772219438),(2,12885819425),(3,1925234),(6,123158254698529),(8,98967590600851),(10,657604719695413264),(11,58033752566781120245661726),(12,136355213951031),(13,1581242),(14,9187523483884183019590),(16,4612208498113751244829),(18,136354878455994),(19,16644882618),(20,136903090692231),(21,704545),(22,250),(23,114363102445710),(24,1532018),(25,1008920128266493985),(26,8634008573885799260206),(27,74961924229784845293609006),(28,136352328269855),(29,9150517408498549981230),(30,4685689742280203780257419433869343),(31,579425761341856577560853463086),(32,15436562487),(33,106114214789166),(34,15704998003),(35,1491030),(36,13825949754),(37,74962034905757784162435224),(38,4746655838121414902989843216867374),(39,571986937915110026545426489390),(40,932325396812005422),(42,8633913981790815772694),(43,5030609578013479253965474282496046),(44,56219515233106182904676384),(45,68010194853067111659708449),(46,544751652587908354479743033371),(47,8670793972341076508718),(48,936862535705043083),(50,75263934238195623870775453),(51,1053944571077328927),(52,977397681265098894),(53,8301967184405774606382),(54,123709555318944),(55,1058459725644046382),(57,15100698736),(58,837737706250756128),(59,1917052),(60,1925307),(61,113259496685702),(62,37782510936667165913702432),(63,70428415427164646704988206),(64,1035941727305842822),(65,8265136754352538648718),(66,1013430875457790097),(67,9187491972985744785565),(68,113809051181102),(69,932356186828791854),(70,1121520015293784209),(71,1058472370161934382),(72,842252847998574622),(73,114363102224523),(74,1053956125546889354),(75,9187491968587698249873),(76,75263934278737916188688529),(77,13893132430),(78,136901748514982),(79,12214255649),(80,8006819281975267950734),(81,1121520014421336178),(82,1916975),(85,13960241230),(86,9187491965286881665169),(87,1053956125547126926),(88,113812540882991),(89,1058459725174235182),(90,8302007724501284159645),(91,37782510941170765541007391),(92,1013423728632242329),(93,61964384938171274156474513),(94,4766938253771097664544189324910624),(95,1013423728900579470),(96,579413973687907979685937209375),(97,8633913987295756763182),(98,106114751537198),(100,9150625498736287105158),(101,123159128309793),(102,129204093018158),(103,129204227498030),(104,129205167022126),(105,127004801294382),(106,96768433111086),(108,96768164479022),(109,93469629595694),(112,102815813951534),(113,127005875298350),(115,66498779238556251163148428),(116,105563317993505),(117,97318121644078),(119,154906112568267688972406204628537315141682452335165471),(120,97318256042030),(121,95119232557102),(122,932347939015188526),(123,8670987641972487200814),(124,7637825850407049871393),(125,292766414526480415),(127,103915459821614),(129,93469830922286),(130,12215058583),(131,7158129427602614665262),(132,8670987641421523140654),(133,1058448727910498350),(134,1013423729169014830),(135,1040432130646196270),(136,128104447197230),(137,932338592696590382),(140,842268247806033966),(141,9150625516330956423214),(143,105563585773601),(144,810742502202130478),(145,1040432131183132718),(146,9224430507025914486830),(149,128657894408225),(150,1040445324785672238),(151,581901641568037319496474607662),(153,71031476226795274507477038),(154,1040455770146414638),(155,129207784398894),(156,4766920915657822163814628442169390),(157,1058448726903808046),(158,8523220000507865448478),(161,7158178967747667476526),(162,8523197452268595306519),(163,1049437680767713326),(164,116561924391106),(165,1040455772629164078),(166,15705047104),(167,810745249437671470),(168,581901641531112285810161958958),(169,6899784880846457282590),(171,56221802917642936028913710),(172,1121523315976249390),(173,1040437628204556334),(174,1008903634920259617),(175,450644330033360746941298163744),(176,837770147347193902),(177,1597611),(178,4243142985858865881113),(180,75263934238195623803461665),(181,8264979077780327710778),(184,123707273224246),(187,6862706770953778946079),(201,85772108693537),(202,105563586494497),(205,85771571437601),(206,123158188490785),(207,102264245796929),(210,1597547),(217,123158188130337),(221,1121520016837673154),(226,1116976274834137118),(235,873793445264703622),(236,873797843311214726),(241,8265006116423945207841),(246,74962034901239884709371991),(248,4612194975767178215456),(255,16846184635),(261,3651259630811455218102576257654844),(267,9224245841297908539438),(281,127005875159086),(282,34231515423619814515075923824446013471),(284,1687676),(286,98967590600794),(288,13825220701),(303,6899897531866815791137),(310,127005874454574),(322,544988887064903712),(333,100617462112370),(339,100617327632498),(342,1013423728632209553),(344,136349911769116),(354,75263934238194521875161121),(388,1058459723496562734),(394,1884250),(408,1687642),(414,1008911880116977752),(415,7084207329024163233825),(417,1884190),(423,113809185431598),(425,56219662802537580096380953),(431,9187537021624724111406),(432,45942538844622930642731032),(433,1121515617918664857),(442,98968060395688),(449,56523960509000859153277068),(459,128655074525210),(461,128655074975767),(465,121510599155912),(474,102815948431406),(490,14564114486),(495,105563586428961),(512,954878033860771985),(527,117112149532786),(528,14228807795),(530,14161166451),(531,128657894522976),(538,5755893100640588800028),(545,12886401088),(561,136904701649097),(580,1917018),(588,15034196124),(590,105565264421008),(611,98967590625448),(613,129208120270962),(614,15705333875),(641,136355079848104),(650,864793392700456990),(661,1013431425616593053),(662,98967590600816),(663,15906472108),(687,134705409581170),(690,75567051222393106338218098),(700,1687599),(718,16846250098),(719,16845856882),(730,12215058455),(739,9224430489429634793606),(747,98967926169768),(749,9224493557421100908658),(753,80273610948720),(759,1053922586415644778),(760,98967590600871),(763,37783101309056312618262587),(767,9187473962985214705779),(788,8302025738899793911961),(808,1058448728715903022),(861,80273610948698),(862,1008886590141939808),(870,562985691509030944),(872,98967590600828),(886,1121523315976560841),(887,8633941003393546067999),(934,15704997946),(955,1917134),(1016,409860003831472150),(1022,79171347423262),(1031,391843406298734618),(1033,3357699267022003896351),(1038,1917158),(1039,409860003831472142),(1042,648584874647511056),(1050,80273610948732),(1056,837748702038147104),(1062,5755947150982540312606),(1067,1687582),(1068,13825998912),(1078,1916958),(1082,105562780344350),(1094,15503745190),(1115,15033663581),(1128,127005875388462),(1130,136347294523422),(1146,1126029114626760843),(1149,15436611648),(1166,15705309280),(1169,1884284),(1174,8264983604474263158880),(1176,1523798),(1187,100617461899411),(1188,4612095881731566354463),(1189,127005875372078),(1199,75564800543959236167942259),(1201,15436562490),(1204,1103481976277581939),(1205,8633778867209890963487),(1212,106115422724249),(1221,3357699264821437128733),(1226,75564763627946491797192819),(1236,136904701575337),(1241,7084391982655930638369),(1252,15033147422),(1253,4612194978517701885969),(1254,119303521927200),(1256,292764215570325529),(1262,13825916982),(1272,391843406298734606),(1274,562999986703556637),(1307,37783396492999086157029405),(1308,127008761258150),(1313,83015275634702),(1323,136903694917813),(1328,113809051148334),(1352,1126002723327918234),(1359,15704965174),(1372,851283145185796126),(1374,15436529718),(1383,7083941572660381016096),(1394,91812912316438),(1407,127008760782983),(1410,128657693171850),(1416,3209999211442194341917),(1417,123158188392481),(1423,12482723887),(1429,123158188458017),(1432,56826413423925238221193362),(1433,292766414526480414),(1442,1040455772562309254),(1447,1884366),(1452,9187577554024525258919),(1456,9261369030620455633052),(1459,106115422920864),(1487,117112015798416),(1514,37782289463144991374442527),(1525,1117019716348870822),(1541,85772310077578),(1549,4612203982418153283610),(1553,124806650757288),(1567,4612194984015260254237),(1578,4464630029828476837910),(1579,7083837987118360289294),(1580,16711819465),(1598,385054),(1604,127001244287006),(1608,1053941280395296874),(1621,837755294745616406),(1624,1008919579114192929),(1631,16644915320),(1632,292766964819157017),(1633,1022380894805778519),(1638,554661217604986372478236524689),(1669,136905574064281),(1672,1040455771018895529),(1679,4612194960923368480800),(1697,544971293066715168),(1704,6973711533059362496566),(1721,15704752156),(1733,15034073184),(1744,126453636219014),(1788,128656686448704),(1805,1022419930287661190),(1819,96768432914478),(1831,78617229123606),(1836,10201784459),(1860,67706930267882239759450143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577891 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2cc09984eb0a3d 0x2ce0668113074e 0xd541a881630a3d 0x4ce1b18a568227) (w 0x11ca0b1c643047a 0x58c20a88131392 0x6400d8acf02ca 0x420b3c52f0226)) (q (w 0x59c0f18b2b0266 0x5640a586ed0292 0x11c08983990a26 0xb405982c30032) (w 0x4e400d80410a5e 0x58e0b281628167 0xd820b3c3630b29 0x16040b1816702ca))) (q (q (w 0x1bb428f8149098e 0x44c05e8acf02b2 0x6416180470a5e 0x10405981390036) (w 0x26a40998120817b 0x2cac1a7800106c6 0x6c05980bd1626 0x14bc08980190082)) (q (w 0x8d40f881768003 0x8e442c88570482 0x12400d83311b16 0x215a05ec0010167) (w 0x32c05e41138322 0x1c72000c01b0002 0x6c28a40bd9082 0x1e8c03e87928197)))) (q (q (q (w 0x11c567807d9026 0x2f4161801b0196 0x1bc589800100de 0x2162000c0010036) (w 0x44c6c5406f8036 0x405ec0b300de 0x1e745ea869a8003 0x2c7c29b87410fba)) (q (w 0x14dc0d941138036 0x4089c1130036 0x1c4456780468003 0x3ba099c2c30036) (w 0x129c0b58451089a 0x1c6c23f8685008e 0x1c7c393871d0e5a 0x11a077c5050586))) (q (q (w 0x145203ec2c300fa 0x4cc000807d0612 0x2cc089801b01de 0x5741a78e3680fb) (w 0x400d80cf1626 0x605e811300fa 0x183c31c827913a1 0x3f465580970172)) (q (w 0x6c388871508c6 0x10400c8001008e 0x1f639386850586 0xb0c023801b159d) (w 0xb0c03a8046812f 0x190c05c866a80eb 0x2ce4098b110ea6 0x1a2c31880b91099))))) (q (q (q (q (w 0x1d40b280b30d22 0xb0c0008047012e 0x47a03ac07d0522 0x1f600d872f02d2) (w 0xcfa04bc16901f1 0x3c0098351021a 0x14dc04bc0970012 0x403a801b000a)) (q (w 0x6603780018032 0x215a037c0010091 0xa4419882391292 0x600c800100de) (w 0x52200cc41f0bb5 0x171c00c856501ee 0x16741af814b024a 0x1a00cc4cb0dda))) (q (q (w 0xe446a40018002 0x5c350406f8036 0x6340568624802f 0x5f434c875f0dde) (w 0x2ce05c864a80eb 0xe205ec0010089 0x4ac3bb886d012e 0x43a640ef8036)) (q (w 0x6c000814c81ef 0xb0c00d80c0821b 0xb0c02385310002 0x10405e85311912) (w 0x19e00080668083 0x1a6a05ec3530c99 0x448e804100ce 0x400d812a8083)))) (q (q (q (w 0x6943af40418082 0x1ddc05c805480cf 0x3304325405580ce 0x2f403b83130a62) (w 0x11c1cd805500ee 0x104086886d0586 0x4077800101ee 0x522000c001014a)) (q (w 0x404097404186e6 0x1a4c02c81c50466 0x1a6c34f868b0d0e 0x6c01c80010d06) (w 0xdc54f4055804e 0x9c0008055099a 0xa1409e87fc80ab 0x1a0c34f86931262))) (q (q (w 0x6c01c802700aa 0x455e40558002 0xd3c40f819e80b3 0xa6426340bd80e2) (w 0x3b471b82d3019e 0x1c436687f104d6 0x248c18a8da1103e 0x6c1a1896311f6)) (q (w 0x15404781610052 0x2074003881d00b2 0x1af44e580148183 0xd3c02886bb106a) (w 0x57c37f40158112 0x1bdc37a87090e02 0x13a028c0010036 0x38c446810f019a)))))) (q (q (q (q (q (w 0x13e044804e819b 0x223401480cd819a 0x154060805101c6 0x2a4230812680a3) (w 0x55c20080e5014e 0x3cc0498e590bae 0x8cc08780c301b2 0x24e071888d02c2)) (q (w 0x1bfa022c0510089 0x64383870f0bee 0x1bd437c87090e02 0x304000801b0dee) (w 0x5d2028c04500aa 0x165c08a811700ba 0x56406580830abe 0xa6c1ba814f028e))) (q (q (w 0x3b40798e5911a2 0x43c06c80c3007e 0x223400c801b0466 0x114060805101c6) (w 0x290c091403f80aa 0xd3c0658015054e 0x114014803f00e2 0x56060805100aa)) (q (w 0x78c1a7894700bd 0x23c0198b131656 0x400a809f0036 0x4bc5954029903a) (w 0xce071888d0066 0x5f4589804d0339 0x6c000809f0066 0x166200ac0150052)))) (q (q (q (w 0xe8428c81bb00fe 0xb4001809b0102 0x9e02c8027002a 0x1c400d80bd18ad) (w 0x1a1a014c02712c6 0xd3c4b18029002e 0x92013c01b004e 0x5400d8027012e)) (q (w 0x4c460d4025903a 0x24c400386ff0e1e 0x540b8865d0dea 0x30fc37f40278002) (w 0xc4401387070e1e 0x1bd438481710cba 0x54000801b0dee 0x1a1402b8016804f))) (q (q (w 0x9b400d8039000e 0xa60128027002a 0xc01480cd0031 0x9c071888d002a) (w 0xd3c06c4003804a 0xc4c19b826b10ea 0x6c01c86850d42 0x94013826d01c6)) (q (w 0x223402780928033 0x9c001803501c6 0x482014c0250032 0x3cc05184671352) (w 0x8cc08780c31cb2 0xa9c468403381c6 0x5140bc403f906a 0xfc01e86bb054e))))) (q (q (q (q (w 0xd3c044801704da 0xa43a6803300e2 0x9b400a801b0032 0x9c0018035004a) (w 0xdc0378cc28007 0x25c01c80070d22 0x27c01580150036 0x1e01280010006)) (q (w 0xe00380ef0005 0x1e00d803918fa 0x1c3a00acb1f0005 0x27c37a86f71a3e) (w 0x4384801b0006 0x5c00d8442802f 0x6629b8002802f 0x1eac3ee80b70f39))) (q (q (w 0x5400b80030032 0x5407d8b328033 0x31f200ac003002e 0x2aa00bc0030032) (w 0xb140b480b10806 0x6c00a801700fa 0xe00380030796 0x100401780610081)) (q (w 0xc5a74007801e 0xc00089dc802b 0x1dbc01e877e8003 0xc02488570a6a) (w 0x5e00a800104da 0x1a6c3ee803d0f39 0x413680170e4e 0x60018579002a)))) (q (q (q (w 0xc00d803910ad 0x21421d8098802b 0x2b40ca84671a16 0x31640368148802f) (w 0x3a40438467173e 0xc00d8b1307be 0x66000801502fa 0x1400185351961)) (q (w 0x6400b80010036 0x400a817d0036 0xc007807a8003 0x600080090026) (w 0x40cd81850121 0x2614e80008007 0x2007c31d0001 0x168400040138646))) (q (q (w 0x5e0688000802b 0x200cc1410001 0x4fc000401b8602 0x9e1858000804b) (w 0x2014c3030001 0xbe4000402b8b3e 0xd61da80008067 0x201bc0e10001)) (q (w 0xbf40004039863e 0xfe1928000807b 0x2020c0f50001 0x1e400040318062) (w 0x1265988000808b 0x2026c1090001 0x25e4000404f8216 0x15608c800080a3))))))) (q (q (q (q (q (q (w 0x202bc92d0001 0x26cc00040599572 0x17e70d800080bb 0x2030c95f0001) (w 0x3544000406d8ca2 0x1e610b800080df 0x203dc09d0001 0x244000407d932a)) (q (w 0x20609b800080ff 0x2042c13b0001 0x2a44000408796ce 0x24612f8000811f) (w 0x201dc03b0001 0x54400040938286 0x26e0a980008133 0x204ec1ff0001))) (q (q (w 0x40c09040018706 0x28e0068b12813f 0x132053c017084d 0x17a026c01511ea) (w 0x76202fcc0b010a 0x152042c019004a 0x11440e4055869e 0x6e00d802c8153)) (q (w 0x7e00f8023009d 0x308c08e80eb01d1 0x5f40098155007e 0x2e425b804a8047) (w 0x12e0be805b016a 0xd40438043098d 0x11c0f6891c8087 0x2cc158404f80da)))) (q (q (q (w 0x105403b89f518aa 0x21b41cd84890a62 0x1cc0368047197e 0x60c21a404f809e) (w 0x12c07c405b8136 0xe3408885028097 0xddc530802f09e2 0x1334027809301a6)) (q (w 0x1ddc018806d0152 0xe42f8402f80da 0x350c01d4039801e 0x4c2f8404f8eee) (w 0x60c04d403f807e 0x534027803f0562 0x4d454f8beb0072 0xa404e802b061a))) (q (q (w 0x2a4036802f004e 0xae4f88a9e804f 0xbe013803d0059 0xe654f839b0595) (w 0x2fac0f48047051e 0xbc01380a9026a 0x9e0188045099a 0x5c06c84e9015d)) (q (w 0x3f472780da805f 0xf6037803f00b2 0x171a01fc01b004d 0x13e00a80250032) (w 0x16603c800f1845 0x4b42f785310bc5 0x1bfa036c0250032 0x1c24383870f146e))))) (q (q (q (q (w 0x1b4158886d101e 0x4a4054803b008e 0x1b6022803f004e 0x2a401280190191) (w 0x114036877680df 0x189c010862c80db 0x1ac30d882512d6 0xc436891d0302)) (q (w 0x1140be806f0562 0xfc054812d0076 0x15a001c02700da 0xf7a010c05d0096) (w 0x840ce8195055a 0x2a409680450006 0xe036803f004e 0x56c04080590681))) (q (q (w 0x8600a817d0152 0x7c24e802300c1 0x134083809900be 0x2a40128019009e) (w 0x216200cc021002a 0xf7c03f82b10306 0xfc01380210032 0x1dda00cc00300da)) (q (w 0xe01880190006 0x6608d8d111295 0x6400fc09d0059 0x11a001c0a90006) (w 0xbc04a836b003a 0x5c0548003006e 0x35c2c084208033 0x21b200ec0090582)))) (q (q (q (w 0x37400e402182f2 0x1c401080ed0b6a 0x131c01680330032 0x2a400b84cd02b2) (w 0x5c3bb8003006a 0x2ec24e40198126 0x4142c080510292 0x37c004801d0582)) (q (w 0x262c6b9401d8066 0x11c54f84890043 0x35cc4c5886c8047 0xb400e8a9f0912) (w 0xd40ac84c70126 0x5c26680f11472 0x2a400c8003008e 0x2a40a587768033))) (q (q (w 0xb0200ec017099a 0x37c0098ccd0b02 0xc04b819d1626 0x16a012c17d0012) (w 0x29c04680750a76 0x24403f8df90322 0x140128b4501e2 0x24c00c817d0086)) (q (w 0x13340ac84c7003a 0xd40548003002e 0x2240eb40058036 0x82c11e401781fe) (w 0x5c2968c910da2 0x54024830d007a 0x1f404e8047026a 0x39a00bc0a9000a)))))) (q (q (q (q (w 0x22c03480530746 0x25a42c9859509d2 0x1bb409a803d0052 0x22406d807d013a) (w 0x165427480a08033 0x31401489690b26 0x3e06d8087001e 0xaec74489cd0881)) (q (w 0x8419e401b861a 0xadc220844b07aa 0x22dc436801b0052 0x160402380150932) (w 0x2fc0dd8b588037 0xd942c081670036 0x64007828d000e 0x764020808901b6))) (q (q (w 0x11c212801703c2 0xc03e809d026a 0xe2003c0050152 0xaa007c0d503d2) (w 0x5b4582808300e2 0x154436800f0492 0x4d401e8029051e 0x3e0238045099a)) (q (w 0x5b41248ae501a9 0x2e40b8852b0b6a 0xa414780c7001e 0x4d43768011007a) (w 0xc0238045099a 0x1c00580050152 0x3e011886c8017 0x3a005c00b008a)))) (q (q (q (w 0x2400a80290026 0x14003800b011e 0x1c0228776800f 0x4a40228396800f) (w 0x7c57f4007800e 0x27a004c0d301b6 0x17fa005c055069e 0x1940c9862908ce)) (q (w 0xc00580a3012e 0x340ce400b82fa 0x1140058776801b 0x2a40028009000e) (w 0x2c4c03180008017 0x25c07c81e31656 0xc0be8087004a 0x24003800b0eee))) (q (q (w 0x602280a9000a 0x119c0168b611a15 0x4042800d032a 0x1c0be800b010e) (w 0x2a400180050012 0x38c03d40018062 0x605480030002 0x19c00080450149)) (w 0x8a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h55 h79 h92 h95 h107 h109 h119 h120 h123 h126 h128 h136
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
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
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577891 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z964,Z2044,Z3895⟩,⟨Z330,Z1214,Z2333,(R Z3963 u79 79)⟩,⟨Z546,Z1493,(R Z2696 u120 120),Z4041⟩,⟨Z779,(R u34 Z1810 34),Z3007,(R (R Z4114 u107 107) u109 109)⟩⟩,⟨⟨(R u65 Z116 65),Z1052,(R (R Z2111 u107 107) u109 109),Z3911⟩,⟨Z392,Z1271,(R (R (R Z2430 u79 79) u107 107) u109 109),(R (R Z3980 u79 79) u126 126)⟩,⟨(R Z614 u92 92),Z1529,(R Z2750 u119 119),Z4058⟩,⟨Z795,Z1881,(R u127 Z3165 127),(R Z4131 u109 109)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1107 82),Z2166,(R Z3929 u107 107)⟩,⟨(R u1 Z426 1),(R Z1337 u92 92),(R Z2486 u128 128),Z4006⟩,⟨Z652,(R (R (R Z1655 u92 92) u95 95) u128 128),(R u63 (R u55 Z2824 55) 63),(R Z4075 u120 120)⟩,⟨(R Z828 u79 79),(R u98 Z1944 98),Z3445,Z4150⟩⟩,⟨⟨Z244,Z1167,Z2265,Z3946⟩,⟨Z497,Z1401,Z2594,(R Z4024 u109 109)⟩,⟨Z716,(R u98 Z1736 98),Z2948,(R Z4095 u120 120)⟩,⟨(R u82 Z910 82),Z2006,Z3661,(R Z4166 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u18 Z972 18),(R Z2060 u120 120),Z3899⟩,⟨Z342,(R Z1230 u120 120),Z2341,(R Z3967 u79 79)⟩,⟨(R (R Z564 u79 79) u107 107),(R Z1497 u95 95),(R u55 Z2716 55),(R Z4046 u120 120)⟩,⟨Z783,(R u98 Z1828 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R Z4119 u107 107)⟩⟩,⟨⟨(R u65 Z126 65),Z1059,(R u34 Z2131 34),Z3915⟩,⟨Z399,Z1280,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3985⟩,⟨Z618,Z1540,Z2776,Z4062⟩,⟨Z815,(R Z1900 u109 109),(R (R (R Z3200 u61 61) u64 64) u190 190),Z4136⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1114 82),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3934⟩,⟨(R u65 Z441 65),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2511,Z4012⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 (R u1 Z1666 1) 34),(R u55 Z2863 55),Z4079⟩,⟨(R u18 (R u1 Z840 1) 18),Z1955,Z3495,(R Z4154 u120 120)⟩⟩,⟨⟨Z288,(R (R Z1181 u95 95) u119 119),Z2269,(R Z3950 u107 107)⟩,⟨(R Z509 u66 66),Z1453,Z2630,Z4028⟩,⟨Z720,(R u98 (R Z1745 u66 66) 98),(R Z2960 u123 123),(R Z4101 u126 126)⟩,⟨Z917,(R Z2010 u119 119),Z3706,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1000 82),Z2064,Z3903⟩,⟨(R Z352 u79 79),Z1248,Z2345,(R (R Z3971 u79 79) u109 109)⟩,⟨(R Z590 u140 140),Z1503,Z2736,Z4050⟩,⟨Z787,(R u98 Z1839 98),(R (R Z3118 u123 123) u128 128),(R (R Z4123 u107 107) u126 126)⟩⟩,⟨⟨(R u65 Z130 65),Z1069,(R u98 Z2151 98),(R Z3919 u79 79)⟩,⟨Z403,(R u18 Z1297 18),Z2466,Z3992⟩,⟨Z628,Z1606,(R u63 (R u55 Z2808 55) 63),Z4067⟩,⟨Z819,(R u34 Z1911 34),Z3317,(R Z4140 u126 126)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1121 82),Z2228,Z3938⟩,⟨(R u65 Z449 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2539,(R Z4016 u126 126)⟩,⟨Z701,(R u98 (R u65 Z1692 65) 98),(R (R (R Z2933 u59 59) u61 61) u185 185),(R Z4083 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1985,Z3553,(R Z4158 u120 120)⟩⟩,⟨⟨Z300,Z1192,Z2283,Z3954⟩,⟨Z519,(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z2643 u119 119),Z4032⟩,⟨Z725,Z1766,Z2965,Z4105⟩,⟨Z949,Z2025,Z3816,Z949⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1023,Z2080,(R Z3907 u107 107)⟩,⟨Z385,Z1264,(R (R Z2378 u109 109) u126 126),(R Z3976 u79 79)⟩,⟨Z604,Z1515,Z2746,(R Z4054 u107 107)⟩,⟨Z791,Z1852,(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z4127 u109 109)⟩⟩,⟨⟨Z184,Z1075,(R u98 Z2158 98),Z3924⟩,⟨(R u1 Z414 1),(R u82 Z1323 82),Z2479,(R Z3997 u109 109)⟩,⟨Z633,(R (R (R Z1631 u31 31) u64 64) u160 160),(R u63 (R u55 Z2817 55) 63),Z4071⟩,⟨Z823,(R u98 Z1937 98),Z3327,(R Z4145 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),(R u55 Z1148 55),Z2233,Z3942⟩,⟨(R Z484 u2 2),(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z4020⟩,⟨Z706,(R u98 Z1730 98),Z2943,Z4090⟩,⟨(R u82 Z903 82),Z1997,Z3635,(R Z4162 u120 120)⟩⟩,⟨⟨Z314,Z1202,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3958⟩,⟨Z529,Z1482,Z2681,Z4037⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R Z1794 u107 107),Z2991,(R Z4110 u120 120)⟩,⟨Z960,Z2031,Z3849,Z960⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z966,Z2046,Z3896⟩,⟨Z332,Z1216,Z2335,(R Z3964 u79 79)⟩,⟨(R (R Z560 u79 79) u107 107),(R Z1494 u95 95),(R Z2699 u120 120),Z4043⟩,⟨Z780,(R u34 Z1815 34),(R Z3016 u126 126),(R Z4115 u107 107)⟩⟩,⟨⟨(R u65 Z117 65),Z1053,(R (R Z2112 u107 107) u109 109),Z3912⟩,⟨Z395,Z1273,Z2435,Z3981⟩,⟨(R Z615 u92 92),Z1532,(R Z2752 u119 119),Z4059⟩,⟨Z796,Z1882,(R (R Z3175 u109 109) u126 126),(R (R Z4132 u109 109) u126 126)⟩⟩,⟨⟨Z194,(R u82 Z1108 82),(R (R (R Z2191 u47 47) u59 59) u171 171),(R Z3930 u109 109)⟩,⟨(R u65 Z434 65),Z1341,(R Z2487 u128 128),Z4008⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1656 u95 95) u128 128),(R u63 (R u55 Z2826 55) 63),Z4076⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),Z3449,(R Z4151 u126 126)⟩⟩,⟨⟨Z275,(R (R Z1177 u95 95) u119 119),Z2266,Z3947⟩,⟨Z498,Z1404,(R u55 Z2613 55),Z4025⟩,⟨Z717,(R u98 Z1737 98),Z2956,(R Z4096 u120 120)⟩,⟨(R u82 Z912 82),(R Z2007 u119 119),Z3663,(R Z4167 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z981 18),(R Z2061 u120 120),Z3900⟩,⟨Z345,(R Z1231 u120 120),Z2342,(R Z3968 u79 79)⟩,⟨Z565,(R Z1499 u95 95),Z2731,Z4047⟩,⟨Z784,(R u98 Z1836 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R (R Z4120 u107 107) u120 120)⟩⟩,⟨⟨(R u65 Z127 65),Z1063,(R u34 Z2137 34),Z3916⟩,⟨Z400,Z1282,(R (R (R Z2460 u47 47) u64 64) u176 176),Z3986⟩,⟨Z620,(R Z1548 u126 126),Z2789,Z4063⟩,⟨Z816,(R Z1903 u109 109),(R (R (R Z3201 u61 61) u64 64) u190 190),(R Z4137 u120 120)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1115 82),Z2223,Z3935⟩,⟨(R u65 Z443 65),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2525,Z4013⟩,⟨Z671,(R u34 (R u1 Z1668 1) 34),(R u55 Z2869 55),Z4080⟩,⟨(R u82 (R u65 Z859 65) 82),Z1958,Z3496,Z4155⟩⟩,⟨⟨Z293,Z1182,(R Z2270 u107 107),(R Z3951 u109 109)⟩,⟨(R Z510 u66 66),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2636,Z4029⟩,⟨Z721,Z1746,(R Z2961 u123 123),(R Z4102 u126 126)⟩,⟨Z934,Z2011,Z3756,Z934⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1008 82),Z2065,Z3904⟩,⟨Z353,Z1259,Z2368,(R Z3972 u79 79)⟩,⟨Z592,Z1504,Z2743,Z4051⟩,⟨Z788,(R u98 Z1840 98),(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z4124 u109 109)⟩⟩,⟨⟨Z139,Z1070,(R u98 Z2152 98),Z3921⟩,⟨Z404,(R u18 Z1306 18),Z2468,Z3994⟩,⟨Z630,Z1617,(R u63 (R u55 Z2811 55) 63),(R Z4068 u107 107)⟩,⟨Z820,(R u34 Z1917 34),Z3318,Z4141⟩⟩,⟨⟨(R u65 Z227 65),Z1129,Z2229,(R Z3939 u126 126)⟩,⟨(R u65 Z450 65),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z4017⟩,⟨Z702,(R u98 (R u65 Z1694 65) 98),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z4084 u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1988,Z3561,Z4159⟩⟩,⟨⟨Z305,Z1196,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3955⟩,⟨Z522,Z1478,(R (R Z2645 u119 119) u123 123),(R Z4033 u126 126)⟩,⟨(R (R Z746 u47 47) u143 143),Z1778,Z2966,Z4107⟩,⟨Z950,Z2026,Z3820,Z950⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1038,Z2088,(R Z3908 u109 109)⟩,⟨Z386,Z1265,(R (R Z2379 u109 109) u126 126),(R (R Z3977 u79 79) u120 120)⟩,⟨Z609,Z1516,(R Z2747 u119 119),(R Z4055 u109 109)⟩,⟨Z792,Z1860,(R (R Z3123 u92 92) u128 128),(R Z4128 u109 109)⟩⟩,⟨⟨Z185,(R u18 Z1077 18),(R u98 Z2160 98),Z3925⟩,⟨(R u1 Z421 1),(R u82 Z1331 82),(R Z2482 u128 128),(R Z3998 u109 109)⟩,⟨Z634,Z1646,(R u63 (R u55 Z2820 55) 63),Z4072⟩,⟨(R Z824 u79 79),(R u98 Z1938 98),Z3328,(R Z4146 u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z1156,Z2242,Z3943⟩,⟨Z486,Z1395,(R u98 (R u82 Z2583 82) 98),Z4021⟩,⟨Z713,(R u98 Z1731 98),Z2945,Z4092⟩,⟨(R u82 Z906 82),Z1999,Z3637,(R Z4163 u120 120)⟩⟩,⟨⟨Z317,Z1210,Z2329,Z3959⟩,⟨Z530,Z1490,Z2682,Z4038⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R Z1796 u107 107),Z2994,Z4111⟩,⟨Z961,Z2039,Z3854,Z961⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z967,Z2052,(R Z3897 u79 79)⟩,⟨Z333,Z1222,Z2337,(R Z3965 u79 79)⟩,⟨(R (R Z561 u79 79) u107 107),(R Z1495 u95 95),Z2700,Z4044⟩,⟨Z781,(R u98 Z1826 98),(R Z3017 u126 126),(R Z4117 u107 107)⟩⟩,⟨⟨(R u65 Z118 65),Z1057,(R (R Z2116 u107 107) u109 109),Z3913⟩,⟨Z397,Z1274,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3982⟩,⟨(R Z616 u92 92),Z1534,Z2753,Z4060⟩,⟨Z797,Z1888,(R (R (R Z3198 u61 61) u64 64) u190 190),Z4134⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1109 82),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3931⟩,⟨(R u65 Z437 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2488,(R Z4009 u120 120)⟩,⟨(R (R Z667 u79 79) u109 109),(R (R (R Z1657 u92 92) u95 95) u128 128),(R u55 Z2829 55),Z4077⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1949 98),Z3488,(R Z4152 u126 126)⟩⟩,⟨⟨Z277,(R (R Z1179 u95 95) u119 119),Z2267,Z3948⟩,⟨Z501,Z1413,Z2623,Z4026⟩,⟨Z718,(R u98 Z1739 98),Z2958,Z4098⟩,⟨(R u82 Z914 82),(R Z2008 u119 119),Z3665,(R u82 Z914 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z997 82),(R Z2062 u120 120),Z3901⟩,⟨(R Z347 u79 79),(R Z1234 u120 120),Z2343,(R Z3969 u79 79)⟩,⟨Z571,Z1500,Z2732,Z4048⟩,⟨Z785,(R u98 Z1837 98),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z4121 u107 107)⟩⟩,⟨⟨(R u65 Z128 65),Z1064,(R u98 Z2145 98),(R Z3917 u126 126)⟩,⟨Z401,Z1285,Z2462,Z3987⟩,⟨Z621,(R Z1551 u126 126),(R (R Z2801 u120 120) u126 126),(R Z4064 u126 126)⟩,⟨Z817,Z1905,(R u127 Z3255 127),Z4138⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1119 82),Z2224,(R Z3936 u120 120)⟩,⟨(R u65 Z446 65),Z1381,Z2537,Z4014⟩,⟨Z698,(R u34 (R u1 Z1669 1) 34),Z2912,(R Z4081 u107 107)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u55 Z1961 55),Z3505,Z4156⟩⟩,⟨⟨(R Z296 u66 66),Z1190,(R Z2271 u107 107),Z3952⟩,⟨Z512,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2641 u119 119) u123 123),(R Z4030 u120 120)⟩,⟨Z722,Z1754,(R Z2962 u123 123),(R Z4103 u107 107)⟩,⟨Z940,Z2019,Z3765,Z940⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1009 82),Z2076,Z3905⟩,⟨Z380,Z1260,Z2370,(R Z3974 u79 79)⟩,⟨Z595,Z1510,Z2744,Z4052⟩,⟨Z789,(R u98 Z1841 98),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4125 u109 109)⟩⟩,⟨⟨Z172,Z1072,(R u98 Z2154 98),Z3922⟩,⟨Z405,(R u82 Z1319 82),Z2470,(R Z3995 u107 107)⟩,⟨Z631,(R (R (R Z1629 u31 31) u64 64) u160 160),(R u63 (R u55 Z2814 55) 63),(R Z4069 u109 109)⟩,⟨Z821,(R u98 Z1932 98),Z3321,Z4142⟩⟩,⟨⟨(R u65 Z231 65),(R u55 Z1136 55),Z2230,(R Z3940 u79 79)⟩,⟨(R u65 Z452 65),(R (R Z1391 u92 92) u123 123),(R u34 (R u18 Z2560 18) 34),Z4018⟩,⟨Z703,(R u98 (R u65 Z1695 65) 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4085⟩,⟨(R u82 Z901 82),Z1989,Z3613,Z4160⟩⟩,⟨⟨Z308,Z1197,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3956⟩,⟨Z524,Z1479,(R (R Z2646 u119 119) u123 123),Z4034⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),Z1779,Z2971,Z4108⟩,⟨Z951,Z2028,Z3823,Z951⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1046,Z2089,Z3909⟩,⟨Z387,Z1267,(R (R Z2380 u109 109) u126 126),(R Z3978 u79 79)⟩,⟨(R Z612 u92 92),Z1527,(R Z2748 u119 119),Z4056⟩,⟨Z793,Z1866,(R u127 Z3161 127),(R (R Z4129 u109 109) u120 120)⟩⟩,⟨⟨Z186,(R u18 Z1094 18),(R u98 Z2161 98),Z3927⟩,⟨(R u1 Z423 1),(R u82 Z1332 82),(R Z2484 u128 128),Z4000⟩,⟨Z643,(R (R Z1653 u92 92) u95 95),(R u63 (R u55 Z2821 55) 63),Z4073⟩,⟨(R Z825 u79 79),(R u98 Z1942 98),Z3412,Z4148⟩⟩,⟨⟨(R u65 Z238 65),Z1158,Z2261,Z3944⟩,⟨Z488,Z1399,(R u98 (R u82 Z2586 82) 98),Z4022⟩,⟨Z714,(R u98 Z1732 98),Z2946,Z4093⟩,⟨(R u82 Z907 82),Z2002,Z3639,(R (R Z4164 u120 120) u126 126)⟩⟩,⟨⟨Z320,Z1211,Z2331,(R Z3960 u126 126)⟩,⟨Z531,Z1491,Z2693,(R Z4039 u107 107)⟩,⟨Z777,(R Z1798 u107 107),Z2995,Z4112⟩,⟨Z962,Z2041,Z3866,Z962⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z970,Z2055,Z3898⟩,⟨Z336,Z1225,Z2339,(R Z3966 u79 79)⟩,⟨(R (R Z563 u79 79) u107 107),(R Z1496 u95 95),(R u55 Z2703 55),Z4045⟩,⟨Z782,(R u98 Z1827 98),Z3071,(R Z4118 u107 107)⟩⟩,⟨⟨(R u65 Z125 65),Z1058,(R u34 Z2125 34),(R Z3914 u120 120)⟩,⟨Z398,Z1277,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3984⟩,⟨(R Z617 u92 92),Z1538,Z2755,(R Z4061 u120 120)⟩,⟨Z814,Z1894,(R (R (R Z3199 u61 61) u64 64) u190 190),Z4135⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1113 82),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3933⟩,⟨(R u65 Z440 65),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2499,(R Z4010 u120 120)⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 (R u1 Z1663 1) 34),(R u55 Z2862 55),(R Z4078 u126 126)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1950 98),Z3491,Z4153⟩⟩,⟨⟨Z287,(R (R Z1180 u95 95) u119 119),Z2268,Z3949⟩,⟨Z504,Z1447,Z2624,Z4027⟩,⟨Z719,(R u98 Z1740 98),(R Z2959 u123 123),Z4100⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2009 u119 119),Z3670,(R u82 (R Z916 u66 66) 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z999 82),(R Z2063 u120 120),Z3902⟩,⟨(R Z348 u79 79),Z1235,Z2344,(R (R Z3970 u79 79) u107 107)⟩,⟨(R Z588 u140 140),Z1502,Z2733,(R Z4049 u126 126)⟩,⟨Z786,(R u98 Z1838 98),Z3111,(R Z4122 u107 107)⟩⟩,⟨⟨(R u65 Z129 65),Z1065,(R u98 Z2148 98),Z3918⟩,⟨Z402,Z1286,Z2463,Z3988⟩,⟨Z622,(R Z1552 u126 126),(R (R Z2805 u120 120) u126 126),Z4066⟩,⟨Z818,(R u34 Z1906 34),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z4139⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1120 82),Z2227,Z3937⟩,⟨(R u65 Z447 65),(R (R Z1388 u92 92) u95 95),Z2538,(R Z4015 u126 126)⟩,⟨Z700,(R u98 (R u65 Z1689 65) 98),Z2922,(R Z4082 u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u55 Z1977 55),Z3521,(R Z4157 u126 126)⟩⟩,⟨⟨(R Z298 u66 66),Z1191,(R Z2273 u107 107),Z3953⟩,⟨Z518,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2642 u119 119) u123 123),Z4031⟩,⟨Z723,Z1763,(R Z2964 u123 123),(R Z4104 u109 109)⟩,⟨Z948,Z2020,Z3769,Z948⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1012 82),Z2077,Z3906⟩,⟨Z382,Z1262,(R (R Z2376 u109 109) u126 126),(R Z3975 u79 79)⟩,⟨Z598,Z1513,Z2745,Z4053⟩,⟨Z790,Z1850,(R (R Z3121 u92 92) u123 123),(R Z4126 u109 109)⟩⟩,⟨⟨Z175,Z1074,(R u98 Z2157 98),Z3923⟩,⟨Z406,(R u82 Z1322 82),Z2472,(R Z3996 u107 107)⟩,⟨Z632,(R (R (R Z1630 u31 31) u64 64) u160 160),(R u63 (R u55 Z2815 55) 63),Z4070⟩,⟨Z822,(R u98 Z1936 98),Z3325,Z4144⟩⟩,⟨⟨(R u65 Z232 65),(R u55 Z1139 55),Z2232,Z3941⟩,⟨Z455,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z4019⟩,⟨Z704,(R u34 (R Z1729 u2 2) 34),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4086⟩,⟨(R u82 Z902 82),Z1995,Z3632,(R Z4161 u126 126)⟩⟩,⟨⟨Z309,Z1200,(R (R (R Z2300 u47 47) u61 61) u173 173),(R Z3957 u120 120)⟩,⟨Z525,Z1480,Z2652,Z4035⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),Z1791,Z2989,Z4109⟩,⟨Z952,Z2029,Z3848,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1051,Z2100,Z3910⟩,⟨Z389,Z1268,(R u127 Z2416 127),(R Z3979 u79 79)⟩,⟨Z613,Z1528,(R Z2749 u119 119),Z4057⟩,⟨Z794,Z1875,(R u127 Z3163 127),(R Z4130 u109 109)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1103 82),(R u98 Z2163 98),Z3928⟩,⟨(R u1 Z424 1),(R u82 Z1334 82),(R Z2485 u128 128),Z4005⟩,⟨Z650,(R (R (R Z1654 u92 92) u95 95) u128 128),(R u63 (R u55 Z2823 55) 63),Z4074⟩,⟨(R Z827 u79 79),(R u98 Z1943 98),Z3417,Z4149⟩⟩,⟨⟨(R u65 Z239 65),Z1161,Z2262,Z3945⟩,⟨Z491,Z1400,(R u98 (R u82 Z2587 82) 98),(R Z4023 u107 107)⟩,⟨Z715,(R u98 Z1735 98),Z2947,Z4094⟩,⟨(R u82 Z909 82),(R Z2005 u119 119),Z3641,Z4165⟩⟩,⟨⟨Z329,Z1213,Z2332,(R Z3962 u79 79)⟩,⟨Z541,Z1492,(R Z2694 u120 120),(R Z4040 u109 109)⟩,⟨Z778,(R u34 Z1800 34),Z3001,(R Z4113 u126 126)⟩,⟨Z963,Z2042,Z3868,Z963⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
